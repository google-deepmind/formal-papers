module

public import PaperLib.NumberTheory.ModularMaassL.SiegelJacobiHilbertBianchi.Siegel
public import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
public import Mathlib.NumberTheory.ModularForms.CuspFormSubmodule
public import Mathlib.NumberTheory.ModularForms.Discriminant

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.ModularForms.LevelOne.Basic
import Mathlib.NumberTheory.ModularForms.QExpansion

/-!
# Siegel $\Phi$-Operator and Genus-`1` Equivalence

Develops the Siegel $\Phi$-operator (`siegelPhi`, `HasSiegelPhiLimit`), its Fourier coefficient
evaluation (`hasSiegelPhiLimit_of_hasSiegelFourierExpansion`), block symplectic lift `spLift`,
slash equivariance (`siegelPhi_slash_eq`), vanishing on Siegel cusp forms
(`siegelPhi_eq_zero_of_cusp`), and the genus-`1` linear equivalences
`scalarSiegelFinOneEquivModularForm` and `scalarSiegelCuspFinOneEquivCuspForm` with the Ramanujan
$\Delta$ cusp witness `cuspDeltaSiegelFinOne`, proved under standard Lean axioms.

## Main declarations

- `SiegelModular.diagBlock`, `SiegelModular.siegelPhi`, `SiegelModular.HasSiegelPhiLimit`,
  `SiegelModular.hasSiegelPhiLimit_of_hasSiegelFourierExpansion`
- `SiegelModular.spLift`, `SiegelModular.siegelPhi_slash_eq`,
  `SiegelModular.siegelPhi_eq_zero_of_cusp`
- `SiegelModular.spFinOneEquivSL2`, `SiegelModular.siegelFinOneEquivUpperHalfPlane`,
  `SiegelModular.scalarSiegelFinOneEquivModularForm`,
  `SiegelModular.scalarSiegelCuspFinOneEquivCuspForm`, `SiegelModular.cuspDeltaSiegelFinOne`

## References

* Tewodros Amdeberhan, George E. Andrews, Roberto Tauraso, *Further study on MacMahon-type sums
  of divisors*, arXiv:2409.20400 (2024) (source licensed under CC BY 4.0).
-/

public section

open Complex Filter Matrix UpperHalfPlane
open scoped MatrixGroups Topology ModularForm Manifold

namespace SiegelModular

section SiegelPhi

/-- Diagonal block embedding `(τ', w) ↦ diag(τ', w)` from `M_g(α) × α` into `M_{g + 1}(α)`. -/
@[expose] def blockDiagMat {g : ℕ} {α : Type*} [Zero α] (A : Matrix (Fin g) (Fin g) α) (z : α) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) α :=
  (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 ↦ z)).submatrix
    finSumFinEquiv.symm finSumFinEquiv.symm

@[simp, grind =]
theorem blockDiagMat_castSucc {g : ℕ} {α : Type*} [Zero α] (A : Matrix (Fin g) (Fin g) α) (z : α)
    (i j : Fin g) :
    blockDiagMat A z (Fin.castSucc i) (Fin.castSucc j) = A i j := by
  have h1 : Fin.castSucc i = finSumFinEquiv (Sum.inl i) := rfl
  have h2 : Fin.castSucc j = finSumFinEquiv (Sum.inl j) := rfl
  rw [h1, h2, blockDiagMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

@[simp, grind =]
theorem blockDiagMat_castSucc_last {g : ℕ} {α : Type*} [Zero α]
    (A : Matrix (Fin g) (Fin g) α) (z : α) (i : Fin g) :
    blockDiagMat A z (Fin.castSucc i) (Fin.last g) = 0 := by
  have h1 : Fin.castSucc i = finSumFinEquiv (Sum.inl i) := rfl
  have h2 : Fin.last g = finSumFinEquiv (Sum.inr 0) := by ext; simp [finSumFinEquiv]
  rw [h1, h2, blockDiagMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

@[simp, grind =]
theorem blockDiagMat_last_castSucc {g : ℕ} {α : Type*} [Zero α]
    (A : Matrix (Fin g) (Fin g) α) (z : α) (j : Fin g) :
    blockDiagMat A z (Fin.last g) (Fin.castSucc j) = 0 := by
  have h1 : Fin.last g = finSumFinEquiv (Sum.inr 0) := by ext; simp [finSumFinEquiv]
  have h2 : Fin.castSucc j = finSumFinEquiv (Sum.inl j) := rfl
  rw [h1, h2, blockDiagMat, Matrix.submatrix_apply, Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  rfl

@[simp, grind =]
theorem blockDiagMat_last_last {g : ℕ} {α : Type*} [Zero α] (A : Matrix (Fin g) (Fin g) α)
    (z : α) : blockDiagMat A z (Fin.last g) (Fin.last g) = z := by
  have h1 : Fin.last g = finSumFinEquiv (Sum.inr 0) := by ext; simp [finSumFinEquiv]
  rw [h1, blockDiagMat, Matrix.submatrix_apply, Equiv.symm_apply_apply]; rfl

private theorem isSymm_blockDiagMat {g : ℕ} {α : Type*} [Zero α] {A : Matrix (Fin g) (Fin g) α}
    (hA : A.IsSymm) (z : α) : (blockDiagMat A z).IsSymm := by
  have hblk : (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 ↦ z)).IsSymm := by
    rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, hA.eq, Matrix.transpose_zero]; congr 1
  exact hblk.submatrix finSumFinEquiv.symm

private theorem posDef_blockDiagMat {g : ℕ} {A : Matrix (Fin g) (Fin g) ℝ} (hA : A.PosDef)
    {z : ℝ} (hz : 0 < z) : (blockDiagMat A z).PosDef := by
  refine Matrix.PosDef.submatrix ?_ finSumFinEquiv.symm.injective
  have hB : (Matrix.of fun _ _ : Fin 1 ↦ z).PosDef := by
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
      fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.of_apply, star_trivial]
    nlinarith [mul_self_pos.mpr hx0]
  have hherm : (Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 ↦ z)).IsHermitian := by
    rw [isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.fromBlocks_transpose]
    have hA' : Aᵀ = A := hA.1.eq
    have hB' : (Matrix.of fun _ _ : Fin 1 ↦ z)ᵀ = Matrix.of fun _ _ : Fin 1 ↦ z :=
      Matrix.ext fun _ _ ↦ rfl
    have h0' : (0 : Matrix (Fin 1) (Fin g) ℝ)ᵀ = 0 := Matrix.transpose_zero
    have h0'' : (0 : Matrix (Fin g) (Fin 1) ℝ)ᵀ = 0 := Matrix.transpose_zero
    rw [hA', hB', h0', h0'']
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hherm fun x hx ↦ ?_
  have hsum : star x ⬝ᵥ ((Matrix.fromBlocks A 0 0 (Matrix.of fun _ _ : Fin 1 ↦ z)) *ᵥ x) =
      star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) +
        star (x ∘ Sum.inr) ⬝ᵥ ((Matrix.of fun _ _ : Fin 1 ↦ z) *ᵥ (x ∘ Sum.inr)) := by
    simp [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Finset.mul_sum]
  rw [hsum]
  by_cases hl : x ∘ Sum.inl = 0
  · have hr : x ∘ Sum.inr ≠ 0 := fun hr ↦ hx (funext fun s ↦ by
      rcases s with i | j
      · exact congrFun hl i
      · exact congrFun hr j)
    have h1 : star (x ∘ Sum.inl) ⬝ᵥ (A *ᵥ (x ∘ Sum.inl)) = 0 := by simp [hl]
    rw [h1, zero_add]
    exact hB.dotProduct_mulVec_pos hr
  · have hpos := hA.dotProduct_mulVec_pos hl
    have hnonneg := hB.posSemidef.dotProduct_mulVec_nonneg (x ∘ Sum.inr)
    exact add_pos_of_pos_of_nonneg hpos hnonneg

/-- Diagonal embedding `diag(τ', w) ∈ ℍ_{g + 1}` for `τ' ∈ ℍ_g` and `w ∈ ℍ`. -/
@[expose] noncomputable def diagBlock {g : ℕ} (τ' : Matrix.SiegelUpperHalfSpace (Fin g))
    (w : UpperHalfPlane) : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) where
  val := blockDiagMat τ'.val (w : ℂ)
  isSymm := by
    have hblk : (Matrix.fromBlocks τ'.val 0 0 (Matrix.of fun _ _ : Fin 1 ↦ (w : ℂ))).IsSymm := by
      rw [Matrix.IsSymm, Matrix.fromBlocks_transpose, τ'.isSymm.eq, Matrix.transpose_zero]
      congr 1
    exact hblk.submatrix finSumFinEquiv.symm
  posDef_im := by
    have him : (blockDiagMat τ'.val (w : ℂ)).map Complex.im =
        blockDiagMat (τ'.val.map Complex.im) w.im := by
      ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;>
        refine Fin.lastCases ?_ (fun j' ↦ ?_) j <;> simp [Complex.zero_im]
    rw [him]; exact posDef_blockDiagMat τ'.posDef_im w.im_pos

@[simp, grind =]
theorem val_diagBlock {g : ℕ} (τ' : Matrix.SiegelUpperHalfSpace (Fin g)) (w : UpperHalfPlane) :
    (diagBlock τ' w).val = blockDiagMat τ'.val (w : ℂ) := rfl

/-- The Siegel `Φ`-operator `(Φ F)(τ') = lim_{t → +∞} F(diag(τ', i t))`. -/
noncomputable def siegelPhi {g : ℕ} {V : Type*} [TopologicalSpace V] [Nonempty V]
    (F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V)
    (τ' : Matrix.SiegelUpperHalfSpace (Fin g)) : V :=
  limUnder atTop fun t : ℝ ↦
    F (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))

theorem siegelPhi_def {g : ℕ} {V : Type*} [TopologicalSpace V] [Nonempty V]
    (F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V)
    (τ' : Matrix.SiegelUpperHalfSpace (Fin g)) :
    siegelPhi F τ' = limUnder atTop fun t : ℝ ↦
      F (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) := by
  rw [siegelPhi]

/-- Predicate expressing that `lim_{t → +∞} F(diag(τ', i t)) = ΦF τ'` for all `τ' ∈ ℍ_g`. -/
def HasSiegelPhiLimit {g : ℕ} {V : Type*} [TopologicalSpace V]
    (F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V)
    (ΦF : Matrix.SiegelUpperHalfSpace (Fin g) → V) : Prop :=
  ∀ τ' : Matrix.SiegelUpperHalfSpace (Fin g),
    Tendsto (fun t : ℝ ↦ F (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))))
      atTop (𝓝 (ΦF τ'))

theorem hasSiegelPhiLimit_def {g : ℕ} {V : Type*} [TopologicalSpace V]
    (F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V)
    (ΦF : Matrix.SiegelUpperHalfSpace (Fin g) → V) :
    HasSiegelPhiLimit F ΦF ↔
      ∀ τ' : Matrix.SiegelUpperHalfSpace (Fin g),
        Tendsto (fun t : ℝ ↦ F (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))))
          atTop (𝓝 (ΦF τ')) := Iff.rfl

theorem hasSiegelPhiLimit_const {g : ℕ} {V : Type*} [TopologicalSpace V] (c : V) :
    HasSiegelPhiLimit (fun _ : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) ↦ c)
      (fun _ : Matrix.SiegelUpperHalfSpace (Fin g) ↦ c) :=
  fun _ ↦ tendsto_const_nhds

theorem HasSiegelPhiLimit.siegelPhi_eq {g : ℕ} {V : Type*} [TopologicalSpace V] [Nonempty V]
    [T2Space V] {F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V}
    {ΦF : Matrix.SiegelUpperHalfSpace (Fin g) → V}
    (h : HasSiegelPhiLimit F ΦF) : siegelPhi F = ΦF :=
  funext fun τ' ↦ (h τ').limUnder_eq

private lemma blockDiagMat_trace_mul {g : ℕ} (T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ)
    (τ' : Matrix (Fin g) (Fin g) ℂ) (w : ℂ) :
    (T * blockDiagMat τ' w).trace =
      ((Matrix.of fun i j : Fin g ↦ T (Fin.castSucc i) (Fin.castSucc j)) * τ').trace +
        T (Fin.last g) (Fin.last g) * w := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_castSucc,
    blockDiagMat_castSucc, blockDiagMat_castSucc_last, blockDiagMat_last_castSucc,
    blockDiagMat_last_last, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
  congr 1

/-- **Siegel $\Phi$-operator on Fourier expansions**: pointwise convergence to
`∑_{T' ≥ 0} a(diag(T', 0)) e^{2πi Tr(T' τ')}`. -/
theorem hasSiegelPhiLimit_of_hasSiegelFourierExpansion {g : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V}
    {a : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → V}
    (hF : HasSiegelFourierExpansion F a)
    (habs : ∀ τ' : Matrix.SiegelUpperHalfSpace (Fin g),
      Summable fun T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ ↦
        ‖Complex.exp (2 * Real.pi * Complex.I *
          ((T.map (Rat.cast : ℚ → ℂ)) *
            (diagBlock τ' UpperHalfPlane.I).val).trace) • a T‖) :
    HasSiegelPhiLimit F (fun τ' ↦ ∑' T' : Matrix (Fin g) (Fin g) ℚ,
      Complex.exp (2 * Real.pi * Complex.I * ((T'.map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) •
        a (blockDiagMat T' 0)) := by
  intro τ'
  let topLeft : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → Matrix (Fin g) (Fin g) ℚ :=
    fun T ↦ Matrix.of fun i j : Fin g ↦ T (Fin.castSucc i) (Fin.castSucc j)
  let term : ℝ → Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → V := fun t T ↦
    Complex.exp (2 * Real.pi * Complex.I *
      ((T.map (Rat.cast : ℚ → ℂ)) *
        (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))).val).trace) • a T
  let limTerm : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → V := fun T ↦
    if T (Fin.last g) (Fin.last g) = 0 then
      Complex.exp (2 * Real.pi * Complex.I *
        (((topLeft T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) • a T
    else 0
  let bound : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → ℝ := fun T ↦
    ‖Complex.exp (2 * Real.pi * Complex.I *
      ((T.map (Rat.cast : ℚ → ℂ)) *
        (diagBlock τ' UpperHalfPlane.I).val).trace) • a T‖
  have hlim_T : ∀ T, Tendsto (fun t : ℝ ↦ term t T) atTop (𝓝 (limTerm T)) := by
    intro T
    by_cases ha0 : a T = 0; · simp [term, limTerm, ha0]
    have hTpos := hF.1 T ha0
    obtain ⟨m, hm⟩ := hTpos.1.2.1 (Fin.last g)
    have hm_nonneg : 0 ≤ m := by
      have hd := hTpos.2.diag_nonneg (i := Fin.last g)
      simp only [Matrix.map_apply] at hd; rw [hm] at hd; exact_mod_cast hd
    have hev : (fun t : ℝ ↦ term t T) =ᶠ[atTop] fun t : ℝ ↦
        Complex.exp ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) •
          (Complex.exp (2 * Real.pi * Complex.I *
            (((topLeft T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) • a T) := by
      filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
      have hofC : ((UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)) : UpperHalfPlane) : ℂ) =
          Complex.I * (t : ℂ) :=
        congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith))
      simp only [term, val_diagBlock, hofC]
      rw [blockDiagMat_trace_mul]
      have hlast : (T.map (Rat.cast : ℚ → ℂ)) (Fin.last g) (Fin.last g) = (m : ℂ) := by simp [hm]
      have hblk : (Matrix.of fun i j : Fin g ↦
          (T.map (Rat.cast : ℚ → ℂ)) (Fin.castSucc i) (Fin.castSucc j)) =
          (topLeft T).map (Rat.cast : ℚ → ℂ) := by ext i j; simp [topLeft]
      rw [hlast, hblk, mul_add, Complex.exp_add, smul_smul, mul_comm (Complex.exp _)]
      congr 2
      have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (Complex.I * (t : ℂ))) =
          ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) := by
        push_cast; linear_combination 2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * Complex.I_sq
      rw [this]
    rw [tendsto_congr' hev]
    by_cases hm0 : m = 0
    · have hT0 : T (Fin.last g) (Fin.last g) = 0 := by rw [hm, hm0]; simp
      dsimp only [limTerm]; rw [ite_eq_left hT0]
      have hconst : (fun t : ℝ ↦ Complex.exp ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) •
          (Complex.exp (2 * Real.pi * Complex.I *
            (((topLeft T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) • a T)) =
          fun _ ↦ Complex.exp (2 * Real.pi * Complex.I *
            (((topLeft T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) • a T := by
        ext t; simp [hm0]
      rw [hconst]; exact tendsto_const_nhds
    · have hTne : T (Fin.last g) (Fin.last g) ≠ 0 := by rw [hm]; exact Int.cast_ne_zero.mpr hm0
      dsimp only [limTerm]; rw [ite_eq_right hTne]
      have hm_pos : (0 : ℝ) < (m : ℝ) := by
        exact_mod_cast lt_of_le_of_ne hm_nonneg (Ne.symm hm0)
      have hr : Tendsto (fun t : ℝ ↦ Real.exp (-(2 * Real.pi * (m : ℝ)) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by nlinarith [Real.pi_pos]))
      have ht_tend : Tendsto (fun t : ℝ ↦ Complex.exp ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ))
          atTop (𝓝 0) := by
        refine ((Complex.continuous_ofReal.tendsto 0).comp hr).congr fun t ↦ ?_
        simp only [Function.comp_apply, Complex.ofReal_exp]; congr 2; ring
      simpa using ht_tend.smul_const (Complex.exp (2 * Real.pi * Complex.I *
        (((topLeft T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) • a T)
  have hbd : ∀ᶠ t : ℝ in atTop, ∀ T, ‖term t T‖ ≤ bound T := by
    filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht T
    by_cases ha0 : a T = 0; · simp [term, bound, ha0]
    have hTpos := hF.1 T ha0
    obtain ⟨m, hm⟩ := hTpos.1.2.1 (Fin.last g)
    have hm_nonneg : 0 ≤ (m : ℝ) := by
      have hd := hTpos.2.diag_nonneg (i := Fin.last g)
      simp only [Matrix.map_apply] at hd; rw [hm] at hd; exact_mod_cast hd
    have hofC : ((UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)) : UpperHalfPlane) : ℂ) =
        Complex.I * (t : ℂ) :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simp; linarith))
    simp only [term, bound, val_diagBlock, hofC, UpperHalfPlane.coe_I]
    rw [blockDiagMat_trace_mul, blockDiagMat_trace_mul,
      show (T.map (Rat.cast : ℚ → ℂ)) (Fin.last g) (Fin.last g) = (m : ℂ) by simp [hm],
      mul_add, mul_add, Complex.exp_add, Complex.exp_add, norm_smul, norm_smul, norm_mul, norm_mul]
    have hle_exp :
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (Complex.I * (t : ℂ))))‖ ≤
        ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * Complex.I))‖ := by
      have hexp1 :
          ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (Complex.I * (t : ℂ))))‖ =
          Real.exp (-2 * Real.pi * (m : ℝ) * t) := by
        rw [Complex.norm_exp]; congr 1
        have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * (Complex.I * (t : ℂ))) =
            ((-2 * Real.pi * (m : ℝ) * t : ℝ) : ℂ) := by
          push_cast; linear_combination 2 * (Real.pi : ℂ) * (m : ℂ) * (t : ℂ) * Complex.I_sq
        rw [this, Complex.ofReal_re]
      have hexp2 : ‖Complex.exp (2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * Complex.I))‖ =
          Real.exp (-2 * Real.pi * (m : ℝ)) := by
        rw [Complex.norm_exp]; congr 1
        have : 2 * (Real.pi : ℂ) * Complex.I * ((m : ℂ) * Complex.I) =
            ((-2 * Real.pi * (m : ℝ) : ℝ) : ℂ) := by
          push_cast; linear_combination 2 * (Real.pi : ℂ) * (m : ℂ) * Complex.I_sq
        rw [this, Complex.ofReal_re]
      rw [hexp1, hexp2, Real.exp_le_exp]
      have h1 : 0 ≤ 2 * Real.pi * (m : ℝ) := by positivity
      nlinarith
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left hle_exp (norm_nonneg _)) (norm_nonneg _)
  have htend := tendsto_tsum_of_dominated_convergence (habs τ') hlim_T hbd
  rw [show (fun t : ℝ ↦ ∑' T, term t T) =
      fun t : ℝ ↦ F (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) from
    funext fun t ↦ (hF.2 _).tsum_eq] at htend
  have hinj : Function.Injective (fun T' : Matrix (Fin g) (Fin g) ℚ ↦ blockDiagMat T' 0) := by
    intro T₁ T₂ h; ext i j
    simpa using congrFun (congrFun h (Fin.castSucc i)) (Fin.castSucc j)
  have hsupp : Function.support limTerm ⊆
      Set.range (fun T' : Matrix (Fin g) (Fin g) ℚ ↦ blockDiagMat T' 0) := by
    intro T hT
    by_contra hnot
    rw [Function.mem_support] at hT; apply hT
    by_cases ha0 : a T = 0; · simp [limTerm, ha0]
    by_cases hlast : T (Fin.last g) (Fin.last g) = 0
    · exfalso; apply hnot; refine ⟨topLeft T, ?_⟩
      have hoff := posSemidef_zero_corner_offDiag_eq_zero (hF.1 T ha0).2
        (by simp [hlast] : (T.map (Rat.cast : ℚ → ℝ)) (Fin.last g) (Fin.last g) = 0)
      ext i j; refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simpa using hlast.symm
      · exact (Rat.cast_injective (α := ℝ) (by simpa using (hoff (Fin.castSucc j')).2)).symm
      · exact (Rat.cast_injective (α := ℝ) (by simpa using (hoff (Fin.castSucc i')).1)).symm
      · simp [topLeft]
    · simp [limTerm, hlast]
  have htsum_eq : (∑' T, limTerm T) = ∑' T' : Matrix (Fin g) (Fin g) ℚ,
      Complex.exp (2 * Real.pi * Complex.I * ((T'.map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) •
        a (blockDiagMat T' 0) := by
    rw [← hinj.tsum_eq hsupp]; refine tsum_congr fun T' ↦ ?_
    have htl : topLeft (blockDiagMat T' 0) = T' := by ext i j; simp [topLeft]
    simp [limTerm, htl]
  rwa [htsum_eq] at htend

/-- Index shuffle equivalence regrouping `Fin (g + 1) ⊕ Fin (g + 1)` into genus-`g` and genus-`1`
symplectic blocks. -/
private def spLiftPerm (g : ℕ) :
    Fin (g + 1) ⊕ Fin (g + 1) ≃ (Fin g ⊕ Fin g) ⊕ (Fin 1 ⊕ Fin 1) :=
  (Equiv.sumCongr finSumFinEquiv.symm finSumFinEquiv.symm).trans
    (Equiv.sumSumSumComm (Fin g) (Fin 1) (Fin g) (Fin 1))

private lemma spLiftPerm_inl_castSucc {g : ℕ} (i : Fin g) :
    spLiftPerm g (Sum.inl (Fin.castSucc i)) = Sum.inl (Sum.inl i) := by simp [spLiftPerm]

private lemma spLiftPerm_inr_castSucc {g : ℕ} (i : Fin g) :
    spLiftPerm g (Sum.inr (Fin.castSucc i)) = Sum.inl (Sum.inr i) := by simp [spLiftPerm]

private lemma spLiftPerm_inl_last {g : ℕ} :
    spLiftPerm g (Sum.inl (Fin.last g)) = Sum.inr (Sum.inl 0) := by simp [spLiftPerm]

private lemma spLiftPerm_inr_last {g : ℕ} :
    spLiftPerm g (Sum.inr (Fin.last g)) = Sum.inr (Sum.inr 0) := by simp [spLiftPerm]

/-- Multiplicative matrix block-diagonal lift `M ↦ diag(M, I_2)` along `spLiftPerm g`. -/
private def spLiftMat {g : ℕ} (R : Type*) [CommRing R] :
    Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R →*
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R where
  toFun M := (Matrix.fromBlocks M 0 0 1).submatrix (spLiftPerm g) (spLiftPerm g)
  map_one' := by
    ext a b
    simp [Matrix.submatrix_apply, Matrix.one_apply, Matrix.fromBlocks_one,
      (spLiftPerm g).injective.eq_iff]
  map_mul' _ _ := by
    rw [Matrix.submatrix_mul_equiv (e₂ := spLiftPerm g), Matrix.fromBlocks_multiply]; simp

private lemma spLiftMat_J {g : ℕ} (R : Type*) [CommRing R] :
    (Matrix.fromBlocks (Matrix.J (Fin g) R) 0 0 (Matrix.J (Fin 1) R)).submatrix
      (spLiftPerm g) (spLiftPerm g) = Matrix.J (Fin (g + 1)) R := by
  ext (x | x) (y | y) <;> induction x using Fin.lastCases <;> induction y using Fin.lastCases <;>
    simp [Matrix.J, Matrix.one_apply, Fin.castSucc_ne_last, eq_comm (a := Fin.last g), spLiftPerm]

/-- Symplectic block embedding `Sp_{2g}(R) →* Sp_{2(g+1)}(R)` fixing `(g, g)`. -/
def spLift {g : ℕ} (R : Type*) [CommRing R] :
    TauCeti.GLSymplectic (Fin g) R →* TauCeti.GLSymplectic (Fin (g + 1)) R where
  toFun γ :=
    ⟨⟨spLiftMat R (γ : GL (Fin g ⊕ Fin g) R),
      spLiftMat R ((γ⁻¹ : TauCeti.GLSymplectic (Fin g) R) : GL (Fin g ⊕ Fin g) R),
      by rw [← (spLiftMat R).map_mul]; simp, by rw [← (spLiftMat R).map_mul]; simp⟩, by
      rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, SymplecticGroup.mem_iff]
      have hγ := SymplecticGroup.mem_iff.mp
        (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp γ.property)
      change spLiftMat R (γ : GL (Fin g ⊕ Fin g) R) * Matrix.J (Fin (g + 1)) R *
          (spLiftMat R (γ : GL (Fin g ⊕ Fin g) R))ᵀ = Matrix.J (Fin (g + 1)) R
      rw [← spLiftMat_J R]
      simp only [spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [Matrix.transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
      congr 1
      rw [Matrix.fromBlocks_transpose, Matrix.transpose_zero, Matrix.transpose_one,
        Matrix.fromBlocks_multiply, Matrix.fromBlocks_multiply]
      simp [hγ]⟩
  map_one' := Subtype.ext (Units.ext (spLiftMat R).map_one)
  map_mul' _ _ := Subtype.ext (Units.ext ((spLiftMat R).map_mul _ _))

@[simp]
private theorem coe_spLift {g : ℕ} (R : Type*) [CommRing R] (γ : TauCeti.GLSymplectic (Fin g) R) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R) =
      spLiftMat R (γ : GL (Fin g ⊕ Fin g) R) := rfl

@[simp, grind =]
theorem spLift_apply_inl_castSucc_inl_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl i.castSucc) (.inl j.castSucc) =
      ((γ : GL (Fin g ⊕ Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
        (.inl i) (.inl j) := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =]
theorem spLift_apply_inl_castSucc_inr_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl i.castSucc) (.inr j.castSucc) =
      ((γ : GL (Fin g ⊕ Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
        (.inl i) (.inr j) := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =]
theorem spLift_apply_inr_castSucc_inl_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr i.castSucc) (.inl j.castSucc) =
      ((γ : GL (Fin g ⊕ Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
        (.inr i) (.inl j) := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =]
theorem spLift_apply_inr_castSucc_inr_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr i.castSucc) (.inr j.castSucc) =
      ((γ : GL (Fin g ⊕ Fin g) R) : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) R)
        (.inr i) (.inr j) := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =]
theorem spLift_apply_inl_last_inl_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl (Fin.last g)) (.inl (Fin.last g)) = 1 := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =]
theorem spLift_apply_inr_last_inr_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr (Fin.last g)) (.inr (Fin.last g)) = 1 := by
  simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inl_castSucc_inl_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl i.castSucc) (.inl (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inl_last_inl_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl (Fin.last g)) (.inl j.castSucc) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inl_castSucc_inr_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl i.castSucc) (.inr (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inl_last_inr_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl (Fin.last g)) (.inr j.castSucc) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inl_last_inr_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inl (Fin.last g)) (.inr (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inr_castSucc_inl_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr i.castSucc) (.inl (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inr_last_inl_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr (Fin.last g)) (.inl j.castSucc) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inr_last_inl_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr (Fin.last g)) (.inl (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inr_castSucc_inr_last {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (i : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr i.castSucc) (.inr (Fin.last g)) = 0 := by simp [spLiftMat, spLiftPerm]

@[simp, grind =] theorem spLift_apply_inr_last_inr_castSucc {g : ℕ} (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin g) R) (j : Fin g) :
    ((spLift R γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)
      (.inr (Fin.last g)) (.inr j.castSucc) = 0 := by simp [spLiftMat, spLiftPerm]

/-- Injectivity of the block symplectic lift `spLift : Sp_{2g}(R) ↪ Sp_{2(g+1)}(R)`. -/
theorem spLift_injective {g : ℕ} (R : Type*) [CommRing R] :
    Function.Injective (spLift (g := g) R) := by
  intro γ₁ γ₂ h
  ext a b
  have hmat := congrArg (fun γ : TauCeti.GLSymplectic (Fin (g + 1)) R ↦
    ((γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) R) :
      Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) R)) h
  rcases a with i | i <;> rcases b with j | j
  · simpa using congrFun (congrFun hmat (.inl i.castSucc)) (.inl j.castSucc)
  · simpa using congrFun (congrFun hmat (.inl i.castSucc)) (.inr j.castSucc)
  · simpa using congrFun (congrFun hmat (.inr i.castSucc)) (.inl j.castSucc)
  · simpa using congrFun (congrFun hmat (.inr i.castSucc)) (.inr j.castSucc)

private theorem map_spLift_int {g : ℕ} (γ : TauCeti.GLSymplectic (Fin g) ℤ) :
    TauCeti.GLSymplectic.map (Fin (g + 1)) (Int.castRingHom ℝ) (spLift ℤ γ) =
      spLift ℝ (TauCeti.GLSymplectic.map (Fin g) (Int.castRingHom ℝ) γ) := by
  ext a b
  rw [TauCeti.GLSymplectic.coe_map]
  simp only [coe_spLift]
  change ((spLiftMat ℤ (γ : GL (Fin g ⊕ Fin g) ℤ) a b : ℤ) : ℝ) =
    spLiftMat ℝ (TauCeti.GLSymplectic.map (Fin g) (Int.castRingHom ℝ) γ : GL (Fin g ⊕ Fin g) ℝ) a b
  simp only [spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk, Matrix.submatrix_apply]
  rcases spLiftPerm g a with s1 | s1 <;> rcases spLiftPerm g b with s2 | s2
  · simp [Matrix.fromBlocks, TauCeti.GLSymplectic.coe_map]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks]
  · simp [Matrix.fromBlocks, Matrix.one_apply]

/-- Block action identity `(spLift ℝ γ) • diag(τ', w) = diag(γ • τ', w)` and determinant
preservation `det J(spLift ℝ γ, diag(τ', w)) = det J(γ, τ')`. -/
theorem spLift_smul_diagBlock {g : ℕ} (γ : TauCeti.GLSymplectic (Fin g) ℝ)
    (τ' : Matrix.SiegelUpperHalfSpace (Fin g)) (w : UpperHalfPlane) :
    spLift ℝ γ • diagBlock τ' w = diagBlock (γ • τ') w ∧
      (Matrix.SiegelUpperHalfSpace.automorphyFactor (spLift ℝ γ) (diagBlock τ' w) :
        Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ).det =
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ' : Matrix (Fin g) (Fin g) ℂ).det := by
  let Mγ : Matrix (Fin g ⊕ Fin g) (Fin g ⊕ Fin g) ℝ := (γ : GL (Fin g ⊕ Fin g) ℝ)
  have hJ_blk : (Matrix.SiegelUpperHalfSpace.automorphyFactor (spLift ℝ γ) (diagBlock τ' w) :
      Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ) =
      blockDiagMat (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ' : Matrix (Fin g) (Fin g) ℂ)
        1 := by
    ext i j
    rw [Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.siegelDenom_def,
      Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.siegelDenom_def]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.of_apply, coe_spLift, val_diagBlock]
    refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
    · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.submatrix_apply, spLiftPerm_inr_last, spLiftPerm_inl_castSucc,
        spLiftPerm_inl_last, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, Matrix.one_apply_eq, blockDiagMat_last_last,
        Finset.sum_const_zero, zero_mul, zero_add, Complex.ofReal_zero, Complex.ofReal_one]
      simp
    · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.submatrix_apply, spLiftPerm_inr_last, spLiftPerm_inl_castSucc,
        spLiftPerm_inl_last, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, blockDiagMat_last_castSucc, Finset.sum_const_zero,
        zero_mul, zero_add, Complex.ofReal_zero]
      rw [spLiftPerm_inr_castSucc, Matrix.fromBlocks_apply₂₁]; simp
    · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.submatrix_apply, spLiftPerm_inr_castSucc, spLiftPerm_inl_castSucc,
        spLiftPerm_inl_last, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, blockDiagMat_castSucc_last, mul_zero, Finset.sum_const_zero,
        Complex.ofReal_zero]
      rw [spLiftPerm_inr_last, Matrix.fromBlocks_apply₁₂]; simp
    · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
        Matrix.submatrix_apply, spLiftPerm_inr_castSucc, spLiftPerm_inl_castSucc,
        spLiftPerm_inl_last, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
        Matrix.zero_apply, blockDiagMat_castSucc, Complex.ofReal_zero]
      simp [Matrix.mul_apply]
  have hdet :
      (Matrix.SiegelUpperHalfSpace.automorphyFactor (spLift ℝ γ) (diagBlock τ' w) :
        Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ).det =
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ' : Matrix (Fin g) (Fin g) ℂ).det := by
    rw [hJ_blk, blockDiagMat, Matrix.det_submatrix_equiv_self, Matrix.det_fromBlocks_zero₂₁]; simp
  refine ⟨?_, hdet⟩
  ext1
  let J₁ : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
    Matrix.SiegelUpperHalfSpace.automorphyFactor (spLift ℝ γ) (diagBlock τ' w)
  let J₂ : Matrix (Fin g) (Fin g) ℂ := Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ'
  have hu₁ := (Matrix.SiegelUpperHalfSpace.automorphyFactor (spLift ℝ γ)
    (diagBlock τ' w)).det.isUnit
  have hu₂ := (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ').det.isUnit
  have hmul_eq : (spLift ℝ γ • diagBlock τ' w).val * J₁ = (diagBlock (γ • τ') w).val * J₁ := by
    rw [Matrix.SiegelUpperHalfSpace.val_smul, Matrix.siegelTransform_def,
      ← Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ hu₁, Matrix.mul_one, show J₁ = blockDiagMat J₂ 1 from hJ_blk]
    have hnum_blk : ((spLift ℝ γ : GL (Fin (g + 1) ⊕ Fin (g + 1)) ℝ) :
        Matrix (Fin (g + 1) ⊕ Fin (g + 1)) (Fin (g + 1) ⊕ Fin (g + 1)) ℝ).siegelNumer
        (diagBlock τ' w).val = blockDiagMat (Mγ.siegelNumer τ'.val) (w : ℂ) := by
      ext i j; rw [Matrix.siegelNumer_def, Matrix.siegelNumer_def]
      simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.toBlocks₁₁,
        Matrix.toBlocks₁₂, Matrix.of_apply, coe_spLift, val_diagBlock, Mγ]
      refine Fin.lastCases ?_ (fun i' ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j' ↦ ?_) j
      · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.submatrix_apply, spLiftPerm_inl_last, spLiftPerm_inl_castSucc,
          spLiftPerm_inr_last, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, Matrix.one_apply_eq, blockDiagMat_last_last,
          Finset.sum_const_zero, zero_mul, one_mul, zero_add, Complex.ofReal_zero,
          Complex.ofReal_one]
        simp
      · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.submatrix_apply, spLiftPerm_inl_last, spLiftPerm_inl_castSucc,
          spLiftPerm_inr_castSucc, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
          Matrix.zero_apply, blockDiagMat_last_castSucc, Finset.sum_const_zero,
          zero_mul, Complex.ofReal_zero]
        simp
      · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.submatrix_apply, spLiftPerm_inl_castSucc, spLiftPerm_inl_last,
          spLiftPerm_inr_last, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, blockDiagMat_castSucc_last, mul_zero, Finset.sum_const_zero,
          Complex.ofReal_zero]
        simp
      · simp only [Fin.sum_univ_castSucc, spLiftMat, MonoidHom.coe_mk, OneHom.coe_mk,
          Matrix.submatrix_apply, spLiftPerm_inl_castSucc, spLiftPerm_inr_castSucc,
          spLiftPerm_inl_last, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.zero_apply, blockDiagMat_castSucc, Complex.ofReal_zero]
        simp [Matrix.mul_apply]
    have hmul2 : (diagBlock (γ • τ') w).val * blockDiagMat J₂ 1 =
        blockDiagMat ((γ • τ').val * J₂) (w : ℂ) := by
      simp only [val_diagBlock, blockDiagMat]
      rw [Matrix.submatrix_mul_equiv (e₂ := finSumFinEquiv.symm), Matrix.fromBlocks_multiply]
      have h1 : (Matrix.of fun (_ _ : Fin 1) ↦ (1 : ℂ)) = (1 : Matrix (Fin 1) (Fin 1) ℂ) :=
        Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
      simp [h1]
    rw [hnum_blk, hmul2]; congr 1
    rw [Matrix.SiegelUpperHalfSpace.val_smul, Matrix.siegelTransform_def, Matrix.mul_assoc,
      ← Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.nonsing_inv_mul _ hu₂,
      Matrix.mul_one]
  simpa [Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hu₁] using congrArg (· * J₁⁻¹) hmul_eq

/-- Slash equivariance of the Siegel `Φ`-operator: `Φ(F ∣_k spLift γ') = (ΦF) ∣_k γ'`. -/
theorem siegelPhi_slash_eq {g : ℕ} (k : ℤ) (γ' : TauCeti.GLSymplectic (Fin g) ℤ)
    {F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → ℂ}
    {ΦF : Matrix.SiegelUpperHalfSpace (Fin g) → ℂ} (hlim : HasSiegelPhiLimit F ΦF) :
    HasSiegelPhiLimit (siegelScalarSlashInt k (spLift ℤ γ') F)
      (siegelScalarSlashInt k γ' ΦF) := by
  intro τ'
  let γR := TauCeti.GLSymplectic.map (Fin g) (Int.castRingHom ℝ) γ'
  have heq : (fun t : ℝ ↦ siegelScalarSlashInt k (spLift ℤ γ') F
      (diagBlock τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))) =
      fun t : ℝ ↦
        (Matrix.SiegelUpperHalfSpace.automorphyFactor γR τ' : Matrix (Fin g) (Fin g) ℂ).det ^
          (-k) *
        F (diagBlock (γR • τ') (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))) := by
    ext t
    have hact := spLift_smul_diagBlock γR τ' (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))
    rw [siegelScalarSlashInt_apply, siegelScalarSlash_apply, map_spLift_int, hact.1, hact.2]
  rw [heq]
  simpa [siegelScalarSlashInt_apply, siegelScalarSlash_apply, γR] using
    (hlim (γR • τ')).const_mul
      ((Matrix.SiegelUpperHalfSpace.automorphyFactor γR τ' : Matrix (Fin g) (Fin g) ℂ).det ^ (-k))

/-- Vanishing of the Siegel `Φ`-operator on cusp forms. -/
theorem siegelPhi_eq_zero_of_cusp {g : ℕ}
    {V : Type*} [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    {F : Matrix.SiegelUpperHalfSpace (Fin (g + 1)) → V}
    {a : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ → V}
    (hF : HasSiegelFourierExpansion F a)
    (hcusp : ∀ T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ, a T ≠ 0 → IsHalfIntegralPosDef T)
    (habs : ∀ τ' : Matrix.SiegelUpperHalfSpace (Fin g),
      Summable fun T : Matrix (Fin (g + 1)) (Fin (g + 1)) ℚ ↦
        ‖Complex.exp (2 * Real.pi * Complex.I *
          ((T.map (Rat.cast : ℚ → ℂ)) *
            (diagBlock τ' UpperHalfPlane.I).val).trace) • a T‖) :
    siegelPhi F = 0 := by
  rw [(hasSiegelPhiLimit_of_hasSiegelFourierExpansion hF habs).siegelPhi_eq]
  ext τ'
  have hzero : ∀ T' : Matrix (Fin g) (Fin g) ℚ,
      Complex.exp (2 * Real.pi * Complex.I * ((T'.map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) •
        a (blockDiagMat T' 0) = 0 := fun T' ↦ by
    have ha0 : a (blockDiagMat T' 0) = 0 := by
      by_contra hne
      have hpos := (hcusp _ hne).2.diag_pos (i := Fin.last g); simp at hpos
    simp [ha0]
  simp [hzero]

end SiegelPhi

section GenusOne

/-- Canonical index bijection `Fin 1 ⊕ Fin 1 ≃ Fin 2` identifying `.inl 0 ↦ 0` and `.inr 0 ↦ 1`. -/
private def sumFinOneEquivFinTwo : Fin 1 ⊕ Fin 1 ≃ Fin 2 where
  toFun s := match s with | .inl _ => 0 | .inr _ => 1
  invFun i := match i with | 0 => .inl 0 | 1 => .inr 0
  left_inv s := by rcases s with a | a <;> fin_cases a <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Canonical group isomorphism `TauCeti.GLSymplectic (Fin 1) R ≃* SL(2, R)`. -/
def spFinOneEquivSL2 (R : Type*) [CommRing R] :
    TauCeti.GLSymplectic (Fin 1) R ≃* SL(2, R) where
  toFun γ :=
    ⟨((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
        sumFinOneEquivFinTwo.symm sumFinOneEquivFinTwo.symm, by
      have hγ := SymplecticGroup.mem_iff.mp
        (TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup.mp γ.property)
      have hentry := congrFun (congrFun hγ (.inl 0)) (.inr 0)
      rw [Matrix.mul_apply, Fintype.sum_sum_type] at hentry
      simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one, Matrix.transpose_apply,
        Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
        Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply, Matrix.one_apply_eq,
        mul_zero, add_zero, zero_add, mul_neg, mul_one] at hentry
      rw [Matrix.det_fin_two]
      have h00 : sumFinOneEquivFinTwo.symm 0 = Sum.inl 0 := rfl
      have h01 : sumFinOneEquivFinTwo.symm 1 = Sum.inr 0 := rfl
      simp only [Matrix.submatrix_apply, h00, h01]; linear_combination -hentry⟩
  invFun g :=
    ⟨⟨(g : Matrix (Fin 2) (Fin 2) R).submatrix sumFinOneEquivFinTwo sumFinOneEquivFinTwo,
        ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R).submatrix
          sumFinOneEquivFinTwo sumFinOneEquivFinTwo, by
          rw [Matrix.submatrix_mul_equiv (e₂ := sumFinOneEquivFinTwo)]
          have h1 : (g : Matrix (Fin 2) (Fin 2) R) * (g⁻¹ : SL(2, R)) = 1 :=
            congrArg (Subtype.val : SL(2, R) → Matrix (Fin 2) (Fin 2) R) (mul_inv_cancel g)
          rw [h1]; ext a b
          simp [Matrix.submatrix_apply, Matrix.one_apply, sumFinOneEquivFinTwo.injective.eq_iff], by
          rw [Matrix.submatrix_mul_equiv (e₂ := sumFinOneEquivFinTwo)]
          have h1 : ((g⁻¹ : SL(2, R)) : Matrix (Fin 2) (Fin 2) R) * g = 1 :=
            congrArg (Subtype.val : SL(2, R) → Matrix (Fin 2) (Fin 2) R) (inv_mul_cancel g)
          rw [h1]; ext a b
          simp [Matrix.submatrix_apply, Matrix.one_apply,
            sumFinOneEquivFinTwo.injective.eq_iff]⟩, by
      rw [TauCeti.GLSymplectic.mem_iff_mem_symplecticGroup, SymplecticGroup.mem_iff]
      have hdet : g.val 0 0 * g.val 1 1 - g.val 0 1 * g.val 1 0 = 1 := by
        have hg := g.property; rw [Matrix.det_fin_two] at hg; exact hg
      ext a b; rcases a with i | i <;> rcases b with j | j <;> fin_cases i <;> fin_cases j <;>
        simp only [Matrix.mul_apply, Fintype.sum_sum_type, Fin.sum_univ_one,
          Matrix.transpose_apply, Matrix.J, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Matrix.neg_apply,
          Matrix.one_apply_eq, Matrix.submatrix_apply, sumFinOneEquivFinTwo, Equiv.coe_fn_mk,
          mul_zero, add_zero, zero_add, mul_neg, mul_one]
      · ring
      · linear_combination -hdet
      · linear_combination hdet
      · ring ⟩
  left_inv γ := Subtype.ext (Units.ext (Matrix.ext fun a b ↦ by
    change ((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
      (sumFinOneEquivFinTwo.symm (sumFinOneEquivFinTwo a))
      (sumFinOneEquivFinTwo.symm (sumFinOneEquivFinTwo b)) = _
    simp))
  right_inv g := Subtype.ext (Matrix.ext fun a b ↦ by
    change (g : Matrix (Fin 2) (Fin 2) R)
      (sumFinOneEquivFinTwo (sumFinOneEquivFinTwo.symm a))
      (sumFinOneEquivFinTwo (sumFinOneEquivFinTwo.symm b)) = _
    simp)
  map_mul' γ₁ γ₂ := by
    apply Subtype.ext
    change (((γ₁ * γ₂ : TauCeti.GLSymplectic (Fin 1) R) : GL (Fin 1 ⊕ Fin 1) R) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
      sumFinOneEquivFinTwo.symm sumFinOneEquivFinTwo.symm =
      (((γ₁ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
          sumFinOneEquivFinTwo.symm sumFinOneEquivFinTwo.symm) *
        (((γ₂ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R).submatrix
          sumFinOneEquivFinTwo.symm sumFinOneEquivFinTwo.symm)
    rw [Matrix.submatrix_mul_equiv (e₂ := sumFinOneEquivFinTwo.symm)]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_apply_zero_zero (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin 1) R) :
    (spFinOneEquivSL2 R γ : Matrix (Fin 2) (Fin 2) R) 0 0 =
      ((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
        (.inl 0) (.inl 0) := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_apply_zero_one (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin 1) R) :
    (spFinOneEquivSL2 R γ : Matrix (Fin 2) (Fin 2) R) 0 1 =
      ((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
        (.inl 0) (.inr 0) := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_apply_one_zero (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin 1) R) :
    (spFinOneEquivSL2 R γ : Matrix (Fin 2) (Fin 2) R) 1 0 =
      ((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
        (.inr 0) (.inl 0) := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_apply_one_one (R : Type*) [CommRing R]
    (γ : TauCeti.GLSymplectic (Fin 1) R) :
    (spFinOneEquivSL2 R γ : Matrix (Fin 2) (Fin 2) R) 1 1 =
      ((γ : GL (Fin 1 ⊕ Fin 1) R) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R)
        (.inr 0) (.inr 0) := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_symm_apply_inl_inl (R : Type*) [CommRing R] (g : SL(2, R)) :
    (((spFinOneEquivSL2 R).symm g : GL (Fin 1 ⊕ Fin 1) R) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (.inl 0) (.inl 0) =
      (g : Matrix (Fin 2) (Fin 2) R) 0 0 := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_symm_apply_inl_inr (R : Type*) [CommRing R] (g : SL(2, R)) :
    (((spFinOneEquivSL2 R).symm g : GL (Fin 1 ⊕ Fin 1) R) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (.inl 0) (.inr 0) =
      (g : Matrix (Fin 2) (Fin 2) R) 0 1 := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_symm_apply_inr_inl (R : Type*) [CommRing R] (g : SL(2, R)) :
    (((spFinOneEquivSL2 R).symm g : GL (Fin 1 ⊕ Fin 1) R) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (.inr 0) (.inl 0) =
      (g : Matrix (Fin 2) (Fin 2) R) 1 0 := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

@[simp, grind =]
theorem spFinOneEquivSL2_symm_apply_inr_inr (R : Type*) [CommRing R] (g : SL(2, R)) :
    (((spFinOneEquivSL2 R).symm g : GL (Fin 1 ⊕ Fin 1) R) :
      Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) R) (.inr 0) (.inr 0) =
      (g : Matrix (Fin 2) (Fin 2) R) 1 1 := by
  simp [spFinOneEquivSL2, sumFinOneEquivFinTwo]; rfl

/-- Canonical equivalence `ℍ_{Fin 1} ≃ ℍ` sending `τ ↦ τ 0 0`. -/
@[expose] def siegelFinOneEquivUpperHalfPlane :
    Matrix.SiegelUpperHalfSpace (Fin 1) ≃ UpperHalfPlane where
  toFun τ := ⟨τ.val 0 0, by simpa [Matrix.SiegelUpperHalfSpace.im_def] using τ.posDef_im.diag_pos⟩
  invFun z :=
    { val := Matrix.of fun _ _ ↦ (z : ℂ)
      isSymm := Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl
      posDef_im := by
        refine Matrix.PosDef.of_dotProduct_mulVec_pos
          (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
          fun x hx ↦ ?_
        have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
        simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
          UpperHalfPlane.coe_im, star_trivial]
        nlinarith [mul_self_pos.mpr hx0, z.im_pos] }
  left_inv τ := by ext1; ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := by ext; rfl

@[simp, grind =]
theorem siegelFinOneEquivUpperHalfPlane_apply (τ : Matrix.SiegelUpperHalfSpace (Fin 1)) :
    (siegelFinOneEquivUpperHalfPlane τ : ℂ) = τ.val 0 0 := rfl

@[simp, grind =]
theorem siegelFinOneEquivUpperHalfPlane_symm_val (z : ℍ) (i j : Fin 1) :
    (siegelFinOneEquivUpperHalfPlane.symm z).val i j = (z : ℂ) := rfl

private lemma map_spFinOneEquivSL2_int (γ : TauCeti.GLSymplectic (Fin 1) ℤ) :
    (spFinOneEquivSL2 ℝ (TauCeti.GLSymplectic.map (Fin 1) (Int.castRingHom ℝ) γ)) =
      (spFinOneEquivSL2 ℤ γ).map (Int.castRingHom ℝ) := by
  ext i j
  rw [show (spFinOneEquivSL2 ℝ (TauCeti.GLSymplectic.map (Fin 1) (Int.castRingHom ℝ) γ) :
      Matrix (Fin 2) (Fin 2) ℝ) i j =
      ((TauCeti.GLSymplectic.map (Fin 1) (Int.castRingHom ℝ) γ : GL (Fin 1 ⊕ Fin 1) ℝ) :
        Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ)
        (sumFinOneEquivFinTwo.symm i) (sumFinOneEquivFinTwo.symm j) from rfl]
  rw [TauCeti.GLSymplectic.coe_map]
  rfl

/-- Compatibility of `siegelFinOneEquivUpperHalfPlane` with `spFinOneEquivSL2` action and
automorphy factor determinant. -/
theorem siegelFinOneEquivUpperHalfPlane_smul (γ : TauCeti.GLSymplectic (Fin 1) ℝ)
    (τ : Matrix.SiegelUpperHalfSpace (Fin 1)) :
    siegelFinOneEquivUpperHalfPlane (γ • τ) =
      Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℝ γ) •
        siegelFinOneEquivUpperHalfPlane τ ∧
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix (Fin 1) (Fin 1) ℂ).det =
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℝ γ))
          (siegelFinOneEquivUpperHalfPlane τ) := by
  have hden :
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix (Fin 1) (Fin 1) ℂ) 0 0 =
        UpperHalfPlane.denom (Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℝ γ))
          (siegelFinOneEquivUpperHalfPlane τ) := by
    rw [Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, Matrix.siegelDenom_def]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.toBlocks₂₁,
      Matrix.toBlocks₂₂, Matrix.of_apply, Fin.sum_univ_one, UpperHalfPlane.denom,
      Matrix.SpecialLinearGroup.mapGL_coe_matrix]
    rfl
  refine ⟨?_, (Matrix.det_unique _).trans hden⟩
  ext1
  have hinv : ((Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ :
      Matrix (Fin 1) (Fin 1) ℂ)⁻¹) 0 0 =
      ((Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix (Fin 1) (Fin 1) ℂ) 0 0)⁻¹ := by
    have hmul := congrFun (congrFun (Matrix.nonsing_inv_mul
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ : Matrix (Fin 1) (Fin 1) ℂ)
      (Matrix.SiegelUpperHalfSpace.automorphyFactor γ τ).det.isUnit) 0) 0
    simp only [Matrix.mul_apply, Fin.sum_univ_one, Matrix.one_apply_eq] at hmul
    exact eq_inv_of_mul_eq_one_left hmul
  rw [siegelFinOneEquivUpperHalfPlane_apply, Matrix.SiegelUpperHalfSpace.val_smul,
    Matrix.siegelTransform_def, Matrix.mul_apply, Fin.sum_univ_one,
    ← Matrix.SiegelUpperHalfSpace.coe_automorphyFactor, hinv, hden]
  have hnum : ((γ : GL (Fin 1 ⊕ Fin 1) ℝ) : Matrix (Fin 1 ⊕ Fin 1) (Fin 1 ⊕ Fin 1) ℝ).siegelNumer
      τ.val 0 0 =
      ((spFinOneEquivSL2 ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) 0 0 : ℂ) * τ.val 0 0 +
        ((spFinOneEquivSL2 ℝ γ : Matrix (Fin 2) (Fin 2) ℝ) 0 1 : ℂ) := by
    rw [Matrix.siegelNumer_def]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply, Matrix.toBlocks₁₁,
      Matrix.toBlocks₁₂, Matrix.of_apply, Fin.sum_univ_one]
    rfl
  rw [hnum, ← div_eq_mul_inv, UpperHalfPlane.coe_smul_of_det_pos (by simp)]
  rfl

/-- Genus-`1` scalar Siegel slash agrees with classical `SL(2, ℝ)` slash along
`siegelFinOneEquivUpperHalfPlane`. -/
theorem siegelScalarSlash_finOne_eq (k : ℤ) (γ : TauCeti.GLSymplectic (Fin 1) ℝ)
    (f : UpperHalfPlane → ℂ) :
    siegelScalarSlash k γ (f ∘ siegelFinOneEquivUpperHalfPlane) =
      (f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℝ γ))) ∘
        siegelFinOneEquivUpperHalfPlane := by
  ext τ; have hact := siegelFinOneEquivUpperHalfPlane_smul γ τ
  simp only [siegelScalarSlash_apply, Function.comp_apply, hact.1, hact.2, ModularForm.slash_def,
    Matrix.SpecialLinearGroup.det_mapGL, UpperHalfPlane.σ]
  simp [mul_comm]

private noncomputable def symmFinOneCLE : siegelSymmSubmodule (Fin 1) ≃L[ℂ] ℂ where
  toFun M := M.val 0 0
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := ⟨fun _ _ ↦ z, Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl⟩
  left_inv M := by ext i j; fin_cases i; fin_cases j; rfl
  right_inv _ := rfl
  continuous_toFun :=
    ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ ℂ) 0).comp
      ((ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 1 ↦ Fin 1 → ℂ) 0).comp
        (siegelSymmSubmodule (Fin 1)).subtype.toContinuousLinearMap)).continuous
  continuous_invFun := by
    let l : ℂ →ₗ[ℂ] siegelSymmSubmodule (Fin 1) :=
      { toFun := fun z ↦ ⟨fun _ _ ↦ z, Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl⟩
        map_add' := fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ rfl }
    exact l.continuous_of_finiteDimensional

private lemma mem_siegelOpenDomain_finOne_iff (M : siegelSymmSubmodule (Fin 1)) :
    M ∈ siegelOpenDomain (Fin 1) ↔ 0 < (symmFinOneCLE M).im := by
  rw [mem_siegelOpenDomain_iff]
  constructor
  · intro h; exact h.diag_pos (i := 0)
  · intro h
    refine Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
      fun x hx ↦ ?_
    have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
    simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
      star_trivial]
    have him : (M.val 0 0).im = (symmFinOneCLE M).im := rfl
    rw [him]; nlinarith [mul_self_pos.mpr hx0]

/-- Genus-one holomorphicity equivalence between `ℍ_{Fin 1}` and `ℍ`. -/
theorem isSiegelHolomorphic_finOne_iff (f : UpperHalfPlane → ℂ) :
    IsSiegelHolomorphic (f ∘ siegelFinOneEquivUpperHalfPlane) ↔ MDiff f := by
  rw [UpperHalfPlane.mdifferentiable_iff, isSiegelHolomorphic_def]
  have hm1 : Set.MapsTo symmFinOneCLE (siegelOpenDomain (Fin 1)) UpperHalfPlane.upperHalfPlaneSet :=
    fun M hM ↦ (mem_siegelOpenDomain_finOne_iff M).mp hM
  have hm2 : Set.MapsTo symmFinOneCLE.symm UpperHalfPlane.upperHalfPlaneSet
      (siegelOpenDomain (Fin 1)) := fun z hz ↦ (mem_siegelOpenDomain_finOne_iff _).mpr hz
  have hc1 : Set.EqOn (siegelExtend (f ∘ siegelFinOneEquivUpperHalfPlane))
      ((f ∘ UpperHalfPlane.ofComplex) ∘ symmFinOneCLE) (siegelOpenDomain (Fin 1)) := fun M hM ↦ by
    have hz : 0 < (symmFinOneCLE M).im := (mem_siegelOpenDomain_finOne_iff M).mp hM
    rw [siegelExtend_apply_mem _ hM]
    simp only [Function.comp_apply, UpperHalfPlane.ofComplex_apply_of_im_pos hz]
    rfl
  have hc2 : Set.EqOn (f ∘ UpperHalfPlane.ofComplex)
      (siegelExtend (f ∘ siegelFinOneEquivUpperHalfPlane) ∘ symmFinOneCLE.symm)
      UpperHalfPlane.upperHalfPlaneSet := fun z hz ↦ by
    simp only [Function.comp_apply]
    exact (hc1 (hm2 hz)).symm.trans (by simp [symmFinOneCLE])
  exact ⟨fun h ↦ (h.comp symmFinOneCLE.symm.differentiable.differentiableOn hm2).congr hc2,
    fun h ↦ (h.comp symmFinOneCLE.differentiable.differentiableOn hm1).congr hc1⟩

private lemma periodic_one_of_slash_eq {f : UpperHalfPlane → ℂ} {k : ℤ}
    (h : f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = f) :
    Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1 := by
  refine UpperHalfPlane.periodic_comp_ofComplex fun z ↦ ?_
  have hT := congrFun h z
  have hSL :
      f ∣[k] (Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T) = f ∣[k] ModularGroup.T := rfl
  rw [hSL, ModularForm.SL_slash_apply, UpperHalfPlane.modular_T_smul z] at hT
  have hden : UpperHalfPlane.denom ModularGroup.T z = 1 := by
    rw [UpperHalfPlane.denom]
    have h0 : ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 = 0 := by
      simp [ModularGroup.T]
    have h1 : ((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 1 = 1 := by
      simp [ModularGroup.T]
    change ((((ModularGroup.T : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 0 : ℝ) : ℂ) *
        (z : ℂ) +
      ((((ModularGroup.T : SL(2, ℤ)) :
        Matrix (Fin 2) (Fin 2) ℤ) 1 1 : ℝ) : ℂ) = 1
    rw [h0, h1]; simp
  rw [hden, _root_.one_zpow, mul_one] at hT
  simpa [UpperHalfPlane.coe_vadd] using hT

private lemma isBoundedOnSiegelStrip_finOne_iff {f : UpperHalfPlane → ℂ}
    (hf_cont : Continuous f) (hf_per : Function.Periodic (f ∘ UpperHalfPlane.ofComplex) 1) :
    IsBoundedOnSiegelStrip (f ∘ siegelFinOneEquivUpperHalfPlane) ↔ IsBoundedAtImInfty f := by
  rw [UpperHalfPlane.isBoundedAtImInfty_iff]
  constructor
  · intro h
    let Y₀ : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    have hY₀ : Y₀.PosDef := by
      refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
        fun x hx ↦ ?_
      have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Y₀, Matrix.of_apply, star_trivial]
      nlinarith [mul_self_pos.mpr hx0]
    obtain ⟨C, hC⟩ := h Y₀ hY₀
    refine ⟨C, 1, fun z hz ↦ ?_⟩
    have hpos : ((siegelFinOneEquivUpperHalfPlane.symm z).im - Y₀).PosSemidef := by
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
        (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
        fun x ↦ ?_
      simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.sub_apply,
        Matrix.SiegelUpperHalfSpace.im_def, Matrix.map_apply,
        siegelFinOneEquivUpperHalfPlane_symm_val, UpperHalfPlane.coe_im, Y₀, Matrix.of_apply,
        star_trivial]
      nlinarith [sq_nonneg (x 0)]
    simpa using hC (siegelFinOneEquivUpperHalfPlane.symm z) hpos
  · intro h Y₀ hY₀
    let y₀ : ℝ := Y₀ 0 0; have hy₀ : 0 < y₀ := hY₀.diag_pos (i := 0)
    obtain ⟨C₁, A, hA⟩ := h; let A' := max A y₀
    let S : Set {p : ℝ × ℝ // 0 < p.2} := {p | p.val.1 ∈ Set.Icc 0 1 ∧ p.val.2 ∈ Set.Icc y₀ A'}
    have hS : IsCompact S := by
      let φ : {p : ℝ × ℝ // p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc y₀ A'} → {p : ℝ × ℝ // 0 < p.2} :=
        fun p ↦ ⟨p.val, lt_of_lt_of_le hy₀ p.property.2.1⟩
      have : CompactSpace {p : ℝ × ℝ // p ∈ Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc y₀ A'} :=
        isCompact_iff_compactSpace.mp (isCompact_Icc.prod isCompact_Icc)
      rw [show S = Set.range φ from by
        ext p; exact ⟨fun hp ↦ ⟨⟨p.val, hp⟩, Subtype.ext rfl⟩, fun ⟨q, hq⟩ ↦ hq ▸ q.property⟩]
      exact isCompact_range (continuous_subtypeVal.subtype_mk _)
    let g : {p : ℝ × ℝ // 0 < p.2} → ℂ := fun p ↦
      f (UpperHalfPlane.ofComplex (p.val.1 + Complex.I * p.val.2))
    have hg_cont : Continuous g := continuous_iff_continuousAt.mpr fun p ↦
      (hf_cont.continuousAt.comp (UpperHalfPlane.contMDiffAt_ofComplex (n := ⊤)
        (by simpa using p.property)).continuousAt).comp
        (by fun_prop : ContinuousAt (fun q : {p : ℝ × ℝ // 0 < p.2} ↦
          (q.val.1 : ℂ) + Complex.I * (q.val.2 : ℂ)) p)
    obtain ⟨C₂, hC₂⟩ := (hS.image hg_cont.norm).bddAbove
    refine ⟨max C₁ C₂, fun τ hτ ↦ ?_⟩
    have hτ_im : y₀ ≤ (siegelFinOneEquivUpperHalfPlane τ).im := by
      have hd := hτ.diag_nonneg (i := 0)
      simp only [Matrix.sub_apply, Matrix.SiegelUpperHalfSpace.im_def, Matrix.map_apply] at hd
      exact sub_nonneg.mp hd
    let z := siegelFinOneEquivUpperHalfPlane τ; change ‖f z‖ ≤ max C₁ C₂
    by_cases hA_le : A ≤ z.im
    · exact (hA z hA_le).trans (le_max_left _ _)
    · have hz_le : z.im ≤ A' := (le_of_not_ge hA_le).trans (le_max_left _ _)
      let n : ℤ := ⌊z.re⌋; let x' : ℝ := z.re - n
      have hx' : x' ∈ Set.Icc 0 1 := ⟨sub_nonneg.mpr (Int.floor_le z.re),
        by linarith [Int.lt_floor_add_one z.re]⟩
      have hzim_pos : 0 < z.im := lt_of_lt_of_le hy₀ hτ_im
      have hper_z := hf_per.int_mul n ((x' : ℂ) + Complex.I * (z.im : ℂ))
      have hx'_eq : (x' : ℂ) + Complex.I * (z.im : ℂ) + (n : ℂ) * 1 = (z : ℂ) := by
        apply Complex.ext <;> simp [x']
      change f (UpperHalfPlane.ofComplex ((x' : ℂ) + Complex.I * (z.im : ℂ) + (n : ℂ) * 1)) =
        f (UpperHalfPlane.ofComplex ((x' : ℂ) + Complex.I * (z.im : ℂ))) at hper_z
      rw [hx'_eq, UpperHalfPlane.ofComplex_apply] at hper_z
      rw [hper_z]
      exact (hC₂ ⟨⟨(x', z.im), hzim_pos⟩, ⟨hx', ⟨hτ_im, hz_le⟩⟩, rfl⟩).trans (le_max_right _ _)

/-- **Genus-$1$ equivalence for Siegel modular forms**:
`ScalarSiegelModularForm (Fin 1) k ⊤ ≃ₗ[ℂ] ModularForm 𝒮ℒ k`. -/
noncomputable def scalarSiegelFinOneEquivModularForm (k : ℤ) :
    ScalarSiegelModularForm (Fin 1) k ⊤ ≃ₗ[ℂ] ModularForm 𝒮ℒ k where
  toFun F :=
    { toFun := F ∘ siegelFinOneEquivUpperHalfPlane.symm
      slash_action_eq' := fun γ hγ ↦ by
        obtain ⟨δ, rfl⟩ := hγ
        let δ' : TauCeti.GLSymplectic (Fin 1) ℤ := (spFinOneEquivSL2 ℤ).symm δ
        have hs := F.slash_eq' δ' (Subgroup.mem_top δ')
        have hinv : F.toFun = (F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∘
            siegelFinOneEquivUpperHalfPlane := by ext τ; simp; rfl
        rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def] at hs
        have heq := siegelScalarSlash_finOne_eq k
          (TauCeti.GLSymplectic.map (Fin 1) (Int.castRingHom ℝ) δ')
          (F ∘ siegelFinOneEquivUpperHalfPlane.symm)
        rw [map_spFinOneEquivSL2_int, show spFinOneEquivSL2 ℤ δ' = δ by simp [δ'], ← hinv] at heq
        rw [hs] at heq
        ext z
        have heqz := congrFun heq.symm (siegelFinOneEquivUpperHalfPlane.symm z)
        change ((F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∣[k]
          Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ))) z =
          F (siegelFinOneEquivUpperHalfPlane.symm z) at heqz
        have hcoe : Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) =
            Matrix.SpecialLinearGroup.mapGL ℝ δ := rfl
        rwa [hcoe] at heqz
      holo' := by
        have hinv : F.toFun = (F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∘
            siegelFinOneEquivUpperHalfPlane := by ext τ; simp; rfl
        exact (isSiegelHolomorphic_finOne_iff _).mp (hinv ▸ F.holo')
      bdd_at_cusps' := fun {c} hc ↦ by
        have hslash : ∀ γ ∈ 𝒮ℒ, (F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∣[k] γ =
            F ∘ siegelFinOneEquivUpperHalfPlane.symm := fun γ hγ ↦ by
          obtain ⟨δ, rfl⟩ := hγ
          let δ' : TauCeti.GLSymplectic (Fin 1) ℤ := (spFinOneEquivSL2 ℤ).symm δ
          have hs := F.slash_eq' δ' (Subgroup.mem_top δ')
          have hinv : F.toFun = (F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∘
              siegelFinOneEquivUpperHalfPlane := by ext τ; simp; rfl
          rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def] at hs
          have heq := siegelScalarSlash_finOne_eq k
            (TauCeti.GLSymplectic.map (Fin 1) (Int.castRingHom ℝ) δ')
            (F ∘ siegelFinOneEquivUpperHalfPlane.symm)
          rw [map_spFinOneEquivSL2_int, show spFinOneEquivSL2 ℤ δ' = δ by simp [δ'], ← hinv] at heq
          rw [hs] at heq
          ext z
          have heqz := congrFun heq.symm (siegelFinOneEquivUpperHalfPlane.symm z)
          change ((F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∣[k]
            Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ))) z =
            F (siegelFinOneEquivUpperHalfPlane.symm z) at heqz
          have hcoe : Matrix.SpecialLinearGroup.mapGL ℝ (δ.map (Int.castRingHom ℝ)) =
              Matrix.SpecialLinearGroup.mapGL ℝ δ := rfl
          rwa [hcoe] at heqz
        have hbdd := F.bdd_at_cusps' 1
        have hinv : F.toFun = (F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∘
            siegelFinOneEquivUpperHalfPlane := by ext τ; simp; rfl
        rw [hinv, siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def,
          siegelScalarSlash_finOne_eq, map_spFinOneEquivSL2_int, map_one, map_one,
          map_one, SlashAction.slash_one] at hbdd
        have hhol : MDiff (F ∘ siegelFinOneEquivUpperHalfPlane.symm) :=
          (isSiegelHolomorphic_finOne_iff _).mp (hinv ▸ F.holo')
        have hbdd_inf := (isBoundedOnSiegelStrip_finOne_iff hhol.continuous
          (periodic_one_of_slash_eq (hslash _ ⟨ModularGroup.T, rfl⟩))).mp hbdd
        rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
        rw [OnePoint.isBoundedAt_iff_forall_SL2Z hc]
        intro γ _
        change IsBoundedAtImInfty
          ((F ∘ siegelFinOneEquivUpperHalfPlane.symm) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ γ)
        rw [hslash _ ⟨γ, rfl⟩]; exact hbdd_inf }
  map_add' _ _ := by ext; rfl
  map_smul' _ _ := by ext; rfl
  invFun f :=
    { toFun := f ∘ siegelFinOneEquivUpperHalfPlane
      holo' := (isSiegelHolomorphic_finOne_iff f).mpr f.holo'
      slash_eq' := fun γ _ ↦ by
        rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def,
          siegelScalarSlash_finOne_eq, map_spFinOneEquivSL2_int]
        ext τ; exact congrFun (f.slash_action_eq' _ ⟨spFinOneEquivSL2 ℤ γ, rfl⟩) _
      bdd_at_cusps' := fun δ Y₀ hY₀ ↦ by
        rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def,
          siegelScalarSlash_finOne_eq, map_spFinOneEquivSL2_int]
        have hper : Function.Periodic ((f ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ
            (spFinOneEquivSL2 ℤ δ)) ∘ UpperHalfPlane.ofComplex) 1 := by
          refine periodic_one_of_slash_eq (k := k) ?_
          rw [← SlashAction.slash_mul]
          have hconj : Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℤ δ) *
              Matrix.SpecialLinearGroup.mapGL ℝ ModularGroup.T =
              Matrix.SpecialLinearGroup.mapGL ℝ ((spFinOneEquivSL2 ℤ δ) * ModularGroup.T *
                (spFinOneEquivSL2 ℤ δ)⁻¹) *
                Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℤ δ) := by
            simp [← map_mul, mul_assoc]
          rw [hconj, SlashAction.slash_mul]
          exact congrArg (· ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℤ δ))
            (f.slash_action_eq' _ ⟨_, rfl⟩)
        exact (isBoundedOnSiegelStrip_finOne_iff (f.holo'.slash k _).continuous hper).mpr
          (ModularFormClass.bdd_at_infty_slash f (spFinOneEquivSL2 ℤ δ)) Y₀ hY₀ }
  left_inv F := by ext τ; change F _ = F _; simp
  right_inv f := by ext z; change f _ = f _; simp

@[simp, grind =]
theorem scalarSiegelFinOneEquivModularForm_apply (k : ℤ)
    (F : ScalarSiegelModularForm (Fin 1) k ⊤) (z : ℍ) :
    scalarSiegelFinOneEquivModularForm k F z = F (siegelFinOneEquivUpperHalfPlane.symm z) := by
  simp [scalarSiegelFinOneEquivModularForm]; rfl

@[simp, grind =]
theorem scalarSiegelFinOneEquivModularForm_symm_apply (k : ℤ)
    (f : ModularForm 𝒮ℒ k) (τ : Matrix.SiegelUpperHalfSpace (Fin 1)) :
    (scalarSiegelFinOneEquivModularForm k).symm f τ = f (siegelFinOneEquivUpperHalfPlane τ) := by
  simp [scalarSiegelFinOneEquivModularForm]; rfl

private lemma qExpansion_coeff_zero_of_siegelCusp {k : ℤ}
    (F : ScalarSiegelCuspForm (Fin 1) k ⊤) :
    (UpperHalfPlane.qExpansion 1
      (scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm)).coeff 0 = 0 := by
  let M := scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm
  have hanal := ModularFormClass.analyticAt_cuspFunction_zero M one_pos one_mem_strictPeriods_SL
  have hper := SlashInvariantFormClass.periodic_comp_ofComplex M one_mem_strictPeriods_SL
  rw [UpperHalfPlane.qExpansion_coeff_zero one_pos hanal hper]
  obtain ⟨h, a, ⟨hh, _, ha_sum⟩, hp⟩ := F.cusp_fourier' 1
  have hhQ : (h : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
  have hhR : (0 : ℝ) < (h : ℝ) := Nat.cast_pos.mpr hh
  let scaleH : Matrix.SiegelUpperHalfSpace (Fin 1) → Matrix.SiegelUpperHalfSpace (Fin 1) :=
    fun τ ↦ siegelFinOneEquivUpperHalfPlane.symm
      ⟨(h : ℂ) * (siegelFinOneEquivUpperHalfPlane τ : ℂ), by
        rw [Complex.mul_im, Complex.natCast_re, Complex.natCast_im, zero_mul, add_zero]
        exact mul_pos hhR (siegelFinOneEquivUpperHalfPlane τ).im_pos⟩
  let G : Matrix.SiegelUpperHalfSpace (Fin 1) → ℂ := fun τ ↦ F.toFun (scaleH τ)
  let b : Matrix (Fin 1) (Fin 1) ℚ → ℂ := fun S ↦ a ((h : ℚ)⁻¹ • S)
  let eqv : Matrix (Fin 1) (Fin 1) ℚ ≃ Matrix (Fin 1) (Fin 1) ℚ :=
    { toFun := fun T ↦ (h : ℚ) • T
      invFun := fun S ↦ (h : ℚ)⁻¹ • S
      left_inv := fun T ↦ inv_smul_smul₀ hhQ T
      right_inv := fun S ↦ smul_inv_smul₀ hhQ S }
  have hb_pos : ∀ S, b S ≠ 0 → IsHalfIntegralPosDef S := fun S hS ↦ by
    simpa [smul_inv_smul₀ hhQ] using hp ((h : ℚ)⁻¹ • S) hS
  have hG_sum : ∀ τ', HasSum (fun S : Matrix (Fin 1) (Fin 1) ℚ ↦
      Complex.exp (2 * Real.pi * Complex.I * ((S.map (Rat.cast : ℚ → ℂ)) * τ'.val).trace) •
        b S) (G τ') := fun τ' ↦ by
    have hhas := ha_sum (scaleH τ')
    rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def, map_one,
      siegelScalarSlash_one] at hhas
    refine (eqv.hasSum_iff.mp ?_)
    refine hhas.congr_fun fun T ↦ ?_
    have hb_eq : b (eqv T) = a T := by simp [b, eqv, inv_smul_smul₀ hhQ]
    have htr : (((eqv T).map (Rat.cast : ℚ → ℂ)) * τ'.val).trace =
        ((T.map (Rat.cast : ℚ → ℂ)) * (scaleH τ').val).trace := by
      simp only [eqv, Equiv.coe_fn_mk, Matrix.trace, Fin.sum_univ_one, Matrix.diag_apply,
        Matrix.mul_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul, Rat.cast_mul,
        Rat.cast_natCast, scaleH, siegelFinOneEquivUpperHalfPlane_symm_val,
        siegelFinOneEquivUpperHalfPlane_apply]
      ring
    simp only [Function.comp_apply, hb_eq, htr]
  have hG_exp : HasSiegelFourierExpansion G b :=
    ⟨fun S hS ↦ (hb_pos S hS).isHalfIntegralPosSemidef, hG_sum⟩
  let g0_τ : Matrix.SiegelUpperHalfSpace (Fin 0) :=
    ⟨Matrix.of fun _ _ ↦ 0, isSymm_zero, Matrix.PosDef.of_dotProduct_mulVec_pos
      (isHermitian_iff_isSymm.mpr isSymm_zero) (fun x hx ↦ (hx (Subsingleton.elim x 0)).elim)⟩
  have habs : ∀ τ' : Matrix.SiegelUpperHalfSpace (Fin 0),
      Summable fun S : Matrix (Fin 1) (Fin 1) ℚ ↦
        ‖Complex.exp (2 * Real.pi * Complex.I *
          ((S.map (Rat.cast : ℚ → ℂ)) * (diagBlock τ' UpperHalfPlane.I).val).trace) • b S‖ :=
    fun τ' ↦ summable_norm_iff.mpr (hG_sum (diagBlock τ' UpperHalfPlane.I)).summable
  have hphi := hasSiegelPhiLimit_of_hasSiegelFourierExpansion hG_exp habs g0_τ
  have hzero_phi : (∑' T' : Matrix (Fin 0) (Fin 0) ℚ,
      Complex.exp (2 * Real.pi * Complex.I * ((T'.map (Rat.cast : ℚ → ℂ)) * g0_τ.val).trace) •
        b (blockDiagMat T' 0)) = 0 := by
    have hzero_term : ∀ T' : Matrix (Fin 0) (Fin 0) ℚ,
        Complex.exp (2 * Real.pi * Complex.I * ((T'.map (Rat.cast : ℚ → ℂ)) * g0_τ.val).trace) •
          b (blockDiagMat T' 0) = 0 := fun T' ↦ by
      have hb0 : b (blockDiagMat T' 0) = 0 := by
        by_contra hne
        have hpos := (hb_pos _ hne).2.diag_pos (i := Fin.last 0)
        have hzero0 : blockDiagMat T' (0 : ℚ) (Fin.last 0) (Fin.last 0) = 0 :=
          blockDiagMat_last_last T' (0 : ℚ)
        change (0 : ℝ) < ((blockDiagMat T' (0 : ℚ) (Fin.last 0) (Fin.last 0) : ℚ) : ℝ) at hpos
        rw [hzero0, Rat.cast_zero] at hpos
        exact lt_irrefl 0 hpos
      rw [hb0, smul_zero]
    simp_rw [hzero_term]; exact tsum_zero
  have hG_tend_0 : Tendsto (fun s : ℝ ↦
      G (diagBlock g0_τ (UpperHalfPlane.ofComplex (Complex.I * (s : ℂ))))) atTop (𝓝 0) :=
    hzero_phi ▸ hphi
  have hdiv : Tendsto (fun t : ℝ ↦ t / (h : ℝ)) atTop atTop :=
    Filter.Tendsto.atTop_div_const hhR tendsto_id
  have hM_tend_0 : Tendsto (fun t : ℝ ↦ M (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
      atTop (𝓝 0) := by
    refine (hG_tend_0.comp hdiv).congr' ?_
    filter_upwards [Filter.eventually_ge_atTop ((h : ℝ) * 1)] with t ht
    have hs_pos : (0 : ℝ) < t / (h : ℝ) := div_pos (lt_of_lt_of_le (by positivity) ht) hhR
    have ht_pos : (0 : ℝ) < t := lt_of_lt_of_le (by positivity) ht
    have hof_s : ((UpperHalfPlane.ofComplex (Complex.I * ((t / (h : ℝ) : ℝ) : ℂ)) : ℍ) : ℂ) =
        Complex.I * ((t / (h : ℝ) : ℝ) : ℂ) :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using hs_pos))
    have hof_t : ((UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ) =
        Complex.I * (t : ℂ) :=
      congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (by simpa using ht_pos))
    have harg : scaleH (diagBlock g0_τ
          (UpperHalfPlane.ofComplex (Complex.I * ((t / (h : ℝ) : ℝ) : ℂ)))) =
        siegelFinOneEquivUpperHalfPlane.symm
          (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))) := by
      ext1; ext i j; fin_cases i; fin_cases j
      simp only [scaleH, siegelFinOneEquivUpperHalfPlane_symm_val,
        siegelFinOneEquivUpperHalfPlane_apply]
      change (h : ℂ) * blockDiagMat g0_τ.val
        ((UpperHalfPlane.ofComplex (Complex.I * ((t / (h : ℝ) : ℝ) : ℂ)) : ℍ) : ℂ)
        (Fin.last 0) (Fin.last 0) = ((UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)) : ℍ) : ℂ)
      rw [blockDiagMat_last_last, hof_s, hof_t]
      have hhC : (h : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hh.ne'
      push_cast
      field_simp [hhC]
    simp only [Function.comp_apply, G, M, scalarSiegelFinOneEquivModularForm_apply, harg]; rfl
  have hM_tend_val : Tendsto (fun t : ℝ ↦ M (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))))
      atTop (𝓝 (UpperHalfPlane.valueAtInfty M)) := by
    have ht_q : Tendsto (fun t : ℝ ↦ UpperHalfPlane.ofComplex (Complex.I * (t : ℂ)))
        atTop UpperHalfPlane.atImInfty := by
      rw [UpperHalfPlane.atImInfty, Filter.tendsto_comap_iff]
      refine Filter.tendsto_atTop.mpr fun b ↦ Filter.eventually_atTop.mpr ⟨max b 1, fun t ht ↦ ?_⟩
      have him : (0 : ℝ) < (Complex.I * (t : ℂ)).im := by
        simp only [Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im,
          mul_zero, one_mul, zero_add]
        exact lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) ht)
      change b ≤ (UpperHalfPlane.ofComplex (Complex.I * (t : ℂ))).im
      rw [UpperHalfPlane.ofComplex_apply_of_im_pos him]
      have him_eq : (Complex.I * (t : ℂ)).im = t := by simp
      change b ≤ (Complex.I * (t : ℂ)).im
      rw [him_eq]
      exact le_trans (le_max_left _ _) ht
    rw [← UpperHalfPlane.qExpansion_coeff_zero one_pos hanal hper]
    exact (ModularFormClass.tendsto_atImInfty M one_pos one_mem_strictPeriods_SL).comp ht_q
  exact tendsto_nhds_unique hM_tend_val hM_tend_0

/-- **Genus-$1$ equivalence for Siegel cusp forms**:
`ScalarSiegelCuspForm (Fin 1) k ⊤ ≃ₗ[ℂ] CuspForm 𝒮ℒ k`. -/
noncomputable def scalarSiegelCuspFinOneEquivCuspForm (k : ℤ) :
    ScalarSiegelCuspForm (Fin 1) k ⊤ ≃ₗ[ℂ] CuspForm 𝒮ℒ k where
  toFun F := ModularForm.toCuspForm
    (scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm)
    (qExpansion_coeff_zero_of_siegelCusp F)
  map_add' F₁ F₂ := by
    ext z
    change scalarSiegelFinOneEquivModularForm k
        (F₁.toSiegelModularForm + F₂.toSiegelModularForm) z =
      scalarSiegelFinOneEquivModularForm k F₁.toSiegelModularForm z +
        scalarSiegelFinOneEquivModularForm k F₂.toSiegelModularForm z
    rw [map_add]; rfl
  map_smul' c F := by
    ext z
    change scalarSiegelFinOneEquivModularForm k (c • F.toSiegelModularForm) z =
      c * scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm z
    rw [map_smul]; rfl
  invFun f :=
    { toSiegelModularForm := (scalarSiegelFinOneEquivModularForm k).symm f.toModularFormₗ
      cusp_fourier' := fun δ ↦ by
        classical
        let a : Matrix (Fin 1) (Fin 1) ℚ → ℂ := fun T ↦
          if h : (∃ n : ℕ, 0 < n ∧ T = Matrix.of fun _ _ ↦ (n : ℚ)) then
            (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff h.choose
          else 0
        have hc0 : (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff 0 = 0 :=
          CuspFormClass.qExpansion_coeff_zero f one_pos one_mem_strictPeriods_SL
        have hp : ∀ T, a T ≠ 0 → IsHalfIntegralPosDef T := by
          intro T hT; dsimp only [a] at hT; split_ifs at hT with h
          · obtain ⟨n, hn, rfl⟩ := h
            refine ⟨⟨Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl, fun _ ↦ ⟨n, rfl⟩,
              fun _ _ ↦ ⟨2 * n, by simp [mul_comm]⟩⟩, ?_⟩
            refine Matrix.PosDef.of_dotProduct_mulVec_pos
              (isHermitian_iff_isSymm.mpr (Matrix.ext fun i j ↦ by fin_cases i; fin_cases j; rfl))
              fun x hx ↦ ?_
            have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (funext fun i ↦ by fin_cases i; exact h0)
            simp only [dotProduct, mulVec, Fin.sum_univ_one, Matrix.map_apply, Matrix.of_apply,
              star_trivial, Rat.cast_natCast]
            have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
            nlinarith [mul_self_pos.mpr hx0]
          · exact absurd rfl hT
        refine ⟨1, a, ⟨one_pos, fun T hT ↦ by simpa using (hp T hT).isHalfIntegralPosSemidef,
          fun τ ↦ ?_⟩, fun T hT ↦ by simpa using hp T hT⟩
        rw [siegelSlashInt_siegelScalarRep_eq, siegelScalarSlashInt_def]
        have hfn : ((scalarSiegelFinOneEquivModularForm k).symm f.toModularFormₗ).toFun =
            (f : ℍ → ℂ) ∘ siegelFinOneEquivUpperHalfPlane := rfl
        rw [hfn, siegelScalarSlash_finOne_eq, map_spFinOneEquivSL2_int]
        have hSL : (f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ (spFinOneEquivSL2 ℤ δ) =
            f := f.slash_action_eq' _ ⟨spFinOneEquivSL2 ℤ δ, rfl⟩
        have hSL' : ((f : ℍ → ℂ) ∣[k] Matrix.SpecialLinearGroup.mapGL ℝ
            (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (spFinOneEquivSL2 ℤ δ))) = f :=
          hSL
        rw [hSL']
        have hper := SlashInvariantFormClass.periodic_comp_ofComplex f one_mem_strictPeriods_SL
        have hq := UpperHalfPlane.hasSum_qExpansion one_pos hper f.holo'
          (ModularFormClass.bdd_at_infty f) (siegelFinOneEquivUpperHalfPlane τ)
        let emb : ℕ → Matrix (Fin 1) (Fin 1) ℚ := fun n ↦ Matrix.of fun _ _ ↦ (n : ℚ)
        have hemb_inj : Function.Injective emb := fun n₁ n₂ h ↦
          Nat.cast_injective (congrFun (congrFun h 0) 0)
        have hzero_out : ∀ T ∉ Set.range emb,
            Complex.exp (2 * Real.pi * Complex.I * ((T.map (Rat.cast : ℚ → ℂ)) * τ.val).trace) •
              a T = 0 := fun T hnot ↦ by
          have ha0 : a T = 0 := by
            dsimp only [a]; split_ifs with h
            · obtain ⟨n, _, rfl⟩ := h; exact absurd ⟨n, rfl⟩ hnot
            · rfl
          simp [ha0]
        refine (Function.Injective.hasSum_iff hemb_inj hzero_out).mp (hq.congr_fun fun n ↦ ?_)
        rcases eq_or_ne n 0 with rfl | hn
        · have ha0 : a (emb 0) = 0 := by
            dsimp only [a]; split_ifs with h
            · obtain ⟨m, hmpos, hm⟩ := h
              exact absurd (Nat.cast_injective (congrFun (congrFun hm 0) 0).symm) hmpos.ne'
            · rfl
          simp [hc0, ha0]
        · have hex : ∃ m : ℕ, 0 < m ∧ emb n = Matrix.of fun _ _ ↦ (m : ℚ) :=
            ⟨n, Nat.pos_of_ne_zero hn, rfl⟩
          have ha_n : a (emb n) = (UpperHalfPlane.qExpansion 1 (f : ℍ → ℂ)).coeff n := by
            dsimp only [a]; rw [dite_eq_left hex]
            rw [show hex.choose = n from
              Nat.cast_injective (congrFun (congrFun hex.choose_spec.2 0) 0).symm]
          have htr : (((emb n).map (Rat.cast : ℚ → ℂ)) * τ.val).trace =
              (n : ℂ) * (siegelFinOneEquivUpperHalfPlane τ : ℂ) := by
            simp [emb, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
              siegelFinOneEquivUpperHalfPlane_apply]
          have hqpow : Function.Periodic.qParam (1 : ℝ) (siegelFinOneEquivUpperHalfPlane τ) ^ n =
              Complex.exp (2 * Real.pi * Complex.I *
                (((emb n).map (Rat.cast : ℚ → ℂ)) * τ.val).trace) := by
            rw [htr, Function.Periodic.qParam, ← exp_natCast_mul]; simp; congr 1; ring
          dsimp only [Function.comp_apply]
          rw [ha_n, hqpow, smul_eq_mul, smul_eq_mul, mul_comm] }
  left_inv F := by
    ext τ
    change ((scalarSiegelFinOneEquivModularForm k).symm
      (ModularForm.toCuspForm (scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm)
        (qExpansion_coeff_zero_of_siegelCusp F)).toModularFormₗ) τ = F.toSiegelModularForm τ
    rw [scalarSiegelFinOneEquivModularForm_symm_apply]
    change (ModularForm.toCuspForm (scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm)
      (qExpansion_coeff_zero_of_siegelCusp F)) (siegelFinOneEquivUpperHalfPlane τ) = _
    change scalarSiegelFinOneEquivModularForm k F.toSiegelModularForm
      (siegelFinOneEquivUpperHalfPlane τ) = _
    rw [scalarSiegelFinOneEquivModularForm_apply]
    simp
  right_inv f := by
    ext z
    change scalarSiegelFinOneEquivModularForm k
      ((scalarSiegelFinOneEquivModularForm k).symm f.toModularFormₗ) z = f z
    rw [scalarSiegelFinOneEquivModularForm_apply, scalarSiegelFinOneEquivModularForm_symm_apply]
    simp

@[simp, grind =]
theorem scalarSiegelCuspFinOneEquivCuspForm_apply (k : ℤ)
    (F : ScalarSiegelCuspForm (Fin 1) k ⊤) (z : ℍ) :
    scalarSiegelCuspFinOneEquivCuspForm k F z = F (siegelFinOneEquivUpperHalfPlane.symm z) := by
  simp [scalarSiegelCuspFinOneEquivCuspForm]; rfl

@[simp, grind =]
theorem scalarSiegelCuspFinOneEquivCuspForm_symm_apply (k : ℤ)
    (f : CuspForm 𝒮ℒ k) (τ : Matrix.SiegelUpperHalfSpace (Fin 1)) :
    (scalarSiegelCuspFinOneEquivCuspForm k).symm f τ = f (siegelFinOneEquivUpperHalfPlane τ) := by
  simp [scalarSiegelCuspFinOneEquivCuspForm]; rfl

/-- Ramanujan's discriminant cusp form `Δ` lifted to `ScalarSiegelCuspForm (Fin 1) 12 ⊤`. -/
noncomputable def cuspDeltaSiegelFinOne : ScalarSiegelCuspForm (Fin 1) 12 ⊤ :=
  (scalarSiegelCuspFinOneEquivCuspForm 12).symm CuspForm.discriminant

theorem cuspDeltaSiegelFinOne_def :
    cuspDeltaSiegelFinOne =
      (scalarSiegelCuspFinOneEquivCuspForm 12).symm CuspForm.discriminant := by
  rw [cuspDeltaSiegelFinOne]

@[simp, grind =]
theorem cuspDeltaSiegelFinOne_apply (τ : Matrix.SiegelUpperHalfSpace (Fin 1)) :
    cuspDeltaSiegelFinOne τ = CuspForm.discriminant (siegelFinOneEquivUpperHalfPlane τ) := by
  rw [cuspDeltaSiegelFinOne_def, scalarSiegelCuspFinOneEquivCuspForm_symm_apply]

/-- Nonvanishing witness: `cuspDeltaSiegelFinOne` is nonzero at the basepoint `i ∈ ℍ_{Fin 1}`. -/
theorem cuspDeltaSiegelFinOne_I_ne_zero :
    cuspDeltaSiegelFinOne (siegelFinOneEquivUpperHalfPlane.symm UpperHalfPlane.I) ≠ 0 := by
  rw [cuspDeltaSiegelFinOne_apply, Equiv.apply_symm_apply]
  simp only [CuspForm.coe_discriminant, ModularForm.discriminant]
  exact pow_ne_zero 24 (ModularForm.eta_ne_zero UpperHalfPlane.I.im_pos)

end GenusOne

end SiegelModular
