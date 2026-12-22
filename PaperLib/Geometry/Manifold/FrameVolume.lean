module

public import TauCeti.Analysis.InnerProductSpace.ExteriorPower.Basic
public import TauCeti.Geometry.Manifold.DifferentialForm.Smooth
public import TauCeti.Topology.Algebra.Module.FiniteDimension

import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.LinearAlgebra.Matrix.Adjugate
import TauCeti.Geometry.Manifold.VectorBundle.LocalFrame

/-!
# Frame Volume Forms, Dual Top Forms, and Smooth Adjugate Extraction

This module develops finite-dimensional basis-induced top-degree multilinear forms and
polyvectors, continuous dual bases, change-of-basis determinant laws, and local smoothness
criteria via adjugate square-root extraction:

1. **Frame top polyvector** `ManifoldFrame.topPolyvector`: the exterior product
   `e₀ ∧ e₁ ∧ ⋯ ∧ e_{d-1}` in `⋀[ℝ]^d V` and its transformation law `ω̃(e') = (det A) • ω̃(e)`.
2. **Continuous dual basis** `ManifoldFrame.continuousDualBasis`: the dual basis in `V →L[ℝ] ℝ`
   of a finite-dimensional real basis `e : Basis (Fin d) ℝ V` and its change-of-basis expansion.
3. **Frame volume form and dual top form** `ManifoldFrame.volumeForm` and
   `ManifoldFrame.dualTopForm`: the top-degree continuous alternating forms on `V` and `V →L[ℝ] ℝ`
   induced by `e`, their non-vanishing, and their inverse/direct determinant transformation laws.
4. **Adjugate diagonal identity and smooth square-root extraction**
   `ManifoldFrame.adjugate_diag_entry_eq`, `ManifoldFrame.contMDiffAt_adjugate_diag`, and
   `ManifoldFrame.contMDiffAt_of_sq_eq_div`: extracting local `C^∞` regularity of a nowhere-zero
   real-valued function `φ` from `q * φ^2 = u^2` and locally constant sign.

All results are proved under standard Lean axioms.

## References

* Marián Fecko, *Galilean and Carrollian Hodge star operators*, arXiv:2206.09788 (2022) (source
  licensed under CC BY 4.0).
-/

public section
noncomputable section

namespace ManifoldFrame

open Module Set Topology
open scoped ContDiff Manifold Matrix exteriorPower

section TopPolyvector

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {d : ℕ}

/-- The top-degree polyvector `e₀ ∧ e₁ ∧ ⋯ ∧ e_{d-1}` in `⋀[ℝ]^d V` associated to a basis
`e : Basis (Fin d) ℝ V`. -/
def topPolyvector (e : Basis (Fin d) ℝ V) : ⋀[ℝ]^d V :=
  exteriorPower.ιMulti ℝ d e

/-- Unfolding lemma for `topPolyvector`. -/
theorem topPolyvector_def (e : Basis (Fin d) ℝ V) :
    topPolyvector e = exteriorPower.ιMulti ℝ d e :=
  topPolyvector.eq_def e

/-- Transformation of `topPolyvector` under a change of basis `e'`:
`ω̃(e') = (det A) • ω̃(e)`. -/
theorem topPolyvector_changeOfBasis (e e' : Basis (Fin d) ℝ V) :
    topPolyvector e' = (e.toMatrix e').det • topPolyvector e := by
  let Φ : V [⋀^Fin d]→ₗ[ℝ] ⋀[ℝ]^d V := exteriorPower.ιMulti ℝ d
  have hΦ : Φ = e.det.smulRight (Φ e) := by
    refine Basis.ext_alternating e fun i hi ↦ ?_
    let σ : Equiv.Perm (Fin d) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
    change Φ (e ∘ σ) = (e.det.smulRight (Φ e)) (e ∘ σ)
    simp [AlternatingMap.map_perm, Basis.det_self]
  have heval := AlternatingMap.congr_fun hΦ e'
  simpa [Φ, topPolyvector_def, e.det_apply] using heval

end TopPolyvector

section DualBasisAndForms

variable {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V]
  [IsTopologicalAddGroup V] [ContinuousSMul ℝ V] [T2Space V] [FiniteDimensional ℝ V] {d : ℕ}

/-- The continuous dual basis `e.dualBasis` realized as a `Basis (Fin d) ℝ (V →L[ℝ] ℝ)`. -/
def continuousDualBasis (e : Basis (Fin d) ℝ V) : Basis (Fin d) ℝ (V →L[ℝ] ℝ) :=
  Basis.ofEquivFun
    { toFun := fun φ a ↦ φ (e a)
      invFun := fun f ↦ ∑ a, f a • (e.dualBasis a).toContinuousLinearMap
      left_inv := fun φ ↦ by
        ext v
        simp only [sum_apply, smul_apply, smul_eq_mul]
        conv_rhs => rw [← e.sum_repr v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [map_smul, smul_eq_mul, mul_comm]
        change (e.dualBasis a) v * φ (e a) = (e.repr v) a * φ (e a)
        simp
      right_inv := fun f ↦ by
        ext a
        simp only [sum_apply, smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single a]
        · change f a * (e.dualBasis a) (e a) = f a
          simp
        · intro b _ hba
          change f b * (e.dualBasis b) (e a) = 0
          simp [Ne.symm hba]
        · intro ha; exact absurd (Finset.mem_univ a) ha
      map_add' := fun φ ψ ↦ by ext a; simp
      map_smul' := fun c φ ↦ by ext a; simp }

/-- Evaluation of the `a`-th continuous dual basis covector on `v : V`. -/
@[simp]
theorem continuousDualBasis_apply (e : Basis (Fin d) ℝ V) (a : Fin d) (v : V) :
    continuousDualBasis e a v = e.repr v a := by
  rw [continuousDualBasis, Basis.coe_ofEquivFun]
  change (∑ b : Fin d, ((Pi.single a (1 : ℝ) : Fin d → ℝ) b) •
    (e.dualBasis b).toContinuousLinearMap) v = _
  simp only [sum_apply, smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single a]
  · change (Pi.single a (1 : ℝ) : Fin d → ℝ) a * (e.dualBasis a) v = _
    simp
  · intro b _ hba
    change (Pi.single a (1 : ℝ) : Fin d → ℝ) b * (e.dualBasis b) v = 0
    simp [hba]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Coordinates of a continuous linear functional `φ : V →L[ℝ] ℝ` in `continuousDualBasis e`. -/
@[simp]
theorem continuousDualBasis_repr (e : Basis (Fin d) ℝ V) (φ : V →L[ℝ] ℝ) (a : Fin d) :
    (continuousDualBasis e).repr φ a = φ (e a) := by
  rw [continuousDualBasis, Basis.ofEquivFun_repr_apply]
  rfl

/-- Expansion of `continuousDualBasis eHat a` in terms of `continuousDualBasis e c`:
`êᵃ = ∑ c, (eHat.toMatrix e) a c • eᶜ`. -/
theorem continuousDualBasis_changeOfBasis (e eHat : Basis (Fin d) ℝ V) (a : Fin d) :
    continuousDualBasis eHat a = ∑ c, (eHat.toMatrix e) a c • continuousDualBasis e c := by
  ext v
  simp only [continuousDualBasis_apply, sum_apply, smul_apply, smul_eq_mul]
  have h1 : eHat.repr v = (eHat.toMatrix e).mulVec (e.repr v) := by
    rw [← e.toMatrix_mulVec_repr eHat v]
  rw [congrFun h1 a, Matrix.mulVec, dotProduct]

/-- The top-degree alternating form `e⁰ ∧ e¹ ∧ ⋯ ∧ e^{d-1}` associated to a basis
`e : Basis (Fin d) ℝ V`. -/
def volumeForm (e : Basis (Fin d) ℝ V) : V [⋀^Fin d]→L[ℝ] ℝ :=
  e.det.toContinuousAlternatingMap

/-- Unfolding lemma for `volumeForm`. -/
theorem volumeForm_def (e : Basis (Fin d) ℝ V) :
    volumeForm e = e.det.toContinuousAlternatingMap :=
  volumeForm.eq_def e

/-- Normalization of `volumeForm e` on the frame `e` itself. -/
@[simp]
theorem volumeForm_apply_self (e : Basis (Fin d) ℝ V) :
    volumeForm e e = 1 := by
  simp [volumeForm_def, e.det_self]

/-- Evaluation of `volumeForm e` on an arbitrary `d`-tuple of vectors as a determinant. -/
theorem volumeForm_apply (e : Basis (Fin d) ℝ V) (v : Fin d → V) :
    volumeForm e v = (e.toMatrix v).det := by
  simp [volumeForm_def, e.det_apply]

/-- A frame volume form `volumeForm e` is never zero. -/
theorem volumeForm_ne_zero (e : Basis (Fin d) ℝ V) :
    volumeForm e ≠ 0 := by
  intro h
  have h0 : volumeForm e e = 0 := by rw [h]; rfl
  rw [volumeForm_apply_self] at h0
  exact one_ne_zero h0

/-- Transformation of `volumeForm` under a change of basis
`e' a = ∑ b, (e.toMatrix e') b a • e b`: `ω(e') = (det A)⁻¹ • ω(e)`. -/
theorem volumeForm_changeOfBasis (e e' : Basis (Fin d) ℝ V) :
    volumeForm e' = (e.toMatrix e').det⁻¹ • volumeForm e := by
  ext v
  have hscale : ∀ w : Fin d → V, e.det w = (e.toMatrix e').det * e'.det w := fun w ↦ by
    rw [Basis.det_apply, Basis.det_apply, ← Matrix.det_mul]
    congr 1; ext i j
    simp only [Matrix.mul_apply, Basis.toMatrix_apply]
    conv_lhs => rw [← e'.sum_repr (w j)]
    rw [map_sum]
    induction (Finset.univ : Finset (Fin d)) using Finset.induction_on with
    | empty => simp
    | @insert k s hk ih =>
      rw [Finset.sum_insert hk, Finset.sum_insert hk, add_apply, map_smul,
        smul_apply, smul_eq_mul, mul_comm, ih]
  have hdet_ne : (e.toMatrix e').det ≠ 0 := by
    rw [← e.det_apply]
    exact (e.isUnit_det e').ne_zero
  rw [smul_apply, smul_eq_mul, volumeForm_apply,
    volumeForm_apply, ← e.det_apply v, ← e'.det_apply v, hscale v,
    ← mul_assoc, inv_mul_cancel₀ hdet_ne, one_mul]

/-- The dual top-degree alternating form on `V →L[ℝ] ℝ` representing the top polyvector
`e₀ ∧ e₁ ∧ ⋯ ∧ e_{d-1}` associated to a basis `e : Basis (Fin d) ℝ V`. -/
def dualTopForm (e : Basis (Fin d) ℝ V) : (V →L[ℝ] ℝ) [⋀^Fin d]→L[ℝ] ℝ :=
  (continuousDualBasis e).det.toContinuousAlternatingMap

/-- Unfolding lemma for `dualTopForm`. -/
theorem dualTopForm_def (e : Basis (Fin d) ℝ V) :
    dualTopForm e = (continuousDualBasis e).det.toContinuousAlternatingMap :=
  dualTopForm.eq_def e

/-- Normalization of `dualTopForm e` on `continuousDualBasis e`. -/
@[simp]
theorem dualTopForm_apply_self (e : Basis (Fin d) ℝ V) :
    dualTopForm e (continuousDualBasis e) = 1 := by
  simp [dualTopForm_def, (continuousDualBasis e).det_self]

/-- Evaluation of `dualTopForm e` on a `d`-tuple of covectors as a pairing determinant. -/
theorem dualTopForm_apply (e : Basis (Fin d) ℝ V) (α : Fin d → (V →L[ℝ] ℝ)) :
    dualTopForm e α = (Matrix.of fun i j : Fin d ↦ α j (e i)).det := by
  rw [dualTopForm_def, AlternatingMap.coe_toContinuousAlternatingMap, Basis.det_apply]
  congr 1

/-- Transformation of `dualTopForm` under a change of basis `e'`:
`ω̃(e') = (det A) • ω̃(e)`. -/
theorem dualTopForm_changeOfBasis (e e' : Basis (Fin d) ℝ V) :
    dualTopForm e' = (e.toMatrix e').det • dualTopForm e := by
  ext α
  rw [smul_apply, smul_eq_mul, dualTopForm_apply,
    dualTopForm_apply]
  have hmat : (Matrix.of fun i j : Fin d ↦ α j (e' i)) =
      (e.toMatrix e')ᵀ * (Matrix.of fun k j : Fin d ↦ α j (e k)) := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply]
    conv_lhs => rw [← e.sum_repr (e' i)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_smul, smul_eq_mul, Basis.toMatrix_apply, mul_comm]
  rw [hmat, Matrix.det_mul, Matrix.det_transpose]

end DualBasisAndForms

section AdjugateAndSmoothness

/-- Adjugate identity for the degenerate rank-`n` diagonal matrix `diag(0, Iₙ)`:
`adj(diag(0, Iₙ))` has `(0, 0)`-entry `1` and all other entries `0`. -/
private theorem adjugate_diagZeroOne {n : ℕ} :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (fun a : Fin (n + 1) ↦ if a = 0 then 0 else 1)
    D.adjugate = Matrix.single 0 0 1 := by
  intro D
  cases n with
  | zero =>
    rw [Matrix.adjugate_fin_one]
    ext i j
    fin_cases i; fin_cases j
    simp
  | succ m =>
    ext i j
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
    refine Fin.cases ?_ (fun a ↦ ?_) i <;> refine Fin.cases ?_ (fun b ↦ ?_) j
    · simp only [Matrix.single_apply, and_self, ↓reduceIte]
      have hsub : D.submatrix (0 : Fin (m + 2)).succAbove (0 : Fin (m + 2)).succAbove =
          (1 : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) := by
        ext r s
        simp [D, Matrix.diagonal_apply, Matrix.one_apply, Fin.succ_inj]
      rw [hsub, Matrix.det_one]
      norm_num
    · simp only [Matrix.single_apply, (Fin.succ_ne_zero b).symm, and_false, ↓reduceIte]
      rw [Fin.succAbove_zero]
      have hrow : ∀ s : Fin (m + 1),
          (D.submatrix b.succ.succAbove Fin.succ) 0 s = 0 := fun s ↦ by
        simp [D, Matrix.diagonal_apply]
      rw [Matrix.det_eq_zero_of_row_eq_zero 0 hrow, mul_zero]
    · simp only [Matrix.single_apply, (Fin.succ_ne_zero a).symm, false_and, ↓reduceIte]
      rw [Fin.succAbove_zero]
      have hcol : ∀ r : Fin (m + 1),
          (D.submatrix Fin.succ a.succ.succAbove) r 0 = 0 := fun r ↦ by
        simp [D]
      rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol, mul_zero]
    · simp only [Matrix.single_apply, (Fin.succ_ne_zero a).symm, false_and, ↓reduceIte]
      have hcol : ∀ r : Fin (m + 1),
          (D.submatrix b.succ.succAbove a.succ.succAbove) r 0 = 0 := fun r ↦ by
        simp [D, Matrix.diagonal_apply]
      rw [Matrix.det_eq_zero_of_column_eq_zero 0 hcol, mul_zero]

/-- If `H = C * diag(0, Iₙ) * Cᵀ` and `A = C⁻¹`, then
`(adj H) a a = (det C)^2 * (A 0 a)^2`. -/
theorem adjugate_diag_entry_eq {n : ℕ} (C : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ)
    (hC : IsUnit C.det) :
    let D : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
      Matrix.diagonal (fun a : Fin (n + 1) ↦ if a = 0 then 0 else 1)
    let H := C * D * Cᵀ
    let A := C⁻¹
    ∀ a : Fin (n + 1), H.adjugate a a = (C.det) ^ 2 * (A 0 a) ^ 2 := by
  intro D H A a
  have hadjC : C.adjugate = C.det • A := by
    change C.adjugate = C.det • C⁻¹
    rw [Matrix.inv_def, smul_smul, Ring.mul_inverse_cancel C.det hC, one_smul]
  have hadjCT : (Cᵀ).adjugate = C.det • Aᵀ := by
    rw [← Matrix.adjugate_transpose, hadjC, Matrix.transpose_smul]
  have hadj : H.adjugate = (C.det) ^ 2 • (Aᵀ * D.adjugate * A) := by
    calc
      (C * D * Cᵀ).adjugate = (Cᵀ).adjugate * (C * D).adjugate :=
        Matrix.adjugate_mul_distrib (C * D) Cᵀ
      _ = (Cᵀ).adjugate * (D.adjugate * C.adjugate) := by rw [Matrix.adjugate_mul_distrib C D]
      _ = (C.det • Aᵀ) * (D.adjugate * (C.det • A)) := by rw [hadjC, hadjCT]
      _ = (C.det) ^ 2 • (Aᵀ * D.adjugate * A) := by
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul, smul_smul, sq, Matrix.mul_assoc]
  rw [hadj, Matrix.smul_apply, smul_eq_mul, adjugate_diagZeroOne]
  congr 1
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.single_apply]
  rw [Finset.sum_eq_single (0 : Fin (n + 1))]
  · simp [sq]
  · intro x _ hx0; simp [Ne.symm hx0]
  · intro h0; exact absurd (Finset.mem_univ 0) h0

/-- Smoothness of a diagonal adjugate entry `(Hmat y).adjugate a₀ a₀` when all entries
`Hmat y i j` are smooth at `x₀`. -/
theorem contMDiffAt_adjugate_diag {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {n : ℕ} {Hmat : M → Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ} {x₀ : M}
    (hH : ∀ i j, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ Hmat y i j) x₀) (a₀ : Fin (n + 1)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (Hmat y).adjugate a₀ a₀) x₀ := by
  have hmul_c : ∀ {f : M → ℝ} (c₀ : ℝ), ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x₀ →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ c₀ * f y) x₀ := fun c₀ hf ↦
    contMDiffAt_const.mul hf
  have hadd_f : ∀ {f g : M → ℝ}, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x₀ →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g x₀ → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ f y + g y) x₀ :=
    fun hf hg ↦ hf.add hg
  have hmul_f : ∀ {f g : M → ℝ}, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ f x₀ →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ g x₀ → ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ f y * g y) x₀ :=
    fun hf hg ↦ hf.mul hg
  have hadj_eq : (fun y ↦ (Hmat y).adjugate a₀ a₀) = fun y ↦
      (-1 : ℝ) ^ (a₀.val + a₀.val) *
        ∑ σ : Equiv.Perm (Fin n), (Equiv.Perm.sign σ : ℝ) *
          ∏ k : Fin n, Hmat y (a₀.succAbove (σ k)) (a₀.succAbove k) := by
    funext y
    rw [Matrix.adjugate_fin_succ_eq_det_submatrix, Matrix.det_apply]
    simp only [Matrix.submatrix_apply, Units.smul_def, zsmul_eq_mul]
  rw [hadj_eq]
  refine hmul_c _ ?_
  have hsum_finset : ∀ (s : Finset (Equiv.Perm (Fin n)))
      (F : Equiv.Perm (Fin n) → M → ℝ),
      (∀ σ ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (F σ) x₀) →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∑ σ ∈ s, F σ y) x₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro F _; simpa using contMDiffAt_const
    | @insert a s ha ih =>
      intro F hF
      have h1 : (fun y ↦ ∑ σ ∈ insert a s, F σ y) = fun y ↦ F a y + ∑ σ ∈ s, F σ y := by
        funext y; exact Finset.sum_insert ha
      rw [h1]
      exact hadd_f (hF a (Finset.mem_insert_self a s))
        (ih F fun σ hσ ↦ hF σ (Finset.mem_insert_of_mem hσ))
  refine hsum_finset Finset.univ (fun σ y ↦ (Equiv.Perm.sign σ : ℝ) *
      ∏ k : Fin n, Hmat y (a₀.succAbove (σ k)) (a₀.succAbove k)) fun σ _ ↦ ?_
  refine hmul_c _ ?_
  have hprod_finset : ∀ (s : Finset (Fin n)) (F : Fin n → M → ℝ),
      (∀ k ∈ s, ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (F k) x₀) →
      ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ ∏ k ∈ s, F k y) x₀ := by
    intro s
    induction s using Finset.induction_on with
    | empty => intro F _; simpa using contMDiffAt_const
    | @insert a s ha ih =>
      intro F hF
      have h1 : (fun y ↦ ∏ k ∈ insert a s, F k y) = fun y ↦ F a y * ∏ k ∈ s, F k y := by
        funext y; exact Finset.prod_insert ha
      rw [h1]
      exact hmul_f (hF a (Finset.mem_insert_self a s))
        (ih F fun k hk ↦ hF k (Finset.mem_insert_of_mem hk))
  exact hprod_finset Finset.univ _ fun k _ ↦ hH _ _

/-- Smoothness of a non-vanishing function `φ : M → ℝ` whose square satisfies
`q y * (φ y) ^ 2 = (u y) ^ 2` with `q`, `u` smooth, `u x₀ ≠ 0`, `0 < q x₀`, and locally constant
sign of `φ` near `x₀`. -/
theorem contMDiffAt_of_sq_eq_div {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
    {φ u q : M → ℝ} {x₀ : M}
    (hu : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ u x₀) (hq : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ q x₀)
    (hu₀ : u x₀ ≠ 0) (hq₀ : 0 < q x₀)
    (hsq : ∀ᶠ y in 𝓝 x₀, q y * (φ y) ^ 2 = (u y) ^ 2)
    (hsign : ∀ᶠ y in 𝓝 x₀, (0 < φ y ↔ 0 < φ x₀)) :
    ContMDiffAt I 𝓘(ℝ, ℝ) ∞ φ x₀ := by
  let εu : ℝ := if 0 < u x₀ then 1 else -1
  let εφ : ℝ := if 0 < φ x₀ then 1 else -1
  have hu_sign : ∀ᶠ y in 𝓝 x₀, |u y| = εu * u y := by
    rcases hu₀.lt_or_gt with hneg | hpos
    · filter_upwards [hu.continuousAt.eventually (gt_mem_nhds hneg)] with y hy
      simp [εu, not_lt_of_gt hneg, abs_of_neg hy]
    · filter_upwards [hu.continuousAt.eventually (lt_mem_nhds hpos)] with y hy
      simp [εu, hpos, abs_of_pos hy]
  have hq_pos : ∀ᶠ y in 𝓝 x₀, 0 < q y :=
    hq.continuousAt.eventually (lt_mem_nhds hq₀)
  have hφ_eq : φ =ᶠ[𝓝 x₀] fun y ↦ εφ * (εu * u y) * (q y) ^ ((-1 : ℝ) / 2) := by
    filter_upwards [hsq, hsign, hu_sign, hq_pos] with y hsqy hsigny huy hqy
    have hrpow_sq : ((q y) ^ ((-1 : ℝ) / 2)) ^ 2 = (q y)⁻¹ := by
      calc
        ((q y) ^ ((-1 : ℝ) / 2)) ^ 2 =
            (q y) ^ ((-1 : ℝ) / 2) * (q y) ^ ((-1 : ℝ) / 2) := sq _
        _ = (q y) ^ (((-1 : ℝ) / 2) + ((-1 : ℝ) / 2)) := (Real.rpow_add hqy _ _).symm
        _ = (q y) ^ (-1 : ℝ) := by norm_num
        _ = (q y)⁻¹ := Real.rpow_neg_one (q y)
    have hsq1 : (φ y) ^ 2 = (|u y| * (q y) ^ ((-1 : ℝ) / 2)) ^ 2 := by
      rw [mul_pow, hrpow_sq, sq_abs, eq_mul_inv_iff_mul_eq₀ hqy.ne', mul_comm]
      exact hsqy
    have hnonneg : 0 ≤ |u y| * (q y) ^ ((-1 : ℝ) / 2) :=
      mul_nonneg (abs_nonneg _) (Real.rpow_nonneg hqy.le _)
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq1 with hpos | hneg
    · by_cases h0 : 0 < φ x₀
      · have hφpos : 0 < φ y := hsigny.mpr h0
        simp [εφ, h0, hpos, huy, mul_assoc]
      · have hφnonpos : ¬ 0 < φ y := fun h ↦ h0 (hsigny.mp h)
        have hzero : |u y| * (q y) ^ ((-1 : ℝ) / 2) = 0 := by linarith
        have hφ0 : φ y = 0 := hpos.trans hzero
        have hu_zero : |u y| = 0 := by
          rcases mul_eq_zero.mp hzero with h1 | h2
          · exact h1
          · exact absurd h2 (Real.rpow_pos_of_pos hqy _).ne'
        have huy0 : u y = 0 := abs_eq_zero.mp hu_zero
        simp [hφ0, huy0]
    · by_cases h0 : 0 < φ x₀
      · have hφpos : 0 < φ y := hsigny.mpr h0
        linarith
      · simp [εφ, h0, hneg, huy, mul_assoc]
  have hrc : ContDiffAt ℝ ∞ (fun x : ℝ ↦ x ^ ((-1 : ℝ) / 2)) (q x₀) :=
    contDiffAt_infty.mpr fun m ↦ Real.contDiffAt_rpow_const (n := m) (Or.inl hq₀.ne')
  have hrpow : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ (q y) ^ ((-1 : ℝ) / 2)) x₀ :=
    hrc.contMDiffAt.comp x₀ hq
  have hnum : ContMDiffAt I 𝓘(ℝ, ℝ) ∞ (fun y ↦ εφ * (εu * u y)) x₀ :=
    contMDiffAt_const.mul (contMDiffAt_const.mul hu)
  exact (hnum.mul hrpow).congr_of_eventuallyEq hφ_eq

end AdjugateAndSmoothness

end ManifoldFrame
