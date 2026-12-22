module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import PaperLib.LinearAlgebra.Charpoly.Algebraic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import TauCeti.LinearAlgebra.Matrix.Connected
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Irreducible
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Invariant-Subspace Perturbations, Perron Roots, and Guo's Compensation Theorem

Rado's invariant-subspace perturbation theorem and Brauer's rank-one eigenvalue shift over
arbitrary fields, together with spectral realizability for the nonnegative inverse eigenvalue
problem (NIEP), Frobenius cospectral block-diagonal reduction, and Guo's Perron-root compensation
theorem over `ℝ` under standard Lean axioms.

## Main declarations

* `Matrix.exists_charpoly_eq_mul_and_charpoly_add_mul_eq_mul`,
  `Matrix.exists_charpoly_add_vecMulVec_of_mulVec_eq_smul`
* `Matrix.nonnegSpectrum`, `Matrix.nonnegSpectrum_eq_roots_map_charpoly`,
  `Matrix.card_nonnegSpectrum`, `Matrix.nonnegSpectrum_reindex`,
  `Matrix.nonnegSpectrum_fromBlocks_zero₁₂`, `Matrix.nonnegSpectrum_fromBlocks_zero₂₁`,
  `Matrix.sum_nonnegSpectrum`
* `Matrix.IsNonnegSpectrumRealizable`, `Matrix.IsNonnegSpectrumRealizable.of_fintype`,
  `Matrix.IsNonnegSpectrumRealizable.sum_re_nonneg`,
  `Matrix.isNonnegSpectrumRealizable_singleton_real_iff`
* `Matrix.IsPerronRootMultiset`, `Matrix.IsPerronRootMultiset.nonneg`,
  `Matrix.IsPerronRootMultiset.ne_zero_multiset`, `Matrix.IsPerronRootMultiset.unique`,
  `Matrix.isPerronRootMultiset_cons_self_iff`
* `Matrix.exists_isPerronRootMultiset_and_mulVec_eq_smul_of_nonneg`,
  `Matrix.exists_mulVec_eq_smul_of_nonneg_of_isPerronRootMultiset`,
  `Matrix.IsNonnegSpectrumRealizable.exists_isPerronRootMultiset`,
  `Matrix.exists_reducible_nonnegSpectrum_eq_add`,
  `Matrix.exists_cospectral_nonneg_mulVec_vecMul_dotProduct_eq_one`
* `Matrix.IsNonnegSpectrumRealizable.add`, `Matrix.IsNonnegSpectrumRealizable.perron_shift`,
  `Matrix.IsNonnegSpectrumRealizable.guo_add`, `Matrix.IsNonnegSpectrumRealizable.guo_sub`
* `Matrix.isNonnegSpectrumRealizable_two_neg_two`,
  `Matrix.isNonnegSpectrumRealizable_three_neg_one_neg_one`,
  `Matrix.not_isNonnegSpectrumRealizable_neg_two_one`,
  `Matrix.not_exists_isPerronRootMultiset_neg_two_one`

## References

* Alberto Borobia, Roberto Canogar, *A simplification of the C-realizability criterion for the
  Nonnegative Inverse Eigenvalue Problem for integers*, arXiv:2401.07857 (2024) (source licensed
  under CC BY 4.0).
-/

public section

open Polynomial
open scoped Matrix

namespace Matrix

/-! ### 1. Rado's Invariant-Subspace Perturbation and Brauer's Rank-One Shift -/

section RadoPerturbation
variable {ι κ K : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Field K]

/-- **Rado's invariant-subspace perturbation theorem.** Over any field `K`, if `X : Matrix ι κ K`
has injective left-multiplication map `X.mulVecLin` and intertwines `A` with `D`
(`A * X = X * D`), then for every `C : Matrix κ ι K` there exists `Q : K[X]` such that
`A.charpoly = D.charpoly * Q`
and `(A + X * C).charpoly = (D + C * X).charpoly * Q`. -/
theorem exists_charpoly_eq_mul_and_charpoly_add_mul_eq_mul
    {A : Matrix ι ι K} {X : Matrix ι κ K} {D : Matrix κ κ K} (C : Matrix κ ι K)
    (hX : Function.Injective X.mulVecLin) (hAX : A * X = X * D) :
    ∃ Q : K[X], A.charpoly = D.charpoly * Q ∧
      (A + X * C).charpoly = (D + C * X).charpoly * Q := by
  let j : (κ → K) →ₗ[K] (ι → K) := X.mulVecLin; let W : Submodule K (ι → K) := LinearMap.range j
  let f₁ : Module.End K (ι → K) := A.mulVecLin
  let f₂ : Module.End K (ι → K) := (A + X * C).mulVecLin
  let g₁ : Module.End K (κ → K) := D.mulVecLin
  let g₂ : Module.End K (κ → K) := (D + C * X).mulVecLin
  have hf₁ : f₁ ∘ₗ j = j ∘ₗ g₁ := by rw [← mulVecLin_mul, ← mulVecLin_mul, hAX]
  have hf₂ : f₂ ∘ₗ j = j ∘ₗ g₂ := by
    rw [← mulVecLin_mul, ← mulVecLin_mul, Matrix.add_mul, hAX, Matrix.mul_assoc, Matrix.mul_add]
  have hW₁ : W ≤ W.comap f₁ := by rintro _ ⟨x, rfl⟩; exact ⟨g₁ x, (DFunLike.congr_fun hf₁ x).symm⟩
  let fQ : Module.End K ((ι → K) ⧸ W) := W.mapQ W f₁ hW₁
  have hQ₂ : W.mkQ ∘ₗ f₂ = fQ ∘ₗ W.mkQ := LinearMap.ext fun u ↦ by
    have hdiff : f₂ u - f₁ u ∈ W := ⟨C.mulVecLin u, by
      change X *ᵥ (C *ᵥ u) = (A + X * C) *ᵥ u - A *ᵥ u
      rw [add_mulVec, add_sub_cancel_left, mulVec_mulVec]⟩
    change W.mkQ (f₂ u) = W.mkQ (f₁ u)
    rwa [← sub_eq_zero, ← map_sub, ← LinearMap.mem_ker, Submodule.ker_mkQ]
  have hcp₁ : f₁.charpoly = g₁.charpoly * fQ.charpoly :=
    LinearMap.charpoly_eq_mul_of_exact hX W.mkQ_surjective j.exact_map_mkQ_range hf₁ rfl
  have hcp₂ : f₂.charpoly = g₂.charpoly * fQ.charpoly :=
    LinearMap.charpoly_eq_mul_of_exact hX W.mkQ_surjective j.exact_map_mkQ_range hf₂ hQ₂
  dsimp only [f₁, f₂, g₁, g₂] at hcp₁ hcp₂; rw [charpoly_mulVecLin, charpoly_mulVecLin] at hcp₁ hcp₂
  exact ⟨fQ.charpoly, hcp₁, hcp₂⟩
end RadoPerturbation

section BrauerShift
variable {ι K : Type*} [Fintype ι] [DecidableEq ι] [Field K]

/-- **Brauer's rank-one eigenvalue shift.** Over any field `K`, if `v : ι → K` is nonzero and
`A *ᵥ v = μ • v`, then for every `w : ι → K` there exists `Q : K[X]` such that
`A.charpoly = (X - C μ) * Q` and `(A + vecMulVec v w).charpoly = (X - C (μ + w ⬝ᵥ v)) * Q`. -/
theorem exists_charpoly_add_vecMulVec_of_mulVec_eq_smul
    {A : Matrix ι ι K} {v : ι → K} (w : ι → K) {μ : K} (hv : v ≠ 0) (hAv : A *ᵥ v = μ • v) :
    ∃ Q : K[X], A.charpoly = (Polynomial.X - Polynomial.C μ) * Q ∧
      (A + vecMulVec v w).charpoly = (Polynomial.X - Polynomial.C (μ + w ⬝ᵥ v)) * Q := by
  let Xm := of fun i (_ : Fin 1) ↦ v i; let Dm := of fun (_ _ : Fin 1) ↦ μ
  let Cm := of fun (_ : Fin 1) j ↦ w j; obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv
  have hX : Function.Injective Xm.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
    have hci₀ : v i₀ * c 0 = 0 := by
      simpa [Xm, mulVec, dotProduct] using congrFun (LinearMap.mem_ker.mp hc) i₀
    ext k; fin_cases k; exact (mul_eq_zero.mp hci₀).resolve_left hi₀
  have hAX : A * Xm = Xm * Dm := by
    ext i k; fin_cases k; rw [Matrix.mul_apply, Matrix.mul_apply]
    simpa [Xm, Dm, mulVec, dotProduct, mul_comm μ] using congrFun hAv i
  have hXC : Xm * Cm = vecMulVec v w := by
    ext i j; rw [Matrix.mul_apply]; simp [Xm, Cm, vecMulVec_apply]
  have hchar_one (M : Matrix (Fin 1) (Fin 1) K) : M.charpoly = X - C (M 0 0) := by
    simp [Matrix.charpoly, charmatrix_apply_eq]
  have hDCX : (Dm + Cm * Xm) 0 0 = μ + w ⬝ᵥ v := by
    rw [Matrix.add_apply, Matrix.mul_apply]; simp [Dm, Cm, Xm, dotProduct]
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_charpoly_eq_mul_and_charpoly_add_mul_eq_mul Cm hX hAX
  exact ⟨Q, by simpa [hchar_one Dm, Dm] using hQ₁, by rwa [hXC, hchar_one, hDCX] at hQ₂⟩
end BrauerShift

/-! ### 2. Nonnegative Spectrum Realizability and Perron Root API -/

section NonnegSpectrum
variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- Complex characteristic root multiset of a real square matrix `A`, counted with algebraic
multiplicity. -/
noncomputable def nonnegSpectrum (A : Matrix ι ι ℝ) : Multiset ℂ :=
  (A.map Complex.ofReal).charpoly.roots

theorem nonnegSpectrum_def (A : Matrix ι ι ℝ) :
    A.nonnegSpectrum = (A.map Complex.ofReal).charpoly.roots := by rfl

/-- `Matrix.nonnegSpectrum A` equals the complex root multiset of
`A.charpoly.map Complex.ofRealHom`. -/
theorem nonnegSpectrum_eq_roots_map_charpoly (A : Matrix ι ι ℝ) :
    A.nonnegSpectrum = (A.charpoly.map Complex.ofRealHom).roots := by
  rw [nonnegSpectrum_def, show A.map Complex.ofReal = A.map Complex.ofRealHom from rfl,
    Matrix.charpoly_map]

@[simp, grind =] theorem card_nonnegSpectrum (A : Matrix ι ι ℝ) :
    A.nonnegSpectrum.card = Fintype.card ι := by
  rw [nonnegSpectrum_def, IsAlgClosed.card_roots_eq_natDegree, Matrix.charpoly_natDegree_eq_dim]

@[simp, grind =] theorem nonnegSpectrum_of_isEmpty [IsEmpty ι] (A : Matrix ι ι ℝ) :
    A.nonnegSpectrum = 0 := by
  rw [← Multiset.card_eq_zero, card_nonnegSpectrum, Fintype.card_eq_zero]

/-- Reindexing rows and columns by the same equivalence preserves `nonnegSpectrum`. -/
@[grind =] theorem nonnegSpectrum_reindex (e : ι ≃ κ) (A : Matrix ι ι ℝ) :
    (reindex e e A).nonnegSpectrum = A.nonnegSpectrum := by
  rw [nonnegSpectrum_eq_roots_map_charpoly, nonnegSpectrum_eq_roots_map_charpoly,
    Matrix.charpoly_reindex]

@[simp, grind =] theorem nonnegSpectrum_submatrix_equiv (e : κ ≃ ι) (A : Matrix ι ι ℝ) :
    (A.submatrix e e).nonnegSpectrum = A.nonnegSpectrum := nonnegSpectrum_reindex e.symm A

@[simp, grind =] theorem nonnegSpectrum_fromBlocks_zero₁₂
    (A₁ : Matrix ι ι ℝ) (B : Matrix κ ι ℝ) (A₂ : Matrix κ κ ℝ) :
    (fromBlocks A₁ 0 B A₂).nonnegSpectrum = A₁.nonnegSpectrum + A₂.nonnegSpectrum := by
  rw [nonnegSpectrum_eq_roots_map_charpoly, nonnegSpectrum_eq_roots_map_charpoly,
    nonnegSpectrum_eq_roots_map_charpoly, Matrix.charpoly_fromBlocks_zero₁₂, Polynomial.map_mul,
    Polynomial.roots_mul
      (mul_ne_zero ((A₁.charpoly_monic.map _).ne_zero) ((A₂.charpoly_monic.map _).ne_zero))]

@[simp, grind =] theorem nonnegSpectrum_fromBlocks_zero₂₁
    (A₁ : Matrix ι ι ℝ) (B : Matrix ι κ ℝ) (A₂ : Matrix κ κ ℝ) :
    (fromBlocks A₁ B 0 A₂).nonnegSpectrum = A₁.nonnegSpectrum + A₂.nonnegSpectrum := by
  rw [nonnegSpectrum_eq_roots_map_charpoly, nonnegSpectrum_eq_roots_map_charpoly,
    nonnegSpectrum_eq_roots_map_charpoly, Matrix.charpoly_fromBlocks_zero₂₁, Polynomial.map_mul,
    Polynomial.roots_mul
      (mul_ne_zero ((A₁.charpoly_monic.map _).ne_zero) ((A₂.charpoly_monic.map _).ne_zero))]

/-- The sum of the complex characteristic roots of `A : Matrix ι ι ℝ` equals `(A.trace : ℂ)`. -/
@[simp, grind =] theorem sum_nonnegSpectrum (A : Matrix ι ι ℝ) :
    A.nonnegSpectrum.sum = (A.trace : ℂ) := by
  rw [nonnegSpectrum_def, ← Matrix.trace_eq_sum_roots_charpoly_of_splits (IsAlgClosed.splits _)]
  simp [Matrix.trace]
end NonnegSpectrum

section RealizableAndPerron
/-- A complex multiset `Λ` is realizable in the nonnegative inverse eigenvalue problem (NIEP) if
`Λ = A.nonnegSpectrum` for some entrywise nonnegative square real matrix
`A : Matrix (Fin n) (Fin n) ℝ`. -/
def IsNonnegSpectrumRealizable (Λ : Multiset ℂ) : Prop :=
  ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) ∧ A.nonnegSpectrum = Λ

theorem isNonnegSpectrumRealizable_def (Λ : Multiset ℂ) :
    IsNonnegSpectrumRealizable Λ ↔
      ∃ (n : ℕ) (A : Matrix (Fin n) (Fin n) ℝ), (∀ i j, 0 ≤ A i j) ∧ A.nonnegSpectrum = Λ := by
  rfl

/-- The empty multiset `0` is realizable via the `0 × 0` nonnegative matrix. -/
@[simp] theorem isNonnegSpectrumRealizable_zero : IsNonnegSpectrumRealizable 0 :=
  ⟨0, 0, fun i ↦ Fin.elim0 i, by simp⟩

/-- Any entrywise nonnegative real matrix indexed by a finite decidable type `ι` realizes its
`nonnegSpectrum`. -/
theorem IsNonnegSpectrumRealizable.of_fintype {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) : IsNonnegSpectrumRealizable A.nonnegSpectrum :=
  let e := Fintype.equivFin ι
  ⟨Fintype.card ι, reindex e e A, fun i j ↦ hA (e.symm i) (e.symm j), nonnegSpectrum_reindex e A⟩

/-- For every `r ≥ 0`, the singleton multiset `{(r : ℂ)}` is realizable by a `1 × 1` nonnegative
matrix. -/
theorem isNonnegSpectrumRealizable_singleton_of_nonneg {r : ℝ} (hr : 0 ≤ r) :
    IsNonnegSpectrumRealizable {(r : ℂ)} := by
  refine ⟨1, of fun _ _ ↦ r, fun _ _ ↦ hr, ?_⟩
  have hcp : (of fun _ _ : Fin 1 ↦ r).charpoly = Polynomial.X - Polynomial.C r := by
    simp [Matrix.charpoly, charmatrix_apply_eq]
  rw [nonnegSpectrum_eq_roots_map_charpoly, hcp]; simp

/-- Every realizable complex multiset `Λ` has nonnegative sum real part `0 ≤ Λ.sum.re`. -/
theorem IsNonnegSpectrumRealizable.sum_re_nonneg {Λ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable Λ) : 0 ≤ Λ.sum.re := by
  obtain ⟨n, A, hA, rfl⟩ := hΛ; rw [sum_nonnegSpectrum, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ ↦ hA i i

/-- A real singleton multiset `{(r : ℂ)}` is realizable if and only if `0 ≤ r`. -/
@[simp, grind =] theorem isNonnegSpectrumRealizable_singleton_real_iff {r : ℝ} :
    IsNonnegSpectrumRealizable {(r : ℂ)} ↔ 0 ≤ r :=
  ⟨fun h ↦ by simpa using h.sum_re_nonneg, isNonnegSpectrumRealizable_singleton_of_nonneg⟩

/-- `r : ℝ` is the Perron root of a complex multiset `Λ` if `(r : ℂ) ∈ Λ` and every element of `Λ`
has complex modulus at most `r`. -/
def IsPerronRootMultiset (Λ : Multiset ℂ) (r : ℝ) : Prop := (r : ℂ) ∈ Λ ∧ ∀ μ ∈ Λ, ‖μ‖ ≤ r

theorem isPerronRootMultiset_def (Λ : Multiset ℂ) (r : ℝ) :
    IsPerronRootMultiset Λ r ↔ (r : ℂ) ∈ Λ ∧ ∀ μ ∈ Λ, ‖μ‖ ≤ r := by rfl

theorem isPerronRootMultiset_iff {Λ : Multiset ℂ} {r : ℝ} :
    IsPerronRootMultiset Λ r ↔ (r : ℂ) ∈ Λ ∧ ∀ μ ∈ Λ, ‖μ‖ ≤ r := by rfl

@[simp] theorem not_isPerronRootMultiset_zero (r : ℝ) : ¬ IsPerronRootMultiset 0 r := by
  simp [isPerronRootMultiset_def]

/-- Any Perron root `r` of a complex multiset `Λ` satisfies `0 ≤ r`. -/
theorem IsPerronRootMultiset.nonneg {Λ : Multiset ℂ} {r : ℝ} (h : IsPerronRootMultiset Λ r) :
    0 ≤ r := (norm_nonneg (r : ℂ)).trans (h.2 (r : ℂ) h.1)

/-- Any multiset admitting a Perron root is nonempty (`Λ ≠ 0`). -/
theorem IsPerronRootMultiset.ne_zero_multiset {Λ : Multiset ℂ} {r : ℝ}
    (h : IsPerronRootMultiset Λ r) : Λ ≠ 0 := Multiset.ne_zero_iff_exists_mem.mpr ⟨(r : ℂ), h.1⟩

/-- The Perron root of a complex multiset `Λ` is unique whenever it exists. -/
theorem IsPerronRootMultiset.unique {Λ : Multiset ℂ} {r₁ r₂ : ℝ}
    (h₁ : IsPerronRootMultiset Λ r₁) (h₂ : IsPerronRootMultiset Λ r₂) : r₁ = r₂ := by
  have hle : ∀ {a b : ℝ}, IsPerronRootMultiset Λ a → IsPerronRootMultiset Λ b → a ≤ b :=
    fun ha hb ↦ by simpa [Complex.norm_real, Real.norm_of_nonneg ha.nonneg] using hb.2 _ ha.1
  exact le_antisymm (hle h₁ h₂) (hle h₂ h₁)

@[simp, grind =] theorem isPerronRootMultiset_cons_self_iff {Δ : Multiset ℂ} {r : ℝ} :
    IsPerronRootMultiset ((r : ℂ) ::ₘ Δ) r ↔ 0 ≤ r ∧ ∀ μ ∈ Δ, ‖μ‖ ≤ r := by
  rw [isPerronRootMultiset_def]
  refine ⟨fun h ↦ ⟨(isPerronRootMultiset_def _ _).mpr h |>.nonneg,
      fun μ hμ ↦ h.2 μ (Multiset.mem_cons_of_mem hμ)⟩,
    fun ⟨hr, hΔ⟩ ↦ ⟨Multiset.mem_cons_self _ _, fun μ hμ ↦ ?_⟩⟩
  rcases Multiset.mem_cons.mp hμ with rfl | hμΔ
  · rw [Complex.norm_real, Real.norm_of_nonneg hr]
  · exact hΔ μ hμΔ
end RealizableAndPerron

/-! ### 3. Perron--Frobenius Connection and Frobenius Cospectral Block Reduction -/

section PerronFrobeniusConnection
private lemma isPerronRootMultiset_of_spectralRadius_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℝ} {r : ℝ} {v : ι → ℝ} (hr : 0 ≤ r) (hv0 : v ≠ 0) (hAv : A *ᵥ v = r • v)
    (hρ : spectralRadius ℂ (A.map (↑) : Matrix ι ι ℂ) = ENNReal.ofReal r) :
    IsPerronRootMultiset A.nonnegSpectrum r := by
  let B : Matrix ι ι ℂ := A.map Complex.ofReal
  have hz0 : (fun i ↦ (v i : ℂ)) ≠ 0 := by
    obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv0
    exact fun h ↦ hi₀ (Complex.ofReal_injective (by simpa using congrFun h i₀))
  have hBz : B *ᵥ (fun i ↦ (v i : ℂ)) = (r : ℂ) • (fun i ↦ (v i : ℂ)) := by
    ext i; simpa [B, mulVec, dotProduct] using congrArg Complex.ofReal (congrFun hAv i)
  have hr_mem : (r : ℂ) ∈ A.nonnegSpectrum := by
    rw [nonnegSpectrum_def, Polynomial.mem_roots B.charpoly_monic.ne_zero]
    exact mem_spectrum_iff_isRoot_charpoly.mp
      (mem_spectrum_iff_exists_mulVec_eq_smul.mpr ⟨_, hz0, hBz⟩)
  refine ⟨hr_mem, fun μ hμ ↦ ?_⟩
  have hμ_spec : μ ∈ spectrum ℂ B :=
    mem_spectrum_iff_isRoot_charpoly.mpr (Polynomial.isRoot_of_mem_roots hμ)
  have hle : (‖μ‖₊ : ENNReal) ≤ ENNReal.ofReal r := by
    have hρB : spectralRadius ℂ B = ENNReal.ofReal r := hρ
    rw [← hρB, spectralRadius_eq_of_unital]; exact le_iSup₂_of_le μ hμ_spec le_rfl
  rw [← ENNReal.ofReal_coe_nnreal, coe_nnNorm] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hr).mp hle

private lemma exists_pos_vecMul_of_isIrreducible {ι : Type*} [Fintype ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {r : ℝ} {u : ι → ℝ}
    (hA_irr : A.IsIrreducible) (hu : ∀ i, 0 < u i) (hAu : A *ᵥ u = r • u) :
    ∃ v : ι → ℝ, (∀ i, 0 < v i) ∧ v ᵥ* A = r • v := by
  obtain ⟨s, -, v, hv, hAtv⟩ := hA_irr.transpose.exists_mulVec_eq_smul
  rw [mulVec_transpose] at hAtv
  have hvu : 0 < v ⬝ᵥ u := Finset.sum_pos (fun i _ ↦ mul_pos (hv i) (hu i)) Finset.univ_nonempty
  have hd := dotProduct_mulVec v A u
  rw [hAtv, hAu, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hd
  exact ⟨v, hv, mul_right_cancel₀ hvu.ne' hd.symm ▸ hAtv⟩

/-- **Perron--Frobenius theorem for `nonnegSpectrum`.** Every entrywise nonnegative real square
matrix `A` on a nonempty finite index set `ι` admits `r ≥ 0` and a nonzero nonnegative right
eigenvector `v` (`A *ᵥ v = r • v`) such that `r` is the Perron root of `A.nonnegSpectrum`. -/
theorem exists_isPerronRootMultiset_and_mulVec_eq_smul_of_nonneg
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ r : ℝ, 0 ≤ r ∧ IsPerronRootMultiset A.nonnegSpectrum r ∧
      ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = r • v :=
  let ⟨r, hr, hρ, v, hv0, hv_ne, hAv⟩ := exists_mulVec_eq_smul_of_nonneg hA
  ⟨r, hr, isPerronRootMultiset_of_spectralRadius_eq hr hv_ne hAv hρ, v, hv0, hv_ne, hAv⟩

/-- If `r` is the Perron root of `A.nonnegSpectrum` for a nonempty nonnegative matrix `A`, then
`A` admits a nonzero entrywise nonnegative right eigenvector for `r`. -/
theorem exists_mulVec_eq_smul_of_nonneg_of_isPerronRootMultiset
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {A : Matrix ι ι ℝ} {r : ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hr : IsPerronRootMultiset A.nonnegSpectrum r) :
    ∃ v : ι → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = r • v :=
  let ⟨_, _, hr₀, v, hv0, hv_ne, hAv⟩ :=
    exists_isPerronRootMultiset_and_mulVec_eq_smul_of_nonneg hA
  hr₀.unique hr ▸ ⟨v, hv0, hv_ne, hAv⟩

/-- Every nonempty realizable complex multiset possesses a Perron root. -/
theorem IsNonnegSpectrumRealizable.exists_isPerronRootMultiset {Λ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable Λ) (hne : Λ ≠ 0) : ∃ r : ℝ, IsPerronRootMultiset Λ r := by
  obtain ⟨n, A, hA, rfl⟩ := hΛ
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact (hne (by simp)).elim
  · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨r, -, hr, -⟩ := exists_isPerronRootMultiset_and_mulVec_eq_smul_of_nonneg hA
    exact ⟨r, hr⟩

/-- **Frobenius reducible cut decomposition.** If `A : Matrix (Fin n) (Fin n) ℝ` (`2 ≤ n`) is
entrywise nonnegative and not irreducible, then `A.nonnegSpectrum` splits as
`A₁.nonnegSpectrum + A₂.nonnegSpectrum` for entrywise nonnegative matrices `A₁, A₂` of positive
orders `n₁ + n₂ = n`. -/
theorem exists_reducible_nonnegSpectrum_eq_add {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hn : 2 ≤ n) (hA : ∀ i j, 0 ≤ A i j) (hred : ¬ A.IsIrreducible) :
    ∃ (n₁ n₂ : ℕ) (A₁ : Matrix (Fin n₁) (Fin n₁) ℝ) (A₂ : Matrix (Fin n₂) (Fin n₂) ℝ),
      0 < n₁ ∧ 0 < n₂ ∧ n₁ + n₂ = n ∧ (∀ i j, 0 ≤ A₁ i j) ∧ (∀ i j, 0 ≤ A₂ i j) ∧
      A.nonnegSpectrum = A₁.nonnegSpectrum + A₂.nonnegSpectrum := by
  classical
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  have hpath_pow : ∀ x y : Fin n,
      Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < A a b) x y →
      ∃ m : ℕ, (x ≠ y → 0 < m) ∧ 0 < (A ^ m) x y := fun x y hxy ↦ by
    induction hxy with
    | refl => exact ⟨0, fun h ↦ (h rfl).elim, by simp⟩
    | @tail b c _ hbc ih =>
      obtain ⟨m, -, hm⟩ := ih; refine ⟨m + 1, fun _ ↦ Nat.succ_pos m, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun w _ ↦ mul_nonneg (pow_apply_nonneg hA m x w) (hA w c))
        ⟨b, Finset.mem_univ b, mul_pos hm hbc.2⟩
  have hnot_conn : ¬ ∀ i j : Fin n, Relation.ReflTransGen (fun a b ↦ a ≠ b ∧ 0 < A a b) i j := by
    intro hconn; refine hred ((isIrreducible_iff_exists_pow_pos hA).mpr fun i j ↦ ?_)
    obtain ⟨u, hui⟩ := exists_ne i
    obtain ⟨m₁, hm₁_pos, hm₁⟩ := hpath_pow i u (hconn i u)
    obtain ⟨m₂, -, hm₂⟩ := hpath_pow u j (hconn u j)
    refine ⟨m₁ + m₂, Nat.add_pos_left (hm₁_pos hui.symm) m₂, ?_⟩; rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos'
      (fun w _ ↦ mul_nonneg (pow_apply_nonneg hA m₁ i w) (pow_apply_nonneg hA m₂ w j))
      ⟨u, Finset.mem_univ u, mul_pos hm₁ hm₂⟩
  rw [forall_reflTransGen_ne_and_pos_iff A (fun i j _ ↦ hA i j)] at hnot_conn
  push Not at hnot_conn
  obtain ⟨s, hs_ne, hs_univ, hcut⟩ := hnot_conn
  have : Nonempty ↥s := hs_ne.to_subtype
  have : Nonempty ↥sᶜ := (Set.nonempty_compl.mpr hs_univ).to_subtype
  let n₁ := Fintype.card ↥s; let n₂ := Fintype.card ↥sᶜ
  have hn_sum : n₁ + n₂ = n := by simpa [n₁, n₂] using Fintype.card_congr (Equiv.Set.sumCompl s)
  let e : Fin n ≃ Fin n₁ ⊕ Fin n₂ :=
    (Equiv.Set.sumCompl s).symm.trans (Equiv.sumCongr (Fintype.equivFin _) (Fintype.equivFin _))
  let A₁ : Matrix (Fin n₁) (Fin n₁) ℝ := of fun i j ↦ A (e.symm (Sum.inl i)) (e.symm (Sum.inl j))
  let A₂ : Matrix (Fin n₂) (Fin n₂) ℝ := of fun i j ↦ A (e.symm (Sum.inr i)) (e.symm (Sum.inr j))
  let B₂₁ : Matrix (Fin n₂) (Fin n₁) ℝ := of fun i j ↦ A (e.symm (Sum.inr i)) (e.symm (Sum.inl j))
  have hblk : reindex e e A = fromBlocks A₁ 0 B₂₁ A₂ := by
    ext (i | i) (j | j); · rfl
    · simp only [reindex_apply, submatrix_apply, fromBlocks_apply₁₂]
      exact hcut _ ((Fintype.equivFin ↥s).symm i).property _
          ((Fintype.equivFin ↥sᶜ).symm j).property
    · rfl
    · rfl
  refine ⟨n₁, n₂, A₁, A₂, Fintype.card_pos, Fintype.card_pos, hn_sum,
    fun i j ↦ hA _ _, fun i j ↦ hA _ _, ?_⟩
  rw [← nonnegSpectrum_reindex e A, hblk, nonnegSpectrum_fromBlocks_zero₁₂]

private lemma exists_reducible_nonnegSpectrum_eq_add_of_mem {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {z : ℂ} (hn : 2 ≤ n) (hA : ∀ i j, 0 ≤ A i j) (hred : ¬ A.IsIrreducible)
    (hz : z ∈ A.nonnegSpectrum) :
    ∃ (m₁ m₂ : ℕ) (B₁ : Matrix (Fin m₁) (Fin m₁) ℝ) (B₂ : Matrix (Fin m₂) (Fin m₂) ℝ),
      0 < m₁ ∧ 0 < m₂ ∧ m₁ + m₂ = n ∧ (∀ i j, 0 ≤ B₁ i j) ∧ (∀ i j, 0 ≤ B₂ i j) ∧
      A.nonnegSpectrum = B₁.nonnegSpectrum + B₂.nonnegSpectrum ∧ z ∈ B₁.nonnegSpectrum := by
  obtain ⟨n₁, n₂, A₁, A₂, hn₁, hn₂, hsum, hA₁, hA₂, hspec⟩ :=
    exists_reducible_nonnegSpectrum_eq_add hn hA hred
  rcases Multiset.mem_add.mp (hspec ▸ hz) with hz₁ | hz₂
  · exact ⟨n₁, n₂, A₁, A₂, hn₁, hn₂, hsum, hA₁, hA₂, hspec, hz₁⟩
  · exact ⟨n₂, n₁, A₂, A₁, hn₂, hn₁, by omega, hA₂, hA₁, hspec.trans (add_comm _ _), hz₂⟩

/-- **Cospectral normalized Perron pair.** Every entrywise nonnegative matrix
`A : Matrix (Fin n) (Fin n) ℝ` (`0 < n`) with Perron root `r` is cospectral to an entrywise
nonnegative matrix `A' : Matrix (Fin n) (Fin n) ℝ` admitting entrywise nonnegative right and left
eigenvectors `u, v : Fin n → ℝ` for `r` normalized by `v ⬝ᵥ u = 1`. -/
theorem exists_cospectral_nonneg_mulVec_vecMul_dotProduct_eq_one :
    ∀ {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r : ℝ},
      0 < n → (∀ i j, 0 ≤ A i j) → IsPerronRootMultiset A.nonnegSpectrum r →
      ∃ (A' : Matrix (Fin n) (Fin n) ℝ) (u v : Fin n → ℝ),
        (∀ i j, 0 ≤ A' i j) ∧ A'.nonnegSpectrum = A.nonnegSpectrum ∧
        0 ≤ u ∧ 0 ≤ v ∧ A' *ᵥ u = r • u ∧ v ᵥ* A' = r • v ∧ v ⬝ᵥ u = 1 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro A r hn hA hr
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hn) with rfl | hn2
    · have hcp : A.charpoly = Polynomial.X - Polynomial.C (A 0 0) := by
        simp [Matrix.charpoly, charmatrix_apply_eq]
      have hr_eq : r = A 0 0 := by
        have hmem := hr.1; rw [nonnegSpectrum_eq_roots_map_charpoly, hcp] at hmem
        exact Complex.ofReal_injective (by simpa using hmem)
      subst hr_eq
      exact ⟨A, fun _ ↦ 1, fun _ ↦ 1, hA, rfl, fun _ ↦ zero_le_one, fun _ ↦ zero_le_one,
        by ext i; fin_cases i; simp [mulVec, dotProduct],
        by ext i; fin_cases i; simp [vecMul, dotProduct], by simp [dotProduct]⟩
    · by_cases hA_irr : A.IsIrreducible
      · have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
        obtain ⟨r₀, hr₀_pos, u₀, hu₀, hAu₀⟩ := hA_irr.exists_mulVec_eq_smul
        have hr₀ : IsPerronRootMultiset A.nonnegSpectrum r₀ :=
          isPerronRootMultiset_of_spectralRadius_eq hr₀_pos.le
            (fun h ↦ (hu₀ ⟨0, hn⟩).ne' (congrFun h ⟨0, hn⟩)) hAu₀
            (spectralRadius_eq_of_mulVec_eq_smul hA hu₀ hAu₀)
        obtain rfl := hr₀.unique hr
        obtain ⟨v₀, hv₀, hAtv₀⟩ := exists_pos_vecMul_of_isIrreducible hA_irr hu₀ hAu₀
        have hvu : 0 < v₀ ⬝ᵥ u₀ :=
          Finset.sum_pos (fun i _ ↦ mul_pos (hv₀ i) (hu₀ i)) Finset.univ_nonempty
        exact ⟨A, u₀, (v₀ ⬝ᵥ u₀)⁻¹ • v₀, hA, rfl, fun i ↦ (hu₀ i).le,
          fun i ↦ mul_nonneg (inv_nonneg.mpr hvu.le) (hv₀ i).le, hAu₀,
          by rw [smul_vecMul, hAtv₀, smul_comm],
          by rw [smul_dotProduct, smul_eq_mul, inv_mul_cancel₀ hvu.ne']⟩
      · obtain ⟨m₁, m₂, B₁, B₂, hm₁, hm₂, hm_sum, hB₁, hB₂, hAB, hrmem⟩ :=
          exists_reducible_nonnegSpectrum_eq_add_of_mem hn2 hA hA_irr hr.1
        have hr₁ : IsPerronRootMultiset B₁.nonnegSpectrum r :=
          ⟨hrmem, fun μ hμ ↦ hr.2 μ (by rw [hAB]; exact Multiset.mem_add.mpr (Or.inl hμ))⟩
        obtain ⟨B₁', u₁, v₁, hB₁', hB₁'_spec, hu₁, hv₁, hBu₁, hvB₁, hvu₁⟩ :=
          ih m₁ (by omega) hm₁ hB₁ hr₁
        let e : Fin m₁ ⊕ Fin m₂ ≃ Fin n := finSumFinEquiv.trans (finCongr hm_sum)
        let M : Matrix (Fin m₁ ⊕ Fin m₂) (Fin m₁ ⊕ Fin m₂) ℝ := fromBlocks B₁' 0 0 B₂
        let U : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim u₁ 0; let V : Fin m₁ ⊕ Fin m₂ → ℝ := Sum.elim v₁ 0
        have hM_nonneg : ∀ i j, 0 ≤ M i j := by rintro (i | i) (j | j) <;> simp [M, hB₁', hB₂]
        have hMU : M *ᵥ U = r • U := by ext (i | i) <;> simp [M, U, fromBlocks_mulVec, hBu₁]
        have hVM : V ᵥ* M = r • V := by ext (i | i) <;> simp [M, V, vecMul_fromBlocks, hvB₁]
        have hVU : V ⬝ᵥ U = 1 := by simp [U, V, hvu₁]
        refine ⟨reindex e e M, U ∘ e.symm, V ∘ e.symm, fun i j ↦ hM_nonneg _ _,
          by rw [nonnegSpectrum_reindex, nonnegSpectrum_fromBlocks_zero₁₂, hB₁'_spec, hAB],
          fun i ↦ by change 0 ≤ U (e.symm i); rcases e.symm i with j | j; exacts [hu₁ j, le_rfl],
          fun i ↦ by change 0 ≤ V (e.symm i); rcases e.symm i with j | j; exacts [hv₁ j, le_rfl],
          ?_, ?_, ?_⟩
        · ext i; have hi : (M *ᵥ U) (e.symm i) = r * U (e.symm i) := congrFun hMU (e.symm i)
          simp only [mulVec, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply,
            Pi.smul_apply, smul_eq_mul] at hi ⊢
          exact (e.symm.sum_comp (fun k ↦ M (e.symm i) k * U k)).trans hi
        · ext i; have hi : (V ᵥ* M) (e.symm i) = r * V (e.symm i) := congrFun hVM (e.symm i)
          simp only [vecMul, dotProduct, reindex_apply, submatrix_apply, Function.comp_apply,
            Pi.smul_apply, smul_eq_mul] at hi ⊢
          exact (e.symm.sum_comp (fun k ↦ V k * M k (e.symm i))).trans hi
        · simpa [dotProduct, Function.comp_apply] using
            (Equiv.sum_comp e.symm (fun k ↦ V k * U k)).trans hVU
end PerronFrobeniusConnection

/-! ### 4. Multiset Union, Brauer Shift, and Guo's Compensation Theorem -/

section Compensation

private lemma pos_of_nonnegSpectrum_eq_cons {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {z : ℂ}
    {Δ : Multiset ℂ} (hspec : A.nonnegSpectrum = z ::ₘ Δ) : 0 < n := by
  have hc := card_nonnegSpectrum A; rw [hspec, Multiset.card_cons, Fintype.card_fin] at hc; omega

private lemma sum_pos_of_nonneg_of_ne_zero {ι : Type*} [Fintype ι] {v : ι → ℝ}
    (hv0 : 0 ≤ v) (hv_ne : v ≠ 0) : 0 < ∑ i, v i :=
  let ⟨i₀, hi₀⟩ := Function.ne_iff.mp hv_ne
  Finset.sum_pos' (fun i _ ↦ hv0 i) ⟨i₀, Finset.mem_univ i₀, (hv0 i₀).lt_of_ne' hi₀⟩

private lemma injective_mulVecLin_fin_two {ι : Type*} {X : Matrix ι (Fin 2) ℝ}
    {a b : ι} (ha0 : X a 0 ≠ 0) (ha1 : X a 1 = 0) (hb0 : X b 0 = 0) (hb1 : X b 1 ≠ 0) :
    Function.Injective X.mulVecLin := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro c hc
  have h0 : X a 0 * c 0 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, ha1] using congrFun (LinearMap.mem_ker.mp hc) a
  have h1 : X b 1 * c 1 = 0 := by
    simpa [mulVec, dotProduct, Fin.sum_univ_two, hb0] using congrFun (LinearMap.mem_ker.mp hc) b
  ext k; fin_cases k
  exacts [(mul_eq_zero.mp h0).resolve_left ha0, (mul_eq_zero.mp h1).resolve_left hb1]

/-- **Direct-sum union closure.** If `Λ` and `Γ` are realizable complex multisets, then `Λ + Γ` is
realizable. -/
theorem IsNonnegSpectrumRealizable.add {Λ Γ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable Λ) (hΓ : IsNonnegSpectrumRealizable Γ) :
    IsNonnegSpectrumRealizable (Λ + Γ) := by
  obtain ⟨m, A, hA, rfl⟩ := hΛ; obtain ⟨n, B, hB, rfl⟩ := hΓ
  have hblk : ∀ i j : Fin m ⊕ Fin n, 0 ≤ (fromBlocks A 0 0 B) i j := by
    rintro (i | i) (j | j) <;> simp [hA, hB]
  simpa [nonnegSpectrum_fromBlocks_zero₁₂] using IsNonnegSpectrumRealizable.of_fintype hblk

/-- **Brauer's Perron-root shift.** If `(r : ℂ) ::ₘ Δ` is realizable with Perron root `r`, then
for every `ε > 0` the multiset `((r + ε : ℝ) : ℂ) ::ₘ Δ` is realizable. -/
theorem IsNonnegSpectrumRealizable.perron_shift {r ε : ℝ} {Δ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ Δ))
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ Δ) := by
  obtain ⟨n, A, hA, hspec⟩ := hΛ
  have : Nonempty (Fin n) := ⟨⟨0, pos_of_nonnegSpectrum_eq_cons hspec⟩⟩
  obtain ⟨v, hv0, hv_ne, hAv⟩ :=
    exists_mulVec_eq_smul_of_nonneg_of_isPerronRootMultiset hA (hspec ▸ hr)
  have hs_pos := sum_pos_of_nonneg_of_ne_zero hv0 hv_ne
  let w : Fin n → ℝ := fun _ ↦ ε * (∑ i, v i)⁻¹
  have hwv : w ⬝ᵥ v = ε := by
    calc ∑ i, ε * (∑ j, v j)⁻¹ * v i
        = ε * (∑ j, v j)⁻¹ * ∑ i, v i := (Finset.mul_sum _ _ _).symm
      _ = ε := by rw [mul_assoc, inv_mul_cancel₀ hs_pos.ne', mul_one]
  let A' : Matrix (Fin n) (Fin n) ℝ := A + vecMulVec v w
  have hA'_nonneg : ∀ i j, 0 ≤ A' i j := fun i j ↦
    add_nonneg (hA i j) (mul_nonneg (hv0 i) (mul_nonneg hε.le (inv_nonneg.mpr hs_pos.le)))
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_charpoly_add_vecMulVec_of_mulVec_eq_smul w hv_ne hAv
  rw [hwv] at hQ₂
  have hQ_ne : Q.map Complex.ofRealHom ≠ 0 := by
    have hmon := A.charpoly_monic.map Complex.ofRealHom
    rw [hQ₁, Polynomial.map_mul] at hmon; exact right_ne_zero_of_mul hmon.ne_zero
  have hexp : ∀ (x : ℝ) (M : Matrix (Fin n) (Fin n) ℝ),
      M.charpoly = (Polynomial.X - Polynomial.C x) * Q →
      M.nonnegSpectrum = (x : ℂ) ::ₘ (Q.map Complex.ofRealHom).roots := fun x M hM ↦ by
    rw [nonnegSpectrum_eq_roots_map_charpoly, hM, Polynomial.map_mul, Polynomial.map_sub,
      Polynomial.map_X, Polynomial.map_C, Complex.ofRealHom_eq_coe,
      Polynomial.roots_mul (mul_ne_zero (Polynomial.X_sub_C_ne_zero _) hQ_ne),
      Polynomial.roots_X_sub_C, Multiset.singleton_add]
  have hQ_roots : (Q.map Complex.ofRealHom).roots = Δ :=
    Multiset.cons_inj_right _ |>.mp ((hexp r A hQ₁).symm.trans hspec)
  exact ⟨n, A', hA'_nonneg, (hexp (r + ε) A' hQ₂).trans (congrArg _ hQ_roots)⟩

private lemma charpoly_fin_two_of_trace_det (M : Matrix (Fin 2) (Fin 2) ℝ) {a b : ℝ}
    (htr : M 0 0 + M 1 1 = a + b) (hdet : M 0 0 * M 1 1 - M 0 1 * M 1 0 = a * b) :
    M.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) := by
  have hexp : M.charpoly =
      (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
        Polynomial.C (M 0 1 * M 1 0) := by
    rw [Matrix.charpoly, Matrix.det_fin_two]; simp [charmatrix_apply_eq, charmatrix_apply_ne]
  have h1 : (Polynomial.X - Polynomial.C (M 0 0)) * (Polynomial.X - Polynomial.C (M 1 1)) -
      Polynomial.C (M 0 1 * M 1 0) =
      Polynomial.X ^ 2 - (Polynomial.C (M 0 0) + Polynomial.C (M 1 1)) * Polynomial.X +
        (Polynomial.C (M 0 0) * Polynomial.C (M 1 1) - Polynomial.C (M 0 1 * M 1 0)) := by ring
  have h2 : (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) =
      Polynomial.X ^ 2 - (Polynomial.C a + Polynomial.C b) * Polynomial.X +
        Polynomial.C a * Polynomial.C b := by ring
  rw [hexp, h1, h2, ← map_add, ← map_mul, ← map_sub, htr, hdet, map_add, map_mul]

private lemma roots_quadratic_mul_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    {a b s₁ s₂ : ℝ} {Q : ℝ[X]} {Δ : Multiset ℂ} {M₁ M₂ : Matrix ι ι ℝ}
    (hspec : M₁.nonnegSpectrum = (a : ℂ) ::ₘ (b : ℂ) ::ₘ Δ)
    (hQ₁ : M₁.charpoly = (Polynomial.X - Polynomial.C a) * (Polynomial.X - Polynomial.C b) * Q)
    (hQ₂ : M₂.charpoly =
      (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) * Q) :
    M₂.nonnegSpectrum = (s₁ : ℂ) ::ₘ (s₂ : ℂ) ::ₘ Δ := by
  have hQ_ne : Q.map Complex.ofRealHom ≠ 0 := by
    have hmon := M₁.charpoly_monic.map Complex.ofRealHom
    rw [hQ₁, Polynomial.map_mul] at hmon; exact right_ne_zero_of_mul hmon.ne_zero
  have hexpand : ∀ (x y : ℝ) (M : Matrix ι ι ℝ),
      M.charpoly = (Polynomial.X - Polynomial.C x) * (Polynomial.X - Polynomial.C y) * Q →
      M.nonnegSpectrum = (x : ℂ) ::ₘ (y : ℂ) ::ₘ (Q.map Complex.ofRealHom).roots := by
    intro x y M hM
    have hlin :=
      mul_ne_zero (Polynomial.X_sub_C_ne_zero (x : ℂ)) (Polynomial.X_sub_C_ne_zero (y : ℂ))
    rw [nonnegSpectrum_eq_roots_map_charpoly, hM, Polynomial.map_mul, Polynomial.map_mul,
      Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_X, Polynomial.map_C,
      Polynomial.map_C, Complex.ofRealHom_eq_coe, Complex.ofRealHom_eq_coe,
      Polynomial.roots_mul (mul_ne_zero hlin hQ_ne), Polynomial.roots_mul hlin,
      Polynomial.roots_X_sub_C, Polynomial.roots_X_sub_C,
      Multiset.singleton_add, Multiset.cons_add, Multiset.singleton_add]
  have hQ_roots : (Q.map Complex.ofRealHom).roots = Δ :=
    Multiset.cons_inj_right _ |>.mp
      (Multiset.cons_inj_right _ |>.mp ((hexpand a b M₁ hQ₁).symm.trans hspec))
  rw [hexpand s₁ s₂ M₂ hQ₂, hQ_roots]

private lemma isNonnegSpectrumRealizable_two_block_coupling
    {r₁ r₂ k₁₂ k₂₁ s₁ s₂ : ℝ} {Δ₁ Δ₂ : Multiset ℂ}
    (hΛ₁ : IsNonnegSpectrumRealizable ((r₁ : ℂ) ::ₘ Δ₁))
    (hr₁ : IsPerronRootMultiset ((r₁ : ℂ) ::ₘ Δ₁) r₁)
    (hΛ₂ : IsNonnegSpectrumRealizable ((r₂ : ℂ) ::ₘ Δ₂))
    (hr₂ : IsPerronRootMultiset ((r₂ : ℂ) ::ₘ Δ₂) r₂) (hk₁₂ : 0 ≤ k₁₂) (hk₂₁ : 0 ≤ k₂₁)
    (hsum : s₁ + s₂ = r₁ + r₂) (hprod : s₁ * s₂ = r₁ * r₂ - k₁₂ * k₂₁) :
    IsNonnegSpectrumRealizable ((s₁ : ℂ) ::ₘ (s₂ : ℂ) ::ₘ (Δ₁ + Δ₂)) := by
  obtain ⟨n₁, B₁, hB₁, hspec₁⟩ := hΛ₁; obtain ⟨n₂, B₂, hB₂, hspec₂⟩ := hΛ₂
  have : Nonempty (Fin n₁) := ⟨⟨0, pos_of_nonnegSpectrum_eq_cons hspec₁⟩⟩
  have : Nonempty (Fin n₂) := ⟨⟨0, pos_of_nonnegSpectrum_eq_cons hspec₂⟩⟩
  obtain ⟨u₁, hu₁_0, hu₁_ne, hB₁u₁⟩ :=
    exists_mulVec_eq_smul_of_nonneg_of_isPerronRootMultiset hB₁ (hspec₁ ▸ hr₁)
  obtain ⟨u₂, hu₂_0, hu₂_ne, hB₂u₂⟩ :=
    exists_mulVec_eq_smul_of_nonneg_of_isPerronRootMultiset hB₂ (hspec₂ ▸ hr₂)
  obtain ⟨i₁, hi₁⟩ := Function.ne_iff.mp hu₁_ne; obtain ⟨i₂, hi₂⟩ := Function.ne_iff.mp hu₂_ne
  have hsu₁ := sum_pos_of_nonneg_of_ne_zero hu₁_0 hu₁_ne
  have hsu₂ := sum_pos_of_nonneg_of_ne_zero hu₂_0 hu₂_ne
  let A₀ : Matrix (Fin n₁ ⊕ Fin n₂) (Fin n₁ ⊕ Fin n₂) ℝ := fromBlocks B₁ 0 0 B₂
  let Xm : Matrix (Fin n₁ ⊕ Fin n₂) (Fin 2) ℝ := of fun i k ↦
    Sum.casesOn i (fun j₁ ↦ if k = 0 then u₁ j₁ else 0) (fun j₂ ↦ if k = 0 then 0 else u₂ j₂)
  let Dm : Matrix (Fin 2) (Fin 2) ℝ :=
    of fun k l ↦ if k = 0 then (if l = 0 then r₁ else 0) else (if l = 0 then 0 else r₂)
  let Cm : Matrix (Fin 2) (Fin n₁ ⊕ Fin n₂) ℝ := of fun k j ↦
    Sum.casesOn j (fun _ ↦ if k = 0 then 0 else k₂₁ * (∑ i, u₁ i)⁻¹)
      (fun _ ↦ if k = 0 then k₁₂ * (∑ i, u₂ i)⁻¹ else 0)
  have hXm_nonneg : ∀ i k, 0 ≤ Xm i k := by
    rintro (j₁ | j₂) k <;> dsimp [Xm] <;> split_ifs; exacts [hu₁_0 j₁, le_rfl, le_rfl, hu₂_0 j₂]
  have hCm_nonneg : ∀ k j, 0 ≤ Cm k j := by
    rintro k (j₁ | j₂) <;> dsimp [Cm] <;> split_ifs
    exacts [le_rfl, mul_nonneg hk₂₁ (inv_nonneg.mpr hsu₁.le),
      mul_nonneg hk₁₂ (inv_nonneg.mpr hsu₂.le), le_rfl]
  have hA₀_nonneg : ∀ i j, 0 ≤ A₀ i j := by rintro (i | i) (j | j) <;> simp [A₀, hB₁, hB₂]
  have hA'_nonneg : ∀ i j, 0 ≤ (A₀ + Xm * Cm) i j := fun i j ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply]
    exact add_nonneg (hA₀_nonneg i j)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hXm_nonneg i k) (hCm_nonneg k j))
  have hX_inj : Function.Injective Xm.mulVecLin :=
    injective_mulVecLin_fin_two (a := Sum.inl i₁) (b := Sum.inr i₂) hi₁ rfl rfl hi₂
  have hAX : A₀ * Xm = Xm * Dm := by
    ext (j₁ | j₂) k <;> rw [Matrix.mul_apply, Matrix.mul_apply] <;> fin_cases k
    · dsimp [A₀, Xm, Dm]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        Fin.one_eq_zero_iff, mul_zero, add_zero, Finset.sum_const_zero]
      simpa [mulVec, dotProduct, mul_comm r₁] using congrFun hB₁u₁ j₁
    · simp [A₀, Xm, Dm, Fintype.sum_sum_type]
    · simp [A₀, Xm, Dm, Fintype.sum_sum_type]
    · dsimp [A₀, Xm, Dm]
      simp only [Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue, Fin.one_eq_zero_iff,
        ↓reduceIte, mul_zero, zero_add, Finset.sum_const_zero]
      simpa [mulVec, dotProduct, mul_comm r₂] using congrFun hB₂u₂ j₂
  have hCX : Cm * Xm = of fun k l ↦
      if k = 0 then (if l = 0 then 0 else k₁₂) else (if l = 0 then k₂₁ else 0) := by
    ext k l; rw [Matrix.mul_apply, Fintype.sum_sum_type]
    fin_cases k <;> fin_cases l <;> dsimp [Cm, Xm]
    · simp
    · simp only [zero_mul, Finset.sum_const_zero, zero_add]
      exact (Finset.mul_sum _ _ _).symm.trans
        (by rw [mul_assoc, inv_mul_cancel₀ hsu₂.ne', mul_one])
    · simp only [mul_zero, Finset.sum_const_zero, add_zero]
      exact (Finset.mul_sum _ _ _).symm.trans
        (by rw [mul_assoc, inv_mul_cancel₀ hsu₁.ne', mul_one])
    · simp
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_charpoly_eq_mul_and_charpoly_add_mul_eq_mul Cm hX_inj hAX
  have hD_cp := charpoly_fin_two_of_trace_det Dm (a := r₁) (b := r₂) (by simp [Dm]) (by simp [Dm])
  have hDCX_cp : (Dm + Cm * Xm).charpoly =
      (Polynomial.X - Polynomial.C s₁) * (Polynomial.X - Polynomial.C s₂) := by
    rw [hCX]; exact charpoly_fin_two_of_trace_det _ (by simp [Dm, hsum]) (by simp [Dm, hprod])
  have hA₀_spec : A₀.nonnegSpectrum = (r₁ : ℂ) ::ₘ (r₂ : ℂ) ::ₘ (Δ₁ + Δ₂) := by
    rw [nonnegSpectrum_fromBlocks_zero₁₂, hspec₁, hspec₂, Multiset.cons_add,
      add_comm Δ₁, Multiset.cons_add, add_comm Δ₂]
  have hA'_spec : (A₀ + Xm * Cm).nonnegSpectrum = (s₁ : ℂ) ::ₘ (s₂ : ℂ) ::ₘ (Δ₁ + Δ₂) :=
    roots_quadratic_mul_eq hA₀_spec (by rwa [hD_cp] at hQ₁) (by rwa [hDCX_cp] at hQ₂)
  exact hA'_spec ▸ IsNonnegSpectrumRealizable.of_fintype hA'_nonneg

private lemma exists_irreducible_second_eigenvector_sign_change
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r μ₂ : ℝ} {Δ : Multiset ℂ}
    (hn : 2 ≤ n) (hA_irr : A.IsIrreducible)
    (hspec : A.nonnegSpectrum = (r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) :
    ∃ x₁ x₂ : Fin n → ℝ, 0 < r - μ₂ ∧ (∀ i, 0 < x₁ i) ∧
      A *ᵥ x₁ = r • x₁ ∧ A *ᵥ x₂ = μ₂ • x₂ ∧ (∃ i, 0 < x₂ i) ∧ (∃ i, x₂ i < 0) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨r₀, hr₀_pos, x₁, hx₁, hAx₁⟩ := hA_irr.exists_mulVec_eq_smul
  have hr₀_perron : IsPerronRootMultiset A.nonnegSpectrum r₀ :=
    isPerronRootMultiset_of_spectralRadius_eq hr₀_pos.le
      (fun h ↦ (hx₁ ⟨0, by omega⟩).ne' (congrFun h ⟨0, by omega⟩)) hAx₁
      (spectralRadius_eq_of_mulVec_eq_smul hA_irr.nonneg hx₁ hAx₁)
  obtain rfl := hr₀_perron.unique (hspec ▸ hr)
  have hmult := hA_irr.rootMultiplicity_charpoly_eq_one hx₁ hAx₁
  have hμ₂_ne : μ₂ ≠ r₀ := fun h_eq ↦ by
    subst μ₂
    have hcnt : 2 ≤ (A.charpoly.map Complex.ofRealHom).roots.count (r₀ : ℂ) := by
      rw [← nonnegSpectrum_eq_roots_map_charpoly, hspec]; simp
    rw [Polynomial.count_roots] at hcnt
    have hdvdC := (pow_dvd_pow _ hcnt).trans (Polynomial.pow_rootMultiplicity_dvd _ _)
    have hdvdR : (Polynomial.X - Polynomial.C r₀) ^ 2 ∣ A.charpoly := by
      rw [← Polynomial.map_dvd_map' Complex.ofRealHom]; simpa using hdvdC
    have := (Polynomial.le_rootMultiplicity_iff A.charpoly_monic.ne_zero).mpr hdvdR; omega
  have hμ₂_le : μ₂ ≤ r₀ := by
    have hnorm := hr.2 (μ₂ : ℂ) (by simp)
    rw [Complex.norm_real, Real.norm_eq_abs] at hnorm; exact (le_abs_self μ₂).trans hnorm
  have hgap : 0 < r₀ - μ₂ := sub_pos.mpr (lt_of_le_of_ne hμ₂_le hμ₂_ne)
  have hμ₂_root : A.charpoly.IsRoot μ₂ := by
    have hmem : (μ₂ : ℂ) ∈ (A.charpoly.map Complex.ofRealHom).roots := by
      rw [← nonnegSpectrum_eq_roots_map_charpoly, hspec]; simp
    have hrootC := (Polynomial.mem_roots (A.charpoly_monic.map _).ne_zero).mp hmem
    rw [Polynomial.IsRoot.def, Polynomial.eval_map, ← Complex.ofRealHom_eq_coe,
      Polynomial.eval₂_at_apply] at hrootC
    exact Complex.ofReal_injective (by simpa using hrootC)
  obtain ⟨x₂, hx₂_ne, hAx₂⟩ :=
    mem_spectrum_iff_exists_mulVec_eq_smul.mp (mem_spectrum_iff_isRoot_charpoly.mpr hμ₂_root)
  obtain ⟨y₁, hy₁, hAty₁⟩ := exists_pos_vecMul_of_isIrreducible hA_irr hx₁ hAx₁
  have horth : y₁ ⬝ᵥ x₂ = 0 := by
    have hd := dotProduct_mulVec y₁ A x₂
    rw [hAty₁, hAx₂, dotProduct_smul, smul_dotProduct, smul_eq_mul, smul_eq_mul] at hd
    exact (mul_eq_zero.mp (show (r₀ - μ₂) * (y₁ ⬝ᵥ x₂) = 0 by linarith)).resolve_left hgap.ne'
  have hno_nonneg : ∀ z : Fin n → ℝ, z ≠ 0 → y₁ ⬝ᵥ z = 0 → ¬ ∀ i, 0 ≤ z i :=
    fun z hz0 hyz hge ↦ hz0 <| funext fun i ↦ (mul_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_nonneg (hy₁ j).le (hge j)).mp hyz i
        (Finset.mem_univ i))).resolve_left (hy₁ i).ne'
  refine ⟨x₁, x₂, hgap, hx₁, hAx₁, hAx₂, ?_, ?_⟩
  · by_contra hle; push Not at hle
    exact hno_nonneg (-x₂) (neg_ne_zero.mpr hx₂_ne) (by simp [horth])
      fun i ↦ neg_nonneg.mpr (hle i)
  · by_contra hge; push Not at hge; exact hno_nonneg x₂ hx₂_ne horth hge

private lemma isNonnegSpectrumRealizable_irreducible_perturb
    {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} {r μ₂ ε δ : ℝ} {Δ : Multiset ℂ}
    (hn : 2 ≤ n) (hA_irr : A.IsIrreducible)
    (hspec : A.nonnegSpectrum = (r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ)
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r)
    (hε : 0 < ε) (hδ : δ = ε ∨ δ = -ε) :
    IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + δ : ℝ) : ℂ) ::ₘ Δ) := by
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  obtain ⟨x₁, x₂, hgap, hx₁, hAx₁, hAx₂, hex_pos, hex_neg⟩ :=
    exists_irreducible_second_eigenvector_sign_change hn hA_irr hspec hr
  let ratio : Fin n → ℝ := fun i ↦ x₂ i / x₁ i
  obtain ⟨p, -, hp_max⟩ := Finset.exists_max_image Finset.univ ratio Finset.univ_nonempty
  obtain ⟨q, -, hq_min⟩ := Finset.exists_min_image Finset.univ ratio Finset.univ_nonempty
  set α : ℝ := ratio p; set β : ℝ := -ratio q
  have hα_pos : 0 < α :=
    let ⟨i_pos, hi_pos⟩ := hex_pos
    (div_pos hi_pos (hx₁ i_pos)).trans_le (hp_max i_pos (Finset.mem_univ _))
  have hβ_pos : 0 < β := by
    obtain ⟨i_neg, hi_neg⟩ := hex_neg
    have hlt := (hq_min i_neg (Finset.mem_univ _)).trans_lt
      (div_neg_of_neg_of_pos hi_neg (hx₁ i_neg))
    linarith
  have hαβ_pos : 0 < α + β := add_pos hα_pos hβ_pos
  have hpq : p ≠ q := fun heq ↦ by have : ratio p = ratio q := congrArg ratio heq; linarith
  let u₁ : Fin n → ℝ := α • x₁ - x₂; let u₂ : Fin n → ℝ := β • x₁ + x₂
  have hu₁_nonneg : ∀ i, 0 ≤ u₁ i := fun i ↦ by
    have := (div_le_iff₀ (hx₁ i)).mp (hp_max i (Finset.mem_univ i)); dsimp [u₁]; linarith
  have hu₂_nonneg : ∀ i, 0 ≤ u₂ i := fun i ↦ by
    have := (le_div_iff₀ (hx₁ i)).mp
      (show -β ≤ ratio i by simpa [β] using hq_min i (Finset.mem_univ i))
    dsimp [u₂]; linarith
  have hu₁_p : u₁ p = 0 := by dsimp [u₁, α, ratio]; rw [div_mul_cancel₀ _ (hx₁ p).ne', sub_self]
  have hu₂_q : u₂ q = 0 := by
    dsimp [u₂, β, ratio]; rw [neg_mul, div_mul_cancel₀ _ (hx₁ q).ne', neg_add_cancel]
  have hu₁_q_pos : 0 < u₁ q := by
    have hval : u₁ q = (α + β) * x₁ q := by
      dsimp [u₁, β]; rw [(div_mul_cancel₀ (x₂ q) (hx₁ q).ne').symm]; ring
    exact hval ▸ mul_pos hαβ_pos (hx₁ q)
  have hu₂_p_pos : 0 < u₂ p := by
    have hval : u₂ p = (α + β) * x₁ p := by
      dsimp [u₂, α]; rw [(div_mul_cancel₀ (x₂ p) (hx₁ p).ne').symm]; ring
    exact hval ▸ mul_pos hαβ_pos (hx₁ p)
  let Xm : Matrix (Fin n) (Fin 2) ℝ := of fun i k ↦ if k = 0 then u₁ i else u₂ i
  have hXm_nonneg : ∀ i k, 0 ≤ Xm i k := fun i k ↦ by
    dsimp [Xm]; split_ifs; exacts [hu₁_nonneg i, hu₂_nonneg i]
  have hX_inj : Function.Injective Xm.mulVecLin :=
    injective_mulVecLin_fin_two (a := q) (b := p) hu₁_q_pos.ne' hu₂_q hu₁_p hu₂_p_pos.ne'
  set c : ℝ := (α + β)⁻¹; have hc : c * (α + β) = 1 := inv_mul_cancel₀ hαβ_pos.ne'
  let Dm : Matrix (Fin 2) (Fin 2) ℝ := of fun k l ↦
    if k = 0 then (if l = 0 then (α * r + β * μ₂) * c else β * (r - μ₂) * c)
    else (if l = 0 then α * (r - μ₂) * c else (β * r + α * μ₂) * c)
  have hD10_pos : 0 < Dm 1 0 := mul_pos (mul_pos hα_pos hgap) (inv_pos.mpr hαβ_pos)
  have hAu₁_vec : A *ᵥ u₁ = (α * r) • x₁ - μ₂ • x₂ := by
    rw [show u₁ = α • x₁ - x₂ from rfl, mulVec_sub, mulVec_smul, hAx₁, hAx₂, smul_smul]
  have hAu₂_vec : A *ᵥ u₂ = (β * r) • x₁ + μ₂ • x₂ := by
    rw [show u₂ = β • x₁ + x₂ from rfl, mulVec_add, mulVec_smul, hAx₁, hAx₂, smul_smul]
  have hAX : A * Xm = Xm * Dm := by
    ext i k; rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases k <;> dsimp [Xm, Dm]
    · rw [show ∑ j, A i j * u₁ j = α * r * x₁ i - μ₂ * x₂ i from congrFun hAu₁_vec i]
      dsimp [u₁, u₂]; linear_combination -(α * r * x₁ i - μ₂ * x₂ i) * hc
    · rw [show ∑ j, A i j * u₂ j = β * r * x₁ i + μ₂ * x₂ i from congrFun hAu₂_vec i]
      dsimp [u₁, u₂]; linear_combination -(β * r * x₁ i + μ₂ * x₂ i) * hc
  have hD_tr : Dm 0 0 + Dm 1 1 = r + μ₂ := by dsimp [Dm]; linear_combination (r + μ₂) * hc
  have hD_det : Dm 0 0 * Dm 1 1 - Dm 0 1 * Dm 1 0 = r * μ₂ := by
    dsimp [Dm]; linear_combination r * μ₂ * (c * (α + β) + 1) * hc
  have hex_M : ∃ M : Matrix (Fin 2) (Fin 2) ℝ, (∀ k l, 0 ≤ M k l) ∧
      (Dm + M) 0 0 + (Dm + M) 1 1 = (r + ε) + (μ₂ + δ) ∧
      (Dm + M) 0 0 * (Dm + M) 1 1 - (Dm + M) 0 1 * (Dm + M) 1 0 = (r + ε) * (μ₂ + δ) := by
    rcases hδ with hδ_eq | hδ_eq <;> subst δ
    · refine ⟨of fun k l ↦ if k = l then ε else 0,
        fun k l ↦ by dsimp; split_ifs; exacts [hε.le, le_rfl],
        by rw [Matrix.add_apply, Matrix.add_apply]; dsimp; linarith, ?_⟩
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]; dsimp
      linear_combination hD_det + ε * hD_tr
    · refine ⟨of fun k l ↦ if k = 0 ∧ l = 1 then ε * (r - μ₂ + ε) / Dm 1 0 else 0,
        fun k l ↦ by
          dsimp; split_ifs
          exacts [div_nonneg (mul_nonneg hε.le (by linarith)) hD10_pos.le, le_rfl],
        by rw [Matrix.add_apply, Matrix.add_apply]; dsimp; linarith, ?_⟩
      rw [Matrix.add_apply, Matrix.add_apply, Matrix.add_apply, Matrix.add_apply]; dsimp
      linear_combination hD_det - div_mul_cancel₀ (ε * (r - μ₂ + ε)) hD10_pos.ne'
  obtain ⟨M, hM_nonneg, hDM_tr, hDM_det⟩ := hex_M
  let Cm : Matrix (Fin 2) (Fin n) ℝ :=
    of fun k j ↦ if j = q then M k 0 / u₁ q else if j = p then M k 1 / u₂ p else 0
  have hCm_nonneg : ∀ k j, 0 ≤ Cm k j := fun k j ↦ by
    dsimp [Cm]; split_ifs
    exacts [div_nonneg (hM_nonneg k 0) hu₁_q_pos.le,
      div_nonneg (hM_nonneg k 1) hu₂_p_pos.le, le_rfl]
  have hCX : Cm * Xm = M := by
    ext k l; rw [Matrix.mul_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ q),
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hpq, Finset.mem_univ p⟩)]
    have hrest : ∑ x ∈ (Finset.univ.erase q).erase p, Cm k x * Xm x l = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        simp [Cm, (Finset.mem_erase.mp hx).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1]
    rw [hrest, add_zero]; fin_cases l <;> dsimp [Cm, Xm]
    · simp [hpq, hu₁_p, div_mul_cancel₀ _ hu₁_q_pos.ne']
    · simp [hpq, hu₂_q, div_mul_cancel₀ _ hu₂_p_pos.ne']
  have hA'_nonneg : ∀ i j, 0 ≤ (A + Xm * Cm) i j := fun i j ↦ by
    rw [Matrix.add_apply, Matrix.mul_apply]
    exact add_nonneg (hA_irr.nonneg i j)
      (Finset.sum_nonneg fun k _ ↦ mul_nonneg (hXm_nonneg i k) (hCm_nonneg k j))
  obtain ⟨Q, hQ₁, hQ₂⟩ := exists_charpoly_eq_mul_and_charpoly_add_mul_eq_mul Cm hX_inj hAX
  rw [hCX] at hQ₂
  exact ⟨n, A + Xm * Cm, hA'_nonneg, roots_quadratic_mul_eq hspec
    (by rwa [charpoly_fin_two_of_trace_det Dm hD_tr hD_det] at hQ₁)
    (by rwa [charpoly_fin_two_of_trace_det (Dm + M) hDM_tr hDM_det] at hQ₂)⟩

private lemma guo_shift_aux :
    ∀ (n : ℕ) {r μ₂ ε δ : ℝ} {Δ : Multiset ℂ} {A : Matrix (Fin n) (Fin n) ℝ},
      (∀ i j, 0 ≤ A i j) → A.nonnegSpectrum = (r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ →
      IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r → 0 < ε → (δ = ε ∨ δ = -ε) →
      IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + δ : ℝ) : ℂ) ::ₘ Δ) := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro r μ₂ ε δ Δ A hA hspec hr hε hδ
    have hn2 : 2 ≤ n := by
      have hc := card_nonnegSpectrum A
      rw [hspec, Multiset.card_cons, Multiset.card_cons, Fintype.card_fin] at hc; omega
    by_cases hA_irr : A.IsIrreducible
    · exact isNonnegSpectrumRealizable_irreducible_perturb hn2 hA_irr hspec hr hε hδ
    · obtain ⟨m₁, m₂, B₁, B₂, hm₁, hm₂, hm_sum, hB₁, hB₂, hAB, hrB₁⟩ :=
        exists_reducible_nonnegSpectrum_eq_add_of_mem hn2 hA hA_irr
          (hspec ▸ Multiset.mem_cons_self _ _)
      have hsum_eq := hspec.symm.trans hAB
      classical
      let Δ₁ := B₁.nonnegSpectrum.erase (r : ℂ)
      have hB₁_eq : B₁.nonnegSpectrum = (r : ℂ) ::ₘ Δ₁ := (Multiset.cons_erase hrB₁).symm
      have hr₁ : IsPerronRootMultiset ((r : ℂ) ::ₘ Δ₁) r :=
        ⟨Multiset.mem_cons_self _ _, fun μ hμ ↦
          hr.2 μ (by rw [hsum_eq, hB₁_eq]; exact Multiset.mem_add.mpr (Or.inl hμ))⟩
      have htail : (μ₂ : ℂ) ::ₘ Δ = Δ₁ + B₂.nonnegSpectrum := Multiset.cons_inj_right _ |>.mp
        (by rw [hsum_eq, hB₁_eq, Multiset.cons_add])
      have hμ₂_mem : (μ₂ : ℂ) ∈ Δ₁ ∨ (μ₂ : ℂ) ∈ B₂.nonnegSpectrum := by
        simpa [htail] using (Multiset.mem_cons_self (μ₂ : ℂ) Δ)
      rcases hμ₂_mem with hμ₂_1 | hμ₂_2
      · let Δ₁' := Δ₁.erase (μ₂ : ℂ)
        have hΔ₁_eq : Δ₁ = (μ₂ : ℂ) ::ₘ Δ₁' := (Multiset.cons_erase hμ₂_1).symm
        have hΔ_eq : Δ = Δ₁' + B₂.nonnegSpectrum :=
          Multiset.cons_inj_right _ |>.mp (by rwa [hΔ₁_eq, Multiset.cons_add] at htail)
        have hih₁ := ih m₁ (by omega) hB₁ (hB₁_eq.trans (congrArg _ hΔ₁_eq)) (hΔ₁_eq ▸ hr₁) hε hδ
        simpa [hΔ_eq, Multiset.cons_add] using hih₁.add ⟨m₂, B₂, hB₂, rfl⟩
      · have : Nonempty (Fin m₂) := ⟨⟨0, hm₂⟩⟩
        obtain ⟨r₂, -, hr₂, -⟩ := exists_isPerronRootMultiset_and_mulVec_eq_smul_of_nonneg hB₂
        have hr₂_le_r : r₂ ≤ r := by
          have hnorm := hr.2 (r₂ : ℂ) (by rw [hsum_eq]; exact Multiset.mem_add.mpr (Or.inr hr₂.1))
          rwa [Complex.norm_real, Real.norm_of_nonneg hr₂.nonneg] at hnorm
        let Δ₂ := B₂.nonnegSpectrum.erase (r₂ : ℂ)
        have hB₂_eq : B₂.nonnegSpectrum = (r₂ : ℂ) ::ₘ Δ₂ := (Multiset.cons_erase hr₂.1).symm
        have hr₂' : IsPerronRootMultiset ((r₂ : ℂ) ::ₘ Δ₂) r₂ := hB₂_eq ▸ hr₂
        have hB₁_real : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ Δ₁) := ⟨m₁, B₁, hB₁, hB₁_eq⟩
        by_cases hμr₂ : μ₂ = r₂
        · subst μ₂
          have hΔ_eq : Δ = Δ₁ + Δ₂ := Multiset.cons_inj_right _ |>.mp
            (by rw [htail, hB₂_eq, add_comm Δ₁, Multiset.cons_add, add_comm Δ₂])
          have hB₂_real : IsNonnegSpectrumRealizable ((r₂ : ℂ) ::ₘ Δ₂) := ⟨m₂, B₂, hB₂, hB₂_eq⟩
          rcases hδ with hδ_eq | hδ_eq <;> subst δ
          · have hadd := (hB₁_real.perron_shift hr₁ hε).add (hB₂_real.perron_shift hr₂' hε)
            have hm_eq : (((r + ε : ℝ) : ℂ) ::ₘ Δ₁) + (((r₂ + ε : ℝ) : ℂ) ::ₘ Δ₂) =
                ((r + ε : ℝ) : ℂ) ::ₘ ((r₂ + ε : ℝ) : ℂ) ::ₘ Δ := by
              rw [hΔ_eq, Multiset.cons_add, add_comm Δ₁, Multiset.cons_add, add_comm Δ₂]
            rwa [hm_eq] at hadd
          · have hcpl := isNonnegSpectrumRealizable_two_block_coupling
              hB₁_real hr₁ hB₂_real hr₂' hε.le (by linarith : 0 ≤ r - r₂ + ε)
              (s₁ := r + ε) (s₂ := r₂ + -ε) (by ring) (by ring)
            rwa [← hΔ_eq] at hcpl
        · have hμ₂_in_Δ₂ : (μ₂ : ℂ) ∈ Δ₂ :=
            Multiset.mem_erase_of_ne (fun h ↦ hμr₂ (Complex.ofReal_injective h)) |>.mpr hμ₂_2
          let Δ₂' := Δ₂.erase (μ₂ : ℂ)
          have hΔ₂_eq : Δ₂ = (μ₂ : ℂ) ::ₘ Δ₂' := (Multiset.cons_erase hμ₂_in_Δ₂).symm
          have hB₂_eq' := hB₂_eq.trans (congrArg _ hΔ₂_eq)
          have hr₂'' : IsPerronRootMultiset ((r₂ : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ₂') r₂ := hΔ₂_eq ▸ hr₂'
          have hΔ_eq : Δ = Δ₁ + ((r₂ : ℂ) ::ₘ Δ₂') := Multiset.cons_inj_right _ |>.mp <| by
            rw [htail, hB₂_eq', add_comm Δ₁, Multiset.cons_add, Multiset.cons_add,
              Multiset.cons_swap]
            exact congrArg ((μ₂ : ℂ) ::ₘ ·) (by rw [← Multiset.cons_add, add_comm])
          have hih₂ := ih m₂ (by omega) hB₂ hB₂_eq' hr₂'' hε hδ
          have hr₂_new : IsPerronRootMultiset
              (((r₂ + ε : ℝ) : ℂ) ::ₘ ((μ₂ + δ : ℝ) : ℂ) ::ₘ Δ₂') (r₂ + ε) := by
            rw [isPerronRootMultiset_cons_self_iff]
            refine ⟨by linarith [hr₂''.nonneg], fun μ hμ ↦ ?_⟩
            rcases Multiset.mem_cons.mp hμ with rfl | hμ'
            · rw [Complex.norm_real, Real.norm_eq_abs]
              have hμ_abs : |μ₂| ≤ r₂ := by
                simpa [Complex.norm_real, Real.norm_eq_abs] using hr₂''.2 (μ₂ : ℂ) (by simp)
              have hδ_abs : |δ| = ε := by
                rcases hδ with hδ_eq | hδ_eq <;> subst δ <;> simp [abs_of_pos hε]
              exact (abs_add_le μ₂ δ).trans (by linarith)
            · exact (hr₂''.2 μ (by simp [hμ'])).trans (by linarith)
          have hcpl := isNonnegSpectrumRealizable_two_block_coupling
            hB₁_real hr₁ hih₂ hr₂_new hε.le (sub_nonneg.mpr hr₂_le_r)
            (s₁ := r + ε) (s₂ := r₂) (by ring) (by ring)
          have hm_eq : ((r + ε : ℝ) : ℂ) ::ₘ (r₂ : ℂ) ::ₘ (Δ₁ + (((μ₂ + δ : ℝ) : ℂ) ::ₘ Δ₂')) =
              ((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + δ : ℝ) : ℂ) ::ₘ Δ := by
            rw [hΔ_eq]; refine congrArg (((r + ε : ℝ) : ℂ) ::ₘ ·) ?_
            rw [add_comm Δ₁, Multiset.cons_add, Multiset.cons_swap]
            exact congrArg (((μ₂ + δ : ℝ) : ℂ) ::ₘ ·) (by rw [← Multiset.cons_add, add_comm])
          rwa [hm_eq] at hcpl

/-- **Guo's Perron-root positive compensation theorem** (W. Guo, 1997). If
`(r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ` is realizable with Perron root `r` and `μ₂ : ℝ`, then for every
`ε > 0` the multiset `((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ` is realizable. -/
theorem IsNonnegSpectrumRealizable.guo_add {r μ₂ ε : ℝ} {Δ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ))
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ + ε : ℝ) : ℂ) ::ₘ Δ) :=
  let ⟨n, A, hA, hspec⟩ := hΛ; guo_shift_aux n (A := A) hA hspec hr hε (Or.inl rfl)

/-- **Guo's Perron-root negative compensation theorem** (W. Guo, 1997). If
`(r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ` is realizable with Perron root `r` and `μ₂ : ℝ`, then for every
`ε > 0` the multiset `((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ` is realizable. -/
theorem IsNonnegSpectrumRealizable.guo_sub {r μ₂ ε : ℝ} {Δ : Multiset ℂ}
    (hΛ : IsNonnegSpectrumRealizable ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ))
    (hr : IsPerronRootMultiset ((r : ℂ) ::ₘ (μ₂ : ℂ) ::ₘ Δ) r) (hε : 0 < ε) :
    IsNonnegSpectrumRealizable (((r + ε : ℝ) : ℂ) ::ₘ ((μ₂ - ε : ℝ) : ℂ) ::ₘ Δ) := by
  obtain ⟨n, A, hA, hspec⟩ := hΛ
  simpa [sub_eq_add_neg] using guo_shift_aux n (A := A) hA hspec hr hε (Or.inr rfl)
end Compensation

/-! ### 5. Concrete Realizability Witnesses and Sharpness Counterexamples -/

section Witnesses
private lemma real_zero_pair :
    IsNonnegSpectrumRealizable (((0 : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ 0) ∧
      IsPerronRootMultiset (((0 : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ 0) 0 := by
  refine ⟨?_, ?_⟩
  · simpa using (isNonnegSpectrumRealizable_singleton_of_nonneg (r := 0) le_rfl).add
      (isNonnegSpectrumRealizable_singleton_of_nonneg (r := 0) le_rfl)
  · rw [isPerronRootMultiset_cons_self_iff]
    exact ⟨le_rfl, fun μ hμ ↦ by rw [Multiset.mem_singleton.mp hμ]; norm_num⟩

private lemma isPerronRootMultiset_triple_real {r a b : ℝ} (hr : 0 ≤ r) (ha : |a| ≤ r)
    (hb : |b| ≤ r) : IsPerronRootMultiset ((r : ℂ) ::ₘ (a : ℂ) ::ₘ {(b : ℂ)}) r := by
  rw [isPerronRootMultiset_cons_self_iff]; refine ⟨hr, fun μ hμ ↦ ?_⟩
  rcases Multiset.mem_cons.mp hμ with rfl | hμ'
  · rwa [Complex.norm_real, Real.norm_eq_abs]
  · rw [Multiset.mem_singleton.mp hμ', Complex.norm_real, Real.norm_eq_abs]; exact hb

/-- The zero-trace real multiset `{(2 : ℂ), (-2 : ℂ)}` is realizable via Guo's negative
compensation from `{(0 : ℂ), (0 : ℂ)}`. -/
theorem isNonnegSpectrumRealizable_two_neg_two :
    IsNonnegSpectrumRealizable {(2 : ℂ), (-2 : ℂ)} := by
  have h2 := real_zero_pair.1.guo_sub real_zero_pair.2 (by norm_num : (0 : ℝ) < 2)
  have ha : (((0 + 2 : ℝ) : ℂ) ::ₘ ((0 - 2 : ℝ) : ℂ) ::ₘ (0 : Multiset ℂ)) =
      {(2 : ℂ), (-2 : ℂ)} := by norm_num
  rwa [ha] at h2

/-- The `3`-element multiset `{(3 : ℂ), (-1 : ℂ), (-1 : ℂ)}` is realizable by successive union,
Guo compensation, and Brauer Perron-root shift from `{0}`. -/
theorem isNonnegSpectrumRealizable_three_neg_one_neg_one :
    IsNonnegSpectrumRealizable {(3 : ℂ), (-1 : ℂ), (-1 : ℂ)} := by
  have h1 := real_zero_pair.1.guo_sub real_zero_pair.2 (by norm_num : (0 : ℝ) < 1)
  have h10 :
      IsNonnegSpectrumRealizable (((1 : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)}) := by
    have hjoin := h1.add (isNonnegSpectrumRealizable_singleton_of_nonneg (r := 0) le_rfl)
    have heq : (((0 + 1 : ℝ) : ℂ) ::ₘ ((0 - 1 : ℝ) : ℂ) ::ₘ 0) + {((0 : ℝ) : ℂ)} =
        ((1 : ℝ) : ℂ) ::ₘ ((0 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)} := by
      norm_num; exact Multiset.pair_comm _ _
    rwa [heq] at hjoin
  have hr10 := isPerronRootMultiset_triple_real (r := 1) (a := 0) (b := -1)
    (by norm_num) (by norm_num) (by norm_num)
  have h2 :
      IsNonnegSpectrumRealizable (((2 : ℝ) : ℂ) ::ₘ ((-1 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)}) := by
    have h2_raw := h10.guo_sub hr10 (by norm_num : (0 : ℝ) < 1)
    have ha : (((1 + 1 : ℝ) : ℂ) ::ₘ ((0 - 1 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)}) =
        (((2 : ℝ) : ℂ) ::ₘ ((-1 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)}) := by norm_num
    rwa [ha] at h2_raw
  have hr2 := isPerronRootMultiset_triple_real (r := 2) (a := -1) (b := -1)
    (by norm_num) (by norm_num) (by norm_num)
  have h3 := h2.perron_shift hr2 (by norm_num : (0 : ℝ) < 1)
  have ha3 : (((2 + 1 : ℝ) : ℂ) ::ₘ ((-1 : ℝ) : ℂ) ::ₘ {((-1 : ℝ) : ℂ)}) =
      {(3 : ℂ), (-1 : ℂ), (-1 : ℂ)} := by norm_num
  rwa [ha3] at h3

/-- The multiset `{(-2 : ℂ), (1 : ℂ)}` is not realizable because its trace sum `-1` has negative
real part. -/
theorem not_isNonnegSpectrumRealizable_neg_two_one :
    ¬ IsNonnegSpectrumRealizable {(-2 : ℂ), (1 : ℂ)} := by
  intro h; have hsum := h.sum_re_nonneg; norm_num at hsum

/-- The multiset `{(-2 : ℂ), (1 : ℂ)}` possesses no Perron root, illustrating sharpness of the
Perron-root dominance hypothesis in Brauer's and Guo's perturbation theorems. -/
theorem not_exists_isPerronRootMultiset_neg_two_one :
    ¬ ∃ r : ℝ, IsPerronRootMultiset {(-2 : ℂ), (1 : ℂ)} r := by
  rintro ⟨r, hr⟩; have hge2 : 2 ≤ r := by simpa using hr.2 (-2 : ℂ) (by simp)
  rcases Multiset.mem_cons.mp hr.1 with h1 | h2
  · have : r = -2 := Complex.ofReal_injective (by simpa using h1); linarith
  · have : r = 1 := Complex.ofReal_injective (by simpa using Multiset.mem_singleton.mp h2)
    linarith
end Witnesses
end Matrix
