module

public import PaperLib.AlgebraicGeometry.SphericalFlagVariety.ParabolicCoord
public import Mathlib.LinearAlgebra.BilinearForm.Orthogonal
public import Mathlib.LinearAlgebra.Matrix.Trace
public import TauCeti.Algebra.Lie.Presentation.Serre
public import TauCeti.LinearAlgebra.CoordinateLattice
public import TauCeti.LinearAlgebra.RootSystem.SimplyConnectedRootDatum.SerrePresentation

import Mathlib.Algebra.Lie.Weights.IsSimple
import TauCeti.Algebra.AlgebraicGroup.GeneralLinear.Weight.Parabolic.Basic
import TauCeti.Algebra.Lie.UniversalEnveloping.Kostant.CoordinateLattice

/-!
# Shared Classical Chevalley Datum, Parabolic Grading, and Bilinear Duality Infrastructure

Reusable matrix-model infrastructure shared by all classical Chevalley models (`A_l`, `B_l`,
`C_l`, `D_l`) and exceptional witness proofs.

## Main declarations

- `matrixSerreLieHom`, `isSerreSystem_of_diagConjTranspose`, `mkMatrixChevalleyDatum`,
  `matrixRepRat_mkMatrixChevalleyDatum`, `ChevalleyDatum.lieImage_eq_of_le_of_finrank`: matrix
  Serre-system lifts and `ChevalleyDatum` construction on the coordinate lattice `ℤ^m`.
- `parabolicNilradicalRootSet`, `parabolicNilradicalRat`, `parabolicNilradical`,
  `borelNilradical`, `mem_parabolicNilradical_iff_repr`, `finrank_parabolicNilradical`,
  `finrank_parabolicLieSubalgebra_add_finrank_parabolicNilradical`: nilradicals `𝔲_J` and
  `𝔫^+ = 𝔲_∅`, Chevalley-basis coordinates, and `finrank P_J + finrank U_J = dim g`.
- `ChevalleyDatum.mem_map_parabolicLieSubalgebra_iff_of_deg`,
  `ChevalleyDatum.mem_map_parabolicNilradical_iff_of_deg`,
  `ChevalleyDatum.standardParabolic_apply_eq_zero_of_deg_lt`,
  `ChevalleyDatum.borelSubgroup_apply_eq_zero_of_lt`, `ChevalleyDatum.points_preserve_bilinForm`:
  degree-grading characterizations and bilinear-form invariance for `D.points K`.
- `sup_and_inf_eq_top_of_orthogonal_disjoint`, `ChevalleyDatum.traceBilin`,
  `ChevalleyDatum.subLieImage`, `ChevalleyDatum.traceBilin_orthogonal_parabolic`,
  `ChevalleyDatum.isLieSphericalDoubleFlag_of_nilradical_disjoint`: orthogonal duality reducing
  `IsLieSphericalDoubleFlag` to nilradical disjointness under an invariant symmetric form.
-/

public section

universe u

open scoped TensorProduct Matrix
open TauCeti.UniversalEnvelopingAlgebra

namespace TauCeti.DynkinType

/-! ### Part 1: Matrix Serre systems and `mkMatrixChevalleyDatum` -/

section MatrixSerre

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Any Lie algebra homomorphism out of `t.lieAlgebra ht` that is injective on the Cartan
subalgebra (detected by linear independence on `(t.lieBasis ht).h`) is injective on all of
`t.lieAlgebra ht`. -/
theorem injective_of_linearIndependent_h {t : DynkinType} {ht : t.Valid}
    {L' : Type*} [LieRing L'] [LieAlgebra ℚ L']
    (f : t.lieAlgebra ht →ₗ⁅ℚ⁆ L')
    (hindep : LinearIndependent ℚ (fun i : Fin t.rank ↦ f ((t.lieBasis ht).h i))) :
    Function.Injective f := by
  rw [← LieHom.ker_eq_bot]
  set I : LieIdeal ℚ (t.lieAlgebra ht) := f.ker
  let H := t.cartanSubalgebra ht
  have hH : ∀ x ∈ I.restr H, x ∈ H → x = 0 := by
    intro x hxI hxH
    have hfx : f x = 0 := LieHom.mem_ker.mp hxI
    have hrepr := congrArg H.incl ((t.cartanBasis ht).sum_repr ⟨x, hxH⟩)
    rw [map_sum] at hrepr
    have hsum_x : ∑ i : Fin t.rank,
        (((t.cartanBasis ht).repr ⟨x, hxH⟩) i) • (t.lieBasis ht).h i = x := by
      calc ∑ i : Fin t.rank, (((t.cartanBasis ht).repr ⟨x, hxH⟩) i) • (t.lieBasis ht).h i
          = ∑ i : Fin t.rank,
              H.incl (((t.cartanBasis ht).repr ⟨x, hxH⟩) i • t.cartanBasis ht i) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [map_smul, LieSubalgebra.coe_incl, coe_cartanBasis]
        _ = x := hrepr
    have hsum_f : ∑ i : Fin t.rank,
        (((t.cartanBasis ht).repr ⟨x, hxH⟩) i) • f ((t.lieBasis ht).h i) = 0 := by
      have := congrArg f hsum_x
      rw [map_sum] at this; simpa only [map_smul, hfx] using this
    have hc : ∀ i : Fin t.rank, ((t.cartanBasis ht).repr ⟨x, hxH⟩) i = 0 :=
      (Fintype.linearIndependent_iff.mp hindep) _ hsum_f
    rw [← hsum_x]; exact Finset.sum_eq_zero fun i _ ↦ by rw [hc i, zero_smul]
  have hroot (α : H.root) : ¬ LieAlgebra.rootSpace H α.val ≤ I.restr H := fun hα ↦ by
    have hc := hH _ (I.corootSubmodule_le hα
      (LieAlgebra.IsKilling.coe_coroot_mem_corootSubmodule α.val))
      (LieAlgebra.IsKilling.coroot α.val).property
    exact H.isNonZero_coe_root α (LieAlgebra.IsKilling.coroot_eq_zero_iff.mp (Subtype.ext hc))
  have hrestr : I.restr H = ⊥ := by
    rw [LieAlgebra.IsKilling.lieIdeal_eq_inf_cartan_sup_biSup_rootSpace I, eq_bot_iff]
    refine sup_le (fun x hx ↦ (LieSubmodule.mem_bot x).mpr (hH x hx.1 hx.2)) ?_
    exact iSup₂_le fun α hα ↦ (hroot α hα).elim
  ext x; simpa using congrArg (x ∈ ·) hrestr

/-- Conjugated transpose `X ↦ D⁻¹ * Xᵀ * D` reverses matrix Lie brackets. -/
theorem diagConjTranspose_lie {m : ℕ} (d : Fin m → ℚ) (hd : ∀ a, d a ≠ 0)
    (A B : Matrix (Fin m) (Fin m) ℚ) :
    let D := Matrix.diagonal d
    let Dinv := Matrix.diagonal (fun a ↦ (d a)⁻¹)
    ⁅Dinv * Aᵀ * D, Dinv * Bᵀ * D⁆ = -(Dinv * ⁅A, B⁆ᵀ * D) := by
  intro D Dinv
  have hDDinv : D * Dinv = 1 := by
    ext r s
    simp only [D, Dinv, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply, Matrix.one_apply]
    by_cases hrs : r = s
    · subst hrs; simp [mul_inv_cancel₀ (hd r)]
    · simp [hrs]
  simp only [LieRing.of_associative_ring_bracket, Matrix.transpose_sub, Matrix.transpose_mul,
    Matrix.mul_sub, Matrix.sub_mul]
  have h1 : (Dinv * Aᵀ * D) * (Dinv * Bᵀ * D) = Dinv * (B * A)ᵀ * D := by
    calc (Dinv * Aᵀ * D) * (Dinv * Bᵀ * D)
        = Dinv * Aᵀ * (D * Dinv) * Bᵀ * D := by simp only [Matrix.mul_assoc]
      _ = Dinv * (Aᵀ * Bᵀ) * D := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dinv * (B * A)ᵀ * D := by rw [Matrix.transpose_mul]
  have h2 : (Dinv * Bᵀ * D) * (Dinv * Aᵀ * D) = Dinv * (A * B)ᵀ * D := by
    calc (Dinv * Bᵀ * D) * (Dinv * Aᵀ * D)
        = Dinv * Bᵀ * (D * Dinv) * Aᵀ * D := by simp only [Matrix.mul_assoc]
      _ = Dinv * (Bᵀ * Aᵀ) * D := by rw [hDDinv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = Dinv * (A * B)ᵀ * D := by rw [Matrix.transpose_mul]
  rw [h1, h2, Matrix.transpose_mul, Matrix.transpose_mul]; abel

/-- Iterated adjoint power under conjugated transpose `X ↦ D⁻¹ * Xᵀ * D`. -/
theorem diagConjTranspose_ad_pow {m : ℕ} (d : Fin m → ℚ) (hd : ∀ a, d a ≠ 0)
    (A B : Matrix (Fin m) (Fin m) ℚ) (k : ℕ) :
    let D := Matrix.diagonal d
    let Dinv := Matrix.diagonal (fun a ↦ (d a)⁻¹)
    ((LieAlgebra.ad ℚ (Matrix (Fin m) (Fin m) ℚ) (Dinv * Aᵀ * D)) ^ k) (Dinv * Bᵀ * D) =
      ((-1 : ℚ) ^ k) • (Dinv * (((LieAlgebra.ad ℚ (Matrix (Fin m) (Fin m) ℚ) A) ^ k) B)ᵀ * D) := by
  intro D Dinv
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', mul_apply_eq_comp, ih, map_smul, LieAlgebra.ad_apply,
      diagConjTranspose_lie d hd, pow_succ', smul_neg, ← neg_smul, ← neg_one_mul,
      pow_succ', mul_apply_eq_comp, LieAlgebra.ad_apply]

/-- Helper to construct `IsSerreSystem ℚ CM H E F` for matrix systems where `H i` is diagonal and
`F i = D⁻¹ * (E i)ᵀ * D` for a diagonal matrix `D = Matrix.diagonal d` with nonzero entries. -/
theorem isSerreSystem_of_diagConjTranspose {B : Type*} {m : ℕ}
    {CM : Matrix B B ℤ} {H E F : B → Matrix (Fin m) (Fin m) ℚ}
    (d : Fin m → ℚ) (hd : ∀ a, d a ≠ 0)
    (hH_diag : ∀ i, ∃ v : Fin m → ℚ, H i = Matrix.diagonal v)
    (hF : ∀ i, F i = Matrix.diagonal (fun a ↦ (d a)⁻¹) * (E i)ᵀ * Matrix.diagonal d)
    (hEF_self : ∀ i, ⁅E i, F i⁆ = H i)
    (hEF_ne : ∀ i j, i ≠ j → ⁅E i, F j⁆ = 0)
    (hHE : ∀ i j, ⁅H i, E j⁆ = CM i j • E j)
    (hadE : ∀ i j, (LieAlgebra.ad ℚ (Matrix (Fin m) (Fin m) ℚ) (E i) ^ (-CM i j).toNat)
      ⁅E i, E j⁆ = 0) :
    TauCeti.IsSerreSystem ℚ CM H E F where
  lie_H_H i j := by
    obtain ⟨u, hu⟩ := hH_diag i
    obtain ⟨v, hv⟩ := hH_diag j
    rw [hu, hv, LieRing.of_associative_ring_bracket, Matrix.diagonal_mul_diagonal,
      Matrix.diagonal_mul_diagonal]
    ext r s; simp only [Matrix.sub_apply, Matrix.diagonal_apply]
    by_cases hrs : r = s
    · subst hrs; simp [mul_comm]
    · simp [hrs]
  lie_E_F_self := hEF_self
  lie_E_F_of_ne := hEF_ne
  lie_H_E := hHE
  lie_H_F i j := by
    obtain ⟨u, hu⟩ := hH_diag i
    have hH_sym : H i = Matrix.diagonal (fun a ↦ (d a)⁻¹) * (H i)ᵀ * Matrix.diagonal d := by
      rw [hu, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
      ext r s; simp only [Matrix.diagonal_apply]
      by_cases hrs : r = s
      · subst hrs; simp only [↓reduceIte]; field_simp [hd r]
      · simp [hrs]
    rw [hH_sym, hF j, diagConjTranspose_lie d hd, hHE i j, ← Int.cast_smul_eq_zsmul ℚ,
      Matrix.transpose_smul, Matrix.mul_smul, Matrix.smul_mul, ← hF j, Int.cast_smul_eq_zsmul]
  ad_pow_lie_E_E := hadE
  ad_pow_lie_F_F i j := by
    rw [hF i, hF j, diagConjTranspose_lie d hd, map_neg, diagConjTranspose_ad_pow d hd, hadE i j,
      Matrix.transpose_zero, Matrix.mul_zero, Matrix.zero_mul, smul_zero, neg_zero]

/-- Helper for `mkMatrixChevalleyDatum`: divided-power integrality at exponent bound `d = 2`
follows from entrywise integrality of the matrix `A`. -/
theorem dividedPower_mem_int_of_sq_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : ∀ r s, ∃ z : ℤ, (z : ℚ) = A r s) :
    ∀ k < 2, ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (A ^ k) r s) := by
  intro k hk r s
  rcases (show k = 0 ∨ k = 1 by omega) with rfl | rfl
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, Matrix.one_apply]
    by_cases hrs : r = s
    · exact ⟨1, by simp [hrs]⟩
    · exact ⟨0, by simp [hrs]⟩
  · simpa using hA r s

/-- Helper for `mkMatrixChevalleyDatum`: divided-power integrality at exponent bound `d = 3`
follows from entrywise integrality of `A` and `(2 : ℚ)⁻¹ • A ^ 2`. -/
theorem dividedPower_mem_int_of_cube_zero {m : ℕ} {A : Matrix (Fin m) (Fin m) ℚ}
    (hA : ∀ r s, ∃ z : ℤ, (z : ℚ) = A r s)
    (hA2 : ∀ r s, ∃ z : ℤ, (z : ℚ) = (2 : ℚ)⁻¹ * (A ^ 2) r s) :
    ∀ k < 3, ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (A ^ k) r s) := by
  intro k hk r s
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 by omega) with rfl | rfl | rfl
  · simp only [Nat.factorial_zero, Nat.cast_one, inv_one, pow_zero, one_mul, Matrix.one_apply]
    by_cases hrs : r = s
    · exact ⟨1, by simp [hrs]⟩
    · exact ⟨0, by simp [hrs]⟩
  · simpa using hA r s
  · simpa [Nat.factorial] using hA2 r s

/-- Helper to build a `ℤ`-basis of `Submodule.span ℤ (Set.range wt)` when `idx : Fin r → Fin m`
selects `r` linearly independent weights whose `ℤ`-span contains every `wt a`. -/
noncomputable def weightLatticeBasisOfSubfamily {r m : ℕ} (wt : Fin m → Fin r → ℤ)
    (idx : Fin r → Fin m)
    (hindep : LinearIndependent ℤ (fun i : Fin r ↦ wt (idx i)))
    (hspan : ∀ a : Fin m, wt a ∈ Submodule.span ℤ (Set.range fun i : Fin r ↦ wt (idx i))) :
    Module.Basis (Fin r) ℤ (Submodule.span ℤ (Set.range wt)) :=
  (Module.Basis.span hindep).map (LinearEquiv.ofEq _ _ (le_antisymm
    (Submodule.span_le.mpr (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨idx i, rfl⟩))
    (Submodule.span_le.mpr (by rintro _ ⟨a, rfl⟩; exact hspan a))))

/-- The rational Lie homomorphism `t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin m) (Fin m) ℚ` induced by a
matrix Serre system `(H, E, F)`. -/
noncomputable def matrixSerreLieHom {t : DynkinType} {ht : t.Valid} {m : ℕ}
    {H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ}
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F) :
    t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin m) (Fin m) ℚ :=
  (TauCeti.serreLift hSerre).comp (t.serreLiftEquiv ht).symm.toLieHom

/-- `matrixSerreLieHom` maps the simple Cartan generator `h_i` to `H i`. -/
@[simp] theorem matrixSerreLieHom_h {t : DynkinType} {ht : t.Valid} {m : ℕ}
    {H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ}
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F) (i : Fin t.rank) :
    matrixSerreLieHom hSerre ((t.lieBasis ht).h i) = H i := by simp [matrixSerreLieHom]

/-- `matrixSerreLieHom` maps the simple positive root generator `e_i` to `E i`. -/
@[simp] theorem matrixSerreLieHom_e {t : DynkinType} {ht : t.Valid} {m : ℕ}
    {H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ}
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F) (i : Fin t.rank) :
    matrixSerreLieHom hSerre ((t.lieBasis ht).e i) = E i := by simp [matrixSerreLieHom]

/-- `matrixSerreLieHom` maps the simple negative root generator `f_i` to `F i`. -/
@[simp] theorem matrixSerreLieHom_f {t : DynkinType} {ht : t.Valid} {m : ℕ}
    {H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ}
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F) (i : Fin t.rank) :
    matrixSerreLieHom hSerre ((t.lieBasis ht).f i) = F i := by simp [matrixSerreLieHom]

/-- Build a `ChevalleyDatum t ht` from a rational matrix Serre system `(H, E, F)` acting on
`Fin m → ℚ` with coordinate lattice `ℤ^m`. -/
@[expose] noncomputable def mkMatrixChevalleyDatum {t : DynkinType} {ht : t.Valid} {m : ℕ}
    (H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ)
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (wt : Fin m → Fin t.rank → ℤ)
    (hH_diag : ∀ i, H i = Matrix.diagonal (fun a ↦ (wt a i : ℚ)))
    (hH_indep : LinearIndependent ℚ H)
    (d : ℕ)
    (hE_pow : ∀ i, E i ^ d = 0)
    (hF_pow : ∀ i, F i ^ d = 0)
    (hE_div : ∀ i k, k < d → ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (E i ^ k) r s))
    (hF_div : ∀ i k, k < d → ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (F i ^ k) r s))
    (wBasis : Module.Basis (Fin t.rank) ℤ (Submodule.span ℤ (Set.range wt))) :
    ChevalleyDatum t ht :=
  let φ : t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin m) (Fin m) ℚ := matrixSerreLieHom hSerre
  let ρ_lie : t.lieAlgebra ht →ₗ⁅ℚ⁆ Module.End ℚ (Fin m → ℚ) :=
    (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin m)).toAlgHom.toLieHom.comp φ
  let ρ : _root_.UniversalEnvelopingAlgebra ℚ (t.lieAlgebra ht) →ₐ[ℚ] Module.End ℚ (Fin m → ℚ) :=
    _root_.UniversalEnvelopingAlgebra.lift ℚ ρ_lie
  have hρ_ι : ∀ x : t.lieAlgebra ht,
      ρ (_root_.UniversalEnvelopingAlgebra.ι ℚ x) = Matrix.mulVecLin (φ x) := fun x ↦ by
    simp only [ρ, _root_.UniversalEnvelopingAlgebra.lift_ι_apply, ρ_lie, LieHom.comp_apply]; rfl
  have hwt_std : ∀ a : Fin m, IsCartanWeightVector (t.lieBasis ht).h ρ (wt a) (Pi.single a 1) := by
    intro a
    refine (isCartanWeightVector_iff (t.lieBasis ht).h ρ).mpr fun i ↦ ?_
    rw [hρ_ι, matrixSerreLieHom_h, hH_diag i, Matrix.mulVecLin_apply]
    ext r; simp only [Matrix.mulVec_diagonal, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
    by_cases hra : r = a
    · subst hra; simp
    · simp [hra]
  { carrier := Fin m → ℚ
    representation := ρ
    injective_representation_ι := by
      intro x y hxy; dsimp only at hxy; rw [hρ_ι, hρ_ι] at hxy
      have hφ_eq : φ x = φ y := Matrix.toLin'.injective hxy
      exact injective_of_linearIndependent_h φ (by simpa [φ] using hH_indep) hφ_eq
    lattice := (TauCeti.coordinateLattice (Fin m)).toAddSubgroup
    representation_mem_lattice := by
      intro u hu v hv; change ρ u v ∈ TauCeti.coordinateLattice (Fin m)
      refine kostantForm_apply_mem_coordinateLattice_of_pow_eq_zero
        (t.lieBasis ht).rootGenerator (t.lieBasis ht).h ρ d ?_ ?_ hwt_std hu hv
      · intro k
        rw [hρ_ι]; change (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin m) (φ _)) ^ d = 0
        rw [← map_pow]
        rcases k with i | i
        · simp only [LieAlgebra.Basis.rootGenerator_inl, φ, matrixSerreLieHom_e, hE_pow i, map_zero]
        · simp only [LieAlgebra.Basis.rootGenerator_inr, φ, matrixSerreLieHom_f, hF_pow i, map_zero]
      · intro k n hn w hw
        rw [hρ_ι, TauCeti.Associative.dividedPower_def]
        change ((n.factorial : ℚ)⁻¹ • (Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin m) (φ _)) ^ n) w ∈
          TauCeti.coordinateLattice (Fin m)
        rw [← map_pow]; rw [TauCeti.mem_coordinateLattice_iff] at hw ⊢; intro r
        have hdiv : ∀ r s, ∃ z : ℤ,
            (z : ℚ) = ((n.factorial : ℚ)⁻¹ * (φ ((t.lieBasis ht).rootGenerator k) ^ n) r s) := by
          rcases k with i | i
          · simpa [φ] using hE_div i n hn
          · simpa [φ] using hF_div i n hn
        choose Z hZ using hdiv; choose W hW using hw
        refine ⟨∑ s : Fin m, Z r s * W s, ?_⟩
        simp only [Int.cast_sum, Int.cast_mul, hZ, hW, LinearMap.smul_apply, Pi.smul_apply,
          Matrix.toLinAlgEquiv'_apply, Matrix.mulVec, dotProduct, smul_eq_mul, Finset.mul_sum,
          mul_assoc]
    span_lattice_eq_top := (TauCeti.instIsFullLatticeCoordinateLattice (Fin m)).span_eq_top
    dim := m
    basis := TauCeti.coordinateLatticeBasis (Fin m)
    weight := wt
    isCartanWeightVector_basis := fun a ↦ by
      change IsCartanWeightVector (t.lieBasis ht).h ρ (wt a)
        ((TauCeti.coordinateLatticeBasis (Fin m) a : TauCeti.coordinateLattice (Fin m)) : Fin m → ℚ)
      rw [TauCeti.coe_coordinateLatticeBasis, Pi.basisFun_apply]; exact hwt_std a
    weightLatticeBasis := wBasis }

/-- The rational matrix representation of `mkMatrixChevalleyDatum` equals `matrixSerreLieHom`. -/
theorem matrixRepRat_mkMatrixChevalleyDatum {t : DynkinType} {ht : t.Valid} {m : ℕ}
    (H E F : Fin t.rank → Matrix (Fin m) (Fin m) ℚ)
    (hSerre : TauCeti.IsSerreSystem ℚ t.cartanMatrixᵀ H E F)
    (wt : Fin m → Fin t.rank → ℤ)
    (hH_diag : ∀ i, H i = Matrix.diagonal (fun a ↦ (wt a i : ℚ)))
    (hH_indep : LinearIndependent ℚ H)
    (d : ℕ)
    (hE_pow : ∀ i, E i ^ d = 0)
    (hF_pow : ∀ i, F i ^ d = 0)
    (hE_div : ∀ i k, k < d → ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (E i ^ k) r s))
    (hF_div : ∀ i k, k < d → ∀ r s, ∃ z : ℤ, (z : ℚ) = ((k.factorial : ℚ)⁻¹ * (F i ^ k) r s))
    (wBasis : Module.Basis (Fin t.rank) ℤ (Submodule.span ℤ (Set.range wt)))
    (x : t.lieAlgebra ht) :
    (mkMatrixChevalleyDatum (ht := ht) H E F hSerre wt hH_diag hH_indep d hE_pow hF_pow
      hE_div hF_div wBasis).matrixRepRat x = matrixSerreLieHom (ht := ht) hSerre x := by
  let D := mkMatrixChevalleyDatum (ht := ht) H E F hSerre wt hH_diag hH_indep d hE_pow hF_pow
    hE_div hF_div wBasis
  change D.matrixRepRat x = matrixSerreLieHom (ht := ht) hSerre x; rw [D.matrixRepRat_apply]
  ext r s; rw [LinearMap.toMatrix_apply]
  have hrat : ∀ a : Fin D.dim, D.ratBasis a = Pi.single (a : Fin m) (1 : ℚ) := fun a ↦
    (D.ratBasis_apply a).trans
      ((TauCeti.coe_coordinateLatticeBasis (Fin m) a).trans (Pi.basisFun_apply ℚ (Fin m) a))
  have hcoord : ∀ v : Fin m → ℚ, v = ∑ k : Fin m, v k • Pi.single k (1 : ℚ) := fun v ↦ by
    ext j; rw [Finset.sum_apply, Finset.sum_eq_single j]
    · simp
    · intro k _ hkj; simp [Pi.single_eq_of_ne (fun h ↦ hkj h.symm)]
    · intro h; exact (h (Finset.mem_univ j)).elim
  have hrepr : ∀ v : D.carrier, D.ratBasis.repr v r = (v : Fin m → ℚ) r := fun v ↦ by
    conv_lhs =>
      rw [show v = ∑ k : Fin D.dim, (v : Fin m → ℚ) k • D.ratBasis k by
        simp_rw [hrat]; exact hcoord v]
    rw [map_sum, FunLike.coe_sum, Finset.sum_apply, Finset.sum_eq_single r]
    · rw [map_smul, Module.Basis.repr_self]; simp
    · intro k _ hkr
      rw [map_smul, Module.Basis.repr_self, FunLike.coe_smul, Pi.smul_apply,
        Finsupp.single_eq_of_ne hkr.symm, smul_zero]
    · intro h; exact (h (Finset.mem_univ r)).elim
  rw [hrepr, hrat s]
  let r' : Fin m := r; let s' : Fin m := s
  change ((_root_.UniversalEnvelopingAlgebra.lift ℚ
    ((Matrix.toLinAlgEquiv' (R := ℚ) (n := Fin m)).toAlgHom.toLieHom.comp
      (matrixSerreLieHom (ht := ht) hSerre))
    (_root_.UniversalEnvelopingAlgebra.ι ℚ x)) (Pi.single s' 1)) r' =
    matrixSerreLieHom (ht := ht) hSerre x r' s'
  rw [_root_.UniversalEnvelopingAlgebra.lift_ι_apply]
  change (matrixSerreLieHom (ht := ht) hSerre x *ᵥ Pi.single s' 1) r' = _
  simp [Matrix.mulVec_single]

/-- Over a characteristic-zero field `K`, if a Lie subalgebra `S` of
`Matrix (Fin D.dim) (Fin D.dim) K` contains the images of all simple generators `e_i, f_i` and
has `finrank K S ≤ t.rank + t.numRoots`, then `D.lieImage K = S`. -/
theorem ChevalleyDatum.lieImage_eq_of_le_of_finrank {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K]
    (S : LieSubalgebra K (Matrix (Fin D.dim) (Fin D.dim) K))
    (hE : ∀ i : Fin t.rank, D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).e i) ∈ S)
    (hF : ∀ i : Fin t.rank, D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).f i) ∈ S)
    (hdim : Module.finrank K S ≤ t.rank + t.numRoots) :
    D.lieImage K = S := by
  let fRat : t.lieAlgebra ht →ₗ⁅ℚ⁆ Matrix (Fin D.dim) (Fin D.dim) K :=
    { toFun := fun x ↦ D.matrixRep K (1 ⊗ₜ[ℚ] x)
      map_add' := fun x y ↦ by rw [TensorProduct.tmul_add, map_add]
      map_smul' := fun q x ↦ by
        rw [TensorProduct.tmul_smul, ← algebraMap_smul K q, map_smul, RingHom.id_apply,
          algebraMap_smul]
      map_lie' := fun {x y} ↦ by
        rw [← LieHom.map_lie, LieAlgebra.ExtendScalars.bracket_tmul, mul_one] }
  let S_rat : LieSubalgebra ℚ (t.lieAlgebra ht) :=
    { toSubmodule :=
        { carrier := { x | fRat x ∈ S }
          add_mem' := fun hx hy ↦ by change fRat (_ + _) ∈ S; rw [map_add]; exact S.add_mem hx hy
          zero_mem' := by change fRat 0 ∈ S; rw [map_zero]; exact S.zero_mem
          smul_mem' := fun q x hx ↦ by
            change fRat (q • x) ∈ S; rw [map_smul, ← algebraMap_smul K q]
            exact S.smul_mem _ hx }
      lie_mem' := fun hx hy ↦ by
        change fRat ⁅_, _⁆ ∈ S; rw [LieHom.map_lie]; exact S.lie_mem hx hy }
  have hSrat_top : S_rat = ⊤ := by
    rw [eq_top_iff, ← (t.lieBasis ht).span_ef, LieSubalgebra.lieSpan_le]
    rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
    · exact hE i
    · exact hF i
  have hle : (D.lieImage K).toSubmodule ≤ S.toSubmodule := by
    rintro _ ⟨z, rfl⟩
    induction z using TensorProduct.inductionOn with
    | tmul c x =>
      have hx : fRat x ∈ S := by
        have hmem : x ∈ S_rat := by rw [hSrat_top]; trivial
        exact hmem
      have hcx : c ⊗ₜ[ℚ] x = c • ((1 : K) ⊗ₜ[ℚ] x) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hcx, map_smul]; exact S.smul_mem c hx
    | add a b ha hb => rw [map_add]; exact S.add_mem ha hb
  have hfin : Module.finrank K (D.lieImage K).toSubmodule = t.rank + t.numRoots := by
    change Module.finrank K (D.lieImage K) = _
    rw [(D.lieImageEquiv K).toLinearEquiv.finrank_eq.symm, t.finrank_lieAlgebra_baseChange ht K]
  have hsub : (D.lieImage K).toSubmodule = S.toSubmodule :=
    Submodule.eq_of_le_of_finrank_le hle (by change Module.finrank K S ≤ _; omega)
  ext M; change M ∈ (D.lieImage K).toSubmodule ↔ M ∈ S.toSubmodule; rw [hsub]

end MatrixSerre

/-! ### Part 2: Parabolic nilradical Lie subalgebra -/

section ParabolicNilradical

variable (t : DynkinType) (ht : t.Valid)

/-- The set of roots of strictly positive `J`-parabolic height: the roots of `𝔲_J`. -/
def parabolicNilradicalRootSet (J : Set (Fin t.rank)) : Set (Fin t.numRoots) :=
  { γ : Fin t.numRoots | 0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) }

/-- A root lies in `parabolicNilradicalRootSet` iff its `J`-parabolic height is positive. -/
theorem mem_parabolicNilradicalRootSet_iff (J : Set (Fin t.rank)) {γ : Fin t.numRoots} :
    γ ∈ t.parabolicNilradicalRootSet ht J ↔
      0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
  Iff.rfl

/-- The nilradical root set `parabolicNilradicalRootSet` is contained in `parabolicRootSet`. -/
theorem parabolicNilradicalRootSet_subset_parabolicRootSet (J : Set (Fin t.rank)) :
    t.parabolicNilradicalRootSet ht J ⊆ t.parabolicRootSet ht J :=
  fun _ hγ ↦ (t.mem_parabolicRootSet_iff ht J).mpr (le_of_lt hγ)

/-- The root counts of the parabolic `𝔭_J` and its nilradical `𝔲_J` sum to `t.numRoots`. -/
theorem ncard_parabolicRootSet_add_ncard_parabolicNilradicalRootSet (J : Set (Fin t.rank)) :
    (t.parabolicRootSet ht J).ncard + (t.parabolicNilradicalRootSet ht J).ncard = t.numRoots := by
  have hinv : ∀ γ : Fin t.numRoots,
      (t.simplyConnectedRootDatum ht).reflectionPerm
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ)
        ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ) = γ := fun γ ↦ by
    apply (t.simplyConnectedRootDatum ht).root.injective
    rw [RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self,
      RootPairing.root_reflectionPerm, RootPairing.reflection_apply_self, neg_neg]
  let σ : Equiv.Perm (Fin t.numRoots) :=
    { toFun := fun γ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
      invFun := fun γ ↦ (t.simplyConnectedRootDatum ht).reflectionPerm γ γ
      left_inv := hinv
      right_inv := hinv }
  have himg : σ '' t.parabolicNilradicalRootSet ht J = (t.parabolicRootSet ht J)ᶜ := by
    ext γ; constructor
    · rintro ⟨δ, hδ, rfl⟩
      rw [Set.mem_compl_iff, t.mem_parabolicRootSet_iff ht J]
      change ¬ 0 ≤ t.parabolicHeight ht J
        ((t.rationalRootSystem ht).root ((t.simplyConnectedRootDatum ht).reflectionPerm δ δ))
      rw [t.parabolicHeight_root_reflectionPerm_self ht J δ]
      linarith [(t.mem_parabolicNilradicalRootSet_iff ht J).mp hδ]
    · intro hγ
      rw [Set.mem_compl_iff, t.mem_parabolicRootSet_iff ht J, not_le] at hγ
      refine ⟨σ γ, ?_, σ.apply_symm_apply γ⟩
      change 0 < t.parabolicHeight ht J
        ((t.rationalRootSystem ht).root ((t.simplyConnectedRootDatum ht).reflectionPerm γ γ))
      rw [t.parabolicHeight_root_reflectionPerm_self ht J γ]; linarith
  have hcard : (t.parabolicNilradicalRootSet ht J).ncard = (t.parabolicRootSet ht J)ᶜ.ncard := by
    rw [← himg, Set.ncard_image_of_injective _ σ.injective]
  rw [hcard, Set.ncard_add_ncard_compl, Nat.card_fin]

/-- The `ℚ`-submodule spanned by root vectors `e_γ` of strictly positive `J`-parabolic height. -/
noncomputable def parabolicNilradicalSubmoduleRat (J : Set (Fin t.rank)) :
    Submodule ℚ (t.lieAlgebra ht) :=
  Submodule.span ℚ (t.chevalleySystem ht '' t.parabolicNilradicalRootSet ht J)

private theorem parabolicNilradicalSubmoduleRat_lie_mem (J : Set (Fin t.rank))
    {x y : t.lieAlgebra ht}
    (hx : x ∈ t.parabolicNilradicalSubmoduleRat ht J)
    (hy : y ∈ t.parabolicNilradicalSubmoduleRat ht J) :
    ⁅x, y⁆ ∈ t.parabolicNilradicalSubmoduleRat ht J := by
  let U := t.parabolicNilradicalSubmoduleRat ht J
  let S := t.chevalleySystem ht '' t.parabolicNilradicalRootSet ht J
  have hgen : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ U := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩
    have hα' : 0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root α) := hα
    have hβ' : 0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root β) := hβ
    by_cases hsum : (t.simplyConnectedRootDatum ht).root α +
        (t.simplyConnectedRootDatum ht).root β ∈
        Set.range (t.simplyConnectedRootDatum ht).root
    · obtain ⟨γ, hγ⟩ := hsum
      rw [lie_chevalleySystem_eq_structureConstant_zsmul hγ, ← Int.cast_smul_eq_zsmul ℚ]
      refine Submodule.smul_mem U _ (Submodule.subset_span ⟨γ, ?_, rfl⟩)
      change 0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ)
      have hγ_rat : (t.rationalRootSystem ht).root γ =
          (t.rationalRootSystem ht).root α + (t.rationalRootSystem ht).root β := by
        ext k; have hk := congrFun hγ k
        simp only [Pi.add_apply] at hk
        simp only [root_rationalRootSystem, Pi.add_apply]; exact_mod_cast hk
      rw [hγ_rat, map_add]; exact add_pos hα' hβ'
    · have hne : (t.simplyConnectedRootDatum ht).root α +
          (t.simplyConnectedRootDatum ht).root β ≠ 0 := by
        intro hzero
        have hzero_rat : (t.rationalRootSystem ht).root α +
            (t.rationalRootSystem ht).root β = 0 := by
          ext k; have hk := congrFun hzero k
          simp only [Pi.add_apply, Pi.zero_apply] at hk
          simp only [root_rationalRootSystem, Pi.add_apply, Pi.zero_apply]; exact_mod_cast hk
        have h0 := congrArg (t.parabolicHeight ht J) hzero_rat
        rw [map_add, map_zero] at h0; linarith
      rw [lie_chevalleySystem_eq_zero hsum hne]; exact U.zero_mem
  have hleft : ∀ a ∈ S, ∀ v ∈ U, ⁅a, v⁆ ∈ U := fun a ha v hv ↦ by
    refine Submodule.span_induction (fun b hb ↦ hgen a ha b hb) ?_ ?_ ?_ hv
    · rw [lie_zero]; exact U.zero_mem
    · intro u w _ _ hu hw; rw [lie_add]; exact U.add_mem hu hw
    · intro c u _ hu; rw [lie_smul]; exact U.smul_mem c hu
  refine Submodule.span_induction (fun a ha ↦ hleft a ha y hy) ?_ ?_ ?_ hx
  · rw [zero_lie]; exact U.zero_mem
  · intro u w _ _ hu hw; rw [add_lie]; exact U.add_mem hu hw
  · intro c u _ hu; rw [smul_lie]; exact U.smul_mem c hu

/-- The parabolic nilradical Lie subalgebra `𝔲_J` over `ℚ`. -/
noncomputable def parabolicNilradicalRat (J : Set (Fin t.rank)) :
    LieSubalgebra ℚ (t.lieAlgebra ht) :=
  { toSubmodule := t.parabolicNilradicalSubmoduleRat ht J
    lie_mem' := fun hx hy ↦ t.parabolicNilradicalSubmoduleRat_lie_mem ht J hx hy }

/-- Over a characteristic-zero field `K`, the `K`-submodule spanned by `(1 ⊗ₜ e_γ)` for
`γ ∈ t.parabolicNilradicalRootSet ht J`. -/
noncomputable def parabolicNilradicalSubmodule (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) : Submodule K (K ⊗[ℚ] t.lieAlgebra ht) :=
  Submodule.span K
    ((fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicNilradicalRootSet ht J)

private theorem parabolicNilradicalSubmodule_lie_mem (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) {x y : K ⊗[ℚ] t.lieAlgebra ht}
    (hx : x ∈ t.parabolicNilradicalSubmodule ht K J)
    (hy : y ∈ t.parabolicNilradicalSubmodule ht K J) :
    ⁅x, y⁆ ∈ t.parabolicNilradicalSubmodule ht K J := by
  let S : Set (K ⊗[ℚ] t.lieAlgebra ht) :=
    (fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicNilradicalRootSet ht J
  let U := t.parabolicNilradicalSubmodule ht K J
  have hmap : ∀ z ∈ t.parabolicNilradicalRat ht J, (1 : K) ⊗ₜ[ℚ] z ∈ U := by
    intro z hz
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hz
    · rintro _ ⟨γ, hγ, rfl⟩; exact Submodule.subset_span ⟨γ, hγ, rfl⟩
    · rw [TensorProduct.tmul_zero]; exact U.zero_mem
    · intro u v _ _ hu hv; rw [TensorProduct.tmul_add]; exact U.add_mem hu hv
    · intro q u _ hu
      rw [TensorProduct.tmul_smul, ← algebraMap_smul K q]; exact U.smul_mem _ hu
  have hgen : ∀ a ∈ S, ∀ b ∈ S, ⁅a, b⁆ ∈ U := by
    rintro _ ⟨α, hα, rfl⟩ _ ⟨β, hβ, rfl⟩; rw [LieAlgebra.ExtendScalars.bracket_tmul, mul_one]
    exact hmap _ ((t.parabolicNilradicalRat ht J).lie_mem
      (Submodule.subset_span ⟨α, hα, rfl⟩) (Submodule.subset_span ⟨β, hβ, rfl⟩))
  have hleft : ∀ a ∈ S, ∀ v ∈ U, ⁅a, v⁆ ∈ U := fun a ha v hv ↦ by
    refine Submodule.span_induction (fun b hb ↦ hgen a ha b hb) ?_ ?_ ?_ hv
    · rw [lie_zero]; exact U.zero_mem
    · intro u w _ _ hu hw; rw [lie_add]; exact U.add_mem hu hw
    · intro c u _ hu; rw [lie_smul]; exact U.smul_mem c hu
  refine Submodule.span_induction (fun a ha ↦ hleft a ha y hy) ?_ ?_ ?_ hx
  · rw [zero_lie]; exact U.zero_mem
  · intro u w _ _ hu hw; rw [add_lie]; exact U.add_mem hu hw
  · intro c u _ hu; rw [smul_lie]; exact U.smul_mem c hu

/-- The parabolic nilradical Lie subalgebra `𝔲_J` over a characteristic-zero field `K`. -/
noncomputable def parabolicNilradical (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) :=
  { toSubmodule := t.parabolicNilradicalSubmodule ht K J
    lie_mem' := fun hx hy ↦ t.parabolicNilradicalSubmodule_lie_mem ht K J hx hy }

/-- The Borel nilradical Lie subalgebra `𝔫^+ = 𝔲_∅` over a characteristic-zero field `K`. -/
noncomputable abbrev borelNilradical (K : Type u) [Field K] [CharZero K] :
    LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht) :=
  t.parabolicNilradical ht K ∅

/-- In characteristic zero, `1 ⊗ₜ e_γ` belongs to `parabolicNilradical` for `γ` of positive
`J`-height. -/
theorem tmul_chevalleySystem_mem_parabolicNilradical (K : Type u) [Field K] [CharZero K]
    {J : Set (Fin t.rank)} {γ : Fin t.numRoots} (hγ : γ ∈ t.parabolicNilradicalRootSet ht J) :
    (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ ∈ t.parabolicNilradical ht K J :=
  Submodule.subset_span ⟨γ, hγ, rfl⟩

/-- Coordinate characterization of membership in `t.parabolicNilradical ht K J` in the Chevalley
basis `t.chevalleyBasisK ht K`. -/
theorem mem_parabolicNilradical_iff_repr (K : Type u) [Field K] [CharZero K]
    (J : Set (Fin t.rank)) (x : K ⊗[ℚ] t.lieAlgebra ht) :
    x ∈ t.parabolicNilradical ht K J ↔
      (∀ i : Fin t.rank, (t.chevalleyBasisK ht K).repr x (.inl i) = 0) ∧
      (∀ γ : Fin t.numRoots, γ ∉ t.parabolicNilradicalRootSet ht J →
        (t.chevalleyBasisK ht K).repr x (.inr γ) = 0) := by
  classical
  let b := t.chevalleyBasisK ht K
  let Iset : Set (Fin t.rank ⊕ Fin t.numRoots) := Sum.inr '' t.parabolicNilradicalRootSet ht J
  have hspan_eq : (t.parabolicNilradical ht K J).toSubmodule = Submodule.span K (b '' Iset) := by
    change Submodule.span K _ = Submodule.span K _; congr 1; ext y; constructor
    · rintro ⟨γ, hγ, rfl⟩; exact ⟨.inr γ, ⟨γ, hγ, rfl⟩, by simp [b]⟩
    · rintro ⟨s, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ, hγ, by simp [b]⟩
  change x ∈ (t.parabolicNilradical ht K J).toSubmodule ↔ _; rw [hspan_eq]; constructor
  · intro hx
    have hsupp : (b.repr x).support ⊆ Iset.toFinset := by
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
      · rintro _ ⟨s, hs, rfl⟩ k hk
        rw [Module.Basis.repr_self] at hk
        have hks : k = s := Finset.mem_singleton.mp (Finsupp.support_single_subset hk)
        subst hks; exact Set.mem_toFinset.mpr hs
      · simp
      · intro u v _ _ hu hv k hk
        rw [map_add] at hk
        exact (Finset.mem_union.mp (Finsupp.support_add hk)).elim (fun h ↦ hu h) (fun h ↦ hv h)
      · intro c u _ hu k hk
        rw [map_smul] at hk; exact hu (Finsupp.support_smul hk)
    constructor
    · intro i
      by_contra hne
      have hmem := Set.mem_toFinset.mp (hsupp (Finsupp.mem_support_iff.mpr hne))
      rcases hmem with ⟨γ, _, h⟩; cases h
    · intro γ hγ
      by_contra hne
      have hmem := Set.mem_toFinset.mp (hsupp (Finsupp.mem_support_iff.mpr hne))
      rcases hmem with ⟨γ', hγ', h⟩
      exact hγ (Sum.inr.inj h ▸ hγ')
  · rintro ⟨hH, hR⟩
    rw [← b.sum_repr x]
    refine Submodule.sum_mem _ fun k _ ↦ ?_
    rcases k with i | γ
    · rw [hH i, zero_smul]; exact Submodule.zero_mem _
    · by_cases hγ : γ ∈ t.parabolicNilradicalRootSet ht J
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨.inr γ, ⟨γ, hγ, rfl⟩, rfl⟩)
      · rw [hR γ hγ, zero_smul]; exact Submodule.zero_mem _

/-- Over a characteristic-zero field `K`, the `K`-dimension of `parabolicNilradical` equals the
cardinality of its root set. -/
theorem finrank_parabolicNilradical (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    Module.finrank K (t.parabolicNilradical ht K J) =
      (t.parabolicNilradicalRootSet ht J).ncard := by
  classical
  let b := t.chevalleyBasisK ht K
  let Iset : Set (Fin t.rank ⊕ Fin t.numRoots) := Sum.inr '' t.parabolicNilradicalRootSet ht J
  have hspan_eq : (t.parabolicNilradical ht K J).toSubmodule = Submodule.span K (b '' Iset) := by
    change Submodule.span K _ = Submodule.span K _; congr 1; ext y; constructor
    · rintro ⟨γ, hγ, rfl⟩; exact ⟨.inr γ, ⟨γ, hγ, rfl⟩, by simp [b]⟩
    · rintro ⟨s, ⟨γ, hγ, rfl⟩, rfl⟩; exact ⟨γ, hγ, by simp [b]⟩
  have hind : LinearIndependent K (fun s : Iset ↦ b s.val) :=
    b.linearIndependent.comp _ Subtype.val_injective
  have hrange : Set.range (fun s : Iset ↦ b s.val) = b '' Iset := by
    ext y; simp [Set.mem_range, Set.mem_image]
  let bU : Module.Basis Iset K (t.parabolicNilradical ht K J).toSubmodule :=
    (Module.Basis.span hind).map (LinearEquiv.ofEq _ _ (by rw [hrange, ← hspan_eq]))
  change Module.finrank K (t.parabolicNilradical ht K J).toSubmodule = _
  rw [Module.finrank_eq_card_basis bU]
  have hcard : Nat.card Iset = Iset.ncard := (Set.ncard_def Iset).symm
  rw [← Nat.card_eq_fintype_card, hcard]; exact Set.ncard_image_of_injective _ Sum.inr_injective

/-- Over a characteristic-zero field `K`, the `K`-dimensions of `𝔭_J` and `𝔲_J` sum to
`finrank K (K ⊗[ℚ] t.lieAlgebra ht)`. -/
theorem finrank_parabolicLieSubalgebra_add_finrank_parabolicNilradical
    (K : Type u) [Field K] [CharZero K] (J : Set (Fin t.rank)) :
    Module.finrank K (t.parabolicLieSubalgebra ht K J) +
      Module.finrank K (t.parabolicNilradical ht K J) =
      Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) := by
  rw [t.finrank_parabolicLieSubalgebra ht K J, t.finrank_parabolicNilradical ht K J,
    t.finrank_lieAlgebra_baseChange ht K, add_assoc,
    t.ncard_parabolicRootSet_add_ncard_parabolicNilradicalRootSet ht J]

end ParabolicNilradical

/-! ### Part 3: Degree-grading characterization of parabolics, nilradicals, and invariant forms -/

section DegreeGrading

namespace ChevalleyDatum

attribute [local instance 100] LieRing.ofAssociativeRing

variable {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
variable (K : Type u) [Field K] [CharZero K]

/-- Over a characteristic-zero field `K`, every nonzero entry `(r, s)` of
`D.matrixRep K (1 ⊗ₜ e_γ)` satisfies `D.weight r - D.weight s = root γ`. -/
theorem weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero (γ : Fin t.numRoots)
    {r s : Fin D.dim} (hne : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s ≠ 0) :
    D.weight r - D.weight s = (t.simplyConnectedRootDatum ht).root γ := by
  by_contra h; exact hne (D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ h)

private theorem deg_sub_eq_of_weight_sub_eq_root {J : Set (Fin t.rank)}
    {deg : Fin D.dim → ℤ} {scale : ℚ}
    (hdeg : ∀ r s : Fin D.dim, ((deg r - deg s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht J (fun k ↦ ((D.weight r k - D.weight s k : ℤ) : ℚ)))
    {γ : Fin t.numRoots} {r s : Fin D.dim}
    (hrs : D.weight r - D.weight s = (t.simplyConnectedRootDatum ht).root γ) :
    ((deg r - deg s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) := by
  rw [hdeg r s]; congr 2; ext k
  have hk := congrFun hrs k
  simp only [Pi.sub_apply] at hk; simp only [root_rationalRootSystem]; exact_mod_cast hk

private theorem repr_root_eq_zero_of_entry_zero (z : K ⊗[ℚ] t.lieAlgebra ht) (γ : Fin t.numRoots)
    (hzero : ∀ r s : Fin D.dim,
      D.weight r - D.weight s = (t.simplyConnectedRootDatum ht).root γ →
      D.matrixRep K z r s = 0) :
    (t.chevalleyBasisK ht K).repr z (.inr γ) = 0 := by
  have he_ne : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ≠ 0 := by
    intro h0
    have hz0 := D.matrixRep_injective K (h0.trans (map_zero _).symm)
    have hb := (t.chevalleyBasisK ht K).ne_zero (.inr γ)
    rw [t.chevalleyBasisK_inr] at hb; exact hb hz0
  have hex : ∃ r s : Fin D.dim, D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s ≠ 0 := by
    by_contra hall; push Not at hall; exact he_ne (Matrix.ext fun r s ↦ hall r s)
  obtain ⟨r, s, hrs_ne⟩ := hex
  have hwt_eq := D.weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero K γ hrs_ne
  have hne_rs : r ≠ s := by
    intro heq; subst heq
    exact (t.simplyConnectedRootDatum ht).ne_zero γ (by simpa using hwt_eq.symm)
  have hMrs : D.matrixRep K z r s = 0 := hzero r s hwt_eq
  have hexp : D.matrixRep K z r s =
      (t.chevalleyBasisK ht K).repr z (.inr γ) *
        D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s := by
    conv_lhs => rw [← (t.chevalleyBasisK ht K).sum_repr z]
    rw [map_sum, Matrix.sum_apply, Finset.sum_eq_single (Sum.inr γ)]
    · rw [map_smul, Matrix.smul_apply, smul_eq_mul, t.chevalleyBasisK_inr]
    · intro k _ hk
      rw [map_smul, Matrix.smul_apply, smul_eq_mul]
      rcases k with i | γ'
      · rw [t.chevalleyBasisK_inl, D.matrixRep_tmul, one_smul, Matrix.map_apply, D.matrixRepRat_h,
          Matrix.diagonal_apply_ne _ hne_rs, map_zero, mul_zero]
      · have hγne : γ' ≠ γ := fun h ↦ hk (congrArg Sum.inr h)
        rw [t.chevalleyBasisK_inr, D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ',
          mul_zero]
        rw [hwt_eq]; exact fun h ↦ hγne ((t.simplyConnectedRootDatum ht).root.injective h.symm)
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [hexp] at hMrs; exact (mul_eq_zero.mp hMrs).resolve_right hrs_ne

/-- Matrix entry characterization of `t.parabolicLieSubalgebra ht K J` with respect to any integer
degree grading `deg : Fin D.dim → ℤ` positively proportional to `t.parabolicHeight ht J`. -/
theorem mem_map_parabolicLieSubalgebra_iff_of_deg {J : Set (Fin t.rank)}
    (deg : Fin D.dim → ℤ) (scale : ℚ) (hscale : 0 < scale)
    (hdeg : ∀ r s : Fin D.dim, ((deg r - deg s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht J (fun k ↦ ((D.weight r k - D.weight s k : ℤ) : ℚ)))
    (M : Matrix (Fin D.dim) (Fin D.dim) K) :
    M ∈ (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) ↔
      M ∈ D.lieImage K ∧ ∀ r s : Fin D.dim, deg r < deg s → M r s = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, fun r s hrs ↦ ?_⟩
    change D.matrixRep K z r s = 0
    rw [← (t.chevalleyBasisK ht K).sum_repr z, map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    rcases k with i | γ
    · rw [t.chevalleyBasisK_inl, D.matrixRep_tmul, one_smul, Matrix.map_apply, D.matrixRepRat_h]
      have hne : r ≠ s := fun h ↦ (lt_irrefl (deg r)) (h ▸ hrs)
      rw [Matrix.diagonal_apply_ne _ hne, map_zero, mul_zero]
    · by_cases hγ : γ ∈ t.parabolicRootSet ht J
      · rw [t.chevalleyBasisK_inr]
        have h0 : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s = 0 := by
          apply D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ; intro heq
          have hd := D.deg_sub_eq_of_weight_sub_eq_root hdeg heq
          have hneg : ((deg r - deg s : ℤ) : ℚ) < 0 := by exact_mod_cast sub_neg.mpr hrs
          have hnonneg : 0 ≤ scale * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
            mul_nonneg (le_of_lt hscale) ((t.mem_parabolicRootSet_iff ht J).mp hγ)
          linarith
        rw [h0, mul_zero]
      · rw [(t.mem_parabolicLieSubalgebra_iff_repr ht K J z).mp hz γ hγ, zero_mul]
  · rintro ⟨⟨z, rfl⟩, hzero⟩
    refine ⟨z, (t.mem_parabolicLieSubalgebra_iff_repr ht K J z).mpr fun γ hγ ↦ ?_, rfl⟩
    refine D.repr_root_eq_zero_of_entry_zero K z γ fun r s hwt_eq ↦ hzero r s ?_
    have hneg_h : t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) < 0 :=
      not_le.mp (mt (t.mem_parabolicRootSet_iff ht J).mpr hγ)
    have hneg_d : ((deg r - deg s : ℤ) : ℚ) < 0 := by
      rw [D.deg_sub_eq_of_weight_sub_eq_root hdeg hwt_eq]; exact mul_neg_of_pos_of_neg hscale hneg_h
    have : deg r - deg s < 0 := by exact_mod_cast hneg_d
    omega

/-- Matrix entry characterization of `t.parabolicNilradical ht K J` with respect to any integer
degree grading `deg : Fin D.dim → ℤ` positively proportional to `t.parabolicHeight ht J`. -/
theorem mem_map_parabolicNilradical_iff_of_deg {J : Set (Fin t.rank)}
    (deg : Fin D.dim → ℤ) (scale : ℚ) (hscale : 0 < scale)
    (hdeg : ∀ r s : Fin D.dim, ((deg r - deg s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht J (fun k ↦ ((D.weight r k - D.weight s k : ℤ) : ℚ)))
    (M : Matrix (Fin D.dim) (Fin D.dim) K) :
    M ∈ (t.parabolicNilradical ht K J).map (D.matrixRep K) ↔
      M ∈ D.lieImage K ∧ ∀ r s : Fin D.dim, deg r ≤ deg s → M r s = 0 := by
  constructor
  · rintro ⟨z, hz, rfl⟩
    refine ⟨⟨z, rfl⟩, fun r s hrs ↦ ?_⟩
    change D.matrixRep K z r s = 0
    obtain ⟨hH, hR⟩ := (t.mem_parabolicNilradical_iff_repr ht K J z).mp hz
    rw [← (t.chevalleyBasisK ht K).sum_repr z, map_sum, Matrix.sum_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [map_smul, Matrix.smul_apply, smul_eq_mul]
    rcases k with i | γ
    · rw [hH i, zero_mul]
    · by_cases hγ : γ ∈ t.parabolicNilradicalRootSet ht J
      · rw [t.chevalleyBasisK_inr]
        have h0 : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) r s = 0 := by
          apply D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ; intro heq
          have hd := D.deg_sub_eq_of_weight_sub_eq_root hdeg heq
          have hnonpos : ((deg r - deg s : ℤ) : ℚ) ≤ 0 := by exact_mod_cast sub_nonpos.mpr hrs
          have hpos : 0 < scale * t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
            mul_pos hscale ((t.mem_parabolicNilradicalRootSet_iff ht J).mp hγ)
          linarith
        rw [h0, mul_zero]
      · rw [hR γ hγ, zero_mul]
  · rintro ⟨⟨z, rfl⟩, hzero⟩
    have hR : ∀ γ : Fin t.numRoots, γ ∉ t.parabolicNilradicalRootSet ht J →
        (t.chevalleyBasisK ht K).repr z (.inr γ) = 0 := by
      intro γ hγ
      refine D.repr_root_eq_zero_of_entry_zero K z γ fun r s hwt_eq ↦ hzero r s ?_
      have hnonpos_h : t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) ≤ 0 :=
        not_lt.mp (mt (t.mem_parabolicNilradicalRootSet_iff ht J).mpr hγ)
      have hnonpos_d : ((deg r - deg s : ℤ) : ℚ) ≤ 0 := by
        rw [D.deg_sub_eq_of_weight_sub_eq_root hdeg hwt_eq]
        exact mul_nonpos_of_nonneg_of_nonpos (le_of_lt hscale) hnonpos_h
      have : deg r - deg s ≤ 0 := by exact_mod_cast hnonpos_d
      omega
    have hH : ∀ i : Fin t.rank, (t.chevalleyBasisK ht K).repr z (.inl i) = 0 := by
      let zH : K ⊗[ℚ] t.lieAlgebra ht :=
        ∑ i : Fin t.rank, (t.chevalleyBasisK ht K).repr z (.inl i) • t.chevalleyBasisK ht K (.inl i)
      have hzH_mat : D.matrixRep K zH = 0 := by
        ext r s
        by_cases hrs : r = s
        · subst hrs
          have hMrr : D.matrixRep K z r r = 0 := hzero r r le_rfl
          have hdiag : D.matrixRep K z r r = D.matrixRep K zH r r := by
            conv_lhs => rw [← (t.chevalleyBasisK ht K).sum_repr z]
            rw [map_sum, Fintype.sum_sum_type, Matrix.add_apply, Matrix.sum_apply, Matrix.sum_apply]
            have hroots : ∑ γ : Fin t.numRoots,
                D.matrixRep K ((t.chevalleyBasisK ht K).repr z (.inr γ) •
                  t.chevalleyBasisK ht K (.inr γ)) r r = 0 := by
              refine Finset.sum_eq_zero fun γ _ ↦ ?_
              rw [map_smul, Matrix.smul_apply, smul_eq_mul, t.chevalleyBasisK_inr,
                D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ, mul_zero]
              simp only [sub_self]; exact ((t.simplyConnectedRootDatum ht).ne_zero γ).symm
            rw [hroots, add_zero, map_sum, Matrix.sum_apply]
          rw [← hdiag, hMrr, Matrix.zero_apply]
        · rw [map_sum, Matrix.sum_apply, Matrix.zero_apply]
          refine Finset.sum_eq_zero fun i _ ↦ ?_
          rw [map_smul, Matrix.smul_apply, smul_eq_mul, t.chevalleyBasisK_inl, D.matrixRep_tmul,
            one_smul, Matrix.map_apply, D.matrixRepRat_h, Matrix.diagonal_apply_ne _ hrs,
            map_zero, mul_zero]
      have hzH0 : zH = 0 := D.matrixRep_injective K (hzH_mat.trans (map_zero _).symm)
      intro i
      have hi := congrArg (fun w ↦ (t.chevalleyBasisK ht K).repr w (.inl i)) hzH0
      simp only [zH, map_sum, map_smul, Module.Basis.repr_self, FunLike.coe_sum,
        FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply, Finsupp.single_apply, smul_eq_mul,
        map_zero, FunLike.coe_zero, Pi.zero_apply] at hi
      rw [Finset.sum_eq_single i] at hi
      · simpa using hi
      · intro j _ hji; simp [hji.symm]
      · intro h; exact (h (Finset.mem_univ i)).elim
    exact ⟨z, (t.mem_parabolicNilradical_iff_repr ht K J z).mpr ⟨hH, hR⟩, rfl⟩

/-- Over a characteristic-zero field `K`, every matrix `p ∈ D.standardParabolic K J` is block
upper-triangular with respect to any integer degree grading `deg` positively proportional to
`t.parabolicHeight ht J`. -/
theorem standardParabolic_apply_eq_zero_of_deg_lt {J : Set (Fin t.rank)}
    (deg : Fin D.dim → ℤ) (scale : ℚ) (hscale : 0 < scale)
    (hdeg : ∀ r s : Fin D.dim, ((deg r - deg s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht J (fun k ↦ ((D.weight r k - D.weight s k : ℤ) : ℚ)))
    (p : D.standardParabolic K J) {r s : Fin D.dim} (hrs : deg r < deg s) :
    ((p : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0 := by
  have hle : D.standardParabolic K J ≤
      (GeneralLinear.weightParabolicPoints K deg K).comap (D.points K).subtype := by
    rw [D.standardParabolic_le_iff K, D.borelSubgroup_le_iff K]
    have hexp : ∀ {γ : Fin t.numRoots}, γ ∈ t.parabolicRootSet ht J →
        ∀ u : Multiplicative K,
          D.rootSubgroupPoints γ K u ∈
            (GeneralLinear.weightParabolicPoints K deg K).comap (D.points K).subtype := by
      intro γ hγ u
      rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
      have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
      rw [hu, D.coe_rootSubgroupPoints_eq_expSMulHom K, TauCeti.coe_expSMulHom, toAdd_ofAdd]
      let X := Multiplicative.toAdd u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      have hX_bt : X ∈ Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ deg) := by
        change X.BlockTriangular (OrderDual.toDual ∘ deg); intro a b hab
        have hlt : deg a < deg b := OrderDual.toDual_lt_toDual.mp hab
        simp only [X, Matrix.smul_apply, smul_eq_mul]
        have hmem : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈
            (t.parabolicLieSubalgebra ht K J).map (D.matrixRep K) :=
          ⟨_, t.tmul_chevalleySystem_mem_parabolicLieSubalgebra ht K hγ, rfl⟩
        rw [((D.mem_map_parabolicLieSubalgebra_iff_of_deg K deg scale hscale hdeg _).mp hmem).2
          a b hlt, mul_zero]
      obtain ⟨k, hk⟩ := (D.isNilpotent_matrixRep_chevalleySystem K γ).smul (Multiplicative.toAdd u)
      have hexp_bt : IsNilpotent.exp X ∈
          Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ deg) := by
        rw [IsNilpotent.exp_eq_sum hk]
        refine Subalgebra.sum_mem _ fun n _ ↦ ?_
        have hsmul : ((n.factorial : ℚ)⁻¹ • X ^ n) =
            (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • X ^ n := by
          ext a b; simp only [Matrix.smul_apply, Algebra.smul_def]; rfl
        rw [hsmul]; exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hX_bt n) _
      intro a b hab; exact hexp_bt (OrderDual.toDual_lt_toDual.mpr hab)
    refine ⟨⟨fun γ hγ u ↦ hexp (t.posRoots_subset_parabolicRootSet ht J hγ) u, fun τ ↦ ?_⟩,
      fun i hi u ↦ hexp (t.negSimpleIndex_mem_parabolicRootSet ht hi) u⟩
    rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
    intro a b hab
    have hne : a ≠ b := fun h ↦ (lt_irrefl (deg a)) (h ▸ hab)
    rw [D.coe_torusPoints K τ, kostantTorusMatrix_apply,
      Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
    simp only [hne, ↓reduceIte]
  exact (GeneralLinear.mem_weightParabolicPoints_iff K deg _).mp (hle p.property) r s hrs

/-- Over a characteristic-zero field `K`, if `deg₀` is an antitone (`a ≤ b → deg₀ b ≤ deg₀ a`)
integer grading positively proportional to `t.parabolicHeight ht ∅`, then every
`b ∈ D.borelSubgroup K` is upper triangular. -/
theorem borelSubgroup_apply_eq_zero_of_lt
    (deg₀ : Fin D.dim → ℤ) (scale : ℚ) (hscale : 0 < scale)
    (hdeg : ∀ r s : Fin D.dim, ((deg₀ r - deg₀ s : ℤ) : ℚ) =
      scale * t.parabolicHeight ht ∅ (fun k ↦ ((D.weight r k - D.weight s k : ℤ) : ℚ)))
    (hanti : ∀ r s : Fin D.dim, r ≤ s → deg₀ s ≤ deg₀ r)
    (b : D.borelSubgroup K) {r s : Fin D.dim} (hrs : s < r) :
    ((b : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) r s = 0 := by
  let wB : Fin D.dim → ℤ := fun a ↦ -(a.val : ℤ)
  have hle : D.borelSubgroup K ≤
      (GeneralLinear.weightParabolicPoints K wB K).comap (D.points K).subtype := by
    rw [D.borelSubgroup_le_iff K]
    refine ⟨fun γ hγ u ↦ ?_, fun τ ↦ ?_⟩
    · rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
      have hu : u = Multiplicative.ofAdd (Multiplicative.toAdd u) := (ofAdd_toAdd u).symm
      rw [hu, D.coe_rootSubgroupPoints_eq_expSMulHom K, TauCeti.coe_expSMulHom, toAdd_ofAdd]
      let X := Multiplicative.toAdd u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
      have hγ_nil : γ ∈ t.parabolicNilradicalRootSet ht ∅ := by
        rw [t.mem_parabolicNilradicalRootSet_iff ht ∅, t.parabolicHeight_empty_root ht γ]
        have hpos : 0 < (t.rationalBase ht).height γ :=
          (RootPairing.Base.isPos_iff (t.rationalBase ht)).mp ((mem_posRoots _ _ _).mp hγ)
        exact_mod_cast hpos
      have hX_bt : X ∈ Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ wB) := by
        change X.BlockTriangular (OrderDual.toDual ∘ wB); intro p q hpq
        have hlt_pq : q < p := by
          have : wB p < wB q := OrderDual.toDual_lt_toDual.mp hpq
          exact Fin.lt_def.mpr (by dsimp only [wB] at this; omega)
        have hmem : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ∈
            (t.parabolicNilradical ht K ∅).map (D.matrixRep K) :=
          ⟨_, t.tmul_chevalleySystem_mem_parabolicNilradical ht K hγ_nil, rfl⟩
        simp only [X, Matrix.smul_apply, smul_eq_mul]
        rw [((D.mem_map_parabolicNilradical_iff_of_deg K deg₀ scale hscale hdeg _).mp hmem).2
          p q (hanti q p (le_of_lt hlt_pq)), mul_zero]
      obtain ⟨k, hk⟩ := (D.isNilpotent_matrixRep_chevalleySystem K γ).smul (Multiplicative.toAdd u)
      have hexp_bt : IsNilpotent.exp X ∈
          Matrix.blockTriangularSubalgebra K K (OrderDual.toDual ∘ wB) := by
        rw [IsNilpotent.exp_eq_sum hk]
        refine Subalgebra.sum_mem _ fun n _ ↦ ?_
        have hsmul : ((n.factorial : ℚ)⁻¹ • X ^ n) =
            (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • X ^ n := by
          ext p q; simp only [Matrix.smul_apply, Algebra.smul_def]; rfl
        rw [hsmul]; exact Subalgebra.smul_mem _ (Subalgebra.pow_mem _ hX_bt n) _
      intro p q hpq; exact hexp_bt (OrderDual.toDual_lt_toDual.mpr hpq)
    · rw [Subgroup.mem_comap, Subgroup.coe_subtype, GeneralLinear.mem_weightParabolicPoints_iff]
      intro p q hpq
      have hne : p ≠ q := fun h ↦ (lt_irrefl (wB p)) (h ▸ hpq)
      rw [D.coe_torusPoints K τ, kostantTorusMatrix_apply,
        Matrix.GeneralLinearGroup.coe_diagonal_apply_apply]
      simp only [hne, ↓reduceIte]
  have hwlt : wB r < wB s := by dsimp only [wB]; omega
  exact (GeneralLinear.mem_weightParabolicPoints_iff K wB _).mp (hle b.property) r s hwlt

/-- If a matrix `Ω` is preserved infinitesimally by all simple root generators `e_i, f_i`
(`Xᵀ * Ω + Ω * X = 0`), then over an algebraically closed field of characteristic zero every
`g : D.points K` satisfies `gᵀ * Ω * g = Ω`. -/
theorem points_preserve_bilinForm [IsAlgClosed K]
    (Ω : Matrix (Fin D.dim) (Fin D.dim) K)
    (hE : ∀ i : Fin t.rank,
      (D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).e i))ᵀ * Ω +
        Ω * D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).e i) = 0)
    (hF : ∀ i : Fin t.rank,
      (D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).f i))ᵀ * Ω +
        Ω * D.matrixRep K (1 ⊗ₜ[ℚ] (t.lieBasis ht).f i) = 0)
    (g : D.points K) :
    ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K)ᵀ * Ω *
      ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) = Ω := by
  let H : Subgroup (D.points K) :=
    { carrier := { h | ((h : Matrix.GeneralLinearGroup (Fin D.dim) K) :
        Matrix (Fin D.dim) (Fin D.dim) K)ᵀ * Ω *
        ((h : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) = Ω }
      one_mem' := by simp
      mul_mem' := fun {a b} ha hb ↦ by
        let A : Matrix (Fin D.dim) (Fin D.dim) K := (a : Matrix.GeneralLinearGroup (Fin D.dim) K)
        let B : Matrix (Fin D.dim) (Fin D.dim) K := (b : Matrix.GeneralLinearGroup (Fin D.dim) K)
        change (A * B)ᵀ * Ω * (A * B) = Ω; rw [Matrix.transpose_mul]
        calc Bᵀ * Aᵀ * Ω * (A * B) = Bᵀ * (Aᵀ * Ω * A) * B := by simp only [Matrix.mul_assoc]
          _ = Bᵀ * Ω * B := by rw [ha]
          _ = Ω := hb
      inv_mem' := fun {a} ha ↦ by
        let A : Matrix (Fin D.dim) (Fin D.dim) K := (a : Matrix.GeneralLinearGroup (Fin D.dim) K)
        let Ainv : Matrix (Fin D.dim) (Fin D.dim) K :=
          ((a⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K)
        have hmul : A * Ainv = 1 := by
          change ((a * a⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K).val = 1; simp
        have hmulT : Ainvᵀ * Aᵀ = 1 := by rw [← Matrix.transpose_mul, hmul, Matrix.transpose_one]
        change Ainvᵀ * Ω * Ainv = Ω
        calc Ainvᵀ * Ω * Ainv = Ainvᵀ * (Aᵀ * Ω * A) * Ainv := by rw [ha]
          _ = (Ainvᵀ * Aᵀ) * Ω * (A * Ainv) := by simp only [Matrix.mul_assoc]
          _ = Ω := by rw [hmulT, hmul, Matrix.one_mul, Matrix.mul_one] }
  have hexp_mem : ∀ (γ : Fin t.numRoots),
      (D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ))ᵀ * Ω +
        Ω * D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) = 0 →
      ∀ u : Multiplicative K, D.rootSubgroupPoints γ K u ∈ H := by
    intro γ hγ u; rw [← ofAdd_toAdd u]
    set c : K := Multiplicative.toAdd u
    let X : Matrix (Fin D.dim) (Fin D.dim) K := D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
    have hXΩ : Xᵀ * Ω = -(Ω * X) := eq_neg_of_add_eq_zero_left hγ
    have hpow : ∀ n : ℕ, ((c • X) ^ n)ᵀ * Ω = Ω * ((-c • X) ^ n) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ', Matrix.transpose_mul, Matrix.mul_assoc, Matrix.transpose_smul,
          Matrix.smul_mul, hXΩ, Matrix.mul_smul, Matrix.mul_neg, smul_neg, ← neg_smul,
          ← Matrix.mul_assoc, ih, Matrix.mul_assoc, pow_succ, ← Matrix.mul_smul, ← Matrix.mul_smul]
    obtain ⟨k, hk⟩ := (D.isNilpotent_matrixRep_chevalleySystem K γ).smul c
    have hkn : (-c • X) ^ k = 0 := by
      rw [show (-c • X) = (-1 : K) • (c • X) by rw [smul_smul]; simp, smul_pow, hk, smul_zero]
    have hT : (IsNilpotent.exp (c • X))ᵀ * Ω = Ω * IsNilpotent.exp (-c • X) := by
      rw [IsNilpotent.exp_eq_sum hk, IsNilpotent.exp_eq_sum hkn, Matrix.transpose_sum,
        Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hsmul : ∀ M : Matrix (Fin D.dim) (Fin D.dim) K,
          ((n.factorial : ℚ)⁻¹ • M) = (algebraMap ℚ K (n.factorial : ℚ)⁻¹) • M := fun M ↦ by
        ext r s; simp only [Matrix.smul_apply, Algebra.smul_def]; rfl
      rw [hsmul, hsmul, Matrix.transpose_smul, Matrix.smul_mul, Matrix.mul_smul, hpow n]
    have hprod : IsNilpotent.exp (-c • X) * IsNilpotent.exp (c • X) = 1 := by
      have h1 := congrArg Units.val
        (map_mul (TauCeti.expSMulHom K (D.isNilpotent_matrixRep_chevalleySystem K γ))
          (Multiplicative.ofAdd (-c)) (Multiplicative.ofAdd c))
      simp only [← ofAdd_add, neg_add_cancel, ofAdd_zero, map_one, Units.val_one, Units.val_mul,
        TauCeti.coe_expSMulHom, toAdd_ofAdd] at h1
      exact h1.symm
    change ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd c) :
      Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix _ _ K)ᵀ * Ω *
      ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd c) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix _ _ K) = Ω
    rw [D.coe_rootSubgroupPoints_eq_expSMulHom K γ c, TauCeti.coe_expSMulHom, toAdd_ofAdd, hT,
      Matrix.mul_assoc, hprod, Matrix.mul_one]
  have hH_top : H = ⊤ := by
    rw [eq_top_iff, ← D.closure_simpleRootSubgroupPoints_eq_top K, Subgroup.closure_le]
    intro x hx; rw [Set.mem_iUnion] at hx
    rcases hx with ⟨i, ⟨u, rfl⟩ | ⟨u, rfl⟩⟩
    · exact hexp_mem (t.simpleIndex ht i) (by rw [t.chevalleySystem_simpleIndex]; exact hE i) u
    · exact hexp_mem _ (by rw [t.chevalleySystem_reflectionPerm_simpleIndex]; exact hF i) u
  have hg : g ∈ H := by rw [hH_top]; trivial
  exact hg

/-- In characteristic zero, `x_γ(u) = 1 + u • X` when `X = D.matrixRep K (1 ⊗ₜ e_γ)` obeys
`X ^ 2 = 0`. -/
theorem coe_rootSubgroupPoints_eq_one_add_of_sq_zero (γ : Fin t.numRoots) (u : K)
    (hsq : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ^ 2 = 0) :
    ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      1 + u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) := by
  rw [D.coe_rootSubgroupPoints_eq_expSMulHom K γ u, TauCeti.coe_expSMulHom, toAdd_ofAdd]
  have h2 : (u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)) ^ 2 = 0 := by
    rw [smul_pow, hsq, smul_zero]
  rw [IsNilpotent.exp_eq_sum h2, Finset.sum_range_succ, Finset.sum_range_one]; simp

/-- In characteristic zero, `x_γ(u) = 1 + u • X + ((2 : K)⁻¹ * u ^ 2) • X ^ 2` when
`X ^ 3 = 0`. -/
theorem coe_rootSubgroupPoints_eq_one_add_of_cube_zero (γ : Fin t.numRoots) (u : K)
    (hcube : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ^ 3 = 0) :
    ((D.rootSubgroupPoints γ K (Multiplicative.ofAdd u) :
        Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) =
      1 + u • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) +
        ((2 : K)⁻¹ * u ^ 2) • D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) ^ 2 := by
  rw [D.coe_rootSubgroupPoints_eq_expSMulHom K γ u, TauCeti.coe_expSMulHom, toAdd_ofAdd]
  let X := D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ)
  have h3 : (u • X) ^ 3 = 0 := by rw [smul_pow, hcube, smul_zero]
  rw [IsNilpotent.exp_eq_sum h3, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
  have h2 : ((Nat.factorial 2 : ℚ)⁻¹ • (u • X) ^ 2) = ((2 : K)⁻¹ * u ^ 2) • X ^ 2 := by
    have hq : ((Nat.factorial 2 : ℚ)⁻¹ • (u • X) ^ 2) =
        (algebraMap ℚ K (Nat.factorial 2 : ℚ)⁻¹) • (u • X) ^ 2 := by
      ext r s; simp only [Matrix.smul_apply, Algebra.smul_def]; rfl
    rw [hq, smul_pow, smul_smul]
    congr 1
    have hfac : (Nat.factorial 2 : ℚ) = 2 := by norm_num
    rw [hfac, map_inv₀, map_ofNat]
  simp only [Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, inv_one, pow_zero, pow_one,
    one_smul, h2]
  rfl

end ChevalleyDatum

end DegreeGrading

/-! ### Part 4: Bilinear orthogonal duality and trace-form spherical criterion -/

section BilinSphericalCriterion

attribute [local instance 100] LieRing.ofAssociativeRing

/-- **Abstract orthogonal duality criterion**: for a symmetric nondegenerate bilinear form `β` on a
finite-dimensional space `V`, subspaces `B, P` with orthogonals `N = B^⊥`, `U = P^⊥`, and
`β`-preserving automorphisms `g₁, g₂`, if `g₁(y₁) + g₂(y₂) ∈ N` forces `y₁ = y₂ = 0` for all
`y₁, y₂ ∈ U`, then `g₁(P) ⊔ g₂(P) = ⊤` and `B ⊔ (g₁(P) ⊓ g₂(P)) = ⊤`. -/
theorem sup_and_inf_eq_top_of_orthogonal_disjoint {K V : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (β : LinearMap.BilinForm K V) (hsymm : β.IsSymm) (hnondeg : β.Nondegenerate)
    (B P N U : Submodule K V)
    (hN : N = β.orthogonal B) (hU : U = β.orthogonal P)
    (g₁ g₂ : LinearMap.GeneralLinearGroup K V)
    (hg₁ : ∀ x y : V, β (g₁ • x) (g₁ • y) = β x y)
    (hg₂ : ∀ x y : V, β (g₂ • x) (g₂ • y) = β x y)
    (hdisj : ∀ y₁ ∈ U, ∀ y₂ ∈ U, g₁ • y₁ + g₂ • y₂ ∈ N → y₁ = 0 ∧ y₂ = 0) :
    (P.map (g₁ : Module.End K V) ⊔ P.map (g₂ : Module.End K V) = ⊤) ∧
      (B ⊔ (P.map (g₁ : Module.End K V) ⊓ P.map (g₂ : Module.End K V)) = ⊤) := by
  have hrefl : β.IsRefl := hsymm.isRefl
  have horth_sup : ∀ X Y : Submodule K V,
      β.orthogonal (X ⊔ Y) = β.orthogonal X ⊓ β.orthogonal Y := fun X Y ↦ by
    ext v; simp only [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_inf]
    constructor
    · intro hv
      exact ⟨fun x hx ↦ hv x (Submodule.mem_sup_left hx),
        fun y hy ↦ hv y (Submodule.mem_sup_right hy)⟩
    · rintro ⟨hX, hY⟩ w hw
      obtain ⟨x, hx, y, hy, rfl⟩ := Submodule.mem_sup.mp hw
      rw [map_add, LinearMap.add_apply, hX x hx, hY y hy, add_zero]
  have horth_inf : ∀ X Y : Submodule K V,
      β.orthogonal (X ⊓ Y) = β.orthogonal X ⊔ β.orthogonal Y := fun X Y ↦ by
    have h1 := horth_sup (β.orthogonal X) (β.orthogonal Y)
    rw [β.orthogonal_orthogonal hnondeg hrefl X, β.orthogonal_orthogonal hnondeg hrefl Y] at h1
    rw [← h1, β.orthogonal_orthogonal hnondeg hrefl]
  have horth_map : ∀ (g : LinearMap.GeneralLinearGroup K V),
      (∀ x y : V, β (g • x) (g • y) = β x y) →
      β.orthogonal (P.map (g : Module.End K V)) = U.map (g : Module.End K V) := by
    intro g hg; ext v; rw [LinearMap.BilinForm.mem_orthogonal_iff, Submodule.mem_map]
    constructor
    · intro hv
      refine ⟨g⁻¹ • v, ?_, by change g • (g⁻¹ • v) = v; simp⟩
      rw [hU, LinearMap.BilinForm.mem_orthogonal_iff]; intro p hp
      have h1 := hv (g • p) ⟨p, hp, rfl⟩
      rw [← hg p (g⁻¹ • v), smul_inv_smul]; exact h1
    · rintro ⟨u, hu, rfl⟩ w ⟨p, hp, rfl⟩
      rw [hU, LinearMap.BilinForm.mem_orthogonal_iff] at hu
      change β (g • p) (g • u) = 0; rw [hg p u]; exact hu p hp
  have hU1 := horth_map g₁ hg₁; have hU2 := horth_map g₂ hg₂
  have horth_bot : ∀ X : Submodule K V, β.orthogonal X = ⊥ → X = ⊤ := fun X hX ↦ by
    rw [← β.orthogonal_orthogonal hnondeg hrefl X, hX, LinearMap.BilinForm.orthogonal_bot]
  constructor
  · apply horth_bot
    rw [horth_sup, hU1, hU2, eq_bot_iff]
    rintro v ⟨⟨y₁, hy₁, rfl⟩, ⟨y₂, hy₂, h2⟩⟩
    have hsum : g₁ • y₁ + g₂ • (-y₂) = 0 := by
      have h2' : g₂ • y₂ = g₁ • y₁ := h2; rw [smul_neg, h2', add_neg_cancel]
    have h0 := (hdisj y₁ hy₁ (-y₂) (U.neg_mem hy₂) (hsum ▸ N.zero_mem)).1
    rw [Submodule.mem_bot]; change g₁ • y₁ = 0; rw [h0, smul_zero]
  · apply horth_bot
    rw [horth_sup, ← hN, horth_inf, hU1, hU2, eq_bot_iff]
    rintro v ⟨hvN, hvU⟩
    obtain ⟨w₁, ⟨y₁, hy₁, rfl⟩, w₂, ⟨y₂, hy₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp hvU
    obtain ⟨h1, h2⟩ := hdisj y₁ hy₁ y₂ hy₂ hvN
    rw [Submodule.mem_bot]
    change g₁ • y₁ + g₂ • y₂ = 0; rw [h1, h2, smul_zero, smul_zero, add_zero]

/-- Over a characteristic-zero field `K`, the matrix trace bilinear form
`(X, Y) ↦ (X * Y).trace` restricted to `D.lieImage K`. -/
noncomputable def ChevalleyDatum.traceBilin {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] :
    LinearMap.BilinForm K (D.lieImage K) :=
  LinearMap.mk₂ K (fun X Y : D.lieImage K ↦ (X.val * Y.val).trace)
    (fun X₁ X₂ Y ↦ by
      change ((X₁.val + X₂.val) * Y.val).trace = _; rw [Matrix.add_mul, Matrix.trace_add])
    (fun c X Y ↦ by
      change ((c • X.val) * Y.val).trace = _; rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul])
    (fun X Y₁ Y₂ ↦ by
      change (X.val * (Y₁.val + Y₂.val)).trace = _; rw [Matrix.mul_add, Matrix.trace_add])
    (fun c X Y ↦ by
      change (X.val * (c • Y.val)).trace = _; rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul])

/-- Over a characteristic-zero field `K`, evaluation formula for `ChevalleyDatum.traceBilin`:
`(X * Y).trace`. -/
theorem ChevalleyDatum.traceBilin_apply {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] (X Y : D.lieImage K) :
    D.traceBilin K X Y = (X.val * Y.val).trace := by simp [traceBilin]

/-- Over a characteristic-zero field `K`, the matrix trace bilinear form
`ChevalleyDatum.traceBilin` is symmetric. -/
theorem ChevalleyDatum.traceBilin_isSymm {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K] :
    (D.traceBilin K).IsSymm :=
  ⟨fun X Y ↦ by rw [traceBilin_apply, traceBilin_apply, Matrix.trace_mul_comm]⟩

/-- Over a characteristic-zero field `K`, the image of a `LieSubalgebra` of
`K ⊗[ℚ] t.lieAlgebra ht` as a `Submodule K (D.lieImage K)`. -/
noncomputable def ChevalleyDatum.subLieImage {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K]
    (L : LieSubalgebra K (K ⊗[ℚ] t.lieAlgebra ht)) : Submodule K (D.lieImage K) :=
  L.toSubmodule.map (D.lieImageEquiv K).toLinearEquiv.toLinearMap

/-- Over a characteristic-zero field `K`, whenever `D.traceBilin K` is nondegenerate, the
orthogonal complement of `P_J` inside `D.lieImage K` is precisely the parabolic nilradical
`U_J`. -/
theorem ChevalleyDatum.traceBilin_orthogonal_parabolic {t : DynkinType} {ht : t.Valid}
    (D : ChevalleyDatum t ht) (K : Type u) [Field K] [CharZero K]
    (hnondeg : (D.traceBilin K).Nondegenerate) (J : Set (Fin t.rank)) :
    D.subLieImage K (t.parabolicNilradical ht K J) =
      (D.traceBilin K).orthogonal (D.subLieImage K (t.parabolicLieSubalgebra ht K J)) := by
  have hle : D.subLieImage K (t.parabolicNilradical ht K J) ≤
      (D.traceBilin K).orthogonal (D.subLieImage K (t.parabolicLieSubalgebra ht K J)) := by
    rintro X ⟨u, hu, rfl⟩; rw [LinearMap.BilinForm.mem_orthogonal_iff]
    rintro Y ⟨p, hp, rfl⟩; rw [D.traceBilin_apply]
    change (D.matrixRep K p * D.matrixRep K u).trace = 0
    let SP : Set (K ⊗[ℚ] t.lieAlgebra ht) :=
      Set.range (fun i : Fin t.rank ↦ (1 : K) ⊗ₜ[ℚ] (t.lieBasis ht).h i) ∪
        (fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicRootSet ht J
    let SU : Set (K ⊗[ℚ] t.lieAlgebra ht) :=
      (fun γ ↦ (1 : K) ⊗ₜ[ℚ] t.chevalleySystem ht γ) '' t.parabolicNilradicalRootSet ht J
    have hgen : ∀ a ∈ SP, ∀ b ∈ SU, (D.matrixRep K a * D.matrixRep K b).trace = 0 := by
      rintro _ (⟨i, rfl⟩ | ⟨δ, hδ, rfl⟩) _ ⟨γ, hγ, rfl⟩
      · simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases hrs : r = s
        · subst hrs
          rw [D.matrixRep_chevalleySystem_apply_eq_zero_of_weight_ne K γ, mul_zero]
          simp only [sub_self]; exact ((t.simplyConnectedRootDatum ht).ne_zero γ).symm
        · rw [D.matrixRep_tmul, one_smul, Matrix.map_apply, D.matrixRepRat_h,
            Matrix.diagonal_apply_ne _ hrs, map_zero, zero_mul]
      · simp only [Matrix.trace, Matrix.diag_apply]; refine Finset.sum_eq_zero fun r _ ↦ ?_
        rw [Matrix.mul_apply]; refine Finset.sum_eq_zero fun s _ ↦ ?_
        by_cases h1 : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht δ) r s = 0
        · rw [h1, zero_mul]
        · by_cases h2 : D.matrixRep K (1 ⊗ₜ[ℚ] t.chevalleySystem ht γ) s r = 0
          · rw [h2, mul_zero]
          · exfalso
            have hw1 := D.weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero K δ h1
            have hw2 := D.weight_sub_eq_root_of_matrixRep_chevalleySystem_ne_zero K γ h2
            have hsum0 :
                (t.rationalRootSystem ht).root δ + (t.rationalRootSystem ht).root γ = 0 := by
              ext k; have h1k := congrFun hw1 k; have h2k := congrFun hw2 k
              simp only [Pi.sub_apply] at h1k h2k
              simp only [root_rationalRootSystem, Pi.add_apply, Pi.zero_apply]
              have hint : (t.simplyConnectedRootDatum ht).root δ k +
                  (t.simplyConnectedRootDatum ht).root γ k = 0 := by omega
              exact_mod_cast hint
            have hh0 := congrArg (t.parabolicHeight ht J) hsum0; rw [map_add, map_zero] at hh0
            have hδ' : 0 ≤ t.parabolicHeight ht J ((t.rationalRootSystem ht).root δ) :=
              (t.mem_parabolicRootSet_iff ht J).mp hδ
            have hγ' : 0 < t.parabolicHeight ht J ((t.rationalRootSystem ht).root γ) :=
              (t.mem_parabolicNilradicalRootSet_iff ht J).mp hγ
            linarith
    have hright : ∀ a ∈ SP, ∀ v ∈ Submodule.span K SU,
        (D.matrixRep K a * D.matrixRep K v).trace = 0 := by
      intro a ha v hv
      refine Submodule.span_induction (p := fun w _ ↦ (D.matrixRep K a * D.matrixRep K w).trace = 0)
        (fun b hb ↦ hgen a ha b hb) ?_ ?_ ?_ hv
      · simp
      · intro x y _ _ hx hy; rw [map_add, Matrix.mul_add, Matrix.trace_add, hx, hy, add_zero]
      · intro c x _ hx; rw [map_smul, Matrix.mul_smul, Matrix.trace_smul, hx, smul_zero]
    have hu_span : u ∈ Submodule.span K SU := hu
    have hp_span : p ∈ Submodule.span K SP := by
      rw [← (t.chevalleyBasisK ht K).sum_repr p]
      refine Submodule.sum_mem _ fun k _ ↦ ?_
      rcases k with i | γ
      · rw [t.chevalleyBasisK_inl]
        exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inl ⟨i, rfl⟩))
      · by_cases hγ : γ ∈ t.parabolicRootSet ht J
        · rw [t.chevalleyBasisK_inr]
          exact Submodule.smul_mem _ _ (Submodule.subset_span (Or.inr ⟨γ, hγ, rfl⟩))
        · rw [(t.mem_parabolicLieSubalgebra_iff_repr ht K J p).mp hp γ hγ, zero_smul]
          exact Submodule.zero_mem _
    refine Submodule.span_induction (p := fun a _ ↦ (D.matrixRep K a * D.matrixRep K u).trace = 0)
      (fun a ha ↦ hright a ha u hu_span) ?_ ?_ ?_ hp_span
    · simp
    · intro x y _ _ hx hy; rw [map_add, Matrix.add_mul, Matrix.trace_add, hx, hy, add_zero]
    · intro c x _ hx; rw [map_smul, Matrix.smul_mul, Matrix.trace_smul, hx, smul_zero]
  have hfin_eq :
      Module.finrank K (D.subLieImage K (t.parabolicNilradical ht K J)) =
        Module.finrank K
          ((D.traceBilin K).orthogonal (D.subLieImage K (t.parabolicLieSubalgebra ht K J))) := by
    have heqU : Module.finrank K (D.subLieImage K (t.parabolicNilradical ht K J)) =
        Module.finrank K (t.parabolicNilradical ht K J) :=
      LinearEquiv.finrank_map_eq (D.lieImageEquiv K).toLinearEquiv _
    have heqP : Module.finrank K (D.subLieImage K (t.parabolicLieSubalgebra ht K J)) =
        Module.finrank K (t.parabolicLieSubalgebra ht K J) :=
      LinearEquiv.finrank_map_eq (D.lieImageEquiv K).toLinearEquiv _
    have heqV : Module.finrank K (D.lieImage K) = Module.finrank K (K ⊗[ℚ] t.lieAlgebra ht) :=
      (D.lieImageEquiv K).toLinearEquiv.finrank_eq.symm
    have hsum := t.finrank_parabolicLieSubalgebra_add_finrank_parabolicNilradical ht K J
    have horth := (D.traceBilin K).finrank_orthogonal hnondeg
      (D.subLieImage K (t.parabolicLieSubalgebra ht K J))
    omega
  exact Submodule.eq_of_le_of_finrank_eq hle hfin_eq

/-- **Master classical spherical witness criterion**: over an algebraically closed field `K` of
characteristic zero, if `D.traceBilin K` is nondegenerate on `D.lieImage K` and there exist
`g₁, g₂ : D.points K` such that for all `Y₁, Y₂ ∈ U_J`,
`g₁ * Y₁ * g₁⁻¹ + g₂ * Y₂ * g₂⁻¹ ∈ N^+` implies `Y₁ = 0 ∧ Y₂ = 0`, then
`t.IsLieSphericalDoubleFlag ht K J`. -/
theorem ChevalleyDatum.isLieSphericalDoubleFlag_of_nilradical_disjoint
    {t : DynkinType} {ht : t.Valid} (D : ChevalleyDatum t ht)
    (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (hnondeg : (D.traceBilin K).Nondegenerate)
    (J : Set (Fin t.rank)) (g₁ g₂ : D.points K)
    (hdisj : ∀ Y₁ ∈ (t.parabolicNilradical ht K J).map (D.matrixRep K),
      ∀ Y₂ ∈ (t.parabolicNilradical ht K J).map (D.matrixRep K),
      ((g₁ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) * Y₁ *
        (((g₁⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) +
      ((g₂ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) * Y₂ *
        (((g₂⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
          Matrix (Fin D.dim) (Fin D.dim) K) ∈
        (t.borelNilradical ht K).map (D.matrixRep K) →
      Y₁ = 0 ∧ Y₂ = 0) :
    t.IsLieSphericalDoubleFlag ht K J := by
  rw [t.isLieSphericalDoubleFlag_iff_sup_and_inf ht K J]
  let e : (K ⊗[ℚ] t.lieAlgebra ht) ≃ₗ[K] D.lieImage K := (D.lieImageEquiv K).toLinearEquiv
  let mkConjGL : D.points K → LinearMap.GeneralLinearGroup K (D.lieImage K) := fun g ↦
    LinearMap.GeneralLinearGroup.congrLinearEquiv e (D.adjointActionGL K g)
  have hmk_e : ∀ (g : D.points K) (z : K ⊗[ℚ] t.lieAlgebra ht),
      mkConjGL g • e z = e (D.adjointActionGL K g • z) := fun g z ↦ by
    change (mkConjGL g : Module.End K (D.lieImage K)) (e z) =
      e ((D.adjointActionGL K g : Module.End K _) z)
    simp [mkConjGL]
  have hmk_apply : ∀ (g : D.points K) (X : D.lieImage K),
      (mkConjGL g • X : D.lieImage K).val =
        ((g : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) * X.val *
          (((g⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
            Matrix (Fin D.dim) (Fin D.dim) K) := by
    intro g X
    obtain ⟨z, hz⟩ := X.property
    have hX : X = e z := Subtype.ext hz.symm
    rw [hX, hmk_e]; exact D.matrixRep_adjointActionGL K g z
  have hpres : ∀ (g : D.points K) (X Y : D.lieImage K),
      D.traceBilin K (mkConjGL g • X) (mkConjGL g • Y) = D.traceBilin K X Y := by
    intro g X Y; rw [D.traceBilin_apply, D.traceBilin_apply, hmk_apply g X, hmk_apply g Y]
    let G : Matrix (Fin D.dim) (Fin D.dim) K := (g : Matrix.GeneralLinearGroup (Fin D.dim) K)
    let Ginv : Matrix (Fin D.dim) (Fin D.dim) K :=
      ((g⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K)
    have hGG : Ginv * G = 1 := by
      change ((g⁻¹ * g : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K).val = 1; simp
    have hprod : (G * X.val * Ginv) * (G * Y.val * Ginv) = G * (X.val * Y.val) * Ginv := by
      calc (G * X.val * Ginv) * (G * Y.val * Ginv)
          = G * X.val * (Ginv * G) * Y.val * Ginv := by simp only [Matrix.mul_assoc]
        _ = G * (X.val * Y.val) * Ginv := by rw [hGG, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hprod, Matrix.trace_mul_cycle, hGG, Matrix.one_mul]
  have hdual := sup_and_inf_eq_top_of_orthogonal_disjoint (D.traceBilin K)
    (D.traceBilin_isSymm K) hnondeg
    (D.subLieImage K (t.borelLieSubalgebra ht K))
    (D.subLieImage K (t.parabolicLieSubalgebra ht K J))
    (D.subLieImage K (t.borelNilradical ht K))
    (D.subLieImage K (t.parabolicNilradical ht K J))
    (D.traceBilin_orthogonal_parabolic K hnondeg ∅)
    (D.traceBilin_orthogonal_parabolic K hnondeg J)
    (mkConjGL g₁) (mkConjGL g₂) (hpres g₁) (hpres g₂)
    (by
      rintro Y₁ ⟨u₁, hu₁, rfl⟩ Y₂ ⟨u₂, hu₂, rfl⟩ hmem
      obtain ⟨w, hw, hweq⟩ := hmem
      have hsum_mem :
          ((g₁ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
            D.matrixRep K u₁ *
            (((g₁⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) +
          ((g₂ : Matrix.GeneralLinearGroup (Fin D.dim) K) : Matrix (Fin D.dim) (Fin D.dim) K) *
            D.matrixRep K u₂ *
            (((g₂⁻¹ : D.points K) : Matrix.GeneralLinearGroup (Fin D.dim) K) :
              Matrix (Fin D.dim) (Fin D.dim) K) ∈
          (t.borelNilradical ht K).map (D.matrixRep K) := by
        refine ⟨w, hw, ?_⟩
        have h1 := congrArg Subtype.val hweq
        change D.matrixRep K w = (mkConjGL g₁ • e u₁).val + (mkConjGL g₂ • e u₂).val at h1
        rw [hmk_apply g₁ (e u₁), hmk_apply g₂ (e u₂)] at h1; exact h1
      obtain ⟨h1, h2⟩ := hdisj _ ⟨u₁, hu₁, rfl⟩ _ ⟨u₂, hu₂, rfl⟩ hsum_mem
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩)
  refine ⟨⟨D.adjointActionGL K g₁, D.adjointActionGL_mem_innerAutGroup K g₁⟩,
    ⟨D.adjointActionGL K g₂, D.adjointActionGL_mem_innerAutGroup K g₂⟩, ?_⟩
  have hmap_sub : ∀ (g : D.points K) (S : Submodule K (K ⊗[ℚ] t.lieAlgebra ht)),
      (S.map e.toLinearMap).map (mkConjGL g : Module.End K (D.lieImage K)) =
        (S.map (D.adjointActionGL K g : Module.End K (K ⊗[ℚ] t.lieAlgebra ht))).map
          e.toLinearMap := by
    intro g S; ext X; simp only [Submodule.mem_map]; constructor
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨D.adjointActionGL K g • z, ⟨z, hz, rfl⟩, (hmk_e g z).symm⟩
    · rintro ⟨_, ⟨z, hz, rfl⟩, rfl⟩; exact ⟨e z, ⟨z, hz, rfl⟩, hmk_e g z⟩
  have hback : ∀ S : Submodule K (K ⊗[ℚ] t.lieAlgebra ht), S.map e.toLinearMap = ⊤ → S = ⊤ := by
    intro S hS; rw [eq_top_iff]; intro z _
    have hz : e z ∈ S.map e.toLinearMap := by rw [hS]; trivial
    obtain ⟨w, hw, hew⟩ := Submodule.mem_map.mp hz
    exact (e.injective hew) ▸ hw
  obtain ⟨hsup, hinf⟩ := hdual
  constructor
  · apply hback; rw [Submodule.map_sup, ← hmap_sub g₁, ← hmap_sub g₂]; exact hsup
  · apply hback
    rw [Submodule.map_sup, Submodule.map_inf _ e.injective, ← hmap_sub g₁, ← hmap_sub g₂]
    exact hinf

end BilinSphericalCriterion

end TauCeti.DynkinType
