module

public import PaperLib.Algebra.LieCharPoly.Basic
public import PaperLib.Algebra.LieCharPoly.LinearFactors
public import Mathlib.Algebra.Lie.Character
public import Mathlib.Algebra.Lie.Solvable
public import Mathlib.Algebra.Lie.Weights.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

import Mathlib.Algebra.Lie.LieTheorem
import TauCeti.Algebra.Lie.BaseChange.Hom
import TauCeti.Algebra.Lie.Weights.Basic

/-!
# Flag Factorization and Solvable Linear Splitting of `LieModule.charPoly`

This module proves Lie-flag factorization and linear splitting for multivariable characteristic
polynomials of solvable representations:
1. Basis-change invariance of `MvPolynomial.SplitsLinear` on `LieModule.charPoly`.
2. Rank-`1` character action and complete-flag factorization (`LieModule.charPoly_eq_prod_of_flag`).
3. Lie's theorem linear splitting (`LieModule.splitsLinear_charPoly_of_isTriangularizable`,
   `LieModule.splitsLinear_map_charPoly_of_isSolvable`,
   `LieModule.splitsLinear_algebraicClosure_charPoly_of_isSolvable`).

## References

* Amin Geng, Shoumin Liu, Xumin Wang, *Characteristic polynomials and finitely dimensional
  representations of simple Lie Algebras*, arXiv:2211.00979 (2022) (source licensed under CC0
  1.0).
-/

public section

open scoped DirectSum Matrix TensorProduct

namespace LieModule

section BasisChangeSplitsLinear

private theorem map_charPolyRename {R F ι₁ ι₂ : Type*} [CommRing R] [CommRing F] [Fintype ι₂]
    (φ : R →+* F) (m : Matrix ι₂ ι₁ R) (f : MvPolynomial (Option ι₁) R) :
    MvPolynomial.map φ (MvPolynomial.charPolyRename m f) =
      MvPolynomial.charPolyRename (m.map φ) (MvPolynomial.map φ f) := by
  have h1 : (MvPolynomial.map φ).comp (MvPolynomial.charPolyRename m).toRingHom =
      (MvPolynomial.charPolyRename (m.map φ)).toRingHom.comp (MvPolynomial.map φ) :=
    MvPolynomial.ringHom_ext (fun r ↦ by simp [MvPolynomial.algebraMap_eq])
      fun x ↦ by cases x <;> simp [map_sum]
  exact RingHom.congr_fun h1 f

/-- Linear splitting of `LieModule.charPoly` is invariant under change of basis on `L` along any
ring homomorphism `φ : R →+* F` (same index type). -/
theorem splitsLinear_map_charPoly_basisChange_same_iff {R F L V ι : Type*} [CommRing R]
    [CommRing F] [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V]
    [LieRingModule L V] [LieModule R L V] [Module.Free R V] [Module.Finite R V]
    [Fintype ι] (φ : R →+* F) (B₁ B₂ : Module.Basis ι R L) :
    MvPolynomial.SplitsLinear (MvPolynomial.map φ (charPoly R L V B₂)) ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map φ (charPoly R L V B₁)) := by
  classical
  let m := (B₁.toMatrix B₂)ᵀ; let n := (B₂.toMatrix B₁)ᵀ
  have hmn : m * n = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have hnm : n * m = 1 := by
    rw [← Matrix.transpose_mul, Module.Basis.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]
  have hmnF : m.map φ * n.map φ = 1 := by
    rw [← Matrix.map_mul, hmn]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  have hnmF : n.map φ * m.map φ = 1 := by
    rw [← Matrix.map_mul, hnm]; ext i j; by_cases hij : i = j <;> simp [Matrix.one_apply, hij]
  let M : Matrix (Option ι) (Option ι) F := (Matrix.charPolyBlockMatrix (m.map φ))ᵀ
  let N : Matrix (Option ι) (Option ι) F := (Matrix.charPolyBlockMatrix (n.map φ))ᵀ
  have hMN : M * N = 1 := by
    rw [← Matrix.transpose_mul, Matrix.charPolyBlockMatrix_mul, hnmF,
      Matrix.charPolyBlockMatrix_one, Matrix.transpose_one]
  have hNM : N * M = 1 := by
    rw [← Matrix.transpose_mul, Matrix.charPolyBlockMatrix_mul, hmnF,
      Matrix.charPolyBlockMatrix_one, Matrix.transpose_one]
  have haev : MvPolynomial.charPolyRename (m.map φ) (MvPolynomial.map φ (charPoly R L V B₁)) =
      MvPolynomial.aeval (fun x : Option ι ↦ ∑ y : Option ι, MvPolynomial.C (M x y) *
        MvPolynomial.X y) (MvPolynomial.map φ (charPoly R L V B₁)) := by
    congr 1; exact MvPolynomial.algHom_ext fun x ↦ by cases x <;> simp [M, Fintype.sum_option]
  rw [charPoly_basisChange B₁ B₂, map_charPolyRename, haev]
  exact MvPolynomial.splitsLinear_linearSubst_iff hMN hNM _

/-- Linear splitting of `LieModule.charPoly R L V B` is invariant under change of basis on `L`. -/
theorem splitsLinear_charPoly_basisChange_iff {R L V ι : Type*} [CommRing R]
    [LieRing L] [LieAlgebra R L] [AddCommGroup V] [Module R V] [LieRingModule L V]
    [LieModule R L V] [Module.Free R V] [Module.Finite R V] [Fintype ι]
    (B₁ B₂ : Module.Basis ι R L) :
    MvPolynomial.SplitsLinear (charPoly R L V B₂) ↔
      MvPolynomial.SplitsLinear (charPoly R L V B₁) := by
  simpa only [MvPolynomial.map_id] using
    splitsLinear_map_charPoly_basisChange_same_iff (V := V) (RingHom.id R) B₁ B₂

/-- Over a field `K`, linear splitting of `MvPolynomial.map φ (charPoly K L V B)` is invariant
under arbitrary basis changes on `L` across distinct finite index types. -/
theorem splitsLinear_map_charPoly_basisChange_iff {K F L V ι₁ ι₂ : Type*} [Field K]
    [CommRing F] [LieRing L] [LieAlgebra K L] [AddCommGroup V] [Module K V]
    [LieRingModule L V] [LieModule K L V] [FiniteDimensional K V] [Fintype ι₁] [Fintype ι₂]
    (φ : K →+* F) (B₁ : Module.Basis ι₁ K L) (B₂ : Module.Basis ι₂ K L) :
    MvPolynomial.SplitsLinear (MvPolynomial.map φ (charPoly K L V B₂)) ↔
      MvPolynomial.SplitsLinear (MvPolynomial.map φ (charPoly K L V B₁)) := by
  have hcard : Fintype.card ι₁ = Fintype.card ι₂ := by
    rw [← Module.finrank_eq_card_basis B₁, ← Module.finrank_eq_card_basis B₂]
  obtain ⟨e⟩ := Fintype.card_eq.mp hcard
  have hre : charPoly K L V (B₁.reindex e) =
      MvPolynomial.rename (Option.map e) (charPoly K L V B₁) := by
    let c := Module.Free.chooseBasis K V
    rw [charPoly_eq_det_genericCharMatrix (B₁.reindex e) c, charPoly_eq_det_genericCharMatrix B₁ c,
      AlgHom.map_det, AlgHom.mapMatrix_apply]
    congr 1; refine Matrix.ext fun j k ↦ ?_
    simp only [genericCharMatrix_apply, Matrix.map_apply, map_add, map_sum, map_mul,
      MvPolynomial.rename_X, MvPolynomial.rename_C, Option.map_some, Module.Basis.reindex_apply]
    congr 1
    · split_ifs <;> simp
    · rw [← Equiv.sum_comp e.symm]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  rw [splitsLinear_map_charPoly_basisChange_same_iff (V := V) φ (B₁.reindex e) B₂, hre,
    MvPolynomial.map_rename]
  let eOpt : Option ι₁ ≃ Option ι₂ := Equiv.optionCongr e
  rw [show Option.map e = (eOpt : Option ι₁ → Option ι₂) from rfl,
    ← MvPolynomial.renameEquiv_apply (R := F) eOpt]
  exact MvPolynomial.splitsLinear_renameEquiv_iff eOpt (MvPolynomial.map φ (charPoly K L V B₁))

end BasisChangeSplitsLinear

section ScalarAndFlag

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R L V : Type*} [CommRing R] [LieRing L] [LieAlgebra R L]
  [AddCommGroup V] [Module R V] [LieRingModule L V] [LieModule R L V]

/-- Scalar action `⁅x, v⁆ = χ x • v` gives `MvPolynomial.monicLinearPoly (fun i ↦ χ (B i)) ^
finrank`. -/
theorem charPoly_eq_monicLinearPoly_pow_of_lie_eq_smul [Module.Free R V] [Module.Finite R V]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) (χ : L → R)
    (hχ : ∀ (x : L) (v : V), ⁅x, v⁆ = χ x • v) :
    charPoly R L V B = MvPolynomial.monicLinearPoly (fun i ↦ χ (B i)) ^ Module.finrank R V := by
  classical
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · let c := Module.Free.chooseBasis R V
    have hmat : genericCharMatrix R L V B c =
        Matrix.diagonal (fun _ ↦ MvPolynomial.monicLinearPoly (fun i ↦ χ (B i))) := by
      refine Matrix.ext fun j k ↦ ?_
      have htoMat (i : ι) :
          LinearMap.toMatrix c c (toEnd R L V (B i)) j k = if j = k then χ (B i) else 0 := by
        rw [LinearMap.toMatrix_apply, toEnd_apply_apply, hχ (B i) (c k), map_smul,
          Module.Basis.repr_self, Finsupp.smul_single, smul_eq_mul, mul_one, Finsupp.single_apply]
      by_cases hjk : j = k
      · subst hjk
        simp [genericCharMatrix_apply, MvPolynomial.monicLinearPoly_def, htoMat, mul_comm]
      · simp [genericCharMatrix_apply, htoMat, hjk]
    rw [charPoly_eq_det_genericCharMatrix B c, hmat, Matrix.det_diagonal, Finset.prod_const,
      Finset.card_univ, Module.finrank_eq_card_chooseBasisIndex]

/-- Rank-`1` scalar action gives `MvPolynomial.monicLinearPoly (fun i ↦ χ (B i))`. -/
theorem charPoly_eq_monicLinearPoly_of_finrank_eq_one [Module.Free R V] [Module.Finite R V]
    {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) (χ : L → R)
    (hχ : ∀ (x : L) (v : V), ⁅x, v⁆ = χ x • v) (hfin : Module.finrank R V = 1) :
    charPoly R L V B = MvPolynomial.monicLinearPoly (fun i ↦ χ (B i)) := by
  rw [charPoly_eq_monicLinearPoly_pow_of_lie_eq_smul B χ hχ, hfin, pow_one]

/-- Every `1`-dimensional Lie module over a field `K` affords a `LieAlgebra.LieCharacter K L`. -/
theorem exists_lieCharacter_of_finrank_eq_one {K : Type*} [Field K] [LieAlgebra K L]
    [Module K V] [LieModule K L V] (hfin : Module.finrank K V = 1) :
    ∃ χ : LieAlgebra.LieCharacter K L, ∀ (x : L) (v : V), ⁅x, v⁆ = χ x • v := by
  obtain ⟨v₀, hv₀, hspan⟩ := finrank_eq_one_iff'.mp hfin
  choose c hc using fun x : L ↦ hspan ⁅x, v₀⁆
  refine ⟨{ toFun := c
            map_add' := fun x y ↦ smul_left_injective K hv₀
              (by dsimp only; rw [hc, add_lie, add_smul, hc, hc])
            map_smul' := fun a x ↦ smul_left_injective K hv₀
              (by dsimp only; rw [hc, smul_lie, ← hc x, smul_smul]; rfl)
            map_lie' := fun {x y} ↦ by
              rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
              apply smul_left_injective K hv₀; dsimp only
              rw [hc, zero_smul, lie_lie, ← hc y, lie_smul, ← hc x, smul_smul, lie_smul, ← hc y,
                smul_smul, mul_comm (c x) (c y), sub_self] }, fun x v ↦ ?_⟩
  obtain ⟨a, rfl⟩ := hspan v; rw [lie_smul, ← hc x, smul_comm]; rfl

/-- Any `1`-dimensional Lie module `V` over `K` has `charPoly = monicLinearPoly (χ ∘ B)`. -/
theorem exists_lieCharacter_charPoly_of_finrank_eq_one {K : Type*} [Field K] [LieAlgebra K L]
    [Module K V] [LieModule K L V] [FiniteDimensional K V] {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K L) (hfin : Module.finrank K V = 1) :
    ∃ χ : LieAlgebra.LieCharacter K L, (∀ (x : L) (v : V), ⁅x, v⁆ = χ x • v) ∧
      charPoly K L V B = MvPolynomial.monicLinearPoly (fun i ↦ χ (B i)) := by
  obtain ⟨χ, hχ⟩ := exists_lieCharacter_of_finrank_eq_one (L := L) (V := V) hfin
  exact ⟨χ, hχ, charPoly_eq_monicLinearPoly_of_finrank_eq_one B χ hχ hfin⟩

private theorem charPoly_eq_one_of_subsingleton [Module.Free R V] [Module.Finite R V]
    [Subsingleton V] {ι : Type*} [Fintype ι] (B : Module.Basis ι R L) :
    charPoly R L V B = 1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · have _ : LieModule.IsTrivial L V := ⟨fun _ _ ↦ Subsingleton.elim _ _⟩
    rw [charPoly_of_isTrivial B, Module.finrank_zero_of_subsingleton, pow_zero]

private noncomputable def flagStepEquiv {n : ℕ} (F : Fin (n + 1) → LieSubmodule R L V)
    (hmono : Monotone F) (k : Fin n) :
    ↥((F k.castSucc).comap (F k.succ).incl) ≃ₗ⁅R,L⁆ ↥(F k.castSucc) :=
  let N : LieSubmodule R L ↥(F k.succ) := (F k.castSucc).comap (F k.succ).incl
  let hmap : N.map (F k.succ).incl = F k.castSucc := by
    ext v; simp only [N, LieSubmodule.mem_map, LieSubmodule.mem_comap, LieSubmodule.incl_apply]
    exact ⟨fun ⟨_, hu, h⟩ ↦ h ▸ hu, fun hv ↦ ⟨⟨v, hmono k.castSucc_le_succ hv⟩, hv, rfl⟩⟩
  let le := LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule hmap)
  (LieSubmodule.equivMapOfInjective N (F k.succ).injective_incl).trans
    { toFun := le, map_add' := le.map_add, map_smul' := le.map_smul,
      map_lie' := fun {_ _} ↦ rfl, invFun := le.symm, left_inv := le.left_inv,
      right_inv := le.right_inv }

/-- **Flag factorization over a commutative ring**: a finite free flag of `L`-submodules with
rank-`1` successive quotients gives a product of `MvPolynomial.monicLinearPoly`. -/
theorem charPoly_eq_prod_of_free_flag {n : ℕ} {ι : Type*} [Fintype ι] (B : Module.Basis ι R L)
    (F : Fin (n + 1) → LieSubmodule R L V) (h0 : F 0 = ⊥) (htop : F (Fin.last n) = ⊤)
    (hmono : Monotone F) (χ : Fin n → L → R)
    (hfreeSub : ∀ j : Fin (n + 1), Module.Free R (F j) ∧ Module.Finite R (F j))
    (hfreeQuot : ∀ k : Fin n,
      Module.Free R (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) ∧
        Module.Finite R (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) ∧
        Module.finrank R (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) = 1)
    (hact : ∀ (k : Fin n) (x : L), ∀ v ∈ F k.succ, ⁅x, v⁆ - χ k x • v ∈ F k.castSucc)
    [Module.Free R V] [Module.Finite R V] :
    charPoly R L V B = ∏ k : Fin n, MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) := by
  have hstep : ∀ (m : ℕ) (hm : m ≤ n),
      let _ := (hfreeSub ⟨m, Nat.lt_succ_of_le hm⟩).1
      let _ := (hfreeSub ⟨m, Nat.lt_succ_of_le hm⟩).2
      charPoly R L (F ⟨m, Nat.lt_succ_of_le hm⟩) B = ∏ k : Fin m,
        MvPolynomial.monicLinearPoly (fun i ↦ χ ⟨k.val, lt_of_lt_of_le k.isLt hm⟩ (B i)) := by
    intro m; induction m with
    | zero =>
      intro hm _ _; have _ : Subsingleton (F ⟨0, Nat.lt_succ_of_le hm⟩) := by
        rw [show F ⟨0, Nat.lt_succ_of_le hm⟩ = ⊥ from h0]; infer_instance
      rw [charPoly_eq_one_of_subsingleton B, Fin.prod_univ_zero]
    | succ m ih =>
      intro hm _ _; have hm0 : m ≤ n := Nat.le_of_succ_le hm; let k : Fin n := ⟨m, hm⟩
      let N : LieSubmodule R L ↥(F k.succ) := (F k.castSucc).comap (F k.succ).incl
      have _ := (hfreeSub k.succ).1; have _ := (hfreeSub k.succ).2
      have _ := (hfreeSub k.castSucc).1; have _ := (hfreeSub k.castSucc).2
      have _ := (hfreeQuot k).1; have _ := (hfreeQuot k).2.1
      have _ : Module.Free R N := Module.Free.of_equiv (flagStepEquiv F hmono k).symm.toLinearEquiv
      have _ : Module.Finite R N :=
        Module.Finite.equiv (flagStepEquiv F hmono k).symm.toLinearEquiv
      have hQact : ∀ (x : L) (q : ↥(F k.succ) ⧸ N), ⁅x, q⁆ = χ k x • q := fun x q ↦ by
        induction q using Submodule.Quotient.induction_on with
        | H v =>
          change LieSubmodule.Quotient.mk' N ⁅x, v⁆ = χ k x • LieSubmodule.Quotient.mk' N v
          rw [← sub_eq_zero, ← map_smul, ← map_sub, LieSubmodule.Quotient.mk_eq_zero,
            LieSubmodule.mem_comap, LieSubmodule.incl_apply, Submodule.coe_sub,
            LieSubmodule.coe_bracket, LieSubmodule.coe_smul]; exact hact k x v.val v.property
      have hQ := charPoly_eq_monicLinearPoly_of_finrank_eq_one B (χ k) hQact (hfreeQuot k).2.2
      have h_eq : (let _ := (hfreeSub ⟨m + 1, Nat.lt_succ_of_le hm⟩).1
        let _ := (hfreeSub ⟨m + 1, Nat.lt_succ_of_le hm⟩).2
        charPoly R L (F ⟨m + 1, Nat.lt_succ_of_le hm⟩) B) = charPoly R L (F k.succ) B := rfl
      have h_cast : charPoly R L (F k.castSucc) B =
        (let _ := (hfreeSub ⟨m, Nat.lt_succ_of_le hm0⟩).1
         let _ := (hfreeSub ⟨m, Nat.lt_succ_of_le hm0⟩).2
         charPoly R L (F ⟨m, Nat.lt_succ_of_le hm0⟩) B) := rfl
      rw [h_eq, charPoly_eq_mul_of_free B N, charPoly_congr B (flagStepEquiv F hmono k), hQ, h_cast,
        ih hm0, Fin.prod_univ_castSucc]; simp [k]
  have _ := (hfreeSub (Fin.last n)).1; have _ := (hfreeSub (Fin.last n)).2
  let le := LinearEquiv.ofEq _ _ (congrArg LieSubmodule.toSubmodule htop)
  let htop_sub : ↥(F (Fin.last n)) ≃ₗ⁅R,L⁆ ↥(⊤ : LieSubmodule R L V) :=
    { toFun := le, map_add' := le.map_add, map_smul' := le.map_smul,
      map_lie' := fun {_ _} ↦ rfl, invFun := le.symm, left_inv := le.left_inv,
      right_inv := le.right_inv }
  rw [← charPoly_congr B (htop_sub.trans (LieModuleEquiv.ofTop R L V))]; exact hstep n le_rfl

/-- **Flag factorization over a field**. -/
theorem charPoly_eq_prod_of_flag {K : Type*} [Field K] [LieAlgebra K L] [Module K V]
    [LieModule K L V] [FiniteDimensional K V] {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K L) (F : Fin (n + 1) → LieSubmodule K L V)
    (h0 : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) (hmono : Monotone F) (χ : Fin n → L → K)
    (hstep : ∀ k : Fin n,
      Module.finrank K (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) = 1)
    (hact : ∀ (k : Fin n) (x : L), ∀ v ∈ F k.succ, ⁅x, v⁆ - χ k x • v ∈ F k.castSucc) :
    charPoly K L V B = ∏ k : Fin n, MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) :=
  charPoly_eq_prod_of_free_flag B F h0 htop hmono χ
    (fun _ ↦ ⟨inferInstance, inferInstance⟩) (fun k ↦ ⟨inferInstance, inferInstance, hstep k⟩) hact

/-- Any complete flag of `L`-submodules over `K` produces a tuple of `LieCharacter K L` giving
a linear factorization of `LieModule.charPoly`. -/
theorem exists_lieCharacter_charPoly_of_flag {K : Type*} [Field K] [LieAlgebra K L]
    [Module K V] [LieModule K L V] [FiniteDimensional K V] {n : ℕ} {ι : Type*} [Fintype ι]
    (B : Module.Basis ι K L) (F : Fin (n + 1) → LieSubmodule K L V)
    (h0 : F 0 = ⊥) (htop : F (Fin.last n) = ⊤) (hmono : Monotone F)
    (hstep : ∀ k : Fin n,
      Module.finrank K (↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) = 1) :
    ∃ χ : Fin n → LieAlgebra.LieCharacter K L,
      charPoly K L V B = ∏ k : Fin n, MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) := by
  choose χ hχ using fun k : Fin n ↦ exists_lieCharacter_of_finrank_eq_one (L := L)
    (V := ↥(F k.succ) ⧸ (F k.castSucc).comap (F k.succ).incl) (hstep k)
  refine ⟨χ, charPoly_eq_prod_of_flag B F h0 htop hmono (fun k x ↦ χ k x) hstep fun k x v hv ↦ ?_⟩
  let N : LieSubmodule K L ↥(F k.succ) := (F k.castSucc).comap (F k.succ).incl
  have hq := hχ k x (LieSubmodule.Quotient.mk' N ⟨v, hv⟩)
  rw [← (LieSubmodule.Quotient.mk' N).map_lie, ← sub_eq_zero, ← map_smul, ← map_sub,
    LieSubmodule.Quotient.mk_eq_zero] at hq; exact hq

end ScalarAndFlag

section SolvableSplitting

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem isSolvable_range_toEnd_quotient {K L V : Type*} [Field K] [LieRing L]
    [LieAlgebra K L] [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
    (hsolv : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V))) (N : LieSubmodule K L V) :
    LieAlgebra.IsSolvable (LieHom.range (toEnd K L (V ⧸ N))) := by
  have hker : (toEnd K L V).ker ≤ (toEnd K L (V ⧸ N)).ker := fun x hx ↦ by
    rw [LieHom.mem_ker] at hx ⊢; ext q
    induction q using Submodule.Quotient.induction_on with
    | H v =>
      change ⁅x, LieSubmodule.Quotient.mk' N v⁆ = 0
      rw [← (LieSubmodule.Quotient.mk' N).map_lie, show ⁅x, v⁆ = toEnd K L V x v from rfl, hx,
        LinearMap.zero_apply, map_zero]
  let f : (L ⧸ (toEnd K L V).ker) →ₗ⁅K⁆ (toEnd K L (V ⧸ N)).range :=
    (toEnd K L V).ker.liftQ (toEnd K L (V ⧸ N)).rangeRestrict fun x hx ↦ by
      rw [LieHom.mem_ker]; ext q
      have hx' : toEnd K L (V ⧸ N) x = 0 := (LieHom.mem_ker).mp (hker hx)
      change (toEnd K L (V ⧸ N) x) q = 0; rw [hx', LinearMap.zero_apply]
  have hf_surj : Function.Surjective f := fun ⟨_, x, rfl⟩ ↦
    ⟨(toEnd K L V).ker.mkQ x, Subtype.ext (congrArg Subtype.val (LieIdeal.liftQ_apply _ _ _ _))⟩
  have _ : LieAlgebra.IsSolvable (L ⧸ (toEnd K L V).ker) :=
    (LieAlgebra.solvable_iff_equiv_solvable (toEnd K L V).quotKerEquivRange).mpr hsolv
  exact hf_surj.lieAlgebra_isSolvable

private theorem exists_lieCharacter_charPoly_of_isSolvable_range_aux {K L : Type*} [Field K]
    [CharZero K] [LieRing L] [LieAlgebra K L] :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
      [FiniteDimensional K V],
      Module.finrank K V = n → LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)) →
      LieModule.IsTriangularizable K L V →
      ∀ {ι : Type*} [Fintype ι] (B : Module.Basis ι K L),
        ∃ χ : Fin n → LieAlgebra.LieCharacter K L,
          charPoly K L V B = ∏ k : Fin n, MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) := by
  intro n; induction n with
  | zero =>
    intro V _ _ _ _ _ hfin _ _ ι _ B
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hfin
    exact ⟨Fin.elim0, by rw [charPoly_eq_one_of_subsingleton B, Fin.prod_univ_zero]⟩
  | succ n ih =>
    intro V _ _ _ _ _ hfin hsolv htri ι _ B
    have _ : Nontrivial V := Module.finrank_pos_iff.mp (by rw [hfin]; exact Nat.succ_pos n)
    let imL := LieHom.range (toEnd K L V); have _ : LieAlgebra.IsSolvable imL := hsolv
    have _ : LieModule.IsTriangularizable K imL V := inferInstance
    obtain ⟨χ₀, _⟩ := LieModule.exists_nontrivial_weightSpace_of_isSolvable K imL V
    obtain ⟨v, hv0⟩ := exists_ne (0 : weightSpace V χ₀)
    have hv_ne : (v : V) ≠ 0 := fun h0 ↦ hv0 (Subtype.ext h0)
    have hv_L : ∀ x : L, ⁅x, (v : V)⁆ = χ₀ ((toEnd K L V).rangeRestrict x) • (v : V) :=
      fun x ↦ (mem_weightSpace χ₀ (v : V)).mp v.property ((toEnd K L V).rangeRestrict x)
    let ψ : LieAlgebra.LieCharacter K L :=
      { toFun := fun x ↦ χ₀ ((toEnd K L V).rangeRestrict x)
        map_add' := fun _ _ ↦ by rw [map_add, map_add]
        map_smul' := fun c x ↦ by
          rw [map_smul (toEnd K L V).rangeRestrict c x, map_smul, RingHom.id_apply, smul_eq_mul]
        map_lie' := fun {x y} ↦ by
          rw [LieRing.of_associative_ring_bracket, mul_comm, sub_self]
          apply smul_left_injective K hv_ne; dsimp only
          rw [← hv_L ⁅x, y⁆, lie_lie, hv_L y, lie_smul, hv_L x, smul_smul, lie_smul,
            hv_L y, smul_smul, mul_comm, sub_self, zero_smul] }
    let N : LieSubmodule K L V :=
      { toSubmodule := Submodule.span K {(v : V)}
        lie_mem := fun {x w} hw ↦ by
          obtain ⟨_, rfl⟩ := Submodule.mem_span_singleton.mp (show w ∈ Submodule.span K {(v : V)}
            from hw)
          rw [lie_smul, hv_L x, smul_comm]
          exact Submodule.smul_mem _ _ (Submodule.smul_mem _ _ (Submodule.subset_span rfl)) }
    have hN_fin : Module.finrank K N = 1 := finrank_span_singleton hv_ne
    have hN_act : ∀ (x : L) (u : N), ⁅x, u⁆ = ψ x • u := fun x u ↦ by
      obtain ⟨_, hc⟩ := Submodule.mem_span_singleton.mp u.property
      exact Subtype.ext (by rw [LieSubmodule.coe_bracket, LieSubmodule.coe_smul, ← hc, lie_smul,
        hv_L x, smul_comm]; rfl)
    have hQ_fin : Module.finrank K (V ⧸ N) = n := by
      have hsum := Submodule.finrank_quotient_add_finrank N.toSubmodule
      change Module.finrank K (V ⧸ N) + Module.finrank K N = Module.finrank K V at hsum; omega
    have _ : LieModule.IsTriangularizable K L (V ⧸ N) :=
      LieModuleHom.isTriangularizable_of_surjective (LieSubmodule.Quotient.mk' N)
        (LieSubmodule.Quotient.surjective_mk' N)
    obtain ⟨χ', hχ'⟩ := ih (V ⧸ N) hQ_fin (isSolvable_range_toEnd_quotient hsolv N) inferInstance B
    refine ⟨Fin.cons ψ χ', ?_⟩
    rw [charPoly_eq_mul_of_exact B N,
      charPoly_eq_monicLinearPoly_of_finrank_eq_one B (fun x ↦ ψ x) hN_act hN_fin, hχ',
      Fin.prod_univ_succ]; simp

section CharZeroTriangularizable

variable {K L V ι : Type*} [Field K] [CharZero K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup V] [Module K V] [LieRingModule L V] [LieModule K L V]
  [FiniteDimensional K V] [Fintype ι] (B : Module.Basis ι K L)

/-- Linear character factorization for triangularizable modules with solvable image. -/
theorem exists_lieCharacter_charPoly_of_isSolvable_range
    (hsolv : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)))
    [LieModule.IsTriangularizable K L V] :
    ∃ χ : Fin (Module.finrank K V) → LieAlgebra.LieCharacter K L,
      charPoly K L V B =
        ∏ k : Fin (Module.finrank K V), MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) :=
  exists_lieCharacter_charPoly_of_isSolvable_range_aux (Module.finrank K V) V rfl hsolv
    inferInstance B

/-- Linear splitting for triangularizable modules with solvable image. -/
theorem splitsLinear_charPoly_of_isSolvable_range
    (hsolv : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)))
    [LieModule.IsTriangularizable K L V] : MvPolynomial.SplitsLinear (charPoly K L V B) := by
  obtain ⟨χ, hχ⟩ := exists_lieCharacter_charPoly_of_isSolvable_range B hsolv; rw [hχ]
  exact MvPolynomial.splitsLinear_finsetProd Finset.univ _ fun _ _ ↦
    MvPolynomial.splitsLinear_monicLinearPoly _

/-- Weight-polynomial form for triangularizable modules with solvable image. -/
theorem exists_weightPoly_charPoly_of_isSolvable_range
    (hsolv : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)))
    [LieModule.IsTriangularizable K L V] :
    ∃ μ : AddMonoidAlgebra ℕ (ι → K), charPoly K L V B = MvPolynomial.weightPoly μ := by
  have heq : (Option.elim' (1 : K) 0 : Option ι → K) = fun x ↦ Option.elim x 1 0 :=
    funext fun x ↦ by cases x <;> rfl
  have hev : MvPolynomial.eval (Option.elim' (1 : K) 0) (charPoly K L V B) = 1 := by
    rw [heq]; exact eval_charPoly_optionElim_one B
  exact (MvPolynomial.splitsLinear_iff_exists_weightPoly (isHomogeneous_charPoly B) hev).mp
    (splitsLinear_charPoly_of_isSolvable_range B hsolv)

/-- Linear character factorization for triangularizable solvable modules. -/
theorem exists_lieCharacter_charPoly_of_isTriangularizable
    [LieAlgebra.IsSolvable L] [LieModule.IsTriangularizable K L V] :
    ∃ χ : Fin (Module.finrank K V) → LieAlgebra.LieCharacter K L,
      charPoly K L V B =
        ∏ k : Fin (Module.finrank K V), MvPolynomial.monicLinearPoly (fun i ↦ χ k (B i)) :=
  exists_lieCharacter_charPoly_of_isSolvable_range B (LieHom.isSolvable_range (toEnd K L V))

/-- Linear splitting for triangularizable solvable modules. -/
theorem splitsLinear_charPoly_of_isTriangularizable
    [LieAlgebra.IsSolvable L] [LieModule.IsTriangularizable K L V] :
    MvPolynomial.SplitsLinear (charPoly K L V B) :=
  splitsLinear_charPoly_of_isSolvable_range B (LieHom.isSolvable_range (toEnd K L V))

/-- Weight-polynomial form for triangularizable solvable modules. -/
theorem exists_weightPoly_charPoly_of_isTriangularizable
    [LieAlgebra.IsSolvable L] [LieModule.IsTriangularizable K L V] :
    ∃ μ : AddMonoidAlgebra ℕ (ι → K), charPoly K L V B = MvPolynomial.weightPoly μ :=
  exists_weightPoly_charPoly_of_isSolvable_range B (LieHom.isSolvable_range (toEnd K L V))

/-- Over an algebraically closed field of characteristic zero, `charPoly` of any solvable
representation splits linearly. -/
theorem splitsLinear_charPoly_of_isSolvable_of_isAlgClosed [IsAlgClosed K]
    [LieAlgebra.IsSolvable L] : MvPolynomial.SplitsLinear (charPoly K L V B) :=
  splitsLinear_charPoly_of_isTriangularizable B

/-- Over an algebraically closed field of characteristic zero, `charPoly` of any solvable
representation equals `MvPolynomial.weightPoly μ`. -/
theorem exists_weightPoly_charPoly_of_isSolvable_of_isAlgClosed [IsAlgClosed K]
    [LieAlgebra.IsSolvable L] :
    ∃ μ : AddMonoidAlgebra ℕ (ι → K), charPoly K L V B = MvPolynomial.weightPoly μ :=
  exists_weightPoly_charPoly_of_isTriangularizable B

/-- Over any characteristic-zero field `K`, if `LieHom.range (toEnd K L V)` is solvable, then
`LieModule.charPoly K L V B` splits linearly over any algebraically closed extension field `E`. -/
theorem splitsLinear_map_charPoly_of_isSolvable_range {E : Type*} [Field E] [IsAlgClosed E]
    [Algebra K E] (hsolv : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V))) :
    MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) := by
  have _ : CharZero E := charZero_of_injective_algebraMap (FaithfulSMul.algebraMap_injective K E)
  let baseHom := (Module.End.baseChangeHom K E V).toLieHom
  let lift := LieHom.liftBaseChange E (baseHom.comp (LieHom.range (toEnd K L V)).incl)
  let proj := LieHom.baseChange E (toEnd K L V).rangeRestrict
  have hcomp : toEnd E (E ⊗[K] L) (E ⊗[K] V) = lift.comp proj := by
    refine LieHom.baseChange_ext fun x ↦ ?_
    simp only [LieHom.comp_apply, proj, LieHom.baseChange_tmul, lift, LieHom.liftBaseChange_tmul,
      one_smul, LieSubalgebra.coe_incl, baseHom, AlgHom.toLieHom_apply, LieModule.toEnd_baseChange]
    rfl
  have _ : LieAlgebra.IsSolvable (LieHom.range (toEnd K L V)) := hsolv
  have _ : LieAlgebra.IsSolvable (E ⊗[K] ↥(LieHom.range (toEnd K L V))) := inferInstance
  have hrange_le : (toEnd E (E ⊗[K] L) (E ⊗[K] V)).range ≤ lift.range := by
    rw [hcomp]; rintro _ ⟨y, rfl⟩; exact ⟨proj y, rfl⟩
  let incl : ↥(toEnd E (E ⊗[K] L) (E ⊗[K] V)).range →ₗ⁅E⁆ ↥lift.range :=
    { toFun := fun f ↦ ⟨f.val, hrange_le f.property⟩, map_add' := fun _ _ ↦ rfl,
      map_smul' := fun _ _ ↦ rfl, map_lie' := fun {_ _} ↦ rfl }
  have hinj : Function.Injective incl := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : ↥lift.range ↦ z.val) h)
  have _ : LieAlgebra.IsSolvable lift.range := LieHom.isSolvable_range lift
  have hsolvE : LieAlgebra.IsSolvable (toEnd E (E ⊗[K] L) (E ⊗[K] V)).range :=
    hinj.lieAlgebra_isSolvable
  rw [map_charPoly_baseChange (R := K) (A := E) B]
  exact splitsLinear_charPoly_of_isSolvable_range (B.baseChange E) hsolvE

/-- Over any characteristic-zero field `K`, if `L` is solvable, then `LieModule.charPoly K L V B`
splits linearly over any algebraically closed extension field `E`. -/
theorem splitsLinear_map_charPoly_of_isSolvable {E : Type*} [Field E] [IsAlgClosed E]
    [Algebra K E] [LieAlgebra.IsSolvable L] :
    MvPolynomial.SplitsLinear (MvPolynomial.map (algebraMap K E) (charPoly K L V B)) :=
  splitsLinear_map_charPoly_of_isSolvable_range B (LieHom.isSolvable_range (toEnd K L V))

/-- Over any characteristic-zero field `K`, if `L` is solvable, then `LieModule.charPoly K L V B`
splits linearly over `AlgebraicClosure K`. -/
theorem splitsLinear_algebraicClosure_charPoly_of_isSolvable [LieAlgebra.IsSolvable L] :
    MvPolynomial.SplitsLinear
      (MvPolynomial.map (algebraMap K (AlgebraicClosure K)) (charPoly K L V B)) :=
  splitsLinear_map_charPoly_of_isSolvable B

end CharZeroTriangularizable

end SolvableSplitting

end LieModule
