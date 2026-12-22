module

public import PaperLib.Algebra.LieSuperalgebra.EnvelopingPBW

import Mathlib.LinearAlgebra.Basis.Prod
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Finsupp.VectorSpace
import Mathlib.LinearAlgebra.FreeModule.Basic
import Mathlib.LinearAlgebra.TensorProduct.Basis
import TauCeti.Data.Finsupp.Multiset
import TauCeti.Data.Finsupp.Order
import TauCeti.Data.Multiset.Sort

/-!
# Relative Super-PBW Factorization and Character-Induced Modules

Establishes relative Poincaré--Birkhoff--Witt factorization `U(L) ≃ U(N) ⊗ U(B)` for complementary
graded Lie subalgebras `L = N ⊕ B` over any characteristic-zero field `K`, proves freeness of
character-induced quotients `U(L) / U(L) · ker(χ)` over `U(N)`, and exhibits the odd Heisenberg
witness `H(0|1)`.

## Main declarations

- `LieSuperalgebra.envelopingSubalgebraMulMap`, `LieSuperalgebra.relativePBWMulEquiv`,
  `LieSuperalgebra.envelopingSubalgebra_mul_eq_top`:
  relative PBW factorization `U(N) ⊗[K] U(B) ≃ₗ[K] U(L)`.
- `LieSuperalgebra.inducedCharacterLinearEquiv`, `LieSuperalgebra.inducedCharacterLeftIdeal_ne_top`:
  freeness over `U(N)` and properness of character-induced left ideals.
- `LieSuperalgebra.oddHeisenberg`, `LieSuperalgebra.oddHeisenberg_theta_sq`:
  nontrivial `H(0|1)` witness with `ι(θ) ≠ 0` and `ι(θ)^2 = (1/2) • ι(c)`.

## References

* Minoru Wakimoto, *On the characters of a certain series of N=4 superconformal modules*,
  arXiv:2301.04028 (2023) (source licensed under CC0 1.0).
-/

public section

namespace LieSuperalgebra

open Superalgebra
open scoped DirectSum TensorProduct

section RelativePBW

private abbrev SuperExp {ι : Type*} (p : ι → ZMod 2) := {f : ι →₀ ℕ // IsSuperExponent p f}

private lemma IsSuperExponent.zero {ι : Type*} (p : ι → ZMod 2) :
    IsSuperExponent p (0 : ι →₀ ℕ) := by simp


private def splitParity {ι₀ ι₁ : Type*} (x : ι₀ ⊕ₗ ι₁) : ZMod 2 :=
  Sum.elim (fun _ ↦ 0) (fun _ ↦ 1) (ofLex x)


private noncomputable def sumLexFinsuppEquiv (ι₀ ι₁ : Type*) :
    ((ι₀ →₀ ℕ) × (ι₁ →₀ ℕ)) ≃ (ι₀ ⊕ₗ ι₁ →₀ ℕ) :=
  Finsupp.sumFinsuppEquivProdFinsupp.symm.trans (Finsupp.domCongr toLex).toEquiv

private lemma sumLexFinsuppEquiv_apply {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) = f₀.mapDomain Sum.inlₗ + f₁.mapDomain Sum.inrₗ := by
  classical
  ext x; obtain ⟨i | j, rfl⟩ := toLex.surjective x <;>
    simp [sumLexFinsuppEquiv, Finsupp.mapDomain_of_notMem_range,
      Finsupp.mapDomain_apply_of_injective (f := Sum.inlₗ (β := ι₁))
        (toLex.injective.comp Sum.inl_injective),
      Finsupp.mapDomain_apply_of_injective (f := Sum.inrₗ (α := ι₀))
        (toLex.injective.comp Sum.inr_injective)]

private lemma sumLexFinsuppEquiv_inl {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) (i : ι₀) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) (Sum.inlₗ i) = f₀ i := by simp [sumLexFinsuppEquiv]

private lemma sumLexFinsuppEquiv_inr {ι₀ ι₁ : Type*} (f₀ : ι₀ →₀ ℕ) (f₁ : ι₁ →₀ ℕ) (j : ι₁) :
    sumLexFinsuppEquiv ι₀ ι₁ (f₀, f₁) (Sum.inrₗ j) = f₁ j := by simp [sumLexFinsuppEquiv]


section RelativeBasis

variable {K L : Type*} [Field K] [CharZero K] [AddCommGroup L] [Module K L]
variable (ℒ : ZMod 2 → Submodule K L) [DirectSum.Decomposition ℒ] [LieSuperalgebra K ℒ]

private noncomputable def subSplitBasis {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(subGrading ℒ N 0))
    (b₁ : Module.Basis ι₁ K ↥(subGrading ℒ N 1)) : Module.Basis (ι₀ ⊕ₗ ι₁) K ↥N := by
  let _ := decompositionSubGrading ℒ hN
  exact ((b₀.prod b₁).map (Submodule.prodEquivOfIsCompl _ _
    (Superalgebra.isCompl (subGrading ℒ N)))).reindex toLex

omit [CharZero K] [LieSuperalgebra K ℒ] in
private lemma subSplitBasis_mem {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    {ι₀ ι₁ : Type*} (b₀ : Module.Basis ι₀ K ↥(subGrading ℒ N 0))
    (b₁ : Module.Basis ι₁ K ↥(subGrading ℒ N 1)) (x : ι₀ ⊕ₗ ι₁) :
    subSplitBasis ℒ hN b₀ b₁ x ∈ subGrading ℒ N (splitParity x) := by
  let _ := decompositionSubGrading ℒ hN
  obtain ⟨i | j, rfl⟩ := toLex.surjective x
  · simp only [subSplitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
      ofLex_toLex, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
    rw [mem_subGrading_iff, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
    exact (b₀ i).property
  · simp only [subSplitBasis, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply,
      ofLex_toLex, Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
    rw [mem_subGrading_iff, Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
    exact (b₁ j).property

private noncomputable def envelopingSubMap {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    (hbr : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N) :
    let _ := decompositionSubGrading ℒ hN
    let _ := LieSuperalgebra.subalgebra ℒ hN hbr
    EnvelopingSuperalgebra K (subGrading ℒ N) →ₐ[K] EnvelopingSuperalgebra K ℒ :=
  let _ := decompositionSubGrading ℒ hN
  let _ := LieSuperalgebra.subalgebra ℒ hN hbr
  (envelopingMap K (subGrading ℒ N) ℒ N.subtype (fun _ _ hx ↦ mem_subGrading_iff.mp hx)
    (fun _ _ _ _ _ _ ↦ rfl)).toAlgHom

omit [CharZero K] in
private lemma envelopingSubMap_ι {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    (hbr : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N) (x : ↥N) :
    let _ := decompositionSubGrading ℒ hN
    let _ := LieSuperalgebra.subalgebra ℒ hN hbr
    envelopingSubMap ℒ hN hbr (envelopingι K (subGrading ℒ N) x) = envelopingι K ℒ (x : L) :=
  let _ := decompositionSubGrading ℒ hN
  let _ := LieSuperalgebra.subalgebra ℒ hN hbr
  envelopingMap_ι K (subGrading ℒ N) ℒ N.subtype _ _ x

omit [CharZero K] in
private lemma envelopingSubalgebra_eq_range_map {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    (hbr : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N) :
    let _ := decompositionSubGrading ℒ hN
    let _ := LieSuperalgebra.subalgebra ℒ hN hbr
    envelopingSubalgebra K ℒ N = (envelopingSubMap ℒ hN hbr).range := by
  let _ := decompositionSubGrading ℒ hN
  let _ := LieSuperalgebra.subalgebra ℒ hN hbr
  apply le_antisymm
  · rw [envelopingSubalgebra_le_iff]
    exact fun x hx ↦ ⟨envelopingι K (subGrading ℒ N) ⟨x, hx⟩, envelopingSubMap_ι ℒ hN hbr ⟨x, hx⟩⟩
  · rintro _ ⟨u, rfl⟩
    induction u using enveloping_induction K (subGrading ℒ N) with
    | algebraMap r =>
      change (envelopingSubMap ℒ hN hbr) (Algebra.algebraMap K _ r) ∈ _
      rw [AlgHom.commutes]; exact Subalgebra.algebraMap_mem _ r
    | ι y =>
      change (envelopingSubMap ℒ hN hbr) (envelopingι K (subGrading ℒ N) y) ∈ _
      rw [envelopingSubMap_ι ℒ hN hbr y]; exact envelopingι_mem_envelopingSubalgebra K ℒ y.property
    | add _ _ ha hb => rw [map_add]; exact add_mem ha hb
    | mul _ _ ha hb => rw [map_mul]; exact mul_mem ha hb

omit [CharZero K] in
private lemma map_pbwMonomial_sub {N : Submodule K L} (hN : IsGradedSubmodule ℒ N)
    (hbr : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N) {ι : Type*} [LinearOrder ι] (e : ι → ↥N)
    (f : ι →₀ ℕ) :
    let _ := decompositionSubGrading ℒ hN
    let _ := LieSuperalgebra.subalgebra ℒ hN hbr
    envelopingSubMap ℒ hN hbr (pbwMonomial K (subGrading ℒ N) e f) =
      pbwMonomial K ℒ (fun i ↦ (e i : L)) f := by
  let _ := decompositionSubGrading ℒ hN
  let _ := LieSuperalgebra.subalgebra ℒ hN hbr
  dsimp only; rw [pbwMonomial_def, pbwMonomial_def]
  induction (f.toMultiset.sort (· ≤ ·)) with
  | nil => simp
  | cons i t ih => rw [wordProd_cons, wordProd_cons, map_mul, envelopingSubMap_ι ℒ hN hbr, ih]

/-- Multiplication map `U(N) ⊗[K] U(B) →ₗ[K] U(L)` on enveloping subalgebras. -/
noncomputable def envelopingSubalgebraMulMap (N B : Submodule K L) :
    ↥(envelopingSubalgebra K ℒ N) ⊗[K] ↥(envelopingSubalgebra K ℒ B) →ₗ[K]
      EnvelopingSuperalgebra K ℒ :=
  TensorProduct.lift
    { toFun := fun a ↦
        { toFun := fun b ↦ (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ)
          map_add' := fun _ _ ↦ mul_add _ _ _
          map_smul' := fun _ _ ↦ by simp [Algebra.mul_smul_comm] }
      map_add' := fun _ _ ↦ LinearMap.ext fun _ ↦ add_mul _ _ _
      map_smul' := fun _ _ ↦ LinearMap.ext fun _ ↦ by simp [Algebra.smul_mul_assoc] }

omit [CharZero K] in
@[simp, grind =] theorem envelopingSubalgebraMulMap_tmul (N B : Submodule K L)
    (a : ↥(envelopingSubalgebra K ℒ N)) (b : ↥(envelopingSubalgebra K ℒ B)) :
    envelopingSubalgebraMulMap ℒ N B (a ⊗ₜ[K] b) =
      (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) := (rfl)

private lemma envelopingSubMap_injective {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hNB : IsCompl N B) :
    let _ := decompositionSubGrading ℒ hN
    let _ := LieSuperalgebra.subalgebra ℒ hN hN_br
    Function.Injective (envelopingSubMap ℒ hN hN_br) := by
  classical
  let _ := decompositionSubGrading ℒ hN; let _ := LieSuperalgebra.subalgebra ℒ hN hN_br
  let _ := decompositionSubGrading ℒ hB
  let ιN₀ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ N 0)
  let ιN₁ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ N 1)
  let ιB₀ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ B 0)
  let ιB₁ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ B 1)
  let _ : LinearOrder ιN₀ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιN₁ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιB₀ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιB₁ := IsWellOrder.linearOrder WellOrderingRel
  let bN := subSplitBasis ℒ hN (Module.Basis.ofVectorSpace K _) (Module.Basis.ofVectorSpace K _)
  let bB := subSplitBasis ℒ hB (Module.Basis.ofVectorSpace K _) (Module.Basis.ofVectorSpace K _)
  let bL : Module.Basis ((ιN₀ ⊕ₗ ιN₁) ⊕ₗ (ιB₀ ⊕ₗ ιB₁)) K L :=
    ((bN.prod bB).map (Submodule.prodEquivOfIsCompl N B hNB)).reindex toLex
  let pL : (ιN₀ ⊕ₗ ιN₁) ⊕ₗ (ιB₀ ⊕ₗ ιB₁) → ZMod 2 :=
    fun x ↦ Sum.elim splitParity splitParity (ofLex x)
  have hbL_inl : ∀ i, bL (Sum.inlₗ i) = (bN i : L) := fun i ↦ by
    simp only [bL, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
    rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
  have hbL_mem : ∀ x, bL x ∈ ℒ (pL x) := fun x ↦ by
    obtain ⟨i | j, rfl⟩ := toLex.surjective x
    · rw [hbL_inl]; exact mem_subGrading_iff.mp (subSplitBasis_mem ℒ hN _ _ i)
    · simp only [bL, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
        Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
      rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
      exact mem_subGrading_iff.mp (subSplitBasis_mem ℒ hB _ _ j)
  let pbwL := pbwUnifiedBasis ℒ pL bL hbL_mem
  let pbwN := pbwUnifiedBasis (subGrading ℒ N) splitParity bN (subSplitBasis_mem ℒ hN _ _)
  let emb : SuperExp (splitParity (ι₀ := ιN₀) (ι₁ := ιN₁)) → SuperExp pL := fun α ↦
    ⟨α.val.mapDomain Sum.inlₗ, isSuperExponent_iff.mpr fun x hx ↦ by
      obtain ⟨i | j, rfl⟩ := toLex.surjective x
      · rw [Finsupp.mapDomain_apply_of_injective (f := Sum.inlₗ)
          (toLex.injective.comp Sum.inl_injective)]
        exact isSuperExponent_iff.mp α.property i hx
      · rw [Finsupp.mapDomain_of_notMem_range]; · exact Nat.zero_le 1
        · rintro ⟨a, ha⟩; exact Sum.inl_ne_inr (toLex.injective ha)⟩
  have hemb_inj : Function.Injective emb := fun α₁ α₂ h ↦ Subtype.ext <| Finsupp.ext fun i ↦ by
    simpa [emb, Finsupp.mapDomain_apply_of_injective (f := Sum.inlₗ)
      (toLex.injective.comp Sum.inl_injective)] using
      DFunLike.congr_fun (congrArg Subtype.val h) (Sum.inlₗ i)
  have hmon : ∀ α, envelopingSubMap ℒ hN hN_br (pbwN α) = pbwL (emb α) := fun α ↦ by
    rw [show pbwN α = pbwMonomial K (subGrading ℒ N) bN α.val from pbwUnifiedBasis_apply _ _ _ _ α,
      show pbwL (emb α) = pbwMonomial K ℒ bL (emb α).val from pbwUnifiedBasis_apply _ _ _ _ _,
      map_pbwMonomial_sub ℒ hN hN_br, pbwMonomial_def, pbwMonomial_def]
    dsimp only [emb]
    rw [← Finsupp.toMultiset_map, ← Multiset.map_sort Sum.inlₗ α.val.toMultiset
      (fun a c : ιN₀ ⊕ₗ ιN₁ ↦ a ≤ c) (fun a c : (ιN₀ ⊕ₗ ιN₁) ⊕ₗ (ιB₀ ⊕ₗ ιB₁) ↦ a ≤ c)
      (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm)]
    simp only [wordProd_def, List.map_map, Function.comp_def, hbL_inl]
    congr!
  dsimp only; intro u₁ u₂ hu
  suffices h0 : ∀ v, envelopingSubMap ℒ hN hN_br v = 0 → v = 0 from
    sub_eq_zero.mp (h0 _ (by rw [map_sub, hu, sub_self]))
  intro v hv
  have hlin : (envelopingSubMap ℒ hN hN_br).toLinearMap v = 0 := hv
  rw [← pbwN.linearCombination_repr v, Finsupp.linearCombination_apply, map_finsuppSum] at hlin
  simp only [LinearMap.map_smul, AlgHom.toLinearMap_apply, hmon] at hlin
  have hzero := (_root_.linearIndependent_iff.mp (pbwL.linearIndependent.comp emb hemb_inj))
    (pbwN.repr v) (by simpa [Finsupp.linearCombination_apply] using hlin)
  exact pbwN.repr.injective (hzero.trans (map_zero _).symm)

omit [CharZero K] in
private lemma pbwMonomial_sumLex {ιA ιB : Type*} [LinearOrder ιA] [LinearOrder ιB]
    (e : (ιA ⊕ₗ ιB) → L) (f : ιA →₀ ℕ) (g : ιB →₀ ℕ) :
    pbwMonomial K ℒ e (sumLexFinsuppEquiv ιA ιB (f, g)) =
      pbwMonomial K ℒ (fun i ↦ e (Sum.inlₗ i)) f * pbwMonomial K ℒ (fun j ↦ e (Sum.inrₗ j)) g := by
  classical
  rw [pbwMonomial_def, pbwMonomial_def, pbwMonomial_def]
  have hm : (sumLexFinsuppEquiv ιA ιB (f, g)).toMultiset =
      f.toMultiset.map Sum.inlₗ + g.toMultiset.map Sum.inrₗ := by
    rw [sumLexFinsuppEquiv_apply, Finsupp.toMultiset_add, ← Finsupp.toMultiset_map,
      ← Finsupp.toMultiset_map]
  have hle : ∀ a ∈ f.toMultiset.map Sum.inlₗ,
      ∀ c ∈ g.toMultiset.map (Sum.inrₗ (α := ιA)), a ≤ c := by
    simp only [Multiset.mem_map]; rintro _ ⟨i, _, rfl⟩ _ ⟨j, _, rfl⟩; exact Sum.Lex.inl_le_inr i j
  rw [hm, Multiset.sort_add _ hle,
    ← Multiset.map_sort Sum.inlₗ f.toMultiset (fun a c : ιA ↦ a ≤ c) (fun a c : ιA ⊕ₗ ιB ↦ a ≤ c)
      (fun _ _ _ _ ↦ Sum.Lex.inl_le_inl_iff.symm),
    ← Multiset.map_sort Sum.inrₗ g.toMultiset (fun a c : ιB ↦ a ≤ c) (fun a c : ιA ⊕ₗ ιB ↦ a ≤ c)
      (fun _ _ _ _ ↦ Sum.Lex.inr_le_inr_iff.symm), wordProd_append]
  congr 1 <;> simp [wordProd_def, List.map_map, Function.comp_def]

private lemma envelopingSubalgebraMulMap_bijective {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) : Function.Bijective (envelopingSubalgebraMulMap ℒ N B) := by
  classical
  let _ := decompositionSubGrading ℒ hN; let _ := LieSuperalgebra.subalgebra ℒ hN hN_br
  let _ := decompositionSubGrading ℒ hB; let _ := LieSuperalgebra.subalgebra ℒ hB hB_br
  let ιN₀ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ N 0)
  let ιN₁ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ N 1)
  let ιB₀ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ B 0)
  let ιB₁ := Module.Basis.ofVectorSpaceIndex K ↥(subGrading ℒ B 1)
  let _ : LinearOrder ιN₀ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιN₁ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιB₀ := IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder ιB₁ := IsWellOrder.linearOrder WellOrderingRel
  let bN := subSplitBasis ℒ hN (Module.Basis.ofVectorSpace K _) (Module.Basis.ofVectorSpace K _)
  let bB := subSplitBasis ℒ hB (Module.Basis.ofVectorSpace K _) (Module.Basis.ofVectorSpace K _)
  let bL : Module.Basis ((ιN₀ ⊕ₗ ιN₁) ⊕ₗ (ιB₀ ⊕ₗ ιB₁)) K L :=
    ((bN.prod bB).map (Submodule.prodEquivOfIsCompl N B hNB)).reindex toLex
  let pL : (ιN₀ ⊕ₗ ιN₁) ⊕ₗ (ιB₀ ⊕ₗ ιB₁) → ZMod 2 :=
    fun x ↦ Sum.elim splitParity splitParity (ofLex x)
  have hbL_inl : ∀ i, bL (Sum.inlₗ i) = (bN i : L) := fun i ↦ by
    simp only [bL, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inl, Sum.elim_inl]
    rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, add_zero]
  have hbL_inr : ∀ j, bL (Sum.inrₗ j) = (bB j : L) := fun j ↦ by
    simp only [bL, Module.Basis.coe_reindex, toLex_symm_eq, Function.comp_apply, ofLex_toLex,
      Module.Basis.map_apply, Module.Basis.prod_apply, LinearMap.coe_inr, Sum.elim_inr]
    rw [Submodule.coe_prodEquivOfIsCompl', ZeroMemClass.coe_zero, zero_add]
  have hbL_mem : ∀ x, bL x ∈ ℒ (pL x) := fun x ↦ by
    obtain ⟨i | j, rfl⟩ := toLex.surjective x
    · rw [hbL_inl]; exact mem_subGrading_iff.mp (subSplitBasis_mem ℒ hN _ _ i)
    · rw [hbL_inr]; exact mem_subGrading_iff.mp (subSplitBasis_mem ℒ hB _ _ j)
  let pbwL := pbwUnifiedBasis ℒ pL bL hbL_mem
  let pbwN₀ := pbwUnifiedBasis (subGrading ℒ N) splitParity bN (subSplitBasis_mem ℒ hN _ _)
  let pbwB₀ := pbwUnifiedBasis (subGrading ℒ B) splitParity bB (subSplitBasis_mem ℒ hB _ _)
  let eN : EnvelopingSuperalgebra K (subGrading ℒ N) ≃ₗ[K] ↥(envelopingSubalgebra K ℒ N) :=
    (LinearEquiv.ofInjective (envelopingSubMap ℒ hN hN_br).toLinearMap
      (envelopingSubMap_injective ℒ hN hN_br hB hNB)).trans
      (LinearEquiv.ofEq _ _ (congrArg Subalgebra.toSubmodule
        (envelopingSubalgebra_eq_range_map ℒ hN hN_br).symm))
  let eB : EnvelopingSuperalgebra K (subGrading ℒ B) ≃ₗ[K] ↥(envelopingSubalgebra K ℒ B) :=
    (LinearEquiv.ofInjective (envelopingSubMap ℒ hB hB_br).toLinearMap
      (envelopingSubMap_injective ℒ hB hB_br hN hNB.symm)).trans
      (LinearEquiv.ofEq _ _ (congrArg Subalgebra.toSubmodule
        (envelopingSubalgebra_eq_range_map ℒ hB hB_br).symm))
  let pbwN := pbwN₀.map eN; let pbwB := pbwB₀.map eB
  let expProdEquiv : (SuperExp (splitParity (ι₀ := ιN₀) (ι₁ := ιN₁)) ×
      SuperExp (splitParity (ι₀ := ιB₀) (ι₁ := ιB₁))) ≃ SuperExp pL :=
    { toFun := fun ⟨α, β⟩ ↦ ⟨sumLexFinsuppEquiv _ _ (α.val, β.val),
        isSuperExponent_iff.mpr fun x hx ↦ by
          obtain ⟨i | j, rfl⟩ := toLex.surjective x
          · rw [show toLex (Sum.inl i) = Sum.inlₗ i from rfl, sumLexFinsuppEquiv_inl]
            exact isSuperExponent_iff.mp α.property i hx
          · rw [show toLex (Sum.inr j) = Sum.inrₗ j from rfl, sumLexFinsuppEquiv_inr]
            exact isSuperExponent_iff.mp β.property j hx⟩
      invFun := fun γ ↦
        (⟨((sumLexFinsuppEquiv _ _).symm γ.val).1, isSuperExponent_iff.mpr fun i hi ↦ by
            have heq := DFunLike.congr_fun ((sumLexFinsuppEquiv _ _).apply_symm_apply γ.val)
              (Sum.inlₗ i)
            rw [sumLexFinsuppEquiv_inl] at heq
            exact heq.symm ▸ isSuperExponent_iff.mp γ.property (Sum.inlₗ i) hi⟩,
          ⟨((sumLexFinsuppEquiv _ _).symm γ.val).2, isSuperExponent_iff.mpr fun j hj ↦ by
            have heq := DFunLike.congr_fun ((sumLexFinsuppEquiv _ _).apply_symm_apply γ.val)
              (Sum.inrₗ j)
            rw [sumLexFinsuppEquiv_inr] at heq
            exact heq.symm ▸ isSuperExponent_iff.mp γ.property (Sum.inrₗ j) hj⟩)
      left_inv := fun ⟨_, _⟩ ↦ by ext <;> simp
      right_inv := fun _ ↦ Subtype.ext (by dsimp only; rw [Prod.mk.eta, Equiv.apply_symm_apply]) }
  let eTensor := (pbwN.tensorProduct pbwB).equiv pbwL expProdEquiv
  have heq : eTensor.toLinearMap = envelopingSubalgebraMulMap ℒ N B :=
    (pbwN.tensorProduct pbwB).ext fun ⟨α, β⟩ ↦ by
      have hl : eTensor.toLinearMap ((pbwN.tensorProduct pbwB) (α, β)) =
          pbwL (expProdEquiv (α, β)) := Module.Basis.equiv_apply _ _ _ _
      rw [hl, Module.Basis.tensorProduct_apply, envelopingSubalgebraMulMap_tmul,
        show (pbwN α : EnvelopingSuperalgebra K ℒ) = envelopingSubMap ℒ hN hN_br (pbwN₀ α) from rfl,
        show (pbwB β : EnvelopingSuperalgebra K ℒ) = envelopingSubMap ℒ hB hB_br (pbwB₀ β) from rfl,
        show pbwL (expProdEquiv (α, β)) = pbwMonomial K ℒ bL (sumLexFinsuppEquiv _ _ (α.val, β.val))
          from pbwUnifiedBasis_apply _ _ _ _ _,
        show pbwN₀ α = pbwMonomial K (subGrading ℒ N) bN α.val from pbwUnifiedBasis_apply _ _ _ _ _,
        show pbwB₀ β = pbwMonomial K (subGrading ℒ B) bB β.val from pbwUnifiedBasis_apply _ _ _ _ _,
        map_pbwMonomial_sub ℒ hN hN_br, map_pbwMonomial_sub ℒ hB hB_br, pbwMonomial_sumLex ℒ bL]
      simp only [hbL_inl, hbL_inr]; rfl
  exact heq ▸ eTensor.bijective

/-- **Relative Super-PBW Multiplication Equivalence**: for complementary graded Lie subalgebras
`N` and `B` of `(L, ℒ)` over `[Field K] [CharZero K]`, multiplication yields a `K`-linear
equivalence `U(N) ⊗[K] U(B) ≃ₗ[K] U(L)`. -/
noncomputable def relativePBWMulEquiv {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) :
    ↥(envelopingSubalgebra K ℒ N) ⊗[K] ↥(envelopingSubalgebra K ℒ B) ≃ₗ[K]
      EnvelopingSuperalgebra K ℒ :=
  LinearEquiv.ofBijective (envelopingSubalgebraMulMap ℒ N B)
    (envelopingSubalgebraMulMap_bijective ℒ hN hN_br hB hB_br hNB)

@[simp, grind =] theorem relativePBWMulEquiv_tmul {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) (a : ↥(envelopingSubalgebra K ℒ N))
    (b : ↥(envelopingSubalgebra K ℒ B)) :
    relativePBWMulEquiv ℒ hN hN_br hB hB_br hNB (a ⊗ₜ[K] b) =
      (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) := (rfl)

/-- `EnvelopingSuperalgebra K ℒ` is spanned as a `K`-module by `U(N) * U(B)`. -/
theorem envelopingSubalgebra_mul_eq_top {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) :
    (envelopingSubalgebra K ℒ N).toSubmodule * (envelopingSubalgebra K ℒ B).toSubmodule = ⊤ := by
  rw [eq_top_iff]; intro u _
  let e := relativePBWMulEquiv ℒ hN hN_br hB hB_br hNB
  rw [← e.apply_symm_apply u]
  induction e.symm u using TensorProduct.inductionOn with
  | tmul a b => exact Submodule.mul_mem_mul a.property b.property
  | add _ _ ha hb => rw [map_add]; exact add_mem ha hb

private noncomputable def characterAlgHom {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hB : IsGradedSubmodule ℒ B)
    (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B) (hNB : IsCompl N B) (χ : ↥B →ₗ[K] K)
    (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0)
    (hχ_br : ∀ x y : ↥B, χ ⟨bracket ℒ (x : L) (y : L), hB_br x x.property y y.property⟩ = 0) :
    ↥(envelopingSubalgebra K ℒ B) →ₐ[K] K :=
  let _ := decompositionSubGrading ℒ hB; let _ := LieSuperalgebra.subalgebra ℒ hB hB_br
  let χAlg : EnvelopingSuperalgebra K (subGrading ℒ B) →ₐ[K] K :=
    (envelopingLift K (subGrading ℒ B) (purelyEvenGrading K K) χ
      (fun {i x} hx ↦ by
        rcases eq_zero_or_eq_one i with rfl | rfl
        · exact mem_purelyEvenGrading_zero K K _
        · exact (mem_purelyEvenGrading_one_iff K K).mpr (hχ1 x hx))
      fun {i j x y} hx _ ↦ by
        change supercommutator i j (χ x) (χ y) = χ ⟨bracket ℒ x y, hB_br _ x.property _ y.property⟩
        rw [hχ_br]
        rcases eq_zero_or_eq_one i with rfl | rfl
        · rw [supercommutator_def, koszulSign_zero_left, one_smul, mul_comm, sub_self]
        · rw [hχ1 x hx, supercommutator_def, zero_mul, mul_zero, smul_zero, sub_self]).toAlgHom
  let eB : EnvelopingSuperalgebra K (subGrading ℒ B) ≃ₐ[K] ↥(envelopingSubalgebra K ℒ B) :=
    (AlgEquiv.ofInjective (envelopingSubMap ℒ hB hB_br)
      (envelopingSubMap_injective ℒ hB hB_br hN hNB.symm)).trans
      (Subalgebra.equivOfEq _ _ (envelopingSubalgebra_eq_range_map ℒ hB hB_br).symm)
  χAlg.comp eB.symm.toAlgHom

private lemma characterAlgHom_ι {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hB : IsGradedSubmodule ℒ B)
    (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B) (hNB : IsCompl N B) (χ : ↥B →ₗ[K] K)
    (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0)
    (hχ_br : ∀ x y : ↥B, χ ⟨bracket ℒ (x : L) (y : L), hB_br x x.property y y.property⟩ =
        0) (x : ↥B) :
    characterAlgHom ℒ hN hB hB_br hNB χ hχ1 hχ_br
      ⟨envelopingι K ℒ (x : L), envelopingι_mem_envelopingSubalgebra K ℒ x.property⟩ = χ x := by
  let _ := decompositionSubGrading ℒ hB; let _ := LieSuperalgebra.subalgebra ℒ hB hB_br
  set eB : EnvelopingSuperalgebra K (subGrading ℒ B) ≃ₐ[K] ↥(envelopingSubalgebra K ℒ B) :=
    (AlgEquiv.ofInjective (envelopingSubMap ℒ hB hB_br)
      (envelopingSubMap_injective ℒ hB hB_br hN hNB.symm)).trans
      (Subalgebra.equivOfEq _ _ (envelopingSubalgebra_eq_range_map ℒ hB hB_br).symm)
  have heB : eB (envelopingι K (subGrading ℒ B) x) =
      ⟨envelopingι K ℒ (x : L), envelopingι_mem_envelopingSubalgebra K ℒ x.property⟩ :=
    Subtype.ext (envelopingSubMap_ι ℒ hB hB_br x)
  rw [← heB]
  change (envelopingLift K (subGrading ℒ B) (purelyEvenGrading K K) χ _ _).toAlgHom
    (eB.symm (eB (envelopingι K (subGrading ℒ B) x))) = χ x
  rw [eB.symm_apply_apply]
  exact envelopingLift_ι K (subGrading ℒ B) (purelyEvenGrading K K) χ _ _ x

/-- **Freeness of character-induced quotients over `U(N)`**: if `L = N ⊕ B` is a direct sum of
graded Lie subalgebras over `[Field K] [CharZero K]` and `χ : ↥B →ₗ[K] K` is a Lie superalgebra
character of `B` (vanishing on `B ⊓ ℒ 1` and on `[B, B]`), then acting on `1` gives a `K`-linear
equivalence `U(N) ≃ₗ[K] U(L) ⧸ inducedCharacterLeftIdeal K ℒ B χ`. -/
noncomputable def inducedCharacterLinearEquiv {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) (χ : ↥B →ₗ[K] K) (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0)
    (hχ_br : ∀ x y : ↥B, χ ⟨bracket ℒ (x : L) (y : L), hB_br x x.property y y.property⟩ = 0) :
    ↥(envelopingSubalgebra K ℒ N) ≃ₗ[K]
      (EnvelopingSuperalgebra K ℒ ⧸ (inducedCharacterLeftIdeal K ℒ B χ).restrictScalars K) := by
  let χSub := characterAlgHom ℒ hN hB hB_br hNB χ hχ1 hχ_br
  let eMul := relativePBWMulEquiv ℒ hN hN_br hB hB_br hNB
  let ret : EnvelopingSuperalgebra K ℒ →ₗ[K] ↥(envelopingSubalgebra K ℒ N) :=
    (TensorProduct.rid K _).toLinearMap.comp
      ((TensorProduct.map LinearMap.id χSub.toLinearMap).comp eMul.symm.toLinearMap)
  have hret_mul : ∀ (a : ↥(envelopingSubalgebra K ℒ N)) (b : ↥(envelopingSubalgebra K ℒ B)),
      ret ((a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ)) = χSub b • a := by
    intro a b
    have htm : (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) =
        eMul (a ⊗ₜ[K] b) := (relativePBWMulEquiv_tmul ℒ hN hN_br hB hB_br hNB a b).symm
    rw [htm]; simp [ret]
  have hret_right : ∀ (u : EnvelopingSuperalgebra K ℒ) (b : ↥(envelopingSubalgebra K ℒ B)),
      ret (u * (b : EnvelopingSuperalgebra K ℒ)) = χSub b • ret u := by
    intro u b; rw [← eMul.apply_symm_apply u]
    induction eMul.symm u using TensorProduct.inductionOn with
    | tmul a b₀ =>
      rw [relativePBWMulEquiv_tmul, mul_assoc,
        show (b₀ : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) =
          ((b₀ * b : ↥(envelopingSubalgebra K ℒ B)) : EnvelopingSuperalgebra K ℒ) from rfl,
        hret_mul, hret_mul, map_mul, mul_comm (χSub b₀) (χSub b), mul_smul]
    | add _ _ h1 h2 => rw [map_add, add_mul, map_add, map_add, smul_add, h1, h2]
  let I := (inducedCharacterLeftIdeal K ℒ B χ).restrictScalars K
  have hker : ∀ s ∈ I, ret s = 0 := fun s hs ↦ by
    change s ∈ inducedCharacterLeftIdeal K ℒ B χ at hs
    rw [inducedCharacterLeftIdeal_def] at hs
    suffices hall : ∀ v : EnvelopingSuperalgebra K ℒ, ret (v * s) = 0 by simpa using hall 1
    induction hs using Submodule.span_induction with
    | mem _ hy =>
      obtain ⟨x, rfl⟩ := hy; intro v
      let bx : ↥(envelopingSubalgebra K ℒ B) :=
        ⟨envelopingι K ℒ (x : L) - Algebra.algebraMap K _ (χ x),
          sub_mem (envelopingι_mem_envelopingSubalgebra K ℒ x.property)
            (Subalgebra.algebraMap_mem _ (χ x))⟩
      change ret (v * (bx : EnvelopingSuperalgebra K ℒ)) = 0
      rw [hret_right]
      have hbx0 : χSub bx = 0 := by
        rw [show bx = ⟨envelopingι K ℒ
            (x : L), envelopingι_mem_envelopingSubalgebra K ℒ x.property⟩ -
            algebraMap K _ (χ x) from rfl, map_sub, characterAlgHom_ι, AlgHom.commutes]; simp
      rw [hbx0, zero_smul]
    | zero => intro _; simp
    | add _ _ _ _ h1 h2 => intro v; rw [mul_add, map_add, h1 v, h2 v, add_zero]
    | smul a _ _ ht => intro v; rw [smul_eq_mul, ← mul_assoc]; exact ht (v * a)
  have hb_cong : ∀ b : ↥(envelopingSubalgebra K ℒ B),
      (b : EnvelopingSuperalgebra K ℒ) - Algebra.algebraMap K _ (χSub b) ∈
        inducedCharacterLeftIdeal K ℒ B χ := fun ⟨b, hb⟩ ↦ by
    suffices hall : ∀ u, (hu : u ∈ envelopingSubalgebra K ℒ B) →
        u - Algebra.algebraMap K _ (χSub ⟨u, hu⟩) ∈ inducedCharacterLeftIdeal K ℒ B χ from hall b hb
    intro u hu
    have hu' : u ∈ Algebra.adjoin K (envelopingι K ℒ '' (B : Set L)) := by
      rwa [← envelopingSubalgebra_def]
    induction hu' using Algebra.adjoin_induction with
    | mem _ hy =>
      obtain ⟨x, hx, rfl⟩ := hy
      rw [show χSub ⟨envelopingι K ℒ x, envelopingι_mem_envelopingSubalgebra K ℒ hx⟩ = χ ⟨x, hx⟩
        from characterAlgHom_ι ℒ hN hB hB_br hNB χ hχ1 hχ_br ⟨x, hx⟩]
      exact envelopingι_sub_algebraMap_mem_inducedCharacterLeftIdeal K ℒ B χ ⟨x, hx⟩
    | algebraMap r =>
      have halg : χSub ⟨Algebra.algebraMap K _ r, Subalgebra.algebraMap_mem _ r⟩ = r := by
        change χSub (algebraMap K _ r) = r; rw [AlgHom.commutes]; rfl
      rw [halg, sub_self]; exact zero_mem _
    | add x y hx hy ihx ihy =>
      have hx' : x ∈ envelopingSubalgebra K ℒ B := by rwa [envelopingSubalgebra_def]
      have hy' : y ∈ envelopingSubalgebra K ℒ B := by rwa [envelopingSubalgebra_def]
      rw [show χSub ⟨x + y, add_mem hx' hy'⟩ = χSub ⟨x, hx'⟩ + χSub ⟨y, hy'⟩ from
        map_add χSub ⟨x, hx'⟩ ⟨y, hy'⟩, map_add,
        show (x + y) -
            (Algebra.algebraMap K _ (χSub ⟨x, hx'⟩) + Algebra.algebraMap K _ (χSub ⟨y, hy'⟩)) =
          (x - Algebra.algebraMap K _ (χSub ⟨x, hx'⟩)) +
            (y - Algebra.algebraMap K _ (χSub ⟨y, hy'⟩)) by abel]
      exact add_mem (ihx hx') (ihy hy')
    | mul x y hx hy ihx ihy =>
      have hx' : x ∈ envelopingSubalgebra K ℒ B := by rwa [envelopingSubalgebra_def]
      have hy' : y ∈ envelopingSubalgebra K ℒ B := by rwa [envelopingSubalgebra_def]
      rw [show χSub ⟨x * y, mul_mem hx' hy'⟩ = χSub ⟨x, hx'⟩ * χSub ⟨y, hy'⟩ from
        map_mul χSub ⟨x, hx'⟩ ⟨y, hy'⟩, map_mul,
        show x * y -
            Algebra.algebraMap K _ (χSub ⟨x, hx'⟩) * Algebra.algebraMap K _ (χSub ⟨y, hy'⟩) =
          x * (y - Algebra.algebraMap K _ (χSub ⟨y, hy'⟩)) +
            Algebra.algebraMap K _ (χSub ⟨y, hy'⟩) *
              (x - Algebra.algebraMap K _ (χSub ⟨x, hx'⟩)) by
          rw [mul_sub, Algebra.commutes (χSub ⟨y, hy'⟩) (x - _), sub_mul]; abel]
      exact add_mem (Submodule.smul_mem _ x (ihy hy')) (Submodule.smul_mem _ _ (ihx hx'))
  let fwd : ↥(envelopingSubalgebra K ℒ N) →ₗ[K] (EnvelopingSuperalgebra K ℒ ⧸ I) :=
    I.mkQ.comp (envelopingSubalgebra K ℒ N).toSubmodule.subtype
  let inv : (EnvelopingSuperalgebra K ℒ ⧸ I) →ₗ[K] ↥(envelopingSubalgebra K ℒ N) :=
    I.liftQ ret hker
  exact LinearEquiv.ofLinearMap fwd inv
    (LinearMap.ext fun q ↦ by
      obtain ⟨u, rfl⟩ := Submodule.Quotient.mk_surjective I q
      change fwd (ret u) = I.mkQ u; rw [← eMul.apply_symm_apply u]
      induction eMul.symm u using TensorProduct.inductionOn with
      | tmul a b =>
        rw [relativePBWMulEquiv_tmul, hret_mul]
        change I.mkQ ((χSub b • a : ↥(envelopingSubalgebra K ℒ N)) : EnvelopingSuperalgebra K ℒ) =
          I.mkQ ((a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ))
        rw [show ((χSub b • a : ↥(envelopingSubalgebra K ℒ N)) : EnvelopingSuperalgebra K ℒ) =
          χSub b • (a : EnvelopingSuperalgebra K ℒ) from rfl]; symm
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq (p := I)]
        change (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) -
          χSub b • (a : EnvelopingSuperalgebra K ℒ) ∈ inducedCharacterLeftIdeal K ℒ B χ
        rw [show (a : EnvelopingSuperalgebra K ℒ) * (b : EnvelopingSuperalgebra K ℒ) -
              χSub b • (a : EnvelopingSuperalgebra K ℒ) =
            (a : EnvelopingSuperalgebra K ℒ) *
              ((b : EnvelopingSuperalgebra K ℒ) - Algebra.algebraMap K _ (χSub b)) by
          rw [mul_sub, ← Algebra.commutes (χSub b), Algebra.algebraMap_eq_smul_one,
            smul_mul_assoc, one_mul]]
        exact Submodule.smul_mem _ _ (hb_cong b)
      | add _ _ h1 h2 => simp only [map_add, h1, h2])
    (LinearMap.ext fun a ↦ Subtype.ext <| by
      change (ret (a : EnvelopingSuperalgebra K ℒ) : EnvelopingSuperalgebra K ℒ) = _
      have ha1 : (a : EnvelopingSuperalgebra K ℒ) =
          (a : EnvelopingSuperalgebra K ℒ) * ((1 : ↥(envelopingSubalgebra K ℒ B)) : _) := by simp
      conv_lhs => rw [ha1]
      rw [hret_mul, map_one, one_smul]
      rfl)

@[simp, grind =] theorem inducedCharacterLinearEquiv_apply {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) (χ : ↥B →ₗ[K] K) (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0)
    (hχ_br : ∀ x y : ↥B, χ ⟨bracket ℒ (x : L) (y : L), hB_br x x.property y y.property⟩ = 0)
    (a : ↥(envelopingSubalgebra K ℒ N)) :
    inducedCharacterLinearEquiv ℒ hN hN_br hB hB_br hNB χ hχ1 hχ_br a =
      ((inducedCharacterLeftIdeal K ℒ B χ).restrictScalars K).mkQ
        (a : EnvelopingSuperalgebra K ℒ) :=
  (rfl)

/-- For complementary graded Lie subalgebras `L = N ⊕ B` over `[Field K] [CharZero K]` and any
Lie superalgebra character `χ` of `B`, `inducedCharacterLeftIdeal K ℒ B χ` is proper. -/
theorem inducedCharacterLeftIdeal_ne_top {N B : Submodule K L}
    (hN : IsGradedSubmodule ℒ N) (hN_br : ∀ x ∈ N, ∀ y ∈ N, bracket ℒ x y ∈ N)
    (hB : IsGradedSubmodule ℒ B) (hB_br : ∀ x ∈ B, ∀ y ∈ B, bracket ℒ x y ∈ B)
    (hNB : IsCompl N B) (χ : ↥B →ₗ[K] K) (hχ1 : ∀ x : ↥B, (x : L) ∈ ℒ 1 → χ x = 0)
    (hχ_br : ∀ x y : ↥B, χ ⟨bracket ℒ (x : L) (y : L), hB_br x x.property y y.property⟩ = 0) :
    inducedCharacterLeftIdeal K ℒ B χ ≠ ⊤ := fun htop ↦ by
  let e := inducedCharacterLinearEquiv ℒ hN hN_br hB hB_br hNB χ hχ1 hχ_br
  have h1 : e 1 = 0 := by
    rw [inducedCharacterLinearEquiv_apply, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    change (1 : EnvelopingSuperalgebra K ℒ) ∈ inducedCharacterLeftIdeal K ℒ B χ
    rw [htop]; exact Submodule.mem_top
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex K ↥(ℒ 0)) :=
    IsWellOrder.linearOrder WellOrderingRel
  let _ : LinearOrder (Module.Basis.ofVectorSpaceIndex K ↥(ℒ 1)) :=
    IsWellOrder.linearOrder WellOrderingRel
  have hne := (pbwBasis ℒ (Module.Basis.ofVectorSpace K _)
    (Module.Basis.ofVectorSpace K _)).ne_zero (0, ∅)
  rw [pbwBasis_apply, pbwSuperMonomial_zero] at hne
  exact hne (congrArg Subtype.val (e.map_eq_zero_iff.mp h1))

end RelativeBasis

end RelativePBW

/-! ### Concrete nontrivial witness: the odd Heisenberg Lie superalgebra `H(0|1)` -/

section OddHeisenbergWitness

/-- The `(1|1)`-dimensional odd Heisenberg Lie superalgebra `H(0|1) = K c ⊕ K θ` on `K × K`
graded by `prodGrading K K K`, with central even generator `c = (1, 0)` and odd generator
`θ = (0, 1)` satisfying `[θ, θ] = c`. -/
@[instance_reducible] def oddHeisenberg (K : Type*) [CommRing K] :
    LieSuperalgebra K (prodGrading K K K) where
  bracket := LinearMap.mk₂ K (fun x y ↦ (x.2 * y.2, 0))
    (fun _ _ _ ↦ by ext <;> simp [add_mul]) (fun _ _ _ ↦ by ext <;> simp [mul_assoc])
    (fun _ _ _ ↦ by ext <;> simp [mul_add]) (fun _ _ _ ↦ by ext <;> simp [mul_left_comm])
  bracket_mem_grading {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · simp [add_zero]
    · simp only [zero_add, mem_prodGrading_one_iff, LinearMap.mk₂_apply]
      rw [mem_prodGrading_zero_iff] at hx; simp [hx]
    · simp only [add_zero, mem_prodGrading_one_iff, LinearMap.mk₂_apply]
      rw [mem_prodGrading_zero_iff] at hy; simp [hy]
    · rw [show (1 : ZMod 2) + 1 = 0 by decide]; simp
  bracket_skew {i j x y} hx hy := by
    rcases eq_zero_or_eq_one i with rfl | rfl <;> rcases eq_zero_or_eq_one j with rfl | rfl
    · rw [mem_prodGrading_zero_iff] at hx hy; ext <;> simp [hx, hy]
    · rw [mem_prodGrading_zero_iff] at hx; ext <;> simp [hx]
    · rw [mem_prodGrading_zero_iff] at hy; ext <;> simp [hy]
    · ext <;> simp [mul_comm]
  bracket_jacobi {_ _ _ _} _ _ _ := by ext <;> simp

/-- In `U(H(0|1))` over `[Field K] [CharZero K]`, `ι(θ) ≠ 0`, `ι(c) ≠ 0`, and
`ι(θ) * ι(θ) = (1/2) • ι(c)`. -/
theorem oddHeisenberg_theta_sq (K : Type*) [Field K] [CharZero K] :
    let _ : LieSuperalgebra K (prodGrading K K K) := oddHeisenberg K
    envelopingι K (prodGrading K K K) (0, 1) ≠ 0 ∧
      envelopingι K (prodGrading K K K) (1, 0) ≠ 0 ∧
      envelopingι K (prodGrading K K K) (0, 1) * envelopingι K (prodGrading K K K) (0, 1) =
        (2 : K)⁻¹ • envelopingι K (prodGrading K K K) (1, 0) := by
  let _ : LieSuperalgebra K (prodGrading K K K) := oddHeisenberg K
  refine ⟨fun h0 ↦ one_ne_zero (congrArg Prod.snd
      (envelopingι_injective (prodGrading K K K) (h0.trans (map_zero _).symm))),
    fun h0 ↦ one_ne_zero (congrArg Prod.fst
      (envelopingι_injective (prodGrading K K K) (h0.trans (map_zero _).symm))), ?_⟩
  have hr := envelopingι_supercommutator K (prodGrading K K K)
    (show ((0 : K), (1 : K)) ∈ prodGrading K K K 1 by simp)
    (show ((0 : K), (1 : K)) ∈ prodGrading K K K 1 by simp)
  rw [koszulSign_one_one, Units.neg_smul, one_smul, sub_neg_eq_add, ← two_smul K,
    show bracket (prodGrading K K K) ((0 : K), (1 : K)) ((0 : K), (1 : K)) = (1, 0) by
      change ((1 : K) * 1, (0 : K)) = (1, 0); simp] at hr
  rw [← inv_smul_smul₀ (by norm_num : (2 : K) ≠ 0)
    (envelopingι K (prodGrading K K K) (0, 1) * envelopingι K (prodGrading K K K) (0, 1)), hr]

end OddHeisenbergWitness

end LieSuperalgebra
