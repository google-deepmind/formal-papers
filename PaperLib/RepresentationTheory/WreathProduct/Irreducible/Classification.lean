module

public import PaperLib.RepresentationTheory.WreathProduct.Irreducible.CharacterFormula
public import PaperLib.RepresentationTheory.WreathProduct.Irreducible.Parabolic
public import PaperLib.RepresentationTheory.WreathProduct.RibbonTableau
public import TauCeti.RepresentationTheory.CharacterTable.Completeness

import Mathlib.RingTheory.SimpleRing.Matrix
import TauCeti.RepresentationTheory.Induction.FrobeniusReciprocity
import TauCeti.RepresentationTheory.Symmetric.Specht.Extremes

/-!
# Specht–Kerber Irreducible Complex Representations of Finite Wreath Products

For a finite group `G` and a complete irredundant family `E : Fin r → FDRep ℂ G` of simple
finite-dimensional complex representations of `G`, the irreducible complex representations of the
wreath product `TauCeti.WreathProduct G (Fin n) = (Fin n → G) ⋊ Equiv.Perm (Fin n)` are indexed by
`r`-multipartitions `lam : MultiPartition r` of total size `MultiPartition.size lam = n`.

This module re-exports the Young parabolic and character-formula infrastructure from
`PaperLib.RepresentationTheory.WreathProduct.Irreducible.Parabolic` and
`PaperLib.RepresentationTheory.WreathProduct.Irreducible.CharacterFormula`, and establishes:

1. **Specht–Kerber character orthonormality**:
   `RepresentationTheory.WreathProduct.characterPairing_spechtKerberFDRepOfSize`.
2. **Simplicity and pairwise distinctness**:
   `RepresentationTheory.WreathProduct.simple_spechtKerberFDRep`,
   `RepresentationTheory.WreathProduct.simple_spechtKerberFDRepOfSize`, and
   `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_iso_iff`.
3. **Exhaustive classification**:
   the canonical bijection
   `RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ` and unique
   isomorphism theorem
   `RepresentationTheory.WreathProduct.existsUnique_nonempty_iso_spechtKerberFDRepOfSize`.
4. **Domain-authentic witness on `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`**:
   explicit non-isomorphic simple representations of dimensions `1` and `2` indexed by `((2), ⊥)`
   and `((1), (1))`.

## Main declarations

* `RepresentationTheory.WreathProduct.characterPairing_spechtKerberFDRepOfSize`:
  Kronecker orthonormality of Specht–Kerber characters.
* `RepresentationTheory.WreathProduct.simple_spechtKerberFDRep`,
  `RepresentationTheory.WreathProduct.simple_spechtKerberFDRepOfSize`,
  `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_iso_iff`:
  simplicity and pairwise distinctness of Specht–Kerber representations.
* `RepresentationTheory.WreathProduct.conjClassesEquivMultiPartition`,
  `RepresentationTheory.WreathProduct.spechtKerberFDRepClass_bijective`,
  `RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ`,
  `RepresentationTheory.WreathProduct.existsUnique_nonempty_iso_spechtKerberFDRepOfSize`:
  exhaustive classification of irreducible complex representations of
  `TauCeti.WreathProduct G (Fin n)`.
* `RepresentationTheory.WreathProduct.hyperoctahedralTwoPartWitness`:
  non-isomorphic simple modules of dimensions `1` and `2` in
  `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace RepresentationTheory.WreathProduct

section Orthogonality

private def finCastOfEq {m n : ℕ} (h : m = n) (k : Fin m) : Fin n :=
  ⟨k.val, h ▸ k.isLt⟩

private instance instFiniteSemidirectProduct {N G : Type*} [Group N] [Group G]
    {φ : G →* MulAut N} [Finite N] [Finite G] : Finite (N ⋊[φ] G) :=
  Finite.of_equiv (N × G)
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ ⟨x.left, x.right⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }

private noncomputable instance instInvertibleCardComplex (H : Type*) [Group H] [Finite H] :
    Invertible (Nat.card H : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private lemma specht_finCongr_self {m₁ m₂ : ℕ} (hc : m₁ = m₂)
    (μ₁ : m₁.Partition) (μ₂ : m₂.Partition)
    (heq : (Equiv.cast (congrArg Nat.Partition hc) μ₁) = μ₂) :
    (Nat.card (Equiv.Perm (Fin m₁)) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m₁),
        (TauCeti.spechtModuleℂ μ₁).character τ *
        (TauCeti.spechtModuleℂ μ₂).character ((Equiv.permCongrHom (finCongr hc) τ)⁻¹) = 1 := by
  subst hc
  simp only [Equiv.cast_refl, Equiv.refl_apply] at heq
  subst heq
  have htau (τ : Equiv.Perm (Fin m₁)) :
      Equiv.permCongrHom (finCongr (rfl : m₁ = m₁)) τ = τ :=
    Equiv.ext fun _ ↦ rfl
  simp_rw [htau]
  have hcp : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ₁))
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ₁)) =
      (Nat.card (Equiv.Perm (Fin m₁)) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m₁),
          (TauCeti.spechtModuleℂ μ₁).character τ *
          (TauCeti.spechtModuleℂ μ₁).character τ⁻¹ := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    simp only [TauCeti.ClassFunction.ofFDRep_apply]
  rw [← hcp]
  exact TauCeti.ClassFunction.characterPairing_ofFDRep_self _

private lemma specht_finCongr_orth {m₁ m₂ : ℕ} (hc : m₁ = m₂)
    (μ₁ : m₁.Partition) (μ₂ : m₂.Partition)
    (hne : (Equiv.cast (congrArg Nat.Partition hc) μ₁) ≠ μ₂) :
    (Nat.card (Equiv.Perm (Fin m₁)) : ℂ)⁻¹ *
      ∑ τ : Equiv.Perm (Fin m₁),
        (TauCeti.spechtModuleℂ μ₁).character τ *
        (TauCeti.spechtModuleℂ μ₂).character ((Equiv.permCongrHom (finCongr hc) τ)⁻¹) = 0 := by
  subst hc
  simp only [Equiv.cast_refl, Equiv.refl_apply] at hne
  have htau (τ : Equiv.Perm (Fin m₁)) :
      Equiv.permCongrHom (finCongr (rfl : m₁ = m₁)) τ = τ :=
    Equiv.ext fun _ ↦ rfl
  simp_rw [htau]
  have hcp : TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ₁))
      (TauCeti.ClassFunction.ofFDRep (TauCeti.spechtModuleℂ μ₂)) =
      (Nat.card (Equiv.Perm (Fin m₁)) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin m₁),
          (TauCeti.spechtModuleℂ μ₁).character τ *
          (TauCeti.spechtModuleℂ μ₂).character τ⁻¹ := by
    rw [TauCeti.ClassFunction.characterPairing_apply]
    simp only [TauCeti.ClassFunction.ofFDRep_apply]
  rw [← hcp]
  refine TauCeti.ClassFunction.characterPairing_ofFDRep_eq_zero _ _ ?_
  rw [← not_nonempty_iff, TauCeti.spechtModuleℂ_iso_iff]
  exact hne

private lemma specht_block_orthogonality {r n : ℕ}
    (lam mu : {lam : MultiPartition r // MultiPartition.size lam = n})
    [Fintype (sizedYoungPermSubgroup lam)]
    (hlbl_eq : sizedBlockLabel lam = sizedBlockLabel mu) :
    let hsub_eq : sizedYoungPermSubgroup lam = sizedYoungPermSubgroup mu := by
      ext τ; simp only [mem_sizedYoungPermSubgroup_iff, hlbl_eq]
    ((Nat.card (sizedYoungPermSubgroup lam) : ℂ))⁻¹ *
      ∑ σ : sizedYoungPermSubgroup lam,
        spechtProdChar lam σ * spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
          (hsub_eq ▸ σ.property)⟩ =
      if lam = mu then 1 else 0 := by
  classical
  intro hsub_eq
  have hcard_j (j : Fin r) : (lam.val j).card = (mu.val j).card := by
    rw [← card_blockLabel_fiber lam j, ← card_blockLabel_fiber mu j, hlbl_eq]
  let ePerm := sizedYoungPermMulEquiv lam
  have hperm_match (φ : ∀ j : Fin r, Equiv.Perm (Fin (lam.val j).card)) (j : Fin r) :
      sizedYoungPermMulEquiv mu ⟨(ePerm.symm φ).val⁻¹,
        (sizedYoungPermSubgroup mu).inv_mem (hsub_eq ▸ (ePerm.symm φ).property)⟩ j =
        (Equiv.permCongrHom (finCongr (hcard_j j)) (φ j))⁻¹ := by
    have hmem_mu : (ePerm.symm φ).val ∈ sizedYoungPermSubgroup mu := by
      rw [← hsub_eq]
      exact (ePerm.symm φ).property
    have hinv_sub : (⟨(ePerm.symm φ).val⁻¹,
        (sizedYoungPermSubgroup mu).inv_mem (hsub_eq ▸ (ePerm.symm φ).property)⟩ :
        sizedYoungPermSubgroup mu) = (⟨(ePerm.symm φ).val, hmem_mu⟩)⁻¹ := rfl
    rw [hinv_sub, map_inv, Pi.inv_apply, inv_inj]
    refine Equiv.ext fun k ↦ ?_
    have hmu_act : (finCongr mu.property) (blockSigmaEquiv mu.val
        ⟨j, sizedYoungPermMulEquiv mu ⟨(ePerm.symm φ).val, hmem_mu⟩ j k⟩) =
        (ePerm.symm φ).val ((finCongr mu.property) (blockSigmaEquiv mu.val ⟨j, k⟩)) :=
      blockSigmaEquiv_sizedYoungPermMulEquiv mu ⟨(ePerm.symm φ).val, hmem_mu⟩ j k
    have h1 := congrFun (ePerm.apply_symm_apply φ) j
    have h1k := congrArg (fun τ : Equiv.Perm (Fin (lam.val j).card) ↦
      τ (finCongr (hcard_j j).symm k)) h1
    have hlam_act : (ePerm.symm φ).val
        ((finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, finCongr (hcard_j j).symm k⟩)) =
        (finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, φ j (finCongr
            (hcard_j j).symm k)⟩) := by
      have h2 := blockSigmaEquiv_sizedYoungPermMulEquiv lam (ePerm.symm φ) j
        (finCongr (hcard_j j).symm k)
      change (finCongr lam.property) (blockSigmaEquiv lam.val
          ⟨j, ePerm (ePerm.symm φ) j (finCongr (hcard_j j).symm k)⟩) = _ at h2
      rw [← h2, h1k]
    have hpt : (finCongr mu.property) (blockSigmaEquiv mu.val ⟨j, k⟩) =
        (finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, finCongr (hcard_j j).symm k⟩) := by
      apply Fin.ext
      have h_a : ((finCongr mu.property) (blockSigmaEquiv mu.val ⟨j, k⟩)).val =
          (∑ i : Fin j.val, (mu.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) + k.val := by
        rw [finCongr_apply, Fin.val_cast, blockSigmaEquiv_def]
        exact finSigmaFinEquiv_apply (⟨j, k⟩ : Σ i : Fin r, Fin (mu.val i).card)
      have h_b : ((finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, finCongr
          (hcard_j j).symm k⟩)).val =
          (∑ i : Fin j.val, (lam.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) + k.val := by
        rw [finCongr_apply, Fin.val_cast, blockSigmaEquiv_def]
        exact (finSigmaFinEquiv_apply
          (⟨j, finCongr (hcard_j j).symm k⟩ : Σ i : Fin r, Fin (lam.val i).card)).trans
          (by rw [finCongr_apply, Fin.val_cast])
      have hsum : (∑ i : Fin j.val, (mu.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) =
          ∑ i : Fin j.val, (lam.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card :=
        Finset.sum_congr rfl fun i _ ↦ (hcard_j _).symm
      omega
    have hval := congrArg Fin.val (hmu_act.trans ((congrArg (ePerm.symm φ).val hpt).trans hlam_act))
    have h1_val :
        ((finCongr mu.property) (blockSigmaEquiv mu.val
          ⟨j, sizedYoungPermMulEquiv mu ⟨(ePerm.symm φ).val, hmem_mu⟩ j k⟩)).val =
        (∑ i : Fin j.val, (mu.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) +
          (sizedYoungPermMulEquiv mu ⟨(ePerm.symm φ).val, hmem_mu⟩ j k).val := by
      rw [finCongr_apply, Fin.val_cast, blockSigmaEquiv_def]
      exact finSigmaFinEquiv_apply (⟨j, _⟩ : Σ i : Fin r, Fin (mu.val i).card)
    have h2_val :
        ((finCongr lam.property) (blockSigmaEquiv lam.val ⟨j, φ j (finCongr
            (hcard_j j).symm k)⟩)).val =
        (∑ i : Fin j.val, (lam.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) +
          (φ j (finCongr (hcard_j j).symm k)).val := by
      rw [finCongr_apply, Fin.val_cast, blockSigmaEquiv_def]
      exact finSigmaFinEquiv_apply (⟨j, _⟩ : Σ i : Fin r, Fin (lam.val i).card)
    have h3_val :
        (Equiv.permCongrHom (finCongr (hcard_j j)) (φ j) k).val =
        (φ j (finCongr (hcard_j j).symm k)).val := rfl
    have hsum : (∑ i : Fin j.val, (mu.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card) =
        ∑ i : Fin j.val, (lam.val (Fin.castLE (Nat.le_of_lt j.isLt) i)).card :=
      Finset.sum_congr rfl fun i _ ↦ (hcard_j _).symm
    apply Fin.ext
    omega
  have hrew_φ (φ : ∀ j : Fin r, Equiv.Perm (Fin (lam.val j).card)) :
      spechtProdChar lam (ePerm.symm φ) *
        spechtProdChar mu ⟨(ePerm.symm φ).val⁻¹,
          (sizedYoungPermSubgroup mu).inv_mem (hsub_eq ▸ (ePerm.symm φ).property)⟩ =
      ∏ j : Fin r,
        (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character (φ j) *
        (TauCeti.spechtModuleℂ (TauCeti.shapePartition (mu.val j))).character
          ((Equiv.permCongrHom (finCongr (hcard_j j)) (φ j))⁻¹) := by
    simp only [spechtProdChar_def, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [congrFun (ePerm.apply_symm_apply φ) j, hperm_match φ j]
  have hsum_eq :
      (∑ σ : sizedYoungPermSubgroup lam,
        spechtProdChar lam σ * spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
          (hsub_eq ▸ σ.property)⟩) =
      ∑ φ : ∀ j : Fin r, Equiv.Perm (Fin (lam.val j).card),
        ∏ j : Fin r,
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character (φ j) *
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition (mu.val j))).character
            ((Equiv.permCongrHom (finCongr (hcard_j j)) (φ j))⁻¹) := by
    rw [← Equiv.sum_comp ePerm.symm.toEquiv]
    exact Finset.sum_congr rfl fun φ _ ↦ hrew_φ φ
  rw [hsum_eq, ← Fintype.prod_sum (fun j (τ : Equiv.Perm (Fin (lam.val j).card)) ↦
    (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character τ *
      (TauCeti.spechtModuleℂ (TauCeti.shapePartition (mu.val j))).character
        ((Equiv.permCongrHom (finCongr (hcard_j j)) τ)⁻¹))]
  have hcard_perm :
      (Nat.card (sizedYoungPermSubgroup lam) : ℂ) =
        ∏ j : Fin r, (Nat.card (Equiv.Perm (Fin (lam.val j).card)) : ℂ) := by
    rw [Nat.card_congr ePerm.toEquiv, Nat.card_pi, Nat.cast_prod]
  rw [hcard_perm, ← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  have hspecht_j (j : Fin r) :
      (Nat.card (Equiv.Perm (Fin (lam.val j).card)) : ℂ)⁻¹ *
        ∑ τ : Equiv.Perm (Fin (lam.val j).card),
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))).character τ *
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition (mu.val j))).character
            ((Equiv.permCongrHom (finCongr (hcard_j j)) τ)⁻¹) =
        if lam.val j = mu.val j then 1 else 0 := by
    by_cases hj : lam.val j = mu.val j
    · rw [ite_eq_left hj]
      refine specht_finCongr_self (hcard_j j) _ _ ?_
      apply Nat.Partition.ext
      rw [TauCeti.parts_equivCast (hcard_j j), TauCeti.shapePartition_parts,
        TauCeti.shapePartition_parts, hj]
    · rw [ite_eq_right hj]
      refine specht_finCongr_orth (hcard_j j) _ _ fun hpart ↦ hj ?_
      apply YoungDiagram.equivListRowLens.injective
      ext1
      have hp := congrArg Nat.Partition.parts hpart
      rw [TauCeti.parts_equivCast (hcard_j j), TauCeti.shapePartition_parts,
        TauCeti.shapePartition_parts] at hp
      rw [YoungDiagram.equivListRowLens_apply_coe, YoungDiagram.equivListRowLens_apply_coe,
        ← YoungDiagram.sort_coe_rowLens, hp, YoungDiagram.sort_coe_rowLens]
  simp_rw [hspecht_j]
  by_cases hlam_mu : lam = mu
  · subst hlam_mu
    simp
  · rw [ite_eq_right hlam_mu]
    have hne_val : lam.val ≠ mu.val := fun h ↦ hlam_mu (Subtype.ext h)
    obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hne_val
    exact Finset.prod_eq_zero (Finset.mem_univ j₀) (ite_eq_right hj₀)

/-- **Character orthonormality of Specht–Kerber representations**
: for a family `E: Fin r → FDRep ℂ G` of
pairwise non-isomorphic simple representations of a finite group `G`, the Specht–Kerber characters
on `TauCeti.WreathProduct G (Fin n)` are Kronecker orthonormal. -/
theorem characterPairing_spechtKerberFDRepOfSize {G : Type*} [Group G] [Finite G] {r n : ℕ}
    {instFintype : Fintype (TauCeti.WreathProduct G (Fin n))}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam mu : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    TauCeti.ClassFunction.characterPairing
      (TauCeti.ClassFunction.ofCharacter (spechtKerberFDRepOfSize E n lam).ρ)
      (TauCeti.ClassFunction.ofCharacter (spechtKerberFDRepOfSize E n mu).ρ) =
      if lam = mu then 1 else 0 := by
  classical
  let _ := instFintype
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (sizedYoungParabolic G lam) := Subtype.fintype (· ∈ sizedYoungParabolic G lam)
  let _ : Fintype (sizedYoungParabolic G mu) := Subtype.fintype (· ∈ sizedYoungParabolic G mu)
  let _ : Fintype (sizedYoungPermSubgroup lam) := Subtype.fintype (· ∈ sizedYoungPermSubgroup lam)
  let _ : Fintype (sizedYoungPermSubgroup mu) := Subtype.fintype (· ∈ sizedYoungPermSubgroup mu)
  have hpair :
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofCharacter (spechtKerberFDRepOfSize E n lam).ρ)
        (TauCeti.ClassFunction.ofCharacter (spechtKerberFDRepOfSize E n mu).ρ) =
      TauCeti.ClassFunction.characterPairing
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep (sizedParabolicFDRep E lam)))
        (TauCeti.ClassFunction.ofFDRep (TauCeti.indFDRep (sizedParabolicFDRep E mu))) := by
    rw [TauCeti.ClassFunction.characterPairing_apply, TauCeti.ClassFunction.characterPairing_apply]
    simp only [TauCeti.ClassFunction.ofCharacter_apply, TauCeti.ClassFunction.ofFDRep_apply,
      FDRep.character_ρ, character_spechtKerberFDRepOfSize_eq_ind]
  rw [hpair, TauCeti.characterPairing_indFDRep (IsUnit.mk0 _ (Invertible.ne_zero _)),
    TauCeti.ClassFunction.characterPairing_apply]
  simp only [TauCeti.ClassFunction.ofFDRep_apply, Subgroup.resFDRep, FDRep.character_actionRes,
    Subgroup.coe_subtype, Subgroup.coe_inv]
  have hind_char (a : sizedYoungParabolic G lam) :
      (TauCeti.indFDRep (sizedParabolicFDRep E mu)).character (a.val⁻¹) =
        (Nat.card (sizedYoungParabolic G mu) : ℂ)⁻¹ *
          ∑ x : TauCeti.WreathProduct G (Fin n),
            if hx : x⁻¹ * a.val * x ∈ sizedYoungParabolic G mu then
              (sizedParabolicFDRep E mu).character (⟨x⁻¹ * a.val * x, hx⟩⁻¹)
            else 0 := by
    rw [TauCeti.character_ind (IsUnit.mk0 _ (Invertible.ne_zero _))]
    congr 1
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    have heq : x⁻¹ * a.val⁻¹ * x = (x⁻¹ * a.val * x)⁻¹ := by group
    by_cases hx : x⁻¹ * a.val * x ∈ sizedYoungParabolic G mu
    · have hx' : x⁻¹ * a.val⁻¹ * x ∈ sizedYoungParabolic G mu := by
        rw [heq]; exact (sizedYoungParabolic G mu).inv_mem hx
      rw [dite_eq_left hx', dite_eq_left hx]
      congr 1
      exact Subtype.ext heq
    · have hx' : x⁻¹ * a.val⁻¹ * x ∉ sizedYoungParabolic G mu := by
        rw [heq]; exact fun h ↦ hx (by simpa using (sizedYoungParabolic G mu).inv_mem h)
      rw [dite_eq_right hx', dite_eq_right hx]
  simp_rw [hind_char]
  let eA : ((Fin n → G) × sizedYoungPermSubgroup lam) ≃ sizedYoungParabolic G lam :=
    { toFun := fun p ↦ ⟨⟨p.1, p.2.val⟩,
        (mem_sizedYoungParabolic_iff lam ⟨p.1, p.2.val⟩).mpr p.2.property⟩
      invFun := fun π ↦ ⟨π.val.left, ⟨π.val.right,
          (mem_sizedYoungParabolic_iff lam π.val).mp π.property⟩⟩
      left_inv := fun ⟨_, ⟨_, _⟩⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl }
  let eX : ((Fin n → G) × Equiv.Perm (Fin n)) ≃ TauCeti.WreathProduct G (Fin n) :=
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ ⟨x.left, x.right⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }
  rw [← Equiv.sum_comp eA, Fintype.sum_prod_type]
  simp_rw [← Equiv.sum_comp eX, Fintype.sum_prod_type]
  have hmem_iff (f h : Fin n → G) (σ : sizedYoungPermSubgroup lam) (w : Equiv.Perm (Fin n)) :
      (eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w) ∈ sizedYoungParabolic G mu ↔
        w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu := by
    rw [mem_sizedYoungParabolic_iff]
    have hr : ((eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w)).right = w⁻¹ * σ.val * w := by
      simp [eX, eA, mul_assoc]
    rw [hr]
  have hterm_indep_h (f h : Fin n → G) (σ : sizedYoungPermSubgroup lam) (w : Equiv.Perm (Fin n))
      (hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu) :
      (sizedParabolicFDRep E mu).character
        (⟨(eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w), (hmem_iff f h σ w).mpr hw⟩⁻¹) =
      spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
        star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val) := by
    let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n)) :=
      Fintype.ofFinite _
    let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers (w⁻¹ * σ.val * w)) (Fin n)) :=
      Fintype.ofFinite _
    let π := (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
    let g := (eX (h, w))⁻¹
    have hconj_eq : (eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w) = g * π * g⁻¹ := by
      simp [g, π, eX, eA]
    have hconj_right : (g * π * g⁻¹).right = w⁻¹ * σ.val * w := by
      simp [g, π, eX, mul_assoc]
    have hsub_eq : (⟨(eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w), (hmem_iff f h σ w).mpr hw⟩ :
        sizedYoungParabolic G mu) =
        ⟨⟨(g * π * g⁻¹).left, w⁻¹ * σ.val * w⟩,
          (mem_sizedYoungParabolic_iff mu ⟨(g * π * g⁻¹).left, w⁻¹ * σ.val * w⟩).mpr hw⟩ := by
      apply Subtype.ext
      apply SemidirectProduct.ext
      · exact congrArg SemidirectProduct.left hconj_eq
      · exact hconj_right
    rw [hsub_eq,
      ← FDRep.conj_char (sizedParabolicFDRep E mu)
        (⟨⟨(g * π * g⁻¹).left, w⁻¹ * σ.val * w⟩,
          (mem_sizedYoungParabolic_iff mu ⟨(g * π * g⁻¹).left, w⁻¹ * σ.val * w⟩).mpr hw⟩ :
          sizedYoungParabolic G mu),
      character_sizedParabolicFDRep E mu (g * π * g⁻¹).left ⟨w⁻¹ * σ.val * w, hw⟩,
      map_mul]
    congr 1
    · simp only [spechtProdChar_def, map_prod]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [FDRep.conj_char]
      have hinv_mu :
          (⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ :
            sizedYoungPermSubgroup mu) = (⟨w⁻¹ * σ.val * w, hw⟩ : sizedYoungPermSubgroup mu)⁻¹ :=
        rfl
      rw [hinv_mu, map_inv, Pi.inv_apply]
    · simp only [orbitProdChar_def]
      rw [map_prod, star_prod]
      have hπ_right : π.right = σ.val := rfl
      have hgp_right : (g * π * g⁻¹).right = w⁻¹ * σ.val * w := hconj_right
      let eOrb : MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n) ≃
          MulAction.orbitRel.Quotient (Subgroup.zpowers (w⁻¹ * σ.val * w)) (Fin n) :=
        (Equiv.cast (congrArg (fun τ ↦ MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin n))
          hπ_right.symm)).trans
          ((conjOrbitEquiv g π).trans
            (Equiv.cast (congrArg (fun τ ↦ MulAction.orbitRel.Quotient (Subgroup.zpowers τ) (Fin n))
              hgp_right)))
      rw [← Fintype.prod_equiv eOrb]
      intro O
      have heOrb : eOrb O = conjOrbitEquiv g π O := rfl
      have hgrp : (⟨(g * π * g⁻¹).left, w⁻¹ * σ.val * w⟩ : TauCeti.WreathProduct G (Fin n)) =
          g * π * g⁻¹ :=
        SemidirectProduct.ext rfl hconj_right.symm
      rw [heOrb, hgrp]
      have hg_right : g.right = w⁻¹ := rfl
      have hmem_orb : orbitBase (w⁻¹ * σ.val * w) (conjOrbitEquiv g π O) ∈
          (conjOrbitEquiv g π O).orbit := orbitBase_mem _ _
      rw [orbit_conjOrbitEquiv, hg_right] at hmem_orb
      obtain ⟨y, hyO, hy_eq⟩ := hmem_orb
      have hy_ord : y ∈ MulAction.orbit (Subgroup.zpowers σ.val) (orbitBase σ.val O) := by
        rwa [← orbit_eq_orbit_orbitBase]
      obtain ⟨⟨_, z, rfl⟩, rfl⟩ := hy_ord
      have hinv_lbl (u : Fin n) :
          sizedBlockLabel mu (((w⁻¹ * σ.val * w) ^ z) u) = sizedBlockLabel mu u := by
        have hnat (m : ℕ) (u : Fin n) :
            sizedBlockLabel mu (((w⁻¹ * σ.val * w) ^ m) u) = sizedBlockLabel mu u := by
          induction m with
          | zero => rfl
          | succ m ih =>
            rw [pow_succ', Equiv.Perm.mul_apply, (mem_sizedYoungPermSubgroup_iff mu _).mp hw, ih]
        cases z with
        | ofNat m => exact hnat m u
        | negSucc m =>
          have hc := hnat (m + 1) (((w⁻¹ * σ.val * w) ^ Int.negSucc m) u)
          have hcancel : ((w⁻¹ * σ.val * w) ^ (m + 1)) (((w⁻¹ * σ.val * w) ^ Int.negSucc m) u) =
              u := by
            rw [← zpow_natCast, ← Equiv.Perm.mul_apply, ← zpow_add]
            have h0 : ((m + 1 : ℕ) : ℤ) + Int.negSucc m = 0 := by omega
            rw [h0, zpow_zero, Equiv.Perm.coe_one, id_eq]
          rwa [hcancel, eq_comm] at hc
      have hlbl_eq :
          sizedBlockLabel mu (orbitBase (w⁻¹ * σ.val * w) (conjOrbitEquiv g π O)) =
            sizedBlockLabel mu (w⁻¹ (orbitBase σ.val O)) := by
        rw [← hy_eq]
        change sizedBlockLabel mu (w⁻¹ ((σ.val ^ z) (orbitBase σ.val O))) =
          sizedBlockLabel mu (w⁻¹ (orbitBase σ.val O))
        have hw_zpow : w⁻¹ ((σ.val ^ z) (orbitBase σ.val O)) =
            (((w⁻¹ * σ.val * w) ^ z) (w⁻¹ (orbitBase σ.val O))) := by
          have hconj_z : (w⁻¹ * σ.val * w) ^ z = w⁻¹ * (σ.val ^ z) * w := by
            cases z with
            | ofNat m => exact conj_pow
            | negSucc m =>
              have hpos : (w⁻¹ * σ.val * w) ^ (m + 1) = w⁻¹ * (σ.val ^ (m + 1)) * w := by
                rw [← inv_inv w]
                exact conj_pow
              rw [zpow_negSucc, zpow_negSucc, hpos, mul_inv_rev, mul_inv_rev, inv_inv, mul_assoc]
          rw [hconj_z, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply w,
            mul_inv_cancel, Equiv.Perm.coe_one, id_eq]
        rw [hw_zpow, hinv_lbl]
      rw [hlbl_eq]
      have hcw_conj :
          ConjClasses.mk
              (TauCeti.WreathProduct.cycleWord (g * π * g⁻¹)
                (orbitBase (w⁻¹ * σ.val * w) (conjOrbitEquiv g π O))) =
            ConjClasses.mk (TauCeti.WreathProduct.cycleWord π (orbitBase σ.val O)) := by
        have hmem1 : orbitBase (w⁻¹ * σ.val * w) (conjOrbitEquiv g π O) ∈
            MulAction.orbit (Subgroup.zpowers (g * π * g⁻¹).right) (g.right
                (orbitBase σ.val O)) := by
          have h1 := orbitBase_mem (w⁻¹ * σ.val * w) (conjOrbitEquiv g π O)
          have h2 : (conjOrbitEquiv g π O).orbit =
              MulAction.orbit (Subgroup.zpowers (g * π * g⁻¹).right)
                (g.right (orbitBase σ.val O)) := by
            conv_lhs =>
              rw [← MulAction.orbitRel.Quotient.mem_orbit.mp (orbitBase_mem σ.val O),
                conjOrbitEquiv_mk, MulAction.orbitRel.Quotient.orbit_mk]
          rwa [h2] at h1
        rw [mk_cycleWord_eq_of_mem_orbit (g * π * g⁻¹) hmem1, mk_cycleWord_conj_apply]
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp hcw_conj)
      rw [← hc]
      congr 1
      exact (E (sizedBlockLabel mu (w⁻¹ (orbitBase σ.val O)))).char_conj _ c
  have hsum_h (f : Fin n → G) (σ : sizedYoungPermSubgroup lam) (w : Equiv.Perm (Fin n)) :
      (∑ h : Fin n → G,
        if hx : (eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w) ∈ sizedYoungParabolic G mu then
          (sizedParabolicFDRep E mu).character (⟨(eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w), hx⟩⁻¹)
        else 0) =
      (Nat.card G : ℂ) ^ n *
        if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
          spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
            star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val)
        else 0 := by
    by_cases hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu
    · rw [dite_eq_left hw]
      have hconst (h : Fin n → G) :
          (if hx : (eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w) ∈ sizedYoungParabolic G mu then
            (sizedParabolicFDRep E mu).character
              (⟨(eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w), hx⟩⁻¹)
          else 0) =
          spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
            star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val) := by
        rw [dite_eq_left ((hmem_iff f h σ w).mpr hw)]
        exact hterm_indep_h f h σ w hw
      simp_rw [hconst, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul, Nat.cast_pow, Fintype.card_eq_nat_card]
    · rw [dite_eq_right hw, mul_zero]
      refine Finset.sum_eq_zero fun h _ ↦ dite_eq_right fun hx ↦ hw ((hmem_iff f h σ w).mp hx)
  have hinner_w (f : Fin n → G) (σ : sizedYoungPermSubgroup lam) :
      (∑ h : Fin n → G, ∑ w : Equiv.Perm (Fin n),
        if hx : (eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w) ∈ sizedYoungParabolic G mu then
          (sizedParabolicFDRep E mu).character (⟨(eX (h, w))⁻¹ * (eA (f, σ)).val * eX (h, w), hx⟩⁻¹)
        else 0) =
      ∑ w : Equiv.Perm (Fin n), (Nat.card G : ℂ) ^ n *
        if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
          spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
            star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val)
        else 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun w _ ↦ hsum_h f σ w
  simp_rw [hinner_w]
  rw [Finset.sum_comm]
  have houter (σ : sizedYoungPermSubgroup lam) :
      (∑ f : Fin n → G,
        (sizedParabolicFDRep E lam).character (eA (f, σ)) *
        ((Nat.card (sizedYoungParabolic G mu) : ℂ)⁻¹ *
          ∑ w : Equiv.Perm (Fin n), (Nat.card G : ℂ) ^ n *
            if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
              spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
                star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val)
            else 0)) =
      (Nat.card G : ℂ) ^ n *
        ((Nat.card (sizedYoungPermSubgroup mu) : ℂ)⁻¹ *
          ∑ w : Equiv.Perm (Fin n),
            if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
              spechtProdChar lam σ *
                spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
                (if sizedBlockLabel lam = fun x ↦ sizedBlockLabel mu (w⁻¹ x) then (1 : ℂ) else 0)
            else 0) := by
    let _ : Fintype (MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n)) :=
      Fintype.ofFinite _
    rw [natCard_sizedYoungParabolic G mu, Nat.cast_mul, mul_inv, Nat.cast_pow]
    have hswap :
        (∑ f : Fin n → G,
          (sizedParabolicFDRep E lam).character (eA (f, σ)) *
          (((Nat.card G : ℂ) ^ n)⁻¹ * (Nat.card (sizedYoungPermSubgroup mu) : ℂ)⁻¹ *
            ∑ w : Equiv.Perm (Fin n), (Nat.card G : ℂ) ^ n *
              if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
                spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
                  star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val)
              else 0)) =
        (Nat.card G : ℂ) ^ n *
          ((Nat.card (sizedYoungPermSubgroup mu) : ℂ)⁻¹ *
            ∑ w : Equiv.Perm (Fin n),
              if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
                spechtProdChar lam σ *
                  spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
                  (((Nat.card G : ℂ) ^ n)⁻¹ *
                    ∑ f : Fin n → G,
                      orbitProdChar E (sizedBlockLabel lam) f σ.val *
                        star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val))
              else 0) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun w _ ↦ ?_
      by_cases hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu
      · simp_rw [dite_eq_left hw]
        have hch (f : Fin n → G) : (sizedParabolicFDRep E lam).character (eA (f, σ)) =
            spechtProdChar lam σ * orbitProdChar E (sizedBlockLabel lam) f σ.val :=
          character_sizedParabolicFDRep E lam f σ
        simp_rw [hch, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ ↦ ?_
        ring
      · simp [dite_eq_right hw]
    rw [hswap]
    congr 2
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    by_cases hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu
    · rw [dite_eq_left hw, dite_eq_left hw]
      congr 1
      have hstar (f : Fin n → G) :
          star (orbitProdChar E (fun x ↦ sizedBlockLabel mu (w⁻¹ x)) f σ.val) =
            ∏ O : MulAction.orbitRel.Quotient (Subgroup.zpowers σ.val) (Fin n),
              (E (sizedBlockLabel mu (w⁻¹ (orbitBase σ.val O)))).character
                ((TauCeti.WreathProduct.cycleWord (⟨f, σ.val⟩ : TauCeti.WreathProduct G (Fin n))
                  (orbitBase σ.val O))⁻¹) := by
        simp only [orbitProdChar_def]
        rw [star_prod]
        refine Finset.prod_congr rfl fun O _ ↦ FDRep.conj_char _ _
      simp_rw [hstar]
      simp only [orbitProdChar_def]
      refine avg_prod_orbit_char_cycleWord E hind σ.val (sizedBlockLabel lam)
        (fun x ↦ sizedBlockLabel mu (w⁻¹ x))
        ((mem_sizedYoungPermSubgroup_iff lam σ.val).mp σ.property) fun x ↦ ?_
      have hconj := (mem_sizedYoungPermSubgroup_iff mu (w⁻¹ * σ.val * w)).mp hw (w⁻¹ x)
      rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply, ← Equiv.Perm.mul_apply w, mul_inv_cancel,
        Equiv.Perm.coe_one, id_eq] at hconj
      exact hconj
    · rw [dite_eq_right hw, dite_eq_right hw]
  simp_rw [houter]
  rw [← Finset.mul_sum, natCard_sizedYoungParabolic G lam, Nat.cast_mul, mul_inv,
    Nat.cast_pow, mul_comm ((Nat.card G : ℂ) ^ n)⁻¹,
    mul_assoc (Nat.card (sizedYoungPermSubgroup lam) : ℂ)⁻¹,
    ← mul_assoc ((Nat.card G : ℂ) ^ n)⁻¹,
    inv_mul_cancel₀ (pow_ne_zero _ (Invertible.ne_zero _)), one_mul]
  by_cases hlbl_eq : sizedBlockLabel lam = sizedBlockLabel mu
  · have hsub_eq : sizedYoungPermSubgroup lam = sizedYoungPermSubgroup mu := by
      ext τ; simp only [mem_sizedYoungPermSubgroup_iff, hlbl_eq]
    have hw_iff (w : Equiv.Perm (Fin n)) :
        (sizedBlockLabel lam = fun x ↦ sizedBlockLabel mu (w⁻¹ x)) ↔
          w ∈ sizedYoungPermSubgroup lam := by
      rw [hlbl_eq, mem_sizedYoungPermSubgroup_iff]
      refine ⟨fun h x ↦ ?_, fun h ↦ funext fun x ↦ ?_⟩
      · have hx := congrFun h (w x)
        rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq] at hx
        rw [hlbl_eq]
        exact hx
      · have hx := h (w⁻¹ x)
        rw [← Equiv.Perm.mul_apply, mul_inv_cancel, Equiv.Perm.coe_one, id_eq] at hx
        rw [← hlbl_eq]
        exact hx
    have hspec_conj (σ : sizedYoungPermSubgroup lam) (w : Equiv.Perm (Fin n))
        (hw_mem : w ∈ sizedYoungPermSubgroup lam)
        (hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu) :
        spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ =
          spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
              (hsub_eq ▸ σ.property)⟩ := by
      let w_mu : sizedYoungPermSubgroup mu := ⟨w, hsub_eq ▸ hw_mem⟩
      let σ_mu : sizedYoungPermSubgroup mu := ⟨σ.val, hsub_eq ▸ σ.property⟩
      have hsub_inv : σ_mu⁻¹ =
          ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem (hsub_eq ▸ σ.property)⟩ := rfl
      have hconj_sub : (⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ :
          sizedYoungPermSubgroup mu) = w_mu⁻¹ * σ_mu⁻¹ * w_mu := by
        apply Subtype.ext; simp [w_mu, σ_mu, mul_assoc]
      simp only [spechtProdChar_def]
      refine Finset.prod_congr rfl fun j _ ↦ ?_
      rw [hconj_sub, map_mul, map_mul, map_inv, Pi.mul_apply, Pi.mul_apply, Pi.inv_apply,
        ← hsub_inv]
      have hconj_g := (TauCeti.spechtModuleℂ (TauCeti.shapePartition (mu.val j))).char_conj
        (sizedYoungPermMulEquiv mu σ_mu⁻¹ j) ((sizedYoungPermMulEquiv mu w_mu j)⁻¹)
      simpa [inv_inv] using hconj_g
    have hsum_w (σ : sizedYoungPermSubgroup lam) :
        (∑ w : Equiv.Perm (Fin n),
          if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
            spechtProdChar lam σ *
              spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
              (if sizedBlockLabel lam = fun x ↦ sizedBlockLabel mu (w⁻¹ x) then (1 : ℂ) else 0)
          else 0) =
        (Nat.card (sizedYoungPermSubgroup lam) : ℂ) *
          (spechtProdChar lam σ *
            spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
                (hsub_eq ▸ σ.property)⟩) := by
      have hw_term (w : Equiv.Perm (Fin n)) :
          (if hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu then
            spechtProdChar lam σ *
              spechtProdChar mu ⟨(w⁻¹ * σ.val * w)⁻¹, (sizedYoungPermSubgroup mu).inv_mem hw⟩ *
              (if sizedBlockLabel lam = fun x ↦ sizedBlockLabel mu (w⁻¹ x) then (1 : ℂ) else 0)
          else 0) =
          if w ∈ sizedYoungPermSubgroup lam then
            spechtProdChar lam σ *
              spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
                  (hsub_eq ▸ σ.property)⟩
          else 0 := by
        by_cases hw_mem : w ∈ sizedYoungPermSubgroup lam
        · have hw_mu : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu := by
            rw [← hsub_eq]
            exact (sizedYoungPermSubgroup lam).mul_mem
              ((sizedYoungPermSubgroup lam).mul_mem
                ((sizedYoungPermSubgroup lam).inv_mem hw_mem) σ.property)
              hw_mem
          rw [dite_eq_left hw_mu, ite_eq_left hw_mem, ite_eq_left ((hw_iff w).mpr hw_mem), mul_one,
            hspec_conj σ w hw_mem hw_mu]
        · rw [ite_eq_right hw_mem]
          by_cases hw_mu : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu
          · rw [dite_eq_left hw_mu, ite_eq_right (fun h ↦ hw_mem ((hw_iff w).mp h)), mul_zero]
          · rw [dite_eq_right hw_mu]
      simp_rw [hw_term]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      have hcard_flt :
          (Finset.univ.filter (fun w : Equiv.Perm (Fin n) ↦ w ∈ sizedYoungPermSubgroup lam)).card =
            Nat.card (sizedYoungPermSubgroup lam) := by
        rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [hcard_flt]
    simp_rw [hsum_w]
    have hcard_sub :
        Nat.card (sizedYoungPermSubgroup lam) = Nat.card (sizedYoungPermSubgroup mu) := by
      rw [hsub_eq]
    have hcancel_sub :
        (Nat.card (sizedYoungPermSubgroup lam) : ℂ)⁻¹ *
          ∑ σ : sizedYoungPermSubgroup lam,
            (Nat.card (sizedYoungPermSubgroup mu) : ℂ)⁻¹ *
              ((Nat.card (sizedYoungPermSubgroup lam) : ℂ) *
                (spechtProdChar lam σ *
                  spechtProdChar mu ⟨σ.val⁻¹,
                    (sizedYoungPermSubgroup mu).inv_mem (hsub_eq ▸ σ.property)⟩)) =
        (Nat.card (sizedYoungPermSubgroup lam) : ℂ)⁻¹ *
          ∑ σ : sizedYoungPermSubgroup lam,
            spechtProdChar lam σ *
              spechtProdChar mu ⟨σ.val⁻¹, (sizedYoungPermSubgroup mu).inv_mem
                  (hsub_eq ▸ σ.property)⟩ := by
      have hne : (Nat.card (sizedYoungPermSubgroup lam) : ℂ) ≠ 0 := Invertible.ne_zero _
      congr 1
      refine Finset.sum_congr rfl fun σ _ ↦ ?_
      rw [← hcard_sub, ← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    rw [hcancel_sub]
    exact specht_block_orthogonality lam mu hlbl_eq
  · have hlam_ne_mu : lam ≠ mu := fun h ↦ hlbl_eq (h ▸ rfl)
    rw [ite_eq_right hlam_ne_mu]
    have hno_w (w : Equiv.Perm (Fin n)) :
        sizedBlockLabel lam ≠ fun x ↦ sizedBlockLabel mu (w⁻¹ x) := by
      intro hw
      have hcard_j (j : Fin r) : (lam.val j).card = (mu.val j).card := by
        rw [← card_blockLabel_fiber lam j, ← card_blockLabel_fiber mu j]
        let e : {x : Fin n | sizedBlockLabel mu x = j} ≃
            {x : Fin n | sizedBlockLabel lam x = j} :=
          { toFun := fun x ↦ ⟨w x.val, show sizedBlockLabel lam (w x.val) = j by
              rw [hw]
              change sizedBlockLabel mu (w⁻¹ (w x.val)) = j
              rw [← Equiv.Perm.mul_apply, inv_mul_cancel, Equiv.Perm.coe_one, id_eq]
              exact x.property⟩
            invFun := fun x ↦ ⟨w⁻¹ x.val, (congrFun hw x.val).symm.trans x.property⟩
            left_inv := fun x ↦ Subtype.ext (w.symm_apply_apply x.val)
            right_inv := fun x ↦ Subtype.ext (w.apply_symm_apply x.val) }
        exact Nat.card_congr e.symm
      apply hlbl_eq
      funext x
      have hx : x = finCongr lam.property (blockSigmaEquiv lam.val ((blockSigmaEquiv lam.val).symm
          (finCongr lam.property.symm x))) := by simp
      set p := (blockSigmaEquiv lam.val).symm (finCongr lam.property.symm x)
      have hsame :
          finCongr mu.property (blockSigmaEquiv mu.val ⟨p.1, finCastOfEq (hcard_j p.1) p.2⟩) =
              x := by
        apply Fin.ext
        have hx_val : x.val = (finCongr lam.property (blockSigmaEquiv lam.val p)).val :=
            congrArg Fin.val hx
        have h1 : (finSigmaFinEquiv
            (⟨p.1, finCastOfEq (hcard_j p.1) p.2⟩ : Σ i : Fin r, Fin (mu.val i).card)).val =
            (∑ i : Fin p.1.val, (mu.val (Fin.castLE (Nat.le_of_lt p.1.isLt) i)).card) + p.2.val :=
          finSigmaFinEquiv_apply _
        have h2 : (finSigmaFinEquiv p).val =
            (∑ i : Fin p.1.val, (lam.val (Fin.castLE (Nat.le_of_lt p.1.isLt) i)).card) + p.2.val :=
          finSigmaFinEquiv_apply p
        have hsum : (∑ i : Fin p.1.val, (mu.val (Fin.castLE (Nat.le_of_lt p.1.isLt) i)).card) =
            ∑ i : Fin p.1.val, (lam.val (Fin.castLE (Nat.le_of_lt p.1.isLt) i)).card :=
          Finset.sum_congr rfl fun i _ ↦ (hcard_j _).symm
        simp only [finCongr_apply, Fin.val_cast, blockSigmaEquiv_def] at hx_val ⊢
        omega
      have hmu_x : sizedBlockLabel mu x = p.1 := by
        conv_lhs => rw [← hsame]
        simp [sizedBlockLabel_def]
      have hlam_x : sizedBlockLabel lam x = p.1 := by
        rw [sizedBlockLabel_def, blockLabel_def]
      exact hlam_x.trans hmu_x.symm
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ ↦ ?_)
    rw [Finset.sum_eq_zero fun w _ ↦ ?_, mul_zero]
    by_cases hw : w⁻¹ * σ.val * w ∈ sizedYoungPermSubgroup mu
    · rw [dite_eq_left hw, ite_eq_right (hno_w w), mul_zero]
    · rw [dite_eq_right hw]

end Orthogonality

/-! ### 4. Simplicity, Distinctness, and Exhaustive Classification -/

section Classification

private instance instFiniteWreathFin (G : Type*) [Group G] [Finite G] (n : ℕ) :
    Finite (TauCeti.WreathProduct G (Fin n)) :=
  Finite.of_equiv ((Fin n → G) × Equiv.Perm (Fin n))
    { toFun := fun p ↦ ⟨p.1, p.2⟩
      invFun := fun x ↦ ⟨x.left, x.right⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun _ ↦ SemidirectProduct.ext rfl rfl }

private noncomputable instance instInvertibleCardWreathComplex (G : Type*) [Group G] [Finite G]
    (n : ℕ) : Invertible (Nat.card (TauCeti.WreathProduct G (Fin n)) : ℂ) :=
  invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')

private instance instNeZeroCardWreathComplex (G : Type*) [Group G] [Finite G] (n : ℕ) :
    NeZero (Nat.card (TauCeti.WreathProduct G (Fin n)) : ℂ) :=
  ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩

/-- **Simplicity of fixed-size Specht–Kerber representations**
: for pairwise non-isomorphic simple
`E: Fin r → FDRep ℂ G`, each `spechtKerberFDRepOfSize E n lam` is a simple object of
`FDRep ℂ (TauCeti.WreathProduct G (Fin n))`. -/
theorem simple_spechtKerberFDRepOfSize {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Simple (spechtKerberFDRepOfSize E n lam) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.WreathProduct G (Fin n)) := Fintype.ofFinite _
  rw [FDRep.simple_iff_char_is_norm_one]
  have horth := characterPairing_spechtKerberFDRepOfSize (instFintype := ‹_›) E hind lam lam
  rw [ite_eq_left rfl, TauCeti.ClassFunction.characterPairing_apply] at horth
  simp only [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ] at horth
  have hne : (Nat.card (TauCeti.WreathProduct G (Fin n)) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inv_mul_eq_one₀ hne] at horth
  exact horth.symm

/-- **Simplicity of Specht–Kerber representations**
: each `spechtKerberFDRep E lam` is a simple
object of `FDRep ℂ (TauCeti.WreathProduct G (Fin (MultiPartition.size lam)))`. -/
theorem simple_spechtKerberFDRep {G : Type} [Group G] [Finite G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam : MultiPartition r) :
    Simple (spechtKerberFDRep E lam) := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) := Fintype.ofFinite _
  rw [FDRep.simple_iff_char_is_norm_one]
  have horth :=
    characterPairing_spechtKerberFDRepOfSize (instFintype := ‹_›) E hind ⟨lam, rfl⟩ ⟨lam, rfl⟩
  rw [ite_eq_left rfl, TauCeti.ClassFunction.characterPairing_apply] at horth
  have hcongr_id (x : TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :
      (TauCeti.WreathProduct.congr (Equiv.refl (Fin (MultiPartition.size lam)))).toMonoidHom x =
        x := by
    dsimp only [MulEquiv.coe_toMonoidHom]
    apply SemidirectProduct.ext
    · funext i
      rw [TauCeti.WreathProduct.congr_left]
      rfl
    · ext k
      rw [TauCeti.WreathProduct.congr_right]
      rfl
  simp only [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ,
    spechtKerberFDRepOfSize_def, finCongr_refl, FDRep.character_actionRes, hcongr_id] at horth
  have hne : (Nat.card (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr Nat.card_pos.ne'
  rw [inv_mul_eq_one₀ hne] at horth
  exact horth.symm

/-- **Pairwise distinctness of Specht–Kerber representations**
: two fixed-size Specht–Kerber
representations are isomorphic if and only if they have the same indexing `r`-multipartition. -/
@[simp]
theorem spechtKerberFDRepOfSize_iso_iff {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam mu : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Nonempty (spechtKerberFDRepOfSize E n lam ≅ spechtKerberFDRepOfSize E n mu) ↔ lam = mu := by
  classical
  let _ : Fintype G := Fintype.ofFinite G
  let _ : Fintype (TauCeti.WreathProduct G (Fin n)) := Fintype.ofFinite _
  refine ⟨fun hiso ↦ ?_, by rintro rfl; exact ⟨Iso.refl _⟩⟩
  by_contra hne
  have _ : Simple (spechtKerberFDRepOfSize E n lam) :=
    simple_spechtKerberFDRepOfSize E hind lam
  have _ : Simple (spechtKerberFDRepOfSize E n mu) :=
    simple_spechtKerberFDRepOfSize E hind mu
  have horth := characterPairing_spechtKerberFDRepOfSize (instFintype := ‹_›) E hind lam mu
  rw [ite_eq_right hne, TauCeti.ClassFunction.characterPairing_apply] at horth
  simp only [TauCeti.ClassFunction.ofCharacter_apply, FDRep.character_ρ] at horth
  have hchar := FDRep.char_orthonormal
    (spechtKerberFDRepOfSize E n lam) (spechtKerberFDRepOfSize E n mu)
  rw [horth, ite_eq_left hiso] at hchar
  exact zero_ne_one hchar

/-- The isomorphism class of `spechtKerberFDRepOfSize E n lam` as a simple object of
`FDRep ℂ (TauCeti.WreathProduct G (Fin n))`. -/
noncomputable def spechtKerberFDRepClass {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    TauCeti.SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n)) :=
  @TauCeti.SimpleFDRepClasses.mk ℂ (TauCeti.WreathProduct G (Fin n)) _ _
    (spechtKerberFDRepOfSize E n lam) (simple_spechtKerberFDRepOfSize E hind lam)

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.spechtKerberFDRepClass`. -/
theorem spechtKerberFDRepClass_def {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    spechtKerberFDRepClass E hind lam =
      @TauCeti.SimpleFDRepClasses.mk ℂ (TauCeti.WreathProduct G (Fin n)) _ _
        (spechtKerberFDRepOfSize E n lam) (simple_spechtKerberFDRepOfSize E hind lam) := (rfl)

/-- Injectivity of `spechtKerberFDRepClass E hind` into isomorphism classes of simple objects. -/
theorem spechtKerberFDRepClass_injective {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j)) :
    Function.Injective (spechtKerberFDRepClass (n := n) E hind) := by
  intro lam mu h
  have _ : Simple (spechtKerberFDRepOfSize E n lam) :=
    simple_spechtKerberFDRepOfSize E hind lam
  have _ : Simple (spechtKerberFDRepOfSize E n mu) :=
    simple_spechtKerberFDRepOfSize E hind mu
  rw [spechtKerberFDRepClass_def, spechtKerberFDRepClass_def,
    TauCeti.SimpleFDRepClasses.mk_eq_mk_iff] at h
  exact (spechtKerberFDRepOfSize_iso_iff E hind lam mu).mp h

/-- Equivalence between conjugacy classes of `TauCeti.WreathProduct G (Fin n)` and
`r`-multipartitions of weight `n` whenever `r = Nat.card (ConjClasses G)`. -/
@[expose] noncomputable def conjClassesEquivMultiPartition (G : Type*) [Group G] [Finite G] {r : ℕ}
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ) :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) ≃
      {lam : MultiPartition r // MultiPartition.size lam = n} := by
  classical
  let _ : Fintype (ConjClasses G) := Fintype.ofFinite _
  let eConj : ConjClasses G ≃ Fin r := Finite.equivFinOfCardEq hcard.symm
  refine (conjClassesEquivCycleType G n).trans
    { toFun := fun κ ↦ ⟨fun j ↦ κ.val (eConj.symm j), by
        rw [MultiPartition.size_def, Equiv.sum_comp eConj.symm fun γ ↦ (κ.val γ).card]
        exact κ.property⟩
      invFun := fun lam ↦ ⟨fun γ ↦ lam.val (eConj γ), by
        rw [Equiv.sum_comp eConj fun j ↦ (lam.val j).card]
        exact lam.property⟩
      left_inv := fun ⟨κ, _⟩ ↦ Subtype.ext (funext fun γ ↦ by simp)
      right_inv := fun ⟨lam, _⟩ ↦ Subtype.ext (funext fun j ↦ by simp) }

/-- **Exhaustion of simple complex representations of `G ≀ S_n`**
: `spechtKerberFDRepClass E hind` is a bijection onto
`TauCeti.SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n))`. -/
theorem spechtKerberFDRepClass_bijective {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G)) :
    Function.Bijective (spechtKerberFDRepClass (n := n) E hind) :=
  TauCeti.SimpleFDRepClasses.bijective_of_injective_of_card_conjClasses_le
    (spechtKerberFDRepClass_injective E hind)
    (Nat.card_congr (conjClassesEquivMultiPartition G hcard n)).le

/-- **Specht–Kerber classification of irreducible complex representations**: canonical bijection
`{lam : MultiPartition r // MultiPartition.size lam = n} ≃
TauCeti.SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n))`. -/
noncomputable def multiPartitionEquivSimpleFDRepClassesℂ {G : Type} [Group G] [Finite G]
    {r : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ) :
    {lam : MultiPartition r // MultiPartition.size lam = n} ≃
      TauCeti.SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n)) :=
  Equiv.ofBijective _ (spechtKerberFDRepClass_bijective E hind hcard)

/-- Forward evaluation of `multiPartitionEquivSimpleFDRepClassesℂ`. -/
@[simp]
theorem multiPartitionEquivSimpleFDRepClassesℂ_apply {G : Type} [Group G] [Finite G]
    {r : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    multiPartitionEquivSimpleFDRepClassesℂ E hind hcard n lam =
      spechtKerberFDRepClass E hind lam := (rfl)

/-- Inverse evaluation of `(multiPartitionEquivSimpleFDRepClassesℂ E hind hcard n).symm` on
`TauCeti.SimpleFDRepClasses.mk (spechtKerberFDRepOfSize E n lam)`. -/
@[simp]
theorem multiPartitionEquivSimpleFDRepClassesℂ_symm_mk {G : Type} [Group G] [Finite G]
    {r : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n})
    [Simple (spechtKerberFDRepOfSize E n lam)] :
    (multiPartitionEquivSimpleFDRepClassesℂ E hind hcard n).symm
      (TauCeti.SimpleFDRepClasses.mk (spechtKerberFDRepOfSize E n lam)) = lam := by
  have hmk : TauCeti.SimpleFDRepClasses.mk (spechtKerberFDRepOfSize E n lam) =
      spechtKerberFDRepClass E hind lam := by
    rw [spechtKerberFDRepClass_def, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff]
    exact ⟨Iso.refl _⟩
  rw [hmk]
  exact (multiPartitionEquivSimpleFDRepClassesℂ E hind hcard n).symm_apply_apply lam

/-- Every simple object `X` of `FDRep ℂ (TauCeti.WreathProduct G (Fin n))` is isomorphic to
`spechtKerberFDRepOfSize E n lam` for a unique `r`-multipartition `lam` of total weight `n`. -/
theorem existsUnique_nonempty_iso_spechtKerberFDRepOfSize {G : Type} [Group G] [Finite G]
    {r n : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G))
    (X : FDRep ℂ (TauCeti.WreathProduct G (Fin n))) [Simple X] :
    ∃! lam : {lam : MultiPartition r // MultiPartition.size lam = n},
      Nonempty (X ≅ spechtKerberFDRepOfSize E n lam) := by
  obtain ⟨lam, hlam⟩ := (spechtKerberFDRepClass_bijective (n := n) E hind hcard).surjective
    (TauCeti.SimpleFDRepClasses.mk X)
  have _ : Simple (spechtKerberFDRepOfSize E n lam) :=
    simple_spechtKerberFDRepOfSize E hind lam
  rw [spechtKerberFDRepClass_def, TauCeti.SimpleFDRepClasses.mk_eq_mk_iff] at hlam
  refine ⟨lam, ⟨hlam.some.symm⟩, fun mu hmu ↦ ?_⟩
  exact (spechtKerberFDRepOfSize_iso_iff E hind mu lam).mp ⟨hmu.some.symm.trans hlam.some.symm⟩

end Classification

/-! ### 5. Domain-Authentic Witness on `TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)` -/

section Witness

/-- The trivial `1`-dimensional complex representation of `Equiv.Perm Bool`. -/
@[expose] noncomputable def permBoolTrivialFDRep : FDRep ℂ (Equiv.Perm Bool) :=
  FDRep.of (Representation.trivial ℂ (Equiv.Perm Bool) ℂ)

/-- The sign `1`-dimensional complex representation of `Equiv.Perm Bool`. -/
@[expose] noncomputable def permBoolSignFDRep : FDRep ℂ (Equiv.Perm Bool) :=
  FDRep.of (Representation.ofLinearCharacter
    ((Units.map (Int.castRingHom ℂ)).comp Equiv.Perm.sign))

/-- The complete irredundant family of simple complex representations of `Equiv.Perm Bool`. -/
noncomputable def permBoolSimpleFamily : Fin 2 → FDRep ℂ (Equiv.Perm Bool)
  | 0 => permBoolTrivialFDRep
  | 1 => permBoolSignFDRep

instance instSimplePermBoolSimpleFamily (j : Fin 2) :
    Simple (permBoolSimpleFamily j) := by
  fin_cases j
  · rw [FDRep.simple_iff_isIrreducible]
    exact Representation.isIrreducible_trivial_self
  · rw [FDRep.simple_iff_isIrreducible]
    exact Representation.isIrreducible_of_finrank_eq_one _ (Module.finrank_self ℂ)

/-- Pairwise non-isomorphism of `permBoolSimpleFamily`. -/
theorem permBoolSimpleFamily_pairwise_isEmpty :
    Pairwise fun i j : Fin 2 ↦ IsEmpty (permBoolSimpleFamily i ≅ permBoolSimpleFamily j) := by
  intro i j hij
  rw [← not_nonempty_iff]
  intro ⟨iso⟩
  have hch := congrFun (FDRep.char_iso iso) (Equiv.swap false true)
  fin_cases i <;> fin_cases j
  · exact hij rfl
  · simp [permBoolSimpleFamily, permBoolTrivialFDRep, permBoolSignFDRep,
      FDRep.character_of_trivial] at hch
    norm_num at hch
  · simp [permBoolSimpleFamily, permBoolTrivialFDRep, permBoolSignFDRep,
      FDRep.character_of_trivial] at hch
    norm_num at hch
  · exact hij rfl

/-- `Equiv.Perm Bool` has `2` conjugacy classes. -/
theorem card_conjClasses_permBool :
    2 = Nat.card (ConjClasses (Equiv.Perm Bool)) := by
  have hbij :
      Function.Bijective (ConjClasses.mk : Equiv.Perm Bool → ConjClasses (Equiv.Perm Bool)) :=
    ⟨fun a b h ↦ by
      obtain ⟨c, hc⟩ := isConj_iff.mp (ConjClasses.mk_eq_mk_iff_isConj.mp h)
      revert a b c
      decide,
     ConjClasses.exists_rep⟩
  rw [← Nat.card_congr (Equiv.ofBijective ConjClasses.mk hbij), Nat.card_perm,
    Nat.card_eq_fintype_card, Fintype.card_bool]
  decide

/-- The `2`-multipartition `((2), ⊥)` of total weight `2`. -/
def hyperoctahedralLamOne : MultiPartition 2 :=
  ![YoungDiagram.ofPartition (Nat.Partition.indiscrete 2), ⊥]

/-- The `2`-multipartition `((1), (1))` of total weight `2`. -/
def hyperoctahedralLamTwo : MultiPartition 2 :=
  ![YoungDiagram.ofPartition (Nat.Partition.indiscrete 1),
    YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)]

/-- `hyperoctahedralLamOne` has total size `2`. -/
theorem size_hyperoctahedralLamOne : MultiPartition.size hyperoctahedralLamOne = 2 := by
  have hc0 : (⊥ : YoungDiagram).card = 0 := by simp
  have hc2 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).card = 2 := by simp
  simp [MultiPartition.size_def, Fin.sum_univ_two, hyperoctahedralLamOne, hc0, hc2]

/-- `hyperoctahedralLamTwo` has total size `2`. -/
theorem size_hyperoctahedralLamTwo : MultiPartition.size hyperoctahedralLamTwo = 2 := by
  have hc1 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)).card = 1 := by simp
  simp [MultiPartition.size_def, Fin.sum_univ_two, hyperoctahedralLamTwo, hc1]

private lemma finrank_spechtModuleℂ_shapePartition_of_indiscrete {μ : YoungDiagram} {m : ℕ}
    (hcard : μ.card = m) (hparts : μ.rowLens = (Nat.Partition.indiscrete m).parts) :
    Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition μ)) = 1 := by
  subst hcard
  have hpart : TauCeti.shapePartition μ = Nat.Partition.indiscrete μ.card := by
    apply Nat.Partition.ext
    rw [TauCeti.shapePartition_parts, hparts]
  rw [TauCeti.finrank_spechtModuleℂ, hpart, TauCeti.finrank_spechtModule_indiscrete]

private lemma finrank_spechtKerberFDRepOfSize_two {G : Type*} [Group G]
    (E : Fin 2 → FDRep ℂ G) (lam : {lam : MultiPartition 2 // MultiPartition.size lam = 2})
    (μ₀ μ₁ : YoungDiagram) (h₀ : lam.val 0 = μ₀) (h₁ : lam.val 1 = μ₁) :
    Module.finrank ℂ (spechtKerberFDRepOfSize E 2 lam) =
      (2 / (μ₀.card.factorial * μ₁.card.factorial)) *
        ((Module.finrank ℂ (E 0) ^ μ₀.card *
            Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition μ₀))) *
          (Module.finrank ℂ (E 1) ^ μ₁.card *
            Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition μ₁)))) := by
  rw [finrank_spechtKerberFDRepOfSize, Fin.prod_univ_two, Fin.prod_univ_two]
  subst h₀ h₁
  rfl

/-- **Domain-authentic Specht–Kerber witness** on the hyperoctahedral group
`TauCeti.WreathProduct (Equiv.Perm Bool) (Fin 2)`: the `2`-multipartitions `((2), ⊥)` and
`((1), (1))` of total weight `2` yield non-isomorphic simple complex representations of dimensions
`1` and `2`. -/
theorem hyperoctahedralTwoPartWitness :
    let W₁ := spechtKerberFDRepOfSize permBoolSimpleFamily 2
      ⟨hyperoctahedralLamOne, size_hyperoctahedralLamOne⟩
    let W₂ := spechtKerberFDRepOfSize permBoolSimpleFamily 2
      ⟨hyperoctahedralLamTwo, size_hyperoctahedralLamTwo⟩
    Simple W₁ ∧ Simple W₂ ∧
      Module.finrank ℂ W₁ = 1 ∧ Module.finrank ℂ W₂ = 2 ∧ IsEmpty (W₁ ≅ W₂) := by
  intro W₁ W₂
  have hs₁ : Simple W₁ :=
    simple_spechtKerberFDRepOfSize permBoolSimpleFamily permBoolSimpleFamily_pairwise_isEmpty _
  have hs₂ : Simple W₂ :=
    simple_spechtKerberFDRepOfSize permBoolSimpleFamily permBoolSimpleFamily_pairwise_isEmpty _
  have hc0 : (⊥ : YoungDiagram).card = 0 := by simp
  have hc1 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)).card = 1 := by simp
  have hc2 : (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)).card = 2 := by simp
  have hfin0 :
      Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition (⊥ : YoungDiagram))) = 1 :=
    finrank_spechtModuleℂ_shapePartition_of_indiscrete hc0 (by
      have h : (⊥ : YoungDiagram).rowLens = [] := List.length_eq_zero_iff.mp (by simp)
      simp [h])
  have hfin1 :
      Module.finrank ℂ (TauCeti.spechtModuleℂ
        (TauCeti.shapePartition (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)))) = 1 :=
    finrank_spechtModuleℂ_shapePartition_of_indiscrete hc1
      (by simp [YoungDiagram.rowLens_ofPartition_eq_sort_parts])
  have hfin2 :
      Module.finrank ℂ (TauCeti.spechtModuleℂ
        (TauCeti.shapePartition (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)))) = 1 :=
    finrank_spechtModuleℂ_shapePartition_of_indiscrete hc2
      (by simp [YoungDiagram.rowLens_ofPartition_eq_sort_parts])
  have hd0 : Module.finrank ℂ (permBoolSimpleFamily 0) = 1 := Module.finrank_self ℂ
  have hd1 : Module.finrank ℂ (permBoolSimpleFamily 1) = 1 := Module.finrank_self ℂ
  have hdim₁ : Module.finrank ℂ W₁ = 1 := by
    rw [finrank_spechtKerberFDRepOfSize_two permBoolSimpleFamily _
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 2)) ⊥ rfl rfl,
      hfin0, hfin2, hc0, hc2, hd0, hd1]
    decide
  have hdim₂ : Module.finrank ℂ W₂ = 2 := by
    rw [finrank_spechtKerberFDRepOfSize_two permBoolSimpleFamily _
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1))
      (YoungDiagram.ofPartition (Nat.Partition.indiscrete 1)) rfl rfl,
      hfin1, hc1, hd0, hd1]
    decide
  have hne : IsEmpty (W₁ ≅ W₂) := by
    rw [← not_nonempty_iff]
    intro ⟨iso⟩
    have hr := (FDRep.isoToLinearEquiv iso).finrank_eq
    omega
  exact ⟨hs₁, hs₂, hdim₁, hdim₂, hne⟩

end Witness

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for
`RepresentationTheory.WreathProduct.characterPairing_spechtKerberFDRepOfSize`. -/
alias characterPairing_spechtKerberFDRepOfSize :=
  RepresentationTheory.WreathProduct.characterPairing_spechtKerberFDRepOfSize

/-- Compat shim for `RepresentationTheory.WreathProduct.simple_spechtKerberFDRepOfSize`. -/
alias simple_spechtKerberFDRepOfSize :=
  RepresentationTheory.WreathProduct.simple_spechtKerberFDRepOfSize

/-- Compat shim for `RepresentationTheory.WreathProduct.simple_spechtKerberFDRep`. -/
alias simple_spechtKerberFDRep :=
  RepresentationTheory.WreathProduct.simple_spechtKerberFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_iso_iff`. -/
alias spechtKerberFDRepOfSize_iso_iff :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_iso_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepClass`. -/
noncomputable abbrev spechtKerberFDRepClass {G : Type} [Group G] [Finite G] {r n : ℕ}
    (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n)) :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepClass E hind lam

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepClass_def`. -/
alias spechtKerberFDRepClass_def :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepClass_def

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepClass_injective`. -/
alias spechtKerberFDRepClass_injective :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepClass_injective

/-- Compat shim for `RepresentationTheory.WreathProduct.conjClassesEquivMultiPartition`. -/
noncomputable abbrev conjClassesEquivMultiPartition (G : Type*) [Group G] [Finite G] {r : ℕ}
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ) :
    ConjClasses (TauCeti.WreathProduct G (Fin n)) ≃
      {lam : MultiPartition r // MultiPartition.size lam = n} :=
  RepresentationTheory.WreathProduct.conjClassesEquivMultiPartition G hcard n

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepClass_bijective`. -/
alias spechtKerberFDRepClass_bijective :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepClass_bijective

/-- Compat shim for
`RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ`. -/
noncomputable abbrev multiPartitionEquivSimpleFDRepClassesℂ {G : Type} [Group G] [Finite G]
    {r : ℕ} (E : Fin r → FDRep ℂ G) [∀ j, Simple (E j)]
    (hind : Pairwise fun i j ↦ IsEmpty (E i ≅ E j))
    (hcard : r = Nat.card (ConjClasses G)) (n : ℕ) :
    {lam : MultiPartition r // MultiPartition.size lam = n} ≃
      SimpleFDRepClasses ℂ (TauCeti.WreathProduct G (Fin n)) :=
  RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ E hind hcard n

/-- Compat shim for
`RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ_apply`. -/
alias multiPartitionEquivSimpleFDRepClassesℂ_apply :=
  RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ_apply

/-- Compat shim for
`RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ_symm_mk`. -/
alias multiPartitionEquivSimpleFDRepClassesℂ_symm_mk :=
  RepresentationTheory.WreathProduct.multiPartitionEquivSimpleFDRepClassesℂ_symm_mk

/-- Compat shim for
`RepresentationTheory.WreathProduct.existsUnique_nonempty_iso_spechtKerberFDRepOfSize`. -/
alias existsUnique_nonempty_iso_spechtKerberFDRepOfSize :=
  RepresentationTheory.WreathProduct.existsUnique_nonempty_iso_spechtKerberFDRepOfSize

/-- Compat shim for `RepresentationTheory.WreathProduct.permBoolTrivialFDRep`. -/
noncomputable abbrev permBoolTrivialFDRep : FDRep ℂ (Equiv.Perm Bool) :=
  RepresentationTheory.WreathProduct.permBoolTrivialFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.permBoolSignFDRep`. -/
noncomputable abbrev permBoolSignFDRep : FDRep ℂ (Equiv.Perm Bool) :=
  RepresentationTheory.WreathProduct.permBoolSignFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.permBoolSimpleFamily`. -/
noncomputable abbrev permBoolSimpleFamily : Fin 2 → FDRep ℂ (Equiv.Perm Bool) :=
  RepresentationTheory.WreathProduct.permBoolSimpleFamily

/-- Compat shim for `RepresentationTheory.WreathProduct.instSimplePermBoolSimpleFamily`. -/
abbrev instSimplePermBoolSimpleFamily (j : Fin 2) :=
  RepresentationTheory.WreathProduct.instSimplePermBoolSimpleFamily j

/-- Compat shim for `RepresentationTheory.WreathProduct.permBoolSimpleFamily_pairwise_isEmpty`. -/
alias permBoolSimpleFamily_pairwise_isEmpty :=
  RepresentationTheory.WreathProduct.permBoolSimpleFamily_pairwise_isEmpty

/-- Compat shim for `RepresentationTheory.WreathProduct.card_conjClasses_permBool`. -/
alias card_conjClasses_permBool :=
  RepresentationTheory.WreathProduct.card_conjClasses_permBool

/-- Compat shim for `RepresentationTheory.WreathProduct.hyperoctahedralLamOne`. -/
abbrev hyperoctahedralLamOne : MultiPartition 2 :=
  RepresentationTheory.WreathProduct.hyperoctahedralLamOne

/-- Compat shim for `RepresentationTheory.WreathProduct.hyperoctahedralLamTwo`. -/
abbrev hyperoctahedralLamTwo : MultiPartition 2 :=
  RepresentationTheory.WreathProduct.hyperoctahedralLamTwo

/-- Compat shim for `RepresentationTheory.WreathProduct.size_hyperoctahedralLamOne`. -/
alias size_hyperoctahedralLamOne :=
  RepresentationTheory.WreathProduct.size_hyperoctahedralLamOne

/-- Compat shim for `RepresentationTheory.WreathProduct.size_hyperoctahedralLamTwo`. -/
alias size_hyperoctahedralLamTwo :=
  RepresentationTheory.WreathProduct.size_hyperoctahedralLamTwo

/-- Compat shim for `RepresentationTheory.WreathProduct.hyperoctahedralTwoPartWitness`. -/
alias hyperoctahedralTwoPartWitness :=
  RepresentationTheory.WreathProduct.hyperoctahedralTwoPartWitness

end TauCeti.WreathProduct
