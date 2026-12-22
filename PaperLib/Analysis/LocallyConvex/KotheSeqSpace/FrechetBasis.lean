/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Analysis.LocallyConvex.KotheSeqSpace.Basic
public import PaperLib.Analysis.SequenceSpace.FrechetShift

/-!
# Fréchet Sequence Space and Canonical Basis Structures on Köthe Sequence Spaces

Canonical bridges equipping index-polymorphic Köthe sequence spaces $\lambda_p(A, J)$
($p \in \{0\} \cup [1, \infty)$) with the `SequenceSpace.IsFrechetSequenceSpace` structure and,
for $J = \mathbb{Z}$ and $J = \mathbb{N}$, the bilateral and unilateral canonical basis structures
`SequenceSpace.HasBilateralBasisInt` and `SequenceSpace.HasCanonicalBasisNat`. These are exposed
as `@[instance_reducible] noncomputable def`s so downstream modules can activate them via
`attribute [local instance]` without introducing global typeclass search loops or diamonds.

## Main declarations

- `KotheSeqSpace.isFrechetSequenceSpace`: canonical `SequenceSpace.IsFrechetSequenceSpace`
  structure on $\lambda_p(A, J)$.
- `KotheSeqSpace.seqCoord_apply`: evaluation of `SequenceSpace.seqCoord` under
  `KotheSeqSpace.isFrechetSequenceSpace`.
- `KotheSeqSpace.hasBilateralBasisInt`, `KotheSeqSpace.hasBilateralBasisInt_e`: canonical
  bilateral basis `SequenceSpace.HasBilateralBasisInt` on $\lambda_p(A, \mathbb{Z})$ with unit
  vectors `KotheSeqSpace.single j 1`.
- `KotheSeqSpace.hasCanonicalBasisNat`, `KotheSeqSpace.hasCanonicalBasisNat_e`: canonical
  unilateral basis `SequenceSpace.HasCanonicalBasisNat` on $\lambda_p(A, \mathbb{N})$ with unit
  vectors `KotheSeqSpace.single j 1`.

## References

* Nilson C. Bernardes Jr., Félix Martínez-Giménez, Francisco Rodenas, *On Notions of Expansivity
  for Operators on Locally Convex Spaces*, arXiv:2509.12410 (2025) (source licensed under CC BY
  4.0).
-/

@[expose] public section

open SequenceSpace

namespace KotheSeqSpace

/-- Canonical `SequenceSpace.IsFrechetSequenceSpace` structure on $\lambda_p(A, J)$. -/
@[instance_reducible] noncomputable def isFrechetSequenceSpace {𝕜 J : Type*} [RCLike 𝕜]
    (A : J → ℕ → ℝ) (p : ℝ) [ValidParams A p] :
    IsFrechetSequenceSpace 𝕜 J (KotheSeqSpace 𝕜 A p) where
  toIsFrechetSpace := inferInstance
  coord := coordCLM
  coord_injective _ _ h := KotheSeqSpace.ext h

/-- Under `KotheSeqSpace.isFrechetSequenceSpace`, `SequenceSpace.seqCoord` evaluates the $j$-th
coordinate of `x`. -/
@[simp] theorem seqCoord_apply {𝕜 J : Type*} [RCLike 𝕜] (A : J → ℕ → ℝ) (p : ℝ)
    [ValidParams A p] (j : J) (x : KotheSeqSpace 𝕜 A p) :
    @seqCoord 𝕜 J (KotheSeqSpace 𝕜 A p) _ _ _ _ (isFrechetSequenceSpace A p) j x = x j :=
  coordCLM_apply j x

/-- Canonical bilateral basis `SequenceSpace.HasBilateralBasisInt` on $\lambda_p(A, \mathbb{Z})$
with unit vectors `KotheSeqSpace.single j 1`. -/
@[instance_reducible] noncomputable def hasBilateralBasisInt {𝕜 : Type*} [RCLike 𝕜]
    (A : ℤ → ℕ → ℝ) (p : ℝ) [ValidParams A p] :
    @HasBilateralBasisInt 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _ (isFrechetSequenceSpace A p) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  exact HasBilateralBasisInt.ofHasSum
    (fun j : ℤ ↦ single (A := A) (p := p) j (1 : 𝕜))
    (fun i j ↦ single_apply (A := A) (p := p) j i (1 : 𝕜))
    (fun x ↦ hasSum_smul_single_one x)

/-- The canonical bilateral basis vectors of $\lambda_p(A, \mathbb{Z})$ are `single j 1`. -/
theorem hasBilateralBasisInt_e {𝕜 : Type*} [RCLike 𝕜] (A : ℤ → ℕ → ℝ) (p : ℝ)
    [ValidParams A p] (j : ℤ) :
    @HasBilateralBasisInt.e 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _
      (isFrechetSequenceSpace A p) (hasBilateralBasisInt A p) j =
      single (A := A) (p := p) j (1 : 𝕜) :=
  ext_of_forall fun i ↦ by
    have h := @HasBilateralBasisInt.coord_e 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _
      (isFrechetSequenceSpace A p) (hasBilateralBasisInt A p) i j
    rw [seqCoord_apply] at h; rw [single_apply]; exact h

/-- Canonical unilateral basis `SequenceSpace.HasCanonicalBasisNat` on $\lambda_p(A, \mathbb{N})$
with unit vectors `KotheSeqSpace.single j 1`. -/
@[instance_reducible] noncomputable def hasCanonicalBasisNat {𝕜 : Type*} [RCLike 𝕜]
    (A : ℕ → ℕ → ℝ) (p : ℝ) [ValidParams A p] :
    @HasCanonicalBasisNat 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _ (isFrechetSequenceSpace A p) := by
  let _ := isFrechetSequenceSpace (𝕜 := 𝕜) A p
  exact HasCanonicalBasisNat.ofHasSum
    (fun j : ℕ ↦ single (A := A) (p := p) j (1 : 𝕜))
    (fun i j ↦ single_apply (A := A) (p := p) j i (1 : 𝕜))
    (fun x ↦ hasSum_smul_single_one x)

/-- The canonical unilateral basis vectors of $\lambda_p(A, \mathbb{N})$ are `single j 1`. -/
theorem hasCanonicalBasisNat_e {𝕜 : Type*} [RCLike 𝕜] (A : ℕ → ℕ → ℝ) (p : ℝ)
    [ValidParams A p] (j : ℕ) :
    @HasCanonicalBasisNat.e 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _
      (isFrechetSequenceSpace A p) (hasCanonicalBasisNat A p) j =
      single (A := A) (p := p) j (1 : 𝕜) :=
  ext_of_forall fun i ↦ by
    have h := @HasCanonicalBasisNat.coord_e 𝕜 _ (KotheSeqSpace 𝕜 A p) _ _ _
      (isFrechetSequenceSpace A p) (hasCanonicalBasisNat A p) i j
    rw [seqCoord_apply] at h; rw [single_apply]; exact h

end KotheSeqSpace
