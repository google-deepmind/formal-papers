module

public import PaperLib.RepresentationTheory.Tensor.External
public import PaperLib.RepresentationTheory.WreathProduct.Conjugacy
public import PaperLib.RepresentationTheory.WreathProduct.RibbonTableau
public import TauCeti.RepresentationTheory.Induction.Character
public import TauCeti.RepresentationTheory.Symmetric.Specht.Complex
public import TauCeti.RepresentationTheory.Tensor.Pi.Basic

import Mathlib.GroupTheory.Index
import TauCeti.LinearAlgebra.PiTensorProduct.Sigma

/-!
# Young Wreath Parabolic Subgroups and Specht–Kerber Representations

For a finite group `G` and a family `E : Fin r → FDRep ℂ G` of complex representations, this module
constructs the Young block decomposition of `Fin (MultiPartition.size lam)`, the Young wreath
parabolic subgroup `RepresentationTheory.WreathProduct.youngParabolic G lam`, the homogeneous wreath
Specht modules `RepresentationTheory.WreathProduct.homogeneousSpechtFDRep E mu`, and the induced
Specht–Kerber representations `RepresentationTheory.WreathProduct.spechtKerberFDRep E lam` and
`RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n lam`, together with their index
and dimension formulas.

## Main declarations

* `RepresentationTheory.WreathProduct.blockSigmaEquiv`,
  `RepresentationTheory.WreathProduct.blockLabel`,
  `RepresentationTheory.WreathProduct.youngBlock`,
  `RepresentationTheory.WreathProduct.blockEquiv`:
  consecutive interval block partition of `Fin (MultiPartition.size lam)`.
* `RepresentationTheory.WreathProduct.youngPermSubgroup`,
  `RepresentationTheory.WreathProduct.youngPermSubgroupMulEquiv`,
  `RepresentationTheory.WreathProduct.youngParabolic`,
  `RepresentationTheory.WreathProduct.index_youngParabolic`,
  `RepresentationTheory.WreathProduct.youngParabolicMulEquiv`:
  Young permutation subgroup, Young wreath parabolic subgroup, index formula, and product
  decomposition.
* `RepresentationTheory.WreathProduct.homogeneousSpechtFDRep`,
  `RepresentationTheory.WreathProduct.piExternalTensorFDRep`,
  `RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep`,
  `RepresentationTheory.WreathProduct.spechtKerberFDRep`,
  `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize`,
  `RepresentationTheory.WreathProduct.finrank_spechtKerberFDRep`:
  homogeneous wreath Specht modules, Specht–Kerber representations, and dimension formula.

## References

* Ron M. Adin, Yuval Roichman, *On characters of wreath products*, arXiv:2107.11899 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory MonoidalCategory
open scoped BigOperators TensorProduct

namespace RepresentationTheory.WreathProduct

/-! ### 1. Young Block Partition and Young Wreath Parabolic Subgroup -/

section YoungParabolic

private def finCastOfEq {m n : ℕ} (h : m = n) (k : Fin m) : Fin n :=
  ⟨k.val, h ▸ k.isLt⟩

private lemma sigmaMk_finCastOfEq {r : ℕ} (f : Fin r → ℕ) (p : Σ i : Fin r, Fin (f i))
    {j : Fin r} (hp : p.1 = j) :
    (⟨j, finCastOfEq (congrArg f hp) p.2⟩ : Σ i : Fin r, Fin (f i)) = p := by
  rcases p with ⟨i, k⟩
  dsimp at hp
  subst hp
  rfl

/-- Canonical equivalence between the disjoint union of block index sets
`Σ j : Fin r, Fin (lam j).card` and `Fin (MultiPartition.size lam)`. -/
def blockSigmaEquiv {r : ℕ} (lam : MultiPartition r) :
    (Σ j : Fin r, Fin (lam j).card) ≃ Fin (MultiPartition.size lam) :=
  finSigmaFinEquiv

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.blockSigmaEquiv`. -/
theorem blockSigmaEquiv_def {r : ℕ} (lam : MultiPartition r) :
    blockSigmaEquiv lam = finSigmaFinEquiv := (rfl)

private lemma blockSigmaEquiv_mk_finCastOfEq {r : ℕ} (lam : MultiPartition r)
    (x : Fin (MultiPartition.size lam)) {j : Fin r}
    (hp : ((blockSigmaEquiv lam).symm x).1 = j) :
    blockSigmaEquiv lam
      ⟨j, finCastOfEq (congrArg (fun i ↦ (lam i).card) hp)
        ((blockSigmaEquiv lam).symm x).2⟩ = x := by
  rw [sigmaMk_finCastOfEq (fun i ↦ (lam i).card) _ hp, (blockSigmaEquiv lam).apply_symm_apply]

/-- The block index `j : Fin r` to which `x : Fin (MultiPartition.size lam)` belongs. -/
def blockLabel {r : ℕ} (lam : MultiPartition r) (x : Fin (MultiPartition.size lam)) : Fin r :=
  ((blockSigmaEquiv lam).symm x).1

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.blockLabel`. -/
theorem blockLabel_def {r : ℕ} (lam : MultiPartition r) (x : Fin (MultiPartition.size lam)) :
    blockLabel lam x = ((blockSigmaEquiv lam).symm x).1 := (rfl)

/-- Evaluating `blockLabel lam` on `blockSigmaEquiv lam ⟨j, k⟩` returns `j`. -/
@[simp, grind =]
theorem blockLabel_blockSigmaEquiv {r : ℕ} (lam : MultiPartition r) (j : Fin r)
    (k : Fin (lam j).card) :
    blockLabel lam (blockSigmaEquiv lam ⟨j, k⟩) = j := by
  simp [blockLabel_def]

/-- The `j`-th consecutive interval block `B_j ⊆ Fin (MultiPartition.size lam)` of cardinality
`(lam j).card`. -/
def youngBlock {r : ℕ} (lam : MultiPartition r) (j : Fin r) :
    Set (Fin (MultiPartition.size lam)) :=
  Set.range fun k : Fin (lam j).card ↦ blockSigmaEquiv lam ⟨j, k⟩

/-- Membership in `youngBlock lam j` is characterized by `blockLabel lam x = j`. -/
@[simp, grind =]
theorem mem_youngBlock_iff {r : ℕ} (lam : MultiPartition r) (j : Fin r)
    (x : Fin (MultiPartition.size lam)) :
    x ∈ youngBlock lam j ↔ blockLabel lam x = j := by
  constructor
  · rintro ⟨k, rfl⟩
    exact blockLabel_blockSigmaEquiv lam j k
  · intro h
    refine ⟨finCastOfEq (congrArg (fun i ↦ (lam i).card) h) ((blockSigmaEquiv lam).symm x).2, ?_⟩
    exact blockSigmaEquiv_mk_finCastOfEq lam x h

/-- The canonical order-preserving bijection `Fin (lam j).card ≃ youngBlock lam j`. -/
noncomputable def blockEquiv {r : ℕ} (lam : MultiPartition r) (j : Fin r) :
    Fin (lam j).card ≃ youngBlock lam j :=
  Equiv.ofInjective (fun k : Fin (lam j).card ↦ blockSigmaEquiv lam ⟨j, k⟩) fun k₁ k₂ h ↦ by
    have hinj := (blockSigmaEquiv lam).injective h
    exact Fin.ext (Sigma.mk.inj_iff.mp hinj |>.2 |> eq_of_heq |> congrArg Fin.val)

/-- Underlying coordinate of `blockEquiv lam j k` in `Fin (MultiPartition.size lam)`. -/
@[simp, grind =]
theorem blockEquiv_apply_val {r : ℕ} (lam : MultiPartition r) (j : Fin r)
    (k : Fin (lam j).card) :
    (blockEquiv lam j k : Fin (MultiPartition.size lam)) = blockSigmaEquiv lam ⟨j, k⟩ := (rfl)

/-- `blockEquiv lam j` is strictly monotone on `Fin (lam j).card`. -/
theorem blockEquiv_strictMono {r : ℕ} (lam : MultiPartition r) (j : Fin r) :
    StrictMono fun k : Fin (lam j).card ↦ (blockEquiv lam j k : Fin (MultiPartition.size lam)) := by
  intro k₁ k₂ hk
  change (finSigmaFinEquiv (⟨j, k₁⟩ : Σ i : Fin r, Fin (lam i).card) : ℕ) <
    (finSigmaFinEquiv (⟨j, k₂⟩ : Σ i : Fin r, Fin (lam i).card) : ℕ)
  simp only [finSigmaFinEquiv_apply]
  omega

/-- The Young permutation subgroup
`S_{\mathbf{n}} ≤ \mathrm{Sym}(\mathrm{Fin}\,|\boldsymbol{\lambda}|)`
stabilizing every block `youngBlock lam j` (equivalently preserving `blockLabel lam`). -/
def youngPermSubgroup {r : ℕ} (lam : MultiPartition r) :
    Subgroup (Equiv.Perm (Fin (MultiPartition.size lam))) where
  carrier := {σ | ∀ x, blockLabel lam (σ x) = blockLabel lam x}
  mul_mem' {σ τ} hσ hτ x := by
    change blockLabel lam (σ (τ x)) = blockLabel lam x
    rw [hσ (τ x), hτ x]
  one_mem' _ := rfl
  inv_mem' {σ} hσ x := by
    have h := hσ (σ⁻¹ x)
    change blockLabel lam (σ (σ⁻¹ x)) = blockLabel lam (σ⁻¹ x) at h
    simpa using h.symm

/-- Membership in `youngPermSubgroup lam` is invariance of `blockLabel lam`. -/
@[simp, grind =]
theorem mem_youngPermSubgroup_iff {r : ℕ} (lam : MultiPartition r)
    (σ : Equiv.Perm (Fin (MultiPartition.size lam))) :
    σ ∈ youngPermSubgroup lam ↔ ∀ x, blockLabel lam (σ x) = blockLabel lam x :=
  Iff.rfl

/-- Membership in `youngPermSubgroup lam` is equivalent to stabilizing every block
`youngBlock lam j`. -/
theorem mem_youngPermSubgroup_iff_forall_block {r : ℕ} (lam : MultiPartition r)
    (σ : Equiv.Perm (Fin (MultiPartition.size lam))) :
    σ ∈ youngPermSubgroup lam ↔ ∀ j x, x ∈ youngBlock lam j → σ x ∈ youngBlock lam j := by
  simp only [mem_youngPermSubgroup_iff, mem_youngBlock_iff]
  refine ⟨fun h j x hx ↦ (h x).trans hx, fun h x ↦ h (blockLabel lam x) x rfl⟩

private lemma blockSigmaEquiv_inj_snd {r : ℕ} (lam : MultiPartition r) (j : Fin r)
    {a b : Fin (lam j).card}
    (h : blockSigmaEquiv lam ⟨j, a⟩ = blockSigmaEquiv lam ⟨j, b⟩) : a = b := by
  have hinj := (blockSigmaEquiv lam).injective h
  exact eq_of_heq (Sigma.mk.inj_iff.mp hinj).2

private def youngPermToFun {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) : Fin (lam j).card :=
  finCastOfEq (congrArg (fun i ↦ (lam i).card)
    ((σ.property (blockSigmaEquiv lam ⟨j, k⟩)).trans (blockLabel_blockSigmaEquiv lam j k)))
    ((blockSigmaEquiv lam).symm (σ.val (blockSigmaEquiv lam ⟨j, k⟩))).2

private def youngPermInvFun {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) : Fin (lam j).card :=
  finCastOfEq (congrArg (fun i ↦ (lam i).card)
    (((youngPermSubgroup lam).inv_mem σ.property (blockSigmaEquiv lam ⟨j, k⟩)).trans
      (blockLabel_blockSigmaEquiv lam j k)))
    ((blockSigmaEquiv lam).symm (σ.val⁻¹ (blockSigmaEquiv lam ⟨j, k⟩))).2

private lemma blockSigmaEquiv_youngPermToFun {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) :
    blockSigmaEquiv lam ⟨j, youngPermToFun lam σ j k⟩ = σ.val (blockSigmaEquiv lam ⟨j, k⟩) :=
  blockSigmaEquiv_mk_finCastOfEq lam (σ.val (blockSigmaEquiv lam ⟨j, k⟩))
    ((σ.property (blockSigmaEquiv lam ⟨j, k⟩)).trans (blockLabel_blockSigmaEquiv lam j k))

private lemma blockSigmaEquiv_youngPermInvFun {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) :
    blockSigmaEquiv lam ⟨j, youngPermInvFun lam σ j k⟩ = σ.val⁻¹ (blockSigmaEquiv lam ⟨j, k⟩) :=
  blockSigmaEquiv_mk_finCastOfEq lam (σ.val⁻¹ (blockSigmaEquiv lam ⟨j, k⟩))
    (((youngPermSubgroup lam).inv_mem σ.property (blockSigmaEquiv lam ⟨j, k⟩)).trans
      (blockLabel_blockSigmaEquiv lam j k))

private def youngPermRestrict {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) : Equiv.Perm (Fin (lam j).card) where
  toFun := youngPermToFun lam σ j
  invFun := youngPermInvFun lam σ j
  left_inv k := blockSigmaEquiv_inj_snd lam j
    ((blockSigmaEquiv_youngPermInvFun lam σ j (youngPermToFun lam σ j k)).trans
      ((congrArg (fun x ↦ σ.val⁻¹ x) (blockSigmaEquiv_youngPermToFun lam σ j k)).trans
        (Equiv.symm_apply_apply σ.val _)))
  right_inv k := blockSigmaEquiv_inj_snd lam j
    ((blockSigmaEquiv_youngPermToFun lam σ j (youngPermInvFun lam σ j k)).trans
      ((congrArg (fun x ↦ σ.val x) (blockSigmaEquiv_youngPermInvFun lam σ j k)).trans
        (Equiv.apply_symm_apply σ.val _)))

private lemma blockSigmaEquiv_youngPermRestrict {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) :
    blockSigmaEquiv lam ⟨j, youngPermRestrict lam σ j k⟩ = σ.val (blockSigmaEquiv lam ⟨j, k⟩) :=
  blockSigmaEquiv_youngPermToFun lam σ j k

/-- Canonical group isomorphism
`youngPermSubgroup lam ≃* ∀ j : Fin r, Equiv.Perm (Fin (lam j).card)` between the Young subgroup
and the direct product of block symmetric groups. -/
def youngPermSubgroupMulEquiv {r : ℕ} (lam : MultiPartition r) :
    youngPermSubgroup lam ≃* ∀ j : Fin r, Equiv.Perm (Fin (lam j).card) where
  toFun := youngPermRestrict lam
  invFun φ :=
    ⟨(blockSigmaEquiv lam).permCongr (Equiv.sigmaCongrRight φ), fun x ↦ by
      set p := (blockSigmaEquiv lam).symm x
      have hx : x = blockSigmaEquiv lam p := ((blockSigmaEquiv lam).apply_symm_apply x).symm
      rw [hx]
      simp [blockLabel_def]⟩
  left_inv σ := by
    apply Subtype.ext
    refine Equiv.ext fun x ↦ ?_
    set p := (blockSigmaEquiv lam).symm x
    have hx : x = blockSigmaEquiv lam p := ((blockSigmaEquiv lam).apply_symm_apply x).symm
    rw [hx]
    simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.sigmaCongrRight_apply]
    exact blockSigmaEquiv_youngPermRestrict lam σ p.1 p.2
  right_inv φ := by
    funext j
    refine Equiv.ext fun k ↦ ?_
    apply blockSigmaEquiv_inj_snd lam j
    rw [blockSigmaEquiv_youngPermRestrict]
    simp
  map_mul' σ τ := by
    funext j
    refine Equiv.ext fun k ↦ ?_
    rw [Pi.mul_apply, Equiv.Perm.mul_apply]
    apply blockSigmaEquiv_inj_snd lam j
    rw [blockSigmaEquiv_youngPermRestrict, Subgroup.coe_mul, Equiv.Perm.mul_apply,
      blockSigmaEquiv_youngPermRestrict, blockSigmaEquiv_youngPermRestrict]

/-- Action of `youngPermSubgroupMulEquiv lam σ j` in block coordinates. -/
@[simp, grind =]
theorem blockSigmaEquiv_youngPermSubgroupMulEquiv {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) :
    blockSigmaEquiv lam ⟨j, youngPermSubgroupMulEquiv lam σ j k⟩ =
      σ.val (blockSigmaEquiv lam ⟨j, k⟩) :=
  blockSigmaEquiv_youngPermRestrict lam σ j k

/-- Inverse action of `youngPermSubgroupMulEquiv lam σ j` in block coordinates. -/
@[grind =]
theorem blockSigmaEquiv_youngPermSubgroupMulEquiv_symm {r : ℕ} (lam : MultiPartition r)
    (σ : youngPermSubgroup lam) (j : Fin r) (k : Fin (lam j).card) :
    blockSigmaEquiv lam ⟨j, (youngPermSubgroupMulEquiv lam σ j)⁻¹ k⟩ =
      σ.val⁻¹ (blockSigmaEquiv lam ⟨j, k⟩) := by
  have hinv := blockSigmaEquiv_youngPermSubgroupMulEquiv lam σ⁻¹ j k
  have hmap : youngPermSubgroupMulEquiv lam σ⁻¹ j = (youngPermSubgroupMulEquiv lam σ j)⁻¹ := by
    rw [map_inv, Pi.inv_apply]
  rwa [hmap] at hinv

/-- Applying `(youngPermSubgroupMulEquiv lam).symm φ` to `blockSigmaEquiv lam ⟨j, k⟩`. -/
@[simp, grind =]
theorem youngPermSubgroupMulEquiv_symm_apply {r : ℕ} (lam : MultiPartition r)
    (φ : ∀ j : Fin r, Equiv.Perm (Fin (lam j).card)) (j : Fin r) (k : Fin (lam j).card) :
    ((youngPermSubgroupMulEquiv lam).symm φ : Equiv.Perm (Fin (MultiPartition.size lam)))
      (blockSigmaEquiv lam ⟨j, k⟩) =
      blockSigmaEquiv lam ⟨j, φ j k⟩ := by
  simp [youngPermSubgroupMulEquiv]

/-- Cardinality of `youngPermSubgroup lam`. -/
theorem natCard_youngPermSubgroup {r : ℕ} (lam : MultiPartition r) :
    Nat.card (youngPermSubgroup lam) = ∏ j : Fin r, (lam j).card.factorial := by
  rw [Nat.card_congr (youngPermSubgroupMulEquiv lam).toEquiv, Nat.card_pi]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [Nat.card_perm, Nat.card_fin]

/-- Index of `youngPermSubgroup lam` in `Equiv.Perm (Fin (MultiPartition.size lam))`. -/
@[simp]
theorem index_youngPermSubgroup {r : ℕ} (lam : MultiPartition r) :
    (youngPermSubgroup lam).index =
      (MultiPartition.size lam).factorial / ∏ j : Fin r, (lam j).card.factorial := by
  have hmul := Subgroup.card_mul_index (youngPermSubgroup lam)
  rw [natCard_youngPermSubgroup, Nat.card_perm, Nat.card_fin] at hmul
  have hpos : 0 < ∏ j : Fin r, (lam j).card.factorial :=
    Finset.prod_pos fun j _ ↦ Nat.factorial_pos _
  exact Nat.eq_div_of_mul_eq_right hpos.ne' hmul

/-- The Young wreath parabolic subgroup
`H_{\mathbf{n}} := \mathrm{pr}_{\mathrm{top}}^{-1}(\mathfrak{S}_{\mathbf{n}})
\le G \wr \mathfrak{S}_n`. -/
def youngParabolic (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    Subgroup (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :=
  (youngPermSubgroup lam).comap SemidirectProduct.rightHom

/-- Membership in `youngParabolic G lam` is membership of `.right` in `youngPermSubgroup lam`. -/
@[simp, grind =]
theorem mem_youngParabolic_iff {G : Type*} [Group G] {r : ℕ} (lam : MultiPartition r)
    (π : TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :
    π ∈ youngParabolic G lam ↔ π.right ∈ youngPermSubgroup lam :=
  Iff.rfl

/-- The full base group `(Fin (MultiPartition.size lam) → G)` embeds into `youngParabolic G lam`. -/
theorem inl_mem_youngParabolic {G : Type*} [Group G] {r : ℕ} (lam : MultiPartition r)
    (f : Fin (MultiPartition.size lam) → G) :
    (SemidirectProduct.inl f : TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) ∈
      youngParabolic G lam := by
  simp [mem_youngParabolic_iff]

/-- Index of `youngParabolic G lam` in `TauCeti.WreathProduct G (Fin (MultiPartition.size lam))`. -/
@[simp]
theorem index_youngParabolic (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    (youngParabolic G lam).index =
      (MultiPartition.size lam).factorial / ∏ j : Fin r, (lam j).card.factorial := by
  have hsurj : Function.Surjective
      (SemidirectProduct.rightHom :
        TauCeti.WreathProduct G (Fin (MultiPartition.size lam)) →*
          Equiv.Perm (Fin (MultiPartition.size lam))) :=
    fun σ ↦ ⟨⟨1, σ⟩, rfl⟩
  rw [youngParabolic, Subgroup.index_comap_of_surjective _ hsurj, index_youngPermSubgroup]

/-- `youngParabolic G lam` has finite index in
`TauCeti.WreathProduct G (Fin (MultiPartition.size lam))` for every group `G`. -/
instance instFiniteIndexYoungParabolic (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    (youngParabolic G lam).FiniteIndex where
  index_ne_zero := by
    have hmul := Subgroup.card_mul_index (youngPermSubgroup lam)
    rw [Nat.card_perm, Nat.card_fin] at hmul
    have hpos : 0 < (MultiPartition.size lam).factorial := Nat.factorial_pos _
    rw [index_youngParabolic, ← index_youngPermSubgroup]
    intro h0
    rw [h0, mul_zero] at hmul
    omega

/-- Canonical direct-product isomorphism
`youngParabolic G lam ≃* ∀ j : Fin r, TauCeti.WreathProduct G (Fin (lam j).card)` via coordinate
restriction to the Young blocks. -/
def youngParabolicMulEquiv (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    youngParabolic G lam ≃* ∀ j : Fin r, TauCeti.WreathProduct G (Fin (lam j).card) where
  toFun π j :=
    ⟨fun k ↦ π.val.left (blockSigmaEquiv lam ⟨j, k⟩),
      youngPermSubgroupMulEquiv lam ⟨π.val.right,
          (mem_youngParabolic_iff lam π.val).mp π.property⟩ j⟩
  invFun ψ :=
    ⟨⟨fun x ↦ (ψ ((blockSigmaEquiv lam).symm x).1).left ((blockSigmaEquiv lam).symm x).2,
        ((youngPermSubgroupMulEquiv lam).symm fun j ↦ (ψ j).right :
          Equiv.Perm (Fin (MultiPartition.size lam)))⟩,
      ((youngPermSubgroupMulEquiv lam).symm fun j ↦ (ψ j).right).property⟩
  left_inv π := by
    apply Subtype.ext
    apply SemidirectProduct.ext
    · funext x
      set p := (blockSigmaEquiv lam).symm x
      have hx : x = blockSigmaEquiv lam p := ((blockSigmaEquiv lam).apply_symm_apply x).symm
      have hp : (blockSigmaEquiv lam).symm (blockSigmaEquiv lam p) = p :=
        (blockSigmaEquiv lam).symm_apply_apply p
      rw [hx]
      dsimp only
      rw [hp]
    · exact congrArg Subtype.val
        ((youngPermSubgroupMulEquiv lam).symm_apply_apply
          ⟨π.val.right, (mem_youngParabolic_iff lam π.val).mp π.property⟩)
  right_inv ψ := by
    funext j
    apply SemidirectProduct.ext
    · funext k
      have hp : (blockSigmaEquiv lam).symm (blockSigmaEquiv lam ⟨j, k⟩) = ⟨j, k⟩ :=
        (blockSigmaEquiv lam).symm_apply_apply ⟨j, k⟩
      dsimp only
      rw [hp]
    · exact congrFun ((youngPermSubgroupMulEquiv lam).apply_symm_apply fun i ↦ (ψ i).right) j
  map_mul' π₁ π₂ := by
    funext j
    apply SemidirectProduct.ext
    · funext k
      simp only [Pi.mul_apply, TauCeti.PermutationWreathProduct.mul_left, Equiv.Perm.smul_def,
        blockSigmaEquiv_youngPermSubgroupMulEquiv_symm]
      rfl
    · exact congrFun (map_mul (youngPermSubgroupMulEquiv lam)
        (⟨π₁.val.right, (mem_youngParabolic_iff lam π₁.val).mp π₁.property⟩ : youngPermSubgroup lam)
        ⟨π₂.val.right, (mem_youngParabolic_iff lam π₂.val).mp π₂.property⟩) j

/-- Left base coordinate of `youngParabolicMulEquiv G lam π j`. -/
@[simp, grind =]
theorem youngParabolicMulEquiv_apply_left {G : Type*} [Group G] {r : ℕ} (lam : MultiPartition r)
    (π : youngParabolic G lam) (j : Fin r) (k : Fin (lam j).card) :
    (youngParabolicMulEquiv G lam π j).left k = π.val.left (blockSigmaEquiv lam ⟨j, k⟩) := (rfl)

/-- Right permutation coordinate of `youngParabolicMulEquiv G lam π j`. -/
@[simp, grind =]
theorem youngParabolicMulEquiv_apply_right {G : Type*} [Group G] {r : ℕ} (lam : MultiPartition r)
    (π : youngParabolic G lam) (j : Fin r) :
    (youngParabolicMulEquiv G lam π j).right =
      youngPermSubgroupMulEquiv lam ⟨π.val.right,
          (mem_youngParabolic_iff lam π.val).mp π.property⟩ j := (rfl)

end YoungParabolic

/-! ### 2. Homogeneous Wreath Specht Modules and Specht–Kerber Representations -/

section Definitions

private lemma finrank_piTensorProduct {k : Type*} [Field k] {ι : Type*} [Fintype ι]
    (M : ι → Type*) [∀ i, AddCommGroup (M i)] [∀ i, Module k (M i)] [∀ i, Module.Finite k (M i)] :
    Module.finrank k (⨂[k] i, M i) = ∏ i, Module.finrank k (M i) := by
  classical
  rw [Module.finrank_eq_card_basis (Basis.piTensorProduct fun i ↦ Module.finBasis k (M i)),
    Fintype.card_pi]
  simp

/-- The homogeneous wreath Specht module
`E \widetilde{\otimes} S^\mu := E^{\widetilde{\otimes} |\mu|} \otimes_{\mathbb{C}}
\mathrm{Inf}_{\mathfrak{S}_{|\mu|}}^{G \wr \mathfrak{S}_{|\mu|}}(S^\mu)`
in `FDRep ℂ (TauCeti.WreathProduct G (Fin mu.card))`. -/
noncomputable def homogeneousSpechtFDRep {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin mu.card)) :=
  FDRep.of (Representation.wreathTensor E.ρ (Fin mu.card)) ⊗
    (Action.res (FGModuleCat ℂ) SemidirectProduct.rightHom).obj
      (TauCeti.spechtModuleℂ (TauCeti.shapePartition mu))

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.homogeneousSpechtFDRep`. -/
theorem homogeneousSpechtFDRep_def {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) :
    homogeneousSpechtFDRep E mu =
      FDRep.of (Representation.wreathTensor E.ρ (Fin mu.card)) ⊗
        (Action.res (FGModuleCat ℂ) SemidirectProduct.rightHom).obj
          (TauCeti.spechtModuleℂ (TauCeti.shapePartition mu)) := (rfl)

/-- Dimension of the homogeneous wreath Specht module `homogeneousSpechtFDRep E mu`. -/
@[simp]
theorem finrank_homogeneousSpechtFDRep {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) :
    Module.finrank ℂ (homogeneousSpechtFDRep E mu) =
      Module.finrank ℂ E ^ mu.card *
        Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition mu)) := by
  rw [homogeneousSpechtFDRep_def]
  change Module.finrank ℂ ((⨂[ℂ] _ : Fin mu.card, E.V) ⊗[ℂ]
    (TauCeti.spechtModuleℂ (TauCeti.shapePartition mu)).V) = _
  rw [Module.finrank_tensorProduct, finrank_piTensorProduct, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]

/-- Character of `homogeneousSpechtFDRep E mu` at
`π : TauCeti.WreathProduct G (Fin mu.card)`. -/
@[simp]
theorem character_homogeneousSpechtFDRep {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) (π : TauCeti.WreathProduct G (Fin mu.card)) :
    (homogeneousSpechtFDRep E mu).character π =
      (Representation.wreathTensor E.ρ (Fin mu.card)).character π *
        (TauCeti.spechtModuleℂ (TauCeti.shapePartition mu)).character π.right := by
  rw [homogeneousSpechtFDRep_def, FDRep.char_tensor, Pi.mul_apply, FDRep.character_of,
    FDRep.character_actionRes]
  rfl

/-- Finite external tensor product `⊠_{i : ι} V i` in `FDRep ℂ (∀ i, H i)` for a family of
finite-dimensional complex representations `V : ∀ i, FDRep ℂ (H i)`. -/
noncomputable def piExternalTensorFDRep {ι : Type} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] (V : ∀ i, FDRep ℂ (H i)) :
    FDRep ℂ (∀ i, H i) :=
  FDRep.of (Representation.piTensorProduct fun i ↦
    (V i).ρ.comp (Pi.evalMonoidHom H i))

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.piExternalTensorFDRep`. -/
theorem piExternalTensorFDRep_def {ι : Type} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] (V : ∀ i, FDRep ℂ (H i)) :
    piExternalTensorFDRep V =
      FDRep.of (Representation.piTensorProduct fun i ↦
        (V i).ρ.comp (Pi.evalMonoidHom H i)) := (rfl)

/-- Dimension of `piExternalTensorFDRep V` is the product of the factor dimensions. -/
@[simp]
theorem finrank_piExternalTensorFDRep {ι : Type} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] (V : ∀ i, FDRep ℂ (H i)) :
    Module.finrank ℂ (piExternalTensorFDRep V) = ∏ i : ι, Module.finrank ℂ (V i) := by
  rw [piExternalTensorFDRep_def]
  exact finrank_piTensorProduct fun i ↦ (V i).V

/-- Character of `piExternalTensorFDRep V` at `h : ∀ i, H i` is the product of the factor
characters. -/
@[simp]
theorem character_piExternalTensorFDRep {ι : Type} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] (V : ∀ i, FDRep ℂ (H i)) (h : ∀ i, H i) :
    (piExternalTensorFDRep V).character h = ∏ i : ι, (V i).character (h i) := by
  rw [piExternalTensorFDRep_def, FDRep.character_of, Representation.character,
    Representation.piTensorProduct_apply, PiTensorProduct.trace_map]
  rfl

/-- Pullback of the external tensor product `⊠_{j : Fin r} homogeneousSpechtFDRep (E j) (lam j)`
along `youngParabolicMulEquiv G lam` to `FDRep ℂ (youngParabolic G lam)`. -/
noncomputable def spechtKerberParabolicFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    FDRep ℂ (youngParabolic G lam) :=
  (Action.res (FGModuleCat ℂ) (youngParabolicMulEquiv G lam).toMonoidHom).obj
    (piExternalTensorFDRep fun j ↦ homogeneousSpechtFDRep (E j) (lam j))

/-- Definitional unfolding of
`RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep`. -/
theorem spechtKerberParabolicFDRep_def {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    spechtKerberParabolicFDRep E lam =
      (Action.res (FGModuleCat ℂ) (youngParabolicMulEquiv G lam).toMonoidHom).obj
        (piExternalTensorFDRep fun j ↦ homogeneousSpechtFDRep (E j) (lam j)) := (rfl)

/-- Dimension of `spechtKerberParabolicFDRep E lam`. -/
@[simp]
theorem finrank_spechtKerberParabolicFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    Module.finrank ℂ (spechtKerberParabolicFDRep E lam) =
      ∏ j : Fin r, Module.finrank ℂ (E j) ^ (lam j).card *
        Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam j))) := by
  rw [spechtKerberParabolicFDRep_def]
  change Module.finrank ℂ (piExternalTensorFDRep fun j ↦ homogeneousSpechtFDRep (E j) (lam j)) = _
  simp

/-- The **Specht–Kerber representation**
`W^{\boldsymbol{\lambda}} := \mathrm{Ind}_{H_{\mathbf{n}}}^{G \wr \mathfrak{S}_n}
\bigl(\boxtimes_{j \in \mathrm{Fin}\,r} (E_j \widetilde{\otimes} S^{\lambda^{(j)}})\bigr)`
in `FDRep ℂ (TauCeti.WreathProduct G (Fin (MultiPartition.size lam)))`. -/
noncomputable def spechtKerberFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :=
  TauCeti.indFDRep (spechtKerberParabolicFDRep E lam)

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.spechtKerberFDRep`. -/
theorem spechtKerberFDRep_def {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    spechtKerberFDRep E lam = TauCeti.indFDRep (spechtKerberParabolicFDRep E lam) := (rfl)

/-- **Dimension formula for Specht–Kerber representations**:
`\dim_{\mathbb{C}}(W^{\boldsymbol{\lambda}}) = \frac{|\boldsymbol{\lambda}|!}{\prod_j n_j!}
\prod_j (\dim_{\mathbb{C}} E_j)^{n_j} \dim_{\mathbb{C}}(S^{\lambda^{(j)}})`. -/
theorem finrank_spechtKerberFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    Module.finrank ℂ (spechtKerberFDRep E lam) =
      ((MultiPartition.size lam).factorial / ∏ j : Fin r, (lam j).card.factorial) *
        ∏ j : Fin r, Module.finrank ℂ (E j) ^ (lam j).card *
          Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam j))) := by
  rw [spechtKerberFDRep_def, TauCeti.finrank_indFDRep, index_youngParabolic,
    finrank_spechtKerberParabolicFDRep]

/-- Fixed-size packaging of `spechtKerberFDRep` on `TauCeti.WreathProduct G (Fin n)` for
`lam : {lam : MultiPartition r // MultiPartition.size lam = n}`. -/
noncomputable def spechtKerberFDRepOfSize {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin n)) :=
  (Action.res (FGModuleCat ℂ)
    (TauCeti.WreathProduct.congr (finCongr lam.property.symm)).toMonoidHom).obj
    (spechtKerberFDRep E lam.val)

/-- Definitional unfolding of `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize`. -/
theorem spechtKerberFDRepOfSize_def {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    spechtKerberFDRepOfSize E n lam =
      (Action.res (FGModuleCat ℂ)
        (TauCeti.WreathProduct.congr (finCongr lam.property.symm)).toMonoidHom).obj
        (spechtKerberFDRep E lam.val) := (rfl)

/-- Dimension of `spechtKerberFDRepOfSize E n lam`. -/
theorem finrank_spechtKerberFDRepOfSize {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    Module.finrank ℂ (spechtKerberFDRepOfSize E n lam) =
      (n.factorial / ∏ j : Fin r, (lam.val j).card.factorial) *
        ∏ j : Fin r, Module.finrank ℂ (E j) ^ (lam.val j).card *
          Module.finrank ℂ (TauCeti.spechtModuleℂ (TauCeti.shapePartition (lam.val j))) := by
  rw [spechtKerberFDRepOfSize_def]
  change Module.finrank ℂ (spechtKerberFDRep E lam.val) = _
  rw [finrank_spechtKerberFDRep, lam.property]

end Definitions

end RepresentationTheory.WreathProduct

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-23"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.WreathProduct

/-- Compat shim for `RepresentationTheory.WreathProduct.blockSigmaEquiv`. -/
abbrev blockSigmaEquiv {r : ℕ} (lam : MultiPartition r) :
    (Σ j : Fin r, Fin (lam j).card) ≃ Fin (MultiPartition.size lam) :=
  RepresentationTheory.WreathProduct.blockSigmaEquiv lam

/-- Compat shim for `RepresentationTheory.WreathProduct.blockSigmaEquiv_def`. -/
alias blockSigmaEquiv_def := RepresentationTheory.WreathProduct.blockSigmaEquiv_def

/-- Compat shim for `RepresentationTheory.WreathProduct.blockLabel`. -/
abbrev blockLabel {r : ℕ} (lam : MultiPartition r) (x : Fin (MultiPartition.size lam)) : Fin r :=
  RepresentationTheory.WreathProduct.blockLabel lam x

/-- Compat shim for `RepresentationTheory.WreathProduct.blockLabel_def`. -/
alias blockLabel_def := RepresentationTheory.WreathProduct.blockLabel_def

/-- Compat shim for `RepresentationTheory.WreathProduct.blockLabel_blockSigmaEquiv`. -/
alias blockLabel_blockSigmaEquiv :=
  RepresentationTheory.WreathProduct.blockLabel_blockSigmaEquiv

/-- Compat shim for `RepresentationTheory.WreathProduct.youngBlock`. -/
abbrev youngBlock {r : ℕ} (lam : MultiPartition r) (j : Fin r) :
    Set (Fin (MultiPartition.size lam)) :=
  RepresentationTheory.WreathProduct.youngBlock lam j

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_youngBlock_iff`. -/
alias mem_youngBlock_iff := RepresentationTheory.WreathProduct.mem_youngBlock_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.blockEquiv`. -/
noncomputable abbrev blockEquiv {r : ℕ} (lam : MultiPartition r) (j : Fin r) :
    Fin (lam j).card ≃ youngBlock lam j :=
  RepresentationTheory.WreathProduct.blockEquiv lam j

/-- Compat shim for `RepresentationTheory.WreathProduct.blockEquiv_apply_val`. -/
alias blockEquiv_apply_val := RepresentationTheory.WreathProduct.blockEquiv_apply_val

/-- Compat shim for `RepresentationTheory.WreathProduct.blockEquiv_strictMono`. -/
alias blockEquiv_strictMono := RepresentationTheory.WreathProduct.blockEquiv_strictMono

/-- Compat shim for `RepresentationTheory.WreathProduct.youngPermSubgroup`. -/
abbrev youngPermSubgroup {r : ℕ} (lam : MultiPartition r) :
    Subgroup (Equiv.Perm (Fin (MultiPartition.size lam))) :=
  RepresentationTheory.WreathProduct.youngPermSubgroup lam

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_youngPermSubgroup_iff`. -/
alias mem_youngPermSubgroup_iff := RepresentationTheory.WreathProduct.mem_youngPermSubgroup_iff

/-- Compat shim for
`RepresentationTheory.WreathProduct.mem_youngPermSubgroup_iff_forall_block`. -/
alias mem_youngPermSubgroup_iff_forall_block :=
  RepresentationTheory.WreathProduct.mem_youngPermSubgroup_iff_forall_block

/-- Compat shim for `RepresentationTheory.WreathProduct.youngPermSubgroupMulEquiv`. -/
abbrev youngPermSubgroupMulEquiv {r : ℕ} (lam : MultiPartition r) :
    youngPermSubgroup lam ≃* ∀ j : Fin r, Equiv.Perm (Fin (lam j).card) :=
  RepresentationTheory.WreathProduct.youngPermSubgroupMulEquiv lam

/-- Compat shim for
`RepresentationTheory.WreathProduct.blockSigmaEquiv_youngPermSubgroupMulEquiv`. -/
alias blockSigmaEquiv_youngPermSubgroupMulEquiv :=
  RepresentationTheory.WreathProduct.blockSigmaEquiv_youngPermSubgroupMulEquiv

/-- Compat shim for
`RepresentationTheory.WreathProduct.blockSigmaEquiv_youngPermSubgroupMulEquiv_symm`. -/
alias blockSigmaEquiv_youngPermSubgroupMulEquiv_symm :=
  RepresentationTheory.WreathProduct.blockSigmaEquiv_youngPermSubgroupMulEquiv_symm

/-- Compat shim for
`RepresentationTheory.WreathProduct.youngPermSubgroupMulEquiv_symm_apply`. -/
alias youngPermSubgroupMulEquiv_symm_apply :=
  RepresentationTheory.WreathProduct.youngPermSubgroupMulEquiv_symm_apply

/-- Compat shim for `RepresentationTheory.WreathProduct.natCard_youngPermSubgroup`. -/
alias natCard_youngPermSubgroup := RepresentationTheory.WreathProduct.natCard_youngPermSubgroup

/-- Compat shim for `RepresentationTheory.WreathProduct.index_youngPermSubgroup`. -/
alias index_youngPermSubgroup := RepresentationTheory.WreathProduct.index_youngPermSubgroup

/-- Compat shim for `RepresentationTheory.WreathProduct.youngParabolic`. -/
abbrev youngParabolic (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    Subgroup (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :=
  RepresentationTheory.WreathProduct.youngParabolic G lam

/-- Compat shim for `RepresentationTheory.WreathProduct.mem_youngParabolic_iff`. -/
alias mem_youngParabolic_iff := RepresentationTheory.WreathProduct.mem_youngParabolic_iff

/-- Compat shim for `RepresentationTheory.WreathProduct.inl_mem_youngParabolic`. -/
alias inl_mem_youngParabolic := RepresentationTheory.WreathProduct.inl_mem_youngParabolic

/-- Compat shim for `RepresentationTheory.WreathProduct.index_youngParabolic`. -/
alias index_youngParabolic := RepresentationTheory.WreathProduct.index_youngParabolic

/-- Compat shim for `RepresentationTheory.WreathProduct.instFiniteIndexYoungParabolic`. -/
abbrev instFiniteIndexYoungParabolic (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    (youngParabolic G lam).FiniteIndex :=
  RepresentationTheory.WreathProduct.instFiniteIndexYoungParabolic G lam

/-- Compat shim for `RepresentationTheory.WreathProduct.youngParabolicMulEquiv`. -/
abbrev youngParabolicMulEquiv (G : Type*) [Group G] {r : ℕ} (lam : MultiPartition r) :
    youngParabolic G lam ≃* ∀ j : Fin r, TauCeti.WreathProduct G (Fin (lam j).card) :=
  RepresentationTheory.WreathProduct.youngParabolicMulEquiv G lam

/-- Compat shim for `RepresentationTheory.WreathProduct.youngParabolicMulEquiv_apply_left`. -/
alias youngParabolicMulEquiv_apply_left :=
  RepresentationTheory.WreathProduct.youngParabolicMulEquiv_apply_left

/-- Compat shim for `RepresentationTheory.WreathProduct.youngParabolicMulEquiv_apply_right`. -/
alias youngParabolicMulEquiv_apply_right :=
  RepresentationTheory.WreathProduct.youngParabolicMulEquiv_apply_right

/-- Compat shim for `RepresentationTheory.WreathProduct.homogeneousSpechtFDRep`. -/
noncomputable abbrev homogeneousSpechtFDRep {G : Type*} [Group G]
    (E : FDRep ℂ G) (mu : YoungDiagram) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin mu.card)) :=
  RepresentationTheory.WreathProduct.homogeneousSpechtFDRep E mu

/-- Compat shim for `RepresentationTheory.WreathProduct.homogeneousSpechtFDRep_def`. -/
alias homogeneousSpechtFDRep_def := RepresentationTheory.WreathProduct.homogeneousSpechtFDRep_def

/-- Compat shim for `RepresentationTheory.WreathProduct.finrank_homogeneousSpechtFDRep`. -/
alias finrank_homogeneousSpechtFDRep :=
  RepresentationTheory.WreathProduct.finrank_homogeneousSpechtFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.character_homogeneousSpechtFDRep`. -/
alias character_homogeneousSpechtFDRep :=
  RepresentationTheory.WreathProduct.character_homogeneousSpechtFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.piExternalTensorFDRep`. -/
noncomputable abbrev piExternalTensorFDRep {ι : Type} [Fintype ι] {H : ι → Type*}
    [∀ i, Group (H i)] (V : ∀ i, FDRep ℂ (H i)) :
    FDRep ℂ (∀ i, H i) :=
  RepresentationTheory.WreathProduct.piExternalTensorFDRep V

/-- Compat shim for `RepresentationTheory.WreathProduct.piExternalTensorFDRep_def`. -/
alias piExternalTensorFDRep_def := RepresentationTheory.WreathProduct.piExternalTensorFDRep_def

/-- Compat shim for `RepresentationTheory.WreathProduct.finrank_piExternalTensorFDRep`. -/
alias finrank_piExternalTensorFDRep :=
  RepresentationTheory.WreathProduct.finrank_piExternalTensorFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.character_piExternalTensorFDRep`. -/
alias character_piExternalTensorFDRep :=
  RepresentationTheory.WreathProduct.character_piExternalTensorFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep`. -/
noncomputable abbrev spechtKerberParabolicFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    FDRep ℂ (youngParabolic G lam) :=
  RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep E lam

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep_def`. -/
alias spechtKerberParabolicFDRep_def :=
  RepresentationTheory.WreathProduct.spechtKerberParabolicFDRep_def

/-- Compat shim for `RepresentationTheory.WreathProduct.finrank_spechtKerberParabolicFDRep`. -/
alias finrank_spechtKerberParabolicFDRep :=
  RepresentationTheory.WreathProduct.finrank_spechtKerberParabolicFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRep`. -/
noncomputable abbrev spechtKerberFDRep {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (lam : MultiPartition r) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin (MultiPartition.size lam))) :=
  RepresentationTheory.WreathProduct.spechtKerberFDRep E lam

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRep_def`. -/
alias spechtKerberFDRep_def := RepresentationTheory.WreathProduct.spechtKerberFDRep_def

/-- Compat shim for `RepresentationTheory.WreathProduct.finrank_spechtKerberFDRep`. -/
alias finrank_spechtKerberFDRep := RepresentationTheory.WreathProduct.finrank_spechtKerberFDRep

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize`. -/
noncomputable abbrev spechtKerberFDRepOfSize {G : Type*} [Group G] {r : ℕ}
    (E : Fin r → FDRep ℂ G) (n : ℕ)
    (lam : {lam : MultiPartition r // MultiPartition.size lam = n}) :
    FDRep ℂ (TauCeti.WreathProduct G (Fin n)) :=
  RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize E n lam

/-- Compat shim for `RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_def`. -/
alias spechtKerberFDRepOfSize_def := RepresentationTheory.WreathProduct.spechtKerberFDRepOfSize_def

/-- Compat shim for `RepresentationTheory.WreathProduct.finrank_spechtKerberFDRepOfSize`. -/
alias finrank_spechtKerberFDRepOfSize :=
  RepresentationTheory.WreathProduct.finrank_spechtKerberFDRepOfSize

end TauCeti.WreathProduct
