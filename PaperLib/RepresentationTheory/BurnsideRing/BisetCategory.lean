module

public import PaperLib.RepresentationTheory.BurnsideRing.BifreeBiset
public import PaperLib.RepresentationTheory.BurnsideRing.Multiplication
public import Mathlib.GroupTheory.Goursat

import Mathlib.Algebra.Group.Action.Sigma

/-!
# The Biset Grothendieck Group, Elementary Bisets, and Bouc's Decomposition Lemma

This module formalizes the biset Grothendieck group $B(H, G)$ of finite $(H, G)$-bisets, bilinear
composition via the amalgamated biset product, external Cartesian products of bisets, elementary
bisets (restriction, induction, inflation, deflation, and group isomorphism), and Bouc's
five-factor decomposition of transitive bisets via Goursat's lemma.

## Main declarations
- `MulAction.BisetProd`, `MulAction.OfProdSet`, `MulAction.CrossBiset`, `MulAction.RightHomBiset`,
  `MulAction.LeftHomBiset`, `MulAction.amalgamatedBisetAssocEquiv`: biset carrier adapters and
  associativity bijection for amalgamated biset products.
- `BurnsideRing.BisetGroup`, `BurnsideRing.BisetGroup.ofBiset`, `BurnsideRing.BisetGroup.comp`,
  `BurnsideRing.BisetGroup.id`, `BurnsideRing.BisetGroup.cross`: Grothendieck group $B(H, G)$,
  amalgamated composition, identity bisets, and external Cartesian products.
- `BurnsideRing.rightHomBiset`, `BurnsideRing.leftHomBiset`, `BurnsideRing.resBiset`,
  `BurnsideRing.indBiset`, `BurnsideRing.infBiset`, `BurnsideRing.defBiset`,
  `BurnsideRing.isoBiset`: elementary bisets associated to group homomorphisms, subgroups, normal
  quotients, and group isomorphisms.
- `BurnsideRing.boucFst`, `BurnsideRing.boucSnd`, `BurnsideRing.boucFstKer`,
  `BurnsideRing.boucSndKer`, `BurnsideRing.boucQuotEquiv`,
  `BurnsideRing.basis_eq_elementary_comp`, `BurnsideRing.exists_elementary_comp_eq_basis`: Goursat
  data and Bouc's five-factor decomposition lemma.

## References

* Ibrahima Tounkara, *Simplicial Burnside ring*, arXiv:2109.12620 (2021) (source licensed under
  CC BY 4.0).
-/

public section

open scoped Pointwise

namespace MulAction

/-- Wrapper equipping an $(H, G)$-biset $U$ with the left $(H \times G)$-action
$(h, g) \cdot u = h \cdot u \cdot g^{-1}$. -/
@[ext] structure BisetProd (H G U : Type*) where
  /-- Wrap an element of $U$ into `BisetProd H G U`. -/
  ofBiset ::
  /-- Underlying element of $U$. -/
  val : U

/-- Canonical bijection `BisetProd H G U ≃ U`. -/
def BisetProd.equiv (H G U : Type*) : BisetProd H G U ≃ U :=
  ⟨BisetProd.val, BisetProd.ofBiset, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma BisetProd.equiv_def (H G U : Type*) :
    BisetProd.equiv H G U = ⟨BisetProd.val, BisetProd.ofBiset, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] lemma BisetProd.equiv_apply {H G U : Type*} (x : BisetProd H G U) :
    BisetProd.equiv H G U x = x.val := by rfl

@[simp, grind =] lemma BisetProd.equiv_symm_apply {H G U : Type*} (u : U) :
    (BisetProd.equiv H G U).symm u = BisetProd.ofBiset u := by rfl

/-- Finiteness of `BisetProd H G U` from finiteness of $U$. -/
instance instFiniteBisetProd {H G U : Type*} [Finite U] : Finite (BisetProd H G U) :=
  Finite.of_equiv U (BisetProd.equiv H G U).symm

/-- Emptiness of `BisetProd H G U` from emptiness of $U$. -/
instance instIsEmptyBisetProd {H G U : Type*} [IsEmpty U] : IsEmpty (BisetProd H G U) :=
  (BisetProd.equiv H G U).isEmpty

/-- Left $(H \times G)$-scalar multiplication on `BisetProd H G U`. -/
instance instSMulBisetProd {H G U : Type*} [Group H] [Group G] [MulAction H U] [MulAction Gᵐᵒᵖ U] :
    SMul (H × G) (BisetProd H G U) := ⟨fun p x ↦ ⟨bisetProdSMul p x.val⟩⟩

@[simp, grind =] lemma BisetProd.val_smul {H G U : Type*} [Group H] [Group G] [MulAction H U]
    [MulAction Gᵐᵒᵖ U] (p : H × G) (x : BisetProd H G U) :
    (p • x).val = bisetProdSMul p x.val := by rfl

/-- Left $(H \times G)$-action on `BisetProd H G U`. -/
instance instMulActionBisetProd {H G U : Type*} [Group H] [Group G] [MulAction H U]
    [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] : MulAction (H × G) (BisetProd H G U) where
  one_smul x := BisetProd.ext (bisetProdSMul_one x.val)
  mul_smul p₁ p₂ x := BisetProd.ext (bisetProdSMul_mul p₁ p₂ x.val)

/-- Wrapper equipping a left $(H \times G)$-set $X$ with the $(H, G)$-biset actions
$h \cdot x = (h, 1) \cdot x$ and $x \cdot g = (1, g^{-1}) \cdot x$. -/
@[ext] structure OfProdSet (H G X : Type*) where
  /-- Wrap an element of $X$ into `OfProdSet H G X`. -/
  ofProd ::
  /-- Underlying element of $X$. -/
  val : X

/-- Canonical bijection `OfProdSet H G X ≃ X`. -/
def OfProdSet.equiv (H G X : Type*) : OfProdSet H G X ≃ X :=
  ⟨OfProdSet.val, OfProdSet.ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma OfProdSet.equiv_def (H G X : Type*) :
    OfProdSet.equiv H G X = ⟨OfProdSet.val, OfProdSet.ofProd, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] lemma OfProdSet.equiv_apply {H G X : Type*} (x : OfProdSet H G X) :
    OfProdSet.equiv H G X x = x.val := by rfl

@[simp, grind =] lemma OfProdSet.equiv_symm_apply {H G X : Type*} (x : X) :
    (OfProdSet.equiv H G X).symm x = OfProdSet.ofProd x := by rfl

/-- Finiteness of `OfProdSet H G X` from finiteness of $X$. -/
instance instFiniteOfProdSet {H G X : Type*} [Finite X] : Finite (OfProdSet H G X) :=
  Finite.of_equiv X (OfProdSet.equiv H G X).symm

/-- Left $H$-scalar multiplication on `OfProdSet H G X`. -/
instance instSMulLeftOfProdSet {H G X : Type*} [Group H] [Group G] [MulAction (H × G) X] :
    SMul H (OfProdSet H G X) := ⟨fun h x ↦ ⟨(h, (1 : G)) • x.val⟩⟩

@[simp, grind =] lemma OfProdSet.val_left_smul {H G X : Type*} [Group H] [Group G]
    [MulAction (H × G) X] (h : H) (x : OfProdSet H G X) :
    (h • x).val = (h, (1 : G)) • x.val := by rfl

/-- Left $H$-action on `OfProdSet H G X`. -/
instance instMulActionLeftOfProdSet {H G X : Type*} [Group H] [Group G] [MulAction (H × G) X] :
    MulAction H (OfProdSet H G X) where
  one_smul x := OfProdSet.ext (by rw [OfProdSet.val_left_smul, ← Prod.one_eq_mk, one_smul])
  mul_smul h₁ h₂ x := OfProdSet.ext (by simp [← mul_smul])

/-- Right $G$-scalar multiplication on `OfProdSet H G X`. -/
instance instSMulRightOfProdSet {H G X : Type*} [Group H] [Group G] [MulAction (H × G) X] :
    SMul Gᵐᵒᵖ (OfProdSet H G X) := ⟨fun r x ↦ ⟨((1 : H), (MulOpposite.unop r)⁻¹) • x.val⟩⟩

@[simp, grind =] lemma OfProdSet.val_right_smul {H G X : Type*} [Group H] [Group G]
    [MulAction (H × G) X] (r : Gᵐᵒᵖ) (x : OfProdSet H G X) :
    (r • x).val = ((1 : H), (MulOpposite.unop r)⁻¹) • x.val := by rfl

/-- Right $G$-action on `OfProdSet H G X`. -/
instance instMulActionRightOfProdSet {H G X : Type*} [Group H] [Group G] [MulAction (H × G) X] :
    MulAction Gᵐᵒᵖ (OfProdSet H G X) where
  one_smul x := OfProdSet.ext (by
    rw [OfProdSet.val_right_smul, MulOpposite.unop_one, inv_one, ← Prod.one_eq_mk, one_smul])
  mul_smul r₁ r₂ x := OfProdSet.ext (by simp [MulOpposite.unop_mul, mul_inv_rev, ← mul_smul])

/-- Commutativity of left $H$-action and right $G$-action on `OfProdSet H G X`. -/
instance instSMulCommClassOfProdSet {H G X : Type*} [Group H] [Group G] [MulAction (H × G) X] :
    SMulCommClass H Gᵐᵒᵖ (OfProdSet H G X) :=
  ⟨fun _ _ _ ↦ OfProdSet.ext (by simp [← mul_smul])⟩

/-- External Cartesian product $U \times V$ of a $(G_2, G_1)$-biset $U$ and an $(H_2, H_1)$-biset
$V$, carrying componentwise $(G_2 \times H_2, G_1 \times H_1)$-biset actions. -/
@[ext] structure CrossBiset (U V : Type*) where
  /-- Pair an element of $U$ and an element of $V$. -/
  mk ::
  /-- First component in $U$. -/
  fst : U
  /-- Second component in $V$. -/
  snd : V

/-- Canonical bijection `CrossBiset U V ≃ U × V`. -/
def CrossBiset.equiv (U V : Type*) : CrossBiset U V ≃ U × V :=
  ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

lemma CrossBiset.equiv_def (U V : Type*) : CrossBiset.equiv U V =
    ⟨fun x ↦ (x.fst, x.snd), fun p ↦ ⟨p.1, p.2⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩ := by rfl

@[simp, grind =] lemma CrossBiset.equiv_apply {U V : Type*} (x : CrossBiset U V) :
    CrossBiset.equiv U V x = (x.fst, x.snd) := by rfl

/-- Finiteness of `CrossBiset U V` from finiteness of $U$ and $V$. -/
instance instFiniteCrossBiset {U V : Type*} [Finite U] [Finite V] : Finite (CrossBiset U V) :=
  Finite.of_equiv (U × V) (CrossBiset.equiv U V).symm

/-- Componentwise left $(G_2 \times H_2)$-scalar multiplication on `CrossBiset U V`. -/
instance instSMulLeftCrossBiset {G₂ H₂ U V : Type*} [Group G₂] [Group H₂] [MulAction G₂ U]
    [MulAction H₂ V] : SMul (G₂ × H₂) (CrossBiset U V) := ⟨fun p x ↦ ⟨p.1 • x.fst, p.2 • x.snd⟩⟩

@[simp, grind =] lemma CrossBiset.fst_left_smul {G₂ H₂ U V : Type*} [Group G₂] [Group H₂]
    [MulAction G₂ U] [MulAction H₂ V] (p : G₂ × H₂) (x : CrossBiset U V) :
    (p • x).fst = p.1 • x.fst := by rfl

@[simp, grind =] lemma CrossBiset.snd_left_smul {G₂ H₂ U V : Type*} [Group G₂] [Group H₂]
    [MulAction G₂ U] [MulAction H₂ V] (p : G₂ × H₂) (x : CrossBiset U V) :
    (p • x).snd = p.2 • x.snd := by rfl

/-- Componentwise left $(G_2 \times H_2)$-action on `CrossBiset U V`. -/
instance instMulActionLeftCrossBiset {G₂ H₂ U V : Type*} [Group G₂] [Group H₂] [MulAction G₂ U]
    [MulAction H₂ V] : MulAction (G₂ × H₂) (CrossBiset U V) where
  one_smul x := CrossBiset.ext (one_smul G₂ x.fst) (one_smul H₂ x.snd)
  mul_smul p₁ p₂ x := CrossBiset.ext (mul_smul p₁.1 p₂.1 x.fst) (mul_smul p₁.2 p₂.2 x.snd)

/-- Componentwise right $(G_1 \times H_1)$-scalar multiplication on `CrossBiset U V`. -/
instance instSMulRightCrossBiset {G₁ H₁ U V : Type*} [Group G₁] [Group H₁] [MulAction G₁ᵐᵒᵖ U]
    [MulAction H₁ᵐᵒᵖ V] : SMul (G₁ × H₁)ᵐᵒᵖ (CrossBiset U V) :=
  ⟨fun r x ↦ ⟨MulOpposite.op (MulOpposite.unop r).1 • x.fst,
    MulOpposite.op (MulOpposite.unop r).2 • x.snd⟩⟩

@[simp, grind =] lemma CrossBiset.fst_right_smul {G₁ H₁ U V : Type*} [Group G₁] [Group H₁]
    [MulAction G₁ᵐᵒᵖ U] [MulAction H₁ᵐᵒᵖ V] (r : (G₁ × H₁)ᵐᵒᵖ) (x : CrossBiset U V) :
    (r • x).fst = MulOpposite.op (MulOpposite.unop r).1 • x.fst := by rfl

@[simp, grind =] lemma CrossBiset.snd_right_smul {G₁ H₁ U V : Type*} [Group G₁] [Group H₁]
    [MulAction G₁ᵐᵒᵖ U] [MulAction H₁ᵐᵒᵖ V] (r : (G₁ × H₁)ᵐᵒᵖ) (x : CrossBiset U V) :
    (r • x).snd = MulOpposite.op (MulOpposite.unop r).2 • x.snd := by rfl

/-- Componentwise right $(G_1 \times H_1)$-action on `CrossBiset U V`. -/
instance instMulActionRightCrossBiset {G₁ H₁ U V : Type*} [Group G₁] [Group H₁] [MulAction G₁ᵐᵒᵖ U]
    [MulAction H₁ᵐᵒᵖ V] : MulAction (G₁ × H₁)ᵐᵒᵖ (CrossBiset U V) where
  one_smul x := CrossBiset.ext (one_smul G₁ᵐᵒᵖ x.fst) (one_smul H₁ᵐᵒᵖ x.snd)
  mul_smul r₁ r₂ x := CrossBiset.ext (by simp [MulOpposite.unop_mul, MulOpposite.op_mul, mul_smul])
    (by simp [MulOpposite.unop_mul, MulOpposite.op_mul, mul_smul])

/-- Commutativity of left and right actions on `CrossBiset U V`. -/
instance instSMulCommClassCrossBiset {G₂ G₁ H₂ H₁ U V : Type*} [Group G₂] [Group G₁] [Group H₂]
    [Group H₁] [MulAction G₂ U] [MulAction G₁ᵐᵒᵖ U] [SMulCommClass G₂ G₁ᵐᵒᵖ U] [MulAction H₂ V]
    [MulAction H₁ᵐᵒᵖ V] [SMulCommClass H₂ H₁ᵐᵒᵖ V] :
    SMulCommClass (G₂ × H₂) (G₁ × H₁)ᵐᵒᵖ (CrossBiset U V) :=
  ⟨fun p _ x ↦ CrossBiset.ext (smul_comm p.1 _ x.fst) (smul_comm p.2 _ x.snd)⟩

/-- The $(K, G)$-biset ${}_\alpha G_G$ attached to $\alpha : K \to^* G$, with
$k \cdot x \cdot g = \alpha(k) x g$. -/
@[ext] structure RightHomBiset {K G : Type*} [Group K] [Group G] (_α : K →* G) where
  /-- Wrap an element of $G$ into `RightHomBiset α`. -/
  ofGroup ::
  /-- Underlying element of $G$. -/
  val : G

/-- Finiteness of `RightHomBiset α` for finite $G$. -/
instance instFiniteRightHomBiset {K G : Type*} [Group K] [Group G] [Finite G] (α : K →* G) :
    Finite (RightHomBiset α) :=
  Finite.of_equiv G ⟨RightHomBiset.ofGroup, RightHomBiset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Left $K$-scalar multiplication on `RightHomBiset α`. -/
instance instSMulLeftRightHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMul K (RightHomBiset α) := ⟨fun k x ↦ ⟨α k * x.val⟩⟩

@[simp, grind =] lemma RightHomBiset.val_left_smul {K G : Type*} [Group K] [Group G] (α : K →* G)
    (k : K) (x : RightHomBiset α) : (k • x).val = α k * x.val := by rfl

/-- Left $K$-action on `RightHomBiset α`. -/
instance instMulActionLeftRightHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    MulAction K (RightHomBiset α) where
  one_smul x := RightHomBiset.ext (by simp)
  mul_smul k₁ k₂ x := RightHomBiset.ext (by simp [mul_assoc])

/-- Right $G$-scalar multiplication on `RightHomBiset α`. -/
instance instSMulRightRightHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMul Gᵐᵒᵖ (RightHomBiset α) := ⟨fun r x ↦ ⟨x.val * MulOpposite.unop r⟩⟩

@[simp, grind =] lemma RightHomBiset.val_right_smul {K G : Type*} [Group K] [Group G] (α : K →* G)
    (r : Gᵐᵒᵖ) (x : RightHomBiset α) : (r • x).val = x.val * MulOpposite.unop r := by rfl

/-- Right $G$-action on `RightHomBiset α`. -/
instance instMulActionRightRightHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    MulAction Gᵐᵒᵖ (RightHomBiset α) where
  one_smul x := RightHomBiset.ext (by simp)
  mul_smul r₁ r₂ x := RightHomBiset.ext (by simp [MulOpposite.unop_mul, mul_assoc])

/-- Commutativity of left $K$-action and right $G$-action on `RightHomBiset α`. -/
instance instSMulCommClassRightHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMulCommClass K Gᵐᵒᵖ (RightHomBiset α) :=
  ⟨fun k r x ↦ RightHomBiset.ext (mul_assoc (α k) x.val (MulOpposite.unop r)).symm⟩

/-- The $(G, K)$-biset ${}_G G_\alpha$ attached to $\alpha : K \to^* G$, with
$g \cdot x \cdot k = g x \alpha(k)$. -/
@[ext] structure LeftHomBiset {K G : Type*} [Group K] [Group G] (_α : K →* G) where
  /-- Wrap an element of $G$ into `LeftHomBiset α`. -/
  ofGroup ::
  /-- Underlying element of $G$. -/
  val : G

/-- Finiteness of `LeftHomBiset α` for finite $G$. -/
instance instFiniteLeftHomBiset {K G : Type*} [Group K] [Group G] [Finite G] (α : K →* G) :
    Finite (LeftHomBiset α) :=
  Finite.of_equiv G ⟨LeftHomBiset.ofGroup, LeftHomBiset.val, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Left $G$-scalar multiplication on `LeftHomBiset α`. -/
instance instSMulLeftLeftHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMul G (LeftHomBiset α) := ⟨fun g x ↦ ⟨g * x.val⟩⟩

@[simp, grind =] lemma LeftHomBiset.val_left_smul {K G : Type*} [Group K] [Group G] (α : K →* G)
    (g : G) (x : LeftHomBiset α) : (g • x).val = g * x.val := by rfl

/-- Left $G$-action on `LeftHomBiset α`. -/
instance instMulActionLeftLeftHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    MulAction G (LeftHomBiset α) where
  one_smul x := LeftHomBiset.ext (by simp)
  mul_smul g₁ g₂ x := LeftHomBiset.ext (by simp [mul_assoc])

/-- Right $K$-scalar multiplication on `LeftHomBiset α`. -/
instance instSMulRightLeftHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMul Kᵐᵒᵖ (LeftHomBiset α) := ⟨fun r x ↦ ⟨x.val * α (MulOpposite.unop r)⟩⟩

@[simp, grind =] lemma LeftHomBiset.val_right_smul {K G : Type*} [Group K] [Group G] (α : K →* G)
    (r : Kᵐᵒᵖ) (x : LeftHomBiset α) : (r • x).val = x.val * α (MulOpposite.unop r) := by rfl

/-- Right $K$-action on `LeftHomBiset α`. -/
instance instMulActionRightLeftHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    MulAction Kᵐᵒᵖ (LeftHomBiset α) where
  one_smul x := LeftHomBiset.ext (by simp)
  mul_smul r₁ r₂ x := LeftHomBiset.ext (by simp [MulOpposite.unop_mul, mul_assoc])

/-- Commutativity of left $G$-action and right $K$-action on `LeftHomBiset α`. -/
instance instSMulCommClassLeftHomBiset {K G : Type*} [Group K] [Group G] (α : K →* G) :
    SMulCommClass G Kᵐᵒᵖ (LeftHomBiset α) :=
  ⟨fun g r x ↦ LeftHomBiset.ext (mul_assoc g x.val (α (MulOpposite.unop r))).symm⟩

/-- Associativity bijection $(W \times_K V) \times_H U \simeq W \times_K (V \times_H U)$ for
amalgamated biset products. -/
def amalgamatedBisetAssocEquiv {K H : Type*} [Group K] [Group H] (W V U : Type*)
    [MulAction Kᵐᵒᵖ W] [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V]
    [MulAction H U] :
    AmalgamatedBiset H (AmalgamatedBiset K W V) U ≃
      AmalgamatedBiset K W (AmalgamatedBiset H V U) where
  toFun := Quotient.lift
    (fun p ↦ Quotient.liftOn p.1
      (fun wv ↦ AmalgamatedBiset.mk K wv.1 (AmalgamatedBiset.mk H wv.2 p.2))
      fun _ _ ⟨k, hk1, hk2⟩ ↦ (AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨k, hk1, by rw [hk2]; rfl⟩)
    (by
      rintro ⟨q₁, u₁⟩ ⟨q₂, u₂⟩ ⟨h, hh1, hh2⟩; dsimp only at hh1 hh2; subst hh1 hh2
      induction q₁ using AmalgamatedBiset.ind with | mk w₁ v₁ =>
      rw [AmalgamatedBiset.right_smul_mk]
      exact congrArg (AmalgamatedBiset.mk K w₁)
        ((AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨h, rfl, rfl⟩))
  invFun := Quotient.lift
    (fun p ↦ Quotient.liftOn p.2
      (fun vu ↦ AmalgamatedBiset.mk H (AmalgamatedBiset.mk K p.1 vu.1) vu.2)
      fun _ _ ⟨h, hh1, hh2⟩ ↦ (AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
        ⟨h, by rw [hh1]; rfl, hh2⟩)
    (by
      rintro ⟨w₁, q₁⟩ ⟨w₂, q₂⟩ ⟨k, hk1, hk2⟩; dsimp only at hk1 hk2; subst hk1 hk2
      induction q₁ using AmalgamatedBiset.ind with | mk v₁ u₁ =>
      rw [AmalgamatedBiset.left_smul_mk]
      exact congrArg (AmalgamatedBiset.mk H · u₁)
        ((AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨k, rfl, rfl⟩))
  left_inv := AmalgamatedBiset.ind (AmalgamatedBiset.ind fun _ _ _ ↦ rfl)
  right_inv := AmalgamatedBiset.ind fun _ ↦ AmalgamatedBiset.ind fun _ _ ↦ rfl

@[simp, grind =] lemma amalgamatedBisetAssocEquiv_apply_mk {K H W V U : Type*} [Group K] [Group H]
    [MulAction Kᵐᵒᵖ W] [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V] [MulAction H U]
    (w : W) (v : V) (u : U) :
    amalgamatedBisetAssocEquiv W V U (AmalgamatedBiset.mk H (AmalgamatedBiset.mk K w v) u) =
      AmalgamatedBiset.mk K w (AmalgamatedBiset.mk H v u) := by rfl

@[simp, grind =] lemma amalgamatedBisetAssocEquiv_symm_apply_mk {K H W V U : Type*} [Group K]
    [Group H] [MulAction Kᵐᵒᵖ W] [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V]
    [MulAction H U] (w : W) (v : V) (u : U) :
    (amalgamatedBisetAssocEquiv W V U).symm (AmalgamatedBiset.mk K w (AmalgamatedBiset.mk H v u)) =
      AmalgamatedBiset.mk H (AmalgamatedBiset.mk K w v) u := by rfl

/-- `amalgamatedBisetAssocEquiv` is an $(L, G)$-biset isomorphism. -/
theorem isBisetEquiv_amalgamatedBisetAssocEquiv (L K H G W V U : Type*) [Group L] [Group K]
    [Group H] [Group G] [MulAction L W] [MulAction Kᵐᵒᵖ W] [SMulCommClass L Kᵐᵒᵖ W]
    [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V] [MulAction H U]
    [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] :
    IsBisetEquiv L G (amalgamatedBisetAssocEquiv (K := K) (H := H) W V U) :=
  ⟨fun _ ↦ AmalgamatedBiset.ind (AmalgamatedBiset.ind fun _ _ _ ↦ rfl),
   fun _ ↦ AmalgamatedBiset.ind (AmalgamatedBiset.ind fun _ _ _ ↦ rfl)⟩

end MulAction

namespace BurnsideRing

private lemma isEquivariant_bisetProd_of_isBisetEquiv {H G U V : Type*} [Group H] [Group G]
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [MulAction H V] [MulAction Gᵐᵒᵖ V]
    {e : U ≃ V} (he : MulAction.IsBisetEquiv H G e) :
    MulAction.IsEquivariant (H × G)
      ((MulAction.BisetProd.equiv H G U).trans (e.trans (MulAction.BisetProd.equiv H G V).symm)) :=
  MulAction.isEquivariant_iff.mpr fun ⟨h, g⟩ ⟨u⟩ ↦
    MulAction.BisetProd.ext (by
      change e (h • MulOpposite.op g⁻¹ • u) = h • MulOpposite.op g⁻¹ • e u
      rw [he.1, he.2])

private lemma isEquivariant_bisetProd_ofProdSet {H G X : Type*} [Group H] [Group G]
    [MulAction (H × G) X] :
    MulAction.IsEquivariant (H × G)
      ((MulAction.BisetProd.equiv H G (MulAction.OfProdSet H G X)).trans
        (MulAction.OfProdSet.equiv H G X)) :=
  MulAction.isEquivariant_iff.mpr fun ⟨h, g⟩ ⟨⟨x⟩⟩ ↦ by
    simp [MulAction.bisetProdSMul_apply, ← mul_smul]

private lemma isBisetEquiv_ofProdSet_bisetProd {H G U : Type*} [Group H] [Group G] [MulAction H U]
    [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] :
    MulAction.IsBisetEquiv H G
      ((MulAction.OfProdSet.equiv H G (MulAction.BisetProd H G U)).trans
        (MulAction.BisetProd.equiv H G U)) :=
  ⟨fun _ ⟨⟨_⟩⟩ ↦ by simp [MulAction.bisetProdSMul_apply],
   fun _ ⟨⟨_⟩⟩ ↦ by simp [MulAction.bisetProdSMul_apply]⟩

private def quotientConjEquiv {P : Type*} [Group P] {L₁ L₂ : Subgroup P} (p₀ : P)
    (hp : MulAut.conj p₀ • L₁ = L₂) : (P ⧸ L₁) ≃ (P ⧸ L₂) where
  toFun := Quotient.lift (fun g : P ↦ (QuotientGroup.mk (g * p₀⁻¹) : P ⧸ L₂)) fun a b hab ↦ by
    apply QuotientGroup.eq.mpr
    have hconj : p₀ * (a⁻¹ * b) * p₀⁻¹ ∈ L₂ := by
      rw [← hp, Subgroup.mem_pointwise_smul_iff_inv_smul_mem]
      simpa [MulAut.conj_symm_apply, mul_assoc] using QuotientGroup.leftRel_apply.mp hab
    simpa [mul_assoc] using hconj
  invFun := Quotient.lift (fun g : P ↦ (QuotientGroup.mk (g * p₀) : P ⧸ L₁)) fun a b hab ↦ by
    apply QuotientGroup.eq.mpr
    have hmem := QuotientGroup.leftRel_apply.mp hab
    rw [← hp, Subgroup.mem_pointwise_smul_iff_inv_smul_mem] at hmem
    simpa [MulAut.conj_symm_apply, mul_assoc] using hmem
  left_inv q := Quotient.inductionOn q fun g ↦ by simp [Quotient.lift_mk]
  right_inv q := Quotient.inductionOn q fun g ↦ by simp [Quotient.lift_mk]

private lemma isEquivariant_quotientConjEquiv {P : Type*} [Group P] {L₁ L₂ : Subgroup P} (p₀ : P)
    (hp : MulAut.conj p₀ • L₁ = L₂) : MulAction.IsEquivariant P (quotientConjEquiv p₀ hp) :=
  MulAction.isEquivariant_iff.mpr fun p q ↦
    Quotient.inductionOn q fun g ↦ congrArg QuotientGroup.mk (mul_assoc p g p₀⁻¹)

private lemma ofMulAction_sigma {P : Type*} [Group P] [Finite P] {ι : Type*} [Fintype ι]
    (Y : ι → Type*) [∀ i, MulAction P (Y i)] [∀ i, Finite (Y i)] :
    ofMulAction (G := P) (Σ i, Y i) = ∑ i : ι, ofMulAction (Y i) := by
  refine mark_injective fun oL ↦ OrbitType.ind (fun L ↦ ?_) oL
  rw [mark_ofMulAction, map_sum]; simp only [mark_ofMulAction]
  let e : MulAction.fixedPointsSet L (Σ i, Y i) ≃ Σ i, MulAction.fixedPointsSet L (Y i) :=
    ⟨fun ⟨⟨i, y⟩, hy⟩ ↦ ⟨i, ⟨y, fun g hg ↦ eq_of_heq (Sigma.ext_iff.mp (hy g hg)).2⟩⟩,
     fun ⟨i, ⟨y, hy⟩⟩ ↦ ⟨⟨i, y⟩, fun g hg ↦ Sigma.ext rfl (heq_of_eq (hy g hg))⟩,
     fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
  rw [Nat.card_congr e, Nat.card_sigma, Nat.cast_sum]

private lemma isEquivariant_selfEquivSigmaOrbitsQuotientStabilizer {P : Type*} [Group P]
    (X : Type*) [MulAction P X] :
    MulAction.IsEquivariant P (MulAction.selfEquivSigmaOrbitsQuotientStabilizer P X) := by
  have hsymm : MulAction.IsEquivariant P
      (MulAction.selfEquivSigmaOrbitsQuotientStabilizer P X).symm :=
    MulAction.isEquivariant_iff.mpr fun p ⟨ω, q⟩ ↦
      Quotient.inductionOn q fun g ↦ mul_smul p g ω.out
  exact MulAction.IsEquivariant.symm hsymm

private lemma mk_eq_mk_one_iff {P : Type*} [Group P] {M : Subgroup P} {p : P} :
    (QuotientGroup.mk p : P ⧸ M) = QuotientGroup.mk 1 ↔ p ∈ M := by
  rw [QuotientGroup.eq, mul_one, inv_mem_iff]

private lemma smul_mk_one_eq_mk_one_iff {P : Type*} [Group P] {M : Subgroup P} {p : P} :
    p • (QuotientGroup.mk 1 : P ⧸ M) = QuotientGroup.mk 1 ↔ p ∈ M := by
  change (QuotientGroup.mk (p * 1) : P ⧸ M) = QuotientGroup.mk 1 ↔ p ∈ M
  rw [mul_one, mk_eq_mk_one_iff]

/-- The biset Grothendieck group $B(H, G) = A(H \times G)$ of finite $(H, G)$-bisets. -/
@[ext] structure BisetGroup (H G : Type*) [Group H] [Group G] where
  /-- Underlying element of `BurnsideRing (H × G)`. -/
  toBurnside : BurnsideRing (H × G)

namespace BisetGroup

variable {K H G : Type*} [Group K] [Group H] [Group G]

/-- Zero element of $B(H, G)$. -/
instance instZero : Zero (BisetGroup H G) := ⟨⟨0⟩⟩

/-- Addition in $B(H, G)$. -/
noncomputable instance instAdd : Add (BisetGroup H G) := ⟨fun a b ↦ ⟨a.toBurnside + b.toBurnside⟩⟩

/-- Negation in $B(H, G)$. -/
noncomputable instance instNeg : Neg (BisetGroup H G) := ⟨fun a ↦ ⟨-a.toBurnside⟩⟩

/-- Subtraction in $B(H, G)$. -/
noncomputable instance instSub : Sub (BisetGroup H G) := ⟨fun a b ↦ ⟨a.toBurnside - b.toBurnside⟩⟩

/-- Natural-number scalar multiplication on $B(H, G)$. -/
noncomputable instance instSMulNat : SMul ℕ (BisetGroup H G) := ⟨fun n a ↦ ⟨n • a.toBurnside⟩⟩

/-- Integer scalar multiplication on $B(H, G)$. -/
noncomputable instance instSMulInt : SMul ℤ (BisetGroup H G) := ⟨fun n a ↦ ⟨n • a.toBurnside⟩⟩

/-- Additive commutative group structure on $B(H, G)$. -/
noncomputable instance instAddCommGroup : AddCommGroup (BisetGroup H G) :=
  Function.Injective.addCommGroup toBurnside (fun _ _ h ↦ BisetGroup.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Canonical additive equivalence `BisetGroup H G ≃+ BurnsideRing (H × G)`. -/
noncomputable def toBurnsideAddEquiv : BisetGroup H G ≃+ BurnsideRing (H × G) where
  toFun := toBurnside
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] lemma toBurnsideAddEquiv_apply (a : BisetGroup H G) :
    toBurnsideAddEquiv a = a.toBurnside := by rfl

/-- Canonical additive equivalence `BisetGroup H G ≃+ (OrbitType (H × G) →₀ ℤ)`. -/
noncomputable def toFinsuppAddEquiv : BisetGroup H G ≃+ (OrbitType (H × G) →₀ ℤ) :=
  toBurnsideAddEquiv.trans BurnsideRing.toFinsuppAddEquiv

/-- Coefficient of $a \in B(H, G)$ at an orbit type $o \in \Phi(H \times G)$. -/
def coeff (a : BisetGroup H G) (o : OrbitType (H × G)) : ℤ := a.toBurnside.coeff o

lemma coeff_def (a : BisetGroup H G) (o : OrbitType (H × G)) :
    a.coeff o = a.toBurnside.coeff o := by rfl

lemma ext_coeff {a b : BisetGroup H G} (h : ∀ o, a.coeff o = b.coeff o) : a = b :=
  BisetGroup.ext (BurnsideRing.ext_coeff h)

@[simp, grind =] lemma coeff_zero (o : OrbitType (H × G)) :
    (0 : BisetGroup H G).coeff o = 0 := by rfl

@[simp, grind =] lemma coeff_add (a b : BisetGroup H G) (o : OrbitType (H × G)) :
    (a + b).coeff o = a.coeff o + b.coeff o := by rfl

@[simp, grind =] lemma coeff_neg (a : BisetGroup H G) (o : OrbitType (H × G)) :
    (-a).coeff o = -a.coeff o := by rfl

@[simp, grind =] lemma coeff_sub (a b : BisetGroup H G) (o : OrbitType (H × G)) :
    (a - b).coeff o = a.coeff o - b.coeff o := by rfl

@[simp, grind =] lemma coeff_zsmul (n : ℤ) (a : BisetGroup H G) (o : OrbitType (H × G)) :
    (n • a).coeff o = n * a.coeff o := a.toBurnside.coeff_zsmul n o

@[simp, grind =] lemma coeff_nsmul (n : ℕ) (a : BisetGroup H G) (o : OrbitType (H × G)) :
    (n • a).coeff o = n * a.coeff o := a.toBurnside.coeff_nsmul n o

/-- Basis element $[(H \times G) / L] \in B(H, G)$ for $o = (L) \in \Phi(H \times G)$. -/
noncomputable def basis (o : OrbitType (H × G)) : BisetGroup H G := ⟨BurnsideRing.basis o⟩

lemma basis_def (o : OrbitType (H × G)) : basis o = ⟨BurnsideRing.basis o⟩ := by rfl

@[simp, grind =] lemma coeff_basis_self (o : OrbitType (H × G)) : (basis o).coeff o = 1 :=
  BurnsideRing.coeff_basis_self o

lemma coeff_basis_of_ne {o o' : OrbitType (H × G)} (h : o ≠ o') : (basis o).coeff o' = 0 :=
  BurnsideRing.coeff_basis_of_ne h

lemma basis_injective : Function.Injective (basis (H := H) (G := G)) :=
  fun _ _ h ↦ BurnsideRing.basis_injective (congrArg toBurnside h)

/-- Nontriviality of $B(H, G)$ for arbitrary groups $H$ and $G$. -/
instance instNontrivial : Nontrivial (BisetGroup H G) :=
  ⟨⟨basis ⊤, 0, fun h ↦ BurnsideRing.basis_ne_zero ⊤ (congrArg toBurnside h)⟩⟩

theorem sum_coeff_smul_basis [Finite H] [Finite G] (a : BisetGroup H G) :
    ∑ o : OrbitType (H × G), a.coeff o • basis o = a := by
  refine toBurnsideAddEquiv.injective ?_
  rw [map_sum]; exact a.toBurnside.sum_coeff_smul_basis

/-- Class $[U] \in B(H, G)$ of an $(H, G)$-biset $U$. -/
noncomputable def ofBiset [Finite H] [Finite G] (U : Type*) [MulAction H U] [MulAction Gᵐᵒᵖ U]
    [SMulCommClass H Gᵐᵒᵖ U] : BisetGroup H G :=
  ⟨BurnsideRing.ofMulAction (MulAction.BisetProd H G U)⟩

lemma ofBiset_def [Finite H] [Finite G] (U : Type*) [MulAction H U] [MulAction Gᵐᵒᵖ U]
    [SMulCommClass H Gᵐᵒᵖ U] :
    ofBiset (H := H) (G := G) U = ⟨BurnsideRing.ofMulAction (MulAction.BisetProd H G U)⟩ := by rfl

@[simp, grind =] theorem ofBiset_of_isEmpty [Finite H] [Finite G] (U : Type*) [MulAction H U]
    [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [IsEmpty U] : ofBiset (H := H) (G := G) U = 0 :=
  BisetGroup.ext (BurnsideRing.ofMulAction_of_isEmpty _)

/-- Disjoint union of finite $(H, G)$-bisets maps to addition in $B(H, G)$. -/
theorem ofBiset_sum [Finite H] [Finite G] (U V : Type*) [MulAction H U] [MulAction Gᵐᵒᵖ U]
    [SMulCommClass H Gᵐᵒᵖ U] [MulAction H V] [MulAction Gᵐᵒᵖ V] [SMulCommClass H Gᵐᵒᵖ V]
    [Finite U] [Finite V] : ofBiset (H := H) (G := G) (U ⊕ V) = ofBiset U + ofBiset V := by
  refine BisetGroup.ext ?_
  let e : MulAction.BisetProd H G (U ⊕ V) ≃
      MulAction.BisetProd H G U ⊕ MulAction.BisetProd H G V :=
    ⟨fun x ↦ x.val.elim (Sum.inl ∘ .ofBiset) (Sum.inr ∘ .ofBiset),
     Sum.elim (fun x ↦ ⟨Sum.inl x.val⟩) (fun y ↦ ⟨Sum.inr y.val⟩),
     by rintro ⟨x | y⟩ <;> rfl, by rintro (⟨_⟩ | ⟨_⟩) <;> rfl⟩
  have he : MulAction.IsEquivariant (H × G) e :=
    MulAction.isEquivariant_iff.mpr (by rintro ⟨h, g⟩ ⟨x | y⟩ <;> rfl)
  exact (BurnsideRing.ofMulAction_congr e he).trans (BurnsideRing.ofMulAction_sum _ _)

/-- Isomorphic finite $(H, G)$-bisets represent the same class in $B(H, G)$. -/
theorem ofBiset_congr [Finite H] [Finite G] {U V : Type*} [MulAction H U] [MulAction Gᵐᵒᵖ U]
    [SMulCommClass H Gᵐᵒᵖ U] [MulAction H V] [MulAction Gᵐᵒᵖ V] [SMulCommClass H Gᵐᵒᵖ V]
    [Finite U] [Finite V] (e : U ≃ V) (he : MulAction.IsBisetEquiv H G e) :
    ofBiset (H := H) (G := G) U = ofBiset V :=
  BisetGroup.ext (BurnsideRing.ofMulAction_congr _ (isEquivariant_bisetProd_of_isBisetEquiv he))

private lemma ofBiset_sigma [Finite H] [Finite G] {ι : Type*} [Fintype ι] (U : ι → Type*)
    [∀ i, MulAction H (U i)] [∀ i, MulAction Gᵐᵒᵖ (U i)] [∀ i, SMulCommClass H Gᵐᵒᵖ (U i)]
    [∀ i, Finite (U i)] : ofBiset (H := H) (G := G) (Σ i, U i) = ∑ i : ι, ofBiset (U i) := by
  refine toBurnsideAddEquiv.injective ?_
  rw [map_sum]
  let e : MulAction.BisetProd H G (Σ i, U i) ≃ Σ i, MulAction.BisetProd H G (U i) :=
    ⟨fun ⟨⟨i, u⟩⟩ ↦ ⟨i, ⟨u⟩⟩, fun ⟨i, ⟨u⟩⟩ ↦ ⟨⟨i, u⟩⟩, fun ⟨⟨_, _⟩⟩ ↦ rfl, fun ⟨_, ⟨_⟩⟩ ↦ rfl⟩
  exact (BurnsideRing.ofMulAction_congr e
    (MulAction.isEquivariant_iff.mpr fun _ ⟨⟨_, _⟩⟩ ↦ rfl)).trans (ofMulAction_sigma _)

@[simp] theorem ofBiset_ofProdSet_quotient [Finite H] [Finite G] (L : Subgroup (H × G)) :
    ofBiset (H := H) (G := G) (MulAction.OfProdSet H G ((H × G) ⧸ L)) = basis (OrbitType.mk L) :=
  BisetGroup.ext ((BurnsideRing.ofMulAction_congr _ isEquivariant_bisetProd_ofProdSet).trans
    (BurnsideRing.ofMulAction_quotient L))

/-- Every finite transitive $(H, G)$-biset $U$ with basepoint $u_0 \in U$ has class
`basis (OrbitType.mk (bisetPointStabilizer H G u₀))`. -/
theorem ofBiset_eq_basis_of_isTransitiveBiset [Finite H] [Finite G] {U : Type*} [MulAction H U]
    [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U]
    (hTr : MulAction.IsTransitiveBiset H G U) (u₀ : U) :
    ofBiset (H := H) (G := G) U =
      basis (OrbitType.mk (MulAction.bisetPointStabilizer H G u₀)) := by
  refine BisetGroup.ext ?_
  let x₀ : MulAction.BisetProd H G U := ⟨u₀⟩
  have hmem_orb : ∀ x : MulAction.BisetProd H G U, x ∈ MulAction.orbit (H × G) x₀ := fun ⟨u⟩ ↦ by
    obtain ⟨h, g, hhg⟩ := hTr.2 u₀ u
    exact ⟨(h, g⁻¹), MulAction.BisetProd.ext (by simpa [MulAction.bisetProdSMul_apply] using hhg)⟩
  have hstab : MulAction.stabilizer (H × G) x₀ = MulAction.bisetPointStabilizer H G u₀ := by
    ext p; exact MulAction.BisetProd.ext_iff
  let e₁ : MulAction.BisetProd H G U ≃ (H × G) ⧸ MulAction.stabilizer (H × G) x₀ :=
    (Equiv.mk (fun x ↦ ⟨x, hmem_orb x⟩) Subtype.val (fun _ ↦ rfl) fun ⟨_, _⟩ ↦ rfl).trans
      (MulAction.orbitEquivQuotientStabilizer (H × G) x₀)
  have he₁_symm : MulAction.IsEquivariant (H × G) e₁.symm :=
    MulAction.isEquivariant_iff.mpr fun p q ↦ Quotient.inductionOn q fun p' ↦ mul_smul p p' x₀
  rw [ofBiset_def, basis_def, BurnsideRing.ofMulAction_congr e₁ he₁_symm.symm,
    BurnsideRing.ofMulAction_quotient, hstab]

private def amalgamatedCongr {U₁ U₂ V₁ V₂ : Type*}
    [MulAction Hᵐᵒᵖ U₁] [MulAction Hᵐᵒᵖ U₂] [MulAction H V₁] [MulAction H V₂]
    (eU : U₁ ≃ U₂) (heU : ∀ (h : H) (u : U₁), eU (MulOpposite.op h • u) = MulOpposite.op h • eU u)
    (eV : V₁ ≃ V₂) (heV : ∀ (h : H) (v : V₁), eV (h • v) = h • eV v) :
    MulAction.AmalgamatedBiset H U₁ V₁ ≃ MulAction.AmalgamatedBiset H U₂ V₂ where
  toFun := Quotient.map (Prod.map eU eV) fun _ _ ⟨h, hh1, hh2⟩ ↦
    ⟨h, by dsimp; rw [hh1, heU], by dsimp; rw [hh2, heV]⟩
  invFun := Quotient.map (Prod.map eU.symm eV.symm) fun _ _ ⟨h, hh1, hh2⟩ ↦
    ⟨h, by dsimp; rw [hh1]; exact eU.injective (by simp [heU]),
      by dsimp; rw [hh2]; exact eV.injective (by simp [heV])⟩
  left_inv := MulAction.AmalgamatedBiset.ind fun u v ↦ by
    change MulAction.AmalgamatedBiset.mk H (eU.symm (eU u)) (eV.symm (eV v)) = _; simp
  right_inv := MulAction.AmalgamatedBiset.ind fun u v ↦ by
    change MulAction.AmalgamatedBiset.mk H (eU (eU.symm u)) (eV (eV.symm v)) = _; simp

private lemma isBisetEquiv_amalgamatedCongr {U₁ U₂ V₁ V₂ : Type*}
    [MulAction K U₁] [MulAction Hᵐᵒᵖ U₁] [SMulCommClass K Hᵐᵒᵖ U₁]
    [MulAction K U₂] [MulAction Hᵐᵒᵖ U₂] [SMulCommClass K Hᵐᵒᵖ U₂]
    [MulAction H V₁] [MulAction Gᵐᵒᵖ V₁] [SMulCommClass H Gᵐᵒᵖ V₁]
    [MulAction H V₂] [MulAction Gᵐᵒᵖ V₂] [SMulCommClass H Gᵐᵒᵖ V₂]
    (eU : U₁ ≃ U₂) (heU : MulAction.IsBisetEquiv K H eU)
    (eV : V₁ ≃ V₂) (heV : MulAction.IsBisetEquiv H G eV) :
    MulAction.IsBisetEquiv K G (amalgamatedCongr eU heU.2 eV heV.1) :=
  ⟨fun k ↦ MulAction.AmalgamatedBiset.ind fun u v ↦
    congrArg (MulAction.AmalgamatedBiset.mk H · (eV v)) (heU.1 k u),
   fun g ↦ MulAction.AmalgamatedBiset.ind fun u v ↦
    congrArg (MulAction.AmalgamatedBiset.mk H (eU u)) (heV.2 g v)⟩

private lemma isBisetEquiv_ofProdSet_congr {X Y : Type*}
    [MulAction (H × G) X] [MulAction (H × G) Y] (e : X ≃ Y)
    (he : MulAction.IsEquivariant (H × G) e) :
    MulAction.IsBisetEquiv H G
      ((MulAction.OfProdSet.equiv H G X).trans (e.trans (MulAction.OfProdSet.equiv H G Y).symm)) :=
  ⟨fun h ⟨x⟩ ↦ MulAction.OfProdSet.ext (by simpa using MulAction.isEquivariant_iff.mp he (h, 1) x),
   fun g ⟨x⟩ ↦ MulAction.OfProdSet.ext (by
    simpa using MulAction.isEquivariant_iff.mp he (1, g⁻¹) x)⟩

private noncomputable def basisComp [Finite K] [Finite G]
    (o₁ : OrbitType (K × H)) (o₂ : OrbitType (H × G)) : BisetGroup K G :=
  ofBiset (MulAction.AmalgamatedBiset H (MulAction.OfProdSet K H ((K × H) ⧸ o₁.out))
    (MulAction.OfProdSet H G ((H × G) ⧸ o₂.out)))

private lemma basisComp_mk [Finite K] [Finite H] [Finite G]
    (L₁ : Subgroup (K × H)) (L₂ : Subgroup (H × G)) :
    basisComp (OrbitType.mk L₁) (OrbitType.mk L₂) =
      ofBiset (MulAction.AmalgamatedBiset H (MulAction.OfProdSet K H ((K × H) ⧸ L₁))
        (MulAction.OfProdSet H G ((H × G) ⧸ L₂))) := by
  let _ : Finite (MulAction.AmalgamatedBiset H
      (MulAction.OfProdSet K H ((K × H) ⧸ (OrbitType.mk L₁).out))
      (MulAction.OfProdSet H G ((H × G) ⧸ (OrbitType.mk L₂).out))) := Quotient.finite _
  let _ : Finite (MulAction.AmalgamatedBiset H (MulAction.OfProdSet K H ((K × H) ⧸ L₁))
      (MulAction.OfProdSet H G ((H × G) ⧸ L₂))) := Quotient.finite _
  obtain ⟨p₁, hp₁⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L₁))
  obtain ⟨p₂, hp₂⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L₂))
  exact ofBiset_congr _ (isBisetEquiv_amalgamatedCongr _
    (isBisetEquiv_ofProdSet_congr _ (isEquivariant_quotientConjEquiv p₁ hp₁)) _
    (isBisetEquiv_ofProdSet_congr _ (isEquivariant_quotientConjEquiv p₂ hp₂)))

/-- Bilinear composition $B(K, H) \to^+ B(H, G) \to^+ B(K, G)$ via amalgamated biset product. -/
noncomputable def comp [Finite K] [Finite H] [Finite G] :
    BisetGroup K H →+ BisetGroup H G →+ BisetGroup K G :=
  AddMonoidHom.mk' (fun b ↦ AddMonoidHom.mk'
    (fun a ↦ ∑ o₁ : OrbitType (K × H), ∑ o₂ : OrbitType (H × G),
      (b.coeff o₁ * a.coeff o₂) • basisComp o₁ o₂)
    fun a₁ a₂ ↦ by simp only [coeff_add, mul_add, add_smul, Finset.sum_add_distrib])
    fun b₁ b₂ ↦ AddMonoidHom.ext fun a ↦ by
      simp only [AddMonoidHom.add_apply, coeff_add, add_mul, add_smul, Finset.sum_add_distrib]
      rfl

lemma comp_def [Finite K] [Finite H] [Finite G] (b : BisetGroup K H) (a : BisetGroup H G) :
    comp b a = ∑ o₁ : OrbitType (K × H), ∑ o₂ : OrbitType (H × G),
      (b.coeff o₁ * a.coeff o₂) • ofBiset
        (MulAction.AmalgamatedBiset H (MulAction.OfProdSet K H ((K × H) ⧸ o₁.out))
          (MulAction.OfProdSet H G ((H × G) ⧸ o₂.out))) := by rfl

@[simp] lemma comp_basis [Finite K] [Finite H] [Finite G]
    (L₁ : Subgroup (K × H)) (L₂ : Subgroup (H × G)) :
    comp (basis (OrbitType.mk L₁)) (basis (OrbitType.mk L₂)) =
      ofBiset (MulAction.AmalgamatedBiset H (MulAction.OfProdSet K H ((K × H) ⧸ L₁))
        (MulAction.OfProdSet H G ((H × G) ⧸ L₂))) := by
  classical
  change ∑ o₁, ∑ o₂, ((basis (OrbitType.mk L₁)).coeff o₁ *
    (basis (OrbitType.mk L₂)).coeff o₂) • basisComp o₁ o₂ = _
  rw [Finset.sum_eq_single (OrbitType.mk L₁), Finset.sum_eq_single (OrbitType.mk L₂)]
  · simp [basisComp_mk]
  · intro o₂ _ ho₂; rw [coeff_basis_of_ne (Ne.symm ho₂), mul_zero, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro o₁ _ ho₁
    exact Finset.sum_eq_zero fun o₂ _ ↦ by rw [coeff_basis_of_ne (Ne.symm ho₁), zero_mul, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- Composition in $B(K, G)$ evaluates on finite bisets $V$ and $U$ as $[V \times_H U]$. -/
@[simp] theorem comp_ofBiset [Finite K] [Finite H] [Finite G] (V U : Type*)
    [MulAction K V] [MulAction Hᵐᵒᵖ V] [SMulCommClass K Hᵐᵒᵖ V]
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite V] [Finite U] :
    comp (H := H) (ofBiset (H := K) (G := H) V) (ofBiset (H := H) (G := G) U) =
      ofBiset (H := K) (G := G) (MulAction.AmalgamatedBiset H V U) := by
  classical
  let _ : Finite (MulAction.AmalgamatedBiset H V U) := Quotient.finite _
  let XV := MulAction.BisetProd K H V; let XU := MulAction.BisetProd H G U
  let ΩV := MulAction.orbitRel.Quotient (K × H) XV; let ΩU := MulAction.orbitRel.Quotient (H × G) XU
  let _ : Fintype ΩV := Fintype.ofFinite ΩV; let _ : Fintype ΩU := Fintype.ofFinite ΩU
  let FV : ΩV → Type _ := fun ω ↦
    MulAction.OfProdSet K H ((K × H) ⧸ MulAction.stabilizer (K × H) ω.out)
  let FU : ΩU → Type _ := fun ω ↦
    MulAction.OfProdSet H G ((H × G) ⧸ MulAction.stabilizer (H × G) ω.out)
  let _ : ∀ p : ΩV × ΩU, Finite (MulAction.AmalgamatedBiset H (FV p.1) (FU p.2)) :=
    fun _ ↦ Quotient.finite _
  let _ : Finite (MulAction.AmalgamatedBiset H (Σ ω, FV ω) (Σ ω, FU ω)) := Quotient.finite _
  let eVs : MulAction.OfProdSet K H
      (Σ ω : ΩV, (K × H) ⧸ MulAction.stabilizer (K × H) ω.out) ≃ Σ ω : ΩV, FV ω :=
    ⟨fun ⟨⟨ω, q⟩⟩ ↦ ⟨ω, ⟨q⟩⟩, fun ⟨ω, ⟨q⟩⟩ ↦ ⟨⟨ω, q⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heV := (isBisetEquiv_ofProdSet_bisetProd (H := K) (G := H) (U := V)).symm.trans
    ((isBisetEquiv_ofProdSet_congr _
      (isEquivariant_selfEquivSigmaOrbitsQuotientStabilizer XV)).trans
      (⟨fun _ ⟨⟨_, _⟩⟩ ↦ rfl, fun _ ⟨⟨_, _⟩⟩ ↦ rfl⟩ : MulAction.IsBisetEquiv K H eVs))
  let eUs : MulAction.OfProdSet H G
      (Σ ω : ΩU, (H × G) ⧸ MulAction.stabilizer (H × G) ω.out) ≃ Σ ω : ΩU, FU ω :=
    ⟨fun ⟨⟨ω, q⟩⟩ ↦ ⟨ω, ⟨q⟩⟩, fun ⟨ω, ⟨q⟩⟩ ↦ ⟨⟨ω, q⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heU := (isBisetEquiv_ofProdSet_bisetProd (H := H) (G := G) (U := U)).symm.trans
    ((isBisetEquiv_ofProdSet_congr _
      (isEquivariant_selfEquivSigmaOrbitsQuotientStabilizer XU)).trans
      (⟨fun _ ⟨⟨_, _⟩⟩ ↦ rfl, fun _ ⟨⟨_, _⟩⟩ ↦ rfl⟩ : MulAction.IsBisetEquiv H G eUs))
  rw [ofBiset_congr _ heV, ofBiset_congr _ heU, ofBiset_sigma, ofBiset_sigma, map_sum]
  simp only [map_sum, AddMonoidHom.finsetSum_apply, FV, FU, ofBiset_ofProdSet_quotient, comp_basis]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← ofBiset_sigma]
  let eDist : (Σ p : ΩV × ΩU, MulAction.AmalgamatedBiset H (FV p.1) (FU p.2)) ≃
      MulAction.AmalgamatedBiset H (Σ ω, FV ω) (Σ ω, FU ω) :=
    { toFun := fun ⟨⟨i, j⟩, q⟩ ↦ Quotient.liftOn q
        (fun vu ↦ MulAction.AmalgamatedBiset.mk H ⟨i, vu.1⟩ ⟨j, vu.2⟩)
        fun _ _ ⟨h, hh1, hh2⟩ ↦ (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr
          ⟨h, by dsimp; rw [hh1], by dsimp; rw [hh2]⟩
      invFun := Quotient.lift
        (fun vu ↦ ⟨(vu.1.1, vu.2.1), MulAction.AmalgamatedBiset.mk H vu.1.2 vu.2.2⟩)
        fun ⟨⟨i₁, _⟩, ⟨j₁, _⟩⟩ ⟨⟨i₂, _⟩, ⟨j₂, _⟩⟩ ⟨h, hh1, hh2⟩ ↦ by
          injection hh1 with hi hv; subst hi; injection hh2 with hj hu; subst hj
          exact congrArg (fun q ↦ (⟨(i₂, j₂), q⟩ : Σ p : ΩV × ΩU,
            MulAction.AmalgamatedBiset H (FV p.1) (FU p.2)))
            ((MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨h, eq_of_heq hv, eq_of_heq hu⟩)
      left_inv := fun ⟨⟨_, _⟩, q⟩ ↦ MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) q
      right_inv := MulAction.AmalgamatedBiset.ind fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl }
  exact (ofBiset_congr eDist ⟨fun _ ⟨⟨_, _⟩, q⟩ ↦ MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) q,
    fun _ ⟨⟨_, _⟩, q⟩ ↦ MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) q⟩).trans
    (ofBiset_congr _ (isBisetEquiv_amalgamatedCongr _ heV.symm _ heU.symm))

private lemma ext_on_basis {A : Type*} [Finite H] [Finite G] [AddCommGroup A]
    {f g : BisetGroup H G →+ A}
    (h : ∀ L : Subgroup (H × G), f (basis (OrbitType.mk L)) = g (basis (OrbitType.mk L))) :
    f = g := by
  ext a; rw [← sum_coeff_smul_basis a, map_sum, map_sum]
  exact Finset.sum_congr rfl fun o _ ↦ OrbitType.ind (fun L ↦ by rw [map_zsmul, map_zsmul, h L]) o

/-- Associativity of composition: $(c \circ b) \circ a = c \circ (b \circ a)$. -/
theorem comp_assoc {L : Type*} [Group L] [Finite L] [Finite K] [Finite H] [Finite G]
    (c : BisetGroup L K) (b : BisetGroup K H) (a : BisetGroup H G) :
    comp (comp c b) a = comp c (comp b a) := by
  have h1 : ∀ (L₃ : Subgroup (L × K)) (L₂ : Subgroup (K × H)) (L₁ : Subgroup (H × G)),
      comp (comp (basis (OrbitType.mk L₃)) (basis (OrbitType.mk L₂))) (basis (OrbitType.mk L₁)) =
        comp (basis (OrbitType.mk L₃)) (comp (basis (OrbitType.mk L₂)) (basis (OrbitType.mk L₁))) :=
    fun L₃ L₂ L₁ ↦ by
      let W := MulAction.OfProdSet L K ((L × K) ⧸ L₃)
      let V := MulAction.OfProdSet K H ((K × H) ⧸ L₂)
      let U := MulAction.OfProdSet H G ((H × G) ⧸ L₁)
      let _ : Finite (MulAction.AmalgamatedBiset K W V) := Quotient.finite _
      let _ : Finite (MulAction.AmalgamatedBiset H V U) := Quotient.finite _
      let _ : Finite (MulAction.AmalgamatedBiset H (MulAction.AmalgamatedBiset K W V) U) :=
        Quotient.finite _
      let _ : Finite (MulAction.AmalgamatedBiset K W (MulAction.AmalgamatedBiset H V U)) :=
        Quotient.finite _
      rw [← ofBiset_ofProdSet_quotient L₃, ← ofBiset_ofProdSet_quotient L₂,
        ← ofBiset_ofProdSet_quotient L₁, comp_ofBiset, comp_ofBiset, comp_ofBiset, comp_ofBiset]
      exact ofBiset_congr _ (MulAction.isBisetEquiv_amalgamatedBisetAssocEquiv L K H G W V U)
  have h2 : ∀ L₃ L₂, (comp (comp (basis (OrbitType.mk L₃)) (basis (OrbitType.mk L₂))) :
      BisetGroup H G →+ BisetGroup L G) =
      (comp (basis (OrbitType.mk L₃))).comp (comp (basis (OrbitType.mk L₂))) :=
    fun L₃ L₂ ↦ ext_on_basis (h1 L₃ L₂)
  have h3 : ∀ L₃, AddMonoidHom.mk' (fun x ↦ comp (comp (basis (OrbitType.mk L₃)) x) a)
      (fun _ _ ↦ by simp) =
      AddMonoidHom.mk' (fun x ↦ comp (basis (OrbitType.mk L₃)) (comp x a)) (fun _ _ ↦ by simp) :=
    fun L₃ ↦ ext_on_basis fun L₂ ↦ DFunLike.congr_fun (h2 L₃ L₂) a
  exact DFunLike.congr_fun (ext_on_basis
    (f := AddMonoidHom.mk' (fun x ↦ comp (comp x b) a) fun _ _ ↦ by simp)
    (g := AddMonoidHom.mk' (fun x ↦ comp x (comp b a)) fun _ _ ↦ by simp)
    fun L₃ ↦ DFunLike.congr_fun (h3 L₃) b) c

/-- The identity biset $[{}_G G_G] \in B(G, G)$. -/
noncomputable def id [Finite G] : BisetGroup G G := ofBiset G

lemma id_def [Finite G] : (id : BisetGroup G G) = ofBiset G := by rfl

/-- Left identity law `comp id a = a`. -/
@[simp] theorem id_comp [Finite H] [Finite G] (a : BisetGroup H G) : comp id a = a := by
  refine DFunLike.congr_fun (ext_on_basis (f := comp id) (g := AddMonoidHom.id _) fun L ↦ ?_) a
  dsimp; let U := MulAction.OfProdSet H G ((H × G) ⧸ L)
  let _ : Finite (MulAction.AmalgamatedBiset H H U) := Quotient.finite _
  rw [id_def, ← ofBiset_ofProdSet_quotient L, comp_ofBiset]
  let e : MulAction.AmalgamatedBiset H H U ≃ U :=
    { toFun := Quotient.lift (fun p : H × U ↦ p.1 • p.2) fun x y ⟨h, hh1, hh2⟩ ↦ by
        rw [hh1, hh2]; change x.1 • x.2 = (x.1 * h) • (h⁻¹ • x.2); rw [mul_smul, smul_inv_smul]
      invFun := fun u ↦ MulAction.AmalgamatedBiset.mk H 1 u
      left_inv := MulAction.AmalgamatedBiset.ind fun h u ↦ by
        change MulAction.AmalgamatedBiset.mk H 1 (h • u) = MulAction.AmalgamatedBiset.mk H h u
        exact (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨h, by simp, by simp⟩
      right_inv := fun u ↦ one_smul H u }
  exact ofBiset_congr e ⟨fun h₁ ↦ MulAction.AmalgamatedBiset.ind fun h₂ u ↦ mul_smul h₁ h₂ u,
    fun g ↦ MulAction.AmalgamatedBiset.ind fun h u ↦ smul_comm h (MulOpposite.op g) u⟩

/-- Right identity law `comp a id = a`. -/
@[simp] theorem comp_id [Finite H] [Finite G] (a : BisetGroup H G) : comp a id = a := by
  refine DFunLike.congr_fun (ext_on_basis
    (f := AddMonoidHom.mk' (fun x ↦ comp x id) fun _ _ ↦ by simp)
    (g := AddMonoidHom.id _) fun L ↦ ?_) a
  change comp (basis (OrbitType.mk L)) id = basis (OrbitType.mk L)
  let U := MulAction.OfProdSet H G ((H × G) ⧸ L)
  let _ : Finite (MulAction.AmalgamatedBiset G U G) := Quotient.finite _
  rw [id_def, ← ofBiset_ofProdSet_quotient L, comp_ofBiset]
  let e : MulAction.AmalgamatedBiset G U G ≃ U :=
    { toFun := Quotient.lift (fun p : U × G ↦ MulOpposite.op p.2 • p.1) fun x y ⟨g, hg1, hg2⟩ ↦ by
        rw [hg1, hg2]
        change MulOpposite.op x.2 • x.1 = MulOpposite.op (g⁻¹ * x.2) • (MulOpposite.op g • x.1)
        rw [← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel_left]
      invFun := fun u ↦ MulAction.AmalgamatedBiset.mk G u 1
      left_inv := MulAction.AmalgamatedBiset.ind fun u g ↦ by
        change MulAction.AmalgamatedBiset.mk G (MulOpposite.op g • u) 1 =
          MulAction.AmalgamatedBiset.mk G u g
        exact (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨g⁻¹, by simp, by simp⟩
      right_inv := fun u ↦ one_smul Gᵐᵒᵖ u }
  exact ofBiset_congr e ⟨fun h ↦ MulAction.AmalgamatedBiset.ind fun u g ↦
      (smul_comm h (MulOpposite.op g) u).symm,
    fun g₁ ↦ MulAction.AmalgamatedBiset.ind fun u g₂ ↦ by
      change MulOpposite.op (g₂ * g₁) • u = MulOpposite.op g₁ • (MulOpposite.op g₂ • u)
      rw [MulOpposite.op_mul, mul_smul]⟩

private def crossCongr {U₁ U₂ V₁ V₂ : Type*} (eU : U₁ ≃ U₂) (eV : V₁ ≃ V₂) :
    MulAction.CrossBiset U₁ V₁ ≃ MulAction.CrossBiset U₂ V₂ :=
  ⟨fun x ↦ ⟨eU x.fst, eV x.snd⟩, fun y ↦ ⟨eU.symm y.fst, eV.symm y.snd⟩,
   fun _ ↦ by ext <;> simp, fun _ ↦ by ext <;> simp⟩

private lemma isBisetEquiv_crossCongr {G₂ G₁ H₂ H₁ U₁ U₂ V₁ V₂ : Type*} [Group G₂] [Group G₁]
    [Group H₂] [Group H₁] [MulAction G₂ U₁] [MulAction G₁ᵐᵒᵖ U₁] [MulAction G₂ U₂]
    [MulAction G₁ᵐᵒᵖ U₂] [MulAction H₂ V₁] [MulAction H₁ᵐᵒᵖ V₁] [MulAction H₂ V₂]
    [MulAction H₁ᵐᵒᵖ V₂] (eU : U₁ ≃ U₂) (heU : MulAction.IsBisetEquiv G₂ G₁ eU)
    (eV : V₁ ≃ V₂) (heV : MulAction.IsBisetEquiv H₂ H₁ eV) :
    MulAction.IsBisetEquiv (G₂ × H₂) (G₁ × H₁) (crossCongr eU eV) :=
  ⟨fun ⟨g₂, h₂⟩ ⟨u, v⟩ ↦ MulAction.CrossBiset.ext (heU.1 g₂ u) (heV.1 h₂ v),
   fun ⟨g₁, h₁⟩ ⟨u, v⟩ ↦ MulAction.CrossBiset.ext (heU.2 g₁ u) (heV.2 h₁ v)⟩

private noncomputable def basisCross {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂]
    [Group H₁] [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁]
    (o₁ : OrbitType (G₂ × G₁)) (o₂ : OrbitType (H₂ × H₁)) : BisetGroup (G₂ × H₂) (G₁ × H₁) :=
  ofBiset (MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ o₁.out))
    (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ o₂.out)))

private lemma basisCross_mk {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁]
    [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁]
    (L₁ : Subgroup (G₂ × G₁)) (L₂ : Subgroup (H₂ × H₁)) :
    basisCross (OrbitType.mk L₁) (OrbitType.mk L₂) =
      ofBiset (MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ L₁))
        (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ L₂))) := by
  obtain ⟨p₁, hp₁⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L₁))
  obtain ⟨p₂, hp₂⟩ := OrbitType.mk_eq_mk_iff.mp (OrbitType.mk_out (OrbitType.mk L₂))
  exact ofBiset_congr _ (isBisetEquiv_crossCongr _
    (isBisetEquiv_ofProdSet_congr _ (isEquivariant_quotientConjEquiv p₁ hp₁)) _
    (isBisetEquiv_ofProdSet_congr _ (isEquivariant_quotientConjEquiv p₂ hp₂)))

/-- External Cartesian product
$B(G_2, G_1) \to^+ B(H_2, H_1) \to^+ B(G_2 \times H_2, G_1 \times H_1)$. -/
noncomputable def cross {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁]
    [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁] :
    BisetGroup G₂ G₁ →+ BisetGroup H₂ H₁ →+ BisetGroup (G₂ × H₂) (G₁ × H₁) :=
  AddMonoidHom.mk' (fun a ↦ AddMonoidHom.mk'
    (fun b ↦ ∑ o₁ : OrbitType (G₂ × G₁), ∑ o₂ : OrbitType (H₂ × H₁),
      (a.coeff o₁ * b.coeff o₂) • basisCross o₁ o₂)
    fun b₁ b₂ ↦ by simp only [coeff_add, mul_add, add_smul, Finset.sum_add_distrib])
    fun a₁ a₂ ↦ AddMonoidHom.ext fun b ↦ by
      simp only [AddMonoidHom.add_apply, coeff_add, add_mul, add_smul, Finset.sum_add_distrib]
      rfl

lemma cross_def {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁] [Finite G₂]
    [Finite G₁] [Finite H₂] [Finite H₁] (a : BisetGroup G₂ G₁) (b : BisetGroup H₂ H₁) :
    cross a b = ∑ o₁ : OrbitType (G₂ × G₁), ∑ o₂ : OrbitType (H₂ × H₁),
      (a.coeff o₁ * b.coeff o₂) • ofBiset
        (MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ o₁.out))
          (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ o₂.out))) := by rfl

@[simp] lemma cross_basis {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁]
    [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁]
    (L₁ : Subgroup (G₂ × G₁)) (L₂ : Subgroup (H₂ × H₁)) :
    cross (basis (OrbitType.mk L₁)) (basis (OrbitType.mk L₂)) =
      ofBiset (MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ L₁))
        (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ L₂))) := by
  classical
  change ∑ o₁, ∑ o₂, ((basis (OrbitType.mk L₁)).coeff o₁ *
    (basis (OrbitType.mk L₂)).coeff o₂) • basisCross o₁ o₂ = _
  rw [Finset.sum_eq_single (OrbitType.mk L₁), Finset.sum_eq_single (OrbitType.mk L₂)]
  · simp [basisCross_mk]
  · intro o₂ _ ho₂; rw [coeff_basis_of_ne (Ne.symm ho₂), mul_zero, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h
  · intro o₁ _ ho₁
    exact Finset.sum_eq_zero fun o₂ _ ↦ by rw [coeff_basis_of_ne (Ne.symm ho₁), zero_mul, zero_smul]
  · exact fun h ↦ absurd (Finset.mem_univ _) h

/-- `BisetGroup.cross` evaluates on finite bisets $U$ and $V$ as `ofBiset (CrossBiset U V)`. -/
@[simp] theorem cross_ofBiset {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁]
    [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁] (U V : Type*)
    [MulAction G₂ U] [MulAction G₁ᵐᵒᵖ U] [SMulCommClass G₂ G₁ᵐᵒᵖ U]
    [MulAction H₂ V] [MulAction H₁ᵐᵒᵖ V] [SMulCommClass H₂ H₁ᵐᵒᵖ V] [Finite U] [Finite V] :
    cross (ofBiset (H := G₂) (G := G₁) U) (ofBiset (H := H₂) (G := H₁) V) =
      ofBiset (H := G₂ × H₂) (G := G₁ × H₁) (MulAction.CrossBiset U V) := by
  classical
  let XU := MulAction.BisetProd G₂ G₁ U; let XV := MulAction.BisetProd H₂ H₁ V
  let ΩU := MulAction.orbitRel.Quotient (G₂ × G₁) XU
  let ΩV := MulAction.orbitRel.Quotient (H₂ × H₁) XV
  let _ : Fintype ΩU := Fintype.ofFinite ΩU; let _ : Fintype ΩV := Fintype.ofFinite ΩV
  let FU : ΩU → Type _ := fun ω ↦
    MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ MulAction.stabilizer (G₂ × G₁) ω.out)
  let FV : ΩV → Type _ := fun ω ↦
    MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ MulAction.stabilizer (H₂ × H₁) ω.out)
  let eUs : MulAction.OfProdSet G₂ G₁
      (Σ ω : ΩU, (G₂ × G₁) ⧸ MulAction.stabilizer (G₂ × G₁) ω.out) ≃ Σ ω : ΩU, FU ω :=
    ⟨fun ⟨⟨ω, q⟩⟩ ↦ ⟨ω, ⟨q⟩⟩, fun ⟨ω, ⟨q⟩⟩ ↦ ⟨⟨ω, q⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heU := (isBisetEquiv_ofProdSet_bisetProd (H := G₂) (G := G₁) (U := U)).symm.trans
    ((isBisetEquiv_ofProdSet_congr _
      (isEquivariant_selfEquivSigmaOrbitsQuotientStabilizer XU)).trans
      (⟨fun _ ⟨⟨_, _⟩⟩ ↦ rfl, fun _ ⟨⟨_, _⟩⟩ ↦ rfl⟩ : MulAction.IsBisetEquiv G₂ G₁ eUs))
  let eVs : MulAction.OfProdSet H₂ H₁
      (Σ ω : ΩV, (H₂ × H₁) ⧸ MulAction.stabilizer (H₂ × H₁) ω.out) ≃ Σ ω : ΩV, FV ω :=
    ⟨fun ⟨⟨ω, q⟩⟩ ↦ ⟨ω, ⟨q⟩⟩, fun ⟨ω, ⟨q⟩⟩ ↦ ⟨⟨ω, q⟩⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  have heV := (isBisetEquiv_ofProdSet_bisetProd (H := H₂) (G := H₁) (U := V)).symm.trans
    ((isBisetEquiv_ofProdSet_congr _
      (isEquivariant_selfEquivSigmaOrbitsQuotientStabilizer XV)).trans
      (⟨fun _ ⟨⟨_, _⟩⟩ ↦ rfl, fun _ ⟨⟨_, _⟩⟩ ↦ rfl⟩ : MulAction.IsBisetEquiv H₂ H₁ eVs))
  rw [ofBiset_congr _ heU, ofBiset_congr _ heV, ofBiset_sigma, ofBiset_sigma, map_sum]
  simp only [map_sum, AddMonoidHom.finsetSum_apply, FU, FV, ofBiset_ofProdSet_quotient, cross_basis]
  rw [Finset.sum_comm, ← Fintype.sum_prod_type', ← ofBiset_sigma]
  let eDist : (Σ p : ΩU × ΩV, MulAction.CrossBiset (FU p.1) (FV p.2)) ≃
      MulAction.CrossBiset (Σ ω, FU ω) (Σ ω, FV ω) :=
    ⟨fun ⟨⟨i, j⟩, ⟨u, v⟩⟩ ↦ ⟨⟨i, u⟩, ⟨j, v⟩⟩, fun ⟨⟨i, u⟩, ⟨j, v⟩⟩ ↦ ⟨(i, j), ⟨u, v⟩⟩,
     fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩
  exact (ofBiset_congr eDist ⟨fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun _ ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl⟩).trans
    (ofBiset_congr _ (isBisetEquiv_crossCongr _ heU.symm _ heV.symm))

/-- Subgroup formula for `cross` on basis generators. -/
theorem cross_basis_eq_basis {G₂ G₁ H₂ H₁ : Type*} [Group G₂] [Group G₁] [Group H₂] [Group H₁]
    [Finite G₂] [Finite G₁] [Finite H₂] [Finite H₁]
    (L₁ : Subgroup (G₂ × G₁)) (L₂ : Subgroup (H₂ × H₁)) :
    cross (basis (OrbitType.mk L₁)) (basis (OrbitType.mk L₂)) =
      basis (OrbitType.mk ((L₁.prod L₂).comap
        (MulEquiv.prodProdProdComm G₂ H₂ G₁ H₁).toMonoidHom)) := by
  rw [cross_basis]
  let x₀ : MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ L₁))
      (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ L₂)) :=
    ⟨⟨QuotientGroup.mk 1⟩, ⟨QuotientGroup.mk 1⟩⟩
  have hTr : MulAction.IsTransitiveBiset (G₂ × H₂) (G₁ × H₁)
      (MulAction.CrossBiset (MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ L₁))
        (MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ L₂))) := by
    refine ⟨⟨x₀⟩, fun ⟨⟨q₁⟩, ⟨q₂⟩⟩ ⟨⟨r₁⟩, ⟨r₂⟩⟩ ↦ ?_⟩
    obtain ⟨⟨g₂, g₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨⟨h₂, h₁⟩, rfl⟩ := QuotientGroup.mk_surjective q₂
    obtain ⟨⟨g₂', g₁'⟩, rfl⟩ := QuotientGroup.mk_surjective r₁
    obtain ⟨⟨h₂', h₁'⟩, rfl⟩ := QuotientGroup.mk_surjective r₂
    refine ⟨(g₂' * g₂⁻¹, h₂' * h₂⁻¹), (g₁ * g₁'⁻¹, h₁ * h₁'⁻¹),
      MulAction.CrossBiset.ext (MulAction.OfProdSet.ext ?_) (MulAction.OfProdSet.ext ?_)⟩
    · simp only [MulAction.CrossBiset.fst_left_smul, MulAction.CrossBiset.fst_right_smul,
        MulAction.OfProdSet.val_left_smul, MulAction.OfProdSet.val_right_smul, ← mul_smul]
      change QuotientGroup.mk ((g₂' * g₂⁻¹, 1) * (1, (g₁ * g₁'⁻¹)⁻¹) * (g₂, g₁)) = _
      congr 1; ext <;> dsimp <;> group
    · simp only [MulAction.CrossBiset.snd_left_smul, MulAction.CrossBiset.snd_right_smul,
        MulAction.OfProdSet.val_left_smul, MulAction.OfProdSet.val_right_smul, ← mul_smul]
      change QuotientGroup.mk ((h₂' * h₂⁻¹, 1) * (1, (h₁ * h₁'⁻¹)⁻¹) * (h₂, h₁)) = _
      congr 1; ext <;> dsimp <;> group
  rw [ofBiset_eq_basis_of_isTransitiveBiset hTr x₀]; congr 2; ext ⟨⟨g₂, h₂⟩, ⟨g₁, h₁⟩⟩
  simp only [MulAction.mem_bisetPointStabilizer_iff, MulAction.bisetProdSMul_apply, x₀,
    MulAction.CrossBiset.ext_iff, MulAction.OfProdSet.ext_iff, Subgroup.mem_comap,
    Subgroup.mem_prod, MulEquiv.coe_toMonoidHom, MulEquiv.prodProdProdComm_apply,
    MulAction.CrossBiset.fst_left_smul, MulAction.CrossBiset.fst_right_smul,
    MulAction.CrossBiset.snd_left_smul, MulAction.CrossBiset.snd_right_smul,
    MulAction.OfProdSet.val_left_smul, MulAction.OfProdSet.val_right_smul, ← mul_smul,
    MulOpposite.unop_op, Prod.inv_mk, inv_inv, Prod.mk_mul_mk, one_mul, mul_one,
    smul_mk_one_eq_mk_one_iff]

/-- Interchange law `(b₂ × c₂) ∘ (b₁ × c₁) = (b₂ ∘ b₁) × (c₂ ∘ c₁)`. -/
theorem comp_cross_cross {G₃ G₂ G₁ H₃ H₂ H₁ : Type*} [Group G₃] [Group G₂] [Group G₁]
    [Group H₃] [Group H₂] [Group H₁] [Finite G₃] [Finite G₂] [Finite G₁] [Finite H₃] [Finite H₂]
    [Finite H₁] (b₂ : BisetGroup G₃ G₂) (c₂ : BisetGroup H₃ H₂) (b₁ : BisetGroup G₂ G₁)
    (c₁ : BisetGroup H₂ H₁) :
    comp (cross b₂ c₂) (cross b₁ c₁) = cross (comp b₂ b₁) (comp c₂ c₁) := by
  have h0 : ∀ (L₃ : Subgroup (G₃ × G₂)) (M₃ : Subgroup (H₃ × H₂)) (L₁ : Subgroup (G₂ × G₁))
      (M₁ : Subgroup (H₂ × H₁)),
      comp (cross (basis (OrbitType.mk L₃)) (basis (OrbitType.mk M₃)))
          (cross (basis (OrbitType.mk L₁)) (basis (OrbitType.mk M₁))) =
        cross (comp (basis (OrbitType.mk L₃)) (basis (OrbitType.mk L₁)))
          (comp (basis (OrbitType.mk M₃)) (basis (OrbitType.mk M₁))) := fun L₃ M₃ L₁ M₁ ↦ by
    let U₂ := MulAction.OfProdSet G₃ G₂ ((G₃ × G₂) ⧸ L₃)
    let V₂ := MulAction.OfProdSet H₃ H₂ ((H₃ × H₂) ⧸ M₃)
    let U₁ := MulAction.OfProdSet G₂ G₁ ((G₂ × G₁) ⧸ L₁)
    let V₁ := MulAction.OfProdSet H₂ H₁ ((H₂ × H₁) ⧸ M₁)
    let _ : Finite (MulAction.AmalgamatedBiset G₂ U₂ U₁) := Quotient.finite _
    let _ : Finite (MulAction.AmalgamatedBiset H₂ V₂ V₁) := Quotient.finite _
    let _ : Finite (MulAction.AmalgamatedBiset (G₂ × H₂) (MulAction.CrossBiset U₂ V₂)
        (MulAction.CrossBiset U₁ V₁)) := Quotient.finite _
    rw [← ofBiset_ofProdSet_quotient L₃, ← ofBiset_ofProdSet_quotient M₃,
      ← ofBiset_ofProdSet_quotient L₁, ← ofBiset_ofProdSet_quotient M₁,
      cross_ofBiset, cross_ofBiset, comp_ofBiset, comp_ofBiset, comp_ofBiset, cross_ofBiset]
    let e : MulAction.AmalgamatedBiset (G₂ × H₂) (MulAction.CrossBiset U₂ V₂)
        (MulAction.CrossBiset U₁ V₁) ≃
        MulAction.CrossBiset (MulAction.AmalgamatedBiset G₂ U₂ U₁)
          (MulAction.AmalgamatedBiset H₂ V₂ V₁) :=
      { toFun := Quotient.lift (fun p ↦ ⟨MulAction.AmalgamatedBiset.mk G₂ p.1.fst p.2.fst,
            MulAction.AmalgamatedBiset.mk H₂ p.1.snd p.2.snd⟩)
          fun _ _ ⟨⟨g₂, h₂⟩, h1, h2⟩ ↦ MulAction.CrossBiset.ext
            (Quotient.sound ⟨g₂, congrArg MulAction.CrossBiset.fst h1,
              congrArg MulAction.CrossBiset.fst h2⟩)
            (Quotient.sound ⟨h₂, congrArg MulAction.CrossBiset.snd h1,
              congrArg MulAction.CrossBiset.snd h2⟩)
        invFun := fun x ↦ Quotient.liftOn₂ x.fst x.snd
          (fun a b ↦ MulAction.AmalgamatedBiset.mk (G₂ × H₂) ⟨a.1, b.1⟩ ⟨a.2, b.2⟩)
          fun _ _ _ _ ⟨g₂, hg1, hg2⟩ ⟨h₂, hh1, hh2⟩ ↦
            Quotient.sound ⟨(g₂, h₂), MulAction.CrossBiset.ext hg1 hh1,
              MulAction.CrossBiset.ext hg2 hh2⟩
        left_inv := MulAction.AmalgamatedBiset.ind fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨q₁, q₂⟩ ↦ MulAction.AmalgamatedBiset.ind (fun _ _ ↦
          MulAction.AmalgamatedBiset.ind (fun _ _ ↦ rfl) q₂) q₁ }
    exact ofBiset_congr e ⟨fun _ ↦ MulAction.AmalgamatedBiset.ind fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl,
      fun _ ↦ MulAction.AmalgamatedBiset.ind fun ⟨_, _⟩ ⟨_, _⟩ ↦ rfl⟩
  have h1 : ∀ L₃ M₃ L₁,
      AddMonoidHom.mk' (fun x ↦ comp (cross (basis (OrbitType.mk L₃)) (basis (OrbitType.mk M₃)))
        (cross (basis (OrbitType.mk L₁)) x)) (fun _ _ ↦ by simp) =
      AddMonoidHom.mk' (fun x ↦ cross (comp (basis (OrbitType.mk L₃)) (basis (OrbitType.mk L₁)))
        (comp (basis (OrbitType.mk M₃)) x)) (fun _ _ ↦ by simp) :=
    fun L₃ M₃ L₁ ↦ ext_on_basis (h0 L₃ M₃ L₁)
  have h2 : ∀ L₃ M₃,
      AddMonoidHom.mk' (fun x ↦ comp (cross (basis (OrbitType.mk L₃)) (basis (OrbitType.mk M₃)))
        (cross x c₁)) (fun _ _ ↦ by simp) =
      AddMonoidHom.mk' (fun x ↦ cross (comp (basis (OrbitType.mk L₃)) x)
        (comp (basis (OrbitType.mk M₃)) c₁)) (fun _ _ ↦ by simp) :=
    fun L₃ M₃ ↦ ext_on_basis fun L₁ ↦ DFunLike.congr_fun (h1 L₃ M₃ L₁) c₁
  have h3 : ∀ L₃,
      AddMonoidHom.mk' (fun x ↦ comp (cross (basis (OrbitType.mk L₃)) x) (cross b₁ c₁))
        (fun _ _ ↦ by simp) =
      AddMonoidHom.mk' (fun x ↦ cross (comp (basis (OrbitType.mk L₃)) b₁) (comp x c₁))
        (fun _ _ ↦ by simp) :=
    fun L₃ ↦ ext_on_basis fun M₃ ↦ DFunLike.congr_fun (h2 L₃ M₃) b₁
  exact DFunLike.congr_fun (ext_on_basis
    (f := AddMonoidHom.mk' (fun x ↦ comp (cross x c₂) (cross b₁ c₁)) fun _ _ ↦ by simp)
    (g := AddMonoidHom.mk' (fun x ↦ cross (comp x b₁) (comp c₂ c₁)) fun _ _ ↦ by simp)
    fun L₃ ↦ DFunLike.congr_fun (h3 L₃) c₂) b₂

/-- External Cartesian product of identity bisets is the identity biset of $G \times H$. -/
@[simp] theorem cross_id_id [Finite G] [Finite H] :
    cross (id : BisetGroup G G) (id : BisetGroup H H) = (id : BisetGroup (G × H) (G × H)) := by
  rw [id_def, id_def, id_def, cross_ofBiset]
  exact ofBiset_congr (MulAction.CrossBiset.equiv G H) ⟨fun _ ⟨_, _⟩ ↦ rfl, fun _ ⟨_, _⟩ ↦ rfl⟩

end BisetGroup

section ElementaryBisets

/-- The $(K, G)$-biset class $[{}_\alpha G_G] \in B(K, G)$ of $\alpha : K \to^* G$. -/
noncomputable def rightHomBiset {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]
    (α : K →* G) : BisetGroup K G := BisetGroup.ofBiset (MulAction.RightHomBiset α)

lemma rightHomBiset_def {K G : Type*} [Group K] [Group G] [Finite K] [Finite G] (α : K →* G) :
    rightHomBiset α = BisetGroup.ofBiset (MulAction.RightHomBiset α) := by rfl

/-- The $(G, K)$-biset class $[{}_G G_\alpha] \in B(G, K)$ of $\alpha : K \to^* G$. -/
noncomputable def leftHomBiset {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]
    (α : K →* G) : BisetGroup G K := BisetGroup.ofBiset (MulAction.LeftHomBiset α)

lemma leftHomBiset_def {K G : Type*} [Group K] [Group G] [Finite K] [Finite G] (α : K →* G) :
    leftHomBiset α = BisetGroup.ofBiset (MulAction.LeftHomBiset α) := by rfl

/-- Restriction biset $\mathrm{Res}_H^G = [{}_H G_G] \in B(H, G)$ for $H \le G$. -/
noncomputable def resBiset {G : Type*} [Group G] [Finite G] (H : Subgroup G) : BisetGroup H G :=
  rightHomBiset H.subtype

lemma resBiset_def {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    resBiset H = rightHomBiset H.subtype := by rfl

/-- Induction biset $\mathrm{Ind}_H^G = [{}_G G_H] \in B(G, H)$ for $H \le G$. -/
noncomputable def indBiset {G : Type*} [Group G] [Finite G] (H : Subgroup G) : BisetGroup G H :=
  leftHomBiset H.subtype

lemma indBiset_def {G : Type*} [Group G] [Finite G] (H : Subgroup G) :
    indBiset H = leftHomBiset H.subtype := by rfl

/-- Inflation biset $\mathrm{Inf}_{G/N}^G = [{}_G (G/N)_{G/N}] \in B(G, G/N)$. -/
noncomputable def infBiset {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    BisetGroup G (G ⧸ N) := rightHomBiset (QuotientGroup.mk' N)

lemma infBiset_def {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    infBiset N = rightHomBiset (QuotientGroup.mk' N) := by rfl

/-- Deflation biset $\mathrm{Def}_{G/N}^G = [{}_{G/N}(G/N)_G] \in B(G/N, G)$. -/
noncomputable def defBiset {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    BisetGroup (G ⧸ N) G := leftHomBiset (QuotientGroup.mk' N)

lemma defBiset_def {G : Type*} [Group G] [Finite G] (N : Subgroup G) [N.Normal] :
    defBiset N = leftHomBiset (QuotientGroup.mk' N) := by rfl

/-- Isomorphism biset $\mathrm{Iso}(e) = [{}_H H_e] \in B(H, G)$ for $e : G \simeq^* H$. -/
noncomputable def isoBiset {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : BisetGroup H G := leftHomBiset e.toMonoidHom

lemma isoBiset_def {G H : Type*} [Group G] [Group H] [Finite G] [Finite H] (e : G ≃* H) :
    isoBiset e = leftHomBiset e.toMonoidHom := by rfl

/-- Duality between left and right homomorphism presentations of `isoBiset e`. -/
theorem isoBiset_eq_rightHomBiset_symm {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    (e : G ≃* H) : isoBiset e = rightHomBiset e.symm.toMonoidHom := by
  let φ : MulAction.LeftHomBiset e.toMonoidHom ≃ MulAction.RightHomBiset e.symm.toMonoidHom :=
    ⟨fun x ↦ ⟨e.symm x.val⟩, fun y ↦ ⟨e y.val⟩, fun _ ↦ by ext; simp, fun _ ↦ by ext; simp⟩
  exact BisetGroup.ofBiset_congr φ
    ⟨fun h x ↦ MulAction.RightHomBiset.ext (map_mul e.symm h x.val),
     fun g x ↦ MulAction.RightHomBiset.ext (by
        change e.symm (x.val * e g) = e.symm x.val * g; simp)⟩

@[simp] theorem leftHomBiset_id {G : Type*} [Group G] [Finite G] :
    leftHomBiset (MonoidHom.id G) = BisetGroup.id :=
  BisetGroup.ofBiset_congr ⟨MulAction.LeftHomBiset.val, MulAction.LeftHomBiset.ofGroup,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ ⟨fun _ _ ↦ by rfl, fun _ _ ↦ by rfl⟩

@[simp] theorem rightHomBiset_id {G : Type*} [Group G] [Finite G] :
    rightHomBiset (MonoidHom.id G) = BisetGroup.id :=
  BisetGroup.ofBiset_congr ⟨MulAction.RightHomBiset.val, MulAction.RightHomBiset.ofGroup,
    fun _ ↦ rfl, fun _ ↦ rfl⟩ ⟨fun _ _ ↦ by rfl, fun _ _ ↦ by rfl⟩

/-- Basis subgroup representation of `rightHomBiset α`. -/
theorem rightHomBiset_eq_basis {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]
    (α : K →* G) : rightHomBiset α = BisetGroup.basis (OrbitType.mk α.graph) := by
  have hTr : MulAction.IsTransitiveBiset K G (MulAction.RightHomBiset α) :=
    ⟨⟨⟨1⟩⟩, fun x y ↦ ⟨1, x.val⁻¹ * y.val, MulAction.RightHomBiset.ext (by simp)⟩⟩
  rw [rightHomBiset_def, BisetGroup.ofBiset_eq_basis_of_isTransitiveBiset hTr ⟨1⟩]
  congr 2; ext ⟨k, g⟩
  simp [MulAction.bisetProdSMul_apply, MulAction.RightHomBiset.ext_iff, MonoidHom.mem_graph,
    mul_inv_eq_one]

/-- Basis subgroup representation of `leftHomBiset α`. -/
theorem leftHomBiset_eq_basis {K G : Type*} [Group K] [Group G] [Finite K] [Finite G]
    (α : K →* G) :
    leftHomBiset α =
      BisetGroup.basis (OrbitType.mk
        (α.graph.map (MulEquiv.prodComm (M := K) (N := G)).toMonoidHom)) := by
  have hTr : MulAction.IsTransitiveBiset G K (MulAction.LeftHomBiset α) :=
    ⟨⟨⟨1⟩⟩, fun x y ↦ ⟨y.val * x.val⁻¹, 1, MulAction.LeftHomBiset.ext (by simp)⟩⟩
  rw [leftHomBiset_def, BisetGroup.ofBiset_eq_basis_of_isTransitiveBiset hTr ⟨1⟩]
  congr 2; ext ⟨g, k⟩
  simp only [MulAction.mem_bisetPointStabilizer_iff, MulAction.bisetProdSMul_apply,
    MulAction.LeftHomBiset.ext_iff, MulAction.LeftHomBiset.val_left_smul,
    MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op, one_mul, map_inv, mul_inv_eq_one,
    Subgroup.mem_map, MonoidHom.mem_graph, Prod.exists, MulEquiv.coe_toMonoidHom,
    MulEquiv.coe_prodComm, Prod.swap_prod_mk, Prod.mk.injEq]
  exact ⟨fun h ↦ ⟨k, g, h.symm, rfl, rfl⟩, fun ⟨_, _, hab, rfl, rfl⟩ ↦ hab.symm⟩

private lemma ofBiset_eq_basis_of_orb {H G U : Type*} [Group H] [Group G] [Finite H] [Finite G]
    [MulAction H U] [MulAction Gᵐᵒᵖ U] [SMulCommClass H Gᵐᵒᵖ U] [Finite U] (w₀ : U)
    (h_orb : ∀ q : U, ∃ (h : H) (g : G), h • (MulOpposite.op g • w₀) = q)
    (L : Subgroup (H × G))
    (hmem : ∀ h g, (h, g) ∈ MulAction.bisetPointStabilizer H G w₀ ↔ (h, g) ∈ L) :
    BisetGroup.ofBiset (H := H) (G := G) U = BisetGroup.basis (OrbitType.mk L) := by
  have hTr : MulAction.IsTransitiveBiset H G U := ⟨⟨w₀⟩, fun q₁ q₂ ↦ by
    obtain ⟨h₁, g₁, rfl⟩ := h_orb q₁; obtain ⟨h₂, g₂, rfl⟩ := h_orb q₂
    refine ⟨h₂ * h₁⁻¹, g₁⁻¹ * g₂, ?_⟩
    rw [smul_comm (h₂ * h₁⁻¹), mul_smul h₂ h₁⁻¹, inv_smul_smul, ← smul_comm h₂, ← mul_smul,
      ← MulOpposite.op_mul, mul_inv_cancel_left]⟩
  rw [BisetGroup.ofBiset_eq_basis_of_isTransitiveBiset hTr w₀]; congr 2; ext ⟨h, g⟩; exact hmem h g

private lemma mem_bisetPointStabilizer_amalgamated_mk_iff {H K G A B : Type*}
    [Group H] [Group K] [Group G] [MulAction H A] [MulAction Kᵐᵒᵖ A] [SMulCommClass H Kᵐᵒᵖ A]
    [MulAction K B] [MulAction Gᵐᵒᵖ B] [SMulCommClass K Gᵐᵒᵖ B] (a₀ : A) (b₀ : B)
    (h : H) (g : G) :
    (h, g) ∈ MulAction.bisetPointStabilizer H G (MulAction.AmalgamatedBiset.mk K a₀ b₀) ↔
      ∃ k : K, MulOpposite.op k • a₀ = h • a₀ ∧ k⁻¹ • b₀ = MulOpposite.op g⁻¹ • b₀ := by
  rw [MulAction.mem_bisetPointStabilizer_iff, MulAction.bisetProdSMul_apply,
    MulAction.AmalgamatedBiset.right_smul_mk, MulAction.AmalgamatedBiset.left_smul_mk,
    MulAction.AmalgamatedBiset.mk_eq_mk_iff]
  exact ⟨fun ⟨s, hs₁, hs₂⟩ ↦ ⟨s⁻¹,
      by conv_lhs => rw [hs₁, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul],
      by conv_lhs => rw [inv_inv, hs₂, smul_inv_smul]⟩,
    fun ⟨k, hk₁, hk₂⟩ ↦ ⟨k⁻¹,
      by conv_rhs => rw [← hk₁, ← mul_smul, ← MulOpposite.op_mul, mul_inv_cancel,
        MulOpposite.op_one, one_smul],
      by conv_rhs => rw [← hk₂, inv_inv, smul_inv_smul]⟩⟩

private lemma ofProdSet_smul_smul_mk_one {H G : Type*} [Group H] [Group G]
    (L : Subgroup (H × G)) (h : H) (g : G) :
    h • MulOpposite.op g⁻¹ • (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1) :
        MulAction.OfProdSet H G ((H × G) ⧸ L)) =
      MulAction.OfProdSet.ofProd (QuotientGroup.mk (h, g)) := by
  rw [MulAction.OfProdSet.ext_iff, MulAction.OfProdSet.val_left_smul,
    MulAction.OfProdSet.val_right_smul, MulOpposite.unop_op, inv_inv, ← mul_smul]
  change QuotientGroup.mk (((h, 1) * (1, g)) * 1 : H × G) = _; simp

private lemma ofProdSet_left_inv_smul_eq_right_inv_smul_iff {H G : Type*} [Group H] [Group G]
    (L : Subgroup (H × G)) (h : H) (g : G) :
    h⁻¹ • (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1) :
        MulAction.OfProdSet H G ((H × G) ⧸ L)) =
      MulOpposite.op g⁻¹ • (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1) :
        MulAction.OfProdSet H G ((H × G) ⧸ L)) ↔ (h, g) ∈ L := by
  rw [MulAction.OfProdSet.ext_iff, MulAction.OfProdSet.val_left_smul,
    MulAction.OfProdSet.val_right_smul, MulOpposite.unop_op, inv_inv]
  change (QuotientGroup.mk ((h⁻¹, 1) * 1 : H × G) : (H × G) ⧸ L) =
    QuotientGroup.mk ((1, g) * 1) ↔ _
  rw [mul_one, mul_one, QuotientGroup.eq]; change (h⁻¹, 1)⁻¹ * (1, g) ∈ L ↔ (h, g) ∈ L; simp

private lemma ofProdSet_right_smul_eq_left_smul_iff {H G : Type*} [Group H] [Group G]
    (L : Subgroup (H × G)) (h : H) (g : G) :
    MulOpposite.op g • (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1) :
        MulAction.OfProdSet H G ((H × G) ⧸ L)) =
      h • (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1) :
        MulAction.OfProdSet H G ((H × G) ⧸ L)) ↔ (h, g) ∈ L := by
  rw [MulAction.OfProdSet.ext_iff, MulAction.OfProdSet.val_right_smul,
    MulAction.OfProdSet.val_left_smul, MulOpposite.unop_op]
  change (QuotientGroup.mk ((1, g⁻¹) * 1 : H × G) : (H × G) ⧸ L) =
    QuotientGroup.mk ((h, 1) * 1) ↔ _
  rw [mul_one, mul_one, QuotientGroup.eq]; change (1, g⁻¹)⁻¹ * (h, 1) ∈ L ↔ (h, g) ∈ L; simp

/-- Action of `leftHomBiset α` on any basis element `(M) ∈ B(K, G)` by subgroup image. -/
theorem comp_leftHomBiset_basis {H K G : Type*} [Group H] [Group K] [Group G] [Finite H] [Finite K]
    [Finite G] (α : K →* H) (M : Subgroup (K × G)) :
    BisetGroup.comp (leftHomBiset α) (BisetGroup.basis (OrbitType.mk M)) =
      BisetGroup.basis (OrbitType.mk (M.map (α.prodMap (MonoidHom.id G)))) := by
  let U := MulAction.AmalgamatedBiset K (MulAction.LeftHomBiset α)
    (MulAction.OfProdSet K G ((K × G) ⧸ M))
  let _ : Finite U := Quotient.finite _
  rw [leftHomBiset_def, ← BisetGroup.ofBiset_ofProdSet_quotient M, BisetGroup.comp_ofBiset]
  let w₀ : U := MulAction.AmalgamatedBiset.mk K (MulAction.LeftHomBiset.ofGroup (1 : H))
    (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · intro q; induction q using MulAction.AmalgamatedBiset.ind with | mk a b =>
    rcases a with ⟨h₀⟩; rcases b with ⟨x⟩
    obtain ⟨⟨k, g⟩, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨h₀ * α k, g⁻¹, (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨k⁻¹, ?_, ?_⟩⟩
    · ext; simp
    · rw [inv_inv, ofProdSet_smul_smul_mk_one]
  · intro h g; rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    simp only [MulAction.LeftHomBiset.ext_iff, MulAction.LeftHomBiset.val_right_smul,
      MulAction.LeftHomBiset.val_left_smul, MulOpposite.unop_op, one_mul, mul_one,
      ofProdSet_left_inv_smul_eq_right_inv_smul_iff, Subgroup.mem_map, Prod.exists,
      MonoidHom.coe_prodMap, Prod.map_apply, MonoidHom.id_apply, Prod.mk.injEq]
    exact ⟨fun ⟨k, hk, hm⟩ ↦ ⟨k, g, hm, hk, rfl⟩, fun ⟨k, _, hm, hk, rfl⟩ ↦ ⟨k, hk, hm⟩⟩

/-- Action of `rightHomBiset β` on the right of any basis element `(M) ∈ B(H, K)`. -/
theorem comp_basis_rightHomBiset {H K G : Type*} [Group H] [Group K] [Group G] [Finite H]
    [Finite K] [Finite G] (β : K →* G) (M : Subgroup (H × K)) :
    BisetGroup.comp (BisetGroup.basis (OrbitType.mk M)) (rightHomBiset β) =
      BisetGroup.basis (OrbitType.mk (M.map ((MonoidHom.id H).prodMap β))) := by
  let U := MulAction.AmalgamatedBiset K (MulAction.OfProdSet H K ((H × K) ⧸ M))
    (MulAction.RightHomBiset β)
  let _ : Finite U := Quotient.finite _
  rw [rightHomBiset_def, ← BisetGroup.ofBiset_ofProdSet_quotient M, BisetGroup.comp_ofBiset]
  let w₀ : U := MulAction.AmalgamatedBiset.mk K
    (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1)) (MulAction.RightHomBiset.ofGroup (1 : G))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · intro q; induction q using MulAction.AmalgamatedBiset.ind with | mk a b =>
    rcases a with ⟨x⟩; rcases b with ⟨g₀⟩
    obtain ⟨⟨h, k⟩, rfl⟩ := QuotientGroup.mk_surjective x
    refine ⟨h, β k⁻¹ * g₀, (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨k⁻¹, ?_, ?_⟩⟩
    · rw [← smul_comm h, ofProdSet_smul_smul_mk_one]
    · ext; simp
  · intro h g; rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    simp only [MulAction.RightHomBiset.ext_iff, MulAction.RightHomBiset.val_left_smul,
      MulAction.RightHomBiset.val_right_smul, MulOpposite.unop_op, mul_one, one_mul, map_inv,
      inv_inj, ofProdSet_right_smul_eq_left_smul_iff, Subgroup.mem_map, Prod.exists,
      MonoidHom.coe_prodMap, Prod.map_apply, MonoidHom.id_apply, Prod.mk.injEq]
    exact ⟨fun ⟨k, hm, hg⟩ ↦ ⟨h, k, hm, rfl, hg⟩, fun ⟨_, k, hm, rfl, hg⟩ ↦ ⟨k, hm, hg⟩⟩

/-- Pullback of a basis element along `rightHomBiset α` for a surjective homomorphism $\alpha$. -/
theorem comp_rightHomBiset_basis_of_surjective {H K G : Type*} [Group H] [Group K] [Group G]
    [Finite H] [Finite K] [Finite G] {α : H →* K} (hα : Function.Surjective α)
    (Q : Subgroup (K × G)) :
    BisetGroup.comp (rightHomBiset α) (BisetGroup.basis (OrbitType.mk Q)) =
      BisetGroup.basis (OrbitType.mk (Q.comap (α.prodMap (MonoidHom.id G)))) := by
  let U := MulAction.AmalgamatedBiset K (MulAction.RightHomBiset α)
    (MulAction.OfProdSet K G ((K × G) ⧸ Q))
  let _ : Finite U := Quotient.finite _
  rw [rightHomBiset_def, ← BisetGroup.ofBiset_ofProdSet_quotient Q, BisetGroup.comp_ofBiset]
  let w₀ : U := MulAction.AmalgamatedBiset.mk K (MulAction.RightHomBiset.ofGroup (1 : K))
    (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · intro q; induction q using MulAction.AmalgamatedBiset.ind with | mk a b =>
    rcases a with ⟨k₀⟩; rcases b with ⟨x⟩
    obtain ⟨⟨k₁, g⟩, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨h, hh⟩ := hα (k₀ * k₁)
    refine ⟨h, g⁻¹, (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨k₁⁻¹, ?_, ?_⟩⟩
    · ext; simp [hh]
    · rw [inv_inv, ofProdSet_smul_smul_mk_one]
  · intro h g; rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    simp only [MulAction.RightHomBiset.ext_iff, MulAction.RightHomBiset.val_right_smul,
      MulAction.RightHomBiset.val_left_smul, MulOpposite.unop_op, one_mul, mul_one,
      ofProdSet_left_inv_smul_eq_right_inv_smul_iff, Subgroup.mem_comap, MonoidHom.coe_prodMap,
      Prod.map_apply, MonoidHom.id_apply]
    exact ⟨fun ⟨k, hk, hq⟩ ↦ hk ▸ hq, fun hq ↦ ⟨α h, rfl, hq⟩⟩

/-- Pullback of a basis element along `leftHomBiset β` on the right for surjective $\beta$. -/
theorem comp_basis_leftHomBiset_of_surjective {H K G : Type*} [Group H] [Group K] [Group G]
    [Finite H] [Finite K] [Finite G] {β : G →* K} (hβ : Function.Surjective β)
    (Q : Subgroup (H × K)) :
    BisetGroup.comp (BisetGroup.basis (OrbitType.mk Q)) (leftHomBiset β) =
      BisetGroup.basis (OrbitType.mk (Q.comap ((MonoidHom.id H).prodMap β))) := by
  let U := MulAction.AmalgamatedBiset K (MulAction.OfProdSet H K ((H × K) ⧸ Q))
    (MulAction.LeftHomBiset β)
  let _ : Finite U := Quotient.finite _
  rw [leftHomBiset_def, ← BisetGroup.ofBiset_ofProdSet_quotient Q, BisetGroup.comp_ofBiset]
  let w₀ : U := MulAction.AmalgamatedBiset.mk K
    (MulAction.OfProdSet.ofProd (QuotientGroup.mk 1)) (MulAction.LeftHomBiset.ofGroup (1 : K))
  refine ofBiset_eq_basis_of_orb w₀ ?_ _ ?_
  · intro q; induction q using MulAction.AmalgamatedBiset.ind with | mk a b =>
    rcases a with ⟨x⟩; rcases b with ⟨k₀⟩
    obtain ⟨⟨h, k₁⟩, rfl⟩ := QuotientGroup.mk_surjective x
    obtain ⟨g, hg⟩ := hβ (k₁⁻¹ * k₀)
    refine ⟨h, g, (MulAction.AmalgamatedBiset.mk_eq_mk_iff _ _ _ _).mpr ⟨k₁⁻¹, ?_, ?_⟩⟩
    · rw [← smul_comm h, ofProdSet_smul_smul_mk_one]
    · ext; simp [hg]
  · intro h g; rw [mem_bisetPointStabilizer_amalgamated_mk_iff]
    simp only [MulAction.LeftHomBiset.ext_iff, MulAction.LeftHomBiset.val_left_smul,
      MulAction.LeftHomBiset.val_right_smul, MulOpposite.unop_op, mul_one, one_mul, map_inv,
      inv_inj, ofProdSet_right_smul_eq_left_smul_iff, Subgroup.mem_comap, MonoidHom.coe_prodMap,
      Prod.map_apply, MonoidHom.id_apply]
    exact ⟨fun ⟨k, hq, hk⟩ ↦ hk ▸ hq, fun hq ↦ ⟨β g, hq, rfl⟩⟩

@[simp] theorem comp_leftHomBiset {K H G : Type*} [Group K] [Group H] [Group G] [Finite K]
    [Finite H] [Finite G] (β : H →* G) (α : K →* H) :
    BisetGroup.comp (leftHomBiset β) (leftHomBiset α) = leftHomBiset (β.comp α) := by
  rw [leftHomBiset_eq_basis α, comp_leftHomBiset_basis, leftHomBiset_eq_basis]
  congr 2; ext ⟨g, k⟩; simp [Subgroup.mem_map, MonoidHom.mem_graph]

@[simp] theorem comp_rightHomBiset {K H G : Type*} [Group K] [Group H] [Group G] [Finite K]
    [Finite H] [Finite G] (α : K →* H) (β : H →* G) :
    BisetGroup.comp (rightHomBiset α) (rightHomBiset β) = rightHomBiset (β.comp α) := by
  rw [rightHomBiset_eq_basis α, comp_basis_rightHomBiset, rightHomBiset_eq_basis]
  congr 2; ext ⟨k, g⟩; simp [MonoidHom.mem_graph]

@[simp] theorem cross_rightHomBiset {K₁ G₁ K₂ G₂ : Type*} [Group K₁] [Group G₁] [Group K₂]
    [Group G₂] [Finite K₁] [Finite G₁] [Finite K₂] [Finite G₂]
    (α₁ : K₁ →* G₁) (α₂ : K₂ →* G₂) :
    BisetGroup.cross (rightHomBiset α₁) (rightHomBiset α₂) = rightHomBiset (α₁.prodMap α₂) := by
  rw [rightHomBiset_eq_basis, rightHomBiset_eq_basis, BisetGroup.cross_basis_eq_basis,
    rightHomBiset_eq_basis]
  congr 2; ext ⟨⟨k₁, k₂⟩, ⟨g₁, g₂⟩⟩; simp [Subgroup.mem_prod, MonoidHom.mem_graph]

@[simp] theorem cross_leftHomBiset {K₁ G₁ K₂ G₂ : Type*} [Group K₁] [Group G₁] [Group K₂]
    [Group G₂] [Finite K₁] [Finite G₁] [Finite K₂] [Finite G₂]
    (α₁ : K₁ →* G₁) (α₂ : K₂ →* G₂) :
    BisetGroup.cross (leftHomBiset α₁) (leftHomBiset α₂) = leftHomBiset (α₁.prodMap α₂) := by
  rw [leftHomBiset_eq_basis, leftHomBiset_eq_basis, BisetGroup.cross_basis_eq_basis,
    leftHomBiset_eq_basis]
  congr 2; ext ⟨⟨g₁, g₂⟩, ⟨k₁, k₂⟩⟩
  simp only [Subgroup.mem_comap, Subgroup.mem_prod, Subgroup.mem_map, MonoidHom.mem_graph,
    Prod.exists, MulEquiv.coe_toMonoidHom, MulEquiv.prodProdProdComm_apply, MulEquiv.coe_prodComm,
    Prod.swap_prod_mk, MonoidHom.coe_prodMap, Prod.map_apply, Prod.mk.injEq]
  constructor
  · rintro ⟨⟨a₁, b₁, h1, rfl, rfl⟩, ⟨a₂, b₂, h2, rfl, rfl⟩⟩
    exact ⟨a₁, a₂, b₁, b₂, ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨a₁, a₂, b₁, b₂, ⟨h1, h2⟩, ⟨rfl, rfl⟩, rfl, rfl⟩
    exact ⟨⟨a₁, b₁, h1, rfl, rfl⟩, ⟨a₂, b₂, h2, rfl, rfl⟩⟩

/-- First projection subgroup $D = \mathrm{pr}_1(L) \le H$ in Bouc's decomposition. -/
def boucFst {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) : Subgroup H :=
  L.map (MonoidHom.fst H G)

lemma boucFst_def {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    boucFst L = L.map (MonoidHom.fst H G) := by rfl

/-- Second projection subgroup $B = \mathrm{pr}_2(L) \le G$ in Bouc's decomposition. -/
def boucSnd {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) : Subgroup G :=
  L.map (MonoidHom.snd H G)

lemma boucSnd_def {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    boucSnd L = L.map (MonoidHom.snd H G) := by rfl

private def boucSubdirect {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    Subgroup (boucFst L × boucSnd L) :=
  (((MonoidHom.fst H G).subgroupMap L).prod ((MonoidHom.snd H G).subgroupMap L)).range

private lemma surjective_fst_boucSubdirect {H G : Type*} [Group H] [Group G]
    (L : Subgroup (H × G)) : Function.Surjective (Prod.fst ∘ (boucSubdirect L).subtype) := by
  rintro ⟨h, ⟨⟨h', g⟩, hmem, hfst⟩⟩; dsimp at hfst; subst hfst
  exact ⟨⟨(⟨h', ⟨(h', g), hmem, rfl⟩⟩, ⟨g, ⟨(h', g), hmem, rfl⟩⟩), ⟨⟨(h', g), hmem⟩, rfl⟩⟩, rfl⟩

private lemma surjective_snd_boucSubdirect {H G : Type*} [Group H] [Group G]
    (L : Subgroup (H × G)) : Function.Surjective (Prod.snd ∘ (boucSubdirect L).subtype) := by
  rintro ⟨g, ⟨⟨h, g'⟩, hmem, hsnd⟩⟩; dsimp at hsnd; subst hsnd
  exact ⟨⟨(⟨h, ⟨(h, g'), hmem, rfl⟩⟩, ⟨g', ⟨(h, g'), hmem, rfl⟩⟩), ⟨⟨(h, g'), hmem⟩, rfl⟩⟩, rfl⟩

/-- First Goursat kernel $C \trianglelefteq \mathrm{boucFst}(L)$ in Bouc's decomposition. -/
def boucFstKer {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) : Subgroup (boucFst L) :=
  (boucSubdirect L).goursatFst

/-- Normality of `boucFstKer L` in `boucFst L`. -/
instance instNormalBoucFstKer {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    (boucFstKer L).Normal := Subgroup.normal_goursatFst (surjective_fst_boucSubdirect L)

/-- Second Goursat kernel $A \trianglelefteq \mathrm{boucSnd}(L)$ in Bouc's decomposition. -/
def boucSndKer {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) : Subgroup (boucSnd L) :=
  (boucSubdirect L).goursatSnd

/-- Normality of `boucSndKer L` in `boucSnd L`. -/
instance instNormalBoucSndKer {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    (boucSndKer L).Normal := Subgroup.normal_goursatSnd (surjective_snd_boucSubdirect L)

/-- Canonical Goursat quotient isomorphism $B / A \simeq^* D / C$ for $L \le H \times G$. -/
noncomputable def boucQuotEquiv {H G : Type*} [Group H] [Group G] (L : Subgroup (H × G)) :
    (boucSnd L ⧸ boucSndKer L) ≃* (boucFst L ⧸ boucFstKer L) :=
  let _ : (boucSubdirect L).goursatFst.Normal := instNormalBoucFstKer L
  let _ : (boucSubdirect L).goursatSnd.Normal := instNormalBoucSndKer L
  (Subgroup.goursat_surjective (surjective_fst_boucSubdirect L)
    (surjective_snd_boucSubdirect L)).choose.symm

/-- **Bouc's Decomposition Lemma**: every transitive biset generator $(L) \in B(H, G)$ factors as
$\mathrm{Ind}_D^H \circ \mathrm{Inf}_{D/C}^D \circ \mathrm{Iso}(f) \circ \mathrm{Def}_{B/A}^B
\circ \mathrm{Res}_B^G$. -/
theorem basis_eq_elementary_comp {H G : Type*} [Group H] [Group G] [Finite H] [Finite G]
    (L : Subgroup (H × G)) :
    BisetGroup.basis (OrbitType.mk L) =
      BisetGroup.comp (indBiset (boucFst L))
        (BisetGroup.comp (infBiset (boucFstKer L))
          (BisetGroup.comp (isoBiset (boucQuotEquiv L))
            (BisetGroup.comp (defBiset (boucSndKer L)) (resBiset (boucSnd L))))) := by
  let _ : (boucSubdirect L).goursatFst.Normal := instNormalBoucFstKer L
  let _ : (boucSubdirect L).goursatSnd.Normal := instNormalBoucSndKer L
  let e : (boucFst L ⧸ boucFstKer L) ≃* (boucSnd L ⧸ boucSndKer L) :=
    (Subgroup.goursat_surjective (surjective_fst_boucSubdirect L)
      (surjective_snd_boucSubdirect L)).choose
  have he : (((QuotientGroup.mk' (boucFstKer L)).prodMap (QuotientGroup.mk' (boucSndKer L))).comp
      (boucSubdirect L).subtype).range = e.toMonoidHom.graph :=
    (Subgroup.goursat_surjective (surjective_fst_boucSubdirect L)
      (surjective_snd_boucSubdirect L)).choose_spec
  rw [← BisetGroup.comp_assoc (isoBiset _) (defBiset _) (resBiset _),
    isoBiset_eq_rightHomBiset_symm, rightHomBiset_eq_basis,
    defBiset_def, comp_basis_leftHomBiset_of_surjective (QuotientGroup.mk'_surjective _),
    resBiset_def, comp_basis_rightHomBiset,
    infBiset_def, comp_rightHomBiset_basis_of_surjective (QuotientGroup.mk'_surjective _),
    indBiset_def, comp_leftHomBiset_basis]
  congr 2
  have hsymm : (boucQuotEquiv L).symm.toMonoidHom = e.toMonoidHom := rfl
  rw [hsymm]; ext ⟨h, g⟩
  simp only [Subgroup.mem_map, Subgroup.mem_comap, Prod.exists, MonoidHom.coe_prodMap,
    Prod.map_apply, MonoidHom.id_apply, Subgroup.coe_subtype, Prod.mk.injEq]
  constructor
  · intro hL
    let d : boucFst L := ⟨h, ⟨(h, g), hL, rfl⟩⟩; let b : boucSnd L := ⟨g, ⟨(h, g), hL, rfl⟩⟩
    have hmem : ((QuotientGroup.mk' (boucFstKer L) d), (QuotientGroup.mk' (boucSndKer L) b)) ∈
        e.toMonoidHom.graph := by rw [← he]; exact ⟨⟨(d, b), ⟨⟨(h, g), hL⟩, rfl⟩⟩, rfl⟩
    exact ⟨d, g, ⟨QuotientGroup.mk' (boucFstKer L) d, b, hmem, rfl, rfl⟩, rfl, rfl⟩
  · rintro ⟨d, _, ⟨_, b, hmem, hq, rfl⟩, rfl, rfl⟩
    rw [hq, ← he] at hmem
    rcases hmem with ⟨⟨⟨d', b'⟩, hsub⟩, hpair⟩
    have hd_mem : (d'⁻¹ * d, (1 : boucSnd L)) ∈ boucSubdirect L :=
      Subgroup.mem_goursatFst.mp (QuotientGroup.eq.mp (congrArg Prod.fst hpair))
    have hb_mem : ((1 : boucFst L), b'⁻¹ * b) ∈ boucSubdirect L :=
      Subgroup.mem_goursatSnd.mp (QuotientGroup.eq.mp (congrArg Prod.snd hpair))
    have hdb_mem : (d, b) ∈ boucSubdirect L := by
      simpa using (boucSubdirect L).mul_mem ((boucSubdirect L).mul_mem hsub hd_mem) hb_mem
    rcases hdb_mem with ⟨⟨⟨h₀, g₀⟩, hL₀⟩, hdb⟩
    have hh : h₀ = d.val := congrArg (Subtype.val ∘ Prod.fst) hdb
    have hg : g₀ = b.val := congrArg (Subtype.val ∘ Prod.snd) hdb
    rwa [← hh, ← hg]

/-- Existential statement of Bouc's five-factor decomposition for any $L \le H \times G$. -/
theorem exists_elementary_comp_eq_basis {H G : Type*} [Group H] [Group G] [Finite H] [Finite G]
    (L : Subgroup (H × G)) :
    ∃ (D : Subgroup H) (C : Subgroup D) (_ : C.Normal) (B : Subgroup G) (A : Subgroup B)
      (_ : A.Normal) (f : B ⧸ A ≃* D ⧸ C),
      D = L.map (MonoidHom.fst H G) ∧ B = L.map (MonoidHom.snd H G) ∧
      BisetGroup.basis (OrbitType.mk L) =
        BisetGroup.comp (indBiset D)
          (BisetGroup.comp (infBiset C)
            (BisetGroup.comp (isoBiset f) (BisetGroup.comp (defBiset A) (resBiset B)))) :=
  ⟨boucFst L, boucFstKer L, inferInstance, boucSnd L, boucSndKer L, inferInstance,
    boucQuotEquiv L, rfl, rfl, basis_eq_elementary_comp L⟩

end ElementaryBisets

end BurnsideRing
