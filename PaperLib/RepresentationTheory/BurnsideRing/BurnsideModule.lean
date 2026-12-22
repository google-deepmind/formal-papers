module

public import PaperLib.RepresentationTheory.BurnsideRing.OrbitType
public import PaperLib.RepresentationTheory.BurnsideRing.TableOfMarks
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Data.Finsupp.SMulWithZero

import Mathlib.Tactic.Linarith

/-!
# The Burnside Module, Mark Homomorphisms, and Downward Recurrence Reconstruction

This module develops the subconjugate multiplicity $n(L, H)$ and orbit multiplicity $n_o(X)$ of
$G$-sets, fixed-point counting formulas on homogeneous spaces $G/H$ and finite $G$-sets $X$, the
Burnside module $A(G) = \bigoplus_{o \in \Phi(G)} \mathbb{Z} \cdot o$ and its finite-Weyl submodule,
the mark homomorphisms $\Phi_L : A(G) \to \mathbb{Z}$, upper-triangularity, joint injectivity,
downward recurrence reconstruction $\Psi$, and Burnside's mark congruences.

## Main declarations
- `OrbitType.subconjugateSetEquivOfConj`, `OrbitType.subconjugateCount`,
  `MulAction.fixedPointsQuotientSigmaEquiv`,
  `MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard`,
  `OrbitType.subconjugateCount_eq_card_fixedPointsSet_quotient_div_weylCard`: subconjugate
  multiplicity $n(L, H)$ and homogeneous-space fixed-point formula $|(G/H)^L| = n(L, H) |W(H)|$.
- `MulAction.orbitTypeOfOrbit`, `MulAction.orbitCount`, `MulAction.fixedPointsOrbitFiberEquiv`,
  `MulAction.card_fixedPointsOrbitFiber`, `MulAction.card_fixedPointsSet_eq_sum_orbitCount`,
  `MulAction.fixedPointsSetEquivFixedPoints`, `MulAction.card_fixedPointsSet_eq_mark`,
  `MulAction.orbitTypeMark`: orbit-type multiplicities, orbitwise fixed-point sum, and orbit-type
  marks.
- `BurnsideRing`, `BurnsideRing.coeff`, `BurnsideRing.basis`, `BurnsideRing.support`,
  `BurnsideRing.IsSupportedOnFiniteWeyl`, `BurnsideRing.finiteWeylSubmodule`,
  `BurnsideRing.sum_support_coeff_smul_basis`, `BurnsideRing.sum_coeff_smul_basis`: the Burnside
  module $A(G)$, standard basis, support, and finite-Weyl submodule.
- `BurnsideRing.mark`, `BurnsideRing.mark_eq_coeff_mul_weylCard_add_sum`,
  `BurnsideRing.coeff_eq_mark_sub_sum_div_weylCard`, `BurnsideRing.mark_injective`,
  `BurnsideRing.mark_eq_mark_iff`, `BurnsideRing.coeffOfMarks`, `BurnsideRing.ofMarks`,
  `BurnsideRing.ofMarks_mark`, `BurnsideRing.IsMarkFunction`, `BurnsideRing.mark_ofMarks`,
  `BurnsideRing.exists_mark_eq_iff_isMarkFunction`: mark homomorphisms, downward recurrence, and
  Burnside's mark congruences.
-/

@[expose] public section

open scoped Pointwise

namespace OrbitType

section SubconjugateMultiplicity
variable {G : Type*} [Group G]

/-- If $g L_1 g^{-1} = L_2$, conjugation by $g$ maps $\{H' \in o_H \mid L_1 \le H'\}$ bijectively
onto $\{H' \in o_H \mid L_2 \le H'\}$. -/
def subconjugateSetEquivOfConj {L₁ L₂ : Subgroup G} (oH : OrbitType G) (g : G)
    (h : MulAut.conj g • L₁ = L₂) :
    {H' : Subgroup G // OrbitType.mk H' = oH ∧ L₁ ≤ H'} ≃
      {H' : Subgroup G // OrbitType.mk H' = oH ∧ L₂ ≤ H'} where
  toFun H' := ⟨MulAut.conj g • H'.val, ⟨by rw [OrbitType.mk_conj_smul, H'.property.1],
    h ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr H'.property.2⟩⟩
  invFun H' := ⟨MulAut.conj g⁻¹ • H'.val, ⟨by rw [OrbitType.mk_conj_smul, H'.property.1], by
    rw [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g),
      ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, h]
    exact H'.property.2⟩⟩
  left_inv H' := by ext; simp [← mul_smul]
  right_inv H' := by ext; simp [← mul_smul]

/-- Explicit structure unfolding lemma for `OrbitType.subconjugateSetEquivOfConj`. -/
lemma subconjugateSetEquivOfConj_def {L₁ L₂ : Subgroup G} (oH : OrbitType G) (g : G)
    (h : MulAut.conj g • L₁ = L₂) :
    subconjugateSetEquivOfConj oH g h =
      { toFun := fun H' ↦ ⟨MulAut.conj g • H'.val, ⟨by rw [OrbitType.mk_conj_smul, H'.property.1],
          h ▸ Subgroup.pointwise_smul_le_pointwise_smul_iff.mpr H'.property.2⟩⟩
        invFun := fun H' ↦ ⟨MulAut.conj g⁻¹ • H'.val, ⟨by rw [OrbitType.mk_conj_smul,
            H'.property.1], by
          rw [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g),
            ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul, h]; exact H'.property.2⟩⟩
        left_inv := fun H' ↦ by ext; simp [← mul_smul]
        right_inv := fun H' ↦ by ext; simp [← mul_smul] } := rfl

/-- Conjugating by $g$ maps $H'$ to $g H' g^{-1}$ in `OrbitType.subconjugateSetEquivOfConj`. -/
@[simp, grind =] lemma coe_subconjugateSetEquivOfConj_apply {L₁ L₂ : Subgroup G} (oH : OrbitType G)
    (g : G) (h : MulAut.conj g • L₁ = L₂)
    (H' : {H' : Subgroup G // OrbitType.mk H' = oH ∧ L₁ ≤ H'}) :
    (subconjugateSetEquivOfConj oH g h H').val = MulAut.conj g • H'.val := rfl

/-- The inverse of `OrbitType.subconjugateSetEquivOfConj` conjugates by $g^{-1}$. -/
@[simp, grind =] lemma coe_subconjugateSetEquivOfConj_symm_apply {L₁ L₂ : Subgroup G}
    (oH : OrbitType G) (g : G) (h : MulAut.conj g • L₁ = L₂)
    (H' : {H' : Subgroup G // OrbitType.mk H' = oH ∧ L₂ ≤ H'}) :
    ((subconjugateSetEquivOfConj oH g h).symm H').val = MulAut.conj g⁻¹ • H'.val := rfl

/-- Subconjugate multiplicity $n(L, H) := |\{H' \le G \mid (H') = o_H \wedge L \le H'\}|$ of
$o_L = (L)$ in $o_H = (H)$. -/
noncomputable def subconjugateCount (oL oH : OrbitType G) : ℕ :=
  Quotient.lift (s := Subgroup.conjSetoid G)
    (fun L : Subgroup G ↦ Nat.card {H' : Subgroup G // OrbitType.mk H' = oH ∧ L ≤ H'})
    (fun _ _ h ↦ by
      rcases Subgroup.isConjugate_iff.mp h with ⟨g, hg⟩
      exact Nat.card_congr (subconjugateSetEquivOfConj oH g hg)) oL

/-- Unfolding lemma for `OrbitType.subconjugateCount`. -/
lemma subconjugateCount_def (oL oH : OrbitType G) :
    subconjugateCount oL oH = Quotient.lift (s := Subgroup.conjSetoid G)
      (fun L : Subgroup G ↦ Nat.card {H' : Subgroup G // OrbitType.mk H' = oH ∧ L ≤ H'})
      (fun _ _ h ↦ by
        rcases Subgroup.isConjugate_iff.mp h with ⟨g, hg⟩
        exact Nat.card_congr (subconjugateSetEquivOfConj oH g hg)) oL := rfl

/-- Evaluating `OrbitType.subconjugateCount` at `OrbitType.mk L` and $o_H$. -/
@[simp, grind =] lemma subconjugateCount_mk (L : Subgroup G) (oH : OrbitType G) :
    subconjugateCount (OrbitType.mk L) oH =
      Nat.card {H' : Subgroup G // OrbitType.mk H' = oH ∧ L ≤ H'} := rfl

/-- If $\neg (o_L \le o_H)$, then $n(L, H) = 0$. -/
lemma subconjugateCount_eq_zero_of_not_le {oL oH : OrbitType G} (h : ¬ (oL ≤ oH)) :
    subconjugateCount oL oH = 0 := by
  induction oL using OrbitType.ind with | h L =>
    exact (subconjugateCount_mk L oH).trans <| Nat.card_eq_zero.mpr <| Or.inl
      ⟨fun ⟨H', hH'₁, hH'₂⟩ ↦ h (hH'₁ ▸ OrbitType.mk_le_mk_iff.mpr ⟨1, by simpa using hH'₂⟩)⟩

/-- In a finite group $G$, if $o_L \le o_H$, then $n(L, H) > 0$. -/
lemma subconjugateCount_pos_of_le [Finite G] {oL oH : OrbitType G} (h : oL ≤ oH) :
    0 < subconjugateCount oL oH := by
  induction oL using OrbitType.ind with | h L => ?_
  induction oH using OrbitType.ind with | h H => ?_
  rw [subconjugateCount_mk]
  rcases OrbitType.mk_le_mk_iff.mp h with ⟨g, hg⟩
  have : Nonempty {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk H ∧ L ≤ H'} :=
    ⟨⟨MulAut.conj g⁻¹ • H, OrbitType.mk_conj_smul g⁻¹ H, by
      rwa [← Subgroup.pointwise_smul_le_pointwise_smul_iff (a := MulAut.conj g),
        ← mul_smul, ← map_mul, mul_inv_cancel, map_one, one_smul]⟩⟩
  exact Nat.card_pos

/-- In a finite group $G$, $n(L, H) > 0$ if and only if $o_L \le o_H$. -/
lemma subconjugateCount_pos_iff_le [Finite G] {oL oH : OrbitType G} :
    0 < subconjugateCount oL oH ↔ oL ≤ oH :=
  ⟨fun hpos ↦ by_contra fun hnotle ↦ ne_of_gt hpos (subconjugateCount_eq_zero_of_not_le hnotle),
    subconjugateCount_pos_of_le⟩

/-- In a finite group $G$, $n(L, H) = 0$ if and only if $\neg (o_L \le o_H)$. -/
lemma subconjugateCount_eq_zero_iff_not_le [Finite G] {oL oH : OrbitType G} :
    subconjugateCount oL oH = 0 ↔ ¬ (oL ≤ oH) := by
  rw [← subconjugateCount_pos_iff_le, Nat.pos_iff_ne_zero, not_not]

/-- In a finite group $G$, $n(L, L) = 1$ for every orbit type $o_L = (L) \in \Phi(G)$. -/
@[simp, grind =] lemma subconjugateCount_self [Finite G] (oL : OrbitType G) :
    subconjugateCount oL oL = 1 := by
  induction oL using OrbitType.ind with | h L =>
    rw [subconjugateCount_mk]
    have : Unique {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk L ∧ L ≤ H'} :=
      ⟨⟨L, rfl, le_rfl⟩, fun ⟨_, hconj, hle⟩ ↦ Subtype.ext <|
        (Subgroup.eq_of_le_of_card_ge hle (OrbitType.mk_eq_mk_iff.mp hconj).card_eq.le).symm⟩
    exact Nat.card_unique

/-- For every orbit type $o_L \in \Phi(G)$, $n(L, G) = 1$. -/
@[simp, grind =] lemma subconjugateCount_top (oL : OrbitType G) :
    subconjugateCount oL ⊤ = 1 := by
  induction oL using OrbitType.ind with | h L =>
    rw [subconjugateCount_mk]
    have : Unique {H' : Subgroup G // OrbitType.mk H' = ⊤ ∧ L ≤ H'} :=
      ⟨⟨⊤, OrbitType.top_def.symm, le_top⟩, fun ⟨_, hconj, _⟩ ↦ Subtype.ext (by
        rw [OrbitType.top_def, OrbitType.mk_eq_mk_iff, Subgroup.isConjugate_iff] at hconj
        rcases hconj with ⟨g, hg⟩
        refine eq_top_iff.mpr fun x _ ↦ ?_
        simpa only [← hg, Subgroup.mem_pointwise_smul_iff_inv_smul_mem, inv_smul_smul] using
          Subgroup.mem_top (MulAut.conj g • x))⟩
    exact Nat.card_unique

end SubconjugateMultiplicity
end OrbitType

namespace MulAction
section HomogeneousSpaceFixedPoints
variable {G : Type*} [Group G]

/-- Partition of $(G/H)^L$ according to the exact isotropy subgroup $H' \in (H)$ containing $L$. -/
def fixedPointsQuotientSigmaEquiv (L H : Subgroup G) :
    fixedPointsSet L (G ⧸ H) ≃
      Σ H' : {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk H ∧ L ≤ H'},
        exactIsotropySet H'.val (G ⧸ H) where
  toFun x := ⟨⟨stabilizer G x.val, orbitType_stabilizer_quotient H x.val,
    mem_fixedPointsSet_iff_le_stabilizer.mp x.property⟩, ⟨x.val, mem_exactIsotropySet_iff.mpr rfl⟩⟩
  invFun p := ⟨p.2.val, mem_fixedPointsSet_iff_le_stabilizer.mpr
    ((mem_exactIsotropySet_iff.mp p.2.property).symm ▸ p.1.property.2)⟩
  left_inv _ := rfl
  right_inv := fun ⟨⟨_, _, _⟩, ⟨_, hx⟩⟩ ↦ by cases mem_exactIsotropySet_iff.mp hx; rfl

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsQuotientSigmaEquiv`. -/
lemma fixedPointsQuotientSigmaEquiv_def (L H : Subgroup G) :
    fixedPointsQuotientSigmaEquiv L H =
      { toFun := fun x ↦ ⟨⟨stabilizer G x.val, orbitType_stabilizer_quotient H x.val,
          mem_fixedPointsSet_iff_le_stabilizer.mp x.property⟩, ⟨x.val,
              mem_exactIsotropySet_iff.mpr rfl⟩⟩
        invFun := fun p ↦ ⟨p.2.val, mem_fixedPointsSet_iff_le_stabilizer.mpr
          ((mem_exactIsotropySet_iff.mp p.2.property).symm ▸ p.1.property.2)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun ⟨⟨_, _, _⟩, ⟨_, hx⟩⟩ ↦ by cases mem_exactIsotropySet_iff.mp hx; rfl } :=
  rfl

/-- First projection of `MulAction.fixedPointsQuotientSigmaEquiv L H x` is `stabilizer G x.1`. -/
@[simp, grind =] lemma coe_fixedPointsQuotientSigmaEquiv_apply_fst (L H : Subgroup G)
    (x : fixedPointsSet L (G ⧸ H)) :
    ((fixedPointsQuotientSigmaEquiv L H x).1 : Subgroup G) = stabilizer G x.val := rfl

/-- Second projection of `MulAction.fixedPointsQuotientSigmaEquiv L H x` is `x.1`. -/
@[simp, grind =] lemma fixedPointsQuotientSigmaEquiv_apply_snd (L H : Subgroup G)
    (x : fixedPointsSet L (G ⧸ H)) :
    ((fixedPointsQuotientSigmaEquiv L H x).2 : G ⧸ H) = x.val := rfl

/-- Inverse evaluation of `MulAction.fixedPointsQuotientSigmaEquiv L H` returns `p.2.1`. -/
@[simp, grind =] lemma coe_fixedPointsQuotientSigmaEquiv_symm_apply (L H : Subgroup G)
    (p : Σ H' : {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk H ∧ L ≤ H'},
      exactIsotropySet H'.val (G ⧸ H)) :
    ((fixedPointsQuotientSigmaEquiv L H).symm p : G ⧸ H) = p.2.val := rfl

/-- For any subgroups $L, H \le G$, $|(G/H)^L| = n(L, H) \cdot |W(H)|$. -/
theorem card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard (L H : Subgroup G) :
    Nat.card (fixedPointsSet L (G ⧸ H)) =
      OrbitType.subconjugateCount (OrbitType.mk L) (OrbitType.mk H) *
        (OrbitType.mk H).weylCard := by
  have hfiber : ∀ H' : {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk H ∧ L ≤ H'},
      Nonempty (exactIsotropySet H'.val (G ⧸ H) ≃ H.WeylGroup) := fun ⟨_, hH'₁, _⟩ ↦ by
    rcases Subgroup.isConjugate_iff.mp
      (Subgroup.isConjugate_symm (OrbitType.mk_eq_mk_iff.mp hH'₁)) with ⟨g, hg⟩
    exact ⟨((weylGroupEquivExactIsotropyQuotient H).trans (exactIsotropySetEquivOfConj g hg)).symm⟩
  have hequiv : fixedPointsSet L (G ⧸ H) ≃
      {H' : Subgroup G // OrbitType.mk H' = OrbitType.mk H ∧ L ≤ H'} × H.WeylGroup :=
    (fixedPointsQuotientSigmaEquiv L H).trans
      ((Equiv.sigmaCongrRight fun H' ↦ Classical.choice (hfiber H')).trans
        (Equiv.sigmaEquivProd _ _))
  rw [Nat.card_congr hequiv, Nat.card_prod, OrbitType.subconjugateCount_mk, OrbitType.weylCard_mk]

/-- The Weyl group cardinality $|W(H)|$ divides the fixed-point cardinality $|(G/H)^L|$. -/
lemma weylCard_dvd_card_fixedPointsSet_quotient (L H : Subgroup G) :
    (OrbitType.mk H).weylCard ∣ Nat.card (fixedPointsSet L (G ⧸ H)) :=
  card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard L H ▸ dvd_mul_left _ _

end HomogeneousSpaceFixedPoints
end MulAction

namespace OrbitType

/-- In a finite group $G$, the subconjugate multiplicity $n(L, H)$ equals $|(G/H)^L| / |W(H)|$. -/
theorem subconjugateCount_eq_card_fixedPointsSet_quotient_div_weylCard
    {G : Type*} [Group G] [Finite G] (L H : Subgroup G) :
    subconjugateCount (OrbitType.mk L) (OrbitType.mk H) =
      Nat.card (MulAction.fixedPointsSet L (G ⧸ H)) / (OrbitType.mk H).weylCard := by
  rw [MulAction.card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard,
    Nat.mul_div_cancel _ (OrbitType.weylCard_pos (OrbitType.mk H))]

end OrbitType

namespace MulAction
section OrbitDecompositionOfGSets
variable {G : Type*} [Group G]

/-- The orbit type $(G_x) \in \Phi(G)$ of a $G$-orbit $q \in X / G$. -/
def orbitTypeOfOrbit {X : Type*} [MulAction G X] (q : orbitRel.Quotient G X) : OrbitType G :=
  Quotient.lift (s := orbitRel G X) (fun x : X ↦ OrbitType.mk (stabilizer G x))
    (fun _ _ ⟨g, hg⟩ ↦ by rw [← hg, stabilizer_smul_eq, OrbitType.mk_conj_smul]) q

/-- Unfolding lemma for `MulAction.orbitTypeOfOrbit`. -/
lemma orbitTypeOfOrbit_def {X : Type*} [MulAction G X] (q : orbitRel.Quotient G X) :
    orbitTypeOfOrbit q = Quotient.lift (s := orbitRel G X)
      (fun x : X ↦ OrbitType.mk (stabilizer G x))
      (fun _ _ ⟨g, hg⟩ ↦ by rw [← hg, stabilizer_smul_eq, OrbitType.mk_conj_smul]) q := rfl

/-- The orbit type of the $G$-orbit of $x \in X$ is `(stabilizer G x)`. -/
@[simp, grind =] lemma orbitTypeOfOrbit_mk {X : Type*} [MulAction G X] (x : X) :
    orbitTypeOfOrbit (Quotient.mk (orbitRel G X) x) = OrbitType.mk (stabilizer G x) := rfl

/-- The number $n_o(X)$ of $G$-orbits of orbit type $o \in \Phi(G)$ in a $G$-set $X$. -/
noncomputable def orbitCount (X : Type*) [MulAction G X] (o : OrbitType G) : ℕ :=
  Nat.card {q : orbitRel.Quotient G X // orbitTypeOfOrbit q = o}

/-- Unfolding lemma for `MulAction.orbitCount`. -/
lemma orbitCount_def (X : Type*) [MulAction G X] (o : OrbitType G) :
    orbitCount X o = Nat.card {q : orbitRel.Quotient G X // orbitTypeOfOrbit q = o} := rfl

/-- In an empty $G$-set $X$, the number of $o$-orbits is $0$ for every $o \in \Phi(G)$. -/
@[simp, grind =] lemma orbitCount_of_isEmpty (X : Type*) [MulAction G X] [IsEmpty X]
    (o : OrbitType G) : orbitCount X o = 0 :=
  (orbitCount_def X o).trans <| Nat.card_eq_zero.mpr <|
    Or.inl ⟨fun ⟨q, _⟩ ↦ Quotient.inductionOn q isEmptyElim⟩

/-- The homogeneous space $G / H$ has a single orbit of orbit type $(H)$. -/
@[simp, grind =] lemma orbitCount_quotient_self (H : Subgroup G) :
    orbitCount (G ⧸ H) (OrbitType.mk H) = 1 := by
  rw [orbitCount_def]
  have : Unique {q : orbitRel.Quotient G (G ⧸ H) // orbitTypeOfOrbit q = OrbitType.mk H} :=
    ⟨⟨Quotient.mk (orbitRel G (G ⧸ H)) ((1 : G) : G ⧸ H),
      orbitType_stabilizer_quotient H ((1 : G) : G ⧸ H)⟩, fun ⟨q, _⟩ ↦ Subtype.ext (by
        induction q using Quotient.inductionOn with | h x => ?_
        induction x using QuotientGroup.induction_on with | H g => ?_
        exact Quotient.sound ⟨g, by simp [MulAction.Quotient.smul_mk]⟩)⟩
  exact Nat.card_unique

/-- For $o \neq (H)$, the homogeneous space $G / H$ has zero orbits of orbit type $o$. -/
lemma orbitCount_quotient_of_ne (H : Subgroup G) {o : OrbitType G} (h : o ≠ OrbitType.mk H) :
    orbitCount (G ⧸ H) o = 0 :=
  (orbitCount_def (G ⧸ H) o).trans <| Nat.card_eq_zero.mpr <| Or.inl ⟨fun ⟨q, hq⟩ ↦
    Quotient.inductionOn q (fun x hq' ↦ h ((orbitType_stabilizer_quotient H x).symm.trans hq').symm)
      hq⟩

/-- Equivalence between $(G / G_{x_0})^L$ and the $L$-fixed points of $X$ in the orbit of $x_0$. -/
noncomputable def fixedPointsOrbitFiberEquiv {X : Type*} [MulAction G X] (L : Subgroup G)
    (x₀ : X) :
    fixedPointsSet L (G ⧸ stabilizer G x₀) ≃
      {x : fixedPointsSet L X //
        Quotient.mk (orbitRel G X) x.val = Quotient.mk (orbitRel G X) x₀} where
  toFun y := ⟨⟨((orbitEquivQuotientStabilizer G x₀).symm y.val : X), by
      rw [mem_fixedPointsSet_iff_le_stabilizer, stabilizer_orbitEquivQuotientStabilizer_symm]
      exact mem_fixedPointsSet_iff_le_stabilizer.mp y.property⟩,
    Quotient.sound ((orbitEquivQuotientStabilizer G x₀).symm y.val).property⟩
  invFun x := ⟨orbitEquivQuotientStabilizer G x₀ ⟨x.val.val, Quotient.exact x.property⟩, by
    rw [mem_fixedPointsSet_iff_le_stabilizer, ← stabilizer_orbitEquivQuotientStabilizer_symm x₀,
      Equiv.symm_apply_apply]
    exact mem_fixedPointsSet_iff_le_stabilizer.mp x.val.property⟩
  left_inv y := Subtype.ext ((orbitEquivQuotientStabilizer G x₀).apply_symm_apply y.val)
  right_inv x := Subtype.ext (Subtype.ext (congrArg (Subtype.val : orbit G x₀ → X)
    ((orbitEquivQuotientStabilizer G x₀).symm_apply_apply ⟨x.val.val, Quotient.exact x.property⟩)))

/-- Explicit structure unfolding lemma for `MulAction.fixedPointsOrbitFiberEquiv`. -/
lemma fixedPointsOrbitFiberEquiv_def {X : Type*} [MulAction G X] (L : Subgroup G) (x₀ : X) :
    fixedPointsOrbitFiberEquiv L x₀ =
      { toFun := fun y ↦ ⟨⟨((orbitEquivQuotientStabilizer G x₀).symm y.val : X), by
            rw [mem_fixedPointsSet_iff_le_stabilizer, stabilizer_orbitEquivQuotientStabilizer_symm]
            exact mem_fixedPointsSet_iff_le_stabilizer.mp y.property⟩,
          Quotient.sound ((orbitEquivQuotientStabilizer G x₀).symm y.val).property⟩
        invFun := fun x ↦ ⟨orbitEquivQuotientStabilizer G x₀ ⟨x.val.val, Quotient.exact
            x.property⟩, by
          rw [mem_fixedPointsSet_iff_le_stabilizer,
            ← stabilizer_orbitEquivQuotientStabilizer_symm x₀, Equiv.symm_apply_apply]
          exact mem_fixedPointsSet_iff_le_stabilizer.mp x.val.property⟩
        left_inv := fun y ↦ Subtype.ext ((orbitEquivQuotientStabilizer G x₀).apply_symm_apply y.val)
        right_inv := fun x ↦ Subtype.ext (Subtype.ext (congrArg (Subtype.val : orbit G x₀ → X)
          ((orbitEquivQuotientStabilizer G x₀).symm_apply_apply ⟨x.val.val, Quotient.exact
              x.property⟩))) } :=
  rfl

/-- Applying `MulAction.fixedPointsOrbitFiberEquiv` extracts the point via
`(orbitEquivQuotientStabilizer G x₀).symm`. -/
@[simp, grind =] lemma coe_fixedPointsOrbitFiberEquiv_apply {X : Type*} [MulAction G X]
    (L : Subgroup G) (x₀ : X) (y : fixedPointsSet L (G ⧸ stabilizer G x₀)) :
    (((fixedPointsOrbitFiberEquiv L x₀ y).val : fixedPointsSet L X) : X) =
      ((orbitEquivQuotientStabilizer G x₀).symm y.val : X) := rfl

/-- Applying `(MulAction.fixedPointsOrbitFiberEquiv L x₀).symm` sends a point in the orbit of $x_0$
via `orbitEquivQuotientStabilizer G x₀`. -/
@[simp, grind =] lemma coe_fixedPointsOrbitFiberEquiv_symm_apply {X : Type*} [MulAction G X]
    (L : Subgroup G) (x₀ : X) (x : {x : fixedPointsSet L X //
      Quotient.mk (orbitRel G X) x.val = Quotient.mk (orbitRel G X) x₀}) :
    ((fixedPointsOrbitFiberEquiv L x₀).symm x : G ⧸ stabilizer G x₀) =
      orbitEquivQuotientStabilizer G x₀ ⟨x.val.val, Quotient.exact x.property⟩ := rfl

/-- The number of $L$-fixed points in a single $G$-orbit $q \in X / G$ of orbit type $o_M$ is
$n(L, M) \cdot |W(M)|$. -/
lemma card_fixedPointsOrbitFiber {X : Type*} [MulAction G X] (L : Subgroup G)
    (q : orbitRel.Quotient G X) :
    Nat.card {x : fixedPointsSet L X // Quotient.mk (orbitRel G X) x.val = q} =
      OrbitType.subconjugateCount (OrbitType.mk L) (orbitTypeOfOrbit q) *
        (orbitTypeOfOrbit q).weylCard := by
  induction q using Quotient.inductionOn with | h x₀ =>
    rw [← Nat.card_congr (fixedPointsOrbitFiberEquiv L x₀),
      card_fixedPointsSet_quotient_eq_subconjugateCount_mul_weylCard, orbitTypeOfOrbit_mk]

private lemma natCard_sigma {ι : Type*} [Fintype ι] (α : ι → Type*) [∀ i, Finite (α i)] :
    Nat.card (Σ i, α i) = ∑ i, Nat.card (α i) := by
  let _ : ∀ i, Fintype (α i) := fun i ↦ Fintype.ofFinite (α i)
  simp only [Nat.card_eq_fintype_card, Fintype.card_sigma]

/-- For any finite $G$-set $X$ and subgroup $L \le G$, the number of $L$-fixed points in $X$ is
$|X^L| = \sum_{(M) \in \Phi(G)} n_{(M)}(X) \cdot n(L, M) \cdot |W(M)|$. -/
theorem card_fixedPointsSet_eq_sum_orbitCount [Finite G] (X : Type*) [MulAction G X] [Finite X]
    (L : Subgroup G) :
    Nat.card (fixedPointsSet L X) =
      ∑ oM : OrbitType G,
        orbitCount X oM * OrbitType.subconjugateCount (OrbitType.mk L) oM * oM.weylCard := by
  let _ : Fintype (orbitRel.Quotient G X) := Fintype.ofFinite (orbitRel.Quotient G X)
  have h1 : Nat.card (fixedPointsSet L X) =
      ∑ q : orbitRel.Quotient G X,
        OrbitType.subconjugateCount (OrbitType.mk L) (orbitTypeOfOrbit q) *
          (orbitTypeOfOrbit q).weylCard := by
    rw [Nat.card_congr (Equiv.sigmaFiberEquiv fun x : fixedPointsSet L X ↦
      Quotient.mk (orbitRel G X) x.val).symm, natCard_sigma]
    exact Finset.sum_congr rfl fun q _ ↦ card_fixedPointsOrbitFiber L q
  let _ : ∀ oM : OrbitType G, Fintype {q : orbitRel.Quotient G X // orbitTypeOfOrbit q = oM} :=
    fun _ ↦ Fintype.ofFinite _
  rw [h1, ← (Equiv.sigmaFiberEquiv (orbitTypeOfOrbit (G := G) (X := X))).sum_comp
    (fun q ↦ OrbitType.subconjugateCount (OrbitType.mk L) (orbitTypeOfOrbit q) *
      (orbitTypeOfOrbit q).weylCard), Fintype.sum_sigma]
  refine Finset.sum_congr rfl fun oM _ ↦ ?_
  rw [Finset.sum_congr (g := fun _ ↦ OrbitType.subconjugateCount (OrbitType.mk L) oM * oM.weylCard)
      rfl fun x _ ↦ by simp only [Equiv.sigmaFiberEquiv_apply, x.property],
    Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, orbitCount_def,
    mul_assoc]

/-- Canonical equivalence between `MulAction.fixedPointsSet` and `MulAction.fixedPoints`. -/
def fixedPointsSetEquivFixedPoints (L : Subgroup G) (X : Type*) [MulAction G X] :
    fixedPointsSet L X ≃ fixedPoints L X :=
  Equiv.subtypeEquivRight fun x ↦ Iff.of_eq (congrArg (x ∈ ·) (fixedPointsSet_eq_fixedPoints L X))

/-- Explicit unfolding lemma for `MulAction.fixedPointsSetEquivFixedPoints`. -/
lemma fixedPointsSetEquivFixedPoints_def (L : Subgroup G) (X : Type*) [MulAction G X] :
    fixedPointsSetEquivFixedPoints L X = Equiv.subtypeEquivRight fun x ↦
      Iff.of_eq (congrArg (x ∈ ·) (fixedPointsSet_eq_fixedPoints L X)) := rfl

/-- Applying `MulAction.fixedPointsSetEquivFixedPoints` preserves the underlying element of $X$. -/
@[simp, grind =] lemma coe_fixedPointsSetEquivFixedPoints_apply (L : Subgroup G) (X : Type*)
    [MulAction G X] (x : fixedPointsSet L X) : (fixedPointsSetEquivFixedPoints L X x : X) = x.val :=
  rfl

/-- Applying `(MulAction.fixedPointsSetEquivFixedPoints L X).symm` preserves the underlying
element of $X$. -/
@[simp, grind =] lemma coe_fixedPointsSetEquivFixedPoints_symm_apply (L : Subgroup G) (X : Type*)
    [MulAction G X] (x : fixedPoints L X) :
    ((fixedPointsSetEquivFixedPoints L X).symm x : X) = x.val := rfl

/-- The cardinality of `MulAction.fixedPointsSet` coincides with `MulAction.mark`. -/
lemma card_fixedPointsSet_eq_mark (L : Subgroup G) (X : Type*) [MulAction G X] :
    Nat.card (fixedPointsSet L X) = mark L X :=
  (Nat.card_congr (fixedPointsSetEquivFixedPoints L X)).trans (mark_def L X).symm

/-- The Burnside mark $\Phi_{o_L}(X) = |X^L| \in \mathbb{N}$ of an orbit type
$o_L = (L) \in \Phi(G)$ on a $G$-set $X$. -/
noncomputable def orbitTypeMark (oL : OrbitType G) (X : Type*) [MulAction G X] : ℕ :=
  Quotient.lift (s := Subgroup.conjSetoid G) (fun L : Subgroup G ↦ mark L X)
    (fun L₁ _ h ↦ by
      rcases Subgroup.isConjugate_iff.mp h with ⟨g, hg⟩
      exact (hg ▸ mark_conj L₁ X g).symm) oL

/-- Unfolding lemma for `MulAction.orbitTypeMark`. -/
lemma orbitTypeMark_def (oL : OrbitType G) (X : Type*) [MulAction G X] :
    orbitTypeMark oL X = Quotient.lift (s := Subgroup.conjSetoid G) (fun L : Subgroup G ↦ mark L X)
      (fun L₁ _ h ↦ by
        rcases Subgroup.isConjugate_iff.mp h with ⟨g, hg⟩
        exact (hg ▸ mark_conj L₁ X g).symm) oL := rfl

/-- Evaluating `MulAction.orbitTypeMark` at `OrbitType.mk L` agrees with `MulAction.mark L X`. -/
@[simp, grind =] lemma orbitTypeMark_mk (L : Subgroup G) (X : Type*) [MulAction G X] :
    orbitTypeMark (OrbitType.mk L) X = mark L X := rfl

/-- $G$-equivariantly bijective $G$-sets have equal orbit-type marks. -/
lemma orbitTypeMark_congr (oL : OrbitType G) {X Y : Type*} [MulAction G X]
    [MulAction G Y] (e : X ≃ Y) (he : IsEquivariant G e) :
    orbitTypeMark oL X = orbitTypeMark oL Y :=
  OrbitType.ind (fun L ↦ mark_congr L e (isEquivariant_iff.mp he)) oL

end OrbitDecompositionOfGSets
end MulAction

/-- The Burnside module (and, for finite $G$, Burnside ring) $A(G) := \mathbb{Z}[\Phi(G)]$ of a
group $G$, represented as finitely supported formal $\mathbb{Z}$-linear combinations of orbit types
in $\Phi(G)$. -/
@[ext]
structure BurnsideRing (G : Type*) [Group G] where
  /-- The underlying finitely supported coefficient map $(H) \mapsto \mathrm{coeff}^H(a)$. -/
  toFinsupp : OrbitType G →₀ ℤ

namespace BurnsideRing

section ModuleAndBasis
variable {G : Type*} [Group G]

/-- The coefficient $\mathrm{coeff}_o(a) \in \mathbb{Z}$ of $o = (H)$ in $a \in A(G)$. -/
def coeff (a : BurnsideRing G) (o : OrbitType G) : ℤ := a.toFinsupp o

/-- Unfolding lemma for `BurnsideRing.coeff`. -/
lemma coeff_def (a : BurnsideRing G) (o : OrbitType G) : a.coeff o = a.toFinsupp o := rfl

/-- Two elements of `BurnsideRing G` are equal when all their orbit-type coefficients coincide. -/
lemma ext_coeff {a b : BurnsideRing G} (h : ∀ o, a.coeff o = b.coeff o) : a = b :=
  BurnsideRing.ext (Finsupp.ext h)

/-- Zero element of the Burnside module $A(G)$. -/
instance instZero : Zero (BurnsideRing G) := ⟨⟨0⟩⟩

/-- Addition of elements in the Burnside module $A(G)$. -/
noncomputable instance instAdd : Add (BurnsideRing G) := ⟨fun a b ↦ ⟨a.toFinsupp + b.toFinsupp⟩⟩

/-- Negation of elements in the Burnside module $A(G)$. -/
noncomputable instance instNeg : Neg (BurnsideRing G) := ⟨fun a ↦ ⟨-a.toFinsupp⟩⟩

/-- Subtraction of elements in the Burnside module $A(G)$. -/
noncomputable instance instSub : Sub (BurnsideRing G) := ⟨fun a b ↦ ⟨a.toFinsupp - b.toFinsupp⟩⟩

/-- Natural-number scalar multiplication on the Burnside module $A(G)$. -/
noncomputable instance instSMulNat : SMul ℕ (BurnsideRing G) := ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

/-- Integer scalar multiplication on the Burnside module $A(G)$. -/
noncomputable instance instSMulInt : SMul ℤ (BurnsideRing G) := ⟨fun n a ↦ ⟨n • a.toFinsupp⟩⟩

/-- Additive commutative group structure on the Burnside module $A(G)$. -/
noncomputable instance instAddCommGroup : AddCommGroup (BurnsideRing G) :=
  Function.Injective.addCommGroup toFinsupp (fun _ _ h ↦ BurnsideRing.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

/-- Underlying finitely supported function of `0 : BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_zero : (0 : BurnsideRing G).toFinsupp = 0 := rfl

/-- Underlying finitely supported function of a sum in `BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_add (a b : BurnsideRing G) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

/-- Underlying finitely supported function of a negation in `BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_neg (a : BurnsideRing G) :
    (-a).toFinsupp = -a.toFinsupp := rfl

/-- Underlying finitely supported function of a difference in `BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_sub (a b : BurnsideRing G) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

/-- Underlying finitely supported function of a natural-number multiple in `BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_nsmul (n : ℕ) (a : BurnsideRing G) :
    (n • a).toFinsupp = n • a.toFinsupp := rfl

/-- Underlying finitely supported function of an integer multiple in `BurnsideRing G`. -/
@[simp, grind =] lemma toFinsupp_zsmul (n : ℤ) (a : BurnsideRing G) :
    (n • a).toFinsupp = n • a.toFinsupp := rfl

/-- Canonical additive group isomorphism between `BurnsideRing G` and $\Phi(G) \to_0 \mathbb{Z}$. -/
noncomputable def toFinsuppAddEquiv : BurnsideRing G ≃+ (OrbitType G →₀ ℤ) where
  toFun := toFinsupp
  invFun f := ⟨f⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

/-- Explicit structure unfolding lemma for `BurnsideRing.toFinsuppAddEquiv`. -/
lemma toFinsuppAddEquiv_def :
    (toFinsuppAddEquiv : BurnsideRing G ≃+ (OrbitType G →₀ ℤ)) =
      { toFun := toFinsupp, invFun := fun f ↦ ⟨f⟩, left_inv := fun _ ↦ rfl,
        right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Applying `BurnsideRing.toFinsuppAddEquiv` returns `a.toFinsupp`. -/
@[simp, grind =] lemma toFinsuppAddEquiv_apply (a : BurnsideRing G) :
    toFinsuppAddEquiv a = a.toFinsupp := rfl

/-- The underlying `Finsupp` of `BurnsideRing.toFinsuppAddEquiv.symm f` is `f`. -/
@[simp, grind =] lemma toFinsuppAddEquiv_symm_apply (f : OrbitType G →₀ ℤ) :
    (toFinsuppAddEquiv.symm f).toFinsupp = f := rfl

/-- Every orbit-type coefficient of $0 \in A(G)$ is $0$. -/
@[simp, grind =] lemma coeff_zero (o : OrbitType G) : (0 : BurnsideRing G).coeff o = 0 := rfl

/-- Orbit-type coefficients are additive: $\mathrm{coeff}_o(a + b) =
\mathrm{coeff}_o(a) + \mathrm{coeff}_o(b)$. -/
@[simp, grind =] lemma coeff_add (a b : BurnsideRing G) (o : OrbitType G) :
    (a + b).coeff o = a.coeff o + b.coeff o := rfl

/-- Orbit-type coefficients preserve negation. -/
@[simp, grind =] lemma coeff_neg (a : BurnsideRing G) (o : OrbitType G) :
    (-a).coeff o = -a.coeff o := rfl

/-- Orbit-type coefficients preserve subtraction. -/
@[simp, grind =] lemma coeff_sub (a b : BurnsideRing G) (o : OrbitType G) :
    (a - b).coeff o = a.coeff o - b.coeff o := rfl

/-- Orbit-type coefficients commute with integer scalar multiplication. -/
@[simp, grind =] lemma coeff_zsmul (n : ℤ) (a : BurnsideRing G) (o : OrbitType G) :
    (n • a).coeff o = n * a.coeff o := by simp [coeff]

/-- Orbit-type coefficients commute with natural-number scalar multiplication. -/
@[simp, grind =] lemma coeff_nsmul (n : ℕ) (a : BurnsideRing G) (o : OrbitType G) :
    (n • a).coeff o = n * a.coeff o := by simp [coeff]

/-- Coefficient extraction $\mathrm{coeff}_o : A(G) \to \mathbb{Z}$ as a bundled additive monoid
homomorphism. -/
def coeffAddMonoidHom (o : OrbitType G) : BurnsideRing G →+ ℤ where
  toFun a := a.coeff o
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Explicit structure unfolding lemma for `BurnsideRing.coeffAddMonoidHom`. -/
lemma coeffAddMonoidHom_def (o : OrbitType G) :
    coeffAddMonoidHom o =
      { toFun := fun a ↦ a.coeff o, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } := rfl

/-- Evaluating `BurnsideRing.coeffAddMonoidHom o` on $a \in A(G)$ returns `a.coeff o`. -/
@[simp, grind =] lemma coeffAddMonoidHom_apply (o : OrbitType G) (a : BurnsideRing G) :
    coeffAddMonoidHom o a = a.coeff o := rfl

/-- Orbit-type coefficients commute with finite sums in `BurnsideRing G`. -/
@[simp] lemma coeff_sum {ι : Type*} (s : Finset ι) (f : ι → BurnsideRing G) (o : OrbitType G) :
    (∑ i ∈ s, f i).coeff o = ∑ i ∈ s, (f i).coeff o := map_sum (coeffAddMonoidHom o) f s

/-- The basis element $(H) \in A(G)$ associated with an orbit type $o = (H) \in \Phi(G)$. -/
noncomputable def basis (o : OrbitType G) : BurnsideRing G := ⟨Finsupp.single o 1⟩

/-- Unfolding lemma for `BurnsideRing.basis`. -/
lemma basis_def (o : OrbitType G) : basis o = ⟨Finsupp.single o 1⟩ := rfl

/-- Underlying finitely supported function of the basis element `BurnsideRing.basis o`. -/
@[simp, grind =] lemma toFinsupp_basis (o : OrbitType G) :
    (basis o).toFinsupp = Finsupp.single o 1 := rfl

/-- The coefficient of `BurnsideRing.basis o` at `o` itself is $1$. -/
@[simp, grind =] lemma coeff_basis_self (o : OrbitType G) :
    (basis o).coeff o = 1 := by simp [basis, coeff]

/-- Evaluating `BurnsideRing.basis o` at any distinct orbit type $o' \neq o$ gives $0$. -/
lemma coeff_basis_of_ne {o o' : OrbitType G} (h : o ≠ o') : (basis o).coeff o' = 0 := by
  simp [basis, coeff, h]

/-- Kronecker formula for the coefficients of `BurnsideRing.basis o`. -/
lemma coeff_basis [DecidableEq (OrbitType G)] (o o' : OrbitType G) :
    (basis o).coeff o' = if o = o' then 1 else 0 := by
  simp [basis, coeff, Finsupp.single_apply, eq_comm]

/-- The basis map $o \mapsto (H) \in A(G)$ is injective. -/
lemma basis_injective : Function.Injective (basis (G := G)) :=
  fun _ _ h ↦ Finsupp.single_left_injective (one_ne_zero : (1 : ℤ) ≠ 0) (congr_arg toFinsupp h)

/-- Every basis element $(H) \in A(G)$ is non-zero. -/
lemma basis_ne_zero (o : OrbitType G) : basis o ≠ 0 :=
  fun h ↦ (one_ne_zero : (1 : ℤ) ≠ 0) (by simpa using congr_arg (·.coeff o) h)

/-- The Burnside module $A(G)$ is nontrivial for every group $G$, witnessed by $(G) \neq 0$. -/
instance instNontrivial : Nontrivial (BurnsideRing G) := ⟨⟨basis ⊤, 0, basis_ne_zero ⊤⟩⟩

/-- The finite set of orbit types $o \in \Phi(G)$ at which $a \in A(G)$ has non-zero coefficient. -/
def support (a : BurnsideRing G) : Finset (OrbitType G) := a.toFinsupp.support

/-- Unfolding lemma for `BurnsideRing.support`. -/
lemma support_def (a : BurnsideRing G) : a.support = a.toFinsupp.support := rfl

/-- An orbit type $o$ lies in `a.support` if and only if `a.coeff o ≠ 0`. -/
@[simp, grind =] lemma mem_support_iff {a : BurnsideRing G} {o : OrbitType G} :
    o ∈ a.support ↔ a.coeff o ≠ 0 := Finsupp.mem_support_iff

/-- The support of $0 \in A(G)$ is empty. -/
@[simp, grind =] lemma support_zero : (0 : BurnsideRing G).support = ∅ := Finsupp.support_zero

/-- The support of the basis generator `BurnsideRing.basis o` is the singleton `{o}`. -/
@[simp, grind =] lemma support_basis (o : OrbitType G) :
    (basis o).support = {o} := Finsupp.support_single o one_ne_zero

/-- Every element $a \in A(G)$ decomposes over its finite support as
$a = \sum_{o \in \mathrm{supp}(a)} \mathrm{coeff}_o(a) \cdot o$. -/
theorem sum_support_coeff_smul_basis (a : BurnsideRing G) :
    ∑ o ∈ a.support, a.coeff o • basis o = a := by
  classical
  refine ext_coeff fun o' ↦ ?_
  have hsum : (∑ o ∈ a.support, (a.coeff o • basis o).coeff o') =
      ∑ o ∈ a.support, if o = o' then a.coeff o else 0 :=
    Finset.sum_congr rfl fun o _ ↦ by simp [coeff_basis]
  rw [coeff_sum, hsum, Finset.sum_ite_eq']
  split_ifs with h
  · rfl
  · exact (not_not.mp (mt mem_support_iff.mpr h)).symm

/-- Decomposition of any element $a \in A(G)$ for a finite group $G$ over all $o \in \Phi(G)$. -/
theorem sum_coeff_smul_basis [Finite G] (a : BurnsideRing G) :
    ∑ o : OrbitType G, a.coeff o • basis o = a := by
  classical
  exact ext_coeff fun o' ↦ by simp [coeff_basis]

/-- Predicate expressing that an element $a \in A(G)$ is supported on $\Phi_0(G)$. -/
def IsSupportedOnFiniteWeyl (a : BurnsideRing G) : Prop :=
  ∀ o : OrbitType G, o ∉ OrbitType.finiteWeylOrbitTypes G → a.coeff o = 0

/-- Characterization of `BurnsideRing.IsSupportedOnFiniteWeyl` via vanishing outside $\Phi_0(G)$. -/
@[simp, grind =] lemma isSupportedOnFiniteWeyl_iff {a : BurnsideRing G} :
    a.IsSupportedOnFiniteWeyl ↔
      ∀ o : OrbitType G, o ∉ OrbitType.finiteWeylOrbitTypes G → a.coeff o = 0 := Iff.rfl

/-- The zero element of $A(G)$ is supported on $\Phi_0(G)$. -/
lemma isSupportedOnFiniteWeyl_zero : (0 : BurnsideRing G).IsSupportedOnFiniteWeyl := fun _ _ ↦ rfl

/-- Elements supported on $\Phi_0(G)$ are closed under addition. -/
lemma IsSupportedOnFiniteWeyl.add {a b : BurnsideRing G}
    (ha : a.IsSupportedOnFiniteWeyl) (hb : b.IsSupportedOnFiniteWeyl) :
    (a + b).IsSupportedOnFiniteWeyl := fun o ho ↦ by rw [coeff_add, ha o ho, hb o ho, add_zero]

/-- Elements supported on $\Phi_0(G)$ are closed under negation. -/
lemma IsSupportedOnFiniteWeyl.neg {a : BurnsideRing G} (ha : a.IsSupportedOnFiniteWeyl) :
    (-a).IsSupportedOnFiniteWeyl := fun o ho ↦ by rw [coeff_neg, ha o ho, neg_zero]

/-- Elements supported on $\Phi_0(G)$ are closed under subtraction. -/
lemma IsSupportedOnFiniteWeyl.sub {a b : BurnsideRing G}
    (ha : a.IsSupportedOnFiniteWeyl) (hb : b.IsSupportedOnFiniteWeyl) :
    (a - b).IsSupportedOnFiniteWeyl := fun o ho ↦ by rw [coeff_sub, ha o ho, hb o ho, sub_zero]

/-- Elements supported on $\Phi_0(G)$ are closed under integer scalar multiplication. -/
lemma IsSupportedOnFiniteWeyl.zsmul (n : ℤ) {a : BurnsideRing G}
    (ha : a.IsSupportedOnFiniteWeyl) : (n • a).IsSupportedOnFiniteWeyl :=
  fun o ho ↦ by rw [coeff_zsmul, ha o ho, mul_zero]

/-- For a finite group $G$, every element of $A(G)$ is supported on $\Phi_0(G) = \Phi(G)$. -/
lemma isSupportedOnFiniteWeyl_of_finite [Finite G] (a : BurnsideRing G) :
    a.IsSupportedOnFiniteWeyl := fun o ho ↦ by
  rw [OrbitType.finiteWeylOrbitTypes_eq_univ] at ho; exact False.elim (ho (Set.mem_univ o))

/-- A basis element $(H)$ for $(H) \in \Phi_0(G)$ is supported on $\Phi_0(G)$. -/
lemma isSupportedOnFiniteWeyl_basis {o : OrbitType G} (ho : o ∈ OrbitType.finiteWeylOrbitTypes G) :
    (basis o).IsSupportedOnFiniteWeyl := fun _ ho' ↦ coeff_basis_of_ne (fun h ↦ ho' (h ▸ ho))

/-- In $\mathrm{Multiplicative}\,\mathbb{Z}$, the bottom basis element $(\{1\})$ is not supported
on $\Phi_0(\mathrm{Multiplicative}\,\mathbb{Z})$. -/
theorem not_isSupportedOnFiniteWeyl_basis_bot_mulInt :
    ¬ (basis (⊥ : OrbitType (Multiplicative ℤ))).IsSupportedOnFiniteWeyl := fun h ↦
  one_ne_zero <| (coeff_basis_self (⊥ : OrbitType (Multiplicative ℤ))).symm.trans <|
    h ⊥ (OrbitType.mem_finiteWeylOrbitTypes_iff.not.mpr OrbitType.not_hasFiniteWeylGroup_bot_mulInt)

end ModuleAndBasis

section FiniteWeylSubmodule
variable (G : Type*) [Group G]

/-- The $\mathbb{Z}$-submodule of $A(G)$ supported on finite-Weyl orbit types $\Phi_0(G)$. -/
noncomputable def finiteWeylSubmodule : Submodule ℤ (BurnsideRing G) where
  carrier := {a : BurnsideRing G | a.IsSupportedOnFiniteWeyl}
  add_mem' ha hb := ha.add hb
  zero_mem' := isSupportedOnFiniteWeyl_zero
  smul_mem' n _ ha := ha.zsmul n

/-- Explicit structure unfolding lemma for `BurnsideRing.finiteWeylSubmodule`. -/
lemma finiteWeylSubmodule_def : finiteWeylSubmodule G =
    { carrier := {a : BurnsideRing G | a.IsSupportedOnFiniteWeyl}
      add_mem' := fun ha hb ↦ ha.add hb, zero_mem' := isSupportedOnFiniteWeyl_zero
      smul_mem' := fun n _ ha ↦ ha.zsmul n } := rfl

variable {G} in
/-- Membership in `BurnsideRing.finiteWeylSubmodule G` is `BurnsideRing.IsSupportedOnFiniteWeyl`. -/
@[simp, grind =] lemma mem_finiteWeylSubmodule_iff {a : BurnsideRing G} :
    a ∈ finiteWeylSubmodule G ↔ a.IsSupportedOnFiniteWeyl := Iff.rfl

/-- For a finite group $G$, the finite-Weyl submodule equals the entire Burnside module $A(G)$. -/
@[simp] lemma finiteWeylSubmodule_eq_top [Finite G] : finiteWeylSubmodule G = ⊤ := by
  ext a
  simp only [mem_finiteWeylSubmodule_iff, Submodule.mem_top, iff_true]
  exact isSupportedOnFiniteWeyl_of_finite a

end FiniteWeylSubmodule

section MarkHomomorphismAndRecurrence
variable {G : Type*} [Group G]

/-- The mark additive homomorphism $\Phi_L : A(G) \to \mathbb{Z}$ sending
$a = \sum_{(K)} n_K (K)$ to $\sum_{(K)} n_K n(L, K) |W(K)|$. -/
noncomputable def mark (oL : OrbitType G) : BurnsideRing G →+ ℤ where
  toFun a := a.toFinsupp.sum fun oK c ↦
    c * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)
  map_zero' := Finsupp.sum_zero_index
  map_add' _ _ := Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring)

/-- Explicit structure unfolding lemma for `BurnsideRing.mark`. -/
lemma mark_def (oL : OrbitType G) : mark oL =
    { toFun := fun a ↦ a.toFinsupp.sum fun oK c ↦
        c * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)
      map_zero' := Finsupp.sum_zero_index
      map_add' := fun _ _ ↦ Finsupp.sum_add_index' (fun _ ↦ by ring) (fun _ _ _ ↦ by ring) } := rfl

/-- For finite $G$, `BurnsideRing.mark oL a` expands over all $o_K \in \Phi(G)$. -/
lemma mark_apply [Finite G] (oL : OrbitType G) (a : BurnsideRing G) :
    mark oL a =
      ∑ oK : OrbitType G,
        a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ) :=
  Finsupp.sum_fintype a.toFinsupp
    (fun oK c ↦ c * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) (fun _ ↦ by ring)

/-- Evaluating `BurnsideRing.mark oL` on a basis element $(H)$ gives $n(L, H) \cdot |W(H)|$. -/
@[simp, grind =] lemma mark_basis (oL oH : OrbitType G) :
    mark oL (basis oH) = (OrbitType.subconjugateCount oL oH : ℤ) * (oH.weylCard : ℤ) := by
  dsimp [mark, basis]; rw [Finsupp.sum_single_index (by ring)]; ring

/-- Evaluating `BurnsideRing.mark oL` on $(G)$ gives $1$ for every $o_L \in \Phi(G)$. -/
lemma mark_basis_top (oL : OrbitType G) : mark oL (basis ⊤) = 1 := by
  rw [mark_basis, OrbitType.subconjugateCount_top, OrbitType.weylCard_top]; ring

/-- `BurnsideRing.mark oL` commutes with integer scalar multiplication. -/
@[simp, grind =] lemma mark_zsmul (oL : OrbitType G) (n : ℤ) (a : BurnsideRing G) :
    mark oL (n • a) = n * mark oL a := by simp

/-- `BurnsideRing.mark oL` commutes with natural-number scalar multiplication. -/
@[simp, grind =] lemma mark_nsmul (oL : OrbitType G) (n : ℕ) (a : BurnsideRing G) :
    mark oL (n • a) = n * mark oL a := by simp

/-- Upper-triangular decomposition of `BurnsideRing.mark oL a` into the diagonal term at $o_L$ and
the sum over $o_K > o_L$. -/
theorem mark_eq_coeff_mul_weylCard_add_sum [Finite G] [DecidableLT (OrbitType G)]
    (a : BurnsideRing G) (oL : OrbitType G) :
    mark oL a =
      a.coeff oL * (oL.weylCard : ℤ) +
        ∑ oK ∈ Finset.univ.filter (oL < ·),
          a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ) := by
  classical
  rw [mark_apply, ← Finset.add_sum_erase _ _ (Finset.mem_univ oL)]
  simp only [OrbitType.subconjugateCount_self, Nat.cast_one, mul_one]
  congr 1
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase oL) (oL < ·)]
  have hzero : (∑ oK ∈ (Finset.univ.erase oL).filter (fun x ↦ ¬ oL < x),
      a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) = 0 :=
    Finset.sum_eq_zero fun oK hoK ↦ by
      simp only [Finset.mem_filter, Finset.mem_erase] at hoK
      have hnotle : ¬ (oL ≤ oK) := fun hle ↦ hoK.2 (lt_of_le_of_ne hle hoK.1.1.symm)
      rw [OrbitType.subconjugateCount_eq_zero_of_not_le hnotle, Nat.cast_zero, mul_zero, zero_mul]
  rw [hzero, add_zero]
  refine Finset.sum_congr (Finset.ext fun oK ↦ ?_) (fun _ _ ↦ rfl)
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, true_and]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨⟨ne_of_gt h, trivial⟩, h⟩⟩

/-- For any $a \in A(G)$ and $o_L \in \Phi(G)$, $|W(L)|$ divides
$\Phi_L(a) - \sum_{o_K > o_L} \mathrm{coeff}^K(a) \cdot n(L, K) \cdot |W(K)|$. -/
lemma weylCard_dvd_mark_sub_sum [Finite G] [DecidableLT (OrbitType G)]
    (a : BurnsideRing G) (oL : OrbitType G) :
    (oL.weylCard : ℤ) ∣
      (mark oL a - ∑ oK ∈ Finset.univ.filter (oL < ·),
        a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) :=
  ⟨a.coeff oL, by linarith [mark_eq_coeff_mul_weylCard_add_sum a oL]⟩

/-- Downward recurrence formula expressing $\mathrm{coeff}^L(a)$ in terms of $\Phi_L(a)$ and
$\mathrm{coeff}^K(a)$ for $o_K > o_L$. -/
theorem coeff_eq_mark_sub_sum_div_weylCard [Finite G] [DecidableLT (OrbitType G)]
    (a : BurnsideRing G) (oL : OrbitType G) :
    a.coeff oL =
      (mark oL a - ∑ oK ∈ Finset.univ.filter (oL < ·),
        a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
        (oL.weylCard : ℤ) := by
  have hsub : mark oL a - ∑ oK ∈ Finset.univ.filter (oL < ·),
      a.coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ) =
      a.coeff oL * (oL.weylCard : ℤ) := by linarith [mark_eq_coeff_mul_weylCard_add_sum a oL]
  have hpos : (oL.weylCard : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (OrbitType.weylCard_pos oL))
  rw [hsub, Int.mul_ediv_cancel _ hpos]

private lemma orbitType_downward_induction [Finite G] {P : OrbitType G → Prop}
    (h : ∀ o, (∀ oK, o < oK → P oK) → P o) (o : OrbitType G) : P o := by
  suffices ∀ n, ∀ o : OrbitType G, Nat.card G - o.card = n → P o from this _ o rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    refine fun o hn ↦ h o fun oK hoK ↦ ih (Nat.card G - oK.card) ?_ oK rfl
    have := OrbitType.card_lt_of_lt hoK; have := OrbitType.card_le_card_group oK; omega

/-- In a finite group $G$, an element $a \in A(G)$ is uniquely determined by its marks. -/
theorem mark_injective [Finite G] {a b : BurnsideRing G}
    (h : ∀ oL : OrbitType G, mark oL a = mark oL b) : a = b := by
  classical
  refine ext_coeff (orbitType_downward_induction fun o ih ↦ ?_)
  rw [coeff_eq_mark_sub_sum_div_weylCard a o, coeff_eq_mark_sub_sum_div_weylCard b o, h o]
  congr 2
  exact Finset.sum_congr rfl fun oK hoK ↦ by rw [ih oK (Finset.mem_filter.mp hoK).2]

/-- In a finite group $G$, two elements $a, b \in A(G)$ have identical marks at every orbit type
if and only if $a = b$. -/
theorem mark_eq_mark_iff [Finite G] {a b : BurnsideRing G} :
    (∀ oL : OrbitType G, mark oL a = mark oL b) ↔ a = b :=
  ⟨mark_injective, fun h _ ↦ h ▸ rfl⟩

/-- Recursive computation of the Burnside module coefficients from a candidate mark function
$m : \Phi(G) \to \mathbb{Z}$ via downward recurrence on orbit types. -/
noncomputable def coeffOfMarks [Finite G] (m : OrbitType G → ℤ) (oL : OrbitType G) : ℤ :=
  (m oL -
    ∑ oK ∈ (@Finset.filter (OrbitType G) (oL < ·) (Classical.decPred _) Finset.univ).attach,
      have : Nat.card G - oK.val.card < Nat.card G - oL.card := by
        have hlt : oL < oK.val :=
            (@Finset.mem_filter _ _ (Classical.decPred _) _ _).mp oK.property |>.2
        have := OrbitType.card_lt_of_lt hlt; have := OrbitType.card_le_card_group oK.val; omega
      coeffOfMarks m oK.val * (OrbitType.subconjugateCount oL oK.val : ℤ) * (oK.val.weylCard : ℤ)) /
    (oL.weylCard : ℤ)
termination_by Nat.card G - oL.card

private lemma classical_filter_lt_eq [Finite G] [DecidableLT (OrbitType G)] (oL : OrbitType G) :
    @Finset.filter (OrbitType G) (oL < ·) (Classical.decPred _) Finset.univ =
      Finset.univ.filter (oL < ·) := by convert rfl

/-- Unfolding the recurrence formula for `BurnsideRing.coeffOfMarks`. -/
theorem coeffOfMarks_eq [Finite G] [DecidableLT (OrbitType G)]
    (m : OrbitType G → ℤ) (oL : OrbitType G) :
    coeffOfMarks m oL =
      (m oL - ∑ oK ∈ Finset.univ.filter (oL < ·),
        coeffOfMarks m oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
        (oL.weylCard : ℤ) := by
  rw [coeffOfMarks, Finset.sum_attach
    (@Finset.filter (OrbitType G) (oL < ·) (Classical.decPred _) Finset.univ)
    (fun oK ↦ coeffOfMarks m oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)),
    classical_filter_lt_eq]

/-- The element $\Psi(m) \in A(G)$ reconstructed from $m : \Phi(G) \to \mathbb{Z}$ by downward
recurrence. -/
noncomputable def ofMarks [Finite G] (m : OrbitType G → ℤ) : BurnsideRing G :=
  ⟨Finsupp.equivFunOnFinite.symm (coeffOfMarks m)⟩

/-- Unfolding lemma for `BurnsideRing.ofMarks`. -/
lemma ofMarks_def [Finite G] (m : OrbitType G → ℤ) :
    ofMarks m = ⟨Finsupp.equivFunOnFinite.symm (coeffOfMarks m)⟩ := rfl

/-- The coefficient of `BurnsideRing.ofMarks m` at `oL` equals `BurnsideRing.coeffOfMarks m oL`. -/
@[simp, grind =] lemma coeff_ofMarks [Finite G] (m : OrbitType G → ℤ) (oL : OrbitType G) :
    (ofMarks m).coeff oL = coeffOfMarks m oL := rfl

/-- The coefficients of `BurnsideRing.ofMarks m` satisfy the downward recurrence formula. -/
theorem coeff_ofMarks_recurrence [Finite G] [DecidableLT (OrbitType G)]
    (m : OrbitType G → ℤ) (oL : OrbitType G) :
    (ofMarks m).coeff oL =
      (m oL - ∑ oK ∈ Finset.univ.filter (oL < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) /
        (oL.weylCard : ℤ) := by
  simpa only [coeff_ofMarks] using coeffOfMarks_eq m oL

/-- Reconstructing an element $a \in A(G)$ via `BurnsideRing.ofMarks` from its own mark function
recovers $a$. -/
@[simp] theorem ofMarks_mark [Finite G] (a : BurnsideRing G) :
    ofMarks (fun oL ↦ mark oL a) = a := by
  classical
  refine ext_coeff (orbitType_downward_induction fun o ih ↦ ?_)
  rw [coeff_ofMarks_recurrence, coeff_eq_mark_sub_sum_div_weylCard a o]
  congr 2
  exact Finset.sum_congr rfl fun oK hoK ↦ by rw [ih oK (Finset.mem_filter.mp hoK).2]

/-- A function $m : \Phi(G) \to \mathbb{Z}$ on a finite group $G$ is a Burnside mark function if
it satisfies Burnside's mark congruences at every orbit type $o_L \in \Phi(G)$. -/
class IsMarkFunction [Finite G] (m : OrbitType G → ℤ) : Prop where
  /-- Burnside's divisibility congruence at each orbit type $o_L \in \Phi(G)$. -/
  weylCard_dvd_sub_sum :
    ∀ oL : OrbitType G,
      (oL.weylCard : ℤ) ∣
        (m oL -
          ∑ oK ∈ @Finset.filter (OrbitType G) (oL < ·) (Classical.decPred _) Finset.univ,
            (ofMarks m).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ))

/-- Explicit congruence characterization of `BurnsideRing.IsMarkFunction` using the active
`DecidableLT (OrbitType G)` instance. -/
@[simp, grind =] lemma isMarkFunction_iff [Finite G] [DecidableLT (OrbitType G)]
    {m : OrbitType G → ℤ} :
    IsMarkFunction m ↔ ∀ oL : OrbitType G, (oL.weylCard : ℤ) ∣
      (m oL - ∑ oK ∈ Finset.univ.filter (oL < ·),
        (ofMarks m).coeff oK * (OrbitType.subconjugateCount oL oK : ℤ) * (oK.weylCard : ℤ)) :=
  ⟨fun ⟨h⟩ oL ↦ classical_filter_lt_eq oL ▸ h oL,
    fun h ↦ ⟨fun oL ↦ (classical_filter_lt_eq oL).symm ▸ h oL⟩⟩

/-- If $m : \Phi(G) \to \mathbb{Z}$ is a Burnside mark function on a finite group $G$, then
`BurnsideRing.mark` of `BurnsideRing.ofMarks m` equals $m(o_L)$ at every orbit type $o_L$. -/
theorem mark_ofMarks [Finite G] {m : OrbitType G → ℤ} [hm : IsMarkFunction m]
    (oL : OrbitType G) : mark oL (ofMarks m) = m oL := by
  classical
  rw [mark_eq_coeff_mul_weylCard_add_sum, coeff_ofMarks_recurrence,
    Int.ediv_mul_cancel ((isMarkFunction_iff.mp hm) oL), sub_add_cancel]

/-- For every $a \in A(G)$ on a finite group $G$, $o_L \mapsto \Phi_L(a)$ satisfies
`BurnsideRing.IsMarkFunction`. -/
instance instIsMarkFunctionMark [Finite G] (a : BurnsideRing G) :
    IsMarkFunction (fun oL ↦ mark oL a) := by
  classical
  refine isMarkFunction_iff.mpr fun oL ↦ ?_
  rw [ofMarks_mark]; exact weylCard_dvd_mark_sub_sum a oL

/-- Lemma form of `BurnsideRing.instIsMarkFunctionMark`. -/
lemma isMarkFunction_mark [Finite G] (a : BurnsideRing G) :
    IsMarkFunction (fun oL ↦ mark oL a) := inferInstance

/-- On a finite group $G$, $m : \Phi(G) \to \mathbb{Z}$ lies in the image of `BurnsideRing.mark`
if and only if `BurnsideRing.IsMarkFunction m` holds. -/
theorem exists_mark_eq_iff_isMarkFunction [Finite G] {m : OrbitType G → ℤ} :
    (∃ a : BurnsideRing G, ∀ oL : OrbitType G, mark oL a = m oL) ↔ IsMarkFunction m :=
  ⟨fun ⟨a, ha⟩ ↦ (funext fun oL ↦ ha oL) ▸ isMarkFunction_mark a,
    fun hm ↦ ⟨ofMarks m, fun oL ↦ mark_ofMarks (hm := hm) oL⟩⟩

private lemma coeff_ofMarks_eq_zero_of_eq_zero_above [Finite G]
    {m : OrbitType G → ℤ} {oL : OrbitType G} (hm : ∀ oK : OrbitType G, oL ≤ oK → m oK = 0) :
    (ofMarks m).coeff oL = 0 := by
  classical
  refine orbitType_downward_induction (P := fun o ↦ oL ≤ o → (ofMarks m).coeff o = 0)
    (fun o ih hle ↦ ?_) oL le_rfl
  rw [coeff_ofMarks_recurrence, hm o hle, Finset.sum_eq_zero fun oK hoK ↦ ?_,
    sub_zero, Int.zero_ediv]
  have hoK' := (Finset.mem_filter.mp hoK).2
  rw [ih oK hoK' (hle.trans hoK'.le), zero_mul, zero_mul]

/-- In any nontrivial finite group $G$, the indicator function supported at $\bot$ with value $1$
violates Burnside's mark congruence at $\bot$. -/
theorem not_isMarkFunction_single_bot [Finite G] [Nontrivial G] [DecidableEq (OrbitType G)] :
    ¬ IsMarkFunction (fun o : OrbitType G ↦ if o = ⊥ then 1 else 0) := by
  classical
  intro h
  have hbot := (isMarkFunction_iff.mp h) ⊥
  have hsum : (∑ oK ∈ Finset.univ.filter ((⊥ : OrbitType G) < ·),
      (ofMarks (fun o : OrbitType G ↦ if o = ⊥ then 1 else 0)).coeff oK *
        (OrbitType.subconjugateCount ⊥ oK : ℤ) * (oK.weylCard : ℤ)) = 0 :=
    Finset.sum_eq_zero fun oK hoK ↦ by
      have hoK' := (Finset.mem_filter.mp hoK).2
      have hc : (ofMarks (fun o : OrbitType G ↦ if o = ⊥ then 1 else 0)).coeff oK = 0 :=
        coeff_ofMarks_eq_zero_of_eq_zero_above fun oM hoM ↦ by
          simp [ne_of_gt (lt_of_lt_of_le hoK' hoM)]
      rw [hc, zero_mul, zero_mul]
  simp only [↓reduceIte, hsum, sub_zero, OrbitType.weylCard_bot] at hbot
  exact not_le_of_gt Finite.one_lt_card (Nat.le_of_dvd zero_lt_one (Int.ofNat_dvd.mp hbot))

/-- Concrete ground witness on $S_3$: `BurnsideRing.IsMarkFunction` holds for the mark of $(S_3)$
and fails for the indicator function at $\bot$. -/
theorem exists_isMarkFunction_and_not_perm_fin3 :
    (∃ m : OrbitType (Equiv.Perm (Fin 3)) → ℤ, IsMarkFunction m) ∧
      ∃ m : OrbitType (Equiv.Perm (Fin 3)) → ℤ, ¬ IsMarkFunction m := by
  classical
  exact ⟨⟨fun oL ↦ mark oL (basis ⊤), inferInstance⟩,
    ⟨fun o ↦ if o = ⊥ then 1 else 0, not_isMarkFunction_single_bot⟩⟩

end MarkHomomorphismAndRecurrence
end BurnsideRing
