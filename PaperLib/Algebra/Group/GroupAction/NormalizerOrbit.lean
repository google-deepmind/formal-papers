module

public import Mathlib.Algebra.Algebra.Subalgebra.Operations
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import TauCeti.Algebra.Group.NormalizerQuotient.Basic
public import TauCeti.Algebra.GroupAction.DiagonalOrbits
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Map
public import TauCeti.Algebra.GroupAction.OrbitRelQuotient.Normalizer

/-!
# Normalizer Fixed-Point Actions, Step-Wise Orbit Towers, and Marked Diagonal Orbits

Without assuming that a subgroup $H \le G$ is normal in $G$, the ambient group $G$ need not
preserve $X^H$ or $X / H$; the exact symmetry group preserving both is the normalizer $N_G(H)$,
descending to actions of the Weyl quotient $W_G(H) = N_G(H) / H$ (`Subgroup.normalizerQuotient H`).

1. **Normalizer and Weyl fixed-point actions**: invariance of `MulAction.fixedPoints H X` under
   `Subgroup.normalizer (H : Set G)` without `[H.Normal]`, descended `Subgroup.normalizerQuotient H`
   actions across sets, monoids, groups, additive monoids/groups, semirings, and rings, iterated
   invariant equivalences $(X^H)^{W_G(H)} \simeq X^{N_G(H)}$, and the `Perm (Fin 3)` witness.
2. **Step-wise orbit towers and normalizer orbit stabilizers**: canonical collapses
   $(X / H) / (K / H) \simeq X / K$ for $H \le K \le N_G(H)$ and
   $(X / H) / W_G(H) \simeq X / N_G(H)$ (building on upstream `Subgroup.orbitRelQuotientEquiv`),
   and the $n = h s$ stabilizer criterion.
3. **Marked diagonal orbits**: fiber characterization of `orbitRelQuotientStabilizerMap`, full
   sigma orbit equivalence over $Y / G$, and guarded finite `Nat.card` sum formulas.

## Main declarations

- `PaperLib.MulAction.smul_mem_fixedPoints_of_mem_normalizer`,
  `PaperLib.MulAction.fixedPointsNormalizerSubMul`,
  `PaperLib.MulAction.instMulActionNormalizerFixedPoints`,
  `PaperLib.MulAction.instMulActionNormalizerQuotientFixedPoints`,
  `PaperLib.MulAction.fixedPointsNormalizerQuotientEquiv`,
  `PaperLib.MulAction.fixedPointsNormalizerQuotientEquivOfNormal`,
  `PaperLib.MulAction.normalizerQuotient_smul_fixedPoints_eq_quotient_smul`.
- `PaperLib.FixedPoints.submonoidNormalizerQuotientMulEquiv`,
  `PaperLib.FixedPoints.subgroupNormalizerQuotientMulEquiv`,
  `PaperLib.FixedPoints.addSubmonoidNormalizerQuotientAddEquiv`,
  `PaperLib.FixedPoints.addSubgroupNormalizerQuotientAddEquiv`,
  `PaperLib.FixedPoints.subsemiringNormalizerQuotientRingEquiv`,
  `PaperLib.FixedPoints.subringNormalizerQuotientRingEquiv`, and the corresponding normalizer /
  Weyl `MulDistribMulAction`, `DistribMulAction`, and `MulSemiringAction` instances.
- `PaperLib.MulAction.permFinThreeSwapSubgroup`,
  `PaperLib.MulAction.not_normal_permFinThreeSwapSubgroup`,
  `PaperLib.MulAction.fixedPoints_permFinThreeSwapSubgroup_eq_singleton`,
  `PaperLib.MulAction.exists_permFinThree_smul_not_mem_fixedPoints`.
- `PaperLib.MulAction.orbitRelQuotientSubgroupOfEquiv`,
  `PaperLib.MulAction.orbitRelQuotientSubgroupQuotientMulAction`,
  `PaperLib.MulAction.orbitRelQuotientSubgroupQuotientEquiv`,
  `PaperLib.MulAction.orbitRelQuotientNormalizerQuotientEquiv`,
  `PaperLib.MulAction.normalizer_orbitRelQuotient_fixed_iff_exists_mul_stabilizer`.
- `PaperLib.MulAction.prodSndOrbitRelQuotientMap`,
  `PaperLib.MulAction.range_orbitRelQuotientStabilizerMap`,
  `PaperLib.MulAction.orbitRelQuotientProdSigmaEquiv`,
  `PaperLib.MulAction.orbitRelQuotientProdSigmaOutEquiv`,
  `PaperLib.MulAction.natCard_orbitRelQuotient_prod_eq_finsum`,
  `PaperLib.MulAction.natCard_orbitRelQuotient_prod_eq_sum`.

## References

- G. E. Bredon, *Introduction to Compact Transformation Groups*, Academic Press, New York, 1972,
  DOI `10.1016/s0079-8169(08)x6007-6`.
- T. tom Dieck, *Transformation Groups*, Walter de Gruyter, Berlin, 1987,
  DOI `10.1515/9783110858372`.
- D. J. S. Robinson, *A Course in the Theory of Groups*, Springer-Verlag, New York, 1982,
  DOI `10.1007/978-1-4684-0128-8`.
- S. Lang, *Algebra*, Springer-Verlag, New York, 2002, DOI `10.1007/978-1-4613-0041-0`.
-/

public section

namespace PaperLib

namespace MulAction

open _root_.MulAction
open Subgroup (normalizer normalizerQuotient normalizerQuotientMk)

section NormalizerFixedPoints
variable {G X : Type*} [Group G] [MulAction G X]

/-- Every element $n \in N_G(H)$ of the normalizer of a (not necessarily normal) subgroup $H \le G$
preserves the $H$-fixed point set $X^H$. -/
theorem smul_mem_fixedPoints_of_mem_normalizer {H : Subgroup G} {n : G}
    (hn : n ∈ normalizer (H : Set G)) {x : X} (hx : x ∈ fixedPoints H X) :
    n • x ∈ fixedPoints H X := by
  intro h
  have hconj : n⁻¹ * (h : G) * n ∈ H :=
    ((Subgroup.mem_normalizer_iff.mp hn) (n⁻¹ * (h : G) * n)).mpr (by simp [mul_assoc])
  have hfix : (⟨n⁻¹ * (h : G) * n, hconj⟩ : H) • x = x := hx _
  rw [Subgroup.smul_def] at hfix
  calc (h : G) • (n • x) = n • ((n⁻¹ * (h : G) * n) • x) := by simp [mul_assoc, mul_smul]
    _ = n • x := by rw [hfix]

/-- Two elements $g_1, g_2 \in G$ in the same left $H$-coset ($g_1^{-1} g_2 \in H$) act identically
on every $H$-fixed point $x \in X^H$. -/
theorem smul_eq_of_inv_mul_mem_of_mem_fixedPoints {H : Subgroup G} {g₁ g₂ : G}
    (hcoset : g₁⁻¹ * g₂ ∈ H) {x : X} (hx : x ∈ fixedPoints H X) : g₁ • x = g₂ • x := by
  have hfix : (⟨g₁⁻¹ * g₂, hcoset⟩ : H) • x = x := hx _
  rw [Subgroup.smul_def] at hfix
  calc g₁ • x = g₁ • ((g₁⁻¹ * g₂) • x) := by rw [hfix]
    _ = g₂ • x := by simp [← mul_smul]

/-- Coset well-definedness: normalizer elements $n_1, n_2 \in N_G(H)$ with $(n_1 : G)^{-1} (n_2 : G)
\in H$ act identically on every $x \in X^H$. -/
theorem normalizer_smul_eq_of_inv_mul_mem {H : Subgroup G}
    {n₁ n₂ : normalizer (H : Set G)} (hcoset : (n₁ : G)⁻¹ * (n₂ : G) ∈ H)
    {x : X} (hx : x ∈ fixedPoints H X) : (n₁ : G) • x = (n₂ : G) • x :=
  smul_eq_of_inv_mul_mem_of_mem_fixedPoints hcoset hx

variable (X) in
/-- The $H$-fixed subset $X^H$ bundled as a `SubMulAction` of $N_G(H)$ without `[H.Normal]`. -/
@[expose] def fixedPointsNormalizerSubMul (H : Subgroup G) :
    SubMulAction (normalizer (H : Set G)) X where
  carrier := fixedPoints H X
  smul_mem' n _ hx := smul_mem_fixedPoints_of_mem_normalizer n.property hx

/-- Membership in `fixedPointsNormalizerSubMul X H` agrees with membership in `fixedPoints H X`. -/
@[simp, grind =] lemma mem_fixedPointsNormalizerSubMul_iff {H : Subgroup G} {x : X} :
    x ∈ fixedPointsNormalizerSubMul X H ↔ x ∈ fixedPoints H X := Iff.rfl

/-- Coercing `fixedPointsNormalizerSubMul X H` to `Set X` gives `fixedPoints H X`. -/
@[simp] lemma coe_fixedPointsNormalizerSubMul (H : Subgroup G) :
    (fixedPointsNormalizerSubMul X H : Set X) = fixedPoints H X := by rfl

/-- Without assuming `[H.Normal]`, $N_G(H)$ acts on $X^H$ by restricting the $G$-action. -/
scoped instance instMulActionNormalizerFixedPoints {H : Subgroup G} :
    MulAction (normalizer (H : Set G)) (fixedPoints H X) :=
  inferInstanceAs <| MulAction (normalizer (H : Set G)) (fixedPointsNormalizerSubMul X H)

/-- Coercing the normalizer action `n • x` on `fixedPoints H X` to `X` gives `(n : G) • (x : X)`. -/
@[simp, grind =] lemma coe_normalizer_smul_fixedPoints {H : Subgroup G}
    (n : normalizer (H : Set G)) (x : fixedPoints H X) :
    ((n • x : fixedPoints H X) : X) = (n : G) • (x : X) := by rfl

/-- Explicit subtype formula for the normalizer action on `⟨x, hx⟩ : fixedPoints H X`. -/
@[simp] lemma mk_normalizer_smul_fixedPoints {H : Subgroup G} (n : normalizer (H : Set G))
    (x : X) (hx : x ∈ fixedPoints H X) :
    n • (⟨x, hx⟩ : fixedPoints H X) =
      ⟨(n : G) • x, smul_mem_fixedPoints_of_mem_normalizer n.property hx⟩ := by rfl

/-- The normalizer action on $X^H$ descends to the Weyl action of `Subgroup.normalizerQuotient H`
($W_G(H) = N_G(H) / H$) on $X^H$ without assuming `[H.Normal]`. -/
scoped instance instMulActionNormalizerQuotientFixedPoints {H : Subgroup G} :
    MulAction (normalizerQuotient H) (fixedPoints H X) :=
  ofEndHom <| Subgroup.normalizerQuotientLift H
    (toEndHom : normalizer (H : Set G) →* Function.End (fixedPoints H X))
    fun n hn ↦ by funext a; ext; exact a.property ⟨(n : G), hn⟩

/-- Acting on `fixedPoints H X` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_fixedPoints {H : Subgroup G}
    (n : normalizer (H : Set G)) (x : fixedPoints H X) :
    normalizerQuotientMk H n • x = n • x := by rfl

/-- Acting on `fixedPoints H X` by `(n : normalizerQuotient H)` agrees with acting by `n`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_fixedPoints {H : Subgroup G}
    (n : normalizer (H : Set G)) (x : fixedPoints H X) :
    ((n : normalizerQuotient H) • x : fixedPoints H X) = n • x := by rfl

/-- Coercing `(n : normalizerQuotient H) • x` to `X` yields `(n : G) • (x : X)`. -/
lemma coe_normalizerQuotient_smul_fixedPoints_val {H : Subgroup G}
    (n : normalizer (H : Set G)) (x : fixedPoints H X) :
    (((n : normalizerQuotient H) • x : fixedPoints H X) : X) = (n : G) • (x : X) := by rfl

/-- An $H$-fixed point $x \in X^H$ is fixed by $W_G(H)$ iff $(x : X) \in X^{N_G(H)}$. -/
@[grind =] theorem mem_fixedPoints_normalizerQuotient_iff {H : Subgroup G}
    (x : fixedPoints H X) :
    x ∈ fixedPoints (normalizerQuotient H) (fixedPoints H X) ↔
      (x : X) ∈ fixedPoints (normalizer (H : Set G)) X :=
  ⟨fun hx n ↦ congrArg Subtype.val (hx (normalizerQuotientMk H n)), fun hx q ↦ by
    obtain ⟨n, rfl⟩ := Subgroup.normalizerQuotientMk_surjective H q; exact Subtype.ext (hx n)⟩

/-- Any point of $X$ fixed by $N_G(H)$ is fixed by $H$ (since $H \le N_G(H)$). -/
theorem mem_fixedPoints_of_mem_fixedPoints_normalizer {H : Subgroup G} {x : X}
    (hx : x ∈ fixedPoints (normalizer (H : Set G)) X) : x ∈ fixedPoints H X :=
  fun h ↦ hx ⟨(h : G), H.le_normalizer h.property⟩

variable (X) in
/-- Canonical iterated fixed-point bijection $(X^H)^{W_G(H)} \xrightarrow{\sim} X^{N_G(H)}$. -/
@[expose] def fixedPointsNormalizerQuotientEquiv (H : Subgroup G) :
    fixedPoints (normalizerQuotient H) (fixedPoints H X) ≃
      fixedPoints (normalizer (H : Set G)) X where
  toFun x := ⟨(x.val : X), (mem_fixedPoints_normalizerQuotient_iff x.val).mp x.property⟩
  invFun x := ⟨⟨(x : X), mem_fixedPoints_of_mem_fixedPoints_normalizer x.property⟩,
    (mem_fixedPoints_normalizerQuotient_iff _).mpr x.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercing `fixedPointsNormalizerQuotientEquiv X H x` to `X` preserves the underlying point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerQuotientEquiv_apply {H : Subgroup G}
    (x : fixedPoints (normalizerQuotient H) (fixedPoints H X)) :
    (fixedPointsNormalizerQuotientEquiv X H x : X) = (x.val : X) := by rfl

/-- Coercing `(fixedPointsNormalizerQuotientEquiv X H).symm x` to `X` preserves the point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerQuotientEquiv_symm_apply {H : Subgroup G}
    (x : fixedPoints (normalizer (H : Set G)) X) :
    (((fixedPointsNormalizerQuotientEquiv X H).symm x :
      fixedPoints (normalizerQuotient H) (fixedPoints H X)).val : X) = (x : X) := by rfl

variable (X) in
/-- When $H \trianglelefteq G$ is normal, $X^{N_G(H)}$ is canonically bijective to $X^G$. -/
@[expose] def fixedPointsNormalizerEquivOfNormal (H : Subgroup G) [H.Normal] :
    fixedPoints (normalizer (H : Set G)) X ≃ fixedPoints G X where
  toFun x := ⟨(x : X), fun g ↦ x.property ⟨g, by simp [H.normalizer_eq_top]⟩⟩
  invFun x := ⟨(x : X), fun n ↦ x.property (n : G)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Coercing `fixedPointsNormalizerEquivOfNormal X H x` to `X` preserves the underlying point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerEquivOfNormal_apply {H : Subgroup G} [H.Normal]
    (x : fixedPoints (normalizer (H : Set G)) X) :
    (fixedPointsNormalizerEquivOfNormal X H x : X) = (x : X) := by rfl

/-- Coercing `(fixedPointsNormalizerEquivOfNormal X H).symm x` to `X` preserves the point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerEquivOfNormal_symm_apply {H : Subgroup G} [H.Normal]
    (x : fixedPoints G X) :
    ((fixedPointsNormalizerEquivOfNormal X H).symm x : X) = (x : X) := by rfl

variable (X) in
/-- When $H \trianglelefteq G$ is normal, $(X^H)^{W_G(H)}$ is canonically bijective to $X^G$. -/
@[expose] def fixedPointsNormalizerQuotientEquivOfNormal (H : Subgroup G) [H.Normal] :
    fixedPoints (normalizerQuotient H) (fixedPoints H X) ≃ fixedPoints G X :=
  (fixedPointsNormalizerQuotientEquiv X H).trans (fixedPointsNormalizerEquivOfNormal X H)

/-- Coercing `fixedPointsNormalizerQuotientEquivOfNormal X H x` to `X` preserves the point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerQuotientEquivOfNormal_apply {H : Subgroup G}
    [H.Normal] (x : fixedPoints (normalizerQuotient H) (fixedPoints H X)) :
    (fixedPointsNormalizerQuotientEquivOfNormal X H x : X) = (x.val : X) := by rfl

/-- Coercing `(fixedPointsNormalizerQuotientEquivOfNormal X H).symm x` to `X` preserves the
point. -/
@[simp, grind =] lemma coe_fixedPointsNormalizerQuotientEquivOfNormal_symm_apply {H : Subgroup G}
    [H.Normal] (x : fixedPoints G X) :
    (((fixedPointsNormalizerQuotientEquivOfNormal X H).symm x :
      fixedPoints (normalizerQuotient H) (fixedPoints H X)).val : X) = (x : X) := by rfl

/-- When `[H.Normal]`, the Weyl action of `Subgroup.normalizerQuotient H` on `fixedPoints H X`
intertwines Mathlib's `G ⧸ H` action along `Subgroup.normalizerQuotientEquivQuotientOfNormal H`. -/
@[simp] theorem normalizerQuotient_smul_fixedPoints_eq_quotient_smul (H : Subgroup G) [H.Normal]
    (w : normalizerQuotient H) (x : fixedPoints H X) :
    w • x = Subgroup.normalizerQuotientEquivQuotientOfNormal H w • x := by
  obtain ⟨n, rfl⟩ := Subgroup.normalizerQuotientMk_surjective H w
  rw [Subgroup.normalizerQuotientEquivQuotientOfNormal_mk]; rfl

/-- Mathlib's `G ⧸ H` action on `fixedPoints H X` agrees with pulling back the Weyl action along
`(Subgroup.normalizerQuotientEquivQuotientOfNormal H).symm`. -/
theorem quotient_smul_fixedPoints_eq_normalizerQuotient_smul (H : Subgroup G) [H.Normal]
    (q : G ⧸ H) (x : fixedPoints H X) :
    (Subgroup.normalizerQuotientEquivQuotientOfNormal H).symm q • x = q • x := by
  induction q using QuotientGroup.induction_on with | H g =>
  change (Subgroup.normalizerQuotientEquivQuotientOfNormal H).symm (QuotientGroup.mk' H g) • x =
    (g : G ⧸ H) • x
  rw [Subgroup.normalizerQuotientEquivQuotientOfNormal_symm_mk]; rfl

end NormalizerFixedPoints
end MulAction

namespace FixedPoints

open _root_.FixedPoints (addSubgroup addSubmonoid submonoid subgroup subring subsemiring)
open _root_.MulAction (fixedPoints)
open PaperLib.MulAction (fixedPointsNormalizerQuotientEquiv
  fixedPointsNormalizerQuotientEquivOfNormal)
open scoped PaperLib.MulAction
open Subgroup (normalizer normalizerQuotient normalizerQuotientMk)

section Monoid
variable {G A : Type*} [Group G] [Monoid A] [MulDistribMulAction G A]

/-- The normalizer $N_G(H)$ acts multiplicatively-distributively on the fixed submonoid $A^H$. -/
scoped instance instMulDistribMulActionNormalizerSubmonoid {H : Subgroup G} :
    MulDistribMulAction (normalizer (H : Set G)) (submonoid H A) where
  __ := (inferInstance : MulAction (normalizer (H : Set G)) (fixedPoints H A))
  smul_mul n a b := Subtype.ext (smul_mul' (n : G) (a : A) (b : A))
  smul_one n := Subtype.ext (smul_one (n : G))

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts multiplicatively-distributively on $A^H$. -/
scoped instance instMulDistribMulActionNormalizerQuotientSubmonoid {H : Subgroup G} :
    MulDistribMulAction (normalizerQuotient H) (submonoid H A) where
  __ := (inferInstance : MulAction (normalizerQuotient H) (fixedPoints H A))
  smul_mul q a b := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_mul' (n : G) (a : A) (b : A))
  smul_one q := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_one (n : G))

/-- Coercing the normalizer action `n • a` on `submonoid H A` to `A` yields `(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizer_smul_submonoid {H : Subgroup G} (n : normalizer (H : Set G))
    (a : submonoid H A) : ((n • a : submonoid H A) : A) = (n : G) • (a : A) := by rfl

/-- Acting on `submonoid H A` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_submonoid {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : submonoid H A) :
    normalizerQuotientMk H n • a = n • a := by rfl

/-- Coercing `(n : normalizerQuotient H) • a` on `submonoid H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_submonoid {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : submonoid H A) :
    (((n : normalizerQuotient H) • a : submonoid H A) : A) = (n : G) • (a : A) := by rfl

variable (A) in
/-- Iterated multiplicative-invariant equivalence $(A^H)^{W_G(H)} \simeq* A^{N_G(H)}$. -/
def submonoidNormalizerQuotientMulEquiv (H : Subgroup G) :
    submonoid (normalizerQuotient H) (submonoid H A) ≃* submonoid (normalizer (H : Set G)) A where
  __ := fixedPointsNormalizerQuotientEquiv A H
  map_mul' _ _ := rfl

/-- Coercing `submonoidNormalizerQuotientMulEquiv A H x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_submonoidNormalizerQuotientMulEquiv_apply {H : Subgroup G}
    (x : submonoid (normalizerQuotient H) (submonoid H A)) :
    (submonoidNormalizerQuotientMulEquiv A H x : A) = (x.val : A) := by rfl

/-- Coercing `(submonoidNormalizerQuotientMulEquiv A H).symm x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_submonoidNormalizerQuotientMulEquiv_symm_apply {H : Subgroup G}
    (x : submonoid (normalizer (H : Set G)) A) :
    (((submonoidNormalizerQuotientMulEquiv A H).symm x :
      submonoid (normalizerQuotient H) (submonoid H A)).val : A) = (x : A) := by rfl
end Monoid

section SubgroupCarrier
variable {G A : Type*} [Group G] [Group A] [MulDistribMulAction G A]

/-- The normalizer $N_G(H)$ acts by group automorphisms on the fixed subgroup $A^H$. -/
scoped instance instMulDistribMulActionNormalizerSubgroup {H : Subgroup G} :
    MulDistribMulAction (normalizer (H : Set G)) (subgroup H A) :=
  inferInstanceAs <| MulDistribMulAction (normalizer (H : Set G)) (submonoid H A)

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts by group automorphisms on the fixed subgroup $A^H$. -/
scoped instance instMulDistribMulActionNormalizerQuotientSubgroup {H : Subgroup G} :
    MulDistribMulAction (normalizerQuotient H) (subgroup H A) :=
  inferInstanceAs <| MulDistribMulAction (normalizerQuotient H) (submonoid H A)

/-- Coercing the normalizer action `n • a` on `subgroup H A` to `A` yields `(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizer_smul_subgroup {H : Subgroup G} (n : normalizer (H : Set G))
    (a : subgroup H A) : ((n • a : subgroup H A) : A) = (n : G) • (a : A) := by rfl

/-- Acting on `subgroup H A` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_subgroup {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : subgroup H A) :
    normalizerQuotientMk H n • a = n • a := by rfl

/-- Coercing `(n : normalizerQuotient H) • a` on `subgroup H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_subgroup {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : subgroup H A) :
    (((n : normalizerQuotient H) • a : subgroup H A) : A) = (n : G) • (a : A) := by rfl

variable (A) in
/-- Iterated group-invariant isomorphism $(A^H)^{W_G(H)} \simeq* A^{N_G(H)}$ on fixed subgroups. -/
def subgroupNormalizerQuotientMulEquiv (H : Subgroup G) :
    subgroup (normalizerQuotient H) (subgroup H A) ≃* subgroup (normalizer (H : Set G)) A :=
  submonoidNormalizerQuotientMulEquiv A H

/-- Coercing `subgroupNormalizerQuotientMulEquiv A H x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_subgroupNormalizerQuotientMulEquiv_apply {H : Subgroup G}
    (x : subgroup (normalizerQuotient H) (subgroup H A)) :
    (subgroupNormalizerQuotientMulEquiv A H x : A) = (x.val : A) := by rfl

/-- Coercing `(subgroupNormalizerQuotientMulEquiv A H).symm x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_subgroupNormalizerQuotientMulEquiv_symm_apply {H : Subgroup G}
    (x : subgroup (normalizer (H : Set G)) A) :
    (((subgroupNormalizerQuotientMulEquiv A H).symm x :
      subgroup (normalizerQuotient H) (subgroup H A)).val : A) = (x : A) := by rfl
end SubgroupCarrier

section AddMonoid
variable {G A : Type*} [Group G] [AddMonoid A] [DistribMulAction G A]

/-- The normalizer $N_G(H)$ acts distributively on the fixed additive submonoid $A^H$. -/
scoped instance instDistribMulActionNormalizerAddSubmonoid {H : Subgroup G} :
    DistribMulAction (normalizer (H : Set G)) (addSubmonoid H A) where
  __ := (inferInstance : MulAction (normalizer (H : Set G)) (fixedPoints H A))
  smul_zero n := Subtype.ext (smul_zero (n : G))
  smul_add n a b := Subtype.ext (smul_add (n : G) (a : A) (b : A))

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts distributively on $A^H$. -/
scoped instance instDistribMulActionNormalizerQuotientAddSubmonoid {H : Subgroup G} :
    DistribMulAction (normalizerQuotient H) (addSubmonoid H A) where
  __ := (inferInstance : MulAction (normalizerQuotient H) (fixedPoints H A))
  smul_zero q := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_zero (n : G))
  smul_add q a b := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_add (n : G) (a : A) (b : A))

/-- Coercing the normalizer action `n • a` on `addSubmonoid H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizer_smul_addSubmonoid {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : addSubmonoid H A) :
    ((n • a : addSubmonoid H A) : A) = (n : G) • (a : A) := by rfl

/-- Acting on `addSubmonoid H A` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_addSubmonoid {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : addSubmonoid H A) :
    normalizerQuotientMk H n • a = n • a := by rfl

/-- Coercing `(n : normalizerQuotient H) • a` on `addSubmonoid H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_addSubmonoid {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : addSubmonoid H A) :
    (((n : normalizerQuotient H) • a : addSubmonoid H A) : A) = (n : G) • (a : A) := by rfl

variable (A) in
/-- Iterated additive-invariant isomorphism $(A^H)^{W_G(H)} \simeq+ A^{N_G(H)}$. -/
@[expose] def addSubmonoidNormalizerQuotientAddEquiv (H : Subgroup G) :
    addSubmonoid (normalizerQuotient H) (addSubmonoid H A) ≃+
      addSubmonoid (normalizer (H : Set G)) A where
  __ := fixedPointsNormalizerQuotientEquiv A H
  map_add' _ _ := rfl

/-- Coercing `addSubmonoidNormalizerQuotientAddEquiv A H x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_addSubmonoidNormalizerQuotientAddEquiv_apply {H : Subgroup G}
    (x : addSubmonoid (normalizerQuotient H) (addSubmonoid H A)) :
    (addSubmonoidNormalizerQuotientAddEquiv A H x : A) = (x.val : A) := by rfl

/-- Coercing `(addSubmonoidNormalizerQuotientAddEquiv A H).symm x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_addSubmonoidNormalizerQuotientAddEquiv_symm_apply {H : Subgroup G}
    (x : addSubmonoid (normalizer (H : Set G)) A) :
    (((addSubmonoidNormalizerQuotientAddEquiv A H).symm x :
      addSubmonoid (normalizerQuotient H) (addSubmonoid H A)).val : A) = (x : A) := by rfl
end AddMonoid

section AddGroup
variable {G A : Type*} [Group G] [AddGroup A] [DistribMulAction G A]

/-- The normalizer $N_G(H)$ acts distributively on the fixed additive subgroup $A^H$. -/
scoped instance instDistribMulActionNormalizerAddSubgroup {H : Subgroup G} :
    DistribMulAction (normalizer (H : Set G)) (addSubgroup H A) :=
  inferInstanceAs <| DistribMulAction (normalizer (H : Set G)) (addSubmonoid H A)

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts distributively on $A^H$. -/
scoped instance instDistribMulActionNormalizerQuotientAddSubgroup {H : Subgroup G} :
    DistribMulAction (normalizerQuotient H) (addSubgroup H A) :=
  inferInstanceAs <| DistribMulAction (normalizerQuotient H) (addSubmonoid H A)

/-- Coercing the normalizer action `n • a` on `addSubgroup H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizer_smul_addSubgroup {H : Subgroup G} (n : normalizer (H : Set G))
    (a : addSubgroup H A) : ((n • a : addSubgroup H A) : A) = (n : G) • (a : A) := by rfl

/-- Acting on `addSubgroup H A` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_addSubgroup {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : addSubgroup H A) :
    normalizerQuotientMk H n • a = n • a := by rfl

/-- Coercing `(n : normalizerQuotient H) • a` on `addSubgroup H A` to `A` yields
`(n : G) • (a : A)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_addSubgroup {H : Subgroup G}
    (n : normalizer (H : Set G)) (a : addSubgroup H A) :
    (((n : normalizerQuotient H) • a : addSubgroup H A) : A) = (n : G) • (a : A) := by rfl

variable (A) in
/-- Iterated additive-group invariant isomorphism $(A^H)^{W_G(H)} \simeq+ A^{N_G(H)}$. -/
def addSubgroupNormalizerQuotientAddEquiv (H : Subgroup G) :
    addSubgroup (normalizerQuotient H) (addSubgroup H A) ≃+
      addSubgroup (normalizer (H : Set G)) A :=
  addSubmonoidNormalizerQuotientAddEquiv A H

/-- Coercing `addSubgroupNormalizerQuotientAddEquiv A H x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_addSubgroupNormalizerQuotientAddEquiv_apply {H : Subgroup G}
    (x : addSubgroup (normalizerQuotient H) (addSubgroup H A)) :
    (addSubgroupNormalizerQuotientAddEquiv A H x : A) = (x.val : A) := by rfl

/-- Coercing `(addSubgroupNormalizerQuotientAddEquiv A H).symm x` to `A` preserves the element. -/
@[simp, grind =] lemma coe_addSubgroupNormalizerQuotientAddEquiv_symm_apply {H : Subgroup G}
    (x : addSubgroup (normalizer (H : Set G)) A) :
    (((addSubgroupNormalizerQuotientAddEquiv A H).symm x :
      addSubgroup (normalizerQuotient H) (addSubgroup H A)).val : A) = (x : A) := by rfl
end AddGroup

section Semiring
variable {G B : Type*} [Group G] [Semiring B] [MulSemiringAction G B]

/-- Membership in `FixedPoints.subsemiring S M` characterizes elements fixed by every `m : M`. -/
@[grind =] lemma mem_subsemiring_iff {M S : Type*} [Monoid M] [Semiring S]
    [MulSemiringAction M S] {x : S} : x ∈ subsemiring S M ↔ ∀ m : M, m • x = x := Iff.rfl

/-- The normalizer $N_G(H)$ acts by semiring automorphisms on the fixed subsemiring $B^H$. -/
scoped instance instMulSemiringActionNormalizerSubsemiring {H : Subgroup G} :
    MulSemiringAction (normalizer (H : Set G)) (subsemiring B H) where
  __ := (inferInstance : DistribMulAction (normalizer (H : Set G)) (addSubmonoid H B))
  smul_one n := Subtype.ext (smul_one (n : G))
  smul_mul n a b := Subtype.ext (smul_mul' (n : G) (a : B) (b : B))

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts by semiring automorphisms on $B^H$. -/
scoped instance instMulSemiringActionNormalizerQuotientSubsemiring {H : Subgroup G} :
    MulSemiringAction (normalizerQuotient H) (subsemiring B H) where
  __ := (inferInstance : DistribMulAction (normalizerQuotient H) (addSubmonoid H B))
  smul_one q := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_one (n : G))
  smul_mul q a b := Quotient.inductionOn q fun n ↦ Subtype.ext (smul_mul' (n : G) (a : B) (b : B))

/-- Coercing the normalizer action `n • b` on `subsemiring B H` to `B` yields
`(n : G) • (b : B)`. -/
@[simp, grind =] lemma coe_normalizer_smul_subsemiring {H : Subgroup G} (n : normalizer (H : Set G))
    (b : subsemiring B H) : ((n • b : subsemiring B H) : B) = (n : G) • (b : B) := by rfl

/-- Acting on `subsemiring B H` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_subsemiring {H : Subgroup G}
    (n : normalizer (H : Set G)) (b : subsemiring B H) :
    normalizerQuotientMk H n • b = n • b := by rfl

/-- Coercing `(n : normalizerQuotient H) • b` on `subsemiring B H` to `B` yields
`(n : G) • (b : B)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_subsemiring {H : Subgroup G}
    (n : normalizer (H : Set G)) (b : subsemiring B H) :
    (((n : normalizerQuotient H) • b : subsemiring B H) : B) = (n : G) • (b : B) := by rfl

variable (B) in
/-- Iterated fixed-subsemiring isomorphism $(B^H)^{W_G(H)} \simeq+* B^{N_G(H)}$. -/
def subsemiringNormalizerQuotientRingEquiv (H : Subgroup G) :
    subsemiring (subsemiring B H) (normalizerQuotient H) ≃+*
      subsemiring B (normalizer (H : Set G)) where
  __ := addSubmonoidNormalizerQuotientAddEquiv B H
  map_mul' _ _ := rfl

/-- Coercing `subsemiringNormalizerQuotientRingEquiv B H x` to `B` preserves the element. -/
@[simp, grind =] lemma coe_subsemiringNormalizerQuotientRingEquiv_apply {H : Subgroup G}
    (x : subsemiring (subsemiring B H) (normalizerQuotient H)) :
    (subsemiringNormalizerQuotientRingEquiv B H x : B) = (x.val : B) := by rfl

/-- Coercing `(subsemiringNormalizerQuotientRingEquiv B H).symm x` to `B` preserves the element. -/
@[simp, grind =] lemma coe_subsemiringNormalizerQuotientRingEquiv_symm_apply {H : Subgroup G}
    (x : subsemiring B (normalizer (H : Set G))) :
    (((subsemiringNormalizerQuotientRingEquiv B H).symm x :
      subsemiring (subsemiring B H) (normalizerQuotient H)).val : B) = (x : B) := by rfl

variable (B) in
/-- When $H \trianglelefteq G$ is normal, $(B^H)^{W_G(H)} \simeq+* B^G$ as semirings. -/
def subsemiringNormalizerQuotientRingEquivOfNormal (H : Subgroup G) [H.Normal] :
    subsemiring (subsemiring B H) (normalizerQuotient H) ≃+* subsemiring B G where
  __ := fixedPointsNormalizerQuotientEquivOfNormal B H
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-- Coercing `subsemiringNormalizerQuotientRingEquivOfNormal B H x` to `B` preserves the
element. -/
@[simp] lemma coe_subsemiringNormalizerQuotientRingEquivOfNormal_apply {H : Subgroup G} [H.Normal]
    (x : subsemiring (subsemiring B H) (normalizerQuotient H)) :
    (subsemiringNormalizerQuotientRingEquivOfNormal B H x : B) = (x.val : B) := by rfl
end Semiring

section Ring
variable {G B : Type*} [Group G] [Ring B] [MulSemiringAction G B]

/-- Membership in `FixedPoints.subring R M` characterizes elements fixed by every `m : M`. -/
@[grind =] lemma mem_subring_iff {M R : Type*} [Monoid M] [Ring R] [MulSemiringAction M R]
    {x : R} : x ∈ subring R M ↔ ∀ m : M, m • x = x := Iff.rfl

/-- The normalizer $N_G(H)$ acts by ring automorphisms on the fixed subring $B^H$. -/
scoped instance instMulSemiringActionNormalizerSubring {H : Subgroup G} :
    MulSemiringAction (normalizer (H : Set G)) (subring B H) :=
  inferInstanceAs <| MulSemiringAction (normalizer (H : Set G)) (subsemiring B H)

/-- The Weyl group $W_G(H) = N_G(H) / H$ acts by ring automorphisms on the fixed subring $B^H$. -/
scoped instance instMulSemiringActionNormalizerQuotientSubring {H : Subgroup G} :
    MulSemiringAction (normalizerQuotient H) (subring B H) :=
  inferInstanceAs <| MulSemiringAction (normalizerQuotient H) (subsemiring B H)

/-- Coercing the normalizer action `n • b` on `subring B H` to `B` yields `(n : G) • (b : B)`. -/
@[simp, grind =] lemma coe_normalizer_smul_subring {H : Subgroup G} (n : normalizer (H : Set G))
    (b : subring B H) : ((n • b : subring B H) : B) = (n : G) • (b : B) := by rfl

/-- Acting on `subring B H` by `normalizerQuotientMk H n` agrees with acting by `n`. -/
@[grind =] lemma normalizerQuotientMk_smul_subring {H : Subgroup G}
    (n : normalizer (H : Set G)) (b : subring B H) :
    normalizerQuotientMk H n • b = n • b := by rfl

/-- Coercing `(n : normalizerQuotient H) • b` on `subring B H` to `B` yields
`(n : G) • (b : B)`. -/
@[simp, grind =] lemma coe_normalizerQuotient_smul_subring {H : Subgroup G}
    (n : normalizer (H : Set G)) (b : subring B H) :
    (((n : normalizerQuotient H) • b : subring B H) : B) = (n : G) • (b : B) := by rfl

variable (B) in
/-- Iterated fixed-subring isomorphism $(B^H)^{W_G(H)} \simeq+* B^{N_G(H)}$. -/
def subringNormalizerQuotientRingEquiv (H : Subgroup G) :
    subring (subring B H) (normalizerQuotient H) ≃+* subring B (normalizer (H : Set G)) :=
  subsemiringNormalizerQuotientRingEquiv B H

/-- Coercing `subringNormalizerQuotientRingEquiv B H x` to `B` preserves the element. -/
@[simp, grind =] lemma coe_subringNormalizerQuotientRingEquiv_apply {H : Subgroup G}
    (x : subring (subring B H) (normalizerQuotient H)) :
    (subringNormalizerQuotientRingEquiv B H x : B) = (x.val : B) := by rfl

/-- Coercing `(subringNormalizerQuotientRingEquiv B H).symm x` to `B` preserves the element. -/
@[simp, grind =] lemma coe_subringNormalizerQuotientRingEquiv_symm_apply {H : Subgroup G}
    (x : subring B (normalizer (H : Set G))) :
    (((subringNormalizerQuotientRingEquiv B H).symm x :
      subring (subring B H) (normalizerQuotient H)).val : B) = (x : B) := by rfl

variable (B) in
/-- When $H \trianglelefteq G$ is normal, $(B^H)^{W_G(H)} \simeq+* B^G$ as rings. -/
def subringNormalizerQuotientRingEquivOfNormal (H : Subgroup G) [H.Normal] :
    subring (subring B H) (normalizerQuotient H) ≃+* subring B G :=
  subsemiringNormalizerQuotientRingEquivOfNormal B H

/-- Coercing `subringNormalizerQuotientRingEquivOfNormal B H x` to `B` preserves the element. -/
@[simp] lemma coe_subringNormalizerQuotientRingEquivOfNormal_apply {H : Subgroup G} [H.Normal]
    (x : subring (subring B H) (normalizerQuotient H)) :
    (subringNormalizerQuotientRingEquivOfNormal B H x : B) = (x.val : B) := by rfl
end Ring

end FixedPoints

namespace MulAction

open _root_.MulAction
open Subgroup (normalizer normalizerQuotient normalizerQuotientMk)

section PermFinThreeWitness

/-- The non-normal 2-element transposition subgroup $\langle (0\;1) \rangle \le \mathrm{Sym}(3)$
inside `Equiv.Perm (Fin 3)`. -/
def permFinThreeSwapSubgroup : Subgroup (Equiv.Perm (Fin 3)) where
  carrier := {g | g = 1 ∨ g = Equiv.swap 0 1}
  mul_mem' {a b} ha hb := by rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> decide
  one_mem' := Or.inl rfl
  inv_mem' {a} ha := by rcases ha with rfl | rfl <;> decide

/-- Definitional carrier of `permFinThreeSwapSubgroup`. -/
lemma permFinThreeSwapSubgroup_def :
    (permFinThreeSwapSubgroup : Set (Equiv.Perm (Fin 3))) =
      {g | g = 1 ∨ g = Equiv.swap 0 1} := by rfl

/-- Membership characterization for `permFinThreeSwapSubgroup`. -/
@[simp, grind =]
lemma mem_permFinThreeSwapSubgroup_iff (g : Equiv.Perm (Fin 3)) :
    g ∈ permFinThreeSwapSubgroup ↔ g = 1 ∨ g = Equiv.swap 0 1 := Iff.rfl

/-- The point $2 \in \{0, 1, 2\}$ is fixed by $H = \langle (0\;1) \rangle \le \mathrm{Sym}(3)$. -/
theorem two_mem_fixedPoints_permFinThreeSwapSubgroup :
    (2 : Fin 3) ∈ fixedPoints permFinThreeSwapSubgroup (Fin 3) := by
  rintro ⟨g, hg⟩
  rcases (mem_permFinThreeSwapSubgroup_iff _).mp hg with rfl | rfl
  · rfl
  · change Equiv.swap (0 : Fin 3) 1 2 = 2; decide

/-- The fixed-point set $(\mathrm{Fin}\;3)^H$ is nonempty (on `[Nontrivial]` `Fin 3`). -/
theorem fixedPoints_permFinThreeSwapSubgroup_nonempty :
    (fixedPoints permFinThreeSwapSubgroup (Fin 3)).Nonempty :=
  ⟨2, two_mem_fixedPoints_permFinThreeSwapSubgroup⟩

/-- On $X = \mathrm{Fin}\;3$ under $G = \mathrm{Sym}(3)$ with $H = \langle (0\;1) \rangle$, the
exact fixed-point subset is $X^H = \{2\}$. -/
theorem fixedPoints_permFinThreeSwapSubgroup_eq_singleton :
    fixedPoints permFinThreeSwapSubgroup (Fin 3) = {(2 : Fin 3)} := by
  ext x; rw [Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, fun hx ↦ hx ▸ two_mem_fixedPoints_permFinThreeSwapSubgroup⟩
  have hswap : Equiv.swap (0 : Fin 3) 1 ∈ permFinThreeSwapSubgroup :=
    (mem_permFinThreeSwapSubgroup_iff _).mpr (Or.inr rfl)
  have hfix : (⟨Equiv.swap 0 1, hswap⟩ : permFinThreeSwapSubgroup) • x = x := hx _
  change Equiv.swap (0 : Fin 3) 1 x = x at hfix
  fin_cases x <;> revert hfix <;> decide

/-- The subgroup $H = \langle (0\;1) \rangle \le \mathrm{Sym}(3)$ is not normal. -/
theorem not_normal_permFinThreeSwapSubgroup : ¬ permFinThreeSwapSubgroup.Normal := by
  intro hN
  have hswap : Equiv.swap (0 : Fin 3) 1 ∈ permFinThreeSwapSubgroup :=
    (mem_permFinThreeSwapSubgroup_iff _).mpr (Or.inr rfl)
  have hconj := hN.conj_mem _ hswap (Equiv.swap 1 2)
  have hfix : (⟨_, hconj⟩ : permFinThreeSwapSubgroup) • (2 : Fin 3) = 2 :=
    two_mem_fixedPoints_permFinThreeSwapSubgroup _
  change (Equiv.swap (1 : Fin 3) 2 * Equiv.swap 0 1 * (Equiv.swap 1 2)⁻¹ :
    Equiv.Perm (Fin 3)) 2 = 2 at hfix
  revert hfix; decide

/-- Every element of the normalizer $N_{\mathrm{Sym}(3)}(H)$ preserves $X^H = \{2\}$. -/
theorem normalizer_preserves_fixedPoints_permFinThreeSwapSubgroup
    (n : normalizer (permFinThreeSwapSubgroup : Set (Equiv.Perm (Fin 3))))
    {x : Fin 3} (hx : x ∈ fixedPoints permFinThreeSwapSubgroup (Fin 3)) :
    (n : Equiv.Perm (Fin 3)) • x ∈ fixedPoints permFinThreeSwapSubgroup (Fin 3) :=
  smul_mem_fixedPoints_of_mem_normalizer n.property hx

/-- Ambient non-invariance witness: on `Equiv.Perm (Fin 3)` acting on `[Nontrivial]` `Fin 3`,
there exist $g \in \mathrm{Sym}(3)$ and $x \in X^H$ such that $g \cdot x \notin X^H$. -/
theorem exists_permFinThree_smul_not_mem_fixedPoints :
    ∃ (g : Equiv.Perm (Fin 3)) (x : Fin 3),
      x ∈ fixedPoints permFinThreeSwapSubgroup (Fin 3) ∧
        g • x ∉ fixedPoints permFinThreeSwapSubgroup (Fin 3) := by
  refine ⟨Equiv.swap 0 1 * Equiv.swap 1 2, 2, two_mem_fixedPoints_permFinThreeSwapSubgroup, ?_⟩
  rw [fixedPoints_permFinThreeSwapSubgroup_eq_singleton, Set.mem_singleton_iff]
  change (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 ≠ 2; decide

end PermFinThreeWitness

section OrbitTowers
variable {G X : Type*} [Group G] [MulAction G X]

/-- For any subgroup inclusion $H \le K \le G$, the orbit space of $X$ under `H.subgroupOf K`
(acting via $K$) is canonically equivalent to $X / H$ via the identity on representatives. -/
def orbitRelQuotientSubgroupOfEquiv {H K : Subgroup G} (hHK : H ≤ K) :
    orbitRel.Quotient (H.subgroupOf K) X ≃ orbitRel.Quotient H X where
  toFun := Quotient.map' id fun _ _ h ↦ by rwa [orbitRel_subgroupOf, inf_eq_left.mpr hHK] at h
  invFun := Quotient.map' id fun _ _ h ↦ by rwa [orbitRel_subgroupOf, inf_eq_left.mpr hHK]
  left_inv q := Quotient.inductionOn q fun _ ↦ rfl
  right_inv q := Quotient.inductionOn q fun _ ↦ rfl

/-- Forward evaluation of `orbitRelQuotientSubgroupOfEquiv hHK` on an orbit class. -/
@[simp, grind =] theorem orbitRelQuotientSubgroupOfEquiv_mk {H K : Subgroup G} (hHK : H ≤ K)
    (x : X) :
    orbitRelQuotientSubgroupOfEquiv hHK
        (Quotient.mk'' x : orbitRel.Quotient (H.subgroupOf K) X) =
      (Quotient.mk'' x : orbitRel.Quotient H X) := by rfl

/-- Inverse evaluation of `orbitRelQuotientSubgroupOfEquiv hHK` on an orbit class. -/
@[simp, grind =] theorem orbitRelQuotientSubgroupOfEquiv_symm_mk {H K : Subgroup G} (hHK : H ≤ K)
    (x : X) :
    (orbitRelQuotientSubgroupOfEquiv hHK).symm (Quotient.mk'' x : orbitRel.Quotient H X) =
      (Quotient.mk'' x : orbitRel.Quotient (H.subgroupOf K) X) := by rfl

/-- Whenever $H \le K \le G$ and $K \le N_G(H)$, `H.subgroupOf K` is normal in $K$ (by
`Subgroup.normal_subgroupOf_of_le_normalizer hKN`), inducing the action of $K \mathbin{\!/\!} H$ on
$X / H$ by $(k H) \cdot [x]_H = [k \cdot x]_H$. -/
@[implicit_reducible]
def orbitRelQuotientSubgroupQuotientMulAction {H K : Subgroup G}
    (hHK : H ≤ K) (hKN : K ≤ normalizer (H : Set G)) :
    @MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X)
      (@QuotientGroup.Quotient.group _ _ (H.subgroupOf K)
        (Subgroup.normal_subgroupOf_of_le_normalizer hKN)).toMonoid :=
  let hN : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  @Function.Injective.mulAction _ _ (orbitRel.Quotient H X)
    (@QuotientGroup.Quotient.group _ _ (H.subgroupOf K) hN).toMonoid
    (@orbitRel.Quotient.instMulActionQuotientGroup K X _ (H.subgroupOf K) _ hN)
    ⟨fun q a ↦ orbitRelQuotientSubgroupOfEquiv hHK
      (@SMul.smul _ _ (@orbitRel.Quotient.instSMulQuotientGroup K X _ (H.subgroupOf K) _ hN)
        q ((orbitRelQuotientSubgroupOfEquiv hHK).symm a))⟩
    (orbitRelQuotientSubgroupOfEquiv (X := X) hHK).symm
    (orbitRelQuotientSubgroupOfEquiv (X := X) hHK).symm.injective
    fun q a ↦ (orbitRelQuotientSubgroupOfEquiv hHK).symm_apply_apply
      (@SMul.smul _ _ (@orbitRel.Quotient.instSMulQuotientGroup K X _ (H.subgroupOf K) _ hN)
        q ((orbitRelQuotientSubgroupOfEquiv hHK).symm a))

/-- Action of a coset `(k : K ⧸ H.subgroupOf K)` on `[x]_H` under
`orbitRelQuotientSubgroupQuotientMulAction`. -/
@[simp] theorem orbitRelQuotientSubgroupQuotientMulAction_mk_smul_mk {H K : Subgroup G}
    (hHK : H ≤ K) (hKN : K ≤ normalizer (H : Set G)) (k : K) (x : X) :
    let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
    let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
      orbitRelQuotientSubgroupQuotientMulAction hHK hKN
    (k : K ⧸ H.subgroupOf K) • (Quotient.mk'' x : orbitRel.Quotient H X) =
      Quotient.mk'' ((k : G) • x) := by
  let hN : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
    orbitRelQuotientSubgroupQuotientMulAction hHK hKN
  apply (orbitRelQuotientSubgroupOfEquiv (X := X) hHK).symm.injective
  change (orbitRelQuotientSubgroupOfEquiv hHK).symm
      (orbitRelQuotientSubgroupOfEquiv hHK
        (@SMul.smul _ _ (@orbitRel.Quotient.instSMulQuotientGroup K X _ (H.subgroupOf K) _ hN)
          (k : K ⧸ H.subgroupOf K)
          ((orbitRelQuotientSubgroupOfEquiv hHK).symm (Quotient.mk'' x)))) =
    (orbitRelQuotientSubgroupOfEquiv hHK).symm (Quotient.mk'' ((k : G) • x))
  rw [Equiv.symm_apply_apply, orbitRelQuotientSubgroupOfEquiv_symm_mk,
    orbitRelQuotientSubgroupOfEquiv_symm_mk]
  exact @orbitRel.Quotient.mk_smul_mk K X _ (H.subgroupOf K) _ hN k x

/-- **Step-wise subgroup orbit-quotient collapse**: for subgroups $H \le K \le G$ with
$K \le N_G(H)$, quotienting $X / H$ by $K / H$ canonically recovers $X / K$. -/
def orbitRelQuotientSubgroupQuotientEquiv {H K : Subgroup G}
    (hHK : H ≤ K) (hKN : K ≤ normalizer (H : Set G)) :
    @orbitRel.Quotient (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X)
      (@QuotientGroup.Quotient.group _ _ (H.subgroupOf K)
        (Subgroup.normal_subgroupOf_of_le_normalizer hKN))
      (orbitRelQuotientSubgroupQuotientMulAction hHK hKN) ≃ orbitRel.Quotient K X :=
  let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
    orbitRelQuotientSubgroupQuotientMulAction hHK hKN
  (TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl (K ⧸ H.subgroupOf K))
    (orbitRelQuotientSubgroupOfEquiv (X := X) hHK).symm fun q a ↦ by
      induction q using QuotientGroup.induction_on with | H k =>
      induction a using Quotient.inductionOn with | h x =>
      change (orbitRelQuotientSubgroupOfEquiv hHK).symm
          ((k : K ⧸ H.subgroupOf K) • (Quotient.mk'' x : orbitRel.Quotient H X)) =
        (k : K ⧸ H.subgroupOf K) • (orbitRelQuotientSubgroupOfEquiv hHK).symm (Quotient.mk'' x)
      rw [orbitRelQuotientSubgroupQuotientMulAction_mk_smul_mk,
        orbitRelQuotientSubgroupOfEquiv_symm_mk, orbitRelQuotientSubgroupOfEquiv_symm_mk,
        orbitRel.Quotient.mk_smul_mk, Subgroup.smul_def]).trans
    (Subgroup.orbitRelQuotientEquiv (G := K) (X := X) (H.subgroupOf K))

/-- Forward evaluation of `orbitRelQuotientSubgroupQuotientEquiv` on a double orbit class. -/
@[simp] theorem orbitRelQuotientSubgroupQuotientEquiv_mk {H K : Subgroup G}
    (hHK : H ≤ K) (hKN : K ≤ normalizer (H : Set G)) (x : X) :
    let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
    let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
      orbitRelQuotientSubgroupQuotientMulAction hHK hKN
    orbitRelQuotientSubgroupQuotientEquiv hHK hKN
        (Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient H X)) =
      (Quotient.mk'' x : orbitRel.Quotient K X) := by
  let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
    orbitRelQuotientSubgroupQuotientMulAction hHK hKN
  dsimp only [orbitRelQuotientSubgroupQuotientEquiv, Equiv.trans_apply]
  rw [TauCeti.MulAction.orbitRelQuotientCongr_mk, orbitRelQuotientSubgroupOfEquiv_symm_mk,
    Subgroup.orbitRelQuotientEquiv_mk]

/-- Inverse evaluation of `orbitRelQuotientSubgroupQuotientEquiv` on a $K$-orbit class. -/
@[simp] theorem orbitRelQuotientSubgroupQuotientEquiv_symm_mk {H K : Subgroup G}
    (hHK : H ≤ K) (hKN : K ≤ normalizer (H : Set G)) (x : X) :
    let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
    let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
      orbitRelQuotientSubgroupQuotientMulAction hHK hKN
    (orbitRelQuotientSubgroupQuotientEquiv hHK hKN).symm (Quotient.mk'' x : orbitRel.Quotient K X) =
      Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient H X) := by
  let _ : (H.subgroupOf K).Normal := Subgroup.normal_subgroupOf_of_le_normalizer hKN
  let _ : MulAction (K ⧸ H.subgroupOf K) (orbitRel.Quotient H X) :=
    orbitRelQuotientSubgroupQuotientMulAction hHK hKN
  rw [Equiv.symm_apply_eq]; exact (orbitRelQuotientSubgroupQuotientEquiv_mk hHK hKN x).symm

/-- **Weyl orbit-space collapse**: for any subgroup $H \le G$, quotienting $X / H$ by the Weyl
action `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction` of
`Subgroup.normalizerQuotient H` ($W_G(H) = N_G(H) / H$) canonically recovers $X / N_G(H)$. -/
noncomputable def orbitRelQuotientNormalizerQuotientEquiv (H : Subgroup G) :
    @orbitRel.Quotient (normalizerQuotient H) (orbitRel.Quotient H X) _
      (TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H) ≃
      orbitRel.Quotient (normalizer (H : Set G)) X :=
  let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  (TauCeti.MulAction.orbitRelQuotientCongr (MulEquiv.refl (normalizerQuotient H))
    (orbitRelQuotientSubgroupOfEquiv (X := X) H.le_normalizer).symm fun q a ↦ by
      obtain ⟨n, rfl⟩ := Subgroup.normalizerQuotientMk_surjective H q
      induction a using Quotient.inductionOn with
      | h x =>
        change (orbitRelQuotientSubgroupOfEquiv H.le_normalizer).symm
            (normalizerQuotientMk H n • (Quotient.mk'' x : orbitRel.Quotient H X)) =
          (MulEquiv.refl (normalizerQuotient H)) (normalizerQuotientMk H n) •
            (orbitRelQuotientSubgroupOfEquiv H.le_normalizer).symm (Quotient.mk'' x)
        rw [Subgroup.normalizerQuotientMk_apply,
          TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_mk]
        rfl).trans
    (Subgroup.orbitRelQuotientEquiv (G := normalizer (H : Set G)) (X := X)
      (H.subgroupOf (normalizer (H : Set G))))

/-- Forward evaluation of `orbitRelQuotientNormalizerQuotientEquiv H` on a double orbit class. -/
@[simp] theorem orbitRelQuotientNormalizerQuotientEquiv_mk (H : Subgroup G) (x : X) :
    let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
      TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    orbitRelQuotientNormalizerQuotientEquiv H
        (Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient H X)) =
      (Quotient.mk'' x : orbitRel.Quotient (normalizer (H : Set G)) X) := by
  let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  dsimp only [orbitRelQuotientNormalizerQuotientEquiv, Equiv.trans_apply]
  rw [TauCeti.MulAction.orbitRelQuotientCongr_mk, orbitRelQuotientSubgroupOfEquiv_symm_mk,
    Subgroup.orbitRelQuotientEquiv_mk]

/-- Inverse evaluation of `orbitRelQuotientNormalizerQuotientEquiv H` on a normalizer orbit
class. -/
@[simp] theorem orbitRelQuotientNormalizerQuotientEquiv_symm_mk (H : Subgroup G) (x : X) :
    let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
      TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    (orbitRelQuotientNormalizerQuotientEquiv H).symm
        (Quotient.mk'' x : orbitRel.Quotient (normalizer (H : Set G)) X) =
      Quotient.mk'' (Quotient.mk'' x : orbitRel.Quotient H X) := by
  let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  rw [Equiv.symm_apply_eq]; exact (orbitRelQuotientNormalizerQuotientEquiv_mk H x).symm

/-- An ambient group element $g \in G$ sends $x \in X$ into its $H$-orbit $H \cdot x$ if and only
if $g$ factors as $g = h s$ with $h \in H$ and $s \in \mathrm{Stab}_G(x)$. -/
theorem smul_mem_orbit_iff_exists_mul_stabilizer (H : Subgroup G) (g : G) (x : X) :
    g • x ∈ orbit H x ↔ ∃ h ∈ H, ∃ s ∈ stabilizer G x, g = h * s := by
  rw [mem_orbit_iff]
  refine ⟨fun ⟨⟨h, hh⟩, hgx⟩ ↦ ?_, fun ⟨h, hh, s, hs, hg⟩ ↦ ?_⟩
  · rw [Subgroup.smul_def] at hgx
    exact ⟨h, hh, h⁻¹ * g, by rw [mem_stabilizer_iff, mul_smul, ← hgx, inv_smul_smul], by simp⟩
  · rw [hg, mul_smul, mem_stabilizer_iff.mp hs]; exact ⟨⟨h, hh⟩, rfl⟩

/-- Element $n \in N_G(H)$ fixes $[x]_H \in X / H$ iff $(n : G) \cdot x \in H \cdot x$. -/
theorem normalizer_orbitRelQuotient_fixed_iff_mem_orbit (H : Subgroup G)
    (n : normalizer (H : Set G)) (x : X) :
    TauCeti.MulAction.normalizerOrbitRelQuotientPermHom H n
        (Quotient.mk'' x : orbitRel.Quotient H X) = Quotient.mk'' x ↔
      (n : G) • x ∈ orbit H x := by
  rw [TauCeti.MulAction.normalizerOrbitRelQuotientPermHom_apply, Quotient.eq'', orbitRel_apply]

/-- **Normalizer-stabilizer orbit fiber**: a normalizer element $n \in N_G(H)$ fixes $[x]_H \in
X / H$ if and only if $(n : G) = h s$ for some $h \in H$ and $s \in \mathrm{Stab}_G(x)$. -/
theorem normalizer_orbitRelQuotient_fixed_iff_exists_mul_stabilizer (H : Subgroup G)
    (n : normalizer (H : Set G)) (x : X) :
    TauCeti.MulAction.normalizerOrbitRelQuotientPermHom H n
        (Quotient.mk'' x : orbitRel.Quotient H X) = Quotient.mk'' x ↔
      ∃ h ∈ H, ∃ s ∈ stabilizer G x, (n : G) = h * s :=
  (normalizer_orbitRelQuotient_fixed_iff_mem_orbit H n x).trans
    (smul_mem_orbit_iff_exists_mul_stabilizer H (n : G) x)

/-- Coset-level normalizer-stabilizer criterion for `Subgroup.normalizerQuotientMk H n` fixing
$[x]_H \in X / H$ under `TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction`. -/
theorem normalizerQuotient_orbitRelQuotient_fixed_iff_exists_mul_stabilizer (H : Subgroup G)
    (n : normalizer (H : Set G)) (x : X) :
    let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
      TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
    normalizerQuotientMk H n • (Quotient.mk'' x : orbitRel.Quotient H X) = Quotient.mk'' x ↔
      ∃ h ∈ H, ∃ s ∈ stabilizer G x, (n : G) = h * s := by
  let _ : MulAction (normalizerQuotient H) (orbitRel.Quotient H X) :=
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotientMulAction (X := X) H
  change normalizerQuotientMk H n • (Quotient.mk'' x : orbitRel.Quotient H X) = Quotient.mk'' x ↔
    ∃ h ∈ H, ∃ s ∈ stabilizer G x, (n : G) = h * s
  rw [Subgroup.normalizerQuotientMk_apply,
    TauCeti.MulAction.normalizerQuotientOrbitRelQuotient_smul_mk, Quotient.eq'', orbitRel_apply]
  exact smul_mem_orbit_iff_exists_mul_stabilizer H (n : G) x

end OrbitTowers

section SecondProjectionOrbitMap
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- The second-coordinate $G$-orbit projection $\pi_2 \colon (X \times Y) / G \to Y / G$, defined
via `MulActionHom.orbitRelQuotientMap` on `⟨Prod.snd, fun _ _ ↦ rfl⟩`. -/
def prodSndOrbitRelQuotientMap : orbitRel.Quotient G (X × Y) → orbitRel.Quotient G Y :=
  MulActionHom.orbitRelQuotientMap ⟨Prod.snd, fun _ _ ↦ rfl⟩

/-- Evaluation of `prodSndOrbitRelQuotientMap` on a diagonal orbit representative
`Quotient.mk'' p`. -/
@[simp, grind =] theorem prodSndOrbitRelQuotientMap_mk (p : X × Y) :
    prodSndOrbitRelQuotientMap (Quotient.mk'' p : orbitRel.Quotient G (X × Y)) =
      (Quotient.mk'' p.2 : orbitRel.Quotient G Y) := by
  change MulActionHom.orbitRelQuotientMap (G := G) (H := G) (σ := id) ⟨Prod.snd, fun _ _ ↦ rfl⟩
      (Quotient.mk (orbitRel G (X × Y)) p) = Quotient.mk (orbitRel G Y) p.2
  rw [MulActionHom.orbitRelQuotientMap_mk]; rfl
end SecondProjectionOrbitMap

section MarkedDiagonalOrbits
open _root_.TauCeti.MulAction (orbitRelQuotientStabilizerMap
  orbitRelQuotientStabilizerMap_injective orbitRelQuotientStabilizerMap_mk)
variable {G X Y : Type*} [Group G] [MulAction G X] [MulAction G Y]

/-- Projecting `orbitRelQuotientStabilizerMap y z` to $Y / G$ always yields `[y]_G`. -/
@[simp] theorem prodSndOrbitRelQuotientMap_orbitRelQuotientStabilizerMap (y : Y)
    (z : orbitRel.Quotient (stabilizer G y) X) :
    prodSndOrbitRelQuotientMap (orbitRelQuotientStabilizerMap y z) = Quotient.mk'' y :=
  Quotient.inductionOn z fun x ↦ by
    rw [orbitRelQuotientStabilizerMap_mk, prodSndOrbitRelQuotientMap_mk]

/-- **Fiber description of marked diagonal orbits**: for any mark $y \in Y$, the image of
`TauCeti.MulAction.orbitRelQuotientStabilizerMap y` equals the preimage of $\{[y]_G\}$ under
`(MulActionHom.orbitRelQuotientMap ⟨Prod.snd, fun _ _ ↦ rfl⟩)`. -/
theorem range_orbitRelQuotientStabilizerMap (y : Y) :
    Set.range (orbitRelQuotientStabilizerMap (G := G) (X := X) y) =
      (MulActionHom.orbitRelQuotientMap (G := G) (X := X × Y) (H := G) (Y := Y)
        (σ := id) ⟨Prod.snd, fun _ _ ↦ rfl⟩) ⁻¹' {Quotient.mk'' y} := by
  ext q
  induction q using Quotient.inductionOn with | h xy =>
  rcases xy with ⟨x', y'⟩
  change (∃ z, orbitRelQuotientStabilizerMap y z = Quotient.mk'' (x', y')) ↔
    prodSndOrbitRelQuotientMap (Quotient.mk'' (x', y')) = Quotient.mk'' y
  rw [prodSndOrbitRelQuotientMap_mk, Quotient.eq'', orbitRel_apply, mem_orbit_iff]
  refine ⟨?_, fun ⟨g, hgy⟩ ↦ ?_⟩
  · rintro ⟨z, hz⟩
    induction z using Quotient.inductionOn with | h x =>
    rw [orbitRelQuotientStabilizerMap_mk, Quotient.eq'', orbitRel_apply, mem_orbit_iff] at hz
    obtain ⟨g, hg⟩ := hz
    have hy : y = g • y' := (congrArg Prod.snd hg).symm
    exact ⟨g⁻¹, by rw [hy, inv_smul_smul]⟩
  · change g • y = y' at hgy
    refine ⟨Quotient.mk'' (g⁻¹ • x'), ?_⟩
    rw [orbitRelQuotientStabilizerMap_mk, Quotient.eq'', orbitRel_apply, mem_orbit_iff]
    exact ⟨g⁻¹, Prod.ext rfl (by change g⁻¹ • y' = y; rw [← hgy, inv_smul_smul])⟩

/-- Explicit set-builder description of `Set.range (orbitRelQuotientStabilizerMap y)` as the set
of diagonal $G$-orbits meeting $X \times (G \cdot y)$. -/
theorem range_orbitRelQuotientStabilizerMap_eq_setOf_mem_orbit (y : Y) :
    Set.range (orbitRelQuotientStabilizerMap (G := G) (X := X) y) =
      {q | ∃ (x' : X) (y' : Y), y' ∈ orbit G y ∧ q = Quotient.mk'' (x', y')} := by
  rw [range_orbitRelQuotientStabilizerMap]; ext q
  induction q using Quotient.inductionOn with | h xy =>
  rcases xy with ⟨x', y'⟩
  change prodSndOrbitRelQuotientMap (Quotient.mk'' (x', y')) = Quotient.mk'' y ↔
    ∃ (x'' : X) (y'' : Y), y'' ∈ orbit G y ∧
      (Quotient.mk'' (x', y') : orbitRel.Quotient G (X × Y)) = Quotient.mk'' (x'', y'')
  rw [prodSndOrbitRelQuotientMap_mk, Quotient.eq'', orbitRel_apply]
  refine ⟨fun hy' ↦ ⟨x', y', hy', rfl⟩, fun ⟨_, y'', hy'', hq⟩ ↦ ?_⟩
  have hy''_eq : (Quotient.mk'' y' : orbitRel.Quotient G Y) = Quotient.mk'' y'' := by
    simpa using congrArg prodSndOrbitRelQuotientMap hq
  rw [Quotient.eq'', orbitRel_apply] at hy''_eq
  exact mem_orbit_trans hy''_eq hy''

/-- A diagonal orbit `[(x', y')]_G` lies in `Set.range (orbitRelQuotientStabilizerMap y)` iff
`y' ∈ orbit G y`. -/
theorem mem_range_orbitRelQuotientStabilizerMap_iff (y : Y) (x' : X) (y' : Y) :
    (Quotient.mk'' (x', y') : orbitRel.Quotient G (X × Y)) ∈
        Set.range (orbitRelQuotientStabilizerMap (G := G) (X := X) y) ↔ y' ∈ orbit G y := by
  rw [range_orbitRelQuotientStabilizerMap, Set.mem_preimage, Set.mem_singleton_iff]
  change prodSndOrbitRelQuotientMap (Quotient.mk'' (x', y')) = Quotient.mk'' y ↔ y' ∈ orbit G y
  rw [prodSndOrbitRelQuotientMap_mk, Quotient.eq'', orbitRel_apply]

/-- **Full disjoint-union decomposition of marked diagonal orbits**: given any choice of orbit
representatives `rep : (q : Y / G) → Y` with `∀ q, Quotient.mk'' (rep q) = q`, assembling
`orbitRelQuotientStabilizerMap (rep q)` across all $q \in Y / G$ gives a canonical equivalence
$\bigsqcup_{q \in Y / G} X / \mathrm{Stab}_G(\mathrm{rep}(q)) \xrightarrow{\sim} (X \times Y) / G$.
-/
noncomputable def orbitRelQuotientProdSigmaEquiv (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q) :
    (Σ q : orbitRel.Quotient G Y, orbitRel.Quotient (stabilizer G (rep q)) X) ≃
      orbitRel.Quotient G (X × Y) :=
  Equiv.ofBijective (fun p ↦ orbitRelQuotientStabilizerMap (rep p.1) p.2)
    ⟨fun ⟨q₁, z₁⟩ ⟨q₂, z₂⟩ h ↦ by
      have hq : q₁ = q₂ := by
        have hπ := congrArg (prodSndOrbitRelQuotientMap (G := G) (X := X)) h
        dsimp only at hπ
        rwa [prodSndOrbitRelQuotientMap_orbitRelQuotientStabilizerMap,
          prodSndOrbitRelQuotientMap_orbitRelQuotientStabilizerMap, hrep, hrep] at hπ
      subst hq
      exact congrArg (Sigma.mk q₁) (orbitRelQuotientStabilizerMap_injective (rep q₁) h),
     fun q ↦ by
      let qY := prodSndOrbitRelQuotientMap q
      have hmem : q ∈ (MulActionHom.orbitRelQuotientMap (G := G) (X := X × Y) (H := G) (Y := Y)
          (σ := id) ⟨Prod.snd, fun _ _ ↦ rfl⟩) ⁻¹' {Quotient.mk'' (rep qY)} := (hrep qY).symm
      rw [← range_orbitRelQuotientStabilizerMap] at hmem
      obtain ⟨z, hz⟩ := hmem; exact ⟨⟨qY, z⟩, hz⟩⟩

/-- Forward evaluation of `orbitRelQuotientProdSigmaEquiv` on a sigma pair `⟨q, z⟩`. -/
theorem orbitRelQuotientProdSigmaEquiv_apply (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (q : orbitRel.Quotient G Y) (z : orbitRel.Quotient (stabilizer G (rep q)) X) :
    orbitRelQuotientProdSigmaEquiv (X := X) rep hrep ⟨q, z⟩ =
      orbitRelQuotientStabilizerMap (rep q) z := by rfl

/-- Forward evaluation of `orbitRelQuotientProdSigmaEquiv` on a representative `⟨q, [x]⟩`. -/
@[simp, grind =] theorem orbitRelQuotientProdSigmaEquiv_mk (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (q : orbitRel.Quotient G Y) (x : X) :
    orbitRelQuotientProdSigmaEquiv (X := X) rep hrep ⟨q, Quotient.mk'' x⟩ =
      Quotient.mk'' (x, rep q) :=
  orbitRelQuotientStabilizerMap_mk (rep q) x

/-- Composing `orbitRelQuotientProdSigmaEquiv` with `prodSndOrbitRelQuotientMap` recovers `p.1`. -/
@[simp] theorem prodSndOrbitRelQuotientMap_orbitRelQuotientProdSigmaEquiv
    (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (p : Σ q : orbitRel.Quotient G Y, orbitRel.Quotient (stabilizer G (rep q)) X) :
    prodSndOrbitRelQuotientMap (orbitRelQuotientProdSigmaEquiv (X := X) rep hrep p) = p.1 := by
  rcases p with ⟨q, z⟩
  rw [orbitRelQuotientProdSigmaEquiv_apply,
    prodSndOrbitRelQuotientMap_orbitRelQuotientStabilizerMap, hrep]

/-- The base component of `(orbitRelQuotientProdSigmaEquiv rep hrep).symm q` is
`prodSndOrbitRelQuotientMap q`. -/
@[simp] theorem orbitRelQuotientProdSigmaEquiv_symm_fst (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (q : orbitRel.Quotient G (X × Y)) :
    ((orbitRelQuotientProdSigmaEquiv (X := X) rep hrep).symm q).1 =
      prodSndOrbitRelQuotientMap q := by
  conv_rhs => rw [← (orbitRelQuotientProdSigmaEquiv (X := X) rep hrep).apply_symm_apply q]
  exact (prodSndOrbitRelQuotientMap_orbitRelQuotientProdSigmaEquiv rep hrep _).symm

/-- Inverse evaluation of `orbitRelQuotientProdSigmaEquiv` on `[(x, rep q)]_G`. -/
@[simp] theorem orbitRelQuotientProdSigmaEquiv_symm_mk_rep (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (q : orbitRel.Quotient G Y) (x : X) :
    (orbitRelQuotientProdSigmaEquiv (X := X) rep hrep).symm (Quotient.mk'' (x, rep q)) =
      ⟨q, Quotient.mk'' x⟩ := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientProdSigmaEquiv_mk]

/-- Inverse evaluation of `orbitRelQuotientProdSigmaEquiv` on `[(x, g • rep q)]_G`. -/
@[simp] theorem orbitRelQuotientProdSigmaEquiv_symm_mk_smul_rep (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    (q : orbitRel.Quotient G Y) (x : X) (g : G) :
    (orbitRelQuotientProdSigmaEquiv (X := X) rep hrep).symm (Quotient.mk'' (x, g • rep q)) =
      ⟨q, Quotient.mk'' (g⁻¹ • x)⟩ := by
  rw [Equiv.symm_apply_eq, orbitRelQuotientProdSigmaEquiv_mk]; exact Quotient.sound' ⟨g, by simp⟩

/-- Specialization of `orbitRelQuotientProdSigmaEquiv` to `Quotient.out`. -/
noncomputable def orbitRelQuotientProdSigmaOutEquiv :
    (Σ q : orbitRel.Quotient G Y, orbitRel.Quotient (stabilizer G q.out) X) ≃
      orbitRel.Quotient G (X × Y) :=
  orbitRelQuotientProdSigmaEquiv Quotient.out Quotient.out_eq'

/-- Forward evaluation of `orbitRelQuotientProdSigmaOutEquiv` on `⟨q, [x]⟩`. -/
@[simp, grind =] theorem orbitRelQuotientProdSigmaOutEquiv_mk (q : orbitRel.Quotient G Y) (x : X) :
    orbitRelQuotientProdSigmaOutEquiv (G := G) (X := X) (Y := Y) ⟨q, Quotient.mk'' x⟩ =
      Quotient.mk'' (x, q.out) :=
  orbitRelQuotientProdSigmaEquiv_mk Quotient.out Quotient.out_eq' q x

/-- Inverse evaluation of `orbitRelQuotientProdSigmaOutEquiv` on `[(x, q.out)]_G`. -/
@[simp] theorem orbitRelQuotientProdSigmaOutEquiv_symm_mk_out (q : orbitRel.Quotient G Y) (x : X) :
    (orbitRelQuotientProdSigmaOutEquiv (G := G) (X := X) (Y := Y)).symm
        (Quotient.mk'' (x, q.out)) = ⟨q, Quotient.mk'' x⟩ :=
  orbitRelQuotientProdSigmaEquiv_symm_mk_rep Quotient.out Quotient.out_eq' q x

/-- Inverse evaluation of `orbitRelQuotientProdSigmaOutEquiv` on `[(x, g • q.out)]_G`. -/
@[simp] theorem orbitRelQuotientProdSigmaOutEquiv_symm_mk_smul_out (q : orbitRel.Quotient G Y)
    (x : X) (g : G) :
    (orbitRelQuotientProdSigmaOutEquiv (G := G) (X := X) (Y := Y)).symm
        (Quotient.mk'' (x, g • q.out)) = ⟨q, Quotient.mk'' (g⁻¹ • x)⟩ :=
  orbitRelQuotientProdSigmaEquiv_symm_mk_smul_rep Quotient.out Quotient.out_eq' q x g

/-- **Guarded `Nat.card` sum formula (`∑ᶠ`) for diagonal orbits**: when $Y / G$ and
$(X \times Y) / G$ are finite, $|(X \times Y) / G| = \sum_{q \in Y / G}
|X / \mathrm{Stab}_G(\mathrm{rep}(q))|$. -/
theorem natCard_orbitRelQuotient_prod_eq_finsum (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    [Finite (orbitRel.Quotient G Y)] [Finite (orbitRel.Quotient G (X × Y))] :
    Nat.card (orbitRel.Quotient G (X × Y)) =
      ∑ᶠ q : orbitRel.Quotient G Y, Nat.card (orbitRel.Quotient (stabilizer G (rep q)) X) := by
  classical
  let _ : Fintype (orbitRel.Quotient G Y) := Fintype.ofFinite _
  have _ : ∀ q : orbitRel.Quotient G Y, Finite (orbitRel.Quotient (stabilizer G (rep q)) X) :=
    fun q ↦ Finite.of_injective _ (orbitRelQuotientStabilizerMap_injective (rep q))
  calc Nat.card (orbitRel.Quotient G (X × Y))
      = Nat.card (Σ q : orbitRel.Quotient G Y, orbitRel.Quotient (stabilizer G (rep q)) X) :=
        Nat.card_congr (orbitRelQuotientProdSigmaEquiv (X := X) rep hrep).symm
    _ = ∑ q : orbitRel.Quotient G Y, Nat.card (orbitRel.Quotient (stabilizer G (rep q)) X) :=
        Nat.card_sigma
    _ = ∑ᶠ q : orbitRel.Quotient G Y, Nat.card (orbitRel.Quotient (stabilizer G (rep q)) X) :=
        (finsum_eq_sum_of_fintype _).symm

/-- **Guarded `Finset.sum` formula for diagonal orbits**: `Fintype`-indexed form of
`natCard_orbitRelQuotient_prod_eq_finsum`. -/
theorem natCard_orbitRelQuotient_prod_eq_sum (rep : orbitRel.Quotient G Y → Y)
    (hrep : ∀ q, (Quotient.mk'' (rep q) : orbitRel.Quotient G Y) = q)
    [Fintype (orbitRel.Quotient G Y)] [Finite (orbitRel.Quotient G (X × Y))] :
    Nat.card (orbitRel.Quotient G (X × Y)) =
      ∑ q : orbitRel.Quotient G Y, Nat.card (orbitRel.Quotient (stabilizer G (rep q)) X) := by
  rw [natCard_orbitRelQuotient_prod_eq_finsum rep hrep, finsum_eq_sum_of_fintype]

end MarkedDiagonalOrbits
end MulAction
end PaperLib
