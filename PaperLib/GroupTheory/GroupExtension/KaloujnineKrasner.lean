module

public import Mathlib.Algebra.Group.UniqueProds.Basic
public import Mathlib.Algebra.MonoidAlgebra.Defs
public import Mathlib.GroupTheory.Coprod.Basic
public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.GroupTheory.RegularWreathProduct
public import Mathlib.GroupTheory.SemidirectProduct

import Mathlib.Algebra.AffineMonoid.UniqueSums
import Mathlib.Algebra.MonoidAlgebra.NoZeroDivisors

/-!
# The Kaloujnine–Krasner Embedding, Semidirect Free Products, and Torsion-Free Group Rings

This module develops three foundational group-theoretic and group-ring constructions on top of
`Mathlib`:

1. **The Kaloujnine–Krasner Wreath-Product Embedding Theorem [KK51] and Regular Wreath-Product
   Functoriality**: Given a surjective group homomorphism $\pi : G \to^* Q$, choosing a transversal
   $t : Q \to G$ yields an injective group homomorphism `RegularWreathProduct.kaloujnineKrasnerHom`
   from $G$ into the regular wreath product $\ker(\pi) \wr_r Q$ commuting with the quotient
   projection (`RegularWreathProduct.rightHom`), together with its normal-subgroup specialization
   `RegularWreathProduct.kaloujnineKrasnerSubgroupHom` into $B \wr_r (G / B)$. We also establish
   covariant functoriality `RegularWreathProduct.mapRightOfInjective` along injective homomorphisms
   $\iota : Q_1 \hookrightarrow Q_2$ of quotient groups and the canonical semidirect-product
   identification `RegularWreathProduct.mulEquivSemidirectProduct` between $D \wr_r Q$ and
   $(Q \to D) \rtimes Q$ under the left-shift action `RegularWreathProduct.leftShiftAction`.
2. **Semidirect Free-Product Decomposition**: For any semidirect product $B \rtimes_\varphi A$ and
   any generating set $X$, the free product $(B \rtimes_\varphi A) * F(X)$ decomposes canonically
   as $(B * F(A \times X)) \rtimes A$ (`SemidirectProduct.coprodFreeGroupMulEquiv`) with respect
   to the diagonal action `SemidirectProduct.coprodFreeGroupAction`, compatibly with the canonical
   projection to $A$ (`SemidirectProduct.rightHom_comp_coprodFreeGroupMulEquiv`).
3. **Torsion-Free Commutative Group Rings Are Integral Domains**: Every cancellative commutative
   monoid with unique roots has the two-unique-products property
   (`CancelCommMonoid.twoUniqueProds_of_hasUniqueRoots`), proved by restricting finite subsets to
   their finitely generated submonoid and invoking `AffineMonoid.to_twoUniqueProds`. Consequently,
   every torsion-free commutative group has `TwoUniqueProds`
   (`CommGroup.twoUniqueProds_of_isMulTorsionFree`), and the group ring $R[A]$ over any domain
   ring $R$ is a domain (`MonoidAlgebra.isDomain_of_isMulTorsionFree`).
4. **Nontrivial and Sharpness Witnesses**: The non-split cyclic extension
   $\mathbb{Z}/4\mathbb{Z} \to \mathbb{Z}/2\mathbb{Z}$ embeds via Kaloujnine–Krasner into a
   regular wreath product (`RegularWreathProduct.exists_nonSplit_kaloujnineKrasner_zmod_four`),
   while $\mathbb{Z}[\mathbb{Z}]$ is an integral domain
   (`MonoidAlgebra.isDomain_int_multiplicative_int`) and $\mathbb{Z}[\mathbb{Z}/2\mathbb{Z}]$
   admits explicit nonzero zero divisors
   (`MonoidAlgebra.exists_zeroDivisor_int_multiplicative_zmod_two`,
   `MonoidAlgebra.not_isDomain_int_multiplicative_zmod_two`).

## Main declarations

* `RegularWreathProduct.kaloujnineKrasnerHom`,
  `RegularWreathProduct.kaloujnineKrasnerHom_injective`,
  `RegularWreathProduct.rightHom_comp_kaloujnineKrasnerHom`: Kaloujnine–Krasner wreath-product
  embedding for surjective homomorphisms.
* `RegularWreathProduct.kaloujnineKrasnerSubgroupHom`,
  `RegularWreathProduct.kaloujnineKrasnerSubgroupHom_injective`,
  `RegularWreathProduct.rightHom_comp_kaloujnineKrasnerSubgroupHom`: Kaloujnine–Krasner embedding
  for a normal subgroup $B \trianglelefteq G$.
* `RegularWreathProduct.mapRightOfInjective`,
  `RegularWreathProduct.mapRightOfInjective_injective`,
  `RegularWreathProduct.rightHom_comp_mapRightOfInjective`: covariant embedding of regular wreath
  products along an injective homomorphism of quotient groups.
* `RegularWreathProduct.leftShiftAction`, `RegularWreathProduct.mulEquivSemidirectProduct`,
  `RegularWreathProduct.rightHom_comp_mulEquivSemidirectProduct`: semidirect-product isomorphism
  for the regular wreath product.
* `SemidirectProduct.coprodFreeGroupAction`, `SemidirectProduct.coprodFreeGroupMulEquiv`,
  `SemidirectProduct.rightHom_comp_coprodFreeGroupMulEquiv`,
  `SemidirectProduct.eq_symm_inl_of_lift_rightHom_eq_one`: semidirect free-product decomposition
  $(B \rtimes_\varphi A) * F(X) \simeq^* (B * F(A \times X)) \rtimes A$.
* `CancelCommMonoid.twoUniqueProds_of_hasUniqueRoots`,
  `CommGroup.twoUniqueProds_of_isMulTorsionFree`, `MonoidAlgebra.isDomain_of_isMulTorsionFree`:
  two-unique-products property for torsion-free commutative groups and domain property for their
  group rings.

## References

* Anton A. Klyachko, Mikhail A. Mikheenko, Vitaly A. Roman'kov, *Equations over solvable
  groups*, arXiv:2303.13240 (2023) (source licensed under CC BY 4.0).
-/

public section

/-! ### Kaloujnine–Krasner Wreath-Product Embedding and Regular Wreath-Product Structure -/

namespace RegularWreathProduct

section KaloujnineKrasner

variable {G Q : Type*} [Group G] [Group Q]

private lemma transversal_cocycle_mem_ker (π : G →* Q) (hπ : Function.Surjective π)
    (g : G) (x : Q) :
    (Function.surjInv hπ x)⁻¹ * g * Function.surjInv hπ ((π g)⁻¹ * x) ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
    Function.surjInv_eq hπ, Function.surjInv_eq hπ]
  group

/-- The **Kaloujnine–Krasner embedding** of a group $G$ into the regular wreath product
$\ker(\pi) \wr_r Q$ associated to a surjective group homomorphism $\pi : G \to^* Q$, built from the
chosen set-theoretic transversal `Function.surjInv hπ`. -/
noncomputable def kaloujnineKrasnerHom (π : G →* Q) (hπ : Function.Surjective π) :
    G →* (π.ker ≀ᵣ Q) where
  toFun g :=
    ⟨fun x ↦ ⟨(Function.surjInv hπ x)⁻¹ * g * Function.surjInv hπ ((π g)⁻¹ * x),
        transversal_cocycle_mem_ker π hπ g x⟩,
      π g⟩
  map_one' := by
    ext x
    · simp
    · simp
  map_mul' g₁ g₂ := by
    ext x
    · simp only [mul_left, Pi.mul_apply, Subgroup.coe_mul, map_mul, mul_inv_rev, mul_assoc]
      rw [← mul_assoc (Function.surjInv hπ ((π g₁)⁻¹ * x)), mul_inv_cancel, one_mul]
    · simp

/-- Explicit formula for `kaloujnineKrasnerHom` on an element $g \in G$. -/
theorem kaloujnineKrasnerHom_def (π : G →* Q) (hπ : Function.Surjective π) (g : G) :
    kaloujnineKrasnerHom π hπ g =
      ⟨fun x ↦ ⟨(Function.surjInv hπ x)⁻¹ * g * Function.surjInv hπ ((π g)⁻¹ * x), by
          rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv,
            Function.surjInv_eq hπ, Function.surjInv_eq hπ]
          group⟩,
        π g⟩ := by
  rfl

/-- The quotient component of `kaloujnineKrasnerHom π hπ g` is $\pi(g)$. -/
@[simp, grind =]
theorem kaloujnineKrasnerHom_right (π : G →* Q) (hπ : Function.Surjective π) (g : G) :
    (kaloujnineKrasnerHom π hπ g).right = π g := by
  rfl

/-- Coordinate evaluation of the base component of `kaloujnineKrasnerHom π hπ g` in $G$. -/
@[simp, grind =]
theorem kaloujnineKrasnerHom_left_apply (π : G →* Q) (hπ : Function.Surjective π)
    (g : G) (x : Q) :
    ((kaloujnineKrasnerHom π hπ g).left x : G) =
      (Function.surjInv hπ x)⁻¹ * g * Function.surjInv hπ ((π g)⁻¹ * x) := by
  rfl

/-- The Kaloujnine–Krasner homomorphism `kaloujnineKrasnerHom` is injective. -/
theorem kaloujnineKrasnerHom_injective (π : G →* Q) (hπ : Function.Surjective π) :
    Function.Injective (kaloujnineKrasnerHom π hπ) := by
  intro g₁ g₂ h
  have hπ_eq : π g₁ = π g₂ := congrArg RegularWreathProduct.right h
  have hleft :
      ((kaloujnineKrasnerHom π hπ g₁).left 1 : G) =
        ((kaloujnineKrasnerHom π hπ g₂).left 1 : G) :=
    congrArg (fun w : π.ker ≀ᵣ Q ↦ (w.left 1 : G)) h
  simp only [kaloujnineKrasnerHom_left_apply, hπ_eq] at hleft
  exact mul_left_cancel (mul_right_cancel hleft)

/-- The canonical projection `RegularWreathProduct.rightHom` intertwines `kaloujnineKrasnerHom`
with the original surjection $\pi : G \to^* Q$. -/
@[simp, grind =]
theorem rightHom_comp_kaloujnineKrasnerHom (π : G →* Q) (hπ : Function.Surjective π) :
    rightHom.comp (kaloujnineKrasnerHom π hπ) = π := by
  ext g
  rfl

/-- The Kaloujnine–Krasner embedding of a group $G$ with normal subgroup $B \trianglelefteq G$ into
the regular wreath product $B \wr_r (G / B)$. -/
noncomputable def kaloujnineKrasnerSubgroupHom (B : Subgroup G) [B.Normal] :
    G →* (B ≀ᵣ (G ⧸ B)) :=
  (congr (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' B))
    (MulEquiv.refl (G ⧸ B))).toMonoidHom.comp
    (kaloujnineKrasnerHom (QuotientGroup.mk' B) (QuotientGroup.mk'_surjective B))

/-- Explicit characterization of `kaloujnineKrasnerSubgroupHom` via `RegularWreathProduct.congr`
and `kaloujnineKrasnerHom`. -/
theorem kaloujnineKrasnerSubgroupHom_def (B : Subgroup G) [B.Normal] :
    kaloujnineKrasnerSubgroupHom B =
      (congr (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' B))
        (MulEquiv.refl (G ⧸ B))).toMonoidHom.comp
        (kaloujnineKrasnerHom (QuotientGroup.mk' B) (QuotientGroup.mk'_surjective B)) := by
  rfl

/-- The quotient component of `kaloujnineKrasnerSubgroupHom B g` is `QuotientGroup.mk' B g`. -/
@[simp, grind =]
theorem kaloujnineKrasnerSubgroupHom_right (B : Subgroup G) [B.Normal] (g : G) :
    (kaloujnineKrasnerSubgroupHom B g).right = QuotientGroup.mk' B g := by
  rfl

/-- Coordinate evaluation of the base component of `kaloujnineKrasnerSubgroupHom B g` in $G$. -/
@[simp, grind =]
theorem kaloujnineKrasnerSubgroupHom_left_apply (B : Subgroup G) [B.Normal]
    (g : G) (x : G ⧸ B) :
    ((kaloujnineKrasnerSubgroupHom B g).left x : G) =
      (Function.surjInv (QuotientGroup.mk'_surjective B) x)⁻¹ * g *
        Function.surjInv (QuotientGroup.mk'_surjective B) ((QuotientGroup.mk' B g)⁻¹ * x) := by
  rfl

/-- The normal-subgroup Kaloujnine–Krasner homomorphism `kaloujnineKrasnerSubgroupHom` is
injective. -/
theorem kaloujnineKrasnerSubgroupHom_injective (B : Subgroup G) [B.Normal] :
    Function.Injective (kaloujnineKrasnerSubgroupHom B) :=
  (congr (MulEquiv.subgroupCongr (QuotientGroup.ker_mk' B)) (MulEquiv.refl (G ⧸ B))).injective.comp
    (kaloujnineKrasnerHom_injective (QuotientGroup.mk' B) (QuotientGroup.mk'_surjective B))

/-- The canonical projection `RegularWreathProduct.rightHom` intertwines
`kaloujnineKrasnerSubgroupHom` with `QuotientGroup.mk'`. -/
@[simp, grind =]
theorem rightHom_comp_kaloujnineKrasnerSubgroupHom (B : Subgroup G) [B.Normal] :
    rightHom.comp (kaloujnineKrasnerSubgroupHom B) = QuotientGroup.mk' B := by
  ext g
  rfl

end KaloujnineKrasner

section MapRight

section Helpers

variable {D Q₁ Q₂ : Type*} [Group D] [Group Q₁] [Group Q₂]

private noncomputable def extendByOne (ι : Q₁ →* Q₂) (f : Q₁ → D) (y : Q₂) : D := by
  classical
  exact if hy : y ∈ ι.range then f hy.choose else 1

private lemma extendByOne_apply_of_mem {ι : Q₁ →* Q₂} (hι : Function.Injective ι)
    (f : Q₁ → D) (q : Q₁) :
    extendByOne ι f (ι q) = f q := by
  classical
  have hy : ι q ∈ ι.range := ⟨q, rfl⟩
  simp only [extendByOne, hy, ↓reduceDIte]
  congr 1
  exact hι hy.choose_spec

private lemma extendByOne_apply_of_notMem (ι : Q₁ →* Q₂) (f : Q₁ → D) {y : Q₂}
    (hy : y ∉ ι.range) :
    extendByOne ι f y = 1 := by
  classical
  simp [extendByOne, hy]

end Helpers

section ExplicitBase

variable (D : Type*) [Group D] {Q₁ Q₂ : Type*} [Group Q₁] [Group Q₂]

/-- Covariant functoriality of the regular wreath product in the quotient group along an injective
homomorphism $\iota : Q_1 \hookrightarrow Q_2$: a base function $f : Q_1 \to D$ is extended by $1$
outside $\mathrm{im}(\iota)$, paired with $\iota$. -/
noncomputable def mapRightOfInjective {ι : Q₁ →* Q₂} (hι : Function.Injective ι) :
    (D ≀ᵣ Q₁) →* (D ≀ᵣ Q₂) where
  toFun w := ⟨extendByOne ι w.left, ι w.right⟩
  map_one' := by
    ext y
    · by_cases hy : y ∈ ι.range
      · obtain ⟨q, rfl⟩ := hy
        simp [extendByOne_apply_of_mem hι]
      · simp [extendByOne_apply_of_notMem ι _ hy]
    · simp
  map_mul' a b := by
    ext y
    · simp only [mul_left, Pi.mul_apply]
      by_cases hy : y ∈ ι.range
      · obtain ⟨q, rfl⟩ := hy
        rw [extendByOne_apply_of_mem hι, extendByOne_apply_of_mem hι, ← map_inv, ← map_mul,
          extendByOne_apply_of_mem hι]
        rfl
      · have hy' : (ι a.right)⁻¹ * y ∉ ι.range := by
          intro hmem
          apply hy
          simpa using ι.range.mul_mem ⟨a.right, rfl⟩ hmem
        rw [extendByOne_apply_of_notMem ι _ hy, extendByOne_apply_of_notMem ι _ hy,
          extendByOne_apply_of_notMem ι _ hy', mul_one]
    · simp

/-- Componentwise characterization of `mapRightOfInjective`. -/
theorem mapRightOfInjective_def {ι : Q₁ →* Q₂} (hι : Function.Injective ι) (w : D ≀ᵣ Q₁) :
    (mapRightOfInjective D hι w).right = ι w.right ∧
      (∀ q : Q₁, (mapRightOfInjective D hι w).left (ι q) = w.left q) ∧
      (∀ y : Q₂, y ∉ ι.range → (mapRightOfInjective D hι w).left y = 1) :=
  ⟨by rfl, fun q ↦ extendByOne_apply_of_mem hι w.left q,
    fun _ hy ↦ extendByOne_apply_of_notMem ι w.left hy⟩

/-- The projection `RegularWreathProduct.rightHom` intertwines `mapRightOfInjective` with the
underlying quotient-group embedding $\iota : Q_1 \hookrightarrow Q_2$. -/
@[simp, grind =]
theorem rightHom_comp_mapRightOfInjective {ι : Q₁ →* Q₂} (hι : Function.Injective ι) :
    rightHom.comp (mapRightOfInjective D hι) = ι.comp rightHom := by
  ext w
  rfl

/-- The homomorphism `mapRightOfInjective` induced by an injective homomorphism of quotient groups
is injective. -/
theorem mapRightOfInjective_injective {ι : Q₁ →* Q₂} (hι : Function.Injective ι) :
    Function.Injective (mapRightOfInjective D hι) := by
  intro a b h
  ext q
  · have hq := congrArg (fun w : D ≀ᵣ Q₂ ↦ w.left (ι q)) h
    simpa only [mapRightOfInjective, MonoidHom.coe_mk, OneHom.coe_mk,
      extendByOne_apply_of_mem hι] using hq
  · exact hι (congrArg RegularWreathProduct.right h)

end ExplicitBase

section ImplicitBase

variable {D Q₁ Q₂ : Type*} [Group D] [Group Q₁] [Group Q₂]

/-- The quotient component of `mapRightOfInjective D hι w` is $\iota(w.\mathrm{right})$. -/
@[simp, grind =]
theorem mapRightOfInjective_right {ι : Q₁ →* Q₂} (hι : Function.Injective ι) (w : D ≀ᵣ Q₁) :
    (mapRightOfInjective D hι w).right = ι w.right := by
  rfl

/-- On an element $\iota(q) \in \mathrm{im}(\iota)$, the base component of
`mapRightOfInjective D hι w` evaluates to $w.\mathrm{left}(q)$. -/
@[simp, grind =]
theorem mapRightOfInjective_left_apply_of_mem {ι : Q₁ →* Q₂} (hι : Function.Injective ι)
    (w : D ≀ᵣ Q₁) (q : Q₁) :
    (mapRightOfInjective D hι w).left (ι q) = w.left q :=
  extendByOne_apply_of_mem hι w.left q

/-- Outside $\mathrm{im}(\iota)$, the base component of `mapRightOfInjective D hι w` evaluates
to $1$. -/
@[simp, grind =]
theorem mapRightOfInjective_left_apply_of_notMem {ι : Q₁ →* Q₂} (hι : Function.Injective ι)
    (w : D ≀ᵣ Q₁) {y : Q₂} (hy : y ∉ ι.range) :
    (mapRightOfInjective D hι w).left y = 1 :=
  extendByOne_apply_of_notMem ι w.left hy

end ImplicitBase

end MapRight

section SemidirectEquiv

variable (D Q : Type*) [Group D] [Group Q]

/-- The left-shift automorphism action of a group $Q$ on the function group $Q \to D$, sending
$q \in Q$ to the shift $(f \mapsto (x \mapsto f(q^{-1} x)))$. -/
def leftShiftAction : Q →* MulAut (Q → D) where
  toFun q :=
    { toFun f x := f (q⁻¹ * x)
      invFun f x := f (q * x)
      left_inv f := by ext x; simp
      right_inv f := by ext x; simp
      map_mul' f g := by ext x; rfl }
  map_one' := by
    apply MulEquiv.ext
    intro f
    ext x
    simp
  map_mul' q₁ q₂ := by
    apply MulEquiv.ext
    intro f
    ext x
    simp [mul_assoc]

/-- Explicit formula for the underlying function of `leftShiftAction D Q q`. -/
theorem leftShiftAction_def (q : Q) :
    (leftShiftAction D Q q : (Q → D) → (Q → D)) = fun f x ↦ f (q⁻¹ * x) := by
  rfl

/-- Canonical group isomorphism between the regular wreath product $D \wr_r Q$ and the semidirect
product $(Q \to D) \rtimes_{\mathrm{shift}} Q$ under `leftShiftAction`. -/
def mulEquivSemidirectProduct : (D ≀ᵣ Q) ≃* ((Q → D) ⋊[leftShiftAction D Q] Q) where
  toFun w := ⟨w.left, w.right⟩
  invFun p := ⟨p.left, p.right⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Explicit pair formula for `mulEquivSemidirectProduct`. -/
theorem mulEquivSemidirectProduct_def (w : D ≀ᵣ Q) :
    mulEquivSemidirectProduct D Q w = ⟨w.left, w.right⟩ := by
  rfl

/-- The semidirect-product identification `mulEquivSemidirectProduct` intertwines the quotient
projections onto $Q$. -/
@[simp, grind =]
theorem rightHom_comp_mulEquivSemidirectProduct :
    SemidirectProduct.rightHom.comp
        (mulEquivSemidirectProduct D Q : (D ≀ᵣ Q) →* ((Q → D) ⋊[leftShiftAction D Q] Q)) =
      rightHom := by
  rfl

end SemidirectEquiv

section SemidirectEquivApply

variable {D Q : Type*} [Group D] [Group Q]

/-- Evaluation of `leftShiftAction` at a shift $q$, function $f : Q \to D$, and point $x \in Q$. -/
@[simp, grind =]
theorem leftShiftAction_apply (q : Q) (f : Q → D) (x : Q) :
    leftShiftAction D Q q f x = f (q⁻¹ * x) := by
  rfl

/-- Left component of `mulEquivSemidirectProduct D Q w`. -/
@[simp, grind =]
theorem mulEquivSemidirectProduct_apply_left (w : D ≀ᵣ Q) :
    (mulEquivSemidirectProduct D Q w).left = w.left := by
  rfl

/-- Right component of `mulEquivSemidirectProduct D Q w`. -/
@[simp, grind =]
theorem mulEquivSemidirectProduct_apply_right (w : D ≀ᵣ Q) :
    (mulEquivSemidirectProduct D Q w).right = w.right := by
  rfl

/-- Left component of `(mulEquivSemidirectProduct D Q).symm p`. -/
@[simp, grind =]
theorem mulEquivSemidirectProduct_symm_apply_left (p : (Q → D) ⋊[leftShiftAction D Q] Q) :
    ((mulEquivSemidirectProduct D Q).symm p).left = p.left := by
  rfl

/-- Right component of `(mulEquivSemidirectProduct D Q).symm p`. -/
@[simp, grind =]
theorem mulEquivSemidirectProduct_symm_apply_right (p : (Q → D) ⋊[leftShiftAction D Q] Q) :
    ((mulEquivSemidirectProduct D Q).symm p).right = p.right := by
  rfl

end SemidirectEquivApply

end RegularWreathProduct

/-! ### Semidirect Free-Product Decomposition -/

namespace SemidirectProduct

section CoprodFreeGroup

variable {B A : Type*} [Group B] [Group A] (φ : A →* MulAut B) (X : Type*)

/-- The diagonal action of $A$ by group automorphisms on the free product $B * F(A \times X)$,
acting on $B$ through $\varphi$ and on the free generators $(a', x)$ by left translation
$(a', x) \mapsto (a a', x)$. -/
def coprodFreeGroupAction : A →* MulAut (Monoid.Coprod B (FreeGroup (A × X))) where
  toFun a :=
    MulEquiv.coprodCongr (φ a)
      (FreeGroup.freeGroupCongr ((Equiv.mulLeft a).prodCongr (Equiv.refl X)))
  map_one' := by
    apply MulEquiv.toMonoidHom_injective
    apply Monoid.Coprod.hom_ext
    · ext b
      simp
    · apply FreeGroup.ext_hom
      rintro ⟨a', x⟩
      simp
  map_mul' a₁ a₂ := by
    apply MulEquiv.toMonoidHom_injective
    apply Monoid.Coprod.hom_ext
    · ext b
      simp
    · apply FreeGroup.ext_hom
      rintro ⟨a', x⟩
      simp [mul_assoc]

/-- Explicit formula for `coprodFreeGroupAction φ X a` as a coproduct congruence. -/
theorem coprodFreeGroupAction_def (a : A) :
    coprodFreeGroupAction φ X a =
      MulEquiv.coprodCongr (φ a)
        (FreeGroup.freeGroupCongr ((Equiv.mulLeft a).prodCongr (Equiv.refl X))) := by
  rfl

/-- Action of `coprodFreeGroupAction` on the $B$-factor of $B * F(A \times X)$. -/
@[simp, grind =]
theorem coprodFreeGroupAction_apply_inl (a : A) (b : B) :
    coprodFreeGroupAction φ X a (Monoid.Coprod.inl b) = Monoid.Coprod.inl (φ a b) := by
  rfl

/-- Action of `coprodFreeGroupAction` on free generators of $F(A \times X)$ inside
$B * F(A \times X)$. -/
@[simp, grind =]
theorem coprodFreeGroupAction_apply_inr_of (a a' : A) (x : X) :
    coprodFreeGroupAction φ X a (Monoid.Coprod.inr (FreeGroup.of (a', x))) =
      Monoid.Coprod.inr (FreeGroup.of (a * a', x)) := by
  rfl

private def coprodFreeGroupToHom :
    Monoid.Coprod (B ⋊[φ] A) (FreeGroup X) →*
      (Monoid.Coprod B (FreeGroup (A × X)) ⋊[coprodFreeGroupAction φ X] A) :=
  Monoid.Coprod.lift
    { toFun p := ⟨Monoid.Coprod.inl p.left, p.right⟩
      map_one' := by ext <;> simp
      map_mul' p q := by ext <;> simp }
    (FreeGroup.lift fun x ↦ SemidirectProduct.inl (Monoid.Coprod.inr (FreeGroup.of (1, x))))

private def coprodFreeGroupInvLeftHom :
    Monoid.Coprod B (FreeGroup (A × X)) →* Monoid.Coprod (B ⋊[φ] A) (FreeGroup X) :=
  Monoid.Coprod.lift
    (Monoid.Coprod.inl.comp SemidirectProduct.inl)
    (FreeGroup.lift fun p : A × X ↦
      Monoid.Coprod.inl (SemidirectProduct.inr p.1) *
        Monoid.Coprod.inr (FreeGroup.of p.2) *
        (Monoid.Coprod.inl (SemidirectProduct.inr p.1))⁻¹)

private lemma coprodFreeGroupInv_conj (a : A) :
    (coprodFreeGroupInvLeftHom φ X).comp (coprodFreeGroupAction φ X a).toMonoidHom =
      (MulAut.conj (Monoid.Coprod.inl (SemidirectProduct.inr a))).toMonoidHom.comp
        (coprodFreeGroupInvLeftHom φ X) := by
  apply Monoid.Coprod.hom_ext
  · ext b
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coprodFreeGroupAction_apply_inl,
      coprodFreeGroupInvLeftHom, Monoid.Coprod.lift_apply_inl, MulAut.conj_apply]
    rw [inl_aut, map_mul, map_mul, ← map_inv, ← map_inv]
  · apply FreeGroup.ext_hom
    rintro ⟨a', x⟩
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, coprodFreeGroupAction_apply_inr_of,
      coprodFreeGroupInvLeftHom, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of,
      MulAut.conj_apply, map_mul, mul_inv_rev, mul_assoc]
    group

private def coprodFreeGroupInvHom :
    (Monoid.Coprod B (FreeGroup (A × X)) ⋊[coprodFreeGroupAction φ X] A) →*
      Monoid.Coprod (B ⋊[φ] A) (FreeGroup X) :=
  SemidirectProduct.lift (coprodFreeGroupInvLeftHom φ X)
    (Monoid.Coprod.inl.comp SemidirectProduct.inr) (coprodFreeGroupInv_conj φ X)

private lemma coprodFreeGroupInvHom_comp_toHom :
    (coprodFreeGroupInvHom φ X).comp (coprodFreeGroupToHom φ X) = MonoidHom.id _ := by
  apply Monoid.Coprod.hom_ext
  · apply SemidirectProduct.hom_ext
    · ext b
      simp [coprodFreeGroupToHom, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]
    · ext a
      simp [coprodFreeGroupToHom, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]
  · apply FreeGroup.ext_hom
    intro x
    simp [coprodFreeGroupToHom, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]

private lemma coprodFreeGroupToHom_comp_invHom :
    (coprodFreeGroupToHom φ X).comp (coprodFreeGroupInvHom φ X) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext
      intro b
      ext <;> simp [coprodFreeGroupToHom, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]
    · apply FreeGroup.ext_hom
      rintro ⟨a, x⟩
      simp only [MonoidHom.comp_apply, coprodFreeGroupInvHom, lift_inl,
        coprodFreeGroupInvLeftHom, Monoid.Coprod.lift_apply_inr, FreeGroup.lift_apply_of,
        map_mul, map_inv, MonoidHom.id_apply]
      have h1 :
          coprodFreeGroupToHom φ X (Monoid.Coprod.inl (SemidirectProduct.inr a)) =
            SemidirectProduct.inr a := by
        ext <;> simp [coprodFreeGroupToHom]
      have h2 :
          coprodFreeGroupToHom φ X (Monoid.Coprod.inr (FreeGroup.of x)) =
            SemidirectProduct.inl (Monoid.Coprod.inr (FreeGroup.of (1, x))) := by
        simp [coprodFreeGroupToHom]
      rw [h1, h2, ← map_inv, ← inl_aut]
      simp
  · apply MonoidHom.ext
    intro a
    ext <;> simp [coprodFreeGroupToHom, coprodFreeGroupInvHom]

/-- Canonical group isomorphism decomposing the free product of a semidirect product with a free
group as a semidirect product:
$$(B \rtimes_\varphi A) * F(X) \simeq^* (B * F(A \times X)) \rtimes A.$$ -/
def coprodFreeGroupMulEquiv :
    Monoid.Coprod (B ⋊[φ] A) (FreeGroup X) ≃*
      (Monoid.Coprod B (FreeGroup (A × X)) ⋊[coprodFreeGroupAction φ X] A) :=
  MonoidHom.toMulEquiv (coprodFreeGroupToHom φ X) (coprodFreeGroupInvHom φ X)
    (coprodFreeGroupInvHom_comp_toHom φ X) (coprodFreeGroupToHom_comp_invHom φ X)

/-- Universal-property characterization of the forward homomorphism of `coprodFreeGroupMulEquiv`. -/
theorem coprodFreeGroupMulEquiv_def :
    (coprodFreeGroupMulEquiv φ X).toMonoidHom =
      Monoid.Coprod.lift
        (SemidirectProduct.lift
          (SemidirectProduct.inl.comp Monoid.Coprod.inl)
          SemidirectProduct.inr
          (fun a ↦ by apply MonoidHom.ext; intro b; ext <;> simp))
        (FreeGroup.lift fun x ↦
          SemidirectProduct.inl (Monoid.Coprod.inr (FreeGroup.of (1, x)))) := by
  apply Monoid.Coprod.hom_ext
  · apply SemidirectProduct.hom_ext
    · apply MonoidHom.ext
      intro b
      ext <;> simp [coprodFreeGroupMulEquiv, coprodFreeGroupToHom]
    · apply MonoidHom.ext
      intro a
      ext <;> simp [coprodFreeGroupMulEquiv, coprodFreeGroupToHom]
  · apply FreeGroup.ext_hom
    intro x
    simp [coprodFreeGroupMulEquiv, coprodFreeGroupToHom]

/-- Evaluation of `coprodFreeGroupMulEquiv` on the semidirect-product factor
$B \rtimes_\varphi A$. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_apply_inl (p : B ⋊[φ] A) :
    coprodFreeGroupMulEquiv φ X (Monoid.Coprod.inl p) = ⟨Monoid.Coprod.inl p.left, p.right⟩ := by
  rfl

/-- Evaluation of `coprodFreeGroupMulEquiv` on a free generator of $F(X)$. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_apply_inr_of (x : X) :
    coprodFreeGroupMulEquiv φ X (Monoid.Coprod.inr (FreeGroup.of x)) =
      SemidirectProduct.inl (Monoid.Coprod.inr (FreeGroup.of (1, x))) := by
  simp [coprodFreeGroupMulEquiv, coprodFreeGroupToHom]

/-- Evaluation of `(coprodFreeGroupMulEquiv φ X).symm` on an element of $B$. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_symm_apply_inl_inl (b : B) :
    (coprodFreeGroupMulEquiv φ X).symm (SemidirectProduct.inl (Monoid.Coprod.inl b)) =
      Monoid.Coprod.inl (SemidirectProduct.inl b) := by
  simp [coprodFreeGroupMulEquiv, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]

/-- Evaluation of `(coprodFreeGroupMulEquiv φ X).symm` on a free generator
$(a, x) \in A \times X$. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_symm_apply_inl_inr_of (a : A) (x : X) :
    (coprodFreeGroupMulEquiv φ X).symm
        (SemidirectProduct.inl (Monoid.Coprod.inr (FreeGroup.of (a, x)))) =
      Monoid.Coprod.inl (SemidirectProduct.inr a) *
        Monoid.Coprod.inr (FreeGroup.of x) *
        (Monoid.Coprod.inl (SemidirectProduct.inr a))⁻¹ := by
  simp [coprodFreeGroupMulEquiv, coprodFreeGroupInvHom, coprodFreeGroupInvLeftHom]

/-- Evaluation of `(coprodFreeGroupMulEquiv φ X).symm` on an element of $A$. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_symm_apply_inr (a : A) :
    (coprodFreeGroupMulEquiv φ X).symm (SemidirectProduct.inr a) =
      Monoid.Coprod.inl (SemidirectProduct.inr a) := by
  simp [coprodFreeGroupMulEquiv, coprodFreeGroupInvHom]

/-- The projection `SemidirectProduct.rightHom` after `coprodFreeGroupMulEquiv` equals the
coproduct lift of `SemidirectProduct.rightHom` and the trivial homomorphism on $F(X)$. -/
@[simp, grind =]
theorem rightHom_comp_coprodFreeGroupMulEquiv :
    SemidirectProduct.rightHom.comp
        (coprodFreeGroupMulEquiv φ X :
          Monoid.Coprod (B ⋊[φ] A) (FreeGroup X) →*
            (Monoid.Coprod B (FreeGroup (A × X)) ⋊[coprodFreeGroupAction φ X] A)) =
      Monoid.Coprod.lift SemidirectProduct.rightHom 1 := by
  apply Monoid.Coprod.hom_ext
  · ext p
    rfl
  · apply FreeGroup.ext_hom
    intro x
    simp

/-- The $A$-component of `coprodFreeGroupMulEquiv φ X w` equals
`Monoid.Coprod.lift SemidirectProduct.rightHom 1 w`. -/
@[simp, grind =]
theorem coprodFreeGroupMulEquiv_right (w : Monoid.Coprod (B ⋊[φ] A) (FreeGroup X)) :
    (coprodFreeGroupMulEquiv φ X w).right = Monoid.Coprod.lift SemidirectProduct.rightHom 1 w :=
  DFunLike.congr_fun (rightHom_comp_coprodFreeGroupMulEquiv φ X) w

/-- Every element in the kernel of `Monoid.Coprod.lift SemidirectProduct.rightHom 1` lies in the
image of the normal factor $B * F(A \times X)$ under `(coprodFreeGroupMulEquiv φ X).symm`. -/
theorem eq_symm_inl_of_lift_rightHom_eq_one {w : Monoid.Coprod (B ⋊[φ] A) (FreeGroup X)}
    (hw : Monoid.Coprod.lift SemidirectProduct.rightHom 1 w = 1) :
    w = (coprodFreeGroupMulEquiv φ X).symm
      (SemidirectProduct.inl (coprodFreeGroupMulEquiv φ X w).left) := by
  have hz : coprodFreeGroupMulEquiv φ X w =
      SemidirectProduct.inl (coprodFreeGroupMulEquiv φ X w).left := by
    ext
    · rfl
    · simp [hw]
  exact ((coprodFreeGroupMulEquiv φ X).symm_apply_apply w).symm.trans
    (congrArg (coprodFreeGroupMulEquiv φ X).symm hz)

end CoprodFreeGroup

end SemidirectProduct

/-! ### Torsion-Free Commutative Group Rings Are Integral Domains -/

namespace CancelCommMonoid

/-- Every cancellative commutative monoid with unique roots has the two-unique-products property.
For any finite subsets $A, B$ with $|A| \cdot |B| > 1$, passing to the finitely generated submonoid
generated by $A \cup B$ reduces directly to `AffineMonoid.to_twoUniqueProds`. -/
theorem twoUniqueProds_of_hasUniqueRoots {M : Type*} [CancelCommMonoid M] [HasUniqueRoots M] :
    TwoUniqueProds M where
  uniqueMul_of_one_lt_card {A B} hAB := by
    classical
    let P : Submonoid M := Submonoid.closure ((A ∪ B : Finset M) : Set M)
    have hAsub : ∀ a ∈ A, a ∈ P := fun a ha ↦
      Submonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_left B ha))
    have hBsub : ∀ b ∈ B, b ∈ P := fun b hb ↦
      Submonoid.subset_closure (Finset.mem_coe.mpr (Finset.mem_union_right A hb))
    have : Monoid.FG P := Submonoid.isMulFG_iff.mpr ⟨A ∪ B, rfl⟩
    let : CancelCommMonoid P :=
      { toCommMonoid := inferInstance
        mul_left_cancel := fun _ _ _ h ↦ Subtype.ext (mul_left_cancel (congrArg Subtype.val h)) }
    have : HasUniqueRoots P := Function.Injective.hasUniqueRoots P.subtype Subtype.coe_injective
    have : TwoUniqueProds P := AffineMonoid.to_twoUniqueProds
    let A' : Finset P := A.subtype (· ∈ P)
    let B' : Finset P := B.subtype (· ∈ P)
    have hAcard : A'.card = A.card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem hAsub
    have hBcard : B'.card = B.card := by
      rw [Finset.card_subtype]
      congr 1
      exact Finset.filter_true_of_mem hBsub
    have hAB' : 1 < A'.card * B'.card := by
      rw [hAcard, hBcard]
      exact hAB
    obtain ⟨p₁, hp₁, p₂, hp₂, hne, hu₁, hu₂⟩ := TwoUniqueProds.uniqueMul_of_one_lt_card hAB'
    rw [Finset.mem_product] at hp₁ hp₂
    refine ⟨(p₁.1.val, p₁.2.val), Finset.mem_product.mpr ⟨(Finset.mem_subtype.mp hp₁.1),
      (Finset.mem_subtype.mp hp₁.2)⟩,
      (p₂.1.val, p₂.2.val), Finset.mem_product.mpr ⟨(Finset.mem_subtype.mp hp₂.1),
      (Finset.mem_subtype.mp hp₂.2)⟩, ?_, ?_, ?_⟩
    · intro heq
      apply hne
      exact Prod.ext (Subtype.ext (congrArg Prod.fst heq)) (Subtype.ext (congrArg Prod.snd heq))
    · intro a b ha hb hmul
      have h := hu₁ (a := ⟨a, hAsub a ha⟩) (b := ⟨b, hBsub b hb⟩)
        (Finset.mem_subtype.mpr ha) (Finset.mem_subtype.mpr hb) (Subtype.ext hmul)
      exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩
    · intro a b ha hb hmul
      have h := hu₂ (a := ⟨a, hAsub a ha⟩) (b := ⟨b, hBsub b hb⟩)
        (Finset.mem_subtype.mpr ha) (Finset.mem_subtype.mpr hb) (Subtype.ext hmul)
      exact ⟨congrArg Subtype.val h.1, congrArg Subtype.val h.2⟩

end CancelCommMonoid

namespace CommGroup

/-- Every torsion-free commutative group has the two-unique-products property. -/
theorem twoUniqueProds_of_isMulTorsionFree (A : Type*) [CommGroup A] [IsMulTorsionFree A] :
    TwoUniqueProds A := by
  have : HasUniqueRoots A := IsMulTorsionFree.hasUniqueRoots
  exact CancelCommMonoid.twoUniqueProds_of_hasUniqueRoots

end CommGroup

namespace MonoidAlgebra

/-- The group ring $R[A]$ of a torsion-free commutative group $A$ over any domain ring $R$ is an
integral domain. -/
theorem isDomain_of_isMulTorsionFree (R A : Type*) [Ring R] [IsDomain R]
    [CommGroup A] [IsMulTorsionFree A] :
    IsDomain (MonoidAlgebra R A) := by
  have : TwoUniqueProds A := CommGroup.twoUniqueProds_of_isMulTorsionFree A
  infer_instance

end MonoidAlgebra

/-! ### Nontrivial and Sharpness Witnesses -/

namespace RegularWreathProduct

/-- The non-split cyclic group extension $1 \to \mathbb{Z}/2\mathbb{Z} \to \mathbb{Z}/4\mathbb{Z}
\to \mathbb{Z}/2\mathbb{Z} \to 1$ has nontrivial kernel and admits no splitting section, yet embeds
injectively into the regular wreath product via `kaloujnineKrasnerHom` compatibly with the quotient
projection. -/
theorem exists_nonSplit_kaloujnineKrasner_zmod_four :
    ∃ (π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2)) (hπ : Function.Surjective π),
      Nontrivial π.ker ∧
      (∀ s : Multiplicative (ZMod 2) →* Multiplicative (ZMod 4), π.comp s ≠ MonoidHom.id _) ∧
      Function.Injective (kaloujnineKrasnerHom π hπ) ∧
      rightHom.comp (kaloujnineKrasnerHom π hπ) = π := by
  let cast42 : ZMod 4 →+ ZMod 2 := (ZMod.castHom (show 2 ∣ 4 by decide) (ZMod 2)).toAddMonoidHom
  let π : Multiplicative (ZMod 4) →* Multiplicative (ZMod 2) :=
    AddMonoidHom.toMultiplicative cast42
  have hπ : Function.Surjective π := by
    intro y
    refine ⟨Multiplicative.ofAdd (ZMod.val (Multiplicative.toAdd y) : ZMod 4), ?_⟩
    change Multiplicative.ofAdd (cast42 ((Multiplicative.toAdd y).val : ZMod 4)) = y
    have hcast : cast42 ((Multiplicative.toAdd y).val : ZMod 4) = Multiplicative.toAdd y := by
      simp [cast42]
    rw [hcast]
    rfl
  refine ⟨π, hπ, ?_, ?_, kaloujnineKrasnerHom_injective π hπ,
    rightHom_comp_kaloujnineKrasnerHom π hπ⟩
  · refine ⟨⟨⟨Multiplicative.ofAdd (2 : ZMod 4), ?_⟩, 1, ?_⟩⟩
    · rw [MonoidHom.mem_ker]
      change Multiplicative.ofAdd (cast42 (2 : ZMod 4)) = Multiplicative.ofAdd (0 : ZMod 2)
      congr 1
    · intro h
      have h' : (2 : ZMod 4) = (0 : ZMod 4) :=
        congrArg (fun u : π.ker ↦ Multiplicative.toAdd u.val) h
      revert h'
      decide
  · intro s hs
    have h1 : π (s (Multiplicative.ofAdd (1 : ZMod 2))) = Multiplicative.ofAdd (1 : ZMod 2) :=
      DFunLike.congr_fun hs (Multiplicative.ofAdd (1 : ZMod 2))
    have hsq : s (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
      rw [← map_pow]
      have h2 : (Multiplicative.ofAdd (1 : ZMod 2)) ^ 2 = 1 := by
        change Multiplicative.ofAdd (2 • (1 : ZMod 2)) = Multiplicative.ofAdd (0 : ZMod 2)
        congr 1
      rw [h2, map_one]
    let x : ZMod 4 := Multiplicative.toAdd (s (Multiplicative.ofAdd (1 : ZMod 2)))
    have hx : x + x = 0 := by
      have hsq' : (2 • x : ZMod 4) = 0 := by
        simpa [x, two_smul] using congrArg Multiplicative.toAdd hsq
      simpa [two_smul] using hsq'
    have hzero : ∀ z : ZMod 4, z + z = 0 → cast42 z = 0 := by
      decide
    have hcast0 : cast42 x = 0 := hzero x hx
    have hcast1 : cast42 x = (1 : ZMod 2) := congrArg Multiplicative.toAdd h1
    rw [hcast0] at hcast1
    revert hcast1
    decide

end RegularWreathProduct

namespace MonoidAlgebra

/-- The Laurent polynomial ring $\mathbb{Z}[\mathbb{Z}]$ is an integral domain, witnessing
`MonoidAlgebra.isDomain_of_isMulTorsionFree` on a nontrivial torsion-free commutative group. -/
theorem isDomain_int_multiplicative_int : IsDomain (MonoidAlgebra ℤ (Multiplicative ℤ)) :=
  isDomain_of_isMulTorsionFree ℤ (Multiplicative ℤ)

/-- The group ring $\mathbb{Z}[\mathbb{Z}/2\mathbb{Z}]$ admits explicit nonzero zero divisors
$(1 + g)(1 - g) = 0$, showing sharpness of the torsion-free hypothesis in
`MonoidAlgebra.isDomain_of_isMulTorsionFree`. -/
theorem exists_zeroDivisor_int_multiplicative_zmod_two :
    ∃ a b : MonoidAlgebra ℤ (Multiplicative (ZMod 2)), a ≠ 0 ∧ b ≠ 0 ∧ a * b = 0 := by
  let g : Multiplicative (ZMod 2) := Multiplicative.ofAdd (1 : ZMod 2)
  have hg1 : g ≠ 1 := by
    intro h
    have h' : (1 : ZMod 2) = 0 := congrArg Multiplicative.toAdd h
    revert h'
    decide
  have hgg : g * g = 1 := by
    change Multiplicative.ofAdd ((1 : ZMod 2) + 1) = Multiplicative.ofAdd (0 : ZMod 2)
    congr 1
  let a : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single 1 1 + MonoidAlgebra.single g 1
  let b : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) :=
    MonoidAlgebra.single 1 1 - MonoidAlgebra.single g 1
  refine ⟨a, b, ?_, ?_, ?_⟩
  · intro ha
    have h := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ f.coeff 1) ha
    simp [a, hg1.symm] at h
  · intro hb
    have h := congrArg (fun f : MonoidAlgebra ℤ (Multiplicative (ZMod 2)) ↦ f.coeff 1) hb
    simp [b, hg1.symm] at h
  · simp only [a, b, mul_sub, add_mul, single_mul_single, one_mul, mul_one, hgg]
    abel

/-- The group ring $\mathbb{Z}[\mathbb{Z}/2\mathbb{Z}]$ is not an integral domain. -/
theorem not_isDomain_int_multiplicative_zmod_two :
    ¬ IsDomain (MonoidAlgebra ℤ (Multiplicative (ZMod 2))) := by
  intro hdom
  obtain ⟨a, b, ha, hb, hab⟩ := exists_zeroDivisor_int_multiplicative_zmod_two
  rcases mul_eq_zero.mp hab with rfl | rfl
  · exact ha rfl
  · exact hb rfl

end MonoidAlgebra
