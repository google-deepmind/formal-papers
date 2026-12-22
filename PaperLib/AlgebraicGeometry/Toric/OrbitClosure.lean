module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import TauCeti.Algebra.MonoidAlgebra.Face
public import TauCeti.Geometry.Toric.Algebraic.AffineScheme
public import TauCeti.Geometry.Toric.Algebraic.Cone.Sublattice

import TauCeti.Algebra.Group.UniqueProds.TorsionFree
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Finiteness
import TauCeti.Geometry.Toric.Algebraic.DualSemigroup.Separation

/-!
# Semigroup Faces, Orbit Closures, and Quotient Lattice Tori

On an affine toric chart $U_\sigma = \mathrm{Spec}\,R[S_\sigma]$ attached to an integral lattice
$i : N \to V$ and a pointed convex cone $\sigma \subseteq V$, each face $\tau \preceq \sigma$ cuts
out a perpendicular face $S_\sigma \cap \tau^\perp \subseteq S_\sigma$ of dual semigroup characters
vanishing on $\tau$. Killing all monomials with exponents outside $S_\sigma \cap \tau^\perp$ forms
the monomial orbit ideal $I_{\sigma,\tau}(R) \subseteq R[S_\sigma]$, whose quotient is canonically
$R[S_\sigma \cap \tau^\perp]$ and defines a closed immersion into $U_\sigma$.

When $\sigma$ is lattice-rational, $S_\sigma \cap \sigma^\perp$ identifies additively with the
character lattice $\mathrm{Hom}_{\mathbb{Z}}(N / N_\sigma, \mathbb{Z})$ of the torsion-free quotient
lattice $N / N_\sigma$ of rank $\mathrm{rk}_{\mathbb{Z}}(N) -
\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}(\sigma)$, and $\tau \mapsto S_\sigma \cap \tau^\perp$
is an order-reversing isomorphism between the face lattice of $\sigma$ and the lattice of
additively saturated submonoids (faces) of $S_\sigma$.

## Main declarations

- **Perpendicular submonoids and orbit ideals**: `TauCeti.Toric.dualSemigroupPerp`,
  `TauCeti.Toric.mem_dualSemigroupPerp_iff`, `TauCeti.Toric.dualSemigroupPerp_bot`,
  `TauCeti.Toric.dualSemigroupPerp_sup`, `TauCeti.Toric.dualSemigroupPerp_anti`,
  `TauCeti.Toric.orbitIdeal`, `TauCeti.Toric.single_mem_orbitIdeal_iff`,
  `TauCeti.Toric.mem_orbitIdeal_iff`, `TauCeti.Toric.orbitIdeal_bot`.
- **Add-saturation, quotient algebras, prime orbit ideals, and closed immersions**:
  `TauCeti.Toric.addSaturated_dualSemigroupPerp`, `TauCeti.Toric.dualSemigroupFace`,
  `TauCeti.Toric.orbitQuotientAlgEquiv`, `TauCeti.Toric.orbitIdeal_isPrime`,
  `TauCeti.Toric.orbitClosedImmersion`, `TauCeti.Toric.isClosedImmersion_orbitClosedImmersion`.
- **Quotient cone sublattice characters and rank formulas**:
  `TauCeti.Toric.quotientConeSublatticeCharEquiv`, `TauCeti.Toric.closedOrbitCoordinateAlgEquiv`,
  `TauCeti.Toric.finrank_coneSublattice_eq_finrank_span`,
  `TauCeti.Toric.finrank_quotient_coneSublattice_add_finrank_span`,
  `TauCeti.Toric.finrank_quotient_coneSublattice_char_add_finrank_span`.
- **Order-reversing face duality**:
  `TauCeti.Toric.IsLatticeRational.le_iff_dualSemigroupPerp_le`,
  `TauCeti.Toric.IsLatticeRational.le_iff_orbitIdeal_le`, `TauCeti.Toric.dualSemigroupFaceCone`,
  `TauCeti.Toric.IsLatticeRational.dualSemigroupFace_cone`,
  `TauCeti.Toric.dualSemigroupFaceOrderIso`.
- **Positive quadrant face, ideal, rank, and non-saturation witnesses**:
  `TauCeti.Toric.quadrantCone2`, `TauCeti.Toric.quadrantRay2Fst`, `TauCeti.Toric.quadrantRay2Snd`,
  `TauCeti.Toric.isFaceOf_quadrantCone2_iff`, `TauCeti.Toric.quadrantCone2_orbitIdeal_pairwise_ne`,
  `TauCeti.Toric.finrank_quotient_coneSublattice_quadrantCone2_faces`,
  `TauCeti.Toric.quadrantEvenRaySubmonoid`,
  `TauCeti.Toric.not_addSaturated_quadrantEvenRaySubmonoid`.

## References

* Ekaterina Nistiuk (Presnova), Yulia Zaitseva, *Root monoids and active algebraic groups*,
  arXiv:2510.16638 (2025) (source licensed under CC BY 4.0).
-/

public section

open AlgebraicGeometry CategoryTheory OrderDual

namespace TauCeti.Toric

/-! ### 1. Perpendicular Dual Semigroup Submonoids and Orbit Ideals -/

section PerpAndOrbitIdeal

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The perpendicular submonoid $S_\sigma \cap \tau^\perp \subseteq S_\sigma$ consisting of dual
semigroup characters whose real linear extensions vanish identically on $\tau$. -/
noncomputable def dualSemigroupPerp (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) : AddSubmonoid (dualSemigroup hi σ) where
  carrier := {m : dualSemigroup hi σ | ∀ y ∈ τ, hi.realCharacter (m : N →+ ℤ) y = 0}
  zero_mem' _ _ := by simp
  add_mem' {m₁ m₂} hm₁ hm₂ y hy := by
    rw [AddSubmonoid.coe_add, map_add, LinearMap.add_apply, hm₁ y hy, hm₂ y hy, add_zero]

/-- Definitional unfolding of the carrier of `dualSemigroupPerp hi σ τ`. -/
theorem dualSemigroupPerp_def (hi : IsIntegralLattice i) (σ τ : PointedCone ℝ V) :
    (dualSemigroupPerp hi σ τ : Set (dualSemigroup hi σ)) =
      {m : dualSemigroup hi σ | ∀ y ∈ τ, hi.realCharacter (m : N →+ ℤ) y = 0} :=
  (rfl)

/-- Membership in `dualSemigroupPerp hi σ τ` holds iff `hi.realCharacter m` vanishes on `τ`. -/
@[grind =]
theorem mem_dualSemigroupPerp_iff {hi : IsIntegralLattice i} {σ τ : PointedCone ℝ V}
    {m : dualSemigroup hi σ} :
    m ∈ dualSemigroupPerp hi σ τ ↔ ∀ y ∈ τ, hi.realCharacter (m : N →+ ℤ) y = 0 :=
  (Iff.rfl)

/-- Every character in $S_\sigma$ vanishes at the origin, so $S_\sigma \cap \{0\}^\perp =
S_\sigma$. -/
@[simp]
theorem dualSemigroupPerp_bot (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    dualSemigroupPerp hi σ ⊥ = ⊤ := by
  ext m
  simp [mem_dualSemigroupPerp_iff]

/-- Vanishing on $\tau_1 \sqcup \tau_2$ is equivalent to vanishing on both $\tau_1$ and $\tau_2$. -/
@[simp]
theorem dualSemigroupPerp_sup (hi : IsIntegralLattice i) (σ τ₁ τ₂ : PointedCone ℝ V) :
    dualSemigroupPerp hi σ (τ₁ ⊔ τ₂) =
      dualSemigroupPerp hi σ τ₁ ⊓ dualSemigroupPerp hi σ τ₂ := by
  ext m
  simp only [AddSubmonoid.mem_inf, mem_dualSemigroupPerp_iff]
  refine ⟨fun hm ↦ ⟨fun y hy ↦ hm y (Submodule.mem_sup_left hy),
    fun y hy ↦ hm y (Submodule.mem_sup_right hy)⟩, fun ⟨hm₁, hm₂⟩ y hy ↦ ?_⟩
  obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hy
  rw [map_add, hm₁ y₁ hy₁, hm₂ y₂ hy₂, add_zero]

/-- Enlarging $\tau$ shrinks its perpendicular submonoid $S_\sigma \cap \tau^\perp$. -/
@[gcongr]
theorem dualSemigroupPerp_anti (hi : IsIntegralLattice i) (σ : PointedCone ℝ V)
    {τ₁ τ₂ : PointedCone ℝ V} (h : τ₁ ≤ τ₂) :
    dualSemigroupPerp hi σ τ₂ ≤ dualSemigroupPerp hi σ τ₁ :=
  fun _ hm y hy ↦ hm y (h hy)

/-- The assignment $\tau \mapsto S_\sigma \cap \tau^\perp$ is antitone in $\tau$. -/
theorem dualSemigroupPerp_antitone (hi : IsIntegralLattice i) (σ : PointedCone ℝ V) :
    Antitone (dualSemigroupPerp hi σ) :=
  fun _ _ h ↦ dualSemigroupPerp_anti hi σ h

/-- When $\tau \le \sigma$, the perpendicular submonoid $S_\sigma \cap \tau^\perp$ is additively
saturated (a semigroup face) inside $S_\sigma$: if $m_1 + m_2$ vanishes on $\tau$, nonnegativity of
$m_1$ and $m_2$ on $\sigma \supseteq \tau$ forces both $m_1$ and $m_2$ to vanish on $\tau$. -/
theorem addSaturated_dualSemigroupPerp (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    (dualSemigroupPerp hi σ τ).AddSaturated :=
  AddSubmonoid.AddSaturated.of_left fun m₁ m₂ hm y hy ↦ by
    have hsum : hi.realCharacter (m₁ : N →+ ℤ) y + hi.realCharacter (m₂ : N →+ ℤ) y = 0 := by
      simpa [AddSubmonoid.coe_add, map_add, LinearMap.add_apply] using hm y hy
    exact ((add_eq_zero_iff_of_nonneg ((mem_dualSemigroup hi _).mp m₁.property (hτσ hy))
      ((mem_dualSemigroup hi _).mp m₂.property (hτσ hy))).mp hsum).1

/-- The perpendicular submonoid $S_\sigma \cap \tau^\perp$ of a subcone $\tau \le \sigma$, bundled
as a saturated additive submonoid (face) of $S_\sigma$. -/
noncomputable def dualSemigroupFace (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) : SaturatedAddSubmonoid (dualSemigroup hi σ) where
  toAddSubmonoid := dualSemigroupPerp hi σ τ
  addSaturated := addSaturated_dualSemigroupPerp hi hτσ

/-- Definitional unfolding of `dualSemigroupFace hi hτσ`. -/
theorem dualSemigroupFace_def (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    dualSemigroupFace hi hτσ =
      { toAddSubmonoid := dualSemigroupPerp hi σ τ
        addSaturated := addSaturated_dualSemigroupPerp hi hτσ } :=
  (rfl)

/-- Underlying additive submonoid of `dualSemigroupFace hi hτσ`. -/
@[simp]
theorem toAddSubmonoid_dualSemigroupFace (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    (dualSemigroupFace hi hτσ).toAddSubmonoid = dualSemigroupPerp hi σ τ :=
  (rfl)

/-- Membership in `dualSemigroupFace hi hτσ` holds iff `hi.realCharacter m` vanishes on `τ`. -/
@[grind =]
theorem mem_dualSemigroupFace_iff {hi : IsIntegralLattice i}
    {σ τ : PointedCone ℝ V} {hτσ : τ ≤ σ} {m : dualSemigroup hi σ} :
    m ∈ dualSemigroupFace hi hτσ ↔ ∀ y ∈ τ, hi.realCharacter (m : N →+ ℤ) y = 0 :=
  (Iff.rfl)

/-- The monomial orbit ideal $I_{\sigma,\tau}(R) \subseteq R[S_\sigma]$ generated by all monomials
with exponent outside $S_\sigma \cap \tau^\perp$. -/
noncomputable def orbitIdeal (R : Type*) [CommSemiring R] (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) : Ideal (AddMonoidAlgebra R (dualSemigroup hi σ)) :=
  (dualSemigroupPerp hi σ τ).faceIdeal R

/-- Definitional unfolding of `orbitIdeal R hi σ τ`. -/
theorem orbitIdeal_def (R : Type*) [CommSemiring R] (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) :
    orbitIdeal R hi σ τ = (dualSemigroupPerp hi σ τ).faceIdeal R :=
  (rfl)

/-- When $\tau \le \sigma$, a single monomial $r \chi^m \in R[S_\sigma]$ belongs to
$I_{\sigma,\tau}(R)$ if and only if $r = 0$ or $m$ does not vanish identically on $\tau$. -/
@[grind =]
theorem single_mem_orbitIdeal_iff (R : Type*) [CommSemiring R] (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) (m : dualSemigroup hi σ) (r : R) :
    AddMonoidAlgebra.single m r ∈ orbitIdeal R hi σ τ ↔
      r = 0 ∨ ¬ ∀ y ∈ τ, hi.realCharacter (m : N →+ ℤ) y = 0 := by
  rw [orbitIdeal_def,
    (dualSemigroupPerp hi σ τ).single_mem_faceIdeal_iff (addSaturated_dualSemigroupPerp hi hτσ),
    mem_dualSemigroupPerp_iff]

/-- When $\tau \le \sigma$, an element $p \in R[S_\sigma]$ belongs to $I_{\sigma,\tau}(R)$ if and
only if every coefficient of $p$ supported on $S_\sigma \cap \tau^\perp$ vanishes. -/
theorem mem_orbitIdeal_iff (R : Type*) [CommSemiring R] (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) (p : AddMonoidAlgebra R (dualSemigroup hi σ)) :
    p ∈ orbitIdeal R hi σ τ ↔
      ∀ m : dualSemigroupPerp hi σ τ, p.coeff (m : dualSemigroup hi σ) = 0 :=
  (dualSemigroupPerp hi σ τ).mem_faceIdeal_iff (addSaturated_dualSemigroupPerp hi hτσ) p

/-- At the origin face $\tau = \{0\}$, no monomial lies outside $S_\sigma \cap \{0\}^\perp =
S_\sigma$, so $I_{\sigma,\{0\}}(R) = (0)$. -/
@[simp]
theorem orbitIdeal_bot (R : Type*) [CommSemiring R] (hi : IsIntegralLattice i)
    (σ : PointedCone ℝ V) :
    orbitIdeal R hi σ ⊥ = ⊥ := by
  rw [orbitIdeal_def, dualSemigroupPerp_bot, AddSubmonoid.faceIdeal_def]
  simp

end PerpAndOrbitIdeal

/-! ### 2. Orbit Quotient Algebras, Primality, Closed Immersions, and Quotient Tori -/

section QuotientAndPrime

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

private theorem uniqueSums_dualSemigroupPerp (hi : IsIntegralLattice i)
    (σ τ : PointedCone ℝ V) : UniqueSums (dualSemigroupPerp hi σ τ) := by
  let _ : HasUniqueDiv (N →+ ℤ) :=
    { nsmul_right_injective {_} hn _ _ h := DFunLike.ext _ _ fun x ↦
        nsmul_right_injective hn (by simpa using DFunLike.congr_fun h x) }
  let f : dualSemigroupPerp hi σ τ →+ (N →+ ℤ) :=
    (dualSemigroup hi σ).subtype.comp (dualSemigroupPerp hi σ τ).subtype
  exact UniqueSums.of_injective_addHom f.toAddHom
    (Subtype.val_injective.comp Subtype.val_injective) inferInstance

/-- Over a nontrivial commutative semiring with no zero divisors, the orbit ideal
$I_{\sigma,\tau}(R)$ of any subcone $\tau \le \sigma$ is prime. -/
theorem orbitIdeal_isPrime (R : Type*) [CommSemiring R] [NoZeroDivisors R] [Nontrivial R]
    (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    (orbitIdeal R hi σ τ).IsPrime := by
  let _ : UniqueSums (dualSemigroupPerp hi σ τ) := uniqueSums_dualSemigroupPerp hi σ τ
  exact (dualSemigroupPerp hi σ τ).faceIdeal_isPrime (addSaturated_dualSemigroupPerp hi hτσ)

/-- For any commutative ring $R$ and subcone $\tau \le \sigma$, restriction of coefficients to
$S_\sigma \cap \tau^\perp$ induces an $R$-algebra isomorphism
$R[S_\sigma] / I_{\sigma,\tau}(R) \simeq_R R[S_\sigma \cap \tau^\perp]$. -/
noncomputable def orbitQuotientAlgEquiv (R : Type*) [CommRing R] (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    (AddMonoidAlgebra R (dualSemigroup hi σ) ⧸ orbitIdeal R hi σ τ) ≃ₐ[R]
      AddMonoidAlgebra R (dualSemigroupPerp hi σ τ) :=
  (dualSemigroupPerp hi σ τ).faceQuotientEquiv (addSaturated_dualSemigroupPerp hi hτσ)

/-- Forward action of `orbitQuotientAlgEquiv` on a quotient class is face restriction. -/
@[simp]
theorem orbitQuotientAlgEquiv_mk (R : Type*) [CommRing R] (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) (p : AddMonoidAlgebra R (dualSemigroup hi σ)) :
    orbitQuotientAlgEquiv R hi hτσ (Ideal.Quotient.mk (orbitIdeal R hi σ τ) p) =
      (dualSemigroupPerp hi σ τ).faceRestriction (addSaturated_dualSemigroupPerp hi hτσ) R p :=
  (dualSemigroupPerp hi σ τ).faceQuotientEquiv_mk (addSaturated_dualSemigroupPerp hi hτσ) p

/-- Inverse action of `orbitQuotientAlgEquiv` maps an element of $R[S_\sigma \cap \tau^\perp]$ to
its quotient class in $R[S_\sigma] / I_{\sigma,\tau}(R)$. -/
@[simp]
theorem orbitQuotientAlgEquiv_symm_apply (R : Type*) [CommRing R] (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) (p : AddMonoidAlgebra R (dualSemigroupPerp hi σ τ)) :
    (orbitQuotientAlgEquiv R hi hτσ).symm p =
      Ideal.Quotient.mk (orbitIdeal R hi σ τ) (AddMonoidAlgebra.mapDomain Subtype.val p) :=
  (dualSemigroupPerp hi σ τ).faceQuotientEquiv_symm_apply (addSaturated_dualSemigroupPerp hi hτσ) p

end QuotientAndPrime

section ClosedImmersion

universe u

variable {N : Type u} {V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- The closed immersion $\mathrm{Spec}\,\mathbb{C}[S_\sigma \cap \tau^\perp] \hookrightarrow
U_\sigma$ of the affine orbit closure associated with a subcone $\tau \le \sigma$, induced by face
restriction composed with the multiplicative-to-additive coordinate identification on
$\mathbb{C}[S_\sigma]$. -/
noncomputable def orbitClosedImmersion (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hτσ : τ ≤ σ) :
    Spec (.of (AddMonoidAlgebra ℂ (dualSemigroupPerp hi σ τ))) ⟶ affineToricScheme hi σ :=
  Spec.map (CommRingCat.ofHom
    (((dualSemigroupPerp hi σ τ).faceRestriction (addSaturated_dualSemigroupPerp hi hτσ) ℂ).comp
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
        (dualSemigroup hi σ)).symm.toAlgHom).toRingHom)

/-- Definitional unfolding of `orbitClosedImmersion hi hτσ`. -/
theorem orbitClosedImmersion_def (hi : IsIntegralLattice i) {σ τ : PointedCone ℝ V}
    (hτσ : τ ≤ σ) :
    orbitClosedImmersion hi hτσ =
      Spec.map (CommRingCat.ofHom
        (((dualSemigroupPerp hi σ τ).faceRestriction
          (addSaturated_dualSemigroupPerp hi hτσ) ℂ).comp
            (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ
              (dualSemigroup hi σ)).symm.toAlgHom).toRingHom) :=
  (rfl)

/-- The morphism `orbitClosedImmersion` is a closed immersion of schemes. -/
instance isClosedImmersion_orbitClosedImmersion (hi : IsIntegralLattice i)
    {σ τ : PointedCone ℝ V} (hτσ : τ ≤ σ) :
    IsClosedImmersion (orbitClosedImmersion hi hτσ) :=
  IsClosedImmersion.spec_of_surjective _
    (((dualSemigroupPerp hi σ τ).faceRestriction_surjective
      (addSaturated_dualSemigroupPerp hi hτσ)).comp
      (AddMonoidAlgebra.toMultiplicativeAlgEquiv ℂ ℂ (dualSemigroup hi σ)).symm.surjective)

end ClosedImmersion

section QuotientSublatticeTorus

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- For a lattice-rational cone $\sigma$, precomposition with the quotient map
$\pi_\sigma : N \twoheadrightarrow N / N_\sigma$ identifies the character lattice of $N / N_\sigma$
additively with the self-perpendicular submonoid $S_\sigma \cap \sigma^\perp$. -/
noncomputable def quotientConeSublatticeCharEquiv (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    ((N ⧸ coneSublattice i σ) →+ ℤ) ≃+ dualSemigroupPerp hi σ σ where
  toFun m := ⟨⟨m.comp (QuotientAddGroup.mk' (coneSublattice i σ)),
      hσ.comp_mk'_mem_dualSemigroup hi m⟩,
    fun _ hy ↦ hσ.realCharacter_comp_mk'_eq_zero hi m hy⟩
  invFun m := QuotientAddGroup.lift (coneSublattice i σ) (m.val : N →+ ℤ)
    ((hσ.forall_realCharacter_eq_zero_iff_coneSublattice_le_ker hi m.val).mp
      (mem_dualSemigroupPerp_iff.mp m.property))
  left_inv m := AddMonoidHom.ext fun q ↦ by
    obtain ⟨n, rfl⟩ := QuotientAddGroup.mk'_surjective (coneSublattice i σ) q
    rfl
  right_inv _ := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Underlying element of `dualSemigroup hi σ` for `quotientConeSublatticeCharEquiv hi hσ m`. -/
@[simp]
theorem quotientConeSublatticeCharEquiv_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (m : (N ⧸ coneSublattice i σ) →+ ℤ) :
    (quotientConeSublatticeCharEquiv hi hσ m : dualSemigroup hi σ) =
      ⟨m.comp (QuotientAddGroup.mk' (coneSublattice i σ)),
        hσ.comp_mk'_mem_dualSemigroup hi m⟩ :=
  (rfl)

/-- Pointwise evaluation of `quotientConeSublatticeCharEquiv hi hσ m` at a lattice element `n`. -/
theorem coe_quotientConeSublatticeCharEquiv_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (m : (N ⧸ coneSublattice i σ) →+ ℤ) (n : N) :
    ((quotientConeSublatticeCharEquiv hi hσ m : dualSemigroup hi σ) : N →+ ℤ) n =
      m (QuotientAddGroup.mk' (coneSublattice i σ) n) :=
  (rfl)

/-- Pointwise evaluation of `(quotientConeSublatticeCharEquiv hi hσ).symm m` on a coset of `n`. -/
@[simp]
theorem quotientConeSublatticeCharEquiv_symm_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (m : dualSemigroupPerp hi σ σ) (n : N) :
    (quotientConeSublatticeCharEquiv hi hσ).symm m (n : N ⧸ coneSublattice i σ) =
      (m.val : N →+ ℤ) n :=
  (rfl)

/-- For a lattice-rational cone $\sigma$ and any commutative ring $R$, the quotient algebra
$R[S_\sigma] / I_{\sigma,\sigma}(R)$ of the minimal closed torus orbit in $U_\sigma$ is
canonically isomorphic as an $R$-algebra to the character group algebra
$R[\mathrm{Hom}_{\mathbb{Z}}(N / N_\sigma, \mathbb{Z})]$. -/
noncomputable def closedOrbitCoordinateAlgEquiv (R : Type*) [CommRing R]
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    (AddMonoidAlgebra R (dualSemigroup hi σ) ⧸ orbitIdeal R hi σ σ) ≃ₐ[R]
      AddMonoidAlgebra R ((N ⧸ coneSublattice i σ) →+ ℤ) :=
  (orbitQuotientAlgEquiv R hi le_rfl).trans
    (AddMonoidAlgebra.domCongr R R (quotientConeSublatticeCharEquiv hi hσ).symm)

/-- Action of `closedOrbitCoordinateAlgEquiv` on a monomial with exponent in
`dualSemigroupPerp hi σ σ`. -/
@[simp]
theorem closedOrbitCoordinateAlgEquiv_mk_single_mem (R : Type*) [CommRing R]
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (m : dualSemigroupPerp hi σ σ) (r : R) :
    closedOrbitCoordinateAlgEquiv R hi hσ
        (Ideal.Quotient.mk (orbitIdeal R hi σ σ)
          (AddMonoidAlgebra.single (m : dualSemigroup hi σ) r)) =
      AddMonoidAlgebra.single ((quotientConeSublatticeCharEquiv hi hσ).symm m) r := by
  simp [closedOrbitCoordinateAlgEquiv]

/-- Action of `closedOrbitCoordinateAlgEquiv` kills monomials outside `dualSemigroupPerp hi σ σ`. -/
@[simp]
theorem closedOrbitCoordinateAlgEquiv_mk_single_of_notMem (R : Type*) [CommRing R]
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    {m : dualSemigroup hi σ} (hm : m ∉ dualSemigroupPerp hi σ σ) (r : R) :
    closedOrbitCoordinateAlgEquiv R hi hσ
        (Ideal.Quotient.mk (orbitIdeal R hi σ σ) (AddMonoidAlgebra.single m r)) = 0 := by
  simp [closedOrbitCoordinateAlgEquiv, hm]

/-- Inverse action of `closedOrbitCoordinateAlgEquiv` on a single quotient-character monomial. -/
@[simp]
theorem closedOrbitCoordinateAlgEquiv_symm_single (R : Type*) [CommRing R]
    (hi : IsIntegralLattice i) {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (m : (N ⧸ coneSublattice i σ) →+ ℤ) (r : R) :
    (closedOrbitCoordinateAlgEquiv R hi hσ).symm (AddMonoidAlgebra.single m r) =
      Ideal.Quotient.mk (orbitIdeal R hi σ σ)
        (AddMonoidAlgebra.single (quotientConeSublatticeCharEquiv hi hσ m : dualSemigroup hi σ)
          r) := by
  simp [closedOrbitCoordinateAlgEquiv]

/-- For a lattice-rational cone $\sigma$ in an integral lattice $i : N \to V$, the $\mathbb{Z}$-rank
of the saturated cone sublattice $N_\sigma$ equals $\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}
(\sigma)$. -/
theorem finrank_coneSublattice_eq_finrank_span (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    Module.finrank ℤ (coneSublattice i σ) = Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) :=
  hσ.finrank_coneSublattice hi

/-- For a lattice-rational cone $\sigma$ in an integral lattice $i : N \to V$, the rank of the
quotient lattice $N / N_\sigma$ plus $\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}(\sigma)$ equals
the rank of $N$. -/
theorem finrank_quotient_coneSublattice_add_finrank_span (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    Module.finrank ℤ (N ⧸ coneSublattice i σ) +
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℤ N := by
  classical
  let _ := hi.free; let _ := hi.finite
  let L : Submodule ℤ N := (coneSublattice i σ).toIntSubmodule
  let Q := N ⧸ coneSublattice i σ
  let π : N →ₗ[ℤ] Q := (QuotientAddGroup.mk' (coneSublattice i σ)).toIntLinearMap
  have hπ : Function.Surjective π := QuotientAddGroup.mk'_surjective _
  have _ : Module.Finite ℤ Q := Module.Finite.of_surjective π hπ
  let bQ := Module.Free.chooseBasis ℤ Q
  let sec : Q →ₗ[ℤ] N := bQ.constr ℤ fun j ↦ Classical.choose (hπ (bQ j))
  have hsec : ∀ q : Q, π (sec q) = q :=
    LinearMap.congr_fun (bQ.ext fun j ↦ by simp [sec, Classical.choose_spec (hπ (bQ j))] :
      π.comp sec = LinearMap.id)
  let e : (Q × L) ≃ₗ[ℤ] N :=
    { toFun p := sec p.1 + p.2.val
      map_add' _ _ := by simp [add_add_add_comm]
      map_smul' _ _ := by simp [smul_add]
      invFun n := (π n, ⟨n - sec (π n), (QuotientAddGroup.eq_zero_iff _).mp <| by
        change π (n - sec (π n)) = 0; rw [map_sub, hsec, sub_self]⟩)
      left_inv p := by
        have hp2 : π p.2.val = 0 := (QuotientAddGroup.eq_zero_iff p.2.val).mpr p.2.property
        ext <;> simp [π, map_add, hsec, hp2]
      right_inv _ := by simp }
  rw [← finrank_coneSublattice_eq_finrank_span hi hσ]
  exact (Module.finrank_prod (R := ℤ) (M := Q) (M' := L)).symm.trans e.finrank_eq

/-- For a lattice-rational cone $\sigma$ in an integral lattice $i : N \to V$, the rank of the
character lattice $\mathrm{Hom}_{\mathbb{Z}}(N / N_\sigma, \mathbb{Z})$ of the closed orbit torus
plus $\dim_{\mathbb{R}}\mathrm{span}_{\mathbb{R}}(\sigma)$ equals $\mathrm{rk}_{\mathbb{Z}}(N)$. -/
theorem finrank_quotient_coneSublattice_char_add_finrank_span (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    Module.finrank ℤ ((N ⧸ coneSublattice i σ) →+ ℤ) +
      Module.finrank ℝ (Submodule.span ℝ (σ : Set V)) = Module.finrank ℤ N := by
  classical
  let _ := hi.finite
  let Q := N ⧸ coneSublattice i σ
  have _ : Module.Finite ℤ Q :=
    Module.Finite.of_surjective (QuotientAddGroup.mk' _).toIntLinearMap
      (QuotientAddGroup.mk'_surjective _)
  let bQ := Module.Free.chooseBasis ℤ Q
  let e : (Q →+ ℤ) ≃ₗ[ℤ] (Module.Free.ChooseBasisIndex ℤ Q → ℤ) :=
    (addMonoidHomLequivInt ℤ).trans bQ.dualBasis.equivFun
  rw [e.finrank_eq, Module.finrank_fintype_fun_eq_card, ← Module.finrank_eq_card_chooseBasisIndex]
  exact finrank_quotient_coneSublattice_add_finrank_span hi hσ

end QuotientSublatticeTorus

/-! ### 3. Order-Reversing Face Duality and Orbit Ideal Inclusion -/

section FaceOrderDuality

variable {N V : Type*} [AddCommGroup N] [AddCommGroup V] [Module ℝ V] {i : N →+ V}

/-- For faces $\tau_1, \tau_2 \preceq \sigma$ of a lattice-rational cone $\sigma$, cone inclusion
$\tau_1 \le \tau_2$ is equivalent to reverse inclusion $S_\sigma \cap \tau_2^\perp \le
S_\sigma \cap \tau_1^\perp$ of perpendicular dual semigroup faces. -/
theorem IsLatticeRational.le_iff_dualSemigroupPerp_le (hi : IsIntegralLattice i)
    {σ τ₁ τ₂ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (hτ₁ : τ₁.IsFaceOf σ) (hτ₂ : τ₂.IsFaceOf σ) :
    τ₁ ≤ τ₂ ↔ dualSemigroupPerp hi σ τ₂ ≤ dualSemigroupPerp hi σ τ₁ := by
  refine ⟨dualSemigroupPerp_anti hi σ, fun hle ↦ ?_⟩
  obtain ⟨m, hmσ, hcut⟩ := hσ.exists_mem_dualSemigroup_inf_ker_eq hi hτ₂
  have hm₂ : (⟨m, hmσ⟩ : dualSemigroup hi σ) ∈ dualSemigroupPerp hi σ τ₂ :=
    mem_dualSemigroupPerp_iff.mpr fun y hy ↦ (hcut ▸ hy).2
  have hm₁ := mem_dualSemigroupPerp_iff.mp (hle hm₂)
  exact fun y hy ↦ hcut ▸ ⟨hτ₁.le hy, hm₁ y hy⟩

/-- Two faces of a lattice-rational cone coincide if and only if their perpendicular dual semigroup
faces coincide. -/
theorem IsLatticeRational.dualSemigroupPerp_eq_iff (hi : IsIntegralLattice i)
    {σ τ₁ τ₂ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (hτ₁ : τ₁.IsFaceOf σ) (hτ₂ : τ₂.IsFaceOf σ) :
    dualSemigroupPerp hi σ τ₁ = dualSemigroupPerp hi σ τ₂ ↔ τ₁ = τ₂ := by
  rw [le_antisymm_iff, ← hσ.le_iff_dualSemigroupPerp_le hi hτ₂ hτ₁,
    ← hσ.le_iff_dualSemigroupPerp_le hi hτ₁ hτ₂, and_comm, ← le_antisymm_iff]

/-- Over any nontrivial commutative semiring $R$, inclusion $\tau_1 \le \tau_2$ of faces of a
lattice-rational cone $\sigma$ is equivalent to inclusion $I_{\sigma,\tau_1}(R) \le
I_{\sigma,\tau_2}(R)$ of their monomial orbit ideals. -/
theorem IsLatticeRational.le_iff_orbitIdeal_le (R : Type*) [CommSemiring R] [Nontrivial R]
    (hi : IsIntegralLattice i) {σ τ₁ τ₂ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (hτ₁ : τ₁.IsFaceOf σ) (hτ₂ : τ₂.IsFaceOf σ) :
    τ₁ ≤ τ₂ ↔ orbitIdeal R hi σ τ₁ ≤ orbitIdeal R hi σ τ₂ := by
  rw [orbitIdeal_def, orbitIdeal_def,
    AddSubmonoid.faceIdeal_le_faceIdeal_iff (R := R) (dualSemigroupPerp hi σ τ₁)
      (dualSemigroupPerp hi σ τ₂) (addSaturated_dualSemigroupPerp hi hτ₂.le),
    ← hσ.le_iff_dualSemigroupPerp_le hi hτ₁ hτ₂]

/-- Over any nontrivial commutative semiring $R$, two faces of a lattice-rational cone coincide if
and only if their monomial orbit ideals coincide. -/
theorem IsLatticeRational.orbitIdeal_eq_iff (R : Type*) [CommSemiring R] [Nontrivial R]
    (hi : IsIntegralLattice i) {σ τ₁ τ₂ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (hτ₁ : τ₁.IsFaceOf σ) (hτ₂ : τ₂.IsFaceOf σ) :
    orbitIdeal R hi σ τ₁ = orbitIdeal R hi σ τ₂ ↔ τ₁ = τ₂ := by
  rw [le_antisymm_iff, ← hσ.le_iff_orbitIdeal_le R hi hτ₁ hτ₂,
    ← hσ.le_iff_orbitIdeal_le R hi hτ₂ hτ₁, ← le_antisymm_iff]

/-- The face $\sigma \cap F^\perp \preceq \sigma$ cut out inside $\sigma$ by the common vanishing
of all characters in an additively saturated submonoid $F \subseteq S_\sigma$. -/
noncomputable def dualSemigroupFaceCone (hi : IsIntegralLattice i) {σ : PointedCone ℝ V}
    (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) : σ.Face where
  carrier := {x : V | x ∈ σ ∧ ∀ m ∈ F, hi.realCharacter (m : N →+ ℤ) x = 0}
  zero_mem' := ⟨σ.zero_mem, fun _ _ ↦ by simp⟩
  add_mem' {x y} hx hy := ⟨σ.add_mem hx.1 hy.1, fun m hm ↦ by simp [hx.2 m hm, hy.2 m hm]⟩
  smul_mem' c {x} hx := ⟨σ.smul_mem c.val_nonneg hx.1, fun m hm ↦ by
    rw [← Nonneg.coe_smul, map_smul, hx.2 m hm, smul_zero]⟩
  isFaceOf := ⟨fun _ hx ↦ hx.1, fun {x y a} hx hy ha hxy ↦ ⟨hx, fun m hm ↦ by
    have hsum : a * hi.realCharacter (m : N →+ ℤ) x + hi.realCharacter (m : N →+ ℤ) y = 0 := by
      simpa [map_add, map_smul, smul_eq_mul] using hxy.2 m hm
    have hax : a * hi.realCharacter (m : N →+ ℤ) x = 0 :=
      ((add_eq_zero_iff_of_nonneg (mul_nonneg ha.le ((mem_dualSemigroup hi _).mp m.property hx))
        ((mem_dualSemigroup hi _).mp m.property hy)).mp hsum).1
    exact (mul_eq_zero.mp hax).resolve_left ha.ne'⟩⟩

/-- Membership in `dualSemigroupFaceCone hi F` holds iff `x ∈ σ` and every character in `F`
vanishes on `x`. -/
@[grind =]
theorem mem_dualSemigroupFaceCone_iff {hi : IsIntegralLattice i} {σ : PointedCone ℝ V}
    {F : SaturatedAddSubmonoid (dualSemigroup hi σ)} {x : V} :
    x ∈ dualSemigroupFaceCone hi F ↔
      x ∈ σ ∧ ∀ m ∈ F, hi.realCharacter (m : N →+ ℤ) x = 0 :=
  (Iff.rfl)

/-- For a lattice-rational cone $\sigma$, every additively saturated submonoid $F$ of $S_\sigma$ is
recovered as the perpendicular face of `dualSemigroupFaceCone hi F`, via Gordan's lemma and face
localization. -/
theorem IsLatticeRational.dualSemigroupFace_cone (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) :
    dualSemigroupFace hi (dualSemigroupFaceCone hi F).isFaceOf.le = F := by
  classical
  obtain ⟨S₀, hS₀, hfin⟩ :=
    (AddSubmonoid.fg_iff ⊤).mp (AddMonoid.fg_def.mp (hσ.fg_dualSemigroup hi))
  let S : Finset (dualSemigroup hi σ) := hfin.toFinset
  have hS : AddSubmonoid.closure (S : Set (dualSemigroup hi σ)) = ⊤ := by simpa [S] using hS₀
  let SF : Finset (dualSemigroup hi σ) := S.filter (· ∈ F)
  let u : dualSemigroup hi σ := ∑ g ∈ SF, g
  have huF : u ∈ F := sum_mem fun g hg ↦ (Finset.mem_filter.mp hg).2
  have hF_closure : F.toAddSubmonoid ≤ AddSubmonoid.closure (SF : Set (dualSemigroup hi σ)) := by
    intro v hv
    have hvtop : v ∈ AddSubmonoid.closure (S : Set (dualSemigroup hi σ)) :=
      hS ▸ AddSubmonoid.mem_top v
    induction hvtop using AddSubmonoid.closure_induction with
    | mem g hg => exact AddSubmonoid.subset_closure (Finset.mem_filter.mpr ⟨hg, hv⟩)
    | zero => exact zero_mem _
    | add a b _ _ ha hb => exact add_mem (ha (F.addSaturated hv).1) (hb (F.addSaturated hv).2)
  have hker : σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter (u : N →+ ℤ))) =
      (dualSemigroupFaceCone hi F).toPointedCone := by
    ext y
    simp only [Submodule.mem_inf, PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker,
      PointedCone.Face.mem_toPointedCone, mem_dualSemigroupFaceCone_iff]
    refine ⟨fun ⟨hyσ, hyu⟩ ↦ ⟨hyσ, fun w hw ↦ ?_⟩, fun ⟨hyσ, hyF⟩ ↦ ⟨hyσ, hyF u huF⟩⟩
    let φy : dualSemigroup hi σ →+ ℝ :=
      AddMonoidHom.mk' (fun g ↦ hi.realCharacter (g : N →+ ℤ) y) fun _ _ ↦ by simp
    have hsum : ∑ g ∈ SF, hi.realCharacter (g : N →+ ℤ) y = 0 := by
      have hφ : φy (∑ g ∈ SF, g) = 0 := hyu
      simpa [φy, map_sum] using hφ
    have hg0 : ∀ g ∈ SF, hi.realCharacter (g : N →+ ℤ) y = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun g _ ↦
        (mem_dualSemigroup hi _).mp g.property hyσ).mp hsum
    have hcl : w ∈ AddSubmonoid.closure (SF : Set (dualSemigroup hi σ)) := hF_closure hw
    clear hw
    induction hcl using AddSubmonoid.closure_induction with
    | mem g hg => exact hg0 g hg
    | zero => simp
    | add _ _ _ _ ha hb => rw [AddSubmonoid.coe_add, map_add, LinearMap.add_apply, ha, hb, add_zero]
  refine SaturatedAddSubmonoid.ext' fun m ↦ ?_
  rw [mem_dualSemigroupFace_iff]
  refine ⟨fun hm ↦ ?_, fun hm y hy ↦ (mem_dualSemigroupFaceCone_iff.mp hy).2 m hm⟩
  have hneg : -(m : N →+ ℤ) ∈ dualSemigroup hi
      (σ ⊓ PointedCone.ofSubmodule (LinearMap.ker (hi.realCharacter (u : N →+ ℤ)))) := by
    rw [hker, mem_dualSemigroup]; intro y hy; simp [hm y hy]
  obtain ⟨k, hk⟩ := exists_add_nsmul_mem_dualSemigroup hi hσ.fg u.property hneg
  let w : dualSemigroup hi σ := ⟨-(m : N →+ ℤ) + k • (u : N →+ ℤ), hk⟩
  have hmw : m + w = k • u := by ext n; simp [w]
  exact (F.addSaturated (hmw ▸ nsmul_mem huF k)).1

/-- Every face $F \subseteq S_\sigma$ of the dual semigroup of a lattice-rational cone $\sigma$ is
of the form $S_\sigma \cap \tau^\perp$ for a unique face $\tau \preceq \sigma$. -/
theorem IsLatticeRational.existsUnique_face_dualSemigroupFace_eq (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (F : SaturatedAddSubmonoid (dualSemigroup hi σ)) :
    ∃! τ : σ.Face, dualSemigroupFace hi τ.isFaceOf.le = F := by
  refine ⟨dualSemigroupFaceCone hi F, hσ.dualSemigroupFace_cone hi F, fun τ hτ ↦ ?_⟩
  have hperp : dualSemigroupPerp hi σ τ.toPointedCone =
      dualSemigroupPerp hi σ (dualSemigroupFaceCone hi F).toPointedCone :=
    congrArg SaturatedAddSubmonoid.toAddSubmonoid (hτ.trans (hσ.dualSemigroupFace_cone hi F).symm)
  have hcone := (hσ.dualSemigroupPerp_eq_iff hi τ.isFaceOf
    (dualSemigroupFaceCone hi F).isFaceOf).mp hperp
  exact PointedCone.Face.ext fun x ↦ SetLike.ext_iff.mp hcone x

/-- The order-reversing isomorphism $\tau \mapsto S_\sigma \cap \tau^\perp$ between the face lattice
of a lattice-rational cone $\sigma$ and the lattice of additively saturated submonoids (faces) of
its dual semigroup $S_\sigma$. -/
noncomputable def dualSemigroupFaceOrderIso (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) :
    σ.Face ≃o (SaturatedAddSubmonoid (dualSemigroup hi σ))ᵒᵈ where
  toFun τ := toDual (dualSemigroupFace hi τ.isFaceOf.le)
  invFun F := dualSemigroupFaceCone hi (ofDual F)
  left_inv τ :=
    ((hσ.existsUnique_face_dualSemigroupFace_eq hi (dualSemigroupFace hi τ.isFaceOf.le)).unique rfl
      (hσ.dualSemigroupFace_cone hi _)).symm
  right_inv F := congrArg toDual (hσ.dualSemigroupFace_cone hi (ofDual F))
  map_rel_iff' {τ₁ τ₂} := by
    change dualSemigroupFace hi τ₂.isFaceOf.le ≤ dualSemigroupFace hi τ₁.isFaceOf.le ↔ τ₁ ≤ τ₂
    rw [← PointedCone.Face.toPointedCone_le_toPointedCone,
      hσ.le_iff_dualSemigroupPerp_le hi τ₁.isFaceOf τ₂.isFaceOf]
    rfl

/-- Evaluation of `dualSemigroupFaceOrderIso hi hσ` on a cone face `τ`. -/
@[simp]
theorem dualSemigroupFaceOrderIso_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    dualSemigroupFaceOrderIso hi hσ τ = toDual (dualSemigroupFace hi τ.isFaceOf.le) :=
  (rfl)

/-- Underlying perpendicular submonoid of `dualSemigroupFaceOrderIso hi hσ τ`. -/
theorem toAddSubmonoid_ofDual_dualSemigroupFaceOrderIso_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ) (τ : σ.Face) :
    (ofDual (dualSemigroupFaceOrderIso hi hσ τ)).toAddSubmonoid =
      dualSemigroupPerp hi σ τ.toPointedCone :=
  (rfl)

/-- Inverse of `dualSemigroupFaceOrderIso hi hσ` sends a dual face `F` to
`dualSemigroupFaceCone hi (ofDual F)`. -/
@[simp]
theorem dualSemigroupFaceOrderIso_symm_apply (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (F : (SaturatedAddSubmonoid (dualSemigroup hi σ))ᵒᵈ) :
    (dualSemigroupFaceOrderIso hi hσ).symm F = dualSemigroupFaceCone hi (ofDual F) :=
  (rfl)

/-- Membership criterion for `(dualSemigroupFaceOrderIso hi hσ).symm F`. -/
theorem mem_dualSemigroupFaceOrderIso_symm_iff (hi : IsIntegralLattice i)
    {σ : PointedCone ℝ V} (hσ : IsLatticeRational i σ)
    (F : (SaturatedAddSubmonoid (dualSemigroup hi σ))ᵒᵈ) (x : V) :
    x ∈ (dualSemigroupFaceOrderIso hi hσ).symm F ↔
      x ∈ σ ∧ ∀ m ∈ ofDual F, hi.realCharacter (m : N →+ ℤ) x = 0 :=
  (Iff.rfl)

end FaceOrderDuality

/-! ### 4. Standard Positive Quadrant Faces, Orbit Ideals, Ranks, and Non-Saturation Witness -/

section QuadrantWitnesses

/-- The standard positive quadrant cone $\mathbb{R}_{\ge 0}^2 \subseteq \mathbb{R}^2$, spanned over
$\mathbb{R}_{\ge 0}$ by $e_0 = (1, 0)$ and $e_1 = (0, 1)$. -/
noncomputable def quadrantCone2 : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {Pi.single 0 1, Pi.single 1 1}

/-- Definitional unfolding of `quadrantCone2`. -/
theorem quadrantCone2_def :
    quadrantCone2 = PointedCone.hull ℝ {Pi.single 0 1, Pi.single 1 1} :=
  (rfl)

/-- The first coordinate axis ray $\mathbb{R}_{\ge 0}(1, 0) \subseteq \mathbb{R}^2$. -/
noncomputable def quadrantRay2Fst : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {Pi.single 0 1}

/-- Definitional unfolding of `quadrantRay2Fst`. -/
theorem quadrantRay2Fst_def : quadrantRay2Fst = PointedCone.hull ℝ {Pi.single 0 1} := (rfl)

/-- The second coordinate axis ray $\mathbb{R}_{\ge 0}(0, 1) \subseteq \mathbb{R}^2$. -/
noncomputable def quadrantRay2Snd : PointedCone ℝ (Fin 2 → ℝ) :=
  PointedCone.hull ℝ {Pi.single 1 1}

/-- Definitional unfolding of `quadrantRay2Snd`. -/
theorem quadrantRay2Snd_def : quadrantRay2Snd = PointedCone.hull ℝ {Pi.single 1 1} := (rfl)

private lemma fin_two_eq_add_single {R : Type*} [Semiring R] (x : Fin 2 → R) :
    x = x 0 • Pi.single 0 1 + x 1 • Pi.single 1 1 := by
  ext j; fin_cases j <;> simp

private lemma intCast_fin_two_single (j : Fin 2) :
    ((Int.castAddHom ℝ).compLeft (Fin 2)) (Pi.single j 1) = Pi.single j 1 := by
  ext k; fin_cases j <;> fin_cases k <;> simp

/-- A vector `x : Fin 2 → ℝ` belongs to `quadrantCone2` iff both coordinates are nonnegative. -/
@[simp, grind =]
theorem mem_quadrantCone2_iff {x : Fin 2 → ℝ} :
    x ∈ quadrantCone2 ↔ 0 ≤ x 0 ∧ 0 ≤ x 1 := by
  rw [quadrantCone2_def, Submodule.mem_span_pair]
  refine ⟨fun ⟨a, b, hx⟩ ↦ by subst hx; simp [← Nonneg.coe_smul, a.val_nonneg, b.val_nonneg],
    fun ⟨h0, h1⟩ ↦ ⟨⟨x 0, h0⟩, ⟨x 1, h1⟩, by
      simp only [← Nonneg.coe_smul]; exact (fin_two_eq_add_single x).symm⟩⟩

/-- A vector `x : Fin 2 → ℝ` belongs to `quadrantRay2Fst` iff `0 ≤ x 0` and `x 1 = 0`. -/
@[simp, grind =]
theorem mem_quadrantRay2Fst_iff {x : Fin 2 → ℝ} :
    x ∈ quadrantRay2Fst ↔ 0 ≤ x 0 ∧ x 1 = 0 := by
  rw [quadrantRay2Fst_def, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ by subst hx; simpa using hr, fun ⟨h0, h1⟩ ↦
    ⟨x 0, h0, by conv_rhs => rw [fin_two_eq_add_single x]; simp [h1]⟩⟩

/-- A vector `x : Fin 2 → ℝ` belongs to `quadrantRay2Snd` iff `x 0 = 0` and `0 ≤ x 1`. -/
@[simp, grind =]
theorem mem_quadrantRay2Snd_iff {x : Fin 2 → ℝ} :
    x ∈ quadrantRay2Snd ↔ x 0 = 0 ∧ 0 ≤ x 1 := by
  rw [quadrantRay2Snd_def, PointedCone.mem_hull_singleton]
  refine ⟨fun ⟨r, hr, hx⟩ ↦ by subst hx; simpa using hr, fun ⟨h0, h1⟩ ↦
    ⟨x 1, h1, by conv_rhs => rw [fin_two_eq_add_single x]; simp [h0]⟩⟩

/-- The positive quadrant $\mathbb{R}_{\ge 0}^2$ is lattice-rational with respect to
$\mathbb{Z}^2 \subseteq \mathbb{R}^2$. -/
theorem isLatticeRational_quadrantCone2 :
    IsLatticeRational ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantCone2 := by
  rw [isLatticeRational_iff]
  refine ⟨{Pi.single 0 1, Pi.single 1 1}, ?_⟩
  rw [quadrantCone2_def]; congr 1; simp [intCast_fin_two_single]

/-- The positive quadrant $\mathbb{R}_{\ge 0}^2$ is salient. -/
theorem salient_quadrantCone2 : (quadrantCone2 : ConvexCone ℝ (Fin 2 → ℝ)).Salient := by
  intro x hx hx0 hneg
  have hx' := mem_quadrantCone2_iff.mp hx
  have hneg' : x 0 ≤ 0 ∧ x 1 ≤ 0 := by simpa using mem_quadrantCone2_iff.mp hneg
  refine hx0 (funext fun j ↦ ?_)
  fin_cases j
  exacts [le_antisymm hneg'.1 hx'.1, le_antisymm hneg'.2 hx'.2]

/-- The positive quadrant $\mathbb{R}_{\ge 0}^2$ is a toric cone for $\mathbb{Z}^2 \subseteq
\mathbb{R}^2$. -/
theorem isToricCone_quadrantCone2 :
    IsToricCone ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantCone2 :=
  ⟨isLatticeRational_quadrantCone2, salient_quadrantCone2⟩

/-- The origin $\{0\}$ is a face of $\mathbb{R}_{\ge 0}^2$. -/
theorem bot_isFaceOf_quadrantCone2 :
    (⊥ : PointedCone ℝ (Fin 2 → ℝ)).IsFaceOf quadrantCone2 :=
  salient_quadrantCone2.bot_isFaceOf

/-- The first coordinate ray $\mathbb{R}_{\ge 0}(1, 0)$ is a face of $\mathbb{R}_{\ge 0}^2$. -/
theorem quadrantRay2Fst_isFaceOf_quadrantCone2 :
    quadrantRay2Fst.IsFaceOf quadrantCone2 := by
  convert PointedCone.isFaceOf_inf_ker (C := quadrantCone2) (φ := LinearMap.proj 1)
    (fun x hx ↦ (mem_quadrantCone2_iff.mp hx).2) using 1
  ext x
  simp only [mem_quadrantRay2Fst_iff, Submodule.mem_inf, mem_quadrantCone2_iff,
    PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, LinearMap.proj_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0, h1.ge⟩, h1⟩, fun ⟨⟨h0, _⟩, h1⟩ ↦ ⟨h0, h1⟩⟩

/-- The second coordinate ray $\mathbb{R}_{\ge 0}(0, 1)$ is a face of $\mathbb{R}_{\ge 0}^2$. -/
theorem quadrantRay2Snd_isFaceOf_quadrantCone2 :
    quadrantRay2Snd.IsFaceOf quadrantCone2 := by
  convert PointedCone.isFaceOf_inf_ker (C := quadrantCone2) (φ := LinearMap.proj 0)
    (fun x hx ↦ (mem_quadrantCone2_iff.mp hx).1) using 1
  ext x
  simp only [mem_quadrantRay2Snd_iff, Submodule.mem_inf, mem_quadrantCone2_iff,
    PointedCone.mem_ofSubmodule_iff, LinearMap.mem_ker, LinearMap.proj_apply]
  exact ⟨fun ⟨h0, h1⟩ ↦ ⟨⟨h0.ge, h1⟩, h0⟩, fun ⟨⟨_, h1⟩, h0⟩ ↦ ⟨h0, h1⟩⟩

/-- A pointed cone $\tau \subseteq \mathbb{R}^2$ is a face of $\mathbb{R}_{\ge 0}^2$ if and only if
it is one of $\{0\}$, $\mathbb{R}_{\ge 0}(1, 0)$, $\mathbb{R}_{\ge 0}(0, 1)$, or
$\mathbb{R}_{\ge 0}^2$. -/
theorem isFaceOf_quadrantCone2_iff {τ : PointedCone ℝ (Fin 2 → ℝ)} :
    τ.IsFaceOf quadrantCone2 ↔
      τ = ⊥ ∨ τ = quadrantRay2Fst ∨ τ = quadrantRay2Snd ∨ τ = quadrantCone2 := by
  refine ⟨fun hτ ↦ ?_, ?_⟩
  · have heq := hτ.eq_hull_inter_of_eq_hull quadrantCone2_def
    by_cases h0 : (Pi.single 0 1 : Fin 2 → ℝ) ∈ τ <;>
      by_cases h1 : (Pi.single 1 1 : Fin 2 → ℝ) ∈ τ
    · refine Or.inr (Or.inr (Or.inr (heq.trans ?_)))
      rw [quadrantCone2_def]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hx ↦ hx.1, by rintro (rfl | rfl); exacts [⟨Or.inl rfl, h0⟩, ⟨Or.inr rfl, h1⟩]⟩
    · refine Or.inr (Or.inl (heq.trans ?_))
      rw [quadrantRay2Fst_def]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [rfl, (h1 hx).elim], fun hx ↦ ⟨Or.inl hx, hx ▸ h0⟩⟩
    · refine Or.inr (Or.inr (Or.inl (heq.trans ?_)))
      rw [quadrantRay2Snd_def]; congr 1; ext x
      simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨by rintro ⟨rfl | rfl, hx⟩; exacts [(h0 hx).elim, rfl], fun hx ↦ ⟨Or.inr hx, hx ▸ h1⟩⟩
    · refine Or.inl (heq.trans ?_)
      have hempty : ({Pi.single 0 1, Pi.single 1 1} ∩ (τ : Set (Fin 2 → ℝ))) = ∅ := by
        ext x; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
          Set.mem_empty_iff_false, iff_false]
        rintro ⟨rfl | rfl, hx⟩; exacts [h0 hx, h1 hx]
      rw [hempty, PointedCone.hull, Submodule.span_empty]
  · rintro (rfl | rfl | rfl | rfl)
    exacts [bot_isFaceOf_quadrantCone2, quadrantRay2Fst_isFaceOf_quadrantCone2,
      quadrantRay2Snd_isFaceOf_quadrantCone2, .refl _]

/-- The four faces $\{0\}$, $\mathbb{R}_{\ge 0}(1, 0)$, $\mathbb{R}_{\ge 0}(0, 1)$, and
$\mathbb{R}_{\ge 0}^2$ of the positive quadrant are pairwise distinct. -/
theorem quadrantCone2_faces_pairwise_ne :
    (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ≠ quadrantRay2Fst ∧
      (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ≠ quadrantRay2Snd ∧
      (⊥ : PointedCone ℝ (Fin 2 → ℝ)) ≠ quadrantCone2 ∧
      quadrantRay2Fst ≠ quadrantRay2Snd ∧ quadrantRay2Fst ≠ quadrantCone2 ∧
      quadrantRay2Snd ≠ quadrantCone2 := by
  have he0_ne : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 0
  have he1_ne : (Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 := fun h ↦ by simpa using congrFun h 1
  have he0_not_snd : (Pi.single 0 1 : Fin 2 → ℝ) ∉ quadrantRay2Snd := by simp
  have he1_not_fst : (Pi.single 1 1 : Fin 2 → ℝ) ∉ quadrantRay2Fst := by simp
  have he0_fst : (Pi.single 0 1 : Fin 2 → ℝ) ∈ quadrantRay2Fst := by simp
  have he1_snd : (Pi.single 1 1 : Fin 2 → ℝ) ∈ quadrantRay2Snd := by simp
  have he0_quad : (Pi.single 0 1 : Fin 2 → ℝ) ∈ quadrantCone2 := by simp
  have he1_quad : (Pi.single 1 1 : Fin 2 → ℝ) ∈ quadrantCone2 := by simp
  refine ⟨fun h ↦ he0_ne ((Submodule.mem_bot _).mp (by rwa [h])),
    fun h ↦ he1_ne ((Submodule.mem_bot _).mp (by rwa [h])),
    fun h ↦ he0_ne ((Submodule.mem_bot _).mp (by rwa [h])),
    fun h ↦ he0_not_snd (h ▸ he0_fst),
    fun h ↦ he1_not_fst (h.symm ▸ he1_quad), fun h ↦ he0_not_snd (h.symm ▸ he0_quad)⟩

/-- Over $\mathbb{Z}$, the four monomial orbit ideals attached to the four faces $\{0\}$,
$\mathbb{R}_{\ge 0}(1, 0)$, $\mathbb{R}_{\ge 0}(0, 1)$, and $\mathbb{R}_{\ge 0}^2$ of the positive
quadrant are pairwise distinct. -/
theorem quadrantCone2_orbitIdeal_pairwise_ne :
    orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 ⊥ ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Fst ∧
      orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 ⊥ ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Snd ∧
      orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 ⊥ ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantCone2 ∧
      orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Fst ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Snd ∧
      orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Fst ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantCone2 ∧
      orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantRay2Snd ≠
        orbitIdeal ℤ (isIntegralLattice_intCast 2) quadrantCone2 quadrantCone2 := by
  obtain ⟨h01, h02, h03, h12, h13, h23⟩ := quadrantCone2_faces_pairwise_ne
  have hi := isIntegralLattice_intCast 2
  have hrat := isLatticeRational_quadrantCone2
  exact ⟨(hrat.orbitIdeal_eq_iff ℤ hi bot_isFaceOf_quadrantCone2
      quadrantRay2Fst_isFaceOf_quadrantCone2).not.mpr h01,
    (hrat.orbitIdeal_eq_iff ℤ hi bot_isFaceOf_quadrantCone2
      quadrantRay2Snd_isFaceOf_quadrantCone2).not.mpr h02,
    (hrat.orbitIdeal_eq_iff ℤ hi bot_isFaceOf_quadrantCone2 (.refl _)).not.mpr h03,
    (hrat.orbitIdeal_eq_iff ℤ hi quadrantRay2Fst_isFaceOf_quadrantCone2
      quadrantRay2Snd_isFaceOf_quadrantCone2).not.mpr h12,
    (hrat.orbitIdeal_eq_iff ℤ hi quadrantRay2Fst_isFaceOf_quadrantCone2 (.refl _)).not.mpr h13,
    (hrat.orbitIdeal_eq_iff ℤ hi quadrantRay2Snd_isFaceOf_quadrantCone2 (.refl _)).not.mpr h23⟩

/-- At the origin face $\{0\} \preceq \mathbb{R}_{\ge 0}^2$, the quotient lattice
$\mathbb{Z}^2 / N_{\{0\}}$ has rank $2$. -/
theorem finrank_quotient_coneSublattice_quadrantCone2_bot :
    Module.finrank ℤ
      ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) ⊥) = 2 := by
  have h := finrank_quotient_coneSublattice_add_finrank_span (isIntegralLattice_intCast 2)
    (isLatticeRational_bot ((Int.castAddHom ℝ).compLeft (Fin 2)))
  have hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
  have hbot : Module.finrank ℝ
      (Submodule.span ℝ ((⊥ : PointedCone ℝ (Fin 2 → ℝ)) : Set (Fin 2 → ℝ))) = 0 := by simp
  omega

/-- At the first coordinate ray $\mathbb{R}_{\ge 0}(1, 0) \preceq \mathbb{R}_{\ge 0}^2$, the
quotient lattice $\mathbb{Z}^2 / N_{\rho_1}$ has rank $1$. -/
theorem finrank_quotient_coneSublattice_quadrantRay2Fst :
    Module.finrank ℤ
      ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantRay2Fst) = 1 := by
  have h := finrank_quotient_coneSublattice_add_finrank_span (isIntegralLattice_intCast 2)
    (isLatticeRational_quadrantCone2.of_isFaceOf quadrantRay2Fst_isFaceOf_quadrantCone2)
  have hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
  have hne : (Pi.single 0 1 : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 0
  have hspan : Module.finrank ℝ (Submodule.span ℝ (quadrantRay2Fst : Set (Fin 2 → ℝ))) = 1 := by
    rw [quadrantRay2Fst_def, PointedCone.hull, Submodule.span_span_of_tower,
      finrank_span_singleton hne]
  omega

/-- At the second coordinate ray $\mathbb{R}_{\ge 0}(0, 1) \preceq \mathbb{R}_{\ge 0}^2$, the
quotient lattice $\mathbb{Z}^2 / N_{\rho_2}$ has rank $1$. -/
theorem finrank_quotient_coneSublattice_quadrantRay2Snd :
    Module.finrank ℤ
      ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantRay2Snd) = 1 := by
  have h := finrank_quotient_coneSublattice_add_finrank_span (isIntegralLattice_intCast 2)
    (isLatticeRational_quadrantCone2.of_isFaceOf quadrantRay2Snd_isFaceOf_quadrantCone2)
  have hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
  have hne : (Pi.single 1 1 : Fin 2 → ℝ) ≠ 0 := fun h0 ↦ by simpa using congrFun h0 1
  have hspan : Module.finrank ℝ (Submodule.span ℝ (quadrantRay2Snd : Set (Fin 2 → ℝ))) = 1 := by
    rw [quadrantRay2Snd_def, PointedCone.hull, Submodule.span_span_of_tower,
      finrank_span_singleton hne]
  omega

/-- At the full quadrant $\mathbb{R}_{\ge 0}^2$, the quotient lattice
$\mathbb{Z}^2 / N_{\mathbb{R}_{\ge 0}^2}$ has rank $0$. -/
theorem finrank_quotient_coneSublattice_quadrantCone2 :
    Module.finrank ℤ
      ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantCone2) = 0 := by
  have h := finrank_quotient_coneSublattice_add_finrank_span (isIntegralLattice_intCast 2)
    isLatticeRational_quadrantCone2
  have hN : Module.finrank ℤ (Fin 2 → ℤ) = 2 := by simp
  have htop : Submodule.span ℝ (quadrantCone2 : Set (Fin 2 → ℝ)) = ⊤ := top_unique fun x _ ↦ by
    rw [fin_two_eq_add_single x]
    exact add_mem (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hspan : Module.finrank ℝ (Submodule.span ℝ (quadrantCone2 : Set (Fin 2 → ℝ))) = 2 := by
    rw [htop, finrank_top]; simp
  omega

/-- Summary of the quotient lattice ranks $2, 1, 1, 0$ across the four faces $\{0\}$,
$\mathbb{R}_{\ge 0}(1, 0)$, $\mathbb{R}_{\ge 0}(0, 1)$, and $\mathbb{R}_{\ge 0}^2$ of the positive
quadrant. -/
theorem finrank_quotient_coneSublattice_quadrantCone2_faces :
    Module.finrank ℤ
        ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) ⊥) = 2 ∧
      Module.finrank ℤ
        ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantRay2Fst) = 1 ∧
      Module.finrank ℤ
        ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantRay2Snd) = 1 ∧
      Module.finrank ℤ
        ((Fin 2 → ℤ) ⧸ coneSublattice ((Int.castAddHom ℝ).compLeft (Fin 2)) quadrantCone2) = 0 :=
  ⟨finrank_quotient_coneSublattice_quadrantCone2_bot,
    finrank_quotient_coneSublattice_quadrantRay2Fst,
    finrank_quotient_coneSublattice_quadrantRay2Snd,
    finrank_quotient_coneSublattice_quadrantCone2⟩

/-- The even first-axis submonoid $2\mathbb{N} \times \{0\} \subseteq S_{\mathbb{R}_{\ge 0}^2}$,
consisting of dual semigroup characters vanishing at $e_1 = (0, 1)$ and taking an even value at
$e_0 = (1, 0)$. -/
noncomputable def quadrantEvenRaySubmonoid :
    AddSubmonoid (dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2) where
  carrier := {m : dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2 |
    (m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 1 1) = 0 ∧
      Even ((m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 0 1))}
  zero_mem' := ⟨by simp, by simp⟩
  add_mem' {m₁ m₂} hm₁ hm₂ := ⟨by simp [hm₁.1, hm₂.1], hm₁.2.add hm₂.2⟩

/-- Definitional unfolding of the carrier of `quadrantEvenRaySubmonoid`. -/
theorem quadrantEvenRaySubmonoid_def :
    (quadrantEvenRaySubmonoid :
        Set (dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2)) =
      {m : dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2 |
        (m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 1 1) = 0 ∧
          Even ((m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 0 1))} :=
  (rfl)

/-- Membership criterion for `quadrantEvenRaySubmonoid`. -/
@[simp, grind =]
theorem mem_quadrantEvenRaySubmonoid_iff
    {m : dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2} :
    m ∈ quadrantEvenRaySubmonoid ↔
      (m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 1 1) = 0 ∧
        Even ((m : (Fin 2 → ℤ) →+ ℤ) (Pi.single 0 1)) :=
  (Iff.rfl)

/-- The submonoid $2\mathbb{N} \times \{0\} \subseteq S_{\mathbb{R}_{\ge 0}^2}$ is *not* additively
saturated (hence is not a face of $S_{\mathbb{R}_{\ge 0}^2}$): the first projection $m_0$ satisfies
$m_0 + m_0 \in 2\mathbb{N} \times \{0\}$ while $m_0 \notin 2\mathbb{N} \times \{0\}$. -/
theorem not_addSaturated_quadrantEvenRaySubmonoid :
    ¬ quadrantEvenRaySubmonoid.AddSaturated := by
  intro hsat
  let hi := isIntegralLattice_intCast 2
  let m₀_raw : (Fin 2 → ℤ) →+ ℤ := Pi.evalAddMonoidHom (fun _ ↦ ℤ) 0
  have hm₀_mem : m₀_raw ∈ dualSemigroup hi quadrantCone2 :=
    (mem_dualSemigroup hi _).mpr fun x hx ↦ by
      have hreal : hi.realCharacter m₀_raw = LinearMap.proj 0 :=
        (hi.eq_realCharacter fun n ↦ by simp [m₀_raw]).symm
      rw [hreal, LinearMap.proj_apply]
      exact (mem_quadrantCone2_iff.mp hx).1
  let m₀ : dualSemigroup hi quadrantCone2 := ⟨m₀_raw, hm₀_mem⟩
  have h2 : m₀ + m₀ ∈ quadrantEvenRaySubmonoid :=
    mem_quadrantEvenRaySubmonoid_iff.mpr ⟨by simp [m₀, m₀_raw], ⟨1, by simp [m₀, m₀_raw]⟩⟩
  have heven : Even (1 : ℤ) := by
    simpa [m₀, m₀_raw] using (mem_quadrantEvenRaySubmonoid_iff.mp (hsat h2).1).2
  exact Int.not_even_one heven

/-- Non-tautology witness: on the positive quadrant $\mathbb{R}_{\ge 0}^2 \subseteq \mathbb{R}^2$,
the dual semigroup $S_{\mathbb{R}_{\ge 0}^2}$ admits non-saturated additive submonoids. -/
theorem exists_addSubmonoid_dualSemigroup_not_addSaturated :
    ∃ S : AddSubmonoid (dualSemigroup (isIntegralLattice_intCast 2) quadrantCone2),
      ¬ S.AddSaturated :=
  ⟨quadrantEvenRaySubmonoid, not_addSaturated_quadrantEvenRaySubmonoid⟩

end QuadrantWitnesses

end TauCeti.Toric
