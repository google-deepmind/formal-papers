module

public import TauCeti.Algebra.Algebra.Frobenius.Basic

/-!
# Crossed $G$-Algebras, Structural Identities, and Nondegenerate Frobenius Pairings

This module develops Turaev's crossed $G$-algebras (`PaperLib.CrossedGroupAlgebra` and the modular
`Prop` mixin classes `PaperLib.CrossedGroupAlgebra.IsMulGradedSubmodule`,
`PaperLib.CrossedGroupAlgebra.IsCrossedFrobeniusForm`,
`PaperLib.CrossedGroupAlgebra.IsConjGradedAction`,
`PaperLib.CrossedGroupAlgebra.IsActionInvariantForm`,
`PaperLib.CrossedGroupAlgebra.IsTwistedCommutative`, and `PaperLib.CrossedGroupAlgebra.IsCrossed`)
on associative unital $K$-algebras over a commutative ring $K$, providing the algebraic
target-sector foundation for $(1+1)$-dimensional Homotopy Quantum Field Theories (HQFTs) with
target $K(G, 1)$.

## Main definitions

* `PaperLib.CrossedGroupAlgebra`: bundled crossed $G$-algebras over a commutative ring $K$.
* `PaperLib.CrossedGroupAlgebra.IsMulGradedSubmodule`,
  `PaperLib.CrossedGroupAlgebra.IsCrossedFrobeniusForm`,
  `PaperLib.CrossedGroupAlgebra.IsConjGradedAction`,
  `PaperLib.CrossedGroupAlgebra.IsActionInvariantForm`,
  `PaperLib.CrossedGroupAlgebra.IsTwistedCommutative`, `PaperLib.CrossedGroupAlgebra.IsCrossed`:
  modular `Prop` axiom classes at their natural algebraic generality, together with
  `PaperLib.CrossedGroupAlgebra.mkOfClass`.
* `PaperLib.CrossedGroupAlgebra.crossedTrace`, `PaperLib.CrossedGroupAlgebra.trace`: the Frobenius
  trace (counit) functional $\varepsilon(x) = \eta(x, 1)$.
* `PaperLib.CrossedGroupAlgebra.IsMulGradedSubmodule.gradeOneSubalgebra`,
  `PaperLib.CrossedGroupAlgebra.gradeOneSubalgebra`,
  `PaperLib.CrossedGroupAlgebra.commRingGradeOneSubalgebra`: the neutral-sector commutative
  $K$-subalgebra $L_1 \le L$.
* `PaperLib.CrossedGroupAlgebra.actAlgEquiv`, `PaperLib.CrossedGroupAlgebra.actAlgEquivHom`,
  `PaperLib.CrossedGroupAlgebra.actLinearEquiv`, `PaperLib.CrossedGroupAlgebra.actLinearEquivHom`,
  `PaperLib.CrossedGroupAlgebra.IsConjGradedAction.sectorConjLinearEquiv`,
  `PaperLib.CrossedGroupAlgebra.sectorConjLinearEquiv`: conjugation automorphisms and homogeneous
  sector equivalences $L_\alpha \simeq_K L_{\beta\alpha\beta^{-1}}$.
* `PaperLib.CrossedGroupAlgebra.IsNondegenerate`: two-sided nondegeneracy of the crossed Frobenius
  bilinear pairing $\eta$.

## Main results

* `PaperLib.CrossedGroupAlgebra.gradeOneSubalgebra_mul_comm`,
  `PaperLib.CrossedGroupAlgebra.IsTwistedCommutative.sub_act_mul_eq_zero_of_mem_one`,
  `PaperLib.CrossedGroupAlgebra.le_center_of_iSup_eq_top`: commutativity of $L_1$, Turaev's
  annihilation identity $(\varphi_\beta(z) - z) y = 0$, and centrality of $L_1$ when sectors span.
* `PaperLib.CrossedGroupAlgebra.eta_eq_trace_mul`, `PaperLib.CrossedGroupAlgebra.trace_mul_comm`,
  `PaperLib.CrossedGroupAlgebra.trace_eq_zero_of_ne_one`, `PaperLib.CrossedGroupAlgebra.trace_act`:
  product-trace identification, symmetry, non-neutral vanishing, and $G$-invariance of the trace.
* `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_nondegenerate`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_separatingLeft`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_separatingRight`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_isFrobeniusFunctional`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_isSymmetricFrobeniusFunctional`,
  `PaperLib.CrossedGroupAlgebra.isNondegenerate_iff_injective`: characterizations of nondegenerate
  crossed Frobenius pairings bridged to `LinearMap.Nondegenerate`, `LinearMap.SeparatingLeft`,
  `LinearMap.SeparatingRight`, `LinearMap.IsFrobeniusFunctional`, and
  `LinearMap.IsSymmetricFrobeniusFunctional`.

## References

* Vladimir Turaev, *Homotopy field theory in dimension 2 and group-algebras*, 1999,
  `arXiv:math/9910010`, DOI `10.48550/arXiv.math/9910010`.
* Vladimir Turaev, *Homotopy Quantum Field Theory*, EMS Tracts in Mathematics, Vol. 10,
  European Mathematical Society, 2010, DOI `10.4171/086`.
* Joachim Kock, *Frobenius Algebras and 2D Topological Quantum Field Theories*, Cambridge
  University Press, 2003, DOI `10.1017/cbo9780511615443`.
* Gabriel Wong, *Edge modes, extended TQFT, and measurement based quantum computation*,
  arXiv:2312.00605 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-- Turaev's *crossed $G$-algebra* over a commutative ring $K$ on an associative unital $K$-algebra
$L$, underlying a $(1+1)$-dimensional Homotopy Quantum Field Theory (HQFT) with target $K(G, 1)$. -/
@[ext]
structure CrossedGroupAlgebra (G K L : Type*) [Group G] [CommRing K] [Ring L] [Algebra K L] where
  /-- The $G$-indexed family of homogeneous $K$-submodules $L_\alpha \le L$. -/
  grade : G → Submodule K L
  /-- The $K$-bilinear Frobenius form $\eta : L \to_K L \to_K K$. -/
  eta : L →ₗ[K] L →ₗ[K] K
  /-- The homomorphism $\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(L)$ of $K$-algebra
  endomorphisms. -/
  act : G →* (L →ₐ[K] L)
  /-- The multiplicative identity $1 \in L$ lies in the neutral sector $L_1$. -/
  one_mem' : (1 : L) ∈ grade 1
  /-- Multiplication respects the grading ($L_\alpha \cdot L_\beta \subseteq L_{\alpha\beta}$). -/
  mul_mem' : ∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → x * y ∈ grade (α * β)
  /-- Sectors of non-inverse degrees ($\alpha\beta \ne 1$) are $\eta$-orthogonal. -/
  eta_ortho' : ∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → α * β ≠ 1 → eta x y = 0
  /-- Symmetry of the Frobenius bilinear form: $\eta(x, y) = \eta(y, x)$. -/
  eta_symm' : ∀ x y : L, eta x y = eta y x
  /-- Frobenius associativity of $\eta$: $\eta(xy, z) = \eta(x, yz)$. -/
  eta_mul_assoc' : ∀ x y z : L, eta (x * y) z = eta x (y * z)
  /-- Conjugation grading of $\varphi$: $\varphi_\beta(L_\alpha) \subseteq
  L_{\beta\alpha\beta^{-1}}$. -/
  act_mem' : ∀ (α β : G) {x : L}, x ∈ grade α → act β x ∈ grade (β * α * β⁻¹)
  /-- Diagonal $G$-invariance of $\eta$: $\eta(\varphi_\beta(x), \varphi_\beta(y)) = \eta(x, y)$. -/
  eta_act' : ∀ (β : G) (x y : L), eta (act β x) (act β y) = eta x y
  /-- Self-action triviality: $\varphi_\alpha|_{L_\alpha} = \mathrm{id}$. -/
  act_self' : ∀ (α : G) {x : L}, x ∈ grade α → act α x = x
  /-- Twisted commutativity: $\varphi_\beta(x) y = y x$ for $x \in L_\alpha$ and $y \in L_\beta$. -/
  twisted_comm' : ∀ (α β : G) {x y : L}, x ∈ grade α → y ∈ grade β → act β x * y = y * x

namespace CrossedGroupAlgebra

section MixinClasses

/-- Multiplicative $G$-grading on a $K$-semiring $L$ by a family of $K$-submodules
$\{L_\alpha\}_{\alpha \in G}$ satisfying $1 \in L_1$ and
$L_\alpha \cdot L_\beta \subseteq L_{\alpha\beta}$. -/
class IsMulGradedSubmodule {G K L : Type*} [Monoid G] [Semiring K] [Semiring L] [Module K L]
    (grade : G → Submodule K L) : Prop where
  /-- The multiplicative identity $1 \in L$ belongs to the neutral sector $L_1$. -/
  one_mem : (1 : L) ∈ grade 1
  /-- Multiplication maps $L_\alpha \times L_\beta$ into $L_{\alpha\beta}$. -/
  mul_mem : ∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → x * y ∈ grade (α * β)

/-- Definitional characterization of `CrossedGroupAlgebra.IsMulGradedSubmodule`. -/
@[grind =]
theorem isMulGradedSubmodule_iff {G K L : Type*} [Monoid G] [Semiring K] [Semiring L] [Module K L]
    (grade : G → Submodule K L) :
    IsMulGradedSubmodule grade ↔
      (1 : L) ∈ grade 1 ∧
        ∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → x * y ∈ grade (α * β) :=
  ⟨fun h ↦ ⟨h.one_mem, fun hx hy ↦ h.mul_mem hx hy⟩, fun ⟨h1, hm⟩ ↦ ⟨h1, hm⟩⟩

/-- The neutral-sector $K$-subalgebra $L_1 \le L$ associated with a multiplicative $G$-grading
$\{L_\alpha\}_{\alpha \in G}$ on an associative unital $K$-algebra $L$. -/
def IsMulGradedSubmodule.gradeOneSubalgebra {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] (grade : G → Submodule K L) [IsMulGradedSubmodule grade] :
    Subalgebra K L where
  carrier := grade 1
  mul_mem' {x y} hx hy := by
    have hm := IsMulGradedSubmodule.mul_mem (grade := grade) hx hy
    rwa [one_mul] at hm
  one_mem' := IsMulGradedSubmodule.one_mem
  add_mem' {x y} hx hy := (grade 1).add_mem hx hy
  zero_mem' := (grade 1).zero_mem
  algebraMap_mem' r := by
    rw [Algebra.algebraMap_eq_smul_one]
    exact (grade 1).smul_mem r (IsMulGradedSubmodule.one_mem (grade := grade))

/-- Membership characterization for `IsMulGradedSubmodule.gradeOneSubalgebra`. -/
@[simp, grind =]
lemma IsMulGradedSubmodule.mem_gradeOneSubalgebra_iff {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] (grade : G → Submodule K L) [IsMulGradedSubmodule grade] {x : L} :
    x ∈ IsMulGradedSubmodule.gradeOneSubalgebra grade ↔ x ∈ grade 1 := Iff.rfl

/-- The underlying $K$-submodule of `IsMulGradedSubmodule.gradeOneSubalgebra` is `grade 1`. -/
@[simp, grind =]
lemma IsMulGradedSubmodule.toSubmodule_gradeOneSubalgebra {G K L : Type*} [Monoid G]
    [CommSemiring K] [Semiring L] [Algebra K L] (grade : G → Submodule K L)
    [IsMulGradedSubmodule grade] :
    (IsMulGradedSubmodule.gradeOneSubalgebra grade).toSubmodule = grade 1 := by ext; rfl

/-- Crossed Frobenius bilinear form axioms on a $K$-bilinear pairing $\eta : L \to_K L \to_K K$
relative to a $G$-indexed family of $K$-submodules $\{L_\alpha\}_{\alpha \in G}$: inverse-degree
orthogonality ($\alpha\beta \ne 1 \implies \eta(L_\alpha, L_\beta) = 0$), symmetry, and Frobenius
associativity $\eta(xy, z) = \eta(x, yz)$. -/
class IsCrossedFrobeniusForm {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L] [Module K L]
    (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K) : Prop where
  /-- Sectors of non-inverse degrees ($\alpha\beta \ne 1$) are orthogonal under $\eta$. -/
  eta_ortho : ∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → α * β ≠ 1 → eta x y = 0
  /-- Symmetry of the bilinear form: $\eta(x, y) = \eta(y, x)$. -/
  eta_symm : ∀ x y : L, eta x y = eta y x
  /-- Frobenius associativity with multiplication: $\eta(xy, z) = \eta(x, yz)$. -/
  eta_mul_assoc : ∀ x y z : L, eta (x * y) z = eta x (y * z)

/-- Definitional characterization of `CrossedGroupAlgebra.IsCrossedFrobeniusForm`. -/
@[grind =]
theorem isCrossedFrobeniusForm_iff {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L]
    [Module K L] (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K) :
    IsCrossedFrobeniusForm grade eta ↔
      (∀ {α β : G} {x y : L}, x ∈ grade α → y ∈ grade β → α * β ≠ 1 → eta x y = 0) ∧
        (∀ x y : L, eta x y = eta y x) ∧
        (∀ x y z : L, eta (x * y) z = eta x (y * z)) :=
  ⟨fun h ↦ ⟨fun hx hy hne ↦ h.eta_ortho hx hy hne, h.eta_symm, h.eta_mul_assoc⟩,
    fun ⟨ho, hs, ha⟩ ↦ ⟨ho, hs, ha⟩⟩

/-- Conjugation grading of a monoid homomorphism
$\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(L)$ relative to $\{L_\alpha\}_{\alpha \in G}$:
$\varphi_\beta(L_\alpha) \subseteq L_{\beta\alpha\beta^{-1}}$ for all $\alpha, \beta \in G$. -/
class IsConjGradedAction {G K L : Type*} [Group G] [CommSemiring K] [Semiring L] [Algebra K L]
    (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L)) : Prop where
  /-- Each $\varphi_\beta$ maps $L_\alpha$ into the conjugate sector $L_{\beta\alpha\beta^{-1}}$. -/
  act_mem : ∀ (α β : G) {x : L}, x ∈ grade α → act β x ∈ grade (β * α * β⁻¹)

/-- Definitional characterization of `CrossedGroupAlgebra.IsConjGradedAction`. -/
@[grind =]
theorem isConjGradedAction_iff {G K L : Type*} [Group G] [CommSemiring K] [Semiring L]
    [Algebra K L] (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L)) :
    IsConjGradedAction grade act ↔
      ∀ (α β : G) {x : L}, x ∈ grade α → act β x ∈ grade (β * α * β⁻¹) :=
  ⟨fun h ↦ h.act_mem, fun h ↦ ⟨h⟩⟩

private lemma act_mul_apply {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L] [Algebra K L]
    (act : G →* (L →ₐ[K] L)) (γ β : G) (x : L) : act γ (act β x) = act (γ * β) x :=
  (AlgHom.congr_fun (act.map_mul γ β) x).symm

/-- Canonical $K$-linear conjugation isomorphism $\varphi_\beta|_{L_\alpha} : L_\alpha \simeq_K
L_{\beta\alpha\beta^{-1}}$ between homogeneous sectors under `IsConjGradedAction`. -/
def IsConjGradedAction.sectorConjLinearEquiv {G K L : Type*} [Group G] [CommSemiring K]
    [Semiring L] [Algebra K L] (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L))
    [IsConjGradedAction grade act] (α β : G) :
    grade α ≃ₗ[K] grade (β * α * β⁻¹) where
  toFun x := ⟨act β x.val, IsConjGradedAction.act_mem α β x.property⟩
  map_add' x y := Subtype.ext (map_add (act β) x.val y.val)
  map_smul' r x := Subtype.ext (map_smul (act β) r x.val)
  invFun y := ⟨act β⁻¹ y.val, by
    have hm := IsConjGradedAction.act_mem (act := act) (β * α * β⁻¹) β⁻¹ y.property
    have hgrp : β⁻¹ * (β * α * β⁻¹) * (β⁻¹)⁻¹ = α := by simp [mul_assoc]
    rwa [hgrp] at hm⟩
  left_inv x := Subtype.ext <| by simp [act_mul_apply]
  right_inv y := Subtype.ext <| by simp [act_mul_apply]

/-- Forward evaluation formula for `IsConjGradedAction.sectorConjLinearEquiv`. -/
@[simp, grind =]
lemma IsConjGradedAction.sectorConjLinearEquiv_apply {G K L : Type*} [Group G] [CommSemiring K]
    [Semiring L] [Algebra K L] (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L))
    [IsConjGradedAction grade act] (α β : G) (x : grade α) :
    ((IsConjGradedAction.sectorConjLinearEquiv grade act α β x :
      grade (β * α * β⁻¹)) : L) = act β x.val := by rfl

/-- Inverse evaluation formula for `IsConjGradedAction.sectorConjLinearEquiv`. -/
@[simp, grind =]
lemma IsConjGradedAction.sectorConjLinearEquiv_symm_apply {G K L : Type*} [Group G]
    [CommSemiring K] [Semiring L] [Algebra K L] (grade : G → Submodule K L)
    (act : G →* (L →ₐ[K] L)) [IsConjGradedAction grade act] (α β : G)
    (y : grade (β * α * β⁻¹)) :
    (((IsConjGradedAction.sectorConjLinearEquiv grade act α β).symm y :
      grade α) : L) = act β⁻¹ y.val := by rfl

/-- Defining formula for `IsConjGradedAction.sectorConjLinearEquiv`. -/
lemma IsConjGradedAction.sectorConjLinearEquiv_def {G K L : Type*} [Group G] [CommSemiring K]
    [Semiring L] [Algebra K L] (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L))
    [IsConjGradedAction grade act] (α β : G) (x : grade α) :
    IsConjGradedAction.sectorConjLinearEquiv grade act α β x =
      ⟨act β x.val, IsConjGradedAction.act_mem α β x.property⟩ := by rfl

/-- Diagonal invariance of a $K$-bilinear form $\eta : L \to_K L \to_K K$ under a monoid
homomorphism $\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(L)$:
$\eta(\varphi_\beta(x), \varphi_\beta(y)) = \eta(x, y)$ for all $\beta \in G$ and $x, y \in L$. -/
class IsActionInvariantForm {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L] [Algebra K L]
    (eta : L →ₗ[K] L →ₗ[K] K) (act : G →* (L →ₐ[K] L)) : Prop where
  /-- Diagonal $G$-invariance $\eta(\varphi_\beta(x), \varphi_\beta(y)) = \eta(x, y)$. -/
  eta_act : ∀ (β : G) (x y : L), eta (act β x) (act β y) = eta x y

/-- Definitional characterization of `CrossedGroupAlgebra.IsActionInvariantForm`. -/
@[grind =]
theorem isActionInvariantForm_iff {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L]
    [Algebra K L] (eta : L →ₗ[K] L →ₗ[K] K) (act : G →* (L →ₐ[K] L)) :
    IsActionInvariantForm eta act ↔
      ∀ (β : G) (x y : L), eta (act β x) (act β y) = eta x y :=
  ⟨fun h ↦ h.eta_act, fun h ↦ ⟨h⟩⟩

/-- Turaev's self-action triviality ($\varphi_\alpha|_{L_\alpha} = \mathrm{id}$) and twisted
commutativity ($\varphi_\beta(x) y = y x$ for $x \in L_\alpha$, $y \in L_\beta$) on a $K$-algebra
$L$ equipped with $\{L_\alpha\}_{\alpha \in G}$ and
$\varphi : G \to \mathrm{End}_{K\text{-}\mathrm{alg}}(L)$. -/
class IsTwistedCommutative {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L] [Algebra K L]
    (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L)) : Prop where
  /-- Every homogeneous element $x \in L_\alpha$ is fixed by $\varphi_\alpha$. -/
  act_self : ∀ (α : G) {x : L}, x ∈ grade α → act α x = x
  /-- Twisted commutativity: $\varphi_\beta(x) y = y x$ for $x \in L_\alpha$ and $y \in L_\beta$. -/
  twisted_comm : ∀ (α β : G) {x y : L}, x ∈ grade α → y ∈ grade β → act β x * y = y * x

/-- Definitional characterization of `CrossedGroupAlgebra.IsTwistedCommutative`. -/
@[grind =]
theorem isTwistedCommutative_iff {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L]
    [Algebra K L] (grade : G → Submodule K L) (act : G →* (L →ₐ[K] L)) :
    IsTwistedCommutative grade act ↔
      (∀ (α : G) {x : L}, x ∈ grade α → act α x = x) ∧
        (∀ (α β : G) {x y : L}, x ∈ grade α → y ∈ grade β → act β x * y = y * x) :=
  ⟨fun h ↦ ⟨h.act_self, h.twisted_comm⟩, fun ⟨hs, hc⟩ ↦ ⟨hs, hc⟩⟩

/-- Symmetric twisted commutativity: for $a \in L_\alpha$ and $b \in L_\beta$,
$b a = \varphi_\beta(a) b$. -/
theorem IsTwistedCommutative.mul_eq_act_mul {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} {act : G →* (L →ₐ[K] L)}
    [IsTwistedCommutative grade act] (α β : G) {a b : L}
    (ha : a ∈ grade α) (hb : b ∈ grade β) :
    b * a = act β a * b :=
  (IsTwistedCommutative.twisted_comm α β ha hb).symm

/-- Every homogeneous sector $L_\alpha$ is commutative under `IsTwistedCommutative`: for
$x, y \in L_\alpha$, $x y = y x$. -/
theorem IsTwistedCommutative.mul_comm_of_self {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} (act : G →* (L →ₐ[K] L))
    [IsTwistedCommutative grade act] (α : G) {x y : L}
    (hx : x ∈ grade α) (hy : y ∈ grade α) :
    x * y = y * x := by
  rw [← IsTwistedCommutative.twisted_comm (act := act) α α hx hy,
    IsTwistedCommutative.act_self (act := act) α hx]

/-- Left centrality of the neutral sector $L_1$ against homogeneous elements: for $z \in L_1$ and
$y \in L_\beta$, $z y = y z$. -/
theorem IsTwistedCommutative.mul_comm_of_mem_one_left {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} (act : G →* (L →ₐ[K] L))
    [IsTwistedCommutative grade act] (β : G) {z y : L}
    (hz : z ∈ grade 1) (hy : y ∈ grade β) :
    z * y = y * z := by
  have h1 : act 1 y = y := by simp
  rw [← IsTwistedCommutative.twisted_comm (act := act) β 1 hy hz, h1]

/-- Right centrality of the neutral sector $L_1$ against homogeneous elements: for $x \in L_\alpha$
and $z \in L_1$, $x z = z x$. -/
theorem IsTwistedCommutative.mul_comm_of_mem_one_right {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} (act : G →* (L →ₐ[K] L))
    [IsTwistedCommutative grade act] (α : G) {x z : L}
    (hx : x ∈ grade α) (hz : z ∈ grade 1) :
    x * z = z * x :=
  (IsTwistedCommutative.mul_comm_of_mem_one_left act α hz hx).symm

/-- Turaev's neutral-sector action-multiplication identity: for $z \in L_1$ and $y \in L_\beta$,
$\varphi_\beta(z) y = z y$. -/
theorem IsTwistedCommutative.act_mul_eq_mul_of_mem_one {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} {act : G →* (L →ₐ[K] L)}
    [IsTwistedCommutative grade act] (β : G) {z y : L}
    (hz : z ∈ grade 1) (hy : y ∈ grade β) :
    act β z * y = z * y := by
  rw [IsTwistedCommutative.twisted_comm 1 β hz hy,
    IsTwistedCommutative.mul_comm_of_mem_one_left act β hz hy]

/-- Turaev's neutral-sector annihilation identity on homogeneous sectors: for $z \in L_1$ and
$y \in L_\beta$, $(\varphi_\beta(z) - z) y = 0$. -/
theorem IsTwistedCommutative.sub_act_mul_eq_zero_of_mem_one {G K L : Type*} [Monoid G] [CommRing K]
    [Ring L] [Algebra K L] {grade : G → Submodule K L} {act : G →* (L →ₐ[K] L)}
    [IsTwistedCommutative grade act] (β : G) {z y : L}
    (hz : z ∈ grade 1) (hy : y ∈ grade β) :
    (act β z - z) * y = 0 := by
  rw [sub_mul, IsTwistedCommutative.act_mul_eq_mul_of_mem_one β hz hy, sub_self]

/-- When the homogeneous sectors $\{L_\beta\}_{\beta \in G}$ span $L$
($\bigsqcup_\beta L_\beta = \top$), the neutral sector $L_1$ is contained in `Subalgebra.center`. -/
theorem IsTwistedCommutative.le_center_of_iSup_eq_top {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] {grade : G → Submodule K L} (act : G →* (L →ₐ[K] L))
    [IsTwistedCommutative grade act] (hspan : ⨆ β : G, grade β = ⊤) :
    grade 1 ≤ (Subalgebra.center K L).toSubmodule := by
  intro z hz
  rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_center_iff]
  intro y
  let M : Submodule K L :=
    { carrier := {w : L | w * z = z * w}
      add_mem' := fun {a b} (ha : a * z = z * a) (hb : b * z = z * b) ↦ by
        simp [add_mul, mul_add, ha, hb]
      zero_mem' := by simp
      smul_mem' := fun r a (ha : a * z = z * a) ↦ by
        change (r • a) * z = z * (r • a)
        rw [smul_mul_assoc, mul_smul_comm, ha] }
  have htop : M = ⊤ := top_unique (hspan ▸ iSup_le fun β w hw ↦
    IsTwistedCommutative.mul_comm_of_mem_one_right act β hw hz)
  have hy : y ∈ M := htop ▸ Submodule.mem_top
  exact hy

/-- Combined mixin predicate asserting that $\{L_\alpha\}_{\alpha \in G}$, $\eta$, and $\varphi$
endow an associative unital $K$-algebra $L$ with the structure of Turaev's crossed $G$-algebra. -/
class IsCrossed {G K L : Type*} [Group G] [CommSemiring K] [Semiring L] [Algebra K L]
    (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K) (act : G →* (L →ₐ[K] L)) : Prop
    extends IsMulGradedSubmodule grade, IsCrossedFrobeniusForm grade eta,
      IsConjGradedAction grade act, IsActionInvariantForm eta act, IsTwistedCommutative grade act

/-- Definitional characterization of `CrossedGroupAlgebra.IsCrossed`. -/
@[grind =]
theorem isCrossed_iff {G K L : Type*} [Group G] [CommSemiring K] [Semiring L]
    [Algebra K L] (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    (act : G →* (L →ₐ[K] L)) :
    IsCrossed grade eta act ↔
      IsMulGradedSubmodule grade ∧ IsCrossedFrobeniusForm grade eta ∧
        IsConjGradedAction grade act ∧ IsActionInvariantForm eta act ∧
        IsTwistedCommutative grade act :=
  ⟨fun h ↦ ⟨h.toIsMulGradedSubmodule, h.toIsCrossedFrobeniusForm, h.toIsConjGradedAction,
      h.toIsActionInvariantForm, h.toIsTwistedCommutative⟩,
    fun ⟨h₁, h₂, h₃, h₄, h₅⟩ ↦
      { toIsMulGradedSubmodule := h₁, toIsCrossedFrobeniusForm := h₂,
        toIsConjGradedAction := h₃, toIsActionInvariantForm := h₄,
        toIsTwistedCommutative := h₅ }⟩

/-- The Frobenius trace (counit) functional $\varepsilon_\eta(x) = \eta(x, 1_L) : L \to_K K$
associated with a $K$-bilinear form $\eta : L \to_K L \to_K K$ on a unital $K$-semiring $L$. -/
def crossedTrace {K L : Type*} [CommSemiring K] [Semiring L] [Module K L]
    (eta : L →ₗ[K] L →ₗ[K] K) : L →ₗ[K] K where
  toFun x := eta x 1
  map_add' x y := by simp
  map_smul' r x := by simp

/-- Pointwise evaluation formula for `crossedTrace`. -/
@[simp, grind =]
lemma crossedTrace_apply {K L : Type*} [CommSemiring K] [Semiring L] [Module K L]
    (eta : L →ₗ[K] L →ₗ[K] K) (x : L) :
    crossedTrace eta x = eta x 1 := by rfl

/-- Bridge from `IsCrossedFrobeniusForm` to Mathlib's `LinearMap.IsSymm` on $\eta$. -/
theorem IsCrossedFrobeniusForm.isSymm {G K L : Type*} [Monoid G] [CommSemiring K] [Semiring L]
    [Module K L] (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    [IsCrossedFrobeniusForm grade eta] :
    eta.IsSymm :=
  ⟨IsCrossedFrobeniusForm.eta_symm (grade := grade)⟩

/-- Under `IsCrossedFrobeniusForm`, $\eta(x, y)$ equals the Frobenius trace of the product
$\varepsilon_\eta(xy) = \eta(xy, 1)$. -/
theorem IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Module K L] (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    [IsCrossedFrobeniusForm grade eta] (x y : L) :
    eta x y = crossedTrace eta (x * y) := by
  rw [crossedTrace_apply, IsCrossedFrobeniusForm.eta_mul_assoc (grade := grade), mul_one]

/-- Trace symmetry $\varepsilon_\eta(xy) = \varepsilon_\eta(yx)$ under `IsCrossedFrobeniusForm`. -/
theorem IsCrossedFrobeniusForm.crossedTrace_mul_comm {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Module K L] (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    [IsCrossedFrobeniusForm grade eta] (x y : L) :
    crossedTrace eta (x * y) = crossedTrace eta (y * x) := by
  rw [← IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul grade,
    ← IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul grade,
    IsCrossedFrobeniusForm.eta_symm (grade := grade)]

/-- Under `IsMulGradedSubmodule` and `IsCrossedFrobeniusForm`, the Frobenius trace vanishes on
every non-neutral homogeneous sector $L_\alpha$ ($\alpha \ne 1$). -/
theorem IsCrossedFrobeniusForm.crossedTrace_eq_zero_of_ne_one {G K L : Type*} [Monoid G]
    [CommSemiring K] [Semiring L] [Module K L] {grade : G → Submodule K L}
    (eta : L →ₗ[K] L →ₗ[K] K) [IsMulGradedSubmodule grade] [IsCrossedFrobeniusForm grade eta]
    {α : G} {x : L} (hx : x ∈ grade α) (hα : α ≠ 1) :
    crossedTrace eta x = 0 :=
  IsCrossedFrobeniusForm.eta_ortho hx IsMulGradedSubmodule.one_mem (by simpa using hα)

/-- $G$-invariance of the Frobenius trace under `IsActionInvariantForm`:
$\varepsilon_\eta(\varphi_\beta(x)) = \varepsilon_\eta(x)$. -/
theorem IsActionInvariantForm.crossedTrace_act {G K L : Type*} [Monoid G] [CommSemiring K]
    [Semiring L] [Algebra K L] (eta : L →ₗ[K] L →ₗ[K] K) (act : G →* (L →ₐ[K] L))
    [IsActionInvariantForm eta act] (β : G) (x : L) :
    crossedTrace eta (act β x) = crossedTrace eta x := by
  rw [crossedTrace_apply, ← map_one (act β), IsActionInvariantForm.eta_act β x 1,
    crossedTrace_apply]

end MixinClasses

section BundledAPI

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- Multiplicative $G$-grading instance on `CrossedGroupAlgebra.grade`. -/
instance instIsMulGradedSubmodule (C : CrossedGroupAlgebra G K L) :
    IsMulGradedSubmodule C.grade := ⟨C.one_mem', C.mul_mem'⟩

/-- Crossed Frobenius bilinear form instance on `CrossedGroupAlgebra.grade` and
`CrossedGroupAlgebra.eta`. -/
instance instIsCrossedFrobeniusForm (C : CrossedGroupAlgebra G K L) :
    IsCrossedFrobeniusForm C.grade C.eta := ⟨C.eta_ortho', C.eta_symm', C.eta_mul_assoc'⟩

/-- Conjugation-graded $G$-action instance on `CrossedGroupAlgebra.grade` and
`CrossedGroupAlgebra.act`. -/
instance instIsConjGradedAction (C : CrossedGroupAlgebra G K L) :
    IsConjGradedAction C.grade C.act := ⟨C.act_mem'⟩

/-- Action-invariant bilinear form instance on `CrossedGroupAlgebra.eta` and
`CrossedGroupAlgebra.act`. -/
instance instIsActionInvariantForm (C : CrossedGroupAlgebra G K L) :
    IsActionInvariantForm C.eta C.act := ⟨C.eta_act'⟩

/-- Twisted commutativity instance on `CrossedGroupAlgebra.grade` and
`CrossedGroupAlgebra.act`. -/
instance instIsTwistedCommutative (C : CrossedGroupAlgebra G K L) :
    IsTwistedCommutative C.grade C.act := ⟨C.act_self', C.twisted_comm'⟩

/-- Combined `IsCrossed` mixin instance for a bundled `CrossedGroupAlgebra`. -/
instance instIsCrossed (C : CrossedGroupAlgebra G K L) :
    IsCrossed C.grade C.eta C.act where

/-- Bundle a `CrossedGroupAlgebra` from $\{L_\alpha\}$, $\eta$, and $\varphi$ satisfying the
`CrossedGroupAlgebra.IsCrossed` mixin class. -/
@[expose]
def mkOfClass (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K) (act : G →* (L →ₐ[K] L))
    [IsCrossed grade eta act] : CrossedGroupAlgebra G K L where
  grade := grade
  eta := eta
  act := act
  one_mem' := IsMulGradedSubmodule.one_mem
  mul_mem' := IsMulGradedSubmodule.mul_mem
  eta_ortho' := IsCrossedFrobeniusForm.eta_ortho (grade := grade)
  eta_symm' := IsCrossedFrobeniusForm.eta_symm (grade := grade)
  eta_mul_assoc' := IsCrossedFrobeniusForm.eta_mul_assoc (grade := grade)
  act_mem' := IsConjGradedAction.act_mem
  eta_act' := IsActionInvariantForm.eta_act
  act_self' := IsTwistedCommutative.act_self
  twisted_comm' := IsTwistedCommutative.twisted_comm

/-- The `grade` field of `mkOfClass` is the supplied family of submodules. -/
@[simp, grind =]
lemma mkOfClass_grade (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    (act : G →* (L →ₐ[K] L)) [IsCrossed grade eta act] :
    (mkOfClass grade eta act).grade = grade := rfl

/-- The `eta` field of `mkOfClass` is the supplied bilinear form. -/
@[simp, grind =]
lemma mkOfClass_eta (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    (act : G →* (L →ₐ[K] L)) [IsCrossed grade eta act] :
    (mkOfClass grade eta act).eta = eta := rfl

/-- The `act` field of `mkOfClass` is the supplied $G$-action. -/
@[simp, grind =]
lemma mkOfClass_act (grade : G → Submodule K L) (eta : L →ₗ[K] L →ₗ[K] K)
    (act : G →* (L →ₐ[K] L)) [IsCrossed grade eta act] :
    (mkOfClass grade eta act).act = act := rfl

/-- The multiplicative identity $1 \in L$ lies in the neutral sector $L_1$ of $C$. -/
lemma one_mem (C : CrossedGroupAlgebra G K L) : (1 : L) ∈ C.grade 1 := C.one_mem'

/-- Multiplication in $C$ respects the $G$-grading
($L_\alpha \cdot L_\beta \subseteq L_{\alpha\beta}$). -/
lemma mul_mem (C : CrossedGroupAlgebra G K L) {α β : G} {x y : L}
    (hx : x ∈ C.grade α) (hy : y ∈ C.grade β) : x * y ∈ C.grade (α * β) := C.mul_mem' hx hy

/-- Sectors of non-inverse degrees ($\alpha\beta \ne 1$) are $\eta$-orthogonal in $C$. -/
lemma eta_ortho (C : CrossedGroupAlgebra G K L) {α β : G} {x y : L}
    (hx : x ∈ C.grade α) (hy : y ∈ C.grade β) (hne : α * β ≠ 1) : C.eta x y = 0 :=
  C.eta_ortho' hx hy hne

/-- Symmetry of the Frobenius bilinear form $\eta$ of $C$: $\eta(x, y) = \eta(y, x)$. -/
lemma eta_symm (C : CrossedGroupAlgebra G K L) (x y : L) : C.eta x y = C.eta y x := C.eta_symm' x y

/-- Frobenius associativity of $\eta$ in $C$: $\eta(xy, z) = \eta(x, yz)$. -/
lemma eta_mul_assoc (C : CrossedGroupAlgebra G K L) (x y z : L) :
    C.eta (x * y) z = C.eta x (y * z) := C.eta_mul_assoc' x y z

/-- Conjugation grading of the $G$-action of $C$:
$\varphi_\beta(L_\alpha) \subseteq L_{\beta\alpha\beta^{-1}}$. -/
lemma act_mem (C : CrossedGroupAlgebra G K L) (α β : G) {x : L} (hx : x ∈ C.grade α) :
    C.act β x ∈ C.grade (β * α * β⁻¹) := C.act_mem' α β hx

/-- Diagonal $G$-invariance of $\eta$ in $C$:
$\eta(\varphi_\beta(x), \varphi_\beta(y)) = \eta(x, y)$. -/
lemma eta_act (C : CrossedGroupAlgebra G K L) (β : G) (x y : L) :
    C.eta (C.act β x) (C.act β y) = C.eta x y := C.eta_act' β x y

/-- Self-action triviality in $C$: $\varphi_\alpha(x) = x$ for every $x \in L_\alpha$. -/
lemma act_self (C : CrossedGroupAlgebra G K L) (α : G) {x : L} (hx : x ∈ C.grade α) :
    C.act α x = x := C.act_self' α hx

/-- Twisted commutativity in $C$: $\varphi_\beta(x) y = y x$ for $x \in L_\alpha$ and
$y \in L_\beta$. -/
lemma twisted_comm (C : CrossedGroupAlgebra G K L) (α β : G) {x y : L}
    (hx : x ∈ C.grade α) (hy : y ∈ C.grade β) : C.act β x * y = y * x := C.twisted_comm' α β hx hy

/-- The Frobenius trace (counit) functional $\varepsilon_C(x) = \eta(x, 1_L) : L \to_K K$ of a
crossed $G$-algebra $C$. -/
def trace (C : CrossedGroupAlgebra G K L) : L →ₗ[K] K := crossedTrace C.eta

/-- Pointwise evaluation formula for `CrossedGroupAlgebra.trace`. -/
@[simp, grind =]
lemma trace_apply (C : CrossedGroupAlgebra G K L) (x : L) : C.trace x = C.eta x 1 := by rfl

/-- Defining formula for `CrossedGroupAlgebra.trace`. -/
lemma trace_def (C : CrossedGroupAlgebra G K L) : C.trace = crossedTrace C.eta := by rfl

/-- The neutral-sector $K$-subalgebra $L_1 \le L$ of a crossed $G$-algebra $C$. -/
def gradeOneSubalgebra (C : CrossedGroupAlgebra G K L) : Subalgebra K L :=
  IsMulGradedSubmodule.gradeOneSubalgebra C.grade

/-- Membership characterization for `CrossedGroupAlgebra.gradeOneSubalgebra`. -/
@[simp, grind =]
lemma mem_gradeOneSubalgebra_iff (C : CrossedGroupAlgebra G K L) {x : L} :
    x ∈ C.gradeOneSubalgebra ↔ x ∈ C.grade 1 := Iff.rfl

/-- The underlying $K$-submodule of `CrossedGroupAlgebra.gradeOneSubalgebra` is `C.grade 1`. -/
@[simp, grind =]
lemma toSubmodule_gradeOneSubalgebra (C : CrossedGroupAlgebra G K L) :
    C.gradeOneSubalgebra.toSubmodule = C.grade 1 :=
  IsMulGradedSubmodule.toSubmodule_gradeOneSubalgebra C.grade

/-- Defining formula for `CrossedGroupAlgebra.gradeOneSubalgebra`. -/
lemma gradeOneSubalgebra_def (C : CrossedGroupAlgebra G K L) :
    C.gradeOneSubalgebra = IsMulGradedSubmodule.gradeOneSubalgebra C.grade := by rfl

/-- Bundled $K$-algebra automorphism $\varphi_\beta : L \simeq_{K\text{-}\mathrm{alg}} L$ of a
crossed $G$-algebra $C$ with explicit inverse $\varphi_{\beta^{-1}}$. -/
def actAlgEquiv (C : CrossedGroupAlgebra G K L) (β : G) : L ≃ₐ[K] L :=
  AlgEquiv.ofAlgHom (C.act β) (C.act β⁻¹)
    (AlgHom.ext fun x ↦ by simp [act_mul_apply])
    (AlgHom.ext fun x ↦ by simp [act_mul_apply])

/-- Forward evaluation formula for `CrossedGroupAlgebra.actAlgEquiv`. -/
@[simp, grind =]
lemma actAlgEquiv_apply (C : CrossedGroupAlgebra G K L) (β : G) (x : L) :
    C.actAlgEquiv β x = C.act β x := by rfl

/-- Inverse evaluation formula for `CrossedGroupAlgebra.actAlgEquiv`. -/
@[simp, grind =]
lemma actAlgEquiv_symm_apply (C : CrossedGroupAlgebra G K L) (β : G) (x : L) :
    (C.actAlgEquiv β).symm x = C.act β⁻¹ x := by rfl

/-- Underlying algebra homomorphism of `CrossedGroupAlgebra.actAlgEquiv`. -/
lemma actAlgEquiv_def (C : CrossedGroupAlgebra G K L) (β : G) :
    (C.actAlgEquiv β : L →ₐ[K] L) = C.act β := by rfl

/-- Bundled group homomorphism $\varphi : G \to \mathrm{Aut}_{K\text{-}\mathrm{alg}}(L)$ of a
crossed $G$-algebra $C$. -/
def actAlgEquivHom (C : CrossedGroupAlgebra G K L) : G →* (L ≃ₐ[K] L) where
  toFun := C.actAlgEquiv
  map_one' := AlgEquiv.ext fun x ↦ by simp
  map_mul' γ β := AlgEquiv.ext fun x ↦ AlgHom.congr_fun (C.act.map_mul γ β) x

/-- Pointwise evaluation formula for `CrossedGroupAlgebra.actAlgEquivHom`. -/
@[simp, grind =]
lemma actAlgEquivHom_apply (C : CrossedGroupAlgebra G K L) (β : G) :
    C.actAlgEquivHom β = C.actAlgEquiv β := by rfl

/-- Defining formula for `CrossedGroupAlgebra.actAlgEquivHom`. -/
lemma actAlgEquivHom_def (C : CrossedGroupAlgebra G K L) :
    (C.actAlgEquivHom : G → L ≃ₐ[K] L) = C.actAlgEquiv := by rfl

/-- Bundled $K$-linear automorphism $\varphi_\beta : L \simeq_K L$ of a crossed $G$-algebra $C$. -/
def actLinearEquiv (C : CrossedGroupAlgebra G K L) (β : G) : L ≃ₗ[K] L :=
  (C.actAlgEquiv β).toLinearEquiv

/-- Forward evaluation formula for `CrossedGroupAlgebra.actLinearEquiv`. -/
@[simp, grind =]
lemma actLinearEquiv_apply (C : CrossedGroupAlgebra G K L) (β : G) (x : L) :
    C.actLinearEquiv β x = C.act β x := by rfl

/-- Inverse evaluation formula for `CrossedGroupAlgebra.actLinearEquiv`. -/
@[simp, grind =]
lemma actLinearEquiv_symm_apply (C : CrossedGroupAlgebra G K L) (β : G) (x : L) :
    (C.actLinearEquiv β).symm x = C.act β⁻¹ x := by rfl

/-- Defining formula for `CrossedGroupAlgebra.actLinearEquiv`. -/
lemma actLinearEquiv_def (C : CrossedGroupAlgebra G K L) (β : G) :
    C.actLinearEquiv β = (C.actAlgEquiv β).toLinearEquiv := by rfl

/-- Bundled group homomorphism $\varphi : G \to \mathrm{Aut}_K(L)$ into the group of $K$-linear
automorphisms of $L$ induced by a crossed $G$-algebra $C$. -/
def actLinearEquivHom (C : CrossedGroupAlgebra G K L) : G →* (L ≃ₗ[K] L) where
  toFun := C.actLinearEquiv
  map_one' := LinearEquiv.ext fun x ↦ by simp
  map_mul' γ β := LinearEquiv.ext fun x ↦ AlgHom.congr_fun (C.act.map_mul γ β) x

/-- Pointwise evaluation formula for `CrossedGroupAlgebra.actLinearEquivHom`. -/
@[simp, grind =]
lemma actLinearEquivHom_apply (C : CrossedGroupAlgebra G K L) (β : G) :
    C.actLinearEquivHom β = C.actLinearEquiv β := by rfl

/-- Defining formula for `CrossedGroupAlgebra.actLinearEquivHom`. -/
lemma actLinearEquivHom_def (C : CrossedGroupAlgebra G K L) :
    (C.actLinearEquivHom : G → L ≃ₗ[K] L) = C.actLinearEquiv := by rfl

/-- Canonical $K$-linear conjugation isomorphism $\varphi_\beta|_{L_\alpha} : L_\alpha \simeq_K
L_{\beta\alpha\beta^{-1}}$ between homogeneous sectors of a crossed $G$-algebra $C$. -/
def sectorConjLinearEquiv (C : CrossedGroupAlgebra G K L) (α β : G) :
    C.grade α ≃ₗ[K] C.grade (β * α * β⁻¹) :=
  IsConjGradedAction.sectorConjLinearEquiv C.grade C.act α β

/-- Forward evaluation formula for `CrossedGroupAlgebra.sectorConjLinearEquiv`. -/
@[simp, grind =]
lemma sectorConjLinearEquiv_apply (C : CrossedGroupAlgebra G K L) (α β : G) (x : C.grade α) :
    ((C.sectorConjLinearEquiv α β x : C.grade (β * α * β⁻¹)) : L) = C.act β x.val := by rfl

/-- Inverse evaluation formula for `CrossedGroupAlgebra.sectorConjLinearEquiv`. -/
@[simp, grind =]
lemma sectorConjLinearEquiv_symm_apply (C : CrossedGroupAlgebra G K L) (α β : G)
    (y : C.grade (β * α * β⁻¹)) :
    (((C.sectorConjLinearEquiv α β).symm y : C.grade α) : L) = C.act β⁻¹ y.val := by rfl

/-- Defining formula for `CrossedGroupAlgebra.sectorConjLinearEquiv`. -/
lemma sectorConjLinearEquiv_def (C : CrossedGroupAlgebra G K L) (α β : G) :
    C.sectorConjLinearEquiv α β =
      IsConjGradedAction.sectorConjLinearEquiv C.grade C.act α β := by rfl

/-- Multiplication in the neutral-sector $K$-subalgebra $L_1$ of a crossed $G$-algebra is
commutative. -/
theorem gradeOneSubalgebra_mul_comm (C : CrossedGroupAlgebra G K L)
    (x y : C.gradeOneSubalgebra) : x * y = y * x :=
  Subtype.ext (IsTwistedCommutative.mul_comm_of_self C.act 1
    (C.mem_gradeOneSubalgebra_iff.mp x.property) (C.mem_gradeOneSubalgebra_iff.mp y.property))

/-- Commutative ring structure on the neutral-sector $K$-subalgebra $L_1$ of a crossed
$G$-algebra $C$. -/
@[expose, instance_reducible]
def commRingGradeOneSubalgebra (C : CrossedGroupAlgebra G K L) :
    CommRing C.gradeOneSubalgebra :=
  { (inferInstance : Ring C.gradeOneSubalgebra) with mul_comm := C.gradeOneSubalgebra_mul_comm }

/-- Symmetric twisted commutativity in a crossed $G$-algebra: $b a = \varphi_\beta(a) b$ for
$a \in L_\alpha$ and $b \in L_\beta$. -/
theorem mul_eq_act_mul (C : CrossedGroupAlgebra G K L) (α β : G) {a b : L}
    (ha : a ∈ C.grade α) (hb : b ∈ C.grade β) : b * a = C.act β a * b :=
  IsTwistedCommutative.mul_eq_act_mul α β ha hb

/-- Homogeneous sector commutativity $x y = y x$ for $x, y \in L_\alpha$ in a crossed
$G$-algebra. -/
theorem mul_comm_of_self (C : CrossedGroupAlgebra G K L) (α : G) {x y : L}
    (hx : x ∈ C.grade α) (hy : y ∈ C.grade α) : x * y = y * x :=
  IsTwistedCommutative.mul_comm_of_self C.act α hx hy

/-- Left centrality $z y = y z$ for $z \in L_1$ and $y \in L_\beta$ in a crossed $G$-algebra. -/
theorem mul_comm_of_mem_one_left (C : CrossedGroupAlgebra G K L) (β : G) {z y : L}
    (hz : z ∈ C.grade 1) (hy : y ∈ C.grade β) : z * y = y * z :=
  IsTwistedCommutative.mul_comm_of_mem_one_left C.act β hz hy

/-- Right centrality $x z = z x$ for $x \in L_\alpha$ and $z \in L_1$ in a crossed $G$-algebra. -/
theorem mul_comm_of_mem_one_right (C : CrossedGroupAlgebra G K L) (α : G) {x z : L}
    (hx : x ∈ C.grade α) (hz : z ∈ C.grade 1) : x * z = z * x :=
  IsTwistedCommutative.mul_comm_of_mem_one_right C.act α hx hz

/-- Turaev's action-multiplication identity $\varphi_\beta(z) y = z y$ for $z \in L_1$,
$y \in L_\beta$. -/
theorem act_mul_eq_mul_of_mem_one (C : CrossedGroupAlgebra G K L) (β : G) {z y : L}
    (hz : z ∈ C.grade 1) (hy : y ∈ C.grade β) : C.act β z * y = z * y :=
  IsTwistedCommutative.act_mul_eq_mul_of_mem_one β hz hy

/-- Turaev's annihilation identity $(\varphi_\beta(z) - z) y = 0$ for $z \in L_1$ and
$y \in L_\beta$. -/
theorem sub_act_mul_eq_zero_of_mem_one (C : CrossedGroupAlgebra G K L) (β : G) {z y : L}
    (hz : z ∈ C.grade 1) (hy : y ∈ C.grade β) : (C.act β z - z) * y = 0 :=
  IsTwistedCommutative.sub_act_mul_eq_zero_of_mem_one β hz hy

/-- When the homogeneous sectors $\{L_\beta\}_{\beta \in G}$ span $L$
($\bigsqcup_\beta L_\beta = \top$), the neutral sector $L_1$ is contained in `Subalgebra.center`. -/
theorem le_center_of_iSup_eq_top (C : CrossedGroupAlgebra G K L)
    (hspan : ⨆ β : G, C.grade β = ⊤) :
    C.grade 1 ≤ (Subalgebra.center K L).toSubmodule :=
  IsTwistedCommutative.le_center_of_iSup_eq_top C.act hspan

/-- In a crossed $G$-algebra, $\eta(x, y)$ coincides with the product trace $\varepsilon_C(x y)$. -/
theorem eta_eq_trace_mul (C : CrossedGroupAlgebra G K L) (x y : L) :
    C.eta x y = C.trace (x * y) :=
  IsCrossedFrobeniusForm.eta_eq_crossedTrace_mul C.grade C.eta x y

/-- As a $K$-bilinear form, $\eta$ equals the composition `(LinearMap.mul K L).compr₂ C.trace`. -/
theorem eta_eq_mul_compr₂_trace (C : CrossedGroupAlgebra G K L) :
    C.eta = (LinearMap.mul K L).compr₂ C.trace :=
  LinearMap.ext₂ C.eta_eq_trace_mul

/-- Frobenius trace symmetry $\varepsilon_C(x y) = \varepsilon_C(y x)$ in a crossed $G$-algebra. -/
theorem trace_mul_comm (C : CrossedGroupAlgebra G K L) (x y : L) :
    C.trace (x * y) = C.trace (y * x) :=
  IsCrossedFrobeniusForm.crossedTrace_mul_comm C.grade C.eta x y

/-- The Frobenius trace vanishes on every non-neutral sector $L_\alpha$ ($\alpha \ne 1$). -/
theorem trace_eq_zero_of_ne_one (C : CrossedGroupAlgebra G K L) {α : G} {x : L}
    (hx : x ∈ C.grade α) (hα : α ≠ 1) : C.trace x = 0 :=
  IsCrossedFrobeniusForm.crossedTrace_eq_zero_of_ne_one C.eta hx hα

/-- $G$-invariance $\varepsilon_C(\varphi_\beta(x)) = \varepsilon_C(x)$ of the Frobenius trace. -/
theorem trace_act (C : CrossedGroupAlgebra G K L) (β : G) (x : L) :
    C.trace (C.act β x) = C.trace x :=
  IsActionInvariantForm.crossedTrace_act C.eta C.act β x

end BundledAPI

section NonTautologyWitnesses

private def permFinTwoAct (K : Type*) [CommRing K] :
    Equiv.Perm (Fin 2) →* ((Fin 2 → K) →ₐ[K] (Fin 2 → K)) where
  toFun σ := (AlgEquiv.piCongrLeft' K (fun _ : Fin 2 ↦ K) σ).toAlgHom
  map_one' := by ext f i; rfl
  map_mul' τ σ := by ext f i; rfl

private lemma isCrossed_ground (G K : Type*) [Group G] [CommRing K] [DecidableEq G]
    (eta : K →ₗ[K] K →ₗ[K] K) (hsym : ∀ x y : K, eta x y = eta y x)
    (hassoc : ∀ x y z : K, eta (x * y) z = eta x (y * z)) :
    IsCrossed (fun α : G ↦ if α = 1 then ⊤ else (⊥ : Submodule K K)) eta 1 where
  one_mem := by simp
  mul_mem {α β x y} hx hy := by by_cases hα : α = 1 <;> by_cases hβ : β = 1 <;> simp_all
  eta_ortho {α β x y} hx hy hne := by by_cases hα : α = 1 <;> by_cases hβ : β = 1 <;> simp_all
  eta_symm := hsym
  eta_mul_assoc := hassoc
  act_mem α β {x} hx := by by_cases hα : α = 1 <;> simp_all
  eta_act _ _ _ := rfl
  act_self _ {_} _ := rfl
  twisted_comm _ _ {x y} _ _ := mul_comm x y

/-- Non-tautology witness for `IsMulGradedSubmodule`: over any group $G$ and nontrivial commutative
ring $K$, the zero submodule family $L_\alpha = \bot$ on $L = K$ violates $1 \in L_1$. -/
theorem exists_not_isMulGradedSubmodule (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ grade : G → Submodule K K, ¬ IsMulGradedSubmodule grade :=
  ⟨fun _ ↦ ⊥, fun h ↦ one_ne_zero ((Submodule.mem_bot K).mp h.one_mem)⟩

/-- Non-tautology witness for `IsCrossedFrobeniusForm`: over any group $G$ and nontrivial
commutative ring $K$, the asymmetric $K$-bilinear form $\eta((x_1, x_2), (y_1, y_2)) = x_1 y_2$ on
$K \times K$ violates Frobenius symmetry. -/
theorem exists_not_isCrossedFrobeniusForm (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ (grade : G → Submodule K (K × K)) (eta : (K × K) →ₗ[K] (K × K) →ₗ[K] K),
      ¬ IsCrossedFrobeniusForm grade eta := by
  let B : (K × K) →ₗ[K] (K × K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun x y ↦ x.1 * y.2)
      (fun x y z ↦ by simp [add_mul]) (fun r x y ↦ by simp [mul_assoc])
      (fun x y z ↦ by simp [mul_add]) (fun r x y ↦ by simp [mul_left_comm])
  refine ⟨fun _ ↦ ⊥, B, fun h ↦ ?_⟩
  have h1 := h.eta_symm (1, 0) (0, 1)
  simp [B] at h1

/-- Non-tautology witness for `IsConjGradedAction`: for $S_2$ acting on $K^{\{0, 1\}}$ by
coordinate permutation over a nontrivial commutative ring $K$, the grading concentrated on
$\{f \mid f(1) = 0\}$ at $1 \in S_2$ violates conjugation grading under $(0\,1)$. -/
theorem exists_not_isConjGradedAction (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ (grade : Equiv.Perm (Fin 2) → Submodule K (Fin 2 → K))
      (act : Equiv.Perm (Fin 2) →* ((Fin 2 → K) →ₐ[K] (Fin 2 → K))),
      ¬ IsConjGradedAction grade act := by
  classical
  let grade : Equiv.Perm (Fin 2) → Submodule K (Fin 2 → K) := fun σ ↦
    if σ = 1 then LinearMap.ker (LinearMap.proj (1 : Fin 2)) else ⊥
  refine ⟨grade, permFinTwoAct K, fun h ↦ ?_⟩
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  have he₀ : e₀ ∈ grade 1 := by simp [grade, e₀]
  have hact := h.act_mem 1 (Equiv.swap 0 1) he₀
  simp [grade, permFinTwoAct, e₀] at hact

/-- Non-tautology witness for `IsActionInvariantForm`: for $S_2$ acting on $K^{\{0, 1\}}$ by
coordinate permutation over a nontrivial commutative ring $K$, the first-coordinate bilinear form
$\eta(f, g) = f(0) g(0)$ violates action invariance under $(0\,1)$. -/
theorem exists_not_isActionInvariantForm (K : Type*) [CommRing K] [Nontrivial K] :
    ∃ (eta : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K)
      (act : Equiv.Perm (Fin 2) →* ((Fin 2 → K) →ₐ[K] (Fin 2 → K))),
      ¬ IsActionInvariantForm eta act := by
  let B : (Fin 2 → K) →ₗ[K] (Fin 2 → K) →ₗ[K] K :=
    LinearMap.mk₂ K (fun f g ↦ f 0 * g 0)
      (fun f g h ↦ by simp [add_mul]) (fun r f g ↦ by simp [mul_assoc])
      (fun f g h ↦ by simp [mul_add]) (fun r f g ↦ by simp [mul_left_comm])
  refine ⟨B, permFinTwoAct K, fun h ↦ ?_⟩
  let e₀ : Fin 2 → K := fun i ↦ if i = 0 then 1 else 0
  have h1 := h.eta_act (Equiv.swap 0 1) e₀ e₀
  simp [B, permFinTwoAct, e₀] at h1

/-- Non-tautology witness for `IsTwistedCommutative`: over any group $G$ and nontrivial commutative
ring $K$, equipping the non-commutative group algebra $K[S_3]$ with the trivial $G$-action and full
grading $L_\alpha = K[S_3]$ violates twisted commutativity. -/
theorem exists_not_isTwistedCommutative (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ (grade : G → Submodule K (MonoidAlgebra K (Equiv.Perm (Fin 3))))
      (act : G →* (MonoidAlgebra K (Equiv.Perm (Fin 3)) →ₐ[K]
        MonoidAlgebra K (Equiv.Perm (Fin 3)))),
      ¬ IsTwistedCommutative grade act := by
  refine ⟨fun _ ↦ ⊤, 1, fun h ↦ ?_⟩
  have hc := h.twisted_comm 1 1 (x := MonoidAlgebra.single (Equiv.swap (0 : Fin 3) 1) (1 : K))
    (y := MonoidAlgebra.single (Equiv.swap (1 : Fin 3) 2) (1 : K)) trivial trivial
  simp only [MonoidHom.one_apply, AlgHom.one_apply, MonoidAlgebra.single_mul_single, one_mul,
    MonoidAlgebra.single_left_inj (one_ne_zero : (1 : K) ≠ 0)] at hc
  exact absurd hc (by decide)

/-- Positive non-vacuity witness for `CrossedGroupAlgebra.IsCrossed` on a nontrivial commutative
ground ring $K$ graded in degree $1 \in G$. -/
theorem exists_ground_isCrossed (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ (grade : G → Submodule K K) (eta : K →ₗ[K] K →ₗ[K] K) (act : G →* (K →ₐ[K] K)),
      Nontrivial K ∧ IsCrossed grade eta act := by
  classical
  exact ⟨fun α ↦ if α = 1 then ⊤ else ⊥, LinearMap.mul K K, 1, inferInstance,
    isCrossed_ground G K (LinearMap.mul K K) mul_comm mul_assoc⟩

end NonTautologyWitnesses

section NondegenerateCrossedPairing

variable {G K L : Type*} [Group G] [CommRing K] [Ring L] [Algebra K L]

/-- Two-sided nondegeneracy of the Frobenius bilinear form $\eta$ of a crossed $G$-algebra $C$:
`C.eta` is nondegenerate in the sense of `LinearMap.Nondegenerate`. -/
class IsNondegenerate (C : CrossedGroupAlgebra G K L) : Prop where
  /-- Nondegeneracy (`LinearMap.Nondegenerate`) of the Frobenius bilinear form $\eta$. -/
  nondegenerate : C.eta.Nondegenerate

/-- Triviality of the left radical of $\eta$ for a nondegenerate crossed $G$-algebra. -/
theorem IsNondegenerate.eq_zero_of_eta_eq_zero_left {C : CrossedGroupAlgebra G K L}
    (hnd : C.IsNondegenerate) {x : L} (hx : ∀ y : L, C.eta x y = 0) : x = 0 :=
  hnd.nondegenerate.1 x hx

/-- Triviality of the right radical of $\eta$ for a nondegenerate crossed $G$-algebra. -/
theorem IsNondegenerate.eq_zero_of_eta_eq_zero_right {C : CrossedGroupAlgebra G K L}
    (hnd : C.IsNondegenerate) {y : L} (hy : ∀ x : L, C.eta x y = 0) : y = 0 :=
  hnd.nondegenerate.2 y hy

/-- Equivalence between `CrossedGroupAlgebra.IsNondegenerate` and Mathlib's bilinear-form
nondegeneracy predicate `LinearMap.Nondegenerate` on `CrossedGroupAlgebra.eta`. -/
@[grind =]
theorem isNondegenerate_iff_nondegenerate (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔ C.eta.Nondegenerate :=
  ⟨fun h ↦ h.nondegenerate, fun h ↦ ⟨h⟩⟩

/-- Pointwise radical characterization of `CrossedGroupAlgebra.IsNondegenerate`: both the left and
right radicals of `CrossedGroupAlgebra.eta` vanish. -/
theorem isNondegenerate_iff (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔
      (∀ x : L, (∀ y : L, C.eta x y = 0) → x = 0) ∧
        (∀ y : L, (∀ x : L, C.eta x y = 0) → y = 0) :=
  C.isNondegenerate_iff_nondegenerate

/-- Bridge between `CrossedGroupAlgebra.IsNondegenerate` and `LinearMap.IsFrobeniusFunctional` on
`CrossedGroupAlgebra.trace`. -/
theorem isNondegenerate_iff_isFrobeniusFunctional (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔ C.trace.IsFrobeniusFunctional := by
  rw [isNondegenerate_iff_nondegenerate, LinearMap.isFrobeniusFunctional_iff]
  simp only [← C.eta_eq_trace_mul]
  rfl

/-- Bridge between `CrossedGroupAlgebra.IsNondegenerate` and
`LinearMap.IsSymmetricFrobeniusFunctional` on `CrossedGroupAlgebra.trace`. -/
theorem isNondegenerate_iff_isSymmetricFrobeniusFunctional (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔ C.trace.IsSymmetricFrobeniusFunctional :=
  ⟨fun h ↦ ⟨C.isNondegenerate_iff_isFrobeniusFunctional.mp h, C.trace_mul_comm⟩,
    fun h ↦ C.isNondegenerate_iff_isFrobeniusFunctional.mpr h.isFrobeniusFunctional⟩

/-- Because $\eta$ is symmetric in every crossed $G$-algebra, left nondegeneracy alone implies
full two-sided nondegeneracy `CrossedGroupAlgebra.IsNondegenerate`. -/
theorem isNondegenerate_of_left (C : CrossedGroupAlgebra G K L)
    (hleft : ∀ {x : L}, (∀ y : L, C.eta x y = 0) → x = 0) :
    C.IsNondegenerate :=
  ⟨⟨fun _ ↦ hleft, fun _ hy ↦ hleft fun x ↦ by rw [C.eta_symm, hy]⟩⟩

/-- Because $\eta$ is symmetric in every crossed $G$-algebra, right nondegeneracy alone implies
full two-sided nondegeneracy `CrossedGroupAlgebra.IsNondegenerate`. -/
theorem isNondegenerate_of_right (C : CrossedGroupAlgebra G K L)
    (hright : ∀ {y : L}, (∀ x : L, C.eta x y = 0) → y = 0) :
    C.IsNondegenerate :=
  ⟨⟨fun _ hx ↦ hright fun y ↦ by rw [C.eta_symm, hx], fun _ ↦ hright⟩⟩

/-- Because $\eta$ is symmetric, `CrossedGroupAlgebra.IsNondegenerate` is equivalent to
`LinearMap.SeparatingLeft` on `CrossedGroupAlgebra.eta`. -/
theorem isNondegenerate_iff_separatingLeft (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔ C.eta.SeparatingLeft :=
  ⟨fun h ↦ h.nondegenerate.1, fun h ↦ C.isNondegenerate_of_left fun hx ↦ h _ hx⟩

/-- Because $\eta$ is symmetric, `CrossedGroupAlgebra.IsNondegenerate` is equivalent to
`LinearMap.SeparatingRight` on `CrossedGroupAlgebra.eta`. -/
theorem isNondegenerate_iff_separatingRight (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔ C.eta.SeparatingRight :=
  ⟨fun h ↦ h.nondegenerate.2, fun h ↦ C.isNondegenerate_of_right fun hy ↦ h _ hy⟩

/-- Left injectivity of a nondegenerate crossed Frobenius pairing: if $\eta(x_1, y) = \eta(x_2, y)$
for all $y \in L$, then $x_1 = x_2$. -/
theorem IsNondegenerate.eq_of_eta_eq_left {C : CrossedGroupAlgebra G K L} [hnd : C.IsNondegenerate]
    {x₁ x₂ : L} (h : ∀ y : L, C.eta x₁ y = C.eta x₂ y) : x₁ = x₂ :=
  sub_eq_zero.mp (hnd.eq_zero_of_eta_eq_zero_left fun y ↦ by
    rw [map_sub, LinearMap.sub_apply, h y, sub_self])

/-- Right injectivity of a nondegenerate crossed Frobenius pairing: if $\eta(x, y_1) = \eta(x, y_2)$
for all $x \in L$, then $y_1 = y_2$. -/
theorem IsNondegenerate.eq_of_eta_eq_right {C : CrossedGroupAlgebra G K L}
    [hnd : C.IsNondegenerate] {y₁ y₂ : L} (h : ∀ x : L, C.eta x y₁ = C.eta x y₂) : y₁ = y₂ :=
  sub_eq_zero.mp (hnd.eq_zero_of_eta_eq_zero_right fun x ↦ by rw [map_sub, h x, sub_self])

/-- Characterization of `CrossedGroupAlgebra.IsNondegenerate` via two-sided injectivity of the
Frobenius pairing $\eta$. -/
theorem isNondegenerate_iff_injective (C : CrossedGroupAlgebra G K L) :
    C.IsNondegenerate ↔
      (∀ x₁ x₂ : L, (∀ y : L, C.eta x₁ y = C.eta x₂ y) → x₁ = x₂) ∧
        (∀ y₁ y₂ : L, (∀ x : L, C.eta x y₁ = C.eta x y₂) → y₁ = y₂) :=
  ⟨fun hnd ↦ ⟨fun _ _ ↦ @IsNondegenerate.eq_of_eta_eq_left _ _ _ _ _ _ _ C hnd _ _,
      fun _ _ ↦ @IsNondegenerate.eq_of_eta_eq_right _ _ _ _ _ _ _ C hnd _ _⟩,
    fun ⟨hl, hr⟩ ↦
      ⟨⟨fun x hx ↦ hl x 0 fun y ↦ by rw [hx y, map_zero, LinearMap.zero_apply],
        fun y hy ↦ hr y 0 fun x ↦ by rw [hy x, map_zero]⟩⟩⟩

end NondegenerateCrossedPairing

/-- Positive non-vacuity witness for `CrossedGroupAlgebra.IsNondegenerate` on a nontrivial
commutative ground ring $K$ with multiplication pairing $\eta(x, y) = x y$. -/
theorem exists_ground_isNondegenerate (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ C : CrossedGroupAlgebra G K K, Nontrivial K ∧ C.IsNondegenerate := by
  classical
  have := isCrossed_ground G K (LinearMap.mul K K) mul_comm mul_assoc
  exact ⟨mkOfClass (fun α ↦ if α = 1 then ⊤ else ⊥) (LinearMap.mul K K) 1, inferInstance,
    isNondegenerate_of_left _ fun hx ↦ by simpa using hx 1⟩

/-- Negative non-tautology witness for `CrossedGroupAlgebra.IsNondegenerate` on a nontrivial
commutative ground ring $K$ with zero pairing $\eta = 0$. -/
theorem exists_ground_not_isNondegenerate (G K : Type*) [Group G] [CommRing K] [Nontrivial K] :
    ∃ C : CrossedGroupAlgebra G K K, Nontrivial K ∧ ¬ C.IsNondegenerate := by
  classical
  have := isCrossed_ground G K (0 : K →ₗ[K] K →ₗ[K] K) (fun _ _ ↦ rfl) (fun _ _ _ ↦ rfl)
  exact ⟨mkOfClass (fun α ↦ if α = 1 then ⊤ else ⊥) 0 1, inferInstance,
    fun hnd ↦ one_ne_zero (hnd.eq_zero_of_eta_eq_zero_left fun _ ↦ rfl)⟩

end CrossedGroupAlgebra

end PaperLib

end
