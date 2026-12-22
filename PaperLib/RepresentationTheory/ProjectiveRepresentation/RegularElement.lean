module

public import TauCeti.Algebra.GroupAction.Trivial
public import TauCeti.Algebra.MonoidAlgebra.Twisted.Basic
public import TauCeti.GroupTheory.GroupExtension.Cohomology

/-!
# Regular Elements and the Center of the Twisted Group Algebra

This module develops the theory of $\alpha$-regular elements of a group $G$ with respect to a
normalized factor set $\alpha : G \to G \to k^\times$ and proves Karpilovsky's basis and dimension
theorem for the center $Z(k_\alpha[G])$ of the twisted group algebra.

## Main declarations

* `TauCeti.twistedConjScalar`: the scalar $\alpha(x, g)\,\alpha(xg, x^{-1})\,\alpha(x, x^{-1})^{-1}$
  governing basis conjugation $e_x e_g e_x^{-1} = \mathrm{twistedConjScalar}(\alpha, x, g)\,
  e_{xgx^{-1}}$ in $k_\alpha[G]$, satisfying a multiplicative $1$-cocycle law along conjugation.
* `TauCeti.TwistedMonoidAlgebra.ofUnit`: the basis element $e_g \in k_\alpha[G]$ promoted to an
  explicit unit in $(k_\alpha[G])^\times$ with inverse $\alpha(g, g^{-1})^{-1} e_{g^{-1}}$.
* `TauCeti.IsAlphaRegular` and `TauCeti.IsAlphaRegularClass`: $\alpha$-regularity of group elements
  ($\alpha(x, g) = \alpha(g, x)$ for all $x \in C_G(g)$) and its descent to conjugacy classes
  `ConjClasses G`, invariant under conjugation, coboundary rescaling, and cohomology class in
  $H^2(G, k^\times)$.
* `TauCeti.twistedCosetConj`, `TauCeti.twistedClassSum`,
  `TauCeti.TwistedMonoidAlgebra.centerBasis`, `TauCeti.TwistedMonoidAlgebra.finrank_center`, and
  `TauCeti.TwistedMonoidAlgebra.rank_center`: coset-invariant twisted conjugates of $\alpha$-regular
  elements, central twisted class sums, the canonical basis of $Z(k_\alpha[G])$ indexed by
  $\alpha$-regular conjugacy classes over an integral domain, and Karpilovsky's dimension and rank
  formulas.
-/

public section

namespace TauCeti

/-! ### Section 1: Twisted Conjugation Scalars and $\alpha$-Regular Elements -/

section TwistedConjScalar

variable {k G : Type*} [CommSemiring k] [Group G]

/-- The **twisted conjugation scalar** for `α : G → G → kˣ`, governing basis conjugation
`e_x * e_g * e_x⁻¹ = twistedConjScalar α x g • e_{xgx⁻¹}` in `k_α[G]`. -/
def twistedConjScalar (α : G → G → kˣ) (x g : G) : kˣ :=
  α x g * α (x * g) x⁻¹ * (α x x⁻¹)⁻¹

/-- Definitional unfolding of `TauCeti.twistedConjScalar`. -/
theorem twistedConjScalar_def (α : G → G → kˣ) (x g : G) :
    twistedConjScalar α x g = α x g * α (x * g) x⁻¹ * (α x x⁻¹)⁻¹ := by rfl

/-- For the trivial factor set `1`, the twisted conjugation scalar is identically `1`. -/
@[simp]
theorem twistedConjScalar_trivial (x g : G) : twistedConjScalar (1 : G → G → kˣ) x g = 1 := by
  simp [twistedConjScalar_def]

section FactorSet

variable {α : G → G → kˣ} [IsFactorSet α]

/-- Conjugating by the identity element `1 : G` has twisted conjugation scalar `1`. -/
@[simp, grind =]
theorem twistedConjScalar_one_left (g : G) : twistedConjScalar α 1 g = 1 := by
  simp [twistedConjScalar_def, IsFactorSet.one_left (α := α), IsFactorSet.one_right (α := α)]

/-- Conjugating the identity element `1 : G` by any `x : G` has twisted conjugation scalar `1`. -/
@[simp, grind =]
theorem twistedConjScalar_one_right (x : G) : twistedConjScalar α x 1 = 1 := by
  simp [twistedConjScalar_def, IsFactorSet.one_right (α := α)]

/-- On commuting elements `Commute x g`, the twisted conjugation scalar simplifies to the
commutator ratio `α x g * (α g x)⁻¹` via the `2`-cocycle identity at `(g, x, x⁻¹)`. -/
theorem twistedConjScalar_of_commute {x g : G} (h : Commute x g) :
    twistedConjScalar α x g = α x g * (α g x)⁻¹ := by
  have hcoc : α (x * g) x⁻¹ * α g x = α x x⁻¹ := by
    have hc := IsFactorSet.cocycle (α := α) g x x⁻¹
    rwa [h.symm.eq, mul_inv_cancel, IsFactorSet.one_right (α := α), mul_one] at hc
  have hinv : α (x * g) x⁻¹ * (α x x⁻¹)⁻¹ = (α g x)⁻¹ := by
    rw [← hcoc, mul_inv, mul_inv_cancel_left]
  rw [twistedConjScalar_def, mul_assoc, hinv]

end FactorSet

end TwistedConjScalar

namespace TwistedMonoidAlgebra

section MonoidBasisCoords

variable {k G : Type*} [CommSemiring k] [Monoid G] {α : G → G → kˣ} [IsFactorSet α]

/-- Coordinate of `of g` at `g` in `TwistedMonoidAlgebra.basis`. -/
@[simp, grind =]
theorem basis_repr_of_self (g : G) : (basis k G α).repr (of g) g = 1 := by
  rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_same]

private theorem basis_repr_of_of_ne {g h : G} (hne : g ≠ h) : (basis k G α).repr (of g) h = 0 := by
  rw [← basis_apply, Module.Basis.repr_self, Finsupp.single_eq_of_ne hne.symm]

/-- Scalar multiples of a single basis element `of g` determine the scalar in `k`. -/
theorem eq_of_smul_of_eq {a b : k} {g : G}
    (h : a • (of g : twistedMonoidAlgebra k G α) = b • of g) : a = b := by
  have hrepr := congrArg (fun z ↦ (basis k G α).repr z g) h
  simpa only [map_smul, FunLike.coe_smul, Pi.smul_apply, basis_repr_of_self, smul_eq_mul,
    mul_one] using hrepr

/-- Two commuting monoid elements `x` and `g` have commuting basis elements `of x` and `of g` in
`k_α[G]` if and only if `α x g = α g x`, over any commutative semiring `k`. -/
theorem commute_of_iff_of_commute {x g : G} (h : Commute x g) :
    Commute (of x : twistedMonoidAlgebra k G α) (of g) ↔ α x g = α g x := by
  rw [commute_iff_eq, of_mul_of, of_mul_of, h.eq]
  exact ⟨fun heq ↦ Units.ext (eq_of_smul_of_eq heq), fun heq ↦ by rw [heq]⟩

end MonoidBasisCoords

section OfUnit

variable {k G : Type*} [CommSemiring k] [Group G] {α : G → G → kˣ} [IsFactorSet α]

/-- The basis element `TwistedMonoidAlgebra.of g` promoted to an explicit unit of `k_α[G]`, with
two-sided inverse `(α g g⁻¹)⁻¹ • of g⁻¹`. -/
noncomputable def ofUnit (g : G) : (twistedMonoidAlgebra k G α)ˣ where
  val := of g
  inv := (((α g g⁻¹)⁻¹ : kˣ) : k) • of g⁻¹
  val_inv := by simp [smul_smul, ← Units.val_mul]
  inv_val := by simp [smul_smul, ← Units.val_mul, IsFactorSet.apply_inv_eq_inv_apply α g]

/-- Underlying algebra element of `ofUnit g`. -/
@[simp, grind =]
theorem val_ofUnit (g : G) : Units.val (ofUnit (k := k) (α := α) g) = of g := by rfl

/-- Underlying algebra element of `(ofUnit g)⁻¹`. -/
@[simp, grind =]
theorem val_inv_ofUnit (g : G) :
    Units.val (ofUnit (k := k) (α := α) g)⁻¹ = (((α g g⁻¹)⁻¹ : kˣ) : k) • of g⁻¹ := by rfl

/-- At `1 : G`, `ofUnit 1` is the identity unit. -/
@[simp, grind =]
theorem ofUnit_one : (ofUnit 1 : (twistedMonoidAlgebra k G α)ˣ) = 1 := Units.ext of_one

/-- **Basis conjugation formula in `k_α[G]`.** Conjugating `of g` by `ofUnit x` scales
`of (x * g * x⁻¹)` by `twistedConjScalar α x g`. -/
theorem ofUnit_conj_of (x g : G) :
    Units.val (ofUnit (k := k) (α := α) x) * of g * Units.val (ofUnit (k := k) (α := α) x)⁻¹ =
      (twistedConjScalar α x g : k) • of (x * g * x⁻¹) := by
  rw [val_ofUnit, val_inv_ofUnit, of_mul_of, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    of_mul_of, smul_smul, smul_smul, twistedConjScalar_def, Units.val_mul, Units.val_mul]
  congr 1
  ring

/-- The product `ofUnit x * ofUnit y` differs from `ofUnit (x * y)` by the central unit `α x y`. -/
theorem ofUnit_mul_ofUnit (x y : G) :
    (ofUnit x : (twistedMonoidAlgebra k G α)ˣ) * ofUnit y =
      Units.map (algebraMap k (twistedMonoidAlgebra k G α)).toMonoidHom (α x y) *
        ofUnit (x * y) := by
  apply Units.ext
  simp [Algebra.algebraMap_eq_smul_one]

end OfUnit

end TwistedMonoidAlgebra

section MonoidRegular

variable {k G : Type*} [CommSemiring k] [Monoid G]

/-- An element `g : G` is **$\alpha$-regular** (`IsAlphaRegular α g`) if `α x g = α g x` for every
element `x : G` commuting with `g`. -/
def IsAlphaRegular (α : G → G → kˣ) (g : G) : Prop :=
  ∀ x : G, Commute x g → α x g = α g x

/-- Definitional unfolding of `TauCeti.IsAlphaRegular`. -/
theorem isAlphaRegular_def (α : G → G → kˣ) (g : G) :
    IsAlphaRegular α g = ∀ x : G, Commute x g → α x g = α g x := by rfl

/-- Logical characterization of `TauCeti.IsAlphaRegular`. -/
@[grind =]
theorem isAlphaRegular_iff {α : G → G → kˣ} {g : G} :
    IsAlphaRegular α g ↔ ∀ x : G, Commute x g → α x g = α g x := by rfl

/-- The identity element `1 : G` is $\alpha$-regular for every normalized factor set `α`. -/
@[simp]
theorem isAlphaRegular_one {α : G → G → kˣ} [IsFactorSet α] : IsAlphaRegular α 1 := fun _ _ ↦ by
  rw [IsFactorSet.one_left (α := α), IsFactorSet.one_right (α := α)]

/-- Every element of `G` is regular with respect to the trivial factor set `1`. -/
@[simp]
theorem isAlphaRegular_trivial (g : G) : IsAlphaRegular (1 : G → G → kˣ) g := fun _ _ ↦ rfl

/-- `g` is $\alpha$-regular iff `of g` commutes with `of x` in `k_α[G]` whenever `Commute x g`. -/
theorem isAlphaRegular_iff_commute_of {α : G → G → kˣ} [IsFactorSet α] {g : G} :
    IsAlphaRegular α g ↔
      ∀ x : G, Commute x g → Commute (TwistedMonoidAlgebra.of x : twistedMonoidAlgebra k G α)
        (TwistedMonoidAlgebra.of g) := by
  rw [isAlphaRegular_iff]
  exact forall₂_congr fun x hx ↦ (TwistedMonoidAlgebra.commute_of_iff_of_commute hx).symm

/-- **Coboundary invariance of $\alpha$-regularity.** Rescaling `α` by the coboundary of any
cochain `c : G → kˣ` preserves the set of $\alpha$-regular elements. -/
@[simp]
theorem isAlphaRegular_rescale_iff {α : G → G → kˣ} (c : G → kˣ) (g : G) :
    IsAlphaRegular (fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α g₁ g₂) g ↔
      IsAlphaRegular α g := by
  simp only [isAlphaRegular_iff]
  refine forall₂_congr fun x hx ↦ ?_
  rw [hx.eq, mul_comm (c x) (c g), mul_right_inj]

/-- A conjugacy class `q : ConjClasses G` is **$\alpha$-regular** if all of its representatives in
`G` are $\alpha$-regular. -/
def IsAlphaRegularClass (α : G → G → kˣ) (q : ConjClasses G) : Prop :=
  ∀ g : G, ConjClasses.mk g = q → IsAlphaRegular α g

/-- Definitional unfolding of `TauCeti.IsAlphaRegularClass`. -/
theorem isAlphaRegularClass_def (α : G → G → kˣ) (q : ConjClasses G) :
    IsAlphaRegularClass α q = ∀ g : G, ConjClasses.mk g = q → IsAlphaRegular α g := by rfl

/-- Logical characterization of `TauCeti.IsAlphaRegularClass`. -/
@[grind =]
theorem isAlphaRegularClass_iff {α : G → G → kˣ} {q : ConjClasses G} :
    IsAlphaRegularClass α q ↔ ∀ g : G, ConjClasses.mk g = q → IsAlphaRegular α g := by rfl

/-- Every conjugacy class of `G` is regular with respect to the trivial factor set `1`. -/
@[simp]
theorem isAlphaRegularClass_trivial (q : ConjClasses G) :
    IsAlphaRegularClass (1 : G → G → kˣ) q := fun g _ ↦ isAlphaRegular_trivial g

/-- Rescaling `α` by the coboundary of `c : G → kˣ` preserves $\alpha$-regular conjugacy classes. -/
@[simp]
theorem isAlphaRegularClass_rescale_iff {α : G → G → kˣ} (c : G → kˣ) (q : ConjClasses G) :
    IsAlphaRegularClass (fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α g₁ g₂) q ↔
      IsAlphaRegularClass α q := by
  simp only [isAlphaRegularClass_iff, isAlphaRegular_rescale_iff]

end MonoidRegular

section GroupRegular

variable {k G : Type*} [CommSemiring k] [Group G] {α : G → G → kˣ}

/-- An element `g : G` of a group is $\alpha$-regular if and only if `α x g = α g x` for every
`x ∈ Subgroup.centralizer {g}`. -/
theorem isAlphaRegular_iff_mem_centralizer {g : G} :
    IsAlphaRegular α g ↔ ∀ x ∈ Subgroup.centralizer {g}, α x g = α g x := by
  simp only [isAlphaRegular_iff, Subgroup.mem_centralizer_singleton_iff, commute_iff_eq, eq_comm]

variable [IsFactorSet α]

/-- An element `g : G` of a group is $\alpha$-regular if and only if `twistedConjScalar α x g = 1`
for every `x ∈ Subgroup.centralizer {g}`. -/
theorem isAlphaRegular_iff_twistedConjScalar_eq_one {g : G} :
    IsAlphaRegular α g ↔ ∀ x ∈ Subgroup.centralizer {g}, twistedConjScalar α x g = 1 := by
  rw [isAlphaRegular_iff_mem_centralizer]
  refine forall₂_congr fun x hx ↦ ?_
  have hcomm : Commute x g := by
    rw [commute_iff_eq]; exact Subgroup.mem_centralizer_singleton_iff.mp hx
  rw [twistedConjScalar_of_commute hcomm, mul_inv_eq_one]

/-- **Multiplicative `1`-cocycle law for twisted conjugation scalars.** -/
theorem twistedConjScalar_mul (x y g : G) :
    twistedConjScalar α (x * y) g =
      twistedConjScalar α x (y * g * y⁻¹) * twistedConjScalar α y g := by
  let A := twistedMonoidAlgebra k G α
  let ux : Aˣ := TwistedMonoidAlgebra.ofUnit x
  let uy : Aˣ := TwistedMonoidAlgebra.ofUnit y
  let uxy : Aˣ := TwistedMonoidAlgebra.ofUnit (x * y)
  let z : Aˣ := Units.map (algebraMap k A).toMonoidHom (α x y)
  have hz_comm : ∀ a : A, z.val * a * (z⁻¹).val = a := fun a ↦ by
    have hc : Commute z.val a := Algebra.commutes (α x y : k) a
    rw [hc.eq, mul_assoc, Units.mul_inv, mul_one]
  have hconj : uxy.val * TwistedMonoidAlgebra.of g * (uxy⁻¹).val =
      ux.val * (uy.val * TwistedMonoidAlgebra.of g * (uy⁻¹).val) * (ux⁻¹).val := by
    have hmul : ux * uy = z * uxy :=
      TwistedMonoidAlgebra.ofUnit_mul_ofUnit (k := k) (α := α) x y
    have hval : ux.val * uy.val = z.val * uxy.val := congrArg Units.val hmul
    have hinv : ((ux * uy)⁻¹).val = (uxy⁻¹).val * (z⁻¹).val := by
      simpa only [mul_inv_rev, Units.val_mul] using congrArg (fun u : Aˣ ↦ (u⁻¹).val) hmul
    calc
      uxy.val * TwistedMonoidAlgebra.of g * (uxy⁻¹).val
        = z.val * (uxy.val * TwistedMonoidAlgebra.of g * (uxy⁻¹).val) * (z⁻¹).val :=
          (hz_comm _).symm
      _ = (z.val * uxy.val) * TwistedMonoidAlgebra.of g * ((uxy⁻¹).val * (z⁻¹).val) := by
          simp only [mul_assoc]
      _ = (ux.val * uy.val) * TwistedMonoidAlgebra.of g * ((ux * uy)⁻¹).val := by
          rw [← hval, ← hinv]
      _ = ux.val * (uy.val * TwistedMonoidAlgebra.of g * (uy⁻¹).val) * (ux⁻¹).val := by
          simp only [mul_inv_rev, Units.val_mul, mul_assoc]
  dsimp only [ux, uy, uxy] at hconj
  rw [TwistedMonoidAlgebra.ofUnit_conj_of, TwistedMonoidAlgebra.ofUnit_conj_of,
    Algebra.mul_smul_comm, Algebra.smul_mul_assoc, TwistedMonoidAlgebra.ofUnit_conj_of,
    smul_smul] at hconj
  have hgrp : x * (y * g * y⁻¹) * x⁻¹ = x * y * g * (x * y)⁻¹ := by group
  rw [hgrp] at hconj
  apply Units.ext
  rw [Units.val_mul, mul_comm]
  exact TwistedMonoidAlgebra.eq_of_smul_of_eq hconj

/-- **Conjugacy invariance of $\alpha$-regularity.** Every conjugate of an $\alpha$-regular element
is $\alpha$-regular. -/
theorem IsAlphaRegular.conj {g : G} (hg : IsAlphaRegular α g) (h : G) :
    IsAlphaRegular α (h * g * h⁻¹) := by
  rw [isAlphaRegular_iff]
  intro y hy
  let x : G := h⁻¹ * y * h
  have hx : Commute x g := by
    rw [commute_iff_eq]
    calc
      h⁻¹ * y * h * g = h⁻¹ * (y * (h * g * h⁻¹)) * h := by group
      _ = h⁻¹ * (h * g * h⁻¹ * y) * h := by rw [hy.eq]
      _ = g * (h⁻¹ * y * h) := by group
  have hxg : x * g * x⁻¹ = g := by rw [hx.eq, mul_inv_cancel_right]
  have hyh : y * h = h * x := by simp [x, mul_assoc]
  have hc₁ := twistedConjScalar_mul (α := α) y h g
  have hc₂ := twistedConjScalar_mul (α := α) h x g
  rw [hyh, hc₂, hxg, mul_comm (twistedConjScalar α h g), mul_left_inj] at hc₁
  rw [twistedConjScalar_of_commute hy, twistedConjScalar_of_commute hx, hg x hx,
    mul_inv_cancel] at hc₁
  exact mul_inv_eq_one.mp hc₁.symm

/-- Conjugation by `h : G` preserves $\alpha$-regularity. -/
@[simp, grind =]
theorem isAlphaRegular_conj_iff (h g : G) :
    IsAlphaRegular α (h * g * h⁻¹) ↔ IsAlphaRegular α g := by
  refine ⟨fun hconj ↦ ?_, fun hg ↦ hg.conj h⟩
  have hgrp : h⁻¹ * (h * g * h⁻¹) * (h⁻¹)⁻¹ = g := by group
  simpa only [hgrp] using hconj.conj h⁻¹

/-- The conjugacy class of `g : G` is $\alpha$-regular if and only if `g` is $\alpha$-regular. -/
@[simp, grind =]
theorem isAlphaRegularClass_mk_iff (g : G) :
    IsAlphaRegularClass α (ConjClasses.mk g) ↔ IsAlphaRegular α g := by
  rw [isAlphaRegularClass_iff]
  refine ⟨fun h ↦ h g rfl, fun hg g' hmk ↦ ?_⟩
  rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff] at hmk
  obtain ⟨c, rfl⟩ := hmk
  exact hg.conj c

/-- The identity conjugacy class `1` is $\alpha$-regular. -/
@[simp]
theorem isAlphaRegularClass_one : IsAlphaRegularClass α (1 : ConjClasses G) := by
  rw [ConjClasses.one_eq_mk_one, isAlphaRegularClass_mk_iff]
  exact isAlphaRegular_one

end GroupRegular

section CohomologyInvariance

attribute [local instance] trivialMulDistribMulAction

variable {k G : Type} [CommSemiring k] [Group G]

/-- **Cohomology-class invariance of $\alpha$-regularity.** Two cohomologous factor sets in
`FactorSet G kˣ` determine the same $\alpha$-regular elements of `G`. -/
theorem FactorSet.isAlphaRegular_iff_of_cohomologyClass_eq {α₁ α₂ : FactorSet G kˣ} {g : G}
    (h : α₁.cohomologyClass = α₂.cohomologyClass) :
    IsAlphaRegular (Function.curry ⇑α₁) g ↔ IsAlphaRegular (Function.curry ⇑α₂) g := by
  obtain ⟨c, hc⟩ := (FactorSet.cohomologyClass_eq_iff α₁ α₂).mp h
  have hα : Function.curry ⇑α₁ =
      fun g₁ g₂ ↦ c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * Function.curry ⇑α₂ g₁ g₂ := by
    funext g₁ g₂
    have hc' := hc g₁ g₂
    simp only [trivialMulDistribMulAction_smul, Function.curry_apply] at hc' ⊢
    calc
      α₁ (g₁, g₂) = α₁ (g₁, g₂) / α₂ (g₁, g₂) * α₂ (g₁, g₂) := by
        rw [div_eq_mul_inv, inv_mul_cancel_right]
      _ = c g₁ * c g₂ * (c (g₁ * g₂))⁻¹ * α₂ (g₁, g₂) := by
        rw [← hc']
        simp [div_eq_mul_inv, mul_comm, mul_assoc]
  rw [hα, isAlphaRegular_rescale_iff]

/-- **Cohomology-class invariance of $\alpha$-regular conjugacy classes.** Two cohomologous factor
sets in `FactorSet G kˣ` determine the same $\alpha$-regular conjugacy classes of `G`. -/
theorem FactorSet.isAlphaRegularClass_iff_of_cohomologyClass_eq {α₁ α₂ : FactorSet G kˣ}
    {q : ConjClasses G} (h : α₁.cohomologyClass = α₂.cohomologyClass) :
    IsAlphaRegularClass (Function.curry ⇑α₁) q ↔ IsAlphaRegularClass (Function.curry ⇑α₂) q := by
  simp only [isAlphaRegularClass_iff, FactorSet.isAlphaRegular_iff_of_cohomologyClass_eq h]

end CohomologyInvariance

/-! ### Section 2: Karpilovsky's Basis and Dimension Theorem for $Z(k_\alpha[G])$ -/

section CenterCommSemiring

variable {k G : Type*} [CommSemiring k] [Group G] {α : G → G → kˣ} [IsFactorSet α]

/-- **Central coordinate relation in `k_α[G]`.** For any element `z` in the center of `k_α[G]`,
its coordinate at `x * g * x⁻¹` equals `twistedConjScalar α x g` times its coordinate at `g`. -/
theorem TwistedMonoidAlgebra.basis_repr_conj_of_mem_center
    {z : twistedMonoidAlgebra k G α}
    (hz : z ∈ Subalgebra.center k (twistedMonoidAlgebra k G α)) (x g : G) :
    (TwistedMonoidAlgebra.basis k G α).repr z (x * g * x⁻¹) =
      (twistedConjScalar α x g : k) * (TwistedMonoidAlgebra.basis k G α).repr z g := by
  let A := twistedMonoidAlgebra k G α
  let ux : Aˣ := TwistedMonoidAlgebra.ofUnit x
  let b := TwistedMonoidAlgebra.basis k G α
  let conjMap : A →ₗ[k] A :=
    { toFun y := ux.val * y * (ux⁻¹).val
      map_add' y₁ y₂ := by simp [mul_add, add_mul]
      map_smul' r y := by simp [Algebra.mul_smul_comm, Algebra.smul_mul_assoc] }
  have hcomm : conjMap z = z := by
    change ux.val * z * (ux⁻¹).val = z
    rw [Subalgebra.mem_center_iff.mp hz ux.val, mul_assoc, Units.mul_inv, mul_one]
  let evalCoord : A →ₗ[k] k :=
    (FunLike.evalLinearMap k (G →₀ k) (x * g * x⁻¹)).comp b.repr.toLinearMap
  have heval := congrArg (fun y ↦ evalCoord (conjMap y)) (b.linearCombination_repr z)
  rw [Finsupp.linearCombination_apply, map_finsuppSum, map_finsuppSum, hcomm] at heval
  have hinj : Function.Injective (fun h : G ↦ x * h * x⁻¹) := fun h₁ h₂ hh ↦ by
    simpa [mul_assoc] using congrArg (fun t ↦ x⁻¹ * t * x) hh
  have hbh : ∀ h : G, conjMap (b h) = (twistedConjScalar α x h : k) • b (x * h * x⁻¹) := fun h ↦ by
    simpa only [conjMap, ux, LinearMap.coe_mk, AddHom.coe_mk, b,
      TwistedMonoidAlgebra.basis_apply] using TwistedMonoidAlgebra.ofUnit_conj_of (k := k) x h
  have hsingle : (b.repr z).sum (fun h c ↦ evalCoord (conjMap (c • b h))) =
      evalCoord (conjMap ((b.repr z g) • b g)) := by
    refine Finsupp.sum_eq_single g (fun h _ hhg ↦ ?_) (by simp)
    rw [map_smul, hbh h, map_smul, map_smul]
    simp [evalCoord, Finsupp.single_eq_of_ne (fun heq ↦ hhg (hinj heq.symm))]
  have hdiag : evalCoord (conjMap ((b.repr z g) • b g)) =
      (twistedConjScalar α x g : k) * b.repr z g := by
    rw [map_smul, hbh g, map_smul, map_smul]
    simp [evalCoord, mul_comm]
  exact heval.symm.trans (hsingle.trans hdiag)

/-- Bundled version of `TwistedMonoidAlgebra.basis_repr_conj_of_mem_center` for elements of
`Subalgebra.center k (twistedMonoidAlgebra k G α)`. -/
theorem TwistedMonoidAlgebra.center_basis_repr_conj
    (z : Subalgebra.center k (twistedMonoidAlgebra k G α)) (x g : G) :
    (TwistedMonoidAlgebra.basis k G α).repr (z : twistedMonoidAlgebra k G α) (x * g * x⁻¹) =
      (twistedConjScalar α x g : k) *
        (TwistedMonoidAlgebra.basis k G α).repr (z : twistedMonoidAlgebra k G α) g :=
  TwistedMonoidAlgebra.basis_repr_conj_of_mem_center z.property x g

/-- Well-definedness of `x ↦ e_x * e_g * e_x⁻¹` on left cosets of `C_G(g)` when `g` is
$\alpha$-regular. -/
theorem twistedConj_eq_of_leftRel {g : G} (hg : IsAlphaRegular α g) {x y : G}
    (hrel : QuotientGroup.leftRel (Subgroup.centralizer {g}) x y) :
    Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x) * TwistedMonoidAlgebra.of g *
      Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x)⁻¹ =
    Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) y) * TwistedMonoidAlgebra.of g *
      Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) y)⁻¹ := by
  rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_singleton_iff] at hrel
  have hcomm : Commute (x⁻¹ * y) g := by rw [commute_iff_eq]; exact hrel
  have hy : y = x * (x⁻¹ * y) := by group
  have hconj_c : (x⁻¹ * y) * g * (x⁻¹ * y)⁻¹ = g := by rw [hcomm.eq, mul_inv_cancel_right]
  have hscalar_c : twistedConjScalar α (x⁻¹ * y) g = 1 := by
    rw [twistedConjScalar_of_commute hcomm, hg (x⁻¹ * y) hcomm, mul_inv_cancel]
  rw [TwistedMonoidAlgebra.ofUnit_conj_of, TwistedMonoidAlgebra.ofUnit_conj_of, hy,
    twistedConjScalar_mul, hconj_c, hscalar_c, mul_one]
  have htarget : x * (x⁻¹ * y) * g * (x * (x⁻¹ * y))⁻¹ = x * g * x⁻¹ :=
    (by group : x * (x⁻¹ * y) * g * (x * (x⁻¹ * y))⁻¹ =
      x * ((x⁻¹ * y) * g * (x⁻¹ * y)⁻¹) * x⁻¹).trans (by rw [hconj_c])
  rw [htarget]

variable (k α) in
/-- For an $\alpha$-regular element `g : G`, basis conjugation `x ↦ e_x * e_g * e_x⁻¹` is constant
on left cosets of `Subgroup.centralizer {g}` and descends to a map on
`G ⧸ Subgroup.centralizer {g}`. -/
noncomputable def twistedCosetConj (g : G) (hg : IsAlphaRegular α g) :
    G ⧸ Subgroup.centralizer {g} → twistedMonoidAlgebra k G α :=
  Quotient.lift
    (fun x : G ↦
      Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x) * TwistedMonoidAlgebra.of g *
        Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x)⁻¹)
    fun _ _ hrel ↦ twistedConj_eq_of_leftRel hg hrel

variable (k α) in
/-- Definitional unfolding of `TauCeti.twistedCosetConj`. -/
theorem twistedCosetConj_def (g : G) (hg : IsAlphaRegular α g) :
    twistedCosetConj k α g hg =
      Quotient.lift
        (fun x : G ↦
          Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x) * TwistedMonoidAlgebra.of g *
            Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x)⁻¹)
        (fun _ _ hrel ↦ twistedConj_eq_of_leftRel hg hrel) := by rfl

/-- Evaluation of `twistedCosetConj` on the coset of `x : G` as unit conjugation of `of g`. -/
theorem twistedCosetConj_mk_eq_conj (g : G) (hg : IsAlphaRegular α g) (x : G) :
    twistedCosetConj k α g hg (x : G ⧸ Subgroup.centralizer {g}) =
      Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x) * TwistedMonoidAlgebra.of g *
        Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) x)⁻¹ := by rfl

/-- Formula for `twistedCosetConj` on the coset of `x : G`. -/
@[simp, grind =]
theorem twistedCosetConj_mk (g : G) (hg : IsAlphaRegular α g) (x : G) :
    twistedCosetConj k α g hg (x : G ⧸ Subgroup.centralizer {g}) =
      (twistedConjScalar α x g : k) • TwistedMonoidAlgebra.of (x * g * x⁻¹) :=
  TwistedMonoidAlgebra.ofUnit_conj_of x g

/-- Conjugating `twistedCosetConj k α g hg q` by `ofUnit y` translates the coset to `y • q`. -/
theorem ofUnit_conj_twistedCosetConj (g : G) (hg : IsAlphaRegular α g) (y : G)
    (q : G ⧸ Subgroup.centralizer {g}) :
    Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) y) * twistedCosetConj k α g hg q *
      Units.val (TwistedMonoidAlgebra.ofUnit (k := k) (α := α) y)⁻¹ =
      twistedCosetConj k α g hg (y • q) := by
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  change _ = twistedCosetConj k α g hg ((y * x : G) : G ⧸ Subgroup.centralizer {g})
  rw [twistedCosetConj_mk, twistedCosetConj_mk, Algebra.mul_smul_comm, Algebra.smul_mul_assoc,
    TwistedMonoidAlgebra.ofUnit_conj_of, smul_smul, twistedConjScalar_mul, mul_comm, Units.val_mul]
  have hgrp : y * (x * g * x⁻¹) * y⁻¹ = y * x * g * (y * x)⁻¹ := by group
  rw [hgrp]

end CenterCommSemiring

section DomainSupport

variable {k G : Type*} [CommRing k] [IsDomain k] [Group G] {α : G → G → kˣ} [IsFactorSet α]

/-- Over an integral domain `k`, every basis element `of g` appearing with a nonzero coefficient
in a central element of `k_α[G]` must be $\alpha$-regular. -/
theorem isAlphaRegular_of_mem_center_of_repr_ne_zero {z : twistedMonoidAlgebra k G α}
    (hz : z ∈ Subalgebra.center k (twistedMonoidAlgebra k G α)) {g : G}
    (hrepr : (TwistedMonoidAlgebra.basis k G α).repr z g ≠ 0) : IsAlphaRegular α g := by
  rw [isAlphaRegular_iff]
  intro x hx
  have hconj := TwistedMonoidAlgebra.basis_repr_conj_of_mem_center hz x g
  have hxg : x * g * x⁻¹ = g := by rw [hx.eq, mul_inv_cancel_right]
  rw [hxg] at hconj
  have hscalar : (twistedConjScalar α x g : k) = 1 :=
    (mul_left_eq_self₀.mp hconj.symm).resolve_right hrepr
  have hunit : twistedConjScalar α x g = 1 := Units.ext hscalar
  rw [twistedConjScalar_of_commute hx] at hunit
  exact mul_inv_eq_one.mp hunit

/-- Over an integral domain `k`, every central element of `k_α[G]` has coefficient `0` at every
non-$\alpha$-regular group element `g : G`. -/
theorem TwistedMonoidAlgebra.basis_repr_eq_zero_of_mem_center_of_not_isAlphaRegular
    {z : twistedMonoidAlgebra k G α}
    (hz : z ∈ Subalgebra.center k (twistedMonoidAlgebra k G α)) {g : G}
    (hg : ¬ IsAlphaRegular α g) : (TwistedMonoidAlgebra.basis k G α).repr z g = 0 := by
  by_contra hne
  exact hg (isAlphaRegular_of_mem_center_of_repr_ne_zero hz hne)

end DomainSupport

private def conjCosetTarget {G : Type*} [Group G] (g : G) : G ⧸ Subgroup.centralizer {g} → G :=
  Quotient.lift (fun x : G ↦ x * g * x⁻¹) fun x y hrel ↦ by
    change QuotientGroup.leftRel (Subgroup.centralizer {g}) x y at hrel
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_singleton_iff] at hrel
    calc
      x * g * x⁻¹ = x * (g * (x⁻¹ * y) * (x⁻¹ * y)⁻¹) * x⁻¹ := by rw [mul_inv_cancel_right]
      _ = x * ((x⁻¹ * y) * g * (x⁻¹ * y)⁻¹) * x⁻¹ := by rw [hrel]
      _ = y * g * y⁻¹ := by group

private theorem conjCosetTarget_injective {G : Type*} [Group G] (g : G) :
    Function.Injective (conjCosetTarget g) := by
  intro q₁ q₂ hq
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q₁
  obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q₂
  apply QuotientGroup.eq.mpr
  rw [Subgroup.mem_centralizer_singleton_iff]
  have hxy : x * g * x⁻¹ = y * g * y⁻¹ := hq
  calc (x⁻¹ * y) * g = x⁻¹ * (y * g * y⁻¹) * y := by group
    _ = x⁻¹ * (x * g * x⁻¹) * y := by rw [← hxy]
    _ = g * (x⁻¹ * y) := by group

section ClassSum

variable (k : Type*) [CommSemiring k] {G : Type*} [Group G] [Finite G]
  (α : G → G → kˣ) [IsFactorSet α]

/-- **The central twisted class sum** in `Z(k_α[G])` attached to an $\alpha$-regular element
`g : G` of a finite group `G`, obtained by summing `twistedCosetConj k α g hg q` over all left
cosets `q : G ⧸ Subgroup.centralizer {g}`. -/
noncomputable def twistedClassSum (g : G) (hg : IsAlphaRegular α g) :
    Subalgebra.center k (twistedMonoidAlgebra k G α) :=
  ⟨∑ᶠ q : G ⧸ Subgroup.centralizer {g}, twistedCosetConj k α g hg q, by
    classical
    cases nonempty_fintype (G ⧸ Subgroup.centralizer {g})
    rw [finsum_eq_sum_of_fintype, Subalgebra.mem_center_iff]
    let A := twistedMonoidAlgebra k G α
    have hbasis : ∀ y : G,
        TwistedMonoidAlgebra.of y * (∑ q, twistedCosetConj k α g hg q) =
          (∑ q, twistedCosetConj k α g hg q) * TwistedMonoidAlgebra.of y := fun y ↦ by
      let uy : Aˣ := TwistedMonoidAlgebra.ofUnit y
      have hconj : uy.val * (∑ q, twistedCosetConj k α g hg q) * (uy⁻¹).val =
          ∑ q, twistedCosetConj k α g hg q := by
        rw [Finset.mul_sum, Finset.sum_mul,
          Finset.sum_congr rfl fun q _ ↦ ofUnit_conj_twistedCosetConj g hg y q]
        exact Equiv.sum_comp (MulAction.toPerm y) (twistedCosetConj k α g hg)
      have hmul := (congrArg (fun a : A ↦ a * uy.val) hconj).symm
      rw [mul_assoc, mul_assoc, Units.inv_mul, mul_one] at hmul
      exact hmul.symm
    intro a
    have hlin : LinearMap.mulLeft k (∑ q, twistedCosetConj k α g hg q) =
        LinearMap.mulRight k (∑ q, twistedCosetConj k α g hg q) := by
      refine (TwistedMonoidAlgebra.basis k G α).ext fun y ↦ ?_
      simpa only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply,
        TwistedMonoidAlgebra.basis_apply] using (hbasis y).symm
    simpa only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] using
      (DFunLike.congr_fun hlin a).symm⟩

/-- Definitional unfolding of the underlying element of `TauCeti.twistedClassSum`. -/
theorem coe_twistedClassSum_def (g : G) (hg : IsAlphaRegular α g) :
    (twistedClassSum k α g hg : twistedMonoidAlgebra k G α) =
      ∑ᶠ q : G ⧸ Subgroup.centralizer {g}, twistedCosetConj k α g hg q := by rfl

variable {k α}

/-- Explicit basis expansion of `twistedClassSum` as the coset sum of
`twistedConjScalar α x g • of (x * g * x⁻¹)`. -/
theorem coe_twistedClassSum_eq_finsum_smul_of (g : G) (hg : IsAlphaRegular α g) :
    (twistedClassSum k α g hg : twistedMonoidAlgebra k G α) =
      ∑ᶠ q : G ⧸ Subgroup.centralizer {g},
        Quotient.liftOn q
          (fun x ↦ (twistedConjScalar α x g : k) • TwistedMonoidAlgebra.of (x * g * x⁻¹))
          (fun x y hrel ↦ by
            simpa only [TwistedMonoidAlgebra.ofUnit_conj_of] using
              twistedConj_eq_of_leftRel (k := k) hg hrel) := by
  rw [coe_twistedClassSum_def]; apply finsum_congr; intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  exact twistedCosetConj_mk g hg x

/-- The twisted class sum of `g` has coefficient `twistedConjScalar α x g` at `x * g * x⁻¹`. -/
theorem TwistedMonoidAlgebra.basis_repr_twistedClassSum_conj
    (g : G) (hg : IsAlphaRegular α g) (x : G) :
    (TwistedMonoidAlgebra.basis k G α).repr
      (twistedClassSum k α g hg : twistedMonoidAlgebra k G α) (x * g * x⁻¹) =
      twistedConjScalar α x g := by
  classical
  cases nonempty_fintype (G ⧸ Subgroup.centralizer {g})
  rw [coe_twistedClassSum_def, finsum_eq_sum_of_fintype, ← FunLike.evalLinearMap_apply (R := k),
    map_sum, map_sum]
  let q₀ : G ⧸ Subgroup.centralizer {g} := x
  have hsingle : ∀ q ∈ (Finset.univ : Finset (G ⧸ Subgroup.centralizer {g})),
      q ≠ q₀ → (FunLike.evalLinearMap k (G →₀ k) (x * g * x⁻¹))
        ((TwistedMonoidAlgebra.basis k G α).repr (twistedCosetConj k α g hg q)) = 0 := by
    intro q _ hne
    obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
    have htarget_ne : y * g * y⁻¹ ≠ x * g * x⁻¹ := fun h ↦ hne (conjCosetTarget_injective g h)
    rw [FunLike.evalLinearMap_apply, twistedCosetConj_mk, map_smul, FunLike.coe_smul, Pi.smul_apply,
      smul_eq_mul, TwistedMonoidAlgebra.basis_repr_of_of_ne htarget_ne, mul_zero]
  rw [Finset.sum_eq_single q₀ hsingle (fun hmem ↦ (hmem (Finset.mem_univ q₀)).elim)]
  simp [q₀]

/-- The twisted class sum of `g` has coefficient `1` at `g` itself. -/
@[simp, grind =]
theorem TwistedMonoidAlgebra.basis_repr_twistedClassSum_self (g : G) (hg : IsAlphaRegular α g) :
    (TwistedMonoidAlgebra.basis k G α).repr
      (twistedClassSum k α g hg : twistedMonoidAlgebra k G α) g = 1 := by
  simpa using TwistedMonoidAlgebra.basis_repr_twistedClassSum_conj (k := k) (α := α) g hg 1

/-- The twisted class sum of `g` vanishes outside the conjugacy class of `g`. -/
theorem TwistedMonoidAlgebra.basis_repr_twistedClassSum_eq_zero_of_not_isConj
    (g : G) (hg : IsAlphaRegular α g) {h : G} (hnc : ¬ IsConj g h) :
    (TwistedMonoidAlgebra.basis k G α).repr
      (twistedClassSum k α g hg : twistedMonoidAlgebra k G α) h = 0 := by
  classical
  cases nonempty_fintype (G ⧸ Subgroup.centralizer {g})
  rw [coe_twistedClassSum_def, finsum_eq_sum_of_fintype, ← FunLike.evalLinearMap_apply (R := k),
    map_sum, map_sum]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  have hne : x * g * x⁻¹ ≠ h := fun heq ↦ hnc (isConj_iff.mpr ⟨x, heq⟩)
  rw [FunLike.evalLinearMap_apply, twistedCosetConj_mk, map_smul, FunLike.coe_smul, Pi.smul_apply,
    smul_eq_mul, TwistedMonoidAlgebra.basis_repr_of_of_ne hne, mul_zero]

end ClassSum

namespace TwistedMonoidAlgebra

private noncomputable def regularClassRep {k G : Type*} [CommSemiring k] [Group G]
    (α : G → G → kˣ) (i : {q : ConjClasses G // IsAlphaRegularClass α q}) : G :=
  (ConjClasses.exists_rep i.val).choose

private theorem mk_regularClassRep {k G : Type*} [CommSemiring k] [Group G]
    (α : G → G → kˣ) (i : {q : ConjClasses G // IsAlphaRegularClass α q}) :
    ConjClasses.mk (regularClassRep α i) = i.val := (ConjClasses.exists_rep i.val).choose_spec

private theorem isAlphaRegular_regularClassRep {k G : Type*} [CommSemiring k] [Group G]
    (α : G → G → kˣ) (i : {q : ConjClasses G // IsAlphaRegularClass α q}) :
    IsAlphaRegular α (regularClassRep α i) :=
      i.property (regularClassRep α i) (mk_regularClassRep α i)

private noncomputable def centerBasisVec (k G : Type*) [CommSemiring k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] (i : {q : ConjClasses G // IsAlphaRegularClass α q}) :
    Subalgebra.center k (twistedMonoidAlgebra k G α) :=
  twistedClassSum k α (regularClassRep α i) (isAlphaRegular_regularClassRep α i)

private theorem repr_centerBasisVec_regularClassRep_eq_zero {k G : Type*} [CommSemiring k]
    [Group G] [Finite G] (α : G → G → kˣ) [IsFactorSet α]
    {i j : {q : ConjClasses G // IsAlphaRegularClass α q}} (hij : i ≠ j) :
    (basis k G α).repr (centerBasisVec k G α i : twistedMonoidAlgebra k G α)
      (regularClassRep α j) = 0 := by
  refine basis_repr_twistedClassSum_eq_zero_of_not_isConj _ _ fun hconj ↦ hij (Subtype.ext ?_)
  rw [← mk_regularClassRep α i, ← mk_regularClassRep α j, ConjClasses.mk_eq_mk_iff_isConj]
  exact hconj

/-- **Karpilovsky's basis of the center `Z(k_α[G])`.** Over an integral domain `k` and a finite
group `G`, the central twisted class sums of chosen representatives of the $\alpha$-regular
conjugacy classes form a `k`-basis of `Subalgebra.center k (twistedMonoidAlgebra k G α)`. -/
noncomputable def centerBasis (k G : Type*) [CommRing k] [IsDomain k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] :
    Module.Basis {q : ConjClasses G // IsAlphaRegularClass α q} k
      (Subalgebra.center k (twistedMonoidAlgebra k G α)) := by
  classical
  have : Finite (ConjClasses G) := Finite.of_surjective ConjClasses.mk ConjClasses.exists_rep
  let Idx := {q : ConjClasses G // IsAlphaRegularClass α q}
  let Z := Subalgebra.center k (twistedMonoidAlgebra k G α)
  let toCoord : Z →ₗ[k] (Idx →₀ k) :=
    (Finsupp.linearEquivFunOnFinite k k Idx).symm.toLinearMap.comp
      (LinearMap.pi fun i : Idx ↦
        (FunLike.evalLinearMap k (G →₀ k) (regularClassRep α i)).comp
          ((basis k G α).repr.toLinearMap.comp (Subalgebra.val Z).toLinearMap))
  let fromCoord : (Idx →₀ k) →ₗ[k] Z := Finsupp.linearCombination k (centerBasisVec k G α)
  have hleft : toCoord.comp fromCoord = LinearMap.id := by
    refine Finsupp.lhom_ext fun j r ↦ Finsupp.ext fun i ↦ ?_
    simp only [LinearMap.comp_apply, LinearMap.id_apply, fromCoord,
      Finsupp.linearCombination_single, map_smul, toCoord, LinearEquiv.coe_toLinearMap,
      Finsupp.linearEquivFunOnFinite_symm_apply, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
    change r * (Finsupp.equivFunOnFinite.symm fun m ↦
      (basis k G α).repr (centerBasisVec k G α j : twistedMonoidAlgebra k G α)
        (regularClassRep α m)) i = Finsupp.single j r i
    rw [Finsupp.coe_equivFunOnFinite_symm]
    by_cases hij : j = i
    · subst hij; simp [centerBasisVec]
    · rw [Finsupp.single_eq_of_ne (Ne.symm hij), repr_centerBasisVec_regularClassRep_eq_zero α hij,
        mul_zero]
  refine Module.Basis.ofRepr (LinearEquiv.ofLinearMap toCoord fromCoord hleft ?_)
  refine LinearMap.ext fun z ↦ Subtype.ext <| (basis k G α).repr.injective <| Finsupp.ext fun h ↦ ?_
  simp only [LinearMap.comp_apply, LinearMap.id_apply]
  by_cases hreg : IsAlphaRegular α h
  · let i₀ : Idx := ⟨ConjClasses.mk h, (isAlphaRegularClass_mk_iff h).mpr hreg⟩
    have hmk : ConjClasses.mk (regularClassRep α i₀) = ConjClasses.mk h := mk_regularClassRep α i₀
    rw [ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
    obtain ⟨x, hx⟩ := hmk
    have hcoord : (basis k G α).repr (fromCoord (toCoord z) : twistedMonoidAlgebra k G α)
        (regularClassRep α i₀) =
        (basis k G α).repr (z : twistedMonoidAlgebra k G α) (regularClassRep α i₀) := by
      simpa [toCoord, Finsupp.linearEquivFunOnFinite] using
        congrArg (fun f : Idx →₀ k ↦ f i₀) (LinearMap.congr_fun hleft (toCoord z))
    rw [← hx, center_basis_repr_conj (fromCoord (toCoord z)) x (regularClassRep α i₀),
      center_basis_repr_conj z x (regularClassRep α i₀), hcoord]
  · rw [basis_repr_eq_zero_of_mem_center_of_not_isAlphaRegular (fromCoord
      (toCoord z)).property hreg,
      basis_repr_eq_zero_of_mem_center_of_not_isAlphaRegular z.property hreg]

/-- Evaluating `centerBasis k G α` at an $\alpha$-regular conjugacy class returns the central
twisted class sum of a representative of that class. -/
theorem exists_twistedClassSum_eq_centerBasis (k G : Type*) [CommRing k] [IsDomain k] [Group G]
    [Finite G] (α : G → G → kˣ) [IsFactorSet α]
    (i : {q : ConjClasses G // IsAlphaRegularClass α q}) :
    ∃ g : G, ∃ hg : IsAlphaRegular α g, ConjClasses.mk g = i.val ∧
      centerBasis k G α i = twistedClassSum k α g hg := by
  refine ⟨regularClassRep α i, isAlphaRegular_regularClassRep α i, mk_regularClassRep α i, ?_⟩
  classical
  apply (centerBasis k G α).repr.injective
  rw [Module.Basis.repr_self, ← centerBasisVec]
  ext j
  have hdef : ((centerBasis k G α).repr (centerBasisVec k G α i)) j =
      (basis k G α).repr (centerBasisVec k G α i : twistedMonoidAlgebra k G α)
        (regularClassRep α j) := by
    simp [centerBasis, Finsupp.linearEquivFunOnFinite]
  rw [hdef]
  by_cases hij : i = j
  · subst hij; simp [centerBasisVec]
  · rw [Finsupp.single_eq_of_ne (Ne.symm hij), repr_centerBasisVec_regularClassRep_eq_zero α hij]

/-- **Karpilovsky's center dimension formula.** Over an integral domain `k` and a finite group `G`,
the finite rank of the center `Z(k_α[G])` equals the number of $\alpha$-regular conjugacy classes
of `G`. -/
theorem finrank_center (k G : Type*) [CommRing k] [IsDomain k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] :
    Module.finrank k (Subalgebra.center k (twistedMonoidAlgebra k G α)) =
      Nat.card {q : ConjClasses G // IsAlphaRegularClass α q} :=
  Module.finrank_eq_nat_card_basis (centerBasis k G α)

/-- **Karpilovsky's center rank formula.** Over an integral domain `k` and a finite group `G` in a
common universe, the cardinal `k`-rank of the center `Z(k_α[G])` equals the cardinal of
$\alpha$-regular conjugacy classes of `G`. -/
theorem rank_center.{u} (k G : Type u) [CommRing k] [IsDomain k] [Group G] [Finite G]
    (α : G → G → kˣ) [IsFactorSet α] :
    Module.rank k (Subalgebra.center k (twistedMonoidAlgebra k G α)) =
      Cardinal.mk {q : ConjClasses G // IsAlphaRegularClass α q} :=
  (centerBasis k G α).mk_eq_rank''.symm

end TwistedMonoidAlgebra

/-! ### Section 3: Non-Vacuity and Separating Witnesses -/

section Witnesses

private abbrev KleinFourWitness : Type := Multiplicative (ZMod 2 × ZMod 2)

private def witnessSign (b : ZMod 2) : ℚˣ := if b = 1 then -1 else 1

private theorem witnessSign_add (a b : ZMod 2) :
    witnessSign (a + b) = witnessSign a * witnessSign b := by
  fin_cases a <;> fin_cases b <;> simp +decide [witnessSign]

private def kleinFourWitnessCocycle (x y : KleinFourWitness) : ℚˣ :=
  witnessSign (x.toAdd.1 * y.toAdd.2)

private instance instIsFactorSetKleinFourWitnessCocycle : IsFactorSet kleinFourWitnessCocycle where
  cocycle g h j := by
    simp only [kleinFourWitnessCocycle, toAdd_mul, Prod.fst_add, Prod.snd_add,
      ← witnessSign_add]
    congr 1
    ring
  one_left g := by simp [kleinFourWitnessCocycle, witnessSign]

private theorem isAlphaRegular_kleinFourWitnessCocycle_iff (g : KleinFourWitness) :
    IsAlphaRegular kleinFourWitnessCocycle g ↔ g = 1 := by
  refine ⟨fun hg ↦ ?_, fun hg ↦ hg ▸ isAlphaRegular_one⟩
  rw [isAlphaRegular_iff] at hg
  obtain ⟨⟨g₁, g₂⟩, rfl⟩ := Multiplicative.ofAdd.surjective g
  have h₁ := hg (Multiplicative.ofAdd (1, 0)) (Commute.all _ _)
  have h₂ := hg (Multiplicative.ofAdd (0, 1)) (Commute.all _ _)
  clear hg
  rw [← Multiplicative.ofAdd.injective.eq_iff]
  change (g₁, g₂) = (0, 0)
  simp only [kleinFourWitnessCocycle, witnessSign, toAdd_ofAdd] at h₁ h₂
  revert h₁ h₂ g₁ g₂
  decide

/-- Non-vacuous separation of `IsAlphaRegular` and `IsAlphaRegularClass` from their negations by
non-identity elements and non-identity conjugacy classes on the `8`-element group
`(Multiplicative (ZMod 2 × ZMod 2)) × Multiplicative (ZMod 2)` over `ℚ`. -/
theorem exists_nontrivial_isAlphaRegular_and_not :
    let G := Multiplicative (ZMod 2 × ZMod 2) × Multiplicative (ZMod 2)
    ∃ β : G → G → ℚˣ, IsFactorSet β ∧
      (∃ g : G, g ≠ 1 ∧ IsAlphaRegular β g) ∧ (∃ g : G, ¬ IsAlphaRegular β g) ∧
      (∃ q : ConjClasses G, q ≠ 1 ∧ IsAlphaRegularClass β q) ∧
      (∃ q : ConjClasses G, ¬ IsAlphaRegularClass β q) := by
  intro G
  let β : G → G → ℚˣ := fun x y ↦ kleinFourWitnessCocycle x.1 y.1
  have hβ : IsFactorSet β :=
    IsFactorSet.comp (MonoidHom.fst KleinFourWitness (Multiplicative (ZMod 2)))
      kleinFourWitnessCocycle
  let g₁ : G := (1, Multiplicative.ofAdd 1)
  have hg₁_ne : g₁ ≠ 1 := by decide
  have hg₁_reg : IsAlphaRegular β g₁ := by
    intro x _
    simp [β, g₁, kleinFourWitnessCocycle, witnessSign]
  let g₂ : G := (Multiplicative.ofAdd (1, 0), 1)
  have hg₂_nreg : ¬ IsAlphaRegular β g₂ := by
    intro hreg
    have h := hreg (Multiplicative.ofAdd (0, 1), 1) (Commute.all _ _)
    change witnessSign ((0 : ZMod 2) * 0) = witnessSign ((1 : ZMod 2) * 1) at h
    revert h
    decide
  refine ⟨β, hβ, ⟨g₁, hg₁_ne, hg₁_reg⟩, ⟨g₂, hg₂_nreg⟩,
    ⟨ConjClasses.mk g₁, ?_, (isAlphaRegularClass_mk_iff g₁).mpr hg₁_reg⟩,
    ⟨ConjClasses.mk g₂, mt (isAlphaRegularClass_mk_iff g₂).mp hg₂_nreg⟩⟩
  intro hmk
  rw [ConjClasses.one_eq_mk_one, ConjClasses.mk_eq_mk_iff_isConj, isConj_iff] at hmk
  obtain ⟨c, hc⟩ := hmk
  exact hg₁_ne (by simpa [mul_assoc] using congrArg (fun t ↦ c⁻¹ * t * c) hc)

/-- Non-vacuous witness for Karpilovsky's center dimension theorem: on the `4`-element abelian
group `G = Multiplicative (ZMod 2 × ZMod 2)` over `ℚ`, there exists a normalized factor set `α`
whose twisted group algebra `ℚ_α[G]` has `1`-dimensional center (`ℚ_α[G] ≅ M₂(ℚ)`). -/
theorem exists_nontrivial_finrank_center_eq_one :
    let G := Multiplicative (ZMod 2 × ZMod 2)
    ∃ α : G → G → ℚˣ, ∃ _ : IsFactorSet α,
      Module.finrank ℚ (Subalgebra.center ℚ (twistedMonoidAlgebra ℚ G α)) = 1 ∧
      Nat.card G = 4 := by
  refine ⟨kleinFourWitnessCocycle, inferInstance, ?_, ?_⟩
  · rw [TwistedMonoidAlgebra.finrank_center]
    have huniq : Unique
        {q : ConjClasses KleinFourWitness // IsAlphaRegularClass kleinFourWitnessCocycle q} :=
      { default := ⟨1, isAlphaRegularClass_one⟩
        uniq := by
          rintro ⟨q, hq⟩
          obtain ⟨g, rfl⟩ := ConjClasses.exists_rep q
          rw [isAlphaRegularClass_mk_iff, isAlphaRegular_kleinFourWitnessCocycle_iff] at hq
          subst hq
          exact Subtype.ext ConjClasses.one_eq_mk_one.symm }
    exact Nat.card_unique
  · rw [Nat.card_eq_fintype_card]
    decide

end Witnesses

end TauCeti
