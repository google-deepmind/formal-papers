module

public import PaperLib.Algebra.Order.ArchimedeanLatticeGroup
public import PaperLib.Algebra.VectorLattice.RieszDecomposition
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Archimedean Vector Lattice of Functions on Dense Open Subsets

This module constructs the Archimedean Riesz space $S(\Sigma)$ (`VectorLattice.DenseOpenFun X`) of
equivalence classes of continuous real-valued functions defined on dense open subsets of a
topological space $X$, together with the natural product Riesz bimorphism
$\chi : S(X_1) \times S(X_2) \to S(X_1 \times X_2)$.

1. **Dense-open continuous representatives (`VectorLattice.DenseOpenContinuousFun X`)**:
   continuous real-valued functions defined on dense open subsets of `X`, equipped with algebraic
   and lattice representative operations (`zero`, `add`, `neg`, `sub`, `smul`, `sup`, `inf`,
   `ofContinuousMap`, `prodMul`) and the equivalence relation `DenseOpenContinuousFun.setoid X`
   of agreement on the intersection of domains (equivalently, agreement on some dense open subset).
2. **Quotient Riesz space (`VectorLattice.DenseOpenFun X`)**:
   the quotient of `DenseOpenContinuousFun X` by `setoid X`, carrying canonical `AddCommGroup`,
   `Module ℝ`, `PartialOrder`, `Lattice`, `IsOrderedAddMonoid`, `IsOrderedModule ℝ` (hence
   `PosSMulMono ℝ`), and `IsArchimedeanLatticeGroup` instances, together with the injective
   bundled Riesz homomorphism `DenseOpenFun.ofContinuousMap : RieszHom ℝ C(X, ℝ) (DenseOpenFun X)`.
3. **Natural product Riesz bimorphism (`VectorLattice.DenseOpenFun.prodBilin`)**:
   the `ℝ`-bilinear map `DenseOpenFun X₁ →ₗ[ℝ] DenseOpenFun X₂ →ₗ[ℝ] DenseOpenFun (X₁ × X₂)`
   induced by `(f₁, f₂) ↦ (p ↦ f₁ p.1 * f₂ p.2)` on `f₁.domain ×ˢ f₂.domain`, proved to be a
   Riesz homomorphism in each argument for nonnegative parameters, bi-injective
   (`prodBilin X₁ X₂ f g = 0 ↔ f = 0 ∨ g = 0`), and compatible with pointwise multiplication on
   `C(X₁, ℝ) × C(X₂, ℝ)` via `ofContinuousMap`.
4. **Concrete witnesses**:
   nontriviality of `DenseOpenFun X` for any nonempty `X`, strict containment of `C(ℝ, ℝ)` inside
   `DenseOpenFun ℝ` via `x ↦ x⁻¹` on `{x : ℝ | x ≠ 0}`, and nontriviality / bi-injectivity of
   `prodBilin ℝ ℝ`.

## Main declarations

- `VectorLattice.DenseOpenContinuousFun`, `VectorLattice.DenseOpenContinuousFun.setoid`,
  `VectorLattice.DenseOpenContinuousFun.rel_iff`,
  `VectorLattice.DenseOpenContinuousFun.rel_iff_exists_dense_open`
- `VectorLattice.DenseOpenFun`, `VectorLattice.DenseOpenFun.mk`,
  `VectorLattice.DenseOpenFun.mk_eq_mk_iff`, `VectorLattice.DenseOpenFun.mk_le_mk_iff`,
  `VectorLattice.DenseOpenFun.mk_eq_zero_iff`, `VectorLattice.DenseOpenFun.instAddCommGroup`,
  `VectorLattice.DenseOpenFun.instModuleReal`, `VectorLattice.DenseOpenFun.instLattice`,
  `VectorLattice.DenseOpenFun.instIsOrderedAddMonoid`,
  `VectorLattice.DenseOpenFun.instIsOrderedModuleReal`,
  `VectorLattice.DenseOpenFun.instIsArchimedeanLatticeGroup`,
  `VectorLattice.DenseOpenFun.ofContinuousMap`,
  `VectorLattice.DenseOpenFun.ofContinuousMap_injective`
- `VectorLattice.DenseOpenFun.prodBilin`, `VectorLattice.DenseOpenFun.prodBilin_mk_mk`,
  `VectorLattice.DenseOpenFun.isRieszHom_prodBilin_right`,
  `VectorLattice.DenseOpenFun.isRieszHom_prodBilin_left`,
  `VectorLattice.DenseOpenFun.prodBilin_eq_zero_iff`,
  `VectorLattice.DenseOpenFun.prodBilin_ofContinuousMap`
- `VectorLattice.DenseOpenFun.instNontrivial`, `VectorLattice.DenseOpenFun.invReal`,
  `VectorLattice.DenseOpenFun.invReal_notMem_range_ofContinuousMap`,
  `VectorLattice.DenseOpenFun.prodBilin_real_ne_zero`

## References

* Anthony W. Wickstead, *Tensor Products of Archimedean Riesz Spaces: a Representational
  Approach*, arXiv:2402.04934 (2024) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace VectorLattice

/-! ### Private Density-Extension Helpers -/

private lemma le_on_of_le_on_dense {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : Dense D) {f g : X → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (hle : ∀ x ∈ U ∩ D, f x ≤ g x) : ∀ x ∈ U, f x ≤ g x := by
  intro x hxU
  by_contra hnot
  have hgt : 0 < f x - g x := sub_pos.mpr (lt_of_not_ge hnot)
  have hopen : IsOpen (U ∩ (fun y ↦ f y - g y) ⁻¹' Set.Ioi 0) :=
    (hf.sub hg).isOpen_inter_preimage hU isOpen_Ioi
  obtain ⟨y, ⟨⟨hyU, hypos⟩, hyD⟩⟩ :=
    hD.inter_open_nonempty (U ∩ (fun y ↦ f y - g y) ⁻¹' Set.Ioi 0) hopen ⟨x, hxU, hgt⟩
  have hle_y : f y ≤ g y := hle y ⟨hyU, hyD⟩
  have hpos_y : 0 < f y - g y := hypos
  linarith

private lemma eq_on_of_eq_on_dense {X : Type*} [TopologicalSpace X] {U D : Set X}
    (hU : IsOpen U) (hD : Dense D) {f g : X → ℝ}
    (hf : ContinuousOn f U) (hg : ContinuousOn g U)
    (heq : ∀ x ∈ U ∩ D, f x = g x) : ∀ x ∈ U, f x = g x := fun x hx ↦
  le_antisymm
    (le_on_of_le_on_dense hU hD hf hg (fun y hy ↦ (heq y hy).le) x hx)
    (le_on_of_le_on_dense hU hD hg hf (fun y hy ↦ (heq y hy).ge) x hx)

/-! ### Dense-Open Continuous Representatives -/

/-- A continuous real-valued function defined on a dense open subset `domain` of a topological
space `X`. -/
@[ext]
structure DenseOpenContinuousFun (X : Type*) [TopologicalSpace X] where
  /-- The underlying real-valued function on `X` (only its restriction to `domain` matters). -/
  toFun : X → ℝ
  /-- The dense open domain of definition. -/
  domain : Set X
  /-- Openness of `domain`. -/
  isOpen_domain' : IsOpen domain
  /-- Density of `domain` in `X`. -/
  dense_domain' : Dense domain
  /-- Continuity of `toFun` on `domain`. -/
  continuousOn' : ContinuousOn toFun domain

namespace DenseOpenContinuousFun

section Basic

variable {X : Type*} [TopologicalSpace X]

/-- The domain of a `DenseOpenContinuousFun` is open. -/
lemma isOpen_domain (f : DenseOpenContinuousFun X) : IsOpen f.domain := f.isOpen_domain'

/-- The domain of a `DenseOpenContinuousFun` is dense. -/
lemma dense_domain (f : DenseOpenContinuousFun X) : Dense f.domain := f.dense_domain'

/-- A `DenseOpenContinuousFun` is continuous on its domain. -/
lemma continuousOn (f : DenseOpenContinuousFun X) : ContinuousOn f.toFun f.domain :=
  f.continuousOn'

/-- View a globally continuous function `f : C(X, ℝ)` as a `DenseOpenContinuousFun X` with
domain `Set.univ`. -/
def ofContinuousMap (f : C(X, ℝ)) : DenseOpenContinuousFun X where
  toFun := f
  domain := Set.univ
  isOpen_domain' := isOpen_univ
  dense_domain' := dense_univ
  continuousOn' := f.continuous.continuousOn

/-- Definitional unfolding of `DenseOpenContinuousFun.ofContinuousMap`. -/
lemma ofContinuousMap_def (f : C(X, ℝ)) :
    ofContinuousMap f = ⟨f, Set.univ, isOpen_univ, dense_univ, f.continuous.continuousOn⟩ := rfl

@[simp, grind =]
lemma ofContinuousMap_toFun (f : C(X, ℝ)) : (ofContinuousMap f).toFun = f := rfl

@[simp, grind =]
lemma ofContinuousMap_domain (f : C(X, ℝ)) : (ofContinuousMap f).domain = Set.univ := rfl

/-- The identically zero dense-open continuous function on `X`. -/
def zero : DenseOpenContinuousFun X where
  toFun := 0
  domain := Set.univ
  isOpen_domain' := isOpen_univ
  dense_domain' := dense_univ
  continuousOn' := continuousOn_const

/-- Definitional unfolding of `DenseOpenContinuousFun.zero`. -/
lemma zero_def :
    zero (X := X) = ⟨0, Set.univ, isOpen_univ, dense_univ, continuousOn_const⟩ := rfl

@[simp, grind =]
lemma zero_toFun : (zero (X := X)).toFun = 0 := rfl

@[simp, grind =]
lemma zero_domain : (zero (X := X)).domain = Set.univ := rfl

/-- Constant dense-open continuous function with value `c : ℝ` on `Set.univ`. -/
def const (c : ℝ) : DenseOpenContinuousFun X :=
  ofContinuousMap (ContinuousMap.const X c)

/-- Definitional unfolding of `DenseOpenContinuousFun.const`. -/
lemma const_def (c : ℝ) :
    const (X := X) c = ofContinuousMap (ContinuousMap.const X c) := rfl

@[simp, grind =]
lemma const_toFun (c : ℝ) (x : X) : (const (X := X) c).toFun x = c := rfl

@[simp, grind =]
lemma const_domain (c : ℝ) : (const (X := X) c).domain = Set.univ := rfl

/-- Pointwise sum of two dense-open continuous functions on the intersection of their domains. -/
def add (f g : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := f.toFun x + g.toFun x
  domain := f.domain ∩ g.domain
  isOpen_domain' := f.isOpen_domain.inter g.isOpen_domain
  dense_domain' := f.dense_domain.inter_of_isOpen_left g.dense_domain f.isOpen_domain
  continuousOn' :=
    (f.continuousOn.mono Set.inter_subset_left).add (g.continuousOn.mono Set.inter_subset_right)

@[simp, grind =]
lemma add_toFun (f g : DenseOpenContinuousFun X) (x : X) :
    (f.add g).toFun x = f.toFun x + g.toFun x := rfl

@[simp, grind =]
lemma add_domain (f g : DenseOpenContinuousFun X) : (f.add g).domain = f.domain ∩ g.domain := rfl

/-- Pointwise negation of a dense-open continuous function on its domain. -/
def neg (f : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := -f.toFun x
  domain := f.domain
  isOpen_domain' := f.isOpen_domain
  dense_domain' := f.dense_domain
  continuousOn' := f.continuousOn.neg

@[simp, grind =]
lemma neg_toFun (f : DenseOpenContinuousFun X) (x : X) : f.neg.toFun x = -f.toFun x := rfl

@[simp, grind =]
lemma neg_domain (f : DenseOpenContinuousFun X) : f.neg.domain = f.domain := rfl

/-- Pointwise difference of two dense-open continuous functions on the intersection of their
domains. -/
def sub (f g : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := f.toFun x - g.toFun x
  domain := f.domain ∩ g.domain
  isOpen_domain' := f.isOpen_domain.inter g.isOpen_domain
  dense_domain' := f.dense_domain.inter_of_isOpen_left g.dense_domain f.isOpen_domain
  continuousOn' :=
    (f.continuousOn.mono Set.inter_subset_left).sub (g.continuousOn.mono Set.inter_subset_right)

@[simp, grind =]
lemma sub_toFun (f g : DenseOpenContinuousFun X) (x : X) :
    (f.sub g).toFun x = f.toFun x - g.toFun x := rfl

@[simp, grind =]
lemma sub_domain (f g : DenseOpenContinuousFun X) : (f.sub g).domain = f.domain ∩ g.domain := rfl

/-- Pointwise real scalar multiple of a dense-open continuous function on its domain. -/
def smul (c : ℝ) (f : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := c * f.toFun x
  domain := f.domain
  isOpen_domain' := f.isOpen_domain
  dense_domain' := f.dense_domain
  continuousOn' := continuousOn_const.mul f.continuousOn

@[simp, grind =]
lemma smul_toFun (c : ℝ) (f : DenseOpenContinuousFun X) (x : X) :
    (f.smul c).toFun x = c * f.toFun x := rfl

@[simp, grind =]
lemma smul_domain (c : ℝ) (f : DenseOpenContinuousFun X) : (f.smul c).domain = f.domain := rfl

/-- Pointwise supremum of two dense-open continuous functions on the intersection of their
domains. -/
def sup (f g : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := f.toFun x ⊔ g.toFun x
  domain := f.domain ∩ g.domain
  isOpen_domain' := f.isOpen_domain.inter g.isOpen_domain
  dense_domain' := f.dense_domain.inter_of_isOpen_left g.dense_domain f.isOpen_domain
  continuousOn' :=
    (f.continuousOn.mono Set.inter_subset_left).sup (g.continuousOn.mono Set.inter_subset_right)

@[simp, grind =]
lemma sup_toFun (f g : DenseOpenContinuousFun X) (x : X) :
    (f.sup g).toFun x = f.toFun x ⊔ g.toFun x := rfl

@[simp, grind =]
lemma sup_domain (f g : DenseOpenContinuousFun X) : (f.sup g).domain = f.domain ∩ g.domain := rfl

/-- Pointwise infimum of two dense-open continuous functions on the intersection of their
domains. -/
def inf (f g : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := f.toFun x ⊓ g.toFun x
  domain := f.domain ∩ g.domain
  isOpen_domain' := f.isOpen_domain.inter g.isOpen_domain
  dense_domain' := f.dense_domain.inter_of_isOpen_left g.dense_domain f.isOpen_domain
  continuousOn' :=
    (f.continuousOn.mono Set.inter_subset_left).inf (g.continuousOn.mono Set.inter_subset_right)

@[simp, grind =]
lemma inf_toFun (f g : DenseOpenContinuousFun X) (x : X) :
    (f.inf g).toFun x = f.toFun x ⊓ g.toFun x := rfl

@[simp, grind =]
lemma inf_domain (f g : DenseOpenContinuousFun X) : (f.inf g).domain = f.domain ∩ g.domain := rfl

/-- Pointwise absolute value of a dense-open continuous function on its domain. -/
def abs (f : DenseOpenContinuousFun X) : DenseOpenContinuousFun X where
  toFun x := |f.toFun x|
  domain := f.domain
  isOpen_domain' := f.isOpen_domain
  dense_domain' := f.dense_domain
  continuousOn' := continuous_abs.comp_continuousOn f.continuousOn

@[simp, grind =]
lemma abs_toFun (f : DenseOpenContinuousFun X) (x : X) : f.abs.toFun x = |f.toFun x| := rfl

@[simp, grind =]
lemma abs_domain (f : DenseOpenContinuousFun X) : f.abs.domain = f.domain := rfl

/-- Pointwise inequality between two `DenseOpenContinuousFun`s on a dense subset extends to the
entire intersection of their domains. -/
theorem le_on_inter_of_dense {f g : DenseOpenContinuousFun X} {D : Set X} (hD : Dense D)
    (hle : ∀ x ∈ (f.domain ∩ g.domain) ∩ D, f.toFun x ≤ g.toFun x) :
    ∀ x ∈ f.domain ∩ g.domain, f.toFun x ≤ g.toFun x :=
  le_on_of_le_on_dense (f.isOpen_domain.inter g.isOpen_domain) hD
    (f.continuousOn.mono Set.inter_subset_left) (g.continuousOn.mono Set.inter_subset_right) hle

/-- Pointwise equality between two `DenseOpenContinuousFun`s on a dense subset extends to the
entire intersection of their domains. -/
theorem eq_on_inter_of_dense {f g : DenseOpenContinuousFun X} {D : Set X} (hD : Dense D)
    (heq : ∀ x ∈ (f.domain ∩ g.domain) ∩ D, f.toFun x = g.toFun x) :
    ∀ x ∈ f.domain ∩ g.domain, f.toFun x = g.toFun x :=
  eq_on_of_eq_on_dense (f.isOpen_domain.inter g.isOpen_domain) hD
    (f.continuousOn.mono Set.inter_subset_left) (g.continuousOn.mono Set.inter_subset_right) heq

end Basic

/-- Equivalence relation on `DenseOpenContinuousFun X`: two representatives are equivalent when
they agree on the intersection of their domains. -/
instance setoid (X : Type*) [TopologicalSpace X] : Setoid (DenseOpenContinuousFun X) where
  r f g := ∀ x ∈ f.domain ∩ g.domain, f.toFun x = g.toFun x
  iseqv :=
    { refl := fun _ _ _ ↦ rfl
      symm := fun h x hx ↦ (h x ⟨hx.2, hx.1⟩).symm
      trans := fun {_ g _} hfg hgh ↦
        eq_on_inter_of_dense g.dense_domain fun x ⟨⟨hxf, hxh⟩, hxg⟩ ↦
          (hfg x ⟨hxf, hxg⟩).trans (hgh x ⟨hxg, hxh⟩) }

section Equivalence

variable {X : Type*} [TopologicalSpace X]

/-- Characterization of equivalence on `DenseOpenContinuousFun X`. -/
@[simp, grind =]
lemma rel_iff {f g : DenseOpenContinuousFun X} :
    f ≈ g ↔ ∀ x ∈ f.domain ∩ g.domain, f.toFun x = g.toFun x := Iff.rfl

/-- Two dense-open continuous functions are equivalent if and only if they agree on some dense open
subset contained in the intersection of their domains. -/
theorem rel_iff_exists_dense_open {f g : DenseOpenContinuousFun X} :
    f ≈ g ↔ ∃ U : Set X, IsOpen U ∧ Dense U ∧ U ⊆ f.domain ∩ g.domain ∧
      ∀ x ∈ U, f.toFun x = g.toFun x := by
  refine ⟨fun h ↦ ⟨f.domain ∩ g.domain, f.isOpen_domain.inter g.isOpen_domain,
    f.dense_domain.inter_of_isOpen_left g.dense_domain f.isOpen_domain, Set.Subset.rfl, h⟩, ?_⟩
  rintro ⟨U, _, hUdense, _, hUeq⟩
  exact eq_on_inter_of_dense hUdense fun x ⟨_, hxU⟩ ↦ hUeq x hxU

/-- Pointwise inequality on the intersection of domains is invariant under equivalence of
representatives. -/
theorem le_on_inter_congr {f₁ g₁ f₂ g₂ : DenseOpenContinuousFun X}
    (hf : f₁ ≈ f₂) (hg : g₁ ≈ g₂)
    (h1 : ∀ x ∈ f₁.domain ∩ g₁.domain, f₁.toFun x ≤ g₁.toFun x) :
    ∀ x ∈ f₂.domain ∩ g₂.domain, f₂.toFun x ≤ g₂.toFun x :=
  le_on_inter_of_dense
    (f₁.dense_domain.inter_of_isOpen_left g₁.dense_domain f₁.isOpen_domain)
    fun x ⟨⟨hxf₂, hxg₂⟩, ⟨hxf₁, hxg₁⟩⟩ ↦ by
      rw [← hf x ⟨hxf₁, hxf₂⟩, ← hg x ⟨hxg₁, hxg₂⟩]
      exact h1 x ⟨hxf₁, hxg₁⟩

end Equivalence

section Product

variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

/-- Exterior product `(p ↦ f.toFun p.1 * g.toFun p.2)` on `f.domain ×ˢ g.domain`. -/
def prodMul (f : DenseOpenContinuousFun X₁) (g : DenseOpenContinuousFun X₂) :
    DenseOpenContinuousFun (X₁ × X₂) where
  toFun p := f.toFun p.1 * g.toFun p.2
  domain := f.domain ×ˢ g.domain
  isOpen_domain' := f.isOpen_domain.prod g.isOpen_domain
  dense_domain' := f.dense_domain.prod g.dense_domain
  continuousOn' :=
    (f.continuousOn.comp continuous_fst.continuousOn (fun _ hp ↦ (Set.mem_prod.mp hp).1)).mul
      (g.continuousOn.comp continuous_snd.continuousOn (fun _ hp ↦ (Set.mem_prod.mp hp).2))

@[simp, grind =]
lemma prodMul_toFun (f : DenseOpenContinuousFun X₁) (g : DenseOpenContinuousFun X₂)
    (p : X₁ × X₂) : (f.prodMul g).toFun p = f.toFun p.1 * g.toFun p.2 := rfl

@[simp, grind =]
lemma prodMul_domain (f : DenseOpenContinuousFun X₁) (g : DenseOpenContinuousFun X₂) :
    (f.prodMul g).domain = f.domain ×ˢ g.domain := rfl

end Product

end DenseOpenContinuousFun

/-! ### Quotient Archimedean Vector Lattice `DenseOpenFun` -/

/-- The Archimedean Riesz space $S(X)$ of equivalence classes of continuous real-valued functions
defined on dense open subsets of a topological space `X`. -/
def DenseOpenFun (X : Type*) [TopologicalSpace X] : Type _ :=
  Quotient (DenseOpenContinuousFun.setoid X)

namespace DenseOpenFun

section AlgebraAndOrder

variable {X : Type*} [TopologicalSpace X]

/-- Quotient projection sending a dense-open continuous function to its class in
`DenseOpenFun X`. -/
def mk (f : DenseOpenContinuousFun X) : DenseOpenFun X := Quotient.mk' f

/-- Definitional unfolding of `DenseOpenFun.mk`. -/
lemma mk_def (f : DenseOpenContinuousFun X) : mk f = Quotient.mk' f := rfl

/-- Induction principle on `DenseOpenFun X`. -/
@[elab_as_elim]
protected theorem ind {motive : DenseOpenFun X → Prop}
    (h : ∀ f : DenseOpenContinuousFun X, motive (mk f)) (x : DenseOpenFun X) : motive x :=
  Quotient.ind h x

/-- Binary induction principle on `DenseOpenFun X`. -/
@[elab_as_elim]
protected theorem ind₂ {motive : DenseOpenFun X → DenseOpenFun X → Prop}
    (h : ∀ f g : DenseOpenContinuousFun X, motive (mk f) (mk g)) (x y : DenseOpenFun X) :
    motive x y :=
  Quotient.ind₂ h x y

/-- Equality of quotient classes in `DenseOpenFun X` is equivalence of representatives. -/
lemma mk_eq_mk_iff_rel {f g : DenseOpenContinuousFun X} : mk f = mk g ↔ f ≈ g := Quotient.eq'

/-- Two classes in `DenseOpenFun X` coincide if and only if their representatives agree on the
intersection of their domains. -/
@[simp, grind =]
theorem mk_eq_mk_iff {f g : DenseOpenContinuousFun X} :
    mk f = mk g ↔ ∀ x ∈ f.domain ∩ g.domain, f.toFun x = g.toFun x :=
  Quotient.eq'

/-- Zero element of `DenseOpenFun X`. -/
instance instZero : Zero (DenseOpenFun X) := ⟨mk DenseOpenContinuousFun.zero⟩

/-- Definitional unfolding of `0 : DenseOpenFun X`. -/
lemma zero_def : (0 : DenseOpenFun X) = mk DenseOpenContinuousFun.zero := rfl

@[simp, grind =]
lemma mk_zero : mk (DenseOpenContinuousFun.zero (X := X)) = 0 := rfl

/-- A class `mk f` vanishes in `DenseOpenFun X` if and only if `f.toFun` vanishes on `f.domain`. -/
@[simp, grind =]
theorem mk_eq_zero_iff {f : DenseOpenContinuousFun X} :
    mk f = 0 ↔ ∀ x ∈ f.domain, f.toFun x = 0 := by
  rw [zero_def, mk_eq_mk_iff]
  simp

/-- Addition on `DenseOpenFun X`, given pointwise on the intersection of domains. -/
instance instAdd : Add (DenseOpenFun X) where
  add a b := Quotient.liftOn₂' a b (fun f g ↦ mk (f.add g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    refine mk_eq_mk_iff.mpr fun x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ ↦ ?_
    simp only [DenseOpenContinuousFun.add_toFun]
    rw [hf x ⟨hx1, hx3⟩, hg x ⟨hx2, hx4⟩]

@[simp, grind =]
lemma mk_add (f g : DenseOpenContinuousFun X) : mk f + mk g = mk (f.add g) := rfl

/-- Negation on `DenseOpenFun X`, given pointwise on the domain. -/
instance instNeg : Neg (DenseOpenFun X) where
  neg a := Quotient.liftOn' a (fun f ↦ mk f.neg) fun f₁ f₂ hf ↦ by
    refine mk_eq_mk_iff.mpr fun x hx ↦ ?_
    simp only [DenseOpenContinuousFun.neg_toFun]
    rw [hf x hx]

@[simp, grind =]
lemma mk_neg (f : DenseOpenContinuousFun X) : -mk f = mk f.neg := rfl

/-- Subtraction on `DenseOpenFun X`, given pointwise on the intersection of domains. -/
instance instSub : Sub (DenseOpenFun X) where
  sub a b := Quotient.liftOn₂' a b (fun f g ↦ mk (f.sub g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    refine mk_eq_mk_iff.mpr fun x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ ↦ ?_
    simp only [DenseOpenContinuousFun.sub_toFun]
    rw [hf x ⟨hx1, hx3⟩, hg x ⟨hx2, hx4⟩]

@[simp, grind =]
lemma mk_sub (f g : DenseOpenContinuousFun X) : mk f - mk g = mk (f.sub g) := rfl

/-- Real scalar multiplication on `DenseOpenFun X`. -/
instance instSMulReal : SMul ℝ (DenseOpenFun X) where
  smul c a := Quotient.liftOn' a (fun f ↦ mk (f.smul c)) fun f₁ f₂ hf ↦ by
    refine mk_eq_mk_iff.mpr fun x hx ↦ ?_
    simp only [DenseOpenContinuousFun.smul_toFun]
    rw [hf x hx]

@[simp, grind =]
lemma mk_smul (c : ℝ) (f : DenseOpenContinuousFun X) : c • mk f = mk (f.smul c) := rfl

/-- Additive commutative group structure on `DenseOpenFun X`. -/
instance instAddCommGroup : AddCommGroup (DenseOpenFun X) where
  add_assoc a b c := by
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    induction c using DenseOpenFun.ind with | _ h =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ add_assoc (f.toFun x) (g.toFun x) (h.toFun x)
  zero_add a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ zero_add (f.toFun x)
  add_zero a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ add_zero (f.toFun x)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_zero_iff.mpr fun x _ ↦ neg_add_cancel (f.toFun x)
  add_comm a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ add_comm (f.toFun x) (g.toFun x)
  sub_eq_add_neg a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ sub_eq_add_neg (f.toFun x) (g.toFun x)

/-- Real vector space structure on `DenseOpenFun X`. -/
instance instModuleReal : Module ℝ (DenseOpenFun X) where
  one_smul a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ one_mul (f.toFun x)
  mul_smul r s a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ mul_assoc r s (f.toFun x)
  smul_zero r := mk_eq_zero_iff.mpr fun _ _ ↦ mul_zero r
  smul_add r a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ mul_add r (f.toFun x) (g.toFun x)
  add_smul r s a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_mk_iff.mpr fun x _ ↦ add_mul r s (f.toFun x)
  zero_smul a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact mk_eq_zero_iff.mpr fun x _ ↦ zero_mul (f.toFun x)

/-- Pointwise order on `DenseOpenFun X` checked on the intersection of domains. -/
instance instLE : LE (DenseOpenFun X) where
  le a b := Quotient.liftOn₂' a b (fun f g ↦ ∀ x ∈ f.domain ∩ g.domain, f.toFun x ≤ g.toFun x)
    fun _ _ _ _ hf hg ↦ propext
      ⟨DenseOpenContinuousFun.le_on_inter_congr hf hg,
       DenseOpenContinuousFun.le_on_inter_congr (Setoid.symm hf) (Setoid.symm hg)⟩

/-- Pointwise characterization of `≤` on `DenseOpenFun X`. -/
@[simp, grind =]
theorem mk_le_mk_iff {f g : DenseOpenContinuousFun X} :
    mk f ≤ mk g ↔ ∀ x ∈ f.domain ∩ g.domain, f.toFun x ≤ g.toFun x := Iff.rfl

/-- Characterization of nonnegativity `0 ≤ mk f` in `DenseOpenFun X`. -/
@[simp, grind =]
theorem zero_le_mk_iff {f : DenseOpenContinuousFun X} :
    0 ≤ mk f ↔ ∀ x ∈ f.domain, 0 ≤ f.toFun x := by
  rw [zero_def, mk_le_mk_iff]
  simp

/-- Characterization of nonpositivity `mk f ≤ 0` in `DenseOpenFun X`. -/
@[simp, grind =]
theorem mk_le_zero_iff {f : DenseOpenContinuousFun X} :
    mk f ≤ 0 ↔ ∀ x ∈ f.domain, f.toFun x ≤ 0 := by
  rw [zero_def, mk_le_mk_iff]
  simp

/-- Partial order structure on `DenseOpenFun X`. -/
instance instPartialOrder : PartialOrder (DenseOpenFun X) where
  le_refl a := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact fun x _ ↦ le_rfl
  le_trans a b c hab hbc := by
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    induction c using DenseOpenFun.ind with | _ h =>
    exact DenseOpenContinuousFun.le_on_inter_of_dense g.dense_domain
      fun x ⟨⟨hxf, hxh⟩, hxg⟩ ↦ (hab x ⟨hxf, hxg⟩).trans (hbc x ⟨hxg, hxh⟩)
  le_antisymm a b hab hba := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact mk_eq_mk_iff.mpr fun x hx ↦ le_antisymm (hab x hx) (hba x ⟨hx.2, hx.1⟩)

/-- Binary supremum on `DenseOpenFun X`, given pointwise on the intersection of domains. -/
instance instMax : Max (DenseOpenFun X) where
  max a b := Quotient.liftOn₂' a b (fun f g ↦ mk (f.sup g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    refine mk_eq_mk_iff.mpr fun x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ ↦ ?_
    simp only [DenseOpenContinuousFun.sup_toFun]
    rw [hf x ⟨hx1, hx3⟩, hg x ⟨hx2, hx4⟩]

@[simp, grind =]
lemma mk_sup (f g : DenseOpenContinuousFun X) : mk f ⊔ mk g = mk (f.sup g) := rfl

/-- Binary infimum on `DenseOpenFun X`, given pointwise on the intersection of domains. -/
instance instMin : Min (DenseOpenFun X) where
  min a b := Quotient.liftOn₂' a b (fun f g ↦ mk (f.inf g)) fun f₁ g₁ f₂ g₂ hf hg ↦ by
    refine mk_eq_mk_iff.mpr fun x ⟨⟨hx1, hx2⟩, ⟨hx3, hx4⟩⟩ ↦ ?_
    simp only [DenseOpenContinuousFun.inf_toFun]
    rw [hf x ⟨hx1, hx3⟩, hg x ⟨hx2, hx4⟩]

@[simp, grind =]
lemma mk_inf (f g : DenseOpenContinuousFun X) : mk f ⊓ mk g = mk (f.inf g) := rfl

/-- Lattice structure on `DenseOpenFun X`. -/
instance instLattice : Lattice (DenseOpenFun X) where
  sup := Max.max
  inf := Min.min
  le_sup_left a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact fun x _ ↦ le_sup_left
  le_sup_right a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact fun x _ ↦ le_sup_right
  sup_le a b c hac hbc := by
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    induction c using DenseOpenFun.ind with | _ h =>
    exact fun x ⟨⟨hxf, hxg⟩, hxh⟩ ↦ sup_le (hac x ⟨hxf, hxh⟩) (hbc x ⟨hxg, hxh⟩)
  inf_le_left a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact fun x _ ↦ inf_le_left
  inf_le_right a b := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact fun x _ ↦ inf_le_right
  le_inf a b c hab hac := by
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    induction c using DenseOpenFun.ind with | _ h =>
    exact fun x ⟨hxf, ⟨hxg, hxh⟩⟩ ↦ le_inf (hab x ⟨hxf, hxg⟩) (hac x ⟨hxf, hxh⟩)

/-- Translation-invariant ordered additive monoid structure on `DenseOpenFun X`. -/
instance instIsOrderedAddMonoid : IsOrderedAddMonoid (DenseOpenFun X) where
  add_le_add_left a b hab c := by
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    induction c using DenseOpenFun.ind with | _ h =>
    exact fun x ⟨⟨hxf, _⟩, ⟨hxg, _⟩⟩ ↦ add_le_add_left (hab x ⟨hxf, hxg⟩) (h.toFun x)

/-- Ordered `ℝ`-module structure on `DenseOpenFun X` (which in particular provides
`PosSMulMono ℝ (DenseOpenFun X)`). -/
instance instIsOrderedModuleReal : IsOrderedModule ℝ (DenseOpenFun X) where
  smul_le_smul_of_nonneg_left {r} hr {a b} hab := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    exact fun x hx ↦ mul_le_mul_of_nonneg_left (hab x hx) hr
  smul_le_smul_of_nonneg_right {a} ha {r s} hrs := by
    induction a using DenseOpenFun.ind with | _ f =>
    exact fun x hx ↦ mul_le_mul_of_nonneg_right hrs ((zero_le_mk_iff.mp ha) x hx.1)

/-- `DenseOpenFun X` is an Archimedean lattice-ordered abelian group. -/
instance instIsArchimedeanLatticeGroup : IsArchimedeanLatticeGroup (DenseOpenFun X) where
  eq_zero_of_forall_nsmul_le a b ha hb hbound := by
    induction a, b using DenseOpenFun.ind₂ with | _ f g =>
    rw [zero_le_mk_iff] at ha hb
    refine mk_eq_zero_iff.mpr fun x hxf ↦ ?_
    have h0 := DenseOpenContinuousFun.eq_on_inter_of_dense (f := f)
      (g := DenseOpenContinuousFun.zero) g.dense_domain fun y ⟨⟨hyf, _⟩, hyg⟩ ↦ ?_
    · exact h0 x ⟨hxf, trivial⟩
    · refine IsArchimedeanLatticeGroup.eq_zero_of_forall_nsmul_le (ha y hyf) (hb y hyg) fun n ↦ ?_
      have hn : (n : ℝ) • mk f ≤ mk g := by
        simpa only [Nat.cast_smul_eq_nsmul] using hbound n
      rw [mk_smul, mk_le_mk_iff] at hn
      simpa only [nsmul_eq_mul, DenseOpenContinuousFun.smul_toFun] using hn y ⟨hyf, hyg⟩

/-- Canonical bundled Riesz homomorphism embedding `C(X, ℝ)` into `DenseOpenFun X`. -/
def ofContinuousMap : PaperLib.RieszHom ℝ C(X, ℝ) (DenseOpenFun X) where
  toFun f := mk (DenseOpenContinuousFun.ofContinuousMap f)
  map_add' _ _ := mk_eq_mk_iff.mpr fun _ _ ↦ rfl
  map_smul' _ _ := mk_eq_mk_iff.mpr fun _ _ ↦ rfl
  map_sup' _ _ := mk_eq_mk_iff.mpr fun _ _ ↦ rfl

/-- Definitional unfolding of `DenseOpenFun.ofContinuousMap`. -/
lemma ofContinuousMap_def :
    ofContinuousMap (X := X) =
      { toFun := fun f ↦ mk (DenseOpenContinuousFun.ofContinuousMap f)
        map_add' := fun _ _ ↦ mk_eq_mk_iff.mpr fun _ _ ↦ rfl
        map_smul' := fun _ _ ↦ mk_eq_mk_iff.mpr fun _ _ ↦ rfl
        map_sup' := fun _ _ ↦ mk_eq_mk_iff.mpr fun _ _ ↦ rfl } := rfl

/-- Evaluation of `DenseOpenFun.ofContinuousMap` at a continuous function. -/
@[simp, grind =]
lemma ofContinuousMap_apply (f : C(X, ℝ)) :
    ofContinuousMap f = mk (DenseOpenContinuousFun.ofContinuousMap f) := rfl

/-- Evaluation of modulus `|mk f|` on a representative `f`. -/
@[simp, grind =]
lemma mk_abs (f : DenseOpenContinuousFun X) : |mk f| = mk f.abs :=
  mk_eq_mk_iff.mpr fun _ _ ↦ rfl

/-- Evaluation of positive part `(mk f)⁺` on a representative `f`. -/
@[simp, grind =]
lemma mk_posPart (f : DenseOpenContinuousFun X) :
    (mk f)⁺ = mk (f.sup DenseOpenContinuousFun.zero) :=
  rfl

/-- Evaluation of negative part `(mk f)⁻` on a representative `f`. -/
@[simp, grind =]
lemma mk_negPart (f : DenseOpenContinuousFun X) :
    (mk f)⁻ = mk (f.neg.sup DenseOpenContinuousFun.zero) :=
  rfl

/-- The canonical Riesz homomorphism `C(X, ℝ) → DenseOpenFun X` is injective. -/
theorem ofContinuousMap_injective : Function.Injective (ofContinuousMap (X := X)) := by
  intro f g hfg
  ext x
  exact (mk_eq_mk_iff.mp hfg) x ⟨trivial, trivial⟩

/-- `ofContinuousMap` reflects and preserves the pointwise order on `C(X, ℝ)`. -/
@[grind =]
theorem ofContinuousMap_le_iff {f g : C(X, ℝ)} :
    ofContinuousMap f ≤ ofContinuousMap g ↔ f ≤ g := by
  simp [ContinuousMap.le_def]

end AlgebraAndOrder

/-! ### Natural Product Riesz Bimorphism -/

section ProductBilinear

variable {X₁ X₂ : Type*} [TopologicalSpace X₁] [TopologicalSpace X₂]

variable (X₁ X₂) in
/-- Natural `ℝ`-bilinear product map `S(X₁) →ₗ[ℝ] S(X₂) →ₗ[ℝ] S(X₁ × X₂)` induced by
`(f₁, f₂) ↦ (p ↦ f₁ p.1 * f₂ p.2)` on `f₁.domain ×ˢ f₂.domain`. -/
def prodBilin : DenseOpenFun X₁ →ₗ[ℝ] DenseOpenFun X₂ →ₗ[ℝ] DenseOpenFun (X₁ × X₂) where
  toFun a :=
    { toFun := fun b ↦ Quotient.liftOn₂' a b (fun f g ↦ mk (f.prodMul g))
        fun f₁ g₁ f₂ g₂ hf hg ↦ by
          refine mk_eq_mk_iff.mpr fun p ⟨⟨hp1, hp2⟩, ⟨hp3, hp4⟩⟩ ↦ ?_
          simp only [DenseOpenContinuousFun.prodMul_toFun]
          rw [hf p.1 ⟨hp1, hp3⟩, hg p.2 ⟨hp2, hp4⟩]
      map_add' := fun b c ↦ by
        induction a using DenseOpenFun.ind with | _ f =>
        induction b, c using DenseOpenFun.ind₂ with | _ g₁ g₂ =>
        exact mk_eq_mk_iff.mpr fun p _ ↦ mul_add (f.toFun p.1) (g₁.toFun p.2) (g₂.toFun p.2)
      map_smul' := fun r b ↦ by
        induction a using DenseOpenFun.ind with | _ f =>
        induction b using DenseOpenFun.ind with | _ g =>
        exact mk_eq_mk_iff.mpr fun p _ ↦ by
          change f.toFun p.1 * (r * g.toFun p.2) = r * (f.toFun p.1 * g.toFun p.2)
          ring }
  map_add' a₁ a₂ := by
    ext b
    induction a₁, a₂ using DenseOpenFun.ind₂ with | _ f₁ f₂ =>
    induction b using DenseOpenFun.ind with | _ g =>
    exact mk_eq_mk_iff.mpr fun p _ ↦ add_mul (f₁.toFun p.1) (f₂.toFun p.1) (g.toFun p.2)
  map_smul' r a := by
    ext b
    induction a using DenseOpenFun.ind with | _ f =>
    induction b using DenseOpenFun.ind with | _ g =>
    exact mk_eq_mk_iff.mpr fun p _ ↦ mul_assoc r (f.toFun p.1) (g.toFun p.2)

/-- Action of `prodBilin` on quotient representatives. -/
@[simp, grind =]
lemma prodBilin_mk_mk (f₁ : DenseOpenContinuousFun X₁) (f₂ : DenseOpenContinuousFun X₂) :
    prodBilin X₁ X₂ (mk f₁) (mk f₂) = mk (f₁.prodMul f₂) := rfl

/-- Uniqueness characterization of `prodBilin` by its action on quotient representatives. -/
theorem eq_prodBilin_of_mk_mk
    (B : DenseOpenFun X₁ →ₗ[ℝ] DenseOpenFun X₂ →ₗ[ℝ] DenseOpenFun (X₁ × X₂))
    (hB : ∀ (f₁ : DenseOpenContinuousFun X₁) (f₂ : DenseOpenContinuousFun X₂),
      B (mk f₁) (mk f₂) = mk (f₁.prodMul f₂)) :
    B = prodBilin X₁ X₂ := by
  ext a b
  induction a using DenseOpenFun.ind with | _ f₁ =>
  induction b using DenseOpenFun.ind with | _ f₂ =>
  exact (hB f₁ f₂).trans (prodBilin_mk_mk f₁ f₂).symm

/-- For every `0 ≤ f` in `DenseOpenFun X₁`, the right partial map `prodBilin X₁ X₂ f` is a
Riesz homomorphism. -/
theorem isRieszHom_prodBilin_right {f : DenseOpenFun X₁} (hf : 0 ≤ f) :
    PaperLib.LinearMap.IsRieszHom (prodBilin X₁ X₂ f) := by
  induction f using DenseOpenFun.ind with | _ f₁ =>
  rw [zero_le_mk_iff] at hf
  intro b c
  induction b, c using DenseOpenFun.ind₂ with | _ g₁ g₂ =>
  simp only [mk_sup, prodBilin_mk_mk]
  exact mk_eq_mk_iff.mpr fun p hp ↦
    mul_max_of_nonneg (g₁.toFun p.2) (g₂.toFun p.2) (hf p.1 hp.1.1)

/-- For every `0 ≤ g` in `DenseOpenFun X₂`, the left partial map `(prodBilin X₁ X₂).flip g` is a
Riesz homomorphism. -/
theorem isRieszHom_prodBilin_left {g : DenseOpenFun X₂} (hg : 0 ≤ g) :
    PaperLib.LinearMap.IsRieszHom ((prodBilin X₁ X₂).flip g) := by
  induction g using DenseOpenFun.ind with | _ g₁ =>
  rw [zero_le_mk_iff] at hg
  intro a b
  induction a, b using DenseOpenFun.ind₂ with | _ f₁ f₂ =>
  simp only [LinearMap.flip_apply, mk_sup, prodBilin_mk_mk]
  exact mk_eq_mk_iff.mpr fun p hp ↦
    max_mul_of_nonneg (f₁.toFun p.1) (f₂.toFun p.1) (hg p.2 hp.1.2)

/-- `prodBilin` preserves nonnegativity. -/
theorem prodBilin_nonneg {f : DenseOpenFun X₁} {g : DenseOpenFun X₂}
    (hf : 0 ≤ f) (hg : 0 ≤ g) : 0 ≤ prodBilin X₁ X₂ f g :=
  (isRieszHom_prodBilin_right hf).nonneg_of_nonneg hg

/-- Bi-injectivity of `prodBilin`: a pure product vanishes if and only if one of its factors
vanishes. -/
theorem prodBilin_eq_zero_iff (f : DenseOpenFun X₁) (g : DenseOpenFun X₂) :
    prodBilin X₁ X₂ f g = 0 ↔ f = 0 ∨ g = 0 := by
  refine ⟨fun hfg ↦ ?_, fun h ↦ h.elim (fun hf ↦ by simp [hf]) (fun hg ↦ by simp [hg])⟩
  induction f using DenseOpenFun.ind with | _ f₁ =>
  induction g using DenseOpenFun.ind with | _ g₁ =>
  by_cases hf : mk f₁ = 0
  · exact Or.inl hf
  · right
    rw [mk_eq_zero_iff] at hf
    push Not at hf
    obtain ⟨x, hxf, hfx⟩ := hf
    refine mk_eq_zero_iff.mpr fun y hyg ↦ ?_
    have hmul : f₁.toFun x * g₁.toFun y = 0 :=
      (mk_eq_zero_iff.mp hfg) (x, y) ⟨hxf, hyg⟩
    exact (mul_eq_zero.mp hmul).resolve_left hfx

/-- Compatibility of `prodBilin` with pointwise exterior multiplication of globally continuous
functions via `ofContinuousMap`. -/
theorem prodBilin_ofContinuousMap (f₁ : C(X₁, ℝ)) (f₂ : C(X₂, ℝ)) :
    prodBilin X₁ X₂ (ofContinuousMap f₁) (ofContinuousMap f₂) =
      ofContinuousMap ((f₁.comp ContinuousMap.fst) * (f₂.comp ContinuousMap.snd)) :=
  mk_eq_mk_iff.mpr fun _ _ ↦ rfl

end ProductBilinear

/-! ### Concrete Nontrivial Witnesses -/

section Witnesses

/-- `DenseOpenFun X` is nontrivial for every nonempty topological space `X`. -/
instance instNontrivial {X : Type*} [TopologicalSpace X] [Nonempty X] :
    Nontrivial (DenseOpenFun X) where
  exists_pair_ne :=
    ⟨ofContinuousMap (ContinuousMap.const X 0), ofContinuousMap (ContinuousMap.const X 1),
      fun h ↦ by
        obtain ⟨x⟩ := ‹Nonempty X›
        have h01 : (0 : ℝ) = 1 :=
          congr_fun (congr_arg DFunLike.coe (ofContinuousMap_injective h)) x
        exact zero_ne_one h01⟩

/-- Concrete nontriviality witness for `DenseOpenFun ℝ`. -/
theorem nontrivial_real : Nontrivial (DenseOpenFun ℝ) := inferInstance

/-- The reciprocal function `x ↦ x⁻¹` on the dense open set `{x : ℝ | x ≠ 0}`, witnessing a
genuine element of `DenseOpenFun ℝ` outside `C(ℝ, ℝ)`. -/
noncomputable def invReal : DenseOpenFun ℝ :=
  mk
    { toFun := fun x ↦ x⁻¹
      domain := {x : ℝ | x ≠ 0}
      isOpen_domain' := isOpen_ne
      dense_domain' := dense_compl_singleton (0 : ℝ)
      continuousOn' := continuousOn_inv₀ }

/-- Definitional unfolding of `DenseOpenFun.invReal`. -/
lemma invReal_def :
    invReal = mk
      { toFun := fun x ↦ x⁻¹
        domain := {x : ℝ | x ≠ 0}
        isOpen_domain' := isOpen_ne
        dense_domain' := dense_compl_singleton (0 : ℝ)
        continuousOn' := continuousOn_inv₀ } := rfl

/-- `invReal` is a nonzero element of `DenseOpenFun ℝ`. -/
theorem invReal_ne_zero : invReal ≠ 0 := by
  intro h
  have h1 : (1 : ℝ)⁻¹ = 0 := (mk_eq_zero_iff.mp h) 1 one_ne_zero
  norm_num at h1

/-- `invReal` does not lie in the image of `ofContinuousMap : C(ℝ, ℝ) → DenseOpenFun ℝ`, showing
that `DenseOpenFun ℝ` strictly extends `C(ℝ, ℝ)`. -/
theorem invReal_notMem_range_ofContinuousMap :
    invReal ∉ Set.range (ofContinuousMap (X := ℝ)) := by
  rintro ⟨g, hg⟩
  have hcont : ContinuousAt g 0 := g.continuous.continuousAt
  rw [Metric.continuousAt_iff] at hcont
  obtain ⟨δ, hδ, hball⟩ := hcont 1 zero_lt_one
  let x : ℝ := min (δ / 2) (|g 0| + 2)⁻¹
  have hx_pos : 0 < x := lt_min (half_pos hδ) (inv_pos.mpr (by positivity))
  have hx_lt_δ : dist x 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hx_pos]
    exact lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδ)
  have hgx_near : |g x - g 0| < 1 := by
    simpa only [Real.dist_eq] using hball hx_lt_δ
  have hgx_eq : g x = x⁻¹ := (mk_eq_mk_iff.mp hg) x ⟨trivial, hx_pos.ne'⟩
  have hx_inv_ge : |g 0| + 2 ≤ x⁻¹ := by
    have hle : x ≤ (|g 0| + 2)⁻¹ := min_le_right _ _
    have hpos : 0 < |g 0| + 2 := by positivity
    rw [← inv_inv (|g 0| + 2)]
    exact inv_anti₀ hx_pos hle
  have hle_abs : g 0 ≤ |g 0| := le_abs_self (g 0)
  have hgx_lt : g x < g 0 + 1 := by linarith [(abs_lt.mp hgx_near).2]
  linarith

/-- `prodBilin ℝ ℝ` is nonzero on `DenseOpenFun ℝ × DenseOpenFun ℝ`. -/
theorem prodBilin_real_ne_zero : prodBilin ℝ ℝ ≠ 0 := by
  intro h
  have h0 : prodBilin ℝ ℝ invReal invReal = 0 := by simp [h]
  rcases (prodBilin_eq_zero_iff invReal invReal).mp h0 with h1 | h1 <;>
    exact invReal_ne_zero h1

/-- Concrete nonzero evaluation witness for `prodBilin ℝ ℝ` on the strictly dense-open element
`invReal`. -/
theorem prodBilin_real_invReal_ne_zero : prodBilin ℝ ℝ invReal invReal ≠ 0 :=
  fun h ↦ ((prodBilin_eq_zero_iff invReal invReal).mp h).elim invReal_ne_zero invReal_ne_zero

end Witnesses

end DenseOpenFun

end VectorLattice
