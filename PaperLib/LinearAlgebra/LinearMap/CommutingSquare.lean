module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.LinearAlgebra.Quotient.Basic

import TauCeti.LinearAlgebra.LinearMap.Comp
import TauCeti.LinearAlgebra.LinearMap.EqOn
import TauCeti.LinearAlgebra.LinearMap.Ker
import TauCeti.LinearAlgebra.LinearMap.Range

/-!
# Commuting Squares of Linear Maps, Intertwiners, and Span Agreement

Given a commuting square `g ∘ₗ e₁ = e₂ ∘ₗ f` of `R`-linear maps (`f : M →ₗ[R] N`,
`g : M' →ₗ[R] N'`, `e₁ : M →ₗ[R] M'`, `e₂ : N →ₗ[R] N'`), the horizontal maps restrict and
descend to canonical homomorphisms on kernels (`LinearMap.kerMapOfCompEq`), ranges
(`LinearMap.rangeMapOfCompEq`), and—over a ring—cokernels (`LinearMap.cokerMapOfCompEq`). This
module establishes functoriality of these induced maps under identity squares and horizontal
pasting together with sharp injectivity and surjectivity criteria refining the transport lemmas of
`TauCeti.LinearAlgebra.LinearMap.Ker` and `TauCeti.LinearAlgebra.LinearMap.Range`.

Specializing commuting squares to endomorphisms (`dN ∘ₗ f = f ∘ₗ dM`), we develop the predicate
`LinearMap.IsIntertwining`, its closure properties (including powers, linear equivalences, and
univariate polynomial evaluation `Polynomial.aeval`), induced endomorphisms on kernels, ranges, and
cokernels, the bundled `R`-submodule `LinearMap.intertwinerSubmodule R dM dN` over commutative
semirings, and nontrivial positive and negative witnesses on `R × R`. We also prove the
postcomposition split-section identity `LinearMap.llcomp_comp_llcomp_eq_id` dual to
`LinearMap.lcomp_comp_lcomp_eq_id` (`TauCeti.LinearAlgebra.LinearMap.Comp`), and extend
`TauCeti.LinearAlgebra.LinearMap.EqOn` with pointwise agreement characterizations for semilinear
maps on `W ⊔ Submodule.span R s`, indexed suprema `⨆ i, W i`, and `Submodule.span R (insert x s)`.

## Main declarations

* `LinearMap.kerMapOfCompEq`, `LinearMap.rangeMapOfCompEq`, `LinearMap.cokerMapOfCompEq`,
  `LinearMap.kerEquivOfCompEq`, `LinearMap.rangeEquivOfCompEq`, `LinearMap.cokerEquivOfCompEq`:
  induced `R`-linear maps and isomorphisms on kernels, ranges, and cokernels of a commuting square.
* `LinearMap.injective_kerMapOfCompEq_iff`, `LinearMap.surjective_kerMapOfCompEq_iff`,
  `LinearMap.surjective_kerMapOfCompEq_iff_of_ker_eq_bot`,
  `LinearMap.surjective_kerMapOfCompEq_iff_of_injective`,
  `LinearMap.surjective_cokerMapOfCompEq_iff`, `LinearMap.injective_cokerMapOfCompEq_iff`,
  `LinearMap.injective_cokerMapOfCompEq_iff_of_surjective`: sharp injectivity and surjectivity
  characterizations for induced kernel and cokernel maps.
* `LinearMap.IsIntertwining`, `LinearMap.intertwinerSubmodule`: intertwining linear maps between
  modules equipped with endomorphisms and their bundled `R`-submodule.
* `LinearMap.llcomp_comp_llcomp_eq_id`: postcomposition with a retraction of a section is a
  retraction of postcomposition with the section.
* `LinearMap.eqOn_sup_span_iff`, `LinearMap.eqOn_iSup_iff_commuting_square`,
  `LinearMap.eqOn_span_insert_iff`,
  `LinearMap.eq_iff_eqOn_of_sup_span_eq_top`, `LinearMap.ext_of_eqOn_of_sup_span_eq_top`: agreement
  of semilinear maps on generated submodules.

## References

* John Owen, Bernd Schulze, *Mobility of geometric constraint systems with extrusion symmetry*,
  arXiv:2304.12740 (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace LinearMap

/-! ### Induced kernel and range homomorphisms of commuting squares over semirings -/

section SquareSemiring

variable {R M N M' N' : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]
  [AddCommMonoid M'] [Module R M'] [AddCommMonoid N'] [Module R N']

/-- Horizontal pasting of two commuting squares `g ∘ₗ e₁ = e₂ ∘ₗ f` and `k ∘ₗ e₁' = e₂' ∘ₗ g` of
`R`-linear maps yields `k ∘ₗ (e₁' ∘ₗ e₁) = (e₂' ∘ₗ e₂) ∘ₗ f`. -/
theorem comp_comp_eq_of_comp_eq {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {k : M'' →ₗ[R] N''}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} {e₁' : M' →ₗ[R] M''} {e₂' : N' →ₗ[R] N''}
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (h' : k ∘ₗ e₁' = e₂' ∘ₗ g) :
    k ∘ₗ (e₁' ∘ₗ e₁) = (e₂' ∘ₗ e₂) ∘ₗ f := by
  rw [← comp_assoc, h', comp_assoc, h, comp_assoc]

/-- In any commuting square `g ∘ₗ e₁ = e₂ ∘ₗ f`, `e₁` carries `ker f` into `ker g`. -/
theorem map_ker_le_of_comp_eq {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'}
    {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f) : (ker f).map e₁ ≤ ker g := by
  rw [Submodule.map_le_iff_le_comap, ← ker_comp, h, ker_comp]
  exact ker_le_ker_comp f e₂

/-- In any commuting square `g ∘ₗ e₁ = e₂ ∘ₗ f`, `e₂` carries `range f` into `range g`. -/
theorem map_range_le_of_comp_eq {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'}
    {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f) : (range f).map e₂ ≤ range g := by
  rw [← range_comp, ← h]
  exact range_comp_le_range e₁ g

/-- The canonical `R`-linear homomorphism `ker f →ₗ[R] ker g` induced on kernels by a commuting
square `g ∘ₗ e₁ = e₂ ∘ₗ f`, sending `x : ker f` to `e₁ x` inside `ker g`. -/
def kerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) : ker f →ₗ[R] ker g :=
  (e₁.comp (ker f).subtype).codRestrict (ker g) fun x ↦
    map_ker_le_of_comp_eq h (Submodule.mem_map_of_mem x.property)

/-- Explicit `codRestrict` formula for `LinearMap.kerMapOfCompEq`. -/
theorem kerMapOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    kerMapOfCompEq f g e₁ e₂ h =
      (e₁.comp (ker f).subtype).codRestrict (ker g) fun x ↦
        map_ker_le_of_comp_eq h (Submodule.mem_map_of_mem x.property) :=
  rfl

/-- Evaluation of `LinearMap.kerMapOfCompEq` in the ambient module `M'` agrees with `e₁`. -/
@[simp, grind =]
theorem coe_kerMapOfCompEq_apply (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (x : ker f) :
    (kerMapOfCompEq f g e₁ e₂ h x : M') = e₁ x :=
  rfl

/-- Composing `LinearMap.kerMapOfCompEq` with `(ker g).subtype` recovers `e₁ ∘ₗ (ker f).subtype`. -/
@[simp]
theorem subtype_comp_kerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    (ker g).subtype ∘ₗ kerMapOfCompEq f g e₁ e₂ h = e₁ ∘ₗ (ker f).subtype :=
  rfl

/-- Functoriality of `LinearMap.kerMapOfCompEq` on the identity commuting square. -/
@[simp]
theorem kerMapOfCompEq_id (f : M →ₗ[R] N)
    (h : f ∘ₗ LinearMap.id = LinearMap.id ∘ₗ f := by simp) :
    kerMapOfCompEq f f .id .id h = .id := by
  ext x
  rfl

/-- Horizontal pasting functoriality of `LinearMap.kerMapOfCompEq`. -/
theorem kerMapOfCompEq_comp {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (k : M'' →ₗ[R] N'')
    (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N') (e₁' : M' →ₗ[R] M'') (e₂' : N' →ₗ[R] N'')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (h' : k ∘ₗ e₁' = e₂' ∘ₗ g)
    (h'' : k ∘ₗ (e₁' ∘ₗ e₁) = (e₂' ∘ₗ e₂) ∘ₗ f := comp_comp_eq_of_comp_eq h h') :
    kerMapOfCompEq f k (e₁' ∘ₗ e₁) (e₂' ∘ₗ e₂) h'' =
      kerMapOfCompEq g k e₁' e₂' h' ∘ₗ kerMapOfCompEq f g e₁ e₂ h := by
  ext x
  rfl

/-- The kernel of `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is `(ker e₁).comap (ker f).subtype`. -/
theorem ker_kerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    ker (kerMapOfCompEq f g e₁ e₂ h) = (ker e₁).comap (ker f).subtype := by
  ext x
  simp [Subtype.ext_iff]

/-- Over a semiring, the kernel of `LinearMap.kerMapOfCompEq f g e₁ e₂ h` vanishes if and only if
`ker f` and `ker e₁` are disjoint submodules of `M`. -/
theorem ker_kerMapOfCompEq_eq_bot_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    ker (kerMapOfCompEq f g e₁ e₂ h) = ⊥ ↔ Disjoint (ker f) (ker e₁) := by
  rw [ker_kerMapOfCompEq, disjoint_iff_inf_le]
  constructor
  · intro hbot x ⟨hxf, hxe⟩
    have hx0 : (⟨x, hxf⟩ : ker f) ∈ (⊥ : Submodule R (ker f)) := hbot ▸ hxe
    simpa [Subtype.ext_iff] using hx0
  · intro hdisj
    rw [eq_bot_iff]
    exact fun x hx ↦ Subtype.ext (hdisj ⟨x.property, hx⟩)

/-- If `e₁` is injective, then `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is injective. -/
theorem injective_kerMapOfCompEq_of_injective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (he₁ : Function.Injective e₁) :
    Function.Injective (kerMapOfCompEq f g e₁ e₂ h) :=
  fun _ _ hxy ↦ Subtype.ext (he₁ (congrArg Subtype.val hxy))

/-- The range of `LinearMap.kerMapOfCompEq f g e₁ e₂ h` inside `ker g` is the preimage of
`(ker f).map e₁` under `(ker g).subtype`. -/
theorem range_kerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    range (kerMapOfCompEq f g e₁ e₂ h) = ((ker f).map e₁).comap (ker g).subtype := by
  ext y
  simp only [mem_range, Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_map]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨x.val, x.property, congrArg Subtype.val hx⟩,
    fun ⟨x, hx, hxe⟩ ↦ ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩

/-- `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is surjective if and only if `ker g ≤ (ker f).map e₁`. -/
theorem surjective_kerMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Surjective (kerMapOfCompEq f g e₁ e₂ h) ↔ ker g ≤ (ker f).map e₁ := by
  rw [← range_eq_top, range_kerMapOfCompEq, eq_top_iff]
  exact ⟨fun htop y hy ↦ htop (show (⟨y, hy⟩ : ker g) ∈ ⊤ from trivial),
    fun hle y _ ↦ hle y.property⟩

/-- When `ker e₂ = ⊥`, `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is surjective if and only if
`ker g ≤ range e₁`. -/
theorem surjective_kerMapOfCompEq_iff_of_ker_eq_bot {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (he₂ : ker e₂ = ⊥) :
    Function.Surjective (kerMapOfCompEq f g e₁ e₂ h) ↔ ker g ≤ range e₁ := by
  rw [surjective_kerMapOfCompEq_iff]
  refine ⟨fun hle ↦ hle.trans ((Submodule.map_mono le_top).trans (by rw [Submodule.map_top])),
    fun hle y hy ↦ ?_⟩
  obtain ⟨m, rfl⟩ := hle hy
  refine ⟨m, mem_ker.mpr ?_, rfl⟩
  have hm : f m ∈ ker e₂ := by
    rw [mem_ker]
    have hcomm := DFunLike.congr_fun h m
    simpa [mem_ker.mp hy] using hcomm.symm
  rwa [he₂, Submodule.mem_bot] at hm

/-- When `e₂` is injective, `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is surjective if and only if
`ker g ≤ range e₁`. -/
theorem surjective_kerMapOfCompEq_iff_of_injective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f)
    (he₂ : Function.Injective e₂) :
    Function.Surjective (kerMapOfCompEq f g e₁ e₂ h) ↔ ker g ≤ range e₁ :=
  surjective_kerMapOfCompEq_iff_of_ker_eq_bot h (ker_eq_bot_of_injective he₂)

/-- If `e₁` is surjective and `e₂` is injective in `g ∘ₗ e₁ = e₂ ∘ₗ f`, then
`LinearMap.kerMapOfCompEq f g e₁ e₂ h` is surjective (`LinearMap.map_ker_eq_ker_of_comp_eq`). -/
theorem surjective_kerMapOfCompEq_of_surjective_of_injective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f)
    (he₁ : Function.Surjective e₁) (he₂ : Function.Injective e₂) :
    Function.Surjective (kerMapOfCompEq f g e₁ e₂ h) := by
  rw [surjective_kerMapOfCompEq_iff, map_ker_eq_ker_of_comp_eq f he₁ he₂ h]

/-- The canonical `R`-linear homomorphism `range f →ₗ[R] range g` induced on ranges by a commuting
square `g ∘ₗ e₁ = e₂ ∘ₗ f`, sending `y : range f` to `e₂ y` inside `range g`. -/
def rangeMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) : range f →ₗ[R] range g :=
  (e₂.comp (range f).subtype).codRestrict (range g) fun y ↦
    map_range_le_of_comp_eq h (Submodule.mem_map_of_mem y.property)

/-- Explicit `codRestrict` formula for `LinearMap.rangeMapOfCompEq`. -/
theorem rangeMapOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    rangeMapOfCompEq f g e₁ e₂ h =
      (e₂.comp (range f).subtype).codRestrict (range g) fun y ↦
        map_range_le_of_comp_eq h (Submodule.mem_map_of_mem y.property) :=
  rfl

/-- Evaluation of `LinearMap.rangeMapOfCompEq` in the ambient module `N'` agrees with `e₂`. -/
@[simp, grind =]
theorem coe_rangeMapOfCompEq_apply (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (y : range f) :
    (rangeMapOfCompEq f g e₁ e₂ h y : N') = e₂ y :=
  rfl

/-- Composing `LinearMap.rangeMapOfCompEq` with `(range g).subtype` recovers
`e₂ ∘ₗ (range f).subtype`. -/
@[simp]
theorem subtype_comp_rangeMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    (range g).subtype ∘ₗ rangeMapOfCompEq f g e₁ e₂ h = e₂ ∘ₗ (range f).subtype :=
  rfl

/-- Evaluating `LinearMap.rangeMapOfCompEq` on `f.rangeRestrict m` yields
`g.rangeRestrict (e₁ m)`. -/
@[simp]
theorem rangeMapOfCompEq_rangeRestrict (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (m : M) :
    rangeMapOfCompEq f g e₁ e₂ h (f.rangeRestrict m) = g.rangeRestrict (e₁ m) :=
  Subtype.ext (DFunLike.congr_fun h m).symm

/-- Functoriality of `LinearMap.rangeMapOfCompEq` on the identity commuting square. -/
@[simp]
theorem rangeMapOfCompEq_id (f : M →ₗ[R] N)
    (h : f ∘ₗ LinearMap.id = LinearMap.id ∘ₗ f := by simp) :
    rangeMapOfCompEq f f .id .id h = .id := by
  ext y
  rfl

/-- Horizontal pasting functoriality of `LinearMap.rangeMapOfCompEq`. -/
theorem rangeMapOfCompEq_comp {M'' N'' : Type*} [AddCommMonoid M''] [Module R M'']
    [AddCommMonoid N''] [Module R N''] (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (k : M'' →ₗ[R] N'')
    (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N') (e₁' : M' →ₗ[R] M'') (e₂' : N' →ₗ[R] N'')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (h' : k ∘ₗ e₁' = e₂' ∘ₗ g)
    (h'' : k ∘ₗ (e₁' ∘ₗ e₁) = (e₂' ∘ₗ e₂) ∘ₗ f := comp_comp_eq_of_comp_eq h h') :
    rangeMapOfCompEq f k (e₁' ∘ₗ e₁) (e₂' ∘ₗ e₂) h'' =
      rangeMapOfCompEq g k e₁' e₂' h' ∘ₗ rangeMapOfCompEq f g e₁ e₂ h := by
  ext y
  rfl

/-- `LinearMap.rangeMapOfCompEq f g e₁ e₂ h` is surjective if and only if
`range g ≤ (range f).map e₂`. -/
theorem surjective_rangeMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Surjective (rangeMapOfCompEq f g e₁ e₂ h) ↔ range g ≤ (range f).map e₂ :=
  ⟨fun hsurj y hy ↦ let ⟨x, hx⟩ := hsurj ⟨y, hy⟩; ⟨x.val, x.property, congrArg Subtype.val hx⟩,
    fun hle y ↦ let ⟨x, hx, hxe⟩ := hle y.property; ⟨⟨x, hx⟩, Subtype.ext hxe⟩⟩

/-- If `e₁` is surjective in `g ∘ₗ e₁ = e₂ ∘ₗ f`, then `LinearMap.rangeMapOfCompEq f g e₁ e₂ h` is
surjective (`LinearMap.map_range_eq_range_of_comp_eq`). -/
theorem surjective_rangeMapOfCompEq {f : M →ₗ[R] N} {g : M' →ₗ[R] N'} {e₁ : M →ₗ[R] M'}
    {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (he₁ : Function.Surjective e₁) :
    Function.Surjective (rangeMapOfCompEq f g e₁ e₂ h) := by
  rw [surjective_rangeMapOfCompEq_iff, map_range_eq_range_of_comp_eq f he₁ h]

/-- If `e₂` is injective, then `LinearMap.rangeMapOfCompEq f g e₁ e₂ h` is injective. -/
theorem injective_rangeMapOfCompEq_of_injective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f)
    (he₂ : Function.Injective e₂) :
    Function.Injective (rangeMapOfCompEq f g e₁ e₂ h) :=
  fun _ _ hxy ↦ Subtype.ext (he₂ (congrArg Subtype.val hxy))

/-- Inverting the horizontal `R`-linear equivalences `e₁` and `e₂` in a commuting square
`g ∘ₗ e₁ = e₂ ∘ₗ f` yields the inverse commuting square `f ∘ₗ e₁.symm = e₂.symm ∘ₗ g`. -/
theorem symm_comp_eq_of_comp_eq {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M ≃ₗ[R] M'} {e₂ : N ≃ₗ[R] N'} (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    f ∘ₗ e₁.symm.toLinearMap = e₂.symm.toLinearMap ∘ₗ g := by
  ext m'
  apply e₂.injective
  simpa using (DFunLike.congr_fun h (e₁.symm m')).symm

/-- Canonical `R`-linear equivalence `ker f ≃ₗ[R] ker g` induced on kernels by a commuting square
`g ∘ₗ e₁ = e₂ ∘ₗ f` whose horizontal maps `e₁` and `e₂` are `R`-linear equivalences. -/
def kerEquivOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) : ker f ≃ₗ[R] ker g :=
  LinearEquiv.ofLinearMap
    (kerMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h)
    (kerMapOfCompEq g f e₁.symm.toLinearMap e₂.symm.toLinearMap (symm_comp_eq_of_comp_eq h))
    (by ext x; simp)
    (by ext x; simp)

/-- Explicit `toLinearMap` formula for `LinearMap.kerEquivOfCompEq`. -/
theorem kerEquivOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (kerEquivOfCompEq f g e₁ e₂ h).toLinearMap =
      kerMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h :=
  rfl

/-- Evaluation of `LinearMap.kerEquivOfCompEq` in the ambient module `M'` agrees with `e₁`. -/
@[simp, grind =]
theorem coe_kerEquivOfCompEq_apply (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (x : ker f) :
    (kerEquivOfCompEq f g e₁ e₂ h x : M') = e₁ x :=
  rfl

/-- The inverse of `LinearMap.kerEquivOfCompEq` is induced by the inverted commuting square. -/
@[simp]
theorem kerEquivOfCompEq_symm (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (kerEquivOfCompEq f g e₁ e₂ h).symm =
      kerEquivOfCompEq g f e₁.symm e₂.symm (symm_comp_eq_of_comp_eq h) :=
  rfl

/-- Canonical `R`-linear equivalence `range f ≃ₗ[R] range g` induced on ranges by a commuting
square `g ∘ₗ e₁ = e₂ ∘ₗ f` whose horizontal maps `e₁` and `e₂` are `R`-linear equivalences. -/
def rangeEquivOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) : range f ≃ₗ[R] range g :=
  LinearEquiv.ofLinearMap
    (rangeMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h)
    (rangeMapOfCompEq g f e₁.symm.toLinearMap e₂.symm.toLinearMap (symm_comp_eq_of_comp_eq h))
    (by ext y; simp)
    (by ext y; simp)

/-- Explicit `toLinearMap` formula for `LinearMap.rangeEquivOfCompEq`. -/
theorem rangeEquivOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (rangeEquivOfCompEq f g e₁ e₂ h).toLinearMap =
      rangeMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h :=
  rfl

/-- Evaluation of `LinearMap.rangeEquivOfCompEq` in the ambient module `N'` agrees with `e₂`. -/
@[simp, grind =]
theorem coe_rangeEquivOfCompEq_apply (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (y : range f) :
    (rangeEquivOfCompEq f g e₁ e₂ h y : N') = e₂ y :=
  rfl

/-- The inverse of `LinearMap.rangeEquivOfCompEq` is induced by the inverted commuting square. -/
@[simp]
theorem rangeEquivOfCompEq_symm (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (rangeEquivOfCompEq f g e₁ e₂ h).symm =
      rangeEquivOfCompEq g f e₁.symm e₂.symm (symm_comp_eq_of_comp_eq h) :=
  rfl

end SquareSemiring

/-! ### Induced cokernel homomorphisms and ring-level injectivity/surjectivity criteria -/

section SquareRing

variable {R M N M' N' : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  [AddCommGroup M'] [Module R M'] [AddCommGroup N'] [Module R N']

/-- Over a ring, `LinearMap.kerMapOfCompEq f g e₁ e₂ h` is injective if and only if `ker f` and
`ker e₁` are disjoint submodules of `M`. -/
@[simp, grind =]
theorem injective_kerMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Injective (kerMapOfCompEq f g e₁ e₂ h) ↔ Disjoint (ker f) (ker e₁) := by
  rw [← ker_eq_bot, ker_kerMapOfCompEq_eq_bot_iff]

/-- Over a ring, `LinearMap.rangeMapOfCompEq f g e₁ e₂ h` is injective if and only if `range f`
and `ker e₂` are disjoint submodules of `N`. -/
@[simp, grind =]
theorem injective_rangeMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Injective (rangeMapOfCompEq f g e₁ e₂ h) ↔ Disjoint (range f) (ker e₂) := by
  rw [← ker_eq_bot, disjoint_iff_inf_le]
  refine ⟨fun hbot y ⟨hyf, hye⟩ ↦ ?_, fun hdisj ↦ eq_bot_iff.mpr fun y hy ↦
    Subtype.ext (hdisj ⟨y.property, by simpa [Subtype.ext_iff] using hy⟩)⟩
  have hy0 : (⟨y, hyf⟩ : range f) ∈ (⊥ : Submodule R (range f)) := by
    rw [← hbot, mem_ker, Subtype.ext_iff]
    exact hye
  simpa [Subtype.ext_iff] using hy0

/-- The canonical `R`-linear homomorphism `(N ⧸ range f) →ₗ[R] (N' ⧸ range g)` induced on
cokernels by a commuting square `g ∘ₗ e₁ = e₂ ∘ₗ f`, descending `e₂` via `Submodule.mapQ`. -/
def cokerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) : (N ⧸ range f) →ₗ[R] (N' ⧸ range g) :=
  (range f).mapQ (range g) e₂ (Submodule.map_le_iff_le_comap.mp (map_range_le_of_comp_eq h))

/-- Explicit `Submodule.mapQ` formula for `LinearMap.cokerMapOfCompEq`. -/
theorem cokerMapOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    cokerMapOfCompEq f g e₁ e₂ h =
      (range f).mapQ (range g) e₂
        (Submodule.map_le_iff_le_comap.mp (map_range_le_of_comp_eq h)) :=
  rfl

/-- Evaluation of `LinearMap.cokerMapOfCompEq` on a coset `Submodule.Quotient.mk y` yields
`Submodule.Quotient.mk (e₂ y)`. -/
@[simp, grind =]
theorem cokerMapOfCompEq_mk (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (y : N) :
    cokerMapOfCompEq f g e₁ e₂ h (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e₂ y) :=
  rfl

/-- `LinearMap.cokerMapOfCompEq` commutes with the canonical quotient projections `mkQ`. -/
@[simp]
theorem cokerMapOfCompEq_comp_mkQ (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    cokerMapOfCompEq f g e₁ e₂ h ∘ₗ (range f).mkQ = (range g).mkQ ∘ₗ e₂ :=
  rfl

/-- Functoriality of `LinearMap.cokerMapOfCompEq` on the identity commuting square. -/
@[simp]
theorem cokerMapOfCompEq_id (f : M →ₗ[R] N)
    (h : f ∘ₗ LinearMap.id = LinearMap.id ∘ₗ f := by simp) :
    cokerMapOfCompEq f f .id .id h = .id := by
  ext
  rfl

/-- Horizontal pasting functoriality of `LinearMap.cokerMapOfCompEq`. -/
theorem cokerMapOfCompEq_comp {M'' N'' : Type*} [AddCommGroup M''] [Module R M'']
    [AddCommGroup N''] [Module R N''] (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (k : M'' →ₗ[R] N'')
    (e₁ : M →ₗ[R] M') (e₂ : N →ₗ[R] N') (e₁' : M' →ₗ[R] M'') (e₂' : N' →ₗ[R] N'')
    (h : g ∘ₗ e₁ = e₂ ∘ₗ f) (h' : k ∘ₗ e₁' = e₂' ∘ₗ g)
    (h'' : k ∘ₗ (e₁' ∘ₗ e₁) = (e₂' ∘ₗ e₂) ∘ₗ f := comp_comp_eq_of_comp_eq h h') :
    cokerMapOfCompEq f k (e₁' ∘ₗ e₁) (e₂' ∘ₗ e₂) h'' =
      cokerMapOfCompEq g k e₁' e₂' h' ∘ₗ cokerMapOfCompEq f g e₁ e₂ h := by
  ext
  rfl

/-- The kernel of `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is
`((range g).comap e₂).map (range f).mkQ`. -/
theorem ker_cokerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    ker (cokerMapOfCompEq f g e₁ e₂ h) =
      ((range g).comap e₂).map (range f).mkQ :=
  Submodule.ker_mapQ _ _ _ _

/-- The range of `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is `(range e₂).map (range g).mkQ`. -/
theorem range_cokerMapOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    range (cokerMapOfCompEq f g e₁ e₂ h) = (range e₂).map (range g).mkQ :=
  Submodule.range_mapQ _ _ _ _

/-- `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is surjective if and only if `range g` and `range e₂`
are codisjoint in `N'` (`range g ⊔ range e₂ = ⊤`). -/
theorem surjective_cokerMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Surjective (cokerMapOfCompEq f g e₁ e₂ h) ↔ Codisjoint (range g) (range e₂) := by
  rw [← range_eq_top, range_cokerMapOfCompEq, codisjoint_iff]
  constructor
  · intro htop
    rw [eq_top_iff]
    intro z _
    have hz : Submodule.Quotient.mk (p := range g) z ∈ (range e₂).map (range g).mkQ :=
      htop ▸ trivial
    obtain ⟨w, hw, hwz⟩ := Submodule.mem_map.mp hz
    have hsub : z - w ∈ range g := (Submodule.Quotient.eq (range g)).mp hwz.symm
    exact sub_add_cancel z w ▸ add_mem (Submodule.mem_sup_left hsub) (Submodule.mem_sup_right hw)
  · intro hsup
    rw [eq_top_iff]
    rintro ⟨z⟩ _
    obtain ⟨u, hu, v, hv, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ trivial : z ∈ range g ⊔ range e₂)
    refine ⟨v, hv, ?_⟩
    change Submodule.Quotient.mk v = Submodule.Quotient.mk (u + v)
    rw [Submodule.Quotient.mk_add, (Submodule.Quotient.mk_eq_zero _).mpr hu, zero_add]

/-- If `e₂` is surjective, then `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is surjective. -/
theorem surjective_cokerMapOfCompEq_of_surjective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f)
    (he₂ : Function.Surjective e₂) :
    Function.Surjective (cokerMapOfCompEq f g e₁ e₂ h) := by
  rw [surjective_cokerMapOfCompEq_iff, codisjoint_iff, range_eq_top.mpr he₂, sup_top_eq]

/-- `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is injective if and only if
`Submodule.comap e₂ (range g) ≤ range f`. -/
theorem injective_cokerMapOfCompEq_iff (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M →ₗ[R] M')
    (e₂ : N →ₗ[R] N') (h : g ∘ₗ e₁ = e₂ ∘ₗ f) :
    Function.Injective (cokerMapOfCompEq f g e₁ e₂ h) ↔ Submodule.comap e₂ (range g) ≤ range f := by
  rw [← ker_eq_bot, ker_cokerMapOfCompEq, eq_bot_iff, Submodule.map_le_iff_le_comap,
    Submodule.comap_bot, Submodule.ker_mkQ]

/-- When `e₁` is surjective, `LinearMap.cokerMapOfCompEq f g e₁ e₂ h` is injective if and only if
`ker e₂ ≤ range f`. -/
theorem injective_cokerMapOfCompEq_iff_of_surjective {f : M →ₗ[R] N} {g : M' →ₗ[R] N'}
    {e₁ : M →ₗ[R] M'} {e₂ : N →ₗ[R] N'} (h : g ∘ₗ e₁ = e₂ ∘ₗ f)
    (he₁ : Function.Surjective e₁) :
    Function.Injective (cokerMapOfCompEq f g e₁ e₂ h) ↔ ker e₂ ≤ range f := by
  rw [injective_cokerMapOfCompEq_iff]
  refine ⟨fun hle y hy ↦ hle (by simp [mem_ker.mp hy]), fun hle y hy ↦ ?_⟩
  rw [Submodule.mem_comap, ← map_range_eq_range_of_comp_eq f he₁ h] at hy
  obtain ⟨z, hz, hzy⟩ := Submodule.mem_map.mp hy
  have hsub : y - z ∈ ker e₂ := by rw [mem_ker, map_sub, hzy, sub_self]
  exact sub_add_cancel y z ▸ add_mem (hle hsub) hz

/-- Canonical `R`-linear equivalence `(N ⧸ range f) ≃ₗ[R] (N' ⧸ range g)` induced on cokernels by
a commuting square `g ∘ₗ e₁ = e₂ ∘ₗ f` whose horizontal maps `e₁` and `e₂` are `R`-linear
equivalences. -/
def cokerEquivOfCompEq (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M') (e₂ : N ≃ₗ[R] N')
    (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) : (N ⧸ range f) ≃ₗ[R] (N' ⧸ range g) :=
  LinearEquiv.ofLinearMap
    (cokerMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h)
    (cokerMapOfCompEq g f e₁.symm.toLinearMap e₂.symm.toLinearMap (symm_comp_eq_of_comp_eq h))
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y' ↦ by simp)
    (LinearMap.ext fun q ↦ Submodule.Quotient.induction_on _ q fun y ↦ by simp)

/-- Explicit `toLinearMap` formula for `LinearMap.cokerEquivOfCompEq`. -/
theorem cokerEquivOfCompEq_def (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (cokerEquivOfCompEq f g e₁ e₂ h).toLinearMap =
      cokerMapOfCompEq f g e₁.toLinearMap e₂.toLinearMap h :=
  rfl

/-- Evaluation of `LinearMap.cokerEquivOfCompEq` on a coset `Submodule.Quotient.mk y` yields
`Submodule.Quotient.mk (e₂ y)`. -/
@[simp, grind =]
theorem cokerEquivOfCompEq_mk (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) (y : N) :
    cokerEquivOfCompEq f g e₁ e₂ h (Submodule.Quotient.mk y) = Submodule.Quotient.mk (e₂ y) :=
  rfl

/-- The inverse of `LinearMap.cokerEquivOfCompEq` is induced by the inverted commuting square. -/
@[simp]
theorem cokerEquivOfCompEq_symm (f : M →ₗ[R] N) (g : M' →ₗ[R] N') (e₁ : M ≃ₗ[R] M')
    (e₂ : N ≃ₗ[R] N') (h : g ∘ₗ e₁.toLinearMap = e₂.toLinearMap ∘ₗ f) :
    (cokerEquivOfCompEq f g e₁ e₂ h).symm =
      cokerEquivOfCompEq g f e₁.symm e₂.symm (symm_comp_eq_of_comp_eq h) :=
  rfl

end SquareRing

/-! ### Intertwining linear maps and intertwiner submodules -/

section IntertwiningSemiring

variable {R M N P : Type*} [Semiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N] [AddCommMonoid P] [Module R P]

/-- An `R`-linear map `f : M →ₗ[R] N` intertwines the endomorphisms `dM : M →ₗ[R] M` and
`dN : N →ₗ[R] N` when `dN ∘ₗ f = f ∘ₗ dM`. -/
def IsIntertwining (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (f : M →ₗ[R] N) : Prop :=
  dN ∘ₗ f = f ∘ₗ dM

/-- Unfolding equivalence for `LinearMap.IsIntertwining`. -/
theorem isIntertwining_def (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (f : M →ₗ[R] N) :
    IsIntertwining dM dN f ↔ dN ∘ₗ f = f ∘ₗ dM :=
  Iff.rfl

/-- Equational characterization of `LinearMap.IsIntertwining` for implicit linear maps. -/
@[simp low, grind =]
theorem isIntertwining_iff {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N} :
    IsIntertwining dM dN f ↔ dN ∘ₗ f = f ∘ₗ dM :=
  Iff.rfl

/-- Pointwise characterization of `LinearMap.IsIntertwining`. -/
theorem isIntertwining_iff_forall (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) (f : M →ₗ[R] N) :
    IsIntertwining dM dN f ↔ ∀ m, dN (f m) = f (dM m) :=
  LinearMap.ext_iff

/-- Pointwise evaluation of an intertwining linear map. -/
theorem IsIntertwining.apply {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (m : M) : dN (f m) = f (dM m) :=
  DFunLike.congr_fun hf m

/-- The zero map intertwines any pair of endomorphisms `dM` and `dN`. -/
@[simp]
theorem isIntertwining_zero (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    IsIntertwining dM dN (0 : M →ₗ[R] N) := by
  simp [IsIntertwining]

/-- The identity map intertwines any endomorphism `dM` with itself. -/
@[simp]
theorem isIntertwining_id (dM : M →ₗ[R] M) :
    IsIntertwining dM dM (.id : M →ₗ[R] M) := by
  simp [IsIntertwining]

/-- Every endomorphism `dM` intertwines itself with itself (`dM ∘ₗ dM = dM ∘ₗ dM`). -/
theorem isIntertwining_self (dM : M →ₗ[R] M) : IsIntertwining dM dM dM :=
  rfl

/-- Sums of intertwining linear maps are intertwining. -/
theorem IsIntertwining.add {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f g : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (hg : IsIntertwining dM dN g) :
    IsIntertwining dM dN (f + g) := by
  rw [isIntertwining_def, comp_add, add_comp, hf, hg]

/-- Composites of intertwining linear maps are intertwining (`LinearMap.comp_comm_comp`). -/
theorem IsIntertwining.comp {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {dP : P →ₗ[R] P}
    {f : M →ₗ[R] N} {g : N →ₗ[R] P}
    (hg : IsIntertwining dN dP g) (hf : IsIntertwining dM dN f) :
    IsIntertwining dM dP (g ∘ₗ f) :=
  comp_comm_comp hg hf

/-- The inverse of an intertwining linear equivalence intertwines in the reverse direction. -/
theorem IsIntertwining.symm {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {e : M ≃ₗ[R] N}
    (he : IsIntertwining dM dN e.toLinearMap) :
    IsIntertwining dN dM e.symm.toLinearMap := by
  ext n
  apply e.injective
  simpa using (he.apply (e.symm n)).symm

/-- A linear equivalence `e` intertwines `dM` with `dN` if and only if `e.symm` intertwines `dN`
with `dM`. -/
@[simp, grind =]
theorem isIntertwining_symm_iff {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} (e : M ≃ₗ[R] N) :
    IsIntertwining dN dM e.symm.toLinearMap ↔ IsIntertwining dM dN e.toLinearMap :=
  ⟨fun h ↦ h.symm, fun h ↦ h.symm⟩

/-- An intertwining map between `dM` and `dN` intertwines all powers `dM ^ k` and `dN ^ k`. -/
theorem IsIntertwining.pow {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (k : ℕ) :
    IsIntertwining (dM ^ k) (dN ^ k) f := by
  induction k with
  | zero =>
    change (.id : N →ₗ[R] N) ∘ₗ f = f ∘ₗ (.id : M →ₗ[R] M)
    simp
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change ((dN ^ k) ∘ₗ dN) ∘ₗ f = f ∘ₗ ((dM ^ k) ∘ₗ dM)
    rw [comp_assoc, hf, ← comp_assoc, ih, comp_assoc]

/-- If `f` intertwines `dM` with `dN`, then `dM` stabilizes `ker f`. -/
theorem IsIntertwining.map_ker_le {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : (ker f).map dM ≤ ker f :=
  map_ker_le_of_comp_eq (Eq.symm hf)

/-- If `f` intertwines `dM` with `dN`, then `dN` stabilizes `range f`. -/
theorem IsIntertwining.map_range_le {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : (range f).map dN ≤ range f :=
  map_range_le_of_comp_eq (Eq.symm hf)

/-- The endomorphism induced on `ker f` by `dM` when `f` intertwines `dM` with `dN`. -/
def IsIntertwining.kerEndo {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : ker f →ₗ[R] ker f :=
  kerMapOfCompEq f f dM dN (Eq.symm hf)

/-- Explicit formula for `LinearMap.IsIntertwining.kerEndo`. -/
theorem IsIntertwining.kerEndo_def {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : hf.kerEndo = kerMapOfCompEq f f dM dN (Eq.symm hf) :=
  rfl

/-- Evaluation of `LinearMap.IsIntertwining.kerEndo` in the ambient module `M` agrees with `dM`. -/
@[simp, grind =]
theorem IsIntertwining.coe_kerEndo_apply {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (x : ker f) : (hf.kerEndo x : M) = dM x :=
  rfl

/-- The endomorphism induced on `range f` by `dN` when `f` intertwines `dM` with `dN`. -/
def IsIntertwining.rangeEndo {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : range f →ₗ[R] range f :=
  rangeMapOfCompEq f f dM dN (Eq.symm hf)

/-- Explicit formula for `LinearMap.IsIntertwining.rangeEndo`. -/
theorem IsIntertwining.rangeEndo_def {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : hf.rangeEndo = rangeMapOfCompEq f f dM dN (Eq.symm hf) :=
  rfl

/-- Evaluation of `LinearMap.IsIntertwining.rangeEndo` in the ambient module `N` agrees with
`dN`. -/
@[simp, grind =]
theorem IsIntertwining.coe_rangeEndo_apply {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (y : range f) : (hf.rangeEndo y : N) = dN y :=
  rfl

/-- Over any nontrivial semiring `R`, the first-coordinate projection `(a, b) ↦ (a, 0)` on `R × R`
admits a nontrivial intertwining endomorphism distinct from both `0` and `id`. -/
theorem exists_isIntertwining_prod_ne_zero_ne_id [Nontrivial R] :
    ∃ d f : (R × R) →ₗ[R] (R × R), f ≠ 0 ∧ f ≠ .id ∧ IsIntertwining d d f := by
  let d : (R × R) →ₗ[R] (R × R) := inl R R R ∘ₗ fst R R R
  refine ⟨d, d, fun h0 ↦ ?_, fun hid ↦ ?_, isIntertwining_self d⟩
  · exact one_ne_zero (congrArg Prod.fst (show d (1, 0) = 0 by rw [h0]; rfl))
  · exact zero_ne_one (congrArg Prod.snd (show d (0, 1) = (0, 1) by rw [hid]; rfl))

/-- Over any nontrivial semiring `R`, coordinate swap `(a, b) ↦ (b, a)` on `R × R` fails to
intertwine `(a, b) ↦ (a, 0)` with itself. -/
theorem exists_not_isIntertwining_prod [Nontrivial R] :
    ∃ d g : (R × R) →ₗ[R] (R × R), ¬ IsIntertwining d d g :=
  ⟨inl R R R ∘ₗ fst R R R, (LinearEquiv.prodComm R R R).toLinearMap,
    fun hg ↦ one_ne_zero (congrArg Prod.fst (hg.apply (0, 1)))⟩

end IntertwiningSemiring

section IntertwiningRing

variable {R M N : Type*} [Ring R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Negation preserves `LinearMap.IsIntertwining`. -/
theorem IsIntertwining.neg {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : IsIntertwining dM dN (-f) := by
  rw [isIntertwining_def, comp_neg, neg_comp, hf]

/-- Negating a linear map preserves and reflects `LinearMap.IsIntertwining`. -/
@[simp, grind =]
theorem isIntertwining_neg_iff {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N} :
    IsIntertwining dM dN (-f) ↔ IsIntertwining dM dN f :=
  ⟨fun h ↦ neg_neg f ▸ h.neg, fun h ↦ h.neg⟩

/-- Subtraction preserves `LinearMap.IsIntertwining`. -/
theorem IsIntertwining.sub {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f g : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (hg : IsIntertwining dM dN g) :
    IsIntertwining dM dN (f - g) :=
  sub_eq_add_neg f g ▸ hf.add hg.neg

/-- Over a ring, an intertwining map `f` induces a canonical endomorphism on `N ⧸ range f`. -/
def IsIntertwining.cokerEndo {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : (N ⧸ range f) →ₗ[R] (N ⧸ range f) :=
  cokerMapOfCompEq f f dM dN (Eq.symm hf)

/-- Explicit formula for `LinearMap.IsIntertwining.cokerEndo`. -/
theorem IsIntertwining.cokerEndo_def {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) : hf.cokerEndo = cokerMapOfCompEq f f dM dN (Eq.symm hf) :=
  rfl

/-- Evaluation of `LinearMap.IsIntertwining.cokerEndo` on a coset `Submodule.Quotient.mk y` yields
`Submodule.Quotient.mk (dN y)`. -/
@[simp, grind =]
theorem IsIntertwining.cokerEndo_mk {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (y : N) :
    hf.cokerEndo (Submodule.Quotient.mk y) = Submodule.Quotient.mk (dN y) :=
  rfl

end IntertwiningRing

section IntertwiningCommSemiring

variable {R M N : Type*} [CommSemiring R]
  [AddCommMonoid M] [Module R M] [AddCommMonoid N] [Module R N]

/-- Scalar multiplication over a commutative semiring preserves `LinearMap.IsIntertwining`. -/
theorem IsIntertwining.smul {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (c : R) : IsIntertwining dM dN (c • f) := by
  ext m
  simp [hf.apply m]

variable (R) in
/-- Over a commutative semiring `R`, the `R`-linear maps `M →ₗ[R] N` intertwining `dM` with `dN`
form an `R`-submodule of `M →ₗ[R] N`. -/
def intertwinerSubmodule (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) : Submodule R (M →ₗ[R] N) where
  carrier := {f | IsIntertwining dM dN f}
  zero_mem' := isIntertwining_zero dM dN
  add_mem' hf hg := hf.add hg
  smul_mem' c _ hf := hf.smul c

/-- Carrier characterization of `LinearMap.intertwinerSubmodule`. -/
theorem intertwinerSubmodule_def (dM : M →ₗ[R] M) (dN : N →ₗ[R] N) :
    (intertwinerSubmodule R dM dN : Set (M →ₗ[R] N)) = {f | IsIntertwining dM dN f} :=
  rfl

/-- Membership in `LinearMap.intertwinerSubmodule R dM dN` is equivalent to
`LinearMap.IsIntertwining dM dN`. -/
@[simp, grind =]
theorem mem_intertwinerSubmodule_iff {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N} :
    f ∈ intertwinerSubmodule R dM dN ↔ IsIntertwining dM dN f :=
  Iff.rfl

/-- An intertwining map between `dM` and `dN` over a commutative semiring `R` intertwines
`Polynomial.aeval dM p` and `Polynomial.aeval dN p` for every polynomial `p : Polynomial R`. -/
theorem IsIntertwining.aeval {dM : M →ₗ[R] M} {dN : N →ₗ[R] N} {f : M →ₗ[R] N}
    (hf : IsIntertwining dM dN f) (p : Polynomial R) :
    IsIntertwining (Polynomial.aeval dM p) (Polynomial.aeval dN p) f := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [map_add, map_add, isIntertwining_def, add_comp, comp_add, hp, hq]
  | monomial k c =>
    rw [Polynomial.aeval_monomial, Polynomial.aeval_monomial]
    ext m
    simpa [mul_apply_eq_comp, Module.algebraMap_end_apply] using
      congrArg (c • ·) ((hf.pow k).apply m)

/-- Over any nontrivial commutative semiring `R`, `R × R` carries an endomorphism whose
`intertwinerSubmodule` is strictly between `⊥` and `⊤`. -/
theorem intertwinerSubmodule_prod_ne_bot_and_ne_top [Nontrivial R] :
    ∃ d : (R × R) →ₗ[R] (R × R),
      intertwinerSubmodule R d d ≠ ⊥ ∧ intertwinerSubmodule R d d ≠ ⊤ := by
  let d : (R × R) →ₗ[R] (R × R) := inl R R R ∘ₗ fst R R R
  refine ⟨d, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · have hd : d = 0 := (Submodule.mem_bot R).mp (hbot ▸ isIntertwining_self d)
    exact one_ne_zero (congrArg Prod.fst (show d (1, 0) = 0 by rw [hd]; rfl))
  · let g : (R × R) →ₗ[R] (R × R) := (LinearEquiv.prodComm R R R).toLinearMap
    have hg : IsIntertwining d d g := mem_intertwinerSubmodule_iff.mp (htop ▸ trivial)
    exact one_ne_zero (congrArg Prod.fst (hg.apply (0, 1)))

/-! ### Postcomposition split sections (`llcomp`) -/

/-- Dual to `LinearMap.lcomp_comp_lcomp_eq_id`: if `p : F →ₗ[R] M` is a linear retraction of
`i : M →ₗ[R] F` (`p ∘ₗ i = .id`), then postcomposition with `p` is a linear retraction of
postcomposition with `i`. -/
theorem llcomp_comp_llcomp_eq_id {F : Type*} [AddCommMonoid F] [Module R F]
    {i : M →ₗ[R] F} {p : F →ₗ[R] M} (hpi : p ∘ₗ i = .id) :
    (llcomp R N F M p : (N →ₗ[R] F) →ₗ[R] (N →ₗ[R] M)) ∘ₗ
      (llcomp R N M F i : (N →ₗ[R] M) →ₗ[R] (N →ₗ[R] F)) = .id := by
  ext g n
  simpa [llcomp_apply', ← comp_assoc] using DFunLike.congr_fun (congrArg (· ∘ₗ g) hpi) n

/-- If `p ∘ₗ i = .id`, postcomposition with the section `i` on `N →ₗ[R] M` is injective. -/
theorem injective_llcomp_of_comp_eq_id {F : Type*} [AddCommMonoid F] [Module R F]
    {i : M →ₗ[R] F} {p : F →ₗ[R] M} (hpi : p ∘ₗ i = .id) :
    Function.Injective (llcomp R N M F i : (N →ₗ[R] M) →ₗ[R] (N →ₗ[R] F)) :=
  Function.HasLeftInverse.injective ⟨llcomp R N F M p, fun g ↦
    DFunLike.congr_fun (llcomp_comp_llcomp_eq_id (N := N) hpi) g⟩

/-- If `p ∘ₗ i = .id`, postcomposition with the retraction `p` on `N →ₗ[R] F` is surjective. -/
theorem surjective_llcomp_of_comp_eq_id {F : Type*} [AddCommMonoid F] [Module R F]
    {i : M →ₗ[R] F} {p : F →ₗ[R] M} (hpi : p ∘ₗ i = .id) :
    Function.Surjective (llcomp R N F M p : (N →ₗ[R] F) →ₗ[R] (N →ₗ[R] M)) :=
  Function.RightInverse.surjective fun g ↦
    DFunLike.congr_fun (llcomp_comp_llcomp_eq_id (N := N) hpi) g

end IntertwiningCommSemiring

/-! ### Pointwise agreement of semilinear maps on generated submodules -/

section EqOn

universe u₁ u₂ u₃ u₄ u₅

variable {R : Type u₁} {R₂ : Type u₂} {M : Type u₃} {M₂ : Type u₄} {F : Type u₅}
  [Semiring R] [Semiring R₂] [AddCommMonoid M] [AddCommMonoid M₂]
  [Module R M] [Module R₂ M₂] {σ : R →+* R₂} [FunLike F M M₂] [SemilinearMapClass F σ M M₂]

include σ in
/-- Extending `LinearMap.eqOn_sup_span_singleton_iff`: two semilinear maps agree on
`W ⊔ Submodule.span R s` if and only if they agree on `W` and on `s`. -/
theorem eqOn_sup_span_iff {f g : F} {W : Submodule R M} {s : Set M} :
    Set.EqOn f g ↑(W ⊔ Submodule.span R s) ↔ Set.EqOn f g W ∧ Set.EqOn f g s := by
  rw [← LinearMap.coe_ofClass (f := f), ← LinearMap.coe_ofClass (f := g),
    ← LinearMap.le_eqLocus, ← LinearMap.le_eqLocus, sup_le_iff, Submodule.span_le]
  rfl

include σ in
/-- Two semilinear maps agree on `⨆ i, W i` if and only if they agree on every `W i`. -/
theorem eqOn_iSup_iff_commuting_square {ι : Sort*} {f g : F} {W : ι → Submodule R M} :
    Set.EqOn f g ↑(⨆ i, W i) ↔ ∀ i, Set.EqOn f g (W i) := by
  rw [← LinearMap.coe_ofClass (f := f), ← LinearMap.coe_ofClass (f := g),
    ← LinearMap.le_eqLocus, iSup_le_iff]
  simp_rw [LinearMap.le_eqLocus]

include σ in
/-- Two semilinear maps agree on `Submodule.span R (insert x s)` if and only if they agree at `x`
and on `Submodule.span R s`. -/
theorem eqOn_span_insert_iff {f g : F} {x : M} {s : Set M} :
    Set.EqOn f g ↑(Submodule.span R (insert x s)) ↔
      f x = g x ∧ Set.EqOn f g ↑(Submodule.span R s) := by
  rw [Submodule.span_insert, sup_comm, eqOn_sup_span_singleton_iff, and_comm]

include σ in
/-- If `W ⊔ Submodule.span R s = ⊤`, two semilinear maps agreeing on `W` and on `s` are equal. -/
theorem ext_of_eqOn_of_sup_span_eq_top {f g : F} {W : Submodule R M} {s : Set M}
    (htop : W ⊔ Submodule.span R s = ⊤) (hW : Set.EqOn f g W) (hs : Set.EqOn f g s) :
    f = g := by
  have hall : Set.EqOn f g ↑(W ⊔ Submodule.span R s) := eqOn_sup_span_iff.mpr ⟨hW, hs⟩
  rw [htop, Submodule.top_coe] at hall
  exact DFunLike.ext f g fun x ↦ hall trivial

include σ in
/-- When `W ⊔ Submodule.span R s = ⊤`, two semilinear maps `f` and `g` are equal if and only if
they agree pointwise on `W` and on `s`. -/
theorem eq_iff_eqOn_of_sup_span_eq_top {f g : F} {W : Submodule R M} {s : Set M}
    (htop : W ⊔ Submodule.span R s = ⊤) :
    f = g ↔ Set.EqOn f g W ∧ Set.EqOn f g s :=
  ⟨fun h ↦ h ▸ ⟨Set.eqOn_refl f W, Set.eqOn_refl f s⟩,
    fun ⟨hW, hs⟩ ↦ ext_of_eqOn_of_sup_span_eq_top htop hW hs⟩

end EqOn

end LinearMap
