/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.LinearPMap

/-!
# Range and Maximal Composition of Partial Linear Maps

This module develops the range submodule, constructive maximal partial composition, and identity
partial endomorphism for partially defined (semi)linear maps (`LinearPMap`).

Unlike `LinearPMap.comp`, which requires every image of `f` to lie in `g.domain`, an unbounded
operator composition `g ∘ f` in operator theory is defined on the maximal domain
`{x ∈ f.domain | f x ∈ g.domain}`. We construct this maximal composition `PaperLib.LinearPMap.pcomp`
constructively (without `Classical.choice`) along any `[RingHomCompTriple σ τ ρ]`, relate it to
`LinearPMap.comp` when the range condition holds, and establish associativity, identity laws for
`PaperLib.LinearPMap.id`, behavior on `0` and `⊥`, extension monotonicity, kernel preimage formulas,
and relational graph composition. We deliberately expose `PaperLib.LinearPMap.id` rather than a
`Monoid` instance on `E →ₗ.[R] E` so that downstream endomorphism power constructions avoid `Pow`
diamonds.

## Main definitions

* `PaperLib.LinearPMap.range`: the range submodule `LinearMap.range f.toFun` of `f : E →ₛₗ.[σ] F`
  for surjective `σ`.
* `PaperLib.LinearPMap.pcomp`: constructive maximal partial composition `pcomp g f : E →ₛₗ.[ρ] G`
  on `Submodule.map f.domain.subtype (g.domain.comap f.toFun)`.
* `PaperLib.LinearPMap.id`: the identity partial endomorphism `(LinearMap.id : E →ₗ[R] E).toPMap ⊤`.

## Main results

* `PaperLib.LinearPMap.mem_range`, `PaperLib.LinearPMap.range_mono`,
  `PaperLib.LinearPMap.toPMap_range`, `PaperLib.LinearPMap.graph_map_snd_eq_range'`,
  `PaperLib.LinearPMap.inverse_domain_eq_range`, `PaperLib.LinearPMap.inverse_range_eq_domain`:
  membership, monotonicity, restriction, graph projection, and inverse laws for `range`.
* `PaperLib.LinearPMap.mem_pcomp_domain`, `PaperLib.LinearPMap.pcomp_apply`,
  `PaperLib.LinearPMap.pcomp_apply_mk`, `PaperLib.LinearPMap.pcomp_eq_comp`,
  `PaperLib.LinearPMap.pcomp_assoc`: domain, evaluation, compatibility, and associativity laws for
  maximal partial composition.
* `PaperLib.LinearPMap.id_domain`, `PaperLib.LinearPMap.id_apply`, `PaperLib.LinearPMap.id_graph`,
  `PaperLib.LinearPMap.id_ker`, `PaperLib.LinearPMap.id_range`, `PaperLib.LinearPMap.id_pcomp`,
  `PaperLib.LinearPMap.pcomp_id`: properties and identity laws of `PaperLib.LinearPMap.id`.
* `PaperLib.LinearPMap.pcomp_zero`, `PaperLib.LinearPMap.zero_pcomp`,
  `PaperLib.LinearPMap.pcomp_bot`, `PaperLib.LinearPMap.bot_pcomp`,
  `PaperLib.LinearPMap.pcomp_mono`, `PaperLib.LinearPMap.mem_ker_pcomp`,
  `PaperLib.LinearPMap.ker_le_ker_pcomp`, `PaperLib.LinearPMap.mem_graph_pcomp`: boundary, order,
  kernel, and graph laws for maximal partial composition.
* `PaperLib.LinearPMap.exists_pcomp_domain_lt_and_zero_pcomp_ne`: non-vacuity witness on `ℤ × ℤ`
  over `ℤ` exhibiting strict domain shrinkage `⊥ < (pcomp g f).domain < f.domain` and failure of
  left annihilation `pcomp (0 : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ)) f ≠ 0`.

## References

* [J. Weidmann, *Linear operators in Hilbert spaces*][weidmann_linear] (1980), Graduate Texts in
  Mathematics 68, Springer, DOI 10.1007/978-1-4612-6027-1.
* T. Kato, *Perturbation Theory for Linear Operators* (1995), Springer,
  DOI 10.1007/978-3-642-66282-9.
* K. Schmüdgen, *Unbounded Self-adjoint Operators on Hilbert Space* (2012), Graduate Texts in
  Mathematics 265, Springer, DOI 10.1007/978-94-007-4753-1.
* [S. Lang, *Algebra*][serge_lang_algebra] (2002), Springer, DOI 10.1007/978-1-4613-0041-0.

## Tags

partial linear map, range, maximal composition, unbounded operator
-/

public section

open _root_.LinearPMap (mem_ker_iff mem_graph_iff zero_domain)

namespace PaperLib.LinearPMap

section Range

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S} [RingHomSurjective σ]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- The range of a partially defined `σ`-semilinear map `f : E →ₛₗ.[σ] F` as an `S`-submodule
of `F`, defined as `LinearMap.range f.toFun`. -/
def range (f : E →ₛₗ.[σ] F) : Submodule S F :=
  LinearMap.range f.toFun

/-- Definitional unfolding of `PaperLib.LinearPMap.range` as `LinearMap.range f.toFun`. -/
theorem range_def (f : E →ₛₗ.[σ] F) : range f = LinearMap.range f.toFun :=
  (rfl)

/-- An element `y : F` belongs to `range f` if and only if `f x = y` for some `x : f.domain`. -/
@[simp, grind =]
theorem mem_range {f : E →ₛₗ.[σ] F} {y : F} :
    y ∈ range f ↔ ∃ x : f.domain, f x = y :=
  LinearMap.mem_range

/-- Unbundled carrier-level membership criterion for `range f`: `y ∈ range f` if and only if there
exists `x ∈ f.domain` sent by `f` to `y`. -/
theorem mem_range_iff_exists_mem {f : E →ₛₗ.[σ] F} {y : F} :
    y ∈ range f ↔ ∃ x : E, ∃ hx : x ∈ f.domain, f ⟨x, hx⟩ = y :=
  Subtype.exists

/-- Every value `f x` (`x : f.domain`) belongs to `range f`. -/
theorem apply_mem_range (f : E →ₛₗ.[σ] F) (x : f.domain) : f x ∈ range f :=
  mem_range.mpr ⟨x, rfl⟩

/-- The zero partial linear map (defined on `⊤`) has trivial range `⊥`. -/
@[simp]
theorem range_zero : range (0 : E →ₛₗ.[σ] F) = ⊥ := by
  ext y
  simp [eq_comm]

/-- The bottom partial linear map (defined on `⊥`) has trivial range `⊥`. -/
@[simp]
theorem range_bot : range (⊥ : E →ₛₗ.[σ] F) = ⊥ :=
  LinearMap.range_zero

/-- Negating a partial linear map preserves its range submodule. -/
@[simp]
theorem range_neg (f : E →ₛₗ.[σ] F) : range (-f) = range f := by
  ext y
  simp only [mem_range, _root_.LinearPMap.neg_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ ⟨-x, by rw [_root_.LinearPMap.map_neg, hx]⟩,
    fun ⟨x, hx⟩ ↦ ⟨-x, by rw [_root_.LinearPMap.map_neg, neg_neg, hx]⟩⟩

/-- Extension monotonicity of the range: if `f ≤ g`, then `range f ≤ range g`. -/
theorem range_mono {f g : E →ₛₗ.[σ] F} (h : f ≤ g) : range f ≤ range g := by
  rintro _ ⟨x, rfl⟩
  exact mem_range.mpr ⟨Submodule.inclusion h.1 x, (f.apply_comp_inclusion h x).symm⟩

/-- Restricting an everywhere-defined `σ`-semilinear map `f : E →ₛₗ[σ] F` to a submodule `p`
produces a partial linear map whose range is `p.map f`. -/
@[simp]
theorem toPMap_range (f : E →ₛₗ[σ] F) (p : Submodule R E) :
    range (f.toPMap p) = p.map f := by
  ext y
  simp [Subtype.exists]

end Range

section RangeLinear

variable {R E F : Type*} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F]

/-- Projecting the graph of an `R`-linear partial map `f : E →ₗ.[R] F` onto the second factor
recovers `range f`. -/
theorem graph_map_snd_eq_range' (f : E →ₗ.[R] F) :
    f.graph.map (LinearMap.snd R E F) = range f :=
  f.graph_map_snd_eq_range

/-- The domain of `f.inverse` for an `R`-linear partial map `f : E →ₗ.[R] F` equals `range f`. -/
theorem inverse_domain_eq_range (f : E →ₗ.[R] F) :
    f.inverse.domain = range f :=
  f.inverse_domain

/-- For an injective `R`-linear partial map (`f.ker = ⊥`), the range of its partial inverse
`f.inverse` equals `f.domain`. -/
theorem inverse_range_eq_domain {f : E →ₗ.[R] F} (hf : f.ker = ⊥) :
    range f.inverse = f.domain :=
  f.inverse_range hf

end RangeLinear

section PComp

variable {R S T : Type*} [Ring R] [Ring S] [Ring T]
  {σ : R →+* S} {τ : S →+* T} {ρ : R →+* T} [RingHomCompTriple σ τ ρ]
  {E F G : Type*} [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]
  [AddCommGroup G] [Module T G]

/-- Constructive maximal partial composition `pcomp g f : E →ₛₗ.[ρ] G` of `f : E →ₛₗ.[σ] F` and
`g : F →ₛₗ.[τ] G` along `[RingHomCompTriple σ τ ρ]`, defined on `{x ∈ f.domain | f x ∈ g.domain}`
with action `x ↦ g (f x)`. -/
def pcomp (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) : E →ₛₗ.[ρ] G where
  domain := Submodule.map f.domain.subtype (g.domain.comap f.toFun)
  toFun :=
    g.toFun.comp <|
      (f.toFun.comp
        (Submodule.inclusion fun _ hx ↦
          let ⟨y, _, hyx⟩ := Submodule.mem_map.mp hx
          hyx ▸ y.property)).codRestrict
        g.domain fun x ↦
          let ⟨_, hy, hyx⟩ := Submodule.mem_map.mp x.property
          Eq.ndrec (motive := fun z ↦ f.toFun z ∈ g.domain)
            (Submodule.mem_comap.mp hy) (Subtype.ext hyx)

/-- Definitional unfolding of `PaperLib.LinearPMap.pcomp`. -/
theorem pcomp_def (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) :
    pcomp g f =
      { domain := Submodule.map f.domain.subtype (g.domain.comap f.toFun)
        toFun :=
          g.toFun.comp <|
            (f.toFun.comp
              (Submodule.inclusion fun _ hx ↦
                let ⟨y, _, hyx⟩ := Submodule.mem_map.mp hx
                hyx ▸ y.property)).codRestrict
              g.domain fun x ↦
                let ⟨_, hy, hyx⟩ := Submodule.mem_map.mp x.property
                Eq.ndrec (motive := fun z ↦ f.toFun z ∈ g.domain)
                  (Submodule.mem_comap.mp hy) (Subtype.ext hyx) } :=
  (rfl)

/-- The domain of `pcomp g f` is the image in `E` of `g.domain.comap f.toFun` under the subtype
inclusion of `f.domain`. -/
theorem pcomp_domain (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) :
    (pcomp g f).domain = Submodule.map f.domain.subtype (g.domain.comap f.toFun) :=
  (rfl)

/-- The domain of the maximal partial composition `pcomp g f` is contained in `f.domain`. -/
theorem pcomp_domain_le (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) :
    (pcomp g f).domain ≤ f.domain := by
  rintro _ ⟨y, -, rfl⟩
  exact y.property

/-- A vector `x : E` lies in `(pcomp g f).domain` if and only if `x ∈ f.domain` and its image under
`f` lies in `g.domain`. -/
@[simp, grind =]
theorem mem_pcomp_domain {g : F →ₛₗ.[τ] G} {f : E →ₛₗ.[σ] F} {x : E} :
    x ∈ (pcomp g f).domain ↔ ∃ hx : x ∈ f.domain, f ⟨x, hx⟩ ∈ g.domain := by
  rw [pcomp_domain]
  exact ⟨fun ⟨y, hy, hyx⟩ ↦ ⟨hyx ▸ y.property, by obtain rfl := hyx; exact hy⟩,
    fun ⟨hx, hfx⟩ ↦ ⟨⟨x, hx⟩, hfx, rfl⟩⟩

/-- If `x ∈ (pcomp g f).domain`, then `f ⟨x, pcomp_domain_le g f hx⟩` belongs to `g.domain`. -/
theorem apply_mem_domain_of_mem_pcomp_domain {g : F →ₛₗ.[τ] G} {f : E →ₛₗ.[σ] F} {x : E}
    (hx : x ∈ (pcomp g f).domain) :
    f ⟨x, pcomp_domain_le g f hx⟩ ∈ g.domain := by
  rcases mem_pcomp_domain.mp hx with ⟨_, hfx⟩
  exact hfx

/-- Pointwise evaluation of `pcomp g f` on an element `x : (pcomp g f).domain`. -/
@[simp, grind =]
theorem pcomp_apply (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) (x : (pcomp g f).domain) :
    pcomp g f x =
      g ⟨f ⟨x, pcomp_domain_le g f x.property⟩, apply_mem_domain_of_mem_pcomp_domain x.property⟩ :=
  (rfl)

/-- Evaluation of `pcomp g f` on a subtype witness `⟨x, hx⟩` given domain memberships
`hxf : x ∈ f.domain` and `hfx : f ⟨x, hxf⟩ ∈ g.domain`. -/
theorem pcomp_apply_mk {g : F →ₛₗ.[τ] G} {f : E →ₛₗ.[σ] F} {x : E}
    {hx : x ∈ (pcomp g f).domain} (hxf : x ∈ f.domain) (hfx : f ⟨x, hxf⟩ ∈ g.domain) :
    pcomp g f ⟨x, hx⟩ = g ⟨f ⟨x, hxf⟩, hfx⟩ :=
  (rfl)

/-- When every value of `f` lies in `g.domain`, the maximal partial composition `pcomp g f`
coincides with Mathlib's range-conditioned composition `g.comp f H`. -/
theorem pcomp_eq_comp (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) (H : ∀ x : f.domain, f x ∈ g.domain) :
    pcomp g f = g.comp f H := by
  ext x h₁ h₂
  · exact ⟨fun hx ↦ pcomp_domain_le g f hx, fun hx ↦ mem_pcomp_domain.mpr ⟨hx, H ⟨x, hx⟩⟩⟩
  · rfl

/-- Precomposing any partial linear map `g` with `0` (defined on `⊤`) yields `0`. -/
@[simp]
theorem pcomp_zero (g : F →ₛₗ.[τ] G) :
    pcomp g (0 : E →ₛₗ.[σ] F) = (0 : E →ₛₗ.[ρ] G) := by
  ext x hx _
  · simp
  · rw [pcomp_apply_mk Submodule.mem_top (by simp)]
    exact g.map_zero

/-- Postcomposing `f` with `0` restricts the everywhere-defined zero map to `f.domain`. -/
@[simp]
theorem zero_pcomp (f : E →ₛₗ.[σ] F) :
    pcomp (0 : F →ₛₗ.[τ] G) f = (0 : E →ₛₗ[ρ] G).toPMap f.domain := by
  ext x hx _
  · simp
  · simp

/-- Precomposing any partial linear map `g` with `⊥` (defined on `⊥`) yields `⊥`. -/
@[simp]
theorem pcomp_bot (g : F →ₛₗ.[τ] G) :
    pcomp g (⊥ : E →ₛₗ.[σ] F) = (⊥ : E →ₛₗ.[ρ] G) := by
  ext x hx hy
  · refine ⟨fun h ↦ pcomp_domain_le g (⊥ : E →ₛₗ.[σ] F) h, fun h ↦ ?_⟩
    obtain rfl : x = 0 := (Submodule.mem_bot R).mp h
    exact (pcomp g (⊥ : E →ₛₗ.[σ] F)).domain.zero_mem
  · obtain rfl : x = 0 := (Submodule.mem_bot R).mp hy
    have hx0 : (⟨0, hx⟩ : (pcomp g (⊥ : E →ₛₗ.[σ] F)).domain) = 0 := rfl
    have hy0 : (⟨0, hy⟩ : (⊥ : E →ₛₗ.[ρ] G).domain) = 0 := rfl
    rw [hx0, hy0, _root_.LinearPMap.map_zero, _root_.LinearPMap.map_zero]

/-- Postcomposing `f` with `⊥` produces the zero map restricted to `f.ker`. -/
@[simp]
theorem bot_pcomp (f : E →ₛₗ.[σ] F) :
    pcomp (⊥ : F →ₛₗ.[τ] G) f = (0 : E →ₛₗ[ρ] G).toPMap f.ker := by
  ext x hx _
  · rw [mem_pcomp_domain, LinearMap.toPMap_domain, mem_ker_iff]
    exact ⟨fun ⟨hxf, hfx⟩ ↦ ⟨⟨x, hxf⟩, rfl, (Submodule.mem_bot S).mp hfx⟩,
      fun ⟨y, hyx, hy0⟩ ↦
        ⟨hyx ▸ y.property, by obtain rfl := hyx; exact (Submodule.mem_bot S).mpr hy0⟩⟩
  · have hfx0 : f ⟨x, pcomp_domain_le (⊥ : F →ₛₗ.[τ] G) f hx⟩ = 0 :=
      (Submodule.mem_bot S).mp
        (apply_mem_domain_of_mem_pcomp_domain (g := (⊥ : F →ₛₗ.[τ] G)) hx)
    have hsub :
        (⟨f ⟨x, pcomp_domain_le (⊥ : F →ₛₗ.[τ] G) f hx⟩,
          apply_mem_domain_of_mem_pcomp_domain (g := (⊥ : F →ₛₗ.[τ] G)) hx⟩ :
            (⊥ : F →ₛₗ.[τ] G).domain) = 0 :=
      Subtype.ext hfx0
    simp [hsub]

/-- Maximal partial composition is monotone with respect to extension in both arguments. -/
theorem pcomp_mono {g₁ g₂ : F →ₛₗ.[τ] G} {f₁ f₂ : E →ₛₗ.[σ] F}
    (hg : g₁ ≤ g₂) (hf : f₁ ≤ f₂) :
    pcomp g₁ f₁ ≤ pcomp g₂ f₂ := by
  refine ⟨fun x hx ↦ ?_, fun x y hxy ↦ ?_⟩
  · rcases mem_pcomp_domain.mp hx with ⟨hx₁, hfx₁⟩
    refine mem_pcomp_domain.mpr ⟨hf.1 hx₁, ?_⟩
    rw [← hf.2 (x := ⟨x, hx₁⟩) (y := ⟨x, hf.1 hx₁⟩) rfl]
    exact hg.1 hfx₁
  · simp only [pcomp_apply]
    exact hg.2 (hf.2 hxy)

/-- A vector `x : E` belongs to `(pcomp g f).ker` if and only if `x ∈ f.domain` and its image
under `f` belongs to `g.ker`. -/
@[simp, grind =]
theorem mem_ker_pcomp {g : F →ₛₗ.[τ] G} {f : E →ₛₗ.[σ] F} {x : E} :
    x ∈ (pcomp g f).ker ↔ ∃ hx : x ∈ f.domain, f ⟨x, hx⟩ ∈ g.ker := by
  simp only [mem_ker_iff, Subtype.exists, mem_pcomp_domain]
  constructor
  · rintro ⟨_, ⟨hx, hfx⟩, rfl, hg0⟩
    exact ⟨hx, f ⟨x, hx⟩, hfx, rfl, hg0⟩
  · rintro ⟨hx, _, hfx, hfeq, hg0⟩
    have hfx' : f ⟨x, hx⟩ ∈ g.domain := hfeq ▸ hfx
    refine ⟨x, ⟨hx, hfx'⟩, rfl, ?_⟩
    rw [pcomp_apply_mk hx hfx']
    convert hg0 using 2
    exact Subtype.ext hfeq

/-- The kernel of `f` is contained in the kernel of `pcomp g f`. -/
theorem ker_le_ker_pcomp (g : F →ₛₗ.[τ] G) (f : E →ₛₗ.[σ] F) :
    f.ker ≤ (pcomp g f).ker := by
  intro x hx
  rcases mem_ker_iff.mp hx with ⟨y, rfl, hy0⟩
  exact mem_ker_pcomp.mpr ⟨y.property, by rw [hy0]; exact g.ker.zero_mem⟩

end PComp

section PCompAssoc

variable {R₁ R₂ R₃ R₄ : Type*} [Ring R₁] [Ring R₂] [Ring R₃] [Ring R₄]
  {σ₁₂ : R₁ →+* R₂} {σ₂₃ : R₂ →+* R₃} {σ₃₄ : R₃ →+* R₄}
  {σ₁₃ : R₁ →+* R₃} {σ₂₄ : R₂ →+* R₄} {σ₁₄ : R₁ →+* R₄}
  [RingHomCompTriple σ₁₂ σ₂₃ σ₁₃] [RingHomCompTriple σ₂₃ σ₃₄ σ₂₄]
  [RingHomCompTriple σ₁₃ σ₃₄ σ₁₄] [RingHomCompTriple σ₁₂ σ₂₄ σ₁₄]
  {E₁ E₂ E₃ E₄ : Type*}
  [AddCommGroup E₁] [Module R₁ E₁] [AddCommGroup E₂] [Module R₂ E₂]
  [AddCommGroup E₃] [Module R₃ E₃] [AddCommGroup E₄] [Module R₄ E₄]

/-- Maximal partial composition of semilinear partial maps is associative:
`pcomp (pcomp h g) f = pcomp h (pcomp g f)`. -/
theorem pcomp_assoc (h : E₃ →ₛₗ.[σ₃₄] E₄) (g : E₂ →ₛₗ.[σ₂₃] E₃) (f : E₁ →ₛₗ.[σ₁₂] E₂) :
    pcomp (pcomp h g) f = pcomp h (pcomp g f) := by
  ext x hx₁ hx₂
  · simp only [mem_pcomp_domain]
    exact ⟨fun ⟨hx, hfx, hgfx⟩ ↦ ⟨⟨hx, hfx⟩, hgfx⟩,
      fun ⟨⟨hx, hfx⟩, hgfx⟩ ↦ ⟨hx, hfx, hgfx⟩⟩
  · rfl

end PCompAssoc

section Id

/-- The identity partial linear endomorphism on `E` over `R`, defined on the full submodule `⊤`. -/
def id (R E : Type*) [Ring R] [AddCommGroup E] [Module R E] : E →ₗ.[R] E :=
  (LinearMap.id : E →ₗ[R] E).toPMap ⊤

section Basic

variable (R E : Type*) [Ring R] [AddCommGroup E] [Module R E]

/-- Definitional unfolding of `PaperLib.LinearPMap.id` as `(LinearMap.id : E →ₗ[R] E).toPMap ⊤`. -/
theorem id_def : PaperLib.LinearPMap.id R E = (LinearMap.id : E →ₗ[R] E).toPMap ⊤ :=
  (rfl)

/-- The domain of `PaperLib.LinearPMap.id R E` is the full submodule `⊤`. -/
@[simp]
theorem id_domain : (PaperLib.LinearPMap.id R E).domain = ⊤ :=
  (rfl)

/-- The graph of `PaperLib.LinearPMap.id R E` equals the graph of `LinearMap.id : E →ₗ[R] E`. -/
@[simp]
theorem id_graph :
    (PaperLib.LinearPMap.id R E).graph = (LinearMap.id : E →ₗ[R] E).graph := by
  ext ⟨x, y⟩
  simp [id_def, eq_comm]

/-- The kernel of `PaperLib.LinearPMap.id R E` is trivial (`⊥`). -/
@[simp]
theorem id_ker : (PaperLib.LinearPMap.id R E).ker = ⊥ := by
  simp [id_def]

/-- The range of `PaperLib.LinearPMap.id R E` is the full submodule `⊤`. -/
@[simp]
theorem id_range : range (PaperLib.LinearPMap.id R E) = ⊤ := by
  simp [id_def]

end Basic

/-- Evaluating `PaperLib.LinearPMap.id R E` at any domain element returns its underlying vector
in `E`. -/
@[simp]
theorem id_apply {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (x : (PaperLib.LinearPMap.id R E).domain) :
    PaperLib.LinearPMap.id R E x = x :=
  (rfl)

section IdPComp

variable {R S E F : Type*} [Ring R] [Ring S] {σ : R →+* S}
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module S F]

/-- Left identity law for maximal partial composition: `pcomp (PaperLib.LinearPMap.id S F) f = f`.
-/
@[simp]
theorem id_pcomp (f : E →ₛₗ.[σ] F) : pcomp (PaperLib.LinearPMap.id S F) f = f := by
  ext x hx₁ hx₂
  · simp
  · rfl

/-- Right identity law for maximal partial composition: `pcomp f (PaperLib.LinearPMap.id R E) = f`.
-/
@[simp]
theorem pcomp_id (f : E →ₛₗ.[σ] F) : pcomp f (PaperLib.LinearPMap.id R E) = f := by
  ext x hx₁ hx₂
  · simp
  · rfl

end IdPComp

end Id

section GraphPComp

variable {R E F G : Type*} [Ring R]
  [AddCommGroup E] [Module R E] [AddCommGroup F] [Module R F] [AddCommGroup G] [Module R G]

/-- Relational graph characterization of maximal partial composition in the `R`-linear case:
`(x, z) ∈ (pcomp g f).graph` if and only if there exists `y : F` such that `(x, y) ∈ f.graph` and
`(y, z) ∈ g.graph`. -/
theorem mem_graph_pcomp {g : F →ₗ.[R] G} {f : E →ₗ.[R] F} {x : E} {z : G} :
    (x, z) ∈ (pcomp g f).graph ↔ ∃ y : F, (x, y) ∈ f.graph ∧ (y, z) ∈ g.graph := by
  simp only [mem_graph_iff, Subtype.exists, mem_pcomp_domain]
  constructor
  · rintro ⟨u, ⟨hx, hfx⟩, rfl, hgz⟩
    exact ⟨f ⟨u, hx⟩, ⟨u, hx, rfl, rfl⟩, ⟨f ⟨u, hx⟩, hfx, rfl, hgz⟩⟩
  · rintro ⟨y, ⟨u, hx, rfl, rfl⟩, ⟨_, hy, hfeq, hgz⟩⟩
    have hfx : f ⟨u, hx⟩ ∈ g.domain := hfeq ▸ hy
    refine ⟨u, ⟨hx, hfx⟩, rfl, ?_⟩
    rw [pcomp_apply_mk hx hfx]
    convert hgz using 2
    exact Subtype.ext hfeq.symm

end GraphPComp

section Witnesses

/-- Non-vacuity witness on the nontrivial `ℤ`-module `ℤ × ℤ`: there exist partial `ℤ`-linear
endomorphisms `f` and `g` on `ℤ × ℤ` such that `(pcomp g f).domain` is nontrivial yet strictly
contained in `f.domain`, and postcomposing `f` with `0` is strictly distinct from `0`. -/
theorem exists_pcomp_domain_lt_and_zero_pcomp_ne :
    ∃ f g : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ),
      ⊥ < (pcomp g f).domain ∧
        (pcomp g f).domain < f.domain ∧
          pcomp (0 : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ)) f ≠ 0 := by
  let D₁ : Submodule ℤ (ℤ × ℤ) :=
    (⊤ : Submodule ℤ ℤ).prod (LinearMap.range ((2 : ℤ) • LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  let D₂ : Submodule ℤ (ℤ × ℤ) := LinearMap.ker (LinearMap.snd ℤ ℤ ℤ)
  let f : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)).toPMap D₁
  let g : (ℤ × ℤ) →ₗ.[ℤ] (ℤ × ℤ) := (LinearMap.id : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ)).toPMap D₂
  refine ⟨f, g, ?_, ?_, ?_⟩
  · rw [bot_lt_iff_ne_bot]
    intro hbot
    have h10 : ((1 : ℤ), (0 : ℤ)) ∈ (pcomp g f).domain := by
      simp [f, g, D₁, D₂]
    rw [hbot, Submodule.mem_bot] at h10
    exact absurd (congrArg Prod.fst h10) (by decide)
  · refine lt_of_le_of_ne (pcomp_domain_le g f) fun heq ↦ ?_
    have h02 : ((0 : ℤ), (2 : ℤ)) ∈ f.domain := by
      simp only [f, LinearMap.toPMap_domain, D₁, Submodule.mem_prod, Submodule.mem_top, true_and,
        LinearMap.mem_range, LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul]
      exact ⟨1, by decide⟩
    rw [← heq] at h02
    simp only [mem_pcomp_domain, f, g, LinearMap.toPMap_domain, LinearMap.toPMap_apply,
      LinearMap.id_apply, D₂, LinearMap.mem_ker, LinearMap.snd_apply] at h02
    rcases h02 with ⟨_, h20⟩
    exact absurd h20 (by decide)
  · intro h0
    have hdom := congrArg _root_.LinearPMap.domain h0
    simp only [zero_pcomp, LinearMap.toPMap_domain, zero_domain, f] at hdom
    have h01 : ((0 : ℤ), (1 : ℤ)) ∈ (⊤ : Submodule ℤ (ℤ × ℤ)) := Submodule.mem_top
    rw [← hdom] at h01
    simp only [D₁, Submodule.mem_prod, Submodule.mem_top, true_and, LinearMap.mem_range,
      LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at h01
    rcases h01 with ⟨k, hk⟩
    omega

end Witnesses

end PaperLib.LinearPMap

end
