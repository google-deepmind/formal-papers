module

public import Mathlib.Algebra.Colimit.Module
public import Mathlib.Algebra.Exact.Basic

/-!
# Exactness, Submodule Lattices, and Quotients of Directed Module Colimits

This file develops exactness properties, compatible submodule lattices, and quotient commutation
for universal and directed colimits of left `R`-modules (`Module.DirectLimit`) and additive
commutative monoids (`AddCommGroup.DirectLimit`):

1. **Injectivity and surjectivity of induced colimit maps**: over any semiring `R` and directed
   preorder `ι`, `PaperLib.Module.DirectLimit.map_injective_iff`,
   `PaperLib.Module.DirectLimit.map_injective_iff_exists_f_eq`,
   `PaperLib.Module.DirectLimit.map_surjective_iff`, and
   `PaperLib.Module.DirectLimit.map_surjective_iff_exists_of_eq` give sharp eventual-transition
   characterizations of injectivity and surjectivity of `Module.DirectLimit.map g hg`, without
   requiring `Nonempty ι` or additive inverses. Stagewise injectivity implies colimit injectivity
   over directed preorders (`PaperLib.Module.DirectLimit.map_injective`), and stagewise
   surjectivity implies colimit surjectivity over arbitrary preorders
   (`PaperLib.Module.DirectLimit.map_surjective`).
2. **Kernels, ranges, and exactness (`AB5`)**: `PaperLib.Module.DirectLimit.ker_map`,
   `PaperLib.Module.DirectLimit.coe_ker_map`, and `PaperLib.Module.DirectLimit.range_map` express
   the kernel and range of `Module.DirectLimit.map g hg` as suprema (and set-theoretic unions
   when `Nonempty ι`) of the stagewise kernels and ranges, yielding preservation of exactness by
   directed colimits of modules over any semiring (`PaperLib.Module.DirectLimit.exact_map`) and of
   additive commutative monoids (`PaperLib.AddCommGroup.DirectLimit.map_injective`,
   `PaperLib.AddCommGroup.DirectLimit.map_surjective`,
   `PaperLib.AddCommGroup.DirectLimit.exact_map`).
3. **Compatible families of submodules**: for submodules `N i ≤ G i` carried into `N j` by the
   transition maps `f i j hij`, `PaperLib.Module.DirectLimit.mem_iSup_map_of_iff`,
   `PaperLib.Module.DirectLimit.exists_f_mem_of_of_mem_iSup_map`, and
   `PaperLib.Module.DirectLimit.of_mem_iSup_map_iff` characterize membership in the colimit
   submodule `⨆ i, (N i).map (of R ι G f i)` without subtraction, and
   `PaperLib.Module.DirectLimit.submoduleLinearEquiv` identifies the colimit of `N i` with
   `↥(⨆ i, (N i).map (of R ι G f i))`.
4. **Module quotients of colimits**: over any ring `R` and arbitrary preorder `ι` (requiring
   neither `Nonempty ι`, `IsDirectedOrder ι`, nor `DirectedSystem`),
   `PaperLib.Module.DirectLimit.quotientLinearEquiv` establishes the explicit `R`-linear isomorphism
   `(Module.DirectLimit G f ⧸ ⨆ i, (N i).map (of R ι G f i)) ≃ₗ[R]
   Module.DirectLimit (fun i ↦ G i ⧸ N i) (fun i j hij ↦ Submodule.mapQ ...)`.

## Main declarations

* `PaperLib.Module.DirectLimit.map_injective_iff`, `PaperLib.Module.DirectLimit.map_injective`:
  sharp criterion and stagewise permanence for injectivity of `Module.DirectLimit.map`.
* `PaperLib.Module.DirectLimit.map_surjective_iff`, `PaperLib.Module.DirectLimit.map_surjective`:
  sharp criterion and stagewise permanence for surjectivity of `Module.DirectLimit.map`.
* `PaperLib.Module.DirectLimit.ker_map`, `PaperLib.Module.DirectLimit.range_map`,
  `PaperLib.Module.DirectLimit.exact_map`: kernel/range formulas and preservation of exact pairs by
  directed module colimits.
* `PaperLib.AddCommGroup.DirectLimit.map_injective`,
  `PaperLib.AddCommGroup.DirectLimit.map_surjective`,
  `PaperLib.AddCommGroup.DirectLimit.exact_map`: exactness of directed colimits of additive
  commutative monoids.
* `PaperLib.Module.DirectLimit.mem_iSup_map_of_iff`,
  `PaperLib.Module.DirectLimit.of_mem_iSup_map_iff`: stage representation and eventual
  stage-descent criteria for compatible submodule families.
* `PaperLib.Module.DirectLimit.instDirectedSystemRestrict`,
  `PaperLib.Module.DirectLimit.submoduleLinearEquiv`: directed system of restricted maps and
  `R`-linear isomorphism onto `↥(⨆ i, (N i).map (of R ι G f i))`.
* `PaperLib.Module.DirectLimit.instDirectedSystemMapQ`,
  `PaperLib.Module.DirectLimit.quotientLinearEquiv`: directed system of quotient maps and
  commutation of module colimits with quotients.

## References

* Charles A. Weibel, *An Introduction to Homological Algebra*, Cambridge University Press, 1994,
  DOI `10.1017/cbo9781139644136`.
* Bo Stenström, *Rings of Quotients*, Grundlehren der mathematischen Wissenschaften, Springer,
  1975, DOI `10.1007/978-3-642-66066-5`.
* Tsit Yuen Lam, *Lectures on Modules and Rings*, Graduate Texts in Mathematics, Springer, 1999,
  DOI `10.1007/978-1-4612-0525-8`.
-/

public section

open scoped Pointwise

namespace PaperLib

namespace Module.DirectLimit

open _root_.Module.DirectLimit

section Injective

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι] [IsDirectedOrder ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}
  {G' : ι → Type*} [∀ i, AddCommMonoid (G' i)] [∀ i, Module R (G' i)]
  {f' : ∀ i j, i ≤ j → G' i →ₗ[R] G' j}

/-- Over a semiring `R` and a directed preorder `ι`, the induced `R`-linear map `map g hg` out of a
directed system `(G, f)` is injective if and only if any two elements `x, y : G i` whose `g i`
images become equal in `DirectLimit G' f'` become equal at some stage `j ≥ i` under `f i j`. -/
theorem map_injective_iff [DirectedSystem G (f · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    Function.Injective (map g hg) ↔
      ∀ i (x y : G i), of R ι G' f' i (g i x) = of R ι G' f' i (g i y) →
        ∃ j, ∃ hij : i ≤ j, f i j hij x = f i j hij y := by
  refine ⟨fun hinj i x y hxy ↦ ?_, fun hcond ↦ ?_⟩
  · refine exists_eq_of_of_eq (hinj ?_)
    simpa only [map_apply_of] using hxy
  · cases isEmpty_or_nonempty ι
    · exact Function.injective_of_subsingleton _
    · intro z w hzw
      obtain ⟨i, x, y, rfl, rfl⟩ := exists_of₂ z w
      simp only [map_apply_of] at hzw
      obtain ⟨j, hij, hxy⟩ := hcond i x y hzw
      rw [← of_f (hij := hij), hxy, of_f]

/-- Over a semiring `R` and a directed preorder `ι`, for directed systems `(G, f)` and `(G', f')`,
`map g hg` is injective if and only if any two elements `x, y : G i` whose `g i`-images are
equalized by `f' i k` for some `k ≥ i` are equalized by `f i j` for some `j ≥ i`. -/
theorem map_injective_iff_exists_f_eq
    [DirectedSystem G (f · · ·)] [DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    Function.Injective (map g hg) ↔
      ∀ i (x y : G i),
        (∃ k, ∃ hik : i ≤ k, f' i k hik (g i x) = f' i k hik (g i y)) →
          ∃ j, ∃ hij : i ≤ j, f i j hij x = f i j hij y := by
  rw [map_injective_iff]
  refine forall₃_congr fun i x y ↦ imp_congr_left ⟨exists_eq_of_of_eq, ?_⟩
  rintro ⟨k, hik, hfk⟩
  rw [← of_f (f := f') (hij := hik), hfk, of_f]

/-- If every stage map `g i : G i →ₗ[R] G' i` into a directed system `(G', f')` over a directed
preorder `ι` is injective, then the induced colimit map `map g hg` is injective. -/
theorem map_injective [DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (map g hg) := by
  cases isEmpty_or_nonempty ι
  · exact Function.injective_of_subsingleton _
  · intro z w hzw
    obtain ⟨i, x, y, rfl, rfl⟩ := exists_of₂ z w
    simp only [map_apply_of] at hzw
    obtain ⟨j, hij, hxy⟩ := exists_eq_of_of_eq hzw
    have hgj : g j (f i j hij x) = g j (f i j hij y) := by
      simpa only [LinearMap.coe_comp, Function.comp_apply] using
        congr($(hg i j hij) x).trans (hxy.trans congr($(hg i j hij) y).symm)
    rw [← of_f (hij := hij), hinj j hgj, of_f]

end Injective

section Surjective

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}
  {G' : ι → Type*} [∀ i, AddCommMonoid (G' i)] [∀ i, Module R (G' i)]
  {f' : ∀ i j, i ≤ j → G' i →ₗ[R] G' j}

private lemma eq_top_of_forall_of_mem {S : Submodule R (_root_.Module.DirectLimit G f)}
    (hS : ∀ i (x : G i), of R ι G f i x ∈ S) : S = ⊤ := by
  rw [Submodule.eq_top_iff']
  intro z
  refine Quotient.inductionOn z fun d ↦
    DirectSum.induction_on d S.zero_mem (fun i x ↦ hS i x) fun p q hp hq ↦ ?_
  change AddCon.mk' (moduleCon f).toAddCon (p + q) ∈ S
  rw [map_add]
  exact S.add_mem hp hq

/-- Over a directed preorder `ι`, the induced `R`-linear map `map g hg` is surjective if and only
if every stage element `of R ι G' f' i y` equals `of R ι G' f' j (g j x)` for some `j : ι` and
`x : G j`. -/
theorem map_surjective_iff_exists_of_eq [IsDirectedOrder ι]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    Function.Surjective (map g hg) ↔
      ∀ i (y : G' i), ∃ j, ∃ x : G j, of R ι G' f' i y = of R ι G' f' j (g j x) := by
  cases isEmpty_or_nonempty ι
  · exact ⟨fun _ i ↦ IsEmpty.elim ‹IsEmpty ι› i, fun _ z ↦ ⟨0, Subsingleton.elim _ _⟩⟩
  · refine ⟨fun hsurj i y ↦ ?_, fun hcond z ↦ ?_⟩
    · obtain ⟨w, hw⟩ := hsurj (of R ι G' f' i y)
      obtain ⟨j, x, rfl⟩ := exists_of w
      exact ⟨j, x, hw.symm.trans (map_apply_of g hg x)⟩
    · obtain ⟨i, y, rfl⟩ := exists_of z
      obtain ⟨j, x, hyx⟩ := hcond i y
      exact ⟨of R ι G f j x, (map_apply_of g hg x).trans hyx.symm⟩

/-- Over a directed preorder `ι` with target directed system `(G', f')`, the induced `R`-linear map
`map g hg` is surjective if and only if for every `i : ι` and `y : G' i` there exist `j ≥ i` and
`x : G j` such that `f' i j hij y = g j x`. -/
theorem map_surjective_iff [IsDirectedOrder ι] [DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    Function.Surjective (map g hg) ↔
      ∀ i (y : G' i), ∃ j, ∃ hij : i ≤ j, ∃ x : G j, f' i j hij y = g j x := by
  rw [map_surjective_iff_exists_of_eq]
  refine forall₂_congr fun i y ↦ ⟨?_, ?_⟩
  · rintro ⟨m, x₀, hyx₀⟩
    obtain ⟨k, hik, hmk⟩ := exists_ge_ge i m
    have hk : of R ι G' f' k (f' i k hik y) = of R ι G' f' k (f' m k hmk (g m x₀)) := by
      rw [of_f, hyx₀, of_f]
    obtain ⟨j, hkj, hj⟩ := exists_eq_of_of_eq hk
    refine ⟨j, hik.trans hkj, f m j (hmk.trans hkj) x₀, ?_⟩
    rw [← DirectedSystem.map_map' f' hik hkj, hj, DirectedSystem.map_map' f' hmk hkj]
    simpa only [LinearMap.coe_comp, Function.comp_apply] using
      congr($(hg m j (hmk.trans hkj)) x₀).symm
  · rintro ⟨j, hij, x, hyx⟩
    exact ⟨j, x, by rw [← of_f (f := f') (hij := hij), hyx]⟩

/-- For any preorder `ι` (without directedness, nonemptiness, or directed-system axioms), if every
stage map `g i : G i →ₗ[R] G' i` is surjective, then `map g hg` is surjective. -/
theorem map_surjective
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i)
    (hsurj : ∀ i, Function.Surjective (g i)) :
    Function.Surjective (map g hg) := by
  rw [← LinearMap.range_eq_top]
  refine eq_top_of_forall_of_mem (G := G') (f := f') fun i y ↦ ?_
  obtain ⟨x, rfl⟩ := hsurj i y
  exact ⟨of R ι G f i x, map_apply_of g hg x⟩

end Surjective

section Exact

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}
  {G' : ι → Type*} [∀ i, AddCommMonoid (G' i)] [∀ i, Module R (G' i)]
  {f' : ∀ i j, i ≤ j → G' i →ₗ[R] G' j}
  {G'' : ι → Type*} [∀ i, AddCommMonoid (G'' i)] [∀ i, Module R (G'' i)]
  {f'' : ∀ i j, i ≤ j → G'' i →ₗ[R] G'' j}

/-- Over a directed preorder `ι` with target directed system `(G', f')`, the kernel of the induced
`R`-linear map `map g hg` equals the supremum of the images of the stagewise kernels. -/
theorem ker_map [IsDirectedOrder ι] [DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    LinearMap.ker (map g hg) = ⨆ i, (LinearMap.ker (g i)).map (of R ι G f i) := by
  refine le_antisymm (fun z hz ↦ ?_)
    (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ ?_)
  · cases isEmpty_or_nonempty ι
    · exact Subsingleton.elim z 0 ▸ zero_mem _
    · obtain ⟨i, x, rfl⟩ := exists_of z
      rw [LinearMap.mem_ker, map_apply_of] at hz
      obtain ⟨j, hij, hj⟩ := of.zero_exact hz
      have hgj : g j (f i j hij x) = 0 := by
        simpa only [LinearMap.coe_comp, Function.comp_apply] using
          congr($(hg i j hij) x).trans hj
      rw [← of_f (hij := hij)]
      exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hgj)
  · simp only [Submodule.mem_comap, LinearMap.mem_ker] at hx ⊢
    rw [map_apply_of, hx, map_zero]

/-- When `ι` is nonempty and directed and `(G', f')` is a directed system, the underlying set of
`LinearMap.ker (map g hg)` is the set-theoretic union of the images of the stagewise kernels. -/
theorem coe_ker_map [Nonempty ι] [IsDirectedOrder ι] [DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    (LinearMap.ker (map g hg) : Set (_root_.Module.DirectLimit G f)) =
      ⋃ i, (LinearMap.ker (g i)).map (of R ι G f i) := by
  ext z
  refine ⟨fun hz ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨i, x, rfl⟩ := exists_of z
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_apply_of] at hz
    obtain ⟨j, hij, hj⟩ := of.zero_exact hz
    have hgj : g j (f i j hij x) = 0 := by
      simpa only [LinearMap.coe_comp, Function.comp_apply] using
        congr($(hg i j hij) x).trans hj
    refine Set.mem_iUnion.mpr ⟨j, ?_⟩
    rw [← of_f (hij := hij)]
    exact Submodule.mem_map_of_mem hgj
  · obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.mp h
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_apply_of, LinearMap.mem_ker.mp hx, map_zero]

/-- For any preorder `ι` and compatible family of `R`-linear maps `g i : G i →ₗ[R] G' i`, the range
of `map g hg` equals the supremum of the images of the stagewise ranges. -/
theorem range_map
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j h, g j ∘ₗ f i j h = f' i j h ∘ₗ g i) :
    LinearMap.range (map g hg) = ⨆ i, (LinearMap.range (g i)).map (of R ι G' f' i) := by
  refine le_antisymm ?_ (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 ?_)
  · rw [LinearMap.range_le_iff_comap]
    refine eq_top_of_forall_of_mem (G := G) (f := f) fun i x ↦ ?_
    rw [Submodule.mem_comap, map_apply_of]
    exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem ⟨x, rfl⟩)
  · rintro _ ⟨x, rfl⟩
    exact ⟨of R ι G f i x, map_apply_of g hg x⟩

/-- Directed colimits of `R`-modules over any semiring `R` preserve exactness: if `(g i, h i)` is
exact at `G' i` for every `i : ι`, then `(map g hg, map h hh)` is exact at `DirectLimit G' f'`. -/
theorem exact_map [IsDirectedOrder ι] [DirectedSystem G'' (f'' · · ·)]
    (g : ∀ i, G i →ₗ[R] G' i)
    (hg : ∀ i j hij, g j ∘ₗ f i j hij = f' i j hij ∘ₗ g i)
    (h : ∀ i, G' i →ₗ[R] G'' i)
    (hh : ∀ i j hij, h j ∘ₗ f' i j hij = f'' i j hij ∘ₗ h i)
    (hexact : ∀ i, Function.Exact (g i) (h i)) :
    Function.Exact (map g hg) (map h hh) := by
  rw [LinearMap.exact_iff, ker_map h hh, range_map g hg]
  exact iSup_congr fun i ↦
    congrArg (Submodule.map (of R ι G' f' i)) (LinearMap.exact_iff.mp (hexact i))

end Exact

end Module.DirectLimit

namespace AddCommGroup.DirectLimit

open _root_.AddCommGroup.DirectLimit

section Exact

variable {ι : Type*} [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)]
  {f : ∀ i j, i ≤ j → G i →+ G j}
  {G' : ι → Type*} [∀ i, AddCommMonoid (G' i)]
  {f' : ∀ i j, i ≤ j → G' i →+ G' j}
  {G'' : ι → Type*} [∀ i, AddCommMonoid (G'' i)]
  {f'' : ∀ i j, i ≤ j → G'' i →+ G'' j}

private lemma coe_map_eq_moduleMap
    (g : ∀ i, G i →+ G' i)
    (hg : ∀ i j h, (g j).comp (f i j h) = (f' i j h).comp (g i)) :
    (map g hg :
        _root_.AddCommGroup.DirectLimit G f → _root_.AddCommGroup.DirectLimit G' f') =
      _root_.Module.DirectLimit.map
        (f := fun i j hij ↦ (f i j hij).toNatLinearMap)
        (f' := fun i j hij ↦ (f' i j hij).toNatLinearMap)
        (fun i ↦ (g i).toNatLinearMap)
        (fun i j hij ↦ LinearMap.toAddMonoidHom_injective (hg i j hij)) := by
  have hhom :
      map g hg =
        (_root_.Module.DirectLimit.map
          (f := fun i j hij ↦ (f i j hij).toNatLinearMap)
          (f' := fun i j hij ↦ (f' i j hij).toNatLinearMap)
          (fun i ↦ (g i).toNatLinearMap)
          (fun i j hij ↦ LinearMap.toAddMonoidHom_injective (hg i j hij))).toAddMonoidHom := by
    ext i x
    exact (map_apply_of g hg x).trans
      (_root_.Module.DirectLimit.map_apply_of
        (f := fun i j hij ↦ (f i j hij).toNatLinearMap)
        (f' := fun i j hij ↦ (f' i j hij).toNatLinearMap)
        (fun i ↦ (g i).toNatLinearMap)
        (fun i j hij ↦ LinearMap.toAddMonoidHom_injective (hg i j hij)) x).symm
  exact congrArg DFunLike.coe hhom

/-- If every stage additive monoid homomorphism `g i : G i →+ G' i` into a directed system
`(G', f')` over a directed preorder `ι` is injective, then `AddCommGroup.DirectLimit.map g hg` is
injective. -/
theorem map_injective [IsDirectedOrder ι] [hds : DirectedSystem G' (f' · · ·)]
    (g : ∀ i, G i →+ G' i)
    (hg : ∀ i j h, (g j).comp (f i j h) = (f' i j h).comp (g i))
    (hinj : ∀ i, Function.Injective (g i)) :
    Function.Injective (map g hg) := by
  let _ : DirectedSystem G' (fun i j hij ↦ (f' i j hij).toNatLinearMap) := hds
  rw [coe_map_eq_moduleMap g hg]
  exact PaperLib.Module.DirectLimit.map_injective (fun i ↦ (g i).toNatLinearMap) _ hinj

/-- For any preorder `ι`, if every stage additive monoid homomorphism `g i : G i →+ G' i` is
surjective, then `AddCommGroup.DirectLimit.map g hg` is surjective. -/
theorem map_surjective
    (g : ∀ i, G i →+ G' i)
    (hg : ∀ i j h, (g j).comp (f i j h) = (f' i j h).comp (g i))
    (hsurj : ∀ i, Function.Surjective (g i)) :
    Function.Surjective (map g hg) := by
  rw [coe_map_eq_moduleMap g hg]
  exact PaperLib.Module.DirectLimit.map_surjective (fun i ↦ (g i).toNatLinearMap) _ hsurj

/-- Directed colimits of additive commutative monoids preserve exactness: if `(g i, h i)` is exact
at `G' i` for every `i : ι`, then `(map g hg, map h hh)` is exact at `DirectLimit G' f'`. -/
theorem exact_map [IsDirectedOrder ι] [hds : DirectedSystem G'' (f'' · · ·)]
    (g : ∀ i, G i →+ G' i)
    (hg : ∀ i j hij, (g j).comp (f i j hij) = (f' i j hij).comp (g i))
    (h : ∀ i, G' i →+ G'' i)
    (hh : ∀ i j hij, (h j).comp (f' i j hij) = (f'' i j hij).comp (h i))
    (hexact : ∀ i, Function.Exact (g i) (h i)) :
    Function.Exact (map g hg) (map h hh) := by
  let _ : DirectedSystem G'' (fun i j hij ↦ (f'' i j hij).toNatLinearMap) := hds
  change Function.Exact
    (map g hg : _root_.AddCommGroup.DirectLimit G f → _root_.AddCommGroup.DirectLimit G' f')
    (map h hh : _root_.AddCommGroup.DirectLimit G' f' → _root_.AddCommGroup.DirectLimit G'' f'')
  rw [coe_map_eq_moduleMap g hg, coe_map_eq_moduleMap h hh]
  exact PaperLib.Module.DirectLimit.exact_map
    (fun i ↦ (g i).toNatLinearMap) _ (fun i ↦ (h i).toNatLinearMap) _ hexact

end Exact

end AddCommGroup.DirectLimit

namespace Module.DirectLimit

open _root_.Module.DirectLimit

section SubmoduleRestrictSystem

variable {R ι : Type*} [Semiring R] [Preorder ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- Restricting the transition maps of a directed system `(G, f)` of `R`-modules to a compatible
family of submodules `N i ≤ G i` forms a directed system of `R`-modules. -/
scoped instance instDirectedSystemRestrict [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    DirectedSystem (fun i ↦ N i) (fun i j hij ↦ (f i j hij).restrict (hN i j hij)) where
  map_self _ x := Subtype.ext (DirectedSystem.map_self' f x.val)
  map_map _ _ _ hij hjk x := Subtype.ext (DirectedSystem.map_map' f hij hjk x.val)

end SubmoduleRestrictSystem

section SubmoduleLattice

variable {R ι : Type*} [Semiring R] [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommMonoid (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- In a nonempty directed colimit of `R`-modules over a semiring `R`, an element belongs to the
supremum `⨆ i, (N i).map (of R ι G f i)` of a compatible family of submodules if and only if it is
the image of an element of `N i` at some stage `i`. -/
theorem mem_iSup_map_of_iff [Nonempty ι] [IsDirectedOrder ι]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    {z : _root_.Module.DirectLimit G f} :
    z ∈ ⨆ i, (N i).map (of R ι G f i) ↔ ∃ i, ∃ x ∈ N i, of R ι G f i x = z := by
  refine ⟨fun hz ↦ ?_, fun ⟨i, x, hx, hxz⟩ ↦
    hxz ▸ Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx)⟩
  let ⟨i₀⟩ := ‹Nonempty ι›
  let S : Submodule R (_root_.Module.DirectLimit G f) :=
    { carrier := {z | ∃ i, ∃ x ∈ N i, of R ι G f i x = z}
      zero_mem' := ⟨i₀, 0, zero_mem _, map_zero _⟩
      add_mem' := by
        rintro _ _ ⟨i, x, hx, rfl⟩ ⟨j, y, hy, rfl⟩
        obtain ⟨k, hik, hjk⟩ := exists_ge_ge i j
        exact ⟨k, f i k hik x + f j k hjk y, add_mem (hN i k hik hx) (hN j k hjk hy),
          by simp⟩
      smul_mem' := by
        rintro r _ ⟨i, x, hx, rfl⟩
        exact ⟨i, r • x, Submodule.smul_mem _ r hx, by simp⟩ }
  exact (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ ⟨i, x, hx, rfl⟩ :
    ⨆ i, (N i).map (of R ι G f i) ≤ S) hz

/-- In a directed colimit of `R`-modules over a semiring `R`, if `of R ι G f i x` lies in
`⨆ j, (N j).map (of R ι G f j)` for a compatible family of submodules `N`, then `f i j hij x ∈ N j`
at some stage `j ≥ i`. -/
theorem exists_f_mem_of_of_mem_iSup_map [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    {i : ι} {x : G i}
    (hx : of R ι G f i x ∈ ⨆ j, (N j).map (of R ι G f j)) :
    ∃ j, ∃ hij : i ≤ j, f i j hij x ∈ N j := by
  have : Nonempty ι := ⟨i⟩
  obtain ⟨m, y, hy, hyx⟩ := (mem_iSup_map_of_iff hN).mp hx
  obtain ⟨k, hik, hmk⟩ := exists_ge_ge i m
  have hk : of R ι G f k (f i k hik x) = of R ι G f k (f m k hmk y) := by
    rw [of_f, ← hyx, of_f]
  obtain ⟨j, hkj, hj⟩ := exists_eq_of_of_eq hk
  rw [DirectedSystem.map_map' f hik hkj, DirectedSystem.map_map' f hmk hkj] at hj
  exact ⟨j, hik.trans hkj, hj ▸ hN m j (hmk.trans hkj) hy⟩

/-- Sharp eventual stage-membership characterization for `of R ι G f i x` to lie in the colimit
submodule `⨆ j, (N j).map (of R ι G f j)` of a compatible family of submodules over a semiring. -/
theorem of_mem_iSup_map_iff [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    {i : ι} {x : G i} :
    of R ι G f i x ∈ ⨆ j, (N j).map (of R ι G f j) ↔
      ∃ j, ∃ hij : i ≤ j, f i j hij x ∈ N j := by
  refine ⟨exists_f_mem_of_of_mem_iSup_map hN, ?_⟩
  rintro ⟨j, hij, hfx⟩
  rw [← of_f (hij := hij)]
  exact Submodule.mem_iSup_of_mem j (Submodule.mem_map_of_mem hfx)

private lemma map_subtype_mem_iSup
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    (z : _root_.Module.DirectLimit (fun i ↦ N i)
      (fun i j hij ↦ (f i j hij).restrict (hN i j hij))) :
    map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
        (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) z ∈
      ⨆ i, (N i).map (of R ι G f i) := by
  have hmem : map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
      (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) z ∈
    LinearMap.range (map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
      (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)) := ⟨z, rfl⟩
  rwa [range_map, show (⨆ i, (LinearMap.range (N i).subtype).map (of R ι G f i)) =
      ⨆ i, (N i).map (of R ι G f i) by simp] at hmem

/-- The canonical `R`-linear equivalence between the direct limit of a compatible family of
submodules `N i ≤ G i` over a directed preorder `ι` and the supremum
`↥(⨆ i, (N i).map (of R ι G f i))` inside `DirectLimit G f`. -/
noncomputable def submoduleLinearEquiv [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    _root_.Module.DirectLimit (fun i ↦ N i)
        (fun i j hij ↦ (f i j hij).restrict (hN i j hij)) ≃ₗ[R]
      ↥(⨆ i, (N i).map (of R ι G f i)) :=
  LinearEquiv.ofBijective
    ((map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
      (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)).codRestrict
      (⨆ i, (N i).map (of R ι G f i)) (map_subtype_mem_iSup hN))
    ⟨fun _ _ hxy ↦ map_injective (fun i ↦ (N i).subtype)
        (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)
        (fun _ ↦ Subtype.val_injective) (congrArg Subtype.val hxy),
      fun ⟨z, hz⟩ ↦ by
        have hrange : z ∈ LinearMap.range
            (map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
              (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)) := by
          rwa [range_map, show (⨆ i, (LinearMap.range (N i).subtype).map (of R ι G f i)) =
            ⨆ i, (N i).map (of R ι G f i) by simp]
        obtain ⟨w, rfl⟩ := hrange
        exact ⟨w, rfl⟩⟩

/-- Composing `submoduleLinearEquiv hN` with the ambient submodule inclusion recovers the functorial
colimit map induced by `(N i).subtype`. -/
theorem submoduleLinearEquiv_def [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    (⨆ i, (N i).map (of R ι G f i)).subtype.comp (submoduleLinearEquiv hN).toLinearMap =
      map (f := fun i j hij ↦ (f i j hij).restrict (hN i j hij)) (f' := f)
        (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) := by
  rfl

/-- Coercing `submoduleLinearEquiv hN` on a stage representative `of _ _ _ _ i x` recovers
`of R ι G f i x` in `DirectLimit G f`. -/
@[simp, grind =]
theorem submoduleLinearEquiv_coe_of [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    (i : ι) (x : N i) :
    (submoduleLinearEquiv hN
      (of R ι (fun i ↦ N i) (fun i j hij ↦ (f i j hij).restrict (hN i j hij)) i x) :
        _root_.Module.DirectLimit G f) =
      of R ι G f i x := by
  exact map_apply_of (fun i ↦ (N i).subtype) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) x

/-- The inverse of `submoduleLinearEquiv hN` sends a stage representative `of R ι G f i x` with
`x ∈ N i` back to the stage representative of `⟨x, hx⟩` in the submodule colimit. -/
@[simp, grind =]
theorem submoduleLinearEquiv_symm_of_mem [IsDirectedOrder ι] [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    (i : ι) {x : G i} (hx : x ∈ N i)
    (hm : of R ι G f i x ∈ ⨆ j, (N j).map (of R ι G f j)) :
    (submoduleLinearEquiv hN).symm ⟨of R ι G f i x, hm⟩ =
      of R ι (fun i ↦ N i) (fun i j hij ↦ (f i j hij).restrict (hN i j hij)) i ⟨x, hx⟩ := by
  rw [LinearEquiv.symm_apply_eq]
  ext
  exact (submoduleLinearEquiv_coe_of hN i ⟨x, hx⟩).symm

end SubmoduleLattice

section QuotientSystem

variable {R ι : Type*} [Ring R] [Preorder ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

/-- Passing to quotients `G i ⧸ N i` along a compatible family of submodules preserves the
`DirectedSystem` axioms. -/
scoped instance instDirectedSystemMapQ [DirectedSystem G (f · · ·)]
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    DirectedSystem (fun i ↦ G i ⧸ N i)
      (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) where
  map_self _ q := Submodule.Quotient.induction_on _ q fun x ↦
    congrArg Submodule.Quotient.mk (DirectedSystem.map_self' f x)
  map_map _ _ _ hij hjk q := Submodule.Quotient.induction_on _ q fun x ↦
    congrArg Submodule.Quotient.mk (DirectedSystem.map_map' f hij hjk x)

end QuotientSystem

section QuotientEquiv

variable {R ι : Type*} [Ring R] [Preorder ι] [DecidableEq ι]
  {G : ι → Type*} [∀ i, AddCommGroup (G i)] [∀ i, Module R (G i)]
  {f : ∀ i j, i ≤ j → G i →ₗ[R] G j}

private noncomputable def quotientToDirectLimit
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    (_root_.Module.DirectLimit G f ⧸ ⨆ i, (N i).map (of R ι G f i)) →ₗ[R]
      _root_.Module.DirectLimit (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) :=
  (⨆ i, (N i).map (of R ι G f i)).liftQ
    (lift R ι G f
      (fun i ↦
        (of R ι (fun i ↦ G i ⧸ N i)
          (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) i).comp (N i).mkQ)
      fun i j hij x ↦ by
        simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
        exact of_f (f := fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij))
          (hij := hij) (x := Submodule.Quotient.mk x))
    (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ by
      simp only [Submodule.mem_comap, LinearMap.mem_ker, lift_of, LinearMap.coe_comp,
        Function.comp_apply, Submodule.mkQ_apply,
        (Submodule.Quotient.mk_eq_zero (N i)).mpr hx, map_zero])

private noncomputable def directLimitToQuotient
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    _root_.Module.DirectLimit (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) →ₗ[R]
      (_root_.Module.DirectLimit G f ⧸ ⨆ i, (N i).map (of R ι G f i)) :=
  lift R ι (fun i ↦ G i ⧸ N i)
    (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij))
    (fun i ↦ (N i).liftQ ((⨆ k, (N k).map (of R ι G f k)).mkQ.comp (of R ι G f i))
      fun x hx ↦ by
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
          Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx))
    fun i j hij q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
      simp only [Submodule.mapQ_apply, Submodule.liftQ_apply, LinearMap.coe_comp,
        Function.comp_apply, of_f]

/-- Module colimits over an arbitrary preorder `ι` commute with quotients by compatible families of
submodules: `(DirectLimit G f ⧸ ⨆ i, (N i).map (of R ι G f i))` is canonically `R`-linearly
isomorphic to `DirectLimit (fun i ↦ G i ⧸ N i) (fun i j hij ↦ Submodule.mapQ ...)`, without
requiring nonemptiness, directedness, or the directed-system axioms. -/
noncomputable def quotientLinearEquiv
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    (_root_.Module.DirectLimit G f ⧸ ⨆ i, (N i).map (of R ι G f i)) ≃ₗ[R]
      _root_.Module.DirectLimit (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) :=
  LinearEquiv.ofLinearMap
    (quotientToDirectLimit hN)
    (directLimitToQuotient hN)
    (hom_ext fun i ↦ Submodule.linearMap_qext _ <| LinearMap.ext fun x ↦ by
      simp [quotientToDirectLimit, directLimitToQuotient])
    (Submodule.linearMap_qext _ <| hom_ext fun i ↦ LinearMap.ext fun x ↦ by
      simp [quotientToDirectLimit, directLimitToQuotient])

/-- The forward `R`-linear map of `quotientLinearEquiv hN` is the `Submodule.liftQ` descent of the
universal colimit lift of `(of _ _ _ _ i).comp (N i).mkQ`. -/
theorem quotientLinearEquiv_def
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    (quotientLinearEquiv hN).toLinearMap =
      (⨆ i, (N i).map (of R ι G f i)).liftQ
        (lift R ι G f
          (fun i ↦
            (of R ι (fun i ↦ G i ⧸ N i)
              (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) i).comp
              (N i).mkQ)
          fun i j hij x ↦ by
            simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.mkQ_apply]
            exact of_f (f := fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij))
              (hij := hij) (x := Submodule.Quotient.mk x))
        (iSup_le fun i ↦ Submodule.map_le_iff_le_comap.2 fun x hx ↦ by
          simp only [Submodule.mem_comap, LinearMap.mem_ker, lift_of, LinearMap.coe_comp,
            Function.comp_apply, Submodule.mkQ_apply,
            (Submodule.Quotient.mk_eq_zero (N i)).mpr hx, map_zero]) := by
  rfl

/-- The inverse `R`-linear map of `quotientLinearEquiv hN` is the universal colimit lift of the
stagewise quotient descents `(N i).liftQ ((⨆ k, ...).mkQ.comp (of R ι G f i))`. -/
theorem quotientLinearEquiv_symm_def
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij)) :
    (quotientLinearEquiv hN).symm.toLinearMap =
      lift R ι (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij))
        (fun i ↦ (N i).liftQ ((⨆ k, (N k).map (of R ι G f k)).mkQ.comp (of R ι G f i))
          fun x hx ↦ by
            simp only [LinearMap.mem_ker, LinearMap.coe_comp, Function.comp_apply,
              Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
            exact Submodule.mem_iSup_of_mem i (Submodule.mem_map_of_mem hx))
        fun i j hij q ↦ Submodule.Quotient.induction_on _ q fun x ↦ by
          simp only [Submodule.mapQ_apply, Submodule.liftQ_apply, LinearMap.coe_comp,
            Function.comp_apply, of_f] := by
  rfl

/-- `quotientLinearEquiv hN` sends the quotient coset of `of R ι G f i x` to the `i`-th stage
representative of the coset `Submodule.Quotient.mk x` in `G i ⧸ N i`. -/
@[simp, grind =]
theorem quotientLinearEquiv_mk_of
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    (i : ι) (x : G i) :
    quotientLinearEquiv hN (Submodule.Quotient.mk (of R ι G f i x)) =
      of R ι (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) i
        (Submodule.Quotient.mk x) := by
  simp [quotientLinearEquiv, quotientToDirectLimit]

/-- The inverse of `quotientLinearEquiv hN` sends the `i`-th stage representative of
`Submodule.Quotient.mk x` to the quotient coset of `of R ι G f i x`. -/
@[simp, grind =]
theorem quotientLinearEquiv_symm_of_mk
    {N : ∀ i, Submodule R (G i)}
    (hN : ∀ i j (hij : i ≤ j), N i ≤ (N j).comap (f i j hij))
    (i : ι) (x : G i) :
    (quotientLinearEquiv hN).symm
      (of R ι (fun i ↦ G i ⧸ N i)
        (fun i j hij ↦ Submodule.mapQ (N i) (N j) (f i j hij) (hN i j hij)) i
        (Submodule.Quotient.mk x)) =
      Submodule.Quotient.mk (of R ι G f i x) := by
  simp [quotientLinearEquiv, directLimitToQuotient]

end QuotientEquiv

section ExactWitnesses

private instance instDirectedSystemConstInt :
    DirectedSystem (fun _ : ℕ ↦ ℤ)
      (fun _ _ (_ : _ ≤ _) ↦ (LinearMap.id : ℤ →ₗ[ℤ] ℤ)) where
  map_self _ _ := rfl
  map_map _ _ _ _ _ _ := rfl

private lemma constInt_of_one_ne_zero :
    of ℤ ℕ (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ LinearMap.id) 0 (1 : ℤ) ≠ 0 := by
  intro h0
  have h1 :
      lift ℤ ℕ (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ LinearMap.id)
        (fun _ ↦ LinearMap.id) (fun _ _ _ _ ↦ rfl)
        (of ℤ ℕ (fun _ : ℕ ↦ ℤ) (fun _ _ _ ↦ LinearMap.id) 0 (1 : ℤ)) = 0 := by
    rw [h0, map_zero]
  simp at h1

/-- Active exactness witness over the directed preorder `ℕ` on the constant `ℤ`-module system
`0 → ℤ →(·2) ℤ → ℤ ⧸ (2 • ⊤) → 0`: the colimit and quotient modules are nontrivial, the induced
colimit map of multiplication by `2` is injective, the induced quotient projection is surjective,
and the induced colimit pair is exact. -/
private theorem intMulTwo_exact_witness :
    let fId : ∀ i j : ℕ, i ≤ j → ℤ →ₗ[ℤ] ℤ := fun _ _ _ ↦ LinearMap.id
    let twoZ : Submodule ℤ ℤ := (2 : ℤ) • (⊤ : Submodule ℤ ℤ)
    let fQuot : ∀ i j : ℕ, i ≤ j → (ℤ ⧸ twoZ) →ₗ[ℤ] (ℤ ⧸ twoZ) :=
      fun _ _ _ ↦ Submodule.mapQ twoZ twoZ LinearMap.id le_rfl
    let mulTwoMap :=
      map (f := fId) (f' := fId)
        (fun _ : ℕ ↦ LinearMap.lsmul ℤ ℤ (2 : ℤ)) (fun _ _ _ ↦ rfl)
    let mkQMap :=
      map (f := fId) (f' := fQuot)
        (fun _ : ℕ ↦ twoZ.mkQ) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)
    Nontrivial (_root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ) fId) ∧
      Nontrivial (_root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ) fId ⧸
        ⨆ n : ℕ, twoZ.map (of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId n)) ∧
      Nontrivial (_root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ ⧸ twoZ) fQuot) ∧
      Function.Injective mulTwoMap ∧
      Function.Surjective mkQMap ∧
      Function.Exact mulTwoMap mkQMap := by
  intro fId twoZ fQuot mulTwoMap mkQMap
  have hnotmem : (1 : ℤ) ∉ twoZ := by
    change (1 : ℤ) ∉ (2 : ℤ) • (⊤ : Submodule ℤ ℤ)
    rw [Submodule.mem_smul_pointwise_iff_exists]
    rintro ⟨k, -, hk⟩
    simp only [smul_eq_mul] at hk
    omega
  have hcoset_ne :
      (Submodule.Quotient.mk
        (of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ)) :
          _root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ) fId ⧸
            ⨆ n : ℕ, twoZ.map (of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId n)) ≠ 0 := by
    rw [ne_eq, Submodule.Quotient.mk_eq_zero,
      of_mem_iSup_map_iff (N := fun _ : ℕ ↦ twoZ) (fun _ _ _ ↦ le_rfl)]
    rintro ⟨_, _, hmem⟩
    exact hnotmem hmem
  have hnt_quot :
      Nontrivial (_root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ) fId ⧸
        ⨆ n : ℕ, twoZ.map (of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId n)) :=
    ⟨_, 0, hcoset_ne⟩
  have hnt_colim_quot : Nontrivial (_root_.Module.DirectLimit (fun _ : ℕ ↦ ℤ ⧸ twoZ) fQuot) :=
    (quotientLinearEquiv (G := fun _ : ℕ ↦ ℤ) (f := fId)
      (N := fun _ : ℕ ↦ twoZ) (fun _ _ _ ↦ le_rfl)).symm.toEquiv.nontrivial
  let _ : DirectedSystem (fun _ : ℕ ↦ ℤ ⧸ twoZ) (fQuot · · ·) :=
    instDirectedSystemMapQ (G := fun _ : ℕ ↦ ℤ) (f := fId)
      (N := fun _ : ℕ ↦ twoZ) (fun _ _ _ ↦ le_rfl)
  refine ⟨⟨_, 0, constInt_of_one_ne_zero⟩, hnt_quot, hnt_colim_quot, ?_, ?_, ?_⟩
  · exact map_injective (f := fId) (f' := fId)
      (fun _ : ℕ ↦ LinearMap.lsmul ℤ ℤ (2 : ℤ)) (fun _ _ _ ↦ rfl)
      fun _ ↦ LinearMap.lsmul_injective (by decide : (2 : ℤ) ≠ 0)
  · exact map_surjective (f := fId) (f' := fQuot)
      (fun _ : ℕ ↦ twoZ.mkQ) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl)
      fun _ ↦ Submodule.mkQ_surjective twoZ
  · refine exact_map (f := fId) (f' := fId) (f'' := fQuot)
      (fun _ : ℕ ↦ LinearMap.lsmul ℤ ℤ (2 : ℤ)) (fun _ _ _ ↦ rfl)
      (fun _ : ℕ ↦ twoZ.mkQ) (fun _ _ _ ↦ LinearMap.ext fun _ ↦ rfl) fun _ ↦ ?_
    rw [LinearMap.exact_iff, Submodule.ker_mkQ]
    ext m
    simp [twoZ, Submodule.mem_smul_pointwise_iff_exists]

/-- Non-exactness witness over the directed preorder `ℕ` on the constant `ℤ`-module system:
for the stagewise zero maps `0 : ℤ →ₗ[ℤ] ℤ`, the nonzero element `of ℤ ℕ _ _ 0 1` lies in the
kernel of `map 0 _` outside the range of `map 0 _`, so the induced colimit pair is not exact. -/
private theorem intZero_not_exact_witness :
    let fId : ∀ i j : ℕ, i ≤ j → ℤ →ₗ[ℤ] ℤ := fun _ _ _ ↦ LinearMap.id
    let zeroMap := map (f := fId) (f' := fId) (fun _ : ℕ ↦ (0 : ℤ →ₗ[ℤ] ℤ)) (fun _ _ _ ↦ rfl)
    of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ) ≠ 0 ∧
      of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ) ∈ LinearMap.ker zeroMap ∧
      of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ) ∉ LinearMap.range zeroMap ∧
      ¬ Function.Exact zeroMap zeroMap := by
  intro fId zeroMap
  have hzero : zeroMap = 0 :=
    hom_ext fun _ ↦ LinearMap.ext fun _ ↦ by simp [zeroMap]
  have hker : of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ) ∈ LinearMap.ker zeroMap := by
    simp [hzero]
  have hrange : of ℤ ℕ (fun _ : ℕ ↦ ℤ) fId 0 (1 : ℤ) ∉ LinearMap.range zeroMap := by
    rw [hzero, LinearMap.range_zero, Submodule.mem_bot]
    exact constInt_of_one_ne_zero
  refine ⟨constInt_of_one_ne_zero, hker, hrange, fun hexact ↦ hrange ?_⟩
  rwa [← LinearMap.exact_iff.mp hexact]

/-- Active exactness and non-exactness witness for directed colimits of additive commutative
monoids on the constant system `ℕ → ℕ`: the induced colimit pair `(0, id)` is exact whereas
`(0, 0)` is not exact. -/
private theorem addCommMonoid_nat_exact_witness :
    let fId : ∀ i j : ℕ, i ≤ j → ℕ →+ ℕ := fun _ _ _ ↦ AddMonoidHom.id ℕ
    let zeroHom : ∀ _ : ℕ, ℕ →+ ℕ := fun _ ↦ 0
    let idHom : ∀ _ : ℕ, ℕ →+ ℕ := fun _ ↦ AddMonoidHom.id ℕ
    Function.Exact
      (_root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) zeroHom (fun _ _ _ ↦ rfl))
      (_root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) idHom (fun _ _ _ ↦ rfl)) ∧
    ¬ Function.Exact
      (_root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) zeroHom (fun _ _ _ ↦ rfl))
      (_root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) zeroHom (fun _ _ _ ↦ rfl)) := by
  intro fId zeroHom idHom
  let _ : DirectedSystem (fun _ : ℕ ↦ ℕ) (fId · · ·) :=
    { map_self := fun _ _ ↦ rfl, map_map := fun _ _ _ _ _ _ ↦ rfl }
  refine ⟨PaperLib.AddCommGroup.DirectLimit.exact_map (f := fId) (f' := fId) (f'' := fId)
    zeroHom (fun _ _ _ ↦ rfl) idHom (fun _ _ _ ↦ rfl)
    fun _ y ↦ ⟨fun hy ↦ ⟨0, hy.symm⟩, by rintro ⟨_, rfl⟩; rfl⟩, fun hexact ↦ ?_⟩
  obtain ⟨z, hz⟩ :=
    (hexact (_root_.AddCommGroup.DirectLimit.of (fun _ : ℕ ↦ ℕ) fId 0 1)).mp (by
      change _root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) zeroHom
        (fun _ _ _ ↦ rfl) (_root_.AddCommGroup.DirectLimit.of (fun _ : ℕ ↦ ℕ) fId 0 1) = 0
      simp [zeroHom])
  have hz0 :
      _root_.AddCommGroup.DirectLimit.map (f := fId) (f' := fId) zeroHom
        (fun _ _ _ ↦ rfl) z = 0 := by
    induction z using _root_.AddCommGroup.DirectLimit.induction_on with
    | ih i x => simp [zeroHom]
  have h10 : _root_.AddCommGroup.DirectLimit.of (fun _ : ℕ ↦ ℕ) fId 0 1 = 0 := hz.symm.trans hz0
  have h1 :
      _root_.AddCommGroup.DirectLimit.lift (fun _ : ℕ ↦ ℕ) fId ℕ
        (fun _ ↦ AddMonoidHom.id ℕ) (fun _ _ _ _ ↦ rfl)
        (_root_.AddCommGroup.DirectLimit.of (fun _ : ℕ ↦ ℕ) fId 0 1) = 0 := by
    rw [h10, map_zero]
  simp at h1

end ExactWitnesses

end Module.DirectLimit

end PaperLib
