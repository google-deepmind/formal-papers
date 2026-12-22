module

public import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
public import Mathlib.RingTheory.DualNumber
public import TauCeti.Algebra.DualNumber.Basic
public import TauCeti.AlgebraicGeometry.Chow.Basic
public import TauCeti.AlgebraicGeometry.Morphisms.PureRelativeDimension

import Mathlib.RingTheory.RamificationInertia.Basic
import TauCeti.AlgebraicGeometry.AlgebraicCycle.OverField
import TauCeti.AlgebraicGeometry.Morphisms.StalkMap
import TauCeti.AlgebraicGeometry.Noetherian
import TauCeti.AlgebraicGeometry.ResidueDegree
import TauCeti.RingTheory.Length

/-!
# Open Restriction, Fiber Multiplicities, Flat Pullback, and Finite Flat Push-Pull

Open immersions and flat morphisms pull algebraic cycles back contravariantly by weighting generic
points of irreducible fiber components by the lengths of their Artinian fiber local rings:
1. **Open restriction**: `openPullback j`, support/kernel characterizations, disjoint closed
   pushforwards, `extendByZero j` for quasi-compact `U`, and principal-cycle compatibility `div r`.
2. **Flat pullback**: `fiberMaximalIdeal`, `fiberMultiplicity`, Artinianity/positivity on locally
   Noetherian sources, `flatPullback f`, open-immersion agreement, and `Chow.cyclesFlatPullback`.
3. **Finite flat push-pull and witnesses**: the fiberwise rank formula, constant-rank push-pull
   `map f height height (flatPullback f c) = r • c`, ramified `Spec (DualNumber k) ⟶ Spec k`, and
   positive/zero witnesses on `Spec k[X] ⟶ Spec k`.

## Main declarations
- `AlgebraicGeometry.AlgebraicCycle.openPullback`, `AlgebraicGeometry.AlgebraicCycle.extendByZero`,
  `AlgebraicGeometry.AlgebraicCycle.openPullback_div`.
- `AlgebraicGeometry.Scheme.Hom.fiberMaximalIdeal`,
  `AlgebraicGeometry.Scheme.Hom.fiberMultiplicity`, `AlgebraicGeometry.AlgebraicCycle.flatPullback`,
  `TauCeti.AlgebraicGeometry.Chow.cyclesFlatPullback`.
- `AlgebraicGeometry.Scheme.Hom.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank`,
  `AlgebraicGeometry.AlgebraicCycle.map_height_flatPullback`,
  `AlgebraicGeometry.specDualNumberProj`,
  `AlgebraicGeometry.exists_nontrivial_fiberMultiplicity_pos_and_eq_zero`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry Topology TopologicalSpace IsLocalRing

universe u

/-! ### 1. Open-immersion pullback and extension by zero -/

namespace AlgebraicGeometry.AlgebraicCycle

section OpenPullback

variable {U X Y : Scheme.{u}} {R : Type*} [AddCommMonoid R]

/-- Contravariant restriction `j^* : Z(X; R) →+ Z(U; R)` of algebraic cycles along an open
immersion `j : U ⟶ X`, defined pointwise by `(openPullback j c) u = c (j u)`. -/
def openPullback (j : U ⟶ X) [IsOpenImmersion j] : AlgebraicCycle X R →+ AlgebraicCycle U R where
  toFun c :=
    { toFun u := c (j u)
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' u _ :=
        let ⟨W, hW, hfin⟩ := c.supportLocallyFiniteWithinDomain (j u) (Set.mem_univ _)
        ⟨j ⁻¹' W, j.continuous.continuousAt.preimage_mem_nhds hW,
          (hfin.preimage j.isOpenEmbedding.injective.injOn).subset fun _ hv ↦ hv⟩ }
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- Pointwise defining formula for `AlgebraicCycle.openPullback`. -/
@[simp, grind =] theorem openPullback_apply (j : U ⟶ X) [IsOpenImmersion j]
    (c : AlgebraicCycle X R) (u : U) : openPullback j c u = c (j u) := by rfl

/-- The support of `openPullback j c` is the preimage `j ⁻¹' c.support`. -/
theorem support_openPullback (j : U ⟶ X) [IsOpenImmersion j] (c : AlgebraicCycle X R) :
    (openPullback j c).support = j ⁻¹' c.support := by rfl

/-- Open restriction along the identity morphism is the identity homomorphism. -/
@[simp] theorem openPullback_id :
    openPullback (R := R) (𝟙 X) = AddMonoidHom.id (AlgebraicCycle X R) := by ext; rfl

/-- Contravariant functoriality of `openPullback` along composable open immersions. -/
theorem openPullback_comp (j : U ⟶ X) (j' : X ⟶ Y) [IsOpenImmersion j] [IsOpenImmersion j'] :
    openPullback (R := R) (j ≫ j') = (openPullback j).comp (openPullback j') := by ext; rfl

/-- Applied form of `openPullback_comp`. -/
theorem openPullback_comp_apply (j : U ⟶ X) (j' : X ⟶ Y) [IsOpenImmersion j]
    [IsOpenImmersion j'] (c : AlgebraicCycle Y R) :
    openPullback (j ≫ j') c = openPullback j (openPullback j' c) := by rfl

/-- When the coefficient monoid `R` is preordered, `openPullback j` is monotone. -/
@[gcongr] theorem openPullback_mono [Preorder R] (j : U ⟶ X) [IsOpenImmersion j]
    {c₁ c₂ : AlgebraicCycle X R} (h : c₁ ≤ c₂) :
    openPullback j c₁ ≤ openPullback j c₂ := fun u ↦ h (j u)

/-- A cycle `c` on `X` restricts to zero on `U` along `j` iff `c.support ⊆ (Set.range j)ᶜ`. -/
theorem openPullback_eq_zero_iff (j : U ⟶ X) [IsOpenImmersion j] {c : AlgebraicCycle X R} :
    openPullback j c = 0 ↔ c.support ⊆ (Set.range j)ᶜ :=
  DFunLike.ext_iff.trans ⟨fun h _ hx ⟨u, hu⟩ ↦ hx (hu ▸ h u),
    fun h u ↦ Classical.byContradiction fun hu ↦ h hu ⟨u, rfl⟩⟩

end OpenPullback

/-- Kernel membership characterization for `openPullback j` with group coefficients. -/
theorem mem_ker_openPullback_iff {U X : Scheme.{u}} {R : Type*} [AddCommGroup R]
    (j : U ⟶ X) [IsOpenImmersion j] {c : AlgebraicCycle X R} :
    c ∈ (openPullback (R := R) j).ker ↔ c.support ⊆ (Set.range j)ᶜ :=
  AddMonoidHom.mem_ker.trans (openPullback_eq_zero_iff j)

/-- Disjoint closed-immersion pushforwards restrict to zero under `openPullback j`. -/
theorem openPullback_map_height_of_disjoint {Z U X : Scheme.{u}} {R : Type*} [Semiring R]
    (i : Z ⟶ X) [IsClosedImmersion i] (j : U ⟶ X) [IsOpenImmersion j]
    (h : Disjoint (Set.range i) (Set.range j)) (cZ : AlgebraicCycle Z R) :
    openPullback j (map i Order.height Order.height cZ) = 0 :=
  (openPullback_eq_zero_iff j).mpr
    ((support_map_subset_range i Order.height Order.height cZ).trans h.subset_compl_right)

section ExtendByZero

/-- Every algebraic cycle on a quasi-compact scheme has finite support. -/
theorem finite_support_of_compactSpace {U : Scheme.{u}} [CompactSpace U] {R : Type*} [Zero R]
    (c : AlgebraicCycle U R) : c.support.Finite := c.finite_support

variable {U X : Scheme.{u}} [CompactSpace U] {R : Type*} [AddCommMonoid R]

/-- Extension by zero `j_! : Z(U; R) →+ Z(X; R)` of algebraic cycles along `j : U ⟶ X` from a
quasi-compact scheme `U`, choosing a preimage value on `Set.range j` and `0` outside. -/
noncomputable def extendByZero (j : U ⟶ X) : AlgebraicCycle U R →+ AlgebraicCycle X R where
  toFun c :=
    { toFun x := by classical exact if hx : x ∈ Set.range j then c hx.choose else 0
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' _ _ := by
        classical
        refine ⟨Set.univ, Filter.univ_mem, (c.finite_support.image j).subset fun x ⟨_, hx⟩ ↦ ?_⟩
        simp only [Function.mem_support, ne_eq] at hx
        split_ifs at hx with hmem
        · exact ⟨hmem.choose, hx, hmem.choose_spec⟩
        · exact False.elim (hx rfl) }
  map_zero' := by
    classical
    ext x; change (if hx : x ∈ Set.range j then (0 : AlgebraicCycle U R) hx.choose else 0) = 0
    split_ifs <;> rfl
  map_add' c₁ c₂ := by
    classical
    ext x; change (if hx : x ∈ Set.range j then (c₁ + c₂) hx.choose else 0) =
      (if hx : x ∈ Set.range j then c₁ hx.choose else 0) +
        if hx : x ∈ Set.range j then c₂ hx.choose else 0
    split_ifs; · rfl
    · exact (add_zero 0).symm

/-- Pointwise defining formula for `AlgebraicCycle.extendByZero`. -/
theorem extendByZero_def (j : U ⟶ X) (c : AlgebraicCycle U R) (x : X) :
    let _ := Classical.propDecidable (x ∈ Set.range j)
    extendByZero j c x = if hx : x ∈ Set.range j then c hx.choose else 0 := by rfl

@[simp, grind =] theorem extendByZero_apply_apply (j : U ⟶ X) [IsOpenImmersion j]
    (c : AlgebraicCycle U R) (u : U) : extendByZero j c (j u) = c u := by
  classical
  rw [extendByZero_def]; split_ifs with h
  · exact congrArg c (j.isOpenEmbedding.injective h.choose_spec)
  · exact False.elim (h ⟨u, rfl⟩)

/-- Outside `Set.range j`, `extendByZero j c` evaluates to `0`. -/
theorem extendByZero_apply_of_notMem_range (j : U ⟶ X) (c : AlgebraicCycle U R) {x : X}
    (hx : x ∉ Set.range j) : extendByZero j c x = 0 := by
  classical
  rw [extendByZero_def]; split_ifs; rfl

/-- Along an open immersion `j`, the support of `extendByZero j c` is `j '' c.support`. -/
theorem support_extendByZero (j : U ⟶ X) [IsOpenImmersion j] (c : AlgebraicCycle U R) :
    (extendByZero j c).support = j '' c.support := by
  ext x; by_cases hx : x ∈ Set.range j
  · obtain ⟨u, rfl⟩ := hx; simp [j.isOpenEmbedding.injective.eq_iff]
  · simp only [Function.mem_support, extendByZero_apply_of_notMem_range j c hx, ne_eq,
      not_true_eq_false, Set.mem_image, false_iff, not_exists, not_and]
    exact fun u _ hu ↦ hx ⟨u, hu⟩

/-- Restricting `extendByZero j c` back to `U` along `j` recovers `c`. -/
@[simp, grind =] theorem openPullback_extendByZero (j : U ⟶ X) [IsOpenImmersion j]
    (c : AlgebraicCycle U R) : openPullback j (extendByZero j c) = c := by ext u; simp

/-- When `U` is quasi-compact, `openPullback j : Z(X; R) → Z(U; R)` is surjective. -/
theorem openPullback_surjective (j : U ⟶ X) [IsOpenImmersion j] :
    Function.Surjective (openPullback (R := R) j) :=
  Function.RightInverse.surjective (openPullback_extendByZero j)

end ExtendByZero

/-- Along a dominant open immersion `j : U ⟶ X` of locally Noetherian integral schemes, open
restriction commutes with taking principal cycles of nonzero rational functions. -/
@[simp] theorem openPullback_div {U X : Scheme.{u}} [IsIntegral U] [IsIntegral X]
    [IsLocallyNoetherian U] [IsLocallyNoetherian X] (j : U ⟶ X) [IsOpenImmersion j]
    [IsDominant j] (r : X.functionFieldˣ) :
    openPullback j (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div
        (Units.map j.functionFieldMap.hom.toMonoidHom r) := by
  ext u; rw [openPullback_apply, TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply,
    TauCeti.AlgebraicGeometry.AlgebraicCycle.div_apply, Units.coe_map]
  exact (TauCeti.AlgebraicGeometry.Scheme.ord_functionFieldMap j (r : X.functionField) u).symm

/-- For any open immersion `j : U ⟶ X` from a nonempty scheme `U` into a locally Noetherian
integral scheme `X`, `U` is integral and locally Noetherian, `j` is dominant, and `openPullback j`
sends `div r` to `div (j^* r)`. -/
theorem openPullback_div_of_nonempty {U X : Scheme.{u}} [IsIntegral X] [IsLocallyNoetherian X]
    [Nonempty U] (j : U ⟶ X) [IsOpenImmersion j] (r : X.functionFieldˣ) :
    let _ := isIntegral_of_isOpenImmersion j
    let _ := LocallyOfFiniteType.isLocallyNoetherian j
    let _ := @isDominant_iff_genericPoint_eq U X j.isOpenEmbedding.irreducibleSpace inferInstance j
      |>.mpr (genericPoint_eq_of_isOpenImmersion j)
    openPullback j (TauCeti.AlgebraicGeometry.AlgebraicCycle.div r) =
      TauCeti.AlgebraicGeometry.AlgebraicCycle.div
        (Units.map j.functionFieldMap.hom.toMonoidHom r) :=
  let _ := isIntegral_of_isOpenImmersion j
  let _ := LocallyOfFiniteType.isLocallyNoetherian j
  let _ := @isDominant_iff_genericPoint_eq U X j.isOpenEmbedding.irreducibleSpace inferInstance j
    |>.mpr (genericPoint_eq_of_isOpenImmersion j)
  openPullback_div j r

end AlgebraicGeometry.AlgebraicCycle

/-! ### 2. Fiber maximal ideals, fiber multiplicities, and Artinian fiber local rings -/

namespace AlgebraicGeometry.Scheme.Hom

variable {X Y : Scheme.{u}}

/-- The ideal `𝔪_{f(x)} 𝒪_{X,x}` of `𝒪_{X,x}` generated by the maximal ideal of `𝒪_{Y,f(x)}`. -/
noncomputable def fiberMaximalIdeal (f : X ⟶ Y) (x : X) : Ideal (X.presheaf.stalk x) :=
  (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom

/-- Defining equation for `Scheme.Hom.fiberMaximalIdeal`. -/
theorem fiberMaximalIdeal_def (f : X ⟶ Y) (x : X) :
    f.fiberMaximalIdeal x = (maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom := by rfl

/-- The fiber maximal ideal is contained in the maximal ideal of `𝒪_{X,x}`. -/
theorem fiberMaximalIdeal_le_maximalIdeal (f : X ⟶ Y) (x : X) :
    f.fiberMaximalIdeal x ≤ maximalIdeal (X.presheaf.stalk x) := by
  rw [fiberMaximalIdeal_def, Ideal.map_le_iff_le_comap]; intro a ha
  rw [Ideal.mem_comap, mem_maximalIdeal, mem_nonunits_iff]
  exact fun hu ↦ (mem_maximalIdeal _).mp ha (IsLocalHom.map_nonunit _ hu)

/-- The `𝒪_{X,x}`-module length of `𝒪_{X,x} ⧸ f.fiberMaximalIdeal x` is strictly positive. -/
theorem length_quotient_fiberMaximalIdeal_pos (f : X ⟶ Y) (x : X) :
    0 < Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) := by
  rw [Module.length_pos_iff, Submodule.Quotient.nontrivial_iff]
  exact ne_top_of_le_ne_top (maximalIdeal.isMaximal _).ne_top
    (f.fiberMaximalIdeal_le_maximalIdeal x)

/-- The fiber multiplicity `m_f(x)` of `f : X ⟶ Y` at `x : X`: at specialization-maximal points of
`f ⁻¹' {f x}`, the `toNat` of the `𝒪_{X,x}`-length of `𝒪_{X,x} ⧸ f.fiberMaximalIdeal x`, and `0`
otherwise. -/
noncomputable def fiberMultiplicity (f : X ⟶ Y) (x : X) : ℕ := by
  classical
  exact if Maximal (fun z : X ↦ f z = f x) x then
    (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x)).toNat else 0

/-- Defining equation for `Scheme.Hom.fiberMultiplicity`. -/
theorem fiberMultiplicity_def (f : X ⟶ Y) (x : X) :
    let _ := Classical.propDecidable (Maximal (fun z : X ↦ f z = f x) x)
    f.fiberMultiplicity x = if Maximal (fun z : X ↦ f z = f x) x then
      (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x)).toNat
    else 0 := by rfl

/-- Value of `f.fiberMultiplicity x` when `x` is specialization-maximal in `f ⁻¹' {f x}`. -/
theorem fiberMultiplicity_of_maximal (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    f.fiberMultiplicity x =
      (Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x)).toNat := by
  classical
  rw [fiberMultiplicity_def]; exact ite_eq_left_iff.mpr fun h ↦ absurd hx h

/-- At non-maximal points of `f ⁻¹' {f x}`, `f.fiberMultiplicity x` vanishes. -/
@[simp] theorem fiberMultiplicity_of_not_maximal (f : X ⟶ Y) {x : X}
    (hx : ¬ Maximal (fun z : X ↦ f z = f x) x) : f.fiberMultiplicity x = 0 := by
  classical
  rw [fiberMultiplicity_def]; exact ite_eq_right_iff.mpr fun h ↦ absurd h hx

/-- Every point of an open immersion `f : X ⟶ Y` has fiber multiplicity `1`. -/
@[simp] theorem fiberMultiplicity_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] (x : X) :
    f.fiberMultiplicity x = 1 := by
  have hmax : Maximal (fun z : X ↦ f z = f x) x :=
    ⟨rfl, fun _ hfz _ ↦ le_of_eq (f.isOpenEmbedding.injective hfz)⟩
  rw [f.fiberMultiplicity_of_maximal hmax, fiberMaximalIdeal_def,
    f.map_maximalIdeal_stalkMap_of_formallyUnramified x,
    Ideal.length_quotient_eq_one, ENat.toNat_one]

variable [IsLocallyNoetherian X]

/-- When `X` is locally Noetherian and `x` is specialization-maximal in `f ⁻¹' {f x}`, the fiber
local ring `𝒪_{X,x} ⧸ f.fiberMaximalIdeal x` is Artinian. -/
theorem isArtinianRing_quotient_fiberMaximalIdeal (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    IsArtinianRing (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) := by
  rw [isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]; intro Q hQ
  let mkQ := Ideal.Quotient.mk (f.fiberMaximalIdeal x)
  let P : Ideal (X.presheaf.stalk x) := Q.comap mkQ; have hP : P.IsPrime := hQ.comap mkQ
  let p : Spec (.of (X.presheaf.stalk x)) := ⟨P, hP⟩; let z : X := X.fromSpecStalk x p
  have hpspec : p ⤳ closedPoint (X.presheaf.stalk x) :=
    (PrimeSpectrum.le_iff_specializes p (closedPoint (X.presheaf.stalk x))).mp
      (le_maximalIdeal hP.ne_top)
  have hzspec : z ⤳ x := by
    simpa [z, Scheme.fromSpecStalk_closedPoint] using hpspec.map (X.fromSpecStalk x).continuous
  have hle_m : f.fiberMaximalIdeal x ≤ P := fun a ha ↦ by
    change mkQ a ∈ Q; rw [Ideal.Quotient.eq_zero_iff_mem.mpr ha]; exact Q.zero_mem
  have hmap_p : Spec.map (f.stalkMap x) p = closedPoint (Y.presheaf.stalk (f x)) :=
    PrimeSpectrum.ext (((maximalIdeal.isMaximal _).eq_of_le (hP.comap _).ne_top
      (Ideal.map_le_iff_le_comap.mp hle_m)).symm)
  have hfz : f z = f x := by
    change (X.fromSpecStalk x ≫ f) p = f x
    rw [← Scheme.SpecMap_stalkMap_fromSpecStalk f, Scheme.Hom.comp_apply, hmap_p,
      Scheme.fromSpecStalk_closedPoint]
  have hzeq : z = x := (hzspec.antisymm
    (Scheme.le_iff_specializes.mp (hx.2 hfz (Scheme.le_iff_specializes.mpr hzspec)))).eq
  have hpeq : p = closedPoint (X.presheaf.stalk x) :=
    (X.fromSpecStalk x).isEmbedding.injective (hzeq.trans Scheme.fromSpecStalk_closedPoint.symm)
  have hPmax : P.IsMaximal := by
    rw [show P = maximalIdeal (X.presheaf.stalk x) from congrArg PrimeSpectrum.asIdeal hpeq]
    exact maximalIdeal.isMaximal _
  have hQmap : P.map mkQ = Q := Ideal.map_comap_of_surjective mkQ Ideal.Quotient.mk_surjective Q
  exact hQmap ▸ (Ideal.map_eq_top_or_isMaximal_of_surjective mkQ Ideal.Quotient.mk_surjective
    hPmax).resolve_left fun htop ↦ hQ.ne_top (hQmap ▸ htop)

/-- When `X` is locally Noetherian and `x` is specialization-maximal in `f ⁻¹' {f x}`,
`𝒪_{X,x} ⧸ f.fiberMaximalIdeal x` has finite module length over `𝒪_{X,x}`. -/
theorem isFiniteLength_quotient_fiberMaximalIdeal (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    IsFiniteLength (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) := by
  have := f.isArtinianRing_quotient_fiberMaximalIdeal hx
  exact isFiniteLength_iff_isNoetherian_isArtinian.mpr
    ⟨inferInstance, isArtinian_of_surjective_algebraMap
      (R := X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) Ideal.Quotient.mk_surjective⟩

/-- When `X` is locally Noetherian and `x` is specialization-maximal in `f ⁻¹' {f x}`, the
`𝒪_{X,x}`-module length of `𝒪_{X,x} ⧸ f.fiberMaximalIdeal x` is strictly less than `⊤`. -/
theorem length_quotient_fiberMaximalIdeal_lt_top (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) < ⊤ :=
  lt_top_iff_ne_top.mpr
    (Module.length_ne_top_iff.mpr (f.isFiniteLength_quotient_fiberMaximalIdeal hx))

/-- At a specialization-maximal point `x` of `f ⁻¹' {f x}` on locally Noetherian `X`,
`(f.fiberMultiplicity x : ℕ∞)` equals the exact `𝒪_{X,x}`-length of the fiber local ring. -/
theorem coe_fiberMultiplicity_of_maximal (f : X ⟶ Y) {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    (f.fiberMultiplicity x : ℕ∞) =
      Module.length (X.presheaf.stalk x) (X.presheaf.stalk x ⧸ f.fiberMaximalIdeal x) := by
  rw [f.fiberMultiplicity_of_maximal hx,
    ENat.natCast_toNat (f.length_quotient_fiberMaximalIdeal_lt_top hx).ne]

/-- On locally Noetherian `X`, `f.fiberMultiplicity x > 0` iff `x` is maximal in `f ⁻¹' {f x}`. -/
@[simp] theorem fiberMultiplicity_pos_iff (f : X ⟶ Y) (x : X) :
    0 < f.fiberMultiplicity x ↔ Maximal (fun z : X ↦ f z = f x) x := by
  refine ⟨fun h ↦ Classical.byContradiction fun hn ↦
    lt_irrefl 0 (f.fiberMultiplicity_of_not_maximal hn ▸ h), fun hx ↦ ?_⟩
  rw [← ENat.natCast_lt_natCast, Nat.cast_zero, f.coe_fiberMultiplicity_of_maximal hx]
  exact f.length_quotient_fiberMaximalIdeal_pos x

/-- On locally Noetherian `X`, `f.fiberMultiplicity x = 0` iff `x` is not maximal in
`f ⁻¹' {f x}`. -/
@[simp] theorem fiberMultiplicity_eq_zero_iff (f : X ⟶ Y) (x : X) :
    f.fiberMultiplicity x = 0 ↔ ¬ Maximal (fun z : X ↦ f z = f x) x := by
  rw [← not_iff_not, ← ne_eq, ← Nat.pos_iff_ne_zero, fiberMultiplicity_pos_iff, not_not]

private theorem finite_maximal_preimage_inter_affineOpen (f : X ⟶ Y) (U : X.Opens)
    (hU : IsAffineOpen U) (y : Y) :
    ({x : X | x ∈ U ∧ f x = y ∧ Maximal (fun z : X ↦ f z = y) x}).Finite := by
  by_cases hX : Nonempty X
  · obtain ⟨x₀⟩ := hX
    have : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    have : NoetherianSpace (U : Set X) := noetherianSpace_of_isAffineOpen U hU
    let Z : Scheme.{u} := ((f.fiberι y) ⁻¹ᵁ U).toScheme
    let jZ : Z ⟶ X := ((f.fiberι y) ⁻¹ᵁ U).ι ≫ f.fiberι y
    have : NoetherianSpace Z := (IsEmbedding.of_comp (jZ.continuous.subtype_mk fun z ↦ z.property)
      continuous_subtypeVal jZ.isEmbedding).isInducing.noetherianSpace
    have hfinC := NoetherianSpace.finite_irreducibleComponents (α := Z)
    classical
    refine (hfinC.image (fun C : Set Z ↦
      if hC : IsIrreducible C then jZ hC.genericPoint else x₀)).subset ?_
    rintro x ⟨hxU, hxy, hxmax⟩
    let w₀ : f.fiber y := (f.fiberHomeo y).symm ⟨x, hxy⟩
    have hw₀ : f.fiberι y w₀ = x := f.fiberι_fiberHomeo_symm y ⟨x, hxy⟩
    have hw₀U : w₀ ∈ (f.fiberι y) ⁻¹ᵁ U := by change f.fiberι y w₀ ∈ U; rwa [hw₀]
    let z₀ : Z := ⟨w₀, hw₀U⟩
    obtain ⟨C, hC, hzC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _
      (isIrreducible_singleton (x := z₀))
    have hgenC : closure {hC.1.genericPoint} = C := hC.1.isGenericPoint_genericPoint_closure.trans
      (isClosed_of_mem_irreducibleComponents C hC).closure_eq
    have hspecZ : hC.1.genericPoint ⤳ z₀ :=
      specializes_iff_mem_closure.mpr (hgenC.symm ▸ hzC (Set.mem_singleton z₀))
    have hjz₀ : jZ z₀ = x := hw₀
    have hspecX : jZ hC.1.genericPoint ⤳ x := hjz₀ ▸ hspecZ.map jZ.continuous
    have hfj : f (jZ hC.1.genericPoint) = y :=
      Set.mem_singleton_iff.mp ((f.range_fiberι y ▸ ⟨_, rfl⟩ : _ ∈ f ⁻¹' {y}))
    have hjeq : jZ hC.1.genericPoint = x := (hspecX.antisymm
      (Scheme.le_iff_specializes.mp (hxmax.2 hfj (Scheme.le_iff_specializes.mpr hspecX)))).eq
    exact ⟨C, hC, (dite_eq_left_iff.mpr fun hn ↦ absurd hC.1 hn).trans hjeq⟩
  · have : IsEmpty X := not_nonempty_iff.mp hX; exact Set.toFinite _

end AlgebraicGeometry.Scheme.Hom

/-! ### 3. Flat pullback of algebraic cycles and pure relative dimension shift -/

namespace AlgebraicGeometry.AlgebraicCycle

variable {X Y : Scheme.{u}} [IsLocallyNoetherian X] {R : Type*} [AddCommMonoid R]

/-- Contravariant flat pullback `f^* : Z(Y; R) →+ Z(X; R)` of cycles along `f : X ⟶ Y` with
locally Noetherian source, given by `(flatPullback f c) x = f.fiberMultiplicity x • c (f x)`. -/
noncomputable def flatPullback (f : X ⟶ Y) : AlgebraicCycle Y R →+ AlgebraicCycle X R where
  toFun c :=
    { toFun x := f.fiberMultiplicity x • c (f x)
      supportWithinDomain' := Set.subset_univ _
      supportLocallyFiniteWithinDomain' z _ := by
        obtain ⟨V, hV, hfinV⟩ := c.supportLocallyFiniteWithinDomain (f z) (Set.mem_univ _)
        obtain ⟨_, ⟨U, hU, rfl⟩, hzU, -⟩ :=
          X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
        refine ⟨(U : Set X) ∩ f ⁻¹' V, Filter.inter_mem (U.isOpen.mem_nhds hzU)
          (f.continuous.continuousAt.preimage_mem_nhds hV),
          (hfinV.biUnion fun y _ ↦ f.finite_maximal_preimage_inter_affineOpen U hU y).subset ?_⟩
        rintro x ⟨⟨hxU, hxV⟩, hxsupp⟩; simp only [Function.mem_support, ne_eq] at hxsupp
        exact Set.mem_biUnion ⟨hxV, fun hc0 ↦ hxsupp (by rw [hc0, smul_zero])⟩
          ⟨hxU, rfl, (f.fiberMultiplicity_pos_iff x).mp
            (Nat.pos_iff_ne_zero.mpr fun hm ↦ hxsupp (by rw [hm, zero_smul]))⟩ }
  map_zero' := by ext x; exact smul_zero (f.fiberMultiplicity x)
  map_add' c₁ c₂ := by ext x; exact smul_add (f.fiberMultiplicity x) (c₁ (f x)) (c₂ (f x))

/-- Pointwise defining formula for `AlgebraicCycle.flatPullback`. -/
@[simp, grind =] theorem flatPullback_apply (f : X ⟶ Y) (c : AlgebraicCycle Y R) (x : X) :
    flatPullback f c x = f.fiberMultiplicity x • c (f x) := by rfl

/-- The support of `flatPullback f c` is contained in `f ⁻¹' c.support`. -/
theorem support_flatPullback_subset (f : X ⟶ Y) (c : AlgebraicCycle Y R) :
    (flatPullback f c).support ⊆ f ⁻¹' c.support := fun x hx hc0 ↦
  hx (by rw [flatPullback_apply, hc0, smul_zero])

/-- Along an open immersion `f : X ⟶ Y` with locally Noetherian source, `flatPullback f` agrees
with `openPullback f`. -/
theorem flatPullback_eq_openPullback (f : X ⟶ Y) [IsOpenImmersion f] :
    flatPullback (R := R) f = openPullback f := by ext c x; simp

/-- Flat pullback along the identity morphism is the identity homomorphism. -/
@[simp] theorem flatPullback_id :
    flatPullback (R := R) (𝟙 X) = AddMonoidHom.id (AlgebraicCycle X R) := by
  rw [flatPullback_eq_openPullback, openPullback_id]

/-- When `R` is an ordered additive commutative monoid, `flatPullback f` is monotone. -/
@[gcongr] theorem flatPullback_mono [PartialOrder R] [IsOrderedAddMonoid R] (f : X ⟶ Y)
    {c₁ c₂ : AlgebraicCycle Y R} (h : c₁ ≤ c₂) :
    flatPullback f c₁ ≤ flatPullback f c₂ := fun x ↦
  nsmul_le_nsmul_right (h (f x)) (f.fiberMultiplicity x)

end AlgebraicGeometry.AlgebraicCycle

namespace TauCeti.AlgebraicGeometry.Chow

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

private theorem height_eq_add_of_maximal_fiber (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f] {x : X}
    (hx : Maximal (fun z : X ↦ f z = f x) x) :
    Order.height x = Order.height (f x) + d := by
  have : LocallyOfFiniteType f := by
    have : LocallyOfFiniteType (f ≫ (Y ↘ Spec (.of k))) := by rw [comp_over]; infer_instance
    exact locallyOfFiniteType_of_comp f (Y ↘ Spec (.of k))
  let F : Scheme.{u} := f.fiber (f x)
  let _ : F.Over (Spec (.of (Y.residueField (f x)))) := f.fiberOverSpecResidueField (f x)
  have : LocallyOfFiniteType (F ↘ Spec (.of (Y.residueField (f x)))) :=
    inferInstanceAs (LocallyOfFiniteType (pullback.snd f (Y.fromSpecResidueField (f x))))
  let S : Scheme.{u} := Spec (.of (X.residueField x)); let p₀ : S := closedPoint (X.residueField x)
  let x' : F := f.asFiberHom x p₀; have hx'_eq : x' = f.asFiber x := f.asFiberHom_apply x p₀
  have hx'C : closure ({x'} : Set F) ∈ irreducibleComponents F := by
    refine ⟨isIrreducible_singleton.closure, fun Z hZ hsub ↦ ?_⟩
    obtain ⟨C, hC, hZC⟩ := exists_mem_irreducibleComponents_subset_of_isIrreducible _ hZ
    have hgenC : closure {hC.1.genericPoint} = C := hC.1.isGenericPoint_genericPoint_closure.trans
      (isClosed_of_mem_irreducibleComponents C hC).closure_eq
    have hx'mem : x' ∈ closure {hC.1.genericPoint} :=
      hgenC.symm ▸ hZC (hsub (subset_closure (Set.mem_singleton x')))
    have hspecX : f.fiberι (f x) hC.1.genericPoint ⤳ x := by
      have := (specializes_iff_mem_closure.mpr hx'mem).map (f.fiberι (f x)).continuous
      rwa [hx'_eq, f.fiberι_asFiber x] at this
    have hfy' : f (f.fiberι (f x) hC.1.genericPoint) = f x :=
      Set.mem_singleton_iff.mp ((f.range_fiberι (f x) ▸ ⟨_, rfl⟩ : _ ∈ f ⁻¹' {f x}))
    have heqX : f.fiberι (f x) hC.1.genericPoint = x := (hspecX.antisymm
      (Scheme.le_iff_specializes.mp (hx.2 hfy' (Scheme.le_iff_specializes.mpr hspecX)))).eq
    have heqF : hC.1.genericPoint = x' := (f.fiberι (f x)).isEmbedding.injective
      (heqX.trans ((f.fiberι_asFiber x).symm.trans (congrArg _ hx'_eq.symm)))
    exact (heqF ▸ hgenC) ▸ hZC
  have htrF_nat : (Algebra.trdeg (Y.residueField (f x)) (F.residueField x')).toNat = d := by
    exact_mod_cast (topologicalKrullDim_closure_singleton_eq_toNat_trdeg_residueField
      (Y.residueField (f x)) x').symm.trans (TauCeti.isPureDimensional_iff.mp
        (PureRelativeDimension.isPureDimensional_fiber f (f x)) _ hx'C)
  let _ : S.Over (Spec (.of (Y.residueField (f x)))) := ⟨Spec.map (f.residueFieldMap x)⟩
  have : (f.asFiberHom x).IsOver (Spec (.of (Y.residueField (f x)))) :=
    ⟨f.asFiberHom_fiberToSpecResidueField x⟩
  have hdeg_asFiber : (f.asFiberHom x).residueDegree p₀ = 1 := by
    have hcomp := Scheme.Hom.residueDegree_comp (f.asFiberHom x) (f.fiberι (f x)) p₀
    rw [f.asFiberHom_fiberι x,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (X.fromSpecResidueField x),
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks (f.fiberι (f x)), one_mul] at hcomp
    exact hcomp.symm
  let : Algebra (Y.residueField (f x)) (X.residueField x) := (f.residueFieldMap x).hom.toAlgebra
  have : IsScalarTower k (Y.residueField (f x)) (X.residueField x) :=
    IsScalarTower.of_algebraMap_eq fun c ↦ (f.residueFieldMap_algebraMap k x c).symm
  let : Algebra (F.residueField x') (S.residueField p₀) :=
    ((f.asFiberHom x).residueFieldMap p₀).hom.toAlgebra
  have : IsScalarTower (Y.residueField (f x)) (F.residueField x') (S.residueField p₀) :=
    IsScalarTower.of_algebraMap_eq fun c ↦
      ((f.asFiberHom x).residueFieldMap_algebraMap (Y.residueField (f x)) p₀ c).symm
  have : Module.Finite (F.residueField x') (S.residueField p₀) :=
    ((f.asFiberHom x).residueDegree_ne_zero_iff p₀).mp (by omega)
  let eS : S.residueField p₀ ≃ₐ[Y.residueField (f x)] X.residueField x :=
    AlgEquiv.ofCommutes (e := (Scheme.Spec.residueFieldIsoOfField p₀).commRingCatIsoToRingEquiv)
      fun c ↦ by
        have hc : algebraMap (Y.residueField (f x)) (S.residueField p₀) c =
            S.Γevaluation p₀ ((Spec.map (f.residueFieldMap x)).appTop
              ((Scheme.ΓSpecIso (.of (Y.residueField (f x)))).inv c)) := by
          rw [Scheme.algebraMap_residueField_eq_residue_comp_baseRingToStalk, RingHom.comp_apply,
            Scheme.residue_baseRingToStalk, Scheme.Modules.baseRingToGlobalSections_apply]; rfl
        have htot : (Scheme.ΓSpecIso (.of (Y.residueField (f x)))).inv ≫
            (Spec.map (f.residueFieldMap x)).appTop ≫ S.Γevaluation p₀ ≫
              (Scheme.Spec.residueFieldIsoOfField p₀).hom = f.residueFieldMap x := by
          have hhom : S.Γevaluation p₀ ≫ (Scheme.Spec.residueFieldIsoOfField p₀).hom =
              (Scheme.ΓSpecIso (.of (X.residueField x))).hom := by
            rw [Scheme.Spec.residueFieldIsoOfField, Iso.trans_hom, Iso.symm_hom, asIso_inv,
              IsIso.hom_inv_id_assoc]
          rw [hhom, Scheme.ΓSpecIso_naturality]
          exact Iso.inv_hom_id_assoc (Scheme.ΓSpecIso (Y.residueField (f x))) (f.residueFieldMap x)
        exact (congrArg (Scheme.Spec.residueFieldIsoOfField p₀).hom hc).trans congr($htot c)
  have htr_eq : Algebra.trdeg (Y.residueField (f x)) (X.residueField x) =
      Algebra.trdeg (Y.residueField (f x)) (F.residueField x') := by
    rw [← eS.trdeg_eq, ← trdeg_add_eq (Y.residueField (f x)) (F.residueField x')
      (A := S.residueField p₀), trdeg_eq_zero (R := F.residueField x'), add_zero]
  have hfin_X : Algebra.trdeg k (X.residueField x) < Cardinal.aleph0 := by
    obtain ⟨R, g, _, q, φ, hφ, hgx, hR⟩ := (X ↘ Spec (.of k)).exists_isOpenImmersion_finiteType x
    subst hgx; let := φ.hom.toAlgebra; have : Algebra.FiniteType k R := hR; have := q.isPrime
    rw [(g.residueFieldAlgEquivOfIsOpenImmersion φ hφ q).trdeg_eq]
    have hqt := lift_trdeg_add_eq k (R ⧸ q.asIdeal) q.asIdeal.ResidueField
    rw [trdeg_eq_zero (R := R ⧸ q.asIdeal), Cardinal.lift_zero, add_zero, Cardinal.lift_inj] at hqt
    exact hqt ▸ trdeg_lt_aleph0_of_finiteType
  have hsum := trdeg_add_eq k (Y.residueField (f x)) (A := X.residueField x)
  rw [height_eq_toNat_trdeg_residueField k x, height_eq_toNat_trdeg_residueField k (f x), ← hsum,
    Cardinal.toNat_add ((le_self_add.trans_eq hsum).trans_lt hfin_X)
      ((le_add_self.trans_eq hsum).trans_lt hfin_X), htr_eq, htrF_nat, Nat.cast_add]

/-- Along `f : X ⟶ Y` over `Spec k` of pure relative dimension `d`, `flatPullback f` maps
`m`-cycles on `Y` to `(m + d)`-cycles on `X`. -/
theorem flatPullback_mem_cyclesOfDimension [IsLocallyNoetherian X] (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f] {m : ℤ}
    {α : AlgebraicCycle Y ℤ} (hα : α ∈ cyclesOfDimension Y m) :
    AlgebraicGeometry.AlgebraicCycle.flatPullback f α ∈ cyclesOfDimension X (m + d) := by
  rw [mem_cyclesOfDimension_iff]; intro x hx
  simp only [Function.mem_support, AlgebraicGeometry.AlgebraicCycle.flatPullback_apply, ne_eq] at hx
  have hmax := (f.fiberMultiplicity_pos_iff x).mp
    (Nat.pos_iff_ne_zero.mpr fun h0 ↦ hx (by rw [h0, zero_smul]))
  obtain ⟨n, hny, rfl⟩ := mem_pointsOfDimension.mp
    (mem_cyclesOfDimension_iff.mp hα fun h0 ↦ hx (by rw [h0, smul_zero]))
  refine mem_pointsOfDimension.mpr ⟨n + d, ?_, by push_cast; rfl⟩
  rw [height_eq_add_of_maximal_fiber k d f hmax, hny, Nat.cast_add]

/-- Graded flat pullback `f^* : Z_m(Y) →+ Z_{m+d}(X)` along `f : X ⟶ Y` over `Spec k` of pure
relative dimension `d` between schemes locally of finite type over a field `k`. -/
noncomputable def cyclesFlatPullback (d : ℕ) (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))]
    [PureRelativeDimension d f] {m : ℤ} :
    cyclesOfDimension Y m →+ cyclesOfDimension X (m + d) :=
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of k))
  AddMonoidHom.mk'
    (fun α ↦ ⟨AlgebraicGeometry.AlgebraicCycle.flatPullback f (α : AlgebraicCycle Y ℤ),
      flatPullback_mem_cyclesOfDimension k d f α.property⟩)
    fun α β ↦ Subtype.ext (map_add (AlgebraicGeometry.AlgebraicCycle.flatPullback f) α.val β.val)

variable {k}

/-- Defining equation for `Chow.cyclesFlatPullback`. -/
theorem cyclesFlatPullback_def [IsLocallyNoetherian X] (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f] {m : ℤ}
    (α : cyclesOfDimension Y m) :
    cyclesFlatPullback k d f α =
      ⟨AlgebraicGeometry.AlgebraicCycle.flatPullback f (α : AlgebraicCycle Y ℤ),
        flatPullback_mem_cyclesOfDimension k d f α.property⟩ := by rfl

/-- The underlying cycle of `cyclesFlatPullback k d f α` is `flatPullback f α`. -/
theorem coe_cyclesFlatPullback [IsLocallyNoetherian X] (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f] {m : ℤ}
    (α : cyclesOfDimension Y m) :
    (cyclesFlatPullback k d f α : AlgebraicCycle X ℤ) =
      AlgebraicGeometry.AlgebraicCycle.flatPullback f (α : AlgebraicCycle Y ℤ) := by rfl

@[simp, grind =] theorem cyclesFlatPullback_apply (d : ℕ) (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [PureRelativeDimension d f] {m : ℤ}
    (α : cyclesOfDimension Y m) (x : X) :
    (cyclesFlatPullback k d f α : AlgebraicCycle X ℤ) x =
      f.fiberMultiplicity x • (α : AlgebraicCycle Y ℤ) (f x) := by rfl

end TauCeti.AlgebraicGeometry.Chow

/-! ### 4. Finite flat rank formula and push-pull degree identity -/

namespace AlgebraicGeometry.Scheme.Hom

private lemma length_and_finrank_of_arrowIso {A₁ B₁ A₂ B₂ : CommRingCat.{u}}
    [IsLocalRing A₁] [IsLocalRing B₁] [IsLocalRing A₂] [IsLocalRing B₂]
    (φ₁ : A₁ ⟶ B₁) (φ₂ : A₂ ⟶ B₂) [IsLocalHom φ₁.hom] [IsLocalHom φ₂.hom]
    (e : Arrow.mk φ₁ ≅ Arrow.mk φ₂) :
    Module.length B₁ (B₁ ⧸ (maximalIdeal A₁).map φ₁.hom) =
        Module.length B₂ (B₂ ⧸ (maximalIdeal A₂).map φ₂.hom) ∧
      (let _ := (ResidueField.map φ₁.hom).toAlgebra
       let _ := (ResidueField.map φ₂.hom).toAlgebra
       Module.finrank (ResidueField A₁) (ResidueField B₁) =
         Module.finrank (ResidueField A₂) (ResidueField B₂)) := by
  let eA : A₁ ≃+* A₂ := (Arrow.leftFunc.mapIso e).commRingCatIsoToRingEquiv
  let eB : B₁ ≃+* B₂ := (Arrow.rightFunc.mapIso e).commRingCatIsoToRingEquiv
  have : IsLocalHom eA.toRingHom := ⟨fun _ ha ↦ by simpa using ha.map eA.symm.toRingHom⟩
  have : IsLocalHom eB.toRingHom := ⟨fun _ hb ↦ by simpa using hb.map eB.symm.toRingHom⟩
  have hw_hom : eB.toRingHom.comp φ₁.hom = φ₂.hom.comp eA.toRingHom :=
    congrArg CommRingCat.Hom.hom (Arrow.w e.hom).symm
  have hmA : (maximalIdeal A₁).map eA.toRingHom = maximalIdeal A₂ := eq_maximalIdeal <|
    (Ideal.map_eq_top_or_isMaximal_of_surjective eA.toRingHom eA.surjective
      (maximalIdeal.isMaximal A₁)).resolve_left (map_maximalIdeal_lt_top eA.toRingHom).ne
  have hmB : ((maximalIdeal A₁).map φ₁.hom).map eB.toRingHom = (maximalIdeal A₂).map φ₂.hom := by
    rw [Ideal.map_map, hw_hom, ← Ideal.map_map, hmA]
  have := RingHomInvPair.of_ringEquiv eB; have := RingHomInvPair.symm (eB : B₁ →+* B₂) eB.symm
  refine ⟨(Submodule.Quotient.equiv _ _ eB.toSemilinearEquiv ?_).toLinearMap.length_eq_of_bijective
    (LinearEquiv.bijective _), ?_⟩
  · ext b; rw [Submodule.mem_map, ← hmB, Ideal.mem_map_iff_of_surjective eB.toRingHom eB.surjective]
    rfl
  · let _ := (ResidueField.map φ₁.hom).toAlgebra; let _ := (ResidueField.map φ₂.hom).toAlgebra
    refine Algebra.finrank_eq_of_equiv_equiv (ResidueField.mapEquiv eA)
      (ResidueField.mapEquiv eB) (RingHom.ext fun r ↦ ?_)
    obtain ⟨a, rfl⟩ := IsLocalRing.residue_surjective (R := A₁) r
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.algebraMap_toAlgebra,
      ResidueField.map_residue]
    change ResidueField.map φ₂.hom (ResidueField.map eA.toRingHom (IsLocalRing.residue A₁ a)) =
      ResidueField.map eB.toRingHom (IsLocalRing.residue B₁ (φ₁.hom a))
    rw [ResidueField.map_residue, ResidueField.map_residue, ResidueField.map_residue]
    exact (congrArg (IsLocalRing.residue B₂) (congrFun (congrArg DFunLike.coe hw_hom) a)).symm

private lemma maximal_fiber_of_locallyQuasiFinite {X Y : Scheme.{u}} (f : X ⟶ Y)
    [LocallyQuasiFinite f] (x : X) : Maximal (fun z : X ↦ f z = f x) x := by
  refine ⟨rfl, fun z hfz hxz ↦ ?_⟩
  let _ : DiscreteTopology (f ⁻¹' {f x}) :=
    isDiscrete_iff_discreteTopology.mp (f.isDiscrete_preimage_singleton (f x))
  have hmem : (⟨x, rfl⟩ : f ⁻¹' {f x}) ∈ ({⟨z, hfz⟩} : Set (f ⁻¹' {f x})) :=
    (isClosed_discrete _).closure_subset_iff.mpr (Set.Subset.refl _)
      (specializes_iff_mem_closure.mp
        (IsEmbedding.subtypeVal.specializes_iff.mp (Scheme.le_iff_specializes.mp hxz)))
  exact le_of_eq (congrArg Subtype.val (Set.mem_singleton_iff.mp hmem)).symm

private lemma finsum_fiberMultiplicity_spec {A B : Type u} [CommRing A] [CommRing B]
    [Algebra A B] [Module.Finite A B] [Module.Flat A B] (p : PrimeSpectrum A) :
    let g : Spec (.of B) ⟶ Spec (.of A) := Spec.map (CommRingCat.ofHom (algebraMap A B))
    let p_sp : Spec (.of A) := p
    ∑ᶠ q ∈ g ⁻¹' {p_sp}, g.fiberMultiplicity q * g.residueDegree q = g.finrank p_sp := by
  intro g p_sp
  have : IsFinite g := (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
  have : Flat g := (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
  have : Finite (p.asIdeal.primesOver B) :=
    Finite.of_equiv _ (PrimeSpectrum.primesOverOrderIsoFiber A B p.asIdeal).toEquiv.symm
  let _ : Fintype (p.asIdeal.primesOver B) := Fintype.ofFinite _
  rw [(Scheme.Hom.finrank_SpecMap_algebraMap A B p).trans (Module.rankAtStalk_eq p),
    ← Ideal.sum_ramification_inertia_eq_finrank_fiber p.asIdeal B]
  have hfin_set : (g ⁻¹' {p_sp}).Finite := g.finite_preimage_singleton _
  rw [finsum_mem_eq_finite_toFinset_sum _ hfin_set]
  let toSpec : p.asIdeal.primesOver B → Spec (.of B) := fun q ↦ ⟨q.val, q.property.1⟩
  symm
  refine Finset.sum_bij (fun q _ ↦ toSpec q)
    (fun q _ ↦ hfin_set.mem_toFinset.mpr (PrimeSpectrum.ext q.property.2.over.symm))
    (fun _ _ _ _ hq ↦ Subtype.ext (congrArg PrimeSpectrum.asIdeal hq)) (fun x hx ↦ ?_)
    (fun q _ ↦ ?_)
  · have hgx : g x = p_sp :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfin_set.mem_toFinset.mp hx))
    let x' : PrimeSpectrum B := x
    exact ⟨⟨x'.asIdeal, ⟨x'.isPrime, ⟨(congrArg PrimeSpectrum.asIdeal hgx).symm⟩⟩⟩,
      Finset.mem_univ _, rfl⟩
  · let q_ps : PrimeSpectrum B := ⟨q.val, q.property.1⟩; let q_sp : Spec (.of B) := toSpec q
    let p_under : PrimeSpectrum A := q_ps.comap (algebraMap A B)
    let φ_loc : CommRingCat.of (Localization.AtPrime p_under.asIdeal) ⟶
        CommRingCat.of (Localization.AtPrime q.val) :=
      CommRingCat.ofHom (Localization.localRingHom p_under.asIdeal q.val (algebraMap A B) rfl)
    have : IsLocalHom φ_loc.hom :=
      Localization.isLocalHom_localRingHom p_under.asIdeal q.val (algebraMap A B) rfl
    obtain ⟨hlen_eq, hdeg_eq⟩ := length_and_finrank_of_arrowIso (g.stalkMap q_sp) φ_loc
      (Scheme.arrowStalkMapSpecIso (CommRingCat.ofHom (algebraMap A B)) q_ps)
    have hmap_id : (maximalIdeal (Localization.AtPrime p_under.asIdeal)).map φ_loc.hom =
        (q.val.under A).map (algebraMap A (Localization.AtPrime q.val)) := by
      rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_map]; congr 1; ext a
      exact Localization.localRingHom_to_map p_under.asIdeal q.val (algebraMap A B) rfl a
    have hmult : g.fiberMultiplicity q_sp = q.val.ramificationIdx A := by
      rw [g.fiberMultiplicity_of_maximal (maximal_fiber_of_locallyQuasiFinite g q_sp),
        fiberMaximalIdeal_def, hlen_eq, hmap_id, ← Ideal.ramificationIdx_def q.val A]
    have hres : g.residueDegree q_sp = q.val.inertiaDeg A := by
      let _ := Localization.AtPrime.algebraOfLiesOver (q.val.under A) q.val
      have halg : (ResidueField.map φ_loc.hom).toAlgebra =
          (inferInstance : Algebra (q.val.under A).ResidueField q.val.ResidueField) :=
        Algebra.algebra_ext _ _ fun r ↦ by
          obtain ⟨s, rfl⟩ := IsLocalRing.residue_surjective (R := Localization.AtPrime _) r
          change ResidueField.map φ_loc.hom (IsLocalRing.residue _ s) =
            algebraMap (q.val.under A).ResidueField q.val.ResidueField (IsLocalRing.residue _ s)
          rw [ResidueField.map_residue]; rfl
      have hdeg1 : g.residueDegree q_sp =
          Module.finrank (q.val.under A).ResidueField q.val.ResidueField :=
        hdeg_eq.trans (congrArg (fun inst : Algebra
          (q.val.under A).ResidueField q.val.ResidueField ↦
          @Module.finrank (q.val.under A).ResidueField q.val.ResidueField _ _ inst.toModule) halg)
      rw [hdeg1, ← Ideal.inertiaDeg_def q.val A]
    exact (congrArg₂ (· * ·) hmult hres).symm

private lemma fiberMultiplicity_and_residueDegree_of_isPullback_openImmersion
    {U V X Y : Scheme.{u}} (g : U ⟶ V) (iU : U ⟶ X) (iV : V ⟶ Y) (f : X ⟶ Y)
    [IsOpenImmersion iU] [IsOpenImmersion iV] (H : IsPullback g iU iV f) (u : U) :
    f.fiberMultiplicity (iU u) = g.fiberMultiplicity u ∧
      f.residueDegree (iU u) = g.residueDegree u := by
  have hfg : f (iU u) = iV (g u) := by change (iU ≫ f) u = (g ≫ iV) u; rw [H.w]
  have hmax_iff : Maximal (fun x : X ↦ f x = f (iU u)) (iU u) ↔
      Maximal (fun w : U ↦ g w = g u) u := by
    refine ⟨fun ⟨_, hmaxX⟩ ↦ ⟨rfl, fun w hgw huw ↦ ?_⟩,
      fun ⟨_, hmaxU⟩ ↦ ⟨rfl, fun x hfx hux ↦ ?_⟩⟩
    · have hfw : f (iU w) = f (iU u) := by
        change (iU ≫ f) w = _; rw [← H.w, Scheme.Hom.comp_apply, hgw, ← hfg]
      exact Scheme.le_iff_specializes.mpr (iU.isOpenEmbedding.isEmbedding.specializes_iff.mp
        (Scheme.le_iff_specializes.mp (hmaxX hfw (Scheme.le_iff_specializes.mpr
          ((Scheme.le_iff_specializes.mp huw).map iU.continuous)))))
    · obtain ⟨w₀, hw1, hw2⟩ := Scheme.Pullback.exists_preimage_pullback x (g u) (hfx.trans hfg)
      let w : U := H.flip.isoPullback.inv w₀
      have hxw : iU w = x := (congrArg (fun h ↦ h w₀) H.flip.isoPullback_inv_fst).trans hw1
      have hgw : g w = g u := (congrArg (fun h ↦ h w₀) H.flip.isoPullback_inv_snd).trans hw2
      subst hxw
      exact Scheme.le_iff_specializes.mpr ((Scheme.le_iff_specializes.mp (hmaxU hgw
        (Scheme.le_iff_specializes.mpr (iU.isOpenEmbedding.isEmbedding.specializes_iff.mp
          (Scheme.le_iff_specializes.mp hux))))).map iU.continuous)
  have hres : f.residueDegree (iU u) = g.residueDegree u := by
    have h1 : (g ≫ iV).residueDegree u = (iU ≫ f).residueDegree u := by rw [H.w]
    rw [Scheme.Hom.residueDegree_comp, Scheme.Hom.residueDegree_comp,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iV,
      Scheme.Hom.residueDegree_eq_one_of_surjectiveOnStalks iU, one_mul, mul_one] at h1
    exact h1.symm
  refine ⟨?_, hres⟩
  let eLeft : Y.presheaf.stalk (f (iU u)) ≅ V.presheaf.stalk (g u) :=
    Y.presheaf.stalkCongr (Inseparable.of_eq hfg) ≪≫ asIso (iV.stalkMap (g u))
  let eRight : X.presheaf.stalk (iU u) ≅ U.presheaf.stalk u := asIso (iU.stalkMap u)
  have hArrow : f.stalkMap (iU u) ≫ eRight.hom = eLeft.hom ≫ g.stalkMap u := by
    dsimp [eLeft, eRight]
    rw [Category.assoc, ← Scheme.Hom.stalkMap_comp g iV u, ← Scheme.Hom.stalkMap_comp iU f u]
    exact Scheme.Hom.stalkMap_congr_hom _ _ H.w.symm u
  obtain ⟨hlen_eq, -⟩ := length_and_finrank_of_arrowIso (f.stalkMap (iU u)) (g.stalkMap u)
    (Arrow.isoMk eLeft eRight hArrow.symm)
  by_cases hm : Maximal (fun w : U ↦ g w = g u) u
  · rw [f.fiberMultiplicity_of_maximal (hmax_iff.mpr hm), g.fiberMultiplicity_of_maximal hm,
      fiberMaximalIdeal_def, fiberMaximalIdeal_def, hlen_eq]
  · rw [f.fiberMultiplicity_of_not_maximal fun h ↦ hm (hmax_iff.mp h),
      g.fiberMultiplicity_of_not_maximal hm]

/-- For any finite flat morphism `f : X ⟶ Y` of schemes and every target point `y : Y`, the sum of
`f.fiberMultiplicity x * f.residueDegree x` over `f ⁻¹' {y}` equals `f.finrank y`. -/
theorem finsum_fiberMultiplicity_mul_residueDegree_eq_finrank {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] (y : Y) :
    ∑ᶠ x ∈ f ⁻¹' {y}, f.fiberMultiplicity x * f.residueDegree x = f.finrank y := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (TopologicalSpace.Opens.mem_top y)
  have hU : IsAffineOpen (f ⁻¹ᵁ V) := hV.preimage f; set φ := f.appLE V (f ⁻¹ᵁ V) le_rfl
  have H : IsPullback (Spec.map φ) hU.fromSpec hV.fromSpec f :=
    IsOpenImmersion.isPullback _ _ _ _ (IsAffineOpen.SpecMap_appLE_fromSpec f hV hU le_rfl).symm
      (by rw [hU.opensRange_fromSpec, hV.opensRange_fromSpec])
  have hfin_φ : IsFinite (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
  have hflat_φ : Flat (Spec.map φ) := MorphismProperty.of_isPullback H.flip ‹_›
  obtain ⟨p, rfl⟩ : y ∈ Set.range hV.fromSpec := by rwa [hV.range_fromSpec]
  rw [← Scheme.Hom.finrank_of_isPullback _ _ _ _ H.flip]; algebraize [φ.hom]
  have : Module.Finite Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := by rwa [IsFinite.SpecMap_iff] at hfin_φ
  have : Module.Flat Γ(Y, V) Γ(X, f ⁻¹ᵁ V) := by rwa [Flat.SpecMap_iff] at hflat_φ
  have hspec := finsum_fiberMultiplicity_spec (A := Γ(Y, V)) (B := Γ(X, f ⁻¹ᵁ V)) p
  change ∑ᶠ q ∈ (Spec.map φ) ⁻¹' {p}, (Spec.map φ).fiberMultiplicity q *
      (Spec.map φ).residueDegree q = (Spec.map φ).finrank p at hspec
  have hfinX : (f ⁻¹' {hV.fromSpec p}).Finite := f.finite_preimage_singleton _
  have hfinS : ((Spec.map φ) ⁻¹' {p}).Finite := (Spec.map φ).finite_preimage_singleton _
  rw [← hspec, finsum_mem_eq_finite_toFinset_sum _ hfinX, finsum_mem_eq_finite_toFinset_sum _ hfinS]
  symm
  refine Finset.sum_bij (fun q _ ↦ hU.fromSpec q)
    (fun q hq ↦ ?_) (fun _ _ _ _ hq ↦ hU.fromSpec.isOpenEmbedding.injective hq)
    (fun x hx ↦ ?_) (fun q _ ↦ ?_)
  · rw [hfinX.mem_toFinset, Set.mem_preimage, Set.mem_singleton_iff]
    change (hU.fromSpec ≫ f) q = hV.fromSpec p; rw [← H.w, Scheme.Hom.comp_apply,
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfinS.mem_toFinset.mp hq))]
  · have hfx : f x = hV.fromSpec p :=
      Set.mem_singleton_iff.mp (Set.mem_preimage.mp (hfinX.mem_toFinset.mp hx))
    obtain ⟨q, rfl⟩ : x ∈ Set.range hU.fromSpec := by
      rw [hU.range_fromSpec]; change f x ∈ V; rwa [hfx]
    have hqp : Spec.map φ q = p := hV.fromSpec.isOpenEmbedding.injective <| by
      change (Spec.map φ ≫ hV.fromSpec) q = hV.fromSpec p; rw [H.w]; exact hfx
    exact ⟨q, hfinS.mem_toFinset.mpr hqp, rfl⟩
  · obtain ⟨hm, hr⟩ := fiberMultiplicity_and_residueDegree_of_isPullback_openImmersion
      (Spec.map φ) hU.fromSpec hV.fromSpec f H q
    rw [hm, hr]

/-- For a finite flat morphism `f : X ⟶ Y` of constant rank `r`, every fiber `f ⁻¹' {y}` is finite
and `∑ᶠ x ∈ f ⁻¹' {y}, f.fiberMultiplicity x * f.residueDegree x = r`. -/
theorem finite_and_finsum_fiberMultiplicity_mul_residueDegree {X Y : Scheme.{u}} (f : X ⟶ Y)
    [IsFinite f] [Flat f] {r : ℕ} (hf : ∀ y : Y, f.finrank y = r) (y : Y) :
    (f ⁻¹' {y}).Finite ∧ ∑ᶠ x ∈ f ⁻¹' {y}, f.fiberMultiplicity x * f.residueDegree x = r :=
  ⟨f.finite_preimage_singleton y,
    (f.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank y).trans (hf y)⟩

end AlgebraicGeometry.Scheme.Hom

namespace AlgebraicGeometry.AlgebraicCycle

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  [Scheme.Over X (Spec (.of k))] [Scheme.Over Y (Spec (.of k))]
  [LocallyOfFiniteType (X ↘ Spec (.of k))] [LocallyOfFiniteType (Y ↘ Spec (.of k))]

/-- Pointwise push-pull formula for a finite flat morphism `f : X ⟶ Y` over `Spec k`. -/
theorem map_height_flatPullback_apply [IsLocallyNoetherian X] {R : Type*} [Semiring R]
    (f : X ⟶ Y) [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Flat f]
    (c : AlgebraicCycle Y R) (y : Y) :
    map f Order.height Order.height (flatPullback f c) y = f.finrank y • c y := by
  rw [map_height_apply k f]
  have hfin : (f ⁻¹' {y}).Finite := f.finite_preimage_singleton y
  have hrewrite : (∑ᶠ x ∈ f ⁻¹' {y}, flatPullback f c x * (f.residueDegree x : R)) =
      ∑ᶠ x ∈ f ⁻¹' {y}, c y * ((f.fiberMultiplicity x * f.residueDegree x : ℕ) : R) :=
    finsum_mem_congr rfl fun x hx ↦ by
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hx
      rw [flatPullback_apply, hx, nsmul_eq_mul, (Nat.cast_commute (f.fiberMultiplicity x) (c y)).eq,
        mul_assoc, ← Nat.cast_mul]
  rw [hrewrite, finsum_mem_eq_finite_toFinset_sum _ hfin, ← Finset.mul_sum, ← Nat.cast_sum,
    ← finsum_mem_eq_finite_toFinset_sum _ hfin,
    f.finsum_fiberMultiplicity_mul_residueDegree_eq_finrank y,
    ← (Nat.cast_commute (f.finrank y) (c y)).eq, ← nsmul_eq_mul]

/-- **Push-pull degree formula for finite flat morphisms of constant rank.** Let `f : X ⟶ Y` be a
finite flat morphism over `Spec k` of constant rank `r` between schemes locally of finite type over
`k`. For every semiring `R` and `c ∈ Z(Y; R)`, `map f height height (flatPullback f c) = r • c`. -/
theorem map_height_flatPullback [IsLocallyNoetherian X] {R : Type*} [Semiring R] (f : X ⟶ Y)
    [Scheme.Hom.IsOver f (Spec (.of k))] [IsFinite f] [Flat f] {r : ℕ}
    (hf : ∀ y : Y, f.finrank y = r) (c : AlgebraicCycle Y R) :
    map f Order.height Order.height (flatPullback f c) = r • c := by
  ext y; rw [map_height_flatPullback_apply k f c y, hf y,
    Function.locallyFinsuppWithin.coe_nsmul, Pi.smul_apply]

end AlgebraicGeometry.AlgebraicCycle

/-! ### 5. Ramified multiplicity witness on dual numbers and nontrivial witnesses -/

namespace AlgebraicGeometry

/-- The spectrum of any zero-dimensional local commutative ring has a unique point. -/
noncomputable instance instUniqueSpecOfIsLocalRingOfKrullDimLEZero {R : Type u} [CommRing R]
    [IsLocalRing R] [Ring.KrullDimLE 0 R] : Unique (Spec (.of R)) :=
  inferInstanceAs (Unique (PrimeSpectrum R))

section DualNumberWitness

variable (k : Type u) [Field k]

/-- The ramified double-point projection `π : Spec (DualNumber k) ⟶ Spec k` induced by the
canonical `k`-algebra map `k → DualNumber k`. -/
noncomputable def specDualNumberProj : Spec (.of (DualNumber k)) ⟶ Spec (.of k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k)))

/-- Defining equation for `AlgebraicGeometry.specDualNumberProj`. -/
theorem specDualNumberProj_def :
    specDualNumberProj k = Spec.map (CommRingCat.ofHom (algebraMap k (DualNumber k))) := by rfl

/-- `specDualNumberProj k` is a finite morphism of schemes. -/
instance instIsFiniteSpecDualNumberProj : IsFinite (specDualNumberProj k) :=
  (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)

/-- `specDualNumberProj k` is a flat morphism of schemes. -/
instance instFlatSpecDualNumberProj : Flat (specDualNumberProj k) :=
  (Flat.SpecMap_iff).mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)

/-- `Spec (DualNumber k)` is locally Noetherian over any field `k`. -/
instance instIsLocallyNoetherianSpecDualNumber : IsLocallyNoetherian (Spec (.of (DualNumber k))) :=
  LocallyOfFiniteType.isLocallyNoetherian (specDualNumberProj k)

/-- The flat rank of `specDualNumberProj k` at every point of `Spec k` equals `2`. -/
@[simp] theorem finrank_specDualNumberProj (y : Spec (.of k)) :
    (specDualNumberProj k).finrank y = 2 := by
  have : Module.Free k (DualNumber k) := Module.Free.of_basis (TauCeti.dualNumberBasis k)
  let p : PrimeSpectrum k := y
  refine (Scheme.Hom.finrank_SpecMap_algebraMap k (DualNumber k) p).trans ?_
  rw [Module.rankAtStalk_eq_finrank_of_free, Pi.natCast_apply,
    Module.finrank_eq_card_basis (TauCeti.dualNumberBasis k), Fintype.card_fin]; rfl

/-- The residue degree of `specDualNumberProj k` at `default` equals `1`. -/
@[simp] theorem residueDegree_specDualNumberProj :
    (specDualNumberProj k).residueDegree default = 1 := by
  let s : Spec (.of k) ⟶ Spec (.of (DualNumber k)) :=
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom k k k).toRingHom)
  have hsπ : s ≫ specDualNumberProj k = 𝟙 (Spec (.of k)) := by
    rw [specDualNumberProj_def, ← Spec.map_comp, ← Spec.map_id]
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun _ ↦ rfl))
  have hdeg := Scheme.Hom.residueDegree_comp s (specDualNumberProj k) default
  rw [hsπ, Scheme.Hom.residueDegree_id, Subsingleton.elim (s default) default] at hdeg
  exact Nat.eq_one_of_mul_eq_one_right hdeg.symm

/-- The fiber multiplicity of `specDualNumberProj k` at `default` equals `2`. -/
@[simp] theorem fiberMultiplicity_specDualNumberProj :
    (specDualNumberProj k).fiberMultiplicity default = 2 := by
  have hsum := (specDualNumberProj k).finsum_fiberMultiplicity_mul_residueDegree_eq_finrank default
  have hpre : (specDualNumberProj k) ⁻¹' {default} = {default} := by
    ext z; simp [Unique.eq_default z, Unique.eq_default (specDualNumberProj k default)]
  rwa [hpre, finsum_mem_singleton, residueDegree_specDualNumberProj k, mul_one,
    finrank_specDualNumberProj k] at hsum

/-- The fiber multiplicity of `specDualNumberProj k` at `default` is not `1`. -/
theorem fiberMultiplicity_specDualNumberProj_ne_one :
    (specDualNumberProj k).fiberMultiplicity default ≠ 1 := by
  rw [fiberMultiplicity_specDualNumberProj k]; decide

/-- Evaluating `flatPullback (specDualNumberProj k) c` at `default` doubles `c default`. -/
theorem flatPullback_specDualNumberProj_apply {R : Type*} [AddCommMonoid R]
    (c : AlgebraicCycle (Spec (.of k)) R) :
    AlgebraicCycle.flatPullback (specDualNumberProj k) c default = 2 • c default := by
  rw [AlgebraicCycle.flatPullback_apply, fiberMultiplicity_specDualNumberProj k,
    Subsingleton.elim (specDualNumberProj k default) default]

/-- Height-weighted pushforward composed with `flatPullback` along `specDualNumberProj k`
multiplies every algebraic cycle on `Spec k` by `2`. -/
theorem map_height_flatPullback_specDualNumberProj {R : Type*} [Semiring R]
    (c : AlgebraicCycle (Spec (.of k)) R) :
    AlgebraicCycle.map (specDualNumberProj k) Order.height Order.height
      (AlgebraicCycle.flatPullback (specDualNumberProj k) c) = 2 • c := by
  let _ : Scheme.Over (Spec (.of (DualNumber k))) (Spec (.of k)) := ⟨specDualNumberProj k⟩
  let _ : Scheme.Over (Spec (.of k)) (Spec (.of k)) := ⟨𝟙 (Spec (.of k))⟩
  have : LocallyOfFiniteType (Spec (.of (DualNumber k)) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (specDualNumberProj k))
  have : LocallyOfFiniteType (Spec (.of k) ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType (𝟙 (Spec (.of k))))
  have : Scheme.Hom.IsOver (specDualNumberProj k) (Spec (.of k)) := ⟨Category.comp_id _⟩
  exact AlgebraicCycle.map_height_flatPullback k (specDualNumberProj k)
    (finrank_specDualNumberProj k) c

end DualNumberWitness

open scoped Polynomial

/-- On `Spec k[X] ⟶ Spec k` over any field `k`, the generic point `(0)` has positive fiber
multiplicity (`= 1`) whereas the closed point `(X)` has fiber multiplicity `0`. -/
theorem exists_nontrivial_fiberMultiplicity_pos_and_eq_zero (k : Type u) [Field k] :
    let p : Spec (.of k[X]) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k k[X]))
    Nontrivial (Spec (.of k[X])) ∧
      (∃ x_pos : Spec (.of k[X]), 0 < p.fiberMultiplicity x_pos) ∧
      (∃ x_zero : Spec (.of k[X]), p.fiberMultiplicity x_zero = 0) := by
  intro p
  let x₀_ps : PrimeSpectrum k[X] := ⊥
  let x₁_ps : PrimeSpectrum k[X] := ⟨Ideal.span {Polynomial.X},
    (Ideal.span_singleton_prime (Polynomial.X_ne_zero (R := k))).mpr Polynomial.prime_X⟩
  let x₀ : Spec (.of k[X]) := x₀_ps; let x₁ : Spec (.of k[X]) := x₁_ps
  have hx₀₁ : x₀ ≠ x₁ := fun h ↦ by
    have hId : (⊥ : Ideal k[X]) = Ideal.span {Polynomial.X} := congrArg PrimeSpectrum.asIdeal h
    exact Polynomial.X_ne_zero (R := k)
      (Ideal.mem_bot.mp (hId.symm ▸ Ideal.mem_span_singleton_self Polynomial.X))
  have : IsLocallyNoetherian (Spec (.of k[X])) :=
    have : LocallyOfFiniteType p :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)
    LocallyOfFiniteType.isLocallyNoetherian p
  have hmax₀ : Maximal (fun z : Spec (.of k[X]) ↦ p z = p x₀) x₀ :=
    ⟨rfl, fun z _ hxz ↦ le_of_eq <| PrimeSpectrum.ext <| le_bot_iff.mp <|
      (PrimeSpectrum.le_iff_specializes (z : PrimeSpectrum k[X]) x₀_ps).mpr
        (Scheme.le_iff_specializes.mp hxz)⟩
  have hnotmax₁ : ¬ Maximal (fun z : Spec (.of k[X]) ↦ p z = p x₁) x₁ := fun hmax ↦
    have hspec : x₀ ⤳ x₁ := (PrimeSpectrum.le_iff_specializes x₀_ps x₁_ps).mp bot_le
    hx₀₁ (hspec.antisymm (Scheme.le_iff_specializes.mp
      (hmax.2 (Subsingleton.elim _ _) (Scheme.le_iff_specializes.mpr hspec)))).eq
  exact ⟨⟨⟨x₀, x₁, hx₀₁⟩⟩, ⟨x₀, (p.fiberMultiplicity_pos_iff x₀).mpr hmax₀⟩,
    ⟨x₁, p.fiberMultiplicity_of_not_maximal hnotmax₁⟩⟩

end AlgebraicGeometry
