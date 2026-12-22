module

public import PaperLib.Topology.Compactification.Basic

import PaperLib.Topology.Compactification.Poset
import Mathlib.Topology.UrysohnsLemma

/-!
# Stone--Čech Characterization, Weakly Locally Compact Subspaces, and Ultrafilter Fibre Limits

This module develops five interconnected pieces of Stone--Čech and compactification theory on
canonical `Mathlib` and `PaperLib` carriers:

1. **Universe-polymorphic compactification equivalences**: `TopologicalSpace.CompactificationEquiv`
   between arbitrary maps $\iota_1 : X \to Y_1$ and $\iota_2 : X \to Y_2$ (with `refl`, `symm`,
   `trans`, uniqueness for Hausdorff compactifications, and transport of
   `IsHausdorffCompactification`), together with nontrivial positive and negative witnesses.
2. **Stone--Čech comparison and functoriality**: fiber rigidity of `stoneCechExtensionMap` on
   embedded points and remainders, and the functorial homeomorphism
   `TopologicalSpace.stoneCechCongr : (X ≃ₜ Y) → (StoneCech X ≃ₜ StoneCech Y)`.
3. **Characterization of the Stone--Čech compactification and closed subspaces**: the three-way
   `List.TFAE` characterizing $\beta X$ among Hausdorff compactifications of any Tychonoff space
   (universal property for compact Hausdorff targets and for $[0, 1]$), the five-way `List.TFAE`
   adding disjointness of closures of disjoint closed sets and preservation of binary closed
   intersections for normal spaces, and Engelking's closed-subspace theorem
   `StoneCech Y ≃ₜ closure (stoneCechUnit '' Y)` for closed $Y \subseteq X$ in a $T_4$ space.
4. **Weakly locally compact subspaces (Engelking Thm. 3.3.9)**: every weakly locally compact
   subspace of a Hausdorff space is locally closed; every dense weakly locally compact subspace is
   open; dense embeddings map weakly locally compact open subsets to open subsets; in particular,
   weakly locally compact open subsets of a Tychonoff space are open in $\beta X$.
5. **Ultrafilter limits and the Fibre Lemma**: point limits `TopologicalSpace.ultrafilterPointLim`
   and set limits `TopologicalSpace.ultrafilterSetLim`, injectivity of `Ultrafilter.map` for
   injective maps, the general Fibre Lemma describing $(\beta f)^{-1}(U)$ as
   $\lim_U \eta_X(f^{-1}(d))$ for any continuous map $f : X \to D$ into a discrete space $D$
   (without normality or surjectivity), and Engelking's remainder-preservation theorem for maps
   into discrete spaces with compact fibers.

## Main declarations

- `TopologicalSpace.CompactificationEquiv`, `TopologicalSpace.CompactificationEquiv.refl`,
  `TopologicalSpace.CompactificationEquiv.symm`, `TopologicalSpace.CompactificationEquiv.trans`,
  `TopologicalSpace.IsHausdorffCompactification.of_compactificationEquiv`: universe-polymorphic
  compactification equivalences.
- `TopologicalSpace.IsHausdorffCompactification.stoneCechExtensionMap_eq_iff`,
  `TopologicalSpace.IsHausdorffCompactification.stoneCechExtensionMap_mem_range_iff`,
  `TopologicalSpace.IsHausdorffCompactification.stoneCechExtensionMap_mem_compl_range`,
  `TopologicalSpace.stoneCechCongr`: Stone--Čech comparison fiber rigidity and functoriality.
- `TopologicalSpace.injective_stoneCechExtensionMap_of_unitInterval_ext`,
  `TopologicalSpace.compactificationEquivStoneCechOfUnitIntervalExt`,
  `TopologicalSpace.isHausdorffCompactification_stoneCech_tfae`,
  `TopologicalSpace.disjoint_closure_image_of_unitInterval_ext`,
  `TopologicalSpace.closure_image_inter_eq_of_disjoint_closure`,
  `TopologicalSpace.injective_stoneCechExtensionMap_of_disjoint_closure`,
  `TopologicalSpace.isHausdorffCompactification_stoneCech_tfae_of_normalSpace`,
  `TopologicalSpace.disjoint_closure_stoneCechUnit_image_of_disjoint`,
  `TopologicalSpace.closure_stoneCechUnit_image_inter_eq`,
  `TopologicalSpace.stoneCechSubspaceInclusion`,
  `TopologicalSpace.stoneCechClosedSubspaceHomeomorph`: Stone--Čech characterization (`List.TFAE`)
  and closed-subspace homeomorphism.
- `TopologicalSpace.isLocallyClosed_of_weaklyLocallyCompactSpace`,
  `TopologicalSpace.isOpen_of_dense_of_weaklyLocallyCompactSpace`,
  `IsDenseEmbedding.isOpen_image_of_weaklyLocallyCompactSpace`,
  `TopologicalSpace.isOpen_stoneCechUnit_image_of_weaklyLocallyCompactSpace`: openness of weakly
  locally compact dense and open subspaces.
- `TopologicalSpace.ultrafilterPointLim`,
  `TopologicalSpace.singleton_ultrafilterPointLim_eq_biInter_closure`,
  `TopologicalSpace.ultrafilterPointLim_eq_stoneCechExtend`,
  `TopologicalSpace.ultrafilterSetLim`, `TopologicalSpace.ultrafilterSetLim_singleton`,
  `TopologicalSpace.ultrafilter_map_injective`,
  `TopologicalSpace.stoneCechExtend_pure_preimage_basic_eq_closure`,
  `TopologicalSpace.stoneCechExtend_pure_preimage_singleton_eq_ultrafilterSetLim`,
  `TopologicalSpace.stoneCechExtend_pure_notMem_range_pure_of_isCompact_fiber`: ultrafilter point
  and set limits, generalized Fibre Lemma, and compact-fiber remainder preservation.
-/

@[expose] public section

namespace TopologicalSpace

open Filter Function Set Topology

universe u v w z

/-! ### 1. Universe-polymorphic compactification equivalences -/

section CompactificationEquiv

/-- A universe-polymorphic equivalence between two compactifications $\iota_1 : X \to Y_1$ and
$\iota_2 : X \to Y_2$, consisting of a homeomorphism $e : Y_1 \simeq_{\mathrm{t}} Y_2$ satisfying
$e \circ \iota_1 = \iota_2$. -/
@[ext]
structure CompactificationEquiv {X : Type u} {Y₁ : Type v} {Y₂ : Type w}
    [TopologicalSpace Y₁] [TopologicalSpace Y₂] (ι₁ : X → Y₁) (ι₂ : X → Y₂) where
  /-- The underlying homeomorphism between the compactification spaces. -/
  toHomeomorph : Y₁ ≃ₜ Y₂
  /-- Compatibility of the homeomorphism with the embeddings of $X$. -/
  comp_eq : toHomeomorph ∘ ι₁ = ι₂

namespace CompactificationEquiv

variable {X : Type u} {Y₁ : Type v} {Y₂ : Type w} {Y₃ : Type z}
  [TopologicalSpace Y₁] [TopologicalSpace Y₂] [TopologicalSpace Y₃]
  {ι₁ : X → Y₁} {ι₂ : X → Y₂} {ι₃ : X → Y₃}

/-- The identity equivalence on a compactification $\iota_1 : X \to Y_1$. -/
def refl (ι₁ : X → Y₁) : CompactificationEquiv ι₁ ι₁ :=
  ⟨Homeomorph.refl Y₁, rfl⟩

/-- The symmetric inverse of a compactification equivalence. -/
def symm (e : CompactificationEquiv ι₁ ι₂) : CompactificationEquiv ι₂ ι₁ :=
  ⟨e.toHomeomorph.symm, funext fun x ↦
    e.toHomeomorph.symm_apply_eq.mpr (congrFun e.comp_eq x).symm⟩

/-- Transitive composition of compactification equivalences. -/
def trans (e₁ : CompactificationEquiv ι₁ ι₂) (e₂ : CompactificationEquiv ι₂ ι₃) :
    CompactificationEquiv ι₁ ι₃ :=
  ⟨e₁.toHomeomorph.trans e₂.toHomeomorph, funext fun x ↦
    (congrArg e₂.toHomeomorph (congrFun e₁.comp_eq x)).trans (congrFun e₂.comp_eq x)⟩

@[simp] theorem toHomeomorph_refl (ι₁ : X → Y₁) :
    (refl ι₁).toHomeomorph = Homeomorph.refl Y₁ := rfl

@[simp] theorem toHomeomorph_symm (e : CompactificationEquiv ι₁ ι₂) :
    e.symm.toHomeomorph = e.toHomeomorph.symm := rfl

@[simp] theorem toHomeomorph_trans (e₁ : CompactificationEquiv ι₁ ι₂)
    (e₂ : CompactificationEquiv ι₂ ι₃) :
    (e₁.trans e₂).toHomeomorph = e₁.toHomeomorph.trans e₂.toHomeomorph := rfl

@[simp] theorem apply_iota (e : CompactificationEquiv ι₁ ι₂) (x : X) :
    e.toHomeomorph (ι₁ x) = ι₂ x := congrFun e.comp_eq x

@[simp] theorem symm_apply_iota (e : CompactificationEquiv ι₁ ι₂) (x : X) :
    e.toHomeomorph.symm (ι₂ x) = ι₁ x := e.toHomeomorph.symm_apply_eq.mpr (e.apply_iota x).symm

@[simp] theorem symm_symm (e : CompactificationEquiv ι₁ ι₂) : e.symm.symm = e :=
  CompactificationEquiv.ext (Homeomorph.ext fun _ ↦ rfl)

@[simp] theorem refl_trans (e : CompactificationEquiv ι₁ ι₂) : (refl ι₁).trans e = e :=
  CompactificationEquiv.ext (Homeomorph.ext fun _ ↦ rfl)

@[simp] theorem trans_refl (e : CompactificationEquiv ι₁ ι₂) : e.trans (refl ι₂) = e :=
  CompactificationEquiv.ext (Homeomorph.ext fun _ ↦ rfl)

@[simp] theorem self_trans_symm (e : CompactificationEquiv ι₁ ι₂) : e.trans e.symm = refl ι₁ :=
  CompactificationEquiv.ext (Homeomorph.ext e.toHomeomorph.symm_apply_apply)

@[simp] theorem symm_trans_self (e : CompactificationEquiv ι₁ ι₂) : e.symm.trans e = refl ι₂ :=
  CompactificationEquiv.ext (Homeomorph.ext e.toHomeomorph.apply_symm_apply)

/-- Uniqueness of equivalences between Hausdorff compactifications: any two equivalences
`e₁ e₂ : CompactificationEquiv ι₁ ι₂` between Hausdorff compactifications coincide. -/
theorem eq_of_isHausdorffCompactification [TopologicalSpace X]
    (hι₁ : IsHausdorffCompactification ι₁) (hι₂ : IsHausdorffCompactification ι₂)
    (e₁ e₂ : CompactificationEquiv ι₁ ι₂) : e₁ = e₂ :=
  CompactificationEquiv.ext <| Homeomorph.ext <| congrFun <|
    hι₁.eq_of_continuous_comp_eq hι₂ e₁.toHomeomorph.continuous e₂.toHomeomorph.continuous
      e₁.comp_eq e₂.comp_eq

end CompactificationEquiv

/-- Transport of `IsHausdorffCompactification` along a universe-polymorphic
`CompactificationEquiv`. -/
theorem IsHausdorffCompactification.of_compactificationEquiv {X : Type u} {Y₁ : Type v}
    {Y₂ : Type w} [TopologicalSpace X] [TopologicalSpace Y₁] [TopologicalSpace Y₂]
    {ι₁ : X → Y₁} {ι₂ : X → Y₂} (hι₁ : IsHausdorffCompactification ι₁)
    (e : CompactificationEquiv ι₁ ι₂) : IsHausdorffCompactification ι₂ :=
  e.comp_eq ▸ hι₁.comp_homeomorph e.toHomeomorph

end CompactificationEquiv

/-! ### 2. Stone--Čech comparison rigidity and functoriality -/

namespace IsHausdorffCompactification
section StoneCechComparison
variable {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y] {ι : X → Y}

/-- The Stone--Čech comparison map `hι.stoneCechExtensionMap` sends `z` to `ι x` if and only if
`z = stoneCechUnit x`. -/
theorem stoneCechExtensionMap_eq_iff (hι : IsHausdorffCompactification ι)
    {z : StoneCech X} {x : X} :
    hι.stoneCechExtensionMap z = ι x ↔ z = stoneCechUnit x := by
  have := hι.t35Space
  exact ⟨fun h ↦ isHausdorffCompactification_stoneCechUnit.eq_apply_of_map_eq hι
    hι.stoneCechExtensionMap.continuous hι.stoneCechExtensionMap_comp_stoneCechUnit h,
    fun h ↦ h ▸ hι.stoneCechExtensionMap_stoneCechUnit x⟩

/-- The Stone--Čech comparison map `hι.stoneCechExtensionMap` maps `z` into `Set.range ι` if and
only if `z ∈ Set.range stoneCechUnit`. -/
theorem stoneCechExtensionMap_mem_range_iff (hι : IsHausdorffCompactification ι)
    {z : StoneCech X} :
    hι.stoneCechExtensionMap z ∈ Set.range ι ↔
      z ∈ Set.range (stoneCechUnit : X → StoneCech X) := by
  have := hι.t35Space
  have hpre := isHausdorffCompactification_stoneCechUnit.preimage_range_eq hι
    hι.stoneCechExtensionMap.continuous hι.stoneCechExtensionMap_comp_stoneCechUnit
  exact Set.ext_iff.mp hpre z

/-- The Stone--Čech comparison map `hι.stoneCechExtensionMap` sends the Stone--Čech remainder
`(Set.range stoneCechUnit)ᶜ` into the compactification remainder `(Set.range ι)ᶜ`. -/
theorem stoneCechExtensionMap_mem_compl_range (hι : IsHausdorffCompactification ι)
    {z : StoneCech X} (hz : z ∈ (Set.range (stoneCechUnit : X → StoneCech X))ᶜ) :
    hι.stoneCechExtensionMap z ∈ (Set.range ι)ᶜ := by
  rwa [Set.mem_compl_iff, hι.stoneCechExtensionMap_mem_range_iff]

end StoneCechComparison
end IsHausdorffCompactification

section StoneCechCongr

variable {X : Type u} {Y : Type v} {Z : Type w}
  [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

/-- Functorial homeomorphism `StoneCech X ≃ₜ StoneCech Y` induced by a homeomorphism
`e : X ≃ₜ Y`. -/
noncomputable def stoneCechCongr (e : X ≃ₜ Y) : StoneCech X ≃ₜ StoneCech Y where
  toFun := stoneCechExtend (continuous_stoneCechUnit.comp e.continuous)
  invFun := stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous)
  left_inv := congrFun <| stoneCech_hom_ext
    ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_id <| by
      ext x; simp
  right_inv := congrFun <| stoneCech_hom_ext
    ((continuous_stoneCechExtend _).comp (continuous_stoneCechExtend _)) continuous_id <| by
      ext y; simp
  continuous_toFun := continuous_stoneCechExtend _
  continuous_invFun := continuous_stoneCechExtend _

/-- Evaluation formula for `stoneCechCongr e` as a `stoneCechExtend`. -/
@[simp, grind =]
theorem stoneCechCongr_apply (e : X ≃ₜ Y) (z : StoneCech X) :
    stoneCechCongr e z = stoneCechExtend (continuous_stoneCechUnit.comp e.continuous) z := rfl

/-- Evaluation formula for `(stoneCechCongr e).symm` as a `stoneCechExtend`. -/
@[simp, grind =]
theorem stoneCechCongr_symm_apply (e : X ≃ₜ Y) (z : StoneCech Y) :
    (stoneCechCongr e).symm z =
      stoneCechExtend (continuous_stoneCechUnit.comp e.symm.continuous) z := rfl

/-- `stoneCechCongr e` commutes with `stoneCechUnit`. -/
@[grind =]
theorem stoneCechCongr_stoneCechUnit (e : X ≃ₜ Y) (x : X) :
    stoneCechCongr e (stoneCechUnit x) = stoneCechUnit (e x) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp e.continuous) x

/-- `(stoneCechCongr e).symm` commutes with `stoneCechUnit`. -/
@[grind =]
theorem stoneCechCongr_symm_stoneCechUnit (e : X ≃ₜ Y) (y : Y) :
    (stoneCechCongr e).symm (stoneCechUnit y) = stoneCechUnit (e.symm y) :=
  stoneCechExtend_stoneCechUnit (continuous_stoneCechUnit.comp e.symm.continuous) y

@[simp]
theorem stoneCechCongr_refl :
    stoneCechCongr (Homeomorph.refl X) = Homeomorph.refl (StoneCech X) :=
  Homeomorph.ext <| congrFun <|
    stoneCech_hom_ext (stoneCechCongr (Homeomorph.refl X)).continuous continuous_id (by ext x; simp)

@[simp]
theorem stoneCechCongr_trans (e₁ : X ≃ₜ Y) (e₂ : Y ≃ₜ Z) :
    stoneCechCongr (e₁.trans e₂) = (stoneCechCongr e₁).trans (stoneCechCongr e₂) :=
  Homeomorph.ext <| congrFun <| stoneCech_hom_ext (stoneCechCongr (e₁.trans e₂)).continuous
    ((stoneCechCongr e₁).trans (stoneCechCongr e₂)).continuous (by ext x; simp)

@[simp]
theorem stoneCechCongr_image_range_stoneCechUnit (e : X ≃ₜ Y) :
    stoneCechCongr e '' Set.range stoneCechUnit = Set.range stoneCechUnit := by
  ext w; refine ⟨?_, ?_⟩
  · rintro ⟨_, ⟨x, rfl⟩, rfl⟩; exact ⟨e x, (stoneCechCongr_stoneCechUnit e x).symm⟩
  · rintro ⟨y, rfl⟩; exact ⟨stoneCechUnit (e.symm y), ⟨e.symm y, rfl⟩, by simp⟩

@[simp]
theorem stoneCechCongr_image_compl_range_stoneCechUnit (e : X ≃ₜ Y) :
    stoneCechCongr e '' (Set.range stoneCechUnit)ᶜ = (Set.range stoneCechUnit)ᶜ := by
  rw [(stoneCechCongr e).image_compl, stoneCechCongr_image_range_stoneCechUnit]

end StoneCechCongr

/-! ### 3. Characterization of the Stone--Čech compactification and closed subspaces -/

section StoneCechChar

variable {X : Type u} {γX : Type v} [TopologicalSpace X] [TopologicalSpace γX] {ι : X → γX}

/-- If every continuous function $X \to [0, 1]$ extends continuously along a Hausdorff
compactification $\iota : X \to \gamma X$, then the canonical comparison map
`hι.stoneCechExtensionMap : StoneCech X → γX` is injective. -/
theorem injective_stoneCechExtensionMap_of_unitInterval_ext (hι : IsHausdorffCompactification ι)
    (hext : ∀ (f : X → unitInterval), Continuous f →
      ∃ g : γX → unitInterval, Continuous g ∧ g ∘ ι = f) :
    Function.Injective hι.stoneCechExtensionMap := by
  intro z₁ z₂ hEq
  by_contra hne
  have : NormalSpace (StoneCech X) := NormalSpace.of_compactSpace_r1Space
  obtain ⟨φ, hφ_cont, hφz₁, hφz₂⟩ := CompletelyRegularSpace.completely_regular z₁ {z₂}
    isClosed_singleton (by simpa using hne)
  obtain ⟨g, hg_cont, hg_comm⟩ := hext (φ ∘ stoneCechUnit) (hφ_cont.comp continuous_stoneCechUnit)
  have h_eq : g ∘ hι.stoneCechExtensionMap = φ :=
    stoneCech_hom_ext (hg_cont.comp hι.stoneCechExtensionMap.continuous) hφ_cont <| funext fun x ↦
      (congrArg g (hι.stoneCechExtensionMap_stoneCechUnit x)).trans (congrFun hg_comm x)
  have h01 : (0 : unitInterval) = 1 := calc
    (0 : unitInterval) = φ z₁ := hφz₁.symm
    _ = g (hι.stoneCechExtensionMap z₁) := (congrFun h_eq z₁).symm
    _ = g (hι.stoneCechExtensionMap z₂) := congrArg g hEq
    _ = φ z₂ := congrFun h_eq z₂
    _ = 1 := hφz₂ (Set.mem_singleton z₂)
  exact zero_ne_one h01

/-- Canonical `CompactificationEquiv ι stoneCechUnit` constructed when every continuous function
$X \to [0, 1]$ extends continuously along a Hausdorff compactification $\iota : X \to \gamma X$. -/
noncomputable def compactificationEquivStoneCechOfUnitIntervalExt
    (hι : IsHausdorffCompactification ι)
    (hext : ∀ (f : X → unitInterval), Continuous f →
      ∃ g : γX → unitInterval, Continuous g ∧ g ∘ ι = f) :
    CompactificationEquiv ι (stoneCechUnit : X → StoneCech X) :=
  let q := hι.stoneCechExtensionMap
  have hbij : Function.Bijective q :=
    ⟨injective_stoneCechExtensionMap_of_unitInterval_ext hι hext,
      hι.isQuotientMap_stoneCechExtensionMap.surjective⟩
  let e : StoneCech X ≃ₜ γX :=
    have := hι.t2Space
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hbij) q.continuous
  ⟨e.symm, by
    ext x
    exact e.symm_apply_eq.mpr (hι.stoneCechExtensionMap_stoneCechUnit x).symm⟩

/-- **Three-way characterization of the Stone--Čech compactification**: for any Hausdorff
compactification $\iota : X \to \gamma X$, the following are equivalent:
1. $(\gamma X, \iota)$ is equivalent to $(\beta X, \eta_X)$;
2. every continuous map $f : X \to T$ into a compact Hausdorff space $T : \mathrm{Type}\ u$
   extends continuously along $\iota$;
3. every continuous function $f : X \to [0, 1]$ extends continuously along $\iota$. -/
theorem isHausdorffCompactification_stoneCech_tfae (hι : IsHausdorffCompactification ι) :
    List.TFAE [
      Nonempty (CompactificationEquiv ι (stoneCechUnit : X → StoneCech X)),
      ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (f : X → T),
        Continuous f → ∃ g : γX → T, Continuous g ∧ g ∘ ι = f,
      ∀ (f : X → unitInterval), Continuous f → ∃ g : γX → unitInterval, Continuous g ∧ g ∘ ι = f
    ] := by
  tfae_have 1 → 2 := by
    rintro ⟨e⟩ T _ _ _ f hf
    refine ⟨stoneCechExtend hf ∘ e.toHomeomorph,
      (continuous_stoneCechExtend hf).comp e.toHomeomorph.continuous,
      funext fun x ↦ ?_⟩
    simp
  tfae_have 2 → 3 := by
    intro hT f hf
    obtain ⟨g, hg_cont, hg_comm⟩ := hT (ULift.{u} unitInterval) (ULift.up ∘ f)
      (Homeomorph.ulift.symm.continuous.comp hf)
    exact ⟨ULift.down ∘ g, Homeomorph.ulift.continuous.comp hg_cont,
      funext fun x ↦ congrArg ULift.down (congrFun hg_comm x)⟩
  tfae_have 3 → 1 := fun hext ↦ ⟨compactificationEquivStoneCechOfUnitIntervalExt hι hext⟩
  tfae_finish

/-- In a normal space $X$, if every continuous function $X \to [0, 1]$ extends continuously along
$\iota : X \to \gamma X$, then any two disjoint closed subsets of $X$ have disjoint closures
in $\gamma X$. -/
theorem disjoint_closure_image_of_unitInterval_ext [NormalSpace X]
    (hext : ∀ (f : X → unitInterval), Continuous f →
      ∃ g : γX → unitInterval, Continuous g ∧ g ∘ ι = f)
    {Z₁ Z₂ : Set X} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hdisj : Disjoint Z₁ Z₂) :
    Disjoint (closure (ι '' Z₁)) (closure (ι '' Z₂)) := by
  obtain ⟨φ, hφ0, hφ1, hφ01⟩ := exists_continuous_zero_one_of_isClosed hZ₁ hZ₂ hdisj
  let f : X → unitInterval := fun x ↦ ⟨φ x, hφ01 x⟩
  have hf : Continuous f := φ.continuous.subtype_mk hφ01
  obtain ⟨g, hg_cont, hg_comm⟩ := hext f hf
  have hsub₁ : closure (ι '' Z₁) ⊆ g ⁻¹' {0} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hg_cont)
    rintro _ ⟨x, hxZ₁, rfl⟩
    exact (congrFun hg_comm x).trans (Subtype.ext (hφ0 hxZ₁))
  have hsub₂ : closure (ι '' Z₂) ⊆ g ⁻¹' {1} := by
    refine closure_minimal ?_ (isClosed_singleton.preimage hg_cont)
    rintro _ ⟨x, hxZ₂, rfl⟩
    exact (congrFun hg_comm x).trans (Subtype.ext (hφ1 hxZ₂))
  rw [Set.disjoint_iff]
  intro y ⟨hy₁, hy₂⟩
  exact zero_ne_one ((hsub₁ hy₁).symm.trans (hsub₂ hy₂))

/-- If $\iota : X \to \gamma X$ is a continuous map into a regular space such that disjoint closed
subsets of $X$ have disjoint closures in $\gamma X$, then closures in $\gamma X$ distribute over
binary intersections of closed subsets of $X$. -/
theorem closure_image_inter_eq_of_disjoint_closure [RegularSpace γX] (hι : Continuous ι)
    (hdisj_cl : ∀ Z₁ Z₂ : Set X, IsClosed Z₁ → IsClosed Z₂ → Disjoint Z₁ Z₂ →
      Disjoint (closure (ι '' Z₁)) (closure (ι '' Z₂)))
    {Z₁ Z₂ : Set X} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) :
    closure (ι '' (Z₁ ∩ Z₂)) = closure (ι '' Z₁) ∩ closure (ι '' Z₂) := by
  refine Subset.antisymm
    (subset_inter (closure_mono (image_mono inter_subset_left))
      (closure_mono (image_mono inter_subset_right))) ?_
  intro y ⟨hy₁, hy₂⟩
  by_contra hy_not
  obtain ⟨F, ⟨hF_nhds, hF_closed⟩, hF_sub⟩ :=
    (closed_nhds_basis y).mem_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hy_not)
  let K : Set X := ι ⁻¹' F
  have hK_closed : IsClosed K := hF_closed.preimage hι
  have hdisjK : Disjoint (Z₁ ∩ K) (Z₂ ∩ K) := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hx₁, hxK⟩, ⟨hx₂, _⟩⟩
    exact hF_sub hxK (subset_closure ⟨x, ⟨hx₁, hx₂⟩, rfl⟩)
  have hy_cl : ∀ {Z : Set X}, y ∈ closure (ι '' Z) → y ∈ closure (ι '' (Z ∩ K)) := by
    intro Z hyZ
    rw [mem_closure_iff]
    intro U hU hyU
    obtain ⟨_, ⟨⟨hxU, hxF⟩, ⟨x, hxZ, rfl⟩⟩⟩ := mem_closure_iff.mp hyZ
      (U ∩ interior F) (hU.inter isOpen_interior) ⟨hyU, mem_interior_iff_mem_nhds.mpr hF_nhds⟩
    exact ⟨ι x, hxU, ⟨x, ⟨hxZ, interior_subset (s := F) hxF⟩, rfl⟩⟩
  exact Set.disjoint_left.mp
    (hdisj_cl (Z₁ ∩ K) (Z₂ ∩ K) (hZ₁.inter hK_closed) (hZ₂.inter hK_closed) hdisjK)
    (hy_cl hy₁) (hy_cl hy₂)

/-- If disjoint closed subsets of $X$ have disjoint closures under a Hausdorff compactification
$\iota : X \to \gamma X$, then the canonical comparison map
`hι.stoneCechExtensionMap : StoneCech X → γX` is injective. -/
theorem injective_stoneCechExtensionMap_of_disjoint_closure (hι : IsHausdorffCompactification ι)
    (hdisj_cl : ∀ Z₁ Z₂ : Set X, IsClosed Z₁ → IsClosed Z₂ → Disjoint Z₁ Z₂ →
      Disjoint (closure (ι '' Z₁)) (closure (ι '' Z₂))) :
    Function.Injective hι.stoneCechExtensionMap := by
  intro z₁ z₂ hEq
  by_contra hne
  obtain ⟨U₁, U₂, hU₁, hU₂, hz₁U₁, hz₂U₂, hUdisj⟩ := t2_separation hne
  obtain ⟨F₁, ⟨hF₁_nhds, hF₁_closed⟩, hF₁_sub⟩ :=
    (closed_nhds_basis z₁).mem_iff.mp (hU₁.mem_nhds hz₁U₁)
  obtain ⟨F₂, ⟨hF₂_nhds, hF₂_closed⟩, hF₂_sub⟩ :=
    (closed_nhds_basis z₂).mem_iff.mp (hU₂.mem_nhds hz₂U₂)
  let Z₁ : Set X := stoneCechUnit ⁻¹' F₁
  let Z₂ : Set X := stoneCechUnit ⁻¹' F₂
  have hZ₁ : IsClosed Z₁ := hF₁_closed.preimage continuous_stoneCechUnit
  have hZ₂ : IsClosed Z₂ := hF₂_closed.preimage continuous_stoneCechUnit
  have hZdisj : Disjoint Z₁ Z₂ := by
    rw [Set.disjoint_iff]
    intro x ⟨hx₁, hx₂⟩
    exact Set.disjoint_left.mp hUdisj (hF₁_sub hx₁) (hF₂_sub hx₂)
  have hmem_cl : ∀ {z : StoneCech X} {F : Set (StoneCech X)}, F ∈ 𝓝 z →
      z ∈ closure (stoneCechUnit '' (stoneCechUnit ⁻¹' F)) := by
    intro z F hF
    rw [mem_closure_iff]
    intro W hW hzW
    obtain ⟨_, ⟨⟨hxW, hxF⟩, ⟨x, rfl⟩⟩⟩ :=
      denseRange_stoneCechUnit.inter_open_nonempty (W ∩ interior F) (hW.inter isOpen_interior)
        ⟨z, hzW, mem_interior_iff_mem_nhds.mpr hF⟩
    exact ⟨stoneCechUnit x, hxW, ⟨x, interior_subset (s := F) hxF, rfl⟩⟩
  have hmap_cl : ∀ {Z : Set X} {z : StoneCech X}, z ∈ closure (stoneCechUnit '' Z) →
      hι.stoneCechExtensionMap z ∈ closure (ι '' Z) := by
    intro Z z hz
    have himg : hι.stoneCechExtensionMap '' (stoneCechUnit '' Z) = ι '' Z := by
      rw [← Set.image_comp, hι.stoneCechExtensionMap_comp_stoneCechUnit]
    rw [← himg]
    exact image_closure_subset_closure_image hι.stoneCechExtensionMap.continuous ⟨z, hz, rfl⟩
  have hq₁ : hι.stoneCechExtensionMap z₁ ∈ closure (ι '' Z₁) := hmap_cl (hmem_cl hF₁_nhds)
  have hq₂ : hι.stoneCechExtensionMap z₂ ∈ closure (ι '' Z₂) := hmap_cl (hmem_cl hF₂_nhds)
  exact Set.disjoint_left.mp (hdisj_cl Z₁ Z₂ hZ₁ hZ₂ hZdisj) hq₁ (hEq ▸ hq₂)

/-- **Five-way characterization of the Stone--Čech compactification for normal spaces**: for any
Hausdorff compactification $\iota : X \to \gamma X$ of a normal space $X$, the following are
equivalent:
1. $(\gamma X, \iota)$ is equivalent to $(\beta X, \eta_X)$;
2. every continuous map $f : X \to T$ into a compact Hausdorff space $T : \mathrm{Type}\ u$
   extends continuously along $\iota$;
3. every continuous function $f : X \to [0, 1]$ extends continuously along $\iota$;
4. any two disjoint closed subsets of $X$ have disjoint closures in $\gamma X$;
5. for any two closed subsets $Z_1, Z_2 \subseteq X$,
   $\overline{\iota(Z_1 \cap Z_2)} = \overline{\iota(Z_1)} \cap \overline{\iota(Z_2)}$. -/
theorem isHausdorffCompactification_stoneCech_tfae_of_normalSpace [NormalSpace X]
    (hι : IsHausdorffCompactification ι) :
    List.TFAE [
      Nonempty (CompactificationEquiv ι (stoneCechUnit : X → StoneCech X)),
      ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (f : X → T),
        Continuous f → ∃ g : γX → T, Continuous g ∧ g ∘ ι = f,
      ∀ (f : X → unitInterval), Continuous f → ∃ g : γX → unitInterval, Continuous g ∧ g ∘ ι = f,
      ∀ Z₁ Z₂ : Set X, IsClosed Z₁ → IsClosed Z₂ → Disjoint Z₁ Z₂ →
        Disjoint (closure (ι '' Z₁)) (closure (ι '' Z₂)),
      ∀ Z₁ Z₂ : Set X, IsClosed Z₁ → IsClosed Z₂ →
        closure (ι '' (Z₁ ∩ Z₂)) = closure (ι '' Z₁) ∩ closure (ι '' Z₂)
    ] := by
  have h3 := isHausdorffCompactification_stoneCech_tfae hι
  tfae_have 1 ↔ 2 := h3.out 1 2
  tfae_have 2 ↔ 3 := h3.out 2 3
  tfae_have 3 → 4 := fun hext _ _ hZ₁ hZ₂ hdisj ↦
    disjoint_closure_image_of_unitInterval_ext hext hZ₁ hZ₂ hdisj
  tfae_have 4 → 5 := fun hdisj_cl _ _ hZ₁ hZ₂ ↦ by
    have := hι.compactSpace; have := hι.t2Space
    exact closure_image_inter_eq_of_disjoint_closure hι.continuous hdisj_cl hZ₁ hZ₂
  tfae_have 5 → 4 := fun hinter Z₁ Z₂ hZ₁ hZ₂ hdisj ↦ by
    rw [Set.disjoint_iff_inter_eq_empty, ← hinter Z₁ Z₂ hZ₁ hZ₂,
      Set.disjoint_iff_inter_eq_empty.mp hdisj, image_empty, closure_empty]
  tfae_have 4 → 1 := fun hdisj_cl ↦ by
    let q := hι.stoneCechExtensionMap
    have hbij : Function.Bijective q :=
      ⟨injective_stoneCechExtensionMap_of_disjoint_closure hι hdisj_cl,
        hι.isQuotientMap_stoneCechExtensionMap.surjective⟩
    let e : StoneCech X ≃ₜ γX :=
      have := hι.t2Space
      Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q hbij) q.continuous
    exact ⟨⟨e.symm, funext fun x ↦
      e.symm_apply_eq.mpr (hι.stoneCechExtensionMap_stoneCechUnit x).symm⟩⟩
  tfae_finish

/-- In any normal space $X$, disjoint closed subsets have disjoint closures in `StoneCech X`. -/
theorem disjoint_closure_stoneCechUnit_image_of_disjoint [NormalSpace X]
    {Z₁ Z₂ : Set X} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) (hdisj : Disjoint Z₁ Z₂) :
    Disjoint (closure (stoneCechUnit '' Z₁)) (closure (stoneCechUnit '' Z₂)) :=
  disjoint_closure_image_of_unitInterval_ext
    (fun _ hf ↦ ⟨stoneCechExtend hf, continuous_stoneCechExtend hf, stoneCechExtend_extends hf⟩)
    hZ₁ hZ₂ hdisj

/-- In any normal space $X$, closures in `StoneCech X` distribute over binary intersections of
closed subsets of $X$. -/
theorem closure_stoneCechUnit_image_inter_eq [NormalSpace X]
    {Z₁ Z₂ : Set X} (hZ₁ : IsClosed Z₁) (hZ₂ : IsClosed Z₂) :
    closure (stoneCechUnit '' (Z₁ ∩ Z₂)) =
      closure (stoneCechUnit '' Z₁) ∩ closure (stoneCechUnit '' Z₂) :=
  closure_image_inter_eq_of_disjoint_closure continuous_stoneCechUnit
    (fun _ _ h₁ h₂ hd ↦ disjoint_closure_stoneCechUnit_image_of_disjoint h₁ h₂ hd) hZ₁ hZ₂

end StoneCechChar

section ClosedSubspace

variable {X : Type u} [TopologicalSpace X]

/-- The canonical inclusion $Y \to \overline{\eta_X(Y)} \subseteq \beta X$ of a subspace
$Y \subseteq X$ into the closure of its Stone--Čech image. -/
noncomputable def stoneCechSubspaceInclusion (Y : Set X) (y : Y) :
    closure (stoneCechUnit '' Y) :=
  ⟨stoneCechUnit y.val, subset_closure ⟨y.val, y.property, rfl⟩⟩

theorem stoneCechSubspaceInclusion_def (Y : Set X) (y : Y) :
    stoneCechSubspaceInclusion Y y =
        ⟨stoneCechUnit y.val, subset_closure ⟨y.val, y.property, rfl⟩⟩ := rfl

@[simp, grind =]
theorem coe_stoneCechSubspaceInclusion (Y : Set X) (y : Y) :
    (stoneCechSubspaceInclusion Y y : StoneCech X) = stoneCechUnit y.val := rfl

/-- The inclusion `stoneCechSubspaceInclusion Y` is continuous. -/
@[continuity, fun_prop]
theorem continuous_stoneCechSubspaceInclusion (Y : Set X) :
    Continuous (stoneCechSubspaceInclusion Y) :=
  (continuous_stoneCechUnit.comp continuous_subtypeVal).subtype_mk _

/-- For any Tychonoff space $X$ and any subset $Y \subseteq X$, `stoneCechSubspaceInclusion Y`
is a Hausdorff compactification of $Y$. -/
theorem isHausdorffCompactification_stoneCechSubspaceInclusion [T35Space X] (Y : Set X) :
    IsHausdorffCompactification (stoneCechSubspaceInclusion Y) := by
  refine ⟨isCompact_iff_compactSpace.mp isClosed_closure.isCompact, inferInstance, ?_⟩
  have hemb : IsEmbedding (stoneCechSubspaceInclusion Y) :=
    IsEmbedding.of_comp (continuous_stoneCechSubspaceInclusion Y) continuous_subtypeVal
      (isEmbedding_stoneCechUnit.comp IsEmbedding.subtypeVal)
  refine { hemb with dense := fun ⟨z, hz⟩ ↦ ?_ }
  rw [closure_subtype]
  have himg : Subtype.val '' Set.range (stoneCechSubspaceInclusion Y) = stoneCechUnit '' Y := by
    ext w
    constructor
    · rintro ⟨_, ⟨y, rfl⟩, rfl⟩
      exact ⟨y.val, y.property, rfl⟩
    · rintro ⟨x, hxY, rfl⟩
      exact ⟨stoneCechSubspaceInclusion Y ⟨x, hxY⟩, ⟨⟨x, hxY⟩, rfl⟩, rfl⟩
  rwa [himg]

/-- **Closed subspace embedding in $\beta X$ (Engelking Cor. 3.6.8)**: for any $T_4$ space $X$ and
closed subset $Y \subseteq X$, the Stone--Čech compactification `StoneCech Y` is canonically
homeomorphic to `closure (stoneCechUnit '' Y)` inside `StoneCech X`. -/
noncomputable def stoneCechClosedSubspaceHomeomorph [T4Space X] {Y : Set X} (hY : IsClosed Y) :
    StoneCech Y ≃ₜ closure (stoneCechUnit '' Y) := by
  have hι := isHausdorffCompactification_stoneCechSubspaceInclusion Y
  have hdisj : ∀ Z₁ Z₂ : Set Y, IsClosed Z₁ → IsClosed Z₂ → Disjoint Z₁ Z₂ →
      Disjoint (closure (stoneCechSubspaceInclusion Y '' Z₁))
        (closure (stoneCechSubspaceInclusion Y '' Z₂)) := by
    intro Z₁ Z₂ hZ₁ hZ₂ hZdisj
    have hcl₁ : IsClosed ((Subtype.val : Y → X) '' Z₁) :=
      hY.isClosedEmbedding_subtypeVal.isClosedMap Z₁ hZ₁
    have hcl₂ : IsClosed ((Subtype.val : Y → X) '' Z₂) :=
      hY.isClosedEmbedding_subtypeVal.isClosedMap Z₂ hZ₂
    have hdisjX : Disjoint ((Subtype.val : Y → X) '' Z₁) ((Subtype.val : Y → X) '' Z₂) :=
      Set.disjoint_image_of_injective Subtype.val_injective hZdisj
    have hdisjβ := disjoint_closure_stoneCechUnit_image_of_disjoint hcl₁ hcl₂ hdisjX
    have himg : ∀ Z : Set Y, Subtype.val '' (stoneCechSubspaceInclusion Y '' Z) =
        stoneCechUnit '' ((Subtype.val : Y → X) '' Z) := fun Z ↦ by
      ext w
      constructor
      · rintro ⟨_, ⟨y, hyZ, rfl⟩, rfl⟩
        exact ⟨y.val, ⟨y, hyZ, rfl⟩, rfl⟩
      · rintro ⟨_, ⟨y, hyZ, rfl⟩, rfl⟩
        exact ⟨stoneCechSubspaceInclusion Y y, ⟨y, hyZ, rfl⟩, rfl⟩
    rw [Set.disjoint_iff]
    intro p ⟨hp₁, hp₂⟩
    have hval₁ : p.val ∈ closure (stoneCechUnit '' ((Subtype.val : Y → X) '' Z₁)) := by
      rw [← himg Z₁]
      exact image_closure_subset_closure_image continuous_subtypeVal ⟨p, hp₁, rfl⟩
    have hval₂ : p.val ∈ closure (stoneCechUnit '' ((Subtype.val : Y → X) '' Z₂)) := by
      rw [← himg Z₂]
      exact image_closure_subset_closure_image continuous_subtypeVal ⟨p, hp₂, rfl⟩
    exact Set.disjoint_left.mp hdisjβ hval₁ hval₂
  have hbij : Function.Bijective hι.stoneCechExtensionMap :=
    ⟨injective_stoneCechExtensionMap_of_disjoint_closure hι hdisj,
      hι.isQuotientMap_stoneCechExtensionMap.surjective⟩
  exact Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective _ hbij)
    hι.stoneCechExtensionMap.continuous

@[simp, grind =]
theorem stoneCechClosedSubspaceHomeomorph_stoneCechUnit [T4Space X] {Y : Set X} (hY : IsClosed Y)
    (y : Y) :
    stoneCechClosedSubspaceHomeomorph hY (stoneCechUnit y) = stoneCechSubspaceInclusion Y y :=
  (isHausdorffCompactification_stoneCechSubspaceInclusion Y).stoneCechExtensionMap_stoneCechUnit y

/-- Coercing `stoneCechClosedSubspaceHomeomorph hY (stoneCechUnit y)` to `StoneCech X` yields
`stoneCechUnit y.1`. -/
@[grind =]
theorem stoneCechClosedSubspaceHomeomorph_stoneCechUnit_coe [T4Space X] {Y : Set X}
    (hY : IsClosed Y) (y : Y) :
    (stoneCechClosedSubspaceHomeomorph hY (stoneCechUnit y) : StoneCech X) =
        stoneCechUnit y.val := by
  simp

@[simp]
theorem stoneCechClosedSubspaceHomeomorph_symm_inclusion [T4Space X] {Y : Set X}
    (hY : IsClosed Y) (y : Y) :
    (stoneCechClosedSubspaceHomeomorph hY).symm (stoneCechSubspaceInclusion Y y) =
      stoneCechUnit y :=
  (stoneCechClosedSubspaceHomeomorph hY).symm_apply_eq.mpr
    (stoneCechClosedSubspaceHomeomorph_stoneCechUnit hY y).symm

end ClosedSubspace

/-! ### 4. Weakly locally compact open and dense subspaces (Engelking Thm. 3.3.9) -/

section WeaklyLocallyCompactSubspaces

/-- **Local closedness of weakly locally compact subspaces**: every weakly locally compact subspace
$s$ of a Hausdorff space $Y$ is locally closed in $Y$. -/
theorem isLocallyClosed_of_weaklyLocallyCompactSpace {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {s : Set Y} [WeaklyLocallyCompactSpace s] : IsLocallyClosed s := by
  have hex : ∀ x : s, ∃ V : Set Y, IsOpen V ∧ x.val ∈ V ∧ V ∩ closure s ⊆ s := by
    intro x
    obtain ⟨K, hK_compact, hK_nhds⟩ := exists_compact_mem_nhds x
    rw [nhds_induced, mem_comap] at hK_nhds
    obtain ⟨W, hW_nhds, hW_sub⟩ := hK_nhds
    obtain ⟨V, hVW, hV_open, hxV⟩ := mem_nhds_iff.mp hW_nhds
    have hVs : V ∩ s ⊆ Subtype.val '' K := by
      rintro y ⟨hyV, hys⟩
      exact ⟨⟨y, hys⟩, hW_sub (hVW hyV), rfl⟩
    have hK_closed : IsClosed (Subtype.val '' K) :=
      (hK_compact.image continuous_subtypeVal).isClosed
    refine ⟨V, hV_open, hxV, ?_⟩
    calc
      V ∩ closure s ⊆ closure (V ∩ s) := hV_open.inter_closure
      _ ⊆ closure (Subtype.val '' K) := closure_mono hVs
      _ = Subtype.val '' K := hK_closed.closure_eq
      _ ⊆ s := by rintro _ ⟨⟨y, hys⟩, _, rfl⟩; exact hys
  choose V hV_open hxV hV_sub using hex
  refine ⟨⋃ x : s, V x, closure s, isOpen_iUnion hV_open, isClosed_closure, ?_⟩
  refine Subset.antisymm (fun y hy ↦ ⟨Set.mem_iUnion.mpr ⟨⟨y, hy⟩, hxV ⟨y, hy⟩⟩, subset_closure hy⟩)
    ?_
  rintro y ⟨hyU, hycl⟩
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hyU
  exact hV_sub x ⟨hx, hycl⟩

/-- **Openness of dense weakly locally compact subspaces**: every dense weakly locally compact
subspace of a Hausdorff space is open. -/
theorem isOpen_of_dense_of_weaklyLocallyCompactSpace {Y : Type u} [TopologicalSpace Y] [T2Space Y]
    {s : Set Y} (hs : Dense s) [WeaklyLocallyCompactSpace s] : IsOpen s := by
  obtain ⟨U, Z, hU, hZ, rfl⟩ := isLocallyClosed_of_weaklyLocallyCompactSpace (s := s)
  have hZ_univ : Z = Set.univ :=
    Set.univ_subset_iff.mp (hs.closure_eq ▸ hZ.closure_subset_iff.mpr Set.inter_subset_right)
  simpa [hZ_univ] using hU

/-- Every dense topological embedding $\iota : X \to Y$ into a Hausdorff space $Y$ maps every
weakly locally compact open subset $U \subseteq X$ to an open subset of $Y$. -/
theorem _root_.IsDenseEmbedding.isOpen_image_of_weaklyLocallyCompactSpace {X : Type u} {Y : Type v}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y] {ι : X → Y}
    (hι : IsDenseEmbedding ι) {U : Set X} (hU : IsOpen U) [WeaklyLocallyCompactSpace U] :
    IsOpen (ι '' U) := by
  let e : U ≃ₜ (ι '' U) := hι.isEmbedding.homeomorphImage U
  have : WeaklyLocallyCompactSpace (ι '' U) := e.symm.isClosedEmbedding.weaklyLocallyCompactSpace
  obtain ⟨W, Z, hW, hZ, hWZ⟩ := isLocallyClosed_of_weaklyLocallyCompactSpace (s := ι '' U)
  obtain ⟨V, hV_open, hV_pre⟩ := hι.isEmbedding.isInducing.isOpen_iff.mp hU
  have hV_inter : V ∩ Set.range ι = ι '' U := by
    ext y
    constructor
    · rintro ⟨hyV, x, rfl⟩
      have hxV : x ∈ ι ⁻¹' V := hyV
      rw [hV_pre] at hxV
      exact ⟨x, hxV, rfl⟩
    · rintro ⟨x, hxU, rfl⟩
      rw [← hV_pre] at hxU
      exact ⟨hxU, x, rfl⟩
  have hV_sub_Z : V ⊆ Z := calc
    V = V ∩ closure (Set.range ι) := by rw [hι.dense.closure_range, Set.inter_univ]
    _ ⊆ closure (V ∩ Set.range ι) := hV_open.inter_closure
    _ = closure (ι '' U) := by rw [hV_inter]
    _ ⊆ Z := hZ.closure_subset_iff.mpr (hWZ ▸ Set.inter_subset_right)
  have hEq : ι '' U = W ∩ V := by
    refine Subset.antisymm (fun y hy ↦ ⟨(hWZ ▸ hy).1, (hV_inter.symm ▸ hy).1⟩) ?_
    rintro y ⟨hyW, hyV⟩
    exact hWZ.symm ▸ ⟨hyW, hV_sub_Z hyV⟩
  rw [hEq]
  exact hW.inter hV_open

/-- Every weakly locally compact open subset $U$ of a Tychonoff space $X$ has open image
`stoneCechUnit '' U` in `StoneCech X`. -/
theorem isOpen_stoneCechUnit_image_of_weaklyLocallyCompactSpace {X : Type u} [TopologicalSpace X]
    [T35Space X] {U : Set X} (hU : IsOpen U) [WeaklyLocallyCompactSpace U] :
    IsOpen (stoneCechUnit '' U) :=
  isDenseEmbedding_stoneCechUnit.isOpen_image_of_weaklyLocallyCompactSpace hU

end WeaklyLocallyCompactSubspaces

/-! ### 5. Ultrafilter limits, Fibre Lemma, and compact-fiber remainder preservation -/

section UltrafilterLimits

variable {I : Type u} {X : Type v} [TopologicalSpace X]

/-- The *ultrafilter point limit* $\lim_U x$ of a family $x : I \to X$ along an ultrafilter
$U \in \mathrm{Ultrafilter}\ I$, defined via `Ultrafilter.extend x U`. -/
noncomputable def ultrafilterPointLim (x : I → X) (U : Ultrafilter I) : X :=
  Ultrafilter.extend x U

/-- Definitional equality between `ultrafilterPointLim` and `Ultrafilter.extend`. -/
theorem ultrafilterPointLim_eq_extend (x : I → X) (U : Ultrafilter I) :
    ultrafilterPointLim x U = Ultrafilter.extend x U := rfl

@[simp, grind =]
theorem ultrafilterPointLim_pure [T2Space X] (x : I → X) (i : I) :
    ultrafilterPointLim x (pure i) = x i :=
  ultrafilter_extend_pure x i

/-- In a compact Hausdorff space, `ultrafilterPointLim x U = y` if and only if the pushed-forward
ultrafilter `U.map x` converges to `y`. -/
@[simp]
theorem ultrafilterPointLim_eq_iff [CompactSpace X] [T2Space X] {x : I → X}
    {U : Ultrafilter I} {y : X} :
    ultrafilterPointLim x U = y ↔ (U.map x : Filter X) ≤ 𝓝 y :=
  ultrafilter_extend_eq_iff

/-- Continuity of `ultrafilterPointLim x : Ultrafilter I → X` into a compact Hausdorff space. -/
@[continuity, fun_prop]
theorem continuous_ultrafilterPointLim [CompactSpace X] [T2Space X] (x : I → X) :
    Continuous (ultrafilterPointLim x) :=
  continuous_ultrafilter_extend x

/-- In a compact Hausdorff space $X$, the singleton $\{\lim_U x\}$ equals the intersection
$\bigcap_{J \in U} \overline{x(J)}$. -/
theorem singleton_ultrafilterPointLim_eq_biInter_closure [CompactSpace X] [T2Space X]
    (x : I → X) (U : Ultrafilter I) :
    ({ultrafilterPointLim x U} : Set X) = ⋂ J ∈ U, closure (x '' J) := by
  ext y
  simp only [Set.mem_singleton_iff, Set.mem_iInter]
  constructor
  · rintro rfl J hJ
    refine mem_closure_iff_ultrafilter.mpr
      ⟨U.map x, ?_, ultrafilter_extend_eq_iff.mp (ultrafilterPointLim_eq_extend x U).symm⟩
    exact Ultrafilter.mem_map.mpr (Filter.mem_of_superset hJ (Set.subset_preimage_image x J))
  · intro hy
    rw [eq_comm, ultrafilterPointLim_eq_iff]
    intro s hs
    by_contra hs_not
    have hJ : (x ⁻¹' s)ᶜ ∈ U := Ultrafilter.compl_mem_iff_notMem.mpr hs_not
    obtain ⟨_, ⟨hx_int, ⟨i, hi, rfl⟩⟩⟩ :=
      mem_closure_iff.mp (hy _ hJ) (interior s) isOpen_interior
        (mem_interior_iff_mem_nhds.mpr hs)
    exact hi (interior_subset (s := s) hx_int)

/-- In a compact Hausdorff space, `ultrafilterPointLim x U` lies in `closure (Set.range x)`. -/
theorem ultrafilterPointLim_mem_closure [CompactSpace X] [T2Space X]
    (x : I → X) (U : Ultrafilter I) :
    ultrafilterPointLim x U ∈ closure (Set.range x) := by
  have hmem : ultrafilterPointLim x U ∈ ⋂ J ∈ U, closure (x '' J) := by
    rw [← singleton_ultrafilterPointLim_eq_biInter_closure]
    exact Set.mem_singleton _
  simpa only [Set.image_univ] using Set.mem_iInter₂.mp hmem Set.univ U.univ_mem

/-- For a discrete index space $I$, `pure : I → Ultrafilter I` is a Hausdorff compactification
of $I$. -/
theorem isHausdorffCompactification_pure [tI : TopologicalSpace I] [DiscreteTopology I] :
    IsHausdorffCompactification (pure : I → Ultrafilter I) := by
  refine ⟨inferInstance, inferInstance, ?_⟩
  have hbot : tI = ⊥ := DiscreteTopology.eq_bot
  subst hbot
  exact isDenseEmbedding_pure (α := I)

/-- Canonical equivalence between the ultrafilter compactification `(Ultrafilter I, pure)` and
`(StoneCech I, stoneCechUnit)` for any discrete topological space $I$. -/
noncomputable def compactificationEquivStoneCechOfDiscrete [TopologicalSpace I]
    [DiscreteTopology I] :
    CompactificationEquiv (pure : I → Ultrafilter I) (stoneCechUnit : I → StoneCech I) :=
  compactificationEquivStoneCechOfUnitIntervalExt isHausdorffCompactification_pure fun f _ ↦
    ⟨Ultrafilter.extend f, continuous_ultrafilter_extend f, ultrafilter_extend_extends f⟩

/-- For a discrete index space $I$ and any map $x : I \to X$ into a compact Hausdorff space $X$,
the ultrafilter limit `ultrafilterPointLim x U` coincides with `stoneCechExtend` applied to the
corresponding point `Ultrafilter.extend stoneCechUnit U : StoneCech I`. -/
theorem ultrafilterPointLim_eq_stoneCechExtend [TopologicalSpace I] [DiscreteTopology I]
    [CompactSpace X] [T2Space X] (x : I → X) (U : Ultrafilter I) :
    ultrafilterPointLim x U =
      stoneCechExtend (continuous_of_discreteTopology (f := x))
        (Ultrafilter.extend (stoneCechUnit : I → StoneCech I) U) := by
  have hEq : ultrafilterPointLim x =
      stoneCechExtend (continuous_of_discreteTopology (f := x)) ∘
        Ultrafilter.extend (stoneCechUnit : I → StoneCech I) := by
    refine Continuous.ext_on denseRange_pure (continuous_ultrafilterPointLim x)
      ((continuous_stoneCechExtend _).comp (continuous_ultrafilter_extend _)) ?_
    rintro _ ⟨i, rfl⟩
    simp
  exact congrFun hEq U

/-- The *ultrafilter set limit* $\lim_U (A_i \mid i \in I) := \bigcap_{J \in U}
\overline{\bigcup_{i \in J} A_i}$ of an indexed family of subsets $A : I \to \mathrm{Set}\ X$
along an ultrafilter $U \in \mathrm{Ultrafilter}\ I$. -/
def ultrafilterSetLim (A : I → Set X) (U : Ultrafilter I) : Set X :=
  ⋂ J ∈ U, closure (⋃ i ∈ J, A i)

theorem ultrafilterSetLim_def (A : I → Set X) (U : Ultrafilter I) :
    ultrafilterSetLim A U = ⋂ J ∈ U, closure (⋃ i ∈ J, A i) := rfl

@[simp, grind =]
theorem mem_ultrafilterSetLim_iff {A : I → Set X} {U : Ultrafilter I} {x : X} :
    x ∈ ultrafilterSetLim A U ↔ ∀ J ∈ U, x ∈ closure (⋃ i ∈ J, A i) := by
  simp [ultrafilterSetLim_def]

/-- Every ultrafilter set limit `ultrafilterSetLim A U` is a closed subset of $X$. -/
theorem isClosed_ultrafilterSetLim (A : I → Set X) (U : Ultrafilter I) :
    IsClosed (ultrafilterSetLim A U) :=
  isClosed_biInter fun _ _ ↦ isClosed_closure

/-- For singleton families $i \mapsto \{x_i\}$ in a compact Hausdorff space, the ultrafilter set
limit coincides with the singleton of the ultrafilter point limit. -/
theorem ultrafilterSetLim_singleton [CompactSpace X] [T2Space X] (x : I → X) (U : Ultrafilter I) :
    ultrafilterSetLim (fun i ↦ {x i}) U = {ultrafilterPointLim x U} := by
  rw [singleton_ultrafilterPointLim_eq_biInter_closure, ultrafilterSetLim_def]
  refine Set.iInter₂_congr fun J _ ↦ congrArg closure ?_
  ext y
  simp [eq_comm]

/-- If $f : \alpha \to \beta$ is injective, then the induced map `Ultrafilter.map f` on
ultrafilters is injective. -/
theorem ultrafilter_map_injective {α : Type u} {β : Type v} {f : α → β}
    (hf : Function.Injective f) : Function.Injective (Ultrafilter.map f) := by
  intro U V h
  ext s
  have h1 : f '' s ∈ U.map f ↔ f '' s ∈ V.map f := by rw [h]
  simpa only [Ultrafilter.mem_map, hf.preimage_image] using h1

end UltrafilterLimits

section FibreLemma

variable {X : Type u} {D : Type v} [TopologicalSpace X] [TopologicalSpace D] [DiscreteTopology D]

/-- For any continuous map $f : X \to D$ into a discrete space $D$ and any subset $J \subseteq D$,
the preimage of the basic clopen set $\{U \in \mathrm{Ultrafilter}\ D \mid J \in U\}$ under the
Stone--Čech extension $\beta(\mathrm{pure} \circ f) : \beta X \to \mathrm{Ultrafilter}\ D$ equals
$\overline{\eta_X(f^{-1}(J))}$. -/
theorem stoneCechExtend_pure_preimage_basic_eq_closure {f : X → D} (hf : Continuous f)
    (J : Set D) :
    stoneCechExtend
        ((continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf) ⁻¹'
      {U : Ultrafilter D | J ∈ U} =
        closure (stoneCechUnit '' (f ⁻¹' J)) := by
  let hpf : Continuous ((pure : D → Ultrafilter D) ∘ f) :=
    (continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf
  let F : StoneCech X → Ultrafilter D := stoneCechExtend hpf
  have hF : Continuous F := continuous_stoneCechExtend hpf
  have h_inter : F ⁻¹' {U : Ultrafilter D | J ∈ U} ∩ Set.range (stoneCechUnit : X → StoneCech X) =
      stoneCechUnit '' (f ⁻¹' J) := by
    ext z
    constructor
    · rintro ⟨hz, x, rfl⟩
      have hJx : J ∈ (pure (f x) : Ultrafilter D) := by
        simpa [F] using hz
      exact ⟨x, Ultrafilter.mem_pure.mp hJx, rfl⟩
    · rintro ⟨x, hxJ, rfl⟩
      refine ⟨?_, x, rfl⟩
      change J ∈ F (stoneCechUnit x)
      simpa [F] using hxJ
  refine Subset.antisymm ?_ ?_
  · calc
      F ⁻¹' {U : Ultrafilter D | J ∈ U}
        ⊆ closure (F ⁻¹' {U : Ultrafilter D | J ∈ U} ∩ Set.range stoneCechUnit) :=
          denseRange_stoneCechUnit.open_subset_closure_inter
            ((ultrafilter_isOpen_basic J).preimage hF)
      _ = closure (stoneCechUnit '' (f ⁻¹' J)) := by rw [h_inter]
  · refine closure_minimal ?_ ((ultrafilter_isClosed_basic J).preimage hF)
    rw [← h_inter]
    exact Set.inter_subset_left

/-- **Generalized Fibre Lemma**: for any continuous map $f : X \to D$ into a discrete space $D$
(without normality of $X$ or surjectivity of $f$) and any ultrafilter
$U \in \mathrm{Ultrafilter}\ D$, the fiber of $\beta(\mathrm{pure} \circ f) : \beta X \to
\mathrm{Ultrafilter}\ D$ over $U$ equals the ultrafilter set limit
$\lim_U (\eta_X(f^{-1}(d)) \mid d \in D)$. -/
theorem stoneCechExtend_pure_preimage_singleton_eq_ultrafilterSetLim {f : X → D}
    (hf : Continuous f) (U : Ultrafilter D) :
    stoneCechExtend
        ((continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf) ⁻¹' {U} =
      ultrafilterSetLim (fun d : D ↦ stoneCechUnit '' (f ⁻¹' {d})) U := by
  have hsing : ({U} : Set (Ultrafilter D)) = ⋂ J ∈ U, {V : Ultrafilter D | J ∈ V} := by
    ext V
    simp only [Set.mem_singleton_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ⟨fun h J hJ ↦ h ▸ hJ, fun h ↦ Ultrafilter.coe_le_coe.mp h⟩
  rw [hsing, Set.preimage_iInter₂, ultrafilterSetLim_def]
  refine Set.iInter₂_congr fun J _ ↦ ?_
  rw [stoneCechExtend_pure_preimage_basic_eq_closure hf J]
  refine congrArg closure ?_
  ext z
  simp only [Set.mem_image, Set.mem_preimage, Set.mem_iUnion, Set.mem_singleton_iff]
  exact ⟨fun ⟨x, hxJ, hxz⟩ ↦ ⟨f x, hxJ, x, rfl, hxz⟩,
    fun ⟨d, hdJ, x, hfx, hxz⟩ ↦ ⟨x, hfx ▸ hdJ, hxz⟩⟩

/-- If a fiber $f^{-1}(\{d\})$ of a continuous map $f : X \to D$ into a discrete space $D$ is
compact, then the fiber of $\beta(\mathrm{pure} \circ f)$ over `pure d` is precisely
$\eta_X(f^{-1}(\{d\}))$. -/
theorem stoneCechExtend_pure_preimage_pure_of_isCompact_fiber {f : X → D} (hf : Continuous f)
    {d : D} (hd : IsCompact (f ⁻¹' {d})) :
    stoneCechExtend
        ((continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf) ⁻¹'
      {pure d} =
        stoneCechUnit '' (f ⁻¹' {d}) := by
  let hpf : Continuous ((pure : D → Ultrafilter D) ∘ f) :=
    (continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf
  refine Subset.antisymm ?_ ?_
  · intro z hz
    have hz' : z ∈ stoneCechExtend hpf ⁻¹' {U : Ultrafilter D | ({d} : Set D) ∈ U} := by
      change ({d} : Set D) ∈ stoneCechExtend hpf z
      rw [Set.mem_preimage, Set.mem_singleton_iff] at hz
      rw [hz]
      exact Ultrafilter.mem_pure.mpr rfl
    rw [stoneCechExtend_pure_preimage_basic_eq_closure hf {d},
      (hd.image continuous_stoneCechUnit).isClosed.closure_eq] at hz'
    exact hz'
  · rintro _ ⟨x, hfx, rfl⟩
    change stoneCechExtend hpf (stoneCechUnit x) = pure d
    rw [stoneCechExtend_stoneCechUnit]
    exact congrArg pure hfx

/-- **Remainder preservation for compact-fiber maps to discrete spaces**: if $f : X \to D$ is a
continuous map into a discrete space $D$ whose fibers $f^{-1}(\{d\})$ are all compact, then
$\beta(\mathrm{pure} \circ f)$ sends the Stone--Čech remainder `X^*` into the ultrafilter
remainder `(Set.range pure)ᶜ`. -/
theorem stoneCechExtend_pure_notMem_range_pure_of_isCompact_fiber {f : X → D} (hf : Continuous f)
    (hcomp : ∀ d : D, IsCompact (f ⁻¹' {d}))
    {z : StoneCech X} (hz : z ∉ Set.range (stoneCechUnit : X → StoneCech X)) :
    stoneCechExtend
        ((continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf) z ∉
      Set.range (pure : D → Ultrafilter D) := by
  rintro ⟨d, hd⟩
  have hmem : z ∈ stoneCechExtend
      ((continuous_of_discreteTopology (f := (pure : D → Ultrafilter D))).comp hf) ⁻¹'
      {pure d} := by simpa only [Set.mem_preimage, Set.mem_singleton_iff] using hd.symm
  rw [stoneCechExtend_pure_preimage_pure_of_isCompact_fiber hf (hcomp d)] at hmem
  exact hz (Set.image_subset_range _ _ hmem)

end FibreLemma

/-! ### 6. Nontrivial positive and negative witnesses -/

section Witnesses

/-- **Positive witness for `CompactificationEquiv` on a nontrivial space**: on `ℕ`, the
ultrafilter compactification `(Ultrafilter ℕ, pure)` is equivalent to
`(StoneCech ℕ, stoneCechUnit)`. -/
theorem nonempty_compactificationEquiv_pure_stoneCechUnit_nat :
    Nonempty (CompactificationEquiv (pure : ℕ → Ultrafilter ℕ)
      (stoneCechUnit : ℕ → StoneCech ℕ)) :=
  ⟨compactificationEquivStoneCechOfDiscrete⟩

/-- **Negative witness for `CompactificationEquiv` on a nontrivial space**: on `ℕ`,
`(StoneCech ℕ, stoneCechUnit)` is not equivalent to the Alexandroff one-point compactification
`(OnePoint ℕ, (↑))`. -/
theorem not_nonempty_compactificationEquiv_stoneCechUnit_onePoint_nat :
    ¬ Nonempty (CompactificationEquiv (stoneCechUnit : ℕ → StoneCech ℕ)
      ((↑) : ℕ → OnePoint ℕ)) := fun ⟨e⟩ ↦
  CompactificationClass.not_nonempty_stoneCech_equiv_onePoint_of_infinite_discrete ℕ
    ⟨⟨e.toHomeomorph, e.apply_iota⟩⟩

end Witnesses

end TopologicalSpace
