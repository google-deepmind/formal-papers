module

public import PaperLib.AlgebraicTopology.PersistentHomology.Interleaving
public import PaperLib.AlgebraicTopology.PersistentHomology.IntervalModule

/-!
# Monotone Slices, Affine Line Restrictions, and Fibered Persistence

This module develops monotone slice restrictions `PaperLib.CategoryTheory.Preorder.restrictDiagram`
of persistence diagrams along monotone maps `γ : Q → P` and their whiskering functor
`PaperLib.CategoryTheory.Preorder.restrictDiagramFunctor`, proves identity, composition, and
interval-module pullback (`PaperLib.CategoryTheory.restrictIntervalModuleIso`), defines
multiparameter affine lines `PaperLib.CategoryTheory.Preorder.affineLine u b`, 1-parameter fibered
line slices `PaperLib.CategoryTheory.Preorder.lineSlice hu b F`, and
`PaperLib.CategoryTheory.realInterleavingDist`, establishes weighted line-slice interleaving
contraction (`c * d_I(F|_{ℓ_{u,b}}, G|_{ℓ_{u,b}}) ≤ d_I^diag(F, G)` for `0 < c` and
`∀ i, c ≤ u i`), and exhibits concrete sharpness (`=`), strict-gap (`<`), and `ModuleCat R`
upper-orthant finite/infinite diagonal interleaving separation witnesses on `Fin 2 → ℝ`.

## Main definitions

- `PaperLib.CategoryTheory.Preorder.restrictDiagram`,
  `PaperLib.CategoryTheory.Preorder.restrictDiagramFunctor`,
  `PaperLib.CategoryTheory.Preorder.restrictDiagramIso`: monotone slice restrictions and
  functoriality.
- `PaperLib.CategoryTheory.Preorder.affineLine`,
  `PaperLib.CategoryTheory.Preorder.lineSlice`: multiparameter affine lines and 1-parameter line
  slices.
- `PaperLib.CategoryTheory.Preorder.realShiftRay`,
  `PaperLib.CategoryTheory.realInterleavingDist`: 1-parameter shift ray and interleaving distance
  on `ℝ ⥤ C`.
- `PaperLib.CategoryTheory.restrictIntervalModuleIso`,
  `PaperLib.CategoryTheory.lineSliceIntervalModuleIso`: natural isomorphisms identifying monotone
  and affine-line pullbacks of interval persistence modules.
- `PaperLib.CategoryTheory.Interleaving.lineSlice`,
  `PaperLib.CategoryTheory.Interleaving.lineSliceReal`: explicit restrictions of multiparameter
  diagonal interleavings to 1-parameter affine line slices.
- `PaperLib.CategoryTheory.interleavingIntervalModuleIciAddDiagShiftRay`: canonical diagonal
  `c`-interleaving between shifted upper-orthant interval persistence modules on `Fin 2 → ℝ`.

## Main results

- `PaperLib.CategoryTheory.Preorder.monotone_affineLine`,
  `PaperLib.CategoryTheory.Preorder.monotone_realShiftRay`,
  `PaperLib.CategoryTheory.Preorder.affineLine_add_diagShiftRay_le`: monotonicity of affine lines
  and the real shift ray, together with coordinatewise shift domination.
- `PaperLib.CategoryTheory.ordConnected_preimage_of_monotone`: order-convexity of preimages along
  monotone maps.
- `PaperLib.CategoryTheory.mul_realInterleavingDist_lineSlice_le`,
  `PaperLib.CategoryTheory.ofReal_mul_realInterleavingDist_lineSlice_le`,
  `PaperLib.CategoryTheory.realInterleavingDist_lineSlice_le_of_one_le`: weighted line-slice
  interleaving contraction.
- `PaperLib.CategoryTheory.realInterleavingDist_lineSlice_upperOrthantFunctor`,
  `PaperLib.CategoryTheory.mul_realInterleavingDist_lineSlice_upperOrthantFunctor`,
  `PaperLib.CategoryTheory.realInterleavingDist_lineSlice_lt_diagInterleavingDist`: sharpness and
  strict-gap separation witnesses on `Fin 2 → ℝ`.
- `PaperLib.CategoryTheory.diagInterleavingDist_intervalModule_Ici_add_diagShiftRay`,
  `PaperLib.CategoryTheory.diagInterleavingDist_intervalModule_Ici_of_isZero`,
  `PaperLib.CategoryTheory.diagInterleavingDist_intervalModule_Ici_zero`,
  `PaperLib.CategoryTheory.diagInterleavingDist_intervalModule_Ici_empty`: exact finite (`c`) and
  infinite (`⊤`) diagonal interleaving distances for upper-orthant interval persistence modules
  over `R`.

## References

- M. Lesnick and M. Wright, *Interactive Visualization of 2-D Persistence Modules*, 2015,
  arXiv:1512.00180.
- M. B. Botnan and M. Lesnick, *An Introduction to Multiparameter Persistence*, in
  *Representations of Algebras and Related Structures*, EMS Series of Congress Reports (2023),
  DOI `10.4171/ecr/19/4`.
* Nello Blaser, Morten Brun, Odin Hoff Gardaa, Lars M. Salbu, *Core Bifiltration*,
  arXiv:2405.01214 (2024) (source licensed under CC BY 4.0).
-/

public section

open scoped NNReal ENNReal

universe v₁ v₂ u

namespace PaperLib.CategoryTheory

open _root_.CategoryTheory

namespace Preorder

section RestrictDiagram

variable {Q : Type*} {P : Type*} [Preorder Q] [Preorder P] {C : Type*} [Category* C]

/-- Monotone slice restriction `F|_γ := hγ.functor ⋙ F` of a persistence diagram
`F : Preorder.Diagram P C` along a monotone map `γ : Q → P`. -/
@[expose]
def restrictDiagram {γ : Q → P} (hγ : Monotone γ) (F : Preorder.Diagram P C) :
    Preorder.Diagram Q C := hγ.functor ⋙ F

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.restrictDiagram` as
`hγ.functor ⋙ F`. -/
lemma restrictDiagram_def {γ : Q → P} (hγ : Monotone γ) (F : Preorder.Diagram P C) :
    restrictDiagram hγ F = hγ.functor ⋙ F := rfl

/-- Object evaluation of `PaperLib.CategoryTheory.Preorder.restrictDiagram` at `q : Q`. -/
@[simp, grind =]
lemma restrictDiagram_obj {γ : Q → P} (hγ : Monotone γ) (F : Preorder.Diagram P C) (q : Q) :
    (restrictDiagram hγ F).obj q = F.obj (γ q) := rfl

/-- Morphism action of `PaperLib.CategoryTheory.Preorder.restrictDiagram` on `f : q₁ ⟶ q₂`. -/
@[simp]
lemma restrictDiagram_map {γ : Q → P} (hγ : Monotone γ) (F : Preorder.Diagram P C)
    {q₁ q₂ : Q} (f : q₁ ⟶ q₂) :
    (restrictDiagram hγ F).map f = F.map (homOfLE (hγ f.le)) := rfl

/-- Restricting any persistence diagram along `id : P → P` recovers `F` on the nose. -/
@[simp]
theorem restrictDiagram_id (F : Preorder.Diagram P C) :
    restrictDiagram monotone_id F = F := rfl

end RestrictDiagram

/-- Iterated monotone slice restriction satisfies `(F|_γ)|_τ = F|_{γ ∘ τ}` for composable monotone
maps `τ : S → Q` and `γ : Q → P`. -/
theorem restrictDiagram_comp {S Q P : Type*} [Preorder S] [Preorder Q] [Preorder P]
    {C : Type*} [Category* C] {τ : S → Q} {γ : Q → P}
    (hτ : Monotone τ) (hγ : Monotone γ) (F : Preorder.Diagram P C) :
    restrictDiagram hτ (restrictDiagram hγ F) = restrictDiagram (hγ.comp hτ) F := rfl

section RestrictDiagramFunctor

variable {Q : Type*} {P : Type*} [Preorder Q] [Preorder P] {C : Type*} [Category* C]

/-- Left-whiskering functor `Preorder.Diagram P C ⥤ Preorder.Diagram Q C` sending each diagram `F`
to `restrictDiagram hγ F` and each natural transformation `α : F ⟶ G` to `q ↦ α_{γ(q)}`. -/
@[expose]
def restrictDiagramFunctor {γ : Q → P} (hγ : Monotone γ) :
    Preorder.Diagram P C ⥤ Preorder.Diagram Q C := (Functor.whiskeringLeft Q P C).obj hγ.functor

/-- Definitional characterization of `PaperLib.CategoryTheory.Preorder.restrictDiagramFunctor`. -/
lemma restrictDiagramFunctor_def {γ : Q → P} (hγ : Monotone γ) :
    restrictDiagramFunctor (C := C) hγ = (Functor.whiskeringLeft Q P C).obj hγ.functor := rfl

/-- Object action of `PaperLib.CategoryTheory.Preorder.restrictDiagramFunctor` on `F`. -/
@[simp, grind =]
lemma restrictDiagramFunctor_obj {γ : Q → P} (hγ : Monotone γ) (F : Preorder.Diagram P C) :
    (restrictDiagramFunctor hγ).obj F = restrictDiagram hγ F := rfl

/-- Component at `q` of `PaperLib.CategoryTheory.Preorder.restrictDiagramFunctor` on
`α : F ⟶ G`. -/
@[simp, grind =]
lemma restrictDiagramFunctor_map_app {γ : Q → P} (hγ : Monotone γ)
    {F G : Preorder.Diagram P C} (α : F ⟶ G) (q : Q) :
    ((restrictDiagramFunctor hγ).map α).app q = α.app (γ q) := rfl

/-- Natural isomorphism `restrictDiagram hγ F ≅ restrictDiagram hγ G` induced by restricting a
natural isomorphism `e : F ≅ G` along `γ : Q → P`. -/
@[expose]
def restrictDiagramIso {γ : Q → P} (hγ : Monotone γ) {F G : Preorder.Diagram P C} (e : F ≅ G) :
    restrictDiagram hγ F ≅ restrictDiagram hγ G := (restrictDiagramFunctor hγ).mapIso e

/-- Definitional characterization of `PaperLib.CategoryTheory.Preorder.restrictDiagramIso`. -/
lemma restrictDiagramIso_def {γ : Q → P} (hγ : Monotone γ) {F G : Preorder.Diagram P C}
    (e : F ≅ G) :
    restrictDiagramIso hγ e = (restrictDiagramFunctor hγ).mapIso e := rfl

/-- Forward component at `q` of `PaperLib.CategoryTheory.Preorder.restrictDiagramIso`. -/
@[simp, grind =]
lemma restrictDiagramIso_hom_app {γ : Q → P} (hγ : Monotone γ) {F G : Preorder.Diagram P C}
    (e : F ≅ G) (q : Q) :
    (restrictDiagramIso hγ e).hom.app q = e.hom.app (γ q) := rfl

/-- Inverse component at `q` of `PaperLib.CategoryTheory.Preorder.restrictDiagramIso`. -/
@[simp, grind =]
lemma restrictDiagramIso_inv_app {γ : Q → P} (hγ : Monotone γ) {F G : Preorder.Diagram P C}
    (e : F ≅ G) (q : Q) :
    (restrictDiagramIso hγ e).inv.app q = e.inv.app (γ q) := rfl

end RestrictDiagramFunctor

section AffineLine

/-- Multiparameter affine line `ℓ_{u, b} : ℝ → (ι → ℝ)` with direction `u` and basepoint `b`,
defined coordinatewise by `ℓ_{u, b}(t)_i = b_i + t * u_i`. -/
@[expose]
def affineLine {ι : Type*} (u b : ι → ℝ) (t : ℝ) : ι → ℝ := fun i ↦ b i + t * u i

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.affineLine`. -/
lemma affineLine_def {ι : Type*} (u b : ι → ℝ) (t : ℝ) :
    affineLine u b t = fun i ↦ b i + t * u i := rfl

/-- Coordinate evaluation of `PaperLib.CategoryTheory.Preorder.affineLine` at `i : ι`. -/
@[simp, grind =]
lemma affineLine_apply {ι : Type*} (u b : ι → ℝ) (t : ℝ) (i : ι) :
    affineLine u b t i = b i + t * u i := rfl

/-- At parameter `t = 0`, `PaperLib.CategoryTheory.Preorder.affineLine u b 0` recovers `b`. -/
@[simp]
lemma affineLine_zero {ι : Type*} (u b : ι → ℝ) : affineLine u b 0 = b := by
  ext i; simp

/-- Coordinatewise parameter-shift identity `ℓ_{u, b}(t + δ)_i = ℓ_{u, b}(t)_i + δ * u_i`. -/
lemma affineLine_add {ι : Type*} (u b : ι → ℝ) (t δ : ℝ) (i : ι) :
    affineLine u b (t + δ) i = affineLine u b t i + δ * u i := by
  simp only [affineLine_apply, add_mul, add_assoc]

/-- Coordinatewise monotonicity of `affineLine u b : ℝ → (ι → ℝ)` whenever `0 ≤ u`. -/
theorem monotone_affineLine {ι : Type*} {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) :
    Monotone (affineLine u b) :=
  fun _ _ ht i ↦ add_le_add_right (mul_le_mul_of_nonneg_right ht (hu i)) (b i)

/-- If `u : ι → ℝ` satisfies `∀ i, (c : ℝ) ≤ u i` for `0 < c` (`c : ℝ≥0`), then advancing along
`affineLine u b` by `ε / c` dominates `diagShiftRay ι ε` at every `t : ℝ`. -/
theorem affineLine_add_diagShiftRay_le {ι : Type*} {u : ι → ℝ} {c : ℝ≥0} (hc : 0 < c)
    (hu_c : ∀ i : ι, (c : ℝ) ≤ u i) (b : ι → ℝ) (ε : ℝ≥0) (t : ℝ) :
    affineLine u b t + diagShiftRay ι ε ≤ affineLine u b (t + ((ε / c : ℝ≥0) : ℝ)) := by
  intro i
  rw [Pi.add_apply, diagShiftRay_apply, affineLine_add]
  refine add_le_add_right ?_ (affineLine u b t i)
  have hcancel : ((ε / c : ℝ≥0) : ℝ) * (c : ℝ) = (ε : ℝ) := by
    exact_mod_cast div_mul_cancel₀ ε hc.ne'
  calc
    (ε : ℝ) = ((ε / c : ℝ≥0) : ℝ) * (c : ℝ) := hcancel.symm
    _ ≤ ((ε / c : ℝ≥0) : ℝ) * u i :=
      mul_le_mul_of_nonneg_left (hu_c i) (NNReal.coe_nonneg (ε / c))

end AffineLine

section LineSlice

attribute [local instance 2000] _root_.Preorder.smallCategory

variable {ι : Type*} {C : Type*} [Category* C]

/-- Single-parameter fibered line slice `F|_{ℓ_{u, b}} : ℝ ⥤ C` of a multiparameter persistence
diagram `F : Preorder.Diagram (ι → ℝ) C` along `affineLine u b` (`0 ≤ u`). -/
@[expose]
def lineSlice {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (F : Preorder.Diagram (ι → ℝ) C) : ℝ ⥤ C :=
  restrictDiagram (monotone_affineLine hu b) F

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.lineSlice`. -/
lemma lineSlice_def {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (F : Preorder.Diagram (ι → ℝ) C) :
    lineSlice hu b F = restrictDiagram (monotone_affineLine hu b) F := rfl

/-- Object evaluation of `PaperLib.CategoryTheory.Preorder.lineSlice` at `t : ℝ`. -/
@[simp, grind =]
lemma lineSlice_obj {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (F : Preorder.Diagram (ι → ℝ) C) (t : ℝ) :
    (lineSlice hu b F).obj t = F.obj (affineLine u b t) := rfl

/-- Morphism action of `PaperLib.CategoryTheory.Preorder.lineSlice` on `f : t₁ ⟶ t₂`. -/
@[simp]
lemma lineSlice_map {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (F : Preorder.Diagram (ι → ℝ) C)
    {t₁ t₂ : ℝ} (f : t₁ ⟶ t₂) :
    (lineSlice hu b F).map f = F.map (homOfLE (monotone_affineLine hu b f.le)) := rfl

end LineSlice

section RealShiftRay

/-- Canonical single-parameter shift ray `δ ↦ (δ : ℝ)` on `ℝ`. -/
@[expose]
def realShiftRay : ℝ≥0 →+ ℝ where
  toFun δ := (δ : ℝ)
  map_zero' := NNReal.coe_zero
  map_add' := NNReal.coe_add

/-- Definitional unfolding of `PaperLib.CategoryTheory.Preorder.realShiftRay`. -/
lemma realShiftRay_def : realShiftRay =
    { toFun := fun δ ↦ (δ : ℝ), map_zero' := NNReal.coe_zero, map_add' := NNReal.coe_add } := rfl

/-- Evaluation of `PaperLib.CategoryTheory.Preorder.realShiftRay` at `δ : ℝ≥0`. -/
@[simp, grind =]
lemma realShiftRay_apply (δ : ℝ≥0) : realShiftRay δ = (δ : ℝ) := rfl

/-- Monotonicity of `PaperLib.CategoryTheory.Preorder.realShiftRay`. -/
lemma monotone_realShiftRay : Monotone realShiftRay :=
  fun _ _ hab ↦ NNReal.coe_le_coe.mpr hab

end RealShiftRay

end Preorder

section RealInterleavingDistance

variable {C : Type*} [Category* C]

/-- Standard single-parameter extended interleaving distance `d_I(F, G)` in `ℝ≥0∞` on `ℝ ⥤ C`
along `Preorder.realShiftRay`. -/
@[expose]
noncomputable def realInterleavingDist (F G : ℝ ⥤ C) : ℝ≥0∞ :=
  interleavingDist Preorder.realShiftRay Preorder.monotone_realShiftRay F G

/-- Definitional unfolding of `PaperLib.CategoryTheory.realInterleavingDist`. -/
lemma realInterleavingDist_def (F G : ℝ ⥤ C) :
    realInterleavingDist F G =
      interleavingDist Preorder.realShiftRay Preorder.monotone_realShiftRay F G := rfl

/-- Naturally isomorphic 1-parameter diagrams have `realInterleavingDist` equal to `0`. -/
theorem realInterleavingDist_eq_zero_of_iso {F G : ℝ ⥤ C} (e : F ≅ G) :
    realInterleavingDist F G = 0 :=
  interleavingDist_eq_zero_of_iso _ _ e

/-- Self-distance of any 1-parameter diagram under `PaperLib.CategoryTheory.realInterleavingDist`
is `0`. -/
@[simp]
theorem realInterleavingDist_self (F : ℝ ⥤ C) : realInterleavingDist F F = 0 :=
  interleavingDist_self _ _ F

/-- Symmetry of `PaperLib.CategoryTheory.realInterleavingDist`. -/
theorem realInterleavingDist_comm (F G : ℝ ⥤ C) :
    realInterleavingDist F G = realInterleavingDist G F :=
  interleavingDist_comm _ _ F G

/-- Triangle inequality for `PaperLib.CategoryTheory.realInterleavingDist` in `ℝ≥0∞`. -/
theorem realInterleavingDist_triangle (F G H : ℝ ⥤ C) :
    realInterleavingDist F H ≤ realInterleavingDist F G + realInterleavingDist G H :=
  interleavingDist_triangle _ _ F G H

end RealInterleavingDistance

section IntervalPullback

variable {Q : Type v₁} {P : Type v₂} [Preorder Q] [Preorder P]

/-- Pulling back an order-convex subset `I : Set P` along any monotone map `γ : Q → P` yields an
order-convex subset `γ ⁻¹' I : Set Q`. -/
theorem ordConnected_preimage_of_monotone (I : Set P) [hI : I.OrdConnected]
    {γ : Q → P} (hγ : Monotone γ) : (γ ⁻¹' I).OrdConnected := hI.preimage_mono hγ

/-- Explicit natural isomorphism identifying the interval persistence module on the monotone
preimage `γ ⁻¹' I` with `Preorder.restrictDiagram hγ (intervalModule R I)`. -/
@[expose]
noncomputable def restrictIntervalModuleIso (R : Type u) [Ring R] (I : Set P)
    [hI : I.OrdConnected] {γ : Q → P} (hγ : Monotone γ) :
    @intervalModule Q _ R _ (γ ⁻¹' I) (hI.preimage_mono hγ) ≅
      Preorder.restrictDiagram hγ (intervalModule R I) :=
  let _ : (γ ⁻¹' I).OrdConnected := hI.preimage_mono hγ
  NatIso.ofComponents (fun q ↦ Iso.refl ((intervalModule R I).obj (γ q))) fun {q₁ q₂} f ↦ by
    refine ModuleCat.hom_ext <| LinearMap.ext fun g ↦ funext fun hq₂ ↦ ?_
    change (intervalModule R (γ ⁻¹' I)).map f g hq₂ =
      (intervalModule R I).map (homOfLE (hγ f.le)) g hq₂
    by_cases hq₁ : q₁ ∈ γ ⁻¹' I
    · have hγq₁ : γ q₁ ∈ I := hq₁
      have h₁ := @intervalModule_map_apply_of_mem Q _ R _ (γ ⁻¹' I) _ q₁ q₂ f hq₁ hq₂ g
      have h₂ :=
        @intervalModule_map_apply_of_mem P _ R _ I _ (γ q₁) (γ q₂) (homOfLE (hγ f.le)) hγq₁ hq₂ g
      exact h₁.trans h₂.symm
    · have hγq₁ : γ q₁ ∉ I := hq₁
      have h₁ := @intervalModule_map_eq_zero_of_notMem_left Q _ R _ (γ ⁻¹' I) _ q₁ q₂ f hq₁
      have h₂ :=
        @intervalModule_map_eq_zero_of_notMem_left P _ R _ I _ (γ q₁) (γ q₂)
          (homOfLE (hγ f.le)) hγq₁
      rw [h₁, h₂]
      rfl

/-- Forward component at `q` of `PaperLib.CategoryTheory.restrictIntervalModuleIso`. -/
@[simp]
lemma restrictIntervalModuleIso_hom_app (R : Type u) [Ring R] (I : Set P) [I.OrdConnected]
    {γ : Q → P} (hγ : Monotone γ) (q : Q) :
    (restrictIntervalModuleIso R I hγ).hom.app q = 𝟙 ((intervalModule R I).obj (γ q)) := rfl

/-- Inverse component at `q` of `PaperLib.CategoryTheory.restrictIntervalModuleIso`. -/
@[simp]
lemma restrictIntervalModuleIso_inv_app (R : Type u) [Ring R] (I : Set P) [I.OrdConnected]
    {γ : Q → P} (hγ : Monotone γ) (q : Q) :
    (restrictIntervalModuleIso R I hγ).inv.app q = 𝟙 ((intervalModule R I).obj (γ q)) := rfl

end IntervalPullback

section LineSliceIntervalPullback

attribute [local instance 2000] _root_.Preorder.smallCategory

/-- Restricting `intervalModule R I` on `ι → ℝ` along `Preorder.affineLine u b` (`0 ≤ u`) is
naturally isomorphic to the 1-parameter interval persistence module on
`Preorder.affineLine u b ⁻¹' I`. -/
@[expose]
noncomputable def lineSliceIntervalModuleIso {ι : Type v₁} (R : Type u) [Ring R]
    (I : Set (ι → ℝ)) [hI : I.OrdConnected] {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) :
    Preorder.lineSlice hu b (intervalModule R I) ≅
      @intervalModule ℝ _ R _ (Preorder.affineLine u b ⁻¹' I)
        (hI.preimage_mono (Preorder.monotone_affineLine hu b)) :=
  (restrictIntervalModuleIso R I (Preorder.monotone_affineLine hu b)).symm

/-- Forward component at `t` of `PaperLib.CategoryTheory.lineSliceIntervalModuleIso`. -/
@[simp]
lemma lineSliceIntervalModuleIso_hom_app {ι : Type v₁} (R : Type u) [Ring R]
    (I : Set (ι → ℝ)) [I.OrdConnected] {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (t : ℝ) :
    (lineSliceIntervalModuleIso R I hu b).hom.app t =
      𝟙 ((intervalModule R I).obj (Preorder.affineLine u b t)) := rfl

/-- Inverse component at `t` of `PaperLib.CategoryTheory.lineSliceIntervalModuleIso`. -/
@[simp]
lemma lineSliceIntervalModuleIso_inv_app {ι : Type v₁} (R : Type u) [Ring R]
    (I : Set (ι → ℝ)) [I.OrdConnected] {u : ι → ℝ} (hu : 0 ≤ u) (b : ι → ℝ) (t : ℝ) :
    (lineSliceIntervalModuleIso R I hu b).inv.app t =
      𝟙 ((intervalModule R I).obj (Preorder.affineLine u b t)) := rfl

end LineSliceIntervalPullback

section LineSliceInterleaving

attribute [local instance 2000] _root_.Preorder.smallCategory

variable {ι : Type*} {C : Type*} [Category* C]

/-- Explicit restriction of a multiparameter `diagShiftRay ι ε`-interleaving between `F` and `G` on
`ι → ℝ` to a 1-parameter `(ε / c)`-interleaving between their affine line slices along
`Preorder.affineLine u b`, whenever `0 < c` (`c : ℝ≥0`) and `∀ i, (c : ℝ) ≤ u i`. -/
@[expose]
noncomputable def Interleaving.lineSlice {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hu_c : ∀ i : ι, (c : ℝ) ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) :
    Interleaving
      (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b F)
      (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b G)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay (ε / c)) where
  φ t :=
    I.φ (Preorder.affineLine u b t) ≫
      G.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t))
  ψ t :=
    I.ψ (Preorder.affineLine u b t) ≫
      F.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t))
  naturality_φ ht := by
    dsimp only [Preorder.lineSlice_obj, Preorder.lineSlice_map]
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc
        (Preorder.monotone_affineLine (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b ht),
      ← G.map_comp, ← G.map_comp]
    exact congrArg (I.φ _ ≫ G.map ·) (Subsingleton.elim _ _)
  naturality_ψ ht := by
    dsimp only [Preorder.lineSlice_obj, Preorder.lineSlice_map]
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc
        (Preorder.monotone_affineLine (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b ht),
      ← F.map_comp, ← F.map_comp]
    exact congrArg (I.ψ _ ≫ F.map ·) (Subsingleton.elim _ _)
  φ_ψ t := by
    dsimp only [Preorder.lineSlice_obj, Preorder.lineSlice_map, Preorder.realShiftRay_apply]
    simp_rw [Category.assoc]
    rw [I.naturality_ψ_assoc (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t),
      I.φ_ψ_assoc, ← F.map_comp, ← F.map_comp]
    exact congrArg F.map (Subsingleton.elim _ _)
  ψ_φ t := by
    dsimp only [Preorder.lineSlice_obj, Preorder.lineSlice_map, Preorder.realShiftRay_apply]
    simp_rw [Category.assoc]
    rw [I.naturality_φ_assoc (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t),
      I.ψ_φ_assoc, ← G.map_comp, ← G.map_comp]
    exact congrArg G.map (Subsingleton.elim _ _)

/-- Forward shift component at `t` of `PaperLib.CategoryTheory.Interleaving.lineSlice`. -/
@[simp, grind =]
lemma Interleaving.lineSlice_φ {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hu_c : ∀ i : ι, (c : ℝ) ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) (t : ℝ) :
    (I.lineSlice hc hu_c b).φ t =
      I.φ (Preorder.affineLine u b t) ≫
        G.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t)) := rfl

/-- Backward shift component at `t` of `PaperLib.CategoryTheory.Interleaving.lineSlice`. -/
@[simp, grind =]
lemma Interleaving.lineSlice_ψ {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hu_c : ∀ i : ι, (c : ℝ) ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) (t : ℝ) :
    (I.lineSlice hc hu_c b).ψ t =
      I.ψ (Preorder.affineLine u b t) ≫
        F.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le hc hu_c b ε t)) := rfl

/-- Real-constant formulation of `PaperLib.CategoryTheory.Interleaving.lineSlice` for a positive
real lower bound `0 < c` (`c : ℝ`) satisfying `∀ i, c ≤ u i`. -/
@[expose]
noncomputable def Interleaving.lineSliceReal {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ}
    {c : ℝ} (hc : 0 < c) (hu_c : ∀ i : ι, c ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) :
    Interleaving
      (Preorder.lineSlice (fun i ↦ hc.le.trans (hu_c i)) b F)
      (Preorder.lineSlice (fun i ↦ hc.le.trans (hu_c i)) b G)
      (monotone_shift_nonneg Preorder.monotone_realShiftRay (ε / ⟨c, hc.le⟩)) :=
  I.lineSlice (Nonneg.mk_lt_mk.mpr hc) hu_c b

/-- Forward shift component at `t` of `PaperLib.CategoryTheory.Interleaving.lineSliceReal`. -/
@[simp, grind =]
lemma Interleaving.lineSliceReal_φ {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hu_c : ∀ i : ι, c ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) (t : ℝ) :
    (I.lineSliceReal hc hu_c b).φ t =
      I.φ (Preorder.affineLine u b t) ≫
        G.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le
          (Nonneg.mk_lt_mk.mpr hc) hu_c b ε t)) := rfl

/-- Backward shift component at `t` of `PaperLib.CategoryTheory.Interleaving.lineSliceReal`. -/
@[simp, grind =]
lemma Interleaving.lineSliceReal_ψ {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hu_c : ∀ i : ι, c ≤ u i) (b : ι → ℝ) {ε : ℝ≥0}
    (I : Interleaving F G (monotone_shift_nonneg (Preorder.monotone_diagShiftRay ι) ε)) (t : ℝ) :
    (I.lineSliceReal hc hu_c b).ψ t =
      I.ψ (Preorder.affineLine u b t) ≫
        F.map (homOfLE (Preorder.affineLine_add_diagShiftRay_le
          (Nonneg.mk_lt_mk.mpr hc) hu_c b ε t)) := rfl

/-- Weighted line-slice interleaving contraction (`c : ℝ≥0`): whenever `0 < c` and
`∀ i, (c : ℝ) ≤ u i`, `(c : ℝ≥0∞) * d_I(F|_{ℓ_{u, b}}, G|_{ℓ_{u, b}}) ≤ d_I^diag(F, G)`. -/
theorem mul_realInterleavingDist_lineSlice_le
    {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ≥0}
    (hc : 0 < c) (hu_c : ∀ i : ι, (c : ℝ) ≤ u i) (b : ι → ℝ) :
    (c : ℝ≥0∞) * realInterleavingDist
      (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b F)
      (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b G) ≤
      diagInterleavingDist F G := by
  rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
  rintro _ ⟨ε, ⟨I⟩, rfl⟩
  have hslice :
      realInterleavingDist
        (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b F)
        (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b G) ≤
        ((ε / c : ℝ≥0) : ℝ≥0∞) := by
    rw [realInterleavingDist_def]
    exact interleavingDist_le_of_interleaving (I.lineSlice hc hu_c b)
  calc
    (c : ℝ≥0∞) * realInterleavingDist
        (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b F)
        (Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) b G)
      ≤ (c : ℝ≥0∞) * ((ε / c : ℝ≥0) : ℝ≥0∞) := mul_le_mul_right hslice (c : ℝ≥0∞)
    _ = ((c * (ε / c) : ℝ≥0) : ℝ≥0∞) := (ENNReal.coe_mul c (ε / c)).symm
    _ = (ε : ℝ≥0∞) := by rw [mul_div_cancel₀ ε hc.ne']

/-- Weighted line-slice interleaving contraction (`c : ℝ`): for any `0 < c` with `∀ i, c ≤ u i`
and any basepoint `b : ι → ℝ`,
`ENNReal.ofReal c * d_I(F|_{ℓ_{u, b}}, G|_{ℓ_{u, b}}) ≤ d_I^diag(F, G)`. -/
theorem ofReal_mul_realInterleavingDist_lineSlice_le
    {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ} {c : ℝ}
    (hc : 0 < c) (hu_c : ∀ i : ι, c ≤ u i) (b : ι → ℝ) :
    ENNReal.ofReal c * realInterleavingDist
      (Preorder.lineSlice (fun i ↦ hc.le.trans (hu_c i)) b F)
      (Preorder.lineSlice (fun i ↦ hc.le.trans (hu_c i)) b G) ≤
      diagInterleavingDist F G := by
  let c₀ : ℝ≥0 := ⟨c, hc.le⟩
  have hc₀ : 0 < c₀ := Nonneg.mk_lt_mk.mpr hc
  rw [ENNReal.ofReal_eq_coe_nnreal hc.le]
  exact mul_realInterleavingDist_lineSlice_le hc₀ hu_c b

/-- Unit-slope line-slice contraction: whenever `∀ i, 1 ≤ u i`, restricting `F` and `G` to any
affine line `Preorder.affineLine u b` is 1-Lipschitz from `diagInterleavingDist` to
`realInterleavingDist`. -/
theorem realInterleavingDist_lineSlice_le_of_one_le
    {F G : Preorder.Diagram (ι → ℝ) C} {u : ι → ℝ}
    (hu₁ : ∀ i : ι, 1 ≤ u i) (b : ι → ℝ) :
    realInterleavingDist
      (Preorder.lineSlice (fun i ↦ zero_le_one.trans (hu₁ i)) b F)
      (Preorder.lineSlice (fun i ↦ zero_le_one.trans (hu₁ i)) b G) ≤
      diagInterleavingDist F G := by
  simpa only [ENNReal.coe_one, one_mul] using
    mul_realInterleavingDist_lineSlice_le zero_lt_one hu₁ b

end LineSliceInterleaving

section SharpnessWitnesses

attribute [local instance 2000] _root_.Preorder.smallCategory

/-- Exact 1-parameter slice distance on `Fin 2 → ℝ`: along `u = Preorder.diagShiftRay (Fin 2) c`
(`0 < c`) through `0`, the line slices of `upperOrthantFunctor 0` and
`upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1)` have 1-parameter interleaving distance
`((c⁻¹ : ℝ≥0) : ℝ≥0∞)`. -/
theorem realInterleavingDist_lineSlice_upperOrthantFunctor {c : ℝ≥0} (hc : 0 < c) :
    realInterleavingDist
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) c) 0
        (upperOrthantFunctor (0 : Fin 2 → ℝ)))
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) c) 0
        (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1))) =
      ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := by
  have hu_c : ∀ i : Fin 2, (c : ℝ) ≤ Preorder.diagShiftRay (Fin 2) c i := fun _ ↦ le_rfl
  let F₀ := Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) 0
    (upperOrthantFunctor (0 : Fin 2 → ℝ))
  let F₁ := Preorder.lineSlice (fun i ↦ (NNReal.coe_nonneg c).trans (hu_c i)) 0
    (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1))
  refine le_antisymm ?_ ?_
  · have hmul : (c : ℝ≥0∞) * realInterleavingDist F₀ F₁ ≤ 1 := by
      simpa only [diagInterleavingDist_upperOrthantFunctor_diagShiftRay_one] using
        mul_realInterleavingDist_lineSlice_le (F := upperOrthantFunctor (0 : Fin 2 → ℝ))
          (G := upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1)) hc hu_c 0
    calc
      realInterleavingDist F₀ F₁
        = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * ((c : ℝ≥0∞) * realInterleavingDist F₀ F₁) := by
          rw [← mul_assoc, ← ENNReal.coe_mul, inv_mul_cancel₀ hc.ne', ENNReal.coe_one, one_mul]
      _ ≤ ((c⁻¹ : ℝ≥0) : ℝ≥0∞) * 1 := mul_le_mul_right hmul _
      _ = ((c⁻¹ : ℝ≥0) : ℝ≥0∞) := mul_one _
  · rw [realInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨J⟩, rfl⟩
    rw [ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_inv]
    have hx₀ : F₀.obj 0 := ⟨fun _ ↦ by simp⟩
    have hφ : Preorder.diagShiftRay (Fin 2) 1 ≤
        Preorder.affineLine (Preorder.diagShiftRay (Fin 2) c) 0 (0 + Preorder.realShiftRay δ) :=
      (J.φ 0 hx₀).down
    have h0 := hφ 0
    simp only [Preorder.diagShiftRay_apply, NNReal.coe_one, Preorder.affineLine_apply,
      Pi.zero_apply, zero_add, Preorder.realShiftRay_apply] at h0
    rwa [inv_eq_one_div, div_le_iff₀ (NNReal.coe_pos.mpr hc)]

/-- Sharpness witness for `mul_realInterleavingDist_lineSlice_le` on `Fin 2 → ℝ`: for every `0 < c`,
along `u = Preorder.diagShiftRay (Fin 2) c` and `b = 0`, both the weighted 1-parameter slice
distance and the 2-parameter diagonal distance equal `1`. -/
theorem mul_realInterleavingDist_lineSlice_upperOrthantFunctor {c : ℝ≥0} (hc : 0 < c) :
    (c : ℝ≥0∞) * realInterleavingDist
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) c) 0
        (upperOrthantFunctor (0 : Fin 2 → ℝ)))
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) c) 0
        (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1))) = 1 ∧
    diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ))
      (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1)) = 1 := by
  refine ⟨?_, diagInterleavingDist_upperOrthantFunctor_diagShiftRay_one⟩
  rw [realInterleavingDist_lineSlice_upperOrthantFunctor hc, ← ENNReal.coe_mul,
    mul_inv_cancel₀ hc.ne', ENNReal.coe_one]

/-- Unit-slope sharpness witness (`c = 1`) on `Fin 2 → ℝ`: along `u = (1, 1)` through `0`, the
1-parameter slice distance and 2-parameter diagonal distance both equal `1`. -/
theorem realInterleavingDist_lineSlice_upperOrthantFunctor_one :
    realInterleavingDist
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) 1) 0
        (upperOrthantFunctor (0 : Fin 2 → ℝ)))
      (Preorder.lineSlice (monotone_shift_nonneg (Preorder.monotone_diagShiftRay _) 1) 0
        (upperOrthantFunctor (Preorder.diagShiftRay (Fin 2) 1))) = 1 := by
  simpa only [inv_one, ENNReal.coe_one] using
    realInterleavingDist_lineSlice_upperOrthantFunctor (c := 1) zero_lt_one

/-- Strict-gap witness on `Fin 2 → ℝ`: along the offset line `b = (0, -2)`, `u = (1, 1)`, two
upper-orthant diagrams have 1-parameter slice distance `0` yet 2-parameter diagonal interleaving
distance `≥ 1` (`0 < d_I^diag`). -/
theorem realInterleavingDist_lineSlice_lt_diagInterleavingDist :
    let a₁ : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
    let b : Fin 2 → ℝ := fun i ↦ if i = 0 then 0 else -2
    let u : Fin 2 → ℝ := Preorder.diagShiftRay (Fin 2) 1
    let hu : 0 ≤ u := monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) 1
    realInterleavingDist
      (Preorder.lineSlice hu b (upperOrthantFunctor (0 : Fin 2 → ℝ)))
      (Preorder.lineSlice hu b (upperOrthantFunctor a₁)) <
      diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ)) (upperOrthantFunctor a₁) := by
  intro a₁ b u hu
  have hslice :
      realInterleavingDist
        (Preorder.lineSlice hu b (upperOrthantFunctor (0 : Fin 2 → ℝ)))
        (Preorder.lineSlice hu b (upperOrthantFunctor a₁)) = 0 := by
    refine realInterleavingDist_eq_zero_of_iso <| NatIso.ofComponents
      (fun t ↦
        { hom := ↾fun x ↦
            have hx : (0 : Fin 2 → ℝ) ≤ Preorder.affineLine u b t := x.down
            have h1 : (0 : ℝ) ≤ -2 + t := by
              simpa only [b, u, Preorder.affineLine_apply, Preorder.diagShiftRay_apply,
                NNReal.coe_one, mul_one, Pi.zero_apply, Fin.isValue, one_ne_zero,
                ↓reduceIte] using hx 1
            ⟨show a₁ ≤ Preorder.affineLine u b t from fun i ↦ by
              fin_cases i
              · simp only [a₁, b, u, Preorder.affineLine_apply, Preorder.diagShiftRay_apply,
                  NNReal.coe_one, mul_one, Fin.zero_eta, ↓reduceIte, zero_add]
                linarith
              · simpa only [a₁, b, u, Preorder.affineLine_apply, Preorder.diagShiftRay_apply,
                  NNReal.coe_one, mul_one, Fin.mk_one, one_ne_zero, ↓reduceIte] using h1⟩
          inv := ↾fun x ↦
            have hx : a₁ ≤ Preorder.affineLine u b t := x.down
            ⟨show (0 : Fin 2 → ℝ) ≤ Preorder.affineLine u b t from
              fun i ↦ le_trans (by fin_cases i <;> simp [a₁]) (hx i)⟩ })
      fun _ ↦ by ext; rfl
  have hdiag :
      (1 : ℝ≥0∞) ≤
        diagInterleavingDist (upperOrthantFunctor (0 : Fin 2 → ℝ)) (upperOrthantFunctor a₁) := by
    rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨I⟩, rfl⟩
    rw [← ENNReal.coe_one, ENNReal.coe_le_coe, ← NNReal.coe_le_coe, NNReal.coe_one]
    have h0 := (PLift.down (I.φ 0 ⟨le_rfl⟩)) 0
    simpa only [a₁, Fin.isValue, ↓reduceIte, Pi.add_apply, Pi.zero_apply, zero_add,
      Preorder.diagShiftRay_apply] using h0
  rw [hslice]
  exact lt_of_lt_of_le zero_lt_one hdiag

end SharpnessWitnesses

section ModuleUpperOrthantSeparation

attribute [local instance 2000] _root_.Preorder.smallCategory
open scoped ZeroObject

private lemma intervalModule_stalkHom_naturality (R : Type u) [Ring R]
    {I J : Set (Fin 2 → ℝ)} [I.OrdConnected] [J.OrdConnected]
    {p₁ p₂ q₁ q₂ : Fin 2 → ℝ} (f : p₁ ⟶ p₂) (g : q₁ ⟶ q₂)
    (hp₁ : p₁ ∈ I) (hp₂ : p₂ ∈ I) (hq₁ : q₁ ∈ J) (hq₂ : q₂ ∈ J) :
    (intervalModule R I).map f ≫
      ((intervalModuleObjLinearEquiv R hp₂).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R hq₂).toModuleIso.inv) =
    ((intervalModuleObjLinearEquiv R hp₁).toModuleIso.hom ≫
      (intervalModuleObjLinearEquiv R hq₁).toModuleIso.inv) ≫
      (intervalModule R J).map g := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv R hq₂).injective ?_
  change intervalModuleObjLinearEquiv R hq₂
      ((intervalModuleObjLinearEquiv R hq₂).symm
        (intervalModuleObjLinearEquiv R hp₂ ((intervalModule R I).map f x))) =
    intervalModuleObjLinearEquiv R hq₂
      ((intervalModule R J).map g
        ((intervalModuleObjLinearEquiv R hq₁).symm (intervalModuleObjLinearEquiv R hp₁ x)))
  rw [LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply R f hp₁ hp₂ x,
    intervalModuleObjLinearEquiv_map_apply R g hq₁ hq₂, LinearEquiv.apply_symm_apply]

private lemma intervalModule_stalkHom_triangle (R : Type u) [Ring R]
    {I J : Set (Fin 2 → ℝ)} [I.OrdConnected] [J.OrdConnected]
    {p q p' : Fin 2 → ℝ} (f : p ⟶ p')
    (hp : p ∈ I) (hq : q ∈ J) (hp' : p' ∈ I) :
    ((intervalModuleObjLinearEquiv R hp).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R hq).toModuleIso.inv) ≫
      ((intervalModuleObjLinearEquiv R hq).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R hp').toModuleIso.inv) =
      (intervalModule R I).map f := by
  rw [Category.assoc, Iso.inv_hom_id_assoc]
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦
    (intervalModuleObjLinearEquiv R hp').injective ?_
  change intervalModuleObjLinearEquiv R hp'
      ((intervalModuleObjLinearEquiv R hp').symm (intervalModuleObjLinearEquiv R hp x)) =
    intervalModuleObjLinearEquiv R hp' ((intervalModule R I).map f x)
  rw [LinearEquiv.apply_symm_apply, intervalModuleObjLinearEquiv_map_apply R f hp hp' x]

/-- Canonical diagonal `c`-interleaving between the upper-orthant interval persistence modules
`intervalModule R (Set.Ici a)` and
`intervalModule R (Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))` on `Fin 2 → ℝ` over any
ring `R`. -/
@[expose]
noncomputable def interleavingIntervalModuleIciAddDiagShiftRay (R : Type u) [Ring R]
    (a : Fin 2 → ℝ) (c : ℝ≥0) :
    Interleaving (intervalModule R (Set.Ici a))
      (intervalModule R (Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)))
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c) where
  φ p :=
    have := Classical.propDecidable (a ≤ p)
    if ha : a ≤ p then
      (intervalModuleObjLinearEquiv R (I := Set.Ici a) ha).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R
          (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))
          (add_le_add_left ha _)).toModuleIso.inv
    else 0
  ψ p :=
    have := Classical.propDecidable (a + Preorder.diagShiftRay (Fin 2) c ≤ p)
    if hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p then
      (intervalModuleObjLinearEquiv R
        (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)) hb).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R (I := Set.Ici a)
          (show a ≤ p + Preorder.diagShiftRay (Fin 2) c from
            (le_add_of_nonneg_right
              (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c)).trans
              (hb.trans (le_add_of_nonneg_right
                (monotone_shift_nonneg
                  (Preorder.monotone_diagShiftRay (Fin 2)) c))))).toModuleIso.inv
    else 0
  naturality_φ {p q} h := by
    classical
    by_cases ha : a ≤ p
    · have hq : a ≤ q := ha.trans h
      simp only [ha, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_naturality R (homOfLE h) (homOfLE _)
        ha hq (add_le_add_left ha _) (add_le_add_left hq _)
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici a) ha).eq_of_src _ _
  naturality_ψ {p q} h := by
    classical
    by_cases hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p
    · have hq : a + Preorder.diagShiftRay (Fin 2) c ≤ q := hb.trans h
      simp only [hb, hq, ↓reduceDIte]
      exact intervalModule_stalkHom_naturality R (homOfLE h) (homOfLE _) hb hq _ _
    · exact (isZero_intervalModule_obj_of_notMem R
        (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)) hb).eq_of_src _ _
  φ_ψ p := by
    classical
    by_cases ha : a ≤ p
    · have hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p + Preorder.diagShiftRay (Fin 2) c :=
        add_le_add_left ha _
      simp only [ha, hb, ↓reduceDIte]
      exact intervalModule_stalkHom_triangle R (homOfLE _) ha hb _
    · exact (isZero_intervalModule_obj_of_notMem R (I := Set.Ici a) ha).eq_of_src _ _
  ψ_φ p := by
    classical
    by_cases hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p
    · have ha' : a ≤ p + Preorder.diagShiftRay (Fin 2) c :=
        (le_add_of_nonneg_right
          (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c)).trans
          (hb.trans (le_add_of_nonneg_right
            (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c)))
      simp only [hb, ha', ↓reduceDIte]
      exact intervalModule_stalkHom_triangle R (homOfLE _) hb ha' _
    · exact (isZero_intervalModule_obj_of_notMem R
        (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)) hb).eq_of_src _ _

/-- Definitional characterization of the forward and backward shift morphisms of
`PaperLib.CategoryTheory.interleavingIntervalModuleIciAddDiagShiftRay`. -/
lemma interleavingIntervalModuleIciAddDiagShiftRay_def (R : Type u) [Ring R]
    (a : Fin 2 → ℝ) (c : ℝ≥0) :
    (∀ p : Fin 2 → ℝ,
      (interleavingIntervalModuleIciAddDiagShiftRay R a c).φ p =
        have := Classical.propDecidable (a ≤ p)
        if ha : a ≤ p then
          (intervalModuleObjLinearEquiv R (I := Set.Ici a) ha).toModuleIso.hom ≫
            (intervalModuleObjLinearEquiv R
              (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))
              (add_le_add_left ha _)).toModuleIso.inv
        else 0) ∧
    (∀ p : Fin 2 → ℝ,
      (interleavingIntervalModuleIciAddDiagShiftRay R a c).ψ p =
        have := Classical.propDecidable (a + Preorder.diagShiftRay (Fin 2) c ≤ p)
        if hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p then
          (intervalModuleObjLinearEquiv R
            (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)) hb).toModuleIso.hom ≫
            (intervalModuleObjLinearEquiv R (I := Set.Ici a)
              (show a ≤ p + Preorder.diagShiftRay (Fin 2) c from
                (le_add_of_nonneg_right
                  (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c)).trans
                  (hb.trans (le_add_of_nonneg_right
                    (monotone_shift_nonneg
                      (Preorder.monotone_diagShiftRay (Fin 2)) c))))).toModuleIso.inv
        else 0) :=
  ⟨fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Forward shift component of `interleavingIntervalModuleIciAddDiagShiftRay` on `Set.Ici a`. -/
@[simp]
lemma interleavingIntervalModuleIciAddDiagShiftRay_φ_of_le (R : Type u) [Ring R]
    {a p : Fin 2 → ℝ} (ha : a ≤ p) (c : ℝ≥0) :
    (interleavingIntervalModuleIciAddDiagShiftRay R a c).φ p =
      (intervalModuleObjLinearEquiv R (I := Set.Ici a) ha).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R
          (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))
          (add_le_add_left ha _)).toModuleIso.inv := by
  rw [(interleavingIntervalModuleIciAddDiagShiftRay_def R a c).1 p]
  simp only [ha, ↓reduceDIte]

/-- Outside `Set.Ici a`, the forward shift component of
`interleavingIntervalModuleIciAddDiagShiftRay` vanishes. -/
@[simp]
lemma interleavingIntervalModuleIciAddDiagShiftRay_φ_of_not_le (R : Type u) [Ring R]
    {a p : Fin 2 → ℝ} (ha : ¬ a ≤ p) (c : ℝ≥0) :
    (interleavingIntervalModuleIciAddDiagShiftRay R a c).φ p = 0 := by
  rw [(interleavingIntervalModuleIciAddDiagShiftRay_def R a c).1 p]
  simp only [ha, ↓reduceDIte]

/-- Backward shift component of `interleavingIntervalModuleIciAddDiagShiftRay` on
`Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)`. -/
@[simp]
lemma interleavingIntervalModuleIciAddDiagShiftRay_ψ_of_le (R : Type u) [Ring R]
    {a p : Fin 2 → ℝ} {c : ℝ≥0} (hb : a + Preorder.diagShiftRay (Fin 2) c ≤ p) :
    (interleavingIntervalModuleIciAddDiagShiftRay R a c).ψ p =
      (intervalModuleObjLinearEquiv R
        (I := Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)) hb).toModuleIso.hom ≫
        (intervalModuleObjLinearEquiv R (I := Set.Ici a)
          (show a ≤ p + Preorder.diagShiftRay (Fin 2) c from
            (le_add_of_nonneg_right
              (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) c)).trans
              (hb.trans (le_add_of_nonneg_right
                (monotone_shift_nonneg
                  (Preorder.monotone_diagShiftRay (Fin 2)) c))))).toModuleIso.inv := by
  rw [(interleavingIntervalModuleIciAddDiagShiftRay_def R a c).2 p]
  simp only [hb, ↓reduceDIte]

/-- Outside `Set.Ici (a + Preorder.diagShiftRay (Fin 2) c)`, the backward shift component of
`interleavingIntervalModuleIciAddDiagShiftRay` vanishes. -/
@[simp]
lemma interleavingIntervalModuleIciAddDiagShiftRay_ψ_of_not_le (R : Type u) [Ring R]
    {a p : Fin 2 → ℝ} {c : ℝ≥0} (hb : ¬ a + Preorder.diagShiftRay (Fin 2) c ≤ p) :
    (interleavingIntervalModuleIciAddDiagShiftRay R a c).ψ p = 0 := by
  rw [(interleavingIntervalModuleIciAddDiagShiftRay_def R a c).2 p]
  simp only [hb, ↓reduceDIte]

private lemma not_interleaving_intervalModule_Ici_of_isZero_obj (R : Type u) [Ring R]
    [Nontrivial R] (a : Fin 2 → ℝ) {G : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R)}
    {δ : ℝ≥0}
    (I : Interleaving (intervalModule R (Set.Ici a)) G
      (monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) δ))
    (hG : Limits.IsZero (G.obj (a + Preorder.diagShiftRay (Fin 2) δ))) : False := by
  have hφ : I.φ a = 0 := hG.eq_of_tgt _ _
  have hv : 0 ≤ Preorder.diagShiftRay (Fin 2) δ :=
    monotone_shift_nonneg (Preorder.monotone_diagShiftRay (Fin 2)) δ
  have ha : a ∈ Set.Ici a := Set.self_mem_Ici
  have ha₂ : a + Preorder.diagShiftRay (Fin 2) δ + Preorder.diagShiftRay (Fin 2) δ ∈ Set.Ici a :=
    (le_add_of_nonneg_right hv).trans (le_add_of_nonneg_right hv)
  have hmap : (intervalModule R (Set.Ici a)).map (homOfLE ha₂) = 0 := by
    rw [← I.φ_ψ a, hφ, Limits.zero_comp]
  have h10 : (1 : R) = 0 := by
    have h := congrArg
      (fun m : (intervalModule R (Set.Ici a)).obj a ⟶
          (intervalModule R (Set.Ici a)).obj
            (a + Preorder.diagShiftRay (Fin 2) δ + Preorder.diagShiftRay (Fin 2) δ) ↦
        intervalModuleObjLinearEquiv R ha₂ (m ((intervalModuleObjLinearEquiv R ha).symm 1)))
      hmap
    simpa only [intervalModule_map_symm_apply R (homOfLE ha₂) ha ha₂,
      LinearEquiv.apply_symm_apply, ModuleCat.hom_zero, LinearMap.zero_apply, map_zero] using h
  exact one_ne_zero h10

/-- Over any nontrivial ring `R`, the 2-parameter diagonal interleaving distance between the
upper-orthant interval persistence module `intervalModule R (Set.Ici a)` and its diagonal translate
`intervalModule R (Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))` equals `(c : ℝ≥0∞)`. -/
theorem diagInterleavingDist_intervalModule_Ici_add_diagShiftRay (R : Type u) [Ring R]
    [Nontrivial R] (a : Fin 2 → ℝ) (c : ℝ≥0) :
    diagInterleavingDist (intervalModule R (Set.Ici a))
      (intervalModule R (Set.Ici (a + Preorder.diagShiftRay (Fin 2) c))) = (c : ℝ≥0∞) := by
  refine le_antisymm ?_ ?_
  · rw [diagInterleavingDist_def]
    exact interleavingDist_le_of_interleaving (interleavingIntervalModuleIciAddDiagShiftRay R a c)
  · rw [diagInterleavingDist_def, interleavingDist_def, le_sInf_iff]
    rintro _ ⟨δ, ⟨I⟩, rfl⟩
    rw [ENNReal.coe_le_coe]
    by_contra! hlt
    have hnot : a + Preorder.diagShiftRay (Fin 2) δ ∉
        Set.Ici (a + Preorder.diagShiftRay (Fin 2) c) := by
      intro hle
      have h0 := hle 0
      simp only [Pi.add_apply, Preorder.diagShiftRay_apply] at h0
      linarith [NNReal.coe_lt_coe.mpr hlt]
    exact not_interleaving_intervalModule_Ici_of_isZero_obj R a I
      (isZero_intervalModule_obj_of_notMem R hnot)

/-- Over any nontrivial ring `R`, the 2-parameter diagonal interleaving distance between
`intervalModule R (Set.Ici a)` and any zero persistence diagram `Z` equals `⊤`. -/
theorem diagInterleavingDist_intervalModule_Ici_of_isZero (R : Type u) [Ring R] [Nontrivial R]
    (a : Fin 2 → ℝ) {Z : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R)} (hZ : Limits.IsZero Z) :
    diagInterleavingDist (intervalModule R (Set.Ici a)) Z = ⊤ := by
  rw [diagInterleavingDist_def, interleavingDist_eq_top_iff]
  intro δ
  exact ⟨fun I ↦ not_interleaving_intervalModule_Ici_of_isZero_obj R a I (hZ.obj _)⟩

/-- Over any nontrivial ring `R`, the 2-parameter diagonal interleaving distance between
`intervalModule R (Set.Ici a)` and the chosen zero diagram `0` equals `⊤`. -/
theorem diagInterleavingDist_intervalModule_Ici_zero (R : Type u) [Ring R] [Nontrivial R]
    (a : Fin 2 → ℝ) :
    diagInterleavingDist (intervalModule R (Set.Ici a))
      (0 : Preorder.Diagram (Fin 2 → ℝ) (ModuleCat.{u} R)) = ⊤ :=
  diagInterleavingDist_intervalModule_Ici_of_isZero R a (Limits.isZero_zero _)

/-- Over any nontrivial ring `R`, the 2-parameter diagonal interleaving distance between
`intervalModule R (Set.Ici a)` and the empty-interval module `intervalModule R ∅` equals `⊤`. -/
theorem diagInterleavingDist_intervalModule_Ici_empty (R : Type u) [Ring R] [Nontrivial R]
    (a : Fin 2 → ℝ) :
    diagInterleavingDist (intervalModule R (Set.Ici a))
      (intervalModule R (∅ : Set (Fin 2 → ℝ))) = ⊤ :=
  diagInterleavingDist_intervalModule_Ici_of_isZero R a ((isZero_intervalModule_iff R _).mpr rfl)

end ModuleUpperOrthantSeparation

end PaperLib.CategoryTheory

end
