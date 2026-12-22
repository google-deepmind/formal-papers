module

public import PaperLib.Topology.Algebra.Group.BohrTopology
public import Mathlib.Topology.Algebra.PontryaginDual
public import TauCeti.GroupTheory.Amenable.Linfty

import TauCeti.GroupTheory.Amenable.Abelian
import TauCeti.MeasureTheory.Integral.RieszMarkovKakutani.Compact

/-!
# The Bohr Compactification and Invariant Means on Almost Periodic Functions

For a commutative group $G$ with a topology, the **Bohr compactification** $bG$
(`BohrCompactification G`, additive `AddBohrCompactification G`) is the two-sided Raïkov completion
of $(G^\dagger)^\dagger$ with dense canonical homomorphism `BohrCompactification.of G`. Every
continuous homomorphism $f : G \to K$ into an **arbitrary** (not necessarily commutative) compact
Hausdorff group $K$ factors uniquely through $bG$ via $\overline{f(G)} \le K$, Comfort–Ross duality,
and Raïkov extension. Combined with Riesz–Markov–Kakutani and Haar uniqueness, this gives the
**Dense-Range Compact Group Integral Theorem** and uniqueness of invariant means on Bohr almost
periodic functions (`BohrCompactification.bohrAPSubalgebra G`).

## Main declarations

* `BohrCompactification`, `AddBohrCompactification`, `BohrCompactification.of`,
  `BohrCompactification.denseRange_of`, `BohrCompactification.lift`, `BohrCompactification.hom_ext`,
  `BohrCompactification.existsUnique_comp_of`, `BohrCompactification.map`,
  `BohrCompactification.congr`, `BohrCompactification.multiplicativeEquiv`,
  `BohrCompactification.equivOfCompact`, `BohrCompactification.isEmbedding_of_iff_isPrecompact`.
* `BohrCompactification.charEquiv`, `AddBohrCompactification.charEquiv`,
  `BohrCompactification.of_injective_of_discrete`, `BohrCompactification.liftDiscrete`,
  `BohrCompactification.mapDiscrete`, `AddBohrCompactification.bohrEquiv`,
  `Bohr.not_compactSpace_of_infinite`, `BohrCompactification.not_surjective_of_of_infinite`.
* `BohrCompactification.addHaarProb`, `TauCeti.UCB.ofCompactContinuous`,
  `TauCeti.UCB.compDenseHom`, `TauCeti.UCB.compAddDenseHom`,
  `TauCeti.Mean.IsLeftInvariant.eq_integral_haarProb`,
  `TauCeti.Mean.IsLeftInvariant.apply_compDenseHom`, `BohrCompactification.bohrAPSubalgebra`,
  `BohrCompactification.bohrMean`.
-/

public section
noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped BoundedContinuousFunction CompactlySupported ENNReal IsMulCommutative

private def ContinuousAddMonoidHom.toMultiplicativeHom {G K : Type*} [AddGroup G]
    [TopologicalSpace G] [AddGroup K] [TopologicalSpace K] (τ : G →ₜ+ K) :
    Multiplicative G →ₜ* Multiplicative K :=
  ⟨⟨⟨fun x ↦ Multiplicative.ofAdd (τ x.toAdd), by simp⟩, fun x y ↦ by
    change Multiplicative.ofAdd (τ (x.toAdd + y.toAdd)) = _; rw [map_add]; rfl⟩,
    continuous_ofAdd.comp (τ.continuous.comp continuous_toAdd)⟩

/-! ### Construction and Core Instances -/

/-- The **additive Bohr compactification** $bG$ of a commutative additive group $G$ with a topology,
realized as the two-sided additive Raïkov completion of $(G^\dagger)^\dagger$. -/
def AddBohrCompactification (G : Type*) [AddCommGroup G] [TopologicalSpace G] : Type _ :=
  AddRaikovCompletion (TopologicalAddGroup.PointwiseAddCharacterGroup
    (TopologicalAddGroup.PointwiseAddCharacterGroup G))

/-- The **Bohr compactification** $bG$ of a commutative group $G$ with a topology, realized as the
two-sided Raïkov completion of $(G^\dagger)^\dagger$. -/
@[to_additive existing AddBohrCompactification]
def BohrCompactification (G : Type*) [CommGroup G] [TopologicalSpace G] : Type _ :=
  RaikovCompletion (TopologicalGroup.PointwiseCharacterGroup
    (TopologicalGroup.PointwiseCharacterGroup G))

namespace AddBohrCompactification
open TopologicalAddGroup
variable {G : Type*} [AddCommGroup G] [TopologicalSpace G]

/-- Commutative additive group structure on `AddBohrCompactification G`. -/
instance instAddCommGroup : AddCommGroup (AddBohrCompactification G) :=
  inferInstanceAs (AddCommGroup
    (AddRaikovCompletion (PointwiseAddCharacterGroup (PointwiseAddCharacterGroup G))))

/-- Zero element of `AddBohrCompactification G`. -/
instance instInhabited : Inhabited (AddBohrCompactification G) := ⟨0⟩

/-- Canonical compact Hausdorff topology on `AddBohrCompactification G`. -/
instance instTopologicalSpace : TopologicalSpace (AddBohrCompactification G) :=
  inferInstanceAs (TopologicalSpace
    (AddRaikovCompletion (PointwiseAddCharacterGroup (PointwiseAddCharacterGroup G))))

/-- `AddBohrCompactification G` is a topological additive group. -/
instance instIsTopologicalAddGroup : IsTopologicalAddGroup (AddBohrCompactification G) :=
  inferInstanceAs (IsTopologicalAddGroup
    (AddRaikovCompletion (PointwiseAddCharacterGroup (PointwiseAddCharacterGroup G))))

/-- `AddBohrCompactification G` is compact, since $(G^\dagger)^\dagger$ is precompact. -/
instance instCompactSpace : CompactSpace (AddBohrCompactification G) :=
  (AddRaikovCompletion.compactSpace_iff_isPrecompact _).mpr inferInstance

/-- `AddBohrCompactification G` is Hausdorff. -/
instance instT2Space : T2Space (AddBohrCompactification G) :=
  inferInstanceAs (T2Space
    (AddRaikovCompletion (PointwiseAddCharacterGroup (PointwiseAddCharacterGroup G))))

/-- Canonical Borel measurable space on `AddBohrCompactification G`. -/
instance instMeasurableSpace : MeasurableSpace (AddBohrCompactification G) :=
  borel (AddBohrCompactification G)

/-- `AddBohrCompactification G` carries its Borel $\sigma$-algebra. -/
instance instBorelSpace : BorelSpace (AddBohrCompactification G) := ⟨rfl⟩

variable (G) in
/-- The canonical continuous additive homomorphism `G →ₜ+ AddBohrCompactification G`. -/
def of : G →ₜ+ AddBohrCompactification G :=
  (AddRaikovCompletion.coeHom _).comp (evalAddCharacterHom G)

variable (G) in
/-- `AddBohrCompactification.of G` has dense range in `AddBohrCompactification G`. -/
theorem denseRange_of : DenseRange (of G) :=
  (AddRaikovCompletion.denseRange_coeHom _).comp (surjective_evalAddCharacterHom G).denseRange
    (AddRaikovCompletion.coeHom _).continuous

private def liftBundle {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] (f : G →ₜ+ K) :
    { φ : AddBohrCompactification G →ₜ+ K // ∀ g, φ (of G g) = f g } :=
  have _ : IsAddCommutative f.toAddMonoidHom.range := ⟨⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; exact Subtype.ext (by simp [← map_add, add_comm])⟩⟩
  let H := f.toAddMonoidHom.range.topologicalClosure
  have _ : CompactSpace H :=
    isCompact_iff_compactSpace.mp (AddSubgroup.isClosed_topologicalClosure _).isCompact
  have _ : IsPrecompact H := .of_compactSpace H
  have _ : IsRaikovComplete H := .of_compactSpace H
  let f₀ : G →ₜ+ H := ⟨⟨⟨fun g ↦ ⟨f g, AddSubgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩,
    Subtype.ext (map_zero f)⟩, fun x y ↦ Subtype.ext (map_add f x y)⟩, f.continuous.subtype_mk _⟩
  let gHom := (ContinuousAddMonoidHom.ofClass (comfortRossAddEquiv H).symm).comp
    (PointwiseAddCharacterGroup.precomp (PointwiseAddCharacterGroup.precomp f₀))
  ⟨(⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ+ K).comp (AddRaikovCompletion.extend gHom),
    fun g ↦ by
      change (AddRaikovCompletion.extend gHom
        (AddRaikovCompletion.coeHom _ (evalAddCharacterHom G g))).val = f g
      rw [AddRaikovCompletion.extend_coeHom]
      let w := PointwiseAddCharacterGroup.precomp (PointwiseAddCharacterGroup.precomp f₀)
        (evalAddCharacterHom G g)
      have hdd : w = comfortRossAddEquiv H (f₀ g) :=
        Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
      exact congrArg Subtype.val (show (comfortRossAddEquiv H).symm w = f₀ g by
        rw [hdd, (comfortRossAddEquiv H).symm_apply_apply])⟩

/-- Universal lift of `f : G →ₜ+ K` into an arbitrary compact Hausdorff additive group `K`. -/
def lift {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    [T2Space K] (f : G →ₜ+ K) : AddBohrCompactification G →ₜ+ K := (liftBundle f).val

@[simp] theorem lift_of {K : Type*} [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] [T2Space K] (f : G →ₜ+ K) (g : G) : lift f (of G g) = f g :=
      (liftBundle f).property g

variable (G) [IsTopologicalAddGroup G] [T2Space G] in
/-- For a Hausdorff commutative topological additive group `G`, `of G` embeds iff `G` is
precompact. -/
theorem isEmbedding_of_iff_isPrecompact : IsEmbedding (of G) ↔ IsPrecompact G :=
  ⟨fun h ↦ IsPrecompact.of_isInducing (of G) h.isInducing (.of_compactSpace _),
   fun _ ↦ (AddRaikovCompletion.isEmbedding_coeHom _).comp
      (isEmbedding_evalAddCharacterHom_of_isPrecompact G)⟩

end AddBohrCompactification

namespace BohrCompactification
open TopologicalGroup
variable {G H L : Type*} [CommGroup G] [TopologicalSpace G]
  [CommGroup H] [TopologicalSpace H] [CommGroup L] [TopologicalSpace L]

/-- Commutative group structure on `BohrCompactification G`. -/
@[to_additive existing] instance instCommGroup : CommGroup (BohrCompactification G) :=
  inferInstanceAs (CommGroup
    (RaikovCompletion (PointwiseCharacterGroup (PointwiseCharacterGroup G))))

/-- Identity element of `BohrCompactification G`. -/
@[to_additive existing] instance instInhabited : Inhabited (BohrCompactification G) := ⟨1⟩

/-- Canonical compact Hausdorff topology on `BohrCompactification G`. -/
@[to_additive existing] instance instTopologicalSpace : TopologicalSpace (BohrCompactification G) :=
  inferInstanceAs (TopologicalSpace
    (RaikovCompletion (PointwiseCharacterGroup (PointwiseCharacterGroup G))))

/-- `BohrCompactification G` is a topological group. -/
@[to_additive existing]
instance instIsTopologicalGroup : IsTopologicalGroup (BohrCompactification G) :=
  inferInstanceAs (IsTopologicalGroup
    (RaikovCompletion (PointwiseCharacterGroup (PointwiseCharacterGroup G))))

/-- `BohrCompactification G` is compact, since $(G^\dagger)^\dagger$ is precompact. -/
@[to_additive existing] instance instCompactSpace : CompactSpace (BohrCompactification G) :=
  (RaikovCompletion.compactSpace_iff_isPrecompact _).mpr inferInstance

/-- `BohrCompactification G` is Hausdorff. -/
@[to_additive existing] instance instT2Space : T2Space (BohrCompactification G) :=
  inferInstanceAs (T2Space
    (RaikovCompletion (PointwiseCharacterGroup (PointwiseCharacterGroup G))))

/-- Canonical Borel measurable space on `BohrCompactification G`. -/
@[to_additive existing] instance instMeasurableSpace : MeasurableSpace (BohrCompactification G) :=
  borel (BohrCompactification G)

/-- `BohrCompactification G` carries its Borel $\sigma$-algebra. -/
@[to_additive existing] instance instBorelSpace : BorelSpace (BohrCompactification G) := ⟨rfl⟩

/-! ### Canonical Homomorphism and Unrestricted Universal Property -/

variable (G) in
/-- The canonical continuous homomorphism `G →ₜ* BohrCompactification G`. -/
@[to_additive existing]
def of : G →ₜ* BohrCompactification G := (RaikovCompletion.coeHom _).comp (evalCharacterHom G)

variable (G) in
/-- `BohrCompactification.of G` has dense range in `BohrCompactification G`. -/
@[to_additive existing] theorem denseRange_of : DenseRange (of G) :=
  (RaikovCompletion.denseRange_coeHom _).comp (surjective_evalCharacterHom G).denseRange
    (RaikovCompletion.coeHom _).continuous

/-- Closed-predicate induction principle along `BohrCompactification.of G`. -/
@[to_additive, elab_as_elim]
theorem induction_on {p : BohrCompactification G → Prop} (x : BohrCompactification G)
    (hp : IsClosed { z | p z }) (ih : ∀ g : G, p (of G g)) : p x :=
  (denseRange_of G).induction_on x hp ih

/-- Continuous maps from `BohrCompactification G` into Hausdorff `Y` agreeing on `of G` are
equal. -/
@[to_additive] theorem ext_continuous {Y : Type*} [TopologicalSpace Y] [T2Space Y]
    {f₁ f₂ : BohrCompactification G → Y} (hf₁ : Continuous f₁) (hf₂ : Continuous f₂)
    (h : ∀ g : G, f₁ (of G g) = f₂ (of G g)) : f₁ = f₂ :=
  funext fun x ↦ induction_on x (isClosed_eq hf₁ hf₂) h

/-- Continuous homomorphisms from `BohrCompactification G` into any Hausdorff group `K` agreeing
after precomposition with `of G` are equal. -/
@[to_additive] theorem hom_ext {K : Type*} [Group K] [TopologicalSpace K] [T2Space K]
    {φ ψ : BohrCompactification G →ₜ* K} (h : φ.comp (of G) = ψ.comp (of G)) : φ = ψ :=
  ContinuousMonoidHom.ext <| congrFun <|
    ext_continuous φ.continuous ψ.continuous fun g ↦ DFunLike.congr_fun h g

/-- `BohrCompactification G` is a subsingleton when `G` is a subsingleton. -/
@[to_additive] instance instSubsingleton [Subsingleton G] : Subsingleton (BohrCompactification G) :=
  ⟨fun x y ↦
    have h1 (z : BohrCompactification G) : z = 1 :=
      induction_on z isClosed_singleton fun g ↦ by rw [Subsingleton.elim g 1, map_one]
    (h1 x).trans (h1 y).symm⟩

section Lift
variable {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [CompactSpace K] [T2Space K]

private def liftBundle (f : G →ₜ* K) :
    { φ : BohrCompactification G →ₜ* K // ∀ g, φ (of G g) = f g } :=
  have _ : IsMulCommutative f.toMonoidHom.range := ⟨⟨by
    rintro ⟨_, x, rfl⟩ ⟨_, y, rfl⟩; exact Subtype.ext (by simp [← map_mul, mul_comm])⟩⟩
  let H := f.toMonoidHom.range.topologicalClosure
  have _ : CompactSpace H :=
    isCompact_iff_compactSpace.mp (Subgroup.isClosed_topologicalClosure _).isCompact
  have _ : IsPrecompact H := .of_compactSpace H
  have _ : IsRaikovComplete H := .of_compactSpace H
  let f₀ : G →ₜ* H := ⟨⟨⟨fun g ↦ ⟨f g, Subgroup.le_topologicalClosure _ ⟨g, rfl⟩⟩,
    Subtype.ext (map_one f)⟩, fun x y ↦ Subtype.ext (map_mul f x y)⟩, f.continuous.subtype_mk _⟩
  let gHom := (ContinuousMonoidHom.ofClass (comfortRossEquiv H).symm).comp
    (PointwiseCharacterGroup.precomp (PointwiseCharacterGroup.precomp f₀))
  ⟨(⟨H.subtype, continuous_subtypeVal⟩ : H →ₜ* K).comp (RaikovCompletion.extend gHom), fun g ↦ by
    change (RaikovCompletion.extend gHom
      (RaikovCompletion.coeHom _ (evalCharacterHom G g))).val = f g
    rw [RaikovCompletion.extend_coeHom]
    let w := PointwiseCharacterGroup.precomp (PointwiseCharacterGroup.precomp f₀)
      (evalCharacterHom G g)
    have hdd : w = comfortRossEquiv H (f₀ g) :=
      Subtype.ext (PointwiseContinuousMap.ext fun _ ↦ rfl)
    exact congrArg Subtype.val (show (comfortRossEquiv H).symm w = f₀ g by
      rw [hdd, (comfortRossEquiv H).symm_apply_apply])⟩

/-- Universal lift of a continuous homomorphism `f : G →ₜ* K` into an arbitrary (not necessarily
commutative) compact Hausdorff topological group `K`. -/
@[to_additive existing] def lift (f : G →ₜ* K) : BohrCompactification G →ₜ* K := (liftBundle f).val

/-- Evaluating `BohrCompactification.lift f` on `of G g` recovers `f g`. -/
@[to_additive existing (attr := simp)]
theorem lift_of (f : G →ₜ* K) (g : G) : lift f (of G g) = f g := (liftBundle f).property g

@[to_additive (attr := simp)]
theorem lift_comp_of (f : G →ₜ* K) : (lift f).comp (of G) = f := ContinuousMonoidHom.ext (lift_of f)

/-- Uniqueness of the universal lift `BohrCompactification.lift f`. -/
@[to_additive] theorem lift_unique {f : G →ₜ* K} {φ : BohrCompactification G →ₜ* K}
    (h : φ.comp (of G) = f) : φ = lift f := hom_ext (h.trans (lift_comp_of f).symm)

/-- **Universal property of the Bohr compactification**: every `f : G →ₜ* K` into an arbitrary
compact Hausdorff topological group `K` factors uniquely through `of G`. -/
@[to_additive] theorem existsUnique_comp_of (f : G →ₜ* K) :
    ∃! φ : BohrCompactification G →ₜ* K, φ.comp (of G) = f :=
  ⟨lift f, lift_comp_of f, fun _ hφ ↦ lift_unique hφ⟩

/-- If `f : G →ₜ* K` into compact Hausdorff `K` has dense range, `lift f` is surjective. -/
@[to_additive] theorem surjective_lift_of_denseRange {f : G →ₜ* K} (hf : DenseRange f) :
    Surjective (lift f) := by
  rw [← range_eq_univ, ← univ_subset_iff, ← hf.closure_eq]
  exact closure_minimal (by rintro _ ⟨g, rfl⟩; exact ⟨of G g, lift_of f g⟩)
    (isCompact_range (lift f).continuous).isClosed
end Lift

/-! ### Functoriality, Multiplicative–Additive Transport, and Compact Idempotence -/

/-- Functorial action of `BohrCompactification` on continuous homomorphisms `G →ₜ* H`. -/
@[to_additive /-- Functorial action of `AddBohrCompactification` on continuous homomorphisms
`G →ₜ+ H`. -/]
def map (f : G →ₜ* H) : BohrCompactification G →ₜ* BohrCompactification H := lift ((of H).comp f)

@[to_additive (attr := simp)]
theorem map_of (f : G →ₜ* H) (g : G) : map f (of G g) = of H (f g) := lift_of ((of H).comp f) g

@[to_additive (attr := simp)] theorem map_id :
    map (ContinuousMonoidHom.id G) = ContinuousMonoidHom.id (BohrCompactification G) :=
  hom_ext (ContinuousMonoidHom.ext fun g ↦ by simp)

/-- Functoriality of `BohrCompactification.map` under composition. -/
@[to_additive] theorem map_comp (g : H →ₜ* L) (f : G →ₜ* H) :
    map (g.comp f) = (map g).comp (map f) :=
  hom_ext (ContinuousMonoidHom.ext fun x ↦ by simp)

/-- If `f : G →ₜ* H` has dense range, then `BohrCompactification.map f` is surjective. -/
@[to_additive] theorem surjective_map_of_denseRange {f : G →ₜ* H} (hf : DenseRange f) :
    Surjective (map f) :=
  surjective_lift_of_denseRange ((denseRange_of H).comp hf (of H).continuous)

/-- If `f : G →ₜ* H` is surjective, then `BohrCompactification.map f` is surjective. -/
@[to_additive] theorem surjective_map_of_surjective {f : G →ₜ* H} (hf : Surjective f) :
    Surjective (map f) := surjective_map_of_denseRange hf.denseRange

/-- Functorial isomorphism `BohrCompactification G ≃ₜ* BohrCompactification H` induced by `e`. -/
@[to_additive /-- Functorial isomorphism
`AddBohrCompactification G ≃ₜ+ AddBohrCompactification H` induced by `e`. -/]
def congr (e : G ≃ₜ* H) : BohrCompactification G ≃ₜ* BohrCompactification H where
  toFun := map e.toContinuousMonoidHom; invFun := map e.symm.toContinuousMonoidHom
  left_inv x := DFunLike.congr_fun
    (hom_ext (φ := (map e.symm.toContinuousMonoidHom).comp (map e.toContinuousMonoidHom))
      (ψ := .id _) (ContinuousMonoidHom.ext fun g ↦ by simp)) x
  right_inv y := DFunLike.congr_fun
    (hom_ext (φ := (map e.toContinuousMonoidHom).comp (map e.symm.toContinuousMonoidHom))
      (ψ := .id _) (ContinuousMonoidHom.ext fun h ↦ by simp)) y
  map_mul' := map_mul (map e.toContinuousMonoidHom)
  continuous_toFun := (map e.toContinuousMonoidHom).continuous
  continuous_invFun := (map e.symm.toContinuousMonoidHom).continuous

@[to_additive (attr := simp)]
theorem congr_of (e : G ≃ₜ* H) (g : G) : congr e (of G g) = of H (e g) :=
  map_of e.toContinuousMonoidHom g

/-- Canonical topological group isomorphism between `BohrCompactification (Multiplicative A)` and
`Multiplicative (AddBohrCompactification A)`. -/
def multiplicativeEquiv (A : Type*) [AddCommGroup A] [TopologicalSpace A] :
    BohrCompactification (Multiplicative A) ≃ₜ* Multiplicative (AddBohrCompactification A) :=
  let _ : T2Space (Multiplicative (AddBohrCompactification A)) :=
    inferInstanceAs (T2Space (AddBohrCompactification A))
  let _ : T2Space (Additive (BohrCompactification (Multiplicative A))) :=
    inferInstanceAs (T2Space (BohrCompactification (Multiplicative A)))
  let fwd₀ := (AddBohrCompactification.of A).toMultiplicativeHom
  let bwd₀ : A →ₜ+ Additive (BohrCompactification (Multiplicative A)) :=
    ⟨⟨⟨fun a ↦ Additive.ofMul (of (Multiplicative A) (Multiplicative.ofAdd a)), by simp⟩,
      fun a b ↦ by
        change Additive.ofMul (of (Multiplicative A)
          (Multiplicative.ofAdd a * Multiplicative.ofAdd b)) = _; rw [map_mul]; rfl⟩,
      continuous_ofMul.comp ((of (Multiplicative A)).continuous.comp continuous_ofAdd)⟩
  let fwd := lift fwd₀; let bwdAdd := AddBohrCompactification.lift bwd₀
  let bwd : Multiplicative (AddBohrCompactification A) →ₜ*
      BohrCompactification (Multiplicative A) :=
    ⟨⟨⟨fun y ↦ (bwdAdd y.toAdd).toMul, map_zero bwdAdd⟩,
      fun x y ↦ map_add bwdAdd x.toAdd y.toAdd⟩,
      continuous_toMul.comp (bwdAdd.continuous.comp continuous_toAdd)⟩
  have hleft : bwd.comp fwd = .id _ := hom_ext (ContinuousMonoidHom.ext fun g ↦ by
    change (bwdAdd (fwd (of (Multiplicative A) g)).toAdd).toMul = of (Multiplicative A) g
    rw [show fwd (of (Multiplicative A) g) = fwd₀ g from lift_of fwd₀ g]
    change (bwdAdd (AddBohrCompactification.of A g.toAdd)).toMul = _
    rw [AddBohrCompactification.lift_of]; rfl)
  have hdense : DenseRange (Multiplicative.ofAdd ∘ AddBohrCompactification.of A) :=
    Multiplicative.ofAdd.surjective.denseRange.comp
      (AddBohrCompactification.denseRange_of A) continuous_ofAdd
  { toFun := fwd, invFun := bwd, left_inv := fun x ↦ DFunLike.congr_fun hleft x
    right_inv := fun y ↦ hdense.induction_on y (isClosed_eq (fwd.continuous.comp bwd.continuous)
      continuous_id) fun a ↦ by
        change fwd (bwdAdd (AddBohrCompactification.of A a)).toMul = _
        rw [AddBohrCompactification.lift_of]; exact lift_of fwd₀ (Multiplicative.ofAdd a)
    map_mul' := map_mul fwd
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

@[simp] theorem multiplicativeEquiv_of {A : Type*} [AddCommGroup A] [TopologicalSpace A]
    (x : Multiplicative A) :
    multiplicativeEquiv A (of (Multiplicative A) x) =
      Multiplicative.ofAdd (AddBohrCompactification.of A x.toAdd) := by
  let _ : T2Space (Multiplicative (AddBohrCompactification A)) :=
    inferInstanceAs (T2Space (AddBohrCompactification A))
  exact lift_of _ x

variable (G) [IsTopologicalGroup G] [CompactSpace G] [T2Space G] in
/-- **Compact idempotence**: if `G` is a compact Hausdorff commutative topological group, `of G` is
a topological group isomorphism `G ≃ₜ* BohrCompactification G`. -/
@[to_additive /-- **Compact idempotence**: if `G` is a compact Hausdorff commutative topological
additive group, `of G` is an isomorphism `G ≃ₜ+ AddBohrCompactification G`. -/]
def equivOfCompact : G ≃ₜ* BohrCompactification G where
  toFun := of G; invFun := lift (.id G); left_inv g := lift_of (.id G) g
  right_inv x := DFunLike.congr_fun (hom_ext (φ := (of G).comp (lift (.id G))) (ψ := .id _)
    (ContinuousMonoidHom.ext fun g ↦ by simp)) x
  map_mul' := map_mul (of G)
  continuous_toFun := (of G).continuous; continuous_invFun := (lift (.id G)).continuous

@[to_additive (attr := simp)]
theorem equivOfCompact_apply [IsTopologicalGroup G] [CompactSpace G] [T2Space G] (g : G) :
    equivOfCompact G g = of G g := (rfl)

@[to_additive (attr := simp)]
theorem equivOfCompact_symm_apply [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    (x : BohrCompactification G) : (equivOfCompact G).symm x = lift (.id G) x := (rfl)

variable (G) [IsTopologicalGroup G] [T2Space G] in
/-- For a Hausdorff commutative topological group `G`, `of G` embeds iff `G` is precompact. -/
@[to_additive existing] theorem isEmbedding_of_iff_isPrecompact :
    IsEmbedding (of G) ↔ IsPrecompact G :=
  ⟨fun h ↦ IsPrecompact.of_isInducing (of G) h.isInducing (.of_compactSpace _),
   fun _ ↦ (RaikovCompletion.isEmbedding_coeHom _).comp
      (isEmbedding_evalCharacterHom_of_isPrecompact G)⟩

/-! ### Pontryagin Character Bijection and Discrete Abelian Groups -/

variable (G) in
/-- **Pontryagin character bijection**: precomposition with `BohrCompactification.of G` identifies
`PontryaginDual (BohrCompactification G)` with `PontryaginDual G`. -/
def charEquiv : PontryaginDual (BohrCompactification G) ≃* PontryaginDual G where
  toFun := PontryaginDual.map (of G)
  invFun ψ := (lift (ψ : G →ₜ* Circle) : PontryaginDual (BohrCompactification G))
  left_inv χ := hom_ext (ContinuousMonoidHom.ext (lift_of (χ.comp (of G))))
  right_inv ψ := PontryaginDual.ext (lift_of ψ)
  map_mul' := map_mul (PontryaginDual.map (of G))

@[simp] theorem charEquiv_apply (χ : PontryaginDual (BohrCompactification G)) (g : G) :
    charEquiv G χ g = χ (of G g) := (rfl)

@[simp] theorem charEquiv_symm_apply (ψ : PontryaginDual G) :
    (charEquiv G).symm ψ = (lift (ψ : G →ₜ* Circle) : PontryaginDual (BohrCompactification G)) :=
  (rfl)

/-- Lift of `f : G →* K` from discrete `G` into a compact Hausdorff topological group `K`. -/
@[to_additive /-- Lift of `f : G →+ K` from discrete `G` into compact Hausdorff `K`. -/]
def liftDiscrete [DiscreteTopology G] {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (f : G →* K) :
    BohrCompactification G →ₜ* K := lift ⟨f, continuous_of_discreteTopology⟩

@[to_additive (attr := simp)]
theorem liftDiscrete_of [DiscreteTopology G] {K : Type*} [Group K] [TopologicalSpace K]
    [IsTopologicalGroup K] [CompactSpace K] [T2Space K] (f : G →* K) (g : G) :
    liftDiscrete f (of G g) = f g := lift_of ⟨f, continuous_of_discreteTopology⟩ g

/-- Functorial lift of `f : G →* H` from a discrete commutative group `G`. -/
@[to_additive /-- Functorial lift of `f : G →+ H` from discrete commutative `G`. -/]
def mapDiscrete [DiscreteTopology G] (f : G →* H) :
    BohrCompactification G →ₜ* BohrCompactification H := map ⟨f, continuous_of_discreteTopology⟩

@[to_additive (attr := simp)] theorem mapDiscrete_of [DiscreteTopology G] (f : G →* H) (g : G) :
    mapDiscrete f (of G g) = of H (f g) := map_of ⟨f, continuous_of_discreteTopology⟩ g

variable (G) [DiscreteTopology G] [Infinite G] in
/-- For any infinite discrete commutative group `G`, `of G` is not a topological embedding. -/
@[to_additive] theorem not_isEmbedding_of_of_infinite : ¬ IsEmbedding (of G) := by
  rw [isEmbedding_of_iff_isPrecompact]; intro hpre
  obtain ⟨F, hF⟩ := (isPrecompact_iff G).mp hpre {1} ((isOpen_discrete _).mem_nhds rfl)
  exact infinite_univ <| hF ▸ F.finite_toSet.biUnion fun g _ ↦ by simp

end BohrCompactification

/-! ### Normalized Additive Haar Probability and Non-Compactness of Infinite Bohr Groups -/

namespace BohrCompactification
section AddHaarProb
variable (K : Type*) [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
  [CompactSpace K] [MeasurableSpace K] [BorelSpace K]

/-- Normalized additive Haar probability measure on a compact topological additive group. -/
def addHaarProb : Measure K := ((Measure.addHaar : Measure K) univ)⁻¹ • Measure.addHaar

/-- Explicit scaling formula for `BohrCompactification.addHaarProb`. -/
theorem addHaarProb_def :
    addHaarProb K = ((Measure.addHaar : Measure K) univ)⁻¹ • Measure.addHaar := (rfl)

/-- `BohrCompactification.addHaarProb K` is a probability measure. -/
instance isProbabilityMeasure_addHaarProb : IsProbabilityMeasure (addHaarProb K) := by
  rw [addHaarProb_def]; infer_instance

/-- `BohrCompactification.addHaarProb K` is an additive Haar measure. -/
instance isAddHaarMeasure_addHaarProb : (addHaarProb K).IsAddHaarMeasure := by
  rw [addHaarProb_def]; exact Measure.IsAddHaarMeasure.smul Measure.addHaar
    (ENNReal.inv_ne_zero.mpr (measure_ne_top _ _)) (ENNReal.inv_ne_top.mpr (NeZero.ne _))
end AddHaarProb
end BohrCompactification

/-- **No infinite abelian group is compact in its Bohr topology**. -/
theorem Bohr.not_compactSpace_of_infinite (G : Type*) [AddCommGroup G] [Infinite G] :
    ¬ CompactSpace (Bohr G) := fun _ ↦ by
  let evalL : List (ℕ × ℤ) → G := fun l ↦ (l.map fun p ↦ p.2 • Infinite.natEmbedding G p.1).sum
  let H : AddSubgroup G :=
    { carrier := range evalL, zero_mem' := ⟨[], rfl⟩
      add_mem' := by rintro _ _ ⟨l₁, rfl⟩ ⟨l₂, rfl⟩; exact ⟨l₁ ++ l₂, by simp [evalL]⟩
      neg_mem' := by
        rintro _ ⟨l, rfl⟩; exact ⟨l.map fun p ↦ (p.1, -p.2),
          by simp [evalL, List.map_map, Function.comp_def, neg_smul, List.sum_neg]⟩ }
  have _ : Infinite H := Infinite.of_injective
    (fun n : ℕ ↦ (⟨Infinite.natEmbedding G n, [(n, 1)], by simp [evalL]⟩ : H))
    fun m n h ↦ (Infinite.natEmbedding G).injective (congrArg Subtype.val h)
  have _ : Countable H := (countable_range evalL).to_subtype
  have _ : Countable (Bohr H) := (Bohr.equiv H).countable_iff.mpr inferInstance
  have _ : Infinite (Bohr H) := Infinite.of_injective (Bohr.toBohr (G := H)) Bohr.toBohr.injective
  have _ : CompactSpace (Bohr H) :=
    (Bohr.isClosedEmbedding_map_of_injective (f := H.subtype) Subtype.val_injective).compactSpace
  let _ : MeasurableSpace (Bohr H) := borel (Bohr H)
  have _ : BorelSpace (Bohr H) := ⟨rfl⟩
  let μ := BohrCompactification.addHaarProb (Bohr H)
  have hsing : ∀ x : Bohr H, μ {x} = μ {0} := fun x ↦ by
    have hpre : ((-x + ·) ⁻¹' ({0} : Set (Bohr H))) = {x} := by ext y; simp
    rw [← hpre, measure_preimage_add μ (-x) {0}]
  have hzero : μ {0} = 0 := by
    by_contra hne
    have hpos : 0 < (μ {0}).toReal := ENNReal.toReal_pos hne (measure_ne_top μ {0})
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / (μ {0}).toReal)
    let F : Finset (Bohr H) := (Finset.range n).map (Infinite.natEmbedding (Bohr H))
    have hU : (⋃ b ∈ F, ({b} : Set (Bohr H))) = (F : Set (Bohr H)) := by ext y; simp
    have hle : n • μ {0} ≤ 1 := by
      calc n • μ {0} = ∑ _x ∈ F, μ {0} := by simp [F]
        _ = ∑ x ∈ F, μ {x} := Finset.sum_congr rfl fun x _ ↦ (hsing x).symm
        _ = μ (F : Set (Bohr H)) := by
            rw [← hU]; exact (measure_biUnion_finset (fun _ _ _ _ ↦ Set.disjoint_singleton.mpr)
              (fun x _ ↦ measurableSet_singleton x)).symm
        _ ≤ μ univ := measure_mono (subset_univ _)
        _ = 1 := measure_univ
    linarith [(div_lt_iff₀ hpos).mp hn,
      show (n : ℝ) * (μ {0}).toReal ≤ 1 by
        simpa [ENNReal.toReal_nsmul] using ENNReal.toReal_mono ENNReal.one_ne_top hle]
  have huniv : (univ : Set (Bohr H)) = ⋃ x : Bohr H, ({x} : Set (Bohr H)) := by ext x; simp
  have h1 : (1 : ℝ≥0∞) ≤ 0 := by
    calc (1 : ℝ≥0∞) = μ univ := measure_univ.symm
      _ ≤ ∑' x : Bohr H, μ {x} := huniv ▸ measure_iUnion_le _
      _ = ∑' _ : Bohr H, (0 : ℝ≥0∞) := tsum_congr fun x ↦ (hsing x).trans hzero
      _ = 0 := tsum_zero
  exact one_ne_zero (nonpos_iff_eq_zero.mp h1)

namespace AddBohrCompactification

/-- **Additive Pontryagin character bijection** for `AddBohrCompactification G`. -/
def charEquiv (G : Type*) [AddCommGroup G] [TopologicalSpace G] :
    PontryaginDual (Multiplicative (AddBohrCompactification G)) ≃*
      PontryaginDual (Multiplicative G) :=
  let e := BohrCompactification.multiplicativeEquiv G
  let eDual : PontryaginDual (Multiplicative (AddBohrCompactification G)) ≃*
      PontryaginDual (BohrCompactification (Multiplicative G)) :=
    { toFun := PontryaginDual.map e.toContinuousMonoidHom
      invFun := PontryaginDual.map e.symm.toContinuousMonoidHom
      left_inv := fun _ ↦ PontryaginDual.ext fun _ ↦ by simp
      right_inv := fun _ ↦ PontryaginDual.ext fun _ ↦ by simp
      map_mul' := map_mul _ }
  eDual.trans (BohrCompactification.charEquiv (Multiplicative G))

@[simp] theorem charEquiv_apply {G : Type*} [AddCommGroup G] [TopologicalSpace G]
    (χ : PontryaginDual (Multiplicative (AddBohrCompactification G))) (x : Multiplicative G) :
    charEquiv G χ x = χ (Multiplicative.ofAdd (of G x.toAdd)) :=
  congrArg χ (BohrCompactification.multiplicativeEquiv_of x)

/-- **Injectivity on discrete abelian groups**: for discrete `G`, `of G` is injective. -/
theorem of_injective_of_discrete (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] : Injective (of G) := by
  refine (injective_iff_map_eq_zero (of G)).mpr fun x hx ↦ ?_
  by_contra hx0
  obtain ⟨χ, hχ⟩ := AddCommGroup.exists_addMonoidHom_unitAddCircle_apply_ne_zero hx0
  have h0 : liftDiscrete χ (of G x) = 0 := by rw [hx, map_zero]
  exact hχ (by rwa [liftDiscrete_of] at h0)

/-- For discrete `G`, `AddBohrCompactification G ≃ₜ+ AddBohrCompactification (Bohr G)`. -/
def bohrEquiv (G : Type*) [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G] :
    AddBohrCompactification G ≃ₜ+ AddBohrCompactification (Bohr G) :=
  let toB : G →ₜ+ Bohr G :=
    ⟨(Bohr.toBohr (G := G)).toAddMonoidHom, Bohr.continuous_toBohr_of_discrete (G := G)⟩
  let _ : TopologicalAddGroup.IsPrecompact (AddBohrCompactification G) := .of_compactSpace _
  let fromB : Bohr G →ₜ+ AddBohrCompactification G :=
    Bohr.liftOfIsPrecompact (of G).toAddMonoidHom
  let fwd := map toB; let bwd := lift fromB
  have hleft : bwd.comp fwd = .id _ := hom_ext (ContinuousAddMonoidHom.ext fun g ↦ by
    change lift fromB (map toB (of G g)) = of G g; rw [map_of, lift_of]
    exact Bohr.liftOfIsPrecompact_apply (of G).toAddMonoidHom (Bohr.toBohr g))
  have hright : fwd.comp bwd = .id _ := hom_ext (ContinuousAddMonoidHom.ext fun x ↦ by
    change map toB (lift fromB (of (Bohr G) x)) = of (Bohr G) x; rw [lift_of]
    change map toB (of G (Bohr.ofBohr x)) = of (Bohr G) x; rw [map_of]
    exact congrArg (of (Bohr G)) (Bohr.toBohr_ofBohr x))
  { toFun := fwd, invFun := bwd, left_inv := fun x ↦ DFunLike.congr_fun hleft x
    right_inv := fun y ↦ DFunLike.congr_fun hright y, map_add' := map_add fwd
    continuous_toFun := fwd.continuous, continuous_invFun := bwd.continuous }

@[simp] theorem bohrEquiv_of {G : Type*} [AddCommGroup G] [TopologicalSpace G] [DiscreteTopology G]
    (g : G) : bohrEquiv G (of G g) = of (Bohr G) (Bohr.toBohr g) :=
  map_of ⟨(Bohr.toBohr (G := G)).toAddMonoidHom, Bohr.continuous_toBohr_of_discrete (G := G)⟩ g

/-- For any infinite discrete commutative additive group `G`, `of G` is not surjective. -/
theorem not_surjective_of_of_infinite (G : Type*) [AddCommGroup G] [TopologicalSpace G]
    [DiscreteTopology G] [Infinite G] : ¬ Surjective (of G) := fun hsurj ↦ by
  let e : G ≃+ AddBohrCompactification G :=
    AddEquiv.ofBijective (of G).toAddMonoidHom ⟨of_injective_of_discrete G, hsurj⟩
  have hchar : ∀ χ : AddBohrCompactification G →+ UnitAddCircle, Continuous χ := fun χ ↦ by
    have heq : χ = (liftDiscrete (χ.comp e.toAddMonoidHom)).toAddMonoidHom := by
      ext y; obtain ⟨g, rfl⟩ := hsurj y
      exact (liftDiscrete_of (χ.comp e.toAddMonoidHom) g).symm
    exact heq ▸ (liftDiscrete (χ.comp e.toAddMonoidHom)).continuous
  have _ : TopologicalAddGroup.IsPrecompact (AddBohrCompactification G) := .of_compactSpace _
  let eBohr := (Bohr.congr e).trans (Bohr.continuousAddEquivOfIsPrecompact hchar)
  exact Bohr.not_compactSpace_of_infinite G eBohr.symm.toHomeomorph.compactSpace

end AddBohrCompactification

namespace BohrCompactification
variable (G : Type*) [CommGroup G] [TopologicalSpace G] [DiscreteTopology G]

/-- **Injectivity on discrete commutative groups**: for discrete `G`, `of G` is injective. -/
@[to_additive existing] theorem of_injective_of_discrete : Injective (of G) := by
  intro x y hxy
  have hx : multiplicativeEquiv (Additive G) (of G x) =
      Multiplicative.ofAdd (AddBohrCompactification.of (Additive G) (Additive.ofMul x)) :=
    multiplicativeEquiv_of (Multiplicative.ofAdd (Additive.ofMul x))
  have hy : multiplicativeEquiv (Additive G) (of G y) =
      Multiplicative.ofAdd (AddBohrCompactification.of (Additive G) (Additive.ofMul y)) :=
    multiplicativeEquiv_of (Multiplicative.ofAdd (Additive.ofMul y))
  exact Additive.ofMul.injective <| AddBohrCompactification.of_injective_of_discrete (Additive G) <|
    Multiplicative.ofAdd.injective (hx.symm.trans ((congrArg _ hxy).trans hy))

/-- `BohrCompactification G` is nontrivial whenever `G` is a nontrivial discrete commutative
group. -/
@[to_additive] instance instNontrivialOfDiscrete [Nontrivial G] :
    Nontrivial (BohrCompactification G) := (of_injective_of_discrete G).nontrivial

/-- For any infinite discrete commutative group `G`, `of G` is not surjective. -/
@[to_additive existing]
theorem not_surjective_of_of_infinite [Infinite G] : ¬ Surjective (of G) := fun hsurj ↦ by
  have _ : Infinite (Additive G) := Infinite.of_injective Additive.ofMul Additive.ofMul.injective
  refine AddBohrCompactification.not_surjective_of_of_infinite (Additive G) fun y ↦ ?_
  obtain ⟨g, hg⟩ := hsurj ((multiplicativeEquiv (Additive G)).symm (Multiplicative.ofAdd y))
  have hg' : multiplicativeEquiv (Additive G) (of G g) =
      Multiplicative.ofAdd (AddBohrCompactification.of (Additive G) (Additive.ofMul g)) :=
    multiplicativeEquiv_of (Multiplicative.ofAdd (Additive.ofMul g))
  have hev := (multiplicativeEquiv (Additive G)).apply_symm_apply (Multiplicative.ofAdd y)
  exact ⟨Additive.ofMul g,
    Multiplicative.ofAdd.injective (hg'.symm.trans ((congrArg _ hg).trans hev))⟩

end BohrCompactification

/-! ### Dense-Range Compact Group Integral Theorem and Bohr Mean -/

namespace TauCeti.UCB

section CompactPullback
variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]

/-- Canonical unital `ℝ`-algebra isomorphism `C(K, ℝ) ≃ₐ[ℝ] UCB K` on a compact group `K`. -/
def ofCompactContinuous : C(K, ℝ) ≃ₐ[ℝ] UCB K where
  toFun h := ⟨BoundedContinuousFunction.mkOfCompact h,
    mem_ucb_of_hasCompactSupport (.of_compactSpace _)⟩
  invFun f := (f : K →ᵇ ℝ).toContinuousMap
  left_inv _ := ContinuousMap.ext fun _ ↦ rfl
  right_inv _ := Subtype.ext (BoundedContinuousFunction.ext fun _ ↦ rfl)
  map_mul' _ _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

@[simp] theorem ofCompactContinuous_apply (h : C(K, ℝ)) (z : K) :
    (ofCompactContinuous h : K →ᵇ ℝ) z = h z := (rfl)

@[simp] theorem ofCompactContinuous_symm_apply (f : UCB K) (z : K) :
    ofCompactContinuous.symm f z = (f : K →ᵇ ℝ) z := (rfl)

/-- `UCB.ofCompactContinuous` preserves the supremum norm. -/
theorem norm_ofCompactContinuous (h : C(K, ℝ)) : ‖ofCompactContinuous h‖ = ‖h‖ :=
  BoundedContinuousFunction.norm_mkOfCompact h

/-- `UCB.ofCompactContinuous` intertwines `UCB.leftTranslation` with left multiplication on `K`. -/
theorem leftTranslation_ofCompactContinuous (k : K) (h : C(K, ℝ)) :
    leftTranslation k (ofCompactContinuous h) =
      ofCompactContinuous (h.comp (ContinuousMap.mulLeft k⁻¹)) := by
  ext z; simp [coe_leftTranslation]

/-- Pullback `h ↦ h ∘ τ` of `C(K, ℝ)` into `UCB G` along `τ : G →ₜ* K` for compact `K`. -/
def compDenseHom (τ : G →ₜ* K) : C(K, ℝ) →ₐ[ℝ] UCB G :=
  (compRightAlgHom τ).comp ofCompactContinuous.toAlgHom

@[simp] theorem compDenseHom_apply (τ : G →ₜ* K) (h : C(K, ℝ)) (x : G) :
    (compDenseHom τ h : G →ᵇ ℝ) x = h (τ x) := by simp [compDenseHom]

/-- `UCB.compDenseHom τ` preserves the pointwise order. -/
theorem monotone_compDenseHom (τ : G →ₜ* K) : Monotone (compDenseHom τ) :=
  (monotone_compRightAlgHom τ).comp fun _ _ hle ↦ le_def.mpr hle

/-- `UCB.compDenseHom τ` does not increase the supremum norm. -/
theorem norm_compDenseHom_le (τ : G →ₜ* K) (h : C(K, ℝ)) : ‖compDenseHom τ h‖ ≤ ‖h‖ :=
  (norm_compRightAlgHom_apply_le τ (ofCompactContinuous h)).trans_eq (norm_ofCompactContinuous h)

/-- When `τ : G →ₜ* K` has dense range, `UCB.compDenseHom τ` is norm-preserving. -/
theorem norm_compDenseHom_eq {τ : G →ₜ* K} (hτ : DenseRange τ) (h : C(K, ℝ)) :
    ‖compDenseHom τ h‖ = ‖h‖ := by
  refine le_antisymm (norm_compDenseHom_le τ h)
    ((ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun z ↦ ?_)
  refine hτ.induction_on z (isClosed_le (continuous_norm.comp h.continuous) continuous_const)
    fun x ↦ ?_
  simpa [compDenseHom_apply] using (compDenseHom τ h : G →ᵇ ℝ).norm_coe_le_norm x

/-- `UCB.compDenseHom τ` intertwines `leftTranslation g` with left translation by `(τ g)⁻¹`. -/
theorem leftTranslation_compDenseHom (τ : G →ₜ* K) (g : G) (h : C(K, ℝ)) :
    leftTranslation g (compDenseHom τ h) =
      compDenseHom τ (h.comp (ContinuousMap.mulLeft (τ g)⁻¹)) := by
  simp [compDenseHom, ← compRightAlgHom_leftTranslation, leftTranslation_ofCompactContinuous]
end CompactPullback

/-- Additive pullback of `C(K, ℝ)` into `UCB (Multiplicative G)` along `τ : G →ₜ+ K`. -/
def compAddDenseHom {G K : Type*} [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K]
    (τ : G →ₜ+ K) : C(K, ℝ) →ₐ[ℝ] UCB (Multiplicative G) :=
  (compDenseHom τ.toMultiplicativeHom).comp
    (ContinuousMap.compStarAlgHom' ℝ ℝ ⟨Multiplicative.toAdd, continuous_toAdd⟩).toAlgHom

@[simp] theorem compAddDenseHom_apply {G K : Type*} [AddGroup G] [TopologicalSpace G]
    [IsTopologicalAddGroup G] [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K]
    [CompactSpace K] (τ : G →ₜ+ K) (h : C(K, ℝ)) (x : Multiplicative G) :
    (compAddDenseHom τ h : Multiplicative G →ᵇ ℝ) x = h (τ x.toAdd) := by
  simp [compAddDenseHom, ContinuousAddMonoidHom.toMultiplicativeHom]; rfl
end TauCeti.UCB

namespace TauCeti.Mean

section CompactInvariantMean
variable {G K : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K] [T2Space K]
  [MeasurableSpace K] [BorelSpace K]

/-- **Uniqueness of left-invariant mean on a compact Hausdorff topological group**: every
left-invariant mean on `UCB K` coincides with integration against `TauCeti.haarProb K`. -/
theorem IsLeftInvariant.eq_integral_haarProb {m : Mean K} (hm : m.IsLeftInvariant) :
    m = Mean.integral (haarProb K) := by
  let L : C(K, ℝ) →ₗ[ℝ] ℝ :=
    m.toPositiveLinearMap.toLinearMap.comp (UCB.ofCompactContinuous (K := K)).toLinearMap
  obtain ⟨μ, hreg, hμ⟩ := LinearMap.exists_regular_integral_eq L
    fun h hh ↦ map_nonneg m (UCB.le_def.mpr fun z ↦ hh z)
  have _ : μ.Regular := hreg
  have hμ1 : μ.real univ = 1 := by simpa [L] using hμ 1
  have hμ_univ : μ univ = (haarProb K) univ := by
    rw [measure_univ (μ := haarProb K), ← ENNReal.ofReal_toReal (measure_ne_top μ univ),
      ← measureReal_def, hμ1, ENNReal.ofReal_one]
  have _ : μ.IsMulLeftInvariant := ⟨fun k ↦ by
    have _ : (Measure.map (Homeomorph.mulLeft k) μ).Regular := hreg.map (Homeomorph.mulLeft k)
    refine Measure.ext_of_integral_eq_on_compactlySupported fun f ↦ ?_
    change ∫ z, f z ∂Measure.map (Homeomorph.mulLeft k).toMeasurableEquiv μ = ∫ z, f z ∂μ
    rw [integral_map_equiv (Homeomorph.mulLeft k).toMeasurableEquiv f]
    change ∫ z, (f.toContinuousMap.comp (ContinuousMap.mulLeft k)) z ∂μ =
      ∫ z, f.toContinuousMap z ∂μ
    rw [hμ, hμ]
    change m (UCB.ofCompactContinuous (f.toContinuousMap.comp (ContinuousMap.mulLeft k))) =
      m (UCB.ofCompactContinuous f.toContinuousMap)
    rw [← inv_inv k, ← UCB.leftTranslation_ofCompactContinuous, hm.apply_leftTranslation]⟩
  have hμ_eq : μ = haarProb K :=
    Measure.isMulLeftInvariant_eq_of_measure_univ_eq μ (haarProb K) hμ_univ
  refine Mean.ext fun φ ↦ ?_
  have hφ := hμ (UCB.ofCompactContinuous.symm φ)
  have hlhs : L (UCB.ofCompactContinuous.symm φ) = m φ := by
    simp [L]
  rw [← hlhs, ← hφ, hμ_eq, Mean.integral_apply]; rfl

variable (K) in
/-- Integration against `haarProb K` is the unique left-invariant mean on `UCB K`. -/
theorem existsUnique_isLeftInvariant_of_compactSpace : ∃! m : Mean K, m.IsLeftInvariant :=
  ⟨Mean.integral (haarProb K), Mean.isLeftInvariant_integral, fun _ hm ↦ hm.eq_integral_haarProb⟩

/-- **Dense-Range Compact Group Integral Theorem**: for dense-range `τ : G →ₜ* K` into compact
Hausdorff `K` and left-invariant `m : Mean G`, `m (h ∘ τ) = ∫ z, h z ∂(haarProb K)`. -/
theorem IsLeftInvariant.apply_compDenseHom {m : Mean G} (hm : m.IsLeftInvariant)
    {τ : G →ₜ* K} (hτ : DenseRange τ) (h : C(K, ℝ)) :
    m (UCB.compDenseHom τ h) = ∫ z, h z ∂(haarProb K) := by
  have key := congrArg (fun ν : Mean K ↦ ν (UCB.ofCompactContinuous h))
    ((hm.map hτ).eq_integral_haarProb)
  simpa [Mean.map_apply, Mean.integral_apply, UCB.compDenseHom] using key
end CompactInvariantMean

/-- **Additive Dense-Range Compact Group Integral Theorem**: for dense-range `τ : G →ₜ+ K` into
compact Hausdorff `K` and left-invariant `m : Mean (Multiplicative G)`,
`m (UCB.compAddDenseHom τ h) = ∫ z, h z ∂(BohrCompactification.addHaarProb K)`. -/
theorem IsLeftInvariant.apply_compAddDenseHom {G K : Type*}
    [AddGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [AddGroup K] [TopologicalSpace K] [IsTopologicalAddGroup K] [CompactSpace K] [T2Space K]
    [MeasurableSpace K] [BorelSpace K] {m : Mean (Multiplicative G)} (hm : m.IsLeftInvariant)
    {τ : G →ₜ+ K} (hτ : DenseRange τ) (h : C(K, ℝ)) :
    m (UCB.compAddDenseHom τ h) = ∫ z, h z ∂(BohrCompactification.addHaarProb K) := by
  let _ : T2Space (Multiplicative K) := inferInstanceAs (T2Space K)
  let _ : MeasurableSpace (Multiplicative K) := ‹MeasurableSpace K›
  have _ : BorelSpace (Multiplicative K) := ⟨BorelSpace.measurable_eq (α := K)⟩
  have hτMul : DenseRange τ.toMultiplicativeHom :=
    (Multiplicative.ofAdd (α := K)).surjective.denseRange.comp
      (hτ.comp Multiplicative.toAdd.surjective.denseRange τ.continuous) continuous_ofAdd
  rw [show m (UCB.compAddDenseHom τ h) =
      ∫ z, (h.comp ⟨Multiplicative.toAdd, continuous_toAdd⟩) z ∂(haarProb (Multiplicative K)) from
    hm.apply_compDenseHom hτMul (h.comp ⟨Multiplicative.toAdd, continuous_toAdd⟩)]
  let eMeas : Multiplicative K ≃ᵐ K := ⟨Multiplicative.toAdd, measurable_id, measurable_id⟩
  let ν : Measure K := Measure.map eMeas (haarProb (Multiplicative K))
  have _ : ν.IsAddLeftInvariant := ⟨fun k ↦ by
    ext s hs
    rw [Measure.map_apply (measurable_const_add k) hs,
      Measure.map_apply eMeas.measurable (measurable_const_add k hs),
      Measure.map_apply eMeas.measurable hs]
    exact measure_preimage_mul _ (Multiplicative.ofAdd k) _⟩
  have hν_univ : ν univ = (BohrCompactification.addHaarProb K) univ := by
    rw [Measure.map_apply eMeas.measurable .univ, preimage_univ, measure_univ, measure_univ]
  rw [← Measure.isAddLeftInvariant_eq_of_measure_univ_eq ν
      (BohrCompactification.addHaarProb K) hν_univ,
    integral_map_equiv eMeas h]; rfl
end TauCeti.Mean

/-! ### Bohr Almost Periodic Subalgebra and Unique Bohr Mean -/

namespace BohrCompactification
open TauCeti

section BohrAlmostPeriodic
variable {G : Type*} [CommGroup G] [TopologicalSpace G]

variable (G) in
/-- The **Bohr mean** on `C(BohrCompactification G, ℝ)` via normalized Haar integration. -/
def bohrMean (h : C(BohrCompactification G, ℝ)) : ℝ :=
  ∫ z, h z ∂(haarProb (BohrCompactification G))

/-- Explicit integral formula for `BohrCompactification.bohrMean`. -/
theorem bohrMean_def (h : C(BohrCompactification G, ℝ)) :
    bohrMean G h = ∫ z, h z ∂(haarProb (BohrCompactification G)) := (rfl)

@[simp] theorem bohrMean_one : bohrMean G 1 = 1 := by simp [bohrMean_def]

@[simp] theorem bohrMean_add (h₁ h₂ : C(BohrCompactification G, ℝ)) :
    bohrMean G (h₁ + h₂) = bohrMean G h₁ + bohrMean G h₂ :=
  integral_add (h₁.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (h₂.continuous.integrable_of_hasCompactSupport (.of_compactSpace _))

@[simp] theorem bohrMean_smul (c : ℝ) (h : C(BohrCompactification G, ℝ)) :
    bohrMean G (c • h) = c * bohrMean G h := integral_smul c h

/-- Nonnegativity of `BohrCompactification.bohrMean` on nonnegative continuous functions. -/
theorem bohrMean_nonneg {h : C(BohrCompactification G, ℝ)} (hh : 0 ≤ h) : 0 ≤ bohrMean G h :=
  integral_nonneg hh

/-- Supremum-norm bound `|bohrMean G h| ≤ ‖h‖`. -/
theorem abs_bohrMean_le_norm (h : C(BohrCompactification G, ℝ)) : |bohrMean G h| ≤ ‖h‖ := by
  calc |∫ z, h z ∂(haarProb (BohrCompactification G))|
      = ‖∫ z, h z ∂(haarProb (BohrCompactification G))‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∫ z, ‖h z‖ ∂(haarProb (BohrCompactification G)) := norm_integral_le_integral_norm _
    _ ≤ ∫ _z, ‖h‖ ∂(haarProb (BohrCompactification G)) :=
        integral_mono_of_nonneg (ae_of_all _ fun _ ↦ norm_nonneg _) (integrable_const ‖h‖)
          (ae_of_all _ fun z ↦ h.norm_coe_le_norm z)
    _ = ‖h‖ := by simp

@[simp] theorem bohrMean_comp_mulLeft (w : BohrCompactification G)
    (h : C(BohrCompactification G, ℝ)) :
    bohrMean G (h.comp (ContinuousMap.mulLeft w)) = bohrMean G h := integral_mul_left_eq_self h w

section TopologicalCommGroup
variable [IsTopologicalGroup G]

variable (G) in
/-- The **Bohr almost periodic subalgebra** of `UCB G`. -/
def bohrAPSubalgebra : Subalgebra ℝ (UCB G) :=
  (UCB.compDenseHom (of G)).range

theorem mem_bohrAPSubalgebra_iff {f : UCB G} :
    f ∈ bohrAPSubalgebra G ↔
      ∃ h : C(BohrCompactification G, ℝ),
        UCB.compDenseHom (of G) h = f := (Iff.rfl)

/-- `bohrAPSubalgebra G` is invariant under left translation. -/
theorem leftTranslation_mem_bohrAPSubalgebra (g : G) {f : UCB G} (hf : f ∈ bohrAPSubalgebra G) :
    UCB.leftTranslation g f ∈ bohrAPSubalgebra G := by
  rw [mem_bohrAPSubalgebra_iff] at hf ⊢; rcases hf with ⟨h, rfl⟩
  exact ⟨h.comp (ContinuousMap.mulLeft (of G g)⁻¹),
    (UCB.leftTranslation_compDenseHom (of G) g h).symm⟩

variable (G) in
/-- `bohrAPSubalgebra G` is closed in `UCB G` under the supremum norm. -/
theorem isClosed_bohrAPSubalgebra : IsClosed (bohrAPSubalgebra G : Set (UCB G)) :=
  (AddMonoidHomClass.isometry_of_norm (UCB.compDenseHom (of G))
    (UCB.norm_compDenseHom_eq (denseRange_of G))).isClosedEmbedding
    |>.isClosed_range
end TopologicalCommGroup
end BohrAlmostPeriodic
end BohrCompactification

namespace TauCeti.Mean
section BohrAlmostPeriodicMean
variable {G : Type*} [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- Every left-invariant mean on `G` agrees with `BohrCompactification.bohrMean G` on pullbacks
from `bG`. -/
theorem IsLeftInvariant.apply_bohrCompactification {m : Mean G}
    (hm : m.IsLeftInvariant) (h : C(BohrCompactification G, ℝ)) :
    m (UCB.compDenseHom (BohrCompactification.of G) h) = BohrCompactification.bohrMean G h :=
  hm.apply_compDenseHom (BohrCompactification.denseRange_of G) h

/-- **Uniqueness of invariant means on Bohr almost periodic functions**: any two left-invariant
means on a commutative topological group `G` agree on `BohrCompactification.bohrAPSubalgebra G`. -/
theorem IsLeftInvariant.eq_on_bohrAPSubalgebra {m₁ m₂ : Mean G}
    (hm₁ : m₁.IsLeftInvariant) (hm₂ : m₂.IsLeftInvariant) {f : UCB G}
    (hf : f ∈ BohrCompactification.bohrAPSubalgebra G) : m₁ f = m₂ f := by
  rw [BohrCompactification.mem_bohrAPSubalgebra_iff] at hf; rcases hf with ⟨h, rfl⟩
  rw [hm₁.apply_bohrCompactification, hm₂.apply_bohrCompactification]
end BohrAlmostPeriodicMean
end TauCeti.Mean

namespace BohrCompactification
open TauCeti
variable (G : Type*) [CommGroup G] [TopologicalSpace G] [IsTopologicalGroup G] in
/-- Every commutative topological group admits a left-invariant mean agreeing with `bohrMean`. -/
theorem exists_isLeftInvariant_apply_bohrCompactification :
    ∃ m : Mean G, m.IsLeftInvariant ∧
      ∀ h : C(BohrCompactification G, ℝ),
        m (UCB.compDenseHom (of G) h) = bohrMean G h :=
  let ⟨m, hm⟩ := (amenable_iff G).mp inferInstance
  ⟨m, hm, hm.apply_bohrCompactification⟩
end BohrCompactification

namespace AddBohrCompactification
open TauCeti
section AddBohrAlmostPeriodic
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A]

variable (A) in
/-- The **additive Bohr mean** on `C(AddBohrCompactification A, ℝ)`. -/
def addBohrMean (h : C(AddBohrCompactification A, ℝ)) : ℝ :=
  ∫ z, h z ∂(BohrCompactification.addHaarProb (AddBohrCompactification A))

/-- Explicit integral formula for `AddBohrCompactification.addBohrMean`. -/
theorem addBohrMean_def (h : C(AddBohrCompactification A, ℝ)) :
    addBohrMean A h =
      ∫ z, h z ∂(BohrCompactification.addHaarProb (AddBohrCompactification A)) := (rfl)

@[simp] theorem addBohrMean_one : addBohrMean A 1 = 1 := by simp [addBohrMean_def]

@[simp] theorem addBohrMean_comp_addLeft (w : AddBohrCompactification A)
    (h : C(AddBohrCompactification A, ℝ)) :
    addBohrMean A (h.comp (ContinuousMap.addLeft w)) = addBohrMean A h :=
  integral_add_left_eq_self h w

section TopologicalAddCommGroup
variable [IsTopologicalAddGroup A]

variable (A) in
/-- The **additive Bohr almost periodic subalgebra** of `UCB (Multiplicative A)`. -/
def addBohrAPSubalgebra : Subalgebra ℝ (UCB (Multiplicative A)) :=
  (UCB.compAddDenseHom (of A)).range

theorem mem_addBohrAPSubalgebra_iff {f : UCB (Multiplicative A)} :
    f ∈ addBohrAPSubalgebra A ↔
      ∃ h : C(AddBohrCompactification A, ℝ),
        UCB.compAddDenseHom (of A) h = f := (Iff.rfl)
end TopologicalAddCommGroup
end AddBohrAlmostPeriodic
end AddBohrCompactification

namespace TauCeti.Mean
section AddBohrAlmostPeriodicMean
variable {A : Type*} [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]

/-- Every left-invariant mean on `Multiplicative A` agrees with
`AddBohrCompactification.addBohrMean A` on pullbacks. -/
theorem IsLeftInvariant.apply_addBohrCompactification
    {m : Mean (Multiplicative A)} (hm : m.IsLeftInvariant)
    (h : C(AddBohrCompactification A, ℝ)) :
    m (UCB.compAddDenseHom (AddBohrCompactification.of A) h) =
      AddBohrCompactification.addBohrMean A h :=
  hm.apply_compAddDenseHom (AddBohrCompactification.denseRange_of A) h

/-- Any two left-invariant means on `Multiplicative A` agree on
`AddBohrCompactification.addBohrAPSubalgebra A`. -/
theorem IsLeftInvariant.eq_on_addBohrAPSubalgebra
    {m₁ m₂ : Mean (Multiplicative A)} (hm₁ : m₁.IsLeftInvariant) (hm₂ : m₂.IsLeftInvariant)
    {f : UCB (Multiplicative A)} (hf : f ∈ AddBohrCompactification.addBohrAPSubalgebra A) :
    m₁ f = m₂ f := by
  rw [AddBohrCompactification.mem_addBohrAPSubalgebra_iff] at hf; rcases hf with ⟨h, rfl⟩
  rw [hm₁.apply_addBohrCompactification, hm₂.apply_addBohrCompactification]
end AddBohrAlmostPeriodicMean
end TauCeti.Mean

/-! ### Concrete `[Nontrivial]` Witnesses and Sharpness Counterexamples -/

namespace AddBohrCompactification
/-- Positive witness: `AddBohrCompactification ℤ` is a nontrivial compact Hausdorff group. -/
theorem nontrivial_int : Nontrivial (AddBohrCompactification ℤ) := inferInstance

/-- Positive witness: `AddBohrCompactification.of ℤ` is injective. -/
theorem injective_of_int : Injective (of ℤ) := of_injective_of_discrete ℤ

/-- Negative witness (sharpness of precompactness): `of ℤ` is not a topological embedding. -/
theorem not_isEmbedding_of_int : ¬ IsEmbedding (of ℤ) := not_isEmbedding_of_of_infinite ℤ

/-- Negative witness (strictness of compactification): `of ℤ` is not surjective. -/
theorem not_surjective_of_int : ¬ Surjective (of ℤ) := not_surjective_of_of_infinite ℤ

/-- Positive witness: on the nontrivial finite compact group `ZMod 2`, `of (ZMod 2)` is a
homeomorphism. -/
theorem isHomeomorph_of_zmod_two : IsHomeomorph (of (ZMod 2)) :=
  (equivOfCompact (ZMod 2)).toHomeomorph.isHomeomorph

/-- Sharpness counterexample: when nontrivial `ZMod 2` carries the indiscrete topology `⊤`, `of` is
not injective. -/
theorem not_injective_of_indiscrete_zmod_two : ¬ Injective (@of (ZMod 2) _ ⊤) := by
  let _ : TopologicalSpace (ZMod 2) := ⊤
  intro hinj
  have heval : TopologicalAddGroup.evalAddCharacterHom (ZMod 2) 1 =
      TopologicalAddGroup.evalAddCharacterHom (ZMod 2) 0 := by
    refine Subtype.ext <| PointwiseContinuousMap.ext fun χ ↦ ?_
    change χ.val 1 = χ.val 0; by_contra hne
    obtain ⟨U, _, hU, _, h1, h0, hdisj⟩ := t2_separation hne
    rcases (TopologicalSpace.isOpen_top_iff (χ.val ⁻¹' U)).mp (hU.preimage χ.val.continuous) with
      heq | heq
    · have h1' : (1 : ZMod 2) ∈ χ.val ⁻¹' U := h1; rw [heq] at h1'; exact h1'
    · exact Set.disjoint_left.mp hdisj (show (0 : ZMod 2) ∈ χ.val ⁻¹' U from heq.symm ▸ trivial) h0
  exact one_ne_zero (hinj (congrArg (AddRaikovCompletion.coeHom _) heval))
end AddBohrCompactification
end
