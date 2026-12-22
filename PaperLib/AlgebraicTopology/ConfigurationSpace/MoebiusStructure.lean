module

public import PaperLib.AlgebraicTopology.Operad.Configuration
public import Mathlib.Topology.Algebra.ProperAction.Basic

/-!
# Orbit Configuration Spaces, Admissible Product Configurations, and Ptolemaean Möbius Structures

Coordinate-free diagonal group actions on `OrderedConfigurationSpace X I`, topological orbit
configuration spaces `OrbitConfigurationSpace G X I`, admissible product configuration spaces
`AdmissibleConfigurationSpace X Y I` and their `G × H`-orbit factorizations, and Buyalo's theory of
positive cross-ratios, Möbius structures, Ptolemaean quadruples and circles, pseudo-semimetric and
semimetric kernel cross-ratios, and equivariant transport on `OrderedConfigurationSpace S (Fin 4)`.

## Main declarations

- `PaperLib.Topology.OrderedConfigurationSpace.{diagSMul, diagMulAction, properSMul_diagMulAction}`,
  `PaperLib.Topology.OrbitConfigurationSpace.{isOpenQuotientMap_mk, t2Space_iff_isClosed_orbitRel}`,
  `PaperLib.Topology.OrbitConfigurationSpace.{t2Space_of_isClosed_orbitRel, t2Space_of_properSMul}`,
  `PaperLib.Topology.OrbitConfigurationSpace.congrHomeomorph`: diagonal actions and orbit
  configuration spaces.
- `PaperLib.Topology.{admissibleConfigSet, isOpen_admissibleConfigSet}`,
  `PaperLib.Topology.{AdmissibleConfigurationSpace, admissibleProdHomeomorph}`,
  `PaperLib.Topology.{AdmissibleOrbitConfigurationSpace, admissibleOrbitProdHomeomorph}`:
  admissible product configurations and product orbit homeomorphisms.
- `PaperLib.Topology.{permSwap0123, permSwap0213, permSwap0312, permSwap23, permSwap12}`,
  `PaperLib.Topology.{permCycle123, permCycle132, IsPositiveCrossRatio, crossRatioTwo}`,
  `PaperLib.Topology.{moebiusMap, permCrossRatioVal, crossRatioSixSet}`,
  `PaperLib.Topology.IsPositiveCrossRatio.{apply_reindex, range_apply_reindex}`,
  `PaperLib.Topology.{IsPtolemaeanQuadruple, IsPtolemaeanCrossRatio, IsPtolemaeanCircle}`,
  `PaperLib.Topology.crossRatioAutSubgroup`: Buyalo positive cross-ratios, `S_4` determination,
  Ptolemaean structures, and automorphism groups.
- `PaperLib.Topology.{IsPseudoSemimetric, IsSemimetric, isSemimetric_dist, kernelCrossRatio}`,
  `PaperLib.Topology.{isPositiveCrossRatio_kernelCrossRatio, IsSemimetricCrossRatio}`,
  `PaperLib.Topology.{pullbackCrossRatio, pullbackSemimetric, crossRatioAutMulEquiv}`:
  semimetrics, kernel cross-ratios, equivariant transport, and Euclidean `ℝ` witnesses.
-/

public section
namespace PaperLib.Topology
open _root_.Topology
universe u v w

/-! ### Diagonal group actions on `OrderedConfigurationSpace` and `OrbitConfigurationSpace` -/

namespace OrderedConfigurationSpace
section SetTheoretic
variable {G : Type*} {X : Type u} {I : Type v} {I' : Type w}

/-- Left diagonal point-action of `g : G` on `p : OrderedConfigurationSpace X I`. -/
@[expose] def diagSMul [Group G] [MulAction G X] (g : G) (p : OrderedConfigurationSpace X I) :
    OrderedConfigurationSpace X I :=
  ⟨fun i ↦ g • p i, (MulAction.injective g).comp p.injective⟩

lemma diagSMul_def [Group G] [MulAction G X] (g : G) (p : OrderedConfigurationSpace X I) :
    diagSMul g p = ⟨fun i ↦ g • p i, (MulAction.injective g).comp p.injective⟩ := rfl
@[simp, grind =] lemma diagSMul_apply [Group G] [MulAction G X] (g : G)
    (p : OrderedConfigurationSpace X I) (i : I) : diagSMul g p i = g • p i := rfl
@[simp, grind =] theorem diagSMul_one [Group G] [MulAction G X]
    (p : OrderedConfigurationSpace X I) : diagSMul (1 : G) p = p := by ext i; simp
theorem diagSMul_mul [Group G] [MulAction G X] (g₁ g₂ : G) (p : OrderedConfigurationSpace X I) :
    diagSMul (g₁ * g₂) p = diagSMul g₁ (diagSMul g₂ p) := by ext i; simp [mul_smul]
@[simp, grind =] theorem diagSMul_inv_diagSMul [Group G] [MulAction G X] (g : G)
    (p : OrderedConfigurationSpace X I) : diagSMul g⁻¹ (diagSMul g p) = p := by
  rw [← diagSMul_mul, inv_mul_cancel, diagSMul_one]
@[simp, grind =] theorem diagSMul_diagSMul_inv [Group G] [MulAction G X] (g : G)
    (p : OrderedConfigurationSpace X I) : diagSMul g (diagSMul g⁻¹ p) = p := by
  rw [← diagSMul_mul, mul_inv_cancel, diagSMul_one]

/-- `diagSMul` commutes with contravariant index reindexing. -/
theorem diagSMul_reindex [Group G] [MulAction G X] (g : G) (e : I' ≃ I)
    (p : OrderedConfigurationSpace X I) :
    diagSMul g (p.reindex e) = (diagSMul g p).reindex e := by ext i'; simp

/-- Explicit left `MulAction` of `G` on `OrderedConfigurationSpace X I` by diagonal point-action
(defined explicitly to avoid instance diamonds with `instMulActionPerm` when `X = I`). -/
@[expose, instance_reducible] def diagMulAction (G : Type*) (X : Type u) (I : Type v) [Group G]
    [MulAction G X] : MulAction G (OrderedConfigurationSpace X I) where
  smul g p := diagSMul g p
  one_smul := diagSMul_one
  mul_smul := diagSMul_mul

lemma diagMulAction_smul_def [Group G] [MulAction G X] (g : G)
    (p : OrderedConfigurationSpace X I) :
    @SMul.smul G (OrderedConfigurationSpace X I) (diagMulAction G X I).toSMul g p =
      diagSMul g p := rfl

/-- Stabilization under `diagSMul`: `diagSMul g p = p` iff `g` fixes every `p i`. -/
theorem diagSMul_eq_self_iff [Group G] [MulAction G X] {g : G}
    {p : OrderedConfigurationSpace X I} :
    diagSMul g p = p ↔ ∀ i : I, g • p i = p i :=
  ⟨fun h i ↦ DFunLike.congr_fun h i, fun h ↦ ext h⟩
end SetTheoretic

section Topological
variable {G : Type*} [Group G] {X : Type u} [TopologicalSpace X] [MulAction G X] {I : Type v}

/-- Diagonal action by `g : G` as a self-homeomorphism of `OrderedConfigurationSpace X I`. -/
@[expose] def diagSMulHomeomorph [ContinuousConstSMul G X] (g : G) :
    OrderedConfigurationSpace X I ≃ₜ OrderedConfigurationSpace X I where
  toFun p := diagSMul g p
  invFun p := diagSMul g⁻¹ p
  left_inv := diagSMul_inv_diagSMul g
  right_inv := diagSMul_diagSMul_inv g
  continuous_toFun := continuous_iff.mpr fun i ↦ (continuous_const_smul g).comp (continuous_eval i)
  continuous_invFun :=
    continuous_iff.mpr fun i ↦ (continuous_const_smul g⁻¹).comp (continuous_eval i)

@[simp, grind =] lemma diagSMulHomeomorph_apply [ContinuousConstSMul G X] (g : G)
    (p : OrderedConfigurationSpace X I) : diagSMulHomeomorph g p = diagSMul g p := rfl
@[simp, grind =] lemma diagSMulHomeomorph_symm [ContinuousConstSMul G X] (g : G) :
    (diagSMulHomeomorph (X := X) (I := I) g).symm = diagSMulHomeomorph g⁻¹ := by ext p : 1; rfl
@[continuity, fun_prop] theorem continuous_diagSMul [ContinuousConstSMul G X] (g : G) :
    Continuous (fun p : OrderedConfigurationSpace X I ↦ diagSMul g p) :=
  (diagSMulHomeomorph g).continuous

/-- `ContinuousConstSMul` for `diagMulAction G X I` when `[ContinuousConstSMul G X]`. -/
theorem continuousConstSMul_diagMulAction [ContinuousConstSMul G X] :
    @ContinuousConstSMul G (OrderedConfigurationSpace X I) _ (diagMulAction G X I).toSMul :=
  let _ : MulAction G (OrderedConfigurationSpace X I) := diagMulAction G X I
  ⟨continuous_diagSMul⟩

/-- Joint continuity `ContinuousSMul` for `diagMulAction G X I` when `[ContinuousSMul G X]`. -/
theorem continuousSMul_diagMulAction [TopologicalSpace G] [ContinuousSMul G X] :
    @ContinuousSMul G (OrderedConfigurationSpace X I) (diagMulAction G X I).toSMul _ _ :=
  let _ : MulAction G (OrderedConfigurationSpace X I) := diagMulAction G X I
  ⟨continuous_iff.mpr fun i ↦ continuous_fst.smul ((continuous_eval i).comp continuous_snd)⟩

/-- Over Hausdorff `X` and nonempty `I`, `[ProperSMul G X]` implies properness of
`diagMulAction`. -/
theorem properSMul_diagMulAction [TopologicalSpace G] [T2Space X] [ProperSMul G X] [Nonempty I] :
    @ProperSMul G (OrderedConfigurationSpace X I) _ _ _ (diagMulAction G X I) := by
  let _ : MulAction G (OrderedConfigurationSpace X I) := diagMulAction G X I
  obtain ⟨i₀⟩ := ‹Nonempty I›
  rw [properSMul_iff_continuousSMul_ultrafilter_tendsto_t2]
  refine ⟨continuousSMul_diagMulAction, fun 𝒰 p₁ p₂ h ↦ ?_⟩
  let proj : G × OrderedConfigurationSpace X I → G × X := Prod.map id (fun p ↦ p i₀)
  have hproj : Filter.Tendsto (fun gx : G × X ↦ (gx.1 • gx.2, gx.2))
      (Ultrafilter.map proj 𝒰) (nhds (p₁ i₀, p₂ i₀)) := by
    have heq : (fun gx : G × X ↦ (gx.1 • gx.2, gx.2)) ∘ proj =
        Prod.map (fun p : OrderedConfigurationSpace X I ↦ p i₀)
          (fun p : OrderedConfigurationSpace X I ↦ p i₀) ∘
          (fun gp : G × OrderedConfigurationSpace X I ↦ (gp.1 • gp.2, gp.2)) := rfl
    rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff, heq]
    exact (((continuous_eval i₀).prodMap (continuous_eval i₀)).tendsto (p₁, p₂)).comp h
  obtain ⟨g, hg⟩ := (properSMul_iff_continuousSMul_ultrafilter_tendsto_t2.mp ‹ProperSMul G X›).2
    (Ultrafilter.map proj 𝒰) (p₁ i₀) (p₂ i₀) hproj
  rw [Ultrafilter.coe_map, Filter.tendsto_map'_iff] at hg; exact ⟨g, hg⟩
end Topological
end OrderedConfigurationSpace

/-- Orbit equivalence relation on `OrderedConfigurationSpace X I` for the diagonal `G`-action. -/
@[expose, instance_reducible] def diagOrbitRel (G : Type*) (X : Type u) (I : Type v) [Group G]
    [MulAction G X] : Setoid (OrderedConfigurationSpace X I) :=
  let _ : MulAction G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.diagMulAction G X I
  MulAction.orbitRel G (OrderedConfigurationSpace X I)

/-- The *orbit configuration space* $\mathrm{Conf}_I(X) / G$ modulo the diagonal `G`-action. -/
@[expose] def OrbitConfigurationSpace (G : Type*) (X : Type u) (I : Type v) [Group G]
    [MulAction G X] : Type (max u v) := Quotient (diagOrbitRel G X I)

namespace OrbitConfigurationSpace
section SetTheoretic
variable {G : Type*} [Group G] {X : Type u} [MulAction G X] {I : Type v} {I' : Type w}

/-- Canonical orbit projection `OrderedConfigurationSpace X I → OrbitConfigurationSpace G X I`. -/
@[expose] def mk (p : OrderedConfigurationSpace X I) : OrbitConfigurationSpace G X I :=
  Quotient.mk (diagOrbitRel G X I) p

lemma mk_def (p : OrderedConfigurationSpace X I) :
    mk (G := G) p = Quotient.mk (diagOrbitRel G X I) p := rfl

/-- Surjectivity of `OrbitConfigurationSpace.mk`. -/
theorem mk_surjective : Function.Surjective (mk (G := G) (X := X) (I := I)) :=
  Quotient.mk_surjective

/-- Quotient induction principle for `OrbitConfigurationSpace G X I`. -/
@[elab_as_elim] protected theorem inductionOn {motive : OrbitConfigurationSpace G X I → Prop}
    (c : OrbitConfigurationSpace G X I)
    (h : ∀ p : OrderedConfigurationSpace X I, motive (mk p)) : motive c := Quotient.inductionOn c h

/-- Universal descent of a `diagSMul`-invariant function out of `OrderedConfigurationSpace X I`. -/
@[expose] protected def lift {α : Sort*} (f : OrderedConfigurationSpace X I → α)
    (h : ∀ (g : G) (p : OrderedConfigurationSpace X I),
      f (OrderedConfigurationSpace.diagSMul g p) = f p) :
    OrbitConfigurationSpace G X I → α :=
  let _ : MulAction G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.diagMulAction G X I
  Quotient.lift f fun _ q hpq ↦ by
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq); exact h g q

@[simp, grind =] protected theorem lift_mk {α : Sort*} (f : OrderedConfigurationSpace X I → α)
    (h : ∀ (g : G) (p : OrderedConfigurationSpace X I),
      f (OrderedConfigurationSpace.diagSMul g p) = f p)
    (p : OrderedConfigurationSpace X I) : OrbitConfigurationSpace.lift f h (mk p) = f p := rfl

/-- Orbit equality criterion for `OrbitConfigurationSpace.mk`. -/
theorem mk_eq_mk_iff {p q : OrderedConfigurationSpace X I} :
    mk (G := G) p = mk (G := G) q ↔ ∃ g : G, OrderedConfigurationSpace.diagSMul g q = p := by
  let _ : MulAction G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.diagMulAction G X I
  unfold mk OrbitConfigurationSpace diagOrbitRel
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; rfl

@[simp, grind =] theorem mk_diagSMul (g : G) (p : OrderedConfigurationSpace X I) :
    mk (G := G) (OrderedConfigurationSpace.diagSMul g p) = mk (G := G) p :=
  mk_eq_mk_iff.mpr ⟨g, rfl⟩

/-- On an empty index set `I`, `OrbitConfigurationSpace G X I` has a unique element. -/
instance instUniqueOfIsEmpty [IsEmpty I] : Unique (OrbitConfigurationSpace G X I) :=
  ⟨⟨mk default⟩, fun c ↦ by
    induction c using OrbitConfigurationSpace.inductionOn with | h p => ?_
    exact congrArg mk (Subsingleton.elim p default)⟩

/-- Over a subsingleton target `X` and nontrivial `I`, `OrbitConfigurationSpace G X I` is empty. -/
instance instIsEmptyOfSubsingleton [Subsingleton X] [Nontrivial I] :
    IsEmpty (OrbitConfigurationSpace G X I) :=
  ⟨fun c ↦ by
    induction c using OrbitConfigurationSpace.inductionOn with | h p => ?_
    exact isEmptyElim p⟩
end SetTheoretic

section Topological
variable {G : Type*} [Group G] {H : Type*} [Group H]
  {X : Type u} [TopologicalSpace X] [MulAction G X]
  {Y : Type*} [TopologicalSpace Y] [MulAction H Y] {I : Type v} {I' : Type w}

/-- Quotient topology on `OrbitConfigurationSpace G X I`. -/
instance instTopologicalSpace : TopologicalSpace (OrbitConfigurationSpace G X I) :=
  inferInstanceAs (TopologicalSpace (Quotient (diagOrbitRel G X I)))

@[continuity, fun_prop] theorem continuous_mk :
    Continuous (mk (G := G) (X := X) (I := I)) := continuous_quotient_mk'

/-- `OrbitConfigurationSpace.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk (G := G) (X := X) (I := I)) := isQuotientMap_quot_mk

/-- Universal continuity characterization out of `OrbitConfigurationSpace G X I`. -/
theorem continuous_iff_comp_mk {Z : Type*} [TopologicalSpace Z]
    {f : OrbitConfigurationSpace G X I → Z} : Continuous f ↔ Continuous (f ∘ mk) :=
  isQuotientMap_mk.continuous_iff

/-- Under `[ContinuousConstSMul G X]`, `OrbitConfigurationSpace.mk` is an open quotient map. -/
theorem isOpenQuotientMap_mk [ContinuousConstSMul G X] :
    IsOpenQuotientMap (mk (G := G) (X := X) (I := I)) := by
  let _ : MulAction G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.diagMulAction G X I
  have _ : ContinuousConstSMul G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.continuousConstSMul_diagMulAction
  exact MulAction.isOpenQuotientMap_quotientMk

/-- Under `[ContinuousConstSMul G X]`, `OrbitConfigurationSpace.mk` is an open map. -/
theorem isOpenMap_mk [ContinuousConstSMul G X] : IsOpenMap (mk (G := G) (X := X) (I := I)) :=
  isOpenQuotientMap_mk.isOpenMap

/-- Under `[ContinuousConstSMul G X]`, `OrbitConfigurationSpace G X I` is Hausdorff iff the
diagonal orbit relation is closed. -/
theorem t2Space_iff_isClosed_orbitRel [ContinuousConstSMul G X] :
    T2Space (OrbitConfigurationSpace G X I) ↔
      IsClosed {pq : OrderedConfigurationSpace X I × OrderedConfigurationSpace X I |
        ∃ g : G, OrderedConfigurationSpace.diagSMul g pq.2 = pq.1} := by
  rw [t2Space_iff_of_isOpenQuotientMap isOpenQuotientMap_mk]; simp_rw [mk_eq_mk_iff]

/-- Closedness of the diagonal orbit relation implies `T2Space (OrbitConfigurationSpace G X I)`. -/
theorem t2Space_of_isClosed_orbitRel [ContinuousConstSMul G X]
    (hclosed : IsClosed {pq : OrderedConfigurationSpace X I × OrderedConfigurationSpace X I |
      ∃ g : G, OrderedConfigurationSpace.diagSMul g pq.2 = pq.1}) :
    T2Space (OrbitConfigurationSpace G X I) :=
  t2Space_iff_isClosed_orbitRel.mpr hclosed

/-- Properness of `diagMulAction` implies `T2Space (OrbitConfigurationSpace G X I)`. -/
theorem t2Space_of_properSMul_diagMulAction [TopologicalSpace G]
    (hprop : @ProperSMul G (OrderedConfigurationSpace X I) _ _ _
      (OrderedConfigurationSpace.diagMulAction G X I)) :
    T2Space (OrbitConfigurationSpace G X I) := by
  let _ : MulAction G (OrderedConfigurationSpace X I) :=
    OrderedConfigurationSpace.diagMulAction G X I
  exact @t2Space_quotient_mulAction_of_properSMul G (OrderedConfigurationSpace X I) _ _ _ _ hprop

/-- Over Hausdorff `X`, `[ProperSMul G X]` implies `T2Space (OrbitConfigurationSpace G X I)`. -/
theorem t2Space_of_properSMul [TopologicalSpace G] [T2Space X] [ProperSMul G X] :
    T2Space (OrbitConfigurationSpace G X I) := by
  rcases isEmpty_or_nonempty I with hE | hN
  · infer_instance
  · exact t2Space_of_properSMul_diagMulAction OrderedConfigurationSpace.properSMul_diagMulAction

/-- Homeomorphism `OrbitConfigurationSpace G X I ≃ₜ OrbitConfigurationSpace H Y I` induced by an
equivariant homeomorphism `e : X ≃ₜ Y` along a group isomorphism `φ : G ≃* H`. -/
@[expose] def congrHomeomorph (φ : G ≃* H) (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) :
    OrbitConfigurationSpace G X I ≃ₜ OrbitConfigurationSpace H Y I where
  toFun := OrbitConfigurationSpace.lift
    (fun p ↦ mk (OrderedConfigurationSpace.congrHomeomorph e p)) fun g p ↦ by
      have hcomm : OrderedConfigurationSpace.congrHomeomorph e
          (OrderedConfigurationSpace.diagSMul g p) = OrderedConfigurationSpace.diagSMul (φ g)
            (OrderedConfigurationSpace.congrHomeomorph e p) := by
        ext i; simp [he]
      rw [hcomm, mk_diagSMul]
  invFun := OrbitConfigurationSpace.lift
    (fun q ↦ mk (OrderedConfigurationSpace.congrHomeomorph e.symm q))
    fun h q ↦ by
      have hcomm : OrderedConfigurationSpace.congrHomeomorph e.symm
          (OrderedConfigurationSpace.diagSMul h q) = OrderedConfigurationSpace.diagSMul
            (φ.symm h) (OrderedConfigurationSpace.congrHomeomorph e.symm q) := by
        ext i; apply e.injective; simp [he]
      rw [hcomm, mk_diagSMul]
  left_inv c := by
    induction c using OrbitConfigurationSpace.inductionOn with | h p => ?_
    rw [OrbitConfigurationSpace.lift_mk, OrbitConfigurationSpace.lift_mk]; congr 1; ext i; simp
  right_inv d := by
    induction d using OrbitConfigurationSpace.inductionOn with | h q => ?_
    rw [OrbitConfigurationSpace.lift_mk, OrbitConfigurationSpace.lift_mk]; congr 1; ext i; simp
  continuous_toFun := continuous_iff_comp_mk.mpr
    (continuous_mk.comp (OrderedConfigurationSpace.congrHomeomorph e).continuous)
  continuous_invFun := continuous_iff_comp_mk.mpr (continuous_mk.comp
    (OrderedConfigurationSpace.congrHomeomorph e.symm).continuous)

@[simp, grind =] theorem congrHomeomorph_mk (φ : G ≃* H) (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (p : OrderedConfigurationSpace X I) :
    congrHomeomorph φ e he (mk p) =
      mk (OrderedConfigurationSpace.congrHomeomorph e p) := rfl
@[simp, grind =] theorem congrHomeomorph_symm_mk (φ : G ≃* H) (e : X ≃ₜ Y)
    (he : ∀ (g : G) (x : X), e (g • x) = φ g • e x) (q : OrderedConfigurationSpace Y I) :
    (congrHomeomorph φ e he).symm (mk q) =
      mk (OrderedConfigurationSpace.congrHomeomorph e.symm q) := rfl

section Reindex
open OrderedConfigurationSpace (reindexHomeomorph_apply)

/-- Homeomorphism of orbit configuration spaces induced by contravariant reindexing `e : I' ≃ I`. -/
@[expose] def reindexHomeomorph (e : I' ≃ I) :
    OrbitConfigurationSpace G X I ≃ₜ OrbitConfigurationSpace G X I' where
  toFun := OrbitConfigurationSpace.lift
    (fun p ↦ mk (OrderedConfigurationSpace.reindexHomeomorph (X := X) e p))
    fun g p ↦ by
      rw [reindexHomeomorph_apply, reindexHomeomorph_apply,
        ← OrderedConfigurationSpace.diagSMul_reindex, mk_diagSMul]
  invFun := OrbitConfigurationSpace.lift
    (fun q ↦ mk (OrderedConfigurationSpace.reindexHomeomorph (X := X) e.symm q))
    fun g q ↦ by
      rw [reindexHomeomorph_apply, reindexHomeomorph_apply,
        ← OrderedConfigurationSpace.diagSMul_reindex, mk_diagSMul]
  left_inv c := by
    induction c using OrbitConfigurationSpace.inductionOn with | h p => ?_
    simp
  right_inv d := by
    induction d using OrbitConfigurationSpace.inductionOn with | h q => ?_
    rw [OrbitConfigurationSpace.lift_mk, OrbitConfigurationSpace.lift_mk]; congr 1; ext i'; simp
  continuous_toFun := continuous_iff_comp_mk.mpr
    (continuous_mk.comp
      (OrderedConfigurationSpace.reindexHomeomorph (X := X) e).continuous)
  continuous_invFun := continuous_iff_comp_mk.mpr
    (continuous_mk.comp
      (OrderedConfigurationSpace.reindexHomeomorph (X := X) e.symm).continuous)

@[simp, grind =] theorem reindexHomeomorph_mk (e : I' ≃ I) (p : OrderedConfigurationSpace X I) :
    reindexHomeomorph (G := G) e (mk p) = mk (p.reindex e) := by
  change mk (OrderedConfigurationSpace.reindexHomeomorph (X := X) e p) =
    mk (p.reindex e)
  rw [reindexHomeomorph_apply]
@[simp] theorem reindexHomeomorph_symm (e : I' ≃ I) :
    (reindexHomeomorph (G := G) (X := X) e).symm = reindexHomeomorph e.symm := rfl
end Reindex
end Topological
end OrbitConfigurationSpace

/-! ### Admissible product configurations and product orbit homeomorphisms -/

section AdmissibleProduct
open OrderedConfigurationSpace (isOpen_setOf_injective)

/-- Subset of `OrderedConfigurationSpace (X × Y) I` of configurations with injective factor
projections. -/
@[expose] def admissibleConfigSet (X : Type u) (Y : Type v) (I : Type w) :
    Set (OrderedConfigurationSpace (X × Y) I) :=
  {p : OrderedConfigurationSpace (X × Y) I |
    Function.Injective (Prod.fst ∘ ⇑p) ∧ Function.Injective (Prod.snd ∘ ⇑p)}

lemma admissibleConfigSet_def (X : Type u) (Y : Type v) (I : Type w) :
    admissibleConfigSet X Y I = {p : OrderedConfigurationSpace (X × Y) I |
      Function.Injective (Prod.fst ∘ ⇑p) ∧ Function.Injective (Prod.snd ∘ ⇑p)} := rfl
@[simp, grind =] lemma mem_admissibleConfigSet_iff {X : Type u} {Y : Type v} {I : Type w}
    {p : OrderedConfigurationSpace (X × Y) I} : p ∈ admissibleConfigSet X Y I ↔
      Function.Injective (Prod.fst ∘ ⇑p) ∧ Function.Injective (Prod.snd ∘ ⇑p) := Iff.rfl

/-- Over Hausdorff `X` and `Y` and finite `I`, `admissibleConfigSet X Y I` is open. -/
theorem isOpen_admissibleConfigSet {X : Type u} {Y : Type v} {I : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y] [Finite I] :
    IsOpen (admissibleConfigSet X Y I) :=
  (isOpen_setOf_injective.preimage <|
    continuous_pi fun i ↦ continuous_fst.comp
      (OrderedConfigurationSpace.continuous_eval i)).inter
  (isOpen_setOf_injective.preimage <|
    continuous_pi fun i ↦ continuous_snd.comp
      (OrderedConfigurationSpace.continuous_eval i))

/-- The *admissible configuration space* $\mathcal{C}_I^\sharp(X \times Y)$ of ordered
configurations in `X × Y` whose projections to `X` and `Y` are both injective. -/
@[expose] def AdmissibleConfigurationSpace (X : Type u) (Y : Type v) (I : Type w) :
    Type (max u v w) :=
  {p : OrderedConfigurationSpace (X × Y) I //
    Function.Injective (Prod.fst ∘ ⇑p) ∧ Function.Injective (Prod.snd ∘ ⇑p)}

namespace AdmissibleConfigurationSpace
section SetTheoretic
variable {G H : Type*} {X : Type u} {Y : Type v} {I : Type w} {I' : Type*}

/-- Subtype coercion to `OrderedConfigurationSpace (X × Y) I`. -/
instance instCoeOrderedConfigurationSpace :
    CoeOut (AdmissibleConfigurationSpace X Y I) (OrderedConfigurationSpace (X × Y) I) :=
  ⟨Subtype.val⟩

/-- Function-like coercion evaluating `p : AdmissibleConfigurationSpace X Y I` at `i : I`. -/
instance instFunLike : FunLike (AdmissibleConfigurationSpace X Y I) I (X × Y) :=
  ⟨fun p ↦ ⇑p.val,
   fun _ _ h ↦ Subtype.ext (OrderedConfigurationSpace.ext (congrFun h))⟩

@[ext] theorem ext {p q : AdmissibleConfigurationSpace X Y I} (h : ∀ i : I, p i = q i) : p = q :=
  DFunLike.ext p q h
@[simp, grind =] lemma val_apply (p : AdmissibleConfigurationSpace X Y I) (i : I) :
    p.val i = p i := rfl

/-- Injectivity of `i ↦ (p i).1`. -/
theorem fst_injective (p : AdmissibleConfigurationSpace X Y I) :
    Function.Injective (fun i : I ↦ (p i).1) := p.property.1

/-- Injectivity of `i ↦ (p i).2`. -/
theorem snd_injective (p : AdmissibleConfigurationSpace X Y I) :
    Function.Injective (fun i : I ↦ (p i).2) := p.property.2

/-- First factor ordered configuration in `OrderedConfigurationSpace X I`. -/
@[expose] def fstConfig (p : AdmissibleConfigurationSpace X Y I) :
    OrderedConfigurationSpace X I :=
  ⟨fun i ↦ (p i).1, p.fst_injective⟩

/-- Second factor ordered configuration in `OrderedConfigurationSpace Y I`. -/
@[expose] def sndConfig (p : AdmissibleConfigurationSpace X Y I) :
    OrderedConfigurationSpace Y I :=
  ⟨fun i ↦ (p i).2, p.snd_injective⟩

@[simp, grind =] lemma fstConfig_apply (p : AdmissibleConfigurationSpace X Y I) (i : I) :
    p.fstConfig i = (p i).1 := rfl
@[simp, grind =] lemma sndConfig_apply (p : AdmissibleConfigurationSpace X Y I) (i : I) :
    p.sndConfig i = (p i).2 := rfl

/-- Construct an admissible configuration in `X × Y` from ordered configurations in `X` and `Y`. -/
@[expose] def ofProd (px : OrderedConfigurationSpace X I) (py : OrderedConfigurationSpace Y I) :
    AdmissibleConfigurationSpace X Y I :=
  ⟨⟨fun i ↦ (px i, py i), fun _ _ h ↦ px.injective (congrArg Prod.fst h)⟩,
    px.injective, py.injective⟩

@[simp, grind =] lemma ofProd_apply (px : OrderedConfigurationSpace X I)
    (py : OrderedConfigurationSpace Y I) (i : I) : ofProd px py i = (px i, py i) := rfl
@[simp, grind =] lemma fstConfig_ofProd (px : OrderedConfigurationSpace X I)
    (py : OrderedConfigurationSpace Y I) : (ofProd px py).fstConfig = px := by ext; rfl
@[simp, grind =] lemma sndConfig_ofProd (px : OrderedConfigurationSpace X I)
    (py : OrderedConfigurationSpace Y I) : (ofProd px py).sndConfig = py := by ext; rfl
@[simp, grind =] lemma ofProd_fstConfig_sndConfig (p : AdmissibleConfigurationSpace X Y I) :
    ofProd p.fstConfig p.sndConfig = p := by apply ext; intro _; exact Prod.ext rfl rfl

/-- Contravariant reindexing of an admissible configuration along `e : I' ≃ I`. -/
@[expose] def reindex (e : I' ≃ I) (p : AdmissibleConfigurationSpace X Y I) :
    AdmissibleConfigurationSpace X Y I' :=
  ⟨p.val.reindex e,
    fun _ _ h ↦ e.injective (p.property.1 (by simpa [Function.comp_apply] using h)),
    fun _ _ h ↦ e.injective (p.property.2 (by simpa [Function.comp_apply] using h))⟩

@[simp, grind =] lemma reindex_apply (e : I' ≃ I) (p : AdmissibleConfigurationSpace X Y I)
    (i' : I') : p.reindex e i' = p (e i') := p.val.reindex_apply e i'
@[simp, grind =] theorem reindex_refl (p : AdmissibleConfigurationSpace X Y I) :
    p.reindex (Equiv.refl I) = p := by apply ext; intro _; simp
theorem reindex_trans {I₁ I₂ I₃ : Type*} (e₁ : I₁ ≃ I₂) (e₂ : I₂ ≃ I₃)
    (p : AdmissibleConfigurationSpace X Y I₃) :
    p.reindex (e₁.trans e₂) = (p.reindex e₂).reindex e₁ := by apply ext; intro _; simp
@[simp, grind =] theorem fstConfig_reindex (e : I' ≃ I) (p : AdmissibleConfigurationSpace X Y I) :
    (p.reindex e).fstConfig = p.fstConfig.reindex e := by ext; simp
@[simp, grind =] theorem sndConfig_reindex (e : I' ≃ I) (p : AdmissibleConfigurationSpace X Y I) :
    (p.reindex e).sndConfig = p.sndConfig.reindex e := by ext; simp

/-- Factorwise diagonal action of `gh : G × H` on `AdmissibleConfigurationSpace X Y I`. -/
@[expose] def prodSMul [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) : AdmissibleConfigurationSpace X Y I :=
  ofProd (OrderedConfigurationSpace.diagSMul gh.1 p.fstConfig)
    (OrderedConfigurationSpace.diagSMul gh.2 p.sndConfig)

lemma prodSMul_def [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    p.prodSMul gh = ofProd (OrderedConfigurationSpace.diagSMul gh.1 p.fstConfig)
      (OrderedConfigurationSpace.diagSMul gh.2 p.sndConfig) := rfl
@[simp, grind =] lemma prodSMul_apply [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) (i : I) :
    p.prodSMul gh i = (gh.1 • (p i).1, gh.2 • (p i).2) := rfl
@[simp, grind =] lemma fstConfig_prodSMul [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    (p.prodSMul gh).fstConfig = OrderedConfigurationSpace.diagSMul gh.1 p.fstConfig := rfl
@[simp, grind =] lemma sndConfig_prodSMul [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    (p.prodSMul gh).sndConfig = OrderedConfigurationSpace.diagSMul gh.2 p.sndConfig := rfl
@[simp, grind =] theorem prodSMul_one [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (p : AdmissibleConfigurationSpace X Y I) : p.prodSMul (1 : G × H) = p := by
  apply ext; intro _; simp
theorem prodSMul_mul [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh₁ gh₂ : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    p.prodSMul (gh₁ * gh₂) = (p.prodSMul gh₂).prodSMul gh₁ := by
  apply ext; intro _; simp [mul_smul]

/-- Explicit left `MulAction (G × H) (AdmissibleConfigurationSpace X Y I)`. -/
@[expose, instance_reducible] def prodMulAction (G H : Type*) (X : Type u) (Y : Type v)
    (I : Type w) [Group G] [Group H] [MulAction G X] [MulAction H Y] :
    MulAction (G × H) (AdmissibleConfigurationSpace X Y I) where
  smul gh p := p.prodSMul gh
  one_smul := prodSMul_one
  mul_smul := prodSMul_mul

lemma prodMulAction_smul_def [Group G] [Group H] [MulAction G X] [MulAction H Y]
    (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    @SMul.smul (G × H) (AdmissibleConfigurationSpace X Y I)
      (prodMulAction G H X Y I).toSMul gh p = p.prodSMul gh := rfl
end SetTheoretic

section Topological
variable {X : Type u} {Y : Type v} {I : Type w} [TopologicalSpace X] [TopologicalSpace Y]

/-- Subspace topology on `AdmissibleConfigurationSpace X Y I`. -/
instance instTopologicalSpace :
    TopologicalSpace (AdmissibleConfigurationSpace X Y I) :=
  inferInstanceAs (TopologicalSpace {p : OrderedConfigurationSpace (X × Y) I //
    Function.Injective (Prod.fst ∘ ⇑p) ∧ Function.Injective (Prod.snd ∘ ⇑p)})

/-- Inclusion `AdmissibleConfigurationSpace X Y I → OrderedConfigurationSpace (X × Y) I` is an
embedding. -/
theorem isEmbedding_val : IsEmbedding (Subtype.val : AdmissibleConfigurationSpace X Y I →
    OrderedConfigurationSpace (X × Y) I) := IsEmbedding.subtypeVal

/-- Over Hausdorff `X`, `Y` and finite `I`, the inclusion is an open embedding. -/
theorem isOpenEmbedding_val [T2Space X] [T2Space Y] [Finite I] :
    IsOpenEmbedding (Subtype.val : AdmissibleConfigurationSpace X Y I →
      OrderedConfigurationSpace (X × Y) I) := isOpen_admissibleConfigSet.isOpenEmbedding_subtypeVal

/-- `AdmissibleConfigurationSpace X Y I` inherits `T2Space` from `X` and `Y`. -/
instance instT2Space [T2Space X] [T2Space Y] : T2Space (AdmissibleConfigurationSpace X Y I) :=
  isEmbedding_val.t2Space

@[continuity, fun_prop] theorem continuous_eval (i : I) :
    Continuous (fun p : AdmissibleConfigurationSpace X Y I ↦ p i) :=
  (OrderedConfigurationSpace.continuous_eval i).comp continuous_subtypeVal
@[continuity, fun_prop] theorem continuous_fstConfig :
    Continuous (fstConfig : AdmissibleConfigurationSpace X Y I → OrderedConfigurationSpace X I) :=
  OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
    continuous_fst.comp (continuous_eval i)
@[continuity, fun_prop] theorem continuous_sndConfig :
    Continuous (sndConfig : AdmissibleConfigurationSpace X Y I → OrderedConfigurationSpace Y I) :=
  OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
    continuous_snd.comp (continuous_eval i)
end Topological
end AdmissibleConfigurationSpace

section ProdHomeomorph
open OrderedConfigurationSpace (continuous_eval continuous_iff)

/-- Canonical homeomorphism `AdmissibleConfigurationSpace X Y I ≃ₜ
OrderedConfigurationSpace X I × OrderedConfigurationSpace Y I`. -/
@[expose] def admissibleProdHomeomorph (X : Type u) (Y : Type v) (I : Type w)
    [TopologicalSpace X] [TopologicalSpace Y] : AdmissibleConfigurationSpace X Y I ≃ₜ
      OrderedConfigurationSpace X I × OrderedConfigurationSpace Y I where
  toFun p := (p.fstConfig, p.sndConfig)
  invFun q := AdmissibleConfigurationSpace.ofProd q.1 q.2
  left_inv := AdmissibleConfigurationSpace.ofProd_fstConfig_sndConfig
  right_inv q := Prod.ext (AdmissibleConfigurationSpace.fstConfig_ofProd q.1 q.2)
    (AdmissibleConfigurationSpace.sndConfig_ofProd q.1 q.2)
  continuous_toFun := AdmissibleConfigurationSpace.continuous_fstConfig.prodMk
    AdmissibleConfigurationSpace.continuous_sndConfig
  continuous_invFun := Continuous.subtype_mk (continuous_iff.mpr fun i ↦
    ((continuous_eval i).comp continuous_fst).prodMk ((continuous_eval i).comp continuous_snd)) _
end ProdHomeomorph

@[simp, grind =] lemma admissibleProdHomeomorph_apply {X : Type u} {Y : Type v} {I : Type w}
    [TopologicalSpace X] [TopologicalSpace Y] (p : AdmissibleConfigurationSpace X Y I) :
    admissibleProdHomeomorph X Y I p = (p.fstConfig, p.sndConfig) := rfl
@[simp, grind =] lemma admissibleProdHomeomorph_symm_apply {X : Type u} {Y : Type v} {I : Type w}
    [TopologicalSpace X] [TopologicalSpace Y]
    (q : OrderedConfigurationSpace X I × OrderedConfigurationSpace Y I) :
    (admissibleProdHomeomorph X Y I).symm q = AdmissibleConfigurationSpace.ofProd q.1 q.2 := rfl
@[simp, grind =] theorem admissibleProdHomeomorph_prodSMul {G H : Type*} {X : Type u} {Y : Type v}
    {I : Type w} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    admissibleProdHomeomorph X Y I (p.prodSMul gh) =
      (OrderedConfigurationSpace.diagSMul gh.1 p.fstConfig,
        OrderedConfigurationSpace.diagSMul gh.2 p.sndConfig) := rfl

/-- Orbit equivalence relation on `AdmissibleConfigurationSpace X Y I` under `G × H`. -/
@[expose, instance_reducible] def admissibleOrbitRel (G H : Type*) (X : Type u) (Y : Type v)
    (I : Type w) [Group G] [Group H] [MulAction G X] [MulAction H Y] :
    Setoid (AdmissibleConfigurationSpace X Y I) :=
  let _ : MulAction (G × H) (AdmissibleConfigurationSpace X Y I) :=
    AdmissibleConfigurationSpace.prodMulAction G H X Y I
  MulAction.orbitRel (G × H) (AdmissibleConfigurationSpace X Y I)

/-- The *admissible orbit configuration space* $\mathcal{C}_I^\sharp(X \times Y) / (G \times H)$. -/
@[expose] def AdmissibleOrbitConfigurationSpace (G H : Type*) (X : Type u) (Y : Type v)
    (I : Type w) [Group G] [Group H] [MulAction G X] [MulAction H Y] : Type (max u v w) :=
  Quotient (admissibleOrbitRel G H X Y I)

namespace AdmissibleOrbitConfigurationSpace
section SetTheoretic
variable {G H : Type*} [Group G] [Group H] {X : Type u} {Y : Type v} {I : Type w}
  [MulAction G X] [MulAction H Y]

/-- Canonical orbit projection onto `AdmissibleOrbitConfigurationSpace G H X Y I`. -/
@[expose] def mk (p : AdmissibleConfigurationSpace X Y I) :
    AdmissibleOrbitConfigurationSpace G H X Y I :=
  Quotient.mk (admissibleOrbitRel G H X Y I) p

lemma mk_def (p : AdmissibleConfigurationSpace X Y I) :
    mk (G := G) (H := H) p = Quotient.mk (admissibleOrbitRel G H X Y I) p := rfl

/-- Surjectivity of `AdmissibleOrbitConfigurationSpace.mk`. -/
theorem mk_surjective :
    Function.Surjective (mk (G := G) (H := H) (X := X) (Y := Y) (I := I)) := Quotient.mk_surjective

/-- Quotient induction principle for `AdmissibleOrbitConfigurationSpace G H X Y I`. -/
@[elab_as_elim] protected theorem inductionOn
    {motive : AdmissibleOrbitConfigurationSpace G H X Y I → Prop}
    (c : AdmissibleOrbitConfigurationSpace G H X Y I)
    (h : ∀ p : AdmissibleConfigurationSpace X Y I, motive (mk p)) : motive c :=
  Quotient.inductionOn c h

/-- Universal descent of a `prodSMul`-invariant function out of `AdmissibleConfigurationSpace`. -/
@[expose] protected def lift {α : Sort*} (f : AdmissibleConfigurationSpace X Y I → α)
    (h : ∀ (gh : G × H) (p : AdmissibleConfigurationSpace X Y I), f (p.prodSMul gh) = f p) :
    AdmissibleOrbitConfigurationSpace G H X Y I → α :=
  let _ : MulAction (G × H) (AdmissibleConfigurationSpace X Y I) :=
    AdmissibleConfigurationSpace.prodMulAction G H X Y I
  Quotient.lift f fun _ q hpq ↦ by
    obtain ⟨gh, rfl⟩ := MulAction.mem_orbit_iff.mp (MulAction.orbitRel_apply.mp hpq); exact h gh q

@[simp, grind =] protected theorem lift_mk {α : Sort*} (f : AdmissibleConfigurationSpace X Y I → α)
    (h : ∀ (gh : G × H) (p : AdmissibleConfigurationSpace X Y I), f (p.prodSMul gh) = f p)
    (p : AdmissibleConfigurationSpace X Y I) :
    AdmissibleOrbitConfigurationSpace.lift f h (mk p) = f p := rfl

/-- Orbit equality criterion for `AdmissibleOrbitConfigurationSpace.mk`. -/
theorem mk_eq_mk_iff {p q : AdmissibleConfigurationSpace X Y I} :
    mk (G := G) (H := H) p = mk (G := G) (H := H) q ↔ ∃ gh : G × H, q.prodSMul gh = p := by
  let _ : MulAction (G × H) (AdmissibleConfigurationSpace X Y I) :=
    AdmissibleConfigurationSpace.prodMulAction G H X Y I
  unfold mk AdmissibleOrbitConfigurationSpace admissibleOrbitRel
  rw [Quotient.eq, MulAction.orbitRel_apply, MulAction.mem_orbit_iff]; rfl

@[simp, grind =] theorem mk_prodSMul (gh : G × H) (p : AdmissibleConfigurationSpace X Y I) :
    mk (G := G) (H := H) (p.prodSMul gh) = mk (G := G) (H := H) p := mk_eq_mk_iff.mpr ⟨gh, rfl⟩
end SetTheoretic

section Topological
variable {G H : Type*} [Group G] [Group H]
  {X : Type u} [TopologicalSpace X] [MulAction G X]
  {Y : Type v} [TopologicalSpace Y] [MulAction H Y] {I : Type w}

/-- Quotient topology on `AdmissibleOrbitConfigurationSpace G H X Y I`. -/
instance instTopologicalSpace :
    TopologicalSpace (AdmissibleOrbitConfigurationSpace G H X Y I) :=
  inferInstanceAs (TopologicalSpace (Quotient (admissibleOrbitRel G H X Y I)))

@[continuity, fun_prop] theorem continuous_mk :
    Continuous (mk (G := G) (H := H) (X := X) (Y := Y) (I := I)) := continuous_quotient_mk'

/-- `AdmissibleOrbitConfigurationSpace.mk` is a topological quotient map. -/
theorem isQuotientMap_mk : IsQuotientMap (mk (G := G) (H := H) (X := X) (Y := Y) (I := I)) :=
  isQuotientMap_quot_mk

/-- Universal continuity characterization out of `AdmissibleOrbitConfigurationSpace G H X Y I`. -/
theorem continuous_iff_comp_mk {Z : Type*} [TopologicalSpace Z]
    {f : AdmissibleOrbitConfigurationSpace G H X Y I → Z} : Continuous f ↔ Continuous (f ∘ mk) :=
  isQuotientMap_mk.continuous_iff

/-- Under `[ContinuousConstSMul G X]` and `[ContinuousConstSMul H Y]`, `mk` is an open quotient
map. -/
theorem isOpenQuotientMap_mk [ContinuousConstSMul G X] [ContinuousConstSMul H Y] :
    IsOpenQuotientMap (mk (G := G) (H := H) (X := X) (Y := Y) (I := I)) := by
  let _ : MulAction (G × H) (AdmissibleConfigurationSpace X Y I) :=
    AdmissibleConfigurationSpace.prodMulAction G H X Y I
  have _ : ContinuousConstSMul (G × H) (AdmissibleConfigurationSpace X Y I) :=
    ⟨fun gh ↦ Continuous.subtype_mk
      (OrderedConfigurationSpace.continuous_iff.mpr fun i ↦
        ((continuous_const_smul gh.1).comp
          (continuous_fst.comp (AdmissibleConfigurationSpace.continuous_eval i))).prodMk
        ((continuous_const_smul gh.2).comp
          (continuous_snd.comp (AdmissibleConfigurationSpace.continuous_eval i)))) _⟩
  exact MulAction.isOpenQuotientMap_quotientMk
end Topological
end AdmissibleOrbitConfigurationSpace

/-- Canonical homeomorphism `AdmissibleOrbitConfigurationSpace G H X Y I ≃ₜ
OrbitConfigurationSpace G X I × OrbitConfigurationSpace H Y I`. -/
@[expose] def admissibleOrbitProdHomeomorph (G H : Type*) (X : Type u) (Y : Type v) (I : Type w)
    [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] [ContinuousConstSMul G X] [ContinuousConstSMul H Y] :
    AdmissibleOrbitConfigurationSpace G H X Y I ≃ₜ
      OrbitConfigurationSpace G X I × OrbitConfigurationSpace H Y I where
  toFun := AdmissibleOrbitConfigurationSpace.lift
    (fun p ↦ (OrbitConfigurationSpace.mk p.fstConfig, OrbitConfigurationSpace.mk p.sndConfig))
    fun gh p ↦ Prod.ext (OrbitConfigurationSpace.mk_diagSMul gh.1 p.fstConfig)
      (OrbitConfigurationSpace.mk_diagSMul gh.2 p.sndConfig)
  invFun c := OrbitConfigurationSpace.lift
    (fun px ↦ OrbitConfigurationSpace.lift
      (fun py ↦ AdmissibleOrbitConfigurationSpace.mk (AdmissibleConfigurationSpace.ofProd px py))
      (fun h py ↦ by
        have heq : AdmissibleConfigurationSpace.ofProd px
              (OrderedConfigurationSpace.diagSMul h py) =
            (AdmissibleConfigurationSpace.ofProd px py).prodSMul ((1 : G), h) := by
          apply AdmissibleConfigurationSpace.ext; intro _; simp
        rw [heq, AdmissibleOrbitConfigurationSpace.mk_prodSMul]) c.2)
    (fun g px ↦ by
      induction c.2 using OrbitConfigurationSpace.inductionOn with | h py => ?_
      rw [OrbitConfigurationSpace.lift_mk, OrbitConfigurationSpace.lift_mk]
      have heq : AdmissibleConfigurationSpace.ofProd
            (OrderedConfigurationSpace.diagSMul g px) py =
          (AdmissibleConfigurationSpace.ofProd px py).prodSMul (g, (1 : H)) := by
        apply AdmissibleConfigurationSpace.ext; intro _; simp
      rw [heq, AdmissibleOrbitConfigurationSpace.mk_prodSMul]) c.1
  left_inv c := by
    induction c using AdmissibleOrbitConfigurationSpace.inductionOn with | h p => ?_
    change AdmissibleOrbitConfigurationSpace.mk
      (AdmissibleConfigurationSpace.ofProd p.fstConfig p.sndConfig) = _
    rw [AdmissibleConfigurationSpace.ofProd_fstConfig_sndConfig]
  right_inv := fun ⟨cx, cy⟩ ↦ by
    induction cx using OrbitConfigurationSpace.inductionOn with | h px => ?_
    induction cy using OrbitConfigurationSpace.inductionOn with | h py => ?_
    exact Prod.ext
      (congrArg OrbitConfigurationSpace.mk (AdmissibleConfigurationSpace.fstConfig_ofProd px py))
      (congrArg OrbitConfigurationSpace.mk (AdmissibleConfigurationSpace.sndConfig_ofProd px py))
  continuous_toFun := AdmissibleOrbitConfigurationSpace.continuous_iff_comp_mk.mpr
    ((OrbitConfigurationSpace.continuous_mk.comp
        AdmissibleConfigurationSpace.continuous_fstConfig).prodMk
      (OrbitConfigurationSpace.continuous_mk.comp
        AdmissibleConfigurationSpace.continuous_sndConfig))
  continuous_invFun := by
    have hq : IsOpenQuotientMap
        (Prod.map (OrbitConfigurationSpace.mk (G := G) (X := X) (I := I))
          (OrbitConfigurationSpace.mk (G := H) (X := Y) (I := I))) :=
      OrbitConfigurationSpace.isOpenQuotientMap_mk.prodMap
        OrbitConfigurationSpace.isOpenQuotientMap_mk
    rw [← hq.continuous_comp_iff]
    exact AdmissibleOrbitConfigurationSpace.continuous_mk.comp
      (admissibleProdHomeomorph X Y I).symm.continuous

@[simp, grind =] lemma admissibleOrbitProdHomeomorph_mk {G H : Type*} {X : Type u} {Y : Type v}
    {I : Type w} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] [ContinuousConstSMul G X] [ContinuousConstSMul H Y]
    (p : AdmissibleConfigurationSpace X Y I) :
    admissibleOrbitProdHomeomorph G H X Y I (AdmissibleOrbitConfigurationSpace.mk p) =
      (OrbitConfigurationSpace.mk p.fstConfig, OrbitConfigurationSpace.mk p.sndConfig) := rfl
@[simp, grind =] lemma admissibleOrbitProdHomeomorph_symm_mk {G H : Type*} {X : Type u} {Y : Type v}
    {I : Type w} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace Y]
    [MulAction G X] [MulAction H Y] [ContinuousConstSMul G X] [ContinuousConstSMul H Y]
    (px : OrderedConfigurationSpace X I) (py : OrderedConfigurationSpace Y I) :
    (admissibleOrbitProdHomeomorph G H X Y I).symm
      (OrbitConfigurationSpace.mk px, OrbitConfigurationSpace.mk py) =
      AdmissibleOrbitConfigurationSpace.mk (AdmissibleConfigurationSpace.ofProd px py) := rfl
end AdmissibleProduct

/-! ### Standard `Fin 4` permutations, Buyalo positive cross-ratios, and Ptolemaean structures -/

section FinFourPermutations

/-- Klein double transposition `(0 1)(2 3)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap0123 : Equiv.Perm (Fin 4) := Equiv.swap 0 1 * Equiv.swap 2 3
/-- Klein double transposition `(0 2)(1 3)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap0213 : Equiv.Perm (Fin 4) := Equiv.swap 0 2 * Equiv.swap 1 3
/-- Klein double transposition `(0 3)(1 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap0312 : Equiv.Perm (Fin 4) := Equiv.swap 0 3 * Equiv.swap 1 2
/-- Transposition `(2 3)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap23 : Equiv.Perm (Fin 4) := Equiv.swap 2 3
/-- Transposition `(1 2)` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permSwap12 : Equiv.Perm (Fin 4) := Equiv.swap 1 2
/-- Three-cycle `![0, 2, 3, 1]` (`1 ↦ 2 ↦ 3 ↦ 1`) fixing `0` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permCycle123 : Equiv.Perm (Fin 4) := Equiv.swap 1 3 * Equiv.swap 1 2
/-- Three-cycle `![0, 3, 1, 2]` (`1 ↦ 3 ↦ 2 ↦ 1`) fixing `0` in `Equiv.Perm (Fin 4)`. -/
@[expose] def permCycle132 : Equiv.Perm (Fin 4) := Equiv.swap 1 2 * Equiv.swap 1 3

lemma permSwap0123_def : permSwap0123 = Equiv.swap 0 1 * Equiv.swap 2 3 := rfl
lemma permSwap0213_def : permSwap0213 = Equiv.swap 0 2 * Equiv.swap 1 3 := rfl
lemma permSwap0312_def : permSwap0312 = Equiv.swap 0 3 * Equiv.swap 1 2 := rfl
lemma permSwap23_def : permSwap23 = Equiv.swap 2 3 := rfl
lemma permSwap12_def : permSwap12 = Equiv.swap 1 2 := rfl
lemma permCycle123_def : permCycle123 = Equiv.swap 1 3 * Equiv.swap 1 2 := rfl
lemma permCycle132_def : permCycle132 = Equiv.swap 1 2 * Equiv.swap 1 3 := rfl

@[simp, grind =] lemma permSwap0123_zero : permSwap0123 0 = 1 := by decide
@[simp, grind =] lemma permSwap0123_one : permSwap0123 1 = 0 := by decide
@[simp, grind =] lemma permSwap0123_two : permSwap0123 2 = 3 := by decide
@[simp, grind =] lemma permSwap0123_three : permSwap0123 3 = 2 := by decide
@[simp, grind =] lemma permSwap0213_zero : permSwap0213 0 = 2 := by decide
@[simp, grind =] lemma permSwap0213_one : permSwap0213 1 = 3 := by decide
@[simp, grind =] lemma permSwap0213_two : permSwap0213 2 = 0 := by decide
@[simp, grind =] lemma permSwap0213_three : permSwap0213 3 = 1 := by decide
@[simp, grind =] lemma permSwap0312_zero : permSwap0312 0 = 3 := by decide
@[simp, grind =] lemma permSwap0312_one : permSwap0312 1 = 2 := by decide
@[simp, grind =] lemma permSwap0312_two : permSwap0312 2 = 1 := by decide
@[simp, grind =] lemma permSwap0312_three : permSwap0312 3 = 0 := by decide
@[simp, grind =] lemma permSwap23_zero : permSwap23 0 = 0 := by decide
@[simp, grind =] lemma permSwap23_one : permSwap23 1 = 1 := by decide
@[simp, grind =] lemma permSwap23_two : permSwap23 2 = 3 := by decide
@[simp, grind =] lemma permSwap23_three : permSwap23 3 = 2 := by decide
@[simp, grind =] lemma permSwap12_zero : permSwap12 0 = 0 := by decide
@[simp, grind =] lemma permSwap12_one : permSwap12 1 = 2 := by decide
@[simp, grind =] lemma permSwap12_two : permSwap12 2 = 1 := by decide
@[simp, grind =] lemma permSwap12_three : permSwap12 3 = 3 := by decide
@[simp, grind =] lemma permCycle123_zero : permCycle123 0 = 0 := by decide
@[simp, grind =] lemma permCycle123_one : permCycle123 1 = 2 := by decide
@[simp, grind =] lemma permCycle123_two : permCycle123 2 = 3 := by decide
@[simp, grind =] lemma permCycle123_three : permCycle123 3 = 1 := by decide
@[simp, grind =] lemma permCycle132_zero : permCycle132 0 = 0 := by decide
@[simp, grind =] lemma permCycle132_one : permCycle132 1 = 3 := by decide
@[simp, grind =] lemma permCycle132_two : permCycle132 2 = 1 := by decide
@[simp, grind =] lemma permCycle132_three : permCycle132 3 = 2 := by decide
end FinFourPermutations

section PositiveCrossRatio
open OrderedConfigurationSpace (reindex_trans)
variable {S : Type*}

/-- Buyalo's axioms for a *positive cross-ratio* `X : OrderedConfigurationSpace S (Fin 4) → ℝ`:
strict positivity, Klein four-group invariance, `(2 3)`-inversion, and the three-cycle cocycle
identity `X(p₀, p₁, p₂, p₃) * X(p₀, p₃, p₁, p₂) * X(p₀, p₂, p₃, p₁) = 1`. -/
structure IsPositiveCrossRatio (X : OrderedConfigurationSpace S (Fin 4) → ℝ) : Prop where
  /-- Strict positivity `0 < X p` on every ordered quadruple. -/
  pos : ∀ p, 0 < X p
  /-- Invariance under `(0 1)(2 3)`. -/
  map_permSwap0123 : ∀ p, X (p.reindex permSwap0123) = X p
  /-- Invariance under `(0 2)(1 3)`. -/
  map_permSwap0213 : ∀ p, X (p.reindex permSwap0213) = X p
  /-- Invariance under `(0 3)(1 2)`. -/
  map_permSwap0312 : ∀ p, X (p.reindex permSwap0312) = X p
  /-- Multiplicative inversion under swapping indices `2` and `3`. -/
  mul_permSwap23 : ∀ p, X p * X (p.reindex permSwap23) = 1
  /-- Three-cycle multiplicative cocycle identity fixing index `0`. -/
  mul_three_cycle : ∀ p, X p * X (p.reindex permCycle132) * X (p.reindex permCycle123) = 1

/-- Explicit iff characterization of `PaperLib.Topology.IsPositiveCrossRatio`. -/
theorem isPositiveCrossRatio_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ} :
    IsPositiveCrossRatio X ↔
      (∀ p, 0 < X p) ∧ (∀ p, X (p.reindex permSwap0123) = X p) ∧
      (∀ p, X (p.reindex permSwap0213) = X p) ∧ (∀ p, X (p.reindex permSwap0312) = X p) ∧
      (∀ p, X p * X (p.reindex permSwap23) = 1) ∧
      (∀ p, X p * X (p.reindex permCycle132) * X (p.reindex permCycle123) = 1) :=
  ⟨fun h ↦ ⟨h.pos, h.map_permSwap0123, h.map_permSwap0213, h.map_permSwap0312, h.mul_permSwap23,
      h.mul_three_cycle⟩,
   fun h ↦ ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩⟩

/-- Constructor of `IsPositiveCrossRatio` deriving `map_permSwap0312` from `permSwap0123` and
`permSwap0213`. -/
theorem IsPositiveCrossRatio.mk' {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hpos : ∀ p, 0 < X p) (h0123 : ∀ p, X (p.reindex permSwap0123) = X p)
    (h0213 : ∀ p, X (p.reindex permSwap0213) = X p)
    (h23 : ∀ p, X p * X (p.reindex permSwap23) = 1)
    (hcyc : ∀ p, X p * X (p.reindex permCycle132) * X (p.reindex permCycle123) = 1) :
    IsPositiveCrossRatio X :=
  ⟨hpos, h0123, h0213, fun p ↦ by
    have heq : permSwap0312 = permSwap0123.trans permSwap0213 := by decide
    rw [heq, reindex_trans, h0123, h0213], h23, hcyc⟩

/-- Companion cross-ratio `X₂(p) = X(p₀, p₂, p₁, p₃)` obtained by swapping indices `1` and `2`. -/
@[expose] def crossRatioTwo (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : ℝ := X (p.reindex permSwap12)

lemma crossRatioTwo_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ) :
    crossRatioTwo X = fun p ↦ X (p.reindex permSwap12) := rfl
@[simp, grind =] lemma crossRatioTwo_apply (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : crossRatioTwo X p = X (p.reindex permSwap12) := rfl

/-- Buyalo's *Möbius structure map* `p ↦ (X p, crossRatioTwo X p)` valued in `ℝ × ℝ`. -/
@[expose] def moebiusMap (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : ℝ × ℝ := (X p, crossRatioTwo X p)

lemma moebiusMap_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : moebiusMap X p = (X p, crossRatioTwo X p) := rfl
@[simp, grind =] lemma moebiusMap_fst (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : (moebiusMap X p).1 = X p := rfl
@[simp, grind =] lemma moebiusMap_snd (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : (moebiusMap X p).2 = crossRatioTwo X p := rfl

/-- Klein four-group element sending `0 : Fin 4` to `i`. -/
@[expose] def kleinAlignZero (i : Fin 4) : Equiv.Perm (Fin 4) :=
  if i = 0 then 1 else if i = 1 then permSwap0123 else if i = 2 then permSwap0213 else permSwap0312

/-- Explicit formula selecting for each `σ : Equiv.Perm (Fin 4)` the corresponding value in
`{u, u⁻¹, v, v⁻¹, u / v, v / u}` from `(u, v) = moebiusMap X p`. -/
@[expose] noncomputable def permCrossRatioVal (u v : ℝ) (σ : Equiv.Perm (Fin 4)) : ℝ :=
  let τ := (kleinAlignZero (σ.symm 0)).trans σ
  if τ 1 = 1 then (if τ 2 = 2 then u else u⁻¹)
  else if τ 1 = 2 then (if τ 2 = 1 then v else v⁻¹)
  else (if τ 2 = 1 then v / u else u / v)

lemma permCrossRatioVal_def (u v : ℝ) (σ : Equiv.Perm (Fin 4)) :
    permCrossRatioVal u v σ =
      let τ := (kleinAlignZero (σ.symm 0)).trans σ
      if τ 1 = 1 then (if τ 2 = 2 then u else u⁻¹)
      else if τ 1 = 2 then (if τ 2 = 1 then v else v⁻¹)
      else (if τ 2 = 1 then v / u else u / v) := rfl

/-- The six-element set `{u, u⁻¹, v, v⁻¹, u / v, v / u}` of permuted positive cross-ratio values. -/
@[expose] noncomputable def crossRatioSixSet (u v : ℝ) : Set ℝ := {u, u⁻¹, v, v⁻¹, u / v, v / u}

lemma crossRatioSixSet_def (u v : ℝ) :
    crossRatioSixSet u v = {u, u⁻¹, v, v⁻¹, u / v, v / u} := rfl
@[simp, grind =] lemma mem_crossRatioSixSet_iff {u v w : ℝ} :
    w ∈ crossRatioSixSet u v ↔
      w = u ∨ w = u⁻¹ ∨ w = v ∨ w = v⁻¹ ∨ w = u / v ∨ w = v / u := by simp [crossRatioSixSet]

/-- Every `permCrossRatioVal u v σ` lies in `crossRatioSixSet u v`. -/
theorem permCrossRatioVal_mem_crossRatioSixSet (u v : ℝ) (σ : Equiv.Perm (Fin 4)) :
    permCrossRatioVal u v σ ∈ crossRatioSixSet u v := by
  rw [permCrossRatioVal_def, mem_crossRatioSixSet_iff]; dsimp only; split_ifs <;> simp

namespace IsPositiveCrossRatio

/-- Nonvanishing `X p ≠ 0` of a positive cross-ratio. -/
theorem ne_zero {X : OrderedConfigurationSpace S (Fin 4) → ℝ} (hX : IsPositiveCrossRatio X)
    (p : OrderedConfigurationSpace S (Fin 4)) : X p ≠ 0 := (hX.pos p).ne'

/-- Strict positivity of `crossRatioTwo X p`. -/
theorem crossRatioTwo_pos {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    0 < crossRatioTwo X p := hX.pos (p.reindex permSwap12)

/-- Evaluation under `permSwap23`: `X (p.reindex permSwap23) = (X p)⁻¹`. -/
theorem apply_permSwap23 {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex permSwap23) = (X p)⁻¹ := eq_inv_of_mul_eq_one_right (hX.mul_permSwap23 p)

/-- Evaluation under `permCycle123`: `X (p.reindex permCycle123) = (crossRatioTwo X p)⁻¹`. -/
theorem apply_permCycle123 {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex permCycle123) = (crossRatioTwo X p)⁻¹ := by
  have heq : permCycle123 = permSwap23.trans permSwap12 := by decide
  rw [heq, reindex_trans, hX.apply_permSwap23, crossRatioTwo_apply]

/-- Evaluation under `permCycle132`: `X (p.reindex permCycle132) = crossRatioTwo X p / X p`. -/
theorem apply_permCycle132 {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex permCycle132) = crossRatioTwo X p / X p := by
  have hcyc := hX.mul_three_cycle p; rw [hX.apply_permCycle123] at hcyc
  have hq : crossRatioTwo X p ≠ 0 := (hX.crossRatioTwo_pos p).ne'
  rw [eq_div_iff (hX.ne_zero p), mul_comm]
  exact mul_right_cancel₀ (inv_ne_zero hq) (by rw [hcyc, mul_inv_cancel₀ hq])

/-- Evaluation under `Equiv.swap 1 3`: `X (p.reindex (Equiv.swap 1 3)) = X p / crossRatioTwo X p`.
-/
theorem apply_swap13 {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex (Equiv.swap 1 3)) = X p / crossRatioTwo X p := by
  have heq : Equiv.swap (1 : Fin 4) 3 = permSwap23.trans permCycle132 := by decide
  rw [heq, reindex_trans, hX.apply_permSwap23, hX.apply_permCycle132, inv_div]

private lemma eq_of_fix_zero (τ : Equiv.Perm (Fin 4)) (h0 : τ 0 = 0) :
    τ = 1 ∨ τ = permSwap23 ∨ τ = permSwap12 ∨ τ = permCycle123 ∨
      τ = permCycle132 ∨ τ = Equiv.swap 1 3 := by revert τ; decide

private lemma map_kleinAlignZero {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (i : Fin 4) (q : OrderedConfigurationSpace S (Fin 4)) :
    X (q.reindex (kleinAlignZero i)) = X q := by
  fin_cases i
  · exact congrArg X q.reindex_refl
  · exact hX.map_permSwap0123 q
  · exact hX.map_permSwap0213 q
  · exact hX.map_permSwap0312 q

/-- Exact algebraic determination of all `24` `Equiv.Perm (Fin 4)`-reindexed values of a positive
cross-ratio `X` from `(u, v) = moebiusMap X p`. -/
theorem apply_reindex {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (σ : Equiv.Perm (Fin 4))
    (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex σ) = permCrossRatioVal (X p) (crossRatioTwo X p) σ := by
  have hτ0 : ((kleinAlignZero (σ.symm 0)).trans σ) 0 = 0 := by
    have hk : ∀ j : Fin 4, kleinAlignZero j 0 = j := by decide
    change σ (kleinAlignZero (σ.symm 0) 0) = 0; rw [hk, σ.apply_symm_apply]
  rw [← hX.map_kleinAlignZero (σ.symm 0) (p.reindex σ), ← reindex_trans]
  set τ := (kleinAlignZero (σ.symm 0)).trans σ
  change X (p.reindex τ) = if τ 1 = 1 then (if τ 2 = 2 then X p else (X p)⁻¹)
    else if τ 1 = 2 then (if τ 2 = 1 then crossRatioTwo X p else (crossRatioTwo X p)⁻¹)
    else (if τ 2 = 1 then crossRatioTwo X p / X p else X p / crossRatioTwo X p)
  rcases eq_of_fix_zero τ hτ0 with hτ | hτ | hτ | hτ | hτ | hτ <;> rw [hτ]
  · simp only [Equiv.Perm.one_apply, ↓reduceIte]; exact congrArg X p.reindex_refl
  · simp only [permSwap23_one, permSwap23_two, ↓reduceIte, (by decide : (3 : Fin 4) ≠ 2)]
    exact hX.apply_permSwap23 p
  · simp only [permSwap12_one, permSwap12_two, ↓reduceIte, (by decide : (2 : Fin 4) ≠ 1)]; rfl
  · simp only [permCycle123_one, permCycle123_two, ↓reduceIte,
      (by decide : (2 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 1)]
    exact hX.apply_permCycle123 p
  · simp only [permCycle132_one, permCycle132_two, ↓reduceIte,
      (by decide : (3 : Fin 4) ≠ 1), (by decide : (3 : Fin 4) ≠ 2)]
    exact hX.apply_permCycle132 p
  · have h1 : Equiv.swap (1 : Fin 4) 3 1 = 3 := by decide
    have h2 : Equiv.swap (1 : Fin 4) 3 2 = 2 := by decide
    simp only [h1, h2, ↓reduceIte, (by decide : (3 : Fin 4) ≠ 1),
      (by decide : (3 : Fin 4) ≠ 2), (by decide : (2 : Fin 4) ≠ 1)]
    exact hX.apply_swap13 p

/-- Every `Equiv.Perm (Fin 4)`-reindexed value `X (p.reindex σ)` belongs to
`{u, u⁻¹, v, v⁻¹, u / v, v / u}` where `(u, v) = moebiusMap X p`. -/
theorem apply_reindex_mem_crossRatioSixSet {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (σ : Equiv.Perm (Fin 4))
    (p : OrderedConfigurationSpace S (Fin 4)) :
    X (p.reindex σ) ∈ crossRatioSixSet (X p) (crossRatioTwo X p) := by
  rw [hX.apply_reindex]; exact permCrossRatioVal_mem_crossRatioSixSet _ _ σ

/-- As `σ` ranges over all `24` permutations of `Fin 4`, `X (p.reindex σ)` traces out the exact set
`{u, u⁻¹, v, v⁻¹, u / v, v / u}` where `(u, v) = moebiusMap X p`. -/
theorem range_apply_reindex {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsPositiveCrossRatio X) (p : OrderedConfigurationSpace S (Fin 4)) :
    Set.range (fun σ : Equiv.Perm (Fin 4) ↦ X (p.reindex σ)) =
      crossRatioSixSet (X p) (crossRatioTwo X p) := by
  ext w; rw [Set.mem_range, mem_crossRatioSixSet_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ hσ ▸ mem_crossRatioSixSet_iff.mp
    (hX.apply_reindex_mem_crossRatioSixSet σ p), ?_⟩
  rintro (rfl | rfl | rfl | rfl | rfl | rfl)
  · exact ⟨1, congrArg X p.reindex_refl⟩
  · exact ⟨permSwap23, hX.apply_permSwap23 p⟩
  · exact ⟨permSwap12, rfl⟩
  · exact ⟨permCycle123, hX.apply_permCycle123 p⟩
  · exact ⟨Equiv.swap 1 3, hX.apply_swap13 p⟩
  · exact ⟨permCycle132, hX.apply_permCycle132 p⟩

/-- Real powers `p ↦ (X p) ^ a` (`a : ℝ`) preserve `IsPositiveCrossRatio`. -/
theorem rpow {X : OrderedConfigurationSpace S (Fin 4) → ℝ} (hX : IsPositiveCrossRatio X) (a : ℝ) :
    IsPositiveCrossRatio (fun p ↦ X p ^ a) := by
  refine IsPositiveCrossRatio.mk' (fun p ↦ Real.rpow_pos_of_pos (hX.pos p) a)
    (fun p ↦ congrArg (· ^ a) (hX.map_permSwap0123 p))
    (fun p ↦ congrArg (· ^ a) (hX.map_permSwap0213 p)) (fun p ↦ ?_) (fun p ↦ ?_)
  · rw [← Real.mul_rpow (hX.pos p).le (hX.pos _).le, hX.mul_permSwap23 p, Real.one_rpow]
  · rw [← Real.mul_rpow (hX.pos p).le (hX.pos _).le,
      ← Real.mul_rpow (mul_pos (hX.pos p) (hX.pos _)).le (hX.pos _).le,
      hX.mul_three_cycle p, Real.one_rpow]

/-- Natural-number powers `p ↦ (X p) ^ n` preserve `IsPositiveCrossRatio`. -/
theorem pow {X : OrderedConfigurationSpace S (Fin 4) → ℝ} (hX : IsPositiveCrossRatio X) (n : ℕ) :
    IsPositiveCrossRatio (fun p ↦ X p ^ n) := by
  simpa only [Real.rpow_natCast] using hX.rpow (n : ℝ)
end IsPositiveCrossRatio

/-- A quadruple `p` is *Ptolemaean* for `X` if `|X p - crossRatioTwo X p| ≤ 1` and
`1 ≤ X p + crossRatioTwo X p`. -/
@[expose] def IsPtolemaeanQuadruple (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : Prop :=
  |X p - crossRatioTwo X p| ≤ 1 ∧ 1 ≤ X p + crossRatioTwo X p

lemma isPtolemaeanQuadruple_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) :
    IsPtolemaeanQuadruple X p = (|X p - crossRatioTwo X p| ≤ 1 ∧ 1 ≤ X p + crossRatioTwo X p) := rfl
@[simp, grind =] lemma isPtolemaeanQuadruple_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    {p : OrderedConfigurationSpace S (Fin 4)} :
    IsPtolemaeanQuadruple X p ↔ |X p - crossRatioTwo X p| ≤ 1 ∧ 1 ≤ X p + crossRatioTwo X p :=
  Iff.rfl

/-- A cross-ratio `X` on `S` is *Ptolemaean* if every quadruple satisfies `IsPtolemaeanQuadruple`.
-/
@[expose] def IsPtolemaeanCrossRatio (X : OrderedConfigurationSpace S (Fin 4) → ℝ) : Prop :=
  ∀ p : OrderedConfigurationSpace S (Fin 4), IsPtolemaeanQuadruple X p

lemma isPtolemaeanCrossRatio_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ) :
    IsPtolemaeanCrossRatio X = ∀ p, IsPtolemaeanQuadruple X p := rfl
@[grind =] lemma isPtolemaeanCrossRatio_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ} :
    IsPtolemaeanCrossRatio X ↔ ∀ p, IsPtolemaeanQuadruple X p := Iff.rfl

/-- A subset `C : Set S` is a *Ptolemaean circle* for `X` if every quadruple in `C` satisfies
`|X p - crossRatioTwo X p| = 1 ∨ X p + crossRatioTwo X p = 1`. -/
@[expose] def IsPtolemaeanCircle (X : OrderedConfigurationSpace S (Fin 4) → ℝ) (C : Set S) : Prop :=
  ∀ p : OrderedConfigurationSpace S (Fin 4), (∀ i : Fin 4, p i ∈ C) →
    |X p - crossRatioTwo X p| = 1 ∨ X p + crossRatioTwo X p = 1

lemma isPtolemaeanCircle_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ) (C : Set S) :
    IsPtolemaeanCircle X C = ∀ p : OrderedConfigurationSpace S (Fin 4), (∀ i, p i ∈ C) →
      |X p - crossRatioTwo X p| = 1 ∨ X p + crossRatioTwo X p = 1 := rfl
@[grind =] lemma isPtolemaeanCircle_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    {C : Set S} : IsPtolemaeanCircle X C ↔ ∀ p : OrderedConfigurationSpace S (Fin 4),
      (∀ i, p i ∈ C) → |X p - crossRatioTwo X p| = 1 ∨ X p + crossRatioTwo X p = 1 := Iff.rfl

/-- Subsets of Ptolemaean circles are Ptolemaean circles. -/
theorem IsPtolemaeanCircle.mono {X : OrderedConfigurationSpace S (Fin 4) → ℝ} {C D : Set S}
    (hD : IsPtolemaeanCircle X D) (hCD : C ⊆ D) : IsPtolemaeanCircle X C :=
  fun p hp ↦ hD p fun i ↦ hCD (hp i)

/-- Subgroup of bijections `g : Equiv.Perm S` preserving `X` under `diagSMul`. -/
@[expose] def crossRatioAutSubgroup (X : OrderedConfigurationSpace S (Fin 4) → ℝ) :
    Subgroup (Equiv.Perm S) where
  carrier := {g : Equiv.Perm S |
    ∀ p : OrderedConfigurationSpace S (Fin 4),
      X (OrderedConfigurationSpace.diagSMul g p) = X p}
  one_mem' p := by rw [OrderedConfigurationSpace.diagSMul_one]
  mul_mem' {g₁ g₂} hg₁ hg₂ p := by rw [OrderedConfigurationSpace.diagSMul_mul, hg₁, hg₂]
  inv_mem' {g} hg p := by
    have h := hg (OrderedConfigurationSpace.diagSMul g⁻¹ p)
    rw [OrderedConfigurationSpace.diagSMul_diagSMul_inv] at h; exact h.symm

@[grind =] lemma mem_crossRatioAutSubgroup_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    {g : Equiv.Perm S} : g ∈ crossRatioAutSubgroup X ↔
      ∀ p : OrderedConfigurationSpace S (Fin 4),
        X (OrderedConfigurationSpace.diagSMul g p) = X p := Iff.rfl

/-- `g ∈ crossRatioAutSubgroup X` iff `g` preserves `moebiusMap X`. -/
theorem mem_crossRatioAutSubgroup_iff_moebiusMap {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    {g : Equiv.Perm S} : g ∈ crossRatioAutSubgroup X ↔
      ∀ p : OrderedConfigurationSpace S (Fin 4),
        moebiusMap X (OrderedConfigurationSpace.diagSMul g p) = moebiusMap X p := by
  rw [mem_crossRatioAutSubgroup_iff]
  refine ⟨fun hg p ↦ Prod.ext (hg p) ?_, fun hg p ↦ congrArg Prod.fst (hg p)⟩
  simp only [moebiusMap_snd, crossRatioTwo_apply, ← OrderedConfigurationSpace.diagSMul_reindex,
    hg]
end PositiveCrossRatio

/-! ### Pseudo-semimetrics, semimetrics, kernel cross-ratios, and equivariant transport -/

section SemimetricAndTransport
variable {S T : Type*}

/-- A symmetric nonnegative kernel `ρ : S → S → ℝ` vanishing on the diagonal is a
*pseudo-semimetric*. -/
@[expose] def IsPseudoSemimetric (ρ : S → S → ℝ) : Prop :=
  (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x, ρ x x = 0)

lemma isPseudoSemimetric_def (ρ : S → S → ℝ) :
    IsPseudoSemimetric ρ = ((∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x, ρ x x = 0)) := rfl
@[grind =] lemma isPseudoSemimetric_iff {ρ : S → S → ℝ} :
    IsPseudoSemimetric ρ ↔ (∀ x y, 0 ≤ ρ x y) ∧ (∀ x y, ρ x y = ρ y x) ∧ (∀ x, ρ x x = 0) :=
  Iff.rfl

/-- A *semimetric* `ρ : S → S → ℝ` is a pseudo-semimetric with `ρ x y = 0 → x = y`. -/
@[expose] def IsSemimetric (ρ : S → S → ℝ) : Prop := IsPseudoSemimetric ρ ∧ ∀ x y, ρ x y = 0 → x = y

lemma isSemimetric_def (ρ : S → S → ℝ) :
    IsSemimetric ρ = (IsPseudoSemimetric ρ ∧ ∀ x y, ρ x y = 0 → x = y) := rfl
@[grind =] lemma isSemimetric_iff {ρ : S → S → ℝ} :
    IsSemimetric ρ ↔ IsPseudoSemimetric ρ ∧ ∀ x y, ρ x y = 0 → x = y := Iff.rfl

/-- Off-diagonal strict positivity `0 < ρ x y` for any semimetric `ρ`. -/
theorem IsSemimetric.pos_of_ne {ρ : S → S → ℝ} (hρ : IsSemimetric ρ) {x y : S} (hxy : x ≠ y) :
    0 < ρ x y := lt_of_le_of_ne (hρ.1.1 x y) fun h0 ↦ hxy (hρ.2 x y h0.symm)

/-- Vanishing iff equality for any semimetric `ρ`. -/
theorem IsSemimetric.eq_zero_iff {ρ : S → S → ℝ} (hρ : IsSemimetric ρ) {x y : S} :
    ρ x y = 0 ↔ x = y := ⟨hρ.2 x y, fun h ↦ h ▸ hρ.1.2.2 x⟩

/-- The distance function `dist` of any `MetricSpace` is a semimetric (`IsSemimetric`). -/
theorem isSemimetric_dist [MetricSpace S] : IsSemimetric (dist : S → S → ℝ) :=
  ⟨⟨fun _ _ ↦ dist_nonneg, dist_comm, dist_self⟩, fun _ _ ↦ dist_eq_zero.mp⟩

/-- The *kernel cross-ratio* `(ρ (p 3) (p 1) * ρ (p 2) (p 0)) / (ρ (p 3) (p 0) * ρ (p 2) (p 1))`. -/
@[expose] noncomputable def kernelCrossRatio (ρ : S → S → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : ℝ :=
  (ρ (p 3) (p 1) * ρ (p 2) (p 0)) / (ρ (p 3) (p 0) * ρ (p 2) (p 1))

lemma kernelCrossRatio_def (ρ : S → S → ℝ) :
    kernelCrossRatio ρ = fun p ↦
      (ρ (p 3) (p 1) * ρ (p 2) (p 0)) / (ρ (p 3) (p 0) * ρ (p 2) (p 1)) := rfl
@[simp, grind =] lemma kernelCrossRatio_apply (ρ : S → S → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : kernelCrossRatio ρ p =
      (ρ (p 3) (p 1) * ρ (p 2) (p 0)) / (ρ (p 3) (p 0) * ρ (p 2) (p 1)) := rfl

/-- Companion cross-ratio `crossRatioTwo` of `kernelCrossRatio ρ`. -/
theorem crossRatioTwo_kernelCrossRatio (ρ : S → S → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : crossRatioTwo (kernelCrossRatio ρ) p =
      (ρ (p 3) (p 2) * ρ (p 1) (p 0)) / (ρ (p 3) (p 0) * ρ (p 1) (p 2)) := by
  simp [crossRatioTwo_apply]

/-- For every semimetric `ρ`, `kernelCrossRatio ρ` satisfies `IsPositiveCrossRatio`. -/
theorem isPositiveCrossRatio_kernelCrossRatio {ρ : S → S → ℝ} (hρ : IsSemimetric ρ) :
    IsPositiveCrossRatio (kernelCrossRatio ρ) := by
  have hsym := hρ.1.2.1
  have hne : ∀ (p : OrderedConfigurationSpace S (Fin 4)) {i j : Fin 4}, i ≠ j → ρ (p i) (p j) ≠ 0 :=
    fun p {_ _} hij ↦ (hρ.pos_of_ne (p.apply_ne hij)).ne'
  refine IsPositiveCrossRatio.mk'
    (fun p ↦ div_pos
      (mul_pos (hρ.pos_of_ne (p.apply_ne (by decide))) (hρ.pos_of_ne (p.apply_ne (by decide))))
      (mul_pos (hρ.pos_of_ne (p.apply_ne (by decide))) (hρ.pos_of_ne (p.apply_ne (by decide)))))
    (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_) (fun p ↦ ?_)
  · simp only [kernelCrossRatio_apply, OrderedConfigurationSpace.reindex_apply,
      permSwap0123_zero, permSwap0123_one, permSwap0123_two, permSwap0123_three]
    rw [hsym (p 2) (p 0), hsym (p 3) (p 1), hsym (p 2) (p 1), hsym (p 3) (p 0)]; ring
  · simp only [kernelCrossRatio_apply, OrderedConfigurationSpace.reindex_apply,
      permSwap0213_zero, permSwap0213_one, permSwap0213_two, permSwap0213_three]
    rw [hsym (p 1) (p 3), hsym (p 0) (p 2), hsym (p 1) (p 2), hsym (p 0) (p 3)]; ring
  · simp only [kernelCrossRatio_apply, OrderedConfigurationSpace.reindex_apply,
      permSwap23_zero, permSwap23_one, permSwap23_two, permSwap23_three]
    have h30 := hne p (i := 3) (j := 0) (by decide)
    have h21 := hne p (i := 2) (j := 1) (by decide)
    have h20 := hne p (i := 2) (j := 0) (by decide)
    have h31 := hne p (i := 3) (j := 1) (by decide)
    field_simp
  · simp only [kernelCrossRatio_apply, OrderedConfigurationSpace.reindex_apply,
      permCycle132_zero, permCycle132_one, permCycle132_two, permCycle132_three,
      permCycle123_zero, permCycle123_one, permCycle123_two, permCycle123_three]
    rw [hsym (p 2) (p 3), hsym (p 1) (p 2), hsym (p 1) (p 3)]
    have h30 := hne p (i := 3) (j := 0) (by decide)
    have h21 := hne p (i := 2) (j := 1) (by decide)
    have h20 := hne p (i := 2) (j := 0) (by decide)
    have h31 := hne p (i := 3) (j := 1) (by decide)
    have h10 := hne p (i := 1) (j := 0) (by decide)
    have h32 := hne p (i := 3) (j := 2) (by decide)
    field_simp

/-- A cross-ratio `X` is a *semimetric cross-ratio* if `X = kernelCrossRatio ρ` for a semimetric
`ρ`. -/
@[expose] def IsSemimetricCrossRatio (X : OrderedConfigurationSpace S (Fin 4) → ℝ) : Prop :=
  ∃ ρ : S → S → ℝ, IsSemimetric ρ ∧ kernelCrossRatio ρ = X

lemma isSemimetricCrossRatio_def (X : OrderedConfigurationSpace S (Fin 4) → ℝ) :
    IsSemimetricCrossRatio X = ∃ ρ : S → S → ℝ, IsSemimetric ρ ∧ kernelCrossRatio ρ = X := rfl
@[grind =] lemma isSemimetricCrossRatio_iff {X : OrderedConfigurationSpace S (Fin 4) → ℝ} :
    IsSemimetricCrossRatio X ↔ ∃ ρ : S → S → ℝ, IsSemimetric ρ ∧ kernelCrossRatio ρ = X := Iff.rfl

/-- Every semimetric cross-ratio is a positive cross-ratio. -/
theorem IsSemimetricCrossRatio.isPositiveCrossRatio {X : OrderedConfigurationSpace S (Fin 4) → ℝ}
    (hX : IsSemimetricCrossRatio X) : IsPositiveCrossRatio X := by
  obtain ⟨ρ, hρ, rfl⟩ := hX; exact isPositiveCrossRatio_kernelCrossRatio hρ

/-- Pushforward equivalence of ordered configurations along `e : S ≃ T`. -/
@[expose] def mapConfigEquiv {I : Type*} (e : S ≃ T) :
    OrderedConfigurationSpace S I ≃ OrderedConfigurationSpace T I where
  toFun p := ⟨e ∘ p, e.injective.comp p.injective⟩
  invFun q := ⟨e.symm ∘ q, e.symm.injective.comp q.injective⟩
  left_inv p := by ext i; simp
  right_inv q := by ext i; simp

@[simp, grind =] lemma mapConfigEquiv_apply {I : Type*} (e : S ≃ T)
    (p : OrderedConfigurationSpace S I) (i : I) : mapConfigEquiv e p i = e (p i) := rfl
@[simp, grind =] lemma mapConfigEquiv_symm {I : Type*} (e : S ≃ T) :
    (mapConfigEquiv (I := I) e).symm = mapConfigEquiv e.symm := rfl
@[simp, grind =] lemma mapConfigEquiv_symm_mapConfigEquiv {I : Type*} (e : S ≃ T)
    (p : OrderedConfigurationSpace S I) :
    mapConfigEquiv e.symm (mapConfigEquiv e p) = p := (mapConfigEquiv e).symm_apply_apply p
@[simp, grind =] lemma mapConfigEquiv_mapConfigEquiv_symm {I : Type*} (e : S ≃ T)
    (q : OrderedConfigurationSpace T I) :
    mapConfigEquiv e (mapConfigEquiv e.symm q) = q := (mapConfigEquiv e).apply_symm_apply q
lemma mapConfigEquiv_reindex {I I' : Type*} (e : S ≃ T) (σ : I' ≃ I)
    (p : OrderedConfigurationSpace S I) :
    mapConfigEquiv e (p.reindex σ) = (mapConfigEquiv e p).reindex σ := by ext i'; simp

/-- Pullback of `X : OrderedConfigurationSpace T (Fin 4) → ℝ` along `e : S ≃ T`. -/
@[expose] def pullbackCrossRatio (e : S ≃ T) (X : OrderedConfigurationSpace T (Fin 4) → ℝ)
    (p : OrderedConfigurationSpace S (Fin 4)) : ℝ := X (mapConfigEquiv e p)

lemma pullbackCrossRatio_def (e : S ≃ T) (X : OrderedConfigurationSpace T (Fin 4) → ℝ) :
    pullbackCrossRatio e X = fun p ↦ X (mapConfigEquiv e p) := rfl
@[simp, grind =] lemma pullbackCrossRatio_apply (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ) (p : OrderedConfigurationSpace S (Fin 4)) :
    pullbackCrossRatio e X p = X (mapConfigEquiv e p) := rfl
@[simp, grind =] theorem pullbackCrossRatio_refl (X : OrderedConfigurationSpace S (Fin 4) → ℝ) :
    pullbackCrossRatio (Equiv.refl S) X = X := by ext p; rfl
theorem pullbackCrossRatio_trans {U : Type*} (e₁ : S ≃ T) (e₂ : T ≃ U)
    (X : OrderedConfigurationSpace U (Fin 4) → ℝ) :
    pullbackCrossRatio (e₁.trans e₂) X = pullbackCrossRatio e₁ (pullbackCrossRatio e₂ X) := rfl
@[simp, grind =] theorem pullbackCrossRatio_symm_pullbackCrossRatio (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ) :
    pullbackCrossRatio e.symm (pullbackCrossRatio e X) = X := by ext q; simp

/-- Pullback of a two-point kernel `ρ : T → T → ℝ` along `e : S ≃ T`. -/
@[expose] def pullbackSemimetric (e : S ≃ T) (ρ : T → T → ℝ) (x y : S) : ℝ := ρ (e x) (e y)

lemma pullbackSemimetric_def (e : S ≃ T) (ρ : T → T → ℝ) :
    pullbackSemimetric e ρ = fun x y ↦ ρ (e x) (e y) := rfl
@[simp, grind =] lemma pullbackSemimetric_apply (e : S ≃ T) (ρ : T → T → ℝ) (x y : S) :
    pullbackSemimetric e ρ x y = ρ (e x) (e y) := rfl
@[simp, grind =] theorem pullbackSemimetric_symm_pullbackSemimetric (e : S ≃ T) (ρ : T → T → ℝ) :
    pullbackSemimetric e.symm (pullbackSemimetric e ρ) = ρ := by ext x y; simp
@[grind =] theorem crossRatioTwo_pullbackCrossRatio (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ) (p : OrderedConfigurationSpace S (Fin 4)) :
    crossRatioTwo (pullbackCrossRatio e X) p = crossRatioTwo X (mapConfigEquiv e p) := by
  simp only [crossRatioTwo_apply, pullbackCrossRatio_apply, mapConfigEquiv_reindex]
@[simp, grind =] theorem moebiusMap_pullbackCrossRatio (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ) (p : OrderedConfigurationSpace S (Fin 4)) :
    moebiusMap (pullbackCrossRatio e X) p = moebiusMap X (mapConfigEquiv e p) :=
  Prod.ext rfl (crossRatioTwo_pullbackCrossRatio e X p)

private lemma isPositiveCrossRatio_pullback {A B : Type*} (f : A ≃ B)
    {Y : OrderedConfigurationSpace B (Fin 4) → ℝ} (hY : IsPositiveCrossRatio Y) :
    IsPositiveCrossRatio (pullbackCrossRatio f Y) :=
  ⟨fun p ↦ hY.pos _,
   fun p ↦ by simp only [pullbackCrossRatio_apply, mapConfigEquiv_reindex, hY.map_permSwap0123],
   fun p ↦ by simp only [pullbackCrossRatio_apply, mapConfigEquiv_reindex, hY.map_permSwap0213],
   fun p ↦ by simp only [pullbackCrossRatio_apply, mapConfigEquiv_reindex, hY.map_permSwap0312],
   fun p ↦ by simp only [pullbackCrossRatio_apply, mapConfigEquiv_reindex, hY.mul_permSwap23],
   fun p ↦ by simp only [pullbackCrossRatio_apply, mapConfigEquiv_reindex, hY.mul_three_cycle]⟩

/-- Pullback along `e : S ≃ T` preserves `IsPositiveCrossRatio`. -/
@[simp, grind =] theorem isPositiveCrossRatio_pullbackCrossRatio_iff (e : S ≃ T)
    {X : OrderedConfigurationSpace T (Fin 4) → ℝ} :
    IsPositiveCrossRatio (pullbackCrossRatio e X) ↔ IsPositiveCrossRatio X :=
  ⟨fun h ↦ pullbackCrossRatio_symm_pullbackCrossRatio e X ▸ isPositiveCrossRatio_pullback e.symm h,
   isPositiveCrossRatio_pullback e⟩

/-- Pullback along `e : S ≃ T` preserves `IsPtolemaeanQuadruple`. -/
@[grind =] theorem isPtolemaeanQuadruple_pullbackCrossRatio_iff (e : S ≃ T)
    {X : OrderedConfigurationSpace T (Fin 4) → ℝ} {p : OrderedConfigurationSpace S (Fin 4)} :
    IsPtolemaeanQuadruple (pullbackCrossRatio e X) p ↔
      IsPtolemaeanQuadruple X (mapConfigEquiv e p) := by
  simp only [isPtolemaeanQuadruple_iff, pullbackCrossRatio_apply, crossRatioTwo_pullbackCrossRatio]

/-- Pullback along `e : S ≃ T` preserves `IsPtolemaeanCrossRatio`. -/
@[grind =] theorem isPtolemaeanCrossRatio_pullbackCrossRatio_iff (e : S ≃ T)
    {X : OrderedConfigurationSpace T (Fin 4) → ℝ} :
    IsPtolemaeanCrossRatio (pullbackCrossRatio e X) ↔ IsPtolemaeanCrossRatio X :=
  ⟨fun h q ↦ by
      simpa using (isPtolemaeanQuadruple_pullbackCrossRatio_iff e).mp (h (mapConfigEquiv e.symm q)),
   fun h p ↦ (isPtolemaeanQuadruple_pullbackCrossRatio_iff e).mpr (h (mapConfigEquiv e p))⟩

/-- Pullback along `e : S ≃ T` preserves `IsPtolemaeanCircle` along `e ⁻¹' C`. -/
@[grind =] theorem isPtolemaeanCircle_pullbackCrossRatio_iff (e : S ≃ T)
    {X : OrderedConfigurationSpace T (Fin 4) → ℝ} {C : Set T} :
    IsPtolemaeanCircle (pullbackCrossRatio e X) (e ⁻¹' C) ↔ IsPtolemaeanCircle X C := by
  simp only [isPtolemaeanCircle_iff]
  refine ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
  · simpa only [pullbackCrossRatio_apply, crossRatioTwo_pullbackCrossRatio,
      mapConfigEquiv_mapConfigEquiv_symm] using
      h (mapConfigEquiv e.symm q) fun i ↦ by simpa using hq i
  · simpa only [pullbackCrossRatio_apply, crossRatioTwo_pullbackCrossRatio] using
      h (mapConfigEquiv e p) hp

private lemma isPseudoSemimetric_pullback {A B : Type*} (f : A ≃ B) {σ : B → B → ℝ}
    (hσ : IsPseudoSemimetric σ) : IsPseudoSemimetric (pullbackSemimetric f σ) :=
  ⟨fun x y ↦ hσ.1 (f x) (f y), fun x y ↦ hσ.2.1 (f x) (f y), fun x ↦ hσ.2.2 (f x)⟩

/-- Pullback along `e : S ≃ T` preserves `IsPseudoSemimetric`. -/
@[grind =] theorem isPseudoSemimetric_pullbackSemimetric_iff (e : S ≃ T) {ρ : T → T → ℝ} :
    IsPseudoSemimetric (pullbackSemimetric e ρ) ↔ IsPseudoSemimetric ρ :=
  ⟨fun h ↦ pullbackSemimetric_symm_pullbackSemimetric e ρ ▸ isPseudoSemimetric_pullback e.symm h,
   isPseudoSemimetric_pullback e⟩

/-- Pullback along `e : S ≃ T` preserves `IsSemimetric`. -/
@[grind =] theorem isSemimetric_pullbackSemimetric_iff (e : S ≃ T) {ρ : T → T → ℝ} :
    IsSemimetric (pullbackSemimetric e ρ) ↔ IsSemimetric ρ := by
  rw [isSemimetric_iff, isSemimetric_iff, isPseudoSemimetric_pullbackSemimetric_iff]
  refine and_congr_right fun _ ↦ ⟨fun h x y hxy ↦ ?_, fun h x y hxy ↦ e.injective (h _ _ hxy)⟩
  exact e.symm.injective (by apply h; simpa using hxy)

/-- Pullback commutes with `kernelCrossRatio`. -/
@[simp, grind =] theorem kernelCrossRatio_pullbackSemimetric (e : S ≃ T) (ρ : T → T → ℝ) :
    kernelCrossRatio (pullbackSemimetric e ρ) = pullbackCrossRatio e (kernelCrossRatio ρ) := rfl

/-- Pullback along `e : S ≃ T` preserves `IsSemimetricCrossRatio`. -/
@[grind =] theorem isSemimetricCrossRatio_pullbackCrossRatio_iff (e : S ≃ T)
    {X : OrderedConfigurationSpace T (Fin 4) → ℝ} :
    IsSemimetricCrossRatio (pullbackCrossRatio e X) ↔ IsSemimetricCrossRatio X := by
  simp only [isSemimetricCrossRatio_iff]
  refine ⟨fun ⟨ρ, hρ, hker⟩ ↦ ⟨pullbackSemimetric e.symm ρ,
      (isSemimetric_pullbackSemimetric_iff e.symm).mpr hρ, ?_⟩,
    fun ⟨ρ, hρ, hker⟩ ↦ ⟨pullbackSemimetric e ρ,
      (isSemimetric_pullbackSemimetric_iff e).mpr hρ,
      by rw [kernelCrossRatio_pullbackSemimetric, hker]⟩⟩
  rw [kernelCrossRatio_pullbackSemimetric, hker, pullbackCrossRatio_symm_pullbackCrossRatio]

/-- Group isomorphism `crossRatioAutSubgroup (pullbackCrossRatio e X) ≃* crossRatioAutSubgroup X`
induced by conjugation along `e : S ≃ T`. -/
@[expose] def crossRatioAutMulEquiv (e : S ≃ T) (X : OrderedConfigurationSpace T (Fin 4) → ℝ) :
    crossRatioAutSubgroup (pullbackCrossRatio e X) ≃* crossRatioAutSubgroup X where
  toFun g := ⟨Equiv.permCongr e g.val, mem_crossRatioAutSubgroup_iff.mpr fun q ↦ by
    have hq := (mem_crossRatioAutSubgroup_iff.mp g.property) (mapConfigEquiv e.symm q)
    have hmap : mapConfigEquiv e
        (OrderedConfigurationSpace.diagSMul g.val (mapConfigEquiv e.symm q)) =
        OrderedConfigurationSpace.diagSMul (Equiv.permCongr e g.val) q := by
      ext i; simp [Equiv.permCongr_apply]
    simpa only [pullbackCrossRatio_apply, hmap, mapConfigEquiv_mapConfigEquiv_symm] using hq⟩
  invFun h := ⟨Equiv.permCongr e.symm h.val, mem_crossRatioAutSubgroup_iff.mpr fun p ↦ by
    have hp := (mem_crossRatioAutSubgroup_iff.mp h.property) (mapConfigEquiv e p)
    have hmap : mapConfigEquiv e
        (OrderedConfigurationSpace.diagSMul (Equiv.permCongr e.symm h.val) p) =
        OrderedConfigurationSpace.diagSMul h.val (mapConfigEquiv e p) := by
      ext i; simp [Equiv.permCongr_apply]
    simpa only [pullbackCrossRatio_apply, hmap] using hp⟩
  left_inv g := Subtype.ext (Equiv.ext fun x ↦ by simp [Equiv.permCongr_apply])
  right_inv h := Subtype.ext (Equiv.ext fun y ↦ by simp [Equiv.permCongr_apply])
  map_mul' g₁ g₂ := Subtype.ext (Equiv.permCongr_mul e g₁.val g₂.val)

@[simp, grind =] lemma coe_crossRatioAutMulEquiv_apply (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ)
    (g : crossRatioAutSubgroup (pullbackCrossRatio e X)) :
    (crossRatioAutMulEquiv e X g : Equiv.Perm T) = Equiv.permCongr e g.val := rfl
@[simp, grind =] lemma coe_crossRatioAutMulEquiv_symm_apply (e : S ≃ T)
    (X : OrderedConfigurationSpace T (Fin 4) → ℝ) (h : crossRatioAutSubgroup X) :
    ((crossRatioAutMulEquiv e X).symm h : Equiv.Perm S) = Equiv.permCongr e.symm h.val := rfl
end SemimetricAndTransport

/-! ### Euclidean `ℝ` Ptolemaean witnesses and non-Ptolemaean positive cross-ratio witnesses -/

section RealWitnesses

private lemma real_signed_crossRatio_add_eq_one (p : OrderedConfigurationSpace ℝ (Fin 4)) :
    ((p 3 - p 1) * (p 2 - p 0)) / ((p 3 - p 0) * (p 2 - p 1)) +
      ((p 3 - p 2) * (p 1 - p 0)) / ((p 3 - p 0) * (p 1 - p 2)) = 1 := by
  have h30 : p 3 - p 0 ≠ 0 := sub_ne_zero.mpr (p.apply_ne (by decide))
  have h21 : p 2 - p 1 ≠ 0 := sub_ne_zero.mpr (p.apply_ne (by decide))
  have hneg : p 1 - p 2 = -(p 2 - p 1) := by ring
  rw [hneg]; field_simp; ring

/-- On Euclidean `ℝ`, `kernelCrossRatio dist` is a positive cross-ratio. -/
theorem isPositiveCrossRatio_kernelCrossRatio_real :
    IsPositiveCrossRatio (kernelCrossRatio (dist : ℝ → ℝ → ℝ)) :=
  isPositiveCrossRatio_kernelCrossRatio isSemimetric_dist

/-- On Euclidean `ℝ`, `kernelCrossRatio dist` is a semimetric cross-ratio. -/
theorem isSemimetricCrossRatio_kernelCrossRatio_real :
    IsSemimetricCrossRatio (kernelCrossRatio (dist : ℝ → ℝ → ℝ)) := ⟨dist, isSemimetric_dist, rfl⟩

/-- On Euclidean `ℝ`, `Set.univ` is a Ptolemaean circle for `kernelCrossRatio dist`. -/
theorem isPtolemaeanCircle_univ_real :
    IsPtolemaeanCircle (kernelCrossRatio (dist : ℝ → ℝ → ℝ)) (Set.univ : Set ℝ) := by
  intro p _
  simp only [kernelCrossRatio_apply, crossRatioTwo_kernelCrossRatio, Real.dist_eq,
    ← abs_mul, ← abs_div]
  set r := ((p 3 - p 1) * (p 2 - p 0)) / ((p 3 - p 0) * (p 2 - p 1))
  set s := ((p 3 - p 2) * (p 1 - p 0)) / ((p 3 - p 0) * (p 1 - p 2))
  have hrs : r + s = 1 := real_signed_crossRatio_add_eq_one p
  rcases le_total 0 r with hr | hr <;> rcases le_total 0 s with hs | hs
  · right; rw [abs_of_nonneg hr, abs_of_nonneg hs]; exact hrs
  · left; rw [abs_of_nonneg hr, abs_of_nonpos hs, abs_of_nonneg (by linarith)]; linarith
  · left; rw [abs_of_nonpos hr, abs_of_nonneg hs, abs_of_nonpos (by linarith)]; linarith
  · exfalso; linarith

/-- On Euclidean `ℝ`, `kernelCrossRatio dist` is a Ptolemaean cross-ratio. -/
theorem isPtolemaeanCrossRatio_kernelCrossRatio_real :
    IsPtolemaeanCrossRatio (kernelCrossRatio (dist : ℝ → ℝ → ℝ)) := by
  intro p; rw [isPtolemaeanQuadruple_iff]
  have hpos1 := (isPositiveCrossRatio_kernelCrossRatio_real.pos p).le
  have hpos2 := (isPositiveCrossRatio_kernelCrossRatio_real.crossRatioTwo_pos p).le
  rcases isPtolemaeanCircle_univ_real p (fun _ ↦ Set.mem_univ _) with hdiff | hsum
  · refine ⟨hdiff.le, ?_⟩
    rcases abs_cases (kernelCrossRatio dist p - crossRatioTwo (kernelCrossRatio dist) p) with
      ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  · refine ⟨?_, hsum.ge⟩; rw [abs_le]; constructor <;> linarith

/-- Standard ordered quadruple `(0, 1, 2, 3)` in `OrderedConfigurationSpace ℝ (Fin 4)`. -/
@[expose] def stdRealQuadruple : OrderedConfigurationSpace ℝ (Fin 4) :=
  ⟨fun i : Fin 4 ↦ (i.val : ℝ), fun _ _ hij ↦ Fin.ext (Nat.cast_injective hij)⟩

@[simp, grind =] lemma stdRealQuadruple_apply (i : Fin 4) : stdRealQuadruple i = (i.val : ℝ) := rfl

private lemma kernelCrossRatio_dist_stdRealQuadruple :
    kernelCrossRatio (dist : ℝ → ℝ → ℝ) stdRealQuadruple = 4 / 3 ∧
      crossRatioTwo (fun p ↦ kernelCrossRatio (dist : ℝ → ℝ → ℝ) p ^ 2)
        stdRealQuadruple = 1 / 9 := by
  simp only [crossRatioTwo_apply, kernelCrossRatio_apply, OrderedConfigurationSpace.reindex_apply,
    permSwap12_zero, permSwap12_one, permSwap12_two, permSwap12_three, stdRealQuadruple_apply,
    Fin.val_zero, Fin.val_one, Fin.val_two, Real.dist_eq]
  constructor <;> norm_num

/-- Non-Ptolemaean witness: `(kernelCrossRatio dist) ^ 2` on `ℝ` is a semimetric positive
cross-ratio failing `IsPtolemaeanCrossRatio` at `(0, 1, 2, 3)` (`|16/9 - 1/9| = 5/3 > 1`). -/
theorem isPositiveCrossRatio_and_not_isPtolemaeanCrossRatio_sq_real :
    IsPositiveCrossRatio (fun p : OrderedConfigurationSpace ℝ (Fin 4) ↦
      kernelCrossRatio (dist : ℝ → ℝ → ℝ) p ^ 2) ∧
    IsSemimetricCrossRatio (fun p : OrderedConfigurationSpace ℝ (Fin 4) ↦
      kernelCrossRatio (dist : ℝ → ℝ → ℝ) p ^ 2) ∧
    ¬ IsPtolemaeanCrossRatio (fun p : OrderedConfigurationSpace ℝ (Fin 4) ↦
      kernelCrossRatio (dist : ℝ → ℝ → ℝ) p ^ 2) := by
  refine ⟨isPositiveCrossRatio_kernelCrossRatio_real.pow 2,
    ⟨fun x y : ℝ ↦ dist x y ^ 2,
      ⟨⟨fun _ _ ↦ sq_nonneg _, fun x y ↦ congrArg (· ^ 2) (dist_comm x y), fun _ ↦ by simp⟩,
        fun _ _ h ↦ dist_eq_zero.mp (sq_eq_zero_iff.mp h)⟩,
      funext fun p ↦ by simp only [kernelCrossRatio_apply]; ring⟩,
    fun hptol ↦ ?_⟩
  have hq := (hptol stdRealQuadruple).1
  obtain ⟨h1, h2⟩ := kernelCrossRatio_dist_stdRealQuadruple
  dsimp only at hq; rw [h1, h2] at hq; norm_num at hq

/-- Non-circle subset witness: `Set.univ : Set ℝ` is not a Ptolemaean circle for
`(kernelCrossRatio dist) ^ 2`. -/
theorem not_isPtolemaeanCircle_univ_sq_real :
    ¬ IsPtolemaeanCircle
      (fun p : OrderedConfigurationSpace ℝ (Fin 4) ↦ kernelCrossRatio (dist : ℝ → ℝ → ℝ) p ^ 2)
      (Set.univ : Set ℝ) := by
  intro hcirc
  have h := hcirc stdRealQuadruple fun _ ↦ Set.mem_univ _
  obtain ⟨h1, h2⟩ := kernelCrossRatio_dist_stdRealQuadruple
  dsimp only at h; rw [h1, h2] at h; norm_num at h

/-- Non-positive cross-ratio witness: `-1` is not a positive cross-ratio on `ℝ`. -/
theorem not_isPositiveCrossRatio_neg_one_real :
    ¬ IsPositiveCrossRatio (fun _ : OrderedConfigurationSpace ℝ (Fin 4) ↦ (-1 : ℝ)) :=
  fun h ↦ absurd (h.pos stdRealQuadruple) (by norm_num)

/-- Non-semimetric witness on `ℝ × ℝ`: `|p.1 - q.1|` is a pseudo-semimetric but not a semimetric. -/
theorem isPseudoSemimetric_and_not_isSemimetric_fstDist :
    IsPseudoSemimetric (fun p q : ℝ × ℝ ↦ |p.1 - q.1|) ∧
      ¬ IsSemimetric (fun p q : ℝ × ℝ ↦ |p.1 - q.1|) :=
  ⟨⟨fun _ _ ↦ abs_nonneg _, fun x y ↦ abs_sub_comm x.1 y.1, fun _ ↦ by simp⟩,
    fun h ↦ by have heq := h.2 (0, 0) (0, 1) (by simp); norm_num at heq⟩
end RealWitnesses

end PaperLib.Topology
