module

public import PaperLib.Dynamics.Minimal.Equicontinuous.Coalescence
public import PaperLib.Dynamics.Minimal.Factor
public import PaperLib.MeasureTheory.Group.CompactConvolution.Basic
public import PaperLib.MeasureTheory.Measure.RadonProbability
public import PaperLib.Topology.Hyperspace.CompactUniformity
public import PaperLib.Topology.Constructions.Quotient.SaturatedSeparation
public import Mathlib.Topology.Algebra.Group.Quotient
public import Mathlib.Topology.UniformSpace.OfCompactT2

import Mathlib.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Measure.Haar.Unique

/-!
# Equivariant Factor Quotients, Openness, Haar Measures, Regularity, and Maximal Factors

This module develops foundational quotient, measure-theoretic, regularity, and universal-factor
theorems for topological dynamical systems and uniformly equicontinuous actions on compact
Hausdorff spaces:

1. **Closed equivalence relations and factor quotients**: saturation of closed sets under closed
   equivalence relations in compact spaces, saturated open separation and Hausdorffness of
   quotients by closed equivalence relations, induced quotient actions (`MulAction.quotientAction`),
   and equivariance of `Topology.IsQuotientMap.homeomorph`.
2. **Ellis factor homomorphism and Auslander's open factor map theorem**: existence and continuity
   of the canonical epimorphism `MulAction.EllisSemigroup.factorHom` between enveloping semigroups,
   transfer of uniform equicontinuity along continuous equivariant surjections, and Auslander's
   theorem that every equivariant factor map from a minimal uniformly equicontinuous compact
   Hausdorff action onto a Hausdorff action is an open map.
3. **Unique invariant regular Borel probability measure**: positivity on nonempty open sets for
   minimal invariant measures and Auslander's existence and uniqueness theorem for invariant regular
   Borel probability measures on minimal uniformly equicontinuous compact Hausdorff group actions.
4. **Auto-regularity and quasifactors**: `MulAction.IsAutoRegular` (transitivity of equivariant
   homeomorphisms), auto-regularity of commutative actions and compact group rotations,
   identification of auto-regular minimal equicontinuous actions with their enveloping groups, and
   Auslander's theorem that every minimal subaction of `NonemptyCompacts X` for an auto-regular
   minimal uniformly equicontinuous action is a factor.
5. **Maximal equicontinuous factor**: construction of `MulAction.MaximalEquicontinuousFactor G X`
   as the quotient by the intersection of all closed invariant equicontinuous equivalence relations,
   with its universal property across universe-polymorphic compact uniformly equicontinuous targets.

## Main declarations

- `Setoid.isClosed_saturation`, `Setoid.hasSaturatedOpenSeparation_of_isClosed`,
  `Setoid.t2Space_quotient_of_isClosed`: closedness of saturations and Hausdorffness of compact
  quotients by closed equivalence relations (closedness of `Quotient.mk s` is provided upstream by
  `Setoid.isClosedMap_quotient_mk_of_isClosed` in `TauCeti.Topology.Constructions.Basic`).
- `MulAction.quotientAction`, `MulAction.quotientAction_smul_mk`,
  `MulAction.continuousConstSMul_quotient`, `MulAction.isMinimal_quotient`,
  `MulAction.isQuotientMap_homeomorph_smul`: quotient group actions and equivariance of quotient
  homeomorphisms.
- `MulAction.EllisSemigroup.factorHom`,
  `MulAction.IsUniformEquicontinuous.of_surjective_equivariant`,
  `MulAction.isOpenMap_of_equivariant_of_isMinimal_isUniformEquicontinuous`: Ellis enveloping
  factor homomorphisms, uniform equicontinuity descent, and Auslander's open map theorem.
- `MulAction.measure_pos_of_isOpen_nonempty_of_isMinimal`,
  `MulAction.existsUnique_invariant_regularProbabilityMeasure`: positivity on open sets and unique
  invariant regular Borel probability measures.
- `MulAction.IsAutoRegular`, `MulAction.IsAutoRegular.of_commGroup`,
  `MulAction.IsAutoRegular.instOfCommGroup`, `MulAction.IsAutoRegular.of_groupRotation`,
  `MulAction.EllisSemigroup.evalHomeomorphOfIsAutoRegular`,
  `MulAction.exists_factorMap_of_isAutoRegular_of_quasifactor`: auto-regular minimal actions and
  quasifactors as factors.
- `MulAction.maximalEquicontinuousSetoid`, `MulAction.MaximalEquicontinuousFactor`,
  `MulAction.maximalEquicontinuousFactorMk`,
  `MulAction.maximalEquicontinuousFactorLift`: construction and universal property of the
  maximal equicontinuous factor.

## References

* María Isabel Cortez, Till Hauser, *Induced dynamics and quasifactors for minimal
  equicontinuous actions on Stone spaces*, arXiv:2602.11034 (2026) (source licensed under CC BY
  4.0).
-/

open Filter Function MeasureTheory Set TopologicalSpace UniformSpace
open scoped Pointwise Topology Uniformity

/-! ### Part 1: Closed Equivalence Relations, Quotients, and Factor Actions -/

namespace Setoid

section ClosedQuotient

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]

/-- In a compact space, the saturation `{y | ∃ x ∈ F, s x y}` of a closed set `F` under a
closed equivalence relation `s` is closed. -/
public theorem isClosed_saturation (s : Setoid X) (hs : IsClosed {p : X × X | s p.1 p.2})
    {F : Set X} (hF : IsClosed F) : IsClosed {y : X | ∃ x ∈ F, s x y} := by
  have heq : {y : X | ∃ x ∈ F, s x y} =
      Prod.snd '' ({p : X × X | s p.1 p.2} ∩ (F ×ˢ Set.univ)) := by
    ext y
    simp only [mem_ofPred_eq, mem_image, mem_inter_iff, mem_prod, mem_univ, and_true]
    exact ⟨fun ⟨x, hx, hxy⟩ ↦ ⟨(x, y), ⟨hxy, hx⟩, rfl⟩,
      fun ⟨p, ⟨hxy, hx⟩, hp⟩ ↦ ⟨p.1, hx, hp ▸ hxy⟩⟩
  rw [heq]
  exact isClosedMap_snd_of_compactSpace _ (hs.inter (hF.prod isClosed_univ))

/-- A closed equivalence relation on a compact Hausdorff space satisfies saturated open
separation. -/
public theorem hasSaturatedOpenSeparation_of_isClosed [T2Space X] (s : Setoid X)
    (hs : IsClosed {p : X × X | s p.1 p.2}) : PaperLib.Setoid.HasSaturatedOpenSeparation s := by
  intro x y hxy
  let Cx : Set X := {z | s x z}
  let Cy : Set X := {z | s y z}
  have hCx : IsClosed Cx := hs.preimage (continuous_const.prodMk continuous_id)
  have hCy : IsClosed Cy := hs.preimage (continuous_const.prodMk continuous_id)
  have hdisj : Disjoint Cx Cy := Set.disjoint_left.mpr fun z hxz hyz ↦
    hxy (s.trans' hxz (s.symm' hyz))
  obtain ⟨U₀, V₀, hUo, hVo, hCxU, hCyV, hUV⟩ := normal_separation hCx hCy hdisj
  let SU : Set X := {w | ∃ z ∈ U₀ᶜ, s z w}
  let SV : Set X := {w | ∃ z ∈ V₀ᶜ, s z w}
  have hSUcl : IsClosed SU := isClosed_saturation s hs hUo.isClosed_compl
  have hSVcl : IsClosed SV := isClosed_saturation s hs hVo.isClosed_compl
  refine ⟨SUᶜ, SVᶜ, hSUcl.isOpen_compl, hSVcl.isOpen_compl, ?_, ?_, ?_, ?_, ?_⟩
  · refine PaperLib.Setoid.IsSaturated.compl ?_
    rintro a b hab ⟨z, hz, hza⟩
    exact ⟨z, hz, s.trans' hza hab⟩
  · refine PaperLib.Setoid.IsSaturated.compl ?_
    rintro a b hab ⟨z, hz, hza⟩
    exact ⟨z, hz, s.trans' hza hab⟩
  · rintro ⟨z, hz, hzx⟩
    exact hz (hCxU (s.symm' hzx))
  · rintro ⟨z, hz, hzy⟩
    exact hz (hCyV (s.symm' hzy))
  · refine hUV.mono (fun w hw ↦ ?_) (fun w hw ↦ ?_)
    · by_contra hwU
      exact hw ⟨w, hwU, s.refl' w⟩
    · by_contra hwV
      exact hw ⟨w, hwV, s.refl' w⟩

/-- The quotient of a compact Hausdorff space by a closed equivalence relation is Hausdorff. -/
public theorem t2Space_quotient_of_isClosed [T2Space X] (s : Setoid X)
    (hs : IsClosed {p : X × X | s p.1 p.2}) : T2Space (Quotient s) :=
  (hasSaturatedOpenSeparation_of_isClosed s hs).t2Space_quotient

end ClosedQuotient

end Setoid

namespace MulAction

section QuotientAction

variable {M X : Type*} [Monoid M] [MulAction M X] {s : Setoid X}

/-- Induced monoid action on the quotient `Quotient s` by an invariant equivalence relation `s`. -/
@[instance_reducible]
public def quotientAction (hs : ∀ m : M, ∀ ⦃x y : X⦄, s x y → s (m • x) (m • y)) :
    MulAction M (Quotient s) where
  smul m q := Quotient.lift (fun x ↦ Quotient.mk s (m • x))
    (fun _ _ h ↦ Quotient.sound (hs m h)) q
  one_smul q := by
    induction q using Quotient.inductionOn with
    | h x => change Quotient.mk s ((1 : M) • x) = _; rw [one_smul]
  mul_smul m n q := by
    induction q using Quotient.inductionOn with
    | h x => change Quotient.mk s ((m * n) • x) = _; rw [mul_smul]; rfl

/-- Evaluation of `MulAction.quotientAction` on quotient representatives. -/
public theorem quotientAction_smul_mk
    (hs : ∀ m : M, ∀ ⦃x y : X⦄, s x y → s (m • x) (m • y)) (m : M) (x : X) :
    (quotientAction hs).toSMul.smul m (Quotient.mk s x) = Quotient.mk s (m • x) := by
  rfl

/-- The quotient action `MulAction.quotientAction` has continuous translations whenever the
underlying action does. -/
public theorem continuousConstSMul_quotient [TopologicalSpace X] [ContinuousConstSMul M X]
    (hs : ∀ m : M, ∀ ⦃x y : X⦄, s x y → s (m • x) (m • y)) :
    @ContinuousConstSMul M (Quotient s) _ (quotientAction hs).toSMul := by
  let _ : MulAction M (Quotient s) := quotientAction hs
  refine ⟨fun m ↦ Continuous.quotient_lift
    (continuous_quotient_mk'.comp (continuous_const_smul m)) _⟩

/-- If `M` acts minimally on `X` and `s` is an invariant equivalence relation, then the induced
quotient action on `Quotient s` is minimal. -/
public theorem isMinimal_quotient [TopologicalSpace X] [MulAction.IsMinimal M X]
    (hs : ∀ m : M, ∀ ⦃x y : X⦄, s x y → s (m • x) (m • y)) :
    @MulAction.IsMinimal M (Quotient s) _ _ (quotientAction hs) := by
  let _ : MulAction M (Quotient s) := quotientAction hs
  exact MulAction.IsMinimal.of_surjective_equivariant (M := M) (N := M) (φ := id)
    continuous_quotient_mk' Quotient.mk_surjective fun _ _ ↦ rfl

end QuotientAction

section KerHomeomorph

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- Equivariance of Mathlib's `Topology.IsQuotientMap.homeomorph` when `π` is `M`-equivariant. -/
public theorem isQuotientMap_homeomorph_smul {M : Type*} [Monoid M] [MulAction M X] [MulAction M Y]
    {π : C(X, Y)} (hπq : Topology.IsQuotientMap π)
    (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) (m : M) (q : Quotient (Setoid.ker π)) :
    hπq.homeomorph
      ((quotientAction (s := Setoid.ker π) (fun n _ _ h ↦ by
        change π (n • _) = π (n • _); rw [hπeq, hπeq, h])).toSMul.smul m q) =
      m • hπq.homeomorph q := by
  induction q using Quotient.inductionOn with
  | h x =>
      change π (m • x) = m • π x
      exact hπeq m x

end KerHomeomorph

/-! ### Part 2: Ellis Factor Homomorphism, Equicontinuity Transfer, and Open Factors -/

namespace EllisSemigroup

section FactorHom

variable {M X Y : Type*} [Monoid M] [UniformSpace X] [CompactSpace X] [T2Space X]
  [MulAction M X] [IsUniformEquicontinuous M X] [TopologicalSpace Y] [T2Space Y]
  [MulAction M Y] [ContinuousConstSMul M Y]

omit [IsUniformEquicontinuous M X] [ContinuousConstSMul M Y] in
private lemma existsUnique_factorHom {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x)
    (p : EllisSemigroup M X) :
    ∃! q : EllisSemigroup M Y,
      (p, q) ∈ closure (Set.range fun m : M ↦
        ((toEllisSemigroup (M := M) (X := X) m, toEllisSemigroup (M := M) (X := Y) m))) := by
  let K : Set (EllisSemigroup M X × EllisSemigroup M Y) :=
    closure (Set.range fun m : M ↦
      (toEllisSemigroup (M := M) (X := X) m, toEllisSemigroup (M := M) (X := Y) m))
  have hrel : ∀ ⦃u : EllisSemigroup M X × EllisSemigroup M Y⦄, u ∈ K →
      ∀ x : X, u.2 (π x) = π (u.1 x) := by
    intro u hu x
    have hcl : IsClosed {w : EllisSemigroup M X × EllisSemigroup M Y | w.2 (π x) = π (w.1 x)} :=
      isClosed_eq ((continuous_eval (π x)).comp continuous_snd)
        (hπc.comp ((continuous_eval x).comp continuous_fst))
    refine closure_minimal ?_ hcl hu
    rintro _ ⟨m, rfl⟩
    change (toEllisSemigroup (M := M) (X := Y) m) (π x) =
      π ((toEllisSemigroup (M := M) (X := X) m) x)
    rw [toEllisSemigroup_apply, toEllisSemigroup_apply, hπeq m x]
  have huniq : ∀ q₁ q₂ : EllisSemigroup M Y, (p, q₁) ∈ K → (p, q₂) ∈ K → q₁ = q₂ := by
    intro q₁ q₂ hq₁ hq₂
    ext y
    obtain ⟨x, rfl⟩ := hπs y
    exact (hrel hq₁ x).trans (hrel hq₂ x).symm
  have _ : CompactSpace Y := hπs.compactSpace hπc
  have hK_cpt : IsCompact K := isClosed_closure.isCompact
  have hfst_cl : IsClosed (Prod.fst '' K) := (hK_cpt.image continuous_fst).isClosed
  have hfst_univ : Prod.fst '' K = Set.univ := by
    refine eq_univ_iff_forall.mpr fun r ↦ ?_
    have hd : r ∈ closure (Set.range (toEllisSemigroup (M := M) (X := X))) :=
      denseRange_toEllisSemigroup r
    refine hfst_cl.closure_subset (closure_mono ?_ hd)
    rintro _ ⟨m, rfl⟩
    exact ⟨(toEllisSemigroup (M := M) (X := X) m, toEllisSemigroup (M := M) (X := Y) m),
      subset_closure ⟨m, rfl⟩, rfl⟩
  obtain ⟨⟨p', q⟩, hpqK, rfl⟩ := hfst_univ ▸ Set.mem_univ p
  exact ⟨q, hpqK, fun q' hq' ↦ huniq q' q hq' hpqK⟩

/-- Canonical continuous monoid epimorphism `EllisSemigroup M X →* EllisSemigroup M Y` induced
by a continuous surjective equivariant map `π : X → Y`. -/
public noncomputable def factorHom {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) :
    EllisSemigroup M X →* EllisSemigroup M Y where
  toFun p := Classical.choose (existsUnique_factorHom hπc hπs hπeq p).exists
  map_one' := by
    have _ : CompactSpace Y := hπs.compactSpace hπc
    have hm := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq 1).exists
    have hrel : ∀ x : X,
        (Classical.choose (existsUnique_factorHom hπc hπs hπeq 1).exists) (π x) = π x := by
      intro x
      have hcl : IsClosed
          {w : EllisSemigroup M X × EllisSemigroup M Y | w.2 (π x) = π (w.1 x)} :=
        isClosed_eq ((continuous_eval (π x)).comp continuous_snd)
          (hπc.comp ((continuous_eval x).comp continuous_fst))
      have hw := closure_minimal (by
        rintro _ ⟨m, rfl⟩
        change m • π x = π (m • x)
        exact (hπeq m x).symm) hcl hm
      change _ = π ((1 : EllisSemigroup M X) x) at hw
      simpa [one_apply] using hw
    ext y
    obtain ⟨x, rfl⟩ := hπs y
    exact (hrel x).trans (one_apply (π x)).symm
  map_mul' p₁ p₂ := by
    have _ : CompactSpace Y := hπs.compactSpace hπc
    have hp₁ := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq p₁).exists
    have hp₂ := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq p₂).exists
    have hp₁₂ := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq (p₁ * p₂)).exists
    let q₁ := Classical.choose (existsUnique_factorHom hπc hπs hπeq p₁).exists
    let q₂ := Classical.choose (existsUnique_factorHom hπc hπs hπeq p₂).exists
    let q₁₂ := Classical.choose (existsUnique_factorHom hπc hπs hπeq (p₁ * p₂)).exists
    have hrel : ∀ (p : EllisSemigroup M X) (q : EllisSemigroup M Y),
        (p, q) ∈ closure (Set.range fun m : M ↦
          (toEllisSemigroup (M := M) (X := X) m, toEllisSemigroup (M := M) (X := Y) m)) →
        ∀ x : X, q (π x) = π (p x) := by
      intro p q hpq x
      have hcl : IsClosed
          {w : EllisSemigroup M X × EllisSemigroup M Y | w.2 (π x) = π (w.1 x)} :=
        isClosed_eq ((continuous_eval (π x)).comp continuous_snd)
          (hπc.comp ((continuous_eval x).comp continuous_fst))
      refine closure_minimal ?_ hcl hpq
      rintro _ ⟨m, rfl⟩
      change m • π x = π (m • x)
      exact (hπeq m x).symm
    ext y
    obtain ⟨x, rfl⟩ := hπs y
    change q₁₂ (π x) = (q₁ * q₂) (π x)
    rw [hrel (p₁ * p₂) q₁₂ hp₁₂ x, mul_apply, mul_apply, hrel p₂ q₂ hp₂ x, hrel p₁ q₁ hp₁ (p₂ x)]

/-- Compatibility of `EllisSemigroup.factorHom` with the factor map `π`. -/
public theorem factorHom_apply {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x)
    (p : EllisSemigroup M X) (x : X) :
    factorHom hπc hπs hπeq p (π x) = π (p x) := by
  have hp := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq p).exists
  have hcl : IsClosed
      {w : EllisSemigroup M X × EllisSemigroup M Y | w.2 (π x) = π (w.1 x)} :=
    isClosed_eq ((continuous_eval (π x)).comp continuous_snd)
      (hπc.comp ((continuous_eval x).comp continuous_fst))
  exact closure_minimal (by
    rintro _ ⟨m, rfl⟩
    change m • π x = π (m • x)
    exact (hπeq m x).symm) hcl hp

/-- On generators `toEllisSemigroup m`, `EllisSemigroup.factorHom` sends `m` to
`toEllisSemigroup m`. -/
@[simp]
public theorem factorHom_toEllisSemigroup {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) (m : M) :
    factorHom hπc hπs hπeq (toEllisSemigroup m) = toEllisSemigroup m := by
  ext y
  obtain ⟨x, rfl⟩ := hπs y
  rw [factorHom_apply, toEllisSemigroup_apply, toEllisSemigroup_apply, hπeq m x]

/-- Continuity of `EllisSemigroup.factorHom`. -/
public theorem continuous_factorHom {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) :
    Continuous (factorHom hπc hπs hπeq) := by
  have _ : CompactSpace Y := hπs.compactSpace hπc
  rw [continuous_iff_isClosed]
  intro F hF
  let K : Set (EllisSemigroup M X × EllisSemigroup M Y) :=
    closure (Set.range fun m : M ↦
      (toEllisSemigroup (M := M) (X := X) m, toEllisSemigroup (M := M) (X := Y) m))
  have himg : factorHom hπc hπs hπeq ⁻¹' F = Prod.fst '' (K ∩ (Set.univ ×ˢ F)) := by
    ext p
    refine ⟨fun hpF ↦ ?_, ?_⟩
    · have hpK := Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq p).exists
      exact ⟨(p, factorHom hπc hπs hπeq p), ⟨hpK, trivial, hpF⟩, rfl⟩
    · rintro ⟨⟨p', q⟩, ⟨hpqK, -, hqF⟩, rfl⟩
      have huniq : q = factorHom hπc hπs hπeq p' :=
        (existsUnique_factorHom hπc hπs hπeq p').unique hpqK
          (Classical.choose_spec (existsUnique_factorHom hπc hπs hπeq p').exists)
      rw [Set.mem_preimage, ← huniq]
      exact hqF
  rw [himg]
  exact ((isClosed_closure.inter (isClosed_univ.prod hF)).isCompact.image
    continuous_fst).isClosed

/-- Surjectivity of `EllisSemigroup.factorHom`. -/
public theorem surjective_factorHom {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) :
    Function.Surjective (factorHom hπc hπs hπeq) := by
  have _ : CompactSpace Y := hπs.compactSpace hπc
  have hcl : IsClosed (Set.range (factorHom hπc hπs hπeq)) :=
    (isCompact_range (continuous_factorHom hπc hπs hπeq)).isClosed
  rw [← Set.range_eq_univ]
  refine Set.eq_univ_of_forall fun q ↦ denseRange_toEllisSemigroup q |>
    closure_minimal (by
      rintro _ ⟨m, rfl⟩
      exact ⟨toEllisSemigroup m, factorHom_toEllisSemigroup hπc hπs hπeq m⟩) hcl

end FactorHom

end EllisSemigroup

section TransferAndOpenMap

/-- **Descent of uniform equicontinuity**: any continuous surjective equivariant factor `(Y, M)` of
a uniformly equicontinuous action `(X, M)` on a compact Hausdorff uniform space is uniformly
equicontinuous. -/
public theorem IsUniformEquicontinuous.of_surjective_equivariant {M X Y : Type*} [Monoid M]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction M X] [IsUniformEquicontinuous M X]
    [UniformSpace Y] [T2Space Y] [MulAction M Y] [ContinuousConstSMul M Y]
    {π : X → Y} (hπc : Continuous π) (hπs : Function.Surjective π)
    (hπeq : ∀ m : M, ∀ x : X, π (m • x) = m • π x) : IsUniformEquicontinuous M Y := by
  have _ : CompactSpace Y := hπs.compactSpace hπc
  let φ : EllisSemigroup M X × X → EllisSemigroup M X × Y := Prod.map id π
  have hφ_cont : Continuous φ := continuous_id.prodMap hπc
  have hφ_surj : Function.Surjective φ := Function.surjective_id.prodMap hπs
  have hφ_quot : Topology.IsQuotientMap φ :=
    hφ_cont.isClosedMap.isQuotientMap hφ_cont hφ_surj
  let ψ : EllisSemigroup M X × Y → Y := fun ⟨p, y⟩ ↦
    EllisSemigroup.factorHom hπc hπs hπeq p y
  have hcomp : Continuous (ψ ∘ φ) := by
    have heq : ψ ∘ φ = fun ⟨p, x⟩ ↦ π (p • x) := by
      ext ⟨p, x⟩
      exact EllisSemigroup.factorHom_apply hπc hπs hπeq p x
    rw [heq]
    exact hπc.comp continuous_smul
  have hψ_cont : Continuous ψ := hφ_quot.continuous_iff.mpr hcomp
  let _ : UniformSpace (EllisSemigroup M X) := uniformSpaceOfCompactR1
  have hψ_uc : UniformContinuous ψ := CompactSpace.uniformContinuous_of_continuous hψ_cont
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  have hW : Prod.map ψ ψ ⁻¹' V ∈ Filter.comap
      (fun p : (EllisSemigroup M X × Y) × (EllisSemigroup M X × Y) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2)))
      (𝓤 (EllisSemigroup M X) ×ˢ 𝓤 Y) := by
    rw [← uniformity_prod_eq_comap_prod]; exact hψ_uc hV
  obtain ⟨W, hW_mem, hWV⟩ := Filter.mem_comap.mp hW
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hW_mem
  refine ⟨U₂, hU₂, fun y₁ y₂ hy₁₂ m ↦ ?_⟩
  have hm_mem : (EllisSemigroup.toEllisSemigroup (M := M) (X := X) m,
      EllisSemigroup.toEllisSemigroup (M := M) (X := X) m) ∈ U₁ :=
    refl_mem_uniformity hU₁
  have hres :
      ((EllisSemigroup.toEllisSemigroup (M := M) (X := X) m, y₁),
        (EllisSemigroup.toEllisSemigroup (M := M) (X := X) m, y₂)) ∈ Prod.map ψ ψ ⁻¹' V :=
    hWV (hU₁₂ (Set.mk_mem_prod hm_mem hy₁₂))
  simpa [ψ, EllisSemigroup.factorHom_toEllisSemigroup,
    EllisSemigroup.toEllisSemigroup_apply] using hres

/-- **Auslander's Open Factor Map Theorem (Theorem 7.3)**: every continuous surjective
`G`-equivariant map from a minimal uniformly equicontinuous compact Hausdorff `G`-space onto a
Hausdorff `G`-space with continuous translations is an open map. -/
public theorem isOpenMap_of_equivariant_of_isMinimal_isUniformEquicontinuous {G X Y : Type*}
    [Group G] [UniformSpace X] [CompactSpace X] [T2Space X] [MulAction G X]
    [MulAction.IsMinimal G X] [IsUniformEquicontinuous G X] [TopologicalSpace Y] [T2Space Y]
    [MulAction G Y] [ContinuousConstSMul G Y] {π : X → Y} (hπc : Continuous π)
    (hπs : Function.Surjective π) (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    IsOpenMap π := by
  by_cases hne : Nonempty X
  · obtain ⟨x₀⟩ := hne
    have _ : CompactSpace Y := hπs.compactSpace hπc
    let uY : UniformSpace Y := uniformSpaceOfCompactR1
    have huY_top : ‹TopologicalSpace Y› = uY.toTopologicalSpace :=
      TopologicalSpace.ext_nhds fun y ↦
        (uY.nhds_eq_comap_uniformity y).trans (@nhds_eq_comap_uniformity Y uY y).symm
    let _ : UniformSpace Y := uY.replaceTopology huY_top
    have _ : IsUniformEquicontinuous G Y :=
      IsUniformEquicontinuous.of_surjective_equivariant hπc hπs hπeq
    let E := EllisSemigroup G X
    let evX : E → X := fun p ↦ p x₀
    have hevX_cont : Continuous evX := EllisSemigroup.continuous_eval x₀
    have hevX_surj : Function.Surjective evX := by
      rw [← Set.range_eq_univ, ← EllisSemigroup.closure_orbit_eq_range,
        (MulAction.dense_orbit G x₀).closure_eq]
    let fHom := EllisSemigroup.factorHom hπc hπs hπeq
    let evY : E → Y := π ∘ evX
    have hevY_eq : ∀ p : E, evY p = fHom p (π x₀) := fun p ↦
      (EllisSemigroup.factorHom_apply hπc hπs hπeq p x₀).symm
    let H : Subgroup E :=
      { carrier := {p : E | fHom p (π x₀) = π x₀}
        one_mem' := by simp [map_one, EllisSemigroup.one_apply]
        mul_mem' := by
          intro a b ha hb
          rw [Set.mem_ofPred_eq] at ha hb ⊢
          rw [map_mul, EllisSemigroup.mul_apply, hb, ha]
        inv_mem' := by
          intro a ha
          rw [Set.mem_ofPred_eq] at ha ⊢
          calc fHom a⁻¹ (π x₀) = fHom a⁻¹ (fHom a (π x₀)) := by rw [ha]
            _ = (fHom a⁻¹ * fHom a) (π x₀) := (EllisSemigroup.mul_apply _ _ _).symm
            _ = (fHom (a⁻¹ * a)) (π x₀) := by rw [← map_mul]
            _ = π x₀ := by rw [inv_mul_cancel, map_one, EllisSemigroup.one_apply] }
    have hevY_cont : Continuous evY := hπc.comp hevX_cont
    have hevY_surj : Function.Surjective evY := hπs.comp hevX_surj
    have hker : ∀ a b : E, evY a = evY b ↔ QuotientGroup.mk (s := H) a = QuotientGroup.mk b := by
      intro a b
      rw [hevY_eq a, hevY_eq b, QuotientGroup.eq]
      constructor
      · intro hab
        change fHom (a⁻¹ * b) (π x₀) = π x₀
        rw [map_mul, map_inv, EllisSemigroup.mul_apply, ← hab, ← EllisSemigroup.mul_apply,
          inv_mul_cancel, EllisSemigroup.one_apply]
      · intro hab
        change fHom (a⁻¹ * b) (π x₀) = π x₀ at hab
        calc fHom a (π x₀) = fHom a (fHom (a⁻¹ * b) (π x₀)) := by rw [hab]
          _ = (fHom a * fHom (a⁻¹ * b)) (π x₀) := (EllisSemigroup.mul_apply _ _ _).symm
          _ = fHom (a * (a⁻¹ * b)) (π x₀) := by rw [← map_mul]
          _ = fHom b (π x₀) := by rw [mul_inv_cancel_left]
    let e : E ⧸ H ≃ Y :=
      { toFun := Quotient.lift evY fun a b hab ↦ (hker a b).mpr (Quotient.sound hab)
        invFun := fun y ↦ QuotientGroup.mk (Classical.choose (hevY_surj y))
        left_inv := fun q ↦ by
          induction q using Quotient.inductionOn with
          | h a =>
              exact (hker _ _).mp (Classical.choose_spec (hevY_surj (evY a)))
        right_inv := fun y ↦ Classical.choose_spec (hevY_surj y) }
    let he_homeo : E ⧸ H ≃ₜ Y :=
      Continuous.homeoOfEquivCompactToT2 (f := e) (hevY_cont.quotient_lift _)
    have hevY_open : IsOpenMap evY := by
      have hcomp : evY = he_homeo ∘ QuotientGroup.mk := by
        ext p; rfl
      rw [hcomp]
      exact he_homeo.isOpenMap.comp QuotientGroup.isOpenMap_coe
    intro U hUo
    have himg : π '' U = evY '' (evX ⁻¹' U) := by
      ext y
      simp only [Set.mem_image, Set.mem_preimage, evY, Function.comp_apply]
      refine ⟨fun ⟨x, hxU, hxy⟩ ↦ ?_, fun ⟨p, hpU, hpy⟩ ↦ ⟨evX p, hpU, hpy⟩⟩
      obtain ⟨p, rfl⟩ := hevX_surj x
      exact ⟨p, hxU, hxy⟩
    rw [himg]; exact hevY_open _ (hUo.preimage hevX_cont)
  · rw [not_nonempty_iff] at hne; intro U _
    rw [Set.eq_empty_of_isEmpty U, Set.image_empty]; exact isOpen_empty

end TransferAndOpenMap

/-! ### Part 3: Unique Invariant Regular Borel Probability Measure -/

section InvariantMeasure

/-- For any invariant probability measure on a minimal compact `G`-space, every nonempty open set
has strictly positive measure. -/
public theorem measure_pos_of_isOpen_nonempty_of_isMinimal {G X : Type*} [Group G]
    [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]
    [MulAction G X] [ContinuousConstSMul G X] [MulAction.IsMinimal G X]
    (μ : Measure X) [IsProbabilityMeasure μ] (hinv : ∀ g : G, Measure.map (g • ·) μ = μ)
    {U : Set X} (hUo : IsOpen U) (hUne : U.Nonempty) : 0 < μ U := by
  by_contra hle
  have hμU : μ U = 0 := nonpos_iff_eq_zero.mp (le_of_not_gt hle)
  have hcov : (Set.univ : Set X) ⊆ ⋃ g : G, (g • ·) ⁻¹' U := by
    intro x _
    have hdense := (MulAction.dense_orbit G x).inter_open_nonempty U hUo hUne
    obtain ⟨_, ⟨hxU, g, rfl⟩⟩ := hdense
    exact Set.mem_iUnion.mpr ⟨g, hxU⟩
  obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover
    (fun g : G ↦ (g • ·) ⁻¹' U) (fun g ↦ hUo.preimage (continuous_const_smul g)) hcov
  have hzero : ∀ g : G, μ ((g • ·) ⁻¹' U) = 0 := fun g ↦ by
    rw [← Measure.map_apply (continuous_const_smul g).measurable hUo.measurableSet, hinv g, hμU]
  have h1 : (1 : ENNReal) ≤ 0 := by
    calc (1 : ENNReal) = μ Set.univ := measure_univ.symm
      _ ≤ μ (⋃ g ∈ s, (g • ·) ⁻¹' U) := measure_mono hs
      _ ≤ ∑ g ∈ s, μ ((g • ·) ⁻¹' U) := measure_biUnion_finset_le s _
      _ = 0 := Finset.sum_eq_zero fun g _ ↦ hzero g
  exact one_ne_zero (le_antisymm h1 bot_le)

/-- **Auslander's Unique Ergodicity for Minimal Equicontinuous Actions (Chapter 7)**: every minimal
uniformly equicontinuous group action on a nonempty compact Hausdorff Borel space admits a unique
`G`-invariant regular Borel probability measure. -/
public theorem existsUnique_invariant_regularProbabilityMeasure {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [MeasurableSpace X] [BorelSpace X] [Nonempty X]
    [MulAction G X] [MulAction.IsMinimal G X] [IsUniformEquicontinuous G X] :
    ∃! θ : RegularProbabilityMeasure X, ∀ g : G,
      Measure.map (g • ·) θ.toMeasure = θ.toMeasure := by
  classical
  let K := EllisSemigroup G X
  let _ : MeasurableSpace K := borel K
  have _ : BorelSpace K := ⟨rfl⟩
  let m : RegularProbabilityMeasure K := RegularProbabilityMeasure.haarProb K
  have hm_haar : m.toMeasure.IsHaarMeasure :=
    RegularProbabilityMeasure.toMeasure_haarProb K ▸ inferInstance
  have hm_fin : IsFiniteMeasure m.toMeasure := inferInstance
  have hm_right : m.toMeasure.IsMulRightInvariant :=
    Measure.isMulRightInvariant_of_isHaarMeasure_of_isFiniteMeasure m.toMeasure
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let θ : RegularProbabilityMeasure X :=
    m.map (fun p : K ↦ p x₀) (EllisSemigroup.continuous_eval x₀)
  have hθ_inv : ∀ g : G, Measure.map (g • ·) θ.toMeasure = θ.toMeasure := by
    intro g
    rw [RegularProbabilityMeasure.toMeasure_map, Measure.map_map
      (continuous_const_smul g).measurable (EllisSemigroup.continuous_eval x₀).measurable]
    have hcomp : (fun x ↦ g • x) ∘ (fun p : K ↦ p x₀) =
        (fun p : K ↦ p x₀) ∘ (fun p : K ↦ EllisSemigroup.toEllisSemigroup g * p) := rfl
    rw [hcomp, ← Measure.map_map (EllisSemigroup.continuous_eval x₀).measurable
      (continuous_const_mul (EllisSemigroup.toEllisSemigroup g)).measurable]
    have hm_left : Measure.map (fun p : K ↦ EllisSemigroup.toEllisSemigroup g * p) m.toMeasure =
        m.toMeasure := by
      rw [RegularProbabilityMeasure.toMeasure_haarProb]
      exact MeasureTheory.map_mul_left_eq_self _ _
    rw [hm_left]
  refine ⟨θ, hθ_inv, fun μ hμ_inv ↦ ?_⟩
  refine RegularProbabilityMeasure.ext_of_integral_eq fun f ↦ ?_
  let fKX : C(K × X, ℝ) := ⟨fun px ↦ f (px.1 px.2), f.continuous.comp continuous_smul⟩
  let fXK : C(X × K, ℝ) :=
    ⟨fun xp ↦ f (xp.2 xp.1), f.continuous.comp (continuous_snd.smul continuous_fst)⟩
  let F : C(K, C(X, ℝ)) := ContinuousMap.curry fKX
  let Gf : C(X, C(K, ℝ)) := ContinuousMap.curry fXK
  have hcont_int_m : Continuous (fun h : C(K, ℝ) ↦ ∫ p, h p ∂m.toMeasure) := by
    refine Metric.continuous_iff.mpr fun h₀ ε hε ↦ ⟨ε, hε, fun h hh ↦ ?_⟩
    have _ := m.isProbabilityMeasure
    have hi₁ : Integrable h m.toMeasure :=
      h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    have hi₂ : Integrable h₀ m.toMeasure :=
      h₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
    calc dist (∫ p, h p ∂m.toMeasure) (∫ p, h₀ p ∂m.toMeasure)
        = |∫ p, (h p - h₀ p) ∂m.toMeasure| := by
            rw [Real.dist_eq, ← integral_sub hi₁ hi₂]
      _ ≤ ∫ p, |h p - h₀ p| ∂m.toMeasure := abs_integral_le_integral_abs
      _ ≤ ∫ _ : K, dist h h₀ ∂m.toMeasure :=
          integral_mono (hi₁.sub hi₂).abs (integrable_const _) fun p ↦ by
            simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := h) (g := h₀) p
      _ = dist h h₀ := by simp
      _ < ε := hh
  let gfn : X → ℝ := fun x ↦ ∫ p : K, f (p x) ∂m.toMeasure
  have hg_cont : Continuous gfn := by
    change Continuous (fun x ↦ ∫ p : K, (Gf x) p ∂m.toMeasure)
    exact hcont_int_m.comp Gf.continuous
  have hg_inv : ∀ h : G, ∀ x : X, gfn (h • x) = gfn x := by
    intro h x
    change ∫ p : K, f ((p * EllisSemigroup.toEllisSemigroup (X := X) h : EllisSemigroup G X) x)
      ∂m.toMeasure = _
    exact MeasureTheory.integral_mul_right_eq_self (fun p : K ↦ f (p x))
      (EllisSemigroup.toEllisSemigroup h)
  let c : ℝ := gfn x₀
  have hg_const : ∀ x : X, gfn x = c := by
    intro x
    have hcl : IsClosed {y : X | gfn y = c} := isClosed_eq hg_cont continuous_const
    have hmem : x ∈ closure (MulAction.orbit G x₀) :=
      (MulAction.dense_orbit G x₀).closure_eq.symm ▸ Set.mem_univ x
    refine closure_minimal ?_ hcl hmem
    rintro _ ⟨h, rfl⟩
    exact hg_inv h x₀
  have hρ_ell : ∀ (ρ : RegularProbabilityMeasure X),
      (∀ h : G, Measure.map (h • ·) ρ.toMeasure = ρ.toMeasure) →
      ∀ p : K, ∫ x, f (p x) ∂ρ.toMeasure = ∫ x, f x ∂ρ.toMeasure := by
    intro ρ hρ_inv p
    have hcont_int_ρ : Continuous (fun h : C(X, ℝ) ↦ ∫ x, h x ∂ρ.toMeasure) := by
      refine Metric.continuous_iff.mpr fun h₀ ε hε ↦ ⟨ε, hε, fun h hh ↦ ?_⟩
      have _ := ρ.isProbabilityMeasure
      have hi₁ : Integrable h ρ.toMeasure :=
        h.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hi₂ : Integrable h₀ ρ.toMeasure :=
        h₀.continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      calc dist (∫ x, h x ∂ρ.toMeasure) (∫ x, h₀ x ∂ρ.toMeasure)
          = |∫ x, (h x - h₀ x) ∂ρ.toMeasure| := by
              rw [Real.dist_eq, ← integral_sub hi₁ hi₂]
        _ ≤ ∫ x, |h x - h₀ x| ∂ρ.toMeasure := abs_integral_le_integral_abs
        _ ≤ ∫ _ : X, dist h h₀ ∂ρ.toMeasure :=
            integral_mono (hi₁.sub hi₂).abs (integrable_const _) fun x ↦ by
              simpa only [Real.dist_eq] using ContinuousMap.dist_apply_le_dist (f := h) (g := h₀) x
        _ = dist h h₀ := by simp
        _ < ε := hh
    have hcl : IsClosed {q : K | ∫ x, f (q x) ∂ρ.toMeasure = ∫ x, f x ∂ρ.toMeasure} :=
      isClosed_eq (hcont_int_ρ.comp F.continuous) continuous_const
    refine closure_minimal ?_ hcl (EllisSemigroup.denseRange_toEllisSemigroup p)
    rintro _ ⟨h, rfl⟩
    dsimp only [Set.mem_ofPred_eq]
    calc ∫ x, f ((EllisSemigroup.toEllisSemigroup h) x) ∂ρ.toMeasure
        = ∫ x, f (h • x) ∂ρ.toMeasure := rfl
      _ = ∫ y, f y ∂Measure.map (h • ·) ρ.toMeasure :=
          (MeasureTheory.integral_map (continuous_const_smul h).aemeasurable
            f.continuous.aestronglyMeasurable).symm
      _ = ∫ y, f y ∂ρ.toMeasure := by rw [hρ_inv h]
  have heq_c : ∀ (ρ : RegularProbabilityMeasure X),
      (∀ h : G, Measure.map (h • ·) ρ.toMeasure = ρ.toMeasure) →
      ∫ x, f x ∂ρ.toMeasure = c := by
    intro ρ hρ_inv
    refine eq_of_abs_sub_nonpos (le_of_forall_pos_le_add fun ε hε ↦ ?_)
    rw [zero_add]
    let U : K → Set K := fun p ↦ F ⁻¹' Metric.ball (F p) ε
    have hUo : ∀ p : K, IsOpen (U p) := fun p ↦ Metric.isOpen_ball.preimage F.continuous
    have hcov : (Set.univ : Set K) ⊆ ⋃ p : K, U p := fun p _ ↦
      Set.mem_iUnion.mpr ⟨p, Metric.mem_ball_self hε⟩
    obtain ⟨s, hs⟩ := isCompact_univ.elim_finite_subcover U hUo hcov
    let e := s.equivFin
    let p : Fin s.card → K := fun i ↦ (e.symm i).val
    let U' : Fin s.card → Set K := fun i ↦ U (p i)
    let B : Fin s.card → Set K := fun i ↦ U' i \ ⋃ j < i, U' j
    have hBm : ∀ i, MeasurableSet (B i) := fun i ↦
      (hUo (p i)).measurableSet.diff
        (MeasurableSet.iUnion fun j ↦ MeasurableSet.iUnion fun _ ↦ (hUo (p j)).measurableSet)
    have hBdisj : Pairwise (Disjoint on B) := by
      intro i j hij
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Set.disjoint_left.mpr fun q hqi hqj ↦ hqj.2 (Set.mem_iUnion₂.mpr ⟨i, hlt, hqi.1⟩)
      · exact Set.disjoint_right.mpr fun q hqj hqi ↦ hqi.2 (Set.mem_iUnion₂.mpr ⟨j, hgt, hqj.1⟩)
    have hBcov : (⋃ i : Fin s.card, B i) = Set.univ := by
      refine Set.eq_univ_of_forall fun q ↦ ?_
      have hq : ∃ k : ℕ, ∃ hk : k < s.card, q ∈ U' ⟨k, hk⟩ := by
        obtain ⟨r, hrs, hqr⟩ := Set.mem_iUnion₂.mp (hs (Set.mem_univ q))
        refine ⟨(e ⟨r, hrs⟩).val, (e ⟨r, hrs⟩).isLt, ?_⟩
        simpa [U', p, Fin.eta] using hqr
      let k₀ := Nat.find hq
      have hk₀ : ∃ hk : k₀ < s.card, q ∈ U' ⟨k₀, hk⟩ := Nat.find_spec hq
      obtain ⟨hk₀_lt, hqk₀⟩ := hk₀
      refine Set.mem_iUnion.mpr ⟨⟨k₀, hk₀_lt⟩, hqk₀, ?_⟩
      rintro hmem
      obtain ⟨j, hj_lt, hqj⟩ := Set.mem_iUnion₂.mp hmem
      exact Nat.find_min hq hj_lt ⟨j.isLt, by simpa using hqj⟩
    have hB_bound : ∀ (i : Fin s.card) (q : K), q ∈ B i → ∀ x : X, |f (q x) - f (p i x)| ≤ ε := by
      intro i q hqB x
      have hball : dist (F q) (F (p i)) < ε := hqB.1
      rw [ContinuousMap.dist_lt_iff hε] at hball
      exact (Real.dist_eq _ _ ▸ (hball x).le)
    let w : Fin s.card → ℝ := fun i ↦ m.toMeasure.real (B i)
    have hw_nonneg : ∀ i, 0 ≤ w i := fun i ↦ measureReal_nonneg
    have hw_sum : ∑ i : Fin s.card, w i = 1 := by
      rw [← measureReal_biUnion_finset (fun i _ j _ hij ↦ hBdisj hij) (fun i _ ↦ hBm i)]
      have huni : (⋃ i ∈ (Finset.univ : Finset (Fin s.card)), B i) = Set.univ := by
        simpa using hBcov
      rw [huni, m.measureReal_univ]
    have hgx_approx : ∀ x : X, |c - ∑ i : Fin s.card, w i * f (p i x)| ≤ ε := by
      intro x
      have _ := m.isProbabilityMeasure
      have hfx_int : Integrable (fun q : K ↦ f (q x)) m.toMeasure :=
        (Gf x).continuous.integrable_of_hasCompactSupport (.of_compactSpace _)
      have hsplit : c = ∑ i : Fin s.card, ∫ q in B i, f (q x) ∂m.toMeasure := by
        rw [← hg_const x]
        change ∫ q : K, f (q x) ∂m.toMeasure = _
        have h1 : (⋃ i ∈ (Finset.univ : Finset (Fin s.card)), B i) = Set.univ := by
          simpa using hBcov
        rw [← setIntegral_univ, ← h1]
        exact integral_biUnion_finset Finset.univ (fun i _ ↦ hBm i)
          (fun i _ j _ hij ↦ hBdisj hij) (fun i _ ↦ hfx_int.integrableOn)
      have hconst_term : ∀ i : Fin s.card,
          w i * f (p i x) = ∫ _ in B i, f (p i x) ∂m.toMeasure := fun i ↦ by
        rw [setIntegral_const, smul_eq_mul]
      rw [hsplit]
      simp_rw [hconst_term]
      rw [← Finset.sum_sub_distrib]
      calc |∑ i : Fin s.card,
              (∫ q in B i, f (q x) ∂m.toMeasure - ∫ _ in B i, f (p i x) ∂m.toMeasure)|
          ≤ ∑ i : Fin s.card,
              |∫ q in B i, f (q x) ∂m.toMeasure - ∫ _ in B i, f (p i x) ∂m.toMeasure| :=
            Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin s.card, |∫ q in B i, (f (q x) - f (p i x)) ∂m.toMeasure| := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← integral_sub hfx_int.integrableOn (integrable_const _).integrableOn]
        _ ≤ ∑ i : Fin s.card, ∫ q in B i, |f (q x) - f (p i x)| ∂m.toMeasure :=
            Finset.sum_le_sum fun i _ ↦ abs_integral_le_integral_abs
        _ ≤ ∑ i : Fin s.card, ∫ _ in B i, ε ∂m.toMeasure := by
            refine Finset.sum_le_sum fun i _ ↦
              setIntegral_mono_on ((hfx_int.sub (integrable_const _)).abs.integrableOn)
                (integrable_const _).integrableOn (hBm i) fun q hqB ↦ hB_bound i q hqB x
        _ = ∑ i : Fin s.card, w i * ε := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [setIntegral_const, smul_eq_mul]
        _ = (∑ i : Fin s.card, w i) * ε := (Finset.sum_mul _ _ _).symm
        _ = ε := by rw [hw_sum, one_mul]
    have _ := ρ.isProbabilityMeasure
    have hρ_sum : ∫ x, (∑ i : Fin s.card, w i * f (p i x)) ∂ρ.toMeasure =
        ∫ x, f x ∂ρ.toMeasure := by
      have hi : ∀ i ∈ (Finset.univ : Finset (Fin s.card)),
          Integrable (fun x ↦ w i * f (p i x)) ρ.toMeasure := fun i _ ↦
        ((F (p i)).continuous.const_smul (w i)).integrable_of_hasCompactSupport
          (.of_compactSpace _)
      rw [integral_finsetSum Finset.univ hi]
      have hterm : ∀ i : Fin s.card,
          ∫ x, w i * f (p i x) ∂ρ.toMeasure = w i * ∫ x, f x ∂ρ.toMeasure := fun i ↦ by
        rw [integral_const_mul, hρ_ell ρ hρ_inv (p i)]
      simp_rw [hterm, ← Finset.sum_mul, hw_sum, one_mul]
    have hc_int : Integrable (fun _ : X ↦ c) ρ.toMeasure := integrable_const _
    have hs_int : Integrable (fun x : X ↦ ∑ i : Fin s.card, w i * f (p i x)) ρ.toMeasure := by
      have hsub : ∀ t : Finset (Fin s.card),
          Integrable (fun x : X ↦ ∑ i ∈ t, w i * f (p i x)) ρ.toMeasure := fun t ↦ by
        induction t using Finset.induction with
        | empty => simp
        | insert a t ha ih =>
          have heq : (fun x : X ↦ ∑ i ∈ insert a t, w i * f (p i x)) =
              (fun x ↦ w a * f (p a x)) + fun x ↦ ∑ i ∈ t, w i * f (p i x) := by
            ext x; simp [Finset.sum_insert ha]
          rw [heq]
          exact ((continuous_const.mul (F (p a)).continuous).integrable_of_hasCompactSupport
            (.of_compactSpace _)).add ih
      exact hsub Finset.univ
    calc |∫ x, f x ∂ρ.toMeasure - c|
        = |c - ∫ x, f x ∂ρ.toMeasure| := abs_sub_comm _ _
      _ = |∫ x, (c - ∑ i : Fin s.card, w i * f (p i x)) ∂ρ.toMeasure| := by
          rw [integral_sub hc_int hs_int, hρ_sum, integral_const, smul_eq_mul,
            ρ.measureReal_univ, one_mul]
      _ ≤ ∫ x, |c - ∑ i : Fin s.card, w i * f (p i x)| ∂ρ.toMeasure :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ : X, ε ∂ρ.toMeasure :=
          integral_mono (hc_int.sub hs_int).abs (integrable_const _) hgx_approx
      _ = ε := by simp [ρ.measureReal_univ]
  exact (heq_c μ hμ_inv).trans (heq_c θ hθ_inv).symm

end InvariantMeasure

/-! ### Part 4: Auto-Regular Equicontinuous Actions and Quasifactors as Factors -/

section AutoRegular

/-- An action of `M` on `X` is *auto-regular* if the automorphism group of `M`-equivariant
homeomorphisms acts transitively on `X`. -/
public class IsAutoRegular (M X : Type*) [TopologicalSpace X] [SMul M X] : Prop where
  /-- Any point of `X` can be carried to any other by an equivariant homeomorphism. -/
  exists_equivariant_homeomorph :
    ∀ x y : X, ∃ ι : X ≃ₜ X, (∀ m : M, ∀ z : X, ι (m • z) = m • ι z) ∧ ι x = y

/-- Definitional unfolding of `MulAction.IsAutoRegular`. -/
public theorem isAutoRegular_def (M X : Type*) [TopologicalSpace X] [SMul M X] :
    IsAutoRegular M X =
      ∀ x y : X, ∃ ι : X ≃ₜ X, (∀ m : M, ∀ z : X, ι (m • z) = m • ι z) ∧ ι x = y := by
  exact propext ⟨fun h ↦ h.exists_equivariant_homeomorph, fun h ↦ ⟨h⟩⟩

/-- Unfolding characterization of `MulAction.IsAutoRegular`. -/
@[simp]
public theorem isAutoRegular_iff {M X : Type*} [TopologicalSpace X] [SMul M X] :
    IsAutoRegular M X ↔
      ∀ x y : X, ∃ ι : X ≃ₜ X, (∀ m : M, ∀ z : X, ι (m • z) = m • ι z) ∧ ι x = y :=
  ⟨fun h ↦ h.exists_equivariant_homeomorph, fun h ↦ ⟨h⟩⟩

/-- Every minimal uniformly equicontinuous action of a commutative group on a compact Hausdorff
uniform space is auto-regular. -/
public theorem IsAutoRegular.of_commGroup {G X : Type*} [CommGroup G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [IsUniformEquicontinuous G X] : IsAutoRegular G X := by
  refine ⟨fun x y ↦ ?_⟩
  obtain ⟨p, hp⟩ := (EllisSemigroup.bijective_eval (G := G) x).surjective y
  refine ⟨p.toHomeomorph, fun g z ↦ ?_, hp⟩
  change (p * EllisSemigroup.toEllisSemigroup (X := X) g : EllisSemigroup G X) z =
    (EllisSemigroup.toEllisSemigroup (X := X) g * p : EllisSemigroup G X) z
  rw [EllisSemigroup.mul_comm]

/-- Typeclass instance registering auto-regularity for minimal uniformly equicontinuous actions of
commutative groups on compact Hausdorff uniform spaces. -/
public instance IsAutoRegular.instOfCommGroup {G X : Type*} [CommGroup G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [IsUniformEquicontinuous G X] : IsAutoRegular G X :=
  IsAutoRegular.of_commGroup

/-- Every group rotation `g • x = φ g * x` on a topological group is auto-regular. -/
public theorem IsAutoRegular.of_groupRotation {G X : Type*} [Group G] [TopologicalSpace X]
    [Group X] [IsTopologicalGroup X] [MulAction G X] (φ : G →* X)
    (hact : ∀ (g : G) (x : X), g • x = φ g * x) : IsAutoRegular G X := by
  refine ⟨fun x y ↦ ⟨Homeomorph.mulRight (x⁻¹ * y), fun g z ↦ ?_, ?_⟩⟩
  · simp only [Homeomorph.coe_mulRight, hact, mul_assoc]
  · simp only [Homeomorph.coe_mulRight, mul_inv_cancel_left]

namespace EllisSemigroup

/-- For an auto-regular minimal uniformly equicontinuous group action on a compact Hausdorff
uniform space `X`, evaluation `p ↦ p x₀` at any basepoint `x₀ : X` is bijective from
`EllisSemigroup G X` onto `X`. -/
public theorem bijective_eval_of_isAutoRegular {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [IsUniformEquicontinuous G X] [IsAutoRegular G X] (x₀ : X) :
    Function.Bijective (fun p : EllisSemigroup G X ↦ p x₀) := by
  have hrange : Set.range (fun p : EllisSemigroup G X ↦ p x₀) = Set.univ := by
    rw [← EllisSemigroup.closure_orbit_eq_range, (MulAction.dense_orbit G x₀).closure_eq]
  refine ⟨fun p q hpq ↦ ?_, Set.range_eq_univ.mp hrange⟩
  dsimp only at hpq
  let r : EllisSemigroup G X := q⁻¹ * p
  have hrx₀ : r x₀ = x₀ := by
    change (q⁻¹ * p) x₀ = x₀
    rw [EllisSemigroup.mul_apply, hpq, ← EllisSemigroup.mul_apply, inv_mul_cancel,
      EllisSemigroup.one_apply]
  have hr1 : r = 1 := by
    ext x
    obtain ⟨ι, hιeq, hιx₀⟩ := IsAutoRegular.exists_equivariant_homeomorph (M := G) x₀ x
    have hcomm : ∀ s : EllisSemigroup G X, s (ι x₀) = ι (s x₀) := fun s ↦ by
      have hcl : IsClosed {u : EllisSemigroup G X | u (ι x₀) = ι (u x₀)} :=
        isClosed_eq (continuous_eval (ι x₀)) (ι.continuous.comp (continuous_eval x₀))
      refine closure_minimal ?_ hcl (denseRange_toEllisSemigroup s)
      rintro _ ⟨g, rfl⟩
      exact (hιeq g x₀).symm
    calc r x = r (ι x₀) := by rw [hιx₀]
      _ = ι (r x₀) := hcomm r
      _ = ι x₀ := by rw [hrx₀]
      _ = (1 : EllisSemigroup G X) x := hιx₀
  calc p = (q * q⁻¹) * p := by rw [mul_inv_cancel, one_mul]
    _ = q * r := mul_assoc q q⁻¹ p
    _ = q := by rw [hr1, mul_one]

variable (G) in
/-- Evaluation homeomorphism `EllisSemigroup G X ≃ₜ X` for an auto-regular minimal uniformly
equicontinuous compact Hausdorff `G`-space. -/
public noncomputable def evalHomeomorphOfIsAutoRegular {X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [IsUniformEquicontinuous G X] [IsAutoRegular G X] (x₀ : X) : EllisSemigroup G X ≃ₜ X :=
  Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p : EllisSemigroup G X ↦ p x₀)
      (bijective_eval_of_isAutoRegular x₀))
    (continuous_eval x₀)

/-- Pointwise evaluation of `EllisSemigroup.evalHomeomorphOfIsAutoRegular`. -/
@[simp, grind =]
public theorem evalHomeomorphOfIsAutoRegular_apply {G X : Type*} [Group G] [UniformSpace X]
    [CompactSpace X] [T2Space X] [MulAction G X] [MulAction.IsMinimal G X]
    [IsUniformEquicontinuous G X] [IsAutoRegular G X] (x₀ : X) (p : EllisSemigroup G X) :
    evalHomeomorphOfIsAutoRegular G x₀ p = p x₀ := by
  rfl

end EllisSemigroup

/-- **Auslander's Quasifactor-as-Factor Theorem (Corollary 11.20/11.21, equicontinuous case)**:
for an auto-regular minimal uniformly equicontinuous action on a nonempty compact Hausdorff space
`X`, every minimal closed invariant subset `Y ⊆ NonemptyCompacts X` is a topological factor of
`(X, G)`. -/
public theorem exists_factorMap_of_isAutoRegular_of_quasifactor {G X : Type*} [Group G]
    [UniformSpace X] [CompactSpace X] [T2Space X] [Nonempty X] [MulAction G X]
    [MulAction.IsMinimal G X] [IsUniformEquicontinuous G X] [IsAutoRegular G X]
    {Y : Set (NonemptyCompacts X)} (hYne : Y.Nonempty) (hYcl : IsClosed Y)
    (hYinv : ∀ g : G, ∀ A ∈ Y, NonemptyCompacts.map (g • ·) (continuous_const_smul g) A ∈ Y)
    (hYmin : ∀ Z : Set (NonemptyCompacts X), Z ⊆ Y → Z.Nonempty → IsClosed Z →
      (∀ g : G, ∀ A ∈ Z, NonemptyCompacts.map (g • ·) (continuous_const_smul g) A ∈ Z) → Z = Y) :
    ∃ π : X → NonemptyCompacts X, Set.range π = Y ∧ Continuous π ∧
      ∀ g : G, ∀ x : X,
        π (g • x) = NonemptyCompacts.map (g • ·) (continuous_const_smul g) (π x) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨A₀, hA₀⟩ := hYne
  let ev := EllisSemigroup.evalHomeomorphOfIsAutoRegular G x₀
  let actE : EllisSemigroup G X → NonemptyCompacts X := fun p ↦
    NonemptyCompacts.map (p : X → X) p.uniformContinuous.continuous A₀
  have hactE_cont : Continuous actE := by
    rw [continuous_iff_continuousAt]
    intro p₀
    rw [ContinuousAt, (nhds_basis_uniformity (𝓤 (NonemptyCompacts X)).basis_sets).tendsto_right_iff]
    intro E hE
    obtain ⟨U, hU, hUE⟩ := NonemptyCompacts.mem_uniformity_iff_hausdorff.mp hE
    obtain ⟨V, ⟨hV, hVo⟩, hVU⟩ := uniformity_hasBasis_open.mem_iff.mp hU
    let N : Set (EllisSemigroup G X × X) :=
      {px | (px.1 px.2, p₀ px.2) ∈ V ∧ (p₀ px.2, px.1 px.2) ∈ V}
    have hNo : IsOpen N :=
      (hVo.preimage (continuous_smul.prodMk (p₀.uniformContinuous.continuous.comp
        continuous_snd))).inter
        (hVo.preimage ((p₀.uniformContinuous.continuous.comp continuous_snd).prodMk
          continuous_smul))
    have hNsub : ({p₀} : Set (EllisSemigroup G X)) ×ˢ Set.univ ⊆ N := by
      rintro ⟨p, x⟩ ⟨hp, -⟩; change p = p₀ at hp; subst hp
      exact ⟨refl_mem_uniformity hV, refl_mem_uniformity hV⟩
    obtain ⟨u, v, huo, -, hp₀u, hvu, huv⟩ :=
      generalized_tube_lemma isCompact_singleton isCompact_univ hNo hNsub
    refine Filter.mem_of_superset (huo.mem_nhds (hp₀u (Set.mem_singleton p₀))) fun p hp ↦
      hUE _ _ ?_ ?_
    · rintro _ ⟨a, ha, rfl⟩
      exact ⟨p₀ a, ⟨a, ha, rfl⟩, hVU (huv (Set.mk_mem_prod hp (hvu (Set.mem_univ a)))).1⟩
    · rintro _ ⟨b, hb, rfl⟩
      exact ⟨p b, ⟨b, hb, rfl⟩, hVU (huv (Set.mk_mem_prod hp (hvu (Set.mem_univ b)))).1⟩
  let π : X → NonemptyCompacts X := actE ∘ ev.symm
  have hπc : Continuous π := hactE_cont.comp ev.symm.continuous
  have hev_eq : ∀ (g : G) (x : X),
      ev.symm (g • x) = EllisSemigroup.toEllisSemigroup g * ev.symm x := fun g x ↦ by
    refine ev.injective ?_
    rw [ev.apply_symm_apply]
    change g • x =
      (EllisSemigroup.toEllisSemigroup (X := X) g * ev.symm x : EllisSemigroup G X) x₀
    rw [EllisSemigroup.mul_apply, EllisSemigroup.toEllisSemigroup_apply]
    exact congrArg (g • ·) (ev.apply_symm_apply x).symm
  have hπeq : ∀ (g : G) (x : X),
      π (g • x) = NonemptyCompacts.map (g • ·) (continuous_const_smul g) (π x) := by
    intro g x; ext z
    simp only [π, Function.comp_apply, actE, NonemptyCompacts.coe_map, Set.mem_image, hev_eq]
    exact ⟨fun ⟨a, ha, h⟩ ↦ ⟨(ev.symm x) a, ⟨a, ha, rfl⟩, h⟩,
      fun ⟨_, ⟨a, ha, rfl⟩, h⟩ ↦ ⟨a, ha, h⟩⟩
  let Z : Set (NonemptyCompacts X) := Set.range π
  have hZne : Z.Nonempty := ⟨π x₀, ⟨x₀, rfl⟩⟩
  have hZcl : IsClosed Z := (isCompact_range hπc).isClosed
  have hZinv : ∀ (g : G), ∀ A ∈ Z,
      NonemptyCompacts.map (g • ·) (continuous_const_smul g) A ∈ Z := by
    rintro g _ ⟨x, rfl⟩; exact ⟨g • x, hπeq g x⟩
  have hZsub : Z ⊆ Y := by
    rintro _ ⟨x, rfl⟩
    have hcl : IsClosed {p : EllisSemigroup G X | actE p ∈ Y} := hYcl.preimage hactE_cont
    refine closure_minimal
      (s := Set.range (EllisSemigroup.toEllisSemigroup : G → EllisSemigroup G X))
      ?_ hcl (EllisSemigroup.denseRange_toEllisSemigroup (ev.symm x))
    rintro _ ⟨g, rfl⟩
    have heq : actE (EllisSemigroup.toEllisSemigroup g) =
        NonemptyCompacts.map (g • ·) (continuous_const_smul g) A₀ := by ext y; rfl
    rw [Set.mem_ofPred_eq, heq]; exact hYinv g A₀ hA₀
  exact ⟨π, hYmin Z hZsub hZne hZcl hZinv, hπc, hπeq⟩

end AutoRegular

/-! ### Part 5: The Maximal Equicontinuous Factor -/

section MaximalEquicontinuousFactor

variable (G X : Type*) [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]

private def EquicontinuousSetoids : Set (Setoid X) :=
  {s : Setoid X |
    IsClosed {p : X × X | s p.1 p.2} ∧
    (∀ g : G, ∀ ⦃x y : X⦄, s x y → s (g • x) (g • y)) ∧
    ∀ hs : IsClosed {p : X × X | s p.1 p.2},
      ∀ hinv : ∀ g : G, ∀ ⦃x y : X⦄, s x y → s (g • x) (g • y),
      let _ : T2Space (Quotient s) := Setoid.t2Space_quotient_of_isClosed s hs
      let _ : UniformSpace (Quotient s) := uniformSpaceOfCompactR1
      @IsUniformEquicontinuous G (Quotient s) _ (quotientAction hinv).toSMul}

private lemma top_mem_equicontinuousSetoids : (⊤ : Setoid X) ∈ EquicontinuousSetoids G X := by
  refine ⟨isClosed_univ, fun _ _ _ _ ↦ trivial, fun hs hinv ↦ ?_⟩
  let _ : T2Space (Quotient (⊤ : Setoid X)) := Setoid.t2Space_quotient_of_isClosed ⊤ hs
  let _ : UniformSpace (Quotient (⊤ : Setoid X)) := uniformSpaceOfCompactR1
  let _ : MulAction G (Quotient (⊤ : Setoid X)) := quotientAction hinv
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  refine ⟨Set.univ, Filter.univ_mem, fun q₁ q₂ _ g ↦ ?_⟩
  have hsub : Subsingleton (Quotient (⊤ : Setoid X)) :=
    ⟨fun a b ↦ Quotient.inductionOn₂ a b fun _ _ ↦ Quotient.sound trivial⟩
  rw [Subsingleton.elim (g • q₁) (g • q₂)]
  exact refl_mem_uniformity hV

private lemma inf_mem_equicontinuousSetoids {s₁ s₂ : Setoid X}
    (hs₁ : s₁ ∈ EquicontinuousSetoids G X) (hs₂ : s₂ ∈ EquicontinuousSetoids G X) :
    s₁ ⊓ s₂ ∈ EquicontinuousSetoids G X := by
  have hcl : IsClosed {p : X × X | (s₁ ⊓ s₂) p.1 p.2} := hs₁.1.inter hs₂.1
  have hinv : ∀ g : G, ∀ ⦃x y : X⦄, (s₁ ⊓ s₂) x y → (s₁ ⊓ s₂) (g • x) (g • y) :=
    fun g _ _ h ↦ ⟨hs₁.2.1 g h.1, hs₂.2.1 g h.2⟩
  refine ⟨hcl, hinv, fun hcl' hinv' ↦ ?_⟩
  let _ : T2Space (Quotient s₁) := Setoid.t2Space_quotient_of_isClosed s₁ hs₁.1
  let _ : UniformSpace (Quotient s₁) := uniformSpaceOfCompactR1
  let _ : MulAction G (Quotient s₁) := quotientAction hs₁.2.1
  let _ : T2Space (Quotient s₂) := Setoid.t2Space_quotient_of_isClosed s₂ hs₂.1
  let _ : UniformSpace (Quotient s₂) := uniformSpaceOfCompactR1
  let _ : MulAction G (Quotient s₂) := quotientAction hs₂.2.1
  let _ : T2Space (Quotient (s₁ ⊓ s₂)) := Setoid.t2Space_quotient_of_isClosed (s₁ ⊓ s₂) hcl'
  let _ : UniformSpace (Quotient (s₁ ⊓ s₂)) := uniformSpaceOfCompactR1
  have heq₁ : IsUniformEquicontinuous G (Quotient s₁) := hs₁.2.2 hs₁.1 hs₁.2.1
  have heq₂ : IsUniformEquicontinuous G (Quotient s₂) := hs₂.2.2 hs₂.1 hs₂.2.1
  let φ : Quotient (s₁ ⊓ s₂) → Quotient s₁ × Quotient s₂ :=
    Quotient.lift (fun x ↦ (Quotient.mk s₁ x, Quotient.mk s₂ x))
      (fun _ _ h ↦ Prod.ext (Quotient.sound h.1) (Quotient.sound h.2))
  have hφ_cont : Continuous φ :=
    (continuous_quotient_mk'.prodMk continuous_quotient_mk').quotient_lift _
  have hφ_inj : Function.Injective φ := fun q₁ q₂ hq ↦ by
    induction q₁ using Quotient.inductionOn with
    | h x =>
      induction q₂ using Quotient.inductionOn with
      | h y => exact Quotient.sound ⟨Quotient.exact (congrArg Prod.fst hq),
          Quotient.exact (congrArg Prod.snd hq)⟩
  have hφ_emb : Topology.IsClosedEmbedding φ := hφ_cont.isClosedEmbedding hφ_inj
  have hφ_uc : UniformContinuous φ := CompactSpace.uniformContinuous_of_continuous hφ_cont
  have hφ_symm_uc : UniformContinuous (hφ_emb.isEmbedding.toHomeomorph).symm :=
    let _ : CompactSpace (Set.range φ) := isCompact_iff_compactSpace.mp (isCompact_range hφ_cont)
    CompactSpace.uniformContinuous_of_continuous (hφ_emb.isEmbedding.toHomeomorph).symm.continuous
  have hφ_ue : IsUniformEmbedding φ :=
    isUniformEmbedding_subtypeVal.comp
      ((hφ_emb.isEmbedding.toHomeomorph).toEquiv.isUniformEmbedding
        (CompactSpace.uniformContinuous_of_continuous (hφ_emb.isEmbedding.toHomeomorph).continuous)
        hφ_symm_uc)
  let _ : MulAction G (Quotient (s₁ ⊓ s₂)) := quotientAction hinv'
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  rw [← hφ_ue.isUniformInducing.comap_uniformity, Filter.mem_comap] at hV
  obtain ⟨W, hW, hWV⟩ := hV
  rw [uniformity_prod_eq_comap_prod, Filter.mem_comap] at hW
  obtain ⟨W', hW', hW'W⟩ := hW
  obtain ⟨U₁, hU₁, U₂, hU₂, hU₁₂⟩ := Filter.mem_prod_iff.mp hW'
  obtain ⟨V₁, hV₁, hV₁U⟩ := isUniformEquicontinuous_iff_entourage.mp heq₁ U₁ hU₁
  obtain ⟨V₂, hV₂, hV₂U⟩ := isUniformEquicontinuous_iff_entourage.mp heq₂ U₂ hU₂
  have hmem_prod :
      ((fun p : (Quotient s₁ × Quotient s₂) × (Quotient s₁ × Quotient s₂) ↦
        ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (V₁ ×ˢ V₂)) ∈
        𝓤 (Quotient s₁ × Quotient s₂) := by
    rw [uniformity_prod_eq_comap_prod]
    exact Filter.preimage_mem_comap (Filter.prod_mem_prod hV₁ hV₂)
  refine ⟨(Prod.map φ φ) ⁻¹' ((fun p : (Quotient s₁ × Quotient s₂) ×
        (Quotient s₁ × Quotient s₂) ↦ ((p.1.1, p.2.1), (p.1.2, p.2.2))) ⁻¹' (V₁ ×ˢ V₂)),
    hφ_uc hmem_prod, fun q₁ q₂ hq g ↦ hWV (hW'W (hU₁₂ ?_))⟩
  have hφ_smul : ∀ q : Quotient (s₁ ⊓ s₂),
      φ (g • q) = (g • (φ q).1, g • (φ q).2) := fun q ↦ by
    induction q using Quotient.inductionOn with | h _ => rfl
  change (((φ (g • q₁)).1, (φ (g • q₂)).1), ((φ (g • q₁)).2, (φ (g • q₂)).2)) ∈ U₁ ×ˢ U₂
  rw [hφ_smul q₁, hφ_smul q₂]
  exact Set.mk_mem_prod (hV₁U hq.1 g) (hV₂U hq.2 g)

/-- The canonical equivalence relation `maximalEquicontinuousSetoid G X` whose quotient is the
maximal equicontinuous factor of `(X, G)`: the infimum of all closed `G`-invariant equivalence
relations whose quotient action is uniformly equicontinuous. -/
public noncomputable def maximalEquicontinuousSetoid : Setoid X :=
  sInf (EquicontinuousSetoids G X)

/-- `maximalEquicontinuousSetoid G X` is `G`-invariant. -/
public theorem maximalEquicontinuousSetoid_invariant (g : G) ⦃x y : X⦄
    (h : maximalEquicontinuousSetoid G X x y) :
    maximalEquicontinuousSetoid G X (g • x) (g • y) := fun s hs ↦ hs.2.1 g (h s hs)

/-- `maximalEquicontinuousSetoid G X` is a closed equivalence relation on `X × X`. -/
public theorem isClosed_maximalEquicontinuousSetoid :
    IsClosed {p : X × X | maximalEquicontinuousSetoid G X p.1 p.2} := by
  have heq : {p : X × X | maximalEquicontinuousSetoid G X p.1 p.2} =
      ⋂ s ∈ EquicontinuousSetoids G X, {p : X × X | s p.1 p.2} := by
    ext ⟨x, y⟩; exact ⟨fun h ↦ Set.mem_iInter₂.mpr h, fun h s hs ↦ Set.mem_iInter₂.mp h s hs⟩
  rw [heq]
  exact isClosed_iInter fun s ↦ isClosed_iInter fun hs ↦ hs.1

/-- **The Maximal Equicontinuous Factor** `X_MEF` of a compact Hausdorff `G`-space `(X, G)`. -/
@[ext]
public structure MaximalEquicontinuousFactor where
  /-- Underlying equivalence class in `Quotient (maximalEquicontinuousSetoid G X)`. -/
  toQuotient : Quotient (maximalEquicontinuousSetoid G X)

@[instance_reducible]
private noncomputable def mefTop : TopologicalSpace (MaximalEquicontinuousFactor G X) :=
  TopologicalSpace.induced MaximalEquicontinuousFactor.toQuotient inferInstance

private noncomputable def mefEquivQuot :
    MaximalEquicontinuousFactor G X ≃ Quotient (maximalEquicontinuousSetoid G X) where
  toFun := MaximalEquicontinuousFactor.toQuotient
  invFun q := ⟨q⟩
  left_inv _ := rfl
  right_inv _ := rfl

private noncomputable def mefHomeoQuot :
    @Homeomorph (MaximalEquicontinuousFactor G X) (Quotient (maximalEquicontinuousSetoid G X))
      (mefTop G X) inferInstance :=
  let _ := mefTop G X
  { toEquiv := mefEquivQuot G X
    continuous_toFun := continuous_induced_dom
    continuous_invFun := continuous_induced_rng.mpr continuous_id }

private lemma compactSpace_mefTop :
    @CompactSpace (MaximalEquicontinuousFactor G X) (mefTop G X) :=
  let _ := mefTop G X; (mefHomeoQuot G X).symm.compactSpace

private lemma t2Space_mefTop :
    @T2Space (MaximalEquicontinuousFactor G X) (mefTop G X) :=
  let _ := mefTop G X
  let _ : T2Space (Quotient (maximalEquicontinuousSetoid G X)) :=
    Setoid.t2Space_quotient_of_isClosed _ (isClosed_maximalEquicontinuousSetoid G X)
  (mefHomeoQuot G X).symm.t2Space

/-- Canonical uniform structure on `MaximalEquicontinuousFactor G X` compatible with the quotient
topology. -/
public noncomputable instance MaximalEquicontinuousFactor.instUniformSpace :
    UniformSpace (MaximalEquicontinuousFactor G X) :=
  let _ : TopologicalSpace (MaximalEquicontinuousFactor G X) :=
    TopologicalSpace.induced MaximalEquicontinuousFactor.toQuotient inferInstance
  let e : MaximalEquicontinuousFactor G X ≃ₜ Quotient (maximalEquicontinuousSetoid G X) :=
    { toFun := MaximalEquicontinuousFactor.toQuotient
      invFun q := ⟨q⟩
      left_inv _ := rfl
      right_inv _ := rfl
      continuous_toFun := continuous_induced_dom
      continuous_invFun := continuous_induced_rng.mpr continuous_id }
  have _ : CompactSpace (MaximalEquicontinuousFactor G X) := e.symm.compactSpace
  have _ : T2Space (MaximalEquicontinuousFactor G X) :=
    let _ : T2Space (Quotient (maximalEquicontinuousSetoid G X)) :=
      Setoid.t2Space_quotient_of_isClosed _ (isClosed_maximalEquicontinuousSetoid G X)
    e.symm.t2Space
  let u : UniformSpace (MaximalEquicontinuousFactor G X) := uniformSpaceOfCompactR1
  u.replaceTopology (TopologicalSpace.ext_nhds fun x ↦
    (u.nhds_eq_comap_uniformity x).trans (@nhds_eq_comap_uniformity _ u x).symm)

private lemma toTopologicalSpace_instUniformSpace_eq :
    (@UniformSpace.toTopologicalSpace _ (MaximalEquicontinuousFactor.instUniformSpace G X)) =
      mefTop G X := rfl

/-- Compactness of `MaximalEquicontinuousFactor G X`. -/
public instance MaximalEquicontinuousFactor.instCompactSpace :
    CompactSpace (MaximalEquicontinuousFactor G X) := by
  rw [toTopologicalSpace_instUniformSpace_eq G X]; exact compactSpace_mefTop G X

/-- Hausdorff separation of `MaximalEquicontinuousFactor G X`. -/
public instance MaximalEquicontinuousFactor.instT2Space :
    T2Space (MaximalEquicontinuousFactor G X) := by
  rw [toTopologicalSpace_instUniformSpace_eq G X]; exact t2Space_mefTop G X

/-- Nonemptiness of `MaximalEquicontinuousFactor G X` when `X` is nonempty. -/
public instance MaximalEquicontinuousFactor.instNonempty [Nonempty X] :
    Nonempty (MaximalEquicontinuousFactor G X) :=
  ⟨⟨Quotient.mk _ (Classical.arbitrary X)⟩⟩

/-- Canonical `G`-action on `MaximalEquicontinuousFactor G X`. -/
public noncomputable instance MaximalEquicontinuousFactor.instMulAction :
    MulAction G (MaximalEquicontinuousFactor G X) where
  smul g x := ⟨(quotientAction (maximalEquicontinuousSetoid_invariant G X)).toSMul.smul g
    x.toQuotient⟩
  one_smul x := MaximalEquicontinuousFactor.ext
    ((quotientAction (maximalEquicontinuousSetoid_invariant G X)).one_smul x.toQuotient)
  mul_smul g h x := MaximalEquicontinuousFactor.ext
    ((quotientAction (maximalEquicontinuousSetoid_invariant G X)).mul_smul g h x.toQuotient)

/-- Continuity of translations on `MaximalEquicontinuousFactor G X`. -/
public instance MaximalEquicontinuousFactor.instContinuousConstSMul [ContinuousConstSMul G X] :
    ContinuousConstSMul G (MaximalEquicontinuousFactor G X) where
  continuous_const_smul g := by
    let _ := continuousConstSMul_quotient (maximalEquicontinuousSetoid_invariant G X)
    rw [toTopologicalSpace_instUniformSpace_eq G X]
    exact continuous_induced_rng.mpr ((continuous_const_smul g).comp continuous_induced_dom)

/-- Minimality of `MaximalEquicontinuousFactor G X` when `(X, G)` is minimal. -/
public instance MaximalEquicontinuousFactor.instIsMinimal [MulAction.IsMinimal G X] :
    MulAction.IsMinimal G (MaximalEquicontinuousFactor G X) := by
  let _ : MulAction G (Quotient (maximalEquicontinuousSetoid G X)) :=
    quotientAction (maximalEquicontinuousSetoid_invariant G X)
  have _ : MulAction.IsMinimal G (Quotient (maximalEquicontinuousSetoid G X)) :=
    isMinimal_quotient (maximalEquicontinuousSetoid_invariant G X)
  have he : @Continuous _ _ inferInstance (mefTop G X) (mefEquivQuot G X).symm :=
    let _ := mefTop G X; continuous_induced_rng.mpr continuous_id
  rw [← toTopologicalSpace_instUniformSpace_eq G X] at he
  exact MulAction.IsMinimal.of_surjective_equivariant (M := G) (N := G) (φ := id)
    he (mefEquivQuot G X).symm.surjective fun _ _ ↦ rfl

/-- The canonical projection `X → MaximalEquicontinuousFactor G X`. -/
public noncomputable def maximalEquicontinuousFactorMk (x : X) :
    MaximalEquicontinuousFactor G X :=
  ⟨Quotient.mk (maximalEquicontinuousSetoid G X) x⟩

/-- Continuity of `MulAction.maximalEquicontinuousFactorMk`. -/
public theorem continuous_maximalEquicontinuousFactorMk :
    Continuous (maximalEquicontinuousFactorMk G X) := by
  rw [toTopologicalSpace_instUniformSpace_eq G X]
  exact continuous_induced_rng.mpr continuous_quotient_mk'

/-- Surjectivity of `MulAction.maximalEquicontinuousFactorMk`. -/
public theorem surjective_maximalEquicontinuousFactorMk :
    Function.Surjective (maximalEquicontinuousFactorMk G X) := by
  rintro ⟨q⟩; obtain ⟨x, rfl⟩ := Quotient.mk_surjective q; exact ⟨x, rfl⟩

/-- `G`-equivariance of `MulAction.maximalEquicontinuousFactorMk`. -/
@[simp]
public theorem maximalEquicontinuousFactorMk_smul (g : G) (x : X) :
    maximalEquicontinuousFactorMk G X (g • x) = g • maximalEquicontinuousFactorMk G X x := by
  rfl

/-- Uniform equicontinuity of `MaximalEquicontinuousFactor G X`. -/
public instance MaximalEquicontinuousFactor.instIsUniformEquicontinuous :
    IsUniformEquicontinuous G (MaximalEquicontinuousFactor G X) := by
  let Q := MaximalEquicontinuousFactor G X
  let mk := maximalEquicontinuousFactorMk G X
  have hmk_c : Continuous mk := continuous_maximalEquicontinuousFactorMk G X
  have hmk_s : Function.Surjective mk := surjective_maximalEquicontinuousFactorMk G X
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  obtain ⟨W, ⟨hW, hWo⟩, hWV⟩ := uniformity_hasBasis_open.mem_iff.mp hV
  let preW : Set (X × X) := (Prod.map mk mk) ⁻¹' W
  have hpreW_o : IsOpen preW := hWo.preimage (hmk_c.prodMap hmk_c)
  have hsub : (⋂ s ∈ EquicontinuousSetoids G X, {p : X × X | s p.1 p.2}) ⊆ preW := by
    intro ⟨x, y⟩ hxy
    have heq : mk x = mk y := MaximalEquicontinuousFactor.ext
      (Quotient.sound fun s hs ↦ Set.mem_iInter₂.mp hxy s hs)
    rw [Set.mem_preimage, Prod.map_apply, heq]
    exact refl_mem_uniformity hW
  have hcover : preWᶜ ⊆ ⋃ s : ↥(EquicontinuousSetoids G X), ({p : X × X | s.val p.1 p.2})ᶜ := by
    intro p hp; by_contra hnot; apply hp
    refine hsub (Set.mem_iInter₂.mpr fun s hs ↦ ?_)
    by_contra hpnot; exact hnot (Set.mem_iUnion.mpr ⟨⟨s, hs⟩, hpnot⟩)
  obtain ⟨t, ht⟩ := hpreW_o.isClosed_compl.isCompact.elim_finite_subcover
    (fun s : ↥(EquicontinuousSetoids G X) ↦ ({p : X × X | s.val p.1 p.2})ᶜ)
    (fun s ↦ s.property.1.isOpen_compl) hcover
  have hfin_inf : ∀ F : Finset ↥(EquicontinuousSetoids G X),
      F.inf Subtype.val ∈ EquicontinuousSetoids G X := fun F ↦ by
    induction F using Finset.cons_induction with
    | empty => rw [Finset.inf_empty]; exact top_mem_equicontinuousSetoids G X
    | cons a s _ ih =>
      rw [Finset.inf_cons]; exact inf_mem_equicontinuousSetoids G X a.property ih
  let s₀ : Setoid X := t.inf Subtype.val
  have hs₀ : s₀ ∈ EquicontinuousSetoids G X := hfin_inf t
  have hs₀_sub : {p : X × X | s₀ p.1 p.2} ⊆ preW := by
    intro p hp; by_contra hp_not
    obtain ⟨s, hst, hps⟩ := Set.mem_iUnion₂.mp (ht hp_not)
    exact hps ((Finset.inf_le (f := Subtype.val) hst : s₀ ≤ s.val) hp)
  let _ : T2Space (Quotient s₀) := Setoid.t2Space_quotient_of_isClosed s₀ hs₀.1
  let _ : UniformSpace (Quotient s₀) := uniformSpaceOfCompactR1
  let _ : MulAction G (Quotient s₀) := quotientAction hs₀.2.1
  let π₀ : Q → Quotient s₀ := fun q ↦
    Quotient.lift (s := maximalEquicontinuousSetoid G X) (Quotient.mk s₀)
      (fun _ _ h ↦ Quotient.sound (h s₀ hs₀)) q.toQuotient
  have hπ₀_c : Continuous π₀ := by
    have hq_c : @Continuous _ _ (mefTop G X) inferInstance π₀ :=
      ((continuous_quotient_mk').quotient_lift (s := maximalEquicontinuousSetoid G X)
        (fun _ _ h ↦ Quotient.sound (h s₀ hs₀))).comp
        (let _ := mefTop G X; continuous_induced_dom)
    rwa [← toTopologicalSpace_instUniformSpace_eq G X] at hq_c
  have hπ₀_smul : ∀ (g : G) (q : Q), π₀ (g • q) = g • π₀ q := fun g q ↦ by
    obtain ⟨x, rfl⟩ := hmk_s q; rfl
  let K : Set (Quotient s₀ × Quotient s₀) := (Prod.map π₀ π₀) '' Wᶜ
  have hK_cl : IsClosed K := (hWo.isClosed_compl.isCompact.image (hπ₀_c.prodMap hπ₀_c)).isClosed
  have hK_diag : Disjoint K (Set.diagonal (Quotient s₀)) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨⟨q₁, q₂⟩, hqW, rfl⟩ hdiag
    obtain ⟨x₁, rfl⟩ := hmk_s q₁; obtain ⟨x₂, rfl⟩ := hmk_s q₂
    have heq : Quotient.mk s₀ x₁ = Quotient.mk s₀ x₂ := Set.mem_diagonal_iff.mp hdiag
    exact hqW (hs₀_sub (Quotient.exact heq : (x₁, x₂) ∈ {p : X × X | s₀ p.1 p.2}))
  let U₀ : Set (Quotient s₀ × Quotient s₀) := Kᶜ
  have hU₀_mem : U₀ ∈ 𝓤 (Quotient s₀) := by
    rw [← nhdsSet_diagonal_eq_uniformity]
    exact hK_cl.isOpen_compl.mem_nhdsSet.mpr fun z hz ↦ hK_diag.notMem_of_mem_right hz
  have hU₀_pre : (Prod.map π₀ π₀) ⁻¹' U₀ ⊆ W := fun ⟨q₁, q₂⟩ hq ↦ by
    by_contra hqW; exact hq ⟨(q₁, q₂), hqW, rfl⟩
  have heq₀ : IsUniformEquicontinuous G (Quotient s₀) := hs₀.2.2 hs₀.1 hs₀.2.1
  obtain ⟨δ₀, hδ₀, hδ₀_U⟩ := isUniformEquicontinuous_iff_entourage.mp heq₀ U₀ hU₀_mem
  have hπ₀_uc : UniformContinuous π₀ := CompactSpace.uniformContinuous_of_continuous hπ₀_c
  refine ⟨(Prod.map π₀ π₀) ⁻¹' δ₀, hπ₀_uc hδ₀, fun q₁ q₂ hq g ↦ hWV (hU₀_pre ?_)⟩
  rw [Set.mem_preimage, Prod.map_apply, hπ₀_smul g q₁, hπ₀_smul g q₂]
  exact hδ₀_U hq g

end MaximalEquicontinuousFactor

section Lift

variable {G X : Type*} [Group G] [TopologicalSpace X] [CompactSpace X] [T2Space X] [MulAction G X]

private lemma ker_mem_equicontinuousSetoids {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y}
    (hπc : Continuous π) (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    Setoid.ker π ∈ EquicontinuousSetoids G X := by
  have hcl : IsClosed {p : X × X | Setoid.ker π p.1 p.2} :=
    isClosed_eq (hπc.comp continuous_fst) (hπc.comp continuous_snd)
  have hinv : ∀ g : G, ∀ ⦃x y : X⦄, Setoid.ker π x y → Setoid.ker π (g • x) (g • y) := by
    intro g x y h; change π (g • x) = π (g • y); rw [hπeq g x, hπeq g y, h]
  refine ⟨hcl, hinv, fun hcl' hinv' ↦ ?_⟩
  let _ : T2Space (Quotient (Setoid.ker π)) := Setoid.t2Space_quotient_of_isClosed _ hcl'
  let _ : UniformSpace (Quotient (Setoid.ker π)) := uniformSpaceOfCompactR1
  let _ : MulAction G (Quotient (Setoid.ker π)) := quotientAction hinv'
  let q_to_range : Quotient (Setoid.ker π) → Set.range π :=
    Quotient.lift (Set.rangeFactorization π) fun _ _ h ↦ Subtype.ext h
  have hqr_cont : Continuous q_to_range := (hπc.subtype_mk _).quotient_lift _
  have hqr_bij : Function.Bijective q_to_range := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨_, x, rfl⟩ ↦ ⟨Quotient.mk (Setoid.ker π) x, rfl⟩⟩
    induction a using Quotient.inductionOn with
    | h x =>
      induction b using Quotient.inductionOn with
      | h y => exact Quotient.sound (congrArg Subtype.val hab)
  let _ : CompactSpace (Set.range π) := isCompact_iff_compactSpace.mp (isCompact_range hπc)
  let e : Quotient (Setoid.ker π) ≃ₜ Set.range π :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective q_to_range hqr_bij) hqr_cont
  have he_uc : UniformContinuous e := CompactSpace.uniformContinuous_of_continuous e.continuous
  have he_symm_uc : UniformContinuous e.symm :=
    CompactSpace.uniformContinuous_of_continuous e.symm.continuous
  let f : Quotient (Setoid.ker π) → Y := fun q ↦ (e q).val
  have hf_uc : UniformContinuous f := uniformContinuous_subtypeVal.comp he_uc
  have hf_smul : ∀ (g : G) (q : Quotient (Setoid.ker π)), f (g • q) = g • f q := fun g q ↦ by
    induction q using Quotient.inductionOn with | h x => exact hπeq g x
  rw [isUniformEquicontinuous_iff_entourage]
  intro V hV
  have heV : (Prod.map (e : Quotient (Setoid.ker π) → Set.range π) e) ⁻¹'
      ((Prod.map e.symm e.symm) ⁻¹' V) ⊆ V := fun ⟨_, _⟩ h ↦ by
    simpa [Prod.map_apply] using h
  have hmem_range : (Prod.map e.symm e.symm) ⁻¹' V ∈ 𝓤 (Set.range π) := he_symm_uc hV
  rw [uniformity_subtype, Filter.mem_comap] at hmem_range
  obtain ⟨U_Y, hU_Y, hU_sub⟩ := hmem_range
  obtain ⟨δ_Y, hδ_Y, hδ_U⟩ := isUniformEquicontinuous_iff_entourage.mp
    (inferInstance : IsUniformEquicontinuous G Y) U_Y hU_Y
  refine ⟨(Prod.map f f) ⁻¹' δ_Y, hf_uc hδ_Y, fun q₁ q₂ hq g ↦ heV (hU_sub ?_)⟩
  change (f (g • q₁), f (g • q₂)) ∈ U_Y
  rw [hf_smul g q₁, hf_smul g q₂]
  exact hδ_U hq g

/-- Universal property of `MaximalEquicontinuousFactor`: every continuous `G`-equivariant map
`π : X → Y` into a Hausdorff uniformly equicontinuous `G`-space factors uniquely through
`maximalEquicontinuousFactorMk G X`. -/
public noncomputable def maximalEquicontinuousFactorLift {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y}
    (hπc : Continuous π) (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    MaximalEquicontinuousFactor G X → Y :=
  fun q ↦ Quotient.lift (s := maximalEquicontinuousSetoid G X) π
    (fun _ _ h ↦ h (Setoid.ker π) (ker_mem_equicontinuousSetoids hπc hπeq)) q.toQuotient

/-- Evaluation of `MulAction.maximalEquicontinuousFactorLift` on canonical projections. -/
@[simp]
public theorem maximalEquicontinuousFactorLift_apply {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y} (hπc : Continuous π)
    (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) (x : X) :
    maximalEquicontinuousFactorLift hπc hπeq (maximalEquicontinuousFactorMk G X x) = π x := by
  rfl

/-- Composition factorization law `lift ∘ mk = π` for `MaximalEquicontinuousFactor`. -/
public theorem maximalEquicontinuousFactorLift_comp {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y} (hπc : Continuous π)
    (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    maximalEquicontinuousFactorLift hπc hπeq ∘ maximalEquicontinuousFactorMk G X = π := by
  ext x; rfl

/-- Continuity of `MulAction.maximalEquicontinuousFactorLift`. -/
public theorem continuous_maximalEquicontinuousFactorLift {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y}
    (hπc : Continuous π) (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    Continuous (maximalEquicontinuousFactorLift hπc hπeq) := by
  have hc : @Continuous _ _ (mefTop G X) inferInstance
      (maximalEquicontinuousFactorLift hπc hπeq) :=
    (hπc.quotient_lift _).comp
      (let _ := mefTop G X; continuous_induced_dom (f := MaximalEquicontinuousFactor.toQuotient))
  rwa [← toTopologicalSpace_instUniformSpace_eq G X] at hc

/-- `G`-equivariance of `MulAction.maximalEquicontinuousFactorLift`. -/
public theorem maximalEquicontinuousFactorLift_smul {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y} (hπc : Continuous π)
    (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) (g : G)
    (q : MaximalEquicontinuousFactor G X) :
    maximalEquicontinuousFactorLift hπc hπeq (g • q) =
      g • maximalEquicontinuousFactorLift hπc hπeq q := by
  obtain ⟨x, rfl⟩ := surjective_maximalEquicontinuousFactorMk G X q
  rw [← maximalEquicontinuousFactorMk_smul, maximalEquicontinuousFactorLift_apply,
    maximalEquicontinuousFactorLift_apply, hπeq]

/-- Uniqueness of the universal factor map out of `MaximalEquicontinuousFactor G X`. -/
public theorem maximalEquicontinuousFactorLift_unique {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y}
    (hπc : Continuous π) (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x)
    {ψ : MaximalEquicontinuousFactor G X → Y}
    (hψ : ∀ x : X, ψ (maximalEquicontinuousFactorMk G X x) = π x) :
    ψ = maximalEquicontinuousFactorLift hπc hπeq := by
  ext q
  obtain ⟨x, rfl⟩ := surjective_maximalEquicontinuousFactorMk G X q
  exact (hψ x).trans (maximalEquicontinuousFactorLift_apply hπc hπeq x).symm

/-- Surjectivity of `MulAction.maximalEquicontinuousFactorLift` whenever `π` is surjective. -/
public theorem surjective_maximalEquicontinuousFactorLift {Y : Type*} [UniformSpace Y] [T2Space Y]
    [MulAction G Y] [IsUniformEquicontinuous G Y] {π : X → Y}
    (hπc : Continuous π) (hπs : Function.Surjective π)
    (hπeq : ∀ g : G, ∀ x : X, π (g • x) = g • π x) :
    Function.Surjective (maximalEquicontinuousFactorLift hπc hπeq) := by
  intro y; obtain ⟨x, rfl⟩ := hπs y; exact ⟨maximalEquicontinuousFactorMk G X x, rfl⟩

end Lift

end MulAction
