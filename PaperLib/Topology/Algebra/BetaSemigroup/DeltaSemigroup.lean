module

public import PaperLib.Topology.Algebra.BetaSemigroup.Basic
public import PaperLib.Topology.Algebra.BetaSemigroup.PartialSemigroup

import Mathlib.Order.SuccPred.PNat

/-!
# The Stone–Čech Semigroup `δS` and Combinatorial Size in Partial Semigroups

This module develops the Stone–Čech subsemigroup `PaperLib.PartialSemigroup.delta` (`δS`), the
unique partial operation extension `PaperLib.PartialSemigroup.extendOp`, and central, `č`-syndetic,
and syndetic subsets of partial semigroups:

1. **The Stone–Čech semigroup `δS` and unique extension**: the closed compact subspace
   `PaperLib.PartialSemigroup.delta`, nonemptiness for adequate partial semigroups, unique
   operation extension `PaperLib.PartialSemigroup.extendOp` on
   `PaperLib.PartialSemigroup.extensionDomain S`, left action
   `PaperLib.PartialSemigroup.smulUltrafilter`, ultrafilter product
   `PaperLib.PartialSemigroup.betaMulDelta`, compact Hausdorff right topological semigroup structure
   on `delta S`, and topological semigroup isomorphism `delta S ≃* Ultrafilter S` for total
   semigroups.
2. **Central, `č`-syndetic, and syndetic subsets and McLeod's separation**:
   `PaperLib.PartialSemigroup.IsCentral`, `PaperLib.PartialSemigroup.IsCSyndetic`,
   `PaperLib.PartialSemigroup.IsSyndetic`, ultrafilter characterization of `č`-syndeticity,
   implication `IsSyndetic → IsCSyndetic`, total-semigroup equivalences, and McLeod's separation
   witness on `PaperLib.PartialSemigroup.NonemptyFinset ℕ+`.

## Main definitions

- `PaperLib.PartialSemigroup.delta`, `PaperLib.PartialSemigroup.extensionDomain`,
  `PaperLib.PartialSemigroup.extendOp`, `PaperLib.PartialSemigroup.smulUltrafilter`,
  `PaperLib.PartialSemigroup.betaMulDelta`, `PaperLib.PartialSemigroup.deltaMulEquiv`,
  `PaperLib.PartialSemigroup.deltaHomeomorph`.
- `PaperLib.PartialSemigroup.IsCentral`, `PaperLib.PartialSemigroup.IsCSyndetic`,
  `PaperLib.PartialSemigroup.IsSyndetic`.

## Main results

- `PaperLib.PartialSemigroup.isClosed_delta`, `PaperLib.PartialSemigroup.isCompact_delta`,
  `PaperLib.PartialSemigroup.nonempty_delta`, `PaperLib.PartialSemigroup.existsUnique_extendOp`.
- `PaperLib.PartialSemigroup.isCSyndetic_iff_delta_subset`,
  `PaperLib.PartialSemigroup.IsSyndetic.isCSyndetic`,
  `PaperLib.PartialSemigroup.isCentral_iff_exists_isMinimalIdempotentElem`,
  `PaperLib.PartialSemigroup.isCentral_iff_exists_mem_minimalIdeal_ultrafilter`,
  `PaperLib.PartialSemigroup.isSyndetic_iff_isSyndeticSet`,
  `PaperLib.PartialSemigroup.exists_isAdequate_isCSyndetic_not_isSyndetic`.

## References

- N. Hindman and D. Strauss, *Algebra in the Stone–Čech Compactification*, 2nd ed., De Gruyter,
  Berlin, 2011. DOI: `10.1515/9783110258356`.
- V. Bergelson, A. Blass, and N. Hindman, *Partition Theorems for Spaces of Variable Words*,
  Proc. London Math. Soc. (3) 68 (1994), 449–476. DOI: `10.1112/plms/s3-68.3.449`.
- A. Ghosh and N. Hindman, *Combinatorially rich sets in partial semigroups*, Topology Appl. 369
  (2025), 109406. DOI: `10.1016/j.topol.2025.109406`.
- P. Debnath, S. Goswami, and S. K. Patra, *Dynamical characterization of central sets in adequate
  partial semigroups*, Indag. Math. 37 (2026), no. 5, 1834–1848.
  DOI: `10.1016/j.indag.2026.02.002`.
-/

public section

open Filter Set Topology

namespace PaperLib

namespace PartialSemigroup

/-! ### 1. The Stone–Čech Semigroup `δS` and Unique Operation Extension -/

section DeltaAndOperations

variable (S : Type*) [PartialSemigroup S] in
/-- The distinguished Stone–Čech subset `delta S = {p : Ultrafilter S | ∀ x : S, phi x ∈ p}` of
ultrafilters concentrating on every right-domain `phi x`. -/
@[expose] def delta : Set (Ultrafilter S) := {p : Ultrafilter S | ∀ x : S, phi x ∈ p}

variable (S : Type*) [PartialSemigroup S] in
/-- Definitional unfolding of `PaperLib.PartialSemigroup.delta`. -/
theorem delta_def : delta S = {p : Ultrafilter S | ∀ x : S, phi x ∈ p} := rfl

section DeltaCore

variable {S : Type*} [PartialSemigroup S]

/-- Membership characterization for `PaperLib.PartialSemigroup.delta`. -/
@[grind =]
theorem mem_delta_iff {p : Ultrafilter S} : p ∈ delta S ↔ ∀ x : S, phi x ∈ p := Iff.rfl

/-- Characterization of `delta S` as the intersection of closures `closure (pure '' phi x)`. -/
theorem delta_eq_iInter_closure_phi :
    delta S = ⋂ x : S, closure ((pure : S → Ultrafilter S) '' phi x) := by
  ext p
  simp only [mem_delta_iff, Set.mem_iInter, Ultrafilter.closure_image_pure_eq, Set.mem_ofPred_eq]

/-- Characterization of `delta S` via finite common right-domains `sigma H`. -/
theorem delta_eq_iInter_sigma :
    delta S = ⋂ H : Finset S, {p : Ultrafilter S | sigma H ∈ p} := by
  ext p
  simp only [mem_delta_iff, Set.mem_iInter, Set.mem_ofPred_eq]
  refine ⟨fun h H ↦ ?_, fun h x ↦ ?_⟩
  · rw [sigma_def]
    exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ h s
  · simpa only [sigma_singleton] using h {x}

/-- Characterization of `delta S` via closures of `sigma H` over nonempty finite subsets
`H : Finset S`. -/
theorem delta_eq_biInter_closure_sigma :
    delta S = ⋂ (H : Finset S) (_ : H.Nonempty),
      closure ((pure : S → Ultrafilter S) '' sigma H) := by
  ext p
  simp only [mem_delta_iff, Set.mem_iInter, Ultrafilter.closure_image_pure_eq, Set.mem_ofPred_eq]
  refine ⟨fun h H _ ↦ ?_, fun h x ↦ ?_⟩
  · rw [sigma_def]
    exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ h s
  · simpa only [sigma_singleton] using h {x} (Finset.singleton_nonempty x)

end DeltaCore

/-- `PaperLib.PartialSemigroup.delta S` is closed in `Ultrafilter S`. -/
theorem isClosed_delta (S : Type*) [PartialSemigroup S] : IsClosed (delta S) := by
  rw [delta_eq_iInter_closure_phi]
  exact isClosed_iInter fun _ ↦ isClosed_closure

/-- `PaperLib.PartialSemigroup.delta S` is compact in `Ultrafilter S`. -/
theorem isCompact_delta (S : Type*) [PartialSemigroup S] : IsCompact (delta S) :=
  (isClosed_delta S).isCompact

section DeltaAndExtension

variable {S : Type*} [PartialSemigroup S]

/-- `delta S` is a compact topological space under the subspace topology. -/
instance instCompactSpaceDelta : CompactSpace (delta S) :=
  isCompact_iff_compactSpace.mp (isCompact_delta S)

/-- Whenever `S` is adequate, `delta S` is nonempty. -/
theorem nonempty_delta [IsAdequate S] : (delta S).Nonempty := by
  classical
  have _ : Nonempty S := IsAdequate.nonempty S
  let 𝒜 : Set (Set S) := Set.range (phi : S → Set S)
  have hFIP : Set.HasFiniteIntersectionProp 𝒜 := by
    intro T _ hT
    let pick : Set S → S := fun B ↦
      if hB : B ∈ 𝒜 then Classical.choose hB else Classical.arbitrary S
    obtain ⟨y, hy⟩ := IsAdequate.sigma_nonempty (T.image pick)
    refine ⟨y, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
    have hB : B ∈ 𝒜 := hT hBT
    have hspec : phi (pick B) = B := by
      dsimp only [pick]; split_ifs; exact Classical.choose_spec hB
    rw [← hspec]
    exact mem_sigma_iff.mp hy (pick B) (Finset.mem_image_of_mem pick hBT)
  obtain ⟨p, hp⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
  exact ⟨p, fun x ↦ hp (phi x) ⟨x, rfl⟩⟩

/-- Whenever `S` is adequate, the subtype `delta S` is nonempty. -/
instance instNonemptyDelta [IsAdequate S] : Nonempty (delta S) :=
  nonempty_delta.to_subtype

variable (S) in
/-- The domain `(⋃ x : S, {pure x} ×ˢ {q | phi x ∈ q}) ∪ (Set.univ ×ˢ delta S)` on which the
partial operation extends uniquely to `Ultrafilter S`. -/
@[expose] def extensionDomain : Set (Ultrafilter S × Ultrafilter S) :=
  (⋃ x : S, {(pure x : Ultrafilter S)} ×ˢ {q : Ultrafilter S | phi x ∈ q}) ∪
    (Set.univ ×ˢ delta S)

variable (S) in
/-- Definitional unfolding of `PaperLib.PartialSemigroup.extensionDomain`. -/
theorem extensionDomain_def :
    extensionDomain S =
      (⋃ x : S, {(pure x : Ultrafilter S)} ×ˢ {q : Ultrafilter S | phi x ∈ q}) ∪
        (Set.univ ×ˢ delta S) := rfl

/-- Membership characterization for `PaperLib.PartialSemigroup.extensionDomain`. -/
@[grind =]
theorem mem_extensionDomain_iff {pq : Ultrafilter S × Ultrafilter S} :
    pq ∈ extensionDomain S ↔
      (∃ x : S, pq.1 = pure x ∧ phi x ∈ pq.2) ∨ pq.2 ∈ delta S := by
  simp only [extensionDomain, Set.mem_union, Set.mem_iUnion, Set.mem_prod,
    Set.mem_singleton_iff, Set.mem_univ, true_and, Set.mem_ofPred_eq]

/-- The canonical partial operation extension `extensionDomain S → Ultrafilter S`. -/
@[expose] def extendOp (pq : extensionDomain S) : Ultrafilter S :=
  let hpq : {x : S | phi x ∈ pq.val.2} ∈ pq.val.1 := by
    rcases mem_extensionDomain_iff.mp pq.property with ⟨x, h1, h2⟩ | hdelta
    · rw [h1]; exact Ultrafilter.mem_pure.mpr h2
    · exact Filter.mem_of_superset Filter.univ_mem fun x _ ↦ hdelta x
  let f : Filter S :=
    { sets := {A : Set S | {x : S | leftPreimage x A ∈ pq.val.2} ∈ pq.val.1}
      univ_sets := by simpa only [Set.mem_ofPred_eq, leftPreimage_univ] using hpq
      sets_of_superset := fun {A B} hA hAB ↦
        Filter.mem_of_superset hA fun x hx ↦ Filter.mem_of_superset hx (leftPreimage_mono x hAB)
      inter_sets := fun {A B} hA hB ↦ by
        have hinter : {x : S | leftPreimage x (A ∩ B) ∈ pq.val.2} =
            {x : S | leftPreimage x A ∈ pq.val.2} ∩ {x : S | leftPreimage x B ∈ pq.val.2} := by
          ext x
          simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, leftPreimage_inter]
          exact Filter.inter_mem_iff
        change {x : S | leftPreimage x (A ∩ B) ∈ pq.val.2} ∈ pq.val.1
        rw [hinter]
        exact Filter.inter_mem hA hB }
  have _ : f.NeBot := Filter.neBot_iff.mpr fun hbot ↦ by
    have hempty : ∅ ∈ f := hbot ▸ Filter.mem_bot
    change {x : S | leftPreimage x ∅ ∈ pq.val.2} ∈ pq.val.1 at hempty
    have hset : {x : S | leftPreimage x ∅ ∈ pq.val.2} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, leftPreimage_empty, Set.mem_empty_iff_false, iff_false]
      exact Ultrafilter.empty_notMem
    rw [hset] at hempty
    exact Ultrafilter.empty_notMem hempty
  Ultrafilter.ofComplNotMemIff f fun A ↦ by
    change {x : S | leftPreimage x Aᶜ ∈ pq.val.2} ∉ pq.val.1 ↔
      {x : S | leftPreimage x A ∈ pq.val.2} ∈ pq.val.1
    rw [← Ultrafilter.compl_mem_iff_notMem]
    have heq : {x : S | leftPreimage x Aᶜ ∈ pq.val.2}ᶜ ∩ {x : S | phi x ∈ pq.val.2} =
        {x : S | leftPreimage x A ∈ pq.val.2} ∩ {x : S | phi x ∈ pq.val.2} := by
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_ofPred_eq, leftPreimage_compl]
      refine and_congr_left fun hphi ↦ ?_
      have hdiff : phi x \ leftPreimage x A ∈ pq.val.2 ↔ leftPreimage x A ∉ pq.val.2 := by
        rw [Set.sdiff_eq]
        exact ⟨fun h hA ↦ Ultrafilter.empty_notMem ((Set.compl_inter_self (leftPreimage x A)) ▸
            Filter.inter_mem (Filter.mem_of_superset h Set.inter_subset_right) hA),
          fun hnot ↦ Filter.inter_mem hphi (Ultrafilter.compl_mem_iff_notMem.mpr hnot)⟩
      rw [hdiff, not_not]
    constructor <;> intro h
    · exact Filter.mem_of_superset (heq ▸ Filter.inter_mem h hpq) Set.inter_subset_left
    · exact Filter.mem_of_superset (heq.symm ▸ Filter.inter_mem h hpq) Set.inter_subset_left

/-- Membership characterization for `PaperLib.PartialSemigroup.extendOp`. -/
@[simp]
theorem mem_extendOp_iff {pq : extensionDomain S} {A : Set S} :
    A ∈ extendOp pq ↔ {x : S | leftPreimage x A ∈ pq.val.2} ∈ pq.val.1 := Iff.rfl

/-- `extendOp` agrees with `pmulOfMemPhi` on principal pairs `(pure x, pure y)` with `y ∈ phi x`.
-/
@[simp]
theorem extendOp_pure_pure {x y : S} (hy : y ∈ phi x)
    (hmem : ((pure x : Ultrafilter S), (pure y : Ultrafilter S)) ∈ extensionDomain S :=
      mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, Ultrafilter.mem_pure.mpr hy⟩)) :
    extendOp ⟨(pure x, pure y), hmem⟩ = pure (pmulOfMemPhi hy) := by
  ext A
  simp only [mem_extendOp_iff, Ultrafilter.mem_pure, Set.mem_ofPred_eq, mem_leftPreimage_iff]
  exact ⟨fun ⟨_, hA⟩ ↦ hA, fun hA ↦ ⟨hy, hA⟩⟩

/-- Left action `x ⬝ q` of an element `x : S` on an ultrafilter `q` satisfying `phi x ∈ q`. -/
@[expose] def smulUltrafilter (x : S) (q : Ultrafilter S) (hq : phi x ∈ q) : Ultrafilter S :=
  extendOp ⟨(pure x, q), mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, hq⟩)⟩

/-- Membership characterization for `PaperLib.PartialSemigroup.smulUltrafilter`. -/
@[simp, grind =]
theorem mem_smulUltrafilter_iff {x : S} {q : Ultrafilter S} (hq : phi x ∈ q) {A : Set S} :
    A ∈ smulUltrafilter x q hq ↔ leftPreimage x A ∈ q := by
  change {y : S | leftPreimage y A ∈ q} ∈ (pure x : Ultrafilter S) ↔ leftPreimage x A ∈ q
  exact Ultrafilter.mem_pure

/-- Left action by `x : S` is continuous on `{q : Ultrafilter S | phi x ∈ q}`. -/
@[continuity, fun_prop]
theorem continuous_smulUltrafilter (x : S) :
    Continuous (fun q : {q : Ultrafilter S | phi x ∈ q} ↦ smulUltrafilter x q.val q.property) := by
  refine ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun A ↦ ?_
  have hpre : (fun q : {q : Ultrafilter S | phi x ∈ q} ↦ smulUltrafilter x q.val q.property) ⁻¹'
      {u : Ultrafilter S | A ∈ u} =
      Subtype.val ⁻¹' {q : Ultrafilter S | leftPreimage x A ∈ q} := by
    ext q; simp only [Set.mem_preimage, Set.mem_ofPred_eq, mem_smulUltrafilter_iff]
  rw [hpre]
  exact (ultrafilter_isOpen_basic (leftPreimage x A)).preimage continuous_subtypeVal

/-- Product `p ⋆ q` of any ultrafilter `p : Ultrafilter S` with `q : delta S`. -/
@[expose] def betaMulDelta (p : Ultrafilter S) (q : delta S) : Ultrafilter S :=
  extendOp ⟨(p, q.val), mem_extensionDomain_iff.mpr (Or.inr q.property)⟩

/-- Membership characterization for `PaperLib.PartialSemigroup.betaMulDelta`. -/
@[simp, grind =]
theorem mem_betaMulDelta_iff {p : Ultrafilter S} {q : delta S} {A : Set S} :
    A ∈ betaMulDelta p q ↔ {x : S | leftPreimage x A ∈ q.val} ∈ p := Iff.rfl

/-- Right multiplication `p ↦ betaMulDelta p q` is continuous on `Ultrafilter S` for every
`q : delta S`. -/
@[continuity, fun_prop]
theorem continuous_betaMulDelta_left (q : delta S) :
    Continuous (fun p : Ultrafilter S ↦ betaMulDelta p q) := by
  refine ultrafilterBasis_is_basis.continuous_iff.mpr <| Set.forall_mem_range.mpr fun A ↦ ?_
  change IsOpen {p : Ultrafilter S | {x : S | leftPreimage x A ∈ q.val} ∈ p}
  exact ultrafilter_isOpen_basic _

/-- Evaluating `betaMulDelta (pure x) q` yields `smulUltrafilter x q.1 (q.2 x)`. -/
@[simp]
theorem pure_betaMulDelta (x : S) (q : delta S) :
    betaMulDelta (pure x) q = smulUltrafilter x q.val (q.property x) := by
  ext A; simp only [mem_betaMulDelta_iff, mem_smulUltrafilter_iff]; exact Ultrafilter.mem_pure

/-- Whenever `p ∈ delta S` and `q : delta S`, `betaMulDelta p q` belongs to `delta S`. -/
theorem betaMulDelta_mem_delta {p : Ultrafilter S} (hp : p ∈ delta S) (q : delta S) :
    betaMulDelta p q ∈ delta S := by
  intro s
  rw [mem_betaMulDelta_iff]
  refine Filter.mem_of_superset (hp s) fun x hx ↦ ?_
  rw [Set.mem_ofPred_eq, leftPreimage_phi hx]
  exact q.property (pmulOfMemPhi hx)

/-- Associativity of `betaMulDelta` for `p : Ultrafilter S` and `q r : delta S`. -/
theorem betaMulDelta_assoc (p : Ultrafilter S) (q r : delta S) :
    betaMulDelta (betaMulDelta p q) r =
      betaMulDelta p ⟨betaMulDelta q.val r, betaMulDelta_mem_delta q.property r⟩ := by
  ext A
  change {x : S | leftPreimage x A ∈ r.val} ∈ betaMulDelta p q ↔
    {x : S | leftPreimage x A ∈ betaMulDelta q.val r} ∈ p
  rw [mem_betaMulDelta_iff]
  have heq : {x : S | {y : S | leftPreimage y (leftPreimage x A) ∈ r.val} ∈ q.val} =
      {x : S | leftPreimage x {y : S | leftPreimage y A ∈ r.val} ∈ q.val} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    have hleft :
        {y : S | leftPreimage y (leftPreimage x A) ∈ r.val} ∈ q.val ↔
          {y ∈ phi x | leftPreimage y (leftPreimage x A) ∈ r.val} ∈ q.val := by
      refine ⟨fun h ↦ Filter.mem_of_superset (Filter.inter_mem h (q.property x))
          fun _ ⟨h1, h2⟩ ↦ ⟨h2, h1⟩,
        fun h ↦ Filter.mem_of_superset h fun _ h1 ↦ h1.2⟩
    have hset : {y ∈ phi x | leftPreimage y (leftPreimage x A) ∈ r.val} =
        leftPreimage x {y : S | leftPreimage y A ∈ r.val} := by
      ext y
      simp only [Set.mem_ofPred_eq, mem_leftPreimage_iff]
      exact ⟨fun ⟨hy, hyr⟩ ↦ ⟨hy, by rwa [← leftPreimage_leftPreimage hy A]⟩,
        fun ⟨hy, hyr⟩ ↦ ⟨hy, by rwa [leftPreimage_leftPreimage hy A]⟩⟩
    rw [hleft, hset]
  change {x : S | leftPreimage x {y : S | leftPreimage y A ∈ r.val} ∈ q.val} ∈ p ↔
    {x : S | {y : S | leftPreimage y (leftPreimage x A) ∈ r.val} ∈ q.val} ∈ p
  rw [heq]

/-- Semigroup structure on `delta S` induced by `betaMulDelta`. -/
instance instSemigroupDelta : Semigroup (delta S) where
  mul p q := ⟨betaMulDelta p.val q, betaMulDelta_mem_delta p.property q⟩
  mul_assoc p q r := Subtype.ext (betaMulDelta_assoc p.val q r)

/-- Coercion of `p * q : delta S` to `Ultrafilter S` equals `betaMulDelta p.1 q`. -/
@[simp, grind =]
theorem coe_mul_delta (p q : delta S) :
    ((p * q : delta S) : Ultrafilter S) = betaMulDelta p.val q := rfl

/-- Membership characterization for multiplication in `delta S`. -/
@[grind =]
theorem mem_mul_delta_iff {p q : delta S} {A : Set S} :
    A ∈ (p * q : delta S).val ↔ {x : S | leftPreimage x A ∈ q.val} ∈ p.val := Iff.rfl

/-- `delta S` is a compact Hausdorff right topological semigroup. -/
instance instIsRightTopologicalSemigroupDelta : IsRightTopologicalSemigroup (delta S) where
  continuous_mul_right q :=
    Topology.IsInducing.subtypeVal.continuous_iff.mpr <|
      (continuous_betaMulDelta_left q).comp continuous_subtypeVal

/-- On `(pure x, q)` with `phi x ∈ q`, `extendOp` reduces to `smulUltrafilter x q`. -/
theorem extendOp_pure_left {x : S} {q : Ultrafilter S} (hq : phi x ∈ q)
    (hmem : ((pure x : Ultrafilter S), q) ∈ extensionDomain S :=
      mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, hq⟩)) :
    extendOp ⟨(pure x, q), hmem⟩ = smulUltrafilter x q hq := rfl

/-- On `(p, q.1)` with `q : delta S`, `extendOp` reduces to `betaMulDelta p q`. -/
@[simp]
theorem extendOp_delta_right (p : Ultrafilter S) (q : delta S)
    (hmem : (p, q.val) ∈ extensionDomain S := mem_extensionDomain_iff.mpr (Or.inr q.property)) :
    extendOp ⟨(p, q.val), hmem⟩ = betaMulDelta p q := rfl

/-- Left translation `q ↦ extendOp (pure x, q)` is continuous on `{q : Ultrafilter S | phi x ∈ q}`.
-/
theorem continuous_extendOp_pure_left (x : S) :
    Continuous (fun q : {q : Ultrafilter S | phi x ∈ q} ↦
      extendOp ⟨(pure x, q.val), mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, q.property⟩)⟩) :=
  continuous_smulUltrafilter x

/-- Right translation `p ↦ extendOp (p, q.1)` is continuous on `Ultrafilter S` for `q : delta S`. -/
theorem continuous_extendOp_delta_right (q : delta S) :
    Continuous (fun p : Ultrafilter S ↦
      extendOp ⟨(p, q.val), mem_extensionDomain_iff.mpr (Or.inr q.property)⟩) :=
  continuous_betaMulDelta_left q

/-- **Unique partial operation extension theorem**: `extendOp` is the unique map
`extensionDomain S → Ultrafilter S` extending `(pure x, pure y) ↦ pure (pmulOfMemPhi hy)`
(`y ∈ phi x`) that is continuous in the right argument on `{q | phi x ∈ q}` at `pure x` and
continuous in the left argument on `Ultrafilter S` at every `q : delta S`. -/
theorem existsUnique_extendOp :
    ∃! g : extensionDomain S → Ultrafilter S,
      (∀ (x y : S) (hy : y ∈ phi x),
        g ⟨(pure x, pure y), mem_extensionDomain_iff.mpr
          (Or.inl ⟨x, rfl, Ultrafilter.mem_pure.mpr hy⟩)⟩ = pure (pmulOfMemPhi hy)) ∧
      (∀ x : S, Continuous (fun q : {q : Ultrafilter S | phi x ∈ q} ↦
        g ⟨(pure x, q.val), mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, q.property⟩)⟩)) ∧
      (∀ q : delta S, Continuous (fun p : Ultrafilter S ↦
        g ⟨(p, q.val), mem_extensionDomain_iff.mpr (Or.inr q.property)⟩)) := by
  refine ⟨extendOp, ⟨fun x y hy ↦ extendOp_pure_pure hy, continuous_extendOp_pure_left,
      continuous_extendOp_delta_right⟩, fun g ⟨hg_pure, hg_left, hg_right⟩ ↦ ?_⟩
  have hpure_left : ∀ (x : S) (q : Ultrafilter S) (hq : phi x ∈ q),
      g ⟨(pure x, q), mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, hq⟩)⟩ =
        extendOp ⟨(pure x, q), mem_extensionDomain_iff.mpr (Or.inl ⟨x, rfl, hq⟩)⟩ := by
    intro x q hq
    let D : Set {q : Ultrafilter S | phi x ∈ q} :=
      Subtype.val ⁻¹' ((pure : S → Ultrafilter S) '' phi x)
    have hD_dense : Dense D := by
      intro ⟨q₀, hq₀⟩
      rw [mem_closure_iff]
      intro U hUo hq₀U
      rw [isOpen_induced_iff] at hUo
      rcases hUo with ⟨V, hVo, rfl⟩
      have hcl : q₀ ∈ closure ((pure : S → Ultrafilter S) '' phi x) := by
        rwa [Ultrafilter.closure_image_pure_eq]
      obtain ⟨_, hV, y, hy, rfl⟩ := mem_closure_iff.mp hcl V hVo hq₀U
      exact ⟨⟨pure y, Ultrafilter.mem_pure.mpr hy⟩, hV, ⟨y, hy, rfl⟩⟩
    have heq := (hg_left x).ext_on hD_dense (continuous_extendOp_pure_left x) ?_
    · exact congrFun heq ⟨q, hq⟩
    · rintro ⟨q', hq'⟩ ⟨y, hy, hyq'⟩
      subst hyq'
      exact (hg_pure x y hy).trans (extendOp_pure_pure hy).symm
  funext ⟨⟨p, q⟩, hpq⟩
  rcases mem_extensionDomain_iff.mp hpq with ⟨x, rfl, hxq⟩ | hq_delta
  · exact hpure_left x q hxq
  · have heq := (hg_right ⟨q, hq_delta⟩).ext_on _root_.denseRange_pure
        (continuous_extendOp_delta_right ⟨q, hq_delta⟩) ?_
    · exact congrFun heq p
    · rintro _ ⟨x, rfl⟩
      exact hpure_left x q (hq_delta x)

section ScopedSemigroupEquiv

open scoped PaperLib.BetaSemigroup

/-- For a total semigroup `S`, `delta S` equals `Set.univ`. -/
@[simp]
theorem delta_eq_univ (S : Type*) [Semigroup S] : delta S = Set.univ := by
  ext p
  simp only [mem_delta_iff, phi_eq_univ, Set.mem_univ, iff_true]
  exact fun _ ↦ Filter.univ_mem

/-- For a total semigroup `S`, topological semigroup isomorphism `delta S ≃* Ultrafilter S`. -/
@[expose] def deltaMulEquiv (S : Type*) [Semigroup S] : delta S ≃* Ultrafilter S where
  toFun p := p.val
  invFun p := ⟨p, by rw [delta_eq_univ]; trivial⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' p q := by
    ext A
    simp only [coe_mul_delta, mem_betaMulDelta_iff, leftPreimage_eq_leftPreimageSet,
      Ultrafilter.mem_mul_iff, Set.leftPreimageSet_eq_preimage]

/-- Evaluation of `PaperLib.PartialSemigroup.deltaMulEquiv`. -/
@[simp, grind =]
theorem deltaMulEquiv_apply {S : Type*} [Semigroup S] (p : delta S) :
    deltaMulEquiv S p = p.val := rfl

/-- Evaluation of `(PaperLib.PartialSemigroup.deltaMulEquiv S).symm`. -/
@[simp, grind =]
theorem deltaMulEquiv_symm_apply {S : Type*} [Semigroup S] (p : Ultrafilter S) :
    ((deltaMulEquiv S).symm p : Ultrafilter S) = p := rfl

/-- For a total semigroup `S`, canonical homeomorphism `delta S ≃ₜ Ultrafilter S`. -/
@[expose] def deltaHomeomorph (S : Type*) [Semigroup S] : delta S ≃ₜ Ultrafilter S where
  toEquiv := (deltaMulEquiv S).toEquiv
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := continuous_id.subtype_mk _

/-- Evaluation of `PaperLib.PartialSemigroup.deltaHomeomorph`. -/
@[simp, grind =]
theorem deltaHomeomorph_apply {S : Type*} [Semigroup S] (p : delta S) :
    deltaHomeomorph S p = p.val := rfl

/-- Evaluation of `(PaperLib.PartialSemigroup.deltaHomeomorph S).symm`. -/
@[simp, grind =]
theorem deltaHomeomorph_symm_apply {S : Type*} [Semigroup S] (p : Ultrafilter S) :
    ((deltaHomeomorph S).symm p : Ultrafilter S) = p := rfl

end ScopedSemigroupEquiv

end DeltaAndExtension

end DeltaAndOperations

/-! ### 2. Central, `č`-Syndetic, and Syndetic Sets and McLeod's Separation -/

section CombinatorialSize

variable {S : Type*} [PartialSemigroup S]

/-- A subset `A : Set S` of a partial semigroup `S` is *central* if there exists a minimal
idempotent `p : delta S` such that `A ∈ p.1`. -/
@[expose] def IsCentral (A : Set S) : Prop :=
  ∃ p : delta S, Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p.val

/-- Definitional unfolding of `PaperLib.PartialSemigroup.IsCentral`. -/
theorem isCentral_def (A : Set S) :
    IsCentral A = (∃ p : delta S, Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p.val) := rfl

/-- Equivalence characterization of `PaperLib.PartialSemigroup.IsCentral`. -/
@[grind =]
theorem isCentral_iff {A : Set S} :
    IsCentral A ↔ ∃ p : delta S, Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p.val := Iff.rfl

/-- In any partial semigroup `S`, `A` is central iff there exists an idempotent
`p ∈ Semigroup.minimalIdeal (delta S)` with `A ∈ p.1`. -/
theorem isCentral_iff_exists_mem_minimalIdeal_idempotent {A : Set S} :
    IsCentral A ↔
      ∃ p ∈ Semigroup.minimalIdeal (delta S), IsIdempotentElem p ∧ A ∈ p.val := by
  simp only [isCentral_iff, Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents,
    Semigroup.mem_minimalIdempotents_iff]
  exact ⟨fun ⟨p, ⟨hpK, hpid⟩, hpA⟩ ↦ ⟨p, hpK, hpid, hpA⟩,
    fun ⟨p, hpK, hpid, hpA⟩ ↦ ⟨p, ⟨hpK, hpid⟩, hpA⟩⟩

/-- A subset `A : Set S` is *`č`-syndetic* if there exists a nonempty finite subset `H : Finset S`
such that `sigma H ⊆ ⋃ t ∈ H, leftPreimage t A`. -/
@[expose] def IsCSyndetic (A : Set S) : Prop :=
  ∃ H : Finset S, H.Nonempty ∧ sigma H ⊆ ⋃ t ∈ H, leftPreimage t A

/-- Definitional unfolding of `PaperLib.PartialSemigroup.IsCSyndetic`. -/
theorem isCSyndetic_def (A : Set S) :
    IsCSyndetic A = (∃ H : Finset S, H.Nonempty ∧ sigma H ⊆ ⋃ t ∈ H, leftPreimage t A) := rfl

/-- Equivalence characterization of `PaperLib.PartialSemigroup.IsCSyndetic`. -/
@[grind =]
theorem isCSyndetic_iff {A : Set S} :
    IsCSyndetic A ↔ ∃ H : Finset S, H.Nonempty ∧ sigma H ⊆ ⋃ t ∈ H, leftPreimage t A := Iff.rfl

/-- Ultrafilter characterization of `č`-syndeticity in an adequate partial semigroup:
`IsCSyndetic A ↔ ∃ H, H.Nonempty ∧ delta S ⊆ ⋃ t ∈ H, {p | leftPreimage t A ∈ p}`. -/
theorem isCSyndetic_iff_delta_subset [IsAdequate S] {A : Set S} :
    IsCSyndetic A ↔
      ∃ H : Finset S, H.Nonempty ∧
        delta S ⊆ ⋃ t ∈ H, {p : Ultrafilter S | leftPreimage t A ∈ p} := by
  classical
  have _ : Nonempty S := IsAdequate.nonempty S
  constructor
  · rintro ⟨H, hHne, hHsub⟩
    refine ⟨H, hHne, fun p hp ↦ ?_⟩
    have hsig : sigma H ∈ p := by
      rw [sigma_def]
      exact (Filter.biInter_finset_mem H).mpr fun s _ ↦ hp s
    have hunion : (⋃ t ∈ H, leftPreimage t A) ∈ p := Filter.mem_of_superset hsig hHsub
    obtain ⟨t, htH, htp⟩ := (Ultrafilter.finite_biUnion_mem_iff H.finite_toSet).mp hunion
    exact Set.mem_iUnion₂.mpr ⟨t, htH, htp⟩
  · rintro ⟨H₀, hH₀ne, hdelta⟩
    by_contra hnot
    have hnonempty : ∀ K : Finset S, (sigma K \ ⋃ t ∈ H₀, leftPreimage t A).Nonempty := by
      intro K
      by_contra hemp
      rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
      refine hnot ⟨H₀ ∪ K, hH₀ne.mono Finset.subset_union_left, ?_⟩
      exact (sigma_antitone Finset.subset_union_right).trans
        (hemp.trans (Set.biUnion_subset_biUnion_left Finset.subset_union_left))
    let 𝒜 : Set (Set S) :=
      Set.range (phi : S → Set S) ∪ {(⋃ t ∈ H₀, leftPreimage t A)ᶜ}
    have hFIP : Set.HasFiniteIntersectionProp 𝒜 := by
      intro T _ hT
      let pick : Set S → S := fun B ↦
        if hB : B ∈ Set.range (phi : S → Set S) then Classical.choose hB else Classical.arbitrary S
      let K : Finset S := (T.filter (· ∈ Set.range (phi : S → Set S))).image pick
      obtain ⟨y, hyK, hyU⟩ := hnonempty K
      refine ⟨y, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
      rcases hT hBT with hphi | hcompl
      · have hBmem : B ∈ T.filter (· ∈ Set.range (phi : S → Set S)) :=
          Finset.mem_filter.mpr ⟨hBT, hphi⟩
        have hspec : phi (pick B) = B := by
          dsimp only [pick]; split_ifs; exact Classical.choose_spec hphi
        rw [← hspec]
        exact mem_sigma_iff.mp hyK (pick B) (Finset.mem_image_of_mem pick hBmem)
      · rw [Set.mem_singleton_iff.mp hcompl]
        exact hyU
    obtain ⟨p, hp⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
    have hp_delta : p ∈ delta S := fun x ↦ hp (phi x) (Or.inl ⟨x, rfl⟩)
    obtain ⟨t, htH₀, htp⟩ := Set.mem_iUnion₂.mp (hdelta hp_delta)
    have hcompl : (⋃ t ∈ H₀, leftPreimage t A)ᶜ ∈ p := hp _ (Or.inr rfl)
    exact (Ultrafilter.compl_mem_iff_notMem.mp hcompl)
      (Filter.mem_of_superset htp (Set.subset_biUnion_of_mem (u := fun t ↦ leftPreimage t A) htH₀))

/-- A subset `A : Set S` of a partial semigroup `S` is *(algebraically) syndetic* if for every
left ideal `L` of `delta S`, `L ∩ {p : delta S | A ∈ p.1}` is nonempty. -/
@[expose] def IsSyndetic (A : Set S) : Prop :=
  ∀ L : Set (delta S), Semigroup.IsLeftIdeal (delta S) L → (L ∩ {p : delta S | A ∈ p.val}).Nonempty

/-- Definitional unfolding of `PaperLib.PartialSemigroup.IsSyndetic`. -/
theorem isSyndetic_def (A : Set S) :
    IsSyndetic A =
      (∀ L : Set (delta S), Semigroup.IsLeftIdeal (delta S) L →
        (L ∩ {p : delta S | A ∈ p.val}).Nonempty) := rfl

/-- Equivalence characterization of `PaperLib.PartialSemigroup.IsSyndetic`. -/
@[grind =]
theorem isSyndetic_iff {A : Set S} :
    IsSyndetic A ↔
      ∀ L : Set (delta S), Semigroup.IsLeftIdeal (delta S) L →
        (L ∩ {p : delta S | A ∈ p.val}).Nonempty := Iff.rfl

/-- In any partial semigroup `S`, `A` is syndetic iff `L ∩ {p | A ∈ p.1}` is nonempty for
every minimal left ideal `L` of `delta S`. -/
theorem isSyndetic_iff_forall_isMinimalLeftIdeal {A : Set S} :
    IsSyndetic A ↔
      ∀ L : Set (delta S), Semigroup.IsMinimalLeftIdeal (delta S) L →
        (L ∩ {p : delta S | A ∈ p.val}).Nonempty := by
  refine ⟨fun h L hL ↦ h L hL.isLeftIdeal, fun h L hL ↦ ?_⟩
  obtain ⟨J, hJL, hJmin⟩ := Semigroup.exists_isMinimalLeftIdeal_subset hL
  obtain ⟨p, hpJ, hpA⟩ := h J hJmin
  exact ⟨p, hJL hpJ, hpA⟩

/-- Characterization of `PaperLib.PartialSemigroup.IsSyndetic` in terms of `closure (pure '' A)` in
`Ultrafilter S`. -/
theorem isSyndetic_iff_closure_inter_nonempty {A : Set S} :
    IsSyndetic A ↔
      ∀ L : Set (delta S), Semigroup.IsLeftIdeal (delta S) L →
        (Subtype.val '' L ∩ closure ((pure : S → Ultrafilter S) '' A)).Nonempty := by
  simp only [isSyndetic_iff, Ultrafilter.closure_image_pure_eq]
  constructor <;> intro h L hL
  · obtain ⟨p, hpL, hpA⟩ := h L hL
    exact ⟨p.val, ⟨p, hpL, rfl⟩, hpA⟩
  · obtain ⟨_, ⟨p, hpL, rfl⟩, hpA⟩ := h L hL
    exact ⟨p, hpL, hpA⟩

/-- Every syndetic subset of an adequate partial semigroup is `č`-syndetic. -/
theorem IsSyndetic.isCSyndetic [IsAdequate S] {A : Set S} (hA : IsSyndetic A) : IsCSyndetic A := by
  classical
  by_contra hnot
  have _ : Nonempty S := IsAdequate.nonempty S
  let 𝒜 : Set (Set S) :=
    Set.range (phi : S → Set S) ∪ Set.range (fun t : S ↦ (leftPreimage t A)ᶜ)
  have hFIP : Set.HasFiniteIntersectionProp 𝒜 := by
    intro T hTne hT
    let pickPhi : Set S → S := fun B ↦
      if hB : B ∈ Set.range (phi : S → Set S) then Classical.choose hB else Classical.arbitrary S
    let pickLeft : Set S → S := fun B ↦
      if hB : B ∈ Set.range (fun t : S ↦ (leftPreimage t A)ᶜ) then Classical.choose hB
      else Classical.arbitrary S
    let H₁ : Finset S := (T.filter (· ∈ Set.range (phi : S → Set S))).image pickPhi
    let H₂ : Finset S :=
      (T.filter (· ∈ Set.range (fun t : S ↦ (leftPreimage t A)ᶜ))).image pickLeft
    let H : Finset S := H₁ ∪ H₂
    have hHne : H.Nonempty := by
      obtain ⟨B₀, hB₀T⟩ := hTne
      rcases hT hB₀T with hB₀ | hB₀
      · exact ⟨pickPhi B₀, Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB₀T, hB₀⟩))⟩
      · exact ⟨pickLeft B₀, Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hB₀T, hB₀⟩))⟩
    have hnot_sub : ¬ (sigma H ⊆ ⋃ t ∈ H, leftPreimage t A) := fun hsub ↦ hnot ⟨H, hHne, hsub⟩
    rw [Set.not_subset] at hnot_sub
    obtain ⟨y, hyH, hyU⟩ := hnot_sub
    refine ⟨y, Set.mem_sInter.mpr fun B hBT ↦ ?_⟩
    rcases hT hBT with hphi | hleft
    · have hspec : phi (pickPhi B) = B := by
        dsimp only [pickPhi]; split_ifs; exact Classical.choose_spec hphi
      have hmemH : pickPhi B ∈ H := Finset.mem_union_left _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBT, hphi⟩))
      rw [← hspec]
      exact mem_sigma_iff.mp hyH _ hmemH
    · have hspec : (leftPreimage (pickLeft B) A)ᶜ = B := by
        dsimp only [pickLeft]; split_ifs; exact Classical.choose_spec hleft
      have hmemH : pickLeft B ∈ H := Finset.mem_union_right _
        (Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hBT, hleft⟩))
      rw [← hspec]
      exact fun hyL ↦ hyU (Set.mem_iUnion₂.mpr ⟨pickLeft B, hmemH, hyL⟩)
  obtain ⟨q₀, hq₀⟩ := Ultrafilter.exists_mem_of_hasFiniteIntersectionProp hFIP
  let q : delta S := ⟨q₀, fun x ↦ hq₀ (phi x) (Or.inl ⟨x, rfl⟩)⟩
  let L : Set (delta S) := Set.range (fun p : delta S ↦ p * q)
  have hL : Semigroup.IsLeftIdeal (delta S) L := by
    obtain ⟨p₀, hp₀⟩ := nonempty_delta (S := S)
    refine ⟨⟨⟨p₀, hp₀⟩ * q, ⟨p₀, hp₀⟩, rfl⟩, fun s _ ⟨p, hp⟩ ↦ ?_⟩
    rw [← hp, ← mul_assoc]
    exact ⟨s * p, rfl⟩
  obtain ⟨_, ⟨p, rfl⟩, hpqA⟩ := hA L hL
  rw [Set.mem_ofPred_eq, mem_mul_delta_iff] at hpqA
  obtain ⟨t, ht⟩ := Ultrafilter.nonempty_of_mem hpqA
  have hcompl : (leftPreimage t A)ᶜ ∈ q.val := hq₀ _ (Or.inr ⟨t, rfl⟩)
  exact (Ultrafilter.compl_mem_iff_notMem.mp hcompl) ht

section TotalSemigroupBridges

open scoped PaperLib.BetaSemigroup

private theorem isMinimalIdempotentElem_map_iff {M N : Type*} [Mul M] [Mul N]
    (e : M ≃* N) {p : M} :
    Semigroup.IsMinimalIdempotentElem p ↔ Semigroup.IsMinimalIdempotentElem (e p) := by
  simp only [Semigroup.isMinimalIdempotentElem_iff, isIdempotentElem_iff,
    Semigroup.idempotentLE_iff]
  constructor
  · rintro ⟨hp, hmin⟩
    refine ⟨by rw [← map_mul, hp], fun g hg ⟨h1, h2⟩ ↦ ?_⟩
    have hsub := hmin (e.symm g) (by rw [← map_mul, hg])
      ⟨e.injective (by simp [map_mul, h1]), e.injective (by simp [map_mul, h2])⟩
    exact e.symm_apply_eq.mp hsub
  · rintro ⟨hp, hmin⟩
    refine ⟨e.injective (by rw [map_mul, hp]), fun f hf ⟨h1, h2⟩ ↦ ?_⟩
    exact e.injective (hmin (e f) (by rw [← map_mul, hf])
      ⟨by rw [← map_mul, h1], by rw [← map_mul, h2]⟩)

/-- Under `open scoped PaperLib.BetaSemigroup`, a subset `A` of a total semigroup `S` is central in
the partial-semigroup sense iff it belongs to a minimal idempotent of `(Ultrafilter S, *)`. -/
theorem isCentral_iff_exists_isMinimalIdempotentElem {S : Type*} [Semigroup S] {A : Set S} :
    IsCentral A ↔ ∃ p : Ultrafilter S, Semigroup.IsMinimalIdempotentElem p ∧ A ∈ p := by
  rw [isCentral_iff]
  refine ⟨fun ⟨p, hp, hpA⟩ ↦ ⟨deltaMulEquiv S p,
      (isMinimalIdempotentElem_map_iff (deltaMulEquiv S)).mp hp, hpA⟩,
    fun ⟨p, hp, hpA⟩ ↦ ⟨(deltaMulEquiv S).symm p, ?_, hpA⟩⟩
  rw [isMinimalIdempotentElem_map_iff (deltaMulEquiv S)]
  simpa only [MulEquiv.apply_symm_apply] using hp

/-- Under `open scoped PaperLib.BetaSemigroup`, a subset `A` of a total semigroup `S` is central iff
there exists an idempotent `p ∈ Semigroup.minimalIdeal (Ultrafilter S)` with `A ∈ p`. -/
theorem isCentral_iff_exists_mem_minimalIdeal_ultrafilter {S : Type*} [Semigroup S] {A : Set S} :
    IsCentral A ↔
      ∃ p ∈ Semigroup.minimalIdeal (Ultrafilter S), IsIdempotentElem p ∧ A ∈ p := by
  rw [isCentral_iff_exists_isMinimalIdempotentElem]
  simp only [Semigroup.isMinimalIdempotentElem_iff_mem_minimalIdempotents,
    Semigroup.mem_minimalIdempotents_iff]
  exact ⟨fun ⟨p, ⟨hpK, hpid⟩, hpA⟩ ↦ ⟨p, hpK, hpid, hpA⟩,
    fun ⟨p, hpK, hpid, hpA⟩ ↦ ⟨p, ⟨hpK, hpid⟩, hpA⟩⟩

/-- Under `open scoped PaperLib.BetaSemigroup`, algebraic syndeticity in a nonempty total semigroup
`S` coincides with `Set.IsSyndeticSet A`. -/
theorem isSyndetic_iff_isSyndeticSet {S : Type*} [Semigroup S] [Nonempty S] {A : Set S} :
    IsSyndetic A ↔ Set.IsSyndeticSet A := by
  constructor
  · intro hA
    obtain ⟨H, _, hHsub⟩ := hA.isCSyndetic
    refine Set.isSyndeticSet_iff.mpr ⟨H, fun s ↦ ?_⟩
    have hs : s ∈ sigma H := by rw [sigma_eq_univ]; trivial
    obtain ⟨t, htH, hts⟩ := Set.mem_iUnion₂.mp (hHsub hs)
    rw [leftPreimage_eq_leftPreimageSet, Set.mem_leftPreimageSet_iff] at hts
    exact ⟨t, htH, hts⟩
  · intro hA L hL
    obtain ⟨F, hF⟩ := Set.isSyndeticSet_iff_iUnion_eq_univ.mp hA
    obtain ⟨q, hqL⟩ := hL.nonempty
    have huniv : (⋃ t ∈ F, Set.leftPreimageSet t A) ∈ q.val := hF ▸ Filter.univ_mem
    obtain ⟨t, _, htq⟩ := (Ultrafilter.finite_biUnion_mem_iff F.finite_toSet).mp huniv
    let pt : delta S := (deltaMulEquiv S).symm (pure t)
    refine ⟨pt * q, hL.mul_mem pt hqL, ?_⟩
    rw [Set.mem_ofPred_eq, mem_mul_delta_iff]
    change {x : S | leftPreimage x A ∈ q.val} ∈ (pure t : Ultrafilter S)
    rw [Ultrafilter.mem_pure, Set.mem_ofPred_eq, leftPreimage_eq_leftPreimageSet]
    exact htq

end TotalSemigroupBridges

/-! #### McLeod's Separation Theorem on `NonemptyFinset ℕ+` -/

private def oneSingletonPnat : NonemptyFinset ℕ+ :=
  ⟨{1}, Finset.singleton_nonempty 1⟩

/-- In `NonemptyFinset ℕ+`, the set `A = {F | 1 ∈ F.finset}` is `č`-syndetic. -/
theorem isCSyndetic_one_mem_nonemptyFinset_pnat :
    IsCSyndetic {F : NonemptyFinset ℕ+ | (1 : ℕ+) ∈ F.finset} := by
  refine ⟨{oneSingletonPnat}, Finset.singleton_nonempty _, fun G hG ↦ ?_⟩
  rw [sigma_singleton] at hG
  refine Set.mem_iUnion₂.mpr ⟨oneSingletonPnat, Finset.mem_singleton_self _, hG, ?_⟩
  rw [Set.mem_ofPred_eq, NonemptyFinset.mem_pmulOfMemPhi_finset hG]
  exact Or.inl (Finset.mem_singleton_self 1)

/-- In `NonemptyFinset ℕ+`, the set `A = {F | 1 ∈ F.finset}` is not syndetic. -/
theorem not_isSyndetic_one_mem_nonemptyFinset_pnat :
    ¬ IsSyndetic {F : NonemptyFinset ℕ+ | (1 : ℕ+) ∈ F.finset} := by
  intro hsyn
  obtain ⟨p, -, hpA⟩ := hsyn Set.univ Semigroup.isLeftIdeal_univ
  have hphi : phi oneSingletonPnat ∈ p.val := p.property oneSingletonPnat
  have hdisj : phi oneSingletonPnat ⊆ ({F : NonemptyFinset ℕ+ | (1 : ℕ+) ∈ F.finset})ᶜ := by
    intro G hG hGA
    rw [NonemptyFinset.mem_phi_iff] at hG
    have hmax : oneSingletonPnat.max' = 1 := NonemptyFinset.max'_singleton 1
    rw [hmax] at hG
    have hle : G.min' ≤ 1 := G.min'_le hGA
    exact absurd hG (not_lt_of_ge hle)
  have hcompl : ({F : NonemptyFinset ℕ+ | (1 : ℕ+) ∈ F.finset})ᶜ ∈ p.val :=
    Filter.mem_of_superset hphi hdisj
  exact (Ultrafilter.compl_mem_iff_notMem.mp hcompl) hpA

/-- **McLeod's separation theorem**: there exists an adequate partial semigroup `T` and a subset
`A ⊆ T` that is `č`-syndetic yet not syndetic. -/
theorem exists_isAdequate_isCSyndetic_not_isSyndetic :
    ∃ (T : Type) (_ : PartialSemigroup T) (_ : IsAdequate T) (A : Set T),
      IsCSyndetic A ∧ ¬ IsSyndetic A :=
  ⟨NonemptyFinset ℕ+, inferInstance, inferInstance, {F : NonemptyFinset ℕ+ | (1 : ℕ+) ∈ F.finset},
    isCSyndetic_one_mem_nonemptyFinset_pnat, not_isSyndetic_one_mem_nonemptyFinset_pnat⟩

end CombinatorialSize

end PartialSemigroup

end PaperLib

end
