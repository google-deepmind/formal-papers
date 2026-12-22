module

public import PaperLib.MeasureTheory.Constructions.MeasurableSelection
public import PaperLib.SetTheory.Descriptive.BorelUniformization
public import Mathlib.Topology.Compactness.Compact

import Mathlib.Data.Nat.Pairing

/-!
# Rectangular Closed-Section Intersections, Borel Projections, and Uniformization

Foundations under standard Lean axioms for the countable rectangular closed-section class
$\mathcal{R}(X, Y)$ of relations $C \subseteq X \times Y$ over an arbitrary measurable space $X$
and a topological (or compact Polish Borel) space $Y$, together with countable-union Borel
uniformization gluing:

1. **Countable rectangular closed-section intersections (`Descriptive.IsRectClosedInter`)**:
   relations of the form
   $$C = \bigcap_{m \in \mathbb{N}} \bigl((D_m \times Y) \cup (X \times F_m)\bigr)$$
   with $D_m \subseteq X$ measurable and $F_m \subseteq Y$ closed. This class contains $\emptyset$,
   $X \times Y$, single co-rectangular clauses $(D \times Y) \cup (X \times F)$, measurable base
   cylinders $B \times Y$, and closed fiber cylinders $X \times K$, and is closed under binary and
   countable intersections (`Descriptive.IsRectClosedInter.inter`,
   `Descriptive.isRectClosedInter_iInter`).
2. **Product measurability and vertical sections**: when $Y$ carries a measurable structure with
   measurable open sets, every $C \in \mathcal{R}(X, Y)$ is product measurable
   (`Descriptive.IsRectClosedInter.measurableSet`). Every vertical section
   $C_x = \{y \in Y \mid (x, y) \in C\}$ is closed in $Y$
   (`Descriptive.IsRectClosedInter.isClosed_verticalSection`), hence compact when $Y$ is compact
   (`Descriptive.IsRectClosedInter.isCompact_verticalSection`).
3. **Cantor finite-intersection projection formula and compact-codomain Borel uniformization**:
   when $Y$ is compact, Cantor's finite intersection property for closed sets expresses the domain
   projection $\mathrm{proj}_X(C)$ as a countable intersection over finite index sets
   $u \subseteq \mathbb{N}$ with $\bigcap_{m \in u} F_m = \emptyset$ of the finite unions
   $\bigcup_{m \in u} D_m$, proving `MeasurableSet (Prod.fst '' C)` without topological assumptions
   on $X$ (`Descriptive.IsRectClosedInter.measurableSet_fst_image`). When $Y$ is a compact Polish
   Borel space, closures under `X × K` intersections render the fiber correspondence Effros
   measurable over `Prod.fst '' C`, and Kuratowski–Ryll-Nardzewski selection yields a product
   measurable uniformization (`Descriptive.IsRectClosedInter.exists_borel_uniformization`).
4. **Countable-union uniformization gluing and concrete witnesses on $\mathbb{R}^2$**:
   disjointifying measurable first-coordinate domains glues countable families of measurable
   uniformizations into a measurable uniformization of $\bigcup_{n \in \mathbb{N}} C_n$
   (`Descriptive.exists_borel_uniformization_iUnion`). Concrete witnesses verify membership of the
   closed unit square $[0, 1] \times [0, 1]$ (`Descriptive.isRectClosedInter_unitSquare_real`) and
   non-membership of $\{0\} \times (0, 1)$
   (`Descriptive.not_isRectClosedInter_singleton_prod_Ioo_real`).

## Main declarations

- `Descriptive.IsRectClosedInter`, `Descriptive.isRectClosedInter_def`,
  `Descriptive.isRectClosedInter_iff`
- `Descriptive.isRectClosedInter_empty`, `Descriptive.isRectClosedInter_univ`,
  `Descriptive.isRectClosedInter_single`, `Descriptive.isRectClosedInter_prod_univ`,
  `Descriptive.isRectClosedInter_univ_prod`, `Descriptive.IsRectClosedInter.inter`,
  `Descriptive.isRectClosedInter_iInter`
- `Descriptive.IsRectClosedInter.measurableSet`,
  `Descriptive.IsRectClosedInter.isClosed_verticalSection`,
  `Descriptive.IsRectClosedInter.isCompact_verticalSection`
- `Descriptive.IsRectClosedInter.measurableSet_fst_image`,
  `Descriptive.IsRectClosedInter.exists_borel_uniformization`,
  `Descriptive.exists_borel_uniformization_iUnion`
- `Descriptive.isRectClosedInter_unitSquare_real`,
  `Descriptive.not_isRectClosedInter_singleton_prod_Ioo_real`

## References

* Julius Lohmann, Bernhard Schmitzer, Benedikt Wirth, *Formulation of branched transport as
  geometry optimization*, arXiv:2109.07820 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory Set TopologicalSpace

namespace Descriptive

/-! ### Countable rectangular closed-section intersections and closure properties -/

/-- A subset `C ⊆ X × Y` over a measurable space `X` and a topological space `Y` belongs to the
countable rectangular closed-section class `IsRectClosedInter` if it can be represented as
`⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m))` with each `D m ⊆ X` measurable and each
`F m ⊆ Y` closed. -/
def IsRectClosedInter {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (C : Set (X × Y)) : Prop :=
  ∃ (D : ℕ → Set X) (F : ℕ → Set Y),
    (∀ m : ℕ, MeasurableSet (D m)) ∧
      (∀ m : ℕ, IsClosed (F m)) ∧
      C = ⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m))

/-- Definitional unfolding of `Descriptive.IsRectClosedInter`. -/
theorem isRectClosedInter_def {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    (C : Set (X × Y)) :
    IsRectClosedInter C =
      (∃ (D : ℕ → Set X) (F : ℕ → Set Y),
        (∀ m : ℕ, MeasurableSet (D m)) ∧
          (∀ m : ℕ, IsClosed (F m)) ∧
          C = ⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m))) := rfl

/-- Logical characterization of `Descriptive.IsRectClosedInter`. -/
theorem isRectClosedInter_iff {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {C : Set (X × Y)} :
    IsRectClosedInter C ↔
      ∃ (D : ℕ → Set X) (F : ℕ → Set Y),
        (∀ m : ℕ, MeasurableSet (D m)) ∧
          (∀ m : ℕ, IsClosed (F m)) ∧
          C = ⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m)) := Iff.rfl

/-- Single co-rectangular clauses `(D ×ˢ Set.univ) ∪ (Set.univ ×ˢ F)` with `D ⊆ X` measurable and
`F ⊆ Y` closed satisfy `IsRectClosedInter`. -/
theorem isRectClosedInter_single {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {D : Set X} {F : Set Y} (hD : MeasurableSet D) (hF : IsClosed F) :
    IsRectClosedInter ((D ×ˢ Set.univ) ∪ (Set.univ ×ˢ F)) :=
  ⟨fun _ ↦ D, fun _ ↦ F, fun _ ↦ hD, fun _ ↦ hF, (Set.iInter_const _).symm⟩

/-- The empty subset `∅ ⊆ X × Y` satisfies `IsRectClosedInter`. -/
theorem isRectClosedInter_empty {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] :
    IsRectClosedInter (∅ : Set (X × Y)) := by
  have heq : (∅ : Set (X × Y)) = ((∅ : Set X) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (∅ : Set Y)) := by
    simp
  rw [heq]
  exact isRectClosedInter_single MeasurableSet.empty isClosed_empty

/-- The full product `Set.univ ⊆ X × Y` satisfies `IsRectClosedInter`. -/
theorem isRectClosedInter_univ {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y] :
    IsRectClosedInter (Set.univ : Set (X × Y)) := by
  have heq :
      (Set.univ : Set (X × Y)) =
        ((Set.univ : Set X) ×ˢ Set.univ) ∪ (Set.univ ×ˢ (Set.univ : Set Y)) := by
    simp
  rw [heq]
  exact isRectClosedInter_single MeasurableSet.univ isClosed_univ

/-- Every measurable base cylinder `B ×ˢ Set.univ` satisfies `IsRectClosedInter`. -/
theorem isRectClosedInter_prod_univ {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {B : Set X} (hB : MeasurableSet B) :
    IsRectClosedInter (B ×ˢ (Set.univ : Set Y)) := by
  have heq : B ×ˢ (Set.univ : Set Y) = (B ×ˢ Set.univ) ∪ (Set.univ ×ˢ (∅ : Set Y)) := by
    simp
  rw [heq]
  exact isRectClosedInter_single hB isClosed_empty

/-- Every closed fiber cylinder `Set.univ ×ˢ K` satisfies `IsRectClosedInter`. -/
theorem isRectClosedInter_univ_prod {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {K : Set Y} (hK : IsClosed K) :
    IsRectClosedInter ((Set.univ : Set X) ×ˢ K) := by
  have heq : (Set.univ : Set X) ×ˢ K = ((∅ : Set X) ×ˢ Set.univ) ∪ (Set.univ ×ˢ K) := by
    simp
  rw [heq]
  exact isRectClosedInter_single MeasurableSet.empty hK

/-- `IsRectClosedInter` is closed under binary intersections. -/
theorem IsRectClosedInter.inter {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {C₁ C₂ : Set (X × Y)} (h₁ : IsRectClosedInter C₁) (h₂ : IsRectClosedInter C₂) :
    IsRectClosedInter (C₁ ∩ C₂) := by
  obtain ⟨D₁, F₁, hD₁, hF₁, rfl⟩ := h₁
  obtain ⟨D₂, F₂, hD₂, hF₂, rfl⟩ := h₂
  refine ⟨fun m ↦ if m % 2 = 0 then D₁ (m / 2) else D₂ (m / 2),
    fun m ↦ if m % 2 = 0 then F₁ (m / 2) else F₂ (m / 2),
    fun m ↦ ?_, fun m ↦ ?_, ?_⟩
  · by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      exact hD₁ (m / 2)
    · simp only [hm, ↓reduceIte]
      exact hD₂ (m / 2)
  · by_cases hm : m % 2 = 0
    · simp only [hm, ↓reduceIte]
      exact hF₁ (m / 2)
    · simp only [hm, ↓reduceIte]
      exact hF₂ (m / 2)
  · ext p
    simp only [mem_inter_iff, mem_iInter]
    refine ⟨fun ⟨hp₁, hp₂⟩ m ↦ ?_, fun hp ↦ ⟨fun k ↦ ?_, fun k ↦ ?_⟩⟩
    · by_cases hm : m % 2 = 0
      · simp only [hm, ↓reduceIte]
        exact hp₁ (m / 2)
      · simp only [hm, ↓reduceIte]
        exact hp₂ (m / 2)
    · have hmod : (2 * k) % 2 = 0 := by omega
      have hdiv : (2 * k) / 2 = k := by omega
      have hk := hp (2 * k)
      simp only [hmod, ↓reduceIte, hdiv] at hk
      exact hk
    · have hmod : ¬ (2 * k + 1) % 2 = 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      have hk := hp (2 * k + 1)
      simp only [hmod, ↓reduceIte, hdiv] at hk
      exact hk

/-- `IsRectClosedInter` is closed under countable intersections indexed by `ℕ`. -/
theorem isRectClosedInter_iInter {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    {C : ℕ → Set (X × Y)} (hC : ∀ n : ℕ, IsRectClosedInter (C n)) :
    IsRectClosedInter (⋂ n : ℕ, C n) := by
  choose D F hD hF hC_eq using hC
  refine ⟨fun m ↦ D m.unpair.1 m.unpair.2, fun m ↦ F m.unpair.1 m.unpair.2,
    fun m ↦ hD m.unpair.1 m.unpair.2, fun m ↦ hF m.unpair.1 m.unpair.2, ?_⟩
  ext p
  simp only [mem_iInter]
  refine ⟨fun hp m ↦ ?_, fun hp n ↦ ?_⟩
  · have hn := hp m.unpair.1
    rw [hC_eq m.unpair.1, mem_iInter] at hn
    exact hn m.unpair.2
  · rw [hC_eq n, mem_iInter]
    intro k
    have hm := hp (Nat.pair n k)
    rwa [Nat.unpair_pair] at hm

/-! ### Product measurability and vertical sections -/

/-- When `Y` carries a measurable space with measurable open sets, every `IsRectClosedInter`
subset `C ⊆ X × Y` is product measurable. -/
theorem IsRectClosedInter.measurableSet {X Y : Type*} [MeasurableSpace X] [TopologicalSpace Y]
    [MeasurableSpace Y] [OpensMeasurableSpace Y] {C : Set (X × Y)}
    (hC : IsRectClosedInter C) : MeasurableSet C := by
  obtain ⟨D, F, hD, hF, rfl⟩ := hC
  refine MeasurableSet.iInter fun m ↦ ?_
  exact ((hD m).prod MeasurableSet.univ).union (MeasurableSet.univ.prod (hF m).measurableSet)

private lemma verticalSection_iInter_rect_eq {X Y : Type*} (D : ℕ → Set X) (F : ℕ → Set Y)
    (x : X) [DecidablePred fun m ↦ x ∈ D m] :
    {y : Y | (x, y) ∈ ⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m))} =
      ⋂ m : ℕ, (if x ∈ D m then Set.univ else F m) := by
  ext y
  simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_prod, mem_univ, and_true, true_and]
  refine forall_congr' fun m ↦ ?_
  by_cases hx : x ∈ D m
  · simp [hx]
  · simp [hx]

/-- Every vertical section `{y : Y | (x, y) ∈ C}` of an `IsRectClosedInter` set `C ⊆ X × Y` is
closed in `Y`. -/
theorem IsRectClosedInter.isClosed_verticalSection {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] {C : Set (X × Y)} (hC : IsRectClosedInter C) (x : X) :
    IsClosed {y : Y | (x, y) ∈ C} := by
  classical
  obtain ⟨D, F, _, hF, rfl⟩ := hC
  rw [verticalSection_iInter_rect_eq]
  refine isClosed_iInter fun m ↦ ?_
  by_cases hx : x ∈ D m
  · simp only [hx, ↓reduceIte]
    exact isClosed_univ
  · simp only [hx, ↓reduceIte]
    exact hF m

/-- Over a compact space `Y`, every vertical section `{y : Y | (x, y) ∈ C}` of an
`IsRectClosedInter` set `C ⊆ X × Y` is compact. -/
theorem IsRectClosedInter.isCompact_verticalSection {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {C : Set (X × Y)} (hC : IsRectClosedInter C) (x : X) :
    IsCompact {y : Y | (x, y) ∈ C} :=
  (hC.isClosed_verticalSection x).isCompact

/-! ### Cantor finite-intersection projection formula and Borel uniformization -/

/-- Over a compact topological space `Y`, the first-coordinate projection `Prod.fst '' C` of any
`IsRectClosedInter` subset `C ⊆ X × Y` is measurable in `X`. -/
theorem IsRectClosedInter.measurableSet_fst_image {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [CompactSpace Y] {C : Set (X × Y)} (hC : IsRectClosedInter C) :
    MeasurableSet (Prod.fst '' C) := by
  classical
  obtain ⟨D, F, hD, hF, rfl⟩ := hC
  let R : Set (X × Y) := ⋂ m : ℕ, ((D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m))
  have hproj :
      Prod.fst '' R =
        ⋂ (u : Finset ℕ) (_ : (⋂ m ∈ u, F m) = ∅), ⋃ m ∈ u, D m := by
    ext x
    simp only [mem_image, Prod.exists, exists_and_right, exists_eq_right, mem_iInter, mem_iUnion,
      exists_prop]
    refine ⟨fun ⟨y, hy⟩ u hu_empty ↦ ?_, fun h_all ↦ ?_⟩
    · by_contra hx_not
      push Not at hx_not
      have hy_mem : y ∈ ⋂ m ∈ u, F m := by
        simp only [mem_iInter]
        intro m hm
        have hym : (x, y) ∈ (D m ×ˢ Set.univ) ∪ (Set.univ ×ˢ F m) := mem_iInter.mp hy m
        simp only [mem_union, mem_prod, mem_univ, and_true, true_and] at hym
        exact hym.resolve_left (hx_not m hm)
      rw [hu_empty] at hy_mem
      exact hy_mem
    · by_contra hno_y
      push Not at hno_y
      let G : ℕ → Set Y := fun m ↦ if x ∈ D m then Set.univ else F m
      have hG_closed : ∀ m : ℕ, IsClosed (G m) := by
        intro m
        by_cases hx : x ∈ D m
        · simp only [G, hx, ↓reduceIte]
          exact isClosed_univ
        · simp only [G, hx, ↓reduceIte]
          exact hF m
      have hG_disj : Disjoint (Set.univ : Set Y) (⋂ m : ℕ, G m) := by
        rw [Set.disjoint_iff]
        rintro y ⟨-, hyG⟩
        have hsec := verticalSection_iInter_rect_eq D F x
        have hyR : y ∈ {z : Y | (x, z) ∈ R} := by
          dsimp only [R]
          rw [hsec]
          exact hyG
        exact hno_y y hyR
      obtain ⟨u, huG_disj⟩ := isCompact_univ.elim_finite_subfamily_closed G hG_closed hG_disj
      let u' : Finset ℕ := u.filter fun m ↦ x ∉ D m
      have hsub : (⋂ m ∈ u', F m) ⊆ ⋂ m ∈ u, G m := by
        intro y hy
        simp only [mem_iInter] at hy ⊢
        intro m hm
        by_cases hx : x ∈ D m
        · simp only [G, hx, ↓reduceIte, mem_univ]
        · simp only [G, hx, ↓reduceIte]
          exact hy m (Finset.mem_filter.mpr ⟨hm, hx⟩)
      have hu'_empty : (⋂ m ∈ u', F m) = ∅ := by
        ext y
        simp only [mem_empty_iff_false, iff_false]
        intro hy
        exact Set.disjoint_iff.mp huG_disj ⟨trivial, hsub hy⟩
      obtain ⟨m, hm_u', hxm⟩ := h_all u' hu'_empty
      exact (Finset.mem_filter.mp hm_u').2 hxm
  change MeasurableSet (Prod.fst '' R)
  rw [hproj]
  refine MeasurableSet.iInter fun u ↦ MeasurableSet.iInter fun _ ↦ ?_
  exact u.measurableSet_biUnion fun m _ ↦ hD m

/-- **Compact-Codomain Rectangular Closed-Section Borel Uniformization**: over any measurable space
`X` and compact Polish Borel space `Y`, every `IsRectClosedInter` subset `C ⊆ X × Y` has measurable
first-coordinate projection `Prod.fst '' C` and admits a product measurable uniformization
`S ⊆ C`. -/
theorem IsRectClosedInter.exists_borel_uniformization {X Y : Type*} [MeasurableSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {C : Set (X × Y)} (hC : IsRectClosedInter C) :
    MeasurableSet (Prod.fst '' C) ∧
      ∃ S : Set (X × Y), MeasurableSet S ∧ IsUniformization S C := by
  let Dom : Set X := Prod.fst '' C
  have hDom : MeasurableSet Dom := hC.measurableSet_fst_image
  let Φ : ↥Dom → Set Y := fun u ↦ {y : Y | (u.val, y) ∈ C}
  have hΦ_ne : ∀ u : ↥Dom, (Φ u).Nonempty := by
    rintro ⟨x, ⟨⟨_, y⟩, hpC, rfl⟩⟩
    exact ⟨y, hpC⟩
  have hΦ_closed : ∀ u : ↥Dom, IsClosed (Φ u) := fun u ↦ hC.isClosed_verticalSection u.val
  have hΦ_effros : MeasureTheory.IsEffrosMeasurable Φ := by
    rw [MeasureTheory.isEffrosMeasurable_iff]
    intro O hO
    obtain ⟨W, hW_open, hOc_eq⟩ := isGδ_iff_eq_iInter_nat.mp hO.isClosed_compl.isGδ
    have hO_eq : O = ⋃ k : ℕ, (W k)ᶜ := by
      rw [← compl_compl O, hOc_eq, compl_iInter]
    rw [hO_eq, SetValuedMap.preimage_iUnion]
    refine MeasurableSet.iUnion fun k ↦ ?_
    have hpre :
        SetValuedMap.preimage Φ (W k)ᶜ =
          Subtype.val ⁻¹' (Prod.fst '' (C ∩ (Set.univ ×ˢ (W k)ᶜ))) := by
      ext u
      simp only [Φ, SetValuedMap.mem_preimage_iff, Set.Nonempty, mem_inter_iff, mem_ofPred_eq,
        mem_preimage, mem_image, Prod.exists, mem_prod, mem_univ, true_and, exists_and_right,
        exists_eq_right]
    rw [hpre]
    have hCk : IsRectClosedInter (C ∩ (Set.univ ×ˢ (W k)ᶜ)) :=
      hC.inter (isRectClosedInter_univ_prod (hW_open k).isClosed_compl)
    exact measurable_subtypeVal hCk.measurableSet_fst_image
  obtain ⟨ρ, hρ_sel⟩ :=
    MeasureTheory.exists_everywhereMeasurableSelection_of_isEffrosMeasurable
      hΦ_ne hΦ_closed hΦ_effros
  obtain ⟨hρ_meas, hρ_mem⟩ := MeasureTheory.isEverywhereMeasurableSelection_iff.mp hρ_sel
  let S : Set (X × Y) := {p : X × Y | ∃ hu : p.1 ∈ Dom, p.2 = ρ ⟨p.1, hu⟩}
  have hS_meas : MeasurableSet S := by
    let G : Set (↥Dom × Y) := (fun q : ↥Dom × Y ↦ (q.2, ρ q.1)) ⁻¹' diagonal Y
    have hG_meas : MeasurableSet G :=
      (measurable_snd.prodMk (hρ_meas.comp measurable_fst)) isClosed_diagonal.measurableSet
    have himg : Prod.map (Subtype.val : ↥Dom → X) (id : Y → Y) '' G = S := by
      refine Subset.antisymm ?_ ?_
      · rintro _ ⟨⟨⟨x, hx⟩, y⟩, hyG, rfl⟩
        exact ⟨hx, hyG⟩
      · rintro ⟨x, y⟩ ⟨hx, hy⟩
        exact ⟨(⟨x, hx⟩, y), hy, rfl⟩
    rw [← himg]
    have hemb : MeasurableEmbedding (Prod.map (Subtype.val : ↥Dom → X) (id : Y → Y)) :=
      (MeasurableEmbedding.subtypeVal hDom).prodMap MeasurableEmbedding.id
    exact hemb.measurableSet_image.mpr hG_meas
  have hS_unif : IsUniformization S C := by
    rw [isUniformization_iff]
    refine ⟨?_, ?_, ?_⟩
    · rintro ⟨x, y⟩ ⟨hx, hy⟩
      dsimp only at hx hy
      rw [hy]
      exact hρ_mem ⟨x, hx⟩
    · rintro x ⟨y, hxy⟩
      have hx : x ∈ Dom := ⟨(x, y), hxy, rfl⟩
      exact ⟨ρ ⟨x, hx⟩, hx, rfl⟩
    · rintro x y₁ y₂ ⟨hx₁, hy₁⟩ ⟨_, hy₂⟩
      dsimp only at hx₁ hy₁ hy₂
      exact hy₁.trans hy₂.symm
  exact ⟨hDom, S, hS_meas, hS_unif⟩

/-! ### Countable-union uniformization gluing -/

/-- **Countable-Union Uniformization Gluing**: if `(C n)_{n ∈ ℕ}` is a sequence of relations in
`X × Y` over measurable spaces `X` and `Y` such that each first-coordinate projection
`Prod.fst '' C n` is measurable in `X` and each `C n` admits a product measurable uniformization,
then `Prod.fst '' (⋃ n : ℕ, C n)` is measurable in `X` and `⋃ n : ℕ, C n` admits a product
measurable uniformization. -/
theorem exists_borel_uniformization_iUnion {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    {C : ℕ → Set (X × Y)}
    (hdom : ∀ n : ℕ, MeasurableSet (Prod.fst '' C n))
    (hunif : ∀ n : ℕ, ∃ S : Set (X × Y), MeasurableSet S ∧ IsUniformization S (C n)) :
    MeasurableSet (Prod.fst '' (⋃ n : ℕ, C n)) ∧
      ∃ S : Set (X × Y), MeasurableSet S ∧ IsUniformization S (⋃ n : ℕ, C n) := by
  classical
  have hdom_union : MeasurableSet (Prod.fst '' (⋃ n : ℕ, C n)) := by
    rw [image_iUnion]
    exact MeasurableSet.iUnion hdom
  choose S hS_meas hS_unif using hunif
  let Dom : ℕ → Set X := fun n ↦ Prod.fst '' C n
  let Dom' : ℕ → Set X := fun n ↦ Dom n \ ⋃ k < n, Dom k
  have hDom'_meas : ∀ n : ℕ, MeasurableSet (Dom' n) := fun n ↦
    (hdom n).diff (MeasurableSet.iUnion fun k ↦ MeasurableSet.iUnion fun _ : k < n ↦ hdom k)
  have hDom'_uniq : ∀ {x : X} {n₁ n₂ : ℕ}, x ∈ Dom' n₁ → x ∈ Dom' n₂ → n₁ = n₂ := by
    intro x n₁ n₂ hx₁ hx₂
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exfalso
      exact hx₂.2 (mem_iUnion₂.mpr ⟨n₁, hlt, hx₁.1⟩)
    · rfl
    · exfalso
      exact hx₁.2 (mem_iUnion₂.mpr ⟨n₂, hgt, hx₂.1⟩)
  let S_tot : Set (X × Y) := ⋃ n : ℕ, (S n ∩ (Dom' n ×ˢ Set.univ))
  have hS_tot_meas : MeasurableSet S_tot :=
    MeasurableSet.iUnion fun n ↦ (hS_meas n).inter ((hDom'_meas n).prod MeasurableSet.univ)
  have hS_tot_unif : IsUniformization S_tot (⋃ n : ℕ, C n) := by
    rw [isUniformization_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro p hp
      obtain ⟨n, hpSn, -⟩ := mem_iUnion.mp hp
      exact mem_iUnion.mpr ⟨n, (hS_unif n).subset hpSn⟩
    · rintro x ⟨y, hxy⟩
      obtain ⟨n, hxy_n⟩ := mem_iUnion.mp hxy
      have hex : ∃ m : ℕ, x ∈ Dom m := ⟨n, (x, y), hxy_n, rfl⟩
      let n₀ : ℕ := Nat.find hex
      have hxn₀ : x ∈ Dom n₀ := Nat.find_spec hex
      have hx_dom' : x ∈ Dom' n₀ := by
        refine ⟨hxn₀, ?_⟩
        intro hx_lt
        obtain ⟨k, hk_lt, hxk⟩ := mem_iUnion₂.mp hx_lt
        exact Nat.find_min hex hk_lt hxk
      obtain ⟨⟨_, y₀⟩, hy₀C, rfl⟩ := hxn₀
      obtain ⟨y₁, hy₁S⟩ := (hS_unif n₀).exists_mem ⟨y₀, hy₀C⟩
      exact ⟨y₁, mem_iUnion.mpr ⟨n₀, hy₁S, hx_dom', trivial⟩⟩
    · intro x y₁ y₂ h₁ h₂
      obtain ⟨n₁, hy₁S, hx₁, -⟩ := mem_iUnion.mp h₁
      obtain ⟨n₂, hy₂S, hx₂, -⟩ := mem_iUnion.mp h₂
      have hn : n₁ = n₂ := hDom'_uniq hx₁ hx₂
      subst hn
      exact (hS_unif n₁).eq_of_mem hy₁S hy₂S
  exact ⟨hdom_union, S_tot, hS_tot_meas, hS_tot_unif⟩

/-! ### Concrete witnesses on `ℝ × ℝ` -/

/-- Concrete positive witness on `ℝ × ℝ`: the closed unit square `[0, 1] × [0, 1]` satisfies
`IsRectClosedInter`. -/
theorem isRectClosedInter_unitSquare_real :
    IsRectClosedInter (Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) := by
  have heq :
      Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1 =
        (Set.Icc (0 : ℝ) 1 ×ˢ Set.univ) ∩ (Set.univ ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext ⟨x, y⟩
    simp only [mem_prod, mem_inter_iff, mem_univ, and_true, true_and]
  rw [heq]
  exact (isRectClosedInter_prod_univ measurableSet_Icc).inter
    (isRectClosedInter_univ_prod isClosed_Icc)

/-- Concrete negative witness on `ℝ × ℝ`: the Borel rectangle `{0} × (0, 1)` does not satisfy
`IsRectClosedInter`, because its vertical section over `0` is the non-closed open interval
`(0, 1)`. -/
theorem not_isRectClosedInter_singleton_prod_Ioo_real :
    ¬ IsRectClosedInter (({(0 : ℝ)} : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1) := by
  intro h
  have hsec :
      {y : ℝ | ((0 : ℝ), y) ∈ ({(0 : ℝ)} : Set ℝ) ×ˢ Set.Ioo (0 : ℝ) 1} = Set.Ioo (0 : ℝ) 1 := by
    ext y
    simp
  have hclosed : IsClosed (Set.Ioo (0 : ℝ) 1) := hsec ▸ h.isClosed_verticalSection 0
  have hmem : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
    rw [closure_Ioo (zero_ne_one : (0 : ℝ) ≠ 1)]
    exact left_mem_Icc.mpr zero_le_one
  rw [hclosed.closure_eq] at hmem
  exact lt_irrefl (0 : ℝ) hmem.1

end Descriptive
