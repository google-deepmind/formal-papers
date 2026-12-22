module

public import PaperLib.SetTheory.Descriptive.Defs
public import PaperLib.SetTheory.Descriptive.LusinNovikov
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Topology.Baire.CompleteMetrizable
import TauCeti.SetTheory.Descriptive.GZeroDichotomy

/-!
# Countable Lusin–Novikov Uniformization, Borel Orientations, and Locally Finite Borel Graphs

Countable-union and countable-section Lusin–Novikov uniformization on standard Borel spaces,
forward-image and Borel-transversal measurability for bounded-to-one and countable-fiber maps, and
Borel orientations, neighbor/ball/component enumerations, and graph metrics on locally finite and
bounded-degree Borel graphs.

## Main declarations

- `Descriptive.countableUnionSelector`, `Descriptive.countableUnionSectionFn`,
  `MeasurableSet.fst_image_iUnion_of_encard_verticalSection_le`,
  `MeasurableSet.exists_countable_encard_verticalSection_le_one`,
  `MeasurableSet.fst_image_of_countable_verticalSection`: countable-union and countable-section
  Lusin–Novikov uniformization, section enumeration, and Borel projection measurability.
- `Descriptive.fiberGraph`, `Descriptive.borelSectionSet`,
  `Descriptive.countableUnionBorelSectionSet`,
  `Measurable.measurableSet_image_of_encard_preimage_le`,
  `Measurable.measurableSet_image_of_iUnion_encard_preimage_le`,
  `Measurable.measurableSet_image_of_countable_preimage`: Borel images and measurable transversals.
- `SimpleGraph.adjSet`, `SimpleGraph.reflAdjSet`, `SimpleGraph.equivRelSet`,
  `SimpleGraph.reachableComponent`, `SimpleGraph.distRelSet`, `SimpleGraph.vertexMetricBall`,
  `SimpleGraph.borelOrientation`, `SimpleGraph.borelNeighborFn`, `SimpleGraph.borelBallOneFn`,
  `SimpleGraph.borelComponentEnum`: graph relation sets, Borel orientations, and section maps.
- `SimpleGraph.IsLocallyFiniteBorelGraph.measurableSet_edist_le`,
  `SimpleGraph.IsLocallyFiniteBorelGraph.measurableSet_edist_eq`,
  `SimpleGraph.IsLocallyFiniteBorelGraph.measurable_edist`,
  `SimpleGraph.IsLocallyFiniteBorelGraph.isBorel_reachableSetoid`,
  `SimpleGraph.IsLocallyFiniteBorelGraph.isCountableBorel_reachableSetoid`: graph distance
  measurability and countable Borel connectedness for locally finite Borel graphs.
-/

@[expose] public section

open Filter Function MeasureTheory PiNat Set Topology

namespace Descriptive
section CountableUnionLusinNovikov
variable {X Y : Type*}
/-- The vertical section of `⋃ i, R i` at `x : X` is `⋃ i, verticalSection (R i) x`. -/
@[simp, grind =] theorem verticalSection_iUnion {ι : Sort*} (R : ι → Set (X × Y)) (x : X) :
    verticalSection (⋃ i, R i) x = ⋃ i, verticalSection (R i) x := by
  ext y; simp [mem_verticalSection]
variable [MeasurableSpace Y] [StandardBorelSpace Y]
/-- Canonical Borel selector for `⋃ n : ℕ, R n`, picking `borelSectionSelector (R n₀) x` at the
least `n₀` with `x ∈ Prod.fst '' R n₀` and `borelMin ∅` outside the union domain. -/
noncomputable def countableUnionSelector [Nonempty Y] (R : ℕ → Set (X × Y)) (x : X) : Y :=
  @dite _ (∃ n : ℕ, x ∈ Prod.fst '' R n) (Classical.propDecidable _)
    (fun h ↦ borelSectionSelector (R (@Nat.find _ (Classical.decPred _) h)) x)
    (fun _ ↦ borelMin (∅ : Set Y))

theorem countableUnionSelector_def [Nonempty Y] (R : ℕ → Set (X × Y)) (x : X) :
    countableUnionSelector R x = @dite _ (∃ n, x ∈ Prod.fst '' R n) (Classical.propDecidable _)
      (fun h ↦ borelSectionSelector (R (@Nat.find _ (Classical.decPred _) h)) x)
      (fun _ ↦ borelMin (∅ : Set Y)) := rfl

/-- When each `verticalSection (R n) x` is finite and `x ∈ Prod.fst '' (⋃ n, R n)`,
`(x, countableUnionSelector R x) ∈ ⋃ n, R n`. -/
theorem mem_iUnion_countableUnionSelector [Nonempty Y] {R : ℕ → Set (X × Y)}
    (hfin : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).Finite) {x : X}
    (hx : x ∈ Prod.fst '' (⋃ n : ℕ, R n)) :
    (x, countableUnionSelector R x) ∈ ⋃ n : ℕ, R n := by
  have hex : ∃ n : ℕ, x ∈ Prod.fst '' R n := by rwa [Set.image_iUnion, Set.mem_iUnion] at hx
  let n₀ := @Nat.find _ (Classical.decPred _) hex
  have hn₀ : x ∈ Prod.fst '' R n₀ := @Nat.find_spec _ (Classical.decPred _) hex
  refine Set.mem_iUnion.mpr ⟨n₀, ?_⟩; rw [countableUnionSelector_def]; split_ifs
  simpa [borelSectionSelector_def, ← mem_verticalSection] using
    borelMin_mem (verticalSection_nonempty_iff.mpr hn₀) (hfin n₀ x)

/-- Countable family of Borel section maps covering `⋃ n : ℕ, R n` via `Nat.unpair k`. -/
noncomputable def countableUnionSectionFn [Nonempty Y] (R : ℕ → Set (X × Y)) (M : ℕ → ℕ)
    (k : ℕ) (x : X) : Y :=
  @dite _ ((Nat.unpair k).2 < M (Nat.unpair k).1 ∧ x ∈ Prod.fst '' R (Nat.unpair k).1)
    (Classical.propDecidable _)
    (fun h ↦ borelSectionFn (R (Nat.unpair k).1) (M (Nat.unpair k).1) ⟨(Nat.unpair k).2, h.1⟩ x)
    (fun _ ↦ countableUnionSelector R x)

theorem countableUnionSectionFn_def [Nonempty Y] (R : ℕ → Set (X × Y)) (M : ℕ → ℕ)
    (k : ℕ) (x : X) : countableUnionSectionFn R M k x =
      @dite _ ((Nat.unpair k).2 < M (Nat.unpair k).1 ∧ x ∈ Prod.fst '' R (Nat.unpair k).1)
        (Classical.propDecidable _)
        (fun h ↦ borelSectionFn (R (Nat.unpair k).1) (M (Nat.unpair k).1) ⟨(Nat.unpair k).2, h.1⟩ x)
        (fun _ ↦ countableUnionSelector R x) := rfl

/-- For `x ∈ Prod.fst '' (⋃ n : ℕ, R n)`, `Set.range (fun k ↦ countableUnionSectionFn R M k x)`
equals `verticalSection (⋃ n : ℕ, R n) x`. -/
theorem range_countableUnionSectionFn_eq_verticalSection [Nonempty Y] {R : ℕ → Set (X × Y)}
    {M : ℕ → ℕ} (hM : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).encard ≤ M n) {x : X}
    (hx : x ∈ Prod.fst '' (⋃ n : ℕ, R n)) :
    Set.range (fun k : ℕ ↦ countableUnionSectionFn R M k x) =
      verticalSection (⋃ n : ℕ, R n) x := by
  ext y; simp only [Set.mem_range]; constructor
  · rintro ⟨k, rfl⟩; rw [countableUnionSectionFn_def]; split_ifs with h
    · rw [verticalSection_iUnion, Set.mem_iUnion]; refine ⟨(Nat.unpair k).1, ?_⟩
      rw [← range_borelSectionFn_eq_verticalSection (hM (Nat.unpair k).1) h.2]
      exact ⟨⟨(Nat.unpair k).2, h.1⟩, rfl⟩
    · rw [mem_verticalSection]
      exact mem_iUnion_countableUnionSelector
        (fun n x' ↦ Set.finite_of_encard_le_coe (hM n x')) hx
  · intro hy; rw [verticalSection_iUnion, Set.mem_iUnion] at hy; rcases hy with ⟨n, hyn⟩
    have hxn : x ∈ Prod.fst '' R n := verticalSection_nonempty_iff.mp ⟨y, hyn⟩
    rw [← range_borelSectionFn_eq_verticalSection (hM n) hxn] at hyn
    rcases hyn with ⟨⟨m, hm⟩, rfl⟩; refine ⟨Nat.pair n m, ?_⟩; rw [countableUnionSectionFn_def]
    have h1 : (Nat.unpair (Nat.pair n m)).1 = n := by rw [Nat.unpair_pair]
    have h2 : (Nat.unpair (Nat.pair n m)).2 = m := by rw [Nat.unpair_pair]
    have hcond : (Nat.unpair (Nat.pair n m)).2 < M (Nat.unpair (Nat.pair n m)).1 ∧
        x ∈ Prod.fst '' R (Nat.unpair (Nat.pair n m)).1 := by rw [h1, h2]; exact ⟨hm, hxn⟩
    split_ifs
    have hnp : ∀ a b : ℕ, a = n → b = m → ∀ hb : b < M a,
        borelSectionFn (R a) (M a) ⟨b, hb⟩ x = borelSectionFn (R n) (M n) ⟨m, hm⟩ x := by
      rintro _ _ rfl rfl _; rfl
    exact hnp _ _ h1 h2 hcond.1
variable [MeasurableSpace X] [StandardBorelSpace X]
/-- **Countable-union Lusin–Novikov domain theorem**: `Prod.fst '' (⋃ n : ℕ, R n)` is measurable
when each `R n` is measurable with `(verticalSection (R n) x).encard ≤ M n`. -/
theorem _root_.MeasurableSet.fst_image_iUnion_of_encard_verticalSection_le
    {R : ℕ → Set (X × Y)} (hR : ∀ n : ℕ, MeasurableSet (R n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).encard ≤ M n) :
    MeasurableSet (Prod.fst '' (⋃ n : ℕ, R n)) := by
  rw [Set.image_iUnion]
  exact MeasurableSet.iUnion fun n ↦ (hR n).fst_image_of_encard_verticalSection_le (hM n)

/-- **Countable-union Lusin–Novikov uniformization**: `countableUnionSelector R : X → Y` is
measurable when each `R n` is measurable with vertical sections bounded by `M n`. -/
theorem measurable_countableUnionSelector [Nonempty Y] {R : ℕ → Set (X × Y)}
    (hR : ∀ n : ℕ, MeasurableSet (R n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).encard ≤ M n) :
    Measurable (countableUnionSelector R) := fun B hB ↦ by
  have hD : ∀ n : ℕ, MeasurableSet (Prod.fst '' R n) :=
    fun n ↦ (hR n).fst_image_of_encard_verticalSection_le (hM n)
  let firstDom : ℕ → Set X := fun n ↦ (Prod.fst '' R n) \ ⋃ m < n, Prod.fst '' R m
  have hfirst : ∀ n : ℕ, MeasurableSet (firstDom n) := fun n ↦
    (hD n).diff (MeasurableSet.biUnion (Set.to_countable _) fun m _ ↦ hD m)
  have hmem_first : ∀ (x : X) (hex : ∃ n : ℕ, x ∈ Prod.fst '' R n) (n : ℕ),
      x ∈ firstDom n ↔ @Nat.find _ (Classical.decPred _) hex = n := fun x hex n ↦ by
    simp only [firstDom, Set.mem_sdiff, Set.mem_iUnion, not_exists]
    exact ⟨fun ⟨hxn, hlt⟩ ↦ le_antisymm (@Nat.find_min' _ (Classical.decPred _) hex _ hxn)
        (not_lt.mp fun h ↦ hlt _ h (@Nat.find_spec _ (Classical.decPred _) hex)),
      fun h ↦ h ▸ ⟨@Nat.find_spec _ (Classical.decPred _) hex,
        fun _ hm ↦ @Nat.find_min _ (Classical.decPred _) hex _ hm⟩⟩
  have hpre : countableUnionSelector R ⁻¹' B =
      (⋃ n : ℕ, firstDom n ∩ (borelSectionSelector (R n) ⁻¹' B)) ∪
      ((⋃ n : ℕ, Prod.fst '' R n)ᶜ ∩ {_x : X | borelMin (∅ : Set Y) ∈ B}) := by
    ext x; simp only [Set.mem_preimage, Set.mem_union, Set.mem_iUnion, Set.mem_inter_iff,
      Set.mem_compl_iff]; refine ⟨fun hxB ↦ ?_, ?_⟩
    · rw [countableUnionSelector_def] at hxB; split_ifs at hxB with hex
      · exact Or.inl ⟨_, (hmem_first x hex _).mpr rfl, hxB⟩
      · exact Or.inr ⟨fun ⟨n, hn⟩ ↦ hex ⟨n, hn⟩, hxB⟩
    · rintro (⟨n, hxn, hsel⟩ | ⟨hex, h0B⟩)
      · have hex' : ∃ m : ℕ, x ∈ Prod.fst '' R m := ⟨n, hxn.1⟩
        have hfind : @Nat.find _ (Classical.decPred _) hex' = n := (hmem_first x hex' n).mp hxn
        rw [countableUnionSelector_def]; split_ifs; rwa [hfind]
      · have hex' : ¬ ∃ m : ℕ, x ∈ Prod.fst '' R m := fun ⟨m, hm⟩ ↦ hex ⟨m, hm⟩
        rw [countableUnionSelector_def]; split_ifs; exact h0B
  rw [hpre]
  exact MeasurableSet.union (MeasurableSet.iUnion fun n ↦ (hfirst n).inter
    ((hR n).measurable_borelSectionSelector (hM n) hB))
    ((MeasurableSet.iUnion hD).compl.inter (MeasurableSet.const _))

/-- Each `countableUnionSectionFn R M k : X → Y` is measurable whenever each `R n` is measurable
with vertical sections bounded by `M n`. -/
theorem measurable_countableUnionSectionFn [Nonempty Y] {R : ℕ → Set (X × Y)}
    (hR : ∀ n : ℕ, MeasurableSet (R n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).encard ≤ M n) (k : ℕ) :
    Measurable (countableUnionSectionFn R M k) := by
  classical
  by_cases hk : (Nat.unpair k).2 < M (Nat.unpair k).1
  · have heq : countableUnionSectionFn R M k = (Prod.fst '' R (Nat.unpair k).1).piecewise
        (borelSectionFn (R (Nat.unpair k).1) (M (Nat.unpair k).1) ⟨(Nat.unpair k).2, hk⟩)
        (countableUnionSelector R) := by
      ext x; rw [countableUnionSectionFn_def, Set.piecewise]
      by_cases hx : x ∈ Prod.fst '' R (Nat.unpair k).1
      · have hc : (Nat.unpair k).2 < M (Nat.unpair k).1 ∧ x ∈ Prod.fst '' R (Nat.unpair k).1 :=
          ⟨hk, hx⟩
        split_ifs; rfl
      · have hc : ¬ ((Nat.unpair k).2 < M (Nat.unpair k).1 ∧ x ∈ Prod.fst '' R (Nat.unpair k).1) :=
          fun h ↦ hx h.2
        split_ifs; rfl
    rw [heq]
    exact Measurable.piecewise
      ((hR (Nat.unpair k).1).fst_image_of_encard_verticalSection_le (hM (Nat.unpair k).1))
      ((hR (Nat.unpair k).1).measurable_borelSectionFn (hM (Nat.unpair k).1)
        ⟨(Nat.unpair k).2, hk⟩) (measurable_countableUnionSelector hR hM)
  · have heq : countableUnionSectionFn R M k = countableUnionSelector R := by
      ext x
      have hc : ¬ ((Nat.unpair k).2 < M (Nat.unpair k).1 ∧ x ∈ Prod.fst '' R (Nat.unpair k).1) :=
        fun h ↦ hk h.1
      rw [countableUnionSectionFn_def]; split_ifs; rfl
    rw [heq]; exact measurable_countableUnionSelector hR hM

private lemma eq_prependWord_of_orientedGS_invariant {α : Type*} {ψ : (ℕ → Bool) → α}
    (hinv : ∀ ⦃y z⦄, (y, z) ∈ TauCeti.orientedGS TauCeti.canonicalWords → ψ y = ψ z) :
    ∀ (n : ℕ) (u : List Bool), u.length = n → ∀ t : ℕ → Bool,
      ψ (prependWord u t) = ψ (prependWord (List.replicate n false) t)
  | 0, u, hu, _ => by obtain rfl := List.length_eq_zero_iff.mp hu; rfl
  | n + 1, u, hu, t => by
    have hne : u ≠ [] := List.ne_nil_of_length_eq_add_one hu
    obtain ⟨v, b, rfl⟩ : ∃ (v : List Bool) (b : Bool), u = v ++ [b] :=
      ⟨u.dropLast, u.getLast hne, (List.dropLast_append_getLast hne).symm⟩
    have hv : v.length = n := by simpa using hu
    let t₁ : ℕ → Bool := prependWord [b] t; let t₀ : ℕ → Bool := prependWord [false] t
    have h1 : ψ (prependWord (v ++ [b]) t) = ψ (prependWord (TauCeti.canonicalWord n ++ [b]) t) :=
      by rw [prependWord_append, eq_prependWord_of_orientedGS_invariant hinv n v hv t₁,
        ← eq_prependWord_of_orientedGS_invariant hinv n (TauCeti.canonicalWord n)
          (TauCeti.length_canonicalWord n) t₁, ← prependWord_append]
    have h2 : ψ (prependWord (TauCeti.canonicalWord n ++ [b]) t) =
        ψ (prependWord (TauCeti.canonicalWord n ++ [false]) t) := by
      cases b
      · rfl
      · exact (hinv (TauCeti.prependWord_mem_orientedGS
          (TauCeti.canonicalWord_mem_canonicalWords n) t)).symm
    have h3 : ψ (prependWord (TauCeti.canonicalWord n ++ [false]) t) =
        ψ (prependWord (List.replicate (n + 1) false) t) := by
      rw [prependWord_append, eq_prependWord_of_orientedGS_invariant hinv n
        (TauCeti.canonicalWord n) (TauCeti.length_canonicalWord n) t₀,
        ← prependWord_append, List.replicate_succ']
    exact h1.trans (h2.trans h3)

private lemma eq_of_eZero_of_orientedGS_invariant {α : Type*} {ψ : (ℕ → Bool) → α}
    (hinv : ∀ ⦃y z⦄, (y, z) ∈ TauCeti.orientedGS TauCeti.canonicalWords → ψ y = ψ z)
    {y z : ℕ → Bool} (hyz : TauCeti.eZero y z) : ψ y = ψ z := by
  obtain ⟨n, hn⟩ := eventually_atTop.mp (TauCeti.eZero_iff.mp hyz)
  let t : ℕ → Bool := fun k ↦ y (n + k)
  have ht_z : t = fun k ↦ z (n + k) := funext fun k ↦ hn (n + k) (Nat.le_add_right n k)
  let uy : List Bool := List.ofFn (fun i : Fin n ↦ y i.val)
  let uz : List Bool := List.ofFn (fun i : Fin n ↦ z i.val)
  have hy_eq : prependWord uy t = y := by
    simpa [uy, List.length_ofFn] using
      prependWord_eq_self (w := uy) (y := y) (fun i hi ↦ by simp [uy, List.getElem_ofFn])
  have hz_eq : prependWord uz t = z := by
    simpa [uz, List.length_ofFn, ← ht_z] using
      prependWord_eq_self (w := uz) (y := z) (fun i hi ↦ by simp [uz, List.getElem_ofFn])
  rw [← hy_eq, ← hz_eq, eq_prependWord_of_orientedGS_invariant hinv n uy List.length_ofFn t,
    eq_prependWord_of_orientedGS_invariant hinv n uz List.length_ofFn t]

private lemma hasCountableBorelColoring_fiber_neq_polish {S : Type*}
    [TopologicalSpace S] [PolishSpace S] [MeasurableSpace S] [BorelSpace S] {π : S → X}
    (hπ : Measurable π) (hcnt : ∀ x : X, (π ⁻¹' {x}).Countable) :
    SetRel.HasCountableBorelColoring {q : S × S | π q.1 = π q.2 ∧ q.1 ≠ q.2} := by
  by_contra hcol
  let G : SetRel S S := {q : S × S | π q.1 = π q.2 ∧ q.1 ≠ q.2}
  have hGm : MeasurableSet G :=
    ((hπ.comp measurable_fst).measurableSet_eq_of_standardBorel
      (hπ.comp measurable_snd)).inter measurableSet_diagonal.compl
  obtain ⟨φ, hφ_cont, hφG⟩ := TauCeti.exists_continuous_orientedGS_hom hGm.analyticSet
    TauCeti.sparseWords_canonicalWords hcol
  let f : (ℕ → Bool) → X := π ∘ φ; let ψ : (ℕ → Bool) → ℝ := embeddingReal X ∘ f
  have hψ_meas : Measurable ψ :=
    (measurable_embeddingReal X).comp (hπ.comp hφ_cont.measurable)
  have hf_inv : ∀ ⦃y z : ℕ → Bool⦄, TauCeti.eZero y z → f y = f z :=
    fun _ _ hyz ↦ eq_of_eZero_of_orientedGS_invariant (ψ := f) (fun _ _ h ↦ (hφG h).1) hyz
  have hres_q : ∀ q : ℚ, ∃ C : Set (ℕ → Bool), C ∈ residual (ℕ → Bool) ∧
      (C = ψ ⁻¹' Ioi (q : ℝ) ∨ C = (ψ ⁻¹' Ioi (q : ℝ))ᶜ) := fun q ↦ by
    let B : Set (ℕ → Bool) := ψ ⁻¹' Ioi (q : ℝ)
    have hBm : BaireMeasurableSet B := (hψ_meas measurableSet_Ioi).baireMeasurableSet
    have hBinv : Quotient.mk TauCeti.eZero ⁻¹' (Quotient.mk TauCeti.eZero '' B) = B := by
      refine Subset.antisymm ?_ (subset_preimage_image (Quotient.mk TauCeti.eZero) B)
      rintro z ⟨w, hwB, hwz⟩
      have heq : ψ w = ψ z := congrArg (embeddingReal X) (hf_inv (Quotient.exact hwz))
      exact show ψ z ∈ Ioi (q : ℝ) from heq ▸ hwB
    rcases TauCeti.isMeagre_or_mem_residual_of_eZero_invariant hBm hBinv with hm | hr
    · exact ⟨Bᶜ, hm, Or.inr rfl⟩
    · exact ⟨B, hr, Or.inl rfl⟩
  choose C hC_res hC_dec using hres_q
  have hI : (⋂ q : ℚ, C q) ∈ residual (ℕ → Bool) := countable_iInter_mem.2 hC_res
  obtain ⟨z₀, hz₀⟩ := (dense_of_mem_residual hI).nonempty
  let x₀ : X := f z₀
  have hsub_const : ⋂ q : ℚ, C q ⊆ f ⁻¹' {x₀} := fun z hz ↦ by
    refine (measurableEmbedding_embeddingReal X).injective (by_contra fun hne ↦ ?_)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨q, hzq, hqz₀⟩ := exists_rat_btwn hlt
      rcases hC_dec q with hEq | hEq
      · have hzC : z ∈ ψ ⁻¹' Ioi (q : ℝ) := hEq ▸ mem_iInter.mp hz q
        exact not_lt_of_ge (le_of_lt hzq) hzC
      · have hz₀C : z₀ ∈ (ψ ⁻¹' Ioi (q : ℝ))ᶜ := hEq ▸ mem_iInter.mp hz₀ q; exact hz₀C hqz₀
    · obtain ⟨q, hz₀q, hqz⟩ := exists_rat_btwn hgt
      rcases hC_dec q with hEq | hEq
      · have hz₀C : z₀ ∈ ψ ⁻¹' Ioi (q : ℝ) := hEq ▸ mem_iInter.mp hz₀ q
        exact not_lt_of_ge (le_of_lt hz₀q) hz₀C
      · have hzC : z ∈ (ψ ⁻¹' Ioi (q : ℝ))ᶜ := hEq ▸ mem_iInter.mp hz q; exact hzC hqz
  have hnot_meagre : ¬ IsMeagre (f ⁻¹' {x₀}) :=
    not_isMeagre_of_mem_residual (Filter.mem_of_superset hI hsub_const)
  have hcov : (f ⁻¹' {x₀})ᶜ = ⋂ s ∈ π ⁻¹' {x₀}, (φ ⁻¹' {s})ᶜ := by
    ext z; simp only [f, Function.comp_apply, mem_compl_iff, mem_preimage, mem_singleton_iff,
      mem_iInter]; exact ⟨fun h s hs hφ ↦ h (hφ ▸ hs), fun h hπz ↦ h (φ z) hπz rfl⟩
  have hex_s : ∃ s ∈ π ⁻¹' {x₀}, ¬ IsMeagre (φ ⁻¹' {s}) := by
    by_contra! hall
    have hres_s : (f ⁻¹' {x₀})ᶜ ∈ residual (ℕ → Bool) := by
      rw [hcov]; exact (countable_bInter_mem (hcnt x₀)).2 hall
    exact hnot_meagre hres_s
  obtain ⟨s₀, -, hs₀_nm⟩ := hex_s
  have hs₀_closed : IsClosed (φ ⁻¹' {s₀}) := isClosed_singleton.preimage hφ_cont
  have hint_ne : (interior (φ ⁻¹' {s₀})).Nonempty := by
    by_contra hemp; rw [not_nonempty_iff_eq_empty] at hemp
    exact hs₀_nm (IsNowhereDense.isMeagre (by rw [IsNowhereDense, hs₀_closed.closure_eq, hemp]))
  obtain ⟨w₀, hw₀⟩ := hint_ne
  obtain ⟨-, ⟨u₀, n₀, rfl⟩, -, hcyl_sub⟩ :=
    (isTopologicalBasis_cylinders fun _ : ℕ ↦ Bool).exists_subset_of_mem_open hw₀ isOpen_interior
  have hwc_sub : wordCylinder (res u₀ n₀).reverse ⊆ φ ⁻¹' {s₀} := by
    rw [wordCylinder_reverse_res]; exact hcyl_sub.trans interior_subset
  obtain ⟨s, hs, hpref⟩ :=
    TauCeti.denseWords_iff.mp TauCeti.denseWords_canonicalWords (res u₀ n₀).reverse
  have hs_sub : wordCylinder s ⊆ φ ⁻¹' {s₀} := hpref.wordCylinder_subset.trans hwc_sub
  let t₀ : ℕ → Bool := fun _ ↦ false
  have h0 : φ (prependWord (s ++ [false]) t₀) = s₀ :=
    hs_sub ((List.prefix_append s [false]).wordCylinder_subset (prependWord_mem_wordCylinder _ t₀))
  have h1 : φ (prependWord (s ++ [true]) t₀) = s₀ :=
    hs_sub ((List.prefix_append s [true]).wordCylinder_subset (prependWord_mem_wordCylinder _ t₀))
  exact (hφG (TauCeti.prependWord_mem_orientedGS hs t₀)).2 (h0.trans h1.symm)

/-- **Lusin–Novikov countable-section decomposition**: any measurable `R : Set (X × Y)` on standard
Borel spaces with countable vertical sections is a countable union of measurable partial graphs. -/
theorem _root_.MeasurableSet.exists_countable_encard_verticalSection_le_one
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (verticalSection R x).Countable) :
    ∃ P : ℕ → Set (X × Y), (∀ n : ℕ, MeasurableSet (P n)) ∧
      (∀ (n : ℕ) (x : X), (verticalSection (P n) x).encard ≤ 1) ∧ (⋃ n : ℕ, P n) = R := by
  have : StandardBorelSpace R := hR.standardBorel
  let τR : TopologicalSpace R := (upgradeStandardBorel R).toTopologicalSpace
  have : @PolishSpace R τR := (upgradeStandardBorel R).toPolishSpace
  have : @BorelSpace R τR _ := (upgradeStandardBorel R).toBorelSpace
  let π : R → X := fun r ↦ r.val.1
  have hπ_meas : Measurable π := measurable_fst.comp measurable_subtypeVal
  have hπ_cnt : ∀ x : X, (π ⁻¹' {x}).Countable := fun x ↦ by
    refine (((hcnt x).image (fun y ↦ (x, y))).preimage Subtype.coe_injective).mono ?_
    rintro r (hrx : r.val.1 = x)
    exact ⟨r.val.2, by rw [mem_verticalSection, ← hrx]; exact r.property, Prod.ext hrx.symm rfl⟩
  obtain ⟨B, hB, hcov⟩ := SetRel.hasCountableBorelColoring_iff_exists_cover.mp
    (hasCountableBorelColoring_fiber_neq_polish hπ_meas hπ_cnt)
  refine ⟨fun n ↦ Subtype.val '' B n,
    fun n ↦ (MeasurableEmbedding.subtypeVal hR).measurableSet_image.mpr (hB n).1,
    fun n x ↦ ?_, ?_⟩
  · rw [encard_le_one_iff_subsingleton]; rintro y₁ hy₁ y₂ hy₂
    rw [mem_verticalSection, mem_image] at hy₁ hy₂
    obtain ⟨r₁, hr₁B, hr₁eq⟩ := hy₁; obtain ⟨r₂, hr₂B, hr₂eq⟩ := hy₂; by_contra hne
    have hr_ne : r₁ ≠ r₂ := fun h ↦ hne (by
      have := congrArg (fun r : R ↦ r.val.2) h; simpa [hr₁eq, hr₂eq] using this)
    have hπ_eq : π r₁ = π r₂ := by change r₁.val.1 = r₂.val.1; rw [hr₁eq, hr₂eq]
    exact SetRel.isIndependent_iff.mp (hB n).2 hr₁B hr₂B ⟨hπ_eq, hr_ne⟩
  · rw [← image_iUnion, hcov, image_univ, Subtype.range_coe]

/-- **Lusin–Novikov countable-section projection theorem**: `Prod.fst '' R` is measurable when
`R : Set (X × Y)` is measurable and every `verticalSection R x` is countable. -/
theorem _root_.MeasurableSet.fst_image_of_countable_verticalSection
    {R : Set (X × Y)} (hR : MeasurableSet R)
    (hcnt : ∀ x : X, (verticalSection R x).Countable) :
    MeasurableSet (Prod.fst '' R) := by
  obtain ⟨P, hPm, hPsec, hPcov⟩ := hR.exists_countable_encard_verticalSection_le_one hcnt
  rw [← hPcov]
  exact MeasurableSet.fst_image_iUnion_of_encard_verticalSection_le (M := fun _ ↦ 1) hPm
    fun n x ↦ by simpa using hPsec n x
end CountableUnionLusinNovikov

section FiniteToOneBorelImage
variable {X Y : Type*}
/-- Reversed graph `{(y, x) : Y × X | x ∈ s ∧ f x = y}` of `f : X → Y` restricted to `s : Set X`. -/
def fiberGraph (f : X → Y) (s : Set X) : Set (Y × X) := {p : Y × X | p.2 ∈ s ∧ f p.2 = p.1}

theorem fiberGraph_def (f : X → Y) (s : Set X) :
    fiberGraph f s = {p : Y × X | p.2 ∈ s ∧ f p.2 = p.1} := rfl

@[simp, grind =] theorem mem_fiberGraph {f : X → Y} {s : Set X} {p : Y × X} :
    p ∈ fiberGraph f s ↔ p.2 ∈ s ∧ f p.2 = p.1 := Iff.rfl

/-- The vertical section of `fiberGraph f s` at `y : Y` is `s ∩ f ⁻¹' {y}`. -/
@[simp, grind =] theorem verticalSection_fiberGraph (f : X → Y) (s : Set X) (y : Y) :
    verticalSection (fiberGraph f s) y = s ∩ f ⁻¹' {y} := by
  ext x; simp [mem_verticalSection, mem_fiberGraph, eq_comm]

/-- The first projection of `fiberGraph f s` equals `f '' s`. -/
@[simp, grind =] theorem fst_image_fiberGraph (f : X → Y) (s : Set X) :
    Prod.fst '' fiberGraph f s = f '' s := by
  ext y; simp only [Set.mem_image, Prod.exists, mem_fiberGraph]
  exact ⟨fun ⟨_, x, ⟨hxs, hfx⟩, rfl⟩ ↦ ⟨x, hxs, hfx⟩,
    fun ⟨x, hxs, hfx⟩ ↦ ⟨y, x, ⟨hxs, hfx⟩, rfl⟩⟩
variable [MeasurableSpace X]
/-- `fiberGraph f s` is measurable in `Y × X` when `f : X → Y` and `s : Set X` are measurable. -/
theorem _root_.Measurable.measurableSet_fiberGraph [MeasurableSpace Y] [StandardBorelSpace Y]
    {f : X → Y} (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (fiberGraph f s) := by
  rw [fiberGraph_def, Set.ofPred_and]; exact (measurable_snd hs).inter
    ((hf.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst)
variable [StandardBorelSpace X]
/-- Canonical Borel transversal `borelSectionSet f s` selecting the `BorelLE`-least fiber point. -/
def borelSectionSet (f : X → Y) (s : Set X) : Set X :=
  {x : X | x ∈ s ∧ ∀ x' ∈ s, f x' = f x → BorelLE x x'}

theorem borelSectionSet_def (f : X → Y) (s : Set X) :
    borelSectionSet f s = {x : X | x ∈ s ∧ ∀ x' ∈ s, f x' = f x → BorelLE x x'} := rfl

@[simp, grind =] theorem mem_borelSectionSet_iff {f : X → Y} {s : Set X} {x : X} :
    x ∈ borelSectionSet f s ↔ x ∈ s ∧ ∀ x' ∈ s, f x' = f x → BorelLE x x' := Iff.rfl

/-- For nonempty `X` and finite `s ∩ f ⁻¹' {f x}`, `x ∈ borelSectionSet f s` iff
`x ∈ s ∧ borelMin (s ∩ f ⁻¹' {f x}) = x`. -/
theorem mem_borelSectionSet_iff_borelMin_eq [Nonempty X] {f : X → Y} {s : Set X} {x : X}
    (hfin : (s ∩ f ⁻¹' {f x}).Finite) :
    x ∈ borelSectionSet f s ↔ x ∈ s ∧ borelMin (s ∩ f ⁻¹' {f x}) = x := by
  rw [mem_borelSectionSet_iff]; constructor
  · rintro ⟨hxs, hle⟩; have hxm : x ∈ s ∩ f ⁻¹' {f x} := ⟨hxs, rfl⟩
    exact ⟨hxs, borelMin_eq_of_mem_of_forall_borelLE hxm fun x' hx' ↦ hle x' hx'.1 hx'.2⟩
  · rintro ⟨hxs, hmin⟩; have hxm : x ∈ s ∩ f ⁻¹' {f x} := ⟨hxs, rfl⟩
    refine ⟨hxs, fun x' hx's hx'f ↦ ?_⟩
    rw [← hmin]; exact borelLE_borelMin ⟨x, hxm⟩ hfin (show x' ∈ s ∩ f ⁻¹' {f x} from ⟨hx's, hx'f⟩)

theorem borelSectionSet_subset (f : X → Y) (s : Set X) : borelSectionSet f s ⊆ s :=
  fun _ hx ↦ (mem_borelSectionSet_iff.mp hx).1

/-- `f` is injective on `borelSectionSet f s`. -/
theorem injOn_borelSectionSet (f : X → Y) (s : Set X) : Set.InjOn f (borelSectionSet f s) := by
  intro x₁ hx₁ x₂ hx₂ hfx
  obtain ⟨hx₁s, hmin₁⟩ := mem_borelSectionSet_iff.mp hx₁
  obtain ⟨hx₂s, hmin₂⟩ := mem_borelSectionSet_iff.mp hx₂
  exact borelLE_antisymm (hmin₁ x₂ hx₂s hfx.symm) (hmin₂ x₁ hx₁s hfx)

/-- If every fiber `s ∩ f ⁻¹' {y}` is finite, `f` maps `borelSectionSet f s` surjectively onto
`f '' s`. -/
theorem surjOn_borelSectionSet_of_finite_fiber {f : X → Y} {s : Set X}
    (hfin : ∀ y : Y, (s ∩ f ⁻¹' {y}).Finite) :
    Set.SurjOn f (borelSectionSet f s) (f '' s) := by
  rintro y ⟨x₀, hx₀s, rfl⟩; have : Nonempty X := ⟨x₀⟩
  have hne : (s ∩ f ⁻¹' {f x₀}).Nonempty := ⟨x₀, ⟨hx₀s, rfl⟩⟩
  have hmem : borelMin (s ∩ f ⁻¹' {f x₀}) ∈ s ∩ f ⁻¹' {f x₀} := borelMin_mem hne (hfin (f x₀))
  refine ⟨borelMin (s ∩ f ⁻¹' {f x₀}), mem_borelSectionSet_iff.mpr ⟨hmem.1, fun x' hx's hx'f ↦ ?_⟩,
    hmem.2⟩
  have hfx : f (borelMin (s ∩ f ⁻¹' {f x₀})) = f x₀ := hmem.2
  rw [hfx] at hx'f
  exact borelLE_borelMin hne (hfin (f x₀)) (show x' ∈ s ∩ f ⁻¹' {f x₀} from ⟨hx's, hx'f⟩)

/-- If every fiber `s ∩ f ⁻¹' {y}` is finite, `f` bijects `borelSectionSet f s` onto `f '' s`. -/
theorem bijOn_borelSectionSet_of_finite_fiber {f : X → Y} {s : Set X}
    (hfin : ∀ y : Y, (s ∩ f ⁻¹' {y}).Finite) :
    Set.BijOn f (borelSectionSet f s) (f '' s) :=
  ⟨(Set.mapsTo_image f s).mono_left (borelSectionSet_subset f s),
    injOn_borelSectionSet f s, surjOn_borelSectionSet_of_finite_fiber hfin⟩

theorem image_borelSectionSet_of_finite_fiber {f : X → Y} {s : Set X}
    (hfin : ∀ y : Y, (s ∩ f ⁻¹' {y}).Finite) :
    f '' borelSectionSet f s = f '' s := (bijOn_borelSectionSet_of_finite_fiber hfin).image_eq

/-- Stage-wise disjointified Borel transversal of `⋃ n : ℕ, s_seq n` under `f : X → Y`. -/
def countableUnionBorelSectionSet (f : X → Y) (s_seq : ℕ → Set X) : Set X :=
  ⋃ n : ℕ, borelSectionSet f (s_seq n) ∩ f ⁻¹' ((f '' s_seq n) \ ⋃ j < n, f '' s_seq j)

theorem countableUnionBorelSectionSet_def (f : X → Y) (s_seq : ℕ → Set X) :
    countableUnionBorelSectionSet f s_seq =
      ⋃ n : ℕ, borelSectionSet f (s_seq n) ∩ f ⁻¹' ((f '' s_seq n) \ ⋃ j < n, f '' s_seq j) := rfl

theorem countableUnionBorelSectionSet_subset_iUnion (f : X → Y) (s_seq : ℕ → Set X) :
    countableUnionBorelSectionSet f s_seq ⊆ ⋃ n : ℕ, s_seq n := by
  rintro x hx; rw [countableUnionBorelSectionSet_def, Set.mem_iUnion] at hx
  rcases hx with ⟨n, hsec, -⟩; exact Set.mem_iUnion.mpr ⟨n, borelSectionSet_subset f (s_seq n) hsec⟩

/-- `f` is injective on `countableUnionBorelSectionSet f s_seq`. -/
theorem injOn_countableUnionBorelSectionSet (f : X → Y) (s_seq : ℕ → Set X) :
    Set.InjOn f (countableUnionBorelSectionSet f s_seq) := by
  rintro x₁ hx₁ x₂ hx₂ hfx; rw [countableUnionBorelSectionSet_def, Set.mem_iUnion] at hx₁ hx₂
  rcases hx₁ with ⟨n₁, hsec₁, hf₁, hnot₁⟩; rcases hx₂ with ⟨n₂, hsec₂, hf₂, hnot₂⟩
  rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
  · rw [hfx] at hf₁; exact False.elim (hnot₂ (Set.mem_iUnion₂.mpr ⟨n₁, hlt, hf₁⟩))
  · exact injOn_borelSectionSet f (s_seq n₁) hsec₁ hsec₂ hfx
  · rw [← hfx] at hf₂; exact False.elim (hnot₁ (Set.mem_iUnion₂.mpr ⟨n₂, hgt, hf₂⟩))

/-- If each `s_seq n` has finite fibers under `f`, `f` maps `countableUnionBorelSectionSet f s_seq`
surjectively onto `f '' (⋃ n : ℕ, s_seq n)`. -/
theorem surjOn_countableUnionBorelSectionSet_of_finite_fiber {f : X → Y} {s_seq : ℕ → Set X}
    (hfin : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).Finite) :
    Set.SurjOn f (countableUnionBorelSectionSet f s_seq) (f '' (⋃ n : ℕ, s_seq n)) := by
  classical
  rintro y hy
  have hex : ∃ n : ℕ, y ∈ f '' s_seq n := by rwa [Set.image_iUnion, Set.mem_iUnion] at hy
  let n₀ := Nat.find hex
  obtain ⟨x, hxsec, hfx⟩ := surjOn_borelSectionSet_of_finite_fiber (hfin n₀) (Nat.find_spec hex)
  refine ⟨x, ?_, hfx⟩; rw [countableUnionBorelSectionSet_def, Set.mem_iUnion]
  refine ⟨n₀, hxsec, ?_⟩
  simp only [Set.mem_preimage, Set.mem_sdiff, Set.mem_iUnion, not_exists, hfx]
  exact ⟨Nat.find_spec hex, fun j hj hyj ↦ Nat.find_min hex hj hyj⟩

/-- If each `s_seq n` has finite fibers under `f`, `f` bijects
`countableUnionBorelSectionSet f s_seq` onto `f '' (⋃ n : ℕ, s_seq n)`. -/
theorem bijOn_countableUnionBorelSectionSet_of_finite_fiber {f : X → Y} {s_seq : ℕ → Set X}
    (hfin : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).Finite) :
    Set.BijOn f (countableUnionBorelSectionSet f s_seq) (f '' (⋃ n : ℕ, s_seq n)) :=
  ⟨(Set.mapsTo_image f (⋃ n : ℕ, s_seq n)).mono_left
      (countableUnionBorelSectionSet_subset_iUnion f s_seq),
    injOn_countableUnionBorelSectionSet f s_seq,
    surjOn_countableUnionBorelSectionSet_of_finite_fiber hfin⟩

theorem image_countableUnionBorelSectionSet_of_finite_fiber {f : X → Y} {s_seq : ℕ → Set X}
    (hfin : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).Finite) :
    f '' countableUnionBorelSectionSet f s_seq = f '' (⋃ n : ℕ, s_seq n) :=
  (bijOn_countableUnionBorelSectionSet_of_finite_fiber hfin).image_eq
variable [MeasurableSpace Y] [StandardBorelSpace Y]
/-- **Bounded-fiber Borel image theorem**: `f '' s` is measurable when `f : X → Y` is measurable
and `(s ∩ f ⁻¹' {y}).encard ≤ M`. -/
theorem _root_.Measurable.measurableSet_image_of_encard_preimage_le {f : X → Y} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) {M : ℕ} (hM : ∀ y : Y, (s ∩ f ⁻¹' {y}).encard ≤ M) :
    MeasurableSet (f '' s) := by
  rw [← fst_image_fiberGraph f s]
  exact (hf.measurableSet_fiberGraph hs).fst_image_of_encard_verticalSection_le fun y ↦ by
    rw [verticalSection_fiberGraph]; exact hM y

/-- **Countable-bounded-fiber Borel image theorem**: if `s = ⋃ n : ℕ, s_seq n` where each `s_seq n`
is measurable with `(s_seq n ∩ f ⁻¹' {y}).encard ≤ M n`, then `f '' s` is measurable. -/
theorem _root_.Measurable.measurableSet_image_of_iUnion_encard_preimage_le {f : X → Y}
    (hf : Measurable f) {s : Set X} {s_seq : ℕ → Set X} (hs_eq : s = ⋃ n : ℕ, s_seq n)
    (hs : ∀ n : ℕ, MeasurableSet (s_seq n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).encard ≤ M n) :
    MeasurableSet (f '' s) := by
  rw [hs_eq, Set.image_iUnion]
  exact MeasurableSet.iUnion fun n ↦ hf.measurableSet_image_of_encard_preimage_le (hs n) (hM n)

/-- **Countable-fiber Borel image theorem**: if `f : X → Y` is measurable and `s : Set X` is
measurable with countable fibers `s ∩ f ⁻¹' {y}`, then `f '' s` is measurable. -/
theorem _root_.Measurable.measurableSet_image_of_countable_preimage {f : X → Y} (hf : Measurable f)
    {s : Set X} (hs : MeasurableSet s) (hcnt : ∀ y : Y, (s ∩ f ⁻¹' {y}).Countable) :
    MeasurableSet (f '' s) := by
  rw [← fst_image_fiberGraph f s]
  refine (hf.measurableSet_fiberGraph hs).fst_image_of_countable_verticalSection fun y ↦ ?_
  rw [verticalSection_fiberGraph]; exact hcnt y

/-- `borelSectionSet f s` is measurable when `f : X → Y` and `s : Set X` are measurable with fibers
bounded by `M`. -/
theorem _root_.Measurable.measurableSet_borelSectionSet_of_encard_preimage_le {f : X → Y}
    (hf : Measurable f) {s : Set X} (hs : MeasurableSet s) {M : ℕ}
    (hM : ∀ y : Y, (s ∩ f ⁻¹' {y}).encard ≤ M) :
    MeasurableSet (borelSectionSet f s) := by
  by_cases hne : Nonempty X
  · have hsec : ∀ y : Y, (verticalSection (fiberGraph f s) y).encard ≤ M := fun y ↦ by
      rw [verticalSection_fiberGraph]; exact hM y
    have heq : borelSectionSet f s =
        s ∩ {x : X | borelSectionSelector (fiberGraph f s) (f x) = x} := by
      ext x
      change x ∈ borelSectionSet f s ↔ x ∈ s ∧ borelSectionSelector (fiberGraph f s) (f x) = x
      rw [borelSectionSelector_def, verticalSection_fiberGraph,
        mem_borelSectionSet_iff_borelMin_eq (Set.finite_of_encard_le_coe (hM (f x)))]
    rw [heq]
    exact hs.inter (Measurable.measurableSet_eq_of_standardBorel
      (((hf.measurableSet_fiberGraph hs).measurable_borelSectionSelector hsec).comp hf)
      measurable_id)
  · convert MeasurableSet.empty; ext x; exact False.elim (hne ⟨x⟩)

/-- `borelSectionSet f s` is measurable when `s = ⋃ n : ℕ, s_seq n` with measurable `s_seq n` and
fibers bounded by `M n`. -/
theorem _root_.Measurable.measurableSet_borelSectionSet_of_iUnion_encard_preimage_le {f : X → Y}
    (hf : Measurable f) {s : Set X} {s_seq : ℕ → Set X} (hs_eq : s = ⋃ n : ℕ, s_seq n)
    (hs : ∀ n : ℕ, MeasurableSet (s_seq n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).encard ≤ M n) :
    MeasurableSet (borelSectionSet f s) := by
  have hs_meas : MeasurableSet s := hs_eq ▸ MeasurableSet.iUnion hs
  let R : ℕ → Set (X × X) := fun n ↦
    {p : X × X | p.2 ∈ s_seq n ∧ f p.2 = f p.1 ∧ BorelLT p.2 p.1}
  have hR_meas : ∀ n : ℕ, MeasurableSet (R n) := fun n ↦ (measurable_snd (hs n)).inter
    (((hf.comp measurable_snd).measurableSet_eq_of_standardBorel (hf.comp measurable_fst)).inter
      (Measurable.measurableSet_borelLT measurable_snd measurable_fst))
  have hR_sec : ∀ (n : ℕ) (x : X), (verticalSection (R n) x).encard ≤ M n := fun n x ↦ by
    refine (Set.encard_le_encard ?_).trans (hM n (f x))
    intro x' hx'; rw [mem_verticalSection] at hx'; exact ⟨hx'.1, hx'.2.1⟩
  have heq : borelSectionSet f s = s \ (⋃ n : ℕ, Prod.fst '' R n) := by
    ext x; simp only [mem_borelSectionSet_iff, Set.mem_sdiff, Set.mem_iUnion, Set.mem_image,
      Prod.exists, R, Set.mem_ofPred_eq]; refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
    · rintro hle ⟨n, _, x', ⟨hx'n, hx'f, hlt⟩, rfl⟩
      exact (borelLT_iff_borelLE_and_not_borelLE.mp hlt).2
        (hle x' (hs_eq ▸ Set.mem_iUnion.mpr ⟨n, hx'n⟩) hx'f)
    · intro hnot x' hx's hx'f; rw [hs_eq, Set.mem_iUnion] at hx's; rcases hx's with ⟨n, hx'n⟩
      rcases borelLE_total x x' with hle | hle
      · exact hle
      · rcases borelLE_iff_borelLT_or_eq.mp hle with hlt | rfl
        · exact False.elim (hnot ⟨n, x, x', ⟨hx'n, hx'f, hlt⟩, rfl⟩)
        · exact borelLE_refl _
  rw [heq]; exact hs_meas.diff (MeasurableSet.iUnion fun n ↦
    (hR_meas n).fst_image_of_encard_verticalSection_le (hR_sec n))

/-- `countableUnionBorelSectionSet f s_seq` is measurable when each `s_seq n` is measurable with
fibers bounded by `M n`. -/
theorem _root_.Measurable.measurableSet_countableUnionBorelSectionSet_of_encard_preimage_le
    {f : X → Y} (hf : Measurable f) {s_seq : ℕ → Set X} (hs : ∀ n : ℕ, MeasurableSet (s_seq n))
    {M : ℕ → ℕ} (hM : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).encard ≤ M n) :
    MeasurableSet (countableUnionBorelSectionSet f s_seq) := by
  have himg : ∀ n : ℕ, MeasurableSet (f '' s_seq n) :=
    fun n ↦ hf.measurableSet_image_of_encard_preimage_le (hs n) (hM n)
  rw [countableUnionBorelSectionSet_def]
  exact MeasurableSet.iUnion fun n ↦
    (hf.measurableSet_borelSectionSet_of_encard_preimage_le (hs n) (hM n)).inter
      (hf ((himg n).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ himg j)))

/-- Existence of a measurable transversal `s' ⊆ s` bijected onto `f '' s` when `s = ⋃ n, s_seq n`
has stage fibers bounded by `M n`. -/
theorem _root_.Measurable.exists_measurableSet_bijOn_image_of_iUnion_encard_preimage_le {f : X → Y}
    (hf : Measurable f) {s : Set X} {s_seq : ℕ → Set X} (hs_eq : s = ⋃ n : ℕ, s_seq n)
    (hs : ∀ n : ℕ, MeasurableSet (s_seq n)) {M : ℕ → ℕ}
    (hM : ∀ (n : ℕ) (y : Y), (s_seq n ∩ f ⁻¹' {y}).encard ≤ M n) :
    ∃ s' : Set X, s' ⊆ s ∧ MeasurableSet s' ∧ Set.BijOn f s' (f '' s) := by
  subst hs_eq
  exact ⟨countableUnionBorelSectionSet f s_seq,
    countableUnionBorelSectionSet_subset_iUnion f s_seq,
    hf.measurableSet_countableUnionBorelSectionSet_of_encard_preimage_le hs hM,
    bijOn_countableUnionBorelSectionSet_of_finite_fiber
      fun n y ↦ Set.finite_of_encard_le_coe (hM n y)⟩
end FiniteToOneBorelImage
end Descriptive

namespace SimpleGraph
open Descriptive
section GraphRelationSets
variable {X : Type*}
/-- Adjacency relation of `G : SimpleGraph X` as a subset of `X × X`. -/
def adjSet (G : SimpleGraph X) : Set (X × X) := {p : X × X | G.Adj p.1 p.2}

theorem adjSet_def (G : SimpleGraph X) : G.adjSet = {p : X × X | G.Adj p.1 p.2} := rfl

@[simp, grind =] theorem mem_adjSet {G : SimpleGraph X} {p : X × X} :
    p ∈ G.adjSet ↔ G.Adj p.1 p.2 := Iff.rfl

@[simp, grind =] theorem verticalSection_adjSet (G : SimpleGraph X) (x : X) :
    verticalSection G.adjSet x = G.neighborSet x := rfl

/-- Reflexive adjacency relation `{(x₁, x₂) | x₁ = x₂ ∨ G.Adj x₁ x₂}` of `G : SimpleGraph X`. -/
def reflAdjSet (G : SimpleGraph X) : Set (X × X) := {p : X × X | p.1 = p.2 ∨ G.Adj p.1 p.2}

theorem reflAdjSet_def (G : SimpleGraph X) :
    G.reflAdjSet = {p : X × X | p.1 = p.2 ∨ G.Adj p.1 p.2} := rfl

@[simp, grind =] theorem mem_reflAdjSet {G : SimpleGraph X} {p : X × X} :
    p ∈ G.reflAdjSet ↔ p.1 = p.2 ∨ G.Adj p.1 p.2 := Iff.rfl

/-- The vertical section of `G.reflAdjSet` at `x : X` is `insert x (G.neighborSet x)`. -/
@[simp, grind =] theorem verticalSection_reflAdjSet (G : SimpleGraph X) (x : X) :
    verticalSection G.reflAdjSet x = insert x (G.neighborSet x) := by
  ext y; simp [mem_verticalSection, mem_reflAdjSet, eq_comm]

/-- The first projection of `G.reflAdjSet` is `Set.univ`. -/
@[simp, grind =] theorem fst_image_reflAdjSet (G : SimpleGraph X) :
    Prod.fst '' G.reflAdjSet = Set.univ := by
  ext x; simp only [Set.mem_image, Prod.exists, mem_reflAdjSet, Set.mem_univ, iff_true]
  exact ⟨x, x, Or.inl rfl, rfl⟩

/-- Each vertical section of `G.reflAdjSet` has `encard ≤ d + 1` when degree `≤ d`. -/
theorem encard_verticalSection_reflAdjSet_le {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (x : X) :
    (verticalSection G.reflAdjSet x).encard ≤ (d + 1 : ℕ) := by
  rw [verticalSection_reflAdjSet]; refine (Set.encard_insert_le _ _).trans ?_
  rw [Nat.cast_add, Nat.cast_one]; exact add_le_add_left (hd x) 1

/-- Connected-component equivalence relation `{(x, y) : X × X | G.Reachable x y}` of `G`. -/
def equivRelSet (G : SimpleGraph X) : Set (X × X) := {p : X × X | G.Reachable p.1 p.2}

theorem equivRelSet_def (G : SimpleGraph X) : G.equivRelSet = {p | G.Reachable p.1 p.2} := rfl

@[simp, grind =] theorem mem_equivRelSet {G : SimpleGraph X} {x y : X} :
    (x, y) ∈ G.equivRelSet ↔ G.Reachable x y := Iff.rfl

/-- `(x, y) ∈ G.equivRelSet` iff `G.edist x y < ⊤`. -/
theorem mem_equivRelSet_iff_edist_lt_top {G : SimpleGraph X} {x y : X} :
    (x, y) ∈ G.equivRelSet ↔ G.edist x y < ⊤ := by
  rw [mem_equivRelSet, ← G.edist_ne_top_iff_reachable, lt_top_iff_ne_top]

theorem diagonal_subset_equivRelSet (G : SimpleGraph X) : Set.diagonal X ⊆ G.equivRelSet := by
  rintro ⟨x, y⟩ (rfl : x = y); exact Reachable.refl x

theorem adjSet_subset_equivRelSet (G : SimpleGraph X) : G.adjSet ⊆ G.equivRelSet :=
  fun _ hp ↦ hp.reachable

theorem equivRelSet_mono {G H : SimpleGraph X} (h : H ≤ G) : H.equivRelSet ⊆ G.equivRelSet :=
  fun _ hp ↦ hp.mono h

/-- Connected component `{y : X | G.Reachable x y}` of `x : X` in `G`. -/
def reachableComponent (G : SimpleGraph X) (x : X) : Set X := {y : X | G.Reachable x y}

theorem reachableComponent_def (G : SimpleGraph X) (x : X) :
    G.reachableComponent x = {y | G.Reachable x y} := rfl

@[simp, grind =] theorem mem_reachableComponent {G : SimpleGraph X} {x y : X} :
    y ∈ G.reachableComponent x ↔ G.Reachable x y := Iff.rfl

@[simp, grind =] theorem verticalSection_equivRelSet (G : SimpleGraph X) (x : X) :
    verticalSection G.equivRelSet x = G.reachableComponent x := rfl

theorem self_mem_reachableComponent (G : SimpleGraph X) (x : X) : x ∈ G.reachableComponent x :=
  Reachable.refl x

theorem reachableComponent_nonempty (G : SimpleGraph X) (x : X) :
    (G.reachableComponent x).Nonempty := ⟨x, G.self_mem_reachableComponent x⟩

/-- Two vertices have equal connected components iff they are reachable in `G`. -/
theorem reachableComponent_eq_iff {G : SimpleGraph X} {x y : X} :
    G.reachableComponent x = G.reachableComponent y ↔ G.Reachable x y := by
  refine ⟨fun h ↦ by simpa [← h] using G.self_mem_reachableComponent y, fun h ↦ ?_⟩
  ext z; exact ⟨fun hxz ↦ h.symm.trans hxz, fun hyz ↦ h.trans hyz⟩

/-- Distance-`k` relation `{(x, y) : X × X | G.edist x y ≤ k}` of `G : SimpleGraph X`. -/
def distRelSet (G : SimpleGraph X) (k : ℕ) : Set (X × X) := {p : X × X | G.edist p.1 p.2 ≤ k}

theorem distRelSet_def (G : SimpleGraph X) (k : ℕ) : G.distRelSet k = {p | G.edist p.1 p.2 ≤ k} :=
  rfl

@[simp, grind =] theorem mem_distRelSet {G : SimpleGraph X} {k : ℕ} {x y : X} :
    (x, y) ∈ G.distRelSet k ↔ G.edist x y ≤ k := Iff.rfl

@[simp, grind =] theorem distRelSet_zero (G : SimpleGraph X) : G.distRelSet 0 = Set.diagonal X := by
  ext ⟨x, y⟩; simp [distRelSet_def]

/-- `G.distRelSet 1` equals `Set.diagonal X ∪ G.adjSet`. -/
theorem distRelSet_one (G : SimpleGraph X) : G.distRelSet 1 = Set.diagonal X ∪ G.adjSet := by
  ext ⟨x, y⟩
  simp only [mem_distRelSet, Nat.cast_one, Set.mem_union, Set.mem_diagonal_iff, mem_adjSet]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_cases hxy : x = y
    · exact Or.inl hxy
    · exact Or.inr (edist_eq_one_iff_adj.mp
        (le_antisymm h (Order.one_le_iff_pos.mpr (edist_pos_of_ne hxy))))
  · rcases h with rfl | hadj
    · simp
    · exact (edist_eq_one_iff_adj.mpr hadj).le

theorem distRelSet_mono {G : SimpleGraph X} {k l : ℕ} (h : k ≤ l) :
    G.distRelSet k ⊆ G.distRelSet l := by
  rintro ⟨x, y⟩ hp; rw [mem_distRelSet] at hp ⊢; exact hp.trans (Nat.cast_le.mpr h)

theorem distRelSet_subset_equivRelSet (G : SimpleGraph X) (k : ℕ) :
    G.distRelSet k ⊆ G.equivRelSet :=
  fun _ hp ↦ G.mem_equivRelSet_iff_edist_lt_top.mpr (hp.trans_lt (WithTop.coe_lt_top k))

/-- `⋃ k : ℕ, G.distRelSet k` equals `G.equivRelSet`. -/
theorem iUnion_distRelSet_eq_equivRelSet (G : SimpleGraph X) :
    (⋃ k : ℕ, G.distRelSet k) = G.equivRelSet := by
  ext ⟨x, y⟩; simp only [Set.mem_iUnion, mem_distRelSet, mem_equivRelSet_iff_edist_lt_top]
  refine ⟨fun ⟨k, hk⟩ ↦ hk.trans_lt (WithTop.coe_lt_top k), fun h ↦ ?_⟩
  lift G.edist x y to ℕ using h.ne with k; exact ⟨k, le_rfl⟩

/-- Closed metric ball `{y : X | G.edist y x ≤ k}` of radius `k : ℕ` around `x : X`. -/
def vertexMetricBall (G : SimpleGraph X) (k : ℕ) (x : X) : Set X := {y : X | G.edist y x ≤ k}

theorem vertexMetricBall_def (G : SimpleGraph X) (k : ℕ) (x : X) :
    G.vertexMetricBall k x = {y | G.edist y x ≤ k} := rfl

@[simp, grind =] theorem mem_vertexMetricBall {G : SimpleGraph X} {k : ℕ} {x y : X} :
    y ∈ G.vertexMetricBall k x ↔ G.edist y x ≤ k := Iff.rfl

@[simp, grind =] theorem vertexMetricBall_zero (G : SimpleGraph X) (x : X) :
    G.vertexMetricBall 0 x = {x} := by ext y; simp [vertexMetricBall_def]

/-- Decomposition of `G.edist x y ≤ k + 1` via `insert x (G.neighborSet x)`. -/
theorem edist_le_add_one_iff_exists_mem_insert_neighborSet {G : SimpleGraph X} {x y : X} {k : ℕ} :
    G.edist x y ≤ ((k + 1 : ℕ) : ℕ∞) ↔
      ∃ z ∈ insert x (G.neighborSet x), G.edist z y ≤ (k : ℕ) := by
  constructor
  · intro hle; rcases lt_or_eq_of_le hle with hlt | heq
    · refine ⟨x, Set.mem_insert x _, ?_⟩; generalize G.edist x y = e at hlt ⊢
      cases e with
      | top => simp at hlt
      | coe m => simp only [ENat.natCast_lt_natCast, ENat.natCast_le_natCast] at hlt ⊢; omega
    · obtain ⟨w, hw⟩ := G.exists_walk_of_edist_eq_coe heq
      cases w with
      | nil => simp at hw
      | @cons _ z _ hadj w' =>
        simp only [Walk.length_cons, Nat.add_right_cancel_iff] at hw
        exact ⟨z, Set.mem_insert_of_mem x hadj, hw ▸ w'.edist_le⟩
  · rintro ⟨z, rfl | hadj, hzy⟩
    · exact hzy.trans (ENat.natCast_le_natCast.mpr (Nat.le_succ k))
    · refine (G.edist_triangle (v := z)).trans ?_
      rw [Nat.cast_add, Nat.cast_one, add_comm (k : ℕ∞) 1]
      exact add_le_add (G.edist_le_one_iff_adj_or_eq.mpr (Or.inl hadj)) hzy

/-- In any graph `G` with finite neighbor sets, every `{y | G.edist x y ≤ k}` is finite. -/
theorem finite_edist_le_of_finite_neighborSet {G : SimpleGraph X}
    (hfin : ∀ x : X, (G.neighborSet x).Finite) (k : ℕ) (x : X) :
    {y : X | G.edist x y ≤ (k : ℕ)}.Finite := by
  induction k generalizing x with
  | zero =>
    have heq : {y : X | G.edist x y ≤ (0 : ℕ)} = {x} := by
      ext y; simp [nonpos_iff_eq_zero, G.edist_eq_zero_iff, eq_comm]
    exact heq ▸ finite_singleton x
  | succ k ih =>
    refine (((hfin x).insert x).biUnion fun z _ ↦ ih z).subset fun y hy ↦ ?_
    obtain ⟨z, hz, hzy⟩ := edist_le_add_one_iff_exists_mem_insert_neighborSet.mp hy
    exact mem_biUnion hz hzy

/-- If `G` has degree at most `d`, `{y : X | G.edist x y ≤ k}` has `encard ≤ (d + 1) ^ k`. -/
theorem encard_verticalSection_edist_le_pow {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (k : ℕ) (x : X) :
    (verticalSection {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} x).encard ≤ ((d + 1) ^ k : ℕ) := by
  classical
  induction k generalizing x with
  | zero =>
    have heq : verticalSection {p : X × X | G.edist p.1 p.2 ≤ (0 : ℕ)} x = {x} := by
      ext y; simp [mem_verticalSection, nonpos_iff_eq_zero, G.edist_eq_zero_iff, eq_comm]
    rw [heq, Set.encard_singleton, pow_zero, Nat.cast_one]
  | succ k ih =>
    have hfin_nb : (insert x (G.neighborSet x)).Finite := by
      rw [← verticalSection_reflAdjSet]
      exact Set.finite_of_encard_le_coe (encard_verticalSection_reflAdjSet_le hd x)
    have hcard_nb : hfin_nb.toFinset.card ≤ d + 1 := by
      rw [← ENat.natCast_le_natCast, ← hfin_nb.encard_eq_coe_toFinset_card,
        ← verticalSection_reflAdjSet]
      exact encard_verticalSection_reflAdjSet_le hd x
    have hfin_sec (z : X) :
        (verticalSection {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} z).Finite :=
      Set.finite_of_encard_le_coe (ih z)
    have hcard_sec (z : X) : (hfin_sec z).toFinset.card ≤ (d + 1) ^ k :=
      ENat.natCast_le_natCast.mp ((hfin_sec z).encard_eq_coe_toFinset_card ▸ ih z)
    let U : Finset X := hfin_nb.toFinset.biUnion fun z ↦ (hfin_sec z).toFinset
    have hsub : verticalSection {p : X × X | G.edist p.1 p.2 ≤ ((k + 1 : ℕ) : ℕ∞)} x ⊆
        (U : Set X) := fun y hy ↦ by
      simp only [mem_verticalSection, Set.mem_ofPred_eq,
        edist_le_add_one_iff_exists_mem_insert_neighborSet] at hy
      rcases hy with ⟨z, hz, hzy⟩
      simp only [U, Finset.mem_coe, Finset.mem_biUnion, Set.Finite.mem_toFinset]; exact ⟨z, hz, hzy⟩
    refine (Set.encard_le_encard hsub).trans ?_
    rw [Set.encard_coe_eq_coe_finsetCard, ENat.natCast_le_natCast, pow_succ']
    calc U.card ≤ ∑ z ∈ hfin_nb.toFinset, (hfin_sec z).toFinset.card := Finset.card_biUnion_le
      _ ≤ ∑ _z ∈ hfin_nb.toFinset, (d + 1) ^ k := Finset.sum_le_sum fun z _ ↦ hcard_sec z
      _ = hfin_nb.toFinset.card * (d + 1) ^ k := by rw [Finset.sum_const, smul_eq_mul]
      _ ≤ (d + 1) * (d + 1) ^ k := Nat.mul_le_mul_right _ hcard_nb

/-- If `G` has degree at most `d`, `{y : X | G.edist x y ≤ k}` has `encard ≤ (d + 1) ^ (k + 1)`. -/
theorem encard_verticalSection_edist_le {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (k : ℕ) (x : X) :
    (verticalSection {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} x).encard ≤
      ((d + 1) ^ (k + 1) : ℕ) :=
  (encard_verticalSection_edist_le_pow hd k x).trans
    (ENat.natCast_le_natCast.mpr (Nat.pow_le_pow_right (Nat.succ_pos d) (Nat.le_succ k)))
end GraphRelationSets

section BorelOrientationsAndMetrics
variable {X : Type*} [MeasurableSpace X]
/-- If `G` is a Borel graph, `G.adjSet` is measurable in `X × X`. -/
theorem IsBorelGraph.measurableSet_adjSet {G : SimpleGraph X} (hG : G.IsBorelGraph) :
    MeasurableSet G.adjSet := hG.measurableSet_adj
variable [StandardBorelSpace X]
/-- If `G` is a Borel graph on a standard Borel space `X`, `G.reflAdjSet` is measurable. -/
theorem IsBorelGraph.measurableSet_reflAdjSet {G : SimpleGraph X} (hG : G.IsBorelGraph) :
    MeasurableSet G.reflAdjSet := by
  rw [reflAdjSet_def]
  exact (Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd).union
    hG.measurableSet_adj

/-- Canonical Borel orientation `{(x₁, x₂) | G.Adj x₁ x₂ ∧ BorelLT x₁ x₂}` of `G`. -/
def borelOrientation (G : SimpleGraph X) : Set (X × X) :=
  {p : X × X | G.Adj p.1 p.2 ∧ BorelLT p.1 p.2}

theorem borelOrientation_def (G : SimpleGraph X) :
    G.borelOrientation = {p : X × X | G.Adj p.1 p.2 ∧ BorelLT p.1 p.2} := rfl

@[simp, grind =] theorem mem_borelOrientation {G : SimpleGraph X} {p : X × X} :
    p ∈ G.borelOrientation ↔ G.Adj p.1 p.2 ∧ BorelLT p.1 p.2 := Iff.rfl

/-- If `G` is a Borel graph on a standard Borel space `X`, `G.borelOrientation` is measurable. -/
theorem IsBorelGraph.measurableSet_borelOrientation {G : SimpleGraph X} (hG : G.IsBorelGraph) :
    MeasurableSet G.borelOrientation := by
  rw [borelOrientation_def, Set.ofPred_and]
  exact hG.measurableSet_adj.inter (Measurable.measurableSet_borelLT measurable_fst measurable_snd)

/-- `G.borelOrientation` is disjoint from `Prod.swap '' G.borelOrientation`. -/
theorem disjoint_borelOrientation_swap (G : SimpleGraph X) :
    Disjoint G.borelOrientation (Prod.swap '' G.borelOrientation) := by
  rw [Set.disjoint_iff]
  rintro ⟨x, y⟩ ⟨⟨_, hlt⟩, ⟨⟨_, _⟩, ⟨_, hlt'⟩, hswap⟩⟩; cases hswap; exact borelLT_asymm hlt hlt'

/-- `G.borelOrientation ∪ Prod.swap '' G.borelOrientation` equals `G.adjSet`. -/
theorem borelOrientation_union_swap (G : SimpleGraph X) :
    G.borelOrientation ∪ Prod.swap '' G.borelOrientation = G.adjSet := by
  ext ⟨x, y⟩; simp only [Set.mem_union, mem_borelOrientation, Set.mem_image, Prod.exists,
    Prod.swap_prod_mk, Prod.mk.injEq, mem_adjSet]; refine ⟨?_, fun hadj ↦ ?_⟩
  · rintro (⟨hadj, -⟩ | ⟨_, _, ⟨hadj, -⟩, rfl, rfl⟩); exacts [hadj, hadj.symm]
  · rcases borelLT_trichotomy x y with hlt | rfl | hgt
    · exact Or.inl ⟨hadj, hlt⟩
    · exact False.elim (G.loopless.irrefl x hadj)
    · exact Or.inr ⟨y, x, ⟨hadj.symm, hgt⟩, rfl, rfl⟩

/-- For adjacent `x₀, x₁` in `G`, `({(x₀, x₁), (x₁, x₀)} ∩ G.borelOrientation).encard = 1`. -/
theorem encard_pair_inter_borelOrientation_eq_one {G : SimpleGraph X} {x₀ x₁ : X}
    (hadj : G.Adj x₀ x₁) :
    ({(x₀, x₁), (x₁, x₀)} ∩ G.borelOrientation).encard = 1 := by
  rcases borelLT_trichotomy x₀ x₁ with hlt | rfl | hgt
  · have heq : {(x₀, x₁), (x₁, x₀)} ∩ G.borelOrientation = {(x₀, x₁)} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_borelOrientation]; refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl, -, hp⟩; exacts [rfl, False.elim (borelLT_asymm hlt hp)]
      · rintro rfl; exact ⟨Or.inl rfl, hadj, hlt⟩
    rw [heq, Set.encard_singleton]
  · exact False.elim (G.loopless.irrefl x₀ hadj)
  · have heq : {(x₀, x₁), (x₁, x₀)} ∩ G.borelOrientation = {(x₁, x₀)} := by
      ext p; simp only [Set.mem_inter_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
        mem_borelOrientation]; refine ⟨?_, ?_⟩
      · rintro ⟨rfl | rfl, -, hp⟩; exacts [False.elim (borelLT_asymm hgt hp), rfl]
      · rintro rfl; exact ⟨Or.inr rfl, hadj.symm, hgt⟩
    rw [heq, Set.encard_singleton]

/-- The `i`-th canonical Borel neighbor function `G.borelNeighborFn d i : X → X` (`i : Fin d`). -/
noncomputable def borelNeighborFn [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin d) : X → X :=
  borelSectionFn G.adjSet d i

theorem borelNeighborFn_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin d) :
    G.borelNeighborFn d i = borelSectionFn G.adjSet d i := rfl

/-- If `G` is a Borel graph of degree at most `d`, each `G.borelNeighborFn d i` is measurable. -/
theorem IsBorelGraph.measurable_borelNeighborFn [Nonempty X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (i : Fin d) :
    Measurable (G.borelNeighborFn d i) := hG.measurableSet_adjSet.measurable_borelSectionFn hd i

/-- For `x` with nonempty `G.neighborSet x` in `G` of degree at most `d`,
`Set.range (fun i : Fin d ↦ G.borelNeighborFn d i x) = G.neighborSet x`. -/
theorem range_borelNeighborFn_eq_neighborSet [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) {x : X} (hne : (G.neighborSet x).Nonempty) :
    Set.range (fun i : Fin d ↦ G.borelNeighborFn d i x) = G.neighborSet x :=
  range_borelSectionFn_eq_verticalSection hd (verticalSection_nonempty_iff.mp hne)

/-- The `i`-th canonical Borel closed `1`-ball map `G.borelBallOneFn d i : X → X` (`i ≤ d`). -/
noncomputable def borelBallOneFn [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin (d + 1)) :
    X → X := borelSectionFn G.reflAdjSet (d + 1) i

theorem borelBallOneFn_def [Nonempty X] (G : SimpleGraph X) (d : ℕ) (i : Fin (d + 1)) :
    G.borelBallOneFn d i = borelSectionFn G.reflAdjSet (d + 1) i := rfl

/-- If `G` is a Borel graph of degree at most `d`, each `G.borelBallOneFn d i` is measurable. -/
theorem IsBorelGraph.measurable_borelBallOneFn [Nonempty X] {G : SimpleGraph X}
    (hG : G.IsBorelGraph) {d : ℕ} (hd : ∀ x : X, (G.neighborSet x).encard ≤ d)
    (i : Fin (d + 1)) : Measurable (G.borelBallOneFn d i) :=
  hG.measurableSet_reflAdjSet.measurable_borelSectionFn (encard_verticalSection_reflAdjSet_le hd) i

/-- For every `x : X` in `G` of degree at most `d`,
`Set.range (fun i : Fin (d + 1) ↦ G.borelBallOneFn d i x) = insert x (G.neighborSet x)`. -/
theorem range_borelBallOneFn_eq_insert_neighborSet [Nonempty X] {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (x : X) :
    Set.range (fun i : Fin (d + 1) ↦ G.borelBallOneFn d i x) = insert x (G.neighborSet x) := by
  have hx : x ∈ Prod.fst '' G.reflAdjSet := by rw [fst_image_reflAdjSet]; exact Set.mem_univ x
  rw [← verticalSection_reflAdjSet]
  exact range_borelSectionFn_eq_verticalSection (encard_verticalSection_reflAdjSet_le hd) hx

/-- **Locally finite Borel graph distance-ball measurability (`k : ℕ`)**: for any locally finite
Borel graph `G` on a standard Borel space `X`, `{p : X × X | G.edist p.1 p.2 ≤ k}` is measurable. -/
theorem IsLocallyFiniteBorelGraph.measurableSet_edist_le_nat {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) (k : ℕ) :
    MeasurableSet {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} := by
  induction k with
  | zero =>
    have heq : {p : X × X | G.edist p.1 p.2 ≤ (0 : ℕ)} = {p : X × X | p.1 = p.2} := by ext p; simp
    rw [heq]; exact Measurable.measurableSet_eq_of_standardBorel measurable_fst measurable_snd
  | succ k ih =>
    let Q : Set ((X × X) × X) :=
      {q : (X × X) × X | (q.1.1, q.2) ∈ G.reflAdjSet ∧ G.edist q.2 q.1.2 ≤ (k : ℕ)}
    have hQm : MeasurableSet Q := (((measurable_fst.comp measurable_fst).prodMk measurable_snd)
      hG.isBorelGraph.measurableSet_reflAdjSet).inter
      ((measurable_snd.prodMk (measurable_snd.comp measurable_fst)) ih)
    have hQcnt : ∀ p : X × X, (verticalSection Q p).Countable := fun p ↦ by
      refine ((hG.finite_neighborSet p.1).insert p.1).countable.mono fun z hz ↦ ?_
      rw [mem_verticalSection] at hz; have hrefl : (p.1, z) ∈ G.reflAdjSet := hz.1
      rwa [← mem_verticalSection, verticalSection_reflAdjSet] at hrefl
    have heq : {p : X × X | G.edist p.1 p.2 ≤ ((k + 1 : ℕ) : ℕ∞)} = Prod.fst '' Q := by
      ext ⟨x, y⟩; simp only [Set.mem_ofPred_eq, edist_le_add_one_iff_exists_mem_insert_neighborSet,
        Set.mem_image, Prod.exists, Q, mem_reflAdjSet]
      refine ⟨fun ⟨z, hz, hzy⟩ ↦ ⟨x, y, z, ⟨hz.imp (fun h ↦ h.symm) id, hzy⟩, rfl⟩,
        fun ⟨_, _, z, ⟨hz, hzy⟩, hpair⟩ ↦ ?_⟩
      cases hpair; exact ⟨z, hz.imp (fun h ↦ h.symm) id, hzy⟩
    rw [heq]; exact hQm.fst_image_of_countable_verticalSection hQcnt

/-- For any locally finite Borel graph `G` on a standard Borel space `X` and `r : ℕ∞`,
`{p : X × X | G.edist p.1 p.2 ≤ r}` is measurable in `X × X`. -/
theorem IsLocallyFiniteBorelGraph.measurableSet_edist_le {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) (r : ℕ∞) :
    MeasurableSet {p : X × X | G.edist p.1 p.2 ≤ r} := by
  cases r with
  | top =>
    have heq : {p : X × X | G.edist p.1 p.2 ≤ (⊤ : ℕ∞)} = Set.univ :=
      Set.eq_univ_of_forall fun p ↦ show G.edist p.1 p.2 ≤ ⊤ from le_top
    exact heq ▸ MeasurableSet.univ
  | coe k => exact hG.measurableSet_edist_le_nat k

/-- For any locally finite Borel graph `G` on a standard Borel space `X`, `G.reachableSetoid` is a
Borel equivalence relation. -/
theorem IsLocallyFiniteBorelGraph.isBorel_reachableSetoid {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) : G.reachableSetoid.IsBorel := by
  rw [Setoid.isBorel_iff]; change MeasurableSet G.equivRelSet
  rw [← G.iUnion_distRelSet_eq_equivRelSet]
  exact MeasurableSet.iUnion fun k ↦ hG.measurableSet_edist_le_nat k

/-- For any locally finite Borel graph `G` on a standard Borel space `X` and `r : ℕ∞`,
`{p : X × X | G.edist p.1 p.2 = r}` is measurable in `X × X`. -/
theorem IsLocallyFiniteBorelGraph.measurableSet_edist_eq {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) (r : ℕ∞) :
    MeasurableSet {p : X × X | G.edist p.1 p.2 = r} := by
  cases r with
  | top =>
    have htop : {p : X × X | G.edist p.1 p.2 = ⊤} = G.equivRelSetᶜ := by
      ext ⟨x, y⟩; simp [← G.edist_ne_top_iff_reachable]
    rw [htop]; exact (Setoid.isBorel_iff.mp hG.isBorel_reachableSetoid).compl
  | coe k =>
    cases k with
    | zero =>
      have heq : {p : X × X | G.edist p.1 p.2 = (0 : ℕ)} =
          {p : X × X | G.edist p.1 p.2 ≤ (0 : ℕ)} := by ext p; simp
      exact heq ▸ hG.measurableSet_edist_le_nat 0
    | succ k =>
      have heq : {p : X × X | G.edist p.1 p.2 = ((k + 1 : ℕ) : ℕ∞)} =
          {p : X × X | G.edist p.1 p.2 ≤ ((k + 1 : ℕ) : ℕ∞)} \
            {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} := by
        ext p; simp only [Set.mem_ofPred_eq, Set.mem_sdiff]; generalize G.edist p.1 p.2 = e
        cases e with
        | top =>
          exact iff_of_false (ENat.top_ne_natCast _)
            fun h ↦ ENat.top_ne_natCast _ (top_le_iff.mp h.1).symm
        | coe m => simp only [ENat.natCast_inj, ENat.natCast_le_natCast]; omega
      rw [heq]; exact (hG.measurableSet_edist_le_nat (k + 1)).diff (hG.measurableSet_edist_le_nat k)

/-- For any locally finite Borel graph `G` on a standard Borel space `X`,
`fun p : X × X ↦ G.edist p.1 p.2` is measurable. -/
theorem IsLocallyFiniteBorelGraph.measurable_edist {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) :
    Measurable (fun p : X × X ↦ G.edist p.1 p.2) := fun S _ ↦ by
  have heq : (fun p : X × X ↦ G.edist p.1 p.2) ⁻¹' S =
      ⋃ e ∈ S, {p : X × X | G.edist p.1 p.2 = e} := by ext p; simp
  rw [heq]; exact MeasurableSet.biUnion (Set.to_countable S) fun e _ ↦ hG.measurableSet_edist_eq e

/-- For any locally finite Borel graph `G` on a standard Borel space `X`, `G.reachableSetoid` is a
countable Borel equivalence relation. -/
theorem IsLocallyFiniteBorelGraph.isCountableBorel_reachableSetoid {G : SimpleGraph X}
    (hG : G.IsLocallyFiniteBorelGraph) : G.reachableSetoid.IsCountableBorel := by
  refine (Setoid.isCountableBorel_iff _).mpr ⟨hG.isBorel_reachableSetoid, fun x ↦ ?_⟩
  have hcov : {y : X | G.reachableSetoid x y} = ⋃ k : ℕ, {y : X | G.edist x y ≤ (k : ℕ)} := by
    ext y; change (x, y) ∈ G.equivRelSet ↔ y ∈ ⋃ k : ℕ, {z : X | G.edist x z ≤ (k : ℕ)}
    rw [← G.iUnion_distRelSet_eq_equivRelSet]; simp
  rw [hcov]; exact Set.countable_iUnion fun k ↦
    (finite_edist_le_of_finite_neighborSet hG.finite_neighborSet k x).countable

/-- Bounded-degree specialization: `{p : X × X | G.edist p.1 p.2 ≤ k}` is measurable. -/
theorem IsBorelGraph.measurableSet_edist_le {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (k : ℕ) :
    MeasurableSet {p : X × X | G.edist p.1 p.2 ≤ (k : ℕ)} :=
  (hG.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    (hasBoundedDegree_iff.mpr hd)).measurableSet_edist_le_nat k

/-- Bounded-degree specialization: `{p : X × X | G.edist p.1 p.2 = k}` is measurable. -/
theorem IsBorelGraph.measurableSet_edist_eq_coe {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (k : ℕ) :
    MeasurableSet {p : X × X | G.edist p.1 p.2 = (k : ℕ)} :=
  (hG.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    (hasBoundedDegree_iff.mpr hd)).measurableSet_edist_eq k

/-- Bounded-degree specialization: `G.reachableSetoid` is Borel. -/
theorem IsBorelGraph.isBorel_reachableSetoid {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) : G.reachableSetoid.IsBorel :=
  (hG.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    (hasBoundedDegree_iff.mpr hd)).isBorel_reachableSetoid

/-- Bounded-degree specialization: `fun p : X × X ↦ G.edist p.1 p.2` is measurable. -/
theorem IsBorelGraph.measurable_edist {G : SimpleGraph X} (hG : G.IsBorelGraph) {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) : Measurable (fun p : X × X ↦ G.edist p.1 p.2) :=
  (hG.isLocallyFiniteBorelGraph_of_hasBoundedDegree (hasBoundedDegree_iff.mpr hd)).measurable_edist

/-- Lusin–Novikov Borel enumeration of `G.reachableComponent x` for degree bound `d : ℕ`. -/
noncomputable def borelComponentEnum (G : SimpleGraph X) (d : ℕ) (k : ℕ) (x : X) : X :=
  have : Nonempty X := ⟨x⟩
  countableUnionSectionFn G.distRelSet (fun n : ℕ ↦ (d + 1) ^ (n + 1)) k x

theorem borelComponentEnum_def (G : SimpleGraph X) (d : ℕ) (k : ℕ) (x : X) :
    G.borelComponentEnum d k x =
      @countableUnionSectionFn X X _ _ ⟨x⟩ G.distRelSet (fun n : ℕ ↦ (d + 1) ^ (n + 1)) k x := rfl

theorem borelComponentEnum_eq [Nonempty X] (G : SimpleGraph X) (d : ℕ) (k : ℕ) :
    G.borelComponentEnum d k =
      countableUnionSectionFn G.distRelSet (fun n : ℕ ↦ (d + 1) ^ (n + 1)) k := rfl

/-- If `G` is Borel of degree at most `d`, each `G.borelComponentEnum d k` is measurable. -/
theorem IsBorelGraph.measurable_borelComponentEnum {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (k : ℕ) :
    Measurable (G.borelComponentEnum d k) := by
  by_cases hne : Nonempty X
  · exact measurable_countableUnionSectionFn (R := G.distRelSet)
      (fun n ↦ hG.measurableSet_edist_le hd n)
      (fun n x ↦ G.encard_verticalSection_edist_le hd n x) k
  · intro _ _; convert MeasurableSet.empty; ext x; exact False.elim (hne ⟨x⟩)

/-- If `G` has vertex degrees bounded by `d`, `Set.range (fun k ↦ G.borelComponentEnum d k x)`
equals `G.reachableComponent x`. -/
theorem range_borelComponentEnum_eq_reachableComponent {G : SimpleGraph X} {d : ℕ}
    (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) (x : X) :
    Set.range (fun k : ℕ ↦ G.borelComponentEnum d k x) = G.reachableComponent x := by
  have : Nonempty X := ⟨x⟩
  have hx : x ∈ Prod.fst '' (⋃ n : ℕ, G.distRelSet n) :=
    ⟨(x, x), Set.mem_iUnion.mpr ⟨0, by simp⟩, rfl⟩
  simp only [borelComponentEnum_eq]
  rw [range_countableUnionSectionFn_eq_verticalSection (R := G.distRelSet)
    (fun n y ↦ G.encard_verticalSection_edist_le hd n y) hx]
  ext y; simp [G.iUnion_distRelSet_eq_equivRelSet]

/-- Bounded-degree specialization: `G.reachableSetoid` is countable Borel. -/
theorem IsBorelGraph.isCountableBorel_reachableSetoid {G : SimpleGraph X} (hG : G.IsBorelGraph)
    {d : ℕ} (hd : ∀ x : X, (G.neighborSet x).encard ≤ d) : G.reachableSetoid.IsCountableBorel :=
  (hG.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    (hasBoundedDegree_iff.mpr hd)).isCountableBorel_reachableSetoid
end BorelOrientationsAndMetrics
end SimpleGraph

namespace Descriptive
/-- Negative witness on `[Nontrivial] ℤ`: `intSingleEdgeGraph` is not Borel on `(ℤ, ⊥)`. -/
theorem exists_not_isBorelGraph :
    ∃ m : MeasurableSpace ℤ, ¬ @SimpleGraph.IsBorelGraph ℤ m intSingleEdgeGraph :=
  ⟨⊥, not_isBorelGraph_intSingleEdgeGraph_bot⟩

/-- Positive `[Nontrivial]` witness on `ℤ`: `intSingleEdgeGraph.borelOrientation` is nonempty. -/
theorem nonempty_borelOrientation_intSingleEdgeGraph :
    intSingleEdgeGraph.borelOrientation.Nonempty := by
  have hadj : intSingleEdgeGraph.Adj 0 1 := intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩)
  rcases borelLT_trichotomy (0 : ℤ) 1 with hlt | heq | hgt
  · exact ⟨(0, 1), SimpleGraph.mem_borelOrientation.mpr ⟨hadj, hlt⟩⟩
  · omega
  · exact ⟨(1, 0), SimpleGraph.mem_borelOrientation.mpr ⟨hadj.symm, hgt⟩⟩

/-- Measurability witness on `ℤ`: `intSingleEdgeGraph.borelOrientation` is measurable. -/
theorem measurableSet_borelOrientation_intSingleEdgeGraph :
    MeasurableSet intSingleEdgeGraph.borelOrientation :=
  isBorelGraph_intSingleEdgeGraph.measurableSet_borelOrientation

/-- Locally finite witness on `ℤ`: `intSingleEdgeGraph.reachableSetoid` is countable Borel. -/
theorem isCountableBorel_reachableSetoid_intSingleEdgeGraph :
    intSingleEdgeGraph.reachableSetoid.IsCountableBorel :=
  (isBorelGraph_intSingleEdgeGraph.isLocallyFiniteBorelGraph_of_hasBoundedDegree
    hasBoundedDegree_intSingleEdgeGraph).isCountableBorel_reachableSetoid
end Descriptive
