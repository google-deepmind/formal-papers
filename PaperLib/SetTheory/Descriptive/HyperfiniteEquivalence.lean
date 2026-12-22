module

public import PaperLib.SetTheory.Descriptive.Defs
public import TauCeti.SetTheory.Descriptive.BorelColoring

import PaperLib.SetTheory.Descriptive.LusinNovikov

/-!
# Hyperfinite Exhaustions, Bounded-Section Projections, and Independent Covers

This module extends `Setoid.IsHyperfiniteBorel`, `Function.IsBoundedToOne`, and
`SimpleGraph.IsBorelGraph` (`PaperLib.SetTheory.Descriptive.Defs`) using bounded-section
Lusin–Novikov uniformization (`PaperLib.SetTheory.Descriptive.LusinNovikov`):
1. **Stepwise exhaustion & disjoint-union closure of `Setoid.IsHyperfiniteBorel`**:
   one-step monotonicity criterion (`Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel`), countable
   disjoint Borel cover gluing (`Setoid.IsHyperfiniteBorel.of_iUnion_disjoint`,
   `Setoid.IsHyperfiniteBorel.of_countable_disjoint_cover`), and invariant complementary splits
   (`Setoid.IsHyperfiniteBorel.of_compl_cover`).
2. **Lusin–Novikov section decomposition of `Function.IsBoundedToOne` maps**:
   measurable image preservation under `k`-to-one Borel maps and decomposition of any `k`-to-one
   measurable map `f : X → Y` between standard Borel spaces into `k` measurable sets `S i` covering
   `X` on each of which `f` is injective
   (`Function.IsBoundedToOne.exists_measurableSet_injOn_cover`).
3. **Bounded-section Borel projections & countable measurable independent covers**:
   measurability of `{x | k ≤ {y | Q x y}.ncard}` and `{x | ∃ y ∈ B, R x y}` for bounded-section
   Borel relations, countable measurable independent covers for bounded-degree Borel graphs
   (`SimpleGraph.exists_countable_measurable_independent_cover`,
   `SimpleGraph.hasCountableBorelColoring_adj_of_hasBoundedDegree`), and `[Nontrivial]` witnesses on
   `ℤ`.

## Main declarations

- `Setoid.hasFiniteBorelExhaustion_of_succ`, `Setoid.IsHyperfiniteBorel.of_exists_isFiniteBorel`,
  `Setoid.isHyperfiniteBorel_iff_exists_succ_isFiniteBorel`,
  `Setoid.IsHyperfiniteBorel.of_countable_disjoint_cover`,
  `Setoid.IsHyperfiniteBorel.of_iUnion_disjoint`, `Setoid.IsHyperfiniteBorel.of_compl_cover`,
  `Setoid.IsHyperfiniteBorel.of_injective_borelReduction`,
  `Setoid.IsHyperfiniteBorel.of_measurableEquiv`,
  `Setoid.isHyperfiniteBorel_iff_of_measurableEquiv`
- `Descriptive.measurableEmbedding_prodMap_subtype_coe`,
  `Function.IsBoundedToOne.measurableSet_image`,
  `Function.IsBoundedToOne.exists_measurableSet_injOn_cover`
- `Descriptive.measurableSet_le_ncard_of_bounded_sections`,
  `Descriptive.measurableSet_exists_of_bounded_sections`,
  `SimpleGraph.exists_countable_measurable_independent_cover`,
  `SimpleGraph.hasCountableBorelColoring_adj_of_hasBoundedDegree`
- `Descriptive.reachable_intSingleEdgeGraph_iff`,
  `Descriptive.isFiniteBorel_reachableSetoid_intSingleEdgeGraph`,
  `Descriptive.isHyperfiniteBorel_reachableSetoid_intSingleEdgeGraph`,
  `Descriptive.isHyperfiniteBorelGraph_intSingleEdgeGraph`,
  `Descriptive.not_isHyperfiniteBorelGraph_intSingleEdgeGraph_bot`,
  `Descriptive.not_isFiniteBorel_top_int`
-/

@[expose] public section

namespace Descriptive

/-- If `s : Set X` and `t : Set Y` are measurable sets, then
`Prod.map (Subtype.val : s → X) (Subtype.val : t → Y)` is a `MeasurableEmbedding`. -/
theorem measurableEmbedding_prodMap_subtype_coe {X Y : Type*} [MeasurableSpace X]
    [MeasurableSpace Y] {s : Set X} {t : Set Y} (hs : MeasurableSet s) (ht : MeasurableSet t) :
    MeasurableEmbedding (Prod.map (Subtype.val : s → X) (Subtype.val : t → Y)) :=
  (MeasurableEmbedding.subtypeVal (hs.prod ht)).comp
    (MeasurableEquiv.Set.prod s t).symm.measurableEmbedding

end Descriptive

namespace Setoid

section HyperfiniteClosure

open Set Function Descriptive

variable {X : Type*} [MeasurableSpace X]

/-- Stepwise monotonicity criterion for `Setoid.HasFiniteBorelExhaustion`: a sequence
`F : ℕ → Setoid X` of finite Borel equivalence relations satisfying `F n x y → F (n + 1) x y` and
`E x y ↔ ∃ n, F n x y` forms an increasing finite Borel exhaustion of `E`. -/
theorem hasFiniteBorelExhaustion_of_succ {E : Setoid X} {F : ℕ → Setoid X}
    (hfin : ∀ n : ℕ, (F n).IsFiniteBorel)
    (hsucc : ∀ (n : ℕ) ⦃x y : X⦄, F n x y → F (n + 1) x y)
    (hrel : ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y) :
    E.HasFiniteBorelExhaustion F := by
  rw [hasFiniteBorelExhaustion_iff]
  refine ⟨hfin, monotone_nat_of_le_succ fun n x y hxy ↦ hsucc n hxy, hrel⟩

/-- Stepwise exhaustion criterion for `Setoid.IsHyperfiniteBorel`: `E : Setoid X` is hyperfinite
Borel whenever there exists `F : ℕ → Setoid X` of finite Borel equivalence relations satisfying
`F n x y → F (n + 1) x y` and `E x y ↔ ∃ n, F n x y`. -/
theorem IsHyperfiniteBorel.of_exists_isFiniteBorel {E : Setoid X} {F : ℕ → Setoid X}
    (hfin : ∀ n : ℕ, (F n).IsFiniteBorel)
    (hsucc : ∀ (n : ℕ) ⦃x y : X⦄, F n x y → F (n + 1) x y)
    (hrel : ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y) :
    E.IsHyperfiniteBorel :=
  (hasFiniteBorelExhaustion_of_succ hfin hsucc hrel).isHyperfiniteBorel

/-- Stepwise exhaustion characterization of `Setoid.IsHyperfiniteBorel`. -/
theorem isHyperfiniteBorel_iff_exists_succ_isFiniteBorel {E : Setoid X} :
    E.IsHyperfiniteBorel ↔ ∃ F : ℕ → Setoid X,
      (∀ n : ℕ, (F n).IsFiniteBorel) ∧
      (∀ (n : ℕ) ⦃x y : X⦄, F n x y → F (n + 1) x y) ∧
      ∀ x y : X, E x y ↔ ∃ n : ℕ, F n x y :=
  ⟨fun h ↦
      let ⟨F, hF⟩ := h.exists_hasFiniteBorelExhaustion
      ⟨F, hF.isFiniteBorel, fun n _ _ hxy ↦ hF.mono (Nat.le_succ n) hxy, hF.rel_iff⟩,
    fun ⟨_, hfin, hsucc, hrel⟩ ↦ IsHyperfiniteBorel.of_exists_isFiniteBorel hfin hsucc hrel⟩

/-- **Countable disjoint Borel cover closure of `Setoid.IsHyperfiniteBorel`**: if `(S i)_{i : ι}` is
a countable pairwise disjoint family of `E`-invariant measurable subsets covering `X` and the
restriction `E.comap (Subtype.val : S i → X)` is hyperfinite Borel for every `i`, then `E` is
hyperfinite Borel on `X`. -/
theorem IsHyperfiniteBorel.of_countable_disjoint_cover {ι : Type*} [Countable ι]
    {E : Setoid X} {S : ι → Set X}
    (hS_meas : ∀ i : ι, MeasurableSet (S i))
    (hS_disj : Pairwise (Disjoint on S))
    (hS_cover : ∀ x : X, ∃ i : ι, x ∈ S i)
    (hS_inv : ∀ (i : ι) ⦃x y : X⦄, x ∈ S i → E x y → y ∈ S i)
    (hS_hyp : ∀ i : ι, (E.comap (Subtype.val : S i → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel := by
  choose F hF using fun i : ι ↦ (hS_hyp i).exists_hasFiniteBorelExhaustion
  have hS_eq : ∀ {i j : ι} {x : X}, x ∈ S i → x ∈ S j → i = j := by
    intro i j x hxi hxj
    by_contra hij
    exact Set.disjoint_left.mp (hS_disj hij) hxi hxj
  let Fglob : ℕ → Setoid X := fun n ↦
    { r := fun x y ↦ ∃ (i : ι) (hx : x ∈ S i) (hy : y ∈ S i), F i n ⟨x, hx⟩ ⟨y, hy⟩
      iseqv :=
        { refl := fun x ↦
            let ⟨i, hx⟩ := hS_cover x
            ⟨i, hx, hx, (F i n).refl ⟨x, hx⟩⟩
          symm := fun ⟨i, hx, hy, hxy⟩ ↦ ⟨i, hy, hx, (F i n).symm hxy⟩
          trans := fun ⟨i, hx, hy, hxy⟩ ⟨j, hy', hz, hyz⟩ ↦ by
            have hij : i = j := hS_eq hy hy'
            subst hij
            exact ⟨i, hx, hz, (F i n).trans hxy hyz⟩ } }
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := Fglob) ?_ ?_ ?_
  · intro n
    rw [isFiniteBorel_iff, isBorel_iff]
    refine ⟨?_, ?_⟩
    · have hgraph : {p : X × X | Fglob n p.1 p.2} =
          ⋃ i : ι, Prod.map (Subtype.val : S i → X) (Subtype.val : S i → X) ''
            {q : S i × S i | F i n q.1 q.2} := by
        ext ⟨x, y⟩
        simp only [mem_ofPred_eq, mem_iUnion, mem_image, Prod.exists, Prod.map_apply,
          Prod.mk.injEq, Subtype.exists]
        exact ⟨fun ⟨i, hx, hy, hxy⟩ ↦ ⟨i, x, hx, y, hy, hxy, rfl, rfl⟩,
          fun ⟨i, _, hx, _, hy, hxy, rfl, rfl⟩ ↦ ⟨i, hx, hy, hxy⟩⟩
      rw [hgraph]
      refine MeasurableSet.iUnion fun i ↦ ?_
      have hemb := measurableEmbedding_prodMap_subtype_coe (hS_meas i) (hS_meas i)
      exact hemb.measurableSet_image.mpr ((hF i).isFiniteBorel n).isBorel.measurableSet_setOf
    · intro x
      obtain ⟨i, hx⟩ := hS_cover x
      have hsub : {y : X | Fglob n x y} ⊆ Subtype.val '' {y : S i | F i n ⟨x, hx⟩ y} := by
        rintro y ⟨j, hx', hy, hxy⟩
        have hij : j = i := hS_eq hx' hx
        subst hij
        exact ⟨⟨y, hy⟩, hxy, rfl⟩
      exact (((hF i).isFiniteBorel n).finite_equivClass ⟨x, hx⟩).image Subtype.val |>.subset hsub
  · rintro n x y ⟨i, hx, hy, hxy⟩
    exact ⟨i, hx, hy, (hF i).mono (Nat.le_succ n) hxy⟩
  · intro x y
    refine ⟨fun hxy ↦ ?_, fun ⟨n, i, hx, hy, hxy⟩ ↦ ((hF i).rel_iff ⟨x, hx⟩ ⟨y, hy⟩).mpr ⟨n, hxy⟩⟩
    obtain ⟨i, hx⟩ := hS_cover x
    have hy : y ∈ S i := hS_inv i hx hxy
    obtain ⟨n, hn⟩ := ((hF i).rel_iff ⟨x, hx⟩ ⟨y, hy⟩).mp hxy
    exact ⟨n, i, hx, hy, hn⟩

/-- `⋃ i, S i = univ` form of `Setoid.IsHyperfiniteBorel.of_countable_disjoint_cover`. -/
theorem IsHyperfiniteBorel.of_iUnion_disjoint {ι : Type*} [Countable ι]
    {E : Setoid X} {S : ι → Set X}
    (hS_meas : ∀ i : ι, MeasurableSet (S i))
    (hS_disj : Pairwise (Disjoint on S))
    (hS_union : (⋃ i : ι, S i) = univ)
    (hS_inv : ∀ (i : ι) ⦃x y : X⦄, x ∈ S i → E x y → y ∈ S i)
    (hS_hyp : ∀ i : ι, (E.comap (Subtype.val : S i → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel :=
  IsHyperfiniteBorel.of_countable_disjoint_cover hS_meas hS_disj
    (fun x ↦ mem_iUnion.mp (hS_union ▸ mem_univ x)) hS_inv hS_hyp

/-- **Complementary invariant measurable split**: if `A : Set X` is `E`-invariant and measurable and
`E` restricted to both `A` and `Aᶜ` is hyperfinite Borel, then `E` is hyperfinite Borel on `X`. -/
theorem IsHyperfiniteBorel.of_compl_cover {E : Setoid X} {A : Set X}
    (hA_meas : MeasurableSet A)
    (hA_inv : ∀ ⦃x y : X⦄, E x y → (x ∈ A ↔ y ∈ A))
    (hA_hyp : (E.comap (Subtype.val : A → X)).IsHyperfiniteBorel)
    (hAc_hyp : (E.comap (Subtype.val : (Aᶜ : Set X) → X)).IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel := by
  let S : Bool → Set X := fun b ↦ if b then A else Aᶜ
  refine IsHyperfiniteBorel.of_countable_disjoint_cover (S := S) ?_ ?_ ?_ ?_ ?_
  · rintro (_ | _)
    exacts [hA_meas.compl, hA_meas]
  · intro b₁ b₂ hb
    cases b₁ <;> cases b₂
    · exact (hb rfl).elim
    · exact disjoint_compl_left
    · exact disjoint_compl_right
    · exact (hb rfl).elim
  · intro x
    by_cases hx : x ∈ A
    · exact ⟨true, hx⟩
    · exact ⟨false, hx⟩
  · rintro (_ | _) x y hx hxy
    · exact fun hyA ↦ hx ((hA_inv hxy).mpr hyA)
    · exact (hA_inv hxy).mp hx
  · rintro (_ | _)
    exacts [hAc_hyp, hA_hyp]

/-- **Injective Borel reduction pullback of `Setoid.IsHyperfiniteBorel`**: if `f : X → Y` is an
injective measurable map between standard Borel spaces reducing `E : Setoid X` to a hyperfinite
Borel equivalence relation `G : Setoid Y` (`E x₁ x₂ ↔ G (f x₁) (f x₂)`), then `E` is hyperfinite
Borel on `X`. -/
theorem IsHyperfiniteBorel.of_injective_borelReduction {Y : Type*} [MeasurableSpace Y]
    {E : Setoid X} {G : Setoid Y} {f : X → Y} (hf_meas : Measurable f) (hf_inj : Injective f)
    (hred : ∀ x₁ x₂ : X, E x₁ x₂ ↔ G (f x₁) (f x₂)) (hG : G.IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel := by
  obtain ⟨F, hF⟩ := hG.exists_hasFiniteBorelExhaustion
  refine IsHyperfiniteBorel.of_exists_isFiniteBorel (F := fun n ↦ (F n).comap f) ?_ ?_ ?_
  · intro n
    rw [isFiniteBorel_iff]
    refine ⟨((hF.isFiniteBorel n).isBorel).comap hf_meas, fun x ↦ ?_⟩
    exact (((hF.isFiniteBorel n).finite_equivClass (f x)).preimage hf_inj.injOn)
  · intro n x y hxy
    exact hF.mono (Nat.le_succ n) hxy
  · intro x y
    rw [hred x y, hF.rel_iff (f x) (f y)]
    rfl

/-- Hyperfiniteness is invariant under measurable equivalences (`MeasurableEquiv`) reducing `E` to
`G`. -/
theorem IsHyperfiniteBorel.of_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    {E : Setoid X} {G : Setoid Y} (e : X ≃ᵐ Y)
    (hred : ∀ x₁ x₂ : X, E x₁ x₂ ↔ G (e x₁) (e x₂)) (hG : G.IsHyperfiniteBorel) :
    E.IsHyperfiniteBorel :=
  IsHyperfiniteBorel.of_injective_borelReduction e.measurable e.injective hred hG

/-- Two equivalence relations intertwined by a `MeasurableEquiv` are simultaneously hyperfinite
Borel. -/
theorem isHyperfiniteBorel_iff_of_measurableEquiv {Y : Type*} [MeasurableSpace Y]
    {E : Setoid X} {G : Setoid Y} (e : X ≃ᵐ Y)
    (hred : ∀ x₁ x₂ : X, E x₁ x₂ ↔ G (e x₁) (e x₂)) :
    E.IsHyperfiniteBorel ↔ G.IsHyperfiniteBorel := by
  refine ⟨fun hE ↦ IsHyperfiniteBorel.of_measurableEquiv e.symm (fun y₁ y₂ ↦ ?_) hE,
    IsHyperfiniteBorel.of_measurableEquiv e hred⟩
  rw [hred (e.symm y₁) (e.symm y₂), e.apply_symm_apply, e.apply_symm_apply]

end HyperfiniteClosure

end Setoid

namespace Function

section BoundedToOneLusinNovikov

open Set Function Descriptive MeasureTheory

variable {X Y : Type*} [MeasurableSpace X] [StandardBorelSpace X]
  [MeasurableSpace Y] [StandardBorelSpace Y]

/-- **Lusin–Novikov bounded-to-one image theorem**: if `f : X → Y` is a `k`-to-one measurable map
between standard Borel spaces, then `f '' s` is measurable for every measurable `s : Set X`. -/
theorem IsBoundedToOne.measurableSet_image {k : ℕ} {f : X → Y}
    (hf_bnd : IsBoundedToOne k f) (hf_meas : Measurable f) {s : Set X} (hs : MeasurableSet s) :
    MeasurableSet (f '' s) := by
  let R : Set (Y × X) := {p : Y × X | p.2 ∈ s ∧ f p.2 = p.1}
  have hR_meas : MeasurableSet R := by
    change MeasurableSet ({p : Y × X | p.2 ∈ s} ∩ {p : Y × X | f p.2 = p.1})
    exact (measurable_snd hs).inter
      ((hf_meas.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst)
  have hR_sec : ∀ y : Y, (verticalSection R y).encard ≤ k := fun y ↦ by
    refine (Set.encard_le_encard ?_).trans (hf_bnd.encard_preimage_singleton_le y)
    rintro x ⟨_, hfx⟩
    exact hfx
  have hf_img : Prod.fst '' R = f '' s := by
    ext y
    simp only [R, mem_image, Prod.exists, mem_ofPred_eq]
    constructor
    · rintro ⟨_, x, ⟨hxs, rfl⟩, rfl⟩
      exact ⟨x, hxs, rfl⟩
    · rintro ⟨x, hxs, rfl⟩
      exact ⟨f x, x, ⟨hxs, rfl⟩, rfl⟩
  rw [← hf_img]
  exact hR_meas.fst_image_of_encard_verticalSection_le hR_sec

/-- **Lusin–Novikov bounded-to-one injective piece decomposition**: if `f : X → Y` is a `k`-to-one
measurable map between standard Borel spaces, then `X` is covered by `k` measurable subsets
`S : Fin k → Set X` on each of which `f` is injective (`Set.InjOn f (S i)`). -/
theorem IsBoundedToOne.exists_measurableSet_injOn_cover {k : ℕ} {f : X → Y}
    (hf_bnd : IsBoundedToOne k f) (hf_meas : Measurable f) :
    ∃ S : Fin k → Set X,
      (∀ i : Fin k, MeasurableSet (S i) ∧ Set.InjOn f (S i)) ∧ (⋃ i : Fin k, S i) = univ := by
  by_cases hne : Nonempty X
  · let R : Set (Y × X) := {p : Y × X | f p.2 = p.1}
    have hR_meas : MeasurableSet R :=
      (hf_meas.comp measurable_snd).measurableSet_eq_of_standardBorel measurable_fst
    have hR_sec : ∀ y : Y, (verticalSection R y).encard ≤ k := fun y ↦ by
      have heq : verticalSection R y = f ⁻¹' {y} := by ext x; simp [R]
      rw [heq]
      exact hf_bnd.encard_preimage_singleton_le y
    let S : Fin k → Set X := fun i ↦ {x : X | borelSectionFn R k i (f x) = x}
    refine ⟨S, fun i ↦ ⟨?_, ?_⟩, ?_⟩
    · exact ((hR_meas.measurable_borelSectionFn hR_sec i).comp
        hf_meas).measurableSet_eq_of_standardBorel measurable_id
    · intro x₁ hx₁ x₂ hx₂ hfx
      dsimp [S] at hx₁ hx₂
      rw [← hx₁, ← hx₂, hfx]
    · refine eq_univ_of_forall fun x ↦ mem_iUnion.mpr ?_
      have hy : f x ∈ Prod.fst '' R := ⟨(f x, x), rfl, rfl⟩
      have hx_mem : x ∈ verticalSection R (f x) := rfl
      rw [← range_borelSectionFn_eq_verticalSection hR_sec hy] at hx_mem
      rcases hx_mem with ⟨i, hi⟩
      exact ⟨i, hi⟩
  · have hEmpty : IsEmpty X := not_nonempty_iff.mp hne
    refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨MeasurableSet.empty, Set.injOn_empty f⟩, ?_⟩
    exact eq_univ_of_forall fun x ↦ (hEmpty.false x).elim

end BoundedToOneLusinNovikov

end Function

namespace Descriptive

section BoundedSectionProjection

open Set MeasureTheory

private lemma exists_rat_interval_separating_finset {r : ℝ} (s : Finset ℝ) (hrs : r ∉ s) :
    ∃ p : ℚ × ℚ, (p.1 : ℝ) < r ∧ r < (p.2 : ℝ) ∧
      ∀ z ∈ s, ¬ ((p.1 : ℝ) < z ∧ z < (p.2 : ℝ)) := by
  classical
  induction s using Finset.induction with
  | empty =>
    obtain ⟨q₁, hq₁⟩ := exists_rat_lt r
    obtain ⟨q₂, hq₂⟩ := exists_rat_gt r
    exact ⟨(q₁, q₂), hq₁, hq₂, by simp⟩
  | insert a s _ ih =>
    have hra : r ≠ a := fun h ↦ hrs (h ▸ Finset.mem_insert_self a s)
    have hrs' : r ∉ s := fun h ↦ hrs (Finset.mem_insert_of_mem h)
    obtain ⟨⟨q₁, q₂⟩, hq₁, hq₂, hsep⟩ := ih hrs'
    rcases lt_or_gt_of_ne hra with har | hra'
    · obtain ⟨q₂', hq₂'1, hq₂'2⟩ := exists_rat_btwn (lt_min hq₂ har)
      refine ⟨(q₁, q₂'), hq₁, hq₂'1, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · intro ⟨_, hz2⟩
        linarith [hz2.trans hq₂'2, min_le_right (q₂ : ℝ) z]
      · intro ⟨hz1, hz2⟩
        exact hsep z hzs ⟨hz1, hz2.trans (hq₂'2.trans_le (min_le_left _ _))⟩
    · obtain ⟨q₁', hq₁'1, hq₁'2⟩ := exists_rat_btwn (max_lt hq₁ hra')
      refine ⟨(q₁', q₂), hq₁'2, hq₂, fun z hz ↦ ?_⟩
      rcases Finset.mem_insert.mp hz with rfl | hzs
      · intro ⟨hz1, _⟩
        linarith [(le_max_right (q₁ : ℝ) z).trans_lt (hq₁'1.trans hz1)]
      · intro ⟨hz1, hz2⟩
        exact hsep z hzs ⟨((le_max_left _ _).trans_lt hq₁'1).trans hz1, hz2⟩

variable {X : Type*} [MeasurableSpace X] [StandardBorelSpace X]

/-- If `Q` is a measurable binary relation on a standard Borel space `X` whose vertical sections are
finite of cardinality at most `Δ`, then `{x : X | k ≤ {y : X | Q x y}.ncard}` is measurable for
every `k : ℕ`. -/
theorem measurableSet_le_ncard_of_bounded_sections {Q : X → X → Prop} {Δ : ℕ}
    (hQ : MeasurableSet {p : X × X | Q p.1 p.2})
    (hfin : ∀ x : X, {y : X | Q x y}.Finite ∧ {y : X | Q x y}.ncard ≤ Δ) (k : ℕ) :
    MeasurableSet {x : X | k ≤ {y : X | Q x y}.ncard} := by
  let R : Set (X × X) := {p : X × X | Q p.1 p.2}
  have hencard : ∀ x : X, (verticalSection R x).encard = ({y : X | Q x y}.ncard : ℕ∞) :=
    fun x ↦ (hfin x).1.cast_ncard_eq.symm
  have hM : ∀ x : X, (verticalSection R x).encard ≤ Δ := fun x ↦ by
    rw [hencard x]
    exact Nat.cast_le.mpr (hfin x).2
  have heq : {x : X | k ≤ {y : X | Q x y}.ncard} =
      {x : X | (k : ℕ∞) ≤ (verticalSection R x).encard} := by
    ext x
    simp [hencard x]
  rw [heq]
  exact hQ.setOf_le_encard_verticalSection hM k

/-- **Bounded-section Borel projection theorem**: if `R` is a measurable relation on a standard
Borel space `X` with vertical sections of size at most `Δ`, then `{x : X | ∃ y ∈ B, R x y}` is
measurable for every measurable `B : Set X`. -/
theorem measurableSet_exists_of_bounded_sections {R : X → X → Prop} {Δ : ℕ}
    (hR : MeasurableSet {p : X × X | R p.1 p.2})
    (hfin : ∀ x : X, {y : X | R x y}.Finite ∧ {y : X | R x y}.ncard ≤ Δ)
    {B : Set X} (hB : MeasurableSet B) :
    MeasurableSet {x : X | ∃ y ∈ B, R x y} := by
  let Q : X → X → Prop := fun x y ↦ R x y ∧ y ∈ B
  have hQ_meas : MeasurableSet {p : X × X | Q p.1 p.2} := hR.inter (hB.preimage measurable_snd)
  have hQ_fin : ∀ x : X, {y : X | Q x y}.Finite ∧ {y : X | Q x y}.ncard ≤ Δ := fun x ↦ by
    have hsub : {y : X | Q x y} ⊆ {y : X | R x y} := fun _ hy ↦ hy.1
    exact ⟨(hfin x).1.subset hsub, (ncard_le_ncard hsub (hfin x).1).trans (hfin x).2⟩
  have h_eq : {x : X | ∃ y ∈ B, R x y} = {x : X | 1 ≤ {y : X | Q x y}.ncard} := by
    ext x
    simp only [Q, mem_ofPred_eq, Nat.one_le_iff_ne_zero, Ne, ncard_eq_zero (hQ_fin x).1,
      ne_empty_iff_nonempty, Set.Nonempty]
    exact ⟨fun ⟨y, hyB, hRxy⟩ ↦ ⟨y, hRxy, hyB⟩, fun ⟨y, hRxy, hyB⟩ ↦ ⟨y, hyB, hRxy⟩⟩
  rw [h_eq]
  exact measurableSet_le_ncard_of_bounded_sections hQ_meas hQ_fin 1

/-- Every Borel graph `G` of bounded degree `≤ Δ` on a standard Borel space `X` admits a countable
family `I : ℕ → Set X` of measurable `G`-independent sets covering `X`. -/
theorem _root_.SimpleGraph.exists_countable_measurable_independent_cover
    {G : SimpleGraph X} {Δ : ℕ} (hB : G.IsBorelGraph) (hΔ : G.HasBoundedDegree Δ) :
    ∃ I : ℕ → Set X, (∀ n : ℕ, MeasurableSet (I n)) ∧
      (∀ (n : ℕ) ⦃x y : X⦄, x ∈ I n → y ∈ I n → ¬ G.Adj x y) ∧
      ∀ x : X, ∃ n : ℕ, x ∈ I n := by
  let U : ℚ × ℚ → Set X := fun p ↦
    {x : X | (p.1 : ℝ) < embeddingReal X x ∧ embeddingReal X x < (p.2 : ℝ)}
  have hU_meas : ∀ p : ℚ × ℚ, MeasurableSet (U p) := fun p ↦
    ((isOpen_lt continuous_const continuous_id).inter
      (isOpen_lt continuous_id continuous_const)).measurableSet.preimage
      (measurable_embeddingReal X)
  have hG_fin : ∀ x : X, {y : X | G.Adj x y}.Finite ∧ {y : X | G.Adj x y}.ncard ≤ Δ :=
    SimpleGraph.hasBoundedDegree_iff_finite_ncard_le.mp hΔ
  let J : ℚ × ℚ → Set X := fun p ↦ U p \ {x : X | ∃ y ∈ U p, G.Adj x y}
  have hJ_meas : ∀ p : ℚ × ℚ, MeasurableSet (J p) := fun p ↦
    (hU_meas p).diff
      (measurableSet_exists_of_bounded_sections hB.measurableSet_adj hG_fin (hU_meas p))
  have hJ_ind : ∀ (p : ℚ × ℚ) ⦃x y : X⦄, x ∈ J p → y ∈ J p → ¬ G.Adj x y :=
    fun _ _ y hx hy hadj ↦ hx.2 ⟨y, hy.1, hadj⟩
  have hJ_cov : ∀ x : X, ∃ p : ℚ × ℚ, x ∈ J p := by
    intro x
    classical
    let s : Finset ℝ := (hΔ.finite_neighborSet x).toFinset.image (embeddingReal X)
    have hnot : embeddingReal X x ∉ s := by
      simp only [s, Finset.mem_image, Finite.mem_toFinset, SimpleGraph.mem_neighborSet, not_exists,
        not_and]
      intro y hadj heq
      exact G.ne_of_adj hadj ((measurableEmbedding_embeddingReal X).injective heq).symm
    obtain ⟨p, hp1, hp2, hp_sep⟩ := exists_rat_interval_separating_finset s hnot
    refine ⟨p, ⟨hp1, hp2⟩, fun h ↦ ?_⟩
    rcases h with ⟨y, hyU, hadj⟩
    exact hp_sep (embeddingReal X y)
      (Finset.mem_image.mpr ⟨y, (hΔ.finite_neighborSet x).mem_toFinset.mpr hadj, rfl⟩) hyU
  obtain ⟨e, he⟩ := exists_surjective_nat (ℚ × ℚ)
  refine ⟨fun n ↦ J (e n), fun n ↦ hJ_meas (e n), fun n ↦ hJ_ind (e n), fun x ↦ ?_⟩
  obtain ⟨p, hp⟩ := hJ_cov x
  obtain ⟨n, rfl⟩ := he p
  exact ⟨n, hp⟩

/-- Bridge to `SetRel.HasCountableBorelColoring` (`TauCeti.SetTheory.Descriptive.BorelColoring`):
every Borel graph `G` of bounded degree `≤ Δ` on a standard Borel space admits a countable Borel
coloring. -/
theorem _root_.SimpleGraph.hasCountableBorelColoring_adj_of_hasBoundedDegree
    {G : SimpleGraph X} {Δ : ℕ} (hB : G.IsBorelGraph) (hΔ : G.HasBoundedDegree Δ) :
    SetRel.HasCountableBorelColoring {p : X × X | G.Adj p.1 p.2} := by
  obtain ⟨I, hIm, hIind, hIcov⟩ := SimpleGraph.exists_countable_measurable_independent_cover hB hΔ
  rw [SetRel.hasCountableBorelColoring_iff_exists_cover]
  refine ⟨I, fun n ↦ ⟨hIm n, ?_⟩, iUnion_eq_univ_iff.mpr hIcov⟩
  exact SetRel.isIndependent_iff.mpr fun _ hx _ hy hadj ↦ hIind n hx hy hadj

end BoundedSectionProjection

section WitnessesOnInt

open Set Function

/-- Reachability characterization for `Descriptive.intSingleEdgeGraph` on `ℤ`. -/
theorem reachable_intSingleEdgeGraph_iff {x y : ℤ} :
    intSingleEdgeGraph.Reachable x y ↔ x = y ∨ intSingleEdgeGraph.Adj x y := by
  constructor
  · rintro ⟨p⟩
    induction p with
    | nil => exact Or.inl rfl
    | cons hadj _ ih =>
      rw [intSingleEdgeGraph_adj] at hadj
      rcases hadj with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rcases ih with rfl | h'
        · exact Or.inr (intSingleEdgeGraph_adj.mpr (Or.inl ⟨rfl, rfl⟩))
        · rw [intSingleEdgeGraph_adj] at h'
          rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · omega
          · exact Or.inl rfl
      · rcases ih with rfl | h'
        · exact Or.inr (intSingleEdgeGraph_adj.mpr (Or.inr ⟨rfl, rfl⟩))
        · rw [intSingleEdgeGraph_adj] at h'
          rcases h' with ⟨h1, rfl⟩ | ⟨h1, rfl⟩
          · exact Or.inl rfl
          · omega
  · rintro (rfl | hadj)
    · exact SimpleGraph.Reachable.refl x
    · exact hadj.reachable

/-- `intSingleEdgeGraph.reachableSetoid` on `ℤ` is a finite Borel equivalence relation. -/
theorem isFiniteBorel_reachableSetoid_intSingleEdgeGraph :
    intSingleEdgeGraph.reachableSetoid.IsFiniteBorel := by
  rw [Setoid.isFiniteBorel_iff, Setoid.isBorel_iff]
  refine ⟨MeasurableSet.of_discrete, fun x ↦ ?_⟩
  have hfin : (insert x ({0, 1} : Set ℤ)).Finite := ((finite_singleton (1 : ℤ)).insert 0).insert x
  refine hfin.subset fun y hy ↦ ?_
  rcases reachable_intSingleEdgeGraph_iff.mp hy with rfl | hadj
  · exact mem_insert x _
  · rw [intSingleEdgeGraph_adj] at hadj
    rcases hadj with ⟨_, rfl⟩ | ⟨_, rfl⟩ <;> simp

/-- `intSingleEdgeGraph.reachableSetoid` on `ℤ` is hyperfinite Borel. -/
theorem isHyperfiniteBorel_reachableSetoid_intSingleEdgeGraph :
    intSingleEdgeGraph.reachableSetoid.IsHyperfiniteBorel :=
  isFiniteBorel_reachableSetoid_intSingleEdgeGraph.isHyperfiniteBorel

/-- Positive `[Nontrivial]` witness on `ℤ`: `intSingleEdgeGraph` is a hyperfinite Borel graph. -/
theorem isHyperfiniteBorelGraph_intSingleEdgeGraph :
    intSingleEdgeGraph.IsHyperfiniteBorelGraph :=
  SimpleGraph.isHyperfiniteBorelGraph_iff.mpr
    ⟨isBorelGraph_intSingleEdgeGraph, isHyperfiniteBorel_reachableSetoid_intSingleEdgeGraph⟩

/-- Negative `[Nontrivial]` witness on `(ℤ, ⊥)`: `intSingleEdgeGraph` is not a hyperfinite Borel
graph under the indiscrete σ-algebra. -/
theorem not_isHyperfiniteBorelGraph_intSingleEdgeGraph_bot :
    ¬ @SimpleGraph.IsHyperfiniteBorelGraph ℤ ⊥ intSingleEdgeGraph :=
  fun h ↦ not_isBorelGraph_intSingleEdgeGraph_bot
    ((@SimpleGraph.isHyperfiniteBorelGraph_iff ℤ ⊥ intSingleEdgeGraph).mp h).1

/-- Negative `[Nontrivial]` witness on `ℤ`: `(⊤ : Setoid ℤ)` is not finite Borel. -/
theorem not_isFiniteBorel_top_int : ¬ (⊤ : Setoid ℤ).IsFiniteBorel := by
  intro h
  have hfin := h.finite_equivClass 0
  simp only [Setoid.top_def] at hfin
  exact infinite_univ hfin

/-- Active witness on `[Nontrivial] ℤ` for
`Function.IsBoundedToOne.exists_measurableSet_injOn_cover` applied to `Int.natAbs : ℤ → ℕ`. -/
theorem exists_injOn_cover_natAbs_int :
    ∃ S : Fin 2 → Set ℤ,
      (∀ i : Fin 2, MeasurableSet (S i) ∧ Set.InjOn Int.natAbs (S i)) ∧
        (⋃ i : Fin 2, S i) = univ :=
  isBoundedToOne_two_natAbs.exists_measurableSet_injOn_cover (measurable_of_countable _)

end WitnessesOnInt

end Descriptive
