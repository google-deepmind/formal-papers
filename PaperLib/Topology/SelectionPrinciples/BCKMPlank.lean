module

public import PaperLib.SetTheory.Ordinal.Compactification
public import PaperLib.Topology.SelectionPrinciples.StarSelection

import Mathlib.SetTheory.Cardinal.Regular

/-!
# The Bonanzinga--Cammaroto--Kočinac--Matveev Deleted Tychonoff Plank

Construction and star-covering separation properties of the
Bonanzinga--Cammaroto--Kočinac--Matveev (BCKM) deleted plank
$(\alpha(D(\kappa)) \times [0, \kappa^+]) \setminus \{(\infty, \kappa^+)\}$ built over an
uncountable discrete space $D(\kappa)$: it is a Tychonoff ($T_{3.5}$) space that is star-Rothberger
(hence star-Menger) yet not strongly star-Menger (hence not strongly star-Rothberger), yielding a
universe-polymorphic witness separating star from strongly star covering properties.

## Main declarations

- `Topology.BCKMPlank`, `Topology.instTopologicalSpaceBCKMPlank`,
  `Topology.instT2SpaceBCKMPlank`, `Topology.instT35SpaceBCKMPlank`: the BCKM deleted plank
  carrier, induced subspace topology, and Hausdorff ($T_2$) and Tychonoff ($T_{3.5}$) instances.
- `Topology.not_isStronglyStarMengerSpace_bckmPlank`,
  `Topology.not_isStronglyStarRothbergerSpace_bckmPlank`: failure of strongly star-Menger and
  strongly star-Rothberger covering properties over any uncountable discrete space $D$.
- `Topology.isStarRothbergerSpace_bckmPlank`, `Topology.isStarMengerSpace_bckmPlank`:
  star-Rothberger and star-Menger covering properties over any uncountable discrete space $D$.
- `Topology.exists_t35Space_isStarRothbergerSpace_not_isStronglyStarMengerSpace`:
  universe-polymorphic existence of a Tychonoff ($T_{3.5}$) space in `Type u` that is
  star-Rothberger and star-Menger yet neither strongly star-Menger nor strongly star-Rothberger.

## References

* Javier Casas de la Rosa, *Relationships between some selection principles and star selection
  principles*, arXiv:2109.11588 (2021) (source licensed under CC BY 4.0).
-/

public section

universe u

namespace Topology

/-! ### Bonanzinga--Cammaroto--Kočinac--Matveev plank -/

section BCKMPlank

/-- The **Bonanzinga--Cammaroto--Kočinac--Matveev (BCKM) plank** built over a type $D$: the
subspace $(\alpha(D) \times [0, \kappa^+]) \setminus \{(\infty, \kappa^+)\}$ obtained by deleting
the top-infinity corner from the product of `OnePoint D` and the closed ordinal interval
`Set.Iic (Order.succ (Cardinal.mk D)).ord`. -/
@[expose]
def BCKMPlank (D : Type u) : Type (u + 1) :=
  {p : OnePoint D × Set.Iic (Order.succ (Cardinal.mk D)).ord //
    p ≠ (OnePoint.infty, ⟨(Order.succ (Cardinal.mk D)).ord, Set.self_mem_Iic⟩)}

/-- Subspace topology on `BCKMPlank D` inherited from
`OnePoint D × Set.Iic (Order.succ (Cardinal.mk D)).ord`. -/
instance instTopologicalSpaceBCKMPlank (D : Type u) [TopologicalSpace D] :
    TopologicalSpace (BCKMPlank D) :=
  TopologicalSpace.induced Subtype.val inferInstance

private lemma isEmbedding_bckmVal {D : Type u} [TopologicalSpace D] :
    IsEmbedding (Subtype.val : BCKMPlank D →
      OnePoint D × Set.Iic (Order.succ (Cardinal.mk D)).ord) :=
  ⟨⟨rfl⟩, Subtype.val_injective⟩

/-- When $D$ carries the discrete topology, `BCKMPlank D` is a Tychonoff ($T_{3.5}$) space. -/
instance instT35SpaceBCKMPlank (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    T35Space (BCKMPlank D) := isEmbedding_bckmVal.t35Space

/-- When $D$ carries the discrete topology, `BCKMPlank D` is a Hausdorff ($T_2$) space. -/
instance instT2SpaceBCKMPlank (D : Type u) [TopologicalSpace D] [DiscreteTopology D] :
    T2Space (BCKMPlank D) := isEmbedding_bckmVal.t2Space

private def IsRothbergerSubset {Z : Type*} [TopologicalSpace Z] (s : Set Z) : Prop :=
  ∀ 𝒲 : ℕ → Set (Set Z), (∀ n, 𝒲 n ∈ openCovers Z) →
    ∃ W : ℕ → Set Z, (∀ n, W n ∈ 𝒲 n) ∧ s ⊆ ⋃ n, W n

private lemma isRothbergerSpace_iff_isRothbergerSubset_univ {Z : Type*} [TopologicalSpace Z] :
    IsRothbergerSpace Z ↔ IsRothbergerSubset (Set.univ : Set Z) := by
  rw [isRothbergerSpace_iff]; refine ⟨fun h 𝒲 h𝒲 ↦ ?_, fun h 𝒲 h𝒲 ↦ ?_⟩
  · obtain ⟨W, hW, hcov⟩ := h 𝒲 fun n ↦ mem_openCovers_iff.mp (h𝒲 n)
    exact ⟨W, hW, hcov.symm.subset⟩
  · obtain ⟨W, hW, hsub⟩ := h 𝒲 fun n ↦ mem_openCovers_iff.mpr (h𝒲 n)
    exact ⟨W, hW, Set.univ_subset_iff.mp hsub⟩

private lemma isRothbergerSubset_empty {Z : Type*} [TopologicalSpace Z] [Nonempty Z] :
    IsRothbergerSubset (∅ : Set Z) := fun 𝒲 h𝒲 ↦ by
  obtain ⟨z₀⟩ := ‹Nonempty Z›
  choose W hW _ using fun n ↦
    Set.mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒲 n)).2.symm ▸ Set.mem_univ z₀)
  exact ⟨W, hW, Set.empty_subset _⟩

private lemma IsRothbergerSubset.union {Z : Type*} [TopologicalSpace Z] {s₁ s₂ : Set Z}
    (h₁ : IsRothbergerSubset s₁) (h₂ : IsRothbergerSubset s₂) :
    IsRothbergerSubset (s₁ ∪ s₂) := fun 𝒲 h𝒲 ↦ by
  obtain ⟨W₁, hW₁, hs₁⟩ := h₁ (fun k ↦ 𝒲 (2 * k)) fun k ↦ h𝒲 (2 * k)
  obtain ⟨W₂, hW₂, hs₂⟩ := h₂ (fun k ↦ 𝒲 (2 * k + 1)) fun k ↦ h𝒲 (2 * k + 1)
  let W : ℕ → Set Z := fun n ↦ if n % 2 = 0 then W₁ (n / 2) else W₂ (n / 2)
  refine ⟨W, fun n ↦ ?_, Set.union_subset (hs₁.trans ?_) (hs₂.trans ?_)⟩
  · dsimp only [W]; split_ifs with hmod
    · have heq : 2 * (n / 2) = n := by omega
      simpa only [heq] using hW₁ (n / 2)
    · have heq : 2 * (n / 2) + 1 = n := by omega
      simpa only [heq] using hW₂ (n / 2)
  · intro z hz; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨2 * k, by simpa [W] using hk⟩
  · intro z hz; obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨2 * k + 1, by
      have hmod : (2 * k + 1) % 2 ≠ 0 := by omega
      have hdiv : (2 * k + 1) / 2 = k := by omega
      simpa [W, hmod, hdiv] using hk⟩

private lemma IsRothbergerSubset.biUnion_finite {Z ι : Type*} [TopologicalSpace Z] [Nonempty Z]
    {F : Set ι} (hF : F.Finite) {t : ι → Set Z} (ht : ∀ i ∈ F, IsRothbergerSubset (t i)) :
    IsRothbergerSubset (⋃ i ∈ F, t i) := by
  induction F, hF using Set.Finite.induction_on with
  | empty => simpa using isRothbergerSubset_empty
  | @insert a s _ _ ih =>
    rw [Set.biUnion_insert]
    exact (ht a (Set.mem_insert a s)).union (ih fun i hi ↦ ht i (Set.mem_insert_of_mem a hi))

private lemma IsRothbergerSubset.image {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    {f : Y → Z} (hf : Continuous f) {s : Set Y} (hs : IsRothbergerSubset s) :
    IsRothbergerSubset (f '' s) := fun 𝒲 h𝒲 ↦ by
  let 𝒱 : ℕ → Set (Set Y) := fun n ↦ (fun W ↦ f ⁻¹' W) '' 𝒲 n
  have h𝒱 : ∀ n, 𝒱 n ∈ openCovers Y := fun n ↦ by
    obtain ⟨hopen, hcov⟩ := mem_openCovers_iff.mp (h𝒲 n)
    refine mem_openCovers_iff.mpr ⟨by rintro _ ⟨W, hW, rfl⟩; exact (hopen W hW).preimage hf,
      Set.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
    obtain ⟨W, hW, hfy⟩ := Set.mem_sUnion.mp (hcov.symm ▸ Set.mem_univ (f y))
    exact Set.mem_sUnion.mpr ⟨f ⁻¹' W, ⟨W, hW, rfl⟩, hfy⟩
  obtain ⟨V, hV, hsub⟩ := hs 𝒱 h𝒱
  choose W hW hVW using hV
  refine ⟨W, hW, ?_⟩
  rintro _ ⟨y, hy, rfl⟩; obtain ⟨n, hn⟩ := Set.mem_iUnion.mp (hsub hy)
  exact Set.mem_iUnion.mpr ⟨n, by rwa [← hVW n] at hn⟩

private lemma isRothbergerSubset_range_of_isRothbergerSpace {Y Z : Type*} [TopologicalSpace Y]
    [TopologicalSpace Z] [hY : _root_.Fact (IsRothbergerSpace Y)] {f : Y → Z}
    (hf : Continuous f) : IsRothbergerSubset (Set.range f) := by
  rw [← Set.image_univ]; exact (isRothbergerSpace_iff_isRothbergerSubset_univ.mp hY.out).image hf

private lemma isRothbergerSubset_of_subset_insert {Z : Type*} [TopologicalSpace Z]
    {s W₀ t : Set Z} {𝒲 : ℕ → Set (Set Z)} (hW₀ : W₀ ∈ 𝒲 0) (ht : IsRothbergerSubset t)
    (hsub : s ⊆ W₀ ∪ t) (h𝒲 : ∀ k, 𝒲 (k + 1) ∈ openCovers Z) :
    ∃ W : ℕ → Set Z, (∀ n, W n ∈ 𝒲 n) ∧ s ⊆ ⋃ n, W n := by
  obtain ⟨W', hW', ht'⟩ := ht (fun k ↦ 𝒲 (k + 1)) h𝒲
  refine ⟨fun n ↦ Nat.casesOn n W₀ W', fun n ↦ ?_, hsub.trans ?_⟩
  · cases n with | zero => exact hW₀ | succ k => exact hW' k
  · rintro z (hz | hz)
    · exact Set.mem_iUnion.mpr ⟨0, hz⟩
    · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (ht' hz); exact Set.mem_iUnion.mpr ⟨k + 1, hk⟩

private lemma exists_Ioc_subset_of_isOpen_Iic {a : Ordinal} {B : Set (Set.Iic a)} (hB : IsOpen B)
    {q : Set.Iic a} (hq : q ∈ B) (hq0 : 0 < q.val) :
    ∃ β < q.val, ∀ r : Set.Iic a, β < r.val → r.val ≤ q.val → r ∈ B := by
  have hopen : IsOpen ((Subtype.val : Set.Iic a → Ordinal) '' B) :=
    (Ordinal.isOpen_Iic_ordinal a).isOpenEmbedding_subtypeVal.isOpenMap B hB
  obtain ⟨β, hβ, hsub⟩ := exists_Ioc_subset_of_mem_nhds (hopen.mem_nhds ⟨q, hq, rfl⟩) ⟨0, hq0⟩
  exact ⟨β, hβ, fun r hr₁ hr₂ ↦ let ⟨_, hr'B, hr'eq⟩ := hsub ⟨hr₁, hr₂⟩; Subtype.ext hr'eq ▸ hr'B⟩

private lemma isRothbergerSpace_Iic (δ : Ordinal) : IsRothbergerSpace (Set.Iic δ) := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    rw [isRothbergerSpace_iff_isRothbergerSubset_univ]; intro 𝒲 h𝒲
    have h0le : (0 : Ordinal) ≤ δ := zero_le
    have : Nonempty (Set.Iic δ) := ⟨⟨0, Set.mem_Iic.mpr h0le⟩⟩
    let topPt : Set.Iic δ := ⟨δ, Set.self_mem_Iic⟩
    obtain ⟨W₀, hW₀_mem, htop⟩ :=
      Set.mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒲 0)).2.symm ▸ Set.mem_univ topPt)
    rcases eq_or_lt_of_le h0le with rfl | hδ_pos
    · refine isRothbergerSubset_of_subset_insert hW₀_mem isRothbergerSubset_empty ?_
        fun k ↦ h𝒲 (k + 1)
      intro r _
      have hr0 : r = topPt := Subtype.ext (le_antisymm (Set.mem_Iic.mp r.property) zero_le)
      exact Or.inl (hr0 ▸ htop)
    · obtain ⟨β, hβ, hIoc⟩ := exists_Ioc_subset_of_isOpen_Iic
        ((mem_openCovers_iff.mp (h𝒲 0)).1 W₀ hW₀_mem) htop hδ_pos
      let ι : Set.Iic β → Set.Iic δ :=
        fun x ↦ ⟨x.val, Set.mem_Iic.mpr ((Set.mem_Iic.mp x.property).trans hβ.le)⟩
      have hι_cont : Continuous ι := Continuous.subtype_mk continuous_subtypeVal _
      have : _root_.Fact (IsRothbergerSpace (Set.Iic β)) := ⟨ih β hβ⟩
      refine isRothbergerSubset_of_subset_insert hW₀_mem
        (isRothbergerSubset_range_of_isRothbergerSpace hι_cont) ?_ fun k ↦ h𝒲 (k + 1)
      intro r _
      exact (lt_or_ge β r.val).elim (fun hgt ↦ Or.inl (hIoc r hgt (Set.mem_Iic.mp r.property)))
        fun hle ↦ Or.inr ⟨⟨r.val, Set.mem_Iic.mpr hle⟩, rfl⟩

private lemma isRothbergerSpace_onePoint_prod_Iic {D : Type*} [TopologicalSpace D]
    [DiscreteTopology D] (δ : Ordinal) : IsRothbergerSpace (OnePoint D × Set.Iic δ) := by
  induction δ using WellFoundedLT.induction with
  | ind δ ih =>
    rw [isRothbergerSpace_iff_isRothbergerSubset_univ]; intro 𝒲 h𝒲
    have h0le : (0 : Ordinal) ≤ δ := zero_le
    have : Nonempty (OnePoint D × Set.Iic δ) := ⟨(OnePoint.infty, ⟨0, Set.mem_Iic.mpr h0le⟩)⟩
    let topQ : Set.Iic δ := ⟨δ, Set.self_mem_Iic⟩
    obtain ⟨W₀, hW₀_mem, htop⟩ := Set.mem_sUnion.mp
      ((mem_openCovers_iff.mp (h𝒲 0)).2.symm ▸ Set.mem_univ (OnePoint.infty, topQ))
    obtain ⟨A, B, hA_open, hB_open, hA_inf, hB_top, hAB_sub⟩ :=
      isOpen_prod_iff.mp ((mem_openCovers_iff.mp (h𝒲 0)).1 W₀ hW₀_mem) OnePoint.infty topQ htop
    let F : Set D := {d : D | (d : OnePoint D) ∉ A}
    have hF_fin : F.Finite :=
      (((OnePoint.isOpen_iff_of_mem hA_inf).mp hA_open).2).finite_of_discrete
    have : _root_.Fact (IsRothbergerSpace (Set.Iic δ)) := ⟨isRothbergerSpace_Iic δ⟩
    have hvert : IsRothbergerSubset
        (⋃ d ∈ F, Set.range (fun q : Set.Iic δ ↦ ((d : OnePoint D), q))) :=
      IsRothbergerSubset.biUnion_finite hF_fin fun d _ ↦
        isRothbergerSubset_range_of_isRothbergerSpace (continuous_const.prodMk continuous_id)
    rcases eq_or_lt_of_le h0le with rfl | hδ_pos
    · refine isRothbergerSubset_of_subset_insert hW₀_mem hvert ?_ fun k ↦ h𝒲 (k + 1)
      rintro ⟨x, q⟩ _
      have hq0 : q = topQ := Subtype.ext (le_antisymm (Set.mem_Iic.mp q.property) zero_le)
      by_cases hxA : x ∈ A
      · exact Or.inl (hAB_sub ⟨hxA, hq0 ▸ hB_top⟩)
      · obtain ⟨d, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hxA (h ▸ hA_inf) : x ≠ _)
        exact Or.inr (Set.mem_biUnion hxA ⟨q, rfl⟩)
    · obtain ⟨β, hβ, hIoc⟩ := exists_Ioc_subset_of_isOpen_Iic hB_open hB_top hδ_pos
      let emb : OnePoint D × Set.Iic β → OnePoint D × Set.Iic δ :=
        fun p ↦ (p.1, ⟨p.2.val, Set.mem_Iic.mpr ((Set.mem_Iic.mp p.2.property).trans hβ.le)⟩)
      have hemb_cont : Continuous emb :=
        continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _)
      have : _root_.Fact (IsRothbergerSpace (OnePoint D × Set.Iic β)) := ⟨ih β hβ⟩
      refine isRothbergerSubset_of_subset_insert hW₀_mem
        (hvert.union (isRothbergerSubset_range_of_isRothbergerSpace hemb_cont)) ?_
        fun k ↦ h𝒲 (k + 1)
      rintro ⟨x, q⟩ _
      rcases lt_or_ge β q.val with hgt | hle
      · by_cases hxA : x ∈ A
        · exact Or.inl (hAB_sub ⟨hxA, hIoc q hgt (Set.mem_Iic.mp q.property)⟩)
        · obtain ⟨d, rfl⟩ := OnePoint.ne_infty_iff_exists.mp (fun h ↦ hxA (h ▸ hA_inf) : x ≠ _)
          exact Or.inr (Or.inl (Set.mem_biUnion hxA ⟨q, rfl⟩))
      · exact Or.inr (Or.inr ⟨(x, ⟨q.val, Set.mem_Iic.mpr hle⟩), rfl⟩)

/-- Over any uncountable discrete space $D$, the plank `BCKMPlank D` is not strongly
star-Menger. -/
theorem not_isStronglyStarMengerSpace_bckmPlank {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] : ¬ IsStronglyStarMengerSpace (BCKMPlank D) := by
  intro hssm
  let lam : Ordinal.{u} := (Order.succ (Cardinal.mk D)).ord
  let Ubot : Set (BCKMPlank D) := {p | p.val.2.val < lam}
  let Svert : D → Set (BCKMPlank D) := fun d ↦ {p | p.val.1 = (d : OnePoint D)}
  let 𝒰₀ : Set (Set (BCKMPlank D)) := insert Ubot (Set.range Svert)
  have hval_cont : Continuous (Subtype.val : BCKMPlank D → _) := isEmbedding_bckmVal.continuous
  have h𝒰₀ : 𝒰₀ ∈ openCovers (BCKMPlank D) := by
    refine mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩
    · rintro U (rfl | ⟨d, rfl⟩)
      · exact isOpen_Iio.preimage (continuous_subtypeVal.comp (continuous_snd.comp hval_cont))
      · have hd : IsOpen ({(d : OnePoint D)} : Set (OnePoint D)) :=
          Set.image_singleton (f := ((↑) : D → OnePoint D)) (a := d) ▸
            OnePoint.isOpenEmbedding_coe.isOpenMap {d} (isOpen_discrete {d})
        exact hd.preimage (continuous_fst.comp hval_cont)
    · rcases lt_or_eq_of_le (Set.mem_Iic.mp p.val.2.property) with hlt | heq
      · exact Set.mem_sUnion.mpr ⟨Ubot, Set.mem_insert _ _, Set.mem_ofPred_eq.mpr hlt⟩
      · obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp
          (fun hinf ↦ p.property (Prod.ext hinf (Subtype.ext heq)) : p.val.1 ≠ _)
        exact Set.mem_sUnion.mpr
          ⟨Svert d, Set.mem_insert_of_mem _ ⟨d, rfl⟩, Set.mem_ofPred_eq.mpr hd.symm⟩
  rw [isStronglyStarMengerSpace_iff, hasStronglyStarFinSelection_iff,
    hasStronglyStarSelection_iff] at hssm
  obtain ⟨K, hK, hcov⟩ := hssm (fun _ ↦ 𝒰₀) fun _ ↦ h𝒰₀
  let hit : Set D := ((↑) : D → OnePoint D) ⁻¹' ((fun p : BCKMPlank D ↦ p.val.1) '' ⋃ n, K n)
  have hhit_cnt : hit.Countable :=
    ((Set.countable_iUnion fun n ↦ (hK n).countable).image _).preimage OnePoint.coe_injective
  obtain ⟨d₀, hd₀⟩ : (hitᶜ).Nonempty := Set.nonempty_compl.mpr fun huniv ↦
    not_countable_iff.mpr ‹Uncountable D› (Set.countable_univ_iff.mp (huniv ▸ hhit_cnt))
  let p₀ : BCKMPlank D := ⟨((d₀ : OnePoint D), ⟨lam, Set.self_mem_Iic⟩), by simp⟩
  obtain ⟨_, ⟨n, rfl⟩, hp₀⟩ :=
    Set.mem_sUnion.mp ((mem_openCovers_iff.mp hcov).2.symm ▸ Set.mem_univ p₀)
  obtain ⟨U, hU_mem, ⟨q, hqU, hqK⟩, hp₀U⟩ := mem_setStar_iff.mp hp₀
  rcases hU_mem with rfl | ⟨d, rfl⟩
  · exact lt_irrefl lam (Set.mem_ofPred_eq.mp hp₀U)
  · cases OnePoint.coe_injective (Set.mem_ofPred_eq.mp hp₀U).symm
    exact hd₀ ⟨q, Set.mem_iUnion.mpr ⟨n, hqK⟩, Set.mem_ofPred_eq.mp hqU⟩

/-- Over any uncountable discrete space $D$, the plank `BCKMPlank D` is not strongly
star-Rothberger. -/
theorem not_isStronglyStarRothbergerSpace_bckmPlank {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] : ¬ IsStronglyStarRothbergerSpace (BCKMPlank D) :=
  fun h ↦ not_isStronglyStarMengerSpace_bckmPlank h.isStronglyStarMengerSpace

private lemma iSup_nat_lt_ord_succ {D : Type u} [Uncountable D] {f : ℕ → Ordinal.{u}}
    (hf : ∀ k, f k < (Order.succ (Cardinal.mk D)).ord) :
    ⨆ k, f k < (Order.succ (Cardinal.mk D)).ord := by
  rw [← Equiv.ulift.iSup_comp]; refine Ordinal.iSup_lt_of_lt_cof ?_ fun k ↦ hf k.down
  rw [(Cardinal.isRegular_succ Cardinal.aleph0_lt_mk.le).cof_ord, Cardinal.mk_uLift,
    Cardinal.mk_nat, Cardinal.lift_aleph0]
  exact Cardinal.aleph0_lt_mk.trans (Order.lt_succ _)

private lemma exists_infty_tail_ptStar_bckmPlank {D : Type u} [TopologicalSpace D]
    [Uncountable D] {𝒲 : Set (Set (BCKMPlank D))} (h𝒲 : 𝒲 ∈ openCovers (BCKMPlank D)) :
    let lam := (Order.succ (Cardinal.mk D)).ord
    ∃ (α₁ : Ordinal.{u}) (hα₁ : α₁ < lam),
      ∀ (ξ : Ordinal.{u}) (hξ : ξ < lam), α₁ < ξ →
        (⟨(OnePoint.infty, ⟨ξ, Set.mem_Iic.mpr hξ.le⟩),
            fun h ↦ hξ.ne (congrArg (fun x ↦ x.2.val) h)⟩ : BCKMPlank D) ∈
          ptStar ⟨(OnePoint.infty, ⟨α₁, Set.mem_Iic.mpr hα₁.le⟩),
            fun h ↦ hα₁.ne (congrArg (fun x ↦ x.2.val) h)⟩ 𝒲 := by
  intro lam
  have hreg : (Order.succ (Cardinal.mk D)).IsRegular :=
    Cardinal.isRegular_succ Cardinal.aleph0_lt_mk.le
  let infPt : ∀ (ξ : Ordinal.{u}) (hξ : ξ < lam), BCKMPlank D := fun ξ hξ ↦
    ⟨(OnePoint.infty, ⟨ξ, Set.mem_Iic.mpr hξ.le⟩), fun h ↦ hξ.ne (congrArg (fun x ↦ x.2.val) h)⟩
  by_contra hno; push Not at hno
  have hstep : ∀ a : Set.Iio lam, ∃ b : Set.Iio lam,
      a.val < b.val ∧ infPt b.val b.property ∉ ptStar (infPt a.val a.property) 𝒲 := fun a ↦
    let ⟨ξ, hξ, haξ, hnot⟩ := hno a.val a.property; ⟨⟨ξ, hξ⟩, haξ, hnot⟩
  choose next hnext_gt hnext_not using hstep
  let seq : ℕ → Set.Iio lam := Nat.rec ⟨0, Set.mem_Iio.mpr hreg.ord_pos⟩ fun _ a ↦ next a
  let ξ_top : Ordinal.{u} := ⨆ k : ℕ, (seq k).val
  have hξ_top : ξ_top < lam := iSup_nat_lt_ord_succ fun k ↦ Set.mem_Iio.mp (seq k).property
  have hbdd : BddAbove (Set.range fun k : ℕ ↦ (seq k).val) := Ordinal.bddAbove_of_small
  have hξ_pos : 0 < ξ_top := (hnext_gt (seq 0)).trans_le (le_ciSup hbdd 1)
  obtain ⟨h𝒲_open, h𝒲_cov⟩ := mem_openCovers_iff.mp h𝒲
  obtain ⟨V, hV_mem, htopV⟩ := Set.mem_sUnion.mp (h𝒲_cov.symm ▸ Set.mem_univ (infPt ξ_top hξ_top))
  obtain ⟨G, hG_open, hVG⟩ := isEmbedding_bckmVal.isInducing.isOpen_iff.mp (h𝒲_open V hV_mem)
  obtain ⟨δ, hδ, hIoc⟩ := exists_Ioc_subset_of_isOpen_Iic
    (hG_open.preimage (continuous_const.prodMk continuous_id))
    (Set.mem_ofPred_eq.mpr (by rw [← hVG] at htopV; exact htopV)) hξ_pos
  obtain ⟨k, hk⟩ := (lt_ciSup_iff hbdd).mp hδ
  have hk_in : infPt (seq k).val (Set.mem_Iio.mp (seq k).property) ∈ V := by
    rw [← hVG]; exact Set.mem_ofPred_eq.mp
      (hIoc ⟨(seq k).val, Set.mem_Iic.mpr (Set.mem_Iio.mp (seq k).property).le⟩ hk
          (le_ciSup hbdd k))
  have hk1_in : infPt (seq (k + 1)).val (Set.mem_Iio.mp (seq (k + 1)).property) ∈ V := by
    rw [← hVG]; exact Set.mem_ofPred_eq.mp (hIoc
      ⟨(seq (k + 1)).val, Set.mem_Iic.mpr (Set.mem_Iio.mp (seq (k + 1)).property).le⟩
      (hk.trans (hnext_gt (seq k))) (le_ciSup hbdd (k + 1)))
  exact hnext_not (seq k) (mem_ptStar_iff.mpr ⟨V, hV_mem, hk_in, hk1_in⟩)

/-- **Bonanzinga--Cammaroto--Kočinac--Matveev theorem**: over any uncountable discrete space $D$,
the plank `BCKMPlank D` is a star-Rothberger space. -/
theorem isStarRothbergerSpace_bckmPlank {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] : IsStarRothbergerSpace (BCKMPlank D) := by
  rw [isStarRothbergerSpace_iff, hasStarSingleSelection_iff]; intro 𝒰 h𝒰
  let κ : Cardinal.{u} := Cardinal.mk D
  let lam : Ordinal.{u} := (Order.succ κ).ord
  have hreg : (Order.succ κ).IsRegular := Cardinal.isRegular_succ Cardinal.aleph0_lt_mk.le
  have hlam_lim : Order.IsSuccLimit lam := Cardinal.isSuccLimit_ord hreg.aleph0_le
  -- Stage 0: cover `{↑d} × (β₀, lam]` for all outside a finite set `F₀ ⊆ D`
  obtain ⟨h0_open, h0_cov⟩ := mem_openCovers_iff.mp (h𝒰 0)
  have htop_ray : ∀ d : D, ∃ W ∈ 𝒰 0, ∃ γ < lam, ∀ p : BCKMPlank D,
      p.val.1 = (d : OnePoint D) → γ < p.val.2.val → p ∈ W := fun d ↦ by
    let pd : BCKMPlank D := ⟨((d : OnePoint D), ⟨lam, Set.self_mem_Iic⟩), by simp⟩
    obtain ⟨W, hW_mem, hpdW⟩ := Set.mem_sUnion.mp (h0_cov.symm ▸ Set.mem_univ pd)
    obtain ⟨G, hG_open, hWG⟩ := isEmbedding_bckmVal.isInducing.isOpen_iff.mp (h0_open W hW_mem)
    obtain ⟨γ, hγ, hIoc⟩ := exists_Ioc_subset_of_isOpen_Iic
      (hG_open.preimage (continuous_const.prodMk continuous_id))
      (Set.mem_ofPred_eq.mpr (by rw [← hWG] at hpdW; exact hpdW)) hreg.ord_pos
    refine ⟨W, hW_mem, γ, hγ, fun p hp₁ hp₂ ↦ ?_⟩
    rw [← hWG]; change (p.val.1, p.val.2) ∈ G; rw [hp₁]
    exact Set.mem_ofPred_eq.mp (hIoc p.val.2 hp₂ (Set.mem_Iic.mp p.val.2.property))
  choose Wd hWd_mem γ hγ_lt hWd_ray using htop_ray
  let β₀ : Ordinal.{u} := ⨆ d : D, γ d
  have hβ₀ : β₀ < lam :=
    Ordinal.iSup_lt_of_lt_cof (by rw [hreg.cof_ord]; exact Order.lt_succ κ) hγ_lt
  have hβ₀1 : β₀ + 1 < lam := hlam_lim.add_one_lt hβ₀
  let p₀ : BCKMPlank D := ⟨(OnePoint.infty, ⟨β₀ + 1, Set.mem_Iic.mpr hβ₀1.le⟩),
    fun h ↦ hβ₀1.ne (congrArg (fun x ↦ x.2.val) h)⟩
  obtain ⟨U₀, hU₀_mem, hp₀U₀⟩ := Set.mem_sUnion.mp (h0_cov.symm ▸ Set.mem_univ p₀)
  obtain ⟨G₀, hG₀_open, hU₀G₀⟩ := isEmbedding_bckmVal.isInducing.isOpen_iff.mp (h0_open U₀ hU₀_mem)
  let A₀ : Set (OnePoint D) := {x | (x, ⟨β₀ + 1, Set.mem_Iic.mpr hβ₀1.le⟩) ∈ G₀}
  have hA₀_open : IsOpen A₀ := hG₀_open.preimage (continuous_id.prodMk continuous_const)
  have hA₀_inf : OnePoint.infty ∈ A₀ :=
    Set.mem_ofPred_eq.mpr (by rw [← hU₀G₀] at hp₀U₀; exact hp₀U₀)
  let F₀ : Set D := {d : D | (d : OnePoint D) ∉ A₀}
  have hF₀_fin : F₀.Finite :=
    (((OnePoint.isOpen_iff_of_mem hA₀_inf).mp hA₀_open).2).finite_of_discrete
  have hcov0 : ∀ p : BCKMPlank D, ∀ d : D,
      p.val.1 = (d : OnePoint D) → d ∉ F₀ → β₀ < p.val.2.val → p ∈ setStar U₀ (𝒰 0) :=
    fun p d hp₁ hd hp₂ ↦ by
      let qd : BCKMPlank D := ⟨((d : OnePoint D), ⟨β₀ + 1, Set.mem_Iic.mpr hβ₀1.le⟩), by simp⟩
      have hqd_U₀ : qd ∈ U₀ := by
        rw [← hU₀G₀]; exact Set.mem_ofPred_eq.mp (not_not.mp (mt Set.mem_ofPred_eq.mpr hd))
      have hγ_le : γ d ≤ β₀ := le_ciSup Ordinal.bddAbove_of_small d
      have hqd_Wd : qd ∈ Wd d := hWd_ray d qd rfl (hγ_le.trans_lt (lt_add_one β₀))
      exact subset_setStar_of_inter_nonempty (hWd_mem d) ⟨qd, hqd_Wd, hqd_U₀⟩
        (hWd_ray d p hp₁ (hγ_le.trans_lt hp₂))
  -- Stage 1: cover `{∞} × (α₁, lam)` via the interlacing lemma
  obtain ⟨α₁, hα₁, htail₁⟩ := exists_infty_tail_ptStar_bckmPlank (h𝒰 1)
  let p₁ : BCKMPlank D := ⟨(OnePoint.infty, ⟨α₁, Set.mem_Iic.mpr hα₁.le⟩),
    fun h ↦ hα₁.ne (congrArg (fun x ↦ x.2.val) h)⟩
  obtain ⟨U₁, hU₁_mem, hp₁U₁⟩ :=
    Set.mem_sUnion.mp ((mem_openCovers_iff.mp (h𝒰 1)).2.symm ▸ Set.mem_univ p₁)
  -- Stages k + 2: cover the Rothberger remainder
  let μ : Ordinal.{u} := max β₀ α₁
  have hμ : μ < lam := max_lt hβ₀ hα₁
  let embBot : OnePoint D × Set.Iic μ → BCKMPlank D := fun q ↦
    ⟨(q.1, ⟨q.2.val, Set.mem_Iic.mpr ((Set.mem_Iic.mp q.2.property).trans hμ.le)⟩),
      fun h ↦ ((Set.mem_Iic.mp q.2.property).trans_lt hμ).ne (congrArg (fun x ↦ x.2.val) h)⟩
  have hembBot_cont : Continuous embBot := isEmbedding_bckmVal.isInducing.continuous_iff.mpr
    (continuous_fst.prodMk (Continuous.subtype_mk (continuous_subtypeVal.comp continuous_snd) _))
  let embVert : D → Set.Iic lam → BCKMPlank D := fun d q ↦ ⟨((d : OnePoint D), q), by simp⟩
  have : Nonempty (BCKMPlank D) := ⟨p₀⟩
  have : _root_.Fact (IsRothbergerSpace (OnePoint D × Set.Iic μ)) :=
    ⟨isRothbergerSpace_onePoint_prod_Iic μ⟩
  have : _root_.Fact (IsRothbergerSpace (Set.Iic lam)) := ⟨isRothbergerSpace_Iic lam⟩
  have hrem : IsRothbergerSubset (Set.range embBot ∪ ⋃ d ∈ F₀, Set.range (embVert d)) :=
    (isRothbergerSubset_range_of_isRothbergerSpace hembBot_cont).union
      (IsRothbergerSubset.biUnion_finite hF₀_fin fun d _ ↦
        isRothbergerSubset_range_of_isRothbergerSpace
          (isEmbedding_bckmVal.isInducing.continuous_iff.mpr
            (continuous_const.prodMk continuous_id)))
  obtain ⟨W, hW_mem, hrem_cov⟩ := hrem (fun k ↦ 𝒰 (k + 2)) fun k ↦ h𝒰 (k + 2)
  let U : ℕ → Set (BCKMPlank D) | 0 => U₀ | 1 => U₁ | k + 2 => W k
  have hU_mem : ∀ n, U n ∈ 𝒰 n | 0 => hU₀_mem | 1 => hU₁_mem | k + 2 => hW_mem k
  refine ⟨U, hU_mem, mem_openCovers_iff.mpr ⟨?_, Set.eq_univ_iff_forall.mpr fun p ↦ ?_⟩⟩
  · rintro _ ⟨n, rfl⟩; exact isOpen_setStar (mem_openCovers_iff.mp (h𝒰 n)).1
  · rcases le_or_gt p.val.2.val μ with hle | hgt
    · have hp_rem : p ∈ Set.range embBot ∪ ⋃ d ∈ F₀, Set.range (embVert d) :=
        Or.inl ⟨(p.val.1, ⟨p.val.2.val, Set.mem_Iic.mpr hle⟩), Subtype.ext (Prod.ext rfl rfl)⟩
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hrem_cov hp_rem)
      exact Set.mem_sUnion.mpr ⟨setStar (U (k + 2)) (𝒰 (k + 2)), ⟨k + 2, rfl⟩,
        subset_setStar_of_mem (hW_mem k) ⟨p, hk⟩ hk⟩
    · have hβ₀_lt : β₀ < p.val.2.val := (le_max_left β₀ α₁).trans_lt hgt
      have hα₁_lt : α₁ < p.val.2.val := (le_max_right β₀ α₁).trans_lt hgt
      by_cases hinf : p.val.1 = OnePoint.infty
      · have hp_lt : p.val.2.val < lam := lt_of_le_of_ne (Set.mem_Iic.mp p.val.2.property) fun heq ↦
          p.property (Prod.ext hinf (Subtype.ext heq))
        have hp_eq : p = ⟨(OnePoint.infty, ⟨p.val.2.val, Set.mem_Iic.mpr hp_lt.le⟩),
            fun h ↦ hp_lt.ne (congrArg (fun x ↦ x.2.val) h)⟩ := Subtype.ext (Prod.ext hinf rfl)
        exact Set.mem_sUnion.mpr ⟨setStar (U 1) (𝒰 1), ⟨1, rfl⟩,
          ptStar_subset_setStar_of_mem hp₁U₁ (hp_eq ▸ htail₁ p.val.2.val hp_lt hα₁_lt)⟩
      · obtain ⟨d, hd⟩ := OnePoint.ne_infty_iff_exists.mp hinf
        by_cases hdF : d ∈ F₀
        · have hp_rem : p ∈ Set.range embBot ∪ ⋃ d' ∈ F₀, Set.range (embVert d') :=
            Or.inr (Set.mem_biUnion hdF ⟨p.val.2, Subtype.ext (Prod.ext hd rfl)⟩)
          obtain ⟨k, hk⟩ := Set.mem_iUnion.mp (hrem_cov hp_rem)
          exact Set.mem_sUnion.mpr ⟨setStar (U (k + 2)) (𝒰 (k + 2)), ⟨k + 2, rfl⟩,
            subset_setStar_of_mem (hW_mem k) ⟨p, hk⟩ hk⟩
        · exact Set.mem_sUnion.mpr
            ⟨setStar (U 0) (𝒰 0), ⟨0, rfl⟩, hcov0 p d hd.symm hdF hβ₀_lt⟩

/-- Over any uncountable discrete space $D$, the plank `BCKMPlank D` is a star-Menger space. -/
theorem isStarMengerSpace_bckmPlank {D : Type u} [TopologicalSpace D]
    [DiscreteTopology D] [Uncountable D] : IsStarMengerSpace (BCKMPlank D) :=
  isStarRothbergerSpace_bckmPlank.isStarMengerSpace

/-- In every universe $u$, there exists a Tychonoff ($T_{3.5}$) space $X : \mathrm{Type}\ u$ that
is star-Rothberger (and hence star-Menger) yet neither strongly star-Menger nor strongly
star-Rothberger. -/
theorem exists_t35Space_isStarRothbergerSpace_not_isStronglyStarMengerSpace :
    ∃ (X : Type u) (_ : TopologicalSpace X),
      T35Space X ∧ IsStarRothbergerSpace X ∧ IsStarMengerSpace X ∧
        ¬ IsStronglyStarMengerSpace X ∧ ¬ IsStronglyStarRothbergerSpace X := by
  let D₀ : Type u := (Cardinal.aleph.{u} 1).out
  let _ : TopologicalSpace D₀ := ⊥
  have : DiscreteTopology D₀ := ⟨rfl⟩
  have : Uncountable D₀ := Cardinal.aleph0_lt_mk_iff.mp <| by
    rw [Cardinal.mk_out, ← Cardinal.aleph_zero]; exact Cardinal.aleph_lt_aleph.mpr zero_lt_one
  have : Small.{u} (BCKMPlank D₀) :=
    inferInstanceAs (Small.{u}
      {p : OnePoint D₀ × Set.Iic (Order.succ (Cardinal.mk D₀)).ord //
        p ≠ (OnePoint.infty, ⟨(Order.succ (Cardinal.mk D₀)).ord, Set.self_mem_Iic⟩)})
  let X : Type u := Shrink.{u} (BCKMPlank D₀)
  let topX : TopologicalSpace X :=
    TopologicalSpace.induced (equivShrink.{u} (BCKMPlank D₀)).symm inferInstance
  let e : X ≃ₜ BCKMPlank D₀ :=
    (equivShrink.{u} (BCKMPlank D₀)).symm.toHomeomorphOfIsInducing ⟨rfl⟩
  exact ⟨X, topX, e.isEmbedding.t35Space,
    (isStarRothbergerSpace_iff_of_homeomorph e).mpr isStarRothbergerSpace_bckmPlank,
    (isStarMengerSpace_iff_of_homeomorph e).mpr isStarMengerSpace_bckmPlank,
    mt (isStronglyStarMengerSpace_iff_of_homeomorph e).mp not_isStronglyStarMengerSpace_bckmPlank,
    mt (isStronglyStarRothbergerSpace_iff_of_homeomorph e).mp
      not_isStronglyStarRothbergerSpace_bckmPlank⟩

end BCKMPlank

end Topology
