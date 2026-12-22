module

public import PaperLib.SetTheory.BanachBiorthogonalConsistency.ForcingPoset
public import PaperLib.SetTheory.BanachBiorthogonalConsistency.StoneIrredundance
public import PaperLib.Topology.Cardinal.Defs

import PaperLib.SetTheory.Cardinal.ClubFilter
import PaperLib.SetTheory.Cardinal.ContinuumInvariants
import PaperLib.SetTheory.Cardinal.ExhaustionColoring
import PaperLib.SetTheory.Cardinal.IdealSaturation
import PaperLib.SetTheory.Cardinal.IndependentFamily
import PaperLib.SetTheory.Cardinal.IndependentMatrix
import PaperLib.SetTheory.Cardinal.PartitionCalculus
import PaperLib.SetTheory.Cardinal.StationarySplitting
import PaperLib.SetTheory.Cardinal.UlamMatrix
import PaperLib.SetTheory.Cardinal.WeakPower
import TauCeti.SetTheory.Cardinal.AlephOne
import TauCeti.SetTheory.Cardinal.Finite

/-!
# Todorcevic's `MA(ℵ₁)` Boolean Irredundance Dichotomy, Free Sequences, and Malykhin–Arhangel'skii

This module proves Todorcevic's `MA(ℵ₁)` theorem that every uncountable Boolean algebra admits an
`ω₁`-indexed irredundant family, via the countable-tightness / free-sequence dichotomy:

1. **Countable-ordinal helpers and half-irredundant `ω₁`-sequences**:
   for any uncountable Boolean algebra `B : Type u`, transfinite recursion along
   `Ω₁ = (Ordinal.omega 1 : Ordinal.{u}).ToType` combined with ultrafilter separation over generated
   Boolean subalgebras produces `b : Ω₁ → B` and `x, y : Ω₁ → StoneSpectrum B` with
   `b α ∈ x α`, `b α ∉ y α`, and `b β ∈ x α ↔ b β ∈ y α` for all `β < α`.
2. **Free sequences, Malykhin's product theorem, and Arhangel'skii's equivalence**:
   we define `TopologicalSpace.IsFreeSequence`, show that a compact space admitting an
   `ω₁`-free sequence fails `TopologicalSpace.IsCountablyTight`, prove Malykhin's theorem that
   countable tightness is preserved under finite products of compact Hausdorff spaces, prove
   Arhangel'skii's theorem that failure of countable tightness in a compact Hausdorff space yields
   an `ω₁`-free sequence, and convert any `ω₁`-free sequence in `StoneSpectrum B` into an
   `ω₁`-irredundant family in `B` by compact clopen separation.
3. **Forcing poset dichotomy (`ccc` vs. non-`ccc`)**:
   defining the reverse-inclusion forcing poset `P` of finite subsets of `Ω₁` on which `(x α, y α)`
   agrees on `b β` for `α < β`, either `P` is `ccc`—in which case `MA(ℵ₁)` below a suitable
   condition yields a cofinal generic subset of `Ω₁` supporting an irredundant family—or `P` has an
   uncountable antichain, from which Shanin's `Δ`-system lemma produces an `ω₁`-free sequence in a
   finite power `(StoneSpectrum B × StoneSpectrum B)^n`, whence Malykhin and Arhangel'skii produce
   an `ω₁`-free sequence in `StoneSpectrum B` and thus an `ω₁`-irredundant family in `B`.

## Main declarations

- `TopologicalSpace.IsFreeSequence`, `TopologicalSpace.isFreeSequence_def`,
  `TopologicalSpace.isFreeSequence_iff`
- `TopologicalSpace.IsFreeSequence.not_isCountablyTight`
- `TopologicalSpace.IsCountablyTight.prod`, `TopologicalSpace.IsCountablyTight.pi_fin`
- `TopologicalSpace.exists_omega_one_isFreeSequence_of_not_isCountablyTight`
- `StoneSpectrum.exists_omega_one_isIrredundant_of_isFreeSequence`
- `BooleanAlgebra.exists_omega_one_isIrredundant_or_isFreeSequence_pi_of_ma_aleph_one`
-/

@[expose] public section

open Cardinal Filter Set Topology

universe u

/-! ### 1. Countable-Ordinal Helpers and Half-Irredundant Sequences -/

section OmegaOneHelpers

private abbrev OmegaOne : Type u :=
  (Ordinal.omega 1 : Ordinal.{u}).ToType

private lemma mk_omegaOne : Cardinal.mk OmegaOne.{u} = Cardinal.aleph 1 := by
  simp [OmegaOne]

private lemma countable_Iio_omegaOne (α : OmegaOne.{u}) :
    (Set.Iio α).Countable := by
  let αo := Ordinal.ToType.toOrd α
  have : Countable (Set.Iio αo.val) :=
      (Cardinal.countable_Iio_of_lt_omega_one αo.property).to_subtype
  have hinj : Function.Injective (fun p : Set.Iio α ↦
      (⟨(Ordinal.ToType.toOrd p.val).val, Ordinal.ToType.mk.symm.lt_iff_lt.mpr p.property⟩ :
        Set.Iio αo.val)) := by
    intro p q hpq
    have hval : (Ordinal.ToType.toOrd p.val).val = (Ordinal.ToType.toOrd q.val).val :=
      congrArg (Subtype.val : Set.Iio αo.val → _) hpq
    exact Subtype.ext (Ordinal.ToType.mk.symm.injective (Subtype.ext hval))
  exact Set.countable_coe_iff.mp hinj.countable

private lemma exists_gt_of_countable_omegaOne {S : Set OmegaOne.{u}} (hS : S.Countable) :
    ∃ δ : OmegaOne.{u}, ∀ α ∈ S, α < δ := by
  obtain ⟨β, hβ_lt, hβ_gt⟩ :=
    hS.exists_lt_omega_one_forall_lt (r := fun α : OmegaOne.{u} ↦ (Ordinal.ToType.toOrd α).val)
      fun α _ ↦ (Ordinal.ToType.toOrd α).property
  refine ⟨Ordinal.ToType.mk ⟨β, hβ_lt⟩, fun α hα ↦ ?_⟩
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (hβ_gt α hα)

private noncomputable def omegaOneSucc (α : OmegaOne.{u}) : OmegaOne.{u} :=
  Ordinal.ToType.mk
    ⟨Order.succ (Ordinal.ToType.toOrd α).val,
      (Cardinal.isSuccLimit_omega 1).succ_lt (Ordinal.ToType.toOrd α).property⟩

private lemma lt_omegaOneSucc (α : OmegaOne.{u}) : α < omegaOneSucc α := by
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, omegaOneSucc, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.mpr (Order.lt_succ (Ordinal.ToType.toOrd α).val)

private lemma lt_omegaOneSucc_iff {α β : OmegaOne.{u}} : β < omegaOneSucc α ↔ β ≤ α := by
  rw [← Ordinal.ToType.mk.symm.lt_iff_lt, ← Ordinal.ToType.mk.symm.le_iff_le,
    omegaOneSucc, OrderIso.symm_apply_apply]
  exact Subtype.mk_lt_mk.trans (Order.lt_succ_iff.trans Subtype.mk_le_mk.symm)

private lemma omegaOneSucc_le_iff {α β : OmegaOne.{u}} : omegaOneSucc α ≤ β ↔ α < β := by
  rw [← not_lt, lt_omegaOneSucc_iff, not_le]

private lemma countable_Iic_omegaOne (α : OmegaOne.{u}) : (Set.Iic α).Countable := by
  have hsub : Set.Iic α ⊆ Set.Iio (omegaOneSucc α) := fun _ h ↦ lt_omegaOneSucc_iff.mpr h
  exact (countable_Iio_omegaOne (omegaOneSucc α)).mono hsub

private lemma nonempty_omegaOne : Nonempty OmegaOne.{u} :=
  ⟨Ordinal.ToType.mk ⟨0, Ordinal.omega_pos 1⟩⟩

private lemma countable_booleanSubalgebra_closure {B : Type*} [BooleanAlgebra B] {S : Set B}
    (hS : S.Countable) : (BooleanSubalgebra.closure S : Set B).Countable := by
  let F : ℕ → Set B := Nat.rec (insert (⊥ : B) S) fun _ prev ↦
    prev ∪ (compl '' prev) ∪ ((fun p : B × B ↦ p.1 ⊔ p.2) '' (prev ×ˢ prev))
  have hF_cnt : ∀ n : ℕ, (F n).Countable := fun n ↦ by
    induction n with
    | zero => exact hS.insert ⊥
    | succ n ih =>
      exact (ih.union (ih.image compl)).union ((ih.prod ih).image _)
  have hF_step : ∀ n : ℕ, F n ⊆ F (n + 1) := fun n x hx ↦ Or.inl (Or.inl hx)
  have hF_mono : Monotone F := monotone_nat_of_le_succ hF_step
  have hsub : (BooleanSubalgebra.closure S : Set B) ⊆ ⋃ n : ℕ, F n := by
    intro x hx
    induction hx using BooleanSubalgebra.closure_bot_sup_induction with
    | mem y hy => exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert_of_mem _ hy⟩
    | bot => exact Set.mem_iUnion.mpr ⟨0, Set.mem_insert _ _⟩
    | sup y _ z _ ihy ihz =>
      obtain ⟨m, hm⟩ := Set.mem_iUnion.mp ihy
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ihz
      refine Set.mem_iUnion.mpr ⟨max m n + 1, Or.inr ?_⟩
      exact ⟨(y, z), ⟨hF_mono (le_max_left m n) hm, hF_mono (le_max_right m n) hn⟩, rfl⟩
    | compl y _ ihy =>
      obtain ⟨n, hn⟩ := Set.mem_iUnion.mp ihy
      exact Set.mem_iUnion.mpr ⟨n + 1, Or.inl (Or.inr ⟨y, hn, rfl⟩)⟩
  exact (Set.countable_iUnion hF_cnt).mono hsub

private lemma isIrredundant_of_separating_stoneSpectrum {B : Type*} [BooleanAlgebra B]
    {ι : Type*} {a : ι → B} {x y : ι → StoneSpectrum B}
    (hdiag : ∀ i, a i ∈ x i ∧ a i ∉ y i)
    (hoff : ∀ i j, j ≠ i → (a j ∈ x i ↔ a j ∈ y i)) :
    BooleanAlgebra.IsIrredundant a := by
  rw [BooleanAlgebra.isIrredundant_iff]
  intro i hai
  let T : BooleanSubalgebra B :=
    { carrier := {c : B | c ∈ x i ↔ c ∈ y i}
      supClosed' := fun {c} hc {d} hd ↦ by
        change c ∈ x i ↔ c ∈ y i at hc
        change d ∈ x i ↔ d ∈ y i at hd
        change c ⊔ d ∈ x i ↔ c ⊔ d ∈ y i
        simp [hc, hd]
      infClosed' := fun {c} hc {d} hd ↦ by
        change c ∈ x i ↔ c ∈ y i at hc
        change d ∈ x i ↔ d ∈ y i at hd
        change c ⊓ d ∈ x i ↔ c ⊓ d ∈ y i
        simp [hc, hd]
      bot_mem' := by change (⊥ : B) ∈ x i ↔ (⊥ : B) ∈ y i; simp
      compl_mem' := fun {c} hc ↦ by
        change c ∈ x i ↔ c ∈ y i at hc
        change cᶜ ∈ x i ↔ cᶜ ∈ y i
        simp [hc] }
  have hle : BooleanSubalgebra.closure {b : B | ∃ j : ι, j ≠ i ∧ a j = b} ≤ T := by
    rw [BooleanSubalgebra.closure_le]
    rintro b ⟨j, hji, rfl⟩
    exact hoff i j hji
  have hmem : a i ∈ T := hle hai
  exact (hdiag i).2 (hmem.mp (hdiag i).1)

private lemma exists_halfIrredundant_omegaOne (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    ∃ (b : OmegaOne.{u} → B) (x y : OmegaOne.{u} → StoneSpectrum B),
      (∀ α, b α ∈ x α ∧ b α ∉ y α) ∧
        ∀ α β, β < α → (b β ∈ x α ↔ b β ∈ y α) := by
  have hstep_ex : ∀ (S : Set B), S.Countable →
      ∃ p : B × StoneSpectrum B × StoneSpectrum B,
        (∀ s ∈ S, s ∈ p.2.1 ↔ s ∈ p.2.2) ∧ p.1 ∈ p.2.1 ∧ p.1 ∉ p.2.2 := by
    intro S hS
    have hcl_cnt : (BooleanSubalgebra.closure S : Set B).Countable :=
      countable_booleanSubalgebra_closure hS
    have hne : (BooleanSubalgebra.closure S : Set B) ≠ Set.univ := fun huniv ↦ by
      have hcntB : Countable B := by
        rw [← Set.countable_univ_iff, ← huniv]
        exact hcl_cnt
      exact not_countable_iff.mpr ‹Uncountable B› hcntB
    obtain ⟨c, hc⟩ := Set.nonempty_compl.mpr hne
    obtain ⟨u, v, hagree, hcu, hcv⟩ :=
      StoneSpectrum.exists_separating_of_notMem_booleanSubalgebra_closure hc
    exact ⟨(c, u, v), hagree, hcu, hcv⟩
  have hS_cnt : ∀ (α : OmegaOne.{u})
      (ih : ∀ β : OmegaOne.{u}, β < α → B × StoneSpectrum B × StoneSpectrum B),
      (Set.range fun p : {β : OmegaOne.{u} // β < α} ↦ (ih p.val p.property).1).Countable := by
    intro α ih
    have : Countable {β : OmegaOne.{u} // β < α} := (countable_Iio_omegaOne α).to_subtype
    exact Set.countable_range _
  let step : ∀ (α : OmegaOne.{u}),
      (∀ β : OmegaOne.{u}, β < α → B × StoneSpectrum B × StoneSpectrum B) →
        B × StoneSpectrum B × StoneSpectrum B :=
    fun α ih ↦ (hstep_ex _ (hS_cnt α ih)).choose
  let triple : OmegaOne.{u} → B × StoneSpectrum B × StoneSpectrum B :=
    WellFounded.fix wellFounded_lt step
  have htriple : ∀ α : OmegaOne.{u},
      (∀ β : OmegaOne.{u}, β < α →
        ((triple β).1 ∈ (triple α).2.1 ↔ (triple β).1 ∈ (triple α).2.2)) ∧
      (triple α).1 ∈ (triple α).2.1 ∧ (triple α).1 ∉ (triple α).2.2 := by
    intro α
    have hfix : triple α = step α (fun β _ ↦ triple β) :=
      WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hstep_ex _ (hS_cnt α (fun β _ ↦ triple β))).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    exact ⟨fun β hβ ↦ hspec.1 (triple β).1 ⟨⟨β, hβ⟩, rfl⟩, hspec.2.1, hspec.2.2⟩
  exact ⟨fun α ↦ (triple α).1, fun α ↦ (triple α).2.1, fun α ↦ (triple α).2.2,
    fun α ↦ ⟨(htriple α).2.1, (htriple α).2.2⟩, fun α β hβα ↦ (htriple α).1 β hβα⟩

end OmegaOneHelpers

/-! ### 2. Free Sequences, Malykhin's Product Theorem, and Arhangel'skii's Equivalence -/

namespace TopologicalSpace

section FreeSequence

/-- An indexed family `w : ι → X` in a topological space `X` along a preorder `ι` is a **free
sequence** if every initial segment `w '' Set.Iio η` has closure disjoint from the closure of the
corresponding tail `w '' Set.Ici η`. -/
def IsFreeSequence {X : Type*} [TopologicalSpace X] {ι : Type*} [Preorder ι] (w : ι → X) : Prop :=
  ∀ η : ι, Disjoint (closure (w '' Set.Iio η)) (closure (w '' Set.Ici η))

/-- Definitional unfolding of `TopologicalSpace.IsFreeSequence`. -/
theorem isFreeSequence_def {X : Type*} [TopologicalSpace X] {ι : Type*} [Preorder ι]
    (w : ι → X) :
    IsFreeSequence w =
      ∀ η : ι, Disjoint (closure (w '' Set.Iio η)) (closure (w '' Set.Ici η)) := rfl

/-- Characterization of `TopologicalSpace.IsFreeSequence`. -/
@[simp, grind =]
theorem isFreeSequence_iff {X : Type*} [TopologicalSpace X] {ι : Type*} [Preorder ι]
    {w : ι → X} :
    IsFreeSequence w ↔
      ∀ η : ι, Disjoint (closure (w '' Set.Iio η)) (closure (w '' Set.Ici η)) := Iff.rfl

/-- **Arhangel'skii forward direction**: no compact space with countable tightness admits an
`ω₁`-indexed free sequence. -/
theorem IsFreeSequence.not_isCountablyTight {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {w : (Ordinal.omega 1 : Ordinal.{u}).ToType → X} (hw : IsFreeSequence w) :
    ¬ IsCountablyTight X := by
  intro hct
  have : Nonempty OmegaOne.{u} := nonempty_omegaOne
  let F : OmegaOne.{u} → Set X := fun η ↦ closure (w '' Set.Ici η)
  have hdir : Directed (· ⊇ ·) F := fun η₁ η₂ ↦
    ⟨max η₁ η₂,
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_left η₁ η₂))),
      closure_mono (Set.image_mono (Set.Ici_subset_Ici.mpr (le_max_right η₁ η₂)))⟩
  have hne : ∀ η, (F η).Nonempty := fun η ↦
    ⟨w η, subset_closure ⟨η, Set.self_mem_Ici, rfl⟩⟩
  have hcomp : ∀ η, IsCompact (F η) := fun η ↦ isClosed_closure.isCompact
  have hcl : ∀ η, IsClosed (F η) := fun _ ↦ isClosed_closure
  obtain ⟨x₀, hx₀⟩ :=
    IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed F hdir hne hcomp hcl
  have hx₀_all : ∀ η : OmegaOne.{u}, x₀ ∈ closure (w '' Set.Ici η) :=
    Set.mem_iInter.mp hx₀
  obtain ⟨η₀⟩ := nonempty_omegaOne.{u}
  have hx₀_range : x₀ ∈ closure (Set.range w) :=
    closure_mono (Set.image_subset_range w (Set.Ici η₀)) (hx₀_all η₀)
  obtain ⟨C, hC_sub, hC_cnt, hx₀_C⟩ := hct.exists_countable_subset_closure hx₀_range
  choose idx hidx using fun c : C ↦ hC_sub c.property
  have : Countable C := hC_cnt.to_subtype
  obtain ⟨η, hη⟩ := exists_gt_of_countable_omegaOne (Set.countable_range idx)
  have hC_Iio : C ⊆ w '' Set.Iio η := fun c hc ↦
    ⟨idx ⟨c, hc⟩, hη (idx ⟨c, hc⟩) ⟨⟨c, hc⟩, rfl⟩, hidx ⟨c, hc⟩⟩
  exact Set.disjoint_left.mp (hw η) (closure_mono hC_Iio hx₀_C) (hx₀_all η)

/-- **Malykhin's Product Theorem**: the product `X × Y` of two compact Hausdorff spaces with
countable tightness has countable tightness. -/
theorem IsCountablyTight.prod {X Y : Type*} [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hX : IsCountablyTight X) (hY : IsCountablyTight Y) :
    IsCountablyTight (X × Y) := by
  rw [isCountablyTight_iff]
  intro A p hp
  rcases p with ⟨x, y⟩
  let S : Set Y := {z : Y | ∃ C : Set (X × Y), C ⊆ A ∧ C.Countable ∧ (x, z) ∈ closure C}
  have hyS : y ∈ closure S := by
    by_contra hy_notMem
    have hopen_compl : (closure S)ᶜ ∈ 𝓝 y := isClosed_closure.isOpen_compl.mem_nhds hy_notMem
    obtain ⟨F, ⟨hF_mem, hF_closed⟩, hF_sub⟩ := (closed_nhds_basis y).mem_iff.mp hopen_compl
    obtain ⟨V, hVF, hV_open, hyV⟩ := mem_nhds_iff.mp hF_mem
    have hclV_disj : Disjoint (closure V) S := by
      refine Set.disjoint_left.mpr fun z hzV hzS ↦ ?_
      have hzF : z ∈ F := closure_minimal hVF hF_closed hzV
      exact hF_sub hzF (subset_closure hzS)
    let A' : Set (X × Y) := A ∩ (Set.univ ×ˢ V)
    have hxy_A' : (x, y) ∈ closure A' := by
      rw [mem_closure_iff]
      intro W hW_open hxyW
      have hW'_open : IsOpen (W ∩ (Set.univ ×ˢ V)) :=
        hW_open.inter (isOpen_univ.prod hV_open)
      obtain ⟨q, hqW', hqA⟩ := (mem_closure_iff.mp hp) _ hW'_open ⟨hxyW, trivial, hyV⟩
      exact ⟨q, hqW'.1, hqA, hqW'.2⟩
    have hx_fst : x ∈ closure (Prod.fst '' A') :=
      image_closure_subset_closure_image continuous_fst ⟨(x, y), hxy_A', rfl⟩
    obtain ⟨B, hB_sub, hB_cnt, hxB⟩ := hX.exists_countable_subset_closure hx_fst
    have hex_y : ∀ u : B, ∃ v : Y, (u.val, v) ∈ A' := fun u ↦ by
      obtain ⟨⟨u', v⟩, huvA', hEq⟩ := hB_sub u.property
      exact ⟨v, (show u' = u.val from hEq) ▸ huvA'⟩
    choose g hg using hex_y
    let C : Set (X × Y) := Set.range fun u : B ↦ (u.val, g u)
    have : Countable B := hB_cnt.to_subtype
    have hC_cnt : C.Countable := Set.countable_range _
    have hC_sub_A' : C ⊆ A' := Set.range_subset_iff.mpr hg
    have hC_sub_A : C ⊆ A := hC_sub_A'.trans Set.inter_subset_left
    have hclC_sub : closure C ⊆ Set.univ ×ˢ closure V := by
      refine closure_minimal (hC_sub_A'.trans (Set.inter_subset_right.trans ?_))
        (isClosed_univ.prod isClosed_closure)
      exact Set.prod_mono Subset.rfl subset_closure
    have hfst_clC_closed : IsClosed (Prod.fst '' closure C) :=
      (isClosed_closure.isCompact.image continuous_fst).isClosed
    have hB_sub_fst : B ⊆ Prod.fst '' closure C := fun u hu ↦
      ⟨(u, g ⟨u, hu⟩), subset_closure ⟨⟨u, hu⟩, rfl⟩, rfl⟩
    obtain ⟨⟨x', z⟩, hxz_clC, hx'⟩ := closure_minimal hB_sub_fst hfst_clC_closed hxB
    dsimp only at hx'
    subst hx'
    exact Set.disjoint_left.mp hclV_disj (hclC_sub hxz_clC).2 ⟨C, hC_sub_A, hC_cnt, hxz_clC⟩
  obtain ⟨T, hT_sub, hT_cnt, hyT⟩ := hY.exists_countable_subset_closure hyS
  choose C hCA hCcnt hxC using fun z : T ↦ hT_sub z.property
  have : Countable T := hT_cnt.to_subtype
  let Ctot : Set (X × Y) := ⋃ z : T, C z
  refine ⟨Ctot, Set.iUnion_subset hCA, Set.countable_iUnion hCcnt, ?_⟩
  have hprod_sub : ({x} : Set X) ×ˢ T ⊆ closure Ctot := by
    rintro ⟨u, v⟩ ⟨rfl, hvT⟩
    exact closure_mono (Set.subset_iUnion C ⟨v, hvT⟩) (hxC ⟨v, hvT⟩)
  have hmem_prod : (x, y) ∈ closure (({x} : Set X) ×ˢ T) := by
    rw [closure_prod_eq]
    exact ⟨subset_closure rfl, hyT⟩
  exact closure_minimal hprod_sub isClosed_closure hmem_prod

/-- Finite powers `Fin n → Y` of a compact Hausdorff space `Y` with countable tightness have
countable tightness. -/
theorem IsCountablyTight.pi_fin {Y : Type*} [TopologicalSpace Y] [CompactSpace Y] [T2Space Y]
    (hY : IsCountablyTight Y) (n : ℕ) : IsCountablyTight (Fin n → Y) := by
  induction n with
  | zero =>
    rw [isCountablyTight_iff]
    intro A f hf
    exact ⟨A, Subset.rfl, Set.to_countable A, hf⟩
  | succ n ih =>
    let e : (Fin (n + 1) → Y) ≃ₜ Y × (Fin n → Y) :=
      { toEquiv := Fin.consEquiv (fun _ : Fin (n + 1) ↦ Y) |>.symm
        continuous_toFun := (continuous_apply 0).prodMk
          (continuous_pi fun i ↦ continuous_apply i.succ)
        continuous_invFun := continuous_pi fun i ↦ by
          refine Fin.cases ?_ ?_ i
          · exact continuous_fst
          · intro j; exact (continuous_apply j).comp continuous_snd }
    exact e.isCountablyTight_iff.mpr (hY.prod ih)

private lemma exists_mem_iInter_closure_of_not_isCountablyTight {K : Type*} [TopologicalSpace K]
    [CompactSpace K] {A : Set K} {x : K} (hxA : x ∈ closure A)
    (U : ℕ → Set K) (hU : ∀ n, IsOpen (U n) ∧ x ∈ U n) :
    ∃ z : K, (∃ C : Set K, C ⊆ A ∧ C.Countable ∧ z ∈ closure C) ∧
      ∀ n : ℕ, z ∈ closure (U n) := by
  let W : ℕ → Set K := fun n ↦ ⋂ k ∈ Finset.Iic n, U k
  have hW_open : ∀ n, IsOpen (W n) := fun n ↦
    isOpen_biInter_finset fun k _ ↦ (hU k).1
  have hW_mem : ∀ n, x ∈ W n := fun n ↦ Set.mem_iInter₂.mpr fun k _ ↦ (hU k).2
  have hex_a : ∀ n : ℕ, ∃ a : K, a ∈ A ∧ a ∈ W n := fun n ↦ by
    obtain ⟨a, haW, haA⟩ := (mem_closure_iff.mp hxA) (W n) (hW_open n) (hW_mem n)
    exact ⟨a, haA, haW⟩
  choose a haA haW using hex_a
  obtain ⟨z, hz⟩ := exists_clusterPt_of_compactSpace (Filter.map a Filter.atTop)
  have hz_mem : ∀ {S : Set K}, S ∈ Filter.map a Filter.atTop → z ∈ closure S := fun hS ↦
    mem_closure_iff_clusterPt.mpr (hz.mono (Filter.le_principal_iff.mpr hS))
  refine ⟨z, ⟨Set.range a, Set.range_subset_iff.mpr haA, Set.countable_range a,
    hz_mem (Filter.mem_map.mpr (Filter.Eventually.of_forall fun n ↦ Set.mem_range_self n))⟩,
    fun n ↦ hz_mem ?_⟩
  refine Filter.mem_map.mpr (Filter.eventually_atTop.mpr ⟨n, fun m hm ↦ ?_⟩)
  exact Set.mem_iInter₂.mp (haW m) n (Finset.mem_Iic.mpr hm)

/-- **Arhangel'skii's Theorem**: every compact Hausdorff space failing countable tightness contains
an `ω₁`-indexed free sequence. -/
theorem exists_omega_one_isFreeSequence_of_not_isCountablyTight {K : Type*} [TopologicalSpace K]
    [CompactSpace K] [T2Space K] (hnot : ¬ IsCountablyTight K) :
    ∃ w : (Ordinal.omega 1 : Ordinal.{u}).ToType → K, IsFreeSequence w := by
  rw [isCountablyTight_iff] at hnot
  push Not at hnot
  obtain ⟨A, x, hxA, hx_no⟩ := hnot
  let B₀ : Set K := {z : K | ∃ C : Set K, C ⊆ A ∧ C.Countable ∧ z ∈ closure C}
  have hxB₀ : x ∉ B₀ := fun ⟨C, hCA, hCcnt, hxC⟩ ↦ hx_no C hCA hCcnt hxC
  have hB₀_cl : ∀ {S : Set K}, S ⊆ B₀ → S.Countable → closure S ⊆ B₀ := by
    intro S hSB₀ hScnt z hz
    choose C hCA hCcnt hsC using fun s : S ↦ hSB₀ s.property
    have : Countable S := hScnt.to_subtype
    refine ⟨⋃ s : S, C s, Set.iUnion_subset hCA, Set.countable_iUnion hCcnt, ?_⟩
    have hS_sub : S ⊆ closure (⋃ s : S, C s) := fun s hs ↦
      closure_mono (Set.subset_iUnion C ⟨s, hs⟩) (hsC ⟨s, hs⟩)
    exact closure_minimal hS_sub isClosed_closure hz
  let Data := {p : K × Set K // p.1 ∈ B₀ ∧ IsOpen p.2 ∧ x ∈ p.2}
  have hstep_ex : ∀ (α : OmegaOne.{u}) (ih : ∀ β : OmegaOne.{u}, β < α → Data),
      ∃ d : Data,
        Disjoint (closure d.val.2)
          (closure (Set.range fun p : {β : OmegaOne.{u} // β < α} ↦ (ih p.val p.property).val.1)) ∧
        d.val.1 ∈ closure d.val.2 ∧
        ∀ (β : OmegaOne.{u}) (hβ : β < α), d.val.1 ∈ closure (ih β hβ).val.2 := by
    intro α ih
    let Sα : Set K := Set.range fun p : {β : OmegaOne.{u} // β < α} ↦ (ih p.val p.property).val.1
    have : Countable {β : OmegaOne.{u} // β < α} := (countable_Iio_omegaOne α).to_subtype
    have hSα_cnt : Sα.Countable := Set.countable_range _
    have hSα_sub : Sα ⊆ B₀ := Set.range_subset_iff.mpr fun p ↦ (ih p.val p.property).property.1
    have hx_not_cl : x ∉ closure Sα := fun h ↦ hxB₀ (hB₀_cl hSα_sub hSα_cnt h)
    have hopen_compl : (closure Sα)ᶜ ∈ 𝓝 x := isClosed_closure.isOpen_compl.mem_nhds hx_not_cl
    obtain ⟨F, ⟨hF_mem, hF_closed⟩, hF_sub⟩ := (closed_nhds_basis x).mem_iff.mp hopen_compl
    obtain ⟨V, hVF, hV_open, hxV⟩ := mem_nhds_iff.mp hF_mem
    have hV_disj : Disjoint (closure V) (closure Sα) :=
      Set.disjoint_left.mpr fun z hzV hzS ↦ hF_sub (closure_minimal hVF hF_closed hzV) hzS
    let Iα := {δ : OmegaOne.{u} // δ ≤ α}
    have hIα_cnt : Countable Iα := (countable_Iic_omegaOne α).to_subtype
    have hIα_ne : Nonempty Iα := ⟨⟨α, le_rfl⟩⟩
    obtain ⟨enum, henum⟩ := exists_surjective_nat Iα
    let U : Iα → Set K := fun δ ↦ if h : δ.val < α then (ih δ.val h).val.2 else V
    have hU_open : ∀ δ : Iα, IsOpen (U δ) ∧ x ∈ U δ := fun δ ↦ by
      by_cases h : δ.val < α
      · simpa [U, h] using (ih δ.val h).property.2
      · simpa [U, h] using And.intro hV_open hxV
    obtain ⟨z, hzB₀, hz_cl⟩ :=
      exists_mem_iInter_closure_of_not_isCountablyTight hxA
        (fun n ↦ U (enum n)) (fun n ↦ hU_open (enum n))
    have hz_all : ∀ δ : Iα, z ∈ closure (U δ) := fun δ ↦ by
      obtain ⟨n, rfl⟩ := henum δ
      exact hz_cl n
    refine ⟨⟨(z, V), hzB₀, hV_open, hxV⟩, hV_disj, ?_, fun β hβ ↦ ?_⟩
    · simpa [U] using hz_all ⟨α, le_rfl⟩
    · simpa [U, hβ] using hz_all ⟨β, hβ.le⟩
  let step : ∀ (α : OmegaOne.{u}), (∀ β : OmegaOne.{u}, β < α → Data) → Data :=
    fun α ih ↦ (hstep_ex α ih).choose
  let seq : OmegaOne.{u} → Data := WellFounded.fix wellFounded_lt step
  have hseq : ∀ α : OmegaOne.{u},
      Disjoint (closure (seq α).val.2) (closure ((fun γ ↦ (seq γ).val.1) '' Set.Iio α)) ∧
      (seq α).val.1 ∈ closure (seq α).val.2 ∧
      ∀ β : OmegaOne.{u}, β < α → (seq α).val.1 ∈ closure (seq β).val.2 := by
    intro α
    have hfix : seq α = step α (fun β _ ↦ seq β) := WellFounded.fix_eq wellFounded_lt step α
    have hspec := (hstep_ex α (fun β _ ↦ seq β)).choose_spec
    dsimp only [step] at hfix
    rw [← hfix] at hspec
    have hrng : (Set.range fun p : {β : OmegaOne.{u} // β < α} ↦ (seq p.val).val.1) =
        (fun γ ↦ (seq γ).val.1) '' Set.Iio α := by
      ext y; simp
    rw [hrng] at hspec
    exact ⟨hspec.1, hspec.2.1, hspec.2.2⟩
  refine ⟨fun α ↦ (seq α).val.1, isFreeSequence_iff.mpr fun η ↦ ?_⟩
  have hIci_sub : (fun α ↦ (seq α).val.1) '' Set.Ici η ⊆ closure (seq η).val.2 := by
    rintro _ ⟨γ, hηγ, rfl⟩
    rcases eq_or_lt_of_le (Set.mem_Ici.mp hηγ) with rfl | hlt
    · exact (hseq η).2.1
    · exact (hseq γ).2.2 η hlt
  exact (hseq η).1.symm.mono_right (closure_minimal hIci_sub isClosed_closure)

end FreeSequence

end TopologicalSpace

/-! ### 3. Converting Free Sequences in `StoneSpectrum B` to Irredundant Families -/

namespace StoneSpectrum

private lemma exists_basicSet_sep_isClosed {B : Type*} [BooleanAlgebra B]
    {F G : Set (StoneSpectrum B)} (hF : IsClosed F) (hG : IsClosed G) (hdisj : Disjoint F G) :
    ∃ a : B, F ⊆ basicSet a ∧ Disjoint G (basicSet a) := by
  have hex : ∀ u : F, ∃ a : B, u.val ∈ basicSet a ∧ basicSet a ⊆ Gᶜ := fun u ↦ by
    have huGc : u.val ∈ Gᶜ := Set.disjoint_left.mp hdisj u.property
    obtain ⟨_, ⟨a, rfl⟩, hua, haGc⟩ :=
      isTopologicalBasis_range_basicSet.exists_subset_of_mem_open huGc hG.isOpen_compl
    exact ⟨a, hua, haGc⟩
  choose a ha_mem ha_sub using hex
  obtain ⟨t, ht⟩ := hF.isCompact.elim_finite_subcover (fun u : F ↦ basicSet (a u))
    (fun u ↦ isOpen_basicSet (a u))
    (fun u hu ↦ Set.mem_iUnion.mpr ⟨⟨u, hu⟩, ha_mem ⟨u, hu⟩⟩)
  refine ⟨t.sup a, ?_, ?_⟩
  · rw [basicSet_finsetSup]
    exact ht
  · rw [basicSet_finsetSup]
    exact Set.disjoint_right.mpr fun u hu huG ↦ by
      obtain ⟨v, _, huv⟩ := Set.mem_iUnion₂.mp hu
      exact ha_sub v huv huG

/-- Every `ω₁`-indexed free sequence in `StoneSpectrum B` induces an `ω₁`-indexed irredundant
family in `B`. -/
theorem exists_omega_one_isIrredundant_of_isFreeSequence {B : Type u} [BooleanAlgebra B]
    {w : (Ordinal.omega 1 : Ordinal.{u}).ToType → StoneSpectrum B}
    (hw : TopologicalSpace.IsFreeSequence w) :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, BooleanAlgebra.IsIrredundant a := by
  have hex : ∀ η : OmegaOne.{u}, ∃ a : B,
      (∀ γ : OmegaOne.{u}, γ < η → a ∈ w γ) ∧ (∀ γ : OmegaOne.{u}, η ≤ γ → a ∉ w γ) := by
    intro η
    obtain ⟨a, hF, hG⟩ := exists_basicSet_sep_isClosed isClosed_closure isClosed_closure (hw η)
    refine ⟨a, fun γ hγη ↦ hF (subset_closure ⟨γ, hγη, rfl⟩), fun γ hηγ ha ↦ ?_⟩
    exact Set.disjoint_left.mp hG (subset_closure ⟨γ, hηγ, rfl⟩) ha
  choose a ha_lt ha_ge using hex
  let c : OmegaOne.{u} → B := fun α ↦ a (omegaOneSucc α)
  have hc_irr : BooleanAlgebra.IsIrredundant c :=
    isIrredundant_of_separating_stoneSpectrum (x := w) (y := fun α ↦ w (omegaOneSucc α))
      (fun α ↦ ⟨ha_lt (omegaOneSucc α) α (lt_omegaOneSucc α),
        ha_ge (omegaOneSucc α) (omegaOneSucc α) le_rfl⟩)
      (fun α β hβα ↦ by
        rcases lt_or_gt_of_ne hβα with hlt | hgt
        · have h1 : c β ∉ w α := ha_ge (omegaOneSucc β) α (omegaOneSucc_le_iff.mpr hlt)
          have h2 : c β ∉ w (omegaOneSucc α) :=
            ha_ge (omegaOneSucc β) (omegaOneSucc α)
              ((omegaOneSucc_le_iff.mpr hlt).trans (lt_omegaOneSucc α).le)
          exact iff_of_false h1 h2
        · have h1 : c β ∈ w α := ha_lt (omegaOneSucc β) α (hgt.trans (lt_omegaOneSucc β))
          have h2 : c β ∈ w (omegaOneSucc α) :=
            ha_lt (omegaOneSucc β) (omegaOneSucc α)
              ((omegaOneSucc_le_iff.mpr hgt).trans_lt (lt_omegaOneSucc β))
          exact iff_of_true h1 h2)
  exact ⟨c ∘ Ordinal.ToType.mk, hc_irr.comp_injective Ordinal.ToType.mk.injective⟩

end StoneSpectrum

/-! ### 4. Todorcevic's Forcing Poset Dichotomy (`ccc` vs. Non-`ccc`) -/

section ForcingDichotomy

variable {B : Type u} [BooleanAlgebra B]

/-- Finite subsets of `Ω₁` on which `(x α, y α)` agrees on `b β` for all `α < β`, ordered by
reverse inclusion. -/
@[ext]
private structure HalfIrredPoset (b : OmegaOne.{u} → B)
    (x y : OmegaOne.{u} → StoneSpectrum B) : Type u where
  carrier : Set OmegaOne.{u}
  finite_carrier : carrier.Finite
  compat : ∀ α ∈ carrier, ∀ β ∈ carrier, α < β → (b β ∈ x α ↔ b β ∈ y α)

private instance instPartialOrderHalfIrredPoset {b : OmegaOne.{u} → B}
    {x y : OmegaOne.{u} → StoneSpectrum B} :
    PartialOrder (HalfIrredPoset b x y) where
  le q p := p.carrier ⊆ q.carrier
  le_refl _ := Subset.rfl
  le_trans _ _ _ h₁ h₂ := h₂.trans h₁
  le_antisymm _ _ h₁ h₂ := HalfIrredPoset.ext (Subset.antisymm h₂ h₁)

private def halfIrredSingleton {b : OmegaOne.{u} → B}
    {x y : OmegaOne.{u} → StoneSpectrum B} (γ : OmegaOne.{u}) : HalfIrredPoset b x y where
  carrier := {γ}
  finite_carrier := Set.finite_singleton γ
  compat α hα β hβ hlt := by
    rw [Set.mem_singleton_iff] at hα hβ
    subst hα; subst hβ
    exact False.elim (lt_irrefl _ hlt)

private lemma compatible_halfIrredPoset_iff {b : OmegaOne.{u} → B}
    {x y : OmegaOne.{u} → StoneSpectrum B} {p q : HalfIrredPoset b x y} :
    Order.Compatible p q ↔
      ∀ α ∈ p.carrier, ∀ β ∈ q.carrier,
        (α < β → (b β ∈ x α ↔ b β ∈ y α)) ∧ (β < α → (b α ∈ x β ↔ b α ∈ y β)) := by
  rw [Order.compatible_iff]
  constructor
  · rintro ⟨r, hrp, hrq⟩ α hα β hβ
    exact ⟨fun hlt ↦ r.compat α (hrp hα) β (hrq hβ) hlt,
      fun hlt ↦ r.compat β (hrq hβ) α (hrp hα) hlt⟩
  · intro h
    refine ⟨⟨p.carrier ∪ q.carrier, p.finite_carrier.union q.finite_carrier, ?_⟩,
      Set.subset_union_left, Set.subset_union_right⟩
    rintro α (hα | hα) β (hβ | hβ) hlt
    · exact p.compat α hα β hβ hlt
    · exact (h α hα β hβ).1 hlt
    · exact (h β hβ α hα).2 hlt
    · exact q.compat α hα β hβ hlt

private lemma exists_irredundant_of_uncountable_compat {b : OmegaOne.{u} → B}
    {x y : OmegaOne.{u} → StoneSpectrum B}
    (hdiag : ∀ α, b α ∈ x α ∧ b α ∉ y α)
    (hlow : ∀ α β, β < α → (b β ∈ x α ↔ b β ∈ y α))
    {I : Set OmegaOne.{u}} (hI_unc : ¬ I.Countable)
    (hI_compat : ∀ α ∈ I, ∀ β ∈ I, α < β → (b β ∈ x α ↔ b β ∈ y α)) :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, BooleanAlgebra.IsIrredundant a := by
  have hirr_I : BooleanAlgebra.IsIrredundant (fun i : I ↦ b i.val) :=
    isIrredundant_of_separating_stoneSpectrum (x := fun i : I ↦ x i.val) (y := fun i : I ↦ y i.val)
      (fun i ↦ hdiag i.val)
      (fun i j hji ↦ by
        rcases lt_or_gt_of_ne (Subtype.coe_ne_coe.mpr hji) with hlt | hgt
        · exact hlow i.val j.val hlt
        · exact hI_compat i.val i.property j.val j.property hgt)
  have hle : Cardinal.mk OmegaOne.{u} ≤ Cardinal.mk I := by
    rw [mk_omegaOne, Cardinal.aleph_one_le_iff]
    exact lt_of_not_ge fun hcnt ↦ hI_unc (Cardinal.le_aleph0_iff_set_countable.mp hcnt)
  obtain ⟨e⟩ := (Cardinal.le_def _ _).mp hle
  exact ⟨(fun i : I ↦ b i.val) ∘ (e ∘ Ordinal.ToType.mk),
    hirr_I.comp_injective (e.injective.comp Ordinal.ToType.mk.injective)⟩

private lemma exists_irredundant_of_ccc
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    {b : OmegaOne.{u} → B} {x y : OmegaOne.{u} → StoneSpectrum B}
    (hdiag : ∀ α, b α ∈ x α ∧ b α ∉ y α)
    (hlow : ∀ α β, β < α → (b β ∈ x α ↔ b β ∈ y α))
    (hccc : Order.HasCountableChainCondition (HalfIrredPoset b x y)) :
    ∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, BooleanAlgebra.IsIrredundant a := by
  let P := HalfIrredPoset b x y
  have : Order.HasCountableChainCondition P := hccc
  have hex_p0 : ∃ p₀ : P, ∀ δ : OmegaOne.{u},
      Order.IsDenseSet (P := {r : P // r ≤ p₀}) {q | ∃ γ ∈ q.val.carrier, δ ≤ γ} := by
    by_contra hall
    push Not at hall
    let D_bad : Set P := {q : P | ∃ δ : OmegaOne.{u}, ∀ r : P, r ≤ q → ∀ γ ∈ r.carrier, γ < δ}
    have hD_dense : Order.IsDenseSet D_bad := by
      rw [Order.isDenseSet_iff]
      intro p
      obtain ⟨δ, hnd⟩ := hall p
      rw [Order.isDenseSet_iff] at hnd
      push Not at hnd
      obtain ⟨q, hq_no⟩ := hnd
      refine ⟨q.val, ⟨δ, fun r hrq γ hγr ↦ ?_⟩, q.property⟩
      by_contra hnotlt
      exact hq_no ⟨r, hrq.trans q.property⟩ ⟨γ, hγr, not_lt.mp hnotlt⟩ hrq
    obtain ⟨A, hA_sub, hA_cnt, -, hA_dense⟩ :=
      Order.exists_countable_isForcingAntichain_subset_and_isDenseSet hD_dense
    choose δ hδ using fun a : A ↦ hA_sub a.property
    have : Countable A := hA_cnt.to_subtype
    obtain ⟨γ₀, hγ₀⟩ := exists_gt_of_countable_omegaOne (Set.countable_range δ)
    obtain ⟨r, ⟨a, haA, hra⟩, hrs⟩ :=
      Order.isDenseSet_iff.mp hA_dense (halfIrredSingleton (b := b) (x := x) (y := y) γ₀)
    have hγ₀_r : γ₀ ∈ r.carrier := hrs (Set.mem_singleton γ₀)
    have hlt : γ₀ < δ ⟨a, haA⟩ := hδ ⟨a, haA⟩ r hra γ₀ hγ₀_r
    exact not_lt_of_gt hlt (hγ₀ (δ ⟨a, haA⟩) ⟨⟨a, haA⟩, rfl⟩)
  obtain ⟨p₀, hp₀⟩ := hex_p0
  let Q := {r : P // r ≤ p₀}
  have hQ_ne : Nonempty Q := ⟨⟨p₀, le_rfl⟩⟩
  have hQ_ccc : Order.HasCountableChainCondition Q := by
    rw [Order.hasCountableChainCondition_iff]
    intro A hA
    have hA'_anti : Order.IsForcingAntichain ((Subtype.val : Q → P) '' A) := by
      rw [Order.isForcingAntichain_iff]
      rintro _ ⟨q₁, hq₁, rfl⟩ _ ⟨q₂, hq₂, rfl⟩ hne
      rw [Order.incompatible_iff, Order.compatible_iff]
      rintro ⟨r, hr₁, hr₂⟩
      have hneQ : q₁ ≠ q₂ := fun h ↦ hne (congrArg Subtype.val h)
      exact Order.incompatible_iff.mp (Order.isForcingAntichain_iff.mp hA hq₁ hq₂ hneQ)
        (Order.compatible_iff.mpr ⟨⟨r, hr₁.trans q₁.property⟩, hr₁, hr₂⟩)
    have hcnt' : ((Subtype.val : Q → P) '' A).Countable :=
      hccc.countable_of_isForcingAntichain hA'_anti
    exact Set.countable_of_injective_of_countable_image Subtype.val_injective.injOn hcnt'
  let D : OmegaOne.{u} → Set Q := fun δ ↦ {q : Q | ∃ γ ∈ q.val.carrier, δ ≤ γ}
  let 𝒟 : Set (Set Q) := Set.range D
  have h𝒟_dense : ∀ S ∈ 𝒟, Order.IsDenseSet S := by
    rintro _ ⟨δ, rfl⟩
    exact hp₀ δ
  have h𝒟_mk : Cardinal.mk 𝒟 ≤ (Cardinal.aleph 1 : Cardinal.{u}) :=
    Cardinal.mk_range_le.trans mk_omegaOne.{u}.le
  obtain ⟨G, hG⟩ := (Cardinal.martinsAxiom_iff.mp hma) Q hQ_ccc 𝒟 h𝒟_dense h𝒟_mk
  let I : Set OmegaOne.{u} := ⋃ q ∈ (G : Set Q), q.val.carrier
  have hI_unc : ¬ I.Countable := fun hI_cnt ↦ by
    obtain ⟨δ, hδ⟩ := exists_gt_of_countable_omegaOne hI_cnt
    obtain ⟨q, ⟨γ, hγq, hδγ⟩, hqG⟩ := Order.PFilter.isGeneric_iff.mp hG (D δ) ⟨δ, rfl⟩
    have hγI : γ ∈ I := Set.mem_biUnion hqG hγq
    exact not_lt_of_ge hδγ (hδ γ hγI)
  have hI_compat : ∀ α ∈ I, ∀ β ∈ I, α < β → (b β ∈ x α ↔ b β ∈ y α) := by
    intro α hα β hβ hlt
    obtain ⟨q₁, hq₁G, hαq₁⟩ := Set.mem_iUnion₂.mp hα
    obtain ⟨q₂, hq₂G, hβq₂⟩ := Set.mem_iUnion₂.mp hβ
    obtain ⟨r, hr₁, hr₂⟩ := Order.compatible_iff.mp (Order.PFilter.compatible_of_mem hq₁G hq₂G)
    exact r.val.compat α (hr₁ hαq₁) β (hr₂ hβq₂) hlt
  exact exists_irredundant_of_uncountable_compat hdiag hlow hI_unc hI_compat

private lemma exists_freeSequence_pi_of_not_ccc
    {b : OmegaOne.{u} → B} {x y : OmegaOne.{u} → StoneSpectrum B}
    (hdiag : ∀ α, b α ∈ x α ∧ b α ∉ y α)
    (hlow : ∀ α β, β < α → (b β ∈ x α ↔ b β ∈ y α))
    (hnccc : ¬ Order.HasCountableChainCondition (HalfIrredPoset b x y)) :
    ∃ (n : ℕ) (w : OmegaOne.{u} → (Fin n → StoneSpectrum B × StoneSpectrum B)),
      TopologicalSpace.IsFreeSequence w := by
  let P := HalfIrredPoset b x y
  rw [Order.hasCountableChainCondition_iff] at hnccc
  push Not at hnccc
  obtain ⟨A, hA_anti, hA_unc⟩ := hnccc
  obtain ⟨r, A₁, hr_fin, hA₁_sub, hA₁_unc, hA₁_inter⟩ :=
    Set.exists_uncountable_pairwise_inter_eq_of_finite hA_unc
      (F := fun p : P ↦ p.carrier) fun p _ ↦ p.finite_carrier
  obtain ⟨n, hA₂_unc⟩ :=
    Set.exists_uncountable_fiber_of_countable hA₁_unc (fun p : P ↦ (p.carrier \ r).ncard)
  let A₂ : Set P := {p ∈ A₁ | (p.carrier \ r).ncard = n}
  have hr_sub : ∀ p ∈ A₂, r ⊆ p.carrier := fun p hp ↦ by
    have hnt : A₂.Nontrivial := by
      by_contra hnot
      exact hA₂_unc (Set.not_nontrivial_iff.mp hnot).countable
    obtain ⟨q, hq, hqp⟩ := hnt.exists_ne p
    rw [← hA₁_inter hp.1 hq.1 hqp.symm]
    exact Set.inter_subset_left
  have hn_pos : 0 < n := by
    by_contra hnot
    have hn0 : n = 0 := Nat.eq_zero_of_not_pos hnot
    have hsub : A₂.Subsingleton := fun p hp q hq ↦ by
      have hp_emp : p.carrier \ r = ∅ :=
        (Set.ncard_eq_zero (p.finite_carrier.sdiff)).mp (hp.2.trans hn0)
      have hq_emp : q.carrier \ r = ∅ :=
        (Set.ncard_eq_zero (q.finite_carrier.sdiff)).mp (hq.2.trans hn0)
      have hp_eq : p.carrier = r :=
        Subset.antisymm (Set.sdiff_eq_empty.mp hp_emp) (hr_sub p hp)
      have hq_eq : q.carrier = r :=
        Subset.antisymm (Set.sdiff_eq_empty.mp hq_emp) (hr_sub q hq)
      exact HalfIrredPoset.ext (hp_eq.trans hq_eq.symm)
    exact hA₂_unc hsub.countable
  have hex_above : ∀ δ : OmegaOne.{u}, ∃ p ∈ A₂, ∀ α ∈ p.carrier \ r, δ < α := by
    intro δ
    by_contra hno
    push Not at hno
    have hex_le : ∀ p : A₂, ∃ α : Set.Iic δ, α.val ∈ p.val.carrier \ r := fun p ↦ by
      obtain ⟨α, hαp, hαδ⟩ := hno p.val p.property
      exact ⟨⟨α, hαδ⟩, hαp⟩
    choose f hf using hex_le
    have hf_inj : Function.Injective f := fun p q hpq ↦ by
      by_contra hne
      have hval : (f p).val = (f q).val := congrArg Subtype.val hpq
      have hin : (f p).val ∈ p.val.carrier ∩ q.val.carrier := ⟨(hf p).1, hval ▸ (hf q).1⟩
      rw [hA₁_inter p.property.1 q.property.1 (Subtype.coe_ne_coe.mpr hne)] at hin
      exact (hf p).2 hin
    have : Countable (Set.Iic δ) := (countable_Iic_omegaOne δ).to_subtype
    exact hA₂_unc (Set.countable_coe_iff.mp hf_inj.countable)
  let step : ∀ (ξ : OmegaOne.{u}), (∀ η : OmegaOne.{u}, η < ξ → A₂) → A₂ := fun ξ ih ↦ by
    have : Countable {η : OmegaOne.{u} // η < ξ} := (countable_Iio_omegaOne ξ).to_subtype
    have hS_cnt : ((⋃ p : {η : OmegaOne.{u} // η < ξ},
        (ih p.val p.property).val.carrier) ∪ r).Countable :=
      (Set.countable_iUnion fun p : {η : OmegaOne.{u} // η < ξ} ↦
        (ih p.val p.property).val.finite_carrier.countable).union hr_fin.countable
    let δ := (exists_gt_of_countable_omegaOne hS_cnt).choose
    exact ⟨(hex_above δ).choose, (hex_above δ).choose_spec.1⟩
  let seq : OmegaOne.{u} → A₂ := WellFounded.fix wellFounded_lt step
  have hseq_lt : ∀ {η ξ : OmegaOne.{u}}, η < ξ →
      ∀ α ∈ (seq η).val.carrier \ r, ∀ β ∈ (seq ξ).val.carrier \ r, α < β := by
    intro η ξ hηξ α hα β hβ
    have hfix : seq ξ = step ξ (fun ζ _ ↦ seq ζ) := WellFounded.fix_eq wellFounded_lt step ξ
    have : Countable {ζ : OmegaOne.{u} // ζ < ξ} := (countable_Iio_omegaOne ξ).to_subtype
    have hS_cnt : ((⋃ p : {ζ : OmegaOne.{u} // ζ < ξ}, (seq p.val).val.carrier) ∪ r).Countable :=
      (Set.countable_iUnion fun p : {ζ : OmegaOne.{u} // ζ < ξ} ↦
        (seq p.val).val.finite_carrier.countable).union hr_fin.countable
    let δ := (exists_gt_of_countable_omegaOne hS_cnt).choose
    have hδ_gt : ∀ γ ∈ (⋃ p : {ζ : OmegaOne.{u} // ζ < ξ}, (seq p.val).val.carrier) ∪ r, γ < δ :=
      (exists_gt_of_countable_omegaOne hS_cnt).choose_spec
    have hβ_gt : δ < β := by
      have hspec := (hex_above δ).choose_spec.2
      have hval : (seq ξ).val = (hex_above δ).choose := congrArg Subtype.val hfix
      rw [hval] at hβ
      exact hspec β hβ
    have hα_lt : α < δ :=
      hδ_gt α (Or.inl (Set.mem_iUnion.mpr ⟨⟨η, hηξ⟩, hα.1⟩))
    exact hα_lt.trans hβ_gt
  have hseq_ne : ∀ {η ξ : OmegaOne.{u}}, η < ξ → (seq η).val ≠ (seq ξ).val := by
    intro η ξ hηξ hEq
    have hne : ((seq ξ).val.carrier \ r).Nonempty :=
      (Set.ncard_pos ((seq ξ).val.finite_carrier.sdiff)).mp ((seq ξ).property.2.symm ▸ hn_pos)
    obtain ⟨β, hβ⟩ := hne
    exact lt_irrefl β (hseq_lt hηξ β (hEq ▸ hβ) β hβ)
  have hex_enum : ∀ ξ : OmegaOne.{u}, ∃ e : Fin n → OmegaOne.{u},
      Set.range e = (seq ξ).val.carrier \ r := fun ξ ↦ by
    have hfin : ((seq ξ).val.carrier \ r).Finite := (seq ξ).val.finite_carrier.sdiff
    have : Finite ↥((seq ξ).val.carrier \ r) := hfin.to_subtype
    have hcard : Nat.card ↥((seq ξ).val.carrier \ r) = n := by
      rw [Nat.card_coe_set_eq]
      exact (seq ξ).property.2
    let f : Fin n ≃ ↥((seq ξ).val.carrier \ r) := (Finite.equivFinOfCardEq hcard).symm
    refine ⟨fun i ↦ (f i).val, ?_⟩
    ext α
    simp only [Set.mem_range]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (f i).property, fun hα ↦ ⟨f.symm ⟨α, hα⟩, by simp⟩⟩
  choose e he using hex_enum
  have he_mem : ∀ ξ i, e ξ i ∈ (seq ξ).val.carrier \ r := fun ξ i ↦ he ξ ▸ Set.mem_range_self i
  let K := StoneSpectrum B
  let z : OmegaOne.{u} → (Fin n → K × K) := fun ξ i ↦ (x (e ξ i), y (e ξ i))
  let U : OmegaOne.{u} → Set (Fin n → K × K) := fun η ↦
    ⋃ (i : Fin n) (j : Fin n),
      {v : Fin n → K × K | ¬ (b (e η j) ∈ (v i).1 ↔ b (e η j) ∈ (v i).2)}
  have hU_clopen : ∀ η : OmegaOne.{u}, IsClopen (U η) := fun η ↦ by
    refine isClopen_iUnion_of_finite fun i ↦ isClopen_iUnion_of_finite fun j ↦ ?_
    let a := b (e η j)
    have hEq : {v : Fin n → K × K | ¬ (a ∈ (v i).1 ↔ a ∈ (v i).2)} =
        ((fun v : Fin n → K × K ↦ (v i).1) ⁻¹' StoneSpectrum.basicSet a ∩
          (fun v : Fin n → K × K ↦ (v i).2) ⁻¹' (StoneSpectrum.basicSet a)ᶜ) ∪
        ((fun v : Fin n → K × K ↦ (v i).1) ⁻¹' (StoneSpectrum.basicSet a)ᶜ ∩
          (fun v : Fin n → K × K ↦ (v i).2) ⁻¹' StoneSpectrum.basicSet a) := by
      ext v
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage,
        Set.mem_compl_iff]
      tauto
    rw [hEq]
    have hc1 : Continuous (fun v : Fin n → K × K ↦ (v i).1) :=
      continuous_fst.comp (continuous_apply i)
    have hc2 : Continuous (fun v : Fin n → K × K ↦ (v i).2) :=
      continuous_snd.comp (continuous_apply i)
    have hba := StoneSpectrum.isClopen_basicSet a
    exact ((hba.preimage hc1).inter (hba.compl.preimage hc2)).union
      ((hba.compl.preimage hc1).inter (hba.preimage hc2))
  have hz_in_le : ∀ {ξ η : OmegaOne.{u}}, ξ ≤ η → z ξ ∈ U η := by
    intro ξ η hξη
    rcases eq_or_lt_of_le hξη with rfl | hlt
    · let i0 : Fin n := ⟨0, hn_pos⟩
      refine Set.mem_iUnion₂.mpr ⟨i0, i0, fun hiff ↦ ?_⟩
      exact (hdiag (e ξ i0)).2 (hiff.mp (hdiag (e ξ i0)).1)
    · have hinc : Order.Incompatible (seq ξ).val (seq η).val :=
        Order.isForcingAntichain_iff.mp hA_anti (hA₁_sub (seq ξ).property.1) (hA₁_sub
            (seq η).property.1)
          (hseq_ne hlt)
      by_contra hnot
      apply Order.incompatible_iff.mp hinc
      rw [compatible_halfIrredPoset_iff]
      intro α hα β hβ
      by_cases hαr : α ∈ r
      · have hαη : α ∈ (seq η).val.carrier := hr_sub (seq η).val (seq η).property hαr
        exact ⟨(seq η).val.compat α hαη β hβ, (seq η).val.compat β hβ α hαη⟩
      · by_cases hβr : β ∈ r
        · have hβξ : β ∈ (seq ξ).val.carrier := hr_sub (seq ξ).val (seq ξ).property hβr
          exact ⟨(seq ξ).val.compat α hα β hβξ, (seq ξ).val.compat β hβξ α hα⟩
        · have hαβ : α < β := hseq_lt hlt α ⟨hα, hαr⟩ β ⟨hβ, hβr⟩
          refine ⟨fun _ ↦ ?_, fun h ↦ False.elim (lt_asymm hαβ h)⟩
          have hα_rng : α ∈ Set.range (e ξ) := by rw [he ξ]; exact ⟨hα, hαr⟩
          have hβ_rng : β ∈ Set.range (e η) := by rw [he η]; exact ⟨hβ, hβr⟩
          obtain ⟨i, rfl⟩ := hα_rng
          obtain ⟨j, rfl⟩ := hβ_rng
          by_contra hneq
          exact hnot (Set.mem_iUnion₂.mpr ⟨i, j, hneq⟩)
  have hz_not_gt : ∀ {ξ η : OmegaOne.{u}}, η < ξ → z ξ ∉ U η := by
    intro ξ η hηξ hmem
    obtain ⟨i, j, hij⟩ := Set.mem_iUnion₂.mp hmem
    have hlt : e η j < e ξ i := hseq_lt hηξ (e η j) (he_mem η j) (e ξ i) (he_mem ξ i)
    exact hij (hlow (e ξ i) (e η j) hlt)
  refine ⟨n, fun α ↦ z (omegaOneSucc α), TopologicalSpace.isFreeSequence_iff.mpr fun η ↦ ?_⟩
  have hIio : (fun α ↦ z (omegaOneSucc α)) '' Set.Iio η ⊆ U η := by
    rintro _ ⟨α, hαη, rfl⟩
    exact hz_in_le (omegaOneSucc_le_iff.mpr hαη)
  have hIci : (fun α ↦ z (omegaOneSucc α)) '' Set.Ici η ⊆ (U η)ᶜ := by
    rintro _ ⟨α, hηα, rfl⟩
    exact hz_not_gt (lt_of_le_of_lt hηα (lt_omegaOneSucc α))
  exact (disjoint_compl_right (a := U η)).mono
    (closure_minimal hIio (hU_clopen η).isClosed)
    (closure_minimal hIci (hU_clopen η).compl.isClosed)

end ForcingDichotomy

namespace BooleanAlgebra

/-- Todorcevic's forcing dichotomy under `MA(ℵ₁)`: for every uncountable Boolean algebra
`B : Type u`, either the half-irredundant forcing poset is ccc and `MA(ℵ₁)` yields an
`ω₁`-indexed irredundant family in `B`, or an uncountable antichain yields via the
`Δ`-system lemma an `ω₁`-free sequence in a finite power `(StoneSpectrum B × StoneSpectrum B)^n`. -/
theorem exists_omega_one_isIrredundant_or_isFreeSequence_pi_of_ma_aleph_one
    (hma : Cardinal.MartinsAxiom (Cardinal.aleph 1 : Cardinal.{u}))
    (B : Type u) [BooleanAlgebra B] [Uncountable B] :
    (∃ a : Set.Iio (Ordinal.omega 1 : Ordinal.{u}) → B, IsIrredundant a) ∨
      ∃ (n : ℕ) (w : (Ordinal.omega 1 : Ordinal.{u}).ToType →
        Fin n → StoneSpectrum B × StoneSpectrum B),
        TopologicalSpace.IsFreeSequence w := by
  obtain ⟨b, x, y, hdiag, hlow⟩ := exists_halfIrredundant_omegaOne B
  by_cases hccc : Order.HasCountableChainCondition (HalfIrredPoset b x y)
  · exact Or.inl (exists_irredundant_of_ccc hma hdiag hlow hccc)
  · exact Or.inr (exists_freeSequence_pi_of_not_ccc hdiag hlow hccc)

end BooleanAlgebra
