module

public import PaperLib.ModelTheory.Infinitary.VaughtTransform
public import PaperLib.Topology.Baire.ZeroSetHierarchy
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Mathlib.Topology.Separation.GDelta

import Mathlib.Data.Nat.Pairing
import Mathlib.SetTheory.Ordinal.Arithmetic
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Separation.PerfectlyNormal

/-!
# Transfinite Borel Hierarchy, Subspace Trace Invariance, and the Perfectly Normal Bridge

This module develops the ambiguous boldface Borel pointclass `TopologicalSpace.IsBorelDelta` and
connects `TopologicalSpace.IsBorelSigma` / `TopologicalSpace.IsBorelPi` (from
`PaperLib.ModelTheory.Infinitary.VaughtTransform`) with the transfinite Baire zero-set hierarchy
(`TopologicalSpace.BaireZeroSet`, `TopologicalSpace.BaireCozeroSet`,
`TopologicalSpace.BaireAmbiguousSet` from `PaperLib.Topology.Baire.ZeroSetHierarchy`):

1. **Ambiguous boldface Borel sets (`TopologicalSpace.IsBorelDelta`)**: level-$1$ identification
   with clopen sets, complement symmetry, monotonicity, continuous preimages, Borel measurability,
   and cumulativity from lower $\boldsymbol{\Sigma}^0_\beta$ / $\boldsymbol{\Pi}^0_\beta$ levels.
2. **Level-$2$ identifications**: unconditional characterizations of `IsBorelSigma 2` and
   `IsBorelPi 2`, `IsGδ.isBorelPi_two`, and exact identifications with $F_\sigma$ and $G_\delta$
   sets under `[PerfectlyNormalSpace X]`, together with a Sierpiński-space counterexample showing
   why perfect normality (or $G_\delta$-closedness) cannot be omitted.
3. **Inducing-map and subspace trace invariance**: transport of `IsBorelSigma`, `IsBorelPi`, and
   `IsBorelDelta` along arbitrary `Topology.IsInducing` maps, subtype trace characterizations,
   unconditional $\boldsymbol{\Pi}^0_\alpha$ transitivity (`IsBorelPi.of_subtype`), and a
   $\{0, 1\} \subseteq \mathbb{R}$ witness showing that single $\boldsymbol{\Delta}^0_1$ ambient
   lifts need not exist in general.
4. **Perfectly normal closure and the exact $\alpha + 1$ Borel--Baire bridge**: $F_\sigma$
   decomposition of open sets, level decomposition and Boolean algebra closure under
   `[PerfectlyNormalSpace X]`, Vedenissoff's level-$0$ equivalence, the exact $\alpha + 1$
   identifications `BaireZeroSet α ↔ IsBorelPi (α + 1)`, `BaireCozeroSet α ↔ IsBorelSigma (α + 1)`,
   and `BaireAmbiguousSet α ↔ IsBorelDelta (α + 1)` across all countable and limit ordinals,
   Kuratowski separation for `IsBorelPi β` at every `2 ≤ β`, and `BaireZeroSet` subspace transfer.

## Main declarations

- `TopologicalSpace.IsBorelDelta`, `TopologicalSpace.isBorelDelta_def`,
  `TopologicalSpace.isBorelDelta_iff`, `TopologicalSpace.isBorelDelta_one_iff`,
  `TopologicalSpace.measurableSet_iff_exists_lt_omega_one_isBorelPi`, `IsClopen.isBorelDelta`.
- `TopologicalSpace.isBorelSigma_two_iff`, `TopologicalSpace.isBorelPi_two_iff`,
  `IsGδ.isBorelPi_two`, `TopologicalSpace.isBorelSigma_two_iff_exists_isClosed`,
  `TopologicalSpace.isBorelPi_two_iff_isGδ`.
- `Topology.IsInducing.isBorelSigma_iff`, `Topology.IsInducing.isBorelPi_iff`,
  `Topology.IsInducing.isBorelDelta_iff`, `TopologicalSpace.isBorelSigma_subtype_iff`,
  `TopologicalSpace.isBorelPi_subtype_iff`, `TopologicalSpace.IsBorelPi.of_subtype`.
- `TopologicalSpace.isOpen_exists_eq_iUnion_isClosed_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelSigma.exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelSigma.inter_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelPi.union_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelDelta.union_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelDelta.inter_of_perfectlyNormal`,
  `TopologicalSpace.IsBorelDelta.sdiff_of_perfectlyNormal`.
- `IsClosed.baireZeroSet_zero`, `TopologicalSpace.baireZeroSet_zero_iff_isClosed`,
  `TopologicalSpace.baireCozeroSet_zero_iff_isOpen`,
  `TopologicalSpace.baireAmbiguousSet_zero_iff_isClopen`,
  `TopologicalSpace.baireZeroSet_iff_isBorelPi_succ`,
  `TopologicalSpace.baireCozeroSet_iff_isBorelSigma_succ`,
  `TopologicalSpace.baireAmbiguousSet_iff_isBorelDelta_succ`,
  `TopologicalSpace.exists_isBorelDelta_separating`,
  `TopologicalSpace.BaireZeroSet.of_perfectlyNormal_subtype`.

## References

* Waldemar Sieg, *An approximation form of the Kuratowski Extension Theorem for Baire-alpha
  functions final version*, arXiv:2307.05783 (2023) (source licensed under CC BY 4.0).
-/

public section

open Filter Set Topology

namespace TopologicalSpace

/-! ### 1. Ambiguous boldface Borel sets -/

section BorelDelta

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- The ambiguous boldface Borel pointclass $\boldsymbol{\Delta}^0_\alpha$ on a topological space
`X`, consisting of sets belonging to both `IsBorelSigma α` and `IsBorelPi α`. -/
@[expose] def IsBorelDelta (α : Ordinal.{0}) (s : Set X) : Prop :=
  IsBorelSigma α s ∧ IsBorelPi α s

/-- Definitional unfolding of `TopologicalSpace.IsBorelDelta`. -/
theorem isBorelDelta_def (α : Ordinal.{0}) (s : Set X) :
    IsBorelDelta α s = (IsBorelSigma α s ∧ IsBorelPi α s) :=
  rfl

/-- Characterization of `TopologicalSpace.IsBorelDelta` as `IsBorelSigma α s ∧ IsBorelPi α s`. -/
@[grind =]
theorem isBorelDelta_iff {α : Ordinal.{0}} {s : Set X} :
    IsBorelDelta α s ↔ IsBorelSigma α s ∧ IsBorelPi α s :=
  Iff.rfl

/-- First projection from `IsBorelDelta` to `IsBorelSigma`. -/
theorem IsBorelDelta.isBorelSigma {α : Ordinal.{0}} {s : Set X} (hs : IsBorelDelta α s) :
    IsBorelSigma α s :=
  hs.1

/-- Second projection from `IsBorelDelta` to `IsBorelPi`. -/
theorem IsBorelDelta.isBorelPi {α : Ordinal.{0}} {s : Set X} (hs : IsBorelDelta α s) :
    IsBorelPi α s :=
  hs.2

@[simp, grind =]
theorem isBorelDelta_compl_iff {α : Ordinal.{0}} {s : Set X} :
    IsBorelDelta α sᶜ ↔ IsBorelDelta α s := by
  rw [isBorelDelta_iff, isBorelDelta_iff, isBorelSigma_compl_iff_isBorelPi,
    isBorelPi_compl_iff, and_comm]

/-- If `s` belongs to `IsBorelDelta α`, then so does `sᶜ`. -/
theorem IsBorelDelta.compl {α : Ordinal.{0}} {s : Set X} (hs : IsBorelDelta α s) :
    IsBorelDelta α sᶜ :=
  isBorelDelta_compl_iff.mpr hs

/-- Every `IsBorelDelta α` membership requires `1 ≤ α`. -/
theorem IsBorelDelta.one_le {α : Ordinal.{0}} {s : Set X} (hs : IsBorelDelta α s) : 1 ≤ α :=
  hs.isBorelSigma.one_le

/-- No set belongs to `IsBorelDelta 0`. -/
@[simp]
theorem not_isBorelDelta_zero {s : Set X} : ¬ IsBorelDelta 0 s :=
  fun h ↦ not_isBorelSigma_zero h.isBorelSigma

/-- At level `1`, `IsBorelDelta 1` coincides with the clopen sets. -/
@[simp]
theorem isBorelDelta_one_iff {s : Set X} : IsBorelDelta 1 s ↔ IsClopen s := by
  rw [isBorelDelta_iff, isBorelSigma_one_iff, isBorelPi_one_iff]
  exact ⟨fun ⟨ho, hc⟩ ↦ ⟨hc, ho⟩, fun h ↦ ⟨h.isOpen, h.isClosed⟩⟩

/-- The empty set belongs to `IsBorelDelta α` for every `1 ≤ α`. -/
theorem IsBorelDelta.empty {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelDelta α (∅ : Set X) :=
  ⟨.empty hα, .empty hα⟩

/-- The whole space belongs to `IsBorelDelta α` for every `1 ≤ α`. -/
theorem IsBorelDelta.univ {α : Ordinal.{0}} (hα : 1 ≤ α) : IsBorelDelta α (Set.univ : Set X) :=
  ⟨.univ hα, .univ hα⟩

/-- Cumulative upward monotonicity for `IsBorelDelta`. -/
theorem IsBorelDelta.mono {β α : Ordinal.{0}} (hβα : β ≤ α) {s : Set X}
    (hs : IsBorelDelta β s) : IsBorelDelta α s :=
  ⟨hs.isBorelSigma.mono hβα, hs.isBorelPi.mono hβα⟩

/-- Continuous preimages preserve `IsBorelDelta`. -/
theorem IsBorelDelta.preimage {α : Ordinal.{0}} {s : Set Y} (hs : IsBorelDelta α s)
    {f : X → Y} (hf : Continuous f) : IsBorelDelta α (f ⁻¹' s) :=
  ⟨hs.isBorelSigma.preimage hf, hs.isBorelPi.preimage hf⟩

/-- Every `IsBorelDelta` set is Borel measurable whenever open sets are measurable. -/
theorem IsBorelDelta.measurableSet [MeasurableSpace X] [OpensMeasurableSpace X]
    {α : Ordinal.{0}} {s : Set X} (hs : IsBorelDelta α s) : MeasurableSet s :=
  hs.isBorelSigma.measurableSet

/-- **Dual Borel $\sigma$-algebra exhaustiveness**: in a `BorelSpace X`, the Borel measurable
subsets are precisely the sets belonging to $\boldsymbol{\Pi}^0_\alpha$ at some countable ordinal
level $1 \le \alpha < \omega_1$. -/
theorem measurableSet_iff_exists_lt_omega_one_isBorelPi [MeasurableSpace X] [BorelSpace X]
    {C : Set X} :
    MeasurableSet C ↔ ∃ α : Ordinal.{0}, 1 ≤ α ∧ α < Ordinal.omega 1 ∧ IsBorelPi α C := by
  rw [← MeasurableSet.compl_iff, measurableSet_iff_exists_lt_omega_one_isBorelSigma]
  rfl

/-- Every `IsBorelSigma β` set (`1 ≤ β < α`) belongs to `IsBorelDelta α`. -/
theorem IsBorelSigma.isBorelDelta_of_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α)
    {s : Set X} (hs : IsBorelSigma β s) : IsBorelDelta α s :=
  ⟨hs.mono hβα.le, .of_isBorelSigma_lt hβ hβα hs⟩

/-- Every `IsBorelPi β` set (`1 ≤ β < α`) belongs to `IsBorelDelta α`. -/
theorem IsBorelPi.isBorelDelta_of_lt {β α : Ordinal.{0}} (hβ : 1 ≤ β) (hβα : β < α)
    {s : Set X} (hs : IsBorelPi β s) : IsBorelDelta α s :=
  ⟨.of_isBorelPi_lt hβ hβα hs, hs.mono hβα.le⟩

end BorelDelta

end TopologicalSpace

namespace IsClopen

open TopologicalSpace

/-- Every clopen set belongs to `IsBorelDelta α` for every `1 ≤ α`. -/
theorem isBorelDelta {X : Type*} [TopologicalSpace X] {α : Ordinal.{0}} (hα : 1 ≤ α)
    {s : Set X} (hs : IsClopen s) : IsBorelDelta α s :=
  ⟨hs.isBorelSigma hα, hs.isBorelPi hα⟩

end IsClopen

/-! ### 2. Level-2 identifications and general-space counterexamples -/

namespace TopologicalSpace

section LevelTwo

variable {X : Type*} [TopologicalSpace X]

/-- Any countable union of closed sets belongs to `IsBorelSigma 2` on an arbitrary topological
space. -/
theorem isBorelSigma_two_of_exists_isClosed {s : Set X}
    (hs : ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n) :
    IsBorelSigma 2 s := by
  obtain ⟨F, hF, rfl⟩ := hs
  exact .iUnion fun n ↦ .of_isBorelPi_lt le_rfl one_lt_two (isBorelPi_one_iff.mpr (hF n))

/-- Every closed set belongs to `IsBorelSigma 2` on an arbitrary topological space. -/
theorem IsClosed.isBorelSigma_two {s : Set X} (hs : IsClosed s) : IsBorelSigma 2 s :=
  .of_isBorelPi_lt le_rfl one_lt_two (isBorelPi_one_iff.mpr hs)

/-- Every open set belongs to `IsBorelPi 2` on an arbitrary topological space. -/
theorem IsOpen.isBorelPi_two {s : Set X} (hs : IsOpen s) : IsBorelPi 2 s :=
  .of_isBorelSigma_lt le_rfl one_lt_two (isBorelSigma_one_iff.mpr hs)

/-- Unconditional characterization of `IsBorelSigma 2` on an arbitrary topological space as
unions `U ∪ ⋃ n, F n` of an open set `U` and a countable family of closed sets `F n`. -/
theorem isBorelSigma_two_iff {s : Set X} :
    IsBorelSigma 2 s ↔
      ∃ (U : Set X) (F : ℕ → Set X), IsOpen U ∧ (∀ n, IsClosed (F n)) ∧ s = U ∪ ⋃ n, F n := by
  refine ⟨fun h ↦ ?_, fun ⟨U, F, hU, hF, hs⟩ ↦ ?_⟩
  · have key : ∀ {γ : Ordinal.{0}} {B : Set X}, IsBorelSigma γ B → γ ≤ 2 →
        ∃ (U : Set X) (F : ℕ → Set X),
          IsOpen U ∧ (∀ n, IsClosed (F n)) ∧ B = U ∪ ⋃ n, F n := by
      intro γ B hB
      induction hB with
      | isOpen _ hU =>
        intro _
        exact ⟨_, fun _ ↦ ∅, hU, fun _ ↦ isClosed_empty, by simp⟩
      | @compl_lt β γ hβ hβα B₀ hB₀ _ =>
        intro hγ2
        have hlt2 : β < (1 : Ordinal.{0}) + 1 := by
          have h2 : (1 : Ordinal.{0}) + 1 = 2 := one_add_one_eq_two
          rw [h2]
          exact hβα.trans_le hγ2
        have hβ1 : β = 1 := le_antisymm (Order.lt_add_one_iff.mp hlt2) hβ
        subst hβ1
        have hB₀o : IsOpen B₀ := isBorelSigma_one_iff.mp hB₀
        exact ⟨∅, fun _ ↦ B₀ᶜ, isOpen_empty, fun _ ↦ hB₀o.isClosed_compl, by simp [iUnion_const]⟩
      | @iUnion γ f hf ih =>
        intro hγ2
        choose U F hU hF heq using fun n ↦ ih n hγ2
        let e := Nat.pairEquiv
        refine ⟨⋃ n, U n, fun k ↦ F (e.symm k).1 (e.symm k).2,
          isOpen_iUnion hU, fun k ↦ hF _ _, ?_⟩
        ext x
        simp only [mem_iUnion, mem_union, heq]
        refine ⟨fun ⟨n, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
        · rcases hx with hxU | ⟨m, hxF⟩
          · exact Or.inl ⟨n, hxU⟩
          · exact Or.inr ⟨e (n, m), by simpa only [Equiv.symm_apply_apply] using hxF⟩
        · rcases hx with ⟨n, hxU⟩ | ⟨k, hxF⟩
          · exact ⟨n, Or.inl hxU⟩
          · exact ⟨(e.symm k).1, Or.inr ⟨(e.symm k).2, hxF⟩⟩
      | mono hβα _ ih =>
        intro hγ2
        exact ih (hβα.trans hγ2)
    exact key h le_rfl
  · rw [hs]
    exact (IsBorelSigma.isOpen one_le_two hU).union
      (isBorelSigma_two_of_exists_isClosed ⟨F, hF, rfl⟩)

/-- Unconditional characterization of `IsBorelPi 2` on an arbitrary topological space as
intersections `C ∩ G` of a closed set `C` and a $G_\delta$ set `G`. -/
theorem isBorelPi_two_iff {s : Set X} :
    IsBorelPi 2 s ↔ ∃ C G : Set X, IsClosed C ∧ IsGδ G ∧ s = C ∩ G := by
  rw [isBorelPi_iff, isBorelSigma_two_iff]
  refine ⟨fun ⟨U, F, hU, hF, hsc⟩ ↦ ?_, fun ⟨C, G, hC, hG, hs⟩ ↦ ?_⟩
  · refine ⟨Uᶜ, ⋂ n, (F n)ᶜ, hU.isClosed_compl, .iInter_of_isOpen fun n ↦ (hF n).isOpen_compl, ?_⟩
    rw [← compl_compl s, hsc, compl_union, compl_iUnion]
  · obtain ⟨V, hVo, rfl⟩ := hG.eq_iInter_nat
    refine ⟨Cᶜ, fun n ↦ (V n)ᶜ, hC.isOpen_compl, fun n ↦ (hVo n).isClosed_compl, ?_⟩
    rw [hs, compl_inter, compl_iInter]

/-- In a `PerfectlyNormalSpace`, `IsBorelSigma 2 s` holds iff `s` is an $F_\sigma$ set (a
countable union of closed sets). -/
theorem isBorelSigma_two_iff_exists_isClosed [PerfectlyNormalSpace X] {s : Set X} :
    IsBorelSigma 2 s ↔ ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ s = ⋃ n, F n := by
  refine ⟨fun hs ↦ ?_, isBorelSigma_two_of_exists_isClosed⟩
  obtain ⟨U, F, hU, hF, rfl⟩ := isBorelSigma_two_iff.mp hs
  obtain ⟨V, hVo, hUc⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  have hUeq : U = ⋃ n, (V n)ᶜ := by rw [← compl_compl U, hUc, compl_iInter]
  let G : ℕ → Set X := fun n ↦ if Even n then (V (n / 2))ᶜ else F (n / 2)
  refine ⟨G, fun n ↦ ?_, ?_⟩
  · dsimp only [G]
    split_ifs
    · exact (hVo _).isClosed_compl
    · exact hF _
  · ext x
    simp only [mem_union, mem_iUnion, hUeq, mem_compl_iff]
    refine ⟨fun hx ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
    · rcases hx with ⟨n, hn⟩ | ⟨n, hn⟩
      · exact ⟨2 * n, by simp [G, hn]⟩
      · refine ⟨2 * n + 1, ?_⟩
        have hodd : ¬ Even (2 * n + 1) := by simp
        have hdiv : (2 * n + 1) / 2 = n := by omega
        simpa [G, hodd, hdiv] using hn
    · dsimp only [G] at hn
      split_ifs at hn with hev
      · exact Or.inl ⟨n / 2, hn⟩
      · exact Or.inr ⟨n / 2, hn⟩

/-- In a `PerfectlyNormalSpace`, `IsBorelPi 2 s` holds iff `s` is a $G_\delta$ set. -/
theorem isBorelPi_two_iff_isGδ [PerfectlyNormalSpace X] {s : Set X} :
    IsBorelPi 2 s ↔ IsGδ s := by
  rw [isBorelPi_two_iff]
  refine ⟨fun ⟨C, G, hC, hG, hs⟩ ↦ hs ▸ hC.isGδ.inter hG,
    fun hs ↦ ⟨Set.univ, s, isClosed_univ, hs, (univ_inter s).symm⟩⟩

end LevelTwo

/-- On the Sierpiński space `Bool`, `{true}` belongs to `IsBorelSigma 2` without being a
countable union of closed sets, and `{false}` belongs to `IsBorelPi 2` without being a
$G_\delta$ set. -/
theorem exists_sierpinski_isBorelSigma_two_not_exists_isClosed :
    ∃ (t : TopologicalSpace Bool),
      @IsBorelSigma Bool t 2 {true} ∧
        (¬ ∃ F : ℕ → Set Bool, (∀ n, @IsClosed Bool t (F n)) ∧ {true} = ⋃ n, F n) ∧
      @IsBorelPi Bool t 2 {false} ∧
        ¬ @IsGδ Bool t {false} := by
  let t : TopologicalSpace Bool := TopologicalSpace.generateFrom {{true}}
  have hOpenTrue : @IsOpen Bool t {true} :=
    TopologicalSpace.isOpen_generateFrom_of_mem (mem_singleton _)
  have hOpen_false_imp_true :
      ∀ {U : Set Bool}, @IsOpen Bool t U → false ∈ U → true ∈ U := by
    intro U hU
    induction hU with
    | basic s hs =>
      rcases mem_singleton_iff.mp hs with rfl
      simp
    | univ => simp
    | inter s t _ _ ihs iht => exact fun ⟨hfs, hft⟩ ↦ ⟨ihs hfs, iht hft⟩
    | sUnion S _ ih =>
      intro hfS
      obtain ⟨U₀, hU₀S, hfU₀⟩ := mem_sUnion.mp hfS
      exact mem_sUnion.mpr ⟨U₀, hU₀S, ih U₀ hU₀S hfU₀⟩
  have hClosed_true_imp_false :
      ∀ {F : Set Bool}, @IsClosed Bool t F → true ∈ F → false ∈ F := by
    intro F hF htF
    by_contra hfF
    have hcomp : @IsOpen Bool t Fᶜ := hF.isOpen_compl
    exact (hOpen_false_imp_true hcomp hfF) htF
  refine ⟨t, @IsBorelSigma.isOpen Bool t 2 one_le_two {true} hOpenTrue, ?_, ?_, ?_⟩
  · rintro ⟨F, hF, hEq⟩
    have htrue : true ∈ ⋃ n, F n := by rw [← hEq]; simp
    obtain ⟨n, hn⟩ := mem_iUnion.mp htrue
    have hfalse : false ∈ ⋃ m, F m := mem_iUnion.mpr ⟨n, hClosed_true_imp_false (hF n) hn⟩
    rw [← hEq] at hfalse
    simp at hfalse
  · have hc : ({false} : Set Bool)ᶜ = {true} := by ext b; cases b <;> simp
    rw [isBorelPi_iff, hc]
    exact @IsBorelSigma.isOpen Bool t 2 one_le_two {true} hOpenTrue
  · intro hG
    obtain ⟨U, hUo, hEq⟩ := (@isGδ_iff_eq_iInter_nat Bool t {false}).mp hG
    have htrue : true ∈ ⋂ n, U n := mem_iInter.mpr fun n ↦ by
      have hf : false ∈ U n := mem_iInter.mp (hEq ▸ rfl : false ∈ ⋂ k, U k) n
      exact hOpen_false_imp_true (hUo n) hf
    rw [← hEq] at htrue
    simp at htrue

end TopologicalSpace

namespace IsGδ

open TopologicalSpace

/-- Every $G_\delta$ set belongs to `IsBorelPi 2` on an arbitrary topological space. -/
theorem isBorelPi_two {X : Type*} [TopologicalSpace X] {s : Set X} (hs : IsGδ s) :
    IsBorelPi 2 s := by
  obtain ⟨U, hUo, rfl⟩ := hs.eq_iInter_nat
  exact IsBorelPi.iInter fun n ↦ .of_isBorelSigma_lt le_rfl one_lt_two
    (isBorelSigma_one_iff.mpr (hUo n))

/-- Every $G_\delta$ set belongs to `IsBorelPi α` for every `2 ≤ α` on an arbitrary topological
space. -/
theorem isBorelPi {X : Type*} [TopologicalSpace X] {α : Ordinal.{0}} (hα : 2 ≤ α)
    {s : Set X} (hs : IsGδ s) : IsBorelPi α s :=
  hs.isBorelPi_two.mono hα

end IsGδ

/-! ### 3. Inducing-map and subspace trace invariance -/

namespace Topology.IsInducing

open TopologicalSpace

variable {A X : Type*} [TopologicalSpace A] [TopologicalSpace X]

/-- **Inducing-map trace invariance for $\boldsymbol{\Sigma}^0_\alpha$**: if `j : A → X` is
topologically inducing, then `s : Set A` belongs to `IsBorelSigma α` iff `s = j ⁻¹' B` for some
`B : Set X` in `IsBorelSigma α`. -/
theorem isBorelSigma_iff {j : A → X} (hj : IsInducing j) {α : Ordinal.{0}} {s : Set A} :
    IsBorelSigma α s ↔ ∃ B : Set X, IsBorelSigma α B ∧ s = j ⁻¹' B := by
  refine ⟨fun hs ↦ ?_, fun ⟨B, hB, hs⟩ ↦ hs ▸ hB.preimage hj.continuous⟩
  induction hs with
  | isOpen hα hU =>
    obtain ⟨B, hBo, hpre⟩ := hj.isOpen_iff.mp hU
    exact ⟨B, .isOpen hα hBo, hpre.symm⟩
  | compl_lt hβ hβα _ ih =>
    obtain ⟨B, hB, rfl⟩ := ih
    exact ⟨Bᶜ, .compl_lt hβ hβα hB, rfl⟩
  | iUnion _ ih =>
    choose B hB heq using ih
    exact ⟨⋃ n, B n, .iUnion hB, by simp_rw [heq, preimage_iUnion]⟩
  | mono hβα _ ih =>
    obtain ⟨B, hB, rfl⟩ := ih
    exact ⟨B, hB.mono hβα, rfl⟩

/-- **Inducing-map trace invariance for $\boldsymbol{\Pi}^0_\alpha$**: if `j : A → X` is
topologically inducing, then `s : Set A` belongs to `IsBorelPi α` iff `s = j ⁻¹' B` for some
`B : Set X` in `IsBorelPi α`. -/
theorem isBorelPi_iff {j : A → X} (hj : IsInducing j) {α : Ordinal.{0}} {s : Set A} :
    IsBorelPi α s ↔ ∃ B : Set X, IsBorelPi α B ∧ s = j ⁻¹' B := by
  rw [TopologicalSpace.isBorelPi_iff, hj.isBorelSigma_iff]
  refine ⟨fun ⟨B, hB, hsc⟩ ↦ ⟨Bᶜ, TopologicalSpace.isBorelPi_iff.mpr (by simpa), ?_⟩,
    fun ⟨B, hB, hs⟩ ↦ ⟨Bᶜ, TopologicalSpace.isBorelPi_iff.mp hB, ?_⟩⟩
  · rw [← compl_compl s, hsc, preimage_compl]
  · rw [hs, preimage_compl]

/-- **Inducing-map trace characterization for $\boldsymbol{\Delta}^0_\alpha$**: if `j : A → X` is
topologically inducing, then `s : Set A` belongs to `IsBorelDelta α` iff `s` is the `j`-preimage
of both a `IsBorelSigma α` set and a `IsBorelPi α` set in `X`. -/
theorem isBorelDelta_iff {j : A → X} (hj : IsInducing j) {α : Ordinal.{0}} {s : Set A} :
    IsBorelDelta α s ↔
      (∃ B₁ : Set X, IsBorelSigma α B₁ ∧ s = j ⁻¹' B₁) ∧
      (∃ B₂ : Set X, IsBorelPi α B₂ ∧ s = j ⁻¹' B₂) := by
  rw [TopologicalSpace.isBorelDelta_iff, hj.isBorelSigma_iff, hj.isBorelPi_iff]

end Topology.IsInducing

namespace TopologicalSpace

section Subspace

variable {X : Type*} [TopologicalSpace X]

/-- Subspace trace characterization for `IsBorelSigma α`. -/
theorem isBorelSigma_subtype_iff {A : Set X} {α : Ordinal.{0}} {s : Set A} :
    IsBorelSigma α s ↔ ∃ B : Set X, IsBorelSigma α B ∧ s = Subtype.val ⁻¹' B :=
  Topology.IsInducing.subtypeVal.isBorelSigma_iff

/-- Subspace trace characterization for `IsBorelPi α`. -/
theorem isBorelPi_subtype_iff {A : Set X} {α : Ordinal.{0}} {s : Set A} :
    IsBorelPi α s ↔ ∃ B : Set X, IsBorelPi α B ∧ s = Subtype.val ⁻¹' B :=
  Topology.IsInducing.subtypeVal.isBorelPi_iff

/-- Subspace trace characterization for `IsBorelDelta α`. -/
theorem isBorelDelta_subtype_iff {A : Set X} {α : Ordinal.{0}} {s : Set A} :
    IsBorelDelta α s ↔
      (∃ B₁ : Set X, IsBorelSigma α B₁ ∧ s = Subtype.val ⁻¹' B₁) ∧
      (∃ B₂ : Set X, IsBorelPi α B₂ ∧ s = Subtype.val ⁻¹' B₂) :=
  Topology.IsInducing.subtypeVal.isBorelDelta_iff

/-- Unconditional transitivity of `IsBorelPi α` across subspaces: if `A` belongs to
`IsBorelPi α` in `X`, `M ⊆ A`, and `Subtype.val ⁻¹' M` belongs to `IsBorelPi α` in `A`, then `M`
belongs to `IsBorelPi α` in `X`. -/
theorem IsBorelPi.of_subtype {α : Ordinal.{0}} {A M : Set X} (hA : IsBorelPi α A)
    (hMA : M ⊆ A) (hM : IsBorelPi α (Subtype.val ⁻¹' M : Set A)) : IsBorelPi α M := by
  obtain ⟨B, hB, hpre⟩ := isBorelPi_subtype_iff.mp hM
  have hMeq : M = A ∩ B := by
    ext x
    refine ⟨fun hx ↦ ⟨hMA hx, ?_⟩, fun ⟨hxA, hxB⟩ ↦ ?_⟩
    · have : (⟨x, hMA hx⟩ : A) ∈ (Subtype.val ⁻¹' M : Set A) := hx
      rw [hpre] at this
      exact this
    · have : (⟨x, hxA⟩ : A) ∈ (Subtype.val ⁻¹' B : Set A) := hxB
      rw [← hpre] at this
      exact this
  rw [hMeq]
  exact hA.inter hB

end Subspace

/-- On `{0, 1} ⊆ ℝ`, `{0}` belongs to `IsBorelDelta 1` in the subspace without being the preimage
of any `IsBorelDelta 1` (clopen) subset of `ℝ`. -/
theorem exists_subtype_isBorelDelta_one_not_preimage :
    ∃ (A : Set ℝ) (s : Set A),
      IsBorelDelta 1 s ∧ ¬ ∃ B : Set ℝ, IsBorelDelta 1 B ∧ s = Subtype.val ⁻¹' B := by
  let A : Set ℝ := {0, 1}
  let p0 : A := ⟨0, by simp [A]⟩
  let p1 : A := ⟨1, by simp [A]⟩
  let s : Set A := {p0}
  have hsClosed : IsClosed s := isClosed_singleton
  have hsOpen : IsOpen s := by
    have heq : s = Subtype.val ⁻¹' Iio (1 : ℝ) := by
      ext ⟨x, hx⟩
      simp only [s, p0, mem_singleton_iff, Subtype.mk.injEq, mem_preimage, mem_Iio]
      rcases hx with rfl | rfl <;> norm_num
    rw [heq]
    exact isOpen_Iio.preimage continuous_subtypeVal
  refine ⟨A, s, isBorelDelta_one_iff.mpr ⟨hsClosed, hsOpen⟩, ?_⟩
  rintro ⟨B, hB, hsEq⟩
  rcases isClopen_iff.mp (isBorelDelta_one_iff.mp hB) with rfl | rfl
  · have : p0 ∈ (∅ : Set A) := by
      have hp0 : p0 ∈ s := mem_singleton p0
      rw [hsEq] at hp0
      exact hp0
    exact this
  · have hp1 : p1 ∈ s := by
      rw [hsEq]
      simp
    have h10 : (1 : ℝ) = 0 := congrArg Subtype.val (mem_singleton_iff.mp hp1)
    norm_num at h10

/-! ### 4. Perfectly normal Borel closure and the exact `α + 1` Borel--Baire bridge -/

section PerfectlyNormal

variable {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]

/-- In a perfectly normal space, every open set is an $F_\sigma$ set: a countable union of closed
sets. -/
theorem isOpen_exists_eq_iUnion_isClosed_of_perfectlyNormal {U : Set X} (hU : IsOpen U) :
    ∃ F : ℕ → Set X, (∀ n, IsClosed (F n)) ∧ U = ⋃ n, F n := by
  obtain ⟨V, hVo, hUc⟩ := hU.isClosed_compl.isGδ.eq_iInter_nat
  refine ⟨fun n ↦ (V n)ᶜ, fun n ↦ (hVo n).isClosed_compl, ?_⟩
  rw [← compl_compl U, hUc, compl_iInter]

/-- **Level Decomposition of Boldface $\boldsymbol{\Sigma}^0_\alpha$ Sets**: in a perfectly normal
space, for every ordinal `1 < α`, any `B` in `IsBorelSigma α` decomposes as a countable union
`B = ⋃ n, C n` of sets `C n` in `IsBorelPi (β n)` at strictly smaller levels `1 ≤ β n < α`. -/
theorem IsBorelSigma.exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal {α : Ordinal.{0}}
    (hα : 1 < α) {B : Set X} (hB : IsBorelSigma α B) :
    ∃ (β : ℕ → Ordinal.{0}) (C : ℕ → Set X),
      (∀ n, 1 ≤ β n ∧ β n < α ∧ IsBorelPi (β n) (C n)) ∧ B = ⋃ n, C n := by
  have key : ∀ {γ : Ordinal.{0}} {S : Set X}, IsBorelSigma γ S → ∀ δ : Ordinal.{0},
      γ ≤ δ → 1 < δ →
      ∃ (β : ℕ → Ordinal.{0}) (C : ℕ → Set X),
        (∀ n, 1 ≤ β n ∧ β n < δ ∧ IsBorelPi (β n) (C n)) ∧ S = ⋃ n, C n := by
    intro γ S hS
    induction hS with
    | isOpen _ hU =>
      intro δ _ hδ
      obtain ⟨F, hFc, rfl⟩ := isOpen_exists_eq_iUnion_isClosed_of_perfectlyNormal hU
      exact ⟨fun _ ↦ 1, F, fun n ↦ ⟨le_rfl, hδ, isBorelPi_one_iff.mpr (hFc n)⟩, rfl⟩
    | compl_lt hβ₀ hβ₀γ hB₀ _ =>
      intro δ hγδ _
      exact ⟨fun _ ↦ _, fun _ ↦ _,
        fun _ ↦ ⟨hβ₀, hβ₀γ.trans_le hγδ, isBorelPi_compl_iff.mpr hB₀⟩, (iUnion_const _).symm⟩
    | iUnion _ ih =>
      intro δ hγδ hδ
      choose β C hC heq using fun n ↦ ih n δ hγδ hδ
      let e := Nat.pairEquiv
      refine ⟨fun k ↦ β (e.symm k).1 (e.symm k).2, fun k ↦ C (e.symm k).1 (e.symm k).2,
        fun k ↦ hC (e.symm k).1 (e.symm k).2, ?_⟩
      ext x
      simp only [heq, mem_iUnion]
      exact ⟨fun ⟨n, m, hnm⟩ ↦ ⟨e (n, m), by simpa only [Equiv.symm_apply_apply] using hnm⟩,
        fun ⟨k, hk⟩ ↦ ⟨(e.symm k).1, (e.symm k).2, hk⟩⟩
    | mono hβ₀γ _ ih => exact fun δ hγδ hδ ↦ ih δ (hβ₀γ.trans hγδ) hδ
  exact key hB α le_rfl hα

/-- Finite intersections preserve `IsBorelSigma α` in any perfectly normal space. -/
theorem IsBorelSigma.inter_of_perfectlyNormal {α : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelSigma α A) (hB : IsBorelSigma α B) : IsBorelSigma α (A ∩ B) := by
  rcases hA.one_le.eq_or_lt with rfl | hlt
  · rw [isBorelSigma_one_iff] at hA hB ⊢
    exact hA.inter hB
  · obtain ⟨βA, CA, hCA, rfl⟩ := hA.exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal hlt
    obtain ⟨βB, CB, hCB, rfl⟩ := hB.exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal hlt
    let e := Nat.pairEquiv
    have heq : (⋃ n, CA n) ∩ (⋃ m, CB m) = ⋃ k : ℕ, CA (e.symm k).1 ∩ CB (e.symm k).2 := by
      ext x
      simp only [mem_inter_iff, mem_iUnion]
      exact ⟨fun ⟨⟨n, hn⟩, ⟨m, hm⟩⟩ ↦
          ⟨e (n, m), by simpa only [Equiv.symm_apply_apply] using And.intro hn hm⟩,
        fun ⟨k, hk1, hk2⟩ ↦ ⟨⟨(e.symm k).1, hk1⟩, ⟨(e.symm k).2, hk2⟩⟩⟩
    rw [heq]
    refine .iUnion fun k ↦ ?_
    set n := (e.symm k).1
    set m := (e.symm k).2
    exact .of_isBorelPi_lt ((hCA n).1.trans (le_max_left _ _)) (max_lt (hCA n).2.1 (hCB m).2.1)
      (((hCA n).2.2.mono (le_max_left _ _)).inter ((hCB m).2.2.mono (le_max_right _ _)))

/-- Finite unions preserve `IsBorelPi α` in any perfectly normal space. -/
theorem IsBorelPi.union_of_perfectlyNormal {α : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelPi α A) (hB : IsBorelPi α B) : IsBorelPi α (A ∪ B) := by
  rw [isBorelPi_iff, compl_union]
  exact (isBorelPi_iff.mp hA).inter_of_perfectlyNormal (isBorelPi_iff.mp hB)

/-- Binary unions preserve `IsBorelDelta α` in any perfectly normal space. -/
theorem IsBorelDelta.union_of_perfectlyNormal {α : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta α A) (hB : IsBorelDelta α B) : IsBorelDelta α (A ∪ B) :=
  ⟨hA.1.union hB.1, hA.2.union_of_perfectlyNormal hB.2⟩

/-- Binary intersections preserve `IsBorelDelta α` in any perfectly normal space. -/
theorem IsBorelDelta.inter_of_perfectlyNormal {α : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta α A) (hB : IsBorelDelta α B) : IsBorelDelta α (A ∩ B) :=
  ⟨hA.1.inter_of_perfectlyNormal hB.1, hA.2.inter hB.2⟩

/-- Set differences preserve `IsBorelDelta α` in any perfectly normal space. -/
theorem IsBorelDelta.sdiff_of_perfectlyNormal {α : Ordinal.{0}} {A B : Set X}
    (hA : IsBorelDelta α A) (hB : IsBorelDelta α B) : IsBorelDelta α (A \ B) := by
  rw [Set.sdiff_eq]
  exact hA.inter_of_perfectlyNormal hB.compl

/-- Subspace transfer for `IsBorelSigma α` in a perfectly normal space. -/
theorem IsBorelSigma.of_perfectlyNormal_subtype {α : Ordinal.{0}} {A M : Set X}
    (hA : IsBorelSigma α A) (hMA : M ⊆ A)
    (hM : IsBorelSigma α (Subtype.val ⁻¹' M : Set A)) : IsBorelSigma α M := by
  obtain ⟨B, hB, hpre⟩ := isBorelSigma_subtype_iff.mp hM
  have hMeq : M = A ∩ B := by
    ext x
    refine ⟨fun hx ↦ ⟨hMA hx, ?_⟩, fun ⟨hxA, hxB⟩ ↦ ?_⟩
    · have : (⟨x, hMA hx⟩ : A) ∈ (Subtype.val ⁻¹' M : Set A) := hx
      rw [hpre] at this
      exact this
    · have : (⟨x, hxA⟩ : A) ∈ (Subtype.val ⁻¹' B : Set A) := hxB
      rw [← hpre] at this
      exact this
  rw [hMeq]
  exact hA.inter_of_perfectlyNormal hB

/-- Subspace transfer for `IsBorelDelta α` in a perfectly normal space. -/
theorem IsBorelDelta.of_perfectlyNormal_subtype {α : Ordinal.{0}} {A M : Set X}
    (hA : IsBorelDelta α A) (hMA : M ⊆ A)
    (hM : IsBorelDelta α (Subtype.val ⁻¹' M : Set A)) : IsBorelDelta α M :=
  ⟨hA.1.of_perfectlyNormal_subtype hMA hM.1, hA.2.of_subtype hMA hM.2⟩

end PerfectlyNormal

end TopologicalSpace

namespace IsClosed

open TopologicalSpace

/-- **Vedenissoff's zero-set characterization**: in a perfectly normal space, every closed set is
a level-$0$ Baire zero set. -/
theorem baireZeroSet_zero {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]
    {s : Set X} (hs : IsClosed s) : BaireZeroSet 0 s := by
  obtain ⟨f, hfs, -⟩ := (perfectlyNormalSpace_iff_forall_isClosed_preimage_zero.mp ‹_›) s hs
  exact baireZeroSet_zero_iff.mpr ⟨f, hfs⟩

end IsClosed

namespace TopologicalSpace

section Bridge

variable {X : Type*} [TopologicalSpace X] [PerfectlyNormalSpace X]

/-- In a perfectly normal space, `BaireZeroSet 0 s` holds iff `s` is closed. -/
theorem baireZeroSet_zero_iff_isClosed {s : Set X} : BaireZeroSet 0 s ↔ IsClosed s :=
  ⟨BaireZeroSet.isClosed, IsClosed.baireZeroSet_zero⟩

/-- In a perfectly normal space, `BaireCozeroSet 0 s` holds iff `s` is open. -/
theorem baireCozeroSet_zero_iff_isOpen {s : Set X} : BaireCozeroSet 0 s ↔ IsOpen s := by
  rw [baireCozeroSet_iff, baireZeroSet_zero_iff_isClosed, isClosed_compl_iff]

/-- In a perfectly normal space, `BaireAmbiguousSet 0 s` holds iff `s` is clopen. -/
theorem baireAmbiguousSet_zero_iff_isClopen {s : Set X} :
    BaireAmbiguousSet 0 s ↔ IsClopen s := by
  rw [baireAmbiguousSet_iff, baireZeroSet_zero_iff_isClosed, baireCozeroSet_zero_iff_isOpen]
  exact ⟨fun ⟨hc, ho⟩ ↦ ⟨hc, ho⟩, fun h ↦ ⟨h.isClosed, h.isOpen⟩⟩

private lemma baireCozeroSet_iff_isBorelSigma_succ_aux (α : Ordinal.{0}) :
    ∀ s : Set X, BaireCozeroSet α s ↔ IsBorelSigma (α + 1) s := by
  induction α using WellFoundedLT.induction with
  | ind α ih =>
    intro s
    have ihPi : ∀ {ξ : Ordinal.{0}}, ξ < α → ∀ t : Set X,
        BaireZeroSet ξ t ↔ IsBorelPi (ξ + 1) t := by
      intro ξ hξ t
      rw [← baireCozeroSet_compl_iff, ih ξ hξ tᶜ, isBorelPi_iff]
    rcases eq_or_ne α 0 with rfl | hα0
    · rw [zero_add, baireCozeroSet_zero_iff_isOpen, isBorelSigma_one_iff]
    · have hα : 0 < α := pos_iff_ne_zero.mpr hα0
      have hα1 : 1 ≤ α := by simpa using Order.add_one_le_of_lt hα
      refine ⟨fun hs ↦ ?_, fun hs ↦ ?_⟩
      · obtain ⟨ξ, F, hξ, hF, rfl⟩ := (baireCozeroSet_iff_of_pos hα).mp hs
        refine .iUnion fun m ↦ .of_isBorelPi_lt hα1 (Order.lt_add_one_iff.mpr le_rfl) ?_
        exact .iInter fun j ↦
          ((ihPi (hξ m j) (F m j)).mp (hF m j)).mono (Order.add_one_le_of_lt (hξ m j))
      · have h1α : 1 < α + 1 := lt_of_le_of_lt hα1 (Order.lt_add_one_iff.mpr le_rfl)
        obtain ⟨β, C, hC, rfl⟩ := hs.exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal h1α
        refine BaireCozeroSet.iUnion_nat fun m ↦ ?_
        obtain ⟨hβ1, hβα1, hCm⟩ := hC m
        rcases lt_or_eq_of_le (Order.lt_add_one_iff.mp hβα1) with hlt | heq
        · have hsig : IsBorelSigma (β m + 1) (C m) :=
            .of_isBorelPi_lt hβ1 (Order.lt_add_one_iff.mpr le_rfl) hCm
          exact ((ih (β m) hlt (C m)).mpr hsig).of_lt hlt
        · have hCα : IsBorelPi α (C m) := heq ▸ hCm
          rcases eq_or_lt_of_le hα1 with hαeq | h1α'
          · rw [← hαeq] at hCα ⊢
            exact (IsClosed.baireZeroSet_zero (isBorelPi_one_iff.mp hCα)).baireAmbiguousSet_of_lt
              zero_lt_one |>.baireCozeroSet
          · obtain ⟨γ, L, hL, hCcomp⟩ :=
              (isBorelPi_iff.mp hCα).exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal h1α'
            have hCeq : C m = ⋃ _ : ℕ, ⋂ j, (L j)ᶜ := by
              rw [iUnion_const, ← compl_iUnion, ← hCcomp, compl_compl]
            rw [hCeq]
            refine (baireCozeroSet_iff_of_pos hα).mpr ⟨fun _ j ↦ γ j, fun _ j ↦ (L j)ᶜ,
              fun _ j ↦ (hL j).2.1, fun _ j ↦ ?_, rfl⟩
            have hsig : IsBorelSigma (γ j + 1) (L j) :=
              .of_isBorelPi_lt (hL j).1 (Order.lt_add_one_iff.mpr le_rfl) (hL j).2.2
            exact baireZeroSet_compl_iff.mpr ((ih (γ j) (hL j).2.1 (L j)).mpr hsig)

/-- **Exact $\alpha + 1$ Borel--Baire bridge for $\boldsymbol{\Sigma}^0_{\alpha + 1}$**: in a
perfectly normal space, `BaireCozeroSet α s ↔ IsBorelSigma (α + 1) s` for every ordinal
`α : Ordinal.{0}`. -/
theorem baireCozeroSet_iff_isBorelSigma_succ {α : Ordinal.{0}} {s : Set X} :
    BaireCozeroSet α s ↔ IsBorelSigma (α + 1) s :=
  baireCozeroSet_iff_isBorelSigma_succ_aux α s

/-- **Exact $\alpha + 1$ Borel--Baire bridge for $\boldsymbol{\Pi}^0_{\alpha + 1}$**: in a
perfectly normal space, `BaireZeroSet α s ↔ IsBorelPi (α + 1) s` for every ordinal
`α : Ordinal.{0}`. -/
theorem baireZeroSet_iff_isBorelPi_succ {α : Ordinal.{0}} {s : Set X} :
    BaireZeroSet α s ↔ IsBorelPi (α + 1) s := by
  rw [← baireCozeroSet_compl_iff, baireCozeroSet_iff_isBorelSigma_succ, isBorelPi_iff]

/-- **Exact $\alpha + 1$ Borel--Baire bridge for $\boldsymbol{\Delta}^0_{\alpha + 1}$**: in a
perfectly normal space, `BaireAmbiguousSet α s ↔ IsBorelDelta (α + 1) s` for every ordinal
`α : Ordinal.{0}`. -/
theorem baireAmbiguousSet_iff_isBorelDelta_succ {α : Ordinal.{0}} {s : Set X} :
    BaireAmbiguousSet α s ↔ IsBorelDelta (α + 1) s := by
  rw [baireAmbiguousSet_iff, isBorelDelta_iff, baireZeroSet_iff_isBorelPi_succ,
    baireCozeroSet_iff_isBorelSigma_succ, and_comm]

private lemma isBorelDelta_biUnion_range_of_perfectlyNormal {β : Ordinal.{0}} (hβ : 1 ≤ β)
    {C : ℕ → Set X} (hC : ∀ i, IsBorelDelta β (C i)) (k : ℕ) :
    IsBorelDelta β (⋃ i ∈ Finset.range k, C i) := by
  induction k with
  | zero => simpa using IsBorelDelta.empty hβ
  | succ k ih =>
    rw [Finset.range_add_one, Finset.set_biUnion_insert, union_comm]
    exact ih.union_of_perfectlyNormal (hC k)

/-- **Kuratowski Separation for Boldface $\boldsymbol{\Pi}^0_\beta$**: in a perfectly normal
space, for every ordinal `2 ≤ β` (both successor and limit) and any disjoint sets `M, N` in
`IsBorelPi β`, there exists `H` in `IsBorelDelta β` such that `M ⊆ H` and `Disjoint N H`. -/
theorem exists_isBorelDelta_separating {β : Ordinal.{0}} (hβ : 2 ≤ β)
    {M N : Set X} (hM : IsBorelPi β M) (hN : IsBorelPi β N) (hMN : Disjoint M N) :
    ∃ H : Set X, IsBorelDelta β H ∧ M ⊆ H ∧ Disjoint N H := by
  classical
  have h1β : 1 < β := lt_of_lt_of_le one_lt_two hβ
  have hβ1 : 1 ≤ β := h1β.le
  obtain ⟨η, A, hA, hMeq⟩ :=
    (isBorelPi_iff.mp hM).exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal h1β
  obtain ⟨θ, B, hB, hNeq⟩ :=
    (isBorelPi_iff.mp hN).exists_eq_iUnion_isBorelPi_lt_of_perfectlyNormal h1β
  have hAδ (m : ℕ) : IsBorelDelta β (A m) :=
    (hA m).2.2.isBorelDelta_of_lt (hA m).1 (hA m).2.1
  have hBδ (m : ℕ) : IsBorelDelta β (B m) :=
    (hB m).2.2.isBorelDelta_of_lt (hB m).1 (hB m).2.1
  let U : Set X := ⋃ m : ℕ, (A m \ ⋃ k ∈ Finset.range (m + 1), B k)
  let V : Set X := ⋃ m : ℕ, (B m \ ⋃ k ∈ Finset.range m, A k)
  have hUσ : IsBorelSigma β U := IsBorelSigma.iUnion fun m ↦
    ((hAδ m).sdiff_of_perfectlyNormal
      (isBorelDelta_biUnion_range_of_perfectlyNormal hβ1 hBδ (m + 1))).isBorelSigma
  have hVσ : IsBorelSigma β V := IsBorelSigma.iUnion fun m ↦
    ((hBδ m).sdiff_of_perfectlyNormal
      (isBorelDelta_biUnion_range_of_perfectlyNormal hβ1 hAδ m)).isBorelSigma
  have hdisj : Disjoint U V := by
    rw [disjoint_left]
    rintro x hxU hxV
    obtain ⟨m, hxAm, hxBm⟩ := mem_iUnion.mp hxU
    obtain ⟨n, hxBn, hxAn⟩ := mem_iUnion.mp hxV
    rcases le_or_gt n m with hnm | hmn
    · exact hxBm (mem_iUnion₂.mpr ⟨n, Finset.mem_range.mpr (Nat.lt_succ_of_le hnm), hxBn⟩)
    · exact hxAn (mem_iUnion₂.mpr ⟨m, Finset.mem_range.mpr hmn, hxAm⟩)
  have hcov : U ∪ V = Set.univ := by
    refine eq_univ_of_forall fun x ↦ ?_
    have huniv : Mᶜ ∪ Nᶜ = Set.univ := by rw [← compl_inter, hMN.inter_eq, compl_empty]
    have hxMN : x ∈ Mᶜ ∪ Nᶜ := huniv.ge (mem_univ x)
    rw [hMeq, hNeq] at hxMN
    have hex : ∃ n : ℕ, x ∈ A n ∨ x ∈ B n := by
      rcases hxMN with hxA | hxB
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hxA; exact ⟨n, Or.inl hn⟩
      · obtain ⟨n, hn⟩ := mem_iUnion.mp hxB; exact ⟨n, Or.inr hn⟩
    let n₀ := Nat.find hex
    have hspec : x ∈ A n₀ ∨ x ∈ B n₀ := Nat.find_spec hex
    have hmin (k : ℕ) (hk : k < n₀) : x ∉ A k ∧ x ∉ B k := by
      simpa [not_or] using Nat.find_min hex hk
    by_cases hxBn₀ : x ∈ B n₀
    · refine Or.inr (mem_iUnion.mpr ⟨n₀, hxBn₀, fun hk ↦ ?_⟩)
      obtain ⟨k, hkr, hxAk⟩ := mem_iUnion₂.mp hk
      exact (hmin k (Finset.mem_range.mp hkr)).1 hxAk
    · refine Or.inl (mem_iUnion.mpr ⟨n₀, hspec.resolve_right hxBn₀, fun hk ↦ ?_⟩)
      obtain ⟨k, hkr, hxBk⟩ := mem_iUnion₂.mp hk
      rcases lt_or_eq_of_le (Nat.lt_succ_iff.mp (Finset.mem_range.mp hkr)) with hlt | rfl
      · exact (hmin k hlt).2 hxBk
      · exact hxBn₀ hxBk
  have hVcompl : Vᶜ = U := by
    ext x
    simp only [mem_compl_iff]
    refine ⟨fun hxV ↦ ?_, fun hxU hxV ↦ disjoint_left.mp hdisj hxU hxV⟩
    rcases (mem_union x U V).mp (hcov.ge (mem_univ x)) with hxU | hxV'
    · exact hxU
    · exact (hxV hxV').elim
  have hVπ : IsBorelPi β V := by rw [isBorelPi_iff, hVcompl]; exact hUσ
  have hMV : M ⊆ V := by
    intro x hxM
    by_contra hxV
    have hxU : x ∈ U := by rw [← hVcompl]; exact hxV
    obtain ⟨m, hxAm, -⟩ := mem_iUnion.mp hxU
    have hxMc : x ∈ Mᶜ := by rw [hMeq]; exact mem_iUnion.mpr ⟨m, hxAm⟩
    exact hxMc hxM
  have hNV : Disjoint N V := by
    rw [disjoint_left]
    intro x hxN hxV
    obtain ⟨m, hxBm, -⟩ := mem_iUnion.mp hxV
    have hxNc : x ∈ Nᶜ := by rw [hNeq]; exact mem_iUnion.mpr ⟨m, hxBm⟩
    exact hxNc hxN
  exact ⟨V, ⟨hVσ, hVπ⟩, hMV, hNV⟩

/-- **Subspace transfer for `BaireZeroSet α`**: in a perfectly normal space, if `A` belongs to
`BaireZeroSet α` in `X`, `M ⊆ A`, and `Subtype.val ⁻¹' M` belongs to `BaireZeroSet α` in the
subspace `A`, then `M` belongs to `BaireZeroSet α` in `X`. -/
theorem BaireZeroSet.of_perfectlyNormal_subtype {α : Ordinal.{0}} {A M : Set X}
    (hA : BaireZeroSet α A) (hMA : M ⊆ A)
    (hM : BaireZeroSet α (Subtype.val ⁻¹' M : Set A)) : BaireZeroSet α M := by
  have : PerfectlyNormalSpace A := Topology.IsInducing.subtypeVal.perfectlyNormalSpace
  rw [baireZeroSet_iff_isBorelPi_succ] at hA hM ⊢
  exact IsBorelPi.of_subtype hA hMA hM

/-- **Subspace transfer for `BaireCozeroSet α`**: in a perfectly normal space, if `A` belongs to
`BaireCozeroSet α` in `X`, `M ⊆ A`, and `Subtype.val ⁻¹' M` belongs to `BaireCozeroSet α` in the
subspace `A`, then `M` belongs to `BaireCozeroSet α` in `X`. -/
theorem BaireCozeroSet.of_perfectlyNormal_subtype {α : Ordinal.{0}} {A M : Set X}
    (hA : BaireCozeroSet α A) (hMA : M ⊆ A)
    (hM : BaireCozeroSet α (Subtype.val ⁻¹' M : Set A)) : BaireCozeroSet α M := by
  have : PerfectlyNormalSpace A := Topology.IsInducing.subtypeVal.perfectlyNormalSpace
  rw [baireCozeroSet_iff_isBorelSigma_succ] at hA hM ⊢
  exact IsBorelSigma.of_perfectlyNormal_subtype hA hMA hM

/-- **Subspace transfer for `BaireAmbiguousSet α`**: in a perfectly normal space, if `A` belongs to
`BaireAmbiguousSet α` in `X`, `M ⊆ A`, and `Subtype.val ⁻¹' M` belongs to `BaireAmbiguousSet α` in
the subspace `A`, then `M` belongs to `BaireAmbiguousSet α` in `X`. -/
theorem BaireAmbiguousSet.of_perfectlyNormal_subtype {α : Ordinal.{0}} {A M : Set X}
    (hA : BaireAmbiguousSet α A) (hMA : M ⊆ A)
    (hM : BaireAmbiguousSet α (Subtype.val ⁻¹' M : Set A)) : BaireAmbiguousSet α M :=
  ⟨hA.1.of_perfectlyNormal_subtype hMA hM.1, hA.2.of_perfectlyNormal_subtype hMA hM.2⟩

end Bridge

end TopologicalSpace
