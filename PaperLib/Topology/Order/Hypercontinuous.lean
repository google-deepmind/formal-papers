module

public import PaperLib.Topology.DomainTopology.CSpace
public import PaperLib.Topology.Order.ScottLawson
public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.Irreducible
public import Mathlib.Topology.Order.LowerUpperTopology
public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.Separation.Basic

/-!
# Hypercontinuous Preorders, $C$-Space Order Topologies, and Irreducible Closed Sets

This module builds on canonical $C$-spaces `TopologicalSpace.IsCSpace` (imported from
`PaperLib.Topology.DomainTopology.CSpace`) to establish retract permanence of $C$-spaces and
their principal-upper specialization characterization, introduce the upper-topology approximation
relation (`Order.UpperBelow`) and hypercontinuous preorders (`Order.IsHypercontinuous`), prove the
$C$-space characterizations of continuous and hypercontinuous posets via the Scott and upper
topologies alongside the GHK equivalence `Order.isHypercontinuous_tfae`, and establish the
four-way equivalence between irreducibility of closed sets, join-primality in
`TopologicalSpace.Closeds`, and meet-primality in `TopologicalSpace.Opens`.

## Main declarations

- `TopologicalSpace.IsCSpace.of_retract`,
  `TopologicalSpace.isCSpace_iff_exists_mem_interior_Ici`: retract permanence and specialization
  principal-upper-set characterization for `TopologicalSpace.IsCSpace`.
- `Topology.scott_le_upper`, `Order.UpperBelow`, `Order.upperBelow_def`, `Order.upperBelow_iff`,
  `Order.UpperBelow.le`, `Order.UpperBelow.mono`, `Order.UpperBelow.wayBelow`,
  `Order.IsHypercontinuous`, `Order.isHypercontinuous_iff`,
  `Order.IsHypercontinuous.toIsContinuousPreorder`: upper-topology comparison, upper-below
  approximation $x \prec y$, and hypercontinuous preorders.
- `Topology.IsScott.wayBelow_of_mem_interior_Ici`,
  `Topology.IsScott.isCSpace_iff_isContinuousPreorder`,
  `Topology.WithScott.isCSpace_iff_isContinuousPreorder`,
  `Topology.IsUpper.isCSpace_iff_isHypercontinuous`,
  `Topology.WithUpper.isCSpace_iff_isHypercontinuous`, `Order.isHypercontinuous_tfae`:
  topological characterizations of continuous and hypercontinuous posets.
- `TopologicalSpace.isIrreducible_isClosed_tfae`,
  `TopologicalSpace.Closeds.isIrreducible_tfae`: equivalence between irreducibility of a closed
  set, `SupPrime` in `Closeds X`, `InfPrime` of its complement in `Opens X`, and the nonempty
  open-intersection property.
- `Order.isHypercontinuous_of_completeLinearOrder`, `Order.isHypercontinuous_unitInterval`,
  `Order.isHypercontinuous_bool`, `Order.isHypercontinuous_set_nat`,
  `Topology.isCSpace_withUpper_unitInterval`, `Topology.not_isCSpace_cofinite_nat`: concrete
  `[Nontrivial]` positive and negative witnesses.

## References

* Yinglong Song, Jinbo Yang, *Strongly Continuous Domains*, arXiv:2211.07163 (2022) (source
  licensed under CC BY 4.0).
-/

public section

open Set Filter TopologicalSpace
open scoped Topology

/-! ### 1. Retract Permanence and Specialization Cone Form of $C$-Spaces -/

namespace TopologicalSpace

section CSpaceExtensions

/-- **Retract permanence of $C$-spaces**: any topological retract of a $C$-space is a $C$-space. -/
theorem IsCSpace.of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : IsCSpace X) {f : X → Y} {g : Y → X} (hf : Continuous f) (hg : Continuous g)
    (hfg : Function.LeftInverse f g) : IsCSpace Y where
  exists_mem_interior y U hU hy := by
    have hpre : IsOpen (f ⁻¹' U) := hU.preimage hf
    have hgy : g y ∈ f ⁻¹' U := by
      change f (g y) ∈ U
      simpa only [hfg y] using hy
    obtain ⟨u, huU, hgy_int⟩ := hX.exists_mem_interior hpre hgy
    refine ⟨f u, huU, mem_interior.mpr ⟨g ⁻¹' interior {z : X | z ⤳ u}, ?_,
      isOpen_interior.preimage hg, hgy_int⟩⟩
    intro w hw
    have hgw : g w ⤳ u := interior_subset hw
    change w ⤳ f u
    simpa only [hfg w] using hgw.map hf

/-- In a preordered topological space whose singleton closures equal principal downsets
`closure {z} = Set.Iic z`, the specialization upper cone `{z | z ⤳ y}` equals `Set.Ici y`, so
`TopologicalSpace.IsCSpace X` says every `x ∈ U` (for `U` open) admits `y ∈ U` with
`x ∈ interior (Set.Ici y)`. -/
theorem isCSpace_iff_exists_mem_interior_Ici {X : Type*} [Preorder X] [TopologicalSpace X]
    (hcl : ∀ z : X, closure ({z} : Set X) = Iic z) :
    IsCSpace X ↔
      ∀ ⦃x : X⦄ ⦃U : Set X⦄, IsOpen U → x ∈ U → ∃ y ∈ U, x ∈ interior (Ici y) := by
  have hcone : ∀ y : X, {z : X | z ⤳ y} = Ici y := by
    intro y
    ext z
    simp only [mem_ofPred_eq, specializes_iff_mem_closure, hcl z, mem_Iic, mem_Ici]
  simp only [isCSpace_iff, hcone]

end CSpaceExtensions

end TopologicalSpace

/-! ### 2. Upper-Topology Approximation and Hypercontinuous Preorders -/

namespace Topology

/-- On any preorder `P`, the Scott topology `Topology.scott P Set.univ` is finer than the upper
topology `Topology.upper P` (`scott P Set.univ ≤ upper P`, i.e., every upper-open set is
Scott-open). -/
theorem scott_le_upper (P : Type*) [Preorder P] :
    scott P univ ≤ upper P := by
  rw [upper, le_generateFrom_iff_subset_isOpen]
  rintro _ ⟨a, rfl⟩
  exact (@isClosed_Iic (WithScott P) _ _ _ a).isOpen_compl

end Topology

namespace Order

section UpperBelow

variable {P : Type*} [Preorder P]

/-- In a preorder `P`, `x` is *upper-below* `y` (`Order.UpperBelow x y`, written $x \prec y$) if
`y` belongs to the interior of `Set.Ici x` in the upper topology `Topology.upper P`. -/
def UpperBelow (x y : P) : Prop :=
  y ∈ @interior P (Topology.upper P) (Ici x)

/-- Unfolding equation for `Order.UpperBelow`. -/
theorem upperBelow_def (x y : P) :
    UpperBelow x y = (y ∈ @interior P (Topology.upper P) (Ici x)) := by
  rfl

/-- Characterization of `Order.UpperBelow x y` via existence of an upper-open neighborhood of `y`
contained in `Set.Ici x`. -/
@[grind =]
theorem upperBelow_iff {x y : P} :
    UpperBelow x y ↔ ∃ U : Set P, IsOpen[Topology.upper P] U ∧ y ∈ U ∧ U ⊆ Ici x := by
  change y ∈ @interior P (Topology.upper P) (Ici x) ↔ _
  rw [@mem_interior P (Topology.upper P)]
  exact ⟨fun ⟨U, hsub, hU, hyU⟩ ↦ ⟨U, hU, hyU, hsub⟩,
    fun ⟨U, hU, hyU, hsub⟩ ↦ ⟨U, hsub, hU, hyU⟩⟩

/-- In any preorder `P`, `Order.UpperBelow x y` implies `x ≤ y`. -/
theorem UpperBelow.le {x y : P} (h : UpperBelow x y) : x ≤ y := by
  obtain ⟨U, _, hyU, hsub⟩ := upperBelow_iff.mp h
  exact hsub hyU

/-- `Order.UpperBelow` is antitone in its first argument and monotone in its second argument. -/
theorem UpperBelow.mono {x' x y y' : P} (hx : x' ≤ x) (hxy : UpperBelow x y) (hy : y ≤ y') :
    UpperBelow x' y' := by
  obtain ⟨U, hUopen, hyU, hsub⟩ := upperBelow_iff.mp hxy
  let _ : TopologicalSpace P := Topology.upper P
  have _ : Topology.IsUpper P := ⟨rfl⟩
  have hUup : IsUpperSet U := Topology.IsUpper.isUpperSet_of_isOpen hUopen
  exact upperBelow_iff.mpr ⟨U, hUopen, hUup hy hyU, hsub.trans (Ici_subset_Ici.mpr hx)⟩

/-- Every upper-below relation `Order.UpperBelow x y` implies `Order.WayBelow x y`. -/
theorem UpperBelow.wayBelow {x y : P} (h : UpperBelow x y) : WayBelow x y := by
  obtain ⟨U, hUopen, hyU, hsub⟩ := upperBelow_iff.mp h
  let tS : TopologicalSpace P := Topology.scott P univ
  have hIS : @Topology.IsScott P univ _ tS := ⟨rfl⟩
  have hUscott : IsOpen[tS] U := Topology.scott_le_upper P U hUopen
  have hUboth := (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P univ _ tS U hIS).mp
    hUscott
  have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
  intro D u hDne hDdir hDlub hyu
  obtain ⟨d, hdD, hdU⟩ := hUinacc hDne hDdir hDlub (hUboth.1 hyu hyU)
  exact ⟨d, hdD, hsub hdU⟩

end UpperBelow

/-- A preorder `P` is *hypercontinuous* if for every `a : P`, the upper-below set
`{x : P | UpperBelow x a}` is nonempty, upward-directed, and has `a` as a least upper bound. -/
class IsHypercontinuous (P : Type*) [Preorder P] : Prop where
  /-- Every element has at least one element upper-below it. -/
  nonempty_upperBelow : ∀ a : P, {x : P | UpperBelow x a}.Nonempty
  /-- The upper-below approximations of `a` are upward-directed. -/
  directedOn_upperBelow : ∀ a : P, DirectedOn (· ≤ ·) {x : P | UpperBelow x a}
  /-- Every element is a least upper bound of its upper-below approximations. -/
  isLUB_upperBelow : ∀ a : P, IsLUB {x : P | UpperBelow x a} a

/-- Unfolding characterization of `Order.IsHypercontinuous`. -/
@[grind =]
theorem isHypercontinuous_iff {P : Type*} [Preorder P] :
    IsHypercontinuous P ↔
      (∀ a : P, {x : P | UpperBelow x a}.Nonempty) ∧
        (∀ a : P, DirectedOn (· ≤ ·) {x : P | UpperBelow x a}) ∧
        (∀ a : P, IsLUB {x : P | UpperBelow x a} a) :=
  ⟨fun h ↦ ⟨h.nonempty_upperBelow, h.directedOn_upperBelow, h.isLUB_upperBelow⟩,
    fun ⟨h₁, h₂, h₃⟩ ↦ ⟨h₁, h₂, h₃⟩⟩

end Order

/-! ### 3. $C$-Space Characterizations of Continuous and Hypercontinuous Posets -/

namespace Topology

namespace IsScott

/-- In any preorder `P` equipped with the Scott topology, if `y ∈ interior (Set.Ici x)` then
`Order.WayBelow x y`. -/
theorem wayBelow_of_mem_interior_Ici {P : Type*} [Preorder P] [TopologicalSpace P]
    [IsScott P univ] {x y : P} (h : y ∈ interior (Ici x)) : Order.WayBelow x y := by
  obtain ⟨U, hsub, hUopen, hyU⟩ := mem_interior.mp h
  have hUboth := (isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hUopen
  have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
  intro D u hDne hDdir hDlub hyu
  obtain ⟨d, hdD, hdU⟩ := hUinacc hDne hDdir hDlub (hUboth.1 hyu hyU)
  exact ⟨d, hdD, hsub hdU⟩

/-- **Topological Characterization of Continuous Posets**: a partial order `P` equipped with its
Scott topology is a $C$-space if and only if `P` is a continuous preorder. -/
theorem isCSpace_iff_isContinuousPreorder {P : Type*} [PartialOrder P] [TopologicalSpace P]
    [IsScott P univ] : IsCSpace P ↔ Order.IsContinuousPreorder P := by
  rw [isCSpace_iff_exists_mem_interior_Ici (fun z ↦ closure_singleton (a := z))]
  constructor
  · intro hC
    refine ⟨fun a ↦ ?_, fun a x₁ hx₁ x₂ hx₂ ↦ ?_, fun a ↦ ⟨fun _ hx ↦ hx.le_of_preorder, ?_⟩⟩
    · obtain ⟨x, _, hxa⟩ := hC isOpen_univ (mem_univ a)
      exact ⟨x, wayBelow_of_mem_interior_Ici hxa⟩
    · have hDne : {x : P | a ∈ interior (Ici x)}.Nonempty := by
        obtain ⟨x, _, hxa⟩ := hC isOpen_univ (mem_univ a)
        exact ⟨x, hxa⟩
      have hDdir : DirectedOn (· ≤ ·) {x : P | a ∈ interior (Ici x)} := by
        intro u₁ hu₁ u₂ hu₂
        have hU : IsOpen (interior (Ici u₁) ∩ interior (Ici u₂)) :=
          isOpen_interior.inter isOpen_interior
        obtain ⟨w, ⟨hw₁, hw₂⟩, haw⟩ := hC hU ⟨hu₁, hu₂⟩
        exact ⟨w, haw, interior_subset hw₁, interior_subset hw₂⟩
      have hDlub : IsLUB {x : P | a ∈ interior (Ici x)} a := by
        refine ⟨fun x hx ↦ interior_subset hx, fun b hb ↦ ?_⟩
        by_contra hnot
        have hopen_b : IsOpen (Iic b)ᶜ := isClosed_Iic.isOpen_compl
        obtain ⟨x, hxb, hax⟩ := hC hopen_b hnot
        exact hxb (hb hax)
      obtain ⟨d₁, hd₁, hx₁d₁⟩ := (Order.wayBelow_iff.mp hx₁) a hDne hDdir hDlub le_rfl
      obtain ⟨d₂, hd₂, hx₂d₂⟩ := (Order.wayBelow_iff.mp hx₂) a hDne hDdir hDlub le_rfl
      obtain ⟨d, hd, hd₁d, hd₂d⟩ := hDdir d₁ hd₁ d₂ hd₂
      exact ⟨d, wayBelow_of_mem_interior_Ici hd, hx₁d₁.trans hd₁d, hx₂d₂.trans hd₂d⟩
    · intro b hb
      by_contra hnot
      have hopen_b : IsOpen (Iic b)ᶜ := isClosed_Iic.isOpen_compl
      obtain ⟨x, hxb, hax⟩ := hC hopen_b hnot
      exact hxb (hb (wayBelow_of_mem_interior_Ici hax))
  · intro hcont a U hU ha
    have _ : Order.IsContinuousPreorder P := hcont
    obtain ⟨y, hyU, hya⟩ := (isOpen_iff_wayBelow.mp hU).2 a ha
    exact ⟨y, hyU, mem_interior.mpr
      ⟨Order.wayBelowIoi y, Order.wayBelowIoi_subset_Ici y, isOpen_wayBelowIoi y, hya⟩⟩

end IsScott

namespace WithScott

/-- `Topology.WithScott P` is a $C$-space if and only if the partial order `P` is continuous. -/
theorem isCSpace_iff_isContinuousPreorder {P : Type*} [PartialOrder P] :
    IsCSpace (WithScott P) ↔ Order.IsContinuousPreorder P :=
  IsScott.isCSpace_iff_isContinuousPreorder (P := WithScott P)

end WithScott

namespace IsUpper

/-- **Topological Characterization of Hypercontinuous Posets**: a partial order `P` equipped with
its upper topology is a $C$-space if and only if `P` is hypercontinuous. -/
theorem isCSpace_iff_isHypercontinuous {P : Type*} [PartialOrder P] [TopologicalSpace P]
    [IsUpper P] : IsCSpace P ↔ Order.IsHypercontinuous P := by
  have htop : ‹TopologicalSpace P› = upper P := topology_eq P
  rw [isCSpace_iff_exists_mem_interior_Ici (fun z ↦ closure_singleton z)]
  have hint : ∀ x y : P, y ∈ interior (Ici x) ↔ Order.UpperBelow x y := by
    intro x y
    rw [htop, Order.upperBelow_def]
  simp only [hint]
  constructor
  · intro hC
    refine ⟨fun a ↦ ?_, fun a x₁ hx₁ x₂ hx₂ ↦ ?_, fun a ↦ ⟨fun _ hx ↦ hx.le, fun b hb ↦ ?_⟩⟩
    · obtain ⟨x, _, hxa⟩ := hC isOpen_univ (mem_univ a)
      exact ⟨x, hxa⟩
    · have hU₁ : IsOpen (interior (Ici x₁)) := isOpen_interior
      have hU₂ : IsOpen (interior (Ici x₂)) := isOpen_interior
      have ha₁ : a ∈ interior (Ici x₁) := (hint x₁ a).mpr hx₁
      have ha₂ : a ∈ interior (Ici x₂) := (hint x₂ a).mpr hx₂
      obtain ⟨w, ⟨hw₁, hw₂⟩, haw⟩ := hC (hU₁.inter hU₂) ⟨ha₁, ha₂⟩
      exact ⟨w, haw, interior_subset hw₁, interior_subset hw₂⟩
    · by_contra hnot
      obtain ⟨x, hxb, hax⟩ := hC isClosed_Iic.isOpen_compl hnot
      exact hxb (hb hax)
  · intro hhyp a U hU ha
    have hbasis := (IsUpper.isTopologicalBasis (α := P)).isOpen_iff.mp hU a ha
    obtain ⟨B, ⟨F, hFfin, rfl⟩, haB, hBU⟩ := hbasis
    have hnotle : ∀ b ∈ F, ¬ a ≤ b := by
      intro b hbF hab
      exact haB (subset_lowerClosure hbF |> fun h ↦ (lowerClosure F).lower hab h)
    have hex : ∀ b ∈ F, ∃ x : P, Order.UpperBelow x a ∧ ¬ x ≤ b := by
      intro b hbF
      by_contra! hall
      exact hnotle b hbF ((hhyp.isLUB_upperBelow a).2 hall)
    have hFex : ∀ (G : Set P), G.Finite → (∀ b ∈ G, ∃ x : P, Order.UpperBelow x a ∧ ¬ x ≤ b) →
        ∃ y : P, Order.UpperBelow y a ∧ ∀ b ∈ G, ¬ y ≤ b := by
      intro G hGfin
      refine Set.Finite.induction_on (motive := fun G _ ↦
        (∀ b ∈ G, ∃ x : P, Order.UpperBelow x a ∧ ¬ x ≤ b) →
          ∃ y : P, Order.UpperBelow y a ∧ ∀ b ∈ G, ¬ y ≤ b) G hGfin ?_ ?_
      · intro _
        obtain ⟨y, hya⟩ := hhyp.nonempty_upperBelow a
        exact ⟨y, hya, fun _ h ↦ h.elim⟩
      · intro b₀ G' _ _ ih hG
        obtain ⟨y₁, hy₁a, hy₁G'⟩ := ih (fun b hb ↦ hG b (mem_insert_of_mem b₀ hb))
        obtain ⟨y₂, hy₂a, hy₂b₀⟩ := hG b₀ (mem_insert b₀ G')
        obtain ⟨y, hya, hy₁y, hy₂y⟩ := hhyp.directedOn_upperBelow a y₁ hy₁a y₂ hy₂a
        refine ⟨y, hya, fun b hb ↦ ?_⟩
        rcases mem_insert_iff.mp hb with rfl | hbG'
        · exact fun hyb₀ ↦ hy₂b₀ (hy₂y.trans hyb₀)
        · exact fun hyb ↦ hy₁G' b hbG' (hy₁y.trans hyb)
    obtain ⟨y, hya, hyF⟩ := hFex F hFfin hex
    have hyB : y ∈ (lowerClosure F : Set P)ᶜ := by
      intro hylow
      obtain ⟨b, hbF, hyb⟩ := mem_lowerClosure.mp hylow
      exact hyF b hbF hyb
    exact ⟨y, hBU hyB, hya⟩

end IsUpper

namespace WithUpper

/-- `Topology.WithUpper P` is a $C$-space if and only if the partial order `P` is
hypercontinuous. -/
theorem isCSpace_iff_isHypercontinuous {P : Type*} [PartialOrder P] :
    IsCSpace (WithUpper P) ↔ Order.IsHypercontinuous P :=
  IsUpper.isCSpace_iff_isHypercontinuous (P := WithUpper P)

end WithUpper

end Topology

namespace Order

section HypercontinuousTFAE

/-- Every hypercontinuous partial order is a continuous preorder. -/
theorem IsHypercontinuous.toIsContinuousPreorder {P : Type*} [PartialOrder P]
    (h : IsHypercontinuous P) : IsContinuousPreorder P := by
  have hCS : IsCSpace (Topology.WithScott P) := by
    rw [isCSpace_iff_exists_mem_interior_Ici
      (fun z ↦ Topology.IsScott.closure_singleton (a := z))]
    intro a U hU ha
    have hUboth :=
      (Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ)).mp hU
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    obtain ⟨y, hya, hyU⟩ :=
      hUinacc (h.nonempty_upperBelow a) (h.directedOn_upperBelow a) (h.isLUB_upperBelow a) ha
    obtain ⟨V, hVopen, haV, hVsub⟩ := upperBelow_iff.mp hya
    exact ⟨y, hyU, mem_interior.mpr
      ⟨Topology.WithScott.ofScott ⁻¹' V, hVsub, Topology.scott_le_upper P V hVopen, haV⟩⟩
  exact Topology.WithScott.isCSpace_iff_isContinuousPreorder.mp hCS

/-- **Characterization of Hypercontinuous Posets**: for any partial order `P`, the following are
equivalent:
1. `P` is hypercontinuous (`Order.IsHypercontinuous P`);
2. `P` is continuous (`Order.IsContinuousPreorder P`) and
   `Order.WayBelow x y ↔ Order.UpperBelow x y` for all `x, y : P`;
3. `P` is continuous (`Order.IsContinuousPreorder P`) and the upper topology coincides with the
   Scott topology (`Topology.upper P = Topology.scott P Set.univ`). -/
theorem isHypercontinuous_tfae (P : Type*) [PartialOrder P] :
    List.TFAE
      [IsHypercontinuous P,
       IsContinuousPreorder P ∧ (∀ x y : P, WayBelow x y ↔ UpperBelow x y),
       IsContinuousPreorder P ∧ Topology.upper P = Topology.scott P univ] := by
  tfae_have 1 → 3 := fun hhyp ↦ by
    have hcont : IsContinuousPreorder P := hhyp.toIsContinuousPreorder
    refine ⟨hcont, le_antisymm ?_ (Topology.scott_le_upper P)⟩
    intro U hUscott
    let tS : TopologicalSpace P := Topology.scott P univ
    have hIS : @Topology.IsScott P univ _ tS := ⟨rfl⟩
    have hUboth :=
      (@Topology.IsScott.isOpen_iff_isUpperSet_and_dirSupInaccOn P univ _ tS U hIS).mp hUscott
    have hUinacc : DirSupInacc U := dirSupInaccOn_univ.mp hUboth.2
    rw [@isOpen_iff_mem_nhds P (Topology.upper P)]
    intro a haU
    obtain ⟨x, hxa, hxU⟩ :=
      hUinacc (hhyp.nonempty_upperBelow a) (hhyp.directedOn_upperBelow a)
        (hhyp.isLUB_upperBelow a) haU
    obtain ⟨V, hVopen, haV, hVsub⟩ := upperBelow_iff.mp hxa
    exact @Filter.mem_of_superset P (@nhds P (Topology.upper P) a) V U
      (@IsOpen.mem_nhds P (Topology.upper P) a V hVopen haV)
      (hVsub.trans (hUboth.1.Ici_subset hxU))
  tfae_have 3 → 2 := fun ⟨hcont, htop⟩ ↦ by
    refine ⟨hcont, fun x y ↦ ⟨fun hxy ↦ ?_, UpperBelow.wayBelow⟩⟩
    have _ : IsContinuousPreorder P := hcont
    let tS : TopologicalSpace P := Topology.scott P univ
    have hIS : @Topology.IsScott P univ _ tS := ⟨rfl⟩
    have hopen : IsOpen[Topology.scott P univ] (wayBelowIoi x) :=
      @Topology.IsScott.isOpen_wayBelowIoi P _ tS hIS hcont x
    rw [← htop] at hopen
    exact upperBelow_iff.mpr ⟨wayBelowIoi x, hopen, hxy, wayBelowIoi_subset_Ici x⟩
  tfae_have 2 → 1 := fun ⟨hcont, heq⟩ ↦ by
    have hset : ∀ a : P, {x : P | UpperBelow x a} = {x : P | WayBelow x a} := by
      intro a
      ext x
      exact (heq x a).symm
    refine ⟨fun a ↦ ?_, fun a ↦ ?_, fun a ↦ ?_⟩
    · rw [hset a]; exact hcont.nonempty_wayBelow a
    · rw [hset a]; exact hcont.directedOn_wayBelow a
    · rw [hset a]; exact hcont.isLUB_wayBelow a
  tfae_finish

end HypercontinuousTFAE

end Order

/-! ### 4. Irreducible Closed Sets, Join-Prime Closeds, and Meet-Prime Opens -/

namespace TopologicalSpace

/-- **Characterization of Irreducible Closed Sets**: for a closed subset `A` of a topological space
`X`, the following four conditions are equivalent:
1. `IsIrreducible (A : Set X)`;
2. `A` is join-prime (`SupPrime A`) in `TopologicalSpace.Closeds X`;
3. `A.compl` is meet-prime (`InfPrime A.compl`) in `TopologicalSpace.Opens X`;
4. `A` is nonempty and meets the intersection of any two open sets that each meet `A`. -/
theorem Closeds.isIrreducible_tfae {X : Type*} [TopologicalSpace X] (A : Closeds X) :
    List.TFAE
      [IsIrreducible (A : Set X),
       SupPrime A,
       InfPrime A.compl,
       (A : Set X).Nonempty ∧
         ∀ U V : Set X, IsOpen U → IsOpen V →
           (U ∩ A).Nonempty → (V ∩ A).Nonempty → (U ∩ V ∩ A).Nonempty] := by
  tfae_have 1 → 2 := fun hIrr ↦ by
    refine ⟨fun hmin ↦ Closeds.coe_nonempty.mp hIrr.nonempty (hmin.eq_bot), fun B C hle ↦ ?_⟩
    exact isPreirreducible_iff_isClosed_union_isClosed.mp hIrr.isPreirreducible
      (B : Set X) (C : Set X) B.isClosed C.isClosed hle
  tfae_have 2 → 3 := fun hSp ↦ by
    refine ⟨fun hmax ↦ hSp.1 ?_, fun U V hle ↦ ?_⟩
    · intro B hBA
      have htop : A.compl = ⊤ := isMax_iff_eq_top.mp hmax
      have hbot : A = ⊥ := by
        ext x
        have hx : x ∈ A.compl := htop ▸ trivial
        exact ⟨fun hxA ↦ hx hxA, False.elim⟩
      simpa only [hbot] using bot_le (a := B)
    · have hle' : A ≤ U.compl ⊔ V.compl := by
        intro x hxA
        by_contra hnot
        have hxU : x ∈ U := Classical.not_not.mp fun h ↦ hnot (Or.inl h)
        have hxV : x ∈ V := Classical.not_not.mp fun h ↦ hnot (Or.inr h)
        exact hle ⟨hxU, hxV⟩ hxA
      rcases hSp.2 hle' with hAU | hAV
      · left
        intro x hxU hxA
        exact hAU hxA hxU
      · right
        intro x hxV hxA
        exact hAV hxA hxV
  tfae_have 3 → 4 := fun hIp ↦ by
    refine ⟨Closeds.coe_nonempty.mpr fun hbot ↦ hIp.1 ?_, fun U V hU hV hUA hVA ↦ ?_⟩
    · rw [isMax_iff_eq_top]
      ext x
      simp [hbot]
    · by_contra hUV
      rw [Set.not_nonempty_iff_eq_empty] at hUV
      have hle : (⟨U, hU⟩ : Opens X) ⊓ ⟨V, hV⟩ ≤ A.compl := by
        intro x ⟨hxU, hxV⟩ hxA
        have hx : x ∈ U ∩ V ∩ (A : Set X) := ⟨⟨hxU, hxV⟩, hxA⟩
        rw [hUV] at hx
        exact hx
      rcases hIp.2 hle with hUle | hVle
      · obtain ⟨x, hxU, hxA⟩ := hUA
        exact hUle hxU hxA
      · obtain ⟨x, hxV, hxA⟩ := hVA
        exact hVle hxV hxA
  tfae_have 4 → 1 := fun ⟨hne, hinter⟩ ↦ by
    refine ⟨hne, fun U V hU hV hAU hAV ↦ ?_⟩
    rw [inter_comm] at hAU hAV
    obtain ⟨x, ⟨hxU, hxV⟩, hxA⟩ := hinter U V hU hV hAU hAV
    exact ⟨x, hxA, hxU, hxV⟩
  tfae_finish

/-- Set-level formulation of `TopologicalSpace.Closeds.isIrreducible_tfae` for a closed subset
`A : Set X`. -/
theorem isIrreducible_isClosed_tfae {X : Type*} [TopologicalSpace X] {A : Set X}
    (hA : IsClosed A) :
    List.TFAE
      [IsIrreducible A,
       SupPrime (⟨A, hA⟩ : Closeds X),
       InfPrime (⟨A, hA⟩ : Closeds X).compl,
       A.Nonempty ∧
         ∀ U V : Set X, IsOpen U → IsOpen V →
           (U ∩ A).Nonempty → (V ∩ A).Nonempty → (U ∩ V ∩ A).Nonempty] :=
  Closeds.isIrreducible_tfae ⟨A, hA⟩

end TopologicalSpace

/-! ### 5. Concrete Positive and Negative Witnesses -/

namespace Order

section PositiveHypercontinuousWitnesses

/-- Every complete linear order is hypercontinuous (`Order.IsHypercontinuous`), because its upper
topology coincides with its Scott topology and every complete linear order is continuous. -/
theorem isHypercontinuous_of_completeLinearOrder (α : Type*) [CompleteLinearOrder α] :
    IsHypercontinuous α := by
  have hiff : IsHypercontinuous α ↔
      IsContinuousPreorder α ∧ Topology.upper α = Topology.scott α univ :=
    (isHypercontinuous_tfae α).out 1 3
  exact hiff.mpr
    ⟨inferInstance, (Topology.IsScott.scott_eq_upper_of_completeLinearOrder (α := α)).symm⟩

/-- Positive `[Nontrivial]` witness: the compact real unit interval `Set.Icc (0 : ℝ) 1` is
hypercontinuous. -/
theorem isHypercontinuous_unitInterval : IsHypercontinuous (Set.Icc (0 : ℝ) 1) :=
  isHypercontinuous_of_completeLinearOrder (Set.Icc (0 : ℝ) 1)

/-- Positive `[Nontrivial]` witness: `Bool` is hypercontinuous. -/
theorem isHypercontinuous_bool : IsHypercontinuous Bool :=
  isHypercontinuous_of_completeLinearOrder Bool

/-- Positive `[Nontrivial]` witness: the power set `Set ℕ` is hypercontinuous (for every finite
subset `F ⊆ A`, `Set.Ici F` is upper-open as the finite intersection of `(Iic {n}ᶜ)ᶜ` for
`n ∈ F`). -/
theorem isHypercontinuous_set_nat : IsHypercontinuous (Set ℕ) := by
  have hfin_ub : ∀ {F A : Set ℕ}, F.Finite → F ⊆ A → UpperBelow F A := by
    intro F A hFfin hFA
    refine upperBelow_iff.mpr ⟨Ici F, ?_, hFA, Subset.rfl⟩
    have hIci : (Ici F : Set (Set ℕ)) = ⋂ n ∈ F, (Iic ({n}ᶜ : Set ℕ))ᶜ := by
      ext B
      simp only [mem_Ici, mem_iInter, mem_compl_iff, mem_Iic, subset_def]
      constructor
      · intro hFB n hnF hB
        exact hB n (hFB n hnF) rfl
      · intro h n hnF
        by_contra hnB
        exact h n hnF fun x hxB hx ↦ hnB (hx ▸ hxB)
    rw [hIci]
    let _ : TopologicalSpace (Set ℕ) := Topology.upper (Set ℕ)
    have _ : Topology.IsUpper (Set ℕ) := ⟨rfl⟩
    exact hFfin.isOpen_biInter fun n _ ↦ isClosed_Iic.isOpen_compl
  refine ⟨fun A ↦ ⟨∅, hfin_ub finite_empty (empty_subset A)⟩, fun A B₁ hB₁ B₂ hB₂ ↦ ?_,
    fun A ↦ ⟨fun _ h ↦ h.le, fun C hC n hnA ↦ ?_⟩⟩
  · obtain ⟨U₁, hU₁, hAU₁, hsub₁⟩ := upperBelow_iff.mp hB₁
    obtain ⟨U₂, hU₂, hAU₂, hsub₂⟩ := upperBelow_iff.mp hB₂
    refine ⟨B₁ ∪ B₂, upperBelow_iff.mpr ⟨U₁ ∩ U₂, ?_, ⟨hAU₁, hAU₂⟩, ?_⟩,
      subset_union_left, subset_union_right⟩
    · exact @IsOpen.inter (Set ℕ) (Topology.upper (Set ℕ)) U₁ U₂ hU₁ hU₂
    · intro X ⟨hX₁, hX₂⟩
      exact union_subset (hsub₁ hX₁) (hsub₂ hX₂)
  · exact hC (hfin_ub (finite_singleton n) (singleton_subset_iff.mpr hnA)) (mem_singleton n)

end PositiveHypercontinuousWitnesses

end Order

namespace Topology

section CSpaceWitnesses

/-- Positive `[Nontrivial]` witness: `Topology.WithUpper (Set.Icc (0 : ℝ) 1)` is a $C$-space. -/
theorem isCSpace_withUpper_unitInterval : IsCSpace (WithUpper (Set.Icc (0 : ℝ) 1)) :=
  WithUpper.isCSpace_iff_isHypercontinuous.mpr Order.isHypercontinuous_unitInterval

/-- Negative `[Nontrivial]` witness: `CofiniteTopology ℕ` is a $T_1$ space that is not a $C$-space
(its specialization preorder is equality, yet singletons have empty interior). -/
theorem not_isCSpace_cofinite_nat : ¬ IsCSpace (CofiniteTopology ℕ) := by
  intro h
  obtain ⟨y, _, h0int⟩ := @IsCSpace.exists_mem_interior (CofiniteTopology ℕ) _ h
    (CofiniteTopology.of 0) univ isOpen_univ trivial
  obtain ⟨U, hUsub, hUopen, h0U⟩ := mem_interior.mp h0int
  have hUsub_sing : U ⊆ {y} := fun z hz ↦ by
    have hzy : z ⤳ y := hUsub hz
    exact specializes_iff_eq.mp hzy
  have hUfin : U.Finite := (finite_singleton y).subset hUsub_sing
  have hUc_fin : Uᶜ.Finite := (CofiniteTopology.isOpen_iff.mp hUopen) ⟨CofiniteTopology.of 0, h0U⟩
  have huniv_fin : (univ : Set (CofiniteTopology ℕ)).Finite := by
    rw [← union_compl_self U]
    exact hUfin.union hUc_fin
  exact Set.infinite_univ (huniv_fin.preimage (CofiniteTopology.of.injective.injOn))

end CSpaceWitnesses

end Topology
