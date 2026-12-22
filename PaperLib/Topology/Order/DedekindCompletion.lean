module

public import PaperLib.Topology.Cardinal.Defs
public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Topology.Order.Completion
public import Mathlib.Topology.Order.Separable

import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Topology.Order.WithTop

/-!
# Dedekind Completion Topology, Subspace Order Criteria, and First Countability of LOTS

Reusable order-topological infrastructure for linearly ordered topological spaces (LOTS), subspaces
of LOTS, and Mathlib's canonical Dedekind--MacNeille completion `DedekindCut`:
1. Setwise strict order (`Set.LtSet`), comparability of disjoint convex sets, and open separation.
2. Exact subspace order topology criterion `OrderTopology.orderTopology_subtype_iff`, sufficient
   criteria for closed subspaces of conditionally complete LOTS and dense subspaces of densely
   ordered LOTS, counterexamples refuting folklore claims, and dense invariance of cellularity,
   the Suslin property, and separability.
3. Scoped order topology on `DedekindCut X` (`DedekindCutTopology`), embedding and density of
   `DedekindCut.principal`, dense-order equivalence, and cardinal-invariant preservation.
4. Universe-polymorphic `Ordinal.omega1ToTypeIso`, TFAE first-countability characterization for
   Dedekind-complete LOTS (`OrderTopology.firstCountableTopology_dedekindComplete_dense_tfae`),
   Suslin first countability, and sharpness witnesses on $\mathbb{R}$, $\omega_1$, and $\omega_1+1$.
-/

@[expose] public section

open Filter Set Topology TopologicalSpace Cardinal Ordinal OrderDual

namespace Set

section
variable {α : Type*} [LT α]

/-- Setwise strict order $A <_s B$: every element of $A$ is strictly below every element of $B$. -/
def LtSet (A B : Set α) : Prop := ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a < b

lemma ltSet_def (A B : Set α) : LtSet A B = ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a < b := rfl

@[simp, grind =] lemma ltSet_iff {A B : Set α} :
    LtSet A B ↔ ∀ ⦃a⦄, a ∈ A → ∀ ⦃b⦄, b ∈ B → a < b := Iff.rfl

lemma LtSet.lt {A B : Set α} (h : LtSet A B) {a b : α} (ha : a ∈ A) (hb : b ∈ B) : a < b := h ha hb

lemma LtSet.mono {A A' B B' : Set α} (h : LtSet A B) (hA : A' ⊆ A) (hB : B' ⊆ B) : LtSet A' B' :=
  fun _ ha _ hb ↦ h (hA ha) (hB hb)

lemma LtSet.empty_left (B : Set α) : LtSet (∅ : Set α) B := fun _ ha ↦ False.elim ha

lemma LtSet.empty_right (A : Set α) : LtSet A (∅ : Set α) := fun _ _ _ hb ↦ False.elim hb

lemma ltSet_singleton_left {a : α} {B : Set α} : LtSet {a} B ↔ ∀ ⦃b⦄, b ∈ B → a < b :=
  ⟨fun h _ hb ↦ h rfl hb, fun h _ ha _ hb ↦ ha ▸ h hb⟩

lemma ltSet_singleton_right {A : Set α} {b : α} : LtSet A {b} ↔ ∀ ⦃a⦄, a ∈ A → a < b :=
  ⟨fun h _ ha ↦ h ha rfl, fun h _ ha _ hb ↦ hb ▸ h ha⟩
end

section
variable {α : Type*} [Preorder α]
lemma LtSet.image_of_strictMono {β : Type*} [Preorder β] {f : α → β} (hf : StrictMono f)
    {A B : Set α} (h : LtSet A B) : LtSet (f '' A) (f '' B) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩; exact hf (h ha hb)

lemma LtSet.disjoint {A B : Set α} (h : LtSet A B) : Disjoint A B :=
  disjoint_left.mpr fun _ ha hb ↦ lt_irrefl _ (h ha hb)

lemma LtSet.trans {A B C : Set α} (hAB : LtSet A B) (hBC : LtSet B C) (hB : B.Nonempty) :
    LtSet A C := let ⟨_, hb⟩ := hB; fun _ ha _ hc ↦ (hAB ha hb).trans (hBC hb hc)

lemma LtSet.irrefl {A : Set α} (hA : A.Nonempty) : ¬ LtSet A A :=
  let ⟨a, ha⟩ := hA; fun h ↦ lt_irrefl a (h ha ha)

lemma LtSet.asymm {A B : Set α} (hA : A.Nonempty) (hB : B.Nonempty) (hAB : LtSet A B) :
    ¬ LtSet B A := fun hBA ↦ LtSet.irrefl hA (hAB.trans hBA hB)

lemma _root_.OrderIso.ltSet_image_iff {β : Type*} [Preorder β] (e : α ≃o β) {A B : Set α} :
    LtSet (e '' A) (e '' B) ↔ LtSet A B :=
  ⟨fun h _ ha _ hb ↦ e.lt_iff_lt.mp (h (mem_image_of_mem e ha) (mem_image_of_mem e hb)),
   fun h ↦ h.image_of_strictMono e.strictMono⟩
end

/-- Disjoint order-convex (`Set.OrdConnected`) subsets of a linear order are `LtSet`-comparable. -/
theorem OrdConnected.ltSet_or_ltSet_of_disjoint {α : Type*} [LinearOrder α] {A B : Set α}
    (hA : A.OrdConnected) (hB : B.OrdConnected) (hd : Disjoint A B) : LtSet A B ∨ LtSet B A := by
  by_contra h; rw [not_or] at h; rcases h with ⟨hAB, hBA⟩
  simp only [ltSet_iff, not_forall, not_lt] at hAB hBA
  obtain ⟨a₁, ha₁, b₁, hb₁, hba₁⟩ := hAB; obtain ⟨b₂, hb₂, a₂, ha₂, hab₂⟩ := hBA
  have hlt₁ : b₁ < a₁ := lt_of_le_of_ne hba₁ fun heq ↦ disjoint_left.mp hd ha₁ (heq ▸ hb₁)
  have hlt₂ : a₂ < b₂ := lt_of_le_of_ne hab₂ fun heq ↦ disjoint_left.mp hd (heq ▸ ha₂) hb₂
  rcases le_total b₁ b₂ with h12 | h21
  · rcases le_or_gt a₂ b₁ with h2b | hb2
    · exact disjoint_left.mp hd (hA.out ha₂ ha₁ ⟨h2b, hlt₁.le⟩) hb₁
    · exact disjoint_left.mp hd ha₂ (hB.out hb₁ hb₂ ⟨hb2.le, hlt₂.le⟩)
  · exact disjoint_left.mp hd (hA.out ha₂ ha₁ ⟨hlt₂.le, h21.trans hlt₁.le⟩) hb₂

/-- In a LOTS, an open set containing $a < b$ contains nonempty open $I, J \subseteq U$ with
$I <_s J$. -/
theorem exists_nonempty_open_ltSet_of_pair {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {U : Set X} (hU : IsOpen U) {a b : X} (ha : a ∈ U) (hb : b ∈ U)
    (hab : a < b) :
    ∃ I J : Set X, IsOpen I ∧ IsOpen J ∧ I.Nonempty ∧ J.Nonempty ∧
      I ⊆ U ∧ J ⊆ U ∧ LtSet I J := by
  by_cases hmid : ∃ c : X, a < c ∧ c < b
  · obtain ⟨c, hac, hcb⟩ := hmid
    exact ⟨U ∩ Iio c, U ∩ Ioi c, hU.inter isOpen_Iio, hU.inter isOpen_Ioi,
      ⟨a, ha, hac⟩, ⟨b, hb, hcb⟩, inter_subset_left, inter_subset_left,
      fun _ hx _ hy ↦ hx.2.trans hy.2⟩
  · exact ⟨U ∩ Iio b, U ∩ Ioi a, hU.inter isOpen_Iio, hU.inter isOpen_Ioi,
      ⟨a, ha, hab⟩, ⟨b, hb, hab⟩, inter_subset_left, inter_subset_left, fun x hx _ hy ↦
        (le_of_not_gt fun hax ↦ hmid ⟨x, hax, hx.2⟩).trans_lt hy.2⟩

/-- Non-vacuity witness on $\mathbb{R}$: $(-\infty, 0) <_s (0, \infty)$. -/
theorem ltSet_Iio_Ioi_real : LtSet (Iio (0 : ℝ)) (Ioi 0) := fun _ ha _ hb ↦ ha.trans hb

/-- Non-tautology witness on $\mathbb{R}$: $(0, 2)$ is not setwise below $(1, 3)$. -/
theorem not_ltSet_Ioo_real : ¬ LtSet (Ioo (0 : ℝ) 2) (Ioo 1 3) :=
  fun h ↦ lt_irrefl (3 / 2 : ℝ) (h ⟨by norm_num, by norm_num⟩ ⟨by norm_num, by norm_num⟩)

end Set

section SubspaceOrderTopology

private lemma isOpen_preimage_Ioi_of_gap {X : Type*} [LinearOrder X] {S : Set X}
    (hgap : ∀ a ∉ S, (∃ y, IsLeast (S ∩ Ioi a) y) → (S ∩ Iio a).Nonempty →
      ∃ x, IsGreatest (S ∩ Iio a) x) (a : X) :
    @IsOpen ↥S (Preorder.topology ↥S) (Subtype.val ⁻¹' Ioi a) := by
  let : TopologicalSpace ↥S := Preorder.topology ↥S; have : OrderTopology ↥S := ⟨rfl⟩
  by_cases ha : a ∈ S
  · exact isOpen_Ioi (a := (⟨a, ha⟩ : ↥S))
  by_cases hmin : ∃ y, IsLeast (S ∩ Ioi a) y
  · rcases (S ∩ Iio a).eq_empty_or_nonempty with hemp | hne
    · convert isOpen_univ; ext z; simp only [mem_preimage, mem_Ioi, mem_univ, iff_true]
      exact (lt_trichotomy z.val a).elim
        (fun h ↦ (eq_empty_iff_forall_notMem.mp hemp z.val ⟨z.property, h⟩).elim)
        fun h ↦ h.elim (fun h ↦ (ha (h ▸ z.property)).elim) id
    · obtain ⟨x, hx⟩ := hgap a ha hmin hne
      convert isOpen_Ioi (a := (⟨x, hx.1.1⟩ : ↥S)); ext z
      refine ⟨fun hza ↦ hx.1.2.trans hza, fun hxz ↦ (lt_trichotomy z.val a).elim
        (fun h ↦ ((show x < z.val from hxz).not_ge (hx.2 ⟨z.property, h⟩)).elim)
        fun h ↦ h.elim (fun h ↦ (ha (h ▸ z.property)).elim) id⟩
  · convert isOpen_biUnion (s := (Subtype.val ⁻¹' Ioi a : Set ↥S))
      (f := fun w : ↥S ↦ Ioi w) fun _ _ ↦ isOpen_Ioi
    refine Subset.antisymm (fun z hz ↦ ?_) fun z hz ↦ by
      simp only [mem_iUnion, mem_Ioi] at hz; obtain ⟨_, hwa, hwz⟩ := hz; exact hwa.trans hwz
    have hnb : ¬ z.val ∈ lowerBounds (S ∩ Ioi a) := fun hlb ↦ hmin ⟨z.val, ⟨z.property, hz⟩, hlb⟩
    simp only [mem_lowerBounds, not_forall, not_le] at hnb; obtain ⟨w, hw, hwz⟩ := hnb
    exact mem_biUnion (show (⟨w, hw.1⟩ : ↥S) ∈ Subtype.val ⁻¹' Ioi a from hw.2) hwz

private lemma preorder_topology_dual {α : Type*} [LinearOrder α] :
    Preorder.topology αᵒᵈ = Preorder.topology α := by
  let : TopologicalSpace α := Preorder.topology α; have : OrderTopology α := ⟨rfl⟩
  exact (OrderTopology.topology_eq_generate_intervals (α := αᵒᵈ)).symm

private lemma continuous_orderIso_preorder {α β : Type*} [LinearOrder α] [LinearOrder β]
    (e : α ≃o β) : @Continuous α β (Preorder.topology α) (Preorder.topology β) e := by
  let : TopologicalSpace α := Preorder.topology α; have : OrderTopology α := ⟨rfl⟩
  let : TopologicalSpace β := Preorder.topology β; have : OrderTopology β := ⟨rfl⟩
  rw [OrderTopology.continuous_iff]; refine fun b ↦ ⟨?_, ?_⟩
  · convert isOpen_Ioi (a := e.symm b); ext x; exact e.symm_apply_lt.symm
  · convert isOpen_Iio (a := e.symm b); ext x; exact e.lt_symm_apply.symm

private def dualSubtypeOrderIso {X : Type*} [Preorder X] (S : Set X) :
    (↥S)ᵒᵈ ≃o ↥(ofDual ⁻¹' S : Set Xᵒᵈ) where
  toFun x := ⟨toDual (ofDual x).val, (ofDual x).property⟩
  invFun x := toDual ⟨ofDual x.val, x.property⟩
  left_inv _ := rfl; right_inv _ := rfl; map_rel_iff' := Iff.rfl

/-- Exact criterion for a subspace $S \subseteq X$ of a LOTS $X$ to inherit its intrinsic order
topology: at every $a \notin S$, if one side of $S \setminus \{a\}$ has an endpoint adjacent to $a$
and the other side is nonempty, then the other side also has an endpoint adjacent to $a$. -/
theorem OrderTopology.orderTopology_subtype_iff {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {S : Set X} :
    OrderTopology ↥S ↔
      (∀ a ∉ S, (∃ y, IsLeast (S ∩ Ioi a) y) → (S ∩ Iio a).Nonempty →
        ∃ x, IsGreatest (S ∩ Iio a) x) ∧
      (∀ a ∉ S, (∃ x, IsGreatest (S ∩ Iio a) x) → (S ∩ Ioi a).Nonempty →
        ∃ y, IsLeast (S ∩ Ioi a) y) := by
  refine ⟨fun hOT ↦ ⟨?_, ?_⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  · intro a ha ⟨y, hy⟩ ⟨x₀, hx₀⟩
    have hmem : (Subtype.val ⁻¹' Ioi a : Set ↥S) ∈ 𝓝[≤] (⟨y, hy.1.1⟩ : ↥S) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Ioi.preimage continuous_subtypeVal).mem_nhds hy.1.2)
    have hlt : ∃ u : ↥S, u < ⟨y, hy.1.1⟩ := ⟨⟨x₀, hx₀.1⟩, hx₀.2.trans hy.1.2⟩
    obtain ⟨z, hzy, hIoc⟩ := (nhdsLE_basis_of_exists_lt hlt).mem_iff.mp hmem
    have hza : z.val < a := (lt_trichotomy z.val a).elim id fun h ↦
      h.elim (fun h ↦ (ha (h ▸ z.property)).elim) fun h ↦ (hzy.not_ge (hy.2 ⟨z.property, h⟩)).elim
    exact ⟨z.val, ⟨z.property, hza⟩, fun w hw ↦ le_of_not_gt fun hzw ↦
      hw.2.not_gt (hIoc (show (⟨w, hw.1⟩ : ↥S) ∈ Ioc z ⟨y, hy.1.1⟩ from
        ⟨hzw, (hw.2.trans hy.1.2).le⟩))⟩
  · intro a ha ⟨x, hx⟩ ⟨y₀, hy₀⟩
    have hmem : (Subtype.val ⁻¹' Iio a : Set ↥S) ∈ 𝓝[≥] (⟨x, hx.1.1⟩ : ↥S) :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_Iio.preimage continuous_subtypeVal).mem_nhds hx.1.2)
    have hgt : ∃ u : ↥S, ⟨x, hx.1.1⟩ < u := ⟨⟨y₀, hy₀.1⟩, hx.1.2.trans hy₀.2⟩
    obtain ⟨z, hxz, hIco⟩ := (nhdsGE_basis_of_exists_gt hgt).mem_iff.mp hmem
    have haz : a < z.val :=
        (lt_trichotomy z.val a).elim (fun h ↦ (hxz.not_ge (hx.2 ⟨z.property, h⟩)).elim)
      fun h ↦ h.elim (fun h ↦ (ha (h ▸ z.property)).elim) id
    exact ⟨z.val, ⟨z.property, haz⟩, fun w hw ↦ le_of_not_gt fun hwz ↦
      hw.2.not_gt (hIco (show (⟨w, hw.1⟩ : ↥S) ∈ Ico ⟨x, hx.1.1⟩ z from
        ⟨(hx.1.2.trans hw.2).le, hwz⟩))⟩
  · refine ⟨le_antisymm (induced_topology_le_preorder fun {_ _} ↦ Iff.rfl) ?_⟩
    change Preorder.topology ↥S ≤ TopologicalSpace.induced (Subtype.val : ↥S → X) _
    rw [← continuous_iff_le_induced]
    let : TopologicalSpace ↥S := Preorder.topology ↥S; have : OrderTopology ↥S := ⟨rfl⟩
    rw [OrderTopology.continuous_iff]
    refine fun a ↦ ⟨isOpen_preimage_Ioi_of_gap hL a, ?_⟩
    have hdual : @IsOpen ↥(ofDual ⁻¹' S : Set Xᵒᵈ) (Preorder.topology _)
        (Subtype.val ⁻¹' Ioi (toDual a)) :=
      isOpen_preimage_Ioi_of_gap (X := Xᵒᵈ) (S := ofDual ⁻¹' S)
        (fun b hb ⟨x, hx⟩ ⟨w, hw⟩ ↦
          let ⟨y, hy⟩ := hR (ofDual b) hb ⟨ofDual x, hx.1, fun _ hz ↦ hx.2 hz⟩ ⟨ofDual w, hw⟩
          ⟨toDual y, hy.1, fun _ hz ↦ hy.2 hz⟩) (toDual a)
    exact preorder_topology_dual (α := ↥S) ▸
      @Continuous.isOpen_preimage (↥S)ᵒᵈ ↥(ofDual ⁻¹' S : Set Xᵒᵈ)
        (Preorder.topology _) (Preorder.topology _) _
        (continuous_orderIso_preorder (dualSubtypeOrderIso S)) _ hdual

/-- Every closed subset of a LOTS with the conditional LUB property inherits its order topology. -/
theorem IsClosed.orderTopology_subtype_of_isLUB {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] (hLUB : ∀ A : Set X, A.Nonempty → BddAbove A → ∃ s, IsLUB A s)
    {S : Set X} (hS : IsClosed S) : OrderTopology ↥S := by
  have hGLB : ∀ A : Set X, A.Nonempty → BddBelow A → ∃ i, IsGLB A i := fun A ⟨a₀, ha₀⟩ ⟨l₀, hl₀⟩ ↦
    let ⟨i, hi⟩ := hLUB (lowerBounds A) ⟨l₀, hl₀⟩ ⟨a₀, fun _ hb ↦ hb ha₀⟩
    ⟨i, fun _ ha ↦ hi.2 fun _ hb ↦ hb ha, fun _ hb ↦ hi.1 hb⟩
  refine OrderTopology.orderTopology_subtype_iff.mpr ⟨fun a ha _ hne ↦ ?_, fun a ha _ hne ↦ ?_⟩
  · obtain ⟨s, hs⟩ := hLUB (S ∩ Iio a) hne ⟨a, fun _ hx ↦ hx.2.le⟩
    have hsS : s ∈ S := hS.closure_eq ▸ closure_mono inter_subset_left (hs.mem_closure hne)
    exact ⟨s, ⟨hsS, lt_of_le_of_ne (hs.2 fun _ hx ↦ hx.2.le) fun heq ↦ ha (heq ▸ hsS)⟩, hs.1⟩
  · obtain ⟨t, ht⟩ := hGLB (S ∩ Ioi a) hne ⟨a, fun _ hx ↦ hx.2.le⟩
    have htS : t ∈ S := hS.closure_eq ▸ closure_mono inter_subset_left (ht.mem_closure hne)
    exact ⟨t, ⟨htS, lt_of_le_of_ne (ht.2 fun _ hx ↦ hx.2.le) fun heq ↦ ha (heq.symm ▸ htS)⟩, ht.1⟩

/-- Every closed subset $S$ of a conditionally complete LOTS $X$ inherits its order topology. -/
theorem IsClosed.orderTopology_subtype {X : Type*} [ConditionallyCompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {S : Set X} (hS : IsClosed S) : OrderTopology ↥S :=
  hS.orderTopology_subtype_of_isLUB fun _ hne hbdd ↦ ⟨_, isLUB_csSup hne hbdd⟩

/-- In a densely ordered LOTS $X$, every topologically dense subset $S$ is densely ordered. -/
theorem Dense.denselyOrdered_subtype {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [DenselyOrdered X] {S : Set X} (hS : Dense S) : DenselyOrdered ↥S :=
  ⟨fun x y hxy ↦ let ⟨z, hzI, hzS⟩ :=
    hS.inter_open_nonempty (Ioo x.val y.val) isOpen_Ioo (nonempty_Ioo.mpr hxy)
    ⟨⟨z, hzS⟩, hzI.1, hzI.2⟩⟩

/-- In a densely ordered LOTS $X$, every dense subset $S$ inherits its intrinsic order topology. -/
theorem Dense.orderTopology_subtype {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] [DenselyOrdered X] {S : Set X} (hS : Dense S) : OrderTopology ↥S :=
  induced_orderTopology Subtype.val Iff.rfl fun {_ _} hxy ↦
    let ⟨z, hzI, hzS⟩ := hS.inter_open_nonempty (Ioo _ _) isOpen_Ioo (nonempty_Ioo.mpr hxy)
    ⟨⟨z, hzS⟩, hzI⟩

/-- Counterexample: $\{q \in \mathbb{Q} \mid q \le 0 \lor q^2 < 2 \lor 2 \le q\}$ is closed in
$\mathbb{Q}$ yet fails `OrderTopology` (conditional completeness cannot be dropped). -/
theorem OrderTopology.not_orderTopology_subtype_closed_rat :
    ∃ S : Set ℚ, IsClosed S ∧ ¬ OrderTopology ↥S := by
  let S : Set ℚ := {q : ℚ | q ≤ 0 ∨ q ^ 2 < 2 ∨ 2 ≤ q}
  refine ⟨S, ?_, fun hOT ↦ ?_⟩
  · rw [← isOpen_compl_iff]
    have hEq : Sᶜ = Ioo (0 : ℚ) 2 ∩ (fun q : ℚ ↦ q ^ 2) ⁻¹' Ioi 2 := by
      ext q; simp only [mem_compl_iff, mem_ofPred_eq, S, not_or, not_le, not_lt, mem_inter_iff,
        mem_Ioo, mem_preimage, mem_Ioi]
      refine ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨⟨h1, h3⟩, lt_of_le_of_ne h2 fun hsq ↦
        irrational_sqrt_two ⟨q, ?_⟩⟩, fun ⟨⟨h1, h3⟩, h2⟩ ↦ ⟨h1, h2.le, h3⟩⟩
      rw [← Real.sqrt_sq (by exact_mod_cast h1.le : (0 : ℝ) ≤ q)]; congr 1; exact_mod_cast hsq.symm
    exact hEq ▸ isOpen_Ioo.inter (isOpen_Ioi.preimage (continuous_pow 2))
  · have hmin : IsLeast (S ∩ Ioi (3 / 2 : ℚ)) 2 := ⟨⟨Or.inr (Or.inr le_rfl), by norm_num⟩,
      fun x ⟨hxS, hxgt⟩ ↦ by
        have : (3 / 2 : ℚ) < x := hxgt
        rcases hxS with h | h | h <;> [linarith; nlinarith; exact h]⟩
    obtain ⟨m, hm⟩ := ((OrderTopology.orderTopology_subtype_iff (S := S)).mp hOT).1 (3 / 2)
      (by simp [S]; norm_num) ⟨2, hmin⟩ ⟨0, Or.inl le_rfl, by norm_num⟩
    have hm_lt : m < 3 / 2 := hm.1.2
    have h1 : (1 : ℚ) ≤ m := hm.2 ⟨Or.inr (Or.inl (by norm_num)), by norm_num⟩
    rcases hm.1.1 with hm0 | hm2 | hmge
    · linarith
    · let ε : ℚ := (2 - m ^ 2) / 5
      have hε : 0 < ε := by dsimp [ε]; linarith
      have hsq : (m + ε) ^ 2 < 2 := by
        have : ε * (2 * m + ε) < ε * 5 := mul_lt_mul_of_pos_left (by dsimp [ε]; nlinarith) hε
        nlinarith [show (m + ε) ^ 2 = m ^ 2 + ε * (2 * m + ε) by ring,
          show ε * 5 = 2 - m ^ 2 by dsimp [ε]; ring]
      linarith [hm.2 (show m + ε ∈ S ∩ Iio (3 / 2 : ℚ) from
        ⟨Or.inr (Or.inl hsq), show m + ε < 3 / 2 by nlinarith⟩)]
    · linarith

/-- Counterexample: $(-\infty, 0) \cup [1, \infty) \subseteq \mathbb{R}$ is densely ordered yet
fails `OrderTopology`. -/
theorem OrderTopology.not_orderTopology_subtype_denselyOrdered_real :
    ∃ S : Set ℝ, DenselyOrdered ↥S ∧ ¬ OrderTopology ↥S := by
  let S : Set ℝ := Iio (0 : ℝ) ∪ Ici 1
  refine ⟨S, ⟨fun x y hxy ↦ ?_⟩, fun hOT ↦ ?_⟩
  · have : x.val < y.val := hxy
    rcases x.property with hx | hx
    · rcases y.property with hy | hy
      · exact ⟨⟨(x.val + y.val) / 2, Or.inl (by simp only [mem_Iio] at hx hy ⊢; linarith)⟩,
          by change x.val < _; linarith, by change _ < y.val; linarith⟩
      · exact ⟨⟨x.val / 2, Or.inl (by simp only [mem_Iio] at hx ⊢; linarith)⟩,
          by simp only [mem_Iio] at hx; change x.val < _; linarith,
          by simp only [mem_Iio, mem_Ici] at hx hy; change _ < y.val; linarith⟩
    · exact ⟨⟨(x.val + y.val) / 2, Or.inr (by simp only [mem_Ici] at hx ⊢; linarith)⟩,
        by change x.val < _; linarith, by change _ < y.val; linarith⟩
  · have hmin : IsLeast (S ∩ Ioi (1 / 2 : ℝ)) 1 := ⟨⟨Or.inr le_rfl, by norm_num⟩,
      fun _ ⟨hx, hgt⟩ ↦ hx.elim (fun h0 ↦ by simp only [mem_Iio, mem_Ioi] at h0 hgt; linarith) id⟩
    obtain ⟨m, hm⟩ := ((OrderTopology.orderTopology_subtype_iff (S := S)).mp hOT).1 (1 / 2)
      (by simp [S]; norm_num) ⟨1, hmin⟩ ⟨-1, Or.inl (by norm_num), by norm_num⟩
    rcases hm.1.1 with hm0 | hm1
    · have : m < 0 := hm0
      linarith [hm.2 (show m / 2 ∈ S ∩ Iio (1 / 2 : ℝ) from
        ⟨Or.inl (show m / 2 < 0 by linarith), show m / 2 < 1 / 2 by linarith⟩)]
    · exact (show 1 ≤ m from hm1).not_gt (lt_trans hm.1.2 (by norm_num))

/-- Counterexample: inside the closed LOTS $X = (-\infty, 0] \cup \{1\} \subseteq \mathbb{R}$,
$S = (-\infty, 0) \cup \{1\}$ is dense and densely ordered yet fails `OrderTopology ↥S`. -/
theorem OrderTopology.not_orderTopology_subtype_dense_denselyOrdered :
    let X := ↥(Iic (0 : ℝ) ∪ {1})
    OrderTopology X ∧ ∃ S : Set X, Dense S ∧ DenselyOrdered ↥S ∧ ¬ OrderTopology ↥S := by
  let Xset : Set ℝ := Iic (0 : ℝ) ∪ {1}
  have hXOT : OrderTopology ↥Xset := (isClosed_Iic.union isClosed_singleton).orderTopology_subtype
  let zeroX : ↥Xset := ⟨0, Or.inl le_rfl⟩; let oneX : ↥Xset := ⟨1, Or.inr rfl⟩
  let S : Set ↥Xset := {x | x ≠ zeroX}
  let mkS (r : ℝ) (hr : r < 0) : ↥Xset := ⟨r, Or.inl hr.le⟩
  have mkS_mem : ∀ r (hr : r < 0), mkS r hr ∈ S := fun r hr h ↦ hr.ne (congr_arg Subtype.val h)
  refine ⟨hXOT, S, ?_, ⟨fun x y hxy ↦ ?_⟩, fun hOT ↦ ?_⟩
  · rw [dense_iff_closure_eq, eq_univ_iff_forall]; intro x; by_cases hx : x = zeroX
    · subst hx; rw [mem_closure_iff]; intro U hU h0U
      have hlt : ∃ l : ↥Xset, l < zeroX :=
        ⟨mkS (-1) (by norm_num), by change (-1 : ℝ) < 0; norm_num⟩
      obtain ⟨l, hl0, hIoc⟩ := (nhdsLE_basis_of_exists_lt hlt).mem_iff.mp
        (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds h0U))
      have : l.val < 0 := hl0
      exact ⟨mkS (l.val / 2) (by linarith),
        hIoc ⟨by change l.val < l.val / 2; linarith, by change l.val / 2 ≤ 0; linarith⟩,
        mkS_mem (l.val / 2) (by linarith)⟩
    · exact subset_closure hx
  · have : x.val.val < y.val.val := hxy
    have hxlt : x.val.val < 0 := x.val.property.elim
      (fun hx0 ↦ lt_of_le_of_ne hx0 fun heq ↦ x.property (Subtype.ext heq))
      (fun hx1 ↦ by
        have : x.val.val = 1 := mem_singleton_iff.mp hx1
        have : y.val.val ≤ 1 :=
            y.val.property.elim (fun h ↦ (show y.val.val ≤ 0 from h).trans zero_le_one)
          (fun h ↦ (mem_singleton_iff.mp h).le)
        linarith)
    rcases y.val.property with hy0 | hy1
    · have : y.val.val < 0 := lt_of_le_of_ne hy0 fun heq ↦ y.property (Subtype.ext heq)
      exact ⟨⟨mkS _ (by linarith), mkS_mem ((x.val.val + y.val.val) / 2) (by linarith)⟩,
        by change x.val.val < (x.val.val + y.val.val) / 2; linarith,
        by change (x.val.val + y.val.val) / 2 < y.val.val; linarith⟩
    · have : y.val.val = 1 := mem_singleton_iff.mp hy1
      exact ⟨⟨mkS _ (by linarith), mkS_mem (x.val.val / 2) (by linarith)⟩,
        by change x.val.val < x.val.val / 2; linarith,
        by change x.val.val / 2 < y.val.val; linarith⟩
  · have hmin : IsLeast (S ∩ Ioi zeroX) oneX :=
      ⟨⟨fun h ↦ by simpa [oneX, zeroX] using congr_arg Subtype.val h,
          by change (0 : ℝ) < 1; norm_num⟩,
      fun x ⟨_, hgt⟩ ↦ x.property.elim (fun h0 ↦ absurd hgt (not_lt.mpr h0))
        (fun h1 ↦ le_of_eq (Subtype.ext (mem_singleton_iff.mp h1).symm))⟩
    obtain ⟨m, hm⟩ := ((OrderTopology.orderTopology_subtype_iff (S := S)).mp hOT).1 zeroX
      (fun h ↦ h rfl) ⟨oneX, hmin⟩
      ⟨mkS (-1) (by norm_num), mkS_mem (-1) (by norm_num), by change (-1 : ℝ) < 0; norm_num⟩
    have : m.val < 0 := hm.1.2
    linarith [show m.val / 2 ≤ m.val from hm.2 ⟨mkS_mem (m.val / 2) (by linarith),
      by change m.val / 2 < 0; linarith⟩]

universe u

/-- A topologically dense subspace $S \subseteq X$ has the same cellularity: $c(S) = c(X)$. -/
theorem Dense.cellularity_subtype {X : Type u} [TopologicalSpace X] {S : Set X} (hS : Dense S) :
    cellularity ↥S = cellularity X := by
  refine le_antisymm ?_ ?_
  · rw [cellularity_def ↥S]; refine csSup_le (nonempty_cellularity_set ↥S) fun κ ⟨D, hD, hκ⟩ ↦ ?_
    subst hκ; classical
    choose g hg_open hg_pre using fun V : ↥D ↦ isOpen_induced_iff.mp (hD.isOpen V.property)
    have hg_inj : Function.Injective g :=
      fun V₁ V₂ h ↦ Subtype.ext (by rw [← hg_pre V₁, ← hg_pre V₂, h])
    have hC : IsCellularFamily (range g) := isCellularFamily_iff.mpr ⟨by
      rintro _ ⟨V, rfl⟩; obtain ⟨x, hx⟩ := hD.nonempty V.property
      exact ⟨hg_open V, ⟨x.val, by rwa [← mem_preimage, hg_pre V]⟩⟩, by
      rintro _ ⟨V₁, rfl⟩ _ ⟨V₂, rfl⟩ hne; refine disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
      obtain ⟨s, hs, hsS⟩ :=
        hS.inter_open_nonempty _ ((hg_open V₁).inter (hg_open V₂)) ⟨x, hx₁, hx₂⟩
      exact disjoint_left.mp (hD.pairwiseDisjoint V₁.property V₂.property
        (Subtype.coe_ne_coe.mpr fun h ↦ hne (congr_arg g h)))
        (show (⟨s, hsS⟩ : ↥S) ∈ V₁.val by rw [← hg_pre V₁]; exact hs.1)
        (show (⟨s, hsS⟩ : ↥S) ∈ V₂.val by rw [← hg_pre V₂]; exact hs.2)⟩
    exact (Cardinal.mk_range_eq g hg_inj).symm ▸ card_le_cellularity_of_isCellularFamily hC
  · rw [cellularity_def X]; refine csSup_le (nonempty_cellularity_set X) fun κ ⟨C, hC, hκ⟩ ↦ ?_
    subst hκ
    have hC' : IsCellularFamily ((Set.preimage (Subtype.val : ↥S → X)) '' C) :=
      isCellularFamily_iff.mpr ⟨by
        rintro _ ⟨U, hU, rfl⟩
        obtain ⟨s, hsU, hsS⟩ := hS.inter_open_nonempty U (hC.isOpen hU) (hC.nonempty hU)
        exact ⟨(hC.isOpen hU).preimage continuous_subtypeVal, ⟨⟨s, hsS⟩, hsU⟩⟩, by
        rintro _ ⟨U₁, hU₁, rfl⟩ _ ⟨U₂, hU₂, rfl⟩ hne
        exact (hC.pairwiseDisjoint hU₁ hU₂ fun h ↦ hne (congr_arg _ h)).preimage Subtype.val⟩
    have hinj : InjOn (Set.preimage (Subtype.val : ↥S → X)) C := fun U₁ hU₁ U₂ hU₂ heq ↦
      by_contra fun hne ↦ by
        obtain ⟨s, hsU₁, hsS⟩ := hS.inter_open_nonempty U₁ (hC.isOpen hU₁) (hC.nonempty hU₁)
        have hmem : (⟨s, hsS⟩ : ↥S) ∈ Subtype.val ⁻¹' U₁ := hsU₁
        rw [heq] at hmem; exact disjoint_left.mp (hC.pairwiseDisjoint hU₁ hU₂ hne) hsU₁ hmem
    exact (Cardinal.mk_image_eq_of_injOn _ _ hinj).symm ▸
      card_le_cellularity_of_isCellularFamily hC'

/-- A topologically dense subspace $S \subseteq X$ has the Suslin property iff $X$ does. -/
theorem Dense.hasSuslinProperty_subtype_iff {X : Type u} [TopologicalSpace X] {S : Set X}
    (hS : Dense S) : HasSuslinProperty ↥S ↔ HasSuslinProperty X := by
  simp only [TopologicalSpace.hasSuslinProperty_iff, hS.cellularity_subtype]

/-- If a dense subspace $S \subseteq X$ of any topological space is separable, then $X$ is. -/
theorem Dense.separableSpace_of_subtype {X : Type*} [TopologicalSpace X] {S : Set X}
    (hS : Dense S) [SeparableSpace ↥S] : SeparableSpace X := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense ↥S
  refine ⟨⟨Subtype.val '' D, hDc.image _, dense_iff_inter_open.mpr fun U hU hUne ↦ ?_⟩⟩
  obtain ⟨s, hsU, hsS⟩ := hS.inter_open_nonempty U hU hUne
  obtain ⟨d, hdU, hdD⟩ := hDd.inter_open_nonempty (Subtype.val ⁻¹' U)
    (hU.preimage continuous_subtypeVal) ⟨⟨s, hsS⟩, hsU⟩
  exact ⟨d.val, hdU, mem_image_of_mem _ hdD⟩

/-- In a LOTS $X$, a dense subspace $S \subseteq X$ is separable iff $X$ is separable. -/
theorem Dense.separableSpace_subtype_iff {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [OrderTopology X] {S : Set X} (hS : Dense S) : SeparableSpace ↥S ↔ SeparableSpace X :=
  ⟨fun _ ↦ hS.separableSpace_of_subtype, fun _ ↦ inferInstance⟩

end SubspaceOrderTopology

namespace DedekindCutTopology

/-- Scoped order topology on `DedekindCut X` induced by its canonical preorder. -/
scoped instance instTopologicalSpace {X : Type*} [Preorder X] :
    TopologicalSpace (DedekindCut X) := Preorder.topology (DedekindCut X)

/-- Scoped `OrderTopology` witness for `DedekindCutTopology.instTopologicalSpace`. -/
scoped instance instOrderTopology {X : Type*} [Preorder X] :
    @OrderTopology (DedekindCut X) instTopologicalSpace _ := ⟨rfl⟩

end DedekindCutTopology

namespace DedekindCut

section EmbeddingAndDensity
variable {X : Type*} [LinearOrder X]

/-- For every LOTS $X$ and any order topology on `DedekindCut X`, `DedekindCut.principal` is a
topological embedding. -/
theorem isEmbedding_principal [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace (DedekindCut X)] [OrderTopology (DedekindCut X)] :
    IsEmbedding (principal : X → DedekindCut X) :=
  ⟨⟨le_antisymm (continuous_iff_le_induced.mp continuous_principal)
    ((OrderTopology.topology_eq_generate_intervals (α := X)).symm ▸
      induced_topology_le_preorder principal_lt_principal)⟩, principalEmbedding.injective⟩

/-- Whenever $X$ is nonempty, `Set.range DedekindCut.principal` is dense in `DedekindCut X`. -/
theorem dense_range_principal [Nonempty X] [TopologicalSpace (DedekindCut X)]
    [OrderTopology (DedekindCut X)] : Dense (range (principal : X → DedekindCut X)) := by
  rw [dense_iff_inter_open]; intro U hU ⟨a, haU⟩
  by_cases hl : ∃ l : DedekindCut X, l < a
  · by_cases hu : ∃ u : DedekindCut X, a < u
    · obtain ⟨l, u, ⟨hla, hau⟩, hsub⟩ :=
        (mem_nhds_iff_exists_Ioo_subset' hl hu).mp (hU.mem_nhds haU)
      obtain ⟨x, hlx, hxa⟩ := lt_iff_exists.mp hla
      exact ⟨principal x, hsub ⟨hlx, hxa.trans_lt hau⟩, mem_range_self x⟩
    · obtain ⟨l, hla, hsub⟩ :=
        (nhdsLE_basis_of_exists_lt hl).mem_iff.mp (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU))
      obtain ⟨x, hlx, hxa⟩ := lt_iff_exists.mp hla
      exact ⟨principal x, hsub ⟨hlx, hxa⟩, mem_range_self x⟩
  · by_cases hu : ∃ u : DedekindCut X, a < u
    · obtain ⟨u, hau, hsub⟩ :=
        (nhdsGE_basis_of_exists_gt hu).mem_iff.mp (mem_nhdsWithin_of_mem_nhds (hU.mem_nhds haU))
      obtain ⟨x, hax, hxu⟩ := lt_iff_exists'.mp hau
      exact ⟨principal x, hsub ⟨hax, hxu⟩, mem_range_self x⟩
    · obtain ⟨x⟩ := ‹Nonempty X›
      have heq : principal x = a := le_antisymm
        (le_of_not_gt fun h ↦ hu ⟨principal x, h⟩) (le_of_not_gt fun h ↦ hl ⟨principal x, h⟩)
      exact ⟨principal x, heq.symm ▸ haU, mem_range_self x⟩

/-- Sharpness witness for `[Nonempty X]` in `DedekindCut.dense_range_principal`. -/
theorem not_dense_range_principal_empty :
    ¬ @Dense (DedekindCut Empty) (Preorder.topology _)
      (range (principal : Empty → DedekindCut Empty)) := fun hd ↦ by
  let : TopologicalSpace (DedekindCut Empty) := Preorder.topology _
  rw [range_eq_empty, dense_iff_closure_eq, closure_empty] at hd
  exact (hd.symm ▸ mem_univ (⊥ : DedekindCut Empty) : _ ∈ (∅ : Set (DedekindCut Empty)))

/-- `DedekindCut X` is densely ordered if and only if $X$ is densely ordered. -/
theorem denselyOrdered_iff : DenselyOrdered (DedekindCut X) ↔ DenselyOrdered X := by
  refine ⟨fun h ↦ ⟨fun a b hab ↦ ?_⟩, fun _ ↦ inferInstance⟩
  obtain ⟨c, hac, hcb⟩ := h.dense (principal a) (principal b) (principal_lt_principal.mpr hab)
  obtain ⟨x, hax, hxc⟩ := lt_iff_exists.mp hac
  exact ⟨x, principal_lt_principal.mp hax, principal_lt_principal.mp (hxc.trans_lt hcb)⟩

private lemma subsingleton_of_isEmpty [IsEmpty X] : Subsingleton (DedekindCut X) :=
  ⟨fun A B ↦ DedekindCut.ext (Subsingleton.elim A.left B.left)⟩

end EmbeddingAndDensity

section CardinalInvariants
universe u
variable {X : Type u} [LinearOrder X] [TopologicalSpace X] [OrderTopology X]
variable [TopologicalSpace (DedekindCut X)] [OrderTopology (DedekindCut X)]

/-- For any nonempty LOTS $X$, $c(\mathrm{DedekindCut}(X)) = c(X)$. -/
theorem cellularity_eq [Nonempty X] : cellularity (DedekindCut X) = cellularity X := by
  have he : X ≃ₜ range (principal : X → DedekindCut X) := isEmbedding_principal.toHomeomorph
  rw [← (dense_range_principal (X := X)).cellularity_subtype, ← he.cellularity_eq]

/-- A LOTS $X$ satisfies the Suslin property if and only if `DedekindCut X` does. -/
theorem hasSuslinProperty_iff : HasSuslinProperty (DedekindCut X) ↔ HasSuslinProperty X := by
  by_cases hne : Nonempty X
  · simp only [TopologicalSpace.hasSuslinProperty_iff, cellularity_eq]
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have : Subsingleton (DedekindCut X) := subsingleton_of_isEmpty
    exact ⟨fun _ ↦ HasSuslinProperty.of_secondCountableTopology X,
      fun _ ↦ HasSuslinProperty.of_secondCountableTopology (DedekindCut X)⟩

/-- A LOTS $X$ is separable if and only if `DedekindCut X` is separable. -/
theorem separableSpace_iff : SeparableSpace (DedekindCut X) ↔ SeparableSpace X := by
  by_cases hne : Nonempty X
  · have he : X ≃ₜ range (principal : X → DedekindCut X) := isEmbedding_principal.toHomeomorph
    rw [← (dense_range_principal (X := X)).separableSpace_subtype_iff]
    exact ⟨fun _ ↦ he.symm.surjective.denseRange.separableSpace he.symm.continuous,
      fun _ ↦ he.surjective.denseRange.separableSpace he.continuous⟩
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have : Subsingleton (DedekindCut X) := subsingleton_of_isEmpty
    exact ⟨fun _ ↦ inferInstance, fun _ ↦ inferInstance⟩

end CardinalInvariants
end DedekindCut

namespace Ordinal
universe u v

/-- Canonical order isomorphism transferring `o.ToType` along `Ordinal.lift.{u, v}`. -/
noncomputable def liftToTypeIso (o : Ordinal.{v}) : o.ToType ≃o (Ordinal.lift.{u, v} o).ToType := by
  let fwd : Set.Iio o → Set.Iio (Ordinal.lift.{u, v} o) :=
    fun x ↦ ⟨Ordinal.lift.{u, v} x.val, Ordinal.lift_lt.mpr x.property⟩
  have hmem : ∀ y : Set.Iio (Ordinal.lift.{u, v} o),
      ∃ x : Set.Iio o, Ordinal.lift.{u, v} x.val = y.val := fun y ↦ by
    obtain ⟨a, ha⟩ :=
        liftInitialSeg.{u, v}.mem_range_of_rel (by rw [liftInitialSeg_coe]; exact y.property)
    rw [liftInitialSeg_coe] at ha; exact ⟨⟨a, Ordinal.lift_lt.{u, v}.mp (ha ▸ y.property)⟩, ha⟩
  exact ToType.mk.symm.trans (OrderIso.trans
    { toFun := fwd, invFun := fun y ↦ Classical.choose (hmem y)
      left_inv := fun x ↦ Subtype.ext (Ordinal.lift_inj.mp (Classical.choose_spec (hmem (fwd x))))
      right_inv := fun y ↦ Subtype.ext (Classical.choose_spec (hmem y))
      map_rel_iff' := fun {_ _} ↦ Ordinal.lift_le } ToType.mk)

@[simp, grind =]
lemma toOrd_liftToTypeIso (o : Ordinal.{v}) (x : o.ToType) :
    ((liftToTypeIso.{u, v} o x).toOrd : Ordinal.{max u v}) = Ordinal.lift.{u, v} x.toOrd.val := by
  simp [liftToTypeIso]

/-- Canonical order isomorphism transferring `(Cardinal.aleph.{0} 1).ord.ToType` to universe `u`. -/
noncomputable def omega1ToTypeIso :
    (Cardinal.aleph.{0} 1).ord.ToType ≃o (Cardinal.aleph.{u} 1).ord.ToType :=
  (by rw [Cardinal.lift_ord, Cardinal.lift_aleph, Ordinal.lift_one] :
    Ordinal.lift.{u, 0} (Cardinal.aleph.{0} 1).ord = (Cardinal.aleph.{u} 1).ord) ▸
    liftToTypeIso.{u, 0} (Cardinal.aleph.{0} 1).ord

/-- Existence of an order embedding of $\omega_1$ into `X` is universe-independent. -/
theorem isEmpty_omega1_embedding_iff {X : Type v} [Preorder X] :
    IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o X) ↔
      IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o X) :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (omega1ToTypeIso.{u}.toOrderEmbedding.trans f)⟩,
   fun h ↦ ⟨fun f ↦ h.false (omega1ToTypeIso.{u}.symm.toOrderEmbedding.trans f)⟩⟩

/-- Existence of an order embedding of $\omega_1^{\mathrm{op}}$ into `X` is universe-independent. -/
theorem isEmpty_omega1_dual_embedding_iff {X : Type v} [Preorder X] :
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o X) ↔
      IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o X) :=
  ⟨fun h ↦ ⟨fun f ↦ h.false (omega1ToTypeIso.{u}.dual.toOrderEmbedding.trans f)⟩,
   fun h ↦ ⟨fun f ↦ h.false (omega1ToTypeIso.{u}.symm.dual.toOrderEmbedding.trans f)⟩⟩

end Ordinal

namespace OrderTopology

section Helpers
universe u

private lemma zero_lt_omega_one : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord :=
  (Cardinal.ord_aleph 1).symm ▸ Ordinal.omega_pos 1

private lemma two_mul_add_two_lt_omega_one {a : Ordinal.{u}}
    (ha : a < (Cardinal.aleph.{u} 1).ord) : 2 * a + 2 < (Cardinal.aleph.{u} 1).ord := by
  rw [Cardinal.lt_ord] at ha ⊢
  rw [Ordinal.card_add, Ordinal.card_mul, show (2 : Ordinal.{u}).card = 2 by simp]
  have ha1 : Cardinal.aleph.{u} 1 = Order.succ Cardinal.aleph0 := Cardinal.succ_aleph0.symm
  have h2 : (2 : Cardinal.{u}) ≤ Cardinal.aleph0 := by simp
  have hmul : (2 : Cardinal.{u}) * a.card ≤ Cardinal.aleph0 :=
    (mul_le_mul_right (Order.le_of_lt_succ (ha1 ▸ ha)) 2).trans <|
      (mul_le_mul_left h2 _).trans (Cardinal.mul_eq_self le_rfl).le
  exact ha1 ▸ ((add_le_add_left hmul 2).trans (Cardinal.add_eq_left le_rfl h2).le).trans_lt
    (Order.lt_succ Cardinal.aleph0)

private lemma add_one_lt_omega_one {a : Ordinal.{u}} (ha : a < (Cardinal.aleph.{u} 1).ord) :
    a + 1 < (Cardinal.aleph.{u} 1).ord :=
  (calc a + 1 = 1 * a + 1 := by simp
    _ ≤ 2 * a + 1 := add_le_add_left (mul_le_mul_left (by norm_num) a) 1
    _ ≤ 2 * a + 2 := add_le_add_right (by norm_num) (2 * a)).trans_lt
      (two_mul_add_two_lt_omega_one ha)

private lemma two_mul_add_one_lt_two {a : Ordinal.{u}} : 2 * a + 1 < 2 * a + 2 :=
  (add_lt_add_iff_left (2 * a)).mpr (by norm_num)

private noncomputable def succToType (a : (Cardinal.aleph.{u} 1).ord.ToType) :
    (Cardinal.aleph.{u} 1).ord.ToType :=
  ToType.mk ⟨a.toOrd.val + 1, add_one_lt_omega_one a.toOrd.property⟩

private lemma lt_succToType (a : (Cardinal.aleph.{u} 1).ord.ToType) : a < succToType a := by
  simpa [succToType] using ToType.mk.strictMono
    (show a.toOrd < ⟨a.toOrd.val +
        1, add_one_lt_omega_one a.toOrd.property⟩ from Order.lt_succ a.toOrd.val)

private noncomputable def omega1Interval {X : Type*} [LinearOrder X]
    (f : (Cardinal.aleph.{u} 1).ord.ToType ↪o X) (a : (Cardinal.aleph.{u} 1).ord.ToType) : Set X :=
  Ioo
    (f (ToType.mk ⟨2 * a.toOrd.val, (Order.lt_succ _).trans
      (two_mul_add_one_lt_two.trans (two_mul_add_two_lt_omega_one a.toOrd.property))⟩))
    (f (ToType.mk ⟨2 * a.toOrd.val + 2, two_mul_add_two_lt_omega_one a.toOrd.property⟩))

private lemma omega1Interval_nonempty {X : Type*} [LinearOrder X]
    (f : (Cardinal.aleph.{u} 1).ord.ToType ↪o X) (a : (Cardinal.aleph.{u} 1).ord.ToType) :
    (omega1Interval f a).Nonempty :=
  ⟨f (ToType.mk ⟨2 * a.toOrd.val + 1,
      two_mul_add_one_lt_two.trans (two_mul_add_two_lt_omega_one a.toOrd.property)⟩),
    f.strictMono (ToType.mk.strictMono (Order.lt_succ (2 * a.toOrd.val))),
    f.strictMono (ToType.mk.strictMono two_mul_add_one_lt_two)⟩

private lemma omega1Interval_ltSet {X : Type*} [LinearOrder X]
    (f : (Cardinal.aleph.{u} 1).ord.ToType ↪o X) {a b : (Cardinal.aleph.{u} 1).ord.ToType}
    (hab : a < b) : LtSet (omega1Interval f a) (omega1Interval f b) := fun _ hx _ hy ↦
  have h1 : a.toOrd.val + 1 ≤ b.toOrd.val := Order.succ_le_iff.mpr (ToType.mk.symm.strictMono hab)
  have hle : (⟨2 * a.toOrd.val + 2, two_mul_add_two_lt_omega_one a.toOrd.property⟩ :
      Set.Iio (Cardinal.aleph.{u} 1).ord) ≤ ⟨2 * b.toOrd.val, (Order.lt_succ _).trans
        (two_mul_add_one_lt_two.trans (two_mul_add_two_lt_omega_one b.toOrd.property))⟩ :=
    calc (2 : Ordinal.{u}) * a.toOrd.val + 2 = 2 * a.toOrd.val + 2 * 1 := by simp
      _ = 2 * (a.toOrd.val + 1) := (mul_add 2 a.toOrd.val 1).symm
      _ ≤ 2 * b.toOrd.val := mul_le_mul_right h1 2
  hx.2.trans_le (f.monotone (ToType.mk.monotone hle)) |>.trans hy.1

private lemma isCountablyGenerated_biInf_Ioi {Y : Type u} [LinearOrder Y]
    (hempty : IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Y)) (y : Y) :
    Filter.IsCountablyGenerated (⨅ a ∈ Iio y, 𝓟 (Ioi a)) := by
  by_cases hcof : ∃ C : Set Y, C.Countable ∧ C ⊆ Iio y ∧ ∀ a < y, ∃ c ∈ C, a ≤ c
  · obtain ⟨C, hCcnt, hCsub, hCcof⟩ := hcof
    have heq : (⨅ a ∈ Iio y, 𝓟 (Ioi a)) = ⨅ c : ↥C, 𝓟 (Ioi c.val) :=
      le_antisymm (le_iInf fun c ↦ iInf₂_le c.val (hCsub c.property)) <|
        le_iInf₂ fun a hay ↦ let ⟨c, hcC, hac⟩ := hCcof a hay
          iInf_le_of_le ⟨c, hcC⟩ (principal_mono.mpr (Ioi_subset_Ioi hac))
    rw [heq]; have : Countable ↥C := hCcnt.to_subtype; exact inferInstance
  · exfalso
    have hstep : ∀ C : Set Y, C.Countable → C ⊆ Iio y →
        ∃ a : {x : Y // x < y}, ∀ c ∈ C, c < a.val := fun C hCcnt hCsub ↦ by
      have hnot : ¬ ∀ a < y, ∃ c ∈ C, a ≤ c := fun h ↦ hcof ⟨C, hCcnt, hCsub, h⟩
      push Not at hnot; obtain ⟨a, hay, ha⟩ := hnot; exact ⟨⟨a, hay⟩, ha⟩
    have hcnt : ∀ {α : Ordinal.{u}}, α < (Cardinal.aleph.{u} 1).ord → Countable (Set.Iio α) :=
      fun hα ↦ (Cardinal.countable_Iio_of_lt_omega_one
        (lt_of_lt_of_eq hα (Cardinal.ord_aleph 1))).to_subtype
    let recFun : (α : Ordinal.{u}) →
        (∀ β < α, β < (Cardinal.aleph.{u} 1).ord → {x : Y // x < y}) →
        α < (Cardinal.aleph.{u} 1).ord → {x : Y // x < y} := fun α ih hα ↦ by
      classical
      have := hcnt hα
      exact Classical.choose (hstep (range fun β : Set.Iio α ↦ (ih β.val β.property
          (β.property.trans hα)).val)
        (countable_range _) (by rintro _ ⟨β, rfl⟩; exact (ih β.val β.property
            (β.property.trans hα)).property))
    let g := WellFoundedLT.fix recFun
    have hg_lt : ∀ {β α : Ordinal.{u}} (hβα : β < α) (hα : α < (Cardinal.aleph.{u} 1).ord),
        (g β (hβα.trans hα)).val < (g α hα).val := fun {β α} hβα hα ↦ by
      have := hcnt hα
      have hfix : g α hα = recFun α (fun γ _ ↦ g γ) hα :=
        congr_fun (WellFoundedLT.fix_eq recFun α) hα
      rw [hfix]
      exact Classical.choose_spec (hstep (range fun γ : Set.Iio α ↦ (g γ.val
          (γ.property.trans hα)).val)
        (countable_range _) (by rintro _ ⟨γ, rfl⟩; exact (g γ.val (γ.property.trans hα)).property))
        _ ⟨⟨β, hβα⟩, rfl⟩
    exact hempty.false (OrderEmbedding.ofStrictMono
      (fun a : (Cardinal.aleph.{u} 1).ord.ToType ↦ (g a.toOrd.val a.toOrd.property).val)
      fun _ _ hab ↦ hg_lt (ToType.mk.symm.strictMono hab) _)

end Helpers

section TFAE
universe u
variable {Y : Type u} [LinearOrder Y] [TopologicalSpace Y] [OrderTopology Y]

/-- If a dense subset $X \subseteq Y$ of a LOTS $Y$ admits no embedding of $\omega_1$, neither does
$Y$. -/
theorem isEmpty_omega1_embedding_of_dense {X : Set Y} (hX : Dense X)
    (h : IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o ↥X)) :
    IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Y) := ⟨fun f ↦ by
  classical
  choose g hg using fun a ↦
    let ⟨x, hxI, hxX⟩ := hX.inter_open_nonempty _ isOpen_Ioo (omega1Interval_nonempty f a)
    (⟨⟨x, hxX⟩, hxI⟩ : ∃ x : ↥X, x.val ∈ omega1Interval f a)
  exact h.false (OrderEmbedding.ofStrictMono g fun _ _ hab ↦
    omega1Interval_ltSet f hab (hg _) (hg _))⟩

/-- If a dense subset $X \subseteq Y$ admits no embedding of $\omega_1^{\mathrm{op}}$, neither does
$Y$. -/
theorem isEmpty_omega1_dual_embedding_of_dense {X : Set Y} (hX : Dense X)
    (h : IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o ↥X)) :
    IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Y) :=
  ⟨fun f ↦ (isEmpty_omega1_embedding_of_dense (Y := Yᵒᵈ) hX
    ⟨fun g ↦ h.false (OrderEmbedding.dual (g.trans (dualSubtypeOrderIso X).symm.toOrderEmbedding))⟩
    ).false f.dual⟩

/-- Every first-countable LOTS in which every nonempty subset has a least upper bound admits no
order embedding of $\omega_1$. -/
theorem isEmpty_omega1_embedding_of_firstCountableTopology [FirstCountableTopology Y]
    (hLUB : ∀ A : Set Y, A.Nonempty → ∃ s, IsLUB A s) :
    IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Y) := ⟨fun f ↦ by
  obtain ⟨s, hs⟩ := hLUB (range f) ⟨f (ToType.mk ⟨0, zero_lt_omega_one⟩), mem_range_self _⟩
  have hlt_s : ∀ a, f a < s := fun a ↦
    (f.strictMono (lt_succToType a)).trans_le (hs.1 (mem_range_self _))
  obtain ⟨U, hU⟩ := exists_antitone_basis (𝓝 s); classical
  have hl : ∀ n : ℕ, ∃ a, ∃ l < s, Ioc l s ⊆ U n ∧ l < f a := fun n ↦ by
    obtain ⟨l, hls, hIoc⟩ := (nhdsLE_basis_of_exists_lt
      ⟨_, hlt_s (ToType.mk ⟨0, zero_lt_omega_one⟩)⟩).mem_iff.mp
      (mem_nhdsWithin_of_mem_nhds (hU.mem n))
    have hnot : ¬ l ∈ upperBounds (range f) := fun hub ↦ hls.not_ge (hs.2 hub)
    simp only [mem_upperBounds, mem_range, not_forall, not_le] at hnot
    obtain ⟨_, ⟨a, rfl⟩, hla⟩ := hnot; exact ⟨a, l, hls, hIoc, hla⟩
  choose α l hls hIoc hla using hl
  have hβ_lt : (⨆ n : ℕ, (α n).toOrd.val) + 1 < (Cardinal.aleph.{u} 1).ord :=
    add_one_lt_omega_one <| lt_of_lt_of_eq (Ordinal.iSup_lt_omega_one fun n ↦
      lt_of_lt_of_eq (α n).toOrd.property (Cardinal.ord_aleph 1)) (Cardinal.ord_aleph 1).symm
  let β : (Cardinal.aleph.{u} 1).ord.ToType := ToType.mk ⟨(⨆ n : ℕ, (α n).toOrd.val) + 1, hβ_lt⟩
  obtain ⟨n, -, hn⟩ := hU.toHasBasis.mem_iff.mp (isOpen_Ioi.mem_nhds (hlt_s β))
  have hβα : β < α n := f.strictMono.lt_iff_lt.mp (hn (hIoc n ⟨hla n, (hlt_s (α n)).le⟩))
  have hlt' : α n < β := by
    have hord : (α n).toOrd.val < (⨆ k : ℕ, (α k).toOrd.val) + 1 :=
      lt_of_le_of_lt (Ordinal.le_iSup (fun k ↦ (α k).toOrd.val) n)
        (Order.lt_succ (⨆ k : ℕ, (α k).toOrd.val))
    simpa [β] using ToType.mk.strictMono
      (show (α n).toOrd < ⟨(⨆ k : ℕ, (α k).toOrd.val) + 1, hβ_lt⟩ from hord)
  exact hlt'.not_gt hβα⟩

/-- Dual of `isEmpty_omega1_embedding_of_firstCountableTopology`: every first-countable LOTS in
which every nonempty subset has a greatest lower bound admits no $\omega_1^{\mathrm{op}}$. -/
theorem isEmpty_omega1_dual_embedding_of_firstCountableTopology [FirstCountableTopology Y]
    (hGLB : ∀ A : Set Y, A.Nonempty → ∃ i, IsGLB A i) :
    IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Y) :=
  ⟨fun f ↦ (isEmpty_omega1_embedding_of_firstCountableTopology (Y := Yᵒᵈ) fun A hA ↦
    let ⟨i, hi⟩ := hGLB (toDual ⁻¹' A) hA; ⟨toDual i, hi⟩).false f.dual⟩

/-- Every LOTS admitting neither an order embedding of $\omega_1$ nor of $\omega_1^{\mathrm{op}}$
is first countable (without assuming Dedekind completeness). -/
theorem firstCountableTopology_of_no_omega1_embedding_self
    (h₁ : IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Y))
    (h₂ : IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Y)) :
    FirstCountableTopology Y := ⟨fun y ↦ by
  rw [nhds_eq_order y]
  have : Filter.IsCountablyGenerated (⨅ b ∈ Iio y, 𝓟 (Ioi b)) :=
    isCountablyGenerated_biInf_Ioi h₁ y
  have : Filter.IsCountablyGenerated (⨅ b ∈ Ioi y, 𝓟 (Iio b)) :=
    isCountablyGenerated_biInf_Ioi (Y := Yᵒᵈ) ⟨fun f ↦ h₂.false f.dual⟩ (toDual y)
  exact inferInstance⟩

/-- Equivalence of first countability and absence of $\omega_1 / \omega_1^{\mathrm{op}}$ copies
for a Dedekind complete LOTS $Y$ and any dense subset $X \subseteq Y$. -/
theorem firstCountableTopology_dedekindComplete_dense_tfae
    (hcomp : ∀ A : Set Y, A.Nonempty → (∃ s, IsLUB A s) ∧ (∃ i, IsGLB A i))
    {X : Set Y} (hX : Dense X) :
    [IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o ↥X) ∧
        IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o ↥X),
      IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Y) ∧
        IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Y),
      FirstCountableTopology Y].TFAE := by
  tfae_have 1 → 2 := fun ⟨h₁, h₂⟩ ↦
    ⟨isEmpty_omega1_embedding_of_dense hX h₁, isEmpty_omega1_dual_embedding_of_dense hX h₂⟩
  tfae_have 2 → 3 := fun ⟨h₁, h₂⟩ ↦ firstCountableTopology_of_no_omega1_embedding_self h₁ h₂
  tfae_have 3 → 2 := fun _ ↦
    ⟨isEmpty_omega1_embedding_of_firstCountableTopology fun A hA ↦ (hcomp A hA).1,
     isEmpty_omega1_dual_embedding_of_firstCountableTopology fun A hA ↦ (hcomp A hA).2⟩
  tfae_have 2 → 1 := fun ⟨h₁, h₂⟩ ↦
    ⟨⟨fun f ↦ h₁.false (f.trans (OrderEmbedding.subtype (· ∈ X)))⟩,
     ⟨fun f ↦ h₂.false (f.trans (OrderEmbedding.subtype (· ∈ X)))⟩⟩
  tfae_finish

/-- Specialization of `firstCountableTopology_dedekindComplete_dense_tfae` to a
`CompleteLinearOrder`. -/
theorem firstCountableTopology_completeLinearOrder_dense_tfae
    {Z : Type u} [CompleteLinearOrder Z] [TopologicalSpace Z] [OrderTopology Z]
    {X : Set Z} (hX : Dense X) :
    [IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o ↥X) ∧
        IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o ↥X),
      IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o Z) ∧
        IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o Z),
      FirstCountableTopology Z].TFAE :=
  firstCountableTopology_dedekindComplete_dense_tfae
    (fun A _ ↦ ⟨⟨sSup A, isLUB_sSup A⟩, ⟨sInf A, isGLB_sInf A⟩⟩) hX

/-- Universe-$0$ variant of `OrderTopology.firstCountableTopology_dedekindComplete_dense_tfae`. -/
theorem firstCountableTopology_dedekindComplete_dense_tfae_zero
    (hcomp : ∀ A : Set Y, A.Nonempty → (∃ s, IsLUB A s) ∧ (∃ i, IsGLB A i))
    {X : Set Y} (hX : Dense X) :
    [IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o ↥X) ∧
        IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o ↥X),
      IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o Y) ∧
        IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o Y),
      FirstCountableTopology Y].TFAE := by
  have htfae := firstCountableTopology_dedekindComplete_dense_tfae hcomp hX
  tfae_have 1 ↔ 2 := by
    rw [Ordinal.isEmpty_omega1_embedding_iff.{u}, Ordinal.isEmpty_omega1_dual_embedding_iff.{u},
      Ordinal.isEmpty_omega1_embedding_iff.{u}, Ordinal.isEmpty_omega1_dual_embedding_iff.{u}]
    exact htfae.out 1 2
  tfae_have 2 ↔ 3 := by
    rw [Ordinal.isEmpty_omega1_embedding_iff.{u}, Ordinal.isEmpty_omega1_dual_embedding_iff.{u}]
    exact htfae.out 2 3
  tfae_finish

end TFAE

section SuslinAndDedekind
universe u

/-- `DedekindCut X` is first countable if and only if $X$ embeds neither $\omega_1$ nor
$\omega_1^{\mathrm{op}}$. -/
theorem _root_.DedekindCut.firstCountableTopology_iff_no_omega1_embedding {X : Type u}
    [LinearOrder X] [TopologicalSpace (DedekindCut X)] [OrderTopology (DedekindCut X)] :
    FirstCountableTopology (DedekindCut X) ↔
      IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o X) ∧
        IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o X) := by
  by_cases hne : Nonempty X
  · have hiff := (firstCountableTopology_completeLinearOrder_dense_tfae (Z := DedekindCut X)
      (DedekindCut.dense_range_principal (X := X))).out 3 1
    rw [hiff]
    let e := DedekindCut.principalEmbedding (α := X) |>.orderIso
    exact and_congr
      ⟨fun h ↦ ⟨fun f ↦ h.false (f.trans e.toOrderEmbedding)⟩,
       fun h ↦ ⟨fun f ↦ h.false (f.trans e.symm.toOrderEmbedding)⟩⟩
      ⟨fun h ↦ ⟨fun f ↦ h.false (f.trans e.toOrderEmbedding)⟩,
       fun h ↦ ⟨fun f ↦ h.false (f.trans e.symm.toOrderEmbedding)⟩⟩
  · have : IsEmpty X := not_nonempty_iff.mp hne
    have : Subsingleton (DedekindCut X) :=
      ⟨fun A B ↦ DedekindCut.ext (Subsingleton.elim A.left B.left)⟩
    exact ⟨fun _ ↦ ⟨⟨fun f ↦ IsEmpty.false (f (ToType.mk ⟨0, zero_lt_omega_one⟩))⟩,
      ⟨fun f ↦ IsEmpty.false (f (toDual (ToType.mk ⟨0, zero_lt_omega_one⟩)))⟩⟩,
      fun _ ↦ inferInstance⟩

/-- If a LOTS $X$ embeds neither $\omega_1$ nor $\omega_1^{\mathrm{op}}$, then both
`DedekindCut X` and $X$ are first countable. -/
theorem firstCountableTopology_of_no_omega1_embedding {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace (DedekindCut X)] [OrderTopology (DedekindCut X)]
    (h₁ : IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o X))
    (h₂ : IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o X)) :
    FirstCountableTopology (DedekindCut X) ∧ FirstCountableTopology X :=
  ⟨DedekindCut.firstCountableTopology_iff_no_omega1_embedding.mpr ⟨h₁, h₂⟩,
   firstCountableTopology_of_no_omega1_embedding_self h₁ h₂⟩

/-- Every LOTS with the Suslin property ($c(X) \le \aleph_0$) admits no embedding of $\omega_1$. -/
theorem isEmpty_omega1_embedding_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) :
    IsEmpty ((Cardinal.aleph.{u} 1).ord.ToType ↪o X) := ⟨fun f ↦ by
  have hdisj : ∀ {a b}, a ≠ b → Disjoint (omega1Interval f a) (omega1Interval f b) := fun hab ↦
    (lt_or_gt_of_ne hab).elim (fun h ↦ (omega1Interval_ltSet f h).disjoint)
      fun h ↦ (omega1Interval_ltSet f h).disjoint.symm
  have hcell : IsCellularFamily (range (omega1Interval f)) := isCellularFamily_iff.mpr ⟨by
    rintro _ ⟨a, rfl⟩; exact ⟨isOpen_Ioo, omega1Interval_nonempty f a⟩, by
    rintro _ ⟨a, rfl⟩ _ ⟨b, rfl⟩ hne; exact hdisj fun h ↦ hne (congr_arg _ h)⟩
  have hinj : Function.Injective (omega1Interval f) := fun a b heq ↦ by_contra fun hne ↦
    let ⟨x, hx⟩ := omega1Interval_nonempty f a; disjoint_left.mp (hdisj hne) hx (heq ▸ hx)
  exact (Cardinal.aleph0_lt_aleph_one.{u}).not_ge <|
    (by rw [Cardinal.mk_range_eq _ hinj, Cardinal.mk_ord_toType] :
      #(range (omega1Interval f)) = Cardinal.aleph.{u} 1) ▸
    (card_le_cellularity_of_isCellularFamily hcell).trans
      (TopologicalSpace.hasSuslinProperty_iff.mp hS)⟩

/-- Every LOTS with the Suslin property admits no embedding of $\omega_1^{\mathrm{op}}$. -/
theorem isEmpty_omega1_dual_embedding_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) :
    IsEmpty (((Cardinal.aleph.{u} 1).ord.ToType)ᵒᵈ ↪o X) :=
  ⟨fun f ↦ (isEmpty_omega1_embedding_of_hasSuslinProperty (X := Xᵒᵈ) hS).false f.dual⟩

/-- Every LOTS with the Suslin property has first-countable Dedekind completion. -/
theorem firstCountableTopology_dedekindCut_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X]
    [TopologicalSpace (DedekindCut X)] [OrderTopology (DedekindCut X)]
    (hS : HasSuslinProperty X) : FirstCountableTopology (DedekindCut X) :=
  (firstCountableTopology_of_no_omega1_embedding
    (isEmpty_omega1_embedding_of_hasSuslinProperty hS)
    (isEmpty_omega1_dual_embedding_of_hasSuslinProperty hS)).1

/-- Every LOTS with the Suslin property ($c(X) \le \aleph_0$) is first countable. -/
theorem firstCountableTopology_of_hasSuslinProperty {X : Type u} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] (hS : HasSuslinProperty X) :
    FirstCountableTopology X :=
  firstCountableTopology_of_no_omega1_embedding_self
    (isEmpty_omega1_embedding_of_hasSuslinProperty hS)
    (isEmpty_omega1_dual_embedding_of_hasSuslinProperty hS)

end SuslinAndDedekind

section Witnesses

/-- Non-vacuity witness on $\mathbb{R}$: $\mathbb{R}$ admits no order embedding of $\omega_1$. -/
theorem isEmpty_omega1_embedding_real : IsEmpty ((Cardinal.aleph.{0} 1).ord.ToType ↪o ℝ) :=
  isEmpty_omega1_embedding_of_hasSuslinProperty hasSuslinProperty_real

/-- Non-vacuity witness on $\mathbb{R}$: $\mathbb{R}$ admits no $\omega_1^{\mathrm{op}}$ copy. -/
theorem isEmpty_omega1_dual_embedding_real :
    IsEmpty (((Cardinal.aleph.{0} 1).ord.ToType)ᵒᵈ ↪o ℝ) :=
  isEmpty_omega1_dual_embedding_of_hasSuslinProperty hasSuslinProperty_real

/-- Sharpness witness for Dedekind completeness in
`OrderTopology.firstCountableTopology_dedekindComplete_dense_tfae`:
$\omega_1$ is first countable in its order topology despite embedding $\omega_1$. -/
theorem firstCountableTopology_omega1 :
    @FirstCountableTopology (Cardinal.aleph.{0} 1).ord.ToType (Preorder.topology _) := by
  let : TopologicalSpace (Cardinal.aleph.{0} 1).ord.ToType := Preorder.topology _
  have : OrderTopology (Cardinal.aleph.{0} 1).ord.ToType := ⟨rfl⟩
  refine ⟨fun a ↦ ?_⟩; rw [nhds_eq_order a]
  have hcnt : (Set.Iio a).Countable :=
    ((Cardinal.countable_Iio_of_lt_omega_one
      (lt_of_lt_of_eq a.toOrd.property (Cardinal.ord_aleph 1))).preimage
      (f := fun x : (Cardinal.aleph.{0} 1).ord.ToType ↦ x.toOrd.val)
      fun _ _ h ↦ ToType.mk.symm.injective (Subtype.ext h)).mono fun _ hx ↦
        ToType.mk.symm.strictMono hx
  have : Filter.IsCountablyGenerated (⨅ x ∈ Iio a, 𝓟 (Ioi x)) := by
    rw [show (⨅ x ∈ Iio a, 𝓟 (Ioi x)) = ⨅ x : ↥(Set.Iio a), 𝓟 (Ioi x.val) from iInf_subtype']
    have : Countable ↥(Set.Iio a) := hcnt.to_subtype; exact inferInstance
  have : Filter.IsCountablyGenerated (⨅ b ∈ Ioi a, 𝓟 (Iio b)) := by
    rw [show (⨅ b ∈ Ioi a, 𝓟 (Iio b)) = 𝓟 (Iio (succToType a)) from
      le_antisymm (iInf₂_le (succToType a) (lt_succToType a)) (le_iInf₂ fun b hab ↦
        principal_mono.mpr (Iio_subset_Iio <| by
          have hle : a.toOrd.val + 1 ≤ b.toOrd.val :=
            Order.succ_le_iff.mpr (ToType.mk.symm.strictMono hab)
          simpa [succToType] using ToType.mk.monotone (show
            (⟨a.toOrd.val + 1, add_one_lt_omega_one a.toOrd.property⟩ : Set.Iio _) ≤
                b.toOrd from hle)))]
    exact inferInstance
  exact inferInstance

/-- `WithTop ((Cardinal.aleph.{0} 1).ord.ToType)` is unconditionally Dedekind complete. -/
theorem isDedekindComplete_withTop_omega1 :
    ∀ A : Set (WithTop (Cardinal.aleph.{0} 1).ord.ToType), A.Nonempty →
      (∃ s, IsLUB A s) ∧ (∃ i, IsGLB A i) := fun A hA ↦ by
  let wf : WellFounded (· < · : WithTop (Cardinal.aleph.{0} 1).ord.ToType → _ → Prop) :=
    wellFounded_lt
  have hub_ne : (upperBounds A).Nonempty := ⟨⊤, fun _ _ ↦ le_top⟩
  exact ⟨⟨wf.min (upperBounds A) hub_ne, wf.min_mem _ hub_ne,
      fun _ hu ↦ le_of_not_gt (WellFounded.not_lt_min wf (hx := hu))⟩,
    ⟨wf.min A hA, fun _ ha ↦ le_of_not_gt (WellFounded.not_lt_min wf (hx := ha)),
      fun _ hb ↦ hb (wf.min_mem A hA)⟩⟩

/-- Non-tautology witness: $\omega_1 + 1 = \mathrm{WithTop}(\omega_1)$ is Dedekind complete and
embeds $\omega_1$, hence is not first countable in its order topology. -/
theorem not_firstCountableTopology_withTop_omega1 :
    ¬ @FirstCountableTopology (WithTop (Cardinal.aleph.{0} 1).ord.ToType)
      (Preorder.topology _) := by
  let : TopologicalSpace (WithTop (Cardinal.aleph.{0} 1).ord.ToType) := Preorder.topology _
  have : OrderTopology (WithTop (Cardinal.aleph.{0} 1).ord.ToType) := ⟨rfl⟩
  intro _
  exact (isEmpty_omega1_embedding_of_firstCountableTopology fun A hA ↦
    (isDedekindComplete_withTop_omega1 A hA).1).false
      (OrderEmbedding.ofStrictMono WithTop.some WithTop.coe_strictMono)

end Witnesses
end OrderTopology
