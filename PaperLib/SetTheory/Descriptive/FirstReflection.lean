module

public import PaperLib.SetTheory.Descriptive.OrdinalNorm
public import PaperLib.SetTheory.Descriptive.ProjectiveHierarchy
public import TauCeti.SetTheory.Descriptive.Tree
public import TauCeti.Topology.Instances.CantorSpace

import PaperLib.SetTheory.Descriptive.UniversalProjective

/-!
# $\boldsymbol{\Pi}^1_1$-Norms and the First Reflection Theorem

This module develops Suslin's characterization of $\boldsymbol{\Delta}^1_1$ sets on Polish Borel
spaces, Borel preimage closure of the projective pointclasses, Lusin–Sierpiński closure trees and
the $\boldsymbol{\Pi}^1_1$-norm theorem on Polish spaces, $\boldsymbol{\Pi}^1_1$-on-
$\boldsymbol{\Sigma}^1_1$ families of subsets, and Kechris's First Reflection Theorem.

## Main declarations

- `Descriptive.isProjectiveDelta_one_iff_measurableSet`,
  `Descriptive.IsProjectiveSigma.measurablySeparable`,
  `Measurable.isProjectiveDeltaMeasurable`,
  `Descriptive.IsProjectiveSigma.preimage_of_measurable`,
  `Descriptive.IsProjectivePi.preimage_of_measurable`,
  `Descriptive.IsProjectiveDelta.preimage_of_measurable`: Suslin's theorem identifying
  $\boldsymbol{\Delta}^1_1(X)$ with Borel sets on Polish Borel spaces, Lusin separation for
  $\boldsymbol{\Sigma}^1_1$ sets, and preimage closure of projective sets under Borel-measurable
  maps.
- `Descriptive.lusinTree`, `Descriptive.not_isWellFounded_lusinTree_iff`,
  `Descriptive.isWellFounded_lusinTree_iff`, `Descriptive.IsProjectivePi.exists_isGammaNorm`:
  Lusin–Sierpiński closure trees on `ℕ` and the $\boldsymbol{\Pi}^1_1$-norm property on Polish
  spaces.
- `Descriptive.IsPi11OnSigma11`, `Descriptive.isPi11OnSigma11_iff`,
  `Descriptive.isPi11OnSigma11_iff_analyticSet`,
  `Descriptive.IsPi11OnSigma11.exists_measurableSet_superset`,
  `Descriptive.IsPi11OnSigma11.exists_measurableSet_superset_of_analyticSet`:
  $\boldsymbol{\Pi}^1_1$-on-$\boldsymbol{\Sigma}^1_1$ families of sets, countable lattice closures,
  and the First Reflection Theorem.
- `Descriptive.isPi11OnSigma11_subsingleton`, `Descriptive.isPi11OnSigma11_subsingleton_real`,
  `Descriptive.not_isPi11OnSigma11_mem_zero_baire`: positive and negative witnesses on Polish
  spaces, `ℝ`, and Baire space `ℕ → ℕ`.

## References

* Tonatiuh Matos-Wiederhold, *A Concise Proof of the $L_0$ Dichotomy*, arXiv:2604.02589 (2026)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Function MeasureTheory Set TopologicalSpace

namespace Descriptive

section SuslinAndBorelPreimages

universe u v

/-- Every Borel-measurable map from a perfectly normal Borel space into a Borel space is
$\boldsymbol{\Delta}^1_n$-measurable for all `n : ℕ`. -/
theorem _root_.Measurable.isProjectiveDeltaMeasurable {X : Type u} {Y : Type v}
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [MeasurableSpace Y] [BorelSpace Y] (n : ℕ) {f : X → Y}
    (hf : Measurable f) :
    IsProjectiveDeltaMeasurable n f := by
  intro B hB
  have hBm : MeasurableSet B := by rwa [BorelSpace.measurable_eq (α := Y)]
  exact (hf hBm).isProjectiveDelta n

section SameUniverse

variable {X Y : Type u}

/-- **Lusin separation for $\boldsymbol{\Sigma}^1_1$ sets**: on a Polish Borel space `X`, any two
disjoint $\boldsymbol{\Sigma}^1_1$ subsets `A, B ⊆ X` are measurably separable (`MeasurablySeparable
A B`). -/
theorem IsProjectiveSigma.measurablySeparable [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A B : Set X} (hA : IsProjectiveSigma 1 A)
    (hB : IsProjectiveSigma 1 B) (hdisj : Disjoint A B) :
    MeasurablySeparable A B :=
  hA.analyticSet.measurablySeparable hB.analyticSet hdisj

/-- **Suslin's theorem (forward direction)**: on a Polish Borel space `X`, every
$\boldsymbol{\Delta}^1_1$ subset `A ⊆ X` is Borel measurable (`MeasurableSet A`). -/
theorem IsProjectiveDelta.measurableSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} (hA : IsProjectiveDelta 1 A) :
    MeasurableSet A := by
  rcases hA.isProjectiveSigma.measurablySeparable hA.isProjectivePi.isProjectiveSigma_compl
    disjoint_compl_right with ⟨B, hAB, hdisj, hBm⟩
  obtain rfl : A = B := hAB.antisymm (disjoint_compl_left_iff_subset.mp hdisj)
  exact hBm

/-- **Suslin's theorem**: on a Polish space `X` equipped with its Borel $\sigma$-algebra, a subset
`A ⊆ X` belongs to $\boldsymbol{\Delta}^1_1(X)$ if and only if `A` is Borel measurable
(`MeasurableSet A`). -/
theorem isProjectiveDelta_one_iff_measurableSet [TopologicalSpace X] [PolishSpace X]
    [MeasurableSpace X] [BorelSpace X] {A : Set X} :
    IsProjectiveDelta 1 A ↔ MeasurableSet A :=
  ⟨IsProjectiveDelta.measurableSet, MeasurableSet.isProjectiveDelta_one⟩

/-- Preimage closure of $\boldsymbol{\Sigma}^1_n$ under Borel-measurable maps from a perfectly
normal Borel space (in particular, any Polish Borel space) into a Polish Borel space. -/
theorem IsProjectiveSigma.preimage_of_measurable
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} {f : X → Y} (hf : Measurable f) {A : Set Y} (hA : IsProjectiveSigma n A) :
    IsProjectiveSigma n (f ⁻¹' A) :=
  hA.preimage_of_isProjectiveDeltaMeasurable (hf.isProjectiveDeltaMeasurable n)

/-- Preimage closure of $\boldsymbol{\Pi}^1_n$ under Borel-measurable maps from a perfectly normal
Borel space (in particular, any Polish Borel space) into a Polish Borel space. -/
theorem IsProjectivePi.preimage_of_measurable
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} {f : X → Y} (hf : Measurable f) {A : Set Y} (hA : IsProjectivePi n A) :
    IsProjectivePi n (f ⁻¹' A) :=
  hA.preimage_of_isProjectiveDeltaMeasurable (hf.isProjectiveDeltaMeasurable n)

/-- Preimage closure of $\boldsymbol{\Delta}^1_n$ under Borel-measurable maps from a perfectly
normal Borel space (in particular, any Polish Borel space) into a Polish Borel space. -/
theorem IsProjectiveDelta.preimage_of_measurable
    [TopologicalSpace X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace Y] [PolishSpace Y] [MeasurableSpace Y] [BorelSpace Y]
    {n : ℕ} {f : X → Y} (hf : Measurable f) {A : Set Y} (hA : IsProjectiveDelta n A) :
    IsProjectiveDelta n (f ⁻¹' A) :=
  hA.preimage_of_isProjectiveDeltaMeasurable (hf.isProjectiveDeltaMeasurable n)

end SameUniverse

end SuslinAndBorelPreimages

section LusinTreeAndPi11Norm

universe u

/-- The **Lusin–Sierpiński closure tree** `lusinTree f x : Descriptive.tree ℕ` associated to a map
`f : (ℕ → ℕ) → X` into a topological space `X` and a point `x : X`: a finite sequence `u : List ℕ`
belongs to `lusinTree f x` if and only if `x ∈ closure (f '' PiNat.wordCylinder u)`. -/
def lusinTree {X : Type u} [TopologicalSpace X] (f : (ℕ → ℕ) → X) (x : X) :
    Descriptive.tree ℕ where
  val := {u : List ℕ | x ∈ closure (f '' PiNat.wordCylinder u)}
  property _ a hx :=
    closure_mono (image_mono (List.prefix_append _ [a]).wordCylinder_subset) hx

/-- Definitional unfolding of `lusinTree` as a subset of `List ℕ`. -/
lemma lusinTree_def {X : Type u} [TopologicalSpace X] (f : (ℕ → ℕ) → X) (x : X) :
    (lusinTree f x : Set (List ℕ)) = {u : List ℕ | x ∈ closure (f '' PiNat.wordCylinder u)} := rfl

/-- Membership characterization for `lusinTree`. -/
@[simp, grind =]
lemma mem_lusinTree_iff {X : Type u} [TopologicalSpace X] {f : (ℕ → ℕ) → X} {x : X}
    {u : List ℕ} :
    u ∈ lusinTree f x ↔ x ∈ closure (f '' PiNat.wordCylinder u) := Iff.rfl

/-- For every finite sequence `u : List ℕ`, the set `{x : X | u ∈ lusinTree f x}` is closed in
`X`. -/
theorem isClosed_setOf_mem_lusinTree {X : Type u} [TopologicalSpace X] (f : (ℕ → ℕ) → X)
    (u : List ℕ) :
    IsClosed {x : X | u ∈ lusinTree f x} :=
  isClosed_closure

/-- In a Hausdorff space `X`, for any continuous map `f : (ℕ → ℕ) → X`, the tree `lusinTree f x` is
ill-founded if and only if `x ∈ Set.range f`. -/
theorem not_isWellFounded_lusinTree_iff {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {x : X} :
    ¬ Descriptive.Tree.IsWellFounded (lusinTree f x) ↔ x ∈ range f := by
  rw [Descriptive.Tree.not_isWellFounded_iff]
  constructor
  · rintro ⟨α, hα⟩
    refine ⟨α, ?_⟩
    by_contra hne_fx
    obtain ⟨U, V, hU, hV, hxU, hfV, hdisj⟩ := t2_separation (Ne.symm hne_fx)
    rcases isOpen_pi_iff.mp (hV.preimage hf) α hfV with ⟨I, v, hv, hIsub⟩
    let n : ℕ := I.sup id + 1
    have hn_sub : PiNat.cylinder α n ⊆ f ⁻¹' V := by
      intro β hβ
      refine hIsub fun i hiI ↦ ?_
      have hi_lt : i < n := Nat.lt_succ_of_le (Finset.le_sup (f := id) hiI)
      rw [PiNat.mem_cylinder_iff.mp hβ i hi_lt]
      exact (hv i hiI).2
    have hword_eq : PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) = PiNat.cylinder α n := by
      rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
    have hsub_compl : f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i) ⊆ Uᶜ := by
      rw [hword_eq]
      rintro _ ⟨β, hβ, rfl⟩
      exact Set.disjoint_right.mp hdisj (hn_sub hβ)
    have hcl_sub : closure (f '' PiNat.wordCylinder (List.ofFn fun i : Fin n ↦ α i)) ⊆ Uᶜ :=
      (isClosed_compl_iff.mpr hU).closure_subset_iff.mpr hsub_compl
    exact hcl_sub (hα n) hxU
  · rintro ⟨α, rfl⟩
    refine ⟨α, fun n ↦ subset_closure ⟨α, ?_, rfl⟩⟩
    rw [← PiNat.reverse_res, PiNat.wordCylinder_reverse_res]
    exact PiNat.self_mem_cylinder α n

/-- In a Hausdorff space `X`, for any continuous map `f : (ℕ → ℕ) → X`, the tree `lusinTree f x` is
well-founded if and only if `x ∉ Set.range f`. -/
theorem isWellFounded_lusinTree_iff {X : Type u} [TopologicalSpace X] [T2Space X]
    {f : (ℕ → ℕ) → X} (hf : Continuous f) {x : X} :
    Descriptive.Tree.IsWellFounded (lusinTree f x) ↔ x ∉ range f := by
  rw [← not_iff_not, not_not, not_isWellFounded_lusinTree_iff hf]

/-- One-step immediate-extension tree embedding from `S : Descriptive.tree ℕ` into
`T : Descriptive.tree ℕ`, witnessing `rank S ≤ rank T` when `T` is well-founded. -/
private def TreeEmbedLe (S T : Descriptive.tree ℕ) : Prop :=
  ∃ g : List ℕ → List ℕ,
    g [] = [] ∧
    ([] ∈ S → [] ∈ T) ∧
    ∀ (u : List ℕ) (a : ℕ), u ++ [a] ∈ S →
      ∃ b : ℕ, g (u ++ [a]) = g u ++ [b] ∧ g (u ++ [a]) ∈ T

private def snocStepPair (step : List ℕ → List ℕ → ℕ → List ℕ) :
    List ℕ × List ℕ → ℕ → List ℕ × List ℕ :=
  fun p a ↦ (p.1 ++ [a], step p.1 p.2 a)

private lemma fst_foldl_snocStepPair (step : List ℕ → List ℕ → ℕ → List ℕ) (root u : List ℕ) :
    (u.foldl (snocStepPair step) ([], root)).1 = u := by
  induction u using List.reverseRecOn with
  | nil => rfl
  | append_singleton u a ih => simp [List.foldl_append, snocStepPair, ih]

private def recOnSnoc (root : List ℕ) (step : List ℕ → List ℕ → ℕ → List ℕ) (u : List ℕ) :
    List ℕ :=
  (u.foldl (snocStepPair step) ([], root)).2

private lemma recOnSnoc_nil (root : List ℕ) (step : List ℕ → List ℕ → ℕ → List ℕ) :
    recOnSnoc root step [] = root := rfl

private lemma recOnSnoc_append_singleton (root : List ℕ) (step : List ℕ → List ℕ → ℕ → List ℕ)
    (u : List ℕ) (a : ℕ) :
    recOnSnoc root step (u ++ [a]) = step u (recOnSnoc root step u) a := by
  simp [recOnSnoc, List.foldl_append, snocStepPair, fst_foldl_snocStepPair]

private lemma treeEmbedLe_iff_isWellFounded_and_rank_le {S T : Descriptive.tree ℕ}
    (hT : Descriptive.Tree.IsWellFounded T) :
    TreeEmbedLe S T ↔
      Descriptive.Tree.IsWellFounded S ∧ Descriptive.Tree.rank S ≤ Descriptive.Tree.rank T := by
  constructor
  · rintro ⟨g, hnil, hroot, hstep⟩
    have hmem : ∀ u : List ℕ, u ∈ S → g u ∈ T := by
      intro u
      induction u using List.reverseRecOn with
      | nil => intro hu; rw [hnil]; exact hroot hu
      | append_singleton u a _ =>
        intro hua
        obtain ⟨_, _, hgT⟩ := hstep u a hua
        exact hgT
    let φ : S → T := fun u ↦ ⟨g u.val, hmem u.val u.property⟩
    have hS : Descriptive.Tree.IsWellFounded S := by
      rw [Descriptive.Tree.isWellFounded_iff]
      rw [Descriptive.Tree.isWellFounded_iff] at hT
      refine Subrelation.wf (r := InvImage (Descriptive.Tree.ChildRel T) φ) ?_ (InvImage.wf φ hT)
      rintro v u hv
      rw [Descriptive.Tree.childRel_iff] at hv
      obtain ⟨a, hva⟩ := hv
      have hua : u.val ++ [a] ∈ S := hva ▸ v.property
      obtain ⟨b, hgb, _⟩ := hstep u.val a hua
      exact Descriptive.Tree.childRel_iff.mpr ⟨b, by simp [φ, hva, hgb]⟩
    refine ⟨hS, ?_⟩
    by_cases hnilS : [] ∈ S
    · have hnode : ∀ u : S,
          Descriptive.Tree.rank (Descriptive.Tree.subAt S u.val) ≤
            Descriptive.Tree.rank (Descriptive.Tree.subAt T (g u.val)) := by
        intro u
        induction u using (Descriptive.Tree.isWellFounded_iff.mp hS).induction with
        | h u ih =>
          rw [hS.rank_subAt_eq_succ_iSup u.property, hT.rank_subAt_eq_succ_iSup
              (hmem u.val u.property)]
          refine Order.succ_le_succ (Ordinal.iSup_le fun a ↦ ?_)
          by_cases hua : u.val ++ [a] ∈ S
          · have hchild : Descriptive.Tree.ChildRel S ⟨u.val ++ [a], hua⟩ u :=
              Descriptive.Tree.childRel_iff.mpr ⟨a, rfl⟩
            obtain ⟨b, hgb, _⟩ := hstep u.val a hua
            exact (ih ⟨u.val ++ [a], hua⟩ hchild).trans
              (hgb ▸ Ordinal.le_iSup
                (fun b' : ℕ ↦ Descriptive.Tree.rank (Descriptive.Tree.subAt T (g u.val ++ [b']))) b)
          · rw [Descriptive.Tree.rank_subAt_eq_zero_of_notMem hua]
            exact zero_le
      simpa [hnil] using hnode ⟨[], hnilS⟩
    · rw [Descriptive.Tree.rank_eq_zero_of_notMem hnilS]
      exact zero_le
  · rintro ⟨hS, hle⟩
    by_cases hnilS : [] ∈ S
    · have hnilT : [] ∈ T := by
        by_contra hnot
        have hpos := hS.rank_pos hnilS
        rw [Descriptive.Tree.rank_eq_zero_of_notMem hnot] at hle
        exact hpos.not_ge hle
      classical
      let cond (u w : List ℕ) (a b : ℕ) : Prop :=
        w ++ [b] ∈ T ∧
          Descriptive.Tree.rank (Descriptive.Tree.subAt S (u ++ [a])) ≤
            Descriptive.Tree.rank (Descriptive.Tree.subAt T (w ++ [b]))
      let step (u w : List ℕ) (a : ℕ) : List ℕ :=
        if h : ∃ b : ℕ, cond u w a b then w ++ [h.choose] else []
      let g : List ℕ → List ℕ := recOnSnoc [] step
      have hex_step : ∀ (u w : List ℕ) (a : ℕ),
          u ++ [a] ∈ S → w ∈ T →
          Descriptive.Tree.rank (Descriptive.Tree.subAt S u) ≤
            Descriptive.Tree.rank (Descriptive.Tree.subAt T w) →
          ∃ b : ℕ, cond u w a b := by
        intro u w a hua hw hrle
        have hu : u ∈ S := Descriptive.Tree.mem_of_append hua
        let γ : Ordinal.{0} :=
          ⨆ c : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt S ((u ++ [a]) ++ [c]))
        have hsucc_eq : Descriptive.Tree.rank (Descriptive.Tree.subAt S (u ++ [a])) =
            Order.succ γ := hS.rank_subAt_eq_succ_iSup hua
        have h1 : Order.succ γ ≤
            ⨆ a' : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt S (u ++ [a'])) := by
          rw [← hsucc_eq]
          exact Ordinal.le_iSup
            (fun a' : ℕ ↦ Descriptive.Tree.rank (Descriptive.Tree.subAt S (u ++ [a']))) a
        rw [hS.rank_subAt_eq_succ_iSup hu, hT.rank_subAt_eq_succ_iSup hw,
          Order.succ_le_succ_iff] at hrle
        have hlt_iSup : γ <
            ⨆ b : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt T (w ++ [b])) :=
          (Order.lt_succ γ).trans_le (h1.trans hrle)
        obtain ⟨b, hb⟩ := Ordinal.lt_iSup_iff.mp hlt_iSup
        have hwb : w ++ [b] ∈ T := by
          by_contra hnot
          rw [Descriptive.Tree.rank_subAt_eq_zero_of_notMem hnot] at hb
          exact zero_le.not_gt hb
        exact ⟨b, hwb, hsucc_eq ▸ Order.succ_le_of_lt hb⟩
      have hinv : ∀ u : List ℕ, u ∈ S →
          g u ∈ T ∧
            Descriptive.Tree.rank (Descriptive.Tree.subAt S u) ≤
              Descriptive.Tree.rank (Descriptive.Tree.subAt T (g u)) := by
        intro u
        induction u using List.reverseRecOn with
        | nil =>
          intro _
          simpa [g, recOnSnoc_nil, hnilT] using hle
        | append_singleton u a ih =>
          intro hua
          obtain ⟨hguT, hgu_le⟩ := ih (Descriptive.Tree.mem_of_append hua)
          have hex := hex_step u (g u) a hua hguT hgu_le
          have hgeq : g (u ++ [a]) = g u ++ [hex.choose] := by
            simp [g, recOnSnoc_append_singleton, step, hex]
          rw [hgeq]
          exact hex.choose_spec
      refine ⟨g, recOnSnoc_nil [] step, fun _ ↦ hnilT, fun u a hua ↦ ?_⟩
      obtain ⟨hguT, hgu_le⟩ := hinv u (Descriptive.Tree.mem_of_append hua)
      have hex := hex_step u (g u) a hua hguT hgu_le
      refine ⟨hex.choose, ?_, ?_⟩
      · simp [g, recOnSnoc_append_singleton, step, hex]
      · simpa [g, recOnSnoc_append_singleton, step, hex] using hex.choose_spec.1
    · exact ⟨fun _ ↦ [], rfl, fun h ↦ False.elim (hnilS h),
        fun u a hua ↦ False.elim (hnilS (Descriptive.Tree.mem_of_prefix List.nil_prefix hua))⟩

private lemma isWellFounded_and_rank_lt_iff {S T : Descriptive.tree ℕ}
    (hT : Descriptive.Tree.IsWellFounded T) :
    (Descriptive.Tree.IsWellFounded S ∧ Descriptive.Tree.rank S < Descriptive.Tree.rank T) ↔
      (([] ∉ S ∧ [] ∈ T) ∨
        ∃ b₀ : ℕ, [b₀] ∈ T ∧ TreeEmbedLe S (Descriptive.Tree.subAt T [b₀])) := by
  constructor
  · rintro ⟨hS, hlt⟩
    have hnilT : [] ∈ T := by
      by_contra hnot
      rw [Descriptive.Tree.rank_eq_zero_of_notMem hnot] at hlt
      exact zero_le.not_gt hlt
    by_cases hnilS : [] ∈ S
    · right
      let γ : Ordinal.{0} := ⨆ a : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt S [a])
      have hS_eq : Descriptive.Tree.rank S = Order.succ γ := hS.rank_eq_succ_iSup hnilS
      rw [hS_eq, hT.rank_eq_succ_iSup hnilT, Order.lt_succ_iff] at hlt
      have hlt_iSup : γ < ⨆ b₀ : ℕ, Descriptive.Tree.rank (Descriptive.Tree.subAt T [b₀]) :=
        (Order.lt_succ γ).trans_le hlt
      obtain ⟨b₀, hb₀⟩ := Ordinal.lt_iSup_iff.mp hlt_iSup
      have hb₀T : [b₀] ∈ T := by
        by_contra hnot
        rw [Descriptive.Tree.rank_subAt_eq_zero_of_notMem hnot] at hb₀
        exact zero_le.not_gt hb₀
      refine ⟨b₀, hb₀T, (treeEmbedLe_iff_isWellFounded_and_rank_le (hT.subAt [b₀])).mpr ⟨hS, ?_⟩⟩
      rw [hS_eq]
      exact Order.succ_le_of_lt hb₀
    · exact Or.inl ⟨hnilS, hnilT⟩
  · rintro (⟨hnilS, hnilT⟩ | ⟨b₀, hb₀T, hemb⟩)
    · refine ⟨?_, ?_⟩
      · rw [Descriptive.Tree.tree_eq_bot.mpr hnilS]
        exact Descriptive.Tree.isWellFounded_bot
      · rw [Descriptive.Tree.rank_eq_zero_of_notMem hnilS]
        exact hT.rank_pos hnilT
    · obtain ⟨hS, hrle⟩ := (treeEmbedLe_iff_isWellFounded_and_rank_le (hT.subAt [b₀])).mp hemb
      have hnilT : [] ∈ T := Descriptive.Tree.mem_of_prefix List.nil_prefix hb₀T
      refine ⟨hS, ?_⟩
      rw [hT.rank_eq_succ_iSup hnilT]
      exact (hrle.trans (Ordinal.le_iSup
        (fun b : ℕ ↦ Descriptive.Tree.rank (Descriptive.Tree.subAt T [b])) b₀)).trans_lt
        (Order.lt_succ _)

private lemma treeEmbedLe_iff_exists_baire (S T : Descriptive.tree ℕ) :
    TreeEmbedLe S T ↔
      ∃ α : ℕ → ℕ,
        Denumerable.ofNat (List ℕ) (α (Encodable.encode ([] : List ℕ))) = [] ∧
        ([] ∈ S → [] ∈ T) ∧
        ∀ (u : List ℕ) (a : ℕ), u ++ [a] ∈ S →
          ∃ b : ℕ,
            Denumerable.ofNat (List ℕ) (α (Encodable.encode (u ++ [a]))) =
              Denumerable.ofNat (List ℕ) (α (Encodable.encode u)) ++ [b] ∧
            Denumerable.ofNat (List ℕ) (α (Encodable.encode (u ++ [a]))) ∈ T := by
  constructor
  · rintro ⟨g, hnil, hroot, hstep⟩
    refine ⟨fun n ↦ Encodable.encode (g (Denumerable.ofNat (List ℕ) n)), ?_, hroot, ?_⟩
    · simpa [Denumerable.ofNat_encode] using hnil
    · intro u a hua
      simpa [Denumerable.ofNat_encode] using hstep u a hua
  · rintro ⟨α, hnil, hroot, hstep⟩
    exact ⟨fun u ↦ Denumerable.ofNat (List ℕ) (α (Encodable.encode u)), hnil, hroot, hstep⟩

private lemma isProjectiveSigma_one_setOf_treeEmbedLe_lusinTree {X : Type u} [TopologicalSpace X]
    [PolishSpace X] (f : (ℕ → ℕ) → X) (w : List ℕ) :
    IsProjectiveSigma 1
      {p : X × X | TreeEmbedLe (lusinTree f p.2) (Descriptive.Tree.subAt (lusinTree f p.1) w)} := by
  let dec : ℕ → List ℕ := Denumerable.ofNat (List ℕ)
  let enc : List ℕ → ℕ := Encodable.encode
  let M_rootEq : Set ((X × X) × (ℕ → ℕ)) := {q | dec (q.2 (enc [])) = []}
  let M_rootMem : Set ((X × X) × (ℕ → ℕ)) :=
    {q | [] ∉ lusinTree f q.1.2} ∪ {q | w ∈ lusinTree f q.1.1}
  let M_step (u : List ℕ) (a : ℕ) : Set ((X × X) × (ℕ → ℕ)) :=
    {q | u ++ [a] ∉ lusinTree f q.1.2} ∪
      ⋃ b : ℕ,
        ({q | dec (q.2 (enc (u ++ [a]))) = dec (q.2 (enc u)) ++ [b]} ∩
          ⋃ m : ℕ,
            ({q | q.2 (enc (u ++ [a])) = m} ∩
              {q | w ++ dec m ∈ lusinTree f q.1.1}))
  let M : Set ((X × X) × (ℕ → ℕ)) :=
    M_rootEq ∩ M_rootMem ∩ ⋂ u : List ℕ, ⋂ a : ℕ, M_step u a
  have hEq :
      {p : X × X | TreeEmbedLe (lusinTree f p.2) (Descriptive.Tree.subAt (lusinTree f p.1) w)} =
        Prod.fst '' M := by
    ext ⟨x, y⟩
    simp only [mem_ofPred_eq, treeEmbedLe_iff_exists_baire, Descriptive.Tree.mem_subAt,
      List.append_nil, mem_image, Prod.exists, M, M_rootEq, M_rootMem, M_step, dec, enc,
      mem_inter_iff, mem_union, mem_iInter, mem_iUnion]
    constructor
    · rintro ⟨α, hnil, hroot, hstep⟩
      refine ⟨x, y, α, ⟨⟨hnil, by tauto⟩, fun u a ↦ ?_⟩, rfl⟩
      by_cases hua : u ++ [a] ∈ lusinTree f y
      · obtain ⟨b, hdec, hmem⟩ := hstep u a hua
        exact Or.inr ⟨b, hdec, α (Encodable.encode (u ++ [a])), rfl, hmem⟩
      · exact Or.inl hua
    · rintro ⟨_, _, α, ⟨⟨hnil, hroot⟩, hstep⟩, hxy⟩
      cases hxy
      refine ⟨α, hnil, by tauto, fun u a hua ↦ ?_⟩
      rcases hstep u a with hnot | ⟨b, hdec, m, rfl, hmem⟩
      · exact False.elim (hnot hua)
      · exact ⟨b, hdec, hmem⟩
  rw [hEq]
  refine IsProjectiveSigma.fst_image ?_
  have hM_rootEq : IsProjectiveSigma 1 M_rootEq := by
    have hclop : IsClopen M_rootEq :=
      (isClopen_discrete {k : ℕ | dec k = []}).preimage
        ((continuous_apply (enc [])).comp continuous_snd)
    exact (hclop.isProjectiveDelta 1).isProjectiveSigma
  have hM_rootMem : IsProjectiveSigma 1 M_rootMem := by
    have h₁ : IsOpen {q : (X × X) × (ℕ → ℕ) | [] ∉ lusinTree f q.1.2} :=
      (isClosed_setOf_mem_lusinTree f []).isOpen_compl.preimage
        (continuous_snd.comp continuous_fst)
    have h₂ : IsClosed {q : (X × X) × (ℕ → ℕ) | w ∈ lusinTree f q.1.1} :=
      (isClosed_setOf_mem_lusinTree f w).preimage (continuous_fst.comp continuous_fst)
    exact h₁.isProjectiveSigma_one.union h₂.isProjectiveSigma_one
  have hM_steps : IsProjectiveSigma 1 (⋂ u : List ℕ, ⋂ a : ℕ, M_step u a) := by
    refine IsProjectiveSigma.iInter fun u ↦ IsProjectiveSigma.iInter fun a ↦ ?_
    have hopen : IsOpen {q : (X × X) × (ℕ → ℕ) | u ++ [a] ∉ lusinTree f q.1.2} :=
      (isClosed_setOf_mem_lusinTree f (u ++ [a])).isOpen_compl.preimage
        (continuous_snd.comp continuous_fst)
    refine hopen.isProjectiveSigma_one.union (IsProjectiveSigma.iUnion fun b ↦ ?_)
    have hclop_b : IsClopen
        {q : (X × X) × (ℕ → ℕ) | dec (q.2 (enc (u ++ [a]))) = dec (q.2 (enc u)) ++ [b]} := by
      let S : Set (ℕ × ℕ) := {r : ℕ × ℕ | dec r.1 = dec r.2 ++ [b]}
      let coord : (X × X) × (ℕ → ℕ) → ℕ × ℕ :=
        fun q ↦ (q.2 (enc (u ++ [a])), q.2 (enc u))
      have hcoord : Continuous coord :=
        (((continuous_apply (enc (u ++ [a]))).comp continuous_snd).prodMk
          ((continuous_apply (enc u)).comp continuous_snd))
      exact (isClopen_discrete S).preimage hcoord
    refine (hclop_b.isProjectiveDelta 1).isProjectiveSigma.inter
      (IsProjectiveSigma.iUnion fun m ↦ ?_)
    have hclop_m : IsClopen {q : (X × X) × (ℕ → ℕ) | q.2 (enc (u ++ [a])) = m} :=
      (isClopen_discrete ({m} : Set ℕ)).preimage
        ((continuous_apply (enc (u ++ [a]))).comp continuous_snd)
    have hcl_w : IsClosed {q : (X × X) × (ℕ → ℕ) | w ++ dec m ∈ lusinTree f q.1.1} :=
      (isClosed_setOf_mem_lusinTree f (w ++ dec m)).preimage (continuous_fst.comp continuous_fst)
    exact (hclop_m.isProjectiveDelta 1).isProjectiveSigma.inter hcl_w.isProjectiveSigma_one
  exact (hM_rootEq.inter hM_rootMem).inter hM_steps

/-- **The $\boldsymbol{\Pi}^1_1$-norm property on Polish spaces**: every coanalytic subset
`C ∈ 𝚷¹₁(X)` (`IsProjectivePi 1 C`) of a Polish space `X` admits an ordinal norm
`φ : OrdinalNorm.{u, 0} C` that is a $\boldsymbol{\Pi}^1_1$-norm
(`IsGammaNorm {R : Set (X × X) | IsProjectivePi 1 R} C φ`). -/
theorem IsProjectivePi.exists_isGammaNorm {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {C : Set X} (hC : IsProjectivePi 1 C) :
    ∃ φ : OrdinalNorm.{u, 0} C, IsGammaNorm {R : Set (X × X) | IsProjectivePi 1 R} C φ := by
  rcases Cᶜ.eq_empty_or_nonempty with hCc_empty | hCc_ne
  · have hC_univ : C = Set.univ := compl_empty_iff.mp hCc_empty
    let φ : OrdinalNorm.{u, 0} C := fun _ ↦ 0
    refine ⟨φ, (isGammaNorm_iff _ C φ).mpr ⟨?_, ?_⟩⟩
    · have hle_eq : {p : X × X | OrdinalNorm.LeStar φ p.1 p.2} = Set.univ := by
        ext ⟨x, y⟩
        simp [OrdinalNorm.leStar_iff, hC_univ, φ]
      rw [hle_eq]
      exact IsProjectivePi.univ 1
    · have hlt_eq : {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} = ∅ := by
        ext ⟨x, y⟩
        simp [OrdinalNorm.ltStar_iff, hC_univ, φ]
      rw [hlt_eq]
      exact IsProjectivePi.empty 1
  · obtain ⟨γ, _, _, g, hg_cont, hg_range⟩ :=
      analyticSet_iff_exists_polishSpace_range.mp hC.isProjectiveSigma_compl.analyticSet
    rcases hCc_ne with ⟨x₀, hx₀⟩
    rw [← hg_range] at hx₀
    rcases hx₀ with ⟨z₀, _⟩
    have : Nonempty γ := ⟨z₀⟩
    obtain ⟨e, he_cont, he_surj⟩ := PolishSpace.exists_nat_nat_continuous_surjective γ
    let f : (ℕ → ℕ) → X := g ∘ e
    have hf_cont : Continuous f := hg_cont.comp he_cont
    have hf_range : range f = Cᶜ := (he_surj.range_comp g).trans hg_range
    have hwf_iff : ∀ z : X, Descriptive.Tree.IsWellFounded (lusinTree f z) ↔ z ∈ C := by
      intro z
      rw [isWellFounded_lusinTree_iff hf_cont, hf_range, mem_compl_iff, not_not]
    let φ : OrdinalNorm.{u, 0} C := fun x ↦ Descriptive.Tree.rank (lusinTree f x.val)
    let R_le : Set (X × X) :=
      {p : X × X |
        TreeEmbedLe (lusinTree f p.2) (Descriptive.Tree.subAt (lusinTree f p.1) [])}
    let R_lt : Set (X × X) :=
      ({p : X × X | [] ∉ lusinTree f p.2} ∩ {p : X × X | [] ∈ lusinTree f p.1}) ∪
        ⋃ b₀ : ℕ,
          ({p : X × X | [b₀] ∈ lusinTree f p.1} ∩
            {p : X × X |
              TreeEmbedLe (lusinTree f p.2) (Descriptive.Tree.subAt (lusinTree f p.1) [b₀])})
    have hR_le_sig : IsProjectiveSigma 1 R_le :=
      isProjectiveSigma_one_setOf_treeEmbedLe_lusinTree f []
    have hR_lt_sig : IsProjectiveSigma 1 R_lt := by
      have h₁ : IsOpen {p : X × X | [] ∉ lusinTree f p.2} :=
        (isClosed_setOf_mem_lusinTree f []).isOpen_compl.preimage continuous_snd
      have h₂ : IsClosed {p : X × X | [] ∈ lusinTree f p.1} :=
        (isClosed_setOf_mem_lusinTree f []).preimage continuous_fst
      refine (h₁.isProjectiveSigma_one.inter h₂.isProjectiveSigma_one).union
        (IsProjectiveSigma.iUnion fun b₀ ↦ ?_)
      have hb₀_cl : IsClosed {p : X × X | [b₀] ∈ lusinTree f p.1} :=
        (isClosed_setOf_mem_lusinTree f [b₀]).preimage continuous_fst
      exact hb₀_cl.isProjectiveSigma_one.inter
        (isProjectiveSigma_one_setOf_treeEmbedLe_lusinTree f [b₀])
    refine ⟨φ, (isGammaNorm_iff _ C φ).mpr ⟨?_, ?_⟩⟩
    · have hle_eq : {p : X × X | OrdinalNorm.LeStar φ p.1 p.2} =
          (Prod.fst ⁻¹' C) ∩ R_ltᶜ := by
        ext ⟨x, y⟩
        rw [mem_ofPred_eq, OrdinalNorm.leStar_iff_mem_and_not_ltStar, mem_inter_iff, mem_preimage,
          mem_compl_iff]
        refine and_congr_right fun hxC ↦ not_congr ?_
        have hTx : Descriptive.Tree.IsWellFounded (lusinTree f x) := (hwf_iff x).mpr hxC
        have hlt_iff : OrdinalNorm.LtStar φ y x ↔
            Descriptive.Tree.IsWellFounded (lusinTree f y) ∧
              Descriptive.Tree.rank (lusinTree f y) < Descriptive.Tree.rank (lusinTree f x) := by
          rw [OrdinalNorm.ltStar_iff]
          constructor
          · rintro ⟨hyC, hlt⟩
            exact ⟨(hwf_iff y).mpr hyC, hlt hxC⟩
          · rintro ⟨hTy, hlt⟩
            exact ⟨(hwf_iff y).mp hTy, fun _ ↦ hlt⟩
        rw [hlt_iff, isWellFounded_and_rank_lt_iff hTx]
        simp [R_lt]
      rw [hle_eq]
      exact (hC.preimage continuous_fst).inter hR_lt_sig.isProjectivePi_compl
    · have hlt_eq : {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} =
          (Prod.fst ⁻¹' C) ∩ R_leᶜ := by
        ext ⟨x, y⟩
        rw [mem_ofPred_eq, OrdinalNorm.ltStar_iff_mem_and_not_leStar, mem_inter_iff, mem_preimage,
          mem_compl_iff]
        refine and_congr_right fun hxC ↦ not_congr ?_
        have hTx : Descriptive.Tree.IsWellFounded (lusinTree f x) := (hwf_iff x).mpr hxC
        have hle_iff : OrdinalNorm.LeStar φ y x ↔
            Descriptive.Tree.IsWellFounded (lusinTree f y) ∧
              Descriptive.Tree.rank (lusinTree f y) ≤ Descriptive.Tree.rank (lusinTree f x) := by
          rw [OrdinalNorm.leStar_iff]
          constructor
          · rintro ⟨hyC, hle⟩
            exact ⟨(hwf_iff y).mpr hyC, hle hxC⟩
          · rintro ⟨hTy, hle⟩
            exact ⟨(hwf_iff y).mp hTy, fun _ ↦ hle⟩
        rw [hle_iff]
        simpa [R_le] using (treeEmbedLe_iff_isWellFounded_and_rank_le hTx).symm
      rw [hlt_eq]
      exact (hC.preimage continuous_fst).inter hR_le_sig.isProjectivePi_compl

end LusinTreeAndPi11Norm

section FirstReflectionTheorem

universe u

/-- A family `Φ : Set (Set X)` of subsets of a topological space `X : Type u` is
**$\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$** (`Descriptive.IsPi11OnSigma11 Φ`) if for
every Polish space `Y : Type u` and every $\boldsymbol{\Sigma}^1_1$ subset `A : Set (Y × X)`, the
section-membership set `{y : Y | {x : X | (y, x) ∈ A} ∈ Φ}` belongs to $\boldsymbol{\Pi}^1_1(Y)$. -/
def IsPi11OnSigma11 {X : Type u} [TopologicalSpace X] (Φ : Set (Set X)) : Prop :=
  ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] (A : Set (Y × X)),
    IsProjectiveSigma 1 A → IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ}

/-- Definitional equality unfolding `IsPi11OnSigma11`. -/
lemma isPi11OnSigma11_def {X : Type u} [TopologicalSpace X] (Φ : Set (Set X)) :
    IsPi11OnSigma11 Φ =
      (∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] (A : Set (Y × X)),
        IsProjectiveSigma 1 A → IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ}) := rfl

/-- Unfolding equivalence for `IsPi11OnSigma11`. -/
@[simp, grind =]
lemma isPi11OnSigma11_iff {X : Type u} [TopologicalSpace X] {Φ : Set (Set X)} :
    IsPi11OnSigma11 Φ ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] (A : Set (Y × X)),
        IsProjectiveSigma 1 A → IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ} := Iff.rfl

/-- On a Polish space `X`, `IsPi11OnSigma11 Φ` is equivalent to requiring that for every Polish
space `Y` and every analytic subset `A ⊆ Y × X` (`MeasureTheory.AnalyticSet A`), the section set
`{y : Y | {x : X | (y, x) ∈ A} ∈ Φ}` belongs to $\boldsymbol{\Pi}^1_1(Y)$. -/
theorem isPi11OnSigma11_iff_analyticSet {X : Type u} [TopologicalSpace X] [PolishSpace X]
    {Φ : Set (Set X)} :
    IsPi11OnSigma11 Φ ↔
      ∀ (Y : Type u) [TopologicalSpace Y] [PolishSpace Y] (A : Set (Y × X)),
        AnalyticSet A → IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ} := by
  rw [isPi11OnSigma11_iff]
  exact ⟨fun h Y _ _ A hA ↦ h Y A hA.isProjectiveSigma_one,
    fun h Y _ _ A hA ↦ h Y A hA.analyticSet⟩

/-- Applying `IsPi11OnSigma11` to a $\boldsymbol{\Sigma}^1_1$ relation `A : Set (Y × X)` with
Polish parameter space `Y`. -/
lemma IsPi11OnSigma11.isProjectivePi_section {X Y : Type u} [TopologicalSpace X]
    [TopologicalSpace Y] [PolishSpace Y] {Φ : Set (Set X)} (hΦ : IsPi11OnSigma11 Φ)
    {A : Set (Y × X)} (hA : IsProjectiveSigma 1 A) :
    IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ} :=
  hΦ Y A hA

/-- Applying `IsPi11OnSigma11` to an analytic relation `A : Set (Y × X)` on Polish spaces `Y` and
`X`. -/
lemma IsPi11OnSigma11.isProjectivePi_section_of_analyticSet {X Y : Type u} [TopologicalSpace X]
    [PolishSpace X] [TopologicalSpace Y] [PolishSpace Y] {Φ : Set (Set X)}
    (hΦ : IsPi11OnSigma11 Φ) {A : Set (Y × X)} (hA : AnalyticSet A) :
    IsProjectivePi 1 {y : Y | {x : X | (y, x) ∈ A} ∈ Φ} :=
  hΦ Y A hA.isProjectiveSigma_one

/-- The empty family `∅ : Set (Set X)` is $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$. -/
@[grind .]
lemma isPi11OnSigma11_empty {X : Type u} [TopologicalSpace X] :
    IsPi11OnSigma11 (∅ : Set (Set X)) := by
  intro Y _ _ A _
  simp

/-- The universal family `Set.univ : Set (Set X)` is $\boldsymbol{\Pi}^1_1$ on
$\boldsymbol{\Sigma}^1_1$. -/
@[grind .]
lemma isPi11OnSigma11_univ {X : Type u} [TopologicalSpace X] :
    IsPi11OnSigma11 (univ : Set (Set X)) := by
  intro Y _ _ A _
  simp

/-- Closure of `IsPi11OnSigma11` under countable unions. -/
theorem IsPi11OnSigma11.iUnion {X : Type u} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {Φ : ι → Set (Set X)} (hΦ : ∀ i, IsPi11OnSigma11 (Φ i)) :
    IsPi11OnSigma11 (⋃ i, Φ i) := by
  intro Y _ _ A hA
  have hEq : {y : Y | {x : X | (y, x) ∈ A} ∈ ⋃ i, Φ i} =
      ⋃ i, {y : Y | {x : X | (y, x) ∈ A} ∈ Φ i} := by ext y; simp
  rw [hEq]
  exact IsProjectivePi.iUnion fun i ↦ hΦ i Y A hA

/-- Closure of `IsPi11OnSigma11` under binary unions. -/
theorem IsPi11OnSigma11.union {X : Type u} [TopologicalSpace X] {Φ Ψ : Set (Set X)}
    (hΦ : IsPi11OnSigma11 Φ) (hΨ : IsPi11OnSigma11 Ψ) :
    IsPi11OnSigma11 (Φ ∪ Ψ) := by
  rw [union_eq_iUnion]
  exact IsPi11OnSigma11.iUnion (Bool.forall_bool.mpr ⟨hΨ, hΦ⟩)

/-- Closure of `IsPi11OnSigma11` under countable intersections. -/
theorem IsPi11OnSigma11.iInter {X : Type u} [TopologicalSpace X] {ι : Sort*} [Countable ι]
    {Φ : ι → Set (Set X)} (hΦ : ∀ i, IsPi11OnSigma11 (Φ i)) :
    IsPi11OnSigma11 (⋂ i, Φ i) := by
  intro Y _ _ A hA
  have hEq : {y : Y | {x : X | (y, x) ∈ A} ∈ ⋂ i, Φ i} =
      ⋂ i, {y : Y | {x : X | (y, x) ∈ A} ∈ Φ i} := by ext y; simp
  rw [hEq]
  exact IsProjectivePi.iInter fun i ↦ hΦ i Y A hA

/-- Closure of `IsPi11OnSigma11` under binary intersections. -/
theorem IsPi11OnSigma11.inter {X : Type u} [TopologicalSpace X] {Φ Ψ : Set (Set X)}
    (hΦ : IsPi11OnSigma11 Φ) (hΨ : IsPi11OnSigma11 Ψ) :
    IsPi11OnSigma11 (Φ ∩ Ψ) := by
  rw [inter_eq_iInter]
  exact IsPi11OnSigma11.iInter (Bool.forall_bool.mpr ⟨hΨ, hΦ⟩)

/-- **The First Reflection Theorem**: if `X` is a Polish space equipped with its Borel
$\sigma$-algebra, `Φ : Set (Set X)` is $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$, and
`A ⊆ X` is a $\boldsymbol{\Sigma}^1_1$ set belonging to `Φ`, then there exists a Borel-measurable
superset `B ⊆ X` (`MeasurableSet B`) with `A ⊆ B` and `B ∈ Φ`. -/
theorem IsPi11OnSigma11.exists_measurableSet_superset {X : Type u} [TopologicalSpace X]
    [PolishSpace X] [MeasurableSpace X] [BorelSpace X] {Φ : Set (Set X)}
    (hΦ : IsPi11OnSigma11 Φ) {A : Set X} (hA : IsProjectiveSigma 1 A) (hAΦ : A ∈ Φ) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ B ∈ Φ := by
  obtain ⟨φ, hφ⟩ := hA.isProjectivePi_compl.exists_isGammaNorm
  obtain ⟨hle_pi, hlt_pi⟩ := (isGammaNorm_iff _ Aᶜ φ).mp hφ
  let S : X → Set X := fun y ↦ {x : X | ¬ OrdinalNorm.LeStar φ x y}
  have hA_sub_S : ∀ y : X, A ⊆ S y := by
    intro y x hxA
    exact OrdinalNorm.not_leStar_of_notMem φ (not_not_intro hxA) y
  have hS_eq_A : ∀ {y : X}, y ∈ A → S y = A := by
    intro y hyA
    refine Subset.antisymm (fun x hxS ↦ ?_) (hA_sub_S y)
    by_contra hxNotA
    exact hxS (OrdinalNorm.leStar_of_mem_of_notMem φ hxNotA (not_not_intro hyA))
  have hS_meas : ∀ {y : X}, y ∈ Aᶜ → MeasurableSet (S y) := by
    intro y hyC
    have hS_sig : IsProjectiveSigma 1 (S y) :=
      hle_pi.isProjectiveSigma_compl.preimage (continuous_id.prodMk continuous_const)
    have hS_eq_lt : S y = (fun x : X ↦ (y, x)) ⁻¹' {p : X × X | OrdinalNorm.LtStar φ p.1 p.2} := by
      ext x
      simp only [S, mem_ofPred_eq, mem_preimage, OrdinalNorm.ltStar_iff_mem_and_not_leStar]
      exact ⟨fun h ↦ ⟨hyC, h⟩, fun h ↦ h.2⟩
    have hS_pi : IsProjectivePi 1 (S y) := by
      rw [hS_eq_lt]
      exact hlt_pi.preimage (continuous_const.prodMk continuous_id)
    exact isProjectiveDelta_one_iff_measurableSet.mp
      (isProjectiveDelta_iff.mpr ⟨hS_sig, hS_pi⟩)
  let D : Set (X × X) := (Prod.swap ⁻¹' {p : X × X | OrdinalNorm.LeStar φ p.1 p.2})ᶜ
  have hD_sig : IsProjectiveSigma 1 D :=
    (hle_pi.preimage continuous_swap).isProjectiveSigma_compl
  have hU_pi : IsProjectivePi 1 {y : X | S y ∈ Φ} := hΦ X D hD_sig
  by_cases hex : ∃ y ∈ Aᶜ, S y ∈ Φ
  · obtain ⟨y, hyC, hyΦ⟩ := hex
    exact ⟨S y, hS_meas hyC, hA_sub_S y, hyΦ⟩
  · push Not at hex
    have hU_eq : {y : X | S y ∈ Φ} = A := by
      ext y
      simp only [mem_ofPred_eq]
      refine ⟨fun hyΦ ↦ ?_, fun hyA ↦ ?_⟩
      · by_contra hyNotA
        exact hex y hyNotA hyΦ
      · rwa [hS_eq_A hyA]
    rw [hU_eq] at hU_pi
    exact ⟨A, isProjectiveDelta_one_iff_measurableSet.mp (isProjectiveDelta_iff.mpr ⟨hA, hU_pi⟩),
      Subset.rfl, hAΦ⟩

/-- Analytic-set form of the **First Reflection Theorem**: if `X` is a Polish Borel space,
`Φ : Set (Set X)` is $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$, and `A ⊆ X` is an
analytic set (`MeasureTheory.AnalyticSet A`) belonging to `Φ`, then there exists a Borel-measurable
superset `B ⊆ X` with `A ⊆ B` and `B ∈ Φ`. -/
theorem IsPi11OnSigma11.exists_measurableSet_superset_of_analyticSet {X : Type u}
    [TopologicalSpace X] [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {Φ : Set (Set X)} (hΦ : IsPi11OnSigma11 Φ) {A : Set X} (hA : AnalyticSet A) (hAΦ : A ∈ Φ) :
    ∃ B : Set X, MeasurableSet B ∧ A ⊆ B ∧ B ∈ Φ :=
  hΦ.exists_measurableSet_superset hA.isProjectiveSigma_one hAΦ

end FirstReflectionTheorem

section Witnesses

universe u

/-- Positive witness on any Polish space `X`: the family `{S : Set X | S.Subsingleton}` of
subsingleton subsets is $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$. -/
theorem isPi11OnSigma11_subsingleton {X : Type u} [TopologicalSpace X] [PolishSpace X] :
    IsPi11OnSigma11 {S : Set X | S.Subsingleton} := by
  intro Y _ _ A hA
  rw [isProjectivePi_iff]
  let W : Set (Y × (X × X)) :=
    ((fun q : Y × (X × X) ↦ (q.1, q.2.1)) ⁻¹' A) ∩
      ((fun q : Y × (X × X) ↦ (q.1, q.2.2)) ⁻¹' A) ∩
      (Prod.snd ⁻¹' {p : X × X | p.1 ≠ p.2})
  have hEq : {y : Y | {x : X | (y, x) ∈ A} ∈ {S : Set X | S.Subsingleton}}ᶜ =
      {y : Y | ∃ p : X × X, (y, p) ∈ W} := by
    ext y
    simp only [mem_compl_iff, mem_ofPred_eq, Set.Subsingleton, not_forall, Prod.exists, W,
      mem_inter_iff, mem_preimage, ne_eq]
    refine ⟨fun ⟨x₁, hx₁, x₂, hx₂, hne⟩ ↦ ⟨x₁, x₂, ⟨hx₁, hx₂⟩, hne⟩,
      fun ⟨x₁, x₂, ⟨hx₁, hx₂⟩, hne⟩ ↦ ⟨x₁, hx₁, x₂, hx₂, hne⟩⟩
  rw [hEq]
  have h₁ : IsProjectiveSigma 1 ((fun q : Y × (X × X) ↦ (q.1, q.2.1)) ⁻¹' A) :=
    hA.preimage (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have h₂ : IsProjectiveSigma 1 ((fun q : Y × (X × X) ↦ (q.1, q.2.2)) ⁻¹' A) :=
    hA.preimage (continuous_fst.prodMk (continuous_snd.comp continuous_snd))
  have h₃ : IsProjectiveSigma 1 (Prod.snd ⁻¹' {p : X × X | p.1 ≠ p.2} : Set (Y × (X × X))) :=
    ((isOpen_ne_fun continuous_fst continuous_snd).isProjectiveSigma_one).preimage continuous_snd
  exact ((h₁.inter h₂).inter h₃).setOf_exists_of_polish

/-- Positive witness on `ℝ`: the family `{S : Set ℝ | S.Subsingleton}` of subsingleton subsets of
`ℝ` is $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$. -/
theorem isPi11OnSigma11_subsingleton_real :
    IsPi11OnSigma11 {S : Set ℝ | S.Subsingleton} :=
  isPi11OnSigma11_subsingleton

/-- Negative witness on Baire space `ℕ → ℕ`: the point-evaluation family
`{S : Set (ℕ → ℕ) | (fun _ ↦ 0) ∈ S}` is not $\boldsymbol{\Pi}^1_1$ on $\boldsymbol{\Sigma}^1_1$. -/
theorem not_isPi11OnSigma11_mem_zero_baire :
    ¬ IsPi11OnSigma11 {S : Set (ℕ → ℕ) | (fun _ ↦ 0) ∈ S} := by
  intro h
  let U : Set (ℕ → ℕ) := (diagonalProjectivePi 1)ᶜ
  have hU_sig : IsProjectiveSigma 1 U := isProjectiveSigma_compl_diagonalProjectivePi 1
  have hU_not_pi : ¬ IsProjectivePi 1 U := not_isProjectivePi_compl_diagonalProjectivePi 1
  let A : Set ((ℕ → ℕ) × (ℕ → ℕ)) := Prod.fst ⁻¹' U
  have hpi := h (ℕ → ℕ) A (hU_sig.preimage continuous_fst)
  have hEq : {y : ℕ → ℕ | {x : ℕ → ℕ | (y, x) ∈ A} ∈ {S : Set (ℕ → ℕ) | (fun _ ↦ 0) ∈ S}} = U := by
    ext y
    simp [A]
  rw [hEq] at hpi
  exact hU_not_pi hpi

end Witnesses

end Descriptive
