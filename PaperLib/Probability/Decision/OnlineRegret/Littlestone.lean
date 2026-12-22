module

public import Mathlib.Data.Fintype.Fin

import Mathlib.Tactic.FinCases

/-!
# Littlestone Mistake Trees and Optimality of the Standard Optimal Algorithm

This module develops Nick Littlestone's mistake-tree characterization of deterministic realizable
online binary classification, establishing the adversarial mistake lower bound and exact optimality
of the Standard Optimal Algorithm (SOA).

## Main declarations

- `ProbabilityTheory.MistakeTree`, `ProbabilityTheory.MistakeTree.queryAt`,
  `ProbabilityTheory.MistakeTree.ShatteredBy`,
  `ProbabilityTheory.MistakeTree.shatteredBy_iff_forall_path`,
  `ProbabilityTheory.HasLittlestoneDimGe`: Littlestone mistake trees, shattering, and dimension
  lower-bound predicate.
- `ProbabilityTheory.mistakeCount`, `ProbabilityTheory.mistakeCount_eq_card_filter_fin`,
  `ProbabilityTheory.IsRealizableSeq`, `ProbabilityTheory.versionSpace`: online mistake count,
  realizable labeled sequences, and version spaces.
- `ProbabilityTheory.soaPredict`, `ProbabilityTheory.soaClassifier`,
  `ProbabilityTheory.exists_realizableSeq_mistakeCount_eq`,
  `ProbabilityTheory.mistakeCount_soaClassifier_le`,
  `ProbabilityTheory.exists_onlineClassifier_mistakeCount_le_iff`: Standard Optimal Algorithm and
  exact combinatorial characterization of realizable online mistake bounds.

## References

- Nick Littlestone (1988), *Learning Quickly When Irrelevant Attributes Abound: A New
  Linear-Threshold Algorithm*, Machine Learning 2(4), 285–318.
* Jacob Fox, Janos Pach, Andrew Suk, *Sunflowers in set systems of bounded dimension*,
  arXiv:2103.10497 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace ProbabilityTheory

/-! ### Littlestone Mistake Trees and Optimality of the Standard Optimal Algorithm -/

section LittlestoneSOA

/-- A Littlestone mistake tree of depth $d \in \mathbb{N}$ over an instance domain $X$:
a complete binary decision tree of height $d$ whose internal nodes are labeled by instances in $X$
and whose leaves at depth $0$ are unlabeled. -/
inductive MistakeTree (X : Type*) : ℕ → Type _
  /-- Unlabeled leaf of depth $0$. -/
  | leaf : MistakeTree X 0
  /-- Internal query node at instance `x` with `false`-branch `left` and `true`-branch `right`. -/
  | node {d : ℕ} (x : X) (left right : MistakeTree X d) : MistakeTree X (d + 1)

/-- Instance queried at depth $i \in \mathrm{Fin}\,d$ along the root-to-leaf path
$b : \mathrm{Fin}\,d \to \mathrm{Bool}$ in a mistake tree (`false` branches to `left`, `true`
branches to `right`). -/
def MistakeTree.queryAt {X : Type*} :
    ∀ {d : ℕ}, MistakeTree X d → (Fin d → Bool) → Fin d → X
  | _ + 1, .node x left right, b, i =>
    Fin.cases x (fun j ↦ (if b 0 then right else left).queryAt (fun k ↦ b k.succ) j) i

/-- At depth $0$, `MistakeTree.queryAt` returns the root instance of an internal node. -/
@[simp, grind =]
lemma MistakeTree.queryAt_node_zero {X : Type*} {d : ℕ} (x : X) (left right : MistakeTree X d)
    (b : Fin (d + 1) → Bool) : (MistakeTree.node x left right).queryAt b 0 = x := by
  rw [MistakeTree.queryAt.eq_1]; rfl

/-- At a successor depth `j.succ`, `MistakeTree.queryAt` recurses into the branch selected by
`b 0`. -/
@[simp, grind =]
lemma MistakeTree.queryAt_node_succ {X : Type*} {d : ℕ} (x : X) (left right : MistakeTree X d)
    (b : Fin (d + 1) → Bool) (j : Fin d) :
    (MistakeTree.node x left right).queryAt b j.succ =
      (if b 0 then right else left).queryAt (fun k ↦ b k.succ) j := by
  rw [MistakeTree.queryAt.eq_1]; rfl

/-- A mistake tree $T$ of depth $d$ is *shattered* by a concept class
$H \subseteq \mathrm{Bool}^X$ if every root-to-leaf path is realized by some hypothesis $h \in H$,
characterized inductively on subtrees sliced by the root label. -/
def MistakeTree.ShatteredBy {X : Type*} :
    ∀ {d : ℕ}, MistakeTree X d → Set (X → Bool) → Prop
  | 0, .leaf, H => H.Nonempty
  | _ + 1, .node x left right, H =>
    left.ShatteredBy {h ∈ H | h x = false} ∧ right.ShatteredBy {h ∈ H | h x = true}

/-- A leaf mistake tree is shattered by $H$ if and only if $H$ is nonempty. -/
@[simp, grind =]
lemma MistakeTree.shatteredBy_leaf {X : Type*} {H : Set (X → Bool)} :
    (MistakeTree.leaf : MistakeTree X 0).ShatteredBy H ↔ H.Nonempty := by
  rw [MistakeTree.ShatteredBy.eq_1]

/-- An internal mistake tree node is shattered by $H$ if and only if its `false`- and
`true`-subtrees are shattered by the corresponding slices of $H$. -/
@[simp, grind =]
lemma MistakeTree.shatteredBy_node {X : Type*} {d : ℕ} {x : X}
    {left right : MistakeTree X d} {H : Set (X → Bool)} :
    (MistakeTree.node x left right).ShatteredBy H ↔
      left.ShatteredBy {h ∈ H | h x = false} ∧ right.ShatteredBy {h ∈ H | h x = true} := by
  rw [MistakeTree.ShatteredBy.eq_2]

/-- Shattering of a mistake tree is monotone under enlarging the concept class $H$. -/
lemma MistakeTree.ShatteredBy.mono {X : Type*} {d : ℕ} {T : MistakeTree X d}
    {H₁ H₂ : Set (X → Bool)} (hT : T.ShatteredBy H₁) (hsub : H₁ ⊆ H₂) : T.ShatteredBy H₂ := by
  induction T generalizing H₁ H₂ with
  | leaf => rw [shatteredBy_leaf] at hT ⊢; exact Set.Nonempty.mono hsub hT
  | node x left right ihL ihR =>
    rw [shatteredBy_node] at hT ⊢
    exact ⟨ihL hT.1 fun _ hh ↦ ⟨hsub hh.1, hh.2⟩, ihR hT.2 fun _ hh ↦ ⟨hsub hh.1, hh.2⟩⟩

/-- **Equivalence of recursive shattering and root-to-leaf path realization**: a mistake tree $T$ of
depth $d$ is shattered by $H$ if and only if every label path
$b : \mathrm{Fin}\,d \to \mathrm{Bool}$ is realized along all $d$ queried nodes by some hypothesis
$h \in H$. -/
theorem MistakeTree.shatteredBy_iff_forall_path {X : Type*} {d : ℕ} (T : MistakeTree X d)
    (H : Set (X → Bool)) :
    T.ShatteredBy H ↔ ∀ b : Fin d → Bool, ∃ h ∈ H, ∀ i : Fin d, h (T.queryAt b i) = b i := by
  induction T generalizing H with
  | leaf =>
    simp only [shatteredBy_leaf, Set.Nonempty, IsEmpty.forall_iff, and_true]
    exact ⟨fun ⟨h, hh⟩ _ ↦ ⟨h, hh⟩, fun hall ↦ hall Fin.elim0⟩
  | node x left right ihL ihR =>
    rw [shatteredBy_node, ihL, ihR]; constructor
    · rintro ⟨hL, hR⟩ b; cases hb0 : b 0
      · obtain ⟨h, ⟨hh, hx⟩, hpath⟩ := hL (fun j ↦ b j.succ)
        refine ⟨h, hh, Fin.forall_fin_succ.mpr ⟨by simp [hb0, hx], fun j ↦ ?_⟩⟩
        simpa [hb0] using hpath j
      · obtain ⟨h, ⟨hh, hx⟩, hpath⟩ := hR (fun j ↦ b j.succ)
        refine ⟨h, hh, Fin.forall_fin_succ.mpr ⟨by simp [hb0, hx], fun j ↦ ?_⟩⟩
        simpa [hb0] using hpath j
    · intro hall; refine ⟨fun b' ↦ ?_, fun b' ↦ ?_⟩
      · obtain ⟨h, hh, hpath⟩ := hall (Fin.cons false b'); rw [Fin.forall_fin_succ] at hpath
        exact ⟨h, ⟨hh, by simpa using hpath.1⟩, fun j ↦ by simpa using hpath.2 j⟩
      · obtain ⟨h, hh, hpath⟩ := hall (Fin.cons true b'); rw [Fin.forall_fin_succ] at hpath
        exact ⟨h, ⟨hh, by simpa using hpath.1⟩, fun j ↦ by simpa using hpath.2 j⟩

/-- Littlestone dimension lower-bound predicate $\mathrm{Ldim}(H) \ge d$: $H$ shatters at least one
mistake tree of depth $d$ over $X$. -/
def HasLittlestoneDimGe {X : Type*} (H : Set (X → Bool)) (d : ℕ) : Prop :=
  ∃ T : MistakeTree X d, T.ShatteredBy H

/-- Definitional equality for `ProbabilityTheory.HasLittlestoneDimGe`. -/
lemma hasLittlestoneDimGe_def {X : Type*} (H : Set (X → Bool)) (d : ℕ) :
    HasLittlestoneDimGe H d = ∃ T : MistakeTree X d, T.ShatteredBy H := by rfl

/-- A concept class $H$ has Littlestone dimension at least $0$ if and only if $H$ is nonempty. -/
@[simp, grind =]
lemma hasLittlestoneDimGe_zero_iff {X : Type*} {H : Set (X → Bool)} :
    HasLittlestoneDimGe H 0 ↔ H.Nonempty := by
  rw [hasLittlestoneDimGe_def]
  refine ⟨fun ⟨T, hT⟩ ↦ ?_, fun hne ↦ ⟨.leaf, MistakeTree.shatteredBy_leaf.mpr hne⟩⟩
  cases T; exact MistakeTree.shatteredBy_leaf.mp hT

/-- Recursive step characterization of `ProbabilityTheory.HasLittlestoneDimGe`: $H$ shatters a
depth-$(d + 1)$ tree if and only if some query point $x \in X$ splits $H$ into two slices each
shattering depth $d$. -/
lemma hasLittlestoneDimGe_succ_iff {X : Type*} {H : Set (X → Bool)} {d : ℕ} :
    HasLittlestoneDimGe H (d + 1) ↔
      ∃ x : X, HasLittlestoneDimGe {h ∈ H | h x = false} d ∧
        HasLittlestoneDimGe {h ∈ H | h x = true} d := by
  simp only [hasLittlestoneDimGe_def]; constructor
  · rintro ⟨T, hT⟩; cases T with
    | node x left right =>
      rw [MistakeTree.shatteredBy_node] at hT; exact ⟨x, ⟨left, hT.1⟩, ⟨right, hT.2⟩⟩
  · rintro ⟨x, ⟨left, hL⟩, ⟨right, hR⟩⟩
    exact ⟨.node x left right, MistakeTree.shatteredBy_node.mpr ⟨hL, hR⟩⟩

/-- `ProbabilityTheory.HasLittlestoneDimGe` is monotone with respect to inclusion of concept
classes. -/
lemma HasLittlestoneDimGe.mono_set {X : Type*} {H₁ H₂ : Set (X → Bool)} {d : ℕ}
    (h : HasLittlestoneDimGe H₁ d) (hsub : H₁ ⊆ H₂) : HasLittlestoneDimGe H₂ d := by
  rw [hasLittlestoneDimGe_def] at h ⊢; obtain ⟨T, hT⟩ := h; exact ⟨T, hT.mono hsub⟩

/-- `ProbabilityTheory.HasLittlestoneDimGe` is antitone in the depth parameter $d$. -/
lemma HasLittlestoneDimGe.anti_depth {X : Type*} {H : Set (X → Bool)} {d₁ d₂ : ℕ}
    (h : HasLittlestoneDimGe H d₂) (hle : d₁ ≤ d₂) : HasLittlestoneDimGe H d₁ := by
  have hpred : ∀ k : ℕ, ∀ V : Set (X → Bool), HasLittlestoneDimGe V (k + 1) →
      HasLittlestoneDimGe V k := fun k V hk ↦ by
    obtain ⟨_, hL, _⟩ := hasLittlestoneDimGe_succ_iff.mp hk; exact hL.mono_set fun _ hh ↦ hh.1
  induction hle with
  | refl => exact h
  | @step m _ ih => exact ih (hpred m H h)

/-- There exists a nontrivial domain (namely `Bool`) and a concept class shattering a mistake
tree of depth $2$. -/
lemma exists_nontrivial_hasLittlestoneDimGe :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)) (T : MistakeTree X 2),
      T.ShatteredBy H ∧ HasLittlestoneDimGe H 2 := by
  let T : MistakeTree Bool 2 := .node false (.node true .leaf .leaf) (.node true .leaf .leaf)
  have hT : T.ShatteredBy Set.univ := by
    rw [MistakeTree.shatteredBy_iff_forall_path]; intro b
    refine ⟨fun x ↦ if x = false then b 0 else b 1, trivial, fun i ↦ ?_⟩
    fin_cases i
    · simp [T]
    · have hq : T.queryAt b 1 = true := by
        change T.queryAt b (0 : Fin 1).succ = true
        rw [MistakeTree.queryAt_node_succ]; cases b 0 <;> simp
      simp [hq]
  exact ⟨Bool, inferInstance, Set.univ, T, hT, by rw [hasLittlestoneDimGe_def]; exact ⟨T, hT⟩⟩

/-- There exists a nontrivial domain (namely `Bool`) and a nonempty concept class (namely `{id}`)
that shatters no mistake tree of depth $1$. -/
lemma exists_nontrivial_not_hasLittlestoneDimGe :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)),
      H.Nonempty ∧ ¬ HasLittlestoneDimGe H 1 ∧ ∀ T : MistakeTree X 1, ¬ T.ShatteredBy H := by
  have hnot : ¬ HasLittlestoneDimGe ({id} : Set (Bool → Bool)) 1 := by
    rw [hasLittlestoneDimGe_succ_iff]; rintro ⟨x, h0, h1⟩
    rw [hasLittlestoneDimGe_zero_iff] at h0 h1
    obtain ⟨_, rfl, hfx⟩ := h0; obtain ⟨_, rfl, hgx⟩ := h1
    change x = false at hfx; change x = true at hgx; rw [hfx] at hgx; cases hgx
  refine ⟨Bool, inferInstance, {id}, Set.singleton_nonempty id, hnot, fun T hT ↦ hnot ?_⟩
  rw [hasLittlestoneDimGe_def]; exact ⟨T, hT⟩

/-- Number of mistakes made by a deterministic online classification algorithm
`algo : List (X × Bool) → X → Bool` on a finite sequence of labeled examples `seq`. -/
def mistakeCount {X : Type*} (algo : List (X × Bool) → X → Bool) : List (X × Bool) → ℕ
  | [] => 0
  | xy :: rest =>
    (if algo [] xy.1 = xy.2 then 0 else 1) + mistakeCount (fun hist x ↦ algo (xy :: hist) x) rest

/-- Every deterministic online classifier makes $0$ mistakes on the empty sequence. -/
@[simp, grind =]
lemma mistakeCount_nil {X : Type*} (algo : List (X × Bool) → X → Bool) :
    mistakeCount algo [] = 0 := by
  rw [mistakeCount.eq_1]

/-- Recursive step equation for `ProbabilityTheory.mistakeCount` on a nonempty sequence. -/
@[simp, grind =]
lemma mistakeCount_cons {X : Type*} (algo : List (X × Bool) → X → Bool) (xy : X × Bool)
    (rest : List (X × Bool)) :
    mistakeCount algo (xy :: rest) =
      (if algo [] xy.1 = xy.2 then 0 else 1) +
        mistakeCount (fun hist x ↦ algo (xy :: hist) x) rest := by
  rw [mistakeCount.eq_2]

/-- Explicit prefix-index formula for `ProbabilityTheory.mistakeCount`: the count of rounds
$t \in \mathrm{Fin}\,\mathrm{seq.length}$ where `algo` errs given the $t$-element prefix
`seq.take t`. -/
theorem mistakeCount_eq_card_filter_fin {X : Type*} (algo : List (X × Bool) → X → Bool)
    (seq : List (X × Bool)) :
    mistakeCount algo seq =
      (Finset.univ.filter fun t : Fin seq.length ↦
        algo (seq.take t) (seq[t]).1 ≠ (seq[t]).2).card := by
  induction seq generalizing algo with
  | nil => simp
  | cons xy rest ih =>
    rw [mistakeCount_cons, ih]
    let p : Fin (rest.length + 1) → Prop := fun t ↦
      algo ((xy :: rest).take t) ((xy :: rest)[t.val]'(by simp [t.isLt])).1 ≠
        ((xy :: rest)[t.val]'(by simp [t.isLt])).2
    have hcard := Fin.card_filter_univ_succ' (p := p)
    have hgoal_rhs :
        (Finset.univ.filter fun t : Fin (xy :: rest).length ↦
          algo ((xy :: rest).take t) ((xy :: rest)[t]).1 ≠ ((xy :: rest)[t]).2).card =
        (Finset.univ.filter p).card := rfl
    have hhead : (if p 0 then 1 else 0) = if algo [] xy.1 = xy.2 then 0 else 1 := by
      dsimp only [p]; by_cases h0 : algo [] xy.1 = xy.2 <;> simp [h0]
    have htail : (Finset.univ.filter fun t : Fin rest.length ↦ p t.succ) =
        Finset.univ.filter fun t : Fin rest.length ↦
          algo (xy :: rest.take t) (rest[t]).1 ≠ (rest[t]).2 :=
      Finset.filter_congr fun t _ ↦ by simp [p]
    rw [hgoal_rhs, hcard, hhead, htail]

/-- A finite sequence of labeled examples `seq` is *realizable* by a concept class $H$ if some
hypothesis $h \in H$ agrees with every labeled example in `seq`. -/
def IsRealizableSeq {X : Type*} (H : Set (X → Bool)) (seq : List (X × Bool)) : Prop :=
  ∃ h ∈ H, ∀ xy ∈ seq, h xy.1 = xy.2

/-- Definitional equality for `ProbabilityTheory.IsRealizableSeq`. -/
lemma isRealizableSeq_def {X : Type*} (H : Set (X → Bool)) (seq : List (X × Bool)) :
    IsRealizableSeq H seq = ∃ h ∈ H, ∀ xy ∈ seq, h xy.1 = xy.2 := by rfl

/-- The empty labeled sequence is realizable by $H$ if and only if $H$ is nonempty. -/
@[simp, grind =]
lemma isRealizableSeq_nil_iff {X : Type*} {H : Set (X → Bool)} :
    IsRealizableSeq H [] ↔ H.Nonempty := by simp [isRealizableSeq_def, Set.Nonempty]

/-- Realizability of `xy :: rest` by $H$ is equivalent to realizability of `rest` by the slice
of hypotheses in $H$ agreeing with `xy`. -/
@[simp, grind =]
lemma isRealizableSeq_cons_iff {X : Type*} {H : Set (X → Bool)} {xy : X × Bool}
    {rest : List (X × Bool)} :
    IsRealizableSeq H (xy :: rest) ↔ IsRealizableSeq {h ∈ H | h xy.1 = xy.2} rest := by
  simp only [isRealizableSeq_def, List.mem_cons, forall_eq_or_imp, Set.mem_sep_iff]
  exact ⟨fun ⟨h, hh, hxy, hrest⟩ ↦ ⟨h, ⟨hh, hxy⟩, hrest⟩,
    fun ⟨h, ⟨hh, hxy⟩, hrest⟩ ↦ ⟨h, hh, hxy, hrest⟩⟩

/-- There exists a nontrivial domain (namely `Bool`), a concept class, and a nonempty labeled
sequence realized by that class. -/
lemma exists_nontrivial_isRealizableSeq :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)) (seq : List (X × Bool)),
      seq ≠ [] ∧ IsRealizableSeq H seq :=
  ⟨Bool, inferInstance, {id}, [(false, false), (true, true)], by simp,
    by rw [isRealizableSeq_def]; exact ⟨id, rfl, by simp⟩⟩

/-- There exists a nontrivial domain (namely `Bool`), a nonempty concept class, and a nonempty
labeled sequence not realized by that class. -/
lemma exists_nontrivial_not_isRealizableSeq :
    ∃ (X : Type) (_ : Nontrivial X) (H : Set (X → Bool)) (seq : List (X × Bool)),
      H.Nonempty ∧ seq ≠ [] ∧ ¬ IsRealizableSeq H seq := by
  refine ⟨Bool, inferInstance, {id}, [(false, true)], Set.singleton_nonempty id, by simp, ?_⟩
  rw [isRealizableSeq_def]; rintro ⟨h, hh, hseq⟩
  have h1 : h false = true := hseq (false, true) (by simp)
  rw [Set.mem_singleton_iff.mp hh] at h1; cases h1

/-- Version space $\mathcal{V}(\mathrm{seq}) = \{h \in H : \forall (x, y) \in \mathrm{seq},\,
h(x) = y\}$ of hypotheses in $H$ consistent with a history `seq`. -/
def versionSpace {X : Type*} (H : Set (X → Bool)) (seq : List (X × Bool)) : Set (X → Bool) :=
  {h ∈ H | ∀ xy ∈ seq, h xy.1 = xy.2}

/-- Definitional equality for `ProbabilityTheory.versionSpace`. -/
lemma versionSpace_def {X : Type*} (H : Set (X → Bool)) (seq : List (X × Bool)) :
    versionSpace H seq = {h ∈ H | ∀ xy ∈ seq, h xy.1 = xy.2} := by rfl

/-- Membership characterization for `ProbabilityTheory.versionSpace`. -/
@[simp, grind =]
lemma mem_versionSpace_iff {X : Type*} {H : Set (X → Bool)} {seq : List (X × Bool)}
    {h : X → Bool} : h ∈ versionSpace H seq ↔ h ∈ H ∧ ∀ xy ∈ seq, h xy.1 = xy.2 := by
  rw [versionSpace_def]; rfl

/-- The version space after the empty history is the full concept class $H$. -/
@[simp]
lemma versionSpace_nil {X : Type*} (H : Set (X → Bool)) : versionSpace H [] = H := by ext h; simp

/-- Prepending a labeled example `xy` to a history slices the initial concept class $H$ by
`h xy.1 = xy.2`. -/
lemma versionSpace_cons {X : Type*} (H : Set (X → Bool)) (xy : X × Bool)
    (rest : List (X × Bool)) :
    versionSpace H (xy :: rest) = versionSpace {h ∈ H | h xy.1 = xy.2} rest := by
  ext h; simp [and_assoc]

/-- **Littlestone adversarial mistake lower bound**: if $H$ shatters a mistake tree of depth $d$,
then for every deterministic online classifier `algo` there exists an $H$-realizable sequence of
length $d$ on which `algo` makes all $d$ mistakes. -/
theorem exists_realizableSeq_mistakeCount_eq {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    (hdim : HasLittlestoneDimGe H d) (algo : List (X × Bool) → X → Bool) :
    ∃ seq : List (X × Bool),
      seq.length = d ∧ IsRealizableSeq H seq ∧ mistakeCount algo seq = d := by
  rw [hasLittlestoneDimGe_def] at hdim; obtain ⟨T, hT⟩ := hdim
  induction T generalizing H algo with
  | leaf =>
    exact ⟨[], rfl, isRealizableSeq_nil_iff.mpr (MistakeTree.shatteredBy_leaf.mp hT),
      mistakeCount_nil algo⟩
  | @node m x left right ihL ihR =>
    rw [MistakeTree.shatteredBy_node] at hT; cases hy : !(algo [] x)
    · have halgo : algo [] x = true := by simpa using congrArg Bool.not hy
      obtain ⟨rest, hlen, hreal, hmist⟩ := ihL (fun hist u ↦ algo ((x, false) :: hist) u) hT.1
      refine ⟨(x, false) :: rest, by simp [hlen], isRealizableSeq_cons_iff.mpr hreal, ?_⟩
      rw [mistakeCount_cons, hmist]; simp [halgo]; omega
    · have halgo : algo [] x = false := by simpa using congrArg Bool.not hy
      obtain ⟨rest, hlen, hreal, hmist⟩ := ihR (fun hist u ↦ algo ((x, true) :: hist) u) hT.2
      refine ⟨(x, true) :: rest, by simp [hlen], isRealizableSeq_cons_iff.mpr hreal, ?_⟩
      rw [mistakeCount_cons, hmist]; simp [halgo]; omega

/-- Single-step prediction rule of Littlestone's Standard Optimal Algorithm on version space $V$
at instance $x \in X$: predicts `true` when the `true`-slice shatters some depth not shattered by
the `false`-slice, and `false` otherwise. -/
noncomputable def soaPredict {X : Type*} (V : Set (X → Bool)) (x : X) : Bool := by
  classical
  exact if ∃ k : ℕ, HasLittlestoneDimGe {h ∈ V | h x = true} k ∧
      ¬ HasLittlestoneDimGe {h ∈ V | h x = false} k then true else false

private lemma soaPredict_eq_true_iff {X : Type*} {V : Set (X → Bool)} {x : X} :
    soaPredict V x = true ↔
      ∃ k : ℕ, HasLittlestoneDimGe {h ∈ V | h x = true} k ∧
        ¬ HasLittlestoneDimGe {h ∈ V | h x = false} k := by
  classical
  change (if ∃ k : ℕ, HasLittlestoneDimGe {h ∈ V | h x = true} k ∧
    ¬ HasLittlestoneDimGe {h ∈ V | h x = false} k then true else false) = true ↔ _
  split_ifs with hex <;> simp [hex]

/-- If the label opposite to `soaPredict V x` shatters depth $m$, then the label chosen by
`soaPredict V x` also shatters depth $m$. -/
lemma hasLittlestoneDimGe_soaPredict_of_not {X : Type*} {V : Set (X → Bool)} {x : X} {m : ℕ}
    (hm : HasLittlestoneDimGe {h ∈ V | h x = !(soaPredict V x)} m) :
    HasLittlestoneDimGe {h ∈ V | h x = soaPredict V x} m := by
  cases hs : soaPredict V x
  · rw [hs] at hm; simp only [Bool.not_false] at hm
    by_contra hnot
    have htrue : soaPredict V x = true := soaPredict_eq_true_iff.mpr ⟨m, hm, hnot⟩
    rw [hs] at htrue; cases htrue
  · rw [hs] at hm; simp only [Bool.not_true] at hm
    obtain ⟨k, hk_true, hk_not_false⟩ := soaPredict_eq_true_iff.mp hs
    have hlt : m < k := by by_contra! hle; exact hk_not_false (hm.anti_depth hle)
    exact hk_true.anti_depth hlt.le

/-- **Standard Optimal Algorithm (SOA)** deterministic online classifier for concept class $H$:
at each step, restricts $H$ to `versionSpace H hist` and predicts via
`ProbabilityTheory.soaPredict`. -/
noncomputable def soaClassifier {X : Type*} (H : Set (X → Bool)) (hist : List (X × Bool))
    (x : X) : Bool := soaPredict (versionSpace H hist) x

/-- Definitional equality for `ProbabilityTheory.soaClassifier`. -/
lemma soaClassifier_def {X : Type*} (H : Set (X → Bool)) (hist : List (X × Bool)) (x : X) :
    soaClassifier H hist x = soaPredict (versionSpace H hist) x := by rfl

/-- On the empty history, `ProbabilityTheory.soaClassifier` reduces to `soaPredict H`. -/
@[simp]
lemma soaClassifier_nil {X : Type*} (H : Set (X → Bool)) (x : X) :
    soaClassifier H [] x = soaPredict H x := by simp [soaClassifier_def]

/-- Conditioning `soaClassifier H` on an initial labeled example `xy` coincides with running
`soaClassifier` on the sliced concept class `{h ∈ H | h xy.1 = xy.2}`. -/
lemma soaClassifier_cons {X : Type*} (H : Set (X → Bool)) (xy : X × Bool)
    (hist : List (X × Bool)) (x : X) :
    soaClassifier H (xy :: hist) x = soaClassifier {h ∈ H | h xy.1 = xy.2} hist x := by
  rw [soaClassifier_def, versionSpace_cons, ← soaClassifier_def]

/-- **Optimality of the Standard Optimal Algorithm**: if $H$ does not shatter any mistake tree of
depth $d + 1$, then on every $H$-realizable sequence `seq` of arbitrary finite length (which in
particular witnesses $H \ne \emptyset$), `soaClassifier H` makes at most $d$ mistakes. -/
theorem mistakeCount_soaClassifier_le {X : Type*} {H : Set (X → Bool)} {d : ℕ}
    {seq : List (X × Bool)} (hdim : ¬ HasLittlestoneDimGe H (d + 1))
    (hreal : IsRealizableSeq H seq) : mistakeCount (soaClassifier H) seq ≤ d := by
  induction seq generalizing H d with
  | nil => simp
  | cons xy rest ih =>
    rcases xy with ⟨x, y⟩; rw [isRealizableSeq_cons_iff] at hreal
    have hshift : (fun hist u ↦ soaClassifier H ((x, y) :: hist) u) =
        soaClassifier {h ∈ H | h x = y} := by ext hist u; exact soaClassifier_cons H (x, y) hist u
    rw [mistakeCount_cons, soaClassifier_nil, hshift]
    by_cases hpred : soaPredict H x = y
    · simp only [hpred, ↓reduceIte, zero_add]
      exact ih (fun hsub ↦ hdim (hsub.mono_set fun _ hh ↦ hh.1)) hreal
    · simp only [hpred, ↓reduceIte]
      have hy_eq : y = !(soaPredict H x) := by cases hs : soaPredict H x <;> cases y <;> simp_all
      have hboth : ∀ k : ℕ, HasLittlestoneDimGe {h ∈ H | h x = y} k →
          HasLittlestoneDimGe H (k + 1) := fun k hk ↦ by
        rw [hy_eq] at hk; have hk_pos := hasLittlestoneDimGe_soaPredict_of_not hk
        rw [hasLittlestoneDimGe_succ_iff]; cases hs : soaPredict H x <;>
          rw [hs] at hk hk_pos
        · exact ⟨x, hk_pos, hk⟩
        · exact ⟨x, hk, hk_pos⟩
      have hne0 : HasLittlestoneDimGe {h ∈ H | h x = y} 0 := by
        rw [isRealizableSeq_def] at hreal; obtain ⟨h₀, hh₀, _⟩ := hreal
        exact hasLittlestoneDimGe_zero_iff.mpr ⟨h₀, hh₀⟩
      cases d with
      | zero => exact (hdim (hboth 0 hne0)).elim
      | succ d' => have := ih (fun hk ↦ hdim (hboth (d' + 1) hk)) hreal; omega

/-- **Exact combinatorial characterization of realizable online mistake bounds**: there exists a
deterministic online classifier making at most $d$ mistakes on every $H$-realizable sequence if and
only if $H$ shatters no mistake tree of depth $d + 1$. -/
theorem exists_onlineClassifier_mistakeCount_le_iff {X : Type*} (H : Set (X → Bool)) (d : ℕ) :
    (∃ algo : List (X × Bool) → X → Bool,
      ∀ seq : List (X × Bool), IsRealizableSeq H seq → mistakeCount algo seq ≤ d) ↔
      ¬ HasLittlestoneDimGe H (d + 1) := by
  refine ⟨fun ⟨algo, halgo⟩ hdim ↦ ?_, fun hdim ↦
    ⟨soaClassifier H, fun _ hreal ↦ mistakeCount_soaClassifier_le hdim hreal⟩⟩
  obtain ⟨seq, _, hreal, hmist⟩ := exists_realizableSeq_mistakeCount_eq hdim algo
  have := halgo seq hreal; omega

end LittlestoneSOA

end ProbabilityTheory
