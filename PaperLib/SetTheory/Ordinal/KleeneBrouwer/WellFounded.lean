module

public import PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic

/-!
# The Kleene–Brouwer Theorem and Unsecured Sequence Trees

This module builds on `PaperLib.SetTheory.Ordinal.KleeneBrouwer.Basic` to introduce the
localized subtree Kleene–Brouwer relation `List.kleeneBrouwerRelAt`, prove the **Kleene–Brouwer
Theorem** (`List.wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch`,
`List.KleeneBrouwer.wellFoundedOn_iff_not_hasInfiniteBranch`) over any well-ordered alphabet `α`
together with sharpness of `List.IsSeqTree`, and establish **Simpson's Unsecured Sequence Tree
Theorem** (`List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`,
`List.KleeneBrouwer.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`).

## Main declarations

- `List.kleeneBrouwerRelAt`, `List.acc_kleeneBrouwerRelAt_of_acc_nil`,
  `List.acc_kleeneBrouwerRelAt_nil_of_forall_append_singleton`,
  `List.IsSeqTree.exists_append_singleton_not_acc_kleeneBrouwerRelAt`,
  `List.wellFounded_kleeneBrouwerRelAt_iff_acc_nil`, `List.wellFounded_kleeneBrouwerRelAt_iff`,
  `List.wellFounded_kleeneBrouwerRelAt_nil_iff`: localized subtree Kleene–Brouwer relation and its
  accessibility and well-foundedness characterizations.
- `List.wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch`,
  `List.KleeneBrouwer.wellFoundedOn_iff_not_hasInfiniteBranch`,
  `List.exists_not_hasInfiniteBranch_and_not_wellFoundedOn_kleeneBrouwerLT`: the Kleene–Brouwer
  Theorem over a well-ordered alphabet `α` and sharpness of prefix-closure.
- `List.unsecuredSeqTree`, `List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`,
  `List.KleeneBrouwer.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree`: unsecured sequence
  trees and Simpson's well-foundedness characterization of $\Pi^1_1$ bar assertions.
-/

@[expose] public section

namespace List

section KleeneBrouwerTheorem

universe u v

/-- Relative Kleene–Brouwer relation on suffixes below a prefix $\sigma$ inside $T$:
$\sigma \mathbin{+\!+} u \in T$ and $u <_{\mathrm{KB}} v$. -/
def kleeneBrouwerRelAt {α : Type u} [LT α] (T : Set (List α)) (σ u v : List α) : Prop :=
  σ ++ u ∈ T ∧ kleeneBrouwerLT u v

/-- Definitional unfolding of `List.kleeneBrouwerRelAt`. -/
theorem kleeneBrouwerRelAt_def {α : Type u} [LT α] (T : Set (List α)) (σ u v : List α) :
    kleeneBrouwerRelAt T σ u v = (σ ++ u ∈ T ∧ kleeneBrouwerLT u v) :=
  rfl

/-- Logical characterization of `List.kleeneBrouwerRelAt` on $(T, \sigma, u, v)$. -/
@[simp, grind =]
theorem kleeneBrouwerRelAt_iff {α : Type u} [LT α] {T : Set (List α)} {σ u v : List α} :
    kleeneBrouwerRelAt T σ u v ↔ σ ++ u ∈ T ∧ kleeneBrouwerLT u v :=
  Iff.rfl

/-- In `Set.univ`, $[a]$ precedes $[]$ under `List.kleeneBrouwerRelAt` at root prefix $[]$. -/
theorem kleeneBrouwerRelAt_univ_singleton_nil {α : Type u} [LT α] (a : α) :
    kleeneBrouwerRelAt Set.univ [] [a] [] :=
  ⟨Set.mem_univ _, kleeneBrouwerLT_cons_nil a []⟩

/-- No sequences are related by `List.kleeneBrouwerRelAt` over the empty set $\emptyset$. -/
theorem not_kleeneBrouwerRelAt_empty {α : Type u} [LT α] (σ u v : List α) :
    ¬ kleeneBrouwerRelAt ∅ σ u v :=
  fun h ↦ h.1

/-- If $[]$ is accessible under `List.kleeneBrouwerRelAt T σ`, then every suffix $w$ with
$\sigma \mathbin{+\!+} w \in T$ is accessible under `List.kleeneBrouwerRelAt T σ`. -/
theorem acc_kleeneBrouwerRelAt_of_acc_nil {α : Type u} [LT α] {T : Set (List α)} {σ w : List α}
    (h_nil : Acc (kleeneBrouwerRelAt T σ) []) (hw : σ ++ w ∈ T) :
    Acc (kleeneBrouwerRelAt T σ) w := by
  cases w with
  | nil => exact h_nil
  | cons a w' => exact h_nil.inv ⟨hw, kleeneBrouwerLT_cons_nil a w'⟩

/-- If $[]$ is accessible under `List.kleeneBrouwerRelAt` on $T$ at $\sigma \mathbin{+\!+} [a]$ for
every $a \in \alpha$, then $[]$ is accessible under `List.kleeneBrouwerRelAt` on $T$ at $\sigma$,
provided `<` on `α` is well-founded. -/
theorem acc_kleeneBrouwerRelAt_nil_of_forall_append_singleton {α : Type u} [LT α] [WellFoundedLT α]
    {T : Set (List α)} {σ : List α} (h : ∀ a : α, Acc (kleeneBrouwerRelAt T (σ ++ [a])) []) :
    Acc (kleeneBrouwerRelAt T σ) [] := by
  have h_cons : ∀ (a : α) (w : List α), Acc (kleeneBrouwerRelAt T (σ ++ [a])) w →
      Acc (kleeneBrouwerRelAt T σ) (a :: w) := by
    intro a
    induction a using WellFoundedLT.induction with
    | ind a ih_a =>
      intro w hw
      induction hw with
      | intro w _ ih_w =>
        refine Acc.intro (a :: w) (fun u hu ↦ ?_)
        rcases hu with ⟨huT, huLT⟩
        cases u with
        | nil => exact False.elim (not_kleeneBrouwerLT_nil (a :: w) huLT)
        | cons b w' =>
          have hbwT : (σ ++ [b]) ++ w' ∈ T := by simpa using huT
          rcases (kleeneBrouwerLT_cons_cons b a w' w).mp huLT with hba | ⟨rfl, hw'⟩
          · exact ih_a b hba w' (acc_kleeneBrouwerRelAt_of_acc_nil (h b) hbwT)
          · exact ih_w w' ⟨hbwT, hw'⟩
  refine Acc.intro [] (fun u hu ↦ ?_)
  rcases hu with ⟨huT, huLT⟩
  cases u with
  | nil => exact False.elim (not_kleeneBrouwerLT_nil [] huLT)
  | cons a w =>
    have hawT : (σ ++ [a]) ++ w ∈ T := by simpa using huT
    exact h_cons a w (acc_kleeneBrouwerRelAt_of_acc_nil (h a) hawT)

/-- In a sequence tree $T$ over a well-founded alphabet `α`, if $[]$ is not accessible under
`List.kleeneBrouwerRelAt T σ`, some $a \in \alpha$ satisfies $\sigma \mathbin{+\!+} [a] \in T$ and
keeps $[]$ inaccessible at $\sigma \mathbin{+\!+} [a]$. -/
theorem IsSeqTree.exists_append_singleton_not_acc_kleeneBrouwerRelAt {α : Type u} [LT α]
    [WellFoundedLT α] {T : Set (List α)} (hT : IsSeqTree T) {σ : List α}
    (hσ : ¬ Acc (kleeneBrouwerRelAt T σ) []) :
    ∃ a : α, σ ++ [a] ∈ T ∧ ¬ Acc (kleeneBrouwerRelAt T (σ ++ [a])) [] := by
  have h_ex : ∃ a : α, ¬ Acc (kleeneBrouwerRelAt T (σ ++ [a])) [] := by
    by_contra! h_all
    exact hσ (acc_kleeneBrouwerRelAt_nil_of_forall_append_singleton h_all)
  rcases h_ex with ⟨a, ha⟩
  refine ⟨a, ?_, ha⟩
  by_contra haT
  exact ha (Acc.intro [] (fun _ hu ↦ False.elim (haT (hT.mem_of_append_mem hu.1))))

/-- `List.kleeneBrouwerRelAt T σ` is well-founded if and only if $[]$ is accessible under
`List.kleeneBrouwerRelAt T σ`. -/
theorem wellFounded_kleeneBrouwerRelAt_iff_acc_nil {α : Type u} [LT α] {T : Set (List α)}
    {σ : List α} :
    WellFounded (kleeneBrouwerRelAt T σ) ↔ Acc (kleeneBrouwerRelAt T σ) [] :=
  ⟨fun h ↦ h.apply [],
    fun h_nil ↦ ⟨fun v ↦ Acc.intro v (fun _ ⟨hu, _⟩ ↦ acc_kleeneBrouwerRelAt_of_acc_nil h_nil hu)⟩⟩

/-- `List.kleeneBrouwerRelAt T σ` is well-founded if and only if `List.kleeneBrouwerLT` is
well-founded on the residual set `(σ ++ ·) ⁻¹' T`. -/
theorem wellFounded_kleeneBrouwerRelAt_iff {α : Type u} [LT α] {T : Set (List α)} {σ : List α} :
    WellFounded (kleeneBrouwerRelAt T σ) ↔ ((σ ++ ·) ⁻¹' T).WellFoundedOn kleeneBrouwerLT := by
  let S : Set (List α) := (σ ++ ·) ⁻¹' T
  constructor
  · intro hWF
    have h_sub : ∀ u : List α, Acc (kleeneBrouwerRelAt T σ) u →
        ∀ hu : u ∈ S, Acc (fun x y : S ↦ kleeneBrouwerLT x.val y.val) ⟨u, hu⟩ := by
      intro u hacc
      induction hacc with
      | intro u _ ih =>
        exact fun hu ↦ Acc.intro (r := fun x y : S ↦ kleeneBrouwerLT x.val y.val) ⟨u, hu⟩
          (fun x hlt ↦ ih x.val ⟨x.property, hlt⟩ x.property)
    exact ⟨fun ⟨u, hu⟩ ↦ h_sub u (hWF.apply u) hu⟩
  · intro hWF
    have h_mem : ∀ x : S, Acc (fun u v : S ↦ kleeneBrouwerLT u.val v.val) x →
        Acc (kleeneBrouwerRelAt T σ) x.val := by
      intro x hacc
      induction hacc with
      | intro x _ ih =>
        exact Acc.intro x.val (fun u ⟨hu, hlt⟩ ↦ ih ⟨u, hu⟩ hlt)
    exact ⟨fun v ↦ Acc.intro v (fun u ⟨hu, _⟩ ↦ h_mem ⟨u, hu⟩ (hWF.apply ⟨u, hu⟩))⟩

/-- At the root prefix $[]$, `List.kleeneBrouwerRelAt T []` is well-founded if and only if
`List.kleeneBrouwerLT` is well-founded on $T$. -/
theorem wellFounded_kleeneBrouwerRelAt_nil_iff {α : Type u} [LT α] {T : Set (List α)} :
    WellFounded (kleeneBrouwerRelAt T []) ↔ T.WellFoundedOn kleeneBrouwerLT := by
  simpa using wellFounded_kleeneBrouwerRelAt_iff (T := T) (σ := [])

/-- Forward direction of the Kleene–Brouwer theorem: if $T \subseteq \mathrm{List}\;\alpha$ is
well-founded under the Kleene–Brouwer relation `List.kleeneBrouwerLT`, then $T$ has no infinite
branch. -/
theorem not_hasInfiniteBranch_of_wellFoundedOn_kleeneBrouwerLT {α : Type u} [Preorder α]
    {T : Set (List α)} (hWF : T.WellFoundedOn kleeneBrouwerLT) : ¬ HasInfiniteBranch T := by
  rintro ⟨f, hf⟩
  let s : ℕ → T := fun n ↦ ⟨List.ofFn (fun i : Fin n ↦ f i), hf n⟩
  have hs : ∀ n : ℕ, kleeneBrouwerLT (s (n + 1)).val (s n).val := by
    intro n
    dsimp only [s]
    rw [List.ofFn_succ', List.concat_eq_append]
    exact kleeneBrouwerLT_append_singleton _ (f n)
  exact (wellFounded_iff_isEmpty_descending_chain.mp hWF).false ⟨s, hs⟩

/-- Backward direction of the Kleene–Brouwer theorem: over any well-ordered alphabet `α`, if a
sequence tree $T \subseteq \mathrm{List}\;\alpha$ has no infinite branch, then the restriction of
`List.kleeneBrouwerLT` to $T$ is well-founded. -/
theorem IsSeqTree.wellFoundedOn_kleeneBrouwerLT_of_not_hasInfiniteBranch {α : Type u}
    [LinearOrder α] [WellFoundedLT α] {T : Set (List α)}
    (hT : IsSeqTree T) (h_no_branch : ¬ HasInfiniteBranch T) :
    T.WellFoundedOn kleeneBrouwerLT := by
  rw [← wellFounded_kleeneBrouwerRelAt_nil_iff, wellFounded_kleeneBrouwerRelAt_iff_acc_nil]
  by_contra h_not_acc
  let stepFn : {σ : List α // σ ∈ T ∧ ¬ Acc (kleeneBrouwerRelAt T σ) []} →
      {σ : List α // σ ∈ T ∧ ¬ Acc (kleeneBrouwerRelAt T σ) []} := fun s ↦
      let h := hT.exists_append_singleton_not_acc_kleeneBrouwerRelAt s.property.2
      ⟨s.val ++ [Classical.choose h], (Classical.choose_spec h).1, (Classical.choose_spec h).2⟩
  let seq : ℕ → {σ : List α // σ ∈ T ∧ ¬ Acc (kleeneBrouwerRelAt T σ) []} :=
    fun n ↦ Nat.rec ⟨[], hT.nil_mem, h_not_acc⟩ (fun _ s ↦ stepFn s) n
  let f : ℕ → α := fun n ↦
    Classical.choose (hT.exists_append_singleton_not_acc_kleeneBrouwerRelAt (seq n).property.2)
  have h_seq_eq : ∀ n : ℕ, (seq n).val = List.ofFn (fun i : Fin n ↦ f i) := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [List.ofFn_succ', List.concat_eq_append]
      exact congrArg (· ++ [f n]) ih
  refine h_no_branch ⟨f, fun n ↦ ?_⟩
  rw [← h_seq_eq n]
  exact (seq n).property.1

/-- **Kleene–Brouwer Theorem**: over any well-ordered alphabet `α`, for any sequence tree
$T \subseteq \mathrm{List}\;\alpha$, the restriction of the Kleene–Brouwer order
`List.kleeneBrouwerLT` to $T$ is well-founded if and only if $T$ has no infinite branch. -/
theorem wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch {α : Type u}
    [LinearOrder α] [WellFoundedLT α] {T : Set (List α)} (hT : IsSeqTree T) :
    T.WellFoundedOn kleeneBrouwerLT ↔ ¬ HasInfiniteBranch T :=
  ⟨not_hasInfiniteBranch_of_wellFoundedOn_kleeneBrouwerLT,
    hT.wellFoundedOn_kleeneBrouwerLT_of_not_hasInfiniteBranch⟩

/-- Bundled `List.KleeneBrouwer α` well-foundedness characterization: over any well-ordered
alphabet `α`, for any sequence tree $T \subseteq \mathrm{List}\;\alpha$, the preimage under
`List.KleeneBrouwer.toList` is well-founded under `<` on `List.KleeneBrouwer α` if and only if $T$
has no infinite branch. -/
theorem KleeneBrouwer.wellFoundedOn_iff_not_hasInfiniteBranch {α : Type u}
    [LinearOrder α] [WellFoundedLT α] {T : Set (List α)} (hT : IsSeqTree T) :
    (KleeneBrouwer.toList ⁻¹' T).WellFoundedOn (· < ·) ↔ ¬ HasInfiniteBranch T :=
  (KleeneBrouwer.wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT T).trans
    (wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch hT)

/-- Sharpness of `List.IsSeqTree` in `List.wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch`:
over any nonempty preorder `α`, the set of nonempty constant lists has no infinite branch yet is
ill-founded under `List.kleeneBrouwerLT`. -/
theorem exists_not_hasInfiniteBranch_and_not_wellFoundedOn_kleeneBrouwerLT
    (α : Type u) [Preorder α] [Nonempty α] :
    ∃ T : Set (List α), T.Nonempty ∧ ¬ HasInfiniteBranch T ∧ ¬ T.WellFoundedOn kleeneBrouwerLT := by
  obtain ⟨a⟩ := ‹Nonempty α›
  let T : Set (List α) := {σ : List α | ∃ n : ℕ, σ = List.replicate (n + 1) a}
  refine ⟨T, ⟨[a], 0, rfl⟩, ?_, ?_⟩
  · intro hbr
    rcases hbr.nil_mem with ⟨n, hn⟩
    exact List.cons_ne_nil a (List.replicate n a) hn.symm
  · intro hWF
    let s : ℕ → T := fun n ↦ ⟨List.replicate (n + 1) a, n, rfl⟩
    have hstep (n : ℕ) : kleeneBrouwerLT (s (n + 1)).val (s n).val := by
      dsimp [s]
      rw [List.replicate_succ']
      exact kleeneBrouwerLT_append_singleton (List.replicate (n + 1) a) a
    exact (wellFounded_iff_isEmpty_descending_chain.mp hWF).false ⟨s, hstep⟩

/-- The tree $T_{\theta, x}$ of unsecured sequences over an alphabet `α` for a predicate
$\theta : \beta \to \mathrm{List}\;\alpha \to \mathrm{Prop}$ at $x \in \beta$, consisting of all
finite sequences $\sigma \in \mathrm{List}\;\alpha$ such that
$\neg \theta(x, \sigma.\mathrm{take}\;n)$ holds for all $n \le |\sigma|$. -/
def unsecuredSeqTree {α : Type u} {β : Type v} (θ : β → List α → Prop) (x : β) : Set (List α) :=
  {σ : List α | ∀ n ≤ σ.length, ¬ θ x (σ.take n)}

/-- Definitional unfolding of `List.unsecuredSeqTree`. -/
lemma unsecuredSeqTree_def {α : Type u} {β : Type v} (θ : β → List α → Prop) (x : β) :
    unsecuredSeqTree θ x = {σ : List α | ∀ n ≤ σ.length, ¬ θ x (σ.take n)} :=
  rfl

/-- Membership characterization for `List.unsecuredSeqTree`. -/
@[simp, grind =]
theorem mem_unsecuredSeqTree_iff {α : Type u} {β : Type v} {θ : β → List α → Prop} {x : β}
    {σ : List α} :
    σ ∈ unsecuredSeqTree θ x ↔ ∀ n ≤ σ.length, ¬ θ x (σ.take n) :=
  Iff.rfl

/-- Prefix-closure of the unsecured sequence tree $T_{\theta, x}$: if
$\sigma \mathbin{+\!+} \tau \in T_{\theta, x}$, then $\sigma \in T_{\theta, x}$. -/
theorem mem_unsecuredSeqTree_of_append_mem {α : Type u} {β : Type v} {θ : β → List α → Prop}
    {x : β} {σ τ : List α} (h : σ ++ τ ∈ unsecuredSeqTree θ x) :
    σ ∈ unsecuredSeqTree θ x := by
  intro n hn
  have hn' : n ≤ (σ ++ τ).length := by
    rw [List.length_append]
    exact Nat.le_add_right_of_le hn
  have htake : (σ ++ τ).take n = σ.take n := List.take_append_of_le_length hn
  rw [← htake]
  exact h n hn'

/-- Whenever $\neg \theta(x, [])$, the unsecured sequence tree $T_{\theta, x}$ is a sequence tree
(`List.IsSeqTree`). -/
theorem isSeqTree_unsecuredSeqTree {α : Type u} {β : Type v} {θ : β → List α → Prop} {x : β}
    (h₀ : ¬ θ x []) : IsSeqTree (unsecuredSeqTree θ x) := by
  refine ⟨?_, fun _ _ h ↦ mem_unsecuredSeqTree_of_append_mem h⟩
  intro n hn
  have hn0 : n = 0 := Nat.le_zero.mp hn
  subst hn0
  exact h₀

/-- The unsecured sequence tree $T_{\theta, x}$ is a sequence tree (`List.IsSeqTree`) if and only
if $\neg \theta(x, [])$. -/
@[simp high, grind =]
theorem isSeqTree_unsecuredSeqTree_iff {α : Type u} {β : Type v} {θ : β → List α → Prop}
    {x : β} : IsSeqTree (unsecuredSeqTree θ x) ↔ ¬ θ x [] :=
  ⟨fun h ↦ h.nil_mem 0 le_rfl, isSeqTree_unsecuredSeqTree⟩

/-- **Simpson's Unsecured Sequence Tree Theorem**: over any well-ordered alphabet `α`, for any
predicate $\theta : \beta \to \mathrm{List}\;\alpha \to \mathrm{Prop}$ and any $x \in \beta$,
$\forall f : \mathbb{N} \to \alpha,\; \exists n \in \mathbb{N},\; \theta(x, f[n])$ holds if and
only if the Kleene–Brouwer ordering `List.kleeneBrouwerLT` is well-founded on the unsecured
sequence tree `List.unsecuredSeqTree θ x`. -/
theorem forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree {α : Type u} {β : Type v}
    [LinearOrder α] [WellFoundedLT α] (θ : β → List α → Prop) (x : β) :
    (∀ f : ℕ → α, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i))) ↔
      (unsecuredSeqTree θ x).WellFoundedOn kleeneBrouwerLT := by
  by_cases h₀ : θ x []
  · constructor
    · intro _
      have hemp : unsecuredSeqTree θ x = ∅ := by
        ext σ
        simp only [mem_unsecuredSeqTree_iff, Set.mem_empty_iff_false, iff_false, not_forall,
          Classical.not_not]
        exact ⟨0, Nat.zero_le _, h₀⟩
      rw [hemp]
      exact Set.wellFoundedOn_empty kleeneBrouwerLT
    · intro _ _
      exact ⟨0, h₀⟩
  · rw [wellFoundedOn_kleeneBrouwerLT_iff_not_hasInfiniteBranch (isSeqTree_unsecuredSeqTree h₀)]
    simp only [hasInfiniteBranch_iff, mem_unsecuredSeqTree_iff, List.length_ofFn]
    constructor
    · intro h ⟨f, hf⟩
      rcases h f with ⟨n, hn⟩
      have hfn := hf n n le_rfl
      rw [take_ofFn_of_le f le_rfl] at hfn
      exact hfn hn
    · intro h f
      by_contra h_none
      refine h ⟨f, fun m n hnm hn ↦ h_none ⟨n, ?_⟩⟩
      rwa [take_ofFn_of_le f hnm] at hn

/-- Bundled `List.KleeneBrouwer α` formulation of Simpson's Unsecured Sequence Tree Theorem. -/
theorem KleeneBrouwer.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree
    {α : Type u} {β : Type v} [LinearOrder α] [WellFoundedLT α]
    (θ : β → List α → Prop) (x : β) :
    (∀ f : ℕ → α, ∃ n : ℕ, θ x (List.ofFn (fun i : Fin n ↦ f i))) ↔
      (KleeneBrouwer.toList ⁻¹' unsecuredSeqTree θ x).WellFoundedOn (· < ·) :=
  (List.forall_exists_prefix_iff_wellFoundedOn_unsecuredSeqTree θ x).trans
    (KleeneBrouwer.wellFoundedOn_iff_wellFoundedOn_kleeneBrouwerLT _).symm

end KleeneBrouwerTheorem

end List
