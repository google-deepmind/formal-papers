/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.Algebra.FreeMonoid.FreeSemigroup
public import Mathlib.GroupTheory.Nilpotent
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# The Semigroup Ping-Pong Lemma and Non-Embeddability in Nilpotent Groups

This module develops the one-sided (semigroup) ping-pong criterion for group actions and proves
that nilpotent groups cannot contain a free semigroup of rank $2$, all proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Semigroup ping-pong (`MulAction.IsSemiPingPong`)**: a pair of group elements $g_1, g_2 \in G$
   acting on a set $X$ satisfies the semi ping-pong condition with respect to a nonempty base set
   $A \subseteq X$ and disjoint subsets $B_1, B_2 \subseteq A$ when $g_1 \cdot A \subseteq B_1$ and
   $g_2 \cdot A \subseteq B_2$. Any word $w$ in the rank-$2$ free semigroup `FreeSemigroup Bool`
   sends $A$ into $B_1$ or $B_2$ according to its first letter $w.\mathrm{head}$, forces
   $\varphi(w) \neq 1$, and induces an injective semigroup homomorphism
   `FreeSemigroup Bool →ₙ* G` (`MulAction.IsSemiPingPong.injective_freeSemigroupLift`).
2. **Obstruction from nilpotency (`Group.not_injective_freeSemigroup_of_isNilpotent`)**: by
   induction along the lower central series, no nilpotent group admits an injective semigroup
   homomorphism from `FreeSemigroup Bool`. Consequently, any group admitting a semi ping-pong
   action cannot be nilpotent (`MulAction.IsSemiPingPong.not_isNilpotent`).
3. **Positive and negative witnesses**: the Cantor contractions $x \mapsto x / 3$ and
   $x \mapsto (x + 2) / 3$ on $[0, 1] \subset \mathbb{R}$ form a semi ping-pong pair in the
   homeomorphism group $\mathbb{R} \simeq_t \mathbb{R}$, witnessing that $\mathbb{R} \simeq_t
   \mathbb{R}$ embeds `FreeSemigroup Bool` and is not nilpotent; conversely, $\mathbb{Z}$ admits
   neither an injective homomorphism from `FreeSemigroup Bool` (or `FreeAddSemigroup Bool`) nor a
   semi ping-pong action.

## Main definitions

* `MulAction.IsSemiPingPong`: semi ping-pong configuration for two elements acting on a set with a
  nonempty base set `A` and disjoint target subsets `B₁, B₂ ⊆ A`.
* `MulAction.cantorLeftHomeomorph`, `MulAction.cantorRightHomeomorph`: Cantor contractions
  $x \mapsto x / 3$ and $x \mapsto (x + 2) / 3$ as self-homeomorphisms of `ℝ`.

## Main results

* `MulAction.isSemiPingPong_def`, `MulAction.isSemiPingPong_iff`,
  `MulAction.IsSemiPingPong.nonempty_left`, `MulAction.IsSemiPingPong.nonempty_right`,
  `MulAction.IsSemiPingPong.freeSemigroupLift_smul_mem`,
  `MulAction.IsSemiPingPong.freeSemigroupLift_ne_one`,
  `MulAction.IsSemiPingPong.injective_freeSemigroupLift`: basic API and the semigroup ping-pong
  lemma yielding an injective semigroup homomorphism `FreeSemigroup Bool →ₙ* G`.
* `Group.not_injective_freeSemigroup_of_isNilpotent`, `MulAction.IsSemiPingPong.not_isNilpotent`:
  Neumann–Taylor non-embeddability of `FreeSemigroup Bool` in nilpotent groups and obstruction to
  semi ping-pong actions.
* `MulAction.isSemiPingPong_cantorHomeomorph`,
  `MulAction.injective_freeSemigroupLift_cantorHomeomorph`,
  `MulAction.not_isNilpotent_homeomorph_real`: Cantor ping-pong witness showing `ℝ ≃ₜ ℝ` is not
  nilpotent.
* `Group.not_injective_freeSemigroup_int`, `AddGroup.not_injective_freeAddSemigroup_int`,
  `MulAction.not_isSemiPingPong_int`: negative witnesses for `Multiplicative ℤ` and `ℤ`.

## References

* B. H. Neumann and Tekla Taylor, *Subsemigroups of nilpotent groups*, Proceedings of the Royal
  Society of London. Series A **274** (1963), 1–4, `doi:10.1098/rspa.1963.0110`.
* A. H. Clifford and G. B. Preston, *The Algebraic Theory of Semigroups, Volume I*, Mathematical
  Surveys **7**, American Mathematical Society, 1961, `doi:10.1090/surv/007.1`.
* John M. Howie, *Fundamentals of Semigroup Theory*, Oxford University Press, 1995,
  ISBN `0-19-851194-9`, `doi:10.1093/oso/9780198511946.001.0001`.
* Suhua Wang, Enhui Shi, Hui Xu, Zhiwen Xie, *Sensitive group actions on regular curves of
  almost $\leq n$ order*, arXiv:2102.00401 (2021) (source licensed under CC BY 4.0).

## Tags

semigroup ping-pong, free semigroup, nilpotent group, Cantor homeomorphism
-/

public section

open scoped commutatorElement

namespace MulAction

section Definition

variable (G : Type*) {X : Type*} [SMul G X]

/-- Semi ping-pong configuration for two elements `g₁, g₂ : G` acting on `X`: a nonempty base
set `A : Set X` contains two disjoint subsets `B₁, B₂ ⊆ A` such that `g₁ • '' A ⊆ B₁` and
`g₂ • '' A ⊆ B₂`. -/
@[expose]
def IsSemiPingPong (A B₁ B₂ : Set X) (g₁ g₂ : G) : Prop :=
  A.Nonempty ∧ B₁ ⊆ A ∧ B₂ ⊆ A ∧ Disjoint B₁ B₂ ∧
    (fun x ↦ g₁ • x) '' A ⊆ B₁ ∧ (fun x ↦ g₂ • x) '' A ⊆ B₂

/-- Definitional unfolding of `MulAction.IsSemiPingPong`. -/
lemma isSemiPingPong_def (A B₁ B₂ : Set X) (g₁ g₂ : G) :
    IsSemiPingPong G A B₁ B₂ g₁ g₂ =
      (A.Nonempty ∧ B₁ ⊆ A ∧ B₂ ⊆ A ∧ Disjoint B₁ B₂ ∧
        (fun x ↦ g₁ • x) '' A ⊆ B₁ ∧ (fun x ↦ g₂ • x) '' A ⊆ B₂) :=
  rfl

/-- Characterization of `MulAction.IsSemiPingPong`. -/
@[simp, grind =] theorem isSemiPingPong_iff {A B₁ B₂ : Set X} {g₁ g₂ : G} :
    IsSemiPingPong G A B₁ B₂ g₁ g₂ ↔
      A.Nonempty ∧ B₁ ⊆ A ∧ B₂ ⊆ A ∧ Disjoint B₁ B₂ ∧
        (fun x ↦ g₁ • x) '' A ⊆ B₁ ∧ (fun x ↦ g₂ • x) '' A ⊆ B₂ :=
  Iff.rfl

end Definition

section BasicProperties

variable {G X : Type*} [SMul G X] {A B₁ B₂ : Set X} {g₁ g₂ : G}

/-- The base set `A` in a semi ping-pong configuration is nonempty. -/
lemma IsSemiPingPong.nonempty (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : A.Nonempty :=
  h.1

/-- The first ping-pong subset `B₁` is contained in `A`. -/
lemma IsSemiPingPong.left_subset (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : B₁ ⊆ A :=
  h.2.1

/-- The second ping-pong subset `B₂` is contained in `A`. -/
lemma IsSemiPingPong.right_subset (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : B₂ ⊆ A :=
  h.2.2.1

/-- The two ping-pong subsets `B₁` and `B₂` are disjoint. -/
lemma IsSemiPingPong.disjoint (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : Disjoint B₁ B₂ :=
  h.2.2.2.1

/-- The first generator `g₁` maps `A` into `B₁`. -/
lemma IsSemiPingPong.maps_left (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) :
    (fun x ↦ g₁ • x) '' A ⊆ B₁ :=
  h.2.2.2.2.1

/-- The second generator `g₂` maps `A` into `B₂`. -/
lemma IsSemiPingPong.maps_right (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) :
    (fun x ↦ g₂ • x) '' A ⊆ B₂ :=
  h.2.2.2.2.2

/-- The first ping-pong subset `B₁` is nonempty. -/
theorem IsSemiPingPong.nonempty_left (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : B₁.Nonempty := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact ⟨g₁ • x, h.maps_left ⟨x, hx, rfl⟩⟩

/-- The second ping-pong subset `B₂` is nonempty. -/
theorem IsSemiPingPong.nonempty_right (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) : B₂.Nonempty := by
  obtain ⟨x, hx⟩ := h.nonempty
  exact ⟨g₂ • x, h.maps_right ⟨x, hx, rfl⟩⟩

/-- Every element of `A` is sent by `g₁` into `B₁`. -/
lemma IsSemiPingPong.smul_left_mem (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) {x : X} (hx : x ∈ A) :
    g₁ • x ∈ B₁ :=
  h.maps_left ⟨x, hx, rfl⟩

/-- Every element of `A` is sent by `g₂` into `B₂`. -/
lemma IsSemiPingPong.smul_right_mem (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) {x : X} (hx : x ∈ A) :
    g₂ • x ∈ B₂ :=
  h.maps_right ⟨x, hx, rfl⟩

/-- The `Bool`-indexed generator `cond b g₁ g₂` sends `A` into `cond b B₁ B₂`. -/
lemma IsSemiPingPong.smul_cond_mem (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) (b : Bool) {x : X}
    (hx : x ∈ A) : cond b g₁ g₂ • x ∈ cond b B₁ B₂ := by
  cases b
  · exact h.smul_right_mem hx
  · exact h.smul_left_mem hx

/-- Every `Bool`-indexed generator sends `A` back into `A`. -/
lemma IsSemiPingPong.smul_cond_mem_base (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) (b : Bool) {x : X}
    (hx : x ∈ A) : cond b g₁ g₂ • x ∈ A := by
  cases b
  · exact h.right_subset (h.smul_right_mem hx)
  · exact h.left_subset (h.smul_left_mem hx)

end BasicProperties

section PingPongInjectivity

variable {G X : Type*} [Group G] [MulAction G X] {A B₁ B₂ : Set X} {g₁ g₂ : G}

/-- Any nonempty word `w : FreeSemigroup Bool` maps `A` into `B₁` when `w.head = true` and into
`B₂` when `w.head = false`. -/
theorem IsSemiPingPong.freeSemigroupLift_smul_mem (h : IsSemiPingPong G A B₁ B₂ g₁ g₂)
    (w : FreeSemigroup Bool) {x : X} (hx : x ∈ A) :
    FreeSemigroup.lift (fun b : Bool ↦ cond b g₁ g₂) w • x ∈ cond w.head B₁ B₂ := by
  induction w generalizing x with
  | ih1 b =>
    simpa using h.smul_cond_mem b hx
  | ih2 b u _ ih =>
    have hu_mem : FreeSemigroup.lift (fun c : Bool ↦ cond c g₁ g₂) u • x ∈ A := by
      have hsub : cond u.head B₁ B₂ ⊆ A := by
        cases u.head
        · exact h.right_subset
        · exact h.left_subset
      exact hsub (ih hx)
    rw [map_mul, mul_smul, FreeSemigroup.head_mul, FreeSemigroup.of_head]
    exact h.smul_cond_mem b hu_mem

/-- Every nonempty word in `FreeSemigroup Bool` evaluates under a semi ping-pong lift to a
non-identity element of `G`. -/
theorem IsSemiPingPong.freeSemigroupLift_ne_one (h : IsSemiPingPong G A B₁ B₂ g₁ g₂)
    (w : FreeSemigroup Bool) :
    FreeSemigroup.lift (fun b : Bool ↦ cond b g₁ g₂) w ≠ 1 := by
  intro hw
  have hopp : (cond (!w.head) B₁ B₂).Nonempty := by
    cases w.head
    · exact h.nonempty_left
    · exact h.nonempty_right
  obtain ⟨x₀, hx₀⟩ := hopp
  have hx₀A : x₀ ∈ A := by
    cases hb : w.head <;> simp only [hb, Bool.not_false, Bool.not_true,
      Bool.cond_true, Bool.cond_false] at hx₀
    · exact h.left_subset hx₀
    · exact h.right_subset hx₀
  have hmem := h.freeSemigroupLift_smul_mem w hx₀A
  rw [hw, one_smul] at hmem
  cases hb : w.head <;> simp only [hb, Bool.not_false, Bool.not_true,
    Bool.cond_true, Bool.cond_false] at hx₀ hmem
  · exact Set.disjoint_left.mp h.disjoint hx₀ hmem
  · exact Set.disjoint_left.mp h.disjoint hmem hx₀

private lemma IsSemiPingPong.head_eq_of_freeSemigroupLift_eq (h : IsSemiPingPong G A B₁ B₂ g₁ g₂)
    {w₁ w₂ : FreeSemigroup Bool}
    (heq : FreeSemigroup.lift (fun b : Bool ↦ cond b g₁ g₂) w₁ =
      FreeSemigroup.lift (fun b : Bool ↦ cond b g₁ g₂) w₂) :
    w₁.head = w₂.head := by
  obtain ⟨x₀, hx₀⟩ := h.nonempty
  have h₁ := h.freeSemigroupLift_smul_mem w₁ hx₀
  have h₂ := h.freeSemigroupLift_smul_mem w₂ hx₀
  rw [heq] at h₁
  cases hb₁ : w₁.head <;> cases hb₂ : w₂.head <;>
    simp only [hb₁, hb₂, Bool.cond_true, Bool.cond_false] at h₁ h₂
  · rfl
  · exact False.elim (Set.disjoint_left.mp h.disjoint h₂ h₁)
  · exact False.elim (Set.disjoint_left.mp h.disjoint h₁ h₂)
  · rfl

/-- **Semigroup Ping-Pong Lemma**: if `g₁, g₂ ∈ G` satisfy `IsSemiPingPong G A B₁ B₂ g₁ g₂`, then
the induced semigroup homomorphism `FreeSemigroup.lift (fun b ↦ cond b g₁ g₂) : FreeSemigroup Bool
→ₙ* G` is injective. -/
theorem IsSemiPingPong.injective_freeSemigroupLift (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) :
    Function.Injective (FreeSemigroup.lift fun b : Bool ↦ cond b g₁ g₂) := by
  intro w₁
  induction w₁ with
  | ih1 b₁ =>
    intro w₂ heq
    have hhead : b₁ = w₂.head := by
      simpa using h.head_eq_of_freeSemigroupLift_eq heq
    induction w₂ with
    | ih1 b₂ =>
      simp only [FreeSemigroup.of_head] at hhead
      rcases hhead with rfl
      rfl
    | ih2 b₂ u₂ _ _ =>
      simp only [FreeSemigroup.head_mul, FreeSemigroup.of_head] at hhead
      rcases hhead with rfl
      rw [map_mul] at heq
      exact False.elim (h.freeSemigroupLift_ne_one u₂
        (mul_left_cancel (heq.symm.trans (mul_one _).symm)))
  | ih2 b₁ u₁ _ ih =>
    intro w₂ heq
    have hhead : b₁ = w₂.head := by
      simpa using h.head_eq_of_freeSemigroupLift_eq heq
    induction w₂ with
    | ih1 b₂ =>
      simp only [FreeSemigroup.of_head] at hhead
      rcases hhead with rfl
      rw [map_mul] at heq
      exact False.elim (h.freeSemigroupLift_ne_one u₁
        (mul_left_cancel (heq.trans (mul_one _).symm)))
    | ih2 b₂ u₂ _ _ =>
      simp only [FreeSemigroup.head_mul, FreeSemigroup.of_head] at hhead
      rcases hhead with rfl
      rw [map_mul, map_mul] at heq
      rw [ih (mul_left_cancel heq)]

end PingPongInjectivity

end MulAction

namespace Group

section NilpotentObstruction

private def freeSemigroupToList {α : Type*} (u : FreeSemigroup α) : List α :=
  u.head :: u.tail

private lemma freeSemigroupToList_mul {α : Type*} (u v : FreeSemigroup α) :
    freeSemigroupToList (u * v) = freeSemigroupToList u ++ freeSemigroupToList v :=
  rfl

private lemma freeSemigroupToList_injective {α : Type*} :
    Function.Injective (@freeSemigroupToList α) := by
  rintro ⟨h₁, t₁⟩ ⟨h₂, t₂⟩ h
  simp only [freeSemigroupToList, List.cons.injEq] at h
  exact FreeSemigroup.ext h.1 h.2

private lemma freeSemigroup_head_ne_of_comm_of_length_lt {u v : FreeSemigroup Bool}
    (hcomm : u * v = v * u) (hlen : u.length < v.length) :
    ∃ w : FreeSemigroup Bool, v = u * w ∧ w.head = u.head := by
  have hlist : freeSemigroupToList u ++ freeSemigroupToList v =
      freeSemigroupToList v ++ freeSemigroupToList u := by
    rw [← freeSemigroupToList_mul, ← freeSemigroupToList_mul, hcomm]
  have hlen' : (freeSemigroupToList u).length < (freeSemigroupToList v).length := by
    simpa [freeSemigroupToList, FreeSemigroup.length] using hlen
  rcases List.append_eq_append_iff.mp hlist with ⟨l', hv_eq, _⟩ | ⟨l', hu_eq, _⟩
  · have hl'_ne : l' ≠ [] := by
      intro hemp
      subst hemp
      simp only [List.append_nil] at hv_eq
      exact absurd (congrArg List.length hv_eq) (ne_of_gt hlen')
    obtain ⟨a, tl, rfl⟩ := List.exists_cons_of_ne_nil hl'_ne
    let w : FreeSemigroup Bool := ⟨a, tl⟩
    have hw_list : freeSemigroupToList w = a :: tl := rfl
    have hv_uw : v = u * w := by
      apply freeSemigroupToList_injective
      rw [freeSemigroupToList_mul, hw_list, hv_eq]
    refine ⟨w, hv_uw, ?_⟩
    have huw_comm : u * w = w * u := by
      apply freeSemigroupToList_injective
      have h1 : freeSemigroupToList u ++ (freeSemigroupToList u ++ freeSemigroupToList w) =
          freeSemigroupToList u ++ (freeSemigroupToList w ++ freeSemigroupToList u) := by
        rw [← hw_list] at hv_eq
        rw [← hv_eq]
        simpa only [hv_uw, freeSemigroupToList_mul, List.append_assoc] using hlist
      rw [freeSemigroupToList_mul, freeSemigroupToList_mul]
      exact List.append_cancel_left h1
    have hhead := congrArg FreeSemigroup.head huw_comm
    simpa [FreeSemigroup.head_mul] using hhead.symm
  · exfalso
    have : (freeSemigroupToList v).length ≤ (freeSemigroupToList u).length := by
      rw [hu_eq, List.length_append]
      exact Nat.le_add_right _ _
    omega

private lemma exists_distinct_words_same_image_of_central_witness_lt
    {G : Type*} [Group G] (φ : FreeSemigroup Bool →ₙ* G)
    {a b : FreeSemigroup Bool} (hab_comm : a * b = b * a) (hab_len : a.length < b.length)
    {c : G} (hc_comm : ∀ g : G, c * g = g * c) (hφab : φ a = c * φ b) :
    ∃ w₁ w₂ : FreeSemigroup Bool, w₁ ≠ w₂ ∧ φ w₁ = φ w₂ := by
  obtain ⟨w, rfl, hw_head⟩ := freeSemigroup_head_ne_of_comm_of_length_lt hab_comm hab_len
  let x : FreeSemigroup Bool := FreeSemigroup.of (!a.head)
  refine ⟨a * x * (a * w), (a * w) * x * a, ?_, ?_⟩
  · intro heq
    have h1 : a * (x * a * w) = a * (w * x * a) := by
      simpa only [mul_assoc] using heq
    have h2 : x * a * w = w * x * a := by
      apply freeSemigroupToList_injective
      have h3 : freeSemigroupToList a ++ freeSemigroupToList (x * a * w) =
          freeSemigroupToList a ++ freeSemigroupToList (w * x * a) := by
        rw [← freeSemigroupToList_mul, ← freeSemigroupToList_mul, h1]
      exact List.append_cancel_left h3
    have hhead := congrArg FreeSemigroup.head h2
    simp only [FreeSemigroup.head_mul, FreeSemigroup.of_head, x] at hhead
    rw [hw_head] at hhead
    cases ha : a.head <;> simp [ha] at hhead
  · calc
      φ (a * x * (a * w))
          = (φ a * φ x) * φ (a * w) := by rw [map_mul, map_mul]
      _ = (c * φ (a * w) * φ x) * φ (a * w) := by rw [hφab]
      _ = φ (a * w) * (c * φ x) * φ (a * w) := by
          rw [hc_comm (φ (a * w))]
          simp only [mul_assoc]
      _ = φ (a * w) * (φ x * c) * φ (a * w) := by rw [hc_comm (φ x)]
      _ = φ (a * w) * φ x * (c * φ (a * w)) := by simp only [mul_assoc]
      _ = φ ((a * w) * x * a) := by rw [← hφab, ← map_mul, ← map_mul]

private lemma exists_distinct_words_same_image_of_central_witness
    {G : Type*} [Group G] (φ : FreeSemigroup Bool →ₙ* G)
    {u v : FreeSemigroup Bool} (hne : u ≠ v)
    {z : G} (hz_comm : ∀ g : G, z * g = g * z) (hφ : φ u = z * φ v) :
    ∃ w₁ w₂ : FreeSemigroup Bool, w₁ ≠ w₂ ∧ φ w₁ = φ w₂ := by
  by_cases hcomm : u * v = v * u
  · have hlen_ne : u.length ≠ v.length := by
      intro hlen
      have hlen' : (freeSemigroupToList u).length = (freeSemigroupToList v).length := by
        simpa [freeSemigroupToList, FreeSemigroup.length] using hlen
      have hlist : freeSemigroupToList u ++ freeSemigroupToList v =
          freeSemigroupToList v ++ freeSemigroupToList u := by
        rw [← freeSemigroupToList_mul, ← freeSemigroupToList_mul, hcomm]
      exact hne (freeSemigroupToList_injective (List.append_inj hlist hlen').1)
    rcases lt_or_gt_of_ne hlen_ne with hlt | hgt
    · exact exists_distinct_words_same_image_of_central_witness_lt φ hcomm hlt hz_comm hφ
    · refine exists_distinct_words_same_image_of_central_witness_lt φ hcomm.symm hgt (c := z⁻¹)
        (fun g ↦ ?_) ?_
      · calc
          z⁻¹ * g = (g⁻¹ * z)⁻¹ := by simp [mul_inv_rev]
          _ = (z * g⁻¹)⁻¹ := by rw [hz_comm g⁻¹]
          _ = g * z⁻¹ := by simp [mul_inv_rev]
      · rw [hφ, inv_mul_cancel_left]
  · refine ⟨u * v, v * u, hcomm, ?_⟩
    calc
      φ (u * v) = (z * φ v) * φ v := by rw [map_mul, hφ]
      _ = z * (φ v * φ v) := mul_assoc _ _ _
      _ = (φ v * φ v) * z := hz_comm (φ v * φ v)
      _ = φ v * (φ v * z) := mul_assoc _ _ _
      _ = φ v * (z * φ v) := by rw [hz_comm (φ v)]
      _ = φ (v * u) := by rw [← hφ, ← map_mul]

private lemma not_injective_of_lowerCentralSeries_eq_bot :
    ∀ (k : ℕ) {G : Type*} [Group G],
      (⊤ : Subgroup G).lowerCentralSeries k = ⊥ →
      ∀ (φ : FreeSemigroup Bool →ₙ* G), ¬ Function.Injective φ
  | 0, G, _, h0, φ, hinj => by
    rw [Subgroup.lowerCentralSeries_zero] at h0
    have htriv : ∀ g : G, g = 1 := fun g ↦ by
      have hg : g ∈ (⊥ : Subgroup G) := h0 ▸ Subgroup.mem_top g
      exact Subgroup.mem_bot.mp hg
    have heq : φ (FreeSemigroup.of true) = φ (FreeSemigroup.of false) := by
      rw [htriv (φ (FreeSemigroup.of true)), htriv (φ (FreeSemigroup.of false))]
    have htf : true = false := congrArg FreeSemigroup.head (hinj heq)
    cases htf
  | k + 1, G, _, hk, φ, hinj => by
    -- Step 1: `N = γ_k(G)` is central in `G` and `G ⧸ N` has `γ_k(G ⧸ N) = ⊥`.
    let N : Subgroup G := (⊤ : Subgroup G).lowerCentralSeries k
    have hz_comm : ∀ z ∈ N, ∀ g : G, z * g = g * z := by
      intro z hz g
      have hmem : ⁅z, g⁆ ∈ (⊤ : Subgroup G).lowerCentralSeries (k + 1) := by
        rw [Subgroup.lowerCentralSeries_succ]
        exact Subgroup.commutator_mem_commutator hz (Subgroup.mem_top g)
      rw [hk, Subgroup.mem_bot] at hmem
      exact commutatorElement_eq_one_iff_mul_comm.mp hmem
    have hquot_nilp : (⊤ : Subgroup (G ⧸ N)).lowerCentralSeries k = ⊥ := by
      rw [← Subgroup.map_top_of_surjective (QuotientGroup.mk' N) (QuotientGroup.mk'_surjective N),
        ← Subgroup.map_lowerCentralSeries]
      change Subgroup.map (QuotientGroup.mk' N) N = ⊥
      rw [Subgroup.map_eq_bot_iff, QuotientGroup.ker_mk']
    -- Step 2: Apply the induction hypothesis to `G ⧸ N` to find `u ≠ v` with `φ u = z * φ v`.
    let ψ : FreeSemigroup Bool →ₙ* (G ⧸ N) := (QuotientGroup.mk' N).toMulHom.comp φ
    have hnot_inj : ¬ Function.Injective ψ :=
      not_injective_of_lowerCentralSeries_eq_bot k hquot_nilp ψ
    rw [Function.Injective, not_forall] at hnot_inj
    obtain ⟨u, hnot_inj⟩ := hnot_inj
    rw [not_forall] at hnot_inj
    obtain ⟨v, hnot_inj⟩ := hnot_inj
    have hquot_eq : QuotientGroup.mk' N (φ u) = QuotientGroup.mk' N (φ v) :=
      Classical.not_not.mp fun hne ↦ hnot_inj fun h ↦ False.elim (hne h)
    have huv_ne : u ≠ v := fun h ↦ hnot_inj (fun _ ↦ h)
    have hz_mem : φ u * (φ v)⁻¹ ∈ N := by
      rw [← QuotientGroup.ker_mk' N, MonoidHom.mem_ker, map_mul, map_inv, hquot_eq, mul_inv_cancel]
    have hφ_eq : φ u = (φ u * (φ v)⁻¹) * φ v := by
      rw [inv_mul_cancel_right]
    -- Step 3: Lift the central witness `u ≠ v` to a collision for `φ`.
    obtain ⟨w₁, w₂, hw_ne, hφw⟩ :=
      exists_distinct_words_same_image_of_central_witness φ huv_ne (hz_comm _ hz_mem) hφ_eq
    exact hw_ne (hinj hφw)

/-- No nilpotent group `G` admits an injective semigroup homomorphism from the free semigroup
`FreeSemigroup Bool` of rank $2$. -/
theorem not_injective_freeSemigroup_of_isNilpotent {G : Type*} [Group G] [Group.IsNilpotent G]
    (φ : FreeSemigroup Bool →ₙ* G) : ¬ Function.Injective φ := by
  obtain ⟨k, hk⟩ := (Subgroup.nilpotent_iff_lowerCentralSeries (G := G)).mp inferInstance
  exact not_injective_of_lowerCentralSeries_eq_bot k hk φ

end NilpotentObstruction

end Group

namespace MulAction

/-- A group `G` that admits a semi ping-pong action on some set `X` cannot be nilpotent. -/
theorem IsSemiPingPong.not_isNilpotent {G X : Type*} [Group G] [MulAction G X]
    {A B₁ B₂ : Set X} {g₁ g₂ : G} (h : IsSemiPingPong G A B₁ B₂ g₁ g₂) :
    ¬ Group.IsNilpotent G := by
  intro hnilp
  exact Group.not_injective_freeSemigroup_of_isNilpotent _ h.injective_freeSemigroupLift

section Witnesses

/-- The left Cantor contraction $x \mapsto x / 3$ as a self-homeomorphism of $\mathbb{R}$. -/
@[expose]
noncomputable def cantorLeftHomeomorph : ℝ ≃ₜ ℝ where
  toFun x := x / 3
  invFun x := 3 * x
  left_inv x := by ring
  right_inv x := by ring
  continuous_toFun := continuous_id.div_const 3
  continuous_invFun := continuous_const.mul continuous_id

/-- The right Cantor contraction $x \mapsto (x + 2) / 3$ as a self-homeomorphism of
$\mathbb{R}$. -/
@[expose]
noncomputable def cantorRightHomeomorph : ℝ ≃ₜ ℝ where
  toFun x := (x + 2) / 3
  invFun x := 3 * x - 2
  left_inv x := by ring
  right_inv x := by ring
  continuous_toFun := (continuous_id.add continuous_const).div_const 3
  continuous_invFun := (continuous_const.mul continuous_id).sub continuous_const

/-- Positive witness: `cantorLeftHomeomorph` and `cantorRightHomeomorph` satisfy the semi
ping-pong condition on $[0, 1]$ with disjoint subintervals $[0, 1/3]$ and $[2/3, 1]$. -/
theorem isSemiPingPong_cantorHomeomorph :
    IsSemiPingPong (ℝ ≃ₜ ℝ) (Set.Icc (0 : ℝ) 1) (Set.Icc 0 (1 / 3)) (Set.Icc (2 / 3) 1)
      cantorLeftHomeomorph cantorRightHomeomorph := by
  refine ⟨⟨0, by norm_num⟩, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx
    exact ⟨hx.1, by linarith [hx.2]⟩
  · intro x hx
    exact ⟨by linarith [hx.1], hx.2⟩
  · refine Set.disjoint_left.mpr fun x hx₁ hx₂ ↦ ?_
    linarith [hx₁.2, hx₂.1]
  · rintro _ ⟨x, hx, rfl⟩
    change x / 3 ∈ Set.Icc (0 : ℝ) (1 / 3)
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
  · rintro _ ⟨x, hx, rfl⟩
    change (x + 2) / 3 ∈ Set.Icc (2 / 3 : ℝ) 1
    exact ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- The Cantor homeomorphisms generate an embedded copy of `FreeSemigroup Bool` inside
$\mathbb{R} \simeq_t \mathbb{R}$. -/
theorem injective_freeSemigroupLift_cantorHomeomorph :
    Function.Injective
      (FreeSemigroup.lift fun b : Bool ↦ cond b cantorLeftHomeomorph cantorRightHomeomorph) :=
  isSemiPingPong_cantorHomeomorph.injective_freeSemigroupLift

/-- Consequently, the self-homeomorphism group $\mathbb{R} \simeq_t \mathbb{R}$ is not
nilpotent. -/
theorem not_isNilpotent_homeomorph_real : ¬ Group.IsNilpotent (ℝ ≃ₜ ℝ) :=
  isSemiPingPong_cantorHomeomorph.not_isNilpotent

/-- Negative witness: `Multiplicative ℤ` admits no semi ping-pong action on any set `X`. -/
theorem not_isSemiPingPong_int {X : Type*} [MulAction (Multiplicative ℤ) X]
    (A B₁ B₂ : Set X) (g₁ g₂ : Multiplicative ℤ) :
    ¬ IsSemiPingPong (Multiplicative ℤ) A B₁ B₂ g₁ g₂ :=
  fun h ↦ h.not_isNilpotent inferInstance

end Witnesses

end MulAction

namespace Group

/-- Negative witness: `Multiplicative ℤ` admits no injective semigroup homomorphism from
`FreeSemigroup Bool`. -/
theorem not_injective_freeSemigroup_int (φ : FreeSemigroup Bool →ₙ* Multiplicative ℤ) :
    ¬ Function.Injective φ :=
  not_injective_freeSemigroup_of_isNilpotent φ

end Group

namespace AddGroup

/-- Additive negative witness: `ℤ` admits no injective additive semigroup homomorphism from
`FreeAddSemigroup Bool`. -/
theorem not_injective_freeAddSemigroup_int (φ : FreeAddSemigroup Bool →ₙ+ ℤ) :
    ¬ Function.Injective φ := by
  intro hinj
  have hcomm :
      φ (FreeAddSemigroup.of true + FreeAddSemigroup.of false) =
        φ (FreeAddSemigroup.of false + FreeAddSemigroup.of true) := by
    simp only [map_add, add_comm]
  have hhead := congrArg FreeAddSemigroup.head (hinj hcomm)
  simp at hhead

end AddGroup
