module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.CoverGraph

import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Card
import Mathlib.Order.Interval.Finset.Nat

/-!
# Two-Ball Separation Lower Bounds in High-Girth Homology Covers

Establishes a purely graph-theoretic lower bound on the number of separating cuts between two
vertices `a, b : Group.CoverVert Z` lying outside the union of two small metric balls in the base
graph `Z : Group.LogGirthBipartiteGraph g`.

## Proof overview

1. **Ball-Gap Lemma** (`ball_gap_of_simplePath`): any simple path in `Z` whose endpoints both lie in
   a ball of radius `R` has length either `≤ 2 * R` or `> g - 2 * R`.
2. **Single-Ball & Two-Ball Path Dichotomy** (`simplePath_outside_two_balls`): for any simple path
   `p` in `Z` and two balls `B(u₁, r), B(u₂, r)` with `12 * r < g`, either at most `4 * r` edges of
   `p` lie inside the two balls, or strictly more than `g - 4 * r` edges of `p` lie outside both
   balls.
3. **Cover Separation Outside Two Balls** (`cover_sep_outside_two_balls`): if `a, b : CoverVert Z`
   have fewer than `g - 4 * r` separating cuts outside `ballEdges Z u₁ r ∪ ballEdges Z u₂ r`, then
   their separating cut set `sepCuts Z a b` is acyclic in `Z`, so `Group.cover_forest_sep` realizes
   a cover walk of length `(sepCuts Z a b).card` projecting to a simple path in `Z`, yielding
   `L ≤ E_out.card + 4 * r` for any lower bound `L` on the cover distance between `a` and `b`.

## Main declarations

* `Group.WithinDist`, `Group.ballEdges`, `Group.sepCuts`: bounded-distance predicate, ball edge
  sets, and separating cut finsets.
* `Group.ball_gap_of_simplePath`, `Group.simplePath_outside_two_balls`: ball-gap and two-ball
  dichotomy for simple paths in `Z`.
* `Group.cover_sep_outside_two_balls`: lower bound on separating cuts outside two small balls.
-/

@[expose] public section

namespace Group

section CoverSeparation

variable {g : ℕ} (Z : LogGirthBipartiteGraph g)

/-- Two vertices of `Z` lie within graph distance `r` if connected by a walk of length `≤ r`. -/
def WithinDist (u v : Z.V) (r : ℕ) : Prop :=
  ∃ (L : ℕ) (p : Fin (L + 1) → Z.V), L ≤ r ∧ IsGraphWalk Z.adj p ∧ p 0 = u ∧ p (Fin.last L) = v

/-- Reflexivity of `WithinDist`. -/
@[simp] theorem withinDist_refl (u : Z.V) (r : ℕ) : WithinDist Z u u r :=
  ⟨0, fun _ ↦ u, Nat.zero_le r, fun i ↦ Fin.elim0 i, rfl, rfl⟩

/-- Monotonicity of `WithinDist` in the radius. -/
theorem withinDist_mono {u v : Z.V} {r₁ r₂ : ℕ} (h : WithinDist Z u v r₁) (hle : r₁ ≤ r₂) :
    WithinDist Z u v r₂ := by
  rcases h with ⟨L, p, hL, hp, h0, hlast⟩
  exact ⟨L, p, hL.trans hle, hp, h0, hlast⟩

/-- Symmetry of `WithinDist`. -/
theorem withinDist_symm {u v : Z.V} {r : ℕ} (h : WithinDist Z u v r) : WithinDist Z v u r := by
  rcases h with ⟨L, p, hL, hp, h0, hlast⟩
  refine ⟨L, fun i ↦ p i.rev, hL, ?_, ?_, ?_⟩
  · intro i
    dsimp only
    have hstep := hp ⟨L - 1 - i.val, by omega⟩
    have h1 : p i.castSucc.rev = p (⟨L - 1 - i.val, by omega⟩ : Fin L).succ := by
      congr 1; exact Fin.ext (by simp [Fin.rev]; omega)
    have h2 : p i.succ.rev = p (⟨L - 1 - i.val, by omega⟩ : Fin L).castSucc := by
      congr 1; exact Fin.ext (by simp [Fin.rev]; omega)
    rw [h1, h2]
    exact Z.symm _ _ hstep
  · simpa [Fin.rev_zero] using hlast
  · simpa [Fin.rev_last] using h0

/-- Concatenation of two walks in `Z`. -/
private def concatWalk {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → Z.V) (p₂ : Fin (L₂ + 1) → Z.V) :
    Fin (L₁ + L₂ + 1) → Z.V :=
  fun i ↦ if h : i.val ≤ L₁ then p₁ ⟨i.val, by omega⟩ else p₂ ⟨i.val - L₁, by omega⟩

private lemma isGraphWalk_concatWalk {L₁ L₂ : ℕ}
    {p₁ : Fin (L₁ + 1) → Z.V} {p₂ : Fin (L₂ + 1) → Z.V}
    (hp₁ : IsGraphWalk Z.adj p₁) (hp₂ : IsGraphWalk Z.adj p₂)
    (hjoin : p₁ (Fin.last L₁) = p₂ 0) :
    IsGraphWalk Z.adj (concatWalk Z p₁ p₂) := by
  intro i
  by_cases hi : i.val < L₁
  · have h1 : i.val ≤ L₁ := by omega
    have h2 : i.val + 1 ≤ L₁ := by omega
    have ha : concatWalk Z p₁ p₂ i.castSucc = p₁ (⟨i.val, hi⟩ : Fin L₁).castSucc := by
      simp [concatWalk, h1]
    have hb : concatWalk Z p₁ p₂ i.succ = p₁ (⟨i.val, hi⟩ : Fin L₁).succ := by
      simp [concatWalk, h2]
    rw [ha, hb]
    exact hp₁ ⟨i.val, hi⟩
  · by_cases heq : i.val = L₁
    · have h1 : i.val ≤ L₁ := by omega
      have h2 : ¬ (i.val + 1 ≤ L₁) := by omega
      have ha : concatWalk Z p₁ p₂ i.castSucc = p₂ (⟨0, by omega⟩ : Fin L₂).castSucc := by
        have hidx : (⟨i.val, by omega⟩ : Fin (L₁ + 1)) = Fin.last L₁ :=
          Fin.ext (by simp [Fin.last, heq])
        simp only [concatWalk, Fin.val_castSucc, h1, ↓reduceDIte, hidx]
        exact hjoin
      have hb : concatWalk Z p₁ p₂ i.succ = p₂ (⟨0, by omega⟩ : Fin L₂).succ := by
        simp only [concatWalk, Fin.val_succ, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
      rw [ha, hb]
      exact hp₂ ⟨0, by omega⟩
    · have h1 : ¬ (i.val ≤ L₁) := by omega
      have h2 : ¬ (i.val + 1 ≤ L₁) := by omega
      have hlt : i.val - L₁ < L₂ := by omega
      have ha : concatWalk Z p₁ p₂ i.castSucc = p₂ (⟨i.val - L₁, hlt⟩ : Fin L₂).castSucc := by
        simp [concatWalk, h1]
      have hb : concatWalk Z p₁ p₂ i.succ = p₂ (⟨i.val - L₁, hlt⟩ : Fin L₂).succ := by
        simp only [concatWalk, Fin.val_succ, h2, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp; omega)
      rw [ha, hb]
      exact hp₂ ⟨i.val - L₁, hlt⟩

private lemma concatWalk_zero {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → Z.V) (p₂ : Fin (L₂ + 1) → Z.V) :
    concatWalk Z p₁ p₂ 0 = p₁ 0 := by
  simp [concatWalk]

private lemma concatWalk_last {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → Z.V) (p₂ : Fin (L₂ + 1) → Z.V)
    (hjoin : p₁ (Fin.last L₁) = p₂ 0) :
    concatWalk Z p₁ p₂ (Fin.last (L₁ + L₂)) = p₂ (Fin.last L₂) := by
  by_cases hL₂ : L₂ = 0
  · subst hL₂
    simp only [Nat.add_zero, concatWalk, Fin.val_last, le_refl, ↓reduceDIte]
    have hidx : (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) = Fin.last L₁ := Fin.ext rfl
    have h0 : (Fin.last 0 : Fin 1) = 0 := Fin.ext rfl
    rw [hidx, h0]
    exact hjoin
  · have hnot : ¬ (L₁ + L₂ ≤ L₁) := by omega
    simp only [concatWalk, Fin.val_last, hnot, ↓reduceDIte]
    congr 1; exact Fin.ext (by simp [Fin.last])

/-- Triangle inequality for `WithinDist`. -/
theorem withinDist_trans {u v w : Z.V} {r₁ r₂ : ℕ}
    (h₁ : WithinDist Z u v r₁) (h₂ : WithinDist Z v w r₂) :
    WithinDist Z u w (r₁ + r₂) := by
  rcases h₁ with ⟨L₁, p₁, hL₁, hp₁, h10, h1L⟩
  rcases h₂ with ⟨L₂, p₂, hL₂, hp₂, h20, h2L⟩
  have hjoin : p₁ (Fin.last L₁) = p₂ 0 := h1L.trans h20.symm
  refine ⟨L₁ + L₂, concatWalk Z p₁ p₂, by omega, isGraphWalk_concatWalk Z hp₁ hp₂ hjoin, ?_, ?_⟩
  · rw [concatWalk_zero, h10]
  · rw [concatWalk_last Z p₁ p₂ hjoin, h2L]

/-- `walkParity` of a concatenated walk is the pointwise XOR of the two parities. -/
private lemma walkParity_concatWalk :
    ∀ {L₁ L₂ : ℕ} (p₁ : Fin (L₁ + 1) → Z.V) (p₂ : Fin (L₂ + 1) → Z.V)
      (hp₁ : IsGraphWalk Z.adj p₁) (hp₂ : IsGraphWalk Z.adj p₂)
      (hjoin : p₁ (Fin.last L₁) = p₂ 0),
      walkParity Z (concatWalk Z p₁ p₂) (isGraphWalk_concatWalk Z hp₁ hp₂ hjoin) =
        xorVec Z (walkParity Z p₁ hp₁) (walkParity Z p₂ hp₂) := by
  intro L₁ L₂
  induction L₂ with
  | zero =>
    intro p₁ p₂ hp₁ hp₂ hjoin
    have heq : concatWalk Z p₁ p₂ = p₁ := by
      funext i
      have hi : i.val ≤ L₁ := Nat.le_of_lt_succ i.isLt
      simp [concatWalk, hi]
    have hpar_eq :
        walkParity Z (concatWalk Z p₁ p₂) (isGraphWalk_concatWalk Z hp₁ hp₂ hjoin) =
          walkParity Z p₁ hp₁ := by
      congr 1
    rw [hpar_eq]
    exact (xorVec_zero_right Z (walkParity Z p₁ hp₁)).symm
  | succ m ih =>
    intro p₁ p₂ hp₁ hp₂ hjoin
    let p₂' : Fin (m + 1) → Z.V := fun i ↦ p₂ i.castSucc
    have hp₂' : IsGraphWalk Z.adj p₂' := fun i ↦ hp₂ i.castSucc
    have hjoin' : p₁ (Fin.last L₁) = p₂' 0 := hjoin
    have hprefix : (fun i : Fin (L₁ + m + 1) ↦ concatWalk Z p₁ p₂ i.castSucc) =
        concatWalk Z p₁ p₂' := by
      funext i
      by_cases hi : i.val ≤ L₁
      · simp [concatWalk, hi]
      · simp [concatWalk, hi, p₂']
    have hstep1 : concatWalk Z p₁ p₂ (Fin.last (L₁ + m)).castSucc =
        p₂ (Fin.last m).castSucc := by
      by_cases hm : m = 0
      · subst hm
        simp only [Nat.add_zero, concatWalk, Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte]
        have hidx : (⟨L₁, Nat.lt_succ_self L₁⟩ : Fin (L₁ + 1)) = Fin.last L₁ := Fin.ext rfl
        rw [hidx]
        exact hjoin
      · have hnot : ¬ (L₁ + m ≤ L₁) := by omega
        simp only [concatWalk, Fin.val_castSucc, Fin.val_last, hnot, ↓reduceDIte]
        congr 1; exact Fin.ext (by simp [Fin.last])
    have hstep2 : concatWalk Z p₁ p₂ (Fin.last (L₁ + m + 1)) = p₂ (Fin.last (m + 1)) := by
      have hnot : ¬ (L₁ + m + 1 ≤ L₁) := by omega
      simp only [concatWalk, Fin.val_last, hnot, ↓reduceDIte]
      congr 1; exact Fin.ext (by simp [Fin.last]; omega)
    have hpar_lhs :
        walkParity Z (concatWalk Z p₁ p₂) (isGraphWalk_concatWalk Z hp₁ hp₂ hjoin) =
          xorVec Z
            (walkParity Z (concatWalk Z p₁ p₂') (isGraphWalk_concatWalk Z hp₁ hp₂' hjoin'))
            (edgeVec Z (Z.edgeOf (p₂ (Fin.last m).castSucc) (p₂ (Fin.last (m + 1)))
              (by simpa [Fin.succ_last] using hp₂ (Fin.last m)))) := by
      exact congrArg₂ (xorVec Z) (by congr 1) (congrArg (edgeVec Z) (by
        rw [Z.edgeOf_eq_iff]
        exact Or.inl ⟨hstep1, hstep2⟩))
    rw [hpar_lhs, ih p₁ p₂' hp₁ hp₂' hjoin', xorVec_assoc]
    rfl

/-- The edge set traversed by a walk `p : Fin (L + 1) → Z.V`. -/
def baseWalkEdges {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p) :
    Finset (BipartiteEdge Z) :=
  Finset.univ.image (fun i : Fin L ↦ Z.edgeOf (p i.castSucc) (p i.succ) (hp i))

/-- Every edge with odd parity along `p` belongs to `baseWalkEdges Z p hp`. -/
theorem mem_baseWalkEdges_of_walkParity_true :
    ∀ {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p) (e : BipartiteEdge Z),
      walkParity Z p hp e = true → e ∈ baseWalkEdges Z p hp := by
  intro L
  induction L with
  | zero =>
    intro p hp e he
    exact Bool.noConfusion he
  | succ m ih =>
    intro p hp e he
    let p' : Fin (m + 1) → Z.V := fun i ↦ p i.castSucc
    have hp' : IsGraphWalk Z.adj p' := fun i ↦ hp i.castSucc
    let hlast : Z.adj (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) := by
      simpa [Fin.succ_last] using hp (Fin.last m)
    let e_last := Z.edgeOf (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) hlast
    change xor (walkParity Z p' hp' e) (decide (e = e_last)) = true at he
    by_cases hEq : e = e_last
    · subst hEq
      refine Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, ?_⟩
      rw [Z.edgeOf_eq_iff]
      exact Or.inl ⟨rfl, by simp [Fin.succ_last]⟩
    · simp only [hEq, decide_false, Bool.xor_false] at he
      rcases Finset.mem_image.mp (ih p' hp' e he) with ⟨i, _, hi⟩
      refine Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, ?_⟩
      rw [← hi, Z.edgeOf_eq_iff]
      exact Or.inl ⟨rfl, rfl⟩

/-- If every step of `p` traverses a distinct edge of `Z`, then `walkParity Z p hp e = true`
precisely on `baseWalkEdges Z p hp`. -/
private lemma walkParity_eq_true_iff_of_injEdges :
    ∀ {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p),
      Function.Injective (fun i : Fin L ↦ Z.edgeOf (p i.castSucc) (p i.succ) (hp i)) →
      ∀ e : BipartiteEdge Z, walkParity Z p hp e = true ↔ e ∈ baseWalkEdges Z p hp := by
  intro L
  induction L with
  | zero =>
    intro p hp _ e
    change false = true ↔ e ∈ baseWalkEdges Z p hp
    simp [baseWalkEdges]
  | succ m ih =>
    intro p hp hinj e
    let p' : Fin (m + 1) → Z.V := fun i ↦ p i.castSucc
    have hp' : IsGraphWalk Z.adj p' := fun i ↦ hp i.castSucc
    have hinj' : Function.Injective
        (fun i : Fin m ↦ Z.edgeOf (p' i.castSucc) (p' i.succ) (hp' i)) := by
      intro i j hij
      have h' : Z.edgeOf (p i.castSucc.castSucc) (p i.castSucc.succ) (hp i.castSucc) =
          Z.edgeOf (p j.castSucc.castSucc) (p j.castSucc.succ) (hp j.castSucc) := by
        simpa [p'] using hij
      exact Fin.castSucc_injective m (hinj h')
    let hlast : Z.adj (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) := by
      simpa [Fin.succ_last] using hp (Fin.last m)
    let e_last := Z.edgeOf (p (Fin.last m).castSucc) (p (Fin.last (m + 1))) hlast
    have hnotmem : e_last ∉ baseWalkEdges Z p' hp' := by
      intro hmem
      rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
      have hEq : Z.edgeOf (p i.castSucc.castSucc) (p i.castSucc.succ) (hp i.castSucc) =
          Z.edgeOf (p (Fin.last m).castSucc) (p (Fin.last m).succ) (hp (Fin.last m)) := by
        rw [Z.edgeOf_eq_iff] at hi ⊢
        simpa [p', e_last, Fin.succ_last] using hi
      have hfin := hinj hEq
      have hlt : i.castSucc.val < (Fin.last m).val := i.isLt
      rw [hfin] at hlt
      exact lt_irrefl _ hlt
    change xor (walkParity Z p' hp' e) (decide (e = e_last)) = true ↔ e ∈ baseWalkEdges Z p hp
    by_cases hEq : e = e_last
    · subst hEq
      have hp'_false : walkParity Z p' hp' e_last = false := by
        cases hv : walkParity Z p' hp' e_last
        · rfl
        · exact absurd ((ih p' hp' hinj' e_last).mp hv) hnotmem
      rw [hp'_false]
      simp only [decide_true, Bool.false_xor, true_iff]
      refine Finset.mem_image.mpr ⟨Fin.last m, Finset.mem_univ _, ?_⟩
      rw [Z.edgeOf_eq_iff]
      exact Or.inl ⟨rfl, by simp [Fin.succ_last]⟩
    · simp only [hEq, decide_false, Bool.xor_false]
      rw [ih p' hp' hinj' e]
      constructor
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        refine Finset.mem_image.mpr ⟨i.castSucc, Finset.mem_univ _, ?_⟩
        rw [← hi, Z.edgeOf_eq_iff]; exact Or.inl ⟨rfl, rfl⟩
      · intro hmem
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        by_cases hlast_i : i = Fin.last m
        · subst hlast_i
          exfalso; apply hEq
          rw [← hi, Z.edgeOf_eq_iff]
          exact Or.inl ⟨rfl, by simp [Fin.succ_last]⟩
        · have hlt : i.val < m := lt_of_le_of_ne (Nat.le_of_lt_succ i.isLt)
            (fun h ↦ hlast_i (Fin.ext h))
          refine Finset.mem_image.mpr ⟨⟨i.val, hlt⟩, Finset.mem_univ _, ?_⟩
          rw [← hi, Z.edgeOf_eq_iff]; exact Or.inl ⟨rfl, rfl⟩

/-- Any vertex-injective walk traverses distinct undirected edges at every step. -/
theorem injEdges_of_injective_walk {L : ℕ} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p) :
    Function.Injective (fun i : Fin L ↦ Z.edgeOf (p i.castSucc) (p i.succ) (hp i)) := by
  intro i j hij
  rcases (Z.edgeOf_eq_iff (hp i) (hp j)).mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · have hcast : i.castSucc = j.castSucc := hinj h1
    exact Fin.ext (by simpa using congrArg Fin.val hcast)
  · have h1' := congrArg Fin.val (hinj h1)
    have h2' := congrArg Fin.val (hinj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at h1' h2'
    omega

/-- Edge-set cardinality of a vertex-injective walk equals its length. -/
theorem card_baseWalkEdges_of_injective {L : ℕ} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p) :
    (baseWalkEdges Z p hp).card = L := by
  unfold baseWalkEdges
  rw [Finset.card_image_of_injective _ (injEdges_of_injective_walk Z hp hinj),
    Finset.card_univ, Fintype.card_fin]

/-- Restricting a walk `p : Fin (L + 1) → Z.V` to the subinterval `[a, b]`. -/
def subWalk {L : ℕ} (p : Fin (L + 1) → Z.V) (a b : ℕ) (hab : a ≤ b) (hb : b ≤ L) :
    Fin (b - a + 1) → Z.V :=
  fun t ↦ p ⟨a + t.val, by omega⟩

/-- `subWalk` of a walk is a walk. -/
theorem isGraphWalk_subWalk {L : ℕ} {p : Fin (L + 1) → Z.V} (hp : IsGraphWalk Z.adj p)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) :
    IsGraphWalk Z.adj (subWalk Z p a b hab hb) := by
  intro t
  have hlt : a + t.val < L := by omega
  have h1 : subWalk Z p a b hab hb t.castSucc = p (⟨a + t.val, hlt⟩ : Fin L).castSucc := rfl
  have h2 : subWalk Z p a b hab hb t.succ = p (⟨a + t.val, hlt⟩ : Fin L).succ := rfl
  rw [h1, h2]
  exact hp ⟨a + t.val, hlt⟩

/-- `subWalk` of an injective walk is injective. -/
theorem injective_subWalk {L : ℕ} {p : Fin (L + 1) → Z.V} (hinj : Function.Injective p)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ L) : Function.Injective (subWalk Z p a b hab hb) := by
  intro t₁ t₂ h
  have hval := congrArg Fin.val (hinj h)
  dsimp only at hval
  exact Fin.ext (by omega)

/-- **Ball-Gap Lemma**: any vertex-injective walk in `Z` whose endpoints both lie within distance
`R` of a center `u` has length either `≤ 2 * R` or strictly greater than `g - 2 * R`. -/
theorem ball_gap_of_simplePath {L R : ℕ} {u : Z.V} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p)
    (h0 : WithinDist Z u (p 0) R) (hL : WithinDist Z u (p (Fin.last L)) R) :
    L ≤ 2 * R ∨ g < L + 2 * R := by
  by_cases hle : L ≤ 2 * R
  · exact Or.inl hle
  · right
    have hgt : 2 * R < L := by omega
    have hret : WithinDist Z (p (Fin.last L)) (p 0) (R + R) :=
      withinDist_trans Z (withinDist_symm Z hL) h0
    rcases hret with ⟨M, w, hM, hw, hw0, hwM⟩
    let pw := concatWalk Z p w
    have hpw : IsGraphWalk Z.adj pw := isGraphWalk_concatWalk Z hp hw hw0.symm
    let S := Finset.univ.filter (fun e ↦ walkParity Z pw hpw e = true)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hpar_eq : walkParity Z p hp = walkParity Z w hw := by
        funext e
        have hxor := congrFun (walkParity_concatWalk Z p w hp hw hw0.symm) e
        have hfalse : walkParity Z pw hpw e = false := by
          cases hv : walkParity Z pw hpw e
          · rfl
          · exfalso
            have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
            rw [hemp] at this; exact Finset.notMem_empty e this
        change walkParity Z pw hpw e = xor (walkParity Z p hp e) (walkParity Z w hw e) at hxor
        rw [hfalse] at hxor
        cases h1 : walkParity Z p hp e <;> cases h2 : walkParity Z w hw e <;>
          rw [h1, h2] at hxor <;> simp at hxor ⊢
      have hcard_p : (Finset.univ.filter (fun e ↦ walkParity Z p hp e = true)).card = L := by
        have hset : Finset.univ.filter (fun e ↦ walkParity Z p hp e = true) =
            baseWalkEdges Z p hp := by
          ext e
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          exact walkParity_eq_true_iff_of_injEdges Z p hp (injEdges_of_injective_walk Z hp hinj) e
        rw [hset, card_baseWalkEdges_of_injective Z hp hinj]
      have hcard_w : (Finset.univ.filter (fun e ↦ walkParity Z w hw e = true)).card ≤ M :=
        card_walkParity_le Z w hw
      rw [← hpar_eq, hcard_p] at hcard_w
      omega
    have hSdeg : ∀ v : Z.V, (∃ x, subAdj Z S v x) →
        2 ≤ (Finset.univ.filter (fun x ↦ subAdj Z S v x)).card := by
      intro v ⟨x, hvx⟩
      have hpos : 0 < (Finset.univ.filter (fun y ↦ subAdj Z S v y)).card :=
        Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩⟩
      have hmod := walkParity_deg_mod_two Z pw hpw v
      change (Finset.univ.filter (fun y ↦ subAdj Z S v y)).card % 2 = _ at hmod
      have hclosed : pw 0 = pw (Fin.last (L + M)) := by
        dsimp only [pw]
        rw [concatWalk_zero, concatWalk_last Z p w hw0.symm, hwM]
      simp only [hclosed, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hmod
      omega
    obtain ⟨k, cyc, hk3, hkS, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z S hSne hSdeg
    have hg_lt : g < k := by
      by_contra hkle; push Not at hkle
      exact Z.girth k cyc hk3 hkle hkinj (fun i ↦ (hkadj i).1)
    have hS_le : S.card ≤ L + M := card_walkParity_le Z pw hpw
    omega

/-- Set of edges of `Z` having both endpoints within distance `r` of `u`. -/
noncomputable def ballEdges (u : Z.V) (r : ℕ) : Finset (BipartiteEdge Z) := by
  classical
  exact Finset.univ.filter (fun e : BipartiteEdge Z ↦
    WithinDist Z u e.val.1 r ∧ WithinDist Z u e.val.2 r)

/-- Membership criterion for `ballEdges`. -/
@[simp] theorem mem_ballEdges_iff (u : Z.V) (r : ℕ) (e : BipartiteEdge Z) :
    e ∈ ballEdges Z u r ↔ WithinDist Z u e.val.1 r ∧ WithinDist Z u e.val.2 r := by
  classical
  simp [ballEdges]

/-- Characterization of `Z.edgeOf x y h ∈ ballEdges Z u r` via the endpoints `x, y`. -/
theorem edgeOf_mem_ballEdges_iff {u x y : Z.V} {r : ℕ} (h : Z.adj x y) :
    Z.edgeOf x y h ∈ ballEdges Z u r ↔ WithinDist Z u x r ∧ WithinDist Z u y r := by
  rw [mem_ballEdges_iff]
  rcases Z.edgeOf_val h with hv | hv
  · rw [hv]
  · rw [hv]; exact and_comm

/-- If `a < b` on an injective walk both lie in `B(u, R)` with `2 * R < b - a` and `6 * R < g`,
then there is a consecutive pair `i < j` in `[a, b]` of visits to `B(u, R)` with no interior
visit to `B(u, R)` and `g < (j - i) + 2 * R`. -/
private lemma simplePath_large_gap_of_far_endpoints {L R : ℕ} {u : Z.V}
    {p : Fin (L + 1) → Z.V} (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p)
    (h6R : 6 * R < g) {a b : ℕ} (hb : b ≤ L) (hfar : 2 * R < b - a)
    (ha : WithinDist Z u (p ⟨a, by omega⟩) R) (hbu : WithinDist Z u (p ⟨b, by omega⟩) R) :
    ∃ (i j : ℕ) (_ : a ≤ i) (_ : i < j) (_ : j ≤ b), g < (j - i) + 2 * R ∧
      WithinDist Z u (p ⟨i, by omega⟩) R ∧ WithinDist Z u (p ⟨j, by omega⟩) R ∧
      ∀ (t : ℕ) (_ : i < t) (_ : t < j), ¬ WithinDist Z u (p ⟨t, by omega⟩) R := by
  classical
  let S : Finset ℕ := (Finset.Icc a b).filter
    (fun t ↦ ∃ ht : t ≤ L, WithinDist Z u (p ⟨t, by omega⟩) R)
  have haS : a ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨le_refl a, by omega⟩, by omega, ha⟩
  have hbS : b ∈ S := Finset.mem_filter.mpr
    ⟨Finset.mem_Icc.mpr ⟨by omega, le_refl b⟩, hb, hbu⟩
  by_contra hno
  push Not at hno
  have hconsec : ∀ i j : ℕ, i ∈ S → j ∈ S → i < j →
      (∀ t : ℕ, i < t → t < j → t ∉ S) → j - i ≤ 2 * R := by
    intro i j hiS hjS hij hgap
    rcases Finset.mem_filter.mp hiS with ⟨hiI, hiL, hiB⟩
    rcases Finset.mem_filter.mp hjS with ⟨hjI, hjL, hjB⟩
    have hi_ge : a ≤ i := (Finset.mem_Icc.mp hiI).1
    have hj_le : j ≤ b := (Finset.mem_Icc.mp hjI).2
    have h0_sub : WithinDist Z u (subWalk Z p i j (le_of_lt hij) hjL 0) R := by
      have hidx : (⟨i + 0, by omega⟩ : Fin (L + 1)) = ⟨i, by omega⟩ := Fin.ext (by simp)
      simpa [subWalk, hidx] using hiB
    have hlast_sub : WithinDist Z u
        (subWalk Z p i j (le_of_lt hij) hjL (Fin.last (j - i))) R := by
      have hidx : (⟨i + (j - i), by omega⟩ : Fin (L + 1)) = ⟨j, by omega⟩ :=
        Fin.ext (by dsimp only; omega)
      change WithinDist Z u (p ⟨i + (j - i), by omega⟩) R
      rw [hidx]
      exact hjB
    have hsub := ball_gap_of_simplePath Z
      (isGraphWalk_subWalk Z hp (le_of_lt hij) hjL)
      (injective_subWalk Z hinj (le_of_lt hij) hjL) h0_sub hlast_sub
    rcases hsub with hle | hgt
    · exact hle
    · exfalso
      have hbad := hno i j hi_ge hij hj_le hgt hiB hjB
      rcases hbad with ⟨t, hit, htj, htB⟩
      exact hgap t hit htj (Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega, htB⟩)
  let Far : Finset ℕ := S.filter (fun t ↦ 2 * R < t - a)
  have hFar_ne : Far.Nonempty := ⟨b, Finset.mem_filter.mpr ⟨hbS, hfar⟩⟩
  let t₀ := Far.min' hFar_ne
  have ht₀_Far : t₀ ∈ Far := Finset.min'_mem Far hFar_ne
  have ht₀_S : t₀ ∈ S := (Finset.mem_filter.mp ht₀_Far).1
  have ht₀_far : 2 * R < t₀ - a := (Finset.mem_filter.mp ht₀_Far).2
  let Prev : Finset ℕ := S.filter (fun t ↦ t < t₀)
  have hPrev_ne : Prev.Nonempty := ⟨a, Finset.mem_filter.mpr ⟨haS, by omega⟩⟩
  let t₁ := Prev.max' hPrev_ne
  have ht₁_Prev : t₁ ∈ Prev := Finset.max'_mem Prev hPrev_ne
  have ht₁_S : t₁ ∈ S := (Finset.mem_filter.mp ht₁_Prev).1
  have ht₁_lt : t₁ < t₀ := (Finset.mem_filter.mp ht₁_Prev).2
  have hgap_t₁_t₀ : ∀ t : ℕ, t₁ < t → t < t₀ → t ∉ S := by
    intro t ht1 ht2 htS
    have hle : t ≤ t₁ := Finset.le_max' Prev t (Finset.mem_filter.mpr ⟨htS, ht2⟩)
    omega
  have hstep_le : t₀ - t₁ ≤ 2 * R := hconsec t₁ t₀ ht₁_S ht₀_S ht₁_lt hgap_t₁_t₀
  have ht₁_le : t₁ - a ≤ 2 * R := by
    by_contra hgt; push Not at hgt
    have ht₁_Far : t₁ ∈ Far := Finset.mem_filter.mpr ⟨ht₁_S, hgt⟩
    have hle : t₀ ≤ t₁ := Finset.min'_le Far t₁ ht₁_Far
    omega
  rcases Finset.mem_filter.mp ht₀_S with ⟨ht₀I, ht₀L, ht₀B⟩
  have ha_le_t₀ : a ≤ t₀ := (Finset.mem_Icc.mp ht₀I).1
  have ht₁_ge_a : a ≤ t₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp ht₁_S).1).1
  have h0_at₀ : WithinDist Z u (subWalk Z p a t₀ ha_le_t₀ ht₀L 0) R := by
    have hidx : (⟨a + 0, by omega⟩ : Fin (L + 1)) = ⟨a, by omega⟩ := Fin.ext (by simp)
    simpa [subWalk, hidx] using ha
  have hlast_at₀ : WithinDist Z u
      (subWalk Z p a t₀ ha_le_t₀ ht₀L (Fin.last (t₀ - a))) R := by
    have hidx : (⟨a + (t₀ - a), by omega⟩ : Fin (L + 1)) = ⟨t₀, by omega⟩ :=
      Fin.ext (by dsimp only; omega)
    change WithinDist Z u (p ⟨a + (t₀ - a), by omega⟩) R
    rw [hidx]
    exact ht₀B
  have hgap_a_t₀ := ball_gap_of_simplePath Z
    (isGraphWalk_subWalk Z hp ha_le_t₀ ht₀L)
    (injective_subWalk Z hinj ha_le_t₀ ht₀L) h0_at₀ hlast_at₀
  omega

/-- Counting edges of an injective walk along a subinterval `[i, j)` all lying outside `E_bad`. -/
private lemma card_outside_ge_subinterval {L : ℕ} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p)
    (E_bad : Finset (BipartiteEdge Z)) {I : Finset (Fin L)}
    (hout : ∀ idx ∈ I, Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx) ∉ E_bad) :
    I.card ≤ (baseWalkEdges Z p hp \ E_bad).card := by
  let f : Fin L → BipartiteEdge Z := fun idx ↦ Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx)
  have hsub : I.image f ⊆ baseWalkEdges Z p hp \ E_bad := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨idx, hidx, rfl⟩
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_image.mpr ⟨idx, Finset.mem_univ _, rfl⟩, hout idx hidx⟩
  calc I.card = (I.image f).card :=
        (Finset.card_image_of_injective I (injEdges_of_injective_walk Z hp hinj)).symm
    _ ≤ (baseWalkEdges Z p hp \ E_bad).card := Finset.card_le_card hsub

/-- If all visits of an injective walk `p` to `B(u, R)` lie in `[a, b]` with `b - a ≤ 2 * R`,
then at most `2 * R` edges of `p` lie in `ballEdges Z u R`. -/
private lemma card_inter_ballEdges_le {L R : ℕ} {u : Z.V} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p)
    (hspan : ∀ i j : Fin (L + 1), WithinDist Z u (p i) R → WithinDist Z u (p j) R →
      j.val - i.val ≤ 2 * R) :
    (baseWalkEdges Z p hp ∩ ballEdges Z u R).card ≤ 2 * R := by
  classical
  let V_in : Finset (Fin (L + 1)) := Finset.univ.filter (fun i ↦ WithinDist Z u (p i) R)
  by_cases hne : V_in.Nonempty
  · let a := (V_in.image Fin.val).min' (hne.image _)
    let b := (V_in.image Fin.val).max' (hne.image _)
    rcases Finset.mem_image.mp (Finset.min'_mem _ (hne.image Fin.val)) with ⟨ia, hia, ha_eq⟩
    rcases Finset.mem_image.mp (Finset.max'_mem _ (hne.image Fin.val)) with ⟨ib, hib, hb_eq⟩
    have hba : b - a ≤ 2 * R := by
      dsimp only [a, b]
      rw [← ha_eq, ← hb_eq]
      exact hspan ia ib (Finset.mem_filter.mp hia).2 (Finset.mem_filter.mp hib).2
    let f : Fin L → BipartiteEdge Z := fun idx ↦ Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx)
    let J : Finset (Fin L) := Finset.univ.filter (fun idx : Fin L ↦ a ≤ idx.val ∧ idx.val + 1 ≤ b)
    have hsub : baseWalkEdges Z p hp ∩ ballEdges Z u R ⊆ J.image f := by
      intro e he
      rcases Finset.mem_inter.mp he with ⟨heW, heB⟩
      rcases Finset.mem_image.mp heW with ⟨idx, _, rfl⟩
      rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp heB with ⟨h1, h2⟩
      refine Finset.mem_image.mpr ⟨idx, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩, rfl⟩
      · exact Finset.min'_le _ idx.castSucc.val
          (Finset.mem_image.mpr ⟨idx.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, rfl⟩)
      · exact Finset.le_max' _ idx.succ.val
          (Finset.mem_image.mpr ⟨idx.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h2⟩, rfl⟩)
    have hJ_card : J.card ≤ b - a := by
      have hJsub : J.image Fin.val ⊆ Finset.Ico a b := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨idx, hidx, rfl⟩
        rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
        exact Finset.mem_Ico.mpr ⟨h1, by omega⟩
      calc J.card = (J.image Fin.val).card :=
            (Finset.card_image_of_injective J Fin.val_injective).symm
        _ ≤ (Finset.Ico a b).card := Finset.card_le_card hJsub
        _ = b - a := Nat.card_Ico a b
    calc (baseWalkEdges Z p hp ∩ ballEdges Z u R).card
        ≤ (J.image f).card := Finset.card_le_card hsub
      _ ≤ J.card := Finset.card_image_le
      _ ≤ b - a := hJ_card
      _ ≤ 2 * R := hba
  · have hemp : baseWalkEdges Z p hp ∩ ballEdges Z u R = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro e he
      rcases Finset.mem_inter.mp he with ⟨heW, heB⟩
      rcases Finset.mem_image.mp heW with ⟨idx, _, rfl⟩
      rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp heB with ⟨h1, _⟩
      exact hne ⟨idx.castSucc, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩⟩
    rw [hemp, Finset.card_empty]
    exact Nat.zero_le _

/-- **Single-Ball Path Dichotomy**: for a simple path `p` in `Z` and a ball `B(u, R)` with
`6 * R < g`, either at most `2 * R` edges of `p` lie in `ballEdges Z u R`, or strictly more than
`g - 2 * R` edges of `p` lie outside `ballEdges Z u R`. -/
theorem simplePath_outside_one_ball {L R : ℕ} {u : Z.V} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p) (h6R : 6 * R < g) :
    (baseWalkEdges Z p hp ∩ ballEdges Z u R).card ≤ 2 * R ∨
      g < (baseWalkEdges Z p hp \ ballEdges Z u R).card + 2 * R := by
  by_cases hspan : ∀ i j : Fin (L + 1), WithinDist Z u (p i) R → WithinDist Z u (p j) R →
      j.val - i.val ≤ 2 * R
  · exact Or.inl (card_inter_ballEdges_le Z hp hspan)
  · right
    push Not at hspan
    rcases hspan with ⟨ia, ib, hia, hib, hfar⟩
    obtain ⟨i, j, _, hij, hjL, hgt, _, _, hno⟩ :=
      simplePath_large_gap_of_far_endpoints Z hp hinj h6R (Nat.le_of_lt_succ ib.isLt) hfar hia hib
    have hge2 : 2 ≤ j - i := by omega
    let I : Finset (Fin L) := Finset.univ.filter (fun idx : Fin L ↦ i ≤ idx.val ∧ idx.val < j)
    have hI_card : I.card = j - i := by
      have himg : I.image Fin.val = Finset.Ico i j := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico, I]
        constructor
        · rintro ⟨idx, h, rfl⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
    have hout : ∀ idx ∈ I, Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx) ∉ ballEdges Z u R := by
      intro idx hidx hmem
      rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
      rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hmem with ⟨hb1, hb2⟩
      by_cases hEq : idx.val = i
      · exact hno (idx.val + 1) (by omega) (by omega) (by
          have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
          rwa [hidx2])
      · exact hno idx.val (by omega) h2 (by
          have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
          rwa [hidx1])
    have hcard := card_outside_ge_subinterval Z hp hinj (ballEdges Z u R) hout
    rw [hI_card] at hcard
    omega

/-- Auxiliary case for two disjoint balls when the first ball has two far visits along `p`. -/
private lemma two_disjoint_balls_far_aux {L r : ℕ} {u₁ u₂ : Z.V}
    {p : Fin (L + 1) → Z.V} (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p)
    (h12r : 12 * r < g)
    (hdisj : ∀ z : Z.V, ¬ (WithinDist Z u₁ z r ∧ WithinDist Z u₂ z r))
    {ia ib : Fin (L + 1)} (hia : WithinDist Z u₁ (p ia) r) (hib : WithinDist Z u₁ (p ib) r)
    (hfar : 2 * r < ib.val - ia.val) :
    g < (baseWalkEdges Z p hp \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card + 4 * r := by
  classical
  have h6r : 6 * r < g := by omega
  obtain ⟨i, j, _, hij, hjL, hgt, hiB1, hjB1, hno1⟩ :=
    simplePath_large_gap_of_far_endpoints Z hp hinj h6r (Nat.le_of_lt_succ ib.isLt) hfar hia hib
  have hge2 : 2 ≤ j - i := by omega
  let E_bad := ballEdges Z u₁ r ∪ ballEdges Z u₂ r
  let V2 : Finset ℕ := (Finset.Ioo i j).filter
    (fun t ↦ ∃ ht : t ≤ L, WithinDist Z u₂ (p ⟨t, by omega⟩) r)
  by_cases hV2_le : V2.card ≤ 1
  · let I : Finset (Fin L) := Finset.univ.filter (fun idx : Fin L ↦ i ≤ idx.val ∧ idx.val < j)
    have hI_card : I.card = j - i := by
      have himg : I.image Fin.val = Finset.Ico i j := by
        ext x
        simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_Ico, I]
        constructor
        · rintro ⟨idx, h, rfl⟩; exact h
        · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
      rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
    have hout : ∀ idx ∈ I, Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx) ∉ E_bad := by
      intro idx hidx hmem
      rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
      rcases Finset.mem_union.mp hmem with hB1 | hB2
      · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB1 with ⟨hb1, hb2⟩
        by_cases hEq : idx.val = i
        · exact hno1 (idx.val + 1) (by omega) (by omega) (by
            have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
            rwa [hidx2])
        · exact hno1 idx.val (by omega) h2 (by
            have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
            rwa [hidx1])
      · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB2 with ⟨hb1, hb2⟩
        have hne_i : idx.val ≠ i := by
          intro hEq
          have hpi : p idx.castSucc = p ⟨i, by omega⟩ := by
            congr 1; exact Fin.ext (by simp [hEq])
          rw [hpi] at hb1
          exact hdisj _ ⟨hiB1, hb1⟩
        have hne_j : idx.val + 1 ≠ j := by
          intro hEq
          have hpj : p idx.succ = p ⟨j, by omega⟩ := by
            congr 1; exact Fin.ext (by simp [hEq])
          rw [hpj] at hb2
          exact hdisj _ ⟨hjB1, hb2⟩
        have hm1 : idx.val ∈ V2 := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, h2⟩, by omega, by
            have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
            rwa [hidx1]⟩
        have hm2 : idx.val + 1 ∈ V2 := Finset.mem_filter.mpr
          ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, by
            have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
            rwa [hidx2]⟩
        have h2le : 2 ≤ V2.card := by
          have hsub : ({idx.val, idx.val + 1} : Finset ℕ) ⊆ V2 := by
            intro x hx
            simp only [Finset.mem_insert, Finset.mem_singleton] at hx
            rcases hx with rfl | rfl <;> assumption
          have hpair : ({idx.val, idx.val + 1} : Finset ℕ).card = 2 :=
            Finset.card_pair (by omega)
          exact hpair ▸ Finset.card_le_card hsub
        omega
    have hcard := card_outside_ge_subinterval Z hp hinj E_bad hout
    dsimp only [E_bad] at hcard
    rw [hI_card] at hcard
    omega
  · have hV2_ne : V2.Nonempty := Finset.card_pos.mp (by omega)
    let p₂ := V2.min' hV2_ne
    let q₂ := V2.max' hV2_ne
    have hp₂_mem : p₂ ∈ V2 := Finset.min'_mem V2 hV2_ne
    have hq₂_mem : q₂ ∈ V2 := Finset.max'_mem V2 hV2_ne
    rcases Finset.mem_filter.mp hp₂_mem with ⟨hp₂I, hp₂L, hp₂B2⟩
    rcases Finset.mem_filter.mp hq₂_mem with ⟨hq₂I, hq₂L, hq₂B2⟩
    have hp₂_bounds : i < p₂ ∧ p₂ < j := Finset.mem_Ioo.mp hp₂I
    have hq₂_bounds : i < q₂ ∧ q₂ < j := Finset.mem_Ioo.mp hq₂I
    have hpq_le : p₂ ≤ q₂ := Finset.min'_le V2 q₂ hq₂_mem
    by_cases hmid : q₂ - p₂ ≤ 2 * r
    · let I : Finset (Fin L) := Finset.univ.filter
        (fun idx : Fin L ↦ (i ≤ idx.val ∧ idx.val < p₂) ∨ (q₂ ≤ idx.val ∧ idx.val < j))
      have hI_card : I.card = (p₂ - i) + (j - q₂) := by
        have himg : I.image Fin.val = Finset.Ico i p₂ ∪ Finset.Ico q₂ j := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_union, Finset.mem_Ico, I]
          constructor
          · rintro ⟨idx, h, rfl⟩; exact h
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
            · exact ⟨⟨x, by omega⟩, Or.inl ⟨h1, h2⟩, rfl⟩
            · exact ⟨⟨x, by omega⟩, Or.inr ⟨h1, h2⟩, rfl⟩
        have hdisj_Ico : Disjoint (Finset.Ico i p₂) (Finset.Ico q₂ j) := by
          rw [Finset.disjoint_left]
          intro x hx1 hx2
          have h1 := (Finset.mem_Ico.mp hx1).2
          have h2 := (Finset.mem_Ico.mp hx2).1
          omega
        rw [← Finset.card_image_of_injective I Fin.val_injective, himg,
          Finset.card_union_of_disjoint hdisj_Ico, Nat.card_Ico, Nat.card_Ico]
      have hout : ∀ idx ∈ I, Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx) ∉ E_bad := by
        intro idx hidx hmem
        have hrange := (Finset.mem_filter.mp hidx).2
        rcases Finset.mem_union.mp hmem with hB1 | hB2
        · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB1 with ⟨hb1, hb2⟩
          rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact hno1 (idx.val + 1) (by omega) (by omega) (by
              have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
              rwa [hidx2])
          · exact hno1 idx.val (by omega) (by omega) (by
              have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
              rwa [hidx1])
        · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB2 with ⟨hb1, hb2⟩
          rcases hrange with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · by_cases hEq : idx.val = i
            · have hpi : p idx.castSucc = p ⟨i, by omega⟩ := by
                congr 1; exact Fin.ext (by simp [hEq])
              rw [hpi] at hb1
              exact hdisj _ ⟨hiB1, hb1⟩
            · have hm : idx.val ∈ V2 := Finset.mem_filter.mpr
                ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, by
                  have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
                  rwa [hidx1]⟩
              have hle : p₂ ≤ idx.val := Finset.min'_le V2 idx.val hm
              omega
          · by_cases hEq : idx.val + 1 = j
            · have hpj : p idx.succ = p ⟨j, by omega⟩ := by
                congr 1; exact Fin.ext (by simp [hEq])
              rw [hpj] at hb2
              exact hdisj _ ⟨hjB1, hb2⟩
            · have hm : idx.val + 1 ∈ V2 := Finset.mem_filter.mpr
                ⟨Finset.mem_Ioo.mpr ⟨by omega, by omega⟩, by omega, by
                  have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
                  rwa [hidx2]⟩
              have hle : idx.val + 1 ≤ q₂ := Finset.le_max' V2 (idx.val + 1) hm
              omega
      have hcard := card_outside_ge_subinterval Z hp hinj E_bad hout
      dsimp only [E_bad] at hcard
      rw [hI_card] at hcard
      omega
    · have hfar2 : 2 * r < q₂ - p₂ := by omega
      obtain ⟨i', j', hi'_ge, hij', hj'_le, hgt', _, _, hno2⟩ :=
        simplePath_large_gap_of_far_endpoints Z hp hinj h6r hq₂L hfar2 hp₂B2 hq₂B2
      have hge2' : 2 ≤ j' - i' := by omega
      let I : Finset (Fin L) := Finset.univ.filter (fun idx : Fin L ↦ i' ≤ idx.val ∧ idx.val < j')
      have hI_card : I.card = j' - i' := by
        have himg : I.image Fin.val = Finset.Ico i' j' := by
          ext x
          simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_Ico, I]
          constructor
          · rintro ⟨idx, h, rfl⟩; exact h
          · rintro ⟨h1, h2⟩; exact ⟨⟨x, by omega⟩, ⟨h1, h2⟩, rfl⟩
        rw [← Finset.card_image_of_injective I Fin.val_injective, himg, Nat.card_Ico]
      have hout : ∀ idx ∈ I, Z.edgeOf (p idx.castSucc) (p idx.succ) (hp idx) ∉ E_bad := by
        intro idx hidx hmem
        rcases (Finset.mem_filter.mp hidx).2 with ⟨h1, h2⟩
        rcases Finset.mem_union.mp hmem with hB1 | hB2
        · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB1 with ⟨hb1, _⟩
          exact hno1 idx.val (by omega) (by omega) (by
            have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
            rwa [hidx1])
        · rcases (edgeOf_mem_ballEdges_iff Z (hp idx)).mp hB2 with ⟨hb1, hb2⟩
          by_cases hEq : idx.val = i'
          · exact hno2 (idx.val + 1) (by omega) (by omega) (by
              have hidx2 : (⟨idx.val + 1, by omega⟩ : Fin (L + 1)) = idx.succ := Fin.ext rfl
              rwa [hidx2])
          · exact hno2 idx.val (by omega) h2 (by
              have hidx1 : (⟨idx.val, by omega⟩ : Fin (L + 1)) = idx.castSucc := Fin.ext rfl
              rwa [hidx1])
      have hcard := card_outside_ge_subinterval Z hp hinj E_bad hout
      dsimp only [E_bad] at hcard
      rw [hI_card] at hcard
      omega

/-- **Two-Ball Path Dichotomy**: for any simple path `p` in `Z` and two balls `B(u₁, r), B(u₂, r)`
with `12 * r < g`, either at most `4 * r` edges of `p` lie in `ballEdges Z u₁ r ∪ ballEdges Z u₂ r`,
or strictly more than `g - 4 * r` edges of `p` lie outside that union. -/
theorem simplePath_outside_two_balls {L r : ℕ} {u₁ u₂ : Z.V} {p : Fin (L + 1) → Z.V}
    (hp : IsGraphWalk Z.adj p) (hinj : Function.Injective p) (h12r : 12 * r < g) :
    (baseWalkEdges Z p hp ∩ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card ≤ 4 * r ∨
      g < (baseWalkEdges Z p hp \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card + 4 * r := by
  by_cases hover : ∃ z : Z.V, WithinDist Z u₁ z r ∧ WithinDist Z u₂ z r
  · rcases hover with ⟨z, hz1, hz2⟩
    have hsub : ballEdges Z u₁ r ∪ ballEdges Z u₂ r ⊆ ballEdges Z z (2 * r) := by
      intro e he
      rw [mem_ballEdges_iff]
      rcases Finset.mem_union.mp he with h1 | h2
      · rcases (mem_ballEdges_iff Z u₁ r e).mp h1 with ⟨ha, hb⟩
        exact ⟨withinDist_mono Z (withinDist_trans Z (withinDist_symm Z hz1) ha) (by omega),
          withinDist_mono Z (withinDist_trans Z (withinDist_symm Z hz1) hb) (by omega)⟩
      · rcases (mem_ballEdges_iff Z u₂ r e).mp h2 with ⟨ha, hb⟩
        exact ⟨withinDist_mono Z (withinDist_trans Z (withinDist_symm Z hz2) ha) (by omega),
          withinDist_mono Z (withinDist_trans Z (withinDist_symm Z hz2) hb) (by omega)⟩
    rcases simplePath_outside_one_ball Z hp hinj (u := z) (R := 2 * r) (by omega) with h1 | h2
    · left
      calc (baseWalkEdges Z p hp ∩ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card
          ≤ (baseWalkEdges Z p hp ∩ ballEdges Z z (2 * r)).card :=
            Finset.card_le_card (Finset.inter_subset_inter_left hsub)
        _ ≤ 2 * (2 * r) := h1
        _ = 4 * r := by omega
    · right
      have hsdiff : baseWalkEdges Z p hp \ ballEdges Z z (2 * r) ⊆
          baseWalkEdges Z p hp \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r) :=
        Finset.sdiff_subset_sdiff Finset.Subset.rfl hsub
      have hcard := Finset.card_le_card hsdiff
      omega
  · push Not at hover
    by_cases hspan1 : ∀ i j : Fin (L + 1), WithinDist Z u₁ (p i) r → WithinDist Z u₁ (p j) r →
        j.val - i.val ≤ 2 * r
    · by_cases hspan2 : ∀ i j : Fin (L + 1), WithinDist Z u₂ (p i) r → WithinDist Z u₂ (p j) r →
          j.val - i.val ≤ 2 * r
      · left
        have h1 := card_inter_ballEdges_le Z hp hspan1
        have h2 := card_inter_ballEdges_le Z hp hspan2
        rw [Finset.inter_union_distrib_left]
        exact (Finset.card_union_le _ _).trans (by omega)
      · right
        push Not at hspan2
        rcases hspan2 with ⟨ia, ib, hia, hib, hfar⟩
        have hdisj2 : ∀ z : Z.V, ¬ (WithinDist Z u₂ z r ∧ WithinDist Z u₁ z r) :=
          fun z ⟨h2, h1⟩ ↦ hover z h1 h2
        have h := two_disjoint_balls_far_aux Z hp hinj h12r hdisj2 hia hib hfar
        rwa [Finset.union_comm] at h
    · right
      push Not at hspan1
      rcases hspan1 with ⟨ia, ib, hia, hib, hfar⟩
      have hdisj1 : ∀ z : Z.V, ¬ (WithinDist Z u₁ z r ∧ WithinDist Z u₂ z r) :=
        fun z ⟨h1, h2⟩ ↦ hover z h1 h2
      exact two_disjoint_balls_far_aux Z hp hinj h12r hdisj1 hia hib hfar

/-- The finset of base edges (`BipartiteEdge Z`) separating two vertices `a, b : CoverVert Z`. -/
def sepCuts (a b : CoverVert Z) : Finset (BipartiteEdge Z) :=
  Finset.univ.filter (fun e : BipartiteEdge Z ↦ a.val.2 e ≠ b.val.2 e)

/-- Membership criterion for `sepCuts`. -/
@[simp] theorem mem_sepCuts_iff (a b : CoverVert Z) (e : BipartiteEdge Z) :
    e ∈ sepCuts Z a b ↔ a.val.2 e ≠ b.val.2 e := by
  simp [sepCuts]

/-- Any edge subset `S` with `< g - 4 * r` edges outside `ballEdges Z u₁ r ∪ ballEdges Z u₂ r`
(where `12 * r < g`) contains no simple cycle of length `≥ 3` in `Z`. -/
theorem acyclic_of_card_sdiff_two_balls_lt {r : ℕ} {u₁ u₂ : Z.V}
    (S : Finset (BipartiteEdge Z)) (h12r : 12 * r < g)
    (hlt : (S \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card + 4 * r < g) :
    ∀ (k : ℕ) (_hk3 : 3 ≤ k) (c : Fin k → Z.V), Function.Injective c →
      (∀ i : Fin k, subAdj Z S (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) → False := by
  intro k hk3 c hcinj hcadj
  have hg_lt : g < k := by
    by_contra hkle; push Not at hkle
    exact Z.girth k c hk3 hkle hcinj (fun i ↦ (hcadj i).1)
  let L := k - 1
  have hL_eq : L + 1 = k := by omega
  let p : Fin (L + 1) → Z.V := fun i ↦ c ⟨i.val, by omega⟩
  have hp : IsGraphWalk Z.adj p := by
    intro i
    have hstep := hcadj ⟨i.val, by omega⟩
    have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext hmod
    simpa [p, hnext] using hstep.1
  have hpinj : Function.Injective p := by
    intro i j hij
    have hfin := congrArg Fin.val (hcinj hij)
    exact Fin.ext hfin
  have hW_sub : baseWalkEdges Z p hp ⊆ S := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    have hstep := hcadj ⟨i.val, by omega⟩
    have hmod : (i.val + 1) % k = i.val + 1 := Nat.mod_eq_of_lt (by omega)
    have hnext : (⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩ : Fin k) = ⟨i.val + 1, by omega⟩ :=
      Fin.ext hmod
    have hadj_c : Z.adj (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) := by
      simpa [hnext] using hstep.1
    have hmem : Z.edgeOf (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) hadj_c ∈ S := by
      simpa [hnext] using hstep.2
    have heq : Z.edgeOf (p i.castSucc) (p i.succ) (hp i) =
        Z.edgeOf (c ⟨i.val, by omega⟩) (c ⟨i.val + 1, by omega⟩) hadj_c := by
      rw [Z.edgeOf_eq_iff]
      exact Or.inl ⟨rfl, rfl⟩
    rwa [heq]
  have hW_card : (baseWalkEdges Z p hp).card = L := card_baseWalkEdges_of_injective Z hp hpinj
  have hsdiff_le : (baseWalkEdges Z p hp \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card ≤
      (S \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card :=
    Finset.card_le_card (Finset.sdiff_subset_sdiff hW_sub Finset.Subset.rfl)
  rcases simplePath_outside_two_balls Z (u₁ := u₁) (u₂ := u₂) hp hpinj h12r with h1 | h2
  · have hsplit := Finset.card_sdiff_add_card_inter (baseWalkEdges Z p hp)
      (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)
    omega
  · omega

/-- **Cover Separation Outside Two Balls**: if every walk in `CoverVert Z` from `a` to `b` has
length `≥ L`, and `u₁, u₂ : Z.V`, `r : ℕ` satisfy `12 * r < g`, then the set
`E_out = sepCuts Z a b \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)` satisfies either
`g ≤ E_out.card + 4 * r` or `L ≤ E_out.card + 4 * r`. -/
theorem cover_sep_outside_two_balls {L r : ℕ} {a b : CoverVert Z} {u₁ u₂ : Z.V}
    (h12r : 12 * r < g)
    (hdist : ∀ (n : ℕ) (q : Fin (n + 1) → CoverVert Z),
      IsGraphWalk (coverAdj Z) q → q 0 = a → q (Fin.last n) = b → L ≤ n) :
    g ≤ (sepCuts Z a b \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card + 4 * r ∨
      L ≤ (sepCuts Z a b \ (ballEdges Z u₁ r ∪ ballEdges Z u₂ r)).card + 4 * r := by
  let S := sepCuts Z a b
  let B := ballEdges Z u₁ r ∪ ballEdges Z u₂ r
  by_cases hge : g ≤ (S \ B).card + 4 * r
  · exact Or.inl hge
  · right
    have hlt : (S \ B).card + 4 * r < g := by omega
    have hacyc := acyclic_of_card_sdiff_two_balls_lt Z S h12r hlt
    obtain ⟨q, hq, hq0, hqL⟩ := cover_forest_sep Z S.card a b rfl hacyc
    have hL_le_S : L ≤ S.card := hdist S.card q hq hq0 hqL
    let p : Fin (S.card + 1) → Z.V := fun i ↦ (q i).val.1
    have hp : IsGraphWalk Z.adj p := fun i ↦ (hq i).1
    have hpar := ambientWalk_parity Z (fun i ↦ (q i).val) hq
    rw [hq0, hqL] at hpar
    have hS_par : ∀ e : BipartiteEdge Z, e ∈ S ↔ walkParity Z p hp e = true := by
      intro e
      simp only [S, mem_sepCuts_iff]
      have he := congrFun hpar e
      change b.val.2 e = xor (a.val.2 e) (walkParity Z p hp e) at he
      cases ha : a.val.2 e <;> cases hb : b.val.2 e <;> cases hw : walkParity Z p hp e <;>
        rw [ha, hb, hw] at he <;> simp at he ⊢
    have hS_sub_W : S ⊆ baseWalkEdges Z p hp := fun e he ↦
      mem_baseWalkEdges_of_walkParity_true Z p hp e ((hS_par e).mp he)
    have hW_card_le : (baseWalkEdges Z p hp).card ≤ S.card := by
      unfold baseWalkEdges
      exact Finset.card_image_le.trans (by simp)
    have hW_eq_S : baseWalkEdges Z p hp = S :=
      (Finset.eq_of_subset_of_card_le hS_sub_W hW_card_le).symm
    let f : Fin S.card → BipartiteEdge Z := fun i ↦ Z.edgeOf (p i.castSucc) (p i.succ) (hp i)
    have hfinj : Function.Injective f := by
      have hcard_eq : (Finset.univ.image f).card = (Finset.univ : Finset (Fin S.card)).card := by
        change (baseWalkEdges Z p hp).card = _
        rw [hW_eq_S, Finset.card_univ, Fintype.card_fin]
      exact fun i j hij ↦
        (Finset.card_image_iff.mp hcard_eq) (Finset.mem_univ i) (Finset.mem_univ j) hij
    have hpinj : Function.Injective p := by
      by_contra hnot
      unfold Function.Injective at hnot
      push Not at hnot
      rcases hnot with ⟨i, j, hpij, hij_ne⟩
      wlog hlt_ij : i.val < j.val generalizing i j
      · exact this j i hpij.symm hij_ne.symm (by omega)
      have hjL : j.val ≤ S.card := Nat.le_of_lt_succ j.isLt
      let ps := subWalk Z p i.val j.val (le_of_lt hlt_ij) hjL
      have hps : IsGraphWalk Z.adj ps := isGraphWalk_subWalk Z hp (le_of_lt hlt_ij) hjL
      have hfs_inj : Function.Injective
          (fun t : Fin (j.val - i.val) ↦ Z.edgeOf (ps t.castSucc) (ps t.succ) (hps t)) := by
        intro t₁ t₂ ht
        have hlt1 : i.val + t₁.val < S.card := by omega
        have hlt2 : i.val + t₂.val < S.card := by omega
        have hEq : f ⟨i.val + t₁.val, hlt1⟩ = f ⟨i.val + t₂.val, hlt2⟩ := by
          rw [Z.edgeOf_eq_iff] at ht ⊢
          have ha1 : p (⟨i.val + t₁.val, hlt1⟩ : Fin S.card).castSucc = ps t₁.castSucc := rfl
          have hb1 : p (⟨i.val + t₁.val, hlt1⟩ : Fin S.card).succ = ps t₁.succ := rfl
          have ha2 : p (⟨i.val + t₂.val, hlt2⟩ : Fin S.card).castSucc = ps t₂.castSucc := rfl
          have hb2 : p (⟨i.val + t₂.val, hlt2⟩ : Fin S.card).succ = ps t₂.succ := rfl
          rwa [ha1, hb1, ha2, hb2]
        have hfin := congrArg Fin.val (hfinj hEq)
        exact Fin.ext (by simp at hfin; omega)
      let Ss := Finset.univ.filter (fun e ↦ walkParity Z ps hps e = true)
      have hSs_eq : Ss = baseWalkEdges Z ps hps := by
        ext e
        simp only [Ss, Finset.mem_filter, Finset.mem_univ, true_and]
        exact walkParity_eq_true_iff_of_injEdges Z ps hps hfs_inj e
      have hWps_sub : baseWalkEdges Z ps hps ⊆ baseWalkEdges Z p hp := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨t, _, rfl⟩
        have hltt : i.val + t.val < S.card := by omega
        refine Finset.mem_image.mpr ⟨⟨i.val + t.val, hltt⟩, Finset.mem_univ _, ?_⟩
        rw [Z.edgeOf_eq_iff]
        exact Or.inl ⟨rfl, rfl⟩
      have hSs_sub : Ss ⊆ S := by
        rw [hSs_eq]
        exact hWps_sub.trans (le_of_eq hW_eq_S)
      have hSs_ne : Ss.Nonempty := by
        rw [hSs_eq]
        refine ⟨Z.edgeOf (ps (⟨0, by omega⟩ : Fin (j.val - i.val)).castSucc)
          (ps (⟨0, by omega⟩ : Fin (j.val - i.val)).succ) (hps ⟨0, by omega⟩), ?_⟩
        exact Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩
      have hSs_deg : ∀ v : Z.V, (∃ x, subAdj Z Ss v x) →
          2 ≤ (Finset.univ.filter (fun x ↦ subAdj Z Ss v x)).card := by
        intro v ⟨x, hvx⟩
        have hpos : 0 < (Finset.univ.filter (fun y ↦ subAdj Z Ss v y)).card :=
          Finset.card_pos.mpr ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvx⟩⟩
        have hmod := walkParity_deg_mod_two Z ps hps v
        change (Finset.univ.filter (fun y ↦ subAdj Z Ss v y)).card % 2 = _ at hmod
        have hclosed : ps 0 = ps (Fin.last (j.val - i.val)) := by
          have h0 : ps 0 = p i := rfl
          have h1 : ps (Fin.last (j.val - i.val)) = p j := by
            dsimp only [ps, subWalk]; congr 1; exact Fin.ext (by simp [Fin.last]; omega)
          rw [h0, h1, hpij]
        simp only [hclosed, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hmod
        omega
      obtain ⟨k, cyc, hk3, _, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z Ss hSs_ne hSs_deg
      exact hacyc k hk3 cyc hkinj fun idx ↦ ⟨(hkadj idx).1, hSs_sub (hkadj idx).2⟩
    rcases simplePath_outside_two_balls Z (u₁ := u₁) (u₂ := u₂) hp hpinj h12r with h1 | h2
    · rw [hW_eq_S] at h1
      have hsplit := Finset.card_sdiff_add_card_inter S B
      dsimp only [S, B] at h1 hsplit hL_le_S
      omega
    · rw [hW_eq_S] at h2
      dsimp only [S, B] at h2 hlt
      omega

end CoverSeparation

end Group
