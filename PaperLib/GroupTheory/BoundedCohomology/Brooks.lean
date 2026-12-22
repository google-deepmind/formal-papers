module

public import PaperLib.GroupTheory.BoundedCohomology.Quasimorphism
public import Mathlib.GroupTheory.FreeGroup.Reduce

/-!
# Brooks Subword-Counting Quasimorphisms on Free Groups

Overlapping signed subword counts, Brooks counting quasimorphisms on arbitrary free groups, bounded
defect estimates via longest-common-prefix free cancellation, and explicit homogenized and extremal
four-corner Brooks quasimorphisms on non-abelian free groups.

## Main declarations

- `FreeGroup.subwordCount`, `FreeGroup.brooksQuasimorphism`,
  `FreeGroup.isQuasimorphismWith_brooksQuasimorphism`,
  `FreeGroup.quasimorphismDefect_brooksQuasimorphism_le`.
- `FreeGroup.brooksPair`, `FreeGroup.quasimorphismDefect_brooksPair`,
  `FreeGroup.homogenize_brooksPair_mul`, `FreeGroup.homogenize_brooksPair_commutator`,
  `FreeGroup.not_forall_map_mul_homogenize_brooksPair`.
- `FreeGroup.brooksCyclic`, `FreeGroup.quasimorphismDefect_brooksCyclic`,
  `FreeGroup.homogenize_brooksCyclic_commutator`,
  `FreeGroup.quasimorphismDefect_homogenize_brooksCyclic`.

## References

* Petr Kiyashko, *Bases for counting functions on free monoids and groups*, arXiv:2306.15520
  (2023) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Filter Function Set
open scoped Topology commutatorElement

namespace FreeGroup

section BrooksCounting

variable {α : Type*}

/-- Contiguous overlapping subword count `C_w(u)` of a signed word `w` in `u`, counting suffixes of
`u` of which `w` is a prefix (for `w ≠ []`, bijective with decompositions `u = p ++ w ++ s`). -/
noncomputable def subwordCount (w u : List (α × Bool)) : ℕ := by
  classical exact ((u.tails).filter (w <+: ·)).length

/-- Definitional unfolding of `subwordCount`. -/
theorem subwordCount_def (w u : List (α × Bool)) :
    subwordCount w u = by classical exact ((u.tails).filter (w <+: ·)).length := rfl

private lemma subwordCount_eq_countP [DecidableEq α] (w u : List (α × Bool)) :
    subwordCount w u = u.tails.countP (fun s ↦ decide (w <+: s)) := by
  rw [subwordCount, List.countP_eq_length_filter]
  congr 2; ext s; exact Bool.eq_iff_iff.mpr (by simp)

private lemma subwordCount_cons [DecidableEq α] (w : List (α × Bool)) (a : α × Bool)
    (l : List (α × Bool)) :
    subwordCount w (a :: l) = (if w <+: a :: l then 1 else 0) + subwordCount w l := by
  simp only [subwordCount_eq_countP, List.tails_cons, List.countP_cons, decide_eq_true_eq]; omega

private lemma subwordCount_eq_card_filter [DecidableEq α] (w u : List (α × Bool)) :
    subwordCount w u = ((Finset.range (u.length + 1)).filter fun i ↦ w <+: u.drop i).card := by
  induction u with
  | nil => rw [subwordCount_eq_countP]; by_cases hw : w = [] <;> simp [hw]
  | cons a l ih =>
    rw [subwordCount_cons, ih, List.length_cons]
    have hbij : ((Finset.range (l.length + 2)).filter fun i ↦ w <+: (a :: l).drop i) =
        (if w <+: a :: l then {0} else ∅) ∪
          (((Finset.range (l.length + 1)).filter fun i ↦ w <+: l.drop i).map
            ⟨Nat.succ, Nat.succ_injective⟩) := by
      ext i; cases i with
      | zero => split_ifs <;> simp [*]
      | succ _ => split_ifs <;> simp
    rw [hbij, Finset.card_union_of_disjoint, Finset.card_map]
    · split_ifs <;> simp
    · rw [Finset.disjoint_left]; intro i hi1 hi2; split_ifs at hi1 <;> simp at hi1 hi2; omega

/-- A nonempty signed word `w` has `0` contiguous occurrences in the empty word `[]`. -/
theorem subwordCount_nil_right {w : List (α × Bool)} (hw : w ≠ []) : subwordCount w [] = 0 := by
  classical simp [subwordCount_eq_countP, hw]

private lemma subwordCount_le_invRev (w u : List (α × Bool)) :
    subwordCount w u ≤ subwordCount (invRev w) (invRev u) := by
  classical rw [subwordCount_eq_card_filter, subwordCount_eq_card_filter]
  refine Finset.card_le_card_of_injOn (fun j ↦ u.length - w.length - j) (fun j hj ↦ ?_)
    (fun j₁ hj₁ j₂ hj₂ heq ↦ ?_)
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj; obtain ⟨_, s, hs⟩ := hj
    have hlen_s : s.length = u.length - w.length - j := by
      have := congrArg List.length hs; simp only [List.length_drop, List.length_append] at this
      omega
    have hu_split : invRev u = invRev s ++ (invRev w ++ invRev (u.take j)) := by
      have hsplit : u = u.take j ++ (w ++ s) :=
        (List.take_append_drop j u).symm.trans (by rw [← hs])
      simpa [invRev_append, List.append_assoc] using congrArg invRev hsplit
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range, invRev_length]
    exact ⟨by omega, invRev (u.take j),
      by rw [← hlen_s, ← invRev_length (L₁ := s), hu_split, List.drop_left]⟩
  · simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hj₁ hj₂; dsimp only at heq
    have h1 := hj₁.2.length_le; have h2 := hj₂.2.length_le
    simp only [List.length_drop] at h1 h2; omega

/-- Formal word inversion preserves contiguous subword counts:
`subwordCount (invRev w) (invRev u) = subwordCount w u`. -/
@[simp] theorem subwordCount_invRev (w u : List (α × Bool)) :
    subwordCount (invRev w) (invRev u) = subwordCount w u :=
  le_antisymm (by simpa only [invRev_invRev] using subwordCount_le_invRev (invRev w) (invRev u))
    (subwordCount_le_invRev w u)

/-- Concatenation bounds for `subwordCount`: for `w ≠ []`, `subwordCount w (p ++ q)` exceeds
`subwordCount w p + subwordCount w q` by at least `0` and at most `w.length - 1`. -/
theorem subwordCount_append_bounds {w : List (α × Bool)} (hw : w ≠ []) (p q : List (α × Bool)) :
    subwordCount w p + subwordCount w q ≤ subwordCount w (p ++ q) ∧
      subwordCount w (p ++ q) ≤ subwordCount w p + subwordCount w q + (w.length - 1) := by
  classical
  suffices h : subwordCount w p + subwordCount w q ≤ subwordCount w (p ++ q) ∧
      subwordCount w (p ++ q) ≤
        subwordCount w p + subwordCount w q + min p.length (w.length - 1) from
    ⟨h.1, h.2.trans (Nat.add_le_add_left (Nat.min_le_right _ _) _)⟩
  induction p with
  | nil => simp [subwordCount_nil_right hw]
  | cons a p ih =>
    rw [List.cons_append, subwordCount_cons, subwordCount_cons, List.length_cons]
    by_cases hp : w.length ≤ (a :: p).length
    · have hiff : (w <+: a :: (p ++ q)) ↔ (w <+: a :: p) := by
        simpa only [List.cons_append] using List.isPrefix_append_of_length hp
      rw [if_ctx_congr hiff (fun _ ↦ rfl) (fun _ ↦ rfl)]
      simp only [List.length_cons] at hp; omega
    · have hnot : ¬(w <+: a :: p) := fun h ↦ hp h.length_le
      rw [ite_eq_right_iff.mpr fun h ↦ (hnot h).elim]
      have hw1 : 1 ≤ w.length := List.length_pos_iff.mpr hw
      simp only [List.length_cons] at hp; split_ifs <;> omega

/-- The Brooks counting function `H_w : FreeGroup α → ℝ` defined on reduced representatives by
`C_w(red(g)) - C_{w⁻¹}(red(g))`. -/
noncomputable def brooksQuasimorphism (w : List (α × Bool)) (g : FreeGroup α) : ℝ := by
  classical exact (subwordCount w g.toWord : ℝ) - (subwordCount (invRev w) g.toWord : ℝ)

/-- Definitional unfolding of `brooksQuasimorphism`. -/
theorem brooksQuasimorphism_def (w : List (α × Bool)) (g : FreeGroup α) :
    brooksQuasimorphism w g =
      by classical exact (subwordCount w g.toWord : ℝ) - (subwordCount (invRev w) g.toWord : ℝ) :=
  rfl

private lemma brooksWordDiff_eq [DecidableEq α] (w : List (α × Bool)) (g : FreeGroup α) :
    brooksQuasimorphism w g =
      (subwordCount w g.toWord : ℝ) - (subwordCount (invRev w) g.toWord : ℝ) := by
  rw [brooksQuasimorphism]; congr!

/-- For any nonempty word `w`, `brooksQuasimorphism w 1 = 0`. -/
@[simp] theorem brooksQuasimorphism_one {w : List (α × Bool)} (hw : w ≠ []) :
    brooksQuasimorphism w (1 : FreeGroup α) = 0 := by
  classical
  have hinv : invRev w ≠ [] := fun h ↦ hw (by simpa using congrArg invRev h)
  rw [brooksWordDiff_eq, toWord_one, subwordCount_nil_right hw, subwordCount_nil_right hinv,
    sub_self]

/-- Antisymmetry of Brooks functions under inversion: `H_w(g⁻¹) = -H_w(g)`. -/
@[simp] theorem brooksQuasimorphism_inv (w : List (α × Bool)) (g : FreeGroup α) :
    brooksQuasimorphism w g⁻¹ = -brooksQuasimorphism w g := by
  classical
  rw [brooksWordDiff_eq, brooksWordDiff_eq, toWord_inv]
  have h1 : subwordCount w (invRev g.toWord) = subwordCount (invRev w) g.toWord := by
    conv_lhs => rw [← invRev_invRev (L₁ := w), subwordCount_invRev]
  rw [h1, subwordCount_invRev]; ring

private lemma exists_reduced_decomp_words {u v : List (α × Bool)}
    (hu : IsReduced u) (hv : IsReduced v) :
    ∃ x y t : List (α × Bool), u = x ++ t ∧ v = invRev t ++ y ∧ IsReduced (x ++ y) := by
  classical
  induction u using List.reverseRecOn generalizing v with
  | nil => exact ⟨[], v, [], rfl, rfl, hv⟩
  | append_singleton x a ih =>
    cases v with
    | nil => exact ⟨x ++ [a], [], [], by simp, rfl, by simpa using hu⟩
    | cons b y =>
      by_cases hcancel : b = (a.1, !a.2)
      · subst hcancel
        obtain ⟨x', y', t', hx', hy', hxy'⟩ :=
          ih (v := y) (hu.infix ⟨[], [a], rfl⟩) (hv.infix ⟨[(a.1, !a.2)], [], by simp⟩)
        exact ⟨x', y', t' ++ [a], by simp [hx'], by simp [invRev, hy'], hxy'⟩
      · refine ⟨x ++ [a], b :: y, [], by simp, rfl, List.isChain_append.mpr ⟨hu, hv, ?_⟩⟩
        intro c hc d hd heq
        simp only [List.getLast?_append_of_ne_nil _ (List.cons_ne_nil a []),
          List.getLast?_singleton, List.head?_cons, Option.mem_def, Option.some.injEq] at hc hd
        subst hc hd; obtain ⟨a₁, a₂⟩ := a; obtain ⟨b₁, b₂⟩ := b
        dsimp only at heq ⊢; subst heq; cases a₂ <;> cases b₂ <;> simp_all

private lemma exists_reduced_mul_decomp [DecidableEq α] (g h : FreeGroup α) :
    ∃ x y t : List (α × Bool),
      g.toWord = x ++ t ∧ h.toWord = invRev t ++ y ∧ (g * h).toWord = x ++ y ∧
      IsReduced (x ++ t) ∧ IsReduced (invRev t ++ y) ∧ IsReduced (x ++ y) := by
  obtain ⟨x, y, t, hg, hh, hxy⟩ :=
    exists_reduced_decomp_words (isReduced_toWord (x := g)) (isReduced_toWord (x := h))
  have hmk : g * h = mk (x ++ y) := by
    calc g * h = mk g.toWord * mk h.toWord := by rw [mk_toWord, mk_toWord]
      _ = mk x * mk t * ((mk t)⁻¹ * mk y) := by simp [hg, hh, ← mul_mk, ← inv_mk]
      _ = mk (x ++ y) := by rw [← mul_mk]; group
  exact ⟨x, y, t, hg, hh, by rw [hmk, toWord_mk, hxy.reduce_eq],
    hg ▸ isReduced_toWord, hh ▸ isReduced_toWord, hxy⟩

private noncomputable def signedSubwordCount (w u : List (α × Bool)) : ℝ :=
  (subwordCount w u : ℝ) - (subwordCount (invRev w) u : ℝ)

private lemma signedSubwordCount_invRev (w u : List (α × Bool)) :
    signedSubwordCount w (invRev u) = -signedSubwordCount w u := by
  dsimp only [signedSubwordCount]
  have h1 : subwordCount w (invRev u) = subwordCount (invRev w) u := by
    conv_lhs => rw [← invRev_invRev (L₁ := w), subwordCount_invRev]
  rw [h1, subwordCount_invRev]; ring

private lemma abs_signedSubwordCount_append_sub_le {w : List (α × Bool)} (hw : w ≠ [])
    (p q : List (α × Bool)) :
    |signedSubwordCount w (p ++ q) - signedSubwordCount w p - signedSubwordCount w q| ≤
      (w.length - 1 : ℕ) := by
  have hinv : invRev w ≠ [] := fun h ↦ hw (by simpa using congrArg invRev h)
  obtain ⟨hl1, hu1⟩ := subwordCount_append_bounds hw p q
  obtain ⟨hl2, hu2⟩ := subwordCount_append_bounds hinv p q; rw [invRev_length] at hu2
  dsimp only [signedSubwordCount]; rw [abs_le]
  have hrl1 : (subwordCount w p : ℝ) + subwordCount w q ≤ subwordCount w (p ++ q) := by
    exact_mod_cast hl1
  have hru1 : (subwordCount w (p ++ q) : ℝ) ≤
      subwordCount w p + subwordCount w q + (w.length - 1 : ℕ) := by exact_mod_cast hu1
  have hrl2 : (subwordCount (invRev w) p : ℝ) + subwordCount (invRev w) q ≤
      subwordCount (invRev w) (p ++ q) := by exact_mod_cast hl2
  have hru2 : (subwordCount (invRev w) (p ++ q) : ℝ) ≤
      subwordCount (invRev w) p + subwordCount (invRev w) q + (w.length - 1 : ℕ) := by
    exact_mod_cast hu2
  constructor <;> linarith

/-- Brooks's theorem: for every nonempty word `w`, `brooksQuasimorphism w` is a
`(3 * (w.length - 1))`-quasimorphism on `FreeGroup α`. -/
theorem isQuasimorphismWith_brooksQuasimorphism {w : List (α × Bool)} (hw : w ≠ []) :
    Group.IsQuasimorphismWith (3 * (w.length - 1 : ℕ)) (brooksQuasimorphism w) := by
  classical
  refine ⟨by positivity, fun g h ↦ ?_⟩
  obtain ⟨x, y, t, hg_eq, hh_eq, hgh_eq, -, -, -⟩ := exists_reduced_mul_decomp g h
  rw [brooksWordDiff_eq, brooksWordDiff_eq, brooksWordDiff_eq, hg_eq, hh_eq, hgh_eq]
  change |signedSubwordCount w (x ++ y) - signedSubwordCount w (x ++ t) -
      signedSubwordCount w (invRev t ++ y)| ≤ 3 * (w.length - 1 : ℕ)
  have hinv_t := signedSubwordCount_invRev w t
  have heq : signedSubwordCount w (x ++ y) - signedSubwordCount w (x ++ t) -
      signedSubwordCount w (invRev t ++ y) =
      (signedSubwordCount w (x ++ y) - signedSubwordCount w x - signedSubwordCount w y) -
        (signedSubwordCount w (x ++ t) - signedSubwordCount w x - signedSubwordCount w t) -
        (signedSubwordCount w (invRev t ++ y) - signedSubwordCount w (invRev t) -
          signedSubwordCount w y) := by linarith
  rw [heq]
  linarith [abs_signedSubwordCount_append_sub_le hw x y,
    abs_signedSubwordCount_append_sub_le hw x t,
    abs_signedSubwordCount_append_sub_le hw (invRev t) y,
    abs_sub ((signedSubwordCount w (x ++ y) - signedSubwordCount w x - signedSubwordCount w y) -
      (signedSubwordCount w (x ++ t) - signedSubwordCount w x - signedSubwordCount w t))
      (signedSubwordCount w (invRev t ++ y) - signedSubwordCount w (invRev t) -
        signedSubwordCount w y),
    abs_sub (signedSubwordCount w (x ++ y) - signedSubwordCount w x - signedSubwordCount w y)
      (signedSubwordCount w (x ++ t) - signedSubwordCount w x - signedSubwordCount w t)]

/-- Every nonempty signed word `w` defines a quasimorphism `brooksQuasimorphism w` on
`FreeGroup α`. -/
theorem isQuasimorphism_brooksQuasimorphism {w : List (α × Bool)} (hw : w ≠ []) :
    Group.IsQuasimorphism (brooksQuasimorphism w) :=
  (isQuasimorphismWith_brooksQuasimorphism hw).isQuasimorphism

/-- For every nonempty word `w`, `quasimorphismDefect (brooksQuasimorphism w) ≤
3 * (w.length - 1)`. -/
theorem quasimorphismDefect_brooksQuasimorphism_le {w : List (α × Bool)} (hw : w ≠ []) :
    Group.quasimorphismDefect (brooksQuasimorphism w) ≤ 3 * (w.length - 1 : ℕ) :=
  ((isQuasimorphism_brooksQuasimorphism hw).quasimorphismDefect_le_iff (by positivity)).mpr
    (isQuasimorphismWith_brooksQuasimorphism hw)

end BrooksCounting

section RankTwoExtremal

variable {α : Type*}

/-- The two-letter Brooks counting quasimorphism `H_{a b}` on `FreeGroup α`. -/
noncomputable def brooksPair (a b : α) : FreeGroup α → ℝ :=
  brooksQuasimorphism [(a, true), (b, true)]

/-- Definitional unfolding of `brooksPair`. -/
theorem brooksPair_def (a b : α) : brooksPair a b = brooksQuasimorphism [(a, true), (b, true)] :=
  rfl

/-- The four-corner cyclic Brooks quasimorphism `H_{a, b}^{cyc}` on `FreeGroup α`. -/
noncomputable def brooksCyclic (a b : α) : FreeGroup α → ℝ :=
  brooksQuasimorphism [(a, true), (b, true)] + brooksQuasimorphism [(b, true), (a, false)] +
    brooksQuasimorphism [(a, false), (b, false)] + brooksQuasimorphism [(b, false), (a, true)]

/-- Definitional unfolding of `brooksCyclic`. -/
theorem brooksCyclic_def (a b : α) :
    brooksCyclic a b =
      brooksQuasimorphism [(a, true), (b, true)] + brooksQuasimorphism [(b, true), (a, false)] +
        brooksQuasimorphism [(a, false), (b, false)] +
        brooksQuasimorphism [(b, false), (a, true)] := rfl

/-- `brooksPair a b` is a quasimorphism on `FreeGroup α`. -/
theorem isQuasimorphism_brooksPair (a b : α) : Group.IsQuasimorphism (brooksPair a b) :=
  isQuasimorphism_brooksQuasimorphism (by simp)

/-- `brooksCyclic a b` is a quasimorphism on `FreeGroup α`. -/
theorem isQuasimorphism_brooksCyclic (a b : α) : Group.IsQuasimorphism (brooksCyclic a b) :=
  (((isQuasimorphism_brooksQuasimorphism (by simp)).add
    (isQuasimorphism_brooksQuasimorphism (by simp))).add
    (isQuasimorphism_brooksQuasimorphism (by simp))).add
    (isQuasimorphism_brooksQuasimorphism (by simp))

private lemma subwordCount_append_pair [DecidableEq α] (x y : α × Bool) (p q : List (α × Bool)) :
    subwordCount [x, y] (p ++ q) = subwordCount [x, y] p + subwordCount [x, y] q +
        if p.getLast? = some x ∧ q.head? = some y then 1 else 0 := by
  induction p with
  | nil => simp [subwordCount_nil_right]
  | cons a p ih =>
    rw [List.cons_append, subwordCount_cons, subwordCount_cons, ih]
    cases p with
    | nil =>
      cases q with
      | nil => simp [subwordCount_nil_right]
      | cons b q =>
        simp only [List.nil_append, subwordCount_nil_right (List.cons_ne_nil x [y]),
          List.cons_prefix_cons, List.nil_prefix, and_true, List.getLast?_singleton,
          List.head?_cons, Option.some.injEq, List.getLast?_nil, reduceCtorEq, false_and,
          ↓reduceIte, add_zero]
        by_cases h1 : x = a
        · by_cases h2 : y = b <;> simp [h1, h2, eq_comm, add_comm]
        · simp [h1, eq_comm]
    | cons b p' =>
      simp only [List.cons_append, List.cons_prefix_cons, List.nil_prefix, and_true,
        List.getLast?_cons_cons]; omega

private def twoRedJoin (u v : Option (Option Bool × Bool)) : Bool :=
  match u, v with
  | some (some i, s), some (some j, t) => !(i == j && s == !t)
  | _, _ => true

private def twoDeltaPair (u v : Option (Option Bool × Bool)) : ℤ :=
  (if u = some (some false, true) ∧ v = some (some true, true) then 1 else 0) -
  (if u = some (some true, false) ∧ v = some (some false, false) then 1 else 0)

private def twoDeltaCyc (u v : Option (Option Bool × Bool)) : ℤ :=
  twoDeltaPair u v +
  ((if u = some (some true, true) ∧ v = some (some false, false) then 1 else 0) -
   (if u = some (some false, true) ∧ v = some (some true, false) then 1 else 0)) +
  ((if u = some (some false, false) ∧ v = some (some true, false) then 1 else 0) -
   (if u = some (some true, true) ∧ v = some (some false, true) then 1 else 0)) +
  ((if u = some (some true, false) ∧ v = some (some false, true) then 1 else 0) -
   (if u = some (some false, false) ∧ v = some (some true, true) then 1 else 0))

private lemma two_pair_junction_le :
    ∀ u v : Option (Option Bool × Bool), twoRedJoin u v = true → |twoDeltaPair u v| ≤ 1 := by
  decide

private lemma two_pair_triple_le :
    ∀ (u v : Option (Option Bool × Bool)) (t1 : Option Bool × Bool),
      twoRedJoin u (some t1) = true → twoRedJoin (some (t1.1, !t1.2)) v = true →
      twoRedJoin u v = true →
      |twoDeltaPair u v - twoDeltaPair u (some t1) -
        twoDeltaPair (some (t1.1, !t1.2)) v| ≤ 1 := by
  rintro (_ | ⟨_ | (_ | _), _ | _⟩) <;> decide

private lemma two_cyc_junction_le :
    ∀ u v : Option (Option Bool × Bool), twoRedJoin u v = true → |twoDeltaCyc u v| ≤ 2 := by
  decide

private lemma two_cyc_triple_le :
    ∀ (u v : Option (Option Bool × Bool)) (t1 : Option Bool × Bool),
      twoRedJoin u (some t1) = true → twoRedJoin (some (t1.1, !t1.2)) v = true →
      twoRedJoin u v = true →
      |twoDeltaCyc u v - twoDeltaCyc u (some t1) -
        twoDeltaCyc (some (t1.1, !t1.2)) v| ≤ 2 := by
  rintro (_ | ⟨_ | (_ | _), _ | _⟩) <;> decide

private def encodeTwoGen [DecidableEq α] (a b : α) : α × Bool → Option Bool × Bool
  | (c, s) => (if c = a then some false else if c = b then some true else none, s)

private lemma encodeTwoGen_some_iff [DecidableEq α] {a b : α} (hab : a ≠ b)
    (u : Option (α × Bool)) (s : Bool) :
    (u.map (encodeTwoGen a b) = some (some false, s) ↔ u = some (a, s)) ∧
    (u.map (encodeTwoGen a b) = some (some true, s) ↔ u = some (b, s)) := by
  cases u with
  | none => simp
  | some p =>
    obtain ⟨c, t⟩ := p; simp only [Option.map_some, encodeTwoGen, Option.some.injEq, Prod.mk.injEq]
    refine ⟨?_, ?_⟩
    · by_cases hca : c = a
      · subst hca; simp
      · by_cases hcb : c = b <;> simp [hca, hcb]
    · by_cases hca : c = a
      · subst hca; simp [hab]
      · by_cases hcb : c = b
        · subst hcb; simp [hab.symm]
        · simp [hca, hcb]

private lemma twoRedJoin_encode [DecidableEq α] {a b : α} (hab : a ≠ b) {p q : List (α × Bool)}
    (hpq : IsReduced (p ++ q)) :
    twoRedJoin (p.getLast?.map (encodeTwoGen a b)) (q.head?.map (encodeTwoGen a b)) = true := by
  have hjoin := (List.isChain_append.mp hpq).2.2
  cases hp : p.getLast? with
  | none => simp [twoRedJoin]
  | some x =>
    cases hq : q.head? with
    | none => simp [twoRedJoin]
    | some y =>
      have hxy := hjoin x (Option.mem_def.mpr hp) y (Option.mem_def.mpr hq)
      obtain ⟨c₁, s₁⟩ := x; obtain ⟨c₂, s₂⟩ := y; simp only [Option.map_some, encodeTwoGen]
      by_cases hc1a : c₁ = a
      · by_cases hc2a : c₂ = a
        · have hs : s₁ = s₂ := hxy (hc1a.trans hc2a.symm)
          cases s₁ <;> cases s₂ <;> simp_all [twoRedJoin]
        · by_cases hc2b : c₂ = b <;> simp [twoRedJoin, hc1a, hc2a, hc2b, hab.symm]
      · by_cases hc1b : c₁ = b
        · by_cases hc2a : c₂ = a
          · simp [twoRedJoin, hc1b, hc2a, hab.symm]
          · by_cases hc2b : c₂ = b
            · have hs : s₁ = s₂ := hxy (hc1b.trans hc2b.symm)
              cases s₁ <;> cases s₂ <;> simp_all [twoRedJoin]
            · simp [twoRedJoin, hc1b, hc2a, hc2b, hab.symm]
        · simp [twoRedJoin, hc1a, hc1b]

private lemma signedSubwordCount_pair_append [DecidableEq α] (x₁ y₁ : α × Bool)
    (p q : List (α × Bool)) :
    signedSubwordCount [x₁, y₁] (p ++ q) - signedSubwordCount [x₁, y₁] p -
      signedSubwordCount [x₁, y₁] q =
      (if p.getLast? = some x₁ ∧ q.head? = some y₁ then (1 : ℝ) else 0) -
        (if p.getLast? = some (y₁.1, !y₁.2) ∧ q.head? = some (x₁.1, !x₁.2) then
          (1 : ℝ) else 0) := by
  have hinv : invRev [x₁, y₁] = [(y₁.1, !y₁.2), (x₁.1, !x₁.2)] := rfl
  dsimp only [signedSubwordCount]
  rw [hinv, subwordCount_append_pair x₁ y₁ p q,
    subwordCount_append_pair (y₁.1, !y₁.2) (x₁.1, !x₁.2) p q]
  push_cast; split_ifs <;> ring

private lemma reduce_junction_bound [DecidableEq α] {a b : α} (hab : a ≠ b)
    (F : List (α × Bool) → ℝ) (Δ : Option (Option Bool × Bool) → Option (Option Bool × Bool) → ℤ)
    (B : ℤ)
    (happend : ∀ p q, F (p ++ q) - F p - F q =
      (Δ (p.getLast?.map (encodeTwoGen a b)) (q.head?.map (encodeTwoGen a b)) : ℝ))
    (hinv : ∀ u, F (invRev u) = -F u) (hnone_r : ∀ u, Δ u none = 0) (hnone_l : ∀ v, Δ none v = 0)
    (hjunc : ∀ u v, twoRedJoin u v = true → |Δ u v| ≤ B)
    (htriple : ∀ u v t1, twoRedJoin u (some t1) = true →
      twoRedJoin (some (t1.1, !t1.2)) v = true → twoRedJoin u v = true →
      |Δ u v - Δ u (some t1) - Δ (some (t1.1, !t1.2)) v| ≤ B)
    (g h : FreeGroup α) : |F (g * h).toWord - F g.toWord - F h.toWord| ≤ (B : ℝ) := by
  obtain ⟨x, y, t, hg_eq, hh_eq, hgh_eq, hxt, hty, hxy⟩ := exists_reduced_mul_decomp g h
  rw [hg_eq, hh_eq, hgh_eq]; have hinv_t := hinv t
  have heq : F (x ++ y) - F (x ++ t) - F (invRev t ++ y) =
      (Δ (x.getLast?.map (encodeTwoGen a b)) (y.head?.map (encodeTwoGen a b)) : ℝ) -
      (Δ (x.getLast?.map (encodeTwoGen a b)) (t.head?.map (encodeTwoGen a b)) : ℝ) -
      (Δ ((invRev t).getLast?.map (encodeTwoGen a b)) (y.head?.map (encodeTwoGen a b)) : ℝ) := by
    rw [← happend x y, ← happend x t, ← happend (invRev t) y]; linarith
  rw [heq]
  cases t with
  | nil =>
    simp only [List.head?_nil, invRev_empty, List.getLast?_nil, Option.map_none, hnone_r, hnone_l,
      Int.cast_zero, sub_zero]
    exact_mod_cast hjunc _ _ (twoRedJoin_encode hab hxy)
  | cons d t' =>
    have hinv_last : (invRev (d :: t')).getLast? = some (d.1, !d.2) := by simp [invRev]
    have henc_inv : (some (d.1, !d.2)).map (encodeTwoGen a b) =
        some ((encodeTwoGen a b d).1, !(encodeTwoGen a b d).2) := rfl
    rw [List.head?_cons, Option.map_some, hinv_last, henc_inv]
    have hj1 := twoRedJoin_encode hab hxt; rw [List.head?_cons, Option.map_some] at hj1
    have hj2 := twoRedJoin_encode hab hty; rw [hinv_last, henc_inv] at hj2
    exact_mod_cast htriple _ _ (encodeTwoGen a b d) hj1 hj2 (twoRedJoin_encode hab hxy)

private lemma isQuasimorphismWith_one_brooksPair {a b : α} (hab : a ≠ b) :
    Group.IsQuasimorphismWith 1 (brooksPair a b) := by
  classical
  refine ⟨zero_le_one, fun g h ↦ ?_⟩
  rw [brooksPair_def, brooksWordDiff_eq, brooksWordDiff_eq, brooksWordDiff_eq]
  change |signedSubwordCount [(a, true), (b, true)] (g * h).toWord -
      signedSubwordCount [(a, true), (b, true)] g.toWord -
      signedSubwordCount [(a, true), (b, true)] h.toWord| ≤ 1
  simpa using reduce_junction_bound hab (signedSubwordCount [(a, true), (b, true)]) twoDeltaPair 1
    (fun p q ↦ by
      rw [signedSubwordCount_pair_append]; dsimp only [twoDeltaPair]
      simp only [(encodeTwoGen_some_iff hab _ _).1, (encodeTwoGen_some_iff hab _ _).2,
        Bool.not_true, Int.cast_sub, Int.cast_ite, Int.cast_one, Int.cast_zero])
    (signedSubwordCount_invRev _) (fun _ ↦ by simp [twoDeltaPair]) (fun _ ↦ by simp [twoDeltaPair])
    two_pair_junction_le two_pair_triple_le g h

/-- For distinct generators `a ≠ b`, `quasimorphismDefect (brooksPair a b) = 1`. -/
theorem quasimorphismDefect_brooksPair {a b : α} (hab : a ≠ b) :
    Group.quasimorphismDefect (brooksPair a b) = 1 := by
  classical
  refine le_antisymm (((isQuasimorphism_brooksPair a b).quasimorphismDefect_le_iff zero_le_one).mpr
    (isQuasimorphismWith_one_brooksPair hab)) ?_
  have hlow := (isQuasimorphism_brooksPair a b).abs_map_mul_sub_le (of a) (of b)
  have hmul : (of a * of b).toWord = [(a, true), (b, true)] :=
    (show IsReduced [(a, true), (b, true)] by simp [IsReduced, hab]).reduce_eq
  have eval_ab : brooksPair a b (of a * of b) = 1 := by
    rw [brooksPair_def, brooksWordDiff_eq, hmul]
    simp [invRev, subwordCount_cons, subwordCount_nil_right, hab.symm]
  have eval_gen : ∀ c : α, brooksPair a b (of c) = 0 := fun c ↦ by
    rw [brooksPair_def, brooksWordDiff_eq, toWord_of]
    simp [invRev, subwordCount_cons, subwordCount_nil_right]
  rw [eval_ab, eval_gen a, eval_gen b] at hlow; norm_num at hlow; exact hlow

/-- For distinct generators `a ≠ b`,
`quasimorphismDefect (homogenizeQuasimorphism (brooksPair a b)) ≤ 2`. -/
theorem quasimorphismDefect_homogenize_brooksPair_le {a b : α} (hab : a ≠ b) :
    Group.quasimorphismDefect (Group.homogenizeQuasimorphism (brooksPair a b)) ≤ 2 := by
  have hle := Group.quasimorphismDefect_homogenizeQuasimorphism_le (brooksPair a b)
  rw [quasimorphismDefect_brooksPair hab] at hle; linarith

private lemma isQuasimorphismWith_two_brooksCyclic {a b : α} (hab : a ≠ b) :
    Group.IsQuasimorphismWith 2 (brooksCyclic a b) := by
  classical
  refine ⟨by norm_num, fun g h ↦ ?_⟩
  let cycWord : List (α × Bool) → ℝ := fun u ↦
    signedSubwordCount [(a, true), (b, true)] u + signedSubwordCount [(b, true), (a, false)] u +
      signedSubwordCount [(a, false), (b, false)] u + signedSubwordCount [(b, false), (a, true)] u
  have cyc_eval : ∀ z : FreeGroup α, brooksCyclic a b z = cycWord z.toWord := fun z ↦ by
    simp only [brooksCyclic_def, Pi.add_apply, brooksWordDiff_eq, cycWord, signedSubwordCount]
  rw [cyc_eval, cyc_eval, cyc_eval]
  simpa using reduce_junction_bound hab cycWord twoDeltaCyc 2
    (fun p q ↦ by
      have hsum : cycWord (p ++ q) - cycWord p - cycWord q =
          (signedSubwordCount [(a, true), (b, true)] (p ++ q) -
            signedSubwordCount [(a, true), (b, true)] p -
            signedSubwordCount [(a, true), (b, true)] q) +
          (signedSubwordCount [(b, true), (a, false)] (p ++ q) -
            signedSubwordCount [(b, true), (a, false)] p -
            signedSubwordCount [(b, true), (a, false)] q) +
          (signedSubwordCount [(a, false), (b, false)] (p ++ q) -
            signedSubwordCount [(a, false), (b, false)] p -
            signedSubwordCount [(a, false), (b, false)] q) +
          (signedSubwordCount [(b, false), (a, true)] (p ++ q) -
            signedSubwordCount [(b, false), (a, true)] p -
            signedSubwordCount [(b, false), (a, true)] q) := by dsimp [cycWord]; ring
      rw [hsum, signedSubwordCount_pair_append, signedSubwordCount_pair_append,
        signedSubwordCount_pair_append, signedSubwordCount_pair_append]
      dsimp only [twoDeltaCyc, twoDeltaPair]
      simp only [(encodeTwoGen_some_iff hab _ _).1, (encodeTwoGen_some_iff hab _ _).2,
        Bool.not_true, Bool.not_false, Int.cast_add, Int.cast_sub, Int.cast_ite, Int.cast_one,
        Int.cast_zero])
    (fun u ↦ by
      dsimp only [cycWord]
      rw [signedSubwordCount_invRev, signedSubwordCount_invRev, signedSubwordCount_invRev,
        signedSubwordCount_invRev]; ring)
    (fun _ ↦ by simp [twoDeltaCyc, twoDeltaPair]) (fun _ ↦ by simp [twoDeltaCyc, twoDeltaPair])
    two_cyc_junction_le two_cyc_triple_le g h

/-- For distinct generators `a ≠ b`, `quasimorphismDefect (brooksCyclic a b) = 2`. -/
theorem quasimorphismDefect_brooksCyclic {a b : α} (hab : a ≠ b) :
    Group.quasimorphismDefect (brooksCyclic a b) = 2 := by
  classical
  refine le_antisymm (((isQuasimorphism_brooksCyclic a b).quasimorphismDefect_le_iff
    (by norm_num)).mpr (isQuasimorphismWith_two_brooksCyclic hab)) ?_
  let g : FreeGroup α := mk [(a, true), (b, true), (b, true), (a, true)]
  let h : FreeGroup α := mk [(a, false), (b, false), (b, false), (a, true)]
  have hg_word : g.toWord = [(a, true), (b, true), (b, true), (a, true)] := by
    rw [toWord_mk, (show IsReduced _ by simp [IsReduced, hab, hab.symm]).reduce_eq]
  have hh_word : h.toWord = [(a, false), (b, false), (b, false), (a, true)] := by
    rw [toWord_mk, (show IsReduced _ by simp [IsReduced, hab, hab.symm]).reduce_eq]
  have hgh_eq : (g * h).toWord = [(a, true), (a, true)] := by
    let u : FreeGroup α := mk [(b, true), (b, true), (a, true)]
    have hg_u : g = of a * u := by simp [g, u, of, mul_mk]
    have hh_u : h = u⁻¹ * of a := by simp [h, u, of, inv_mk, invRev, mul_mk]
    have hcanc : of a * u * (u⁻¹ * of a) = of a * of a := by group
    rw [hg_u, hh_u, hcanc]
    exact (show IsReduced [(a, true), (a, true)] by simp [IsReduced]).reduce_eq
  have hlow := (isQuasimorphism_brooksCyclic a b).abs_map_mul_sub_le g h
  have eval_gh : brooksCyclic a b (g * h) = 0 := by
    simp [brooksCyclic_def, brooksWordDiff_eq, hgh_eq, invRev, subwordCount_cons,
      subwordCount_nil_right, hab.symm]
  have eval_g : brooksCyclic a b g = 0 := by
    simp [brooksCyclic_def, brooksWordDiff_eq, hg_word, invRev, subwordCount_cons,
      subwordCount_nil_right, hab, hab.symm]
  have eval_h : brooksCyclic a b h = 2 := by
    simp [brooksCyclic_def, brooksWordDiff_eq, hh_word, invRev, subwordCount_cons,
      subwordCount_nil_right, hab, hab.symm]; norm_num
  rw [eval_gh, eval_g, eval_h] at hlow; norm_num at hlow; exact hlow

private lemma isReduced_replicate_flatten {L : List (α × Bool)} (n : ℕ) (hL : IsReduced L)
    (hjoin : ∀ x ∈ L.getLast?, ∀ y ∈ L.head?, x.1 = y.1 → x.2 = y.2) :
    IsReduced (List.replicate n L).flatten := by
  induction n with
  | zero => exact IsReduced.nil
  | succ n ih =>
    cases n with
    | zero => simpa using hL
    | succ _ =>
      rw [List.replicate_succ, List.flatten_cons]
      refine List.isChain_append.mpr ⟨hL, ih, fun x hx y hy ↦ hjoin x hx y ?_⟩
      rw [List.replicate_succ, List.flatten_cons] at hy
      cases L with
      | nil => simp at hx
      | cons _ _ => simpa using hy

private lemma subwordCount_replicate_pair [DecidableEq α] (x₁ y₁ : α × Bool)
    {L : List (α × Bool)} (hL : L ≠ []) (n : ℕ) :
    subwordCount [x₁, y₁] (List.replicate n L).flatten = n * subwordCount [x₁, y₁] L +
        if L.getLast? = some x₁ ∧ L.head? = some y₁ then n - 1 else 0 := by
  induction n with
  | zero => simp [subwordCount_nil_right]
  | succ n ih =>
    cases n with
    | zero => simp
    | succ m =>
      rw [List.replicate_succ, List.flatten_cons, subwordCount_append_pair, ih]
      have hhead : (List.replicate (m + 1) L).flatten.head? = L.head? := by
        cases L with
        | nil => contradiction
        | cons _ _ => simp [List.replicate_succ]
      rw [hhead, Nat.add_one_mul (m + 1)]; split_ifs <;> omega

private lemma subwordCount_replicate_single (x y c : α × Bool)
    (hxy : x ≠ y) (n : ℕ) : subwordCount [x, y] (List.replicate n c) = 0 := by
  classical
  have hrep : List.replicate n c = (List.replicate n [c]).flatten := by
    simp [List.flatten_replicate_singleton]
  rw [hrep, subwordCount_replicate_pair x y (List.cons_ne_nil c []) n]
  have hc0 : subwordCount [x, y] [c] = 0 := by simp [subwordCount_cons, subwordCount_nil_right]
  simp only [List.getLast?_singleton, List.head?_cons, Option.some.injEq, hc0, mul_zero,
    zero_add, ite_eq_right_iff]
  rintro ⟨rfl, rfl⟩; exact (hxy rfl).elim

private lemma homogenize_brooksPair_of_gen {a b c : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksPair a b) (of c) = 0 := by
  classical
  have hzero : ∀ n : ℕ, brooksPair a b (of c ^ n) = 0 := fun n ↦ by
    rw [brooksPair_def, brooksWordDiff_eq, toWord_of_pow]
    simp [invRev, subwordCount_replicate_single (a, true) (b, true) (c, true) (by simp [hab]) n,
      subwordCount_replicate_single (b, false) (a, false) (c, true) (by simp [hab.symm]) n]
  exact tendsto_nhds_unique ((isQuasimorphism_brooksPair a b).tendsto_homogenizeQuasimorphism _)
    (by simp [hzero])

/-- For distinct generators `a ≠ b`, `homogenizeQuasimorphism (brooksPair a b) (of a) = 0`. -/
theorem homogenize_brooksPair_of_left {a b : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksPair a b) (of a) = 0 := homogenize_brooksPair_of_gen hab

/-- For distinct generators `a ≠ b`, `homogenizeQuasimorphism (brooksPair a b) (of b) = 0`. -/
theorem homogenize_brooksPair_of_right {a b : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksPair a b) (of b) = 0 := homogenize_brooksPair_of_gen hab

/-- For distinct generators `a ≠ b`,
`homogenizeQuasimorphism (brooksPair a b) (of a * of b) = 1`. -/
theorem homogenize_brooksPair_mul {a b : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksPair a b) (of a * of b) = 1 := by
  classical
  have heval : ∀ n : ℕ, brooksPair a b ((of a * of b) ^ n) = (n : ℝ) := fun n ↦ by
    have hred_rep : IsReduced (List.replicate n [(a, true), (b, true)]).flatten :=
      isReduced_replicate_flatten n (by simp [IsReduced, hab]) fun x hx y hy hxy ↦ by
        simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
          Option.mem_def, Option.some.injEq] at hx hy
        subst hx hy; exact (hab.symm hxy).elim
    have hpow_word : ((of a * of b) ^ n).toWord =
        (List.replicate n [(a, true), (b, true)]).flatten := by
      change (mk [(a, true), (b, true)] ^ n).toWord = _; rw [pow_mk, toWord_mk, hred_rep.reduce_eq]
    rw [brooksPair_def, brooksWordDiff_eq, hpow_word, invRev]
    simp only [List.map_cons, List.map_nil, Bool.not_true, List.reverse_cons, List.reverse_nil,
      List.nil_append, List.cons_append]
    rw [subwordCount_replicate_pair _ _ (by simp) n, subwordCount_replicate_pair _ _ (by simp) n]
    simp [subwordCount_cons, subwordCount_nil_right, hab.symm]
  refine tendsto_nhds_unique ((isQuasimorphism_brooksPair a b).tendsto_homogenizeQuasimorphism _)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; simp [heval n, div_self hn0]

private lemma toWord_commutator_pow [DecidableEq α] {a b : α} (hab : a ≠ b) (n : ℕ) :
    ((⁅of a, of b⁆ : FreeGroup α) ^ n).toWord =
      (List.replicate n [(a, true), (b, true), (a, false), (b, false)]).flatten := by
  have hcomm : (⁅of a, of b⁆ : FreeGroup α) =
      mk [(a, true), (b, true), (a, false), (b, false)] := by
    rw [commutatorElement_def, of, of, inv_mk, inv_mk]; simp [invRev, mul_mk]
  have hred_rep : IsReduced
      (List.replicate n [(a, true), (b, true), (a, false), (b, false)]).flatten :=
    isReduced_replicate_flatten n (by simp [IsReduced, hab, hab.symm]) fun x hx y hy hxy ↦ by
      simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons,
        Option.mem_def, Option.some.injEq] at hx hy
      subst hx hy; exact (hab.symm hxy).elim
  rw [hcomm, pow_mk, toWord_mk, hred_rep.reduce_eq]

/-- For distinct generators `a ≠ b`,
`homogenizeQuasimorphism (brooksPair a b) ⁅of a, of b⁆ = 1`. -/
theorem homogenize_brooksPair_commutator {a b : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksPair a b) ⁅of a, of b⁆ = 1 := by
  classical
  have heval : ∀ n : ℕ, brooksPair a b ((⁅of a, of b⁆ : FreeGroup α) ^ n) = (n : ℝ) := fun n ↦ by
    rw [brooksPair_def, brooksWordDiff_eq, toWord_commutator_pow hab n]
    have i1 : invRev [(a, true), (b, true)] = [(b, false), (a, false)] := rfl
    rw [i1, subwordCount_replicate_pair _ _ (by simp) n,
      subwordCount_replicate_pair _ _ (by simp) n]
    simp [subwordCount_cons, subwordCount_nil_right, hab.symm]
  refine tendsto_nhds_unique ((isQuasimorphism_brooksPair a b).tendsto_homogenizeQuasimorphism _)
    ((tendsto_const_nhds (x := (1 : ℝ))).congr' ((eventually_ne_atTop 0).mono fun n hn ↦ ?_))
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn; simp [heval n, div_self hn0]

/-- For distinct generators `a ≠ b`, `homogenizeQuasimorphism (brooksPair a b)` is not an additive
group homomorphism (`HQM(F(α))` strictly contains `Hom(F(α), ℝ)`). -/
theorem not_forall_map_mul_homogenize_brooksPair {a b : α} (hab : a ≠ b) :
    ¬∀ x y : FreeGroup α,
      Group.homogenizeQuasimorphism (brooksPair a b) (x * y) =
        Group.homogenizeQuasimorphism (brooksPair a b) x +
          Group.homogenizeQuasimorphism (brooksPair a b) y := by
  intro hhom; have h := hhom (of a) (of b)
  rw [homogenize_brooksPair_mul hab, homogenize_brooksPair_of_left hab,
    homogenize_brooksPair_of_right hab] at h; norm_num at h

/-- For distinct generators `a ≠ b`,
`homogenizeQuasimorphism (brooksCyclic a b) ⁅of a, of b⁆ = 4`. -/
theorem homogenize_brooksCyclic_commutator {a b : α} (hab : a ≠ b) :
    Group.homogenizeQuasimorphism (brooksCyclic a b) ⁅of a, of b⁆ = 4 := by
  classical
  have heval : ∀ n : ℕ, 1 ≤ n →
      brooksCyclic a b ((⁅of a, of b⁆ : FreeGroup α) ^ n) = 4 * (n : ℝ) - 1 := fun n hn ↦ by
    simp only [brooksCyclic_def, Pi.add_apply, brooksWordDiff_eq, toWord_commutator_pow hab n]
    have i1 : invRev [(a, true), (b, true)] = [(b, false), (a, false)] := rfl
    have i2 : invRev [(b, true), (a, false)] = [(a, true), (b, false)] := rfl
    have i3 : invRev [(a, false), (b, false)] = [(b, true), (a, true)] := rfl
    have i4 : invRev [(b, false), (a, true)] = [(a, false), (b, true)] := rfl
    rw [i1, i2, i3, i4]
    repeat rw [subwordCount_replicate_pair _ _ (by simp) n]
    simp only [List.getLast?_cons_cons, List.getLast?_singleton, List.head?_cons, Option.some.injEq,
      Prod.mk.injEq, subwordCount_cons, subwordCount_nil_right (List.cons_ne_nil _ _),
      List.cons_prefix_cons, List.prefix_nil, List.nil_prefix, reduceCtorEq, hab, hab.symm,
      Bool.false_eq_true, Bool.true_eq_false, and_self, and_true, and_false, ↓reduceIte,
      add_zero, zero_add, mul_one, mul_zero, Nat.cast_zero, sub_zero, Nat.cast_sub hn,
      Nat.cast_one]
    ring
  have h1_tendsto : Tendsto (fun n : ℕ ↦ 4 - (1 : ℝ) / (n : ℝ)) atTop (𝓝 4) := by
    simpa using tendsto_const_nhds.sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
  refine tendsto_nhds_unique ((isQuasimorphism_brooksCyclic a b).tendsto_homogenizeQuasimorphism _)
    (h1_tendsto.congr' ((eventually_ge_atTop 1).mono fun n hn ↦ ?_))
  dsimp only; have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [heval n hn, sub_div, mul_div_cancel_right₀ 4 hn0]

/-- Sharpness of `def(f̄) ≤ 2 * def(f)`: for distinct generators `a ≠ b`,
`quasimorphismDefect (homogenizeQuasimorphism (brooksCyclic a b)) = 4`. -/
theorem quasimorphismDefect_homogenize_brooksCyclic {a b : α} (hab : a ≠ b) :
    Group.quasimorphismDefect (Group.homogenizeQuasimorphism (brooksCyclic a b)) = 4 := by
  have hupper := Group.quasimorphismDefect_homogenizeQuasimorphism_le (brooksCyclic a b)
  rw [quasimorphismDefect_brooksCyclic hab] at hupper
  have hφ := (isQuasimorphism_brooksCyclic a b).isHomogeneousQuasimorphism_homogenizeQuasimorphism
  have hlower := hφ.abs_map_commutatorElement_le (of a) (of b)
  rw [homogenize_brooksCyclic_commutator hab] at hlower
  norm_num at hupper hlower; linarith

end RankTwoExtremal

end FreeGroup
