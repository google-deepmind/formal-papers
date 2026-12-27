module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Lemke–Kleitman Zero-Sum Theorem via Divisor-Grid Pebbling

This module formalizes the Lemke–Kleitman theorem (1989) for finite cyclic groups using Chung's
(1989) divisor-grid pebbling method (Fact 9 and Theorem 6, pp. 470–471), in Lean with standard
axioms. The grid coordinates increase toward the divisor `n`, with each pebble carrying a
nonempty subset of sequence indices.

For every positive integer `n` and every map `g : Fin n → ZMod n`, there exists a nonempty subset
`K : Finset (Fin n)` such that `∑ k ∈ K, g k = 0` and `∑ k ∈ K, Nat.gcd (g k).val n ≤ n`.
Equivalently, `∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1`.

## Main declarations

- `ZMod.exists_nonempty_zeroSum_gcd_le`: every length-`n` sequence in `ZMod n` (`[NeZero n]`)
  contains a nonempty zero-sum subset `K` with `∑ k ∈ K, Nat.gcd (g k).val n ≤ n`.
- `ZMod.lemkeKleitman`: every length-`n` sequence in `ZMod n` (`[NeZero n]`) contains a nonempty
  zero-sum subset `K` with `∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1`.
- `AddCommGroup.lemkeKleitman_zmod`: cyclic-group version over `[AddCommGroup G] [IsAddCyclic G]
  [Finite G]` at length `Nat.card G`.
- `ZMod.not_lemkeKleitman_sub_one`: sharpness at length `n - 1` via `n - 1` copies of
  `1 : ZMod n`.
- `ZMod.lemkeKleitman_composite_witness`: concrete mixed-order equality witness on `ZMod 6`
  alongside its length-`5` sharpness failure.

The two sharpness declarations are local illustrations of the length and weight bounds. The
survey by Gao and Geroldinger states the stronger finite abelian group result as Theorem 9.5(2);
this module treats the cyclic case.

## References

* Paul Lemke and Daniel Kleitman, *An addition theorem on the integers modulo n*, J. Number
  Theory 31 (1989), 335–345, DOI: 10.1016/0022-314X(89)90077-2.
* Fan R. K. Chung, *Pebbling in Hypercubes*, SIAM J. Discrete Math. 2 (1989), 467–472,
  Fact 9 and Theorem 6, DOI: 10.1137/0402041.
* Weidong Gao and Alfred Geroldinger, *Zero-sum problems in finite abelian groups: A survey*,
  Expo. Math. 24 (2006), 337–369, Theorem 9.5(2), DOI: 10.1016/j.exmath.2006.07.002.
* Lingwen Li, *Applying Hurlbert's Linear Optimization Technique to Establish Bounds on Pebbling
  Numbers*, arXiv:2509.11024 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

section GridPebbling

private abbrev GridVert : List (ℕ × ℕ) → Type
  | [] => Unit
  | (_, e) :: rest => Fin (e + 1) × GridVert rest

@[instance_reducible]
private def instFintypeGridVert (dims : List (ℕ × ℕ)) : Fintype (GridVert dims) :=
  match dims with
  | [] => inferInstanceAs (Fintype Unit)
  | (_, _) :: rest => @instFintypeProd _ _ inferInstance (instFintypeGridVert rest)

@[instance_reducible]
private def instDecidableEqGridVert (dims : List (ℕ × ℕ)) : DecidableEq (GridVert dims) :=
  match dims with
  | [] => inferInstanceAs (DecidableEq Unit)
  | (_, _) :: rest => @instDecidableEqProd _ _ inferInstance (instDecidableEqGridVert rest)

attribute [local instance] instFintypeGridVert instDecidableEqGridVert

private def gridRoot : (dims : List (ℕ × ℕ)) → GridVert dims
  | [] => ()
  | (_, e) :: rest => (Fin.last e, gridRoot rest)

private def gridCap : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (p, e) :: rest => p ^ e * gridCap rest

private lemma gridCap_pos : ∀ {dims : List (ℕ × ℕ)},
    (∀ x ∈ dims, 1 ≤ x.1) → 1 ≤ gridCap dims
  | [], _ => le_rfl
  | (p, e) :: rest, hp => Nat.mul_pos (Nat.one_le_pow e p (hp _ (List.Mem.head _)))
      (gridCap_pos (dims := rest) fun x hx ↦ hp x (List.Mem.tail _ hx))

private def gridVertCount : List (ℕ × ℕ) → ℕ
  | [] => 1
  | (_, e) :: rest => (e + 1) * gridVertCount rest

private lemma card_gridVert (dims : List (ℕ × ℕ)) :
    Fintype.card (GridVert dims) = gridVertCount dims := by
  induction dims with
  | nil => rfl
  | cons pe rest ih =>
    rcases pe with ⟨p, e⟩
    change Fintype.card (Fin (e + 1) × GridVert rest) = (e + 1) * gridVertCount rest
    rw [Fintype.card_prod, Fintype.card_fin, ih]

private def gridSum {dims : List (ℕ × ℕ)} (C : GridVert dims → ℕ) : ℕ := ∑ v, C v

private def gridSuppCard {dims : List (ℕ × ℕ)} (C : GridVert dims → ℕ) : ℕ :=
  (Finset.univ.filter (fun v ↦ 0 < C v)).card

private lemma gridSuppCard_eq_sum {dims : List (ℕ × ℕ)} (C : GridVert dims → ℕ) :
    gridSuppCard C = ∑ v, if 0 < C v then 1 else 0 := by
  rw [gridSuppCard, Finset.card_filter]

private lemma gridSuppCard_le_gridSum {dims : List (ℕ × ℕ)} (C : GridVert dims → ℕ) :
    gridSuppCard C ≤ gridSum C := by
  rw [gridSuppCard_eq_sum, gridSum]
  exact Finset.sum_le_sum fun v _ ↦ by split_ifs with h <;> [exact h; exact Nat.zero_le _]

private lemma gridSuppCard_le_gridVertCount {dims : List (ℕ × ℕ)} (C : GridVert dims → ℕ) :
    gridSuppCard C ≤ gridVertCount dims := by
  rw [← card_gridVert, gridSuppCard]; exact Finset.card_filter_le _ _

private lemma gridSum_eq_zero_of_gridSuppCard_eq_zero {dims : List (ℕ × ℕ)}
    {C : GridVert dims → ℕ} (h : gridSuppCard C = 0) : gridSum C = 0 := by
  rw [gridSuppCard_eq_sum, Finset.sum_eq_zero_iff] at h
  rw [gridSum, Finset.sum_eq_zero_iff]
  intro v hv; have hv0 := h v hv; split_ifs at hv0; omega

private lemma gridSum_split {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e + 1) :: rest) → ℕ) :
    gridSum C = gridSum (fun v : GridVert rest ↦ C (0, v)) +
      gridSum (fun w : GridVert ((p, e) :: rest) ↦ C (w.1.succ, w.2)) := by
  rw [gridSum, gridSum, gridSum]
  change (∑ w : Fin (e + 2) × GridVert rest, C w) =
    (∑ v : GridVert rest, C (0, v)) + ∑ w : Fin (e + 1) × GridVert rest, C (w.1.succ, w.2)
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]

private lemma gridSuppCard_split {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e + 1) :: rest) → ℕ) :
    gridSuppCard C = gridSuppCard (fun v : GridVert rest ↦ C (0, v)) +
      gridSuppCard (fun w : GridVert ((p, e) :: rest) ↦ C (w.1.succ, w.2)) := by
  rw [gridSuppCard_eq_sum, gridSuppCard_eq_sum, gridSuppCard_eq_sum]
  change (∑ w : Fin (e + 2) × GridVert rest, if 0 < C w then 1 else 0) =
    (∑ v : GridVert rest, if 0 < C (0, v) then 1 else 0) +
    ∑ w : Fin (e + 1) × GridVert rest, if 0 < C (w.1.succ, w.2) then 1 else 0
  rw [Fintype.sum_prod_type, Fin.sum_univ_succ, Fintype.sum_prod_type]

private inductive GridStep : (dims : List (ℕ × ℕ)) →
    (GridVert dims → ℕ) → (GridVert dims → ℕ) → Prop
  | head {p e rest} (C : GridVert ((p, e) :: rest) → ℕ)
      (y : Fin (e + 1)) (hy : (y : ℕ) < e) (v : GridVert rest) (hge : p ≤ C (y, v)) :
      GridStep ((p, e) :: rest) C
        (fun w ↦ if w = (y, v) then C w - p
          else if w = (⟨y + 1, Nat.succ_lt_succ hy⟩, v) then C w + 1 else C w)
  | tail {p e rest} (C : GridVert ((p, e) :: rest) → ℕ)
      (y : Fin (e + 1)) {R' : GridVert rest → ℕ}
      (hstep : GridStep rest (fun v ↦ C (y, v)) R') :
      GridStep ((p, e) :: rest) C (fun w ↦ if w.1 = y then R' w.2 else C w)

private def GridSteps (dims : List (ℕ × ℕ)) (C C' : GridVert dims → ℕ) : Prop :=
  Relation.ReflTransGen (GridStep dims) C C'

private def GridCanReach (dims : List (ℕ × ℕ)) (C : GridVert dims → ℕ) (t : ℕ) : Prop :=
  ∃ C', GridSteps dims C C' ∧ t ≤ C' (gridRoot dims)

private lemma gridStep_add_right {dims : List (ℕ × ℕ)} {C C' : GridVert dims → ℕ}
    (D : GridVert dims → ℕ) (h : GridStep dims C C') : GridStep dims (C + D) (C' + D) := by
  induction h with
  | @head p e rest C y hy v hge =>
    convert GridStep.head (C + D) y hy v (le_trans hge (Nat.le_add_right _ _)) using 1
    ext w; dsimp [Pi.add_apply]; split_ifs with h1 <;> [subst h1; skip; skip] <;> omega
  | @tail p e rest C y R' _ ih =>
    convert GridStep.tail (C + D) y (ih (fun v ↦ D (y, v))) using 1
    ext w; dsimp [Pi.add_apply]; split_ifs with hw <;> [rw [← hw]; rfl]

private lemma gridSteps_add_right {dims : List (ℕ × ℕ)} {C C' : GridVert dims → ℕ}
    (D : GridVert dims → ℕ) (h : GridSteps dims C C') : GridSteps dims (C + D) (C' + D) := by
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (gridStep_add_right D hstep)

private lemma gridCanReach_add {dims : List (ℕ × ℕ)} {C₁ C₂ : GridVert dims → ℕ} {t₁ t₂ : ℕ}
    (h₁ : GridCanReach dims C₁ t₁) (h₂ : GridCanReach dims C₂ t₂) :
    GridCanReach dims (C₁ + C₂) (t₁ + t₂) := by
  rcases h₁ with ⟨C₁', hs₁, ht₁⟩; rcases h₂ with ⟨C₂', hs₂, ht₂⟩
  have hB := gridSteps_add_right C₁' hs₂
  rw [add_comm C₂ C₁', add_comm C₂' C₁'] at hB
  exact ⟨C₁' + C₂', (gridSteps_add_right C₂ hs₁).trans hB, Nat.add_le_add ht₁ ht₂⟩

private lemma gridSteps_lift0_aux {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e) :: rest) → ℕ) {R₀ R' : GridVert rest → ℕ}
    (h : GridSteps rest R₀ R') :
    GridSteps ((p, e) :: rest) (fun w ↦ if w.1 = 0 then R₀ w.2 else C w)
      (fun w ↦ if w.1 = 0 then R' w.2 else C w) := by
  induction h with
  | refl => exact .refl
  | @tail R_cur R_next _ hstep ih =>
    refine ih.tail ?_
    have h1 : (fun v ↦ (fun w : GridVert ((p, e) :: rest) ↦
        if w.1 = 0 then R_cur w.2 else C w) (0, v)) = R_cur := by ext v; simp
    convert GridStep.tail (fun w : GridVert ((p, e) :: rest) ↦
        if w.1 = 0 then R_cur w.2 else C w) 0 (by rw [h1]; exact hstep) using 1
    ext ⟨y, v⟩; split_ifs <;> rfl

private lemma gridSteps_lift0 {p e : ℕ} {rest : List (ℕ × ℕ)}
    {C : GridVert ((p, e) :: rest) → ℕ} {R' : GridVert rest → ℕ}
    (h : GridSteps rest (fun v ↦ C (0, v)) R') :
    GridSteps ((p, e) :: rest) C (fun w ↦ if w.1 = 0 then R' w.2 else C w) := by
  have hInit : (fun w : GridVert ((p, e) :: rest) ↦
      if w.1 = 0 then C (0, w.2) else C w) = C := by
    ext ⟨y, v⟩; split_ifs with hy <;> [subst hy; skip] <;> rfl
  have hs := gridSteps_lift0_aux C h; rwa [hInit] at hs

private lemma gridStep_liftTail {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C0 : GridVert rest → ℕ) {T T' : GridVert ((p, e) :: rest) → ℕ}
    (h : GridStep ((p, e) :: rest) T T') :
    GridStep ((p, e + 1) :: rest) (fun w ↦ Fin.cases (C0 w.2) (fun y' ↦ T (y', w.2)) w.1)
      (fun w ↦ Fin.cases (C0 w.2) (fun y' ↦ T' (y', w.2)) w.1) := by
  cases h with
  | head T y hy v hge =>
    convert GridStep.head (fun w : GridVert ((p, e + 1) :: rest) ↦
        Fin.cases (C0 w.2) (fun y' ↦ T (y', w.2)) w.1)
      y.succ (Nat.succ_lt_succ hy) v (by simpa using hge) using 1
    ext ⟨y₀, v₀⟩; refine Fin.cases ?_ (fun y' ↦ ?_) y₀
    · simp [(Fin.succ_ne_zero y).symm]
    · simp only [Fin.cases_succ, Prod.mk.injEq, Fin.succ_inj]
      have hsucc : (⟨(y.succ : ℕ) + 1, Nat.succ_lt_succ (Nat.succ_lt_succ hy)⟩ :
          Fin (e + 2)) = (⟨(y : ℕ) + 1, Nat.succ_lt_succ hy⟩ : Fin (e + 1)).succ := by ext; simp
      simp only [hsucc, Fin.succ_inj]
  | tail T y hstep =>
    have hEq : (fun v ↦ (fun w : GridVert ((p, e + 1) :: rest) ↦
        Fin.cases (C0 w.2) (fun y' ↦ T (y', w.2)) w.1) (y.succ, v)) = fun v ↦ T (y, v) := by
      ext v; simp [Fin.cases_succ]
    rw [← hEq] at hstep
    convert GridStep.tail (fun w : GridVert ((p, e + 1) :: rest) ↦
        Fin.cases (C0 w.2) (fun y' ↦ T (y', w.2)) w.1) y.succ hstep using 1
    ext ⟨y₀, v₀⟩; refine Fin.cases ?_ (fun y' ↦ ?_) y₀
    · simp [(Fin.succ_ne_zero y).symm]
    · simp only [Fin.cases_succ, Fin.succ_inj]

private lemma gridSteps_liftTail {p e : ℕ} {rest : List (ℕ × ℕ)}
    {C : GridVert ((p, e + 1) :: rest) → ℕ} {T' : GridVert ((p, e) :: rest) → ℕ}
    (h : GridSteps ((p, e) :: rest) (fun w ↦ C (w.1.succ, w.2)) T') :
    GridSteps ((p, e + 1) :: rest) C
      (fun w ↦ Fin.cases (C (0, w.2)) (fun y' ↦ T' (y', w.2)) w.1) := by
  have hInit : C = fun w ↦ Fin.cases (C (0, w.2)) (fun y' ↦ C (y'.succ, w.2)) w.1 := by
    ext ⟨y, v⟩; exact Fin.cases rfl (fun _ ↦ rfl) y
  rw [hInit]
  induction h with
  | refl => exact .refl
  | tail _ hstep ih => exact ih.tail (gridStep_liftTail (fun v ↦ C (0, v)) hstep)

private lemma gridSteps_push_head {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e + 1) :: rest) → ℕ) (k : GridVert rest → ℕ)
    (hk : ∀ v, p * k v ≤ C (0, v)) :
    GridSteps ((p, e + 1) :: rest) C
      (fun w ↦ if w.1 = 0 then C (0, w.2) - p * k w.2
        else if w.1 = 1 then C (1, w.2) + k w.2 else C w) := by
  have haux : ∀ m : ℕ, ∀ k : GridVert rest → ℕ, ∑ v, k v = m → (∀ v, p * k v ≤ C (0, v)) →
      GridSteps ((p, e + 1) :: rest) C
        (fun w ↦ if w.1 = 0 then C (0, w.2) - p * k w.2
          else if w.1 = 1 then C (1, w.2) + k w.2 else C w) := by
    intro m; induction m with
    | zero =>
      intro k hsum _
      have hk0 : ∀ v, k v = 0 := fun v ↦ Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)).trans hsum.le)
      have hEq : (fun w : GridVert ((p, e + 1) :: rest) ↦
          if w.1 = 0 then C (0, w.2) - p * k w.2
          else if w.1 = 1 then C (1, w.2) + k w.2 else C w) = C := by
        ext ⟨y, v⟩; dsimp; split_ifs with h0 h1 <;> [subst h0; subst h1; skip] <;> simp [hk0 v]
      rw [hEq]; exact .refl
    | succ m ih =>
      intro k hsum hk
      obtain ⟨v₀, _, hv₀⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by omega : ∑ v, k v ≠ 0)
      let k' : GridVert rest → ℕ := Function.update k v₀ (k v₀ - 1)
      have hsum' : ∑ v, k' v = m := by
        have := Finset.add_sum_erase Finset.univ k (Finset.mem_univ v₀)
        have := Finset.add_sum_erase Finset.univ k' (Finset.mem_univ v₀)
        have heq : ∑ v ∈ Finset.univ.erase v₀, k' v = ∑ v ∈ Finset.univ.erase v₀, k v :=
          Finset.sum_congr rfl fun v hv ↦ Function.update_of_ne (Finset.ne_of_mem_erase hv) _ _
        have hs : k' v₀ = k v₀ - 1 := Function.update_self _ _ _
        omega
      have hk' : ∀ v, p * k' v ≤ C (0, v) := fun v ↦ by
        by_cases hv : v = v₀
        · subst hv; simpa [k'] using le_trans (Nat.mul_le_mul_left p (Nat.sub_le _ _)) (hk v)
        · simpa [k', hv] using hk v
      have hmul : p * (k v₀ - 1) + p = p * k v₀ := by
        rw [Nat.mul_sub_left_distrib, mul_one, Nat.sub_add_cancel
          (Nat.le_mul_of_pos_right p (Nat.pos_of_ne_zero hv₀))]
      let C' : GridVert ((p, e + 1) :: rest) → ℕ :=
        fun w ↦ if w.1 = 0 then C (0, w.2) - p * k' w.2
          else if w.1 = 1 then C (1, w.2) + k' w.2 else C w
      have hge : p ≤ C' (0, v₀) := by
        simp only [C', k', ↓reduceIte, Function.update_self]; have := hk v₀; omega
      refine (ih k' hsum' hk').tail ?_
      convert GridStep.head C' 0 (Nat.zero_lt_succ e) v₀ hge using 1
      ext ⟨y, v⟩
      have h10 : (⟨(0 : Fin (e + 2)) + 1, Nat.succ_lt_succ (Nat.zero_lt_succ e)⟩ :
          Fin (e + 2)) = 1 := by ext; simp
      rw [h10]; dsimp [C', k']
      by_cases hv : v = v₀
      · subst hv; rw [Function.update_self]
        by_cases hy0 : y = 0
        · subst hy0; simp only [↓reduceIte]; omega
        · by_cases hy1 : y = 1
          · subst hy1; simp only [Fin.zero_ne_one.symm, ↓reduceIte, Prod.mk.injEq, and_true]
            omega
          · simp [hy0, hy1]
      · simp only [Prod.mk.injEq, hv, and_false, ↓reduceIte, Function.update_of_ne hv]
  exact haux (∑ v, k v) k rfl hk

private lemma gridSteps_walk_coord0 {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e) :: rest) → ℕ) (t : ℕ)
    (h : t * p ^ e ≤ C (0, gridRoot rest)) : GridCanReach ((p, e) :: rest) C t := by
  induction e generalizing t with
  | zero =>
    refine ⟨C, .refl, ?_⟩
    change t ≤ C (Fin.last 0, gridRoot rest); rw [Fin.last_zero]; simpa using h
  | succ e ih =>
    let r := gridRoot rest
    let k : GridVert rest → ℕ := fun v ↦ if v = r then t * p ^ e else 0
    have hk : ∀ v, p * k v ≤ C (0, v) := fun v ↦ by
      dsimp [k]; split_ifs with hv
      · subst hv; simpa [pow_succ', mul_assoc, mul_left_comm] using h
      · simp
    set C₁ : GridVert ((p, e + 1) :: rest) → ℕ :=
      fun w ↦ if w.1 = 0 then C (0, w.2) - p * k w.2
        else if w.1 = 1 then C (1, w.2) + k w.2 else C w
    have hT : t * p ^ e ≤ C₁ ((0 : Fin (e + 1)).succ, r) := by
      have hsucc0 : ((0 : Fin (e + 1)).succ : Fin (e + 2)) = 1 := by ext; simp
      change t * p ^ e ≤ (if (0 : Fin (e + 1)).succ = 0 then _
        else if (0 : Fin (e + 1)).succ = 1 then C (1, r) + k r else _)
      rw [hsucc0]; simp only [Fin.zero_ne_one.symm, ↓reduceIte, k]; exact Nat.le_add_left _ _
    obtain ⟨T', hTsteps, hTroot⟩ := ih (fun w ↦ C₁ (w.1.succ, w.2)) t hT
    refine ⟨_, (gridSteps_push_head C k hk).trans (gridSteps_liftTail hTsteps), ?_⟩
    have hlast : (Fin.last (e + 1) : Fin (e + 2)) = (Fin.last e).succ := by ext; simp
    change t ≤ Fin.cases (C₁ (0, r)) (fun y' ↦ T' (y', r)) (Fin.last (e + 1))
    rw [hlast, Fin.cases_succ]; exact hTroot

private def dyadicWeight {e : ℕ} (C : GridVert [(2, e)] → ℕ) : ℕ :=
  ∑ x : Fin (e + 1), C (x, ()) * 2 ^ (x : ℕ)

private lemma gridCanReach_two_pow_of_weight {e t : ℕ} (C : GridVert [(2, e)] → ℕ)
    (hw : t * 2 ^ e ≤ dyadicWeight C) : GridCanReach [(2, e)] C t := by
  induction e with
  | zero =>
    refine ⟨C, .refl, ?_⟩
    change t ≤ C (Fin.last 0, ()); rw [Fin.last_zero]
    have hdw : dyadicWeight C = C (0, ()) := by simp [dyadicWeight]
    omega
  | succ e ih =>
    let k : GridVert [] → ℕ := fun _ ↦ C (0, ()) / 2
    have hk : ∀ v, 2 * k v ≤ C (0, v) := fun v ↦ by rcases v; exact Nat.mul_div_le _ 2
    set C₁ : GridVert [(2, e + 1)] → ℕ :=
      fun w ↦ if w.1 = 0 then C (0, w.2) - 2 * k w.2
        else if w.1 = 1 then C (1, w.2) + k w.2 else C w
    let T : GridVert [(2, e)] → ℕ := fun w ↦ C₁ (w.1.succ, w.2)
    have hT_weight : t * 2 ^ e ≤ dyadicWeight T := by
      have h1 : C₁ ((0 : Fin (e + 1)).succ, ()) = C (1, ()) + k () := by
        have hs : ((0 : Fin (e + 1)).succ : Fin (e + 2)) = 1 := by ext; simp
        change (if (0 : Fin (e + 1)).succ = 0 then _
          else if (0 : Fin (e + 1)).succ = 1 then C (1, ()) + k () else _) = _
        rw [hs]; simp only [Fin.zero_ne_one.symm, ↓reduceIte]
      have hrest : ∀ y : Fin e, C₁ (y.succ.succ, ()) = C (y.succ.succ, ()) := fun y ↦ by
        have h1' : y.succ.succ ≠ (1 : Fin (e + 2)) := Fin.ne_of_val_ne (by simp)
        change (if y.succ.succ = 0 then _
          else if y.succ.succ = 1 then _ else C (y.succ.succ, ())) = _
        simp only [Fin.succ_ne_zero _, h1', ↓reduceIte]
      have h2T_sum : 2 * dyadicWeight T =
          ∑ y : Fin (e + 1), C₁ (y.succ, ()) * 2 ^ ((y : ℕ) + 1) := by
        dsimp [dyadicWeight, T]; rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun y _ ↦ by rw [pow_succ]; ring
      have h2T' : 2 * dyadicWeight T =
          2 * k () + ∑ y : Fin (e + 1), C (y.succ, ()) * 2 ^ ((y : ℕ) + 1) := by
        rw [h2T_sum, Fin.sum_univ_succ, Fin.sum_univ_succ (f := fun y : Fin (e + 1) ↦
          C (y.succ, ()) * 2 ^ ((y : ℕ) + 1)), h1]
        simp only [Fin.val_succ, Fin.val_zero, zero_add, pow_one]
        have hC1 : C (1, ()) = C ((0 : Fin (e + 1)).succ, ()) := rfl
        have ht : ∑ y : Fin e, C₁ (y.succ.succ, ()) * 2 ^ ((y : ℕ) + 2) =
            ∑ y : Fin e, C (y.succ.succ, ()) * 2 ^ ((y : ℕ) + 2) :=
          Finset.sum_congr rfl fun y _ ↦ by rw [hrest y]
        change (C (1, ()) + k ()) * 2 + _ = _; rw [ht, hC1]; ring
      have hC_split : dyadicWeight C =
          C (0, ()) + ∑ y : Fin (e + 1), C (y.succ, ()) * 2 ^ ((y : ℕ) + 1) := by
        dsimp [dyadicWeight]
        rw [Fin.sum_univ_succ (f := fun x : Fin (e + 2) ↦ C (x, ()) * 2 ^ (x : ℕ))]
        simp [Fin.val_succ]
      have hw' : 2 * (t * 2 ^ e) ≤ dyadicWeight C := by
        simpa only [pow_succ', mul_assoc, mul_left_comm] using hw
      have hdiv : C (0, ()) = 2 * k () + C (0, ()) % 2 := by dsimp [k]; omega
      have hmod : C (0, ()) % 2 ≤ 1 := Nat.le_of_lt_succ (Nat.mod_lt (C (0, ())) (by decide))
      omega
    obtain ⟨T', hTsteps, hTroot⟩ := ih T hT_weight
    refine ⟨_, (gridSteps_push_head C k hk).trans (gridSteps_liftTail hTsteps), ?_⟩
    have hlast : (Fin.last (e + 1) : Fin (e + 2)) = (Fin.last e).succ := by ext; simp
    change t ≤ Fin.cases (C₁ (0, ())) (fun y' ↦ T' (y', ())) (Fin.last (e + 1))
    rw [hlast, Fin.cases_succ]; exact hTroot

private lemma gridSum_add_gridSuppCard_le_dyadicWeight {e : ℕ} (C : GridVert [(2, e)] → ℕ) :
    gridSum C + gridSuppCard C ≤ dyadicWeight C + 1 := by
  rw [gridSum, gridSuppCard_eq_sum, dyadicWeight]
  change (∑ w : Fin (e + 1) × Unit, C w) +
      (∑ w : Fin (e + 1) × Unit, if 0 < C w then 1 else 0) ≤ _
  have hu : (default : Unit) = () := rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, hu]
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ,
    Fin.sum_univ_succ (f := fun x : Fin (e + 1) ↦ C (x, ()) * 2 ^ (x : ℕ)),
    Fin.val_zero, pow_zero, mul_one]
  have h0 : C (0, ()) + (if 0 < C (0, ()) then 1 else 0) ≤ C (0, ()) + 1 := by
    split_ifs <;> omega
  have htail : ∑ y : Fin e, C (y.succ, ()) +
      ∑ y : Fin e, (if 0 < C (y.succ, ()) then 1 else 0) ≤
      ∑ y : Fin e, C (y.succ, ()) * 2 ^ (y.succ : ℕ) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun y _ ↦ ?_
    have hpow : 2 ≤ 2 ^ (y.succ : ℕ) :=
      (by norm_num : 2 = 2 ^ 1) ▸ Nat.pow_le_pow_right (by norm_num) (Nat.succ_pos _)
    split_ifs <;> nlinarith
  omega

private lemma gridSum_le_dyadicWeight {e : ℕ} (C : GridVert [(2, e)] → ℕ) :
    gridSum C ≤ dyadicWeight C := by
  rw [gridSum, dyadicWeight]
  change (∑ w : Fin (e + 1) × Unit, C w) ≤ _
  have hu : (default : Unit) = () := rfl
  simp only [Fintype.sum_prod_type, Fintype.sum_unique, hu]
  exact Finset.sum_le_sum fun x _ ↦ Nat.le_mul_of_pos_right _ (Nat.pow_pos (by decide))

private lemma exists_le_sum_eq {α : Type*} [Fintype α]
    (cap : α → ℕ) (m : ℕ) (hm : m ≤ ∑ a, cap a) :
    ∃ f : α → ℕ, (∀ a, f a ≤ cap a) ∧ ∑ a, f a = m := by
  classical
  have haux : ∀ s : Finset α, ∀ m, m ≤ ∑ a ∈ s, cap a →
      ∃ f : α → ℕ, (∀ a, f a ≤ cap a) ∧ (∀ a ∉ s, f a = 0) ∧ ∑ a ∈ s, f a = m := by
    intro s; induction s using Finset.induction with
    | empty =>
      intro m hm; refine ⟨0, fun _ ↦ Nat.zero_le _, fun _ _ ↦ rfl, ?_⟩
      simp only [Finset.sum_empty] at hm ⊢; omega
    | @insert a s ha ih =>
      intro m hm; rw [Finset.sum_insert ha] at hm
      obtain ⟨f', hfc, hfo, hfs⟩ := ih (m - min m (cap a)) (by omega)
      refine ⟨Function.update f' a (min m (cap a)), fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
      · by_cases hx : x = a
        · subst hx; rw [Function.update_self]; exact min_le_right _ _
        · rw [Function.update_of_ne hx]; exact hfc x
      · rw [Function.update_of_ne (fun h ↦ hx (by subst h; exact Finset.mem_insert_self _ _))]
        exact hfo x fun hxs ↦ hx (Finset.mem_insert_of_mem hxs)
      · rw [Finset.sum_insert ha, Function.update_self]
        have hsum : ∑ x ∈ s, Function.update f' a (min m (cap a)) x = ∑ x ∈ s, f' x :=
          Finset.sum_congr rfl fun x hx ↦
            Function.update_of_ne (fun h ↦ ha (by subst h; exact hx)) _ _
        rw [hsum, hfs]; omega
  obtain ⟨f, hfc, _, hfs⟩ := haux Finset.univ m hm; exact ⟨f, hfc, hfs⟩

private def GridSizeOk (dims : List (ℕ × ℕ)) : Prop :=
  if gridCap dims ≤ 2 then gridVertCount dims ≤ gridCap dims
  else 4 * gridVertCount dims ≤ 3 * gridCap dims

private lemma gridVertCount_le_gridCap {dims : List (ℕ × ℕ)} (h : GridSizeOk dims) :
    gridVertCount dims ≤ gridCap dims := by
  dsimp [GridSizeOk] at h; split_ifs at h <;> omega

private lemma four_mul_succ_le_three_mul_two_pow (e : ℕ) (he : 2 ≤ e) :
    4 * (e + 1) ≤ 3 * 2 ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases Nat.eq_or_lt_of_le he with h2 | hgt
    · obtain rfl : e = 1 := by omega
      norm_num
    · have ih' := ih (by omega)
      have h4 : 4 ≤ 2 ^ e :=
        (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ']; omega

private lemma gridSizeOk_two_pow : ∀ e : ℕ, GridSizeOk [(2, e)]
  | 0 => by simp [GridSizeOk, gridCap, gridVertCount]
  | 1 => by simp [GridSizeOk, gridCap, gridVertCount]
  | e + 2 => by
    dsimp [GridSizeOk, gridCap, gridVertCount]; simp only [mul_one]
    have hge : 4 ≤ 2 ^ (e + 2) :=
      (by norm_num : 4 = 2 ^ 2) ▸ Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (by omega))]
    exact four_mul_succ_le_three_mul_two_pow (e + 2) (by omega)

private lemma four_mul_succ_le_three_mul_pow {p e : ℕ} (hp : 3 ≤ p) (he : 1 ≤ e) :
    4 * (e + 1) ≤ 3 * p ^ e := by
  induction e with
  | zero => omega
  | succ e ih =>
    rcases e with _ | e
    · simp only [zero_add, pow_one]; omega
    · have ih' := ih (by omega)
      have : 3 ≤ p ^ (e + 1) := le_trans hp (by
        simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ e + 1))
      have hstep : 3 * p ^ (e + 2) = p * (3 * p ^ (e + 1)) := by rw [pow_succ']; ring
      nlinarith

private lemma gridSizeOk_cons {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hp : 3 ≤ p) (hcap : 1 ≤ gridCap rest) (hrest : GridSizeOk rest) :
    GridSizeOk ((p, e) :: rest) := by
  rcases e with _ | e
  · simpa [GridSizeOk, gridCap, gridVertCount] using hrest
  · have hpow : 3 ≤ p ^ (e + 1) := le_trans hp (by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ e + 1))
    have hgt : ¬ gridCap ((p, e + 1) :: rest) ≤ 2 := by
      change ¬ p ^ (e + 1) * gridCap rest ≤ 2; nlinarith
    dsimp [GridSizeOk]; rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))]
    change 4 * ((e + 1 + 1) * gridVertCount rest) ≤ 3 * (p ^ (e + 1) * gridCap rest)
    have hle := gridVertCount_le_gridCap hrest
    have h4 := four_mul_succ_le_three_mul_pow hp (by omega : 1 ≤ e + 1)
    nlinarith

private lemma gridSizeOk_tail_bound {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hp : 3 ≤ p) (hcap : 1 ≤ gridCap rest) (hsz : GridSizeOk rest) :
    if gridCap ((p, e) :: rest) ≤ 2 then gridVertCount rest ≤ gridCap ((p, e) :: rest)
    else 4 * gridVertCount rest ≤ 3 * gridCap ((p, e) :: rest) := by
  rcases e with _ | e
  · simp only [gridCap, pow_zero, one_mul]; exact hsz
  · have hpow : 3 ≤ p ^ (e + 1) := le_trans hp (by
      simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ e + 1))
    have hgt : ¬ gridCap ((p, e + 1) :: rest) ≤ 2 := by
      change ¬ p ^ (e + 1) * gridCap rest ≤ 2; nlinarith
    rw [ite_eq_right_iff.mpr (fun h ↦ False.elim (hgt h))]
    have hle := gridVertCount_le_gridCap hsz
    change 4 * gridVertCount rest ≤ 3 * (p ^ (e + 1) * gridCap rest); nlinarith

private def GridPebbleOk (dims : List (ℕ × ℕ)) : Prop :=
  (∀ C, gridCap dims ≤ gridSum C → GridCanReach dims C 1) ∧
  (∀ t, 2 ≤ t → ∀ C, t * gridCap dims + 1 ≤ gridSum C + gridSuppCard C → GridCanReach dims C t)

private lemma gridPebbleOk_two_pow (e : ℕ) : GridPebbleOk [(2, e)] := by
  refine ⟨fun C hC ↦ gridCanReach_two_pow_of_weight C ?_,
      fun t _ C hC ↦ gridCanReach_two_pow_of_weight C ?_⟩
  · simpa [gridCap] using le_trans hC (gridSum_le_dyadicWeight C)
  · have hle := gridSum_add_gridSuppCard_le_dyadicWeight C
    change t * (2 ^ e * 1) + 1 ≤ gridSum C + gridSuppCard C at hC; rw [mul_one] at hC; omega

private lemma gridCanReach_slice0 {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hp : 3 ≤ p) (hok : GridPebbleOk rest)
    (C : GridVert ((p, e + 1) :: rest) → ℕ) (t : ℕ) (ht : 1 ≤ t)
    (h0 : t * (p ^ (e + 1) * gridCap rest) + 1 ≤
      gridSum (fun v ↦ C (0, v)) + gridSuppCard (fun v ↦ C (0, v))) :
    GridCanReach ((p, e + 1) :: rest) C t := by
  have hp1 : 3 ≤ p ^ (e + 1) := le_trans hp (by
    simpa using Nat.pow_le_pow_right (by omega : 1 ≤ p) (by omega : 1 ≤ e + 1))
  obtain ⟨R', hRs, hRr⟩ := hok.2 (t * p ^ (e + 1)) (by nlinarith) _
    (by simpa only [mul_assoc] using h0)
  set C₁ : GridVert ((p, e + 1) :: rest) → ℕ := fun w ↦ if w.1 = 0 then R' w.2 else C w
  have hwalk : t * p ^ (e + 1) ≤ C₁ (0, gridRoot rest) := by
    change t * p ^ (e + 1) ≤ (if (0 : Fin (e + 2)) = 0 then R' (gridRoot rest) else _)
    simpa using hRr
  obtain ⟨C₂, hs2, hroot⟩ := gridSteps_walk_coord0 C₁ t hwalk
  exact ⟨C₂, (gridSteps_lift0 hRs).trans hs2, hroot⟩

private lemma gridCanReach_sliceTail {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e + 1) :: rest) → ℕ) (t : ℕ)
    (h : GridCanReach ((p, e) :: rest) (fun w ↦ C (w.1.succ, w.2)) t) :
    GridCanReach ((p, e + 1) :: rest) C t := by
  obtain ⟨T', hTs, hTr⟩ := h
  refine ⟨_, gridSteps_liftTail hTs, ?_⟩
  have hlast : (Fin.last (e + 1) : Fin (e + 2)) = (Fin.last e).succ := by ext; simp
  change t ≤ Fin.cases (C (0, gridRoot rest)) (fun y' ↦ T' (y', gridRoot rest)) (Fin.last (e + 1))
  rw [hlast, Fin.cases_succ]; exact hTr

private lemma gridSum_push_tail {p e : ℕ} {rest : List (ℕ × ℕ)}
    (C : GridVert ((p, e + 1) :: rest) → ℕ) (k : GridVert rest → ℕ)
    (C' : GridVert ((p, e + 1) :: rest) → ℕ)
    (h1 : ∀ v, C' ((0 : Fin (e + 1)).succ, v) = C ((0 : Fin (e + 1)).succ, v) + k v)
    (hrest : ∀ y : Fin e, ∀ v, C' (y.succ.succ, v) = C (y.succ.succ, v)) :
    gridSum (fun w : GridVert ((p, e) :: rest) ↦ C' (w.1.succ, w.2)) =
      gridSum (fun w : GridVert ((p, e) :: rest) ↦ C (w.1.succ, w.2)) + ∑ v, k v := by
  rw [gridSum, gridSum]
  change (∑ w : Fin (e + 1) × GridVert rest, C' (w.1.succ, w.2)) =
    (∑ w : Fin (e + 1) × GridVert rest, C (w.1.succ, w.2)) + ∑ v, k v
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [h1, Finset.sum_add_distrib]
  have ht : ∑ y : Fin e, ∑ v : GridVert rest, C' (y.succ.succ, v) =
      ∑ y : Fin e, ∑ v : GridVert rest, C (y.succ.succ, v) :=
    Finset.sum_congr rfl fun y _ ↦ Finset.sum_congr rfl fun v _ ↦ hrest y v
  rw [ht]; ring

private lemma gridSum_sub_eq {dims : List (ℕ × ℕ)} (f g : GridVert dims → ℕ)
    (hle : ∀ v, f v ≤ g v) : gridSum (fun v ↦ g v - f v) = gridSum g - ∑ v, f v := by
  rw [gridSum, gridSum]
  have hadd : ∑ v, (g v - f v) + ∑ v, f v = ∑ v, g v := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun v _ ↦ Nat.sub_add_cancel (hle v)
  omega

private lemma gridSuppCard_sub_pos {dims : List (ℕ × ℕ)} (f g : GridVert dims → ℕ)
    (hle : ∀ v, f v ≤ g v - 1) : gridSuppCard (fun v ↦ g v - f v) = gridSuppCard g := by
  rw [gridSuppCard_eq_sum, gridSuppCard_eq_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  have := hle v
  by_cases hc : 0 < g v
  · have : 0 < g v - f v := by omega
    simp [hc, this]
  · have hc0 : g v = 0 := by omega
    simp [hc0]

private lemma gridPushAll_bounds {p e : ℕ} {rest : List (ℕ × ℕ)} (hp : 1 ≤ p)
    (C : GridVert ((p, e + 1) :: rest) → ℕ) :
    let C₀ : GridVert rest → ℕ := fun v ↦ C (0, v)
    let C_T : GridVert ((p, e) :: rest) → ℕ := fun w ↦ C (w.1.succ, w.2)
    let k : GridVert rest → ℕ := fun v ↦ C₀ v / p
    let C' : GridVert ((p, e + 1) :: rest) → ℕ :=
      fun w ↦ if w.1 = 0 then C (0, w.2) - p * k w.2
        else if w.1 = 1 then C (1, w.2) + k w.2 else C w
    let C_T' : GridVert ((p, e) :: rest) → ℕ := fun w ↦ C' (w.1.succ, w.2)
    GridSteps ((p, e + 1) :: rest) C C' ∧
    gridSuppCard C_T ≤ gridSuppCard C_T' ∧
    gridSum C₀ + p * gridSum C_T ≤ p * gridSum C_T' + (p - 1) * gridSuppCard C₀ := by
  intro C₀ C_T k C' C_T'
  refine ⟨gridSteps_push_head C k (fun v ↦ Nat.mul_div_le _ p), ?_, ?_⟩
  · rw [gridSuppCard_eq_sum, gridSuppCard_eq_sum]
    refine Finset.sum_le_sum fun ⟨y, v⟩ _ ↦ ?_
    have hge : C_T (y, v) ≤ C_T' (y, v) := by
      change C (y.succ, v) ≤ if y.succ = 0 then _ else if y.succ = 1 then C (1, v) + k v else _
      simp only [Fin.succ_ne_zero y, ↓reduceIte]
      split_ifs with hy1
      · have h1 : y.succ = (0 : Fin (e + 1)).succ := Fin.ext (by simpa using congrArg Fin.val hy1)
        have h1' : ((0 : Fin (e + 1)).succ : Fin (e + 2)) = 1 := by ext; simp
        rw [h1, ← h1']; exact Nat.le_add_right _ _
      · exact le_rfl
    split_ifs <;> omega
  · have hsum_T' := gridSum_push_tail C k C'
      (fun v ↦ by
        have hsucc0 : ((0 : Fin (e + 1)).succ : Fin (e + 2)) = 1 := by ext; simp
        simp only [C', hsucc0, Fin.zero_ne_one.symm, ↓reduceIte])
      (fun y v ↦ by
        have h1' : y.succ.succ ≠ (1 : Fin (e + 2)) := Fin.ne_of_val_ne (by simp)
        simp only [C', Fin.succ_ne_zero _, h1', ↓reduceIte])
    have hdiv_sum : gridSum C₀ ≤ p * ∑ v, k v + (p - 1) * gridSuppCard C₀ := by
      rw [gridSum, gridSuppCard_eq_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun v _ ↦ ?_
      have hmod := (Nat.div_add_mod (C₀ v) p).symm
      have hlt := Nat.mod_lt (C₀ v) hp
      split_ifs with hc
      · change C₀ v = p * k v + C₀ v % p at hmod; omega
      · have hc0 : C₀ v = 0 := by omega
        simp [hc0, k]
    change gridSum C₀ + p * gridSum C_T ≤ p * gridSum C_T' + (p - 1) * gridSuppCard C₀
    rw [show gridSum C_T' = gridSum C_T + ∑ v, k v from hsum_T']; nlinarith

private lemma t1_push_arith {p N_T m₀ q₀ m_T m_T' : ℕ}
    (hp : 1 ≤ p) (hC : p * N_T ≤ m₀ + m_T) (h0small : m₀ + q₀ ≤ p * N_T)
    (hpb : m₀ + p * m_T ≤ p * m_T' + (p - 1) * q₀) : N_T ≤ m_T' := by
  have hmT : q₀ ≤ m_T := by omega
  zify [hp] at hC h0small hpb hmT ⊢; nlinarith

private lemma t2_push_arith {p N_T m₀ q₀ m_T q_T m_T' q_T' : ℕ}
    (hp : 3 ≤ p) (hC : 2 * (p * N_T) + 1 ≤ m₀ + m_T + q₀ + q_T)
    (h0small : m₀ + q₀ ≤ p * N_T) (hq0 : q₀ ≤ N_T) (hqb : q_T ≤ q_T')
    (hpb : m₀ + p * m_T ≤ p * m_T' + (p - 1) * q₀) : 2 * N_T + 1 ≤ m_T' + q_T' := by
  have h1 : p * N_T + 1 ≤ m_T + q_T := by omega
  have hp1 : 1 ≤ p := by omega
  zify [hp1] at hC h0small hq0 hqb hpb h1 ⊢; nlinarith

private lemma t2_split_push_arith {p N_T m₀ q₀ m_T q_T S₁ : ℕ}
    (hp : 3 ≤ p) (hNT : 1 ≤ N_T) (hmT_lt : m_T < N_T) (hqT : q_T ≤ m_T)
    (hC : 2 * (p * N_T) + 1 ≤ m₀ + m_T + q₀ + q_T)
    (hsz : if N_T ≤ 2 then q₀ ≤ N_T else 4 * q₀ ≤ 3 * N_T)
    (hdiv : m₀ ≤ p * S₁ + p * q₀) :
    N_T - m_T ≤ S₁ ∧ p * N_T + 1 ≤ (m₀ - p * (N_T - m_T)) + q₀ ∧
    p * (N_T - m_T) ≤ m₀ := by
  have hq0_NT : q₀ ≤ N_T := by split_ifs at hsz <;> omega
  have hpNT : 1 ≤ p * N_T + p := by nlinarith
  have hq0_big : (p + 1) * q₀ ≤ p * N_T + p - 1 := by
    split_ifs at hsz with hNT2 <;>
      [zify [hpNT] at hNT2 hsz hp ⊢; zify [hpNT] at hNT2 hsz hp ⊢] <;> nlinarith
  have h1 : N_T - m_T ≤ S₁ := by
    have hlt : p * (N_T - 1) < p * (m_T + S₁) := by
      zify [hNT, hpNT] at hq0_big hC hdiv hqT hmT_lt hp hNT ⊢; nlinarith
    have := Nat.lt_of_mul_lt_mul_left hlt; omega
  have h3 : p * (N_T - m_T) ≤ m₀ := by
    zify [hmT_lt.le] at hC hqT hp hNT hq0_NT ⊢; nlinarith
  have h4 : p * N_T + 1 ≤ (m₀ - p * (N_T - m_T)) + q₀ := by
    zify [hmT_lt.le, h3] at hC hqT hp hNT hq0_NT ⊢; nlinarith
  exact ⟨h1, h4, h3⟩

private lemma t3_contra_arith {t p N_T m₀ q₀ m_T q_T : ℕ}
    (ht : 3 ≤ t) (hp : 3 ≤ p) (hq0 : q₀ ≤ N_T)
    (hC : t * (p * N_T) + 1 ≤ m₀ + m_T + q₀ + q_T)
    (hTsmall : ¬ t * N_T + 1 ≤ m_T + q_T) (hm0_small : ¬ p * N_T + q₀ ≤ m₀) : False := by
  zify at ht hp hq0 hC hTsmall hm0_small; nlinarith

private lemma gridPebbleOk_cons {p e : ℕ} {rest : List (ℕ × ℕ)}
    (hp : 3 ≤ p) (hcap : 1 ≤ gridCap rest) (hsz : GridSizeOk rest) (hok : GridPebbleOk rest) :
    GridPebbleOk ((p, e) :: rest) := by
  induction e with
  | zero =>
    have hsum1 : ∀ C : GridVert ((p, 0) :: rest) → ℕ,
        gridSum C = gridSum (fun v ↦ C (0, v)) := fun C ↦ by
      rw [gridSum, gridSum]; change (∑ w : Fin 1 × GridVert rest, C w) = _
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    have hsupp1 : ∀ C : GridVert ((p, 0) :: rest) → ℕ,
        gridSuppCard C = gridSuppCard (fun v ↦ C (0, v)) := fun C ↦ by
      rw [gridSuppCard_eq_sum, gridSuppCard_eq_sum]
      change (∑ w : Fin 1 × GridVert rest, if 0 < C w then 1 else 0) = _
      rw [Fintype.sum_prod_type, Fin.sum_univ_one]
    refine ⟨fun C hC ↦ ?_, fun t ht C hC ↦ ?_⟩
    · obtain ⟨R', hRs, hRr⟩ := hok.1 _ (by simpa [gridCap, hsum1 C] using hC)
      refine ⟨_, gridSteps_lift0 hRs, ?_⟩
      change 1 ≤ if (Fin.last 0 : Fin 1) = 0 then R' (gridRoot rest) else _
      rw [Fin.last_zero]; simpa using hRr
    · obtain ⟨R', hRs, hRr⟩ := hok.2 t ht _ (by simpa [gridCap, hsum1 C, hsupp1 C] using hC)
      refine ⟨_, gridSteps_lift0 hRs, ?_⟩
      change t ≤ if (Fin.last 0 : Fin 1) = 0 then R' (gridRoot rest) else _
      rw [Fin.last_zero]; simpa using hRr
  | succ e ih =>
    let Tdims : List (ℕ × ℕ) := (p, e) :: rest
    let N_T : ℕ := gridCap Tdims
    have hNT_pos : 1 ≤ N_T := Nat.mul_pos (Nat.one_le_pow e p (by omega)) hcap
    have hcap_eq : gridCap ((p, e + 1) :: rest) = p * N_T := by
      dsimp [N_T, Tdims, gridCap]; rw [pow_succ', mul_assoc]
    have hcap_eq' : p * N_T = p ^ (e + 1) * gridCap rest := by
      dsimp [N_T, Tdims, gridCap]; rw [pow_succ', mul_assoc]
    have hszT := gridSizeOk_tail_bound (e := e) hp hcap hsz
    change (if N_T ≤ 2 then gridVertCount rest ≤ N_T
      else 4 * gridVertCount rest ≤ 3 * N_T) at hszT
    refine ⟨fun C hC ↦ ?_, fun t ht C hC ↦ ?_⟩
    · rw [hcap_eq] at hC
      let C₀ : GridVert rest → ℕ := fun v ↦ C (0, v)
      let C_T : GridVert Tdims → ℕ := fun w ↦ C (w.1.succ, w.2)
      have hsum : gridSum C = gridSum C₀ + gridSum C_T := gridSum_split C
      by_cases hq0 : gridSuppCard C₀ = 0
      · have hm0 := gridSum_eq_zero_of_gridSuppCard_eq_zero hq0
        exact gridCanReach_sliceTail C 1 (ih.1 C_T (by nlinarith))
      · by_cases h0big : p * N_T + 1 ≤ gridSum C₀ + gridSuppCard C₀
        · rw [hcap_eq'] at h0big
          exact gridCanReach_slice0 hp hok C 1 le_rfl (by simpa only [one_mul] using h0big)
        · have hpush := gridPushAll_bounds (by omega : 1 ≤ p) C
          let C' : GridVert ((p, e + 1) :: rest) → ℕ :=
            fun w ↦ if w.1 = 0 then C (0, w.2) - p * (C₀ w.2 / p)
              else if w.1 = 1 then C (1, w.2) + C₀ w.2 / p else C w
          have h0small : gridSum (fun v ↦ C (0, v)) + gridSuppCard (fun v ↦ C (0, v)) ≤
              p * N_T := by dsimp [C₀] at h0big; omega
          have hC' : p * N_T ≤ gridSum (fun v ↦ C (0, v)) +
              gridSum (fun w : GridVert Tdims ↦ C (w.1.succ, w.2)) := by
            dsimp [C₀, C_T] at hsum; omega
          obtain ⟨C₂, hs2, hroot⟩ := gridCanReach_sliceTail C' 1
            (ih.1 _ (t1_push_arith (by omega) hC' h0small hpush.2.2))
          exact ⟨C₂, hpush.1.trans hs2, hroot⟩
    · induction t using Nat.strong_induction_on generalizing C with
      | _ t ih_t =>
        rw [hcap_eq] at hC
        let C₀ : GridVert rest → ℕ := fun v ↦ C (0, v)
        let C_T : GridVert Tdims → ℕ := fun w ↦ C (w.1.succ, w.2)
        have hsum : gridSum C = gridSum C₀ + gridSum C_T := gridSum_split C
        have hsupp : gridSuppCard C = gridSuppCard C₀ + gridSuppCard C_T := gridSuppCard_split C
        have hq0_bound : gridSuppCard C₀ ≤ gridVertCount rest := gridSuppCard_le_gridVertCount C₀
        have hq0_sz :
            if N_T ≤ 2 then gridSuppCard C₀ ≤ N_T else 4 * gridSuppCard C₀ ≤ 3 * N_T := by
          split_ifs at hszT ⊢ <;> omega
        have hq0_NT : gridSuppCard C₀ ≤ N_T := by split_ifs at hq0_sz <;> omega
        by_cases hTbig : t * N_T + 1 ≤ gridSum C_T + gridSuppCard C_T
        · exact gridCanReach_sliceTail C t (ih.2 t ht C_T hTbig)
        · by_cases h0big : t * (p * N_T) + 1 ≤ gridSum C₀ + gridSuppCard C₀
          · rw [hcap_eq'] at h0big; exact gridCanReach_slice0 hp hok C t (by omega) h0big
          · rcases Nat.eq_or_lt_of_le ht with rfl | ht3
            · by_cases hsw : N_T ≤ gridSum C_T ∧ p * N_T + 1 ≤ gridSum C₀ + gridSuppCard C₀
              · let C_s0 : GridVert ((p, e + 1) :: rest) → ℕ :=
                  fun w ↦ if w.1 = 0 then C (0, w.2) else 0
                let C_sT : GridVert ((p, e + 1) :: rest) → ℕ :=
                  fun w ↦ if w.1 = 0 then 0 else C w
                have hsum_eq : C = C_s0 + C_sT := by
                  ext ⟨y, v⟩; dsimp [C_s0, C_sT, Pi.add_apply]
                  split_ifs with hy <;> [subst hy; skip] <;> simp
                have hr0 : GridCanReach ((p, e + 1) :: rest) C_s0 1 := by
                  refine gridCanReach_slice0 hp hok C_s0 1 le_rfl ?_
                  have h0eq : (fun v ↦ C_s0 (0, v)) = C₀ := by ext v; simp [C_s0, C₀]
                  rw [h0eq, one_mul, ← hcap_eq']; exact hsw.2
                have hrT : GridCanReach ((p, e + 1) :: rest) C_sT 1 := by
                  refine gridCanReach_sliceTail C_sT 1 (ih.1 _ ?_)
                  have hTeq : (fun w : GridVert Tdims ↦ C_sT (w.1.succ, w.2)) = C_T := by
                    ext ⟨y, v⟩; simp [C_sT, C_T, Fin.succ_ne_zero y]
                  rw [hTeq]; exact hsw.1
                rw [hsum_eq]; exact gridCanReach_add hr0 hrT
              · have hC'' : 2 * (p * N_T) + 1 ≤
                    gridSum C₀ + gridSum C_T + gridSuppCard C₀ + gridSuppCard C_T := by omega
                by_cases h0small : gridSum C₀ + gridSuppCard C₀ ≤ p * N_T
                · have hpush := gridPushAll_bounds (by omega : 1 ≤ p) C
                  let C' : GridVert ((p, e + 1) :: rest) → ℕ :=
                    fun w ↦ if w.1 = 0 then C (0, w.2) - p * (C₀ w.2 / p)
                      else if w.1 = 1 then C (1, w.2) + C₀ w.2 / p else C w
                  obtain ⟨C₂, hs2, hroot⟩ := gridCanReach_sliceTail C' 2
                    (ih.2 2 le_rfl _ (t2_push_arith hp hC'' h0small hq0_NT hpush.2.1 hpush.2.2))
                  exact ⟨C₂, hpush.1.trans hs2, hroot⟩
                · have hmT_lt : gridSum C_T < N_T := by omega
                  let s₁ : GridVert rest → ℕ := fun v ↦ (C₀ v - 1) / p
                  have hdiv1 : gridSum C₀ ≤ p * ∑ v, s₁ v + p * gridSuppCard C₀ := by
                    rw [gridSum, gridSuppCard_eq_sum, Finset.mul_sum, Finset.mul_sum,
                      ← Finset.sum_add_distrib]
                    refine Finset.sum_le_sum fun v _ ↦ ?_
                    have hm := (Nat.div_add_mod (C₀ v - 1) p).symm
                    have hlt := Nat.mod_lt (C₀ v - 1) (by omega : 0 < p)
                    split_ifs with hc
                    · change C₀ v - 1 = p * s₁ v + (C₀ v - 1) % p at hm; omega
                    · have hc0 : C₀ v = 0 := by omega
                      simp [hc0, s₁]
                  have harith := t2_split_push_arith hp hNT_pos hmT_lt
                    (gridSuppCard_le_gridSum C_T) hC'' hq0_sz hdiv1
                  obtain ⟨k, hk_le, hk_sum⟩ := exists_le_sum_eq s₁ (N_T - gridSum C_T) harith.1
                  have hk1 : ∀ v, p * k v ≤ C₀ v - 1 :=
                    fun v ↦ le_trans (Nat.mul_le_mul_left p (hk_le v)) (Nat.mul_div_le _ p)
                  have hk_mul : ∀ v, p * k v ≤ C (0, v) :=
                    fun v ↦ le_trans (hk1 v) (Nat.sub_le _ _)
                  let C' : GridVert ((p, e + 1) :: rest) → ℕ :=
                    fun w ↦ if w.1 = 0 then C (0, w.2) - p * k w.2
                      else if w.1 = 1 then C (1, w.2) + k w.2 else C w
                  let C_s0 : GridVert ((p, e + 1) :: rest) → ℕ :=
                    fun w ↦ if w.1 = 0 then C' (0, w.2) else 0
                  let C_sT : GridVert ((p, e + 1) :: rest) → ℕ :=
                    fun w ↦ if w.1 = 0 then 0 else C' w
                  have hsplitC' : C' = C_s0 + C_sT := by
                    ext ⟨y, v⟩; dsimp [C_s0, C_sT, Pi.add_apply]
                    split_ifs with hy <;> [subst hy; skip] <;> simp
                  have h0fn : (fun v ↦ C_s0 (0, v)) = fun v ↦ C₀ v - p * k v := by
                    ext v; simp [C_s0, C', C₀]
                  have hreach0 : GridCanReach ((p, e + 1) :: rest) C_s0 1 := by
                    refine gridCanReach_slice0 hp hok C_s0 1 le_rfl ?_
                    rw [one_mul, ← hcap_eq', h0fn, gridSum_sub_eq _ C₀ hk_mul, ← Finset.mul_sum,
                      hk_sum, gridSuppCard_sub_pos _ C₀ hk1]
                    exact harith.2.1
                  have hTsum := gridSum_push_tail C k C_sT
                    (fun v ↦ by
                      have hs0 : ((0 : Fin (e + 1)).succ : Fin (e + 2)) = 1 := by ext; simp
                      simp only [C_sT, C', hs0, Fin.zero_ne_one.symm, ↓reduceIte])
                    (fun y v ↦ by
                      have h1' : y.succ.succ ≠ (1 : Fin (e + 2)) := Fin.ne_of_val_ne (by simp)
                      simp only [C_sT, C', Fin.succ_ne_zero _, h1', ↓reduceIte])
                  have hreachT : GridCanReach ((p, e + 1) :: rest) C_sT 1 :=
                    gridCanReach_sliceTail C_sT 1 (ih.1 _ (by
                      change N_T ≤ gridSum (fun w : GridVert Tdims ↦ C_sT (w.1.succ, w.2))
                      rw [hTsum, hk_sum]; change N_T ≤ gridSum C_T + (N_T - gridSum C_T); omega))
                  obtain ⟨C₂, hs2, hroot⟩ := gridCanReach_add hreach0 hreachT
                  rw [← hsplitC'] at hs2
                  exact ⟨C₂, (gridSteps_push_head C k hk_mul).trans hs2, hroot⟩
            · by_cases hm0_big : p * N_T + gridSuppCard C₀ ≤ gridSum C₀
              · let cap : GridVert rest → ℕ := fun v ↦ C₀ v - 1
                have hcap_sum : p * N_T ≤ ∑ v, cap v := by
                  have hadd : ∑ v, cap v + gridSuppCard C₀ = gridSum C₀ := by
                    rw [gridSum, gridSuppCard_eq_sum, ← Finset.sum_add_distrib]
                    refine Finset.sum_congr rfl fun v _ ↦ ?_
                    dsimp [cap]; split_ifs with hc <;> omega
                  omega
                obtain ⟨A, hA_le, hA_sum⟩ := exists_le_sum_eq cap (p * N_T) hcap_sum
                let C_A : GridVert ((p, e + 1) :: rest) → ℕ :=
                  fun w ↦ if w.1 = 0 then A w.2 else 0
                let C_B : GridVert ((p, e + 1) :: rest) → ℕ :=
                  fun w ↦ if w.1 = 0 then C₀ w.2 - A w.2 else C w
                have hsplit_AB : C = C_A + C_B := by
                  ext ⟨y, v⟩; dsimp [C_A, C_B, Pi.add_apply]
                  split_ifs with hy
                  · subst hy; exact (Nat.add_sub_of_le (le_trans (hA_le v) (Nat.sub_le _ _))).symm
                  · exact (Nat.zero_add _).symm
                have hreachA : GridCanReach ((p, e + 1) :: rest) C_A 1 := by
                  refine gridCanReach_slice0 hp hok C_A 1 le_rfl ?_
                  have hAeq : (fun v ↦ C_A (0, v)) = A := by ext v; simp [C_A]
                  rw [hAeq, one_mul, ← hcap_eq']
                  have hAsum : gridSum A = p * N_T := hA_sum
                  have hAsupp : 1 ≤ gridSuppCard A := by
                    by_contra h0
                    have hAz := gridSum_eq_zero_of_gridSuppCard_eq_zero (C := A) (by omega)
                    have hpos : 0 < p * N_T := Nat.mul_pos (by omega) hNT_pos
                    omega
                  omega
                have hreachB : GridCanReach ((p, e + 1) :: rest) C_B (t - 1) := by
                  refine ih_t (t - 1) (by omega) (by omega) C_B ?_
                  rw [hcap_eq]
                  have hB0fn : (fun v ↦ C_B (0, v)) = fun v ↦ C₀ v - A v := by ext v; simp [C_B]
                  have hBT : (fun w : GridVert Tdims ↦ C_B (w.1.succ, w.2)) = C_T := by
                    ext ⟨y, v⟩; simp [C_B, C_T, Fin.succ_ne_zero y]
                  rw [gridSum_split C_B, gridSuppCard_split C_B, hBT, hB0fn,
                    gridSum_sub_eq A C₀ (fun v ↦ le_trans (hA_le v) (Nat.sub_le _ _)),
                    hA_sum, gridSuppCard_sub_pos A C₀ hA_le]
                  have hm0_ge : p * N_T ≤ gridSum C₀ := by omega
                  have hmul : (t - 1) * (p * N_T) + p * N_T = t * (p * N_T) := by
                    rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel
                      (Nat.le_mul_of_pos_left _ (by omega))]
                  omega
                rw [hsplit_AB]
                have hadd := gridCanReach_add hreachA hreachB
                rwa [show 1 + (t - 1) = t by omega] at hadd
              · exfalso
                have hC' : t * (p * N_T) + 1 ≤
                    gridSum C₀ + gridSum C_T + gridSuppCard C₀ + gridSuppCard C_T := by omega
                exact t3_contra_arith ht3 hp hq0_NT hC' hTbig hm0_big

end GridPebbling

section DivisorReduction

attribute [local instance] instFintypeGridVert instDecidableEqGridVert

private lemma gridCap_append (d₁ d₂ : List (ℕ × ℕ)) :
    gridCap (d₁ ++ d₂) = gridCap d₁ * gridCap d₂ := by
  induction d₁ with
  | nil => simp [gridCap]
  | cons x rest ih => rcases x with ⟨p, e⟩; simp [gridCap, ih, mul_assoc]

private lemma gridPebbleOk_of_oddPrimes : ∀ (l : List (ℕ × ℕ)) (e₂ : ℕ),
    (∀ x ∈ l, 3 ≤ x.1) →
    GridSizeOk (l ++ [(2, e₂)]) ∧ GridPebbleOk (l ++ [(2, e₂)]) ∧ 1 ≤ gridCap (l ++ [(2, e₂)])
  | [], e₂, _ => ⟨gridSizeOk_two_pow e₂, gridPebbleOk_two_pow e₂,
      gridCap_pos fun x hx ↦ by
        simp only [List.nil_append, List.mem_singleton] at hx; subst hx; omega⟩
  | (p, e) :: rest, e₂, hp => by
    have hp_head : 3 ≤ p := hp (p, e) (List.Mem.head _)
    have ih := gridPebbleOk_of_oddPrimes rest e₂ (fun x hx ↦ hp x (List.Mem.tail _ hx))
    exact ⟨gridSizeOk_cons hp_head ih.2.2 ih.1, gridPebbleOk_cons hp_head ih.2.2 ih.1 ih.2.1,
      Nat.mul_pos (Nat.one_le_pow e p (by omega)) ih.2.2⟩

private noncomputable def factorDims (n : ℕ) : List (ℕ × ℕ) :=
  ((n.primeFactors.erase 2).toList.map (fun p ↦ (p, n.factorization p))) ++
    [(2, n.factorization 2)]

private lemma factorDims_primes (n : ℕ) : ∀ x ∈ factorDims n, Nat.Prime x.1 := by
  intro x hx
  simp only [factorDims, List.mem_append, List.mem_map, Finset.mem_toList,
    List.mem_singleton] at hx
  rcases hx with ⟨p, hp, rfl⟩ | rfl
  · exact Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)
  · exact Nat.prime_two

private lemma factorDims_odd_prefix (n : ℕ) :
    ∀ x ∈ (n.primeFactors.erase 2).toList.map (fun p ↦ (p, n.factorization p)), 3 ≤ x.1 := by
  intro x hx; simp only [List.mem_map, Finset.mem_toList] at hx
  rcases hx with ⟨p, hp, rfl⟩
  have := (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
  have := Finset.ne_of_mem_erase hp; omega

private lemma factorDims_nodup (n : ℕ) : ((factorDims n).map Prod.fst).Nodup := by
  have hmap : (factorDims n).map Prod.fst = (n.primeFactors.erase 2).toList ++ [2] := by
    simp [factorDims, List.map_map, Function.comp_def]
  rw [hmap, List.nodup_append]
  refine ⟨Finset.nodup_toList _, List.nodup_singleton 2, fun a ha b hb ↦ ?_⟩
  rw [List.mem_singleton] at hb; rw [Finset.mem_toList] at ha; subst hb
  exact Finset.ne_of_mem_erase ha

private lemma gridCap_factorDims {n : ℕ} [NeZero n] : gridCap (factorDims n) = n := by
  have hmap : ∀ l : List ℕ,
      gridCap (l.map (fun p ↦ (p, n.factorization p))) =
        (l.map (fun p ↦ p ^ n.factorization p)).prod := fun l ↦ by
    induction l with | nil => rfl | cons _ _ ih => simp [gridCap, ih]
  rw [factorDims, gridCap_append, hmap,
    show ((n.primeFactors.erase 2).toList.map (fun p ↦ p ^ n.factorization p)).prod =
      ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p by
        rw [Finset.prod_eq_multiset_prod, ← Finset.coe_toList, Multiset.map_coe,
          Multiset.prod_coe],
    show gridCap [(2, n.factorization 2)] = 2 ^ n.factorization 2 by simp [gridCap], mul_comm]
  have hprod : 2 ^ n.factorization 2 * ∏ p ∈ n.primeFactors.erase 2, p ^ n.factorization p =
      ∏ p ∈ n.primeFactors, p ^ n.factorization p := by
    by_cases h2 : 2 ∈ n.primeFactors
    · exact Finset.mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) h2
    · have hf0 : n.factorization 2 = 0 := by
        rw [← Finsupp.notMem_support_iff, Nat.support_factorization]; exact h2
      rw [hf0, pow_zero, one_mul, Finset.erase_eq_of_notMem h2]
  rw [hprod, ← Nat.support_factorization n]
  exact Nat.prod_factorization_pow_eq_self (NeZero.ne n)

private lemma exists_nonempty_zeroSum_zmod {p : ℕ} (hp : 1 ≤ p) (f : Fin p → ZMod p) :
    ∃ K : Finset (Fin p), K.Nonempty ∧ ∑ i ∈ K, f i = 0 := by
  have : NeZero p := ⟨by omega⟩
  let pref : Fin (p + 1) → ZMod p :=
    fun k ↦ ∑ i ∈ Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < k), f i
  have hcard : Fintype.card (ZMod p) < Fintype.card (Fin (p + 1)) := by
    rw [ZMod.card, Fintype.card_fin]; omega
  obtain ⟨a, b, hab, hEq⟩ := Fintype.exists_ne_map_eq_of_card_lt pref hcard
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  let A : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < a)
  let B : Finset (Fin p) := Finset.univ.filter (fun i : Fin p ↦ (i : ℕ) < b)
  have hAB : A ⊆ B := fun i hi ↦ by
    simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    exact lt_trans hi (Fin.lt_def.mp hlt)
  refine ⟨B \ A, ⟨⟨a, Nat.lt_of_lt_of_le (Fin.lt_def.mp hlt) (Fin.is_le b)⟩, ?_⟩, ?_⟩
  · simp only [A, B, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨Fin.lt_def.mp hlt, not_lt_of_ge le_rfl⟩
  · have hsum := Finset.sum_sdiff (f := f) hAB
    rw [show ∑ i ∈ A, f i = pref a from rfl, show ∑ i ∈ B, f i = pref b from rfl, hEq] at hsum
    exact add_eq_right.mp hsum

private def vertVal : (dims : List (ℕ × ℕ)) → GridVert dims → ℕ
  | [], () => 1
  | (p, _) :: rest, (y, v) => p ^ (y : ℕ) * vertVal rest v

private lemma vertVal_gridRoot :
    ∀ dims : List (ℕ × ℕ), vertVal dims (gridRoot dims) = gridCap dims
  | [] => rfl
  | (p, e) :: rest => by
    change p ^ (Fin.last e : ℕ) * vertVal rest (gridRoot rest) = p ^ e * gridCap rest
    rw [Fin.val_last, vertVal_gridRoot rest]

private lemma coprime_gridCap_of_not_mem {p : ℕ} (hp : Nat.Prime p) :
    ∀ {dims : List (ℕ × ℕ)}, (∀ x ∈ dims, Nat.Prime x.1) → p ∉ dims.map Prod.fst →
      Nat.Coprime p (gridCap dims)
  | [], _, _ => Nat.coprime_one_right p
  | (q, e) :: rest, hq, hnot => by
    have hq_prime : Nat.Prime q := hq (q, e) (List.Mem.head _)
    have hpq : p ≠ q := fun h ↦ hnot (by simp [h])
    have hcop_q : Nat.Coprime p q :=
      hp.coprime_iff_not_dvd.mpr fun hd ↦ hpq ((Nat.prime_dvd_prime_iff_eq hp hq_prime).mp hd)
    exact (hcop_q.pow_right e).mul_right (coprime_gridCap_of_not_mem hp
      (fun x hx ↦ hq x (List.Mem.tail _ hx)) fun hmem ↦ hnot (by simp [hmem]))

private lemma exists_vertVal_eq_of_dvd :
    ∀ {dims : List (ℕ × ℕ)}, (∀ x ∈ dims, Nat.Prime x.1) → (dims.map Prod.fst).Nodup →
      ∀ {d : ℕ}, d ∣ gridCap dims → ∃ v : GridVert dims, vertVal dims v = d
  | [], _, _, _, hd => ⟨(), (Nat.dvd_one.mp hd).symm⟩
  | (p, e) :: rest, hprimes, hnodup, d, hd => by
    have hp : Nat.Prime p := hprimes (p, e) (List.Mem.head _)
    have hnodup' : p ∉ rest.map Prod.fst ∧ (rest.map Prod.fst).Nodup := by simpa using hnodup
    have hcop : Nat.Coprime (p ^ e) (gridCap rest) :=
      (coprime_gridCap_of_not_mem hp (fun x hx ↦ hprimes x (List.Mem.tail _ hx))
        hnodup'.1).pow_left e
    have hd' : d ∣ p ^ e * gridCap rest := hd
    have hmul : d.gcd (p ^ e) * d.gcd (gridCap rest) = d := by
      rw [← hcop.gcd_mul, Nat.gcd_eq_left hd']
    obtain ⟨y, hy, hy_eq⟩ := (Nat.dvd_prime_pow hp).mp (Nat.gcd_dvd_right d (p ^ e))
    obtain ⟨vrest, hvrest⟩ := exists_vertVal_eq_of_dvd
      (fun x hx ↦ hprimes x (List.Mem.tail _ hx)) hnodup'.2 (Nat.gcd_dvd_right d (gridCap rest))
    refine ⟨(⟨y, Nat.lt_succ_of_le hy⟩, vrest), ?_⟩
    change p ^ y * vertVal rest vrest = d; rw [← hy_eq, hvrest, hmul]

private def GridRealizableIn {n : ℕ} (g : Fin n → ZMod n) (dims : List (ℕ × ℕ)) (m : ℕ)
    (C : GridVert dims → ℕ) (U : Finset (Fin n)) : Prop :=
  ∃ L : GridVert dims → List (Finset (Fin n)),
    (∀ v, C v ≤ (L v).length) ∧ (∀ v, ∀ A ∈ L v, A.Nonempty) ∧
    (∀ v, ∀ A ∈ L v, A ⊆ U) ∧ (∀ v, (L v).Pairwise Disjoint) ∧
    (∀ v₁ v₂, v₁ ≠ v₂ → ∀ A ∈ L v₁, ∀ B ∈ L v₂, Disjoint A B) ∧
    (∀ v, ∀ A ∈ L v, m * vertVal dims v ∣ ∑ k ∈ A, (g k).val) ∧
    (∀ v, ∀ A ∈ L v, ∑ k ∈ A, Nat.gcd (g k).val n ≤ m * vertVal dims v)

private lemma gridStep_realizable {n : ℕ} (g : Fin n → ZMod n) :
    ∀ {dims : List (ℕ × ℕ)}, (∀ x ∈ dims, 1 ≤ x.1) →
      ∀ {C C' : GridVert dims → ℕ}, GridStep dims C C' →
      ∀ {m : ℕ} {U : Finset (Fin n)},
        GridRealizableIn g dims m C U → GridRealizableIn g dims m C' U
  | _, hpos, _, _, hstep, m, U, hreal => by
    induction hstep generalizing m U with
    | @head p e rest C y hy v hge =>
      obtain ⟨L, hlen, hne, hsub, hpair, hcross, hdvd, hgcd⟩ := hreal
      have hp : 1 ≤ p := hpos (p, e) (List.Mem.head _)
      have hp_le : p ≤ (L (y, v)).length := le_trans hge (hlen (y, v))
      let taken := (L (y, v)).take p
      let restL := (L (y, v)).drop p
      have htaken_len : taken.length = p := List.length_take_of_le hp_le
      have hsplit : taken ++ restL = L (y, v) := List.take_append_drop p (L (y, v))
      have hpair_split := List.pairwise_append.mp (hsplit.symm ▸ hpair (y, v))
      let d := m * vertVal ((p, e) :: rest) (y, v)
      let f : Fin p → ZMod p := fun i ↦ ((∑ k ∈ taken[i.val]'(by omega), (g k).val) / d : ZMod p)
      obtain ⟨J, hJne, hJsum⟩ := exists_nonempty_zeroSum_zmod hp f
      let K : Finset (Fin n) := J.biUnion fun i ↦ taken[i.val]'(by omega)
      have hK_mem : ∀ i : Fin p, taken[i.val]'(by omega) ∈ L (y, v) := fun i ↦
        List.mem_of_mem_take (List.getElem_mem _)
      have hK_ne : K.Nonempty := by
        obtain ⟨i, hi⟩ := hJne; obtain ⟨k, hk⟩ := hne (y, v) _ (hK_mem i)
        exact ⟨k, Finset.mem_biUnion.mpr ⟨i, hi, hk⟩⟩
      have hK_sub : K ⊆ U := Finset.biUnion_subset.mpr fun i _ ↦ hsub (y, v) _ (hK_mem i)
      have hK_disj_J : (J : Set (Fin p)).PairwiseDisjoint fun i ↦ taken[i.val]'(by omega) := by
        intro i _ j _ hij
        rcases Nat.lt_or_gt_of_ne (fun h ↦ hij (Fin.ext h)) with hlt | hlt
        · exact (List.pairwise_iff_getElem.mp hpair_split.1) i.val j.val (by omega) (by omega) hlt
        · exact ((List.pairwise_iff_getElem.mp hpair_split.1) j.val i.val
            (by omega) (by omega) hlt).symm
      have hK_disj_rest : ∀ B ∈ restL, Disjoint K B := fun B hB ↦
        Finset.disjoint_left.mpr fun k hk hkB ↦ by
          obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp hk
          exact Finset.disjoint_left.mp (hpair_split.2.2 _ (List.getElem_mem _) B hB) hki hkB
      have hK_disj_other : ∀ w, w ≠ (y, v) → ∀ B ∈ L w, Disjoint K B := fun w hw B hB ↦
        Finset.disjoint_left.mpr fun k hk hkB ↦ by
          obtain ⟨i, _, hki⟩ := Finset.mem_biUnion.mp hk
          exact Finset.disjoint_left.mp (hcross (y, v) w hw.symm _ (hK_mem i) B hB) hki hkB
      let y' : Fin (e + 1) := ⟨y + 1, Nat.succ_lt_succ hy⟩
      have hd_next : m * vertVal ((p, e) :: rest) (y', v) = d * p := by
        change m * (p ^ ((y : ℕ) + 1) * vertVal rest v) = m * (p ^ (y : ℕ) * vertVal rest v) * p
        rw [pow_succ']; ring
      have hK_dvd : m * vertVal ((p, e) :: rest) (y', v) ∣ ∑ k ∈ K, (g k).val := by
        rw [hd_next]
        have hsumK : ∑ k ∈ K, (g k).val = d * ∑ i ∈ J,
            (∑ k ∈ taken[i.val]'(by omega), (g k).val) / d := by
          rw [Finset.sum_biUnion hK_disj_J, Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦
            (Nat.mul_div_cancel' (hdvd (y, v) _ (hK_mem i))).symm
        obtain ⟨q, hq⟩ : p ∣ ∑ i ∈ J, (∑ k ∈ taken[i.val]'(by omega), (g k).val) / d := by
          rw [← ZMod.natCast_eq_zero_iff]; simpa [f, Nat.cast_sum] using hJsum
        exact ⟨q, by rw [hsumK, hq]; ring⟩
      have hK_gcd : ∑ k ∈ K, Nat.gcd (g k).val n ≤ m * vertVal ((p, e) :: rest) (y', v) := by
        rw [hd_next, Finset.sum_biUnion hK_disj_J]; have : NeZero p := ⟨by omega⟩
        calc ∑ i ∈ J, ∑ k ∈ taken[i.val]'(by omega), Nat.gcd (g k).val n
            ≤ ∑ _i ∈ J, d := Finset.sum_le_sum fun i _ ↦ hgcd (y, v) _ (hK_mem i)
          _ = J.card * d := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ p * d := Nat.mul_le_mul_right _ ((Finset.card_le_univ J).trans (by simp))
          _ = d * p := mul_comm p d
      have hpair_ne : (y', v) ≠ (y, v) := fun h ↦
        (Fin.ne_of_val_ne (by simp [y']) : y' ≠ y) (congrArg Prod.fst h)
      let L' : GridVert ((p, e) :: rest) → List (Finset (Fin n)) :=
        fun w ↦ if w = (y, v) then restL else if w = (y', v) then K :: L (y', v) else L w
      have hmem_L' : ∀ w A, A ∈ L' w → (w = (y', v) ∧ A = K) ∨ A ∈ L w := fun w A hA ↦ by
        dsimp [L'] at hA; split_ifs at hA with h1 h2
        · subst h1; exact Or.inr (List.mem_of_mem_drop hA)
        · rcases List.mem_cons.mp hA with rfl | hA' <;>
            [exact Or.inl ⟨h2, rfl⟩; exact Or.inr (h2 ▸ hA')]
        · exact Or.inr hA
      have hK_disj_L' : ∀ w, w ≠ (y', v) → ∀ B ∈ L' w, Disjoint K B := fun w hw B hB ↦ by
        by_cases hwy : w = (y, v)
        · subst hwy; simp only [L', ↓reduceIte] at hB; exact hK_disj_rest B hB
        · rcases hmem_L' w B hB with ⟨hw', _⟩ | hBL
          · exact False.elim (hw hw')
          · exact hK_disj_other w hwy B hBL
      refine ⟨L', fun w ↦ ?_, fun w A hA ↦ ?_, fun w A hA ↦ ?_, fun w ↦ ?_,
          fun w₁ w₂ hw A hA B hB ↦ ?_, fun w A hA ↦ ?_, fun w A hA ↦ ?_⟩
      · dsimp [L']; split_ifs with h1 h2
        · subst h1; simpa [restL] using Nat.sub_le_sub_right (hlen _) p
        · subst h2; simpa using Nat.add_le_add_right (hlen _) 1
        · exact hlen w
      · rcases hmem_L' w A hA with ⟨_, rfl⟩ | hA' <;> [exact hK_ne; exact hne w A hA']
      · rcases hmem_L' w A hA with ⟨_, rfl⟩ | hA' <;> [exact hK_sub; exact hsub w A hA']
      · dsimp [L']; split_ifs with h1 h2
        · exact hpair_split.2.1
        · exact List.pairwise_cons.mpr ⟨fun B hB ↦ hK_disj_other (y', v) hpair_ne B hB, hpair _⟩
        · exact hpair w
      · rcases hmem_L' w₁ A hA with ⟨hw1, rfl⟩ | hA'
        · subst hw1; exact hK_disj_L' w₂ hw.symm B hB
        · rcases hmem_L' w₂ B hB with ⟨hw2, rfl⟩ | hB'
          · subst hw2; exact (hK_disj_L' w₁ hw A hA).symm
          · exact hcross w₁ w₂ hw A hA' B hB'
      · rcases hmem_L' w A hA with ⟨hw, rfl⟩ | hA' <;> [exact hw ▸ hK_dvd; exact hdvd w A hA']
      · rcases hmem_L' w A hA with ⟨hw, rfl⟩ | hA' <;> [exact hw ▸ hK_gcd; exact hgcd w A hA']
    | @tail p e rest C y R' _ ih =>
      obtain ⟨L, hlen, hne, hsub, hpair, hcross, hdvd, hgcd⟩ := hreal
      classical
      let U_y : Finset (Fin n) :=
        Finset.univ.filter fun k ↦ ∃ v : GridVert rest, ∃ A ∈ L (y, v), k ∈ A
      have hU_sub : U_y ⊆ U := fun k hk ↦ by
        simp only [U_y, Finset.mem_filter, Finset.mem_univ, true_and] at hk
        rcases hk with ⟨v, A, hA, hkA⟩; exact hsub (y, v) A hA hkA
      have hreal_y : GridRealizableIn g rest (m * p ^ (y : ℕ)) (fun v ↦ C (y, v)) U_y :=
        ⟨fun v ↦ L (y, v), fun v ↦ hlen (y, v), fun v A hA ↦ hne (y, v) A hA,
          fun v A hA k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, v, A, hA, hk⟩,
          fun v ↦ hpair (y, v), fun v₁ v₂ hv A hA B hB ↦
            hcross (y, v₁) (y, v₂) (fun h ↦ hv (congrArg Prod.snd h)) A hA B hB,
          fun v A hA ↦ by simpa [vertVal, mul_assoc] using hdvd (y, v) A hA,
          fun v A hA ↦ by simpa [vertVal, mul_assoc] using hgcd (y, v) A hA⟩
      obtain ⟨L_R', hlenR, hneR, hsubR, hpairR, hcrossR, hdvdR, hgcdR⟩ :=
        ih (fun x hx ↦ hpos x (List.Mem.tail _ hx)) (m * p ^ (y : ℕ)) U_y hreal_y
      let L' : GridVert ((p, e) :: rest) → List (Finset (Fin n)) :=
        fun w ↦ if w.1 = y then L_R' w.2 else L w
      have hdisj_Uy : ∀ w : GridVert ((p, e) :: rest), w.1 ≠ y →
          ∀ B ∈ L w, Disjoint U_y B := fun w hw B hB ↦
        Finset.disjoint_left.mpr fun k hk hkB ↦ by
          simp only [U_y, Finset.mem_filter, Finset.mem_univ, true_and] at hk
          rcases hk with ⟨v, A, hA, hkA⟩
          exact Finset.disjoint_left.mp
            (hcross (y, v) w (fun h ↦ hw (congrArg Prod.fst h).symm) A hA B hB) hkA hkB
      refine ⟨L', fun w ↦ ?_, fun w A hA ↦ ?_, fun w A hA ↦ ?_, fun w ↦ ?_,
          fun w₁ w₂ hw A hA B hB ↦ ?_, fun w A hA ↦ ?_, fun w A hA ↦ ?_⟩
      · dsimp [L']; split_ifs <;> [exact hlenR w.2; exact hlen w]
      · dsimp [L'] at hA; split_ifs at hA <;> [exact hneR w.2 A hA; exact hne w A hA]
      · dsimp [L'] at hA
        split_ifs at hA <;> [exact (hsubR w.2 A hA).trans hU_sub; exact hsub w A hA]
      · dsimp [L']; split_ifs <;> [exact hpairR w.2; exact hpair w]
      · dsimp [L'] at hA hB; split_ifs at hA with hw1 <;> split_ifs at hB with hw2
        · exact hcrossR w₁.2 w₂.2 (fun h ↦ hw (Prod.ext (hw1.trans hw2.symm) h)) A hA B hB
        · exact Disjoint.mono_left (hsubR w₁.2 A hA) (hdisj_Uy w₂ hw2 B hB)
        · exact (Disjoint.mono_left (hsubR w₂.2 B hB) (hdisj_Uy w₁ hw1 A hA)).symm
        · exact hcross w₁ w₂ hw A hA B hB
      · dsimp [L'] at hA; split_ifs at hA with hw
        · subst hw; change m * (p ^ (w.1 : ℕ) * vertVal rest w.2) ∣ _
          rw [← mul_assoc]; exact hdvdR w.2 A hA
        · exact hdvd w A hA
      · dsimp [L'] at hA; split_ifs at hA with hw
        · subst hw; change _ ≤ m * (p ^ (w.1 : ℕ) * vertVal rest w.2)
          rw [← mul_assoc]; exact hgcdR w.2 A hA
        · exact hgcd w A hA

private lemma gridSteps_realizable {n : ℕ} (g : Fin n → ZMod n) {dims : List (ℕ × ℕ)}
    (hpos : ∀ x ∈ dims, 1 ≤ x.1) {C C' : GridVert dims → ℕ} (hs : GridSteps dims C C')
    {m : ℕ} {U : Finset (Fin n)} (hreal : GridRealizableIn g dims m C U) :
    GridRealizableIn g dims m C' U := by
  induction hs with
  | refl => exact hreal
  | tail _ hstep ih => exact gridStep_realizable g hpos hstep ih

private lemma exists_nonempty_zeroSum_gcd_le_aux {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    ∃ K : Finset (Fin n),
      K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧ ∑ k ∈ K, Nat.gcd (g k).val n ≤ n := by
  classical
  let dims := factorDims n
  have hprimes := factorDims_primes n
  have hpos : ∀ x ∈ dims, 1 ≤ x.1 := fun x hx ↦ (hprimes x hx).one_lt.le
  have hcap : gridCap dims = n := gridCap_factorDims
  have hok : GridPebbleOk dims :=
    (gridPebbleOk_of_oddPrimes _ (n.factorization 2) (factorDims_odd_prefix n)).2.1
  have hv_ex : ∀ k : Fin n, ∃ v : GridVert dims, vertVal dims v = Nat.gcd (g k).val n :=
    fun k ↦ exists_vertVal_eq_of_dvd hprimes (factorDims_nodup n)
      (hcap.symm ▸ Nat.gcd_dvd_right (g k).val n)
  let v_of (k : Fin n) := Classical.choose (hv_ex k)
  have hv_of (k : Fin n) : vertVal dims (v_of k) = Nat.gcd (g k).val n :=
    Classical.choose_spec (hv_ex k)
  let L₀ : GridVert dims → List (Finset (Fin n)) :=
    fun v ↦ (Finset.univ.filter (fun k : Fin n ↦ v_of k = v)).toList.map (fun k ↦ {k})
  let C₀ : GridVert dims → ℕ := fun v ↦ (L₀ v).length
  have hsumC : gridSum C₀ = n := by
    rw [gridSum]; simp_rw [show ∀ v, C₀ v = (Finset.univ.filter (fun k : Fin n ↦ v_of k = v)).card
      from fun v ↦ by simp [C₀, L₀]]
    simpa using (Finset.card_eq_sum_card_fiberwise (f := v_of)
      (s := (Finset.univ : Finset (Fin n)))
      (t := (Finset.univ : Finset (GridVert dims))) fun _ _ ↦ Finset.mem_univ _).symm
  obtain ⟨C', hs, hroot⟩ := hok.1 C₀ (by rw [hcap, hsumC])
  have hmem : ∀ v A, A ∈ L₀ v → ∃ k, v_of k = v ∧ A = {k} := fun v A hA ↦ by
    simpa [L₀, eq_comm] using hA
  have hreal₀ : GridRealizableIn g dims 1 C₀ Finset.univ := by
    refine ⟨L₀, fun _ ↦ le_rfl, fun v A hA ↦ ?_, fun _ _ _ ↦ Finset.subset_univ _,
        fun v ↦ ?_, fun v₁ v₂ hv A hA B hB ↦ ?_, fun v A hA ↦ ?_, fun v A hA ↦ ?_⟩
    · rcases hmem v A hA with ⟨k, _, rfl⟩; exact Finset.singleton_nonempty k
    · rw [List.pairwise_map]
      exact (Finset.nodup_toList _).imp fun hab ↦ Finset.disjoint_singleton.mpr hab
    · rcases hmem v₁ A hA with ⟨k₁, hk₁, rfl⟩; rcases hmem v₂ B hB with ⟨k₂, hk₂, rfl⟩
      exact Finset.disjoint_singleton.mpr fun h ↦ hv (hk₁ ▸ hk₂ ▸ h ▸ rfl)
    · rcases hmem v A hA with ⟨k, hk, rfl⟩
      rw [one_mul, ← hk, hv_of k, Finset.sum_singleton]; exact Nat.gcd_dvd_left (g k).val n
    · rcases hmem v A hA with ⟨k, hk, rfl⟩
      rw [one_mul, ← hk, hv_of k, Finset.sum_singleton]
  obtain ⟨L', hlen', hne', _, _, _, hdvd', hgcd'⟩ := gridSteps_realizable g hpos hs hreal₀
  have hpos_len : 0 < (L' (gridRoot dims)).length :=
    lt_of_lt_of_le Nat.zero_lt_one (le_trans hroot (hlen' (gridRoot dims)))
  cases hlist : L' (gridRoot dims) with
  | nil => simp [hlist] at hpos_len
  | cons K _ =>
    have hK_mem : K ∈ L' (gridRoot dims) := hlist ▸ List.Mem.head _
    refine ⟨K, hne' _ K hK_mem, ?_, ?_⟩
    · have hdvdK : n ∣ ∑ k ∈ K, (g k).val := by
        simpa [vertVal_gridRoot, hcap] using hdvd' _ K hK_mem
      simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using (ZMod.natCast_eq_zero_iff _ n).mpr hdvdK
    · simpa [vertVal_gridRoot, hcap] using hgcd' _ K hK_mem

end DivisorReduction

namespace ZMod

/-- **Lemke–Kleitman theorem (gcd form)**: for every positive integer `n` and every sequence
`g : Fin n → ZMod n`, there exists a nonempty finset `K : Finset (Fin n)` with zero sum
`∑ k ∈ K, g k = 0` and `∑ k ∈ K, Nat.gcd (g k).val n ≤ n`. -/
theorem exists_nonempty_zeroSum_gcd_le {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    ∃ K : Finset (Fin n),
      K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧ ∑ k ∈ K, Nat.gcd (g k).val n ≤ n :=
  exists_nonempty_zeroSum_gcd_le_aux g

/-- **Lemke–Kleitman theorem** on `ZMod n`: for every positive integer `n` and every sequence
`g : Fin n → ZMod n`, there exists a nonempty finset `K : Finset (Fin n)` with
`∑ k ∈ K, g k = 0` and `∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1`. -/
theorem lemkeKleitman {n : ℕ} [NeZero n] (g : Fin n → ZMod n) :
    ∃ K : Finset (Fin n),
      K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧ ∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1 := by
  obtain ⟨K, hKne, hKsum, hKgcd⟩ := exists_nonempty_zeroSum_gcd_le g
  refine ⟨K, hKne, hKsum, ?_⟩
  have hn_pos : (0 : ℚ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hterm : ∀ k : Fin n, (1 : ℚ) / (addOrderOf (g k) : ℚ) = (Nat.gcd (g k).val n : ℚ) / n := by
    intro k
    have hord : addOrderOf (g k) = n / n.gcd (g k).val := by
      simpa [ZMod.natCast_zmod_val] using ZMod.addOrderOf_coe (g k).val (NeZero.ne n)
    have hmul : n.gcd (g k).val * addOrderOf (g k) = n := by
      rw [hord]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left n (g k).val)
    have hord_pos : (0 : ℚ) < addOrderOf (g k) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero fun h0 ↦ by
      rw [h0, mul_zero] at hmul; exact NeZero.ne n hmul.symm)
    have hmul_q : (Nat.gcd (g k).val n : ℚ) * (addOrderOf (g k) : ℚ) = (n : ℚ) := by
      exact_mod_cast (by rw [Nat.gcd_comm]; exact hmul)
    rw [div_eq_div_iff hord_pos.ne' hn_pos.ne', one_mul]; linarith
  have hsum_q : ∑ k ∈ K, (Nat.gcd (g k).val n : ℚ) / n =
      (∑ k ∈ K, (Nat.gcd (g k).val n : ℚ)) / n := by
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  rw [Finset.sum_congr rfl (fun k _ ↦ hterm k), hsum_q]
  exact (div_le_div_of_nonneg_right (by exact_mod_cast hKgcd) hn_pos.le).trans_eq
    (div_self hn_pos.ne')

/-- Sharpness of the Lemke–Kleitman length `n`: `n - 1` copies of `1 : ZMod n` have no nonempty
zero-sum subset when `[NeZero n]`. -/
theorem not_lemkeKleitman_sub_one {n : ℕ} [NeZero n] :
    ¬ ∃ K : Finset (Fin (n - 1)), K.Nonempty ∧ ∑ _k ∈ K, (1 : ZMod n) = 0 := by
  rintro ⟨K, hKne, hKsum⟩
  have hcard_lt : K.card < n := by
    have hle : K.card ≤ n - 1 := (Finset.card_le_univ K).trans (by simp)
    have hn_pos : 0 < n := NeZero.pos n; omega
  exact Nat.not_dvd_of_pos_of_lt hKne.card_pos hcard_lt
    (by rw [← ZMod.natCast_eq_zero_iff]; simpa using hKsum)

/-- Concrete mixed-order sharpness witness on `ZMod 6`: the length-`6` sequence taking values
`1, 1, 1, 1, 2, 3` attains `∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) = 1` on `{0, 4, 5}` (orders
`6`, `3`, `2`) and on every nonempty zero-sum subset `K`, while `ZMod 6` fails the Lemke–Kleitman
property at length `5`. -/
theorem lemkeKleitman_composite_witness :
    let g : Fin 6 → ZMod 6 := fun k ↦ if (k : ℕ) < 4 then 1 else if k = 4 then 2 else 3
    (addOrderOf (g 0) = 6 ∧ addOrderOf (g 4) = 3 ∧ addOrderOf (g 5) = 2) ∧
    (∃ K : Finset (Fin 6), K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧
      ∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) = 1) ∧
    (∀ K : Finset (Fin 6), K.Nonempty → ∑ k ∈ K, g k = 0 →
      ∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) = 1) ∧
    (¬ ∃ K : Finset (Fin 5), K.Nonempty ∧ ∑ _k ∈ K, (1 : ZMod 6) = 0) := by
  intro g
  have h1_ord : addOrderOf (1 : ZMod 6) = 6 := by simp
  have h2_ord : addOrderOf (2 : ZMod 6) = 3 := by
    simpa using ZMod.addOrderOf_coe 2 (n := 6) (by decide)
  have h3_ord : addOrderOf (3 : ZMod 6) = 2 := by
    simpa using ZMod.addOrderOf_coe 3 (n := 6) (by decide)
  have h0 : addOrderOf (g 0) = 6 := by simp [g, h1_ord]
  have h4 : addOrderOf (g 4) = 3 := by simp [g, h2_ord]
  have h5 : addOrderOf (g 5) = 2 := by simp [g, h3_ord]
  refine ⟨⟨h0, h4, h5⟩, ?_, ?_, not_lemkeKleitman_sub_one (n := 6)⟩
  · refine ⟨{0, 4, 5}, ⟨0, by decide⟩, by decide, ?_⟩
    rw [Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton,
      h0, h4, h5]
    norm_num
  · intro K hKne hKsum
    have hord : ∀ k : Fin 6, (1 : ℚ) / (addOrderOf (g k) : ℚ) = ((g k).val : ℚ) / 6 := fun k ↦ by
      fin_cases k <;> simp [g, h1_ord, h2_ord, h3_ord,
        show (1 : ZMod 6).val = 1 from rfl,
        show (2 : ZMod 6).val = 2 from rfl,
        show (3 : ZMod 6).val = 3 from rfl] <;> norm_num
    have hdvd6 : 6 ∣ ∑ k ∈ K, (g k).val := by
      rw [← ZMod.natCast_eq_zero_iff]; simpa [Nat.cast_sum, ZMod.natCast_zmod_val] using hKsum
    have hpos : 0 < ∑ k ∈ K, (g k).val := by
      obtain ⟨k₀, hk₀⟩ := hKne
      exact lt_of_lt_of_le (by fin_cases k₀ <;> decide : 0 < (g k₀).val)
        (Finset.single_le_sum (f := fun k ↦ (g k).val) (fun _ _ ↦ Nat.zero_le _) hk₀)
    have hle9 : ∑ k ∈ K, (g k).val ≤ 9 :=
      (Finset.sum_le_sum_of_subset (f := fun k ↦ (g k).val) (Finset.subset_univ K)).trans
        (by decide : ∑ k : Fin 6, (g k).val ≤ 9)
    obtain ⟨m, hm⟩ := hdvd6
    have hval6 : ∑ k ∈ K, (g k).val = 6 := by rcases m with _ | _ | m <;> omega
    have hsum_q : ∑ k ∈ K, ((g k).val : ℚ) / 6 = (∑ k ∈ K, ((g k).val : ℚ)) / 6 := by
      simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
    rw [Finset.sum_congr rfl (fun k _ ↦ hord k), hsum_q, (by exact_mod_cast hval6 :
      (∑ k ∈ K, ((g k).val : ℚ)) = 6)]
    norm_num

end ZMod

namespace AddCommGroup

/-- **Lemke–Kleitman theorem** for any finite additive cyclic group `G`: for every sequence
`g : Fin (Nat.card G) → G`, there exists a nonempty finset `K : Finset (Fin (Nat.card G))` with
`∑ k ∈ K, g k = 0` and `∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1`. -/
theorem lemkeKleitman_zmod {G : Type*} [AddCommGroup G] [IsAddCyclic G] [Finite G]
    (g : Fin (Nat.card G) → G) :
    ∃ K : Finset (Fin (Nat.card G)),
      K.Nonempty ∧ ∑ k ∈ K, g k = 0 ∧ ∑ k ∈ K, (1 : ℚ) / (addOrderOf (g k) : ℚ) ≤ 1 := by
  have : NeZero (Nat.card G) := ⟨Nat.card_pos.ne'⟩
  let e : ZMod (Nat.card G) ≃+ G := zmodAddCyclicAddEquiv inferInstance
  obtain ⟨K, hKne, hKsum, hKord⟩ := ZMod.lemkeKleitman (fun k ↦ e.symm (g k))
  exact ⟨K, hKne, by simpa [map_sum, map_zero] using congrArg e hKsum,
    by simpa [AddEquiv.addOrderOf_eq] using hKord⟩

end AddCommGroup
