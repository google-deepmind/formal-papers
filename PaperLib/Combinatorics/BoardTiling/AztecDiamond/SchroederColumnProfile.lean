module

public import PaperLib.Combinatorics.BoardTiling.AztecDiamond.SchroederNetwork

import Mathlib.Data.Finset.Prod

/-!
# Non-Intersecting Schröder Column Profiles and Telescoped Partition Weights

Constructs `Combinatorics.SchroederColumnHeights`, proves the bijection with non-intersecting
identity Schröder path tuples, telescopes `TauCeti.pathTupleWeight` into
`Combinatorics.schroederRoof` times `Combinatorics.SchroederColumnHeights.stoneWeight`, and proves
`Combinatorics.normSchroederHankel_eq_sum_columnProfile`.

## Main declarations

* `Combinatorics.SchroederColumnHeights`, `Combinatorics.SchroederColumnHeights.stoneWeight`:
  column-profile encoding and 4-color stone weight.
* `Combinatorics.schroederWalk_eq_of_mem_vertices_iff`,
  `Combinatorics.nonIntersectingSchroederEquiv`: walk uniqueness and profile bijection.
* `Combinatorics.pathTupleWeight_eq_schroederRoof_mul_stoneWeight`,
  `Combinatorics.normSchroederHankel_eq_sum_columnProfile`: telescoped weight and Hankel sum.

## References

* Grace Zhang, *Stable Cluster Variables*, arXiv:1810.03699 (2018) (source licensed under CC BY
  4.0).
-/

public section

namespace Combinatorics

section ProfileDefinition

/-- Column-profile parameterization of a non-intersecting identity `k`-tuple of Large Schröder
walks from `schroederSource k` to `schroederSink k`. Here `s r a = c_r(a + 1) + r` and
`t r a = d_r(a) + r = s r a - δ_r(a + 1)` record column extrema for `a ∈ Fin (r + 1)`. -/
structure SchroederColumnHeights (k : ℕ) : Type where
  /-- Shifted column-minimum height `s r a = c_r(a + 1) + r` for path `r` and column `a + 1`. -/
  s : ∀ r : Fin k, Fin (r.val + 1) → ℕ
  /-- Shifted exit height `t r a = d_r(a) + r` upon entering column `a` from column `a + 1`. -/
  t : ∀ r : Fin k, Fin (r.val + 1) → ℕ
  /-- Upper bound `s r a ≤ a + 1` reflecting `c_r(a + 1) ≤ a + 1 - r`. -/
  s_le : ∀ (r : Fin k) (a : Fin (r.val + 1)), s r a ≤ a.val + 1
  /-- Upper bound `t r a ≤ a` reflecting `d_r(a) ≤ a - r`. -/
  t_le : ∀ (r : Fin k) (a : Fin (r.val + 1)), t r a ≤ a.val
  /-- Non-negative step indicator `t r a ≤ s r a` (`δ_r(a + 1) ≥ 0`). -/
  t_le_s : ∀ (r : Fin k) (a : Fin (r.val + 1)), t r a ≤ s r a
  /-- At most unit horizontal drop `s r a ≤ t r a + 1` (`δ_r(a + 1) ≤ 1`). -/
  s_le_t_succ : ∀ (r : Fin k) (a : Fin (r.val + 1)), s r a ≤ t r a + 1
  /-- Intra-path column continuity `c_r(a + 1) ≤ d_r(a + 1)` across columns `1 ≤ a + 1 ≤ r`. -/
  intra_mono : ∀ (r : Fin k) (a : Fin r.val), s r a.castSucc ≤ t r a.succ
  /-- Inter-path non-crossing condition `d_{r + 1}(a + 1) < c_r(a + 1)`. -/
  inter_mono : ∀ (r : Fin (k - 1)) (a : Fin (r.val + 1)),
    t ⟨r.val + 1, by omega⟩ a.succ ≤ s ⟨r.val, by omega⟩ a

namespace SchroederColumnHeights

/-- Extensionality for `Combinatorics.SchroederColumnHeights`. -/
@[ext] theorem ext {k : ℕ} {P Q : SchroederColumnHeights k}
    (hs : ∀ r a, P.s r a = Q.s r a) (ht : ∀ r a, P.t r a = Q.t r a) : P = Q := by
  rcases P with ⟨s₁, t₁, _⟩
  rcases Q with ⟨s₂, t₂, _⟩
  have hs' : s₁ = s₂ := funext fun r ↦ funext fun a ↦ hs r a
  have ht' : t₁ = t₂ := funext fun r ↦ funext fun a ↦ ht r a
  subst hs' ht'
  rfl

end SchroederColumnHeights

/-- Decidable equality on `Combinatorics.SchroederColumnHeights`. -/
instance instDecidableEqSchroederColumnHeights (k : ℕ) :
    DecidableEq (SchroederColumnHeights k) := fun P Q ↦
  decidable_of_iff (P.s = Q.s ∧ P.t = Q.t)
    ⟨fun ⟨hs, ht⟩ ↦ SchroederColumnHeights.ext (fun r a ↦ congr_fun (congr_fun hs r) a)
      (fun r a ↦ congr_fun (congr_fun ht r) a),
     fun h ↦ h ▸ ⟨rfl, rfl⟩⟩

/-- Finite enumeration of `Combinatorics.SchroederColumnHeights` via bounded dependent maps. -/
instance instFintypeSchroederColumnHeights (k : ℕ) : Fintype (SchroederColumnHeights k) := by
  let Base := (∀ r : Fin k, Fin (r.val + 1) → Fin (r.val + 2)) ×
    (∀ r : Fin k, Fin (r.val + 1) → Fin (r.val + 1))
  let Valid : Base → Prop := fun b ↦
    (∀ r a, (b.1 r a).val ≤ a.val + 1) ∧ (∀ r a, (b.2 r a).val ≤ a.val) ∧
    (∀ r a, (b.2 r a).val ≤ (b.1 r a).val) ∧ (∀ r a, (b.1 r a).val ≤ (b.2 r a).val + 1) ∧
    (∀ (r : Fin k) (a : Fin r.val), (b.1 r a.castSucc).val ≤ (b.2 r a.succ).val) ∧
    (∀ (r : Fin (k - 1)) (a : Fin (r.val + 1)),
      (b.2 ⟨r.val + 1, by omega⟩ a.succ).val ≤ (b.1 ⟨r.val, by omega⟩ a).val)
  exact Fintype.ofEquiv { b : Base // Valid b }
    { toFun := fun ⟨b, h⟩ ↦
        { s := fun r a ↦ (b.1 r a).val
          t := fun r a ↦ (b.2 r a).val
          s_le := h.1
          t_le := h.2.1
          t_le_s := h.2.2.1
          s_le_t_succ := h.2.2.2.1
          intra_mono := h.2.2.2.2.1
          inter_mono := h.2.2.2.2.2 }
      invFun := fun P ↦ ⟨(fun r a ↦ ⟨P.s r a, lt_of_le_of_lt (P.s_le r a) (by omega)⟩,
          fun r a ↦ ⟨P.t r a, lt_of_le_of_lt (P.t_le r a) (by omega)⟩),
          ⟨P.s_le, P.t_le, P.t_le_s, P.s_le_t_succ, P.intra_mono, P.inter_mono⟩⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ by simp
      right_inv := fun P ↦ by ext r a <;> rfl }

/-- Four-color Aztec-diamond monomial weight of a `SchroederColumnHeights k` over any
commutative semiring `R`. -/
def SchroederColumnHeights.stoneWeight {R : Type*} [CommSemiring R] {k : ℕ}
    (P : SchroederColumnHeights k) (y₀ y₁ y₂ y₃ : R) : R :=
  ∏ r : Fin k, ∏ a : Fin (r.val + 1),
    (∏ q ∈ Finset.range (P.s r a), if Even (r.val - a.val + q) then y₁ else y₀) *
      (∏ q ∈ Finset.range (P.t r a), if Even (r.val - a.val + q) then y₃ else y₂)

/-- Definitional formula for `Combinatorics.SchroederColumnHeights.stoneWeight`. -/
theorem SchroederColumnHeights.stoneWeight_def {R : Type*} [CommSemiring R] {k : ℕ}
    (P : SchroederColumnHeights k) (y₀ y₁ y₂ y₃ : R) :
    P.stoneWeight y₀ y₁ y₂ y₃ =
      ∏ r : Fin k, ∏ a : Fin (r.val + 1),
        (∏ q ∈ Finset.range (P.s r a), if Even (r.val - a.val + q) then y₁ else y₀) *
          (∏ q ∈ Finset.range (P.t r a), if Even (r.val - a.val + q) then y₃ else y₂) := by rfl

@[simp] theorem SchroederColumnHeights.stoneWeight_zero {R : Type*} [CommSemiring R]
    (P : SchroederColumnHeights 0) (y₀ y₁ y₂ y₃ : R) :
    P.stoneWeight y₀ y₁ y₂ y₃ = 1 := by simp [stoneWeight_def]

end ProfileDefinition

section WalkUniqueness

private def lexGt {k : ℕ} (x y : SchroederVertex k) : Prop :=
  y.val.1 < x.val.1 ∨ (y.val.1 = x.val.1 ∧ y.val.2 < x.val.2)

private lemma isChain_to_pairwise_lexGt {k : ℕ} :
    ∀ {l : List (SchroederVertex k)},
      l.IsChain (fun x y ↦ Nonempty (SchroederEdge k x y)) → l.Pairwise lexGt
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | _ :: _ :: _, h => by
    rw [List.isChain_cons_cons] at h
    have ih := List.pairwise_cons.mp (isChain_to_pairwise_lexGt h.2)
    have h1 : ∀ {x y : SchroederVertex k}, Nonempty (SchroederEdge k x y) → lexGt x y :=
      fun ⟨e⟩ ↦ by
        change SchroederEdge k _ _ at e; dsimp [lexGt]
        rcases e.down with d | d | d <;> rw [congrArg Prod.fst d, congrArg Prod.snd d] <;> omega
    rw [List.pairwise_cons]
    exact ⟨fun z hz ↦ (List.mem_cons.mp hz).elim (· ▸ h1 h.1)
      (fun hzs ↦ by have := h1 h.1; have := ih.1 z hzs; dsimp [lexGt] at *; omega),
      List.pairwise_cons.mpr ih⟩

private lemma list_eq_of_pairwise_lexGt {k : ℕ} :
    ∀ {l₁ l₂ : List (SchroederVertex k)},
      l₁.Pairwise lexGt → l₂.Pairwise lexGt → (∀ w, w ∈ l₁ ↔ w ∈ l₂) → l₁ = l₂
  | [], [], _, _, _ => rfl
  | [], y :: _, _, _, h => nomatch (h y).mpr List.mem_cons_self
  | x :: _, [], _, _, h => nomatch (h x).mp List.mem_cons_self
  | x :: xs, y :: ys, hp₁, hp₂, hmem => by
    rw [List.pairwise_cons] at hp₁ hp₂
    have hirr : ∀ z : SchroederVertex k, ¬ lexGt z z := by simp [lexGt]
    have hxy : x = y := by
      rcases List.mem_cons.mp ((hmem x).mp List.mem_cons_self) with h | hxs
      · exact h
      · rcases List.mem_cons.mp ((hmem y).mpr List.mem_cons_self) with h | hys
        · exact h.symm
        · have := hp₁.1 y hys; have := hp₂.1 x hxs; dsimp [lexGt] at *; omega
    subst hxy; congr 1
    refine list_eq_of_pairwise_lexGt hp₁.2 hp₂.2 fun w ↦
      ⟨fun hw ↦ (List.mem_cons.mp ((hmem w).mp (List.mem_cons_of_mem x hw))).elim
          (fun h ↦ (hirr x (h ▸ hp₁.1 w hw)).elim) id,
        fun hw ↦ (List.mem_cons.mp ((hmem w).mpr (List.mem_cons_of_mem x hw))).elim
          (fun h ↦ (hirr x (h ▸ hp₂.1 w hw)).elim) id⟩

/-- Two directed walks with the same endpoints in `SchroederVertex k` are equal whenever they
visit the same set of vertices. -/
theorem schroederWalk_eq_of_mem_vertices_iff {k : ℕ} {u v : SchroederVertex k}
    {p q : TauCeti.ArrowWalk (SchroederEdge k) u v}
    (h : ∀ w : SchroederVertex k, w ∈ p.vertices ↔ w ∈ q.vertices) : p = q :=
  TauCeti.ArrowWalk.vertices_injective
    (list_eq_of_pairwise_lexGt
      (isChain_to_pairwise_lexGt (@Quiver.Path.isChain_vertices _ ⟨SchroederEdge k⟩ _ _ p))
      (isChain_to_pairwise_lexGt (@Quiver.Path.isChain_vertices _ ⟨SchroederEdge k⟩ _ _ q)) h)

end WalkUniqueness

section BijectionAndWeight

private lemma id_bd {k : ℕ} (r : Fin k)
    (p : TauCeti.ArrowWalk (SchroederEdge k) (schroederSource k r)
      (schroederSink k ((1 : Equiv.Perm (Fin k)) r)))
    {a : ℤ} (hlo : -(r.val : ℤ) ≤ a) (hhi : a ≤ (r.val : ℤ) + 1) :
    -(r.val : ℤ) ≤ schroederColMin p a ∧ schroederColMin p a ≤ schroederColMax p a ∧
      schroederColMax p a ≤ a := by
  simpa [schroederSink_coe, Equiv.Perm.one_apply] using schroederColInterval_bounds p (a := a)
    (by rw [schroederSink_coe, Equiv.Perm.one_apply]; exact hlo)
    (by rw [schroederSource_coe]; exact hhi)

private lemma id_step {k : ℕ} (r : Fin k)
    (p : TauCeti.ArrowWalk (SchroederEdge k) (schroederSource k r)
      (schroederSink k ((1 : Equiv.Perm (Fin k)) r)))
    {a : ℤ} (hlo : -(r.val : ℤ) ≤ a) (hhi : a ≤ (r.val : ℤ)) :
    schroederColMin p (a + 1) - 1 ≤ schroederColMax p a ∧
      schroederColMax p a ≤ schroederColMin p (a + 1) := by
  have h := schroederColStep_bounds p (a := a + 1)
    (by rw [schroederSink_coe, Equiv.Perm.one_apply]; omega) (by rw [schroederSource_coe]; omega)
  rwa [show a + 1 - 1 = a by omega] at h

private lemma disj_col_lt {k : ℕ}
    {P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1}
    (hP : TauCeti.IsNonIntersecting P) (m : ℕ) (hm : m + 1 < k) {a : ℤ}
    (hlo : -(m : ℤ) ≤ a) (hhi : a ≤ (m : ℤ) + 1) :
    schroederColMax (P ⟨m + 1, hm⟩) a < schroederColMin (P ⟨m, by omega⟩) a := by
  have hdisj := hP (show (⟨m, by omega⟩ : Fin k) ≠ ⟨m + 1, hm⟩ by simp [Fin.ext_iff])
  have hcol := (areVertexDisjoint_iff_schroederColInterval
    (P ⟨m, by omega⟩) (P ⟨m + 1, hm⟩)).mp hdisj
  have := schroederColMax_source (P ⟨m, by omega⟩); rw [schroederSource_coe] at this
  have := id_bd ⟨m, by omega⟩ (P ⟨m, by omega⟩) (a := (m : ℤ) + 1) (by dsimp; omega) le_rfl
  have := id_bd ⟨m + 1, hm⟩ (P ⟨m + 1, hm⟩) (a := (m : ℤ) + 1) (by dsimp; omega) (by dsimp; omega)
  have := hcol ((m : ℤ) + 1) (by simp only [schroederSink_coe, Equiv.Perm.one_apply]; omega)
    (by simp only [schroederSource_coe]; omega)
  exact schroederColMax_lt_schroederColMin_of_disjoint hdisj (b := a) (a₀ := (m : ℤ) + 1)
    (by simp only [schroederSink_coe, Equiv.Perm.one_apply]; omega) hhi
    (by simp only [schroederSource_coe]; omega) (by dsimp only at *; omega)

private lemma colMin_le_add {k : ℕ}
    {P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1}
    (hP : TauCeti.IsNonIntersecting P) :
    ∀ (r : ℕ) (hr : r < k) (a : ℤ), 0 ≤ a → a ≤ (r : ℤ) + 1 →
      schroederColMin (P ⟨r, hr⟩) a + (r : ℤ) ≤ a
  | 0, hr, a, ha0, ha1 => by
    have := id_bd ⟨0, hr⟩ (P ⟨0, hr⟩) (by simpa using ha0) (by simpa using ha1)
    dsimp only at this; omega
  | m + 1, hr, a, ha0, ha1 => by
    rw [Nat.cast_add, Nat.cast_one]; by_cases ha_top : a = (m : ℤ) + 2
    · subst ha_top
      have hst := id_step ⟨m + 1, hr⟩ (P ⟨m + 1, hr⟩) (a := (m : ℤ) + 1)
        (by dsimp; omega) (by dsimp; omega)
      have := disj_col_lt hP m hr (a := (m : ℤ) + 1) (by omega) le_rfl
      have := colMin_le_add hP m (by omega) ((m : ℤ) + 1) (by omega) le_rfl
      rw [show (m : ℤ) + 1 + 1 = (m : ℤ) + 2 by omega] at hst; omega
    · have := disj_col_lt hP m hr (a := a) (by omega) (by omega)
      have := colMin_le_add hP m (by omega) a ha0 (by omega)
      have := id_bd ⟨m + 1, hr⟩ (P ⟨m + 1, hr⟩) (a := a) (by dsimp; omega) (by dsimp; omega); omega

private lemma colMax_le_add {k : ℕ}
    {P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1}
    (hP : TauCeti.IsNonIntersecting P) (r : Fin k) {a : ℤ}
    (hlo : 0 ≤ a) (hhi : a ≤ (r.val : ℤ)) : schroederColMax (P r) a + (r.val : ℤ) ≤ a := by
  rcases Nat.eq_zero_or_pos r.val with hr0 | hrpos
  · have := id_bd r (P r) (a := a) (by omega) (by omega); omega
  · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hrpos)
    have hm_lt : m + 1 < k := by have := r.isLt; omega
    have hr_eq : r = ⟨m + 1, hm_lt⟩ := Fin.ext (by omega); subst hr_eq
    change a ≤ ((m + 1 : ℕ) : ℤ) at hhi
    have := disj_col_lt hP m hm_lt (a := a) (by omega) (by omega)
    have := colMin_le_add hP m (by omega) a hlo (by omega)
    change schroederColMax (P ⟨m + 1, hm_lt⟩) a + ((m + 1 : ℕ) : ℤ) ≤ a; omega

private lemma col_flat_nonpos {k : ℕ}
    {P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1}
    (hP : TauCeti.IsNonIntersecting P) (r : Fin k) :
    ∀ (n : ℕ) (a : ℤ), a = -(n : ℤ) → -(r.val : ℤ) ≤ a →
      schroederColMin (P r) a = -(r.val : ℤ) ∧ schroederColMax (P r) a = -(r.val : ℤ)
  | 0, a, ha, _ => by
    have haz : a = 0 := by simpa using ha
    subst haz; have := id_bd r (P r) (a := 0) (by omega) (by omega)
    have := colMax_le_add hP r (a := 0) le_rfl (by omega); omega
  | n + 1, a, ha, hlo => by
    have := col_flat_nonpos hP r n (a + 1) (by omega) (by omega)
    have := id_bd r (P r) (a := a) hlo (by omega); have := id_step r (P r) (a := a) hlo (by omega)
    omega

private def toProfile {k : ℕ}
    (P : { P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1 //
      TauCeti.IsNonIntersecting P }) : SchroederColumnHeights k where
  s r a := (schroederColMin (P.val r) ((a.val : ℤ) + 1) + (r.val : ℤ)).toNat
  t r a := (schroederColMax (P.val r) (a.val : ℤ) + (r.val : ℤ)).toNat
  s_le r a := by
    have := colMin_le_add P.property r.val r.isLt ((a.val : ℤ) + 1) (by omega)
      (by have := a.isLt; omega)
    simp only [Fin.eta] at this; exact Int.toNat_le.mpr (by omega)
  t_le r a := by
    have := colMax_le_add P.property r (a := (a.val : ℤ)) (by omega) (by have := a.isLt; omega)
    exact Int.toNat_le.mpr (by omega)
  t_le_s r a := by
    have := id_step r (P.val r) (a := (a.val : ℤ)) (by omega) (by have := a.isLt; omega)
    exact Int.toNat_le_toNat (by omega)
  s_le_t_succ r a := by
    have hs := id_step r (P.val r) (a := (a.val : ℤ)) (by omega) (by have := a.isLt; omega)
    have hb1 := id_bd r (P.val r) (a := (a.val : ℤ) + 1) (by omega) (by have := a.isLt; omega)
    have hb0 := id_bd r (P.val r) (a := (a.val : ℤ)) (by omega) (by have := a.isLt; omega)
    rw [Int.toNat_le, Nat.cast_add, Nat.cast_one, Int.toNat_of_nonneg (by omega)]
    omega
  intra_mono r a := by
    have := id_bd r (P.val r) (a := (a.val : ℤ) + 1) (by omega) (by have := a.isLt; omega)
    simp only [Fin.val_castSucc, Fin.val_succ, Nat.cast_add, Nat.cast_one]
    exact Int.toNat_le_toNat (by omega)
  inter_mono r a := by
    have hlt := disj_col_lt P.property r.val (by omega) (a := (a.val : ℤ) + 1) (by omega)
      (by have := a.isLt; omega)
    simp only [Fin.val_succ, Nat.cast_add, Nat.cast_one]; exact Int.toNat_le_toNat (by omega)

private def pMin {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (a : ℤ) : ℤ :=
  if _ : 1 ≤ a ∧ a ≤ (r.val : ℤ) + 1 then (P.s r ⟨(a - 1).toNat, by omega⟩ : ℤ) - (r.val : ℤ)
  else -(r.val : ℤ)

private def pMax {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (a : ℤ) : ℤ :=
  if _ : 0 ≤ a ∧ a ≤ (r.val : ℤ) then (P.t r ⟨a.toNat, by omega⟩ : ℤ) - (r.val : ℤ)
  else if a = (r.val : ℤ) + 1 then (r.val : ℤ) + 1 else -(r.val : ℤ)

private lemma pCol_bd {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) {a : ℤ}
    (hlo : -(r.val : ℤ) ≤ a) (hhi : a ≤ (r.val : ℤ) + 1) :
    -(r.val : ℤ) ≤ pMin P r a ∧ pMin P r a ≤ pMax P r a ∧ pMax P r a ≤ a := by
  dsimp only [pMin, pMax]; split_ifs
  · have hmono := P.intra_mono r ⟨(a - 1).toNat, by omega⟩; have := P.t_le r ⟨a.toNat, by omega⟩
    have : P.s r ⟨(a - 1).toNat, by omega⟩ ≤ P.t r ⟨a.toNat, by omega⟩ := by
      simpa [show (⟨a.toNat, by omega⟩ : Fin (r.val + 1)) =
        (⟨(a - 1).toNat, by omega⟩ : Fin r.val).succ by ext; simp; omega] using hmono
    omega
  · have := P.s_le r ⟨(a - 1).toNat, by omega⟩; omega
  · omega
  · have := P.t_le r ⟨a.toNat, by omega⟩; omega
  all_goals omega

private lemma pStep_bd {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) {a : ℤ}
    (_hlo : -(r.val : ℤ) ≤ a) (hhi : a ≤ (r.val : ℤ)) :
    pMin P r (a + 1) - 1 ≤ pMax P r a ∧ pMax P r a ≤ pMin P r (a + 1) := by
  dsimp only [pMin, pMax]; split_ifs
  · have := P.t_le_s r ⟨a.toNat, by omega⟩; have := P.s_le_t_succ r ⟨a.toNat, by omega⟩
    rw [show (⟨(a + 1 - 1).toNat, by omega⟩ : Fin (r.val + 1)) = ⟨a.toNat, by omega⟩ by ext; simp]
    omega
  all_goals omega

private def vertDesc {k : ℕ} : ∀ (n : ℕ) (u v : SchroederVertex k),
    u.val.1 = v.val.1 → v.val.2 ≤ u.val.2 → (u.val.2 - v.val.2).toNat = n →
    TauCeti.ArrowWalk (SchroederEdge k) u v
  | 0, u, v, ha, hc, h0 =>
    TauCeti.ArrowWalk.castTarget (SchroederVertex.ext (Prod.ext ha (by omega))) (.nil u)
  | m + 1, u, v, ha, hc, hm =>
    let w : SchroederVertex k :=
      ⟨(v.val.1, v.val.2 + 1), by have := u.property; have := v.property; omega⟩
    TauCeti.ArrowWalk.cons (Q := SchroederEdge k)
      (vertDesc m u w ha (by dsimp [w]; omega) (by dsimp [w]; omega))
      (⟨Or.inl (Prod.ext rfl (by dsimp [w]; omega))⟩ : SchroederEdge k w v)

private lemma mem_vertDesc {k : ℕ} : ∀ (n : ℕ) (u v : SchroederVertex k)
    (ha : u.val.1 = v.val.1) (hc : v.val.2 ≤ u.val.2) (hn : (u.val.2 - v.val.2).toNat = n)
    (w : SchroederVertex k),
    w ∈ (vertDesc n u v ha hc hn).vertices ↔
      w.val.1 = u.val.1 ∧ v.val.2 ≤ w.val.2 ∧ w.val.2 ≤ u.val.2
  | 0, u, v, ha, hc, h0, w => by
    dsimp only [vertDesc]; rw [TauCeti.ArrowWalk.vertices_castTarget,
      TauCeti.ArrowWalk.vertices_nil, List.mem_singleton, SchroederVertex.ext_iff, Prod.ext_iff]
    omega
  | m + 1, u, v, ha, hc, hm, w => by
    let w' : SchroederVertex k :=
      ⟨(v.val.1, v.val.2 + 1), by have := u.property; have := v.property; omega⟩
    let e : SchroederEdge k w' v := ⟨Or.inl (Prod.ext rfl (by dsimp [w']; omega))⟩
    change w ∈ (TauCeti.ArrowWalk.cons (Q := SchroederEdge k)
      (vertDesc m u w' ha (by dsimp [w']; omega) (by dsimp [w']; omega)) e).vertices ↔ _
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append, List.mem_singleton,
      mem_vertDesc m u w' ha _ _ w, SchroederVertex.ext_iff, Prod.ext_iff]; dsimp only [w']; omega

private lemma pw_vertDesc {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ} :
    ∀ (n : ℕ) (u v : SchroederVertex k) (ha : u.val.1 = v.val.1) (hc : v.val.2 ≤ u.val.2)
      (hn : (u.val.2 - v.val.2).toNat = n),
      TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (vertDesc n u v ha hc hn) =
        ∏ y ∈ Finset.Ico (u.val.1 - u.val.2).toNat (u.val.1 - v.val.2).toNat,
          schroederU y₀ y₁ y₂ y₃ y
  | 0, u, v, ha, hc, h0 => by
    dsimp only [vertDesc]; rw [TauCeti.pathWeight_castTarget, TauCeti.pathWeight_nil,
      show (u.val.1 - u.val.2).toNat = (u.val.1 - v.val.2).toNat by omega,
      Finset.Ico_self, Finset.prod_empty]
  | m + 1, u, v, ha, hc, hm => by
    let w : SchroederVertex k :=
      ⟨(v.val.1, v.val.2 + 1), by have := u.property; have := v.property; omega⟩
    let e : SchroederEdge k w v := ⟨Or.inl (Prod.ext rfl (by dsimp [w]; omega))⟩
    have hhi_le : (u.val.1 - u.val.2).toNat ≤ (u.val.1 - (v.val.2 + 1)).toNat := by omega
    change TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (TauCeti.ArrowWalk.cons
      (Q := SchroederEdge k) (vertDesc m u w ha (by dsimp [w]; omega) (by dsimp [w]; omega)) e) = _
    rw [TauCeti.pathWeight_cons, pw_vertDesc y₀ y₁ y₂ y₃ m u w,
      schroederEdgeWeight_up y₀ y₁ y₂ y₃ e (Prod.ext rfl (by dsimp [w]; omega))]
    dsimp only [w]; have hu := u.property; have hv := v.property
    rw [← ha, ← Finset.prod_Ico_succ_top hhi_le,
      show (u.val.1 - (v.val.2 + 1)).toNat + 1 = (u.val.1 - v.val.2).toNat by omega]

private def colV {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (m : ℕ)
    (_hm : m ≤ 2 * r.val + 1) (top : Bool) : SchroederVertex k :=
  ⟨((r.val : ℤ) + 1 - m,
      if top then pMax P r ((r.val : ℤ) + 1 - m) else pMin P r ((r.val : ℤ) + 1 - m)),
    by have := pCol_bd P r (a := (r.val : ℤ) + 1 - m) (by omega) (by omega); have := r.isLt
       split_ifs <;> omega⟩

private noncomputable def stepEdge {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (m : ℕ)
    (hm : m + 1 ≤ 2 * r.val + 1) :
    SchroederEdge k (colV P r m (by omega) false) (colV P r (m + 1) hm true) :=
  let a : ℤ := (r.val : ℤ) + 1 - (m + 1 : ℕ)
  have hstep := pStep_bd P r (a := a) (by dsimp [a]; omega) (by dsimp [a]; omega)
  have ha1 : (r.val : ℤ) + 1 - (m : ℕ) = a + 1 := by dsimp [a]; omega
  if hflat : pMax P r a = pMin P r (a + 1) then
    ⟨Or.inr (Or.inl (Prod.ext (by change a = (r.val : ℤ) + 1 - ↑m - 1; dsimp [a]; omega)
      (by change pMax P r a = pMin P r ((r.val : ℤ) + 1 - ↑m); rw [ha1, hflat])))⟩
  else
    ⟨Or.inr (Or.inr (Prod.ext (by change a = (r.val : ℤ) + 1 - ↑m - 1; dsimp [a]; omega) (by
      change pMax P r a = pMin P r ((r.val : ℤ) + 1 - ↑m) - 1
      have := hstep.1; have := lt_of_le_of_ne hstep.2 hflat; rw [ha1]; omega)))⟩

private noncomputable def colWalk {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (m : ℕ)
    (hm : m ≤ 2 * r.val + 1) :
    TauCeti.ArrowWalk (SchroederEdge k) (schroederSource k r) (colV P r m hm false) :=
  match m with
  | 0 => have hbd := pCol_bd P r (a := (r.val : ℤ) + 1) (by omega) le_rfl
    vertDesc _ (schroederSource k r) (colV P r 0 hm false)
      (by rw [schroederSource_coe]; change _ = (r.val : ℤ) + 1 - (0 : ℕ); omega)
      (by rw [schroederSource_coe]; exact hbd.2.1.trans hbd.2.2) rfl
  | m + 1 =>
    have hbd := pCol_bd P r (a := (r.val : ℤ) + 1 - (m + 1 : ℕ)) (by omega) (by omega)
    (TauCeti.ArrowWalk.cons (Q := SchroederEdge k)
      (colWalk P r m (by omega)) (stepEdge P r m hm)).comp
      (vertDesc _ (colV P r (m + 1) hm true) (colV P r (m + 1) hm false) rfl hbd.2.1 rfl)

private lemma mem_colWalk {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) :
    ∀ (m : ℕ) (hm : m ≤ 2 * r.val + 1) (w : SchroederVertex k),
      w ∈ (colWalk P r m hm).vertices ↔ (r.val : ℤ) + 1 - m ≤ w.val.1 ∧
        w.val.1 ≤ (r.val : ℤ) + 1 ∧ pMin P r w.val.1 ≤ w.val.2 ∧ w.val.2 ≤ pMax P r w.val.1
  | 0, hm, w => by
    have htop : pMax P r ((r.val : ℤ) + 1) = (r.val : ℤ) + 1 := by
      dsimp only [pMax]; split_ifs <;> omega
    dsimp only [colWalk]
    rw [mem_vertDesc _ (schroederSource k r) (colV P r 0 hm false) _ _ _ w, schroederSource_coe]
    change w.val.1 = (r.val : ℤ) + 1 ∧ pMin P r ((r.val : ℤ) + 1 - ↑0) ≤ w.val.2 ∧ _ ↔ _
    simp only [Nat.cast_zero, sub_zero]
    exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨by omega, by omega, by rwa [h1], by rwa [h1, htop]⟩,
      fun ⟨h1, _, h3, h4⟩ ↦ by
        have hwa : w.val.1 = (r.val : ℤ) + 1 := by omega
        exact ⟨hwa, by rwa [← hwa], by rw [hwa] at h4; exact h4.trans_eq htop⟩⟩
  | m + 1, hm, w => by
    dsimp only [colWalk]
    have hbd := pCol_bd P r (a := (r.val : ℤ) + 1 - (m + 1 : ℕ)) (by omega) (by omega)
    rw [TauCeti.ArrowWalk.vertices_comp, TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
      List.dropLast_append_of_ne_nil (by simp), List.dropLast_singleton, List.append_nil,
      List.mem_append, mem_colWalk P r m (by omega) w,
      mem_vertDesc _ (colV P r (m + 1) hm true) (colV P r (m + 1) hm false) rfl hbd.2.1 rfl w]
    change _ ∨ (w.val.1 = (r.val : ℤ) + 1 - ↑(m + 1) ∧
      pMin P r _ ≤ w.val.2 ∧ w.val.2 ≤ pMax P r _) ↔ _
    refine ⟨fun h ↦ h.elim (fun ⟨h1, h2, h3, h4⟩ ↦ ⟨by omega, h2, h3, h4⟩)
        (fun ⟨h1, h2, h3⟩ ↦ ⟨by omega, by omega, by rwa [h1], by rwa [h1]⟩),
      fun ⟨h1, h2, h3, h4⟩ ↦ by
        by_cases hw : w.val.1 = (r.val : ℤ) + 1 - (m + 1 : ℕ)
        · exact Or.inr ⟨hw, by rwa [← hw], by rwa [← hw]⟩
        · exact Or.inl ⟨by omega, h2, h3, h4⟩⟩

private noncomputable def walkOfProf {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) :
    TauCeti.ArrowWalk (SchroederEdge k) (schroederSource k r) (schroederSink k r) :=
  TauCeti.ArrowWalk.castTarget (SchroederVertex.ext (by
    change ((r.val : ℤ) + 1 - ↑(2 * r.val + 1), pMin P r ((r.val : ℤ) + 1 - ↑(2 * r.val + 1))) = _
    rw [schroederSink_coe]; dsimp only [pMin]; split_ifs <;> exact Prod.ext (by omega) (by omega)))
    (colWalk P r (2 * r.val + 1) le_rfl)

private lemma mem_walkOfProf {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k)
    (w : SchroederVertex k) :
    w ∈ (walkOfProf P r).vertices ↔ -(r.val : ℤ) ≤ w.val.1 ∧
      w.val.1 ≤ (r.val : ℤ) + 1 ∧ pMin P r w.val.1 ≤ w.val.2 ∧ w.val.2 ≤ pMax P r w.val.1 := by
  dsimp only [walkOfProf]; rw [TauCeti.ArrowWalk.vertices_castTarget, mem_colWalk,
    show (r.val : ℤ) + 1 - ((2 * r.val + 1 : ℕ) : ℤ) = -(r.val : ℤ) by omega]

private lemma pMin_lt_inter {k : ℕ} (P : SchroederColumnHeights k)
    (r₁ : Fin k) {a : ℤ} (hlo : -(r₁.val : ℤ) ≤ a) (hhi : a ≤ (r₁.val : ℤ) + 1) :
    ∀ (d : ℕ) (hr₂ : r₁.val + d + 1 < k), pMax P ⟨r₁.val + d + 1, hr₂⟩ a < pMin P r₁ a
  | 0, hr₂ => by
    dsimp only [pMin, pMax]; split_ifs
    · have hmono := P.inter_mono ⟨r₁.val, by omega⟩ ⟨(a - 1).toNat, by simp; omega⟩
      have hle : P.t ⟨r₁.val + 1, hr₂⟩ ⟨a.toNat, by simp; omega⟩ ≤
          P.s r₁ ⟨(a - 1).toNat, by simp; omega⟩ := by
        simpa [show (⟨a.toNat, by simp; omega⟩ : Fin ((r₁.val + 1) + 1)) =
          (⟨(a - 1).toNat, by simp; omega⟩ : Fin (r₁.val + 1)).succ by ext; simp; omega, Fin.eta]
          using hmono
      change (P.t ⟨r₁.val + 1, hr₂⟩ ⟨a.toNat, _⟩ : ℤ) - ↑(r₁.val + 1) <
        (P.s r₁ ⟨(a - 1).toNat, _⟩ : ℤ) - ↑r₁.val; dsimp only at hle; omega
    · have ht0 := P.t_le ⟨r₁.val + 1, hr₂⟩ ⟨a.toNat, by simp; omega⟩
      change (P.t ⟨r₁.val + 1, hr₂⟩ ⟨a.toNat, _⟩ : ℤ) - ↑(r₁.val + 1) < -↑r₁.val
      dsimp at ht0; omega
    all_goals omega
  | d + 1, hr₂ => by
    have hlt1 := pMin_lt_inter P r₁ hlo hhi d (by omega)
    have hlt2 := pMin_lt_inter P ⟨r₁.val + d + 1, by omega⟩
      (by change -((r₁.val + d + 1 : ℕ) : ℤ) ≤ a; omega)
      (by change a ≤ ((r₁.val + d + 1 : ℕ) : ℤ) + 1; omega)
      0 (by simpa [Nat.add_assoc] using hr₂)
    have hle := (pCol_bd P ⟨r₁.val + d + 1, by omega⟩ (a := a)
      (by dsimp; omega) (by dsimp; omega)).2.1
    change pMax P ⟨r₁.val + (d + 1) + 1, hr₂⟩ a < pMin P ⟨r₁.val + d + 1, by omega⟩ a at hlt2
    exact (hlt2.trans_le hle).trans hlt1

private lemma pExt_eq_walk {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k)
    (x : ℤ) (hx1 : -(r.val : ℤ) ≤ x) (hx2 : x ≤ (r.val : ℤ) + 1) :
    schroederColMin (walkOfProf P r) x = pMin P r x ∧
      schroederColMax (walkOfProf P r) x = pMax P r x := by
  have hbd := schroederColInterval_bounds (walkOfProf P r) (a := x)
    (by rw [schroederSink_coe]; exact hx1) (by rw [schroederSource_coe]; exact hx2)
  rw [schroederSink_coe] at hbd; have hpbd := pCol_bd P r hx1 hx2; have hr := r.isLt
  have hiff : ∀ (y : ℤ), -(k : ℤ) ≤ y → y ≤ x → (pMin P r x ≤ y ∧ y ≤ pMax P r x ↔
      schroederColMin (walkOfProf P r) x ≤ y ∧ y ≤ schroederColMax (walkOfProf P r) x) :=
    fun y hy1 hy2 ↦ by
      have h2 := mem_vertices_iff_schroederColInterval (walkOfProf P r) ⟨(x, y), by omega⟩
      rw [schroederSink_coe, schroederSource_coe] at h2
      have hmp := (mem_walkOfProf P r ⟨(x, y), by omega⟩).symm.trans h2; dsimp only at hmp
      exact ⟨fun hy ↦ (hmp.mp ⟨hx1, hx2, hy⟩).2.2, fun hy ↦ (hmp.mpr ⟨hx1, hx2, hy⟩).2.2⟩
  have := (hiff _ (by omega) (by omega)).mpr ⟨le_rfl, hbd.2.1⟩
  have := (hiff _ (by omega) (by omega)).mpr ⟨hbd.2.1, le_rfl⟩
  have := (hiff _ (by omega) (by omega)).mp ⟨le_rfl, hpbd.2.1⟩
  have := (hiff _ (by omega) (by omega)).mp ⟨hpbd.2.1, le_rfl⟩; omega

/-- Explicit bijection between non-intersecting identity `k`-tuples of Large Schröder paths in
`SchroederVertex k` and `SchroederColumnHeights k`. -/
noncomputable def nonIntersectingSchroederEquiv (k : ℕ) :
    { P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1 //
      TauCeti.IsNonIntersecting P } ≃ SchroederColumnHeights k where
  toFun := toProfile
  invFun P :=
    ⟨fun r ↦ TauCeti.ArrowWalk.castTarget
        (congrArg (schroederSink k) (Equiv.Perm.one_apply r).symm) (walkOfProf P r), by
      rw [TauCeti.isNonIntersecting_iff_forall_lt]; intro i j hij
      rw [TauCeti.areVertexDisjoint_iff]; intro w hwi hwj
      rw [TauCeti.ArrowWalk.vertices_castTarget, mem_walkOfProf] at hwi hwj
      obtain ⟨d, hd⟩ : ∃ d : ℕ, j.val = i.val + d + 1 :=
        ⟨j.val - i.val - 1, by have := Fin.lt_def.mp hij; omega⟩
      have hj_eq : j = ⟨i.val + d + 1, by rw [← hd]; exact j.isLt⟩ := Fin.ext hd
      have hlt := pMin_lt_inter P i hwi.1 hwi.2.1 d (by rw [← hd]; exact j.isLt)
      rw [← hj_eq] at hlt; omega⟩
  left_inv P := by
    apply Subtype.ext; ext1 r; refine schroederWalk_eq_of_mem_vertices_iff fun w ↦ ?_
    rw [TauCeti.ArrowWalk.vertices_castTarget, mem_walkOfProf,
      mem_vertices_iff_schroederColInterval, schroederSource_coe]
    have hlo_sink : (schroederSink k ((1 : Equiv.Perm (Fin k)) r)).val.1 = -(r.val : ℤ) := by
      rw [Equiv.Perm.one_apply, schroederSink_coe]
    rw [hlo_sink]
    have hflat : -(r.val : ℤ) ≤ w.val.1 → w.val.1 ≤ (r.val : ℤ) + 1 →
        pMin (toProfile P) r w.val.1 = schroederColMin (P.val r) w.val.1 ∧
        pMax (toProfile P) r w.val.1 = schroederColMax (P.val r) w.val.1 := by
      intro hlo hhi; have hbd := id_bd r (P.val r) hlo hhi; refine ⟨?_, ?_⟩
      · dsimp only [pMin, toProfile, SchroederColumnHeights.s]; split_ifs
        · have := colMin_le_add P.property r.val r.isLt w.val.1 (by omega) hhi
          have heq : ((w.val.1 - 1).toNat : ℤ) + 1 = w.val.1 := by omega
          simp only [Fin.eta, heq] at *; omega
        · exact (col_flat_nonpos P.property r (-w.val.1).toNat w.val.1 (by omega) hlo).1.symm
      · dsimp only [pMax, toProfile, SchroederColumnHeights.t]; split_ifs with h1 h2
        · have := colMax_le_add P.property r h1.1 h1.2
          have heq : (w.val.1.toNat : ℤ) = w.val.1 := by omega
          simp only [heq]; omega
        · have hsrc := schroederColMax_source (P.val r); rw [schroederSource_coe] at hsrc
          rw [h2]; exact hsrc.symm
        · exact (col_flat_nonpos P.property r (-w.val.1).toNat w.val.1 (by omega) hlo).2.symm
    exact ⟨fun ⟨h1, h2, h3, h4⟩ ↦ let ⟨e1, e2⟩ := hflat h1 h2; ⟨h1, h2, e1 ▸ h3, e2 ▸ h4⟩,
      fun ⟨h1, h2, h3, h4⟩ ↦ let ⟨e1, e2⟩ := hflat h1 h2; ⟨h1, h2, e1.symm ▸ h3, e2.symm ▸ h4⟩⟩
  right_inv P := by
    have hcm : ∀ {u v₁ v₂ : SchroederVertex k} (h : v₁ = v₂)
        (p : TauCeti.ArrowWalk (SchroederEdge k) u v₁) (a : ℤ),
        schroederColMin (TauCeti.ArrowWalk.castTarget h p) a = schroederColMin p a :=
      fun h _ _ ↦ by subst h; rfl
    have hcM : ∀ {u v₁ v₂ : SchroederVertex k} (h : v₁ = v₂)
        (p : TauCeti.ArrowWalk (SchroederEdge k) u v₁) (a : ℤ),
        schroederColMax (TauCeti.ArrowWalk.castTarget h p) a = schroederColMax p a :=
      fun h _ _ ↦ by subst h; rfl
    ext r a
    · dsimp only [toProfile, SchroederColumnHeights.s]
      rw [hcm, (pExt_eq_walk P r ((a.val : ℤ) + 1) (by omega) (by have := a.isLt; omega)).1]
      dsimp only [pMin]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by have := a.isLt; omega⟩),
        show (⟨((a.val : ℤ) + 1 - 1).toNat, by omega⟩ : Fin (r.val + 1)) = a by ext; simp,
        show (P.s r a : ℤ) - (r.val : ℤ) + (r.val : ℤ) = (P.s r a : ℤ) by omega]
      exact Int.toNat_natCast _
    · dsimp only [toProfile, SchroederColumnHeights.t]
      rw [hcM, (pExt_eq_walk P r (a.val : ℤ) (by omega) (by have := a.isLt; omega)).2]
      dsimp only [pMax]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by have := a.isLt; omega⟩),
        show (⟨(a.val : ℤ).toNat, by omega⟩ : Fin (r.val + 1)) = a by ext; simp,
        show (P.t r a : ℤ) - (r.val : ℤ) + (r.val : ℤ) = (P.t r a : ℤ) by omega]
      exact Int.toNat_natCast _

@[simp] theorem nonIntersectingSchroederEquiv_apply_s {k : ℕ}
    (P : { P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1 //
      TauCeti.IsNonIntersecting P }) (r : Fin k) (a : Fin (r.val + 1)) :
    (nonIntersectingSchroederEquiv k P).s r a =
      (schroederColMin (P.val r) ((a.val : ℤ) + 1) + (r.val : ℤ)).toNat := by
  simp [nonIntersectingSchroederEquiv, toProfile]

@[simp] theorem nonIntersectingSchroederEquiv_apply_t {k : ℕ}
    (P : { P : TauCeti.PathTuple (SchroederEdge k) (schroederSource k) (schroederSink k) 1 //
      TauCeti.IsNonIntersecting P }) (r : Fin k) (a : Fin (r.val + 1)) :
    (nonIntersectingSchroederEquiv k P).t r a =
      (schroederColMax (P.val r) (a.val : ℤ) + (r.val : ℤ)).toNat := by
  simp [nonIntersectingSchroederEquiv, toProfile]

private def colBot {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) (j : ℕ) : ℕ :=
  if _ : 0 < j ∧ j ≤ r.val + 1 then r.val + j - P.s r ⟨j - 1, by omega⟩ else r.val

private lemma pw_colWalk_zero {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (P : SchroederColumnHeights k) (r : Fin k) :
    TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r 0 (Nat.zero_le _)) =
      ∏ y ∈ Finset.range (colBot P r (r.val + 1)), schroederU y₀ y₁ y₂ y₃ y := by
  dsimp only [colWalk]
  rw [pw_vertDesc y₀ y₁ y₂ y₃ _ (schroederSource k r) (colV P r 0 _ false), schroederSource_coe]
  change ∏ y ∈ Finset.Ico ((r.val : ℤ) + 1 - ((r.val : ℤ) + 1)).toNat
    ((r.val : ℤ) + 1 - pMin P r ((r.val : ℤ) + 1)).toNat, _ = _
  dsimp only [pMin]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, le_rfl⟩),
    show (⟨((r.val : ℤ) + 1 - 1).toNat, by omega⟩ : Fin (r.val + 1)) = ⟨r.val, by omega⟩ by
      ext; simp,
    show ((r.val : ℤ) + 1 - ((r.val : ℤ) + 1)).toNat = 0 by omega, Nat.Ico_zero_eq_range]
  have hs := P.s_le r ⟨r.val, by omega⟩
  have hbot : colBot P r (r.val + 1) = r.val + (r.val + 1) - P.s r ⟨r.val, by omega⟩ := by
    dsimp only [colBot]; rw [dite_eq_left_of_eq_true (eq_true ⟨Nat.succ_pos _, le_rfl⟩),
      show (⟨r.val + 1 - 1, by omega⟩ : Fin (r.val + 1)) = ⟨r.val, by omega⟩ by ext; simp]
  rw [hbot]; congr 2; dsimp only at hs; omega

private lemma pw_colWalk_ge {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (P : SchroederColumnHeights k) (r : Fin k) :
    ∀ (m : ℕ) (_hm1 : r.val + 1 ≤ m) (hm2 : m ≤ 2 * r.val + 1),
      TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r m hm2) =
        TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r (r.val + 1) (by omega))
  | 0, hm1, _ => by omega
  | m + 1, hm1, hm2 => by
    rcases eq_or_lt_of_le hm1 with h | h
    · exact (show m = r.val by omega) ▸ rfl
    · have hbd := pCol_bd P r (a := (r.val : ℤ) + 1 - (m + 1 : ℕ)) (by omega) (by omega)
      dsimp only [colWalk]; rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_cons, pw_vertDesc y₀ y₁
        y₂ y₃ _ (colV P r (m + 1) hm2 true) (colV P r (m + 1) hm2 false) rfl hbd.2.1 rfl]
      have hmc : pMin P r ((r.val : ℤ) + 1 - ↑(m + 1)) = -(r.val : ℤ) := by
        dsimp [pMin]; split_ifs <;> omega
      have hMc : pMax P r ((r.val : ℤ) + 1 - ↑(m + 1)) = -(r.val : ℤ) := by
        dsimp [pMax]; split_ifs <;> omega
      have hmp : pMin P r ((r.val : ℤ) + 1 - ↑m) = -(r.val : ℤ) := by
        dsimp [pMin]; split_ifs <;> omega
      rw [schroederEdgeWeight_down _ _ _ _ _ (by
        change ((r.val : ℤ) + 1 - ↑(m + 1), pMax P r _) = ((r.val : ℤ) + 1 - ↑m - 1, pMin P r _)
        rw [hMc, hmp]; exact Prod.ext (by omega) rfl), mul_one]
      change _ * ∏ y ∈ Finset.Ico ((r.val : ℤ) + 1 - ↑(m + 1) - pMax P r _).toNat
        ((r.val : ℤ) + 1 - ↑(m + 1) - pMin P r _).toNat, _ = _
      rw [hMc, hmc, Finset.Ico_self, Finset.prod_empty, mul_one]
      exact pw_colWalk_ge y₀ y₁ y₂ y₃ P r m (by omega) (by omega)

private lemma pw_colWalk_step {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F) {k : ℕ}
    (P : SchroederColumnHeights k) (r : Fin k) (m : ℕ) (hm : m ≤ r.val) :
    TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r (m + 1) (by omega)) =
      TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r m (by omega)) *
        ((if P.t r ⟨r.val - m, by omega⟩ = P.s r ⟨r.val - m, by omega⟩ then (1 : F)
          else schroederE y₀ y₁ y₂ y₃ (r.val + (r.val - m + 1) - P.s r ⟨r.val - m, by omega⟩)) *
          ∏ y ∈ Finset.Ico (r.val + (r.val - m) - P.t r ⟨r.val - m, by omega⟩)
              (colBot P r (r.val - m)),
            schroederU y₀ y₁ y₂ y₃ y) := by
  have hbd := pCol_bd P r (a := (r.val : ℤ) + 1 - (m + 1 : ℕ)) (by omega) (by omega)
  dsimp only [colWalk]; rw [TauCeti.pathWeight_comp, TauCeti.pathWeight_cons,
    pw_vertDesc y₀ y₁ y₂ y₃ _ (colV P r (m + 1) _ true) (colV P r (m + 1) _ false) rfl hbd.2.1 rfl]
  have hmp : pMin P r ((r.val : ℤ) + 1 - (m : ℕ)) =
      (P.s r ⟨r.val - m, by omega⟩ : ℤ) - (r.val : ℤ) := by
    dsimp only [pMin]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
      show (⟨((r.val : ℤ) + 1 - (m : ℕ) - 1).toNat, by omega⟩ : Fin (r.val + 1)) =
        ⟨r.val - m, by omega⟩ by ext; simp; omega]
  have hMc : pMax P r ((r.val : ℤ) + 1 - ↑(m + 1)) =
      (P.t r ⟨r.val - m, by omega⟩ : ℤ) - (r.val : ℤ) := by
    dsimp only [pMax]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
      show (⟨((r.val : ℤ) + 1 - ↑(m + 1)).toNat, by omega⟩ : Fin (r.val + 1)) =
        ⟨r.val - m, by omega⟩ by ext; simp]
  have hmc : pMin P r ((r.val : ℤ) + 1 - ↑(m + 1)) =
      if m = r.val then -(r.val : ℤ) else (P.s r ⟨r.val - m - 1, by omega⟩ : ℤ) - (r.val : ℤ) := by
    by_cases hmr : m = r.val
    · subst hmr; dsimp only [pMin]; rw [dite_eq_right_of_eq_false (eq_false fun h ↦ by omega)]; simp
    · dsimp only [pMin]; rw [dite_eq_left_of_eq_true (eq_true ⟨by omega, by omega⟩),
        show (⟨((r.val : ℤ) + 1 - ↑(m + 1) - 1).toNat, by omega⟩ : Fin (r.val + 1)) =
          ⟨r.val - m - 1, by omega⟩ by ext; simp, ite_eq_right_iff.mpr fun h ↦ absurd h hmr]
  have := P.t_le r ⟨r.val - m, by omega⟩; have := P.t_le_s r ⟨r.val - m, by omega⟩
  have := P.s_le_t_succ r ⟨r.val - m, by omega⟩
  have htop : ((colV P r (m + 1) (by omega) true).val.1 -
      (colV P r (m + 1) (by omega) true).val.2).toNat =
      r.val + (r.val - m) - P.t r ⟨r.val - m, by omega⟩ := by
    change ((r.val : ℤ) + 1 - ↑(m + 1) - pMax P r _).toNat = _; rw [hMc]; omega
  have hbot : ((colV P r (m + 1) (by omega) true).val.1 -
      (colV P r (m + 1) (by omega) false).val.2).toNat = colBot P r (r.val - m) := by
    change ((r.val : ℤ) + 1 - ↑(m + 1) - pMin P r _).toNat = _; rw [hmc]; dsimp only [colBot]
    split_ifs
    · omega
    · omega
    · omega
    · have := P.s_le r ⟨r.val - m - 1, by omega⟩; omega
  rw [htop, hbot, mul_assoc]; congr 2
  by_cases heq : P.t r ⟨r.val - m, by omega⟩ = P.s r ⟨r.val - m, by omega⟩
  · simp only [heq, ↓reduceIte]; exact schroederEdgeWeight_down _ _ _ _ _ (by
      change ((r.val : ℤ) + 1 - ↑(m + 1), pMax P r _) = ((r.val : ℤ) + 1 - ↑m - 1, pMin P r _)
      rw [hMc, hmp, heq]; exact Prod.ext (by omega) rfl)
  · simp only [heq, ↓reduceIte]; rw [schroederEdgeWeight_flat _ _ _ _ _ (by
      change ((r.val : ℤ) + 1 - ↑(m + 1), pMax P r _) = ((r.val : ℤ) + 1 - ↑m - 1, pMin P r _ - 1)
      rw [hMc, hmp]; exact Prod.ext (by omega) (by omega))]
    change schroederE y₀ y₁ y₂ y₃ ((r.val : ℤ) + 1 - ↑m - pMin P r _).toNat = _
    rw [hmp]; congr 1; omega

private lemma ico_tele {F : Type*} [Field F] (y₀ y₁ y₂ y₃ : F)
    (r j t s bot : ℕ) (_ht : t ≤ j) (hts : t ≤ s) (hst : s ≤ t + 1) (hbot : r + j - t ≤ bot) :
    (∏ y ∈ Finset.range (r + j + 1 - s), schroederU y₀ y₁ y₂ y₃ y) *
        ((if t = s then (1 : F) else schroederE y₀ y₁ y₂ y₃ (r + j + 1 - s)) *
          ∏ y ∈ Finset.Ico (r + j - t) bot, schroederU y₀ y₁ y₂ y₃ y) =
      (∏ y ∈ Finset.range bot, schroederU y₀ y₁ y₂ y₃ y) * schroederU y₀ y₁ y₂ y₃ (r + j - t) *
        (if t = s then (1 : F) else if Even (r + j - t) then y₁ else y₀) := by
  by_cases heq : t = s
  · subst heq; simp only [↓reduceIte, one_mul]
    rw [show r + j + 1 - t = (r + j - t) + 1 by omega, Finset.prod_range_succ,
      mul_assoc (∏ y ∈ Finset.range (r + j - t), _), mul_comm (schroederU y₀ y₁ y₂ y₃ (r + j - t)),
      ← mul_assoc, Finset.prod_range_mul_prod_Ico _ hbot, mul_one]
  · have hs1 : s = t + 1 := by omega
    subst hs1; simp only [heq, ↓reduceIte, schroederE_def]
    rw [show r + j + 1 - (t + 1) = r + j - t by omega]
    have hpar : ((r + j - t) % 2 = 0) ↔ Even (r + j - t) := by rw [Nat.even_iff]
    simp only [hpar, mul_comm (schroederU y₀ y₁ y₂ y₃ (r + j - t) * _),
      ← mul_assoc (∏ y ∈ Finset.range (r + j - t), _), Finset.prod_range_mul_prod_Ico _ hbot,
      mul_assoc]

private lemma u_ratio {F : Type*} [Field F] {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (M : ℕ) :
    ∀ (t : ℕ) (_ht : t ≤ M), schroederU y₀ y₁ y₂ y₃ (M - t) = schroederU y₀ y₁ y₂ y₃ M *
      ∏ q ∈ Finset.range t, if Even (M - 1 - q) then y₀ * y₂ else y₁ * y₃
  | 0, _ => by simp
  | m + 1, ht => by
    rw [Finset.prod_range_succ, ← mul_assoc, ← u_ratio hy₀ hy₁ hy₂ hy₃ M m (by omega),
      schroederU_eq_mul_succ hy₀ hy₁ hy₂ hy₃ (M - (m + 1)),
      show M - (m + 1) + 1 = M - m by omega, show M - (m + 1) = M - 1 - m by omega]; ring

private lemma stone_fac {F : Type*} [Field F] {y₀ y₁ y₂ y₃ : F}
    (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    (r a : ℕ) (ha : a ≤ r) (s t : ℕ) (ht : t ≤ a) (hts : t ≤ s) (hst : s ≤ t + 1) :
    schroederU y₀ y₁ y₂ y₃ (r + a - t) *
        (if t = s then (1 : F) else if Even (r + a - t) then y₁ else y₀) =
      schroederU y₀ y₁ y₂ y₃ (r + a) *
        ((∏ q ∈ Finset.range s, if Even (r - a + q) then y₁ else y₀) *
          (∏ q ∈ Finset.range t, if Even (r - a + q) then y₃ else y₂)) := by
  rw [u_ratio hy₀ hy₁ hy₂ hy₃ (r + a) t (by omega)]
  have hprod : ∏ q ∈ Finset.range t, (if Even (r + a - 1 - q) then y₀ * y₂ else y₁ * y₃) =
      (∏ q ∈ Finset.range t, if Even (r - a + q) then y₁ else y₀) *
        (∏ q ∈ Finset.range t, if Even (r - a + q) then y₃ else y₂) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun q hq ↦ ?_
    rw [Finset.mem_range] at hq
    have hev : Even (r - a + q) ↔ ¬ Even (r + a - 1 - q) := by
      have : (r - a + q) + (r + a - 1 - q) = 2 * r - 1 := by omega
      rw [Nat.even_iff, Nat.even_iff]; omega
    split_ifs <;> simp_all
  rw [hprod]; by_cases heq : t = s
  · subst heq; simp
  · have hs1 : s = t + 1 := by omega
    subst hs1; simp only [heq, ↓reduceIte]
    have hpar : Even (r + a - t) ↔ Even (r - a + t) := by
      rw [show r + a - t = (r - a + t) + 2 * (a - t) by omega, Nat.even_add]; simp
    rw [Finset.prod_range_succ]; simp only [hpar]; ring

private lemma pw_colWalk_inv {F : Type*} [Field F]
    {y₀ y₁ y₂ y₃ : F} (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    {k : ℕ} (P : SchroederColumnHeights k) (r : Fin k) :
    ∀ (m : ℕ) (hm : m ≤ r.val + 1),
      TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) (colWalk P r m (by omega)) =
        (∏ y ∈ Finset.range (colBot P r (r.val + 1 - m)), schroederU y₀ y₁ y₂ y₃ y) *
          ∏ j ∈ Finset.univ.filter (fun j : Fin (r.val + 1) ↦ r.val + 1 - m ≤ j.val),
            schroederU y₀ y₁ y₂ y₃ (r.val + j.val) *
              ((∏ q ∈ Finset.range (P.s r j), if Even (r.val - j.val + q) then y₁ else y₀) *
                (∏ q ∈ Finset.range (P.t r j), if Even (r.val - j.val + q) then y₃ else y₂))
  | 0, _ => by
    have hfilt : Finset.univ.filter (fun j : Fin (r.val + 1) ↦ r.val + 1 ≤ j.val) = ∅ := by
      ext j; simp; omega
    rw [pw_colWalk_zero, Nat.sub_zero, hfilt, Finset.prod_empty, mul_one]
  | m + 1, hm => by
    rw [pw_colWalk_step y₀ y₁ y₂ y₃ P r m (by omega),
      pw_colWalk_inv hy₀ hy₁ hy₂ hy₃ P r m (by omega)]
    have hbp : colBot P r (r.val + 1 - m) =
        r.val + (r.val - m) + 1 - P.s r ⟨r.val - m, by omega⟩ := by
      dsimp only [colBot]; split_ifs with hpos
      · rw [show (⟨r.val + 1 - m - 1, by omega⟩ : Fin (r.val + 1)) = ⟨r.val - m, by omega⟩ by
          ext; simp; omega]; omega
      · exact (hpos ⟨by omega, by omega⟩).elim
    have ht := P.t_le r ⟨r.val - m, by omega⟩; have hts := P.t_le_s r ⟨r.val - m, by omega⟩
    have hst := P.s_le_t_succ r ⟨r.val - m, by omega⟩
    have hbot : r.val + (r.val - m) - P.t r ⟨r.val - m, by omega⟩ ≤ colBot P r (r.val - m) := by
      dsimp only [colBot]; split_ifs with hpos
      · have hmono := P.intra_mono r ⟨r.val - m - 1, by omega⟩
        have hle : P.s r ⟨r.val - m - 1, by omega⟩ ≤ P.t r ⟨r.val - m, by omega⟩ := by
          simpa [show (⟨r.val - m - 1 + 1, by omega⟩ : Fin (r.val + 1)) = ⟨r.val - m, by omega⟩ by
            ext; simp; omega] using hmono
        dsimp only at *; omega
      · omega
    rw [hbp, show r.val + (r.val - m + 1) = r.val + (r.val - m) + 1 by omega,
      mul_assoc (∏ y ∈ Finset.range _, _), mul_comm (∏ j ∈ Finset.univ.filter _, _),
      ← mul_assoc (∏ y ∈ Finset.range _, _),
      ico_tele y₀ y₁ y₂ y₃ r.val (r.val - m) _ _ _ ht hts hst hbot,
      mul_assoc (∏ y ∈ Finset.range _, _),
      stone_fac hy₀ hy₁ hy₂ hy₃ r.val (r.val - m) (by omega) _ _ ht hts hst,
      mul_assoc (∏ y ∈ Finset.range _, _), show r.val + 1 - (m + 1) = r.val - m by omega]
    congr 1
    have hfilt : Finset.univ.filter (fun j : Fin (r.val + 1) ↦ r.val - m ≤ j.val) =
        insert ⟨r.val - m, by omega⟩
          (Finset.univ.filter (fun j : Fin (r.val + 1) ↦ r.val + 1 - m ≤ j.val)) := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.ext_iff]; omega
    rw [hfilt, Finset.prod_insert (by simp; omega)]

/-- Weight telescoping identity for non-intersecting identity `k`-tuples of Large Schröder paths:
`pathTupleWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) P.1` equals `schroederRoof y₀ y₁ y₂ y₃ k`
times `(nonIntersectingSchroederEquiv k P).stoneWeight y₀ y₁ y₂ y₃`. -/
theorem pathTupleWeight_eq_schroederRoof_mul_stoneWeight {F : Type*} [Field F]
    {y₀ y₁ y₂ y₃ : F} (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0)
    {k : ℕ} (P : { P : TauCeti.PathTuple (SchroederEdge k)
      (schroederSource k) (schroederSink k) 1 // TauCeti.IsNonIntersecting P }) :
    TauCeti.pathTupleWeight (schroederEdgeWeight y₀ y₁ y₂ y₃) P.val =
      schroederRoof y₀ y₁ y₂ y₃ k *
        (nonIntersectingSchroederEquiv k P).stoneWeight y₀ y₁ y₂ y₃ := by
  let Q : SchroederColumnHeights k := nonIntersectingSchroederEquiv k P
  have hPQ : P.val = (nonIntersectingSchroederEquiv k).symm Q :=
    congrArg Subtype.val ((nonIntersectingSchroederEquiv k).left_inv P).symm
  rw [hPQ, TauCeti.pathTupleWeight_def, schroederRoof_def, SchroederColumnHeights.stoneWeight_def,
    ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun r _ ↦ ?_
  change TauCeti.pathWeight (schroederEdgeWeight y₀ y₁ y₂ y₃)
      (TauCeti.ArrowWalk.castTarget (congrArg (schroederSink k) (Equiv.Perm.one_apply r).symm)
        (walkOfProf Q r)) =
    (∏ y ∈ Finset.range (2 * r.val + 1), schroederU y₀ y₁ y₂ y₃ y) *
      ∏ a : Fin (r.val + 1),
        (∏ q ∈ Finset.range (Q.s r a), if Even (r.val - a.val + q) then y₁ else y₀) *
          (∏ q ∈ Finset.range (Q.t r a), if Even (r.val - a.val + q) then y₃ else y₂)
  dsimp only [walkOfProf]; rw [TauCeti.pathWeight_castTarget, TauCeti.pathWeight_castTarget,
    pw_colWalk_ge y₀ y₁ y₂ y₃ Q r (2 * r.val + 1) (by omega) le_rfl]
  have hmid := pw_colWalk_inv hy₀ hy₁ hy₂ hy₃ Q r (r.val + 1) le_rfl
  have hbot0 : colBot Q r (r.val + 1 - (r.val + 1)) = r.val := by dsimp [colBot]; simp
  have hfilt : Finset.univ.filter (fun j : Fin (r.val + 1) ↦ r.val + 1 - (r.val + 1) ≤ j.val) =
      Finset.univ := by ext j; simp
  rw [hbot0, hfilt, Finset.prod_mul_distrib, ← mul_assoc] at hmid; rw [hmid]; congr 1
  rw [show 2 * r.val + 1 = r.val + (r.val + 1) by omega, Finset.prod_range_add,
    ← Fin.prod_univ_eq_prod_range (fun a ↦ schroederU y₀ y₁ y₂ y₃ (r.val + a)) (r.val + 1)]

/-- **Aztec-diamond column-profile expansion of `normSchroederHankel`**: for any field `F` and
nonzero parameters `y₀, y₁, y₂, y₃ : F`, the normalized once-shifted Large Schröder Hankel
determinant equals the sum of `P.stoneWeight y₀ y₁ y₂ y₃` over all `P : SchroederColumnHeights k`.
-/
theorem normSchroederHankel_eq_sum_columnProfile {F : Type*} [Field F]
    {y₀ y₁ y₂ y₃ : F} (hy₀ : y₀ ≠ 0) (hy₁ : y₁ ≠ 0) (hy₂ : y₂ ≠ 0) (hy₃ : y₃ ≠ 0) (k : ℕ) :
    normSchroederHankel y₀ y₁ y₂ y₃ k =
      ∑ P : SchroederColumnHeights k, P.stoneWeight y₀ y₁ y₂ y₃ := by
  have hsum : hankel1 y₀ y₁ y₂ y₃ k =
      schroederRoof y₀ y₁ y₂ y₃ k * ∑ P : SchroederColumnHeights k, P.stoneWeight y₀ y₁ y₂ y₃ := by
    rw [hankel1_eq_sum_nonIntersecting, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun P hP ↦ nonIntersectingSchroederEquiv k
        ⟨P, (TauCeti.mem_nonIntersectingFinset (schroederGraph_isAcyclic k)).mp hP⟩)
      (fun Q _ ↦ ((nonIntersectingSchroederEquiv k).symm Q).val) (fun _ _ ↦ Finset.mem_univ _)
      (fun Q _ ↦ (TauCeti.mem_nonIntersectingFinset (schroederGraph_isAcyclic k)).mpr
        ((nonIntersectingSchroederEquiv k).symm Q).property)
      (fun P _ ↦ congrArg Subtype.val ((nonIntersectingSchroederEquiv k).left_inv _))
      (fun Q _ ↦ (nonIntersectingSchroederEquiv k).right_inv Q)
      (fun P hP ↦ pathTupleWeight_eq_schroederRoof_mul_stoneWeight hy₀ hy₁ hy₂ hy₃
        ⟨P, (TauCeti.mem_nonIntersectingFinset (schroederGraph_isAcyclic k)).mp hP⟩)
  rw [normSchroederHankel_def, hsum]
  exact mul_div_cancel_left₀ _ (schroederRoof_ne_zero hy₀ hy₁ hy₂ hy₃ k)

end BijectionAndWeight

end Combinatorics
