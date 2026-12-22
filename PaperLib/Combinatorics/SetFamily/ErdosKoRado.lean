module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Data.Finset.Slice

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.KatonaCircle

/-!
# Katona's Circle Method and the Erdős–Ko–Rado Theorem

This module formalizes Katona's circle method and the Erdős–Ko–Rado theorem on `r`-uniform
intersecting families of finite subsets, together with extremal star-family sharpness, threshold
sharpness above `n < 2 * r`, and middle-slice non-star extremal witnesses:
1. **Cyclic arcs, cyclic shifts, and star families**: contiguous cyclic arcs
   `PaperLib.Finset.finCyclicArc n r a` on `Fin n`, explicit cyclic shift permutations
   `PaperLib.Finset.finCyclicShift c : Equiv.Perm (Fin n)`, and `r`-uniform star families
   `PaperLib.Finset.starFamily x₀ r` on any `[Fintype X]`, with complete `@[simp, grind =]` APIs,
   rotation equivariance, and disjoint arc pairings under `2 * r ≤ n`.
2. **Katona's intersecting cyclic-arc bound**: for `2 * r ≤ n`, any intersecting family on `Fin n`
   contains at most `r` cyclic arcs of length `r`.
3. **Erdős–Ko–Rado theorem**: double counting incidences over `Numbering X` yields the universal
   multiplicative bound `#𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r` for all
   `2 * r ≤ Fintype.card X`, and the binomial bound `#𝒜 ≤ (Fintype.card X - 1).choose (r - 1)` when
   `1 ≤ r`, both for `(𝒜 : Set (Finset X)).Intersecting` and in `[DecidableEq X]`-free
   `Set (Set X)` form via `PaperLib.Finset.intersecting_image_coe` (using `classical` internally).
4. **Sharpness and boundary witnesses**: star families attain `(Fintype.card X - 1).choose (r - 1)`
   whenever `1 ≤ r` and `2 * r ≤ Fintype.card X`; when `r < Fintype.card X < 2 * r`, the complete
   slice `Finset.univ.powersetCard r` is intersecting of size strictly exceeding
   `(Fintype.card X - 1).choose (r - 1)`; and at `n = 2 * r = 4`, a non-star triangle on `Fin 4`
   attains the maximum size `3` with empty total intersection.

## Main declarations

- `PaperLib.Finset.finCyclicArc`, `PaperLib.Finset.finCyclicArc_def`,
  `PaperLib.Finset.mem_finCyclicArc`, `PaperLib.Finset.finCyclicArc_zero_right`: cyclic arcs of
  length `r` on `Fin n` and membership API.
- `PaperLib.Finset.finCyclicShift`, `PaperLib.Finset.finCyclicShift_def`,
  `PaperLib.Finset.finCyclicShift_apply`, `PaperLib.Finset.finCyclicShift_symm_apply`,
  `PaperLib.Finset.val_finCyclicShift_apply`, `PaperLib.Finset.val_finCyclicShift_symm_apply`,
  `PaperLib.Finset.finCyclicShift_zero`, `PaperLib.Finset.finCyclicShift_apply_zero`,
  `PaperLib.Finset.finCyclicShift_trans`: cyclic shift permutations on `Fin n`.
- `PaperLib.Finset.starFamily`, `PaperLib.Finset.starFamily_def`, `PaperLib.Finset.mem_starFamily`,
  `PaperLib.Finset.starFamily_zero`, `PaperLib.Finset.starFamily_eq_empty_of_card_lt`: `r`-uniform
  star families centered at a point `x₀ ∈ X`.
- `PaperLib.Finset.card_finCyclicArc`, `PaperLib.Finset.finCyclicArc_zero_left`,
  `PaperLib.Finset.map_finCyclicShift_finCyclicArc`,
  `PaperLib.Finset.disjoint_finCyclicArc_zero_of_le`, `PaperLib.Finset.disjoint_finCyclicArc_pair`:
  cardinality, initial-segment form, rotation equivariance, and disjoint pairings of cyclic arcs.
- `PaperLib.Finset.card_filter_finCyclicArc_le`, `PaperLib.Finset.card_filter_mem_finCyclicArc_le`:
  Katona's `≤ r` bound on cyclic arcs belonging to an intersecting family when `2 * r ≤ n`.
- `PaperLib.Finset.intersecting_image_coe`,
  `PaperLib.Finset.card_mul_le_choose_mul_of_sized_intersecting`,
  `PaperLib.Finset.card_mul_le_choose_mul_of_sized_of_intersecting_coe`,
  `PaperLib.Finset.card_le_choose_pred_of_sized_intersecting`,
  `PaperLib.Finset.card_le_choose_pred_of_sized_of_intersecting_coe`: universal multiplicative and
  binomial forms of the Erdős–Ko–Rado theorem on arbitrary finite types.
- `PaperLib.Finset.sized_starFamily`, `PaperLib.Finset.intersecting_starFamily`,
  `PaperLib.Finset.card_starFamily`,
  `PaperLib.Finset.exists_sized_intersecting_card_eq_choose_pred`,
  `PaperLib.Finset.exists_sized_intersecting_coe_card_eq_choose_pred`,
  `PaperLib.Finset.intersecting_powersetCard_of_lt_two_mul`,
  `PaperLib.Finset.intersecting_coe_powersetCard_of_lt_two_mul`,
  `PaperLib.Nat.choose_pred_lt_choose`,
  `PaperLib.Finset.exists_sized_intersecting_gt_choose_pred`,
  `PaperLib.Finset.exists_sized_intersecting_coe_gt_choose_pred`,
  `PaperLib.Finset.exists_nontrivial_starFamily_and_non_intersecting_fin_four`,
  `PaperLib.Finset.exists_nontrivial_non_star_sized_intersecting_fin_four`,
  `PaperLib.Finset.exists_nontrivial_threshold_sharpness_fin_three`: extremal star families,
  threshold sharpness, and nontrivial witnesses.

## References

* Stijn Cambie, Jaehoon Kim, Hong Liu, Tuan Tran, *A proof of Frankl's conjecture on cross-union
  families*, arXiv:2202.10365 (2022) (source licensed under CC BY 4.0).
-/

public section

open scoped Finset Nat

namespace PaperLib.Finset

section CyclicArcsAndShifts

/-- The contiguous cyclic arc `I_{n, r}(a) = {(a + i) mod n | i ∈ Fin r}` of length `r` starting at
`a` on `Fin n`. -/
@[expose]
def finCyclicArc (n r : ℕ) (a : Fin n) : Finset (Fin n) :=
  (Finset.univ : Finset (Fin r)).image
    (fun i : Fin r ↦ (⟨(a.val + i.val) % n, Nat.mod_lt _ a.pos⟩ : Fin n))

/-- Definitional unfolding of `finCyclicArc`. -/
theorem finCyclicArc_def (n r : ℕ) (a : Fin n) :
    finCyclicArc n r a =
      (Finset.univ : Finset (Fin r)).image
        (fun i : Fin r ↦ (⟨(a.val + i.val) % n, Nat.mod_lt _ a.pos⟩ : Fin n)) := rfl

/-- Membership in `finCyclicArc n r a`: `x` lies in the cyclic arc of length `r` starting at `a`
if and only if `x.val = (a.val + i.val) % n` for some `i : Fin r`. -/
@[simp, grind =]
theorem mem_finCyclicArc {n r : ℕ} {a x : Fin n} :
    x ∈ finCyclicArc n r a ↔ ∃ i : Fin r, (a.val + i.val) % n = x.val := by
  simp [finCyclicArc_def, Fin.ext_iff]

/-- Every cyclic arc of length `0` is empty. -/
@[simp, grind =]
theorem finCyclicArc_zero_right (n : ℕ) (a : Fin n) : finCyclicArc n 0 a = ∅ := by
  ext x
  simp

/-- The cyclic shift `τ_c : Fin n ≃ Fin n` sending `x ↦ (c + x) mod n`, with explicit inverse
`y ↦ (y + (n - c)) mod n`. -/
@[expose]
def finCyclicShift {n : ℕ} (c : Fin n) : Equiv.Perm (Fin n) where
  toFun x := ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩
  invFun y := ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩
  left_inv x := by
    ext
    dsimp only
    have _hc : c.val ≤ n := c.isLt.le
    rw [Nat.mod_add_mod, show c.val + x.val + (n - c.val) = x.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt x.isLt]
  right_inv y := by
    ext
    dsimp only
    have _hc : c.val ≤ n := c.isLt.le
    rw [Nat.add_mod_mod, show c.val + (y.val + (n - c.val)) = y.val + n by omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt y.isLt]

/-- Definitional unfolding of `finCyclicShift`. -/
theorem finCyclicShift_def {n : ℕ} (c : Fin n) :
    finCyclicShift c =
      { toFun := fun x ↦ ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩
        invFun := fun y ↦ ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩
        left_inv := (finCyclicShift c).left_inv
        right_inv := (finCyclicShift c).right_inv } := rfl

/-- Evaluation formula for `finCyclicShift c` on `Fin n`. -/
theorem finCyclicShift_apply {n : ℕ} (c x : Fin n) :
    finCyclicShift c x = ⟨(c.val + x.val) % n, Nat.mod_lt _ c.pos⟩ := rfl

/-- Evaluation formula for `(finCyclicShift c).symm` on `Fin n`. -/
theorem finCyclicShift_symm_apply {n : ℕ} (c y : Fin n) :
    (finCyclicShift c).symm y = ⟨(y.val + (n - c.val)) % n, Nat.mod_lt _ c.pos⟩ := rfl

/-- Value of `finCyclicShift c x` in `ℕ`: `(c.val + x.val) % n`. -/
@[simp, grind =]
theorem val_finCyclicShift_apply {n : ℕ} (c x : Fin n) :
    (finCyclicShift c x).val = (c.val + x.val) % n := rfl

/-- Value of `(finCyclicShift c).symm y` in `ℕ`: `(y.val + (n - c.val)) % n`. -/
@[simp, grind =]
theorem val_finCyclicShift_symm_apply {n : ℕ} (c y : Fin n) :
    ((finCyclicShift c).symm y).val = (y.val + (n - c.val)) % n := rfl

/-- Shifting by `0` on `Fin n` is the identity permutation `Equiv.refl (Fin n)`. -/
@[simp]
theorem finCyclicShift_zero {n : ℕ} [NeZero n] :
    finCyclicShift (0 : Fin n) = Equiv.refl (Fin n) := by
  ext x
  simp [Nat.mod_eq_of_lt x.isLt]

/-- Shifting `0 ∈ Fin n` by `finCyclicShift c` yields `c`. -/
theorem finCyclicShift_apply_zero {n : ℕ} (hn : 0 < n) (c : Fin n) :
    finCyclicShift c ⟨0, hn⟩ = c := by
  ext
  simp [Nat.mod_eq_of_lt c.isLt]

/-- Composing cyclic shifts by `c₁` and `c₂` equals the cyclic shift by `finCyclicShift c₂ c₁`. -/
@[simp]
theorem finCyclicShift_trans {n : ℕ} (c₁ c₂ : Fin n) :
    (finCyclicShift c₁).trans (finCyclicShift c₂) = finCyclicShift (finCyclicShift c₂ c₁) := by
  ext x
  simp only [Equiv.trans_apply, val_finCyclicShift_apply, Nat.add_mod_mod, Nat.mod_add_mod,
    Nat.add_assoc]

private lemma add_mod_eq_ite_of_lt {n a k : ℕ} (ha : a < n) (hk : k < n) :
    (a + k) % n = if a + k < n then a + k else a + k - n := by
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · have hlt : a + k - n < n := by omega
    conv_lhs => rw [show a + k = a + k - n + n by omega]
    rw [Nat.add_mod_right, Nat.mod_eq_of_lt hlt]

/-- Whenever `r ≤ n`, every cyclic arc `finCyclicArc n r a` on `Fin n` has cardinality `r`. -/
theorem card_finCyclicArc {n r : ℕ} (hr : r ≤ n) (a : Fin n) :
    #(finCyclicArc n r a) = r := by
  rw [finCyclicArc_def, Finset.card_image_of_injective, Finset.card_fin]
  intro i j hij
  have hval : (a.val + i.val) % n = (a.val + j.val) % n := congrArg Fin.val hij
  rw [add_mod_eq_ite_of_lt a.isLt (i.isLt.trans_le hr),
    add_mod_eq_ite_of_lt a.isLt (j.isLt.trans_le hr)] at hval
  ext
  split_ifs at hval <;> omega

/-- For `0 < n` and `r ≤ n`, the cyclic arc of length `r` starting at `0 ∈ Fin n` is the initial
segment `{x : Fin n | x.val < r}`. -/
theorem finCyclicArc_zero_left {n r : ℕ} (hn : 0 < n) (hr : r ≤ n) :
    finCyclicArc n r ⟨0, hn⟩ = Finset.univ.filter (fun x : Fin n ↦ x.val < r) := by
  ext x
  simp only [mem_finCyclicArc, zero_add, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨?_, fun hx ↦ ⟨⟨x.val, hx⟩, Nat.mod_eq_of_lt (hx.trans_le hr)⟩⟩
  rintro ⟨i, hi⟩
  rw [Nat.mod_eq_of_lt (i.isLt.trans_le hr)] at hi
  exact hi ▸ i.isLt

/-- Rotation equivariance of cyclic arcs: mapping `finCyclicArc n r b` under `finCyclicShift c`
produces `finCyclicArc n r (finCyclicShift c b)`. -/
theorem map_finCyclicShift_finCyclicArc {n r : ℕ} (c b : Fin n) :
    (finCyclicArc n r b).map (finCyclicShift c).toEmbedding =
      finCyclicArc n r (finCyclicShift c b) := by
  rw [finCyclicArc_def, finCyclicArc_def, Finset.map_eq_image, Finset.image_image]
  refine Finset.image_congr fun i _ ↦ ?_
  ext
  simp only [Function.comp_apply, Equiv.coe_toEmbedding, val_finCyclicShift_apply, Nat.add_mod_mod,
    Nat.mod_add_mod, Nat.add_assoc]

/-- If `0 < n`, `r ≤ b.val`, and `b.val + r ≤ n`, then the initial arc `finCyclicArc n r ⟨0, hn⟩`
and `finCyclicArc n r b` are disjoint. -/
theorem disjoint_finCyclicArc_zero_of_le {n r : ℕ} (hn : 0 < n) {b : Fin n}
    (hrb : r ≤ b.val) (hbn : b.val + r ≤ n) :
    Disjoint (finCyclicArc n r ⟨0, hn⟩) (finCyclicArc n r b) := by
  rw [finCyclicArc_zero_left hn (by omega), Finset.disjoint_left]
  intro x hx₀ hxb
  rw [Finset.mem_filter] at hx₀
  obtain ⟨j, hj⟩ := mem_finCyclicArc.mp hxb
  rw [Nat.mod_eq_of_lt (by omega : b.val + j.val < n)] at hj
  omega

/-- Under `2 * r ≤ n`, for every `k` with `k + 1 < r`, the cyclic arcs of length `r` starting at
`k + 1` and at `n - r + 1 + k` are disjoint. -/
theorem disjoint_finCyclicArc_pair {n r k : ℕ} (h2r : 2 * r ≤ n) (hk : k + 1 < r) :
    Disjoint (finCyclicArc n r ⟨k + 1, by omega⟩) (finCyclicArc n r ⟨n - r + 1 + k, by omega⟩) := by
  rw [Finset.disjoint_left]
  intro x hx₁ hx₂
  obtain ⟨i, hi⟩ := mem_finCyclicArc.mp hx₁
  obtain ⟨j, hj⟩ := mem_finCyclicArc.mp hx₂
  have hi_lt : k + 1 + i.val < n := by omega
  rw [Nat.mod_eq_of_lt hi_lt] at hi
  rw [add_mod_eq_ite_of_lt (by omega : n - r + 1 + k < n) (by omega : j.val < n)] at hj
  split_ifs at hj <;> omega

end CyclicArcsAndShifts

section StarFamilies

/-- The `r`-uniform star family `𝒮(x₀, r) = {A ⊆ X | #A = r ∧ x₀ ∈ A}` centered at `x₀ ∈ X`. -/
@[expose]
def starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) : Finset (Finset X) :=
  (Finset.univ.powersetCard r).filter (x₀ ∈ ·)

/-- Definitional unfolding of `starFamily`. -/
theorem starFamily_def {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    starFamily x₀ r = (Finset.univ.powersetCard r).filter (x₀ ∈ ·) := rfl

/-- Membership in `starFamily x₀ r`: `A` belongs to the star family iff `#A = r` and `x₀ ∈ A`. -/
@[simp, grind =]
theorem mem_starFamily {X : Type*} [Fintype X] [DecidableEq X] {x₀ : X} {r : ℕ} {A : Finset X} :
    A ∈ starFamily x₀ r ↔ #A = r ∧ x₀ ∈ A := by
  simp [starFamily_def]

/-- The `0`-uniform star family centered at `x₀` is empty. -/
@[simp]
theorem starFamily_zero {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) :
    starFamily x₀ 0 = ∅ := by
  ext A
  simp only [mem_starFamily, Finset.card_eq_zero, Finset.notMem_empty, iff_false, not_and]
  rintro rfl
  exact Finset.notMem_empty x₀

/-- When `Fintype.card X < r`, no `r`-element subset of `X` exists, so `starFamily x₀ r = ∅`. -/
theorem starFamily_eq_empty_of_card_lt {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {r : ℕ}
    (hr : Fintype.card X < r) : starFamily x₀ r = ∅ := by
  ext A
  simp only [mem_starFamily, Finset.notMem_empty, iff_false, not_and]
  intro hcard _
  exact absurd (hcard ▸ A.card_le_univ) (not_le_of_gt hr)

end StarFamilies

section KatonaArcBound

private lemma eq_or_pair_of_arc_index_eq {n r v₁ v₂ : ℕ} (h2r : 2 * r ≤ n)
    (hv₂ : v₂ < n)
    (hm₁ : 1 ≤ v₁ ∧ (v₁ < r ∨ n - r + 1 ≤ v₁))
    (hm₂ : 1 ≤ v₂ ∧ (v₂ < r ∨ n - r + 1 ≤ v₂))
    (heq : (if v₁ < r then v₁ - 1 else v₁ - (n - r + 1)) =
      (if v₂ < r then v₂ - 1 else v₂ - (n - r + 1))) :
    v₁ = v₂ ∨
      (∃ k, k + 1 < r ∧
        ((v₁ = k + 1 ∧ v₂ = n - r + 1 + k) ∨ (v₂ = k + 1 ∧ v₁ = n - r + 1 + k))) := by
  by_cases h₁ : v₁ < r <;> by_cases h₂ : v₂ < r <;> simp only [h₁, h₂, ↓reduceIte] at heq
  · left; omega
  · right
    have hge₂ := hm₂.2.resolve_left h₂
    exact ⟨v₁ - 1, by omega, Or.inl ⟨by omega, by omega⟩⟩
  · right
    have hge₁ := hm₁.2.resolve_left h₁
    exact ⟨v₂ - 1, by omega, Or.inr ⟨by omega, by omega⟩⟩
  · left
    have hge₁ := hm₁.2.resolve_left h₁
    have hge₂ := hm₂.2.resolve_left h₂
    omega

/-- **Katona's Intersecting Cyclic-Arc Bound**: if `2 * r ≤ n` and `𝒞` is an intersecting family of
subsets of `Fin n`, at most `r` starting positions `a : Fin n` satisfy `finCyclicArc n r a ∈ 𝒞`. -/
theorem card_filter_finCyclicArc_le {n r : ℕ} (h2r : 2 * r ≤ n) {𝒞 : Set (Finset (Fin n))}
    [DecidablePred (· ∈ 𝒞)] (h𝒞 : 𝒞.Intersecting) :
    #(Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)) ≤ r := by
  set S := Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)
  by_cases hS : S.Nonempty
  · obtain ⟨a₀, ha₀⟩ := hS
    have hn : 0 < n := a₀.pos
    have ha₀𝒞 : finCyclicArc n r a₀ ∈ 𝒞 := (Finset.mem_filter.mp ha₀).2
    have hr : 1 ≤ r := by
      rcases Nat.eq_zero_or_pos r with rfl | hpos
      · exact False.elim (h𝒞.ne_bot ha₀𝒞 (finCyclicArc_zero_right n a₀))
      · exact hpos
    let τ := finCyclicShift a₀
    let z₀ : Fin n := ⟨0, hn⟩
    let S' : Finset (Fin n) := Finset.univ.filter (fun b : Fin n ↦ finCyclicArc n r (τ b) ∈ 𝒞)
    have hS_eq : S'.map τ.toEmbedding = S := by
      ext x
      simp only [S, S', Finset.mem_map, Equiv.coe_toEmbedding, Finset.mem_filter, Finset.mem_univ,
        true_and]
      exact ⟨fun ⟨_b, hb, hbx⟩ ↦ hbx ▸ hb,
        fun hx ↦ ⟨τ.symm x, by simpa using hx, τ.apply_symm_apply x⟩⟩
    have hcard_eq : #S = #S' := by rw [← hS_eq, Finset.card_map]
    have hz₀ : z₀ ∈ S' := by
      simp only [S', z₀, τ, Finset.mem_filter, Finset.mem_univ, true_and,
        finCyclicShift_apply_zero hn a₀]
      exact ha₀𝒞
    have hnot_disj : ∀ {b₁ b₂ : Fin n}, b₁ ∈ S' → b₂ ∈ S' →
        ¬ Disjoint (finCyclicArc n r b₁) (finCyclicArc n r b₂) := by
      intro b₁ b₂ hb₁ hb₂ hdisj
      have hmap : Disjoint ((finCyclicArc n r b₁).map τ.toEmbedding)
          ((finCyclicArc n r b₂).map τ.toEmbedding) := (Finset.disjoint_map τ.toEmbedding).mpr hdisj
      rw [map_finCyclicShift_finCyclicArc, map_finCyclicShift_finCyclicArc] at hmap
      exact h𝒞 (Finset.mem_filter.mp hb₁).2 (Finset.mem_filter.mp hb₂).2 hmap
    have hmem_erase : ∀ {b : Fin n}, b ∈ S'.erase z₀ →
        1 ≤ b.val ∧ (b.val < r ∨ n - r + 1 ≤ b.val) := by
      intro b hb
      have hbne : b ≠ z₀ := Finset.ne_of_mem_erase hb
      have hbS' : b ∈ S' := Finset.mem_of_mem_erase hb
      have hval_ne : b.val ≠ 0 := fun h0 ↦ hbne (Fin.ext h0)
      have hnot_mid : ¬ (r ≤ b.val ∧ b.val + r ≤ n) := fun ⟨hrb, hbn⟩ ↦
        hnot_disj hz₀ hbS' (disjoint_finCyclicArc_zero_of_le hn hrb hbn)
      omega
    let φ : {b // b ∈ S'.erase z₀} → Fin (r - 1) := fun u ↦
      ⟨if u.val.val < r then u.val.val - 1 else u.val.val - (n - r + 1), by
        have hm := hmem_erase u.property
        have _hlt := u.val.isLt
        split_ifs <;> omega⟩
    have hφ_inj : Function.Injective φ := by
      rintro ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩ hφ
      have heq : (if b₁.val < r then b₁.val - 1 else b₁.val - (n - r + 1)) =
          (if b₂.val < r then b₂.val - 1 else b₂.val - (n - r + 1)) := congrArg Fin.val hφ
      have hb₁S' : b₁ ∈ S' := Finset.mem_of_mem_erase hb₁
      have hb₂S' : b₂ ∈ S' := Finset.mem_of_mem_erase hb₂
      rcases eq_or_pair_of_arc_index_eq h2r b₂.isLt (hmem_erase hb₁) (hmem_erase hb₂) heq
        with hv | ⟨k, hk, ⟨hv₁, hv₂⟩ | ⟨hv₂, hv₁⟩⟩
      · exact Subtype.ext (Fin.ext hv)
      · have h₁ : b₁ = ⟨k + 1, by omega⟩ := Fin.ext hv₁
        have h₂ : b₂ = ⟨n - r + 1 + k, by omega⟩ := Fin.ext hv₂
        exact False.elim (hnot_disj (h₁ ▸ hb₁S') (h₂ ▸ hb₂S') (disjoint_finCyclicArc_pair h2r hk))
      · have h₂ : b₂ = ⟨k + 1, by omega⟩ := Fin.ext hv₂
        have h₁ : b₁ = ⟨n - r + 1 + k, by omega⟩ := Fin.ext hv₁
        exact False.elim (hnot_disj (h₂ ▸ hb₂S') (h₁ ▸ hb₁S') (disjoint_finCyclicArc_pair h2r hk))
    have herase_le : #(S'.erase z₀) ≤ r - 1 := by
      have hcard := Fintype.card_le_of_injective φ hφ_inj
      rwa [Fintype.card_coe, Fintype.card_fin] at hcard
    have hS'_eq : #(S'.erase z₀) + 1 = #S' := Finset.card_erase_add_one hz₀
    omega
  · rw [Finset.not_nonempty_iff_eq_empty.mp hS, Finset.card_empty]
    exact Nat.zero_le r

/-- `Finset` specialization of Katona's intersecting cyclic-arc bound: for `2 * r ≤ n` and a finite
intersecting family `𝒞 : Finset (Finset (Fin n))`, at most `r` starting points `a : Fin n` satisfy
`finCyclicArc n r a ∈ 𝒞`. -/
theorem card_filter_mem_finCyclicArc_le {n r : ℕ} (h2r : 2 * r ≤ n)
    {𝒞 : Finset (Finset (Fin n))} (h𝒞 : (𝒞 : Set (Finset (Fin n))).Intersecting) :
    #(Finset.univ.filter (fun a : Fin n ↦ finCyclicArc n r a ∈ 𝒞)) ≤ r :=
  card_filter_finCyclicArc_le h2r h𝒞

end KatonaArcBound

section ErdosKoRado

/-- Coercing a family of finite sets `𝒜 : Set (Finset X)` to `Set (Set X)` preserves and reflects
`Set.Intersecting`, giving a `[DecidableEq X]`-free formulation of intersectingness. -/
theorem intersecting_image_coe {X : Type*} [DecidableEq X] {𝒜 : Set (Finset X)} :
    (((↑) : Finset X → Set X) '' 𝒜).Intersecting ↔ 𝒜.Intersecting := by
  constructor
  · intro h A hA B hB hdisj
    exact h ⟨A, hA, rfl⟩ ⟨B, hB, rfl⟩ (Finset.disjoint_coe.mpr hdisj)
  · rintro h _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hdisj
    exact h hA hB (Finset.disjoint_coe.mp hdisj)

private lemma mem_map_equiv_toEmbedding {α β : Type*} {s : Finset α} (e : α ≃ β) {y : β} :
    y ∈ s.map e.toEmbedding ↔ e.symm y ∈ s := by
  rw [Finset.mem_map]
  exact ⟨fun ⟨x, hx, hxy⟩ ↦ hxy ▸ (e.symm_apply_apply x).symm ▸ hx,
    fun hy ↦ ⟨e.symm y, hy, e.apply_symm_apply y⟩⟩

private lemma card_filter_map_finCyclicArc_eq {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (hr : 1 ≤ r) (hrn : r ≤ Fintype.card X) {A : Finset X} (hA : #A = r)
    (a : Fin (Fintype.card X)) :
    #(Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A)) =
      r ! * (Fintype.card X - r)! := by
  have hn : 0 < Fintype.card X := by omega
  let shiftPerm : Numbering X ≃ Numbering X :=
    { toFun := fun π ↦ π.trans (finCyclicShift a)
      invFun := fun σ ↦ σ.trans (finCyclicShift a).symm
      left_inv := fun π ↦ by ext x; simp
      right_inv := fun σ ↦ by ext x; simp }
  have ha_arc : finCyclicArc (Fintype.card X) r a =
      (finCyclicArc (Fintype.card X) r ⟨0, hn⟩).map (finCyclicShift a).toEmbedding := by
    rw [map_finCyclicShift_finCyclicArc, finCyclicShift_apply_zero hn a]
  have hmem_arc : ∀ (σ : Numbering X) (x : X),
      x ∈ (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding ↔
        ((shiftPerm.symm σ) x).val < r := by
    intro σ x
    rw [ha_arc, mem_map_equiv_toEmbedding, mem_map_equiv_toEmbedding,
      finCyclicArc_zero_left hn hrn, Finset.mem_filter]
    simp [shiftPerm]
  have hmap_eq : (Numbering.prefixed A).map shiftPerm.toEmbedding =
      Finset.univ.filter (fun σ : Numbering X ↦
        (finCyclicArc (Fintype.card X) r a).map σ.symm.toEmbedding = A) := by
    ext σ
    rw [mem_map_equiv_toEmbedding, Numbering.mem_prefixed, Finset.mem_filter]
    simp only [Numbering.IsPrefix, Finset.mem_univ, true_and, Finset.ext_iff, hmem_arc, hA]
    exact forall_congr' fun _ ↦ iff_comm
  rw [← hmap_eq, Finset.card_map, Numbering.card_prefixed, hA]

/-- **Erdős–Ko–Rado Theorem (Universal Multiplicative Form)**: for any `[Fintype X]`, any `r : ℕ`
with `2 * r ≤ Fintype.card X`, and any `r`-uniform intersecting family `𝒜 : Finset (Finset X)`,
`#𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r`. -/
theorem card_mul_le_choose_mul_of_sized_intersecting {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r) (hint : (𝒜 : Set (Finset X)).Intersecting) :
    #𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h𝒜 : 𝒜 = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro A hA
      exact hint.ne_bot hA (Finset.card_eq_zero.mp (hsz hA))
    simp [h𝒜]
  · set n := Fintype.card X
    have hrn : r ≤ n := by omega
    have hupper : (∑ σ : Numbering X,
        #(Finset.univ.filter (fun a : Fin n ↦
          (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜))) ≤ n ! * r := by
      calc (∑ σ : Numbering X,
            #(Finset.univ.filter (fun a : Fin n ↦
              (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜)))
          ≤ ∑ _σ : Numbering X, r := by
            refine Finset.sum_le_sum fun σ _ ↦ ?_
            have h𝒞σ : ({C : Finset (Fin n) | C.map σ.symm.toEmbedding ∈ 𝒜}).Intersecting := by
              intro C₁ hC₁ C₂ hC₂ hdisj
              exact hint hC₁ hC₂ ((Finset.disjoint_map σ.symm.toEmbedding).mpr hdisj)
            exact card_filter_finCyclicArc_le h2r h𝒞σ
        _ = n ! * r := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_numbering, Nat.nsmul_eq_mul]
    have hexact : (∑ σ : Numbering X,
        #(Finset.univ.filter (fun a : Fin n ↦
          (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜))) =
        #𝒜 * n * (r ! * (n - r)!) := by
      have hrewrite : ∀ σ : Numbering X,
          #(Finset.univ.filter (fun a : Fin n ↦
            (finCyclicArc n r a).map σ.symm.toEmbedding ∈ 𝒜)) =
          ∑ a : Fin n, ∑ A ∈ 𝒜,
            if (finCyclicArc n r a).map σ.symm.toEmbedding = A then 1 else 0 := by
        intro σ
        rw [Finset.card_filter]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        exact (Finset.sum_ite_eq 𝒜 ((finCyclicArc n r a).map σ.symm.toEmbedding)
          (fun _ ↦ 1)).symm
      simp_rw [hrewrite]
      rw [Finset.sum_comm]
      calc (∑ a : Fin n, ∑ σ : Numbering X, ∑ A ∈ 𝒜,
              if (finCyclicArc n r a).map σ.symm.toEmbedding = A then 1 else 0)
          = ∑ a : Fin n, ∑ A ∈ 𝒜,
              #(Finset.univ.filter (fun σ : Numbering X ↦
                (finCyclicArc n r a).map σ.symm.toEmbedding = A)) := by
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun A _ ↦ ?_
            rw [Finset.card_filter]
        _ = ∑ _a : Fin n, ∑ _A ∈ 𝒜, (r ! * (n - r)!) := by
            refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun A hA ↦ ?_
            exact card_filter_map_finCyclicArc_eq hr hrn (hsz hA) a
        _ = #𝒜 * n * (r ! * (n - r)!) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.nsmul_eq_mul]
            ac_rfl
    rw [hexact, ← Nat.choose_mul_factorial_mul_factorial hrn] at hupper
    have hpos : 0 < r ! * (n - r)! := Nat.mul_pos (Nat.factorial_pos r) (Nat.factorial_pos (n - r))
    refine Nat.le_of_mul_le_mul_right ?_ hpos
    calc #𝒜 * n * (r ! * (n - r)!)
        ≤ n.choose r * r ! * (n - r)! * r := hupper
      _ = n.choose r * r * (r ! * (n - r)!) := by ac_rfl

/-- `[DecidableEq X]`-free universal multiplicative Erdős–Ko–Rado inequality via `Set.Intersecting`
on the `Set X` image `((↑) : Finset X → Set X) '' 𝒜`. -/
theorem card_mul_le_choose_mul_of_sized_of_intersecting_coe {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r)
    (hint : (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting) :
    #𝒜 * Fintype.card X ≤ (Fintype.card X).choose r * r := by
  classical
  exact card_mul_le_choose_mul_of_sized_intersecting h2r hsz (intersecting_image_coe.mp hint)

/-- **Erdős–Ko–Rado Theorem**: for any `[Fintype X]`, any `1 ≤ r` with `2 * r ≤ Fintype.card X`,
and any `r`-uniform intersecting family `𝒜 : Finset (Finset X)`,
`#𝒜 ≤ (Fintype.card X - 1).choose (r - 1)`. -/
theorem card_le_choose_pred_of_sized_intersecting {X : Type*} [Fintype X] [DecidableEq X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r) (hint : (𝒜 : Set (Finset X)).Intersecting) :
    #𝒜 ≤ (Fintype.card X - 1).choose (r - 1) := by
  set n := Fintype.card X
  have hn : 1 ≤ n := by omega
  have hmul := card_mul_le_choose_mul_of_sized_intersecting h2r hsz hint
  have habs := Nat.add_one_mul_choose_eq (n - 1) (r - 1)
  rw [Nat.sub_add_cancel hn, Nat.sub_add_cancel hr] at habs
  refine Nat.le_of_mul_le_mul_right ?_ (by omega : 0 < n)
  calc #𝒜 * n ≤ n.choose r * r := hmul
    _ = n * (n - 1).choose (r - 1) := habs.symm
    _ = (n - 1).choose (r - 1) * n := Nat.mul_comm _ _

/-- `[DecidableEq X]`-free Erdős–Ko–Rado binomial bound via `Set.Intersecting` on
`((↑) : Finset X → Set X) '' 𝒜`. -/
theorem card_le_choose_pred_of_sized_of_intersecting_coe {X : Type*} [Fintype X]
    {𝒜 : Finset (Finset X)} {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X)
    (hsz : (𝒜 : Set (Finset X)).Sized r)
    (hint : (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting) :
    #𝒜 ≤ (Fintype.card X - 1).choose (r - 1) := by
  classical
  exact card_le_choose_pred_of_sized_intersecting hr h2r hsz (intersecting_image_coe.mp hint)

end ErdosKoRado

end PaperLib.Finset

namespace PaperLib.Nat

/-- For `1 ≤ r` and `r < n`, the Erdős–Ko–Rado star bound `(n - 1).choose (r - 1)` is strictly
smaller than the full slice size `n.choose r`. -/
theorem choose_pred_lt_choose {n r : ℕ} (hr : 1 ≤ r) (hrn : r < n) :
    (n - 1).choose (r - 1) < n.choose r := by
  have hn : 1 ≤ n := by omega
  obtain ⟨n', rfl⟩ := Nat.exists_eq_add_of_le' hn
  obtain ⟨r', rfl⟩ := Nat.exists_eq_add_of_le' hr
  simp only [Nat.add_sub_cancel]
  rw [Nat.choose_succ_succ']
  exact Nat.lt_add_of_pos_right (Nat.choose_pos (by omega))

end PaperLib.Nat

namespace PaperLib.Finset

section SharpnessAndWitnesses

/-- Every `r`-uniform star family `starFamily x₀ r` is `r`-sized (`Set.Sized r`). -/
theorem sized_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    (starFamily x₀ r : Set (Finset X)).Sized r :=
  fun _A hA ↦ (mem_starFamily.mp hA).1

/-- Every star family `starFamily x₀ r` is intersecting (`Set.Intersecting`). -/
theorem intersecting_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) (r : ℕ) :
    (starFamily x₀ r : Set (Finset X)).Intersecting :=
  fun _A hA _B hB ↦ Finset.not_disjoint_iff.mpr ⟨x₀, (mem_starFamily.mp hA).2,
    (mem_starFamily.mp hB).2⟩

/-- For `1 ≤ r` and any `x₀ ∈ X`, `#(starFamily x₀ r) = (Fintype.card X - 1).choose (r - 1)`. -/
theorem card_starFamily {X : Type*} [Fintype X] [DecidableEq X] (x₀ : X) {r : ℕ} (hr : 1 ≤ r) :
    #(starFamily x₀ r) = (Fintype.card X - 1).choose (r - 1) := by
  have hbij : #(starFamily x₀ r) = #((Finset.univ.erase x₀).powersetCard (r - 1)) := by
    refine Finset.card_nbij' (fun A ↦ A.erase x₀) (fun B ↦ insert x₀ B) ?_ ?_ ?_ ?_
    · intro A hA
      rw [Finset.mem_coe, mem_starFamily] at hA
      rw [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun y hy ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hy).1, Finset.mem_univ y⟩, ?_⟩
      rw [Finset.card_erase_of_mem hA.2, hA.1]
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      have hx₀B : x₀ ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      rw [Finset.mem_coe, mem_starFamily, Finset.card_insert_of_notMem hx₀B, hB.2,
        Nat.sub_add_cancel hr]
      exact ⟨rfl, Finset.mem_insert_self x₀ B⟩
    · intro A hA
      rw [Finset.mem_coe, mem_starFamily] at hA
      exact Finset.insert_erase hA.2
    · intro B hB
      rw [Finset.mem_coe, Finset.mem_powersetCard] at hB
      have hx₀B : x₀ ∉ B := fun hx ↦ (Finset.mem_erase.mp (hB.1 hx)).1 rfl
      exact Finset.erase_insert hx₀B
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ x₀),
    Finset.card_univ]

/-- **Sharpness of Erdős–Ko–Rado**: whenever `1 ≤ r` and `2 * r ≤ Fintype.card X`, there exists an
`r`-uniform intersecting family on `X` attaining `#𝒜 = (Fintype.card X - 1).choose (r - 1)`. -/
theorem exists_sized_intersecting_card_eq_choose_pred {X : Type*} [Fintype X] [DecidableEq X]
    {r : ℕ} (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (𝒜 : Set (Finset X)).Intersecting ∧
      #𝒜 = (Fintype.card X - 1).choose (r - 1) := by
  have hpos : 0 < Fintype.card X := by omega
  obtain ⟨x₀⟩ := Fintype.card_pos_iff.mp hpos
  exact ⟨starFamily x₀ r, sized_starFamily x₀ r, intersecting_starFamily x₀ r,
    card_starFamily x₀ hr⟩

/-- `[DecidableEq X]`-free Erdős–Ko–Rado sharpness witness via `Set.Intersecting` on
`((↑) : Finset X → Set X) '' 𝒜`. -/
theorem exists_sized_intersecting_coe_card_eq_choose_pred {X : Type*} [Fintype X] {r : ℕ}
    (hr : 1 ≤ r) (h2r : 2 * r ≤ Fintype.card X) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting ∧
      #𝒜 = (Fintype.card X - 1).choose (r - 1) := by
  classical
  obtain ⟨𝒜, hsz, hint, hcard⟩ := exists_sized_intersecting_card_eq_choose_pred hr h2r
  exact ⟨𝒜, hsz, intersecting_image_coe.mpr hint, hcard⟩

/-- When `Fintype.card X < 2 * r`, the complete `r`-uniform slice `Finset.univ.powersetCard r` on
`X` is intersecting. -/
theorem intersecting_powersetCard_of_lt_two_mul {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (h2r : Fintype.card X < 2 * r) :
    ((Finset.univ.powersetCard r : Finset (Finset X)) : Set (Finset X)).Intersecting := by
  intro A hA B hB hdisj
  have hcardA : #A = r := (Finset.mem_powersetCard.mp hA).2
  have hcardB : #B = r := (Finset.mem_powersetCard.mp hB).2
  have hunion : #(A ∪ B) = 2 * r := by
    rw [Finset.card_union_of_disjoint hdisj, hcardA, hcardB, Nat.two_mul]
  have hle : #(A ∪ B) ≤ Fintype.card X := (A ∪ B).card_le_univ
  omega

/-- `[DecidableEq X]`-free intersectingness of `Finset.univ.powersetCard r` when
`Fintype.card X < 2 * r`. -/
theorem intersecting_coe_powersetCard_of_lt_two_mul {X : Type*} [Fintype X] {r : ℕ}
    (h2r : Fintype.card X < 2 * r) :
    (((↑) : Finset X → Set X) ''
      ((Finset.univ.powersetCard r : Finset (Finset X)) : Set (Finset X))).Intersecting := by
  classical
  exact intersecting_image_coe.mpr (intersecting_powersetCard_of_lt_two_mul h2r)

/-- **Threshold sharpness of `2 * r ≤ Fintype.card X`**: whenever `r < Fintype.card X` and
`Fintype.card X < 2 * r`, there exists an `r`-uniform intersecting family `𝒜` on `X` of cardinality
`(Fintype.card X).choose r` strictly exceeding `(Fintype.card X - 1).choose (r - 1)`. -/
theorem exists_sized_intersecting_gt_choose_pred {X : Type*} [Fintype X] [DecidableEq X] {r : ℕ}
    (hrn : r < Fintype.card X) (h2r : Fintype.card X < 2 * r) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (𝒜 : Set (Finset X)).Intersecting ∧
      #𝒜 = (Fintype.card X).choose r ∧
      (Fintype.card X - 1).choose (r - 1) < #𝒜 := by
  have hr : 1 ≤ r := by omega
  refine ⟨Finset.univ.powersetCard r, Set.sized_powersetCard Finset.univ r,
    intersecting_powersetCard_of_lt_two_mul h2r, ?_, ?_⟩
  · rw [Finset.card_powersetCard, Finset.card_univ]
  · rw [Finset.card_powersetCard, Finset.card_univ]
    exact PaperLib.Nat.choose_pred_lt_choose hr hrn

/-- `[DecidableEq X]`-free threshold sharpness of `2 * r ≤ Fintype.card X` when
`r < Fintype.card X < 2 * r`. -/
theorem exists_sized_intersecting_coe_gt_choose_pred {X : Type*} [Fintype X] {r : ℕ}
    (hrn : r < Fintype.card X) (h2r : Fintype.card X < 2 * r) :
    ∃ 𝒜 : Finset (Finset X),
      (𝒜 : Set (Finset X)).Sized r ∧
      (((↑) : Finset X → Set X) '' (𝒜 : Set (Finset X))).Intersecting ∧
      #𝒜 = (Fintype.card X).choose r ∧
      (Fintype.card X - 1).choose (r - 1) < #𝒜 := by
  classical
  obtain ⟨𝒜, hsz, hint, hcard, hlt⟩ := exists_sized_intersecting_gt_choose_pred hrn h2r
  exact ⟨𝒜, hsz, intersecting_image_coe.mpr hint, hcard, hlt⟩

/-- Concrete `[Nontrivial]` positive and negative witnesses on `Fin 4` at `r = 2`:
`starFamily 0 2` is `2`-uniform, intersecting of maximum size `3` and contains exactly `2` cyclic
arcs of length `2`, whereas the complementary cyclic-arc pair `{finCyclicArc 4 2 0,
finCyclicArc 4 2 2}` is `2`-uniform of size `2` and NOT intersecting. -/
theorem exists_nontrivial_starFamily_and_non_intersecting_fin_four :
    Nontrivial (Fin 4) ∧
      (starFamily (0 : Fin 4) 2 : Set (Finset (Fin 4))).Sized 2 ∧
      (starFamily (0 : Fin 4) 2 : Set (Finset (Fin 4))).Intersecting ∧
      #(starFamily (0 : Fin 4) 2) = 3 ∧
      #(Finset.univ.filter (fun a : Fin 4 ↦ finCyclicArc 4 2 a ∈ starFamily (0 : Fin 4) 2)) = 2 ∧
      (({finCyclicArc 4 2 0, finCyclicArc 4 2 2} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).Sized 2 ∧
      ¬ (({finCyclicArc 4 2 0, finCyclicArc 4 2 2} : Finset (Finset (Fin 4))) :
        Set (Finset (Fin 4))).Intersecting := by
  refine ⟨inferInstance, sized_starFamily 0 2, intersecting_starFamily 0 2, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · intro A hA
    rcases Finset.mem_insert.mp hA with rfl | hA'
    · exact card_finCyclicArc (by omega) 0
    · rw [Finset.mem_singleton.mp hA']
      exact card_finCyclicArc (by omega) 2
  · intro hint
    exact hint (Finset.mem_insert_self _ _)
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
      (disjoint_finCyclicArc_zero_of_le (by omega) (by decide) (by decide))

/-- **Middle-slice non-star extremal witness (`n = 2 * r = 4`)**: on the nontrivial ground set
`Fin 4` with `r = 2`, the triangle `{{0, 1}, {1, 2}, {0, 2}}` is `2`-uniform and intersecting of
maximum Erdős–Ko–Rado cardinality `3`, yet has empty total intersection and differs from
`starFamily x₀ 2` for every `x₀ : Fin 4`. -/
theorem exists_nontrivial_non_star_sized_intersecting_fin_four :
    let 𝒜 : Finset (Finset (Fin 4)) := {{0, 1}, {1, 2}, {0, 2}}
    Nontrivial (Fin 4) ∧
      (𝒜 : Set (Finset (Fin 4))).Sized 2 ∧
      (𝒜 : Set (Finset (Fin 4))).Intersecting ∧
      #𝒜 = (Fintype.card (Fin 4) - 1).choose (2 - 1) ∧
      (∀ x₀ : Fin 4, ∃ A ∈ 𝒜, x₀ ∉ A) ∧
      (∀ x₀ : Fin 4, 𝒜 ≠ starFamily x₀ 2) := by
  dsimp only
  have hsz : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))), #A = 2 := by decide
  have hint : ∀ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))),
      ∀ B ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))), ¬ Disjoint A B := by decide
  have hno_center : ∀ x₀ : Fin 4, ∃ A ∈ ({{0, 1}, {1, 2}, {0, 2}} : Finset (Finset (Fin 4))),
      x₀ ∉ A := by decide
  refine ⟨inferInstance, hsz, hint, by decide, hno_center, ?_⟩
  intro x₀ hEq
  obtain ⟨A, hA, hx₀A⟩ := hno_center x₀
  exact hx₀A (mem_starFamily.mp (hEq ▸ hA)).2

/-- Concrete `[Nontrivial]` threshold-sharpness witness on `Fin 3` at `r = 2` (`3 < 2 * 2`): the
complete `2`-uniform slice `Finset.univ.powersetCard 2` is `2`-sized and intersecting of size
`3 > (3 - 1).choose (2 - 1) = 2`. -/
theorem exists_nontrivial_threshold_sharpness_fin_three :
    Nontrivial (Fin 3) ∧
      ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) : Set (Finset (Fin 3))).Sized 2 ∧
      ((Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) :
        Set (Finset (Fin 3))).Intersecting ∧
      (Fintype.card (Fin 3) - 1).choose (2 - 1) <
        #(Finset.univ.powersetCard 2 : Finset (Finset (Fin 3))) :=
  ⟨inferInstance, Set.sized_powersetCard Finset.univ 2,
    intersecting_powersetCard_of_lt_two_mul (X := Fin 3) (r := 2) (by decide), by decide⟩

end SharpnessAndWitnesses

end PaperLib.Finset

end
