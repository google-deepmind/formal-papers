module

public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# Gähler `n`-Norms and `n`-Normed Real Vector Spaces

This module defines Gähler's `n`-norms (`2 ≤ n`) and `n`-normed real vector spaces, together with
the tuple-prepending constructor `PaperLib.nnormCons`, the reduced head/last-coordinate
constructor `PaperLib.NNorm.ofHeadLast`, the full slot-update and `nnormCons` algebraic calculus,
the family of auxiliary seminorms `PaperLib.NNorm.seminorm`, and the centered Gähler balls
`PaperLib.NNorm.ball`.

## Main definitions

- `PaperLib.nnormCons`: prepends a primary vector `x : X` at coordinate `0` to an `(n - 1)`-tuple
  `μ : Fin (n - 1) → X`.
- `PaperLib.NNorm`: bundled Gähler `n`-norm (`2 ≤ n`) on a real vector space `X`, equipped with
  `FunLike`, extensionality `PaperLib.NNorm.ext`, and `PaperLib.NNorm.ofHeadLast`.
- `PaperLib.NNorm.seminorm`, `PaperLib.NNorm.ball`: auxiliary `(n - 1)`-parameter seminorm family
  and Gähler centered balls.
- `PaperLib.NNormedSpace`, `PaperLib.nnorm`: typeclass for `n`-normed real vector spaces whose
  uniformity and locally convex topology are induced by `PaperLib.NNorm.seminorm`.

## Main results

- `PaperLib.nnormCons_zero`, `PaperLib.nnormCons_succ_mk`, `PaperLib.nnormCons_succ`,
  `PaperLib.function_update_zero_nnormCons`: `nnormCons` evaluation and update identities.
- `PaperLib.NNorm.apply_nonneg`, `PaperLib.NNorm.apply_pos_iff`,
  `PaperLib.NNorm.map_update_smul_any`, `PaperLib.NNorm.map_update_neg_any`,
  `PaperLib.NNorm.map_update_sub_le`, `PaperLib.NNorm.abs_sub_map_update_le`,
  `PaperLib.NNorm.apply_eq_zero_of_apply_eq_zero`, `PaperLib.NNorm.apply_eq_zero_of_eq`,
  `PaperLib.NNorm.map_update_add_smul`, `PaperLib.NNorm.map_update_add_sum_smul`,
  `PaperLib.NNorm.map_nnormCons_eq_zero_of_not_linearIndependent`,
  `PaperLib.NNorm.map_nnormCons_sub_shift`,
  `PaperLib.NNorm.seminorm_eq_zero_of_not_linearIndependent`,
  `PaperLib.NNorm.seminorm_apply_eq_zero_iff_mem_span`, `PaperLib.NNorm.ball_eq_seminorm_ball`:
  slot calculus for Gähler `n`-norms and ball correspondence.
- `PaperLib.nnorm_eq_zero_iff`, `PaperLib.nnorm_nonneg`, `PaperLib.nnorm_update_add_smul`,
  `PaperLib.nnorm_nnormCons_sub_shift`: ambient `nnorm` calculus lemmas.

## References

- S. Gähler, *Lineare 2-normierte Räume*, Math. Nachr. **28** (1964), 1–43.
- S. Gähler, *Untersuchungen über verallgemeinerte $m$-metrische Räume. I*, Math. Nachr. **40**
  (1969), 165–189.
- A. Misiak, *$n$-Inner Product Spaces*, Math. Nachr. **140** (1989), 299–319.
- H. Gunawan and M. Mashadi, *On $n$-normed spaces*, Int. J. Math. Math. Sci. **27** (2001),
  no. 10, 631–639.
* Sibel Ersan, *A variation of continuity in $n$-normed spaces*, arXiv:2211.16026 (2022) (source
  licensed under CC BY 4.0).
-/

public section

namespace PaperLib

/-! ### Tuple prepending `nnormCons` -/

section NNormCons

/-- Prepends a primary vector `x : X` to an `(n - 1)`-tuple of auxiliary vectors
`μ : Fin (n - 1) → X`, yielding a tuple `Fin n → X` sending index `0` to `x` and index `j + 1`
to `μ j`. -/
@[expose]
def nnormCons {n : ℕ} {X : Type*} (x : X) (μ : Fin (n - 1) → X) (i : Fin n) : X :=
  if h : i.val = 0 then x else μ ⟨i.val - 1, by omega⟩

/-- Definitional unfolding of `nnormCons` at index `i : Fin n`. -/
theorem nnormCons_def {n : ℕ} {X : Type*} (x : X) (μ : Fin (n - 1) → X) (i : Fin n) :
    nnormCons x μ i = if h : i.val = 0 then x else μ ⟨i.val - 1, by omega⟩ := rfl

/-- Evaluating `nnormCons x μ` at index `0` yields the head vector `x`. -/
@[simp, grind =]
theorem nnormCons_zero {n : ℕ} {X : Type*} (hn : 0 < n) (x : X) (μ : Fin (n - 1) → X) :
    nnormCons x μ ⟨0, hn⟩ = x := rfl

/-- Evaluating `nnormCons x μ` at a successor index `j + 1` yields `μ j`. -/
@[simp, grind =]
theorem nnormCons_succ_mk {n : ℕ} {X : Type*} (x : X) (μ : Fin (n - 1) → X)
    (j : ℕ) (hj : j + 1 < n) :
    nnormCons x μ ⟨j + 1, hj⟩ = μ ⟨j, by omega⟩ := by
  simp [nnormCons]

/-- On `Fin (m + 1)`, `nnormCons` agrees with `Fin.cons`. -/
theorem nnormCons_succ {m : ℕ} {X : Type*} (x : X) (μ : Fin m → X) :
    nnormCons (n := m + 1) x μ = Fin.cons x μ := by
  ext i
  refine Fin.cases rfl (fun j ↦ ?_) i
  rw [Fin.cons_succ]
  exact nnormCons_succ_mk (n := m + 1) x μ j.val (Nat.add_lt_add_right j.isLt 1)

/-- Updating coordinate `0` of `nnormCons x μ` to `y` yields `nnormCons y μ`. -/
theorem function_update_zero_nnormCons {n : ℕ} {X : Type*} (hn : 0 < n) (x y : X)
    (μ : Fin (n - 1) → X) :
    Function.update (nnormCons x μ) ⟨0, hn⟩ y = nnormCons y μ := by
  ext ⟨i, hi⟩
  rcases i with _ | j
  · rfl
  · rw [Function.update_of_ne (Fin.ne_of_val_ne (Nat.succ_ne_zero j))]
    simp

end NNormCons

/-! ### Bundled Gähler `n`-norms -/

/-- A Gähler `n`-norm (`2 ≤ n`) on a real vector space `X`: a real-valued function on `n`-tuples
`Fin n → X` vanishing precisely on linearly dependent tuples, invariant under permutations of
coordinates, homogeneous with respect to real scalars in each coordinate, and subadditive in each
coordinate. -/
structure NNorm (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X] where
  /-- Dimension order bound `2 ≤ n`. -/
  two_le : 2 ≤ n
  /-- Underlying `n`-norm evaluation on `n`-tuples in `X`. -/
  toFun : (Fin n → X) → ℝ
  /-- An `n`-tuple has `n`-norm zero if and only if it is linearly dependent over `ℝ`. -/
  eq_zero_iff' (v : Fin n → X) : toFun v = 0 ↔ ¬ LinearIndependent ℝ v
  /-- Permutation invariance across all `n` coordinates. -/
  map_perm' (v : Fin n → X) (σ : Equiv.Perm (Fin n)) : toFun (v ∘ σ) = toFun v
  /-- Real-scalar homogeneity in each coordinate `i : Fin n`. -/
  map_update_smul' (v : Fin n → X) (i : Fin n) (c : ℝ) :
    toFun (Function.update v i (c • v i)) = |c| * toFun v
  /-- Triangle inequality (subadditivity) in each coordinate `i : Fin n`. -/
  map_update_add_le' (v : Fin n → X) (i : Fin n) (x y : X) :
    toFun (Function.update v i (x + y)) ≤
      toFun (Function.update v i x) + toFun (Function.update v i y)

namespace NNorm

section Core

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]

/-- Coercion of an `NNorm n X` to a function `(Fin n → X) → ℝ`. -/
instance instFunLike : FunLike (NNorm n X) (Fin n → X) ℝ where
  coe := NNorm.toFun
  coe_injective N₁ N₂ h := by cases N₁; cases N₂; congr

/-- Extensionality for Gähler `n`-norms: two `n`-norms agreeing on all `n`-tuples are equal. -/
@[ext]
theorem ext {N₁ N₂ : NNorm n X} (h : ∀ v, N₁ v = N₂ v) : N₁ = N₂ :=
  DFunLike.ext N₁ N₂ h

@[simp]
theorem coe_mk (hn : 2 ≤ n) (f : (Fin n → X) → ℝ) (hzero hperm hsmul hadd) :
    ⇑(NNorm.mk hn f hzero hperm hsmul hadd) = f := rfl

/-- Constructs a Gähler `n`-norm from linear-dependence vanishing, permutation invariance,
homogeneity in the last coordinate `n - 1`, and subadditivity in the first coordinate via
`nnormCons`, upgrading the slot axioms to arbitrary coordinates by transposition symmetry. -/
@[expose]
def ofHeadLast (hn : 2 ≤ n) (f : (Fin n → X) → ℝ)
    (heq_zero : ∀ v : Fin n → X, f v = 0 ↔ ¬ LinearIndependent ℝ v)
    (hperm : ∀ (v : Fin n → X) (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = f v)
    (hsmul_last : ∀ (v : Fin n → X) (c : ℝ),
      f (Function.update v ⟨n - 1, by omega⟩ (c • v ⟨n - 1, by omega⟩)) = |c| * f v)
    (hadd_head : ∀ (x y : X) (μ : Fin (n - 1) → X),
      f (nnormCons (x + y) μ) ≤ f (nnormCons x μ) + f (nnormCons y μ)) :
    NNorm n X where
  two_le := hn
  toFun := f
  eq_zero_iff' := heq_zero
  map_perm' := hperm
  map_update_smul' v i c := by
    let last : Fin n := ⟨n - 1, by omega⟩
    let σ : Equiv.Perm (Fin n) := Equiv.swap i last
    have hcomp : (Function.update v i (c • v i)) ∘ σ =
        Function.update (v ∘ σ) last (c • (v ∘ σ) last) := by
      ext k
      by_cases hk : k = last
      · subst hk; simp [σ]
      · have hσk : σ k ≠ i := fun hEq ↦ hk (by simpa [σ] using congrArg σ hEq)
        simp [Function.update_of_ne hk, Function.update_of_ne hσk]
    rw [← hperm (Function.update v i (c • v i)) σ, hcomp, hsmul_last (v ∘ σ) c, hperm v σ]
  map_update_add_le' v i x y := by
    let z0 : Fin n := ⟨0, by omega⟩
    let τ : Equiv.Perm (Fin n) := Equiv.swap z0 i
    let μ : Fin (n - 1) → X := fun j ↦ v (τ ⟨j.val + 1, by omega⟩)
    have hcons : ∀ u : X, (Function.update v i u) ∘ τ = nnormCons u μ := by
      intro u; ext ⟨k, hk⟩
      rcases k with _ | j
      · change Function.update v i u (τ z0) = nnormCons u μ z0; simp [τ, z0]
      · have hne0 : (⟨j + 1, hk⟩ : Fin n) ≠ z0 := Fin.ne_of_val_ne (Nat.succ_ne_zero j)
        have hτne : τ ⟨j + 1, hk⟩ ≠ i := fun hEq ↦ hne0 (by simpa [τ] using congrArg τ hEq)
        simp [Function.update_of_ne hτne, μ]
    rw [← hperm (Function.update v i (x + y)) τ, ← hperm (Function.update v i x) τ,
      ← hperm (Function.update v i y) τ, hcons (x + y), hcons x, hcons y]
    exact hadd_head x y μ

@[simp, grind =]
theorem ofHeadLast_apply (hn : 2 ≤ n) (f : (Fin n → X) → ℝ)
    (heq_zero : ∀ v : Fin n → X, f v = 0 ↔ ¬ LinearIndependent ℝ v)
    (hperm : ∀ (v : Fin n → X) (σ : Equiv.Perm (Fin n)), f (v ∘ σ) = f v)
    (hsmul_last : ∀ (v : Fin n → X) (c : ℝ),
      f (Function.update v ⟨n - 1, by omega⟩ (c • v ⟨n - 1, by omega⟩)) = |c| * f v)
    (hadd_head : ∀ (x y : X) (μ : Fin (n - 1) → X),
      f (nnormCons (x + y) μ) ≤ f (nnormCons x μ) + f (nnormCons y μ))
    (v : Fin n → X) :
    ofHeadLast hn f heq_zero hperm hsmul_last hadd_head v = f v := rfl

/-- Strict positivity `0 < n` of the arity of an `n`-norm. -/
theorem pos (N : NNorm n X) : 0 < n := by have h := N.two_le; omega

/-- An `n`-tuple has `n`-norm zero if and only if it is linearly dependent over `ℝ`. -/
theorem apply_eq_zero_iff (N : NNorm n X) (v : Fin n → X) :
    N v = 0 ↔ ¬ LinearIndependent ℝ v := N.eq_zero_iff' v

/-- An `n`-tuple has nonzero `n`-norm if and only if it is linearly independent over `ℝ`. -/
theorem apply_ne_zero_iff (N : NNorm n X) (v : Fin n → X) :
    N v ≠ 0 ↔ LinearIndependent ℝ v := by
  rw [Ne, N.apply_eq_zero_iff, Classical.not_not]

/-- Permutation invariance of an `n`-norm across all coordinates. -/
@[simp, grind =]
theorem map_perm (N : NNorm n X) (v : Fin n → X) (σ : Equiv.Perm (Fin n)) :
    N (v ∘ σ) = N v := N.map_perm' v σ

/-- Real-scalar homogeneity when scaling coordinate `i` of `v`. -/
@[simp, grind =]
theorem map_update_smul (N : NNorm n X) (v : Fin n → X) (i : Fin n) (c : ℝ) :
    N (Function.update v i (c • v i)) = |c| * N v := N.map_update_smul' v i c

/-- Real-scalar homogeneity when replacing coordinate `i` of `v` by `c • x`. -/
theorem map_update_smul_any (N : NNorm n X) (v : Fin n → X) (i : Fin n) (c : ℝ) (x : X) :
    N (Function.update v i (c • x)) = |c| * N (Function.update v i x) := by
  simpa using N.map_update_smul (Function.update v i x) i c

/-- Negation invariance when replacing coordinate `i` of `v` by `-x`. -/
@[simp, grind =]
theorem map_update_neg_any (N : NNorm n X) (v : Fin n → X) (i : Fin n) (x : X) :
    N (Function.update v i (-x)) = N (Function.update v i x) := by
  rw [← neg_one_smul ℝ x, N.map_update_smul_any, abs_neg, abs_one, one_mul]

/-- Subadditivity (triangle inequality) in coordinate `i`. -/
theorem map_update_add_le (N : NNorm n X) (v : Fin n → X) (i : Fin n) (x y : X) :
    N (Function.update v i (x + y)) ≤
      N (Function.update v i x) + N (Function.update v i y) :=
  N.map_update_add_le' v i x y

/-- Subtraction triangle inequality in coordinate `i`. -/
theorem map_update_sub_le (N : NNorm n X) (v : Fin n → X) (i : Fin n) (x y : X) :
    N (Function.update v i (x - y)) ≤
      N (Function.update v i x) + N (Function.update v i y) := by
  rw [sub_eq_add_neg, ← N.map_update_neg_any v i y]
  exact N.map_update_add_le v i x (-y)

/-- Reverse triangle inequality in coordinate `i`. -/
theorem abs_sub_map_update_le (N : NNorm n X) (v : Fin n → X) (i : Fin n) (x y : X) :
    |N (Function.update v i x) - N (Function.update v i y)| ≤
      N (Function.update v i (x - y)) := by
  rw [abs_sub_le_iff]
  refine ⟨?_, ?_⟩
  · have h := N.map_update_add_le v i (x - y) y
    rw [sub_add_cancel] at h; linarith
  · have h := N.map_update_add_le v i (y - x) x
    rw [sub_add_cancel, ← neg_sub x y, N.map_update_neg_any] at h; linarith

/-- If any coordinate of `v` is `0`, then `N v = 0`. -/
theorem apply_eq_zero_of_apply_eq_zero (N : NNorm n X) {v : Fin n → X} {i : Fin n}
    (h : v i = 0) : N v = 0 :=
  (N.apply_eq_zero_iff v).mpr fun hv ↦ hv.ne_zero i h

/-- Evaluating an `n`-norm on the zero tuple yields `0`. -/
@[simp, grind =]
theorem map_zero_tuple (N : NNorm n X) : N 0 = 0 :=
  N.apply_eq_zero_of_apply_eq_zero (i := ⟨0, N.pos⟩) rfl

/-- Updating any coordinate `i` to `0` yields `n`-norm `0`. -/
@[simp, grind =]
theorem map_update_zero (N : NNorm n X) (v : Fin n → X) (i : Fin n) :
    N (Function.update v i 0) = 0 :=
  N.apply_eq_zero_of_apply_eq_zero (Function.update_self i 0 v)

/-- If two distinct coordinates of `v` coincide, then `N v = 0`. -/
theorem apply_eq_zero_of_eq (N : NNorm n X) {v : Fin n → X} {i j : Fin n}
    (hij : i ≠ j) (h : v i = v j) : N v = 0 :=
  (N.apply_eq_zero_iff v).mpr fun hv ↦ hij (hv.injective h)

/-- Every Gähler `n`-norm is nonnegative: `0 ≤ N v` follows from `0 = N(v₀ + (-v₀), …) ≤ 2 N v`. -/
theorem apply_nonneg (N : NNorm n X) (v : Fin n → X) : 0 ≤ N v := by
  let i0 : Fin n := ⟨0, N.pos⟩
  have h0 : (0 : ℝ) = N (Function.update v i0 (v i0 + -v i0)) := by
    rw [add_neg_cancel, N.map_update_zero]
  have hle := N.map_update_add_le v i0 (v i0) (-v i0)
  rw [← h0, N.map_update_neg_any, Function.update_eq_self] at hle
  linarith

/-- An `n`-tuple has strictly positive `n`-norm if and only if it is linearly independent over
`ℝ`. -/
theorem apply_pos_iff (N : NNorm n X) (v : Fin n → X) :
    0 < N v ↔ LinearIndependent ℝ v := by
  rw [(N.apply_nonneg v).lt_iff_ne', N.apply_ne_zero_iff]

/-- Elementary shearing invariance: adding a scalar multiple of `v j` (`i ≠ j`) to coordinate `i`
preserves the `n`-norm. -/
theorem map_update_add_smul (N : NNorm n X) (v : Fin n → X) {i j : Fin n} (hij : i ≠ j)
    (c : ℝ) : N (Function.update v i (v i + c • v j)) = N v := by
  have hle (w : Fin n → X) (d : ℝ) : N (Function.update w i (w i + d • w j)) ≤ N w := by
    have hdup : N (Function.update w i (w j)) = 0 :=
      N.apply_eq_zero_of_eq hij (by simp [hij.symm])
    calc N (Function.update w i (w i + d • w j))
      _ ≤ N (Function.update w i (w i)) + N (Function.update w i (d • w j)) :=
          N.map_update_add_le w i (w i) (d • w j)
      _ = N w := by rw [Function.update_eq_self, N.map_update_smul_any, hdup, mul_zero, add_zero]
  refine le_antisymm (hle v c) ?_
  simpa [hij.symm, neg_smul] using hle (Function.update v i (v i + c • v j)) (-c)

/-- Multi-slot shearing invariance: adding any linear combination `∑ j ∈ s, c j • v j` over
`s : Finset (Fin n)` with `i ∉ s` to coordinate `i` preserves the `n`-norm. -/
theorem map_update_add_sum_smul (N : NNorm n X) (v : Fin n → X) {i : Fin n} {s : Finset (Fin n)}
    (hi : i ∉ s) (c : Fin n → ℝ) :
    N (Function.update v i (v i + ∑ j ∈ s, c j • v j)) = N v := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hjs ih =>
    have hij : i ≠ j := fun h ↦ hi (h ▸ Finset.mem_insert_self j s)
    have his : i ∉ s := fun h ↦ hi (Finset.mem_insert_of_mem h)
    let w : Fin n → X := Function.update v i (v i + ∑ k ∈ s, c k • v k)
    have hw_upd : Function.update v i (v i + ∑ k ∈ insert j s, c k • v k) =
        Function.update w i (w i + c j • w j) := by
      rw [Finset.sum_insert hjs, ← add_assoc]
      have hwi : w i = v i + ∑ k ∈ s, c k • v k := Function.update_self _ _ _
      have hwj : w j = v j := Function.update_of_ne hij.symm _ _
      rw [hwi, hwj, add_right_comm]
      ext k
      by_cases hk : k = i
      · subst hk; simp [w]
      · simp [w, hk]
    rw [hw_upd, N.map_update_add_smul w hij (c j), ih his]

@[simp, grind =]
theorem map_nnormCons_zero (N : NNorm n X) (μ : Fin (n - 1) → X) :
    N (nnormCons 0 μ) = 0 :=
  N.apply_eq_zero_of_apply_eq_zero (nnormCons_zero N.pos 0 μ)

@[simp, grind =]
theorem map_nnormCons_smul (N : NNorm n X) (c : ℝ) (x : X) (μ : Fin (n - 1) → X) :
    N (nnormCons (c • x) μ) = |c| * N (nnormCons x μ) := by
  rw [← function_update_zero_nnormCons N.pos x (c • x) μ, N.map_update_smul_any,
    function_update_zero_nnormCons]

@[simp, grind =]
theorem map_nnormCons_neg (N : NNorm n X) (x : X) (μ : Fin (n - 1) → X) :
    N (nnormCons (-x) μ) = N (nnormCons x μ) := by
  rw [← neg_one_smul ℝ x, N.map_nnormCons_smul, abs_neg, abs_one, one_mul]

/-- Symmetry under swapping subtraction order in the primary coordinate of `nnormCons`. -/
theorem map_nnormCons_sub_comm (N : NNorm n X) (x y : X) (μ : Fin (n - 1) → X) :
    N (nnormCons (x - y) μ) = N (nnormCons (y - x) μ) := by
  rw [← neg_sub y x, N.map_nnormCons_neg]

/-- Subadditivity in the primary coordinate of `nnormCons`. -/
theorem map_nnormCons_add_le (N : NNorm n X) (x y : X) (μ : Fin (n - 1) → X) :
    N (nnormCons (x + y) μ) ≤ N (nnormCons x μ) + N (nnormCons y μ) := by
  rw [← function_update_zero_nnormCons N.pos 0 (x + y) μ,
    ← function_update_zero_nnormCons N.pos 0 x μ,
    ← function_update_zero_nnormCons N.pos 0 y μ]
  exact N.map_update_add_le (nnormCons 0 μ) ⟨0, N.pos⟩ x y

/-- If the auxiliary `(n - 1)`-tuple `μ` is linearly dependent over `ℝ`, then `N (nnormCons x μ)`
vanishes for every `x : X`. -/
theorem map_nnormCons_eq_zero_of_not_linearIndependent (N : NNorm n X) (x : X)
    {μ : Fin (n - 1) → X} (hμ : ¬ LinearIndependent ℝ μ) :
    N (nnormCons x μ) = 0 := by
  rw [N.apply_eq_zero_iff]
  intro hv
  refine hμ ?_
  have hinj : Function.Injective (fun j : Fin (n - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin n)) := by
    intro j₁ j₂ h; ext; simpa using congrArg Fin.val h
  have hcomp := hv.comp (fun j : Fin (n - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin n)) hinj
  have heq : (nnormCons x μ) ∘ (fun j : Fin (n - 1) ↦ (⟨j.val + 1, by omega⟩ : Fin n)) = μ := by
    ext j; simp
  rwa [heq] at hcomp

private lemma map_add_smul_pivot (N : NNorm n X) (u : Fin n → X) (i₀ : Fin n)
    (c : Fin n → ℝ) (hc : c i₀ = 0) :
    N (fun i ↦ u i + c i • u i₀) = N u := by
  suffices ∀ k ≤ n, N (fun i : Fin n ↦ if i.val < k then u i + c i • u i₀ else u i) = N u by
    simpa [Fin.is_lt] using this n le_rfl
  intro k hk
  induction k with
  | zero => simp
  | succ k ih =>
    let fk : Fin n → X := fun i ↦ if i.val < k then u i + c i • u i₀ else u i
    let ik : Fin n := ⟨k, hk⟩
    by_cases hik : ik = i₀
    · have hstep : (fun i : Fin n ↦ if i.val < k + 1 then u i + c i • u i₀ else u i) = fk := by
        ext i
        by_cases hi : i = ik
        · subst hi; simp [fk, ik, hik ▸ hc]
        · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [fk, hiff]
      rw [hstep]; exact ih (Nat.le_of_succ_le hk)
    · have hfki₀ : fk i₀ = u i₀ := by simp [fk, hc]
      have hfkik : fk ik = u ik := by simp [fk, ik]
      have hstep : (fun i : Fin n ↦ if i.val < k + 1 then u i + c i • u i₀ else u i) =
          Function.update fk ik (fk ik + c ik • fk i₀) := by
        ext i
        by_cases hi : i = ik
        · subst hi; simp [ik, hfkik, hfki₀]
        · have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          have hiff : (i.val < k + 1) ↔ (i.val < k) := by omega
          simp [Function.update_of_ne hi, fk, hiff]
      rw [hstep, N.map_update_add_smul fk hik (c ik)]
      exact ih (Nat.le_of_succ_le hk)

/-- Translation identity converting Gähler's `(a - x, v₁ - x, …, v_{n-1} - x)` expression into
`(x - a, v₁ - a, …, v_{n-1} - a)`. -/
theorem map_nnormCons_sub_shift (N : NNorm n X) (a x : X) (v : Fin (n - 1) → X) :
    N (nnormCons (a - x) (fun j ↦ v j - x)) = N (nnormCons (x - a) (fun j ↦ v j - a)) := by
  let u : Fin n → X := nnormCons (a - x) (fun j ↦ v j - a)
  let i₀ : Fin n := ⟨0, N.pos⟩
  let c : Fin n → ℝ := fun i ↦ if i = i₀ then 0 else 1
  have hshift : nnormCons (a - x) (fun j ↦ v j - x) = fun i ↦ u i + c i • u i₀ := by
    ext ⟨i, hi⟩
    rcases i with _ | j
    · change nnormCons (a - x) (fun k ↦ v k - x) i₀ = u i₀ + c i₀ • u i₀; simp [u, i₀, c]
    · have hne : (⟨j + 1, hi⟩ : Fin n) ≠ i₀ := Fin.ne_of_val_ne (Nat.succ_ne_zero j)
      simp [u, i₀, c, hne]
  rw [hshift, N.map_add_smul_pivot u i₀ c (by simp [c]), N.map_nnormCons_sub_comm a x]

/-! ### Auxiliary seminorms and Gähler centered balls -/

/-- The family of auxiliary seminorms `μ ↦ (x ↦ N (nnormCons x μ))` on `X` indexed by
`(n - 1)`-tuples `μ : Fin (n - 1) → X`. -/
@[expose]
def seminorm (N : NNorm n X) : SeminormFamily ℝ X (Fin (n - 1) → X) :=
  fun μ ↦ Seminorm.of (fun x ↦ N (nnormCons x μ))
    (fun x y ↦ N.map_nnormCons_add_le x y μ)
    (fun c x ↦ by rw [Real.norm_eq_abs, N.map_nnormCons_smul])

/-- Definitional unfolding of `NNorm.seminorm` at parameter tuple `μ`. -/
theorem seminorm_def (N : NNorm n X) (μ : Fin (n - 1) → X) :
    N.seminorm μ = Seminorm.of (fun x ↦ N (nnormCons x μ))
      (fun x y ↦ N.map_nnormCons_add_le x y μ)
      (fun c x ↦ by rw [Real.norm_eq_abs, N.map_nnormCons_smul]) := rfl

@[simp, grind =]
theorem seminorm_apply (N : NNorm n X) (μ : Fin (n - 1) → X) (x : X) :
    N.seminorm μ x = N (nnormCons x μ) := rfl

/-- When the auxiliary parameter tuple `μ` is linearly dependent over `ℝ`, the auxiliary seminorm
`N.seminorm μ` is identically zero. -/
theorem seminorm_eq_zero_of_not_linearIndependent (N : NNorm n X) {μ : Fin (n - 1) → X}
    (hμ : ¬ LinearIndependent ℝ μ) : N.seminorm μ = 0 := by
  ext x; simp [N.map_nnormCons_eq_zero_of_not_linearIndependent x hμ]

/-- When the auxiliary parameter tuple `μ` is linearly independent over `ℝ`, the auxiliary seminorm
`N.seminorm μ x` vanishes if and only if `x` lies in the `ℝ`-span of `Set.range μ`. -/
theorem seminorm_apply_eq_zero_iff_mem_span (N : NNorm n X) {μ : Fin (n - 1) → X}
    (hμ : LinearIndependent ℝ μ) (x : X) :
    N.seminorm μ x = 0 ↔ x ∈ Submodule.span ℝ (Set.range μ) := by
  obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' N.pos
  subst hm
  rw [seminorm_apply, N.apply_eq_zero_iff, nnormCons_succ]
  constructor
  · intro hdep
    obtain ⟨c, hc, i₀, hi₀⟩ := Fintype.not_linearIndependent_iff.mp hdep
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    by_cases hc0 : c 0 = 0
    · rw [hc0, zero_smul, zero_add] at hc
      have hcj : ∀ j : Fin m, c j.succ = 0 := Fintype.linearIndependent_iff.mp hμ _ hc
      exact absurd (Fin.cases hc0 hcj i₀) hi₀
    · have hx : x = ∑ j : Fin m, (-(c 0)⁻¹ * c j.succ) • μ j := by
        have h1 : c 0 • x = -∑ j : Fin m, c j.succ • μ j := eq_neg_of_add_eq_zero_left hc
        rw [← inv_smul_smul₀ hc0 x, h1, smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← neg_smul, smul_smul]
      rw [hx]
      exact Submodule.sum_mem _ fun j _ ↦
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
  · intro hx hli
    obtain ⟨c, hc⟩ := Submodule.mem_span_range_iff_exists_fun ℝ |>.mp hx
    let d : Fin (m + 1) → ℝ := Fin.cons 1 (-c)
    have hsum : ∑ i : Fin (m + 1), d i • (Fin.cons x μ : Fin (m + 1) → X) i = 0 := by
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ, one_smul, Pi.neg_apply, neg_smul,
        Finset.sum_neg_distrib, d, ← sub_eq_add_neg]
      exact sub_eq_zero.mpr hc.symm
    have hd0 := Fintype.linearIndependent_iff.mp hli d hsum 0
    norm_num [d] at hd0

/-- The centered Gähler `α`-ball around `a : X` with auxiliary vectors `v : Fin (n - 1) → X`,
defined as `{x : X | N (nnormCons (a - x) (fun j ↦ v j - x)) < α}`. -/
@[expose]
def ball (N : NNorm n X) (α : ℝ) (a : X) (v : Fin (n - 1) → X) : Set X :=
  {x : X | N (nnormCons (a - x) (fun j ↦ v j - x)) < α}

/-- Definitional unfolding of `NNorm.ball`. -/
theorem ball_def (N : NNorm n X) (α : ℝ) (a : X) (v : Fin (n - 1) → X) :
    N.ball α a v = {x : X | N (nnormCons (a - x) (fun j ↦ v j - x)) < α} := rfl

@[simp, grind =]
theorem mem_ball (N : NNorm n X) {α : ℝ} {a x : X} {v : Fin (n - 1) → X} :
    x ∈ N.ball α a v ↔ N (nnormCons (a - x) (fun j ↦ v j - x)) < α := Iff.rfl

/-- Every Gähler ball `N.ball α a v` coincides with the `Seminorm.ball` centered at `a` of radius
`α` for the shifted auxiliary seminorm `N.seminorm (fun j ↦ v j - a)`. -/
theorem ball_eq_seminorm_ball (N : NNorm n X) (α : ℝ) (a : X) (v : Fin (n - 1) → X) :
    N.ball α a v = (N.seminorm (fun j ↦ v j - a)).ball a α := by
  ext x; simp [N.map_nnormCons_sub_shift a x v]

end Core

end NNorm

/-! ### `n`-Normed real vector spaces and ambient `nnorm` -/

/-- A real vector space `X` of dimension at least `n` (`2 ≤ n`) equipped with a Gähler `n`-norm
whose auxiliary seminorms `x ↦ ‖x, μ₁, …, μ_{n-1}‖` induce the locally convex topology and
additive-group uniformity of `X`. -/
class NNormedSpace (n : ℕ) (X : Type*) [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] where
  /-- Underlying bundled `n`-norm on `X`. -/
  toNNorm : NNorm n X
  /-- Existence of `n` linearly independent vectors in `X` (`n ≤ dim_ℝ X`). -/
  exists_linearIndependent : ∃ v : Fin n → X, LinearIndependent ℝ v
  /-- Compatibility of the topology on `X` with the family of auxiliary `n`-norm seminorms. -/
  withSeminorms : WithSeminorms toNNorm.seminorm

/-- Evaluates the ambient `n`-norm on an `n`-tuple `v : Fin n → X` in an `n`-normed space `X`. -/
@[expose]
def nnorm {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
    [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X] (v : Fin n → X) : ℝ :=
  (NNormedSpace.toNNorm (n := n) (X := X)) v

section AmbientNNorm

variable {n : ℕ} {X : Type*} [AddCommGroup X] [Module ℝ X]
  [UniformSpace X] [IsUniformAddGroup X] [NNormedSpace n X]

/-- Definitional unfolding of `nnorm` in terms of `NNormedSpace.toNNorm`. -/
theorem nnorm_def (v : Fin n → X) :
    nnorm v = (NNormedSpace.toNNorm (n := n) (X := X)) v := rfl

@[simp, grind =]
theorem NNormedSpace.toNNorm_apply (v : Fin n → X) :
    (NNormedSpace.toNNorm (n := n) (X := X)) v = nnorm v := rfl

/-- An `n`-tuple in an `n`-normed space has `nnorm` zero if and only if it is linearly dependent
over `ℝ`. -/
theorem nnorm_eq_zero_iff {v : Fin n → X} : nnorm v = 0 ↔ ¬ LinearIndependent ℝ v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_eq_zero_iff v

/-- An `n`-tuple in an `n`-normed space has nonzero `nnorm` if and only if it is linearly
independent over `ℝ`. -/
theorem nnorm_ne_zero_iff {v : Fin n → X} : nnorm v ≠ 0 ↔ LinearIndependent ℝ v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_ne_zero_iff v

/-- An `n`-tuple in an `n`-normed space has strictly positive `nnorm` if and only if it is
linearly independent over `ℝ`. -/
theorem nnorm_pos_iff {v : Fin n → X} : 0 < nnorm v ↔ LinearIndependent ℝ v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_pos_iff v

/-- Nonnegativity of the ambient `n`-norm on every `n`-tuple. -/
theorem nnorm_nonneg (v : Fin n → X) : 0 ≤ nnorm v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_nonneg v

@[simp, grind =]
theorem nnorm_comp_perm (v : Fin n → X) (σ : Equiv.Perm (Fin n)) : nnorm (v ∘ σ) = nnorm v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_perm v σ

@[simp, grind =]
theorem nnorm_update_smul (v : Fin n → X) (i : Fin n) (c : ℝ) :
    nnorm (Function.update v i (c • v i)) = |c| * nnorm v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_smul v i c

/-- Real-scalar homogeneity of `nnorm` when replacing coordinate `i` of `v` by `c • x`. -/
theorem nnorm_update_smul_any (v : Fin n → X) (i : Fin n) (c : ℝ) (x : X) :
    nnorm (Function.update v i (c • x)) = |c| * nnorm (Function.update v i x) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_smul_any v i c x

@[simp, grind =]
theorem nnorm_update_neg_any (v : Fin n → X) (i : Fin n) (x : X) :
    nnorm (Function.update v i (-x)) = nnorm (Function.update v i x) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_neg_any v i x

/-- Subadditivity of `nnorm` in coordinate `i`. -/
theorem nnorm_update_add_le (v : Fin n → X) (i : Fin n) (x y : X) :
    nnorm (Function.update v i (x + y)) ≤
      nnorm (Function.update v i x) + nnorm (Function.update v i y) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_add_le v i x y

/-- Subtraction triangle inequality for `nnorm` in coordinate `i`. -/
theorem nnorm_update_sub_le (v : Fin n → X) (i : Fin n) (x y : X) :
    nnorm (Function.update v i (x - y)) ≤
      nnorm (Function.update v i x) + nnorm (Function.update v i y) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_sub_le v i x y

/-- Reverse triangle inequality for `nnorm` in coordinate `i`. -/
theorem abs_sub_nnorm_update_le (v : Fin n → X) (i : Fin n) (x y : X) :
    |nnorm (Function.update v i x) - nnorm (Function.update v i y)| ≤
      nnorm (Function.update v i (x - y)) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).abs_sub_map_update_le v i x y

/-- If any coordinate of `v` vanishes, then `nnorm v = 0`. -/
theorem nnorm_eq_zero_of_apply_eq_zero {v : Fin n → X} {i : Fin n} (h : v i = 0) : nnorm v = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_eq_zero_of_apply_eq_zero h

@[simp, grind =]
theorem nnorm_zero : nnorm (0 : Fin n → X) = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_zero_tuple

@[simp, grind =]
theorem nnorm_update_zero (v : Fin n → X) (i : Fin n) : nnorm (Function.update v i 0) = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_zero v i

/-- If two distinct coordinates of `v` coincide, then `nnorm v = 0`. -/
theorem nnorm_eq_zero_of_eq {v : Fin n → X} {i j : Fin n} (hij : i ≠ j) (h : v i = v j) :
    nnorm v = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).apply_eq_zero_of_eq hij h

/-- Elementary shearing invariance for `nnorm`: adding `c • v j` (`i ≠ j`) to coordinate `i`
preserves `nnorm`. -/
theorem nnorm_update_add_smul (v : Fin n → X) {i j : Fin n} (hij : i ≠ j) (c : ℝ) :
    nnorm (Function.update v i (v i + c • v j)) = nnorm v :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_update_add_smul v hij c

@[simp, grind =]
theorem nnorm_nnormCons_zero (μ : Fin (n - 1) → X) : nnorm (n := n) (nnormCons 0 μ) = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_zero μ

@[simp, grind =]
theorem nnorm_nnormCons_smul (c : ℝ) (x : X) (μ : Fin (n - 1) → X) :
    nnorm (n := n) (nnormCons (c • x) μ) = |c| * nnorm (n := n) (nnormCons x μ) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_smul c x μ

@[simp, grind =]
theorem nnorm_nnormCons_neg (x : X) (μ : Fin (n - 1) → X) :
    nnorm (n := n) (nnormCons (-x) μ) = nnorm (n := n) (nnormCons x μ) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_neg x μ

/-- Symmetry of `nnorm` under swapping subtraction order in the primary coordinate of
`nnormCons`. -/
theorem nnorm_nnormCons_sub_comm (x y : X) (μ : Fin (n - 1) → X) :
    nnorm (n := n) (nnormCons (x - y) μ) = nnorm (n := n) (nnormCons (y - x) μ) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_sub_comm x y μ

/-- Subadditivity of `nnorm` in the primary coordinate of `nnormCons`. -/
theorem nnorm_nnormCons_add_le (x y : X) (μ : Fin (n - 1) → X) :
    nnorm (n := n) (nnormCons (x + y) μ) ≤
      nnorm (n := n) (nnormCons x μ) + nnorm (n := n) (nnormCons y μ) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_add_le x y μ

/-- If `μ` is linearly dependent over `ℝ`, then `nnorm (nnormCons x μ) = 0` for every `x : X`. -/
theorem nnorm_nnormCons_eq_zero_of_not_linearIndependent (x : X) {μ : Fin (n - 1) → X}
    (hμ : ¬ LinearIndependent ℝ μ) : nnorm (n := n) (nnormCons x μ) = 0 :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_eq_zero_of_not_linearIndependent x hμ

/-- Translation identity for `nnorm` converting `(a - x, v₁ - x, …, v_{n-1} - x)` into
`(x - a, v₁ - a, …, v_{n-1} - a)`. -/
theorem nnorm_nnormCons_sub_shift (a x : X) (v : Fin (n - 1) → X) :
    nnorm (n := n) (nnormCons (a - x) (fun j ↦ v j - x)) =
      nnorm (n := n) (nnormCons (x - a) (fun j ↦ v j - a)) :=
  (NNormedSpace.toNNorm (n := n) (X := X)).map_nnormCons_sub_shift a x v

/-- Evaluating the auxiliary seminorm of `NNormedSpace.toNNorm` at `μ` and `x` agrees with
`nnorm (nnormCons x μ)`. -/
@[grind =]
theorem seminorm_toNNorm_apply (μ : Fin (n - 1) → X) (x : X) :
    (NNormedSpace.toNNorm (n := n) (X := X)).seminorm μ x = nnorm (n := n) (nnormCons x μ) := rfl

end AmbientNNorm

end PaperLib
