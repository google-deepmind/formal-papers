module

public import PaperLib.Data.Rat.DyadicRing
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.Convex.Extreme
public import Mathlib.Analysis.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.Midpoint

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Commutative Binary Modes and Dyadic Convex Sets

Foundational theory of commutative binary modes ($\mathcal{CB}$-modes) and dyadic convexity in
modules over the dyadic rationals $\mathbb{D} = \mathbb{Z}[1/2]$, built directly on Mathlib's
canonical `midpoint Dyadic`, `Convex Dyadic`, `convexHull Dyadic`, and `Set.extremePoints Dyadic`:

1. **Commutative binary modes (`Convex.IsCommBinaryMode`)**: idempotent, commutative, entropic
   binary operations $(M, \circ)$, homomorphisms (`Convex.IsCommBinaryModeHom`), and bundled
   isomorphisms (`Convex.CommBinaryModeEquiv`), instantiated canonically on every
   $\mathbb{D}$-module via `midpoint Dyadic` (`Convex.instIsCommBinaryModeMidpointDyadic`).
2. **Dyadic convexity and midpoint closure (`Convex.dyadic_iff_midpoint_closed`)**: equivalence
   between `Convex Dyadic S` and closure under `midpoint Dyadic`, finite nonnegative $\mathbb{D}$-
   convex combinations (`Convex.dyadic_sum_mem`), finite-sum characterization of
   `convexHull Dyadic s` (`Convex.mem_convexHull_dyadic_iff_exists_finset`), and preimage bridges
   from real and rational convexity (`Convex.dyadic_preimage_toReal`,
   `Convex.dyadic_preimage_toRat`).
3. **Preservation of combinations and intrinsic extreme points**: preservation of finite nonnegative
   $\mathbb{D}$-convex combinations under midpoint-preserving maps on $\mathbb{D}$-convex subsets
   (`Convex.map_sum_of_mapsTo_midpoint`, `Convex.isCommBinaryModeHom_midpoint_map_sum`),
   characterization of `Set.extremePoints Dyadic S` via midpoints
   (`Convex.mem_extremePoints_dyadic_iff_midpoint`), transport under midpoint bijections
   (`Convex.bijOn_extremePoints_dyadic_of_midpoint_bijOn`), and unit-interval witnesses.

## Main declarations

- `Convex.IsCommBinaryMode`, `Convex.IsCommBinaryModeHom`, `Convex.CommBinaryModeEquiv`
- `Convex.instIsCommBinaryModeMidpointDyadic`, `Convex.two_smul_midpoint_dyadic`,
  `Convex.midpoint_dyadic_eq_iff`
- `Convex.dyadic_iff_midpoint_closed`, `Convex.dyadic_sum_mem`,
  `Convex.mem_convexHull_dyadic_iff_exists_finset`, `Convex.dyadic_preimage_toReal`,
  `Convex.dyadic_preimage_toRat`
- `Convex.map_sum_of_mapsTo_midpoint`, `Convex.isCommBinaryModeHom_midpoint_map_sum`,
  `Convex.mem_extremePoints_dyadic_iff_midpoint`,
  `Convex.bijOn_extremePoints_dyadic_of_midpoint_bijOn`

## References

* A. Mućka, A. B. Romanowska, *Geometry of dyadic polygons II: isomorphisms of dyadic
  triangles*, arXiv:2510.07244 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Convex

open scoped Dyadic

/-! ### 1. Commutative Binary Modes and Midpoint Operations -/

/-- A binary operation `op : M → M → M` is a commutative binary mode ($\mathcal{CB}$-mode) if it
is idempotent, commutative, and entropic (medial). -/
class IsCommBinaryMode {M : Type*} (op : M → M → M) : Prop where
  idem : ∀ x : M, op x x = x
  comm : ∀ x y : M, op x y = op y x
  entropic : ∀ x y z w : M, op (op x y) (op z w) = op (op x z) (op y w)

/-- A map `f : M → N` is a homomorphism of binary operations `(M, opM) → (N, opN)` if it
commutes with the binary operations. -/
def IsCommBinaryModeHom {M N : Type*} (opM : M → M → M) (opN : N → N → N) (f : M → N) : Prop :=
  ∀ x y : M, f (opM x y) = opN (f x) (f y)

/-- Explicit unfolding of `Convex.IsCommBinaryModeHom`. -/
theorem isCommBinaryModeHom_iff {M N : Type*} {opM : M → M → M} {opN : N → N → N} {f : M → N} :
    IsCommBinaryModeHom opM opN f ↔ ∀ x y : M, f (opM x y) = opN (f x) (f y) :=
  Iff.rfl

/-- Pointwise evaluation of a `Convex.IsCommBinaryModeHom`. -/
theorem IsCommBinaryModeHom.map_op {M N : Type*} {opM : M → M → M} {opN : N → N → N} {f : M → N}
    (hf : IsCommBinaryModeHom opM opN f) (x y : M) :
    f (opM x y) = opN (f x) (f y) :=
  hf x y

/-- The identity map is a homomorphism of binary operations. -/
theorem isCommBinaryModeHom_id {M : Type*} (op : M → M → M) :
    IsCommBinaryModeHom op op id :=
  fun _ _ ↦ rfl

/-- Composition of binary-operation homomorphisms. -/
theorem IsCommBinaryModeHom.comp {M N P : Type*}
    {opM : M → M → M} {opN : N → N → N} {opP : P → P → P}
    {g : N → P} {f : M → N}
    (hg : IsCommBinaryModeHom opN opP g) (hf : IsCommBinaryModeHom opM opN f) :
    IsCommBinaryModeHom opM opP (g ∘ f) :=
  fun x y ↦ by simp [hg.map_op, hf.map_op]

/-- A bundled isomorphism between sets equipped with binary operations `opM` and `opN`. -/
@[ext]
structure CommBinaryModeEquiv {M N : Type*} (opM : M → M → M) (opN : N → N → N)
    extends M ≃ N where
  map_op' : ∀ x y : M, toFun (opM x y) = opN (toFun x) (toFun y)

namespace CommBinaryModeEquiv

instance instEquivLike {M N : Type*} {opM : M → M → M} {opN : N → N → N} :
    EquivLike (CommBinaryModeEquiv opM opN) M N where
  coe e := e.toEquiv
  inv e := e.toEquiv.symm
  left_inv e := e.toEquiv.left_inv
  right_inv e := e.toEquiv.right_inv
  coe_injective' e₁ e₂ h₁ _ := by
    cases e₁
    cases e₂
    congr
    exact DFunLike.coe_injective h₁

/-- Coercion of `CommBinaryModeEquiv` agrees with the underlying `Equiv`. -/
theorem coe_toEquiv {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) :
    ⇑e.toEquiv = e :=
  rfl

/-- Evaluation of a constructed `CommBinaryModeEquiv`. -/
@[simp, grind =]
theorem coe_mk {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (f : M ≃ N) (hf : ∀ x y : M, f (opM x y) = opN (f x) (f y)) :
    ⇑(mk f hf) = f :=
  rfl

/-- A `CommBinaryModeEquiv` preserves the binary operation. -/
theorem map_op {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) (x y : M) :
    e (opM x y) = opN (e x) (e y) :=
  e.map_op' x y

/-- The underlying function of a `CommBinaryModeEquiv` is a `Convex.IsCommBinaryModeHom`. -/
theorem isCommBinaryModeHom {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) :
    IsCommBinaryModeHom opM opN e :=
  e.map_op'

/-- The identity isomorphism of a binary operation. -/
def refl {M : Type*} (op : M → M → M) : CommBinaryModeEquiv op op where
  toEquiv := Equiv.refl M
  map_op' _ _ := rfl

/-- Evaluation of `CommBinaryModeEquiv.refl`. -/
@[simp, grind =]
theorem refl_apply {M : Type*} (op : M → M → M) (x : M) :
    refl op x = x :=
  rfl

/-- Inverse of a binary-operation isomorphism. -/
def symm {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) : CommBinaryModeEquiv opN opM where
  toEquiv := e.toEquiv.symm
  map_op' x y := by
    apply e.toEquiv.injective
    have hmap : e.toEquiv (opM (e.toEquiv.symm x) (e.toEquiv.symm y)) =
        opN (e.toEquiv (e.toEquiv.symm x)) (e.toEquiv (e.toEquiv.symm y)) := e.map_op' _ _
    change e.toEquiv (e.toEquiv.symm (opN x y)) =
      e.toEquiv (opM (e.toEquiv.symm x) (e.toEquiv.symm y))
    rw [e.toEquiv.apply_symm_apply, hmap, e.toEquiv.apply_symm_apply, e.toEquiv.apply_symm_apply]

/-- Evaluation of the inverse at `e x`. -/
@[simp, grind =]
theorem symm_apply_apply {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) (x : M) :
    e.symm (e x) = x := by
  change e.toEquiv.symm (e.toEquiv x) = x
  exact e.toEquiv.symm_apply_apply x

/-- Evaluation of `e` at `e.symm y`. -/
@[simp, grind =]
theorem apply_symm_apply {M N : Type*} {opM : M → M → M} {opN : N → N → N}
    (e : CommBinaryModeEquiv opM opN) (y : N) :
    e (e.symm y) = y := by
  change e.toEquiv (e.toEquiv.symm y) = y
  exact e.toEquiv.apply_symm_apply y

/-- Composition of binary-operation isomorphisms. -/
def trans {M N P : Type*} {opM : M → M → M} {opN : N → N → N} {opP : P → P → P}
    (e₁ : CommBinaryModeEquiv opM opN) (e₂ : CommBinaryModeEquiv opN opP) :
    CommBinaryModeEquiv opM opP where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_op' x y := by
    change e₂ (e₁ (opM x y)) = opP (e₂ (e₁ x)) (e₂ (e₁ y))
    rw [e₁.map_op, e₂.map_op]

/-- Evaluation of `CommBinaryModeEquiv.trans`. -/
@[simp, grind =]
theorem trans_apply {M N P : Type*} {opM : M → M → M} {opN : N → N → N} {opP : P → P → P}
    (e₁ : CommBinaryModeEquiv opM opN) (e₂ : CommBinaryModeEquiv opN opP) (x : M) :
    e₁.trans e₂ x = e₂ (e₁ x) :=
  rfl

end CommBinaryModeEquiv

/-- Every `Dyadic`-module carries a canonical commutative binary mode under `midpoint Dyadic`. -/
instance instIsCommBinaryModeMidpointDyadic {M : Type*} [AddCommGroup M] [Module Dyadic M] :
    IsCommBinaryMode (midpoint (P := M) Dyadic) where
  idem := midpoint_self Dyadic
  comm := by intro x y; apply midpoint_comm
  entropic x y z w := by
    simp only [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two, ← smul_add, smul_smul]
    rw [add_add_add_comm]

/-- Doubling `midpoint Dyadic x y` recovers `x + y`. -/
theorem two_smul_midpoint_dyadic {M : Type*} [AddCommGroup M] [Module Dyadic M] (x y : M) :
    (2 : Dyadic) • midpoint Dyadic x y = x + y := by
  rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two, smul_smul, Dyadic.two_mul_step_one, one_smul]

/-- In a `Dyadic`-module, `midpoint Dyadic x y = z` if and only if `x + y = (2 : Dyadic) • z`. -/
theorem midpoint_dyadic_eq_iff {M : Type*} [AddCommGroup M] [Module Dyadic M] (x y z : M) :
    midpoint Dyadic x y = z ↔ x + y = (2 : Dyadic) • z := by
  constructor
  · rintro rfl
    exact (two_smul_midpoint_dyadic x y).symm
  · intro h
    rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two, h, smul_smul, Dyadic.step_one_mul_two,
      one_smul]

/-! ### 2. Dyadic Convexity, Midpoint Closure, and Finite Convex Combinations -/

private lemma midpoint_closed_dyadic_grid {M : Type*} [AddCommGroup M] [Module Dyadic M]
    {S : Set M} (hmid : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → midpoint Dyadic x y ∈ S) :
    ∀ k : ℕ, ∀ m : ℕ, m ≤ 2 ^ k → ∀ ⦃x y : M⦄, x ∈ S → y ∈ S →
      (1 - (m : Dyadic) * Dyadic.step k) • x + ((m : Dyadic) * Dyadic.step k) • y ∈ S := by
  intro k
  induction k with
  | zero =>
    intro m hm x y hx hy
    have hm' : m = 0 ∨ m = 1 := by omega
    rcases hm' with rfl | rfl
    · simpa using hx
    · simpa [Dyadic.step_zero] using hy
  | succ k ih =>
    intro m hm x y hx hy
    have hstep_succ : Dyadic.step ((k + 1 : ℕ) : ℤ) = Dyadic.step 1 * Dyadic.step (k : ℤ) := by
      rw [Nat.cast_add_one, add_comm, Dyadic.step_add]
    have h1 : (1 : Dyadic) = Dyadic.step 1 * 2 := Dyadic.step_one_mul_two.symm
    rcases le_or_gt m (2 ^ k) with hle | hgt
    · have hz := ih m hle hx hy
      have hm_eq :
          midpoint Dyadic x
            ((1 - (m : Dyadic) * Dyadic.step k) • x + ((m : Dyadic) * Dyadic.step k) • y) =
          (1 - (m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • x +
            ((m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • y := by
        calc
          midpoint Dyadic x
              ((1 - (m : Dyadic) * Dyadic.step k) • x + ((m : Dyadic) * Dyadic.step k) • y)
              = (Dyadic.step 1 + Dyadic.step 1 * (1 - (m : Dyadic) * Dyadic.step k)) • x +
                  (Dyadic.step 1 * ((m : Dyadic) * Dyadic.step k)) • y := by
                rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two]
                module
          _ = (1 - (m : Dyadic) * (Dyadic.step 1 * Dyadic.step k)) • x +
                ((m : Dyadic) * (Dyadic.step 1 * Dyadic.step k)) • y := by
                congr 2
                · calc
                    Dyadic.step 1 + Dyadic.step 1 * (1 - (m : Dyadic) * Dyadic.step k)
                        = Dyadic.step 1 * 2 -
                            (m : Dyadic) * (Dyadic.step 1 * Dyadic.step k) := by ring
                    _ = 1 - (m : Dyadic) * (Dyadic.step 1 * Dyadic.step k) := by rw [← h1]
                · ring
          _ = (1 - (m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • x +
                ((m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • y := by
                rw [hstep_succ]
      rw [← hm_eq]
      exact hmid hx hz
    · set m' := m - 2 ^ k
      have hm'_le : m' ≤ 2 ^ k := by
        have : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by ring
        omega
      have hm_split : (m : Dyadic) = (m' : Dyadic) + (2 : Dyadic) ^ k := by
        have hnat : m = m' + 2 ^ k := by omega
        exact_mod_cast hnat
      have hpow_step : (2 : Dyadic) ^ k * Dyadic.step (k : ℤ) = 1 := by
        rw [← Dyadic.twoPow_natCast, Dyadic.step_eq_twoPow_neg, ← Units.val_mul,
          ← Dyadic.twoPow_add, add_neg_cancel, Dyadic.twoPow_zero, Units.val_one]
      have hz := ih m' hm'_le hx hy
      have hm_eq :
          midpoint Dyadic
            ((1 - (m' : Dyadic) * Dyadic.step k) • x + ((m' : Dyadic) * Dyadic.step k) • y) y =
          (1 - (m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • x +
            ((m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • y := by
        calc
          midpoint Dyadic
              ((1 - (m' : Dyadic) * Dyadic.step k) • x + ((m' : Dyadic) * Dyadic.step k) • y) y
              = (Dyadic.step 1 * (1 - (m' : Dyadic) * Dyadic.step k)) • x +
                  (Dyadic.step 1 * ((m' : Dyadic) * Dyadic.step k) + Dyadic.step 1) • y := by
                rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two]
                module
          _ = (1 - ((m' : Dyadic) + (2 : Dyadic) ^ k) * (Dyadic.step 1 * Dyadic.step k)) • x +
                (((m' : Dyadic) + (2 : Dyadic) ^ k) * (Dyadic.step 1 * Dyadic.step k)) • y := by
                congr 2
                · calc
                    Dyadic.step 1 * (1 - (m' : Dyadic) * Dyadic.step k)
                        = Dyadic.step 1 * 2 - Dyadic.step 1 * 1 -
                            (m' : Dyadic) * (Dyadic.step 1 * Dyadic.step k) := by ring
                    _ = 1 - Dyadic.step 1 * ((2 : Dyadic) ^ k * Dyadic.step k) -
                            (m' : Dyadic) * (Dyadic.step 1 * Dyadic.step k) := by
                          rw [← h1, ← hpow_step]
                    _ = 1 - ((m' : Dyadic) + (2 : Dyadic) ^ k) *
                            (Dyadic.step 1 * Dyadic.step k) := by ring
                · calc
                    Dyadic.step 1 * ((m' : Dyadic) * Dyadic.step k) + Dyadic.step 1
                        = (m' : Dyadic) * (Dyadic.step 1 * Dyadic.step k) +
                            Dyadic.step 1 * ((2 : Dyadic) ^ k * Dyadic.step k) := by
                          rw [hpow_step, mul_one]
                          ring
                    _ = ((m' : Dyadic) + (2 : Dyadic) ^ k) *
                            (Dyadic.step 1 * Dyadic.step k) := by ring
          _ = (1 - (m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • x +
                ((m : Dyadic) * Dyadic.step ((k + 1 : ℕ) : ℤ)) • y := by
                rw [hstep_succ, hm_split]
      rw [← hm_eq]
      exact hmid hz hy

/-- A subset of a `Dyadic`-module is `Dyadic`-convex if and only if it is closed under
`midpoint Dyadic`. -/
theorem dyadic_iff_midpoint_closed {M : Type*} [AddCommGroup M] [Module Dyadic M]
    {S : Set M} :
    Convex Dyadic S ↔ ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → midpoint Dyadic x y ∈ S := by
  refine ⟨fun hS _ _ hx hy ↦ hS.midpoint_mem hx hy, fun hmid ↦ convex_iff_add_mem.mpr ?_⟩
  intro x hx y hy a b ha hb hab
  have hb_mem : b.toRat ∈ Set.range Dyadic.toRat := ⟨b, rfl⟩
  rw [Dyadic.range_toRat_eq_div_two_pow, Set.mem_ofPred_eq] at hb_mem
  rcases hb_mem with ⟨n, k, hnk⟩
  have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
  have hb_nonneg : (0 : ℚ) ≤ b.toRat := by
    rw [← Dyadic.toRat_zero, Dyadic.toRat_le_toRat_iff]
    exact hb
  have hb_le_one : b.toRat ≤ 1 := by
    have hb_le : b ≤ 1 := by linarith
    rw [← Dyadic.toRat_one, Dyadic.toRat_le_toRat_iff]
    exact hb_le
  have hn_nonneg : 0 ≤ n := by
    rw [hnk, le_div_iff₀ h2k_pos, zero_mul] at hb_nonneg
    exact_mod_cast hb_nonneg
  have hn_le : n ≤ (2 : ℤ) ^ k := by
    rw [hnk, div_le_one h2k_pos] at hb_le_one
    exact_mod_cast hb_le_one
  lift n to ℕ using hn_nonneg with m
  have hm_le : m ≤ 2 ^ k := by exact_mod_cast hn_le
  have hb_eq : b = (m : Dyadic) * Dyadic.step (k : ℤ) := by
    apply Dyadic.ext
    rw [hnk, Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast,
      div_eq_mul_inv, Int.cast_natCast]
  have ha_eq : a = 1 - (m : Dyadic) * Dyadic.step (k : ℤ) := by
    rw [← hb_eq]
    linarith
  rw [ha_eq, hb_eq]
  exact midpoint_closed_dyadic_grid hmid k m hm_le hx hy

private lemma greedy_split_finset {ι : Type*} :
    ∀ (t : Finset ι) (B : ℕ) (c : ι → ℕ), B ≤ ∑ i ∈ t, c i →
      ∃ c₁ c₂ : ι → ℕ, (∀ i ∈ t, c₁ i + c₂ i = c i) ∧ ∑ i ∈ t, c₁ i = B := by
  classical
  intro t
  induction t using Finset.induction_on with
  | empty =>
    intro B c hB
    simp only [Finset.sum_empty] at hB
    have hB0 : B = 0 := by omega
    subst hB0
    exact ⟨fun _ ↦ 0, fun _ ↦ 0, by simp, rfl⟩
  | @insert a s ha ih =>
    intro B c hB
    rw [Finset.sum_insert ha] at hB
    set r := min B (c a)
    have hr_le_B : r ≤ B := min_le_left _ _
    have hr_le_ca : r ≤ c a := min_le_right _ _
    have hB' : B - r ≤ ∑ i ∈ s, c i := by omega
    obtain ⟨c₁', c₂', hc_add, hc_sum⟩ := ih (B - r) c hB'
    refine ⟨fun i ↦ if i = a then r else c₁' i,
      fun i ↦ if i = a then c a - r else c₂' i, ?_, ?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl | his
      · simp only [↓reduceIte]
        omega
      · have hne : i ≠ a := fun h ↦ ha (h ▸ his)
        simp only [hne, ↓reduceIte]
        exact hc_add i his
    · rw [Finset.sum_insert ha]
      simp only [↓reduceIte]
      have hcongr : ∑ i ∈ s, (if i = a then r else c₁' i) = ∑ i ∈ s, c₁' i :=
        Finset.sum_congr rfl fun i his ↦ ite_eq_right_iff.mpr fun h ↦ absurd (h ▸ his) ha
      rw [hcongr, hc_sum]
      omega

private lemma midpoint_closed_nat_sum {M : Type*} [AddCommGroup M] [Module Dyadic M]
    {S : Set M} (hmid : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → midpoint Dyadic x y ∈ S) :
    ∀ (k : ℕ) {ι : Type*} (t : Finset ι) (c : ι → ℕ) (v : ι → M),
      ∑ i ∈ t, c i = 2 ^ k → (∀ i ∈ t, c i ≠ 0 → v i ∈ S) →
        (Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • v i) ∈ S := by
  classical
  intro k
  induction k with
  | zero =>
    intro ι t c v hsum hv
    rw [pow_zero] at hsum
    have hne : ∑ i ∈ t, c i ≠ 0 := by omega
    obtain ⟨i₀, hi₀t, hi₀ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
    have hci₀_le : c i₀ ≤ ∑ i ∈ t, c i :=
      Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hi₀t
    have hci₀ : c i₀ = 1 := by omega
    have hrest : ∀ j ∈ t, j ≠ i₀ → c j = 0 := by
      intro j hj hne0
      have hsplit := Finset.add_sum_erase t c hi₀t
      have hzero : ∑ i ∈ t.erase i₀, c i = 0 := by omega
      exact (Finset.sum_eq_zero_iff.mp hzero) j (Finset.mem_erase.mpr ⟨hne0, hj⟩)
    have hsum_v : ∑ i ∈ t, (c i : Dyadic) • v i = v i₀ := by
      rw [Finset.sum_eq_single i₀]
      · simp [hci₀]
      · intro j hj hne0
        simp [hrest j hj hne0]
      · intro hnot
        exact absurd hi₀t hnot
    rw [hsum_v, Nat.cast_zero, Dyadic.step_zero, one_smul]
    exact hv i₀ hi₀t hi₀ne
  | @succ k ih =>
    intro ι t c v hsum hv
    have hle : 2 ^ k ≤ ∑ i ∈ t, c i := by
      rw [hsum, pow_succ]
      omega
    obtain ⟨c₁, c₂, hc_add, hc₁_sum⟩ := greedy_split_finset t (2 ^ k) c hle
    have hc₂_sum : ∑ i ∈ t, c₂ i = 2 ^ k := by
      have htot : ∑ i ∈ t, (c₁ i + c₂ i) = ∑ i ∈ t, c i :=
        Finset.sum_congr rfl fun i hi ↦ hc_add i hi
      rw [Finset.sum_add_distrib, hc₁_sum, hsum, pow_succ] at htot
      omega
    have hv₁ : ∀ i ∈ t, c₁ i ≠ 0 → v i ∈ S := fun i hi hc1 ↦ by
      have hci : c i ≠ 0 := by
        have := hc_add i hi
        omega
      exact hv i hi hci
    have hv₂ : ∀ i ∈ t, c₂ i ≠ 0 → v i ∈ S := fun i hi hc2 ↦ by
      have hci : c i ≠ 0 := by
        have := hc_add i hi
        omega
      exact hv i hi hci
    have hx₁ := ih t c₁ v hc₁_sum hv₁
    have hx₂ := ih t c₂ v hc₂_sum hv₂
    have hstep : Dyadic.step ((k + 1 : ℕ) : ℤ) = Dyadic.step 1 * Dyadic.step (k : ℤ) := by
      rw [Nat.cast_add_one, add_comm, Dyadic.step_add]
    have hcomb :
        midpoint Dyadic ((Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c₁ i : Dyadic) • v i))
          ((Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c₂ i : Dyadic) • v i)) =
        (Dyadic.step ((k + 1 : ℕ) : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • v i) := by
      rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two, ← smul_add, smul_smul, ← hstep,
        ← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [← add_smul, ← Nat.cast_add, hc_add i hi]
    rw [← hcomb]
    exact hmid hx₁ hx₂

private lemma exists_common_dyadic_denom {ι : Type*} (t : Finset ι) (w : ι → Dyadic)
    (hw0 : ∀ i ∈ t, 0 ≤ w i) :
    ∃ (k : ℕ) (c : ι → ℕ),
      ∀ i ∈ t, w i = (c i : Dyadic) * Dyadic.step (k : ℤ) := by
  classical
  have hsingle : ∀ i : ι, i ∈ t → ∃ (k : ℕ) (m : ℕ), w i = (m : Dyadic) * Dyadic.step (k : ℤ) := by
    intro i hi
    have hmem : (w i).toRat ∈ Set.range Dyadic.toRat := ⟨w i, rfl⟩
    rw [Dyadic.range_toRat_eq_div_two_pow, Set.mem_ofPred_eq] at hmem
    rcases hmem with ⟨m, k, hmk⟩
    have hm_nonneg : 0 ≤ m := by
      have h0 : (0 : ℚ) ≤ (w i).toRat := by
        rw [← Dyadic.toRat_zero, Dyadic.toRat_le_toRat_iff]
        exact hw0 i hi
      rw [hmk, le_div_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ k), zero_mul] at h0
      exact_mod_cast h0
    lift m to ℕ using hm_nonneg with mnat
    refine ⟨k, mnat, Dyadic.ext ?_⟩
    rw [hmk, Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast,
      div_eq_mul_inv, Int.cast_natCast]
  choose k_fn m_fn hkm using fun i (hi : i ∈ t) ↦ hsingle i hi
  let K := t.sup (fun i ↦ if hi : i ∈ t then k_fn i hi else 0)
  refine ⟨K, fun i ↦ if hi : i ∈ t then m_fn i hi * 2 ^ (K - k_fn i hi) else 0, fun i hi ↦ ?_⟩
  have hki : k_fn i hi ≤ K := by
    have hle := Finset.le_sup (f := fun j ↦ if hj : j ∈ t then k_fn j hj else 0) hi
    simpa [hi] using hle
  simp only [hi, ↓reduceDIte]
  apply Dyadic.ext
  have hwi := congrArg Dyadic.toRat (hkm i hi)
  rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast] at hwi
  rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, hwi]
  have hpow : (2 : ℚ) ^ K = (2 : ℚ) ^ k_fn i hi * (2 : ℚ) ^ (K - k_fn i hi) := by
    rw [← pow_add, add_tsub_cancel_of_le hki]
  rw [hpow]
  have hne1 : (2 : ℚ) ^ k_fn i hi ≠ 0 := by positivity
  have hne2 : (2 : ℚ) ^ (K - k_fn i hi) ≠ 0 := by positivity
  field_simp [hne1, hne2]

private lemma sum_nat_eq_two_pow_of_dyadic_sum_one {ι : Type*} {t : Finset ι} {w : ι → Dyadic}
    {k : ℕ} {c : ι → ℕ}
    (hwc : ∀ i ∈ t, w i = (c i : Dyadic) * Dyadic.step (k : ℤ))
    (hw1 : ∑ i ∈ t, w i = 1) :
    ∑ i ∈ t, c i = 2 ^ k := by
  have hsum : ((∑ i ∈ t, c i : ℕ) : Dyadic) * Dyadic.step (k : ℤ) = 1 := by
    calc
      ((∑ i ∈ t, c i : ℕ) : Dyadic) * Dyadic.step (k : ℤ)
          = ∑ i ∈ t, (c i : Dyadic) * Dyadic.step (k : ℤ) := by
        rw [Nat.cast_sum, Finset.sum_mul]
      _ = ∑ i ∈ t, w i := Finset.sum_congr rfl fun i hi ↦ (hwc i hi).symm
      _ = 1 := hw1
  have hrat := congrArg Dyadic.toRat hsum
  rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast,
    Dyadic.toRat_one, mul_inv_eq_one₀ (by positivity)] at hrat
  exact_mod_cast hrat

/-- A `Dyadic`-convex set contains every finite nonnegative `Dyadic`-convex combination of its
elements. -/
theorem dyadic_sum_mem {M ι : Type*} [AddCommGroup M] [Module Dyadic M] {S : Set M}
    (hS : Convex Dyadic S) {t : Finset ι} {w : ι → Dyadic} {v : ι → M}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hv : ∀ i ∈ t, v i ∈ S) :
    ∑ i ∈ t, w i • v i ∈ S := by
  obtain ⟨k, c, hwc⟩ := exists_common_dyadic_denom t w hw0
  have hc_sum : ∑ i ∈ t, c i = 2 ^ k := sum_nat_eq_two_pow_of_dyadic_sum_one hwc hw1
  have hmid : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → midpoint Dyadic x y ∈ S :=
    dyadic_iff_midpoint_closed.mp hS
  have hmem := midpoint_closed_nat_sum hmid k t c v hc_sum fun i hi _ ↦ hv i hi
  have hrewrite :
      (Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • v i) = ∑ i ∈ t, w i • v i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    rw [smul_smul, mul_comm, ← hwc i hi]
  rwa [← hrewrite]

/-- Characterization of `convexHull Dyadic s` as the set of all finite nonnegative `Dyadic`-convex
combinations of elements of `s`. -/
theorem mem_convexHull_dyadic_iff_exists_finset {M : Type*} [AddCommGroup M] [Module Dyadic M]
    {s : Set M} {x : M} :
    x ∈ convexHull Dyadic s ↔
      ∃ (t : Finset M) (w : M → Dyadic),
        (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ (↑t ⊆ s) ∧ ∑ y ∈ t, w y • y = x := by
  classical
  constructor
  · intro hx
    let H : Set M :=
      {z : M | ∃ (t : Finset M) (w : M → Dyadic),
        (∀ y ∈ t, 0 ≤ w y) ∧ ∑ y ∈ t, w y = 1 ∧ (↑t ⊆ s) ∧ ∑ y ∈ t, w y • y = z}
    have hsH : s ⊆ H := fun y hy ↦ ⟨{y}, fun _ ↦ 1, by simp, by simp, by simpa using hy, by simp⟩
    have hHconv : Convex Dyadic H := by
      refine convex_iff_add_mem.mpr ?_
      rintro u ⟨t₁, w₁, hw₁0, hw₁1, ht₁, rfl⟩ v ⟨t₂, w₂, hw₂0, hw₂1, ht₂, rfl⟩ a b ha hb hab
      refine ⟨t₁ ∪ t₂,
        fun y ↦ (if y ∈ t₁ then a * w₁ y else 0) + (if y ∈ t₂ then b * w₂ y else 0),
        fun y _ ↦ ?_, ?_, ?_, ?_⟩
      · change 0 ≤ (if y ∈ t₁ then a * w₁ y else 0) + (if y ∈ t₂ then b * w₂ y else 0)
        by_cases h1 : y ∈ t₁ <;> by_cases h2 : y ∈ t₂ <;> simp only [h1, h2, ↓reduceIte,
          add_zero, zero_add]
        · exact add_nonneg (mul_nonneg ha (hw₁0 y h1)) (mul_nonneg hb (hw₂0 y h2))
        · exact mul_nonneg ha (hw₁0 y h1)
        · exact mul_nonneg hb (hw₂0 y h2)
        · exact le_rfl
      · rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right,
          ← Finset.mul_sum, ← Finset.mul_sum, hw₁1, hw₂1, mul_one, mul_one, hab]
      · simp only [Finset.coe_union, Set.union_subset_iff]
        exact ⟨ht₁, ht₂⟩
      · simp_rw [add_smul, Finset.sum_add_distrib, ite_smul, zero_smul]
        rw [← Finset.sum_filter, ← Finset.sum_filter,
          Finset.filter_mem_eq_inter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr Finset.subset_union_left,
          Finset.inter_eq_right.mpr Finset.subset_union_right]
        simp_rw [mul_smul, ← Finset.smul_sum]
    exact convexHull_min hsH hHconv hx
  · rintro ⟨t, w, hw0, hw1, hts, rfl⟩
    exact dyadic_sum_mem (convex_convexHull Dyadic s) hw0 hw1
      fun y hy ↦ subset_convexHull Dyadic s (hts hy)

/-- The dyadic preimage of any real convex subset of `ι → ℝ` is `Dyadic`-convex in
`ι → Dyadic`. -/
theorem dyadic_preimage_toReal {ι : Type*} {C : Set (ι → ℝ)} (hC : Convex ℝ C) :
    Convex Dyadic {x : ι → Dyadic | (fun i ↦ (x i).toReal) ∈ C} := by
  refine convex_iff_add_mem.mpr fun x hx y hy a b ha hb hab ↦ ?_
  change (fun i ↦ ((a • x + b • y) i).toReal) ∈ C
  have hvec :
      (fun i ↦ ((a • x + b • y) i).toReal) =
        a.toReal • (fun i ↦ (x i).toReal) + b.toReal • (fun i ↦ (y i).toReal) := by
    ext i
    simp [Dyadic.toReal_add, Dyadic.toReal_mul]
  rw [hvec]
  have ha' : (0 : ℝ) ≤ a.toReal := by
    rw [← Dyadic.toReal_zero, Dyadic.toReal_le_toReal]
    exact ha
  have hb' : (0 : ℝ) ≤ b.toReal := by
    rw [← Dyadic.toReal_zero, Dyadic.toReal_le_toReal]
    exact hb
  have hab' : a.toReal + b.toReal = 1 := by
    rw [← Dyadic.toReal_add, hab, Dyadic.toReal_one]
  exact hC hx hy ha' hb' hab'

/-- The dyadic preimage of any rational convex subset of `ι → ℚ` is `Dyadic`-convex in
`ι → Dyadic`. -/
theorem dyadic_preimage_toRat {ι : Type*} {C : Set (ι → ℚ)} (hC : Convex ℚ C) :
    Convex Dyadic {x : ι → Dyadic | (fun i ↦ (x i).toRat) ∈ C} := by
  refine convex_iff_add_mem.mpr fun x hx y hy a b ha hb hab ↦ ?_
  change (fun i ↦ ((a • x + b • y) i).toRat) ∈ C
  have hvec :
      (fun i ↦ ((a • x + b • y) i).toRat) =
        a.toRat • (fun i ↦ (x i).toRat) + b.toRat • (fun i ↦ (y i).toRat) := by
    ext i
    simp [Dyadic.toRat_add, Dyadic.toRat_mul]
  rw [hvec]
  have ha' : (0 : ℚ) ≤ a.toRat := by
    rw [← Dyadic.toRat_zero, Dyadic.toRat_le_toRat_iff]
    exact ha
  have hb' : (0 : ℚ) ≤ b.toRat := by
    rw [← Dyadic.toRat_zero, Dyadic.toRat_le_toRat_iff]
    exact hb
  have hab' : a.toRat + b.toRat = 1 := by
    rw [← Dyadic.toRat_add, hab, Dyadic.toRat_one]
  exact hC hx hy ha' hb' hab'

/-! ### 3. Preservation of Combinations, Extreme Points, and Unit-Interval Witnesses -/

/-- Any map `f : M → N` preserving `midpoint Dyadic` on a `Dyadic`-convex set `S` preserves
all finite nonnegative `Dyadic`-convex combinations of elements of `S`. -/
theorem map_sum_of_mapsTo_midpoint {M N ι : Type*}
    [AddCommGroup M] [Module Dyadic M] [AddCommGroup N] [Module Dyadic N]
    {S : Set M} (hS : Convex Dyadic S) {f : M → N}
    (hf : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → f (midpoint Dyadic x y) = midpoint Dyadic (f x) (f y))
    {t : Finset ι} {w : ι → Dyadic} {v : ι → M}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) (hv : ∀ i ∈ t, v i ∈ S) :
    f (∑ i ∈ t, w i • v i) = ∑ i ∈ t, w i • f (v i) := by
  let G : Set (M × N) := {p : M × N | p.1 ∈ S ∧ p.2 = f p.1}
  have hGmid : ∀ ⦃p q : M × N⦄, p ∈ G → q ∈ G → midpoint Dyadic p q ∈ G := by
    rintro ⟨x₁, y₁⟩ ⟨x₂, y₂⟩ ⟨hx₁, hy₁⟩ ⟨hx₂, hy₂⟩
    dsimp only at hx₁ hy₁ hx₂ hy₂
    subst hy₁
    subst hy₂
    refine ⟨hS.midpoint_mem hx₁ hx₂, ?_⟩
    exact (hf hx₁ hx₂).symm
  have hGconv : Convex Dyadic G := dyadic_iff_midpoint_closed.mpr hGmid
  have hmem := dyadic_sum_mem hGconv hw0 hw1 (v := fun i ↦ (v i, f (v i)))
    fun i hi ↦ ⟨hv i hi, rfl⟩
  have h1 : (∑ i ∈ t, w i • (v i, f (v i))).1 = ∑ i ∈ t, w i • v i := by
    simp [Prod.fst_sum]
  have h2 : (∑ i ∈ t, w i • (v i, f (v i))).2 = ∑ i ∈ t, w i • f (v i) := by
    simp [Prod.snd_sum]
  have hmem2 : (∑ i ∈ t, w i • (v i, f (v i))).2 = f (∑ i ∈ t, w i • (v i, f (v i))).1 :=
    hmem.2
  rw [h1, h2] at hmem2
  exact hmem2.symm

/-- Every `IsCommBinaryModeHom` between `midpoint Dyadic` operations preserves $2^k$-averages
`Dyadic.step k • ∑ i ∈ t, c i • v i` with `∑ i ∈ t, c i = 2 ^ k`. -/
theorem isCommBinaryModeHom_midpoint_map_pow_two_average {M N ι : Type*}
    [AddCommGroup M] [Module Dyadic M] [AddCommGroup N] [Module Dyadic N]
    {f : M → N} (hf : IsCommBinaryModeHom (midpoint Dyadic) (midpoint Dyadic) f)
    {k : ℕ} {t : Finset ι} {c : ι → ℕ} {v : ι → M} (hc : ∑ i ∈ t, c i = 2 ^ k) :
    f ((Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • v i)) =
      (Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • f (v i)) := by
  have hsum :
      ∑ i ∈ t, ((c i : Dyadic) * Dyadic.step (k : ℤ)) = 1 := by
    rw [← Finset.sum_mul, ← Nat.cast_sum, hc]
    apply Dyadic.ext
    rw [Dyadic.toRat_mul, Dyadic.toRat_natCast, Dyadic.toRat_step, zpow_neg, zpow_natCast,
      Dyadic.toRat_one, Nat.cast_pow, Nat.cast_ofNat, mul_inv_cancel₀ (by positivity)]
  have h := map_sum_of_mapsTo_midpoint convex_univ (fun x y _ _ ↦ hf x y)
    (t := t) (w := fun i ↦ (c i : Dyadic) * Dyadic.step (k : ℤ)) (v := v)
    (fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (le_of_lt (Dyadic.step_pos _)))
    hsum (fun _ _ ↦ Set.mem_univ _)
  have hL :
      (Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • v i) =
        ∑ i ∈ t, ((c i : Dyadic) * Dyadic.step (k : ℤ)) • v i := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm]
  have hR :
      (Dyadic.step (k : ℤ)) • (∑ i ∈ t, (c i : Dyadic) • f (v i)) =
        ∑ i ∈ t, ((c i : Dyadic) * Dyadic.step (k : ℤ)) • f (v i) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_smul, mul_comm]
  rw [hL, hR]
  exact h

/-- Every `IsCommBinaryModeHom` between `midpoint Dyadic` operations preserves arbitrary finite
nonnegative `Dyadic`-convex combinations. -/
theorem isCommBinaryModeHom_midpoint_map_sum {M N ι : Type*}
    [AddCommGroup M] [Module Dyadic M] [AddCommGroup N] [Module Dyadic N]
    {f : M → N} (hf : IsCommBinaryModeHom (midpoint Dyadic) (midpoint Dyadic) f)
    {t : Finset ι} {w : ι → Dyadic} {v : ι → M}
    (hw0 : ∀ i ∈ t, 0 ≤ w i) (hw1 : ∑ i ∈ t, w i = 1) :
    f (∑ i ∈ t, w i • v i) = ∑ i ∈ t, w i • f (v i) :=
  map_sum_of_mapsTo_midpoint convex_univ (fun x y _ _ ↦ hf x y) hw0 hw1
    fun _ _ ↦ Set.mem_univ _

/-- In a torsion-free `Dyadic`-module, a point `x` of a `Dyadic`-convex set `S` is an extreme
point of `S` (`x ∈ S.extremePoints Dyadic`) if and only if `x` is midpoint-extreme in `S`:
whenever `y, z ∈ S` satisfy `midpoint Dyadic y z = x`, one has `y = x`. -/
theorem mem_extremePoints_dyadic_iff_midpoint {M : Type*}
    [AddCommGroup M] [Module Dyadic M] [NoZeroSMulDivisors Dyadic M]
    {S : Set M} (hS : Convex Dyadic S) {x : M} :
    x ∈ S.extremePoints Dyadic ↔
      x ∈ S ∧ ∀ ⦃y z : M⦄, y ∈ S → z ∈ S → midpoint Dyadic y z = x → y = x := by
  constructor
  · rintro ⟨hxS, hxt⟩
    refine ⟨hxS, fun y z hyS hzS hmid ↦ ?_⟩
    by_cases hyx : y = x
    · exact hyx
    · have hopen : x ∈ openSegment Dyadic y z := by
        refine ⟨Dyadic.step 1, Dyadic.step 1, Dyadic.step_pos 1, Dyadic.step_pos 1,
          by rw [← two_mul, Dyadic.two_mul_step_one], ?_⟩
        rw [← smul_add, ← Dyadic.invOf_two, ← midpoint_eq_smul_add Dyadic]
        exact hmid
      exact hxt hyS hzS hopen
  · rintro ⟨hxS, hmid⟩
    refine ⟨hxS, fun y hyS z hzS ⟨a, b, ha, hb, hab, hcomb⟩ ↦ ?_⟩
    by_cases hyz : y = z
    · rw [← hyz, ← add_smul, hab, one_smul] at hcomb
      exact hcomb
    · have ha_real : (0 : ℝ) < a.toReal := by
        rw [← Dyadic.toReal_zero, Dyadic.toReal_lt_toReal]
        exact ha
      have hb_real : (0 : ℝ) < b.toReal := by
        rw [← Dyadic.toReal_zero, Dyadic.toReal_lt_toReal]
        exact hb
      obtain ⟨k, hk⟩ := exists_pow_lt_of_lt_one (lt_min ha_real hb_real)
        (by norm_num : (1 / 2 : ℝ) < 1)
      have hstep_pos : 0 < Dyadic.step (k : ℤ) := Dyadic.step_pos k
      have hstep_lt_a : Dyadic.step (k : ℤ) < a := by
        rw [← Dyadic.toReal_lt_toReal, Dyadic.toReal_step, zpow_neg, zpow_natCast,
          inv_eq_one_div, ← one_div_pow]
        exact lt_of_lt_of_le hk (min_le_left _ _)
      have hstep_lt_b : Dyadic.step (k : ℤ) < b := by
        rw [← Dyadic.toReal_lt_toReal, Dyadic.toReal_step, zpow_neg, zpow_natCast,
          inv_eq_one_div, ← one_div_pow]
        exact lt_of_lt_of_le hk (min_le_right _ _)
      have h1 : (a - Dyadic.step (k : ℤ)) • y + (b + Dyadic.step (k : ℤ)) • z ∈ S :=
        hS hyS hzS (sub_nonneg.mpr (le_of_lt hstep_lt_a))
          (add_nonneg (le_of_lt hb) (le_of_lt hstep_pos)) (by linarith)
      have h2 : (a + Dyadic.step (k : ℤ)) • y + (b - Dyadic.step (k : ℤ)) • z ∈ S :=
        hS hyS hzS (add_nonneg (le_of_lt ha) (le_of_lt hstep_pos))
          (sub_nonneg.mpr (le_of_lt hstep_lt_b)) (by linarith)
      have hmid_eq :
          midpoint Dyadic
            ((a - Dyadic.step (k : ℤ)) • y + (b + Dyadic.step (k : ℤ)) • z)
            ((a + Dyadic.step (k : ℤ)) • y + (b - Dyadic.step (k : ℤ)) • z) = x := by
        rw [midpoint_dyadic_eq_iff, ← hcomb, two_smul]
        module
      have heq := hmid h1 h2 hmid_eq
      rw [← hcomb] at heq
      have hdiff : Dyadic.step (k : ℤ) • (z - y) = 0 := by
        have hsub := congrArg (fun u ↦ u - (a • y + b • z)) heq
        simp only [sub_self] at hsub
        rw [← hsub]
        module
      rcases smul_eq_zero.mp hdiff with hs0 | hzy0
      · exact absurd hs0 (ne_of_gt hstep_pos)
      · exact absurd (sub_eq_zero.mp hzy0).symm hyz

/-- Any bijection `f` between `Dyadic`-convex sets `S` and `T` preserving `midpoint Dyadic` maps
`S.extremePoints Dyadic` bijectively onto `T.extremePoints Dyadic`. -/
theorem bijOn_extremePoints_dyadic_of_midpoint_bijOn {M N : Type*}
    [AddCommGroup M] [Module Dyadic M] [NoZeroSMulDivisors Dyadic M]
    [AddCommGroup N] [Module Dyadic N] [NoZeroSMulDivisors Dyadic N]
    {S : Set M} {T : Set N} (hS : Convex Dyadic S) (hT : Convex Dyadic T)
    {f : M → N} (hf : Set.BijOn f S T)
    (hf_mid : ∀ ⦃x y : M⦄, x ∈ S → y ∈ S → f (midpoint Dyadic x y) = midpoint Dyadic (f x) (f y)) :
    Set.BijOn f (S.extremePoints Dyadic) (T.extremePoints Dyadic) := by
  refine ⟨fun x hx ↦ ?_, hf.injOn.mono extremePoints_subset, fun y hy ↦ ?_⟩
  · rw [mem_extremePoints_dyadic_iff_midpoint hS] at hx
    rw [mem_extremePoints_dyadic_iff_midpoint hT]
    refine ⟨hf.mapsTo hx.1, fun u v huT hvT huv ↦ ?_⟩
    obtain ⟨u', hu'S, rfl⟩ := hf.surjOn huT
    obtain ⟨v', hv'S, rfl⟩ := hf.surjOn hvT
    rw [← hf_mid hu'S hv'S] at huv
    have hu'x : u' = x :=
      hx.2 hu'S hv'S (hf.injOn (hS.midpoint_mem hu'S hv'S) hx.1 huv)
    rw [hu'x]
  · rw [mem_extremePoints_dyadic_iff_midpoint hT] at hy
    obtain ⟨x, hxS, rfl⟩ := hf.surjOn hy.1
    refine ⟨x, ?_, rfl⟩
    rw [mem_extremePoints_dyadic_iff_midpoint hS]
    refine ⟨hxS, fun u v huS hvS huv ↦ ?_⟩
    have hfuv : midpoint Dyadic (f u) (f v) = f x := by
      rw [← hf_mid huS hvS, huv]
    have hfu : f u = f x := hy.2 (hf.mapsTo huS) (hf.mapsTo hvS) hfuv
    exact hf.injOn huS hxS hfu

/-- Positive witness: `[0, 1] ⊆ Dyadic` is `Dyadic`-convex. -/
theorem convex_dyadic_Icc_zero_one : Convex Dyadic (Set.Icc (0 : Dyadic) 1) :=
  convex_Icc (0 : Dyadic) 1

/-- Positive witness: the extreme points of `[0, 1] ⊆ Dyadic` are `{0, 1}`. -/
theorem extremePoints_dyadic_Icc_zero_one :
    (Set.Icc (0 : Dyadic) 1).extremePoints Dyadic = {0, 1} := by
  ext x
  rw [mem_extremePoints_dyadic_iff_midpoint convex_dyadic_Icc_zero_one]
  constructor
  · rintro ⟨⟨hx0, hx1⟩, hmid⟩
    by_cases hx0_eq : x = 0
    · exact Or.inl hx0_eq
    · by_cases hx1_eq : x = 1
      · exact Or.inr hx1_eq
      · exfalso
        have hx0_lt : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0_eq)
        have hx1_lt : x < 1 := lt_of_le_of_ne hx1 hx1_eq
        have hstep1 : 0 < Dyadic.step 1 := Dyadic.step_pos 1
        have h2x0 : 0 ≤ (2 : Dyadic) * x := mul_nonneg (by norm_num) hx0
        have h2x1 : (2 : Dyadic) * x - 1 ≤ 1 := by linarith
        by_cases hx_half : x ≤ Dyadic.step 1
        · have hy : (0 : Dyadic) ∈ Set.Icc (0 : Dyadic) 1 := ⟨le_rfl, zero_le_one⟩
          have hz : (2 : Dyadic) * x ∈ Set.Icc (0 : Dyadic) 1 := by
            refine ⟨h2x0, ?_⟩
            have : (2 : Dyadic) * Dyadic.step 1 = 1 := Dyadic.two_mul_step_one
            nlinarith
          have hm : midpoint Dyadic 0 ((2 : Dyadic) * x) = x := by
            rw [midpoint_dyadic_eq_iff, zero_add, smul_eq_mul]
          exact hx0_eq (hmid hy hz hm).symm
        · have hxhalf_lt : Dyadic.step 1 < x := lt_of_not_ge hx_half
          have hy : (2 : Dyadic) * x - 1 ∈ Set.Icc (0 : Dyadic) 1 := by
            refine ⟨?_, h2x1⟩
            have : (2 : Dyadic) * Dyadic.step 1 = 1 := Dyadic.two_mul_step_one
            nlinarith
          have hz : (1 : Dyadic) ∈ Set.Icc (0 : Dyadic) 1 := ⟨zero_le_one, le_rfl⟩
          have hm : midpoint Dyadic ((2 : Dyadic) * x - 1) 1 = x := by
            rw [midpoint_dyadic_eq_iff, smul_eq_mul]
            ring
          have heq := hmid hy hz hm
          have : x = 1 := by linarith
          exact hx1_eq this
  · rintro (rfl | rfl)
    · refine ⟨⟨le_rfl, zero_le_one⟩, fun y z ⟨hy0, _⟩ ⟨hz0, _⟩ hmid ↦ ?_⟩
      rw [midpoint_dyadic_eq_iff, smul_zero] at hmid
      linarith
    · refine ⟨⟨zero_le_one, le_rfl⟩, fun y z ⟨_, hy1⟩ ⟨_, hz1⟩ hmid ↦ ?_⟩
      rw [midpoint_dyadic_eq_iff, smul_eq_mul, mul_one] at hmid
      linarith

/-- Negative sharpness witness: the boundary set `{0, 1} ⊆ Dyadic` is not `Dyadic`-convex. -/
theorem not_convex_dyadic_pair_zero_one : ¬ Convex Dyadic ({0, 1} : Set Dyadic) := by
  intro hconv
  have hmem := dyadic_iff_midpoint_closed.mp hconv
    (Set.mem_insert 0 {1}) (Set.mem_insert_of_mem 0 (Set.mem_singleton 1))
  have h1 : midpoint Dyadic (0 : Dyadic) 1 = Dyadic.step 1 := by
    rw [midpoint_eq_smul_add Dyadic, Dyadic.invOf_two, zero_add, smul_eq_mul, mul_one]
  rw [h1] at hmem
  rcases hmem with h0 | h1eq
  · exact (ne_of_gt (Dyadic.step_pos 1)) h0
  · have hrat := congrArg Dyadic.toRat h1eq
    norm_num [Dyadic.toRat_step_one, Dyadic.toRat_one] at hrat

end Convex
