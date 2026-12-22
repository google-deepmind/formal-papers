module

public import PaperLib.Combinatorics.CoxeterPoset.WeakOrder
public import TauCeti.GroupTheory.Coxeter.LongestElement

import TauCeti.GroupTheory.Coxeter.Geometric.Basic

/-!
# Dihedral Joins and Björner's Weak-Order Lattice Theorem

Let `cs : CoxeterSystem M W` be a Coxeter system on a group `W` with simple reflections indexed by
`B`. When two distinct simple reflections `cs.simple i` and `cs.simple j` lie below a common element
`w : W` in the right weak order, the Coxeter entry `M i j` is finite (`0 < M i j`) and the
alternating dihedral element of length `M i j` lies below `w` in the right weak order.

Combining this rank-two dihedral bridge with left-descent stripping yields Björner's weak-order
semilattice theorem for arbitrary (possibly infinite) Coxeter systems: every pair of elements
bounded above in the right or left weak order admits a least upper bound, every principal order
ideal is finite and forms a bounded lattice, and every pair of elements admits a greatest lower
bound (`SemilatticeInf`). When `W` is finite, `cs` possesses a unique longest element
`cs.longestElement` whose left inversions consist of all reflections of `cs`; consequently
`cs.RightWeak` and `cs.LeftWeak` are finite bounded self-dual lattices with order-reversing
involutions `u ↦ u * cs.longestElement` and `u ↦ cs.longestElement * u`.

## Main declarations

* `CoxeterSystem.matrix_pos_of_simple_rightWeakLE_pair`,
  `CoxeterSystem.wordProd_alternatingWord_matrix_eq`,
  `CoxeterSystem.wordProd_alternatingWord_rightWeakLE`: the rank-two dihedral upper-bound property.
* `CoxeterSystem.exists_isLUB_rightWeak_of_bddAbove`, `CoxeterSystem.rightWeakBddSup`,
  `CoxeterSystem.exists_isLUB_leftWeak_of_bddAbove`, `CoxeterSystem.leftWeakBddSup`: bounded joins
  in the right and left weak orders on an arbitrary Coxeter system.
* `CoxeterSystem.finite_setOf_rightWeakLE`, `CoxeterSystem.finite_setOf_leftWeakLE`: finiteness of
  principal weak-order ideals.
* `CoxeterSystem.exists_isGLB_rightWeak`, `CoxeterSystem.rightWeakInf`,
  `CoxeterSystem.leftWeakInf`: binary meets in the right and left weak orders, equipping
  `cs.RightWeak` and `cs.LeftWeak` with `SemilatticeInf` instances and principal ideals `Set.Iic a`
  with `Finite`, `Lattice`, and `BoundedOrder` instances.
* `CoxeterSystem.existsUnique_isLongest`, `CoxeterSystem.longestElement`: existence, uniqueness,
  and reflection-inversion complementation of the longest element in a finite Coxeter system.
* `CoxeterSystem.rightWeakSup`, `CoxeterSystem.leftWeakSup`, `CoxeterSystem.rightWeakDualIso`,
  `CoxeterSystem.leftWeakDualIso`: binary joins, `Lattice` and `BoundedOrder` instances, and
  self-dual order isomorphisms on `cs.RightWeak` and `cs.LeftWeak` when `[Finite W]`.

## References

* Paolo Sentinelli, *Reflections and quotients in Coxeter groups*, arXiv:2405.10985 (2024)
  (source licensed under CC BY 4.0).
-/

public section

namespace CoxeterSystem

/-! ### Rank-two dihedral upper-bound property -/

section DihedralJoin

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Both alternating words of length `M i j` in `i` and `j` spell the same dihedral element. -/
theorem wordProd_alternatingWord_matrix_eq (i j : B) :
    cs.wordProd (alternatingWord i j (M i j)) = cs.wordProd (alternatingWord j i (M i j)) :=
  (cs.wordProd_alternatingWord_eq_comm_iff i j (M i j)).mpr (cs.simple_mul_simple_pow i j)

/-- Every alternating word in `i` and `j` spells an element of the rank-two standard parabolic
subgroup `cs.parabolic {i, j}`. -/
theorem wordProd_alternatingWord_mem_parabolic (i j : B) (m : ℕ) :
    cs.wordProd (alternatingWord i j m) ∈ cs.parabolic {i, j} := by
  induction m generalizing i j with
  | zero =>
    have h0 : alternatingWord i j 0 = [] := rfl
    rw [h0, cs.wordProd_nil]; exact one_mem _
  | succ m ih =>
    rw [alternatingWord_succ, cs.wordProd_concat]
    exact mul_mem (Set.pair_comm j i ▸ ih j i) (cs.simple_mem_parabolic (by simp))

private lemma dihedral_factor_of_isLeftDescent_pair {i j : B} (_hij : i ≠ j) {w : W}
    (hi : cs.IsLeftDescent w i) (hj : cs.IsLeftDescent w j) :
    0 < M i j ∧ cs.length (cs.wordProd (alternatingWord i j (M i j))) = M i j ∧
      cs.IsLeftDescent (cs.wordProd (alternatingWord i j (M i j))) i ∧
      cs.IsLeftDescent (cs.wordProd (alternatingWord i j (M i j))) j ∧
      cs.RightWeakLE (cs.wordProd (alternatingWord i j (M i j))) w := by
  obtain ⟨x, v, hx, hxi, hxj, rfl, hlen⟩ :=
    cs.exists_mem_parabolic_pair_mul_of_isLeftDescent_pair hi hj
  obtain ⟨h1, -⟩ := cs.wordProd_alternatingWord_eq_of_isLeftDescent_pair hx hxi hxj
  have hlenx : cs.length x = M i j :=
    (cs.length_eq_orderOf_of_isLeftDescent_pair hx hxi hxj).trans
      (cs.orderOf_simple_mul_simple i j)
  have hpos : 0 < M i j := by have := cs.isLeftDescent_iff.mp hxi; omega
  have hu : cs.wordProd (alternatingWord i j (M i j)) = x := hlenx ▸ h1
  have hle : cs.RightWeakLE x (x * v) := by
    rw [cs.rightWeakLE_iff, inv_mul_cancel_left]; exact hlen.symm
  exact ⟨hpos, hu ▸ hlenx, hu.symm ▸ hxi, hu.symm ▸ hxj, hu.symm ▸ hle⟩

/-- If two distinct indices `i ≠ j` are both left descents of `w`, then `0 < M i j`. -/
theorem matrix_pos_of_isLeftDescent_pair {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.IsLeftDescent w i) (hj : cs.IsLeftDescent w j) : 0 < M i j :=
  (dihedral_factor_of_isLeftDescent_pair cs hij hi hj).1

/-- If two distinct simple reflections `cs.simple i` and `cs.simple j` precede a common element `w`
in the right weak order, then `0 < M i j`. -/
theorem matrix_pos_of_simple_rightWeakLE_pair {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) : 0 < M i j :=
  cs.matrix_pos_of_isLeftDescent_pair hij (cs.simple_rightWeakLE_iff_isLeftDescent.mp hi)
    (cs.simple_rightWeakLE_iff_isLeftDescent.mp hj)

/-- If two distinct simple reflections `cs.simple i` and `cs.simple j` precede a common element `w`
in the right weak order, then `M i j ≠ 0`. -/
theorem matrix_ne_zero_of_simple_rightWeakLE_pair {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) : M i j ≠ 0 :=
  (cs.matrix_pos_of_simple_rightWeakLE_pair hij hi hj).ne'

/-- If two distinct indices `i ≠ j` are both left descents of `w`, then the alternating dihedral
element of length `M i j` precedes `w` in the right weak order. -/
theorem wordProd_alternatingWord_rightWeakLE_of_isLeftDescent_pair {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.IsLeftDescent w i) (hj : cs.IsLeftDescent w j) :
    cs.RightWeakLE (cs.wordProd (alternatingWord i j (M i j))) w :=
  (dihedral_factor_of_isLeftDescent_pair cs hij hi hj).2.2.2.2

/-- Dihedral upper-bound property: if `i ≠ j` and both `cs.simple i` and `cs.simple j` precede `w`
in the right weak order, then the alternating dihedral element of length `M i j` precedes `w` in
the right weak order. -/
theorem wordProd_alternatingWord_rightWeakLE {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) :
    cs.RightWeakLE (cs.wordProd (alternatingWord i j (M i j))) w :=
  cs.wordProd_alternatingWord_rightWeakLE_of_isLeftDescent_pair hij
    (cs.simple_rightWeakLE_iff_isLeftDescent.mp hi) (cs.simple_rightWeakLE_iff_isLeftDescent.mp hj)

/-- When `i ≠ j` and both `cs.simple i` and `cs.simple j` precede `w` in the right weak order, the
alternating dihedral element of length `M i j` has Coxeter length `M i j`. -/
theorem length_wordProd_alternatingWord_of_simple_rightWeakLE_pair {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) :
    cs.length (cs.wordProd (alternatingWord i j (M i j))) = M i j :=
  (dihedral_factor_of_isLeftDescent_pair cs hij (cs.simple_rightWeakLE_iff_isLeftDescent.mp hi)
    (cs.simple_rightWeakLE_iff_isLeftDescent.mp hj)).2.1

/-- When `i ≠ j` and both `cs.simple i` and `cs.simple j` precede `w` in the right weak order,
`cs.simple i` precedes the alternating dihedral element of length `M i j`. -/
theorem simple_rightWeakLE_wordProd_alternatingWord_left {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) :
    cs.RightWeakLE (cs.simple i) (cs.wordProd (alternatingWord i j (M i j))) :=
  cs.simple_rightWeakLE_iff_isLeftDescent.mpr
    (dihedral_factor_of_isLeftDescent_pair cs hij (cs.simple_rightWeakLE_iff_isLeftDescent.mp hi)
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp hj)).2.2.1

/-- When `i ≠ j` and both `cs.simple i` and `cs.simple j` precede `w` in the right weak order,
`cs.simple j` precedes the alternating dihedral element of length `M i j`. -/
theorem simple_rightWeakLE_wordProd_alternatingWord_right {i j : B} (hij : i ≠ j) {w : W}
    (hi : cs.RightWeakLE (cs.simple i) w) (hj : cs.RightWeakLE (cs.simple j) w) :
    cs.RightWeakLE (cs.simple j) (cs.wordProd (alternatingWord i j (M i j))) :=
  cs.simple_rightWeakLE_iff_isLeftDescent.mpr
    (dihedral_factor_of_isLeftDescent_pair cs hij (cs.simple_rightWeakLE_iff_isLeftDescent.mp hi)
      (cs.simple_rightWeakLE_iff_isLeftDescent.mp hj)).2.2.2.1

end DihedralJoin

/-! ### Björner's meet-semilattice and bounded join theorem -/

section BjornerSemilattice

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

/-- Bounded join property for the right weak order: any pair of elements `a, b : W` bounded above by
some `z : W` admits a least upper bound in `cs.RightWeakLE`. -/
theorem exists_isLUB_rightWeak_of_bddAbove {a b z : W}
    (haz : cs.RightWeakLE a z) (hbz : cs.RightWeakLE b z) :
    ∃ u : W, cs.RightWeakLE a u ∧ cs.RightWeakLE b u ∧
      ∀ w : W, cs.RightWeakLE a w → cs.RightWeakLE b w → cs.RightWeakLE u w := by
  classical
  suffices H : ∀ (n m : ℕ) (a b z : W),
      cs.length z = n → 2 * cs.length z - (cs.length a + cs.length b) = m →
      cs.RightWeakLE a z → cs.RightWeakLE b z →
      ∃ u : W, cs.RightWeakLE a u ∧ cs.RightWeakLE b u ∧
        ∀ w : W, cs.RightWeakLE a w → cs.RightWeakLE b w → cs.RightWeakLE u w from
    H (cs.length z) (2 * cs.length z - (cs.length a + cs.length b)) a b z rfl rfl haz hbz
  intro n; induction n using Nat.strong_induction_on with
  | ind n ihn =>
    have shared : ∀ {x y z : W} {r : B}, cs.length z = n →
        cs.RightWeakLE x z → cs.RightWeakLE y z →
        cs.IsLeftDescent x r → cs.IsLeftDescent y r →
        ∃ u : W, cs.RightWeakLE x u ∧ cs.RightWeakLE y u ∧
          ∀ w : W, cs.RightWeakLE x w → cs.RightWeakLE y w → cs.RightWeakLE u w := by
      intro x y z r hnz hxz hyz hxr hyr
      have hzr : cs.IsLeftDescent z r := cs.simple_rightWeakLE_iff_isLeftDescent.mp
        ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hxr).trans hxz)
      have hlen_rz : cs.length (cs.simple r * z) < n := by
        have := cs.isLeftDescent_iff.mp hzr; omega
      have hxz' := (cs.rightWeakLE_simple_mul_iff hxr hzr).mp hxz
      have hyz' := (cs.rightWeakLE_simple_mul_iff hyr hzr).mp hyz
      obtain ⟨u', hxu', hyu', hu'_min⟩ := ihn (cs.length (cs.simple r * z)) hlen_rz
        (2 * cs.length (cs.simple r * z) -
          (cs.length (cs.simple r * x) + cs.length (cs.simple r * y)))
        (cs.simple r * x) (cs.simple r * y) (cs.simple r * z) rfl rfl hxz' hyz'
      have hu'z' : cs.RightWeakLE u' (cs.simple r * z) := hu'_min _ hxz' hyz'
      have hnot_u'r : ¬ cs.IsLeftDescent u' r := fun hu'r ↦
        cs.isLeftDescent_iff_not_isLeftDescent_mul.mp hzr
          (cs.simple_rightWeakLE_iff_isLeftDescent.mp
            ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hu'r).trans hu'z'))
      have hru' : cs.IsLeftDescent (cs.simple r * u') r := by
        rw [cs.isLeftDescent_iff_not_isLeftDescent_mul, cs.simple_mul_simple_cancel_left]
        exact hnot_u'r
      refine ⟨cs.simple r * u', ?_, ?_, fun w hxw hyw ↦ ?_⟩
      · rw [cs.rightWeakLE_simple_mul_iff hxr hru', cs.simple_mul_simple_cancel_left]; exact hxu'
      · rw [cs.rightWeakLE_simple_mul_iff hyr hru', cs.simple_mul_simple_cancel_left]; exact hyu'
      · have hwr : cs.IsLeftDescent w r := cs.simple_rightWeakLE_iff_isLeftDescent.mp
          ((cs.simple_rightWeakLE_iff_isLeftDescent.mpr hxr).trans hxw)
        rw [cs.rightWeakLE_simple_mul_iff hru' hwr, cs.simple_mul_simple_cancel_left]
        exact hu'_min (cs.simple r * w) ((cs.rightWeakLE_simple_mul_iff hxr hwr).mp hxw)
          ((cs.rightWeakLE_simple_mul_iff hyr hwr).mp hyw)
    intro m; induction m using Nat.strong_induction_on with
    | ind m ihm =>
      intro a b z hnz hdefm haz hbz
      by_cases hab : cs.RightWeakLE a b
      · exact ⟨b, hab, cs.rightWeakLE_refl b, fun _ _ hbw ↦ hbw⟩
      by_cases hba : cs.RightWeakLE b a
      · exact ⟨a, cs.rightWeakLE_refl a, hba, fun _ haw _ ↦ haw⟩
      by_cases hsh : ∃ r : B, cs.IsLeftDescent a r ∧ cs.IsLeftDescent b r
      · obtain ⟨r, har, hbr⟩ := hsh; exact shared hnz haz hbz har hbr
      have ha1 : a ≠ 1 := fun h1 ↦ hab (h1 ▸ cs.one_rightWeakLE b)
      have hb1 : b ≠ 1 := fun h1 ↦ hba (h1 ▸ cs.one_rightWeakLE a)
      obtain ⟨i, hai⟩ := cs.exists_leftDescent_of_ne_one ha1
      obtain ⟨j, hbj⟩ := cs.exists_leftDescent_of_ne_one hb1
      have hij : i ≠ j := fun heq ↦ hsh ⟨i, hai, heq ▸ hbj⟩
      have hnot_aj : ¬ cs.IsLeftDescent a j := fun haj ↦ hsh ⟨j, haj, hbj⟩
      have hia : cs.RightWeakLE (cs.simple i) a := cs.simple_rightWeakLE_iff_isLeftDescent.mpr hai
      have hjb : cs.RightWeakLE (cs.simple j) b := cs.simple_rightWeakLE_iff_isLeftDescent.mpr hbj
      have hiz : cs.RightWeakLE (cs.simple i) z := hia.trans haz
      have hjz : cs.RightWeakLE (cs.simple j) z := hjb.trans hbz
      set d := cs.wordProd (alternatingWord i j (M i j))
      have hdz : cs.RightWeakLE d z := cs.wordProd_alternatingWord_rightWeakLE hij hiz hjz
      have hid : cs.IsLeftDescent d i := cs.simple_rightWeakLE_iff_isLeftDescent.mp
        (cs.simple_rightWeakLE_wordProd_alternatingWord_left hij hiz hjz)
      have hjd : cs.RightWeakLE (cs.simple j) d :=
        cs.simple_rightWeakLE_wordProd_alternatingWord_right hij hiz hjz
      obtain ⟨a₁, haa₁, hda₁, ha₁_min⟩ := shared hnz haz hdz hai hid
      have ha₁z : cs.RightWeakLE a₁ z := ha₁_min z haz hdz
      have hne_aa₁ : a ≠ a₁ := fun heq ↦
        hnot_aj (cs.simple_rightWeakLE_iff_isLeftDescent.mp (heq ▸ hjd.trans hda₁))
      have hlt_a : cs.length a < cs.length a₁ := haa₁.length_lt_of_ne hne_aa₁
      have hle_a₁z : cs.length a₁ ≤ cs.length z := ha₁z.length_le
      have hle_bz : cs.length b ≤ cs.length z := hbz.length_le
      have hlt_m : 2 * cs.length z - (cs.length a₁ + cs.length b) < m := by omega
      obtain ⟨u, ha₁u, hbu, hu_min⟩ :=
        ihm (2 * cs.length z - (cs.length a₁ + cs.length b)) hlt_m a₁ b z hnz rfl ha₁z hbz
      refine ⟨u, haa₁.trans ha₁u, hbu, fun w haw hbw ↦ ?_⟩
      have hdw := cs.wordProd_alternatingWord_rightWeakLE hij (hia.trans haw) (hjb.trans hbw)
      exact hu_min w (ha₁_min w haw hdw) hbw

/-- Bounded join property for the left weak order: any pair of elements `a, b : W` bounded above by
some `z : W` admits a least upper bound in `cs.LeftWeakLE`. -/
theorem exists_isLUB_leftWeak_of_bddAbove {a b z : W}
    (haz : cs.LeftWeakLE a z) (hbz : cs.LeftWeakLE b z) :
    ∃ u : W, cs.LeftWeakLE a u ∧ cs.LeftWeakLE b u ∧
      ∀ w : W, cs.LeftWeakLE a w → cs.LeftWeakLE b w → cs.LeftWeakLE u w := by
  obtain ⟨u, hau, hbu, hu_min⟩ := cs.exists_isLUB_rightWeak_of_bddAbove
    (cs.leftWeakLE_iff_rightWeakLE_inv.mp haz) (cs.leftWeakLE_iff_rightWeakLE_inv.mp hbz)
  refine ⟨u⁻¹, cs.leftWeakLE_iff_rightWeakLE_inv.mpr (by simpa using hau),
    cs.leftWeakLE_iff_rightWeakLE_inv.mpr (by simpa using hbu), fun w haw hbw ↦ ?_⟩
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, inv_inv]
  exact hu_min w⁻¹ (cs.leftWeakLE_iff_rightWeakLE_inv.mp haw)
    (cs.leftWeakLE_iff_rightWeakLE_inv.mp hbw)

/-- Existential upper-bound form of `CoxeterSystem.exists_isLUB_rightWeak_of_bddAbove`. -/
theorem exists_isLUB_rightWeak {a b : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    ∃ u : W, cs.RightWeakLE a u ∧ cs.RightWeakLE b u ∧
      ∀ w : W, cs.RightWeakLE a w → cs.RightWeakLE b w → cs.RightWeakLE u w :=
  let ⟨_, haz, hbz⟩ := h; cs.exists_isLUB_rightWeak_of_bddAbove haz hbz

/-- Least upper bound of `a` and `b` in `cs.RightWeakLE` given existence of a common upper bound. -/
noncomputable def rightWeakBddSup {a b : W}
    (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) : W :=
  (cs.exists_isLUB_rightWeak h).choose

/-- Definitional unfolding of `CoxeterSystem.rightWeakBddSup`. -/
theorem rightWeakBddSup_def {a b : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.rightWeakBddSup h = (cs.exists_isLUB_rightWeak h).choose := (rfl)

/-- The left argument precedes `cs.rightWeakBddSup h` in the right weak order. -/
theorem le_rightWeakBddSup_left {a b : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.RightWeakLE a (cs.rightWeakBddSup h) := (cs.exists_isLUB_rightWeak h).choose_spec.1

/-- The right argument precedes `cs.rightWeakBddSup h` in the right weak order. -/
theorem le_rightWeakBddSup_right {a b : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.RightWeakLE b (cs.rightWeakBddSup h) := (cs.exists_isLUB_rightWeak h).choose_spec.2.1

/-- `cs.rightWeakBddSup h` precedes every common right-weak upper bound of `a` and `b`. -/
theorem rightWeakBddSup_le {a b w : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z)
    (haw : cs.RightWeakLE a w) (hbw : cs.RightWeakLE b w) :
    cs.RightWeakLE (cs.rightWeakBddSup h) w :=
  (cs.exists_isLUB_rightWeak h).choose_spec.2.2 w haw hbw

/-- Universal property of `cs.rightWeakBddSup h`: it precedes `w` in the right weak order if and
only if both `a` and `b` precede `w`. -/
@[simp, grind =]
theorem rightWeakBddSup_le_iff {a b w : W} (h : ∃ z : W, cs.RightWeakLE a z ∧ cs.RightWeakLE b z) :
    cs.RightWeakLE (cs.rightWeakBddSup h) w ↔ cs.RightWeakLE a w ∧ cs.RightWeakLE b w :=
  ⟨fun hw ↦ ⟨(cs.le_rightWeakBddSup_left h).trans hw, (cs.le_rightWeakBddSup_right h).trans hw⟩,
   fun ⟨haw, hbw⟩ ↦ cs.rightWeakBddSup_le h haw hbw⟩

/-- Existential upper-bound form of `CoxeterSystem.exists_isLUB_leftWeak_of_bddAbove`. -/
theorem exists_isLUB_leftWeak {a b : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) :
    ∃ u : W, cs.LeftWeakLE a u ∧ cs.LeftWeakLE b u ∧
      ∀ w : W, cs.LeftWeakLE a w → cs.LeftWeakLE b w → cs.LeftWeakLE u w :=
  let ⟨_, haz, hbz⟩ := h; cs.exists_isLUB_leftWeak_of_bddAbove haz hbz

/-- Least upper bound of `a` and `b` in `cs.LeftWeakLE` given existence of a common upper bound. -/
noncomputable def leftWeakBddSup {a b : W}
    (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) : W :=
  (cs.exists_isLUB_leftWeak h).choose

/-- Definitional unfolding of `CoxeterSystem.leftWeakBddSup`. -/
theorem leftWeakBddSup_def {a b : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) :
    cs.leftWeakBddSup h = (cs.exists_isLUB_leftWeak h).choose := (rfl)

/-- The left argument precedes `cs.leftWeakBddSup h` in the left weak order. -/
theorem le_leftWeakBddSup_left {a b : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) :
    cs.LeftWeakLE a (cs.leftWeakBddSup h) := (cs.exists_isLUB_leftWeak h).choose_spec.1

/-- The right argument precedes `cs.leftWeakBddSup h` in the left weak order. -/
theorem le_leftWeakBddSup_right {a b : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) :
    cs.LeftWeakLE b (cs.leftWeakBddSup h) := (cs.exists_isLUB_leftWeak h).choose_spec.2.1

/-- `cs.leftWeakBddSup h` precedes every common left-weak upper bound of `a` and `b`. -/
theorem leftWeakBddSup_le {a b w : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z)
    (haw : cs.LeftWeakLE a w) (hbw : cs.LeftWeakLE b w) :
    cs.LeftWeakLE (cs.leftWeakBddSup h) w :=
  (cs.exists_isLUB_leftWeak h).choose_spec.2.2 w haw hbw

/-- Universal property of `cs.leftWeakBddSup h`: it precedes `w` in the left weak order if and only
if both `a` and `b` precede `w`. -/
@[simp, grind =]
theorem leftWeakBddSup_le_iff {a b w : W} (h : ∃ z : W, cs.LeftWeakLE a z ∧ cs.LeftWeakLE b z) :
    cs.LeftWeakLE (cs.leftWeakBddSup h) w ↔ cs.LeftWeakLE a w ∧ cs.LeftWeakLE b w :=
  ⟨fun hw ↦ ⟨(cs.le_leftWeakBddSup_left h).trans hw, (cs.le_leftWeakBddSup_right h).trans hw⟩,
   fun ⟨haw, hbw⟩ ↦ cs.leftWeakBddSup_le h haw hbw⟩

/-- Every principal order ideal in the right weak order is finite. -/
theorem finite_setOf_rightWeakLE (z : W) : {u : W | cs.RightWeakLE u z}.Finite := by
  have hsub : cs.leftInversions '' {u : W | cs.RightWeakLE u z} ⊆ (cs.leftInversions z).powerset :=
    by rintro _ ⟨u, hu, rfl⟩; exact cs.rightWeakLE_iff_leftInversions_subset.mp hu
  exact ((cs.finite_leftInversions z).powerset.subset hsub).of_finite_image
    cs.leftInversions_injective.injOn

/-- Every principal order ideal in the left weak order is finite. -/
theorem finite_setOf_leftWeakLE (z : W) : {u : W | cs.LeftWeakLE u z}.Finite := by
  have hsub : cs.rightInversions '' {u : W | cs.LeftWeakLE u z} ⊆ (cs.rightInversions z).powerset :=
    by rintro _ ⟨u, hu, rfl⟩; exact cs.leftWeakLE_iff_rightInversions_subset.mp hu
  exact ((cs.finite_rightInversions z).powerset.subset hsub).of_finite_image
    cs.rightInversions_injective.injOn

/-- Any two elements `x, y : W` admit a greatest lower bound in `cs.RightWeakLE`. -/
theorem exists_isGLB_rightWeak (x y : W) :
    ∃ d : W, cs.RightWeakLE d x ∧ cs.RightWeakLE d y ∧
      ∀ u : W, cs.RightWeakLE u x → cs.RightWeakLE u y → cs.RightWeakLE u d := by
  classical
  have hfin : {u : W | cs.RightWeakLE u x ∧ cs.RightWeakLE u y}.Finite :=
    (cs.finite_setOf_rightWeakLE x).subset fun _ hu ↦ hu.1
  have hfold : ∀ S : Finset W, (∀ u ∈ S, cs.RightWeakLE u x ∧ cs.RightWeakLE u y) →
      ∃ d : W, cs.RightWeakLE d x ∧ cs.RightWeakLE d y ∧ ∀ u ∈ S, cs.RightWeakLE u d := by
    intro S; induction S using Finset.induction_on with
    | empty => exact fun _ ↦ ⟨1, cs.one_rightWeakLE x, cs.one_rightWeakLE y, by simp⟩
    | insert a s ha ih =>
      intro hS
      have ha_xy := hS a (Finset.mem_insert_self a s)
      obtain ⟨d₀, hd₀x, hd₀y, hd₀_ge⟩ := ih fun u hu ↦ hS u (Finset.mem_insert_of_mem hu)
      obtain ⟨d, had, hd₀d, hd_min⟩ := cs.exists_isLUB_rightWeak_of_bddAbove ha_xy.1 hd₀x
      refine ⟨d, hd_min x ha_xy.1 hd₀x, hd_min y ha_xy.2 hd₀y, fun u hu ↦ ?_⟩
      rcases Finset.mem_insert.mp hu with rfl | hus
      · exact had
      · exact (hd₀_ge u hus).trans hd₀d
  obtain ⟨d, hdx, hdy, hd_ge⟩ := hfold hfin.toFinset fun u hu ↦ hfin.mem_toFinset.mp hu
  exact ⟨d, hdx, hdy, fun u hux huy ↦ hd_ge u (hfin.mem_toFinset.mpr ⟨hux, huy⟩)⟩

/-- Any two elements `x, y : W` admit a greatest lower bound in `cs.LeftWeakLE`. -/
theorem exists_isGLB_leftWeak (x y : W) :
    ∃ d : W, cs.LeftWeakLE d x ∧ cs.LeftWeakLE d y ∧
      ∀ u : W, cs.LeftWeakLE u x → cs.LeftWeakLE u y → cs.LeftWeakLE u d := by
  obtain ⟨d, hdx, hdy, hd_max⟩ := cs.exists_isGLB_rightWeak x⁻¹ y⁻¹
  refine ⟨d⁻¹, cs.leftWeakLE_iff_rightWeakLE_inv.mpr (by simpa using hdx),
    cs.leftWeakLE_iff_rightWeakLE_inv.mpr (by simpa using hdy), fun u hux huy ↦ ?_⟩
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, inv_inv]
  exact hd_max u⁻¹ (cs.leftWeakLE_iff_rightWeakLE_inv.mp hux)
    (cs.leftWeakLE_iff_rightWeakLE_inv.mp huy)

/-- Binary meet (greatest lower bound) of `x` and `y` in the right weak order on `W`. -/
noncomputable def rightWeakInf (x y : W) : W := (cs.exists_isGLB_rightWeak x y).choose

/-- Definitional unfolding of `CoxeterSystem.rightWeakInf`. -/
theorem rightWeakInf_def (x y : W) :
    cs.rightWeakInf x y = (cs.exists_isGLB_rightWeak x y).choose := (rfl)

/-- `cs.rightWeakInf x y` precedes `x` in the right weak order. -/
theorem rightWeakInf_le_left (x y : W) : cs.RightWeakLE (cs.rightWeakInf x y) x :=
  (cs.exists_isGLB_rightWeak x y).choose_spec.1

/-- `cs.rightWeakInf x y` precedes `y` in the right weak order. -/
theorem rightWeakInf_le_right (x y : W) : cs.RightWeakLE (cs.rightWeakInf x y) y :=
  (cs.exists_isGLB_rightWeak x y).choose_spec.2.1

/-- Any common right-weak lower bound of `x` and `y` precedes `cs.rightWeakInf x y`. -/
theorem le_rightWeakInf {u x y : W} (hx : cs.RightWeakLE u x) (hy : cs.RightWeakLE u y) :
    cs.RightWeakLE u (cs.rightWeakInf x y) :=
  (cs.exists_isGLB_rightWeak x y).choose_spec.2.2 u hx hy

/-- Universal property of `cs.rightWeakInf x y`: `u` precedes it in the right weak order if and
only if `u` precedes both `x` and `y`. -/
@[simp, grind =] theorem le_rightWeakInf_iff {u x y : W} :
    cs.RightWeakLE u (cs.rightWeakInf x y) ↔ cs.RightWeakLE u x ∧ cs.RightWeakLE u y :=
  ⟨fun h ↦ ⟨h.trans (cs.rightWeakInf_le_left x y), h.trans (cs.rightWeakInf_le_right x y)⟩,
   fun ⟨hx, hy⟩ ↦ cs.le_rightWeakInf hx hy⟩

/-- Uniqueness characterization of the right-weak meet `cs.rightWeakInf x y`. -/
theorem rightWeakInf_eq_iff {d x y : W} :
    cs.rightWeakInf x y = d ↔ cs.RightWeakLE d x ∧ cs.RightWeakLE d y ∧
      ∀ u : W, cs.RightWeakLE u x → cs.RightWeakLE u y → cs.RightWeakLE u d :=
  ⟨fun h ↦ h ▸ (cs.exists_isGLB_rightWeak x y).choose_spec,
   fun ⟨hdx, hdy, hd⟩ ↦ (hd _ (cs.rightWeakInf_le_left x y) (cs.rightWeakInf_le_right x y)).antisymm
     (cs.le_rightWeakInf hdx hdy)⟩

/-- Idempotence of the right-weak meet. -/
@[simp] theorem rightWeakInf_idem (x : W) : cs.rightWeakInf x x = x :=
  (cs.rightWeakInf_le_left x x).antisymm (cs.le_rightWeakInf (by rfl) (by rfl))

/-- Meeting `1` on the left in the right weak order yields `1`. -/
@[simp] theorem one_rightWeakInf (x : W) : cs.rightWeakInf 1 x = 1 :=
  cs.rightWeakLE_one_iff.mp (cs.rightWeakInf_le_left 1 x)

/-- Meeting `1` on the right in the right weak order yields `1`. -/
@[simp] theorem rightWeakInf_one (x : W) : cs.rightWeakInf x 1 = 1 :=
  cs.rightWeakLE_one_iff.mp (cs.rightWeakInf_le_right x 1)

/-- Commutativity of the right-weak meet. -/
theorem rightWeakInf_comm (x y : W) : cs.rightWeakInf x y = cs.rightWeakInf y x :=
  (cs.le_rightWeakInf (cs.rightWeakInf_le_right x y) (cs.rightWeakInf_le_left x y)).antisymm
    (cs.le_rightWeakInf (cs.rightWeakInf_le_right y x) (cs.rightWeakInf_le_left y x))

/-- Associativity of the right-weak meet. -/
theorem rightWeakInf_assoc (x y z : W) :
    cs.rightWeakInf (cs.rightWeakInf x y) z = cs.rightWeakInf x (cs.rightWeakInf y z) :=
  (cs.le_rightWeakInf ((cs.rightWeakInf_le_left _ z).trans (cs.rightWeakInf_le_left x y))
    (cs.le_rightWeakInf ((cs.rightWeakInf_le_left _ z).trans (cs.rightWeakInf_le_right x y))
      (cs.rightWeakInf_le_right _ z))).antisymm
    (cs.le_rightWeakInf (cs.le_rightWeakInf (cs.rightWeakInf_le_left x _)
        ((cs.rightWeakInf_le_right x _).trans (cs.rightWeakInf_le_left y z)))
      ((cs.rightWeakInf_le_right x _).trans (cs.rightWeakInf_le_right y z)))

/-- Two distinct simple reflections meet at `1` in the right weak order. -/
theorem rightWeakInf_simple_simple_of_ne {i j : B} (hij : i ≠ j) :
    cs.rightWeakInf (cs.simple i) (cs.simple j) = 1 := by
  have hle_i := cs.rightWeakInf_le_left (cs.simple i) (cs.simple j)
  have hle_j := cs.rightWeakInf_le_right (cs.simple i) (cs.simple j)
  by_cases h : cs.rightWeakInf (cs.simple i) (cs.simple j) = cs.simple i
  · exfalso; rw [h] at hle_j
    have hlt := hle_j.length_lt_of_ne (cs.simple_injective.ne hij); simp at hlt
  · have hlt := hle_i.length_lt_of_ne h
    rw [cs.length_simple] at hlt; exact cs.length_eq_zero_iff.mp (by omega)

/-- Binary meet (greatest lower bound) of `x` and `y` in the left weak order on `W`. -/
noncomputable def leftWeakInf (x y : W) : W := (cs.exists_isGLB_leftWeak x y).choose

/-- Definitional unfolding of `CoxeterSystem.leftWeakInf`. -/
theorem leftWeakInf_def (x y : W) :
    cs.leftWeakInf x y = (cs.exists_isGLB_leftWeak x y).choose := (rfl)

/-- `cs.leftWeakInf x y` precedes `x` in the left weak order. -/
theorem leftWeakInf_le_left (x y : W) : cs.LeftWeakLE (cs.leftWeakInf x y) x :=
  (cs.exists_isGLB_leftWeak x y).choose_spec.1

/-- `cs.leftWeakInf x y` precedes `y` in the left weak order. -/
theorem leftWeakInf_le_right (x y : W) : cs.LeftWeakLE (cs.leftWeakInf x y) y :=
  (cs.exists_isGLB_leftWeak x y).choose_spec.2.1

/-- Any common left-weak lower bound of `x` and `y` precedes `cs.leftWeakInf x y`. -/
theorem le_leftWeakInf {u x y : W} (hx : cs.LeftWeakLE u x) (hy : cs.LeftWeakLE u y) :
    cs.LeftWeakLE u (cs.leftWeakInf x y) :=
  (cs.exists_isGLB_leftWeak x y).choose_spec.2.2 u hx hy

/-- Universal property of `cs.leftWeakInf x y`: `u` precedes it in the left weak order if and only
if `u` precedes both `x` and `y`. -/
@[simp, grind =] theorem le_leftWeakInf_iff {u x y : W} :
    cs.LeftWeakLE u (cs.leftWeakInf x y) ↔ cs.LeftWeakLE u x ∧ cs.LeftWeakLE u y :=
  ⟨fun h ↦ ⟨h.trans (cs.leftWeakInf_le_left x y), h.trans (cs.leftWeakInf_le_right x y)⟩,
   fun ⟨hx, hy⟩ ↦ cs.le_leftWeakInf hx hy⟩

/-- Uniqueness characterization of the left-weak meet `cs.leftWeakInf x y`. -/
theorem leftWeakInf_eq_iff {d x y : W} :
    cs.leftWeakInf x y = d ↔ cs.LeftWeakLE d x ∧ cs.LeftWeakLE d y ∧
      ∀ u : W, cs.LeftWeakLE u x → cs.LeftWeakLE u y → cs.LeftWeakLE u d :=
  ⟨fun h ↦ h ▸ (cs.exists_isGLB_leftWeak x y).choose_spec,
   fun ⟨hdx, hdy, hd⟩ ↦ (hd _ (cs.leftWeakInf_le_left x y) (cs.leftWeakInf_le_right x y)).antisymm
     (cs.le_leftWeakInf hdx hdy)⟩

/-- Idempotence of the left-weak meet. -/
@[simp] theorem leftWeakInf_idem (x : W) : cs.leftWeakInf x x = x :=
  (cs.leftWeakInf_le_left x x).antisymm (cs.le_leftWeakInf (by rfl) (by rfl))

/-- Meeting `1` on the left in the left weak order yields `1`. -/
@[simp] theorem one_leftWeakInf (x : W) : cs.leftWeakInf 1 x = 1 :=
  cs.leftWeakLE_one_iff.mp (cs.leftWeakInf_le_left 1 x)

/-- Meeting `1` on the right in the left weak order yields `1`. -/
@[simp] theorem leftWeakInf_one (x : W) : cs.leftWeakInf x 1 = 1 :=
  cs.leftWeakLE_one_iff.mp (cs.leftWeakInf_le_right x 1)

/-- Commutativity of the left-weak meet. -/
theorem leftWeakInf_comm (x y : W) : cs.leftWeakInf x y = cs.leftWeakInf y x :=
  (cs.le_leftWeakInf (cs.leftWeakInf_le_right x y) (cs.leftWeakInf_le_left x y)).antisymm
    (cs.le_leftWeakInf (cs.leftWeakInf_le_right y x) (cs.leftWeakInf_le_left y x))

/-- Associativity of the left-weak meet. -/
theorem leftWeakInf_assoc (x y z : W) :
    cs.leftWeakInf (cs.leftWeakInf x y) z = cs.leftWeakInf x (cs.leftWeakInf y z) :=
  (cs.le_leftWeakInf ((cs.leftWeakInf_le_left _ z).trans (cs.leftWeakInf_le_left x y))
    (cs.le_leftWeakInf ((cs.leftWeakInf_le_left _ z).trans (cs.leftWeakInf_le_right x y))
      (cs.leftWeakInf_le_right _ z))).antisymm
    (cs.le_leftWeakInf (cs.le_leftWeakInf (cs.leftWeakInf_le_left x _)
        ((cs.leftWeakInf_le_right x _).trans (cs.leftWeakInf_le_left y z)))
      ((cs.leftWeakInf_le_right x _).trans (cs.leftWeakInf_le_right y z)))

/-- Group inversion intertwines `cs.rightWeakInf` with `cs.leftWeakInf`. -/
theorem inv_rightWeakInf (x y : W) : (cs.rightWeakInf x y)⁻¹ = cs.leftWeakInf x⁻¹ y⁻¹ := by
  refine (cs.le_leftWeakInf (cs.leftWeakLE_inv_iff_rightWeakLE.mpr (cs.rightWeakInf_le_left x y))
    (cs.leftWeakLE_inv_iff_rightWeakLE.mpr (cs.rightWeakInf_le_right x y))).antisymm ?_
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, inv_inv]
  have h1 := cs.leftWeakLE_iff_rightWeakLE_inv.mp (cs.leftWeakInf_le_left x⁻¹ y⁻¹)
  have h2 := cs.leftWeakLE_iff_rightWeakLE_inv.mp (cs.leftWeakInf_le_right x⁻¹ y⁻¹)
  rw [inv_inv] at h1 h2; exact cs.le_rightWeakInf h1 h2

/-- Group inversion intertwines `cs.leftWeakInf` with `cs.rightWeakInf`. -/
theorem inv_leftWeakInf (x y : W) : (cs.leftWeakInf x y)⁻¹ = cs.rightWeakInf x⁻¹ y⁻¹ := by
  simpa using congrArg Inv.inv (cs.inv_rightWeakInf x⁻¹ y⁻¹).symm

namespace RightWeak

variable {cs}

/-- Meet-semilattice structure on `cs.RightWeak` for an arbitrary Coxeter system. -/
noncomputable instance instSemilatticeInf : SemilatticeInf cs.RightWeak where
  inf a b := ofElem (cs.rightWeakInf a.elem b.elem)
  inf_le_left a b := cs.rightWeakInf_le_left a.elem b.elem
  inf_le_right a b := cs.rightWeakInf_le_right a.elem b.elem
  le_inf _ _ _ hab hac := cs.le_rightWeakInf hab hac

/-- The underlying group element of the meet `a ⊓ b` in `cs.RightWeak` is
`cs.rightWeakInf a.elem b.elem`. -/
@[simp] theorem inf_elem (a b : cs.RightWeak) : (a ⊓ b).elem = cs.rightWeakInf a.elem b.elem :=
  (rfl)

/-- Every principal order ideal `Set.Iic a` in `cs.RightWeak` is finite. -/
instance instFiniteIic (a : cs.RightWeak) : Finite (Set.Iic a) := by
  have hset : (Set.Iic a : Set cs.RightWeak) = ofElem '' {u : W | cs.RightWeakLE u a.elem} := by
    ext b; refine ⟨fun hb ↦ ⟨b.elem, hb, rfl⟩, ?_⟩; rintro ⟨u, hu, rfl⟩; exact hu
  exact (hset ▸ (cs.finite_setOf_rightWeakLE a.elem).image ofElem).to_subtype

/-- Join-semilattice structure on any principal order ideal `Set.Iic a` of `cs.RightWeak`. -/
noncomputable instance instSemilatticeSupIic (a : cs.RightWeak) : SemilatticeSup (Set.Iic a) where
  sup x y := ⟨ofElem (cs.rightWeakBddSup ⟨a.elem, x.property, y.property⟩),
    cs.rightWeakBddSup_le ⟨a.elem, x.property, y.property⟩ x.property y.property⟩
  le_sup_left x y := cs.le_rightWeakBddSup_left ⟨a.elem, x.property, y.property⟩
  le_sup_right x y := cs.le_rightWeakBddSup_right ⟨a.elem, x.property, y.property⟩
  sup_le x y _ hxz hyz := cs.rightWeakBddSup_le ⟨a.elem, x.property, y.property⟩ hxz hyz

/-- Lattice structure on any principal order ideal `Set.Iic a` of `cs.RightWeak`. -/
noncomputable instance instLatticeIic (a : cs.RightWeak) : Lattice (Set.Iic a) where

end RightWeak

namespace LeftWeak

variable {cs}

/-- Meet-semilattice structure on `cs.LeftWeak` for an arbitrary Coxeter system. -/
noncomputable instance instSemilatticeInf : SemilatticeInf cs.LeftWeak where
  inf a b := ofElem (cs.leftWeakInf a.elem b.elem)
  inf_le_left a b := cs.leftWeakInf_le_left a.elem b.elem
  inf_le_right a b := cs.leftWeakInf_le_right a.elem b.elem
  le_inf _ _ _ hab hac := cs.le_leftWeakInf hab hac

/-- The underlying group element of the meet `a ⊓ b` in `cs.LeftWeak` is
`cs.leftWeakInf a.elem b.elem`. -/
@[simp] theorem inf_elem (a b : cs.LeftWeak) : (a ⊓ b).elem = cs.leftWeakInf a.elem b.elem :=
  (rfl)

/-- Every principal order ideal `Set.Iic a` in `cs.LeftWeak` is finite. -/
instance instFiniteIic (a : cs.LeftWeak) : Finite (Set.Iic a) := by
  have hset : (Set.Iic a : Set cs.LeftWeak) = ofElem '' {u : W | cs.LeftWeakLE u a.elem} := by
    ext b; refine ⟨fun hb ↦ ⟨b.elem, hb, rfl⟩, ?_⟩; rintro ⟨u, hu, rfl⟩; exact hu
  exact (hset ▸ (cs.finite_setOf_leftWeakLE a.elem).image ofElem).to_subtype

/-- Join-semilattice structure on any principal order ideal `Set.Iic a` of `cs.LeftWeak`. -/
noncomputable instance instSemilatticeSupIic (a : cs.LeftWeak) : SemilatticeSup (Set.Iic a) where
  sup x y := ⟨ofElem (cs.leftWeakBddSup ⟨a.elem, x.property, y.property⟩),
    cs.leftWeakBddSup_le ⟨a.elem, x.property, y.property⟩ x.property y.property⟩
  le_sup_left x y := cs.le_leftWeakBddSup_left ⟨a.elem, x.property, y.property⟩
  le_sup_right x y := cs.le_leftWeakBddSup_right ⟨a.elem, x.property, y.property⟩
  sup_le x y _ hxz hyz := cs.leftWeakBddSup_le ⟨a.elem, x.property, y.property⟩ hxz hyz

/-- Lattice structure on any principal order ideal `Set.Iic a` of `cs.LeftWeak`. -/
noncomputable instance instLatticeIic (a : cs.LeftWeak) : Lattice (Set.Iic a) where

end LeftWeak

end BjornerSemilattice

/-! ### Longest element and self-dual finite weak-order lattice -/

section FiniteWeakLattice

variable {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)

private lemma conj_setOf_isReflection (u : W) :
    (fun t ↦ u * t * u⁻¹) '' {t : W | cs.IsReflection t} = {t : W | cs.IsReflection t} := by
  ext t; simp only [Set.mem_image, Set.mem_ofPred_eq]
  refine ⟨?_, fun ht ↦ ⟨u⁻¹ * t * u, by simpa using ht.conj u⁻¹, by group⟩⟩
  rintro ⟨t', ht', rfl⟩; exact ht'.conj u

private lemma leftInversions_eq_setOf_isReflection_of_forall_length_le {w₀ : W}
    (hmax : ∀ u : W, cs.length u ≤ cs.length w₀) :
    cs.leftInversions w₀ = {t : W | cs.IsReflection t} := by
  ext t; refine ⟨fun ht ↦ cs.isReflection_of_mem_leftInversions ht, fun ht ↦ ?_⟩
  rw [cs.mem_leftInversions]
  exact ⟨ht, lt_of_le_of_ne (hmax (t * w₀)) (ht.length_mul_right_ne w₀)⟩

private lemma leftInversions_mul_eq_sdiff_of_leftInversions_eq {w₀ : W}
    (hw₀ : cs.leftInversions w₀ = {t : W | cs.IsReflection t}) (u : W) :
    cs.leftInversions (u * w₀) = {t : W | cs.IsReflection t} \ cs.leftInversions u := by
  rw [cs.leftInversions_mul u w₀, hw₀, conj_setOf_isReflection cs u]
  ext t; simp only [Set.mem_symmDiff, Set.mem_ofPred_eq, Set.mem_sdiff]
  exact ⟨fun h ↦ h.elim (fun ⟨htu, hnot⟩ ↦ absurd (cs.isReflection_of_mem_leftInversions htu) hnot)
      id, Or.inr⟩

/-- Every finite Coxeter system admits a unique longest element `w₀` satisfying
`cs.length (u * w₀) + cs.length u = cs.length w₀` for all `u : W`. -/
theorem existsUnique_isLongest [Finite W] : ∃! w₀ : W, cs.IsLongest w₀ := by
  cases nonempty_fintype W
  obtain ⟨w₀, -, hw₀_max⟩ := Finset.exists_max_image Finset.univ cs.length Finset.univ_nonempty
  have hinv : cs.leftInversions w₀ = {t : W | cs.IsReflection t} :=
    leftInversions_eq_setOf_isReflection_of_forall_length_le cs
      fun u ↦ hw₀_max u (Finset.mem_univ u)
  have hT_fin : {t : W | cs.IsReflection t}.Finite := hinv ▸ cs.finite_leftInversions w₀
  have hw₀ : cs.IsLongest w₀ := cs.isLongest_iff.mpr fun u ↦ by
    have hmul := leftInversions_mul_eq_sdiff_of_leftInversions_eq cs hinv u
    have hsub : cs.leftInversions u ⊆ {t : W | cs.IsReflection t} :=
      fun _ ht ↦ cs.isReflection_of_mem_leftInversions ht
    have hcard := congrArg Set.ncard (Set.sdiff_union_of_subset hsub)
    rw [Set.ncard_union_eq disjoint_sdiff_self_left hT_fin.sdiff (cs.finite_leftInversions u),
      ← hmul, cs.ncard_leftInversions, cs.ncard_leftInversions, ← hinv,
      cs.ncard_leftInversions] at hcard
    exact hcard
  exact ⟨w₀, hw₀, fun w₁ hw₁ ↦ (hw₀.unique hw₁).symm⟩

/-- The unique longest element `w₀` of a finite Coxeter system. -/
noncomputable def longestElement [Finite W] : W := cs.existsUnique_isLongest.choose

/-- Definitional unfolding of `CoxeterSystem.longestElement`. -/
theorem longestElement_def [Finite W] :
    cs.longestElement = cs.existsUnique_isLongest.choose := (rfl)

/-- `cs.longestElement` satisfies the length-complementation predicate `cs.IsLongest`. -/
theorem isLongest_longestElement [Finite W] : cs.IsLongest cs.longestElement :=
  cs.existsUnique_isLongest.choose_spec.1

/-- Any element satisfying `cs.IsLongest` equals `cs.longestElement`. -/
theorem eq_longestElement_of_isLongest [Finite W] {w : W} (hw : cs.IsLongest w) :
    w = cs.longestElement := cs.existsUnique_isLongest.choose_spec.2 w hw

/-- Characterization of `cs.IsLongest w` as equality with `cs.longestElement`. -/
@[simp, grind =] theorem isLongest_iff_eq_longestElement [Finite W] {w : W} :
    cs.IsLongest w ↔ w = cs.longestElement :=
  ⟨cs.eq_longestElement_of_isLongest, fun h ↦ h ▸ cs.isLongest_longestElement⟩

/-- The longest element is an involution: `cs.longestElement * cs.longestElement = 1`. -/
@[simp] theorem longestElement_mul_self [Finite W] : cs.longestElement * cs.longestElement = 1 :=
  cs.isLongest_longestElement.mul_self

/-- The longest element is self-inverse: `cs.longestElement⁻¹ = cs.longestElement`. -/
@[simp] theorem inv_longestElement [Finite W] : cs.longestElement⁻¹ = cs.longestElement :=
  cs.isLongest_longestElement.inv_eq

/-- Left multiplication by `cs.longestElement` is an involution. -/
@[simp] theorem longestElement_mul_cancel_left [Finite W] (u : W) :
    cs.longestElement * (cs.longestElement * u) = u :=
  cs.isLongest_longestElement.mul_mul_cancel_left u

/-- Right multiplication by `cs.longestElement` is an involution. -/
@[simp] theorem longestElement_mul_cancel_right [Finite W] (u : W) :
    u * cs.longestElement * cs.longestElement = u :=
  cs.isLongest_longestElement.mul_mul_cancel_right u

/-- Right multiplication by `cs.longestElement` complements Coxeter lengths. -/
theorem length_mul_longestElement_add_length [Finite W] (u : W) :
    cs.length (u * cs.longestElement) + cs.length u = cs.length cs.longestElement :=
  cs.isLongest_longestElement.length_mul_add_length u

/-- Left multiplication by `cs.longestElement` complements Coxeter lengths. -/
theorem length_longestElement_mul_add_length [Finite W] (u : W) :
    cs.length (cs.longestElement * u) + cs.length u = cs.length cs.longestElement :=
  cs.isLongest_longestElement.length_mul_left_add_length u

/-- Every element of a finite Coxeter group has length at most `cs.length cs.longestElement`. -/
theorem length_le_length_longestElement [Finite W] (u : W) :
    cs.length u ≤ cs.length cs.longestElement := cs.isLongest_longestElement.length_le u

/-- The left inversions of `cs.longestElement` consist of all reflections of `cs`. -/
theorem leftInversions_longestElement [Finite W] :
    cs.leftInversions cs.longestElement = {t : W | cs.IsReflection t} :=
  leftInversions_eq_setOf_isReflection_of_forall_length_le cs cs.length_le_length_longestElement

/-- The right inversions of `cs.longestElement` consist of all reflections of `cs`. -/
theorem rightInversions_longestElement [Finite W] :
    cs.rightInversions cs.longestElement = {t : W | cs.IsReflection t} := by
  rw [cs.rightInversions_eq_leftInversions_inv, cs.inv_longestElement,
    cs.leftInversions_longestElement]

/-- A finite Coxeter system has finitely many reflections. -/
theorem finite_setOf_isReflection [Finite W] : {t : W | cs.IsReflection t}.Finite :=
  cs.leftInversions_longestElement ▸ cs.finite_leftInversions cs.longestElement

/-- The Coxeter length of `cs.longestElement` equals the number of reflections of `cs`. -/
theorem length_longestElement [Finite W] :
    cs.length cs.longestElement = {t : W | cs.IsReflection t}.ncard := by
  rw [← cs.leftInversions_longestElement, cs.ncard_leftInversions]

/-- Right multiplication by `cs.longestElement` complements left reflection inversion sets. -/
theorem leftInversions_mul_longestElement [Finite W] (u : W) :
    cs.leftInversions (u * cs.longestElement) =
      {t : W | cs.IsReflection t} \ cs.leftInversions u :=
  leftInversions_mul_eq_sdiff_of_leftInversions_eq cs cs.leftInversions_longestElement u

/-- Every element precedes `cs.longestElement` in the right weak order. -/
theorem rightWeakLE_longestElement [Finite W] (u : W) : cs.RightWeakLE u cs.longestElement := by
  rw [cs.rightWeakLE_iff]; have h := cs.length_mul_longestElement_add_length u⁻¹
  rw [cs.length_inv] at h; omega

/-- Every element precedes `cs.longestElement` in the left weak order. -/
theorem leftWeakLE_longestElement [Finite W] (u : W) : cs.LeftWeakLE u cs.longestElement := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, cs.inv_longestElement]
  exact cs.rightWeakLE_longestElement u⁻¹

/-- An element lies above `cs.longestElement` in the right weak order if and only if it equals
`cs.longestElement`. -/
@[simp] theorem longestElement_rightWeakLE_iff [Finite W] {u : W} :
    cs.RightWeakLE cs.longestElement u ↔ u = cs.longestElement :=
  ⟨fun h ↦ (cs.rightWeakLE_longestElement u).antisymm h,
   fun h ↦ h ▸ cs.rightWeakLE_refl cs.longestElement⟩

/-- An element lies above `cs.longestElement` in the left weak order if and only if it equals
`cs.longestElement`. -/
@[simp] theorem longestElement_leftWeakLE_iff [Finite W] {u : W} :
    cs.LeftWeakLE cs.longestElement u ↔ u = cs.longestElement :=
  ⟨fun h ↦ (cs.leftWeakLE_longestElement u).antisymm h,
   fun h ↦ h ▸ cs.leftWeakLE_refl cs.longestElement⟩

/-- Right multiplication by `cs.longestElement` reverses the right weak order. -/
@[simp] theorem rightWeakLE_mul_longestElement_iff [Finite W] {u v : W} :
    cs.RightWeakLE (v * cs.longestElement) (u * cs.longestElement) ↔ cs.RightWeakLE u v := by
  rw [cs.rightWeakLE_iff_leftInversions_subset, cs.rightWeakLE_iff_leftInversions_subset,
    cs.leftInversions_mul_longestElement, cs.leftInversions_mul_longestElement]
  refine ⟨fun h t htu ↦ ?_, fun h t ht ↦ ⟨ht.1, fun htv ↦ ht.2 (h htv)⟩⟩
  by_contra htv; exact (h ⟨cs.isReflection_of_mem_leftInversions htu, htv⟩).2 htu

/-- Left multiplication by `cs.longestElement` reverses the left weak order. -/
@[simp] theorem leftWeakLE_longestElement_mul_iff [Finite W] {u v : W} :
    cs.LeftWeakLE (cs.longestElement * v) (cs.longestElement * u) ↔ cs.LeftWeakLE u v := by
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, mul_inv_rev, mul_inv_rev, cs.inv_longestElement,
    cs.rightWeakLE_mul_longestElement_iff, cs.rightWeakLE_inv_iff_leftWeakLE]

/-- Binary join (least upper bound) of `x` and `y` in the right weak order for `[Finite W]`. -/
noncomputable def rightWeakSup [Finite W] (x y : W) : W :=
  cs.rightWeakBddSup
    ⟨cs.longestElement, cs.rightWeakLE_longestElement x, cs.rightWeakLE_longestElement y⟩

/-- Definitional unfolding of `CoxeterSystem.rightWeakSup`. -/
theorem rightWeakSup_def [Finite W] (x y : W) :
    cs.rightWeakSup x y = cs.rightWeakBddSup
      ⟨cs.longestElement, cs.rightWeakLE_longestElement x, cs.rightWeakLE_longestElement y⟩ := (rfl)

/-- `x` precedes `cs.rightWeakSup x y` in the right weak order. -/
theorem le_rightWeakSup_left [Finite W] (x y : W) : cs.RightWeakLE x (cs.rightWeakSup x y) :=
  cs.le_rightWeakBddSup_left _

/-- `y` precedes `cs.rightWeakSup x y` in the right weak order. -/
theorem le_rightWeakSup_right [Finite W] (x y : W) : cs.RightWeakLE y (cs.rightWeakSup x y) :=
  cs.le_rightWeakBddSup_right _

/-- `cs.rightWeakSup x y` precedes every common right-weak upper bound of `x` and `y`. -/
theorem rightWeakSup_le [Finite W] {x y w : W}
    (hx : cs.RightWeakLE x w) (hy : cs.RightWeakLE y w) :
    cs.RightWeakLE (cs.rightWeakSup x y) w := cs.rightWeakBddSup_le _ hx hy

/-- Universal property of `cs.rightWeakSup x y`: it precedes `w` in the right weak order if and
only if both `x` and `y` precede `w`. -/
@[simp, grind =] theorem rightWeakSup_le_iff [Finite W] {x y w : W} :
    cs.RightWeakLE (cs.rightWeakSup x y) w ↔ cs.RightWeakLE x w ∧ cs.RightWeakLE y w :=
  ⟨fun h ↦ ⟨(cs.le_rightWeakSup_left x y).trans h, (cs.le_rightWeakSup_right x y).trans h⟩,
   fun ⟨hx, hy⟩ ↦ cs.rightWeakSup_le hx hy⟩

/-- Uniqueness characterization of the right-weak join `cs.rightWeakSup x y`. -/
theorem rightWeakSup_eq_iff [Finite W] {u x y : W} :
    cs.rightWeakSup x y = u ↔ cs.RightWeakLE x u ∧ cs.RightWeakLE y u ∧
      ∀ w : W, cs.RightWeakLE x w → cs.RightWeakLE y w → cs.RightWeakLE u w :=
  ⟨fun h ↦ h ▸ ⟨cs.le_rightWeakSup_left x y, cs.le_rightWeakSup_right x y,
    fun _ hx hy ↦ cs.rightWeakSup_le hx hy⟩,
   fun ⟨hxu, hyu, hu⟩ ↦ (cs.rightWeakSup_le hxu hyu).antisymm
    (hu _ (cs.le_rightWeakSup_left x y) (cs.le_rightWeakSup_right x y))⟩

/-- Idempotence of the right-weak join. -/
@[simp] theorem rightWeakSup_idem [Finite W] (x : W) : cs.rightWeakSup x x = x :=
  (cs.rightWeakSup_le (by rfl) (by rfl)).antisymm (cs.le_rightWeakSup_left x x)

/-- Joining `1` on the left in the right weak order returns `x`. -/
@[simp] theorem one_rightWeakSup [Finite W] (x : W) : cs.rightWeakSup 1 x = x :=
  (cs.rightWeakSup_le (cs.one_rightWeakLE x) (by rfl)).antisymm (cs.le_rightWeakSup_right 1 x)

/-- Joining `1` on the right in the right weak order returns `x`. -/
@[simp] theorem rightWeakSup_one [Finite W] (x : W) : cs.rightWeakSup x 1 = x :=
  (cs.rightWeakSup_le (by rfl) (cs.one_rightWeakLE x)).antisymm (cs.le_rightWeakSup_left x 1)

/-- Joining `cs.longestElement` on the left in the right weak order yields `cs.longestElement`. -/
@[simp] theorem longestElement_rightWeakSup [Finite W] (x : W) :
    cs.rightWeakSup cs.longestElement x = cs.longestElement :=
  cs.longestElement_rightWeakLE_iff.mp (cs.le_rightWeakSup_left cs.longestElement x)

/-- Joining `cs.longestElement` on the right in the right weak order yields
`cs.longestElement`. -/
@[simp] theorem rightWeakSup_longestElement [Finite W] (x : W) :
    cs.rightWeakSup x cs.longestElement = cs.longestElement :=
  cs.longestElement_rightWeakLE_iff.mp (cs.le_rightWeakSup_right x cs.longestElement)

/-- Commutativity of the right-weak join. -/
theorem rightWeakSup_comm [Finite W] (x y : W) : cs.rightWeakSup x y = cs.rightWeakSup y x :=
  (cs.rightWeakSup_le (cs.le_rightWeakSup_right y x) (cs.le_rightWeakSup_left y x)).antisymm
    (cs.rightWeakSup_le (cs.le_rightWeakSup_right x y) (cs.le_rightWeakSup_left x y))

/-- Associativity of the right-weak join. -/
theorem rightWeakSup_assoc [Finite W] (x y z : W) :
    cs.rightWeakSup (cs.rightWeakSup x y) z = cs.rightWeakSup x (cs.rightWeakSup y z) :=
  (cs.rightWeakSup_le (cs.rightWeakSup_le (cs.le_rightWeakSup_left x _)
      ((cs.le_rightWeakSup_left y z).trans (cs.le_rightWeakSup_right x _)))
    ((cs.le_rightWeakSup_right y z).trans (cs.le_rightWeakSup_right x _))).antisymm
    (cs.rightWeakSup_le ((cs.le_rightWeakSup_left x y).trans (cs.le_rightWeakSup_left _ z))
      (cs.rightWeakSup_le ((cs.le_rightWeakSup_right x y).trans (cs.le_rightWeakSup_left _ z))
        (cs.le_rightWeakSup_right _ z)))

/-- Binary join (least upper bound) of `x` and `y` in the left weak order for `[Finite W]`. -/
noncomputable def leftWeakSup [Finite W] (x y : W) : W :=
  cs.leftWeakBddSup
    ⟨cs.longestElement, cs.leftWeakLE_longestElement x, cs.leftWeakLE_longestElement y⟩

/-- Definitional unfolding of `CoxeterSystem.leftWeakSup`. -/
theorem leftWeakSup_def [Finite W] (x y : W) :
    cs.leftWeakSup x y = cs.leftWeakBddSup
      ⟨cs.longestElement, cs.leftWeakLE_longestElement x, cs.leftWeakLE_longestElement y⟩ := (rfl)

/-- `x` precedes `cs.leftWeakSup x y` in the left weak order. -/
theorem le_leftWeakSup_left [Finite W] (x y : W) : cs.LeftWeakLE x (cs.leftWeakSup x y) :=
  cs.le_leftWeakBddSup_left _

/-- `y` precedes `cs.leftWeakSup x y` in the left weak order. -/
theorem le_leftWeakSup_right [Finite W] (x y : W) : cs.LeftWeakLE y (cs.leftWeakSup x y) :=
  cs.le_leftWeakBddSup_right _

/-- `cs.leftWeakSup x y` precedes every common left-weak upper bound of `x` and `y`. -/
theorem leftWeakSup_le [Finite W] {x y w : W}
    (hx : cs.LeftWeakLE x w) (hy : cs.LeftWeakLE y w) :
    cs.LeftWeakLE (cs.leftWeakSup x y) w := cs.leftWeakBddSup_le _ hx hy

/-- Universal property of `cs.leftWeakSup x y`: it precedes `w` in the left weak order if and only
if both `x` and `y` precede `w`. -/
@[simp, grind =] theorem leftWeakSup_le_iff [Finite W] {x y w : W} :
    cs.LeftWeakLE (cs.leftWeakSup x y) w ↔ cs.LeftWeakLE x w ∧ cs.LeftWeakLE y w :=
  ⟨fun h ↦ ⟨(cs.le_leftWeakSup_left x y).trans h, (cs.le_leftWeakSup_right x y).trans h⟩,
   fun ⟨hx, hy⟩ ↦ cs.leftWeakSup_le hx hy⟩

/-- Uniqueness characterization of the left-weak join `cs.leftWeakSup x y`. -/
theorem leftWeakSup_eq_iff [Finite W] {u x y : W} :
    cs.leftWeakSup x y = u ↔ cs.LeftWeakLE x u ∧ cs.LeftWeakLE y u ∧
      ∀ w : W, cs.LeftWeakLE x w → cs.LeftWeakLE y w → cs.LeftWeakLE u w :=
  ⟨fun h ↦ h ▸ ⟨cs.le_leftWeakSup_left x y, cs.le_leftWeakSup_right x y,
    fun _ hx hy ↦ cs.leftWeakSup_le hx hy⟩,
   fun ⟨hxu, hyu, hu⟩ ↦ (cs.leftWeakSup_le hxu hyu).antisymm
    (hu _ (cs.le_leftWeakSup_left x y) (cs.le_leftWeakSup_right x y))⟩

/-- Idempotence of the left-weak join. -/
@[simp] theorem leftWeakSup_idem [Finite W] (x : W) : cs.leftWeakSup x x = x :=
  (cs.leftWeakSup_le (by rfl) (by rfl)).antisymm (cs.le_leftWeakSup_left x x)

/-- Joining `1` on the left in the left weak order returns `x`. -/
@[simp] theorem one_leftWeakSup [Finite W] (x : W) : cs.leftWeakSup 1 x = x :=
  (cs.leftWeakSup_le (cs.one_leftWeakLE x) (by rfl)).antisymm (cs.le_leftWeakSup_right 1 x)

/-- Joining `1` on the right in the left weak order returns `x`. -/
@[simp] theorem leftWeakSup_one [Finite W] (x : W) : cs.leftWeakSup x 1 = x :=
  (cs.leftWeakSup_le (by rfl) (cs.one_leftWeakLE x)).antisymm (cs.le_leftWeakSup_left x 1)

/-- Joining `cs.longestElement` on the left in the left weak order yields `cs.longestElement`. -/
@[simp] theorem longestElement_leftWeakSup [Finite W] (x : W) :
    cs.leftWeakSup cs.longestElement x = cs.longestElement :=
  cs.longestElement_leftWeakLE_iff.mp (cs.le_leftWeakSup_left cs.longestElement x)

/-- Joining `cs.longestElement` on the right in the left weak order yields `cs.longestElement`. -/
@[simp] theorem leftWeakSup_longestElement [Finite W] (x : W) :
    cs.leftWeakSup x cs.longestElement = cs.longestElement :=
  cs.longestElement_leftWeakLE_iff.mp (cs.le_leftWeakSup_right x cs.longestElement)

/-- Commutativity of the left-weak join. -/
theorem leftWeakSup_comm [Finite W] (x y : W) : cs.leftWeakSup x y = cs.leftWeakSup y x :=
  (cs.leftWeakSup_le (cs.le_leftWeakSup_right y x) (cs.le_leftWeakSup_left y x)).antisymm
    (cs.leftWeakSup_le (cs.le_leftWeakSup_right x y) (cs.le_leftWeakSup_left x y))

/-- Associativity of the left-weak join. -/
theorem leftWeakSup_assoc [Finite W] (x y z : W) :
    cs.leftWeakSup (cs.leftWeakSup x y) z = cs.leftWeakSup x (cs.leftWeakSup y z) :=
  (cs.leftWeakSup_le (cs.leftWeakSup_le (cs.le_leftWeakSup_left x _)
      ((cs.le_leftWeakSup_left y z).trans (cs.le_leftWeakSup_right x _)))
    ((cs.le_leftWeakSup_right y z).trans (cs.le_leftWeakSup_right x _))).antisymm
    (cs.leftWeakSup_le ((cs.le_leftWeakSup_left x y).trans (cs.le_leftWeakSup_left _ z))
      (cs.leftWeakSup_le ((cs.le_leftWeakSup_right x y).trans (cs.le_leftWeakSup_left _ z))
        (cs.le_leftWeakSup_right _ z)))

/-- Group inversion intertwines `cs.rightWeakSup` with `cs.leftWeakSup`. -/
theorem inv_rightWeakSup [Finite W] (x y : W) :
    (cs.rightWeakSup x y)⁻¹ = cs.leftWeakSup x⁻¹ y⁻¹ := by
  refine LeftWeakLE.antisymm (cs := cs) ?_
    (cs.leftWeakSup_le (cs.leftWeakLE_inv_iff_rightWeakLE.mpr (cs.le_rightWeakSup_left x y))
      (cs.leftWeakLE_inv_iff_rightWeakLE.mpr (cs.le_rightWeakSup_right x y)))
  rw [cs.leftWeakLE_iff_rightWeakLE_inv, inv_inv]
  have h1 := cs.leftWeakLE_iff_rightWeakLE_inv.mp (cs.le_leftWeakSup_left x⁻¹ y⁻¹)
  have h2 := cs.leftWeakLE_iff_rightWeakLE_inv.mp (cs.le_leftWeakSup_right x⁻¹ y⁻¹)
  rw [inv_inv] at h1 h2; exact cs.rightWeakSup_le h1 h2

/-- Group inversion intertwines `cs.leftWeakSup` with `cs.rightWeakSup`. -/
theorem inv_leftWeakSup [Finite W] (x y : W) :
    (cs.leftWeakSup x y)⁻¹ = cs.rightWeakSup x⁻¹ y⁻¹ := by
  simpa using congrArg Inv.inv (cs.inv_rightWeakSup x⁻¹ y⁻¹).symm

namespace RightWeak

variable {cs}

/-- `cs.RightWeak` is finite whenever `W` is finite. -/
instance instFinite [Finite W] : Finite cs.RightWeak := Finite.of_equiv W equiv.symm

/-- Join-semilattice structure on `cs.RightWeak` for a finite Coxeter system. -/
noncomputable instance instSemilatticeSup [Finite W] : SemilatticeSup cs.RightWeak where
  sup a b := ofElem (cs.rightWeakSup a.elem b.elem)
  le_sup_left a b := cs.le_rightWeakSup_left a.elem b.elem
  le_sup_right a b := cs.le_rightWeakSup_right a.elem b.elem
  sup_le _ _ _ hac hbc := cs.rightWeakSup_le hac hbc

/-- Lattice structure on `cs.RightWeak` for a finite Coxeter system. -/
noncomputable instance instLattice [Finite W] : Lattice cs.RightWeak where

/-- Top element instance on `cs.RightWeak` for `[Finite W]`, given by `cs.longestElement`. -/
noncomputable instance instOrderTop [Finite W] : OrderTop cs.RightWeak where
  top := ofElem cs.longestElement
  le_top a := cs.rightWeakLE_longestElement a.elem

/-- Bounded order structure on `cs.RightWeak` for a finite Coxeter system. -/
noncomputable instance instBoundedOrder [Finite W] : BoundedOrder cs.RightWeak where

/-- The underlying group element of `⊤ : cs.RightWeak` is `cs.longestElement`. -/
@[simp] theorem top_elem [Finite W] : (⊤ : cs.RightWeak).elem = cs.longestElement := (rfl)

/-- The underlying group element of the join `a ⊔ b` in `cs.RightWeak` is
`cs.rightWeakSup a.elem b.elem`. -/
@[simp] theorem sup_elem [Finite W] (a b : cs.RightWeak) :
    (a ⊔ b).elem = cs.rightWeakSup a.elem b.elem := (rfl)

end RightWeak

namespace LeftWeak

variable {cs}

/-- `cs.LeftWeak` is finite whenever `W` is finite. -/
instance instFinite [Finite W] : Finite cs.LeftWeak := Finite.of_equiv W equiv.symm

/-- Join-semilattice structure on `cs.LeftWeak` for a finite Coxeter system. -/
noncomputable instance instSemilatticeSup [Finite W] : SemilatticeSup cs.LeftWeak where
  sup a b := ofElem (cs.leftWeakSup a.elem b.elem)
  le_sup_left a b := cs.le_leftWeakSup_left a.elem b.elem
  le_sup_right a b := cs.le_leftWeakSup_right a.elem b.elem
  sup_le _ _ _ hac hbc := cs.leftWeakSup_le hac hbc

/-- Lattice structure on `cs.LeftWeak` for a finite Coxeter system. -/
noncomputable instance instLattice [Finite W] : Lattice cs.LeftWeak where

/-- Top element instance on `cs.LeftWeak` for `[Finite W]`, given by `cs.longestElement`. -/
noncomputable instance instOrderTop [Finite W] : OrderTop cs.LeftWeak where
  top := ofElem cs.longestElement
  le_top a := cs.leftWeakLE_longestElement a.elem

/-- Bounded order structure on `cs.LeftWeak` for a finite Coxeter system. -/
noncomputable instance instBoundedOrder [Finite W] : BoundedOrder cs.LeftWeak where

/-- The underlying group element of `⊤ : cs.LeftWeak` is `cs.longestElement`. -/
@[simp] theorem top_elem [Finite W] : (⊤ : cs.LeftWeak).elem = cs.longestElement := (rfl)

/-- The underlying group element of the join `a ⊔ b` in `cs.LeftWeak` is
`cs.leftWeakSup a.elem b.elem`. -/
@[simp] theorem sup_elem [Finite W] (a b : cs.LeftWeak) :
    (a ⊔ b).elem = cs.leftWeakSup a.elem b.elem := (rfl)

end LeftWeak

/-- Right-multiplying by `cs.longestElement` gives an order isomorphism onto `(cs.RightWeak)ᵒᵈ`. -/
noncomputable def rightWeakDualIso [Finite W] : cs.RightWeak ≃o (cs.RightWeak)ᵒᵈ where
  toFun u := OrderDual.toDual (RightWeak.ofElem (u.elem * cs.longestElement))
  invFun u := RightWeak.ofElem ((OrderDual.ofDual u).elem * cs.longestElement)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' := by simp

/-- Evaluation of `cs.rightWeakDualIso` multiplies on the right by `cs.longestElement`. -/
@[simp] theorem rightWeakDualIso_apply [Finite W] (u : cs.RightWeak) :
    cs.rightWeakDualIso u =
      OrderDual.toDual (RightWeak.ofElem (u.elem * cs.longestElement)) := (rfl)

/-- Evaluation of `cs.rightWeakDualIso.symm` multiplies on the right by `cs.longestElement`. -/
@[simp] theorem rightWeakDualIso_symm_apply [Finite W] (u : (cs.RightWeak)ᵒᵈ) :
    cs.rightWeakDualIso.symm u =
      RightWeak.ofElem ((OrderDual.ofDual u).elem * cs.longestElement) := (rfl)

/-- Left-multiplying by `cs.longestElement` gives an order isomorphism onto `(cs.LeftWeak)ᵒᵈ`. -/
noncomputable def leftWeakDualIso [Finite W] : cs.LeftWeak ≃o (cs.LeftWeak)ᵒᵈ where
  toFun u := OrderDual.toDual (LeftWeak.ofElem (cs.longestElement * u.elem))
  invFun u := LeftWeak.ofElem (cs.longestElement * (OrderDual.ofDual u).elem)
  left_inv u := by simp
  right_inv u := by simp
  map_rel_iff' := by simp

/-- Evaluation of `cs.leftWeakDualIso` multiplies on the left by `cs.longestElement`. -/
@[simp] theorem leftWeakDualIso_apply [Finite W] (u : cs.LeftWeak) :
    cs.leftWeakDualIso u =
      OrderDual.toDual (LeftWeak.ofElem (cs.longestElement * u.elem)) := (rfl)

/-- Evaluation of `cs.leftWeakDualIso.symm` multiplies on the left by `cs.longestElement`. -/
@[simp] theorem leftWeakDualIso_symm_apply [Finite W] (u : (cs.LeftWeak)ᵒᵈ) :
    cs.leftWeakDualIso.symm u =
      LeftWeak.ofElem (cs.longestElement * (OrderDual.ofDual u).elem) := (rfl)

end FiniteWeakLattice

/-! ### Non-vacuity witnesses on finite and infinite Coxeter systems -/

section NonVacuity

/-- On the nontrivial finite Coxeter group `Equiv.Perm (Fin 3)` equipped with
`TauCeti.permCoxeterSystem 3`, the two simple reflections have meet `⊥` (`1`) and join `⊤`
(`cs.longestElement` of length `3`), strictly above both generators in `cs.RightWeak`. -/
theorem exists_join_eq_longestElement_and_meet_eq_bot_permCoxeterSystem :
    let cs := TauCeti.permCoxeterSystem 3
    ∃ a b : cs.RightWeak,
      Nontrivial cs.RightWeak ∧ a < a ⊔ b ∧ b < a ⊔ b ∧
      a ⊔ b = ⊤ ∧ cs.length (a ⊔ b).elem = 3 ∧ a ⊓ b = ⊥ := by
  let cs := TauCeti.permCoxeterSystem 3
  let a : cs.RightWeak := RightWeak.ofElem (cs.simple 0)
  let b : cs.RightWeak := RightWeak.ofElem (cs.simple 1)
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hnt : Nontrivial cs.RightWeak :=
    ⟨a, ⊥, fun h ↦ by
      have hlen := congrArg (fun x : cs.RightWeak ↦ cs.length x.elem) h; simp [a] at hlen⟩
  have hmeet : a ⊓ b = ⊥ := RightWeak.ext (cs.rightWeakInf_simple_simple_of_ne h01)
  have hM01 : CoxeterMatrix.A (3 - 1) 0 1 = 3 := TauCeti.coxeterMatrixA_eq_three (Or.inl rfl)
  have hs0_sup : cs.RightWeakLE (cs.simple 0) (a ⊔ b).elem := cs.le_rightWeakSup_left _ _
  have hs1_sup : cs.RightWeakLE (cs.simple 1) (a ⊔ b).elem := cs.le_rightWeakSup_right _ _
  have hd_le : cs.RightWeakLE
      (cs.wordProd (alternatingWord 0 1 (CoxeterMatrix.A (3 - 1) 0 1))) (a ⊔ b).elem :=
    cs.wordProd_alternatingWord_rightWeakLE h01 hs0_sup hs1_sup
  have hd_len :
      cs.length (cs.wordProd (alternatingWord 0 1 (CoxeterMatrix.A (3 - 1) 0 1))) = 3 := by
    rw [cs.length_wordProd_alternatingWord_of_simple_rightWeakLE_pair h01 hs0_sup hs1_sup, hM01]
  have htop_le3 : cs.length cs.longestElement ≤ 3 := by
    rw [TauCeti.permCoxeterSystem_length_eq_card_inversion]
    have hsub : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦
        p.1 < p.2 ∧ cs.longestElement p.2 < cs.longestElement p.1) ⊆
          Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2 := by
      intro p hp; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp.1
    have hcard3 : (Finset.univ.filter fun p : Fin 3 × Fin 3 ↦ p.1 < p.2).card = 3 := by decide
    have hcard_le := Finset.card_le_card hsub; omega
  have hsup_ge3 : 3 ≤ cs.length (a ⊔ b).elem := by have := hd_le.length_le; omega
  have hsup_le_top := cs.length_le_length_longestElement (a ⊔ b).elem
  have hlen_sup : cs.length (a ⊔ b).elem = 3 := by omega
  have hjoin_top : a ⊔ b = ⊤ := by
    refine RightWeak.ext ?_; rw [RightWeak.top_elem]; by_contra hne
    have hlt := (cs.rightWeakLE_longestElement (a ⊔ b).elem).length_lt_of_ne hne; omega
  have ha_lt : a < a ⊔ b := lt_of_le_of_ne le_sup_left fun heq ↦ by
    have h := congrArg (fun x : cs.RightWeak ↦ cs.length x.elem) heq
    have ha1 : cs.length a.elem = 1 := cs.length_simple 0; omega
  have hb_lt : b < a ⊔ b := lt_of_le_of_ne le_sup_right fun heq ↦ by
    have h := congrArg (fun x : cs.RightWeak ↦ cs.length x.elem) heq
    have hb1 : cs.length b.elem = 1 := cs.length_simple 1; omega
  exact ⟨a, b, hnt, ha_lt, hb_lt, hjoin_top, hlen_sup, hmeet⟩

/-- On the infinite dihedral Coxeter matrix `M_inf : CoxeterMatrix (Fin 2)` with `M_inf 0 1 = 0`,
`M_inf.Group` is nontrivial and infinite, the two simple reflections have no common upper bound in
`RightWeakLE`, and their meet in `SemilatticeInf` is `⊥`. -/
theorem exists_infiniteDihedral_no_upperBound_rightWeak :
    ∃ M_inf : CoxeterMatrix (Fin 2),
      M_inf 0 1 = 0 ∧ Nontrivial M_inf.Group ∧ Infinite M_inf.Group ∧
      (∀ w : M_inf.Group,
        ¬ (M_inf.toCoxeterSystem.RightWeakLE (M_inf.toCoxeterSystem.simple 0) w ∧
          M_inf.toCoxeterSystem.RightWeakLE (M_inf.toCoxeterSystem.simple 1) w)) ∧
      RightWeak.ofElem (cs := M_inf.toCoxeterSystem) (M_inf.toCoxeterSystem.simple 0) ⊓
        RightWeak.ofElem (M_inf.toCoxeterSystem.simple 1) = ⊥ := by
  let M_inf : CoxeterMatrix (Fin 2) :=
    { M := Matrix.of fun i j : Fin 2 ↦ if i = j then 1 else 0
      isSymm := Matrix.IsSymm.ext fun i j ↦ by grind [Matrix.of_apply]
      diagonal := by simp, off_diagonal := fun i j hij ↦ by simp [hij] }
  let cs := M_inf.toCoxeterSystem
  have h01 : (0 : Fin 2) ≠ 1 := by decide
  have hM01 : M_inf 0 1 = 0 := by simp [M_inf, h01]
  have hnt : Nontrivial M_inf.Group :=
    ⟨cs.simple 0, 1, fun h ↦ by have hlen := congrArg cs.length h; simp at hlen⟩
  have hinf : Infinite M_inf.Group := ⟨fun hfin ↦ by
    have hpos := (isOfFinOrder_of_finite (cs.simple 0 * cs.simple 1)).orderOf_pos
    rw [cs.orderOf_simple_mul_simple, hM01] at hpos; omega⟩
  have hno_ub : ∀ w : M_inf.Group,
      ¬ (cs.RightWeakLE (cs.simple 0) w ∧ cs.RightWeakLE (cs.simple 1) w) := by
    rintro w ⟨hw0, hw1⟩
    have hpos := cs.matrix_pos_of_simple_rightWeakLE_pair h01 hw0 hw1; omega
  have hmeet : RightWeak.ofElem (cs := cs) (cs.simple 0) ⊓
      RightWeak.ofElem (cs.simple 1) = ⊥ :=
    RightWeak.ext (cs.rightWeakInf_simple_simple_of_ne h01)
  exact ⟨M_inf, hM01, hnt, hinf, hno_ub, hmeet⟩

end NonVacuity

end CoxeterSystem
