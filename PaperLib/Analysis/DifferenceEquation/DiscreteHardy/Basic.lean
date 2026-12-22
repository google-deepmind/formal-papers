module

public import Mathlib.Analysis.Complex.Basic

/-!
# Discrete Lattice Hardy Spaces, Energies, and Shell Counts

Foundational infrastructure for nearest-neighbor discrete Hardy inequalities on the integer
lattice `ℤ^d` (`Fin d → ℤ`), proved under standard Lean axioms:

1. **Lattice geometry**: the integer squared norm `PaperLib.Lattice.latticeNormSq`,
   nearest-neighbor adjacency `PaperLib.Lattice.LatticeAdj`, the neighbor finset
   `PaperLib.Lattice.latticeNeighbors` of cardinality `2 * d`, and signed coordinate-permutation
   automorphisms `PaperLib.Lattice.signedPermEquiv`.
2. **Discrete Dirichlet energy and Hardy mass**: edge support `PaperLib.Lattice.edgeSupport`,
   Dirichlet energy `PaperLib.Lattice.dirichletEnergy`, inverse-square Hardy mass
   `PaperLib.Lattice.hardyMass`, the origin-vanishing submodule
   `PaperLib.Lattice.zeroOriginSubmodule`, the continuum constant
   `PaperLib.Lattice.continuumHardyConst`, and the variational discrete Hardy constant
   `PaperLib.Lattice.discreteHardyConst`.
3. **Radial shell counts and reductions**: finite Euclidean shells
   `PaperLib.Lattice.latticeShellFinset`, shell cardinalities `PaperLib.Lattice.latticeShellCard`
   with dimensional recursion, radial finitely supported functions
   `PaperLib.Lattice.radialFinsupp`, and exact radial formulas for `hardyMass` and
   `dirichletEnergy`.

## Main definitions

* `PaperLib.Lattice.latticeNormSq`, `PaperLib.Lattice.LatticeAdj`,
  `PaperLib.Lattice.latticeNeighbors`, `PaperLib.Lattice.signedPermEquiv`.
* `PaperLib.Lattice.edgeSupport`, `PaperLib.Lattice.dirichletEnergy`,
  `PaperLib.Lattice.hardyMass`, `PaperLib.Lattice.zeroOriginSubmodule`,
  `PaperLib.Lattice.continuumHardyConst`, `PaperLib.Lattice.discreteHardyConst`.
* `PaperLib.Lattice.latticeShellFinset`, `PaperLib.Lattice.latticeShellCard`,
  `PaperLib.Lattice.radialFinsupp`.

## Main results

* `PaperLib.Lattice.latticeNormSq_zero`, `PaperLib.Lattice.latticeNormSq_neg`,
  `PaperLib.Lattice.latticeNormSq_single`, `PaperLib.Lattice.latticeNormSq_eq_zero_iff`,
  `PaperLib.Lattice.latticeNormSq_pos_iff`, `PaperLib.Lattice.cast_latticeNormSq`,
  `PaperLib.Lattice.intCast_latticeNormSq`, `PaperLib.Lattice.latticeNormSq_add_single`,
  `PaperLib.Lattice.latticeNormSq_sub_single`, `PaperLib.Lattice.abs_coord_sq_le_latticeNormSq`,
  `PaperLib.Lattice.abs_coord_le_latticeNormSq`.
* `PaperLib.Lattice.LatticeAdj.symm`, `PaperLib.Lattice.LatticeAdj.ne`,
  `PaperLib.Lattice.latticeAdj_zero_iff`, `PaperLib.Lattice.mem_latticeNeighbors_iff`,
  `PaperLib.Lattice.card_latticeNeighbors`, `PaperLib.Lattice.sum_latticeNeighbors`,
  `PaperLib.Lattice.latticeNormSq_signedPermEquiv`,
  `PaperLib.Lattice.latticeAdj_signedPermEquiv_iff`,
  `PaperLib.Lattice.sum_latticeNeighbors_signedPermEquiv`.
* `PaperLib.Lattice.dirichletEnergy_eq_sum_of_subset`, `PaperLib.Lattice.dirichletEnergy_eq_tsum`,
  `PaperLib.Lattice.dirichletEnergy_pos_of_ne_zero`, `PaperLib.Lattice.dirichletEnergy_smul`,
  `PaperLib.Lattice.dirichletEnergy_single`, `PaperLib.Lattice.hardyMass_pos_of_ne_zero`,
  `PaperLib.Lattice.hardyMass_eq_sum_of_subset`, `PaperLib.Lattice.hardyMass_eq_tsum`,
  `PaperLib.Lattice.hardyMass_smul`, `PaperLib.Lattice.hardyMass_single_of_ne_zero`.
* `PaperLib.Lattice.discreteHardyConst_nonneg`, `PaperLib.Lattice.le_discreteHardyConst_iff`,
  `PaperLib.Lattice.mul_hardyMass_le_dirichletEnergy`,
  `PaperLib.Lattice.discreteHardyConst_lt_of_lt`.
* `PaperLib.Lattice.latticeShellCard_zero_dim`, `PaperLib.Lattice.latticeShellCard_succ`,
  `PaperLib.Lattice.hardyMass_radialFinsupp`, `PaperLib.Lattice.dirichletEnergy_radialFinsupp`.

## References

* G. H. Hardy, *Note on a theorem of Hilbert*, Math. Z. **6** (1920), 314–317,
  DOI `10.1007/bf01199965`.
* S. Golénia, *Hardy inequality and asymptotic eigenvalue distribution for discrete Laplacians*,
  J. Funct. Anal. **266** (2014), no. 5, 2662–2688, DOI `10.1016/j.jfa.2013.10.012`.
* A. A. Balinsky, W. D. Evans, and R. T. Lewis, *The Analysis and Geometry of Hardy's Inequality*,
  Springer, 2015, DOI `10.1007/978-3-319-22870-9`.
* M. Keller, Y. Pinchover, and F. Pogorzelski, *An improved discrete Hardy inequality*,
  Amer. Math. Monthly **125** (2018), 347–350, DOI `10.1080/00029890.2018.1420995`.
* Natanael Alpay, *Sharp discrete Hardy constants in low dimensions*, arXiv:2610.05421 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators

namespace PaperLib.Lattice

/-! ### 1. Lattice geometry on `Fin d → ℤ` -/

section Geometry

/-- Squared Euclidean norm `∑ j, (x j).natAbs ^ 2` of a lattice point `x : Fin d → ℤ`. -/
def latticeNormSq {d : ℕ} (x : Fin d → ℤ) : ℕ :=
  ∑ j : Fin d, (x j).natAbs ^ 2

/-- Unfolding formula for `latticeNormSq`. -/
theorem latticeNormSq_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq x = ∑ j : Fin d, (x j).natAbs ^ 2 := by rfl

@[simp, grind =]
theorem latticeNormSq_zero {d : ℕ} : latticeNormSq (0 : Fin d → ℤ) = 0 := by
  simp [latticeNormSq_def]

@[simp, grind =]
theorem latticeNormSq_neg {d : ℕ} (x : Fin d → ℤ) :
    latticeNormSq (-x) = latticeNormSq x := by
  simp [latticeNormSq_def]

@[simp]
theorem latticeNormSq_single {d : ℕ} (j : Fin d) (k : ℤ) :
    latticeNormSq (Pi.single j k) = k.natAbs ^ 2 := by
  rw [latticeNormSq_def, Finset.sum_eq_single j]
  · simp
  · intro i _ hi; simp [Pi.single_eq_of_ne hi]
  · intro hj; exact False.elim (hj (Finset.mem_univ j))

@[simp]
theorem latticeNormSq_eq_zero_iff {d : ℕ} {x : Fin d → ℤ} :
    latticeNormSq x = 0 ↔ x = 0 := by
  rw [latticeNormSq_def, Finset.sum_eq_zero_iff]
  refine ⟨fun h ↦ funext fun j ↦ ?_, by rintro rfl j _; simp⟩
  exact Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp (h j (Finset.mem_univ j)))

/-- `latticeNormSq x` is strictly positive if and only if `x ≠ 0`. -/
theorem latticeNormSq_pos_iff {d : ℕ} {x : Fin d → ℤ} :
    0 < latticeNormSq x ↔ x ≠ 0 :=
  Nat.pos_iff_ne_zero.trans latticeNormSq_eq_zero_iff.not

/-- Integer-cast expansion of `latticeNormSq x`. -/
theorem intCast_latticeNormSq {d : ℕ} (x : Fin d → ℤ) :
    (latticeNormSq x : ℤ) = ∑ j : Fin d, (x j) ^ 2 := by
  rw [latticeNormSq_def, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  push_cast
  exact sq_abs (x j)

/-- Real-cast expansion of `latticeNormSq x`. -/
theorem cast_latticeNormSq {d : ℕ} (x : Fin d → ℤ) :
    (latticeNormSq x : ℝ) = ∑ j : Fin d, (x j : ℝ) ^ 2 := by
  rw [← Int.cast_natCast, intCast_latticeNormSq]
  push_cast
  rfl

private lemma intCast_latticeNormSq_add_single_int {d : ℕ} (x : Fin d → ℤ) (j : Fin d) (c : ℤ) :
    (latticeNormSq (x + Pi.single j c) : ℤ) =
      (latticeNormSq x : ℤ) + c ^ 2 + 2 * c * x j := by
  let y : Fin d → ℤ := x + Pi.single j c
  change (latticeNormSq y : ℤ) = (latticeNormSq x : ℤ) + c ^ 2 + 2 * c * x j
  rw [intCast_latticeNormSq, intCast_latticeNormSq,
    ← Finset.add_sum_erase Finset.univ (fun i ↦ y i ^ 2) (Finset.mem_univ j),
    ← Finset.add_sum_erase Finset.univ (fun i ↦ x i ^ 2) (Finset.mem_univ j)]
  have hrest : ∑ i ∈ Finset.univ.erase j, y i ^ 2 = ∑ i ∈ Finset.univ.erase j, x i ^ 2 :=
    Finset.sum_congr rfl fun i hi ↦ by
      simp only [y, Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hi), add_zero]
  rw [hrest]
  simp only [y, Pi.add_apply, Pi.single_eq_same]
  ring

/-- Squared norm shift along `+ Pi.single j 1`. -/
theorem latticeNormSq_add_single {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    (latticeNormSq (x + Pi.single j 1) : ℤ) = (latticeNormSq x : ℤ) + 1 + 2 * x j := by
  simpa using intCast_latticeNormSq_add_single_int x j 1

/-- Squared norm shift along `- Pi.single j 1`. -/
theorem latticeNormSq_sub_single {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    (latticeNormSq (x - Pi.single j 1) : ℤ) = (latticeNormSq x : ℤ) + 1 - 2 * x j := by
  rw [sub_eq_add_neg, ← Pi.single_neg]
  linarith [intCast_latticeNormSq_add_single_int x j (-1)]

/-- Each squared coordinate magnitude is bounded by `latticeNormSq x`. -/
theorem abs_coord_sq_le_latticeNormSq {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    (x j).natAbs ^ 2 ≤ latticeNormSq x := by
  rw [latticeNormSq_def]
  exact Finset.single_le_sum (f := fun i ↦ (x i).natAbs ^ 2)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)

/-- Each coordinate magnitude is bounded by `latticeNormSq x`. -/
theorem abs_coord_le_latticeNormSq {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    (x j).natAbs ≤ latticeNormSq x :=
  (Nat.le_self_pow (by norm_num) _).trans (abs_coord_sq_le_latticeNormSq x j)

/-- Nearest-neighbor adjacency relation on `ℤ^d`. -/
def LatticeAdj {d : ℕ} (x y : Fin d → ℤ) : Prop :=
  ∃ j : Fin d, y = x + Pi.single j 1 ∨ y = x - Pi.single j 1

/-- Unfolding equivalence for `LatticeAdj`. -/
theorem latticeAdj_def {d : ℕ} (x y : Fin d → ℤ) :
    LatticeAdj x y ↔ ∃ j : Fin d, y = x + Pi.single j 1 ∨ y = x - Pi.single j 1 := by rfl

/-- Nearest-neighbor adjacency is symmetric. -/
theorem LatticeAdj.symm {d : ℕ} {x y : Fin d → ℤ} (h : LatticeAdj x y) : LatticeAdj y x := by
  rcases h with ⟨j, rfl | rfl⟩
  · exact ⟨j, Or.inr (by simp)⟩
  · exact ⟨j, Or.inl (by simp)⟩

/-- Adjacent lattice points are distinct. -/
theorem LatticeAdj.ne {d : ℕ} {x y : Fin d → ℤ} (h : LatticeAdj x y) : x ≠ y := by
  rcases h with ⟨j, rfl | rfl⟩ <;> intro heq <;>
    have h0 := congrArg (fun f : Fin d → ℤ ↦ f j) heq <;>
    simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at h0 <;> omega

/-- A lattice point is adjacent to `0` if and only if its squared Euclidean norm is `1`. -/
theorem latticeAdj_zero_iff {d : ℕ} (x : Fin d → ℤ) :
    LatticeAdj x 0 ↔ latticeNormSq x = 1 := by
  constructor
  · intro h
    rcases h.symm with ⟨j, h0 | h0⟩
    · rw [zero_add] at h0; simp [h0]
    · rw [zero_sub] at h0; simp [h0]
  · intro hnorm
    have hne : x ≠ 0 := latticeNormSq_pos_iff.mp (by omega)
    obtain ⟨j, hj⟩ : ∃ j : Fin d, x j ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext hall)
    have hj_pos : 1 ≤ (x j).natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hj)
    have hj_le : (x j).natAbs ^ 2 ≤ 1 := hnorm ▸ abs_coord_sq_le_latticeNormSq x j
    have hnat : (x j).natAbs = 1 := by nlinarith
    have hother : ∀ i : Fin d, i ≠ j → x i = 0 := by
      intro i hij
      have hsum : (x i).natAbs ^ 2 + (x j).natAbs ^ 2 ≤ latticeNormSq x := by
        rw [latticeNormSq_def, ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
        have hle := Finset.single_le_sum (f := fun k ↦ (x k).natAbs ^ 2)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_erase.mpr ⟨hij, Finset.mem_univ i⟩)
        omega
      have hi0 : (x i).natAbs ^ 2 = 0 := by rw [hnorm, hnat] at hsum; omega
      exact Int.natAbs_eq_zero.mp (sq_eq_zero_iff.mp hi0)
    rcases Int.natAbs_eq_iff.mp hnat with h1 | h1
    · refine ⟨j, Or.inr ?_⟩
      ext i; by_cases hi : i = j
      · subst hi; simp [h1]
      · simp [hother i hi, Pi.single_eq_of_ne hi]
    · refine ⟨j, Or.inl ?_⟩
      ext i; by_cases hi : i = j
      · subst hi; simp [h1]
      · simp [hother i hi, Pi.single_eq_of_ne hi]

/-- The finite set of nearest neighbors of `x : Fin d → ℤ`. -/
def latticeNeighbors {d : ℕ} (x : Fin d → ℤ) : Finset (Fin d → ℤ) :=
  Finset.univ.biUnion fun j : Fin d ↦ {x + Pi.single j 1, x - Pi.single j 1}

/-- Unfolding formula for `latticeNeighbors`. -/
theorem latticeNeighbors_def {d : ℕ} (x : Fin d → ℤ) :
    latticeNeighbors x =
      Finset.univ.biUnion fun j : Fin d ↦ {x + Pi.single j 1, x - Pi.single j 1} := by rfl

@[simp, grind =]
theorem mem_latticeNeighbors_iff {d : ℕ} (x y : Fin d → ℤ) :
    y ∈ latticeNeighbors x ↔ LatticeAdj x y := by
  simp [latticeNeighbors_def, latticeAdj_def]

private lemma add_single_ne_sub_single {d : ℕ} (x : Fin d → ℤ) (j : Fin d) :
    x + Pi.single j 1 ≠ x - Pi.single j 1 := by
  intro h
  have hj := congrArg (fun f : Fin d → ℤ ↦ f j) h
  simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hj
  omega

private lemma pairwiseDisjoint_neighborPairs {d : ℕ} (x : Fin d → ℤ) :
    ((Finset.univ : Finset (Fin d)) : Set (Fin d)).PairwiseDisjoint
      fun j ↦ ({x + Pi.single j 1, x - Pi.single j 1} : Finset (Fin d → ℤ)) := by
  intro j₁ _ j₂ _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro y hy₁ hy₂
  have hy₁' : y j₁ ≠ x j₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy₁
    rcases hy₁ with rfl | rfl <;> simp
  have hy₂' : y j₁ = x j₁ := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy₂
    rcases hy₂ with rfl | rfl <;> simp [Pi.single_eq_of_ne hne]
  exact hy₁' hy₂'

@[simp]
theorem card_latticeNeighbors {d : ℕ} (x : Fin d → ℤ) :
    (latticeNeighbors x).card = 2 * d := by
  rw [latticeNeighbors_def, Finset.card_biUnion (pairwiseDisjoint_neighborPairs x)]
  have hpair : ∀ j : Fin d,
      ({x + Pi.single j 1, x - Pi.single j 1} : Finset (Fin d → ℤ)).card = 2 :=
    fun j ↦ Finset.card_pair (add_single_ne_sub_single x j)
  simp [hpair, mul_comm]

/-- Sum over the nearest neighbors of `x`, paired along opposite coordinate directions. -/
theorem sum_latticeNeighbors {d : ℕ} {M : Type*} [AddCommMonoid M]
    (x : Fin d → ℤ) (f : (Fin d → ℤ) → M) :
    ∑ y ∈ latticeNeighbors x, f y =
      ∑ j : Fin d, (f (x + Pi.single j 1) + f (x - Pi.single j 1)) := by
  rw [latticeNeighbors_def, Finset.sum_biUnion (pairwiseDisjoint_neighborPairs x)]
  exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_pair (add_single_ne_sub_single x j)

/-- Signed coordinate-permutation automorphism `x ↦ (j ↦ ε j * x (σ j))` of `ℤ^d`. -/
def signedPermEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) : (Fin d → ℤ) ≃+ (Fin d → ℤ) where
  toFun x j := ε j * x (σ j)
  invFun y i := ε (σ.symm i) * y (σ.symm i)
  left_inv x := by ext i; rcases hε (σ.symm i) with h | h <;> simp [h]
  right_inv y := by ext j; rcases hε j with h | h <;> simp [h]
  map_add' x₁ x₂ := by ext j; simp [mul_add]

@[simp]
theorem signedPermEquiv_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (x : Fin d → ℤ) (j : Fin d) :
    signedPermEquiv σ ε hε x j = ε j * x (σ j) := by rfl

@[simp]
theorem signedPermEquiv_symm_apply {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (x : Fin d → ℤ) (j : Fin d) :
    (signedPermEquiv σ ε hε).symm x j = ε (σ.symm j) * x (σ.symm j) := by rfl

@[simp]
theorem latticeNormSq_signedPermEquiv {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (x : Fin d → ℤ) :
    latticeNormSq (signedPermEquiv σ ε hε x) = latticeNormSq x := by
  rw [latticeNormSq_def, latticeNormSq_def]
  have hterm : ∀ j : Fin d, (signedPermEquiv σ ε hε x j).natAbs ^ 2 = (x (σ j)).natAbs ^ 2 := by
    intro j; rcases hε j with h | h <;> simp [h]
  simp_rw [hterm]
  exact Fintype.sum_equiv σ _ (fun j ↦ (x j).natAbs ^ 2) fun _ ↦ rfl

private lemma latticeAdj_signedPermEquiv_mp {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) {x y : Fin d → ℤ} (hxy : LatticeAdj x y) :
    LatticeAdj (signedPermEquiv σ ε hε x) (signedPermEquiv σ ε hε y) := by
  rcases hxy with ⟨j, rfl | rfl⟩
  · have himg : signedPermEquiv σ ε hε (x + Pi.single j 1) =
        signedPermEquiv σ ε hε x + Pi.single (σ.symm j) (ε (σ.symm j)) := by
      ext i; by_cases hi : i = σ.symm j
      · subst hi; simp [mul_add]
      · have hne : σ i ≠ j := fun h ↦ hi (σ.eq_symm_apply.mpr h)
        simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
    rcases hε (σ.symm j) with h | h
    · exact ⟨σ.symm j, Or.inl (by simpa [h] using himg)⟩
    · exact ⟨σ.symm j, Or.inr (by simpa [h, sub_eq_add_neg, Pi.single_neg] using himg)⟩
  · have himg : signedPermEquiv σ ε hε (x - Pi.single j 1) =
        signedPermEquiv σ ε hε x - Pi.single (σ.symm j) (ε (σ.symm j)) := by
      ext i; by_cases hi : i = σ.symm j
      · subst hi; simp [mul_sub]
      · have hne : σ i ≠ j := fun h ↦ hi (σ.eq_symm_apply.mpr h)
        simp [Pi.single_eq_of_ne hi, Pi.single_eq_of_ne hne]
    rcases hε (σ.symm j) with h | h
    · exact ⟨σ.symm j, Or.inr (by simpa [h] using himg)⟩
    · exact ⟨σ.symm j, Or.inl (by simpa [h, sub_eq_add_neg, Pi.single_neg] using himg)⟩

/-- Signed coordinate permutations preserve nearest-neighbor adjacency. -/
theorem latticeAdj_signedPermEquiv_iff {d : ℕ} (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ)
    (hε : ∀ j, ε j = 1 ∨ ε j = -1) (x y : Fin d → ℤ) :
    LatticeAdj (signedPermEquiv σ ε hε x) (signedPermEquiv σ ε hε y) ↔ LatticeAdj x y := by
  refine ⟨fun h ↦ ?_, latticeAdj_signedPermEquiv_mp σ ε hε⟩
  have hsymm := latticeAdj_signedPermEquiv_mp σ.symm (fun j ↦ ε (σ.symm j))
    (fun j ↦ hε (σ.symm j)) h
  have heq : ∀ z : Fin d → ℤ,
      signedPermEquiv σ.symm (fun j ↦ ε (σ.symm j)) (fun j ↦ hε (σ.symm j))
        (signedPermEquiv σ ε hε z) = z := fun z ↦ by
    ext j; rcases hε (σ.symm j) with h1 | h1 <;> simp [h1]
  simpa [heq] using hsymm

/-- Reindexing a neighbor sum along a signed coordinate permutation. -/
theorem sum_latticeNeighbors_signedPermEquiv {d : ℕ} {M : Type*} [AddCommMonoid M]
    (σ : Equiv.Perm (Fin d)) (ε : Fin d → ℤ) (hε : ∀ j, ε j = 1 ∨ ε j = -1)
    (x : Fin d → ℤ) (f : (Fin d → ℤ) → M) :
    ∑ y ∈ latticeNeighbors (signedPermEquiv σ ε hε x), f y =
      ∑ y ∈ latticeNeighbors x, f (signedPermEquiv σ ε hε y) := by
  symm
  refine Finset.sum_bij (fun y _ ↦ signedPermEquiv σ ε hε y) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro y hy
    rw [mem_latticeNeighbors_iff, latticeAdj_signedPermEquiv_iff]
    exact (mem_latticeNeighbors_iff x y).mp hy
  · intro y₁ _ y₂ _ h
    exact (signedPermEquiv σ ε hε).injective h
  · intro z hz
    refine ⟨(signedPermEquiv σ ε hε).symm z, ?_, by simp⟩
    rw [mem_latticeNeighbors_iff, ← latticeAdj_signedPermEquiv_iff σ ε hε]
    simpa using (mem_latticeNeighbors_iff _ _).mp hz

end Geometry

/-! ### 2. Discrete Dirichlet energy, Hardy mass, and Hardy constants -/

section Functionals

/-- Finite set of left endpoints `x` whose incident forward edges `(x, x + e_j)` can meet
the support of `u`. -/
def edgeSupport {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) : Finset (Fin d → ℤ) :=
  u.support ∪ Finset.univ.biUnion fun j : Fin d ↦ u.support.image (fun y ↦ y - Pi.single j 1)

/-- Unfolding formula for `edgeSupport`. -/
theorem edgeSupport_def {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    edgeSupport u =
      u.support ∪ Finset.univ.biUnion
        (fun j : Fin d ↦ u.support.image (fun y ↦ y - Pi.single j 1)) := by
  rfl

/-- Membership characterization for `edgeSupport`. -/
theorem mem_edgeSupport_iff {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) (x : Fin d → ℤ) :
    x ∈ edgeSupport u ↔ u x ≠ 0 ∨ ∃ j : Fin d, u (x + Pi.single j 1) ≠ 0 := by
  simp only [edgeSupport_def, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ,
    Finset.mem_image, true_and, Finsupp.mem_support_iff]
  constructor
  · rintro (hx | ⟨j, y, hy, rfl⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨j, by simpa using hy⟩
  · rintro (hx | ⟨j, hj⟩)
    · exact Or.inl hx
    · exact Or.inr ⟨j, x + Pi.single j 1, hj, by simp⟩

/-- Support of `u` is contained in `edgeSupport u`. -/
theorem subset_edgeSupport {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    u.support ⊆ edgeSupport u :=
  Finset.subset_union_left

/-- Backward unit shifts of points in `u.support` belong to `edgeSupport u`. -/
theorem sub_single_mem_edgeSupport {d : ℕ} {u : (Fin d → ℤ) →₀ ℂ} {x : Fin d → ℤ}
    (hx : x ∈ u.support) (j : Fin d) : x - Pi.single j 1 ∈ edgeSupport u :=
  (mem_edgeSupport_iff u _).mpr (.inr ⟨j, by simpa using Finsupp.mem_support_iff.mp hx⟩)

/-- Discrete Dirichlet energy `∑_x ∑_j |u(x + e_j) - u(x)|^2` on `ℤ^d`. -/
noncomputable def dirichletEnergy {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) : ℝ :=
  ∑ x ∈ edgeSupport u, ∑ j : Fin d, ‖u (x + Pi.single j 1) - u x‖ ^ 2

/-- Unfolding formula for `dirichletEnergy`. -/
theorem dirichletEnergy_def {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    dirichletEnergy u =
      ∑ x ∈ edgeSupport u, ∑ j : Fin d, ‖u (x + Pi.single j 1) - u x‖ ^ 2 := by rfl

@[simp]
theorem dirichletEnergy_zero {d : ℕ} : dirichletEnergy (0 : (Fin d → ℤ) →₀ ℂ) = 0 := by
  simp [dirichletEnergy_def]

/-- Nonnegativity of `dirichletEnergy u`. -/
theorem dirichletEnergy_nonneg {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) : 0 ≤ dirichletEnergy u :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

private lemma sum_edge_eq_zero_of_notMem_edgeSupport {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ)
    {x : Fin d → ℤ} (hx : x ∉ edgeSupport u) :
    ∑ j : Fin d, ‖u (x + Pi.single j 1) - u x‖ ^ 2 = 0 := by
  have hx' := (mem_edgeSupport_iff u x).not.mp hx
  push Not at hx'
  exact Finset.sum_eq_zero fun j _ ↦ by
    rw [hx'.1, hx'.2 j, sub_zero, norm_zero, zero_pow two_ne_zero]

/-- Evaluation of `dirichletEnergy u` over any finset `S` containing `edgeSupport u`. -/
theorem dirichletEnergy_eq_sum_of_subset {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ)
    {S : Finset (Fin d → ℤ)} (hS : edgeSupport u ⊆ S) :
    dirichletEnergy u = ∑ x ∈ S, ∑ j : Fin d, ‖u (x + Pi.single j 1) - u x‖ ^ 2 := by
  rw [dirichletEnergy_def]
  exact Finset.sum_subset hS fun x _ hx ↦ sum_edge_eq_zero_of_notMem_edgeSupport u hx

/-- Infinite-sum representation of `dirichletEnergy u` over `ℤ^d`. -/
theorem dirichletEnergy_eq_tsum {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    dirichletEnergy u = ∑' x : Fin d → ℤ, ∑ j : Fin d, ‖u (x + Pi.single j 1) - u x‖ ^ 2 := by
  rw [dirichletEnergy_def]
  exact (tsum_eq_sum fun x hx ↦ sum_edge_eq_zero_of_notMem_edgeSupport u hx).symm

/-- For `d ≥ 1`, any nonzero finitely supported function has strictly positive Dirichlet energy. -/
theorem dirichletEnergy_pos_of_ne_zero {d : ℕ} (hd : 1 ≤ d) {u : (Fin d → ℤ) →₀ ℂ}
    (hu : u ≠ 0) : 0 < dirichletEnergy u := by
  let j₀ : Fin d := ⟨0, hd⟩
  have hne : u.support.Nonempty := Finsupp.support_nonempty_iff.mpr hu
  obtain ⟨x₀, hx₀, hmax⟩ := Finset.exists_max_image u.support (fun x ↦ x j₀) hne
  have hnext : x₀ + Pi.single j₀ 1 ∉ u.support := fun hmem ↦ by
    have hle := hmax (x₀ + Pi.single j₀ 1) hmem; simp at hle
  have hterm : 0 < ‖u (x₀ + Pi.single j₀ 1) - u x₀‖ ^ 2 := by
    rw [Finsupp.notMem_support_iff.mp hnext, zero_sub, norm_neg]
    exact sq_pos_of_pos (norm_pos_iff.mpr (Finsupp.mem_support_iff.mp hx₀))
  have hinner : 0 < ∑ j : Fin d, ‖u (x₀ + Pi.single j 1) - u x₀‖ ^ 2 :=
    Finset.sum_pos' (fun _ _ ↦ sq_nonneg _) ⟨j₀, Finset.mem_univ j₀, hterm⟩
  rw [dirichletEnergy_def]
  exact Finset.sum_pos' (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    ⟨x₀, subset_edgeSupport u hx₀, hinner⟩

/-- Scaling law `dirichletEnergy (c • u) = ‖c‖ ^ 2 * dirichletEnergy u`. -/
theorem dirichletEnergy_smul {d : ℕ} (c : ℂ) (u : (Fin d → ℤ) →₀ ℂ) :
    dirichletEnergy (c • u) = ‖c‖ ^ 2 * dirichletEnergy u := by
  rw [dirichletEnergy_eq_sum_of_subset (c • u) (S := edgeSupport u ∪ edgeSupport (c • u))
      Finset.subset_union_right,
    dirichletEnergy_eq_sum_of_subset u Finset.subset_union_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, ← mul_sub, norm_mul, mul_pow]

/-- Exact Dirichlet energy of a point mass `Finsupp.single x c`. -/
theorem dirichletEnergy_single {d : ℕ} (x : Fin d → ℤ) (c : ℂ) :
    dirichletEnergy (Finsupp.single x c) = 2 * (d : ℝ) * ‖c‖ ^ 2 := by
  let S : Finset (Fin d → ℤ) := insert x (Finset.univ.image fun j : Fin d ↦ x - Pi.single j 1)
  have hS : edgeSupport (Finsupp.single x c) ⊆ S := by
    intro y hy
    rcases (mem_edgeSupport_iff _ y).mp hy with hy0 | ⟨j, hj⟩
    · have hyx : y = x := by by_contra hne; exact hy0 (Finsupp.single_eq_of_ne hne)
      subst hyx; exact Finset.mem_insert_self _ _
    · have hyx : y + Pi.single j 1 = x := by by_contra hne; exact hj (Finsupp.single_eq_of_ne hne)
      refine Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩)
      rw [← hyx, add_sub_cancel_right]
  rw [dirichletEnergy_eq_sum_of_subset _ hS, Finset.sum_comm]
  have hinner : ∀ j : Fin d,
      ∑ y ∈ S, ‖Finsupp.single x c (y + Pi.single j 1) - Finsupp.single x c y‖ ^ 2 =
        2 * ‖c‖ ^ 2 := by
    intro j
    have hxS : x ∈ S := Finset.mem_insert_self _ _
    have hsubS : x - Pi.single j 1 ∈ S :=
      Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ j))
    have hne : x ≠ x - Pi.single j 1 := fun h ↦ by
      have hj := congrArg (fun f : Fin d → ℤ ↦ f j) h
      simp only [Pi.sub_apply, Pi.single_eq_same] at hj
      omega
    rw [← Finset.add_sum_erase _ _ hxS,
      ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hne.symm, hsubS⟩)]
    have hrest : ∑ y ∈ (S.erase x).erase (x - Pi.single j 1),
        ‖Finsupp.single x c (y + Pi.single j 1) - Finsupp.single x c y‖ ^ 2 = 0 := by
      refine Finset.sum_eq_zero fun y hy ↦ ?_
      have hy1 : y ≠ x - Pi.single j 1 := (Finset.mem_erase.mp hy).1
      have hy2 : y ≠ x := (Finset.mem_erase.mp (Finset.mem_erase.mp hy).2).1
      have hy3 : y + Pi.single j 1 ≠ x := fun h ↦ hy1 (eq_sub_of_add_eq h)
      rw [Finsupp.single_eq_of_ne hy3, Finsupp.single_eq_of_ne hy2, sub_zero, norm_zero,
        zero_pow two_ne_zero]
    have h1 : x + Pi.single j 1 ≠ x := fun h ↦ by
      have hj := congrArg (fun f : Fin d → ℤ ↦ f j) h; simp at hj
    rw [hrest, add_zero, Finsupp.single_eq_same, Finsupp.single_eq_of_ne h1, zero_sub, norm_neg,
      sub_add_cancel, Finsupp.single_eq_same, Finsupp.single_eq_of_ne hne.symm, sub_zero]
    ring
  simp_rw [hinner]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Inverse-square discrete Hardy mass `∑_{x ≠ 0} |u(x)|^2 / |x|^2`. -/
noncomputable def hardyMass {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) : ℝ :=
  ∑ x ∈ u.support.erase 0, ‖u x‖ ^ 2 / (latticeNormSq x : ℝ)

/-- Unfolding formula for `hardyMass`. -/
theorem hardyMass_def {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    hardyMass u = ∑ x ∈ u.support.erase 0, ‖u x‖ ^ 2 / (latticeNormSq x : ℝ) := by rfl

@[simp]
theorem hardyMass_zero {d : ℕ} : hardyMass (0 : (Fin d → ℤ) →₀ ℂ) = 0 := by
  simp [hardyMass_def]

/-- Nonnegativity of `hardyMass u`. -/
theorem hardyMass_nonneg {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) : 0 ≤ hardyMass u :=
  Finset.sum_nonneg fun _ _ ↦ by positivity

/-- Any nonzero function vanishing at `0` has strictly positive Hardy mass. -/
theorem hardyMass_pos_of_ne_zero {d : ℕ} {u : (Fin d → ℤ) →₀ ℂ}
    (hu0 : u 0 = 0) (hne : u ≠ 0) : 0 < hardyMass u := by
  obtain ⟨x, hx⟩ : ∃ x : Fin d → ℤ, u x ≠ 0 := by
    by_contra h; push Not at h; exact hne (Finsupp.ext h)
  have hx0 : x ≠ 0 := by rintro rfl; exact hx hu0
  have hnorm_pos : 0 < (latticeNormSq x : ℝ) := Nat.cast_pos.mpr (latticeNormSq_pos_iff.mpr hx0)
  have hterm : 0 < ‖u x‖ ^ 2 / (latticeNormSq x : ℝ) :=
    div_pos (sq_pos_of_pos (norm_pos_iff.mpr hx)) hnorm_pos
  rw [hardyMass_def]
  exact Finset.sum_pos' (fun _ _ ↦ by positivity)
    ⟨x, Finset.mem_erase.mpr ⟨hx0, Finsupp.mem_support_iff.mpr hx⟩, hterm⟩

/-- Evaluation of `hardyMass u` over any finset `S` containing `u.support.erase 0` and avoiding
the origin `0`. -/
theorem hardyMass_eq_sum_of_subset {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) {S : Finset (Fin d → ℤ)}
    (hS : u.support.erase 0 ⊆ S) (h0 : 0 ∉ S) :
    hardyMass u = ∑ x ∈ S, ‖u x‖ ^ 2 / (latticeNormSq x : ℝ) := by
  rw [hardyMass_def]
  refine Finset.sum_subset hS fun x hxS hx ↦ ?_
  have hns : x ∉ u.support := fun h ↦ hx (Finset.mem_erase.mpr ⟨fun h0x ↦ h0 (h0x ▸ hxS), h⟩)
  rw [Finsupp.notMem_support_iff.mp hns, norm_zero, zero_pow two_ne_zero, zero_div]

/-- Infinite-sum representation of `hardyMass u` over punctured lattice points `x ≠ 0`. -/
theorem hardyMass_eq_tsum {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    hardyMass u =
      ∑' x : {x : Fin d → ℤ // x ≠ 0}, ‖u x.val‖ ^ 2 / (latticeNormSq x.val : ℝ) := by
  rw [hardyMass_def]
  let S : Finset {x : Fin d → ℤ // x ≠ 0} :=
    (u.support.erase 0).attach.map
      ⟨fun x : ↥(u.support.erase 0) ↦ ⟨x.val, (Finset.mem_erase.mp x.property).1⟩,
        fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hsum :
      ∑ x ∈ u.support.erase 0, ‖u x‖ ^ 2 / (latticeNormSq x : ℝ) =
        ∑ x ∈ S, ‖u x.val‖ ^ 2 / (latticeNormSq x.val : ℝ) := by
    dsimp only [S]
    rw [Finset.sum_map]
    exact (Finset.sum_attach (u.support.erase 0)
      (fun x ↦ ‖u x‖ ^ 2 / (latticeNormSq x : ℝ))).symm
  rw [hsum]
  symm
  refine tsum_eq_sum fun x hx ↦ ?_
  have hx' : x.val ∉ u.support.erase 0 := fun hmem ↦
    hx (Finset.mem_map.mpr ⟨⟨x.val, hmem⟩, Finset.mem_attach _ _, rfl⟩)
  have hns : x.val ∉ u.support := fun h ↦ hx' (Finset.mem_erase.mpr ⟨x.property, h⟩)
  rw [Finsupp.notMem_support_iff.mp hns, norm_zero, zero_pow two_ne_zero, zero_div]

/-- Scaling law `hardyMass (c • u) = ‖c‖ ^ 2 * hardyMass u`. -/
theorem hardyMass_smul {d : ℕ} (c : ℂ) (u : (Fin d → ℤ) →₀ ℂ) :
    hardyMass (c • u) = ‖c‖ ^ 2 * hardyMass u := by
  let S := (u.support ∪ (c • u).support).erase 0
  have h0 : 0 ∉ S := Finset.notMem_erase 0 _
  rw [hardyMass_eq_sum_of_subset (c • u) (Finset.erase_subset_erase 0 Finset.subset_union_right) h0,
    hardyMass_eq_sum_of_subset u (Finset.erase_subset_erase 0 Finset.subset_union_left) h0,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul, norm_mul, mul_pow, mul_div_assoc]

/-- Exact Hardy mass of a point mass `Finsupp.single x c` away from the origin. -/
theorem hardyMass_single_of_ne_zero {d : ℕ} {x : Fin d → ℤ} (hx : x ≠ 0) (c : ℂ) :
    hardyMass (Finsupp.single x c) = ‖c‖ ^ 2 / (latticeNormSq x : ℝ) := by
  have hS : (Finsupp.single x c).support.erase 0 ⊆ {x} :=
    (Finset.erase_subset _ _).trans Finsupp.support_single_subset
  have h0 : (0 : Fin d → ℤ) ∉ ({x} : Finset (Fin d → ℤ)) := by simp [hx.symm]
  rw [hardyMass_eq_sum_of_subset _ hS h0, Finset.sum_singleton, Finsupp.single_eq_same]

/-- Submodule of finitely supported functions `u : (Fin d → ℤ) →₀ ℂ` vanishing at `0`. -/
def zeroOriginSubmodule (d : ℕ) : Submodule ℂ ((Fin d → ℤ) →₀ ℂ) where
  carrier := {u | u 0 = 0}
  add_mem' {u v} hu hv := show u 0 + v 0 = 0 by
    rw [show u 0 = 0 from hu, show v 0 = 0 from hv, add_zero]
  zero_mem' := rfl
  smul_mem' c {u} hu := show c * u 0 = 0 by rw [show u 0 = 0 from hu, mul_zero]

@[simp, grind =]
theorem mem_zeroOriginSubmodule_iff {d : ℕ} (u : (Fin d → ℤ) →₀ ℂ) :
    u ∈ zeroOriginSubmodule d ↔ u 0 = 0 := by rfl

/-- Continuum Hardy constant `((d : ℝ) - 2) ^ 2 / 4` in dimension `d`. -/
noncomputable def continuumHardyConst (d : ℕ) : ℝ := ((d : ℝ) - 2) ^ 2 / 4

/-- Unfolding formula for `continuumHardyConst`. -/
theorem continuumHardyConst_def (d : ℕ) :
    continuumHardyConst d = ((d : ℝ) - 2) ^ 2 / 4 := by rfl

/-- Sharp discrete Hardy constant on `ℤ^d` for origin-vanishing finitely supported functions. -/
noncomputable def discreteHardyConst (d : ℕ) : ℝ :=
  sInf {r : ℝ | ∃ u : (Fin d → ℤ) →₀ ℂ, u 0 = 0 ∧ u ≠ 0 ∧ r = dirichletEnergy u / hardyMass u}

/-- Unfolding formula for `discreteHardyConst`. -/
theorem discreteHardyConst_def (d : ℕ) :
    discreteHardyConst d =
      sInf {r : ℝ | ∃ u : (Fin d → ℤ) →₀ ℂ,
        u 0 = 0 ∧ u ≠ 0 ∧ r = dirichletEnergy u / hardyMass u} := by rfl

/-- Nonnegativity of `discreteHardyConst d` in every dimension `d : ℕ`. -/
theorem discreteHardyConst_nonneg (d : ℕ) : 0 ≤ discreteHardyConst d := by
  rw [discreteHardyConst_def]
  refine Real.sInf_nonneg ?_
  rintro r ⟨u, _, _, rfl⟩
  exact div_nonneg (dirichletEnergy_nonneg u) (hardyMass_nonneg u)

private lemma discreteHardySet_bddBelow (d : ℕ) :
    BddBelow
      {r : ℝ | ∃ u : (Fin d → ℤ) →₀ ℂ, u 0 = 0 ∧ u ≠ 0 ∧ r = dirichletEnergy u / hardyMass u} :=
  ⟨0, by rintro r ⟨u, _, _, rfl⟩; exact div_nonneg (dirichletEnergy_nonneg u) (hardyMass_nonneg u)⟩

private lemma discreteHardySet_nonempty {d : ℕ} (hd : 1 ≤ d) :
    {r : ℝ | ∃ u : (Fin d → ℤ) →₀ ℂ,
      u 0 = 0 ∧ u ≠ 0 ∧ r = dirichletEnergy u / hardyMass u}.Nonempty := by
  let x₀ : Fin d → ℤ := Pi.single ⟨0, hd⟩ 1
  have hx₀ : x₀ ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun f : Fin d → ℤ ↦ f ⟨0, hd⟩) h; simp [x₀] at h0
  let u₀ : (Fin d → ℤ) →₀ ℂ := Finsupp.single x₀ 1
  have hu₀0 : u₀ 0 = 0 := Finsupp.single_eq_of_ne hx₀.symm
  have hu₀ne : u₀ ≠ 0 := fun h ↦ by have h1 := DFunLike.congr_fun h x₀; simp [u₀] at h1
  exact ⟨dirichletEnergy u₀ / hardyMass u₀, u₀, hu₀0, hu₀ne, rfl⟩

/-- Characterization of lower bounds `c ≤ discreteHardyConst d` for `d ≥ 1`. -/
theorem le_discreteHardyConst_iff {d : ℕ} (hd : 1 ≤ d) (c : ℝ) :
    c ≤ discreteHardyConst d ↔
      ∀ u : (Fin d → ℤ) →₀ ℂ, u 0 = 0 → c * hardyMass u ≤ dirichletEnergy u := by
  rw [discreteHardyConst_def,
    le_csInf_iff (discreteHardySet_bddBelow d) (discreteHardySet_nonempty hd)]
  constructor
  · intro h u hu0
    by_cases hu : u = 0
    · subst hu; simp
    · exact (le_div_iff₀ (hardyMass_pos_of_ne_zero hu0 hu)).mp
        (h (dirichletEnergy u / hardyMass u) ⟨u, hu0, hu, rfl⟩)
  · rintro h r ⟨u, hu0, hu, rfl⟩
    exact (le_div_iff₀ (hardyMass_pos_of_ne_zero hu0 hu)).mpr (h u hu0)

/-- The sharp discrete Hardy inequality `discreteHardyConst d * hardyMass u ≤ dirichletEnergy u`
for `d ≥ 1` and `u 0 = 0`. -/
theorem mul_hardyMass_le_dirichletEnergy {d : ℕ} (hd : 1 ≤ d) {u : (Fin d → ℤ) →₀ ℂ}
    (hu : u 0 = 0) : discreteHardyConst d * hardyMass u ≤ dirichletEnergy u :=
  (le_discreteHardyConst_iff hd (discreteHardyConst d)).mp le_rfl u hu

/-- Strict upper bound `discreteHardyConst d < c` from an origin-vanishing nonzero witness `u`
with `dirichletEnergy u < c * hardyMass u`. -/
theorem discreteHardyConst_lt_of_lt {d : ℕ} {u : (Fin d → ℤ) →₀ ℂ} {c : ℝ}
    (hu0 : u 0 = 0) (hne : u ≠ 0) (hlt : dirichletEnergy u < c * hardyMass u) :
    discreteHardyConst d < c :=
  (csInf_le (discreteHardySet_bddBelow d) ⟨u, hu0, hne, rfl⟩).trans_lt
    ((div_lt_iff₀ (hardyMass_pos_of_ne_zero hu0 hne)).mpr hlt)

end Functionals

/-! ### 3. Radial shell counts and radial reductions -/

section Radial

/-- Finite set of lattice points `x : Fin d → ℤ` with squared Euclidean norm `n`. -/
def latticeShellFinset (d n : ℕ) : Finset (Fin d → ℤ) :=
  (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
    (fun x ↦ latticeNormSq x = n)

/-- Unfolding formula for `latticeShellFinset`. -/
theorem latticeShellFinset_def (d n : ℕ) :
    latticeShellFinset d n =
      (Fintype.piFinset fun _ : Fin d ↦ Finset.Icc (-(n : ℤ)) (n : ℤ)).filter
        (fun x ↦ latticeNormSq x = n) := by rfl

/-- Number of lattice points in `ℤ^d` with squared Euclidean norm `n`. -/
def latticeShellCard (d n : ℕ) : ℕ :=
  (latticeShellFinset d n).card

/-- Unfolding formula for `latticeShellCard`. -/
theorem latticeShellCard_def (d n : ℕ) :
    latticeShellCard d n = (latticeShellFinset d n).card := by rfl

@[simp, grind =]
theorem mem_latticeShellFinset_iff {d n : ℕ} (x : Fin d → ℤ) :
    x ∈ latticeShellFinset d n ↔ latticeNormSq x = n := by
  rw [latticeShellFinset_def, Finset.mem_filter, Fintype.mem_piFinset]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨fun j ↦ ?_, h⟩⟩
  have hle : (x j).natAbs ≤ n := h ▸ abs_coord_le_latticeNormSq x j
  rw [Finset.mem_Icc]
  exact ⟨by omega, by omega⟩

/-- In dimension `0`, the shell of squared norm `n` has `1` point for `n = 0` and `0` otherwise. -/
theorem latticeShellCard_zero_dim (n : ℕ) :
    latticeShellCard 0 n = if n = 0 then 1 else 0 := by
  rw [latticeShellCard_def]
  rcases eq_or_ne n 0 with rfl | hn
  · have hset : latticeShellFinset 0 0 = {0} := by ext x; simp [Subsingleton.elim x 0]
    simp [hset]
  · have hset : latticeShellFinset 0 n = ∅ := by
      ext x
      simp only [mem_latticeShellFinset_iff, Finset.notMem_empty, iff_false]
      rw [Subsingleton.elim x 0, latticeNormSq_zero]
      exact hn.symm
    simp [hset, hn]

private lemma latticeNormSq_cons {d : ℕ} (t : ℤ) (y : Fin d → ℤ) :
    latticeNormSq (Fin.cons t y) = t.natAbs ^ 2 + latticeNormSq y := by
  rw [latticeNormSq_def, Fin.sum_univ_succ]
  simp [latticeNormSq_def]

private lemma latticeShellCard_succ_eq_sum_Icc (d n : ℕ) :
    latticeShellCard (d + 1) n =
      ∑ t ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ),
        latticeShellCard d (n - t.natAbs ^ 2) := by
  rw [latticeShellCard_def]
  let S : Finset (Σ _ : ℤ, Fin d → ℤ) :=
    (Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ)).sigma
      fun t ↦ latticeShellFinset d (n - t.natAbs ^ 2)
  have hcard : (latticeShellFinset (d + 1) n).card = S.card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x 0, Fin.tail x⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_latticeShellFinset_iff] at hx
      have hnorm : (x 0).natAbs ^ 2 + latticeNormSq (Fin.tail x) = n := by
        rw [← latticeNormSq_cons, Fin.cons_self_tail, hx]
      have hsqrt : (x 0).natAbs ≤ Nat.sqrt n :=
        Nat.le_sqrt.mpr (by simpa [sq] using show (x 0).natAbs ^ 2 ≤ n by omega)
      have ht : x 0 ∈ Finset.Icc (-(Nat.sqrt n : ℤ)) (Nat.sqrt n : ℤ) :=
        Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      refine Finset.mem_sigma.mpr ⟨ht, ?_⟩
      rw [mem_latticeShellFinset_iff]
      exact Nat.eq_sub_of_add_eq' hnorm
    · intro x₁ _ x₂ _ h
      have h0 : x₁ 0 = x₂ 0 := congrArg Sigma.fst h
      have htail : Fin.tail x₁ = Fin.tail x₂ := by simpa using congrArg Sigma.snd h
      rw [← Fin.cons_self_tail x₁, ← Fin.cons_self_tail x₂, h0, htail]
    · rintro ⟨t, y⟩ hmem
      obtain ⟨ht, hy⟩ := Finset.mem_sigma.mp hmem
      dsimp only at ht hy
      rw [Finset.mem_Icc] at ht
      rw [mem_latticeShellFinset_iff] at hy
      have ht_nat : t.natAbs ≤ Nat.sqrt n := by omega
      have hsq : t.natAbs ^ 2 ≤ n := by simpa [sq] using Nat.le_sqrt.mp ht_nat
      refine ⟨Fin.cons t y, ?_, by simp⟩
      rw [mem_latticeShellFinset_iff, latticeNormSq_cons, hy]
      omega
  rw [hcard, Finset.card_sigma]
  rfl

private lemma sum_Icc_neg_natAbs (M : ℕ) (f : ℕ → ℕ) :
    ∑ t ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), f t.natAbs =
      f 0 + 2 * ∑ k ∈ Finset.Icc 1 M, f k := by
  let posSet : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ (k : ℤ))
  let negSet : Finset ℤ := (Finset.Icc 1 M).image (fun k : ℕ ↦ -(k : ℤ))
  have hdisj : Disjoint posSet negSet := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [posSet, negSet, Finset.mem_image, Finset.mem_Icc] at hx1 hx2
    rcases hx1 with ⟨a, ⟨ha, _⟩, rfl⟩
    rcases hx2 with ⟨b, ⟨_, _⟩, h⟩
    omega
  have h0_not : (0 : ℤ) ∉ posSet ∪ negSet := by
    simp only [posSet, negSet, Finset.mem_union, Finset.mem_image, Finset.mem_Icc]
    rintro (⟨a, ⟨ha, _⟩, h⟩ | ⟨b, ⟨hb, _⟩, h⟩) <;> omega
  have hdecomp : Finset.Icc (-(M : ℤ)) (M : ℤ) = insert 0 (posSet ∪ negSet) := by
    ext t
    simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union, posSet, negSet,
      Finset.mem_image]
    constructor
    · intro ⟨hlo, hhi⟩
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · refine Or.inr (Or.inr ⟨t.natAbs, ⟨?_, ?_⟩, ?_⟩) <;> omega
      · exact Or.inl rfl
      · refine Or.inr (Or.inl ⟨t.natAbs, ⟨?_, ?_⟩, ?_⟩) <;> omega
    · rintro (rfl | ⟨k, ⟨hk1, hk2⟩, rfl⟩ | ⟨k, ⟨hk1, hk2⟩, rfl⟩) <;> omega
  have hpos : ∑ t ∈ posSet, f t.natAbs = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  have hneg : ∑ t ∈ negSet, f t.natAbs = ∑ k ∈ Finset.Icc 1 M, f k := by
    rw [Finset.sum_image (fun a _ b _ h ↦ by omega)]
    exact Finset.sum_congr rfl fun k _ ↦ by simp
  rw [hdecomp, Finset.sum_insert h0_not, Finset.sum_union hdisj, hpos, hneg]
  simp only [Int.natAbs_zero]; ring

/-- Dimensional recursion for Euclidean lattice shell cardinalities. -/
theorem latticeShellCard_succ (d n : ℕ) :
    latticeShellCard (d + 1) n = latticeShellCard d n +
      2 * ∑ k ∈ Finset.Icc 1 (Nat.sqrt n), latticeShellCard d (n - k ^ 2) := by
  rw [latticeShellCard_succ_eq_sum_Icc,
    sum_Icc_neg_natAbs (Nat.sqrt n) (fun k ↦ latticeShellCard d (n - k ^ 2))]
  simp

/-- Radial finitely supported function on `ℤ^d` taking value `g (latticeNormSq x)` on the
annulus `1 ≤ latticeNormSq x ≤ M` and `0` elsewhere. -/
noncomputable def radialFinsupp (d M : ℕ) (g : ℕ → ℂ) : (Fin d → ℤ) →₀ ℂ :=
  Finsupp.onFinset
    ((Finset.Icc 1 M).biUnion (latticeShellFinset d))
    (fun x ↦ if 1 ≤ latticeNormSq x ∧ latticeNormSq x ≤ M then g (latticeNormSq x) else 0)
    (fun x hx ↦ by
      by_cases h : 1 ≤ latticeNormSq x ∧ latticeNormSq x ≤ M
      · exact Finset.mem_biUnion.mpr
          ⟨latticeNormSq x, Finset.mem_Icc.mpr h, (mem_latticeShellFinset_iff x).mpr rfl⟩
      · exact False.elim (hx (ite_eq_right_iff.mpr fun h' ↦ False.elim (h h'))))

@[simp]
theorem radialFinsupp_apply (d M : ℕ) (g : ℕ → ℂ) (x : Fin d → ℤ) :
    radialFinsupp d M g x =
      if 1 ≤ latticeNormSq x ∧ latticeNormSq x ≤ M then g (latticeNormSq x) else 0 := by rfl

/-- Every radial finitely supported function vanishes at the origin. -/
theorem radialFinsupp_zero_apply (d M : ℕ) (g : ℕ → ℂ) :
    radialFinsupp d M g 0 = 0 := by
  simp

private lemma pairwiseDisjoint_latticeShellFinset (d : ℕ) (S : Finset ℕ) :
    (S : Set ℕ).PairwiseDisjoint (latticeShellFinset d) := by
  intro m _ n _ hne
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxm hxn
  rw [mem_latticeShellFinset_iff] at hxm hxn
  exact hne (hxm.symm.trans hxn)

/-- Shell-by-shell formula for the Hardy mass of `radialFinsupp d M g`. -/
theorem hardyMass_radialFinsupp (d M : ℕ) (g : ℕ → ℂ) :
    hardyMass (radialFinsupp d M g) =
      ∑ n ∈ Finset.Icc 1 M, (latticeShellCard d n : ℝ) * ‖g n‖ ^ 2 / (n : ℝ) := by
  let S : Finset (Fin d → ℤ) := (Finset.Icc 1 M).biUnion (latticeShellFinset d)
  have hS : (radialFinsupp d M g).support.erase 0 ⊆ S := fun x hx ↦ by
    have hxsupp := Finsupp.mem_support_iff.mp (Finset.mem_erase.mp hx).2
    rw [radialFinsupp_apply] at hxsupp
    by_cases h : 1 ≤ latticeNormSq x ∧ latticeNormSq x ≤ M
    · exact Finset.mem_biUnion.mpr
        ⟨latticeNormSq x, Finset.mem_Icc.mpr h, (mem_latticeShellFinset_iff x).mpr rfl⟩
    · exact False.elim (hxsupp (by simp [h]))
  have h0 : 0 ∉ S := fun hmem ↦ by
    obtain ⟨n, hn, hx⟩ := Finset.mem_biUnion.mp hmem
    rw [Finset.mem_Icc] at hn
    rw [mem_latticeShellFinset_iff, latticeNormSq_zero] at hx
    omega
  rw [hardyMass_eq_sum_of_subset _ hS h0,
    Finset.sum_biUnion (pairwiseDisjoint_latticeShellFinset d (Finset.Icc 1 M))]
  refine Finset.sum_congr rfl fun n hn ↦ ?_
  rw [Finset.mem_Icc] at hn
  have hterm : ∀ x ∈ latticeShellFinset d n,
      ‖radialFinsupp d M g x‖ ^ 2 / (latticeNormSq x : ℝ) = ‖g n‖ ^ 2 / (n : ℝ) := by
    intro x hx
    rw [mem_latticeShellFinset_iff] at hx
    simp [hx, hn]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, ← latticeShellCard_def, nsmul_eq_mul,
    mul_div_assoc]

private lemma latticeNormSq_insertNth {d : ℕ} (j : Fin (d + 1)) (k : ℤ) (y : Fin d → ℤ) :
    latticeNormSq (j.insertNth (α := fun _ ↦ ℤ) k y) = latticeNormSq y + k.natAbs ^ 2 := by
  rw [latticeNormSq_def, Fin.sum_univ_succAbove _ j]
  simp [Fin.insertNth_apply_same, Fin.insertNth_apply_succAbove, latticeNormSq_def, add_comm]

private lemma insertNth_add_single {d : ℕ} (j : Fin (d + 1)) (k : ℤ) (y : Fin d → ℤ) :
    j.insertNth (α := fun _ ↦ ℤ) k y + Pi.single j 1 =
      j.insertNth (α := fun _ ↦ ℤ) (k + 1) y := by
  ext i
  induction i using j.succAboveCases with
  | x => simp [Fin.insertNth_apply_same]
  | p l => simp [Fin.insertNth_apply_succAbove]

/-- Shell-by-shell reduction of the Dirichlet energy of `radialFinsupp d M g` for `d ≥ 1`. -/
theorem dirichletEnergy_radialFinsupp {d : ℕ} (hd : 1 ≤ d) (M : ℕ) (g : ℕ → ℂ) :
    dirichletEnergy (radialFinsupp d M g) =
      (d : ℝ) * ∑ m ∈ Finset.Icc 0 M, (latticeShellCard (d - 1) m : ℝ) *
        ∑ k ∈ Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1),
          ‖(if 1 ≤ m + (k + 1).natAbs ^ 2 ∧ m + (k + 1).natAbs ^ 2 ≤ M
              then g (m + (k + 1).natAbs ^ 2) else 0) -
            (if 1 ≤ m + k.natAbs ^ 2 ∧ m + k.natAbs ^ 2 ≤ M
              then g (m + k.natAbs ^ 2) else 0)‖ ^ 2 := by
  obtain ⟨d', rfl⟩ := Nat.exists_eq_add_of_le' hd
  simp only [Nat.add_sub_cancel]
  let I : Finset ℤ := Finset.Icc (-(M : ℤ) - 1) ((M : ℤ) + 1)
  let B : Finset (Fin (d' + 1) → ℤ) := Fintype.piFinset fun _ ↦ I
  let B' : Finset (Fin d' → ℤ) := Fintype.piFinset fun _ ↦ I
  have hB : edgeSupport (radialFinsupp (d' + 1) M g) ⊆ B := fun x hx ↦ by
    rw [Fintype.mem_piFinset]
    intro l
    rw [Finset.mem_Icc]
    rcases (mem_edgeSupport_iff _ x).mp hx with hx0 | ⟨j, hj⟩
    · rw [radialFinsupp_apply] at hx0
      by_cases h : 1 ≤ latticeNormSq x ∧ latticeNormSq x ≤ M
      · have hl := (abs_coord_le_latticeNormSq x l).trans h.2; omega
      · exact False.elim (hx0 (by simp [h]))
    · rw [radialFinsupp_apply] at hj
      by_cases h : 1 ≤ latticeNormSq (x + Pi.single j 1) ∧
          latticeNormSq (x + Pi.single j 1) ≤ M
      · have hl := (abs_coord_le_latticeNormSq (x + Pi.single j 1) l).trans h.2
        by_cases hlj : l = j
        · subst hlj; simp only [Pi.add_apply, Pi.single_eq_same] at hl; omega
        · simp only [Pi.add_apply, Pi.single_eq_of_ne hlj, add_zero] at hl; omega
      · exact False.elim (hj (by simp [h]))
  rw [dirichletEnergy_eq_sum_of_subset _ hB, Finset.sum_comm]
  have hcoord : ∀ j : Fin (d' + 1),
      ∑ x ∈ B, ‖radialFinsupp (d' + 1) M g (x + Pi.single j 1) -
          radialFinsupp (d' + 1) M g x‖ ^ 2 =
        ∑ m ∈ Finset.Icc 0 M, (latticeShellCard d' m : ℝ) *
          ∑ k ∈ I,
            ‖(if 1 ≤ m + (k + 1).natAbs ^ 2 ∧ m + (k + 1).natAbs ^ 2 ≤ M
                then g (m + (k + 1).natAbs ^ 2) else 0) -
              (if 1 ≤ m + k.natAbs ^ 2 ∧ m + k.natAbs ^ 2 ≤ M
                then g (m + k.natAbs ^ 2) else 0)‖ ^ 2 := by
    intro j
    have hbij :
        ∑ x ∈ B, ‖radialFinsupp (d' + 1) M g (x + Pi.single j 1) -
            radialFinsupp (d' + 1) M g x‖ ^ 2 =
          ∑ p ∈ B' ×ˢ I,
            ‖radialFinsupp (d' + 1) M g (j.insertNth (p.2 + 1) p.1) -
              radialFinsupp (d' + 1) M g (j.insertNth p.2 p.1)‖ ^ 2 := by
      refine Finset.sum_bij (fun x _ ↦ (j.removeNth x, x j)) ?_ ?_ ?_ ?_
      · intro x hx
        rw [Fintype.mem_piFinset] at hx
        rw [Finset.mem_product, Fintype.mem_piFinset]
        exact ⟨fun i ↦ hx (j.succAbove i), hx j⟩
      · intro x₁ _ x₂ _ h
        have hrem : j.removeNth x₁ = j.removeNth x₂ := congrArg Prod.fst h
        have hj : x₁ j = x₂ j := congrArg Prod.snd h
        rw [← Fin.insertNth_self_removeNth j x₁, ← Fin.insertNth_self_removeNth j x₂, hrem, hj]
      · rintro ⟨y, k⟩ hp
        rw [Finset.mem_product, Fintype.mem_piFinset] at hp
        refine ⟨j.insertNth k y, ?_, by simp [Fin.insertNth_apply_same, Fin.removeNth_insertNth]⟩
        rw [Fintype.mem_piFinset]
        intro i
        induction i using j.succAboveCases with
        | x => simpa [Fin.insertNth_apply_same] using hp.2
        | p l => simpa [Fin.insertNth_apply_succAbove] using hp.1 l
      · intro x _
        have h1 : j.insertNth (x j) (j.removeNth x) = x := Fin.insertNth_self_removeNth j x
        have h2 : j.insertNth (x j + 1) (j.removeNth x) = x + Pi.single j 1 := by
          rw [← insertNth_add_single, h1]
        rw [h1, h2]
    rw [hbij, Finset.sum_product]
    let S' : Finset (Fin d' → ℤ) := (Finset.Icc 0 M).biUnion (latticeShellFinset d')
    have hS' : S' ⊆ B' := fun y hy ↦ by
      rw [Fintype.mem_piFinset]
      intro i
      obtain ⟨m, hm, hym⟩ := Finset.mem_biUnion.mp hy
      rw [Finset.mem_Icc] at hm
      rw [mem_latticeShellFinset_iff] at hym
      have hi : (y i).natAbs ≤ M := (abs_coord_le_latticeNormSq y i).trans (hym ▸ hm.2)
      rw [Finset.mem_Icc]
      exact ⟨by omega, by omega⟩
    have hrestrict :
        ∑ y ∈ B', ∑ k ∈ I,
          ‖radialFinsupp (d' + 1) M g (j.insertNth (k + 1) y) -
            radialFinsupp (d' + 1) M g (j.insertNth k y)‖ ^ 2 =
          ∑ y ∈ S', ∑ k ∈ I,
            ‖radialFinsupp (d' + 1) M g (j.insertNth (k + 1) y) -
              radialFinsupp (d' + 1) M g (j.insertNth k y)‖ ^ 2 := by
      symm
      refine Finset.sum_subset hS' fun y _ hy ↦ ?_
      have hyM : M < latticeNormSq y := by
        by_contra hle; push Not at hle
        exact hy (Finset.mem_biUnion.mpr
          ⟨latticeNormSq y, Finset.mem_Icc.mpr ⟨Nat.zero_le _, hle⟩,
            (mem_latticeShellFinset_iff y).mpr rfl⟩)
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      have hnorm1 : M < latticeNormSq (j.insertNth (k + 1) y) := by
        rw [latticeNormSq_insertNth]; omega
      have hnorm2 : M < latticeNormSq (j.insertNth k y) := by
        rw [latticeNormSq_insertNth]; omega
      simp [hnorm1.not_ge, hnorm2.not_ge]
    rw [hrestrict, Finset.sum_biUnion (pairwiseDisjoint_latticeShellFinset d' (Finset.Icc 0 M))]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hconst : ∀ y ∈ latticeShellFinset d' m,
        ∑ k ∈ I,
          ‖radialFinsupp (d' + 1) M g (j.insertNth (k + 1) y) -
            radialFinsupp (d' + 1) M g (j.insertNth k y)‖ ^ 2 =
          ∑ k ∈ I,
            ‖(if 1 ≤ m + (k + 1).natAbs ^ 2 ∧ m + (k + 1).natAbs ^ 2 ≤ M
                then g (m + (k + 1).natAbs ^ 2) else 0) -
              (if 1 ≤ m + k.natAbs ^ 2 ∧ m + k.natAbs ^ 2 ≤ M
                then g (m + k.natAbs ^ 2) else 0)‖ ^ 2 := by
      intro y hy
      rw [mem_latticeShellFinset_iff] at hy
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [radialFinsupp_apply, radialFinsupp_apply,
        latticeNormSq_insertNth, latticeNormSq_insertNth, hy]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, ← latticeShellCard_def, nsmul_eq_mul]
  simp_rw [hcoord]
  dsimp only [I]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one]

end Radial

end PaperLib.Lattice
