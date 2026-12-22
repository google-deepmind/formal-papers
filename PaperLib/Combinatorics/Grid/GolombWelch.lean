module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.Grid.Periodic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.ZMod.Basic

/-!
# Translational Lee-Ball Tilings and the Golomb–Welch Conjecture

This module develops translational tilings and strongly periodic center sets on $\mathbb{Z}^d$
(`Fin d → ℤ`), states the strong and weak Golomb–Welch conjectures for origin-centered closed
$\ell_1$ (Lee) balls `Combinatorics.Grid.intL1Ball`, and proves under standard Lean axioms the
unconditional strongly periodic Lee-ball tiling theorems of Golomb and Welch (1970) for
$r \in \{0, 1\}$ in every dimension and for every $r \in \mathbb{N}$ in dimensions $d \le 2$,
together with $|B_r^2| = 2r^2 + 2r + 1$ and threshold sharpness ($d \ge 3$, $r \ge 2$).

## References

- S. W. Golomb and L. R. Welch, *Perfect codes in the Lee metric and the packing of polyominoes*,
  SIAM J. Appl. Math. **18** (1970), 302–317.
- P. Horak and D. Kim, *50 years of the Golomb–Welch conjecture*, IEEE Trans. Inform. Theory
  **64** (2018), 3048–3061.
* Jarkko Kari, *Expansivity and periodicity in algebraic subshifts*, arXiv:2301.06868 (2023)
  (source licensed under CC BY 4.0).

## Main declarations

- `Combinatorics.Grid.IsGridTiling`, `Combinatorics.Grid.isGridTiling_iff_existsUnique_center`,
  `Combinatorics.Grid.IsStronglyPeriodicGridSet`: translational tilings and strong periodicity.
- `Combinatorics.Grid.StrongGolombWelchConjectureAt`,
  `Combinatorics.Grid.StrongGolombWelchConjecture`,
  `Combinatorics.Grid.WeakGolombWelchConjectureAt`,
  `Combinatorics.Grid.WeakGolombWelchConjecture`,
  `Combinatorics.Grid.weakGolombWelchConjectureAt_iff_strong_of_all_stronglyPeriodic`: strong and
  weak Golomb–Welch conjectures and their equivalence under periodicity.
- `Combinatorics.Grid.exists_stronglyPeriodic_gridTiling_intL1Ball_zero`,
  `Combinatorics.Grid.exists_stronglyPeriodic_gridTiling_intL1Ball_one`,
  `Combinatorics.Grid.card_intL1Ball_two`,
  `Combinatorics.Grid.exists_stronglyPeriodic_gridTiling_intL1Ball_of_le_two`: strongly periodic
  Lee-ball tilings for $r \in \{0, 1\}$ and $d \le 2$, planar ball size, and sharpness.
-/

public section

namespace Combinatorics.Grid

/-! ### Translational tilings and strong lattice periodicity on $\mathbb{Z}^d$ -/

section TilingsAndPeriodicity

/-- A subset $C \subseteq \mathbb{Z}^d$ (`Set (Fin d → ℤ)`) forms a translational grid tiling of
$\mathbb{Z}^d$ by a finite tile $D \subseteq \mathbb{Z}^d$ (`Finset (Fin d → ℤ)`) if every
lattice point $x \in \mathbb{Z}^d$ admits a unique $v \in D$ such that $x - v \in C$. -/
def IsGridTiling {d : ℕ} (D : Finset (Fin d → ℤ)) (C : Set (Fin d → ℤ)) : Prop :=
  ∀ x : Fin d → ℤ, ∃! v : Fin d → ℤ, v ∈ D ∧ x - v ∈ C

lemma isGridTiling_def {d : ℕ} (D : Finset (Fin d → ℤ)) (C : Set (Fin d → ℤ)) :
    IsGridTiling D C = (∀ x : Fin d → ℤ, ∃! v : Fin d → ℤ, v ∈ D ∧ x - v ∈ C) := by rfl

lemma isGridTiling_iff {d : ℕ} {D : Finset (Fin d → ℤ)} {C : Set (Fin d → ℤ)} :
    IsGridTiling D C ↔ ∀ x : Fin d → ℤ, ∃! v : Fin d → ℤ, v ∈ D ∧ x - v ∈ C := by rfl

/-- Center-centric characterization of `Combinatorics.Grid.IsGridTiling`: $C$ tiles
$\mathbb{Z}^d$ by $D$ if and only if every $x \in \mathbb{Z}^d$ admits a unique center $c \in C$
such that $x - c \in D$. -/
theorem isGridTiling_iff_existsUnique_center {d : ℕ} {D : Finset (Fin d → ℤ)}
    {C : Set (Fin d → ℤ)} :
    IsGridTiling D C ↔ ∀ x : Fin d → ℤ, ∃! c : Fin d → ℤ, c ∈ C ∧ x - c ∈ D := by
  rw [isGridTiling_iff]
  refine forall_congr' fun x ↦ ⟨fun ⟨v, ⟨hvD, hvC⟩, huniq⟩ ↦ ?_, fun ⟨c, ⟨hcC, hcD⟩, huniq⟩ ↦ ?_⟩
  · refine ⟨x - v, ⟨hvC, by rwa [sub_sub_cancel]⟩, fun c ⟨hcC, hcD⟩ ↦ ?_⟩
    rw [← huniq (x - c) ⟨hcD, by rwa [sub_sub_cancel]⟩, sub_sub_cancel]
  · refine ⟨x - c, ⟨hcD, by rwa [sub_sub_cancel]⟩, fun v ⟨hvD, hvC⟩ ↦ ?_⟩
    rw [← huniq (x - v) ⟨hvC, by rwa [sub_sub_cancel]⟩, sub_sub_cancel]

/-- The empty tile $\emptyset \subseteq \mathbb{Z}^d$ never tiles $\mathbb{Z}^d$. -/
theorem not_isGridTiling_empty_left {d : ℕ} (C : Set (Fin d → ℤ)) : ¬ IsGridTiling ∅ C :=
  fun h ↦ let ⟨v, ⟨hv, _⟩, _⟩ := h 0; Finset.notMem_empty v hv

/-- Any finite tile $D \subseteq \mathbb{Z}^d$ tiling $\mathbb{Z}^d$ is nonempty. -/
theorem IsGridTiling.nonempty_tile {d : ℕ} {D : Finset (Fin d → ℤ)} {C : Set (Fin d → ℤ)}
    (h : IsGridTiling D C) : D.Nonempty :=
  let ⟨v, ⟨hv, _⟩, _⟩ := h 0; ⟨v, hv⟩

/-- Any center set $C \subseteq \mathbb{Z}^d$ tiling $\mathbb{Z}^d$ is nonempty. -/
theorem IsGridTiling.nonempty_centers {d : ℕ} {D : Finset (Fin d → ℤ)} {C : Set (Fin d → ℤ)}
    (h : IsGridTiling D C) : C.Nonempty :=
  let ⟨v, ⟨_, hc⟩, _⟩ := h 0; ⟨0 - v, hc⟩

/-- A subset $C \subseteq \mathbb{Z}^d$ (`Set (Fin d → ℤ)`) is strongly periodic if there exists
a positive period $T > 0$ such that $x \mapsto x \in C$ is $T$-periodic along every coordinate
axis (`Combinatorics.Grid.IsLatticePeriodic`). -/
def IsStronglyPeriodicGridSet {d : ℕ} (C : Set (Fin d → ℤ)) : Prop :=
  ∃ T : ℕ, 0 < T ∧ IsLatticePeriodic T (fun x ↦ x ∈ C)

lemma isStronglyPeriodicGridSet_def {d : ℕ} (C : Set (Fin d → ℤ)) :
    IsStronglyPeriodicGridSet C =
      (∃ T : ℕ, 0 < T ∧ IsLatticePeriodic T (fun x ↦ x ∈ C)) := by rfl

lemma isStronglyPeriodicGridSet_iff {d : ℕ} {C : Set (Fin d → ℤ)} :
    IsStronglyPeriodicGridSet C ↔
      ∃ T : ℕ, 0 < T ∧ IsLatticePeriodic T (fun x ↦ x ∈ C) := by rfl

end TilingsAndPeriodicity

/-! ### Strong and Weak Golomb–Welch Conjectures -/

section Conjectures

/-- The strong Golomb–Welch assertion at $(d, r)$: no subset $C \subseteq \mathbb{Z}^d$ forms a
translational grid tiling of $\mathbb{Z}^d$ by $B_r^d = \mathrm{intL1Ball}\,0\,r$. -/
def StrongGolombWelchConjectureAt (d r : ℕ) : Prop :=
  ¬ ∃ C : Set (Fin d → ℤ), IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C

lemma strongGolombWelchConjectureAt_def (d r : ℕ) :
    StrongGolombWelchConjectureAt d r =
      ¬ ∃ C : Set (Fin d → ℤ), IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C := by rfl

lemma strongGolombWelchConjectureAt_iff {d r : ℕ} :
    StrongGolombWelchConjectureAt d r ↔
      ¬ ∃ C : Set (Fin d → ℤ), IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C := by rfl

/-- The Strong Golomb–Welch Conjecture (Golomb–Welch, 1970): for all $d \ge 3$ and $r \ge 2$,
the closed $\ell_1$ ball $B_r^d$ does not tile $\mathbb{Z}^d$ by translation. -/
def StrongGolombWelchConjecture : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → StrongGolombWelchConjectureAt d r

lemma strongGolombWelchConjecture_def :
    StrongGolombWelchConjecture =
      ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → StrongGolombWelchConjectureAt d r := by rfl

lemma strongGolombWelchConjecture_iff :
    StrongGolombWelchConjecture ↔
      ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → StrongGolombWelchConjectureAt d r := by rfl

/-- The weak Golomb–Welch assertion at $(d, r)$: no strongly periodic subset
$C \subseteq \mathbb{Z}^d$ tiles $\mathbb{Z}^d$ by $B_r^d = \mathrm{intL1Ball}\,0\,r$. -/
def WeakGolombWelchConjectureAt (d r : ℕ) : Prop :=
  ¬ ∃ C : Set (Fin d → ℤ),
    IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C ∧ IsStronglyPeriodicGridSet C

lemma weakGolombWelchConjectureAt_def (d r : ℕ) :
    WeakGolombWelchConjectureAt d r =
      ¬ ∃ C : Set (Fin d → ℤ),
        IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C ∧ IsStronglyPeriodicGridSet C := by rfl

lemma weakGolombWelchConjectureAt_iff {d r : ℕ} :
    WeakGolombWelchConjectureAt d r ↔
      ¬ ∃ C : Set (Fin d → ℤ),
        IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C ∧ IsStronglyPeriodicGridSet C := by rfl

/-- The Weak Golomb–Welch Conjecture: for all $d \ge 3$ and $r \ge 2$, the closed $\ell_1$ ball
$B_r^d$ admits no strongly periodic translational grid tiling of $\mathbb{Z}^d$. -/
def WeakGolombWelchConjecture : Prop :=
  ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → WeakGolombWelchConjectureAt d r

lemma weakGolombWelchConjecture_def :
    WeakGolombWelchConjecture =
      ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → WeakGolombWelchConjectureAt d r := by rfl

lemma weakGolombWelchConjecture_iff :
    WeakGolombWelchConjecture ↔
      ∀ d r : ℕ, 3 ≤ d → 2 ≤ r → WeakGolombWelchConjectureAt d r := by rfl

/-- `Combinatorics.Grid.StrongGolombWelchConjectureAt` implies
`Combinatorics.Grid.WeakGolombWelchConjectureAt` at $(d, r)$. -/
theorem StrongGolombWelchConjectureAt.weak {d r : ℕ}
    (h : StrongGolombWelchConjectureAt d r) : WeakGolombWelchConjectureAt d r :=
  fun ⟨C, htil, _⟩ ↦ h ⟨C, htil⟩

/-- `Combinatorics.Grid.StrongGolombWelchConjecture` implies
`Combinatorics.Grid.WeakGolombWelchConjecture`. -/
theorem StrongGolombWelchConjecture.weak (h : StrongGolombWelchConjecture) :
    WeakGolombWelchConjecture :=
  fun d r hd hr ↦ (h d r hd hr).weak

/-- Whenever every translational grid tiling of $\mathbb{Z}^d$ by $B_r^d$ is strongly periodic,
the weak and strong Golomb–Welch assertions at $(d, r)$ are equivalent. -/
theorem weakGolombWelchConjectureAt_iff_strong_of_all_stronglyPeriodic {d r : ℕ}
    (hall : ∀ C : Set (Fin d → ℤ),
      IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C → IsStronglyPeriodicGridSet C) :
    WeakGolombWelchConjectureAt d r ↔ StrongGolombWelchConjectureAt d r :=
  ⟨fun hw ⟨C, hC⟩ ↦ hw ⟨C, hC, hall C hC⟩, StrongGolombWelchConjectureAt.weak⟩

end Conjectures

/-! ### Unconditional Golomb–Welch Existence Theorems and Sharpness -/

section ExistenceAndSharpness

private lemma zmod_intCast_eq_iff_dvd_sub {m : ℕ} {a b : ℤ} :
    (a : ZMod m) = (b : ZMod m) ↔ (m : ℤ) ∣ a - b := by
  rw [← sub_eq_zero, ← Int.cast_sub, ZMod.intCast_zmod_eq_zero_iff_dvd]

private def intLinearForm {d : ℕ} (w x : Fin d → ℤ) : ℤ := ∑ i : Fin d, w i * x i

private lemma intLinearForm_zero {d : ℕ} (w : Fin d → ℤ) : intLinearForm w 0 = 0 := by
  simp [intLinearForm]

private lemma intLinearForm_neg {d : ℕ} (w x : Fin d → ℤ) :
    intLinearForm w (-x) = -intLinearForm w x := by simp [intLinearForm, Finset.sum_neg_distrib]

private lemma intLinearForm_add {d : ℕ} (w x y : Fin d → ℤ) :
    intLinearForm w (x + y) = intLinearForm w x + intLinearForm w y := by
  simp only [intLinearForm, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma intLinearForm_sub {d : ℕ} (w x y : Fin d → ℤ) :
    intLinearForm w (x - y) = intLinearForm w x - intLinearForm w y := by
  simp only [intLinearForm, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]

private lemma intLinearForm_intAxisPoint {d : ℕ} (w : Fin d → ℤ) (i : Fin d) (a : ℤ) :
    intLinearForm w (intAxisPoint d i a) = w i * a := by
  rw [intLinearForm, Finset.sum_eq_single i (fun j _ hj ↦ by simp [hj])
    (fun hi ↦ False.elim (hi (Finset.mem_univ i)))]; simp

private lemma exists_stronglyPeriodic_gridTiling_of_zmod_inj {d m : ℕ} [NeZero m]
    (D : Finset (Fin d → ℤ)) (w : Fin d → ℤ) (hcard : D.card = m)
    (hinj : ∀ v₁ ∈ D, ∀ v₂ ∈ D,
      (intLinearForm w v₁ : ZMod m) = (intLinearForm w v₂ : ZMod m) → v₁ = v₂) :
    ∃ C : Set (Fin d → ℤ), IsGridTiling D C ∧ IsStronglyPeriodicGridSet C := by
  let φ : ↥D → ZMod m := fun v ↦ (intLinearForm w v.val : ZMod m)
  have hφ_inj : Function.Injective φ :=
      fun v₁ v₂ h ↦ Subtype.ext (hinj v₁.val v₁.property v₂.val v₂.property h)
  have hφ_bij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hφ_inj, by rw [Fintype.card_coe, hcard, ZMod.card]⟩
  refine ⟨{x | (intLinearForm w x : ZMod m) = 0}, isGridTiling_iff.mpr fun x ↦ ?_,
    m, Nat.pos_of_ne_zero (NeZero.ne m), fun x i ↦ ?_⟩
  · obtain ⟨v₀, hv₀⟩ := hφ_bij.2 (intLinearForm w x : ZMod m)
    refine ⟨v₀.val, ⟨v₀.property, ?_⟩, fun v ⟨hvD, hvC⟩ ↦ ?_⟩
    · simp only [Set.mem_ofPred_eq, intLinearForm_sub, Int.cast_sub]
      exact sub_eq_zero.mpr hv₀.symm
    · simp only [Set.mem_ofPred_eq, intLinearForm_sub, Int.cast_sub, sub_eq_zero] at hvC
      exact hinj v hvD v₀.val v₀.property (hvC.symm.trans hv₀.symm)
  · simp only [Set.mem_ofPred_eq, intLinearForm_add, intLinearForm_intAxisPoint, Int.cast_add,
      Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero, add_zero]

/-- For every dimension $d \in \mathbb{N}$, the radius-$0$ Lee ball $B_0^d = \{0\}$ admits a
strongly periodic translational grid tiling of $\mathbb{Z}^d$. -/
theorem exists_stronglyPeriodic_gridTiling_intL1Ball_zero (d : ℕ) :
    ∃ C : Set (Fin d → ℤ),
      IsGridTiling (intL1Ball (0 : Fin d → ℤ) 0) C ∧ IsStronglyPeriodicGridSet C := by
  refine ⟨Set.univ, ?_, 1, Nat.one_pos, fun _ _ ↦ rfl⟩
  rw [isGridTiling_iff, intL1Ball_zero]
  exact fun _ ↦ ⟨0, ⟨Finset.mem_singleton_self 0, trivial⟩, fun _ ⟨hv, _⟩ ↦
    Finset.mem_singleton.mp hv⟩

private lemma intL1Ball_one_eq_insert_neighbors (d : ℕ) :
    intL1Ball (0 : Fin d → ℤ) 1 =
      insert (0 : Fin d → ℤ) (SimpleGraph.intLatticeNeighbors (0 : Fin d → ℤ)) := by
  ext x
  rw [mem_intL1Ball, Finset.mem_insert, SimpleGraph.mem_intLatticeNeighbors,
    SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, Nat.le_one_iff_eq_zero_or_eq_one,
    intL1Dist_eq_zero_iff, eq_comm]

private lemma card_intL1Ball_one (d : ℕ) : (intL1Ball (0 : Fin d → ℤ) 1).card = 2 * d + 1 := by
  have hnotMem : (0 : Fin d → ℤ) ∉ SimpleGraph.intLatticeNeighbors (0 : Fin d → ℤ) := by
    rw [SimpleGraph.mem_intLatticeNeighbors,
      SimpleGraph.intLatticeGraph_adj_iff_intL1Dist_eq_one, intL1Dist_self]; omega
  rw [intL1Ball_one_eq_insert_neighbors, Finset.card_insert_of_notMem hnotMem,
    SimpleGraph.card_intLatticeNeighbors]

private lemma mem_intL1Ball_one_cases {d : ℕ} {v : Fin d → ℤ}
    (hv : v ∈ intL1Ball (0 : Fin d → ℤ) 1) :
    v = 0 ∨ (∃ i : Fin d, v = intAxisPoint d i 1) ∨ (∃ i : Fin d, v = -intAxisPoint d i 1) := by
  rw [intL1Ball_one_eq_insert_neighbors, Finset.mem_insert, SimpleGraph.intLatticeNeighbors_def,
    Finset.mem_union, Finset.mem_image, Finset.mem_image] at hv
  rcases hv with rfl | ⟨i, _, rfl⟩ | ⟨i, _, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Or.inl ⟨i, zero_add _⟩)
  · exact Or.inr (Or.inr ⟨i, zero_sub _⟩)

/-- Golomb–Welch radius-$1$ tiling theorem: for every dimension $d \in \mathbb{N}$, the unit
closed $\ell_1$ (Lee) ball $B_1^d$ admits a strongly periodic translational grid tiling of
$\mathbb{Z}^d$ (with lattice period $2d + 1$). -/
theorem exists_stronglyPeriodic_gridTiling_intL1Ball_one (d : ℕ) :
    ∃ C : Set (Fin d → ℤ),
      IsGridTiling (intL1Ball (0 : Fin d → ℤ) 1) C ∧ IsStronglyPeriodicGridSet C := by
  let m : ℕ := 2 * d + 1
  have : NeZero m := ⟨by omega⟩
  let w : Fin d → ℤ := fun i ↦ (i.val : ℤ) + 1
  have hwt_bound : ∀ v ∈ intL1Ball (0 : Fin d → ℤ) 1, (intLinearForm w v).natAbs ≤ d := by
    intro v hv; rcases mem_intL1Ball_one_cases hv with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp [intLinearForm_zero]
    · rw [intLinearForm_intAxisPoint]; dsimp only [w]; omega
    · rw [intLinearForm_neg, intLinearForm_intAxisPoint]; dsimp only [w]; omega
  have hwt_inj : ∀ v₁ ∈ intL1Ball (0 : Fin d → ℤ) 1, ∀ v₂ ∈ intL1Ball (0 : Fin d → ℤ) 1,
      intLinearForm w v₁ = intLinearForm w v₂ → v₁ = v₂ := by
    intro v₁ hv₁ v₂ hv₂ heq
    rcases mem_intL1Ball_one_cases hv₁ with rfl | ⟨i, rfl⟩ | ⟨i, rfl⟩ <;>
      rcases mem_intL1Ball_one_cases hv₂ with rfl | ⟨j, rfl⟩ | ⟨j, rfl⟩ <;>
      simp only [intLinearForm_zero, intLinearForm_neg, intLinearForm_intAxisPoint, mul_one,
        w] at heq <;>
      try omega
    · rfl
    · exact congrArg (fun k ↦ intAxisPoint d k 1) (Fin.ext (by omega))
    · exact congrArg (fun k ↦ -intAxisPoint d k 1) (Fin.ext (by omega))
  refine exists_stronglyPeriodic_gridTiling_of_zmod_inj (m := m)
    (intL1Ball (0 : Fin d → ℤ) 1) w (card_intL1Ball_one d) (fun v₁ hv₁ v₂ hv₂ hmod ↦ ?_)
  have hdvd : (m : ℤ) ∣ intLinearForm w v₁ - intLinearForm w v₂ :=
    zmod_intCast_eq_iff_dvd_sub.mp hmod
  have hb₁ := hwt_bound v₁ hv₁; have hb₂ := hwt_bound v₂ hv₂
  have hlt : (intLinearForm w v₁ - intLinearForm w v₂).natAbs < (m : ℤ).natAbs := by
    have := Int.natAbs_sub_le (intLinearForm w v₁) (intLinearForm w v₂); dsimp only [m]; omega
  exact hwt_inj v₁ hv₁ v₂ hv₂
    (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt))

private lemma mem_intL1Ball_zero_two_iff {x : Fin 2 → ℤ} {r : ℕ} :
    x ∈ intL1Ball (0 : Fin 2 → ℤ) r ↔ |x 0| + |x 1| ≤ (r : ℤ) := by
  rw [mem_intL1Ball, ← Nat.cast_le (α := ℤ), natCast_intL1Dist, Fin.sum_univ_two]; simp

private lemma sum_slice_card_two (r : ℕ) :
    (∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r - a.natAbs) + 1)) =
      2 * r ^ 2 + 2 * r + 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hIcc : Finset.Icc (-((r + 1 : ℕ) : ℤ)) ((r + 1 : ℕ) : ℤ) =
        insert (-((r + 1 : ℕ) : ℤ))
          (insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ))) := by
      ext a; simp only [Finset.mem_Icc, Finset.mem_insert, Nat.cast_add, Nat.cast_one]; omega
    have hnot1 : -((r + 1 : ℕ) : ℤ) ∉
        insert ((r + 1 : ℕ) : ℤ) (Finset.Icc (-(r : ℤ)) (r : ℤ)) := by
      simp only [Finset.mem_insert, Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    have hnot2 : ((r + 1 : ℕ) : ℤ) ∉ Finset.Icc (-(r : ℤ)) (r : ℤ) := by
      simp only [Finset.mem_Icc, Nat.cast_add, Nat.cast_one]; omega
    rw [hIcc, Finset.sum_insert hnot1, Finset.sum_insert hnot2]
    have hinner :
        (∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r + 1 - a.natAbs) + 1)) =
          ∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), ((2 * (r - a.natAbs) + 1) + 2) :=
      Finset.sum_congr rfl fun a ha ↦ by rw [Finset.mem_Icc] at ha; omega
    rw [hinner, Finset.sum_add_distrib, ih, Finset.sum_const, Int.card_Icc]
    simp only [Int.natAbs_neg, Int.natAbs_natCast, tsub_self, mul_zero, zero_add, smul_eq_mul]
    have htoNat : ((r : ℤ) + 1 - -(r : ℤ)).toNat = 2 * r + 1 := by omega
    rw [htoNat]; ring

/-- Exact cardinality of the origin-centered planar $\ell_1$ (Lee) ball $B_r^2 \subseteq
\mathbb{Z}^2$: $|B_r^2| = 2r^2 + 2r + 1$ for every $r \in \mathbb{N}$. -/
theorem card_intL1Ball_two (r : ℕ) :
    (intL1Ball (0 : Fin 2 → ℤ) r).card = 2 * r ^ 2 + 2 * r + 1 := by
  let S : Finset (Σ _ : ℤ, ℤ) :=
    (Finset.Icc (-(r : ℤ)) (r : ℤ)).sigma fun a ↦
      Finset.Icc (-((r : ℤ) - |a|)) ((r : ℤ) - |a|)
  have hbij : (intL1Ball (0 : Fin 2 → ℤ) r).card = S.card := by
    refine Finset.card_bij (fun x _ ↦ ⟨x 0, x 1⟩) ?_ ?_ ?_
    · intro x hx
      rw [mem_intL1Ball_zero_two_iff] at hx; simp only [S, Finset.mem_sigma, Finset.mem_Icc]
      have := abs_nonneg (x 0); have := abs_nonneg (x 1)
      have := le_abs_self (x 0); have := neg_abs_le (x 0)
      have := le_abs_self (x 1); have := neg_abs_le (x 1); omega
    · intro x₁ _ x₂ _ h
      injection h with h0 h1; ext i; fin_cases i
      · exact h0
      · exact h1
    · intro p hp
      simp only [S, Finset.mem_sigma, Finset.mem_Icc] at hp
      refine ⟨![p.1, p.2], ?_, rfl⟩; rw [mem_intL1Ball_zero_two_iff]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rcases abs_cases p.2 with ⟨h2, _⟩ | ⟨h2, _⟩ <;> omega
  rw [hbij, Finset.card_sigma]
  have hcard_slice :
      (∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ),
        (Finset.Icc (-((r : ℤ) - |a|)) ((r : ℤ) - |a|)).card) =
      ∑ a ∈ Finset.Icc (-(r : ℤ)) (r : ℤ), (2 * (r - a.natAbs) + 1) :=
    Finset.sum_congr rfl fun a ha ↦ by
      rw [Finset.mem_Icc] at ha; rw [Int.card_Icc]
      have : |a| = (a.natAbs : ℤ) := (Int.natCast_natAbs a).symm; omega
  rw [hcard_slice, sum_slice_card_two]

/-- Golomb–Welch low-dimension tiling theorem: for every dimension $d \le 2$ and every radius
$r \in \mathbb{N}$, the closed $\ell_1$ (Lee) ball $B_r^d$ admits a strongly periodic
translational grid tiling of $\mathbb{Z}^d$. -/
theorem exists_stronglyPeriodic_gridTiling_intL1Ball_of_le_two {d : ℕ} (hd : d ≤ 2) (r : ℕ) :
    ∃ C : Set (Fin d → ℤ),
      IsGridTiling (intL1Ball (0 : Fin d → ℤ) r) C ∧ IsStronglyPeriodicGridSet C := by
  rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
  · exact ⟨Set.univ, isGridTiling_iff.mpr fun _ ↦
      ⟨0, ⟨self_mem_intL1Ball 0 r, trivial⟩, fun v _ ↦ Subsingleton.elim v 0⟩,
      1, Nat.one_pos, fun _ _ ↦ rfl⟩
  · let m : ℕ := 2 * r + 1
    have : NeZero m := ⟨by omega⟩
    have hball_eq : intL1Ball (0 : Fin 1 → ℤ) r = intLInfBall (0 : Fin 1 → ℤ) r :=
      Finset.Subset.antisymm (intL1Ball_subset_intLInfBall 0 r)
        (by simpa only [one_mul] using intLInfBall_subset_intL1Ball_mul (0 : Fin 1 → ℤ) r)
    have hcard : (intL1Ball (0 : Fin 1 → ℤ) r).card = m := by
      rw [hball_eq, intLInfBall_def, Fintype.card_piFinset, Fin.prod_univ_one, Int.card_Icc]
      dsimp only [Pi.zero_apply, m]; omega
    refine exists_stronglyPeriodic_gridTiling_of_zmod_inj (m := m)
      (intL1Ball (0 : Fin 1 → ℤ) r) (fun _ ↦ 1) hcard (fun v₁ hv₁ v₂ hv₂ hmod ↦ ?_)
    rw [hball_eq, mem_intLInfBall, intLInfDist_zero_left, intLInfNorm_le_iff] at hv₁ hv₂
    have hb₁ := hv₁ 0; have hb₂ := hv₂ 0
    simp only [intLinearForm, Fin.sum_univ_one, one_mul] at hmod
    have hdvd : (m : ℤ) ∣ v₁ 0 - v₂ 0 := zmod_intCast_eq_iff_dvd_sub.mp hmod
    have hlt : (v₁ 0 - v₂ 0).natAbs < (m : ℤ).natAbs := by
      have := Int.natAbs_sub_le (v₁ 0) (v₂ 0); dsimp only [m]; omega
    have heq0 : v₁ 0 = v₂ 0 := sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hlt)
    ext i; fin_cases i; exact heq0
  · let m : ℕ := 2 * r ^ 2 + 2 * r + 1
    have : NeZero m := ⟨by positivity⟩
    let w : Fin 2 → ℤ := ![(r : ℤ), (r : ℤ) + 1]
    refine exists_stronglyPeriodic_gridTiling_of_zmod_inj (m := m)
      (intL1Ball (0 : Fin 2 → ℤ) r) w (card_intL1Ball_two r) (fun v₁ hv₁ v₂ hv₂ hmod ↦ ?_)
    rw [mem_intL1Ball_zero_two_iff] at hv₁ hv₂
    let a : ℤ := v₁ 0 - v₂ 0; let b : ℤ := v₁ 1 - v₂ 1
    have hab : |a| + |b| ≤ 2 * (r : ℤ) := by
      have ha : |a| ≤ |v₁ 0| + |v₂ 0| := by
        simpa only [a, sub_eq_add_neg, abs_neg] using abs_add_le (v₁ 0) (-v₂ 0)
      have hb : |b| ≤ |v₁ 1| + |v₂ 1| := by
        simpa only [b, sub_eq_add_neg, abs_neg] using abs_add_le (v₁ 1) (-v₂ 1)
      linarith
    have hdvd_raw : (m : ℤ) ∣ intLinearForm w v₁ - intLinearForm w v₂ :=
      zmod_intCast_eq_iff_dvd_sub.mp hmod
    let s : ℤ := (r : ℤ) * a + ((r : ℤ) + 1) * b
    have hs_eq : intLinearForm w v₁ - intLinearForm w v₂ = s := by
      simp only [intLinearForm, Fin.sum_univ_two, w, a, b, s, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]; ring
    have hdvd : (m : ℤ) ∣ s := hs_eq ▸ hdvd_raw
    have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    have hr1 : (0 : ℤ) ≤ (r : ℤ) + 1 := by omega
    have hs_abs : |s| < (m : ℤ) := by
      have h1 : |s| ≤ |(r : ℤ) * a| + |((r : ℤ) + 1) * b| := abs_add_le _ _
      rw [abs_mul, abs_mul, abs_of_nonneg hr0, abs_of_nonneg hr1] at h1
      have h2 : (r : ℤ) * |a| + ((r : ℤ) + 1) * |b| ≤ ((r : ℤ) + 1) * (|a| + |b|) := by
        have := abs_nonneg a; nlinarith
      have h3 := mul_le_mul_of_nonneg_left hab hr1
      have hm_cast : (m : ℤ) = 2 * (r : ℤ) ^ 2 + 2 * (r : ℤ) + 1 := by
        dsimp only [m]; push_cast; ring
      nlinarith
    have hs_lt : s.natAbs < (m : ℤ).natAbs := by have := Int.natCast_natAbs s; omega
    have hs0 : s = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hdvd hs_lt
    let k : ℤ := a + b
    have hb_eq : b = -(r : ℤ) * k := by dsimp only [s, k] at hs0 ⊢; linarith
    have ha_eq : a = ((r : ℤ) + 1) * k := by dsimp only [k] at hb_eq ⊢; linarith
    have ha_abs : |a| = ((r : ℤ) + 1) * |k| := by rw [ha_eq, abs_mul, abs_of_nonneg hr1]
    have hb_abs : |b| = (r : ℤ) * |k| := by
      rw [hb_eq, neg_mul, abs_neg, abs_mul, abs_of_nonneg hr0]
    have hk_eq0 : k = 0 := abs_eq_zero.mp (by have := abs_nonneg k; nlinarith)
    have ha0 : v₁ 0 = v₂ 0 := sub_eq_zero.mp (ha_eq.trans (by rw [hk_eq0, mul_zero]))
    have hb0 : v₁ 1 = v₂ 1 := sub_eq_zero.mp (hb_eq.trans (by rw [hk_eq0, mul_zero]))
    ext i; fin_cases i
    · exact ha0
    · exact hb0

/-- Sharpness at radius $r = 0$: `Combinatorics.Grid.WeakGolombWelchConjectureAt` $d\;0$ is false
for every $d \in \mathbb{N}$. -/
theorem not_weakGolombWelchConjectureAt_zero (d : ℕ) : ¬ WeakGolombWelchConjectureAt d 0 :=
  fun h ↦ h (exists_stronglyPeriodic_gridTiling_intL1Ball_zero d)

/-- Sharpness at radius $r = 0$: `Combinatorics.Grid.StrongGolombWelchConjectureAt` $d\;0$ is
false for every $d \in \mathbb{N}$. -/
theorem not_strongGolombWelchConjectureAt_zero (d : ℕ) : ¬ StrongGolombWelchConjectureAt d 0 :=
  fun h ↦ not_weakGolombWelchConjectureAt_zero d h.weak

/-- Sharpness at radius $r = 1$: `Combinatorics.Grid.WeakGolombWelchConjectureAt` $d\;1$ is false
for every $d \in \mathbb{N}$. -/
theorem not_weakGolombWelchConjectureAt_one (d : ℕ) : ¬ WeakGolombWelchConjectureAt d 1 :=
  fun h ↦ h (exists_stronglyPeriodic_gridTiling_intL1Ball_one d)

/-- Sharpness at radius $r = 1$: `Combinatorics.Grid.StrongGolombWelchConjectureAt` $d\;1$ is
false for every $d \in \mathbb{N}$. -/
theorem not_strongGolombWelchConjectureAt_one (d : ℕ) : ¬ StrongGolombWelchConjectureAt d 1 :=
  fun h ↦ not_weakGolombWelchConjectureAt_one d h.weak

/-- Sharpness in dimensions $d \le 2$: `Combinatorics.Grid.WeakGolombWelchConjectureAt` $d\;r$ is
false for every $d \le 2$ and every $r \in \mathbb{N}$. -/
theorem not_weakGolombWelchConjectureAt_of_le_two {d : ℕ} (hd : d ≤ 2) (r : ℕ) :
    ¬ WeakGolombWelchConjectureAt d r :=
  fun h ↦ h (exists_stronglyPeriodic_gridTiling_intL1Ball_of_le_two hd r)

/-- Sharpness in dimensions $d \le 2$: `Combinatorics.Grid.StrongGolombWelchConjectureAt` $d\;r$
is false for every $d \le 2$ and every $r \in \mathbb{N}$. -/
theorem not_strongGolombWelchConjectureAt_of_le_two {d : ℕ} (hd : d ≤ 2) (r : ℕ) :
    ¬ StrongGolombWelchConjectureAt d r :=
  fun h ↦ not_weakGolombWelchConjectureAt_of_le_two hd r h.weak

end ExistenceAndSharpness

end Combinatorics.Grid
