module

public import PaperLib.Combinatorics.Grid.IntLattice
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.ValMinAbs

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Order.Interval.Finset.Nat

/-!
# Toroidal Integer Lattices, Lee Metric, and Periodic Coverings

This module develops the $\ell_1$ (Lee) norm and metric on $d$-dimensional discrete toroidal
lattices $\mathbb{Z}^d_D = \prod_{i=0}^{d-1} \mathbb{Z}_{D_i}$ (`(i : Fin d) → ZMod (D i)`),
the canonical quotient homomorphism `Combinatorics.Grid.torusProj` from $\mathbb{Z}^d$ onto
$\mathbb{Z}^d_D$ with its non-expansiveness and local box isometry properties, periodic covering
homomorphisms `Combinatorics.Grid.torusDivHom` under coordinatewise divisibility $T_i \mid D_i$,
the nearest-neighbor toroidal lattice graph `SimpleGraph.torusLatticeGraph`, and computable greedy
vertex coloring along an arbitrary vertex visitation order (`SimpleGraph.greedyColoringOfNbrs` and
`SimpleGraph.colorable_of_forall_card_neighborFinset_le`).

## Main declarations

- `Combinatorics.Grid.torusL1Norm`, `Combinatorics.Grid.torusL1Dist`: Lee $\ell_1$ norm and distance
  on $(i : \mathrm{Fin}\,d) \to \mathrm{ZMod}\,(D\,i)$.
- `Combinatorics.Grid.torusProj`: canonical quotient homomorphism $\mathbb{Z}^d \to+ \mathbb{Z}^d_D$
  together with `torusL1Dist_torusProj_le`, `torusL1Dist_torusProj_eq_of_two_mul_le`,
  `torusL1Dist_torusProj_eq_of_two_mul_lt`, and `torusProj_injOn_of_natAbs_lt`.
- `Combinatorics.Grid.torusDivHom`: periodic covering homomorphism
  $\mathbb{Z}^d_D \to+ \mathbb{Z}^d_T$ when $\forall i,\, T_i \mid D_i$, together with
  `torusL1Dist_torusDivHom_le` and `torusDivHom_ne_of_natAbs_lt`.
- `SimpleGraph.torusLatticeGraph`: nearest-neighbor toroidal lattice graph and the quotient graph
  homomorphism `SimpleGraph.torusProjHom`.
- `SimpleGraph.greedyColoringOfNbrs`, `SimpleGraph.greedyOrderColoring`,
  `SimpleGraph.colorable_of_forall_card_neighborFinset_le`: computable order-based greedy vertex
  coloring and the $(\Delta + 1)$-colorability theorem.

## References

* Heather Switzer, Andreas Stathopoulos, Eloy Romero, Jesse Laeuchli, Kostas Orginos, *Probing
  for the Trace Estimation of a Permuted Matrix Inverse Corresponding to a Lattice
  Displacement*, arXiv:2106.01275 (2021) (source licensed under CC BY 4.0).
-/

public section

section ToroidalLeeMetric

namespace Combinatorics.Grid

/-- The toroidal $\ell_1$ (Lee) norm $\|x\|_{1,\mathrm{tor}} = \sum_{i=0}^{d-1}
|\mathrm{valMinAbs}(x_i)|$ on $\mathbb{Z}^d_D = \prod_{i=0}^{d-1} \mathbb{Z}_{D_i}$. -/
def torusL1Norm {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) : ℕ :=
  ∑ i : Fin d, (ZMod.valMinAbs (x i)).natAbs

/-- Definitional unfolding of `Combinatorics.Grid.torusL1Norm`. -/
lemma torusL1Norm_def {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) :
    torusL1Norm x = ∑ i : Fin d, (ZMod.valMinAbs (x i)).natAbs := by rfl

/-- The toroidal $\ell_1$ norm of $0$ is $0$. -/
@[simp, grind =]
lemma torusL1Norm_zero {d : ℕ} (D : Fin d → ℕ) :
    torusL1Norm (0 : (i : Fin d) → ZMod (D i)) = 0 := by
  simp [torusL1Norm]

/-- Negation preserves `Combinatorics.Grid.torusL1Norm`. -/
@[simp, grind =]
lemma torusL1Norm_neg {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) :
    torusL1Norm (-x) = torusL1Norm x := by
  simp [torusL1Norm]

/-- `Combinatorics.Grid.torusL1Norm` vanishes if and only if the point is $0$. -/
lemma torusL1Norm_eq_zero_iff {d : ℕ} {D : Fin d → ℕ} {x : (i : Fin d) → ZMod (D i)} :
    torusL1Norm x = 0 ↔ x = 0 := by
  simp [torusL1Norm, funext_iff]

/-- Triangle inequality for `Combinatorics.Grid.torusL1Norm`. -/
lemma torusL1Norm_add_le {d : ℕ} {D : Fin d → ℕ} (x y : (i : Fin d) → ZMod (D i)) :
    torusL1Norm (x + y) ≤ torusL1Norm x + torusL1Norm y := by
  rw [torusL1Norm_def, torusL1Norm_def, torusL1Norm_def, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  exact (ZMod.natAbs_valMinAbs_add_le (x i) (y i)).trans
    (Int.natAbs_add_le (ZMod.valMinAbs (x i)) (ZMod.valMinAbs (y i)))

/-- Coordinatewise Lee magnitude bound in terms of `Combinatorics.Grid.torusL1Norm`. -/
lemma natAbs_valMinAbs_le_torusL1Norm {d : ℕ} {D : Fin d → ℕ}
    (x : (i : Fin d) → ZMod (D i)) (i : Fin d) :
    (ZMod.valMinAbs (x i)).natAbs ≤ torusL1Norm x :=
  Finset.single_le_sum (f := fun j : Fin d ↦ (ZMod.valMinAbs (x j)).natAbs)
    (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)

/-- The toroidal $\ell_1$ (Lee) distance $d_{1,\mathrm{tor}}(x, y) = \|x - y\|_{1,\mathrm{tor}}$ on
$\mathbb{Z}^d_D$. -/
def torusL1Dist {d : ℕ} {D : Fin d → ℕ} (x y : (i : Fin d) → ZMod (D i)) : ℕ :=
  torusL1Norm (x - y)

/-- Definitional unfolding of `Combinatorics.Grid.torusL1Dist`. -/
lemma torusL1Dist_def {d : ℕ} {D : Fin d → ℕ} (x y : (i : Fin d) → ZMod (D i)) :
    torusL1Dist x y = torusL1Norm (x - y) := by rfl

/-- Reflexivity of `Combinatorics.Grid.torusL1Dist`. -/
@[simp, grind =]
lemma torusL1Dist_self {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) :
    torusL1Dist x x = 0 := by
  simp [torusL1Dist]

/-- Distance from $0$ equals `Combinatorics.Grid.torusL1Norm`. -/
@[simp, grind =]
lemma torusL1Dist_zero_left {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) :
    torusL1Dist 0 x = torusL1Norm x := by
  simp [torusL1Dist]

/-- Distance to $0$ equals `Combinatorics.Grid.torusL1Norm`. -/
@[simp, grind =]
lemma torusL1Dist_zero_right {d : ℕ} {D : Fin d → ℕ} (x : (i : Fin d) → ZMod (D i)) :
    torusL1Dist x 0 = torusL1Norm x := by
  simp [torusL1Dist]

/-- Symmetry of `Combinatorics.Grid.torusL1Dist`. -/
lemma torusL1Dist_comm {d : ℕ} {D : Fin d → ℕ} (x y : (i : Fin d) → ZMod (D i)) :
    torusL1Dist x y = torusL1Dist y x := by
  rw [torusL1Dist_def, torusL1Dist_def, ← torusL1Norm_neg, neg_sub]

/-- `Combinatorics.Grid.torusL1Dist` vanishes if and only if the two points are equal. -/
lemma torusL1Dist_eq_zero_iff {d : ℕ} {D : Fin d → ℕ} {x y : (i : Fin d) → ZMod (D i)} :
    torusL1Dist x y = 0 ↔ x = y := by
  rw [torusL1Dist_def, torusL1Norm_eq_zero_iff, sub_eq_zero]

/-- Triangle inequality for `Combinatorics.Grid.torusL1Dist`. -/
lemma torusL1Dist_triangle {d : ℕ} {D : Fin d → ℕ} (x y z : (i : Fin d) → ZMod (D i)) :
    torusL1Dist x z ≤ torusL1Dist x y + torusL1Dist y z := by
  rw [torusL1Dist_def, torusL1Dist_def, torusL1Dist_def, ← sub_add_sub_cancel x y z]
  exact torusL1Norm_add_le (x - y) (y - z)

/-- Left translation invariance of `Combinatorics.Grid.torusL1Dist`. -/
@[simp, grind =]
lemma torusL1Dist_add_left {d : ℕ} {D : Fin d → ℕ} (t x y : (i : Fin d) → ZMod (D i)) :
    torusL1Dist (t + x) (t + y) = torusL1Dist x y := by
  rw [torusL1Dist_def, torusL1Dist_def, add_sub_add_left_eq_sub]

/-- Right translation invariance of `Combinatorics.Grid.torusL1Dist`. -/
@[simp, grind =]
lemma torusL1Dist_add_right {d : ℕ} {D : Fin d → ℕ} (x y t : (i : Fin d) → ZMod (D i)) :
    torusL1Dist (x + t) (y + t) = torusL1Dist x y := by
  rw [torusL1Dist_def, torusL1Dist_def, add_sub_add_right_eq_sub]

/-- Central inversion preserves `Combinatorics.Grid.torusL1Dist`. -/
@[simp, grind =]
lemma torusL1Dist_neg {d : ℕ} {D : Fin d → ℕ} (x y : (i : Fin d) → ZMod (D i)) :
    torusL1Dist (-x) (-y) = torusL1Dist x y := by
  rw [torusL1Dist_def, neg_sub_neg, ← torusL1Dist_def, torusL1Dist_comm]

private lemma natAbs_valMinAbs_intCast_eq_of_two_mul_le {n : ℕ} {z : ℤ}
    (hz : n = 0 ∨ 2 * z.natAbs ≤ n) :
    (ZMod.valMinAbs (z : ZMod n)).natAbs = z.natAbs := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ZMod.valMinAbs_def_zero]; rfl
  · have : NeZero n := ⟨hn⟩
    have hle : z.natAbs ≤ n / 2 := by
      rcases hz with h0 | h2
      · exact (hn h0).elim
      · omega
    by_cases hpos : 0 ≤ z
    · have hval : ZMod.valMinAbs (z : ZMod n) = z :=
        (ZMod.valMinAbs_spec (z : ZMod n) z).2 ⟨rfl, by constructor <;> omega⟩
      rw [hval]
    · have hval : ZMod.valMinAbs ((-z : ℤ) : ZMod n) = -z :=
        (ZMod.valMinAbs_spec ((-z : ℤ) : ZMod n) (-z)).2 ⟨rfl, by constructor <;> omega⟩
      have hneg : (ZMod.valMinAbs (z : ZMod n)).natAbs = (-z).natAbs := by
        rw [← hval, Int.cast_neg, ZMod.natAbs_valMinAbs_neg]
      rw [hneg, Int.natAbs_neg]

private lemma natAbs_valMinAbs_intCast_le (n : ℕ) (z : ℤ) :
    (ZMod.valMinAbs (z : ZMod n)).natAbs ≤ z.natAbs := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [ZMod.valMinAbs_def_zero]
    exact le_rfl
  · have : NeZero n := ⟨hn⟩
    by_cases hz : z.natAbs ≤ n / 2
    · exact le_of_eq (natAbs_valMinAbs_intCast_eq_of_two_mul_le (Or.inr (by omega)))
    · exact (ZMod.natAbs_valMinAbs_le (z : ZMod n)).trans (Nat.le_of_not_ge hz)

/-- Canonical additive quotient homomorphism $\mathbb{Z}^d \to+ \mathbb{Z}^d_D$ reducing each
coordinate modulo $D_i$. -/
def torusProj {d : ℕ} (D : Fin d → ℕ) : (Fin d → ℤ) →+ ((i : Fin d) → ZMod (D i)) where
  toFun x i := (x i : ZMod (D i))
  map_zero' := by ext i; simp
  map_add' x y := by ext i; simp

/-- Definitional unfolding of `Combinatorics.Grid.torusProj`. -/
lemma torusProj_def {d : ℕ} (D : Fin d → ℕ) (x : Fin d → ℤ) :
    torusProj D x = fun i ↦ (x i : ZMod (D i)) := by rfl

/-- Coordinate evaluation of `Combinatorics.Grid.torusProj`. -/
@[simp, grind =]
lemma torusProj_apply {d : ℕ} (D : Fin d → ℕ) (x : Fin d → ℤ) (i : Fin d) :
    torusProj D x i = (x i : ZMod (D i)) := by rfl

/-- The quotient projection `Combinatorics.Grid.torusProj` does not increase the $\ell_1$ norm. -/
lemma torusL1Norm_torusProj_le {d : ℕ} (D : Fin d → ℕ) (x : Fin d → ℤ) :
    torusL1Norm (torusProj D x) ≤ intL1Norm x := by
  rw [torusL1Norm_def, intL1Norm_def]
  exact Finset.sum_le_sum fun i _ ↦ natAbs_valMinAbs_intCast_le (D i) (x i)

/-- The quotient projection `Combinatorics.Grid.torusProj` is $1$-Lipschitz from $\ell_1$ on
$\mathbb{Z}^d$ to the toroidal Lee distance on $\mathbb{Z}^d_D$. -/
lemma torusL1Dist_torusProj_le {d : ℕ} (D : Fin d → ℕ) (x y : Fin d → ℤ) :
    torusL1Dist (torusProj D x) (torusProj D y) ≤ intL1Dist x y := by
  rw [torusL1Dist_def, ← map_sub, intL1Dist_def]
  exact torusL1Norm_torusProj_le D (x - y)

/-- Local norm preservation: when $D_i = 0$ or $2 |x_i| \le D_i$ in every coordinate, `torusProj D`
preserves the $\ell_1$ norm. -/
lemma torusL1Norm_torusProj_eq_of_two_mul_le {d : ℕ} {D : Fin d → ℕ} {x : Fin d → ℤ}
    (hx : ∀ i : Fin d, D i = 0 ∨ 2 * (x i).natAbs ≤ D i) :
    torusL1Norm (torusProj D x) = intL1Norm x := by
  rw [torusL1Norm_def, intL1Norm_def]
  exact Finset.sum_congr rfl fun i _ ↦ natAbs_valMinAbs_intCast_eq_of_two_mul_le (hx i)

/-- Local norm preservation: when $D_i = 0$ or $2 |x_i| < D_i$ in every coordinate, `torusProj D`
preserves the $\ell_1$ norm. -/
lemma torusL1Norm_torusProj_eq_of_two_mul_lt {d : ℕ} {D : Fin d → ℕ} {x : Fin d → ℤ}
    (hx : ∀ i : Fin d, D i = 0 ∨ 2 * (x i).natAbs < D i) :
    torusL1Norm (torusProj D x) = intL1Norm x :=
  torusL1Norm_torusProj_eq_of_two_mul_le fun i ↦ (hx i).imp_right Nat.le_of_lt

/-- Local distance isometry: when $D_i = 0$ or $2 |x_i - y_i| \le D_i$ in every coordinate,
`torusProj D` preserves the $\ell_1$ distance. -/
lemma torusL1Dist_torusProj_eq_of_two_mul_le {d : ℕ} {D : Fin d → ℕ} {x y : Fin d → ℤ}
    (hxy : ∀ i : Fin d, D i = 0 ∨ 2 * (x i - y i).natAbs ≤ D i) :
    torusL1Dist (torusProj D x) (torusProj D y) = intL1Dist x y := by
  rw [torusL1Dist_def, ← map_sub, intL1Dist_def]
  exact torusL1Norm_torusProj_eq_of_two_mul_le hxy

/-- Local distance isometry: when $D_i = 0$ or $2 |x_i - y_i| < D_i$ in every coordinate,
`torusProj D` preserves the $\ell_1$ distance. -/
lemma torusL1Dist_torusProj_eq_of_two_mul_lt {d : ℕ} {D : Fin d → ℕ} {x y : Fin d → ℤ}
    (hxy : ∀ i : Fin d, D i = 0 ∨ 2 * (x i - y i).natAbs < D i) :
    torusL1Dist (torusProj D x) (torusProj D y) = intL1Dist x y :=
  torusL1Dist_torusProj_eq_of_two_mul_le fun i ↦ (hxy i).imp_right Nat.le_of_lt

/-- Two integer lattice points with the same image under `torusProj D` cannot differ by a nonzero
integer with magnitude strictly below $D_i$ when $D_i > 0$. -/
lemma torusProj_eq_iff_natAbs_lt {d : ℕ} {D : Fin d → ℕ} {x y : Fin d → ℤ}
    (hxy : ∀ i : Fin d, D i = 0 ∨ (x i - y i).natAbs < D i) :
    torusProj D x = torusProj D y ↔ x = y := by
  constructor
  · intro h
    ext i
    have hi : ((x i - y i : ℤ) : ZMod (D i)) = 0 := by
      have h0 := congrArg (fun f ↦ f i) h
      simp only [torusProj_apply] at h0
      rw [Int.cast_sub, h0, sub_self]
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hi
    rcases hi with ⟨k, hk⟩
    rcases hxy i with h0 | hlt
    · rw [h0, Nat.cast_zero, zero_mul] at hk
      omega
    · have hk0 : k = 0 := by
        by_contra hkne
        have h1 : D i ≤ (x i - y i).natAbs := by
          have hmul : D i ≤ D i * k.natAbs :=
            Nat.le_mul_of_pos_right (D i) (Int.natAbs_pos.mpr hkne)
          have habs : (x i - y i).natAbs = D i * k.natAbs := by
            rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
          omega
        omega
      rw [hk0, mul_zero] at hk
      omega
  · rintro rfl; rfl

/-- Local injectivity of `torusProj D` on any box whose coordinate diameter is strictly less than
$D_i$ in every positive dimension. -/
lemma torusProj_injOn_of_natAbs_lt {d : ℕ} (D : Fin d → ℕ) (S : Set (Fin d → ℤ))
    (hS : ∀ x ∈ S, ∀ y ∈ S, ∀ i : Fin d, D i = 0 ∨ (x i - y i).natAbs < D i) :
    Set.InjOn (torusProj D) S :=
  fun x hx y hy hxy ↦ (torusProj_eq_iff_natAbs_lt (hS x hx y hy)).1 hxy

/-- Periodic covering homomorphism $\mathbb{Z}^d_D \to+ \mathbb{Z}^d_T$ induced by coordinatewise
divisibility $T_i \mid D_i$. -/
def torusDivHom {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i) :
    ((i : Fin d) → ZMod (D i)) →+ ((i : Fin d) → ZMod (T i)) where
  toFun x i := ZMod.castHom (hTD i) (ZMod (T i)) (x i)
  map_zero' := by ext i; exact map_zero (ZMod.castHom (hTD i) (ZMod (T i)))
  map_add' x y := by ext i; exact map_add (ZMod.castHom (hTD i) (ZMod (T i))) (x i) (y i)

/-- Definitional unfolding of `Combinatorics.Grid.torusDivHom`. -/
lemma torusDivHom_def {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i)
    (x : (i : Fin d) → ZMod (D i)) :
    torusDivHom hTD x = fun i ↦ ZMod.castHom (hTD i) (ZMod (T i)) (x i) := by rfl

/-- Coordinate evaluation of `Combinatorics.Grid.torusDivHom`. -/
@[simp, grind =]
lemma torusDivHom_apply {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i)
    (x : (i : Fin d) → ZMod (D i)) (i : Fin d) :
    torusDivHom hTD x i = ZMod.castHom (hTD i) (ZMod (T i)) (x i) := by rfl

private lemma natAbs_valMinAbs_castHom_le {m n : ℕ} (hmn : m ∣ n) (x : ZMod n) :
    (ZMod.valMinAbs (ZMod.castHom hmn (ZMod m) x)).natAbs ≤ (ZMod.valMinAbs x).natAbs := by
  have hx : x = ((ZMod.valMinAbs x : ℤ) : ZMod n) := (ZMod.coe_valMinAbs x).symm
  conv_lhs => rw [hx, map_intCast]
  exact natAbs_valMinAbs_intCast_le m (ZMod.valMinAbs x)

/-- The periodic covering map `Combinatorics.Grid.torusDivHom` does not increase the toroidal
$\ell_1$ norm. -/
lemma torusL1Norm_torusDivHom_le {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i)
    (x : (i : Fin d) → ZMod (D i)) :
    torusL1Norm (torusDivHom hTD x) ≤ torusL1Norm x := by
  rw [torusL1Norm_def, torusL1Norm_def]
  exact Finset.sum_le_sum fun i _ ↦ natAbs_valMinAbs_castHom_le (hTD i) (x i)

/-- The periodic covering map `Combinatorics.Grid.torusDivHom` is $1$-Lipschitz for
`torusL1Dist`. -/
lemma torusL1Dist_torusDivHom_le {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i)
    (x y : (i : Fin d) → ZMod (D i)) :
    torusL1Dist (torusDivHom hTD x) (torusDivHom hTD y) ≤ torusL1Dist x y := by
  rw [torusL1Dist_def, ← map_sub, torusL1Dist_def]
  exact torusL1Norm_torusDivHom_le hTD (x - y)

private lemma eq_of_castHom_eq_of_eq {m n : ℕ} (hmn : m ∣ n) (hm : m = n) {a b : ZMod n}
    (hab : ZMod.castHom hmn (ZMod m) a = ZMod.castHom hmn (ZMod m) b) : a = b := by
  subst hm
  simpa using hab

/-- Distinct points $x \ne y$ in $\mathbb{Z}^d_D$ remain distinct under `torusDivHom hTD` whenever
in every coordinate $i$ either $T_i = D_i$ or $|\mathrm{valMinAbs}(x_i - y_i)| < T_i$. -/
lemma torusDivHom_ne_of_natAbs_lt {d : ℕ} {T D : Fin d → ℕ} (hTD : ∀ i : Fin d, T i ∣ D i)
    {x y : (i : Fin d) → ZMod (D i)} (hxy : x ≠ y)
    (hlt : ∀ i : Fin d, T i = D i ∨ (ZMod.valMinAbs (x i - y i)).natAbs < T i) :
    torusDivHom hTD x ≠ torusDivHom hTD y := by
  intro heq
  apply hxy
  ext i
  have hi : ZMod.castHom (hTD i) (ZMod (T i)) (x i) =
      ZMod.castHom (hTD i) (ZMod (T i)) (y i) := congrArg (fun f ↦ f i) heq
  rcases hlt i with hEq | hSmall
  · exact eq_of_castHom_eq_of_eq (hTD i) hEq hi
  · have hz : ((ZMod.valMinAbs (x i - y i) : ℤ) : ZMod (T i)) = 0 := by
      have hsub : ZMod.castHom (hTD i) (ZMod (T i)) (x i - y i) = 0 := by
        rw [map_sub, hi, sub_self]
      have hcoe : ((ZMod.valMinAbs (x i - y i) : ℤ) : ZMod (D i)) = x i - y i :=
        ZMod.coe_valMinAbs (x i - y i)
      rw [← hcoe, map_intCast] at hsub
      exact hsub
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz
    rcases hz with ⟨k, hk⟩
    have hk0 : k = 0 := by
      by_contra hkne
      have h1 : T i ≤ (ZMod.valMinAbs (x i - y i)).natAbs := by
        have hmul : T i ≤ T i * k.natAbs :=
          Nat.le_mul_of_pos_right (T i) (Int.natAbs_pos.mpr hkne)
        have habs : (ZMod.valMinAbs (x i - y i)).natAbs = T i * k.natAbs := by
          rw [hk, Int.natAbs_mul, Int.natAbs_natCast]
        omega
      omega
    rw [hk0, mul_zero, ZMod.valMinAbs_eq_zero, sub_eq_zero] at hk
    exact hk

end Combinatorics.Grid

end ToroidalLeeMetric

section ToroidalGraphAndGreedyColoring

namespace SimpleGraph

open Combinatorics.Grid

/-- Nearest-neighbor toroidal lattice graph on $\mathbb{Z}^d_D$, connecting vertices at toroidal
Lee distance $1$. -/
def torusLatticeGraph {d : ℕ} (D : Fin d → ℕ) :
    SimpleGraph ((i : Fin d) → ZMod (D i)) where
  Adj x y := torusL1Dist x y = 1
  symm := ⟨fun _ _ h ↦ by rwa [torusL1Dist_comm]⟩
  loopless := ⟨fun x h ↦ by simp at h⟩

/-- Adjacency characterization in `SimpleGraph.torusLatticeGraph`. -/
@[simp, grind =]
lemma torusLatticeGraph_adj {d : ℕ} (D : Fin d → ℕ) (x y : (i : Fin d) → ZMod (D i)) :
    (torusLatticeGraph D).Adj x y ↔ torusL1Dist x y = 1 := by rfl

/-- Canonical quotient graph homomorphism from `intLatticeGraph d` to `torusLatticeGraph D`
whenever every nonzero dimension exceeds $2$. -/
def torusProjHom {d : ℕ} (D : Fin d → ℕ) (hD : ∀ i : Fin d, D i = 0 ∨ 2 < D i) :
    intLatticeGraph d →g torusLatticeGraph D where
  toFun := torusProj D
  map_rel' := by
    intro x y hadj
    rw [intLatticeGraph_adj] at hadj
    have hdist : intL1Dist x y = 1 := by
      have hcast := natCast_intL1Dist x y
      omega
    rw [torusLatticeGraph_adj, torusL1Dist_torusProj_eq_of_two_mul_lt, hdist]
    intro i
    have hle : (x i - y i).natAbs ≤ 1 := by
      have hsingle : (x i - y i).natAbs ≤ intL1Dist x y :=
        Finset.single_le_sum (f := fun j : Fin d ↦ (x j - y j).natAbs)
          (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      omega
    rcases hD i with h0 | h2
    · exact Or.inl h0
    · exact Or.inr (by omega)

private def greedyAvailFinset {V : Type*} (nbrs : V → Finset V)
    (c : V → Option ℕ) (v : V) : Finset ℕ :=
  (Finset.range ((nbrs v).card + 1)).filter
    (· ∉ (nbrs v).biUnion fun u ↦ (c u).toFinset)

private lemma greedyAvailFinset_nonempty {V : Type*} (nbrs : V → Finset V)
    (c : V → Option ℕ) (v : V) : (greedyAvailFinset nbrs c v).Nonempty := by
  by_contra hemp
  rw [greedyAvailFinset, Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hemp
  set used : Finset ℕ := (nbrs v).biUnion fun u ↦ (c u).toFinset
  have hsub : Finset.range ((nbrs v).card + 1) ⊆ used := fun x hx ↦ by
    by_contra hnu; exact hemp hx hnu
  have hcard1 : (nbrs v).card + 1 ≤ used.card := by
    simpa using Finset.card_le_card hsub
  have hcard2 : used.card ≤ (nbrs v).card := by
    refine (Finset.card_biUnion_le).trans ?_
    have h1 : ∀ u ∈ nbrs v, (c u).toFinset.card ≤ 1 := fun u _ ↦ by
      rcases c u with _ | a <;> simp
    exact (Finset.sum_le_sum h1).trans (by simp)
  omega

private def greedyColorStep {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (c : V → Option ℕ) (v : V) : V → Option ℕ :=
  Function.update c v
    (some ((greedyAvailFinset nbrs c v).min' (greedyAvailFinset_nonempty nbrs c v)))

private def greedyColorFold {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (c₀ : V → Option ℕ) (order : List V) : V → Option ℕ :=
  order.foldl (greedyColorStep nbrs) c₀

private lemma greedyColorStep_self_lt {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (c : V → Option ℕ) (v : V) :
    ∃ m < (nbrs v).card + 1, greedyColorStep nbrs c v v = some m := by
  refine ⟨(greedyAvailFinset nbrs c v).min' (greedyAvailFinset_nonempty nbrs c v), ?_, ?_⟩
  · exact Finset.mem_range.1
      (Finset.mem_filter.1 ((greedyAvailFinset nbrs c v).min'_mem _)).1
  · simp [greedyColorStep]

private lemma greedyColorStep_ne_nbr {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (c : V → Option ℕ) {u v : V} (huv : u ∈ nbrs v) (hne : u ≠ v) :
    greedyColorStep nbrs c v v ≠ greedyColorStep nbrs c v u := by
  rw [greedyColorStep, Function.update_self, Function.update_of_ne hne]
  intro heq
  have hnot := (Finset.mem_filter.1
    ((greedyAvailFinset nbrs c v).min'_mem (greedyAvailFinset_nonempty nbrs c v))).2
  apply hnot
  refine Finset.mem_biUnion.2 ⟨u, huv, ?_⟩
  rw [← heq]
  simp

private lemma greedyColorFold_lt {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (c₀ : V → Option ℕ) (order : List V)
    (hc₀ : ∀ w : V, ∀ m : ℕ, c₀ w = some m → m < (nbrs w).card + 1) :
    (∀ w : V, ∀ m : ℕ, greedyColorFold nbrs c₀ order w = some m → m < (nbrs w).card + 1) ∧
    (∀ v ∈ order, ∃ m < (nbrs v).card + 1, greedyColorFold nbrs c₀ order v = some m) := by
  induction order generalizing c₀ with
  | nil =>
    exact ⟨hc₀, fun v hv ↦ by simp at hv⟩
  | cons hd tl ih =>
    rw [greedyColorFold, List.foldl_cons]
    have hc₁ : ∀ w : V, ∀ m : ℕ, greedyColorStep nbrs c₀ hd w = some m → m < (nbrs w).card + 1 := by
      intro w m hwm
      by_cases hw : w = hd
      · subst hw
        obtain ⟨m', hm'lt, hm'eq⟩ := greedyColorStep_self_lt nbrs c₀ w
        rw [hm'eq, Option.some.injEq] at hwm
        rwa [← hwm]
      · have hupd : greedyColorStep nbrs c₀ hd w = c₀ w := Function.update_of_ne hw _ _
        rw [hupd] at hwm
        exact hc₀ w m hwm
    obtain ⟨ih_bound, ih_mem⟩ := ih (greedyColorStep nbrs c₀ hd) hc₁
    refine ⟨ih_bound, fun v hv ↦ ?_⟩
    rw [List.mem_cons] at hv
    rcases hv with rfl | hvtail
    · by_cases hvt : v ∈ tl
      · exact ih_mem v hvt
      · have hconst : ∀ (l : List V) (c : V → Option ℕ), v ∉ l →
            greedyColorFold nbrs c l v = c v := by
          intro l c hvl
          induction l generalizing c with
          | nil => rfl
          | cons hd' tl' ihtl =>
            rw [greedyColorFold, List.foldl_cons]
            have hne : v ≠ hd' := fun h ↦ hvl (h ▸ List.mem_cons_self)
            rw [← greedyColorFold, ihtl _ (fun h ↦ hvl (List.mem_cons_of_mem hd' h))]
            exact Function.update_of_ne hne _ _
        rw [← greedyColorFold, hconst tl (greedyColorStep nbrs c₀ v) hvt]
        exact greedyColorStep_self_lt nbrs c₀ v
    · exact ih_mem v hvtail

private lemma greedyColorFold_proper {V : Type*} [DecidableEq V]
    (nbrs : V → Finset V) (hsymm : ∀ u v : V, u ∈ nbrs v → v ∈ nbrs u)
    (c₀ : V → Option ℕ) (order : List V)
    (hinv : ∀ x y : V, x ≠ y → x ∈ nbrs y → x ∉ order → y ∉ order → c₀ x ≠ c₀ y) :
    ∀ x y : V, x ≠ y → x ∈ nbrs y →
      greedyColorFold nbrs c₀ order x ≠ greedyColorFold nbrs c₀ order y := by
  induction order generalizing c₀ with
  | nil =>
    intro x y hne hxy
    exact hinv x y hne hxy (by simp) (by simp)
  | cons hd tl ih =>
    rw [greedyColorFold, List.foldl_cons]
    refine ih (greedyColorStep nbrs c₀ hd) fun x y hne hxy hx hy ↦ ?_
    by_cases hxh : x = hd
    · subst hxh
      exact greedyColorStep_ne_nbr nbrs c₀ (hsymm x y hxy) hne.symm
    · by_cases hyh : y = hd
      · subst hyh
        exact (greedyColorStep_ne_nbr nbrs c₀ hxy hxh).symm
      · have hupd1 : greedyColorStep nbrs c₀ hd x = c₀ x := Function.update_of_ne hxh _ _
        have hupd2 : greedyColorStep nbrs c₀ hd y = c₀ y := Function.update_of_ne hyh _ _
        rw [hupd1, hupd2]
        exact hinv x y hne hxy
          (fun h ↦ ((List.mem_cons.1 h).resolve_left hxh |> hx))
          (fun h ↦ ((List.mem_cons.1 h).resolve_left hyh |> hy))

/-- Computable greedy vertex coloring of a graph `G` using symmetric neighbor finsets `nbrs` along
an arbitrary complete visiting order `order`. -/
def greedyColoringOfNbrs {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) (nbrs : V → Finset V)
    (hnbr : ∀ u v : V, G.Adj u v → u ∈ nbrs v ∧ v ∈ nbrs u)
    (hsymm : ∀ u v : V, u ∈ nbrs v → v ∈ nbrs u)
    (order : List V) (horder : ∀ v : V, v ∈ order)
    (k : ℕ) (hk : ∀ v : V, (nbrs v).card ≤ k) :
    G.Coloring (Fin (k + 1)) :=
  let c : V → Option ℕ := greedyColorFold nbrs (fun _ ↦ none) order
  have hc : ∀ v : V, ∃ m < k + 1, c v = some m := fun v ↦ by
    obtain ⟨m, hmlt, hmeq⟩ :=
      (greedyColorFold_lt nbrs (fun _ ↦ none) order (fun _ _ h ↦ by simp at h)).2 v (horder v)
    exact ⟨m, Nat.lt_of_lt_of_le hmlt (Nat.add_le_add_right (hk v) 1), hmeq⟩
  Coloring.mk
    (fun v ↦ ⟨(c v).getD 0, by obtain ⟨m, hm, hmeq⟩ := hc v; simpa [hmeq] using hm⟩)
    (fun {u v} hadj ↦ by
      have hne : u ≠ v := G.ne_of_adj hadj
      have hproper : c u ≠ c v :=
        greedyColorFold_proper nbrs hsymm (fun _ ↦ none) order
          (fun x _ _ _ hx _ ↦ absurd (horder x) hx) u v hne (hnbr u v hadj).1
      intro hfin
      obtain ⟨mu, _, hmu⟩ := hc u
      obtain ⟨mv, _, hmv⟩ := hc v
      have hval : ((c u).getD 0) = ((c v).getD 0) := Fin.ext_iff.1 hfin
      rw [hmu, hmv] at hval
      simp only [Option.getD_some] at hval
      exact hproper (by rw [hmu, hmv, hval]))

/-- Computable greedy vertex coloring of a finite simple graph `G` along an arbitrary complete
visiting list `order`. -/
def greedyOrderColoring {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (order : List V) (horder : ∀ v : V, v ∈ order)
    (k : ℕ) (hk : ∀ v : V, (G.neighborFinset v).card ≤ k) :
    G.Coloring (Fin (k + 1)) :=
  greedyColoringOfNbrs G (fun v ↦ G.neighborFinset v)
    (fun u v hadj ↦ ⟨(G.mem_neighborFinset v u).2 hadj.symm, (G.mem_neighborFinset u v).2 hadj⟩)
    (fun u v huv ↦ (G.mem_neighborFinset u v).2 ((G.mem_neighborFinset v u).1 huv).symm)
    order horder k hk

/-- Every finite simple graph whose vertex degrees are bounded above by `k` is `(k + 1)`-colorable
via greedy coloring. -/
theorem colorable_of_forall_card_neighborFinset_le {V : Type*} [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (hk : ∀ v : V, (G.neighborFinset v).card ≤ k) :
    G.Colorable (k + 1) := by
  classical
  exact ⟨greedyOrderColoring G Finset.univ.toList
    (fun v ↦ Finset.mem_toList.2 (Finset.mem_univ v)) k hk⟩

end SimpleGraph

end ToroidalGraphAndGreedyColoring
