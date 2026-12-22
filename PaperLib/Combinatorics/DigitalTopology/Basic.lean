module

public import PaperLib.Combinatorics.Grid.BoundaryConnectivity
public import PaperLib.Combinatorics.VertexSpan.Basic
public import Mathlib.Combinatorics.SimpleGraph.Hasse

/-!
# Digital Topology Foundations: $c_u$-Adjacencies, Digital Continuity, Paths, and Retractions

Reusable foundations for digital topology on integer lattices $\mathbb{Z}^n$
(`Fin n → ℤ`) and arbitrary simple graphs `SimpleGraph V`:
1. Integer-lattice $c_u$-adjacency relations and graphs (`Combinatorics.Grid.cuAdj`,
   `Combinatorics.Grid.cuAdjGraph`), their $\ell_\infty$-distance characterization, monotonicity,
   identifications with `SimpleGraph.intLatticeGraph` ($u = 1$) and
   `Combinatorics.Grid.intStarGraph` ($n \le u$), 1D intervals `Combinatorics.Grid.intInterval`
   isomorphic to `SimpleGraph.pathGraph`, and `SimpleGraph.DigitalImage` (`cuDigitalImage`,
   `intIntervalDigitalImage`).
2. Digital continuity `SimpleGraph.IsDigitalContinuous`, Rosenfeld's `AdjOrEq` theorem, bundled
   `SimpleGraph.DigitalMap`, digital isomorphisms `SimpleGraph.IsDigitalIso` (`≃g`), finite
   `SimpleGraph.DigitalPath` (reversal, concatenation, associativity, walk correspondence), digital
   retractions/retracts (`SimpleGraph.IsDigitalRetraction`, `SimpleGraph.IsDigitalRetract`), and
   concrete positive and negative witnesses.

## Main declarations

- `Combinatorics.Grid`: `cuAdj`, `cuAdj_def`, `cuAdj_iff`, `cuAdj_symm`, `cuAdj_irrefl`,
  `cuAdj_iff_intLInfDist_eq_one_and_card_le`, `cuAdjGraph`, `cuAdjGraph_def`, `cuAdjGraph_adj`,
  `instDecidableRelCuAdjGraphAdj`, `cuAdjGraph_mono`, `cuAdjGraph_one_eq_intLatticeGraph`,
  `cuAdjGraph_eq_intStarGraph_of_le`, `intInterval`, `intInterval_def`, `mem_intInterval`,
  `intInterval_nonempty_iff`, `intInterval_finite`, `intIntervalIsoPathGraph`.
- `SimpleGraph` images & continuity: `DigitalImage`, `DigitalImage.ext`, `cuDigitalImage`,
  `intIntervalDigitalImage`, `intIntervalDigitalImage_connected`, `IsDigitalContinuous`,
  `isDigitalContinuous_def`, `isDigitalContinuous_iff_adjOrEq`,
  `isDigitalContinuous_iff_adjOrEq_of_adjOrEq`, `IsDigitalContinuous.adjOrEq`,
  `isDigitalContinuous_id`, `IsDigitalContinuous.comp`, `isDigitalContinuous_const`,
  `IsDigitalContinuous.preconnected_image`, `IsDigitalContinuous.connected_image`, `DigitalMap`,
  `DigitalMap.map_adjOrEq`, `DigitalMap.map_adjOrEq_of_adjOrEq`, `DigitalMap.isDigitalContinuous`,
  `DigitalMap.id`, `DigitalMap.comp`, `DigitalMap.const`, `Hom.toDigitalMap`,
  `DigitalMap.restrict`, `DigitalMap.subtypeVal`, `Iso.toDigitalMap`.
- `SimpleGraph` isomorphisms, paths & retractions: `IsDigitalIso`, `isDigitalIso_def`,
  `isDigitalIso_iff`, `isDigitalIso_iff_exists_iso`, `isDigitalIso_iff_bijective_and_adj_iff`,
  `Iso.isDigitalIso`, `DigitalPath`, `DigitalPath.toDigitalMap`, `DigitalPath.refl`,
  `DigitalPath.tail`, `DigitalPath.reverse`, `DigitalPath.concat`, `DigitalPath.concat_apply_le`,
  `DigitalPath.concat_apply_ge`, `DigitalPath.concat_assoc`, `Walk.toDigitalPath`,
  `DigitalPath.toWalk`, `reachable_iff_exists_digitalPath`,
  `preconnected_induce_iff_exists_digitalPath`, `IsDigitalRetraction`, `IsDigitalRetract`,
  `IsDigitalRetraction.isDigitalRetract`, `IsDigitalRetraction.idempotent`,
  `isDigitalRetract_iff_exists_endo`.
- Witnesses: `cuAdjGraph_two_one_vs_two_witness`, `isDigitalContinuous_pathGraph_proj_witness`,
  `not_isDigitalContinuous_jump_witness`, `intInterval_digitalImage_witness`.

## References

* Laurence Boxer, *Hyperspaces and Function Graphs in Digital Topology*, arXiv:2108.13310 (2021)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### 1. Integer-Lattice $c_u$-Adjacencies and Intervals -/

namespace Combinatorics.Grid

section CuAdjacency

/-- The $c_u$-adjacency relation on $\mathbb{Z}^n$ (`Fin n → ℤ`): two distinct lattice points $x$
and $y$ are $c_u$-adjacent if at most $u$ coordinates differ by $\pm 1$ and all remaining
coordinates are equal. -/
def cuAdj (n u : ℕ) (x y : Fin n → ℤ) : Prop :=
  x ≠ y ∧ (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
    ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j

/-- Definitional unfolding of `Combinatorics.Grid.cuAdj`. -/
lemma cuAdj_def (n u : ℕ) (x y : Fin n → ℤ) : cuAdj n u x y =
    (x ≠ y ∧ (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
      ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j) := rfl

/-- Characterization of `Combinatorics.Grid.cuAdj`. -/
@[simp, grind =] lemma cuAdj_iff {n u : ℕ} {x y : Fin n → ℤ} : cuAdj n u x y ↔
    x ≠ y ∧ (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1).card ≤ u ∧
      ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j := Iff.rfl

/-- Symmetry of `Combinatorics.Grid.cuAdj`. -/
lemma cuAdj_symm {n u : ℕ} {x y : Fin n → ℤ} (h : cuAdj n u x y) : cuAdj n u y x := by
  refine ⟨h.1.symm, ?_, fun j hj ↦ ?_⟩
  · have hfilt : (Finset.univ.filter fun i : Fin n ↦ |y i - x i| = 1) =
        Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, abs_sub_comm]
    rw [hfilt]; exact h.2.1
  · rw [abs_sub_comm] at hj; exact (h.2.2 j hj).symm

/-- Irreflexivity of `Combinatorics.Grid.cuAdj`. -/
lemma cuAdj_irrefl (n u : ℕ) (x : Fin n → ℤ) : ¬ cuAdj n u x x := fun h ↦ h.1 rfl

/-- Equivalence between `Combinatorics.Grid.cuAdj` and having unit $\ell_\infty$-distance with at
most $u$ differing coordinates. -/
theorem cuAdj_iff_intLInfDist_eq_one_and_card_le {n u : ℕ} {x y : Fin n → ℤ} :
    cuAdj n u x y ↔
      intLInfDist x y = 1 ∧ (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i).card ≤ u := by
  constructor
  · rintro ⟨hne, hcard, hall⟩
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ x i ≠ y i) =
        Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1 := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun hi ↦ by_contra fun h1 ↦ hi (hall i h1), fun h1 hi ↦ by simp [hi] at h1⟩
    have hle : intLInfDist x y ≤ 1 := intLInfDist_le_iff.mpr fun i ↦ by
      by_cases h1 : |x i - y i| = 1
      · rw [← Int.natCast_natAbs] at h1; omega
      · simp [hall i h1]
    have hne0 : intLInfDist x y ≠ 0 := fun h0 ↦ hne (intLInfDist_eq_zero_iff.mp h0)
    exact ⟨by omega, hfilt ▸ hcard⟩
  · rintro ⟨hdist, hcard⟩
    have hne : x ≠ y := fun hEq ↦ by subst hEq; simp at hdist
    have hcoord : ∀ j : Fin n, |x j - y j| ≤ 1 := fun j ↦ by
      have hj := intLInfDist_le_iff.mp hdist.le j; rw [← Int.natCast_natAbs]; omega
    have hall : ∀ j : Fin n, |x j - y j| ≠ 1 → x j = y j := fun j hj ↦ by
      have := hcoord j; have h0 : |x j - y j| = 0 := by have := abs_nonneg (x j - y j); omega
      exact sub_eq_zero.mp (abs_eq_zero.mp h0)
    have hfilt : (Finset.univ.filter fun i : Fin n ↦ |x i - y i| = 1) =
        Finset.univ.filter fun i : Fin n ↦ x i ≠ y i := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun h1 hi ↦ by simp [hi] at h1, fun hi ↦ by_contra fun h1 ↦ hi (hall i h1)⟩
    exact ⟨hne, hfilt ▸ hcard, hall⟩

/-- The $c_u$-adjacency simple graph on $\mathbb{Z}^n$ (`Fin n → ℤ`). -/
def cuAdjGraph (n u : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj := cuAdj n u; symm.symm _ _ h := cuAdj_symm h; loopless.irrefl x h := cuAdj_irrefl n u x h

/-- Definitional unfolding of `Combinatorics.Grid.cuAdjGraph`. -/
lemma cuAdjGraph_def (n u : ℕ) : cuAdjGraph n u =
    { Adj := cuAdj n u, symm.symm := fun _ _ h ↦ cuAdj_symm h,
      loopless.irrefl := fun x h ↦ cuAdj_irrefl n u x h } := rfl

/-- Adjacency in `Combinatorics.Grid.cuAdjGraph` is `Combinatorics.Grid.cuAdj`. -/
@[simp, grind =] lemma cuAdjGraph_adj {n u : ℕ} {x y : Fin n → ℤ} :
    (cuAdjGraph n u).Adj x y ↔ cuAdj n u x y := Iff.rfl

/-- Decidable adjacency relation on `Combinatorics.Grid.cuAdjGraph`. -/
instance instDecidableRelCuAdjGraphAdj (n u : ℕ) : DecidableRel (cuAdjGraph n u).Adj :=
  fun _ _ ↦ decidable_of_iff' _ cuAdj_iff

/-- Monotonicity of `Combinatorics.Grid.cuAdjGraph` in the coordinate-change threshold $u$. -/
theorem cuAdjGraph_mono {n u v : ℕ} (huv : u ≤ v) : cuAdjGraph n u ≤ cuAdjGraph n v :=
  fun _ _ h ↦ ⟨h.1, h.2.1.trans huv, h.2.2⟩

/-- For every dimension $n$, `cuAdjGraph n 1` coincides with `SimpleGraph.intLatticeGraph n`. -/
theorem cuAdjGraph_one_eq_intLatticeGraph (n : ℕ) :
    cuAdjGraph n 1 = SimpleGraph.intLatticeGraph n := by
  ext x y
  rw [cuAdjGraph_adj, cuAdj_iff, SimpleGraph.intLatticeGraph_adj_iff_exists_unique_coord]
  constructor
  · rintro ⟨hne, hcard, hall⟩
    have hne' : ∃ i : Fin n, x i ≠ y i := by
      by_contra h; apply hne; funext i; by_contra hi; exact h ⟨i, hi⟩
    obtain ⟨i, hi⟩ := hne'
    have hi1 : |x i - y i| = 1 := by_contra fun h1 ↦ hi (hall i h1)
    refine ⟨i, fun j hj ↦ hall j fun hj1 ↦ hj ?_, hi1⟩
    exact Finset.card_le_one.mp hcard j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj1⟩)
      i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi1⟩)
  · rintro ⟨i, heq, hi1⟩
    have hxi : x i ≠ y i := fun h ↦ by simp [h] at hi1
    have hsub : (Finset.univ.filter fun j : Fin n ↦ |x j - y j| = 1) ⊆ {i} := by
      intro j hj; rw [Finset.mem_singleton]; by_contra hji
      have hmem := (Finset.mem_filter.mp hj).2; simp [heq j hji] at hmem
    exact ⟨fun h ↦ hxi (congrFun h i), (Finset.card_le_card hsub).trans (by simp),
      fun j hj1 ↦ heq j fun hji ↦ hj1 (hji ▸ hi1)⟩

/-- Whenever $0 < n \le u$, `cuAdjGraph n u` coincides with `Combinatorics.Grid.intStarGraph n`. -/
theorem cuAdjGraph_eq_intStarGraph_of_le {n u : ℕ} (hn : 0 < n) (hnu : n ≤ u) :
    cuAdjGraph n u = intStarGraph n := by
  ext x y; rw [cuAdjGraph_adj, intStarGraph_adj_iff]
  constructor
  · exact fun h ↦ (cuAdj_iff_intLInfDist_eq_one_and_card_le.mp h).1
  · intro h
    obtain ⟨i, hi⟩ := exists_natAbs_eq_intLInfNorm hn (x - y); rw [← intLInfDist_def, h] at hi
    have hxi : x i ≠ y i := fun hEq ↦ by simp [hEq] at hi
    have hle : ∀ j : Fin n, |x j - y j| ≤ 1 := fun j ↦ by
      have hj := intLInfDist_le_iff.mp h.le j; rw [← Int.natCast_natAbs]; omega
    refine ⟨fun hEq ↦ hxi (congrFun hEq i), (Finset.card_filter_le _ _).trans (by simp [hnu]),
      fun j hj ↦ ?_⟩
    have := hle j; have h0 : |x j - y j| = 0 := by have := abs_nonneg (x j - y j); omega
    exact sub_eq_zero.mp (abs_eq_zero.mp h0)

end CuAdjacency

section IntInterval

/-- The 1D integer interval $[a, b]_{\mathbb{Z}} \subseteq \mathbb{Z}^1$ (`Fin 1 → ℤ`). -/
def intInterval (a b : ℤ) : Set (Fin 1 → ℤ) := {x | a ≤ x 0 ∧ x 0 ≤ b}

/-- Definitional unfolding of `Combinatorics.Grid.intInterval`. -/
lemma intInterval_def (a b : ℤ) : intInterval a b = {x | a ≤ x 0 ∧ x 0 ≤ b} := rfl

/-- Membership characterization for `Combinatorics.Grid.intInterval`. -/
@[simp, grind =] lemma mem_intInterval {a b : ℤ} {x : Fin 1 → ℤ} :
    x ∈ intInterval a b ↔ a ≤ x 0 ∧ x 0 ≤ b := Iff.rfl

/-- `Combinatorics.Grid.intInterval a b` is nonempty if and only if $a \le b$. -/
theorem intInterval_nonempty_iff {a b : ℤ} : (intInterval a b).Nonempty ↔ a ≤ b :=
  ⟨fun ⟨_, ha, hb⟩ ↦ ha.trans hb, fun hab ↦ ⟨fun _ ↦ a, le_rfl, hab⟩⟩

/-- Every 1D integer interval `Combinatorics.Grid.intInterval a b` is finite. -/
theorem intInterval_finite (a b : ℤ) : (intInterval a b).Finite := by
  have hsub : intInterval a b = ((Finset.Icc a b).image fun k : ℤ ↦ (fun _ : Fin 1 ↦ k) :
      Set (Fin 1 → ℤ)) := by
    ext x
    simp only [mem_intInterval, Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_Icc]
    exact ⟨fun ⟨ha, hb⟩ ↦ ⟨x 0, ⟨ha, hb⟩, funext fun j ↦ by rw [Fin.eq_zero j]⟩,
      fun ⟨_, ⟨ha, hb⟩, hk⟩ ↦ hk ▸ ⟨ha, hb⟩⟩
  rw [hsub]; exact Finset.finite_toSet _

/-- Canonical graph isomorphism between the $c_1$-induced subgraph on `[a, b]` and
`SimpleGraph.pathGraph (b - a + 1).toNat` (both empty when `b < a`). -/
def intIntervalIsoPathGraph (a b : ℤ) :
    ((cuAdjGraph 1 1).induce (intInterval a b)) ≃g SimpleGraph.pathGraph (b - a + 1).toNat where
  toEquiv :=
    { toFun := fun x ↦ ⟨(x.val 0 - a).toNat, by obtain ⟨ha, hb⟩ := x.property; omega⟩
      invFun := fun i ↦ ⟨fun _ ↦ a + (i.val : ℤ), mem_intInterval.mpr ⟨by omega, by
        have hi : (i.val : ℤ) < b - a + 1 := Int.lt_toNat.mp i.isLt; omega⟩⟩
      left_inv := fun x ↦ Subtype.ext (funext fun j ↦ by
        obtain ⟨ha, _⟩ := x.property; rw [Fin.eq_zero j]; dsimp only; omega)
      right_inv := fun i ↦ Fin.ext (by dsimp only; omega) }
  map_rel_iff' {x y} := by
    obtain ⟨hxa, _⟩ := x.property; obtain ⟨hya, _⟩ := y.property
    change (SimpleGraph.pathGraph (b - a + 1).toNat).Adj
      ⟨(x.val 0 - a).toNat, _⟩ ⟨(y.val 0 - a).toNat, _⟩ ↔ (cuAdjGraph 1 1).Adj x.val y.val
    rw [SimpleGraph.pathGraph_adj, cuAdjGraph_adj, cuAdj_iff]
    constructor
    · intro h
      have hne0 : x.val 0 ≠ y.val 0 := by dsimp only at h; omega
      have hdiff : x.val 0 - y.val 0 = -1 ∨ x.val 0 - y.val 0 = 1 := by
        rcases h with h | h <;> dsimp only at h <;> omega
      have h1 : |x.val 0 - y.val 0| = 1 := by rcases hdiff with hd | hd <;> simp [hd]
      refine ⟨fun hEq ↦ hne0 (congrFun hEq 0), (Finset.card_le_univ _).trans (by simp),
        fun j hj ↦ by rw [Fin.eq_zero j] at hj; exact absurd h1 hj⟩
    · rintro ⟨hne, _, hall⟩
      have hne0 : x.val 0 ≠ y.val 0 := fun h0 ↦ hne (funext fun j ↦ by rw [Fin.eq_zero j]; exact h0)
      have h1 : |x.val 0 - y.val 0| = 1 := by_contra fun hn1 ↦ hne0 (hall 0 hn1)
      have hcases := (abs_eq (by norm_num : (0 : ℤ) ≤ 1)).mp h1
      dsimp only; omega

/-- Forward evaluation of `Combinatorics.Grid.intIntervalIsoPathGraph`. -/
@[simp] lemma intIntervalIsoPathGraph_apply (a b : ℤ) (x : intInterval a b) :
    (intIntervalIsoPathGraph a b x).val = (x.val 0 - a).toNat := rfl

/-- Inverse evaluation of `Combinatorics.Grid.intIntervalIsoPathGraph`. -/
@[simp] lemma intIntervalIsoPathGraph_symm_apply (a b : ℤ)
    (i : Fin (b - a + 1).toNat) (j : Fin 1) :
    ((intIntervalIsoPathGraph a b).symm i).val j = a + (i.val : ℤ) := rfl

end IntInterval

end Combinatorics.Grid

/-! ### 2. Digital Images, Continuity, Maps, Isomorphisms, Paths, and Retractions -/

namespace SimpleGraph

section DigitalImage

/-- A digital image of dimension $n > 0$: a nonempty subset of $\mathbb{Z}^n$ equipped with a
simple graph adjacency relation on its points. -/
structure DigitalImage (n : ℕ) where
  /-- Positivity of the ambient grid dimension $n$. -/
  dimPos : 0 < n
  /-- Underlying nonempty subset of lattice points in $\mathbb{Z}^n$. -/
  carrier : Set (Fin n → ℤ)
  /-- Nonemptiness witness for the carrier set. -/
  nonempty : carrier.Nonempty
  /-- Adjacency relation on `carrier` forming a simple graph. -/
  adj : SimpleGraph carrier

/-- Extensionality for `SimpleGraph.DigitalImage`: two digital images with equal carriers and
equal induced adjacency relations are equal. -/
@[ext (iff := false)] theorem DigitalImage.ext {n : ℕ} {X Y : DigitalImage n}
    (hcarrier : X.carrier = Y.carrier)
    (hadj : ∀ (x y : Fin n → ℤ) (hx : x ∈ X.carrier) (hy : y ∈ X.carrier),
      X.adj.Adj ⟨x, hx⟩ ⟨y, hy⟩ ↔ Y.adj.Adj ⟨x, hcarrier ▸ hx⟩ ⟨y, hcarrier ▸ hy⟩) : X = Y := by
  cases X with | mk dx cx nx ax => cases Y with | mk dy cy ny ay =>
    dsimp only at hcarrier hadj; subst hcarrier
    have hgraph : ax = ay := by ext ⟨x, hx⟩ ⟨y, hy⟩; exact hadj x y hx hy
    subst hgraph; rfl

/-- Canonical `Nonempty` instance on the carrier subtype of a `SimpleGraph.DigitalImage`. -/
instance instNonemptyDigitalImageCarrier {n : ℕ} (X : DigitalImage n) : Nonempty X.carrier :=
  X.nonempty.to_subtype

/-- Construct a `SimpleGraph.DigitalImage n` on a nonempty subset $X \subseteq \mathbb{Z}^n$
using the induced $c_u$-adjacency graph `(Combinatorics.Grid.cuAdjGraph n u).induce X`. -/
def cuDigitalImage (n u : ℕ) (hn : 0 < n) (X : Set (Fin n → ℤ)) (hX : X.Nonempty) :
    DigitalImage n :=
  ⟨hn, X, hX, (Combinatorics.Grid.cuAdjGraph n u).induce X⟩

/-- Definitional unfolding of `SimpleGraph.cuDigitalImage`. -/
lemma cuDigitalImage_def (n u : ℕ) (hn : 0 < n) (X : Set (Fin n → ℤ)) (hX : X.Nonempty) :
    cuDigitalImage n u hn X hX =
      ⟨hn, X, hX, (Combinatorics.Grid.cuAdjGraph n u).induce X⟩ := rfl

/-- The carrier of `SimpleGraph.cuDigitalImage` is the underlying set `X`. -/
@[simp, grind =] lemma cuDigitalImage_carrier (n u : ℕ) (hn : 0 < n) (X : Set (Fin n → ℤ))
    (hX : X.Nonempty) : (cuDigitalImage n u hn X hX).carrier = X := rfl

/-- The adjacency graph of `SimpleGraph.cuDigitalImage` is the induced $c_u$-graph. -/
@[simp, grind =] lemma cuDigitalImage_adj (n u : ℕ) (hn : 0 < n) (X : Set (Fin n → ℤ))
    (hX : X.Nonempty) :
    (cuDigitalImage n u hn X hX).adj = (Combinatorics.Grid.cuAdjGraph n u).induce X := rfl

/-- Canonical 1D `SimpleGraph.DigitalImage` on a nonempty integer interval
$[a, b]_{\mathbb{Z}}$ (`a ≤ b`) with $c_1$-adjacency. -/
def intIntervalDigitalImage (a b : ℤ) (hab : a ≤ b) : DigitalImage 1 :=
  cuDigitalImage 1 1 Nat.one_pos (Combinatorics.Grid.intInterval a b)
    (Combinatorics.Grid.intInterval_nonempty_iff.mpr hab)

/-- The 1D digital image `SimpleGraph.intIntervalDigitalImage` is connected whenever `a ≤ b`. -/
theorem intIntervalDigitalImage_connected (a b : ℤ) (hab : a ≤ b) :
    (intIntervalDigitalImage a b hab).adj.Connected :=
  (Combinatorics.Grid.intIntervalIsoPathGraph a b).connected_iff.mpr
    (connected_pathGraph.mpr (by omega))

end DigitalImage

section DigitalContinuity

variable {U V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}

/-- A map $f : V \to W$ between simple graphs is *digitally continuous* if it preserves
preconnectedness of every induced subgraph `G.induce A`. -/
def IsDigitalContinuous (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  ∀ A : Set V, (G.induce A).Preconnected → (H.induce (f '' A)).Preconnected

/-- Definitional unfolding of `SimpleGraph.IsDigitalContinuous`. -/
theorem isDigitalContinuous_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    G.IsDigitalContinuous H f =
      (∀ A : Set V, (G.induce A).Preconnected → (H.induce (f '' A)).Preconnected) := rfl

private lemma preconnected_induce_pair_of_adj {x y : V} (hadj : G.Adj x y) :
    (G.induce ({x, y} : Set V)).Preconnected := by
  have hadjPair : (G.induce ({x, y} : Set V)).Adj ⟨x, by simp⟩ ⟨y, by simp⟩ := hadj
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact Reachable.refl _
  · exact hadjPair.reachable
  · exact hadjPair.symm.reachable
  · exact Reachable.refl _

private lemma reachable_induce_image_of_adjOrEq {f : V → W}
    (hf : ∀ ⦃x y : V⦄, G.Adj x y → H.AdjOrEq (f x) (f y)) {A : Set V} {a b : A}
    (hreach : (G.induce A).Reachable a b) :
    (H.induce (f '' A)).Reachable ⟨f a.val, a.val, a.property, rfl⟩ ⟨f b.val, b.val, b.property,
        rfl⟩ := by
  obtain ⟨w⟩ := hreach
  induction w with
  | nil => exact Reachable.refl _
  | @cons a b _ hadj _ ih =>
    rcases adjOrEq_iff.mp (hf hadj) with hadj' | hEq
    · exact (Adj.reachable (show (H.induce (f '' A)).Adj
        ⟨f a.val, a.val, a.property, rfl⟩ ⟨f b.val, b.val, b.property, rfl⟩ from hadj')).trans ih
    · exact (Subtype.ext hEq :
        (⟨f a.val, a.val, a.property, rfl⟩ : f '' A) = ⟨f b.val, b.val, b.property, rfl⟩) ▸ ih

/-- **Rosenfeld's Characterization of Digital Continuity**: $f : V \to W$ is digitally continuous
from $G$ to $H$ if and only if adjacent vertices in $G$ map to adjacent or equal vertices in $H$. -/
theorem isDigitalContinuous_iff_adjOrEq {f : V → W} :
    G.IsDigitalContinuous H f ↔ ∀ ⦃x y : V⦄, G.Adj x y → H.AdjOrEq (f x) (f y) := by
  constructor
  · intro hf x y hadj
    have hpre := hf {x, y} (preconnected_induce_pair_of_adj hadj)
    by_cases hEq : f x = f y
    · exact adjOrEq_iff.mpr (Or.inr hEq)
    · obtain ⟨w⟩ := hpre ⟨f x, x, by simp, rfl⟩ ⟨f y, y, by simp, rfl⟩
      have hne : (⟨f x, x, by simp, rfl⟩ : f '' {x, y}) ≠ ⟨f y, y, by simp, rfl⟩ :=
        fun h ↦ hEq (congrArg Subtype.val h)
      obtain ⟨z, hadj', _⟩ := Walk.exists_eq_cons_of_ne hne w
      obtain ⟨z₀, hz₀, hfz⟩ := z.property
      change H.Adj (f x) z.val at hadj'
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hz₀
      rcases hz₀ with rfl | rfl
      · exact False.elim (H.ne_of_adj hadj' hfz)
      · exact adjOrEq_iff.mpr (Or.inl (by rwa [← hfz] at hadj'))
  · intro hf A hA; rintro ⟨_, u, huA, rfl⟩ ⟨_, v, hvA, rfl⟩
    exact reachable_induce_image_of_adjOrEq hf (hA ⟨u, huA⟩ ⟨v, hvA⟩)

/-- A map $f : V \to W$ is digitally continuous from $G$ to $H$ if and only if it preserves the
reflexive adjacency relation `AdjOrEq`. -/
theorem isDigitalContinuous_iff_adjOrEq_of_adjOrEq {f : V → W} :
    G.IsDigitalContinuous H f ↔ ∀ ⦃x y : V⦄, G.AdjOrEq x y → H.AdjOrEq (f x) (f y) := by
  rw [isDigitalContinuous_iff_adjOrEq]
  refine ⟨fun hf x y hxy ↦ ?_, fun hf x y hadj ↦ hf (adjOrEq_iff.mpr (Or.inl hadj))⟩
  rcases adjOrEq_iff.mp hxy with hadj | rfl
  · exact hf hadj
  · exact adjOrEq_refl H (f x)

/-- Digitally continuous maps send adjacent vertices to adjacent or equal vertices. -/
theorem IsDigitalContinuous.adjOrEq {f : V → W} (hf : G.IsDigitalContinuous H f) {x y : V}
    (hadj : G.Adj x y) : H.AdjOrEq (f x) (f y) :=
  isDigitalContinuous_iff_adjOrEq.mp hf hadj

/-- The identity map on any simple graph is digitally continuous. -/
theorem isDigitalContinuous_id (G : SimpleGraph V) : G.IsDigitalContinuous G id :=
  fun _ hA ↦ by rw [Set.image_id]; exact hA

/-- Composition of digitally continuous maps is digitally continuous. -/
theorem IsDigitalContinuous.comp {g : W → U} {f : V → W} (hg : H.IsDigitalContinuous K g)
    (hf : G.IsDigitalContinuous H f) : G.IsDigitalContinuous K (g ∘ f) :=
  fun A hA ↦ by rw [Set.image_comp]; exact hg (f '' A) (hf A hA)

/-- Every constant map between simple graphs is digitally continuous. -/
theorem isDigitalContinuous_const (G : SimpleGraph V) (H : SimpleGraph W) (w : W) :
    G.IsDigitalContinuous H (fun _ ↦ w) :=
  isDigitalContinuous_iff_adjOrEq.mpr fun _ _ _ ↦ adjOrEq_refl H w

/-- A digitally continuous map sends induced-preconnected subsets to induced-preconnected
images. -/
theorem IsDigitalContinuous.preconnected_image {f : V → W} (hf : G.IsDigitalContinuous H f)
    {A : Set V} (hA : (G.induce A).Preconnected) : (H.induce (f '' A)).Preconnected :=
  hf A hA

/-- A digitally continuous map sends induced-connected subsets to induced-connected images. -/
theorem IsDigitalContinuous.connected_image {f : V → W} (hf : G.IsDigitalContinuous H f)
    {A : Set V} (hA : (G.induce A).Connected) : (H.induce (f '' A)).Connected :=
  { preconnected := hf A hA.preconnected
    nonempty := Nonempty.map (fun x : A ↦
        (⟨f x.val, x.val, x.property, rfl⟩ : f '' A)) hA.nonempty }

end DigitalContinuity

section DigitalMap

variable {U V W Z : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {K : SimpleGraph U}
  {L : SimpleGraph Z}

/-- A bundled digitally continuous map between simple graphs: a vertex map `toFun : V → W`
sending adjacent vertices in `G` to adjacent or equal vertices in `H`. -/
structure DigitalMap (G : SimpleGraph V) (H : SimpleGraph W) where
  /-- Underlying function on vertex types. -/
  toFun : V → W
  /-- Preservation of adjacency up to equality (`H.AdjOrEq`). -/
  map_adjOrEq' : ∀ {a b : V}, G.Adj a b → H.AdjOrEq (toFun a) (toFun b)

instance : DFunLike (DigitalMap G H) V (fun _ ↦ W) where
  coe f := f.toFun
  coe_injective f g h := by cases f; cases g; congr

/-- Extensionality for `SimpleGraph.DigitalMap`. -/
@[ext] theorem DigitalMap.ext {f g : DigitalMap G H} (h : ∀ x : V, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Coercion of `DigitalMap.mk` evaluates to the underlying function. -/
@[simp] theorem DigitalMap.coe_mk (f : V → W)
    (h : ∀ {a b : V}, G.Adj a b → H.AdjOrEq (f a) (f b)) : ⇑(DigitalMap.mk f @h) = f := rfl

/-- A `SimpleGraph.DigitalMap` sends adjacent vertices to adjacent or equal vertices. -/
theorem DigitalMap.map_adjOrEq (f : DigitalMap G H) {a b : V} (hab : G.Adj a b) :
    H.AdjOrEq (f a) (f b) := f.map_adjOrEq' hab

/-- A `SimpleGraph.DigitalMap` preserves reflexive adjacency `AdjOrEq`. -/
theorem DigitalMap.map_adjOrEq_of_adjOrEq (f : DigitalMap G H) {a b : V} (hab : G.AdjOrEq a b) :
    H.AdjOrEq (f a) (f b) := by
  rcases adjOrEq_iff.mp hab with h | rfl
  · exact f.map_adjOrEq h
  · exact adjOrEq_refl H (f a)

/-- The underlying function of any `SimpleGraph.DigitalMap` is digitally continuous. -/
theorem DigitalMap.isDigitalContinuous (f : DigitalMap G H) : G.IsDigitalContinuous H f :=
  isDigitalContinuous_iff_adjOrEq.mpr fun _ _ h ↦ f.map_adjOrEq h

/-- The identity `SimpleGraph.DigitalMap` on a simple graph `G`. -/
protected def DigitalMap.id (G : SimpleGraph V) : DigitalMap G G where
  toFun := id; map_adjOrEq' h := adjOrEq_iff.mpr (Or.inl h)

@[simp] theorem DigitalMap.id_apply (G : SimpleGraph V) (x : V) : DigitalMap.id G x = x := rfl

/-- Composition of `SimpleGraph.DigitalMap`s. -/
def DigitalMap.comp (g : DigitalMap H K) (f : DigitalMap G H) : DigitalMap G K :=
  ⟨fun x ↦ g (f x), fun h ↦ g.map_adjOrEq_of_adjOrEq (f.map_adjOrEq h)⟩

@[simp] theorem DigitalMap.comp_apply (g : DigitalMap H K) (f : DigitalMap G H) (x : V) :
    (g.comp f) x = g (f x) := rfl

/-- Constant `SimpleGraph.DigitalMap` sending every vertex of `G` to `w : W`. -/
def DigitalMap.const (G : SimpleGraph V) (H : SimpleGraph W) (w : W) : DigitalMap G H :=
  ⟨fun _ ↦ w, fun _ ↦ adjOrEq_refl H w⟩

@[simp] theorem DigitalMap.const_apply (G : SimpleGraph V) (H : SimpleGraph W) (w : W) (x : V) :
    DigitalMap.const G H w x = w := rfl

@[simp] theorem DigitalMap.id_comp (f : DigitalMap G H) : (DigitalMap.id H).comp f = f := rfl

@[simp] theorem DigitalMap.comp_id (f : DigitalMap G H) : f.comp (DigitalMap.id G) = f := rfl

@[simp] theorem DigitalMap.comp_assoc (h : DigitalMap K L) (g : DigitalMap H K)
    (f : DigitalMap G H) : (h.comp g).comp f = h.comp (g.comp f) := rfl

/-- Every simple graph homomorphism induces a `SimpleGraph.DigitalMap`. -/
def Hom.toDigitalMap (f : G →g H) : DigitalMap G H :=
  ⟨f, fun h ↦ adjOrEq_iff.mpr (Or.inl (f.map_adj h))⟩

@[simp] theorem Hom.toDigitalMap_apply (f : G →g H) (x : V) : f.toDigitalMap x = f x := rfl

/-- Restrict a `SimpleGraph.DigitalMap` to induced subgraphs along `Set.MapsTo`. -/
def DigitalMap.restrict (f : DigitalMap G H) {s : Set V} {t : Set W} (hst : Set.MapsTo f s t) :
    DigitalMap (G.induce s) (H.induce t) where
  toFun := hst.restrict f s t
  map_adjOrEq' h := by
    rcases adjOrEq_iff.mp (f.map_adjOrEq h) with hadj | hEq
    · exact adjOrEq_iff.mpr (Or.inl hadj)
    · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))

@[simp] theorem DigitalMap.restrict_apply (f : DigitalMap G H) {s : Set V} {t : Set W}
    (hst : Set.MapsTo f s t) (x : s) : f.restrict hst x = ⟨f x.val, hst x.property⟩ := rfl

/-- The inclusion `Subtype.val : S → V` as a `SimpleGraph.DigitalMap` from `G.induce S` to `G`. -/
def DigitalMap.subtypeVal (G : SimpleGraph V) (S : Set V) : DigitalMap (G.induce S) G :=
  ⟨Subtype.val, fun h ↦ adjOrEq_iff.mpr (Or.inl h)⟩

@[simp] theorem DigitalMap.subtypeVal_apply (G : SimpleGraph V) (S : Set V) (x : S) :
    DigitalMap.subtypeVal G S x = x.val := rfl

/-- Every simple graph isomorphism induces a `SimpleGraph.DigitalMap`. -/
def Iso.toDigitalMap (e : G ≃g H) : DigitalMap G H := e.toHom.toDigitalMap

@[simp] theorem Iso.toDigitalMap_apply (e : G ≃g H) (x : V) : e.toDigitalMap x = e x := rfl

end DigitalMap

section DigitalIso

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A map $f : V \to W$ is a *digital isomorphism* between $G$ and $H$ if it is a digitally
continuous bijection whose two-sided inverse is also digitally continuous. -/
def IsDigitalIso (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) : Prop :=
  Function.Bijective f ∧ G.IsDigitalContinuous H f ∧
    ∀ g : W → V, Function.LeftInverse g f → Function.RightInverse g f → H.IsDigitalContinuous G g

/-- Definitional unfolding of `SimpleGraph.IsDigitalIso`. -/
theorem isDigitalIso_def (G : SimpleGraph V) (H : SimpleGraph W) (f : V → W) :
    G.IsDigitalIso H f =
      (Function.Bijective f ∧ G.IsDigitalContinuous H f ∧
        ∀ g : W → V, Function.LeftInverse g f → Function.RightInverse g f →
          H.IsDigitalContinuous G g) := rfl

/-- Logical characterization of `SimpleGraph.IsDigitalIso`. -/
@[grind =] theorem isDigitalIso_iff {f : V → W} :
    G.IsDigitalIso H f ↔
      Function.Bijective f ∧ G.IsDigitalContinuous H f ∧
        ∀ g : W → V, Function.LeftInverse g f → Function.RightInverse g f →
          H.IsDigitalContinuous G g := Iff.rfl

/-- A function $f : V \to W$ is a digital isomorphism from $G$ to $H$ if and only if it is the
underlying function of a graph isomorphism `G ≃g H`. -/
theorem isDigitalIso_iff_exists_iso {f : V → W} :
    G.IsDigitalIso H f ↔ ∃ e : G ≃g H, (e : V → W) = f := by
  constructor
  · rintro ⟨hf_bij, hf_cont, hg_cont⟩
    let eqv : V ≃ W := Equiv.ofBijective f hf_bij
    have hg : H.IsDigitalContinuous G eqv.symm := hg_cont eqv.symm eqv.left_inv eqv.right_inv
    refine ⟨⟨eqv, ?_⟩, rfl⟩
    intro x y
    constructor
    · intro hadj
      rcases adjOrEq_iff.mp (hg.adjOrEq hadj) with hadj' | hEq
      · simpa only [eqv, Equiv.symm_apply_apply] using hadj'
      · exact False.elim (H.ne_of_adj hadj (eqv.symm.injective hEq))
    · intro hadj
      rcases adjOrEq_iff.mp (hf_cont.adjOrEq hadj) with hadj' | hEq
      · exact hadj'
      · exact False.elim (G.ne_of_adj hadj (hf_bij.injective hEq))
  · rintro ⟨e, rfl⟩
    refine ⟨e.bijective, isDigitalContinuous_iff_adjOrEq.mpr fun x y h ↦
      adjOrEq_iff.mpr (Or.inl (e.map_rel_iff.mpr h)), fun g _ hR ↦ ?_⟩
    refine isDigitalContinuous_iff_adjOrEq.mpr fun x y hadj ↦ ?_
    have hadj' : H.Adj (e (g x)) (e (g y)) := by rwa [hR x, hR y]
    exact adjOrEq_iff.mpr (Or.inl (e.map_rel_iff.mp hadj'))

/-- A function $f : V \to W$ is a digital isomorphism from $G$ to $H$ if and only if it is a
bijection preserving and reflecting graph adjacency. -/
theorem isDigitalIso_iff_bijective_and_adj_iff {f : V → W} :
    G.IsDigitalIso H f ↔
      Function.Bijective f ∧ ∀ x y : V, H.Adj (f x) (f y) ↔ G.Adj x y := by
  rw [isDigitalIso_iff_exists_iso]
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.bijective, fun x y ↦ e.map_rel_iff⟩
  · rintro ⟨hbij, hadj⟩
    exact ⟨⟨Equiv.ofBijective f hbij, fun {x y} ↦ hadj x y⟩, rfl⟩

/-- Every graph isomorphism `e : G ≃g H` is a digital isomorphism. -/
theorem Iso.isDigitalIso (e : G ≃g H) : G.IsDigitalIso H e :=
  isDigitalIso_iff_exists_iso.mpr ⟨e, rfl⟩

end DigitalIso

section DigitalPath

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A digital path of step length $m \in \mathbb{N}$ in $G$ from $a$ to $b$: a function
`Fin (m + 1) → V` mapping consecutive indices to `G.AdjOrEq`-related vertices, starting at $a$
and ending at $b$. -/
structure DigitalPath (G : SimpleGraph V) (m : ℕ) (a b : V) where
  /-- Underlying sequence of vertices indexed by `Fin (m + 1)`. -/
  toFun : Fin (m + 1) → V
  /-- Adjacency in `pathGraph (m + 1)` maps to `G.AdjOrEq`. -/
  map_adjOrEq' : ∀ {i j : Fin (m + 1)}, (pathGraph (m + 1)).Adj i j → G.AdjOrEq (toFun i) (toFun j)
  /-- Initial vertex equals `a`. -/
  map_zero' : toFun 0 = a
  /-- Terminal vertex equals `b`. -/
  map_last' : toFun (Fin.last m) = b

instance {m : ℕ} {a b : V} : DFunLike (DigitalPath G m a b) (Fin (m + 1)) (fun _ ↦ V) where
  coe p := p.toFun; coe_injective p q h := by cases p; cases q; congr

/-- Extensionality for `SimpleGraph.DigitalPath`. -/
@[ext] theorem DigitalPath.ext {m : ℕ} {a b : V} {p q : DigitalPath G m a b}
    (h : ∀ i, p i = q i) : p = q := DFunLike.ext p q h

/-- Coercion of `DigitalPath.mk` evaluates to the underlying function. -/
@[simp] theorem DigitalPath.coe_mk {m : ℕ} {a b : V} (f : Fin (m + 1) → V)
    (hadj : ∀ {i j : Fin (m + 1)}, (pathGraph (m + 1)).Adj i j → G.AdjOrEq (f i) (f j))
    (h0 : f 0 = a) (hlast : f (Fin.last m) = b) : ⇑(DigitalPath.mk f @hadj h0 hlast) = f := rfl

/-- View a `SimpleGraph.DigitalPath` as a `SimpleGraph.DigitalMap` from `pathGraph (m + 1)`. -/
def DigitalPath.toDigitalMap {m : ℕ} {a b : V} (p : DigitalPath G m a b) :
    DigitalMap (pathGraph (m + 1)) G := ⟨p, p.map_adjOrEq'⟩

@[simp] theorem DigitalPath.toDigitalMap_apply {m : ℕ} {a b : V} (p : DigitalPath G m a b)
    (i : Fin (m + 1)) : p.toDigitalMap i = p i := rfl

/-- Adjacent indices in `pathGraph (m + 1)` map to `G.AdjOrEq` vertices along a `DigitalPath`. -/
theorem DigitalPath.map_adjOrEq {m : ℕ} {a b : V} (p : DigitalPath G m a b)
    {i j : Fin (m + 1)} (hij : (pathGraph (m + 1)).Adj i j) : G.AdjOrEq (p i) (p j) :=
  p.map_adjOrEq' hij

@[simp] theorem DigitalPath.apply_zero {m : ℕ} {a b : V} (p : DigitalPath G m a b) : p 0 = a :=
  p.map_zero'

@[simp] theorem DigitalPath.apply_last {m : ℕ} {a b : V} (p : DigitalPath G m a b) :
    p (Fin.last m) = b := p.map_last'

/-- Endpoints of a length-`0` `SimpleGraph.DigitalPath` are equal. -/
theorem DigitalPath.eq_of_length_zero {a b : V} (p : DigitalPath G 0 a b) : a = b :=
  p.apply_zero.symm.trans (by simpa only [Fin.last_zero] using p.apply_last)

/-- The length-`0` constant digital path at a vertex `a : V`. -/
def DigitalPath.refl (G : SimpleGraph V) (a : V) : DigitalPath G 0 a a :=
  ⟨fun _ ↦ a, fun _ ↦ adjOrEq_refl G a, rfl, rfl⟩

@[simp] theorem DigitalPath.refl_apply (G : SimpleGraph V) (a : V) (i : Fin 1) :
    DigitalPath.refl G a i = a := rfl

/-- Drop the first step of a positive-length `SimpleGraph.DigitalPath`. -/
def DigitalPath.tail {m : ℕ} {a b : V} (p : DigitalPath G (m + 1) a b) :
    DigitalPath G m (p 1) b where
  toFun i := p i.succ
  map_adjOrEq' {i j} hij := by
    apply p.map_adjOrEq; rw [pathGraph_adj] at hij ⊢; simp only [Fin.val_succ]; omega
  map_zero' := congrArg p (Fin.ext (by simp))
  map_last' := by simpa only [Fin.succ_last] using p.apply_last

@[simp] theorem DigitalPath.tail_apply {m : ℕ} {a b : V} (p : DigitalPath G (m + 1) a b)
    (i : Fin (m + 1)) : p.tail i = p i.succ := rfl

/-- Reversal of a `SimpleGraph.DigitalPath` from `a` to `b`, yielding a path from `b` to `a`. -/
def DigitalPath.reverse {m : ℕ} {a b : V} (p : DigitalPath G m a b) : DigitalPath G m b a where
  toFun i := p i.rev
  map_adjOrEq' {i j} hij := by
    apply p.map_adjOrEq; rw [pathGraph_adj] at hij ⊢; simp only [Fin.val_rev]; omega
  map_zero' := by simp only [Fin.rev_zero, apply_last]
  map_last' := by simp only [Fin.rev_last, apply_zero]

@[simp] theorem DigitalPath.reverse_apply {m : ℕ} {a b : V} (p : DigitalPath G m a b)
    (i : Fin (m + 1)) : p.reverse i = p i.rev := rfl

@[simp] theorem DigitalPath.reverse_reverse {m : ℕ} {a b : V} (p : DigitalPath G m a b) :
    p.reverse.reverse = p :=
  DigitalPath.ext fun i ↦ by simp only [reverse_apply, Fin.rev_rev]

private lemma concat_ite_ge {m n : ℕ} {a b c : V} (p : DigitalPath G m a b)
    (q : DigitalPath G n b c) {i : Fin (m + n + 1)} (hi : m ≤ i.val) :
    (if h : i.val ≤ m then p ⟨i.val, Nat.lt_succ_of_le h⟩ else q ⟨i.val - m, by omega⟩) =
      q ⟨i.val - m, by omega⟩ := by
  by_cases him : i.val ≤ m
  · simp only [him, ↓reduceDIte]
    have hp : (⟨i.val, Nat.lt_succ_of_le him⟩ : Fin (m + 1)) = Fin.last m :=
        Fin.ext (by simp; omega)
    have hq : (⟨i.val - m, by omega⟩ : Fin (n + 1)) = 0 := Fin.ext (by simp; omega)
    rw [hp, hq, p.apply_last, q.apply_zero]
  · simp only [him, ↓reduceDIte]

/-- Concatenation of `p : DigitalPath G m a b` and `q : DigitalPath G n b c`, yielding a digital
path of step length `m + n` from `a` to `c`. -/
def DigitalPath.concat {m n : ℕ} {a b c : V} (p : DigitalPath G m a b)
    (q : DigitalPath G n b c) : DigitalPath G (m + n) a c where
  toFun i := if hi : i.val ≤ m then p ⟨i.val, Nat.lt_succ_of_le hi⟩ else q ⟨i.val - m, by omega⟩
  map_adjOrEq' {i j} hij := by
    have hadj_step : ∀ {u v : Fin (m + n + 1)}, u.val + 1 = v.val →
        G.AdjOrEq
          (if hu : u.val ≤ m then p ⟨u.val, Nat.lt_succ_of_le hu⟩ else q ⟨u.val - m, by omega⟩)
          (if hv : v.val ≤
              m then p ⟨v.val, Nat.lt_succ_of_le hv⟩ else q ⟨v.val - m, by omega⟩) := by
      intro u v huv
      by_cases hvm : v.val ≤ m
      · have hum : u.val ≤ m := by omega
        simp only [hum, hvm, ↓reduceDIte]
        exact p.map_adjOrEq (pathGraph_adj.mpr (Or.inl huv))
      · rw [concat_ite_ge p q (by omega), concat_ite_ge p q (by omega)]
        exact q.map_adjOrEq (pathGraph_adj.mpr (Or.inl (by dsimp only; omega)))
    rcases pathGraph_adj.mp hij with h1 | h2
    · exact hadj_step h1
    · exact adjOrEq_symm (hadj_step h2)
  map_zero' := by simp
  map_last' := by
    rw [concat_ite_ge p q (by simp)]
    have hlast : (⟨(Fin.last (m + n)).val - m, by simp⟩ : Fin (n + 1)) = Fin.last n :=
      Fin.ext (by simp)
    rw [hlast, q.apply_last]

/-- On indices `i ≤ m`, concatenation `(p.concat q) i` agrees with `p`. -/
theorem DigitalPath.concat_apply_le {m n : ℕ} {a b c : V} (p : DigitalPath G m a b)
    (q : DigitalPath G n b c) {i : Fin (m + n + 1)} (hi : i.val ≤ m) :
    (p.concat q) i = p ⟨i.val, Nat.lt_succ_of_le hi⟩ := by
  simp only [DigitalPath.concat, coe_mk, hi, ↓reduceDIte]

/-- On indices `m ≤ i`, concatenation `(p.concat q) i` agrees with shifted `q`. -/
theorem DigitalPath.concat_apply_ge {m n : ℕ} {a b c : V} (p : DigitalPath G m a b)
    (q : DigitalPath G n b c) {i : Fin (m + n + 1)} (hi : m ≤ i.val) :
    (p.concat q) i = q ⟨i.val - m, by omega⟩ := concat_ite_ge p q hi

/-- Associativity of `SimpleGraph.DigitalPath.concat` over `Fin.cast (add_assoc m n k)`. -/
theorem DigitalPath.concat_assoc {m n k : ℕ} {a b c d : V} (p : DigitalPath G m a b)
    (q : DigitalPath G n b c) (r : DigitalPath G k c d) (i : Fin (m + n + k + 1)) :
    ((p.concat q).concat r) i =
      (p.concat (q.concat r)) (i.cast (congrArg (· + 1) (add_assoc m n k))) := by
  by_cases him : i.val ≤ m
  · have himn : i.val ≤ m + n := by omega
    rw [DigitalPath.concat_apply_le _ r himn, DigitalPath.concat_apply_le p q him,
      DigitalPath.concat_apply_le p _ (by simpa using him)]; rfl
  · by_cases himn : i.val ≤ m + n
    · have hmi : m ≤ i.val := by omega
      rw [DigitalPath.concat_apply_le _ r himn, DigitalPath.concat_apply_ge p q hmi,
        DigitalPath.concat_apply_ge p _ (by simpa using hmi),
        DigitalPath.concat_apply_le q r (by simp only [Fin.val_cast]; omega)]; rfl
    · have hmni : m + n ≤ i.val := by omega
      have hmi : m ≤ i.val := by omega
      rw [DigitalPath.concat_apply_ge _ r hmni,
        DigitalPath.concat_apply_ge p _ (by simpa using hmi),
        DigitalPath.concat_apply_ge q r (by simp only [Fin.val_cast]; omega)]
      congr 1; ext; simp only [Fin.val_cast]; omega

/-- Push a `SimpleGraph.DigitalPath` forward along a `SimpleGraph.DigitalMap`. -/
def DigitalPath.map (f : DigitalMap G H) {m : ℕ} {a b : V} (p : DigitalPath G m a b) :
    DigitalPath H m (f a) (f b) where
  toFun i := f (p i)
  map_adjOrEq' hij := f.map_adjOrEq_of_adjOrEq (p.map_adjOrEq hij)
  map_zero' := by simp
  map_last' := by simp

/-- Evaluation of `SimpleGraph.DigitalPath.map`. -/
@[simp] theorem DigitalPath.map_apply (f : DigitalMap G H) {m : ℕ} {a b : V}
    (p : DigitalPath G m a b) (i : Fin (m + 1)) : p.map f i = f (p i) := rfl

/-- Convert a graph walk `w : G.Walk a b` into a `SimpleGraph.DigitalPath` of length `w.length`. -/
def Walk.toDigitalPath {a b : V} (w : G.Walk a b) : DigitalPath G w.length a b where
  toFun i := w.getVert i.val
  map_adjOrEq' {i j} hij := by
    rcases pathGraph_adj.mp hij with h1 | h2
    · exact adjOrEq_iff.mpr (Or.inl (h1 ▸ w.adj_getVert_succ (by omega)))
    · exact adjOrEq_iff.mpr (Or.inl ((h2 ▸ w.adj_getVert_succ (by omega)).symm))
  map_zero' := Walk.getVert_zero w
  map_last' := Walk.getVert_length w

@[simp] theorem Walk.toDigitalPath_apply {a b : V} (w : G.Walk a b) (i : Fin (w.length + 1)) :
    w.toDigitalPath i = w.getVert i.val := rfl

private lemma walk_length_eq_rec {x y z : V} (h : x = y) (w : G.Walk y z) :
    (h ▸ w).length = w.length := by subst h; rfl

/-- Extract a `G.Walk a b` from any `SimpleGraph.DigitalPath G m a b` by omitting repeated
vertices. -/
noncomputable def DigitalPath.toWalk : ∀ {m : ℕ} {a b : V}, DigitalPath G m a b → G.Walk a b
  | 0, _, _, p => (DigitalPath.eq_of_length_zero p) ▸ Walk.nil
  | m + 1, a, _, p =>
      let _ := Classical.decEq V
      if h : a = p 1 then h ▸ p.tail.toWalk
      else Walk.cons (by
        have h01 : (pathGraph (m + 2)).Adj 0 1 := by rw [pathGraph_adj]; left; simp
        have hadj := p.map_adjOrEq h01; rw [p.apply_zero, adjOrEq_iff] at hadj
        exact hadj.resolve_right h) p.tail.toWalk

/-- The walk extracted from a `SimpleGraph.DigitalPath` of step length `m` has length at most
`m`. -/
theorem DigitalPath.length_toWalk_le :
    ∀ {m : ℕ} {a b : V} (p : DigitalPath G m a b), p.toWalk.length ≤ m
  | 0, a, b, p => by
      have hab : a = b := DigitalPath.eq_of_length_zero p; subst hab; simp [DigitalPath.toWalk]
  | m + 1, a, _, p => by
      dsimp only [DigitalPath.toWalk]; split_ifs with h
      · rw [walk_length_eq_rec h]; exact (DigitalPath.length_toWalk_le p.tail).trans (Nat.le_succ m)
      · exact Nat.succ_le_succ (DigitalPath.length_toWalk_le p.tail)

/-- Two vertices are reachable in `G` if and only if they are connected by a
`SimpleGraph.DigitalPath` of some finite step length. -/
theorem reachable_iff_exists_digitalPath {a b : V} :
    G.Reachable a b ↔ ∃ m : ℕ, Nonempty (DigitalPath G m a b) :=
  ⟨fun ⟨w⟩ ↦ ⟨w.length, ⟨w.toDigitalPath⟩⟩, fun ⟨_, ⟨p⟩⟩ ↦ ⟨p.toWalk⟩⟩

/-- An induced subgraph `G.induce S` is preconnected if and only if every pair of vertices in
`S` is joined by a `SimpleGraph.DigitalPath` in `G` remaining inside `S`. -/
theorem preconnected_induce_iff_exists_digitalPath {S : Set V} :
    (G.induce S).Preconnected ↔
      ∀ ⦃a : V⦄, a ∈ S → ∀ ⦃b : V⦄, b ∈ S →
        ∃ (m : ℕ) (p : DigitalPath G m a b), ∀ i : Fin (m + 1), p i ∈ S := by
  constructor
  · intro hpre a ha b hb
    obtain ⟨m, ⟨q⟩⟩ := reachable_iff_exists_digitalPath.mp (hpre ⟨a, ha⟩ ⟨b, hb⟩)
    exact ⟨m, q.map (DigitalMap.subtypeVal G S), fun i ↦ (q i).property⟩
  · rintro h ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨m, p, hpS⟩ := h ha hb
    refine reachable_iff_exists_digitalPath.mpr ⟨m, ⟨⟨fun i ↦ ⟨p i, hpS i⟩, ?_, ?_, ?_⟩⟩⟩
    · intro i j hij
      rcases adjOrEq_iff.mp (p.map_adjOrEq hij) with hadj | hEq
      · exact adjOrEq_iff.mpr (Or.inl hadj)
      · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))
    · exact Subtype.ext p.apply_zero
    · exact Subtype.ext p.apply_last

end DigitalPath

section DigitalRetraction

variable {V : Type*}

/-- A `SimpleGraph.DigitalMap` `r : DigitalMap G (G.induce Y)` is a *digital retraction* onto
`Y` if it fixes every point of `Y`. -/
def IsDigitalRetraction (G : SimpleGraph V) (Y : Set V) (r : DigitalMap G (G.induce Y)) : Prop :=
  ∀ y : Y, r y = y

/-- Definitional unfolding of `SimpleGraph.IsDigitalRetraction`. -/
theorem isDigitalRetraction_def (G : SimpleGraph V) (Y : Set V)
    (r : DigitalMap G (G.induce Y)) : G.IsDigitalRetraction Y r = ∀ y : Y, r y = y := rfl

@[simp, grind =] theorem isDigitalRetraction_iff {G : SimpleGraph V} {Y : Set V}
    {r : DigitalMap G (G.induce Y)} : G.IsDigitalRetraction Y r ↔ ∀ y : Y, r y = y := Iff.rfl

/-- A subset `Y : Set V` is a *digital retract* of `G` if there exists a digital retraction
`r : DigitalMap G (G.induce Y)`. -/
def IsDigitalRetract (G : SimpleGraph V) (Y : Set V) : Prop :=
  ∃ r : DigitalMap G (G.induce Y), G.IsDigitalRetraction Y r

/-- Definitional unfolding of `SimpleGraph.IsDigitalRetract`. -/
theorem isDigitalRetract_def (G : SimpleGraph V) (Y : Set V) :
    G.IsDigitalRetract Y = ∃ r : DigitalMap G (G.induce Y), G.IsDigitalRetraction Y r := rfl

@[grind =] theorem isDigitalRetract_iff {G : SimpleGraph V} {Y : Set V} :
    G.IsDigitalRetract Y ↔ ∃ r : DigitalMap G (G.induce Y), G.IsDigitalRetraction Y r := Iff.rfl

/-- Any digital retraction onto `Y` witnesses that `Y` is a digital retract of `G`. -/
theorem IsDigitalRetraction.isDigitalRetract {G : SimpleGraph V} {Y : Set V}
    {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r) :
    G.IsDigitalRetract Y := ⟨r, hr⟩

/-- Every digital retraction `r` is idempotent: `r (r x) = r x` for all `x : V`. -/
theorem IsDigitalRetraction.idempotent {G : SimpleGraph V} {Y : Set V}
    {r : DigitalMap G (G.induce Y)} (hr : G.IsDigitalRetraction Y r) (x : V) :
    r (r x) = r x := hr (r x)

/-- A subset `Y` is a digital retract of `G` if and only if there exists a digital endomorphism
`r' : DigitalMap G G` with range in `Y` that fixes `Y` pointwise (covering both `Y.Nonempty` and
the vacuous `V = ∅`, `Y = ∅` case). -/
theorem isDigitalRetract_iff_exists_endo {G : SimpleGraph V} {Y : Set V} :
    G.IsDigitalRetract Y ↔
      ∃ r' : DigitalMap G G, Set.range r' ⊆ Y ∧ ∀ y ∈ Y, r' y = y := by
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨(DigitalMap.subtypeVal G Y).comp r, fun _ ⟨x, hx⟩ ↦ hx ▸ (r x).property, fun y hy ↦ ?_⟩
    exact congrArg Subtype.val (hr ⟨y, hy⟩)
  · rintro ⟨r', hrange, hfix⟩
    refine ⟨⟨fun x ↦ ⟨r' x, hrange ⟨x, rfl⟩⟩, fun {a b} hab ↦ ?_⟩,
      fun y ↦ Subtype.ext (hfix y.val y.property)⟩
    rcases adjOrEq_iff.mp (r'.map_adjOrEq hab) with hadj | hEq
    · exact adjOrEq_iff.mpr (Or.inl hadj)
    · exact adjOrEq_iff.mpr (Or.inr (Subtype.ext hEq))

/-- If `V` is nonempty, every digital retract `Y` of `G` is nonempty. -/
theorem IsDigitalRetract.nonempty_of_nonempty [Nonempty V] {G : SimpleGraph V} {Y : Set V}
    (hY : G.IsDigitalRetract Y) : Y.Nonempty := by
  obtain ⟨r, _⟩ := hY; obtain ⟨v⟩ := ‹Nonempty V›; exact ⟨(r v).val, (r v).property⟩

end DigitalRetraction

section Witnesses

/-- Concrete positive/negative witness on $\mathbb{Z}^2$: $c_1$-adjacency (`intLatticeGraph 2`)
connects `(0, 0)` to `(1, 0)` but not to `(1, 1)`, whereas $c_2$-adjacency (`intStarGraph 2`)
connects `(0, 0)` to both, yielding a strict inclusion `cuAdjGraph 2 1 < cuAdjGraph 2 2`. -/
theorem cuAdjGraph_two_one_vs_two_witness :
    (Combinatorics.Grid.cuAdjGraph 2 1).Adj 0 (Combinatorics.Grid.intAxisPoint 2 0 1) ∧
      ¬ (Combinatorics.Grid.cuAdjGraph 2 1).Adj 0 (fun _ ↦ 1) ∧
      (Combinatorics.Grid.cuAdjGraph 2 2).Adj 0 (fun _ ↦ 1) ∧
      Combinatorics.Grid.cuAdjGraph 2 1 < Combinatorics.Grid.cuAdjGraph 2 2 ∧
      Combinatorics.Grid.cuAdjGraph 2 1 = intLatticeGraph 2 ∧
      Combinatorics.Grid.cuAdjGraph 2 2 = Combinatorics.Grid.intStarGraph 2 := by
  let diag : Fin 2 → ℤ := fun _ ↦ 1
  have h01 : (Combinatorics.Grid.cuAdjGraph 2 1).Adj 0
      (Combinatorics.Grid.intAxisPoint 2 0 1) := by
    rw [Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph,
      intLatticeGraph_adj_iff_intL1Dist_eq_one,
      Combinatorics.Grid.intL1Dist_zero_left, Combinatorics.Grid.intL1Norm_intAxisPoint]; rfl
  have hnot : ¬ (Combinatorics.Grid.cuAdjGraph 2 1).Adj 0 diag := by
    rw [Combinatorics.Grid.cuAdjGraph_adj, Combinatorics.Grid.cuAdj_iff]
    rintro ⟨_, hcard, _⟩
    have huniv : (Finset.univ.filter fun i : Fin 2 ↦ |(0 : Fin 2 → ℤ) i - diag i| = 1) =
        Finset.univ := by ext i; simp [diag]
    rw [huniv, Finset.card_fin] at hcard; omega
  have h02 : (Combinatorics.Grid.cuAdjGraph 2 2).Adj 0 diag := by
    rw [Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl,
      Combinatorics.Grid.intStarGraph_adj_iff, Combinatorics.Grid.intLInfDist_zero_left]
    refine le_antisymm (Combinatorics.Grid.intLInfNorm_le_iff.mpr fun _ ↦ by simp [diag]) ?_
    simpa [diag] using Combinatorics.Grid.natAbs_le_intLInfNorm diag 0
  have hlt : Combinatorics.Grid.cuAdjGraph 2 1 < Combinatorics.Grid.cuAdjGraph 2 2 :=
    lt_of_le_of_ne (Combinatorics.Grid.cuAdjGraph_mono (by decide)) fun hEq ↦ hnot (hEq ▸ h02)
  exact ⟨h01, hnot, h02, hlt, Combinatorics.Grid.cuAdjGraph_one_eq_intLatticeGraph 2,
    Combinatorics.Grid.cuAdjGraph_eq_intStarGraph_of_le (by decide) le_rfl⟩

/-- Concrete witness on `pathGraph 3 → pathGraph 2`: clamping `i ↦ min i 1` is digitally
continuous (and witnesses that `{0, 1}` is a digital retract of `pathGraph 3`) without being a
`SimpleGraph.Hom`, whereas `{0, 2}` is not a digital retract of `pathGraph 3`. -/
theorem isDigitalContinuous_pathGraph_proj_witness :
    let f : Fin 3 → Fin 2 := fun i ↦ ⟨min i.val 1, by omega⟩
    (pathGraph 3).IsDigitalContinuous (pathGraph 2) f ∧
      ¬ (∀ ⦃x y : Fin 3⦄, (pathGraph 3).Adj x y → (pathGraph 2).Adj (f x) (f y)) ∧
      (pathGraph 3).IsDigitalRetract {x : Fin 3 | x.val ≤ 1} ∧
      ¬ (pathGraph 3).IsDigitalRetract ({0, 2} : Set (Fin 3)) := by
  intro f
  have hf : (pathGraph 3).IsDigitalContinuous (pathGraph 2) f := by
    rw [isDigitalContinuous_iff_adjOrEq]; intro x y hxy
    fin_cases x <;> fin_cases y <;> simp_all [f, pathGraph_adj, adjOrEq_iff]
  have hnot_hom : ¬ (∀ ⦃x y : Fin 3⦄, (pathGraph 3).Adj x y → (pathGraph 2).Adj (f x) (f y)) := by
    intro h; have bad := h (x := (1 : Fin 3)) (y := (2 : Fin 3)) (by decide); simp [f] at bad
  have hret : (pathGraph 3).IsDigitalRetract {x : Fin 3 | x.val ≤ 1} := by
    refine ⟨⟨fun i ↦ ⟨⟨min i.val 1, by omega⟩, by simp⟩, fun {a b} hab ↦ ?_⟩, fun y ↦ ?_⟩
    · fin_cases a <;> fin_cases b <;> simp_all [pathGraph_adj, adjOrEq_iff]
    · ext; simp [Nat.min_eq_left y.property]
  have hnot_ret : ¬ (pathGraph 3).IsDigitalRetract ({0, 2} : Set (Fin 3)) := by
    rintro ⟨r, hr⟩
    have h0 : (r 0).val = 0 := congrArg Subtype.val (hr ⟨0, by simp⟩)
    have h2 : (r 2).val = 2 := congrArg Subtype.val (hr ⟨2, by simp⟩)
    have hr1 := (r 1).property; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hr1
    have h01 := adjOrEq_iff.mp (r.map_adjOrEq (a := (0 : Fin 3)) (b := (1 : Fin 3)) (by decide))
    have h12 := adjOrEq_iff.mp (r.map_adjOrEq (a := (1 : Fin 3)) (b := (2 : Fin 3)) (by decide))
    rw [comap_adj, Function.Embedding.coe_subtype, Subtype.ext_iff, h0] at h01
    rw [comap_adj, Function.Embedding.coe_subtype, Subtype.ext_iff, h2] at h12
    rcases hr1 with hr1 | hr1 <;> rw [hr1] at h01 h12 <;> simp [pathGraph_adj] at h01 h12
  exact ⟨hf, hnot_hom, hret, hnot_ret⟩

/-- Concrete negative witness: the jump map `0 ↦ 0, 1 ↦ 2` from `pathGraph 2` to `pathGraph 3`
fails digital continuity (and hence fails `IsDigitalIso`). -/
theorem not_isDigitalContinuous_jump_witness :
    let g : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 2
    ¬ (pathGraph 2).IsDigitalContinuous (pathGraph 3) g ∧
      ¬ (pathGraph 2).IsDigitalIso (pathGraph 3) g := by
  intro g
  have hnot : ¬ (pathGraph 2).IsDigitalContinuous (pathGraph 3) g := by
    intro hg
    have h01 := adjOrEq_iff.mp (hg.adjOrEq (x := (0 : Fin 2)) (y := (1 : Fin 2)) (by decide))
    simp [g, pathGraph_adj] at h01
  exact ⟨hnot, fun h ↦ hnot h.2.1⟩

/-- Concrete `DigitalImage` witnesses: the 1D interval `[-1, 2]` with $c_1$-adjacency is
connected and isomorphic to `pathGraph 4`, the reversed interval `[2, 0]` is empty, and the
2-point diagonal set `{(0, 0), (1, 1)} ⊆ ℤ²` is disconnected under $c_1$-adjacency and connected
under $c_2$-adjacency. -/
theorem intInterval_digitalImage_witness :
    let X₁ := intIntervalDigitalImage (-1) 2 (by decide)
    let S₂ : Set (Fin 2 → ℤ) := {0, fun _ ↦ 1}
    have hS₂ : S₂.Nonempty := ⟨0, Or.inl rfl⟩
    let X₂₁ := cuDigitalImage 2 1 (by decide) S₂ hS₂
    let X₂₂ := cuDigitalImage 2 2 (by decide) S₂ hS₂
    Nonempty (X₁.adj ≃g pathGraph 4) ∧ X₁.adj.Connected ∧
      Combinatorics.Grid.intInterval 2 0 = ∅ ∧
      ¬ X₂₁.adj.Preconnected ∧ X₂₂.adj.Connected := by
  intro X₁ S₂ hS₂ X₂₁ X₂₂
  have hiso : Nonempty (X₁.adj ≃g pathGraph 4) :=
    ⟨Combinatorics.Grid.intIntervalIsoPathGraph (-1) 2⟩
  have hconn₁ : X₁.adj.Connected := intIntervalDigitalImage_connected (-1) 2 (by decide)
  have hempty : Combinatorics.Grid.intInterval 2 0 = ∅ := by
    ext x; simp only [Combinatorics.Grid.mem_intInterval, Set.mem_empty_iff_false, iff_false]; omega
  have hnot₂₁ : ¬ X₂₁.adj.Preconnected := by
    intro hpre; obtain ⟨w⟩ := hpre ⟨0, Or.inl rfl⟩ ⟨fun _ ↦ 1, Or.inr rfl⟩
    have hne : (⟨0, Or.inl rfl⟩ : S₂) ≠ ⟨fun _ ↦ 1, Or.inr rfl⟩ := by
      intro h; have h0 := congrFun (congrArg Subtype.val h) 0; simp at h0
    obtain ⟨z, hadj, _⟩ := Walk.exists_eq_cons_of_ne hne w
    rcases z.property with hz | hz
    · exact X₂₁.adj.ne_of_adj hadj (Subtype.ext hz.symm)
    · rw [cuDigitalImage_adj] at hadj; change
        (Combinatorics.Grid.cuAdjGraph 2 1).Adj 0 z.val at hadj
      rw [hz] at hadj; exact cuAdjGraph_two_one_vs_two_witness.2.1 hadj
  have hconn₂₂ : X₂₂.adj.Connected := by
    let p0 : S₂ := ⟨0, Or.inl rfl⟩; let p1 : S₂ := ⟨fun _ ↦ 1, Or.inr rfl⟩
    have h02 : X₂₂.adj.Adj p0 p1 := cuAdjGraph_two_one_vs_two_witness.2.2.1
    refine ⟨fun u v ↦ ?_⟩
    rcases u.property with hu | hu <;> rcases v.property with hv | hv
    · exact (Subtype.ext (hu.trans hv.symm) : u = v) ▸ Reachable.refl _
    · exact (Subtype.ext hu : u = p0) ▸ (Subtype.ext hv : v = p1) ▸ h02.reachable
    · exact (Subtype.ext hu : u = p1) ▸ (Subtype.ext hv : v = p0) ▸ h02.symm.reachable
    · exact (Subtype.ext (hu.trans hv.symm) : u = v) ▸ Reachable.refl _
  exact ⟨hiso, hconn₁, hempty, hnot₂₁, hconn₂₂⟩

end Witnesses

end SimpleGraph
