module

public import PaperLib.Combinatorics.Grid.IntLattice
public import PaperLib.Combinatorics.VertexSpan.Basic
public import PaperLib.Probability.Independence.DependencyGraph
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Paths

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum

/-!
# Digital $k(t, n)$-Adjacency Numbers and Grid Graphs on $\mathbb{Z}^n$

This module formalizes the $n$-dimensional digital $k(t, n)$-adjacency numbers
$k(t, n) = \sum_{i=1}^t 2^i \binom{n}{i}$ and the corresponding digital grid graphs on
$\mathbb{Z}^n$ (`Fin n → ℤ`), reusing `Combinatorics.Grid.intLInfDist`,
`Combinatorics.Grid.intL1Dist`, `Combinatorics.Grid.intLInfBall`, `SimpleGraph.intLatticeGraph`,
and `SimpleGraph.intLineGraph`. It establishes coordinate adjacency characterizations, degree
regularity of degree $k(t, n)$, lattice translation/negation/permutation automorphisms, the
bipartite parity obstruction for $t = 1$, and separating witnesses between $t = 1$ and $t = 2$.

## Main declarations

- `SimpleGraph.digitalAdjacencyNum`: the adjacency number
  $k(t, n) = \sum_{i=1}^t 2^i \binom{n}{i}$, with closed form $k(n, n) = 3^n - 1$, strict
  monotonicity on $t \le n$, injectivity for $t \le n$, lower bound $2n \le k(t, n)$,
  non-coincidence $k(t, n) \ne 3n - 1$ for $n \ge 2$, and exact values for $n \in \{4, 5, 6\}$.
- `SimpleGraph.digitalGridGraph`: the digital grid graph on $\mathbb{Z}^n$ with adjacency
  $p \ne q \wedge \|p - q\|_\infty \le 1 \wedge \|p - q\|_1 \le t$, coordinate characterization,
  edge cases $t = 0$ ($\bot$) and $t = 1$ (`SimpleGraph.intLatticeGraph`), monotonicity in $t$,
  and isomorphism `SimpleGraph.digitalGridGraphOneIsoIntLineGraph` with
  `SimpleGraph.intLineGraph`.
- `SimpleGraph.digitalGridNeighbors`, `SimpleGraph.card_digitalGridNeighbors`,
  `SimpleGraph.digitalGridGraph_degree`, `SimpleGraph.isRegularOfDegree_digitalGridGraph`:
  finite neighbor sets carved from `Combinatorics.Grid.intLInfBall` and $k(t, n)$-regularity.
- `SimpleGraph.digitalGridTranslateIso`, `SimpleGraph.digitalGridNegIso`,
  `SimpleGraph.digitalGridSwapCoordIso`: translation, central inversion, and coordinate-permutation
  automorphisms of `SimpleGraph.digitalGridGraph`.
- `SimpleGraph.even_sum_iff_not_even_sum_of_adj_digitalGridGraph_one`,
  `SimpleGraph.even_length_of_closed_walk_digitalGridGraph_one`: bipartite parity obstruction for
  closed walks at $t = 1$, contrasted with an odd closed walk in `digitalGridGraph 2 2`.

## References

* Sang-Eon Han, *Digital $k$-continuity, digital $k$-isomorphism, local $k$-isomorphism, radius
  $2$-local $k$-isomorphism, and digital $k$-homotopy*, arXiv:2309.02960 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

namespace SimpleGraph

section DigitalAdjacencyNumbers

/-- The $n$-dimensional digital $k(t, n)$-adjacency number
$\sum_{i=1}^t 2^i \binom{n}{i}$ for parameter $t$ and dimension $n$. -/
def digitalAdjacencyNum (t n : ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 t, 2 ^ i * Nat.choose n i

/-- Definitional unfolding of `SimpleGraph.digitalAdjacencyNum`. -/
lemma digitalAdjacencyNum_def (t n : ℕ) :
    digitalAdjacencyNum t n = ∑ i ∈ Finset.Icc 1 t, 2 ^ i * Nat.choose n i := rfl

/-- At $t = 0$, the digital adjacency number vanishes. -/
@[simp, grind =]
lemma digitalAdjacencyNum_zero_left (n : ℕ) : digitalAdjacencyNum 0 n = 0 := by
  simp [digitalAdjacencyNum_def]

/-- At $t = 1$, the digital adjacency number equals $2n$. -/
@[simp, grind =]
lemma digitalAdjacencyNum_one_left (n : ℕ) : digitalAdjacencyNum 1 n = 2 * n := by
  simp [digitalAdjacencyNum_def]

/-- In dimension $n = 0$, the digital adjacency number vanishes for every $t$. -/
@[simp, grind =]
lemma digitalAdjacencyNum_zero_right (t : ℕ) : digitalAdjacencyNum t 0 = 0 := by
  rw [digitalAdjacencyNum_def]
  refine Finset.sum_eq_zero fun i hi ↦ ?_
  have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
  simp [Nat.choose_eq_zero_of_lt hi_pos]

/-- Step recurrence $k(t + 1, n) = k(t, n) + 2^{t + 1} \binom{n}{t + 1}$. -/
lemma digitalAdjacencyNum_succ_left (t n : ℕ) :
    digitalAdjacencyNum (t + 1) n =
      digitalAdjacencyNum t n + 2 ^ (t + 1) * Nat.choose n (t + 1) := by
  rw [digitalAdjacencyNum_def, digitalAdjacencyNum_def,
    Finset.sum_Icc_succ_top (Nat.succ_le_succ (Nat.zero_le t))]

/-- Monotonicity of `SimpleGraph.digitalAdjacencyNum` in the adjacency parameter $t$. -/
lemma digitalAdjacencyNum_mono {t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) (n : ℕ) :
    digitalAdjacencyNum t₁ n ≤ digitalAdjacencyNum t₂ n := by
  rw [digitalAdjacencyNum_def, digitalAdjacencyNum_def]
  exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right ht)

/-- Binomial identity $k(n, n) + 1 = 3^n$ for all $n \in \mathbb{N}$. -/
theorem digitalAdjacencyNum_self_add_one (n : ℕ) :
    digitalAdjacencyNum n n + 1 = 3 ^ n := by
  have hbinom : (2 + 1) ^ n = ∑ i ∈ Finset.range (n + 1), 2 ^ i * Nat.choose n i := by
    rw [add_pow]
    simp only [one_pow, mul_one, Nat.cast_id]
  have hIco : Finset.Ico 1 (n + 1) = Finset.Icc 1 n := by
    ext i
    simp [Finset.mem_Ico, Finset.mem_Icc]
  rw [show (2 + 1 : ℕ) = 3 from rfl, Finset.range_eq_Ico,
    Finset.sum_eq_sum_Ico_succ_bot (Nat.zero_lt_succ n), hIco, pow_zero,
    Nat.choose_zero_right, one_mul, ← digitalAdjacencyNum_def] at hbinom
  omega

/-- Closed form $k(n, n) = 3^n - 1$ for all $n \in \mathbb{N}$. -/
theorem digitalAdjacencyNum_self (n : ℕ) : digitalAdjacencyNum n n = 3 ^ n - 1 :=
  Nat.eq_sub_of_add_eq (digitalAdjacencyNum_self_add_one n)

/-- Upper bound $k(t, n) \le 3^n - 1$ for all $t, n \in \mathbb{N}$. -/
theorem digitalAdjacencyNum_le_three_pow_sub_one (t n : ℕ) :
    digitalAdjacencyNum t n ≤ 3 ^ n - 1 := by
  rw [← digitalAdjacencyNum_self n]
  rcases le_total t n with htn | hnt
  · exact digitalAdjacencyNum_mono htn n
  · rw [digitalAdjacencyNum_def, digitalAdjacencyNum_def]
    refine Finset.sum_le_sum_of_ne_zero fun i hi hnz ↦ ?_
    rw [Finset.mem_Icc] at hi ⊢
    refine ⟨hi.1, ?_⟩
    by_contra! hin
    simp [Nat.choose_eq_zero_of_lt hin] at hnz

/-- Strict monotonicity of $t \mapsto k(t, n)$ on $\{t \in \mathbb{N} \mid t \le n\}$. -/
theorem digitalAdjacencyNum_strictMonoOn (n : ℕ) :
    StrictMonoOn (fun t ↦ digitalAdjacencyNum t n) (Set.Iic n) := by
  intro t₁ ht₁ t₂ ht₂ hlt
  have ht₂_le : t₂ ≤ n := ht₂
  have ht₂_pos : 1 ≤ t₂ := Nat.succ_le_of_lt (Nat.lt_of_le_of_lt (Nat.zero_le t₁) hlt)
  have hmem : t₂ ∈ Finset.Icc 1 t₂ := Finset.mem_Icc.mpr ⟨ht₂_pos, le_rfl⟩
  have hsub : Finset.Icc 1 t₁ ⊆ (Finset.Icc 1 t₂).erase t₂ := by
    intro i hi
    rw [Finset.mem_Icc] at hi
    exact Finset.mem_erase.mpr ⟨by omega, Finset.mem_Icc.mpr ⟨hi.1, hi.2.trans hlt.le⟩⟩
  have hle : digitalAdjacencyNum t₁ n ≤
      ∑ i ∈ (Finset.Icc 1 t₂).erase t₂, 2 ^ i * Nat.choose n i := by
    rw [digitalAdjacencyNum_def]
    exact Finset.sum_le_sum_of_subset hsub
  have hsum : (∑ i ∈ (Finset.Icc 1 t₂).erase t₂, 2 ^ i * Nat.choose n i) +
      2 ^ t₂ * Nat.choose n t₂ = digitalAdjacencyNum t₂ n := by
    rw [digitalAdjacencyNum_def]
    exact Finset.sum_erase_add (Finset.Icc 1 t₂) (fun i ↦ 2 ^ i * Nat.choose n i) hmem
  have hterm : 0 < 2 ^ t₂ * Nat.choose n t₂ :=
    Nat.mul_pos (pow_pos (by decide) t₂) (Nat.choose_pos ht₂_le)
  calc
    digitalAdjacencyNum t₁ n ≤ ∑ i ∈ (Finset.Icc 1 t₂).erase t₂, 2 ^ i * Nat.choose n i := hle
    _ < (∑ i ∈ (Finset.Icc 1 t₂).erase t₂, 2 ^ i * Nat.choose n i) +
        2 ^ t₂ * Nat.choose n t₂ := Nat.lt_add_of_pos_right hterm
    _ = digitalAdjacencyNum t₂ n := hsum

/-- For $t_1, t_2 \le n$, equality $k(t_1, n) = k(t_2, n)$ holds if and only if $t_1 = t_2$. -/
theorem digitalAdjacencyNum_eq_iff {t₁ t₂ n : ℕ} (ht₁ : t₁ ≤ n) (ht₂ : t₂ ≤ n) :
    digitalAdjacencyNum t₁ n = digitalAdjacencyNum t₂ n ↔ t₁ = t₂ :=
  (digitalAdjacencyNum_strictMonoOn n).eq_iff_eq ht₁ ht₂

/-- For $1 \le t \le n$, the adjacency number satisfies $2n \le k(t, n)$. -/
theorem two_mul_le_digitalAdjacencyNum {t n : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    2 * n ≤ digitalAdjacencyNum t n := by
  have hle : digitalAdjacencyNum 1 n ≤ digitalAdjacencyNum t n :=
    (digitalAdjacencyNum_strictMonoOn n).monotoneOn (ht.trans htn) htn ht
  simpa using hle

/-- For $n \ge 2$ and $1 \le t \le n$, the adjacency number $k(t, n)$ never equals $3n - 1$. -/
theorem digitalAdjacencyNum_ne_three_mul_sub_one {n t : ℕ} (hn : 2 ≤ n) (ht : 1 ≤ t)
    (htn : t ≤ n) : digitalAdjacencyNum t n ≠ 3 * n - 1 := by
  rcases eq_or_lt_of_le ht with rfl | ht2
  · rw [digitalAdjacencyNum_one_left]
    omega
  · have h2t : 2 ≤ t := ht2
    have hle : digitalAdjacencyNum 2 n ≤ digitalAdjacencyNum t n :=
      (digitalAdjacencyNum_strictMonoOn n).monotoneOn (h2t.trans htn) htn h2t
    have h2val : digitalAdjacencyNum 2 n = 2 * n + 4 * Nat.choose n 2 := by
      rw [digitalAdjacencyNum_succ_left, digitalAdjacencyNum_one_left]
      norm_num
    have hchoose : 2 * Nat.choose n 2 = n * (n - 1) := by
      rw [Nat.choose_two_right, Nat.mul_div_cancel' n.even_mul_pred_self.two_dvd]
    have hsub : n * (n - 1) + n = n * n := by
      calc n * (n - 1) + n = n * (n - 1) + n * 1 := by rw [mul_one]
        _ = n * (n - 1 + 1) := by rw [← mul_add]
        _ = n * n := by rw [Nat.sub_add_cancel (by omega)]
    have hsq : 2 * n * n ≤ digitalAdjacencyNum 2 n := by
      have hmul : 4 * Nat.choose n 2 = 2 * (n * (n - 1)) := by omega
      rw [h2val, hmul]
      linarith
    have h4n : 4 * n ≤ 2 * n * n := by
      calc 4 * n = 2 * 2 * n := by ring
        _ ≤ 2 * n * n := Nat.mul_le_mul_right n (Nat.mul_le_mul_left 2 hn)
    have h3n : 3 * n - 1 < 4 * n := by omega
    linarith

/-- Explicit value $k(1, 4) = 8$. -/
theorem digitalAdjacencyNum_one_four : digitalAdjacencyNum 1 4 = 8 := by decide

/-- Explicit value $k(2, 4) = 32$. -/
theorem digitalAdjacencyNum_two_four : digitalAdjacencyNum 2 4 = 32 := by decide

/-- Explicit value $k(3, 4) = 64$. -/
theorem digitalAdjacencyNum_three_four : digitalAdjacencyNum 3 4 = 64 := by decide

/-- Explicit value $k(4, 4) = 80$. -/
theorem digitalAdjacencyNum_four_four : digitalAdjacencyNum 4 4 = 80 := by decide

/-- Explicit value $k(1, 5) = 10$. -/
theorem digitalAdjacencyNum_one_five : digitalAdjacencyNum 1 5 = 10 := by decide

/-- Explicit value $k(2, 5) = 50$. -/
theorem digitalAdjacencyNum_two_five : digitalAdjacencyNum 2 5 = 50 := by decide

/-- Explicit value $k(3, 5) = 130$. -/
theorem digitalAdjacencyNum_three_five : digitalAdjacencyNum 3 5 = 130 := by decide

/-- Explicit value $k(4, 5) = 210$. -/
theorem digitalAdjacencyNum_four_five : digitalAdjacencyNum 4 5 = 210 := by decide

/-- Explicit value $k(5, 5) = 242$. -/
theorem digitalAdjacencyNum_five_five : digitalAdjacencyNum 5 5 = 242 := by decide

/-- Explicit value $k(1, 6) = 12$. -/
theorem digitalAdjacencyNum_one_six : digitalAdjacencyNum 1 6 = 12 := by decide

/-- Explicit value $k(2, 6) = 72$. -/
theorem digitalAdjacencyNum_two_six : digitalAdjacencyNum 2 6 = 72 := by decide

/-- Explicit value $k(3, 6) = 232$. -/
theorem digitalAdjacencyNum_three_six : digitalAdjacencyNum 3 6 = 232 := by decide

/-- Explicit value $k(4, 6) = 472$. -/
theorem digitalAdjacencyNum_four_six : digitalAdjacencyNum 4 6 = 472 := by decide

/-- Explicit value $k(5, 6) = 664$. -/
theorem digitalAdjacencyNum_five_six : digitalAdjacencyNum 5 6 = 664 := by decide

/-- Explicit value $k(6, 6) = 728$. -/
theorem digitalAdjacencyNum_six_six : digitalAdjacencyNum 6 6 = 728 := by decide

end DigitalAdjacencyNumbers

section DigitalGridGraph

open Combinatorics.Grid

/-- The $n$-dimensional digital $k(t, n)$-adjacency graph on $\mathbb{Z}^n$ (`Fin n → ℤ`), in
which two distinct lattice points $p, q$ are adjacent if and only if $\|p - q\|_\infty \le 1$ and
$\|p - q\|_1 \le t$. -/
def digitalGridGraph (n t : ℕ) : SimpleGraph (Fin n → ℤ) where
  Adj p q := p ≠ q ∧ intLInfDist p q ≤ 1 ∧ intL1Dist p q ≤ t
  symm := ⟨fun _ _ ⟨hne, hinf, hl1⟩ ↦
    ⟨hne.symm, by rwa [intLInfDist_comm], by rwa [intL1Dist_comm]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Decidable adjacency relation on `SimpleGraph.digitalGridGraph`. -/
instance instDecidableRelDigitalGridGraphAdj (n t : ℕ) :
    DecidableRel (digitalGridGraph n t).Adj :=
  fun p q ↦ inferInstanceAs (Decidable (p ≠ q ∧ intLInfDist p q ≤ 1 ∧ intL1Dist p q ≤ t))

/-- Definitional unfolding of `SimpleGraph.digitalGridGraph`. -/
lemma digitalGridGraph_def (n t : ℕ) :
    digitalGridGraph n t =
      { Adj := fun p q ↦ p ≠ q ∧ intLInfDist p q ≤ 1 ∧ intL1Dist p q ≤ t
        symm := ⟨fun _ _ ⟨hne, hinf, hl1⟩ ↦
          ⟨hne.symm, by rwa [intLInfDist_comm], by rwa [intL1Dist_comm]⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

/-- Adjacency characterization in `SimpleGraph.digitalGridGraph`. -/
@[simp, grind =]
lemma digitalGridGraph_adj {n t : ℕ} {p q : Fin n → ℤ} :
    (digitalGridGraph n t).Adj p q ↔ p ≠ q ∧ intLInfDist p q ≤ 1 ∧ intL1Dist p q ≤ t :=
  Iff.rfl

private lemma intL1Dist_eq_card_filter_ne_of_intLInfDist_le_one {n : ℕ} {p q : Fin n → ℤ}
    (hinf : intLInfDist p q ≤ 1) :
    intL1Dist p q = (Finset.univ.filter fun i : Fin n ↦ p i ≠ q i).card := by
  rw [intLInfDist_le_iff] at hinf
  rw [intL1Dist_def, intL1Norm_def, Finset.card_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hi := hinf i
  simp only [Pi.sub_apply] at hi ⊢
  by_cases hpi : p i = q i
  · simp [hpi]
  · have hnat : (p i - q i).natAbs = 1 := by omega
    simp [hpi, hnat]

/-- Coordinate characterization of adjacency in `SimpleGraph.digitalGridGraph`: two lattice points
$p, q \in \mathbb{Z}^n$ are adjacent if and only if they are distinct, differ in at most $t$
coordinates, and satisfy $p_i = q_i$ or $|p_i - q_i| = 1$ in every coordinate $i$. -/
theorem digitalGridGraph_adj_iff_coords {n t : ℕ} {p q : Fin n → ℤ} :
    (digitalGridGraph n t).Adj p q ↔
      p ≠ q ∧ (Finset.univ.filter fun i : Fin n ↦ p i ≠ q i).card ≤ t ∧
        ∀ i : Fin n, p i = q i ∨ |p i - q i| = 1 := by
  rw [digitalGridGraph_adj]
  constructor
  · rintro ⟨hne, hinf, hl1⟩
    have hcard : (Finset.univ.filter fun i : Fin n ↦ p i ≠ q i).card ≤ t := by
      rwa [← intL1Dist_eq_card_filter_ne_of_intLInfDist_le_one hinf]
    refine ⟨hne, hcard, fun i ↦ ?_⟩
    have hi := intLInfDist_le_iff.mp hinf i
    simp only [← Int.natCast_natAbs]
    omega
  · rintro ⟨hne, hcard, hcoord⟩
    have hinf : intLInfDist p q ≤ 1 := by
      rw [intLInfDist_le_iff]
      intro i
      rcases hcoord i with heq | habs
      · simp [heq]
      · simp only [← Int.natCast_natAbs] at habs
        omega
    have hl1 : intL1Dist p q ≤ t := by
      rwa [intL1Dist_eq_card_filter_ne_of_intLInfDist_le_one hinf]
    exact ⟨hne, hinf, hl1⟩

/-- At $t = 0$, `SimpleGraph.digitalGridGraph` is the edgeless graph $\bot$. -/
@[simp]
theorem digitalGridGraph_zero (n : ℕ) : digitalGridGraph n 0 = ⊥ := by
  ext p q
  simp only [digitalGridGraph_adj, Nat.le_zero, intL1Dist_eq_zero_iff, bot_adj]
  exact ⟨fun ⟨hne, _, heq⟩ ↦ hne heq, False.elim⟩

/-- At $t = 1$, `SimpleGraph.digitalGridGraph` coincides with `SimpleGraph.intLatticeGraph`. -/
@[simp]
theorem digitalGridGraph_one (n : ℕ) : digitalGridGraph n 1 = intLatticeGraph n := by
  ext p q
  rw [digitalGridGraph_adj, intLatticeGraph_adj_iff_intL1Dist_eq_one]
  constructor
  · rintro ⟨hne, _, hl1⟩
    have hne0 : intL1Dist p q ≠ 0 := mt intL1Dist_eq_zero_iff.mp hne
    omega
  · intro hl1
    refine ⟨?_, (intLInfDist_le_intL1Dist p q).trans hl1.le, hl1.le⟩
    intro heq
    subst heq
    simp at hl1

/-- Monotonicity of `SimpleGraph.digitalGridGraph` with respect to the parameter $t$. -/
theorem digitalGridGraph_mono {n t₁ t₂ : ℕ} (ht : t₁ ≤ t₂) :
    digitalGridGraph n t₁ ≤ digitalGridGraph n t₂ :=
  fun _ _ ⟨hne, hinf, hl1⟩ ↦ ⟨hne, hinf, hl1.trans ht⟩

/-- Graph isomorphism identifying `SimpleGraph.digitalGridGraph 1 1` on $\mathbb{Z}^1$ with
`SimpleGraph.intLineGraph` on $\mathbb{Z}$. -/
def digitalGridGraphOneIsoIntLineGraph : digitalGridGraph 1 1 ≃g intLineGraph where
  toFun p := p 0
  invFun z _ := z
  left_inv p := by ext i; rw [Fin.eq_zero i]
  right_inv _ := rfl
  map_rel_iff' {p q} := by
    simp only [Equiv.coe_fn_mk, intLineGraph_adj, digitalGridGraph_one, intLatticeGraph_adj,
      Fin.sum_univ_one]

/-- Definitional unfolding of `SimpleGraph.digitalGridGraphOneIsoIntLineGraph`. -/
lemma digitalGridGraphOneIsoIntLineGraph_def :
    (digitalGridGraphOneIsoIntLineGraph : (Fin 1 → ℤ) → ℤ) = fun p ↦ p 0 := rfl

/-- Forward action of `SimpleGraph.digitalGridGraphOneIsoIntLineGraph`: evaluation at coordinate
$0$. -/
@[simp, grind =]
lemma digitalGridGraphOneIsoIntLineGraph_apply (p : Fin 1 → ℤ) :
    digitalGridGraphOneIsoIntLineGraph p = p 0 := rfl

/-- Inverse action of `SimpleGraph.digitalGridGraphOneIsoIntLineGraph`: constant lattice point. -/
@[simp, grind =]
lemma digitalGridGraphOneIsoIntLineGraph_symm_apply (z : ℤ) :
    digitalGridGraphOneIsoIntLineGraph.symm z = fun _ ↦ z := rfl

end DigitalGridGraph

section NeighborsAndRegularity

open Combinatorics.Grid

/-- The explicit finite set of neighbors of $x \in \mathbb{Z}^n$ in
`SimpleGraph.digitalGridGraph`, carved out of `Combinatorics.Grid.intLInfBall` $x\;1$. -/
def digitalGridNeighbors (n t : ℕ) (x : Fin n → ℤ) : Finset (Fin n → ℤ) :=
  (intLInfBall x 1).filter fun y ↦ x ≠ y ∧ intL1Dist x y ≤ t

/-- Definitional unfolding of `SimpleGraph.digitalGridNeighbors`. -/
lemma digitalGridNeighbors_def (n t : ℕ) (x : Fin n → ℤ) :
    digitalGridNeighbors n t x =
      (intLInfBall x 1).filter fun y ↦ x ≠ y ∧ intL1Dist x y ≤ t := rfl

/-- Membership in `SimpleGraph.digitalGridNeighbors` coincides with adjacency in
`SimpleGraph.digitalGridGraph`. -/
@[simp, grind =]
lemma mem_digitalGridNeighbors {n t : ℕ} {x y : Fin n → ℤ} :
    y ∈ digitalGridNeighbors n t x ↔ (digitalGridGraph n t).Adj x y := by
  rw [digitalGridNeighbors_def, Finset.mem_filter, mem_intLInfBall, digitalGridGraph_adj]
  exact ⟨fun ⟨hinf, hne, hl1⟩ ↦ ⟨hne, hinf, hl1⟩, fun ⟨hne, hinf, hl1⟩ ↦ ⟨hinf, hne, hl1⟩⟩

/-- Every vertex in `SimpleGraph.digitalGridGraph` has a finite neighbor set enumerated by
`SimpleGraph.digitalGridNeighbors`. -/
instance instFintypeDigitalGridGraphNeighborSet (n t : ℕ) (x : Fin n → ℤ) :
    Fintype ((digitalGridGraph n t).neighborSet x) :=
  Fintype.ofFinset (digitalGridNeighbors n t x) fun _ ↦ mem_digitalGridNeighbors

/-- The `neighborFinset` of $x$ in `SimpleGraph.digitalGridGraph` equals
`SimpleGraph.digitalGridNeighbors`. -/
@[simp]
lemma digitalGridGraph_neighborFinset (n t : ℕ) (x : Fin n → ℤ) :
    (digitalGridGraph n t).neighborFinset x = digitalGridNeighbors n t x := by
  ext y
  simp only [mem_neighborFinset, mem_digitalGridNeighbors]

private lemma card_digitalGridNeighbors_eq_zero (n t : ℕ) (x : Fin n → ℤ) :
    (digitalGridNeighbors n t x).card = (digitalGridNeighbors n t 0).card := by
  refine Finset.card_bij (fun y _ ↦ y - x) ?_ ?_ ?_
  · intro y hy
    rw [mem_digitalGridNeighbors, digitalGridGraph_adj] at hy ⊢
    refine ⟨fun h0 ↦ hy.1 ?_, ?_, ?_⟩
    · have := sub_eq_zero.mp h0.symm
      exact this.symm
    · simpa [intLInfDist_def] using hy.2.1
    · simpa [intL1Dist_def] using hy.2.2
  · intro y₁ _ y₂ _ h
    exact sub_left_injective h
  · intro z hz
    rw [mem_digitalGridNeighbors, digitalGridGraph_adj] at hz
    refine ⟨x + z, mem_digitalGridNeighbors.mpr (digitalGridGraph_adj.mpr ?_),
      add_sub_cancel_left x z⟩
    refine ⟨fun heq ↦ hz.1 ?_, ?_, ?_⟩
    · have : x + z = x + 0 := by simpa using heq.symm
      exact (add_left_cancel this).symm
    · simpa [intLInfDist_def] using hz.2.1
    · simpa [intL1Dist_def] using hz.2.2

private lemma card_filter_support_digitalGridNeighbors_zero {n t k : ℕ} (hk : k ∈ Finset.Icc 1 t)
    (A : Finset (Fin n)) (hA : A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n))) :
    (((digitalGridNeighbors n t 0).filter
        fun y ↦ (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0).card = k).filter
        fun y ↦ (Finset.univ.filter fun i : Fin n ↦ y i ≠ 0) = A).card = 2 ^ k := by
  classical
  have hAc : A.card = k := (Finset.mem_powersetCard.mp hA).2
  have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
  have hkt : k ≤ t := (Finset.mem_Icc.mp hk).2
  let φ : (A → Bool) → (Fin n → ℤ) := fun s i ↦
    if hi : i ∈ A then (if s ⟨i, hi⟩ then 1 else -1) else 0
  have hsupp : ∀ s : A → Bool, (Finset.univ.filter fun i : Fin n ↦ φ s i ≠ 0) = A := by
    intro s
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, φ]
    by_cases hi : i ∈ A
    · simp only [hi, dite_true, ne_eq]
      cases s ⟨i, hi⟩ <;> simp
    · simp [hi]
  have hcard_eq :
      (Finset.univ : Finset (A → Bool)).card = 2 ^ k := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hAc]
  rw [← hcard_eq]
  refine (Finset.card_bij (fun s _ ↦ φ s) ?_ ?_ ?_).symm
  · intro s _
    have hs_card : (Finset.univ.filter fun i : Fin n ↦ φ s i ≠ 0).card = k := by
      rw [hsupp s, hAc]
    have hne : (0 : Fin n → ℤ) ≠ φ s := by
      intro heq
      have h0 : (Finset.univ.filter fun i : Fin n ↦ φ s i ≠ 0).card = 0 := by
        simp [← heq]
      omega
    have hcard_ne : (Finset.univ.filter fun i : Fin n ↦ (0 : Fin n → ℤ) i ≠ φ s i).card ≤ t := by
      have heq_f : (Finset.univ.filter fun i : Fin n ↦ (0 : Fin n → ℤ) i ≠ φ s i) =
          Finset.univ.filter fun i : Fin n ↦ φ s i ≠ 0 := by
        ext i; simp [ne_comm]
      rw [heq_f, hs_card]
      exact hkt
    have hadj : (digitalGridGraph n t).Adj 0 (φ s) := by
      rw [digitalGridGraph_adj_iff_coords]
      refine ⟨hne, hcard_ne, fun i ↦ ?_⟩
      simp only [Pi.zero_apply, zero_sub, abs_neg, φ]
      by_cases hi : i ∈ A
      · simp only [hi, dite_true]
        cases s ⟨i, hi⟩ <;> simp
      · simp [hi]
    simp only [Finset.mem_filter, mem_digitalGridNeighbors]
    exact ⟨⟨hadj, hs_card⟩, hsupp s⟩
  · intro s₁ _ s₂ _ hEq
    ext ⟨i, hi⟩
    have hi_eq := congr_fun hEq i
    simp only [φ, hi, dite_true] at hi_eq
    cases hs₁ : s₁ ⟨i, hi⟩ <;> cases hs₂ : s₂ ⟨i, hi⟩ <;> simp_all
  · intro y hy
    simp only [Finset.mem_filter, mem_digitalGridNeighbors] at hy
    obtain ⟨⟨hadj, _⟩, hsuppy⟩ := hy
    rw [digitalGridGraph_adj_iff_coords] at hadj
    let s : A → Bool := fun i ↦ decide (y i.val = 1)
    refine ⟨s, Finset.mem_univ s, funext fun i ↦ ?_⟩
    by_cases hi : i ∈ A
    · have hy_ne : y i ≠ 0 := by
        have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ y j ≠ 0 := hsuppy.symm ▸ hi
        exact (Finset.mem_filter.mp hmem).2
      have hcoord := hadj.2.2 i
      simp only [Pi.zero_apply, zero_sub, abs_neg] at hcoord
      have hy_cases : y i = 1 ∨ y i = -1 := by
        rcases hcoord with h0 | habs
        · exact False.elim (hy_ne h0.symm)
        · exact (abs_eq zero_le_one).mp habs
      simp only [φ, hi, dite_true, s, decide_eq_true_eq]
      rcases hy_cases with h1 | hm1
      · simp [h1]
      · simp [hm1]
    · have hy_zero : y i = 0 := by
        by_contra hne
        have hmem : i ∈ Finset.univ.filter fun j : Fin n ↦ y j ≠ 0 :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hsuppy] at hmem
        exact hi hmem
      simp [φ, hi, hy_zero]

/-- Every lattice point $x \in \mathbb{Z}^n$ has exactly `SimpleGraph.digitalAdjacencyNum` $t\;n$
neighbors in `SimpleGraph.digitalGridGraph` $n\;t$. -/
theorem card_digitalGridNeighbors (n t : ℕ) (x : Fin n → ℤ) :
    (digitalGridNeighbors n t x).card = digitalAdjacencyNum t n := by
  classical
  rw [card_digitalGridNeighbors_eq_zero, digitalAdjacencyNum_def]
  let supp : (Fin n → ℤ) → Finset (Fin n) := fun y ↦ Finset.univ.filter fun i : Fin n ↦ y i ≠ 0
  have hmaps_k : ((digitalGridNeighbors n t 0 : Finset (Fin n → ℤ)) : Set (Fin n → ℤ)).MapsTo
      (fun y ↦ (supp y).card) (Finset.Icc 1 t) := by
    intro y hy
    rw [Finset.mem_coe, mem_digitalGridNeighbors, digitalGridGraph_adj_iff_coords] at hy
    rw [Finset.mem_coe, Finset.mem_Icc]
    have hpos : 1 ≤ (supp y).card := by
      have hne : ∃ i : Fin n, y i ≠ 0 := by
        by_contra! h0
        exact hy.1 (funext fun i ↦ (h0 i).symm)
      rcases hne with ⟨i, hi⟩
      exact Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    have hle : (supp y).card ≤ t := by
      have heq_f : supp y = Finset.univ.filter fun i : Fin n ↦ (0 : Fin n → ℤ) i ≠ y i := by
        ext i; simp [supp, ne_comm]
      rw [heq_f]
      exact hy.2.1
    exact ⟨hpos, hle⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_k]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hmaps_A :
      (((digitalGridNeighbors n t 0).filter fun y ↦ (supp y).card = k :
          Finset (Fin n → ℤ)) : Set (Fin n → ℤ)).MapsTo
        supp (Finset.powersetCard k (Finset.univ : Finset (Fin n))) := by
    intro y hy
    rw [Finset.mem_coe, Finset.mem_filter] at hy
    rw [Finset.mem_coe, Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, hy.2⟩
  rw [Finset.card_eq_sum_card_fiberwise hmaps_A]
  calc
    ∑ A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)),
        (((digitalGridNeighbors n t 0).filter fun y ↦ (supp y).card = k).filter
          fun y ↦ supp y = A).card
      = ∑ _A ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), 2 ^ k :=
        Finset.sum_congr rfl fun A hA ↦ card_filter_support_digitalGridNeighbors_zero hk A hA
    _ = (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card * 2 ^ k := by simp
    _ = Nat.choose n k * 2 ^ k := by rw [Finset.card_powersetCard, Finset.card_fin]
    _ = 2 ^ k * Nat.choose n k := Nat.mul_comm _ _

/-- Every vertex in `SimpleGraph.digitalGridGraph` $n\;t$ has degree
`SimpleGraph.digitalAdjacencyNum` $t\;n$. -/
@[simp]
theorem digitalGridGraph_degree (n t : ℕ) (x : Fin n → ℤ) :
    (digitalGridGraph n t).degree x = digitalAdjacencyNum t n := by
  rw [← card_neighborFinset_eq_degree, digitalGridGraph_neighborFinset, card_digitalGridNeighbors]

/-- The $n$-dimensional digital grid graph `SimpleGraph.digitalGridGraph` $n\;t$ is regular of
degree `SimpleGraph.digitalAdjacencyNum` $t\;n$. -/
theorem isRegularOfDegree_digitalGridGraph (n t : ℕ) :
    (digitalGridGraph n t).IsRegularOfDegree (digitalAdjacencyNum t n) :=
  digitalGridGraph_degree n t

end NeighborsAndRegularity

section Automorphisms

open Combinatorics.Grid

/-- Translation by $v \in \mathbb{Z}^n$ as a graph automorphism of
`SimpleGraph.digitalGridGraph`. -/
def digitalGridTranslateIso {n : ℕ} (t : ℕ) (v : Fin n → ℤ) :
    digitalGridGraph n t ≃g digitalGridGraph n t where
  toFun x := x + v
  invFun x := x - v
  left_inv x := add_sub_cancel_right x v
  right_inv x := sub_add_cancel x v
  map_rel_iff' := by
    simp only [Equiv.coe_fn_mk, digitalGridGraph_adj, ne_eq, add_left_inj, intLInfDist_add_right,
      intL1Dist_add_right, implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.digitalGridTranslateIso`. -/
lemma digitalGridTranslateIso_def {n : ℕ} (t : ℕ) (v : Fin n → ℤ) :
    (digitalGridTranslateIso t v : (Fin n → ℤ) → Fin n → ℤ) = fun x ↦ x + v := rfl

/-- Forward action of `SimpleGraph.digitalGridTranslateIso`: translation $x \mapsto x + v$. -/
@[simp, grind =]
lemma digitalGridTranslateIso_apply {n t : ℕ} (v x : Fin n → ℤ) :
    digitalGridTranslateIso t v x = x + v := rfl

/-- Inverse action of `SimpleGraph.digitalGridTranslateIso`: subtraction $x \mapsto x - v$. -/
@[simp, grind =]
lemma digitalGridTranslateIso_symm_apply {n t : ℕ} (v x : Fin n → ℤ) :
    (digitalGridTranslateIso t v).symm x = x - v := rfl

/-- Central inversion $x \mapsto -x$ as a graph automorphism of `SimpleGraph.digitalGridGraph`. -/
def digitalGridNegIso (n t : ℕ) : digitalGridGraph n t ≃g digitalGridGraph n t where
  toEquiv := Equiv.neg (Fin n → ℤ)
  map_rel_iff' := by
    simp only [Equiv.neg_apply, digitalGridGraph_adj, ne_eq, neg_inj, intLInfDist_neg,
      intL1Dist_neg, implies_true]

/-- Definitional unfolding of the underlying map of `SimpleGraph.digitalGridNegIso`. -/
lemma digitalGridNegIso_def (n t : ℕ) :
    (digitalGridNegIso n t : (Fin n → ℤ) → Fin n → ℤ) = fun x ↦ -x := rfl

/-- Forward action of `SimpleGraph.digitalGridNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma digitalGridNegIso_apply {n t : ℕ} (x : Fin n → ℤ) :
    digitalGridNegIso n t x = -x := rfl

/-- Inverse action of `SimpleGraph.digitalGridNegIso`: central inversion $x \mapsto -x$. -/
@[simp, grind =]
lemma digitalGridNegIso_symm_apply {n t : ℕ} (x : Fin n → ℤ) :
    (digitalGridNegIso n t).symm x = -x := rfl

/-- Permuting coordinates by a bijection $\sigma : \mathrm{Fin}\,n \simeq \mathrm{Fin}\,n$ as a
graph automorphism of `SimpleGraph.digitalGridGraph`. -/
def digitalGridSwapCoordIso {n : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin n)) :
    digitalGridGraph n t ≃g digitalGridGraph n t where
  toEquiv := Equiv.piCongrLeft' (fun _ ↦ ℤ) σ
  map_rel_iff' {x y} := by
    rw [digitalGridGraph_adj, digitalGridGraph_adj]
    have hne : (Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) x ≠
        (Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) y ↔ x ≠ y :=
      (Equiv.piCongrLeft' (fun _ ↦ ℤ) σ).injective.ne_iff
    have hinf : intLInfDist ((Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) x)
        ((Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) y) ≤ 1 ↔ intLInfDist x y ≤ 1 := by
      simp only [intLInfDist_le_iff, Equiv.piCongrLeft'_apply]
      exact ⟨fun h i ↦ by simpa using h (σ i), fun h i ↦ h (σ.symm i)⟩
    have hl1 : intL1Dist ((Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) x)
        ((Equiv.piCongrLeft' (fun _ ↦ ℤ) σ) y) = intL1Dist x y := by
      rw [intL1Dist_def, intL1Norm_def, intL1Dist_def, intL1Norm_def]
      simp only [Pi.sub_apply, Equiv.piCongrLeft'_apply]
      exact Equiv.sum_comp σ.symm (fun i ↦ (x i - y i).natAbs)
    rw [hne, hinf, hl1]

/-- Definitional unfolding of the underlying map of `SimpleGraph.digitalGridSwapCoordIso`. -/
lemma digitalGridSwapCoordIso_def {n : ℕ} (t : ℕ) (σ : Equiv.Perm (Fin n)) :
    (digitalGridSwapCoordIso t σ : (Fin n → ℤ) → Fin n → ℤ) =
      fun x i ↦ x (σ.symm i) := rfl

/-- Forward coordinate evaluation of `SimpleGraph.digitalGridSwapCoordIso`. -/
@[simp, grind =]
lemma digitalGridSwapCoordIso_apply {n t : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ)
    (i : Fin n) :
    digitalGridSwapCoordIso t σ x i = x (σ.symm i) := rfl

/-- Inverse coordinate evaluation of `SimpleGraph.digitalGridSwapCoordIso`. -/
@[simp, grind =]
lemma digitalGridSwapCoordIso_symm_apply {n t : ℕ} (σ : Equiv.Perm (Fin n)) (x : Fin n → ℤ)
    (i : Fin n) :
    (digitalGridSwapCoordIso t σ).symm x i = x (σ i) := by
  simp [digitalGridSwapCoordIso]

end Automorphisms

section BipartiteObstructionAndWitnesses

open Combinatorics.Grid

/-- Every edge of `SimpleGraph.digitalGridGraph` $n\;1$ flips the parity of the coordinate sum
$\sum_{i=0}^{n-1} p_i$. -/
theorem even_sum_iff_not_even_sum_of_adj_digitalGridGraph_one {n : ℕ} {p q : Fin n → ℤ}
    (hadj : (digitalGridGraph n 1).Adj p q) :
    Even (∑ i : Fin n, p i) ↔ ¬ Even (∑ i : Fin n, q i) := by
  rw [digitalGridGraph_one, intLatticeGraph_adj_iff_exists_unique_coord] at hadj
  obtain ⟨i, heq, habs⟩ := hadj
  rw [← Finset.add_sum_erase Finset.univ p (Finset.mem_univ i),
    ← Finset.add_sum_erase Finset.univ q (Finset.mem_univ i)]
  have hrest : ∑ j ∈ Finset.univ.erase i, p j = ∑ j ∈ Finset.univ.erase i, q j :=
    Finset.sum_congr rfl fun j hj ↦ heq j (Finset.ne_of_mem_erase hj)
  rw [hrest, abs_eq zero_le_one] at *
  simp only [Int.even_iff]
  omega

private lemma even_length_iff_even_sum_iff_digitalGridGraph_one {n : ℕ} {u v : Fin n → ℤ}
    (w : (digitalGridGraph n 1).Walk u v) :
    Even w.length ↔ (Even (∑ i : Fin n, u i) ↔ Even (∑ i : Fin n, v i)) := by
  induction w with
  | nil => simp
  | @cons _ x _ hadj p ih =>
    rw [Walk.length_cons, Nat.even_add_one, ih]
    have hflip := even_sum_iff_not_even_sum_of_adj_digitalGridGraph_one hadj
    tauto

/-- Every closed walk in `SimpleGraph.digitalGridGraph` $n\;1$ has even length. -/
theorem even_length_of_closed_walk_digitalGridGraph_one {n : ℕ} {v : Fin n → ℤ}
    (w : (digitalGridGraph n 1).Walk v v) : Even w.length :=
  (even_length_iff_even_sum_iff_digitalGridGraph_one w).mpr Iff.rfl

/-- Negative separation witness: $(0, 0)$ and $(1, 1)$ are not adjacent in
`SimpleGraph.digitalGridGraph` $2\;1$. -/
theorem not_adj_digitalGridGraph_two_one_zero_one :
    ¬ (digitalGridGraph 2 1).Adj (0 : Fin 2 → ℤ) (fun _ ↦ 1) := by
  rw [digitalGridGraph_adj, not_and, not_and]
  intro _ _ hl1
  have hdist : intL1Dist (0 : Fin 2 → ℤ) (fun _ ↦ 1) = 2 := by
    rw [intL1Dist_zero_left, intL1Norm_def]
    decide
  omega

/-- Positive separation witness: $(0, 0)$ and $(1, 1)$ are adjacent in
`SimpleGraph.digitalGridGraph` $2\;2$. -/
theorem adj_digitalGridGraph_two_two_zero_one :
    (digitalGridGraph 2 2).Adj (0 : Fin 2 → ℤ) (fun _ ↦ 1) := by
  rw [digitalGridGraph_adj_iff_coords]
  refine ⟨fun h ↦ by simpa using congr_fun h 0, ?_, fun i ↦ Or.inr (by simp)⟩
  calc
    (Finset.univ.filter fun i : Fin 2 ↦ (0 : Fin 2 → ℤ) i ≠ 1).card ≤
        (Finset.univ : Finset (Fin 2)).card := Finset.card_filter_le _ _
    _ = 2 := Finset.card_fin 2

/-- Negative $\ell_\infty$ witness: $(0, 0)$ and $(2, 0)$ are not adjacent in
`SimpleGraph.digitalGridGraph` $2\;2$. -/
theorem not_adj_digitalGridGraph_two_two_zero_two :
    ¬ (digitalGridGraph 2 2).Adj (0 : Fin 2 → ℤ) (intAxisPoint 2 0 2) := by
  rw [digitalGridGraph_adj, not_and, not_and]
  intro _ hinf _
  have hdist : intLInfDist (0 : Fin 2 → ℤ) (intAxisPoint 2 0 2) = 2 := by
    rw [intLInfDist_zero_left, intLInfNorm_intAxisPoint]
    rfl
  omega

/-- Strict subgraph separation: `SimpleGraph.digitalGridGraph` $2\;1 <$
`SimpleGraph.digitalGridGraph` $2\;2$. -/
theorem digitalGridGraph_two_one_lt_two_two :
    digitalGridGraph 2 1 < digitalGridGraph 2 2 :=
  lt_of_le_of_ne (digitalGridGraph_mono (by decide : 1 ≤ 2)) fun h ↦
    not_adj_digitalGridGraph_two_one_zero_one (h ▸ adj_digitalGridGraph_two_two_zero_one)

/-- Sharpness witness for the $t = 1$ bipartite parity obstruction: `SimpleGraph.digitalGridGraph`
$2\;2$ admits a closed walk of odd length $3$. -/
theorem exists_odd_closed_walk_digitalGridGraph_two_two :
    ∃ (v : Fin 2 → ℤ) (w : (digitalGridGraph 2 2).Walk v v), Odd w.length := by
  let p₀ : Fin 2 → ℤ := 0
  let p₁ : Fin 2 → ℤ := intAxisPoint 2 0 1
  let p₂ : Fin 2 → ℤ := fun _ ↦ 1
  have h01 : (digitalGridGraph 2 2).Adj p₀ p₁ := by
    exact digitalGridGraph_mono (by decide : 1 ≤ 2) (by
      rw [digitalGridGraph_one, intLatticeGraph_adj_iff_intL1Dist_eq_one,
        intL1Dist_zero_left, intL1Norm_intAxisPoint]
      rfl)
  have h12 : (digitalGridGraph 2 2).Adj p₁ p₂ := by
    rw [digitalGridGraph_adj_iff_coords]
    refine ⟨fun h ↦ by have := congr_fun h 1; simp [p₁, p₂] at this, ?_, fun i ↦ ?_⟩
    · calc
        (Finset.univ.filter fun i : Fin 2 ↦ p₁ i ≠ p₂ i).card ≤
            (Finset.univ : Finset (Fin 2)).card := Finset.card_filter_le _ _
        _ = 2 := Finset.card_fin 2
    · fin_cases i
      · left; simp [p₁, p₂]
      · right; simp [p₁, p₂]
  have h20 : (digitalGridGraph 2 2).Adj p₂ p₀ := adj_digitalGridGraph_two_two_zero_one.symm
  refine ⟨p₀, Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil)), ?_⟩
  simp [Odd]

/-- Scalar collision between distinct `(t, n)` pairs: $k(2, 2) = 8 = k(1, 4)$. -/
theorem digitalAdjacencyNum_two_two_eq_one_four :
    digitalAdjacencyNum 2 2 = 8 ∧
      digitalAdjacencyNum 1 4 = 8 ∧
      digitalAdjacencyNum 2 2 = digitalAdjacencyNum 1 4 := by
  refine ⟨by decide, by decide, by decide⟩

/-- The pair map $(t, n) \mapsto k(t, n)$ is not globally injective, and the scalar value `8`
does not determine the underlying lattice graph: `(2, 2) ≠ (1, 4)` share `k(2, 2) = 8 = k(1, 4)`,
yet `digitalGridGraph 2 2` admits an odd closed walk while every closed walk in
`digitalGridGraph 4 1` has even length (so `digitalGridGraph 2 2` and `digitalGridGraph 4 1` are
not isomorphic). -/
theorem digitalAdjacencyNum_pair_not_injective :
    ((2 : ℕ), 2) ≠ (1, 4) ∧
      digitalAdjacencyNum 2 2 = digitalAdjacencyNum 1 4 ∧
      (∃ (v : Fin 2 → ℤ) (w : (digitalGridGraph 2 2).Walk v v), Odd w.length) ∧
      (∀ (v : Fin 4 → ℤ) (w : (digitalGridGraph 4 1).Walk v v), Even w.length) ∧
      IsEmpty (digitalGridGraph 2 2 ≃g digitalGridGraph 4 1) := by
  refine ⟨by decide, by decide, exists_odd_closed_walk_digitalGridGraph_two_two,
    fun v w ↦ even_length_of_closed_walk_digitalGridGraph_one w, ⟨fun e ↦ ?_⟩⟩
  obtain ⟨v, w, hodd⟩ := exists_odd_closed_walk_digitalGridGraph_two_two
  have heven : Even (w.map e.toHom).length :=
    even_length_of_closed_walk_digitalGridGraph_one (w.map e.toHom)
  rw [Walk.length_map] at heven
  exact Nat.not_odd_iff_even.mpr heven hodd

end BipartiteObstructionAndWitnesses


section CardCharacterizationSpheresAndIntervals

/-- Equivalence of `SimpleGraph.digitalGridGraph n t` adjacency with the coordinate unit-difference
cardinality condition (Kong–Roscoe / Boxer $c_t$-adjacency on $\mathbb{Z}^n$). -/
theorem digitalGridGraph_adj_iff_card {n t : ℕ} {x y : Fin n → ℤ} :
    (digitalGridGraph n t).Adj x y ↔
      x ≠ y ∧ (∀ i : Fin n, (x i - y i).natAbs ≤ 1) ∧
        (Finset.univ.filter fun i : Fin n ↦ (x i - y i).natAbs = 1).card ≤ t := by
  have h1 : ∀ i : Fin n, x i = y i ∨ |x i - y i| = 1 ↔ (x i - y i).natAbs ≤ 1 := fun i ↦ by
    rw [Int.abs_eq_natAbs]; omega
  rw [digitalGridGraph_adj_iff_coords]
  refine ⟨fun ⟨hne, hcard, hall⟩ ↦ ⟨hne, fun i ↦ (h1 i).mp (hall i), ?_⟩,
    fun ⟨hne, hall, hcard⟩ ↦ ⟨hne, ?_, fun i ↦ (h1 i).mpr (hall i)⟩⟩
  · refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢; omega
  · refine (Finset.card_le_card fun i hi ↦ ?_).trans hcard
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
    have := hall i; omega

/-- Maximal adjacency on `digitalGridGraph n n`: distinct points differing by at most `1` in every
coordinate. -/
theorem digitalGridGraph_self_adj {n : ℕ} {x y : Fin n → ℤ} :
    (digitalGridGraph n n).Adj x y ↔ x ≠ y ∧ ∀ i : Fin n, (x i - y i).natAbs ≤ 1 := by
  rw [digitalGridGraph_adj_iff_card]
  exact ⟨fun ⟨hne, hle, _⟩ ↦ ⟨hne, hle⟩, fun ⟨hne, hle⟩ ↦
    ⟨hne, hle, (Finset.card_le_univ _).trans_eq (Fintype.card_fin n)⟩⟩

/-- Reflexive maximal adjacency on `digitalGridGraph n n`: points differ by at most `1` in every
coordinate. -/
theorem digitalGridGraph_self_adjOrEq_iff {n : ℕ} {x y : Fin n → ℤ} :
    (digitalGridGraph n n).AdjOrEq x y ↔ ∀ i : Fin n, (x i - y i).natAbs ≤ 1 := by
  rw [adjOrEq_iff, digitalGridGraph_self_adj]
  refine ⟨fun h i ↦ h.elim (fun h1 ↦ h1.2 i) (fun heq ↦ by simp [heq]),
    fun h ↦ (eq_or_ne x y).elim Or.inr (fun hne ↦ Or.inl ⟨hne, h⟩)⟩

/-- Whenever `n ≤ t`, `digitalGridGraph n t` stabilizes at `digitalGridGraph n n`. -/
theorem digitalGridGraph_eq_self_of_le {n t : ℕ} (h : n ≤ t) :
    digitalGridGraph n t = digitalGridGraph n n := by
  ext x y
  rw [digitalGridGraph_adj_iff_card, digitalGridGraph_self_adj]
  exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩, fun ⟨h1, h2⟩ ↦
    ⟨h1, h2, ((Finset.card_le_univ _).trans_eq (Fintype.card_fin n)).trans h⟩⟩

/-- Negation preserves adjacency in `digitalGridGraph n t`. -/
theorem digitalGridGraph_neg {n t : ℕ} {u v : Fin n → ℤ} :
    (digitalGridGraph n t).Adj (-u) (-v) ↔ (digitalGridGraph n t).Adj u v :=
  (digitalGridNegIso n t).map_rel_iff

/-- Planar $4$-adjacency graph (`c_1`) directly on `ℤ × ℤ`. -/
def c4GraphZ2 : SimpleGraph (ℤ × ℤ) where
  Adj u v := (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1
  symm := ⟨fun u v h ↦ by
    rw [← Int.natAbs_neg (v.1 - u.1), ← Int.natAbs_neg (v.2 - u.2), neg_sub, neg_sub]; exact h⟩
  loopless := ⟨fun _ h ↦ by simp at h⟩

/-- Equational unfolding of adjacency in `SimpleGraph.c4GraphZ2`. -/
theorem c4GraphZ2_def (u v : ℤ × ℤ) :
    c4GraphZ2.Adj u v = ((u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1) := rfl

/-- Adjacency characterization in `SimpleGraph.c4GraphZ2`. -/
@[simp, grind =] theorem c4GraphZ2_adj {u v : ℤ × ℤ} :
    c4GraphZ2.Adj u v ↔ (u.1 - v.1).natAbs + (u.2 - v.2).natAbs = 1 := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.c4GraphZ2`. -/
instance instDecidableRelC4GraphZ2Adj : DecidableRel c4GraphZ2.Adj := fun _ _ ↦
  decidable_of_iff' _ c4GraphZ2_adj

/-- Planar $8$-adjacency graph (`c_2`) directly on `ℤ × ℤ`. -/
def c8GraphZ2 : SimpleGraph (ℤ × ℤ) where
  Adj u v := u ≠ v ∧ (u.1 - v.1).natAbs ≤ 1 ∧ (u.2 - v.2).natAbs ≤ 1
  symm := ⟨fun u v ⟨hne, h1, h2⟩ ↦ ⟨hne.symm,
    by rw [← Int.natAbs_neg (v.1 - u.1), neg_sub]; exact h1,
    by rw [← Int.natAbs_neg (v.2 - u.2), neg_sub]; exact h2⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Equational unfolding of adjacency in `SimpleGraph.c8GraphZ2`. -/
theorem c8GraphZ2_def (u v : ℤ × ℤ) :
    c8GraphZ2.Adj u v = (u ≠ v ∧ (u.1 - v.1).natAbs ≤ 1 ∧ (u.2 - v.2).natAbs ≤ 1) := rfl

/-- Adjacency characterization in `SimpleGraph.c8GraphZ2`. -/
@[simp, grind =] theorem c8GraphZ2_adj {u v : ℤ × ℤ} :
    c8GraphZ2.Adj u v ↔ u ≠ v ∧ (u.1 - v.1).natAbs ≤ 1 ∧ (u.2 - v.2).natAbs ≤ 1 := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.c8GraphZ2`. -/
instance instDecidableRelC8GraphZ2Adj : DecidableRel c8GraphZ2.Adj := fun _ _ ↦
  decidable_of_iff' _ c8GraphZ2_adj

/-- Reflexive adjacency characterization in `SimpleGraph.c8GraphZ2`. -/
theorem c8GraphZ2_adjOrEq_iff {u v : ℤ × ℤ} :
    c8GraphZ2.AdjOrEq u v ↔ (u.1 - v.1).natAbs ≤ 1 ∧ (u.2 - v.2).natAbs ≤ 1 := by
  rw [adjOrEq_iff, c8GraphZ2_adj]
  exact ⟨fun h ↦ h.elim And.right (fun heq ↦ by subst heq; simp),
    fun h ↦ (eq_or_ne u v).elim Or.inr (fun hne ↦ Or.inl ⟨hne, h⟩)⟩

/-- `c4GraphZ2` is a spanning subgraph of `c8GraphZ2`. -/
theorem c4GraphZ2_le_c8GraphZ2 : c4GraphZ2 ≤ c8GraphZ2 := fun _ _ h ↦ by
  rw [c4GraphZ2_adj] at h
  exact ⟨fun heq ↦ by subst heq; simp at h, by omega, by omega⟩

/-- Coordinate equivalence `(Fin 2 → ℤ) ≃ ℤ × ℤ`. -/
def equivFinTwoZ2 : (Fin 2 → ℤ) ≃ ℤ × ℤ where
  toFun u := (u 0, u 1)
  invFun p i := Fin.cases p.1 (fun _ ↦ p.2) i
  left_inv u := funext fun i ↦ by fin_cases i <;> rfl
  right_inv _ := rfl

/-- Forward evaluation of `SimpleGraph.equivFinTwoZ2`. -/
@[simp] theorem equivFinTwoZ2_apply (u : Fin 2 → ℤ) : equivFinTwoZ2 u = (u 0, u 1) := rfl

/-- First coordinate of `SimpleGraph.equivFinTwoZ2.symm`. -/
@[simp] theorem equivFinTwoZ2_symm_apply_zero (p : ℤ × ℤ) : equivFinTwoZ2.symm p 0 = p.1 := rfl

/-- Second coordinate of `SimpleGraph.equivFinTwoZ2.symm`. -/
@[simp] theorem equivFinTwoZ2_symm_apply_one (p : ℤ × ℤ) : equivFinTwoZ2.symm p 1 = p.2 := rfl

/-- Graph isomorphism between `digitalGridGraph 2 1` and `c4GraphZ2`. -/
def digitalGridGraphTwoOneIsoC4 : digitalGridGraph 2 1 ≃g c4GraphZ2 where
  toEquiv := equivFinTwoZ2
  map_rel_iff' {u v} := by
    rw [c4GraphZ2_adj, digitalGridGraph_one, intLatticeGraph_adj, Fin.sum_univ_two,
      equivFinTwoZ2_apply, equivFinTwoZ2_apply, Int.abs_eq_natAbs, Int.abs_eq_natAbs]
    dsimp only; omega

/-- Forward evaluation of `SimpleGraph.digitalGridGraphTwoOneIsoC4`. -/
@[simp] theorem digitalGridGraphTwoOneIsoC4_apply (u : Fin 2 → ℤ) :
    digitalGridGraphTwoOneIsoC4 u = (u 0, u 1) := rfl

/-- Graph isomorphism between `digitalGridGraph 2 2` and `c8GraphZ2`. -/
def digitalGridGraphTwoTwoIsoC8 : digitalGridGraph 2 2 ≃g c8GraphZ2 where
  toEquiv := equivFinTwoZ2
  map_rel_iff' {u v} := by
    rw [c8GraphZ2_adj, digitalGridGraph_self_adj, ← equivFinTwoZ2.injective.ne_iff,
      Fin.forall_fin_two]; rfl

/-- Forward evaluation of `SimpleGraph.digitalGridGraphTwoTwoIsoC8`. -/
@[simp] theorem digitalGridGraphTwoTwoIsoC8_apply (u : Fin 2 → ℤ) :
    digitalGridGraphTwoTwoIsoC8 u = (u 0, u 1) := rfl

/-- Coordinate equivalence `(Fin 1 → ℤ) ≃ ℤ`. -/
def equivFinOneZ : (Fin 1 → ℤ) ≃ ℤ where
  toFun u := u 0
  invFun z _ := z
  left_inv u := funext fun i ↦ by rw [Subsingleton.elim i 0]
  right_inv _ := rfl

/-- Forward evaluation of `SimpleGraph.equivFinOneZ`. -/
@[simp] theorem equivFinOneZ_apply (u : Fin 1 → ℤ) : equivFinOneZ u = u 0 := rfl

/-- Inverse evaluation of `SimpleGraph.equivFinOneZ`. -/
@[simp] theorem equivFinOneZ_symm_apply (z : ℤ) (i : Fin 1) : equivFinOneZ.symm z i = z := rfl

/-- The digital interval `[a, b]_ℤ` equipped with its canonical linear adjacency `|x - y| = 1`,
realized as the induced subgraph of `intLineGraph` on `Set.Icc a b`. -/
def digitalIntervalGraph (a b : ℤ) : SimpleGraph (Set.Icc a b) :=
  intLineGraph.induce (Set.Icc a b)

/-- Definitional unfolding of `SimpleGraph.digitalIntervalGraph`. -/
theorem digitalIntervalGraph_def (a b : ℤ) :
    digitalIntervalGraph a b = intLineGraph.induce (Set.Icc a b) := rfl

/-- Adjacency characterization in `digitalIntervalGraph a b` via `|x - y| = 1`. -/
@[simp, grind =] theorem digitalIntervalGraph_adj {a b : ℤ} {x y : Set.Icc a b} :
    (digitalIntervalGraph a b).Adj x y ↔ |x.val - y.val| = 1 := intLineGraph_adj

/-- Adjacency characterization in `digitalIntervalGraph a b` via `(x - y).natAbs = 1`. -/
theorem digitalIntervalGraph_adj_iff_natAbs {a b : ℤ} {x y : Set.Icc a b} :
    (digitalIntervalGraph a b).Adj x y ↔ (x.val - y.val).natAbs = 1 := by
  rw [digitalIntervalGraph_adj, Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.digitalIntervalGraph a b`. -/
instance instDecidableRelDigitalIntervalGraphAdj (a b : ℤ) :
    DecidableRel (digitalIntervalGraph a b).Adj :=
  fun _ _ ↦ decidable_of_iff' _ digitalIntervalGraph_adj

/-- Reflexive adjacency characterization in `digitalIntervalGraph a b` via `|x - y| ≤ 1`. -/
@[simp high, grind =] theorem digitalIntervalGraph_adjOrEq_iff {a b : ℤ} {x y : Set.Icc a b} :
    (digitalIntervalGraph a b).AdjOrEq x y ↔ |x.val - y.val| ≤ 1 := by
  rw [adjOrEq_iff, digitalIntervalGraph_adj, Subtype.ext_iff]
  refine ⟨fun h ↦ h.elim le_of_eq (fun heq ↦ by simp [heq]), fun h ↦ ?_⟩
  by_cases heq : x.val = y.val
  · exact Or.inr heq
  · left
    have hpos : 0 < |x.val - y.val| := abs_pos.mpr (sub_ne_zero.mpr heq)
    omega

/-- Reflexive adjacency characterization in `digitalIntervalGraph a b` via
`(x - y).natAbs ≤ 1`. -/
theorem digitalIntervalGraph_adjOrEq_iff_natAbs {a b : ℤ} {x y : Set.Icc a b} :
    (digitalIntervalGraph a b).AdjOrEq x y ↔ (x.val - y.val).natAbs ≤ 1 := by
  rw [digitalIntervalGraph_adjOrEq_iff, Int.abs_eq_natAbs]; exact_mod_cast Iff.rfl

private lemma digitalIntervalGraph_reachable_of_le {a b : ℤ} :
    ∀ (k : ℕ) {x y : Set.Icc a b}, y.val = x.val + k → (digitalIntervalGraph a b).Reachable x y
  | 0, x, y, h => by
    have hxy : x = y := Subtype.ext (by omega)
    exact hxy ▸ Reachable.refl x
  | k + 1, x, y, h => by
    have hz : a ≤ x.val + (k : ℤ) ∧ x.val + (k : ℤ) ≤ b := by
      have := x.property.1; have := y.property.2; push_cast at h; omega
    let z : Set.Icc a b := ⟨x.val + (k : ℤ), hz⟩
    refine (digitalIntervalGraph_reachable_of_le k (y := z) rfl).trans (Adj.reachable ?_)
    rw [digitalIntervalGraph_adj]; change |x.val + (k : ℤ) - y.val| = 1
    have hsub : x.val + (k : ℤ) - y.val = -1 := by push_cast at h; omega
    rw [hsub]; rfl

/-- Every digital interval `digitalIntervalGraph a b` is preconnected. -/
theorem preconnected_digitalIntervalGraph (a b : ℤ) :
    (digitalIntervalGraph a b).Preconnected := fun x y ↦ by
  rcases le_total x.val y.val with hxy | hyx
  · exact digitalIntervalGraph_reachable_of_le (y.val - x.val).toNat (by omega)
  · exact (digitalIntervalGraph_reachable_of_le (x.val - y.val).toNat (by omega)).symm

/-- For `a ≤ b`, `digitalIntervalGraph a b` is connected. -/
theorem connected_digitalIntervalGraph {a b : ℤ} (hab : a ≤ b) :
    (digitalIntervalGraph a b).Connected :=
  { preconnected := preconnected_digitalIntervalGraph a b
    nonempty := ⟨⟨a, Set.left_mem_Icc.mpr hab⟩⟩ }

/-- Left endpoint `0 ∈ [0, m]_ℤ`. -/
def digitalIntervalZero (m : ℕ) : Set.Icc (0 : ℤ) (m : ℤ) :=
  ⟨0, Set.left_mem_Icc.mpr (Nat.cast_nonneg m)⟩

/-- Right endpoint `m ∈ [0, m]_ℤ`. -/
def digitalIntervalEnd (m : ℕ) : Set.Icc (0 : ℤ) (m : ℤ) :=
  ⟨m, Set.right_mem_Icc.mpr (Nat.cast_nonneg m)⟩

/-- Underlying integer of `SimpleGraph.digitalIntervalZero m` is `0`. -/
@[simp, grind =] theorem coe_digitalIntervalZero (m : ℕ) :
    (digitalIntervalZero m : ℤ) = 0 := rfl

/-- Underlying integer of `SimpleGraph.digitalIntervalEnd m` is `m`. -/
@[simp, grind =] theorem coe_digitalIntervalEnd (m : ℕ) :
    (digitalIntervalEnd m : ℤ) = m := rfl

/-- At length `0`, `digitalIntervalEnd 0 = digitalIntervalZero 0`. -/
@[simp] theorem digitalIntervalEnd_zero : digitalIntervalEnd 0 = digitalIntervalZero 0 := rfl

/-- Time-reversal involution `t ↦ m - t` on `[0, m]_ℤ`. -/
def reverseInterval (m : ℕ) (t : Set.Icc (0 : ℤ) m) : Set.Icc (0 : ℤ) m :=
  ⟨(m : ℤ) - t.val, ⟨sub_nonneg.mpr t.property.2, sub_le_self _ t.property.1⟩⟩

/-- Underlying integer of `SimpleGraph.reverseInterval m t`. -/
@[simp, grind =] theorem coe_reverseInterval (m : ℕ) (t : Set.Icc (0 : ℤ) m) :
    (reverseInterval m t : ℤ) = (m : ℤ) - t.val := rfl

/-- `reverseInterval m` sends `0` to `m`. -/
@[simp] theorem reverseInterval_zero (m : ℕ) :
    reverseInterval m (digitalIntervalZero m) = digitalIntervalEnd m := by ext; simp

/-- `reverseInterval m` sends `m` to `0`. -/
@[simp] theorem reverseInterval_end (m : ℕ) :
    reverseInterval m (digitalIntervalEnd m) = digitalIntervalZero m := by ext; simp

/-- `reverseInterval m` is involutive. -/
theorem reverseInterval_involutive (m : ℕ) : Function.Involutive (reverseInterval m) :=
  fun _ ↦ Subtype.ext (by simp)

/-- Time-reversal graph automorphism of `digitalIntervalGraph 0 m`. -/
def reverseIntervalIso (m : ℕ) : digitalIntervalGraph 0 m ≃g digitalIntervalGraph 0 m where
  toEquiv := ⟨reverseInterval m, reverseInterval m,
    reverseInterval_involutive m, reverseInterval_involutive m⟩
  map_rel_iff' {x y} := by
    rw [digitalIntervalGraph_adj, digitalIntervalGraph_adj]
    change |(m : ℤ) - x.val - ((m : ℤ) - y.val)| = 1 ↔ |x.val - y.val| = 1
    rw [show (m : ℤ) - x.val - ((m : ℤ) - y.val) = -(x.val - y.val) by ring, abs_neg]

/-- Graph isomorphism identifying `digitalIntervalGraph c d` with the induced subgraph of
`digitalGridGraph 1 1` on `{u : Fin 1 → ℤ | u 0 ∈ [c, d]}`. -/
def digitalIntervalIsoGrid (c d : ℤ) :
    digitalIntervalGraph c d ≃g
      (digitalGridGraph 1 1).induce {u : Fin 1 → ℤ | u 0 ∈ Set.Icc c d} where
  toEquiv := ⟨fun x ↦ ⟨equivFinOneZ.symm x.val, x.property⟩, fun u ↦ ⟨u.val 0, u.property⟩,
    fun _ ↦ rfl, fun u ↦ Subtype.ext (equivFinOneZ.left_inv u.val)⟩
  map_rel_iff' {x y} := by
    rw [digitalIntervalGraph_adj]
    change (digitalGridGraph 1 1).Adj (equivFinOneZ.symm x.val) (equivFinOneZ.symm y.val) ↔
      |x.val - y.val| = 1
    rw [digitalGridGraph_self_adj, equivFinOneZ.symm.injective.ne_iff, Unique.forall_iff,
      equivFinOneZ_symm_apply, equivFinOneZ_symm_apply, Int.abs_eq_natAbs]
    omega

/-- Graph isomorphism between `pathGraph (m + 1)` on `Fin (m + 1)` and the digital interval
`digitalIntervalGraph 0 m` on `Set.Icc (0 : ℤ) m`. -/
def pathGraphIsoDigitalInterval (m : ℕ) : pathGraph (m + 1) ≃g digitalIntervalGraph 0 m where
  toFun i := ⟨(i : ℤ), Int.natCast_nonneg i.val, by exact_mod_cast Nat.le_of_lt_succ i.isLt⟩
  invFun t := ⟨t.val.toNat, by have h1 := t.property.1; have h2 := t.property.2; omega⟩
  left_inv i := by ext; exact Int.toNat_natCast i.val
  right_inv t := by ext; exact Int.toNat_of_nonneg t.property.1
  map_rel_iff' {i j} := by
    simp only [Equiv.coe_fn_mk, digitalIntervalGraph_adj, pathGraph_adj]
    rcases le_total i.val j.val with hij | hji
    · have hsub : ((i : ℤ) - (j : ℤ)) = -(((j.val - i.val : ℕ) : ℤ)) := by omega
      rw [hsub, abs_neg, abs_of_nonneg (Int.natCast_nonneg _)]; omega
    · have hsub : ((i : ℤ) - (j : ℤ)) = ((i.val - j.val : ℕ) : ℤ) := by omega
      rw [hsub, abs_of_nonneg (Int.natCast_nonneg _)]; omega

/-- Forward evaluation of `SimpleGraph.pathGraphIsoDigitalInterval`. -/
@[simp, grind =] lemma coe_pathGraphIsoDigitalInterval (m : ℕ) (i : Fin (m + 1)) :
    (pathGraphIsoDigitalInterval m i : ℤ) = (i : ℤ) := rfl

/-- Discrete digital $n$-sphere $S^n = [-1, 1]_{\mathbb{Z}}^{n+1} \setminus \{0\}$ in
$\mathbb{Z}^{n+1}$ (Boxer / Karaca–Is). -/
def digitalSphereSet (n : ℕ) : Set (Fin (n + 1) → ℤ) :=
  {x | (∀ i, x i ∈ Set.Icc (-1 : ℤ) 1) ∧ x ≠ 0}

/-- Equational unfolding of `SimpleGraph.digitalSphereSet`. -/
theorem digitalSphereSet_def (n : ℕ) :
    digitalSphereSet n = {x | (∀ i, x i ∈ Set.Icc (-1 : ℤ) 1) ∧ x ≠ 0} := rfl

/-- Membership characterization for `SimpleGraph.digitalSphereSet`. -/
@[simp, grind =] theorem mem_digitalSphereSet_iff {n : ℕ} {x : Fin (n + 1) → ℤ} :
    x ∈ digitalSphereSet n ↔ (∀ i, x i ∈ Set.Icc (-1 : ℤ) 1) ∧ x ≠ 0 := Iff.rfl

/-- Every digital sphere `digitalSphereSet n` is nonempty. -/
instance instNonemptyDigitalSphereSet (n : ℕ) : Nonempty (digitalSphereSet n) :=
  ⟨⟨fun _ ↦ 1, fun _ ↦ by change (-1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1; decide,
    fun h ↦ by have := congrFun h 0; simp at this⟩⟩

/-- Induced $c_l$-adjacency graph on the digital $n$-sphere `digitalSphereSet n`. -/
def digitalSphereGraph (n l : ℕ) : SimpleGraph (digitalSphereSet n) :=
  (digitalGridGraph (n + 1) l).induce (digitalSphereSet n)

/-- Equational unfolding of `SimpleGraph.digitalSphereGraph`. -/
theorem digitalSphereGraph_def (n l : ℕ) :
    digitalSphereGraph n l = (digitalGridGraph (n + 1) l).induce (digitalSphereSet n) := rfl

/-- Adjacency characterization in `SimpleGraph.digitalSphereGraph`. -/
@[simp, grind =] theorem digitalSphereGraph_adj {n l : ℕ} {x y : digitalSphereSet n} :
    (digitalSphereGraph n l).Adj x y ↔ (digitalGridGraph (n + 1) l).Adj x.val y.val := Iff.rfl

/-- Decidability of adjacency in `SimpleGraph.digitalSphereGraph`. -/
instance instDecidableRelDigitalSphereGraphAdj (n l : ℕ) :
    DecidableRel (digitalSphereGraph n l).Adj :=
  fun x y ↦ instDecidableRelDigitalGridGraphAdj (n + 1) l x.val y.val

/-- Negation maps `digitalSphereSet n` into itself. -/
theorem neg_mem_digitalSphereSet {n : ℕ} {x : Fin (n + 1) → ℤ} (hx : x ∈ digitalSphereSet n) :
    -x ∈ digitalSphereSet n :=
  ⟨fun i ↦ ⟨by have := (hx.1 i).2; change -1 ≤ -x i; omega,
    by have := (hx.1 i).1; change -x i ≤ 1; omega⟩, neg_ne_zero.mpr hx.2⟩

/-- Antipodal involution $\alpha(x) = -x$ on `digitalSphereSet n`. -/
def digitalSphereAntipodal (n : ℕ) (x : digitalSphereSet n) : digitalSphereSet n :=
  ⟨-x.val, neg_mem_digitalSphereSet x.property⟩

/-- Coercion of `SimpleGraph.digitalSphereAntipodal`. -/
@[simp, grind =] theorem coe_digitalSphereAntipodal (n : ℕ) (x : digitalSphereSet n) :
    (digitalSphereAntipodal n x : Fin (n + 1) → ℤ) = -x.val := rfl

/-- `digitalSphereAntipodal n` is involutive. -/
theorem digitalSphereAntipodal_involutive (n : ℕ) :
    Function.Involutive (digitalSphereAntipodal n) := fun x ↦ Subtype.ext (neg_neg x.val)

/-- Applying `digitalSphereAntipodal n` twice is the identity. -/
@[simp] theorem digitalSphereAntipodal_apply_self (n : ℕ) (x : digitalSphereSet n) :
    digitalSphereAntipodal n (digitalSphereAntipodal n x) = x :=
  digitalSphereAntipodal_involutive n x

/-- Antipodal graph automorphism of `digitalSphereGraph n l`. -/
def digitalSphereAntipodalIso (n l : ℕ) : digitalSphereGraph n l ≃g digitalSphereGraph n l where
  toEquiv := (digitalSphereAntipodal_involutive n).toPerm
  map_rel_iff' := digitalGridGraph_neg

/-- Forward evaluation of `SimpleGraph.digitalSphereAntipodalIso`. -/
@[simp] theorem digitalSphereAntipodalIso_apply (n l : ℕ) (x : digitalSphereSet n) :
    digitalSphereAntipodalIso n l x = digitalSphereAntipodal n x := rfl

/-- The digital $0$-sphere `digitalSphereGraph 0 l = {-1, 1}` has no edges for any `l`. -/
@[simp] theorem digitalSphereGraph_zero_eq_bot (l : ℕ) : digitalSphereGraph 0 l = ⊥ := by
  ext x y; simp only [bot_adj, iff_false]
  intro h; rw [digitalSphereGraph_adj, digitalGridGraph_adj_iff_card] at h
  have hx := x.property.1 0; have hy := y.property.1 0
  rw [Set.mem_Icc] at hx hy
  have hx0 : x.val 0 ≠ 0 := fun h0 ↦ x.property.2 (funext fun i ↦ by fin_cases i; exact h0)
  have hy0 : y.val 0 ≠ 0 := fun h0 ↦ y.property.2 (funext fun i ↦ by fin_cases i; exact h0)
  have hle := h.2.1 0
  have hne : x.val 0 ≠ y.val 0 := fun h0 ↦ h.1 (funext fun i ↦ by fin_cases i; exact h0)
  omega

/-- The digital $0$-sphere `digitalSphereGraph 0 l` is not connected for any `l`. -/
theorem not_connected_digitalSphereGraph_zero (l : ℕ) : ¬ (digitalSphereGraph 0 l).Connected := by
  rw [digitalSphereGraph_zero_eq_bot]; intro hc
  let p : digitalSphereSet 0 := ⟨fun _ ↦ 1, fun _ ↦ by change (-1 : ℤ) ≤ 1 ∧ (1 : ℤ) ≤ 1; decide,
    fun h ↦ by have := congrFun h 0; simp at this⟩
  let q : digitalSphereSet 0 := ⟨fun _ ↦ -1, fun _ ↦ by change (-1 : ℤ) ≤ -1 ∧ (-1 : ℤ) ≤ 1; decide,
    fun h ↦ by have := congrFun h 0; simp at this⟩
  have hr : (⊥ : SimpleGraph (digitalSphereSet 0)).Reachable p q := hc.preconnected p q
  rw [reachable_bot] at hr
  exact absurd (congrFun (congrArg Subtype.val hr) 0) (by decide)

end CardCharacterizationSpheresAndIntervals

end SimpleGraph
