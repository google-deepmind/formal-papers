module

public import PaperLib.Combinatorics.Digraph.Isoperimetry
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import Mathlib.Analysis.Real.Sqrt

import PaperLib.Combinatorics.SimpleGraph.SubcubeIsoperimetry.BinaryCube
import PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Compression
import Mathlib.Data.Nat.Choose.Sum

/-!
# Hypercube Edge Expansion and Quantitative $\Omega(1/\sqrt{k})$ Vertex Expansion

This module establishes the exact edge-isoperimetric constant of the binary hypercube $Q_k$ via
coordinate-slice induction and derives the quantitative $\Omega(1/\sqrt{k})$ vertex-expansion lower
bound $h_V(Q_k) \ge 1 / (4\sqrt{k})$ from Harper's vertex-isoperimetric theorem
(`PaperLib.Combinatorics.SimpleGraph.HypercubeBandwidth.Compression`), upward local LYM on Hamming
layers, and a central binomial lower bound.

## Main results

- `PaperLib.SimpleGraph.min_card_le_outCutArcCount_hypercubeGraph`,
  `PaperLib.SimpleGraph.card_le_outCutArcCount_hypercubeGraph`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph`: exact edge expansion $h_E(Q_k) = 1$ for
  $k \ge 1$.
- `PaperLib.SimpleGraph.two_pow_div_two_sqrt_le_centralBinom`,
  `PaperLib.SimpleGraph.one_div_four_sqrt_le_vertexIsoperimetric_hypercubeGraph`: quantitative
  central binomial lower bound $2^k / (2\sqrt{k}) \le \binom{k}{\lfloor k/2 \rfloor}$ and vertex
  expansion $h_V(Q_k) \ge 1 / (4 \sqrt{k})$ for $k \ge 1$.
- `PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph_one`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph_two`,
  `PaperLib.SimpleGraph.edgeIsoperimetric_hypercubeGraph_zero`,
  `PaperLib.SimpleGraph.vertexIsoperimetric_hypercubeGraph_one`: concrete low-dimensional witnesses
  and sharpness at $k = 0$.

## References

- L. H. Harper, *Optimal Assignments of Numbers to Vertices*, J. Soc. Indust. Appl. Math. 12(1)
  (1964), 131–135. DOI: `10.1137/0112012`.
- L. H. Harper, *Optimal numberings and isoperimetric problems on graphs*, J. Combin. Theory 1(3)
  (1966), 385–393. DOI: `10.1016/s0021-9800(66)80059-5`.
- S. Hart, *A note on the edges of the n-cube*, Discrete Math. 14(2) (1976), 157–163.
  DOI: `10.1016/0012-365x(76)90058-3`.
- B. Bollobás and I. Leader, *Edge-isoperimetric inequalities in the grid*, Combinatorica 11(4)
  (1991), 299–314. DOI: `10.1007/bf01275667`.
- S. G. Bobkov, *An isoperimetric inequality on the discrete cube, and an elementary proof of the
  isoperimetric inequality in Gauss space*, Ann. Probab. 25(1) (1997), 206–214.
  DOI: `10.1214/aop/1024404285`.
- B. Bollobás, *Modern Graph Theory*, Springer, 1998. DOI: `10.1007/978-1-4612-0619-4`.
- S. Jukna, *Extremal Combinatorics*, Springer, 2011. DOI: `10.1007/978-3-642-17364-6`.
* Brett Leroux, Luis Rademacher, *Expansion of random $0/1$ polytopes*, arXiv:2207.03627 (2022)
  (source licensed under CC BY 4.0).
-/

public section

open Finset Function SimpleGraph

namespace PaperLib.SimpleGraph

/-! ### Coordinate-slice helpers and Hypercube Edge Expansion = 1 -/

section EdgeExpansion

private def sliceProj {k : ℕ} (r : Fin (k + 1)) (b : Bool) (A : Finset (Fin (k + 1) → Bool)) :
    Finset (Fin k → Bool) := Finset.univ.filter fun y ↦ r.insertNth b y ∈ A

private lemma mem_sliceProj {k : ℕ} {r : Fin (k + 1)} {b : Bool}
    {A : Finset (Fin (k + 1) → Bool)} {y : Fin k → Bool} :
    y ∈ sliceProj r b A ↔ r.insertNth b y ∈ A := by simp [sliceProj]

private lemma insertNth_succAbove_eq {k : ℕ} (r : Fin (k + 1)) (x : Fin (k + 1) → Bool) :
    r.insertNth (x r) (fun j ↦ x (r.succAbove j)) = x := funext fun i ↦ by
  rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩ <;> simp

private lemma insertNth_injective {k : ℕ} (r : Fin (k + 1)) (b : Bool) :
    Function.Injective (r.insertNth (α := fun _ ↦ Bool) b) := fun _ _ h ↦
  funext fun j ↦ by simpa using congrFun h (r.succAbove j)

private lemma sum_vertexSlice_eq_sum_sliceProj {k : ℕ} (r : Fin (k + 1)) (b : Bool)
    (A : Finset (Fin (k + 1) → Bool)) (f : (Fin (k + 1) → Bool) → ℕ) :
    ∑ x ∈ Subcube.vertexSlice A r b, f x = ∑ y ∈ sliceProj r b A, f (r.insertNth b y) :=
  (Finset.sum_bij (fun y _ ↦ r.insertNth b y)
    (fun y hy ↦ Subcube.mem_vertexSlice_iff.mpr ⟨mem_sliceProj.mp hy, by simp⟩)
    (fun _ _ _ _ h ↦ insertNth_injective r b h)
    (fun x hx ↦ by
      obtain ⟨hxA, hxr⟩ := Subcube.mem_vertexSlice_iff.mp hx
      have hxeq := insertNth_succAbove_eq r x; rw [hxr] at hxeq
      exact ⟨fun j ↦ x (r.succAbove j), mem_sliceProj.mpr (by rwa [hxeq]), hxeq⟩)
    (fun _ _ ↦ rfl)).symm

private lemma card_sliceProj_add {k : ℕ} (r : Fin (k + 1)) (A : Finset (Fin (k + 1) → Bool)) :
    (sliceProj r false A).card + (sliceProj r true A).card = A.card := by
  have h := fun b ↦ sum_vertexSlice_eq_sum_sliceProj r b A (fun _ ↦ 1)
  simp only [Finset.sum_const, smul_eq_mul, mul_one] at h
  rw [← h false, ← h true]; exact Subcube.card_vertexSlice_add_not A r false

private lemma adj_insertNth_same_iff {k : ℕ} (r : Fin (k + 1)) (b : Bool) (y₁ y₂ : Fin k → Bool) :
    (hypercubeGraph (k + 1)).Adj (r.insertNth b y₁) (r.insertNth b y₂) ↔
      (hypercubeGraph k).Adj y₁ y₂ := by
  simp only [hypercubeGraph_adj]
  refine ⟨fun ⟨i, hne, heq⟩ ↦ ?_, fun ⟨j, hne, heq⟩ ↦ ⟨r.succAbove j, by simpa using hne,
    fun i hi ↦ by
      rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j', rfl⟩
      · simp
      · simpa using heq j' (fun h ↦ hi (congrArg r.succAbove h))⟩⟩
  rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
  · simp at hne
  · exact ⟨j, by simpa using hne, fun j' hj' ↦ by
      simpa using heq (r.succAbove j') (fun h' ↦ hj' (Fin.succAbove_right_injective h'))⟩

private lemma adj_insertNth_not {k : ℕ} (r : Fin (k + 1)) (b : Bool) (y : Fin k → Bool) :
    (hypercubeGraph (k + 1)).Adj (r.insertNth b y) (r.insertNth (!b) y) :=
  hypercubeGraph_adj.mpr ⟨r, by cases b <;> simp, fun i hi ↦ by
    rcases Fin.eq_self_or_eq_succAbove r i with rfl | ⟨j, rfl⟩
    · exact (hi rfl).elim
    · simp⟩

private lemma outCutArcCount_hypercubeGraph_succ_ge {k : ℕ} (A : Finset (Fin (k + 1) → Bool)) :
    (hypercubeGraph k).toDigraph.outCutArcCount (sliceProj 0 false A) +
      (hypercubeGraph k).toDigraph.outCutArcCount (sliceProj 0 true A) +
      (sliceProj 0 false A \ sliceProj 0 true A).card +
      (sliceProj 0 true A \ sliceProj 0 false A).card ≤
      (hypercubeGraph (k + 1)).toDigraph.outCutArcCount A := by
  classical
  rw [Digraph.outCutArcCount_eq_card_filter, Digraph.outCutArcCount_eq_card_filter,
    Digraph.outCutArcCount_eq_card_filter]
  let E := Finset.univ.filter fun p : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) ↦
    p.1 ∈ A ∧ p.2 ∉ A ∧ (hypercubeGraph (k + 1)).Adj p.1 p.2
  let Ep (b₁ b₂ : Bool) := E.filter fun p ↦ p.1 0 = b₁ ∧ p.2 0 = b₂
  have hd : ∀ b₁ b₂ c₁ c₂, (b₁, b₂) ≠ (c₁, c₂) → Disjoint (Ep b₁ b₂) (Ep c₁ c₂) :=
    fun _ _ _ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦
      hne (Prod.ext (h1.1.symm.trans h2.1) (h1.2.symm.trans h2.2))
  have hsum : (Ep false false).card + (Ep true true).card +
      (Ep false true).card + (Ep true false).card ≤ E.card := by
    have hcard := Finset.card_le_card (Finset.union_subset (Finset.union_subset
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      (Finset.filter_subset _ _)) (Finset.filter_subset _ _) :
      ((Ep false false ∪ Ep true true) ∪ Ep false true) ∪ Ep true false ⊆ E)
    rwa [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩,
          hd _ _ _ _ (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨hd _ _ _ _ (by decide), hd _ _ _ _ (by decide)⟩),
      Finset.card_union_of_disjoint (hd _ _ _ _ (by decide))] at hcard
  have hsame : ∀ b : Bool, (Finset.univ.filter fun p : (Fin k → Bool) × (Fin k → Bool) ↦
      p.1 ∈ sliceProj 0 b A ∧ p.2 ∉ sliceProj 0 b A ∧ (hypercubeGraph k).Adj p.1 p.2).card ≤
      (Ep b b).card := fun b ↦
    Finset.card_le_card_of_injOn
      (fun p ↦ ((0 : Fin (k + 1)).insertNth b p.1, (0 : Fin (k + 1)).insertNth b p.2))
      (fun p hp ↦ by
        simp only [Finset.mem_coe, Ep, E, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact ⟨⟨mem_sliceProj.mp hp.1, fun h ↦ hp.2.1 (mem_sliceProj.mpr h),
          (adj_insertNth_same_iff 0 b p.1 p.2).mpr hp.2.2⟩, by simp, by simp⟩)
      (fun _ _ _ _ h ↦ Prod.ext (insertNth_injective 0 b (congrArg Prod.fst h))
        (insertNth_injective 0 b (congrArg Prod.snd h)))
  have hcross : ∀ b : Bool, (sliceProj 0 b A \ sliceProj 0 (!b) A).card ≤
      (Ep b (!b)).card := fun b ↦
    Finset.card_le_card_of_injOn
      (fun y ↦ ((0 : Fin (k + 1)).insertNth b y, (0 : Fin (k + 1)).insertNth (!b) y))
      (fun y hy ↦ by
        obtain ⟨hy1, hy2⟩ := Finset.mem_sdiff.mp (Finset.mem_coe.mp hy)
        simp only [Finset.mem_coe, Ep, E, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨⟨mem_sliceProj.mp hy1, fun h ↦ hy2 (mem_sliceProj.mpr h),
          adj_insertNth_not 0 b y⟩, by simp, by simp⟩)
      (fun _ _ _ _ h ↦ insertNth_injective 0 b (congrArg Prod.fst h))
  have hc0 := hsame false; have hc1 := hsame true; have hx0 := hcross false; have hx1 := hcross true
  have hE : E.card = #(Finset.univ.filter fun p : (Fin (k + 1) → Bool) × (Fin (k + 1) → Bool) ↦
      p.1 ∈ A ∧ p.2 ∉ A ∧ (hypercubeGraph (k + 1)).toDigraph.Adj p.1 p.2) := by
    simp only [E, toDigraph_adj]
  simp only [toDigraph_adj, Bool.not_false, Bool.not_true] at *; omega

/-- **Hypercube edge-isoperimetric inequality**: every vertex subset `A` of the $k$-cube $Q_k$ has
at least `min |A| (2 ^ k - |A|)` outgoing cut arcs. -/
theorem min_card_le_outCutArcCount_hypercubeGraph (k : ℕ) (A : Finset (Fin k → Bool)) :
    min A.card (2 ^ k - A.card) ≤ (hypercubeGraph k).toDigraph.outCutArcCount A := by
  induction k with
  | zero => have : A.card ≤ 1 := by simpa using Finset.card_le_univ A
            omega
  | succ k ih =>
    let A₀ := sliceProj (0 : Fin (k + 1)) false A; let A₁ := sliceProj (0 : Fin (k + 1)) true A
    have hcard : A₀.card + A₁.card = A.card := card_sliceProj_add 0 A
    have h0le : A₀.card ≤ 2 ^ k := by simpa [Fintype.card_pi] using Finset.card_le_univ A₀
    have h1le : A₁.card ≤ 2 ^ k := by simpa [Fintype.card_pi] using Finset.card_le_univ A₁
    have hcut : (hypercubeGraph k).toDigraph.outCutArcCount A₀ +
        (hypercubeGraph k).toDigraph.outCutArcCount A₁ +
        (A₀ \ A₁).card + (A₁ \ A₀).card ≤ (hypercubeGraph (k + 1)).toDigraph.outCutArcCount A :=
      outCutArcCount_hypercubeGraph_succ_ge A
    have ih₀ := ih A₀; have ih₁ := ih A₁
    have hd₀ : A₀.card ≤ (A₀ \ A₁).card + A₁.card := by
      have := Finset.card_sdiff_add_card_inter A₀ A₁
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₀) (s₂ := A₁)); omega
    have hd₁ : A₁.card ≤ (A₁ \ A₀).card + A₀.card := by
      have := Finset.card_sdiff_add_card_inter A₁ A₀
      have := Finset.card_le_card (Finset.inter_subset_right (s₁ := A₁) (s₂ := A₀)); omega
    have : 2 ^ (k + 1) = 2 * 2 ^ k := by ring
    omega

/-- Every subset `A` of the $k$-cube $Q_k$ of size at most `2 ^ k / 2` has at least `|A|` outgoing
cut arcs. -/
theorem card_le_outCutArcCount_hypercubeGraph {k : ℕ} {A : Finset (Fin k → Bool)}
    (hhalf : 2 * A.card ≤ 2 ^ k) : A.card ≤ (hypercubeGraph k).toDigraph.outCutArcCount A := by
  have := min_card_le_outCutArcCount_hypercubeGraph k A; omega

/-- For every `k ≥ 1`, the unnormalized edge-isoperimetric number of the $k$-dimensional hypercube
graph $Q_k$ equals `1`. -/
theorem edgeIsoperimetric_hypercubeGraph {k : ℕ} (hk : 1 ≤ k) :
    (hypercubeGraph k).edgeIsoperimetric = 1 := by
  have hcard : 2 ≤ Fintype.card (Fin k → Bool) := by
    simpa [Fintype.card_pi] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  refine le_antisymm ?_ ?_
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
    let H : Finset (Fin (m + 1) → Bool) := Subcube.vertexSlice Finset.univ 0 false
    have hHcard : H.card = 2 ^ m := by
      have h := sum_vertexSlice_eq_sum_sliceProj (0 : Fin (m + 1)) false Finset.univ (fun _ ↦ 1)
      have hu : sliceProj (0 : Fin (m + 1)) false Finset.univ = Finset.univ := by
        ext y; simp [sliceProj]
      simpa [hu, Fintype.card_pi] using h
    have hHpos : 0 < H.card := by rw [hHcard]; positivity
    have hHhalf : 2 * H.card ≤ Fintype.card (Fin (m + 1) → Bool) := by
      rw [hHcard]; simp [Fintype.card_pi, pow_succ']
    have hcut : (hypercubeGraph (m + 1)).toDigraph.outCutArcCount H = H.card := by
      classical
      rw [Digraph.outCutArcCount_eq_card_filter]
      have huniq : ∀ p : (Fin (m + 1) → Bool) × (Fin (m + 1) → Bool),
          p.1 ∈ H ∧ p.2 ∉ H ∧ (hypercubeGraph (m + 1)).Adj p.1 p.2 →
          p.2 = Function.update p.1 0 true := fun p ⟨hp1, hp2, hadj⟩ ↦ by
        obtain ⟨j, _, heq⟩ := hypercubeGraph_adj.mp hadj
        have h10 : p.1 0 = false := (Subcube.mem_vertexSlice_iff.mp hp1).2
        have h20 : p.2 0 = true := by
          cases h : p.2 0
          · exact (hp2 (Subcube.mem_vertexSlice_iff.mpr ⟨Finset.mem_univ _, h⟩)).elim
          · rfl
        have hj0 : j = 0 := by
          by_contra hj0; have := heq 0 (Ne.symm hj0); rw [h10, h20] at this; simp at this
        subst hj0; ext r; by_cases hr : r = 0
        · subst hr; simp [h20]
        · simp [hr, (heq r hr).symm]
      refine Finset.card_bij (fun p _ ↦ p.1) (fun p hp ↦ (Finset.mem_filter.mp hp).2.1)
        (fun p₁ hp₁ p₂ hp₂ hfst ↦ by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj] at hp₁ hp₂
          exact Prod.ext hfst (by rw [huniq p₁ hp₁, huniq p₂ hp₂, hfst]))
        (fun u hu ↦ ⟨(u, Function.update u 0 true), by
          have hu0 : u 0 = false := (Subcube.mem_vertexSlice_iff.mp hu).2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, toDigraph_adj]
          exact ⟨hu, fun h ↦ by simp [H] at h, adj_hypercubeGraph_update u 0 (by simp [hu0])⟩, rfl⟩)
    calc (hypercubeGraph (m + 1)).edgeIsoperimetric
        ≤ ((hypercubeGraph (m + 1)).toDigraph.outCutArcCount H : ℝ) / H.card :=
          (hypercubeGraph (m + 1)).edgeIsoperimetric_le_div hHpos hHhalf
      _ = 1 := by rw [hcut, div_self (by exact_mod_cast hHpos.ne')]
  · obtain ⟨A, hpos, hhalf, hEq⟩ := (hypercubeGraph k).exists_finset_edgeIsoperimetric_eq hcard
    rw [hEq, le_div_iff₀ (by exact_mod_cast hpos), one_mul]
    exact_mod_cast card_le_outCutArcCount_hypercubeGraph (by simpa [Fintype.card_pi] using hhalf)

end EdgeExpansion

/-! ### Quantitative Vertex Expansion Lower Bound and Concrete Witnesses -/

section QuantitativeExpansion

private lemma sixteen_pow_le_four_mul_centralBinom_sq {m : ℕ} (hm : 1 ≤ m) :
    16 ^ m ≤ 4 * m * ((2 * m).choose m) ^ 2 := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hm
  induction n with
  | zero => decide
  | succ n ih =>
    have hrec : (n + 2) * (2 * (n + 2)).choose (n + 2) =
        2 * (2 * n + 3) * (2 * (n + 1)).choose (n + 1) := by
      have h1 : (2 * (n + 2)).choose (n + 2) =
          (2 * n + 3).choose (n + 1) + (2 * n + 3).choose (n + 2) := by
        simpa [Nat.mul_add] using Nat.choose_succ_succ (2 * n + 3) (n + 1)
      have hsym : (2 * n + 3).choose (n + 2) = (2 * n + 3).choose (n + 1) := by
        rw [← Nat.choose_symm (by omega : n + 2 ≤ 2 * n + 3)]; congr 1; omega
      have h2 := Nat.choose_mul_succ_eq (2 * n + 2) (n + 1)
      rw [show 2 * n + 2 + 1 - (n + 1) = n + 2 by omega] at h2
      rw [h1, hsym, ← two_mul, show 2 * (n + 1) = 2 * n + 2 by omega]; linarith
    have hih := ih (by omega); have hpow : 16 ^ (n + 2) = 16 * 16 ^ (n + 1) := by ring
    have hineq : 16 * (n + 2) * (n + 1) ≤ 4 * (2 * n + 3) ^ 2 := by nlinarith
    have hmul : (n + 2) ^ 2 * 16 ^ (n + 2) ≤
        (n + 2) ^ 2 * (4 * (n + 2) * ((2 * (n + 2)).choose (n + 2)) ^ 2) := by
      calc (n + 2) ^ 2 * 16 ^ (n + 2) = (n + 2) ^ 2 * (16 * 16 ^ (n + 1)) := by rw [hpow]
        _ ≤ (n + 2) ^ 2 * (16 * (4 * (n + 1) * ((2 * (n + 1)).choose (n + 1)) ^ 2)) := by gcongr
        _ = (16 * (n + 2) * (n + 1)) * (4 * (n + 2) * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by ring
        _ ≤ (4 * (2 * n + 3) ^ 2) * (4 * (n + 2) * ((2 * (n + 1)).choose (n + 1)) ^ 2) := by gcongr
        _ = 4 * (n + 2) * (2 * (2 * n + 3) * (2 * (n + 1)).choose (n + 1)) ^ 2 := by ring
        _ = 4 * (n + 2) * ((n + 2) * (2 * (n + 2)).choose (n + 2)) ^ 2 := by rw [hrec]
        _ = (n + 2) ^ 2 * (4 * (n + 2) * ((2 * (n + 2)).choose (n + 2)) ^ 2) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (by positivity)

/-- Quantitative lower bound on the central binomial coefficient: for all `k ≥ 1`,
`2 ^ k / (2 * √k) ≤ k.choose (k / 2)`. -/
theorem two_pow_div_two_sqrt_le_centralBinom {k : ℕ} (hk : 1 ≤ k) :
    (2 : ℝ) ^ k / (2 * Real.sqrt k) ≤ (k.choose (k / 2) : ℝ) := by
  rw [div_le_iff₀ (by positivity)]
  have hnat : 4 ^ k ≤ 4 * k * (k.choose (k / 2)) ^ 2 := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rw [show (m + m) / 2 = m by omega, show m + m = 2 * m by omega,
        show 4 ^ (2 * m) = 16 ^ m by rw [pow_mul]; norm_num]
      exact (sixteen_pow_le_four_mul_centralBinom_sq (by omega)).trans (by gcongr; omega)
    · rw [show (2 * m + 1) / 2 = m by omega]
      by_cases hm0 : m = 0
      · subst hm0; decide
      · have h16 := sixteen_pow_le_four_mul_centralBinom_sq (by omega : 1 ≤ m)
        have hcho : (m + 1) * (2 * m + 1).choose m = (2 * m + 1) * (2 * m).choose m := by
          have h := Nat.choose_mul_succ_eq (2 * m) m
          rw [show 2 * m + 1 - m = m + 1 by omega] at h; linarith
        have h4 : 4 ^ (2 * m + 1) = 4 * 16 ^ m := by rw [pow_succ', pow_mul]; norm_num
        have hineq : 16 * m * (m + 1) ^ 2 ≤ 4 * (2 * m + 1) ^ 3 := by
          have : (m + 1) ^ 2 ≤ (2 * m + 1) ^ 2 := by nlinarith
          nlinarith
        have hmul : (m + 1) ^ 2 * 4 ^ (2 * m + 1) ≤
            (m + 1) ^ 2 * (4 * (2 * m + 1) * ((2 * m + 1).choose m) ^ 2) := by
          calc (m + 1) ^ 2 * 4 ^ (2 * m + 1) = (m + 1) ^ 2 * (4 * 16 ^ m) := by rw [h4]
            _ ≤ (m + 1) ^ 2 * (4 * (4 * m * ((2 * m).choose m) ^ 2)) := by gcongr
            _ = (16 * m * (m + 1) ^ 2) * ((2 * m).choose m) ^ 2 := by ring
            _ ≤ (4 * (2 * m + 1) ^ 3) * ((2 * m).choose m) ^ 2 := by gcongr
            _ = 4 * (2 * m + 1) * ((2 * m + 1) * (2 * m).choose m) ^ 2 := by ring
            _ = 4 * (2 * m + 1) * ((m + 1) * (2 * m + 1).choose m) ^ 2 := by rw [hcho]
            _ = (m + 1) ^ 2 * (4 * (2 * m + 1) * ((2 * m + 1).choose m) ^ 2) := by ring
        exact Nat.le_of_mul_le_mul_left hmul (by positivity)
  have hsq : ((2 : ℝ) ^ k) ^ 2 ≤ ((k.choose (k / 2) : ℝ) * (2 * Real.sqrt k)) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    have hnatR : ((4 ^ k : ℕ) : ℝ) ≤ ((4 * k * (k.choose (k / 2)) ^ 2 : ℕ) : ℝ) :=
      Nat.cast_le.mpr hnat
    push_cast at hnatR
    have h4pow : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    nlinarith [h4pow]
  nlinarith [sq_nonneg ((k.choose (k / 2) : ℝ) * (2 * Real.sqrt k) - (2 : ℝ) ^ k),
    show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity,
    show (0 : ℝ) ≤ (k.choose (k / 2) : ℝ) * (2 * Real.sqrt k) by positivity]

private lemma cubeWeight_not {k : ℕ} (u : Fin k → Bool) :
    cubeWeight (fun i ↦ !u i) + cubeWeight u = k := by
  have hfilt : (Finset.univ.filter fun i : Fin k ↦ (!u i) = true) =
      Finset.univ.filter fun i : Fin k ↦ ¬ (u i = true) := by ext i; cases u i <;> simp
  rw [cubeWeight_def, cubeWeight_def, hfilt, add_comm,
    Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]

private lemma coe_vertexBoundaryFinset_eq_extBoundarySet {k : ℕ}
    (S : Finset (Fin k → Bool)) :
    (setVertexBoundaryFinset (hypercubeGraph k) S : Set (Fin k → Bool)) =
      (hypercubeGraph k).extBoundarySet (S : Set (Fin k → Bool)) := by
  ext v
  simp [and_comm]

private lemma card_vertexBoundaryFinset_eq_ncard_extBoundarySet {k : ℕ}
    (S : Finset (Fin k → Bool)) :
    #(setVertexBoundaryFinset (hypercubeGraph k) S) =
      ((hypercubeGraph k).extBoundarySet (S : Set (Fin k → Bool))).ncard := by
  rw [← coe_vertexBoundaryFinset_eq_extBoundarySet, Set.ncard_coe_finset]

private lemma local_lym_up {k r : ℕ} (T : Finset (Fin k → Bool))
    (hT : ∀ u ∈ T, cubeWeight u = r) :
    (k - r) * T.card ≤ (r + 1) * (Finset.univ.filter fun w : Fin k → Bool ↦
      cubeWeight w = r + 1 ∧ ∃ u ∈ T, (hypercubeGraph k).Adj u w).card := by
  let U := Finset.univ.filter fun w : Fin k → Bool ↦
    cubeWeight w = r + 1 ∧ ∃ u ∈ T, (hypercubeGraph k).Adj u w
  have hsum_eq : ∑ u ∈ T, (U.filter fun w ↦ (hypercubeGraph k).Adj u w).card =
      ∑ w ∈ U, (T.filter fun u ↦ (hypercubeGraph k).Adj u w).card := by
    simp only [Finset.card_filter]; rw [Finset.sum_comm]
  have h1 : (k - r) * T.card ≤ ∑ u ∈ T, (U.filter fun w ↦ (hypercubeGraph k).Adj u w).card := by
    calc (k - r) * T.card = ∑ _u ∈ T, (k - r) := by simp [mul_comm]
      _ ≤ ∑ u ∈ T, (U.filter fun w ↦ (hypercubeGraph k).Adj u w).card :=
        Finset.sum_le_sum fun u hu ↦ by
          have hwu := hT u hu; have hnot := cubeWeight_not u
          have hf : (Finset.univ.filter fun i : Fin k ↦ u i = false).card = k - r := by
            have h' : (Finset.univ.filter fun i : Fin k ↦ u i = false) =
                Finset.univ.filter fun i : Fin k ↦ (!u i) = true := by ext i; cases u i <;> simp
            rw [h', ← cubeWeight_def]; omega
          rw [← hf]
          refine Finset.card_le_card_of_injOn (fun i ↦ Function.update u i true) (fun i hi ↦ ?_)
            (fun i₁ hi₁ _ _ h ↦ by
              by_contra hne
              have hi1 : u i₁ = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hi₁)).2
              have := congrFun h i₁; simp [hne, hi1] at this)
          have hiu : u i = false := (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
          have hadj : (hypercubeGraph k).Adj u (Function.update u i true) :=
            adj_hypercubeGraph_update u i (by simp [hiu])
          have hww := cubeWeight_update_true hiu; dsimp only
          exact Finset.mem_coe.mpr (Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, u, hu, hadj⟩, hadj⟩)
  have h2 : ∑ w ∈ U, (T.filter fun u ↦ (hypercubeGraph k).Adj u w).card ≤ (r + 1) * U.card := by
    calc ∑ w ∈ U, (T.filter fun u ↦ (hypercubeGraph k).Adj u w).card
        ≤ ∑ _w ∈ U, (r + 1) := Finset.sum_le_sum fun w hw ↦ by
          have hww : cubeWeight w = r + 1 := (Finset.mem_filter.mp hw).2.1
          rw [← hww, cubeWeight_def]
          refine (Finset.card_le_card (t := (Finset.univ.filter fun i : Fin k ↦ w i = true).image
            fun i ↦ Function.update w i false) fun u hu ↦ ?_).trans Finset.card_image_le
          obtain ⟨huT, hadj⟩ := Finset.mem_filter.mp hu; have hwu := hT u huT
          obtain ⟨i, hi⟩ := hypercubeGraph_adj_iff_exists_update_not.mp hadj.symm
          have hwi : w i = true := by
            cases h : w i
            · have := cubeWeight_update_true h; rw [hi, h] at hwu; simp at hwu; omega
            · rfl
          exact Finset.mem_image.mpr
            ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwi⟩, by simpa [hwi] using hi.symm⟩
      _ = (r + 1) * U.card := by simp [mul_comm]
  exact h1.trans (hsum_eq.le.trans h2)

private lemma sum_choose_div_choose_le {k r s : ℕ} (hrs : r ≤ s) (hs : s ≤ k) :
    (∑ j ∈ Finset.range (r + 1), k.choose j) * k.choose s ≤
      (∑ j ∈ Finset.range (s + 1), k.choose j) * k.choose r := by
  have hstep : ∀ t < k, (∑ j ∈ Finset.range (t + 1), k.choose j) * k.choose (t + 1) ≤
      (∑ j ∈ Finset.range (t + 2), k.choose j) * k.choose t := fun t ht ↦ by
    induction t with
    | zero =>
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
        Nat.choose_zero_right, Nat.choose_one_right, one_mul, mul_one]; omega
    | succ t ih =>
      have hs1 := Finset.sum_range_succ (k.choose) (t + 1)
      have hs2 := Finset.sum_range_succ (k.choose) (t + 2)
      have hlc : k.choose t * k.choose (t + 2) ≤ (k.choose (t + 1)) ^ 2 := by
        have h1 : (t + 1) * k.choose (t + 1) = (k - t) * k.choose t := by
          have := Nat.choose_succ_right_eq k t; linarith
        have h2 : (t + 2) * k.choose (t + 2) = (k - (t + 1)) * k.choose (t + 1) := by
          have := Nat.choose_succ_right_eq k (t + 1); linarith
        have hmul : (t + 2) * (k - t) * (k.choose t * k.choose (t + 2)) =
            (t + 1) * (k - (t + 1)) * (k.choose (t + 1)) ^ 2 := by
          calc _ = ((k - t) * k.choose t) * ((t + 2) * k.choose (t + 2)) := by ring
            _ = ((t + 1) * k.choose (t + 1)) * ((k - (t + 1)) * k.choose (t + 1)) := by rw [h1, h2]
            _ = _ := by ring
        exact Nat.le_of_mul_le_mul_left
          (hmul.le.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul (by omega) (by omega))))
          (Nat.mul_pos (by omega) (by omega))
      have hih := ih (by omega); rw [hs2]
      have h1 : (∑ j ∈ Finset.range (t + 1), k.choose j) * (k.choose t * k.choose (t + 2)) ≤
          (∑ j ∈ Finset.range (t + 1), k.choose j) * (k.choose (t + 1) * k.choose (t + 1)) :=
        Nat.mul_le_mul_left _ (by simpa [sq] using hlc)
      have h2 := Nat.mul_le_mul_right (k.choose (t + 1)) hih
      have hmul : k.choose t * ((∑ j ∈ Finset.range (t + 2), k.choose j) * k.choose (t + 2)) ≤
          k.choose t * (((∑ j ∈ Finset.range (t + 2), k.choose j) + k.choose (t + 2)) *
            k.choose (t + 1)) := by
        have : (∑ j ∈ Finset.range (t + 1), k.choose j) * k.choose t * k.choose (t + 2) ≤
            (∑ j ∈ Finset.range (t + 2), k.choose j) * k.choose t * k.choose (t + 1) := by linarith
        nlinarith [hs1, hlc]
      exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos (by omega))
  induction s, hrs using Nat.le_induction with
  | base => exact le_rfl
  | succ s _ ih =>
    have hst := hstep s (by omega); have hih := ih (by omega)
    have hmul : k.choose s * ((∑ j ∈ Finset.range (r + 1), k.choose j) * k.choose (s + 1)) ≤
        k.choose s * ((∑ j ∈ Finset.range (s + 2), k.choose j) * k.choose r) := by
      calc k.choose s * ((∑ j ∈ Finset.range (r + 1), k.choose j) * k.choose (s + 1))
          = ((∑ j ∈ Finset.range (r + 1), k.choose j) * k.choose s) * k.choose (s + 1) := by ring
        _ ≤ ((∑ j ∈ Finset.range (s + 1), k.choose j) * k.choose r) * k.choose (s + 1) := by gcongr
        _ = ((∑ j ∈ Finset.range (s + 1), k.choose j) * k.choose (s + 1)) * k.choose r := by ring
        _ ≤ ((∑ j ∈ Finset.range (s + 2), k.choose j) * k.choose s) * k.choose r := by gcongr
        _ = k.choose s * ((∑ j ∈ Finset.range (s + 2), k.choose j) * k.choose r) := by ring
    exact Nat.le_of_mul_le_mul_left hmul (Nat.choose_pos (by omega))

private lemma simplicialSegment_bdry_ge_half_choose {k m r : ℕ} (h2m : 2 * m ≤ 2 ^ k)
    (hr : r ≤ k / 2) (hSr : levelSum k r < m) (hleS : m ≤ levelSum k (r + 1)) :
    k.choose r ≤ 2 * #(setVertexBoundaryFinset (hypercubeGraph k) (simplicialSegment k m)) := by
  classical
  let L := fun j ↦ Finset.univ.filter fun u : Fin k → Bool ↦ cubeWeight u = j
  let B_lt := Finset.univ.filter fun u : Fin k → Bool ↦ cubeWeight u < r
  let B_le := Finset.univ.filter fun u : Fin k → Bool ↦ cubeWeight u < r + 1
  have hIcard : (simplicialSegment k m).card = m := card_simplicialSegment (by omega)
  have hBlt_eq : simplicialSegment k (levelSum k r) = B_lt := simplicialSegment_levelSum k r
  have hBlt_sub : B_lt ⊆ simplicialSegment k m := hBlt_eq ▸ simplicialSegment_mono hSr.le
  have hBle_eq : simplicialSegment k (levelSum k (r + 1)) = B_le :=
    simplicialSegment_levelSum k (r + 1)
  have hI_sub : simplicialSegment k m ⊆ B_le := hBle_eq ▸ simplicialSegment_mono hleS
  let T := simplicialSegment k m ∩ L r
  have hTcard : T.card = m - levelSum k r := by
    have hu : simplicialSegment k m = B_lt ∪ T := by
      ext u
      simp only [Finset.mem_union, Finset.mem_inter, T, B_lt, L, Finset.mem_filter,
        Finset.mem_univ, true_and]
      refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun hlt ↦ hBlt_sub (Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hlt⟩)) (fun h ↦ h.1)⟩
      have := (Finset.mem_filter.mp (hI_sub h)).2
      by_cases hlt : cubeWeight u < r
      · exact Or.inl hlt
      · exact Or.inr ⟨h, by omega⟩
    have hd : Disjoint B_lt T := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_filter.mp h1).2
      have := (Finset.mem_filter.mp (Finset.mem_inter.mp h2).2).2; omega
    have hc := congrArg Finset.card hu
    have hBlt_card : B_lt.card = levelSum k r := by
      rw [← hBlt_eq, card_simplicialSegment (levelSum_le_two_pow k r)]
    rw [hIcard, Finset.card_union_of_disjoint hd, hBlt_card] at hc; omega
  let U := Finset.univ.filter fun w : Fin k → Bool ↦
    cubeWeight w = r + 1 ∧ ∃ u ∈ T, (hypercubeGraph k).Adj u w
  have hbdry_ge : (L r \ T).card + U.card ≤
      #(setVertexBoundaryFinset (hypercubeGraph k) (simplicialSegment k m)) := by
    have hd : Disjoint (L r \ T) U := Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
      have := (Finset.mem_filter.mp (Finset.mem_sdiff.mp h1).1).2
      have := (Finset.mem_filter.mp h2).2.1; omega
    rw [← Finset.card_union_of_disjoint hd]
    refine Finset.card_le_card (Finset.union_subset (fun w hw ↦ ?_) (fun w hw ↦ ?_))
    · have hwL : cubeWeight w = r := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hw).1).2
      have hwT : w ∉ T := (Finset.mem_sdiff.mp hw).2
      have hr_pos : 0 < r := by
        by_contra hr0; have hr0' : r = 0 := by omega
        have hS0 : levelSum k 0 = 0 := levelSum_zero k
        have hL1 : (L r).card = 1 := by
          rw [card_filter_cubeWeight_eq, hr0', Nat.choose_zero_right]
        rw [hr0', hS0] at hSr hTcard
        exact hwT ((Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega) :
          T = L r) ▸ (Finset.mem_sdiff.mp hw).1)
      obtain ⟨p, hp⟩ := cubeWeight_pos_iff.mp (by omega : 0 < cubeWeight w)
      have hwu := cubeWeight_update_false hp
      exact (mem_setVertexBoundaryFinset (hypercubeGraph k)).mpr
        ⟨fun h ↦ hwT (Finset.mem_inter.mpr ⟨h, (Finset.mem_sdiff.mp hw).1⟩),
          Function.update w p false,
          hBlt_sub (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega⟩),
          (adj_hypercubeGraph_update w p (by simp [hp])).symm⟩
    · obtain ⟨hww, u, huT, huw⟩ := (Finset.mem_filter.mp hw).2
      exact (mem_setVertexBoundaryFinset (hypercubeGraph k)).mpr
        ⟨fun h ↦ by have := (Finset.mem_filter.mp (hI_sub h)).2; omega,
          u, (Finset.mem_inter.mp huT).1, huw⟩
  have hlym : (k - r) * T.card ≤ (r + 1) * U.card :=
    local_lym_up T fun _ hu ↦ (Finset.mem_filter.mp (Finset.mem_inter.mp hu).2).2
  have hsdiff : (L r \ T).card + T.card = k.choose r := by
    rw [Finset.card_sdiff_add_card_eq_card Finset.inter_subset_right, card_filter_cubeWeight_eq]
  by_cases h2r : 2 * r < k
  · have hTU : T.card ≤ U.card := Nat.le_of_mul_le_mul_left
      ((Nat.mul_le_mul_right _ (by omega : r + 1 ≤ k - r)).trans hlym) (by omega)
    omega
  · have h2req : 2 * r = k := by omega
    have hSr_eq : 2 * levelSum k r + k.choose r = 2 ^ k := by
      rw [levelSum_def]
      have hp : Finset.range (k + 1) =
          Finset.range r ∪ {r} ∪ (Finset.range r).image (fun j ↦ k - j) := by
        ext j; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_singleton,
          Finset.mem_image]
        refine ⟨fun hj ↦ ?_, fun h ↦ ?_⟩
        · rcases lt_trichotomy j r with h | rfl | h
          · exact Or.inl (Or.inl h)
          · exact Or.inl (Or.inr rfl)
          · exact Or.inr ⟨k - j, by omega, by omega⟩
        · rcases h with (h | rfl) | ⟨a, ha, rfl⟩ <;> omega
      have hd2 : Disjoint (Finset.range r ∪ {r}) ((Finset.range r).image (fun j ↦ k - j)) :=
        Finset.disjoint_left.mpr fun _ h1 h2 ↦ by
          obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h2; have := Finset.mem_range.mp ha
          rcases Finset.mem_union.mp h1 with h | h
          · have := Finset.mem_range.mp h; omega
          · have := Finset.mem_singleton.mp h; omega
      have hsum := Nat.sum_range_choose k
      rw [hp, Finset.sum_union hd2,
        Finset.sum_union (Finset.disjoint_singleton_right.mpr (by simp)),
        Finset.sum_singleton, Finset.sum_image (fun a ha b hb hab ↦ by
          have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)] at hsum
      have himg : ∑ j ∈ Finset.range r, k.choose (k - j) = ∑ j ∈ Finset.range r, k.choose j :=
        Finset.sum_congr rfl fun j hj ↦ Nat.choose_symm (by have := Finset.mem_range.mp hj; omega)
      rw [himg] at hsum; omega
    omega

/-- **Quantitative vertex expansion of the hypercube**: for every `k ≥ 1`, the vertex-isoperimetric
number of $Q_k$ satisfies `1 / (4 * √k) ≤ (hypercubeGraph k).vertexIsoperimetric`. -/
theorem one_div_four_sqrt_le_vertexIsoperimetric_hypercubeGraph {k : ℕ} (hk : 1 ≤ k) :
    1 / (4 * Real.sqrt k) ≤ (hypercubeGraph k).vertexIsoperimetric := by
  have hcard : 2 ≤ Fintype.card (Fin k → Bool) := by
    simpa [Fintype.card_pi] using Nat.pow_le_pow_right (by omega : 0 < 2) hk
  obtain ⟨A, hApos, hAhalf, hEq⟩ := (hypercubeGraph k).exists_finset_vertexIsoperimetric_eq hcard
  rw [hEq]; set m := A.card
  have hm_le : 2 * m ≤ 2 ^ k := by simpa [Fintype.card_pi] using hAhalf
  have hharper : #(setVertexBoundaryFinset (hypercubeGraph k) (simplicialSegment k m)) ≤
      ((hypercubeGraph k).extBoundarySet (A : Set (Fin k → Bool))).ncard := by
    rw [← card_vertexBoundaryFinset_eq_ncard_extBoundarySet]
    exact card_setVertexBoundaryFinset_simplicialSegment_le (by omega) rfl
  have hS_full : levelSum k (k + 1) = 2 ^ k := by
    rw [levelSum_def]; exact Nat.sum_range_choose k
  have hS_half : 2 ^ k ≤ 2 * levelSum k (k / 2 + 1) := by
    let Q := (Finset.range (k / 2 + 1)).image (fun j ↦ k - j)
    have hcov : Finset.range (k + 1) ⊆ Finset.range (k / 2 + 1) ∪ Q := fun j hj ↦ by
      have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      by_cases hle : j ≤ k / 2
      · exact Finset.mem_union_left _ (Finset.mem_range.mpr (by omega))
      · exact Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨k - j, Finset.mem_range.mpr (by omega), by omega⟩)
    have hu := Finset.sum_union_inter (s₁ := Finset.range (k / 2 + 1)) (s₂ := Q) (f := k.choose)
    have hsum_le : levelSum k (k + 1) ≤ levelSum k (k / 2 + 1) + ∑ j ∈ Q, k.choose j := by
      rw [levelSum_def, levelSum_def]
      exact (Finset.sum_le_sum_of_subset hcov).trans (by omega)
    have himg : ∑ j ∈ Q, k.choose j = levelSum k (k / 2 + 1) := by
      rw [levelSum_def, Finset.sum_image (fun a ha b hb hab ↦ by
        have := Finset.mem_range.mp ha; have := Finset.mem_range.mp hb; omega)]
      exact Finset.sum_congr rfl fun j hj ↦
        Nat.choose_symm (by have := Finset.mem_range.mp hj; omega)
    rw [hS_full, himg] at hsum_le; omega
  let R := (Finset.range (k / 2 + 1)).filter fun r ↦ levelSum k r < m
  have hRne : R.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), by simpa using hApos⟩⟩
  let r := R.max' hRne
  have hr_mem := Finset.max'_mem R hRne
  have hr_le : r ≤ k / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hr_mem).1)
  have hSr_lt : levelSum k r < m := (Finset.mem_filter.mp hr_mem).2
  have hleS : m ≤ levelSum k (r + 1) := by
    by_cases hlt : r < k / 2
    · by_contra hgt; push Not at hgt
      have := Finset.le_max' R (r + 1)
        (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hgt⟩); omega
    · rw [show r = k / 2 by omega]; omega
  have hbdry_real : (k.choose r : ℝ) ≤
      2 * (((hypercubeGraph k).extBoundarySet (A : Set (Fin k → Bool))).ncard : ℝ) := by
    exact_mod_cast (simplicialSegment_bdry_ge_half_choose hm_le hr_le hSr_lt hleS).trans
      (Nat.mul_le_mul_left 2 hharper)
  have hm_div : (m : ℝ) * (k.choose (k / 2) : ℝ) ≤ (2 : ℝ) ^ k * (k.choose r : ℝ) := by
    have hSk : ∑ j ∈ Finset.range (k / 2 + 1), k.choose j ≤ 2 ^ k := by
      rw [← levelSum_def]; exact levelSum_le_two_pow k (k / 2 + 1)
    rw [levelSum_def] at hleS
    exact_mod_cast (Nat.mul_le_mul_right _ hleS).trans
      ((sum_choose_div_choose_le hr_le (Nat.div_le_self k 2)).trans (Nat.mul_le_mul_right _ hSk))
  have hcb' : (2 : ℝ) ^ k ≤ (2 * Real.sqrt k) * (k.choose (k / 2) : ℝ) := by
    have hcb := two_pow_div_two_sqrt_le_centralBinom hk
    rwa [div_le_iff₀ (by positivity), mul_comm] at hcb
  have hmr : (m : ℝ) ≤ (2 * Real.sqrt k) * (k.choose r : ℝ) :=
    le_of_mul_le_mul_left (a := (2 : ℝ) ^ k) (by
      calc (2 : ℝ) ^ k * (m : ℝ) = (m : ℝ) * (2 : ℝ) ^ k := by ring
        _ ≤ (m : ℝ) * ((2 * Real.sqrt k) * (k.choose (k / 2) : ℝ)) := by gcongr
        _ = (2 * Real.sqrt k) * ((m : ℝ) * (k.choose (k / 2) : ℝ)) := by ring
        _ ≤ (2 * Real.sqrt k) * ((2 : ℝ) ^ k * (k.choose r : ℝ)) := by gcongr
        _ = (2 : ℝ) ^ k * ((2 * Real.sqrt k) * (k.choose r : ℝ)) := by ring) (by positivity)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hApos
  have hsqrt_pos : (0 : ℝ) < Real.sqrt k := Real.sqrt_pos.mpr (by exact_mod_cast hk)
  rw [div_le_div_iff₀ (by positivity) hm_pos, one_mul]; nlinarith

end QuantitativeExpansion

/-! ### Concrete Low-Dimensional Witnesses and Sharpness -/

section Witnesses

/-- Concrete witness: the 1-cube $Q_1 = K_2$ has edge-isoperimetric number `1`. -/
theorem edgeIsoperimetric_hypercubeGraph_one : (hypercubeGraph 1).edgeIsoperimetric = 1 :=
  edgeIsoperimetric_hypercubeGraph (by decide)

/-- Concrete witness: the 2-cube $Q_2 = C_4$ has edge-isoperimetric number `1`. -/
theorem edgeIsoperimetric_hypercubeGraph_two : (hypercubeGraph 2).edgeIsoperimetric = 1 :=
  edgeIsoperimetric_hypercubeGraph (by decide)

/-- Sharpness of `1 ≤ k` in `edgeIsoperimetric_hypercubeGraph`: on the 0-cube $Q_0$ (one vertex),
no valid subset satisfies `0 < |A|` and `2|A| ≤ 1`, so `edgeIsoperimetric = sInf ∅ = 0`. -/
theorem edgeIsoperimetric_hypercubeGraph_zero : (hypercubeGraph 0).edgeIsoperimetric = 0 := by
  have hempty : {r : ℝ | ∃ A : Finset (Fin 0 → Bool), 0 < A.card ∧
      2 * A.card ≤ Fintype.card (Fin 0 → Bool) ∧
      r = ((hypercubeGraph 0).toDigraph.outCutArcCount A : ℝ) / A.card} = ∅ :=
    Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, h1, h2, _⟩ ↦ by simp at h2; omega
  rw [edgeIsoperimetric_def, hempty, Real.sInf_empty]

/-- Concrete witness: the 1-cube $Q_1 = K_2$ has vertex-isoperimetric number `1`. -/
theorem vertexIsoperimetric_hypercubeGraph_one : (hypercubeGraph 1).vertexIsoperimetric = 1 := by
  refine le_antisymm ?_ ?_
  · let A : Finset (Fin 1 → Bool) := {fun _ ↦ false}
    have hbdry : ((hypercubeGraph 1).extBoundarySet (A : Set (Fin 1 → Bool))).ncard ≤ 1 := by
      have hsub : (hypercubeGraph 1).extBoundarySet (A : Set (Fin 1 → Bool)) ⊆
          ({fun _ ↦ true} : Set (Fin 1 → Bool)) := fun v hv ↦ by
        rw [mem_extBoundarySet_iff, Finset.mem_coe, Finset.mem_singleton] at hv
        rw [Set.mem_singleton_iff]; ext i; fin_cases i
        cases h : v 0
        · exact (hv.2 (funext fun j ↦ by fin_cases j; exact h)).elim
        · exact h
      exact (Set.ncard_le_ncard hsub (Set.finite_singleton _)).trans (by simp)
    have h1 : (((hypercubeGraph 1).extBoundarySet (A : Set (Fin 1 → Bool))).ncard : ℝ) / A.card ≤
        1 := by rw [Finset.card_singleton, Nat.cast_one, div_one]; exact_mod_cast hbdry
    exact ((hypercubeGraph 1).vertexIsoperimetric_le_div (A := A) (by simp [A])
      (by simp [A, Fintype.card_pi])).trans h1
  · obtain ⟨A, hpos, hhalf, hEq⟩ :=
      (hypercubeGraph 1).exists_finset_vertexIsoperimetric_eq (by simp [Fintype.card_pi])
    obtain ⟨u, rfl⟩ :=
      Finset.card_eq_one.mp (by simp [Fintype.card_pi] at hhalf; omega : A.card = 1)
    have hv_bdry :
        (fun i ↦ !u i) ∈ (hypercubeGraph 1).extBoundarySet ({u} : Set (Fin 1 → Bool)) :=
      mem_extBoundarySet_iff.mpr ⟨⟨u, rfl, hypercubeGraph_adj.mpr
        ⟨0, by simp, fun j hj ↦ by fin_cases j; exact (hj rfl).elim⟩⟩,
        fun h ↦ by have := congrFun h 0; cases hu : u 0 <;> simp [hu] at this⟩
    rw [hEq, Finset.card_singleton, Nat.cast_one, div_one]
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).mpr ⟨fun i ↦ !u i, hv_bdry⟩

end Witnesses

end PaperLib.SimpleGraph
