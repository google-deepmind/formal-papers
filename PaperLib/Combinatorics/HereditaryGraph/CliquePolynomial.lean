module

public import PaperLib.Combinatorics.HereditaryGraph.Speed
public import PaperLib.Combinatorics.StructuralDecomposition.Pathwidth
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic

import Mathlib.Algebra.Polynomial.Eval.Degree

/-!
# Clique-Polynomial Graph Parameters, Biclique Pathwidth, and Hereditary Sharpness

This module develops the general framework of integer-valued graph parameters bounded by functions
or real polynomials of the clique number on graph classes, formalizes clique-polynomial graph
parameters and Hajebi's polynomial pathwidth hypothesis, computes the exact pathwidth of balanced
complete bipartite graphs $K_{m,m}$, proves the linear clique-number upper bound on pathwidth for
$P_3$-free graphs, and constructs an isomorphism-closed non-hereditary graph class on which
pathwidth is exponentially bounded by the clique number yet admits no polynomial bound.

## Main declarations

* `Polynomial.exists_nat_pow_ge_eval_of_two_le`: domination of any real polynomial $p(x)$ on
  integers $x \ge 2$ by a single monomial power $x^c$ with $c \ge 1$.
* `SimpleGraph.FiniteGraphParam`, `SimpleGraph.natGraphParam`, `SimpleGraph.IsGraphParameter`,
  `SimpleGraph.isGraphParameter_pathwidth`, `SimpleGraph.isGraphParameter_cliqueNum`:
  integer-valued finite graph parameters, coercion from natural invariants, and isomorphism
  invariance.
* `SimpleGraph.IsBoundedByCliqueNumOn`, `SimpleGraph.isBoundedByCliqueNumOn_iff_exists_monotone`,
  `SimpleGraph.isBoundedByCliqueNumOn_iff_exists_real_fn`,
  `SimpleGraph.IsPolyBoundedByCliqueNumOn`,
  `SimpleGraph.IsPolyBoundedByCliqueNumOn.isBoundedByCliqueNumOn`,
  `SimpleGraph.IsCliquePolynomial`, `SimpleGraph.isCliquePolynomial_cliqueNum`: functional and
  polynomial clique-number bounds on graph classes and clique-polynomial graph parameters.
* `SimpleGraph.HajebiPolynomialPathwidthHypothesis`: Hajebi's polynomial pathwidth hypothesis
  asserting that pathwidth is clique-polynomial on hereditary graph classes.
* `SimpleGraph.pathwidth_completeBipartiteGraph_self`: exact formula
  $\mathrm{pw}(K_{m,m}) = m$ for $m \ge 1$.
* `SimpleGraph.pathwidth_le_cliqueNum_of_isInducedSubgraphFree_pathGraph_three`: unconditional
  bound $\mathrm{pw}(G) \le \omega(G)$ for every finite $P_3$-free graph $G$.
* `SimpleGraph.exists_isGraphClass_not_isHereditary_pathwidth_not_polyBounded`: isomorphism-closed
  non-hereditary graph class witnessing that hereditariness cannot be omitted from polynomial
  pathwidth bounds.

## References

* Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič, *Excluding paths and bicliques*,
  arXiv:2607.13995 (2026) (source licensed under CC BY 4.0).
-/

public section

/-! ### 1. Monomial Power Bound for Real Polynomials -/

namespace Polynomial

/-- Every real polynomial `p` is bounded above at all integers `x ≥ 2` by a single monomial power
`x ^ c` with `1 ≤ c`. -/
theorem exists_nat_pow_ge_eval_of_two_le (p : Polynomial ℝ) :
    ∃ c : ℕ, 1 ≤ c ∧ ∀ x : ℕ, 2 ≤ x → p.eval (x : ℝ) ≤ ((x ^ c : ℕ) : ℝ) := by
  let n : ℕ := p.natDegree
  let a : ℕ := (Finset.range (n + 1)).sup fun i ↦ ⌈max (0 : ℝ) (p.coeff i)⌉₊
  let m : ℕ := max 1 ((n + 1) * a)
  refine ⟨n + m, le_trans (le_max_left 1 _) (Nat.le_add_left m n), fun x hx ↦ ?_⟩
  have hx1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast le_trans (by decide : 1 ≤ 2) hx
  have hx0 : (0 : ℝ) ≤ (x : ℝ) := le_trans zero_le_one hx1
  have hsum : p.eval (x : ℝ) ≤ ∑ _i ∈ Finset.range (n + 1), (a : ℝ) * (x : ℝ) ^ n := by
    rw [Polynomial.eval_eq_sum_range]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hcoeff : p.coeff i ≤ (a : ℝ) := by
      have hceil : ⌈max (0 : ℝ) (p.coeff i)⌉₊ ≤ a := Finset.le_sup (f := fun j ↦
        ⌈max (0 : ℝ) (p.coeff j)⌉₊) hi
      exact (le_max_right 0 (p.coeff i)).trans ((Nat.le_ceil _).trans (by exact_mod_cast hceil))
    have hpow : (x : ℝ) ^ i ≤ (x : ℝ) ^ n := pow_le_pow_right₀ hx1 hi_le
    exact (mul_le_mul_of_nonneg_right hcoeff (pow_nonneg hx0 i)).trans
      (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg a))
  have hconst : ∑ _i ∈ Finset.range (n + 1), (a : ℝ) * (x : ℝ) ^ n =
      (((n + 1) * a * x ^ n : ℕ) : ℝ) := by
    simp [mul_assoc]
  have hnat : (n + 1) * a * x ^ n ≤ x ^ (n + m) := by
    have hm : (n + 1) * a ≤ x ^ m :=
      (le_max_right 1 ((n + 1) * a)).trans
        (m.lt_two_pow_self.le.trans (Nat.pow_le_pow_left hx m))
    calc
      (n + 1) * a * x ^ n ≤ x ^ m * x ^ n := Nat.mul_le_mul_right (x ^ n) hm
      _ = x ^ (n + m) := by rw [Nat.add_comm, Nat.pow_add]
  exact hsum.trans (hconst.trans_le (by exact_mod_cast hnat))

end Polynomial

/-! ### 2. Graph Parameters and Clique-Polynomiality -/

namespace SimpleGraph

/-- An integer-valued assignment on finite simple graphs over `Type`-level vertex sets. -/
abbrev FiniteGraphParam := ∀ ⦃V : Type⦄ [Finite V], SimpleGraph V → ℤ

/-- Coerces a natural-number-valued finite graph invariant into `SimpleGraph.FiniteGraphParam`. -/
def natGraphParam (ρ : ∀ ⦃V : Type⦄ [Finite V], SimpleGraph V → ℕ) : FiniteGraphParam :=
  fun ⦃_⦄ _ G ↦ (ρ G : ℤ)

lemma natGraphParam_def (ρ : ∀ ⦃V : Type⦄ [Finite V], SimpleGraph V → ℕ) :
    natGraphParam ρ = fun ⦃V⦄ [Finite V] (G : SimpleGraph V) ↦ (ρ G : ℤ) := by rfl

@[simp, grind =]
lemma natGraphParam_apply (ρ : ∀ ⦃V : Type⦄ [Finite V], SimpleGraph V → ℕ) {V : Type} [Finite V]
    (G : SimpleGraph V) : natGraphParam ρ G = (ρ G : ℤ) := by rfl

/-- A `FiniteGraphParam` is a **graph parameter** if it is invariant under graph isomorphism. -/
def IsGraphParameter (ρ : FiniteGraphParam) : Prop :=
  ∀ ⦃V W : Type⦄ [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
    (G ≃g H) → ρ G = ρ H

lemma isGraphParameter_def (ρ : FiniteGraphParam) :
    IsGraphParameter ρ =
      (∀ ⦃V W : Type⦄ [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
        (G ≃g H) → ρ G = ρ H) := by rfl

@[simp, grind =]
lemma isGraphParameter_iff {ρ : FiniteGraphParam} :
    IsGraphParameter ρ ↔
      ∀ ⦃V W : Type⦄ [Finite V] [Finite W] {G : SimpleGraph V} {H : SimpleGraph W},
        (G ≃g H) → ρ G = ρ H := by rfl

/-- Pathwidth coerced to `ℤ` is an isomorphism-invariant graph parameter. -/
theorem isGraphParameter_pathwidth :
    IsGraphParameter (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth) := by
  intro V W _ _ G H e
  simp [e.pathwidth_eq]

/-- Clique number coerced to `ℤ` is an isomorphism-invariant graph parameter. -/
theorem isGraphParameter_cliqueNum :
    IsGraphParameter (natGraphParam fun ⦃_⦄ _ G ↦ G.cliqueNum) := by
  intro V W _ _ G H e
  simp [cliqueNum_congr e]

/-- A finite graph parameter `ρ` is **bounded by the clique number** on a graph class `X` if there
exists a bounding function `f : ℕ → ℕ` with `ρ G ≤ f G.cliqueNum` for every finite graph `G` in
`X`. -/
def IsBoundedByCliqueNumOn (ρ : FiniteGraphParam) (X : GraphClass) : Prop :=
  ∃ f : ℕ → ℕ, ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → ρ G ≤ (f G.cliqueNum : ℤ)

lemma isBoundedByCliqueNumOn_def (ρ : FiniteGraphParam) (X : GraphClass) :
    IsBoundedByCliqueNumOn ρ X =
      (∃ f : ℕ → ℕ,
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → ρ G ≤ (f G.cliqueNum : ℤ)) := by rfl

@[simp, grind =]
lemma isBoundedByCliqueNumOn_iff {ρ : FiniteGraphParam} {X : GraphClass} :
    IsBoundedByCliqueNumOn ρ X ↔
      ∃ f : ℕ → ℕ,
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → ρ G ≤ (f G.cliqueNum : ℤ) := by rfl

/-- A graph parameter is bounded by a function of the clique number on `X` if and only if it is
bounded by a monotone function `f : ℕ → ℕ` of the clique number on `X`. -/
theorem isBoundedByCliqueNumOn_iff_exists_monotone {ρ : FiniteGraphParam} {X : GraphClass} :
    IsBoundedByCliqueNumOn ρ X ↔
      ∃ f : ℕ → ℕ, Monotone f ∧
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → ρ G ≤ (f G.cliqueNum : ℤ) := by
  constructor
  · rintro ⟨f, hf⟩
    refine ⟨fun w ↦ (Finset.range (w + 1)).sup f, ?_, fun V _ G hG ↦ ?_⟩
    · intro a b hab
      exact Finset.sup_mono (Finset.range_mono (Nat.add_le_add_right hab 1))
    · have hle : f G.cliqueNum ≤ (Finset.range (G.cliqueNum + 1)).sup f :=
        Finset.le_sup (f := f) (Finset.mem_range.mpr (Nat.lt_succ_self G.cliqueNum))
      exact (hf G hG).trans (by exact_mod_cast hle)
  · rintro ⟨f, _, hf⟩
    exact ⟨f, hf⟩

/-- A graph parameter is bounded by a natural-valued function of the clique number on `X` if and
only if it is bounded by a real-valued function `f : ℕ → ℝ` of the clique number on `X`. -/
theorem isBoundedByCliqueNumOn_iff_exists_real_fn {ρ : FiniteGraphParam} {X : GraphClass} :
    IsBoundedByCliqueNumOn ρ X ↔
      ∃ f : ℕ → ℝ,
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → (ρ G : ℝ) ≤ f G.cliqueNum := by
  constructor
  · rintro ⟨f, hf⟩
    exact ⟨fun w ↦ (f w : ℝ), fun V _ G hG ↦ by dsimp; exact_mod_cast hf G hG⟩
  · rintro ⟨f, hf⟩
    refine ⟨fun w ↦ ⌈max (0 : ℝ) (f w)⌉₊, fun V _ G hG ↦ ?_⟩
    have hreal : (ρ G : ℝ) ≤ ((⌈max (0 : ℝ) (f G.cliqueNum)⌉₊ : ℕ) : ℝ) :=
      (hf G hG).trans ((le_max_right 0 (f G.cliqueNum)).trans (Nat.le_ceil _))
    exact_mod_cast hreal

/-- A finite graph parameter `ρ` is **polynomially bounded by the clique number** on a graph class
`X` if there exists a real polynomial `p` with `ρ G ≤ p.eval G.cliqueNum` for every finite graph
`G` in `X`. -/
def IsPolyBoundedByCliqueNumOn (ρ : FiniteGraphParam) (X : GraphClass) : Prop :=
  ∃ p : Polynomial ℝ,
    ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V), X G → (ρ G : ℝ) ≤ p.eval (G.cliqueNum : ℝ)

lemma isPolyBoundedByCliqueNumOn_def (ρ : FiniteGraphParam) (X : GraphClass) :
    IsPolyBoundedByCliqueNumOn ρ X =
      (∃ p : Polynomial ℝ,
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
          X G → (ρ G : ℝ) ≤ p.eval (G.cliqueNum : ℝ)) := by rfl

@[simp, grind =]
lemma isPolyBoundedByCliqueNumOn_iff {ρ : FiniteGraphParam} {X : GraphClass} :
    IsPolyBoundedByCliqueNumOn ρ X ↔
      ∃ p : Polynomial ℝ,
        ∀ ⦃V : Type⦄ [Finite V] (G : SimpleGraph V),
          X G → (ρ G : ℝ) ≤ p.eval (G.cliqueNum : ℝ) := by rfl

/-- Polynomial boundedness by the clique number on `X` implies functional boundedness by the
clique number on `X`. -/
theorem IsPolyBoundedByCliqueNumOn.isBoundedByCliqueNumOn {ρ : FiniteGraphParam} {X : GraphClass}
    (h : IsPolyBoundedByCliqueNumOn ρ X) : IsBoundedByCliqueNumOn ρ X := by
  rcases h with ⟨p, hp⟩
  exact isBoundedByCliqueNumOn_iff_exists_real_fn.mpr ⟨fun w ↦ p.eval (w : ℝ), hp⟩

/-- A finite graph parameter `ρ` is **clique-polynomial** if on every hereditary graph class `X`,
being bounded by an arbitrary function of the clique number implies being bounded by a real
polynomial in the clique number. -/
def IsCliquePolynomial (ρ : FiniteGraphParam) : Prop :=
  ∀ ⦃X : GraphClass⦄,
    IsHereditaryGraphClass X → IsBoundedByCliqueNumOn ρ X → IsPolyBoundedByCliqueNumOn ρ X

lemma isCliquePolynomial_def (ρ : FiniteGraphParam) :
    IsCliquePolynomial ρ =
      (∀ ⦃X : GraphClass⦄,
        IsHereditaryGraphClass X → IsBoundedByCliqueNumOn ρ X →
          IsPolyBoundedByCliqueNumOn ρ X) := by rfl

@[simp, grind =]
lemma isCliquePolynomial_iff {ρ : FiniteGraphParam} :
    IsCliquePolynomial ρ ↔
      ∀ ⦃X : GraphClass⦄,
        IsHereditaryGraphClass X → IsBoundedByCliqueNumOn ρ X →
          IsPolyBoundedByCliqueNumOn ρ X := by rfl

/-- The clique number itself is a clique-polynomial graph parameter, witnessed by the linear
monomial `Polynomial.X`. -/
theorem isCliquePolynomial_cliqueNum :
    IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ G ↦ G.cliqueNum) := by
  intro X _ _
  refine ⟨Polynomial.X, fun V _ G _ ↦ ?_⟩
  simp

/-! ### 3. Hajebi's Polynomial Pathwidth Preprint Hypothesis -/

/-- **Hajebi's polynomial pathwidth hypothesis** (Sepehr Hajebi,
"Polynomial bounds for pathwidth", `arXiv:2510.19120`, 2025): pathwidth is a clique-polynomial
graph parameter, i.e., every hereditary graph class on which pathwidth is bounded by a function
of the clique number admits a polynomial upper bound on pathwidth in terms of the clique
number. -/
def HajebiPolynomialPathwidthHypothesis : Prop :=
  IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth)

lemma hajebiPolynomialPathwidthHypothesis_def :
    HajebiPolynomialPathwidthHypothesis =
      IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth) := by rfl

@[simp, grind =]
lemma hajebiPolynomialPathwidthHypothesis_iff :
    HajebiPolynomialPathwidthHypothesis ↔
      IsCliquePolynomial (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth) := by rfl

/-! ### 4. Pathwidth of Balanced Bicliques and Unconditional Sharpness Witnesses -/

private lemma le_width_of_complete_between_bags {V : Type*} {G : SimpleGraph V} {r k m : ℕ}
    {X : Fin r → Set V} (hX : G.IsPathDecompositionOfWidthLe X k) (hm : 1 ≤ m)
    {f g : Fin m → V} (hf : Function.Injective f) (hdisj : ∀ a b, f a ≠ g b)
    (hadj : ∀ a b, G.Adj (f a) (g b))
    (first : V → Fin r) (hfirst_mem : ∀ v, v ∈ X (first v))
    (hfirst_min : ∀ v j, v ∈ X j → first v ≤ j)
    (hle : Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (first ∘ f) ≤
      Finset.univ.sup' ⟨⟨0, hm⟩, Finset.mem_univ _⟩ (first ∘ g)) :
    m ≤ k := by
  have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
  obtain ⟨b, _, hb⟩ := Finset.exists_mem_eq_sup' hne (first ∘ g)
  let iStar : Fin r := first (g b)
  have hsub : Set.range f ∪ {g b} ⊆ X iStar := by
    rintro v (⟨a, rfl⟩ | rfl)
    · obtain ⟨j, hjf, hjg⟩ := hX.1.exists_bag_of_adj (hadj a b)
      have h1 : first (f a) ≤ iStar :=
        (Finset.le_sup' (f := first ∘ f) (Finset.mem_univ a)).trans (hle.trans hb.le)
      have h2 : iStar ≤ j := hfirst_min (g b) j hjg
      exact hX.1.inter_subset_of_le h1 h2 ⟨hfirst_mem (f a), hjf⟩
    · exact hfirst_mem (g b)
  have hd : Disjoint (Set.range f) {g b} := by
    rw [Set.disjoint_singleton_right]
    rintro ⟨a, ha⟩
    exact hdisj a b ha
  have hcard : m + 1 ≤ (X iStar).ncard := by
    have hunion : (Set.range f ∪ {g b}).ncard = m + 1 := by
      rw [Set.ncard_union_eq hd (Set.finite_range f) (Set.finite_singleton _),
        Set.ncard_range_of_injective hf, Nat.card_fin, Set.ncard_singleton]
    exact hunion ▸ Set.ncard_le_ncard hsub (hX.2 iStar).1
  exact Nat.le_of_succ_le_succ (hcard.trans (hX.2 iStar).2)

/-- The pathwidth of the balanced complete bipartite graph `K_{m,m}` (`1 ≤ m`) equals `m`. -/
@[simp]
theorem pathwidth_completeBipartiteGraph_self {m : ℕ} (hm : 1 ≤ m) :
    (completeBipartiteGraph (Fin m) (Fin m)).pathwidth = m := by
  let K := completeBipartiteGraph (Fin m) (Fin m)
  apply le_antisymm
  · rw [pathwidth_le_iff, hasPathwidthLe_iff]
    let X : Fin m → Set (Fin m ⊕ Fin m) := fun b ↦ Set.range Sum.inl ∪ {Sum.inr b}
    refine ⟨m, X, isPathDecompositionOfWidthLe_iff.mpr ⟨isPathDecomposition_iff.mpr ?_, ?_⟩⟩
    · refine ⟨hm, ?_, ?_, ?_⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases v with a | b
        · exact ⟨⟨0, hm⟩, Or.inl ⟨a, rfl⟩⟩
        · exact ⟨b, Or.inr rfl⟩
      · intro u v huv
        rw [completeBipartiteGraph_adj] at huv
        rcases u with a | b <;> rcases v with a' | b' <;> simp at huv
        · exact ⟨b', Or.inl ⟨a, rfl⟩, Or.inr rfl⟩
        · exact ⟨b, Or.inr rfl, Or.inl ⟨a', rfl⟩⟩
      · intro i j l hij hjl v hv
        rcases hv.1 with ⟨a, rfl⟩ | rfl
        · exact Or.inl ⟨a, rfl⟩
        · rcases hv.2 with ⟨a, ha⟩ | hEq
          · cases ha
          · have hijl : i = l := Sum.inr.inj hEq
            have hji : j = i := le_antisymm (hjl.trans_eq hijl.symm) hij
            exact hji ▸ Or.inr rfl
    · intro b
      refine ⟨Set.toFinite _, ?_⟩
      calc
        (X b).ncard ≤ (Set.range (Sum.inl : Fin m → Fin m ⊕ Fin m)).ncard +
            Set.ncard ({(Sum.inr b : Fin m ⊕ Fin m)} : Set (Fin m ⊕ Fin m)) :=
          Set.ncard_union_le _ _
        _ = m + 1 := by
          rw [Set.ncard_range_of_injective Sum.inl_injective, Nat.card_fin, Set.ncard_singleton]
  · classical
    obtain ⟨r, X, hX⟩ := hasPathwidthLe_iff.mp (hasPathwidthLe_pathwidth K)
    have hbags : ∀ v : Fin m ⊕ Fin m,
        (Finset.univ.filter fun i : Fin r ↦ v ∈ X i).Nonempty := by
      intro v
      obtain ⟨i, hi⟩ := hX.1.exists_mem_of_vertex v
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let first : Fin m ⊕ Fin m → Fin r :=
      fun v ↦ (Finset.univ.filter fun i : Fin r ↦ v ∈ X i).min' (hbags v)
    have hfirst_mem : ∀ v, v ∈ X (first v) :=
      fun v ↦ (Finset.mem_filter.mp (Finset.min'_mem _ (hbags v))).2
    have hfirst_min : ∀ v j, v ∈ X j → first v ≤ j :=
      fun v j hj ↦ Finset.min'_le _ j (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩)
    have hne : (Finset.univ : Finset (Fin m)).Nonempty := ⟨⟨0, hm⟩, Finset.mem_univ _⟩
    rcases le_total (Finset.univ.sup' hne (first ∘ Sum.inl))
        (Finset.univ.sup' hne (first ∘ Sum.inr)) with hLR | hRL
    · exact le_width_of_complete_between_bags hX hm Sum.inl_injective
        (fun _ _ ↦ Sum.inl_ne_inr) (fun a b ↦ by simp [K]) first hfirst_mem hfirst_min hLR
    · exact le_width_of_complete_between_bags hX hm Sum.inr_injective
        (fun _ _ ↦ Sum.inr_ne_inl) (fun a b ↦ by simp [K]) first hfirst_mem hfirst_min hRL

private lemma adj_trans_of_isInducedSubgraphFree_pathGraph_three {V : Type*} {G : SimpleGraph V}
    (h : G.IsInducedSubgraphFree (pathGraph 3)) {u v w : V}
    (huv : G.Adj u v) (hvw : G.Adj v w) (huw : u ≠ w) : G.Adj u w := by
  by_contra hnadj
  have hnadj' : ¬ G.Adj w u := fun hwu ↦ hnadj hwu.symm
  have huv_ne : u ≠ v := huv.ne
  have hvw_ne : v ≠ w := hvw.ne
  let f : Fin 3 → V := ![u, v, w]
  have hf_inj : Function.Injective f := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      simp [f, huv_ne, huv_ne.symm, huw, huw.symm, hvw_ne, hvw_ne.symm] at hij ⊢
  have hf_emb : pathGraph 3 ↪g G :=
    { toEmbedding := ⟨f, hf_inj⟩
      map_rel_iff' := by
        intro i j
        fin_cases i <;> fin_cases j <;>
          simp [f, pathGraph_adj, huv, huv.symm, hvw, hvw.symm, hnadj, hnadj'] }
  exact ((isInducedSubgraphFree_iff G (pathGraph 3)).mp h).false hf_emb

private lemma adj_of_reachable_of_isInducedSubgraphFree_pathGraph_three {V : Type*}
    {G : SimpleGraph V} (h : G.IsInducedSubgraphFree (pathGraph 3)) {u v : V}
    (hr : G.Reachable u v) (hne : u ≠ v) : G.Adj u v := by
  rcases hr with ⟨p⟩
  induction p with
  | nil => exact absurd rfl hne
  | @cons a b c hab q ih =>
    by_cases hbc : b = c
    · exact hbc ▸ hab
    · exact adj_trans_of_isInducedSubgraphFree_pathGraph_three h hab (ih hbc) hne

/-- Every finite `pathGraph 3`-free simple graph satisfies `G.pathwidth ≤ G.cliqueNum`. -/
theorem pathwidth_le_cliqueNum_of_isInducedSubgraphFree_pathGraph_three {V : Type*} [Finite V]
    {G : SimpleGraph V} (h : G.IsInducedSubgraphFree (pathGraph 3)) :
    G.pathwidth ≤ G.cliqueNum := by
  classical
  rcases isEmpty_or_nonempty V with hEmpty | hNonempty
  · exact (G.pathwidth_le_natCard_sub_one.trans (by simp)).trans (Nat.zero_le _)
  · let _ : Fintype V := Fintype.ofFinite V
    have hfinCC : Finite G.ConnectedComponent :=
      Finite.of_surjective G.connectedComponentMk Quot.exists_rep
    obtain ⟨r, ⟨e⟩⟩ := Finite.exists_equiv_fin G.ConnectedComponent
    have hr : 1 ≤ r := by
      obtain ⟨v₀⟩ := hNonempty
      exact (e (G.connectedComponentMk v₀)).pos
    let X : Fin r → Set V := fun i ↦ (e.symm i).supp
    have hpw : G.HasPathwidthLe (G.cliqueNum - 1) := by
      refine hasPathwidthLe_iff.mpr ⟨r, X, isPathDecompositionOfWidthLe_iff.mpr
        ⟨isPathDecomposition_iff.mpr ⟨hr, ?_, ?_, ?_⟩, ?_⟩⟩
      · ext v
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        exact ⟨e (G.connectedComponentMk v), by simp [X]⟩
      · intro u v huv
        refine ⟨e (G.connectedComponentMk u), by simp [X], ?_⟩
        change G.connectedComponentMk v = e.symm (e (G.connectedComponentMk u))
        rw [Equiv.symm_apply_apply]
        exact (ConnectedComponent.connectedComponentMk_eq_of_adj huv).symm
      · intro i j l hij hjl v hv
        have hi : G.connectedComponentMk v = e.symm i := hv.1
        have hl : G.connectedComponentMk v = e.symm l := hv.2
        have hijl : i = l := e.symm.injective (hi.symm.trans hl)
        have hji : j = i := le_antisymm (hjl.trans_eq hijl.symm) hij
        exact hji ▸ hv.1
      · intro i
        refine ⟨Set.toFinite _, ?_⟩
        let S : Finset V := (X i).toFinset
        have hclique : G.IsClique (S : Set V) := by
          intro u hu v hv hne
          have hreach : G.Reachable u v := by
            have hu' : G.connectedComponentMk u = e.symm i := Set.mem_toFinset.mp hu
            have hv' : G.connectedComponentMk v = e.symm i := Set.mem_toFinset.mp hv
            exact ConnectedComponent.exact (hu'.trans hv'.symm)
          exact adj_of_reachable_of_isInducedSubgraphFree_pathGraph_three h hreach hne
        have hcard : (X i).ncard ≤ G.cliqueNum := by
          rw [Set.ncard_eq_toFinset_card' (X i)]
          exact hclique.card_le_cliqueNum
        have hpos : 0 < G.cliqueNum := Nat.pos_of_ne_zero G.cliqueNum_ne_zero_of_finite
        omega
    exact (pathwidth_le_iff.mpr hpw).trans (Nat.sub_le _ _)

private lemma cliqueNum_completeBipartiteGraph_le_two {α β : Type*} :
    (completeBipartiteGraph α β).cliqueNum ≤ 2 := by
  obtain ⟨s, hs⟩ := (completeBipartiteGraph α β).exists_isNClique_cliqueNum
  rw [← hs.card_eq]
  by_contra hgt
  have h2lt : 2 < s.card := Nat.lt_of_not_ge hgt
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.mp h2lt
  have hadj_xy := hs.isClique hx hy hxy
  have hadj_xz := hs.isClique hx hz hxz
  have hadj_yz := hs.isClique hy hz hyz
  rcases x with x | x <;> rcases y with y | y <;> rcases z with z | z <;>
    simp [completeBipartiteGraph_adj] at hadj_xy hadj_xz hadj_yz

private def bicliqueCliqueWitness (k : ℕ) :
    SimpleGraph ((Fin (2 ^ k) ⊕ Fin (2 ^ k)) ⊕ Fin k) :=
  completeBipartiteGraph (Fin (2 ^ k)) (Fin (2 ^ k)) ⊕g completeGraph (Fin k)

private lemma cliqueNum_bicliqueCliqueWitness {k : ℕ} (hk : 3 ≤ k) :
    (bicliqueCliqueWitness k).cliqueNum = k := by
  rw [bicliqueCliqueWitness, cliqueNum_sum]
  have hK : (completeGraph (Fin k)).cliqueNum = k := by
    change (⊤ : SimpleGraph (Fin k)).cliqueNum = k
    rw [cliqueNum_top, Nat.card_fin]
  rw [hK]
  exact max_eq_right (cliqueNum_completeBipartiteGraph_le_two.trans (by omega))

private lemma pathwidth_bicliqueCliqueWitness (k : ℕ) :
    (bicliqueCliqueWitness k).pathwidth = 2 ^ k := by
  rw [bicliqueCliqueWitness, pathwidth_sum,
    pathwidth_completeBipartiteGraph_self Nat.one_le_two_pow, pathwidth_completeGraph_fin]
  have hle : k - 1 ≤ 2 ^ k := (Nat.sub_le k 1).trans k.lt_two_pow_self.le
  exact max_eq_left hle

private lemma two_mul_sq_lt_two_pow_two_mul : ∀ {c : ℕ}, 1 ≤ c → 2 * c * c < 2 ^ (2 * c)
  | 0, hc => by omega
  | 1, _ => by decide
  | 2, _ => by decide
  | c + 3, _ => by
    have ih : 2 * (c + 2) * (c + 2) < 2 ^ (2 * (c + 2)) :=
      two_mul_sq_lt_two_pow_two_mul (by omega)
    have hquad : 2 * (c + 3) * (c + 3) ≤ 4 * (2 * (c + 2) * (c + 2)) := by nlinarith
    have hpow : 2 ^ (2 * (c + 3)) = 4 * 2 ^ (2 * (c + 2)) := by
      have hexp : 2 * (c + 3) = 2 * (c + 2) + 2 := by omega
      rw [hexp, Nat.pow_add]
      omega
    omega

/-- There exists an isomorphism-closed graph class `X` that is **not** hereditary on which
pathwidth is bounded by an exponential function of the clique number yet is not polynomially
bounded by the clique number. -/
theorem exists_isGraphClass_not_isHereditary_pathwidth_not_polyBounded :
    ∃ X : GraphClass, IsGraphClass X ∧ ¬ IsHereditaryGraphClass X ∧
      IsBoundedByCliqueNumOn (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth) X ∧
      ¬ IsPolyBoundedByCliqueNumOn (natGraphParam fun ⦃_⦄ _ G ↦ G.pathwidth) X := by
  let X : GraphClass :=
    fun ⦃_⦄ G ↦ ∃ k : ℕ, 3 ≤ k ∧ Nonempty (G ≃g bicliqueCliqueWitness k)
  refine ⟨X, ?_, ?_, ?_, ?_⟩
  · intro V W G H e ⟨k, hk, ⟨eG⟩⟩
    exact ⟨k, hk, ⟨e.symm.trans eG⟩⟩
  · intro hHer
    have hmem : X (bicliqueCliqueWitness 3) := ⟨3, le_rfl, ⟨Iso.refl⟩⟩
    let s : Set ((Fin (2 ^ 3) ⊕ Fin (2 ^ 3)) ⊕ Fin 3) := ∅
    obtain ⟨k, hk, ⟨e⟩⟩ := hHer.induce (bicliqueCliqueWitness 3) s hmem
    have _ : IsEmpty ↥s := by simp [s]
    have h0 : ((bicliqueCliqueWitness 3).induce s).cliqueNum = 0 :=
      ((bicliqueCliqueWitness 3).induce s).cliqueNum_of_isEmpty
    have hk_eq : ((bicliqueCliqueWitness 3).induce s).cliqueNum = k :=
      (cliqueNum_congr e).trans (cliqueNum_bicliqueCliqueWitness hk)
    omega
  · refine ⟨fun w ↦ 2 ^ w, fun V _ G ⟨k, hk, ⟨e⟩⟩ ↦ ?_⟩
    have hpw : G.pathwidth = 2 ^ k :=
      e.pathwidth_eq.trans (pathwidth_bicliqueCliqueWitness k)
    have hcl : G.cliqueNum = k :=
      (cliqueNum_congr e).trans (cliqueNum_bicliqueCliqueWitness hk)
    simp [hpw, hcl]
  · rintro ⟨p, hp⟩
    obtain ⟨c, hc, hpow⟩ := Polynomial.exists_nat_pow_ge_eval_of_two_le p
    let k : ℕ := 2 ^ (2 * c)
    have hk4 : 4 ≤ k := by
      have h2c : 2 ≤ 2 * c := by omega
      exact Nat.pow_le_pow_right (by decide : 1 ≤ 2) h2c
    have hk3 : 3 ≤ k := by omega
    have hk2 : 2 ≤ k := by omega
    have hX : X (bicliqueCliqueWitness k) := ⟨k, hk3, ⟨Iso.refl⟩⟩
    have heval := hp (bicliqueCliqueWitness k) hX
    rw [natGraphParam_apply, pathwidth_bicliqueCliqueWitness k,
      cliqueNum_bicliqueCliqueWitness hk3] at heval
    have hle_real : ((2 ^ k : ℕ) : ℝ) ≤ ((k ^ c : ℕ) : ℝ) := by
      have heval' : ((2 ^ k : ℕ) : ℝ) ≤ p.eval (k : ℝ) := by exact_mod_cast heval
      exact heval'.trans (hpow k hk2)
    have hle_nat : 2 ^ k ≤ k ^ c := by exact_mod_cast hle_real
    have hpow_eq : k ^ c = 2 ^ (2 * c * c) := by
      dsimp [k]
      rw [← Nat.pow_mul]
    rw [hpow_eq] at hle_nat
    have hk_le : k ≤ 2 * c * c := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hle_nat
    exact (two_mul_sq_lt_two_pow_two_mul hc).not_ge hk_le

end SimpleGraph
