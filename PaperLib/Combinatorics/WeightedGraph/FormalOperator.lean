/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Topology.Algebra.InfiniteSum.Real

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Locally Summable Weighted Graphs, Formal Schrödinger Operators, and Ground State Transform

This module develops the formal operator and quadratic-form calculus on general locally summable
weighted graphs $(X, b)$, without assuming local finiteness. A graph weight is modeled directly by
a bare function $b : X \to X \to \mathbb{R}$ satisfying `WeightedGraph.IsGraphWeight`, with
associated combinatorial support graph `WeightedGraph.supportGraph` and formal domain
$F(X) = \{f : X \to \mathbb{R} \mid \forall x,\, \sum_y b(x, y) |f(y)| < \infty\}$.

## Main declarations

- **Weighted graph predicates and bridges**: `WeightedGraph.IsGraphWeight`,
  `WeightedGraph.supportGraph`, `WeightedGraph.simpleGraphWeight`,
  `WeightedGraph.isGraphWeight_simpleGraphWeight`, `WeightedGraph.supportGraph_simpleGraphWeight`,
  `WeightedGraph.weightedDegree`, `WeightedGraph.exists_isGraphWeight_nat`,
  `WeightedGraph.exists_not_isGraphWeight_fin2`.
- **Formal domain $F(X)$**: `WeightedGraph.InFormalDomain`, `WeightedGraph.inFormalDomain_of_bdd`,
  `WeightedGraph.inFormalDomain_finsupp`, `WeightedGraph.inFormalDomain_of_locallyFinite`,
  `WeightedGraph.inFormalDomain_sqrt`, `WeightedGraph.inFormalDomain_sqrt_mul`,
  `WeightedGraph.exists_inFormalDomain_and_not_nat`.
- **Formal Laplacian and Schrödinger operators**: `WeightedGraph.formalLaplacian`,
  `WeightedGraph.formalSchrodinger`, `WeightedGraph.summable_edge_diff`,
  `WeightedGraph.formalLaplacian_eq_deg_mul_sub`,
  `WeightedGraph.formalLaplacian_simpleGraphWeight_eq`.
- **Bilinear, quadratic, and extended forms**: `WeightedGraph.schrodingerBilin`,
  `WeightedGraph.schrodingerForm`, `WeightedGraph.extSchrodingerForm`,
  `WeightedGraph.schrodingerBilin_eq_polarization`, `WeightedGraph.schrodingerForm_mapRange_le`,
  `WeightedGraph.schrodingerForm_abs_le`, `WeightedGraph.schrodingerForm_min_const_le`,
  `WeightedGraph.extSchrodingerForm_coe_finsupp`, `WeightedGraph.extSchrodingerForm_le_liminf`.
- **Green's formula**: `WeightedGraph.green_formula`, `WeightedGraph.green_formula_finsupp`.
- **Ground state transform**: `WeightedGraph.gstWeight`, `WeightedGraph.gstPotential`,
  `WeightedGraph.isGraphWeight_gstWeight`, `WeightedGraph.supportGraph_gstWeight`,
  `WeightedGraph.inFormalDomain_div_gstWeight_iff`, `WeightedGraph.formalSchrodinger_gstWeight`,
  `WeightedGraph.finsuppDiv`, `WeightedGraph.finsuppMul`, `WeightedGraph.ground_state_transform`,
  `WeightedGraph.ground_state_transform_conjugated`,
  `WeightedGraph.schrodingerForm_nonneg_of_superharmonic`.
- **Discrete Harnack strict positivity**: `WeightedGraph.pos_of_superharmonic_of_connected`.

## References

- S. Haeseler and M. Keller, *Generalized solutions and spectrum for Dirichlet forms on graphs*,
  in *Random Walks, Boundaries and Spectra*, Progr. Probab. 64, Birkhäuser, 2011, 181–199.
- M. Keller, Y. Pinchover, and F. Pogorzelski, *Optimal Hardy inequalities for Schrödinger
  operators on graphs*, Comm. Math. Phys. 358 (2018), 767–790.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
-/

@[expose] public section

open scoped ENNReal

namespace WeightedGraph

/-! ### Locally Summable Graph Weights and Support Graphs -/

section GraphWeight

variable {X : Type*}

/-- A function $b : X \to X \to \mathbb{R}$ is a locally summable graph weight if it is
nonnegative, symmetric, vanishes on the diagonal, and is summable in the second variable at every
vertex $x \in X$. -/
def IsGraphWeight (b : X → X → ℝ) : Prop :=
  (∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ (∀ x, b x x = 0) ∧ ∀ x, Summable (b x)

lemma isGraphWeight_def (b : X → X → ℝ) :
    IsGraphWeight b =
      ((∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ (∀ x, b x x = 0) ∧ ∀ x, Summable (b x)) :=
  rfl

@[simp, grind =] lemma isGraphWeight_iff (b : X → X → ℝ) :
    IsGraphWeight b ↔
      (∀ x y, 0 ≤ b x y) ∧ (∀ x y, b x y = b y x) ∧ (∀ x, b x x = 0) ∧ ∀ x, Summable (b x) :=
  Iff.rfl

lemma IsGraphWeight.nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (x y : X) : 0 ≤ b x y := hb.1 x y

lemma IsGraphWeight.symm {b : X → X → ℝ} (hb : IsGraphWeight b) (x y : X) : b x y = b y x :=
  hb.2.1 x y

lemma IsGraphWeight.diag {b : X → X → ℝ} (hb : IsGraphWeight b) (x : X) : b x x = 0 := hb.2.2.1 x

lemma IsGraphWeight.summable {b : X → X → ℝ} (hb : IsGraphWeight b) (x : X) : Summable (b x) :=
  hb.2.2.2 x

/-- The combinatorial support graph of a locally summable graph weight $b$, with vertices $X$ and
edges $\{x, y\}$ whenever $b(x, y) > 0$. -/
def supportGraph (b : X → X → ℝ) (hb : IsGraphWeight b) : SimpleGraph X where
  Adj x y := 0 < b x y
  symm := ⟨fun _ _ h ↦ by rw [hb.symm]; exact h⟩
  loopless := ⟨fun x h ↦ by rw [hb.diag] at h; exact lt_irrefl 0 h⟩

@[simp, grind =] lemma supportGraph_adj (b : X → X → ℝ) (hb : IsGraphWeight b) (x y : X) :
    (supportGraph b hb).Adj x y ↔ 0 < b x y := Iff.rfl

/-- The canonical $\{0, 1\}$-valued edge weight associated with a simple graph $G$. -/
noncomputable def simpleGraphWeight (G : SimpleGraph X) (x y : X) : ℝ := by
  classical exact if G.Adj x y then 1 else 0

lemma simpleGraphWeight_def (G : SimpleGraph X) (x y : X) :
    simpleGraphWeight G x y = by classical exact if G.Adj x y then 1 else 0 := rfl

lemma simpleGraphWeight_eq_ite (G : SimpleGraph X) [DecidableRel G.Adj] (x y : X) :
    simpleGraphWeight G x y = if G.Adj x y then 1 else 0 := by
  classical rw [simpleGraphWeight_def]; split_ifs <;> rfl

@[simp, grind =] lemma simpleGraphWeight_of_adj {G : SimpleGraph X} {x y : X} (h : G.Adj x y) :
    simpleGraphWeight G x y = 1 := by classical simp [simpleGraphWeight_eq_ite, h]

@[simp, grind =] lemma simpleGraphWeight_of_not_adj {G : SimpleGraph X} {x y : X}
    (h : ¬ G.Adj x y) : simpleGraphWeight G x y = 0 := by
  classical simp [simpleGraphWeight_eq_ite, h]

/-- Every locally finite simple graph induces a locally summable graph weight via its
$\{0, 1\}$-valued adjacency indicator. -/
theorem isGraphWeight_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] :
    IsGraphWeight (simpleGraphWeight G) := by
  classical
  refine ⟨fun x y ↦ ?_, fun x y ↦ ?_, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [simpleGraphWeight_eq_ite]; split_ifs <;> norm_num
  · rw [simpleGraphWeight_eq_ite, simpleGraphWeight_eq_ite, G.adj_comm]
  · exact simpleGraphWeight_of_not_adj (G.loopless.irrefl x)
  · refine summable_of_ne_finset_zero (s := G.neighborFinset x) fun y hy ↦ ?_
    exact simpleGraphWeight_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h))

/-- The support graph of `simpleGraphWeight G` recovers `G`. -/
theorem supportGraph_simpleGraphWeight (G : SimpleGraph X) [G.LocallyFinite] :
    supportGraph (simpleGraphWeight G) (isGraphWeight_simpleGraphWeight G) = G := by
  ext x y; rw [supportGraph_adj]; by_cases h : G.Adj x y <;> simp [h]

/-- The weighted vertex degree $\deg_b(x) = \sum_{y \in X} b(x, y)$. -/
noncomputable def weightedDegree (b : X → X → ℝ) (x : X) : ℝ := ∑' y, b x y

lemma weightedDegree_def (b : X → X → ℝ) (x : X) : weightedDegree b x = ∑' y, b x y := rfl

lemma weightedDegree_nonneg {b : X → X → ℝ} (hb : IsGraphWeight b) (x : X) :
    0 ≤ weightedDegree b x := tsum_nonneg (hb.nonneg x)

/-- Nontrivial positive witness for `IsGraphWeight`: nearest-neighbor unit weight on
$\mathbb{N}$. -/
theorem exists_isGraphWeight_nat : ∃ b : ℕ → ℕ → ℝ, IsGraphWeight b ∧ b 0 1 = 1 := by
  refine ⟨fun m n ↦ if m + 1 = n ∨ n + 1 = m then 1 else 0, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · intro m n; dsimp only; split_ifs <;> norm_num
  · intro m n; simp only [or_comm]
  · intro m; simp
  · intro m
    refine summable_of_ne_finset_zero (s := {m - 1, m + 1}) fun n hn ↦ ?_
    have hnot : ¬ (m + 1 = n ∨ n + 1 = m) := by rintro (h | h) <;> apply hn <;> simp <;> omega
    dsimp only; simp [hnot]
  · simp

/-- Nontrivial negative witness for `IsGraphWeight`: an asymmetric weight on `Fin 2`. -/
theorem exists_not_isGraphWeight_fin2 : ∃ b : Fin 2 → Fin 2 → ℝ, ¬ IsGraphWeight b := by
  refine ⟨fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0, fun hb ↦ ?_⟩
  have h := hb.symm 0 1; norm_num at h

end GraphWeight

/-! ### Formal Domain $F(X)$ -/

section FormalDomain

variable {X : Type*} {b : X → X → ℝ}

/-- The formal domain $F(X)$ of a graph weight $b$, consisting of all functions
$f : X \to \mathbb{R}$ satisfying $\sum_{y \in X} b(x, y) |f(y)| < \infty$ at every vertex
$x \in X$. -/
def InFormalDomain (b : X → X → ℝ) (f : X → ℝ) : Prop :=
  ∀ x, Summable (fun y ↦ b x y * |f y|)

lemma inFormalDomain_def (b : X → X → ℝ) (f : X → ℝ) :
    InFormalDomain b f = ∀ x, Summable (fun y ↦ b x y * |f y|) := rfl

@[simp, grind =] lemma inFormalDomain_iff (b : X → X → ℝ) (f : X → ℝ) :
    InFormalDomain b f ↔ ∀ x, Summable (fun y ↦ b x y * |f y|) := Iff.rfl

lemma inFormalDomain_zero : InFormalDomain b 0 := by
  intro x; simp only [Pi.zero_apply, abs_zero, mul_zero]; exact summable_zero

/-- Every uniformly bounded function lies in the formal domain $F(X)$ of a graph weight. -/
theorem inFormalDomain_of_bdd (hb : IsGraphWeight b) {f : X → ℝ} {C : ℝ}
    (hf : ∀ x, |f x| ≤ C) : InFormalDomain b f := fun x ↦
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (abs_nonneg _))
    (fun y ↦ mul_le_mul_of_nonneg_left (hf y) (hb.nonneg x y)) ((hb.summable x).mul_right C)

lemma inFormalDomain_const (hb : IsGraphWeight b) (c : ℝ) : InFormalDomain b (fun _ ↦ c) :=
  inFormalDomain_of_bdd hb (C := |c|) (fun _ ↦ le_rfl)

/-- Every finitely supported function $C_c(X)$ lies in the formal domain $F(X)$. -/
theorem inFormalDomain_finsupp (b : X → X → ℝ) (φ : X →₀ ℝ) : InFormalDomain b φ := fun _ ↦
  summable_of_ne_finset_zero (s := φ.support) fun y hy ↦ by
    rw [Finsupp.notMem_support_iff.mp hy, abs_zero, mul_zero]

/-- On a locally finite graph weight, every function $f : X \to \mathbb{R}$ lies in $F(X)$. -/
theorem inFormalDomain_of_locallyFinite (hfin : ∀ x, {y | b x y ≠ 0}.Finite) (f : X → ℝ) :
    InFormalDomain b f := fun x ↦
  summable_of_ne_finset_zero (s := (hfin x).toFinset) fun y hy ↦ by
    have h0 : b x y = 0 := by by_contra hne; exact hy ((hfin x).mem_toFinset.mpr hne)
    rw [h0, zero_mul]

lemma inFormalDomain_add (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) : InFormalDomain b (f + g) := fun x ↦
  Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (abs_nonneg _)) (fun y ↦
    calc b x y * |f y + g y| ≤ b x y * (|f y| + |g y|) :=
          mul_le_mul_of_nonneg_left (abs_add_le _ _) (hb.nonneg x y)
      _ = b x y * |f y| + b x y * |g y| := mul_add _ _ _) ((hf x).add (hg x))

lemma inFormalDomain_neg {f : X → ℝ} (hf : InFormalDomain b f) : InFormalDomain b (-f) := fun x ↦
  (hf x).congr fun _ ↦ by simp

lemma inFormalDomain_sub (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) : InFormalDomain b (f - g) := by
  rw [sub_eq_add_neg]; exact inFormalDomain_add hb hf (inFormalDomain_neg hg)

lemma inFormalDomain_smul (c : ℝ) {f : X → ℝ} (hf : InFormalDomain b f) :
    InFormalDomain b (c • f) := fun x ↦
  ((hf x).mul_left |c|).congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul, abs_mul]; ring

lemma inFormalDomain_abs {f : X → ℝ} (hf : InFormalDomain b f) :
    InFormalDomain b (fun y ↦ |f y|) := fun x ↦ (hf x).congr fun _ ↦ by rw [abs_abs]

/-- If $f \in F(X)$ is nonnegative, then $\sqrt{f} \in F(X)$ via $\sqrt{t} \le 1 + t$. -/
theorem inFormalDomain_sqrt (hb : IsGraphWeight b) {f : X → ℝ}
    (hf : InFormalDomain b f) (hf0 : ∀ y, 0 ≤ f y) :
    InFormalDomain b (fun y ↦ Real.sqrt (f y)) := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (abs_nonneg _))
    (fun y ↦ ?_) ((hb.summable x).add (hf x))
  have hsq : Real.sqrt (f y) ≤ 1 + f y := by
    nlinarith [Real.sq_sqrt (hf0 y), Real.sqrt_nonneg (f y)]
  calc b x y * |Real.sqrt (f y)| = b x y * Real.sqrt (f y) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ b x y * (1 + f y) := mul_le_mul_of_nonneg_left hsq (hb.nonneg x y)
    _ = b x y + b x y * |f y| := by rw [abs_of_nonneg (hf0 y)]; ring

/-- If $f, g \in F(X)$ are nonnegative, then $\sqrt{f g} \in F(X)$ via AM-GM
$\sqrt{a b} \le (a + b) / 2$. -/
theorem inFormalDomain_sqrt_mul (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g)
    (hf0 : ∀ y, 0 ≤ f y) (hg0 : ∀ y, 0 ≤ g y) :
    InFormalDomain b (fun y ↦ Real.sqrt (f y * g y)) := fun x ↦ by
  refine Summable.of_nonneg_of_le (fun y ↦ mul_nonneg (hb.nonneg x y) (abs_nonneg _))
    (fun y ↦ ?_) (((hf x).add (hg x)).mul_left (1 / 2))
  have hamgm : Real.sqrt (f y * g y) ≤ (1 / 2) * (f y + g y) := by
    have hsq : (Real.sqrt (f y * g y)) ^ 2 ≤ ((1 / 2) * (f y + g y)) ^ 2 := by
      rw [Real.sq_sqrt (mul_nonneg (hf0 y) (hg0 y))]; nlinarith [sq_nonneg (f y - g y)]
    nlinarith [Real.sqrt_nonneg (f y * g y), hf0 y, hg0 y]
  calc b x y * |Real.sqrt (f y * g y)| = b x y * Real.sqrt (f y * g y) := by
        rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    _ ≤ b x y * ((1 / 2) * (f y + g y)) := mul_le_mul_of_nonneg_left hamgm (hb.nonneg x y)
    _ = (1 / 2) * (b x y * |f y| + b x y * |g y|) := by
        rw [abs_of_nonneg (hf0 y), abs_of_nonneg (hg0 y)]; ring

/-- Nontrivial positive and negative witnesses for `InFormalDomain` on an infinite star graph on
$\mathbb{N}$ with geometric edge weights $b(0, n) = 2^{-n}$ ($n \ge 1$). -/
theorem exists_inFormalDomain_and_not_nat :
    ∃ (b : ℕ → ℕ → ℝ) (f g : ℕ → ℝ),
      IsGraphWeight b ∧ InFormalDomain b f ∧ ¬ InFormalDomain b g := by
  let b : ℕ → ℕ → ℝ := fun m n ↦
    if m = 0 ∧ 0 < n then (1 / 2 : ℝ) ^ n
    else if n = 0 ∧ 0 < m then (1 / 2 : ℝ) ^ m else 0
  have hb : IsGraphWeight b := by
    refine ⟨fun m n ↦ ?_, fun m n ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩
    · dsimp only [b]; split_ifs <;> positivity
    · dsimp only [b]
      by_cases h1 : m = 0 ∧ 0 < n
      · simp [h1]
      · by_cases h2 : n = 0 ∧ 0 < m
        · simp [h2]
        · simp [h1, h2]
    · have hnot : ¬ (m = 0 ∧ 0 < m) := by omega
      dsimp only [b]; simp [hnot]
    · by_cases hm : m = 0
      · subst hm
        refine Summable.of_nonneg_of_le (fun n ↦ by dsimp only [b]; split_ifs <;> positivity)
          (fun n ↦ ?_) summable_geometric_two
        dsimp only [b]; split_ifs with h1 h2
        · exact le_rfl
        · omega
        · positivity
      · refine summable_of_ne_finset_zero (s := {0}) fun n hn ↦ ?_
        have hn0 : n ≠ 0 := by simpa using hn
        dsimp only [b]; simp [hm, hn0]
  refine ⟨b, fun _ ↦ 1, fun n ↦ (2 : ℝ) ^ n, hb, inFormalDomain_const hb 1, fun hdom ↦ ?_⟩
  have h0 := (hdom 0).tendsto_atTop_zero
  have heq : ∀ n ≥ 1, b 0 n * |(2 : ℝ) ^ n| = 1 := fun n hn ↦ by
    have hpos : 0 < n := by omega
    have hval : b 0 n = (1 / 2 : ℝ) ^ n := by dsimp only [b]; simp [hpos]
    rw [hval, abs_of_nonneg (by positivity), ← mul_pow]; norm_num
  have h1 : Filter.Tendsto (fun n ↦ b 0 n * |(2 : ℝ) ^ n|) Filter.atTop (nhds 1) :=
    tendsto_const_nhds.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ (heq n hn).symm⟩)
  exact one_ne_zero (tendsto_nhds_unique h1 h0)

end FormalDomain

/-! ### Formal Laplacian and Schrödinger Operator -/

section FormalOperators

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- The formal Laplacian $(L_b f)(x) = \sum_{y \in X} b(x, y) (f(x) - f(y))$. -/
noncomputable def formalLaplacian (b : X → X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  ∑' y, b x y * (f x - f y)

lemma formalLaplacian_def (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    formalLaplacian b f x = ∑' y, b x y * (f x - f y) := rfl

/-- The formal Schrödinger operator $(H_{b, q} f)(x) = (L_b f)(x) + q(x) f(x)$. -/
noncomputable def formalSchrodinger (b : X → X → ℝ) (q : X → ℝ) (f : X → ℝ) (x : X) : ℝ :=
  formalLaplacian b f x + q x * f x

lemma formalSchrodinger_def (b : X → X → ℝ) (q : X → ℝ) (f : X → ℝ) (x : X) :
    formalSchrodinger b q f x = formalLaplacian b f x + q x * f x := rfl

lemma summable_edge_mul (hb : IsGraphWeight b) {f : X → ℝ} (hf : InFormalDomain b f) (x : X) :
    Summable (fun y ↦ b x y * f y) :=
  Summable.of_abs ((hf x).congr fun y ↦ by rw [abs_mul, abs_of_nonneg (hb.nonneg x y)])

/-- For $f \in F(X)$, the defining series $y \mapsto b(x, y) (f(x) - f(y))$ is summable at every
vertex $x \in X$. -/
theorem summable_edge_diff (hb : IsGraphWeight b) {f : X → ℝ} (hf : InFormalDomain b f) (x : X) :
    Summable (fun y ↦ b x y * (f x - f y)) :=
  (((hb.summable x).mul_right (f x)).sub (summable_edge_mul hb hf x)).congr fun _ ↦ by ring

/-- Splitting of the formal Laplacian as $\deg_b(x) f(x) - \sum_{y \in X} b(x, y) f(y)$ for
$f \in F(X)$. -/
theorem formalLaplacian_eq_deg_mul_sub (hb : IsGraphWeight b) {f : X → ℝ}
    (hf : InFormalDomain b f) (x : X) :
    formalLaplacian b f x = weightedDegree b x * f x - ∑' y, b x y * f y := by
  rw [formalLaplacian_def, weightedDegree_def, ← tsum_mul_right,
    ← ((hb.summable x).mul_right (f x)).tsum_sub (summable_edge_mul hb hf x)]
  exact tsum_congr fun _ ↦ by ring

@[simp, grind =] lemma formalLaplacian_zero (b : X → X → ℝ) (x : X) :
    formalLaplacian b 0 x = 0 := by simp [formalLaplacian_def]

@[simp] lemma formalLaplacian_const (b : X → X → ℝ) (c : ℝ) (x : X) :
    formalLaplacian b (fun _ ↦ c) x = 0 := by simp [formalLaplacian_def]

lemma formalLaplacian_add (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    formalLaplacian b (f + g) x = formalLaplacian b f x + formalLaplacian b g x := by
  rw [formalLaplacian_def, formalLaplacian_def, formalLaplacian_def,
    ← (summable_edge_diff hb hf x).tsum_add (summable_edge_diff hb hg x)]
  exact tsum_congr fun _ ↦ by simp only [Pi.add_apply]; ring

lemma formalLaplacian_smul (b : X → X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    formalLaplacian b (c • f) x = c * formalLaplacian b f x := by
  rw [formalLaplacian_def, formalLaplacian_def, ← tsum_mul_left]
  exact tsum_congr fun _ ↦ by simp only [Pi.smul_apply, smul_eq_mul]; ring

lemma formalLaplacian_neg (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    formalLaplacian b (-f) x = -formalLaplacian b f x := by
  rw [formalLaplacian_def, formalLaplacian_def, ← tsum_neg]
  exact tsum_congr fun _ ↦ by simp only [Pi.neg_apply]; ring

lemma formalLaplacian_sub (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    formalLaplacian b (f - g) x = formalLaplacian b f x - formalLaplacian b g x := by
  rw [sub_eq_add_neg, formalLaplacian_add hb hf (inFormalDomain_neg hg), formalLaplacian_neg,
    sub_eq_add_neg]

@[simp, grind =] lemma formalSchrodinger_zero (b : X → X → ℝ) (q : X → ℝ) (x : X) :
    formalSchrodinger b q 0 x = 0 := by simp [formalSchrodinger_def]

@[simp, grind =] lemma formalSchrodinger_zero_pot (b : X → X → ℝ) (f : X → ℝ) (x : X) :
    formalSchrodinger b 0 f x = formalLaplacian b f x := by simp [formalSchrodinger_def]

lemma formalSchrodinger_add (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    formalSchrodinger b q (f + g) x = formalSchrodinger b q f x + formalSchrodinger b q g x := by
  simp only [formalSchrodinger_def, formalLaplacian_add hb hf hg, Pi.add_apply]; ring

lemma formalSchrodinger_smul (b : X → X → ℝ) (q : X → ℝ) (c : ℝ) (f : X → ℝ) (x : X) :
    formalSchrodinger b q (c • f) x = c * formalSchrodinger b q f x := by
  simp only [formalSchrodinger_def, formalLaplacian_smul, Pi.smul_apply, smul_eq_mul]; ring

lemma formalSchrodinger_neg (b : X → X → ℝ) (q : X → ℝ) (f : X → ℝ) (x : X) :
    formalSchrodinger b q (-f) x = -formalSchrodinger b q f x := by
  simp only [formalSchrodinger_def, formalLaplacian_neg, Pi.neg_apply]; ring

lemma formalSchrodinger_sub (hb : IsGraphWeight b) {f g : X → ℝ}
    (hf : InFormalDomain b f) (hg : InFormalDomain b g) (x : X) :
    formalSchrodinger b q (f - g) x = formalSchrodinger b q f x - formalSchrodinger b q g x := by
  simp only [formalSchrodinger_def, formalLaplacian_sub hb hf hg, Pi.sub_apply]; ring

/-- For the $\{0, 1\}$-weight of a locally finite simple graph $G$, `formalLaplacian` coincides
with the finite neighbor sum $\sum_{y \sim x} (f(x) - f(y))$. -/
theorem formalLaplacian_simpleGraphWeight_eq (G : SimpleGraph X) [G.LocallyFinite]
    (f : X → ℝ) (x : X) :
    formalLaplacian (simpleGraphWeight G) f x = ∑ y ∈ G.neighborFinset x, (f x - f y) := by
  rw [formalLaplacian_def, tsum_eq_sum (s := G.neighborFinset x)]
  · refine Finset.sum_congr rfl fun y hy ↦ ?_
    rw [simpleGraphWeight_of_adj ((G.mem_neighborFinset x y).mp hy), one_mul]
  · intro y hy
    rw [simpleGraphWeight_of_not_adj (fun h ↦ hy ((G.mem_neighborFinset x y).mpr h)), zero_mul]

end FormalOperators

/-! ### Bilinear, Quadratic, and Extended Forms, Fatou's Lemma, and Green's Formula -/

section FormsAndGreen

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

private lemma summable_abs_edge_diff_mul_left (hb : IsGraphWeight b) {u : X → ℝ}
    (hu : InFormalDomain b u) (φ : X →₀ ℝ) :
    Summable (fun p : X × X ↦ b p.1 p.2 * |u p.1 - u p.2| * |φ p.1|) := by
  refine (summable_prod_of_nonneg
    (f := fun p : X × X ↦ b p.1 p.2 * |u p.1 - u p.2| * |φ p.1|)
    (fun p ↦ mul_nonneg (mul_nonneg (hb.nonneg p.1 p.2) (abs_nonneg _)) (abs_nonneg _))).mpr
    ⟨fun x ↦ ?_, ?_⟩
  · refine Summable.of_nonneg_of_le
      (fun y ↦ mul_nonneg (mul_nonneg (hb.nonneg x y) (abs_nonneg _)) (abs_nonneg _))
      (fun y ↦ ?_) ((((hb.summable x).mul_right |u x|).add (hu x)).mul_right |φ x|)
    calc b x y * |u x - u y| * |φ x|
        ≤ b x y * (|u x| + |u y|) * |φ x| := by
          gcongr
          · exact hb.nonneg x y
          · exact abs_sub _ _
      _ = (b x y * |u x| + b x y * |u y|) * |φ x| := by ring
  · refine summable_of_ne_finset_zero (s := φ.support) fun x hx ↦ ?_
    simp [Finsupp.notMem_support_iff.mp hx]

/-- Summability of $(x, y) \mapsto b(x, y)(u(x) - u(y))\varphi(x)$ on $X \times X$ for
$u \in F(X)$ and $\varphi \in C_c(X)$. -/
theorem summable_prod_edge_diff_mul_left (hb : IsGraphWeight b) {u : X → ℝ}
    (hu : InFormalDomain b u) (φ : X →₀ ℝ) :
    Summable (fun p : X × X ↦ b p.1 p.2 * (u p.1 - u p.2) * φ p.1) :=
  Summable.of_abs ((summable_abs_edge_diff_mul_left hb hu φ).congr fun p ↦ by
    rw [abs_mul, abs_mul, abs_of_nonneg (hb.nonneg p.1 p.2)])

/-- Summability of $(x, y) \mapsto b(x, y)(u(x) - u(y))\varphi(y)$ on $X \times X$ for
$u \in F(X)$ and $\varphi \in C_c(X)$. -/
theorem summable_prod_edge_diff_mul_right (hb : IsGraphWeight b) {u : X → ℝ}
    (hu : InFormalDomain b u) (φ : X →₀ ℝ) :
    Summable (fun p : X × X ↦ b p.1 p.2 * (u p.1 - u p.2) * φ p.2) := by
  have h := (summable_prod_edge_diff_mul_left hb hu φ).comp_injective
    (Equiv.prodComm X X).injective
  refine h.neg.congr fun p ↦ ?_
  change -(b p.2 p.1 * (u p.2 - u p.1) * φ p.2) = b p.1 p.2 * (u p.1 - u p.2) * φ p.2
  rw [hb.symm p.2 p.1]; ring

/-- Summability of $(x, y) \mapsto b(x, y)(u(x) - u(y))(\varphi(x) - \varphi(y))$ on $X \times X$
for $u \in F(X)$ and $\varphi \in C_c(X)$. -/
theorem summable_prod_edge_diff (hb : IsGraphWeight b) {u : X → ℝ}
    (hu : InFormalDomain b u) (φ : X →₀ ℝ) :
    Summable (fun p : X × X ↦ b p.1 p.2 * (u p.1 - u p.2) * (φ p.1 - φ p.2)) :=
  ((summable_prod_edge_diff_mul_left hb hu φ).sub
    (summable_prod_edge_diff_mul_right hb hu φ)).congr fun _ ↦ by ring

private lemma sum_support_mul_eq_tsum (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    ∑ x ∈ φ.support, q x * φ x * ψ x = ∑' x : X, q x * φ x * ψ x :=
  (tsum_eq_sum fun x hx ↦ by rw [Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]).symm

private lemma sum_support_mul_eq_union [DecidableEq X] (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    ∑ x ∈ φ.support, q x * φ x * ψ x = ∑ x ∈ φ.support ∪ ψ.support, q x * φ x * ψ x :=
  Finset.sum_subset Finset.subset_union_left fun x _ hx ↦ by
    rw [Finsupp.notMem_support_iff.mp hx, mul_zero, zero_mul]

private lemma sum_support_mul_comm (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    ∑ x ∈ φ.support, q x * φ x * ψ x = ∑ x ∈ ψ.support, q x * ψ x * φ x := by
  classical
  rw [sum_support_mul_eq_union, sum_support_mul_eq_union, Finset.union_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- The bilinear Schrödinger energy form on finitely supported functions $C_c(X)$:
$h_{b, q}(\varphi, \psi) = \frac{1}{2} \sum_{x, y} b(x, y)(\varphi(x) - \varphi(y))
(\psi(x) - \psi(y)) + \sum_x q(x)\varphi(x)\psi(x)$. -/
noncomputable def schrodingerBilin (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) : ℝ :=
  (1 / 2) * (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) +
    ∑ x ∈ φ.support, q x * φ x * ψ x

lemma schrodingerBilin_def (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) +
        ∑ x ∈ φ.support, q x * φ x * ψ x := rfl

lemma schrodingerBilin_eq_union [DecidableEq X] (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) +
        ∑ x ∈ φ.support ∪ ψ.support, q x * φ x * ψ x := by
  rw [schrodingerBilin_def, sum_support_mul_eq_union]

lemma schrodingerBilin_eq_tsum (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2)) +
        ∑' x : X, q x * φ x * ψ x := by
  rw [schrodingerBilin_def, sum_support_mul_eq_tsum]

/-- The quadratic Schrödinger energy form $h_{b, q}(\varphi) = h_{b, q}(\varphi, \varphi)$ on
$C_c(X)$. -/
noncomputable def schrodingerForm (b : X → X → ℝ) (q : X → ℝ) (φ : X →₀ ℝ) : ℝ :=
  schrodingerBilin b q φ φ

lemma schrodingerForm_def (b : X → X → ℝ) (q : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b q φ = schrodingerBilin b q φ φ := rfl

lemma schrodingerForm_eq (b : X → X → ℝ) (q : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b q φ =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) +
        ∑ x ∈ φ.support, q x * (φ x) ^ 2 := by
  rw [schrodingerForm_def, schrodingerBilin_def]
  congr 1
  · congr 1; exact tsum_congr fun _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

lemma schrodingerBilin_symm (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ = schrodingerBilin b q ψ φ := by
  rw [schrodingerBilin_def, schrodingerBilin_def, sum_support_mul_comm]
  congr 2; exact tsum_congr fun _ ↦ by ring

@[simp, grind =] lemma schrodingerBilin_zero_left (b : X → X → ℝ) (q : X → ℝ) (ψ : X →₀ ℝ) :
    schrodingerBilin b q 0 ψ = 0 := by simp [schrodingerBilin_def]

@[simp, grind =] lemma schrodingerBilin_zero_right (b : X → X → ℝ) (q : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerBilin b q φ 0 = 0 := by rw [schrodingerBilin_symm, schrodingerBilin_zero_left]

@[simp, grind =] lemma schrodingerForm_zero (b : X → X → ℝ) (q : X → ℝ) :
    schrodingerForm b q 0 = 0 := schrodingerBilin_zero_left b q 0

lemma schrodingerBilin_add_left (hb : IsGraphWeight b) (q : X → ℝ) (φ₁ φ₂ ψ : X →₀ ℝ) :
    schrodingerBilin b q (φ₁ + φ₂) ψ =
      schrodingerBilin b q φ₁ ψ + schrodingerBilin b q φ₂ ψ := by
  have h1 := summable_prod_edge_diff hb (inFormalDomain_finsupp b φ₁) ψ
  have h2 := summable_prod_edge_diff hb (inFormalDomain_finsupp b φ₂) ψ
  rw [schrodingerBilin_def, schrodingerBilin_def, schrodingerBilin_def]
  have hedge : (∑' p : X × X, b p.1 p.2 * ((φ₁ + φ₂) p.1 - (φ₁ + φ₂) p.2) * (ψ p.1 - ψ p.2)) =
      (∑' p : X × X, b p.1 p.2 * (φ₁ p.1 - φ₁ p.2) * (ψ p.1 - ψ p.2)) +
        ∑' p : X × X, b p.1 p.2 * (φ₂ p.1 - φ₂ p.2) * (ψ p.1 - ψ p.2) := by
    rw [← h1.tsum_add h2]
    exact tsum_congr fun _ ↦ by simp only [FunLike.coe_add, Pi.add_apply]; ring
  have hpot : ∑ x ∈ (φ₁ + φ₂).support, q x * (φ₁ + φ₂) x * ψ x =
      (∑ x ∈ φ₁.support, q x * φ₁ x * ψ x) + ∑ x ∈ φ₂.support, q x * φ₂ x * ψ x := by
    rw [sum_support_mul_comm, sum_support_mul_comm q φ₁ ψ, sum_support_mul_comm q φ₂ ψ,
      ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by simp only [FunLike.coe_add, Pi.add_apply]; ring
  rw [hedge, hpot]; ring

lemma schrodingerBilin_add_right (hb : IsGraphWeight b) (q : X → ℝ) (φ ψ₁ ψ₂ : X →₀ ℝ) :
    schrodingerBilin b q φ (ψ₁ + ψ₂) =
      schrodingerBilin b q φ ψ₁ + schrodingerBilin b q φ ψ₂ := by
  rw [schrodingerBilin_symm, schrodingerBilin_add_left hb, schrodingerBilin_symm,
    schrodingerBilin_symm b q ψ₂]

lemma schrodingerBilin_smul_left (b : X → X → ℝ) (q : X → ℝ) (c : ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q (c • φ) ψ = c * schrodingerBilin b q φ ψ := by
  rw [schrodingerBilin_def, schrodingerBilin_def, sum_support_mul_comm, sum_support_mul_comm q φ ψ]
  have hedge : (∑' p : X × X, b p.1 p.2 * ((c • φ) p.1 - (c • φ) p.2) * (ψ p.1 - ψ p.2)) =
      c * ∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) * (ψ p.1 - ψ p.2) := by
    rw [← tsum_mul_left]
    exact tsum_congr fun _ ↦ by simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  have hpot : ∑ x ∈ ψ.support, q x * ψ x * (c • φ) x = c * ∑ x ∈ ψ.support, q x * ψ x * φ x := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by
      simp only [FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]; ring
  rw [hedge, hpot]; ring

lemma schrodingerBilin_smul_right (b : X → X → ℝ) (q : X → ℝ) (c : ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ (c • ψ) = c * schrodingerBilin b q φ ψ := by
  rw [schrodingerBilin_symm, schrodingerBilin_smul_left, schrodingerBilin_symm]

lemma schrodingerBilin_neg_left (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q (-φ) ψ = -schrodingerBilin b q φ ψ := by
  have h := schrodingerBilin_smul_left b q (-1) φ ψ; simpa using h

lemma schrodingerBilin_neg_right (b : X → X → ℝ) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ (-ψ) = -schrodingerBilin b q φ ψ := by
  rw [schrodingerBilin_symm, schrodingerBilin_neg_left, schrodingerBilin_symm]

lemma schrodingerBilin_sub_left (hb : IsGraphWeight b) (q : X → ℝ) (φ₁ φ₂ ψ : X →₀ ℝ) :
    schrodingerBilin b q (φ₁ - φ₂) ψ =
      schrodingerBilin b q φ₁ ψ - schrodingerBilin b q φ₂ ψ := by
  rw [sub_eq_add_neg, schrodingerBilin_add_left hb, schrodingerBilin_neg_left, sub_eq_add_neg]

lemma schrodingerBilin_sub_right (hb : IsGraphWeight b) (q : X → ℝ) (φ ψ₁ ψ₂ : X →₀ ℝ) :
    schrodingerBilin b q φ (ψ₁ - ψ₂) =
      schrodingerBilin b q φ ψ₁ - schrodingerBilin b q φ ψ₂ := by
  rw [schrodingerBilin_symm, schrodingerBilin_sub_left hb, schrodingerBilin_symm,
    schrodingerBilin_symm b q ψ₂]

lemma schrodingerForm_add (hb : IsGraphWeight b) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerForm b q (φ + ψ) =
      schrodingerForm b q φ + 2 * schrodingerBilin b q φ ψ + schrodingerForm b q ψ := by
  rw [schrodingerForm_def, schrodingerBilin_add_left hb, schrodingerBilin_add_right hb,
    schrodingerBilin_add_right hb, schrodingerBilin_symm b q ψ φ]
  simp only [schrodingerForm_def]; ring

lemma schrodingerForm_smul (b : X → X → ℝ) (q : X → ℝ) (c : ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b q (c • φ) = c ^ 2 * schrodingerForm b q φ := by
  rw [schrodingerForm_def, schrodingerBilin_smul_left, schrodingerBilin_smul_right,
    ← schrodingerForm_def]; ring

lemma schrodingerForm_neg (b : X → X → ℝ) (q : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b q (-φ) = schrodingerForm b q φ := by
  have h := schrodingerForm_smul b q (-1) φ; simpa using h

/-- Polarization identity for the bilinear Schrödinger form on $C_c(X)$. -/
theorem schrodingerBilin_eq_polarization (hb : IsGraphWeight b) (q : X → ℝ) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      (1 / 4) * (schrodingerForm b q (φ + ψ) - schrodingerForm b q (φ - ψ)) := by
  have hsub : schrodingerForm b q (φ - ψ) =
      schrodingerForm b q φ - 2 * schrodingerBilin b q φ ψ + schrodingerForm b q ψ := by
    rw [sub_eq_add_neg, schrodingerForm_add hb, schrodingerBilin_neg_right, schrodingerForm_neg]
    ring
  rw [schrodingerForm_add hb, hsub]; ring

lemma schrodingerForm_add_pot (b : X → X → ℝ) (q₁ q₂ : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b (q₁ + q₂) φ =
      schrodingerForm b q₁ φ + ∑ x ∈ φ.support, q₂ x * (φ x) ^ 2 := by
  rw [schrodingerForm_eq, schrodingerForm_eq, add_assoc, ← Finset.sum_add_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.add_apply]; ring

lemma schrodingerForm_sub_pot (b : X → X → ℝ) (q₁ q₂ : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b (q₁ - q₂) φ =
      schrodingerForm b q₁ φ - ∑ x ∈ φ.support, q₂ x * (φ x) ^ 2 := by
  rw [schrodingerForm_eq, schrodingerForm_eq, add_sub_assoc, ← Finset.sum_sub_distrib]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by simp only [Pi.sub_apply]; ring

/-- Normal contraction (Beurling–Deny) inequality for the pure Dirichlet form ($q = 0$):
composing $\varphi \in C_c(X)$ with a $1$-Lipschitz map $F : \mathbb{R} \to \mathbb{R}$ fixing
$0$ does not increase $h_{b, 0}$. -/
theorem schrodingerForm_mapRange_le (hb : IsGraphWeight b) {F : ℝ → ℝ} (hF0 : F 0 = 0)
    (hFlip : ∀ s t : ℝ, |F s - F t| ≤ |s - t|) (φ : X →₀ ℝ) :
    schrodingerForm b 0 (φ.mapRange F hF0) ≤ schrodingerForm b 0 φ := by
  rw [schrodingerForm_eq, schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  gcongr 1
  have h1 : Summable (fun p : X × X ↦
      b p.1 p.2 * (φ.mapRange F hF0 p.1 - φ.mapRange F hF0 p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b _) _).congr fun _ ↦ by ring
  have h2 : Summable (fun p : X × X ↦ b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b φ) φ).congr fun _ ↦ by ring
  refine h1.tsum_le_tsum (fun p ↦ ?_) h2
  refine mul_le_mul_of_nonneg_left ?_ (hb.nonneg p.1 p.2)
  rw [Finsupp.mapRange_apply, Finsupp.mapRange_apply, ← sq_abs (F (φ p.1) - F (φ p.2)),
    ← sq_abs (φ p.1 - φ p.2)]
  exact sq_le_sq' (by linarith [abs_nonneg (F (φ p.1) - F (φ p.2)), hFlip (φ p.1) (φ p.2)])
    (hFlip (φ p.1) (φ p.2))

private lemma finsupp_abs_apply (φ : X →₀ ℝ) (x : X) : |φ| x = |φ x| := by
  change (φ ⊔ -φ) x = |φ x|
  rw [Finsupp.sup_apply, neg_apply, abs_eq_max_neg]

/-- Taking the pointwise absolute value does not increase $h_{b, q}$ for any potential $q$. -/
theorem schrodingerForm_abs_le (hb : IsGraphWeight b) (q : X → ℝ) (φ : X →₀ ℝ) :
    schrodingerForm b q |φ| ≤ schrodingerForm b q φ := by
  have habs : |φ| = φ.mapRange abs abs_zero := by ext x; rw [finsupp_abs_apply]; rfl
  have h0 : schrodingerForm b 0 |φ| ≤ schrodingerForm b 0 φ := by
    rw [habs]; exact schrodingerForm_mapRange_le hb abs_zero abs_abs_sub_abs_le φ
  have hpot : ∑ x ∈ (|φ|).support, q x * (|φ| x) ^ 2 = ∑ x ∈ φ.support, q x * (φ x) ^ 2 := by
    have hsupp : (|φ|).support = φ.support := by
      ext x; simp only [Finsupp.mem_support_iff, finsupp_abs_apply, abs_ne_zero]
    rw [hsupp]
    exact Finset.sum_congr rfl fun x _ ↦ by rw [finsupp_abs_apply, sq_abs]
  have hq1 : schrodingerForm b q |φ| =
      schrodingerForm b 0 |φ| + ∑ x ∈ (|φ|).support, q x * (|φ| x) ^ 2 := by
    have := schrodingerForm_add_pot b 0 q |φ|; simpa using this
  have hq2 : schrodingerForm b q φ =
      schrodingerForm b 0 φ + ∑ x ∈ φ.support, q x * (φ x) ^ 2 := by
    have := schrodingerForm_add_pot b 0 q φ; simpa using this
  linarith

/-- Truncation from above at a nonnegative level $c \ge 0$ does not increase the Dirichlet form
$h_{b, 0}$. -/
theorem schrodingerForm_min_const_le (hb : IsGraphWeight b) (φ : X →₀ ℝ) {c : ℝ} (hc : 0 ≤ c) :
    schrodingerForm b 0 (φ.mapRange (fun t ↦ min t c) (min_eq_left hc)) ≤
      schrodingerForm b 0 φ := by
  refine schrodingerForm_mapRange_le hb (F := fun t ↦ min t c) (min_eq_left hc) (fun s t ↦ ?_) φ
  rcases le_total s c with hsc | hcs <;> rcases le_total t c with htc | hct
  · rw [min_eq_left hsc, min_eq_left htc]
  · rw [min_eq_left hsc, min_eq_right hct, abs_of_nonpos (by linarith),
      abs_of_nonpos (by linarith)]; linarith
  · rw [min_eq_right hcs, min_eq_left htc, abs_of_nonneg (by linarith),
      abs_of_nonneg (by linarith)]; linarith
  · rw [min_eq_right hcs, min_eq_right hct, sub_self, abs_zero]; exact abs_nonneg _

/-- The extended $[0, \infty]$-valued Schrödinger energy form on all functions
$f : X \to \mathbb{R}$, agreeing with $h_{b, q}$ on $C_c(X)$ whenever $b \ge 0$ and $q \ge 0$. -/
noncomputable def extSchrodingerForm (b : X → X → ℝ) (q : X → ℝ) (f : X → ℝ) : ℝ≥0∞ :=
  (1 / 2 : ℝ≥0∞) * (∑' p : X × X, ENNReal.ofReal (b p.1 p.2 * (f p.1 - f p.2) ^ 2)) +
    ∑' x : X, ENNReal.ofReal (q x * (f x) ^ 2)

lemma extSchrodingerForm_def (b : X → X → ℝ) (q : X → ℝ) (f : X → ℝ) :
    extSchrodingerForm b q f =
      (1 / 2 : ℝ≥0∞) * (∑' p : X × X, ENNReal.ofReal (b p.1 p.2 * (f p.1 - f p.2) ^ 2)) +
        ∑' x : X, ENNReal.ofReal (q x * (f x) ^ 2) := rfl

@[simp, grind =] lemma extSchrodingerForm_zero (b : X → X → ℝ) (q : X → ℝ) :
    extSchrodingerForm b q 0 = 0 := by simp [extSchrodingerForm_def]

/-- For a graph weight $b$ and nonnegative potential $q \ge 0$, `extSchrodingerForm` agrees on
$C_c(X)$ with `ENNReal.ofReal (schrodingerForm b q φ)`. -/
theorem extSchrodingerForm_coe_finsupp (hb : IsGraphWeight b) (hq : ∀ x, 0 ≤ q x) (φ : X →₀ ℝ) :
    extSchrodingerForm b q φ = ENNReal.ofReal (schrodingerForm b q φ) := by
  rw [extSchrodingerForm_def, schrodingerForm_eq]
  have hsq_nonneg : ∀ p : X × X, 0 ≤ b p.1 p.2 * (φ p.1 - φ p.2) ^ 2 :=
    fun p ↦ mul_nonneg (hb.nonneg p.1 p.2) (sq_nonneg _)
  have hsq_summ : Summable (fun p : X × X ↦ b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (summable_prod_edge_diff hb (inFormalDomain_finsupp b φ) φ).congr fun _ ↦ by ring
  have h1 : (∑' p : X × X, ENNReal.ofReal (b p.1 p.2 * (φ p.1 - φ p.2) ^ 2)) =
      ENNReal.ofReal (∑' p : X × X, b p.1 p.2 * (φ p.1 - φ p.2) ^ 2) :=
    (ENNReal.ofReal_tsum_of_nonneg hsq_nonneg hsq_summ).symm
  have h2 : (∑' x : X, ENNReal.ofReal (q x * (φ x) ^ 2)) =
      ENNReal.ofReal (∑ x ∈ φ.support, q x * (φ x) ^ 2) := by
    rw [tsum_eq_sum (s := φ.support)]
    · rw [ENNReal.ofReal_sum_of_nonneg fun x _ ↦ mul_nonneg (hq x) (sq_nonneg _)]
    · intro x hx; rw [Finsupp.notMem_support_iff.mp hx]; simp
  have hhalf : (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2 : ℝ) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2), ENNReal.ofReal_one,
      ENNReal.ofReal_ofNat]
  rw [h1, h2, hhalf, ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 1 / 2),
    ← ENNReal.ofReal_add (mul_nonneg (by norm_num) (tsum_nonneg hsq_nonneg))
      (Finset.sum_nonneg fun x _ ↦ mul_nonneg (hq x) (sq_nonneg _))]

private lemma tendsto_finset_sum_ennreal {ι : Type*} (s : Finset ι) {a : ι → ℕ → ℝ≥0∞}
    {l : ι → ℝ≥0∞} (h : ∀ i ∈ s, Filter.Tendsto (a i) Filter.atTop (nhds (l i))) :
    Filter.Tendsto (fun n ↦ ∑ i ∈ s, a i n) Filter.atTop (nhds (∑ i ∈ s, l i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add (ih fun j hj ↦ h j (Finset.mem_insert_of_mem hj))

/-- **Fatou's lemma for `extSchrodingerForm`**: if $f_n \to g$ pointwise on $X$, then
$h_{b, q}^{\mathrm{ext}}(g) \le \liminf_{n \to \infty} h_{b, q}^{\mathrm{ext}}(f_n)$. -/
theorem extSchrodingerForm_le_liminf {f : ℕ → X → ℝ} {g : X → ℝ}
    (hconv : ∀ x, Filter.Tendsto (fun n ↦ f n x) Filter.atTop (nhds (g x))) :
    extSchrodingerForm b q g ≤
      Filter.liminf (fun n ↦ extSchrodingerForm b q (f n)) Filter.atTop := by
  rw [extSchrodingerForm_def, tsum_eq_iSup_sum, tsum_eq_iSup_sum,
    ENNReal.mul_iSup, ENNReal.iSup_add]
  refine iSup_le fun s ↦ ?_
  rw [ENNReal.add_iSup]
  refine iSup_le fun t ↦ ?_
  have h1 : Filter.Tendsto
      (fun n ↦ (1 / 2 : ℝ≥0∞) * ∑ p ∈ s, ENNReal.ofReal (b p.1 p.2 * (f n p.1 - f n p.2) ^ 2))
      Filter.atTop
      (nhds ((1 / 2 : ℝ≥0∞) * ∑ p ∈ s, ENNReal.ofReal (b p.1 p.2 * (g p.1 - g p.2) ^ 2))) :=
    ENNReal.Tendsto.const_mul (tendsto_finset_sum_ennreal s fun p _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp
        (((hconv p.1).sub (hconv p.2)).pow 2 |>.const_mul (b p.1 p.2))) (Or.inr (by simp))
  have h2 : Filter.Tendsto (fun n ↦ ∑ x ∈ t, ENNReal.ofReal (q x * (f n x) ^ 2)) Filter.atTop
      (nhds (∑ x ∈ t, ENNReal.ofReal (q x * (g x) ^ 2))) :=
    tendsto_finset_sum_ennreal t fun x _ ↦
      ENNReal.continuous_ofReal.continuousAt.tendsto.comp (((hconv x).pow 2).const_mul (q x))
  rw [← (h1.add h2).liminf_eq]
  refine Filter.liminf_le_liminf (Filter.Eventually.of_forall fun n ↦
    add_le_add (by gcongr; exact sum_le_tsum s) (sum_le_tsum t))

/-- **Green's formula** on locally summable weighted graphs: for $u \in F(X)$ and
$\varphi \in C_c(X)$, $\sum_x \varphi(x) (H_{b, q} u)(x) =
\frac{1}{2} \sum_{x, y} b(x, y) (u(x) - u(y)) (\varphi(x) - \varphi(y))
+ \sum_x q(x) u(x) \varphi(x)$. -/
theorem green_formula (hb : IsGraphWeight b) {u : X → ℝ} (hu : InFormalDomain b u)
    (φ : X →₀ ℝ) :
    ∑ x ∈ φ.support, φ x * formalSchrodinger b q u x =
      (1 / 2) * (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * (φ p.1 - φ p.2)) +
        ∑ x ∈ φ.support, q x * u x * φ x := by
  have hA := summable_prod_edge_diff_mul_left hb hu φ
  have hB := summable_prod_edge_diff_mul_right hb hu φ
  have hswap : (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.2) =
      -(∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.1) := by
    rw [← (Equiv.prodComm X X).tsum_eq, ← tsum_neg]
    exact tsum_congr fun p ↦ by
      change b p.2 p.1 * (u p.2 - u p.1) * φ p.1 = -(b p.1 p.2 * (u p.1 - u p.2) * φ p.1)
      rw [hb.symm p.2 p.1]; ring
  have hdiff : (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * (φ p.1 - φ p.2)) =
      2 * (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.1) := by
    rw [show (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * (φ p.1 - φ p.2)) =
        (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.1) -
          (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.2) from by
      rw [← hA.tsum_sub hB]; exact tsum_congr fun _ ↦ by ring, hswap]; ring
  have hfub : (∑' p : X × X, b p.1 p.2 * (u p.1 - u p.2) * φ p.1) =
      ∑ x ∈ φ.support, φ x * formalLaplacian b u x := by
    rw [hA.tsum_prod, show (fun x : X ↦ ∑' y : X, b x y * (u x - u y) * φ x) =
        fun x : X ↦ φ x * formalLaplacian b u x from funext fun x ↦ by
      rw [formalLaplacian_def, tsum_mul_right, mul_comm], tsum_eq_sum (s := φ.support)]
    intro x hx; rw [Finsupp.notMem_support_iff.mp hx, zero_mul]
  rw [hdiff, hfub, show ∑ x ∈ φ.support, φ x * formalSchrodinger b q u x =
      (∑ x ∈ φ.support, φ x * formalLaplacian b u x) + ∑ x ∈ φ.support, q x * u x * φ x from by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [formalSchrodinger_def]; ring]; ring

/-- Green's formula specialized to two finitely supported functions $\varphi, \psi \in C_c(X)$:
$\sum_x \varphi(x) (H_{b, q} \psi)(x) = h_{b, q}(\varphi, \psi)$. -/
theorem green_formula_finsupp (hb : IsGraphWeight b) (φ ψ : X →₀ ℝ) :
    ∑ x ∈ φ.support, φ x * formalSchrodinger b q ψ x = schrodingerBilin b q φ ψ := by
  rw [green_formula hb (inFormalDomain_finsupp b ψ) φ, schrodingerBilin_def]
  congr 1
  · congr 1; exact tsum_congr fun _ ↦ by ring
  · exact Finset.sum_congr rfl fun _ _ ↦ by ring

end FormsAndGreen

/-! ### Ground State Transform -/

section GroundStateTransform

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

/-- The ground-state-transformed edge weight $b_v(x, y) = b(x, y) v(x) v(y)$. -/
def gstWeight (b : X → X → ℝ) (v : X → ℝ) (x y : X) : ℝ := b x y * v x * v y

lemma gstWeight_def (b : X → X → ℝ) (v : X → ℝ) (x y : X) :
    gstWeight b v x y = b x y * v x * v y := rfl

/-- The ground-state-transformed potential $q_v(x) = v(x) (H_{b, q} v)(x)$. -/
noncomputable def gstPotential (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) (x : X) : ℝ :=
  v x * formalSchrodinger b q v x

lemma gstPotential_def (b : X → X → ℝ) (q : X → ℝ) (v : X → ℝ) (x : X) :
    gstPotential b q v x = v x * formalSchrodinger b q v x := rfl

/-- If $b$ is a graph weight and $v \in F(X)$ is nonnegative, then $b_v(x, y) = b(x, y) v(x) v(y)$
is again a locally summable graph weight. -/
theorem isGraphWeight_gstWeight (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv0 : ∀ x, 0 ≤ v x) : IsGraphWeight (gstWeight b v) := by
  refine ⟨fun x y ↦ mul_nonneg (mul_nonneg (hb.nonneg x y) (hv0 x)) (hv0 y),
    fun x y ↦ by rw [gstWeight_def, gstWeight_def, hb.symm]; ring,
    fun x ↦ by rw [gstWeight_def, hb.diag]; ring, fun x ↦ ?_⟩
  exact ((hv x).mul_left (v x)).congr fun y ↦ by rw [gstWeight_def, abs_of_nonneg (hv0 y)]; ring

/-- For strictly positive $v \in F(X)$, the ground-state-transformed weight $b_v$ has the same
combinatorial support graph as $b$. -/
theorem supportGraph_gstWeight (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) :
    supportGraph (gstWeight b v) (isGraphWeight_gstWeight hb hv fun x ↦ (hv_pos x).le) =
      supportGraph b hb := by
  ext x y; rw [supportGraph_adj, supportGraph_adj, gstWeight_def]
  exact ⟨fun h ↦ pos_of_mul_pos_left (by linarith : 0 < b x y * (v x * v y))
    (mul_pos (hv_pos x) (hv_pos y)).le, fun h ↦ mul_pos (mul_pos h (hv_pos x)) (hv_pos y)⟩

/-- For strictly positive $v$, a function $u / v$ lies in the formal domain of $b_v$ if and only
if $u$ lies in the formal domain of $b$. -/
theorem inFormalDomain_div_gstWeight_iff {v : X → ℝ} (hv_pos : ∀ x, 0 < v x) (u : X → ℝ) :
    InFormalDomain (gstWeight b v) (fun x ↦ u x / v x) ↔ InFormalDomain b u := by
  refine forall_congr' fun x ↦ ?_
  have heq : (fun y ↦ gstWeight b v x y * |u y / v y|) = fun y ↦ v x * (b x y * |u y|) := by
    ext y
    rw [gstWeight_def, abs_div, abs_of_pos (hv_pos y)]
    have hy : v y ≠ 0 := (hv_pos y).ne'
    field_simp [hy]
  rw [heq, summable_mul_left_iff (hv_pos x).ne']

/-- Pointwise conjugation of the formal Schrödinger operator under the ground state transform:
$(H_{b_v, q_v} (u / v))(x) = v(x) (H_{b, q} u)(x)$ for $u, v \in F(X)$ with $v > 0$. -/
theorem formalSchrodinger_gstWeight (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) {u : X → ℝ} (hu : InFormalDomain b u)
    (x : X) :
    formalSchrodinger (gstWeight b v) (gstPotential b q v) (fun y ↦ u y / v y) x =
      v x * formalSchrodinger b q u x := by
  have hb_v := isGraphWeight_gstWeight hb hv fun y ↦ (hv_pos y).le
  have huv : InFormalDomain (gstWeight b v) (fun y ↦ u y / v y) :=
    (inFormalDomain_div_gstWeight_iff hv_pos u).mpr hu
  have hs1 : Summable (fun y ↦ gstWeight b v x y * (u x / v x - u y / v y)) :=
    summable_edge_diff hb_v huv x
  have hs2 : Summable (fun y ↦ u x * (b x y * (v x - v y))) :=
    (summable_edge_diff hb hv x).mul_left (u x)
  have hx : v x ≠ 0 := (hv_pos x).ne'
  rw [formalSchrodinger_def, formalLaplacian_def, gstPotential_def, formalSchrodinger_def,
    formalLaplacian_def, formalSchrodinger_def, formalLaplacian_def]
  have hpot : v x * ((∑' y, b x y * (v x - v y)) + q x * v x) * (u x / v x) =
      (∑' y, u x * (b x y * (v x - v y))) + v x * (q x * u x) := by
    rw [tsum_mul_left]; field_simp [hx]
  rw [hpot, ← add_assoc, ← hs1.tsum_add hs2, mul_add, ← tsum_mul_left]
  congr 1
  refine tsum_congr fun y ↦ ?_
  have hy : v y ≠ 0 := (hv_pos y).ne'
  rw [gstWeight_def]; field_simp [hx, hy]; ring

/-- Pointwise division of a finitely supported function $\varphi \in C_c(X)$ by
$v : X \to \mathbb{R}$. -/
noncomputable def finsuppDiv (φ : X →₀ ℝ) (v : X → ℝ) : X →₀ ℝ :=
  Finsupp.onFinset φ.support (fun x ↦ φ x / v x) fun x hx ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, zero_div])

lemma finsuppDiv_def (φ : X →₀ ℝ) (v : X → ℝ) :
    finsuppDiv φ v = Finsupp.onFinset φ.support (fun x ↦ φ x / v x) (fun x hx ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, zero_div])) := rfl

@[simp, grind =] lemma finsuppDiv_apply (φ : X →₀ ℝ) (v : X → ℝ) (x : X) :
    finsuppDiv φ v x = φ x / v x := rfl

/-- Pointwise multiplication of a finitely supported function $\varphi \in C_c(X)$ by
$v : X \to \mathbb{R}$. -/
noncomputable def finsuppMul (v : X → ℝ) (φ : X →₀ ℝ) : X →₀ ℝ :=
  Finsupp.onFinset φ.support (fun x ↦ v x * φ x) fun x hx ↦
    Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, mul_zero])

lemma finsuppMul_def (v : X → ℝ) (φ : X →₀ ℝ) :
    finsuppMul v φ = Finsupp.onFinset φ.support (fun x ↦ v x * φ x) (fun x hx ↦
      Finsupp.mem_support_iff.mpr fun h0 ↦ hx (by rw [h0, mul_zero])) := rfl

@[simp, grind =] lemma finsuppMul_apply (v : X → ℝ) (φ : X →₀ ℝ) (x : X) :
    finsuppMul v φ x = v x * φ x := rfl

lemma finsuppMul_finsuppDiv {v : X → ℝ} (hv : ∀ x, v x ≠ 0) (φ : X →₀ ℝ) :
    finsuppMul v (finsuppDiv φ v) = φ := by ext x; simp [mul_div_cancel₀ _ (hv x)]

lemma finsuppDiv_finsuppMul {v : X → ℝ} (hv : ∀ x, v x ≠ 0) (φ : X →₀ ℝ) :
    finsuppDiv (finsuppMul v φ) v = φ := by ext x; simp [mul_div_cancel_left₀ _ (hv x)]

lemma support_finsuppDiv {v : X → ℝ} (hv : ∀ x, v x ≠ 0) (φ : X →₀ ℝ) :
    (finsuppDiv φ v).support = φ.support := by ext x; simp [Finsupp.mem_support_iff, hv x]

lemma support_finsuppMul {v : X → ℝ} (hv : ∀ x, v x ≠ 0) (φ : X →₀ ℝ) :
    (finsuppMul v φ).support = φ.support := by ext x; simp [Finsupp.mem_support_iff, hv x]

/-- **Conjugated ground state transform**: for $v \in F(X)$ with $v > 0$ and
$\varphi, \psi \in C_c(X)$,
$h_{b, q}(v \varphi, v \psi) = h_{b_v, q_v}(\varphi, \psi)$. -/
theorem ground_state_transform_conjugated (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q (finsuppMul v φ) (finsuppMul v ψ) =
      schrodingerBilin (gstWeight b v) (gstPotential b q v) φ ψ := by
  have hb_v := isGraphWeight_gstWeight hb hv fun x ↦ (hv_pos x).le
  rw [← green_formula_finsupp hb, ← green_formula_finsupp hb_v,
    support_finsuppMul (fun x ↦ (hv_pos x).ne')]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [finsuppMul_apply, mul_comm (v x) (φ x), mul_assoc]
  congr 1
  have hcongr : (fun y ↦ finsuppMul v ψ y / v y) = (ψ : X → ℝ) := funext fun y ↦ by
    rw [finsuppMul_apply, mul_div_cancel_left₀ _ (hv_pos y).ne']
  have hgst := formalSchrodinger_gstWeight (q := q) hb hv hv_pos
    (inFormalDomain_finsupp b (finsuppMul v ψ)) x
  rw [hcongr] at hgst
  exact hgst.symm

/-- **Ground state transform**: for $v \in F(X)$ with $v > 0$ solving $H_{b, q} v = f v$ and
$\varphi, \psi \in C_c(X)$,
$h_{b, q}(\varphi, \psi) = h_{b_v, 0}(\varphi / v, \psi / v) + \sum_x f(x) \varphi(x) \psi(x)$. -/
theorem ground_state_transform (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) {f : X → ℝ}
    (hf : ∀ x, formalSchrodinger b q v x = f x * v x) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      schrodingerBilin (gstWeight b v) 0 (finsuppDiv φ v) (finsuppDiv ψ v) +
        ∑ x ∈ φ.support, f x * φ x * ψ x := by
  have hne : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  have hconj := ground_state_transform_conjugated (q := q) hb hv hv_pos
    (finsuppDiv φ v) (finsuppDiv ψ v)
  rw [finsuppMul_finsuppDiv hne, finsuppMul_finsuppDiv hne] at hconj
  rw [hconj, schrodingerBilin_def, schrodingerBilin_def, support_finsuppDiv hne]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero]
  congr 1
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [gstPotential_def, hf x, finsuppDiv_apply, finsuppDiv_apply]
  have hx := hne x; field_simp [hx]

/-- Symmetric-support union version of `ground_state_transform`. -/
theorem ground_state_transform_union [DecidableEq X] (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) {f : X → ℝ}
    (hf : ∀ x, formalSchrodinger b q v x = f x * v x) (φ ψ : X →₀ ℝ) :
    schrodingerBilin b q φ ψ =
      schrodingerBilin (gstWeight b v) 0 (finsuppDiv φ v) (finsuppDiv ψ v) +
        ∑ x ∈ φ.support ∪ ψ.support, f x * φ x * ψ x := by
  rw [ground_state_transform hb hv hv_pos hf φ ψ, sum_support_mul_eq_union]

/-- Quadratic-form specialization of the ground state transform. -/
theorem ground_state_transform_self (hb : IsGraphWeight b) {v : X → ℝ}
    (hv : InFormalDomain b v) (hv_pos : ∀ x, 0 < v x) {f : X → ℝ}
    (hf : ∀ x, formalSchrodinger b q v x = f x * v x) (φ : X →₀ ℝ) :
    schrodingerForm b q φ =
      schrodingerForm (gstWeight b v) 0 (finsuppDiv φ v) +
        ∑ x ∈ φ.support, f x * (φ x) ^ 2 := by
  rw [schrodingerForm_def, ground_state_transform hb hv hv_pos hf φ φ, schrodingerForm_def]
  congr 1; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- **Allegretto–Piepenbrink easy direction**: if there exists a strictly positive superharmonic
function $v \in F(X)$ ($v > 0$ and $H_{b, q} v \ge 0$), then the quadratic form $h_{b, q}$ is
nonnegative on $C_c(X)$. -/
theorem schrodingerForm_nonneg_of_superharmonic (hb : IsGraphWeight b)
    (hv_ex : ∃ v : X → ℝ, InFormalDomain b v ∧ (∀ x, 0 < v x) ∧
      ∀ x, 0 ≤ formalSchrodinger b q v x) (φ : X →₀ ℝ) :
    0 ≤ schrodingerForm b q φ := by
  obtain ⟨v, hv, hv_pos, hsuper⟩ := hv_ex
  have hne : ∀ x, v x ≠ 0 := fun x ↦ (hv_pos x).ne'
  have hb_v := isGraphWeight_gstWeight hb hv fun x ↦ (hv_pos x).le
  have hconj := ground_state_transform_conjugated (q := q) hb hv hv_pos
    (finsuppDiv φ v) (finsuppDiv φ v)
  rw [finsuppMul_finsuppDiv hne] at hconj
  rw [schrodingerForm_def, hconj, ← schrodingerForm_def, schrodingerForm_eq]
  refine add_nonneg (mul_nonneg (by norm_num) (tsum_nonneg fun p ↦
    mul_nonneg (hb_v.nonneg p.1 p.2) (sq_nonneg _))) ?_
  refine Finset.sum_nonneg fun x _ ↦ mul_nonneg (mul_nonneg (hv_pos x).le (hsuper x)) (sq_nonneg _)

end GroundStateTransform

/-! ### Discrete Harnack Strict Positivity -/

section HarnackPositivity

variable {X : Type*} {b : X → X → ℝ} {q : X → ℝ}

private lemma eq_zero_of_adj_of_superharmonic (hb : IsGraphWeight b) {u : X → ℝ}
    (hu : InFormalDomain b u) (hu_nonneg : ∀ x, 0 ≤ u x)
    (hsuper : ∀ x, 0 ≤ formalSchrodinger b q u x) {y z : X}
    (hy0 : u y = 0) (hadj : (supportGraph b hb).Adj y z) : u z = 0 := by
  have h0 : 0 ≤ formalSchrodinger b q u y := hsuper y
  rw [formalSchrodinger_def, formalLaplacian_def, hy0, mul_zero, add_zero,
    show (∑' w, b y w * (0 - u w)) = -(∑' w, b y w * u w) from by
      rw [← tsum_neg]; exact tsum_congr fun _ ↦ by ring] at h0
  have hterm : b y z * u z ≤ ∑' w, b y w * u w :=
    (summable_edge_mul hb hu y).le_tsum z fun w _ ↦ mul_nonneg (hb.nonneg y w) (hu_nonneg w)
  have hmul_eq : b y z * u z = 0 :=
    le_antisymm (by linarith) (mul_nonneg (hb.nonneg y z) (hu_nonneg z))
  exact (mul_eq_zero.mp hmul_eq).resolve_left ((supportGraph_adj b hb y z).mp hadj).ne'

/-- **Discrete Harnack strict positivity** (minimum principle): on a connected locally summable
weighted graph, every nonnegative nontrivial superharmonic function $u \in F(X)$
($u \ge 0$, $u \not\equiv 0$, $H_{b, q} u \ge 0$) is strictly positive everywhere. -/
theorem pos_of_superharmonic_of_connected (hb : IsGraphWeight b)
    (hconn : (supportGraph b hb).Connected) {u : X → ℝ} (hu : InFormalDomain b u)
    (hu_nonneg : ∀ x, 0 ≤ u x) (hu_pos : ∃ x₀, 0 < u x₀)
    (hsuper : ∀ x, 0 ≤ formalSchrodinger b q u x) (x : X) : 0 < u x := by
  obtain ⟨x₀, hx₀⟩ := hu_pos
  obtain ⟨p⟩ := hconn x x₀
  refine lt_of_le_of_ne (hu_nonneg x) fun hzero ↦ ?_
  have hwalk : ∀ {a c : X}, (supportGraph b hb).Walk a c → u a = 0 → u c = 0 := by
    intro a c qwalk ha
    induction qwalk with
    | nil => exact ha
    | cons hadj _ ih => exact ih (eq_zero_of_adj_of_superharmonic hb hu hu_nonneg hsuper ha hadj)
  linarith [hwalk p hzero.symm]

end HarnackPositivity

end WeightedGraph
