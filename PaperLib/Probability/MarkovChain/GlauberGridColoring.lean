module

public import PaperLib.Combinatorics.Grid.RectGrid
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.GroupActionMixing

/-!
# Single-Site Glauber Dynamics for Grid Colorings

Single-site uniform Glauber dynamics on proper $q$-colorings of the finite $m \times n$
rectangular grid graph `Combinatorics.Grid.rectGridGraph`.

At each step from a proper $q$-coloring $c$, a grid vertex $v \in \mathrm{Fin}\,m \times
\mathrm{Fin}\,n$ and a candidate color $k \in \mathrm{Fin}\,q$ are chosen uniformly at random. If
$k$ differs from $c(w)$ for every neighbor $w$ of $v$ in `Combinatorics.Grid.rectGridGraph`, the
chain updates the color at $v$ to $k$; otherwise the configuration remains unchanged.

## Main declarations

- `ProbabilityTheory.gridColoringEquivSubtype`: explicit equivalence between
  `(Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)` and the subtype of proper colorings,
  inducing `DecidableEq` and `Fintype` instances.
- `ProbabilityTheory.nontrivial_coloring`, `ProbabilityTheory.card_coloring_le`: a nonempty grid
  has two distinct proper $3$-colorings, and at most $3^{m n}$ of them.
- `ProbabilityTheory.glauberRecolor`, `ProbabilityTheory.glauberStep`: single-site recoloring
  and Glauber update proposal on proper grid colorings.
- `ProbabilityTheory.glauberGridColoringMatrix`: transition matrix of single-site uniform
  Glauber dynamics on proper $q$-colorings of the $m \times n$ rectangular grid.
- `ProbabilityTheory.isSymm_glauberGridColoringMatrix`,
  `ProbabilityTheory.isStochasticMatrix_glauberGridColoringMatrix`,
  `ProbabilityTheory.isReversibleMeasure_glauberGridColoringMatrix_uniformDist`,
  `ProbabilityTheory.isStationaryMeasure_glauberGridColoringMatrix_uniformDist`: matrix symmetry,
  row-stochasticity, detailed balance, and stationarity with respect to `uniformDist`.
- `ProbabilityTheory.glauberGridColoringMatrix_one_one_three_apply`,
  `ProbabilityTheory.isPrimitive_glauberGridColoringMatrix_one_one_three`,
  `ProbabilityTheory.mixingTime_glauberGridColoringMatrix_one_one_three`: unconditional
  base-case theorems under standard Lean axioms for $(m, n, q) = (1, 1, 3)$.
- `ProbabilityTheory.glauberGridColoringMatrix_two_one_two_eq_one`,
  `ProbabilityTheory.not_isIrreducible_glauberGridColoringMatrix_two_one_two`,
  `ProbabilityTheory.maxTvDist_glauberGridColoringMatrix_two_one_two`: unconditional
  sharpness theorems under standard Lean axioms showing that $2$-coloring Glauber dynamics on
  the $2 \times 1$ grid is frozen and never mixes.

## References

* Thomas C. Hull, Marcus Michelen, Corrine Yap, *On random locally flat-foldable origami*,
  arXiv:2502.04279 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped BigOperators Matrix
open Finset

namespace ProbabilityTheory

/-! ### 1. Finite type and decidable equality for rectangular grid colorings -/

section ColoringFintype

/-- Equivalence between proper $q$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$ and the
subtype of maps $\mathrm{Fin}\,m \times \mathrm{Fin}\,n \to \mathrm{Fin}\,q$ assigning distinct
colors to adjacent grid vertices. -/
@[expose] def gridColoringEquivSubtype (m n q : ℕ) :
    (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q) ≃
      {c : Fin m × Fin n → Fin q //
        ∀ u v, (Combinatorics.Grid.rectGridGraph m n).Adj u v → c u ≠ c v} where
  toFun c := ⟨c, fun _ _ h ↦ c.valid h⟩
  invFun c := SimpleGraph.Coloring.mk c.val fun h ↦ c.property _ _ h
  left_inv c := by ext v; rfl
  right_inv c := by ext v; rfl

/-- Definitional unfolding of `ProbabilityTheory.gridColoringEquivSubtype`. -/
lemma gridColoringEquivSubtype_def (m n q : ℕ) :
    gridColoringEquivSubtype m n q =
      { toFun := fun c ↦ ⟨c, fun _ _ h ↦ c.valid h⟩
        invFun := fun c ↦ SimpleGraph.Coloring.mk c.val fun h ↦ c.property _ _ h
        left_inv := fun c ↦ by ext v; rfl
        right_inv := fun c ↦ by ext v; rfl } := rfl

/-- Forward evaluation of `ProbabilityTheory.gridColoringEquivSubtype`. -/
@[simp, grind =]
lemma gridColoringEquivSubtype_apply {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)) (v : Fin m × Fin n) :
    (gridColoringEquivSubtype m n q c).val v = c v := rfl

/-- Inverse evaluation of `ProbabilityTheory.gridColoringEquivSubtype`. -/
@[simp, grind =]
lemma gridColoringEquivSubtype_symm_apply {m n q : ℕ}
    (c : {c : Fin m × Fin n → Fin q //
      ∀ u v, (Combinatorics.Grid.rectGridGraph m n).Adj u v → c u ≠ c v})
    (v : Fin m × Fin n) :
    ((gridColoringEquivSubtype m n q).symm c) v = c.val v := rfl

/-- Decidable equality on proper $q$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
instance instDecidableEqGridColoring (m n q : ℕ) :
    DecidableEq ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)) :=
  Equiv.decidableEq (gridColoringEquivSubtype m n q)

/-- Finiteness of the set of proper $q$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
instance instFintypeGridColoring (m n q : ℕ) :
    Fintype ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)) :=
  Fintype.ofEquiv _ (gridColoringEquivSubtype m n q).symm

/-- A grid with at least one cell has two distinct proper $3$-colorings: the parity
$2$-coloring and its shift by one. -/
theorem nontrivial_coloring {m n : ℕ} (hm : 1 ≤ m) (hn : 1 ≤ n) :
    Nontrivial ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3)) := by
  let c₀ : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun u ↦ if (u.1.val + u.2.val) % 2 = 0 then 0 else 1)
      fun {u v} hadj heq ↦ by
        rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def] at hadj
        split_ifs at heq <;> omega
  let c₁ : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3) :=
    SimpleGraph.Coloring.mk (fun u ↦ c₀ u + 1) fun {u v} hadj heq ↦
      c₀.valid hadj (add_right_cancel heq)
  refine ⟨c₀, c₁, fun h ↦ ?_⟩
  have hu := congrArg
    (fun c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3) ↦ c (⟨0, hm⟩, ⟨0, hn⟩)) h
  have h1 : (1 : Fin 3) = 0 := add_eq_left.mp hu.symm
  exact absurd h1 (by decide)

/-- A grid has at most $3^{m n}$ proper $3$-colorings. -/
theorem card_coloring_le (m n : ℕ) :
    Fintype.card ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3)) ≤ 3 ^ (m * n) := by
  have h := Fintype.card_le_of_injective
    (fun c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin 3) ↦ (c : Fin m × Fin n → Fin 3))
    DFunLike.coe_injective
  simpa using h

end ColoringFintype

/-! ### 2. Single-site recoloring and Glauber transition matrix -/

section GlauberMatrix

/-- Recolors a proper $q$-coloring $c$ of `Combinatorics.Grid.rectGridGraph` $m$ $n$ at vertex $v$
with color $k$, given that $k$ differs from $c(w)$ for every neighbor $w$ of $v$. -/
@[expose] def glauberRecolor {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q)
    (h : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w) :
    (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q) :=
  SimpleGraph.Coloring.mk (Function.update c v k) <| by
    intro u w hadj
    rcases eq_or_ne u v with huv | huv
    · subst huv
      have hwv : w ≠ u := ((Combinatorics.Grid.rectGridGraph m n).ne_of_adj hadj).symm
      simpa [Function.update_self, Function.update_of_ne hwv] using h w hadj
    · rcases eq_or_ne w v with hwv | hwv
      · subst hwv
        simpa [Function.update_self, Function.update_of_ne huv] using (h u hadj.symm).symm
      · simpa [Function.update_of_ne huv, Function.update_of_ne hwv] using c.valid hadj

/-- Definitional unfolding of `ProbabilityTheory.glauberRecolor`. -/
lemma glauberRecolor_def {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q)
    (h : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w) :
    glauberRecolor c v k h =
      SimpleGraph.Coloring.mk (Function.update c v k) (by
        intro u w hadj
        rcases eq_or_ne u v with huv | huv
        · subst huv
          have hwv : w ≠ u := ((Combinatorics.Grid.rectGridGraph m n).ne_of_adj hadj).symm
          simpa [Function.update_self, Function.update_of_ne hwv] using h w hadj
        · rcases eq_or_ne w v with hwv | hwv
          · subst hwv
            simpa [Function.update_self, Function.update_of_ne huv] using (h u hadj.symm).symm
          · simpa [Function.update_of_ne huv, Function.update_of_ne hwv] using c.valid hadj) :=
  rfl

/-- Pointwise color evaluation of `ProbabilityTheory.glauberRecolor`. -/
@[simp, grind =]
lemma glauberRecolor_apply {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q)
    (h : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w)
    (u : Fin m × Fin n) :
    glauberRecolor c v k h u = if u = v then k else c u :=
  Function.update_apply c v k u

/-- Deterministic outcome of proposing color $k$ at vertex $v$ from proper coloring $c$: updates
$v$ to $k$ when valid, and retains $c$ otherwise. -/
@[expose] def glauberStep {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) :
    (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q) :=
  if h : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w then
    glauberRecolor c v k h
  else c

/-- Definitional unfolding of `ProbabilityTheory.glauberStep`. -/
lemma glauberStep_def {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) :
    glauberStep c v k =
      if h : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w then
        glauberRecolor c v k h
      else c := rfl

/-- Pointwise color evaluation of `ProbabilityTheory.glauberStep`. -/
@[simp, grind =]
lemma glauberStep_apply {m n q : ℕ}
    (c : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
    (v : Fin m × Fin n) (k : Fin q) (u : Fin m × Fin n) :
    glauberStep c v k u =
      if ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → k ≠ c w then
        if u = v then k else c u
      else c u := by
  rw [glauberStep_def]
  split_ifs with h1 h2
  · simp [glauberRecolor_apply, h2]
  · simp [glauberRecolor_apply, h2]
  · rfl

/-- Transition matrix of single-site uniform Glauber dynamics on proper $q$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$. -/
@[expose] noncomputable def glauberGridColoringMatrix (m n q : ℕ) :
    Matrix ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))
      ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)) ℝ :=
  Matrix.of fun c c' ↦
    (1 / ((m * n * q : ℕ) : ℝ)) *
      ((Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
        glauberStep c p.1 p.2 = c').card : ℝ)

/-- Definitional unfolding of `ProbabilityTheory.glauberGridColoringMatrix`. -/
lemma glauberGridColoringMatrix_def (m n q : ℕ) :
    glauberGridColoringMatrix m n q =
      Matrix.of fun c c' ↦
        (1 / ((m * n * q : ℕ) : ℝ)) *
          ((Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
            glauberStep c p.1 p.2 = c').card : ℝ) := rfl

/-- Entrywise evaluation of `ProbabilityTheory.glauberGridColoringMatrix`. -/
@[simp, grind =]
lemma glauberGridColoringMatrix_apply (m n q : ℕ)
    (c c' : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)) :
    glauberGridColoringMatrix m n q c c' =
      (1 / ((m * n * q : ℕ) : ℝ)) *
        ((Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
          glauberStep c p.1 p.2 = c').card : ℝ) := rfl

private lemma glauberStep_ne_involution {m n q : ℕ}
    {c c' : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q)}
    (hne : c ≠ c') {v : Fin m × Fin n} {k : Fin q}
    (hstep : glauberStep c v k = c') :
    k = c' v ∧ glauberStep c' v (c v) = c := by
  rw [glauberStep_def] at hstep
  split_ifs at hstep with h
  · have hk : k = c' v := by
      have hv := DFunLike.congr_fun hstep v
      rw [glauberRecolor_apply] at hv
      simp only [↓reduceIte] at hv
      exact hv
    have h' : ∀ w, (Combinatorics.Grid.rectGridGraph m n).Adj v w → c v ≠ c' w := by
      intro w hadj
      have hwv : w ≠ v := ((Combinatorics.Grid.rectGridGraph m n).ne_of_adj hadj).symm
      have hcw : c' w = c w := by
        have hw := DFunLike.congr_fun hstep w
        rw [glauberRecolor_apply] at hw
        simp only [hwv, ↓reduceIte] at hw
        exact hw.symm
      rw [hcw]
      exact c.valid hadj
    have hback : glauberStep c' v (c v) = c := by
      rw [glauberStep_def, dite_eq_left h']
      ext u
      rcases eq_or_ne u v with rfl | huv
      · simp [glauberRecolor_apply]
      · have hu := DFunLike.congr_fun hstep u
        rw [glauberRecolor_apply] at hu
        simp only [huv, ↓reduceIte] at hu
        rw [glauberRecolor_apply]
        simp only [huv, ↓reduceIte]
        exact congrArg Fin.val hu.symm
    exact ⟨hk, hback⟩
  · exact False.elim (hne hstep)

/-- Single-site Glauber dynamics on grid $q$-colorings has a symmetric transition matrix. -/
theorem isSymm_glauberGridColoringMatrix (m n q : ℕ) :
    (glauberGridColoringMatrix m n q).IsSymm := by
  ext c' c
  rw [Matrix.transpose_apply]
  rcases eq_or_ne c c' with rfl | hne
  · rfl
  · simp only [glauberGridColoringMatrix_apply]
    congr 2
    refine Finset.card_bij (fun p _ ↦ (p.1, c p.1)) ?_ ?_ ?_
    · intro p hp
      rw [Finset.mem_filter] at hp ⊢
      exact ⟨Finset.mem_univ _, (glauberStep_ne_involution hne hp.2).2⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      rw [Finset.mem_filter] at hp₁ hp₂
      have hv : p₁.1 = p₂.1 := (Prod.mk.inj heq).1
      have hk1 : p₁.2 = c' p₁.1 := (glauberStep_ne_involution hne hp₁.2).1
      have hk2 : p₂.2 = c' p₂.1 := (glauberStep_ne_involution hne hp₂.2).1
      exact Prod.ext hv (by rw [hk1, hk2, hv])
    · intro q_pair hq
      rw [Finset.mem_filter] at hq
      obtain ⟨hk, hback⟩ := glauberStep_ne_involution hne.symm hq.2
      refine ⟨(q_pair.1, c' q_pair.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hback⟩, ?_⟩
      exact Prod.ext rfl hk.symm

/-- For positive grid dimensions $m, n \ge 1$ and $q \ge 1$ colors, `glauberGridColoringMatrix` is
row-stochastic. -/
theorem isStochasticMatrix_glauberGridColoringMatrix {m n q : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    IsStochasticMatrix (glauberGridColoringMatrix m n q) := by
  refine ⟨fun c c' ↦ ?_, fun c ↦ ?_⟩
  · rw [glauberGridColoringMatrix_apply]
    positivity
  · simp only [glauberGridColoringMatrix_apply, ← Finset.mul_sum, ← Nat.cast_sum]
    have hsum :
        (∑ c' : (Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q),
          (Finset.univ.filter fun p : (Fin m × Fin n) × Fin q ↦
            glauberStep c p.1 p.2 = c').card) = m * n * q := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (s := (Finset.univ : Finset ((Fin m × Fin n) × Fin q)))
        (t := (Finset.univ : Finset ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))))
        (f := fun p ↦ glauberStep c p.1 p.2) (fun _ _ ↦ Finset.mem_univ _)
      simp only [Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at hfib
      exact hfib.symm
    have hpos : (0 : ℝ) < ((m * n * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_pos (Nat.mul_pos hm hn) hq
    rw [hsum, one_div_mul_cancel hpos.ne']

/-- The uniform distribution on proper $q$-colorings of `Combinatorics.Grid.rectGridGraph` $m$ $n$
satisfies detailed balance for `glauberGridColoringMatrix`. -/
theorem isReversibleMeasure_glauberGridColoringMatrix_uniformDist (m n q : ℕ) :
    IsReversibleMeasure (glauberGridColoringMatrix m n q)
      (uniformDist ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))) := by
  intro c c'
  simp only [uniformDist_apply]
  rw [(isSymm_glauberGridColoringMatrix m n q).apply c' c]

/-- For $m, n, q \ge 1$, the uniform distribution on proper $q$-colorings of
`Combinatorics.Grid.rectGridGraph` $m$ $n$ is stationary for `glauberGridColoringMatrix`. -/
theorem isStationaryMeasure_glauberGridColoringMatrix_uniformDist {m n q : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) (hq : 1 ≤ q) :
    IsStationaryMeasure (glauberGridColoringMatrix m n q)
      (uniformDist ((Combinatorics.Grid.rectGridGraph m n).Coloring (Fin q))) :=
  (isReversibleMeasure_glauberGridColoringMatrix_uniformDist m n q).isStationaryMeasure
    (isStochasticMatrix_glauberGridColoringMatrix hm hn hq)

end GlauberMatrix

/-! ### 3. Unconditional base-case and sharpness theorems under standard Lean axioms -/

section StandardAxiomWitnesses

private def singletonGridColoringEquiv :
    Fin 3 ≃ (Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3) where
  toFun k := SimpleGraph.Coloring.mk (fun _ ↦ k) fun {u v} hadj ↦
    False.elim ((Combinatorics.Grid.rectGridGraph 1 1).ne_of_adj hadj (Subsingleton.elim u v))
  invFun c := c (0, 0)
  left_inv k := rfl
  right_inv c := by
    ext u
    have hu : u = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim u _
    rw [hu]
    rfl

private lemma card_gridColoring_one_one_three :
    Fintype.card ((Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3)) = 3 := by
  rw [← Fintype.card_congr singletonGridColoringEquiv, Fintype.card_fin]

/-- Entrywise transition probability for $(m, n, q) = (1, 1, 3)$: every step jumps uniformly
to any of the $3$ proper colorings with probability $1 / 3$. -/
theorem glauberGridColoringMatrix_one_one_three_apply
    (c c' : (Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3)) :
    glauberGridColoringMatrix 1 1 3 c c' = 1 / 3 := by
  rw [glauberGridColoringMatrix_apply]
  have hfilter :
      (Finset.univ.filter fun p : (Fin 1 × Fin 1) × Fin 3 ↦
        glauberStep c p.1 p.2 = c') = {(((0 : Fin 1), (0 : Fin 1)), c' (0, 0))} := by
    ext p
    rw [Finset.mem_filter, Finset.mem_singleton]
    refine ⟨fun ⟨_, hp⟩ ↦ ?_, fun hp ↦ ⟨Finset.mem_univ _, ?_⟩⟩
    · have hp1 : p.1 = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim p.1 _
      have hvalid : ∀ w, (Combinatorics.Grid.rectGridGraph 1 1).Adj p.1 w → p.2 ≠ c w :=
        fun w hadj ↦ False.elim
          ((Combinatorics.Grid.rectGridGraph 1 1).ne_of_adj hadj (Subsingleton.elim p.1 w))
      have hk : p.2 = c' (0, 0) := by
        have h0 := DFunLike.congr_fun hp (0, 0)
        simpa [glauberStep_apply, hvalid, hp1] using h0
      exact Prod.ext hp1 hk
    · subst hp
      ext u
      have hu : u = ((0 : Fin 1), (0 : Fin 1)) := Subsingleton.elim u _
      simp [glauberStep_apply, hu]
  rw [hfilter, Finset.card_singleton]
  norm_num

/-- Base-case primitivity witness: `glauberGridColoringMatrix 1 1 3` is primitive (all entries are
strictly positive at step $1$). -/
theorem isPrimitive_glauberGridColoringMatrix_one_one_three :
    (glauberGridColoringMatrix 1 1 3).IsPrimitive := by
  refine ⟨(isStochasticMatrix_glauberGridColoringMatrix le_rfl le_rfl (by decide)).nonneg,
    1, Nat.one_pos, fun c c' ↦ ?_⟩
  rw [pow_one, glauberGridColoringMatrix_one_one_three_apply]
  norm_num

/-- Base-case mixing-time witness under standard Lean axioms: for $(m, n, q) = (1, 1, 3)$, the
mixing time to $1 / 4$ equals $1$ and satisfies the $1^4 \cdot 1^9$ upper bound with constant
$1$. -/
theorem mixingTime_glauberGridColoringMatrix_one_one_three :
    (glauberGridColoringMatrix 1 1 3).mixingTime
        (uniformDist ((Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3))) (1 / 4) = 1 ∧
      ((glauberGridColoringMatrix 1 1 3).mixingTime
        (uniformDist ((Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3)))
        (1 / 4) : ℝ) ≤ (1 : ℝ) ^ 4 * (1 : ℝ) ^ 9 := by
  have _ : Nonempty ((Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3)) :=
    ⟨singletonGridColoringEquiv 0⟩
  let P := glauberGridColoringMatrix 1 1 3
  let π := uniformDist ((Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3))
  have hπ : ∀ c, π c = 1 / 3 := fun c ↦ by
    simp [π, uniformDist_apply, card_gridColoring_one_one_three]
  have hP1 : P.maxTvDist π 1 ≤ 1 / 4 := by
    refine Matrix.maxTvDist_le_of_forall (by norm_num) fun ν hν ↦ ?_
    have hrow : ν ᵥ* P ^ 1 = π := by
      ext c'
      simp only [P, pow_one, Matrix.vecMul, dotProduct,
        glauberGridColoringMatrix_one_one_three_apply, ← Finset.sum_mul, hν.sum_eq_one,
        one_mul, hπ c']
    rw [hrow, tvDistVec_self]
    norm_num
  have hmix_le : P.mixingTime π (1 / 4) ≤ 1 := Matrix.mixingTime_le_of_le hP1
  have hmix_pos : ¬ P.mixingTime π (1 / 4) < 1 := by
    intro hlt
    have hstoch := isStochasticMatrix_glauberGridColoringMatrix (m := 1) (n := 1) (q := 3)
      le_rfl le_rfl (by decide)
    have hstat := isStationaryMeasure_glauberGridColoringMatrix_uniformDist (m := 1) (n := 1)
      (q := 3) le_rfl le_rfl (by decide)
    have hprob : IsProbDist π := isProbDist_uniformDist _
    have hmem := isPrimitive_glauberGridColoringMatrix_one_one_three.maxTvDist_mixingTime_le
      hstoch hstat hprob (by norm_num : (0 : ℝ) < 1 / 4)
    change P.maxTvDist π (P.mixingTime π (1 / 4)) ≤ 1 / 4 at hmem
    rw [Nat.lt_one_iff.mp hlt, Matrix.maxTvDist_eq_sup'] at hmem
    let c₀ := singletonGridColoringEquiv 0
    have hc₀ := (Finset.le_sup'
      (f := fun c ↦ tvDistVec ((P ^ 0) c) π) (Finset.mem_univ c₀)).trans hmem
    have htv0 : tvDistVec ((P ^ 0) c₀) π = 2 / 3 := by
      rw [tvDistVec_apply]
      have hsum :
          (∑ c : (Combinatorics.Grid.rectGridGraph 1 1).Coloring (Fin 3),
            |(P ^ 0) c₀ c - π c|) =
          ∑ k : Fin 3, |(P ^ 0) c₀ (singletonGridColoringEquiv k) -
            π (singletonGridColoringEquiv k)| :=
        (Fintype.sum_equiv singletonGridColoringEquiv _ _ fun _ ↦ rfl).symm
      rw [hsum, Fin.sum_univ_three]
      have h01 : singletonGridColoringEquiv 0 ≠ singletonGridColoringEquiv 1 :=
        singletonGridColoringEquiv.injective.ne (by decide)
      have h02 : singletonGridColoringEquiv 0 ≠ singletonGridColoringEquiv 2 :=
        singletonGridColoringEquiv.injective.ne (by decide)
      simp only [c₀, pow_zero, Matrix.one_apply, ↓reduceIte, h01, h02, hπ]
      norm_num
    linarith
  have hmix_eq : P.mixingTime π (1 / 4) = 1 := by omega
  refine ⟨hmix_eq, ?_⟩
  rw [hmix_eq]
  norm_num

private def twoGridColoringZero : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2) :=
  Combinatorics.Grid.rectGridColoring 2 1

private def twoGridColoringOne : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2) :=
  SimpleGraph.Coloring.mk (fun u ↦ 1 - Combinatorics.Grid.rectGridParity u) fun hadj ↦ by
    have hne := Combinatorics.Grid.rectGridParity_ne_of_adj hadj
    omega

private lemma twoGridColoring_adj :
    (Combinatorics.Grid.rectGridGraph 2 1).Adj
      ((0 : Fin 2), (0 : Fin 1)) ((1 : Fin 2), (0 : Fin 1)) := by
  rw [Combinatorics.Grid.rectGridGraph_adj, Combinatorics.Grid.rectGridDist_def]
  decide

private lemma twoGridColoring_cases
    (c : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2)) :
    c = twoGridColoringZero ∨ c = twoGridColoringOne := by
  have hne : c ((0 : Fin 2), (0 : Fin 1)) ≠ c ((1 : Fin 2), (0 : Fin 1)) :=
    c.valid twoGridColoring_adj
  have h0 : c ((0 : Fin 2), (0 : Fin 1)) = 0 ∨ c ((0 : Fin 2), (0 : Fin 1)) = 1 := by omega
  have hu_cases : ∀ u : Fin 2 × Fin 1,
      u = ((0 : Fin 2), (0 : Fin 1)) ∨ u = ((1 : Fin 2), (0 : Fin 1)) := by
    rintro ⟨⟨i, hi⟩, ⟨j, hj⟩⟩
    have hj0 : j = 0 := by omega
    subst hj0
    rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  rcases h0 with h00 | h01
  · left
    have h11 : c ((1 : Fin 2), (0 : Fin 1)) = 1 := by omega
    ext u
    rcases hu_cases u with rfl | rfl
    · simp [twoGridColoringZero, h00, Combinatorics.Grid.rectGridParity_def]
    · simp [twoGridColoringZero, h11, Combinatorics.Grid.rectGridParity_def]
  · right
    have h10 : c ((1 : Fin 2), (0 : Fin 1)) = 0 := by omega
    ext u
    rcases hu_cases u with rfl | rfl
    · rw [h01]
      rfl
    · rw [h10]
      rfl

private lemma twoGridColoringZero_ne_one : twoGridColoringZero ≠ twoGridColoringOne := by
  intro h
  have hv := DFunLike.congr_fun h ((0 : Fin 2), (0 : Fin 1))
  have h0 : twoGridColoringZero ((0 : Fin 2), (0 : Fin 1)) = 0 := rfl
  have h1 : twoGridColoringOne ((0 : Fin 2), (0 : Fin 1)) = 1 := rfl
  rw [h0, h1] at hv
  exact absurd hv (by decide)

private def twoGridColoringEquiv :
    Fin 2 ≃ (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2) where
  toFun k := if k = 0 then twoGridColoringZero else twoGridColoringOne
  invFun c := if c = twoGridColoringZero then 0 else 1
  left_inv k := by
    fin_cases k
    · simp
    · simp [twoGridColoringZero_ne_one.symm]
  right_inv c := by
    rcases twoGridColoring_cases c with rfl | rfl
    · simp
    · simp [twoGridColoringZero_ne_one.symm]

private lemma card_gridColoring_two_one_two :
    Fintype.card ((Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2)) = 2 := by
  rw [← Fintype.card_congr twoGridColoringEquiv, Fintype.card_fin]

private lemma glauberStep_two_one_two_eq_self
    (c : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2))
    (v : Fin 2 × Fin 1) (k : Fin 2) :
    glauberStep c v k = c := by
  rw [glauberStep_def]
  split_ifs with h
  · ext u
    rw [glauberRecolor_apply]
    split_ifs with huv
    · subst huv
      rcases u with ⟨u1, u2⟩
      rcases twoGridColoring_cases c with rfl | rfl <;>
        fin_cases u1 <;> fin_cases u2 <;> fin_cases k
      · rfl
      · exact False.elim (h _ twoGridColoring_adj rfl)
      · exact False.elim (h _ twoGridColoring_adj.symm rfl)
      · rfl
      · exact False.elim (h _ twoGridColoring_adj rfl)
      · rfl
      · rfl
      · exact False.elim (h _ twoGridColoring_adj.symm rfl)
    · rfl
  · rfl

/-- Sharpness counterexample for $q = 2$: on the $2 \times 1$ rectangular grid, every neighbor of a
vertex already uses the complementary color, so single-site $2$-coloring Glauber dynamics is the
identity matrix `1`. -/
theorem glauberGridColoringMatrix_two_one_two_eq_one :
    glauberGridColoringMatrix 2 1 2 = 1 := by
  ext c c'
  rw [glauberGridColoringMatrix_apply, Matrix.one_apply]
  simp_rw [glauberStep_two_one_two_eq_self]
  by_cases hcc : c = c'
  · subst hcc
    simp
  · simp [hcc]

/-- Sharpness counterexample for $q = 2$: `glauberGridColoringMatrix 2 1 2` is not irreducible. -/
theorem not_isIrreducible_glauberGridColoringMatrix_two_one_two :
    ¬ (glauberGridColoringMatrix 2 1 2).IsIrreducible := by
  intro hIrr
  obtain ⟨m, _, hm⟩ := hIrr.hasAccess twoGridColoringZero twoGridColoringOne
  rw [glauberGridColoringMatrix_two_one_two_eq_one, one_pow,
    Matrix.one_apply_ne twoGridColoringZero_ne_one] at hm
  exact lt_irrefl 0 hm

/-- Sharpness counterexample for $q = 2$: `glauberGridColoringMatrix 2 1 2` stays at constant
total-variation distance $1 / 2$ from the uniform distribution for every $t \in \mathbb{N}$. -/
theorem maxTvDist_glauberGridColoringMatrix_two_one_two (t : ℕ) :
    (glauberGridColoringMatrix 2 1 2).maxTvDist
      (uniformDist ((Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2))) t = 1 / 2 := by
  have _ : Nonempty ((Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2)) :=
    ⟨twoGridColoringZero⟩
  let P := glauberGridColoringMatrix 2 1 2
  let π := uniformDist ((Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2))
  have hπ : ∀ c, π c = 1 / 2 := fun c ↦ by
    simp [π, uniformDist_apply, card_gridColoring_two_one_two]
  have hPt : P ^ t = 1 := by
    rw [show P = 1 from glauberGridColoringMatrix_two_one_two_eq_one, one_pow]
  have hrow (c : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2)) :
      tvDistVec ((P ^ t) c) π = 1 / 2 := by
    rw [hPt, tvDistVec_apply]
    have hsum :
        (∑ d : (Combinatorics.Grid.rectGridGraph 2 1).Coloring (Fin 2),
          |(1 : Matrix _ _ ℝ) c d - π d|) =
        ∑ k : Fin 2, |(1 : Matrix _ _ ℝ) c (twoGridColoringEquiv k) -
          π (twoGridColoringEquiv k)| :=
      (Fintype.sum_equiv twoGridColoringEquiv _ _ fun _ ↦ rfl).symm
    rw [hsum, Fin.sum_univ_two]
    simp only [twoGridColoringEquiv, Equiv.coe_fn_mk, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      Matrix.one_apply, hπ]
    rcases twoGridColoring_cases c with rfl | rfl
    · simp [twoGridColoringZero_ne_one]
      norm_num
    · simp [twoGridColoringZero_ne_one.symm]
      norm_num
  change P.maxTvDist π t = 1 / 2
  rw [Matrix.maxTvDist_eq_sup']
  simp_rw [hrow]
  exact Finset.sup'_const Finset.univ_nonempty _

end StandardAxiomWitnesses

end ProbabilityTheory
