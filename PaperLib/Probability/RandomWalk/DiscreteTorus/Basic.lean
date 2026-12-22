module

public import PaperLib.Probability.InteractingParticleSystem.HeatKernelComparison
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Combinatorics.SimpleGraph.Metric

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue

/-! # Nearest-Neighbor Graph, Lazy Simple Random Walk, and Dirichlet Form on Discrete Tori
On the $d$-dimensional finite discrete torus $(\mathbb{Z}/N\mathbb{Z})^d$ modeled canonically as
`Fin d → ZMod N`, this module develops the nearest-neighbor graph geometry, the continuous-time
lazy simple random walk rate kernel, generator, and heat-kernel symmetries, the uniform stationary
law, and the reversible Dirichlet form:
1. **Discrete torus graph `SimpleGraph.discreteTorusGraph`**: loopless nearest-neighbor adjacency
   for arbitrary `d N : ℕ`, decidability, translation, reflection, coordinate-sign, and
   coordinate-permutation symmetries, unit-step characterization for `2 ≤ N`, the signed coordinate
   neighbor bijection `SimpleGraph.discreteTorusNeighborEquiv` and regularity of degree `2 * d` for
   `3 ≤ N`, the `N = 2` hypercube-collapse degree `d` and sharpness counterexample, degree `0` at
   `N = 1`, connectedness for `[NeZero N]`, and translation/negation/permutation-invariant graph
   metric properties.
2. **Continuous-time torus SRW rate, generator, heat kernel, uniform law, and Dirichlet form**:
   `ProbabilityTheory.torusSrwRate` assigning rate `1 / 2` to each torus edge, linear ODE
   uniqueness and permutation equivariance for `ProbabilityTheory.jumpSemigroup` and
   `ProbabilityTheory.heatKernelMatrix`, generator coordinate decompositions, translation and
   negation invariance of the heat kernel, the uniform law `ProbabilityTheory.torusUniform`, and
   the reversible Dirichlet form `ProbabilityTheory.torusDirichletForm` with bilinear and quadratic
   Green–Gauss summation by parts, kernel characterization via connectedness, convexity, and finite
   and Bochner integral Jensen inequalities.
3. **Canonical multigraph coordinate-step SRW rate, discrete Laplacian, and heat kernel**:
   `ProbabilityTheory.torusStepRate1D`, `ProbabilityTheory.torusStepRate`,
   `ProbabilityTheory.discreteTorusSrwLaplacian`, `ProbabilityTheory.discreteTorusSrwKernel1D`, and
   `ProbabilityTheory.discreteTorusSrwKernel` on `Fin d → ZMod N` (with exact `+1` and `-1` step
   rates including at `N = 2`), together with self-adjointness, time-rate scaling, coordinate
   tensorization, Chapman–Kolmogorov semigroup, forward heat ODE, and exact bridges to
   `ProbabilityTheory.torusSrwRate`.

## Main declarations

* `SimpleGraph.discreteTorusGraph`, `SimpleGraph.discreteTorusTranslateIso`,
  `SimpleGraph.discreteTorusNegIso`, `SimpleGraph.discreteTorusPermIso`,
  `SimpleGraph.discreteTorusNeighborEquiv`, `SimpleGraph.discreteTorusGraph_degree_of_three_le`,
  `SimpleGraph.isRegularOfDegree_discreteTorusGraph`, `SimpleGraph.discreteTorusGraph_degree_two`,
  `SimpleGraph.not_isRegularOfDegree_two_mul_discreteTorusGraph_two`,
  `SimpleGraph.connected_discreteTorusGraph`.
* `ProbabilityTheory.torusSrwRate`, `ProbabilityTheory.eq_jumpSemigroup_of_hasDerivAt`,
  `ProbabilityTheory.jumpSemigroup_comp_equiv`, `ProbabilityTheory.heatKernelMatrix_equiv`,
  `ProbabilityTheory.jumpGenerator_torusSrwRate_eq_sum_neighborFinset`,
  `ProbabilityTheory.jumpGenerator_torusSrwRate_eq_sum_coord`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_symm`,
  `ProbabilityTheory.isProbDist_heatKernelMatrix_torusSrwRate_row`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_add_right`,
  `ProbabilityTheory.heatKernelMatrix_torusSrwRate_neg`.
* `ProbabilityTheory.torusUniform`, `ProbabilityTheory.isProbDist_torusUniform`,
`ProbabilityTheory.torusDirichletForm`, `ProbabilityTheory.sum_mul_neg_jumpGenerator_torusSrwRate`,
`ProbabilityTheory.torusDirichletForm_eq_neg_sum_mul_jumpGenerator`,
`ProbabilityTheory.torusDirichletForm_eq_zero_iff`,
`ProbabilityTheory.convexOn_torusDirichletForm`, `ProbabilityTheory.torusDirichletForm_sum_le`,
`ProbabilityTheory.torusDirichletForm_integral_le`.
* `ProbabilityTheory.torusStepRate1D`, `ProbabilityTheory.torusStepRate`,
  `ProbabilityTheory.discreteTorusSrwLaplacian`, `ProbabilityTheory.discreteTorusSrwKernel1D`,
  `ProbabilityTheory.discreteTorusSrwKernel`, `ProbabilityTheory.jumpGenerator_torusStepRate`,
  `ProbabilityTheory.discreteTorusSrwKernel_eq_prod`,
  `ProbabilityTheory.hasDerivAt_discreteTorusSrwKernel`,
  `ProbabilityTheory.discreteTorusSrwKernel_eq_heatKernelMatrix_torusSrwRate`.

## References

* Federico Sau, *Concentration and local smoothness of the averaging process*, arXiv:2311.14176
  (2023) (source licensed under CC BY 4.0). -/

public section

noncomputable section

open MeasureTheory Set

/-! ### 1. Discrete Torus Graph, Symmetries, Degree Regimes, Connectedness, and Metric -/

namespace SimpleGraph

section DiscreteTorusGraph

/-- The nearest-neighbor discrete torus graph on `Fin d → ZMod N`, where `x` and `y` are adjacent
iff `x ≠ y` and `y` is obtained from `x` by shifting a single coordinate by `1` or `-1`. Including
`x ≠ y` ensures looplessness unconditionally for every `d N : ℕ` (including `N = 1`). -/
@[expose] def discreteTorusGraph (d N : ℕ) : SimpleGraph (Fin d → ZMod N) where
  Adj x y :=
    ∃ (i : Fin d) (s : ZMod N), (s = 1 ∨ s = -1) ∧ x ≠ y ∧ y = Function.update x i (x i + s)
  symm := ⟨fun x y ↦ by
    rintro ⟨i, s, hs, hne, rfl⟩
    refine ⟨i, -s, by rcases hs with rfl | rfl <;> simp, hne.symm, ?_⟩
    rw [Function.update_self, add_neg_cancel_right, Function.update_idem, Function.update_eq_self]⟩
  loopless := ⟨fun x ⟨_, _, _, hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_def (d N : ℕ) :
    (discreteTorusGraph d N).Adj = fun x y ↦
      ∃ (i : Fin d) (s : ZMod N), (s = 1 ∨ s = -1) ∧ x ≠ y ∧ y = Function.update x i (x i + s) :=
  rfl

/-- Adjacency characterization for `SimpleGraph.discreteTorusGraph`. -/
@[simp, grind =]
theorem discreteTorusGraph_adj (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj x y ↔
      ∃ (i : Fin d) (s : ZMod N), (s = 1 ∨ s = -1) ∧ x ≠ y ∧ y = Function.update x i (x i + s) :=
  Iff.rfl

private lemma update_add_iff_sub_eq_single {d N : ℕ} (x y : Fin d → ZMod N) (i : Fin d)
    (s : ZMod N) : y = Function.update x i (x i + s) ↔ y - x = Pi.single i s := by
  simp only [funext_iff, Pi.sub_apply]
  refine forall_congr' fun j ↦ ?_
  by_cases hji : j = i
  · subst hji; simp [sub_eq_iff_eq_add']
  · simp [hji, sub_eq_zero]

/-- Difference-vector characterization of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_iff_sub_eq_single (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj x y ↔
      x ≠ y ∧ ∃ (i : Fin d) (s : ZMod N), (s = 1 ∨ s = -1) ∧ y - x = Pi.single i s := by
  rw [discreteTorusGraph_adj]
  exact ⟨fun ⟨i, s, hs, hne, hy⟩ ↦ ⟨hne, i, s, hs, (update_add_iff_sub_eq_single x y i s).mp hy⟩,
    fun ⟨hne, i, s, hs, hy⟩ ↦ ⟨i, s, hs, hne, (update_add_iff_sub_eq_single x y i s).mpr hy⟩⟩

/-- Coordinatewise characterization of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_iff_exists_coord (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj x y ↔
      x ≠ y ∧ ∃ i : Fin d, (y i = x i + 1 ∨ y i = x i - 1) ∧ ∀ j ≠ i, y j = x j := by
  rw [discreteTorusGraph_adj]
  constructor
  · rintro ⟨i, s, hs, hne, rfl⟩
    refine ⟨hne, i, ?_, fun j hj ↦ Function.update_of_ne hj _ _⟩
    rcases hs with rfl | rfl
    · exact Or.inl (Function.update_self i (x i + 1) x)
    · exact Or.inr (by rw [Function.update_self, sub_eq_add_neg])
  · rintro ⟨hne, i, hyi, hyj⟩
    rcases hyi with h1 | h2
    · refine ⟨i, 1, Or.inl rfl, hne, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa using h1
      · simp [hji, hyj j hji]
    · refine ⟨i, -1, Or.inr rfl, hne, funext fun j ↦ ?_⟩
      by_cases hji : j = i
      · subst hji; simpa [sub_eq_add_neg] using h2
      · simp [hji, hyj j hji]

/-- Decidability of adjacency in `SimpleGraph.discreteTorusGraph d N` for arbitrary `d N : ℕ`. -/
instance instDecidableRelDiscreteTorusGraphAdj (d N : ℕ) :
    DecidableRel (discreteTorusGraph d N).Adj := fun x y ↦
  decidable_of_iff
    (x ≠ y ∧ ∃ i : Fin d,
      y = Function.update x i (x i + 1) ∨ y = Function.update x i (x i + (-1))) <| by
    rw [discreteTorusGraph_adj]
    constructor
    · rintro ⟨hne, i, h1 | h2⟩
      · exact ⟨i, 1, Or.inl rfl, hne, h1⟩
      · exact ⟨i, -1, Or.inr rfl, hne, h2⟩
    · rintro ⟨i, s, rfl | rfl, hne, hy⟩
      · exact ⟨hne, i, Or.inl hy⟩
      · exact ⟨hne, i, Or.inr hy⟩

/-- Right translation invariance of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_add_right (d N : ℕ) (x y z : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj (x + z) (y + z) ↔ (discreteTorusGraph d N).Adj x y := by
  rw [discreteTorusGraph_adj_iff_sub_eq_single, discreteTorusGraph_adj_iff_sub_eq_single,
    add_sub_add_right_eq_sub]
  simp

/-- Left translation invariance of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_add_left (d N : ℕ) (x y z : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj (z + x) (z + y) ↔ (discreteTorusGraph d N).Adj x y := by
  rw [add_comm z x, add_comm z y, discreteTorusGraph_adj_add_right]

/-- Reduction of adjacency in `SimpleGraph.discreteTorusGraph` to origin adjacency of `x - y`. -/
theorem discreteTorusGraph_adj_sub_iff (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj x y ↔ (discreteTorusGraph d N).Adj (x - y) 0 := by
  simpa [sub_eq_add_neg] using (discreteTorusGraph_adj_add_right d N x y (-y)).symm

/-- Reflection (negation) invariance of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_neg (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj (-x) (-y) ↔ (discreteTorusGraph d N).Adj x y := by
  rw [discreteTorusGraph_adj_iff_sub_eq_single, discreteTorusGraph_adj_iff_sub_eq_single,
    neg_inj.ne]
  refine and_congr_right' ⟨?_, ?_⟩ <;>
  · rintro ⟨i, s, hs, hsub⟩
    refine ⟨i, -s, by rcases hs with rfl | rfl <;> simp, ?_⟩
    simpa [sub_eq_add_neg, add_comm, Pi.single_neg] using congrArg Neg.neg hsub

/-- Coordinatewise sign-reflection invariance of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_sign_mul {d N : ℕ} {σ : Fin d → ZMod N}
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj (σ * x) (σ * y) ↔ (discreteTorusGraph d N).Adj x y := by
  have hsq : ∀ i, σ i * σ i = 1 := fun i ↦ by rcases hσ i with hi | hi <;> simp [hi]
  have hinv : ∀ z : Fin d → ZMod N, σ * (σ * z) = z := fun z ↦
    funext fun i ↦ by simp [← mul_assoc, hsq i]
  have hstep : ∀ u v : Fin d → ZMod N,
      (discreteTorusGraph d N).Adj u v → (discreteTorusGraph d N).Adj (σ * u) (σ * v) := by
    intro u v huv
    rw [discreteTorusGraph_adj_iff_sub_eq_single] at huv ⊢
    rcases huv with ⟨hne, i, s, hs, hsub⟩
    refine ⟨fun heq ↦ hne (by simpa [hinv] using congrArg (σ * ·) heq), i, σ i * s, ?_, ?_⟩
    · rcases hσ i with hi | hi <;> rcases hs with rfl | rfl <;> simp [hi]
    · ext j
      have hj := congrFun hsub j
      simp only [Pi.sub_apply] at hj
      by_cases hji : j = i
      · subst hji; simp [← mul_sub, hj]
      · rw [Pi.single_eq_of_ne hji] at hj
        simp [Pi.single_eq_of_ne hji, ← mul_sub, hj]
  exact ⟨fun h ↦ by simpa [hinv] using hstep (σ * x) (σ * y) h, hstep x y⟩

/-- Coordinate-permutation invariance of adjacency in `SimpleGraph.discreteTorusGraph`. -/
theorem discreteTorusGraph_adj_comp_equiv {d N : ℕ} (σ : Fin d ≃ Fin d) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj (x ∘ σ) (y ∘ σ) ↔ (discreteTorusGraph d N).Adj x y := by
  have hne_iff : x ∘ σ ≠ y ∘ σ ↔ x ≠ y :=
    not_congr ⟨fun h ↦ funext fun i ↦ by simpa using congrFun h (σ.symm i), fun h ↦ h ▸ rfl⟩
  rw [discreteTorusGraph_adj_iff_sub_eq_single, discreteTorusGraph_adj_iff_sub_eq_single, hne_iff]
  refine and_congr_right' ⟨?_, ?_⟩
  · rintro ⟨i, s, hs, hsub⟩
    refine ⟨σ i, s, hs, funext fun j ↦ ?_⟩
    simpa [Pi.single_apply, σ.symm_apply_eq] using congrFun hsub (σ.symm j)
  · rintro ⟨i, s, hs, hsub⟩
    refine ⟨σ.symm i, s, hs, funext fun j ↦ ?_⟩
    simpa [Pi.single_apply, σ.eq_symm_apply] using congrFun hsub (σ j)

/-- Right translation by `z` as a graph automorphism of `SimpleGraph.discreteTorusGraph d N`. -/
@[expose] def discreteTorusTranslateIso (d N : ℕ) (z : Fin d → ZMod N) :
    discreteTorusGraph d N ≃g discreteTorusGraph d N where
  toEquiv := Equiv.addRight z
  map_rel_iff' := discreteTorusGraph_adj_add_right d N _ _ z

@[simp, grind =] theorem discreteTorusTranslateIso_apply (d N : ℕ) (z x : Fin d → ZMod N) :
    discreteTorusTranslateIso d N z x = x + z := rfl

@[simp, grind =] theorem discreteTorusTranslateIso_symm_apply (d N : ℕ) (z x : Fin d → ZMod N) :
    (discreteTorusTranslateIso d N z).symm x = x - z :=
  sub_eq_add_neg x z ▸ rfl

/-- Negation as a graph automorphism of `SimpleGraph.discreteTorusGraph d N`. -/
@[expose] def discreteTorusNegIso (d N : ℕ) :
    discreteTorusGraph d N ≃g discreteTorusGraph d N where
  toEquiv := Equiv.neg (Fin d → ZMod N)
  map_rel_iff' := discreteTorusGraph_adj_neg d N _ _

@[simp, grind =] theorem discreteTorusNegIso_apply (d N : ℕ) (x : Fin d → ZMod N) :
    discreteTorusNegIso d N x = -x := rfl

@[simp, grind =] theorem discreteTorusNegIso_symm_apply (d N : ℕ) (x : Fin d → ZMod N) :
    (discreteTorusNegIso d N).symm x = -x := rfl

/-- Coordinate permutation by `σ : Fin d ≃ Fin d` as a graph automorphism of
`SimpleGraph.discreteTorusGraph d N`. -/
@[expose] def discreteTorusPermIso (d N : ℕ) (σ : Fin d ≃ Fin d) :
    discreteTorusGraph d N ≃g discreteTorusGraph d N where
  toEquiv :=
    { toFun := fun x ↦ x ∘ σ, invFun := fun x ↦ x ∘ σ.symm
      left_inv := fun x ↦ by ext i; simp
      right_inv := fun x ↦ by ext i; simp }
  map_rel_iff' {x y} := discreteTorusGraph_adj_comp_equiv σ x y

@[simp, grind =] theorem discreteTorusPermIso_apply (d N : ℕ) (σ : Fin d ≃ Fin d)
    (x : Fin d → ZMod N) : discreteTorusPermIso d N σ x = x ∘ σ := rfl

@[simp, grind =] theorem discreteTorusPermIso_symm_apply (d N : ℕ) (σ : Fin d ≃ Fin d)
    (x : Fin d → ZMod N) : (discreteTorusPermIso d N σ).symm x = x ∘ σ.symm := rfl

private lemma one_ne_zero_zmod_of_two_le {N : ℕ} (hN : 2 ≤ N) : (1 : ZMod N) ≠ 0 := by
  have _ : Fact (1 < N) := ⟨by omega⟩
  exact one_ne_zero

private lemma one_ne_neg_one_zmod_of_three_le {N : ℕ} (hN : 3 ≤ N) :
    (1 : ZMod N) ≠ (-1 : ZMod N) := by
  intro h
  have h2 : ((2 : ℕ) : ZMod N) = 0 := by
    simpa [one_add_one_eq_two] using congrArg (· + (1 : ZMod N)) h
  have hle : N ≤ 2 := Nat.le_of_dvd (by positivity) ((ZMod.natCast_eq_zero_iff 2 N).mp h2)
  omega

/-- For `2 ≤ N`, a vertex `x` is adjacent to `0` in `discreteTorusGraph d N` iff `x` is a signed
standard coordinate vector `Pi.single i s` with `s = 1` or `s = -1`. -/
theorem discreteTorusGraph_adj_zero_iff_of_two_le {d N : ℕ} (hN : 2 ≤ N) (x : Fin d → ZMod N) :
    (discreteTorusGraph d N).Adj x 0 ↔
      ∃ (i : Fin d) (s : ZMod N), (s = 1 ∨ s = -1) ∧ x = Pi.single i s := by
  rw [adj_comm, discreteTorusGraph_adj_iff_sub_eq_single]
  have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero_zmod_of_two_le hN
  constructor
  · rintro ⟨_, i, s, hs, hsub⟩
    exact ⟨i, s, hs, by simpa using hsub⟩
  · rintro ⟨i, s, hs, rfl⟩
    refine ⟨fun h0 ↦ ?_, i, s, hs, by simp⟩
    have hi : s = 0 := by simpa using (congrFun h0 i).symm
    rcases hs with rfl | rfl
    · exact h10 hi
    · exact h10 (neg_eq_zero.mp hi)

/-- For `2 ≤ N`, shifting coordinate `p.1` of `x` by `+1` or `-1` yields a neighbor of `x` in
`SimpleGraph.discreteTorusGraph d N`. -/
theorem discreteTorusGraph_update_mem_neighborSet {d N : ℕ} (hN : 2 ≤ N) (x : Fin d → ZMod N)
    (p : Fin d × Bool) :
    Function.update x p.1 (x p.1 + if p.2 then 1 else -1) ∈
      (discreteTorusGraph d N).neighborSet x := by
  rcases p with ⟨i, b⟩
  have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero_zmod_of_two_le hN
  rw [mem_neighborSet, discreteTorusGraph_adj]
  refine ⟨i, if b then 1 else -1, by cases b <;> simp, fun hxy ↦ ?_, rfl⟩
  have hi := (congrFun hxy i).symm
  simp only [Function.update_self, add_eq_left] at hi
  cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hi
  · exact h10 (neg_eq_zero.mp hi)
  · exact h10 hi

/-- For `3 ≤ N`, the signed coordinate step map `(i, b) ↦ Function.update x i (x i ± 1)` is a
bijection from `Fin d × Bool` onto `(discreteTorusGraph d N).neighborSet x`. -/
@[expose] def discreteTorusNeighborEquiv {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N) :
    Fin d × Bool ≃ (discreteTorusGraph d N).neighborSet x :=
  Equiv.ofBijective
    (fun p ↦
      ⟨Function.update x p.1 (x p.1 + if p.2 then 1 else -1),
        discreteTorusGraph_update_mem_neighborSet (by omega) x p⟩)
    ⟨by
      rintro ⟨i₁, b₁⟩ ⟨i₂, b₂⟩ h
      have hval :
          Function.update x i₁ (x i₁ + if b₁ then 1 else -1) =
            Function.update x i₂ (x i₂ + if b₂ then 1 else -1) :=
        congrArg Subtype.val h
      have h10 : (1 : ZMod N) ≠ 0 := one_ne_zero_zmod_of_two_le (by omega)
      have h1m1 : (1 : ZMod N) ≠ -1 := one_ne_neg_one_zmod_of_three_le hN
      have hi : i₁ = i₂ := by
        by_contra hne
        have eval₁ := congrFun hval i₁
        simp only [Function.update_self, Function.update_of_ne hne, add_eq_left] at eval₁
        cases b₁ <;> simp only [↓reduceIte, Bool.false_eq_true] at eval₁
        · exact h10 (neg_eq_zero.mp eval₁)
        · exact h10 eval₁
      subst hi
      have eval₁ := congrFun hval i₁
      simp only [Function.update_self, add_right_inj] at eval₁
      cases b₁ <;> cases b₂
      · rfl
      · exact False.elim (h1m1 eval₁.symm)
      · exact False.elim (h1m1 eval₁)
      · rfl,
     by
      rintro ⟨y, hy⟩
      rw [mem_neighborSet, discreteTorusGraph_adj] at hy
      rcases hy with ⟨i, s, rfl | rfl, _, rfl⟩
      · exact ⟨(i, true), rfl⟩
      · exact ⟨(i, false), rfl⟩⟩

/-- Function-level definitional formula for `SimpleGraph.discreteTorusNeighborEquiv`. -/
theorem discreteTorusNeighborEquiv_def {d N : ℕ} (hN : 3 ≤ N) (x : Fin d → ZMod N)
    (p : Fin d × Bool) :
    ((discreteTorusNeighborEquiv hN x p : (discreteTorusGraph d N).neighborSet x) :
      Fin d → ZMod N) = Function.update x p.1 (x p.1 + if p.2 then 1 else -1) :=
  rfl

/-- Pointwise evaluation of `SimpleGraph.discreteTorusNeighborEquiv`. -/
@[simp, grind =] theorem discreteTorusNeighborEquiv_apply {d N : ℕ} (hN : 3 ≤ N)
    (x : Fin d → ZMod N) (i : Fin d) (b : Bool) :
    ((discreteTorusNeighborEquiv hN x (i, b) : (discreteTorusGraph d N).neighborSet x) :
      Fin d → ZMod N) = Function.update x i (x i + if b then 1 else -1) := rfl

/-- Inverse evaluation of `SimpleGraph.discreteTorusNeighborEquiv` on signed coordinate steps. -/
@[simp, grind =] theorem discreteTorusNeighborEquiv_symm_apply {d N : ℕ} (hN : 3 ≤ N)
    (x : Fin d → ZMod N) (i : Fin d) (b : Bool)
    (hmem : Function.update x i (x i + if b then 1 else -1) ∈
      (discreteTorusGraph d N).neighborSet x) :
    (discreteTorusNeighborEquiv hN x).symm
      ⟨Function.update x i (x i + if b then 1 else -1), hmem⟩ = (i, b) :=
  (discreteTorusNeighborEquiv hN x).symm_apply_apply (i, b)

/-- When `3 ≤ N`, every vertex of `discreteTorusGraph d N` has degree `2 * d`. -/
theorem discreteTorusGraph_degree_of_three_le {d N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (x : Fin d → ZMod N) : (discreteTorusGraph d N).degree x = 2 * d := by
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr (discreteTorusNeighborEquiv hN x),
    Fintype.card_prod, Fintype.card_fin, Fintype.card_bool, mul_comm]

/-- When `3 ≤ N`, `discreteTorusGraph d N` is regular of degree `2 * d`. -/
theorem isRegularOfDegree_discreteTorusGraph {d N : ℕ} [NeZero N] (hN : 3 ≤ N) :
    (discreteTorusGraph d N).IsRegularOfDegree (2 * d) :=
  discreteTorusGraph_degree_of_three_le hN

/-- At modulus `N = 2`, `+1` and `-1` coalesce in `ZMod 2`, so every vertex of
`discreteTorusGraph d 2` has degree `d`. -/
theorem discreteTorusGraph_degree_two (d : ℕ) (x : Fin d → ZMod 2) :
    (discreteTorusGraph d 2).degree x = d := by
  have h1m1 : (-1 : ZMod 2) = 1 := by decide
  have h10 : (1 : ZMod 2) ≠ 0 := by decide
  let e : Fin d ≃ (discreteTorusGraph d 2).neighborSet x :=
    Equiv.ofBijective
      (fun i ↦ ⟨Function.update x i (x i + 1),
        discreteTorusGraph_update_mem_neighborSet (by norm_num) x (i, true)⟩)
      ⟨fun i₁ i₂ h ↦ by
        have hval := congrArg Subtype.val h
        by_contra hne
        have hi := congrFun hval i₁
        simp only [Function.update_self, Function.update_of_ne hne, add_eq_left] at hi
        exact h10 hi,
       fun ⟨y, hy⟩ ↦ by
        rw [mem_neighborSet, discreteTorusGraph_adj] at hy
        rcases hy with ⟨i, s, hs, _, rfl⟩
        refine ⟨i, Subtype.ext ?_⟩
        change Function.update x i (x i + 1) = Function.update x i (x i + s)
        rcases hs with rfl | rfl <;> [rfl; rw [h1m1]]⟩
  rw [← card_neighborSet_eq_degree, ← Fintype.card_congr e, Fintype.card_fin]

/-- `discreteTorusGraph d 2` is regular of degree `d`. -/
theorem isRegularOfDegree_discreteTorusGraph_two (d : ℕ) :
    (discreteTorusGraph d 2).IsRegularOfDegree d := discreteTorusGraph_degree_two d

/-- Hypothesis-sharpness witness: for `1 ≤ d`, `discreteTorusGraph d 2` is not regular of degree
`2 * d`. -/
theorem not_isRegularOfDegree_two_mul_discreteTorusGraph_two {d : ℕ} (hd : 1 ≤ d) :
    ¬ (discreteTorusGraph d 2).IsRegularOfDegree (2 * d) := fun hreg ↦ by
  have h0 := hreg 0; rw [discreteTorusGraph_degree_two] at h0; omega

/-- At modulus `N = 1`, `Fin d → ZMod 1` is a singleton and every vertex has degree `0`. -/
theorem discreteTorusGraph_degree_one (d : ℕ) (x : Fin d → ZMod 1) :
    (discreteTorusGraph d 1).degree x = 0 := degree_eq_zero_of_subsingleton x

private lemma reachable_update_natCast {d N : ℕ} (z : Fin d → ZMod N) (i : Fin d) :
    ∀ k : ℕ, (discreteTorusGraph d N).Reachable z (Function.update z i (z i + (k : ZMod N)))
  | 0 => by simp
  | k + 1 => by
      set w := Function.update z i (z i + (k : ZMod N))
      set w' := Function.update z i (z i + ((k + 1 : ℕ) : ZMod N))
      refine (reachable_update_natCast z i k).trans ?_
      change (discreteTorusGraph d N).Reachable w w'
      by_cases hww' : w = w'
      · rw [hww']
      · refine Adj.reachable ((discreteTorusGraph_adj d N w w').mpr ⟨i, 1, Or.inl rfl, hww', ?_⟩)
        simp only [w, w', Function.update_self, Function.update_idem, Nat.cast_add, Nat.cast_one,
          add_assoc]

/-- For every `d : ℕ` and nonzero modulus `N`, `discreteTorusGraph d N` is connected. -/
theorem connected_discreteTorusGraph (d N : ℕ) [NeZero N] :
    (discreteTorusGraph d N).Connected := by
  have hreach0 : ∀ x : Fin d → ZMod N, (discreteTorusGraph d N).Reachable 0 x := fun x ↦ by
    let pref : ℕ → Fin d → ZMod N := fun m j ↦ if j.val < m then x j else 0
    have hstep : ∀ m ≤ d, (discreteTorusGraph d N).Reachable 0 (pref m) := by
      intro m hm
      induction m with
      | zero => exact Reachable.refl 0
      | succ m ih =>
        let i : Fin d := ⟨m, hm⟩
        have hupd : pref (m + 1) =
            Function.update (pref m) i (pref m i + ((x i).val : ZMod N)) := by
          ext j
          by_cases hji : j = i
          · subst hji; simp [pref, i]
          · have hne_val : j.val ≠ m := fun h ↦ hji (Fin.ext h)
            have hlt_iff : j.val < m + 1 ↔ j.val < m := by omega
            simp [pref, hji, hlt_iff]
        rw [hupd]
        exact (ih (by omega)).trans (reachable_update_natCast (pref m) i (x i).val)
    have hpref_d : pref d = x := funext fun j ↦ by simp [pref, j.isLt]
    simpa [hpref_d] using hstep d le_rfl
  exact { preconnected := fun x y ↦ (hreach0 x).symm.trans (hreach0 y) }

/-- Right translation invariance of graph distance on `discreteTorusGraph d N`. -/
@[simp] theorem discreteTorusGraph_dist_add_right (d N : ℕ) (x y z : Fin d → ZMod N) :
    (discreteTorusGraph d N).dist (x + z) (y + z) = (discreteTorusGraph d N).dist x y :=
  (discreteTorusTranslateIso d N z).dist_eq x y

/-- Graph distance on `discreteTorusGraph d N` depends only on the difference `x - y`. -/
theorem discreteTorusGraph_dist_eq_dist_sub_zero (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).dist x y = (discreteTorusGraph d N).dist (x - y) 0 := by
  simpa [sub_eq_add_neg] using (discreteTorusGraph_dist_add_right d N x y (-y)).symm

/-- Negation invariance of graph distance on `discreteTorusGraph d N`. -/
@[simp] theorem discreteTorusGraph_dist_neg (d N : ℕ) (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).dist (-x) (-y) = (discreteTorusGraph d N).dist x y :=
  (discreteTorusNegIso d N).dist_eq x y

/-- Coordinate-permutation invariance of graph distance on `discreteTorusGraph d N`. -/
@[simp] theorem discreteTorusGraph_dist_comp_equiv {d N : ℕ} (σ : Fin d ≃ Fin d)
    (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).dist (x ∘ σ) (y ∘ σ) = (discreteTorusGraph d N).dist x y :=
  (discreteTorusPermIso d N σ).dist_eq x y

/-- For `[NeZero N]`, graph distance on `discreteTorusGraph d N` vanishes iff `x = y`. -/
theorem discreteTorusGraph_dist_eq_zero_iff {d N : ℕ} [NeZero N] (x y : Fin d → ZMod N) :
    (discreteTorusGraph d N).dist x y = 0 ↔ x = y :=
  (connected_discreteTorusGraph d N).dist_eq_zero_iff

/-- For `2 ≤ N`, every standard coordinate unit vector `Pi.single i 1` lies at graph distance `1`
from the origin in `discreteTorusGraph d N`. -/
theorem discreteTorusGraph_dist_zero_single_one {d N : ℕ} (hN : 2 ≤ N) (i : Fin d) :
    (discreteTorusGraph d N).dist 0 (Pi.single i 1) = 1 := by
  rw [dist_comm, dist_eq_one_iff_adj, discreteTorusGraph_adj_zero_iff_of_two_le hN]
  exact ⟨i, 1, Or.inl rfl, rfl⟩

end DiscreteTorusGraph

end SimpleGraph

/-! ### 2. Continuous-Time Lazy SRW Rate, Generator, Heat Kernel, Uniform Law, and Dirichlet Form -/

namespace ProbabilityTheory

section TorusSrwAndDirichlet

/-- Continuous-time nearest-neighbor jump rate kernel on `Fin d → ZMod N`, assigning rate `1 / 2`
to each edge of `SimpleGraph.discreteTorusGraph d N` and `0` to non-edges. -/
@[expose] def torusSrwRate (d N : ℕ) (x y : Fin d → ZMod N) : ℝ :=
  if (SimpleGraph.discreteTorusGraph d N).Adj x y then (1 / 2 : ℝ) else 0

/-- Function-level definitional formula for `ProbabilityTheory.torusSrwRate`. -/
theorem torusSrwRate_def (d N : ℕ) :
    torusSrwRate d N =
      fun x y ↦ if (SimpleGraph.discreteTorusGraph d N).Adj x y then (1 / 2 : ℝ) else 0 := rfl

/-- Pointwise evaluation of `ProbabilityTheory.torusSrwRate`. -/
@[simp, grind =] theorem torusSrwRate_apply (d N : ℕ) (x y : Fin d → ZMod N) :
    torusSrwRate d N x y =
      if (SimpleGraph.discreteTorusGraph d N).Adj x y then (1 / 2 : ℝ) else 0 := rfl

/-- Symmetry of `torusSrwRate d N`. -/
theorem torusSrwRate_symm (d N : ℕ) (x y : Fin d → ZMod N) :
    torusSrwRate d N x y = torusSrwRate d N y x := by
  simp only [torusSrwRate_apply, SimpleGraph.adj_comm]

/-- Diagonal entries of `torusSrwRate d N` vanish. -/
theorem torusSrwRate_self (d N : ℕ) (x : Fin d → ZMod N) : torusSrwRate d N x x = 0 := by simp

/-- Pointwise nonnegativity of `torusSrwRate d N`. -/
theorem torusSrwRate_nonneg (d N : ℕ) (x y : Fin d → ZMod N) : 0 ≤ torusSrwRate d N x y := by
  rw [torusSrwRate_apply]; split_ifs <;> norm_num

/-- `torusSrwRate d N` has nonnegative off-diagonal entries. -/
theorem hasNonnegOffDiag_torusSrwRate (d N : ℕ) : HasNonnegOffDiag (torusSrwRate d N) :=
  hasNonnegOffDiag_of_nonneg (torusSrwRate_nonneg d N)

/-- Right translation invariance of `torusSrwRate d N`. -/
theorem torusSrwRate_add_right (d N : ℕ) (x y z : Fin d → ZMod N) :
    torusSrwRate d N (x + z) (y + z) = torusSrwRate d N x y := by
  simp only [torusSrwRate_apply, SimpleGraph.discreteTorusGraph_adj_add_right]

/-- Negation invariance of `torusSrwRate d N`. -/
theorem torusSrwRate_neg (d N : ℕ) (x y : Fin d → ZMod N) :
    torusSrwRate d N (-x) (-y) = torusSrwRate d N x y := by
  simp only [torusSrwRate_apply, SimpleGraph.discreteTorusGraph_adj_neg]

/-- Linear ODE uniqueness for `jumpSemigroup`: any trajectory `u : ℝ → S → ℝ` whose coordinate
time derivatives match `jumpGenerator q (u t)` equals `jumpSemigroup q t (u 0)`. -/
theorem eq_jumpSemigroup_of_hasDerivAt {S : Type*} [Fintype S] (q : S → S → ℝ)
    (u : ℝ → S → ℝ) (hderiv : ∀ t x, HasDerivAt (fun s ↦ u s x) (jumpGenerator q (u t) x) t)
    (t : ℝ) : u t = jumpSemigroup q t (u 0) := by
  let g : ℝ → S → ℝ := fun s ↦ jumpSemigroup q (-s) (u s)
  have hg_deriv : ∀ s : ℝ, HasDerivAt g 0 s := fun s ↦ by
    have hB : HasDerivAt (fun r ↦ jumpSemigroup q (-r))
        (-((jumpSemigroup q (-s)).comp (jumpGeneratorCLM q))) s := by
      have hexp :=
        (hasDerivAt_jumpSemigroup_clm q (-s)).hasFDerivAt.comp_hasDerivAt s (hasDerivAt_neg s)
      have hderiv_eq :
          (-1 : ℝ) • ((jumpGeneratorCLM q).comp (jumpSemigroup q (-s))) =
            -((jumpSemigroup q (-s)).comp (jumpGeneratorCLM q)) := by
        rw [jumpGeneratorCLM_comp_jumpSemigroup]
        ext f x
        simp
      exact hderiv_eq ▸ hexp
    have hu : HasDerivAt u (jumpGeneratorCLM q (u s)) s := by
      rw [jumpGeneratorCLM_apply]
      exact hasDerivAt_pi.mpr (hderiv s)
    have hprod := hB.clm_apply hu
    have hzero : (-((jumpSemigroup q (-s)).comp (jumpGeneratorCLM q))) (u s) +
        jumpSemigroup q (-s) (jumpGeneratorCLM q (u s)) = 0 := by simp
    rwa [hzero] at hprod
  have hg_const : g t = g 0 :=
    is_const_of_deriv_eq_zero (fun s ↦ (hg_deriv s).differentiableAt)
      (fun s ↦ (hg_deriv s).deriv) t 0
  simpa [g, ← jumpSemigroup_apply_add] using congrArg (jumpSemigroup q t) hg_const

/-- Permutation equivariance of `jumpSemigroup q t` under a state-space bijection preserving `q`. -/
theorem jumpSemigroup_comp_equiv {S : Type*} [Fintype S] (q : S → S → ℝ) (e : S ≃ S)
    (hq : ∀ x y, q (e x) (e y) = q x y) (t : ℝ) (f : S → ℝ) (x : S) :
    jumpSemigroup q t (f ∘ e) x = jumpSemigroup q t f (e x) := by
  let u : ℝ → S → ℝ := fun s y ↦ jumpSemigroup q s f (e y)
  have hu : ∀ s y, HasDerivAt (fun r ↦ u r y) (jumpGenerator q (u s) y) s := fun s y ↦ by
    have hd := hasDerivAt_jumpSemigroup q f (e y) s
    have hgen : jumpGenerator q (jumpSemigroup q s f) (e y) = jumpGenerator q (u s) y := by
      rw [jumpGenerator_apply, jumpGenerator_apply]
      exact (Fintype.sum_equiv e _ _ fun z ↦ by simp [u, hq y z]).symm
    rwa [hgen] at hd
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt q u hu t) x
  have hu0 : u 0 = f ∘ e := by ext y; simp [u]
  rw [hu0] at heq
  exact heq.symm

/-- Permutation invariance of `heatKernelMatrix q t` under a bijection preserving `q`. -/
theorem heatKernelMatrix_equiv {S : Type*} [Fintype S] [DecidableEq S] (q : S → S → ℝ)
    (e : S ≃ S) (hq : ∀ x y, q (e x) (e y) = q x y) (t : ℝ) (x y : S) :
    heatKernelMatrix q t (e x) (e y) = heatKernelMatrix q t x y := by
  rw [heatKernelMatrix_apply_eq_jumpSemigroup, heatKernelMatrix_apply_eq_jumpSemigroup,
    ← jumpSemigroup_comp_equiv q e hq t]
  have hf : ((fun k ↦ if k = e y then (1 : ℝ) else 0) ∘ e) =
      fun k ↦ if k = y then (1 : ℝ) else 0 := by
    ext z; simp [Function.comp_apply, e.injective.eq_iff]
  rw [hf]

section FiniteTorusSrw

variable {d N : ℕ} [NeZero N]

/-- Representation of `jumpGenerator (torusSrwRate d N)` as `(1 / 2)` times the neighbor sum of
differences over `(SimpleGraph.discreteTorusGraph d N).neighborFinset x`. -/
theorem jumpGenerator_torusSrwRate_eq_sum_neighborFinset (ψ : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) :
    jumpGenerator (torusSrwRate d N) ψ x =
      (1 / 2 : ℝ) *
        ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ y - ψ x) := by
  rw [jumpGenerator_apply, Finset.mul_sum, SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [torusSrwRate_apply]
  split_ifs <;> ring

/-- For `3 ≤ N`, `jumpGenerator (torusSrwRate d N)` decomposes as `(1 / 2)` times the sum of
second differences along the `d` coordinate axes. -/
theorem jumpGenerator_torusSrwRate_eq_sum_coord (hN : 3 ≤ N) (ψ : (Fin d → ZMod N) → ℝ)
    (x : Fin d → ZMod N) :
    jumpGenerator (torusSrwRate d N) ψ x =
      (1 / 2 : ℝ) * ∑ i : Fin d,
        (ψ (Function.update x i (x i + 1)) + ψ (Function.update x i (x i - 1)) - 2 * ψ x) := by
  rw [jumpGenerator_torusSrwRate_eq_sum_neighborFinset]
  congr 1
  let e : Fin d × Bool ≃ (SimpleGraph.discreteTorusGraph d N).neighborFinset x :=
    (SimpleGraph.discreteTorusNeighborEquiv hN x).trans
      (Equiv.subtypeEquivRight fun _ ↦
        (SimpleGraph.mem_neighborSet _ _ _).trans (SimpleGraph.mem_neighborFinset _ _ _).symm)
  have hbij : ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ y - ψ x) =
      ∑ p : Fin d × Bool,
        (ψ ((SimpleGraph.discreteTorusNeighborEquiv hN x p : _).val) - ψ x) := by
    rw [← Finset.sum_attach ((SimpleGraph.discreteTorusGraph d N).neighborFinset x)]
    exact (Fintype.sum_equiv e
      (fun p ↦ ψ ((SimpleGraph.discreteTorusNeighborEquiv hN x p : _).val) - ψ x)
      (fun y ↦ ψ y.val - ψ x) fun _ ↦ rfl).symm
  rw [hbij, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Fintype.sum_bool]
  simp only [SimpleGraph.discreteTorusNeighborEquiv_apply, ↓reduceIte, Bool.false_eq_true,
    sub_eq_add_neg]
  ring

/-- Total sum of `jumpGenerator (torusSrwRate d N) ψ` over `Fin d → ZMod N` vanishes. -/
theorem sum_jumpGenerator_torusSrwRate (ψ : (Fin d → ZMod N) → ℝ) :
    ∑ x : Fin d → ZMod N, jumpGenerator (torusSrwRate d N) ψ x = 0 := by
  simp_rw [jumpGenerator_apply]
  have hswap : ∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N, torusSrwRate d N x y * (ψ y - ψ x) =
      -∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N, torusSrwRate d N x y * (ψ y - ψ x) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [torusSrwRate_symm d N y x]; ring
  linarith

/-- Symmetry of the discrete torus heat-kernel matrix `heatKernelMatrix (torusSrwRate d N) t`. -/
theorem heatKernelMatrix_torusSrwRate_symm (t : ℝ) (x y : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) t x y = heatKernelMatrix (torusSrwRate d N) t y x := by
  simpa [Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (torusSrwRate_symm d N) t) y) x

/-- Every column of `heatKernelMatrix (torusSrwRate d N) t` sums to `1`. -/
theorem sum_heatKernelMatrix_torusSrwRate_col (t : ℝ) (y : Fin d → ZMod N) :
    ∑ x : Fin d → ZMod N, heatKernelMatrix (torusSrwRate d N) t x y = 1 := by
  simp_rw [heatKernelMatrix_torusSrwRate_symm t _ y]
  exact sum_heatKernelMatrix_row (torusSrwRate d N) t y

/-- For `0 ≤ t`, every row of `heatKernelMatrix (torusSrwRate d N) t` satisfies `IsProbDist`. -/
theorem isProbDist_heatKernelMatrix_torusSrwRate_row {t : ℝ} (ht : 0 ≤ t)
    (x : Fin d → ZMod N) : IsProbDist (heatKernelMatrix (torusSrwRate d N) t x) :=
  ⟨heatKernelMatrix_nonneg (hasNonnegOffDiag_torusSrwRate d N) ht x,
    sum_heatKernelMatrix_row (torusSrwRate d N) t x⟩

/-- Forward Kolmogorov time derivative of `t ↦ heatKernelMatrix (torusSrwRate d N) t 0 x`. -/
theorem hasDerivAt_heatKernelMatrix_torusSrwRate_zero (x : Fin d → ZMod N) (t : ℝ) :
    HasDerivAt (fun s ↦ heatKernelMatrix (torusSrwRate d N) s 0 x)
      (jumpGenerator (torusSrwRate d N) (heatKernelMatrix (torusSrwRate d N) t 0) x) t := by
  let f : (Fin d → ZMod N) → ℝ := fun k ↦ if k = 0 then 1 else 0
  have hfun : (fun s ↦ heatKernelMatrix (torusSrwRate d N) s 0 x) =
      fun s ↦ jumpSemigroup (torusSrwRate d N) s f x := funext fun _ ↦ by
    rw [heatKernelMatrix_torusSrwRate_symm, heatKernelMatrix_apply_eq_jumpSemigroup]
  have harg : jumpSemigroup (torusSrwRate d N) t f =
      heatKernelMatrix (torusSrwRate d N) t 0 := funext fun _ ↦ by
    rw [heatKernelMatrix_torusSrwRate_symm, heatKernelMatrix_apply_eq_jumpSemigroup]
  rw [hfun, ← harg]
  exact hasDerivAt_jumpSemigroup (torusSrwRate d N) f x t

/-- Right translation invariance of `heatKernelMatrix (torusSrwRate d N) t`. -/
@[simp] theorem heatKernelMatrix_torusSrwRate_add_right (t : ℝ) (x y z : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) t (x + z) (y + z) =
      heatKernelMatrix (torusSrwRate d N) t x y :=
  heatKernelMatrix_equiv (torusSrwRate d N) (Equiv.addRight z)
    (fun u v ↦ torusSrwRate_add_right d N u v z) t x y

/-- Reduction of `heatKernelMatrix (torusSrwRate d N) t x y` to `x - y` and `0`. -/
theorem heatKernelMatrix_torusSrwRate_eq_sub_zero (t : ℝ) (x y : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) t x y =
      heatKernelMatrix (torusSrwRate d N) t (x - y) 0 := by
  simpa [sub_eq_add_neg] using (heatKernelMatrix_torusSrwRate_add_right t x y (-y)).symm

/-- Negation invariance of `heatKernelMatrix (torusSrwRate d N) t`. -/
@[simp] theorem heatKernelMatrix_torusSrwRate_neg (t : ℝ) (x y : Fin d → ZMod N) :
    heatKernelMatrix (torusSrwRate d N) t (-x) (-y) =
      heatKernelMatrix (torusSrwRate d N) t x y :=
  heatKernelMatrix_equiv (torusSrwRate d N) (Equiv.neg (Fin d → ZMod N))
    (torusSrwRate_neg d N) t x y

end FiniteTorusSrw

/-- The uniform probability distribution `x ↦ (N ^ d)⁻¹` on `Fin d → ZMod N`. -/
@[expose] def torusUniform (d N : ℕ) : (Fin d → ZMod N) → ℝ := fun _ ↦ ((N : ℝ) ^ d)⁻¹

/-- Function-level definitional formula for `ProbabilityTheory.torusUniform`. -/
theorem torusUniform_def (d N : ℕ) :
    torusUniform d N = fun _ : Fin d → ZMod N ↦ ((N : ℝ) ^ d)⁻¹ := rfl

/-- Pointwise evaluation of `ProbabilityTheory.torusUniform`. -/
@[simp, grind =] theorem torusUniform_apply (d N : ℕ) (x : Fin d → ZMod N) :
    torusUniform d N x = ((N : ℝ) ^ d)⁻¹ := rfl

/-- Strict positivity of `torusUniform d N x` for `[NeZero N]`. -/
theorem torusUniform_pos {d N : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    0 < torusUniform d N x :=
  (torusUniform_apply d N x).symm ▸ inv_pos.mpr (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d)

/-- Nonvanishing of `torusUniform d N x` for `[NeZero N]`. -/
theorem torusUniform_ne_zero {d N : ℕ} [NeZero N] (x : Fin d → ZMod N) :
    torusUniform d N x ≠ 0 := (torusUniform_pos x).ne'

/-- For `[NeZero N]`, `torusUniform d N` is a probability distribution on `Fin d → ZMod N`. -/
theorem isProbDist_torusUniform (d N : ℕ) [NeZero N] : IsProbDist (torusUniform d N) := by
  have hpos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d
  exact ⟨fun x ↦ (torusUniform_pos x).le, by simp [ZMod.card, hpos.ne']⟩

/-- The reversible Dirichlet form of the discrete torus simple random walk with respect to
`torusUniform d N`: `ℰ(ψ) = (4 N^d)⁻¹ ∑_x ∑_{y ∼ x} (ψ x - ψ y)^2`. -/
@[expose] def torusDirichletForm (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) : ℝ :=
  (1 / (4 * (N : ℝ) ^ d)) *
    ∑ x : Fin d → ZMod N,
      ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ x - ψ y) ^ 2

/-- Definitional expansion of `ProbabilityTheory.torusDirichletForm`. -/
theorem torusDirichletForm_def (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    torusDirichletForm d N ψ =
      (1 / (4 * (N : ℝ) ^ d)) *
        ∑ x : Fin d → ZMod N,
          ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ x - ψ y) ^ 2 := rfl

/-- Nonnegativity of `torusDirichletForm d N ψ`. -/
theorem torusDirichletForm_nonneg (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    0 ≤ torusDirichletForm d N ψ :=
  (torusDirichletForm_def d N ψ).symm ▸ mul_nonneg (by positivity)
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `torusDirichletForm` vanishes on constant observables. -/
@[simp] theorem torusDirichletForm_const (d N : ℕ) [NeZero N] (c : ℝ) :
    torusDirichletForm d N (fun _ ↦ c) = 0 := by simp [torusDirichletForm_def]

/-- `torusDirichletForm` vanishes at `0`. -/
@[simp, grind =] theorem torusDirichletForm_zero (d N : ℕ) [NeZero N] :
    torusDirichletForm d N 0 = 0 := by simp [torusDirichletForm_def]

/-- Adding a constant leaves `torusDirichletForm` unchanged. -/
theorem torusDirichletForm_add_const (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (c : ℝ) :
    torusDirichletForm d N (fun x ↦ ψ x + c) = torusDirichletForm d N ψ := by
  simp [torusDirichletForm_def, add_sub_add_right_eq_sub]

/-- Subtracting a constant leaves `torusDirichletForm` unchanged. -/
theorem torusDirichletForm_sub_const (d N : ℕ) [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) (c : ℝ) :
    torusDirichletForm d N (fun x ↦ ψ x - c) = torusDirichletForm d N ψ := by
  simp [torusDirichletForm_def, sub_sub_sub_cancel_right]

/-- Quadratic homogeneity of `torusDirichletForm` under scalar multiplication. -/
theorem torusDirichletForm_smul (d N : ℕ) [NeZero N] (c : ℝ) (ψ : (Fin d → ZMod N) → ℝ) :
    torusDirichletForm d N (c • ψ) = c ^ 2 * torusDirichletForm d N ψ := by
  rw [torusDirichletForm_def, torusDirichletForm_def]
  have hsum : (∑ x : Fin d → ZMod N,
        ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (c * ψ x - c * ψ y) ^ 2) =
      c ^ 2 * ∑ x : Fin d → ZMod N,
        ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ x - ψ y) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  simp only [Pi.smul_apply, smul_eq_mul, hsum]; ring

/-- Expression of `torusDirichletForm` in terms of `torusSrwRate d N`. -/
theorem torusDirichletForm_eq_sum_torusSrwRate (d N : ℕ) [NeZero N]
    (ψ : (Fin d → ZMod N) → ℝ) :
    torusDirichletForm d N ψ =
      (1 / (2 * (N : ℝ) ^ d)) *
        ∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N, torusSrwRate d N x y * (ψ x - ψ y) ^ 2 := by
  rw [torusDirichletForm_def]
  have hinner : ∀ x : Fin d → ZMod N,
      ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (ψ x - ψ y) ^ 2 =
        2 * ∑ y : Fin d → ZMod N, torusSrwRate d N x y * (ψ x - ψ y) ^ 2 := fun x ↦ by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [torusSrwRate_apply]; split_ifs <;> ring
  simp_rw [hinner, ← Finset.mul_sum]; ring

/-- Bilinear Green–Gauss summation-by-parts identity for `-jumpGenerator (torusSrwRate d N)` with
respect to `torusUniform d N`. -/
theorem sum_mul_neg_jumpGenerator_torusSrwRate (d N : ℕ) [NeZero N]
    (φ ψ : (Fin d → ZMod N) → ℝ) :
    ((N : ℝ) ^ d)⁻¹ *
        ∑ x : Fin d → ZMod N, φ x * (-jumpGenerator (torusSrwRate d N) ψ x) =
      (1 / (4 * (N : ℝ) ^ d)) *
        ∑ x : Fin d → ZMod N,
          ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x,
            (φ x - φ y) * (ψ x - ψ y) := by
  have h1 : ∑ x : Fin d → ZMod N, φ x * (-jumpGenerator (torusSrwRate d N) ψ x) =
      ∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N, torusSrwRate d N x y * φ x * (ψ x - ψ y) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [jumpGenerator_apply, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  have h2 : ∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N,
        torusSrwRate d N x y * φ x * (ψ x - ψ y) =
      ∑ x : Fin d → ZMod N, ∑ y : Fin d → ZMod N,
        torusSrwRate d N x y * φ y * (ψ y - ψ x) := by
    conv_lhs => rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
      rw [torusSrwRate_symm d N y x]
  have hdouble : 2 * ∑ x : Fin d → ZMod N, φ x * (-jumpGenerator (torusSrwRate d N) ψ x) =
      ∑ x : Fin d → ZMod N,
        ∑ y : Fin d → ZMod N, torusSrwRate d N x y * ((φ x - φ y) * (ψ x - ψ y)) := by
    calc
      2 * ∑ x : Fin d → ZMod N, φ x * (-jumpGenerator (torusSrwRate d N) ψ x)
        = (∑ x, ∑ y, torusSrwRate d N x y * φ x * (ψ x - ψ y)) +
            (∑ x, ∑ y, torusSrwRate d N x y * φ y * (ψ y - ψ x)) := by
          rw [← h2, ← h1, two_mul]
      _ = ∑ x, ∑ y, torusSrwRate d N x y * ((φ x - φ y) * (ψ x - ψ y)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun x _ ↦ ?_
          rw [← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun y _ ↦ by ring
  have hnbr : ∀ x : Fin d → ZMod N,
      ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (φ x - φ y) * (ψ x - ψ y) =
        2 * ∑ y : Fin d → ZMod N, torusSrwRate d N x y * ((φ x - φ y) * (ψ x - ψ y)) := fun x ↦ by
    rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [torusSrwRate_apply]; split_ifs <;> ring
  simp_rw [hnbr, ← Finset.mul_sum, ← hdouble]; ring

/-- Green–Gauss summation-by-parts identity equating the `torusUniform`-weighted inner product of
`ψ` and `-jumpGenerator (torusSrwRate d N) ψ` to `torusDirichletForm d N ψ`. -/
theorem torusDirichletForm_eq_neg_sum_mul_jumpGenerator (d N : ℕ) [NeZero N]
    (ψ : (Fin d → ZMod N) → ℝ) :
    ((N : ℝ) ^ d)⁻¹ *
        ∑ x : Fin d → ZMod N, ψ x * (-jumpGenerator (torusSrwRate d N) ψ x) =
      torusDirichletForm d N ψ := by
  rw [sum_mul_neg_jumpGenerator_torusSrwRate, torusDirichletForm_def]; simp_rw [sq]

/-- `torusDirichletForm d N ψ` vanishes iff `ψ` is constant across `Fin d → ZMod N`. -/
@[simp] theorem torusDirichletForm_eq_zero_iff {d N : ℕ} [NeZero N] (ψ : (Fin d → ZMod N) → ℝ) :
    torusDirichletForm d N ψ = 0 ↔ ∀ x y : Fin d → ZMod N, ψ x = ψ y := by
  constructor
  · intro h0 x y
    have hpos : (0 : ℝ) < 1 / (4 * (N : ℝ) ^ d) :=
      div_pos zero_lt_one (mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (NeZero.pos N)) d))
    rw [torusDirichletForm_def, mul_eq_zero] at h0
    have hx_zero := (Finset.sum_eq_zero_iff_of_nonneg fun u _ ↦
      Finset.sum_nonneg fun v _ ↦ sq_nonneg (ψ u - ψ v)).mp (h0.resolve_left hpos.ne')
    have hadj_eq : ∀ ⦃u v : Fin d → ZMod N⦄,
        (SimpleGraph.discreteTorusGraph d N).Adj u v → ψ u = ψ v := fun u v huv ↦ by
      have hv := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ sq_nonneg (ψ u - ψ w)).mp
        (hx_zero u (Finset.mem_univ u)) v ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hv)
    obtain ⟨p⟩ := SimpleGraph.connected_discreteTorusGraph d N x y
    induction p with
    | nil => rfl
    | cons huv _ ih => exact (hadj_eq huv).trans ih
  · intro hconst
    rw [show ψ = fun _ ↦ ψ 0 from funext fun x ↦ hconst x 0, torusDirichletForm_const]

/-- Convexity of `torusDirichletForm d N` on `(Fin d → ZMod N) → ℝ`. -/
theorem convexOn_torusDirichletForm (d N : ℕ) [NeZero N] :
    ConvexOn ℝ Set.univ (torusDirichletForm d N) := by
  refine ⟨convex_univ, fun ψ₁ _ ψ₂ _ a b ha hb hab ↦ ?_⟩
  simp only [torusDirichletForm_def, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [mul_left_comm a, mul_left_comm b, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ ↦ ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun y _ ↦ ?_
  have hdiff : a * (ψ₁ x - ψ₁ y) ^ 2 + b * (ψ₂ x - ψ₂ y) ^ 2 -
      (a * ψ₁ x + b * ψ₂ x - (a * ψ₁ y + b * ψ₂ y)) ^ 2 =
      a * b * ((ψ₁ x - ψ₁ y) - (ψ₂ x - ψ₂ y)) ^ 2 := by
    rw [eq_sub_of_add_eq hab]; ring
  nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg ((ψ₁ x - ψ₁ y) - (ψ₂ x - ψ₂ y)))]

/-- Finite convex-combination Jensen inequality for `torusDirichletForm d N`. -/
theorem torusDirichletForm_sum_le {d N : ℕ} [NeZero N] {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (Ψ : ι → (Fin d → ZMod N) → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i) (hsum : ∑ i ∈ s, w i = 1) :
    torusDirichletForm d N (fun x ↦ ∑ i ∈ s, w i * Ψ i x) ≤
      ∑ i ∈ s, w i * torusDirichletForm d N (Ψ i) := by
  have hconv := (convexOn_torusDirichletForm d N).map_sum_le hw hsum (fun i _ ↦ mem_univ (Ψ i))
  have hfn : (∑ i ∈ s, w i • Ψ i) = fun x ↦ ∑ i ∈ s, w i * Ψ i x := by
    ext x; simp [Finset.sum_apply, smul_eq_mul]
  simpa [hfn, smul_eq_mul] using hconv

private lemma integrable_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun ω ↦ ∑ i ∈ s, f i ω) μ := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact integrable_zero _ _ _
  | cons a s ha ih =>
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
      funext fun _ ↦ Finset.sum_cons ha]
    exact (hf a (Finset.mem_cons_self a s)).add (ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi))

private lemma integral_finset_sum_fun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    (s : Finset ι) {f : ι → Ω → ℝ} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    ∫ ω, (∑ i ∈ s, f i ω) ∂μ = ∑ i ∈ s, ∫ ω, f i ω ∂μ := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have hrest := integrable_finset_sum_fun s fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)
    rw [show (fun ω ↦ ∑ i ∈ Finset.cons a s ha, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω from
        funext fun _ ↦ Finset.sum_cons ha,
      Finset.sum_cons, integral_add (hf a (Finset.mem_cons_self a s)) hrest,
      ih fun i hi ↦ hf i (Finset.mem_cons_of_mem hi)]

/-- Expectation Jensen inequality for `torusDirichletForm d N` on any probability space `(Ω, μ)`. -/
theorem torusDirichletForm_integral_le {d N : ℕ} [NeZero N] {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (Ψ : Ω → (Fin d → ZMod N) → ℝ)
    (hInt : ∀ x, Integrable (fun ω ↦ Ψ ω x) μ)
    (hIntSq : ∀ x y, Integrable (fun ω ↦ (Ψ ω x - Ψ ω y) ^ 2) μ) :
    torusDirichletForm d N (fun x ↦ ∫ ω, Ψ ω x ∂μ) ≤
      ∫ ω, torusDirichletForm d N (Ψ ω) ∂μ := by
  have hsq_le : ∀ x y : Fin d → ZMod N,
      ((∫ ω, Ψ ω x ∂μ) - ∫ ω, Ψ ω y ∂μ) ^ 2 ≤ ∫ ω, (Ψ ω x - Ψ ω y) ^ 2 ∂μ := fun x y ↦ by
    let g : Ω → ℝ := fun ω ↦ Ψ ω x - Ψ ω y
    let m : ℝ := ∫ ω, g ω ∂μ
    have hg : Integrable g μ := (hInt x).sub (hInt y)
    have hnonneg : 0 ≤ ∫ ω, (g ω - m) ^ 2 ∂μ := integral_nonneg fun ω ↦ sq_nonneg (g ω - m)
    have hint1 : Integrable (fun ω ↦ (g ω) ^ 2 - 2 * m * g ω) μ :=
      (hIntSq x y).sub (hg.const_mul (2 * m))
    rw [show (fun ω ↦ (g ω - m) ^ 2) = fun ω ↦ ((g ω) ^ 2 - 2 * m * g ω) + m ^ 2 from
        funext fun _ ↦ by ring,
      integral_add hint1 (integrable_const (m ^ 2)),
      integral_sub (hIntSq x y) (hg.const_mul (2 * m)), integral_const_mul, integral_const]
      at hnonneg
    simp only [probReal_univ, one_smul] at hnonneg
    rw [← (integral_sub (hInt x) (hInt y) : m = (∫ ω, Ψ ω x ∂μ) - ∫ ω, Ψ ω y ∂μ)]
    nlinarith
  have hsum_int : ∀ x : Fin d → ZMod N,
      Integrable (fun ω ↦
        ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x, (Ψ ω x - Ψ ω y) ^ 2) μ :=
    fun x ↦ integrable_finset_sum_fun _ fun y _ ↦ hIntSq x y
  calc
    torusDirichletForm d N (fun x ↦ ∫ ω, Ψ ω x ∂μ)
      ≤ (1 / (4 * (N : ℝ) ^ d)) *
          ∑ x : Fin d → ZMod N,
            ∑ y ∈ (SimpleGraph.discreteTorusGraph d N).neighborFinset x,
              ∫ ω, (Ψ ω x - Ψ ω y) ^ 2 ∂μ := by
        rw [torusDirichletForm_def]
        exact mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ hsq_le x y) (by positivity)
    _ = ∫ ω, torusDirichletForm d N (Ψ ω) ∂μ := by
        simp_rw [torusDirichletForm_def]
        rw [integral_const_mul, integral_finset_sum_fun Finset.univ fun x _ ↦ hsum_int x]
        congr 1
        exact Finset.sum_congr rfl fun x _ ↦
          (integral_finset_sum_fun _ fun y _ ↦ hIntSq x y).symm

end TorusSrwAndDirichlet

/-! ### 3. Canonical Coordinate-Step SRW Rate, Discrete Laplacian, and Heat Kernel -/

section CanonicalTorusKernel

/-- Nearest-neighbor coordinate-step transition rate kernel on `ZMod N`, assigning rate `r` to
each signed unit step `+1` and `-1` (accounting for multiplicity `2 * r` at `N = 2`). -/
@[expose] def torusStepRate1D (N : ℕ) (r : ℝ) (u v : ZMod N) : ℝ :=
  (if v = u + 1 then r else 0) + (if v = u - 1 then r else 0)

theorem torusStepRate1D_def (N : ℕ) (r : ℝ) (u v : ZMod N) :
    torusStepRate1D N r u v = (if v = u + 1 then r else 0) + (if v = u - 1 then r else 0) := rfl

theorem torusStepRate1D_nonneg {N : ℕ} {r : ℝ} (hr : 0 ≤ r) (u v : ZMod N) :
    0 ≤ torusStepRate1D N r u v := by
  dsimp [torusStepRate1D]; split_ifs <;> linarith

theorem hasNonnegOffDiag_torusStepRate1D {N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    HasNonnegOffDiag (torusStepRate1D N r) :=
  hasNonnegOffDiag_of_nonneg (torusStepRate1D_nonneg hr)

theorem torusStepRate1D_symm (N : ℕ) (r : ℝ) (u v : ZMod N) :
    torusStepRate1D N r u v = torusStepRate1D N r v u := by
  have h1 : (v = u + 1) ↔ (u = v - 1) :=
    ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
  have h2 : (v = u - 1) ↔ (u = v + 1) :=
    ⟨fun h ↦ by subst h; ring, fun h ↦ by subst h; ring⟩
  simp only [torusStepRate1D_def, h1, h2, add_comm]

theorem torusStepRate1D_add_right (N : ℕ) (r : ℝ) (u v z : ZMod N) :
    torusStepRate1D N r (u + z) (v + z) = torusStepRate1D N r u v := by
  have h1 : (v + z = u + z + 1) ↔ (v = u + 1) := by
    rw [add_right_comm u z 1]; exact add_right_cancel_iff
  have h2 : (v + z = u + z - 1) ↔ (v = u - 1) := by
    rw [sub_eq_add_neg, add_right_comm u z (-1), ← sub_eq_add_neg]
    exact add_right_cancel_iff
  simp only [torusStepRate1D_def, h1, h2]

theorem torusStepRate1D_neg (N : ℕ) (r : ℝ) (u v : ZMod N) :
    torusStepRate1D N r (-u) (-v) = torusStepRate1D N r u v := by
  have h1 : (-v = -u + 1) ↔ (v = u - 1) :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  have h2 : (-v = -u - 1) ↔ (v = u + 1) :=
    ⟨fun h ↦ by linear_combination -h, fun h ↦ by linear_combination -h⟩
  simp only [torusStepRate1D_def, h1, h2, add_comm]

/-- Nearest-neighbor coordinate-step transition rate kernel on `Fin d → ZMod N`, summing single
coordinate shifts `±e_i` of rate `r` across all `i : Fin d`. -/
@[expose] def torusStepRate (d N : ℕ) (r : ℝ) (x y : Fin d → ZMod N) : ℝ :=
  ∑ i : Fin d, ((if y = x + Pi.single i 1 then r else 0) +
    (if y = x - Pi.single i 1 then r else 0))

theorem torusStepRate_def (d N : ℕ) (r : ℝ) (x y : Fin d → ZMod N) :
    torusStepRate d N r x y =
      ∑ i : Fin d, ((if y = x + Pi.single i 1 then r else 0) +
        (if y = x - Pi.single i 1 then r else 0)) := rfl

theorem torusStepRate_nonneg {d N : ℕ} {r : ℝ} (hr : 0 ≤ r) (x y : Fin d → ZMod N) :
    0 ≤ torusStepRate d N r x y :=
  Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> linarith

theorem hasNonnegOffDiag_torusStepRate {d N : ℕ} {r : ℝ} (hr : 0 ≤ r) :
    HasNonnegOffDiag (torusStepRate d N r) :=
  hasNonnegOffDiag_of_nonneg (torusStepRate_nonneg hr)

theorem torusStepRate_symm (d N : ℕ) (r : ℝ) (x y : Fin d → ZMod N) :
    torusStepRate d N r x y = torusStepRate d N r y x := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (y = x + Pi.single i 1) ↔ (x = y - Pi.single i 1) :=
    ⟨fun h ↦ by subst h; abel, fun h ↦ by subst h; abel⟩
  have h2 : (y = x - Pi.single i 1) ↔ (x = y + Pi.single i 1) :=
    ⟨fun h ↦ by subst h; abel, fun h ↦ by subst h; abel⟩
  simp only [h1, h2, add_comm]

theorem torusStepRate_add_right (d N : ℕ) (r : ℝ) (x y z : Fin d → ZMod N) :
    torusStepRate d N r (x + z) (y + z) = torusStepRate d N r x y := by
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have h1 : (y + z = x + z + Pi.single i 1) ↔ (y = x + Pi.single i 1) := by
    rw [add_right_comm x z (Pi.single i 1)]; exact add_right_cancel_iff
  have h2 : (y + z = x + z - Pi.single i 1) ↔ (y = x - Pi.single i 1) := by
    rw [sub_eq_add_neg, add_right_comm x z (-Pi.single i 1), ← sub_eq_add_neg]
    exact add_right_cancel_iff
  simp only [h1, h2]

theorem torusStepRate_smul (d N : ℕ) (c r : ℝ) (x y : Fin d → ZMod N) :
    torusStepRate d N (c * r) x y = c * torusStepRate d N r x y := by
  simp only [torusStepRate_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by split_ifs <;> ring

theorem torusStepRate_one_dim (N : ℕ) (r : ℝ) (x y : Fin 1 → ZMod N) :
    torusStepRate 1 N r x y = torusStepRate1D N r (x 0) (y 0) := by
  rw [torusStepRate_def, Fin.sum_univ_one, torusStepRate1D_def]
  have hp : (y = x + (Pi.single 0 1 : Fin 1 → ZMod N)) ↔ y 0 = x 0 + 1 :=
    ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  have hm : (y = x - (Pi.single 0 1 : Fin 1 → ZMod N)) ↔ y 0 = x 0 - 1 :=
    ⟨fun h ↦ by simpa using congrFun h 0, fun h ↦ funext fun i ↦ by fin_cases i; exact h⟩
  simp only [hp, hm]

private lemma single_eq_single_iff_of_two_le {d N : ℕ} (hN : 2 ≤ N) {i j : Fin d}
    {s : ZMod N} (hs : s = 1 ∨ s = -1)
    (h : (Pi.single i s : Fin d → ZMod N) = Pi.single j 1) : i = j := by
  have h10 : (1 : ZMod N) ≠ 0 := SimpleGraph.one_ne_zero_zmod_of_two_le hN
  by_contra hne
  have hi := congrFun h i
  rw [Pi.single_eq_same, Pi.single_eq_of_ne hne] at hi
  rcases hs with rfl | rfl <;> [exact h10 hi; exact h10 (neg_eq_zero.mp hi)]

private lemma torusStepRate_eq_zero_of_not_adj {d N : ℕ} (hN : 2 ≤ N) (r : ℝ)
    {x y : Fin d → ZMod N} (hadj : ¬ (SimpleGraph.discreteTorusGraph d N).Adj x y) :
    torusStepRate d N r x y = 0 := by
  have h10 : (1 : ZMod N) ≠ 0 := SimpleGraph.one_ne_zero_zmod_of_two_le hN
  rw [torusStepRate_def]; refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hp : y ≠ x + (Pi.single i 1 : Fin d → ZMod N) := fun h ↦ by
    by_cases hxy : x = y
    · exact h10 (by simpa [hxy] using congrFun h i)
    · exact hadj ((SimpleGraph.discreteTorusGraph_adj_iff_sub_eq_single d N x y).mpr
        ⟨hxy, i, 1, Or.inl rfl, by rw [h]; abel⟩)
  have hm : y ≠ x - (Pi.single i 1 : Fin d → ZMod N) := fun h ↦ by
    by_cases hxy : x = y
    · exact h10 (by simpa [hxy, sub_eq_add_neg] using congrFun h i)
    · exact hadj ((SimpleGraph.discreteTorusGraph_adj_iff_sub_eq_single d N x y).mpr
        ⟨hxy, i, -1, Or.inr rfl, by rw [Pi.single_neg, h]; abel⟩)
  simp [hp, hm]

/-- Bridge between `torusStepRate d N r` and `torusSrwRate d N` for `3 ≤ N`:
`torusStepRate d N r = (2 * r) * torusSrwRate d N`. -/
theorem torusStepRate_eq_two_mul_torusSrwRate_of_three_le {d N : ℕ} (hN : 3 ≤ N) (r : ℝ)
    (x y : Fin d → ZMod N) :
    torusStepRate d N r x y = (2 * r) * torusSrwRate d N x y := by
  have h1m1 : (1 : ZMod N) ≠ -1 := SimpleGraph.one_ne_neg_one_zmod_of_three_le hN
  rw [torusSrwRate_apply]
  by_cases hadj : (SimpleGraph.discreteTorusGraph d N).Adj x y
  · simp only [hadj, ↓reduceIte]
    rcases (SimpleGraph.discreteTorusGraph_adj_iff_sub_eq_single d N x y).mp hadj with
      ⟨_, i₀, s, hs, hsub⟩
    rw [torusStepRate_def, Finset.sum_eq_single i₀]
    · have hne : x + (Pi.single i₀ 1 : Fin d → ZMod N) ≠ x - Pi.single i₀ 1 := fun h ↦ by
        have hd := congrFun h i₀
        simp only [Pi.add_apply, Pi.sub_apply, Pi.single_eq_same] at hd
        exact h1m1 (by linear_combination hd)
      rcases hs with rfl | rfl
      · have hy : y = x + (Pi.single i₀ 1 : Fin d → ZMod N) := by
          rw [← sub_add_cancel y x, hsub]; abel
        subst hy; simp [hne]; ring
      · have hy : y = x - (Pi.single i₀ 1 : Fin d → ZMod N) := by
          rw [← sub_add_cancel y x, hsub, Pi.single_neg]; abel
        subst hy; simp [hne.symm]; ring
    · intro j _ hji
      have hp : y ≠ x + (Pi.single j 1 : Fin d → ZMod N) := fun hj ↦ hji
        (single_eq_single_iff_of_two_le (by omega) hs (hsub.symm.trans (by rw [hj]; abel))).symm
      have hm : y ≠ x - (Pi.single j 1 : Fin d → ZMod N) := fun hj ↦ hji <| by
        have hd : (Pi.single j (-1 : ZMod N) : Fin d → ZMod N) = Pi.single i₀ s :=
          (by rw [Pi.single_neg, hj]; abel : (Pi.single j (-1 : ZMod N) : Fin d → ZMod N) =
            y - x).trans hsub
        have hs' : -s = 1 ∨ -s = -1 := by rcases hs with rfl | rfl <;> simp
        exact (single_eq_single_iff_of_two_le (by omega) hs'
          (by simpa [Pi.single_neg] using congrArg Neg.neg hd.symm)).symm
      simp [hp, hm]
    · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
  · simp only [hadj, ↓reduceIte, mul_zero]
    exact torusStepRate_eq_zero_of_not_adj (by omega) r hadj

/-- At `r = 1 / 2` and `3 ≤ N`, `torusStepRate d N (1 / 2)` equals `torusSrwRate d N`. -/
theorem torusStepRate_half_eq_torusSrwRate {d N : ℕ} (hN : 3 ≤ N) :
    torusStepRate d N (1 / 2) = torusSrwRate d N := by
  ext x y; rw [torusStepRate_eq_two_mul_torusSrwRate_of_three_le hN]; ring

/-- At `N = 2`, `+1 = -1` doubles each edge in `torusStepRate d 2 r`, giving
`torusStepRate d 2 r = (4 * r) * torusSrwRate d 2`. -/
theorem torusStepRate_two_eq_four_mul_torusSrwRate (d : ℕ) (r : ℝ) (x y : Fin d → ZMod 2) :
    torusStepRate d 2 r x y = (4 * r) * torusSrwRate d 2 x y := by
  have h1m1 : (-1 : ZMod 2) = 1 := by decide
  have hneg (i : Fin d) : x - Pi.single i (1 : ZMod 2) = x + Pi.single i 1 := by
    rw [sub_eq_add_neg, ← Pi.single_neg, h1m1]
  rw [torusSrwRate_apply]
  by_cases hadj : (SimpleGraph.discreteTorusGraph d 2).Adj x y
  · simp only [hadj, ↓reduceIte]
    rcases (SimpleGraph.discreteTorusGraph_adj_iff_sub_eq_single d 2 x y).mp hadj with
      ⟨_, i₀, s, hs, hsub⟩
    have hs1 : s = 1 := by rcases hs with rfl | rfl <;> [rfl; exact h1m1]
    subst hs1
    rw [torusStepRate_def, Finset.sum_eq_single i₀]
    · have hy1 : y = x + Pi.single i₀ (1 : ZMod 2) := by rw [← sub_add_cancel y x, hsub]; abel
      simp [hy1, hneg]; ring
    · intro j _ hji
      have hp : y ≠ x + (Pi.single j 1 : Fin d → ZMod 2) := fun hj ↦ hji
        (single_eq_single_iff_of_two_le (by norm_num) (Or.inl rfl)
          (hsub.symm.trans (by rw [hj]; abel))).symm
      simp [hp, hneg]
    · intro hm; exact False.elim (hm (Finset.mem_univ i₀))
  · simp only [hadj, ↓reduceIte, mul_zero]
    exact torusStepRate_eq_zero_of_not_adj (by norm_num) r hadj

/-- Nearest-neighbor discrete Laplacian on `Fin d → ZMod N`:
`(Δ_disc u)(i) = ∑ k, (u (i + e_k) + u (i - e_k) - 2 * u i)`. -/
@[expose] def discreteTorusSrwLaplacian {d N : ℕ} (u : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) : ℝ :=
  ∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i)

theorem discreteTorusSrwLaplacian_def {d N : ℕ} (u : (Fin d → ZMod N) → ℝ)
    (i : Fin d → ZMod N) :
    discreteTorusSrwLaplacian u i =
      ∑ k : Fin d, (u (i + Pi.single k 1) + u (i - Pi.single k 1) - 2 * u i) := rfl

@[simp, grind =] theorem discreteTorusSrwLaplacian_zero {d N : ℕ} (i : Fin d → ZMod N) :
    discreteTorusSrwLaplacian (0 : (Fin d → ZMod N) → ℝ) i = 0 := by
  simp [discreteTorusSrwLaplacian_def]

@[simp, grind =] theorem discreteTorusSrwLaplacian_add {d N : ℕ}
    (u v : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discreteTorusSrwLaplacian (u + v) i =
      discreteTorusSrwLaplacian u i + discreteTorusSrwLaplacian v i := by
  simp only [discreteTorusSrwLaplacian_def, Pi.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

@[simp, grind =] theorem discreteTorusSrwLaplacian_smul {d N : ℕ} (c : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    discreteTorusSrwLaplacian (c • u) i = c * discreteTorusSrwLaplacian u i := by
  simp only [discreteTorusSrwLaplacian_def, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

theorem sum_mul_discreteTorusSrwLaplacian {d N : ℕ} [NeZero N]
    (u v : (Fin d → ZMod N) → ℝ) :
    (∑ i : Fin d → ZMod N, u i * discreteTorusSrwLaplacian v i) =
      ∑ i : Fin d → ZMod N, discreteTorusSrwLaplacian u i * v i := by
  simp only [discreteTorusSrwLaplacian_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : (∑ i : Fin d → ZMod N, u i * v (i + Pi.single k 1)) =
      ∑ i : Fin d → ZMod N, u (i - Pi.single k 1) * v i := by
    rw [← Equiv.sum_comp (Equiv.subRight (Pi.single k (1 : ZMod N)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  have h2 : (∑ i : Fin d → ZMod N, u i * v (i - Pi.single k 1)) =
      ∑ i : Fin d → ZMod N, u (i + Pi.single k 1) * v i := by
    rw [← Equiv.sum_comp (Equiv.addRight (Pi.single k (1 : ZMod N)))]
    exact Finset.sum_congr rfl fun i _ ↦ by simp
  simp only [mul_sub, sub_mul, mul_add, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [h1, h2, show (∑ x : Fin d → ZMod N, u x * (2 * v x)) = ∑ x, 2 * u x * v x from
    Finset.sum_congr rfl fun _ _ ↦ by ring]; ring

theorem jumpGenerator_torusStepRate1D {N : ℕ} [NeZero N] (r : ℝ)
    (f : ZMod N → ℝ) (u : ZMod N) :
    jumpGenerator (torusStepRate1D N r) f u = r * (f (u + 1) + f (u - 1) - 2 * f u) := by
  rw [jumpGenerator_apply]
  simp only [torusStepRate1D_def, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  ring

theorem jumpGenerator_torusStepRate {d N : ℕ} [NeZero N] (r : ℝ)
    (u : (Fin d → ZMod N) → ℝ) (i : Fin d → ZMod N) :
    jumpGenerator (torusStepRate d N r) u i = r * discreteTorusSrwLaplacian u i := by
  rw [jumpGenerator_apply, discreteTorusSrwLaplacian_def, Finset.mul_sum]
  simp_rw [torusStepRate_def, Finset.sum_mul]; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp only [add_mul, ite_mul, zero_mul, Finset.sum_add_distrib, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]
  ring

theorem jumpGenerator_torusSrwRate_eq_half_laplacian {d N : ℕ} [NeZero N] (hN : 3 ≤ N)
    (ψ : (Fin d → ZMod N) → ℝ) (x : Fin d → ZMod N) :
    jumpGenerator (torusSrwRate d N) ψ x = (1 / 2 : ℝ) * discreteTorusSrwLaplacian ψ x := by
  rw [← torusStepRate_half_eq_torusSrwRate hN, jumpGenerator_torusStepRate]

/-- Canonical $1$-dimensional continuous-time discrete torus SRW heat kernel on `ZMod N` with
coordinate step rate `r` at time `t`. -/
@[expose] def discreteTorusSrwKernel1D (N : ℕ) [NeZero N] (r t : ℝ) (u v : ZMod N) : ℝ :=
  heatKernelMatrix (torusStepRate1D N r) t u v

theorem discreteTorusSrwKernel1D_def (N : ℕ) [NeZero N] (r t : ℝ) (u v : ZMod N) :
    discreteTorusSrwKernel1D N r t u v = heatKernelMatrix (torusStepRate1D N r) t u v := rfl

/-- Canonical $d$-dimensional continuous-time discrete torus SRW heat kernel on `Fin d → ZMod N`
with coordinate step rate `r` at time `t`. -/
@[expose] def discreteTorusSrwKernel (d N : ℕ) [NeZero N] (r t : ℝ)
    (x y : Fin d → ZMod N) : ℝ :=
  heatKernelMatrix (torusStepRate d N r) t x y

theorem discreteTorusSrwKernel_def (d N : ℕ) [NeZero N] (r t : ℝ) (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r t x y = heatKernelMatrix (torusStepRate d N r) t x y := rfl

private lemma graphLapMatrix_scale {V : Type*} [Fintype V] (c : ℝ) (w : V → V → ℝ) :
    graphLapMatrix (fun x y ↦ c * w x y) = c • graphLapMatrix w := by
  classical
  ext x y; rw [Matrix.smul_apply, smul_eq_mul]
  by_cases hxy : x = y
  · subst hxy; rw [graphLapMatrix_diag, graphLapMatrix_diag, Finset.mul_sum]
  · rw [graphLapMatrix_of_ne _ hxy, graphLapMatrix_of_ne _ hxy]; ring

private lemma heatKernelMatrix_scale {V : Type*} [Fintype V] [DecidableEq V] (c : ℝ)
    (w : V → V → ℝ) (t : ℝ) :
    heatKernelMatrix (fun x y ↦ c * w x y) t = heatKernelMatrix w (c * t) := by
  rw [heatKernelMatrix_def, heatKernelMatrix_def, graphLapMatrix_scale]
  congr 1; rw [neg_smul, neg_smul, smul_smul, mul_comm]

theorem discreteTorusSrwKernel1D_mul_time (N : ℕ) [NeZero N] (c r t : ℝ) (u v : ZMod N) :
    discreteTorusSrwKernel1D N r (c * t) u v = discreteTorusSrwKernel1D N (c * r) t u v := by
  have hrate : torusStepRate1D N (c * r) = fun x y ↦ c * torusStepRate1D N r x y := by
    ext x y; dsimp [torusStepRate1D]; split_ifs <;> ring
  rw [discreteTorusSrwKernel1D_def, discreteTorusSrwKernel1D_def, hrate, heatKernelMatrix_scale]

theorem discreteTorusSrwKernel_mul_time (d N : ℕ) [NeZero N] (c r t : ℝ)
    (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r (c * t) x y = discreteTorusSrwKernel d N (c * r) t x y := by
  have hrate : torusStepRate d N (c * r) = fun a b ↦ c * torusStepRate d N r a b :=
    funext fun a ↦ funext fun b ↦ torusStepRate_smul d N c r a b
  rw [discreteTorusSrwKernel_def, discreteTorusSrwKernel_def, hrate, heatKernelMatrix_scale]

theorem discreteTorusSrwKernel1D_symm {N : ℕ} [NeZero N] (r t : ℝ) (u v : ZMod N) :
    discreteTorusSrwKernel1D N r t u v = discreteTorusSrwKernel1D N r t v u := by
  simpa [discreteTorusSrwKernel1D_def, Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (torusStepRate1D_symm N r) t) v) u

theorem discreteTorusSrwKernel_symm {d N : ℕ} [NeZero N] (r t : ℝ) (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r t x y = discreteTorusSrwKernel d N r t y x := by
  simpa [discreteTorusSrwKernel_def, Matrix.transpose_apply] using
    congrFun (congrFun (heatKernelMatrix_isSymm (torusStepRate_symm d N r) t) y) x

theorem sum_discreteTorusSrwKernel1D_row {N : ℕ} [NeZero N] (r t : ℝ) (u : ZMod N) :
    ∑ v : ZMod N, discreteTorusSrwKernel1D N r t u v = 1 :=
  sum_heatKernelMatrix_row (torusStepRate1D N r) t u

theorem sum_discreteTorusSrwKernel_row {d N : ℕ} [NeZero N] (r t : ℝ) (x : Fin d → ZMod N) :
    ∑ y : Fin d → ZMod N, discreteTorusSrwKernel d N r t x y = 1 :=
  sum_heatKernelMatrix_row (torusStepRate d N r) t x

theorem discreteTorusSrwKernel1D_nonneg {N : ℕ} [NeZero N] {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (u v : ZMod N) : 0 ≤ discreteTorusSrwKernel1D N r t u v :=
  heatKernelMatrix_nonneg (hasNonnegOffDiag_torusStepRate1D hr) ht u v

theorem isProbDist_discreteTorusSrwKernel1D {N : ℕ} [NeZero N] {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (u : ZMod N) : IsProbDist (discreteTorusSrwKernel1D N r t u) :=
  ⟨discreteTorusSrwKernel1D_nonneg hr ht u, sum_discreteTorusSrwKernel1D_row r t u⟩

theorem discreteTorusSrwKernel_nonneg {d N : ℕ} [NeZero N] {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (x y : Fin d → ZMod N) : 0 ≤ discreteTorusSrwKernel d N r t x y :=
  heatKernelMatrix_nonneg (hasNonnegOffDiag_torusStepRate hr) ht x y

theorem isProbDist_discreteTorusSrwKernel {d N : ℕ} [NeZero N] {r t : ℝ} (hr : 0 ≤ r)
    (ht : 0 ≤ t) (x : Fin d → ZMod N) : IsProbDist (discreteTorusSrwKernel d N r t x) :=
  ⟨discreteTorusSrwKernel_nonneg hr ht x, sum_discreteTorusSrwKernel_row r t x⟩

@[simp, grind =] theorem discreteTorusSrwKernel1D_zero {N : ℕ} [NeZero N] (r : ℝ)
    (u v : ZMod N) : discreteTorusSrwKernel1D N r 0 u v = if u = v then 1 else 0 := by
  simp [discreteTorusSrwKernel1D_def, Matrix.one_apply]

@[simp, grind =] theorem discreteTorusSrwKernel_zero {d N : ℕ} [NeZero N] (r : ℝ)
    (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r 0 x y = if x = y then 1 else 0 := by
  simp [discreteTorusSrwKernel_def, Matrix.one_apply]

@[simp] theorem discreteTorusSrwKernel1D_add_right {N : ℕ} [NeZero N] (r t : ℝ)
    (u v z : ZMod N) :
    discreteTorusSrwKernel1D N r t (u + z) (v + z) = discreteTorusSrwKernel1D N r t u v :=
  heatKernelMatrix_equiv (torusStepRate1D N r) (Equiv.addRight z)
    (fun a b ↦ torusStepRate1D_add_right N r a b z) t u v

theorem discreteTorusSrwKernel1D_eq_sub_zero {N : ℕ} [NeZero N] (r t : ℝ) (u v : ZMod N) :
    discreteTorusSrwKernel1D N r t u v = discreteTorusSrwKernel1D N r t (u - v) 0 := by
  simpa [sub_eq_add_neg] using (discreteTorusSrwKernel1D_add_right r t u v (-v)).symm

@[simp] theorem discreteTorusSrwKernel_add_right {d N : ℕ} [NeZero N] (r t : ℝ)
    (x y z : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r t (x + z) (y + z) = discreteTorusSrwKernel d N r t x y :=
  heatKernelMatrix_equiv (torusStepRate d N r) (Equiv.addRight z)
    (fun a b ↦ torusStepRate_add_right d N r a b z) t x y

theorem discreteTorusSrwKernel1D_semigroup {N : ℕ} [NeZero N] (r t₁ t₂ : ℝ) (u v : ZMod N) :
    (∑ k : ZMod N,
        discreteTorusSrwKernel1D N r t₁ u k * discreteTorusSrwKernel1D N r t₂ k v) =
      discreteTorusSrwKernel1D N r (t₁ + t₂) u v := by
  simpa [discreteTorusSrwKernel1D_def, Matrix.mul_apply] using
    (congrFun (congrFun (heatKernelMatrix_add (torusStepRate1D N r) t₁ t₂) u) v).symm

theorem discreteTorusSrwKernel_semigroup {d N : ℕ} [NeZero N] (r t₁ t₂ : ℝ)
    (x y : Fin d → ZMod N) :
    (∑ z : Fin d → ZMod N,
        discreteTorusSrwKernel d N r t₁ x z * discreteTorusSrwKernel d N r t₂ z y) =
      discreteTorusSrwKernel d N r (t₁ + t₂) x y := by
  simpa [discreteTorusSrwKernel_def, Matrix.mul_apply] using
    (congrFun (congrFun (heatKernelMatrix_add (torusStepRate d N r) t₁ t₂) x) y).symm

theorem hasDerivAt_discreteTorusSrwKernel1D {N : ℕ} [NeZero N] (r t : ℝ) (u v : ZMod N) :
    HasDerivAt (fun s ↦ discreteTorusSrwKernel1D N r s u v)
      (r * (discreteTorusSrwKernel1D N r t (u + 1) v +
        discreteTorusSrwKernel1D N r t (u - 1) v -
        2 * discreteTorusSrwKernel1D N r t u v)) t := by
  let f : ZMod N → ℝ := fun k ↦ if k = v then 1 else 0
  have hfun : (fun s ↦ discreteTorusSrwKernel1D N r s u v) =
      fun s ↦ jumpSemigroup (torusStepRate1D N r) s f u := funext fun s ↦
    heatKernelMatrix_apply_eq_jumpSemigroup (torusStepRate1D N r) s u v
  have harg : jumpSemigroup (torusStepRate1D N r) t f =
      fun k ↦ discreteTorusSrwKernel1D N r t k v := funext fun k ↦
    (heatKernelMatrix_apply_eq_jumpSemigroup (torusStepRate1D N r) t k v).symm
  rw [hfun, ← jumpGenerator_torusStepRate1D r (fun k ↦ discreteTorusSrwKernel1D N r t k v) u,
    ← harg]
  exact hasDerivAt_jumpSemigroup (torusStepRate1D N r) f u t

theorem continuous_discreteTorusSrwKernel1D {N : ℕ} [NeZero N] (r : ℝ) (u v : ZMod N) :
    Continuous (fun t ↦ discreteTorusSrwKernel1D N r t u v) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_discreteTorusSrwKernel1D r t u v).continuousAt

theorem hasDerivAt_discreteTorusSrwKernel {d N : ℕ} [NeZero N] (r t : ℝ)
    (x y : Fin d → ZMod N) :
    HasDerivAt (fun s ↦ discreteTorusSrwKernel d N r s x y)
      (r * discreteTorusSrwLaplacian (fun z ↦ discreteTorusSrwKernel d N r t z y) x) t := by
  let f : (Fin d → ZMod N) → ℝ := fun k ↦ if k = y then 1 else 0
  have hfun : (fun s ↦ discreteTorusSrwKernel d N r s x y) =
      fun s ↦ jumpSemigroup (torusStepRate d N r) s f x := funext fun s ↦
    heatKernelMatrix_apply_eq_jumpSemigroup (torusStepRate d N r) s x y
  have harg : jumpSemigroup (torusStepRate d N r) t f =
      fun k ↦ discreteTorusSrwKernel d N r t k y := funext fun k ↦
    (heatKernelMatrix_apply_eq_jumpSemigroup (torusStepRate d N r) t k y).symm
  rw [hfun, ← jumpGenerator_torusStepRate r (fun k ↦ discreteTorusSrwKernel d N r t k y) x,
    ← harg]
  exact hasDerivAt_jumpSemigroup (torusStepRate d N r) f x t

theorem continuous_discreteTorusSrwKernel {d N : ℕ} [NeZero N] (r : ℝ)
    (x y : Fin d → ZMod N) : Continuous (fun t ↦ discreteTorusSrwKernel d N r t x y) :=
  continuous_iff_continuousAt.mpr fun t ↦
    (hasDerivAt_discreteTorusSrwKernel r t x y).continuousAt

private lemma hasDerivAt_finset_prod_real' {ι : Type*} [DecidableEq ι] (s : Finset ι)
    {f : ι → ℝ → ℝ} {f' : ι → ℝ} {r : ℝ}
    (hf : ∀ i ∈ s, HasDerivAt (f i) (f' i) r) :
    HasDerivAt (fun t ↦ ∏ i ∈ s, f i t)
      (∑ i ∈ s, (∏ j ∈ s.erase i, f j r) * f' i) r := by
  induction s using Finset.induction_on with
  | empty => simpa using hasDerivAt_const r (1 : ℝ)
  | insert a s ha ih =>
      have hd := (hf a (Finset.mem_insert_self a s)).mul
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      simp_rw [Finset.prod_insert ha, Finset.sum_insert ha, Finset.erase_insert ha]
      refine hd.congr_deriv ?_
      rw [mul_comm (f' a), Finset.mul_sum]; congr 1
      refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hia : a ≠ i := fun h ↦ ha (h ▸ hi)
      rw [Finset.erase_insert_of_ne hia,
        Finset.prod_insert (fun hm ↦ ha (Finset.mem_of_mem_erase hm)), mul_assoc]

/-- Coordinate tensorization of `discreteTorusSrwKernel d N r t` into the product of
$1$-dimensional `discreteTorusSrwKernel1D N r t` factors. -/
theorem discreteTorusSrwKernel_eq_prod (d N : ℕ) [NeZero N] (r t : ℝ)
    (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r t x y =
      ∏ i : Fin d, discreteTorusSrwKernel1D N r t (x i) (y i) := by
  let u : ℝ → (Fin d → ZMod N) → ℝ :=
    fun s z ↦ ∏ i : Fin d, discreteTorusSrwKernel1D N r s (z i) (y i)
  have hu_deriv : ∀ s z, HasDerivAt (fun τ ↦ u τ z)
      (jumpGenerator (torusStepRate d N r) (u s) z) s := fun s z ↦ by
    have hprod := hasDerivAt_finset_prod_real' (Finset.univ : Finset (Fin d))
      fun i _ ↦ hasDerivAt_discreteTorusSrwKernel1D r s (z i) (y i)
    rw [jumpGenerator_torusStepRate, discreteTorusSrwLaplacian_def, Finset.mul_sum]
    refine hprod.congr_deriv (Finset.sum_congr rfl fun i _ ↦ ?_)
    let c : ℝ := ∏ j ∈ Finset.univ.erase i, discreteTorusSrwKernel1D N r s (z j) (y j)
    have hsh (δ : ZMod N) :
        u s (z + Pi.single i δ) = c * discreteTorusSrwKernel1D N r s (z i + δ) (y i) := by
      dsimp only [u, c]
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), mul_comm]
      exact congrArg₂ (· * ·) (Finset.prod_congr rfl fun j hj ↦ by
        simp [Pi.add_apply, Pi.single_eq_of_ne (Finset.ne_of_mem_erase hj)])
        (by simp [Pi.add_apply])
    have hp := hsh 1
    have hm : u s (z - Pi.single i 1) = c * discreteTorusSrwKernel1D N r s (z i - 1) (y i) := by
      simpa [sub_eq_add_neg, Pi.single_neg] using hsh (-1)
    have h0 : u s z = c * discreteTorusSrwKernel1D N r s (z i) (y i) := by simpa using hsh 0
    dsimp [c] at hp hm h0 ⊢; rw [hp, hm, h0]; ring
  have heq := congrFun (eq_jumpSemigroup_of_hasDerivAt (torusStepRate d N r) u hu_deriv t) x
  have hu0 : u 0 = fun k : Fin d → ZMod N ↦ if k = y then 1 else 0 := by
    ext k; simp only [u, discreteTorusSrwKernel1D_zero]
    by_cases hky : k = y
    · subst hky; simp
    · simp only [hky, ↓reduceIte]
      obtain ⟨i, hi⟩ : ∃ i : Fin d, k i ≠ y i := by by_contra! h; exact hky (funext h)
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])
  rw [hu0, ← heatKernelMatrix_apply_eq_jumpSemigroup, ← discreteTorusSrwKernel_def] at heq
  exact heq.symm

theorem discreteTorusSrwKernel_one_dim_eq (N : ℕ) [NeZero N] (r t : ℝ)
    (x y : Fin 1 → ZMod N) :
    discreteTorusSrwKernel 1 N r t x y = discreteTorusSrwKernel1D N r t (x 0) (y 0) := by
  rw [discreteTorusSrwKernel_eq_prod, Fin.prod_univ_one]

/-- Bridge between `discreteTorusSrwKernel` and `heatKernelMatrix (torusSrwRate d N)` for `3 ≤ N`:
`discreteTorusSrwKernel d N r t x y = heatKernelMatrix (torusSrwRate d N) (2 * r * t) x y`. -/
theorem discreteTorusSrwKernel_eq_heatKernelMatrix_torusSrwRate {d N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (r t : ℝ) (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N r t x y = heatKernelMatrix (torusSrwRate d N) (2 * r * t) x y := by
  have hrate : torusStepRate d N r = fun a b ↦ (2 * r) * torusSrwRate d N a b :=
    funext fun a ↦ funext fun b ↦ torusStepRate_eq_two_mul_torusSrwRate_of_three_le hN r a b
  rw [discreteTorusSrwKernel_def, hrate, heatKernelMatrix_scale, mul_assoc]

/-- At `r = 1 / 2` and `3 ≤ N`, `discreteTorusSrwKernel d N (1 / 2) t` equals
`heatKernelMatrix (torusSrwRate d N) t`. -/
theorem discreteTorusSrwKernel_half_eq_heatKernelMatrix_torusSrwRate {d N : ℕ} [NeZero N]
    (hN : 3 ≤ N) (t : ℝ) (x y : Fin d → ZMod N) :
    discreteTorusSrwKernel d N (1 / 2) t x y = heatKernelMatrix (torusSrwRate d N) t x y := by
  rw [discreteTorusSrwKernel_eq_heatKernelMatrix_torusSrwRate hN]; ring_nf

/-- At `N = 2`, `discreteTorusSrwKernel d 2 r t` relates to `heatKernelMatrix (torusSrwRate d 2)`
via time factor `4 * r`. -/
theorem discreteTorusSrwKernel_two_eq_heatKernelMatrix_torusSrwRate (d : ℕ) (r t : ℝ)
    (x y : Fin d → ZMod 2) :
    discreteTorusSrwKernel d 2 r t x y = heatKernelMatrix (torusSrwRate d 2) (4 * r * t) x y := by
  have hrate : torusStepRate d 2 r = fun a b ↦ (4 * r) * torusSrwRate d 2 a b :=
    funext fun a ↦ funext fun b ↦ torusStepRate_two_eq_four_mul_torusSrwRate d r a b
  rw [discreteTorusSrwKernel_def, hrate, heatKernelMatrix_scale, mul_assoc]

/-- At `N = 1`, `discreteTorusSrwKernel d 1 r t x y = 1`. -/
theorem discreteTorusSrwKernel_one_eq_one (d : ℕ) (r t : ℝ) (x y : Fin d → ZMod 1) :
    discreteTorusSrwKernel d 1 r t x y = 1 := by
  have h := sum_discreteTorusSrwKernel_row (d := d) (N := 1) r t x
  rwa [Fintype.sum_subsingleton _ y] at h

/-- At `N = 1`, `heatKernelMatrix (torusSrwRate d 1) t x y = 1`. -/
theorem heatKernelMatrix_torusSrwRate_one_eq_one (d : ℕ) (t : ℝ) (x y : Fin d → ZMod 1) :
    heatKernelMatrix (torusSrwRate d 1) t x y = 1 := by
  have h := sum_heatKernelMatrix_row (torusSrwRate d 1) t x
  rwa [Fintype.sum_subsingleton _ y] at h

end CanonicalTorusKernel

end ProbabilityTheory

end
