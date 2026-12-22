/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Combinatorics.WeightedGraph.FormalOperator
public import Mathlib.Order.Filter.Extr

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Finite-Graph Dirichlet Energy, Variational Minimizers, and Maximum Principle

This module develops the discrete Dirichlet problem on finite weighted graphs $(V, b)$ with
locally summable nonnegative symmetric edge weight $b : V \to V \to \mathbb{R}$
(`WeightedGraph.IsGraphWeight`) and boundary set $\Gamma \subseteq V$, without assuming
connectedness of the support graph or nonemptiness of $\Gamma$. It establishes the variational
equivalence between harmonic boundary-value solutions and minimizers of the discrete Dirichlet
energy, global existence of minimizers and Dirichlet solutions via truncation and compactness,
componentwise maximum/minimum principles, uniqueness, and boundary-data stability on vertices
connected to $\Gamma$, a Markov transition bridge for harmonicity, and concrete non-vacuity and
sharpness witnesses.

## Main declarations

- **Dirichlet energy and finite sums**: `WeightedGraph.dirichletEnergy`,
  `WeightedGraph.dirichletEnergy_def`, `WeightedGraph.dirichletEnergy_nonneg`,
  `WeightedGraph.dirichletEnergy_zero`, `WeightedGraph.dirichletEnergy_const`,
  `WeightedGraph.dirichletEnergy_add_const`, `WeightedGraph.dirichletEnergy_neg`,
  `WeightedGraph.dirichletEnergy_smul`, `WeightedGraph.dirichletEnergy_eq_two_mul_schrodingerForm`,
  `WeightedGraph.weightedDegree_eq_sum`, `WeightedGraph.formalLaplacian_eq_sum`.
- **Discrete Dirichlet boundary-value problem**: `WeightedGraph.IsDirichletSolution`,
  `WeightedGraph.isDirichletSolution_def`, `WeightedGraph.isDirichletSolution_iff`,
  `WeightedGraph.IsDirichletSolution.eq_on`, `WeightedGraph.IsDirichletSolution.laplacian_eq_zero`,
  `WeightedGraph.IsDirichletSolution.add`, `WeightedGraph.IsDirichletSolution.sub`,
  `WeightedGraph.IsDirichletSolution.smul`, `WeightedGraph.IsDirichletSolution.neg`,
  `WeightedGraph.IsDirichletSolution.const`.
- **Discrete Green identity and variational characterization**:
  `WeightedGraph.sum_mul_formalLaplacian_eq_half_sum`, `WeightedGraph.dirichletEnergy_add_eq`,
  `WeightedGraph.isDirichletSolution_iff_isMinOn_dirichletEnergy`.
- **Global existence of minimizers and solutions**: `WeightedGraph.dirichletEnergy_clamp_le`,
  `WeightedGraph.exists_isMinOn_dirichletEnergy`, `WeightedGraph.exists_isDirichletSolution`.
- **Componentwise maximum principle, uniqueness, and stability**:
  `WeightedGraph.IsDirichletSolution.exists_reachable_le`,
  `WeightedGraph.IsDirichletSolution.exists_reachable_ge`,
  `WeightedGraph.IsDirichletSolution.eq_of_exists_reachable`,
  `WeightedGraph.IsDirichletSolution.abs_le_sup'_of_exists_reachable`,
  `WeightedGraph.IsDirichletSolution.abs_sub_le_sup'_of_exists_reachable`.
- **Random walk transition bridge**: `WeightedGraph.rwTransition`,
  `WeightedGraph.rwTransition_def`, `WeightedGraph.rwTransition_nonneg`,
  `WeightedGraph.sum_rwTransition_eq_one`, `WeightedGraph.formalLaplacian_eq_zero_iff_rwTransition`.
- **Non-vacuity and sharpness witnesses**: `WeightedGraph.path3Weight`, `WeightedGraph.path3BC`,
  `WeightedGraph.path3Sol`, `WeightedGraph.isGraphWeight_path3Weight`,
  `WeightedGraph.isDirichletSolution_path3`, `WeightedGraph.eq_path3Sol_of_isDirichletSolution`,
  `WeightedGraph.exists_unique_dirichletSolution_path3`,
  `WeightedGraph.exists_two_dirichletSolutions_fin2`.

## References

- F. R. K. Chung, *Spectral Graph Theory*, CBMS Regional Conference Series in Mathematics 92,
  American Mathematical Society, 1997.
- P. G. Doyle and J. L. Snell, *Random Walks and Electric Networks*, Carus Mathematical
  Monographs 22, Mathematical Association of America, 1984.
- M. Keller, D. Lenz, and R. K. Wojciechowski, *Graphs and Discrete Dirichlet Spaces*,
  Grundlehren der mathematischen Wissenschaften 358, Springer, 2021.
* Matthew Thorpe, Bao Wang, *Robust Certification for Laplace Learning on Geometric Graphs*,
  arXiv:2104.10837 (2021) (source licensed under CC0 1.0).
-/

@[expose] public section

namespace WeightedGraph

/-! ### Dirichlet Energy and Finite-Graph Laplacian -/

section DirichletEnergy

variable {V : Type*} [Fintype V]

/-- The discrete Dirichlet energy $\mathcal{E}_b(u) = \sum_{x, y \in V} b(x, y) (u(x) - u(y))^2$
of a real-valued vertex function $u$ on a finite weighted graph. -/
noncomputable def dirichletEnergy (b : V → V → ℝ) (u : V → ℝ) : ℝ :=
  ∑ x : V, ∑ y : V, b x y * (u x - u y) ^ 2

lemma dirichletEnergy_def (b : V → V → ℝ) (u : V → ℝ) :
    dirichletEnergy b u = ∑ x : V, ∑ y : V, b x y * (u x - u y) ^ 2 := rfl

/-- Nonnegativity of the discrete Dirichlet energy for any graph weight. -/
theorem dirichletEnergy_nonneg {b : V → V → ℝ} (hb : IsGraphWeight b) (u : V → ℝ) :
    0 ≤ dirichletEnergy b u :=
  Finset.sum_nonneg fun x _ ↦ Finset.sum_nonneg fun y _ ↦
    mul_nonneg (hb.nonneg x y) (sq_nonneg _)

@[simp, grind =] lemma dirichletEnergy_zero (b : V → V → ℝ) :
    dirichletEnergy b 0 = 0 := by
  simp [dirichletEnergy_def]

@[simp] lemma dirichletEnergy_const (b : V → V → ℝ) (c : ℝ) :
    dirichletEnergy b (fun _ ↦ c) = 0 := by
  simp [dirichletEnergy_def]

/-- Translation invariance of the discrete Dirichlet energy under adding a constant function. -/
theorem dirichletEnergy_add_const (b : V → V → ℝ) (u : V → ℝ) (c : ℝ) :
    dirichletEnergy b (fun x ↦ u x + c) = dirichletEnergy b u := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring

/-- Sign invariance of the discrete Dirichlet energy. -/
theorem dirichletEnergy_neg (b : V → V → ℝ) (u : V → ℝ) :
    dirichletEnergy b (-u) = dirichletEnergy b u := by
  rw [dirichletEnergy_def, dirichletEnergy_def]
  exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by
    simp only [Pi.neg_apply]; ring

/-- Quadratic homogeneity of the discrete Dirichlet energy under scalar multiplication. -/
theorem dirichletEnergy_smul (b : V → V → ℝ) (c : ℝ) (u : V → ℝ) :
    dirichletEnergy b (c • u) = c ^ 2 * dirichletEnergy b u := by
  rw [dirichletEnergy_def, dirichletEnergy_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul]; ring

/-- On a finite vertex set, the discrete Dirichlet energy equals twice the pure ($q = 0$)
Schrödinger quadratic form evaluated on the corresponding finitely supported function. -/
theorem dirichletEnergy_eq_two_mul_schrodingerForm (b : V → V → ℝ) (u : V → ℝ) :
    dirichletEnergy b u = 2 * schrodingerForm b 0 (Finsupp.equivFunOnFinite.symm u) := by
  rw [dirichletEnergy_def, schrodingerForm_eq]
  simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, tsum_fintype,
    Fintype.sum_prod_type, Finsupp.coe_equivFunOnFinite_symm]
  ring

/-- Finite-sum representation of the weighted degree $\deg_b(x) = \sum_{y \in V} b(x, y)$. -/
theorem weightedDegree_eq_sum (b : V → V → ℝ) (x : V) :
    weightedDegree b x = ∑ y : V, b x y := by
  rw [weightedDegree_def, tsum_fintype]

/-- Finite-sum representation of the formal Laplacian $(L_b u)(x) = \sum_{y \in V} b(x, y)
(u(x) - u(y))$. -/
theorem formalLaplacian_eq_sum (b : V → V → ℝ) (u : V → ℝ) (x : V) :
    formalLaplacian b u x = ∑ y : V, b x y * (u x - u y) := by
  rw [formalLaplacian_def, tsum_fintype]

end DirichletEnergy

/-! ### Discrete Dirichlet Boundary-Value Problem -/

section DirichletSolution

variable {V : Type*}

/-- A function $u : V \to \mathbb{R}$ solves the discrete Dirichlet problem for graph weight $b$,
boundary set $\Gamma \subseteq V$, and boundary data $g : V \to \mathbb{R}$ if $u = g$ on $\Gamma$
and $(L_b u)(x) = 0$ at every interior vertex $x \notin \Gamma$. -/
def IsDirichletSolution (b : V → V → ℝ) (Γ : Finset V) (g u : V → ℝ) : Prop :=
  (∀ x ∈ Γ, u x = g x) ∧ ∀ x ∉ Γ, formalLaplacian b u x = 0

lemma isDirichletSolution_def (b : V → V → ℝ) (Γ : Finset V) (g u : V → ℝ) :
    IsDirichletSolution b Γ g u =
      ((∀ x ∈ Γ, u x = g x) ∧ ∀ x ∉ Γ, formalLaplacian b u x = 0) := rfl

@[simp, grind =] lemma isDirichletSolution_iff (b : V → V → ℝ) (Γ : Finset V) (g u : V → ℝ) :
    IsDirichletSolution b Γ g u ↔
      (∀ x ∈ Γ, u x = g x) ∧ ∀ x ∉ Γ, formalLaplacian b u x = 0 := Iff.rfl

lemma IsDirichletSolution.eq_on {b : V → V → ℝ} {Γ : Finset V} {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) {x : V} (hx : x ∈ Γ) : u x = g x :=
  hu.1 x hx

lemma IsDirichletSolution.laplacian_eq_zero {b : V → V → ℝ} {Γ : Finset V} {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) {x : V} (hx : x ∉ Γ) : formalLaplacian b u x = 0 :=
  hu.2 x hx

/-- Scalar multiplication preserves Dirichlet solutions with scaled boundary data. -/
theorem IsDirichletSolution.smul {b : V → V → ℝ} {Γ : Finset V} (c : ℝ) {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) :
    IsDirichletSolution b Γ (c • g) (c • u) :=
  ⟨fun x hx ↦ by simp only [Pi.smul_apply, smul_eq_mul, hu.eq_on hx],
    fun x hx ↦ by rw [formalLaplacian_smul, hu.laplacian_eq_zero hx, mul_zero]⟩

/-- Negation preserves Dirichlet solutions with negated boundary data. -/
theorem IsDirichletSolution.neg {b : V → V → ℝ} {Γ : Finset V} {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) :
    IsDirichletSolution b Γ (-g) (-u) :=
  ⟨fun x hx ↦ by simp only [Pi.neg_apply, hu.eq_on hx],
    fun x hx ↦ by rw [formalLaplacian_neg, hu.laplacian_eq_zero hx, neg_zero]⟩

/-- Constant functions solve the Dirichlet problem with matching constant boundary data. -/
theorem IsDirichletSolution.const (b : V → V → ℝ) (Γ : Finset V) (c : ℝ) :
    IsDirichletSolution b Γ (fun _ ↦ c) (fun _ ↦ c) :=
  ⟨fun _ _ ↦ rfl, fun x _ ↦ formalLaplacian_const b c x⟩

section FiniteLinearity

variable [Finite V]

/-- Superposition of Dirichlet solutions on a finite graph. -/
theorem IsDirichletSolution.add {b : V → V → ℝ} {Γ : Finset V} {g₁ g₂ u₁ u₂ : V → ℝ}
    (hu₁ : IsDirichletSolution b Γ g₁ u₁) (hu₂ : IsDirichletSolution b Γ g₂ u₂) :
    IsDirichletSolution b Γ (g₁ + g₂) (u₁ + u₂) := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨fun x hx ↦ by simp only [Pi.add_apply, hu₁.eq_on hx, hu₂.eq_on hx], fun x hx ↦ ?_⟩
  have hlin : formalLaplacian b (u₁ + u₂) x =
      formalLaplacian b u₁ x + formalLaplacian b u₂ x := by
    simp only [formalLaplacian_eq_sum, Pi.add_apply]
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  rw [hlin, hu₁.laplacian_eq_zero hx, hu₂.laplacian_eq_zero hx, add_zero]

/-- Difference of Dirichlet solutions on a finite graph. -/
theorem IsDirichletSolution.sub {b : V → V → ℝ} {Γ : Finset V} {g₁ g₂ u₁ u₂ : V → ℝ}
    (hu₁ : IsDirichletSolution b Γ g₁ u₁) (hu₂ : IsDirichletSolution b Γ g₂ u₂) :
    IsDirichletSolution b Γ (g₁ - g₂) (u₁ - u₂) := by
  rw [sub_eq_add_neg, sub_eq_add_neg]
  exact hu₁.add hu₂.neg

end FiniteLinearity

end DirichletSolution

/-! ### Discrete Green Identity and Variational Equivalence -/

section Variational

variable {V : Type*} [Fintype V]

/-- Discrete Green's first identity on a finite symmetric weighted graph:
$\sum_{x \in V} \varphi(x) (L_b u)(x) =
\frac{1}{2} \sum_{x, y \in V} b(x, y)(u(x) - u(y))(\varphi(x) - \varphi(y))$. -/
theorem sum_mul_formalLaplacian_eq_half_sum {b : V → V → ℝ} (hb : IsGraphWeight b)
    (u φ : V → ℝ) :
    ∑ x : V, φ x * formalLaplacian b u x =
      (1 / 2 : ℝ) * ∑ x : V, ∑ y : V, b x y * (u x - u y) * (φ x - φ y) := by
  let S : ℝ := ∑ x : V, ∑ y : V, b x y * (u x - u y) * φ x
  let T : ℝ := ∑ x : V, ∑ y : V, b x y * (u x - u y) * φ y
  have hL : ∑ x : V, φ x * formalLaplacian b u x = S := by
    simp only [formalLaplacian_eq_sum, Finset.mul_sum, S]
    exact Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦ by ring
  have hswap : T = -S := by
    dsimp only [T, S]
    rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by rw [hb.symm y x]; ring
  have hsplit : ∑ x : V, ∑ y : V, b x y * (u x - u y) * (φ x - φ y) = S - T := by
    dsimp only [S, T]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hL, hsplit, hswap]
  ring

/-- Quadratic expansion of the discrete Dirichlet energy around $u$ in direction $\varphi$:
$\mathcal{E}_b(u + \varphi) = \mathcal{E}_b(u) + 4 \sum_{x \in V} \varphi(x) (L_b u)(x) +
\mathcal{E}_b(\varphi)$. -/
theorem dirichletEnergy_add_eq {b : V → V → ℝ} (hb : IsGraphWeight b) (u φ : V → ℝ) :
    dirichletEnergy b (u + φ) =
      dirichletEnergy b u + 4 * (∑ x : V, φ x * formalLaplacian b u x) +
        dirichletEnergy b φ := by
  have hexp : dirichletEnergy b (u + φ) =
      dirichletEnergy b u +
        2 * (∑ x : V, ∑ y : V, b x y * (u x - u y) * (φ x - φ y)) +
        dirichletEnergy b φ := by
    simp only [dirichletEnergy_def, Pi.add_apply]
    have hterm : ∀ x y : V, b x y * ((u x + φ x) - (u y + φ y)) ^ 2 =
        b x y * (u x - u y) ^ 2 + 2 * (b x y * (u x - u y) * (φ x - φ y)) +
          b x y * (φ x - φ y) ^ 2 := fun x y ↦ by ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp, sum_mul_formalLaplacian_eq_half_sum hb u φ]
  ring

/-- **Variational equivalence for the discrete Dirichlet problem**: for a graph weight $b$ on a
finite vertex set, $u$ solves the Dirichlet problem with boundary data $g$ on $\Gamma$ if and only
if $u = g$ on $\Gamma$ and $u$ minimizes the Dirichlet energy among all functions agreeing with
$g$ on $\Gamma$. -/
theorem isDirichletSolution_iff_isMinOn_dirichletEnergy {b : V → V → ℝ} (hb : IsGraphWeight b)
    (Γ : Finset V) (g u : V → ℝ) :
    IsDirichletSolution b Γ g u ↔
      (∀ x ∈ Γ, u x = g x) ∧
        IsMinOn (dirichletEnergy b) {v : V → ℝ | ∀ x ∈ Γ, v x = g x} u := by
  classical
  constructor
  · intro hu
    refine ⟨fun x hx ↦ hu.eq_on hx, isMinOn_iff.mpr fun v hv ↦ ?_⟩
    have huv : u + (v - u) = v := by ext x; simp
    have hcross : ∑ x : V, (v - u) x * formalLaplacian b u x = 0 := by
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hx : x ∈ Γ
      · simp [Pi.sub_apply, hv x hx, hu.eq_on hx]
      · simp [hu.laplacian_eq_zero hx]
    have hexp := dirichletEnergy_add_eq hb u (v - u)
    rw [huv, hcross] at hexp
    linarith [dirichletEnergy_nonneg hb (v - u)]
  · rintro ⟨hbc, hmin⟩
    refine ⟨hbc, fun x hx ↦ ?_⟩
    let φ : V → ℝ := fun y ↦ if y = x then 1 else 0
    have hquad : ∀ t : ℝ,
        0 ≤ 4 * t * formalLaplacian b u x + t ^ 2 * dirichletEnergy b φ := by
      intro t
      have hv_mem : u + t • φ ∈ {v : V → ℝ | ∀ y ∈ Γ, v y = g y} := by
        intro y hy
        have hyx : y ≠ x := fun hxy ↦ hx (hxy ▸ hy)
        simp [φ, hyx, hbc y hy]
      have hle : dirichletEnergy b u ≤ dirichletEnergy b (u + t • φ) := isMinOn_iff.mp hmin _ hv_mem
      have hcross : ∑ y : V, (t • φ) y * formalLaplacian b u y = t * formalLaplacian b u x := by
        rw [Finset.sum_eq_single x]
        · simp [φ]
        · intro y _ hyx; simp [φ, hyx]
        · intro hxin; exact (hxin (Finset.mem_univ x)).elim
      rw [dirichletEnergy_add_eq hb u (t • φ), hcross, dirichletEnergy_smul] at hle
      linarith
    by_contra hne
    set L : ℝ := formalLaplacian b u x
    set E : ℝ := dirichletEnergy b φ
    have hE : 0 ≤ E := dirichletEnergy_nonneg hb φ
    have hden : 0 < E + 1 := by linarith
    have ht := hquad (-L / (E + 1))
    have hneg : 4 * (-L / (E + 1)) * L + (-L / (E + 1)) ^ 2 * E =
        -(L ^ 2 * (3 * E + 4)) / (E + 1) ^ 2 := by
      field_simp [hden.ne']
      ring
    have hpos : 0 < L ^ 2 * (3 * E + 4) / (E + 1) ^ 2 := by positivity
    rw [hneg, neg_div] at ht
    linarith

end Variational

/-! ### Global Existence of Minimizers and Dirichlet Solutions -/

section Existence

variable {V : Type*} [Fintype V]

private lemma continuous_finset_sum_fun {ι α : Type*} [TopologicalSpace α] (s : Finset ι)
    (f : ι → α → ℝ) (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous (fun a ↦ ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

/-- Clamping a vertex function to $[-M, M]$ for $M \ge 0$ does not increase the discrete
Dirichlet energy. -/
theorem dirichletEnergy_clamp_le {b : V → V → ℝ} (hb : IsGraphWeight b) {M : ℝ} (hM : 0 ≤ M)
    (u : V → ℝ) :
    dirichletEnergy b (fun x ↦ max (-M) (min M (u x))) ≤ dirichletEnergy b u := by
  let clamp : ℝ → ℝ := fun t ↦ max (-M) (min M t)
  have h0 : clamp 0 = 0 := by
    dsimp only [clamp]
    rw [min_eq_right hM, max_eq_right (neg_nonpos.mpr hM)]
  have hmin_lip : ∀ s t : ℝ, |min M s - min M t| ≤ |s - t| := by
    intro s t
    rcases le_total s M with hs | hs <;> rcases le_total t M with ht | ht
    · rw [min_eq_right hs, min_eq_right ht]
    · rw [min_eq_right hs, min_eq_left ht, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [min_eq_left hs, min_eq_right ht, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [min_eq_left hs, min_eq_left ht, sub_self, abs_zero]; exact abs_nonneg _
  have hmax_lip : ∀ a c : ℝ, |max (-M) a - max (-M) c| ≤ |a - c| := by
    intro a c
    rcases le_total (-M) a with ha | ha <;> rcases le_total (-M) c with hc | hc
    · rw [max_eq_right ha, max_eq_right hc]
    · rw [max_eq_right ha, max_eq_left hc, abs_of_nonneg (by linarith),
        abs_of_nonneg (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_right hc, abs_of_nonpos (by linarith),
        abs_of_nonpos (by linarith)]; linarith
    · rw [max_eq_left ha, max_eq_left hc, sub_self, abs_zero]; exact abs_nonneg _
  have hlip : ∀ s t : ℝ, |clamp s - clamp t| ≤ |s - t| :=
    fun s t ↦ (hmax_lip (min M s) (min M t)).trans (hmin_lip s t)
  have hform := schrodingerForm_mapRange_le hb h0 hlip (Finsupp.equivFunOnFinite.symm u)
  have heq : (Finsupp.equivFunOnFinite.symm u).mapRange clamp h0 =
      Finsupp.equivFunOnFinite.symm (fun x ↦ clamp (u x)) := by
    ext x; simp [Finsupp.mapRange_apply]
  rw [heq] at hform
  rw [dirichletEnergy_eq_two_mul_schrodingerForm, dirichletEnergy_eq_two_mul_schrodingerForm]
  linarith

/-- Global existence of a Dirichlet energy minimizer on a finite weighted graph for arbitrary
boundary set $\Gamma \subseteq V$ and boundary data $g$, without requiring connectedness or
nonemptiness of $\Gamma$. -/
theorem exists_isMinOn_dirichletEnergy {b : V → V → ℝ} (hb : IsGraphWeight b)
    (Γ : Finset V) (g : V → ℝ) :
    ∃ u : V → ℝ, (∀ x ∈ Γ, u x = g x) ∧
      IsMinOn (dirichletEnergy b) {v : V → ℝ | ∀ x ∈ Γ, v x = g x} u := by
  classical
  let M : ℝ := if h : Γ.Nonempty then Γ.sup' h (fun x ↦ |g x|) else 0
  have hM : 0 ≤ M := by
    dsimp only [M]
    split_ifs with h
    · obtain ⟨x₀, hx₀⟩ := h
      exact (abs_nonneg (g x₀)).trans (Finset.le_sup' (fun x ↦ |g x|) hx₀)
    · exact le_rfl
  have hg_mem : ∀ x ∈ Γ, g x ∈ Set.Icc (-M) M := by
    intro x hx
    have hx_le : |g x| ≤ M := by
      dsimp only [M]
      split_ifs with hne
      · exact Finset.le_sup' (fun y ↦ |g y|) hx
      · exact (hne ⟨x, hx⟩).elim
    exact abs_le.mp hx_le
  let K : Set (V → ℝ) := {v : V → ℝ | (∀ x ∈ Γ, v x = g x) ∧ ∀ x : V, v x ∈ Set.Icc (-M) M}
  have hK_ne : K.Nonempty := by
    refine ⟨fun x ↦ if x ∈ Γ then g x else 0, ⟨fun x hx ↦ by simp [hx], fun x ↦ ?_⟩⟩
    dsimp only
    split_ifs with hx
    · exact hg_mem x hx
    · exact ⟨neg_nonpos.mpr hM, hM⟩
  have hK_eq : K =
      (⋂ x ∈ Γ, {v : V → ℝ | v x = g x}) ∩ Set.pi Set.univ (fun _ : V ↦ Set.Icc (-M) M) := by
    ext v
    simp only [K, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ,
      forall_true_left]
  have hclosed_bc : IsClosed (⋂ x ∈ Γ, {v : V → ℝ | v x = g x}) :=
    isClosed_biInter fun x _ ↦ isClosed_singleton.preimage (continuous_apply x)
  have hK_compact : IsCompact K := by
    rw [hK_eq]
    exact (isCompact_univ_pi fun _ ↦ isCompact_Icc).inter_left hclosed_bc
  have hcont : Continuous (dirichletEnergy b) := by
    have : dirichletEnergy b = fun u : V → ℝ ↦ ∑ x : V, ∑ y : V, b x y * (u x - u y) ^ 2 :=
      funext fun u ↦ dirichletEnergy_def b u
    rw [this]
    refine continuous_finset_sum_fun Finset.univ _ fun x _ ↦
      continuous_finset_sum_fun Finset.univ _ fun y _ ↦ ?_
    exact continuous_const.mul (((continuous_apply x).sub (continuous_apply y)).pow 2)
  obtain ⟨u, huK, hu_min⟩ := hK_compact.exists_isMinOn hK_ne hcont.continuousOn
  refine ⟨u, huK.1, isMinOn_iff.mpr fun v hv ↦ ?_⟩
  let vClamp : V → ℝ := fun x ↦ max (-M) (min M (v x))
  have hvClamp_mem : vClamp ∈ K := by
    refine ⟨fun x hx ↦ ?_, fun x ↦ ?_⟩
    · have hx_mem := hg_mem x hx
      dsimp only [vClamp]
      rw [hv x hx, min_eq_right hx_mem.2, max_eq_right hx_mem.1]
    · dsimp only [vClamp]
      refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  exact (isMinOn_iff.mp hu_min vClamp hvClamp_mem).trans (dirichletEnergy_clamp_le hb hM v)

end Existence

section ExistenceFinite

variable {V : Type*} [Finite V]

/-- Global existence of a solution to the discrete Dirichlet problem on any finite weighted
graph. -/
theorem exists_isDirichletSolution {b : V → V → ℝ} (hb : IsGraphWeight b)
    (Γ : Finset V) (g : V → ℝ) :
    ∃ u : V → ℝ, IsDirichletSolution b Γ g u := by
  have : Fintype V := Fintype.ofFinite V
  obtain ⟨u, hbc, hmin⟩ := exists_isMinOn_dirichletEnergy hb Γ g
  exact ⟨u, (isDirichletSolution_iff_isMinOn_dirichletEnergy hb Γ g u).mpr ⟨hbc, hmin⟩⟩

end ExistenceFinite

/-! ### Componentwise Maximum Principle, Uniqueness, and Stability -/

section MaximumPrinciple

variable {V : Type*} [Finite V]

private lemma eq_of_adj_of_harmonic_le {b : V → V → ℝ} (hb : IsGraphWeight b) {u : V → ℝ}
    {m : ℝ} {x y z : V} (hx_reach : (supportGraph b hb).Reachable x y)
    (hmax : ∀ w : V, (supportGraph b hb).Reachable x w → u w ≤ m)
    (hy_eq : u y = m) (hy_harm : formalLaplacian b u y = 0)
    (hadj : (supportGraph b hb).Adj y z) : u z = m := by
  have : Fintype V := Fintype.ofFinite V
  have hterm_nonneg : ∀ w : V, 0 ≤ b y w * (u y - u w) := by
    intro w
    by_cases hbw : 0 < b y w
    · have hw_reach : (supportGraph b hb).Reachable x w :=
        hx_reach.trans ((supportGraph_adj b hb y w).mpr hbw).reachable
      exact mul_nonneg hbw.le (sub_nonneg.mpr (hy_eq ▸ hmax w hw_reach))
    · have hbw0 : b y w = 0 := le_antisymm (not_lt.mp hbw) (hb.nonneg y w)
      rw [hbw0, zero_mul]
  rw [formalLaplacian_eq_sum] at hy_harm
  have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ hterm_nonneg w).mp hy_harm z
    (Finset.mem_univ z)
  have hpos : 0 < b y z := (supportGraph_adj b hb y z).mp hadj
  have hdiff : u y - u z = 0 := (mul_eq_zero.mp hzero).resolve_left hpos.ne'
  linarith

private lemma walk_max_propagate {b : V → V → ℝ} (hb : IsGraphWeight b) {Γ : Finset V}
    {g u : V → ℝ} (hu : IsDirichletSolution b Γ g u) {m : ℝ} {x : V}
    (hmax : ∀ w : V, (supportGraph b hb).Reachable x w → u w ≤ m) :
    ∀ {a c : V}, (supportGraph b hb).Walk a c → (supportGraph b hb).Reachable x a →
      u a = m → (∃ z ∈ Γ, (supportGraph b hb).Reachable x z ∧ u z = m) ∨ u c = m := by
  classical
  intro a c p
  induction p with
  | nil =>
    intro _ ha_eq
    exact Or.inr ha_eq
  | @cons a b' c hadj q ih =>
    intro ha_reach ha_eq
    by_cases haΓ : a ∈ Γ
    · exact Or.inl ⟨a, haΓ, ha_reach, ha_eq⟩
    · have hb'_eq : u b' = m :=
        eq_of_adj_of_harmonic_le hb ha_reach hmax ha_eq (hu.laplacian_eq_zero haΓ) hadj
      exact ih (ha_reach.trans hadj.reachable) hb'_eq

/-- **Componentwise discrete maximum principle**: if $u$ solves the Dirichlet problem with boundary
data $g$ on $\Gamma$ and a vertex $x$ is reachable in the support graph of $b$ from some boundary
vertex in $\Gamma$, then $u(x) \le g(z)$ for some reachable boundary vertex $z \in \Gamma$. -/
theorem IsDirichletSolution.exists_reachable_le {b : V → V → ℝ} {Γ : Finset V} {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) {hb : IsGraphWeight b} {x : V}
    (hreach : ∃ z ∈ Γ, (supportGraph b hb).Reachable x z) :
    ∃ z ∈ Γ, (supportGraph b hb).Reachable x z ∧ u x ≤ g z := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let C : Finset V := Finset.univ.filter fun y ↦ (supportGraph b hb).Reachable x y
  have hC_ne : C.Nonempty := ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ x, .refl x⟩⟩
  obtain ⟨y₀, hy₀C, hy₀_max⟩ := C.exists_max_image u hC_ne
  have hy₀_reach : (supportGraph b hb).Reachable x y₀ := (Finset.mem_filter.mp hy₀C).2
  have hmax : ∀ w : V, (supportGraph b hb).Reachable x w → u w ≤ u y₀ :=
    fun w hw ↦ hy₀_max w (Finset.mem_filter.mpr ⟨Finset.mem_univ w, hw⟩)
  have hx_le : u x ≤ u y₀ := hmax x (.refl x)
  obtain ⟨z₀, hz₀Γ, hz₀_reach⟩ := hreach
  obtain ⟨p⟩ := hy₀_reach.symm.trans hz₀_reach
  rcases walk_max_propagate hb hu hmax p hy₀_reach rfl with
    ⟨z, hzΓ, hz_reach, hz_eq⟩ | hz₀_eq
  · exact ⟨z, hzΓ, hz_reach, by rw [← hu.eq_on hzΓ, hz_eq]; exact hx_le⟩
  · exact ⟨z₀, hz₀Γ, hz₀_reach, by rw [← hu.eq_on hz₀Γ, hz₀_eq]; exact hx_le⟩

/-- **Componentwise discrete minimum principle**: if $u$ solves the Dirichlet problem with boundary
data $g$ on $\Gamma$ and a vertex $x$ is reachable in the support graph of $b$ from $\Gamma$, then
$g(z) \le u(x)$ for some reachable boundary vertex $z \in \Gamma$. -/
theorem IsDirichletSolution.exists_reachable_ge {b : V → V → ℝ} {Γ : Finset V} {g u : V → ℝ}
    (hu : IsDirichletSolution b Γ g u) {hb : IsGraphWeight b} {x : V}
    (hreach : ∃ z ∈ Γ, (supportGraph b hb).Reachable x z) :
    ∃ z ∈ Γ, (supportGraph b hb).Reachable x z ∧ g z ≤ u x := by
  obtain ⟨z, hzΓ, hz_reach, hle⟩ := hu.neg.exists_reachable_le hreach
  exact ⟨z, hzΓ, hz_reach, by simp only [Pi.neg_apply] at hle; linarith⟩

/-- **Componentwise uniqueness**: any two Dirichlet solutions for the same boundary data $g$ on
$\Gamma$ agree at every vertex $x$ connected to $\Gamma$ in the support graph of $b$. -/
theorem IsDirichletSolution.eq_of_exists_reachable {b : V → V → ℝ} {Γ : Finset V} {g u₁ u₂ : V → ℝ}
    (hu₁ : IsDirichletSolution b Γ g u₁) (hu₂ : IsDirichletSolution b Γ g u₂)
    {hb : IsGraphWeight b} {x : V}
    (hreach : ∃ z ∈ Γ, (supportGraph b hb).Reachable x z) :
    u₁ x = u₂ x := by
  obtain ⟨z₁, _, _, hle⟩ := (hu₁.sub hu₂).exists_reachable_le hreach
  obtain ⟨z₂, _, _, hge⟩ := (hu₁.sub hu₂).exists_reachable_ge hreach
  simp only [Pi.sub_apply, sub_self] at hle hge
  linarith

/-- Pointwise bound on a Dirichlet solution by the supremum norm of the boundary data at every
vertex connected to $\Gamma$. -/
theorem IsDirichletSolution.abs_le_sup'_of_exists_reachable {b : V → V → ℝ} {Γ : Finset V}
    {g u : V → ℝ} (hu : IsDirichletSolution b Γ g u) {hb : IsGraphWeight b} {x : V}
    (hreach : ∃ z ∈ Γ, (supportGraph b hb).Reachable x z) :
    |u x| ≤ Γ.sup' ⟨hreach.choose, hreach.choose_spec.1⟩ (fun z ↦ |g z|) := by
  obtain ⟨z₁, hz₁Γ, _, hle⟩ := hu.exists_reachable_le hreach
  obtain ⟨z₂, hz₂Γ, _, hge⟩ := hu.exists_reachable_ge hreach
  have h1 : g z₁ ≤ Γ.sup' ⟨hreach.choose, hreach.choose_spec.1⟩ (fun z ↦ |g z|) :=
    (le_abs_self (g z₁)).trans (Finset.le_sup' (fun z ↦ |g z|) hz₁Γ)
  have h2 : -(Γ.sup' ⟨hreach.choose, hreach.choose_spec.1⟩ (fun z ↦ |g z|)) ≤ g z₂ := by
    have hle2 : |g z₂| ≤ Γ.sup' ⟨hreach.choose, hreach.choose_spec.1⟩ (fun z ↦ |g z|) :=
      Finset.le_sup' (fun z ↦ |g z|) hz₂Γ
    linarith [neg_abs_le (g z₂)]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- **Boundary-data stability**: the pointwise difference between two Dirichlet solutions with
boundary data $g_1, g_2$ on $\Gamma$ is bounded at every vertex connected to $\Gamma$ by the
supremum norm of $g_1 - g_2$ on $\Gamma$. -/
theorem IsDirichletSolution.abs_sub_le_sup'_of_exists_reachable {b : V → V → ℝ} {Γ : Finset V}
    {g₁ g₂ u₁ u₂ : V → ℝ} (hu₁ : IsDirichletSolution b Γ g₁ u₁)
    (hu₂ : IsDirichletSolution b Γ g₂ u₂) {hb : IsGraphWeight b} {x : V}
    (hreach : ∃ z ∈ Γ, (supportGraph b hb).Reachable x z) :
    |u₁ x - u₂ x| ≤ Γ.sup' ⟨hreach.choose, hreach.choose_spec.1⟩ (fun z ↦ |g₁ z - g₂ z|) :=
  (hu₁.sub hu₂).abs_le_sup'_of_exists_reachable hreach

end MaximumPrinciple

/-! ### Random Walk Transition Bridge -/

section RandomWalkDef

variable {V : Type*} [DecidableEq V]

/-- The reversible random-walk transition kernel associated with a graph weight $b$, given by
$P_b(x, y) = b(x, y) / \deg_b(x)$ when $\deg_b(x) \ne 0$, and the lazy-staying indicator
$\mathbf{1}_{x = y}$ at isolated vertices with $\deg_b(x) = 0$. -/
noncomputable def rwTransition (b : V → V → ℝ) (x y : V) : ℝ :=
  if weightedDegree b x = 0 then (if x = y then 1 else 0) else b x y / weightedDegree b x

lemma rwTransition_def (b : V → V → ℝ) (x y : V) :
    rwTransition b x y =
      if weightedDegree b x = 0 then (if x = y then 1 else 0) else b x y / weightedDegree b x :=
  rfl

/-- Nonnegativity of the random-walk transition probabilities for a graph weight. -/
theorem rwTransition_nonneg {b : V → V → ℝ} (hb : IsGraphWeight b) (x y : V) :
    0 ≤ rwTransition b x y := by
  rw [rwTransition_def]
  split_ifs
  · norm_num
  · norm_num
  · exact div_nonneg (hb.nonneg x y) (weightedDegree_nonneg hb x)

end RandomWalkDef

section RandomWalkFinite

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Stochasticity of the random-walk transition kernel: $\sum_{y \in V} P_b(x, y) = 1$ at every
vertex $x \in V$. -/
theorem sum_rwTransition_eq_one {b : V → V → ℝ} (hb : IsGraphWeight b) (x : V) :
    ∑ y : V, rwTransition b x y = 1 := by
  rcases (weightedDegree_nonneg hb x).eq_or_lt with hdeg | hdeg
  · simp_rw [rwTransition_def]
    simp [← hdeg]
  · have hne : weightedDegree b x ≠ 0 := hdeg.ne'
    have hval : ∀ y : V, rwTransition b x y = b x y / weightedDegree b x := fun y ↦ by
      rw [rwTransition_def]; simp [hne]
    simp_rw [hval, div_eq_mul_inv]
    rw [← Finset.sum_mul, ← weightedDegree_eq_sum, mul_inv_cancel₀ hne]

/-- Equivalence between discrete harmonicity $(L_b u)(x) = 0$ and the mean-value property
$\sum_{y \in V} P_b(x, y) u(y) = u(x)$ at any non-isolated vertex ($\deg_b(x) > 0$). -/
theorem formalLaplacian_eq_zero_iff_rwTransition (b : V → V → ℝ) {x : V}
    (hdeg : 0 < weightedDegree b x) (u : V → ℝ) :
    formalLaplacian b u x = 0 ↔ ∑ y : V, rwTransition b x y * u y = u x := by
  have hne : weightedDegree b x ≠ 0 := hdeg.ne'
  have hval : ∀ y : V, rwTransition b x y = b x y / weightedDegree b x := fun y ↦ by
    rw [rwTransition_def]; simp [hne]
  have hsum_rw : ∑ y : V, rwTransition b x y * u y =
      (∑ y : V, b x y * u y) / weightedDegree b x := by
    simp_rw [hval, div_eq_mul_inv]
    rw [show (∑ y : V, (b x y * (weightedDegree b x)⁻¹) * u y) =
        ∑ y : V, (b x y * u y) * (weightedDegree b x)⁻¹ from
      Finset.sum_congr rfl fun y _ ↦ by ring, ← Finset.sum_mul, ← div_eq_mul_inv]
  have hL : formalLaplacian b u x = weightedDegree b x * u x - ∑ y : V, b x y * u y := by
    rw [formalLaplacian_eq_sum, weightedDegree_eq_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun y _ ↦ by ring
  rw [hL, hsum_rw, div_eq_iff hne, sub_eq_zero]
  constructor <;> intro h <;> linarith

end RandomWalkFinite

/-! ### Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- Unit nearest-neighbor edge weight on the $3$-vertex path $0 \sim 1 \sim 2$. -/
def path3Weight (i j : Fin 3) : ℝ :=
  if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) ∨ (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 else 0

/-- Boundary values on the $3$-vertex path prescribing $g(0) = 0$ and $g(2) = 2$. -/
def path3BC (i : Fin 3) : ℝ := if i = 2 then 2 else 0

/-- Unique harmonic extension $u = (0, 1, 2)$ on the $3$-vertex path with $u(0) = 0$ and
$u(2) = 2$. -/
def path3Sol (i : Fin 3) : ℝ := (i : ℝ)

/-- Verification that the unit nearest-neighbor weight on the $3$-vertex path is a locally
summable graph weight. -/
theorem isGraphWeight_path3Weight : IsGraphWeight path3Weight := by
  refine ⟨fun i j ↦ ?_, fun i j ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [path3Weight]; split_ifs <;> norm_num
  · fin_cases i <;> fin_cases j <;> simp [path3Weight]
  · fin_cases i <;> simp [path3Weight]
  · exact summable_of_ne_finset_zero (s := Finset.univ) fun y hy ↦ (hy (Finset.mem_univ y)).elim

/-- Non-vacuity witness: $u = (0, 1, 2)$ solves the discrete Dirichlet problem on the $3$-vertex
path with boundary $\Gamma = \{0, 2\}$ and data $g(0) = 0$, $g(2) = 2$. -/
theorem isDirichletSolution_path3 :
    IsDirichletSolution path3Weight ({0, 2} : Finset (Fin 3)) path3BC path3Sol := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases x
    · simp [path3Sol, path3BC]
    · simp at hx
    · norm_num [path3Sol, path3BC]
  · have hx1 : x = 1 := by
      fin_cases x
      · simp at hx
      · rfl
      · simp at hx
    subst hx1
    rw [formalLaplacian_eq_sum, Fin.sum_univ_three]
    norm_num [path3Weight, path3Sol]

private lemma reachable_zero_path3 (x : Fin 3) :
    (supportGraph path3Weight isGraphWeight_path3Weight).Reachable x 0 := by
  have h10 : (supportGraph path3Weight isGraphWeight_path3Weight).Adj 1 0 := by
    rw [supportGraph_adj]; norm_num [path3Weight]
  have h21 : (supportGraph path3Weight isGraphWeight_path3Weight).Adj 2 1 := by
    rw [supportGraph_adj]; norm_num [path3Weight]
  fin_cases x
  · exact .refl 0
  · exact h10.reachable
  · exact h21.reachable.trans h10.reachable

/-- Any Dirichlet solution on the $3$-vertex path with $\Gamma = \{0, 2\}$ and boundary data
$(0, 0, 2)$ equals $(0, 1, 2)$. -/
theorem eq_path3Sol_of_isDirichletSolution {u : Fin 3 → ℝ}
    (hu : IsDirichletSolution path3Weight ({0, 2} : Finset (Fin 3)) path3BC u) :
    u = path3Sol := by
  ext x
  exact hu.eq_of_exists_reachable isDirichletSolution_path3
    ⟨0, by simp, reachable_zero_path3 x⟩

/-- Existence and uniqueness witness on the $3$-vertex path $0 \sim 1 \sim 2$. -/
theorem exists_unique_dirichletSolution_path3 :
    ∃! u : Fin 3 → ℝ, IsDirichletSolution path3Weight ({0, 2} : Finset (Fin 3)) path3BC u :=
  ⟨path3Sol, isDirichletSolution_path3, fun _ hv ↦ eq_path3Sol_of_isDirichletSolution hv⟩

private lemma not_reachable_of_zero_weight {V : Type*} {hb : IsGraphWeight (0 : V → V → ℝ)}
    {x z : V} (hxz : x ≠ z) : ¬ (supportGraph (0 : V → V → ℝ) hb).Reachable x z := by
  rintro ⟨p⟩
  have heq : ∀ {a c : V}, (supportGraph (0 : V → V → ℝ) hb).Walk a c → a = c := by
    intro a c q
    induction q with
    | nil => rfl
    | @cons a b' _ hadj _ =>
      rw [supportGraph_adj] at hadj
      exact (lt_irrefl (0 : ℝ) hadj).elim
  exact hxz (heq p)

/-- Sharpness witness for componentwise uniqueness: on the edgeless $2$-vertex graph with weight
$b \equiv 0$ and boundary $\Gamma = \{0\}$, vertex $1$ is unreachable from $\Gamma$ and both
$u_1 = (0, 0)$ and $u_2 = (0, 5)$ solve the zero-data Dirichlet problem. -/
theorem exists_two_dirichletSolutions_fin2 :
    ∃ (hb : IsGraphWeight (0 : Fin 2 → Fin 2 → ℝ)) (u₁ u₂ : Fin 2 → ℝ),
      IsDirichletSolution (0 : Fin 2 → Fin 2 → ℝ) ({0} : Finset (Fin 2)) 0 u₁ ∧
      IsDirichletSolution (0 : Fin 2 → Fin 2 → ℝ) ({0} : Finset (Fin 2)) 0 u₂ ∧
      u₁ ≠ u₂ ∧
      ¬ ∃ z ∈ ({0} : Finset (Fin 2)),
        (supportGraph (0 : Fin 2 → Fin 2 → ℝ) hb).Reachable 1 z := by
  have hb : IsGraphWeight (0 : Fin 2 → Fin 2 → ℝ) :=
    ⟨fun _ _ ↦ le_rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ summable_zero⟩
  refine ⟨hb, 0, fun i ↦ if i = 1 then 5 else 0, ?_, ?_, ?_, ?_⟩
  · exact IsDirichletSolution.const 0 ({0} : Finset (Fin 2)) 0
  · refine ⟨fun x hx ↦ ?_, fun x _ ↦ ?_⟩
    · have hx0 : x = 0 := by simpa using hx
      subst hx0; norm_num
    · simp [formalLaplacian_eq_sum]
  · intro h
    have h1 := congrFun h 1
    norm_num at h1
  · rintro ⟨z, hz, hreach⟩
    have hz0 : z = 0 := by simpa using hz
    subst hz0
    exact not_reachable_of_zero_weight (by decide : (1 : Fin 2) ≠ 0) hreach

end Witnesses

end WeightedGraph
