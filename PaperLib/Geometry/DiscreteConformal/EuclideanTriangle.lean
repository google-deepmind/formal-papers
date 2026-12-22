module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Euclidean Single-Triangle Discrete Conformal Geometry

This module develops the single-triangle Euclidean discrete conformal geometry of Glickenstein,
Thomas, Zhang--Guo--Zeng--Luo--Yau--Gu, and Xu on a triangle with vertex set `Fin 3`, vertex
weights $\varepsilon : \mathrm{Fin}\, 3 \to \{0, 1\}$, edge weights $\eta : \mathrm{Fin}\, 3 \to
\mathbb{R}$ (where $\eta_k$ labels the edge opposite vertex $k$), and logarithmic conformal factors
$u : \mathrm{Fin}\, 3 \to \mathbb{R}$.

## Main declarations

- `DiscreteConformal.euclidEdgeLenSq`, `DiscreteConformal.euclidEdgeLen`: squared and unsigned
  Euclidean discrete conformal edge lengths
  $l_k^2 = \varepsilon_{k+1} e^{2 u_{k+1}} + \varepsilon_{k+2} e^{2 u_{k+2}}
  + 2 \eta_k e^{u_{k+1} + u_{k+2}}$ opposite vertex $k \in \mathrm{Fin}\, 3$.
- `DiscreteConformal.EuclidTriStructCond`: the vertex, edge, and face weight structure condition
  $\varepsilon_i \in \{0, 1\}$, $\varepsilon_{k+1}\varepsilon_{k+2} + \eta_k > 0$, and
  $\varepsilon_k \eta_k + \eta_{k+1}\eta_{k+2} \ge 0$.
- `DiscreteConformal.IsEuclidTriAdmissible`, `DiscreteConformal.isOpen_euclidTriAdmissible`:
  admissibility of $u$ (positive squared edge lengths and strict triangle inequalities),
  characterized by positivity of Heron's squared-area quantity `DiscreteConformal.euclidHeronSq`
  and shown to define an open subset of $\mathbb{R}^3$.
- `DiscreteConformal.euclidAngle`, `DiscreteConformal.euclidAngleSum_eq_pi`,
  `DiscreteConformal.euclidAngle_add_const`: inner Euclidean angles $\theta_i \in (0, \pi)$, their
  sum $\sum_i \theta_i = \pi$, and invariance under uniform conformal shifts
  $u \mapsto u + c \mathbf{1}$.
- `DiscreteConformal.euclidTriJacobian`, `DiscreteConformal.hasFDerivAt_euclidAngle`,
  `DiscreteConformal.contDiffOn_euclidAngle`, `DiscreteConformal.contDiffOn_euclidTriJacobian`:
  the symmetric $3 \times 3$ single-triangle Jacobian $M_{ij} = -\partial \theta_i / \partial u_j$,
  Fréchet differentiability, and smoothness on the admissible domain.
- `DiscreteConformal.euclidTriJacobian_posSemidef`,
  `DiscreteConformal.euclidTriJacobian_quadForm_pos_of_not_const`: under `EuclidTriStructCond` on
  admissible $u$, `euclidTriJacobian` is positive semi-definite with kernel $\mathbb{R}\mathbf{1}$.
- `DiscreteConformal.isEuclidTriAdmissible_of_thurston`,
  `DiscreteConformal.isEuclidTriAdmissible_of_circlePacking`,
  `DiscreteConformal.euclidTriJacobian_offDiag_nonpos_of_thurston`,
  `DiscreteConformal.euclidTriJacobian_offDiag_neg_of_circlePacking`,
  `DiscreteConformal.euclidTriJacobian_diag_pos_of_circlePacking`: Euclidean circle-packing
  unconditional admissibility and off-diagonal / diagonal sign properties.

## References

* Xu Xu, Chao Zheng, *Prescribing discrete Gaussian curvature on polyhedral surfaces*,
  arXiv:2110.12326 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace DiscreteConformal

open scoped ContDiff Matrix

/-! ### `Fin 3` Arithmetic and Permutation Helpers -/

private lemma fin3_add_one_add_one (k : Fin 3) : k + 1 + 1 = k + 2 := by fin_cases k <;> rfl

private lemma fin3_add_one_add_two (k : Fin 3) : k + 1 + 2 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_one (k : Fin 3) : k + 2 + 1 = k := by fin_cases k <;> rfl

private lemma fin3_add_two_add_two (k : Fin 3) : k + 2 + 2 = k + 1 := by fin_cases k <;> rfl

private lemma fin3_triple_eq (a b c : Fin 3) (h1 : b ≠ a) (h2 : c ≠ a) (h3 : b ≠ c) :
    (b = a + 1 ∧ c = a + 2) ∨ (b = a + 2 ∧ c = a + 1) := by
  revert a b c; decide

private lemma fin3_third_unique (a b c : Fin 3) (h1 : c ≠ a) (h2 : c ≠ b) (h3 : a ≠ b) :
    c = -(a + b) := by
  revert a b c; decide

private lemma perm_fin3_pair (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    (σ (k + 1) = σ k + 1 ∧ σ (k + 2) = σ k + 2) ∨
      (σ (k + 1) = σ k + 2 ∧ σ (k + 2) = σ k + 1) :=
  fin3_triple_eq (σ k) (σ (k + 1)) (σ (k + 2))
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)
    (fun h ↦ by have := σ.injective h; fin_cases k <;> cases this)

private lemma fin3_third_ne_left {i j : Fin 3} (hij : i ≠ j) : -(i + j) ≠ i := by
  revert i j hij; decide

private lemma fin3_third_ne_right {i j : Fin 3} (hij : i ≠ j) : -(i + j) ≠ j := by
  revert i j hij; decide

private lemma perm_fin3_third (σ : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    σ (-(i + j)) = -(σ i + σ j) :=
  fin3_third_unique (σ i) (σ j) (σ (-(i + j)))
    (fun h ↦ fin3_third_ne_left hij (σ.injective h))
    (fun h ↦ fin3_third_ne_right hij (σ.injective h))
    (fun h ↦ hij (σ.injective h))

/-! ### Edge Lengths, Structure Condition, and Admissibility -/

/-- The squared Euclidean discrete conformal edge length opposite vertex `k : Fin 3`,
$l_k^2 = \varepsilon_{k+1} e^{2 u_{k+1}} + \varepsilon_{k+2} e^{2 u_{k+2}}
+ 2 \eta_k e^{u_{k+1} + u_{k+2}}$. -/
noncomputable def euclidEdgeLenSq (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  ε (k + 1) * Real.exp (2 * u (k + 1)) + ε (k + 2) * Real.exp (2 * u (k + 2)) +
    2 * η k * Real.exp (u (k + 1) + u (k + 2))

lemma euclidEdgeLenSq_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    euclidEdgeLenSq ε η u k =
      ε (k + 1) * Real.exp (2 * u (k + 1)) + ε (k + 2) * Real.exp (2 * u (k + 2)) +
        2 * η k * Real.exp (u (k + 1) + u (k + 2)) := rfl

/-- The Euclidean discrete conformal edge length opposite vertex `k : Fin 3`,
$l_k = \sqrt{l_k^2}$. -/
noncomputable def euclidEdgeLen (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.sqrt (euclidEdgeLenSq ε η u k)

lemma euclidEdgeLen_def (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    euclidEdgeLen ε η u k = Real.sqrt (euclidEdgeLenSq ε η u k) := rfl

lemma euclidEdgeLen_nonneg (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    0 ≤ euclidEdgeLen ε η u k := Real.sqrt_nonneg _

@[simp]
lemma sq_euclidEdgeLen {ε η u : Fin 3 → ℝ} {k : Fin 3} (h : 0 ≤ euclidEdgeLenSq ε η u k) :
    euclidEdgeLen ε η u k ^ 2 = euclidEdgeLenSq ε η u k := Real.sq_sqrt h

lemma euclidEdgeLen_pos_iff {ε η u : Fin 3 → ℝ} {k : Fin 3} :
    0 < euclidEdgeLen ε η u k ↔ 0 < euclidEdgeLenSq ε η u k := Real.sqrt_pos

/-- Expressing `euclidEdgeLenSq` in terms of radii $r_m = e^{u_m}$. -/
lemma euclidEdgeLenSq_eq_exp (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    euclidEdgeLenSq ε η u k =
      ε (k + 1) * Real.exp (u (k + 1)) ^ 2 + ε (k + 2) * Real.exp (u (k + 2)) ^ 2 +
        2 * η k * Real.exp (u (k + 1)) * Real.exp (u (k + 2)) := by
  rw [euclidEdgeLenSq_def, two_mul, two_mul, Real.exp_add, Real.exp_add, Real.exp_add, sq, sq]
  ring

/-- Equivariance of `euclidEdgeLenSq` under any vertex permutation `σ : Equiv.Perm (Fin 3)`. -/
lemma euclidEdgeLenSq_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    euclidEdgeLenSq (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = euclidEdgeLenSq ε η u (σ k) := by
  simp only [euclidEdgeLenSq, Function.comp_apply]
  rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2, add_comm (u (σ k + 2))]; ring

/-- Equivariance of `euclidEdgeLen` under any vertex permutation `σ : Equiv.Perm (Fin 3)`. -/
lemma euclidEdgeLen_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    euclidEdgeLen (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = euclidEdgeLen ε η u (σ k) := by
  simp only [euclidEdgeLen, euclidEdgeLenSq_comp_perm]

/-- Scaling behavior of `euclidEdgeLenSq` under a uniform shift $u \mapsto u + c \mathbf{1}$. -/
lemma euclidEdgeLenSq_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    euclidEdgeLenSq ε η (fun i ↦ u i + c) k = Real.exp (2 * c) * euclidEdgeLenSq ε η u k := by
  simp only [euclidEdgeLenSq_eq_exp, Real.exp_add]
  have h2c : Real.exp (2 * c) = Real.exp c ^ 2 := by rw [two_mul, Real.exp_add, sq]
  rw [h2c]; ring

/-- Scaling behavior of `euclidEdgeLen` under a uniform shift $u \mapsto u + c \mathbf{1}$. -/
lemma euclidEdgeLen_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    euclidEdgeLen ε η (fun i ↦ u i + c) k = Real.exp c * euclidEdgeLen ε η u k := by
  rw [euclidEdgeLen_def, euclidEdgeLenSq_add_const, two_mul, Real.exp_add, ← sq,
    Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos c).le, euclidEdgeLen_def]

/-- The single-triangle discrete conformal structure condition:
$\varepsilon_i \in \{0, 1\}$, $\varepsilon_{k+1}\varepsilon_{k+2} + \eta_k > 0$ on every edge, and
$\varepsilon_k \eta_k + \eta_{k+1}\eta_{k+2} \ge 0$ at every vertex. -/
def EuclidTriStructCond (ε η : Fin 3 → ℝ) : Prop :=
  (∀ i : Fin 3, ε i = 0 ∨ ε i = 1) ∧
    (∀ k : Fin 3, 0 < ε (k + 1) * ε (k + 2) + η k) ∧
    (∀ k : Fin 3, 0 ≤ ε k * η k + η (k + 1) * η (k + 2))

@[simp]
lemma euclidTriStructCond_iff {ε η : Fin 3 → ℝ} :
    EuclidTriStructCond ε η ↔
      (∀ i : Fin 3, ε i = 0 ∨ ε i = 1) ∧
        (∀ k : Fin 3, 0 < ε (k + 1) * ε (k + 2) + η k) ∧
        (∀ k : Fin 3, 0 ≤ ε k * η k + η (k + 1) * η (k + 2)) := Iff.rfl

/-- Invariance of `EuclidTriStructCond` under vertex permutations. -/
lemma EuclidTriStructCond.comp_perm {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (σ : Equiv.Perm (Fin 3)) :
    EuclidTriStructCond (ε ∘ σ) (η ∘ σ) := by
  refine ⟨fun i ↦ h.1 (σ i), fun k ↦ ?_, fun k ↦ ?_⟩
  · simp only [Function.comp_apply]
    rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h.2.1 (σ k)
    · rw [h1, h2, mul_comm]; exact h.2.1 (σ k)
  · simp only [Function.comp_apply]
    rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]; exact h.2.2 (σ k)
    · rw [h1, h2, mul_comm (η (σ k + 2))]; exact h.2.2 (σ k)

lemma euclidTriStructCond_comp_perm_iff (ε η : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    EuclidTriStructCond (ε ∘ σ) (η ∘ σ) ↔ EuclidTriStructCond ε η :=
  ⟨fun h ↦ by simpa [Function.comp_assoc] using h.comp_perm σ.symm, fun h ↦ h.comp_perm σ⟩

/-- Under `EuclidTriStructCond`, every squared edge length is strictly positive for all `u`. -/
lemma EuclidTriStructCond.edgeLenSq_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    0 < euclidEdgeLenSq ε η u k := by
  rw [euclidEdgeLenSq_eq_exp]
  have hr1 := Real.exp_pos (u (k + 1))
  have hr2 := Real.exp_pos (u (k + 2))
  have he := h.2.1 k
  rcases h.1 (k + 1) with h1 | h1 <;> rcases h.1 (k + 2) with h2 | h2
  · rw [h1, h2] at he ⊢; nlinarith [mul_pos hr1 hr2]
  · rw [h1, h2] at he ⊢; nlinarith [mul_pos hr1 hr2, sq_nonneg (Real.exp (u (k + 2)))]
  · rw [h1, h2] at he ⊢; nlinarith [mul_pos hr1 hr2, sq_nonneg (Real.exp (u (k + 1)))]
  · rw [h1, h2] at he ⊢
    nlinarith [mul_pos hr1 hr2, sq_nonneg (Real.exp (u (k + 1)) - Real.exp (u (k + 2)))]

/-- Under `EuclidTriStructCond`, every edge length is strictly positive for all `u`. -/
lemma EuclidTriStructCond.edgeLen_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    0 < euclidEdgeLen ε η u k := Real.sqrt_pos.mpr (h.edgeLenSq_pos u k)

/-- A logarithmic conformal factor `u : Fin 3 → ℝ` is admissible for `(ε, η)` if all three squared
edge lengths are strictly positive and all three strict triangle inequalities hold. -/
def IsEuclidTriAdmissible (ε η u : Fin 3 → ℝ) : Prop :=
  (∀ k : Fin 3, 0 < euclidEdgeLenSq ε η u k) ∧
    (∀ k : Fin 3, euclidEdgeLen ε η u k <
      euclidEdgeLen ε η u (k + 1) + euclidEdgeLen ε η u (k + 2))

@[simp]
lemma isEuclidTriAdmissible_iff {ε η u : Fin 3 → ℝ} :
    IsEuclidTriAdmissible ε η u ↔
      (∀ k : Fin 3, 0 < euclidEdgeLenSq ε η u k) ∧
        (∀ k : Fin 3, euclidEdgeLen ε η u k <
          euclidEdgeLen ε η u (k + 1) + euclidEdgeLen ε η u (k + 2)) := Iff.rfl

/-- Heron's squared-area quantity $A^2 = 4 \mathrm{Area}^2 =
\frac{1}{4}(2 s_0 s_1 + 2 s_0 s_2 + 2 s_1 s_2 - s_0^2 - s_1^2 - s_2^2)$ for squared edge lengths
$s_k = l_k^2$. -/
noncomputable def euclidHeronSq (ε η u : Fin 3 → ℝ) : ℝ :=
  (2 * euclidEdgeLenSq ε η u 0 * euclidEdgeLenSq ε η u 1 +
    2 * euclidEdgeLenSq ε η u 0 * euclidEdgeLenSq ε η u 2 +
    2 * euclidEdgeLenSq ε η u 1 * euclidEdgeLenSq ε η u 2 -
    euclidEdgeLenSq ε η u 0 ^ 2 -
    euclidEdgeLenSq ε η u 1 ^ 2 -
    euclidEdgeLenSq ε η u 2 ^ 2) / 4

lemma euclidHeronSq_eq_of_index (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    euclidHeronSq ε η u =
      (2 * euclidEdgeLenSq ε η u i * euclidEdgeLenSq ε η u (i + 1) +
        2 * euclidEdgeLenSq ε η u i * euclidEdgeLenSq ε η u (i + 2) +
        2 * euclidEdgeLenSq ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2) -
        euclidEdgeLenSq ε η u i ^ 2 -
        euclidEdgeLenSq ε η u (i + 1) ^ 2 -
        euclidEdgeLenSq ε η u (i + 2) ^ 2) / 4 := by
  fin_cases i
  · unfold euclidHeronSq; rfl
  · unfold euclidHeronSq
    change _ = (2 * euclidEdgeLenSq ε η u 1 * euclidEdgeLenSq ε η u 2 +
      2 * euclidEdgeLenSq ε η u 1 * euclidEdgeLenSq ε η u 0 +
      2 * euclidEdgeLenSq ε η u 2 * euclidEdgeLenSq ε η u 0 -
      euclidEdgeLenSq ε η u 1 ^ 2 - euclidEdgeLenSq ε η u 2 ^ 2 -
      euclidEdgeLenSq ε η u 0 ^ 2) / 4; ring
  · unfold euclidHeronSq
    change _ = (2 * euclidEdgeLenSq ε η u 2 * euclidEdgeLenSq ε η u 0 +
      2 * euclidEdgeLenSq ε η u 2 * euclidEdgeLenSq ε η u 1 +
      2 * euclidEdgeLenSq ε η u 0 * euclidEdgeLenSq ε η u 1 -
      euclidEdgeLenSq ε η u 2 ^ 2 - euclidEdgeLenSq ε η u 0 ^ 2 -
      euclidEdgeLenSq ε η u 1 ^ 2) / 4; ring

lemma euclidHeronSq_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    euclidHeronSq (ε ∘ σ) (η ∘ σ) (u ∘ σ) = euclidHeronSq ε η u := by
  rw [euclidHeronSq, euclidEdgeLenSq_comp_perm, euclidEdgeLenSq_comp_perm,
    euclidEdgeLenSq_comp_perm]
  rcases perm_fin3_pair σ 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · simp only [zero_add] at h1 h2; rw [h1, h2, euclidHeronSq_eq_of_index ε η u (σ 0)]
  · simp only [zero_add] at h1 h2; rw [h1, h2, euclidHeronSq_eq_of_index ε η u (σ 0)]; ring

lemma euclidHeronSq_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) :
    euclidHeronSq ε η (fun i ↦ u i + c) = Real.exp (4 * c) * euclidHeronSq ε η u := by
  unfold euclidHeronSq
  simp only [euclidEdgeLenSq_add_const]
  have hexp : Real.exp (4 * c) = Real.exp (2 * c) ^ 2 := by
    rw [show (4 : ℝ) * c = 2 * c + 2 * c by ring, Real.exp_add, sq]
  rw [hexp]; ring

/-- Factored Heron identity when all three squared edge lengths are non-negative. -/
lemma euclidHeronSq_eq_mul {ε η u : Fin 3 → ℝ} (hs : ∀ k, 0 ≤ euclidEdgeLenSq ε η u k) :
    euclidHeronSq ε η u =
      (euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2) *
      (euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2 - euclidEdgeLen ε η u 0) *
      (euclidEdgeLen ε η u 2 + euclidEdgeLen ε η u 0 - euclidEdgeLen ε η u 1) *
      (euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 - euclidEdgeLen ε η u 2) / 4 := by
  unfold euclidHeronSq
  rw [← sq_euclidEdgeLen (hs 0), ← sq_euclidEdgeLen (hs 1), ← sq_euclidEdgeLen (hs 2)]
  ring

/-- Admissibility is equivalent to positivity of all three squared edge lengths together with
positivity of Heron's squared-area quantity `euclidHeronSq`. -/
theorem isEuclidTriAdmissible_iff_heronSq_pos {ε η u : Fin 3 → ℝ} :
    IsEuclidTriAdmissible ε η u ↔
      (∀ k : Fin 3, 0 < euclidEdgeLenSq ε η u k) ∧ 0 < euclidHeronSq ε η u := by
  constructor
  · rintro ⟨hs, htri⟩
    refine ⟨hs, ?_⟩
    rw [euclidHeronSq_eq_mul (fun k ↦ (hs k).le)]
    have h0 : 0 < euclidEdgeLen ε η u 0 := Real.sqrt_pos.mpr (hs 0)
    have ht0 : euclidEdgeLen ε η u 0 < euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2 := htri 0
    have ht1 : euclidEdgeLen ε η u 1 < euclidEdgeLen ε η u 2 + euclidEdgeLen ε η u 0 := htri 1
    have ht2 : euclidEdgeLen ε η u 2 < euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 := htri 2
    have ha : 0 < euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2 := by
      linarith
    have hb : 0 < euclidEdgeLen ε η u 1 + euclidEdgeLen ε η u 2 - euclidEdgeLen ε η u 0 := by
      linarith
    have hc : 0 < euclidEdgeLen ε η u 2 + euclidEdgeLen ε η u 0 - euclidEdgeLen ε η u 1 := by
      linarith
    have hd : 0 < euclidEdgeLen ε η u 0 + euclidEdgeLen ε η u 1 - euclidEdgeLen ε η u 2 := by
      linarith
    positivity
  · rintro ⟨hs, hA⟩
    refine ⟨hs, fun k ↦ ?_⟩
    rw [euclidHeronSq_eq_mul (fun m ↦ (hs m).le)] at hA
    set l0 := euclidEdgeLen ε η u 0
    set l1 := euclidEdgeLen ε η u 1
    set l2 := euclidEdgeLen ε η u 2
    have hl0 : 0 < l0 := Real.sqrt_pos.mpr (hs 0)
    have hl1 : 0 < l1 := Real.sqrt_pos.mpr (hs 1)
    have hl2 : 0 < l2 := Real.sqrt_pos.mpr (hs 2)
    have hsum : 0 < l0 + l1 + l2 := by linarith
    by_contra hle
    push Not at hle
    fin_cases k
    · change l1 + l2 ≤ l0 at hle
      have : (l0 + l1 + l2) * (l1 + l2 - l0) * (l2 + l0 - l1) * (l0 + l1 - l2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos hsum.le (by linarith)) (by linarith)) (by linarith)
      linarith
    · change l2 + l0 ≤ l1 at hle
      have : (l0 + l1 + l2) * (l1 + l2 - l0) * (l2 + l0 - l1) * (l0 + l1 - l2) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos
          (mul_pos hsum (by linarith)).le (by linarith)) (by linarith)
      linarith
    · change l0 + l1 ≤ l2 at hle
      have : (l0 + l1 + l2) * (l1 + l2 - l0) * (l2 + l0 - l1) * (l0 + l1 - l2) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos
          (mul_pos (mul_pos hsum (by linarith)) (by linarith)).le (by linarith)
      linarith

lemma IsEuclidTriAdmissible.edgeLenSq_pos {ε η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible ε η u) (k : Fin 3) : 0 < euclidEdgeLenSq ε η u k := hu.1 k

lemma IsEuclidTriAdmissible.edgeLen_pos {ε η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible ε η u) (k : Fin 3) : 0 < euclidEdgeLen ε η u k :=
  Real.sqrt_pos.mpr (hu.1 k)

lemma IsEuclidTriAdmissible.heronSq_pos {ε η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible ε η u) : 0 < euclidHeronSq ε η u :=
  (isEuclidTriAdmissible_iff_heronSq_pos.mp hu).2

lemma isEuclidTriAdmissible_comp_perm_iff (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    IsEuclidTriAdmissible (ε ∘ σ) (η ∘ σ) (u ∘ σ) ↔ IsEuclidTriAdmissible ε η u := by
  simp only [isEuclidTriAdmissible_iff_heronSq_pos, euclidEdgeLenSq_comp_perm,
    euclidHeronSq_comp_perm]
  exact and_congr ⟨fun h k ↦ by simpa using h (σ.symm k), fun h k ↦ h (σ k)⟩ Iff.rfl

lemma isEuclidTriAdmissible_add_const_iff (ε η u : Fin 3 → ℝ) (c : ℝ) :
    IsEuclidTriAdmissible ε η (fun i ↦ u i + c) ↔ IsEuclidTriAdmissible ε η u := by
  simp only [isEuclidTriAdmissible_iff_heronSq_pos, euclidEdgeLenSq_add_const,
    euclidHeronSq_add_const]
  exact and_congr
    (forall_congr' fun _ ↦ mul_pos_iff_of_pos_left (Real.exp_pos _))
    (mul_pos_iff_of_pos_left (Real.exp_pos _))

private lemma contDiff_euclidEdgeLenSq (ε η : Fin 3 → ℝ) (k : Fin 3) {n : ℕ∞ω} :
    ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η u k) := by
  unfold euclidEdgeLenSq
  have hp1 : ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ u (k + 1)) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 1)
  have hp2 : ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ u (k + 2)) :=
    contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 2)
  exact ((contDiff_const.mul ((contDiff_const.mul hp1).exp)).add
    (contDiff_const.mul ((contDiff_const.mul hp2).exp))).add
    (contDiff_const.mul ((hp1.add hp2).exp))

private lemma contDiff_euclidHeronSq (ε η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiff ℝ n (euclidHeronSq ε η) := by
  unfold euclidHeronSq
  have h0 := contDiff_euclidEdgeLenSq ε η 0 (n := n)
  have h1 := contDiff_euclidEdgeLenSq ε η 1 (n := n)
  have h2 := contDiff_euclidEdgeLenSq ε η 2 (n := n)
  exact (((((((contDiff_const.mul h0).mul h1).add ((contDiff_const.mul h0).mul h2)).add
    ((contDiff_const.mul h1).mul h2)).sub (h0.pow 2)).sub (h1.pow 2)).sub (h2.pow 2)).div_const 4

/-- The set of admissible conformal factors `{u | IsEuclidTriAdmissible ε η u}` is open in
`Fin 3 → ℝ`. -/
theorem isOpen_euclidTriAdmissible (ε η : Fin 3 → ℝ) :
    IsOpen {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u} := by
  have heq : {u : Fin 3 → ℝ | IsEuclidTriAdmissible ε η u} =
      (⋂ k : Fin 3, {u | 0 < euclidEdgeLenSq ε η u k}) ∩ {u | 0 < euclidHeronSq ε η u} := by
    ext u
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter,
      isEuclidTriAdmissible_iff_heronSq_pos]
  rw [heq]
  exact (isOpen_iInter_of_finite fun k ↦
    isOpen_lt continuous_const (contDiff_euclidEdgeLenSq ε η k (n := 0)).continuous).inter
    (isOpen_lt continuous_const (contDiff_euclidHeronSq ε η (n := 0)).continuous)

/-! ### Euclidean Inner Angles -/

/-- The cosine-law ratio at vertex `i : Fin 3`:
$\cos \theta_i = \frac{l_{i+1}^2 + l_{i+2}^2 - l_i^2}{2 l_{i+1} l_{i+2}}$. -/
noncomputable def euclidCosAngle (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  (euclidEdgeLenSq ε η u (i + 1) + euclidEdgeLenSq ε η u (i + 2) - euclidEdgeLenSq ε η u i) /
    (2 * euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2))

/-- The inner Euclidean angle $\theta_i \in [0, \pi]$ at vertex `i : Fin 3`, defined by the
Euclidean law of cosines. -/
noncomputable def euclidAngle (ε η u : Fin 3 → ℝ) (i : Fin 3) : ℝ :=
  Real.arccos (euclidCosAngle ε η u i)

lemma euclidAngle_def (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    euclidAngle ε η u i = Real.arccos (euclidCosAngle ε η u i) := rfl

lemma euclidAngle_eq_arccos {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    euclidAngle ε η u i =
      Real.arccos ((euclidEdgeLen ε η u (i + 1) ^ 2 + euclidEdgeLen ε η u (i + 2) ^ 2 -
        euclidEdgeLen ε η u i ^ 2) /
        (2 * euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2))) := by
  rw [euclidAngle_def, euclidCosAngle, sq_euclidEdgeLen (hu.edgeLenSq_pos _).le,
    sq_euclidEdgeLen (hu.edgeLenSq_pos _).le, sq_euclidEdgeLen (hu.edgeLenSq_pos _).le]

lemma euclidCosAngle_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    euclidCosAngle (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = euclidCosAngle ε η u (σ i) := by
  simp only [euclidCosAngle, euclidEdgeLenSq_comp_perm, euclidEdgeLen_comp_perm]
  rcases perm_fin3_pair σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

/-- Equivariance of `euclidAngle` under vertex permutations. -/
lemma euclidAngle_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i : Fin 3) :
    euclidAngle (ε ∘ σ) (η ∘ σ) (u ∘ σ) i = euclidAngle ε η u (σ i) := by
  simp only [euclidAngle, euclidCosAngle_comp_perm]

lemma euclidCosAngle_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) (i : Fin 3) :
    euclidCosAngle ε η (fun j ↦ u j + c) i = euclidCosAngle ε η u i := by
  simp only [euclidCosAngle, euclidEdgeLenSq_add_const, euclidEdgeLen_add_const]
  have hpos : Real.exp c ≠ 0 := (Real.exp_pos c).ne'
  rw [two_mul, Real.exp_add]
  field_simp

/-- Invariance of Euclidean triangle angles under uniform conformal shifts
$u \mapsto u + c\mathbf{1}$. -/
theorem euclidAngle_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) :
    euclidAngle ε η (fun i ↦ u i + c) = euclidAngle ε η u := by
  ext i; simp only [euclidAngle, euclidCosAngle_add_const]

lemma one_sub_sq_euclidCosAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) :
    1 - euclidCosAngle ε η u i ^ 2 =
      euclidHeronSq ε η u / (euclidEdgeLenSq ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2)) := by
  have hl1 : euclidEdgeLen ε η u (i + 1) ≠ 0 := (hu.edgeLen_pos _).ne'
  have hl2 : euclidEdgeLen ε η u (i + 2) ≠ 0 := (hu.edgeLen_pos _).ne'
  have hs1 : euclidEdgeLenSq ε η u (i + 1) ≠ 0 := (hu.edgeLenSq_pos _).ne'
  have hs2 : euclidEdgeLenSq ε η u (i + 2) ≠ 0 := (hu.edgeLenSq_pos _).ne'
  rw [euclidCosAngle, euclidHeronSq_eq_of_index ε η u i]
  field_simp
  rw [sq_euclidEdgeLen (hu.edgeLenSq_pos (i + 1)).le,
    sq_euclidEdgeLen (hu.edgeLenSq_pos (i + 2)).le]
  ring

lemma neg_one_lt_euclidCosAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) : -1 < euclidCosAngle ε η u i := by
  have hsub : 0 < 1 - euclidCosAngle ε η u i ^ 2 := by
    rw [one_sub_sq_euclidCosAngle hu i]
    exact div_pos hu.heronSq_pos (mul_pos (hu.edgeLenSq_pos _) (hu.edgeLenSq_pos _))
  nlinarith [sq_nonneg (euclidCosAngle ε η u i + 1)]

lemma euclidCosAngle_lt_one {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) : euclidCosAngle ε η u i < 1 := by
  have hsub : 0 < 1 - euclidCosAngle ε η u i ^ 2 := by
    rw [one_sub_sq_euclidCosAngle hu i]
    exact div_pos hu.heronSq_pos (mul_pos (hu.edgeLenSq_pos _) (hu.edgeLenSq_pos _))
  nlinarith [sq_nonneg (euclidCosAngle ε η u i - 1)]

/-- Every inner angle of an admissible Euclidean triangle is strictly positive. -/
theorem euclidAngle_pos {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    0 < euclidAngle ε η u i := Real.arccos_pos.mpr (euclidCosAngle_lt_one hu i)

/-- Every inner angle of an admissible Euclidean triangle is strictly less than $\pi$. -/
theorem euclidAngle_lt_pi {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    euclidAngle ε η u i < Real.pi := Real.arccos_lt_pi.mpr (neg_one_lt_euclidCosAngle hu i)

lemma cos_euclidAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    Real.cos (euclidAngle ε η u i) = euclidCosAngle ε η u i :=
  Real.cos_arccos (neg_one_lt_euclidCosAngle hu i).le (euclidCosAngle_lt_one hu i).le

lemma sin_euclidAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    Real.sin (euclidAngle ε η u i) =
      Real.sqrt (euclidHeronSq ε η u) /
        (euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2)) := by
  rw [euclidAngle_def, Real.sin_arccos, one_sub_sq_euclidCosAngle hu i,
    Real.sqrt_div hu.heronSq_pos.le, Real.sqrt_mul (hu.edgeLenSq_pos _).le]
  rfl

lemma cot_euclidAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    Real.cot (euclidAngle ε η u i) =
      (euclidEdgeLenSq ε η u (i + 1) + euclidEdgeLenSq ε η u (i + 2) - euclidEdgeLenSq ε η u i) /
        (2 * Real.sqrt (euclidHeronSq ε η u)) := by
  have hl1 : euclidEdgeLen ε η u (i + 1) ≠ 0 := (hu.edgeLen_pos _).ne'
  have hl2 : euclidEdgeLen ε η u (i + 2) ≠ 0 := (hu.edgeLen_pos _).ne'
  have hA : Real.sqrt (euclidHeronSq ε η u) ≠ 0 := (Real.sqrt_pos.mpr hu.heronSq_pos).ne'
  rw [Real.cot_eq_cos_div_sin, cos_euclidAngle hu i, sin_euclidAngle hu i, euclidCosAngle]
  field_simp

/-- The sum of the three inner angles of an admissible Euclidean triangle equals $\pi$. -/
theorem euclidAngleSum_eq_pi {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u) :
    ∑ i : Fin 3, euclidAngle ε η u i = Real.pi := by
  rw [Fin.sum_univ_three]
  have hθ0_pos := euclidAngle_pos hu 0; have hθ0_pi := euclidAngle_lt_pi hu 0
  have hθ1_pos := euclidAngle_pos hu 1; have hθ1_pi := euclidAngle_lt_pi hu 1
  have hθ2_pos := euclidAngle_pos hu 2; have hθ2_pi := euclidAngle_lt_pi hu 2
  have hl0 := hu.edgeLen_pos 0; have hl1 := hu.edgeLen_pos 1; have hl2 := hu.edgeLen_pos 2
  have hA := Real.sqrt_pos.mpr hu.heronSq_pos
  have hsqA : Real.sqrt (euclidHeronSq ε η u) ^ 2 = euclidHeronSq ε η u :=
    Real.sq_sqrt hu.heronSq_pos.le
  have hsq2 : euclidEdgeLen ε η u 2 ^ 2 = euclidEdgeLenSq ε η u 2 :=
    sq_euclidEdgeLen (hu.edgeLenSq_pos 2).le
  have hcos : Real.cos (euclidAngle ε η u 0 + euclidAngle ε η u 1) =
      Real.cos (Real.pi - euclidAngle ε η u 2) := by
    rw [Real.cos_add, Real.cos_pi_sub, cos_euclidAngle hu 0, cos_euclidAngle hu 1,
      cos_euclidAngle hu 2, sin_euclidAngle hu 0, sin_euclidAngle hu 1]
    simp only [euclidCosAngle]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
      show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
    field_simp; rw [hsqA, hsq2]; unfold euclidHeronSq; ring
  have hsin : 0 < Real.sin (euclidAngle ε η u 0 + euclidAngle ε η u 1) := by
    rw [Real.sin_add, sin_euclidAngle hu 0, cos_euclidAngle hu 1,
      cos_euclidAngle hu 0, sin_euclidAngle hu 1]
    simp only [euclidCosAngle]
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
      show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl]
    have hcalc : Real.sqrt (euclidHeronSq ε η u) /
          (euclidEdgeLen ε η u 1 * euclidEdgeLen ε η u 2) *
          ((euclidEdgeLenSq ε η u 2 + euclidEdgeLenSq ε η u 0 - euclidEdgeLenSq ε η u 1) /
            (2 * euclidEdgeLen ε η u 2 * euclidEdgeLen ε η u 0)) +
        (euclidEdgeLenSq ε η u 1 + euclidEdgeLenSq ε η u 2 - euclidEdgeLenSq ε η u 0) /
          (2 * euclidEdgeLen ε η u 1 * euclidEdgeLen ε η u 2) *
          (Real.sqrt (euclidHeronSq ε η u) /
            (euclidEdgeLen ε η u 2 * euclidEdgeLen ε η u 0)) =
        Real.sqrt (euclidHeronSq ε η u) /
          (euclidEdgeLen ε η u 1 * euclidEdgeLen ε η u 0) := by
      field_simp; rw [hsq2]; ring
    rw [hcalc]; positivity
  have hsum_le_pi : euclidAngle ε η u 0 + euclidAngle ε η u 1 ≤ Real.pi := by
    by_contra hgt; push Not at hgt
    have hnn := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (show euclidAngle ε η u 0 + euclidAngle ε η u 1 - Real.pi ≤ Real.pi by linarith)
    rw [Real.sin_sub_pi] at hnn; linarith
  have harc := congrArg Real.arccos hcos
  rw [Real.arccos_cos (by linarith) hsum_le_pi, Real.arccos_cos (by linarith) (by linarith)] at harc
  linarith

/-! ### Edge Weights, Jacobian Matrix, Fréchet Derivative, and Smoothness -/

/-- The algebraic numerator $N_k$ of the off-diagonal angle derivative weight associated to the edge
opposite vertex `k : Fin 3`:
$N_k = r_{k+1} r_{k+2} \big((\varepsilon_{k+1}\varepsilon_{k+2} - \eta_k^2) r_{k+1} r_{k+2}
+ (\varepsilon_{k+1}\eta_{k+1} + \eta_k \eta_{k+2}) r_{k+1} r_k
+ (\varepsilon_{k+2}\eta_{k+2} + \eta_k \eta_{k+1}) r_{k+2} r_k\big)$,
where $r_m = e^{u_m}$. -/
noncomputable def euclidEdgeWeightNum (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  Real.exp (u (k + 1)) * Real.exp (u (k + 2)) *
    ((ε (k + 1) * ε (k + 2) - η k ^ 2) * Real.exp (u (k + 1)) * Real.exp (u (k + 2)) +
      (ε (k + 1) * η (k + 1) + η k * η (k + 2)) * Real.exp (u (k + 1)) * Real.exp (u k) +
      (ε (k + 2) * η (k + 2) + η k * η (k + 1)) * Real.exp (u (k + 2)) * Real.exp (u k))

/-- The off-diagonal angle derivative weight $w_k = \frac{\partial \theta_{k+1}}{\partial u_{k+2}}
= \frac{\partial \theta_{k+2}}{\partial u_{k+1}} = \frac{N_k}{l_k^2 \sqrt{A^2}}$ associated to the
edge opposite vertex `k : Fin 3`. -/
noncomputable def euclidEdgeWeight (ε η u : Fin 3 → ℝ) (k : Fin 3) : ℝ :=
  euclidEdgeWeightNum ε η u k /
    (euclidEdgeLenSq ε η u k * Real.sqrt (euclidHeronSq ε η u))

/-- The single-triangle Euclidean Jacobian matrix $M_{ij} = -\frac{\partial \theta_i}{\partial u_j}$
with diagonal entries $w_{i+1} + w_{i+2}$ and off-diagonal entries $-w_{-(i+j)}$. -/
noncomputable def euclidTriJacobian (ε η u : Fin 3 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦
    if i = j then
      euclidEdgeWeight ε η u (i + 1) + euclidEdgeWeight ε η u (i + 2)
    else
      -euclidEdgeWeight ε η u (-(i + j))

@[simp]
lemma euclidTriJacobian_apply_diag (ε η u : Fin 3 → ℝ) (i : Fin 3) :
    euclidTriJacobian ε η u i i =
      euclidEdgeWeight ε η u (i + 1) + euclidEdgeWeight ε η u (i + 2) := by
  simp [euclidTriJacobian]

lemma euclidTriJacobian_apply_offDiag (ε η u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian ε η u i j = -euclidEdgeWeight ε η u (-(i + j)) := by
  simp [euclidTriJacobian, hij]

/-- Symmetry of the single-triangle Euclidean Jacobian matrix. -/
theorem euclidTriJacobian_isSymm (ε η u : Fin 3 → ℝ) :
    (euclidTriJacobian ε η u).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, euclidTriJacobian, Matrix.of_apply]
  by_cases hij : i = j
  · subst hij; simp
  · have hji : j ≠ i := Ne.symm hij; simp [hij, hji, add_comm]

/-- The constant vector `1` lies in the kernel of `euclidTriJacobian`. -/
theorem euclidTriJacobian_mulVec_one (ε η u : Fin 3 → ℝ) :
    euclidTriJacobian ε η u *ᵥ (fun _ ↦ 1) = 0 := by
  ext i
  simp only [Matrix.mulVec, dotProduct, mul_one, Pi.zero_apply, Fin.sum_univ_three]
  fin_cases i
  · change (euclidEdgeWeight ε η u 1 + euclidEdgeWeight ε η u 2) +
      (-euclidEdgeWeight ε η u 2) + (-euclidEdgeWeight ε η u 1) = 0; ring
  · change (-euclidEdgeWeight ε η u 2) +
      (euclidEdgeWeight ε η u 2 + euclidEdgeWeight ε η u 0) +
      (-euclidEdgeWeight ε η u 0) = 0; ring
  · change (-euclidEdgeWeight ε η u 1) + (-euclidEdgeWeight ε η u 0) +
      (euclidEdgeWeight ε η u 0 + euclidEdgeWeight ε η u 1) = 0; ring

lemma euclidEdgeWeightNum_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    euclidEdgeWeightNum (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = euclidEdgeWeightNum ε η u (σ k) := by
  simp only [euclidEdgeWeightNum, Function.comp_apply]
  rcases perm_fin3_pair σ k with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · rw [h1, h2]
  · rw [h1, h2]; ring

lemma euclidEdgeWeight_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (k : Fin 3) :
    euclidEdgeWeight (ε ∘ σ) (η ∘ σ) (u ∘ σ) k = euclidEdgeWeight ε η u (σ k) := by
  simp only [euclidEdgeWeight, euclidEdgeWeightNum_comp_perm, euclidEdgeLenSq_comp_perm,
    euclidHeronSq_comp_perm]

/-- Equivariance of `euclidTriJacobian` under vertex permutations. -/
theorem euclidTriJacobian_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) (i j : Fin 3) :
    euclidTriJacobian (ε ∘ σ) (η ∘ σ) (u ∘ σ) i j = euclidTriJacobian ε η u (σ i) (σ j) := by
  by_cases hij : i = j
  · subst hij
    simp only [euclidTriJacobian_apply_diag, euclidEdgeWeight_comp_perm]
    rcases perm_fin3_pair σ i with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · rw [h1, h2]
    · rw [h1, h2, add_comm]
  · have hσ : σ i ≠ σ j := fun h ↦ hij (σ.injective h)
    rw [euclidTriJacobian_apply_offDiag _ _ _ hij, euclidTriJacobian_apply_offDiag _ _ _ hσ,
      euclidEdgeWeight_comp_perm, perm_fin3_third σ hij]

lemma euclidEdgeWeight_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) (k : Fin 3) :
    euclidEdgeWeight ε η (fun i ↦ u i + c) k = euclidEdgeWeight ε η u k := by
  have hnum : euclidEdgeWeightNum ε η (fun i ↦ u i + c) k =
      Real.exp (4 * c) * euclidEdgeWeightNum ε η u k := by
    simp only [euclidEdgeWeightNum, Real.exp_add]
    have h4 : Real.exp (4 * c) = Real.exp c ^ 4 := by
      rw [show (4 : ℝ) * c = c + c + c + c by ring, Real.exp_add, Real.exp_add, Real.exp_add]
      ring
    rw [h4]; ring
  have hsqrt : Real.sqrt (euclidHeronSq ε η (fun i ↦ u i + c)) =
      Real.exp (2 * c) * Real.sqrt (euclidHeronSq ε η u) := by
    rw [euclidHeronSq_add_const, show (4 : ℝ) * c = 2 * c + 2 * c by ring, Real.exp_add, ← sq,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (Real.exp_pos _).le]
  rw [euclidEdgeWeight, hnum, euclidEdgeLenSq_add_const, hsqrt, euclidEdgeWeight]
  have hpos : Real.exp (2 * c) ≠ 0 := (Real.exp_pos _).ne'
  rw [show (4 : ℝ) * c = 2 * c + 2 * c by ring, Real.exp_add]
  field_simp

/-- Invariance of `euclidTriJacobian` under uniform conformal shifts
$u \mapsto u + c \mathbf{1}$. -/
theorem euclidTriJacobian_add_const (ε η u : Fin 3 → ℝ) (c : ℝ) :
    euclidTriJacobian ε η (fun i ↦ u i + c) = euclidTriJacobian ε η u := by
  ext i j
  by_cases hij : i = j
  · subst hij; simp [euclidEdgeWeight_add_const]
  · simp [euclidTriJacobian_apply_offDiag _ _ _ hij, euclidEdgeWeight_add_const]

/-- Quadratic form expansion of `euclidTriJacobian`:
$v^T M v = w_0 (v_1 - v_2)^2 + w_1 (v_2 - v_0)^2 + w_2 (v_0 - v_1)^2$. -/
lemma euclidTriJacobian_quadForm_eq (ε η u v : Fin 3 → ℝ) :
    dotProduct v (euclidTriJacobian ε η u *ᵥ v) =
      euclidEdgeWeight ε η u 0 * (v 1 - v 2) ^ 2 +
      euclidEdgeWeight ε η u 1 * (v 2 - v 0) ^ 2 +
      euclidEdgeWeight ε η u 2 * (v 0 - v 1) ^ 2 := by
  simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_three]
  change v 0 * ((euclidEdgeWeight ε η u 1 + euclidEdgeWeight ε η u 2) * v 0 +
      (-euclidEdgeWeight ε η u 2) * v 1 + (-euclidEdgeWeight ε η u 1) * v 2) +
    v 1 * ((-euclidEdgeWeight ε η u 2) * v 0 +
      (euclidEdgeWeight ε η u 2 + euclidEdgeWeight ε η u 0) * v 1 +
      (-euclidEdgeWeight ε η u 0) * v 2) +
    v 2 * ((-euclidEdgeWeight ε η u 1) * v 0 + (-euclidEdgeWeight ε η u 0) * v 1 +
      (euclidEdgeWeight ε η u 0 + euclidEdgeWeight ε η u 1) * v 2) = _
  ring

/-- In the Euclidean vertex-scaling specialization ($\varepsilon \equiv 0$), the off-diagonal
Jacobian entry equals $-\frac{1}{2} \cot \theta_k$ for the angle $\theta_k$ opposite edge
$\{i, j\}$. -/
theorem euclidTriJacobian_vertexScaling_offDiag {η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible (fun _ ↦ 0) η u) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 0) η u i j =
      -(1 / 2 : ℝ) * Real.cot (euclidAngle (fun _ ↦ 0) η u (-(i + j))) := by
  rw [euclidTriJacobian_apply_offDiag _ _ _ hij, euclidEdgeWeight, cot_euclidAngle hu (-(i + j))]
  generalize -(i + j) = k
  have hs : euclidEdgeLenSq (fun _ ↦ 0) η u k ≠ 0 := (hu.edgeLenSq_pos k).ne'
  have hA : Real.sqrt (euclidHeronSq (fun _ ↦ 0) η u) ≠ 0 := (Real.sqrt_pos.mpr hu.heronSq_pos).ne'
  have hnum : euclidEdgeWeightNum (fun _ ↦ 0) η u k =
      euclidEdgeLenSq (fun _ ↦ 0) η u k *
        (euclidEdgeLenSq (fun _ ↦ 0) η u (k + 1) + euclidEdgeLenSq (fun _ ↦ 0) η u (k + 2) -
          euclidEdgeLenSq (fun _ ↦ 0) η u k) / 4 := by
    simp only [euclidEdgeWeightNum, euclidEdgeLenSq_eq_exp, fin3_add_one_add_one,
      fin3_add_one_add_two, fin3_add_two_add_one, fin3_add_two_add_two]
    ring
  rw [hnum]; field_simp; ring

private lemma hasFDerivAt_euclidEdgeLenSq (ε η u : Fin 3 → ℝ) (k : Fin 3) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η v k)
      ((2 * Real.exp (u (k + 1)) * (ε (k + 1) * Real.exp (u (k + 1)) + η k * Real.exp (u (k + 2))))
          • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 1) +
        (2 * Real.exp (u (k + 2)) * (ε (k + 2) * Real.exp (u (k + 2)) + η k * Real.exp (u (k + 1))))
          • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 2)) u := by
  have hp1 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v (k + 1))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 1)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 1)).hasFDerivAt
  have hp2 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ v (k + 2))
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 2)) u :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) (k + 2)).hasFDerivAt
  have h1 := ((hp1.const_mul 2).exp).const_mul (ε (k + 1))
  have h2 := ((hp2.const_mul 2).exp).const_mul (ε (k + 2))
  have h3 := ((hp1.add hp2).exp).const_mul (2 * η k)
  have h123 : HasFDerivAt (fun v : Fin 3 → ℝ ↦ euclidEdgeLenSq ε η v k) _ u :=
    (h1.add h2).add h3
  refine h123.congr_fderiv ?_
  ext h
  simp only [add_apply, smul_apply, ContinuousLinearMap.proj_apply, Pi.add_apply, smul_eq_mul]
  have h1e : Real.exp (2 * u (k + 1)) = Real.exp (u (k + 1)) * Real.exp (u (k + 1)) := by
    rw [two_mul, Real.exp_add]
  have h2e : Real.exp (2 * u (k + 2)) = Real.exp (u (k + 2)) * Real.exp (u (k + 2)) := by
    rw [two_mul, Real.exp_add]
  rw [h1e, h2e, Real.exp_add]
  ring

private lemma euclidAngle_chain_identity (ε η u h : Fin 3 → ℝ) (i : Fin 3) :
    let a := i
    let b := i + 1
    let c := i + 2
    let s := euclidEdgeLenSq ε η u
    let ds := fun k : Fin 3 ↦
      2 * Real.exp (u (k + 1)) * (ε (k + 1) * Real.exp (u (k + 1)) + η k * Real.exp (u (k + 2))) *
        h (k + 1) +
      2 * Real.exp (u (k + 2)) * (ε (k + 2) * Real.exp (u (k + 2)) + η k * Real.exp (u (k + 1))) *
        h (k + 2)
    2 * s b * s c * ds a - s c * (s b - s c + s a) * ds b - s b * (s c - s b + s a) * ds c =
      4 * (-(euclidEdgeWeightNum ε η u b * s c + euclidEdgeWeightNum ε η u c * s b) * h a +
        euclidEdgeWeightNum ε η u c * s b * h b +
        euclidEdgeWeightNum ε η u b * s c * h c) := by
  intro a b c s ds
  simp only [ds, s, euclidEdgeLenSq_eq_exp, euclidEdgeWeightNum, a, b, c,
    fin3_add_one_add_one, fin3_add_one_add_two, fin3_add_two_add_one, fin3_add_two_add_two]
  ring

/-- At every admissible `u`, the inner angle `v ↦ euclidAngle ε η v i` has Fréchet derivative
given by the negated `i`-th row of `euclidTriJacobian ε η u`. -/
theorem hasFDerivAt_euclidAngle {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) :
    HasFDerivAt (fun v : Fin 3 → ℝ ↦ euclidAngle ε η v i)
      (-(∑ j : Fin 3, euclidTriJacobian ε η u i j •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 ↦ ℝ) j)) u := by
  have hds_a := hasFDerivAt_euclidEdgeLenSq ε η u i
  have hds_b := hasFDerivAt_euclidEdgeLenSq ε η u (i + 1)
  have hds_c := hasFDerivAt_euclidEdgeLenSq ε η u (i + 2)
  have hdl_b := hds_b.sqrt (hu.edgeLenSq_pos (i + 1)).ne'
  have hdl_c := hds_c.sqrt (hu.edgeLenSq_pos (i + 2)).ne'
  have hnum := (hds_b.add hds_c).sub hds_a
  have hden := (hdl_b.const_mul 2).mul hdl_c
  have hden_ne : 2 * euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2) ≠ 0 := by
    have := hu.edgeLen_pos (i + 1); have := hu.edgeLen_pos (i + 2); positivity
  have hden_inv := (hasDerivAt_inv hden_ne).comp_hasFDerivAt u hden
  have hcos_raw := hnum.mul hden_inv
  have hcos : HasFDerivAt (fun v : Fin 3 → ℝ ↦ euclidCosAngle ε η v i) _ u :=
    hcos_raw.congr_of_eventuallyEq (Filter.Eventually.of_forall fun v ↦ by
      simp [euclidCosAngle, euclidEdgeLen, div_eq_mul_inv])
  have hm1 : euclidCosAngle ε η u i ≠ -1 := (neg_one_lt_euclidCosAngle hu i).ne'
  have hp1 : euclidCosAngle ε η u i ≠ 1 := (euclidCosAngle_lt_one hu i).ne
  have harc := (Real.hasDerivAt_arccos hm1 hp1).comp_hasFDerivAt u hcos
  refine harc.congr_fderiv ?_
  ext h
  simp only [neg_apply, sum_apply, smul_apply, add_apply, sub_apply,
    ContinuousLinearMap.proj_apply, Pi.add_apply, Pi.sub_apply, Pi.mul_apply, smul_eq_mul,
    Function.comp_apply]
  rw [one_sub_sq_euclidCosAngle hu i, Real.sqrt_div hu.heronSq_pos.le,
    Real.sqrt_mul (hu.edgeLenSq_pos (i + 1)).le]
  have hsb : euclidEdgeLenSq ε η u (i + 1) ≠ 0 := (hu.edgeLenSq_pos (i + 1)).ne'
  have hsc : euclidEdgeLenSq ε η u (i + 2) ≠ 0 := (hu.edgeLenSq_pos (i + 2)).ne'
  have hlb : euclidEdgeLen ε η u (i + 1) ≠ 0 := (hu.edgeLen_pos (i + 1)).ne'
  have hlc : euclidEdgeLen ε η u (i + 2) ≠ 0 := (hu.edgeLen_pos (i + 2)).ne'
  have hA : Real.sqrt (euclidHeronSq ε η u) ≠ 0 := (Real.sqrt_pos.mpr hu.heronSq_pos).ne'
  have hsqb : euclidEdgeLen ε η u (i + 1) ^ 2 = euclidEdgeLenSq ε η u (i + 1) :=
    sq_euclidEdgeLen (hu.edgeLenSq_pos (i + 1)).le
  have hsqc : euclidEdgeLen ε η u (i + 2) ^ 2 = euclidEdgeLenSq ε η u (i + 2) :=
    sq_euclidEdgeLen (hu.edgeLenSq_pos (i + 2)).le
  have hsum : ∑ j : Fin 3, euclidTriJacobian ε η u i j * h j =
      (euclidEdgeWeight ε η u (i + 1) + euclidEdgeWeight ε η u (i + 2)) * h i -
        euclidEdgeWeight ε η u (i + 2) * h (i + 1) -
        euclidEdgeWeight ε η u (i + 1) * h (i + 2) := by
    rw [Fin.sum_univ_three]
    fin_cases i
    · change (euclidEdgeWeight ε η u 1 + euclidEdgeWeight ε η u 2) * h 0 +
        (-euclidEdgeWeight ε η u 2) * h 1 + (-euclidEdgeWeight ε η u 1) * h 2 =
        (euclidEdgeWeight ε η u 1 + euclidEdgeWeight ε η u 2) * h 0 -
          euclidEdgeWeight ε η u 2 * h 1 - euclidEdgeWeight ε η u 1 * h 2; ring
    · change (-euclidEdgeWeight ε η u 2) * h 0 +
        (euclidEdgeWeight ε η u 2 + euclidEdgeWeight ε η u 0) * h 1 +
        (-euclidEdgeWeight ε η u 0) * h 2 =
        (euclidEdgeWeight ε η u 2 + euclidEdgeWeight ε η u 0) * h 1 -
          euclidEdgeWeight ε η u 0 * h 2 - euclidEdgeWeight ε η u 2 * h 0; ring
    · change (-euclidEdgeWeight ε η u 1) * h 0 + (-euclidEdgeWeight ε η u 0) * h 1 +
        (euclidEdgeWeight ε η u 0 + euclidEdgeWeight ε η u 1) * h 2 =
        (euclidEdgeWeight ε η u 0 + euclidEdgeWeight ε η u 1) * h 2 -
          euclidEdgeWeight ε η u 1 * h 0 - euclidEdgeWeight ε η u 0 * h 1; ring
  rw [hsum]
  simp only [euclidEdgeWeight, euclidEdgeLen_def] at *
  have hid := euclidAngle_chain_identity ε η u h i
  change 2 * euclidEdgeLenSq ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2) * _ -
      euclidEdgeLenSq ε η u (i + 2) *
        (euclidEdgeLenSq ε η u (i + 1) - euclidEdgeLenSq ε η u (i + 2) +
          euclidEdgeLenSq ε η u i) * _ -
      euclidEdgeLenSq ε η u (i + 1) *
        (euclidEdgeLenSq ε η u (i + 2) - euclidEdgeLenSq ε η u (i + 1) +
          euclidEdgeLenSq ε η u i) * _ =
      4 * (-(euclidEdgeWeightNum ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2) +
        euclidEdgeWeightNum ε η u (i + 2) * euclidEdgeLenSq ε η u (i + 1)) * h i +
        euclidEdgeWeightNum ε η u (i + 2) * euclidEdgeLenSq ε η u (i + 1) * h (i + 1) +
        euclidEdgeWeightNum ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2) * h (i + 2)) at hid
  field_simp
  rw [hsqb, hsqc]
  linear_combination (1 / 2) * euclidEdgeLenSq ε η u (i + 1) * euclidEdgeLenSq ε η u (i + 2) * hid

/-- Evaluating the Fréchet derivative of `euclidAngle` gives the negated inner product with the
corresponding row of `euclidTriJacobian`. -/
lemma fderiv_euclidAngle_apply {ε η u : Fin 3 → ℝ} (hu : IsEuclidTriAdmissible ε η u)
    (i : Fin 3) (h : Fin 3 → ℝ) :
    fderiv ℝ (fun v : Fin 3 → ℝ ↦ euclidAngle ε η v i) u h =
      -dotProduct (euclidTriJacobian ε η u i) h := by
  rw [(hasFDerivAt_euclidAngle hu i).fderiv]; simp [dotProduct]

private lemma contDiff_euclidEdgeWeightNum (ε η : Fin 3 → ℝ) (k : Fin 3) {n : ℕ∞ω} :
    ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ euclidEdgeWeightNum ε η u k) := by
  unfold euclidEdgeWeightNum
  have hr0 : ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ Real.exp (u k)) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).exp
  have hr1 : ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ Real.exp (u (k + 1))) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 1)).exp
  have hr2 : ContDiff ℝ n (fun u : Fin 3 → ℝ ↦ Real.exp (u (k + 2))) :=
    (contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) (k + 2)).exp
  exact (hr1.mul hr2).mul
    ((((contDiff_const.mul hr1).mul hr2).add ((contDiff_const.mul hr1).mul hr0)).add
      ((contDiff_const.mul hr2).mul hr0))

/-- The angle map `u ↦ euclidAngle ε η u` is `ContDiffOn ℝ n` (in particular $C^1$ and $C^\infty$)
on the admissible domain `{u | IsEuclidTriAdmissible ε η u}`. -/
theorem contDiffOn_euclidAngle (ε η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (euclidAngle ε η) {u | IsEuclidTriAdmissible ε η u} := by
  refine contDiffOn_pi.mpr fun i u hu ↦ ?_
  have hsb := (contDiff_euclidEdgeLenSq ε η (i + 1) (n := n)).contDiffAt (x := u)
  have hsc := (contDiff_euclidEdgeLenSq ε η (i + 2) (n := n)).contDiffAt (x := u)
  have hsa := (contDiff_euclidEdgeLenSq ε η i (n := n)).contDiffAt (x := u)
  have hlb : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ euclidEdgeLen ε η v (i + 1)) u :=
    hsb.sqrt (hu.edgeLenSq_pos (i + 1)).ne'
  have hlc : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ euclidEdgeLen ε η v (i + 2)) u :=
    hsc.sqrt (hu.edgeLenSq_pos (i + 2)).ne'
  have hcos : ContDiffAt ℝ n (fun v : Fin 3 → ℝ ↦ euclidCosAngle ε η v i) u := by
    have hden_ne : 2 * euclidEdgeLen ε η u (i + 1) * euclidEdgeLen ε η u (i + 2) ≠ 0 := by
      have := hu.edgeLen_pos (i + 1); have := hu.edgeLen_pos (i + 2); positivity
    exact ((hsb.add hsc).sub hsa).div ((contDiffAt_const.mul hlb).mul hlc) hden_ne
  exact ((Real.contDiffAt_arccos (neg_one_lt_euclidCosAngle hu i).ne'
    (euclidCosAngle_lt_one hu i).ne).comp u hcos).contDiffWithinAt

/-- Each edge weight `u ↦ euclidEdgeWeight ε η u k` is `ContDiffOn ℝ n` on the admissible domain. -/
lemma contDiffOn_euclidEdgeWeight (ε η : Fin 3 → ℝ) (k : Fin 3) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u ↦ euclidEdgeWeight ε η u k) {u | IsEuclidTriAdmissible ε η u} := by
  intro u hu
  have hnum := (contDiff_euclidEdgeWeightNum ε η k (n := n)).contDiffAt (x := u)
  have hs := (contDiff_euclidEdgeLenSq ε η k (n := n)).contDiffAt (x := u)
  have hsqrt := ((contDiff_euclidHeronSq ε η (n := n)).contDiffAt (x := u)).sqrt hu.heronSq_pos.ne'
  have hden_ne : euclidEdgeLenSq ε η u k * Real.sqrt (euclidHeronSq ε η u) ≠ 0 :=
    mul_ne_zero (hu.edgeLenSq_pos k).ne' (Real.sqrt_pos.mpr hu.heronSq_pos).ne'
  exact (hnum.div (hs.mul hsqrt) hden_ne).contDiffWithinAt

/-- Every entry `u ↦ euclidTriJacobian ε η u i j` is `ContDiffOn ℝ n` on the admissible domain. -/
theorem contDiffOn_euclidTriJacobian_entry (ε η : Fin 3 → ℝ) (i j : Fin 3) {n : ℕ∞ω} :
    ContDiffOn ℝ n (fun u ↦ euclidTriJacobian ε η u i j) {u | IsEuclidTriAdmissible ε η u} := by
  by_cases hij : i = j
  · subst hij
    simpa [euclidTriJacobian_apply_diag] using
      (contDiffOn_euclidEdgeWeight ε η (i + 1)).add (contDiffOn_euclidEdgeWeight ε η (i + 2))
  · simpa [euclidTriJacobian_apply_offDiag _ _ _ hij] using
      (contDiffOn_euclidEdgeWeight ε η (-(i + j))).neg

open scoped Matrix.Norms.Elementwise in
/-- The Jacobian matrix map `u ↦ euclidTriJacobian ε η u` is `ContDiffOn ℝ n` (in particular
$C^1$ and $C^\infty$) on the admissible domain `{u | IsEuclidTriAdmissible ε η u}`. -/
theorem contDiffOn_euclidTriJacobian (ε η : Fin 3 → ℝ) {n : ℕ∞ω} :
    ContDiffOn ℝ n (euclidTriJacobian ε η) {u | IsEuclidTriAdmissible ε η u} :=
  contDiffOn_pi.mpr fun i ↦ contDiffOn_pi.mpr fun j ↦ contDiffOn_euclidTriJacobian_entry ε η i j

/-! ### Positive Semi-Definiteness and Kernel Characterization -/

private noncomputable def euclidLengthJacBracket (ε η u : Fin 3 → ℝ) : ℝ :=
  let r := fun k : Fin 3 ↦ Real.exp (u k)
  (ε 0 * r 0 + η 2 * r 1) * (ε 1 * r 1 + η 0 * r 2) * (ε 2 * r 2 + η 1 * r 0) +
    (ε 0 * r 0 + η 1 * r 2) * (ε 2 * r 2 + η 0 * r 1) * (ε 1 * r 1 + η 2 * r 0)

private lemma euclidLengthJacBracket_comp_perm (ε η u : Fin 3 → ℝ) (σ : Equiv.Perm (Fin 3)) :
    euclidLengthJacBracket (ε ∘ σ) (η ∘ σ) (u ∘ σ) = euclidLengthJacBracket ε η u := by
  have hfin3 : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := fun x ↦ by fin_cases x <;> simp
  simp only [euclidLengthJacBracket, Function.comp_apply]
  rcases perm_fin3_pair σ 0 with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
  · simp only [zero_add] at h1 h2
    rw [h1, h2]
    rcases hfin3 (σ 0) with ha | ha | ha <;>
      (rw [ha]; simp only [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
        show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
        show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl])
    all_goals ring

private lemma euclidLengthJacBracket_eq_exp1 (ε η u : Fin 3 → ℝ) :
    let r := fun k : Fin 3 ↦ Real.exp (u k)
    euclidLengthJacBracket ε η u =
      2 * (ε 0 * ε 1 * ε 2 + η 0 * η 1 * η 2) * r 0 * r 1 * r 2 +
        (ε 0 * η 0 + η 1 * η 2) * r 0 * (ε 1 * r 1 ^ 2 + ε 2 * r 2 ^ 2) +
        (ε 1 * η 1 + η 2 * η 0) * r 1 * (ε 0 * r 0 ^ 2 + ε 2 * r 2 ^ 2) +
        (ε 2 * η 2 + η 0 * η 1) * r 2 * (ε 0 * r 0 ^ 2 + ε 1 * r 1 ^ 2) := by
  simp only [euclidLengthJacBracket]; ring

private lemma euclidLengthJacBracket_eq_exp2 (ε η u : Fin 3 → ℝ) :
    let r := fun k : Fin 3 ↦ Real.exp (u k)
    euclidLengthJacBracket ε η u =
      (ε 2 * η 2 + η 0 * η 1) * r 2 * euclidEdgeLenSq ε η u 2 +
        2 * ε 2 * (ε 0 * ε 1 - η 2 ^ 2) * r 0 * r 1 * r 2 +
        (ε 0 * η 0 + η 1 * η 2) * r 0 * (ε 1 * r 1 ^ 2 + ε 2 * r 2 ^ 2) +
        (ε 1 * η 1 + η 2 * η 0) * r 1 * (ε 0 * r 0 ^ 2 + ε 2 * r 2 ^ 2) := by
  simp only [euclidLengthJacBracket, euclidEdgeLenSq_eq_exp]
  rw [show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]; ring

private lemma euclidLengthJacBracket_pos_of_two_one {ε η : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (h0 : ε 0 = 1) (h1 : ε 1 = 1) (h2 : ε 2 = 0) (u : Fin 3 → ℝ) :
    0 < euclidLengthJacBracket ε η u := by
  rw [euclidLengthJacBracket_eq_exp2]
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  have hs2 := h.edgeLenSq_pos u 2
  have hf0 : 0 ≤ ε 0 * η 0 + η 1 * η 2 := h.2.2 0
  have hf1 : 0 ≤ ε 1 * η 1 + η 2 * η 0 := h.2.2 1
  have hη0 : 0 < η 0 := by
    have := h.2.1 0; change 0 < ε 1 * ε 2 + η 0 at this; rw [h1, h2] at this; linarith
  have hη1 : 0 < η 1 := by
    have := h.2.1 1; change 0 < ε 2 * ε 0 + η 1 at this; rw [h0, h2] at this; linarith
  rw [h0] at hf0; rw [h1] at hf1; rw [h0, h1, h2]
  simp only [zero_mul, mul_zero, zero_add, add_zero, one_mul] at hf0 hf1 ⊢
  positivity

private lemma euclidLengthJacBracket_pos_of_all_one_neg {ε η : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (h0 : ε 0 = 1) (h1 : ε 1 = 1) (h2 : ε 2 = 1)
    (hneg : η 2 < 0) (u : Fin 3 → ℝ) :
    0 < euclidLengthJacBracket ε η u := by
  rw [euclidLengthJacBracket_eq_exp2]
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  have hs2 := h.edgeLenSq_pos u 2
  have hf0 : 0 ≤ ε 0 * η 0 + η 1 * η 2 := h.2.2 0
  have hf1 : 0 ≤ ε 1 * η 1 + η 2 * η 0 := h.2.2 1
  have hf2 : 0 ≤ ε 2 * η 2 + η 0 * η 1 := h.2.2 2
  have hsq : 0 < 1 - η 2 ^ 2 := by
    have he2 : 0 < ε 0 * ε 1 + η 2 := h.2.1 2; rw [h0, h1] at he2; nlinarith
  rw [h0] at hf0; rw [h1] at hf1; rw [h2] at hf2; rw [h0, h1, h2]
  simp only [one_mul, mul_one] at hf0 hf1 hf2 ⊢
  positivity

private lemma euclidLengthJacBracket_pos {ε η : Fin 3 → ℝ} (h : EuclidTriStructCond ε η)
    (u : Fin 3 → ℝ) :
    0 < euclidLengthJacBracket ε η u := by
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  have hf0 : 0 ≤ ε 0 * η 0 + η 1 * η 2 := h.2.2 0
  have hf1 : 0 ≤ ε 1 * η 1 + η 2 * η 0 := h.2.2 1
  have hf2 : 0 ≤ ε 2 * η 2 + η 0 * η 1 := h.2.2 2
  have he0 : 0 < ε 1 * ε 2 + η 0 := h.2.1 0
  have he1 : 0 < ε 2 * ε 0 + η 1 := h.2.1 1
  have he2 : 0 < ε 0 * ε 1 + η 2 := h.2.1 2
  have hswap02_1 : Equiv.swap (0 : Fin 3) 2 1 = 1 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hswap12_0 : Equiv.swap (1 : Fin 3) 2 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  rcases h.1 0 with h0 | h0 <;> rcases h.1 1 with h1 | h1 <;> rcases h.1 2 with h2 | h2
  · rw [euclidLengthJacBracket_eq_exp1, h0, h1, h2]
    rw [h1, h2] at he0; rw [h0, h2] at he1; rw [h0, h1] at he2
    have hη0 : 0 < η 0 := by linarith
    have hη1 : 0 < η 1 := by linarith
    have hη2 : 0 < η 2 := by linarith
    simp only [zero_mul, mul_zero, add_zero, zero_add]; positivity
  · rw [euclidLengthJacBracket_eq_exp1, h0, h1, h2]
    rw [h0] at hf0; rw [h1] at hf1; rw [h1, h2] at he0; rw [h0, h2] at he1; rw [h0, h1] at he2
    have hη0 : 0 < η 0 := by linarith
    have hη1 : 0 < η 1 := by linarith
    have hη2 : 0 < η 2 := by linarith
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul] at hf0 hf1 ⊢; positivity
  · rw [euclidLengthJacBracket_eq_exp1, h0, h1, h2]
    rw [h0] at hf0; rw [h2] at hf2; rw [h1, h2] at he0; rw [h0, h2] at he1; rw [h0, h1] at he2
    have hη0 : 0 < η 0 := by linarith
    have hη1 : 0 < η 1 := by linarith
    have hη2 : 0 < η 2 := by linarith
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul] at hf0 hf2 ⊢; positivity
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
    rw [← euclidLengthJacBracket_comp_perm ε η u σ]
    exact euclidLengthJacBracket_pos_of_two_one (h.comp_perm σ) (by simp [σ, h2])
      (by simp only [Function.comp_apply, σ, hswap02_1, h1]) (by simp [σ, h0]) (u ∘ σ)
  · rw [euclidLengthJacBracket_eq_exp1, h0, h1, h2]
    rw [h1] at hf1; rw [h2] at hf2; rw [h1, h2] at he0; rw [h0, h2] at he1; rw [h0, h1] at he2
    have hη0 : 0 < η 0 := by linarith
    have hη1 : 0 < η 1 := by linarith
    have hη2 : 0 < η 2 := by linarith
    simp only [zero_mul, mul_zero, add_zero, zero_add, one_mul] at hf1 hf2 ⊢; positivity
  · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    rw [← euclidLengthJacBracket_comp_perm ε η u σ]
    exact euclidLengthJacBracket_pos_of_two_one (h.comp_perm σ)
      (by simp only [Function.comp_apply, σ, hswap12_0, h0])
      (by simp [σ, h2]) (by simp [σ, h1]) (u ∘ σ)
  · exact euclidLengthJacBracket_pos_of_two_one h h0 h1 h2 u
  · by_cases hη2 : η 2 < 0
    · exact euclidLengthJacBracket_pos_of_all_one_neg h h0 h1 h2 hη2 u
    · by_cases hη1 : η 1 < 0
      · let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
        rw [← euclidLengthJacBracket_comp_perm ε η u σ]
        exact euclidLengthJacBracket_pos_of_all_one_neg (h.comp_perm σ)
          (by simp only [Function.comp_apply, σ, hswap12_0, h0])
          (by simp [σ, h2]) (by simp [σ, h1]) (by simp [σ, hη1]) (u ∘ σ)
      · by_cases hη0 : η 0 < 0
        · let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 2
          rw [← euclidLengthJacBracket_comp_perm ε η u σ]
          exact euclidLengthJacBracket_pos_of_all_one_neg (h.comp_perm σ) (by simp [σ, h2])
            (by simp only [Function.comp_apply, σ, hswap02_1, h1])
            (by simp [σ, h0]) (by simp [σ, hη0]) (u ∘ σ)
        · push Not at hη0 hη1 hη2
          rw [euclidLengthJacBracket_eq_exp1, h0, h1, h2]
          rw [h0] at hf0; rw [h1] at hf1; rw [h2] at hf2
          simp only [one_mul, mul_one] at hf0 hf1 hf2 ⊢; positivity

private lemma euclidHeronSq_eq_sum_weightNum (ε η u : Fin 3 → ℝ) :
    euclidHeronSq ε η u =
      euclidEdgeWeightNum ε η u 0 + euclidEdgeWeightNum ε η u 1 + euclidEdgeWeightNum ε η u 2 := by
  simp only [euclidHeronSq, euclidEdgeWeightNum, euclidEdgeLenSq_eq_exp]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  ring

private lemma euclidEdgeWeightNum_cofactor_poly
    {e0 e1 e2 : ℝ} (h0 : e0 = 0 ∨ e0 = 1) (h1 : e1 = 0 ∨ e1 = 1) (h2 : e2 = 0 ∨ e2 = 1)
    (η0 η1 η2 r0 r1 r2 : ℝ) :
    let s0 := e1 * r1 ^ 2 + e2 * r2 ^ 2 + 2 * η0 * r1 * r2
    let s1 := e2 * r2 ^ 2 + e0 * r0 ^ 2 + 2 * η1 * r2 * r0
    let s2 := e0 * r0 ^ 2 + e1 * r1 ^ 2 + 2 * η2 * r0 * r1
    let N0 := r1 * r2 * ((e1 * e2 - η0 ^ 2) * r1 * r2 +
      (e1 * η1 + η0 * η2) * r1 * r0 + (e2 * η2 + η0 * η1) * r2 * r0)
    let N1 := r2 * r0 * ((e2 * e0 - η1 ^ 2) * r2 * r0 +
      (e2 * η2 + η1 * η0) * r2 * r1 + (e0 * η0 + η1 * η2) * r0 * r1)
    let N2 := r0 * r1 * ((e0 * e1 - η2 ^ 2) * r0 * r1 +
      (e0 * η0 + η2 * η1) * r0 * r2 + (e1 * η1 + η2 * η0) * r1 * r2)
    let A2 := (2 * s0 * s1 + 2 * s0 * s2 + 2 * s1 * s2 - s0 ^ 2 - s1 ^ 2 - s2 ^ 2) / 4
    let B := (e0 * r0 + η2 * r1) * (e1 * r1 + η0 * r2) * (e2 * r2 + η1 * r0) +
      (e0 * r0 + η1 * r2) * (e2 * r2 + η0 * r1) * (e1 * r1 + η2 * r0)
    N0 * N1 * s2 + N0 * N2 * s1 + N1 * N2 * s0 = A2 * (r0 * r1 * r2 * B) := by
  rcases h0 with rfl | rfl <;> rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    · dsimp only; ring

private lemma euclidEdgeWeightNum_cofactor_eq {ε : Fin 3 → ℝ} (hε : ∀ i, ε i = 0 ∨ ε i = 1)
    (η u : Fin 3 → ℝ) :
    euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 1 * euclidEdgeLenSq ε η u 2 +
      euclidEdgeWeightNum ε η u 0 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 1 +
      euclidEdgeWeightNum ε η u 1 * euclidEdgeWeightNum ε η u 2 * euclidEdgeLenSq ε η u 0 =
    euclidHeronSq ε η u *
      (Real.exp (u 0) * Real.exp (u 1) * Real.exp (u 2) * euclidLengthJacBracket ε η u) := by
  have hp := euclidEdgeWeightNum_cofactor_poly (hε 0) (hε 1) (hε 2) (η 0) (η 1) (η 2)
    (Real.exp (u 0)) (Real.exp (u 1)) (Real.exp (u 2))
  dsimp only at hp
  simp only [euclidEdgeWeightNum, euclidHeronSq, euclidEdgeLenSq_eq_exp, euclidLengthJacBracket]
  rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl,
    show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl,
    show (2 : Fin 3) + 1 = 0 from rfl, show (2 : Fin 3) + 2 = 1 from rfl]
  exact hp

private lemma euclidEdgeWeight_cofactor_pos {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u) :
    0 < euclidEdgeWeight ε η u 0 * euclidEdgeWeight ε η u 1 +
      euclidEdgeWeight ε η u 0 * euclidEdgeWeight ε η u 2 +
      euclidEdgeWeight ε η u 1 * euclidEdgeWeight ε η u 2 := by
  have hs0 := hu.edgeLenSq_pos 0; have hs1 := hu.edgeLenSq_pos 1; have hs2 := hu.edgeLenSq_pos 2
  have hA := hu.heronSq_pos
  have hsqrt : Real.sqrt (euclidHeronSq ε η u) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsqA : Real.sqrt (euclidHeronSq ε η u) ^ 2 = euclidHeronSq ε η u := Real.sq_sqrt hA.le
  have hcof := euclidEdgeWeightNum_cofactor_eq h.1 η u
  have hB := euclidLengthJacBracket_pos h u
  have heq : euclidEdgeWeight ε η u 0 * euclidEdgeWeight ε η u 1 +
      euclidEdgeWeight ε η u 0 * euclidEdgeWeight ε η u 2 +
      euclidEdgeWeight ε η u 1 * euclidEdgeWeight ε η u 2 =
      Real.exp (u 0) * Real.exp (u 1) * Real.exp (u 2) * euclidLengthJacBracket ε η u /
        (euclidEdgeLenSq ε η u 0 * euclidEdgeLenSq ε η u 1 * euclidEdgeLenSq ε η u 2) := by
    simp only [euclidEdgeWeight]
    field_simp
    rw [hsqA]
    linear_combination hcof
  rw [heq]
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  positivity

private lemma euclidEdgeWeight_mul_edgeLenSq_sum {ε η u : Fin 3 → ℝ}
    (hu : IsEuclidTriAdmissible ε η u) :
    euclidEdgeWeight ε η u 0 * euclidEdgeLenSq ε η u 0 +
      euclidEdgeWeight ε η u 1 * euclidEdgeLenSq ε η u 1 +
      euclidEdgeWeight ε η u 2 * euclidEdgeLenSq ε η u 2 =
    Real.sqrt (euclidHeronSq ε η u) := by
  have hs0 : euclidEdgeLenSq ε η u 0 ≠ 0 := (hu.edgeLenSq_pos 0).ne'
  have hs1 : euclidEdgeLenSq ε η u 1 ≠ 0 := (hu.edgeLenSq_pos 1).ne'
  have hs2 : euclidEdgeLenSq ε η u 2 ≠ 0 := (hu.edgeLenSq_pos 2).ne'
  have hA := hu.heronSq_pos
  have hsqrt : Real.sqrt (euclidHeronSq ε η u) ≠ 0 := (Real.sqrt_pos.mpr hA).ne'
  have hsqA : Real.sqrt (euclidHeronSq ε η u) ^ 2 = euclidHeronSq ε η u := Real.sq_sqrt hA.le
  simp only [euclidEdgeWeight]
  field_simp
  rw [hsqA, euclidHeronSq_eq_sum_weightNum]

private lemma euclidEdgeWeight_add_pos_zero {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u) :
    0 < euclidEdgeWeight ε η u 1 + euclidEdgeWeight ε η u 2 := by
  set w0 := euclidEdgeWeight ε η u 0; set w1 := euclidEdgeWeight ε η u 1
  set w2 := euclidEdgeWeight ε η u 2; set s0 := euclidEdgeLenSq ε η u 0
  set s1 := euclidEdgeLenSq ε η u 1; set s2 := euclidEdgeLenSq ε η u 2
  have hs1 : 0 < s1 := hu.edgeLenSq_pos 1
  have hA : 0 < euclidHeronSq ε η u := hu.heronSq_pos
  have hsqrt : 0 < Real.sqrt (euclidHeronSq ε η u) := Real.sqrt_pos.mpr hA
  have hcof : 0 < w0 * w1 + w0 * w2 + w1 * w2 := euclidEdgeWeight_cofactor_pos h hu
  have hsum : w0 * s0 + w1 * s1 + w2 * s2 = Real.sqrt (euclidHeronSq ε η u) :=
    euclidEdgeWeight_mul_edgeLenSq_sum hu
  have hid : (w1 + w2) * s1 * (w0 * s0 + w1 * s1 + w2 * s2) =
      ((w1 + w2) * s1 - w2 * ((s1 + s0 - s2) / 2)) ^ 2 +
        (w0 * w1 + w0 * w2 + w1 * w2) * ((s1 + s0 - s2) / 2) ^ 2 +
        (w2 ^ 2 + (w0 * w1 + w0 * w2 + w1 * w2)) * euclidHeronSq ε η u := by
    unfold euclidHeronSq; ring
  rw [hsum] at hid
  have hrhs : 0 < (w1 + w2) * s1 * Real.sqrt (euclidHeronSq ε η u) := by rw [hid]; positivity
  nlinarith [mul_pos hs1 hsqrt]

/-- Under `EuclidTriStructCond` on an admissible triangle, every diagonal entry of
`euclidTriJacobian` is strictly positive. -/
theorem euclidTriJacobian_diag_pos {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u) (i : Fin 3) :
    0 < euclidTriJacobian ε η u i i := by
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 i
  have hJ := euclidTriJacobian_comp_perm ε η u σ 0 0
  rw [Equiv.swap_apply_left] at hJ
  rw [← hJ, euclidTriJacobian_apply_diag]
  exact euclidEdgeWeight_add_pos_zero (h.comp_perm σ)
    ((isEuclidTriAdmissible_comp_perm_iff ε η u σ).mpr hu)

/-- Under `EuclidTriStructCond` on an admissible triangle, the single-triangle Jacobian matrix
`euclidTriJacobian ε η u` is positive semi-definite. -/
theorem euclidTriJacobian_posSemidef {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u) :
    (euclidTriJacobian ε η u).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨euclidTriJacobian_isSymm ε η u, fun v ↦ ?_⟩
  simp only [star_trivial]
  rw [euclidTriJacobian_quadForm_eq]
  set w0 := euclidEdgeWeight ε η u 0; set w1 := euclidEdgeWeight ε η u 1
  set w2 := euclidEdgeWeight ε η u 2
  have hadd : 0 < w1 + w2 := euclidEdgeWeight_add_pos_zero h hu
  have hcof : 0 < w0 * w1 + w0 * w2 + w1 * w2 := euclidEdgeWeight_cofactor_pos h hu
  have hid : (w1 + w2) * (w0 * (v 1 - v 2) ^ 2 + w1 * (v 2 - v 0) ^ 2 + w2 * (v 0 - v 1) ^ 2) =
      ((w1 + w2) * (v 0 - v 2) - w2 * (v 1 - v 2)) ^ 2 +
        (w0 * w1 + w0 * w2 + w1 * w2) * (v 1 - v 2) ^ 2 := by ring
  have hrhs : 0 ≤ (w1 + w2) *
      (w0 * (v 1 - v 2) ^ 2 + w1 * (v 2 - v 0) ^ 2 + w2 * (v 0 - v 1) ^ 2) := by
    rw [hid]; positivity
  exact nonneg_of_mul_nonneg_right hrhs hadd

/-- Characterization of the kernel of the single-triangle Jacobian quadratic form:
$v^T M v = 0$ if and only if $v$ is constant. -/
theorem euclidTriJacobian_quadForm_eq_zero_iff {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u) (v : Fin 3 → ℝ) :
    dotProduct v (euclidTriJacobian ε η u *ᵥ v) = 0 ↔ ∀ i j : Fin 3, v i = v j := by
  rw [euclidTriJacobian_quadForm_eq]
  set w0 := euclidEdgeWeight ε η u 0; set w1 := euclidEdgeWeight ε η u 1
  set w2 := euclidEdgeWeight ε η u 2
  have hadd : 0 < w1 + w2 := euclidEdgeWeight_add_pos_zero h hu
  have hcof : 0 < w0 * w1 + w0 * w2 + w1 * w2 := euclidEdgeWeight_cofactor_pos h hu
  constructor
  · intro h0
    have hid : (w1 + w2) * (w0 * (v 1 - v 2) ^ 2 + w1 * (v 2 - v 0) ^ 2 + w2 * (v 0 - v 1) ^ 2) =
        ((w1 + w2) * (v 0 - v 2) - w2 * (v 1 - v 2)) ^ 2 +
          (w0 * w1 + w0 * w2 + w1 * w2) * (v 1 - v 2) ^ 2 := by ring
    rw [h0, mul_zero] at hid
    have hv12_sq : (v 1 - v 2) ^ 2 = 0 := by
      nlinarith [sq_nonneg ((w1 + w2) * (v 0 - v 2) - w2 * (v 1 - v 2)), sq_nonneg (v 1 - v 2)]
    have hv12 : v 1 = v 2 := sub_eq_zero.mp (sq_eq_zero_iff.mp hv12_sq)
    rw [hv12, sub_self, mul_zero, sub_zero, zero_pow two_ne_zero, mul_zero, add_zero] at hid
    have hv02 : v 0 = v 2 := by
      have hmul : (w1 + w2) * (v 0 - v 2) = 0 := sq_eq_zero_iff.mp hid.symm
      exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hadd.ne')
    intro i j; fin_cases i <;> fin_cases j <;> simp [hv02, hv12]
  · intro hconst; rw [hconst 1 2, hconst 2 0, hconst 0 1]; ring

/-- For every non-constant vector `v : Fin 3 → ℝ`, the single-triangle Jacobian quadratic form is
strictly positive under `EuclidTriStructCond` on an admissible triangle. -/
theorem euclidTriJacobian_quadForm_pos_of_not_const {ε η u : Fin 3 → ℝ}
    (h : EuclidTriStructCond ε η) (hu : IsEuclidTriAdmissible ε η u)
    {v : Fin 3 → ℝ} (hv : ∃ i j : Fin 3, v i ≠ v j) :
    0 < dotProduct v (euclidTriJacobian ε η u *ᵥ v) := by
  have hnn : 0 ≤ dotProduct v (euclidTriJacobian ε η u *ᵥ v) := by
    have := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (euclidTriJacobian_posSemidef h hu)).2 v
    simpa [star_trivial] using this
  refine lt_of_le_of_ne hnn fun heq ↦ ?_
  have hconst := (euclidTriJacobian_quadForm_eq_zero_iff h hu v).mp heq.symm
  rcases hv with ⟨i, j, hij⟩
  exact hij (hconst i j)

/-! ### Euclidean Circle-Packing Specialization -/

/-- Classical circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \ge 0$) satisfy
`EuclidTriStructCond`. -/
lemma euclidTriStructCond_of_circlePacking {η : Fin 3 → ℝ} (hη : ∀ k : Fin 3, 0 ≤ η k) :
    EuclidTriStructCond (fun _ ↦ 1) η := by
  refine ⟨fun _ ↦ Or.inr rfl, fun k ↦ ?_, fun k ↦ ?_⟩
  · have := hη k; linarith
  · have := hη k; have := hη (k + 1); have := hη (k + 2); positivity

private lemma euclidEdgeWeightNum_nonneg_of_thurston {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, -1 < η k ∧ η k ≤ 1) (h : EuclidTriStructCond (fun _ ↦ 1) η)
    (u : Fin 3 → ℝ) (k : Fin 3) :
    0 ≤ euclidEdgeWeightNum (fun _ ↦ 1) η u k := by
  unfold euclidEdgeWeightNum
  have hr0 := Real.exp_pos (u k); have hr1 := Real.exp_pos (u (k + 1))
  have hr2 := Real.exp_pos (u (k + 2))
  have hsq : 0 ≤ 1 * 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
  have hf1 : 0 ≤ 1 * η (k + 1) + η k * η (k + 2) := by
    have := h.2.2 (k + 1); rw [fin3_add_one_add_one, fin3_add_one_add_two] at this; linarith
  have hf2 : 0 ≤ 1 * η (k + 2) + η k * η (k + 1) := by
    have := h.2.2 (k + 2); rw [fin3_add_two_add_one, fin3_add_two_add_two] at this; linarith
  positivity

/-- Generalized Thurston circle-packing admissibility: for $\varepsilon \equiv 1$ and
$\eta_k \in (-1, 1]$ satisfying `EuclidTriStructCond`, every $u : \mathrm{Fin}\, 3 \to \mathbb{R}$
is admissible. -/
theorem isEuclidTriAdmissible_of_thurston {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, -1 < η k ∧ η k ≤ 1) (h : EuclidTriStructCond (fun _ ↦ 1) η)
    (u : Fin 3 → ℝ) :
    IsEuclidTriAdmissible (fun _ ↦ 1) η u := by
  rw [isEuclidTriAdmissible_iff_heronSq_pos]
  refine ⟨fun k ↦ h.edgeLenSq_pos u k, ?_⟩
  rw [euclidHeronSq_eq_sum_weightNum]
  have hN0 := euclidEdgeWeightNum_nonneg_of_thurston hη h u 0
  have hN1 := euclidEdgeWeightNum_nonneg_of_thurston hη h u 1
  have hN2 := euclidEdgeWeightNum_nonneg_of_thurston hη h u 2
  by_contra hle; push Not at hle
  have h0z : euclidEdgeWeightNum (fun _ ↦ 1) η u 0 = 0 := by linarith
  have h1z : euclidEdgeWeightNum (fun _ ↦ 1) η u 1 = 0 := by linarith
  have hsq : ∀ k, 0 ≤ 1 - η k ^ 2 := fun k ↦ by nlinarith [(hη k).1, (hη k).2]
  have hf0 : 0 ≤ η 0 + η 1 * η 2 := by simpa using h.2.2 0
  have hf1 : 0 ≤ η 1 + η 2 * η 0 := by simpa using h.2.2 1
  have hf2 : 0 ≤ η 2 + η 0 * η 1 := by simpa using h.2.2 2
  have hr0 := Real.exp_pos (u 0); have hr1 := Real.exp_pos (u 1); have hr2 := Real.exp_pos (u 2)
  have hfac0 : (1 - η 0 ^ 2) * Real.exp (u 1) * Real.exp (u 2) +
      (η 1 + η 0 * η 2) * Real.exp (u 1) * Real.exp (u 0) +
      (η 2 + η 0 * η 1) * Real.exp (u 2) * Real.exp (u 0) = 0 := by
    unfold euclidEdgeWeightNum at h0z
    have h12 : Real.exp (u (0 + 1)) * Real.exp (u (0 + 2)) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h0z).resolve_left h12
    rw [show (0 : Fin 3) + 1 = 1 from rfl, show (0 : Fin 3) + 2 = 2 from rfl] at this
    simpa using this
  have hfac1 : (1 - η 1 ^ 2) * Real.exp (u 2) * Real.exp (u 0) +
      (η 2 + η 1 * η 0) * Real.exp (u 2) * Real.exp (u 1) +
      (η 0 + η 1 * η 2) * Real.exp (u 0) * Real.exp (u 1) = 0 := by
    unfold euclidEdgeWeightNum at h1z
    have h20 : Real.exp (u (1 + 1)) * Real.exp (u (1 + 2)) ≠ 0 := by positivity
    have := (mul_eq_zero.mp h1z).resolve_left h20
    rw [show (1 : Fin 3) + 1 = 2 from rfl, show (1 : Fin 3) + 2 = 0 from rfl] at this
    simpa using this
  have hsq0 : 1 - η 0 ^ 2 = 0 := by
    have : (1 - η 0 ^ 2) * (Real.exp (u 1) * Real.exp (u 2)) ≤ 0 := by
      nlinarith [hsq 0, hf1, hf2, mul_pos hr1 hr0, mul_pos hr2 hr0]
    linarith [hsq 0, nonpos_of_mul_nonpos_left this (mul_pos hr1 hr2)]
  have hf1z : η 1 + η 0 * η 2 = 0 := by
    have : (η 1 + η 0 * η 2) * (Real.exp (u 1) * Real.exp (u 0)) ≤ 0 := by
      nlinarith [hsq 0, hf1, hf2, mul_pos hr1 hr2, mul_pos hr2 hr0]
    linarith [hf1, nonpos_of_mul_nonpos_left this (mul_pos hr1 hr0)]
  have hf2z : η 2 + η 0 * η 1 = 0 := by
    have : (η 2 + η 0 * η 1) * (Real.exp (u 2) * Real.exp (u 0)) ≤ 0 := by
      nlinarith [hsq 0, hf1, hf2, mul_pos hr1 hr2, mul_pos hr1 hr0]
    linarith [hf2, nonpos_of_mul_nonpos_left this (mul_pos hr2 hr0)]
  have hf0z : η 0 + η 1 * η 2 = 0 := by
    have : (η 0 + η 1 * η 2) * (Real.exp (u 0) * Real.exp (u 1)) ≤ 0 := by
      nlinarith [hsq 1, hf0, hf2, mul_pos hr2 hr0, mul_pos hr2 hr1]
    linarith [hf0, nonpos_of_mul_nonpos_left this (mul_pos hr0 hr1)]
  have hp0 : 0 < 1 + η 0 := by linarith [(hη 0).1]
  have hp1 : 0 < 1 + η 1 := by linarith [(hη 1).1]
  have hp2 : 0 < 1 + η 2 := by linarith [(hη 2).1]
  have hprod : 0 < (1 + η 0) * (1 + η 1) * (1 + η 2) := mul_pos (mul_pos hp0 hp1) hp2
  have hid : (1 + η 0) * (1 + η 1) * (1 + η 2) = 0 := by
    calc (1 + η 0) * (1 + η 1) * (1 + η 2)
      _ = (1 - η 0 ^ 2) + (η 1 + η 0 * η 2) + (η 2 + η 0 * η 1) +
            (1 + η 0) * (η 0 + η 1 * η 2) := by ring
      _ = 0 := by rw [hsq0, hf1z, hf2z, hf0z]; ring
  linarith

/-- Classical Euclidean circle-packing admissibility: for $\varepsilon \equiv 1$ and
$\eta_k \in [0, 1]$, every $u : \mathrm{Fin}\, 3 \to \mathbb{R}$ is admissible. -/
theorem isEuclidTriAdmissible_of_circlePacking {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, 0 ≤ η k ∧ η k ≤ 1) (u : Fin 3 → ℝ) :
    IsEuclidTriAdmissible (fun _ ↦ 1) η u :=
  isEuclidTriAdmissible_of_thurston
    (fun k ↦ ⟨by linarith [(hη k).1], (hη k).2⟩)
    (euclidTriStructCond_of_circlePacking fun k ↦ (hη k).1) u

/-- Under generalized Thurston circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \in (-1, 1]$,
and `EuclidTriStructCond`), all off-diagonal entries of `euclidTriJacobian` are non-positive
(weighted Delaunay condition). -/
theorem euclidTriJacobian_offDiag_nonpos_of_thurston {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, -1 < η k ∧ η k ≤ 1) (h : EuclidTriStructCond (fun _ ↦ 1) η)
    (u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 1) η u i j ≤ 0 := by
  rw [euclidTriJacobian_apply_offDiag _ _ _ hij, neg_nonpos, euclidEdgeWeight]
  have hu := isEuclidTriAdmissible_of_thurston hη h u
  have hnum := euclidEdgeWeightNum_nonneg_of_thurston hη h u (-(i + j))
  have hs := hu.edgeLenSq_pos (-(i + j)); have hA := Real.sqrt_pos.mpr hu.heronSq_pos
  positivity

/-- Under classical Thurston circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \in [0, 1]$),
all off-diagonal entries of `euclidTriJacobian` are non-positive. -/
lemma euclidTriJacobian_offDiag_nonpos_of_circlePacking {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, 0 ≤ η k ∧ η k ≤ 1) (u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 1) η u i j ≤ 0 :=
  euclidTriJacobian_offDiag_nonpos_of_thurston
    (fun k ↦ ⟨by linarith [(hη k).1], (hη k).2⟩)
    (euclidTriStructCond_of_circlePacking fun k ↦ (hη k).1) u hij

/-- Under strictly positive circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \in (0, 1]$),
every off-diagonal entry of `euclidTriJacobian` is strictly negative (equivalently
$\partial \theta_i / \partial u_j > 0$). -/
theorem euclidTriJacobian_offDiag_neg_of_circlePacking {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, 0 < η k ∧ η k ≤ 1) (u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 1) η u i j < 0 := by
  set k : Fin 3 := -(i + j)
  rw [euclidTriJacobian_apply_offDiag _ _ _ hij, neg_lt_zero, euclidEdgeWeight]
  have hu := isEuclidTriAdmissible_of_circlePacking (fun m ↦ ⟨(hη m).1.le, (hη m).2⟩) u
  have hs := hu.edgeLenSq_pos k; have hA := Real.sqrt_pos.mpr hu.heronSq_pos
  have hnum : 0 < euclidEdgeWeightNum (fun _ ↦ 1) η u k := by
    unfold euclidEdgeWeightNum
    have hr0 := Real.exp_pos (u k); have hr1 := Real.exp_pos (u (k + 1))
    have hr2 := Real.exp_pos (u (k + 2))
    have hsq : 0 ≤ 1 * 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
    have h1 : 0 < 1 * η (k + 1) + η k * η (k + 2) := by
      have := (hη k).1; have := (hη (k + 1)).1; have := (hη (k + 2)).1; positivity
    have h2 : 0 < 1 * η (k + 2) + η k * η (k + 1) := by
      have := (hη k).1; have := (hη (k + 1)).1; have := (hη (k + 2)).1; positivity
    positivity
  positivity

/-- Under strictly sub-tangential generalized Thurston weights ($\varepsilon \equiv 1$,
$\eta_k \in (-1, 1)$, and `EuclidTriStructCond`), every off-diagonal entry of `euclidTriJacobian`
is strictly negative. -/
theorem euclidTriJacobian_offDiag_neg_of_thurston_lt_one {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, -1 < η k ∧ η k < 1) (h : EuclidTriStructCond (fun _ ↦ 1) η)
    (u : Fin 3 → ℝ) {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 1) η u i j < 0 := by
  set k : Fin 3 := -(i + j)
  rw [euclidTriJacobian_apply_offDiag _ _ _ hij, neg_lt_zero, euclidEdgeWeight]
  have hu := isEuclidTriAdmissible_of_thurston (fun m ↦ ⟨(hη m).1, (hη m).2.le⟩) h u
  have hs := hu.edgeLenSq_pos k; have hA := Real.sqrt_pos.mpr hu.heronSq_pos
  have hnum : 0 < euclidEdgeWeightNum (fun _ ↦ 1) η u k := by
    unfold euclidEdgeWeightNum
    have hr0 := Real.exp_pos (u k); have hr1 := Real.exp_pos (u (k + 1))
    have hr2 := Real.exp_pos (u (k + 2))
    have hsq : 0 < 1 * 1 - η k ^ 2 := by nlinarith [(hη k).1, (hη k).2]
    have hf1 : 0 ≤ 1 * η (k + 1) + η k * η (k + 2) := by
      have := h.2.2 (k + 1); rw [fin3_add_one_add_one, fin3_add_one_add_two] at this; linarith
    have hf2 : 0 ≤ 1 * η (k + 2) + η k * η (k + 1) := by
      have := h.2.2 (k + 2); rw [fin3_add_two_add_one, fin3_add_two_add_two] at this; linarith
    positivity
  positivity

/-- Under classical circle-packing weights ($\varepsilon \equiv 1$, $\eta_k \in [0, 1]$), every
diagonal entry of `euclidTriJacobian` is strictly positive for all `u`. -/
theorem euclidTriJacobian_diag_pos_of_circlePacking {η : Fin 3 → ℝ}
    (hη : ∀ k : Fin 3, 0 ≤ η k ∧ η k ≤ 1) (u : Fin 3 → ℝ) (i : Fin 3) :
    0 < euclidTriJacobian (fun _ ↦ 1) η u i i :=
  euclidTriJacobian_diag_pos
    (euclidTriStructCond_of_circlePacking fun k ↦ (hη k).1)
    (isEuclidTriAdmissible_of_circlePacking hη u) i

/-! ### Concrete `[Nontrivial]` and Sharpness Witnesses -/

/-- Witness: tangential circle-packing weights ($\varepsilon \equiv 1, \eta \equiv 1$) satisfy
`EuclidTriStructCond`. -/
lemma euclidTriStructCond_equilateral :
    EuclidTriStructCond (fun _ ↦ 1) (fun _ ↦ 1) :=
  euclidTriStructCond_of_circlePacking fun _ ↦ zero_le_one

/-- Witness: the equilateral Euclidean triangle ($\varepsilon \equiv 1, \eta \equiv 1, u \equiv 0$)
is admissible. -/
lemma isEuclidTriAdmissible_equilateral :
    IsEuclidTriAdmissible (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) :=
  isEuclidTriAdmissible_of_circlePacking (fun _ ↦ ⟨zero_le_one, le_rfl⟩) _

/-- Every inner angle of the equilateral witness ($\varepsilon \equiv 1, \eta \equiv 1, u \equiv 0$)
equals $\pi / 3$. -/
lemma euclidAngle_equilateral (i : Fin 3) :
    euclidAngle (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) i = Real.pi / 3 := by
  have hsq : ∀ k : Fin 3, euclidEdgeLenSq (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) k = 4 := by
    intro k; simp [euclidEdgeLenSq]; ring
  have hl : ∀ k : Fin 3, euclidEdgeLen (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) k = 2 := by
    intro k
    rw [euclidEdgeLen_def, hsq k, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [euclidAngle_def, euclidCosAngle, hsq, hsq, hsq, hl, hl,
    show (4 + 4 - 4) / (2 * 2 * 2 : ℝ) = 1 / 2 by norm_num, ← Real.cos_pi_div_three]
  exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])

/-- The diagonal Jacobian entries of the equilateral witness are strictly positive. -/
lemma euclidTriJacobian_equilateral_diag (i : Fin 3) :
    0 < euclidTriJacobian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) i i :=
  euclidTriJacobian_diag_pos_of_circlePacking (fun _ ↦ ⟨zero_le_one, le_rfl⟩) _ i

/-- The off-diagonal Jacobian entries of the equilateral witness are strictly negative. -/
lemma euclidTriJacobian_equilateral_offDiag {i j : Fin 3} (hij : i ≠ j) :
    euclidTriJacobian (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) i j < 0 :=
  euclidTriJacobian_offDiag_neg_of_circlePacking (fun _ ↦ ⟨zero_lt_one, le_rfl⟩) _ hij

/-- Non-tautology witness: weights with $\varepsilon \equiv 1$ and $\eta \equiv -2$ fail
`EuclidTriStructCond`. -/
lemma not_euclidTriStructCond_witness :
    ¬ EuclidTriStructCond (fun _ ↦ 1) (fun _ ↦ -2) := by
  intro h; have := h.2.1 0; norm_num at this

/-- Degenerate non-admissible witness: vertex scaling ($\varepsilon \equiv 0, \eta \equiv 1$) at
$u = (0, 0, -2)$ fails admissibility by violating the triangle inequality. -/
lemma not_isEuclidTriAdmissible_degenerate :
    ¬ IsEuclidTriAdmissible (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] := by
  rw [isEuclidTriAdmissible_iff_heronSq_pos]
  rintro ⟨_, hA⟩
  have h0 : euclidEdgeLenSq (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 0 = 2 * Real.exp (-2) := by
    simp [euclidEdgeLenSq]
  have h1 : euclidEdgeLenSq (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 1 = 2 * Real.exp (-2) := by
    simp [euclidEdgeLenSq]
  have h2 : euclidEdgeLenSq (fun _ ↦ 0) (fun _ ↦ 1) ![0, 0, -2] 2 = 2 := by
    simp [euclidEdgeLenSq]
  rw [euclidHeronSq, h0, h1, h2] at hA
  have hexp : (2 : ℝ) < Real.exp 1 := by
    have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0); linarith
  have hexp2 : (4 : ℝ) < Real.exp 2 := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
  have hneg : Real.exp (-2) < 1 / 4 := by
    rw [Real.exp_neg, inv_lt_comm₀ (Real.exp_pos 2) (by norm_num)]; linarith
  nlinarith [Real.exp_pos (-2)]

/-- Sharpness witness for circle-packing admissibility: when $\varepsilon \equiv 1$ and
$\eta_0 = 10$ exceeds $1$, $u = 0$ is not admissible despite $\eta_k \ge 0$ for all $k$. -/
lemma not_isEuclidTriAdmissible_of_eta_gt_one :
    ¬ IsEuclidTriAdmissible (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ 0) := by
  rw [isEuclidTriAdmissible_iff_heronSq_pos]
  rintro ⟨_, hA⟩
  have h0 : euclidEdgeLenSq (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ 0) 0 = 22 := by
    simp [euclidEdgeLenSq]; norm_num
  have h1 : euclidEdgeLenSq (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ 0) 1 = 2 := by
    simp [euclidEdgeLenSq]; norm_num
  have h2 : euclidEdgeLenSq (fun _ ↦ 1) ![10, 0, 0] (fun _ ↦ 0) 2 = 2 := by
    simp [euclidEdgeLenSq]; norm_num
  rw [euclidHeronSq, h0, h1, h2] at hA; norm_num at hA

/-- Sharpness witness for strict off-diagonal negativity: for $\varepsilon \equiv 1$ and
$\eta = (1, 0, 0) \in [0, 1]^3$, the off-diagonal Jacobian entry $M_{12}$ vanishes. -/
lemma euclidTriJacobian_offDiag_zero_witness :
    euclidTriJacobian (fun _ ↦ 1) ![1, 0, 0] (fun _ ↦ 0) 1 2 = 0 := by
  rw [euclidTriJacobian_apply_offDiag _ _ _ (by decide : (1 : Fin 3) ≠ 2), euclidEdgeWeight]
  have hnum : euclidEdgeWeightNum (fun _ ↦ 1) ![1, 0, 0] (fun _ ↦ 0) (-(1 + 2)) = 0 := by
    rw [show -((1 : Fin 3) + 2) = 0 from rfl]; simp [euclidEdgeWeightNum]
  rw [hnum, zero_div, neg_zero]

end DiscreteConformal
