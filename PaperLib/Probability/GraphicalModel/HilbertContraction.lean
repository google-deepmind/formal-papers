module

public import PaperLib.LinearAlgebra.Matrix.PerronReducible
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Data.Matrix.BirkhoffContraction

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Logic.Equiv.Prod
import Mathlib.Topology.Constructions
import Mathlib.Topology.UniformSpace.Cauchy
import TauCeti.Analysis.SpecialFunctions.Hyperbolic
import TauCeti.Analysis.SpecialFunctions.Log.BirkhoffCrossRatio

/-!
# Hilbert's Projective Metric, Birkhoff–Bushell Contraction, and Perron–Frobenius Fixed Points

This module develops finite-domain formulas, algebraic stability laws, and simplex metricity for
Hilbert's projective pseudometric `TauCeti.hilbertProjectiveDist`, Birkhoff's algebraic contraction
coefficient `ProbabilityTheory.birkhoffCoeff` (together with its exact identification with
`Real.tanh (K.projectiveDiameter / 4)` on strictly positive matrices and extension of the
Birkhoff–Bushell contraction theorem to nonnegative row-positive kernels with zeros), off-diagonal
sum-kernel marginalization stability and both column-swapped and row-swapped multi-input
telescoping contraction bounds for graphical-model message updates, vector-valued subcritical
Perron–Frobenius global contraction to a unique strictly positive probability fixed point under
standard Lean axioms, and concrete two-state strict-contraction and sharpness witnesses.

## References

- G. Birkhoff, *Extensions of Jentzsch's theorem*, Trans. Amer. Math. Soc. 85 (1957), 219–227.
- P. J. Bushell, *Hilbert's metric and positive contraction mappings in a Banach space*, Arch.
  Rational Mech. Anal. 52 (1973), 330–338.
- J. M. Mooij and H. J. Kappen, *Sufficient conditions for convergence of the sum–product
  algorithm*, IEEE Trans. Inf. Theory 53 (2007), no. 12, 4422–4437.
* Nouman Khan, Kangle Mu, Mehrdad Moharrami, Vijay Subramanian, *Backward and Forward Inference
  in Interacting Independent-Cascade Processes: A Scalable and Convergent Message-Passing
  Approach*, arXiv:2310.19138 (2023) (source licensed under CC BY 4.0).

## Main declarations

- `ProbabilityTheory.IsPosProbDist`, `ProbabilityTheory.hilbertProjectiveDist_eq_sup_sub_inf`,
  `ProbabilityTheory.hilbertProjectiveDist_le_iff_of_pos`: interior probability simplex predicate
  and finite supremum-minus-infimum characterization of `TauCeti.hilbertProjectiveDist`.
- `ProbabilityTheory.hilbertProjectiveDist_normalize`,
  `ProbabilityTheory.hilbertProjectiveDist_rpow`,
  `ProbabilityTheory.hilbertProjectiveDist_mul_le`,
  `ProbabilityTheory.hilbertProjectiveDist_prod_le`,
  `ProbabilityTheory.hilbertProjectiveDist_pullback_le`,
  `ProbabilityTheory.abs_log_sub_le_hilbertProjectiveDist`,
  `ProbabilityTheory.hilbertProjectiveDist_eq_zero_iff_eq_of_isPosProbDist`: simplex
  normalization, power scaling, Hadamard product subadditivity, pullback monotonicity, and metric
  definiteness on strictly positive probability distributions.
- `ProbabilityTheory.birkhoffPairRatio`, `ProbabilityTheory.birkhoffCoeff`,
  `ProbabilityTheory.birkhoffCoeff_eq_sup_ne`, `ProbabilityTheory.birkhoffCoeff_lt_one_of_pos`,
  `ProbabilityTheory.birkhoffCoeff_eq_tanh_projectiveDiameter_div_four`: pairwise cross-ratio
  strength, Birkhoff contraction coefficient, off-diagonal formula, and bridge to
  `Matrix.projectiveDiameter`.
- `ProbabilityTheory.birkhoffCoeff_sum_mul_le`, `ProbabilityTheory.birkhoffCoeff_sum_mul_le_swap`,
  `ProbabilityTheory.hilbertProjectiveDist_mulVec_le_birkhoffCoeff`,
  `ProbabilityTheory.hilbertProjectiveDist_multilinear_le`,
  `ProbabilityTheory.hilbertProjectiveDist_multilinear_le_rowSwap`: off-diagonal marginalization
  stability, Birkhoff–Bushell projective contraction for row-positive kernels, and column-swapped
  and row-swapped multi-input telescoping message bounds.
- `ProbabilityTheory.IsPosProbFamily`,
  `ProbabilityTheory.continuousOn_of_hilbertProjectiveDist_matrix_le`,
  `ProbabilityTheory.tendsto_iterate_of_isPosProbFamily`,
  `ProbabilityTheory.existsUnique_isPosProbFamily_fixedPoint`,
  `ProbabilityTheory.tendsto_iterate_of_pos`: automatic simplex continuity, unique positive
  fixed point, and global geometric convergence when `Matrix.perronRoot B < 1`.
- `ProbabilityTheory.ferroKernel`, `ProbabilityTheory.birkhoffCoeff_ferroKernel`,
  `ProbabilityTheory.hilbertProjectiveDist_mulVec_ferroKernel_lt`, `ProbabilityTheory.idKernel`,
  `ProbabilityTheory.birkhoffCoeff_idKernel`,
  `ProbabilityTheory.hilbertProjectiveDist_mulVec_idKernel_eq`: two-state strict contraction and
  non-contraction sharpness witnesses.
-/

public section

open scoped BigOperators Topology

namespace ProbabilityTheory

open TauCeti Filter

/-! ### 1. Interior probability simplex and Hilbert's projective pseudometric -/

section HilbertPseudometric

variable {D : Type*} [Fintype D]

/-- A real-valued function $p : D \to \mathbb{R}$ on a finite type $D$ is a strictly positive
probability distribution if $p$ is a probability distribution and $p(a) > 0$ for all $a \in D$. -/
def IsPosProbDist (p : D → ℝ) : Prop :=
  IsProbDist p ∧ ∀ a : D, 0 < p a

/-- Unapplied definitional equation for `IsPosProbDist`. -/
theorem isPosProbDist_def (p : D → ℝ) :
    IsPosProbDist p = (IsProbDist p ∧ ∀ a : D, 0 < p a) := by rfl

/-- Characterization of `IsPosProbDist` as `IsProbDist` plus strict coordinatewise positivity. -/
@[simp, grind =]
theorem isPosProbDist_iff {p : D → ℝ} :
    IsPosProbDist p ↔ IsProbDist p ∧ ∀ a : D, 0 < p a := by rfl

/-- Every strictly positive probability distribution is a probability distribution. -/
theorem IsPosProbDist.isProbDist {p : D → ℝ} (hp : IsPosProbDist p) : IsProbDist p := hp.1

/-- Every coordinate of a strictly positive probability distribution is strictly positive. -/
theorem IsPosProbDist.pos {p : D → ℝ} (hp : IsPosProbDist p) (a : D) : 0 < p a := hp.2 a

/-- Every coordinate of a strictly positive probability distribution is nonnegative. -/
theorem IsPosProbDist.nonneg {p : D → ℝ} (hp : IsPosProbDist p) (a : D) : 0 ≤ p a := (hp.2 a).le

/-- The coordinates of a strictly positive probability distribution sum to $1$. -/
theorem IsPosProbDist.sum_eq_one {p : D → ℝ} (hp : IsPosProbDist p) : ∑ a, p a = 1 :=
  hp.1.sum_eq_one

/-- The carrier of a strictly positive probability distribution is nonempty. -/
theorem IsPosProbDist.nonempty {p : D → ℝ} (hp : IsPosProbDist p) : Nonempty D := hp.1.nonempty

end HilbertPseudometric

section HilbertProjectiveDist

variable {D : Type*}

private theorem log_cross_eq_log_div_sub {x y : D → ℝ}
    (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) (a b : D) :
    Real.log (x a * y b / (y a * x b)) = Real.log (x a / y a) - Real.log (x b / y b) := by
  rw [← div_div_div_eq, Real.log_div (div_pos (hx a) (hy a)).ne' (div_pos (hx b) (hy b)).ne']

/-- On an empty domain, `hilbertProjectiveDist` vanishes identically. -/
theorem hilbertProjectiveDist_of_isEmpty [IsEmpty D] (x y : D → ℝ) :
    hilbertProjectiveDist x y = 0 := by simp [hilbertProjectiveDist_def]

/-- Upper-bound characterization of `hilbertProjectiveDist` on strictly positive vectors over a
finite domain by pairwise log-ratio differences. -/
theorem hilbertProjectiveDist_le_iff_of_pos [Finite D] {x y : D → ℝ}
    (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) {M : ℝ} (hM : 0 ≤ M) :
    hilbertProjectiveDist x y ≤ M ↔
      ∀ a b : D, Real.log (x a / y a) - Real.log (x b / y b) ≤ M := by
  refine ⟨fun hle a b ↦ ?_, fun hpair ↦ hilbertProjectiveDist_le (fun a b ↦ ?_) hM⟩
  · rw [← log_cross_eq_log_div_sub hx hy a b]
    exact (log_le_hilbertProjectiveDist x y a b).trans hle
  · rw [log_cross_eq_log_div_sub hx hy a b]; exact hpair a b

private theorem log_div_sub_le_of_pos [Finite D] {x y : D → ℝ}
    (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) (a b : D) :
    Real.log (x a / y a) - Real.log (x b / y b) ≤ hilbertProjectiveDist x y :=
  (hilbertProjectiveDist_le_iff_of_pos hx hy (hilbertProjectiveDist_nonneg x y)).mp le_rfl a b

/-- Dividing vectors coordinatewise by nonzero constants preserves `hilbertProjectiveDist`. -/
theorem hilbertProjectiveDist_div_const {c d : ℝ} (hc : c ≠ 0) (hd : d ≠ 0) (x y : D → ℝ) :
    hilbertProjectiveDist (fun a ↦ x a / c) (fun a ↦ y a / d) = hilbertProjectiveDist x y := by
  rw [show (fun a ↦ x a / c) = c⁻¹ • x by ext a; simp [div_eq_inv_mul],
    show (fun a ↦ y a / d) = d⁻¹ • y by ext a; simp [div_eq_inv_mul],
    hilbertProjectiveDist_smul_left (inv_ne_zero hc),
    hilbertProjectiveDist_smul_right (inv_ne_zero hd)]

/-- Entrywise nonnegative real powers scale `hilbertProjectiveDist` by the exponent $\eta \ge 0$. -/
theorem hilbertProjectiveDist_rpow [Finite D] {x y : D → ℝ}
    (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) {η : ℝ} (hη : 0 ≤ η) :
    hilbertProjectiveDist (fun a ↦ (x a) ^ η) (fun a ↦ (y a) ^ η) =
      η * hilbertProjectiveDist x y := by
  have hxη : ∀ a, 0 < (x a) ^ η := fun a ↦ Real.rpow_pos_of_pos (hx a) η
  have hyη : ∀ a, 0 < (y a) ^ η := fun a ↦ Real.rpow_pos_of_pos (hy a) η
  have hlog : ∀ a : D, Real.log ((x a) ^ η / (y a) ^ η) = η * Real.log (x a / y a) := fun a ↦ by
    rw [← Real.div_rpow (hx a).le (hy a).le η, Real.log_rpow (div_pos (hx a) (hy a))]
  apply le_antisymm
  · rw [hilbertProjectiveDist_le_iff_of_pos hxη hyη
      (mul_nonneg hη (hilbertProjectiveDist_nonneg x y))]; intro a b
    rw [hlog a, hlog b, ← mul_sub]
    exact mul_le_mul_of_nonneg_left (log_div_sub_le_of_pos hx hy a b) hη
  · rcases eq_or_lt_of_le hη with rfl | hη_pos
    · simp
    · rw [← le_div_iff₀' hη_pos, hilbertProjectiveDist_le_iff_of_pos hx hy
        (div_nonneg (hilbertProjectiveDist_nonneg _ _) hη)]; intro a b
      have h := log_div_sub_le_of_pos hxη hyη a b
      rw [hlog a, hlog b, ← mul_sub] at h; exact (le_div_iff₀' hη_pos).mpr h

/-- Subadditivity of `hilbertProjectiveDist` under Hadamard (pointwise) multiplication of strictly
positive vectors. -/
theorem hilbertProjectiveDist_mul_le [Finite D] {x₁ x₂ y₁ y₂ : D → ℝ}
    (hx₁ : ∀ a, 0 < x₁ a) (hx₂ : ∀ a, 0 < x₂ a)
    (hy₁ : ∀ a, 0 < y₁ a) (hy₂ : ∀ a, 0 < y₂ a) :
    hilbertProjectiveDist (fun a ↦ x₁ a * x₂ a) (fun a ↦ y₁ a * y₂ a) ≤
      hilbertProjectiveDist x₁ y₁ + hilbertProjectiveDist x₂ y₂ := by
  rw [hilbertProjectiveDist_le_iff_of_pos (fun a ↦ mul_pos (hx₁ a) (hx₂ a))
    (fun a ↦ mul_pos (hy₁ a) (hy₂ a))
    (add_nonneg (hilbertProjectiveDist_nonneg x₁ y₁) (hilbertProjectiveDist_nonneg x₂ y₂))]
  intro a b
  have hlog : ∀ c : D, Real.log ((x₁ c * x₂ c) / (y₁ c * y₂ c)) =
      Real.log (x₁ c / y₁ c) + Real.log (x₂ c / y₂ c) := fun c ↦ by
    rw [mul_div_mul_comm,
      Real.log_mul (div_pos (hx₁ c) (hy₁ c)).ne' (div_pos (hx₂ c) (hy₂ c)).ne']
  rw [hlog a, hlog b]
  linarith [log_div_sub_le_of_pos hx₁ hy₁ a b, log_div_sub_le_of_pos hx₂ hy₂ a b]

/-- Subadditivity of `hilbertProjectiveDist` under finite pointwise products of strictly positive
vector families. -/
theorem hilbertProjectiveDist_prod_le [Finite D] {ι : Type*} (s : Finset ι) {X Y : ι → D → ℝ}
    (hX : ∀ i ∈ s, ∀ a, 0 < X i a) (hY : ∀ i ∈ s, ∀ a, 0 < Y i a) :
    hilbertProjectiveDist (fun a ↦ ∏ i ∈ s, X i a) (fun a ↦ ∏ i ∈ s, Y i a) ≤
      ∑ i ∈ s, hilbertProjectiveDist (X i) (Y i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i₀ t hi₀ ih =>
    have hX_t : ∀ i ∈ t, ∀ a, 0 < X i a := fun i hi ↦ hX i (Finset.mem_insert_of_mem hi)
    have hY_t : ∀ i ∈ t, ∀ a, 0 < Y i a := fun i hi ↦ hY i (Finset.mem_insert_of_mem hi)
    rw [show (fun a ↦ ∏ i ∈ insert i₀ t, X i a) = fun a ↦ X i₀ a * ∏ i ∈ t, X i a by
        ext a; exact Finset.prod_insert hi₀,
      show (fun a ↦ ∏ i ∈ insert i₀ t, Y i a) = fun a ↦ Y i₀ a * ∏ i ∈ t, Y i a by
        ext a; exact Finset.prod_insert hi₀, Finset.sum_insert hi₀]
    have hmul := hilbertProjectiveDist_mul_le (hX i₀ (Finset.mem_insert_self i₀ t))
      (fun a ↦ Finset.prod_pos fun i hi ↦ hX_t i hi a)
      (hY i₀ (Finset.mem_insert_self i₀ t)) (fun a ↦ Finset.prod_pos fun i hi ↦ hY_t i hi a)
    linarith [ih hX_t hY_t]

variable [Fintype D]

/-- Explicit supremum-minus-infimum formula for `hilbertProjectiveDist` on strictly positive
vectors over a nonempty finite domain. -/
theorem hilbertProjectiveDist_eq_sup_sub_inf [h : Nonempty D] {x y : D → ℝ}
    (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) :
    hilbertProjectiveDist x y =
      Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Real.log (x a / y a)) -
        Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Real.log (x b / y b)) := by
  set s := Finset.univ.sup' Finset.univ_nonempty (fun a ↦ Real.log (x a / y a))
  set i := Finset.univ.inf' Finset.univ_nonempty (fun b ↦ Real.log (x b / y b))
  obtain ⟨a₀⟩ := h
  have hsi : 0 ≤ s - i := by
    linarith [Finset.inf'_le (fun b ↦ Real.log (x b / y b)) (Finset.mem_univ a₀),
      Finset.le_sup' (fun a ↦ Real.log (x a / y a)) (Finset.mem_univ a₀)]
  refine le_antisymm ((hilbertProjectiveDist_le_iff_of_pos hx hy hsi).mpr fun a b ↦ ?_) ?_
  · linarith [Finset.le_sup' (fun c ↦ Real.log (x c / y c)) (Finset.mem_univ a),
      Finset.inf'_le (fun c ↦ Real.log (x c / y c)) (Finset.mem_univ b)]
  · have hsup : s ≤ hilbertProjectiveDist x y + i := Finset.sup'_le _ _ fun a _ ↦ by
      have hinf : Real.log (x a / y a) - hilbertProjectiveDist x y ≤ i :=
        Finset.le_inf' _ _ fun b _ ↦ by linarith [log_div_sub_le_of_pos hx hy a b]
      linarith
    linarith

/-- Simplex normalization of strictly positive vectors preserves `hilbertProjectiveDist`. -/
theorem hilbertProjectiveDist_normalize {x y : D → ℝ} (hx : ∀ a, 0 < x a) (hy : ∀ a, 0 < y a) :
    hilbertProjectiveDist (fun a ↦ x a / ∑ b, x b) (fun a ↦ y a / ∑ b, y b) =
      hilbertProjectiveDist x y := by
  by_cases hD : Nonempty D
  · exact hilbertProjectiveDist_div_const
      (Finset.sum_pos (fun b _ ↦ hx b) Finset.univ_nonempty).ne'
      (Finset.sum_pos (fun b _ ↦ hy b) Finset.univ_nonempty).ne' x y
  · have : IsEmpty D := not_nonempty_iff.mp hD
    rw [hilbertProjectiveDist_of_isEmpty, hilbertProjectiveDist_of_isEmpty]

/-- On the strictly positive probability simplex, every log-coordinate difference is bounded in
absolute value by `hilbertProjectiveDist`. -/
theorem abs_log_sub_le_hilbertProjectiveDist {p q : D → ℝ}
    (hp : IsPosProbDist p) (hq : IsPosProbDist q) (a : D) :
    |Real.log (p a) - Real.log (q a)| ≤ hilbertProjectiveDist p q := by
  have : Nonempty D := hp.nonempty
  rw [hilbertProjectiveDist_eq_sup_sub_inf hp.pos hq.pos,
    ← Real.log_div (hp.pos a).ne' (hq.pos a).ne', abs_le]
  have hex_le : ∃ b : D, p b ≤ q b := by
    by_contra! hgt
    linarith [hp.sum_eq_one, hq.sum_eq_one,
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (f := q) (g := p) fun b _ ↦ hgt b]
  have hex_ge : ∃ c : D, q c ≤ p c := by
    by_contra! hlt
    linarith [hp.sum_eq_one, hq.sum_eq_one,
      Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (f := p) (g := q) fun c _ ↦ hlt c]
  obtain ⟨b, hpbq⟩ := hex_le; obtain ⟨c, hqcp⟩ := hex_ge
  have hinf_nonpos : Finset.univ.inf' Finset.univ_nonempty (fun d ↦ Real.log (p d / q d)) ≤ 0 :=
    (Finset.inf'_le (fun d ↦ Real.log (p d / q d)) (Finset.mem_univ b)).trans
      (Real.log_nonpos (div_pos (hp.pos b) (hq.pos b)).le ((div_le_one (hq.pos b)).mpr hpbq))
  have hsup_nonneg : 0 ≤ Finset.univ.sup' Finset.univ_nonempty (fun d ↦ Real.log (p d / q d)) :=
    (Real.log_nonneg ((one_le_div (hq.pos c)).mpr hqcp)).trans
      (Finset.le_sup' (fun d ↦ Real.log (p d / q d)) (Finset.mem_univ c))
  have ha_le_sup := Finset.le_sup' (fun d ↦ Real.log (p d / q d)) (Finset.mem_univ a)
  have hinf_le_a := Finset.inf'_le (fun d ↦ Real.log (p d / q d)) (Finset.mem_univ a)
  constructor <;> linarith

/-- On strictly positive probability distributions, `hilbertProjectiveDist` vanishes if and only if
the distributions are equal. -/
theorem hilbertProjectiveDist_eq_zero_iff_eq_of_isPosProbDist {p q : D → ℝ}
    (hp : IsPosProbDist p) (hq : IsPosProbDist q) :
    hilbertProjectiveDist p q = 0 ↔ p = q := by
  refine ⟨fun h0 ↦ ?_, fun h ↦ h ▸ hilbertProjectiveDist_self p⟩
  ext a
  have habs := h0 ▸ abs_log_sub_le_hilbertProjectiveDist hp hq a
  exact Real.log_injOn_pos (hp.pos a) (hq.pos a) (sub_eq_zero.mp (abs_nonpos_iff.mp habs))

end HilbertProjectiveDist

/-- Pulling back vectors along any map $f : A \to B$ cannot increase `hilbertProjectiveDist`. -/
theorem hilbertProjectiveDist_pullback_le {A B : Type*} [Finite B] (f : A → B) (x y : B → ℝ) :
    hilbertProjectiveDist (fun a ↦ x (f a)) (fun a ↦ y (f a)) ≤ hilbertProjectiveDist x y :=
  hilbertProjectiveDist_le (fun a a' ↦ log_le_hilbertProjectiveDist x y (f a) (f a'))
    (hilbertProjectiveDist_nonneg x y)

/-! ### 2. Birkhoff contraction coefficient and Birkhoff–Bushell contraction -/

section BirkhoffContraction

/-- Pairwise cross-ratio strength of a kernel $K : A \to C \to \mathbb{R}$ at rows $a, a' \in A$
and columns $c, c' \in C$, equal to $(m_1 - m_2)/(m_1 + m_2)$ for
$m_1 = \sqrt{K(a, c) K(a', c')}$ and $m_2 = \sqrt{K(a', c) K(a, c')}$ (and $0$ if
$m_1 + m_2 = 0$). -/
noncomputable def birkhoffPairRatio {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) : ℝ := by
  classical
  exact let m₁ := Real.sqrt (K a c * K a' c'); let m₂ := Real.sqrt (K a' c * K a c')
    if m₁ + m₂ = 0 then 0 else (m₁ - m₂) / (m₁ + m₂)

/-- Definitional equation for `birkhoffPairRatio`. -/
theorem birkhoffPairRatio_def {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a a' c c' = by
      classical
      exact let m₁ := Real.sqrt (K a c * K a' c'); let m₂ := Real.sqrt (K a' c * K a c')
        if m₁ + m₂ = 0 then 0 else (m₁ - m₂) / (m₁ + m₂) := by rfl

/-- When the two row indices coincide, `birkhoffPairRatio` vanishes. -/
@[simp, grind =]
theorem birkhoffPairRatio_self_left {A C : Type*} (K : A → C → ℝ) (a : A) (c c' : C) :
    birkhoffPairRatio K a a c c' = 0 := by classical simp [birkhoffPairRatio_def]

/-- When the two column indices coincide, `birkhoffPairRatio` vanishes. -/
@[simp, grind =]
theorem birkhoffPairRatio_self_right {A C : Type*} (K : A → C → ℝ) (a a' : A) (c : C) :
    birkhoffPairRatio K a a' c c = 0 := by classical simp [birkhoffPairRatio_def, mul_comm]

/-- Swapping the two row indices negates `birkhoffPairRatio`. -/
theorem birkhoffPairRatio_swap_left {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a' a c c' = -birkhoffPairRatio K a a' c c' := by
  classical rw [birkhoffPairRatio_def, birkhoffPairRatio_def]; dsimp only
  rw [mul_comm (K a' c) (K a c'), mul_comm (K a c) (K a' c'),
    add_comm (Real.sqrt (K a c' * K a' c))]; split_ifs <;> ring

/-- Swapping the two column indices negates `birkhoffPairRatio`. -/
theorem birkhoffPairRatio_swap_right {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a a' c' c = -birkhoffPairRatio K a a' c c' := by
  classical rw [birkhoffPairRatio_def, birkhoffPairRatio_def]; dsimp only
  rw [mul_comm (K a c') (K a' c), mul_comm (K a c) (K a' c'),
    add_comm (Real.sqrt (K a' c * K a c'))]; split_ifs <;> ring

/-- Transposing a kernel preserves `birkhoffPairRatio`. -/
theorem birkhoffPairRatio_transpose {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio (fun y x ↦ K x y) c c' a a' = birkhoffPairRatio K a a' c c' := by
  classical simp only [birkhoffPairRatio_def, mul_comm (K a c') (K a' c)]

/-- Every `birkhoffPairRatio` value is at most $1$. -/
theorem birkhoffPairRatio_le_one {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a a' c c' ≤ 1 := by
  classical rw [birkhoffPairRatio_def]; dsimp only; split_ifs with h0
  · exact zero_le_one
  · have hm₁ := Real.sqrt_nonneg (K a c * K a' c'); have hm₂ := Real.sqrt_nonneg (K a' c * K a c')
    rw [div_le_one (lt_of_le_of_ne (add_nonneg hm₁ hm₂) (Ne.symm h0))]; linarith

/-- Every `birkhoffPairRatio` value has absolute value at most $1$. -/
theorem abs_birkhoffPairRatio_le_one {A C : Type*} (K : A → C → ℝ) (a a' : A) (c c' : C) :
    |birkhoffPairRatio K a a' c c'| ≤ 1 := by
  rw [abs_le]; refine ⟨?_, birkhoffPairRatio_le_one K a a' c c'⟩
  have h := birkhoffPairRatio_le_one K a' a c c'; rw [birkhoffPairRatio_swap_left] at h; linarith

private theorem one_add_tanh_div_one_sub_tanh (w : ℝ) :
    (1 + Real.tanh w) / (1 - Real.tanh w) = Real.exp (2 * w) := by
  rw [Real.one_add_tanh, Real.one_sub_tanh, div_div_div_cancel_right₀ (Real.cosh_pos w).ne',
    ← Real.exp_sub]; ring_nf

/-- For a strictly positive kernel $K$, `birkhoffPairRatio K a a' c c'` equals the hyperbolic
tangent of one quarter of the logarithmic cross ratio
$\log\bigl(K(a, c) K(a', c') / (K(a, c') K(a', c))\bigr)$. -/
theorem birkhoffPairRatio_eq_tanh_log_div_four {A C : Type*} {K : A → C → ℝ}
    (hK : ∀ a c, 0 < K a c) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a a' c c' =
      Real.tanh (Real.log (K a c * K a' c' / (K a c' * K a' c)) / 4) := by
  classical
  set m₁ := Real.sqrt (K a c * K a' c'); set m₂ := Real.sqrt (K a' c * K a c')
  have hm₁ : 0 < m₁ := Real.sqrt_pos.mpr (mul_pos (hK a c) (hK a' c'))
  have hm₂ : 0 < m₂ := Real.sqrt_pos.mpr (mul_pos (hK a' c) (hK a c'))
  have hsum : m₁ + m₂ ≠ 0 := (add_pos hm₁ hm₂).ne'
  rw [birkhoffPairRatio_def]; dsimp only; split_ifs with h0
  · exact (hsum h0).elim
  set w := Real.log (K a c * K a' c' / (K a c' * K a' c)) / 4
  have hexp_sq : (Real.exp (2 * w)) ^ 2 = (m₁ / m₂) ^ 2 := by
    have hnum_pos := mul_pos (hK a c) (hK a' c'); have hden_pos := mul_pos (hK a c') (hK a' c)
    rw [← Real.exp_natCast_mul, show (2 : ℕ) * (2 * w) =
        Real.log (K a c * K a' c' / (K a c' * K a' c))
        by simp only [w]; ring, Real.exp_log (div_pos hnum_pos hden_pos), div_pow,
      Real.sq_sqrt hnum_pos.le, Real.sq_sqrt (mul_pos (hK a' c) (hK a c')).le,
      mul_comm (K a c') (K a' c)]
  have hexp : Real.exp (2 * w) = m₁ / m₂ := by
    rw [← Real.sqrt_sq (Real.exp_pos (2 * w)).le, hexp_sq, Real.sqrt_sq (div_pos hm₁ hm₂).le]
  have h1tw : 0 < 1 - Real.tanh w := by
    rw [Real.one_sub_tanh]; exact div_pos (Real.exp_pos _) (Real.cosh_pos w)
  have heq := (one_add_tanh_div_one_sub_tanh w).trans hexp
  rw [div_eq_div_iff h1tw.ne' hm₂.ne'] at heq; rw [div_eq_iff hsum]; linarith

/-- Birkhoff's projective contraction coefficient of a finite kernel $K : A \to C \to \mathbb{R}$,
defined on nonempty domains as the maximum of `birkhoffPairRatio K a a' c c'` over
$(a, a') \in A^2$ and $(c, c') \in C^2$, and $0$ if $A$ or $C$ is empty. -/
noncomputable def birkhoffCoeff {A C : Type*} [Fintype A] [Fintype C] (K : A → C → ℝ) : ℝ := by
  classical
  exact if h : Nonempty A ∧ Nonempty C then
    (have := h.1; have := h.2; Finset.univ.sup' Finset.univ_nonempty
      (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2))
  else 0

/-- Definitional equation for `birkhoffCoeff`. -/
theorem birkhoffCoeff_def {A C : Type*} [Fintype A] [Fintype C] (K : A → C → ℝ) :
    birkhoffCoeff K = by
      classical
      exact if h : Nonempty A ∧ Nonempty C then
        (have := h.1; have := h.2; Finset.univ.sup' Finset.univ_nonempty
          (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2))
      else 0 := by rfl

/-- Explicit `Finset.sup'` formula for `birkhoffCoeff` when both $A$ and $C$ are nonempty. -/
theorem birkhoffCoeff_eq_of_nonempty {A C : Type*} [Fintype A] [Fintype C]
    [hA : Nonempty A] [hC : Nonempty C] (K : A → C → ℝ) :
    birkhoffCoeff K = Finset.univ.sup' Finset.univ_nonempty
      (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2) := by
  classical rw [birkhoffCoeff_def]; split_ifs with h
  · rfl
  · exact (h ⟨hA, hC⟩).elim

/-- Every pairwise cross-ratio strength is bounded above by `birkhoffCoeff K`. -/
theorem birkhoffPairRatio_le_birkhoffCoeff {A C : Type*} [Fintype A] [Fintype C]
    (K : A → C → ℝ) (a a' : A) (c c' : C) :
    birkhoffPairRatio K a a' c c' ≤ birkhoffCoeff K := by
  have : Nonempty A := ⟨a⟩; have : Nonempty C := ⟨c⟩; rw [birkhoffCoeff_eq_of_nonempty]
  exact Finset.le_sup' (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2)
    (Finset.mem_univ ((a, a'), (c, c')))

/-- Birkhoff's contraction coefficient is nonnegative. -/
theorem birkhoffCoeff_nonneg {A C : Type*} [Fintype A] [Fintype C] (K : A → C → ℝ) :
    0 ≤ birkhoffCoeff K := by
  classical rw [birkhoffCoeff_def]; split_ifs with h
  · obtain ⟨⟨a⟩, ⟨c⟩⟩ := h
    have h0 := Finset.le_sup'
      (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2)
      (Finset.mem_univ ((a, a), (c, c)))
    dsimp only at h0; rwa [birkhoffPairRatio_self_left] at h0
  · exact le_rfl

/-- Birkhoff's contraction coefficient is at most $1$. -/
theorem birkhoffCoeff_le_one {A C : Type*} [Fintype A] [Fintype C] (K : A → C → ℝ) :
    birkhoffCoeff K ≤ 1 := by
  classical rw [birkhoffCoeff_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun p _ ↦ birkhoffPairRatio_le_one K p.1.1 p.1.2 p.2.1 p.2.2
  · exact zero_le_one

/-- Upper-bound characterization of `birkhoffCoeff` for $M \ge 0$. -/
theorem birkhoffCoeff_le_iff {A C : Type*} [Fintype A] [Fintype C]
    {K : A → C → ℝ} {M : ℝ} (hM : 0 ≤ M) :
    birkhoffCoeff K ≤ M ↔ ∀ (a a' : A) (c c' : C), birkhoffPairRatio K a a' c c' ≤ M := by
  refine ⟨fun hle a a' c c' ↦ (birkhoffPairRatio_le_birkhoffCoeff K a a' c c').trans hle, ?_⟩
  intro hbound; classical rw [birkhoffCoeff_def]; split_ifs with h
  · exact Finset.sup'_le _ _ fun p _ ↦ hbound p.1.1 p.1.2 p.2.1 p.2.2
  · exact hM

/-- Transposing a kernel preserves `birkhoffCoeff`. -/
theorem birkhoffCoeff_transpose {A C : Type*} [Fintype A] [Fintype C] (K : A → C → ℝ) :
    birkhoffCoeff (fun c a ↦ K a c) = birkhoffCoeff K := by
  apply le_antisymm
  · rw [birkhoffCoeff_le_iff (birkhoffCoeff_nonneg K)]; intro c c' a a'
    rw [birkhoffPairRatio_transpose]; exact birkhoffPairRatio_le_birkhoffCoeff K a a' c c'
  · rw [birkhoffCoeff_le_iff (birkhoffCoeff_nonneg _)]; intro a a' c c'
    rw [← birkhoffPairRatio_transpose]
    exact birkhoffPairRatio_le_birkhoffCoeff (fun y x ↦ K x y) c c' a a'

/-- If the row space $A$ has at most one element, `birkhoffCoeff K = 0`. -/
theorem birkhoffCoeff_eq_zero_of_subsingleton_left {A C : Type*} [Fintype A] [Fintype C]
    [Subsingleton A] (K : A → C → ℝ) : birkhoffCoeff K = 0 := by
  refine le_antisymm ((birkhoffCoeff_le_iff le_rfl).mpr fun a a' c c' ↦ ?_) (birkhoffCoeff_nonneg K)
  rw [Subsingleton.elim a a', birkhoffPairRatio_self_left]

/-- If the column space $C$ has at most one element, `birkhoffCoeff K = 0`. -/
theorem birkhoffCoeff_eq_zero_of_subsingleton_right {A C : Type*} [Fintype A] [Fintype C]
    [Subsingleton C] (K : A → C → ℝ) : birkhoffCoeff K = 0 := by
  rw [← birkhoffCoeff_transpose, birkhoffCoeff_eq_zero_of_subsingleton_left]

/-- On nontrivial finite spaces $A$ and $C$, the set of off-diagonal index pairs
$a \ne a'$ and $c \ne c'$ is nonempty. -/
theorem offDiagPairs_nonempty {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] [Nontrivial A] [Nontrivial C] :
    (Finset.univ.filter
      (fun p : (A × A) × (C × C) ↦ p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2)).Nonempty := by
  obtain ⟨a, a', ha⟩ := exists_pair_ne A; obtain ⟨c, c', hc⟩ := exists_pair_ne C
  exact ⟨((a, a'), (c, c')), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha, hc⟩⟩

/-- On nontrivial finite spaces $A$ and $C$, `birkhoffCoeff K` coincides with the maximum of
`birkhoffPairRatio` restricted to distinct row pairs $a \ne a'$ and distinct column pairs
$c \ne c'$. -/
theorem birkhoffCoeff_eq_sup_ne {A C : Type*} [Fintype A] [Fintype C]
    [DecidableEq A] [DecidableEq C] [Nontrivial A] [Nontrivial C] (K : A → C → ℝ) :
    birkhoffCoeff K =
      (Finset.univ.filter
        (fun p : (A × A) × (C × C) ↦ p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2)).sup'
        offDiagPairs_nonempty (fun p ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2) := by
  obtain ⟨a₀, a₁, ha₀₁⟩ := exists_pair_ne A; obtain ⟨c₀, c₁, hc₀₁⟩ := exists_pair_ne C
  set S := Finset.univ.filter (fun p : (A × A) × (C × C) ↦ p.1.1 ≠ p.1.2 ∧ p.2.1 ≠ p.2.2)
  have hS_nonneg : 0 ≤ S.sup' offDiagPairs_nonempty
      (fun p ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2) := by
    have h₁ := Finset.le_sup' (s := S)
      (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ((a₀, a₁), (c₀, c₁)), ha₀₁, hc₀₁⟩)
    have h₂ := Finset.le_sup' (s := S)
      (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ ((a₁, a₀), (c₀, c₁)), ha₀₁.symm, hc₀₁⟩)
    dsimp only at h₁ h₂; rw [birkhoffPairRatio_swap_left] at h₂; linarith
  refine le_antisymm ((birkhoffCoeff_le_iff hS_nonneg).mpr fun a a' c c' ↦ ?_)
    (Finset.sup'_le _ _ fun p _ ↦ birkhoffPairRatio_le_birkhoffCoeff K p.1.1 p.1.2 p.2.1 p.2.2)
  by_cases ha : a = a'
  · subst ha; simp [hS_nonneg]
  · by_cases hc : c = c'
    · subst hc; simp [hS_nonneg]
    · exact Finset.le_sup' (s := S)
        (fun p : (A × A) × (C × C) ↦ birkhoffPairRatio K p.1.1 p.1.2 p.2.1 p.2.2)
        (Finset.mem_filter.mpr ⟨Finset.mem_univ ((a, a'), (c, c')), ha, hc⟩)

/-- Every strictly positive kernel on finite spaces has `birkhoffCoeff K < 1`. -/
theorem birkhoffCoeff_lt_one_of_pos {A C : Type*} [Fintype A] [Fintype C]
    {K : A → C → ℝ} (hK : ∀ a c, 0 < K a c) : birkhoffCoeff K < 1 := by
  classical rw [birkhoffCoeff_def]; split_ifs with h
  · rw [Finset.sup'_lt_iff]; rintro ⟨⟨a, a'⟩, ⟨c, c'⟩⟩ _
    rw [birkhoffPairRatio_def]; dsimp only
    have hm₁ : 0 < Real.sqrt (K a c * K a' c') := Real.sqrt_pos.mpr (mul_pos (hK a c) (hK a' c'))
    have hm₂ : 0 < Real.sqrt (K a' c * K a c') := Real.sqrt_pos.mpr (mul_pos (hK a' c) (hK a c'))
    split_ifs with h0
    · linarith
    · rw [div_lt_one (by linarith)]; linarith
  · exact zero_lt_one

/-- For any strictly positive finite matrix $K$, Birkhoff's algebraic contraction coefficient
`birkhoffCoeff K` equals `Real.tanh (K.projectiveDiameter / 4)`. -/
theorem birkhoffCoeff_eq_tanh_projectiveDiameter_div_four {A C : Type*}
    [Fintype A] [Fintype C] {K : Matrix A C ℝ} (hK : ∀ a c, 0 < K a c) :
    birkhoffCoeff K = Real.tanh (K.projectiveDiameter / 4) := by
  classical
  by_cases hAC : Nonempty A ∧ Nonempty C
  · obtain ⟨hA, hC⟩ := hAC
    apply le_antisymm
    · refine (birkhoffCoeff_le_iff (K := fun a c ↦ K a c)
        K.tanh_projectiveDiameter_div_four_nonneg).mpr fun a a' c c' ↦ ?_
      rw [birkhoffPairRatio_eq_tanh_log_div_four hK]
      exact Real.tanh_strictMono.monotone (by linarith [K.log_le_projectiveDiameter a a' c c'])
    · let L : (A × A) × (C × C) → ℝ :=
        fun p ↦ Real.log (K p.1.1 p.2.1 * K p.1.2 p.2.2 / (K p.1.1 p.2.2 * K p.1.2 p.2.1))
      obtain ⟨p₀, _, hp₀⟩ := Finset.exists_max_image Finset.univ L Finset.univ_nonempty
      obtain ⟨a₀⟩ := hA; obtain ⟨c₀⟩ := hC
      have hL_nn : 0 ≤ L p₀ := by
        have h0 : L ((a₀, a₀), (c₀, c₀)) = 0 := by simp [L]
        exact h0 ▸ hp₀ ((a₀, a₀), (c₀, c₀)) (Finset.mem_univ _)
      have hdiam_le : K.projectiveDiameter ≤ L p₀ :=
        K.projectiveDiameter_le (fun a a' c c' ↦ hp₀ ((a, a'), (c, c')) (Finset.mem_univ _)) hL_nn
      calc Real.tanh (K.projectiveDiameter / 4)
          ≤ Real.tanh (L p₀ / 4) := Real.tanh_strictMono.monotone (by linarith)
        _ = birkhoffPairRatio K p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2 :=
            (birkhoffPairRatio_eq_tanh_log_div_four hK p₀.1.1 p₀.1.2 p₀.2.1 p₀.2.2).symm
        _ ≤ birkhoffCoeff K := birkhoffPairRatio_le_birkhoffCoeff (fun a c ↦ K a c) _ _ _ _
  · have hcoeff : birkhoffCoeff K = 0 := by
      change birkhoffCoeff (fun a c ↦ K a c) = 0; rw [birkhoffCoeff_def]; simp [hAC]
    have hdiam : K.projectiveDiameter = 0 := by
      rcases not_and_or.mp hAC with hA | hC
      · have : IsEmpty A := not_nonempty_iff.mp hA
        simp [Matrix.projectiveDiameter_def, hilbertProjectiveDist_of_isEmpty]
      · have : IsEmpty C := not_nonempty_iff.mp hC
        simp [Matrix.projectiveDiameter_def]
    simp [hcoeff, hdiam]

private theorem pair_ratio_le_iff_cross_mul {x y M : ℝ}
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hM0 : 0 ≤ M) (hM1 : M < 1) :
    (Real.sqrt x + Real.sqrt y = 0 ∨
        (Real.sqrt x - Real.sqrt y) / (Real.sqrt x + Real.sqrt y) ≤ M) ↔
      x ≤ ((1 + M) / (1 - M)) ^ 2 * y := by
  set m₁ := Real.sqrt x; set m₂ := Real.sqrt y; set θ := (1 + M) / (1 - M)
  have hm₁ := Real.sqrt_nonneg x; have hm₂ := Real.sqrt_nonneg y
  have h1M : 0 < 1 - M := sub_pos.mpr hM1
  have hθ : 0 ≤ θ := div_nonneg (by linarith) h1M.le
  have hsqrt_iff : m₁ ≤ θ * m₂ ↔ x ≤ θ ^ 2 * y := by
    refine ⟨fun hle ↦ ?_, fun hle ↦ ?_⟩
    · calc x = m₁ ^ 2 := (Real.sq_sqrt hx).symm
        _ ≤ (θ * m₂) ^ 2 := pow_le_pow_left₀ hm₁ hle 2
        _ = θ ^ 2 * y := by rw [mul_pow, Real.sq_sqrt hy]
    · calc m₁ ≤ Real.sqrt (θ ^ 2 * y) := Real.sqrt_le_sqrt hle
        _ = θ * m₂ := by rw [Real.sqrt_mul (sq_nonneg θ), Real.sqrt_sq hθ]
  rw [← hsqrt_iff]
  constructor
  · rintro (h0 | hdiv)
    · rw [show m₁ = 0 by linarith]; exact mul_nonneg hθ hm₂
    · by_cases h0 : m₁ + m₂ = 0
      · rw [show m₁ = 0 by linarith]; exact mul_nonneg hθ hm₂
      · have hpos : 0 < m₁ + m₂ := lt_of_le_of_ne (add_nonneg hm₁ hm₂) (Ne.symm h0)
        have hlin : m₁ - m₂ ≤ M * (m₁ + m₂) := (div_le_iff₀ hpos).mp hdiv
        rw [show θ * m₂ = ((1 + M) * m₂) / (1 - M) by ring]
        exact (le_div_iff₀' h1M).mpr (by linarith)
  · intro hle
    by_cases h0 : m₁ + m₂ = 0
    · exact Or.inl h0
    · right
      have hpos : 0 < m₁ + m₂ := lt_of_le_of_ne (add_nonneg hm₁ hm₂) (Ne.symm h0)
      have h' : m₁ ≤ ((1 + M) * m₂) / (1 - M) := by simpa [θ, mul_div_right_comm] using hle
      have hmul : (1 - M) * m₁ ≤ (1 + M) * m₂ := (le_div_iff₀' h1M).mp h'
      exact (div_le_iff₀ hpos).mpr (by linarith)

/-- **Mooij–Kappen sum-kernel marginalization bound** (row-swapped off-diagonal form): if a
nonnegative three-argument kernel $g : A \to C \to W \to \mathbb{R}$ has all off-diagonal slice
cross-ratios ($a \ne a'$ and $c \ne c'$) bounded by $M \in [0, 1]$ when swapping $a \leftrightarrow
a'$ while keeping $(c, w)$ and $(c', w')$ paired, then for any nonnegative weight
$w \mapsto \omega(w)$ the marginalized kernel $K(a, c) = \sum_{w \in W} g(a, c, w)\,\omega(w)$
satisfies $\tau(K) \le M$. -/
theorem birkhoffCoeff_sum_mul_le {A C W : Type*} [Fintype A] [Fintype C] [Fintype W]
    {g : A → C → W → ℝ} (hg : ∀ a c w, 0 ≤ g a c w)
    {weight : W → ℝ} (hw : ∀ w, 0 ≤ weight w)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hslice : ∀ (a a' : A) (c c' : C) (w w' : W), a ≠ a' → c ≠ c' →
      let m₁ := Real.sqrt (g a c w * g a' c' w')
      let m₂ := Real.sqrt (g a' c w * g a c' w')
      m₁ + m₂ = 0 ∨ (m₁ - m₂) / (m₁ + m₂) ≤ M) :
    birkhoffCoeff (fun a c ↦ ∑ w : W, g a c w * weight w) ≤ M := by
  classical
  set K : A → C → ℝ := fun a c ↦ ∑ w : W, g a c w * weight w
  rcases eq_or_lt_of_le hM1 with rfl | hM_lt
  · exact birkhoffCoeff_le_one K
  · rw [birkhoffCoeff_le_iff hM0]; intro a a' c c'
    by_cases ha : a = a'
    · subst ha; simp [hM0]
    · by_cases hc : c = c'
      · subst hc; simp [hM0]
      · have hK_nn : ∀ x y, 0 ≤ K x y :=
          fun x y ↦ Finset.sum_nonneg fun w _ ↦ mul_nonneg (hg x y w) (hw w)
        set θ := (1 + M) / (1 - M)
        have hsum_ineq : K a c * K a' c' ≤ θ ^ 2 * (K a' c * K a c') := by
          calc K a c * K a' c'
              = ∑ w : W, ∑ w' : W, (g a c w * g a' c' w') * (weight w * weight w') := by
                rw [Finset.sum_mul_sum]
                exact Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ by ring
            _ ≤ ∑ w : W, ∑ w' : W, θ ^ 2 * (g a' c w * g a c' w') * (weight w * weight w') := by
                refine Finset.sum_le_sum fun w _ ↦ Finset.sum_le_sum fun w' _ ↦ ?_
                have hcross := (pair_ratio_le_iff_cross_mul
                  (mul_nonneg (hg a c w) (hg a' c' w'))
                  (mul_nonneg (hg a' c w) (hg a c' w')) hM0 hM_lt).mp
                  (hslice a a' c c' w w' ha hc)
                exact mul_le_mul_of_nonneg_right hcross (mul_nonneg (hw w) (hw w'))
            _ = θ ^ 2 * (K a' c * K a c') := by
                rw [Finset.sum_mul_sum, Finset.mul_sum]
                refine Finset.sum_congr rfl fun w _ ↦ ?_
                rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun w' _ ↦ by ring
        have hor := (pair_ratio_le_iff_cross_mul
          (mul_nonneg (hK_nn a c) (hK_nn a' c'))
          (mul_nonneg (hK_nn a' c) (hK_nn a c')) hM0 hM_lt).mpr hsum_ineq
        rw [birkhoffPairRatio_def]; dsimp only; split_ifs with h0
        · exact hM0
        · exact hor.resolve_left h0

/-- **Mooij–Kappen sum-kernel marginalization bound** (column-swapped off-diagonal form): if a
nonnegative three-argument kernel $g : A \to C \to W \to \mathbb{R}$ has all off-diagonal slice
cross-ratios ($a \ne a'$ and $c \ne c'$) bounded by $M \in [0, 1]$ when swapping $c \leftrightarrow
c'$ while keeping $(a, w)$ and $(a', w')$ paired, then for any nonnegative weight
$w \mapsto \omega(w)$ the marginalized kernel $K(a, c) = \sum_{w \in W} g(a, c, w)\,\omega(w)$
satisfies $\tau(K) \le M$. -/
theorem birkhoffCoeff_sum_mul_le_swap {A C W : Type*} [Fintype A] [Fintype C] [Fintype W]
    {g : A → C → W → ℝ} (hg : ∀ a c w, 0 ≤ g a c w)
    {weight : W → ℝ} (hw : ∀ w, 0 ≤ weight w)
    {M : ℝ} (hM0 : 0 ≤ M) (hM1 : M ≤ 1)
    (hslice : ∀ (a a' : A) (c c' : C) (w w' : W), a ≠ a' → c ≠ c' →
      let m₁ := Real.sqrt (g a c w * g a' c' w')
      let m₂ := Real.sqrt (g a c' w * g a' c w')
      m₁ + m₂ = 0 ∨ (m₁ - m₂) / (m₁ + m₂) ≤ M) :
    birkhoffCoeff (fun a c ↦ ∑ w : W, g a c w * weight w) ≤ M := by
  rw [← birkhoffCoeff_transpose]
  exact birkhoffCoeff_sum_mul_le (fun c a w ↦ hg a c w) hw hM0 hM1
    (fun c c' a a' w w' hc ha ↦ hslice a a' c c' w w' ha hc)

/-- Applying a nonnegative row-positive kernel to a strictly positive vector yields a strictly
positive vector. -/
theorem sum_mul_pos_of_row_pos {A C : Type*} [Fintype C] {K : A → C → ℝ}
    (hK_nonneg : ∀ a c, 0 ≤ K a c) (hK_row : ∀ a, ∃ c, 0 < K a c)
    {x : C → ℝ} (hx : ∀ c, 0 < x c) (a : A) :
    0 < ∑ c : C, K a c * x c := by
  obtain ⟨c₀, hc₀⟩ := hK_row a
  exact Finset.sum_pos' (fun c _ ↦ mul_nonneg (hK_nonneg a c) (hx c).le)
    ⟨c₀, Finset.mem_univ c₀, mul_pos hc₀ (hx c₀)⟩

/-- **Birkhoff–Bushell projective contraction theorem**: for any nonnegative row-positive kernel
$K : A \to C \to \mathbb{R}$ and strictly positive vectors $x, y : C \to \mathbb{R}$,
$d_{\mathrm{H}}(Kx, Ky) \le \tau(K)\,d_{\mathrm{H}}(x, y)$. -/
theorem hilbertProjectiveDist_mulVec_le_birkhoffCoeff {A C : Type*} [Fintype A] [Fintype C]
    {K : A → C → ℝ} (hK_nonneg : ∀ a c, 0 ≤ K a c) (hK_row : ∀ a, ∃ c, 0 < K a c)
    {x y : C → ℝ} (hx : ∀ c, 0 < x c) (hy : ∀ c, 0 < y c) :
    hilbertProjectiveDist (fun a ↦ ∑ c, K a c * x c) (fun a ↦ ∑ c, K a c * y c) ≤
      birkhoffCoeff K * hilbertProjectiveDist x y := by
  classical
  set M := birkhoffCoeff K
  have hM0 : 0 ≤ M := birkhoffCoeff_nonneg K; have hM1 : M ≤ 1 := birkhoffCoeff_le_one K
  set Kx : A → ℝ := fun b ↦ ∑ c, K b c * x c; set Ky : A → ℝ := fun b ↦ ∑ c, K b c * y c
  have hKx_pos : ∀ b, 0 < Kx b := sum_mul_pos_of_row_pos hK_nonneg hK_row hx
  have hKy_pos : ∀ b, 0 < Ky b := sum_mul_pos_of_row_pos hK_nonneg hK_row hy
  refine hilbertProjectiveDist_le (fun a a' ↦ ?_)
    (mul_nonneg hM0 (hilbertProjectiveDist_nonneg x y))
  obtain ⟨c₀, _⟩ := hK_row a; have : Nonempty C := ⟨c₀⟩
  obtain ⟨c₁, hc₁⟩ := Finite.exists_max fun c ↦ x c / y c
  obtain ⟨c₂, hc₂⟩ := Finite.exists_min fun c ↦ x c / y c
  set mu := x c₁ / y c₁; set lam := x c₂ / y c₂
  have hlam_pos : 0 < lam := div_pos (hx c₂) (hy c₂)
  have hd : Real.log (mu / lam) ≤ hilbertProjectiveDist x y := by
    rw [div_div_div_eq]; exact log_le_hilbertProjectiveDist x y c₁ c₂
  rcases (hc₂ c₁ : lam ≤ mu).eq_or_lt with h_eq | h_lt
  · have hxy : ∀ c, x c = lam * y c := fun c ↦
      (div_eq_iff (hy c).ne').mp (le_antisymm ((hc₁ c).trans h_eq.symm.le) (hc₂ c))
    have hKxy : Kx = lam • Ky := by
      ext b; simp only [Kx, Ky, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      exact Finset.sum_congr rfl fun c _ ↦ by rw [hxy c]; ring
    calc Real.log (Kx a * Ky a' / (Ky a * Kx a'))
        ≤ hilbertProjectiveDist Kx Ky := log_le_hilbertProjectiveDist Kx Ky a a'
      _ = 0 := by
          rw [hKxy, hilbertProjectiveDist_smul_left hlam_pos.ne', hilbertProjectiveDist_self]
      _ ≤ M * hilbertProjectiveDist x y := mul_nonneg hM0 (hilbertProjectiveDist_nonneg x y)
  · rcases eq_or_lt_of_le hM1 with hM_eq | hM_lt
    · rw [hM_eq, one_mul]
      have hKx_le : Kx a ≤ mu * Ky a := by
        simp only [Kx, Ky, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
        calc K a c * x c ≤ K a c * (mu * y c) :=
              mul_le_mul_of_nonneg_left ((div_le_iff₀ (hy c)).mp (hc₁ c)) (hK_nonneg a c)
          _ = mu * (K a c * y c) := by ring
      have hKy_le : lam * Ky a' ≤ Kx a' := by
        simp only [Kx, Ky, Finset.mul_sum]; refine Finset.sum_le_sum fun c _ ↦ ?_
        calc lam * (K a' c * y c) = K a' c * (lam * y c) := by ring
          _ ≤ K a' c * x c :=
              mul_le_mul_of_nonneg_left ((le_div_iff₀ (hy c)).mp (hc₂ c)) (hK_nonneg a' c)
      refine (Real.log_le_log (div_pos (mul_pos (hKx_pos a) (hKy_pos a'))
        (mul_pos (hKy_pos a) (hKx_pos a'))) ?_).trans hd
      rw [div_le_div_iff₀ (mul_pos (hKy_pos a) (hKx_pos a')) hlam_pos]
      have hprod := mul_le_mul hKx_le hKy_le (mul_pos hlam_pos (hKy_pos a')).le
        (mul_pos (hlam_pos.trans h_lt) (hKy_pos a)).le
      linarith
    · set θ := (1 + M) / (1 - M)
      have h1M : 0 < 1 - M := sub_pos.mpr hM_lt
      have h1_le_θ : 1 ≤ θ := (one_le_div h1M).mpr (by linarith)
      set u : C → ℝ := fun c ↦ x c - lam * y c; set v : C → ℝ := fun c ↦ mu * y c - x c
      have hu_nn : ∀ c, 0 ≤ u c := fun c ↦ sub_nonneg.mpr ((le_div_iff₀ (hy c)).mp (hc₂ c))
      have hv_nn : ∀ c, 0 ≤ v c := fun c ↦ sub_nonneg.mpr ((div_le_iff₀ (hy c)).mp (hc₁ c))
      let α₀ : A → ℝ := fun b ↦ ∑ c, K b c * u c; let β₀ : A → ℝ := fun b ↦ ∑ c, K b c * v c
      have hα₀ : ∀ b, 0 ≤ α₀ b :=
        fun b ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hK_nonneg b c) (hu_nn c)
      have hβ₀ : ∀ b, 0 ≤ β₀ b :=
        fun b ↦ Finset.sum_nonneg fun c _ ↦ mul_nonneg (hK_nonneg b c) (hv_nn c)
      have hcross : α₀ a * β₀ a' ≤ θ ^ 2 * (β₀ a * α₀ a') := by
        calc α₀ a * β₀ a'
            = ∑ c, ∑ c', (K a c * K a' c') * (u c * v c') := by
              rw [Finset.sum_mul_sum]
              exact Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun c' _ ↦ by ring
          _ ≤ ∑ c, ∑ c', θ ^ 2 * (K a' c * K a c') * (u c * v c') := by
              refine Finset.sum_le_sum fun c _ ↦ Finset.sum_le_sum fun c' _ ↦ ?_
              have hpr := birkhoffPairRatio_le_birkhoffCoeff K a a' c c'
              have hor : Real.sqrt (K a c * K a' c') + Real.sqrt (K a' c * K a c') = 0 ∨
                  (Real.sqrt (K a c * K a' c') - Real.sqrt (K a' c * K a c')) /
                    (Real.sqrt (K a c * K a' c') + Real.sqrt (K a' c * K a c')) ≤ M := by
                by_cases h0 : Real.sqrt (K a c * K a' c') + Real.sqrt (K a' c * K a c') = 0
                · exact Or.inl h0
                · exact Or.inr (by simpa [birkhoffPairRatio_def, h0] using hpr)
              have hcm := (pair_ratio_le_iff_cross_mul
                (mul_nonneg (hK_nonneg a c) (hK_nonneg a' c'))
                (mul_nonneg (hK_nonneg a' c) (hK_nonneg a c')) hM0 hM_lt).mp hor
              exact mul_le_mul_of_nonneg_right hcm (mul_nonneg (hu_nn c) (hv_nn c'))
          _ = θ ^ 2 * (β₀ a * α₀ a') := by
              rw [mul_comm (β₀ a) (α₀ a'), Finset.sum_mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun c _ ↦ ?_
              rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun c' _ ↦ by ring
      have key := log_birkhoff_cross_ratio_le (R := mu / lam) (hα₀ a) (hβ₀ a) (hβ₀ a')
        ((one_le_div hlam_pos).mpr h_lt.le) h1_le_θ hcross
      have hlin : ∀ b : A, mu / lam * α₀ b + β₀ b = (mu - lam) / lam * Kx b ∧
          α₀ b + β₀ b = (mu - lam) * Ky b := fun b ↦ by
        have hα_eq : α₀ b = Kx b - lam * Ky b := by
          simp only [α₀, u, Kx, Ky, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          exact congrArg (Kx b - ·) (Finset.sum_congr rfl fun c _ ↦ by ring)
        have hβ_eq : β₀ b = mu * Ky b - Kx b := by
          simp only [β₀, v, Kx, Ky, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
          exact congrArg (· - Kx b) (Finset.sum_congr rfl fun c _ ↦ by ring)
        rw [hα_eq, hβ_eq]; exact ⟨by field_simp [hlam_pos.ne']; ring, by ring⟩
      have hc_ne : (mu - lam) / lam * (mu - lam) ≠ 0 :=
        mul_ne_zero (div_ne_zero (sub_pos.mpr h_lt).ne' hlam_pos.ne') (sub_pos.mpr h_lt).ne'
      have hratio_eq : (mu / lam * α₀ a + β₀ a) * (α₀ a' + β₀ a') /
          ((α₀ a + β₀ a) * (mu / lam * α₀ a' + β₀ a')) = Kx a * Ky a' / (Ky a * Kx a') := by
        rw [(hlin a).1, (hlin a).2, (hlin a').1, (hlin a').2,
          ← mul_div_mul_left (Kx a * Ky a') (Ky a * Kx a') hc_ne]; ring
      have hθM : (θ - 1) / (θ + 1) = M := by simp only [θ]; field_simp [h1M.ne']; ring
      rw [hratio_eq, hθM] at key
      exact key.trans (mul_le_mul_of_nonneg_left hd hM0)

/-- Positivity of a multilinear marginalized message operator applied to strictly positive input
vectors. -/
theorem multilinear_pos {U A W : Type*} {β : U → Type*}
    [Fintype U] [DecidableEq U] [∀ u, Fintype (β u)] [Fintype W]
    {f : A → (∀ u, β u) → W → ℝ}
    (hf_nonneg : ∀ a z w, 0 ≤ f a z w) (hf_row : ∀ a, ∃ z w, 0 < f a z w)
    {X : ∀ u, β u → ℝ} (hX : ∀ u b, 0 < X u b) (a : A) :
    0 < ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, X u (z u) := by
  obtain ⟨z₀, w₀, hz₀⟩ := hf_row a
  refine Finset.sum_pos' (fun z _ ↦ Finset.sum_nonneg fun w _ ↦
    mul_nonneg (hf_nonneg a z w) (Finset.prod_nonneg fun u _ ↦ (hX u (z u)).le))
    ⟨z₀, Finset.mem_univ z₀, ?_⟩
  exact Finset.sum_pos' (fun w _ ↦
    mul_nonneg (hf_nonneg a z₀ w) (Finset.prod_nonneg fun u _ ↦ (hX u (z₀ u)).le))
    ⟨w₀, Finset.mem_univ w₀, mul_pos hz₀ (Finset.prod_pos fun u _ ↦ hX u (z₀ u))⟩

private theorem hilbertProjectiveDist_multilinear_of_step_birkhoff
    {U A W : Type*} {β : U → Type*}
    [Fintype U] [DecidableEq U] [∀ u, Fintype (β u)] [Fintype A] [Fintype W]
    {f : A → (∀ u, β u) → W → ℝ}
    (hf_nonneg : ∀ a z w, 0 ≤ f a z w) (hf_row : ∀ a, ∃ z w, 0 < f a z w)
    {M : U → ℝ}
    (hstep_coeff : ∀ (u₀ : U) (wt : (∀ v : {v : U // v ≠ u₀}, β v.val) × W → ℝ),
      (∀ ω, 0 ≤ wt ω) →
      birkhoffCoeff (fun (a : A) (c : β u₀) ↦
        ∑ ω : (∀ v : {v : U // v ≠ u₀}, β v.val) × W,
          f a ((Equiv.piSplitAt u₀ β).symm (c, ω.1)) ω.2 * wt ω) ≤ M u₀)
    {X Y : ∀ u, β u → ℝ} (hX : ∀ u b, 0 < X u b) (hY : ∀ u b, 0 < Y u b) :
    hilbertProjectiveDist
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, X u (z u))
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, Y u (z u)) ≤
      ∑ u : U, M u * hilbertProjectiveDist (X u) (Y u) := by
  let Φ : (∀ u, β u → ℝ) → A → ℝ :=
    fun Z a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, Z u (z u)
  let hyb : Finset U → ∀ u, β u → ℝ := fun s u ↦ if u ∈ s then X u else Y u
  have hhyb_pos : ∀ (s : Finset U) (u : U) (b : β u), 0 < hyb s u b := fun s u b ↦ by
    simp only [hyb]; split_ifs <;> [exact hX u b; exact hY u b]
  suffices hstep : ∀ s : Finset U,
      hilbertProjectiveDist (Φ (hyb s)) (Φ Y) ≤
        ∑ u ∈ s, M u * hilbertProjectiveDist (X u) (Y u) by
    simpa [show hyb Finset.univ = X by ext u b; simp [hyb]] using hstep Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [show hyb ∅ = Y by ext u b; simp [hyb]]
  | @insert u₀ t hu₀ ih =>
    set Z := hyb t; set Z' := hyb (insert u₀ t)
    have hZ_pos := hhyb_pos t
    have hΦ_tri := hilbertProjectiveDist_triangle (Φ Z') (Φ Y)
      (y := Φ Z) (fun a ↦ (multilinear_pos hf_nonneg hf_row hZ_pos a).ne')
    rw [Finset.sum_insert hu₀]
    refine hΦ_tri.trans (add_le_add ?_ ih)
    let Ω := (∀ v : {v : U // v ≠ u₀}, β v.val) × W
    let g : A → β u₀ → Ω → ℝ :=
      fun a c ω ↦ f a ((Equiv.piSplitAt u₀ β).symm (c, ω.1)) ω.2
    let wt : Ω → ℝ := fun ω ↦ ∏ v : {v : U // v ≠ u₀}, Z v.val (ω.1 v)
    let K : A → β u₀ → ℝ := fun a c ↦ ∑ ω : Ω, g a c ω * wt ω
    have hwt_pos : ∀ ω : Ω, 0 < wt ω := fun ω ↦ Finset.prod_pos fun v _ ↦ hZ_pos v.val (ω.1 v)
    have hK_nn : ∀ a c, 0 ≤ K a c :=
      fun a c ↦ Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hf_nonneg _ _ _) (hwt_pos ω).le
    have hK_row : ∀ a, ∃ c, 0 < K a c := fun a ↦ by
      obtain ⟨z₀, w₀, hz₀⟩ := hf_row a
      let cr := Equiv.piSplitAt u₀ β z₀
      refine ⟨cr.1, Finset.sum_pos' (fun ω _ ↦ mul_nonneg (hf_nonneg _ _ _) (hwt_pos ω).le)
        ⟨(cr.2, w₀), Finset.mem_univ _, ?_⟩⟩
      dsimp only [g]
      rw [show (Equiv.piSplitAt u₀ β).symm (cr.1, cr.2) = z₀ from
        (Equiv.piSplitAt u₀ β).symm_apply_apply z₀]
      exact mul_pos hz₀ (hwt_pos (cr.2, w₀))
    have hΦ_factor : ∀ (H : ∀ u, β u → ℝ), (∀ v, v ≠ u₀ → H v = Z v) →
        Φ H = fun a ↦ ∑ c : β u₀, K a c * H u₀ c := fun H hHZ ↦ by
      ext a; dsimp only [Φ, K, g, wt]
      rw [← (Equiv.piSplitAt u₀ β).symm.sum_comp
        (fun z ↦ ∑ w : W, f a z w * ∏ u : U, H u (z u)), Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun c _ ↦ ?_; rw [Finset.sum_mul, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun r _ ↦ Finset.sum_congr rfl fun w _ ↦ ?_
      set z := (Equiv.piSplitAt u₀ β).symm (c, r)
      have hz_u₀ : z u₀ = c := congrArg Prod.fst ((Equiv.piSplitAt u₀ β).apply_symm_apply (c, r))
      have hz_ne : ∀ v : {v : U // v ≠ u₀}, z v.val = r v := fun v ↦
        congrFun (congrArg Prod.snd ((Equiv.piSplitAt u₀ β).apply_symm_apply (c, r))) v
      have hprod_split : ∏ u : U, H u (z u) = H u₀ c * ∏ v : {v : U // v ≠ u₀}, Z v.val (r v) := by
        rw [← Finset.mul_prod_erase Finset.univ (fun u ↦ H u (z u)) (Finset.mem_univ u₀), hz_u₀]
        congr 1
        refine Finset.prod_bij (fun u hu ↦ ⟨u, (Finset.mem_erase.mp hu).1⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
          (fun v _ ↦ ⟨v.val, Finset.mem_erase.mpr ⟨v.property, Finset.mem_univ v.val⟩, Subtype.ext
              rfl⟩)
          fun u hu ↦ ?_
        have hne : u ≠ u₀ := (Finset.mem_erase.mp hu).1; rw [hHZ u hne, hz_ne ⟨u, hne⟩]
      rw [hprod_split]; ring
    have hZ'_eq : Φ Z' = fun a ↦ ∑ c : β u₀, K a c * X u₀ c := by
      rw [hΦ_factor Z' (fun v hv ↦ by simp [Z', Z, hyb, hv]),
        show Z' u₀ = X u₀ by simp [Z', hyb]]
    have hZ_eq : Φ Z = fun a ↦ ∑ c : β u₀, K a c * Y u₀ c := by
      rw [hΦ_factor Z (fun _ _ ↦ rfl), show Z u₀ = Y u₀ by simp [Z, hyb, hu₀]]
    have hτK : birkhoffCoeff K ≤ M u₀ := hstep_coeff u₀ wt fun ω ↦ (hwt_pos ω).le
    change hilbertProjectiveDist (Φ Z') (Φ Z) ≤ M u₀ * hilbertProjectiveDist (X u₀) (Y u₀)
    rw [hZ'_eq, hZ_eq]
    exact (hilbertProjectiveDist_mulVec_le_birkhoffCoeff hK_nn hK_row (hX u₀) (hY u₀)).trans
      (mul_le_mul_of_nonneg_right hτK (hilbertProjectiveDist_nonneg (X u₀) (Y u₀)))

/-- **Multi-input telescoping Hilbert contraction bound** (column-swapped off-diagonal form): if a
nonnegative multilinear operator $\Phi(X)(a) = \sum_{z, w} f(a, z, w) \prod_{u \in U} X_u(z_u)$ has
coordinatewise off-diagonal slice cross-ratios ($a \ne a'$ and $z_1(u) \ne z_2(u)$) bounded by
$M(u) \in [0, 1]$ when swapping $z_u$ while holding $(z_{u'})_{u' \ne u}$ coupled with $w$, then
$d_{\mathrm{H}}(\Phi(X), \Phi(Y)) \le \sum_{u \in U} M(u)\,d_{\mathrm{H}}(X_u, Y_u)$. -/
theorem hilbertProjectiveDist_multilinear_le {U A W : Type*} {β : U → Type*}
    [Fintype U] [DecidableEq U] [∀ u, Fintype (β u)] [Finite A] [Fintype W]
    {f : A → (∀ u, β u) → W → ℝ}
    (hf_nonneg : ∀ a z w, 0 ≤ f a z w) (hf_row : ∀ a, ∃ z w, 0 < f a z w)
    {M : U → ℝ} (hM0 : ∀ u, 0 ≤ M u) (hM1 : ∀ u, M u ≤ 1)
    (hM_slice : ∀ (u : U) (a a' : A) (z₁ z₁' z₂ z₂' : ∀ v, β v) (w w' : W),
      a ≠ a' → z₁ u ≠ z₂ u →
      (∀ v, v ≠ u → z₁ v = z₁' v) → (∀ v, v ≠ u → z₂ v = z₂' v) →
      z₁ u = z₂' u → z₂ u = z₁' u →
      let m₁ := Real.sqrt (f a z₁ w * f a' z₂ w')
      let m₂ := Real.sqrt (f a z₁' w * f a' z₂' w')
      m₁ + m₂ = 0 ∨ (m₁ - m₂) / (m₁ + m₂) ≤ M u)
    {X Y : ∀ u, β u → ℝ} (hX : ∀ u b, 0 < X u b) (hY : ∀ u b, 0 < Y u b) :
    hilbertProjectiveDist
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, X u (z u))
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, Y u (z u)) ≤
      ∑ u : U, M u * hilbertProjectiveDist (X u) (Y u) := by
  have := Fintype.ofFinite A
  refine hilbertProjectiveDist_multilinear_of_step_birkhoff hf_nonneg hf_row
    (fun u₀ wt hwt ↦ ?_) hX hY
  refine birkhoffCoeff_sum_mul_le_swap (fun a c ω ↦ hf_nonneg _ _ _) hwt (hM0 u₀) (hM1 u₀)
    fun a a' c c' ω ω' ha hc ↦ ?_
  let z₁ := (Equiv.piSplitAt u₀ β).symm (c, ω.1); let z₁' := (Equiv.piSplitAt u₀ β).symm (c', ω.1)
  let z₂ := (Equiv.piSplitAt u₀ β).symm (c', ω'.1); let z₂' := (Equiv.piSplitAt u₀ β).symm (c, ω'.1)
  have hfst : ∀ x r, ((Equiv.piSplitAt u₀ β).symm (x, r)) u₀ = x := fun x r ↦
    congrArg Prod.fst ((Equiv.piSplitAt u₀ β).apply_symm_apply (x, r))
  have hsnd : ∀ x r (v : U) (hv : v ≠ u₀),
      ((Equiv.piSplitAt u₀ β).symm (x, r)) v = r ⟨v, hv⟩ := fun x r v hv ↦
    congrFun (congrArg Prod.snd ((Equiv.piSplitAt u₀ β).apply_symm_apply (x, r))) ⟨v, hv⟩
  exact hM_slice u₀ a a' z₁ z₁' z₂ z₂' ω.2 ω'.2 ha (by dsimp only [z₁, z₂]; rwa [hfst, hfst])
    (fun v hv ↦ by dsimp only [z₁, z₁']; rw [hsnd c ω.1 v hv, hsnd c' ω.1 v hv])
    (fun v hv ↦ by dsimp only [z₂, z₂']; rw [hsnd c' ω'.1 v hv, hsnd c ω'.1 v hv])
    (by dsimp only [z₁, z₂']; rw [hfst, hfst]) (by dsimp only [z₂, z₁']; rw [hfst, hfst])

/-- **Multi-input telescoping Hilbert contraction bound** (row-swapped off-diagonal form): if a
nonnegative multilinear operator $\Phi(X)(a) = \sum_{z, w} f(a, z, w) \prod_{u \in U} X_u(z_u)$ has
coordinatewise off-diagonal slice cross-ratios bounded by $M(u) \in [0, 1]$ whenever $a \ne a'$ and
$z(u) \ne z'(u)$ under swapping $a \leftrightarrow a'$ while keeping $(z, w)$ and $(z', w')$
paired, then
$d_{\mathrm{H}}(\Phi(X), \Phi(Y)) \le \sum_{u \in U} M(u)\,d_{\mathrm{H}}(X_u, Y_u)$. -/
theorem hilbertProjectiveDist_multilinear_le_rowSwap {U A W : Type*} {β : U → Type*}
    [Fintype U] [DecidableEq U] [∀ u, Fintype (β u)] [Finite A] [Fintype W]
    {f : A → (∀ u, β u) → W → ℝ}
    (hf_nonneg : ∀ a z w, 0 ≤ f a z w) (hf_row : ∀ a, ∃ z w, 0 < f a z w)
    {M : U → ℝ} (hM0 : ∀ u, 0 ≤ M u) (hM1 : ∀ u, M u ≤ 1)
    (hM_slice : ∀ (u : U) (a a' : A) (z z' : ∀ v, β v) (w w' : W),
      a ≠ a' → z u ≠ z' u →
      let m₁ := Real.sqrt (f a z w * f a' z' w')
      let m₂ := Real.sqrt (f a' z w * f a z' w')
      m₁ + m₂ = 0 ∨ (m₁ - m₂) / (m₁ + m₂) ≤ M u)
    {X Y : ∀ u, β u → ℝ} (hX : ∀ u b, 0 < X u b) (hY : ∀ u b, 0 < Y u b) :
    hilbertProjectiveDist
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, X u (z u))
      (fun a ↦ ∑ z : (∀ u, β u), ∑ w : W, f a z w * ∏ u : U, Y u (z u)) ≤
      ∑ u : U, M u * hilbertProjectiveDist (X u) (Y u) := by
  have := Fintype.ofFinite A
  refine hilbertProjectiveDist_multilinear_of_step_birkhoff hf_nonneg hf_row
    (fun u₀ wt hwt ↦ ?_) hX hY
  refine birkhoffCoeff_sum_mul_le (fun a c ω ↦ hf_nonneg _ _ _) hwt (hM0 u₀) (hM1 u₀)
    fun a a' c c' ω ω' ha hc ↦ ?_
  let z := (Equiv.piSplitAt u₀ β).symm (c, ω.1); let z' := (Equiv.piSplitAt u₀ β).symm (c', ω'.1)
  have hfst : ∀ x r, ((Equiv.piSplitAt u₀ β).symm (x, r)) u₀ = x := fun x r ↦
    congrArg Prod.fst ((Equiv.piSplitAt u₀ β).apply_symm_apply (x, r))
  exact hM_slice u₀ a a' z z' ω.2 ω'.2 ha (by dsimp only [z, z']; rwa [hfst, hfst])

end BirkhoffContraction

/-! ### 3. Subcritical Perron–Frobenius Hilbert contraction fixed-point theorem -/

section PosProbFamilyDefs

variable {E : Type*} {Dom : E → Type*} [∀ e, Fintype (Dom e)]

/-- A message family $m : \prod_{e \in E} (\mathrm{Dom}(e) \to \mathbb{R})$ is a strictly positive
probability family if $m_e$ is a strictly positive probability distribution on $\mathrm{Dom}(e)$
for every $e \in E$. -/
def IsPosProbFamily (m : ∀ e : E, Dom e → ℝ) : Prop := ∀ e : E, IsPosProbDist (m e)

/-- Unapplied definitional equation for `IsPosProbFamily`. -/
theorem isPosProbFamily_def (m : ∀ e : E, Dom e → ℝ) :
    IsPosProbFamily m = ∀ e : E, IsPosProbDist (m e) := by rfl

/-- Characterization of `IsPosProbFamily` as coordinatewise `IsPosProbDist`. -/
@[simp, grind =]
theorem isPosProbFamily_iff {m : ∀ e : E, Dom e → ℝ} :
    IsPosProbFamily m ↔ ∀ e : E, IsPosProbDist (m e) := by rfl

/-- Whenever every state space $\mathrm{Dom}(e)$ is nonempty, the uniform distribution on each
coordinate furnishes a strictly positive probability family. -/
theorem exists_isPosProbFamily [∀ e, Nonempty (Dom e)] :
    ∃ m : ∀ e : E, Dom e → ℝ, IsPosProbFamily m := by
  refine ⟨fun e _ ↦ (Fintype.card (Dom e) : ℝ)⁻¹, fun e ↦ ?_⟩
  have hcard : (0 : ℝ) < Fintype.card (Dom e) := Nat.cast_pos.mpr Fintype.card_pos
  exact ⟨⟨fun _ ↦ inv_nonneg.mpr hcard.le, by simp⟩, fun _ ↦ inv_pos.mpr hcard⟩

private theorem isPosProbFamily_iterate
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)}
    (hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m))
    {m : ∀ e : E, Dom e → ℝ} (hm : IsPosProbFamily m) (k : ℕ) :
    IsPosProbFamily (T^[k] m) := by
  induction k with
  | zero => exact hm
  | succ k ih => rw [Function.iterate_succ_apply']; exact hT_map _ ih

end PosProbFamilyDefs

section PerronHilbertFixedPoint

variable {E : Type*} {Dom : E → Type*} [Fintype E] [∀ e, Fintype (Dom e)]

private theorem tendsto_sum_finset {α ι : Type*} {l : Filter α} {f : ι → α → ℝ} {g : ι → ℝ}
    (s : Finset ι) (hf : ∀ i ∈ s, Tendsto (f i) l (𝓝 (g i))) :
    Tendsto (fun x ↦ ∑ i ∈ s, f i x) l (𝓝 (∑ i ∈ s, g i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [tendsto_const_nhds]
  | @insert i t hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i t)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem tendsto_hilbertProjectiveDist_nhds_zero {D : Type*} [Fintype D]
    {p : D → ℝ} (hp : IsPosProbDist p) :
    Tendsto (fun y : D → ℝ ↦ hilbertProjectiveDist p y) (𝓝 p) (𝓝 0) := by
  have : Nonempty D := hp.nonempty
  rw [tendsto_order]; refine ⟨fun c hc ↦ Filter.Eventually.of_forall fun y ↦
    hc.trans_le (hilbertProjectiveDist_nonneg p y), fun ε hε ↦ ?_⟩
  have heval : ∀ b : D, Tendsto (fun y : D → ℝ ↦ y b) (𝓝 p) (𝓝 (p b)) :=
    fun b ↦ tendsto_pi_nhds.mp tendsto_id b
  have hlog_zero : ∀ b : D, Tendsto (fun y : D → ℝ ↦ Real.log (p b / y b)) (𝓝 p) (𝓝 0) :=
    fun b ↦ by
      have hdiv : Tendsto (fun y : D → ℝ ↦ p b / y b) (𝓝 p) (𝓝 (p b / p b)) :=
        (tendsto_const_nhds (x := p b)).div (heval b) (hp.pos b).ne'
      rw [div_self (hp.pos b).ne'] at hdiv
      have hcomp : Tendsto (fun y : D → ℝ ↦ Real.log (p b / y b)) (𝓝 p) (𝓝 (Real.log 1)) :=
        (Real.continuousAt_log one_ne_zero).tendsto.comp hdiv
      rwa [Real.log_one] at hcomp
  have hy_pos_ev : ∀ᶠ y : D → ℝ in 𝓝 p, ∀ b ∈ (Finset.univ : Finset D), 0 < y b := by
    rw [Finset.eventually_all]; intro b _; exact (tendsto_order.mp (heval b)).1 0 (hp.pos b)
  have hall : ∀ᶠ y : D → ℝ in 𝓝 p, ∀ b ∈ (Finset.univ : Finset D),
      -ε / 3 < Real.log (p b / y b) ∧ Real.log (p b / y b) < ε / 3 := by
    rw [Finset.eventually_all]; intro b _
    exact ((tendsto_order.mp (hlog_zero b)).1 (-ε / 3) (by linarith)).and
      ((tendsto_order.mp (hlog_zero b)).2 (ε / 3) (by linarith))
  filter_upwards [hy_pos_ev, hall] with y hy_pos hy
  rw [hilbertProjectiveDist_eq_sup_sub_inf hp.pos (fun b ↦ hy_pos b (Finset.mem_univ b))]
  linarith [Finset.sup'_le Finset.univ_nonempty (fun b ↦ Real.log (p b / y b))
      fun b hb ↦ (hy b hb).2.le,
    Finset.le_inf' Finset.univ_nonempty (fun b ↦ Real.log (p b / y b))
      fun b hb ↦ (hy b hb).1.le]

/-- Any operator $T$ preserving `IsPosProbFamily` and satisfying a matrix-valued Hilbert Lipschitz
bound $d_{\mathrm{H}}(T(m)_e, T(m')_e) \le \sum_{e'} B_{e, e'} d_{\mathrm{H}}(m_{e'}, m'_{e'})$ is
automatically continuous on $\{m \mid \mathrm{IsPosProbFamily}(m)\}$. -/
theorem continuousOn_of_hilbertProjectiveDist_matrix_le
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)} {B : Matrix E E ℝ}
    (hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m))
    (hT_lip : ∀ m m', IsPosProbFamily m → IsPosProbFamily m' → ∀ e : E,
      hilbertProjectiveDist (T m e) (T m' e) ≤
        ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e')) :
    ContinuousOn T {m | IsPosProbFamily m} := by
  intro m hm
  rw [ContinuousWithinAt, tendsto_pi_nhds]; intro e; rw [tendsto_pi_nhds]; intro a
  set S : Set (∀ e : E, Dom e → ℝ) := {m' | IsPosProbFamily m'}
  have hsum_zero : Tendsto
      (fun m' : ∀ e : E, Dom e → ℝ ↦ ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e'))
      (𝓝[S] m) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _e' : E, B e _e' * 0 by simp]
    refine tendsto_sum_finset Finset.univ fun e' _ ↦ ?_
    have heval : Tendsto (fun m' : ∀ e : E, Dom e → ℝ ↦ m' e') (𝓝[S] m) (𝓝 (m e')) :=
      (tendsto_pi_nhds.mp tendsto_id e').mono_left nhdsWithin_le_nhds
    exact ((tendsto_hilbertProjectiveDist_nhds_zero (hm e')).comp heval).const_mul (B e e')
  have habs_zero : Tendsto
      (fun m' : ∀ e : E, Dom e → ℝ ↦ |Real.log (T m e a) - Real.log (T m' e a)|)
      (𝓝[S] m) (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Filter.Eventually.of_forall fun _ ↦ abs_nonneg _) ?_
    filter_upwards [self_mem_nhdsWithin] with m' hm'
    exact (abs_log_sub_le_hilbertProjectiveDist (hT_map m hm e) (hT_map m' hm' e) a).trans
      (hT_lip m m' hm hm' e)
  have hsub : Tendsto (fun m' : ∀ e : E, Dom e → ℝ ↦ Real.log (T m e a) - Real.log (T m' e a))
      (𝓝[S] m) (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)
  have hlog_conv : Tendsto (fun m' : ∀ e : E, Dom e → ℝ ↦ Real.log (T m' e a))
      (𝓝[S] m) (𝓝 (Real.log (T m e a))) := by
    simpa [sub_sub_cancel] using (tendsto_const_nhds (x := Real.log (T m e a))).sub hsub
  have hexp_conv := (Real.continuous_exp.tendsto (Real.log (T m e a))).comp hlog_conv
  rw [Real.exp_log ((hT_map m hm e).pos a)] at hexp_conv
  refine hexp_conv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with m' hm'
  exact Real.exp_log ((hT_map m' hm' e).pos a)

private theorem hilbertProjectiveDist_iterate_le_pow [DecidableEq E]
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)}
    {B : Matrix E E ℝ} (hB_nonneg : ∀ e e', 0 ≤ B e e')
    (hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m))
    (hT_lip : ∀ m m', IsPosProbFamily m → IsPosProbFamily m' → ∀ e : E,
      hilbertProjectiveDist (T m e) (T m' e) ≤
        ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e'))
    {m m' : ∀ e : E, Dom e → ℝ} (hm : IsPosProbFamily m) (hm' : IsPosProbFamily m')
    (k : ℕ) (e : E) :
    hilbertProjectiveDist (T^[k] m e) (T^[k] m' e) ≤
      ∑ e' : E, (B ^ k) e e' * hilbertProjectiveDist (m e') (m' e') := by
  induction k generalizing e with
  | zero => simp [Matrix.one_apply]
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    calc hilbertProjectiveDist (T (T^[k] m) e) (T (T^[k] m') e)
        ≤ ∑ e₂ : E, B e e₂ * hilbertProjectiveDist (T^[k] m e₂) (T^[k] m' e₂) :=
          hT_lip _ _ (isPosProbFamily_iterate hT_map hm k)
            (isPosProbFamily_iterate hT_map hm' k) e
      _ ≤ ∑ e₂ : E, B e e₂ * ∑ e' : E, (B ^ k) e₂ e' * hilbertProjectiveDist (m e') (m' e') :=
          Finset.sum_le_sum fun e₂ _ ↦ mul_le_mul_of_nonneg_left (ih e₂) (hB_nonneg e e₂)
      _ = ∑ e' : E, (∑ e₂ : E, B e e₂ * (B ^ k) e₂ e') *
            hilbertProjectiveDist (m e') (m' e') := by
          simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun e' _ ↦ ?_
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun e₂ _ ↦ by ring
      _ = ∑ e' : E, (B ^ (k + 1)) e e' * hilbertProjectiveDist (m e') (m' e') :=
          Finset.sum_congr rfl fun e' _ ↦ by rw [pow_succ', Matrix.mul_apply]

private theorem sum_const_mul_pow_eq {C r : ℝ} (d : E → ℝ) (k : ℕ) :
    ∑ e' : E, (C * r ^ k) * d e' = (C * ∑ e' : E, d e') * r ^ k := by
  rw [Finset.mul_sum, Finset.sum_mul]; exact Finset.sum_congr rfl fun e' _ ↦ by ring

/-- If $B \ge 0$ has $\rho(B) < 1$ and $m^*$ is a fixed point of $T$ in `IsPosProbFamily`, then
from every initial $m_0$ in `IsPosProbFamily` the iterates $T^k(m_0)$ converge to $m^*$. -/
theorem tendsto_iterate_of_isPosProbFamily
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)}
    {B : Matrix E E ℝ} (hB_nonneg : ∀ e e', 0 ≤ B e e') (hρ : Matrix.perronRoot B < 1)
    (hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m))
    (hT_lip : ∀ m m', IsPosProbFamily m → IsPosProbFamily m' → ∀ e : E,
      hilbertProjectiveDist (T m e) (T m' e) ≤
        ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e'))
    {mStar : ∀ e : E, Dom e → ℝ} (hmStar : IsPosProbFamily mStar) (hfix : T mStar = mStar)
    {m₀ : ∀ e : E, Dom e → ℝ} (hm₀ : IsPosProbFamily m₀) :
    Tendsto (fun k ↦ T^[k] m₀) atTop (𝓝 mStar) := by
  classical
  obtain ⟨C, _, ρ, ⟨hρ_pos, hρ_lt⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  rw [tendsto_pi_nhds]; intro e; rw [tendsto_pi_nhds]; intro a
  set D₀ := C * ∑ e' : E, hilbertProjectiveDist (m₀ e') (mStar e')
  have hbound : ∀ k : ℕ, |Real.log (T^[k] m₀ e a) - Real.log (mStar e a)| ≤ D₀ * ρ ^ k := fun k ↦ by
    have hfix_k : T^[k] mStar = mStar := Function.iterate_fixed hfix k
    calc |Real.log (T^[k] m₀ e a) - Real.log (mStar e a)|
        = |Real.log (T^[k] m₀ e a) - Real.log (T^[k] mStar e a)| := by rw [hfix_k]
      _ ≤ hilbertProjectiveDist (T^[k] m₀ e) (T^[k] mStar e) :=
          abs_log_sub_le_hilbertProjectiveDist (isPosProbFamily_iterate hT_map hm₀ k e)
            (hfix_k.symm ▸ hmStar e) a
      _ ≤ ∑ e' : E, (B ^ k) e e' * hilbertProjectiveDist (m₀ e') (mStar e') :=
          hilbertProjectiveDist_iterate_le_pow hB_nonneg hT_map hT_lip hm₀ hmStar k e
      _ ≤ ∑ e' : E, (C * ρ ^ k) * hilbertProjectiveDist (m₀ e') (mStar e') :=
          Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right
            ((le_abs_self _).trans (hpow k e e')) (hilbertProjectiveDist_nonneg _ _)
      _ = D₀ * ρ ^ k := sum_const_mul_pow_eq _ k
  have hgeom_zero : Tendsto (fun k : ℕ ↦ D₀ * ρ ^ k) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hρ_pos.le hρ_lt).const_mul D₀
  have habs_zero := tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgeom_zero
    (fun _ ↦ abs_nonneg _) hbound
  have hsub : Tendsto (fun k : ℕ ↦ Real.log (T^[k] m₀ e a) - Real.log (mStar e a)) atTop (𝓝 0) :=
    tendsto_zero_iff_norm_tendsto_zero.mpr (by simpa [Real.norm_eq_abs] using habs_zero)
  have hlog_conv : Tendsto (fun k : ℕ ↦ Real.log (T^[k] m₀ e a)) atTop
      (𝓝 (Real.log (mStar e a))) := by
    simpa using hsub.add (tendsto_const_nhds (x := Real.log (mStar e a)))
  have hexp := (Real.continuous_exp.tendsto (Real.log (mStar e a))).comp hlog_conv
  rw [Real.exp_log ((hmStar e).pos a)] at hexp
  exact hexp.congr fun k ↦ Real.exp_log ((isPosProbFamily_iterate hT_map hm₀ k e).pos a)

/-- **Vector-valued Perron–Frobenius Hilbert contraction fixed-point theorem**: if $B \ge 0$ has
$\rho(B) < 1$ and $T$ maps `IsPosProbFamily` into itself with
$d_{\mathrm{H}}(T(m)_e, T(m')_e) \le \sum_{e'} B_{e, e'} d_{\mathrm{H}}(m_{e'}, m'_{e'})$, then
$T$ admits a unique fixed point $m^*$ in `IsPosProbFamily`. -/
theorem existsUnique_isPosProbFamily_fixedPoint [∀ e, Nonempty (Dom e)]
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)}
    {B : Matrix E E ℝ} (hB_nonneg : ∀ e e', 0 ≤ B e e') (hρ : Matrix.perronRoot B < 1)
    (hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m))
    (hT_lip : ∀ m m', IsPosProbFamily m → IsPosProbFamily m' → ∀ e : E,
      hilbertProjectiveDist (T m e) (T m' e) ≤
        ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e')) :
    ∃! mStar : ∀ e : E, Dom e → ℝ, IsPosProbFamily mStar ∧ T mStar = mStar := by
  classical
  obtain ⟨m₀, hm₀⟩ := exists_isPosProbFamily (E := E) (Dom := Dom)
  obtain ⟨C, _, ρ, ⟨_, hρ_lt⟩, hpow⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  set D₀ := C * ∑ e' : E, hilbertProjectiveDist (m₀ e') (T m₀ e')
  have hcauchy : ∀ (e : E) (a : Dom e), CauchySeq (fun k : ℕ ↦ Real.log (T^[k] m₀ e a)) :=
    fun e a ↦ cauchySeq_of_le_geometric ρ D₀ hρ_lt fun k ↦ by
      rw [Real.dist_eq, Function.iterate_succ_apply]
      calc |Real.log (T^[k] m₀ e a) - Real.log (T^[k] (T m₀) e a)|
          ≤ hilbertProjectiveDist (T^[k] m₀ e) (T^[k] (T m₀) e) :=
            abs_log_sub_le_hilbertProjectiveDist (isPosProbFamily_iterate hT_map hm₀ k e)
              (isPosProbFamily_iterate hT_map (hT_map m₀ hm₀) k e) a
        _ ≤ ∑ e' : E, (B ^ k) e e' * hilbertProjectiveDist (m₀ e') (T m₀ e') :=
            hilbertProjectiveDist_iterate_le_pow hB_nonneg hT_map hT_lip hm₀ (hT_map m₀ hm₀) k e
        _ ≤ ∑ e' : E, (C * ρ ^ k) * hilbertProjectiveDist (m₀ e') (T m₀ e') :=
            Finset.sum_le_sum fun e' _ ↦ mul_le_mul_of_nonneg_right
              ((le_abs_self _).trans (hpow k e e')) (hilbertProjectiveDist_nonneg _ _)
        _ = D₀ * ρ ^ k := sum_const_mul_pow_eq _ k
  choose L hL using fun p : Σ e : E, Dom e ↦ cauchySeq_tendsto_of_complete (hcauchy p.1 p.2)
  let mStar : ∀ e : E, Dom e → ℝ := fun e a ↦ Real.exp (L ⟨e, a⟩)
  have hconv_entry : ∀ (e : E) (a : Dom e),
      Tendsto (fun k : ℕ ↦ T^[k] m₀ e a) atTop (𝓝 (mStar e a)) := fun e a ↦
    ((Real.continuous_exp.tendsto (L ⟨e, a⟩)).comp (hL ⟨e, a⟩)).congr fun k ↦
      Real.exp_log ((isPosProbFamily_iterate hT_map hm₀ k e).pos a)
  have hmStar_fam : IsPosProbFamily mStar := fun e ↦ by
    refine ⟨⟨fun _ ↦ (Real.exp_pos _).le, ?_⟩, fun _ ↦ Real.exp_pos _⟩
    have hsum_conv := tendsto_sum_finset Finset.univ fun a _ ↦ hconv_entry e a
    rw [show (fun k : ℕ ↦ ∑ a : Dom e, T^[k] m₀ e a) = fun _ ↦ (1 : ℝ) by
      ext k; exact (isPosProbFamily_iterate hT_map hm₀ k e).sum_eq_one] at hsum_conv
    exact tendsto_nhds_unique hsum_conv tendsto_const_nhds
  have hconv : Tendsto (fun k : ℕ ↦ T^[k] m₀) atTop (𝓝 mStar) :=
    tendsto_pi_nhds.mpr fun e ↦ tendsto_pi_nhds.mpr fun a ↦ hconv_entry e a
  have hfix : T mStar = mStar := by
    have hcont := continuousOn_of_hilbertProjectiveDist_matrix_le hT_map hT_lip mStar hmStar_fam
    have hwithin : Tendsto (fun k : ℕ ↦ T^[k] m₀) atTop (𝓝[{m | IsPosProbFamily m}] mStar) :=
      tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hconv
        (Filter.Eventually.of_forall fun k ↦ isPosProbFamily_iterate hT_map hm₀ k)
    have hshift : Tendsto (fun k : ℕ ↦ T (T^[k] m₀)) atTop (𝓝 mStar) :=
      ((tendsto_add_atTop_iff_nat 1).mpr hconv).congr fun k ↦ Function.iterate_succ_apply' T k m₀
    exact tendsto_nhds_unique (hcont.tendsto.comp hwithin) hshift
  refine ⟨mStar, ⟨hmStar_fam, hfix⟩, fun m' ⟨hm'_fam, hfix'⟩ ↦ ?_⟩
  have hconv' := tendsto_iterate_of_isPosProbFamily hB_nonneg hρ hT_map hT_lip
    hmStar_fam hfix hm'_fam
  rw [show (fun k : ℕ ↦ T^[k] m') = fun _ ↦ m' by
    ext k e a; rw [Function.iterate_fixed hfix' k]] at hconv'
  exact tendsto_nhds_unique tendsto_const_nhds hconv'

/-- **Global convergence from arbitrary strictly positive initial messages**: if one step of $T$
maps every strictly positive message table into `IsPosProbFamily` and $T$ satisfies the
subcritical matrix Hilbert bound on `IsPosProbFamily` with $\rho(B) < 1$, then $T^k(m_0) \to m^*$
in the product topology (and entrywise) for every strictly positive initial table $m_0$. -/
theorem tendsto_iterate_of_pos
    {T : (∀ e : E, Dom e → ℝ) → (∀ e : E, Dom e → ℝ)}
    {B : Matrix E E ℝ} (hB_nonneg : ∀ e e', 0 ≤ B e e') (hρ : Matrix.perronRoot B < 1)
    (hT_pos_prob : ∀ m, (∀ e a, 0 < m e a) → IsPosProbFamily (T m))
    (hT_lip : ∀ m m', IsPosProbFamily m → IsPosProbFamily m' → ∀ e : E,
      hilbertProjectiveDist (T m e) (T m' e) ≤
        ∑ e' : E, B e e' * hilbertProjectiveDist (m e') (m' e'))
    {mStar : ∀ e : E, Dom e → ℝ} (hmStar : IsPosProbFamily mStar) (hfix : T mStar = mStar)
    {m₀ : ∀ e : E, Dom e → ℝ} (hm₀ : ∀ e a, 0 < m₀ e a) :
    Tendsto (fun k ↦ T^[k] m₀) atTop (𝓝 mStar) ∧
      ∀ (e : E) (a : Dom e), Tendsto (fun k ↦ T^[k] m₀ e a) atTop (𝓝 (mStar e a)) := by
  have hT_map : ∀ m, IsPosProbFamily m → IsPosProbFamily (T m) :=
    fun m hm ↦ hT_pos_prob m (fun e a ↦ (hm e).pos a)
  have hconv1 := tendsto_iterate_of_isPosProbFamily hB_nonneg hρ hT_map hT_lip
    hmStar hfix (hT_pos_prob m₀ hm₀)
  have hconv : Tendsto (fun k ↦ T^[k] m₀) atTop (𝓝 mStar) :=
    (tendsto_add_atTop_iff_nat 1).mp
      (hconv1.congr fun k ↦ (Function.iterate_succ_apply T k m₀).symm)
  exact ⟨hconv, fun e a ↦ tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hconv e) a⟩

end PerronHilbertFixedPoint

/-! ### 4. Concrete two-state strict contraction and sharpness witnesses -/

section Witnesses

/-- Symmetric strictly positive two-state ferromagnetic kernel with diagonal entries $4$ and
off-diagonal entries $1$. -/
def ferroKernel (a c : Fin 2) : ℝ :=
  if a = c then 4 else 1

/-- Unapplied definitional equation for `ferroKernel`. -/
theorem ferroKernel_def : ferroKernel = fun a c : Fin 2 ↦ if a = c then (4 : ℝ) else 1 := by rfl

/-- Evaluation formula for `ferroKernel`. -/
@[simp, grind =]
theorem ferroKernel_apply (a c : Fin 2) : ferroKernel a c = if a = c then 4 else 1 := by rfl

/-- The ferromagnetic kernel `ferroKernel` on `Fin 2` has exact Birkhoff contraction coefficient
$3/5 < 1$. -/
theorem birkhoffCoeff_ferroKernel : birkhoffCoeff ferroKernel = 3 / 5 := by
  classical
  apply le_antisymm
  · rw [birkhoffCoeff_le_iff (by norm_num)]; intro a a' c c'
    fin_cases a <;> fin_cases a' <;> fin_cases c <;> fin_cases c' <;>
      simp [birkhoffPairRatio_def, ferroKernel_apply] <;> norm_num
  · calc (3 / 5 : ℝ) = birkhoffPairRatio ferroKernel 0 1 0 1 := by
          simp [birkhoffPairRatio_def, ferroKernel_apply]; norm_num
      _ ≤ birkhoffCoeff ferroKernel := birkhoffPairRatio_le_birkhoffCoeff ferroKernel 0 1 0 1

/-- Non-vacuity witness: `ferroKernel` strictly contracts `hilbertProjectiveDist` between two
distinct strictly positive probability distributions on `Fin 2`. -/
theorem hilbertProjectiveDist_mulVec_ferroKernel_lt :
    let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    IsPosProbDist p ∧ IsPosProbDist q ∧ 0 < hilbertProjectiveDist p q ∧
      hilbertProjectiveDist (fun a ↦ ∑ c, ferroKernel a c * p c)
        (fun a ↦ ∑ c, ferroKernel a c * q c) < hilbertProjectiveDist p q := by
  dsimp only
  set p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  set q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hp : IsPosProbDist p := ⟨⟨fun a ↦ by fin_cases a <;> norm_num [p],
    by simp [Fin.sum_univ_two, p]; norm_num⟩, fun a ↦ by fin_cases a <;> norm_num [p]⟩
  have hq : IsPosProbDist q := ⟨⟨fun a ↦ by fin_cases a <;> norm_num [q],
    by simp [Fin.sum_univ_two, q]; norm_num⟩, fun a ↦ by fin_cases a <;> norm_num [q]⟩
  have hne : p ≠ q := fun h ↦ by have h0 := congrFun h 0; norm_num [p, q] at h0
  have hdist_pos : 0 < hilbertProjectiveDist p q :=
    lt_of_le_of_ne (hilbertProjectiveDist_nonneg p q)
      (Ne.symm ((hilbertProjectiveDist_eq_zero_iff_eq_of_isPosProbDist hp hq).not.mpr hne))
  have hK_nn : ∀ a c, 0 ≤ ferroKernel a c :=
    fun a c ↦ by fin_cases a <;> fin_cases c <;> simp [ferroKernel_apply]
  have hK_row : ∀ a, ∃ c, 0 < ferroKernel a c := fun a ↦ ⟨a, by simp [ferroKernel_apply]⟩
  have hcontract := hilbertProjectiveDist_mulVec_le_birkhoffCoeff hK_nn hK_row hp.pos hq.pos
  rw [birkhoffCoeff_ferroKernel] at hcontract
  exact ⟨hp, hq, hdist_pos, by linarith⟩

/-- Two-state identity kernel, equal to $1$ on the diagonal and $0$ off the diagonal. -/
def idKernel (a c : Fin 2) : ℝ :=
  if a = c then 1 else 0

/-- Unapplied definitional equation for `idKernel`. -/
theorem idKernel_def : idKernel = fun a c : Fin 2 ↦ if a = c then (1 : ℝ) else 0 := by rfl

/-- Evaluation formula for `idKernel`. -/
@[simp, grind =]
theorem idKernel_apply (a c : Fin 2) : idKernel a c = if a = c then 1 else 0 := by rfl

/-- The identity kernel `idKernel` on `Fin 2` has Birkhoff contraction coefficient $1$. -/
theorem birkhoffCoeff_idKernel : birkhoffCoeff idKernel = 1 := by
  classical
  refine le_antisymm (birkhoffCoeff_le_one idKernel) ?_
  calc (1 : ℝ) = birkhoffPairRatio idKernel 0 1 0 1 := by
        simp [birkhoffPairRatio_def, idKernel_apply]
    _ ≤ birkhoffCoeff idKernel := birkhoffPairRatio_le_birkhoffCoeff idKernel 0 1 0 1

/-- Sharpness witness: the nonnegative row-positive kernel `idKernel` satisfies
`birkhoffCoeff idKernel = 1` and preserves positive `hilbertProjectiveDist` without strict
contraction. -/
theorem hilbertProjectiveDist_mulVec_idKernel_eq :
    let p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
    let q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    0 < hilbertProjectiveDist p q ∧
      hilbertProjectiveDist (fun a ↦ ∑ c, idKernel a c * p c)
        (fun a ↦ ∑ c, idKernel a c * q c) = hilbertProjectiveDist p q := by
  dsimp only
  set p : Fin 2 → ℝ := ![2 / 3, 1 / 3]
  set q : Fin 2 → ℝ := ![1 / 2, 1 / 2]
  have hid : ∀ x : Fin 2 → ℝ, (fun a ↦ ∑ c, idKernel a c * x c) = x :=
    fun x ↦ by ext a; fin_cases a <;> simp [idKernel_apply]
  rw [hid p, hid q]
  exact ⟨hilbertProjectiveDist_mulVec_ferroKernel_lt.2.2.1, rfl⟩

end Witnesses

end ProbabilityTheory
