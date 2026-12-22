module

public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.OfBasis

import TauCeti.Analysis.SpecialFunctions.Integrals.RationalMellin

/-!
# Positive-Type Bounded Operators and Balakrishnan Fractional Powers

This module develops the foundations of **positive-type bounded linear operators** on real Banach
spaces and their **Balakrishnan fractional powers** $G^p$ ($p \ge 0$), without requiring dense
range of $G$.

An operator $G \in \mathcal{L}(E)$ is of **positive type** with constant $\kappa > 0$
(`ContinuousLinearMap.IsPositiveType G κ`) if for every $s > 0$, the shifted operator
$G + s I$ is a topological linear isomorphism whose inverse
$R_s(G) = (G + s I)^{-1}$ (`ContinuousLinearMap.posResolvent G s`) satisfies
$\|R_s(G)\| \le \kappa / s$.

For $0 < p < 1$, the Balakrishnan fractional power is given by the operator-valued Bochner
integral
$$G^p = \frac{\sin(\pi p)}{\pi} \int_0^\infty s^{p - 1} (G + s I)^{-1} G\,\mathrm{d}s,$$
extended to all $p \ge 0$ by $G^0 = I$, $G^n = G^n$ for $n \in \mathbb{N}$, and
$G^p = G^{p - \lfloor p \rfloor} \circ G^{\lfloor p \rfloor}$ otherwise.

## Main declarations

* `ContinuousLinearMap.IsPositiveType`, `isPositiveType_iff`, `IsPositiveType.pos`,
  `IsPositiveType.mono`, `isPositiveType_of_bijective`: predicate for positive-type bounded
  linear operators and Banach-space constructor.
* `ContinuousLinearMap.posResolvent`, `posResolvent_def`, `add_smul_id_comp_posResolvent`,
  `posResolvent_comp_add_smul_id`, `posResolvent_apply_add_smul`, `posResolvent_add_smul_apply`,
  `posResolvent_eq_of_left_inv`, `posResolvent_eq_of_right_inv`, `norm_posResolvent_le`,
  `posResolvent_comp_self_eq`, `self_comp_posResolvent_eq`, `posResolvent_comm_self`,
  `posResolvent_sub_posResolvent`, `posResolvent_comm`, `norm_posResolvent_comp_self_le`,
  `norm_posResolvent_comp_self_le_div`, `continuousOn_posResolvent`, `posResolvent_comm_of_comm`,
  `tendsto_smul_posResolvent_zero_of_mem_closure_range`,
  `tendsto_self_posResolvent_zero_of_mem_closure_range`,
  `tendsto_posResolvent_comp_self_atTop`: resolvent calculus on $(0, \infty)$.
* `ContinuousLinearMap.balakrishnanPosPow`, `balakrishnanPosPow_def`,
  `integrableOn_balakrishnanPosPow`, `balakrishnanPosPow_apply`: Balakrishnan integral fractional
  powers on $(0, 1)$.
* `ContinuousLinearMap.posTypePow`, `posTypePow_def`, `posTypePow_zero`, `posTypePow_one`,
  `posTypePow_natCast`, `posTypePow_eq_balakrishnanPosPow`, `posTypePow_of_neg`: fractional powers
  $G^p$ for all $p \in \mathbb{R}$.
* `ContinuousLinearMap.norm_balakrishnanPosPow_apply_le`, `norm_posTypePow_apply_le_one`,
  `norm_balakrishnanPosPow_le`, `norm_posTypePow_le_of_mem_Icc`: unit-interval moment /
  interpolation inequalities with explicit constant $2(\kappa + 1)$.
* `ContinuousLinearMap.balakrishnanPosPow_comm_of_comm`, `posTypePow_comm_of_comm`: commutativity
  preservation.
* `ContinuousLinearMap.posTypePow_apply_mem_closure_range`: range inclusion
  $\mathrm{Ran}(G^p) \subseteq \overline{\mathrm{Ran}(G)}$ for all $p > 0$.
* `ContinuousLinearMap.isPositiveType_smul_id`, `posTypePow_smul_id`,
  `not_isPositiveType_neg_id`: concrete positive and negative witnesses on $\mathbb{R}$.

## References

* Bernd Hofmann, Chantal Klinkhammer, Robert Plato, *New results for variational regularization
  with oversmoothing penalty term in Banach spaces*, arXiv:2305.00232 (2023) (source licensed
  under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set Topology

namespace ContinuousLinearMap

/-! ### 1. Positive-type bounded operators -/

section PositiveType

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A bounded linear operator `G : E →L[ℝ] E` is of **positive type** with constant `κ > 0` if
for every `s > 0`, `G + s • id` admits a bounded inverse `e.symm` with operator norm
`‖e.symm‖ ≤ κ / s`. -/
def IsPositiveType (G : E →L[ℝ] E) (κ : ℝ) : Prop :=
  0 < κ ∧ ∀ s : ℝ, 0 < s →
    ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ κ / s

@[simp, grind =]
theorem isPositiveType_iff {G : E →L[ℝ] E} {κ : ℝ} :
    G.IsPositiveType κ ↔
      0 < κ ∧ ∀ s : ℝ, 0 < s →
        ∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E ∧
          ‖e.symm.toContinuousLinearMap‖ ≤ κ / s :=
  Iff.rfl

/-- The positive-type constant `κ` is strictly positive. -/
theorem IsPositiveType.pos {G : E →L[ℝ] E} {κ : ℝ} (hG : G.IsPositiveType κ) : 0 < κ :=
  hG.1

/-- Monotonicity of `IsPositiveType` in the constant `κ`. -/
theorem IsPositiveType.mono {G : E →L[ℝ] E} {κ κ' : ℝ} (hG : G.IsPositiveType κ)
    (hκ : κ ≤ κ') : G.IsPositiveType κ' := by
  refine ⟨hG.1.trans_le hκ, fun s hs ↦ ?_⟩
  obtain ⟨e, he, hnorm⟩ := hG.2 s hs
  exact ⟨e, he, hnorm.trans (div_le_div_of_nonneg_right hκ hs.le)⟩

/-- Banach-space constructor for `IsPositiveType`: if `G + s • id` is bijective for every `s > 0`
and its continuous inverse given by the bounded inverse theorem satisfies
`‖(G + s • id)⁻¹‖ ≤ κ / s`, then `G.IsPositiveType κ`. -/
theorem isPositiveType_of_bijective [CompleteSpace E] {G : E →L[ℝ] E} {κ : ℝ} (hκ : 0 < κ)
    (hbij : ∀ s : ℝ, 0 < s →
      ∃ (hinj : (G + s • ContinuousLinearMap.id ℝ E).ker = ⊥)
        (hsurj : (G + s • ContinuousLinearMap.id ℝ E).range = ⊤),
        ‖(ContinuousLinearEquiv.ofBijective (G + s • ContinuousLinearMap.id ℝ E)
            hinj hsurj).symm.toContinuousLinearMap‖ ≤ κ / s) :
    G.IsPositiveType κ := by
  refine ⟨hκ, fun s hs ↦ ?_⟩
  obtain ⟨hinj, hsurj, hnorm⟩ := hbij s hs
  exact ⟨ContinuousLinearEquiv.ofBijective (G + s • ContinuousLinearMap.id ℝ E) hinj hsurj,
    ContinuousLinearEquiv.coe_ofBijective _ hinj hsurj, hnorm⟩

end PositiveType

/-! ### 2. Resolvent `(G + s • id)⁻¹` on `(0, ∞)` -/

section Resolvent

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The shifted resolvent `(G + s • id)⁻¹` of a bounded linear operator `G : E →L[ℝ] E` at `s : ℝ`,
defined as the inverse continuous linear map when `G + s • id` is a continuous linear equivalence
and `0` otherwise. -/
def posResolvent (G : E →L[ℝ] E) (s : ℝ) : E →L[ℝ] E :=
  @dite _ (∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E)
    (Classical.dec _)
    (fun h ↦ (Classical.choose h).symm.toContinuousLinearMap)
    (fun _ ↦ 0)

/-- Definitional unfolding of `posResolvent`. -/
theorem posResolvent_def (G : E →L[ℝ] E) (s : ℝ) :
    G.posResolvent s =
      @dite _ (∃ e : E ≃L[ℝ] E, e.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E)
        (Classical.dec _)
        (fun h ↦ (Classical.choose h).symm.toContinuousLinearMap)
        (fun _ ↦ 0) := by
  rw [posResolvent]

private theorem posResolvent_eq_symm_of_equiv {G : E →L[ℝ] E} {s : ℝ} (e : E ≃L[ℝ] E)
    (he : e.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E) :
    G.posResolvent s = e.symm.toContinuousLinearMap := by
  have hex : ∃ e' : E ≃L[ℝ] E, e'.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E :=
    ⟨e, he⟩
  rw [posResolvent_def, dite_eq_left hex]
  set e' := Classical.choose hex
  have he' : e'.toContinuousLinearMap = G + s • ContinuousLinearMap.id ℝ E :=
    Classical.choose_spec hex
  ext u
  apply e.injective
  have h1 : e (e'.symm u) = e' (e'.symm u) := by
    have hEq : e.toContinuousLinearMap = e'.toContinuousLinearMap := he.trans he'.symm
    exact DFunLike.congr_fun hEq (e'.symm u)
  simp [h1]

/-- Right-inverse identity `(G + s • id) ∘ posResolvent G s = id` for `s > 0`. -/
theorem add_smul_id_comp_posResolvent {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    (G + s • ContinuousLinearMap.id ℝ E).comp (G.posResolvent s) =
      ContinuousLinearMap.id ℝ E := by
  obtain ⟨e, he, _⟩ := hG.2 s hs
  rw [posResolvent_eq_symm_of_equiv e he, ← he]
  ext u; simp

/-- Left-inverse identity `posResolvent G s ∘ (G + s • id) = id` for `s > 0`. -/
theorem posResolvent_comp_add_smul_id {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    (G.posResolvent s).comp (G + s • ContinuousLinearMap.id ℝ E) =
      ContinuousLinearMap.id ℝ E := by
  obtain ⟨e, he, _⟩ := hG.2 s hs
  rw [posResolvent_eq_symm_of_equiv e he, ← he]
  ext u; simp

/-- Pointwise right-inverse identity `G (posResolvent G s u) + s • posResolvent G s u = u`. -/
theorem posResolvent_apply_add_smul {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) (u : E) :
    G (G.posResolvent s u) + s • G.posResolvent s u = u := by
  simpa using DFunLike.congr_fun (add_smul_id_comp_posResolvent hG hs) u

/-- Pointwise left-inverse identity `posResolvent G s (G u + s • u) = u`. -/
theorem posResolvent_add_smul_apply {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) (u : E) :
    G.posResolvent s (G u + s • u) = u := by
  simpa using DFunLike.congr_fun (posResolvent_comp_add_smul_id hG hs) u

/-- Any left inverse of `G + s • id` equals `posResolvent G s`. -/
theorem posResolvent_eq_of_left_inv {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) {R : E →L[ℝ] E}
    (hR : R.comp (G + s • ContinuousLinearMap.id ℝ E) = ContinuousLinearMap.id ℝ E) :
    G.posResolvent s = R := by
  calc G.posResolvent s
      = (R.comp (G + s • ContinuousLinearMap.id ℝ E)).comp (G.posResolvent s) := by simp [hR]
    _ = R.comp ((G + s • ContinuousLinearMap.id ℝ E).comp (G.posResolvent s)) := comp_assoc _ _ _
    _ = R := by simp [add_smul_id_comp_posResolvent hG hs]

/-- Any right inverse of `G + s • id` equals `posResolvent G s`. -/
theorem posResolvent_eq_of_right_inv {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) {R : E →L[ℝ] E}
    (hR : (G + s • ContinuousLinearMap.id ℝ E).comp R = ContinuousLinearMap.id ℝ E) :
    G.posResolvent s = R := by
  calc G.posResolvent s
      = (G.posResolvent s).comp ((G + s • ContinuousLinearMap.id ℝ E).comp R) := by simp [hR]
    _ = ((G.posResolvent s).comp (G + s • ContinuousLinearMap.id ℝ E)).comp R :=
        (comp_assoc _ _ _).symm
    _ = R := by simp [posResolvent_comp_add_smul_id hG hs]

/-- Operator-norm bound `‖posResolvent G s‖ ≤ κ / s` for `s > 0`. -/
theorem norm_posResolvent_le {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    ‖G.posResolvent s‖ ≤ κ / s := by
  obtain ⟨e, he, hnorm⟩ := hG.2 s hs
  rwa [posResolvent_eq_symm_of_equiv e he]

/-- Identity `posResolvent G s ∘ G = id - s • posResolvent G s` for `s > 0`. -/
theorem posResolvent_comp_self_eq {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    (G.posResolvent s).comp G = ContinuousLinearMap.id ℝ E - s • G.posResolvent s := by
  have h := posResolvent_comp_add_smul_id hG hs
  rw [comp_add, comp_smul, comp_id] at h
  exact eq_sub_of_add_eq h

/-- Identity `G ∘ posResolvent G s = id - s • posResolvent G s` for `s > 0`. -/
theorem self_comp_posResolvent_eq {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    G.comp (G.posResolvent s) = ContinuousLinearMap.id ℝ E - s • G.posResolvent s := by
  have h := add_smul_id_comp_posResolvent hG hs
  rw [add_comp, smul_comp, id_comp] at h
  exact eq_sub_of_add_eq h

/-- Commutativity of `posResolvent G s` with `G`. -/
theorem posResolvent_comm_self {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    (G.posResolvent s).comp G = G.comp (G.posResolvent s) := by
  rw [posResolvent_comp_self_eq hG hs, self_comp_posResolvent_eq hG hs]

/-- **First resolvent identity** for `posResolvent`:
`posResolvent G s - posResolvent G t = (t - s) • (posResolvent G s ∘ posResolvent G t)`. -/
theorem posResolvent_sub_posResolvent {G : E →L[ℝ] E} {κ s t : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) (ht : 0 < t) :
    G.posResolvent s - G.posResolvent t =
      (t - s) • ((G.posResolvent s).comp (G.posResolvent t)) := by
  have hdiff : (G + t • ContinuousLinearMap.id ℝ E) - (G + s • ContinuousLinearMap.id ℝ E) =
      (t - s) • ContinuousLinearMap.id ℝ E := by ext u; simp [sub_smul]
  calc G.posResolvent s - G.posResolvent t
      = (G.posResolvent s).comp
          ((G + t • ContinuousLinearMap.id ℝ E).comp (G.posResolvent t)) -
        ((G.posResolvent s).comp (G + s • ContinuousLinearMap.id ℝ E)).comp
          (G.posResolvent t) := by
        simp [add_smul_id_comp_posResolvent hG ht, posResolvent_comp_add_smul_id hG hs]
    _ = (G.posResolvent s).comp
          (((G + t • ContinuousLinearMap.id ℝ E) -
            (G + s • ContinuousLinearMap.id ℝ E)).comp (G.posResolvent t)) := by
        simp [comp_assoc, comp_sub, sub_comp]
    _ = (t - s) • ((G.posResolvent s).comp (G.posResolvent t)) := by
        rw [hdiff]; ext u; simp

/-- Commutativity of resolvents at two positive parameters `s` and `t`. -/
theorem posResolvent_comm {G : E →L[ℝ] E} {κ s t : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) (ht : 0 < t) :
    (G.posResolvent s).comp (G.posResolvent t) = (G.posResolvent t).comp (G.posResolvent s) := by
  by_cases hst : s = t
  · subst hst; rfl
  have h1 := posResolvent_sub_posResolvent hG hs ht
  have h2 := posResolvent_sub_posResolvent hG ht hs
  have hneg : (t - s) • ((G.posResolvent s).comp (G.posResolvent t)) =
      (t - s) • ((G.posResolvent t).comp (G.posResolvent s)) := by
    calc (t - s) • ((G.posResolvent s).comp (G.posResolvent t))
        = G.posResolvent s - G.posResolvent t := h1.symm
      _ = -(G.posResolvent t - G.posResolvent s) := by abel
      _ = -((s - t) • ((G.posResolvent t).comp (G.posResolvent s))) := by rw [h2]
      _ = (t - s) • ((G.posResolvent t).comp (G.posResolvent s)) := by
          rw [← neg_smul, neg_sub]
  exact smul_right_injective _ (sub_ne_zero.mpr (Ne.symm hst)) hneg

/-- Uniform operator-norm bound `‖posResolvent G s ∘ G‖ ≤ κ + 1` for `s > 0`. -/
theorem norm_posResolvent_comp_self_le {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    ‖(G.posResolvent s).comp G‖ ≤ κ + 1 := by
  rw [posResolvent_comp_self_eq hG hs]
  calc ‖ContinuousLinearMap.id ℝ E - s • G.posResolvent s‖
      ≤ ‖ContinuousLinearMap.id ℝ E‖ + ‖s • G.posResolvent s‖ := norm_sub_le _ _
    _ ≤ 1 + s * (κ / s) := by
        gcongr
        · exact norm_id_le
        · rw [norm_smul, Real.norm_of_nonneg hs.le]
          exact mul_le_mul_of_nonneg_left (norm_posResolvent_le hG hs) hs.le
    _ = κ + 1 := by field_simp [hs.ne']; ring

/-- Large-`s` decay bound `‖posResolvent G s ∘ G‖ ≤ κ * ‖G‖ / s` for `s > 0`. -/
theorem norm_posResolvent_comp_self_le_div {G : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) :
    ‖(G.posResolvent s).comp G‖ ≤ κ * ‖G‖ / s := by
  calc ‖(G.posResolvent s).comp G‖
      ≤ ‖G.posResolvent s‖ * ‖G‖ := opNorm_comp_le _ _
    _ ≤ (κ / s) * ‖G‖ := mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs) (norm_nonneg G)
    _ = κ * ‖G‖ / s := by ring

/-- Continuity of the resolvent map `s ↦ posResolvent G s` on `(0, ∞)`. -/
theorem continuousOn_posResolvent {G : E →L[ℝ] E} {κ : ℝ} (hG : G.IsPositiveType κ) :
    ContinuousOn (fun s : ℝ ↦ G.posResolvent s) (Ioi 0) := by
  intro s (hs : 0 < s)
  refine Metric.continuousWithinAt_iff.mpr fun ε hε ↦ ?_
  have hκ : 0 < κ := hG.pos
  set M : ℝ := 2 * κ ^ 2 / s ^ 2
  have hM_pos : 0 < M := by positivity
  refine ⟨min (s / 2) (ε / M), lt_min (half_pos hs) (div_pos hε hM_pos), fun t ht hdist ↦ ?_⟩
  have ht_pos : 0 < t := ht
  rw [Real.dist_eq] at hdist
  have hst_half : |t - s| < s / 2 := hdist.trans_le (min_le_left _ _)
  have hst_eps : |t - s| < ε / M := hdist.trans_le (min_le_right _ _)
  have ht_lb : s / 2 < t := by linarith [(abs_lt.mp hst_half).1]
  rw [dist_eq_norm, posResolvent_sub_posResolvent hG ht_pos hs, norm_smul, Real.norm_eq_abs,
    abs_sub_comm]
  have hcomp : ‖(G.posResolvent t).comp (G.posResolvent s)‖ ≤ M := by
    calc ‖(G.posResolvent t).comp (G.posResolvent s)‖
        ≤ ‖G.posResolvent t‖ * ‖G.posResolvent s‖ := opNorm_comp_le _ _
      _ ≤ (κ / t) * (κ / s) :=
          mul_le_mul (norm_posResolvent_le hG ht_pos) (norm_posResolvent_le hG hs)
            (norm_nonneg _) (by positivity)
      _ ≤ (κ / (s / 2)) * (κ / s) := by gcongr
      _ = M := by dsimp [M]; field_simp [hs.ne']
  calc |t - s| * ‖(G.posResolvent t).comp (G.posResolvent s)‖
      ≤ |t - s| * M := mul_le_mul_of_nonneg_left hcomp (abs_nonneg _)
    _ < (ε / M) * M := mul_lt_mul_of_pos_right hst_eps hM_pos
    _ = ε := div_mul_cancel₀ ε hM_pos.ne'

/-- Any operator `T` commuting with `G` also commutes with `posResolvent G s` for every `s > 0`. -/
theorem posResolvent_comm_of_comm {G T : E →L[ℝ] E} {κ s : ℝ} (hG : G.IsPositiveType κ)
    (hs : 0 < s) (hT : T.comp G = G.comp T) :
    T.comp (G.posResolvent s) = (G.posResolvent s).comp T := by
  have hshift : T.comp (G + s • ContinuousLinearMap.id ℝ E) =
      (G + s • ContinuousLinearMap.id ℝ E).comp T := by
    rw [comp_add, add_comp, hT, comp_smul, smul_comp, comp_id, id_comp]
  calc T.comp (G.posResolvent s)
      = ((G.posResolvent s).comp (G + s • ContinuousLinearMap.id ℝ E)).comp
          (T.comp (G.posResolvent s)) := by
        rw [posResolvent_comp_add_smul_id hG hs, id_comp]
    _ = (G.posResolvent s).comp
          (((G + s • ContinuousLinearMap.id ℝ E).comp T).comp (G.posResolvent s)) := by
        simp only [comp_assoc]
    _ = (G.posResolvent s).comp
          ((T.comp (G + s • ContinuousLinearMap.id ℝ E)).comp (G.posResolvent s)) := by
        rw [hshift]
    _ = (G.posResolvent s).comp T := by
        rw [comp_assoc, add_smul_id_comp_posResolvent hG hs, comp_id]

/-- For every `u ∈ closure (range G)`, `s • posResolvent G s u → 0` as `s → 0⁺`. -/
theorem tendsto_smul_posResolvent_zero_of_mem_closure_range {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {u : E} (hu : u ∈ closure (G.range : Set E)) :
    Tendsto (fun s : ℝ ↦ s • G.posResolvent s u) (𝓝[>] 0) (𝓝 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hκ : 0 < κ := hG.pos
  have hε2 : 0 < ε / (2 * κ) := by positivity
  obtain ⟨v, hv_range, hv_dist⟩ := Metric.mem_closure_iff.mp hu (ε / (2 * κ)) hε2
  obtain ⟨w, rfl⟩ := hv_range
  set δ : ℝ := ε / (2 * (κ + 1) * (‖w‖ + 1))
  have hδ_pos : 0 < δ := by positivity
  refine ⟨δ, hδ_pos, fun s (hs : 0 < s) hdist ↦ ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_pos hs] at hdist
  rw [dist_zero_right]
  have hsplit : s • G.posResolvent s u =
      s • G.posResolvent s (u - G w) + s • G.posResolvent s (G w) := by
    rw [← smul_add, ← map_add, sub_add_cancel]
  rw [hsplit]
  have hterm1 : ‖s • G.posResolvent s (u - G w)‖ < ε / 2 := by
    calc ‖s • G.posResolvent s (u - G w)‖
        = s * ‖G.posResolvent s (u - G w)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      _ ≤ s * (‖G.posResolvent s‖ * ‖u - G w‖) :=
          mul_le_mul_of_nonneg_left (le_opNorm _ _) hs.le
      _ ≤ s * ((κ / s) * ‖u - G w‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs) (norm_nonneg _)) hs.le
      _ = κ * ‖u - G w‖ := by field_simp [hs.ne']
      _ = κ * dist u (G w) := by rw [dist_eq_norm]
      _ < κ * (ε / (2 * κ)) := mul_lt_mul_of_pos_left hv_dist hκ
      _ = ε / 2 := by field_simp [hκ.ne']
  have hterm2 : ‖s • G.posResolvent s (G w)‖ < ε / 2 := by
    have hnorm_Rw : ‖G.posResolvent s (G w)‖ ≤ (κ + 1) * ‖w‖ :=
      (le_opNorm ((G.posResolvent s).comp G) w).trans
        (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs) (norm_nonneg w))
    calc ‖s • G.posResolvent s (G w)‖
        = s * ‖G.posResolvent s (G w)‖ := by rw [norm_smul, Real.norm_of_nonneg hs.le]
      _ ≤ s * ((κ + 1) * (‖w‖ + 1)) := by nlinarith
      _ < δ * ((κ + 1) * (‖w‖ + 1)) := mul_lt_mul_of_pos_right hdist (by positivity)
      _ = ε / 2 := by
          dsimp [δ]; field_simp [show (κ + 1) * (‖w‖ + 1) ≠ 0 by positivity]
  linarith [norm_add_le (s • G.posResolvent s (u - G w)) (s • G.posResolvent s (G w))]

/-- For every `u ∈ closure (range G)`, `G (posResolvent G s u) → u` as `s → 0⁺`. -/
theorem tendsto_self_posResolvent_zero_of_mem_closure_range {G : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) {u : E} (hu : u ∈ closure (G.range : Set E)) :
    Tendsto (fun s : ℝ ↦ G (G.posResolvent s u)) (𝓝[>] 0) (𝓝 u) := by
  have hsub : Tendsto (fun s : ℝ ↦ u - s • G.posResolvent s u) (𝓝[>] 0) (𝓝 (u - 0)) :=
    tendsto_const_nhds.sub (tendsto_smul_posResolvent_zero_of_mem_closure_range hG hu)
  rw [sub_zero] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  simpa using (DFunLike.congr_fun (self_comp_posResolvent_eq hG hs) u).symm

/-- Operator-norm decay `posResolvent G s ∘ G → 0` as `s → +∞`. -/
theorem tendsto_posResolvent_comp_self_atTop {G : E →L[ℝ] E} {κ : ℝ} (hG : G.IsPositiveType κ) :
    Tendsto (fun s : ℝ ↦ (G.posResolvent s).comp G) atTop (𝓝 0) := by
  refine squeeze_zero_norm' (a := fun s : ℝ ↦ κ * ‖G‖ / s) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with s hs
    exact norm_posResolvent_comp_self_le_div hG hs
  · simpa only [mul_zero] using
      (tendsto_inv_atTop_zero.const_mul (κ * ‖G‖)).congr (fun s ↦ (div_eq_mul_inv _ s).symm)

end Resolvent

/-! ### 3. Balakrishnan fractional powers -/

section FractionalPowers

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The Balakrishnan fractional power of `G` for `p ∈ (0, 1)`:
`balakrishnanPosPow G p = (sin (π p) / π) • ∫ s in Ioi 0, s ^ (p - 1) • (posResolvent G s ∘ G)`. -/
def balakrishnanPosPow (G : E →L[ℝ] E) (p : ℝ) : E →L[ℝ] E :=
  (Real.sin (Real.pi * p) / Real.pi) •
    ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((G.posResolvent s).comp G)

/-- Definitional unfolding of `balakrishnanPosPow`. -/
theorem balakrishnanPosPow_def (G : E →L[ℝ] E) (p : ℝ) :
    G.balakrishnanPosPow p =
      (Real.sin (Real.pi * p) / Real.pi) •
        ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((G.posResolvent s).comp G) := by
  rw [balakrishnanPosPow]

/-- General fractional power `G^p` for `p : ℝ`:
`0` for `p < 0`, `G ^ n` for natural numbers `p = n`, and
`balakrishnanPosPow G (p - ⌊p⌋₊) ∘ G ^ ⌊p⌋₊` otherwise. -/
def posTypePow (G : E →L[ℝ] E) (p : ℝ) : E →L[ℝ] E :=
  if p < 0 then 0
  else if p = (⌊p⌋₊ : ℝ) then G ^ ⌊p⌋₊
  else (G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp (G ^ ⌊p⌋₊)

/-- Definitional unfolding of `posTypePow`. -/
theorem posTypePow_def (G : E →L[ℝ] E) (p : ℝ) :
    G.posTypePow p =
      if p < 0 then 0
      else if p = (⌊p⌋₊ : ℝ) then G ^ ⌊p⌋₊
      else (G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp (G ^ ⌊p⌋₊) := by
  rw [posTypePow]

@[simp, grind =]
theorem posTypePow_zero (G : E →L[ℝ] E) : G.posTypePow 0 = ContinuousLinearMap.id ℝ E := by
  rw [posTypePow_def]; simp [ContinuousLinearMap.one_def]

@[simp, grind =]
theorem posTypePow_one (G : E →L[ℝ] E) : G.posTypePow 1 = G := by
  rw [posTypePow_def]; simp

@[simp, grind =]
theorem posTypePow_natCast (G : E →L[ℝ] E) (n : ℕ) : G.posTypePow (n : ℝ) = G ^ n := by
  rw [posTypePow_def]; simp [not_lt.mpr (Nat.cast_nonneg n), Nat.floor_natCast]

/-- For `0 < p < 1`, `posTypePow G p` coincides with `balakrishnanPosPow G p`. -/
theorem posTypePow_eq_balakrishnanPosPow (G : E →L[ℝ] E) {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    G.posTypePow p = G.balakrishnanPosPow p := by
  rw [posTypePow_def]
  have hfl : ⌊p⌋₊ = 0 := Nat.floor_eq_zero.mpr hp1
  have hne : p ≠ ((⌊p⌋₊ : ℕ) : ℝ) := by rw [hfl, Nat.cast_zero]; exact hp0.ne'
  rw [ite_eq_right (not_lt.mpr hp0.le), ite_eq_right hne, hfl, Nat.cast_zero, sub_zero, pow_zero]
  ext u; simp

/-- For `p < 0`, `posTypePow G p = 0`. -/
theorem posTypePow_of_neg (G : E →L[ℝ] E) {p : ℝ} (hp : p < 0) : G.posTypePow p = 0 := by
  rw [posTypePow_def, ite_eq_left hp]

/-- Operator-norm integrability of `s ↦ s ^ (p - 1) • (posResolvent G s ∘ G)` on `(0, ∞)`
for `0 < p < 1`. -/
theorem integrableOn_balakrishnanPosPow {G : E →L[ℝ] E} {κ p : ℝ} (hG : G.IsPositiveType κ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) • ((G.posResolvent s).comp G)) (Ioi 0) := by
  have hmeas : AEStronglyMeasurable
      (fun s : ℝ ↦ s ^ (p - 1) • ((G.posResolvent s).comp G)) (volume.restrict (Ioi 0)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro s (hs : 0 < s)
    have hrpow : ContinuousWithinAt (fun x : ℝ ↦ x ^ (p - 1)) (Ioi 0) s :=
      (ContinuousAt.rpow continuousAt_id continuousAt_const (Or.inl hs.ne')).continuousWithinAt
    have hcomp : ContinuousWithinAt (fun x : ℝ ↦ (G.posResolvent x).comp G) (Ioi 0) s :=
      (ContinuousLinearMap.compL ℝ E E E).flip G |>.continuous.continuousAt.comp_continuousWithinAt
        (continuousOn_posResolvent hG s hs)
    exact hrpow.smul hcomp
  have hC_pos : 0 < κ + 1 + κ * ‖G‖ := by linarith [hG.pos, mul_nonneg hG.pos.le (norm_nonneg G)]
  set C : ℝ := 2 * (κ + 1 + κ * ‖G‖)
  have hdom : IntegrableOn (fun s : ℝ ↦ C * (s ^ (p - 1) / (s + 1))) (Ioi 0) :=
    (TauCeti.integrableOn_rpow_div_add p 1 hp0 hp1 zero_lt_one).const_mul C
  refine hdom.mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
  rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs.le _)]
  have hbound : ‖(G.posResolvent s).comp G‖ ≤ C / (s + 1) := by
    rw [le_div_iff₀ (by linarith)]
    by_cases hs1 : s ≤ 1
    · calc ‖(G.posResolvent s).comp G‖ * (s + 1)
          ≤ (κ + 1) * 2 :=
            mul_le_mul (norm_posResolvent_comp_self_le hG hs) (by linarith)
              (by linarith) (by linarith [hG.pos])
        _ ≤ C := by dsimp [C]; nlinarith [hG.pos, norm_nonneg G]
    · push Not at hs1
      have hκ_pos : 0 < κ := hG.pos
      calc ‖(G.posResolvent s).comp G‖ * (s + 1)
          ≤ (κ * ‖G‖ / s) * (2 * s) :=
            mul_le_mul (norm_posResolvent_comp_self_le_div hG hs) (by linarith)
              (by linarith) (by positivity)
        _ = 2 * (κ * ‖G‖) := by field_simp [hs.ne']
        _ ≤ C := by dsimp [C]; linarith
  calc s ^ (p - 1) * ‖(G.posResolvent s).comp G‖
      ≤ s ^ (p - 1) * (C / (s + 1)) :=
        mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hs.le _)
    _ = C * (s ^ (p - 1) / (s + 1)) := by ring

/-- Pointwise evaluation of `balakrishnanPosPow G p` as a vector-valued Bochner integral. -/
theorem balakrishnanPosPow_apply [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) (u : E) :
    G.balakrishnanPosPow p u =
      (Real.sin (Real.pi * p) / Real.pi) •
        ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • G.posResolvent s (G u) := by
  rw [balakrishnanPosPow_def, smul_apply]
  congr 1
  have hint := integrableOn_balakrishnanPosPow hG hp0 hp1
  exact ((ContinuousLinearMap.apply ℝ E u).integral_comp_comm hint).symm

/-- **Unit-interval moment / interpolation inequality** for `balakrishnanPosPow`:
for `0 < p < 1` and `u : E`,
`‖balakrishnanPosPow G p u‖ ≤ 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p)`. -/
theorem norm_balakrishnanPosPow_apply_le [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) (u : E) :
    ‖G.balakrishnanPosPow p u‖ ≤ 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p) := by
  have hκ : 0 < κ := hG.pos
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  by_cases hGu : G u = 0
  · rw [balakrishnanPosPow_apply hG hp0 hp1 u]
    have hzero : ∫ s in Ioi (0 : ℝ), s ^ (p - 1) • G.posResolvent s (G u) = 0 := by
      simp [hGu]
    rw [hzero, smul_zero, norm_zero, hGu, norm_zero, Real.zero_rpow hp0.ne']
    simp
  have hGu_pos : 0 < ‖G u‖ := norm_pos_iff.mpr hGu
  have hu_ne : u ≠ 0 := fun h ↦ hGu (by simp [h])
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu_ne
  set δ : ℝ := ‖G u‖ / ‖u‖
  have hδ_pos : 0 < δ := div_pos hGu_pos hu_pos
  have hsin_pos : 0 < Real.sin (Real.pi * p) / Real.pi :=
    div_pos (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hp0) (by nlinarith [Real.pi_pos]))
      Real.pi_pos
  rw [balakrishnanPosPow_apply hG hp0 hp1 u, norm_smul, Real.norm_of_nonneg hsin_pos.le]
  have hint_vec : IntegrableOn (fun s : ℝ ↦ s ^ (p - 1) • G.posResolvent s (G u)) (Ioi 0) :=
    (ContinuousLinearMap.apply ℝ E u).integrable_comp (integrableOn_balakrishnanPosPow hG hp0 hp1)
  rw [show Ioi (0 : ℝ) = Ioc 0 δ ∪ Ioi δ from (Ioc_union_Ioi_eq_Ioi hδ_pos.le).symm,
    setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hint_vec.mono_set Ioc_subset_Ioi_self) (hint_vec.mono_set (Ioi_subset_Ioi hδ_pos.le))]
  have hpart1 : ‖∫ s in Ioc 0 δ, s ^ (p - 1) • G.posResolvent s (G u)‖ ≤
      (κ + 1) * ‖u‖ * (δ ^ p / p) := by
    have hint1 : IntegrableOn (fun s : ℝ ↦ (κ + 1) * ‖u‖ * s ^ (p - 1)) (Ioc 0 δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp
        ((intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul _)
    refine (norm_integral_le_of_norm_le hint1 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with s hs
      have hs0 : 0 < s := hs.1
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _), mul_comm]
      have hRG : ‖G.posResolvent s (G u)‖ ≤ (κ + 1) * ‖u‖ :=
        (le_opNorm ((G.posResolvent s).comp G) u).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_comp_self_le hG hs0) (norm_nonneg u))
      exact mul_le_mul_of_nonneg_right hRG (Real.rpow_nonneg hs0.le _)
    · rw [integral_const_mul, ← intervalIntegral.integral_of_le hδ_pos.le,
        integral_rpow (Or.inl (by linarith : -1 < p - 1)),
        Real.zero_rpow (by linarith : p - 1 + 1 ≠ 0), sub_zero, show p - 1 + 1 = p by ring]
  have hpart2 : ‖∫ s in Ioi δ, s ^ (p - 1) • G.posResolvent s (G u)‖ ≤
      κ * ‖G u‖ * (δ ^ (p - 1) / (1 - p)) := by
    have hint2 : IntegrableOn (fun s : ℝ ↦ κ * ‖G u‖ * s ^ (p - 2)) (Ioi δ) :=
      (integrableOn_Ioi_rpow_of_lt (by linarith : p - 2 < -1) hδ_pos).const_mul (κ * ‖G u‖)
    refine (norm_integral_le_of_norm_le hint2 ?_).trans (le_of_eq ?_)
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs0 : 0 < s := lt_trans hδ_pos hs
      rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hs0.le _)]
      have hRG : ‖G.posResolvent s (G u)‖ ≤ (κ / s) * ‖G u‖ :=
        (le_opNorm (G.posResolvent s) (G u)).trans
          (mul_le_mul_of_nonneg_right (norm_posResolvent_le hG hs0) (norm_nonneg (G u)))
      refine (mul_le_mul_of_nonneg_left hRG (Real.rpow_nonneg hs0.le _)).trans_eq ?_
      have hr : s ^ (p - 1) / s = s ^ (p - 2) := by
        calc s ^ (p - 1) / s
            = s ^ (p - 1) * s ^ (-1 : ℝ) := by rw [Real.rpow_neg_one, div_eq_mul_inv]
          _ = s ^ ((p - 1) + (-1)) := (Real.rpow_add hs0 _ _).symm
          _ = s ^ (p - 2) := by ring_nf
      linear_combination (κ * ‖G u‖) * hr
    · rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : p - 2 < -1) hδ_pos,
        show p - 2 + 1 = p - 1 by ring]
      have hp1_ne : p - 1 ≠ 0 := by linarith
      have h1p_ne : 1 - p ≠ 0 := by linarith
      field_simp [hp1_ne, h1p_ne]
      ring
  have hsin1 : (Real.sin (Real.pi * p) / Real.pi) / p ≤ 1 := by
    rw [div_le_one hp0, div_le_iff₀ Real.pi_pos]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * p)]
  have hsin2 : (Real.sin (Real.pi * p) / Real.pi) / (1 - p) ≤ 1 := by
    rw [div_le_one h1p, div_le_iff₀ Real.pi_pos,
      show Real.pi * p = Real.pi - Real.pi * (1 - p) by ring, Real.sin_pi_sub]
    linarith [Real.sin_le (by positivity : 0 ≤ Real.pi * (1 - p))]
  set Q : ℝ := ‖G u‖ ^ p * ‖u‖ ^ (1 - p)
  have hδ1 : ‖u‖ * δ ^ p = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hGu_pos.le hu_pos.le]
    have hpow : ‖u‖ / ‖u‖ ^ p = ‖u‖ ^ (1 - p) := by rw [Real.rpow_sub hu_pos, Real.rpow_one]
    linear_combination ‖G u‖ ^ p * hpow
  have hδ2 : ‖G u‖ * δ ^ (p - 1) = Q := by
    dsimp [δ, Q]; rw [Real.div_rpow hGu_pos.le hu_pos.le]
    have hpow1 : ‖G u‖ * ‖G u‖ ^ (p - 1) = ‖G u‖ ^ p := by
      rw [Real.rpow_sub_one hGu_pos.ne', mul_div_cancel₀ _ hGu_pos.ne']
    have hpow2 : (‖u‖ ^ (p - 1))⁻¹ = ‖u‖ ^ (1 - p) := by
      rw [← Real.rpow_neg hu_pos.le, show -(p - 1) = 1 - p by ring]
    rw [div_eq_mul_inv, ← mul_assoc, hpow1, hpow2]
  have hQ_nonneg : 0 ≤ Q := by positivity
  calc (Real.sin (Real.pi * p) / Real.pi) *
          ‖(∫ s in Ioc 0 δ, s ^ (p - 1) • G.posResolvent s (G u)) +
            ∫ s in Ioi δ, s ^ (p - 1) • G.posResolvent s (G u)‖
      ≤ ((Real.sin (Real.pi * p) / Real.pi) / p) * ((κ + 1) * (‖u‖ * δ ^ p)) +
        ((Real.sin (Real.pi * p) / Real.pi) / (1 - p)) * (κ * (‖G u‖ * δ ^ (p - 1))) :=
        (mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add hpart1 hpart2))
          hsin_pos.le).trans_eq (by ring)
    _ = ((Real.sin (Real.pi * p) / Real.pi) / p) * ((κ + 1) * Q) +
        ((Real.sin (Real.pi * p) / Real.pi) / (1 - p)) * (κ * Q) := by rw [hδ1, hδ2]
    _ ≤ 1 * ((κ + 1) * Q) + 1 * (κ * Q) := by gcongr
    _ ≤ 2 * (κ + 1) * Q := by nlinarith
    _ = 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p) := by dsimp [Q]; ring

/-- **Unit-interval moment / interpolation inequality** for `posTypePow`:
for `0 < p < 1` and `u : E`,
`‖posTypePow G p u‖ ≤ 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p)`. -/
theorem norm_posTypePow_apply_le_one [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) (u : E) :
    ‖G.posTypePow p u‖ ≤ 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p) := by
  rw [posTypePow_eq_balakrishnanPosPow G hp0 hp1]
  exact norm_balakrishnanPosPow_apply_le hG hp0 hp1 u

/-- Operator-norm bound `‖balakrishnanPosPow G p‖ ≤ 2 * (κ + 1) * ‖G‖ ^ p` for `0 < p < 1`. -/
theorem norm_balakrishnanPosPow_le [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) :
    ‖G.balakrishnanPosPow p‖ ≤ 2 * (κ + 1) * ‖G‖ ^ p := by
  refine opNorm_le_bound _ (by have := hG.pos; positivity) fun u ↦ ?_
  have h1 := norm_balakrishnanPosPow_apply_le hG hp0 hp1 u
  have h2 : ‖G u‖ ^ p ≤ (‖G‖ * ‖u‖) ^ p :=
    Real.rpow_le_rpow (norm_nonneg _) (le_opNorm G u) hp0.le
  rw [Real.mul_rpow (norm_nonneg G) (norm_nonneg u)] at h2
  have hκ : 0 < κ := hG.pos
  by_cases hu : u = 0
  · simp [hu]
  have hu_pos : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hpow : ‖u‖ ^ p * ‖u‖ ^ (1 - p) = ‖u‖ := by
    rw [← Real.rpow_add hu_pos, add_sub_cancel, Real.rpow_one]
  calc ‖G.balakrishnanPosPow p u‖
      ≤ 2 * (κ + 1) * ‖G u‖ ^ p * ‖u‖ ^ (1 - p) := h1
    _ ≤ 2 * (κ + 1) * (‖G‖ ^ p * ‖u‖ ^ p) * ‖u‖ ^ (1 - p) := by gcongr
    _ = 2 * (κ + 1) * ‖G‖ ^ p * (‖u‖ ^ p * ‖u‖ ^ (1 - p)) := by ring
    _ = 2 * (κ + 1) * ‖G‖ ^ p * ‖u‖ := by rw [hpow]

/-- Uniform operator-norm bound `‖posTypePow G p‖ ≤ 2 * (κ + 1) * max 1 ‖G‖` for `p ∈ [0, 1]`. -/
theorem norm_posTypePow_le_of_mem_Icc [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ‖G.posTypePow p‖ ≤ 2 * (κ + 1) * max 1 ‖G‖ := by
  have hκ : 0 < κ := hG.pos
  have hmax1 : 1 ≤ max (1 : ℝ) ‖G‖ := le_max_left _ _
  have hmaxG : ‖G‖ ≤ max (1 : ℝ) ‖G‖ := le_max_right _ _
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [posTypePow_zero]; nlinarith [norm_id_le (𝕜 := ℝ) (E := E)]
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · rw [posTypePow_one]; nlinarith [norm_nonneg G]
  rw [posTypePow_eq_balakrishnanPosPow G hp0' hp1']
  refine (norm_balakrishnanPosPow_le hG hp0' hp1').trans ?_
  have hrpow : ‖G‖ ^ p ≤ max 1 ‖G‖ :=
    (Real.rpow_le_rpow (norm_nonneg G) hmaxG hp0'.le).trans
      ((Real.rpow_le_rpow_of_exponent_le hmax1 hp1'.le).trans_eq (Real.rpow_one _))
  gcongr

/-- Commutativity of `balakrishnanPosPow G p` with any operator `T` commuting with `G`. -/
theorem balakrishnanPosPow_comm_of_comm [CompleteSpace E] {G T : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp0 : 0 < p) (hp1 : p < 1) (hT : T.comp G = G.comp T) :
    T.comp (G.balakrishnanPosPow p) = (G.balakrishnanPosPow p).comp T := by
  have hint := integrableOn_balakrishnanPosPow hG hp0 hp1
  rw [balakrishnanPosPow_def, comp_smul, smul_comp]
  congr 1
  let L₁ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := ContinuousLinearMap.compL ℝ E E E T
  let L₂ : (E →L[ℝ] E) →L[ℝ] (E →L[ℝ] E) := (ContinuousLinearMap.compL ℝ E E E).flip T
  have h1 : T.comp (∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((G.posResolvent s).comp G)) =
      ∫ s in Ioi (0 : ℝ), L₁ (s ^ (p - 1) • ((G.posResolvent s).comp G)) :=
    (L₁.integral_comp_comm hint).symm
  have h2 : (∫ s in Ioi (0 : ℝ), s ^ (p - 1) • ((G.posResolvent s).comp G)).comp T =
      ∫ s in Ioi (0 : ℝ), L₂ (s ^ (p - 1) • ((G.posResolvent s).comp G)) :=
    (L₂.integral_comp_comm hint).symm
  rw [h1, h2]
  refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
  change T.comp (s ^ (p - 1) • ((G.posResolvent s).comp G)) =
    (s ^ (p - 1) • ((G.posResolvent s).comp G)).comp T
  rw [comp_smul, smul_comp]
  congr 1
  calc T.comp ((G.posResolvent s).comp G)
      = (T.comp (G.posResolvent s)).comp G := (comp_assoc _ _ _).symm
    _ = ((G.posResolvent s).comp T).comp G := by rw [posResolvent_comm_of_comm hG hs hT]
    _ = (G.posResolvent s).comp (T.comp G) := comp_assoc _ _ _
    _ = (G.posResolvent s).comp (G.comp T) := by rw [hT]
    _ = ((G.posResolvent s).comp G).comp T := (comp_assoc _ _ _).symm

private theorem pow_comm_of_comm {G T : E →L[ℝ] E} (hT : T.comp G = G.comp T) (n : ℕ) :
    T.comp (G ^ n) = (G ^ n).comp T := by
  induction n with
  | zero => simp [ContinuousLinearMap.one_def]
  | succ n ih =>
    change T * (G ^ (n + 1)) = (G ^ (n + 1)) * T
    change T * (G ^ n) = (G ^ n) * T at ih
    change T * G = G * T at hT
    rw [pow_succ, ← mul_assoc, ih, mul_assoc, hT, ← mul_assoc]

/-- Commutativity of `posTypePow G p` with any operator `T` commuting with `G`, for all `p : ℝ`. -/
theorem posTypePow_comm_of_comm [CompleteSpace E] {G T : E →L[ℝ] E} {κ : ℝ}
    (hG : G.IsPositiveType κ) (hT : T.comp G = G.comp T) (p : ℝ) :
    T.comp (G.posTypePow p) = (G.posTypePow p).comp T := by
  rw [posTypePow_def]
  split_ifs with hp0 hfl
  · simp
  · exact pow_comm_of_comm hT ⌊p⌋₊
  · have hp_nonneg : 0 ≤ p := not_lt.mp hp0
    have hfl_le : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp_nonneg
    have hq0 : 0 < p - (⌊p⌋₊ : ℝ) := sub_pos.mpr (lt_of_le_of_ne hfl_le (Ne.symm hfl))
    have hq1 : p - (⌊p⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    calc T.comp ((G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp (G ^ ⌊p⌋₊))
        = (T.comp (G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ)))).comp (G ^ ⌊p⌋₊) :=
          (comp_assoc _ _ _).symm
      _ = ((G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp T).comp (G ^ ⌊p⌋₊) := by
          rw [balakrishnanPosPow_comm_of_comm hG hq0 hq1 hT]
      _ = (G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp (T.comp (G ^ ⌊p⌋₊)) :=
          comp_assoc _ _ _
      _ = (G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp ((G ^ ⌊p⌋₊).comp T) := by
          rw [pow_comm_of_comm hT ⌊p⌋₊]
      _ = ((G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ))).comp (G ^ ⌊p⌋₊)).comp T :=
          (comp_assoc _ _ _).symm

private theorem integral_mem_closed_submodule [CompleteSpace E] {α : Type*}
    {m : MeasurableSpace α} {μ : Measure α} {s : Set α} (S : Submodule ℝ E)
    (hSc : IsClosed (S : Set E)) {f : α → E} (hf_int : IntegrableOn f s μ)
    (hf_mem : ∀ᵐ x ∂μ.restrict s, f x ∈ S) :
    (∫ x in s, f x ∂μ) ∈ S := by
  by_contra hnot
  obtain ⟨φ, c, hφS, hc⟩ := geometric_hahn_banach_closed_point S.convex hSc hnot
  have hc_pos : 0 < c := by simpa using hφS 0 S.zero_mem
  have hφ_zero : ∀ z ∈ S, φ z = 0 := fun z hz ↦ by
    by_contra hne
    have hbad := hφS ((c / φ z) • z) (S.smul_mem _ hz)
    rw [map_smul, smul_eq_mul, div_mul_cancel₀ _ hne] at hbad
    exact lt_irrefl c hbad
  have hInt : (∫ x in s, φ (f x) ∂μ) = 0 := by
    have hae : ∀ᵐ x ∂μ.restrict s, φ (f x) = 0 := hf_mem.mono fun x hx ↦ hφ_zero _ hx
    rw [integral_congr_ae hae, integral_zero]
  have hφ_int : φ (∫ x in s, f x ∂μ) = 0 := by
    rw [← φ.integral_comp_comm hf_int.integrable, hInt]
  linarith

/-- For every `p > 0` and `u : E`, `posTypePow G p u` lies in the closure of the range of `G`. -/
theorem posTypePow_apply_mem_closure_range [CompleteSpace E] {G : E →L[ℝ] E} {κ p : ℝ}
    (hG : G.IsPositiveType κ) (hp : 0 < p) (u : E) :
    G.posTypePow p u ∈ closure (G.range : Set E) := by
  set S : Submodule ℝ E := G.range.topologicalClosure
  change G.posTypePow p u ∈ S
  rw [posTypePow_def, ite_eq_right (not_lt.mpr hp.le)]
  split_ifs with hfl
  · have hn : 0 < ⌊p⌋₊ := by
      rcases Nat.eq_zero_or_pos ⌊p⌋₊ with h0 | hpos
      · rw [h0, Nat.cast_zero] at hfl; linarith
      · exact hpos
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    have hpow : (G ^ ⌊p⌋₊) u = G ((G ^ m) u) := by rw [hm, pow_succ']; rfl
    rw [hpow]
    exact subset_closure ⟨(G ^ m) u, rfl⟩
  · have hq0 : 0 < p - (⌊p⌋₊ : ℝ) :=
      sub_pos.mpr (lt_of_le_of_ne (Nat.floor_le hp.le) (Ne.symm hfl))
    have hq1 : p - (⌊p⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    set v : E := (G ^ ⌊p⌋₊) u
    change G.balakrishnanPosPow (p - (⌊p⌋₊ : ℝ)) v ∈ S
    rw [balakrishnanPosPow_apply hG hq0 hq1 v]
    refine S.smul_mem _ (integral_mem_closed_submodule S G.range.isClosed_topologicalClosure
      ((ContinuousLinearMap.apply ℝ E v).integrable_comp
        (integrableOn_balakrishnanPosPow hG hq0 hq1)) ?_)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    have hcomm : G.posResolvent s (G v) = G (G.posResolvent s v) :=
      DFunLike.congr_fun (posResolvent_comm_self hG hs) v
    rw [hcomm]
    exact S.smul_mem _ (subset_closure ⟨G.posResolvent s v, rfl⟩)

end FractionalPowers

/-! ### 4. Concrete positive and negative witnesses on `ℝ` -/

section Witnesses

/-- For every `c > 0`, scalar multiplication `c • id` on `ℝ` is of positive type with
constant `1`. -/
theorem isPositiveType_smul_id {c : ℝ} (hc : 0 < c) :
    (c • ContinuousLinearMap.id ℝ ℝ).IsPositiveType 1 := by
  refine ⟨zero_lt_one, fun s hs ↦ ?_⟩
  have hcs : 0 < c + s := add_pos hc hs
  let e : ℝ ≃L[ℝ] ℝ :=
    { toLinearEquiv := LinearEquiv.smulOfNeZero ℝ ℝ (c + s) hcs.ne'
      continuous_toFun := continuous_const.mul continuous_id
      continuous_invFun := continuous_const.mul continuous_id }
  refine ⟨e, ?_, ?_⟩
  · apply ContinuousLinearMap.ext; intro x; change (c + s) * x = c * x + s * x; ring
  · refine opNorm_le_bound _ (by positivity) fun x ↦ ?_
    change ‖(c + s)⁻¹ * x‖ ≤ 1 / s * ‖x‖
    rw [norm_mul, Real.norm_of_nonneg (inv_nonneg.mpr hcs.le), one_div]
    exact mul_le_mul_of_nonneg_right (inv_anti₀ hs (by linarith)) (norm_nonneg x)

private theorem posResolvent_smul_id {c s : ℝ} (hc : 0 < c) (hs : 0 < s) :
    (c • ContinuousLinearMap.id ℝ ℝ).posResolvent s = (c + s)⁻¹ • ContinuousLinearMap.id ℝ ℝ := by
  refine posResolvent_eq_of_right_inv (isPositiveType_smul_id hc) hs ?_
  apply ContinuousLinearMap.ext; intro x
  simp only [comp_apply, add_apply, smul_apply, id_apply, smul_eq_mul]
  field_simp [(add_pos hc hs).ne']

/-- For `c > 0` and `p > 0`, `(c • id : ℝ →L[ℝ] ℝ).posTypePow p = c ^ p • id`. -/
theorem posTypePow_smul_id {c p : ℝ} (hc : 0 < c) (hp : 0 < p) :
    (c • ContinuousLinearMap.id ℝ ℝ).posTypePow p = c ^ p • ContinuousLinearMap.id ℝ ℝ := by
  have hG : (c • ContinuousLinearMap.id ℝ ℝ).IsPositiveType 1 := isPositiveType_smul_id hc
  have hbal : ∀ q : ℝ, 0 < q → q < 1 →
      (c • ContinuousLinearMap.id ℝ ℝ).balakrishnanPosPow q =
        c ^ q • ContinuousLinearMap.id ℝ ℝ := by
    intro q hq0 hq1
    apply ContinuousLinearMap.ext
    intro x
    rw [balakrishnanPosPow_apply hG hq0 hq1 x]
    have hcongr : ∫ s in Ioi (0 : ℝ),
        s ^ (q - 1) • (c • ContinuousLinearMap.id ℝ ℝ).posResolvent s
          ((c • ContinuousLinearMap.id ℝ ℝ) x) =
        (c * x) * ∫ s in Ioi (0 : ℝ), s ^ (q - 1) / (s + c) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      rw [posResolvent_smul_id hc hs]
      simp only [smul_apply, id_apply, smul_eq_mul]
      ring
    rw [smul_eq_mul, hcongr, TauCeti.integral_rpow_div_add q c hq0 hq1 hc]
    have hsin : Real.sin (Real.pi * q) ≠ 0 :=
      (Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hq0) (by nlinarith [Real.pi_pos])).ne'
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have hcpow : c * c ^ (q - 1) = c ^ q := by
      rw [Real.rpow_sub_one hc.ne', mul_div_cancel₀ _ hc.ne']
    simp only [smul_apply, id_apply, smul_eq_mul]
    calc Real.sin (Real.pi * q) / Real.pi *
            (c * x * (c ^ (q - 1) * (Real.pi / Real.sin (Real.pi * q))))
        = (c * c ^ (q - 1)) * x := by field_simp
      _ = c ^ q * x := by rw [hcpow]
  have hpow_nat : ∀ n : ℕ,
      (c • ContinuousLinearMap.id ℝ ℝ) ^ n = c ^ n • ContinuousLinearMap.id ℝ ℝ := by
    intro n
    induction n with
    | zero => apply ContinuousLinearMap.ext; intro x; simp [ContinuousLinearMap.one_def]
    | succ n ih =>
      rw [pow_succ, ih]
      apply ContinuousLinearMap.ext; intro x
      change c ^ n * (c * x) = c ^ (n + 1) * x
      rw [pow_succ]; ring
  rw [posTypePow_def, ite_eq_right (not_lt.mpr hp.le)]
  split_ifs with hfl
  · rw [hpow_nat ⌊p⌋₊]; nth_rw 2 [hfl]; rw [Real.rpow_natCast]
  · have hfl_le : (⌊p⌋₊ : ℝ) ≤ p := Nat.floor_le hp.le
    have hq0 : 0 < p - (⌊p⌋₊ : ℝ) := sub_pos.mpr (lt_of_le_of_ne hfl_le (Ne.symm hfl))
    have hq1 : p - (⌊p⌋₊ : ℝ) < 1 := sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one p)
    rw [hbal (p - (⌊p⌋₊ : ℝ)) hq0 hq1, hpow_nat ⌊p⌋₊]
    apply ContinuousLinearMap.ext; intro x
    simp only [comp_apply, smul_apply, id_apply, smul_eq_mul]
    rw [← mul_assoc, ← Real.rpow_natCast c ⌊p⌋₊, ← Real.rpow_add hc, sub_add_cancel]

/-- Negative witness: `-id` on `ℝ` is not of positive type for any `κ : ℝ`. -/
theorem not_isPositiveType_neg_id (κ : ℝ) :
    ¬ (-ContinuousLinearMap.id ℝ ℝ).IsPositiveType κ := by
  intro h
  obtain ⟨e, he, _⟩ := h.2 1 zero_lt_one
  have h0 : e 1 = 0 := by
    have h1 := DFunLike.congr_fun he 1
    change e 1 = (-1 : ℝ) + 1 * 1 at h1
    linarith
  exact one_ne_zero (e.injective (by rw [h0, map_zero]))

end Witnesses

end ContinuousLinearMap
