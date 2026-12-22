module

public import PaperLib.Optimization.FirstOrder.BregmanIteration

import PaperLib.Analysis.Convex.MaxAffineEnvelope
import Mathlib.NumberTheory.Real.Irrational

/-!
# Hilbert Subdifferential Nonemptiness and Bounded Perturbation Resilience

This module develops subdifferential nonemptiness for continuous convex functions on real Hilbert
spaces and the theory of bounded perturbations and bounded perturbation resilience (BPR) for
iterative algorithmic operators in real normed and Banach spaces:

- **Subdifferential nonemptiness on Hilbert spaces** (`namespace Optimization`): every continuous
  convex real-valued function `φ : X → ℝ` on a complete real inner product space has nonempty
  Hilbert subdifferential `Optimization.hilbertSubdiff φ x₀` at every point `x₀ : X`, proved via
  geometric Hahn–Banach separation of the open strict epigraph and Fréchet–Riesz representation,
  together with the exact evaluation `hilbertSubdiff (fun t : ℝ ↦ t ^ 2) x = {2 * x}`.
- **Bounded perturbations and perturbed orbits** (`namespace Optimization`): bounded perturbation
  pairs (`Optimization.IsBoundedPerturbation`), summability of perturbation step norms, and
  perturbed algorithmic trajectories (`Optimization.perturbedIter`).
- **Bounded perturbation resilience (BPR)** (`namespace Optimization`): the Censor–Davidi–Herman
  perturbation resilience predicate (`Optimization.IsBoundedPerturbationResilient`), the
  Butnariu–Reich–Zaslavski theorem showing that every $1$-Lipschitz operator on a real Banach
  space is bounded perturbation resilient with respect to any closed target set, contraction
  resilience of `x ↦ (2⁻¹ : ℝ) • x`, and a sharpness counterexample on `ℝ` whose unperturbed
  orbits converge to `0` in at most two steps while a summable bounded perturbation traps the orbit
  at `1`.

## Main declarations

- `Optimization.nonempty_hilbertSubdiff`,
  `Optimization.nonempty_hilbertSubdiff_of_convexOn_continuous`, `Optimization.hilbertSubdiff_sq`.
- `Optimization.IsBoundedPerturbation`, `Optimization.isBoundedPerturbation_def`,
  `Optimization.isBoundedPerturbation_iff`, `Optimization.isBoundedPerturbation_zero`,
  `Optimization.IsBoundedPerturbation.nonneg`, `Optimization.IsBoundedPerturbation.summable`,
  `Optimization.IsBoundedPerturbation.tendsto_zero`,
  `Optimization.IsBoundedPerturbation.isBounded_range`,
  `Optimization.IsBoundedPerturbation.summable_norm_smul`,
  `Optimization.IsBoundedPerturbation.tendsto_smul_zero`,
  `Optimization.exists_isBoundedPerturbation_of_summable_norm`.
- `Optimization.perturbedIter`, `Optimization.perturbedIter_def`,
  `Optimization.perturbedIter_zero`, `Optimization.perturbedIter_succ`,
  `Optimization.eq_perturbedIter_of_succ`, `Optimization.perturbedIter_zero_beta`.
- `Optimization.IsBoundedPerturbationResilient`, `Optimization.isBoundedPerturbationResilient_def`,
  `Optimization.isBoundedPerturbationResilient_iff`,
  `Optimization.isBoundedPerturbationResilient_of_lipschitzWith_one`,
  `Optimization.tendsto_iterate_half_smul`, `Optimization.isBoundedPerturbationResilient_half_smul`,
  `Optimization.exists_convergent_not_isBoundedPerturbationResilient`,
  `Optimization.jumpEscapeOpReal`, `Optimization.jumpEscapeOpReal_def`,
  `Optimization.not_isBoundedPerturbationResilient_jumpEscapeOpReal`,
  `Optimization.exists_not_isBoundedPerturbationResilient_real`.

## References

* Kay Barshad, Yair Censor, Walaa Moursi, Tyler Weames, Henry Wolkowicz, *A necessary condition
  for the guarantee of the superiorization method*, arXiv:2502.03867 (2025) (source licensed
  under CC BY 4.0).
-/

@[expose] public section

open Filter Set Bornology
open scoped InnerProductSpace Topology

namespace Optimization

/-! ### Subdifferential Nonemptiness on Hilbert Spaces -/

section SubdiffNonempty

variable {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℝ X] [CompleteSpace X]

/-- Every globally convex function `φ : X → ℝ` on a complete real inner product space that is
continuous at `x₀` has nonempty Hilbert subdifferential `Optimization.hilbertSubdiff φ x₀`. -/
theorem nonempty_hilbertSubdiff {φ : X → ℝ} (hφ_conv : ConvexOn ℝ Set.univ φ) {x₀ : X}
    (hφ_cont : ContinuousAt φ x₀) : (hilbertSubdiff φ x₀).Nonempty := by
  rw [hilbertSubdiff_def]
  exact TauCeti.nonempty_subdifferential_innerₗ_coe hφ_conv hφ_cont

/-- Every continuous convex function `φ : X → ℝ` on a complete real inner product space has
nonempty Hilbert subdifferential `Optimization.hilbertSubdiff φ x₀` at every point `x₀ : X`. -/
theorem nonempty_hilbertSubdiff_of_convexOn_continuous {φ : X → ℝ}
    (hφ_conv : ConvexOn ℝ Set.univ φ) (hφ_cont : Continuous φ) (x₀ : X) :
    (hilbertSubdiff φ x₀).Nonempty := by
  let W : Set (X × ℝ) := {p : X × ℝ | φ p.1 < p.2}
  have hW_conv : Convex ℝ W := by
    rintro ⟨x₁, r₁⟩ hx₁ ⟨x₂, r₂⟩ hx₂ a b ha hb hab
    simp only [W, Set.mem_ofPred_eq, Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul] at hx₁ hx₂ ⊢
    have hle := hφ_conv.2 (mem_univ x₁) (mem_univ x₂) ha hb hab
    simp only [smul_eq_mul] at hle
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1
      simp only [zero_smul, one_smul, zero_mul, one_mul, zero_add] at hle ⊢
      exact hle.trans_lt hx₂
    · have hlt1 : a * φ x₁ < a * r₁ := mul_lt_mul_of_pos_left hx₁ ha_pos
      have hle2 : b * φ x₂ ≤ b * r₂ := mul_le_mul_of_nonneg_left hx₂.le hb
      linarith
  have hW_open : IsOpen W := isOpen_lt (hφ_cont.comp continuous_fst) continuous_snd
  have hx₀_notMem : (x₀, φ x₀) ∉ W := fun h ↦ lt_irrefl (φ x₀) h
  obtain ⟨F, hF⟩ := geometric_hahn_banach_point_open hW_conv hW_open hx₀_notMem
  have hmem_up : (x₀, φ x₀ + 1) ∈ W := by
    simp [W]
  have hc_pos : 0 < F (0, 1) := by
    have hlt := hF (x₀, φ x₀ + 1) hmem_up
    have hsplit : (x₀, φ x₀ + 1) = (x₀, φ x₀) + (0, 1) := by ext <;> simp
    rw [hsplit, map_add] at hlt
    linarith
  set c : ℝ := F (0, 1)
  let ℓ : StrongDual ℝ X := -(c⁻¹ • F.comp (ContinuousLinearMap.inl ℝ X ℝ))
  let g : X := (InnerProductSpace.toDual ℝ X).symm ℓ
  refine ⟨g, mem_hilbertSubdiff_iff.mpr fun y ↦ ?_⟩
  refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
  have hy_mem : (y, φ y + ε) ∈ W := by
    simp [W, hε]
  have hsep := hF (y, φ y + ε) hy_mem
  have hdecomp : ∀ (z : X) (r : ℝ), F (z, r) = F (z, 0) + r * c := fun z r ↦ by
    have hzr : (z, r) = (z, 0) + r • ((0 : X), (1 : ℝ)) := by ext <;> simp
    rw [hzr, map_add, map_smul, smul_eq_mul]
  rw [hdecomp x₀ (φ x₀), hdecomp y (φ y + ε)] at hsep
  have hdiff : (φ x₀ - (φ y + ε)) * c < F (y - x₀, 0) := by
    have hsub : F (y - x₀, 0) = F (y, 0) - F (x₀, 0) := by
      rw [show (y - x₀, (0 : ℝ)) = (y, 0) - (x₀, 0) by ext <;> simp, map_sub]
    linarith
  have hdiv : φ x₀ - (φ y + ε) < c⁻¹ * F (y - x₀, 0) := by
    have hmul := mul_lt_mul_of_pos_left hdiff (inv_pos.mpr hc_pos)
    have hcancel : c⁻¹ * ((φ x₀ - (φ y + ε)) * c) = φ x₀ - (φ y + ε) := by
      rw [mul_comm, mul_assoc, mul_inv_cancel₀ hc_pos.ne', mul_one]
    rwa [hcancel] at hmul
  have hinner : ⟪g, y - x₀⟫_ℝ = -(c⁻¹ * F (y - x₀, 0)) := by
    have hg : ⟪g, y - x₀⟫_ℝ = ℓ (y - x₀) := InnerProductSpace.toDual_symm_apply
    rw [hg]
    simp [ℓ]
  linarith

end SubdiffNonempty

/-- On `ℝ`, the Hilbert subdifferential of `t ↦ t ^ 2` at `x` is the singleton `{2 * x}`. -/
theorem hilbertSubdiff_sq (x : ℝ) : hilbertSubdiff (fun t : ℝ ↦ t ^ 2) x = {2 * x} := by
  ext p
  simp only [mem_hilbertSubdiff_iff, mem_singleton_iff]
  constructor
  · intro hp
    have hmid := hp (p / 2)
    have hin : ⟪p, p / 2 - x⟫_ℝ = p * (p / 2 - x) := by
      simp [mul_comm]
    rw [hin] at hmid
    have hsq : (2 * x - p) ^ 2 ≤ 0 := by nlinarith
    nlinarith [sq_nonneg (2 * x - p)]
  · rintro rfl y
    have hin : ⟪2 * x, y - x⟫_ℝ = 2 * x * (y - x) := by
      simp [mul_comm]
    rw [hin]
    nlinarith [sq_nonneg (y - x)]

/-! ### Bounded Perturbations and Bounded Perturbation Resilience (BPR) -/

section BoundedPerturbationOnly

variable {X : Type*} [SeminormedAddCommGroup X]

/-- A pair `(β, v)` of step sizes `β : ℕ → ℝ` and directions `v : ℕ → X` forms a *bounded
perturbation* if `β_k ≥ 0` for all `k`, `∑_k β_k < ∞` (`Summable β`), and the sequence `v` is
norm-bounded (`Bornology.IsBounded (Set.range v)`). -/
def IsBoundedPerturbation (β : ℕ → ℝ) (v : ℕ → X) : Prop :=
  (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v)

/-- Definitional equality for `Optimization.IsBoundedPerturbation`. -/
theorem isBoundedPerturbation_def (β : ℕ → ℝ) (v : ℕ → X) :
    IsBoundedPerturbation β v =
      ((∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v)) :=
  rfl

/-- Characterization of `Optimization.IsBoundedPerturbation`. -/
@[simp, grind =]
theorem isBoundedPerturbation_iff {β : ℕ → ℝ} {v : ℕ → X} :
    IsBoundedPerturbation β v ↔
      (∀ k, 0 ≤ β k) ∧ Summable β ∧ Bornology.IsBounded (Set.range v) :=
  Iff.rfl

/-- The identically zero step-size and direction pair `(0, 0)` is a bounded perturbation. -/
theorem isBoundedPerturbation_zero : IsBoundedPerturbation (0 : ℕ → ℝ) (0 : ℕ → X) := by
  refine ⟨fun _ ↦ le_rfl, summable_zero, ?_⟩
  rw [isBounded_iff_forall_norm_le]
  exact ⟨0, by rintro _ ⟨_, rfl⟩; simp⟩

/-- Nonnegativity of step sizes in a bounded perturbation. -/
theorem IsBoundedPerturbation.nonneg {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) (k : ℕ) : 0 ≤ β k :=
  h.1 k

/-- Summability of step sizes in a bounded perturbation. -/
theorem IsBoundedPerturbation.summable {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) : Summable β :=
  h.2.1

/-- The scalar step sizes `β` of a bounded perturbation converge to `0`. -/
theorem IsBoundedPerturbation.tendsto_zero {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) : Tendsto β atTop (𝓝 0) :=
  h.summable.tendsto_atTop_zero

/-- Boundedness of the direction range in a bounded perturbation. -/
theorem IsBoundedPerturbation.isBounded_range {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) : Bornology.IsBounded (Set.range v) :=
  h.2.2

end BoundedPerturbationOnly

section PerturbedIterAndBPR

variable {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]

/-- For any bounded perturbation `(β, v)`, the perturbation norms `‖β k • v k‖` are summable. -/
theorem IsBoundedPerturbation.summable_norm_smul {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) : Summable (fun k ↦ ‖β k • v k‖) := by
  obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp h.isBounded_range
  let M : ℝ := max C 0
  refine Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) (h.summable.mul_right M)
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (h.nonneg k)]
  exact mul_le_mul_of_nonneg_left ((hC (v k) (mem_range_self k)).trans (le_max_left C 0))
    (h.nonneg k)

/-- For any bounded perturbation `(β, v)`, the perturbation steps `β k • v k` converge to `0`. -/
theorem IsBoundedPerturbation.tendsto_smul_zero {β : ℕ → ℝ} {v : ℕ → X}
    (h : IsBoundedPerturbation β v) : Tendsto (fun k ↦ β k • v k) atTop (𝓝 0) :=
  tendsto_zero_iff_norm_tendsto_zero.mpr h.summable_norm_smul.tendsto_atTop_zero

/-- Every norm-summable additive error sequence `p : ℕ → Y` in a real normed space admits a
factorization `p k = β k • v k` into a bounded perturbation `(β, v)` with `β k = ‖p k‖` and
`‖v k‖ ≤ 1`. -/
theorem exists_isBoundedPerturbation_of_summable_norm {Y : Type*} [NormedAddCommGroup Y]
    [NormedSpace ℝ Y] {p : ℕ → Y} (hp : Summable (fun k ↦ ‖p k‖)) :
    ∃ (β : ℕ → ℝ) (v : ℕ → Y),
      IsBoundedPerturbation β v ∧ (∀ k, ‖v k‖ ≤ 1) ∧ ∀ k, β k • v k = p k := by
  classical
  let β : ℕ → ℝ := fun k ↦ ‖p k‖
  let v : ℕ → Y := fun k ↦ if p k = 0 then 0 else (‖p k‖)⁻¹ • p k
  have hv_le : ∀ k, ‖v k‖ ≤ 1 := fun k ↦ by
    by_cases h0 : p k = 0
    · simp [v, h0]
    · have hn : ‖p k‖ ≠ 0 := norm_ne_zero_iff.mpr h0
      simp only [v, h0, ↓reduceIte, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg (p k))), inv_mul_cancel₀ hn, le_rfl]
  refine ⟨β, v, ⟨fun k ↦ norm_nonneg (p k), hp, ?_⟩, hv_le, fun k ↦ ?_⟩
  · rw [isBounded_iff_forall_norm_le]
    exact ⟨1, by rintro _ ⟨k, rfl⟩; exact hv_le k⟩
  · by_cases h0 : p k = 0
    · simp [β, v, h0]
    · simp [β, v, h0, smul_smul]

/-- The *perturbed orbit* generated by an algorithmic operator `A : X → X`, perturbation step
sizes `β : ℕ → ℝ`, perturbation directions `v : ℕ → X`, and initial point `y₀ : X`, defined
recursively by `y 0 = y₀` and `y (k + 1) = A (y k + β k • v k)`. -/
def perturbedIter (A : X → X) (β : ℕ → ℝ) (v : ℕ → X) (y₀ : X) : ℕ → X
  | 0 => y₀
  | k + 1 => A (perturbedIter A β v y₀ k + β k • v k)

/-- Stepwise definitional equation for `Optimization.perturbedIter`. -/
theorem perturbedIter_def (A : X → X) (β : ℕ → ℝ) (v : ℕ → X) (y₀ : X) :
    ∀ k : ℕ,
      perturbedIter A β v y₀ k =
        match k with
        | 0 => y₀
        | m + 1 => A (perturbedIter A β v y₀ m + β m • v m)
  | 0 => rfl
  | _ + 1 => rfl

/-- Initial value of `Optimization.perturbedIter` at index `0`. -/
@[simp, grind =]
theorem perturbedIter_zero (A : X → X) (β : ℕ → ℝ) (v : ℕ → X) (y₀ : X) :
    perturbedIter A β v y₀ 0 = y₀ :=
  rfl

/-- Recursive step of `Optimization.perturbedIter` at index `k + 1`. -/
@[simp, grind =]
theorem perturbedIter_succ (A : X → X) (β : ℕ → ℝ) (v : ℕ → X) (y₀ : X) (k : ℕ) :
    perturbedIter A β v y₀ (k + 1) = A (perturbedIter A β v y₀ k + β k • v k) :=
  rfl

/-- Any sequence `y : ℕ → X` satisfying `y (k + 1) = A (y k + β k • v k)` coincides with
`perturbedIter A β v (y 0)`. -/
theorem eq_perturbedIter_of_succ {A : X → X} {β : ℕ → ℝ} {v y : ℕ → X}
    (hstep : ∀ k, y (k + 1) = A (y k + β k • v k)) (k : ℕ) :
    y k = perturbedIter A β v (y 0) k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [hstep k, ih, perturbedIter_succ]

/-- When `β = 0`, `perturbedIter A 0 v x₀ k` coincides with the unperturbed iterate `A^[k] x₀`. -/
theorem perturbedIter_zero_beta (A : X → X) (v : ℕ → X) (x₀ : X) (k : ℕ) :
    perturbedIter A 0 v x₀ k = A^[k] x₀ := by
  induction k with
  | zero => rfl
  | succ k ih => simp [ih, Function.iterate_succ_apply']

/-- An algorithmic operator `A : X → X` is *bounded perturbation resilient* with respect to a
target set `Γ : Set X` if convergence of all unperturbed orbits `A^[k] x₀` to points in `Γ`
implies convergence of all perturbed orbits `perturbedIter A β v y₀` under bounded perturbations
`(β, v)` to points in `Γ`. -/
def IsBoundedPerturbationResilient (Γ : Set X) (A : X → X) : Prop :=
  (∀ x₀ : X, ∃ xStar ∈ Γ, Filter.Tendsto (fun k ↦ A^[k] x₀) Filter.atTop (nhds xStar)) →
    ∀ ⦃β : ℕ → ℝ⦄ ⦃v : ℕ → X⦄, IsBoundedPerturbation β v →
      ∀ y₀ : X, ∃ yStar ∈ Γ, Filter.Tendsto (perturbedIter A β v y₀) Filter.atTop (nhds yStar)

/-- Definitional equality for `Optimization.IsBoundedPerturbationResilient`. -/
theorem isBoundedPerturbationResilient_def (Γ : Set X) (A : X → X) :
    IsBoundedPerturbationResilient Γ A =
      ((∀ x₀ : X, ∃ xStar ∈ Γ, Filter.Tendsto (fun k ↦ A^[k] x₀) Filter.atTop (nhds xStar)) →
        ∀ ⦃β : ℕ → ℝ⦄ ⦃v : ℕ → X⦄, IsBoundedPerturbation β v →
          ∀ y₀ : X,
            ∃ yStar ∈ Γ, Filter.Tendsto (perturbedIter A β v y₀) Filter.atTop (nhds yStar)) :=
  rfl

/-- Characterization of `Optimization.IsBoundedPerturbationResilient`. -/
@[simp, grind =]
theorem isBoundedPerturbationResilient_iff {Γ : Set X} {A : X → X} :
    IsBoundedPerturbationResilient Γ A ↔
      ((∀ x₀ : X, ∃ xStar ∈ Γ, Filter.Tendsto (fun k ↦ A^[k] x₀) Filter.atTop (nhds xStar)) →
        ∀ ⦃β : ℕ → ℝ⦄ ⦃v : ℕ → X⦄, IsBoundedPerturbation β v →
          ∀ y₀ : X,
            ∃ yStar ∈ Γ, Filter.Tendsto (perturbedIter A β v y₀) Filter.atTop (nhds yStar)) :=
  Iff.rfl

end PerturbedIterAndBPR

/-! ### Positive and Sharpness Witnesses for Bounded Perturbation Resilience -/

section BoundedPerturbationWitnesses

private lemma dist_perturbedIter_iterate_le {X : Type*} [SeminormedAddCommGroup X]
    [NormedSpace ℝ X] {A : X → X} (hA : LipschitzWith 1 A) (β : ℕ → ℝ) (v : ℕ → X) (y₀ : X)
    (N m : ℕ) :
    dist (perturbedIter A β v y₀ (N + m)) (A^[m] (perturbedIter A β v y₀ N)) ≤
      ∑ j ∈ Finset.range m, ‖β (N + j) • v (N + j)‖ := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.add_succ, perturbedIter_succ, Function.iterate_succ_apply', Finset.sum_range_succ]
    have hlip :
        dist (A (perturbedIter A β v y₀ (N + m) + β (N + m) • v (N + m)))
            (A (A^[m] (perturbedIter A β v y₀ N))) ≤
          dist (perturbedIter A β v y₀ (N + m) + β (N + m) • v (N + m))
            (A^[m] (perturbedIter A β v y₀ N)) := by
      simpa using hA.dist_le_mul (perturbedIter A β v y₀ (N + m) + β (N + m) • v (N + m))
        (A^[m] (perturbedIter A β v y₀ N))
    have htri :
        dist (perturbedIter A β v y₀ (N + m) + β (N + m) • v (N + m))
            (A^[m] (perturbedIter A β v y₀ N)) ≤
          dist (perturbedIter A β v y₀ (N + m)) (A^[m] (perturbedIter A β v y₀ N)) +
            ‖β (N + m) • v (N + m)‖ := by
      rw [dist_eq_norm, dist_eq_norm,
        show perturbedIter A β v y₀ (N + m) + β (N + m) • v (N + m) -
            A^[m] (perturbedIter A β v y₀ N) =
          (perturbedIter A β v y₀ (N + m) - A^[m] (perturbedIter A β v y₀ N)) +
            β (N + m) • v (N + m) by abel]
      exact norm_add_le _ _
    linarith

private lemma exists_tail_sum_lt {f : ℕ → ℝ} (hf_nn : ∀ k, 0 ≤ f k) (hf_sum : Summable f)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ N : ℕ, ∀ m : ℕ, ∑ j ∈ Finset.range m, f (N + j) < ε := by
  have hcauchy := Metric.cauchySeq_iff.mp hf_sum.hasSum.tendsto_sum_nat.cauchySeq (ε / 2)
    (half_pos hε)
  obtain ⟨N, hN⟩ := hcauchy
  refine ⟨N, fun m ↦ ?_⟩
  have hdist := hN (N + m) (Nat.le_add_right N m) N le_rfl
  have hsum_eq :
      (∑ k ∈ Finset.range (N + m), f k) - ∑ k ∈ Finset.range N, f k =
        ∑ j ∈ Finset.range m, f (N + j) := by
    rw [Finset.sum_range_add, add_sub_cancel_left]
  rw [Real.dist_eq, hsum_eq,
    abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hf_nn (N + j))] at hdist
  linarith

/-- **Butnariu–Reich–Zaslavski perturbation resilience for $1$-Lipschitz operators**: in a real
Banach space, every $1$-Lipschitz operator `A : X → X` is bounded perturbation resilient with
respect to any closed target set `Γ : Set X`. -/
theorem isBoundedPerturbationResilient_of_lipschitzWith_one {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] {Γ : Set X}
    (hΓ_closed : IsClosed Γ) {A : X → X} (hA : LipschitzWith 1 A) :
    IsBoundedPerturbationResilient Γ A := by
  intro hconv β v hpert y₀
  set y := perturbedIter A β v y₀
  have hsum_e : Summable (fun k ↦ ‖β k • v k‖) := hpert.summable_norm_smul
  have hcauchy : CauchySeq y := by
    rw [Metric.cauchySeq_iff]
    intro ε hε
    obtain ⟨N, hN_tail⟩ := exists_tail_sum_lt (fun _ ↦ norm_nonneg _) hsum_e
      (show (0 : ℝ) < ε / 4 by positivity)
    obtain ⟨xStar, _, hx_lim⟩ := hconv (y N)
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hx_lim (ε / 4) (by positivity)
    refine ⟨N + M, fun p hp q hq ↦ ?_⟩
    have hp_near : dist (y p) xStar < ε / 2 := by
      have hp_eq : p = N + (p - N) := (Nat.add_sub_of_le ((Nat.le_add_right N M).trans hp)).symm
      rw [hp_eq]
      have h1 := dist_perturbedIter_iterate_le hA β v y₀ N (p - N)
      have h2 := hN_tail (p - N)
      have h3 := hM (p - N) (by omega)
      linarith [dist_triangle (y (N + (p - N))) (A^[p - N] (y N)) xStar]
    have hq_near : dist (y q) xStar < ε / 2 := by
      have hq_eq : q = N + (q - N) := (Nat.add_sub_of_le ((Nat.le_add_right N M).trans hq)).symm
      rw [hq_eq]
      have h1 := dist_perturbedIter_iterate_le hA β v y₀ N (q - N)
      have h2 := hN_tail (q - N)
      have h3 := hM (q - N) (by omega)
      linarith [dist_triangle (y (N + (q - N))) (A^[q - N] (y N)) xStar]
    calc dist (y p) (y q) ≤ dist (y p) xStar + dist xStar (y q) := dist_triangle _ _ _
      _ = dist (y p) xStar + dist (y q) xStar := by rw [dist_comm xStar (y q)]
      _ < ε / 2 + ε / 2 := add_lt_add hp_near hq_near
      _ = ε := add_halves ε
  obtain ⟨yStar, hy_lim⟩ := cauchySeq_tendsto_of_complete hcauchy
  refine ⟨yStar, ?_, hy_lim⟩
  rw [Metric.mem_of_closed' hΓ_closed]
  intro ε hε
  obtain ⟨N, hN_tail⟩ := exists_tail_sum_lt (fun _ ↦ norm_nonneg _) hsum_e (half_pos hε)
  obtain ⟨xStar, hxStar_mem, hx_lim⟩ := hconv (y N)
  refine ⟨xStar, hxStar_mem, ?_⟩
  have hy_shift : Tendsto (fun m ↦ y (N + m)) atTop (𝓝 yStar) := by
    simpa [Nat.add_comm] using (tendsto_add_atTop_iff_nat N).mpr hy_lim
  have hdist_lim : Tendsto (fun m ↦ dist (y (N + m)) (A^[m] (y N))) atTop (𝓝 (dist yStar xStar)) :=
    hy_shift.dist hx_lim
  have hle : dist yStar xStar ≤ ε / 2 :=
    le_of_tendsto hdist_lim <| Eventually.of_forall fun m ↦
      (dist_perturbedIter_iterate_le hA β v y₀ N m).trans (hN_tail m).le
  linarith

/-- On any real normed space, the unperturbed halving contraction `x ↦ (2⁻¹ : ℝ) • x` converges to
`0` from every starting point `x₀`. -/
theorem tendsto_iterate_half_smul {X : Type*} [SeminormedAddCommGroup X] [NormedSpace ℝ X]
    (x₀ : X) :
    Filter.Tendsto (fun k ↦ ((fun x : X ↦ (2⁻¹ : ℝ) • x)^[k] x₀)) Filter.atTop (nhds 0) := by
  have hiter : ∀ k : ℕ, ((fun x : X ↦ (2⁻¹ : ℝ) • x)^[k] x₀) = ((2⁻¹ : ℝ) ^ k) • x₀ := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, smul_smul, pow_succ']
  simp_rw [hiter]
  have hpow : Tendsto (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  simpa using hpow.smul_const x₀

/-- On any real Banach space, the halving operator `x ↦ (2⁻¹ : ℝ) • x` is bounded perturbation
resilient with respect to `{0}`. -/
theorem isBoundedPerturbationResilient_half_smul {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X] :
    IsBoundedPerturbationResilient ({0} : Set X) (fun x : X ↦ (2⁻¹ : ℝ) • x) := by
  refine isBoundedPerturbationResilient_of_lipschitzWith_one isClosed_singleton ?_
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul,
    Real.norm_eq_abs, abs_of_nonneg (by norm_num)]
  linarith [norm_nonneg (x - y)]

/-- Sharpness witness on `ℝ`: there exists a map `A : ℝ → ℝ` whose unperturbed orbits converge to
`0` from every initial point `x₀ : ℝ` (in fact `A (A x₀) = 0`), yet `A` is *not* bounded
perturbation resilient with respect to `{0}`. -/
theorem exists_convergent_not_isBoundedPerturbationResilient :
    ∃ A : ℝ → ℝ,
      (∀ x₀ : ℝ, Filter.Tendsto (fun k ↦ A^[k] x₀) Filter.atTop (nhds 0)) ∧
        ¬ IsBoundedPerturbationResilient ({0} : Set ℝ) A := by
  classical
  let A : ℝ → ℝ := fun x ↦ if Irrational x then 1 else 0
  have hA0 : A 0 = 0 := by
    simp [A, Irrational]
  have hA1 : A 1 = 0 := by
    have hnot : ¬ Irrational (1 : ℝ) := fun h ↦ h ⟨1, by norm_num⟩
    simp [A, hnot]
  have hAA : ∀ x₀ : ℝ, A (A x₀) = 0 := fun x₀ ↦ by
    by_cases hx : Irrational x₀
    · simp [A, hx, hA1]
    · simp [A, hx, hA0]
  have hconv : ∀ x₀ : ℝ, Filter.Tendsto (fun k ↦ A^[k] x₀) Filter.atTop (nhds 0) := fun x₀ ↦ by
    have heq : ∀ m : ℕ, A^[2 + m] x₀ = 0 := fun m ↦ by
      induction m with
      | zero => exact hAA x₀
      | succ m ih => rw [Nat.add_succ, Function.iterate_succ_apply', ih, hA0]
    refine tendsto_const_nhds.congr' ?_
    refine eventually_atTop.mpr ⟨2, fun k hk ↦ ?_⟩
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    exact (heq m).symm
  refine ⟨A, hconv, fun hBPR ↦ ?_⟩
  let β : ℕ → ℝ := fun k ↦ Real.sqrt 2 * (2⁻¹ : ℝ) ^ (k + 1)
  let v : ℕ → ℝ := fun _ ↦ 1
  have hpert : IsBoundedPerturbation β v := by
    refine ⟨fun k ↦ by dsimp [β]; positivity, ?_, ?_⟩
    · have hgeom : Summable (fun k : ℕ ↦ (2⁻¹ : ℝ) ^ k) :=
        summable_geometric_of_lt_one (by norm_num) (by norm_num)
      have heq : β = fun k ↦ (Real.sqrt 2 * 2⁻¹) * (2⁻¹ : ℝ) ^ k := by
        ext k; dsimp [β]; ring
      rw [heq]
      exact hgeom.mul_left _
    · rw [isBounded_iff_forall_norm_le]
      exact ⟨1, by rintro _ ⟨_, rfl⟩; simp [v]⟩
  have hirr : ∀ (q : ℚ) (n : ℕ), Irrational ((q : ℝ) + Real.sqrt 2 * (2⁻¹ : ℝ) ^ n) := by
    intro q n ⟨r, hr⟩
    apply irrational_sqrt_two
    refine ⟨(r - q) * 2 ^ n, ?_⟩
    push_cast
    have hpow : ((2⁻¹ : ℝ) ^ n) * (2 : ℝ) ^ n = 1 := by
      rw [← mul_pow, inv_mul_cancel₀ two_ne_zero, one_pow]
    calc ((r : ℝ) - q) * (2 : ℝ) ^ n
        = ((q : ℝ) + Real.sqrt 2 * (2⁻¹ : ℝ) ^ n - q) * (2 : ℝ) ^ n := by rw [hr]
      _ = Real.sqrt 2 * (((2⁻¹ : ℝ) ^ n) * (2 : ℝ) ^ n) := by ring
      _ = Real.sqrt 2 := by rw [hpow, mul_one]
  have hA_irr : ∀ z : ℝ, Irrational z → A z = 1 := fun z hz ↦ by simp [A, hz]
  have hy_one : ∀ k : ℕ, perturbedIter A β v 0 (k + 1) = 1 := by
    intro k
    induction k with
    | zero =>
      rw [perturbedIter_succ, perturbedIter_zero]
      have h0 : (0 : ℝ) + β 0 • v 0 = ((0 : ℚ) : ℝ) + Real.sqrt 2 * (2⁻¹ : ℝ) ^ 1 := by
        simp [β, v]
      rw [h0]
      exact hA_irr _ (hirr 0 1)
    | succ k ih =>
      rw [perturbedIter_succ, ih]
      have h1 : (1 : ℝ) + β (k + 1) • v (k + 1) =
          ((1 : ℚ) : ℝ) + Real.sqrt 2 * (2⁻¹ : ℝ) ^ (k + 2) := by
        simp [β, v]
      rw [h1]
      exact hA_irr _ (hirr 1 (k + 2))
  obtain ⟨yStar, hyStar_mem, hy_lim⟩ :=
    hBPR (fun x₀ ↦ ⟨0, mem_singleton 0, hconv x₀⟩) hpert 0
  rw [mem_singleton_iff] at hyStar_mem
  subst hyStar_mem
  have hy_shift : Tendsto (fun k ↦ perturbedIter A β v 0 (k + 1)) atTop (𝓝 0) :=
    (tendsto_add_atTop_iff_nat 1).mpr hy_lim
  simp_rw [hy_one] at hy_shift
  have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hy_shift
  norm_num at h10

/-- Discontinuous piecewise-affine operator on `ℝ` mapping `x ∈ (0, 1)` to `max 0 (2 * x - 1)` and
all other real numbers to `0`. Every unperturbed orbit reaches `0` in finitely many steps, whereas
from `y₀ = 0` the summable perturbation `β k = (3 / 4) * (2⁻¹) ^ k`, `v ≡ 1` generates
`y k = 1 - (2⁻¹) ^ k → 1 ∉ {0}`. -/
noncomputable def jumpEscapeOpReal (x : ℝ) : ℝ :=
  @ite ℝ (0 < x ∧ x < 1) (Classical.propDecidable _) (max 0 (2 * x - 1)) 0

/-- Definitional unfolding of `Optimization.jumpEscapeOpReal`. -/
theorem jumpEscapeOpReal_def (x : ℝ) :
    jumpEscapeOpReal x =
      @ite ℝ (0 < x ∧ x < 1) (Classical.propDecidable _) (max 0 (2 * x - 1)) 0 :=
  rfl

private lemma jumpEscapeOpReal_zero : jumpEscapeOpReal 0 = 0 := by
  rw [jumpEscapeOpReal_def, ite_eq_right]
  rintro ⟨h0, -⟩
  exact lt_irrefl 0 h0

private lemma jumpEscapeOpReal_iterate_eq_zero_of_eq_zero {x₀ : ℝ} {K : ℕ}
    (hK : jumpEscapeOpReal^[K] x₀ = 0) : ∀ m ≥ K, jumpEscapeOpReal^[m] x₀ = 0 := by
  intro m hm
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction d with
  | zero => simpa using hK
  | succ d ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply',
      ih (Nat.le_add_right K d), jumpEscapeOpReal_zero]

private lemma jumpEscapeOpReal_iterate_dichotomy {x₀ : ℝ} (hx : 0 < x₀ ∧ x₀ < 1) :
    ∀ k : ℕ, jumpEscapeOpReal^[k] x₀ = 0 ∨
      (0 < jumpEscapeOpReal^[k] x₀ ∧ jumpEscapeOpReal^[k] x₀ < 1 ∧
        1 - jumpEscapeOpReal^[k] x₀ = (2 : ℝ) ^ k * (1 - x₀))
  | 0 => Or.inr ⟨hx.1, hx.2, by simp⟩
  | k + 1 => by
    rcases jumpEscapeOpReal_iterate_dichotomy hx k with h0 | ⟨hk0, hk1, hkeq⟩
    · exact Or.inl (by rw [Function.iterate_succ_apply', h0, jumpEscapeOpReal_zero])
    · rw [Function.iterate_succ_apply', jumpEscapeOpReal_def, ite_eq_left ⟨hk0, hk1⟩]
      by_cases hle : 2 * jumpEscapeOpReal^[k] x₀ - 1 ≤ 0
      · exact Or.inl (max_eq_left hle)
      · push Not at hle
        rw [max_eq_right hle.le]
        exact Or.inr ⟨hle, by linarith, by rw [pow_succ]; linarith⟩

private lemma jumpEscapeOpReal_unperturbed_tendsto_zero (x₀ : ℝ) :
    Tendsto (fun k ↦ jumpEscapeOpReal^[k] x₀) atTop (𝓝 0) := by
  have hex : ∃ K : ℕ, jumpEscapeOpReal^[K] x₀ = 0 := by
    by_cases hx : 0 < x₀ ∧ x₀ < 1
    · have hpow : Tendsto (fun k : ℕ ↦ (2 : ℝ) ^ k * (1 - x₀)) atTop atTop :=
        (tendsto_pow_atTop_atTop_of_one_lt one_lt_two).atTop_mul_const (sub_pos.mpr hx.2)
      obtain ⟨K, hK⟩ := ((tendsto_atTop.mp hpow) 1).exists
      rcases jumpEscapeOpReal_iterate_dichotomy hx K with h0 | ⟨hk0, -, hkeq⟩
      · exact ⟨K, h0⟩
      · linarith
    · exact ⟨1, by rw [Function.iterate_one, jumpEscapeOpReal_def, ite_eq_right hx]⟩
  obtain ⟨K, hK⟩ := hex
  exact tendsto_const_nhds.congr' ((eventually_ge_atTop K).mono fun m hm ↦
    (jumpEscapeOpReal_iterate_eq_zero_of_eq_zero hK m hm).symm)

/-- Piecewise-affine negative witness for `IsBoundedPerturbationResilient` on `ℝ`: every
unperturbed orbit of `jumpEscapeOpReal` converges to `0 ∈ ({0} : Set ℝ)`, yet `jumpEscapeOpReal`
is not bounded perturbation resilient with respect to `{0}` because the summable perturbation
`β k = (3 / 4) * (2⁻¹) ^ k`, `v ≡ 1` drives `y₀ = 0` along `y k = 1 - (2⁻¹) ^ k → 1 ∉ {0}`. -/
theorem not_isBoundedPerturbationResilient_jumpEscapeOpReal :
    (∀ x₀ : ℝ, ∃ xStar ∈ ({0} : Set ℝ),
      Tendsto (fun k ↦ jumpEscapeOpReal^[k] x₀) atTop (𝓝 xStar)) ∧
      ¬ IsBoundedPerturbationResilient ({0} : Set ℝ) jumpEscapeOpReal := by
  have hunpert : ∀ x₀ : ℝ, ∃ xStar ∈ ({0} : Set ℝ),
      Tendsto (fun k ↦ jumpEscapeOpReal^[k] x₀) atTop (𝓝 xStar) :=
    fun x₀ ↦ ⟨0, mem_singleton 0, jumpEscapeOpReal_unperturbed_tendsto_zero x₀⟩
  refine ⟨hunpert, fun hbpr ↦ ?_⟩
  let β : ℕ → ℝ := fun k ↦ (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k
  let v : ℕ → ℝ := fun _ ↦ 1
  have hpert : IsBoundedPerturbation β v := ⟨fun _ ↦ by positivity,
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left (3 / 4),
    isBounded_iff_forall_norm_le.mpr ⟨1, by rintro _ ⟨_, rfl⟩; simp [v]⟩⟩
  have horbit : ∀ k : ℕ, perturbedIter jumpEscapeOpReal β v 0 k = 1 - (2⁻¹ : ℝ) ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [perturbedIter_succ, ih]
      set z : ℝ := 1 - (2⁻¹ : ℝ) ^ k + β k • v k
      have hz_eq : z = 1 - (2⁻¹ : ℝ) ^ (k + 2) := by
        change 1 - (2⁻¹ : ℝ) ^ k + (3 / 4 : ℝ) * (2⁻¹ : ℝ) ^ k * 1 = 1 - (2⁻¹ : ℝ) ^ (k + 2)
        rw [pow_add]
        ring
      have hpow_pos : (0 : ℝ) < (2⁻¹ : ℝ) ^ (k + 2) := by positivity
      have hpow_le : (2⁻¹ : ℝ) ^ (k + 2) ≤ 1 / 4 := by
        rw [pow_add]
        nlinarith [pow_le_one₀ (a := (2⁻¹ : ℝ)) (by norm_num) (by norm_num) (n := k)]
      rw [jumpEscapeOpReal_def, ite_eq_left (by rw [hz_eq]; constructor <;> linarith),
        max_eq_right (by rw [hz_eq]; linarith), hz_eq,
        show k + 2 = (k + 1) + 1 by omega, pow_succ (2⁻¹ : ℝ) (k + 1)]
      ring
  have htend_one : Tendsto (perturbedIter jumpEscapeOpReal β v 0) atTop (𝓝 1) := by
    have h1 : Tendsto (fun k : ℕ ↦ 1 - (2⁻¹ : ℝ) ^ k) atTop (𝓝 (1 - 0)) :=
      tendsto_const_nhds.sub (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))
    rw [sub_zero] at h1
    exact h1.congr fun k ↦ (horbit k).symm
  obtain ⟨yStar, hyStar_mem, hyStar_lim⟩ := hbpr hunpert hpert 0
  linarith [mem_singleton_iff.mp hyStar_mem, tendsto_nhds_unique hyStar_lim htend_one]

/-- Existential negative witness on `ℝ` certifying that global unperturbed convergence to a
nonempty closed convex target set does not imply `IsBoundedPerturbationResilient`. -/
theorem exists_not_isBoundedPerturbationResilient_real :
    ∃ (Γ : Set ℝ) (A : ℝ → ℝ),
      Γ.Nonempty ∧ IsClosed Γ ∧ Convex ℝ Γ ∧
        (∀ x₀ : ℝ, ∃ xStar ∈ Γ, Tendsto (fun k ↦ A^[k] x₀) atTop (𝓝 xStar)) ∧
        ¬ IsBoundedPerturbationResilient Γ A :=
  ⟨{0}, jumpEscapeOpReal, singleton_nonempty 0, isClosed_singleton, convex_singleton 0,
    not_isBoundedPerturbationResilient_jumpEscapeOpReal.1,
    not_isBoundedPerturbationResilient_jumpEscapeOpReal.2⟩

end BoundedPerturbationWitnesses

end Optimization
