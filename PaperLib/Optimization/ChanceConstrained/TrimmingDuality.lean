module

public import PaperLib.Optimization.ChanceConstrained.TrimmingAmbiguity
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace

import PaperLib.Optimization.LinearProgramming.StrongDuality
import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.KantorovichRubinstein

/-!
# Support Functions and Exact Finite-LP Duality for Contextual Trimmings Sets

Reusable duality theory for trimmings-based 1-Wasserstein distributionally robust optimization over
contextual box supports:

1. **Support function and coordinate box evaluation**: `ChanceConstrained.setSupportFun` with
   `_def`, lower/upper bound characterizations (`ChanceConstrained.le_setSupportFun_of_mem`,
   `ChanceConstrained.setSupportFun_le_iff`), and closed-form coordinate box evaluations
   (`ChanceConstrained.setSupportFun_box`, `ChanceConstrained.setSupportFun_box_eq_posPart`,
   `ChanceConstrained.setSupportFun_box_eq_abs`).
2. **Exact finite-LP dual for contextual trimmings ambiguity sets**:
   `ChanceConstrained.IsTrimmingsAffineDualFeasible` and
   `ChanceConstrained.trimmingsAffineDualObj`, together with unconditional strong duality and
   simultaneous attainment
   (`ChanceConstrained.exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual`,
   `ChanceConstrained.sSup_integral_max_affine_eq_sInf_dual`) over contextual box supports
   `{zStar} × ∏ m, [l m, u m]` via a perspective finite LP and
   `LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible`.
3. **Non-vacuity and sharpness witnesses**: concrete `Fin 2 → ℝ` witnesses for box support
   evaluation and exact contextual trimmings duality with active dual multipliers.

## Main declarations

- `ChanceConstrained.setSupportFun`, `ChanceConstrained.setSupportFun_def`,
  `ChanceConstrained.le_setSupportFun_of_mem`, `ChanceConstrained.setSupportFun_le_iff`,
  `ChanceConstrained.bddAbove_dotProduct_image_box`, `ChanceConstrained.boxSupportMaximizer`,
  `ChanceConstrained.boxSupportMaximizer_def`, `ChanceConstrained.boxSupportMaximizer_apply`,
  `ChanceConstrained.boxSupportMaximizer_mem`,
  `ChanceConstrained.isGreatest_dotProduct_image_box`, `ChanceConstrained.setSupportFun_box`,
  `ChanceConstrained.dotProduct_boxSupportMaximizer_eq_setSupportFun`,
  `ChanceConstrained.setSupportFun_box_eq_posPart`, `ChanceConstrained.setSupportFun_box_eq_abs`.
- `ChanceConstrained.IsTrimmingsAffineDualFeasible`,
  `ChanceConstrained.isTrimmingsAffineDualFeasible_def`,
  `ChanceConstrained.isTrimmingsAffineDualFeasible_iff`,
  `ChanceConstrained.trimmingsAffineDualObj`, `ChanceConstrained.trimmingsAffineDualObj_def`,
  `ChanceConstrained.trimmingsAffineDualObj_apply`,
  `ChanceConstrained.exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual`,
  `ChanceConstrained.sSup_integral_max_affine_eq_sInf_dual`.
- `ChanceConstrained.setSupportFun_box_fin2_witness`,
  `ChanceConstrained.trimmings_duality_fin2_witness`.

## References

* Adrián Esteban-Pérez, Juan M. Morales, *Distributionally Robust Optimal Power Flow with
  Contextual Information*, arXiv:2109.07896 (2021) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace ChanceConstrained

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology Matrix

/-! ### 1. Support function and coordinate box evaluation -/

section SupportFunction

/-- The support function `sSup ((dotProduct a ·) '' B)` of a subset `B ⊆ (ι → ℝ)`. -/
noncomputable def setSupportFun {ι : Type*} [Fintype ι] (B : Set (ι → ℝ)) (a : ι → ℝ) : ℝ :=
  sSup ((dotProduct a ·) '' B)

/-- Definitional unfolding of `ChanceConstrained.setSupportFun`. -/
theorem setSupportFun_def {ι : Type*} [Fintype ι] (B : Set (ι → ℝ)) (a : ι → ℝ) :
    setSupportFun B a = sSup ((dotProduct a ·) '' B) := rfl

/-- Any element of `B` bounds `ChanceConstrained.setSupportFun B a` from below when bounded above.
-/
theorem le_setSupportFun_of_mem {ι : Type*} [Fintype ι] {B : Set (ι → ℝ)} {a b : ι → ℝ}
    (hbdd : BddAbove ((dotProduct a ·) '' B)) (hb : b ∈ B) :
    dotProduct a b ≤ setSupportFun B a := le_csSup hbdd ⟨b, hb, rfl⟩

/-- Characterization of `ChanceConstrained.setSupportFun B a ≤ r` for nonempty `B` with bounded
image. -/
theorem setSupportFun_le_iff {ι : Type*} [Fintype ι] {B : Set (ι → ℝ)} (hB : B.Nonempty)
    {a : ι → ℝ} (hbdd : BddAbove ((dotProduct a ·) '' B)) {r : ℝ} :
    setSupportFun B a ≤ r ↔ ∀ b ∈ B, dotProduct a b ≤ r := by
  rw [setSupportFun_def, csSup_le_iff hbdd (hB.image _)]
  exact ⟨fun h b hb ↦ h _ ⟨b, hb, rfl⟩, fun h _ ⟨b, hb, hy⟩ ↦ hy ▸ h b hb⟩

/-- Boundedness of `(dotProduct a ·) '' (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m))`. -/
theorem bddAbove_dotProduct_image_box {ι : Type*} [Fintype ι] (l u a : ι → ℝ) :
    BddAbove ((dotProduct a ·) '' (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m))) := by
  refine ⟨∑ m : ι, max (a m * l m) (a m * u m), fun _ ⟨b, hb, hy⟩ ↦ hy ▸
    Finset.sum_le_sum fun m _ ↦ ?_⟩
  rcases le_total 0 (a m) with ha | ha
  · exact (mul_le_mul_of_nonneg_left (hb m (Set.mem_univ m)).2 ha).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (hb m (Set.mem_univ m)).1 ha).trans (le_max_left _ _)

/-- Canonical coordinatewise maximizer `b^*` of `dotProduct a ·` over the coordinate box
`∏ m, [l m, u m]`, given by `u m` when `0 ≤ a m` and `l m` when `a m < 0`. -/
noncomputable def boxSupportMaximizer {ι : Type*} (l u a : ι → ℝ) (m : ι) : ℝ :=
  if 0 ≤ a m then u m else l m

/-- Definitional unfolding of `ChanceConstrained.boxSupportMaximizer`. -/
theorem boxSupportMaximizer_def {ι : Type*} (l u a : ι → ℝ) :
    boxSupportMaximizer l u a = fun m ↦ if 0 ≤ a m then u m else l m := rfl

/-- Coordinatewise evaluation of `ChanceConstrained.boxSupportMaximizer`. -/
@[simp, grind =]
theorem boxSupportMaximizer_apply {ι : Type*} (l u a : ι → ℝ) (m : ι) :
    boxSupportMaximizer l u a m = if 0 ≤ a m then u m else l m := rfl

/-- Whenever `∀ m, l m ≤ u m`, `ChanceConstrained.boxSupportMaximizer l u a` belongs to the
coordinate box `∏ m, [l m, u m]`. -/
theorem boxSupportMaximizer_mem {ι : Type*} {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m) (a : ι → ℝ) :
    boxSupportMaximizer l u a ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m) := fun m _ ↦ by
  rw [boxSupportMaximizer_apply]
  split_ifs <;> [exact ⟨hlu m, le_rfl⟩; exact ⟨le_rfl, hlu m⟩]

/-- Attainment of the supremum of `dotProduct a ·` over `∏ m, [l m, u m]` at
`ChanceConstrained.boxSupportMaximizer l u a`. -/
theorem isGreatest_dotProduct_image_box {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ m, l m ≤ u m) (a : ι → ℝ) :
    IsGreatest ((dotProduct a ·) '' (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)))
      (∑ m : ι, max (a m * l m) (a m * u m)) := by
  have hbStar_dot : dotProduct a (boxSupportMaximizer l u a) =
      ∑ m : ι, max (a m * l m) (a m * u m) :=
    Finset.sum_congr rfl fun m _ ↦ by
      rw [boxSupportMaximizer_apply]; split_ifs with ha
      · rw [max_eq_right (mul_le_mul_of_nonneg_left (hlu m) ha)]
      · push Not at ha; rw [max_eq_left (mul_le_mul_of_nonpos_left (hlu m) ha.le)]
  refine ⟨⟨boxSupportMaximizer l u a, boxSupportMaximizer_mem hlu a, hbStar_dot⟩,
    fun _ ⟨b, hb, hy⟩ ↦ hy ▸ Finset.sum_le_sum fun m _ ↦ ?_⟩
  rcases le_total 0 (a m) with ha | ha
  · exact (mul_le_mul_of_nonneg_left (hb m (Set.mem_univ m)).2 ha).trans (le_max_right _ _)
  · exact (mul_le_mul_of_nonpos_left (hb m (Set.mem_univ m)).1 ha).trans (le_max_left _ _)

/-- Closed-form support function of a nonempty coordinate box `∏ m, [l m, u m]`. -/
theorem setSupportFun_box {ι : Type*} [Fintype ι] {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a : ι → ℝ) :
    setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) a =
      ∑ m : ι, max (a m * l m) (a m * u m) :=
  (isGreatest_dotProduct_image_box hlu a).csSup_eq

/-- `ChanceConstrained.boxSupportMaximizer l u a` attains the support function value
`ChanceConstrained.setSupportFun (∏ m, [l m, u m]) a`. -/
theorem dotProduct_boxSupportMaximizer_eq_setSupportFun {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ m, l m ≤ u m) (a : ι → ℝ) :
    dotProduct a (boxSupportMaximizer l u a) =
      setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) a := by
  rw [setSupportFun_box hlu a]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [boxSupportMaximizer_apply]; split_ifs with ha
  · rw [max_eq_right (mul_le_mul_of_nonneg_left (hlu m) ha)]
  · push Not at ha; rw [max_eq_left (mul_le_mul_of_nonpos_left (hlu m) ha.le)]

/-- Positive/negative-part formula for the support function of a coordinate box `∏ m, [l m, u m]`.
-/
theorem setSupportFun_box_eq_posPart {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ m, l m ≤ u m) (a : ι → ℝ) :
    setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) a =
      ∑ m : ι, (u m * max (a m) 0 - l m * max (-a m) 0) := by
  rw [setSupportFun_box hlu a]; exact Finset.sum_congr rfl fun m _ ↦ by
    rcases le_total 0 (a m) with ha | ha
    · rw [max_eq_right (mul_le_mul_of_nonneg_left (hlu m) ha), max_eq_left ha,
        max_eq_right (by linarith : -a m ≤ 0)]; ring
    · rw [max_eq_left (mul_le_mul_of_nonpos_left (hlu m) ha), max_eq_right ha,
        max_eq_left (by linarith : 0 ≤ -a m)]; ring

/-- Center-radius absolute-value formula for the support function of a coordinate box. -/
theorem setSupportFun_box_eq_abs {ι : Type*} [Fintype ι] {l u : ι → ℝ}
    (hlu : ∀ m, l m ≤ u m) (a : ι → ℝ) :
    setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) a =
      ∑ m : ι, ((l m + u m) / 2 * a m + (u m - l m) / 2 * |a m|) := by
  rw [setSupportFun_box hlu a]; exact Finset.sum_congr rfl fun m _ ↦ by
    rcases le_total 0 (a m) with ha | ha
    · rw [max_eq_right (mul_le_mul_of_nonneg_left (hlu m) ha), abs_of_nonneg ha]; ring
    · rw [max_eq_left (mul_le_mul_of_nonpos_left (hlu m) ha), abs_of_nonpos ha]; ring

end SupportFunction

/-! ### 2. Exact finite-LP dual for contextual trimmings ambiguity sets -/

section TrimmingsAffineDuality

/-- Dual feasibility for the finite-LP dual of worst-case piecewise-affine expectation over the
contextual trimmings-based 1-Wasserstein ambiguity set supported on `{zStar} × ∏ m, [l m, u m]`. -/
def IsTrimmingsAffineDualFeasible {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι] {N : ℕ}
    (zStar : Z) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (l u : ι → ℝ)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) (lam θ : ℝ) (μ : Fin N → ℝ)
    (γ v : Fin N → κ → ι → ℝ) : Prop :=
  0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧
    (∀ i k, a₂ k + setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) (v i k) -
        dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) ≤
      μ i + θ + lam * dist zStar (ξ i).fst) ∧
    (∀ i k, γ i k - v i k = -a₁ k) ∧ (∀ i k, ‖WithLp.toLp ⊤ (γ i k)‖ ≤ lam)

/-- Definitional unfolding of `ChanceConstrained.IsTrimmingsAffineDualFeasible`. -/
theorem isTrimmingsAffineDualFeasible_def {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι]
    {N : ℕ} (zStar : Z) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (l u : ι → ℝ)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) (lam θ : ℝ) (μ : Fin N → ℝ) (γ v : Fin N → κ → ι → ℝ) :
    IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v =
      (0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧
        (∀ i k, a₂ k + setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) (v i k) -
            dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) ≤
          μ i + θ + lam * dist zStar (ξ i).fst) ∧
        (∀ i k, γ i k - v i k = -a₁ k) ∧ (∀ i k, ‖WithLp.toLp ⊤ (γ i k)‖ ≤ lam)) := rfl

/-- Characterization of `ChanceConstrained.IsTrimmingsAffineDualFeasible`. -/
@[simp, grind =]
theorem isTrimmingsAffineDualFeasible_iff {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι]
    {N : ℕ} {zStar : Z} {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {l u : ι → ℝ}
    {a₁ : κ → ι → ℝ} {a₂ : κ → ℝ} {lam θ : ℝ} {μ : Fin N → ℝ} {γ v : Fin N → κ → ι → ℝ} :
    IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v ↔
      0 ≤ lam ∧ (∀ i, 0 ≤ μ i) ∧
        (∀ i k, a₂ k + setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) (v i k) -
            dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) ≤
          μ i + θ + lam * dist zStar (ξ i).fst) ∧
        (∀ i k, γ i k - v i k = -a₁ k) ∧ (∀ i k, ‖WithLp.toLp ⊤ (γ i k)‖ ≤ lam) := Iff.rfl

section Projections
variable {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι] {N : ℕ} {zStar : Z}
  {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {l u : ι → ℝ}
  {a₁ : κ → ι → ℝ} {a₂ : κ → ℝ} {lam θ : ℝ} {μ : Fin N → ℝ} {γ v : Fin N → κ → ι → ℝ}

/-- Dual Wasserstein multiplier `lam` is nonnegative. -/
theorem IsTrimmingsAffineDualFeasible.lam_nonneg
    (h : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) : 0 ≤ lam := h.1

/-- Dual trimming multipliers `μ i` are nonnegative. -/
theorem IsTrimmingsAffineDualFeasible.mu_nonneg
    (h : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) (i : Fin N) : 0 ≤ μ i :=
  h.2.1 i

/-- Dual epigraph inequality for sample `i` and piece `k`. -/
theorem IsTrimmingsAffineDualFeasible.epigraph_le
    (h : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) (i : Fin N) (k : κ) :
    a₂ k + setSupportFun (Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)) (v i k) -
        dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) ≤
      μ i + θ + lam * dist zStar (ξ i).fst := h.2.2.1 i k

/-- Dual gradient balance `γ i k - v i k = -a₁ k`. -/
theorem IsTrimmingsAffineDualFeasible.sub_eq
    (h : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) (i : Fin N) (k : κ) :
    γ i k - v i k = -a₁ k := h.2.2.2.1 i k

/-- Dual `ℓ∞` norm constraint `‖WithLp.toLp ⊤ (γ i k)‖ ≤ lam`. -/
theorem IsTrimmingsAffineDualFeasible.norm_le
    (h : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) (i : Fin N) (k : κ) :
    ‖WithLp.toLp ⊤ (γ i k)‖ ≤ lam := h.2.2.2.2 i k
end Projections

/-- Objective value `lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i` of the finite-LP dual. -/
noncomputable def trimmingsAffineDualObj (N : ℕ) (α ρ lam θ : ℝ) (μ : Fin N → ℝ) : ℝ :=
  lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i

/-- Definitional unfolding of `ChanceConstrained.trimmingsAffineDualObj`. -/
theorem trimmingsAffineDualObj_def (N : ℕ) (α ρ lam θ : ℝ) (μ : Fin N → ℝ) :
    trimmingsAffineDualObj N α ρ lam θ μ = lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i := rfl

/-- Evaluation of `ChanceConstrained.trimmingsAffineDualObj`. -/
@[simp, grind =]
theorem trimmingsAffineDualObj_apply (N : ℕ) (α ρ lam θ : ℝ) (μ : Fin N → ℝ) :
    trimmingsAffineDualObj N α ρ lam θ μ = lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i := rfl

section ContextualDualityProof

private lemma continuous_piLp_ofLp {ι : Type*} :
    Continuous (WithLp.ofLp : PiLp 1 (fun _ : ι ↦ ℝ) → (ι → ℝ)) :=
  (PiLp.homeomorph 1 (fun _ : ι ↦ ℝ)).continuous

private lemma continuous_withLp_fst {Z ι : Type*} [TopologicalSpace Z] :
    Continuous (WithLp.fst : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → Z) :=
  WithLp.continuous_fst 1 Z (PiLp 1 (fun _ : ι ↦ ℝ))

private lemma continuous_withLp_snd {Z ι : Type*} [TopologicalSpace Z] :
    Continuous (WithLp.snd : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) → PiLp 1 (fun _ : ι ↦ ℝ)) :=
  WithLp.continuous_snd 1 Z (PiLp 1 (fun _ : ι ↦ ℝ))

private lemma continuous_finset_sup'_apply {X κ : Type*} [TopologicalSpace X] {s : Finset κ}
    (hs : s.Nonempty) {f : κ → X → ℝ} (hf : ∀ k ∈ s, Continuous (f k)) :
    Continuous (fun x ↦ s.sup' hs (fun k ↦ f k x)) := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton k => simpa using hf k (Finset.mem_singleton_self k)
  | cons k t _ ht ih =>
    have heq : (fun x ↦ (Finset.cons k t ‹_›).sup' (Finset.cons_nonempty _) (fun j ↦ f j x)) =
        fun x ↦ max (f k x) (t.sup' ht (fun j ↦ f j x)) := by ext x; exact Finset.sup'_cons ht _
    rw [heq]; exact (hf k (Finset.mem_cons_self k t)).max
      (ih fun j hj ↦ hf j (Finset.mem_cons_of_mem hj))

/-- Measurability of the contextual box support `{zStar} × ∏ m, [l m, u m]`. -/
theorem measurableSet_contextualBoxSupport {Z ι : Type*} [TopologicalSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [MeasurableSingletonClass Z]
    [Finite ι] (zStar : Z) (l u : ι → ℝ) :
    MeasurableSet {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} := by
  let _ := Fintype.ofFinite ι
  exact ((measurableSet_singleton zStar).preimage
      (continuous_withLp_fst (Z := Z) (ι := ι)).measurable).inter
    ((isClosed_set_pi fun _ _ ↦ isClosed_Icc).measurableSet.preimage
      ((continuous_piLp_ofLp (ι := ι)).comp (continuous_withLp_snd (Z := Z) (ι := ι))).measurable)

private noncomputable def projContextualBox {Z ι : Type*} (zStar : Z) (l u : ι → ℝ)
    (y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) :=
  WithLp.toLp 1 (zStar, WithLp.toLp 1 fun m ↦ max (l m) (min (u m) (WithLp.ofLp y.snd m)))

private lemma projContextualBox_mem {Z ι : Type*} (zStar : Z) {l u : ι → ℝ}
    (hlu : ∀ m, l m ≤ u m) (y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :
    projContextualBox zStar l u y ∈ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} :=
  ⟨rfl, fun m _ ↦ ⟨le_max_left _ _, max_le (hlu m) (min_le_left _ _)⟩⟩

private lemma abs_sub_clamp_le {a b l u : ℝ} (hlu : l ≤ u) (hbl : l ≤ b) (hbu : b ≤ u) :
    |a - max l (min u a)| ≤ |a - b| := by
  rcases le_total a l with hal | hal
  · rw [min_eq_right (hal.trans hlu), max_eq_left hal, abs_of_nonpos (sub_nonpos.mpr hal),
      abs_of_nonpos (sub_nonpos.mpr (hal.trans hbl))]; linarith
  · rcases le_total a u with hau | hau
    · rw [min_eq_right hau, max_eq_right hal, sub_self, abs_zero]; exact abs_nonneg _
    · rw [min_eq_left hau, max_eq_right hlu, abs_of_nonneg (sub_nonneg.mpr hau),
        abs_of_nonneg (sub_nonneg.mpr (hbu.trans hau))]; linarith

/-- Explicit `ℓ₁`-product distance formula on `WithLp 1 (Z × PiLp 1 (ι → ℝ))`. -/
theorem dist_l1_prod_piLp {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    (x y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :
    dist x y = dist x.fst y.fst + ∑ m : ι, |WithLp.ofLp x.snd m - WithLp.ofLp y.snd m| := by
  rw [WithLp.prod_dist_eq_add (p := 1) (by norm_num) x y, ENNReal.toReal_one, Real.rpow_one,
    div_one, Real.rpow_one, dist_eq_norm, PiLp.norm_eq_of_L1]; simp [Real.norm_eq_abs]

private lemma dist_projContextualBox_eq_infDist {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι]
    (zStar : Z) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :
    dist y (projContextualBox zStar l u y) =
      Metric.infDist y {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
        x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} := by
  refine le_antisymm ?_ (Metric.infDist_le_dist_of_mem (projContextualBox_mem zStar hlu y))
  refine (Metric.le_infDist ⟨projContextualBox zStar l u y, projContextualBox_mem zStar hlu y⟩).mpr
    fun x hx ↦ ?_
  rw [dist_l1_prod_piLp, dist_l1_prod_piLp]
  exact add_le_add (by simp [projContextualBox, hx.1]) (Finset.sum_le_sum fun m _ ↦
    abs_sub_clamp_le (hlu m) (hx.2 m (Set.mem_univ m)).1 (hx.2 m (Set.mem_univ m)).2)

/-- Closed-form minimum transportation budget `minTransportBudgetFormula` for contextual box
supports `{zStar} × ∏ m, [l m, u m]` on any Borel second-countable pseudometric space `Z` with
measurable singletons. -/
theorem minTransportBudget_contextualBox_eq_formula {Z ι : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [MeasurableSingletonClass Z]
    [Fintype ι] {N : ℕ} (hN : 0 < N) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m) :
    minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} =
      minTransportBudgetFormula α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
        x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} := by
  let Ξ := WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))
  let S : Set Ξ :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S; let σ := Tuple.sort d
  let b : Fin N → ℝ := fun i ↦ minTransportWeights N α (σ.symm i)
  have hw := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
  have hb : IsEmpiricalTrimmingWeights α b := ⟨fun _ ↦ ⟨hw.nonneg _, hw.le_bound _⟩,
    (Equiv.sum_comp σ.symm (minTransportWeights N α)).trans hw.sum_eq_one⟩
  let y : Fin N → Ξ := fun i ↦ projContextualBox zStar l u (ξ i); let Q := finiteProbMeasure y b
  have hQS : Q Sᶜ = 0 := by
    rw [finiteProbMeasure_apply y b (measurableSet_contextualBoxSupport zStar l u).compl]
    exact Finset.sum_eq_zero fun i _ ↦ by
      have hm := Set.notMem_compl_iff.mpr (projContextualBox_mem zStar hlu (ξ i))
      rw [Set.indicator_of_notMem hm, mul_zero]
  have hW_mem : TauCeti.wassersteinEDist 1 (finiteProbMeasure ξ b) Q ≤
      ENNReal.ofReal (minTransportBudgetFormula α ξ S) := by
    let W : Fin N → Fin N → ℝ := fun i j ↦ if i = j then b i else 0
    refine (TauCeti.wassersteinEDist_le
      (isCoupling_discreteCouplingMeasure ξ y (isDiscreteCoupling_diag hb.nonneg)) 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    simp_rw [eNorm_eq_self]
    rw [lintegral_discreteCouplingMeasure_of_measurable ξ y W measurable_edist]
    have hdiag : ∀ i : Fin N, ∑ j : Fin N, ENNReal.ofReal (W i j) * edist (ξ i) (y j) =
        ENNReal.ofReal (b i * d i) := fun i ↦ by
      rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
      · simp only [W, ↓reduceIte, edist_dist]
        rw [dist_projContextualBox_eq_infDist zStar hlu (ξ i), ← ENNReal.ofReal_mul (hb.nonneg i)]
      · intro j _ hji; simp [W, hji.symm]
    rw [Finset.sum_congr rfl fun i _ ↦ hdiag i,
      ← ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (hb.nonneg i) Metric.infDist_nonneg,
      minTransportBudgetFormula_def]
    exact le_of_eq (congrArg ENNReal.ofReal ((Equiv.sum_comp σ fun i ↦ b i * d i).symm.trans
      (Finset.sum_congr rfl fun k _ ↦ by simp [b, d, σ])))
  rw [minTransportBudget_def]
  refine le_antisymm (csInf_le ⟨0, fun _ hr ↦ hr.1⟩ ⟨minTransportBudgetFormula_nonneg α ξ S,
      finiteProbMeasure ξ b, ⟨b, hb, rfl⟩, Q,
      isProbabilityMeasure_finiteProbMeasure y hb.isWeightVec, hQS, hW_mem⟩)
    (le_csInf ⟨_, minTransportBudgetFormula_nonneg α ξ S, finiteProbMeasure ξ b, ⟨b, hb, rfl⟩, Q,
      isProbabilityMeasure_finiteProbMeasure y hb.isWeightVec, hQS, hW_mem⟩ ?_)
  rintro r ⟨hr0, _B', ⟨b', hb', rfl⟩, Q', _hQ', hQ'S, hW'⟩
  let f : Ξ → ℝ := fun z ↦ Metric.infDist z S
  have hf_lip : LipschitzWith 1 f := Metric.lipschitz_infDist_pt S
  have hfm : StronglyMeasurable f := hf_lip.continuous.measurable.stronglyMeasurable
  have hint_d : ∀ i, Integrable f (ENNReal.ofReal (b' i) • Measure.dirac (ξ i)) := fun i ↦
    (integrable_dirac' hfm (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hQ'_ae : f =ᵐ[Q'] 0 := by
    filter_upwards [mem_ae_iff.mpr hQ'S] with z hz; exact Metric.infDist_zero_of_mem hz
  have hKR := (TauCeti.ofReal_integral_sub_integral_le_wassersteinEDist_one hf_lip
    (by rw [finiteProbMeasure_def]; exact integrable_finsetSum_measure.mpr fun i _ ↦ hint_d i)
    ((integrable_zero _ ℝ Q').congr hQ'_ae.symm)).trans hW'
  have hB'_eq : ∫ z, f z ∂finiteProbMeasure ξ b' = ∑ i : Fin N, b' i * f (ξ i) := by
    rw [finiteProbMeasure_def, integral_finsetSum_measure fun i _ ↦ hint_d i]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, integral_dirac' f _ hfm, ENNReal.toReal_ofReal (hb'.nonneg i),
        smul_eq_mul]
  rw [hB'_eq, integral_congr_ae hQ'_ae] at hKR; simp only [Pi.zero_apply, integral_zero] at hKR
  rw [sub_zero] at hKR; exact (minTransportBudgetFormula_le_sum_mul_infDist ξ S hb').trans
    ((ENNReal.ofReal_le_ofReal_iff hr0).mp hKR)

private lemma continuous_max_affine {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι] [Fintype κ]
    [Nonempty κ] (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) :
    Continuous (fun x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) :=
  continuous_finset_sup'_apply Finset.univ_nonempty fun _k _ ↦
    (continuous_finsetSum Finset.univ fun m _ ↦ continuous_const.mul
      ((continuous_apply m).comp (continuous_piLp_ofLp.comp continuous_withLp_snd))).add
      continuous_const

private lemma integrable_max_affine_of_mem_ball {Z ι κ : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [Fintype ι] [Fintype κ]
    [Nonempty κ] {N : ℕ} {α ρ : ℝ} (zStar : Z)
    {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {l u : ι → ℝ} (a₁ : κ → ι → ℝ)
    (a₂ : κ → ℝ) {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    (hQ : Q ∈ trimmingsWassersteinBall α {x | x.fst = zStar ∧
      WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ξ ρ) :
    Integrable (fun x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k)
      Q := by
  have hQ_prob := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦
    (∑ m : ι, |a₁ k m| * max |l m| |u m|) + |a₂ k|
  refine Integrable.of_bound (continuous_max_affine a₁ a₂).measurable.aestronglyMeasurable M ?_
  filter_upwards [mem_ae_iff.mpr (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1] with x hx
  have hbound : ∀ k : κ, |dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k| ≤ M := fun k ↦ by
    have hdot : |dotProduct (a₁ k) (WithLp.ofLp x.snd)| ≤ ∑ m : ι, |a₁ k m| * max |l m| |u m| :=
      (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun m _ ↦ by
        rw [abs_mul]; refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        have hxm := hx.2 m (Set.mem_univ m)
        exact abs_le.mpr ⟨by linarith [hxm.1, neg_abs_le (l m), le_max_left |l m| |u m|],
          hxm.2.trans ((le_abs_self _).trans (le_max_right |l m| |u m|))⟩)
    exact (abs_add_le _ _).trans ((add_le_add hdot le_rfl).trans
      (Finset.le_sup' (fun k' ↦ (∑ m : ι, |a₁ k' m| * max |l m| |u m|) + |a₂ k'|)
        (Finset.mem_univ k)))
  rw [Real.norm_eq_abs, abs_le]; obtain ⟨k₀⟩ := ‹Nonempty κ›
  exact ⟨(abs_le.mp (hbound k₀)).1.trans (Finset.le_sup'
    (fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) (Finset.mem_univ k₀)),
    Finset.sup'_le _ _ fun k _ ↦ (le_abs_self _).trans (hbound k)⟩

private noncomputable def activeSet {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι] {N : ℕ}
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    (y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) : Finset (Fin N) :=
  @Finset.filter (Fin N) (fun i ↦ dist y (ξ i) ≤ 0) (Classical.decPred _) Finset.univ

private noncomputable def activeInfShift {Z ι : Type*} [PseudoMetricSpace Z] [Fintype ι] {N : ℕ}
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (μ : Fin N → ℝ) (θ : ℝ)
    (y : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) : ℝ :=
  @dite ℝ (activeSet ξ y).Nonempty (Classical.propDecidable _)
    (fun h ↦ (activeSet ξ y).inf' h μ + θ) (fun _ ↦ 0)

private lemma measurable_activeInfShift {Z ι : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Fintype ι] {N : ℕ}
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (μ : Fin N → ℝ) (θ : ℝ) :
    Measurable (activeInfShift ξ μ θ) := by
  classical
  have heq : activeInfShift ξ μ θ =
      fun y ↦ ∑ s : Finset (Fin N), {y | activeSet ξ y = s}.indicator
        (fun _ ↦ if h : s.Nonempty then s.inf' h μ + θ else 0) y := by
    ext y; rw [Finset.sum_eq_single (activeSet ξ y)]
    · simp only [activeInfShift]; split_ifs with hs <;> simp
    · intro s _ hs; rw [Set.indicator_of_notMem (by simp [Ne.symm hs])]
    · intro h; exact (h (Finset.mem_univ _)).elim
  rw [heq]; refine Finset.measurable_sum Finset.univ fun s _ ↦ measurable_const.indicator ?_
  have hset : {y | activeSet ξ y = s} = (⋂ i ∈ s, {y | dist y (ξ i) ≤ 0}) ∩
      (⋂ i ∈ Finset.univ \ s, {y | 0 < dist y (ξ i)}) := by
    ext y; simp only [activeSet, Finset.ext_iff, Finset.mem_filter, Finset.mem_univ, true_and,
      Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Finset.mem_sdiff]
    exact ⟨fun h ↦ ⟨fun i hi ↦ (h i).mpr hi, fun i hi ↦ not_le.mp fun hle ↦ hi ((h i).mp hle)⟩,
      fun ⟨h1, h2⟩ i ↦ ⟨fun hle ↦ by_contra fun his ↦ (h2 i his).not_ge hle, h1 i⟩⟩
  rw [hset]; exact (MeasurableSet.biInter s.countable_toSet fun _ _ ↦
    Metric.isClosed_closedBall.measurableSet).inter (MeasurableSet.biInter
      (Finset.univ \ s).countable_toSet fun _ _ ↦
        (isOpen_lt continuous_const (continuous_id.dist continuous_const)).measurableSet)

private lemma pt_ineq_trimmings {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι] [Fintype κ]
    [Nonempty κ] {N : ℕ} (zStar : Z) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))
    (l u : ι → ℝ) (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) {lam θ : ℝ} {μ : Fin N → ℝ}
    {γ v : Fin N → κ → ι → ℝ}
    (hdual : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v)
    {y x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))}
    (hy : y ∈ ⋃ i : Fin N, Metric.closedBall (ξ i) 0)
    (hx : x ∈ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}) :
    Finset.univ.sup' Finset.univ_nonempty (fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ≤
      activeInfShift ξ μ θ y + lam * dist y x := by
  have hne : (activeSet ξ y).Nonempty := by
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hy
    exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, Metric.mem_closedBall.mp hi⟩⟩
  obtain ⟨i₀, hi₀_mem, hi₀_eq⟩ := (activeSet ξ y).exists_mem_eq_inf' hne μ
  have hψy : activeInfShift ξ μ θ y = μ i₀ + θ := by
    dsimp only [activeInfShift]; rw [dite_eq_left_of_eq_true (eq_true hne)]
    exact congrArg (· + θ) hi₀_eq
  have hdist0 : dist y (ξ i₀) ≤ 0 := (Finset.mem_filter.mp hi₀_mem).2
  rw [dist_l1_prod_piLp] at hdist0
  have hfst0 : dist y.fst (ξ i₀).fst = 0 := le_antisymm
    (le_trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)) hdist0)
    dist_nonneg
  have hy_snd : WithLp.ofLp y.snd = WithLp.ofLp (ξ i₀).snd := by
    have hsum0 : ∑ m : ι, |WithLp.ofLp y.snd m - WithLp.ofLp (ξ i₀).snd m| ≤ 0 := by
      linarith [dist_nonneg (x := y.fst) (y := (ξ i₀).fst)]
    ext m; exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm
      ((Finset.single_le_sum (f := fun m : ι ↦ |WithLp.ofLp y.snd m - WithLp.ofLp (ξ i₀).snd m|)
        (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ m)).trans hsum0) (abs_nonneg _)))
  have hdz : dist zStar (ξ i₀).fst ≤ dist y.fst x.fst := by
    rw [← hx.1, dist_comm y.fst x.fst]
    exact (dist_triangle x.fst y.fst (ξ i₀).fst).trans_eq (by rw [hfst0, add_zero, dist_comm])
  refine Finset.sup'_le _ _ fun k _ ↦ ?_
  have ha1_eq : a₁ k = v i₀ k - γ i₀ k := by
    simpa [neg_sub] using (congrArg Neg.neg (hdual.sub_eq i₀ k)).symm
  have hsplit : dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k =
      a₂ k + dotProduct (v i₀ k) (WithLp.ofLp x.snd) -
        dotProduct (γ i₀ k) (WithLp.ofLp (ξ i₀).snd) -
        dotProduct (γ i₀ k) (WithLp.ofLp x.snd - WithLp.ofLp y.snd) := by
    rw [ha1_eq, sub_dotProduct, dotProduct_sub, hy_snd]; ring
  have hsupp := le_setSupportFun_of_mem (bddAbove_dotProduct_image_box l u (v i₀ k)) hx.2
  have hepi := hdual.epigraph_le i₀ k
  have hholder : -dotProduct (γ i₀ k) (WithLp.ofLp x.snd - WithLp.ofLp y.snd) ≤
      lam * ∑ m : ι, |WithLp.ofLp y.snd m - WithLp.ofLp x.snd m| := by
    refine (neg_le_abs _).trans ?_; rw [← abs_neg, ← dotProduct_neg]
    have h := abs_dotProduct_le_piLp_norm_mul ⊤ 1 (γ i₀ k)
      (-(WithLp.ofLp x.snd - WithLp.ofLp y.snd))
    have hnorm_l1 : ‖WithLp.toLp 1 (-(WithLp.ofLp x.snd - WithLp.ofLp y.snd))‖ =
        ∑ m : ι, |WithLp.ofLp y.snd m - WithLp.ofLp x.snd m| := by
      rw [PiLp.norm_eq_of_L1]
      exact Finset.sum_congr rfl fun m _ ↦ by simp [Real.norm_eq_abs, neg_sub]
    rw [hnorm_l1] at h; exact h.trans (mul_le_mul_of_nonneg_right (hdual.norm_le i₀ k)
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hlam_dz := mul_le_mul_of_nonneg_left hdz hdual.lam_nonneg
  rw [hsplit, hψy, dist_l1_prod_piLp y x, mul_add]; linarith

private lemma integral_activeInfShift_le {Z ι : Type*} [PseudoMetricSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] [Fintype ι] {N : ℕ} {α : ℝ}
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {b : Fin N → ℝ}
    (hb : IsEmpiricalTrimmingWeights α b) {μ : Fin N → ℝ} (hμ : ∀ i, 0 ≤ μ i) (θ : ℝ) :
    ∫ y, activeInfShift ξ μ θ y ∂finiteProbMeasure ξ b ≤ θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i := by
  have hψm : Measurable (activeInfShift ξ μ θ) := measurable_activeInfShift ξ μ θ
  rw [finiteProbMeasure_def, integral_finsetSum_measure (fun _ _ ↦
    (integrable_dirac' hψm.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top)]
  have hB_eq : ∑ i : Fin N, ∫ y, activeInfShift ξ μ θ y ∂(ENNReal.ofReal (b i) •
      Measure.dirac (ξ i)) = ∑ i : Fin N, b i * activeInfShift ξ μ θ (ξ i) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [integral_smul_measure, integral_dirac' _ _ hψm.stronglyMeasurable,
        ENNReal.toReal_ofReal (hb.nonneg i), smul_eq_mul]
  rw [hB_eq]; refine (Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_left (by
    have hi : i ∈ activeSet ξ (ξ i) := Finset.mem_filter.mpr ⟨Finset.mem_univ i, by simp⟩
    dsimp only [activeInfShift]; rw [dite_eq_left_of_eq_true (eq_true ⟨i, hi⟩)]
    exact add_le_add (Finset.inf'_le μ hi) le_rfl) (hb.nonneg i)).trans ?_
  simp_rw [mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hb.sum_eq_one, one_mul]
  rw [add_comm _ θ, add_le_add_iff_left, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right (hb.le_bound i) (hμ i)

private lemma integral_mono_coupling_trimmings {Z ι κ : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [Fintype ι] [Fintype κ]
    [Nonempty κ] {N : ℕ} (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (l u : ι → ℝ)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) {lam θ : ℝ} {μ : Fin N → ℝ} {γ v : Fin N → κ → ι → ℝ}
    (hdual : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v)
    {b : Fin N → ℝ} {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    {π : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
      WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    (hmp1 : MeasurePreserving Prod.fst π (finiteProbMeasure ξ b))
    (hmp2 : MeasurePreserving Prod.snd π Q)
    (hφ_int : Integrable (fun x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) Q)
    (hψ_int : Integrable (activeInfShift ξ μ θ) (finiteProbMeasure ξ b))
    (hd_int : Integrable (fun p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
      WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦ dist p.1 p.2) π)
    (hBC : finiteProbMeasure ξ b (⋃ i : Fin N, Metric.closedBall (ξ i) 0)ᶜ = 0)
    (hQS : Q {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}ᶜ = 0) :
    ∫ p, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp p.2.snd) + a₂ k) ∂π ≤
      ∫ p, (activeInfShift ξ μ θ p.1 + lam * dist p.1 p.2) ∂π := by
  refine integral_mono_ae (hmp2.integrable_comp_of_integrable hφ_int)
    ((hmp1.integrable_comp_of_integrable hψ_int).add (hd_int.const_mul lam)) ?_
  filter_upwards [hmp1.quasiMeasurePreserving.ae (mem_ae_iff.mpr hBC),
    hmp2.quasiMeasurePreserving.ae (mem_ae_iff.mpr hQS)] with p hp1 hp2
  exact pt_ineq_trimmings zStar ξ l u a₁ a₂ hdual hp1 hp2

private lemma integral_max_affine_le_trimmingsAffineDualObj {Z ι κ : Type*} [PseudoMetricSpace Z]
    [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z] [Fintype ι] [Fintype κ]
    [Nonempty κ] {N : ℕ} {α ρ : ℝ} (zStar : Z)
    {ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))} {l u : ι → ℝ} (a₁ : κ → ι → ℝ)
    (a₂ : κ → ℝ) {Q : Measure (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)))}
    (hQ : Q ∈ trimmingsWassersteinBall α {x | x.fst = zStar ∧
      WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ξ ρ)
    {lam θ : ℝ} {μ : Fin N → ℝ} {γ v : Fin N → κ → ι → ℝ}
    (hdual : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v) :
    ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q ≤
      trimmingsAffineDualObj N α ρ lam θ μ := by
  have hρ : 0 ≤ ρ := (mem_trimmingsWassersteinBall_iff.mp hQ).1
  have hQ_prob := (mem_trimmingsWassersteinBall_iff.mp hQ).2.1
  have hQS : Q {x | x.fst = zStar ∧
      WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}ᶜ = 0 :=
    (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.1
  obtain ⟨_B, ⟨b, hb, rfl⟩, hW⟩ := (mem_trimmingsWassersteinBall_iff.mp hQ).2.2.2
  have hB_prob := isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec
  have hψm : Measurable (activeInfShift ξ μ θ) := measurable_activeInfShift ξ μ θ
  have hψ_int : Integrable (activeInfShift ξ μ θ) (finiteProbMeasure ξ b) := by
    rw [finiteProbMeasure_def]; exact integrable_finsetSum_measure.mpr fun _ _ ↦
      (integrable_dirac' hψm.stronglyMeasurable (by simp)).smul_measure ENNReal.ofReal_ne_top
  have hψ_le := integral_activeInfShift_le ξ hb hdual.mu_nonneg θ
  have hBC : finiteProbMeasure ξ b (⋃ i : Fin N, Metric.closedBall (ξ i) 0)ᶜ = 0 := by
    rw [finiteProbMeasure_apply ξ b
      (MeasurableSet.iUnion fun _ ↦ Metric.isClosed_closedBall.measurableSet).compl]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr
        (Set.mem_iUnion.mpr ⟨i, Metric.mem_closedBall_self le_rfl⟩)), mul_zero]
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  have hlam1 : 0 < lam + 1 := by linarith [hdual.lam_nonneg]
  let δ' := δ / (lam + 1); have hδ' : 0 < δ' := div_pos hδ hlam1
  obtain ⟨π, hπ, hπ_norm⟩ := TauCeti.wassersteinEDist_lt_iff.mp
    (hW.trans_lt ((ENNReal.ofReal_lt_ofReal_iff (add_pos_of_nonneg_of_pos hρ hδ')).mpr
      (lt_add_of_pos_right ρ hδ')))
  have hπ_prob := hπ.isProbabilityMeasure
  have heq_ed : (∫⁻ p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
      WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)), ENNReal.ofReal (dist p.1 p.2) ∂π) =
      eLpNorm (fun p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
        WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦ edist p.1 p.2) 1 π := by
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    exact lintegral_congr fun p ↦ by rw [edist_dist, eNorm_eq_self]
  have hd_int : Integrable (fun p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
      WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦ dist p.1 p.2) π := by
    refine ⟨continuous_dist.measurable.aestronglyMeasurable, ?_⟩
    change ∫⁻ p, ‖dist p.1 p.2‖ₑ ∂π < ⊤
    have heq : (∫⁻ p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
        WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)), ‖dist p.1 p.2‖ₑ ∂π) =
        ∫⁻ p, ENNReal.ofReal (dist p.1 p.2) ∂π :=
      lintegral_congr fun p ↦ by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg dist_nonneg]
    rw [heq, heq_ed]; exact hπ_norm.trans ENNReal.ofReal_lt_top
  have hd_le : ∫ p, dist p.1 p.2 ∂π ≤ ρ + δ' := by
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun _ ↦ dist_nonneg)
      continuous_dist.measurable.aestronglyMeasurable]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (heq_ed ▸ hπ_norm.le)).trans_eq
      (ENNReal.toReal_ofReal (add_nonneg hρ hδ'.le))
  have hmp1 : MeasurePreserving Prod.fst π (finiteProbMeasure ξ b) := ⟨measurable_fst, hπ.fst_eq⟩
  have hmp2 : MeasurePreserving Prod.snd π Q := ⟨measurable_snd, hπ.snd_eq⟩
  have hint_mono := integral_mono_coupling_trimmings zStar ξ l u a₁ a₂ hdual hmp1 hmp2
    (integrable_max_affine_of_mem_ball zStar a₁ a₂ hQ) hψ_int hd_int hBC hQS
  have h2 : ∫ p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
        WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)), (Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp p.2.snd) + a₂ k) ∂π =
      ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q := by
    rw [← hπ.snd_eq]
    exact (integral_map measurable_snd.aemeasurable
      (continuous_max_affine a₁ a₂).measurable.aestronglyMeasurable).symm
  have h1 : ∫ p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
        WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)), activeInfShift ξ μ θ p.1 ∂π =
      ∫ y, activeInfShift ξ μ θ y ∂finiteProbMeasure ξ b := by
    rw [← hπ.fst_eq]
    exact (integral_map measurable_fst.aemeasurable hψm.aestronglyMeasurable).symm
  have hψ_fst : Integrable (fun p : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ×
      WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) ↦ activeInfShift ξ μ θ p.1) π :=
    hmp1.integrable_comp_of_integrable hψ_int
  rw [h2, integral_add hψ_fst (hd_int.const_mul lam), h1, integral_const_mul] at hint_mono
  have hlam_δ : lam * δ' ≤ δ := by
    calc lam * (δ / (lam + 1)) = (lam / (lam + 1)) * δ := by ring
      _ ≤ 1 * δ := mul_le_mul_of_nonneg_right ((div_le_one hlam1).mpr (by linarith)) hδ.le
      _ = δ := one_mul δ
  calc ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q
      ≤ ∫ y, activeInfShift ξ μ θ y ∂finiteProbMeasure ξ b + lam * ∫ p, dist p.1 p.2 ∂π :=
        hint_mono
    _ ≤ (θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i) + lam * (ρ + δ') :=
        add_le_add hψ_le (mul_le_mul_of_nonneg_left hd_le hdual.lam_nonneg)
    _ = (lam * ρ + θ + ((N : ℝ) * α)⁻¹ * ∑ i, μ i) + lam * δ' := by ring
    _ ≤ trimmingsAffineDualObj N α ρ lam θ μ + δ := by
        rw [trimmingsAffineDualObj_apply]; exact add_le_add le_rfl hlam_δ

private abbrev PerspRow (N : ℕ) (κ ι : Type*) := (Fin N × κ) ⊕ (Fin 2 × Fin N × κ × ι)

private abbrev PerspCol (N : ℕ) (κ ι : Type*) := (Fin 3 ⊕ Fin N) ⊕ (Fin 3 × Fin N × κ × ι)

section PerspLP
variable {Z ι κ : Type*} [PseudoMetricSpace Z] [Fintype ι] [Fintype κ] {N : ℕ}
  (zStar : Z) (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) (l u : ι → ℝ)

private noncomputable def perspMatrix : Matrix (PerspRow N κ ι) (PerspCol N κ ι) ℝ :=
  let _ := Classical.decEq ι; let _ := Classical.decEq κ
  Matrix.of <| Sum.elim
    (fun ik ↦ Sum.elim
      (Sum.elim (fun j : Fin 3 ↦ if j = 0 then 1 else if j = 1 then -1 else dist zStar (ξ ik.1).fst)
        fun i' ↦ if ik.1 = i' then 1 else 0)
      (fun c ↦ if ik = (c.2.1, c.2.2.1) then
        (if c.1 = 0 then l c.2.2.2 - WithLp.ofLp (ξ ik.1).snd c.2.2.2
         else if c.1 = 1 then WithLp.ofLp (ξ ik.1).snd c.2.2.2 - l c.2.2.2
         else l c.2.2.2 - u c.2.2.2) else 0))
    (fun r ↦ Sum.elim
      (Sum.elim (fun j ↦ if r.1 = 1 ∧ j = 2 then 1 else 0) fun _ ↦ 0)
      (fun c ↦ if r.2 = c.2 then
        (if r.1 = 0 then (if c.1 = 0 then 1 else if c.1 = 1 then -1 else 1)
         else (if c.1 = 0 then -1 else if c.1 = 1 then -1 else 0)) else 0))

private noncomputable def perspRhs (N : ℕ) (α ρ : ℝ) {κ ι : Type*} : PerspCol N κ ι → ℝ
  | .inl (.inl 0) => 1 | .inl (.inl 1) => -1 | .inl (.inl 2) => ρ
  | .inl (.inr _) => ((N : ℝ) * α)⁻¹ | .inr _ => 0

private def perspCost (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) : PerspRow N κ ι → ℝ
  | .inl (_i, k) => a₂ k + dotProduct (a₁ k) l | .inr (0, _i, k, m) => a₁ k m | .inr (1, _) => 0

private lemma sum_prod_ite_eq_apply {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α]
    (a : α) (g : α × β → ℝ) :
    (∑ p : α × β, (if a = p.1 then g p else 0)) = ∑ b : β, g (a, b) := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single a _ (fun h ↦ (h (Finset.mem_univ a)).elim)]
  · simp
  · intro a' _ ha'; exact Finset.sum_eq_zero fun b _ ↦ by simp [Ne.symm ha']

private lemma perspMatrix_mulVec_inl (x : PerspCol N κ ι → ℝ) (i : Fin N) (k : κ) :
    (perspMatrix zStar ξ l u *ᵥ x) (.inl (i, k)) =
      (x (.inl (.inl 0)) - x (.inl (.inl 1))) + x (.inl (.inl 2)) * dist zStar (ξ i).fst +
        x (.inl (.inr i)) +
        ∑ m : ι, (x (.inr (0, i, k, m)) * (l m - WithLp.ofLp (ξ i).snd m) +
          x (.inr (1, i, k, m)) * (WithLp.ofLp (ξ i).snd m - l m) +
          x (.inr (2, i, k, m)) * (l m - u m)) := by
  classical
  have hprod : ∀ (j : Fin 3) (f : ι → ℝ), (∑ p : Fin N × κ × ι,
        (if (i, k) = (p.1, p.2.1) then f p.2.2 else 0) * x (.inr (j, p))) =
      ∑ m : ι, x (.inr (j, i, k, m)) * f m := fun j f ↦ by
    rw [Fintype.sum_prod_type, Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
    · rw [Fintype.sum_prod_type, Finset.sum_eq_single k _ (fun h ↦ (h (Finset.mem_univ k)).elim)]
      · exact Finset.sum_congr rfl fun m _ ↦ by simp [mul_comm]
      · intro k' _ hk'; exact Finset.sum_eq_zero fun m _ ↦ by simp [Ne.symm hk']
    · intro i' _ hi'; exact Finset.sum_eq_zero fun p _ ↦ by simp [Ne.symm hi']
  simp only [Matrix.mulVec, dotProduct, perspMatrix, Matrix.of_apply, Fintype.sum_sum_type,
    Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  have hmu : ∑ i' : Fin N, (if i = i' then (1 : ℝ) else 0) * x (.inl (.inr i')) =
      x (.inl (.inr i)) := by simp
  have hsum_inr : ∑ c : Fin 3 × Fin N × κ × ι,
      (if (i, k) = (c.2.1, c.2.2.1) then (if c.1 = 0 then l c.2.2.2 - WithLp.ofLp (ξ i).snd c.2.2.2
         else if c.1 = 1 then WithLp.ofLp (ξ i).snd c.2.2.2 - l c.2.2.2
         else l c.2.2.2 - u c.2.2.2) else 0) * x (.inr c) =
      ∑ m : ι, (x (.inr (0, i, k, m)) * (l m - WithLp.ofLp (ξ i).snd m) +
        x (.inr (1, i, k, m)) * (WithLp.ofLp (ξ i).snd m - l m) +
        x (.inr (2, i, k, m)) * (l m - u m)) := by
    rw [Fintype.sum_prod_type (f := fun c : Fin 3 × Fin N × κ × ι ↦ _), Fin.sum_univ_three]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq]
    rw [hprod 0 (fun m ↦ l m - WithLp.ofLp (ξ i).snd m),
      hprod 1 (fun m ↦ WithLp.ofLp (ξ i).snd m - l m), hprod 2 (fun m ↦ l m - u m),
      Finset.sum_add_distrib, Finset.sum_add_distrib]
  rw [hmu, hsum_inr]; ring

private lemma perspMatrix_mulVec_inr (x : PerspCol N κ ι → ℝ) (i : Fin N) (k : κ) (m : ι) :
    (perspMatrix zStar ξ l u *ᵥ x) (.inr (0, i, k, m)) =
      x (.inr (0, i, k, m)) - x (.inr (1, i, k, m)) + x (.inr (2, i, k, m)) ∧
    (perspMatrix zStar ξ l u *ᵥ x) (.inr (1, i, k, m)) =
      x (.inl (.inl 2)) - x (.inr (0, i, k, m)) - x (.inr (1, i, k, m)) := by
  classical
  constructor <;>
  · simp only [Matrix.mulVec, dotProduct, perspMatrix, Matrix.of_apply, Fintype.sum_sum_type,
      Sum.elim_inl, Sum.elim_inr, Fin.sum_univ_three, Fin.isValue, zero_mul, Finset.sum_const_zero]
    rw [Fintype.sum_prod_type (f := fun c : Fin 3 × Fin N × κ × ι ↦ _), Fin.sum_univ_three]
    simp [ite_mul, Finset.sum_ite_eq]; ring

private lemma perspMatrix_transpose_mulVec_inl (y : PerspRow N κ ι → ℝ) :
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inl (.inl 0)) = ∑ i : Fin N, ∑ k : κ, y (.inl (i, k)) ∧
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inl (.inl 1)) = -∑ i : Fin N, ∑ k : κ, y (.inl (i, k)) ∧
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inl (.inl 2)) =
      ∑ i : Fin N, ∑ k : κ, (dist zStar (ξ i).fst * y (.inl (i, k)) +
        ∑ m : ι, y (.inr (1, i, k, m))) ∧
    ∀ i : Fin N, ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inl (.inr i)) = ∑ k : κ, y (.inl (i, k)) := by
  classical
  refine ⟨?_, ?_, ?_, fun i ↦ ?_⟩
  · simp [Matrix.mulVec, dotProduct, perspMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type]
  · simp [Matrix.mulVec, dotProduct, perspMatrix, Fintype.sum_sum_type, Fintype.sum_prod_type,
      Finset.sum_neg_distrib]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, perspMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [Fintype.sum_prod_type (f := fun r : Fin 2 × Fin N × κ × ι ↦ _), Fin.sum_univ_two]
    simp only [Fin.isValue, Fin.reduceEq, false_and, ↓reduceIte, zero_mul, Finset.sum_const_zero,
      and_self, one_mul, zero_add]
    rw [Fintype.sum_prod_type (f := fun p : Fin N × κ ↦ _),
      Fintype.sum_prod_type (f := fun p : Fin N × κ × ι ↦ _), ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ by
      rw [Fintype.sum_prod_type (f := fun p : κ × ι ↦ _), ← Finset.sum_add_distrib]
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, perspMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, zero_mul, Finset.sum_const_zero, add_zero,
      ite_mul, one_mul]
    simp only [eq_comm]; exact (sum_prod_ite_eq_apply i (fun p ↦ y (.inl p))).symm

private lemma perspMatrix_transpose_mulVec_inr (y : PerspRow N κ ι → ℝ) (i : Fin N) (k : κ)
    (m : ι) :
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inr (0, i, k, m)) =
      (l m - WithLp.ofLp (ξ i).snd m) * y (.inl (i, k)) +
        y (.inr (0, i, k, m)) - y (.inr (1, i, k, m)) ∧
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inr (1, i, k, m)) =
      (WithLp.ofLp (ξ i).snd m - l m) * y (.inl (i, k)) -
        y (.inr (0, i, k, m)) - y (.inr (1, i, k, m)) ∧
    ((perspMatrix zStar ξ l u)ᵀ *ᵥ y) (.inr (2, i, k, m)) =
      (l m - u m) * y (.inl (i, k)) + y (.inr (0, i, k, m)) := by
  classical
  have hsplit : ∀ f : Fin 2 × (Fin N × κ × ι) → ℝ,
      (∑ r, f r) = ∑ p : Fin N × κ × ι, (f (0, p) + f (1, p)) := fun f ↦ by
    rw [Fintype.sum_prod_type, Fin.sum_univ_two, Finset.sum_add_distrib]
  refine ⟨?_, ?_, ?_⟩ <;>
  · simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, perspMatrix, Matrix.of_apply,
      Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Fin.isValue, Fin.reduceEq, ↓reduceIte]
    rw [hsplit]
    simp only [Fin.isValue, ↓reduceIte, Fin.reduceEq, ite_mul, zero_mul, one_mul, neg_one_mul,
      Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ]; ring

private lemma perspRhs_dotProduct (N : ℕ) (α ρ : ℝ) (x : PerspCol N κ ι → ℝ) :
    perspRhs N α ρ ⬝ᵥ x =
      trimmingsAffineDualObj N α ρ (x (.inl (.inl 2))) (x (.inl (.inl 0)) - x (.inl (.inl 1)))
        (fun i ↦ x (.inl (.inr i))) := by
  simp only [dotProduct, perspRhs, Fintype.sum_sum_type, Fin.sum_univ_three,
    one_mul, neg_one_mul, zero_mul, Finset.sum_const_zero, add_zero, ← Finset.mul_sum,
    trimmingsAffineDualObj_apply]; ring

private lemma perspCost_dotProduct (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) (y : PerspRow N κ ι → ℝ) :
    perspCost l a₁ a₂ ⬝ᵥ y =
      ∑ i : Fin N, ∑ k : κ, ((a₂ k + dotProduct (a₁ k) l) * y (.inl (i, k)) +
        ∑ m : ι, a₁ k m * y (.inr (0, i, k, m))) := by
  simp only [dotProduct, perspCost, Fintype.sum_sum_type, Fin.sum_univ_two, Fin.isValue,
    Fintype.sum_prod_type, zero_mul, Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ (Finset.sum_add_distrib).symm

private lemma perspLP_primal_feasible [Nonempty κ] (hlu : ∀ m, l m ≤ u m) (a₁ : κ → ι → ℝ)
    (a₂ : κ → ℝ) :
    ∃ x, LinearProgramming.IsIneqPrimalFeasible (perspMatrix zStar ξ l u)
      (perspCost l a₁ a₂) x := by
  let box : Set (ι → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)
  let M₀ : ℝ := Finset.univ.sup' Finset.univ_nonempty fun k ↦ a₂ k + setSupportFun box (a₁ k)
  let x₀ : PerspCol N κ ι → ℝ := fun col ↦ match col with
    | .inl (.inl 0) => max M₀ 0 | .inl (.inl 1) => max (-M₀) 0 | .inl (.inl 2) => 0
    | .inl (.inr _) => 0 | .inr (0, _, _, _) => 0 | .inr (1, _, _, _) => 0
    | .inr (2, _, k, m) => max (a₁ k m) 0
  refine ⟨x₀, fun r ↦ ?_, fun col ↦ ?_⟩
  · rcases r with ⟨i, k⟩ | ⟨j, i, k, m⟩
    · rw [perspMatrix_mulVec_inl]
      have hM₀ := Finset.le_sup' (fun k' ↦ a₂ k' + setSupportFun box (a₁ k')) (Finset.mem_univ k)
      have hsupp := setSupportFun_box_eq_posPart hlu (a₁ k)
      have hsum_eq : ∑ m : ι, max (a₁ k m) 0 * (l m - u m) =
          ∑ m : ι, (a₁ k m * l m - (u m * max (a₁ k m) 0 - l m * max (-a₁ k m) 0)) :=
        Finset.sum_congr rfl fun m _ ↦ by
          rcases le_total 0 (a₁ k m) with ha | ha
          · rw [max_eq_left ha, max_eq_right (by linarith : -a₁ k m ≤ 0)]; ring
          · rw [max_eq_right ha, max_eq_left (by linarith : 0 ≤ -a₁ k m)]; ring
      have hθ_eq : max M₀ 0 - max (-M₀) 0 = M₀ := by
        rcases le_total 0 M₀ with h | h
        · rw [max_eq_left h, max_eq_right (by linarith : -M₀ ≤ 0), sub_zero]
        · rw [max_eq_right h, max_eq_left (by linarith : 0 ≤ -M₀), zero_sub, neg_neg]
      simp only [x₀, perspCost, zero_mul, add_zero, zero_add]
      rw [hθ_eq, hsum_eq, Finset.sum_sub_distrib, ← hsupp]
      change a₂ k + dotProduct (a₁ k) l ≤ M₀ + (dotProduct (a₁ k) l - setSupportFun box (a₁ k))
      linarith
    · have hinr := perspMatrix_mulVec_inr zStar ξ l u x₀ i k m
      fin_cases j
      · change perspCost l a₁ a₂ (.inr (0, i, k, m)) ≤
          (perspMatrix zStar ξ l u *ᵥ x₀) (.inr (0, i, k, m))
        rw [hinr.1]; simp [x₀, perspCost]
      · change perspCost l a₁ a₂ (.inr (1, i, k, m)) ≤
          (perspMatrix zStar ξ l u *ᵥ x₀) (.inr (1, i, k, m))
        rw [hinr.2]; simp [x₀, perspCost]
  · rcases col with (⟨j | i⟩ | ⟨j, i, k, m⟩)
    · fin_cases j <;> simp [x₀]
    · simp [x₀]
    · fin_cases j <;> simp [x₀]

private lemma perspLP_dual_feasible [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSingletonClass Z] [Nonempty κ] (hN : 0 < N) {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hlu : ∀ m, l m ≤ u m)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    ∃ y, LinearProgramming.IsIneqDualFeasible (perspMatrix (κ := κ) zStar ξ l u)
      (perspRhs N α ρ) y := by
  classical
  obtain ⟨k₀⟩ := ‹Nonempty κ›
  let S : Set (WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) :=
    {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
  let d : Fin N → ℝ := fun i ↦ Metric.infDist (ξ i) S; let σ := Tuple.sort d
  let b₀ : Fin N → ℝ := fun i ↦ minTransportWeights N α (σ.symm i)
  have hw := isEmpiricalTrimmingWeights_minTransportWeights hN hα0 hα1
  have hb₀ : IsEmpiricalTrimmingWeights α b₀ := ⟨fun _ ↦ ⟨hw.nonneg _, hw.le_bound _⟩,
    (Equiv.sum_comp σ.symm (minTransportWeights N α)).trans hw.sum_eq_one⟩
  let ωProj : Fin N → ι → ℝ := fun i m ↦ max (l m) (min (u m) (WithLp.ofLp (ξ i).snd m))
  have hω_mem : ∀ i m, l m ≤ ωProj i m ∧ ωProj i m ≤ u m := fun i m ↦
    ⟨le_max_left _ _, max_le (hlu m) (min_le_left _ _)⟩
  have hformula_le : minTransportBudgetFormula α ξ S ≤ ρ := by
    rwa [← minTransportBudget_contextualBox_eq_formula hN hα0 hα1 zStar ξ hlu]
  let y₀ : PerspRow N κ ι → ℝ := fun r ↦ match r with
    | .inl (i, k) => if k = k₀ then b₀ i else 0
    | .inr (0, i, k, m) => (if k = k₀ then b₀ i else 0) * (ωProj i m - l m)
    | .inr (1, i, k, m) => (if k = k₀ then b₀ i else 0) * |ωProj i m - WithLp.ofLp (ξ i).snd m|
  have hinl := perspMatrix_transpose_mulVec_inl zStar ξ l u y₀
  refine ⟨y₀, fun col ↦ ?_, fun r ↦ ?_⟩
  · rcases col with (⟨j | i⟩ | ⟨j, i, k, m⟩)
    · fin_cases j
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inl (.inl 0)) ≤ perspRhs N α ρ (.inl (.inl 0))
        rw [hinl.1]; simp [y₀, perspRhs, hb₀.sum_eq_one]
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inl (.inl 1)) ≤ perspRhs N α ρ (.inl (.inl 1))
        rw [hinl.2.1]; simp [y₀, perspRhs, hb₀.sum_eq_one]
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inl (.inl 2)) ≤ perspRhs N α ρ (.inl (.inl 2))
        rw [hinl.2.2.1]
        have hrow : ∀ i : Fin N, ∑ k : κ, (dist zStar (ξ i).fst * y₀ (.inl (i, k)) +
            ∑ m : ι, y₀ (.inr (1, i, k, m))) = b₀ i * d i := fun i ↦ by
          rw [Finset.sum_eq_single k₀ _ (fun h ↦ (h (Finset.mem_univ k₀)).elim)]
          · simp only [y₀, ↓reduceIte]
            have hd_eq : dist zStar (ξ i).fst +
                ∑ m : ι, |ωProj i m - WithLp.ofLp (ξ i).snd m| = d i := by
              have hproj := dist_projContextualBox_eq_infDist zStar hlu (ξ i)
              rw [dist_l1_prod_piLp, dist_comm (ξ i).fst] at hproj; dsimp only [d]; rw [← hproj]
              exact congrArg (dist zStar (ξ i).fst + ·) (Finset.sum_congr rfl fun m _ ↦ by
                simp [projContextualBox, ωProj, abs_sub_comm])
            rw [← Finset.mul_sum, mul_comm (dist zStar (ξ i).fst), ← mul_add, hd_eq]
          · intro k _ hk; simp [y₀, hk]
        rw [Finset.sum_congr rfl fun i _ ↦ hrow i]
        exact ((by rw [minTransportBudgetFormula_def]; exact (Equiv.sum_comp σ fun i ↦
          b₀ i * d i).symm.trans (Finset.sum_congr rfl fun k _ ↦ by simp [b₀, d, σ]) :
          ∑ i : Fin N, b₀ i * d i = minTransportBudgetFormula α ξ S)).trans_le hformula_le
    · rw [hinl.2.2.2 i]; simpa [y₀, perspRhs] using hb₀.le_bound i
    · have hinr := perspMatrix_transpose_mulVec_inr zStar ξ l u y₀ i k m
      fin_cases j
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inr (0, i, k, m)) ≤
          perspRhs N α ρ (.inr (0, i, k, m))
        rw [hinr.1]; simp only [y₀, perspRhs]; split_ifs
        · linarith [mul_le_mul_of_nonneg_left
            (le_abs_self (ωProj i m - WithLp.ofLp (ξ i).snd m)) (hb₀.nonneg i)]
        · simp
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inr (1, i, k, m)) ≤
          perspRhs N α ρ (.inr (1, i, k, m))
        rw [hinr.2.1]; simp only [y₀, perspRhs]; split_ifs
        · linarith [mul_le_mul_of_nonneg_left
            (neg_le_abs (ωProj i m - WithLp.ofLp (ξ i).snd m)) (hb₀.nonneg i)]
        · simp
      · change ((perspMatrix zStar ξ l u)ᵀ *ᵥ y₀) (.inr (2, i, k, m)) ≤
          perspRhs N α ρ (.inr (2, i, k, m))
        rw [hinr.2.2]; simp only [y₀, perspRhs]; split_ifs
        · linarith [mul_le_mul_of_nonneg_left (sub_nonpos.mpr (hω_mem i m).2) (hb₀.nonneg i)]
        · simp
  · rcases r with ⟨i, k⟩ | ⟨j, i, k, m⟩
    · dsimp only [y₀]; split_ifs <;> [exact hb₀.nonneg i; exact le_rfl]
    · fin_cases j <;> dsimp only [y₀]
      · exact mul_nonneg (by split_ifs <;> [exact hb₀.nonneg i; exact le_rfl])
          (sub_nonneg.mpr (hω_mem i m).1)
      · exact mul_nonneg (by split_ifs <;> [exact hb₀.nonneg i; exact le_rfl]) (abs_nonneg _)

private lemma extractDualOfPersp (hlu : ∀ m, l m ≤ u m) (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    {xStar : PerspCol N κ ι → ℝ}
    (hx_feas : LinearProgramming.IsIneqPrimalFeasible (perspMatrix zStar ξ l u)
      (perspCost l a₁ a₂) xStar) :
    IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ (xStar (.inl (.inl 2)))
      (xStar (.inl (.inl 0)) - xStar (.inl (.inl 1))) (fun i ↦ xStar (.inl (.inr i)))
      (fun i k m ↦ -(xStar (.inr (0, i, k, m)) - xStar (.inr (1, i, k, m))))
      (fun i k m ↦ -(xStar (.inr (0, i, k, m)) - xStar (.inr (1, i, k, m))) + a₁ k m) := by
  let box : Set (ι → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)
  let γ : Fin N → κ → ι → ℝ := fun i k m ↦ -(xStar (.inr (0, i, k, m)) - xStar (.inr (1, i, k, m)))
  let v : Fin N → κ → ι → ℝ := fun i k m ↦ γ i k m + a₁ k m
  refine ⟨hx_feas.nonneg (.inl (.inl 2)), fun i ↦ hx_feas.nonneg (.inl (.inr i)),
    fun i k ↦ ?_, fun _ _ ↦ by ext m; simp, fun i k ↦ ?_⟩
  · have hp := hx_feas.le_mulVec (.inl (i, k)); rw [perspMatrix_mulVec_inl] at hp
    have hq : ∀ m : ι, a₁ k m ≤ xStar (.inr (0, i, k, m)) - xStar (.inr (1, i, k, m)) +
        xStar (.inr (2, i, k, m)) := fun m ↦ by
      simpa [perspCost, (perspMatrix_mulVec_inr zStar ξ l u xStar i k m).1] using
        hx_feas.le_mulVec (.inr (0, i, k, m))
    have hbox_le : setSupportFun box (v i k) ≤
        ∑ m : ι, (v i k m * l m + xStar (.inr (2, i, k, m)) * (u m - l m)) := by
      rw [setSupportFun_box_eq_posPart hlu (v i k)]; refine Finset.sum_le_sum fun m _ ↦ ?_
      have hβ_ge_v : v i k m ≤ xStar (.inr (2, i, k, m)) := by
        have := hq m; dsimp only [v, γ] at *; linarith
      have hβ_ge_zero := hx_feas.nonneg (.inr (2, i, k, m)); have hlu_m := sub_nonneg.mpr (hlu m)
      rcases le_total 0 (v i k m) with hv | hv
      · rw [max_eq_left hv, max_eq_right (by linarith : -v i k m ≤ 0), mul_zero, sub_zero]
        linarith [mul_le_mul_of_nonneg_right hβ_ge_v hlu_m]
      · rw [max_eq_right hv, max_eq_left (by linarith : 0 ≤ -v i k m), mul_zero, zero_sub]
        linarith [mul_le_mul_of_nonneg_right hβ_ge_zero hlu_m]
    have hsum_id :
        ∑ m : ι, (v i k m * l m + xStar (.inr (2, i, k, m)) * (u m - l m)) -
            dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) =
          dotProduct (a₁ k) l -
            ∑ m : ι, (xStar (.inr (0, i, k, m)) * (l m - WithLp.ofLp (ξ i).snd m) +
              xStar (.inr (1, i, k, m)) * (WithLp.ofLp (ξ i).snd m - l m) +
              xStar (.inr (2, i, k, m)) * (l m - u m)) := by
      simp only [dotProduct, v, γ, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun m _ ↦ by ring
    change a₂ k + setSupportFun box (v i k) - dotProduct (γ i k) (WithLp.ofLp (ξ i).snd) ≤
      xStar (.inl (.inr i)) + (xStar (.inl (.inl 0)) - xStar (.inl (.inl 1))) +
        xStar (.inl (.inl 2)) * dist zStar (ξ i).fst
    have hbp : perspCost (N := N) l a₁ a₂ (.inl (i, k)) = a₂ k + dotProduct (a₁ k) l := rfl
    rw [hbp] at hp; linarith
  · rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (hx_feas.nonneg (.inl (.inl 2)))]; intro m
    have hs := hx_feas.le_mulVec (.inr (1, i, k, m))
    rw [(perspMatrix_mulVec_inr zStar ξ l u xStar i k m).2] at hs
    have h0 := hx_feas.nonneg (.inr (0, i, k, m)); have h1 := hx_feas.nonneg (.inr (1, i, k, m))
    have hs0 : perspCost (N := N) l a₁ a₂ (.inr (1, i, k, m)) = 0 := rfl
    rw [hs0] at hs; rw [Real.norm_eq_abs, abs_le]; constructor <;> linarith

private lemma extractMeasureOfPersp [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSingletonClass Z] [Nonempty κ] {α ρ : ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ) {yStar : PerspRow N κ ι → ℝ}
    (hy_feas : LinearProgramming.IsIneqDualFeasible (perspMatrix zStar ξ l u)
      (perspRhs N α ρ) yStar) :
    ∃ QStar ∈ trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
        x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ξ ρ,
      perspCost l a₁ a₂ ⬝ᵥ yStar ≤
        ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂QStar := by
  let Ξ := WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))
  let box : Set (ι → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)
  let pStar : Fin N → κ → ℝ := fun i k ↦ yStar (.inl (i, k))
  let q'Star : Fin N → κ → ι → ℝ := fun i k m ↦ yStar (.inr (0, i, k, m))
  let sStar : Fin N → κ → ι → ℝ := fun i k m ↦ yStar (.inr (1, i, k, m))
  let bStar : Fin N → ℝ := fun i ↦ ∑ k : κ, pStar i k
  have hp0 : ∀ i k, 0 ≤ pStar i k := fun i k ↦ hy_feas.nonneg (.inl (i, k))
  have hq0 : ∀ i k m, 0 ≤ q'Star i k m := fun i k m ↦ hy_feas.nonneg (.inr (0, i, k, m))
  have hinl := perspMatrix_transpose_mulVec_inl zStar ξ l u yStar
  have hsum1 : ∑ i : Fin N, ∑ k : κ, pStar i k = 1 := by
    have h0 := hinl.1 ▸ hy_feas.le (.inl (.inl 0)); have h1 := hinl.2.1 ▸ hy_feas.le (.inl (.inl 1))
    change _ ≤ (1 : ℝ) at h0; change _ ≤ (-1 : ℝ) at h1; linarith
  have hbStar : IsEmpiricalTrimmingWeights α bStar :=
    ⟨fun i ↦ ⟨Finset.sum_nonneg fun k _ ↦ hp0 i k,
      by simpa [bStar, pStar, perspRhs, hinl.2.2.2 i] using hy_feas.le (.inl (.inr i))⟩, hsum1⟩
  let ωStar : Fin N → κ → ι → ℝ := fun i k m ↦
    if pStar i k = 0 then l m else (pStar i k)⁻¹ * q'Star i k m + l m
  have hbox_u : ∀ i k m, (l m - u m) * pStar i k + q'Star i k m ≤ 0 := fun i k m ↦
    by simpa [perspRhs] using (perspMatrix_transpose_mulVec_inr zStar ξ l u yStar i k m).2.2 ▸
      hy_feas.le (.inr (2, i, k, m))
  have hωStar_mem : ∀ i k, ωStar i k ∈ box := fun i k m _ ↦ by
    dsimp only [ωStar]; split_ifs with hpi
    · exact ⟨le_rfl, hlu m⟩
    · have hp_pos := lt_of_le_of_ne (hp0 i k) (Ne.symm hpi)
      have hdiv := mul_le_mul_of_nonneg_left
        (show q'Star i k m ≤ pStar i k * (u m - l m) by linarith [hbox_u i k m])
        (inv_nonneg.mpr hp_pos.le)
      rw [inv_mul_cancel_left₀ hpi] at hdiv
      exact ⟨le_add_of_nonneg_of_le (mul_nonneg (inv_nonneg.mpr hp_pos.le) (hq0 i k m)) le_rfl,
        by linarith⟩
  have hp_mul_ω : ∀ i k m, pStar i k * ωStar i k m = q'Star i k m + pStar i k * l m :=
      fun i k m ↦ by
    dsimp only [ωStar]; split_ifs with hpi
    · have hq_z : q'Star i k m = 0 :=
        le_antisymm (by simpa [hpi] using hbox_u i k m) (hq0 i k m)
      simp [hpi, hq_z]
    · rw [mul_add, mul_inv_cancel_left₀ hpi]
  have hs_abs : ∀ i k m, pStar i k * |ωStar i k m - WithLp.ofLp (ξ i).snd m| ≤ sStar i k m :=
      fun i k m ↦ by
    have hinr := perspMatrix_transpose_mulVec_inr zStar ξ l u yStar i k m
    have hupp0 := hy_feas.le (.inr (0, i, k, m))
    rw [hinr.1] at hupp0
    have hupp : (l m - WithLp.ofLp (ξ i).snd m) * pStar i k + q'Star i k m - sStar i k m ≤ 0 := by
      simpa [perspRhs] using hupp0
    have hlow0 := hy_feas.le (.inr (1, i, k, m))
    rw [hinr.2.1] at hlow0
    have hlow : (WithLp.ofLp (ξ i).snd m - l m) * pStar i k - q'Star i k m - sStar i k m ≤ 0 := by
      simpa [perspRhs] using hlow0
    have hmul : pStar i k * (ωStar i k m - WithLp.ofLp (ξ i).snd m) =
        q'Star i k m + (l m - WithLp.ofLp (ξ i).snd m) * pStar i k := by
      rw [mul_sub, hp_mul_ω i k m]; ring
    have habs : |pStar i k * (ωStar i k m - WithLp.ofLp (ξ i).snd m)| ≤ sStar i k m :=
      abs_le.mpr ⟨by linarith, by linarith⟩
    rwa [abs_mul, abs_of_nonneg (hp0 i k)] at habs
  let xQ : Fin N × κ → Ξ := fun ik ↦ WithLp.toLp 1 (zStar, WithLp.toLp 1 (ωStar ik.1 ik.2))
  let wQ : Fin N × κ → ℝ := fun ik ↦ pStar ik.1 ik.2
  have hwQ : IsWeightVec wQ :=
    ⟨fun ik ↦ hp0 ik.1 ik.2, by simpa [wQ, Fintype.sum_prod_type] using hsum1⟩
  let QStar : Measure Ξ := finiteProbMeasure xQ wQ
  let WStar : Fin N → Fin N × κ → ℝ := fun i jk ↦ if i = jk.1 then pStar jk.1 jk.2 else 0
  have hWStar : IsDiscreteCoupling bStar wQ WStar :=
    ⟨fun i jk ↦ by dsimp only [WStar]; split_ifs <;> [exact hp0 _ _; exact le_rfl], fun i ↦ by
      simp only [WStar, Fintype.sum_prod_type, bStar]
      rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
      · simp
      · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj],
      fun jk ↦ by simp [WStar, wQ]⟩
  refine ⟨QStar, ⟨?_, isProbabilityMeasure_finiteProbMeasure xQ hwQ, ?_, finiteProbMeasure ξ bStar,
      ⟨bStar, hbStar, rfl⟩, ?_⟩, ?_⟩
  · refine le_trans (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun k _ ↦
        add_nonneg (mul_nonneg dist_nonneg (hp0 i k))
          (Finset.sum_nonneg fun m _ ↦ hy_feas.nonneg _))
      (by simpa [perspRhs] using hinl.2.2.1 ▸ hy_feas.le (.inl (.inl 2)))
  · rw [finiteProbMeasure_apply xQ wQ (measurableSet_contextualBoxSupport zStar l u).compl]
    exact Finset.sum_eq_zero fun ik _ ↦ by
      have hm : xQ ik ∈ {x : Ξ |
          x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} :=
        ⟨rfl, hωStar_mem ik.1 ik.2⟩
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hm), mul_zero]
  · refine (TauCeti.wassersteinEDist_le (isCoupling_discreteCouplingMeasure ξ xQ hWStar) 1).trans ?_
    rw [eLpNorm_one_eq_lintegral_eNorm measurable_edist.aestronglyMeasurable]
    have h_enorm : (∫⁻ p : Ξ × Ξ, ‖edist p.1 p.2‖ₑ ∂discreteCouplingMeasure ξ xQ WStar) =
        ∫⁻ p : Ξ × Ξ, edist p.1 p.2 ∂discreteCouplingMeasure ξ xQ WStar := by simp
    rw [h_enorm, lintegral_discreteCouplingMeasure_of_measurable ξ xQ WStar measurable_edist]
    have hrow : ∀ i : Fin N, ∑ jk : Fin N × κ, ENNReal.ofReal (WStar i jk) * edist (ξ i) (xQ jk) =
        ∑ k : κ, ENNReal.ofReal (pStar i k * dist (ξ i) (xQ (i, k))) := fun i ↦ by
      simp only [WStar, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single i _ (fun h ↦ (h (Finset.mem_univ i)).elim)]
      · exact Finset.sum_congr rfl fun k _ ↦ by
          simp only [↓reduceIte, edist_dist, ← ENNReal.ofReal_mul (hp0 i k)]
      · intro j _ hj; exact Finset.sum_eq_zero fun k _ ↦ by simp [Ne.symm hj]
    simp_rw [hrow, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ mul_nonneg (hp0 _ _) dist_nonneg]
    rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (hp0 _ _) dist_nonneg]
    have hterm : ∀ i k, pStar i k * dist (ξ i) (xQ (i, k)) ≤
        dist zStar (ξ i).fst * yStar (.inl (i, k)) + ∑ m : ι, yStar (.inr (1, i, k, m)) := by
      intro i k
      rw [dist_l1_prod_piLp, show (xQ (i, k)).fst = zStar from rfl, dist_comm (ξ i).fst zStar,
        mul_add, mul_comm (pStar i k)]
      refine add_le_add le_rfl ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun m _ ↦ by
        simpa [xQ, abs_sub_comm] using hs_abs i k m
    have hsum_le : ∑ i : Fin N, ∑ k : κ, pStar i k * dist (ξ i) (xQ (i, k)) ≤
        ∑ i : Fin N, ∑ k : κ, (dist zStar (ξ i).fst * yStar (.inl (i, k)) +
          ∑ m : ι, yStar (.inr (1, i, k, m))) :=
      Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ hterm i k
    have hbud := hinl.2.2.1 ▸ hy_feas.le (.inl (.inl 2))
    simp only [perspRhs] at hbud
    exact ENNReal.ofReal_le_ofReal (hsum_le.trans hbud)
  · let φ : Ξ → ℝ := fun x ↦
      Finset.univ.sup' Finset.univ_nonempty fun k ↦ dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k
    have hQ_eq : ∫ x, φ x ∂QStar = ∑ ik : Fin N × κ, wQ ik * φ (xQ ik) := by
      dsimp only [QStar]; rw [finiteProbMeasure_def, integral_finsetSum_measure (fun _ _ ↦
        (integrable_dirac' (continuous_max_affine a₁ a₂).measurable.stronglyMeasurable
          (by simp)).smul_measure ENNReal.ofReal_ne_top)]
      exact Finset.sum_congr rfl fun ik _ ↦ by
        rw [integral_smul_measure,
          integral_dirac' φ _ (continuous_max_affine a₁ a₂).measurable.stronglyMeasurable,
          ENNReal.toReal_ofReal (hwQ.nonneg ik), smul_eq_mul]
    rw [hQ_eq, Fintype.sum_prod_type, perspCost_dotProduct]
    refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
    have h1 := mul_le_mul_of_nonneg_left (Finset.le_sup'
      (fun k' ↦ dotProduct (a₁ k') (WithLp.ofLp (xQ (i, k)).snd) + a₂ k') (Finset.mem_univ k))
      (hp0 i k)
    have h2 : pStar i k * (dotProduct (a₁ k) (ωStar i k) + a₂ k) =
        (a₂ k + dotProduct (a₁ k) l) * yStar (.inl (i, k)) +
          ∑ m : ι, a₁ k m * yStar (.inr (0, i, k, m)) := by
      simp only [dotProduct, mul_add, Finset.mul_sum]
      have hterm : ∑ m : ι, pStar i k * (a₁ k m * ωStar i k m) =
          ∑ m : ι, a₁ k m * q'Star i k m + pStar i k * ∑ m : ι, a₁ k m * l m := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun m _ ↦ by
          calc pStar i k * (a₁ k m * ωStar i k m) = a₁ k m * (pStar i k * ωStar i k m) := by ring
            _ = a₁ k m * (q'Star i k m + pStar i k * l m) := by rw [hp_mul_ω]
            _ = a₁ k m * q'Star i k m + pStar i k * (a₁ k m * l m) := by ring
      rw [hterm]; simp only [pStar, q'Star]; ring
    exact (le_of_eq h2.symm).trans h1

end PerspLP

end ContextualDualityProof

/-- **Exact finite-LP strong duality and attainment for contextual trimmings ambiguity sets**:
simultaneously gives `IsGreatest` for the worst-case piecewise-affine expectation over
`ChanceConstrained.trimmingsWassersteinBall α S ξ ρ` and `IsLeast` for the finite-LP dual value,
with equal optimal value `V`. -/
theorem exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual {Z ι κ : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSingletonClass Z] [Fintype ι] [Fintype κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    ∃ V : ℝ,
      IsGreatest ((fun Q ↦ ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q) ''
          trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
            x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
            ξ ρ) V ∧
      IsLeast {val : ℝ | ∃ lam θ μ γ v,
        IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v ∧
          val = trimmingsAffineDualObj N α ρ lam θ μ} V := by
  obtain ⟨xStar, yStar, hxStar, hyStar, hgap⟩ :=
    LinearProgramming.exists_isIneqPrimalOptimal_and_isIneqDualOptimal_of_feasible
      (perspLP_primal_feasible zStar ξ l u hlu a₁ a₂)
      (perspLP_dual_feasible (κ := κ) zStar ξ l u hN hα0 hα1 hlu hbudget)
  have hdual_feas := extractDualOfPersp zStar ξ l u hlu a₁ a₂ hxStar.isIneqPrimalFeasible
  obtain ⟨QStar, hQStar_mem, hQStar_int⟩ :=
    extractMeasureOfPersp zStar ξ l u hlu a₁ a₂ hyStar.isIneqDualFeasible
  have hobj_eq : trimmingsAffineDualObj N α ρ (xStar (.inl (.inl 2)))
      (xStar (.inl (.inl 0)) - xStar (.inl (.inl 1))) (fun i ↦ xStar (.inl (.inr i))) =
      perspRhs N α ρ ⬝ᵥ xStar := (perspRhs_dotProduct N α ρ xStar).symm
  have hweak_star :=
    integral_max_affine_le_trimmingsAffineDualObj zStar a₁ a₂ hQStar_mem hdual_feas
  have hV_eq : ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂QStar =
      trimmingsAffineDualObj N α ρ (xStar (.inl (.inl 2)))
        (xStar (.inl (.inl 0)) - xStar (.inl (.inl 1))) (fun i ↦ xStar (.inl (.inr i))) :=
    le_antisymm hweak_star (by linarith)
  refine ⟨∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂QStar,
    ⟨⟨QStar, hQStar_mem, rfl⟩, ?_⟩, ⟨⟨_, _, _, _, _, hdual_feas, hV_eq⟩, ?_⟩⟩
  · rintro _ ⟨Q, hQ, rfl⟩; dsimp only
    exact (integral_max_affine_le_trimmingsAffineDualObj zStar a₁ a₂ hQ hdual_feas).trans_eq
      hV_eq.symm
  · rintro _ ⟨lam', θ', μ', γ', v', hdual', rfl⟩
    exact integral_max_affine_le_trimmingsAffineDualObj zStar a₁ a₂ hQStar_mem hdual'

/-- **Exact finite-LP strong duality for contextual trimmings ambiguity sets**:
the worst-case piecewise-affine expectation over `ChanceConstrained.trimmingsWassersteinBall`
supported on `{zStar} × ∏ m, [l m, u m]` equals the infimal value of the finite-dimensional
linear program `ChanceConstrained.trimmingsAffineDualObj`. -/
theorem sSup_integral_max_affine_eq_sInf_dual {Z ι κ : Type*}
    [PseudoMetricSpace Z] [MeasurableSpace Z] [BorelSpace Z] [SecondCountableTopology Z]
    [MeasurableSingletonClass Z] [Fintype ι] [Fintype κ] [Nonempty κ] {N : ℕ} (hN : 0 < N)
    {α ρ : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (zStar : Z)
    (ξ : Fin N → WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ))) {l u : ι → ℝ} (hlu : ∀ m, l m ≤ u m)
    (a₁ : κ → ι → ℝ) (a₂ : κ → ℝ)
    (hbudget : minTransportBudget α ξ {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
      x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)} ≤ ρ) :
    sSup ((fun Q ↦ ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
        dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q) ''
          trimmingsWassersteinBall α {x : WithLp 1 (Z × PiLp 1 (fun _ : ι ↦ ℝ)) |
            x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
            ξ ρ) =
      sInf {val : ℝ | ∃ lam θ μ γ v,
        IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v ∧
          val = trimmingsAffineDualObj N α ρ lam θ μ} := by
  obtain ⟨_, hP, hD⟩ := exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual hN hα0 hα1
    zStar ξ hlu a₁ a₂ hbudget
  exact hP.csSup_eq.trans hD.csInf_eq.symm

end TrimmingsAffineDuality

/-! ### 3. Non-vacuity and sharpness witnesses on `Fin 2 → ℝ` -/

section Witnesses

/-- Non-vacuity and sharpness witness for `ChanceConstrained.setSupportFun` on a mixed-sign
coordinate box in `Fin 2 → ℝ`: `setSupportFun ([-1, 3] × [2, 5]) ![2, -3] = 0`, attained at
`![3, 2]`, while `![3, 5]` evaluates strictly below (`-9 < 0`). -/
theorem setSupportFun_box_fin2_witness :
    let l : Fin 2 → ℝ := ![-1, 2]; let u : Fin 2 → ℝ := ![3, 5]; let a : Fin 2 → ℝ := ![2, -3]
    let box : Set (Fin 2 → ℝ) := Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)
    setSupportFun box a = 0 ∧ (![3, 2] : Fin 2 → ℝ) ∈ box ∧ dotProduct a ![3, 2] = 0 ∧
      (![3, 5] : Fin 2 → ℝ) ∈ box ∧ dotProduct a ![3, 5] < 0 := by
  intro l u a box
  have hlu : ∀ m : Fin 2, l m ≤ u m := fun m ↦ by fin_cases m <;> norm_num [l, u]
  refine ⟨by rw [setSupportFun_box hlu a, Fin.sum_univ_two]; norm_num [l, u, a],
    fun m _ ↦ by fin_cases m <;> norm_num [l, u],
    by simp [dotProduct, Fin.sum_univ_two, a]; norm_num,
    fun m _ ↦ by fin_cases m <;> norm_num [l, u],
    by simp [dotProduct, Fin.sum_univ_two, a]; norm_num⟩

/-- Non-degenerate strong-duality witness on `ℝ × PiLp 1 (Fin 2 → ℝ)` with `N = 2`, `α = 2 / 3`,
`ρ = 0`, active dual trimming multiplier `μ = ![0, 1]`, exact primal/dual common value `3 / 4`,
and a negative dual-infeasibility witness at `lam = 0`. -/
theorem trimmings_duality_fin2_witness :
    let zStar : ℝ := 0; let l : Fin 2 → ℝ := ![0, 0]; let u : Fin 2 → ℝ := ![1, 1]
    let ξ : Fin 2 → WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ)) :=
      ![WithLp.toLp 1 (0, WithLp.toLp 1 ![0, 0]), WithLp.toLp 1 (0, WithLp.toLp 1 ![1, 0])]
    let a₁ : Fin 2 → Fin 2 → ℝ := ![ ![1, 0], ![0, 1] ]; let a₂ : Fin 2 → ℝ := ![0, 0]
    let S : Set (WithLp 1 (ℝ × PiLp 1 (fun _ : Fin 2 ↦ ℝ))) :=
      {x | x.fst = zStar ∧ WithLp.ofLp x.snd ∈ Set.pi Set.univ fun m ↦ Set.Icc (l m) (u m)}
    minTransportBudget (2 / 3) ξ S = 0 ∧
      sSup ((fun Q ↦ ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
          dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q) ''
            trimmingsWassersteinBall (2 / 3) S ξ 0) = 3 / 4 ∧
      sInf {val : ℝ | ∃ lam θ μ γ v, IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ lam θ μ γ v ∧
        val = trimmingsAffineDualObj 2 (2 / 3) 0 lam θ μ} = 3 / 4 ∧
      ¬ IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ 0 0 ![0, 1]
          (fun _ k ↦ -a₁ k) (fun _ _ ↦ 0) := by
  intro zStar l u ξ a₁ a₂ S
  have hlu : ∀ m : Fin 2, l m ≤ u m := fun m ↦ by fin_cases m <;> norm_num [l, u]
  have hξ_mem : ∀ i : Fin 2, ξ i ∈ S := fun i ↦ by
    fin_cases i <;> refine ⟨rfl, fun m _ ↦ ?_⟩ <;> fin_cases m <;> norm_num [l, u, ξ]
  have hbudget : minTransportBudget (2 / 3) ξ S = 0 := by
    rw [minTransportBudget_contextualBox_eq_formula (by norm_num) (by norm_num) (by norm_num)
      zStar ξ hlu, minTransportBudgetFormula_def]
    exact Finset.sum_eq_zero fun k _ ↦ by rw [Metric.infDist_zero_of_mem (hξ_mem _), mul_zero]
  have hQ_mem : finiteProbMeasure ξ ![1 / 4, 3 / 4] ∈ trimmingsWassersteinBall (2 / 3) S ξ 0 := by
    have hb : IsEmpiricalTrimmingWeights (2 / 3) ![1 / 4, 3 / 4] :=
      ⟨fun i ↦ by fin_cases i <;> norm_num, by simp [Fin.sum_univ_two]; norm_num⟩
    refine ⟨le_rfl, isProbabilityMeasure_finiteProbMeasure ξ hb.isWeightVec, ?_,
      finiteProbMeasure ξ ![1 / 4, 3 / 4], ⟨![1 / 4, 3 / 4], hb, rfl⟩,
      by rw [TauCeti.wassersteinEDist_self]; exact bot_le⟩
    rw [finiteProbMeasure_apply ξ ![1 / 4, 3 / 4]
      (measurableSet_contextualBoxSupport zStar l u).compl]
    exact Finset.sum_eq_zero fun i _ ↦ by
      rw [Set.indicator_of_notMem (Set.notMem_compl_iff.mpr (hξ_mem i)), mul_zero]
  have hQ_int : ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
      dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂finiteProbMeasure ξ ![1 / 4, 3 / 4] =
      3 / 4 := by
    rw [finiteProbMeasure_def, integral_finsetSum_measure (fun _ _ ↦ (integrable_dirac'
      (continuous_max_affine a₁ a₂).measurable.stronglyMeasurable (by simp)).smul_measure
      ENNReal.ofReal_ne_top)]
    simp only [Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      integral_smul_measure]
    rw [integral_dirac' _ _ (continuous_max_affine a₁ a₂).measurable.stronglyMeasurable,
      integral_dirac' _ _ (continuous_max_affine a₁ a₂).measurable.stronglyMeasurable]
    have h01 : (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦
          dotProduct (a₁ k) (WithLp.ofLp (ξ 0).snd) + a₂ k) = 0 ∧
        (Finset.univ.sup' Finset.univ_nonempty fun k : Fin 2 ↦
          dotProduct (a₁ k) (WithLp.ofLp (ξ 1).snd) + a₂ k) = 1 :=
      ⟨le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp [dotProduct, a₁, a₂, ξ])
          ((by simp [dotProduct, a₁, a₂, ξ] : (0 : ℝ) ≤ dotProduct (a₁ 0) _ + a₂ 0).trans
            (Finset.le_sup' (f := fun k ↦ dotProduct (a₁ k) _ + a₂ k) (Finset.mem_univ 0))),
        le_antisymm (Finset.sup'_le _ _ fun k _ ↦ by fin_cases k <;> simp [dotProduct, a₁, a₂, ξ])
          ((by simp [dotProduct, a₁, a₂, ξ] : (1 : ℝ) ≤ dotProduct (a₁ 0) _ + a₂ 0).trans
            (Finset.le_sup' (f := fun k ↦ dotProduct (a₁ k) _ + a₂ k) (Finset.mem_univ 0)))⟩
    rw [h01.1, h01.2, ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofReal (by norm_num)]
    norm_num
  have hdual_feas : IsTrimmingsAffineDualFeasible zStar ξ l u a₁ a₂ 1 0 ![0, 1]
      (fun _ k ↦ -a₁ k) (fun _ _ ↦ 0) :=
    ⟨by norm_num, fun i ↦ by fin_cases i <;> norm_num, fun i k ↦ by
      rw [setSupportFun_box hlu]
      fin_cases i <;> fin_cases k <;> simp [dotProduct, Fin.sum_univ_two, zStar, ξ, a₁, a₂, l, u],
      fun _ _ ↦ by ext m; simp, fun _ k ↦ by
        rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg (by norm_num)]
        intro m; fin_cases k <;> fin_cases m <;> norm_num [a₁]⟩
  have hdual_obj : trimmingsAffineDualObj 2 (2 / 3) 0 1 0 ![0, 1] = 3 / 4 := by
    simp only [trimmingsAffineDualObj_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  have hV_eq := sSup_integral_max_affine_eq_sInf_dual (by norm_num) (by norm_num) (by norm_num)
    zStar ξ hlu a₁ a₂ hbudget.le
  obtain ⟨V, ⟨_, hP_max⟩, ⟨_, hD_min⟩⟩ :=
    exists_isGreatest_trimmingsWassersteinBall_and_isLeast_dual (by norm_num) (by norm_num)
      (by norm_num) zStar ξ hlu a₁ a₂ hbudget.le
  have hP_val : sSup ((fun Q ↦ ∫ x, (Finset.univ.sup' Finset.univ_nonempty fun k ↦
      dotProduct (a₁ k) (WithLp.ofLp x.snd) + a₂ k) ∂Q) ''
        trimmingsWassersteinBall (2 / 3) S ξ 0) = 3 / 4 := le_antisymm
    (by rw [hV_eq, ← hdual_obj]
        exact csInf_le ⟨V, hD_min⟩ ⟨1, 0, ![0, 1], fun _ k ↦ -a₁ k, fun _ _ ↦ 0, hdual_feas, rfl⟩)
    (by rw [← hQ_int]
        exact le_csSup ⟨V, hP_max⟩ ⟨finiteProbMeasure ξ ![1 / 4, 3 / 4], hQ_mem, rfl⟩)
  refine ⟨hbudget, hP_val, hV_eq.symm.trans hP_val, fun hneg ↦ ?_⟩
  have hnorm0 := hneg.norm_le 0 0
  rw [PiLp.norm_toLp, pi_norm_le_iff_of_nonneg le_rfl] at hnorm0
  have h00 := hnorm0 0; norm_num [a₁] at h00

end Witnesses

end ChanceConstrained
