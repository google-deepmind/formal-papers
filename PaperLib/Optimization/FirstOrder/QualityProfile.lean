module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Optimization Solver Quality Profiles

Weak, strong, power-scaled, and monotone-reparametrized quality profiles for benchmarking
continuous optimization solvers over finite test-problem suites, together with their
affine-invariance, monotonicity, sharp completion-threshold, ranking-invariance,
solver-set-independence, logarithmic-accuracy, and area-under-curve properties.

## Main declarations

- Solver reference values: `Optimization.minSolverObj`, `Optimization.maxSolverObj`,
  `Optimization.meanSolverObj`, `Optimization.scaledMinSolverObj`.
- Weak and strong quality profiles: `Optimization.qualityProfile`,
  `Optimization.strongQualityProfile`, `Optimization.maxQualityGapRatio`.
- Power-scaled and general monotone-reparametrized profiles:
  `Optimization.scaledQualityProfile`, `Optimization.reparamQualityProfile`,
  `Optimization.qualityProfileArea`.
- Core structural theorems: `Optimization.qualityProfile_affine`,
  `Optimization.strongQualityProfile_affine`, `Optimization.qualityProfile_mono`,
  `Optimization.qualityProfile_eq_one_iff_maxQualityGapRatio_le`,
  `Optimization.scaledQualityProfile_le_iff_of_Icc`, `Optimization.qualityProfile_solver_indep`,
  `Optimization.log10_gap_ratio_le`, `Optimization.qualityProfileArea_one_one_eq`,
  `Optimization.qualityProfile_fin2_witness`.

## References

* G. Fasano, C. Piermarini, M. Roma, *Benchmarking Optimization Algorithms with Quality Profiles
  and Test Set Profiles*, arXiv:2607.16798 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Optimization

private lemma card_filter_div_le_one {ι : Type*} (P : Finset ι) (p : ι → Prop) [DecidablePred p] :
    ((P.filter p).card : ℝ) / (P.card : ℝ) ≤ 1 := by
  by_cases hP : P.card = 0
  · simp [hP]
  · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hP)]
    exact_mod_cast Finset.card_filter_le P p

private lemma card_filter_div_le {ι : Type*} (P : Finset ι) {p q : ι → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ P, p x → q x) :
    ((P.filter p).card : ℝ) / (P.card : ℝ) ≤ ((P.filter q).card : ℝ) / (P.card : ℝ) :=
  div_le_div_of_nonneg_right (by
    exact_mod_cast Finset.card_le_card fun x hx ↦
      let ⟨hxP, hxp⟩ := Finset.mem_filter.1 hx
      Finset.mem_filter.2 ⟨hxP, h x hxP hxp⟩) (Nat.cast_nonneg _)

private lemma card_filter_div_eq {ι : Type*} (P : Finset ι) {p q : ι → Prop}
    [DecidablePred p] [DecidablePred q] (h : ∀ x ∈ P, p x ↔ q x) :
    ((P.filter p).card : ℝ) / (P.card : ℝ) = ((P.filter q).card : ℝ) / (P.card : ℝ) := by
  congr 3
  ext x
  simp only [Finset.mem_filter, and_congr_right_iff]
  exact h x

/-! ### Section 1: Solver Reference Objective Values -/

section ReferenceValues
variable {σ ι : Type*} (S : Finset σ) (solves : σ → ι → Prop) (fVal : σ → ι → ℝ)

/-- Minimum objective value attained on problem `p` among solvers in `S` that solve `p`,
or `0` if no solver in `S` solves `p`. -/
noncomputable def minSolverObj (p : ι) : ℝ := by
  classical
  exact if h : (S.filter (fun s ↦ solves s p)).Nonempty then
    (S.filter (fun s ↦ solves s p)).inf' h (fun s ↦ fVal s p)
  else 0

theorem minSolverObj_def (p : ι) [DecidablePred (fun s ↦ solves s p)]
    (h : (S.filter (fun s ↦ solves s p)).Nonempty) :
    minSolverObj S solves fVal p = (S.filter (fun s ↦ solves s p)).inf' h (fun s ↦ fVal s p) := by
  unfold minSolverObj
  split_ifs with h'
  · congr 1; ext s; simp
  · exact absurd (by convert h using 1; ext s; simp) h'

theorem minSolverObj_le {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p) :
    minSolverObj S solves fVal p ≤ fVal s p := by
  classical
  have hm : s ∈ S.filter (fun s' ↦ solves s' p) := Finset.mem_filter.2 ⟨hs, hsol⟩
  rw [minSolverObj_def S solves fVal p ⟨s, hm⟩]
  exact Finset.inf'_le (fun s' ↦ fVal s' p) hm

theorem le_minSolverObj {p : ι} {c : ℝ} (hex : ∃ s ∈ S, solves s p)
    (hc : ∀ s ∈ S, solves s p → c ≤ fVal s p) :
    c ≤ minSolverObj S solves fVal p := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  rw [minSolverObj_def S solves fVal p hne]
  exact (Finset.le_inf'_iff hne _).2 fun s hs ↦
    let ⟨hsS, hsol⟩ := Finset.mem_filter.1 hs
    hc s hsS hsol

theorem exists_eq_minSolverObj {p : ι} (hex : ∃ s ∈ S, solves s p) :
    ∃ s ∈ S, solves s p ∧ fVal s p = minSolverObj S solves fVal p := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  rw [minSolverObj_def S solves fVal p hne]
  obtain ⟨s, hm, heq⟩ := Finset.exists_mem_eq_inf' hne (fun s' ↦ fVal s' p)
  rcases Finset.mem_filter.1 hm with ⟨hsS, hsol⟩
  exact ⟨s, hsS, hsol, heq.symm⟩

theorem minSolverObj_affine {p : ι} {a b : ℝ} (ha : 0 < a) (hex : ∃ s ∈ S, solves s p) :
    minSolverObj S solves (fun s q ↦ a * fVal s q + b) p =
      a * minSolverObj S solves fVal p + b := by
  refine le_antisymm ?_ ?_
  · obtain ⟨s, hs, hsol, heq⟩ := exists_eq_minSolverObj S solves fVal hex
    rw [← heq]
    exact minSolverObj_le S solves (fun s q ↦ a * fVal s q + b) hs hsol
  · refine le_minSolverObj S solves (fun s q ↦ a * fVal s q + b) hex fun s hs hsol ↦ ?_
    have hle := minSolverObj_le S solves fVal hs hsol
    nlinarith

/-- Maximum objective value attained on problem `p` among solvers in `S` that solve `p`,
or `0` if no solver in `S` solves `p`. -/
noncomputable def maxSolverObj (p : ι) : ℝ := by
  classical
  exact if h : (S.filter (fun s ↦ solves s p)).Nonempty then
    (S.filter (fun s ↦ solves s p)).sup' h (fun s ↦ fVal s p)
  else 0

theorem maxSolverObj_def (p : ι) [DecidablePred (fun s ↦ solves s p)]
    (h : (S.filter (fun s ↦ solves s p)).Nonempty) :
    maxSolverObj S solves fVal p = (S.filter (fun s ↦ solves s p)).sup' h (fun s ↦ fVal s p) := by
  unfold maxSolverObj
  split_ifs with h'
  · congr 1; ext s; simp
  · exact absurd (by convert h using 1; ext s; simp) h'

theorem le_maxSolverObj {s : σ} {p : ι} (hs : s ∈ S) (hsol : solves s p) :
    fVal s p ≤ maxSolverObj S solves fVal p := by
  classical
  have hm : s ∈ S.filter (fun s' ↦ solves s' p) := Finset.mem_filter.2 ⟨hs, hsol⟩
  rw [maxSolverObj_def S solves fVal p ⟨s, hm⟩]
  exact Finset.le_sup' (fun s' ↦ fVal s' p) hm

theorem maxSolverObj_le {p : ι} {c : ℝ} (hex : ∃ s ∈ S, solves s p)
    (hc : ∀ s ∈ S, solves s p → fVal s p ≤ c) :
    maxSolverObj S solves fVal p ≤ c := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  rw [maxSolverObj_def S solves fVal p hne]
  exact Finset.sup'_le hne _ fun s hs ↦
    let ⟨hsS, hsol⟩ := Finset.mem_filter.1 hs
    hc s hsS hsol

theorem exists_eq_maxSolverObj {p : ι} (hex : ∃ s ∈ S, solves s p) :
    ∃ s ∈ S, solves s p ∧ fVal s p = maxSolverObj S solves fVal p := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  rw [maxSolverObj_def S solves fVal p hne]
  obtain ⟨s, hm, heq⟩ := Finset.exists_mem_eq_sup' hne (fun s' ↦ fVal s' p)
  rcases Finset.mem_filter.1 hm with ⟨hsS, hsol⟩
  exact ⟨s, hsS, hsol, heq.symm⟩

theorem minSolverObj_le_maxSolverObj {p : ι} (hex : ∃ s ∈ S, solves s p) :
    minSolverObj S solves fVal p ≤ maxSolverObj S solves fVal p := by
  obtain ⟨s, hs, hsol⟩ := hex
  exact le_trans (minSolverObj_le S solves fVal hs hsol) (le_maxSolverObj S solves fVal hs hsol)

theorem maxSolverObj_affine {p : ι} {a b : ℝ} (ha : 0 < a) (hex : ∃ s ∈ S, solves s p) :
    maxSolverObj S solves (fun s q ↦ a * fVal s q + b) p =
      a * maxSolverObj S solves fVal p + b := by
  refine le_antisymm ?_ ?_
  · refine maxSolverObj_le S solves (fun s q ↦ a * fVal s q + b) hex fun s hs hsol ↦ ?_
    have hle := le_maxSolverObj S solves fVal hs hsol
    nlinarith
  · obtain ⟨s, hs, hsol, heq⟩ := exists_eq_maxSolverObj S solves fVal hex
    rw [← heq]
    exact le_maxSolverObj S solves (fun s q ↦ a * fVal s q + b) hs hsol

/-- Arithmetic mean of objective values attained on problem `p` among solvers in `S` solving `p`,
or `0` if none solve `p`. -/
noncomputable def meanSolverObj (p : ι) : ℝ := by
  classical
  exact (∑ s ∈ S.filter (fun s ↦ solves s p), fVal s p) /
    ((S.filter (fun s ↦ solves s p)).card : ℝ)

theorem meanSolverObj_def (p : ι) [DecidablePred (fun s ↦ solves s p)] :
    meanSolverObj S solves fVal p = (∑ s ∈ S.filter (fun s ↦ solves s p), fVal s p) /
      ((S.filter (fun s ↦ solves s p)).card : ℝ) := by
  unfold meanSolverObj
  congr 3; ext s; simp

theorem meanSolverObj_affine {p : ι} (a b : ℝ) (hex : ∃ s ∈ S, solves s p) :
    meanSolverObj S solves (fun s q ↦ a * fVal s q + b) p =
      a * meanSolverObj S solves fVal p + b := by
  classical
  obtain ⟨s₀, hs₀, hsol₀⟩ := hex
  have hne : (S.filter (fun s ↦ solves s p)).Nonempty := ⟨s₀, Finset.mem_filter.2 ⟨hs₀, hsol₀⟩⟩
  have hcard : ((S.filter (fun s ↦ solves s p)).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 hne.card_pos.ne'
  rw [meanSolverObj_def, meanSolverObj_def, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, nsmul_eq_mul, add_div, mul_div_assoc, mul_div_cancel_left₀ _ hcard]

/-- Scaled best-solver reference value `α * minSolverObj S solves fVal p`. -/
noncomputable def scaledMinSolverObj (α : ℝ) (p : ι) : ℝ :=
  α * minSolverObj S solves fVal p

theorem scaledMinSolverObj_def (α : ℝ) (p : ι) :
    scaledMinSolverObj S solves fVal α p = α * minSolverObj S solves fVal p := by
  unfold scaledMinSolverObj; rfl

theorem scaledMinSolverObj_le_minSolverObj {α : ℝ} {p : ι}
    (hα : (0 < α ∧ α ≤ 1 ∧ 0 ≤ minSolverObj S solves fVal p) ∨
      (1 ≤ α ∧ minSolverObj S solves fVal p ≤ 0)) :
    scaledMinSolverObj S solves fVal α p ≤ minSolverObj S solves fVal p := by
  rw [scaledMinSolverObj_def]
  rcases hα with ⟨_, hle, hnonneg⟩ | ⟨hle, hnonpos⟩
  · nlinarith
  · nlinarith

end ReferenceValues

/-! ### Section 2: Weak and Strong Quality Profiles -/

section QualityProfile
variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)

/-- Weak quality profile of solver `s` over benchmark suite `P` at relative tolerance `τ`:
fraction of `p ∈ P` solved by `s` with `fVal s p - fRef p ≤ τ * (fInit p - fRef p)`. -/
noncomputable def qualityProfile (s : σ) (τ : ℝ) : ℝ := by
  classical
  exact ((P.filter (fun p ↦ solves s p ∧
    fVal s p - fRef p ≤ τ * (fInit p - fRef p))).card : ℝ) / (P.card : ℝ)

theorem qualityProfile_def (s : σ) (τ : ℝ)
    [DecidablePred (fun p ↦ solves s p ∧ fVal s p - fRef p ≤ τ * (fInit p - fRef p))] :
    qualityProfile P solves fVal fInit fRef s τ = ((P.filter (fun p ↦ solves s p ∧
      fVal s p - fRef p ≤ τ * (fInit p - fRef p))).card : ℝ) / (P.card : ℝ) := by
  unfold qualityProfile
  congr 3; ext p; simp

@[simp] theorem qualityProfile_empty (s : σ) (τ : ℝ) :
    qualityProfile (∅ : Finset ι) solves fVal fInit fRef s τ = 0 := by
  classical simp [qualityProfile_def]

theorem qualityProfile_nonneg (s : σ) (τ : ℝ) :
    0 ≤ qualityProfile P solves fVal fInit fRef s τ := by
  classical rw [qualityProfile_def]; positivity

theorem qualityProfile_le_one (s : σ) (τ : ℝ) :
    qualityProfile P solves fVal fInit fRef s τ ≤ 1 := by
  classical rw [qualityProfile_def]; exact card_filter_div_le_one P _

theorem qualityProfile_le_successRate (s : σ) (τ : ℝ) [DecidablePred (solves s)] :
    qualityProfile P solves fVal fInit fRef s τ ≤
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [qualityProfile_def]
  exact card_filter_div_le P fun _ _ h ↦ h.1

/-- Monotonicity of `qualityProfile` in `τ` whenever `fInit p ≥ fRef p` on `P`. -/
theorem qualityProfile_mono {s : σ} (hgap : ∀ p ∈ P, fRef p ≤ fInit p) :
    Monotone (qualityProfile P solves fVal fInit fRef s) := by
  classical
  intro τ₁ τ₂ hτ
  rw [qualityProfile_def, qualityProfile_def]
  refine card_filter_div_le P fun p hp ⟨hsol, hle⟩ ↦ ⟨hsol, le_trans hle ?_⟩
  exact mul_le_mul_of_nonneg_right hτ (sub_nonneg.2 (hgap p hp))

/-- For `τ ≥ 1`, if `fVal s p ≤ fInit p` on solved problems and `fRef p ≤ fInit p`,
then `qualityProfile` equals the solver success rate `|(P.filter (solves s))| / |P|`. -/
theorem qualityProfile_eq_successRate_of_one_le {s : σ} {τ : ℝ} [DecidablePred (solves s)]
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (hdesc : ∀ p ∈ P, solves s p → fVal s p ≤ fInit p)
    (hτ : 1 ≤ τ) :
    qualityProfile P solves fVal fInit fRef s τ =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [qualityProfile_def]
  refine card_filter_div_eq P fun p hp ↦ ⟨fun h ↦ h.1, fun hsol ↦ ⟨hsol, ?_⟩⟩
  have h1 : fVal s p - fRef p ≤ 1 * (fInit p - fRef p) := by linarith [hdesc p hp hsol]
  exact le_trans h1 (mul_le_mul_of_nonneg_right hτ (sub_nonneg.2 (hgap p hp)))

/-- When `s` solves every `p ∈ P` with `fVal s p ≤ fInit p` and `fRef p ≤ fInit p`,
`qualityProfile` equals `1` for all `τ ≥ 1`. -/
theorem qualityProfile_eq_one_of_one_le {s : σ} {τ : ℝ} (hP : P.Nonempty)
    (hsol : ∀ p ∈ P, solves s p) (hgap : ∀ p ∈ P, fRef p ≤ fInit p)
    (hdesc : ∀ p ∈ P, fVal s p ≤ fInit p) (hτ : 1 ≤ τ) :
    qualityProfile P solves fVal fInit fRef s τ = 1 := by
  classical
  rw [qualityProfile_eq_successRate_of_one_le P solves fVal fInit fRef hgap
    (fun p hp _ ↦ hdesc p hp) hτ, Finset.filter_true_of_mem hsol]
  exact div_self (Nat.cast_ne_zero.2 hP.card_pos.ne')

/-- Under descent and `fRef p ≤ fInit p`, `qualityProfile ... s 1 < 1` holds iff `s` fails on
at least one problem in `P`. -/
theorem qualityProfile_one_lt_one_iff {s : σ} (hP : P.Nonempty)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (hdesc : ∀ p ∈ P, solves s p → fVal s p ≤ fInit p) :
    qualityProfile P solves fVal fInit fRef s 1 < 1 ↔ ∃ p ∈ P, ¬ solves s p := by
  classical
  rw [qualityProfile_eq_successRate_of_one_le P solves fVal fInit fRef hgap hdesc le_rfl,
    div_lt_one (by exact_mod_cast hP.card_pos), Nat.cast_lt]
  refine ⟨fun hlt ↦ ?_, fun ⟨p, hpP, hnsol⟩ ↦ Finset.card_lt_card
    ⟨Finset.filter_subset _ P, fun hsub ↦ hnsol (Finset.mem_filter.1 (hsub hpP)).2⟩⟩
  by_contra! hall
  rw [Finset.filter_true_of_mem hall] at hlt
  exact lt_irrefl _ hlt

/-- At `τ = 0`, when `fRef p ≤ fInit p` and `fRef p ≤ fVal s p`, `qualityProfile ... s 0` equals
the fraction of problems in `P` solved by `s` with `fVal s p = fRef p`. -/
theorem qualityProfile_zero_eq {s : σ}
    [DecidablePred (fun p ↦ solves s p ∧ fVal s p = fRef p)]
    (hlb : ∀ p ∈ P, solves s p → fRef p ≤ fVal s p) :
    qualityProfile P solves fVal fInit fRef s 0 =
      ((P.filter (fun p ↦ solves s p ∧ fVal s p = fRef p)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [qualityProfile_def]
  refine card_filter_div_eq P fun p hp ↦ ⟨fun ⟨hsol, hle⟩ ↦ ⟨hsol, ?_⟩, fun ⟨hsol, heq⟩ ↦ ?_⟩
  · simp only [zero_mul, sub_nonpos] at hle
    exact le_antisymm hle (hlb p hp hsol)
  · simp [hsol, heq]

/-- Affine invariance of `qualityProfile` under `y ↦ a * y + b` for `a > 0`. -/
theorem qualityProfile_affine {a b : ℝ} (ha : 0 < a) (s : σ) (τ : ℝ) :
    qualityProfile P solves (fun s' p ↦ a * fVal s' p + b)
      (fun p ↦ a * fInit p + b) (fun p ↦ a * fRef p + b) s τ =
      qualityProfile P solves fVal fInit fRef s τ := by
  classical
  rw [qualityProfile_def, qualityProfile_def]
  refine card_filter_div_eq P fun p _ ↦ and_congr_right fun _ ↦ ?_
  have hlhs : (a * fVal s p + b) - (a * fRef p + b) = a * (fVal s p - fRef p) := by ring
  have hrhs : τ * ((a * fInit p + b) - (a * fRef p + b)) = a * (τ * (fInit p - fRef p)) := by ring
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ ha]

/-- Solver-set independence: `qualityProfile` depends only on `P`, `solves s`, `fVal s`, `fInit`,
and `fRef`, so changing the ambient solver set `S` leaves `qualityProfile` unchanged whenever
`fRef` does not depend on `S`. -/
theorem qualityProfile_eq_of_fRef_eq {fRef' : ι → ℝ} (href : ∀ p ∈ P, fRef p = fRef' p)
    (s : σ) (τ : ℝ) :
    qualityProfile P solves fVal fInit fRef s τ =
      qualityProfile P solves fVal fInit fRef' s τ := by
  classical
  rw [qualityProfile_def, qualityProfile_def]
  refine card_filter_div_eq P fun p hp ↦ ?_
  rw [href p hp]

/-- Strong quality profile of solver `s` relative to solver suite `S` and problem suite `P`:
replaces `fInit p` by `maxSolverObj S solves fVal p`. -/
noncomputable def strongQualityProfile (S : Finset σ) (s : σ) (τ : ℝ) : ℝ :=
  qualityProfile P solves fVal (maxSolverObj S solves fVal) fRef s τ

theorem strongQualityProfile_def (S : Finset σ) (s : σ) (τ : ℝ) :
    strongQualityProfile P solves fVal fRef S s τ =
      qualityProfile P solves fVal (maxSolverObj S solves fVal) fRef s τ := by
  unfold strongQualityProfile; rfl

theorem strongQualityProfile_nonneg (S : Finset σ) (s : σ) (τ : ℝ) :
    0 ≤ strongQualityProfile P solves fVal fRef S s τ :=
  qualityProfile_nonneg P solves fVal _ fRef s τ

theorem strongQualityProfile_le_one (S : Finset σ) (s : σ) (τ : ℝ) :
    strongQualityProfile P solves fVal fRef S s τ ≤ 1 :=
  qualityProfile_le_one P solves fVal _ fRef s τ

theorem strongQualityProfile_mono {S : Finset σ} {s : σ}
    (hgap : ∀ p ∈ P, fRef p ≤ maxSolverObj S solves fVal p) :
    Monotone (strongQualityProfile P solves fVal fRef S s) :=
  qualityProfile_mono P solves fVal _ fRef hgap

/-- Affine invariance of `strongQualityProfile` under `y ↦ a * y + b` for `a > 0`. -/
theorem strongQualityProfile_affine {S : Finset σ} {a b : ℝ} (ha : 0 < a)
    (hex : ∀ p ∈ P, ∃ s ∈ S, solves s p) (s : σ) (τ : ℝ) :
    strongQualityProfile P solves (fun s' p ↦ a * fVal s' p + b)
      (fun p ↦ a * fRef p + b) S s τ =
      strongQualityProfile P solves fVal fRef S s τ := by
  classical
  rw [strongQualityProfile_def, strongQualityProfile_def, qualityProfile_def, qualityProfile_def]
  refine card_filter_div_eq P fun p hp ↦ and_congr_right fun _ ↦ ?_
  rw [maxSolverObj_affine S solves fVal ha (hex p hp)]
  have hlhs : (a * fVal s p + b) - (a * fRef p + b) = a * (fVal s p - fRef p) := by ring
  have hrhs : τ * ((a * maxSolverObj S solves fVal p + b) - (a * fRef p + b)) =
      a * (τ * (maxSolverObj S solves fVal p - fRef p)) := by ring
  rw [hlhs, hrhs, mul_le_mul_iff_right₀ ha]

end QualityProfile

/-! ### Section 3: Sharp Completion Threshold `τ_M` -/

section ThresholdRatio
variable {σ ι : Type*} (S : Finset σ) (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)

/-- Maximum normalized quality gap `(fVal s p - fRef p) / (fInit p - fRef p)` over all solved
pairs `(s, p) ∈ S × P`, or `0` if empty. -/
noncomputable def maxQualityGapRatio : ℝ := by
  classical
  exact if h : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty then
    ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).sup' h
      (fun sp ↦ (fVal sp.1 sp.2 - fRef sp.2) / (fInit sp.2 - fRef sp.2))
  else 0

theorem maxQualityGapRatio_def [DecidablePred (fun sp : σ × ι ↦ solves sp.1 sp.2)]
    (h : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty) :
    maxQualityGapRatio S P solves fVal fInit fRef =
      ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).sup' h
        (fun sp ↦ (fVal sp.1 sp.2 - fRef sp.2) / (fInit sp.2 - fRef sp.2)) := by
  unfold maxQualityGapRatio
  split_ifs with h'
  · congr 1; ext sp; simp
  · exact absurd (by convert h using 1; ext sp; simp) h'

theorem div_gap_le_maxQualityGapRatio {s : σ} {p : ι}
    (hs : s ∈ S) (hp : p ∈ P) (hsol : solves s p) :
    (fVal s p - fRef p) / (fInit p - fRef p) ≤ maxQualityGapRatio S P solves fVal fInit fRef := by
  classical
  have hm : (s, p) ∈ (S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2) :=
    Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs, hp⟩, hsol⟩
  rw [maxQualityGapRatio_def S P solves fVal fInit fRef ⟨(s, p), hm⟩]
  exact Finset.le_sup' (fun sp : σ × ι ↦ (fVal sp.1 sp.2 - fRef sp.2) / (fInit sp.2 - fRef sp.2)) hm

theorem maxQualityGapRatio_le_one (hex : ∃ s ∈ S, ∃ p ∈ P, solves s p)
    (hpos : ∀ p ∈ P, fRef p < fInit p) (hdesc : ∀ s ∈ S, ∀ p ∈ P, solves s p → fVal s p ≤ fInit p) :
    maxQualityGapRatio S P solves fVal fInit fRef ≤ 1 := by
  classical
  obtain ⟨s₀, hs₀, p₀, hp₀, hsol₀⟩ := hex
  have hne : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty :=
    ⟨(s₀, p₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs₀, hp₀⟩, hsol₀⟩⟩
  rw [maxQualityGapRatio_def S P solves fVal fInit fRef hne]
  refine Finset.sup'_le hne _ fun sp hsp ↦ ?_
  rcases Finset.mem_filter.1 hsp with ⟨hprod, hsol⟩
  rcases Finset.mem_product.1 hprod with ⟨hs, hp⟩
  rw [div_le_one (sub_pos.2 (hpos sp.2 hp))]
  linarith [hdesc sp.1 hs sp.2 hp hsol]

/-- For every `τ ≥ maxQualityGapRatio` and every `s ∈ S`, `qualityProfile` equals the solver
success rate whenever `fRef p < fInit p` on `P`. -/
theorem qualityProfile_eq_successRate_of_maxQualityGapRatio_le {s : σ} {τ : ℝ}
    [DecidablePred (solves s)] (hs : s ∈ S) (hpos : ∀ p ∈ P, fRef p < fInit p)
    (hτ : maxQualityGapRatio S P solves fVal fInit fRef ≤ τ) :
    qualityProfile P solves fVal fInit fRef s τ =
      ((P.filter (solves s)).card : ℝ) / (P.card : ℝ) := by
  classical
  rw [qualityProfile_def]
  refine card_filter_div_eq P fun p hp ↦ ⟨fun h ↦ h.1, fun hsol ↦ ⟨hsol, ?_⟩⟩
  have hdiv := le_trans (div_gap_le_maxQualityGapRatio S P solves fVal fInit fRef hs hp hsol) hτ
  exact (div_le_iff₀ (sub_pos.2 (hpos p hp))).1 hdiv

/-- Sharp threshold equivalence: when `S` and `P` are nonempty, every solver in `S` solves every
problem in `P`, and `fRef p < fInit p` for all `p ∈ P`, every solver has `qualityProfile = 1`
at `τ` if and only if `maxQualityGapRatio ≤ τ`. -/
theorem forall_qualityProfile_eq_one_iff_maxQualityGapRatio_le {τ : ℝ}
    (hS : S.Nonempty) (hP : P.Nonempty) (hsol : ∀ s ∈ S, ∀ p ∈ P, solves s p)
    (hpos : ∀ p ∈ P, fRef p < fInit p) :
    (∀ s ∈ S, qualityProfile P solves fVal fInit fRef s τ = 1) ↔
      maxQualityGapRatio S P solves fVal fInit fRef ≤ τ := by
  classical
  refine ⟨fun hall ↦ ?_, fun hτ s hs ↦ ?_⟩
  · obtain ⟨s₀, hs₀⟩ := hS
    obtain ⟨p₀, hp₀⟩ := hP
    have hne : ((S ×ˢ P).filter (fun sp ↦ solves sp.1 sp.2)).Nonempty :=
      ⟨(s₀, p₀), Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨hs₀, hp₀⟩, hsol s₀ hs₀ p₀ hp₀⟩⟩
    rw [maxQualityGapRatio_def S P solves fVal fInit fRef hne]
    refine Finset.sup'_le hne _ fun sp hsp ↦ ?_
    rcases Finset.mem_filter.1 hsp with ⟨hprod, _⟩
    rcases Finset.mem_product.1 hprod with ⟨hs, hp⟩
    have h1 := hall sp.1 hs
    rw [qualityProfile_def,
      div_eq_iff (Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos ⟨p₀, hp₀⟩).ne'),
      one_mul, Nat.cast_inj, Finset.card_filter_eq_iff] at h1
    exact (div_le_iff₀ (sub_pos.2 (hpos sp.2 hp))).2 (h1 sp.2 hp).2
  · rw [qualityProfile_eq_successRate_of_maxQualityGapRatio_le S P solves fVal fInit fRef hs
      hpos hτ, Finset.filter_true_of_mem (hsol s hs)]
    exact div_self (Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos hP).ne')

end ThresholdRatio

/-! ### Section 4: Power-Scaled and General Reparametrized Quality Profiles -/

section ScalingAndReparam
variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)

/-- Power-scaled quality profile `[Q_s(τ^{r₁})]^{r₂}` for exponents `r₁, r₂ > 0`. -/
noncomputable def scaledQualityProfile (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) : ℝ :=
  (qualityProfile P solves fVal fInit fRef s (τ ^ r₁)) ^ r₂

theorem scaledQualityProfile_def (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ =
      (qualityProfile P solves fVal fInit fRef s (τ ^ r₁)) ^ r₂ := by
  unfold scaledQualityProfile; rfl

theorem scaledQualityProfile_nonneg (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    0 ≤ scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ :=
  Real.rpow_nonneg (qualityProfile_nonneg P solves fVal fInit fRef s _) r₂

theorem scaledQualityProfile_le_one {r₂ : ℝ} (hr₂ : 0 ≤ r₂) (r₁ : ℝ) (s : σ) (τ : ℝ) :
    scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ ≤ 1 :=
  Real.rpow_le_one (qualityProfile_nonneg P solves fVal fInit fRef s _)
    (qualityProfile_le_one P solves fVal fInit fRef s _) hr₂

/-- Increasing `r₁` compresses `τ^{r₁}` for `τ ∈ (0, 1)` and hence decreases `Q_s(τ^{r₁})`
whenever `fInit p ≥ fRef p`. -/
theorem qualityProfile_rpow_anti_exponent {s : σ} {τ r₁ r₁' : ℝ}
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (hr : r₁ ≤ r₁') :
    qualityProfile P solves fVal fInit fRef s (τ ^ r₁') ≤
      qualityProfile P solves fVal fInit fRef s (τ ^ r₁) :=
  qualityProfile_mono P solves fVal fInit fRef hgap (Real.rpow_le_rpow_of_exponent_ge hτ0 hτ1 hr)

/-- Increasing `r₂` decreases `[Q_s(τ^{r₁})]^{r₂}` since `0 ≤ Q_s(τ^{r₁}) ≤ 1`. -/
theorem scaledQualityProfile_anti_r2 {r₁ r₂ r₂' : ℝ} (hr₂ : 0 ≤ r₂) (hr : r₂ ≤ r₂')
    (s : σ) (τ : ℝ) :
    scaledQualityProfile P solves fVal fInit fRef r₁ r₂' s τ ≤
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ :=
  Real.rpow_le_rpow_of_exponent_ge' (qualityProfile_nonneg P solves fVal fInit fRef s _)
    (qualityProfile_le_one P solves fVal fInit fRef s _) hr₂ hr

/-- Pointwise ranking invariance in `r₂ > 0`: `[Q_s(τ^{r₁})]^{r₂} ≤ [Q_t(τ^{r₁})]^{r₂}` holds
if and only if `Q_s(τ^{r₁}) ≤ Q_t(τ^{r₁})`. -/
theorem scaledQualityProfile_le_iff_qualityProfile_rpow_le {r₁ r₂ : ℝ} (hr₂ : 0 < r₂)
    (s t : σ) (τ : ℝ) :
    scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ ≤
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ t τ ↔
      qualityProfile P solves fVal fInit fRef s (τ ^ r₁) ≤
        qualityProfile P solves fVal fInit fRef t (τ ^ r₁) :=
  Real.rpow_le_rpow_iff (qualityProfile_nonneg P solves fVal fInit fRef s _)
    (qualityProfile_nonneg P solves fVal fInit fRef t _) hr₂

/-- Subinterval ranking invariance under `(r₁, r₂)`: `Q_s(u) ≤ Q_t(u)` for all `u ∈ [τ_ℓ, τ_u]`
inside `[0, ∞)` holds iff `[Q_s(τ^{r₁})]^{r₂} ≤ [Q_t(τ^{r₁})]^{r₂}` for all
`τ ∈ [τ_ℓ^{1/r₁}, τ_u^{1/r₁}]`. -/
theorem scaledQualityProfile_le_on_rpow_Icc_iff {r₁ r₂ τ_l τ_u : ℝ}
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (h0 : 0 ≤ τ_l) (hu : 0 ≤ τ_u) (s t : σ) :
    (∀ τ ∈ Set.Icc (τ_l ^ (1 / r₁)) (τ_u ^ (1 / r₁)),
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfile P solves fVal fInit fRef r₁ r₂ t τ) ↔
      (∀ u ∈ Set.Icc τ_l τ_u,
        qualityProfile P solves fVal fInit fRef s u ≤
          qualityProfile P solves fVal fInit fRef t u) := by
  refine ⟨fun h u ⟨hu_l, hu_u⟩ ↦ ?_, fun h τ ⟨hτ_l, hτ_u⟩ ↦ ?_⟩
  · have hu0 : 0 ≤ u := le_trans h0 hu_l
    have hmem : u ^ (1 / r₁) ∈ Set.Icc (τ_l ^ (1 / r₁)) (τ_u ^ (1 / r₁)) :=
      ⟨Real.rpow_le_rpow h0 hu_l (by positivity), Real.rpow_le_rpow hu0 hu_u (by positivity)⟩
    have hsc := (scaledQualityProfile_le_iff_qualityProfile_rpow_le P solves fVal fInit fRef
      hr₂ s t (u ^ (1 / r₁))).1 (h (u ^ (1 / r₁)) hmem)
    rwa [← Real.rpow_mul hu0, one_div_mul_cancel hr₁.ne', Real.rpow_one] at hsc
  · have hτ0 : 0 ≤ τ := le_trans (Real.rpow_nonneg h0 _) hτ_l
    have hpow_l : τ_l ≤ τ ^ r₁ := by
      have := Real.rpow_le_rpow (Real.rpow_nonneg h0 _) hτ_l hr₁.le
      rwa [← Real.rpow_mul h0, one_div_mul_cancel hr₁.ne', Real.rpow_one] at this
    have hpow_u : τ ^ r₁ ≤ τ_u := by
      have := Real.rpow_le_rpow hτ0 hτ_u hr₁.le
      rwa [← Real.rpow_mul hu, one_div_mul_cancel hr₁.ne', Real.rpow_one] at this
    exact (scaledQualityProfile_le_iff_qualityProfile_rpow_le P solves fVal fInit fRef
      hr₂ s t τ).2 (h (τ ^ r₁) ⟨hpow_l, hpow_u⟩)

/-- Global ranking invariance on `[0, 1]` under any positive exponents `r₁, r₂ > 0`. -/
theorem scaledQualityProfile_le_on_unit_iff {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (s t : σ) :
    (∀ τ ∈ Set.Icc (0 : ℝ) 1,
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfile P solves fVal fInit fRef r₁ r₂ t τ) ↔
      (∀ u ∈ Set.Icc (0 : ℝ) 1,
        qualityProfile P solves fVal fInit fRef s u ≤
          qualityProfile P solves fVal fInit fRef t u) := by
  have h := scaledQualityProfile_le_on_rpow_Icc_iff P solves fVal fInit fRef
    hr₁ hr₂ le_rfl zero_le_one s t
  rwa [Real.zero_rpow (one_div_ne_zero hr₁.ne'), Real.one_rpow] at h

/-- Affine invariance of `scaledQualityProfile` under `y ↦ a * y + b` for `a > 0`. -/
theorem scaledQualityProfile_affine {a b : ℝ} (ha : 0 < a) (r₁ r₂ : ℝ) (s : σ) (τ : ℝ) :
    scaledQualityProfile P solves (fun s' p ↦ a * fVal s' p + b)
      (fun p ↦ a * fInit p + b) (fun p ↦ a * fRef p + b) r₁ r₂ s τ =
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ := by
  simp only [scaledQualityProfile_def, qualityProfile_affine P solves fVal fInit fRef ha]

/-- Generalized monotone-reparametrized quality profile `φ₂ (Q_s (φ₁ τ))`. -/
noncomputable def reparamQualityProfile (φ₁ φ₂ : ℝ → ℝ) (s : σ) (τ : ℝ) : ℝ :=
  φ₂ (qualityProfile P solves fVal fInit fRef s (φ₁ τ))

theorem reparamQualityProfile_def (φ₁ φ₂ : ℝ → ℝ) (s : σ) (τ : ℝ) :
    reparamQualityProfile P solves fVal fInit fRef φ₁ φ₂ s τ =
      φ₂ (qualityProfile P solves fVal fInit fRef s (φ₁ τ)) := by
  unfold reparamQualityProfile; rfl

theorem reparamQualityProfile_le_iff {φ₁ φ₂ : ℝ → ℝ} (hφ₂ : StrictMono φ₂) (s t : σ) (τ : ℝ) :
    reparamQualityProfile P solves fVal fInit fRef φ₁ φ₂ s τ ≤
      reparamQualityProfile P solves fVal fInit fRef φ₁ φ₂ t τ ↔
      qualityProfile P solves fVal fInit fRef s (φ₁ τ) ≤
        qualityProfile P solves fVal fInit fRef t (φ₁ τ) :=
  hφ₂.le_iff_le

end ScalingAndReparam

/-! ### Section 5: Base-10 Logarithmic Accuracy Bound -/

section LogAccuracy

/-- Base-10 logarithmic order-of-magnitude accuracy bound: if `0 < fVal - fRef` and
`fVal - fRef ≤ τ ^ r₁ * (fInit - fRef)` with `0 < fInit - fRef` and `0 < τ`, then
`-r₁ * logb 10 τ ≤ -logb 10 ((fVal - fRef) / (fInit - fRef))`. -/
theorem log10_gap_ratio_le {fVal fInit fRef τ r₁ : ℝ}
    (hτ : 0 < τ) (hgap : fRef < fInit) (hstrict : fRef < fVal)
    (hle : fVal - fRef ≤ τ ^ r₁ * (fInit - fRef)) :
    -(r₁ * Real.logb 10 τ) ≤ -Real.logb 10 ((fVal - fRef) / (fInit - fRef)) := by
  have h10 : (1 : ℝ) < 10 := by norm_num
  have hpos_num : 0 < fVal - fRef := sub_pos.2 hstrict
  have hpos_den : 0 < fInit - fRef := sub_pos.2 hgap
  have hdiv : (fVal - fRef) / (fInit - fRef) ≤ τ ^ r₁ := (div_le_iff₀ hpos_den).2 hle
  have hlog := Real.logb_le_logb_of_le h10 (div_pos hpos_num hpos_den) hdiv
  rw [Real.logb_rpow_eq_mul_logb_of_pos hτ] at hlog
  linarith

end LogAccuracy

/-! ### Section 6: Area Under the Quality Profile Curve -/

section AreaUnderProfile
variable {σ ι : Type*} (P : Finset ι) (solves : σ → ι → Prop)
  (fVal : σ → ι → ℝ) (fInit : ι → ℝ) (fRef : ι → ℝ)

/-- Area under the power-scaled quality profile `[Q_s(τ^{r₁})]^{r₂}` on `[0, 1]`. -/
noncomputable def qualityProfileArea (r₁ r₂ : ℝ) (s : σ) : ℝ :=
  ∫ τ in (0 : ℝ)..(1 : ℝ), scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ

theorem qualityProfileArea_def (r₁ r₂ : ℝ) (s : σ) :
    qualityProfileArea P solves fVal fInit fRef r₁ r₂ s =
      ∫ τ in (0 : ℝ)..(1 : ℝ), scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ := by
  unfold qualityProfileArea; rfl

theorem qualityProfileArea_nonneg (r₁ r₂ : ℝ) (s : σ) :
    0 ≤ qualityProfileArea P solves fVal fInit fRef r₁ r₂ s := by
  rw [qualityProfileArea_def]
  exact intervalIntegral.integral_nonneg zero_le_one fun τ _ ↦
    scaledQualityProfile_nonneg P solves fVal fInit fRef r₁ r₂ s τ

private lemma scaledQualityProfile_monotone_on_unit {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (s : σ) :
    MonotoneOn (scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s) (Set.uIcc 0 1) := by
  rw [Set.uIcc_of_le zero_le_one]
  intro τ₁ hτ₁ τ₂ hτ₂ hle
  refine Real.rpow_le_rpow (qualityProfile_nonneg P solves fVal fInit fRef s _) ?_ hr₂
  exact qualityProfile_mono P solves fVal fInit fRef hgap (Real.rpow_le_rpow hτ₁.1 hle hr₁)

theorem qualityProfileArea_le_one {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) (s : σ) :
    qualityProfileArea P solves fVal fInit fRef r₁ r₂ s ≤ 1 := by
  rw [qualityProfileArea_def]
  have hint : IntervalIntegrable (scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s)
      MeasureTheory.volume 0 1 :=
    (scaledQualityProfile_monotone_on_unit P solves fVal fInit fRef hr₁ hr₂ hgap
      s).intervalIntegrable
  have hle := intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const
    fun τ _ ↦ scaledQualityProfile_le_one P solves fVal fInit fRef hr₂ r₁ s τ
  simpa using hle

theorem qualityProfileArea_mono {r₁ r₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂)
    (hgap : ∀ p ∈ P, fRef p ≤ fInit p) {s t : σ}
    (hle : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s τ ≤
        scaledQualityProfile P solves fVal fInit fRef r₁ r₂ t τ) :
    qualityProfileArea P solves fVal fInit fRef r₁ r₂ s ≤
      qualityProfileArea P solves fVal fInit fRef r₁ r₂ t := by
  rw [qualityProfileArea_def, qualityProfileArea_def]
  have hs : IntervalIntegrable (scaledQualityProfile P solves fVal fInit fRef r₁ r₂ s)
      MeasureTheory.volume 0 1 :=
    (scaledQualityProfile_monotone_on_unit P solves fVal fInit fRef hr₁ hr₂ hgap
      s).intervalIntegrable
  have ht : IntervalIntegrable (scaledQualityProfile P solves fVal fInit fRef r₁ r₂ t)
      MeasureTheory.volume 0 1 :=
    (scaledQualityProfile_monotone_on_unit P solves fVal fInit fRef hr₁ hr₂ hgap
      t).intervalIntegrable
  exact intervalIntegral.integral_mono_on zero_le_one hs ht hle

private lemma indicator_Ici_monotoneOn (r : ℝ) :
    MonotoneOn (Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ))) (Set.uIcc 0 1) := by
  intro x _ y _ hxy
  simp only [Set.indicator]
  split_ifs with hx hy hy
  · exact le_rfl
  · exact absurd (le_trans hx hxy) hy
  · exact zero_le_one
  · exact le_rfl

private lemma integral_indicator_Ici_unit {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∫ τ in (0 : ℝ)..(1 : ℝ), Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ)) τ = 1 - r := by
  have hmono : IntervalIntegrable (Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ)))
      MeasureTheory.volume 0 1 := (indicator_Ici_monotoneOn r).intervalIntegrable
  have hr_mem : r ∈ Set.uIcc (0 : ℝ) 1 := Set.mem_uIcc.2 (Or.inl ⟨hr0, hr1⟩)
  rw [← intervalIntegral.integral_add_adjacent_intervals
      (hmono.mono_set (Set.uIcc_subset_uIcc Set.left_mem_uIcc hr_mem))
      (hmono.mono_set (Set.uIcc_subset_uIcc hr_mem Set.right_mem_uIcc))]
  have hleft : ∫ τ in (0 : ℝ)..r, Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ)) τ = 0 := by
    rw [intervalIntegral.integral_of_le hr0, MeasureTheory.integral_Ioc_eq_integral_Ioo,
      MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero]
    intro τ hτ
    exact Set.indicator_of_notMem (not_le.2 hτ.2) _
  have hright : ∫ τ in r..(1 : ℝ), Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ)) τ = 1 - r := by
    have heq : ∀ᵐ τ ∂MeasureTheory.volume, τ ∈ Set.uIoc r 1 →
        Set.indicator (Set.Ici r) (fun _ : ℝ ↦ (1 : ℝ)) τ = 1 := by
      refine Filter.Eventually.of_forall fun τ hτ ↦ ?_
      rw [Set.uIoc_of_le hr1] at hτ
      exact Set.indicator_of_mem (le_of_lt hτ.1) _
    rw [intervalIntegral.integral_congr_ae heq]
    simp
  linarith

/-- Closed-form area identity for `r₁ = r₂ = 1`: when `s` solves every `p ∈ P` with
`fRef p ≤ fVal s p ≤ fInit p` and `fRef p < fInit p`,
`qualityProfileArea ... 1 1 s = 1 - (1 / |P|) * ∑ p ∈ P, (fVal s p - fRef p) / (fInit p - fRef p)`.
-/
theorem qualityProfileArea_one_one_eq {s : σ} (hP : P.Nonempty)
    (hsol : ∀ p ∈ P, solves s p) (hpos : ∀ p ∈ P, fRef p < fInit p)
    (hlb : ∀ p ∈ P, fRef p ≤ fVal s p) (hub : ∀ p ∈ P, fVal s p ≤ fInit p) :
    qualityProfileArea P solves fVal fInit fRef 1 1 s =
      1 - (∑ p ∈ P, (fVal s p - fRef p) / (fInit p - fRef p)) / (P.card : ℝ) := by
  classical
  have hsum_eq : ∀ τ : ℝ, scaledQualityProfile P solves fVal fInit fRef 1 1 s τ =
      (∑ p ∈ P, Set.indicator (Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)))
        (fun _ : ℝ ↦ (1 : ℝ)) τ) / (P.card : ℝ) := by
    intro τ
    rw [scaledQualityProfile_def, Real.rpow_one, Real.rpow_one, qualityProfile_def]
    congr 1
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    have hiff : fVal s p - fRef p ≤ τ * (fInit p - fRef p) ↔
        τ ∈ Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)) := by
      simp only [Set.mem_Ici, div_le_iff₀ (sub_pos.2 (hpos p hp))]
    by_cases hcond : fVal s p - fRef p ≤ τ * (fInit p - fRef p)
    · simp [hsol p hp, hcond, Set.indicator_of_mem (hiff.1 hcond)]
    · have hnmem : τ ∉ Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)) :=
        fun hm ↦ hcond (hiff.2 hm)
      simp [hcond, Set.indicator_of_notMem hnmem]
  have hint_int : ∀ Q : Finset ι, IntervalIntegrable (fun τ ↦ ∑ p ∈ Q,
      Set.indicator (Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)))
        (fun _ : ℝ ↦ (1 : ℝ)) τ) MeasureTheory.volume 0 1 := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | insert b Q' hb ihQ =>
      simp only [Finset.sum_insert hb]
      exact ((indicator_Ici_monotoneOn _).intervalIntegrable).add ihQ
  have hint_sum : ∀ Q : Finset ι,
      ∫ τ in (0 : ℝ)..(1 : ℝ), ∑ p ∈ Q,
        Set.indicator (Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)))
          (fun _ : ℝ ↦ (1 : ℝ)) τ =
      ∑ p ∈ Q, ∫ τ in (0 : ℝ)..(1 : ℝ),
        Set.indicator (Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)))
          (fun _ : ℝ ↦ (1 : ℝ)) τ := by
    intro Q
    induction Q using Finset.induction_on with
    | empty => simp
    | insert a Q ha ih =>
      simp only [Finset.sum_insert ha]
      have ha_int : IntervalIntegrable
          (Set.indicator (Set.Ici ((fVal s a - fRef a) / (fInit a - fRef a)))
            (fun _ : ℝ ↦ (1 : ℝ))) MeasureTheory.volume 0 1 :=
        (indicator_Ici_monotoneOn _).intervalIntegrable
      rw [intervalIntegral.integral_add ha_int (hint_int Q), ih]
  have hterm : ∀ p ∈ P,
      ∫ τ in (0 : ℝ)..(1 : ℝ), Set.indicator (Set.Ici ((fVal s p - fRef p) / (fInit p - fRef p)))
        (fun _ : ℝ ↦ (1 : ℝ)) τ = 1 - (fVal s p - fRef p) / (fInit p - fRef p) := by
    intro p hp
    refine integral_indicator_Ici_unit ?_ ?_
    · exact div_nonneg (sub_nonneg.2 (hlb p hp)) (sub_pos.2 (hpos p hp)).le
    · rw [div_le_one (sub_pos.2 (hpos p hp))]; linarith [hub p hp]
  rw [qualityProfileArea_def, intervalIntegral.integral_congr (fun τ _ ↦ hsum_eq τ),
    intervalIntegral.integral_div, hint_sum P, Finset.sum_congr rfl hterm,
    Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    mul_one, sub_div, div_self (Nat.cast_ne_zero.2 (Finset.Nonempty.card_pos hP).ne')]

end AreaUnderProfile

/-! ### Section 7: Concrete `Fin 2 × Fin 2` Benchmark Witness -/

section Witness

/-- Non-vacuity and exact evaluation witness on `Fin 2 × Fin 2` for `minSolverObj`,
`maxSolverObj`, `meanSolverObj`, `maxQualityGapRatio`, `qualityProfile`, and
`qualityProfileArea`. -/
theorem qualityProfile_fin2_witness :
    let S : Finset (Fin 2) := Finset.univ
    let solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
    let fInit : Fin 2 → ℝ := fun _ ↦ 10
    let fVal : Fin 2 → Fin 2 → ℝ := fun s p ↦
      if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
    let fRef := minSolverObj S solves fVal
    fRef 0 = 2 ∧ fRef 1 = 2 ∧
    maxSolverObj S solves fVal 0 = 6 ∧ maxSolverObj S solves fVal 1 = 4 ∧
    meanSolverObj S solves fVal 0 = 4 ∧ meanSolverObj S solves fVal 1 = 3 ∧
    maxQualityGapRatio S S solves fVal fInit fRef = 1 / 2 ∧
    qualityProfile S solves fVal fInit fRef 0 0 = 1 / 2 ∧
    qualityProfile S solves fVal fInit fRef 0 (1 / 4) = 1 ∧
    qualityProfile S solves fVal fInit fRef 1 0 = 1 / 2 ∧
    qualityProfile S solves fVal fInit fRef 1 (1 / 2) = 1 ∧
    qualityProfileArea S solves fVal fInit fRef 1 1 0 = 7 / 8 ∧
    qualityProfileArea S solves fVal fInit fRef 1 1 1 = 3 / 4 := by
  classical
  set S : Finset (Fin 2) := Finset.univ
  set solves : Fin 2 → Fin 2 → Prop := fun _ _ ↦ True
  set fInit : Fin 2 → ℝ := fun _ ↦ 10
  set fVal : Fin 2 → Fin 2 → ℝ := fun s p ↦
    if p = 0 then (if s = 0 then 2 else 6) else (if s = 0 then 4 else 2)
  have href0 : minSolverObj S solves fVal 0 = 2 := by
    refine le_antisymm ?_ (le_minSolverObj S solves fVal ⟨0, Finset.mem_univ _, trivial⟩
      fun s _ _ ↦ by fin_cases s <;> norm_num [fVal])
    simpa [fVal] using minSolverObj_le S solves fVal
      (Finset.mem_univ (0 : Fin 2)) (s := 0) (p := 0) trivial
  have href1 : minSolverObj S solves fVal 1 = 2 := by
    refine le_antisymm ?_ (le_minSolverObj S solves fVal ⟨1, Finset.mem_univ _, trivial⟩
      fun s _ _ ↦ by fin_cases s <;> norm_num [fVal])
    simpa [fVal] using minSolverObj_le S solves fVal
      (Finset.mem_univ (1 : Fin 2)) (s := 1) (p := 1) trivial
  have hmax0 : maxSolverObj S solves fVal 0 = 6 := by
    refine le_antisymm (maxSolverObj_le S solves fVal ⟨1, Finset.mem_univ _, trivial⟩
      fun s _ _ ↦ by fin_cases s <;> norm_num [fVal]) ?_
    simpa [fVal] using le_maxSolverObj S solves fVal
      (Finset.mem_univ (1 : Fin 2)) (s := 1) (p := 0) trivial
  have hmax1 : maxSolverObj S solves fVal 1 = 4 := by
    refine le_antisymm (maxSolverObj_le S solves fVal ⟨0, Finset.mem_univ _, trivial⟩
      fun s _ _ ↦ by fin_cases s <;> norm_num [fVal]) ?_
    simpa [fVal] using le_maxSolverObj S solves fVal
      (Finset.mem_univ (0 : Fin 2)) (s := 0) (p := 1) trivial
  have hmean0 : meanSolverObj S solves fVal 0 = 4 := by
    rw [meanSolverObj_def, Finset.filter_true_of_mem (fun _ _ ↦ trivial)]
    simp [S, Fin.sum_univ_two, fVal]; norm_num
  have hmean1 : meanSolverObj S solves fVal 1 = 3 := by
    rw [meanSolverObj_def, Finset.filter_true_of_mem (fun _ _ ↦ trivial)]
    simp [S, Fin.sum_univ_two, fVal]; norm_num
  have hgap : ∀ p ∈ S, minSolverObj S solves fVal p < fInit p := by
    intro p _; fin_cases p <;> norm_num [href0, href1, fInit]
  have htauM : maxQualityGapRatio S S solves fVal fInit
      (minSolverObj S solves fVal) = 1 / 2 := by
    refine le_antisymm ?_ ?_
    · have hne : ((S ×ˢ S).filter (fun sp : Fin 2 × Fin 2 ↦ solves sp.1 sp.2)).Nonempty :=
        ⟨(0, 0), Finset.mem_filter.2
          ⟨Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_univ _⟩, trivial⟩⟩
      rw [maxQualityGapRatio_def _ _ _ _ _ _ hne]
      refine Finset.sup'_le hne _ fun sp _ ↦ ?_
      rcases sp with ⟨s, p⟩
      fin_cases s <;> fin_cases p <;> norm_num [fVal, fInit, href0, href1]
    · have hle := div_gap_le_maxQualityGapRatio S S solves fVal fInit
        (minSolverObj S solves fVal)
        (Finset.mem_univ (1 : Fin 2)) (Finset.mem_univ (0 : Fin 2)) trivial
      norm_num [fVal, fInit, href0] at hle
      exact hle
  have hq00 : qualityProfile S solves fVal fInit
      (minSolverObj S solves fVal) 0 0 = 1 / 2 := by
    rw [qualityProfile_def]
    have hf : S.filter (fun p ↦ solves 0 p ∧
        fVal 0 p - minSolverObj S solves fVal p ≤
          0 * (fInit p - minSolverObj S solves fVal p)) = {0} := by
      ext p; fin_cases p <;> simp [S, solves, fVal, fInit, href0, href1]; norm_num
    rw [hf]; norm_num [S]
  have hq01 : qualityProfile S solves fVal fInit
      (minSolverObj S solves fVal) 0 (1 / 4) = 1 := by
    rw [qualityProfile_def]
    have hf : S.filter (fun p ↦ solves 0 p ∧
        fVal 0 p - minSolverObj S solves fVal p ≤
          (1 / 4) * (fInit p - minSolverObj S solves fVal p)) = S := by
      ext p; fin_cases p <;> simp [S, solves, fVal, fInit, href0, href1] <;> norm_num
    rw [hf]; norm_num [S]
  have hq10 : qualityProfile S solves fVal fInit
      (minSolverObj S solves fVal) 1 0 = 1 / 2 := by
    rw [qualityProfile_def]
    have hf : S.filter (fun p ↦ solves 1 p ∧
        fVal 1 p - minSolverObj S solves fVal p ≤
          0 * (fInit p - minSolverObj S solves fVal p)) = {1} := by
      ext p; fin_cases p <;> simp [S, solves, fVal, fInit, href0, href1]; norm_num
    rw [hf]; norm_num [S]
  have hq11 : qualityProfile S solves fVal fInit
      (minSolverObj S solves fVal) 1 (1 / 2) = 1 := by
    exact (forall_qualityProfile_eq_one_iff_maxQualityGapRatio_le S S solves fVal fInit
      (minSolverObj S solves fVal) Finset.univ_nonempty Finset.univ_nonempty
      (fun _ _ _ _ ↦ trivial) hgap).2 (by rw [htauM]) 1 (Finset.mem_univ _)
  have ha0 : qualityProfileArea S solves fVal fInit
      (minSolverObj S solves fVal) 1 1 0 = 7 / 8 := by
    rw [qualityProfileArea_one_one_eq S solves fVal fInit (minSolverObj S solves fVal)
      Finset.univ_nonempty (fun _ _ ↦ trivial) hgap
      (fun p _ ↦ by fin_cases p <;> norm_num [fVal, href0, href1])
      (fun p _ ↦ by fin_cases p <;> norm_num [fVal, fInit])]
    simp [S, Fin.sum_univ_two, fVal, fInit, href0, href1]; norm_num
  have ha1 : qualityProfileArea S solves fVal fInit
      (minSolverObj S solves fVal) 1 1 1 = 3 / 4 := by
    rw [qualityProfileArea_one_one_eq S solves fVal fInit (minSolverObj S solves fVal)
      Finset.univ_nonempty (fun _ _ ↦ trivial) hgap
      (fun p _ ↦ by fin_cases p <;> norm_num [fVal, href0, href1])
      (fun p _ ↦ by fin_cases p <;> norm_num [fVal, fInit])]
    simp [S, Fin.sum_univ_two, fVal, fInit, href0, href1]; norm_num
  exact ⟨href0, href1, hmax0, hmax1, hmean0, hmean1, htauM, hq00, hq01, hq10, hq11, ha0, ha1⟩

end Witness

end Optimization
