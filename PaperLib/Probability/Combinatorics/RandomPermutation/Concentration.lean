module

public import PaperLib.Probability.Combinatorics.RandomPermutation.Basic

import PaperLib.Probability.Concentration.UniformSubset
import TauCeti.MeasureTheory.Measure.Tail

/-!
# Transposition-Lipschitz Concentration on Uniform Random Permutations

McDiarmid–Maurey exponential concentration for real-valued observables on a uniform random
permutation $\sigma \in \mathfrak{S}_\alpha = \mathrm{Perm}(\alpha)$ under
`Equiv.Perm.uniformMeasure α`:

1. **Transposition-Lipschitz observables**: `Equiv.Perm.IsTranspositionLipschitz` via right
   multiplication by transpositions, equivalence with left multiplication by transpositions
   (`Equiv.Perm.isTranspositionLipschitz_iff_mulLeft`), transport across type equivalences
   (`Equiv.Perm.IsTranspositionLipschitz.comp_permCongr`), algebraic closure properties, and
   constancy of $0$-Lipschitz maps on finite types
   (`Equiv.Perm.IsTranspositionLipschitz.eq_of_zero`).
2. **Centered MGF and sub-Gaussian tail bounds**: Coordinate-exposure induction on
   `Perm (Fin n)` via `Equiv.Perm.decomposeFin`, fiberwise transposition coupling, and
   `ProbabilityTheory.finset_exp_mul_sub_mean_le`, transported to arbitrary `[Fintype α]` to give
   the centered exponential moment bound
   (`Equiv.Perm.IsTranspositionLipschitz.mgf_sub_integral_uniformMeasure_le`), one-sided and
   two-sided Chernoff tail bounds
   (`Equiv.Perm.IsTranspositionLipschitz.uniformMeasure_real_sub_integral_ge_le`,
   `Equiv.Perm.IsTranspositionLipschitz.uniformMeasure_real_abs_sub_integral_ge_le`), and the
   uniform linear-scale deviation corollary
   (`Equiv.Perm.exists_pos_uniformMeasure_real_abs_sub_integral_gt_mul_card_le`).
3. **Fixed-point count benchmark and sharpness**: Every finite type has $2$-transposition-Lipschitz
   fixed-point count (`Equiv.Perm.isTranspositionLipschitz_fixedPointCount`), instantiated on
   `Perm (Fin 3)` together with sharpness refuting constant $1$
   (`Equiv.Perm.not_isTranspositionLipschitz_one_fixedPointCount_fin_three`).

## Main declarations

- `Equiv.Perm.IsTranspositionLipschitz`, `Equiv.Perm.isTranspositionLipschitz_def`,
  `Equiv.Perm.isTranspositionLipschitz_iff`, `Equiv.Perm.isTranspositionLipschitz_iff_mulLeft`,
  `Equiv.Perm.IsTranspositionLipschitz.comp_permCongr`,
  `Equiv.Perm.isTranspositionLipschitz_comp_permCongr_iff`.
- `Equiv.Perm.IsTranspositionLipschitz.nonneg`, `Equiv.Perm.IsTranspositionLipschitz.mono`,
  `Equiv.Perm.IsTranspositionLipschitz.neg`, `Equiv.Perm.IsTranspositionLipschitz.add`,
  `Equiv.Perm.IsTranspositionLipschitz.const_mul`, `Equiv.Perm.isTranspositionLipschitz_const`,
  `Equiv.Perm.IsTranspositionLipschitz.eq_of_zero`.
- `Equiv.Perm.IsTranspositionLipschitz.mgf_sub_integral_uniformMeasure_le`,
  `Equiv.Perm.IsTranspositionLipschitz.uniformMeasure_real_sub_integral_ge_le`,
  `Equiv.Perm.IsTranspositionLipschitz.uniformMeasure_real_abs_sub_integral_ge_le`,
  `Equiv.Perm.exists_pos_uniformMeasure_real_abs_sub_integral_gt_mul_card_le`.
- `Equiv.Perm.isTranspositionLipschitz_fixedPointCount`,
  `Equiv.Perm.isTranspositionLipschitz_fixedPointCount_fin_three`,
  `Equiv.Perm.not_isTranspositionLipschitz_one_fixedPointCount_fin_three`.

## References

* Stijn Cambie, Ian M. Wanless, *Avoiding a partial Latin square with an isotope of a given
  Latin square*, arXiv:2610.20008 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped Finset

namespace Equiv.Perm

section TranspositionLipschitz

/-- A real-valued observable $f : \mathrm{Perm}(\alpha) \to \mathbb{R}$ is
$c$-transposition-Lipschitz if right multiplication by any transposition $\mathrm{swap}(i, j)$
changes $f(\sigma)$ by at most $c$. -/
def IsTranspositionLipschitz {α : Type*} (c : ℝ) (f : Perm α → ℝ) : Prop :=
  ∀ (σ : Perm α) (i j : α), |f (σ * @Equiv.swap α (Classical.decEq α) i j) - f σ| ≤ c

/-- Definitional unfolding of `Equiv.Perm.IsTranspositionLipschitz`. -/
theorem isTranspositionLipschitz_def {α : Type*} [DecidableEq α] (c : ℝ) (f : Perm α → ℝ) :
    IsTranspositionLipschitz c f =
      (∀ (σ : Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ c) := by
  have hdec : Classical.decEq α = ‹DecidableEq α› := Subsingleton.elim _ _
  dsimp only [IsTranspositionLipschitz]
  rw [hdec]

/-- Characterization of `Equiv.Perm.IsTranspositionLipschitz` via right multiplication by
transpositions. -/
@[simp, grind =]
theorem isTranspositionLipschitz_iff {α : Type*} [DecidableEq α] {c : ℝ} {f : Perm α → ℝ} :
    IsTranspositionLipschitz c f ↔
      ∀ (σ : Perm α) (i j : α), |f (σ * Equiv.swap i j) - f σ| ≤ c := by
  rw [isTranspositionLipschitz_def]

private lemma swap_apply_mul {α : Type*} [DecidableEq α] (σ : Perm α) (i j : α) :
    Equiv.swap (σ i) (σ j) * σ = σ * Equiv.swap i j := by
  ext x
  by_cases hxi : x = i
  · subst hxi
    simp
  · by_cases hxj : x = j
    · subst hxj
      simp
    · simp [mul_apply, Equiv.swap_apply_of_ne_of_ne hxi hxj,
        Equiv.swap_apply_of_ne_of_ne (σ.injective.ne hxi) (σ.injective.ne hxj)]

/-- Left-multiplication characterization of `Equiv.Perm.IsTranspositionLipschitz`: right
multiplication by transpositions changes $f$ by at most $c$ if and only if left multiplication by
transpositions changes $f$ by at most $c$, via
$(u\;v)\sigma = \sigma(\sigma^{-1}(u)\;\sigma^{-1}(v))$. -/
theorem isTranspositionLipschitz_iff_mulLeft {α : Type*} [DecidableEq α] {c : ℝ}
    {f : Perm α → ℝ} :
    IsTranspositionLipschitz c f ↔
      ∀ (σ : Perm α) (u v : α), |f (Equiv.swap u v * σ) - f σ| ≤ c := by
  rw [isTranspositionLipschitz_iff]
  refine ⟨fun hf σ u v ↦ ?_, fun hleft σ i j ↦ ?_⟩
  · have hswap : Equiv.swap u v * σ = σ * Equiv.swap (σ.symm u) (σ.symm v) := by
      simpa using swap_apply_mul σ (σ.symm u) (σ.symm v)
    rw [hswap]
    exact hf σ (σ.symm u) (σ.symm v)
  · rw [← swap_apply_mul σ i j]
    exact hleft σ (σ i) (σ j)

private lemma permCongr_mul_swap {α β : Type*} [DecidableEq α] [DecidableEq β] (e : α ≃ β)
    (σ : Perm α) (i j : α) :
    e.permCongr (σ * Equiv.swap i j) = e.permCongr σ * Equiv.swap (e i) (e j) := by
  ext y
  by_cases hyi : e.symm y = i
  · have hy : y = e i := e.symm_apply_eq.mp hyi
    subst hy
    simp [Equiv.permCongr_apply]
  · by_cases hyj : e.symm y = j
    · have hy : y = e j := e.symm_apply_eq.mp hyj
      subst hy
      simp [Equiv.permCongr_apply]
    · have hnei : y ≠ e i := fun h ↦ hyi (by simpa using congrArg e.symm h)
      have hnej : y ≠ e j := fun h ↦ hyj (by simpa using congrArg e.symm h)
      simp [Equiv.permCongr_apply, mul_apply, Equiv.swap_apply_of_ne_of_ne hyi hyj,
        Equiv.swap_apply_of_ne_of_ne hnei hnej]

/-- Pulling back a real-valued observable along `Equiv.permCongr e` preserves
`Equiv.Perm.IsTranspositionLipschitz`. -/
theorem IsTranspositionLipschitz.comp_permCongr {α β : Type*} {c : ℝ} {f : Perm β → ℝ}
    (hf : IsTranspositionLipschitz c f) (e : α ≃ β) :
    IsTranspositionLipschitz c (fun σ : Perm α ↦ f (e.permCongr σ)) := by
  classical
  rw [isTranspositionLipschitz_iff] at hf ⊢
  intro σ i j
  rw [permCongr_mul_swap]
  exact hf (e.permCongr σ) (e i) (e j)

/-- Precomposing with `Equiv.permCongr e` preserves and reflects
`Equiv.Perm.IsTranspositionLipschitz`. -/
@[simp]
theorem isTranspositionLipschitz_comp_permCongr_iff {α β : Type*} (e : α ≃ β) {c : ℝ}
    {f : Perm β → ℝ} :
    IsTranspositionLipschitz c (fun σ : Perm α ↦ f (e.permCongr σ)) ↔
      IsTranspositionLipschitz c f := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.comp_permCongr e⟩
  have h' := h.comp_permCongr e.symm
  convert h' using 1
  ext τ
  congr 1
  ext x
  simp [Equiv.permCongr_apply]

/-- On a nonempty type $\alpha$, any transposition-Lipschitz constant is nonnegative. -/
theorem IsTranspositionLipschitz.nonneg {α : Type*} [Nonempty α] {c : ℝ} {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz c f) : 0 ≤ c := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact (abs_nonneg _).trans (hf 1 i i)

/-- Monotonicity of `Equiv.Perm.IsTranspositionLipschitz` in the Lipschitz bound $c$. -/
theorem IsTranspositionLipschitz.mono {α : Type*} {c c' : ℝ} {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz c f) (hcc' : c ≤ c') : IsTranspositionLipschitz c' f :=
  fun σ i j ↦ (hf σ i j).trans hcc'

/-- Negating a $c$-transposition-Lipschitz observable preserves the Lipschitz constant $c$. -/
theorem IsTranspositionLipschitz.neg {α : Type*} {c : ℝ} {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz c f) : IsTranspositionLipschitz c (fun σ ↦ -f σ) := by
  intro σ i j
  rw [show -f (σ * @Equiv.swap α (Classical.decEq α) i j) - -f σ =
      -(f (σ * @Equiv.swap α (Classical.decEq α) i j) - f σ) by ring, abs_neg]
  exact hf σ i j

/-- Adding a $c_1$-transposition-Lipschitz observable and a $c_2$-transposition-Lipschitz
observable yields a $(c_1 + c_2)$-transposition-Lipschitz observable. -/
theorem IsTranspositionLipschitz.add {α : Type*} {c₁ c₂ : ℝ} {f₁ f₂ : Perm α → ℝ}
    (hf₁ : IsTranspositionLipschitz c₁ f₁) (hf₂ : IsTranspositionLipschitz c₂ f₂) :
    IsTranspositionLipschitz (c₁ + c₂) (fun σ ↦ f₁ σ + f₂ σ) := by
  intro σ i j
  set τ : Perm α := @Equiv.swap α (Classical.decEq α) i j
  rw [show f₁ (σ * τ) + f₂ (σ * τ) - (f₁ σ + f₂ σ) =
      (f₁ (σ * τ) - f₁ σ) + (f₂ (σ * τ) - f₂ σ) by ring]
  exact (abs_add_le _ _).trans (add_le_add (hf₁ σ i j) (hf₂ σ i j))

/-- Scaling a $c$-transposition-Lipschitz observable by $a \in \mathbb{R}$ yields an
$(|a| c)$-transposition-Lipschitz observable. -/
theorem IsTranspositionLipschitz.const_mul {α : Type*} {c : ℝ} {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz c f) (a : ℝ) :
    IsTranspositionLipschitz (|a| * c) (fun σ ↦ a * f σ) := by
  intro σ i j
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_left (hf σ i j) (abs_nonneg a)

/-- Any constant function on $\mathrm{Perm}(\alpha)$ is $0$-transposition-Lipschitz. -/
theorem isTranspositionLipschitz_const {α : Type*} (b : ℝ) :
    IsTranspositionLipschitz 0 (fun _ : Perm α ↦ b) := by
  intro σ i j
  simp

/-- On a finite type $\alpha$, any $0$-transposition-Lipschitz function on $\mathrm{Perm}(\alpha)$
is constant across all permutations. -/
theorem IsTranspositionLipschitz.eq_of_zero {α : Type*} [Finite α] {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz 0 f) (σ τ : Perm α) : f σ = f τ := by
  classical
  have hf' := isTranspositionLipschitz_iff.mp hf
  suffices h1 : ∀ π : Perm α, f π = f 1 from (h1 σ).trans (h1 τ).symm
  intro π
  refine π.swap_induction_on' rfl fun ρ i j _ ih ↦ ?_
  have hstep : f (ρ * Equiv.swap i j) - f ρ = 0 := abs_nonpos_iff.mp (hf' ρ i j)
  linarith

end TranspositionLipschitz

section Concentration

private lemma decomposeFin_symm_mul_swap {n : ℕ} (p : Fin (n + 1)) (e : Perm (Fin n))
    (i j : Fin n) :
    decomposeFin.symm (p, e * Equiv.swap i j) =
      decomposeFin.symm (p, e) * Equiv.swap i.succ j.succ := by
  ext y
  refine Fin.cases ?_ (fun x ↦ ?_) y
  · have h0i : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
    have h0j : (0 : Fin (n + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
    simp [mul_apply, Equiv.swap_apply_of_ne_of_ne h0i h0j]
  · have hswap : Equiv.swap i.succ j.succ x.succ = (Equiv.swap i j x).succ := by
      by_cases hxi : x = i
      · subst hxi
        simp
      · by_cases hxj : x = j
        · subst hxj
          simp
        · have hxi' : x.succ ≠ i.succ := Fin.succ_inj.not.mpr hxi
          have hxj' : x.succ ≠ j.succ := Fin.succ_inj.not.mpr hxj
          simp [Equiv.swap_apply_of_ne_of_ne hxi hxj, Equiv.swap_apply_of_ne_of_ne hxi' hxj']
    rw [mul_apply, hswap, decomposeFin_symm_apply_succ, decomposeFin_symm_apply_succ, mul_apply]

private lemma decomposeFin_fst {n : ℕ} (σ : Perm (Fin (n + 1))) :
    (decomposeFin σ).1 = σ 0 := by
  have h := decomposeFin_symm_apply_zero (decomposeFin σ).1 (decomposeFin σ).2
  rw [Prod.mk.eta, decomposeFin.symm_apply_apply] at h
  exact h.symm

private lemma decomposeFin_symm_couple {n : ℕ} (p₁ p₂ : Fin (n + 1)) (e : Perm (Fin n)) :
    decomposeFin.symm (p₂, (decomposeFin (Equiv.swap p₁ p₂ * decomposeFin.symm (p₁, e))).2) =
      Equiv.swap p₁ p₂ * decomposeFin.symm (p₁, e) := by
  set τ : Perm (Fin (n + 1)) := Equiv.swap p₁ p₂ * decomposeFin.symm (p₁, e)
  have hfst : (decomposeFin τ).1 = p₂ := by
    rw [decomposeFin_fst]
    simp [τ, mul_apply]
  conv_lhs => rw [← hfst, Prod.mk.eta, decomposeFin.symm_apply_apply]

private def finCoupleEquiv {n : ℕ} (p₁ p₂ : Fin (n + 1)) : Perm (Fin n) ≃ Perm (Fin n) where
  toFun e := (decomposeFin (Equiv.swap p₁ p₂ * decomposeFin.symm (p₁, e))).2
  invFun e := (decomposeFin (Equiv.swap p₂ p₁ * decomposeFin.symm (p₂, e))).2
  left_inv e := by
    dsimp only
    rw [decomposeFin_symm_couple, Equiv.swap_comm p₂ p₁, Equiv.swap_mul_self_mul,
      decomposeFin.apply_symm_apply]
  right_inv e := by
    dsimp only
    rw [decomposeFin_symm_couple, Equiv.swap_comm p₁ p₂, Equiv.swap_mul_self_mul,
      decomposeFin.apply_symm_apply]

private lemma sum_perm_fin_succ {n : ℕ} (h : Perm (Fin (n + 1)) → ℝ) :
    ∑ σ : Perm (Fin (n + 1)), h σ =
      ∑ p : Fin (n + 1), ∑ e : Perm (Fin n), h (decomposeFin.symm (p, e)) := by
  rw [← Equiv.sum_comp decomposeFin.symm, Fintype.sum_prod_type]

private lemma fin_mgf_le {n : ℕ} {c : ℝ} {f : Perm (Fin n) → ℝ} (hc : 0 ≤ c)
    (hf : IsTranspositionLipschitz c f) (t : ℝ) :
    (∑ σ : Perm (Fin n), Real.exp (t * (f σ - (∑ τ : Perm (Fin n), f τ) / (n.factorial : ℝ)))) /
      (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * t ^ 2 * c ^ 2 / 8) := by
  induction n with
  | zero => simp
  | succ n ih =>
    set μ : ℝ := (∑ τ : Perm (Fin (n + 1)), f τ) / ((n + 1).factorial : ℝ)
    set m : Fin (n + 1) → ℝ := fun p ↦
      (∑ e : Perm (Fin n), f (decomposeFin.symm (p, e))) / (n.factorial : ℝ)
    have hfac : ((n + 1).factorial : ℝ) = ((n + 1 : ℕ) : ℝ) * (n.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    have hμ_eq : μ = (∑ p : Fin (n + 1), m p) / ((n + 1 : ℕ) : ℝ) := by
      dsimp only [μ, m]
      rw [sum_perm_fin_succ, hfac, ← Finset.sum_div, div_div, mul_comm ((n + 1 : ℕ) : ℝ)]
    have hsplit :
        (∑ σ : Perm (Fin (n + 1)), Real.exp (t * (f σ - μ))) / ((n + 1).factorial : ℝ) =
          (∑ p : Fin (n + 1), Real.exp (t * (m p - μ)) *
            ((∑ e : Perm (Fin n), Real.exp (t * (f (decomposeFin.symm (p, e)) - m p))) /
              (n.factorial : ℝ))) / ((n + 1 : ℕ) : ℝ) := by
      rw [sum_perm_fin_succ, hfac, ← div_div, div_right_comm, Finset.sum_div]
      congr 1
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← mul_div_assoc, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun e _ ↦ ?_
      rw [← Real.exp_add]
      congr 1
      ring
    have hinner (p : Fin (n + 1)) :
        (∑ e : Perm (Fin n), Real.exp (t * (f (decomposeFin.symm (p, e)) - m p))) /
          (n.factorial : ℝ) ≤ Real.exp ((n : ℝ) * t ^ 2 * c ^ 2 / 8) := by
      refine ih (isTranspositionLipschitz_iff.mpr fun e i j ↦ ?_)
      rw [decomposeFin_symm_mul_swap]
      exact isTranspositionLipschitz_iff.mp hf (decomposeFin.symm (p, e)) i.succ j.succ
    have hosc (p₂ : Fin (n + 1)) (_ : p₂ ∈ (Finset.univ : Finset (Fin (n + 1))))
        (p₁ : Fin (n + 1)) (_ : p₁ ∈ (Finset.univ : Finset (Fin (n + 1)))) :
        |m p₂ - m p₁| ≤ c := by
      have hfac_pos : (0 : ℝ) < (n.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos n)
      have hsum_p₂ : ∑ e : Perm (Fin n), f (decomposeFin.symm (p₂, e)) =
          ∑ e : Perm (Fin n), f (Equiv.swap p₁ p₂ * decomposeFin.symm (p₁, e)) := by
        rw [← Equiv.sum_comp (finCoupleEquiv p₁ p₂)]
        refine Finset.sum_congr rfl fun e _ ↦ ?_
        dsimp only [finCoupleEquiv, Equiv.coe_fn_mk]
        rw [decomposeFin_symm_couple]
      dsimp only [m]
      rw [hsum_p₂, ← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hfac_pos,
        div_le_iff₀ hfac_pos]
      have hleft := isTranspositionLipschitz_iff_mulLeft.mp hf
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum fun e _ ↦ hleft (decomposeFin.symm (p₁, e)) p₁ p₂).trans_eq ?_
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
        nsmul_eq_mul, mul_comm]
    have houter :
        (∑ p : Fin (n + 1), Real.exp (t * (m p - μ))) / ((n + 1 : ℕ) : ℝ) ≤
          Real.exp (t ^ 2 * c ^ 2 / 8) := by
      rw [hμ_eq]
      simpa [Fintype.card_fin] using
        ProbabilityTheory.finset_exp_mul_sub_mean_le
          (Finset.univ_nonempty (α := Fin (n + 1))) hc hosc t
    calc
      (∑ σ : Perm (Fin (n + 1)), Real.exp (t * (f σ - μ))) / ((n + 1).factorial : ℝ)
          ≤ ((∑ p : Fin (n + 1), Real.exp (t * (m p - μ))) / ((n + 1 : ℕ) : ℝ)) *
              Real.exp ((n : ℝ) * t ^ 2 * c ^ 2 / 8) := by
            rw [hsplit, div_mul_eq_mul_div, Finset.sum_mul]
            exact div_le_div_of_nonneg_right
              (Finset.sum_le_sum fun p _ ↦
                mul_le_mul_of_nonneg_left (hinner p) (Real.exp_pos _).le)
              (Nat.cast_nonneg _)
      _ ≤ Real.exp (t ^ 2 * c ^ 2 / 8) * Real.exp ((n : ℝ) * t ^ 2 * c ^ 2 / 8) :=
          mul_le_mul_of_nonneg_right houter (Real.exp_pos _).le
      _ = Real.exp (((n + 1 : ℕ) : ℝ) * t ^ 2 * c ^ 2 / 8) := by
          rw [← Real.exp_add]
          congr 1
          push_cast
          ring

/-- **Centered MGF bound for transposition-Lipschitz permutation observables**: for any finite type
$\alpha$, $c \ge 0$, $c$-transposition-Lipschitz $f : \mathrm{Perm}(\alpha) \to \mathbb{R}$, and
$t \in \mathbb{R}$,
$\mathbb{E}[\exp(t (f(\sigma) - \mathbb{E}[f]))] \le \exp(|\alpha| t^2 c^2 / 8)$ under
`Equiv.Perm.uniformMeasure α`. -/
theorem IsTranspositionLipschitz.mgf_sub_integral_uniformMeasure_le {α : Type*} [Fintype α]
    [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] {c : ℝ} {f : Perm α → ℝ}
    (hf : IsTranspositionLipschitz c f) (hc : 0 ≤ c) (t : ℝ) :
    ∫ σ, Real.exp (t * (f σ - ∫ τ, f τ ∂uniformMeasure α)) ∂uniformMeasure α ≤
      Real.exp ((Fintype.card α : ℝ) * t ^ 2 * c ^ 2 / 8) := by
  classical
  let e : Fin (Fintype.card α) ≃ α := (Fintype.equivFin α).symm
  rw [integral_uniformMeasure, integral_uniformMeasure]
  simp only [smul_eq_mul, inv_mul_eq_div]
  rw [← Equiv.sum_comp e.permCongr, ← Equiv.sum_comp e.permCongr]
  exact fin_mgf_le hc (hf.comp_permCongr e) t

/-- **One-sided McDiarmid–Maurey concentration on uniform permutations**: on a nonempty finite type
$\alpha$, for $c > 0$, $t \ge 0$, and $c$-transposition-Lipschitz
$f : \mathrm{Perm}(\alpha) \to \mathbb{R}$,
$\mathbb{P}(f(\sigma) - \mathbb{E}[f] \ge t) \le \exp(-2 t^2 / (|\alpha| c^2))$. -/
theorem IsTranspositionLipschitz.uniformMeasure_real_sub_integral_ge_le {α : Type*} [Fintype α]
    [Nonempty α] [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)] {c t : ℝ}
    {f : Perm α → ℝ} (hf : IsTranspositionLipschitz c f) (hc : 0 < c) (ht : 0 ≤ t) :
    (uniformMeasure α).real {σ : Perm α | t ≤ f σ - ∫ τ, f τ ∂uniformMeasure α} ≤
      Real.exp (-2 * t ^ 2 / ((Fintype.card α : ℝ) * c ^ 2)) := by
  classical
  set μ : ℝ := ∫ τ, f τ ∂uniformMeasure α
  set v : ℝ := (Fintype.card α : ℝ) * c ^ 2
  set lam : ℝ := 4 * t / v
  have hv_pos : 0 < v := mul_pos (Nat.cast_pos.mpr Fintype.card_pos) (sq_pos_of_pos hc)
  have hlam_nonneg : 0 ≤ lam := div_nonneg (by linarith) hv_pos.le
  have hfac_pos : (0 : ℝ) < ((Fintype.card α).factorial : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [uniformMeasure_real_setOf]
  have hmarkov :
      (#(Finset.univ.filter (fun σ : Perm α ↦ t ≤ f σ - μ)) : ℝ) * Real.exp (lam * t) ≤
        ∑ σ : Perm α, Real.exp (lam * (f σ - μ)) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact (Finset.sum_le_sum fun σ hσ ↦ Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (Finset.mem_filter.mp hσ).2 hlam_nonneg)).trans
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        fun _ _ _ ↦ (Real.exp_pos _).le)
  have hmgf :
      (∑ σ : Perm α, Real.exp (lam * (f σ - μ))) / ((Fintype.card α).factorial : ℝ) ≤
        Real.exp ((Fintype.card α : ℝ) * lam ^ 2 * c ^ 2 / 8) := by
    have hint := hf.mgf_sub_integral_uniformMeasure_le hc.le lam
    rw [integral_uniformMeasure, smul_eq_mul, inv_mul_eq_div] at hint
    exact hint
  have hstep :
      (#(Finset.univ.filter (fun σ : Perm α ↦ t ≤ f σ - μ)) : ℝ) /
          ((Fintype.card α).factorial : ℝ) ≤
        Real.exp ((Fintype.card α : ℝ) * lam ^ 2 * c ^ 2 / 8) / Real.exp (lam * t) := by
    rw [div_le_div_iff₀ hfac_pos (Real.exp_pos _)]
    linarith [(div_le_iff₀ hfac_pos).mp hmgf]
  refine hstep.trans_eq ?_
  rw [← Real.exp_sub]
  congr 1
  have hn_ne : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
  have hc_ne : c ≠ 0 := hc.ne'
  dsimp only [lam, v]
  field_simp [hn_ne, hc_ne]
  ring

/-- **Two-sided McDiarmid–Maurey concentration on uniform permutations**: on a nonempty finite type
$\alpha$, for $c > 0$, $t \ge 0$, and $c$-transposition-Lipschitz
$f : \mathrm{Perm}(\alpha) \to \mathbb{R}$,
$\mathbb{P}(|f(\sigma) - \mathbb{E}[f]| \ge t) \le 2 \exp(-2 t^2 / (|\alpha| c^2))$. -/
theorem IsTranspositionLipschitz.uniformMeasure_real_abs_sub_integral_ge_le {α : Type*}
    [Fintype α] [Nonempty α] [MeasurableSpace (Perm α)] [MeasurableSingletonClass (Perm α)]
    {c t : ℝ} {f : Perm α → ℝ} (hf : IsTranspositionLipschitz c f) (hc : 0 < c) (ht : 0 ≤ t) :
    (uniformMeasure α).real {σ : Perm α | t ≤ |f σ - ∫ τ, f τ ∂uniformMeasure α|} ≤
      2 * Real.exp (-2 * t ^ 2 / ((Fintype.card α : ℝ) * c ^ 2)) := by
  have hup := hf.uniformMeasure_real_sub_integral_ge_le hc ht
  have hlo := hf.neg.uniformMeasure_real_sub_integral_ge_le hc ht
  have hlo' :
      (uniformMeasure α).real {σ : Perm α | t ≤ -(f σ - ∫ τ, f τ ∂uniformMeasure α)} ≤
        Real.exp (-2 * t ^ 2 / ((Fintype.card α : ℝ) * c ^ 2)) := by
    convert hlo using 2
    ext σ
    simp [integral_neg, sub_eq_add_neg, add_comm]
  calc
    (uniformMeasure α).real {σ : Perm α | t ≤ |f σ - ∫ τ, f τ ∂uniformMeasure α|}
        ≤ (uniformMeasure α).real {σ : Perm α | t ≤ f σ - ∫ τ, f τ ∂uniformMeasure α} +
            (uniformMeasure α).real {σ : Perm α | t ≤ -(f σ - ∫ τ, f τ ∂uniformMeasure α)} :=
          TauCeti.measureReal_le_abs_le_add
    _ ≤ 2 * Real.exp (-2 * t ^ 2 / ((Fintype.card α : ℝ) * c ^ 2)) := by linarith

/-- **Uniform linear-scale concentration on `Perm α`**: for every $C \ge 0$ and $\varepsilon > 0$,
there exists $c > 0$ depending only on $C$ and $\varepsilon$ such that for every finite type
$\alpha$ and every $C$-transposition-Lipschitz $f : \mathrm{Perm}(\alpha) \to \mathbb{R}$,
$\mathbb{P}(|f(\sigma) - \mathbb{E}[f]| > \varepsilon |\alpha|) \le 2 \exp(-c |\alpha|)$. -/
theorem exists_pos_uniformMeasure_real_abs_sub_integral_gt_mul_card_le {C ε : ℝ} (hC : 0 ≤ C)
    (hε : 0 < ε) :
    ∃ c > 0, ∀ {α : Type*} [Fintype α] [MeasurableSpace (Perm α)]
      [MeasurableSingletonClass (Perm α)] (f : Perm α → ℝ), IsTranspositionLipschitz C f →
      (uniformMeasure α).real
        {σ : Perm α | |f σ - ∫ τ, f τ ∂uniformMeasure α| > ε * (Fintype.card α : ℝ)} ≤
        2 * Real.exp (-c * (Fintype.card α : ℝ)) := by
  rcases hC.eq_or_lt with rfl | hCpos
  · refine ⟨1, zero_lt_one, fun {α} _ _ _ f hf ↦ ?_⟩
    have hconst : f = fun _ ↦ f 1 := funext fun τ ↦ hf.eq_of_zero τ 1
    have hint : ∫ τ, f τ ∂uniformMeasure α = f 1 := by
      rw [hconst, integral_const]
      simp
    have hemp :
        {σ : Perm α | |f σ - ∫ τ, f τ ∂uniformMeasure α| > ε * (Fintype.card α : ℝ)} = ∅ := by
      ext σ
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      rw [hf.eq_of_zero σ 1, hint, sub_self, abs_zero]
      exact mul_nonneg hε.le (Nat.cast_nonneg _)
    rw [hemp, measureReal_empty]
    positivity
  · refine ⟨2 * ε ^ 2 / C ^ 2, by positivity, fun {α} _ _ _ f hf ↦ ?_⟩
    by_cases hα : Nonempty α
    · have hsub :
          {σ : Perm α | |f σ - ∫ τ, f τ ∂uniformMeasure α| > ε * (Fintype.card α : ℝ)} ⊆
            {σ : Perm α | ε * (Fintype.card α : ℝ) ≤ |f σ - ∫ τ, f τ ∂uniformMeasure α|} := by
        intro σ hσ
        simp only [Set.mem_ofPred_eq] at hσ ⊢
        exact hσ.le
      have hmono :
          (uniformMeasure α).real
              {σ : Perm α | |f σ - ∫ τ, f τ ∂uniformMeasure α| > ε * (Fintype.card α : ℝ)} ≤
            (uniformMeasure α).real
              {σ : Perm α | ε * (Fintype.card α : ℝ) ≤ |f σ - ∫ τ, f τ ∂uniformMeasure α|} :=
        measureReal_mono hsub
      have htail := hf.uniformMeasure_real_abs_sub_integral_ge_le hCpos
        (mul_nonneg hε.le (Nat.cast_nonneg (Fintype.card α)))
      refine hmono.trans (htail.trans_eq ?_)
      congr 2
      have hn_ne : (Fintype.card α : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
      have hC_ne : C ≠ 0 := hCpos.ne'
      field_simp [hn_ne, hC_ne]
    · have hEmpty : IsEmpty α := not_nonempty_iff.mp hα
      have hconst : f = fun _ ↦ f 1 := funext fun τ ↦ congrArg f (Subsingleton.elim τ 1)
      have hint : ∫ τ, f τ ∂uniformMeasure α = f 1 := by
        rw [hconst, integral_const]
        simp
      have hemp :
          {σ : Perm α | |f σ - ∫ τ, f τ ∂uniformMeasure α| > ε * (Fintype.card α : ℝ)} = ∅ := by
        ext σ
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
        rw [congrArg f (Subsingleton.elim σ 1), hint, sub_self, abs_zero]
        exact mul_nonneg hε.le (Nat.cast_nonneg _)
      rw [hemp, measureReal_empty]
      positivity

end Concentration

section FixedPointWitnesses

/-- On any finite type $\alpha$, the fixed-point count observable
$\sigma \mapsto (\sigma.\mathrm{fixedPointCount} : \mathbb{R})$ is $2$-transposition-Lipschitz. -/
theorem isTranspositionLipschitz_fixedPointCount {α : Type*} [Fintype α] [DecidableEq α] :
    IsTranspositionLipschitz 2 (fun σ : Perm α ↦ (σ.fixedPointCount : ℝ)) := by
  rw [isTranspositionLipschitz_iff]
  intro σ i j
  set S₀ : Finset α := σ.fixedPointFinset \ {i, j}
  have hS₀_le_σ : #S₀ ≤ σ.fixedPointCount :=
    Finset.card_le_card Finset.sdiff_subset
  have hσ_le_S₀ : σ.fixedPointCount ≤ #S₀ + 2 := by
    have hsub : σ.fixedPointFinset ⊆ S₀ ∪ {i, j} := fun x hx ↦ by
      by_cases hmem : x ∈ ({i, j} : Finset α)
      · exact Finset.mem_union_right _ hmem
      · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hx, hmem⟩)
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le S₀ {i, j}).trans (Nat.add_le_add_left (Finset.card_le_two) #S₀))
  have hS₀_le_swap : #S₀ ≤ (σ * Equiv.swap i j).fixedPointCount := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rcases Finset.mem_sdiff.mp hx with ⟨hxσ, hxij⟩
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxij
    rw [mem_fixedPointFinset_iff, mul_apply, Equiv.swap_apply_of_ne_of_ne hxij.1 hxij.2]
    exact mem_fixedPointFinset_iff.mp hxσ
  have hswap_le_S₀ : (σ * Equiv.swap i j).fixedPointCount ≤ #S₀ + 2 := by
    have hsub : (σ * Equiv.swap i j).fixedPointFinset ⊆ S₀ ∪ {i, j} := fun x hx ↦ by
      by_cases hmem : x ∈ ({i, j} : Finset α)
      · exact Finset.mem_union_right _ hmem
      · refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨?_, hmem⟩)
        have hxij := hmem
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hxij
        have hfix := mem_fixedPointFinset_iff.mp hx
        rw [mul_apply, Equiv.swap_apply_of_ne_of_ne hxij.1 hxij.2] at hfix
        exact mem_fixedPointFinset_iff.mpr hfix
    exact (Finset.card_le_card hsub).trans
      ((Finset.card_union_le S₀ {i, j}).trans (Nat.add_le_add_left (Finset.card_le_two) #S₀))
  have h1 : (#S₀ : ℝ) ≤ (σ.fixedPointCount : ℝ) := by exact_mod_cast hS₀_le_σ
  have h2 : (σ.fixedPointCount : ℝ) ≤ (#S₀ : ℝ) + 2 := by exact_mod_cast hσ_le_S₀
  have h3 : (#S₀ : ℝ) ≤ ((σ * Equiv.swap i j).fixedPointCount : ℝ) := by
    exact_mod_cast hS₀_le_swap
  have h4 : ((σ * Equiv.swap i j).fixedPointCount : ℝ) ≤ (#S₀ : ℝ) + 2 := by
    exact_mod_cast hswap_le_S₀
  rw [abs_le]
  constructor <;> linarith

/-- Non-vacuity witness on `Perm (Fin 3)`: `fixedPointCount` is $2$-transposition-Lipschitz. -/
theorem isTranspositionLipschitz_fixedPointCount_fin_three :
    IsTranspositionLipschitz 2 (fun σ : Perm (Fin 3) ↦ (σ.fixedPointCount : ℝ)) :=
  isTranspositionLipschitz_fixedPointCount

/-- Sharpness witness on `Perm (Fin 3)`: `fixedPointCount` is not $1$-transposition-Lipschitz,
since swapping `0` and `1` from the identity lowers the fixed-point count from $3$ to $1$. -/
theorem not_isTranspositionLipschitz_one_fixedPointCount_fin_three :
    ¬ IsTranspositionLipschitz 1 (fun σ : Perm (Fin 3) ↦ (σ.fixedPointCount : ℝ)) := by
  intro hf
  have h01 := isTranspositionLipschitz_iff.mp hf 1 0 1
  have hone : (1 : Perm (Fin 3)).fixedPointCount = 3 := by decide
  have hswap : ((1 : Perm (Fin 3)) * Equiv.swap 0 1).fixedPointCount = 1 := by decide
  rw [hone, hswap] at h01
  norm_num at h01

end FixedPointWitnesses

end Equiv.Perm
