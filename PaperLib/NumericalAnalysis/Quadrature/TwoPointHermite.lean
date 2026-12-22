module

public import PaperLib.Analysis.Spectral.HermiteCalculus.Interpolation

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import TauCeti.Analysis.Calculus.Deriv.Polynomial

/-!
# Generalized Rolle Multiplicity Reduction and Two-Point Hermite Interpolation

Univariate generalized Rolle multiplicity reduction on compact intervals `[a, b]` (`a < b`) and
two-point Hermite polynomial interpolation of order `s` on `[a, b]`:

1. **Generalized Rolle multiplicity reduction**: proves that any real $C^k([a, b])$ function
   whose roots on $[a, b]$ have total multiplicity at least $k + 1$ admits a zero of $f^{(k)}$ in
   $[a, b]$.
2. **Two-point Hermite cardinal polynomials and reconstruction**: constructs
   `Quadrature.twoPointHermite` and cardinal basis polynomials `Quadrature.hermiteCardinalLeft`
   ($\ell_{\mathrm{E},j}^s$) and `Quadrature.hermiteCardinalRight` ($\ell_{\mathrm{I},j}^s$) via
   `PaperLib.Polynomial.hermiteInterpolant`, establishing Kronecker-delta endpoint derivative
   conditions, degree-`≤ 2s + 1` polynomial exactness, affine pullback to `[-1, 1]`, unit-interval
   `[0, 1]` endpoint reflection symmetry
   $\ell_{\mathrm{I},j}^s(\sigma) = (-1)^j \ell_{\mathrm{E},j}^s(1 - \sigma)$, and closed-form
   $s = 0, 1$ cardinal polynomials.

## Main declarations

* `Quadrature.exists_iteratedDerivWithin_eq_zero_of_multiplicity`: generalized Rolle theorem on
  `[a, b]` for roots with multiplicities.
* `Quadrature.twoPointNodePoly`, `Quadrature.twoPointHermitePoly`,
  `Quadrature.hermiteCardinalLeft`, `Quadrature.hermiteCardinalRight`,
  `Quadrature.twoPointHermite`: two-point Hermite node polynomial, algebraic interpolant, cardinal
  basis polynomials, and Banach-space Hermite interpolant.
* `Quadrature.iteratedDerivWithin_twoPointHermite_real`, `Quadrature.twoPointHermite_poly_eq`,
  `Quadrature.hermiteCardinalLeft_affine_symm`, `Quadrature.hermiteCardinalRight_affine_symm`,
  `Quadrature.hermiteCardinalRight_unit_symm`: endpoint interpolation, polynomial exactness, and
  affine/reflection symmetries.
* `Quadrature.hermiteCardinalLeft_zero_zero`, `Quadrature.hermiteCardinalRight_zero_zero`,
  `Quadrature.hermiteCardinalLeft_one_zero`, `Quadrature.hermiteCardinalLeft_one_one`: explicit
  $s = 0, 1$ cardinal basis polynomials on `[0, 1]`.

## References

* Spencer Lee, Daniel Appelö, *Filon Methods for Highly Oscillatory Controlled Quantum Systems*,
  arXiv:2607.13580 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Polynomial

namespace Quadrature

/-! ### 1. Generalized Rolle Multiplicity Reduction -/

section GeneralizedRolle

private def rootListMult (roots : List (ℝ × ℕ)) : ℕ :=
  (roots.map Prod.snd).sum

@[simp]
private lemma rootListMult_nil : rootListMult [] = 0 := rfl

@[simp]
private lemma rootListMult_cons (p : ℝ × ℕ) (rest : List (ℝ × ℕ)) :
    rootListMult (p :: rest) = p.2 + rootListMult rest := rfl

private def IsRootListFor (a b : ℝ) (h : ℝ → ℝ) (roots : List (ℝ × ℕ)) : Prop :=
  roots.Pairwise (fun p q ↦ p.1 < q.1) ∧
    ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
      ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0

private lemma exists_derivWithin_rootList_aux {a b : ℝ} (hab : a < b) {h : ℝ → ℝ}
    (hh_cont : ContinuousOn h (Set.Icc a b)) :
    ∀ roots : List (ℝ × ℕ), IsRootListFor a b h roots → 2 ≤ rootListMult roots →
      ∃ roots' : List (ℝ × ℕ),
        IsRootListFor a b (derivWithin h (Set.Icc a b)) roots' ∧
        rootListMult roots' + 1 = rootListMult roots ∧
        (∀ x₀, (∀ p ∈ roots, x₀ ≤ p.1) → ∀ q ∈ roots', x₀ ≤ q.1)
  | [], _, hmult => by simp at hmult
  | [(x, m)], ⟨_, hmem⟩, hmult => by
    have hx := hmem (x, m) (by simp)
    simp only [rootListMult_cons, rootListMult_nil, add_zero] at hmult
    refine ⟨[(x, m - 1)], ⟨List.pairwise_singleton _ _, fun p hp ↦ ?_⟩, ?_, ?_⟩
    · simp only [List.mem_singleton] at hp
      subst hp
      refine ⟨hx.1, by omega, fun j hj ↦ ?_⟩
      rw [← iteratedDerivWithin_succ']
      exact hx.2.2 (j + 1) (by omega)
    · simp; omega
    · intro x₀ hx₀ q hq
      simp only [List.mem_singleton] at hq
      subst hq
      exact hx₀ (x, m) (by simp)
  | (x₀, m₀) :: (x₁, m₁) :: rest, ⟨hpair, hmem⟩, hmult => by
    have hx₀ := hmem (x₀, m₀) (by simp)
    have hx₁ := hmem (x₁, m₁) (by simp)
    have hx₀₁ : x₀ < x₁ := (List.pairwise_cons.mp hpair).1 (x₁, m₁) (by simp)
    have hzero₀ : h x₀ = 0 := by simpa using hx₀.2.2 0 (by omega)
    have hzero₁ : h x₁ = 0 := by simpa using hx₁.2.2 0 (by omega)
    obtain ⟨y, hy_mem, hy_deriv⟩ := exists_deriv_eq_zero hx₀₁
      (hh_cont.mono (Set.Icc_subset_Icc hx₀.1.1 hx₁.1.2)) (hzero₀.trans hzero₁.symm)
    have hy_Ioo : y ∈ Set.Ioo a b :=
      ⟨lt_of_le_of_lt hx₀.1.1 hy_mem.1, lt_of_lt_of_le hy_mem.2 hx₁.1.2⟩
    have hy_Icc : y ∈ Set.Icc a b := Set.Ioo_subset_Icc_self hy_Ioo
    have hy_dw : derivWithin h (Set.Icc a b) y = 0 := by
      rw [derivWithin_of_mem_nhds (Icc_mem_nhds hy_Ioo.1 hy_Ioo.2), hy_deriv]
    let tail := (x₁, m₁) :: rest
    have htail_valid : IsRootListFor a b h tail :=
      ⟨(List.pairwise_cons.mp hpair).2, fun p hp ↦ hmem p (by simp [tail, hp])⟩
    by_cases htail_mult : rootListMult tail < 2
    · have hm₁_ge : 1 ≤ m₁ := hx₁.2.1
      have hrest_nil : rest = [] := by
        by_cases hr : rest = []
        · exact hr
        · obtain ⟨r₀, rest', rfl⟩ := List.exists_cons_of_ne_nil hr
          have hr₀_ge : 1 ≤ r₀.2 := (hmem r₀ (by simp)).2.1
          simp only [tail, rootListMult_cons] at htail_mult
          omega
      have hm₁_le : m₁ ≤ 1 := by simpa [tail, hrest_nil] using htail_mult
      have hm₁_eq : m₁ = 1 := by omega
      by_cases hm₀_eq : m₀ = 1
      · refine ⟨[(y, 1)], ⟨by simp, ?_⟩, ?_, ?_⟩
        · intro p hp
          simp only [List.mem_singleton] at hp
          subst hp
          refine ⟨hy_Icc, le_rfl, fun j hj ↦ ?_⟩
          obtain rfl : j = 0 := by omega
          simpa [iteratedDerivWithin_zero] using hy_dw
        · simp [rootListMult, hm₀_eq, hm₁_eq, hrest_nil]
        · intro z₀ hz₀ q hq
          simp only [List.mem_singleton] at hq
          subst hq
          exact (hz₀ (x₀, m₀) (by simp)).trans hy_mem.1.le
      · have hm₀_ge : 2 ≤ m₀ := by have := hx₀.2.1; omega
        refine ⟨[(x₀, m₀ - 1), (y, 1)], ⟨?_, ?_⟩, ?_, ?_⟩
        · simp [hy_mem.1]
        · intro p hp
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
          rcases hp with rfl | rfl
          · refine ⟨hx₀.1, by omega, fun j hj ↦ ?_⟩
            rw [← iteratedDerivWithin_succ']
            exact hx₀.2.2 (j + 1) (by omega)
          · refine ⟨hy_Icc, le_rfl, fun j hj ↦ ?_⟩
            obtain rfl : j = 0 := by omega
            simpa [iteratedDerivWithin_zero] using hy_dw
        · rw [rootListMult_cons, rootListMult_cons, rootListMult_nil,
            rootListMult_cons, rootListMult_cons, hm₁_eq, hrest_nil, rootListMult_nil]
          omega
        · intro z₀ hz₀ q hq
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
          rcases hq with rfl | rfl
          · exact hz₀ (x₀, m₀) (by simp)
          · exact (hz₀ (x₀, m₀) (by simp)).trans hy_mem.1.le
    · push Not at htail_mult
      obtain ⟨tail', htail'_valid, htail'_mult, htail'_ge⟩ :=
        exists_derivWithin_rootList_aux hab hh_cont tail htail_valid htail_mult
      have htail'_gt_y : ∀ q ∈ tail', y < q.1 := fun q hq ↦
        lt_of_lt_of_le hy_mem.2 (htail'_ge x₁ (fun p hp ↦ by
          simp only [tail, List.mem_cons] at hp
          rcases hp with rfl | hp
          · exact le_rfl
          · exact ((List.pairwise_cons.mp (List.pairwise_cons.mp hpair).2).1 p hp).le) q hq)
      by_cases hm₀_eq : m₀ = 1
      · refine ⟨(y, 1) :: tail', ⟨?_, ?_⟩, ?_, ?_⟩
        · exact List.pairwise_cons.mpr ⟨htail'_gt_y, htail'_valid.1⟩
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · refine ⟨hy_Icc, le_rfl, fun j hj ↦ ?_⟩
            obtain rfl : j = 0 := by omega
            simpa [iteratedDerivWithin_zero] using hy_dw
          · exact htail'_valid.2 p hp
        · simp only [rootListMult_cons] at htail'_mult ⊢
          change 1 + rootListMult tail' + 1 = m₀ + rootListMult tail
          omega
        · intro z₀ hz₀ q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact (hz₀ (x₀, m₀) (by simp)).trans hy_mem.1.le
          · exact (hz₀ (x₀, m₀) (by simp)).trans (hy_mem.1.le.trans (htail'_gt_y q hq).le)
      · have hm₀_ge : 2 ≤ m₀ := by have := hx₀.2.1; omega
        refine ⟨(x₀, m₀ - 1) :: (y, 1) :: tail', ⟨?_, ?_⟩, ?_, ?_⟩
        · refine List.pairwise_cons.mpr ⟨fun q hq ↦ ?_,
            List.pairwise_cons.mpr ⟨htail'_gt_y, htail'_valid.1⟩⟩
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hy_mem.1
          · exact hy_mem.1.trans (htail'_gt_y q hq)
        · intro p hp
          rcases List.mem_cons.mp hp with rfl | hp
          · refine ⟨hx₀.1, by omega, fun j hj ↦ ?_⟩
            rw [← iteratedDerivWithin_succ']
            exact hx₀.2.2 (j + 1) (by omega)
          · rcases List.mem_cons.mp hp with rfl | hp
            · refine ⟨hy_Icc, le_rfl, fun j hj ↦ ?_⟩
              obtain rfl : j = 0 := by omega
              simpa [iteratedDerivWithin_zero] using hy_dw
            · exact htail'_valid.2 p hp
        · simp only [rootListMult_cons] at htail'_mult ⊢
          change (m₀ - 1) + (1 + rootListMult tail') + 1 = m₀ + rootListMult tail
          omega
        · intro z₀ hz₀ q hq
          rcases List.mem_cons.mp hq with rfl | hq
          · exact hz₀ (x₀, m₀) (by simp)
          · exact (hz₀ (x₀, m₀) (by simp)).trans (hy_mem.1.le.trans (by
              rcases List.mem_cons.mp hq with rfl | hq
              · exact le_rfl
              · exact (htail'_gt_y q hq).le))

private lemma exists_iteratedDerivWithin_eq_zero_of_rootList {a b : ℝ} (hab : a < b) :
    ∀ {k : ℕ} {h : ℝ → ℝ}, ContDiffOn ℝ k h (Set.Icc a b) →
      ∀ roots : List (ℝ × ℕ), IsRootListFor a b h roots → k + 1 ≤ rootListMult roots →
        ∃ c ∈ Set.Icc a b, iteratedDerivWithin k h (Set.Icc a b) c = 0
  | 0, h, _, roots, hvalid, hmult => by
    cases roots with
    | nil => simp at hmult
    | cons p _ =>
      have hp := hvalid.2 p (by simp)
      exact ⟨p.1, hp.1, by simpa using hp.2.2 0 (by omega)⟩
  | k + 1, h, hh, roots, hvalid, hmult => by
    obtain ⟨roots', hvalid', hmult', _⟩ :=
      exists_derivWithin_rootList_aux hab hh.continuousOn roots hvalid (by omega)
    obtain ⟨c, hc_mem, hc_zero⟩ := exists_iteratedDerivWithin_eq_zero_of_rootList hab
      (hh.derivWithin (uniqueDiffOn_Icc hab) (by norm_cast)) roots' hvalid' (by omega)
    exact ⟨c, hc_mem, by rwa [iteratedDerivWithin_succ']⟩

/-- **Generalized Rolle's theorem with multiplicities on `[a, b]`**: if `a < b`,
`h : ℝ → ℝ` is `C^k` on `[a, b]`, and `roots : List (ℝ × ℕ)` lists strictly increasing points
`x ∈ [a, b]` with multiplicities `m ≥ 1` summing to at least `k + 1` at which `h^{(j)}(x) = 0`
for all `j < m`, then `iteratedDerivWithin k h (Set.Icc a b)` vanishes at some `c ∈ [a, b]`. -/
theorem exists_iteratedDerivWithin_eq_zero_of_multiplicity {a b : ℝ} (hab : a < b) {k : ℕ}
    {h : ℝ → ℝ} (hh : ContDiffOn ℝ k h (Set.Icc a b)) (roots : List (ℝ × ℕ))
    (hpair : roots.Pairwise (fun p q ↦ p.1 < q.1))
    (hmem : ∀ p ∈ roots, p.1 ∈ Set.Icc a b ∧ 1 ≤ p.2 ∧
      ∀ j < p.2, iteratedDerivWithin j h (Set.Icc a b) p.1 = 0)
    (hmult : k + 1 ≤ (roots.map Prod.snd).sum) :
    ∃ c ∈ Set.Icc a b, iteratedDerivWithin k h (Set.Icc a b) c = 0 :=
  exists_iteratedDerivWithin_eq_zero_of_rootList hab hh roots ⟨hpair, hmem⟩ hmult

end GeneralizedRolle

/-! ### 2. Two-Point Hermite Interpolation Polynomials and Cardinal Basis -/

section TwoPointHermite

private lemma poly_eval_contDiff (p : ℝ[X]) (n : WithTop ℕ∞) :
    ContDiff ℝ n (fun x : ℝ ↦ p.eval x) := by
  simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_eval_map] using p.contDiff_aeval (𝕜 := ℝ) n

lemma iteratedDerivWithin_clm_comp {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {a b : ℝ} (hab : a < b) (φ : E →L[ℝ] F)
    {k : ℕ} {f : ℝ → E} (hf : ContDiffOn ℝ k f (Set.Icc a b)) {s : ℝ} (hs : s ∈ Set.Icc a b) :
    iteratedDerivWithin k (fun t ↦ φ (f t)) (Set.Icc a b) s =
      φ (iteratedDerivWithin k f (Set.Icc a b) s) := by
  have h := φ.iteratedFDerivWithin_comp_left (hf s hs) (uniqueDiffOn_Icc hab) hs le_rfl
  change (iteratedFDerivWithin ℝ k (φ ∘ f) (Set.Icc a b) s) (fun _ ↦ 1) =
    φ ((iteratedFDerivWithin ℝ k f (Set.Icc a b) s) (fun _ ↦ 1))
  rw [h]; rfl

/-- Node polynomial `(X - C a) ^ (s + 1) * (X - C b) ^ (s + 1)` for two-point Hermite
interpolation of order `s` on `[a, b]`. -/
noncomputable def twoPointNodePoly (a b : ℝ) (s : ℕ) : ℝ[X] :=
  (Polynomial.X - Polynomial.C a) ^ (s + 1) * (Polynomial.X - Polynomial.C b) ^ (s + 1)

theorem twoPointNodePoly_def (a b : ℝ) (s : ℕ) :
    twoPointNodePoly a b s =
      (Polynomial.X - Polynomial.C a) ^ (s + 1) * (Polynomial.X - Polynomial.C b) ^ (s + 1) :=
  rfl

lemma monic_twoPointNodePoly (a b : ℝ) (s : ℕ) : (twoPointNodePoly a b s).Monic :=
  ((Polynomial.monic_X_sub_C a).pow (s + 1)).mul ((Polynomial.monic_X_sub_C b).pow (s + 1))

lemma splits_twoPointNodePoly (a b : ℝ) (s : ℕ) : (twoPointNodePoly a b s).Splits :=
  ((Polynomial.Splits.X_sub_C a).pow (s + 1)).mul ((Polynomial.Splits.X_sub_C b).pow (s + 1))

@[simp]
lemma natDegree_twoPointNodePoly (a b : ℝ) (s : ℕ) :
    (twoPointNodePoly a b s).natDegree = 2 * s + 2 := by
  rw [twoPointNodePoly_def,
    Polynomial.natDegree_mul ((Polynomial.monic_X_sub_C a).pow _).ne_zero
      ((Polynomial.monic_X_sub_C b).pow _).ne_zero,
    Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C,
    Polynomial.natDegree_pow, Polynomial.natDegree_X_sub_C]
  omega

lemma rootMultiplicity_twoPointNodePoly_left {a b : ℝ} (hab : a ≠ b) (s : ℕ) :
    (twoPointNodePoly a b s).rootMultiplicity a = s + 1 := by
  rw [twoPointNodePoly_def, mul_comm,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow ((Polynomial.monic_X_sub_C b).pow _).ne_zero,
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, hab]), zero_add]

lemma rootMultiplicity_twoPointNodePoly_right {a b : ℝ} (hab : a ≠ b) (s : ℕ) :
    (twoPointNodePoly a b s).rootMultiplicity b = s + 1 := by
  rw [twoPointNodePoly_def,
    Polynomial.rootMultiplicity_mul_X_sub_C_pow ((Polynomial.monic_X_sub_C a).pow _).ne_zero,
    Polynomial.rootMultiplicity_eq_zero (by simp [Polynomial.IsRoot, sub_eq_zero, hab.symm]),
    zero_add]

lemma rootMultiplicity_twoPointNodePoly_ne {a b : ℝ} (s : ℕ) {μ : ℝ} (hμa : μ ≠ a)
    (hμb : μ ≠ b) : (twoPointNodePoly a b s).rootMultiplicity μ = 0 := by
  refine Polynomial.rootMultiplicity_eq_zero ?_
  simp [twoPointNodePoly_def, Polynomial.IsRoot, sub_eq_zero, hμa, hμb]

/-- Two-point Hermite interpolating polynomial of degree at most `2 * s + 1` matching derivatives
`da j` at `a` and `db j` at `b` for `0 ≤ j ≤ s`. -/
noncomputable def twoPointHermitePoly (a b : ℝ) (s : ℕ) (da db : ℕ → ℝ) : ℝ[X] :=
  PaperLib.Polynomial.hermiteInterpolant (twoPointNodePoly a b s)
    (fun μ j ↦ if μ = a then da j else db j)

theorem twoPointHermitePoly_def (a b : ℝ) (s : ℕ) (da db : ℕ → ℝ) :
    twoPointHermitePoly a b s da db =
      PaperLib.Polynomial.hermiteInterpolant (twoPointNodePoly a b s)
        (fun μ j ↦ if μ = a then da j else db j) :=
  rfl

/-- Explicit (left-endpoint) cardinal polynomial $\ell_{\mathrm{E},j}^s$ on `[a, b]`. -/
noncomputable def hermiteCardinalLeft (a b : ℝ) (s j : ℕ) : ℝ[X] :=
  twoPointHermitePoly a b s (fun k ↦ if k = j then 1 else 0) (fun _ ↦ 0)

theorem hermiteCardinalLeft_def (a b : ℝ) (s j : ℕ) :
    hermiteCardinalLeft a b s j =
      twoPointHermitePoly a b s (fun k ↦ if k = j then 1 else 0) (fun _ ↦ 0) :=
  rfl

/-- Implicit (right-endpoint) cardinal polynomial $\ell_{\mathrm{I},j}^s$ on `[a, b]`. -/
noncomputable def hermiteCardinalRight (a b : ℝ) (s j : ℕ) : ℝ[X] :=
  twoPointHermitePoly a b s (fun _ ↦ 0) (fun k ↦ if k = j then 1 else 0)

theorem hermiteCardinalRight_def (a b : ℝ) (s j : ℕ) :
    hermiteCardinalRight a b s j =
      twoPointHermitePoly a b s (fun _ ↦ 0) (fun k ↦ if k = j then 1 else 0) :=
  rfl

lemma natDegree_twoPointHermitePoly_le (a b : ℝ) (s : ℕ) (da db : ℕ → ℝ) :
    (twoPointHermitePoly a b s da db).natDegree ≤ 2 * s + 1 := by
  have hlt := PaperLib.Polynomial.natDegree_hermiteInterpolant_lt (monic_twoPointNodePoly a b s)
    (by rw [natDegree_twoPointNodePoly]; omega)
    (fun μ j ↦ if μ = a then da j else db j)
  rw [natDegree_twoPointNodePoly] at hlt
  exact Nat.lt_succ_iff.mp hlt

lemma natDegree_hermiteCardinalLeft_le (a b : ℝ) (s j : ℕ) :
    (hermiteCardinalLeft a b s j).natDegree ≤ 2 * s + 1 :=
  natDegree_twoPointHermitePoly_le a b s _ _

lemma natDegree_hermiteCardinalRight_le (a b : ℝ) (s j : ℕ) :
    (hermiteCardinalRight a b s j).natDegree ≤ 2 * s + 1 :=
  natDegree_twoPointHermitePoly_le a b s _ _

lemma iteratedDeriv_eval_twoPointHermitePoly_left {a b : ℝ} (hab : a ≠ b) (s : ℕ)
    (da db : ℕ → ℝ) {k : ℕ} (hk : k ≤ s) :
    iteratedDeriv k (fun t ↦ (twoPointHermitePoly a b s da db).eval t) a = da k := by
  have hk' : k < (twoPointNodePoly a b s).rootMultiplicity a := by
    rw [rootMultiplicity_twoPointNodePoly_left hab s]; omega
  simpa [twoPointHermitePoly_def] using
    PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant (monic_twoPointNodePoly a b s)
      (fun μ j ↦ if μ = a then da j else db j) hk'

lemma iteratedDeriv_eval_twoPointHermitePoly_right {a b : ℝ} (hab : a ≠ b) (s : ℕ)
    (da db : ℕ → ℝ) {k : ℕ} (hk : k ≤ s) :
    iteratedDeriv k (fun t ↦ (twoPointHermitePoly a b s da db).eval t) b = db k := by
  have hk' : k < (twoPointNodePoly a b s).rootMultiplicity b := by
    rw [rootMultiplicity_twoPointNodePoly_right hab s]; omega
  simpa [twoPointHermitePoly_def, hab.symm] using
    PaperLib.Polynomial.iteratedDeriv_eval_hermiteInterpolant (monic_twoPointNodePoly a b s)
      (fun μ j ↦ if μ = a then da j else db j) hk'

lemma eq_twoPointHermitePoly_of_natDegree_le {a b : ℝ} (hab : a ≠ b) (s : ℕ)
    {da db : ℕ → ℝ} {q : ℝ[X]} (hdeg : q.natDegree ≤ 2 * s + 1)
    (ha : ∀ k ≤ s, iteratedDeriv k (fun t ↦ q.eval t) a = da k)
    (hb : ∀ k ≤ s, iteratedDeriv k (fun t ↦ q.eval t) b = db k) :
    q = twoPointHermitePoly a b s da db := by
  have hdeg_lt : q.degree < (twoPointNodePoly a b s).degree := by
    rw [Polynomial.degree_eq_natDegree (monic_twoPointNodePoly a b s).ne_zero,
      natDegree_twoPointNodePoly]
    rcases eq_or_ne q 0 with rfl | hq0
    · rw [Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hq0, Nat.cast_lt]; omega
  refine PaperLib.Polynomial.eq_hermiteInterpolant_of_degree_lt_iteratedDeriv
    (monic_twoPointNodePoly a b s) (splits_twoPointNodePoly a b s) hdeg_lt fun μ k hk ↦ ?_
  by_cases hμa : μ = a
  · subst hμa
    rw [rootMultiplicity_twoPointNodePoly_left hab s] at hk
    simpa using ha k (by omega)
  · by_cases hμb : μ = b
    · subst hμb
      rw [rootMultiplicity_twoPointNodePoly_right hab s] at hk
      simpa [hμa] using hb k (by omega)
    · rw [rootMultiplicity_twoPointNodePoly_ne s hμa hμb] at hk
      omega

private lemma iteratedDeriv_sum_cardinal_left {a b : ℝ} (hab : a ≠ b) (s : ℕ) (da db : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ s) :
    iteratedDeriv k (fun t ↦ (∑ j ∈ Finset.range (s + 1),
        (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
          Polynomial.C (db j) * hermiteCardinalRight a b s j)).eval t) a = da k := by
  have hcd : ∀ j ∈ Finset.range (s + 1),
      ContDiff ℝ k (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) :=
    fun j _ ↦ poly_eval_contDiff _ _
  have hfn : (fun t ↦ (∑ j ∈ Finset.range (s + 1),
      (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j)).eval t) =
      ∑ j ∈ Finset.range (s + 1), fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t := by
    ext t; simp [Polynomial.eval_finsetSum]
  rw [hfn, iteratedDeriv_sum (fun j hj ↦ (hcd j hj).contDiffAt)]
  have hterm : ∀ j ∈ Finset.range (s + 1),
      iteratedDeriv k (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) a =
        if j = k then da k else 0 := fun j _ ↦ by
    have h1 : ContDiff ℝ k (fun t ↦ da j * (hermiteCardinalLeft a b s j).eval t) :=
      contDiff_const.mul (poly_eval_contDiff _ _)
    have h2 : ContDiff ℝ k (fun t ↦ db j * (hermiteCardinalRight a b s j).eval t) :=
      contDiff_const.mul (poly_eval_contDiff _ _)
    have hadd_fn : (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) =
        (fun t ↦ da j * (hermiteCardinalLeft a b s j).eval t) +
        (fun t ↦ db j * (hermiteCardinalRight a b s j).eval t) := by
      ext t; simp
    rw [hadd_fn, iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
      iteratedDeriv_const_mul (da j) (poly_eval_contDiff _ _).contDiffAt,
      iteratedDeriv_const_mul (db j) (poly_eval_contDiff _ _).contDiffAt,
      hermiteCardinalLeft_def, hermiteCardinalRight_def,
      iteratedDeriv_eval_twoPointHermitePoly_left hab s
        (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0) hk,
      iteratedDeriv_eval_twoPointHermitePoly_left hab s
        (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0) hk]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

private lemma iteratedDeriv_sum_cardinal_right {a b : ℝ} (hab : a ≠ b) (s : ℕ) (da db : ℕ → ℝ)
    {k : ℕ} (hk : k ≤ s) :
    iteratedDeriv k (fun t ↦ (∑ j ∈ Finset.range (s + 1),
        (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
          Polynomial.C (db j) * hermiteCardinalRight a b s j)).eval t) b = db k := by
  have hcd : ∀ j ∈ Finset.range (s + 1),
      ContDiff ℝ k (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) :=
    fun j _ ↦ poly_eval_contDiff _ _
  have hfn : (fun t ↦ (∑ j ∈ Finset.range (s + 1),
      (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j)).eval t) =
      ∑ j ∈ Finset.range (s + 1), fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t := by
    ext t; simp [Polynomial.eval_finsetSum]
  rw [hfn, iteratedDeriv_sum (fun j hj ↦ (hcd j hj).contDiffAt)]
  have hterm : ∀ j ∈ Finset.range (s + 1),
      iteratedDeriv k (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) b =
        if j = k then db k else 0 := fun j _ ↦ by
    have h1 : ContDiff ℝ k (fun t ↦ da j * (hermiteCardinalLeft a b s j).eval t) :=
      contDiff_const.mul (poly_eval_contDiff _ _)
    have h2 : ContDiff ℝ k (fun t ↦ db j * (hermiteCardinalRight a b s j).eval t) :=
      contDiff_const.mul (poly_eval_contDiff _ _)
    have hadd_fn : (fun t ↦ (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
        Polynomial.C (db j) * hermiteCardinalRight a b s j).eval t) =
        (fun t ↦ da j * (hermiteCardinalLeft a b s j).eval t) +
        (fun t ↦ db j * (hermiteCardinalRight a b s j).eval t) := by
      ext t; simp
    rw [hadd_fn, iteratedDeriv_add h1.contDiffAt h2.contDiffAt,
      iteratedDeriv_const_mul (da j) (poly_eval_contDiff _ _).contDiffAt,
      iteratedDeriv_const_mul (db j) (poly_eval_contDiff _ _).contDiffAt,
      hermiteCardinalLeft_def, hermiteCardinalRight_def,
      iteratedDeriv_eval_twoPointHermitePoly_right hab s
        (fun i ↦ if i = j then 1 else 0) (fun _ ↦ 0) hk,
      iteratedDeriv_eval_twoPointHermitePoly_right hab s
        (fun _ ↦ 0) (fun i ↦ if i = j then 1 else 0) hk]
    by_cases hjk : k = j
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  simp [Finset.mem_range, Nat.lt_succ_of_le hk]

lemma twoPointHermitePoly_eq_sum_cardinals {a b : ℝ} (hab : a ≠ b) (s : ℕ) (da db : ℕ → ℝ) :
    twoPointHermitePoly a b s da db =
      ∑ j ∈ Finset.range (s + 1),
        (Polynomial.C (da j) * hermiteCardinalLeft a b s j +
          Polynomial.C (db j) * hermiteCardinalRight a b s j) := by
  refine (eq_twoPointHermitePoly_of_natDegree_le hab s ?_
    (fun k hk ↦ iteratedDeriv_sum_cardinal_left hab s da db hk)
    (fun k hk ↦ iteratedDeriv_sum_cardinal_right hab s da db hk)).symm
  refine (Polynomial.natDegree_sum_le _ _).trans (Finset.sup_le fun j _ ↦ ?_)
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_hermiteCardinalLeft_le a b s j)
  · exact (Polynomial.natDegree_C_mul_le _ _).trans (natDegree_hermiteCardinalRight_le a b s j)

/-- Banach-space two-point Hermite interpolant of `f : ℝ → E` of order `s` on `[a, b]`,
defined using `iteratedDerivWithin` on `Set.Icc a b`. -/
noncomputable def twoPointHermite {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (s : ℕ) (f : ℝ → E) (t : ℝ) : E :=
  ∑ j ∈ Finset.range (s + 1),
    ((hermiteCardinalLeft a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) a +
      (hermiteCardinalRight a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) b)

theorem twoPointHermite_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (s : ℕ) (f : ℝ → E) (t : ℝ) :
    twoPointHermite a b s f t =
      ∑ j ∈ Finset.range (s + 1),
        ((hermiteCardinalLeft a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) a +
          (hermiteCardinalRight a b s j).eval t • iteratedDerivWithin j f (Set.Icc a b) b) :=
  rfl

lemma twoPointHermite_contDiff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a b : ℝ) (s : ℕ) (f : ℝ → E) {n : WithTop ℕ∞} :
    ContDiff ℝ n (twoPointHermite a b s f) := by
  unfold twoPointHermite
  refine ContDiff.sum fun j _ ↦ ?_
  exact ((poly_eval_contDiff _ _).smul contDiff_const).add
    ((poly_eval_contDiff _ _).smul contDiff_const)

lemma twoPointHermite_real_eq {a b : ℝ} (hab : a ≠ b) (s : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    twoPointHermite a b s f t =
      (twoPointHermitePoly a b s
        (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) a)
        (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) b)).eval t := by
  rw [twoPointHermitePoly_eq_sum_cardinals hab s, twoPointHermite_def]
  simp [Polynomial.eval_finsetSum, smul_eq_mul, mul_comm]

/-- Endpoint derivative matching and vanishing `(2 * s + 2)`-nd derivative for real
`twoPointHermite` on `[a, b]` (`a < b`). -/
theorem iteratedDerivWithin_twoPointHermite_real {a b : ℝ} (hab : a < b) (s : ℕ) (f : ℝ → ℝ) :
    (∀ k ≤ s, iteratedDerivWithin k (twoPointHermite a b s f) (Set.Icc a b) a =
      iteratedDerivWithin k f (Set.Icc a b) a) ∧
    (∀ k ≤ s, iteratedDerivWithin k (twoPointHermite a b s f) (Set.Icc a b) b =
      iteratedDerivWithin k f (Set.Icc a b) b) ∧
    (∀ t ∈ Set.Icc a b,
      iteratedDerivWithin (2 * s + 2) (twoPointHermite a b s f) (Set.Icc a b) t = 0) := by
  have hcongr : twoPointHermite a b s f = fun t ↦
      (twoPointHermitePoly a b s
        (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) a)
        (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) b)).eval t := by
    ext t; exact twoPointHermite_real_eq hab.ne s f t
  rw [hcongr]
  set q := twoPointHermitePoly a b s
    (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) a)
    (fun j ↦ iteratedDerivWithin j f (Set.Icc a b) b)
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_, fun t ht ↦ ?_⟩
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (poly_eval_contDiff q _).contDiffAt (Set.left_mem_Icc.mpr hab.le)]
    exact iteratedDeriv_eval_twoPointHermitePoly_left hab.ne s _ _ hk
  · rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (poly_eval_contDiff q _).contDiffAt (Set.right_mem_Icc.mpr hab.le)]
    exact iteratedDeriv_eval_twoPointHermitePoly_right hab.ne s _ _ hk
  · have hq_deg : q.natDegree ≤ 2 * s + 1 := natDegree_twoPointHermitePoly_le a b s _ _
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (poly_eval_contDiff q _).contDiffAt ht, congrFun (q.iteratedDeriv (2 * s + 2)) t,
      Polynomial.iterate_derivative_eq_zero (by omega), Polynomial.eval_zero]

/-- Continuous-linear-map naturality of `twoPointHermite`. -/
lemma continuousLinearMap_comp_twoPointHermite {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (φ : E →L[ℝ] F)
    {a b : ℝ} (hab : a < b) (s : ℕ) {f : ℝ → E} (hf : ContDiffOn ℝ s f (Set.Icc a b))
    (t : ℝ) :
    φ (twoPointHermite a b s f t) = twoPointHermite a b s (fun x ↦ φ (f x)) t := by
  simp only [twoPointHermite_def, map_sum, map_add, map_smul]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hj_le : (j : WithTop ℕ∞) ≤ s := by
    have := Finset.mem_range.mp hj
    exact Nat.cast_le.mpr (by omega)
  rw [iteratedDerivWithin_clm_comp hab φ (hf.of_le hj_le) (Set.left_mem_Icc.mpr hab.le),
    iteratedDerivWithin_clm_comp hab φ (hf.of_le hj_le) (Set.right_mem_Icc.mpr hab.le)]

/-- Exact reproduction of real polynomials of degree at most `2 * s + 1` by `twoPointHermite`. -/
theorem twoPointHermite_poly_eq {a b : ℝ} (hab : a < b) (s : ℕ) {p : ℝ[X]}
    (hdeg : p.natDegree ≤ 2 * s + 1) (t : ℝ) :
    twoPointHermite a b s (fun x ↦ p.eval x) t = p.eval t := by
  rw [twoPointHermite_real_eq hab.ne s]
  congr 1
  refine (eq_twoPointHermitePoly_of_natDegree_le hab.ne s hdeg (fun k _ ↦ ?_) (fun k _ ↦ ?_)).symm
  · exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (poly_eval_contDiff p _).contDiffAt (Set.left_mem_Icc.mpr hab.le)).symm
  · exact (iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc hab)
      (poly_eval_contDiff p _).contDiffAt (Set.right_mem_Icc.mpr hab.le)).symm

private lemma iteratedDeriv_poly_comp_affine (q : ℝ[X]) (m h : ℝ) :
    ∀ k x, iteratedDeriv k
        (fun z ↦ (q.comp (Polynomial.C m + Polynomial.C h * Polynomial.X)).eval z) x =
      h ^ k * iteratedDeriv k (fun t ↦ q.eval t) (m + h * x)
  | 0, x => by simp [Polynomial.eval_comp]
  | k + 1, x => by
    have hfn : iteratedDeriv k
        (fun z ↦ (q.comp (Polynomial.C m + Polynomial.C h * Polynomial.X)).eval z) =
        fun z ↦ h ^ k * iteratedDeriv k (fun t ↦ q.eval t) (m + h * z) := by
      ext z; exact iteratedDeriv_poly_comp_affine q m h k z
    rw [iteratedDeriv_succ, hfn]
    have hinner : HasDerivAt
        (fun z ↦ iteratedDeriv k (fun t ↦ q.eval t) (m + h * z))
        (iteratedDeriv (k + 1) (fun t ↦ q.eval t) (m + h * x) * h) x := by
      have hlin : HasDerivAt (fun z ↦ m + h * z) h x := by
        simpa using ((hasDerivAt_id' x).const_mul h).const_add m
      have hq_cd : ContDiff ℝ ((k + 1 : ℕ) : WithTop ℕ∞) (fun t ↦ q.eval t) :=
        poly_eval_contDiff q _
      have hd : HasDerivAt (iteratedDeriv k (fun t ↦ q.eval t))
          (iteratedDeriv (k + 1) (fun t ↦ q.eval t) (m + h * x)) (m + h * x) := by
        rw [iteratedDeriv_succ]
        exact (hq_cd.differentiable_iteratedDeriv k
          (Nat.cast_lt.mpr (Nat.lt_succ_self k)) (m + h * x)).hasDerivAt
      exact hd.comp x hlin
    rw [(hinner.const_mul (h ^ k)).deriv]
    ring

/-- Affine scaling of the left Hermite cardinal polynomial under `t = m + h * u` (`h ≠ 0`):
$\ell_{\mathrm{E},j}^s(m + h u; m - h, m + h) = h^j \ell_{\mathrm{E},j}^s(u; -1, 1)$. -/
theorem hermiteCardinalLeft_affine_symm (m : ℝ) {h : ℝ} (hh : h ≠ 0) (s j : ℕ) (u : ℝ) :
    (hermiteCardinalLeft (m - h) (m + h) s j).eval (m + h * u) =
      h ^ j * (hermiteCardinalLeft (-1) 1 s j).eval u := by
  have hab : m - h ≠ m + h := fun heq ↦ hh (by linarith)
  set p : ℝ[X] := (hermiteCardinalLeft (m - h) (m + h) s j).comp
    (Polynomial.C m + Polynomial.C h * Polynomial.X)
  have hp_deg : p.natDegree ≤ 2 * s + 1 := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C m + Polynomial.C h * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (by simpa using (Polynomial.natDegree_C_mul_le h Polynomial.X).trans (by simp))
    exact (Nat.mul_le_mul_left _ hlin).trans
      (by simpa using natDegree_hermiteCardinalLeft_le (m - h) (m + h) s j)
  have hp_eq : p = Polynomial.C (h ^ j) * hermiteCardinalLeft (-1) 1 s j := by
    rw [hermiteCardinalLeft_def, twoPointHermitePoly_def,
      ← PaperLib.Polynomial.hermiteInterpolant_smul]
    have hsmul : (h ^ j • fun μ j₁ ↦ if μ = (-1 : ℝ) then (if j₁ = j then (1 : ℝ) else 0) else 0) =
        fun μ j₁ ↦ if μ = (-1 : ℝ) then (if j₁ = j then h ^ j else 0) else 0 := by
      ext μ j₁; by_cases hμ : μ = -1 <;> by_cases hj₁ : j₁ = j <;> simp [hμ, hj₁]
    rw [hsmul, ← twoPointHermitePoly_def]
    refine eq_twoPointHermitePoly_of_natDegree_le (a := -1) (b := 1) (by norm_num) s hp_deg
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [iteratedDeriv_poly_comp_affine _ m h k (-1), show m + h * (-1) = m - h by ring,
        hermiteCardinalLeft_def, iteratedDeriv_eval_twoPointHermitePoly_left hab s _ _ hk]
      split_ifs with hkj
      · subst hkj; simp
      · simp
    · rw [iteratedDeriv_poly_comp_affine _ m h k 1, show m + h * 1 = m + h by ring,
        hermiteCardinalLeft_def, iteratedDeriv_eval_twoPointHermitePoly_right hab s _ _ hk]
      simp
  simpa [p, Polynomial.eval_comp] using congrArg (fun q : ℝ[X] ↦ q.eval u) hp_eq

/-- Affine scaling of the right Hermite cardinal polynomial under `t = m + h * u` (`h ≠ 0`):
$\ell_{\mathrm{I},j}^s(m + h u; m - h, m + h) = h^j \ell_{\mathrm{I},j}^s(u; -1, 1)$. -/
theorem hermiteCardinalRight_affine_symm (m : ℝ) {h : ℝ} (hh : h ≠ 0) (s j : ℕ) (u : ℝ) :
    (hermiteCardinalRight (m - h) (m + h) s j).eval (m + h * u) =
      h ^ j * (hermiteCardinalRight (-1) 1 s j).eval u := by
  have hab : m - h ≠ m + h := fun heq ↦ hh (by linarith)
  set p : ℝ[X] := (hermiteCardinalRight (m - h) (m + h) s j).comp
    (Polynomial.C m + Polynomial.C h * Polynomial.X)
  have hp_deg : p.natDegree ≤ 2 * s + 1 := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C m + Polynomial.C h * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (by simpa using (Polynomial.natDegree_C_mul_le h Polynomial.X).trans (by simp))
    exact (Nat.mul_le_mul_left _ hlin).trans
      (by simpa using natDegree_hermiteCardinalRight_le (m - h) (m + h) s j)
  have hp_eq : p = Polynomial.C (h ^ j) * hermiteCardinalRight (-1) 1 s j := by
    rw [hermiteCardinalRight_def, twoPointHermitePoly_def,
      ← PaperLib.Polynomial.hermiteInterpolant_smul]
    have hsmul : (h ^ j • fun μ j₁ ↦ if μ = (-1 : ℝ) then (0 : ℝ) else if j₁ = j then 1 else 0) =
        fun μ j₁ ↦ if μ = (-1 : ℝ) then (0 : ℝ) else if j₁ = j then h ^ j else 0 := by
      ext μ j₁; by_cases hμ : μ = -1 <;> by_cases hj₁ : j₁ = j <;> simp [hμ, hj₁]
    rw [hsmul, ← twoPointHermitePoly_def]
    refine eq_twoPointHermitePoly_of_natDegree_le (a := -1) (b := 1) (by norm_num) s hp_deg
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · rw [iteratedDeriv_poly_comp_affine _ m h k (-1), show m + h * (-1) = m - h by ring,
        hermiteCardinalRight_def, iteratedDeriv_eval_twoPointHermitePoly_left hab s _ _ hk]
      simp
    · rw [iteratedDeriv_poly_comp_affine _ m h k 1, show m + h * 1 = m + h by ring,
        hermiteCardinalRight_def, iteratedDeriv_eval_twoPointHermitePoly_right hab s _ _ hk]
      split_ifs with hkj
      · subst hkj; simp
      · simp
  simpa [p, Polynomial.eval_comp] using congrArg (fun q : ℝ[X] ↦ q.eval u) hp_eq

/-- Endpoint reflection symmetry on `[0, 1]`:
$\ell_{\mathrm{I},j}^s(\sigma; 0, 1) = (-1)^j \ell_{\mathrm{E},j}^s(1 - \sigma; 0, 1)$. -/
theorem hermiteCardinalRight_unit_symm (s j : ℕ) (σ : ℝ) :
    (hermiteCardinalRight 0 1 s j).eval σ =
      (-1 : ℝ) ^ j * (hermiteCardinalLeft 0 1 s j).eval (1 - σ) := by
  set p : ℝ[X] := (hermiteCardinalLeft 0 1 s j).comp
    (Polynomial.C 1 + Polynomial.C (-1) * Polynomial.X)
  have hp_eval : ∀ x, p.eval x = (hermiteCardinalLeft 0 1 s j).eval (1 - x) := by
    intro x; simp [p, Polynomial.eval_comp, sub_eq_add_neg]
  have hp_deg : p.natDegree ≤ 2 * s + 1 := by
    refine (Polynomial.natDegree_comp_le).trans ?_
    have hlin : (Polynomial.C 1 + Polynomial.C (-1 : ℝ) * Polynomial.X).natDegree ≤ 1 :=
      (Polynomial.natDegree_add_le _ _).trans
        (max_le (by simp) ((Polynomial.natDegree_C_mul_le (-1 : ℝ) Polynomial.X).trans (by simp)))
    exact (Nat.mul_le_mul_left _ hlin).trans
      (by simpa using natDegree_hermiteCardinalLeft_le 0 1 s j)
  have hp_eq : Polynomial.C ((-1 : ℝ) ^ j) * p = hermiteCardinalRight 0 1 s j := by
    rw [hermiteCardinalRight_def]
    refine eq_twoPointHermitePoly_of_natDegree_le (a := 0) (b := 1) (by norm_num) s
      ((Polynomial.natDegree_C_mul_le ((-1 : ℝ) ^ j) p).trans hp_deg)
      (fun k hk ↦ ?_) (fun k hk ↦ ?_)
    · have hmul_fn : (fun x ↦ (Polynomial.C ((-1 : ℝ) ^ j) * p).eval x) =
          fun x ↦ (-1 : ℝ) ^ j * p.eval x := by ext x; simp
      rw [hmul_fn, iteratedDeriv_const_mul ((-1 : ℝ) ^ j) (poly_eval_contDiff p _).contDiffAt,
        iteratedDeriv_poly_comp_affine _ 1 (-1) k 0,
        show (1 : ℝ) + (-1 : ℝ) * 0 = 1 by ring, hermiteCardinalLeft_def,
        iteratedDeriv_eval_twoPointHermitePoly_right (by norm_num) s _ _ hk, mul_zero]; simp
    · have hmul_fn : (fun x ↦ (Polynomial.C ((-1 : ℝ) ^ j) * p).eval x) =
          fun x ↦ (-1 : ℝ) ^ j * p.eval x := by ext x; simp
      rw [hmul_fn, iteratedDeriv_const_mul ((-1 : ℝ) ^ j) (poly_eval_contDiff p _).contDiffAt,
        iteratedDeriv_poly_comp_affine _ 1 (-1) k 1,
        show (1 : ℝ) + (-1 : ℝ) * 1 = 0 by ring, hermiteCardinalLeft_def,
        iteratedDeriv_eval_twoPointHermitePoly_left (by norm_num) s _ _ hk]
      split_ifs with hkj
      · subst hkj; rw [mul_one, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
      · simp
  simpa [hp_eval] using (congrArg (fun q : ℝ[X] ↦ q.eval σ) hp_eq).symm

/-- Explicit $s = 0$ left cardinal polynomial on `[0, 1]`:
$\hat\ell_{\mathrm{E},0}^0(\sigma) = 1 - \sigma$. -/
theorem hermiteCardinalLeft_zero_zero :
    hermiteCardinalLeft 0 1 0 0 = 1 - Polynomial.X := by
  rw [hermiteCardinalLeft_def]
  refine (eq_twoPointHermitePoly_of_natDegree_le (a := 0) (b := 1) (by norm_num) 0 ?_ ?_ ?_).symm
  · exact (Polynomial.natDegree_sub_le _ _).trans (by simp)
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [iteratedDeriv_zero]
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [iteratedDeriv_zero]

/-- Explicit $s = 0$ right cardinal polynomial on `[0, 1]`:
$\hat\ell_{\mathrm{I},0}^0(\sigma) = \sigma$. -/
theorem hermiteCardinalRight_zero_zero :
    hermiteCardinalRight 0 1 0 0 = Polynomial.X := by
  rw [hermiteCardinalRight_def]
  refine (eq_twoPointHermitePoly_of_natDegree_le (a := 0) (b := 1) (by norm_num) 0 ?_ ?_ ?_).symm
  · simp
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [iteratedDeriv_zero]
  · intro k hk
    obtain rfl : k = 0 := by omega
    simp [iteratedDeriv_zero]

/-- Explicit $s = 1$ left value cardinal polynomial on `[0, 1]`:
$\hat\ell_{\mathrm{E},0}^1(\sigma) = (1 - \sigma)^2 (1 + 2\sigma)$. -/
theorem hermiteCardinalLeft_one_zero :
    hermiteCardinalLeft 0 1 1 0 = (1 - Polynomial.X) ^ 2 * (1 + 2 * Polynomial.X) := by
  rw [hermiteCardinalLeft_def]
  refine (eq_twoPointHermitePoly_of_natDegree_le (by norm_num) 1 ?_ ?_ ?_).symm
  · exact (Polynomial.natDegree_mul_le).trans (by
      have h1 : ((1 - Polynomial.X : ℝ[X]) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le).trans (by
          simpa using Nat.mul_le_mul_left 2
            ((Polynomial.natDegree_sub_le (1 : ℝ[X]) Polynomial.X).trans (by simp)))
      have h2 : (1 + 2 * Polynomial.X : ℝ[X]).natDegree ≤ 1 :=
        (Polynomial.natDegree_add_le _ _).trans (by simp)
      omega)
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [iteratedDeriv_zero]
    · simp only [iteratedDeriv_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + 2 * t))
          ((-2 * (1 - 0)) * (1 + 2 * 0) + (1 - 0) ^ 2 * 2) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - 0) ^ (2 - 1) * (-1)) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 0 := by
          simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).const_add 1
        convert h1.mul h2 using 1; ring
      rw [hd.deriv]; norm_num
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [iteratedDeriv_zero]
    · simp only [iteratedDeriv_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_add, Polynomial.eval_one, Polynomial.eval_ofNat, Polynomial.eval_X]
      have hd : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2 * (1 + 2 * t))
          ((-2 * (1 - 1)) * (1 + 2 * 1) + (1 - 1) ^ 2 * 2) 1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - 1) ^ (2 - 1) * (-1)) 1 :=
          ((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2
        have h2 : HasDerivAt (fun t : ℝ ↦ 1 + 2 * t) 2 1 := by
          simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul 2).const_add 1
        convert h1.mul h2 using 1; ring
      rw [hd.deriv]; norm_num

/-- Explicit $s = 1$ left slope cardinal polynomial on `[0, 1]`:
$\hat\ell_{\mathrm{E},1}^1(\sigma) = \sigma (1 - \sigma)^2$. -/
theorem hermiteCardinalLeft_one_one :
    hermiteCardinalLeft 0 1 1 1 = Polynomial.X * (1 - Polynomial.X) ^ 2 := by
  rw [hermiteCardinalLeft_def]
  refine (eq_twoPointHermitePoly_of_natDegree_le (by norm_num) 1 ?_ ?_ ?_).symm
  · exact (Polynomial.natDegree_mul_le).trans (by
      have h1 : ((1 - Polynomial.X : ℝ[X]) ^ 2).natDegree ≤ 2 :=
        (Polynomial.natDegree_pow_le).trans (by
          simpa using Nat.mul_le_mul_left 2
            ((Polynomial.natDegree_sub_le (1 : ℝ[X]) Polynomial.X).trans (by simp)))
      simp only [Polynomial.natDegree_X]
      omega)
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [iteratedDeriv_zero]
    · simp only [iteratedDeriv_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      have hd : HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ 2)
          (1 * (1 - 0) ^ 2 + 0 * (-2 * (1 - 0))) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 0 := hasDerivAt_id' 0
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - 0) ^ (2 - 1) * (-1)) 0 :=
          ((hasDerivAt_id' (0 : ℝ)).const_sub 1).pow 2
        convert h1.mul h2 using 1; ring
      rw [hd.deriv]; norm_num
  · intro k hk
    rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl
    · simp [iteratedDeriv_zero]
    · simp only [iteratedDeriv_one, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_one, Polynomial.eval_X]
      have hd : HasDerivAt (fun t : ℝ ↦ t * (1 - t) ^ 2)
          (1 * (1 - 1) ^ 2 + 1 * (-2 * (1 - 1))) 1 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t) 1 1 := hasDerivAt_id' 1
        have h2 : HasDerivAt (fun t : ℝ ↦ (1 - t) ^ 2) (2 * (1 - 1) ^ (2 - 1) * (-1)) 1 :=
          ((hasDerivAt_id' (1 : ℝ)).const_sub 1).pow 2
        convert h1.mul h2 using 1; ring
      rw [hd.deriv]; norm_num

end TwoPointHermite

end Quadrature
