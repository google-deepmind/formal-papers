module

public import PaperLib.Analysis.BooleanFunction.BohnenblustHille
public import PaperLib.Analysis.BooleanFunction.Hypercontractivity

import Mathlib.Analysis.MeanInequalities

/-!
# Multilinear Ray-Shift Interpolation and Symmetric Mixed-Norm Reduction

This module develops the analytical interpolation ingredients for subexponential discrete
Bohnenblust–Hille bounds on the Boolean hypercube $(\iota \to \mathrm{Bool}) \to \mathbb{R}$:

1. **Full multilinear extension and ray-shifted Chebyshev projection (`fullMultilinearEval`,
   `rayShiftBranchCoeff`, `rayShiftProj`)**: extension of arbitrary Boolean functions to
   $\iota \to \mathbb{R}$ satisfying the affine coordinate maximum principle
   `|fullMultilinearEval f z| ≤ ‖f‖`, together with the Defant–Mastyło–Pérez ray polynomial
   $\sum_{|S| \le d} \widehat{f}(S) \prod_{i \in S} ((1 - r)\sigma(y_i) + t \sigma(x_i))$ and its
   Markov–Chebyshev level-$k$ projection bound `HasFourierDegreeLE.abs_rayShiftProj_le`.
2. **Symmetric iterated Blei mixed-norm inequality (`Real.blei_mixed_norm_symm_le`,
   `Real.blei_mixed_norm_iterated_le`, `sum_powersetCard_rpow_fourierCoeff_le_mixed`)**: inductive
   coordinate peeling for permutation-invariant nonnegative tensors, reducing level-$m$
   $\ell_{2m/(m+1)}$ norms to mixed $\ell_{2k/(k+1)}(\ell_2)$ norms over $(U, V)$ splits with
   $|U| = k$, $|V| = m - k$.
3. **Hypercontractive mixed-norm level bound
   (`sum_powersetCard_rpow_fourierCoeff_le_hypercontractive`)**:
   combining the iterated Blei mixed-norm reduction, Parseval, $(2, 2k/(k+1))$ hypercontractivity
   for degree-$(d - k)$ polynomials, homogeneous level-$k$ Bohnenblust–Hille, and the ray-shifted
   Chebyshev bound.

## Main declarations

- `BooleanFunction.fullMultilinearEval`, `BooleanFunction.fullMultilinearEval_boolSign`,
  `BooleanFunction.abs_fullMultilinearEval_le_norm`: full multilinear extension and affine
  coordinate maximum principle on $[-1, 1]^\iota$.
- `BooleanFunction.rayShiftBranchCoeff`, `BooleanFunction.rayShiftProj`,
  `BooleanFunction.HasFourierDegreeLE.abs_rayShiftProj_le`: ray-shifted degree-$(d - k)$ branches
  and uniform $L^\infty$ Chebyshev bound.
- `Real.blei_mixed_norm_symm_le`, `Real.blei_mixed_norm_iterated_le`: symmetric single-step and
  iterated Blei mixed-norm inequalities.
- `BooleanFunction.sum_powersetCard_rpow_fourierCoeff_le_mixed`,
  `BooleanFunction.sum_powersetCard_rpow_fourierCoeff_le_hypercontractive`: mixed-norm and
  hypercontractive level-$m$ discrete Bohnenblust–Hille bounds.

## References

* Alexandros Eskenazis, Paata Ivanisvili, *Learning low-degree functions from a logarithmic
  number of random queries*, arXiv:2109.10162 (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open scoped BigOperators BooleanFunction Polynomial

private lemma norm_eq_of_fintype {ι : Type*} (inst₁ inst₂ : Fintype (ι → Bool))
    (f : (ι → Bool) → ℝ) :
    @norm ((ι → Bool) → ℝ)
        (@NormedRing.toNorm _ (@Pi.normedRing _ (fun _ ↦ ℝ) inst₁ _)) f =
      @norm ((ι → Bool) → ℝ)
        (@NormedRing.toNorm _ (@Pi.normedRing _ (fun _ ↦ ℝ) inst₂ _)) f := by
  obtain rfl := Subsingleton.elim inst₁ inst₂; rfl

/-! ### Section 1: Full Multilinear Extension and Ray-Shifted Chebyshev Bound -/

namespace BooleanFunction

open CommunicationComplexity (boolSign_false boolSign_true abs_boolSign)

local notation "σ" => CommunicationComplexity.boolSign
local notation "Ω[" ι "]" => (ι → Bool)

section FullMultilinearAndRay

variable {ι : Type*} [Fintype ι]

/-- Full multilinear extension of $f : (\iota \to \mathrm{Bool}) \to \mathbb{R}$ to
$z \in \mathbb{R}^\iota$, defined by
$\widetilde{f}(z) := \sum_{S \subseteq \iota} \widehat{f}(S)\,\prod_{i \in S} z_i$. -/
@[expose] def fullMultilinearEval (f : Ω[ι] → ℝ) (z : ι → ℝ) : ℝ :=
  ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i

/-- Definitional unfolding of `BooleanFunction.fullMultilinearEval`. -/
lemma fullMultilinearEval_def (f : Ω[ι] → ℝ) (z : ι → ℝ) :
    fullMultilinearEval f z = ∑ S : Finset ι, fourierCoeff f S * ∏ i ∈ S, z i := rfl

/-- Evaluation of `BooleanFunction.fullMultilinearEval` on the zero function vanishes. -/
@[simp, grind =]
lemma fullMultilinearEval_zero (z : ι → ℝ) :
    fullMultilinearEval (0 : Ω[ι] → ℝ) z = 0 := by
  simp [fullMultilinearEval_def]

/-- Evaluating `BooleanFunction.fullMultilinearEval` on Boolean sign vectors reproduces `f`. -/
theorem fullMultilinearEval_boolSign (f : Ω[ι] → ℝ) (x : Ω[ι]) :
    fullMultilinearEval f (fun i ↦ σ (x i)) = f x := by
  rw [fullMultilinearEval_def]
  simp_rw [← walshChar_def]
  exact (fourier_inversion f x).symm

private lemma fullMultilinearEval_update [DecidableEq ι] (f : Ω[ι] → ℝ) (z : ι → ℝ) (i : ι) :
    ∃ a b : ℝ, ∀ t : ℝ, fullMultilinearEval f (Function.update z i t) = a + b * t := by
  refine ⟨∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∉ S),
      fourierCoeff f S * ∏ j ∈ S, z j,
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ i ∈ S),
      fourierCoeff f S * ∏ j ∈ S.erase i, z j, fun t ↦ ?_⟩
  rw [fullMultilinearEval_def,
    ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun S : Finset ι ↦ i ∈ S), add_comm]
  congr 1
  · refine Finset.sum_congr rfl fun S hS ↦ congrArg (fourierCoeff f S * ·)
      (Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (fun hji ↦ (Finset.mem_filter.mp hS).2 (by rw [← hji]; exact hj)) t z)
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun S hS ↦ ?_
    have hprod : ∏ j ∈ S, Function.update z i t j = t * ∏ j ∈ S.erase i, z j := by
      rw [← Finset.mul_prod_erase S _ (Finset.mem_filter.mp hS).2, Function.update_self]
      exact congrArg (t * ·) (Finset.prod_congr rfl fun j hj ↦
        Function.update_of_ne (Finset.ne_of_mem_erase hj) t z)
    rw [hprod]; ring

private lemma abs_fullMultilinearEval_le_of_aux (f : Ω[ι] → ℝ) {M : ℝ}
    (hM : ∀ x : Ω[ι], |f x| ≤ M) (s : Finset ι) :
    ∀ z : ι → ℝ, (∀ j ∉ s, z j = 1 ∨ z j = -1) → (∀ j ∈ s, |z j| ≤ 1) →
      |fullMultilinearEval f z| ≤ M := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro z hz_bool _
    let x : Ω[ι] := fun j ↦ if z j = 1 then false else true
    have hzx : (fun j ↦ σ (x j)) = z := funext fun j ↦ by
      dsimp [x]
      rcases hz_bool j (Finset.notMem_empty j) with h1 | hm1
      · simp [h1, boolSign_false]
      · have hne : (-1 : ℝ) ≠ 1 := by norm_num
        simp [hm1, hne, boolSign_true]
    rw [← hzx, fullMultilinearEval_boolSign]; exact hM x
  | insert i s hi ih =>
    intro z hz_out hz_in
    have ih_branch (t : ℝ) (ht : t = 1 ∨ t = -1) :
        |fullMultilinearEval f (Function.update z i t)| ≤ M := by
      refine ih (Function.update z i t) (fun j hj ↦ ?_) (fun j hj ↦ ?_)
      · by_cases hji : j = i
        · subst hji; simpa using ht
        · rw [Function.update_of_ne hji]
          exact hz_out j (fun hm ↦ hj ((Finset.mem_insert.mp hm).resolve_left hji))
      · rw [Function.update_of_ne (fun h ↦ hi (by rw [← h]; exact hj))]
        exact hz_in j (Finset.mem_insert_of_mem hj)
    have hpos := ih_branch 1 (Or.inl rfl)
    have hneg := ih_branch (-1) (Or.inr rfl)
    obtain ⟨a, b, hab⟩ := fullMultilinearEval_update f z i
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hz_in i (Finset.mem_insert_self i s))
    have hw1 : 0 ≤ (1 + z i) / 2 := by linarith
    have hw2 : 0 ≤ (1 - z i) / 2 := by linarith
    have hcomb : fullMultilinearEval f z =
        ((1 + z i) / 2) * fullMultilinearEval f (Function.update z i 1) +
          ((1 - z i) / 2) * fullMultilinearEval f (Function.update z i (-1)) := by
      have h0 := hab (z i); rw [Function.update_eq_self] at h0; rw [h0, hab 1, hab (-1)]; ring
    rw [hcomb]
    calc |((1 + z i) / 2) * fullMultilinearEval f (Function.update z i 1) +
          ((1 - z i) / 2) * fullMultilinearEval f (Function.update z i (-1))|
        ≤ ((1 + z i) / 2) * |fullMultilinearEval f (Function.update z i 1)| +
            ((1 - z i) / 2) * |fullMultilinearEval f (Function.update z i (-1))| := by
          refine (abs_add_le _ _).trans_eq ?_
          rw [abs_mul, abs_mul, abs_of_nonneg hw1, abs_of_nonneg hw2]
      _ ≤ ((1 + z i) / 2) * M + ((1 - z i) / 2) * M := by gcongr
      _ = M := by ring

/-- **Affine coordinate maximum principle for `fullMultilinearEval`**: for every
$z \in [-1, 1]^\iota$, $|\widetilde{f}(z)| \le \|f\|_\infty$. -/
theorem abs_fullMultilinearEval_le_norm (f : Ω[ι] → ℝ) {z : ι → ℝ} (hz : ∀ i, |z i| ≤ 1) :
    |fullMultilinearEval f z| ≤ ‖f‖ :=
  abs_fullMultilinearEval_le_of_aux f
    (fun x ↦ by simpa only [Real.norm_eq_abs] using norm_le_pi_norm f x)
    Finset.univ z (fun j hj ↦ absurd (Finset.mem_univ j) hj) (fun j _ ↦ hz j)

/-- Ray-shifted degree-$(d - k)$ Walsh coefficient branch at coordinate subset $U \subseteq \iota$:
$h_U(y) := \sum_{|V| \le d - k,\ U \cap V = \emptyset}
\widehat{f}(U \cup V)\,(1 - r)^{|V|}\,\chi_V(y)$. -/
@[expose] def rayShiftBranchCoeff [DecidableEq ι] (d k : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (y : Ω[ι])
    (U : Finset ι) : ℝ :=
  ∑ V ∈ Finset.univ.filter (fun V : Finset ι ↦ V.card ≤ d - k ∧ Disjoint U V),
    fourierCoeff f (U ∪ V) * (1 - r) ^ V.card * walshChar V y

/-- Definitional unfolding of `BooleanFunction.rayShiftBranchCoeff`. -/
lemma rayShiftBranchCoeff_def [DecidableEq ι] (d k : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (y : Ω[ι])
    (U : Finset ι) :
    rayShiftBranchCoeff d k r f y U =
      ∑ V ∈ Finset.univ.filter (fun V : Finset ι ↦ V.card ≤ d - k ∧ Disjoint U V),
        fourierCoeff f (U ∪ V) * (1 - r) ^ V.card * walshChar V y := rfl

/-- Ray-shifted homogeneous level-$k$ polynomial:
$g_y(x) := \sum_{|U| = k} h_U(y)\,\chi_U(x)$. -/
@[expose] def rayShiftProj [DecidableEq ι] (d k : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (y x : Ω[ι]) : ℝ :=
  ∑ U ∈ (Finset.univ : Finset ι).powersetCard k, rayShiftBranchCoeff d k r f y U * walshChar U x

/-- Definitional unfolding of `BooleanFunction.rayShiftProj`. -/
lemma rayShiftProj_def [DecidableEq ι] (d k : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (y x : Ω[ι]) :
    rayShiftProj d k r f y x =
      ∑ U ∈ (Finset.univ : Finset ι).powersetCard k,
        rayShiftBranchCoeff d k r f y U * walshChar U x := rfl

private lemma coeff_prod_linear {α : Type*} [DecidableEq α] (S : Finset α) (a b : α → ℝ) (k : ℕ) :
    (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)).coeff k =
      ∑ U ∈ S.powersetCard k, (∏ i ∈ S \ U, a i) * ∏ i ∈ U, b i := by
  have hprod :
      (∏ i ∈ S, (Polynomial.C (a i) + Polynomial.C (b i) * Polynomial.X)) =
        ∑ U ∈ S.powerset,
          Polynomial.C ((∏ i ∈ S \ U, a i) * ∏ i ∈ U, b i) * Polynomial.X ^ U.card := by
    simp_rw [add_comm (Polynomial.C (a _)) (Polynomial.C (b _) * Polynomial.X)]
    rw [Finset.prod_add]
    refine Finset.sum_congr rfl fun U _ ↦ ?_
    have hC : ∏ i ∈ U, (Polynomial.C (b i) * Polynomial.X) =
        Polynomial.C (∏ i ∈ U, b i) * Polynomial.X ^ U.card := by
      rw [Finset.prod_mul_distrib, map_prod, Finset.prod_const]
    have hA : ∏ i ∈ S \ U, Polynomial.C (a i) = Polynomial.C (∏ i ∈ S \ U, a i) :=
      (map_prod Polynomial.C a (S \ U)).symm
    rw [hC, hA, map_mul]
    ring
  rw [hprod, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul_X_pow]
  rw [← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun U _ ↦ rfl
  ext U
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.mem_powersetCard]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2.symm⟩⟩

private lemma coeff_comp_C_mul_X (P : ℝ[X]) (r : ℝ) (k : ℕ) :
    (P.comp (Polynomial.C r * Polynomial.X)).coeff k = r ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.add_comp, Polynomial.coeff_add, hp, hq]
    ring
  | monomial n c =>
    rw [Polynomial.C_mul_X_pow_eq_monomial.symm]
    simp only [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.pow_comp, Polynomial.X_comp,
      mul_pow, ← map_pow Polynomial.C r n, ← mul_assoc, ← map_mul Polynomial.C,
      Polynomial.coeff_C_mul_X_pow]
    split_ifs with h
    · subst h; ring
    · ring

private lemma degree_comp_C_mul_X_le (P : ℝ[X]) (r : ℝ) {d : ℕ} (hP : P.degree ≤ d) :
    (P.comp (Polynomial.C r * Polynomial.X)).degree ≤ d := by
  by_cases hr : r = 0
  · subst hr
    simp only [map_zero, zero_mul, Polynomial.comp_zero]
    exact Polynomial.degree_C_le.trans (WithBot.coe_nonneg.mpr (Nat.zero_le d))
  · have hdeg1 : (Polynomial.C r * Polynomial.X).degree = 1 := Polynomial.degree_C_mul_X hr
    rw [Polynomial.degree_comp (by rw [hdeg1]; decide), hdeg1, mul_one]
    exact hP

private noncomputable def rayShiftPoly (d : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (x y : Ω[ι]) : ℝ[X] :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d),
    Polynomial.C (fourierCoeff f S) *
      ∏ i ∈ S, (Polynomial.C ((1 - r) * σ (y i)) + Polynomial.C (σ (x i)) * Polynomial.X)

private lemma degree_rayShiftPoly_le (d : ℕ) (r : ℝ) (f : Ω[ι] → ℝ) (x y : Ω[ι]) :
    (rayShiftPoly d r f x y).degree ≤ d := by
  rw [rayShiftPoly]
  refine (Polynomial.degree_sum_le _ _).trans (Finset.sup_le fun S hS ↦ ?_)
  have hSd : S.card ≤ d := (Finset.mem_filter.mp hS).2
  refine (Polynomial.degree_mul_le _ _).trans ?_
  have hprod_deg : (∏ i ∈ S, (Polynomial.C ((1 - r) * σ (y i)) +
      Polynomial.C (σ (x i)) * Polynomial.X)).degree ≤ (S.card : WithBot ℕ) := by
    refine (Polynomial.degree_prod_le S _).trans ?_
    calc ∑ i ∈ S, (Polynomial.C ((1 - r) * σ (y i)) +
            Polynomial.C (σ (x i)) * Polynomial.X).degree
        ≤ ∑ _i ∈ S, (1 : WithBot ℕ) := by
          refine Finset.sum_le_sum fun i _ ↦ Polynomial.degree_add_le_of_degree_le
            (Polynomial.degree_C_le.trans (WithBot.coe_le_coe.mpr (Nat.zero_le 1)))
            (Polynomial.degree_C_mul_X_le _)
      _ = (S.card : WithBot ℕ) := by simp
  calc (Polynomial.C (fourierCoeff f S)).degree + (∏ i ∈ S,
          (Polynomial.C ((1 - r) * σ (y i)) + Polynomial.C (σ (x i)) * Polynomial.X)).degree
      ≤ 0 + (S.card : WithBot ℕ) := add_le_add Polynomial.degree_C_le hprod_deg
    _ = (S.card : WithBot ℕ) := zero_add _
    _ ≤ d := by exact_mod_cast hSd

private lemma eval_rayShiftPoly {d : ℕ} (r : ℝ) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f)
    (x y : Ω[ι]) (t : ℝ) :
    (rayShiftPoly d r f x y).eval t =
      fullMultilinearEval f (fun i ↦ (1 - r) * σ (y i) + t * σ (x i)) := by
  rw [rayShiftPoly, ← Polynomial.coe_evalRingHom, map_sum]
  simp only [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_prod, Polynomial.eval_add, Polynomial.eval_X, mul_comm (σ (x _)) t]
  rw [fullMultilinearEval_def]
  refine Finset.sum_subset (Finset.filter_subset _ _) fun S _ hnot ↦ ?_
  have hgt : d < S.card := lt_of_not_ge fun hle ↦
    hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hle⟩)
  rw [hf S hgt, zero_mul]

private lemma coeff_rayShiftPoly [DecidableEq ι] {d k : ℕ} (hkd : k ≤ d) (r : ℝ)
    (f : Ω[ι] → ℝ) (x y : Ω[ι]) :
    (rayShiftPoly d r f x y).coeff k = rayShiftProj d k r f y x := by
  rw [rayShiftPoly, ← Polynomial.lcoeff_apply, map_sum]
  simp_rw [Polynomial.lcoeff_apply, Polynomial.coeff_C_mul, coeff_prod_linear, Finset.mul_sum]
  let P_S := Finset.univ.filter (fun S : Finset ι ↦ S.card ≤ d)
  let P_U := (Finset.univ : Finset ι).powersetCard k
  calc ∑ S ∈ P_S, ∑ U ∈ S.powersetCard k,
        fourierCoeff f S * ((∏ i ∈ S \ U, (1 - r) * σ (y i)) * ∏ i ∈ U, σ (x i))
      = ∑ S ∈ P_S, ∑ U ∈ P_U,
          if U ⊆ S then
            fourierCoeff f S * ((∏ i ∈ S \ U, (1 - r) * σ (y i)) * ∏ i ∈ U, σ (x i))
          else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext U
        simp [P_U, Finset.mem_powersetCard, and_comm]
    _ = ∑ U ∈ P_U, ∑ S ∈ P_S.filter (fun S ↦ U ⊆ S),
          fourierCoeff f S * ((∏ i ∈ S \ U, (1 - r) * σ (y i)) * ∏ i ∈ U, σ (x i)) := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        conv_rhs => rw [Finset.sum_filter]
    _ = rayShiftProj d k r f y x := by
        rw [rayShiftProj_def]
        refine Finset.sum_congr rfl fun U hU ↦ ?_
        have hUk : U.card = k := (Finset.mem_powersetCard.mp hU).2
        rw [rayShiftBranchCoeff_def, Finset.sum_mul]
        refine Finset.sum_bij (fun S _ ↦ S \ U) ?_ ?_ ?_ ?_
        · intro S hS
          rcases Finset.mem_filter.mp hS with ⟨hSP, hUS⟩
          have hSd : S.card ≤ d := (Finset.mem_filter.mp hSP).2
          have hcard : (S \ U).card ≤ d - k := by
            rw [Finset.card_sdiff_of_subset hUS, hUk]; omega
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard, disjoint_sdiff_self_right⟩
        · intro S₁ hS₁ S₂ hS₂ heq
          have h1 := (Finset.mem_filter.mp hS₁).2
          have h2 := (Finset.mem_filter.mp hS₂).2
          rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, heq]
        · intro V hV
          rcases Finset.mem_filter.mp hV with ⟨_, hVd, hdisj⟩
          have hcard : (U ∪ V).card ≤ d := by
            rw [Finset.card_union_of_disjoint hdisj, hUk]; omega
          refine ⟨U ∪ V, Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcard⟩, Finset.subset_union_left⟩, ?_⟩
          exact Finset.union_sdiff_cancel_left hdisj
        · intro S hS
          have hUS : U ⊆ S := (Finset.mem_filter.mp hS).2
          rw [Finset.union_sdiff_of_subset hUS, Finset.prod_mul_distrib, Finset.prod_const,
            ← walshChar_def, ← walshChar_def]
          ring

/-- **Uniform ray-shifted Chebyshev projection bound**: if $f : (\iota \to \mathrm{Bool}) \to
\mathbb{R}$ has Walsh–Fourier degree at most $d$, $k \le d$, and $0 < r \le 1$, then for all
$x, y \in \iota \to \mathrm{Bool}$,
$|\mathrm{rayShiftProj}\ d\ k\ r\ f\ y\ x| \le r^{-k} \frac{d^k}{k!}\,\|f\|_\infty$. -/
theorem HasFourierDegreeLE.abs_rayShiftProj_le [DecidableEq ι] {d k : ℕ} (hkd : k ≤ d)
    {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1) {f : Ω[ι] → ℝ} (hf : HasFourierDegreeLE d f)
    (y x : Ω[ι]) :
    |rayShiftProj d k r f y x| ≤
      (r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)) * ‖f‖ := by
  let P := rayShiftPoly d r f x y
  let Q := P.comp (Polynomial.C r * Polynomial.X)
  have hQdeg : Q.degree ≤ d := degree_comp_C_mul_X_le P r (degree_rayShiftPoly_le d r f x y)
  have hQbnd : ∀ u ∈ Set.Icc (-1 : ℝ) 1, |Q.eval u| ≤ ‖f‖ := fun u hu ↦ by
    have hu1 : |u| ≤ 1 := abs_le.mpr (Set.mem_Icc.mp hu)
    have hev : Q.eval u = P.eval (r * u) := by
      dsimp [Q]
      rw [Polynomial.eval_comp, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    rw [hev, eval_rayShiftPoly r hf x y (r * u),
      norm_eq_of_fintype Pi.instFintype instFintypeBoolCube f]
    refine abs_fullMultilinearEval_le_norm f fun i ↦ ?_
    calc |(1 - r) * σ (y i) + (r * u) * σ (x i)|
        ≤ |(1 - r) * σ (y i)| + |(r * u) * σ (x i)| := abs_add_le _ _
      _ = (1 - r) + r * |u| := by
          rw [abs_mul, abs_mul, abs_boolSign, abs_boolSign, mul_one, mul_one,
            abs_of_nonneg (sub_nonneg.mpr hr1), abs_mul, abs_of_pos hr0]
      _ ≤ (1 - r) + r * 1 := by gcongr
      _ = 1 := by ring
  have hQcoeff := Polynomial.Chebyshev.abs_coeff_le_chebyshevTildeCoeff hkd hQdeg
    (norm_nonneg f) hQbnd
  have hQcoeff_eq : Q.coeff k = r ^ k * rayShiftProj d k r f y x := by
    dsimp [Q]; rw [coeff_comp_C_mul_X, coeff_rayShiftPoly hkd]
  rw [hQcoeff_eq, abs_mul, abs_of_pos (pow_pos hr0 k)] at hQcoeff
  have hcheb := hQcoeff.trans (mul_le_mul_of_nonneg_right
    (Polynomial.Chebyshev.abs_chebyshevTildeCoeff_le d k) (norm_nonneg f))
  have hrk : 0 < r ^ k := pow_pos hr0 k
  calc |rayShiftProj d k r f y x|
      = (r⁻¹) ^ k * (r ^ k * |rayShiftProj d k r f y x|) := by
        rw [inv_pow]; field_simp [hrk.ne']
    _ ≤ (r⁻¹) ^ k * (((d : ℝ) ^ k / (k.factorial : ℝ)) * ‖f‖) :=
        mul_le_mul_of_nonneg_left hcheb (by positivity)
    _ = (r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)) * ‖f‖ := by ring

end FullMultilinearAndRay

end BooleanFunction

/-! ### Section 2: Symmetric Iterated Blei Mixed-Norm Inequality -/

namespace Real

private def snocLastPerm {m : ℕ} (j : Fin (m + 2)) : Equiv.Perm (Fin (m + 2)) :=
  Equiv.ofBijective (Fin.snoc j.succAbove j)
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim (Fin.succAbove_ne j b' hab.symm)
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc] at hab
          exact False.elim (Fin.succAbove_ne j a' hab)
        | cast b' =>
          simp only [Fin.snoc_castSucc] at hab
          rw [Fin.succAbove_right_inj.mp hab], rfl⟩)

private lemma insertNth_comp_snocLastPerm {m n : ℕ} (j : Fin (m + 2)) (x : Fin n)
    (i' : Fin (m + 1) → Fin n) :
    (Fin.insertNth j x i') ∘ ⇑(snocLastPerm j) = Fin.snoc i' x := by
  funext t
  change Fin.insertNth (α := fun _ ↦ Fin n) j x i'
      (Fin.snoc (α := fun _ ↦ Fin (m + 2)) j.succAbove j t) =
    Fin.snoc (α := fun _ ↦ Fin n) i' x t
  induction t using Fin.lastCases with
  | last => simp
  | cast t' => simp

/-- **Symmetric single-step Blei mixed-norm inequality**: for a permutation-invariant nonnegative
tensor $a : (\mathrm{Fin}\,(m + 2) \to \mathrm{Fin}\,n) \to \mathbb{R}$,
$\|a\|_{\ell_{\mathrm{bh}(m+2)}} \le
\bigl(\sum_{w} (\sum_x a(\mathrm{snoc}\,w\,x)^2)^{\mathrm{bh}(m+1)/2}\bigr)^
{1 / \mathrm{bh}(m+1)}$. -/
theorem blei_mixed_norm_symm_le {m n : ℕ} (a : (Fin (m + 2) → Fin n) → ℝ) (ha : ∀ i, 0 ≤ a i)
    (hperm : ∀ (p : Equiv.Perm (Fin (m + 2))) (i : Fin (m + 2) → Fin n), a (i ∘ p) = a i) :
    (∑ i : Fin (m + 2) → Fin n, a i ^ TauCeti.bhExponent (m + 2)) ^
        (1 / TauCeti.bhExponent (m + 2)) ≤
      (∑ i' : Fin (m + 1) → Fin n,
        (∑ x : Fin n, a (Fin.snoc i' x) ^ 2) ^ (TauCeti.bhExponent (m + 1) / 2)) ^
          (1 / TauCeti.bhExponent (m + 1)) := by
  have hblei := Real.blei_mixed_norm_le a ha
  let rhs : ℝ :=
    (∑ i' : Fin (m + 1) → Fin n,
      (∑ x : Fin n, a (Fin.snoc i' x) ^ 2) ^ (TauCeti.bhExponent (m + 1) / 2)) ^
        (1 / TauCeti.bhExponent (m + 1))
  have hrhs_nn : 0 ≤ rhs := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _
  have hfac (j : Fin (m + 2)) :
      (∑ i' : Fin (m + 1) → Fin n,
        (∑ x : Fin n, a (Fin.insertNth j x i') ^ 2) ^ (TauCeti.bhExponent (m + 1) / 2)) ^
          (1 / TauCeti.bhExponent (m + 1)) = rhs := by
    dsimp only [rhs]
    refine congrArg (· ^ (1 / TauCeti.bhExponent (m + 1))) (Finset.sum_congr rfl fun i' _ ↦
      congrArg (· ^ (TauCeti.bhExponent (m + 1) / 2)) (Finset.sum_congr rfl fun x _ ↦
        congrArg (· ^ 2) ?_))
    rw [← hperm (snocLastPerm j) (Fin.insertNth j x i'), insertNth_comp_snocLastPerm]
  refine hblei.trans_eq ?_
  simp_rw [hfac, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [← Real.rpow_natCast rhs (m + 2), ← Real.rpow_mul hrhs_nn,
    mul_one_div_cancel (by positivity : ((m + 2 : ℕ) : ℝ) ≠ 0), Real.rpow_one]

private lemma append_snoc_eq {k s n : ℕ} (u : Fin k → Fin n) (v : Fin s → Fin n) (x : Fin n) :
    Fin.snoc (Fin.append u v) x = Fin.append u (Fin.snoc v x) := by
  funext t
  by_cases ht1 : t.val < k
  · have hL : t = (Fin.castAdd s ⟨t.val, ht1⟩).castSucc := Fin.ext rfl
    have hR : t = Fin.castAdd (s + 1) ⟨t.val, ht1⟩ := Fin.ext rfl
    conv_lhs => rw [hL, Fin.snoc_castSucc, Fin.append_left]
    conv_rhs => rw [hR, Fin.append_left]
  · by_cases ht2 : t.val < k + s
    · let j : Fin s := ⟨t.val - k, by omega⟩
      have hL : t = (Fin.natAdd k j).castSucc := Fin.ext (by simp [j]; omega)
      have hR : t = Fin.natAdd k j.castSucc := Fin.ext (by simp [j]; omega)
      conv_lhs => rw [hL, Fin.snoc_castSucc, Fin.append_right]
      conv_rhs => rw [hR, Fin.append_right, Fin.snoc_castSucc]
    · have ht_lt : t.val < k + s + 1 := by simpa only [Nat.add_eq] using t.isLt
      have ht_eq : t.val = k + s := by omega
      have hL : t = Fin.last (k.add s) := Fin.ext (by simp [ht_eq, Nat.add_eq])
      have hR : t = Fin.natAdd k (Fin.last s) := Fin.ext (by simp [ht_eq])
      conv_lhs => rw [hL, Fin.snoc_last]
      conv_rhs => rw [hR, Fin.append_right, Fin.snoc_last]

private def snocProdEquiv (s n : ℕ) : (Fin s → Fin n) × Fin n ≃ (Fin (s + 1) → Fin n) where
  toFun q := Fin.snoc q.1 q.2
  invFun w := (Fin.init w, w (Fin.last s))
  left_inv q := Prod.ext (by dsimp; rw [Fin.init_snoc]) (by dsimp; rw [Fin.snoc_last])
  right_inv w := Fin.snoc_init_self w

private def snocExtPerm {m : ℕ} (p : Equiv.Perm (Fin m)) : Equiv.Perm (Fin (m + 1)) :=
  Equiv.ofBijective (Fin.snoc (Fin.castSucc ∘ p) (Fin.last m))
    ((Fintype.bijective_iff_injective_and_card _).mpr ⟨fun a b hab ↦ by
      induction a using Fin.lastCases with
      | last =>
        induction b using Fin.lastCases with
        | last => rfl
        | cast b' =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at hab
          exact False.elim ((Fin.castSucc_lt_last (p b')).ne hab.symm)
      | cast a' =>
        induction b using Fin.lastCases with
        | last =>
          simp only [Fin.snoc_last, Fin.snoc_castSucc, Function.comp_apply] at hab
          exact False.elim ((Fin.castSucc_lt_last (p a')).ne hab)
        | cast b' =>
          simp only [Fin.snoc_castSucc, Function.comp_apply] at hab
          rw [p.injective (Fin.castSucc_injective m hab)], rfl⟩)

private lemma snoc_comp_perm {m n : ℕ} (p : Equiv.Perm (Fin m)) (w : Fin m → Fin n) (x : Fin n) :
    Fin.snoc (w ∘ p) x = (Fin.snoc w x) ∘ ⇑(snocExtPerm p) := by
  funext t
  change Fin.snoc (α := fun _ ↦ Fin n) (w ∘ p) x t =
    Fin.snoc (α := fun _ ↦ Fin n) w x
      (Fin.snoc (α := fun _ ↦ Fin (m + 1)) (Fin.castSucc ∘ p) (Fin.last m) t)
  induction t using Fin.lastCases with
  | last => simp
  | cast t' => simp

private lemma append_zero_elim {k n : ℕ} (u : Fin k → Fin n) (v : Fin 0 → Fin n) :
    Fin.append u v = u := by
  funext t
  have h : t = Fin.castAdd 0 t := Fin.ext rfl
  conv_lhs => rw [h, Fin.append_left]

/-- **Iterated symmetric Blei mixed-norm inequality**: for $k \ge 1$, $s \in \mathbb{N}$, and a
permutation-invariant nonnegative tensor $a : (\mathrm{Fin}\,(k + s) \to \mathrm{Fin}\,n) \to
\mathbb{R}$,
$\|a\|_{\ell_{\mathrm{bh}(k+s)}} \le \bigl(\sum_{u : \mathrm{Fin}\,k \to \mathrm{Fin}\,n}
(\sum_{v : \mathrm{Fin}\,s \to \mathrm{Fin}\,n} a(\mathrm{append}\,u\,v)^2)^{\mathrm{bh}(k)/2}
\bigr)^{1 / \mathrm{bh}(k)}$. -/
theorem blei_mixed_norm_iterated_le {k s n : ℕ} (hk : 1 ≤ k) (a : (Fin (k + s) → Fin n) → ℝ)
    (ha : ∀ i, 0 ≤ a i)
    (hperm : ∀ (p : Equiv.Perm (Fin (k + s))) (i : Fin (k + s) → Fin n), a (i ∘ p) = a i) :
    (∑ i : Fin (k + s) → Fin n, a i ^ TauCeti.bhExponent (k + s)) ^
        (1 / TauCeti.bhExponent (k + s)) ≤
      (∑ u : Fin k → Fin n,
        (∑ v : Fin s → Fin n, a (Fin.append u v) ^ 2) ^ (TauCeti.bhExponent k / 2)) ^
          (1 / TauCeti.bhExponent k) := by
  induction s with
  | zero =>
    refine le_of_eq ?_
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have huniq : (Finset.univ : Finset (Fin 0 → Fin n)) = {Fin.elim0} := by
      ext v
      simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
      exact Subsingleton.elim v Fin.elim0
    rw [huniq, Finset.sum_singleton, append_zero_elim,
      ← Real.rpow_natCast (a u) 2, ← Real.rpow_mul (ha u)]
    congr 1
    simp only [Nat.add_zero, Nat.cast_ofNat]
    ring
  | succ s ih =>
    obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
    let m := k' + s
    let eFin : Fin (m + 2) ≃ Fin ((k' + 1) + (s + 1)) := finCongr (by omega)
    let eFun : (Fin (m + 2) → Fin n) ≃ (Fin ((k' + 1) + (s + 1)) → Fin n) :=
      ⟨fun g ↦ g ∘ eFin.symm, fun g ↦ g ∘ eFin,
        fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
    let a' : (Fin (m + 2) → Fin n) → ℝ := fun g ↦ a (g ∘ eFin.symm)
    have ha' : ∀ g, 0 ≤ a' g := fun g ↦ ha _
    have hperm' : ∀ (p : Equiv.Perm (Fin (m + 2))) (g : Fin (m + 2) → Fin n),
        a' (g ∘ p) = a' g := fun p g ↦ by
      let p' : Equiv.Perm (Fin ((k' + 1) + (s + 1))) := (eFin.symm.trans p).trans eFin
      have hcomp : (g ∘ p) ∘ eFin.symm = (g ∘ eFin.symm) ∘ p' := by
        funext t; simp [p']
      dsimp only [a']
      rw [hcomp]
      exact hperm p' (g ∘ eFin.symm)
    have hstep := blei_mixed_norm_symm_le a' ha' hperm'
    have hm2 : TauCeti.bhExponent ((k' + 1) + (s + 1)) = TauCeti.bhExponent (m + 2) :=
      congrArg TauCeti.bhExponent (by omega)
    have hL : (∑ i : Fin ((k' + 1) + (s + 1)) → Fin n,
          a i ^ TauCeti.bhExponent ((k' + 1) + (s + 1))) ^
            (1 / TauCeti.bhExponent ((k' + 1) + (s + 1))) =
        (∑ g : Fin (m + 2) → Fin n, a' g ^ TauCeti.bhExponent (m + 2)) ^
            (1 / TauCeti.bhExponent (m + 2)) := by
      rw [← hm2]
      congr 1
      exact (eFun.sum_comp (fun i ↦ a i ^ TauCeti.bhExponent ((k' + 1) + (s + 1)))).symm
    let b : (Fin ((k' + 1) + s) → Fin n) → ℝ :=
      fun w ↦ Real.sqrt (∑ x : Fin n, a (Fin.snoc w x) ^ 2)
    have hb : ∀ w, 0 ≤ b w := fun _ ↦ Real.sqrt_nonneg _
    have hbperm : ∀ (p : Equiv.Perm (Fin ((k' + 1) + s))) (w : Fin ((k' + 1) + s) → Fin n),
        b (w ∘ p) = b w := fun p w ↦ by
      dsimp [b]
      congr 1
      refine Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ 2) ?_
      rw [snoc_comp_perm, hperm (snocExtPerm p) (Fin.snoc w x)]
    have hm1 : TauCeti.bhExponent (m + 1) = TauCeti.bhExponent ((k' + 1) + s) :=
      congrArg TauCeti.bhExponent (by omega)
    have hR : (∑ i' : Fin (m + 1) → Fin n,
          (∑ x : Fin n, a' (Fin.snoc i' x) ^ 2) ^ (TauCeti.bhExponent (m + 1) / 2)) ^
            (1 / TauCeti.bhExponent (m + 1)) =
        (∑ w : Fin ((k' + 1) + s) → Fin n,
          b w ^ TauCeti.bhExponent ((k' + 1) + s)) ^
            (1 / TauCeti.bhExponent ((k' + 1) + s)) := by
      let eSub : Fin (m + 1) ≃ Fin ((k' + 1) + s) := finCongr (by omega)
      let eW : (Fin (m + 1) → Fin n) ≃ (Fin ((k' + 1) + s) → Fin n) :=
        ⟨fun i' ↦ i' ∘ eSub.symm, fun w ↦ w ∘ eSub,
          fun _ ↦ funext fun _ ↦ by simp, fun _ ↦ funext fun _ ↦ by simp⟩
      rw [hm1]
      congr 1
      refine Eq.trans ?_ (eW.sum_comp (fun w ↦ b w ^ TauCeti.bhExponent ((k' + 1) + s)))
      refine Finset.sum_congr rfl fun i' _ ↦ ?_
      dsimp only [b, a', eW]
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
        show (1 / 2 : ℝ) * TauCeti.bhExponent ((k' + 1) + s) =
          TauCeti.bhExponent ((k' + 1) + s) / 2 by ring]
      refine congrArg (· ^ (TauCeti.bhExponent ((k' + 1) + s) / 2))
        (Finset.sum_congr rfl fun x _ ↦ congrArg (· ^ 2) ?_)
      have hsnoc : (Fin.snoc i' x) ∘ eFin.symm = Fin.snoc (i' ∘ eSub.symm) x := by
        funext t
        induction t using Fin.lastCases with
        | last =>
          have hlast : eFin.symm (Fin.last ((k' + 1) + s)) = Fin.last (m + 1) := by
            ext; simp [eFin, m]; omega
          simp [hlast]
        | cast t' =>
          have hcast : eFin.symm t'.castSucc = (eSub.symm t').castSucc := by
            ext; simp [eFin, eSub]
          simp [hcast]
      exact congrArg a hsnoc
    have hih := ih b hb hbperm
    refine (hL.symm ▸ (hstep.trans hR.le)).trans (hih.trans_eq ?_)
    congr 1
    refine Finset.sum_congr rfl fun u _ ↦ congrArg (· ^ (TauCeti.bhExponent (k' + 1) / 2)) ?_
    have hsq (v : Fin s → Fin n) :
        b (Fin.append u v) ^ 2 = ∑ x : Fin n, a (Fin.append u (Fin.snoc v x)) ^ 2 := by
      dsimp [b]
      rw [Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
      refine Finset.sum_congr rfl fun x _ ↦ ?_
      rw [append_snoc_eq]
    simp_rw [hsq]
    rw [← Fintype.sum_prod_type']
    simpa [snocProdEquiv] using (snocProdEquiv s n).sum_comp (fun w ↦ a (Fin.append u w) ^ 2)

end Real

/-! ### Section 3: Hypercontractive Mixed-Norm Level Bound -/

namespace BooleanFunction

local notation "Ω[" ι "]" => (ι → Bool)

private lemma card_injective_image_eq {k n : ℕ} {S : Finset (Fin n)} (hS : S.card = k) :
    ((Finset.univ : Finset (Fin k → Fin n)).filter
        (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S)).card = k.factorial := by
  let fiber := (Finset.univ : Finset (Fin k → Fin n)).filter
    (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S)
  let eS : S ≃ Fin k := S.equivFin.trans (finCongr hS)
  let equivPerm : {i : Fin k → Fin n // i ∈ fiber} ≃ Equiv.Perm (Fin k) :=
    { toFun := fun ⟨i, hi⟩ ↦
        let hm := (Finset.mem_filter.mp hi).2
        let iS : Fin k → S := fun r ↦ ⟨i r, hm.2 ▸ Finset.mem_image_of_mem i (Finset.mem_univ r)⟩
        (Equiv.ofBijective iS ((Fintype.bijective_iff_injective_and_card iS).mpr
          ⟨fun _ _ hab ↦ hm.1 (congrArg Subtype.val hab), by simp [Fintype.card_coe, hS]⟩)).trans eS
      invFun := fun π ↦
        let i : Fin k → Fin n := fun r ↦ (eS.symm (π r)).val
        ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          fun _ _ hab ↦ π.injective (eS.symm.injective (Subtype.ext hab)),
          by ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, i]
             exact ⟨fun ⟨r, hr⟩ ↦ hr ▸ (eS.symm (π r)).property,
               fun hj ↦ ⟨π.symm (eS ⟨j, hj⟩), by simp⟩⟩⟩⟩
      left_inv := fun _ ↦ by ext r; simp [eS]
      right_inv := fun _ ↦ by ext r; simp [eS] }
  rw [← Fintype.card_coe fiber, Fintype.card_congr equivPerm, Fintype.card_perm, Fintype.card_fin]

private lemma sum_injective_level_eq {k n : ℕ} (g : Finset (Fin n) → ℝ) :
    (∑ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
        g (Finset.univ.image i)) =
      (k.factorial : ℝ) * ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard k, g S := by
  have hmaps : ∀ i ∈ (Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective,
      Finset.univ.image i ∈ (Finset.univ : Finset (Fin n)).powersetCard k := fun i hi ↦
    Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ (Finset.mem_filter.mp hi).2, Finset.card_fin]⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun i ↦ g (Finset.univ.image i)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hfilt :
      ((Finset.univ : Finset (Fin k → Fin n)).filter Function.Injective).filter
          (fun i ↦ Finset.univ.image i = S) =
        (Finset.univ : Finset (Fin k → Fin n)).filter
          (fun i ↦ Function.Injective i ∧ Finset.univ.image i = S) := by ext i; simp
  rw [Finset.sum_congr rfl (fun i hi ↦ by rw [(Finset.mem_filter.mp hi).2]),
    Finset.sum_const, nsmul_eq_mul, hfilt,
    card_injective_image_eq (Finset.mem_powersetCard.mp hS).2]

private lemma sum_injective_disjoint_eq {s n : ℕ} (U : Finset (Fin n)) (g : Finset (Fin n) → ℝ) :
    (∑ v ∈ (Finset.univ : Finset (Fin s → Fin n)).filter
        (fun v ↦ Function.Injective v ∧ Disjoint U (Finset.univ.image v)),
        g (Finset.univ.image v)) =
      (s.factorial : ℝ) *
        ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with Disjoint U V, g V := by
  have hmaps : ∀ v ∈ (Finset.univ : Finset (Fin s → Fin n)).filter
      (fun v ↦ Function.Injective v ∧ Disjoint U (Finset.univ.image v)),
      Finset.univ.image v ∈ ((Finset.univ : Finset (Fin n)).powersetCard s).filter
        (Disjoint U) := fun v hv ↦ by
    rcases (Finset.mem_filter.mp hv).2 with ⟨hinj, hdisj⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_fin]⟩, hdisj⟩
  rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun v ↦ g (Finset.univ.image v)), Finset.mul_sum]
  refine Finset.sum_congr rfl fun V hV ↦ ?_
  have hVs : V.card = s := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hV).1).2
  have hVdisj : Disjoint U V := (Finset.mem_filter.mp hV).2
  have hfilt :
      ((Finset.univ : Finset (Fin s → Fin n)).filter
          (fun v ↦ Function.Injective v ∧ Disjoint U (Finset.univ.image v))).filter
          (fun v ↦ Finset.univ.image v = V) =
        (Finset.univ : Finset (Fin s → Fin n)).filter
          (fun v ↦ Function.Injective v ∧ Finset.univ.image v = V) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨hi, _⟩, him⟩ ↦ ⟨hi, him⟩, fun ⟨hi, him⟩ ↦ ⟨⟨hi, him ▸ hVdisj⟩, him⟩⟩
  rw [Finset.sum_congr rfl (fun v hv ↦ by rw [(Finset.mem_filter.mp hv).2]),
    Finset.sum_const, nsmul_eq_mul, hfilt, card_injective_image_eq hVs]

private lemma injective_append_iff {k s n : ℕ} (u : Fin k → Fin n) (v : Fin s → Fin n) :
    Function.Injective (Fin.append u v) ↔
      Function.Injective u ∧ Function.Injective v ∧
        Disjoint (Finset.univ.image u) (Finset.univ.image v) := by
  constructor
  · intro hinj
    refine ⟨fun a b hab ↦ ?_, fun a b hab ↦ ?_, ?_⟩
    · have h := hinj (by simpa only [Fin.append_left] using hab :
          Fin.append u v (Fin.castAdd s a) = Fin.append u v (Fin.castAdd s b))
      exact Fin.castAdd_injective k s h
    · have h := hinj (by simpa only [Fin.append_right] using hab :
          Fin.append u v (Fin.natAdd k a) = Fin.append u v (Fin.natAdd k b))
      exact Fin.natAdd_injective s k h
    · rw [Finset.disjoint_left]
      intro y hyu hyv
      rcases Finset.mem_image.mp hyu with ⟨a, _, ha⟩
      rcases Finset.mem_image.mp hyv with ⟨b, _, hb⟩
      have h := hinj (by simpa only [Fin.append_left, Fin.append_right] using ha.trans hb.symm :
          Fin.append u v (Fin.castAdd s a) = Fin.append u v (Fin.natAdd k b))
      have hval := congrArg Fin.val h
      simp only [Fin.val_castAdd, Fin.val_natAdd] at hval
      omega
  · rintro ⟨hu, hv, hdisj⟩ a b hab
    cases a using Fin.addCases with
    | left a =>
      cases b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left] at hab
        rw [hu hab]
      | right b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact False.elim ((Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem u (Finset.mem_univ a)))
          (hab ▸ Finset.mem_image_of_mem v (Finset.mem_univ b)))
    | right a =>
      cases b using Fin.addCases with
      | left b =>
        simp only [Fin.append_left, Fin.append_right] at hab
        exact False.elim ((Finset.disjoint_left.mp hdisj
          (Finset.mem_image_of_mem u (Finset.mem_univ b)))
          (hab.symm ▸ Finset.mem_image_of_mem v (Finset.mem_univ a)))
      | right a' =>
        simp only [Fin.append_right] at hab
        rw [hv hab]

private lemma image_append_eq {k s n : ℕ} (u : Fin k → Fin n) (v : Fin s → Fin n) :
    Finset.univ.image (Fin.append u v) = Finset.univ.image u ∪ Finset.univ.image v := by
  ext y
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_union]
  constructor
  · rintro ⟨t, rfl⟩
    cases t using Fin.addCases with
    | left a => exact Or.inl ⟨a, by simp⟩
    | right b => exact Or.inr ⟨b, by simp⟩
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · exact ⟨Fin.castAdd s a, by simp⟩
    · exact ⟨Fin.natAdd k b, by simp⟩

private lemma factorial_le_pow_self (k : ℕ) : k.factorial ≤ k ^ k := by
  induction k with
  | zero => simp
  | succ k ihk =>
    rw [Nat.factorial_succ]
    calc (k + 1) * k.factorial
        ≤ (k + 1) * k ^ k := Nat.mul_le_mul_left _ ihk
      _ ≤ (k + 1) * (k + 1) ^ k :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (Nat.le_succ k) k)
      _ = (k + 1) ^ (k + 1) := by rw [pow_succ']

private lemma factorial_pow_le_pow_factorial {k m : ℕ} (hkm : k ≤ m) :
    (k.factorial : ℝ) ^ m ≤ (m.factorial : ℝ) ^ k := by
  induction hkm with
  | refl => exact le_rfl
  | @step m' hkm' ih =>
    have hfac_le : (k.factorial : ℝ) ≤ ((m' + 1 : ℕ) : ℝ) ^ k := by
      have hnat : k.factorial ≤ (m' + 1) ^ k :=
        (factorial_le_pow_self k).trans (Nat.pow_le_pow_left (Nat.le_succ_of_le hkm') k)
      exact_mod_cast hnat
    calc (k.factorial : ℝ) ^ (m' + 1)
        = (k.factorial : ℝ) ^ m' * (k.factorial : ℝ) := pow_succ _ m'
      _ ≤ (m'.factorial : ℝ) ^ k * ((m' + 1 : ℕ) : ℝ) ^ k :=
          mul_le_mul ih hfac_le (by positivity) (by positivity)
      _ = ((m' + 1).factorial : ℝ) ^ k := by
          rw [← mul_pow, Nat.factorial_succ, Nat.cast_mul, mul_comm]

private lemma factorial_bhExponent_ratio_le_one {k s : ℕ} (hk : 1 ≤ k) :
    (k.factorial : ℝ) ^ (1 / TauCeti.bhExponent k) * (s.factorial : ℝ) ^ ((1 : ℝ) / 2) ≤
      ((k + s).factorial : ℝ) ^ (1 / TauCeti.bhExponent (k + s)) := by
  set m := k + s
  have hkm : k ≤ m := Nat.le_add_right k s
  have hm : 1 ≤ m := hk.trans hkm
  have hk_pos : (0 : ℝ) < k := by positivity
  have hm_pos : (0 : ℝ) < m := by positivity
  have h1 : (k.factorial : ℝ) * (s.factorial : ℝ) ≤ (m.factorial : ℝ) := by
    have hnat : k.factorial * s.factorial ≤ m.factorial := by
      rw [← Nat.choose_mul_factorial_mul_factorial hkm, Nat.add_sub_cancel_left, mul_assoc]
      exact Nat.le_mul_of_pos_left _ (Nat.choose_pos hkm)
    exact_mod_cast hnat
  have hsqrt : (k.factorial : ℝ) ^ ((1 : ℝ) / 2) * (s.factorial : ℝ) ^ ((1 : ℝ) / 2) ≤
      (m.factorial : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [← Real.mul_rpow (by positivity) (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h1 (by positivity)
  have hpow := factorial_pow_le_pow_factorial hkm
  have hroot : (k.factorial : ℝ) ^ (1 / (2 * (k : ℝ))) ≤
      (m.factorial : ℝ) ^ (1 / (2 * (m : ℝ))) := by
    have hmul :
        (k.factorial : ℝ) ^ (1 / (2 * (k : ℝ))) =
          ((k.factorial : ℝ) ^ m) ^ (1 / (2 * (k : ℝ) * (m : ℝ))) := by
      rw [← Real.rpow_natCast (k.factorial : ℝ) m, ← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hk_pos.ne', hm_pos.ne']
    have hmul' :
        (m.factorial : ℝ) ^ (1 / (2 * (m : ℝ))) =
          ((m.factorial : ℝ) ^ k) ^ (1 / (2 * (k : ℝ) * (m : ℝ))) := by
      rw [← Real.rpow_natCast (m.factorial : ℝ) k, ← Real.rpow_mul (by positivity)]
      congr 1
      field_simp [hk_pos.ne', hm_pos.ne']
    rw [hmul, hmul']
    exact Real.rpow_le_rpow (by positivity) hpow (by positivity)
  have hexpk : 1 / TauCeti.bhExponent k = 1 / 2 + 1 / (2 * (k : ℝ)) := by
    rw [TauCeti.bhExponent_def]; field_simp [hk_pos.ne']
  have hexpm : 1 / TauCeti.bhExponent m = 1 / 2 + 1 / (2 * (m : ℝ)) := by
    rw [TauCeti.bhExponent_def]; field_simp [hm_pos.ne']
  rw [hexpk, hexpm, Real.rpow_add (by positivity : (0 : ℝ) < k.factorial),
    Real.rpow_add (by positivity : (0 : ℝ) < m.factorial)]
  calc ((k.factorial : ℝ) ^ ((1 : ℝ) / 2) * (k.factorial : ℝ) ^ (1 / (2 * (k : ℝ)))) *
        (s.factorial : ℝ) ^ ((1 : ℝ) / 2)
      = ((k.factorial : ℝ) ^ ((1 : ℝ) / 2) * (s.factorial : ℝ) ^ ((1 : ℝ) / 2)) *
          (k.factorial : ℝ) ^ (1 / (2 * (k : ℝ))) := by ring
    _ ≤ (m.factorial : ℝ) ^ ((1 : ℝ) / 2) * (m.factorial : ℝ) ^ (1 / (2 * (m : ℝ))) :=
        mul_le_mul hsqrt hroot (by positivity) (by positivity)

/-- **Mixed-norm level-$m$ reduction**: for $1 \le k \le m$, $n \in \mathbb{N}$, and any
$f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$,
$\bigl(\sum_{|S| = m} |\widehat{f}(S)|^{\mathrm{bh}(m)}\bigr)^{1 / \mathrm{bh}(m)} \le
\bigl(\sum_{|U| = k} \bigl(\sum_{|V| = m - k,\ U \cap V = \emptyset}
|\widehat{f}(U \cup V)|^2\bigr)^{\mathrm{bh}(k)/2}\bigr)^{1 / \mathrm{bh}(k)}$. -/
theorem sum_powersetCard_rpow_fourierCoeff_le_mixed {k m n : ℕ} (hk : 1 ≤ k) (hkm : k ≤ m)
    (f : Ω[Fin n] → ℝ) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        |fourierCoeff f S| ^ TauCeti.bhExponent m) ^ (1 / TauCeti.bhExponent m) ≤
      (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
          |fourierCoeff f (U ∪ V)| ^ 2) ^ (TauCeti.bhExponent k / 2)) ^
            (1 / TauCeti.bhExponent k) := by
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hkm
  simp only [Nat.add_sub_cancel_left]
  let a : (Fin (k + s) → Fin n) → ℝ := fun i ↦
    if Function.Injective i then |fourierCoeff f (Finset.univ.image i)| else 0
  have ha : ∀ i, 0 ≤ a i := fun i ↦ by dsimp [a]; split_ifs <;> positivity
  have hperm : ∀ (p : Equiv.Perm (Fin (k + s))) (i : Fin (k + s) → Fin n),
      a (i ∘ p) = a i := fun p i ↦ by
    have hinj : Function.Injective (i ∘ p) ↔ Function.Injective i :=
      ⟨fun h a b hab ↦ by simpa using congrArg p (h (by simpa using hab :
        (i ∘ p) (p.symm a) = (i ∘ p) (p.symm b))), fun h ↦ h.comp p.injective⟩
    have him : Finset.univ.image (i ∘ p) = Finset.univ.image i := by
      ext j; simp only [Finset.mem_image, Finset.mem_univ, true_and, Function.comp_apply]
      exact ⟨fun ⟨r, hr⟩ ↦ ⟨p r, hr⟩, fun ⟨r, hr⟩ ↦ ⟨p.symm r, by simpa using hr⟩⟩
    dsimp [a]
    by_cases hi : Function.Injective i
    · simp only [hinj.mpr hi, hi, ↓reduceIte, him]
    · simp only [show ¬ Function.Injective (i ∘ p) from fun h ↦ hi (hinj.mp h), hi, ↓reduceIte]
  have hblei := Real.blei_mixed_norm_iterated_le hk a ha hperm
  have hpm_pos : 0 < TauCeti.bhExponent (k + s) := TauCeti.bhExponent_pos (by omega)
  have hpk_pos : 0 < TauCeti.bhExponent k := TauCeti.bhExponent_pos hk
  have hL :
      (∑ i : Fin (k + s) → Fin n, a i ^ TauCeti.bhExponent (k + s)) ^
          (1 / TauCeti.bhExponent (k + s)) =
        ((k + s).factorial : ℝ) ^ (1 / TauCeti.bhExponent (k + s)) *
          (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + s),
            |fourierCoeff f S| ^ TauCeti.bhExponent (k + s)) ^
              (1 / TauCeti.bhExponent (k + s)) := by
    have hsplit :
        (∑ i : Fin (k + s) → Fin n, a i ^ TauCeti.bhExponent (k + s)) =
          ((k + s).factorial : ℝ) *
            ∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + s),
              |fourierCoeff f S| ^ TauCeti.bhExponent (k + s) := by
      rw [← sum_injective_level_eq (fun S ↦ |fourierCoeff f S| ^ TauCeti.bhExponent (k + s)),
        Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp [a]
      split_ifs with hi
      · rfl
      · simp [Real.zero_rpow hpm_pos.ne']
    rw [hsplit, Real.mul_rpow (by positivity)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)]
  have hR :
      (∑ u : Fin k → Fin n,
          (∑ v : Fin s → Fin n, a (Fin.append u v) ^ 2) ^ (TauCeti.bhExponent k / 2)) ^
            (1 / TauCeti.bhExponent k) =
        ((k.factorial : ℝ) ^ (1 / TauCeti.bhExponent k) * (s.factorial : ℝ) ^ ((1 : ℝ) / 2)) *
          (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with Disjoint U V,
              |fourierCoeff f (U ∪ V)| ^ 2) ^ (TauCeti.bhExponent k / 2)) ^
                (1 / TauCeti.bhExponent k) := by
    have hinner (u : Fin k → Fin n) :
        (∑ v : Fin s → Fin n, a (Fin.append u v) ^ 2) =
          if Function.Injective u then
            (s.factorial : ℝ) *
              ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with
                Disjoint (Finset.univ.image u) V,
                |fourierCoeff f (Finset.univ.image u ∪ V)| ^ 2
          else 0 := by
      by_cases hu : Function.Injective u
      · simp only [hu, ↓reduceIte]
        rw [← sum_injective_disjoint_eq (Finset.univ.image u)
            (fun V ↦ |fourierCoeff f (Finset.univ.image u ∪ V)| ^ 2), Finset.sum_filter]
        refine Finset.sum_congr rfl fun v _ ↦ ?_
        dsimp [a]
        simp only [injective_append_iff]
        by_cases hv : Function.Injective v ∧
            Disjoint (Finset.univ.image u) (Finset.univ.image v)
        · simp only [hu, hv, and_self, ↓reduceIte, image_append_eq]
        · simp only [hu, hv, true_and, ↓reduceIte]; norm_num
      · simp only [hu, ↓reduceIte]
        refine Finset.sum_eq_zero fun v _ ↦ ?_
        dsimp [a]
        simp only [injective_append_iff, hu, false_and, ↓reduceIte]
        norm_num
    have houter :
        (∑ u : Fin k → Fin n,
            (∑ v : Fin s → Fin n, a (Fin.append u v) ^ 2) ^ (TauCeti.bhExponent k / 2)) =
          (k.factorial : ℝ) * (s.factorial : ℝ) ^ (TauCeti.bhExponent k / 2) *
            ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with Disjoint U V,
                |fourierCoeff f (U ∪ V)| ^ 2) ^ (TauCeti.bhExponent k / 2) := by
      have hite (u : Fin k → Fin n) :
          (if Function.Injective u then
              (s.factorial : ℝ) *
                ∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with
                  Disjoint (Finset.univ.image u) V,
                  |fourierCoeff f (Finset.univ.image u ∪ V)| ^ 2
            else 0) ^ (TauCeti.bhExponent k / 2) =
            if Function.Injective u then
              (s.factorial : ℝ) ^ (TauCeti.bhExponent k / 2) *
                (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with
                  Disjoint (Finset.univ.image u) V,
                  |fourierCoeff f (Finset.univ.image u ∪ V)| ^ 2) ^
                  (TauCeti.bhExponent k / 2)
            else 0 := by
        split_ifs
        · exact Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        · exact Real.zero_rpow (by positivity)
      simp_rw [hinner, hite, ← Finset.sum_filter]
      rw [sum_injective_level_eq (fun U ↦ (s.factorial : ℝ) ^ (TauCeti.bhExponent k / 2) *
        (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with Disjoint U V,
          |fourierCoeff f (U ∪ V)| ^ 2) ^ (TauCeti.bhExponent k / 2)),
        ← Finset.mul_sum, mul_assoc]
    rw [houter, Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ s.factorial),
      show TauCeti.bhExponent k / 2 * (1 / TauCeti.bhExponent k) = 1 / 2 by
        field_simp [hpk_pos.ne']]
  rw [hL, hR] at hblei
  set C_L : ℝ := ((k + s).factorial : ℝ) ^ (1 / TauCeti.bhExponent (k + s))
  set C_R : ℝ := (k.factorial : ℝ) ^ (1 / TauCeti.bhExponent k) * (s.factorial : ℝ) ^ ((1 : ℝ) / 2)
  set A : ℝ := (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard (k + s),
    |fourierCoeff f S| ^ TauCeti.bhExponent (k + s)) ^ (1 / TauCeti.bhExponent (k + s))
  set B : ℝ := (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard s with Disjoint U V,
      |fourierCoeff f (U ∪ V)| ^ 2) ^ (TauCeti.bhExponent k / 2)) ^ (1 / TauCeti.bhExponent k)
  have hCL_pos : 0 < C_L := by dsimp [C_L]; positivity
  have hB_nn : 0 ≤ B := Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦
    Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _) _
  have hratio : C_R ≤ C_L := factorial_bhExponent_ratio_le_one hk
  calc A = C_L⁻¹ * (C_L * A) := by field_simp [hCL_pos.ne']
    _ ≤ C_L⁻¹ * (C_R * B) := mul_le_mul_of_nonneg_left hblei (by positivity)
    _ ≤ C_L⁻¹ * (C_L * B) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hratio hB_nn)
        (by positivity)
    _ = B := by field_simp [hCL_pos.ne']

private lemma fourierCoeff_rayShiftBranchCoeff {d k n : ℕ} (r : ℝ) (f : Ω[Fin n] → ℝ)
    (U V : Finset (Fin n)) :
    fourierCoeff (fun y ↦ rayShiftBranchCoeff d k r f y U) V =
      if V.card ≤ d - k ∧ Disjoint U V then
        fourierCoeff f (U ∪ V) * (1 - r) ^ V.card
      else 0 := by
  classical
  change fourierCoeff (fun y ↦
    ∑ W ∈ Finset.univ.filter (fun W : Finset (Fin n) ↦ W.card ≤ d - k ∧ Disjoint U W),
      (fourierCoeff f (U ∪ W) * (1 - r) ^ W.card) * walshChar W y) V = _
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hV
  · rw [Finset.sum_eq_single V (fun W _ hWV ↦ by simp [hWV])
      (fun hm ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ V, hV⟩) hm)]
    simp
  · exact Finset.sum_eq_zero fun W hW ↦ by
      simp [show W ≠ V from fun h ↦ hV (h ▸ (Finset.mem_filter.mp hW).2)]

private lemma hasFourierDegreeLE_rayShiftBranchCoeff {d k n : ℕ} (r : ℝ) (f : Ω[Fin n] → ℝ)
    (U : Finset (Fin n)) :
    HasFourierDegreeLE (d - k) (fun y ↦ rayShiftBranchCoeff d k r f y U) := fun V hV ↦ by
  rw [fourierCoeff_rayShiftBranchCoeff]
  split_ifs with h
  · exact absurd h.1 (not_le_of_gt hV)
  · rfl

private lemma fourierCoeff_rayShiftProj {d k n : ℕ} (r : ℝ) (f : Ω[Fin n] → ℝ)
    (y : Ω[Fin n]) (U : Finset (Fin n)) :
    fourierCoeff (rayShiftProj d k r f y) U =
      if U.card = k then rayShiftBranchCoeff d k r f y U else 0 := by
  classical
  change fourierCoeff (fun x ↦ ∑ W ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
    rayShiftBranchCoeff d k r f y W * walshChar W x) U = _
  rw [fourierCoeff_sum]
  simp_rw [fourierCoeff_smul, fourierCoeff_walshChar]
  split_ifs with hU
  · rw [Finset.sum_eq_single U (fun W _ hWU ↦ by simp [hWU])
      (fun hm ↦ absurd (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ U, hU⟩) hm)]
    simp
  · exact Finset.sum_eq_zero fun W hW ↦ by
      simp [show W ≠ U from fun h ↦ hU (h ▸ (Finset.mem_powersetCard.mp hW).2)]

private lemma hasFourierDegreeLE_rayShiftProj {d k n : ℕ} (r : ℝ) (f : Ω[Fin n] → ℝ)
    (y : Ω[Fin n]) :
    HasFourierDegreeLE k (rayShiftProj d k r f y) := fun U hU ↦ by
  rw [fourierCoeff_rayShiftProj]
  split_ifs with h
  · exact absurd h (hU.ne')
  · rfl

private lemma fourierLevelProj_rayShiftProj {d k n : ℕ} (r : ℝ) (f : Ω[Fin n] → ℝ)
    (y : Ω[Fin n]) :
    fourierLevelProj k (rayShiftProj d k r f y) = rayShiftProj d k r f y := by
  ext x
  rw [fourierLevelProj_def, rayShiftProj_def]
  refine Finset.sum_congr rfl fun U hU ↦ ?_
  simp only [fourierCoeff_rayShiftProj, (Finset.mem_powersetCard.mp hU).2, ↓reduceIte]

/-- **Hypercontractive mixed-norm level-$m$ bound**: for $2 \le k \le m \le d$, $n \in \mathbb{N}$,
$0 < r < 1$, and $f : (\mathrm{Fin}\,n \to \mathrm{Bool}) \to \mathbb{R}$ of Walsh–Fourier degree
at most $d$,
$\bigl(\sum_{|S| = m} |\widehat{f}(S)|^{\mathrm{bh}(m)}\bigr)^{1 / \mathrm{bh}(m)} \le
(1 - r)^{-(d - k)}\,(\mathrm{bh}(k) - 1)^{-(d - k)/2}\,(\sqrt{3})^{k - 1}\,k^k\,
r^{-k}\,\frac{d^k}{k!}\,\|f\|_\infty$. -/
theorem sum_powersetCard_rpow_fourierCoeff_le_hypercontractive {d k m n : ℕ} (hk : 2 ≤ k)
    (hkm : k ≤ m) (hmd : m ≤ d) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) {f : Ω[Fin n] → ℝ}
    (hf : HasFourierDegreeLE d f) :
    (∑ S ∈ (Finset.univ : Finset (Fin n)).powersetCard m,
        |fourierCoeff f S| ^ TauCeti.bhExponent m) ^ (1 / TauCeti.bhExponent m) ≤
      ((1 - r)⁻¹) ^ (d - k) * (TauCeti.bhExponent k - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
        ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)))) *
        ‖f‖ := by
  have hk1 : 1 ≤ k := by omega
  have hkd : k ≤ d := hkm.trans hmd
  set q : ℝ := TauCeti.bhExponent k
  have hq1 : 1 < q := by
    dsimp [q]; rw [TauCeti.bhExponent_def, one_lt_div (by positivity)]
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have hq2 : q ≤ 2 := (TauCeti.bhExponent_lt_two k).le
  have hq0 : 0 < q := zero_lt_one.trans hq1
  have h1mr : 0 < 1 - r := sub_pos.mpr hr1
  have h1mr_le : 1 - r ≤ 1 := by linarith
  have hU_bound (U : Finset (Fin n)) :
      (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
          |fourierCoeff f (U ∪ V)| ^ 2) ^ ((1 : ℝ) / 2) ≤
        ((1 - r)⁻¹) ^ (d - k) * (q - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
          cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U) := by
    let hU := fun y ↦ rayShiftBranchCoeff d k r f y U
    have hhU_deg : HasFourierDegreeLE (d - k) hU := hasFourierDegreeLE_rayShiftBranchCoeff r f U
    have hparseval :
        ((1 - r) ^ (d - k)) ^ 2 *
          (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
            |fourierCoeff f (U ∪ V)| ^ 2) ≤
          cubeLpNorm 2 hU ^ 2 := by
      rw [cubeLpNorm_two_sq, parseval, Finset.mul_sum]
      refine (Finset.sum_le_sum_of_subset_of_nonneg
        (s := ((Finset.univ : Finset (Fin n)).powersetCard (m - k)).filter (Disjoint U))
        (fun V _ ↦ Finset.mem_univ V) (fun _ _ _ ↦ sq_nonneg _)).trans' ?_
      refine Finset.sum_le_sum fun V hV ↦ ?_
      rcases Finset.mem_filter.mp hV with ⟨hVcard, hdisj⟩
      have hVmk : V.card = m - k := (Finset.mem_powersetCard.mp hVcard).2
      have hVdk : V.card ≤ d - k := by omega
      dsimp only [hU]
      simp only [fourierCoeff_rayShiftBranchCoeff, hVdk, hdisj, and_self, ↓reduceIte, mul_pow,
        sq_abs]
      rw [mul_comm (fourierCoeff f (U ∪ V) ^ 2)]
      refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
      rw [← pow_mul, ← pow_mul]
      exact pow_le_pow_of_le_one h1mr.le h1mr_le (Nat.mul_le_mul_right 2 hVdk)
    have htwo_le :
        (1 - r) ^ (d - k) *
          (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
            |fourierCoeff f (U ∪ V)| ^ 2) ^ ((1 : ℝ) / 2) ≤
          cubeLpNorm 2 hU := by
      have hlhs_sq :
          ((1 - r) ^ (d - k) *
            (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
              |fourierCoeff f (U ∪ V)| ^ 2) ^ ((1 : ℝ) / 2)) ^ 2 =
            ((1 - r) ^ (d - k)) ^ 2 *
              (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
                |fourierCoeff f (U ∪ V)| ^ 2) := by
        rw [mul_pow]
        congr 1
        rw [← Real.rpow_natCast _ 2,
          ← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _),
          show ((1 : ℝ) / 2) * ((2 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
      have hnn2 : 0 ≤ cubeLpNorm 2 hU := cubeLpNorm_nonneg 2 hU
      exact le_of_pow_le_pow_left₀ two_ne_zero hnn2 (hlhs_sq.symm ▸ hparseval)
    have hhyper := hhU_deg.cubeLpNorm_two_le hq1 hq2
    have hpow_pos : 0 < (1 - r) ^ (d - k) := pow_pos h1mr (d - k)
    calc (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
            |fourierCoeff f (U ∪ V)| ^ 2) ^ ((1 : ℝ) / 2)
        = ((1 - r)⁻¹) ^ (d - k) *
            ((1 - r) ^ (d - k) *
              (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
                |fourierCoeff f (U ∪ V)| ^ 2) ^ ((1 : ℝ) / 2)) := by
          rw [inv_pow]; field_simp [hpow_pos.ne']
      _ ≤ ((1 - r)⁻¹) ^ (d - k) * cubeLpNorm 2 hU :=
          mul_le_mul_of_nonneg_left htwo_le (by positivity)
      _ ≤ ((1 - r)⁻¹) ^ (d - k) *
            ((q - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) * cubeLpNorm q hU) :=
          mul_le_mul_of_nonneg_left hhyper (by positivity)
      _ = ((1 - r)⁻¹) ^ (d - k) * (q - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) * cubeLpNorm q hU := by
          ring
  let M : ℝ := (r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)) * ‖f‖
  have hM_nn : 0 ≤ M := by positivity
  let K : ℝ := (Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k * M
  have hK_nn : 0 ≤ K := by positivity
  have hy_bound (y : Ω[Fin n]) :
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          |rayShiftBranchCoeff d k r f y U| ^ q ≤ K ^ q := by
    have hbh := sum_powersetCard_rpow_fourierCoeff_le hk1 (rayShiftProj d k r f y)
    have hcoeff :
        ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            |rayShiftBranchCoeff d k r f y U| ^ q =
          ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            |fourierCoeff (rayShiftProj d k r f y) U| ^ q := by
      refine Finset.sum_congr rfl fun U hU ↦ ?_
      simp only [fourierCoeff_rayShiftProj, (Finset.mem_powersetCard.mp hU).2, ↓reduceIte]
    have hnorm : @norm (Ω[Fin n] → ℝ)
        (@NormedRing.toNorm _ (@Pi.normedRing _ (fun _ ↦ ℝ) instFintypeBoolCube _))
        (fourierLevelProj k (rayShiftProj d k r f y)) ≤ M := by
      rw [fourierLevelProj_rayShiftProj, norm_eq_of_fintype instFintypeBoolCube Pi.instFintype]
      refine (pi_norm_le_iff_of_nonneg hM_nn).mpr fun x ↦ ?_
      simpa only [Real.norm_eq_abs] using hf.abs_rayShiftProj_le hkd hr0 hr1.le y x
    have hbh' :
        (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            |rayShiftBranchCoeff d k r f y U| ^ q) ^ (1 / q) ≤ K := by
      rw [hcoeff]
      exact hbh.trans (mul_le_mul_of_nonneg_left hnorm (by positivity))
    calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          |rayShiftBranchCoeff d k r f y U| ^ q
        = ((∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
              |rayShiftBranchCoeff d k r f y U| ^ q) ^ (1 / q)) ^ q := by
          rw [← Real.rpow_mul (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
            one_div_mul_cancel hq0.ne', Real.rpow_one]
      _ ≤ K ^ q := Real.rpow_le_rpow (Real.rpow_nonneg
          (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _) _) hbh' hq0.le
  have hsum_q :
      ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U) ^ q ≤ K ^ q := by
    simp_rw [cubeLpNorm_rpow hq0]
    rw [← cubeExpect_sum]
    exact (cubeExpect_mono hy_bound).trans_eq (cubeExpect_const (K ^ q))
  have hsum_q_rpow :
      (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U) ^ q) ^ (1 / q) ≤ K := by
    calc (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U) ^ q) ^ (1 / q)
        ≤ (K ^ q) ^ (1 / q) := Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (cubeLpNorm_nonneg _ _) _)
            hsum_q (by positivity)
      _ = K := by rw [← Real.rpow_mul hK_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
  set C : ℝ := ((1 - r)⁻¹) ^ (d - k) * (q - 1) ^ (-(((d - k : ℕ) : ℝ) / 2))
  have hC_nn : 0 ≤ C := by positivity
  have hmixed := sum_powersetCard_rpow_fourierCoeff_le_mixed hk1 hkm f
  refine hmixed.trans ?_
  have hterm (U : Finset (Fin n)) :
      (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
          |fourierCoeff f (U ∪ V)| ^ 2) ^ (q / 2) ≤
        (C * cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U)) ^ q := by
    have hU' := hU_bound U
    rw [show q / 2 = (1 / 2 : ℝ) * q by ring, Real.rpow_mul
      (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact Real.rpow_le_rpow (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
      hU' hq0.le
  calc (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
          (∑ V ∈ (Finset.univ : Finset (Fin n)).powersetCard (m - k) with Disjoint U V,
            |fourierCoeff f (U ∪ V)| ^ 2) ^ (q / 2)) ^ (1 / q)
      ≤ (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (C * cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U)) ^ q) ^ (1 / q) := by
          refine Real.rpow_le_rpow
            (Finset.sum_nonneg fun _ _ ↦
              Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _)
            (Finset.sum_le_sum fun U _ ↦ hterm U) (by positivity)
    _ = C * (∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            cubeLpNorm q (fun y ↦ rayShiftBranchCoeff d k r f y U) ^ q) ^ (1 / q) := by
          simp_rw [Real.mul_rpow hC_nn (cubeLpNorm_nonneg _ _), ← Finset.mul_sum]
          rw [Real.mul_rpow (Real.rpow_nonneg hC_nn _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (cubeLpNorm_nonneg _ _) _),
            ← Real.rpow_mul hC_nn, mul_one_div_cancel hq0.ne', Real.rpow_one]
    _ ≤ C * K := mul_le_mul_of_nonneg_left hsum_q_rpow hC_nn
    _ = ((1 - r)⁻¹) ^ (d - k) * (q - 1) ^ (-(((d - k : ℕ) : ℝ) / 2)) *
          ((Real.sqrt 3) ^ (k - 1) * (k : ℝ) ^ k *
            ((r⁻¹) ^ k * ((d : ℝ) ^ k / (k.factorial : ℝ)))) * ‖f‖ := by
          dsimp [C, K, M]; ring

end BooleanFunction

end
