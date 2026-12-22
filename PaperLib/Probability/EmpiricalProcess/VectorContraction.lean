module

public import PaperLib.Probability.EmpiricalProcess.Symmetrization
public import Mathlib.Analysis.InnerProductSpace.PiL2

import PaperLib.Analysis.BanachLocalTheory.Kahane

/-!
# Maurer's Vector-Contraction Inequality for Rademacher Complexities

This module establishes Maurer's vector-contraction inequality for sign-cube and empirical
Rademacher complexities under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
Given a family of vector-valued evaluations $t : \iota \to \kappa \to \mathbb{R}$ and coordinatewise
maps $\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ that are $K$-Lipschitz with respect to the
Euclidean $\ell_2$ norm on $\mathbb{R}^\kappa$, the expected supremum of the Rademacher sum
$\sum_{i \in \iota} \varepsilon_i \varphi_i(t_i)$ is bounded above by $\sqrt{2} K$ times the
expected supremum of the doubly-indexed Rademacher sum
$\sum_{i \in \iota} \sum_{k \in \kappa} \sigma_{i, k} t_{i, k}$.

The proof combines coordinatewise Rademacher peeling over finite subsets of $\iota$ with the sharp
$1 / \sqrt{2}$ scalar $L^1$--$L^2$ Khintchine lower bound from
`PaperLib.Analysis.BanachLocalTheory.Kahane` and negation symmetry on the inner sign cube
$\kappa \to \mathbb{Z}^\times$. We also derive normalized sign-cube and empirical Rademacher
complexity bounds (both one-sided and centered two-sided) together with a concrete witness on
$\iota = \mathrm{Fin}\,1$, $\kappa = \mathrm{Fin}\,2$ attaining the sharp $\sqrt{2}$ factor.

## Main declarations

- `ProbabilityTheory.expect_sup'_sum_rademacher_vec_lipschitz_le_of_mem`,
  `ProbabilityTheory.expect_sup'_sum_rademacher_vec_lipschitz_le`,
  `ProbabilityTheory.expect_sup'_abs_sum_rademacher_vec_lipschitz_le`: finite-set unnormalized
  vector-contraction inequalities (one-sided subset-Lipschitz, one-sided global-Lipschitz, and
  centered two-sided).
- `ProbabilityTheory.rademacherComplexity_vec_comp_lipschitz_le_of_mem`,
  `ProbabilityTheory.rademacherComplexity_vec_comp_lipschitz_le`,
  `ProbabilityTheory.absRademacherComplexity_vec_comp_lipschitz_le`: normalized sign-cube
  Rademacher complexity vector-contraction bounds for pointwise bounded sets in
  $\iota \to \kappa \to \mathbb{R}$.
- `ProbabilityTheory.empiricalRademacherComplexity_vec_comp_lipschitz_le_of_mem`,
  `ProbabilityTheory.empiricalRademacherComplexity_vec_comp_lipschitz_le`,
  `ProbabilityTheory.absEmpiricalRademacherComplexity_vec_comp_lipschitz_le`: empirical Rademacher
  complexity vector-contraction bounds for vector-valued hypothesis classes
  $\mathcal{F} \subseteq (\alpha \to \kappa \to \mathbb{R})$.
- `ProbabilityTheory.exists_vector_contraction_sharpness_witness`,
  `ProbabilityTheory.not_forall_vector_contraction_lt_sqrt_two`: nontrivial witness on
  $\mathrm{Fin}\,1 \to \mathrm{Fin}\,2 \to \mathbb{R}$ attaining exact equality in Maurer's bound
  with positive complexities, proving sharpness of the $\sqrt{2}$ constant.

## References

* Vicky Kouni, Yannis Panagakis, *Generalization analysis of an unfolding network for
  analysis-based Compressed Sensing*, arXiv:2303.05582 (2023) (source licensed under CC BY 4.0).
-/

public section

noncomputable section

open MeasureTheory Real Set
open scoped BigOperators ProbabilityTheory

namespace ProbabilityTheory

local notation "z[" u "]" => ((u : ℤ) : ℝ)

/-! ### Finite Sign-Cube Splicing and Single-Coordinate Peeling Helpers -/

section FiniteHelpers

private lemma univ_pi_units_congr {α : Type*} [Fintype α] (d₁ d₂ : DecidableEq α) :
    @Finset.univ (α → ℤˣ) (@Pi.instFintype α (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (α → ℤˣ) (@Pi.instFintype α (fun _ ↦ ℤˣ) d₂ _ _) := by
  ext
  simp

private lemma abs_unit_mul (u : ℤˣ) (r : ℝ) : |z[u] * r| = |r| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma expect_sign_zero {α : Type*} [Fintype α] [DecidableEq α] (v : α → ℝ) :
    (𝔼 ε : α → ℤˣ, ∑ i, z[ε i] * v i) = 0 := by
  have h : (𝔼 ε : α → ℤˣ, ∑ i, z[ε i] * v i) = -𝔼 ε : α → ℤˣ, ∑ i, z[ε i] * v i := by
    rw [← Finset.expect_neg_distrib]
    exact Fintype.expect_equiv (Equiv.neg (α → ℤˣ)) _ _ fun _ ↦ by simp [Finset.sum_neg_distrib]
  linarith

private lemma norm_toLp_two_le_sqrt_two_mul_expect_abs {κ : Type*} [Fintype κ] [DecidableEq κ]
    (w : κ → ℝ) :
    ‖WithLp.toLp 2 w‖ ≤ √2 * 𝔼 τ : κ → ℤˣ, |∑ k : κ, z[τ k] * w k| := by
  have hkh :=
    PaperLib.BanachLocalTheory.one_div_sqrt_two_mul_norm_toLp_two_le_rademacherMoment_one w
  have hm : TauCeti.rademacherMomentKhintchine 1 w = 𝔼 τ : κ → ℤˣ, |∑ k : κ, z[τ k] * w k| := by
    rw [TauCeti.rademacherMoment_def_khintchine, inv_one, Real.rpow_one]
    refine Finset.expect_congr rfl fun τ _ ↦ ?_
    rw [Real.rpow_one, Real.norm_eq_abs]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Units.smul_def, zsmul_eq_mul]
  rw [hm] at hkh
  have hs2 : (0 : ℝ) < √2 := Real.sqrt_pos.mpr zero_lt_two
  exact (div_le_iff₀' hs2).mp (by simpa [div_eq_inv_mul] using hkh)

private lemma expect_update_units {ι : Type*} [Fintype ι] [DecidableEq ι] (i₀ : ι)
    (F : (ι → ℤˣ) → ℝ) :
    (𝔼 ε : ι → ℤˣ, F ε) =
      (2 : ℝ)⁻¹ * 𝔼 ε : ι → ℤˣ, (F (Function.update ε i₀ 1) + F (Function.update ε i₀ (-1))) := by
  let flip : (ι → ℤˣ) ≃ (ι → ℤˣ) :=
    { toFun := fun ε ↦ Function.update ε i₀ (-ε i₀)
      invFun := fun ε ↦ Function.update ε i₀ (-ε i₀)
      left_inv := fun ε ↦ by simp
      right_inv := fun ε ↦ by simp }
  have hflip : (𝔼 ε : ι → ℤˣ, F (flip ε)) = 𝔼 ε : ι → ℤˣ, F ε :=
    Fintype.expect_equiv flip _ _ fun _ ↦ rfl
  have hpair : ∀ ε : ι → ℤˣ,
      F ε + F (flip ε) = F (Function.update ε i₀ 1) + F (Function.update ε i₀ (-1)) := fun ε ↦ by
    rcases Int.units_eq_one_or (ε i₀) with h | h
    · have h1 : Function.update ε i₀ 1 = ε := by rw [← h, Function.update_eq_self]
      simp [flip, h, h1]
    · have h2 : Function.update ε i₀ (-1) = ε := by rw [← h, Function.update_eq_self]
      simp [flip, h, h2, add_comm]
  have hsum : (𝔼 ε : ι → ℤˣ, (F (Function.update ε i₀ 1) + F (Function.update ε i₀ (-1)))) =
      2 * 𝔼 ε : ι → ℤˣ, F ε := by
    simp_rw [← hpair, Finset.expect_add_distrib, hflip, two_mul]
  rw [hsum, inv_mul_cancel_left₀ two_ne_zero]

private def patchSlice {ι κ : Type*} [DecidableEq ι] (i₀ : ι) (σ : ι × κ → ℤˣ) (τ : κ → ℤˣ) :
    ι × κ → ℤˣ :=
  fun p ↦ if p.1 = i₀ then τ p.2 else σ p

private lemma expect_patchSlice {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (i₀ : ι) (H : (ι × κ → ℤˣ) → ℝ) :
    (𝔼 τ : κ → ℤˣ, 𝔼 σ : ι × κ → ℤˣ, H (patchSlice i₀ σ τ)) = 𝔼 σ : ι × κ → ℤˣ, H σ := by
  have hinv : Function.Involutive
      (fun q : (ι × κ → ℤˣ) × (κ → ℤˣ) ↦ (patchSlice i₀ q.1 q.2, fun k ↦ q.1 (i₀, k))) := by
    rintro ⟨σ, τ⟩
    refine Prod.ext (funext fun ⟨i, k⟩ ↦ ?_) (funext fun k' ↦ ?_)
    · by_cases hi : i = i₀ <;> simp [patchSlice, hi]
    · simp [patchSlice]
  let rot := hinv.toPerm
  have hprod1 : (𝔼 τ : κ → ℤˣ, 𝔼 σ : ι × κ → ℤˣ, H (patchSlice i₀ σ τ)) =
      𝔼 q : (ι × κ → ℤˣ) × (κ → ℤˣ), H (patchSlice i₀ q.1 q.2) := by
    rw [Finset.expect_comm, ← Finset.univ_product_univ,
      Finset.expect_product (Finset.univ : Finset (ι × κ → ℤˣ))
        (Finset.univ : Finset (κ → ℤˣ)) (fun q ↦ H (patchSlice i₀ q.1 q.2))]
  have hrot : (𝔼 q : (ι × κ → ℤˣ) × (κ → ℤˣ), H (patchSlice i₀ q.1 q.2)) =
      𝔼 q : (ι × κ → ℤˣ) × (κ → ℤˣ), H q.1 :=
    Fintype.expect_equiv rot (fun q ↦ H (patchSlice i₀ q.1 q.2)) (fun q ↦ H q.1) fun _ ↦ rfl
  rw [hprod1, hrot, ← Finset.univ_product_univ, Finset.expect_product]
  exact Finset.expect_congr rfl fun σ _ ↦ Finset.expect_const Finset.univ_nonempty (H σ)

private lemma coord_vec_sup'_le {α₀ κ : Type*} [Fintype κ] [DecidableEq κ] {S : Finset α₀}
    (hS : S.Nonempty) (c : α₀ → ℝ) (g : α₀ → κ → ℝ) (f : (κ → ℝ) → ℝ) {M : ℝ}
    (hf : ∀ a ∈ S, ∀ b ∈ S,
      |f (g a) - f (g b)| ≤ M * 𝔼 τ : κ → ℤˣ, |∑ k : κ, z[τ k] * (g a k - g b k)|) :
    (2 : ℝ)⁻¹ * (S.sup' hS (fun a ↦ c a + f (g a)) + S.sup' hS (fun b ↦ c b - f (g b))) ≤
      𝔼 τ : κ → ℤˣ, S.sup' hS fun a ↦ c a + M * ∑ k : κ, z[τ k] * g a k := by
  obtain ⟨a, ha, h1⟩ := S.exists_mem_eq_sup' hS fun a ↦ c a + f (g a)
  obtain ⟨b, hb, h2⟩ := S.exists_mem_eq_sup' hS fun b ↦ c b - f (g b)
  rw [h1, h2]
  let X (τ : κ → ℤˣ) (x : α₀) : ℝ := ∑ k : κ, z[τ k] * g x k
  let U (τ : κ → ℤˣ) : ℝ := S.sup' hS fun x ↦ c x + M * X τ x
  have hX_sub (τ : κ → ℤˣ) : ∑ k : κ, z[τ k] * (g a k - g b k) = X τ a - X τ b := by
    simp only [X, mul_sub, Finset.sum_sub_distrib]
  have hX_neg (τ : κ → ℤˣ) (x : α₀) : X (-τ) x = -X τ x := by
    simp only [X, Pi.neg_apply, Units.val_neg, Int.cast_neg, neg_mul, Finset.sum_neg_distrib]
  have hdiff : f (g a) - f (g b) ≤ 𝔼 τ : κ → ℤˣ, M * |X τ a - X τ b| := by
    rw [← Finset.mul_expect]
    exact (le_abs_self _).trans ((hf a ha b hb).trans_eq (by simp_rw [hX_sub]))
  have hpt (τ : κ → ℤˣ) : c a + c b + M * |X τ a - X τ b| ≤ U τ + U (-τ) := by
    rcases le_total (X τ b) (X τ a) with hba | hab
    · rw [abs_of_nonneg (sub_nonneg.mpr hba)]
      have hu1 : c a + M * X τ a ≤ U τ := Finset.le_sup' (fun x ↦ c x + M * X τ x) ha
      have hu2 : c b + M * X (-τ) b ≤ U (-τ) := Finset.le_sup' (fun x ↦ c x + M * X (-τ) x) hb
      rw [hX_neg] at hu2
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr hab)]
      have hu1 : c b + M * X τ b ≤ U τ := Finset.le_sup' (fun x ↦ c x + M * X τ x) hb
      have hu2 : c a + M * X (-τ) a ≤ U (-τ) := Finset.le_sup' (fun x ↦ c x + M * X (-τ) x) ha
      rw [hX_neg] at hu2
      linarith
  have hneg_exp : (𝔼 τ : κ → ℤˣ, U (-τ)) = 𝔼 τ : κ → ℤˣ, U τ :=
    Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
  have hexp_le : c a + c b + (𝔼 τ : κ → ℤˣ, M * |X τ a - X τ b|) ≤ 2 * 𝔼 τ : κ → ℤˣ, U τ := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty
      (c a + c b), ← Finset.expect_add_distrib]
    have hle := Finset.expect_le_expect fun τ (_ : τ ∈ Finset.univ) ↦ hpt τ
    rw [Finset.univ.expect_add_distrib U (fun τ ↦ U (-τ)), hneg_exp, ← two_mul] at hle
    exact hle
  linarith

private lemma finset_vec_offset_sup'_le {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] {T : Finset (ι → κ → ℝ)} (hT : T.Nonempty) (s : Finset ι)
    (c : (ι → κ → ℝ) → ℝ) (φ : ι → (κ → ℝ) → ℝ) {M : ℝ}
    (hφ : ∀ i ∈ s, ∀ t ∈ T, ∀ t' ∈ T,
      |φ i (t i) - φ i (t' i)| ≤ M * 𝔼 τ : κ → ℤˣ, |∑ k : κ, z[τ k] * (t i k - t' i k)|) :
    (𝔼 ε : ι → ℤˣ, T.sup' hT fun t ↦ c t + ∑ i ∈ s, z[ε i] * φ i (t i)) ≤
      𝔼 σ : ι × κ → ℤˣ, T.sup' hT fun t ↦ c t + M * ∑ i ∈ s, ∑ k : κ, z[σ (i, k)] * t i k := by
  induction s using Finset.induction_on generalizing c with
  | empty =>
    simp only [Finset.sum_empty, mul_zero, add_zero, Finset.expect_const Finset.univ_nonempty,
      le_rfl]
  | @insert i₀ s hi₀ ih =>
    rw [expect_update_units i₀]
    have hsplit1 (ε : ι → ℤˣ) (t : ι → κ → ℝ) :
        c t + ∑ i ∈ insert i₀ s, z[Function.update ε i₀ 1 i] * φ i (t i) =
          (c t + ∑ i ∈ s, z[ε i] * φ i (t i)) + φ i₀ (t i₀) := by
      rw [Finset.sum_insert hi₀, Function.update_self]
      have hrest : ∑ i ∈ s, z[Function.update ε i₀ 1 i] * φ i (t i) =
          ∑ i ∈ s, z[ε i] * φ i (t i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀)]
      rw [hrest, Units.val_one, Int.cast_one, one_mul]
      ring
    have hsplit_neg (ε : ι → ℤˣ) (t : ι → κ → ℝ) :
        c t + ∑ i ∈ insert i₀ s, z[Function.update ε i₀ (-1) i] * φ i (t i) =
          (c t + ∑ i ∈ s, z[ε i] * φ i (t i)) - φ i₀ (t i₀) := by
      rw [Finset.sum_insert hi₀, Function.update_self]
      have hrest : ∑ i ∈ s, z[Function.update ε i₀ (-1) i] * φ i (t i) =
          ∑ i ∈ s, z[ε i] * φ i (t i) :=
        Finset.sum_congr rfl fun i hi ↦ by
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hi hi₀)]
      rw [hrest, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one, neg_one_mul]
      ring
    have hstep1 :
        (2 : ℝ)⁻¹ * (𝔼 ε : ι → ℤˣ,
          ((T.sup' hT fun t ↦ c t + ∑ i ∈ insert i₀ s, z[Function.update ε i₀ 1 i] * φ i (t i)) +
           (T.sup' hT fun t ↦ c t + ∑ i ∈ insert i₀ s,
             z[Function.update ε i₀ (-1) i] * φ i (t i)))) ≤
          𝔼 ε : ι → ℤˣ, 𝔼 τ : κ → ℤˣ,
            T.sup' hT fun t ↦
              (c t + M * ∑ k : κ, z[τ k] * t i₀ k) + ∑ i ∈ s, z[ε i] * φ i (t i) := by
      rw [Finset.mul_expect]
      refine Finset.expect_le_expect fun ε _ ↦ ?_
      simp_rw [hsplit1 ε, hsplit_neg ε]
      exact (coord_vec_sup'_le hT (fun t ↦ c t + ∑ i ∈ s, z[ε i] * φ i (t i)) (fun t ↦ t i₀)
        (φ i₀) (hφ i₀ (Finset.mem_insert_self i₀ s))).trans_eq
        (Finset.expect_congr rfl fun τ _ ↦ Finset.sup'_congr hT rfl fun t _ ↦ by ring)
    have hstep2 :
        (𝔼 ε : ι → ℤˣ, 𝔼 τ : κ → ℤˣ,
          T.sup' hT fun t ↦
            (c t + M * ∑ k : κ, z[τ k] * t i₀ k) + ∑ i ∈ s, z[ε i] * φ i (t i)) ≤
          𝔼 τ : κ → ℤˣ, 𝔼 σ : ι × κ → ℤˣ,
            T.sup' hT fun t ↦
              (c t + M * ∑ k : κ, z[τ k] * t i₀ k) +
                M * ∑ i ∈ s, ∑ k : κ, z[σ (i, k)] * t i k := by
      rw [Finset.expect_comm]
      exact Finset.expect_le_expect fun τ _ ↦
        ih (fun t ↦ c t + M * ∑ k : κ, z[τ k] * t i₀ k) fun i hi ↦
          hφ i (Finset.mem_insert_of_mem hi)
    have hstep3 :
        (𝔼 τ : κ → ℤˣ, 𝔼 σ : ι × κ → ℤˣ,
          T.sup' hT fun t ↦
            (c t + M * ∑ k : κ, z[τ k] * t i₀ k) +
              M * ∑ i ∈ s, ∑ k : κ, z[σ (i, k)] * t i k) =
          𝔼 σ : ι × κ → ℤˣ,
            T.sup' hT fun t ↦ c t + M * ∑ i ∈ insert i₀ s, ∑ k : κ, z[σ (i, k)] * t i k := by
      rw [← expect_patchSlice i₀ (fun σ ↦
        T.sup' hT fun t ↦ c t + M * ∑ i ∈ insert i₀ s, ∑ k : κ, z[σ (i, k)] * t i k)]
      refine Finset.expect_congr rfl fun τ _ ↦ Finset.expect_congr rfl fun σ _ ↦
        Finset.sup'_congr hT rfl fun t _ ↦ ?_
      rw [Finset.sum_insert hi₀]
      have hhead : ∑ k : κ, z[patchSlice i₀ σ τ (i₀, k)] * t i₀ k =
          ∑ k : κ, z[τ k] * t i₀ k := by simp [patchSlice]
      have htail : ∑ i ∈ s, ∑ k : κ, z[patchSlice i₀ σ τ (i, k)] * t i k =
          ∑ i ∈ s, ∑ k : κ, z[σ (i, k)] * t i k :=
        Finset.sum_congr rfl fun i hi ↦ Finset.sum_congr rfl fun k _ ↦ by
          simp [patchSlice, ne_of_mem_of_not_mem hi hi₀]
      rw [hhead, htail]
      ring
    exact hstep1.trans (hstep2.trans_eq hstep3)

end FiniteHelpers

/-! ### Finite-Set Unnormalized Vector-Contraction Inequalities -/

section FiniteVectorContraction

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]

/-- **Maurer's vector-contraction inequality** (subset-Lipschitz finite-set form). If each
coordinate map $\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ is $K$-Lipschitz with respect to the
Euclidean $\ell_2$ norm on pairs drawn from a nonempty finite set $T \subseteq (\iota \to \kappa \to
\mathbb{R})$, then the expected supremum of $\sum_i \varepsilon_i \varphi_i(t_i)$ is at most
$\sqrt{2} K$ times the expected supremum of $\sum_{i, k} \sigma_{i, k} t_{i, k}$. -/
theorem expect_sup'_sum_rademacher_vec_lipschitz_le_of_mem {T : Finset (ι → κ → ℝ)}
    (hT : T.Nonempty) {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i, ∀ t ∈ T, ∀ t' ∈ T,
      |φ i (t i) - φ i (t' i)| ≤ K * ‖WithLp.toLp 2 (t i - t' i)‖) :
    (𝔼 ε : ι → ℤˣ, T.sup' hT fun t ↦ ∑ i : ι, ((ε i : ℤ) : ℝ) * φ i (t i)) ≤
      √2 * K * 𝔼 σ : ι × κ → ℤˣ,
        T.sup' hT fun t ↦ ∑ i : ι, ∑ k : κ, ((σ (i, k) : ℤ) : ℝ) * t i k := by
  have hM : 0 ≤ √2 * K := by positivity
  have hstep := finset_vec_offset_sup'_le hT Finset.univ (fun _ ↦ 0) φ (M := √2 * K)
    fun i _ t ht t' ht' ↦ by
      refine (hφ i t ht t' ht').trans ?_
      have hkh := mul_le_mul_of_nonneg_left (norm_toLp_two_le_sqrt_two_mul_expect_abs (t i - t' i))
        hK
      simpa only [Pi.sub_apply, mul_left_comm K √2, mul_assoc] using hkh
  simp only [zero_add] at hstep
  refine hstep.trans_eq ?_
  rw [Finset.mul_expect]
  exact Finset.expect_congr rfl fun σ _ ↦ (Finset.mul₀_sup' hM _ T hT).symm

/-- **Maurer's vector-contraction inequality** (one-sided finite-set form). For a nonempty finite
set $T \subseteq (\iota \to \kappa \to \mathbb{R})$ and coordinate maps
$\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ that are $K$-Lipschitz with respect to the Euclidean
$\ell_2$ norm (`WithLp.toLp 2`), the Rademacher supremum expectation contracts with factor
$\sqrt{2} K$. -/
theorem expect_sup'_sum_rademacher_vec_lipschitz_le {T : Finset (ι → κ → ℝ)} (hT : T.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ K * ‖WithLp.toLp 2 (u - v)‖) :
    (𝔼 ε : ι → ℤˣ, T.sup' hT fun t ↦ ∑ i : ι, ((ε i : ℤ) : ℝ) * φ i (t i)) ≤
      √2 * K * 𝔼 σ : ι × κ → ℤˣ,
        T.sup' hT fun t ↦ ∑ i : ι, ∑ k : κ, ((σ (i, k) : ℤ) : ℝ) * t i k :=
  expect_sup'_sum_rademacher_vec_lipschitz_le_of_mem hT hK φ fun i t _ t' _ ↦ hφ i (t i) (t' i)

/-- **Maurer's vector-contraction inequality** (centered two-sided finite-set form). When each
$K$-Lipschitz map $\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ vanishes at the origin, the
two-sided Rademacher supremum expectation contracts with factor $2 \sqrt{2} K$. -/
theorem expect_sup'_abs_sum_rademacher_vec_lipschitz_le {T : Finset (ι → κ → ℝ)} (hT : T.Nonempty)
    {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ K * ‖WithLp.toLp 2 (u - v)‖) (hφ0 : ∀ i, φ i 0 = 0) :
    (𝔼 ε : ι → ℤˣ, T.sup' hT fun t ↦ |∑ i : ι, ((ε i : ℤ) : ℝ) * φ i (t i)|) ≤
      2 * √2 * K * 𝔼 σ : ι × κ → ℤˣ,
        T.sup' hT fun t ↦ |∑ i : ι, ∑ k : κ, ((σ (i, k) : ℤ) : ℝ) * t i k| := by
  classical
  let T₀ : Finset (ι → κ → ℝ) := insert 0 T
  have hT₀ : T₀.Nonempty := Finset.insert_nonempty 0 T
  let U (ε : ι → ℤˣ) : ℝ := T₀.sup' hT₀ fun t ↦ ∑ i : ι, z[ε i] * φ i (t i)
  have hU_nn (ε : ι → ℤˣ) : 0 ≤ U ε :=
    (show ∑ i : ι, z[ε i] * φ i ((0 : ι → κ → ℝ) i) = 0 by simp [hφ0]).symm.trans_le
      (Finset.le_sup' (fun t : ι → κ → ℝ ↦ ∑ i : ι, z[ε i] * φ i (t i))
        (Finset.mem_insert_self 0 T))
  have hlhs : (𝔼 ε : ι → ℤˣ, T.sup' hT fun t ↦ |∑ i : ι, z[ε i] * φ i (t i)|) ≤
      2 * 𝔼 ε : ι → ℤˣ, U ε := by
    have hpt (ε : ι → ℤˣ) :
        (T.sup' hT fun t ↦ |∑ i : ι, z[ε i] * φ i (t i)|) ≤ U ε + U (-ε) :=
      (Finset.sup'_le_iff hT _).mpr fun t ht ↦ abs_le'.mpr
        ⟨le_add_of_le_of_nonneg
          (Finset.le_sup' (fun w : ι → κ → ℝ ↦ ∑ i : ι, z[ε i] * φ i (w i))
            (Finset.mem_insert_of_mem ht)) (hU_nn (-ε)),
         (show -(∑ i : ι, z[ε i] * φ i (t i)) = ∑ i : ι, z[(-ε) i] * φ i (t i) by
           simp [Finset.sum_neg_distrib]).trans_le
           (le_add_of_nonneg_of_le (hU_nn ε)
             (Finset.le_sup' (fun w : ι → κ → ℝ ↦ ∑ i : ι, z[(-ε) i] * φ i (w i))
               (Finset.mem_insert_of_mem ht)))⟩
    have hneg : (𝔼 ε : ι → ℤˣ, U (-ε)) = 𝔼 ε : ι → ℤˣ, U ε :=
      Fintype.expect_equiv (Equiv.neg (ι → ℤˣ)) _ _ fun _ ↦ rfl
    have hexp := Finset.expect_le_expect fun ε (_ : ε ∈ Finset.univ) ↦ hpt ε
    rw [Finset.expect_add_distrib, hneg, ← two_mul] at hexp
    exact hexp
  have hrhs :
      (𝔼 σ : ι × κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k) ≤
        𝔼 σ : ι × κ → ℤˣ, T.sup' hT fun t ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k| :=
    Finset.expect_le_expect fun σ _ ↦ (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ by
      rcases Finset.mem_insert.mp ht with rfl | htT
      · obtain ⟨t₁, ht₁⟩ := hT
        rw [show (∑ i : ι, ∑ k : κ, z[σ (i, k)] * (0 : ι → κ → ℝ) i k) = 0 by simp]
        exact (abs_nonneg (∑ i : ι, ∑ k : κ, z[σ (i, k)] * t₁ i k)).trans
          (Finset.le_sup' (fun w : ι → κ → ℝ ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * w i k|) ht₁)
      · exact (le_abs_self _).trans
          (Finset.le_sup' (fun w : ι → κ → ℝ ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * w i k|) htT)
  have hmid := mul_le_mul_of_nonneg_left
    (expect_sup'_sum_rademacher_vec_lipschitz_le hT₀ hK φ hφ) zero_le_two
  have hrhs' := mul_le_mul_of_nonneg_left hrhs (by positivity : 0 ≤ 2 * √2 * K)
  linarith

end FiniteVectorContraction

/-! ### Normalized Sign-Cube and Empirical Rademacher Complexity Bounds -/

section NormalizedVectorContraction

private lemma rad_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (A : Set (Λ → ℝ)) :
    rademacherComplexity A =
      𝔼 ε : Λ → ℤˣ,
        sSup ((fun v : Λ → ℝ ↦ (Fintype.card Λ : ℝ)⁻¹ * ∑ i : Λ, z[ε i] * v i) '' A) := by
  rw [rademacherComplexity_def, univ_pi_units_congr (Classical.decEq Λ) ‹DecidableEq Λ›]

private lemma absRad_eq {Λ : Type*} [Fintype Λ] [DecidableEq Λ] (A : Set (Λ → ℝ)) :
    absRademacherComplexity A =
      𝔼 ε : Λ → ℤˣ,
        sSup ((fun v : Λ → ℝ ↦ |(Fintype.card Λ : ℝ)⁻¹ * ∑ i : Λ, z[ε i] * v i|) '' A) := by
  rw [absRademacherComplexity_def, univ_pi_units_congr (Classical.decEq Λ) ‹DecidableEq Λ›]

private lemma bddAbove_uncurry_radPair {ι κ : Type*} [Fintype ι] [Fintype κ]
    {T : Set (ι → κ → ℝ)} (hbdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) (g : ℝ → ℝ)
    (hg : ∀ r : ℝ, g r ≤ |r|) (σ : ι × κ → ℤˣ) :
    BddAbove ((fun w : ι × κ → ℝ ↦
      g ((Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * w p)) ''
        (Function.uncurry '' T)) := by
  obtain ⟨C, hC⟩ := hbdd
  refine ⟨max C 0, ?_⟩
  rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
  have hC0 : 0 ≤ max C 0 := le_max_right C 0
  refine (hg _).trans ?_
  rcases isEmpty_or_nonempty (ι × κ) with hem | hne
  · simp [Fintype.card_eq_zero, hC0]
  · have hp : (0 : ℝ) < Fintype.card (ι × κ) := Nat.cast_pos.mpr Fintype.card_pos
    rw [abs_mul, abs_of_pos (inv_pos.mpr hp)]
    have hsum : |∑ p : ι × κ, z[σ p] * Function.uncurry t p| ≤
        (Fintype.card (ι × κ) : ℝ) * max C 0 := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      refine (Finset.sum_le_sum (g := fun _ : ι × κ ↦ max C 0) fun p _ ↦ ?_).trans_eq ?_
      · rw [abs_unit_mul]
        exact (hC t ht p.1 p.2).trans (le_max_left C 0)
      · simp
    exact (mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hp.le)).trans_eq (by field_simp [hp.ne'])

variable {α ι κ : Type*} [Fintype ι] [Fintype κ]

/-- **Maurer's vector-contraction inequality** for normalized `rademacherComplexity`
(subset-Lipschitz form). Note that `rademacherComplexity` normalizes by `|ι|⁻¹` on the left-hand
side and by `|ι × κ|⁻¹ = (|ι| |κ|)⁻¹` on the uncurried right-hand side, producing the explicit
dimension factor `(Fintype.card κ : ℝ)`. -/
theorem rademacherComplexity_vec_comp_lipschitz_le_of_mem {T : Set (ι → κ → ℝ)}
    (hbdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i, ∀ t ∈ T, ∀ t' ∈ T,
      |φ i (t i) - φ i (t' i)| ≤ K * ‖WithLp.toLp 2 (t i - t' i)‖) :
    rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ≤
      √2 * K * (Fintype.card κ : ℝ) * rademacherComplexity (Function.uncurry '' T) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · obtain ⟨t₀, ht₀⟩ := hT
    have hsub : ((fun t : ι → κ → ℝ ↦ fun i ↦ φ i (t i)) '' T) = {fun i ↦ φ i (t₀ i)} := by
      ext v
      simp only [mem_image, mem_singleton_iff]
      refine ⟨?_, fun hv ↦ ⟨t₀, ht₀, hv.symm⟩⟩
      rintro ⟨t, _, rfl⟩
      ext i
      congr 1
      ext k
      exact isEmptyElim k
    simp [hsub, Fintype.card_eq_zero]
  classical
  let Φ (t : ι → κ → ℝ) (i : ι) : ℝ := φ i (t i)
  have hcι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hcικ_pos : (0 : ℝ) < Fintype.card (ι × κ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [rad_eq, rad_eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : ι → ℤˣ, ∃ t ∈ T,
      sSup ((fun v : ι → ℝ ↦ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i) '' (Φ '' T)) - η <
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * φ i (t i) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hT.image Φ).image _) (sub_lt_self _ hη)
    exact ⟨t, ht, hlt⟩
  choose t_fn ht_mem ht_lt using hex
  let T₀ : Finset (ι → κ → ℝ) := Finset.univ.image t_fn
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t_fn
  have hlhs :
      (𝔼 ε : ι → ℤˣ, sSup ((fun v : ι → ℝ ↦
        (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i) '' (Φ '' T))) - η ≤
        (Fintype.card ι : ℝ)⁻¹ *
          𝔼 ε : ι → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : ι, z[ε i] * φ i (t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (ι → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε hε ↦ (ht_lt ε).le.trans ?_
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : ι → κ → ℝ ↦ ∑ i : ι, z[ε i] * φ i (t i))
        (Finset.mem_image_of_mem t_fn hε)) (inv_nonneg.mpr hcι_pos.le)
  have hcontr := expect_sup'_sum_rademacher_vec_lipschitz_le_of_mem hT₀ hK φ
    fun i t ht t' ht' ↦ by
      obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨δ', _, rfl⟩ := Finset.mem_image.mp ht'
      exact hφ i (t_fn δ) (ht_mem δ) (t_fn δ') (ht_mem δ')
  have hrhs :
      (Fintype.card (ι × κ) : ℝ)⁻¹ *
        (𝔼 σ : ι × κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k) ≤
        𝔼 σ : ι × κ → ℤˣ, sSup ((fun w : ι × κ → ℝ ↦
          (Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * w p) ''
            (Function.uncurry '' T)) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ ↦ ?_
    rw [Finset.mul₀_sup' (inv_nonneg.mpr hcικ_pos.le) _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    have hsum_eq : ∑ i : ι, ∑ k : κ, z[σ (i, k)] * t_fn δ i k =
        ∑ p : ι × κ, z[σ p] * Function.uncurry (t_fn δ) p :=
      (Fintype.sum_prod_type fun p : ι × κ ↦ z[σ p] * Function.uncurry (t_fn δ) p).symm
    rw [hsum_eq]
    exact le_csSup (bddAbove_uncurry_radPair hbdd id le_abs_self σ)
      (mem_image_of_mem _ (mem_image_of_mem _ (ht_mem δ)))
  have hcard : (Fintype.card ι : ℝ)⁻¹ =
      (Fintype.card κ : ℝ) * (Fintype.card (ι × κ) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp [hcι_pos.ne', hcκ_pos.ne']
  refine sub_le_iff_le_add.mp ?_
  calc
    (𝔼 ε : ι → ℤˣ, sSup ((fun v : ι → ℝ ↦
      (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i) '' (Φ '' T))) - η
      ≤ (Fintype.card ι : ℝ)⁻¹ *
          𝔼 ε : ι → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : ι, z[ε i] * φ i (t i) := hlhs
    _ ≤ (Fintype.card ι : ℝ)⁻¹ *
          (√2 * K * 𝔼 σ : ι × κ → ℤˣ,
            T₀.sup' hT₀ fun t ↦ ∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k) :=
        mul_le_mul_of_nonneg_left hcontr (inv_nonneg.mpr hcι_pos.le)
    _ = √2 * K * (Fintype.card κ : ℝ) *
          ((Fintype.card (ι × κ) : ℝ)⁻¹ *
            𝔼 σ : ι × κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k) := by
        rw [hcard]; ring
    _ ≤ √2 * K * (Fintype.card κ : ℝ) *
          𝔼 σ : ι × κ → ℤˣ, sSup ((fun w : ι × κ → ℝ ↦
            (Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * w p) ''
              (Function.uncurry '' T)) :=
        mul_le_mul_of_nonneg_left hrhs (by positivity)

/-- **Maurer's vector-contraction inequality** for normalized `rademacherComplexity`. For any
pointwise bounded set $T \subseteq (\iota \to \kappa \to \mathbb{R})$ and $K$-Lipschitz maps
$\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ (`WithLp.toLp 2`), the normalized sign-cube
Rademacher complexity satisfies
$\mathfrak{R}(\Phi(T)) \le \sqrt{2} K |\kappa| \mathfrak{R}(\mathrm{uncurry}(T))$. -/
theorem rademacherComplexity_vec_comp_lipschitz_le {T : Set (ι → κ → ℝ)}
    (hbdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ K * ‖WithLp.toLp 2 (u - v)‖) :
    rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ≤
      √2 * K * (Fintype.card κ : ℝ) * rademacherComplexity (Function.uncurry '' T) :=
  rademacherComplexity_vec_comp_lipschitz_le_of_mem hbdd hK φ fun i t _ t' _ ↦ hφ i (t i) (t' i)

/-- **Maurer's vector-contraction inequality** for centered two-sided `absRademacherComplexity`.
When each $K$-Lipschitz map $\varphi_i : \mathbb{R}^\kappa \to \mathbb{R}$ satisfies
$\varphi_i(0) = 0$, the absolute sign-cube Rademacher complexity contracts with factor
$2 \sqrt{2} K |\kappa|$. -/
theorem absRademacherComplexity_vec_comp_lipschitz_le {T : Set (ι → κ → ℝ)}
    (hbdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) {K : ℝ} (hK : 0 ≤ K) (φ : ι → (κ → ℝ) → ℝ)
    (hφ : ∀ i u v, |φ i u - φ i v| ≤ K * ‖WithLp.toLp 2 (u - v)‖) (hφ0 : ∀ i, φ i 0 = 0) :
    absRademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ≤
      2 * √2 * K * (Fintype.card κ : ℝ) * absRademacherComplexity (Function.uncurry '' T) := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · have hzero : ∀ t : ι → κ → ℝ, (fun i ↦ φ i (t i)) = 0 := fun t ↦ by
      ext i
      have ht0 : t i = 0 := by ext k; exact isEmptyElim k
      rw [ht0, Pi.zero_apply, hφ0]
    have himg : ((fun t : ι → κ → ℝ ↦ fun i ↦ φ i (t i)) '' T) = {0} := by
      ext v
      simp only [mem_image, mem_singleton_iff, hzero]
      exact ⟨by rintro ⟨_, _, rfl⟩; rfl, fun hv ↦ let ⟨t₀, ht₀⟩ := hT; ⟨t₀, ht₀, hv.symm⟩⟩
    rw [himg, show absRademacherComplexity ({0} : Set (ι → ℝ)) = 0 by
      simp [absRademacherComplexity_def]]
    simp [Fintype.card_eq_zero]
  classical
  let Φ (t : ι → κ → ℝ) (i : ι) : ℝ := φ i (t i)
  have hcι_pos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hcκ_pos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hcικ_pos : (0 : ℝ) < Fintype.card (ι × κ) := Nat.cast_pos.mpr Fintype.card_pos
  rw [absRad_eq, absRad_eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : ι → ℤˣ, ∃ t ∈ T,
      sSup ((fun v : ι → ℝ ↦ |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i|) '' (Φ '' T)) - η <
        |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * φ i (t i)| := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hT.image Φ).image _) (sub_lt_self _ hη)
    exact ⟨t, ht, hlt⟩
  choose t_fn ht_mem ht_lt using hex
  let T₀ : Finset (ι → κ → ℝ) := Finset.univ.image t_fn
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t_fn
  have hlhs :
      (𝔼 ε : ι → ℤˣ, sSup ((fun v : ι → ℝ ↦
        |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i|) '' (Φ '' T))) - η ≤
        (Fintype.card ι : ℝ)⁻¹ *
          𝔼 ε : ι → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : ι, z[ε i] * φ i (t i)| := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (ι → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε hε ↦ (ht_lt ε).le.trans ?_
    rw [abs_mul, abs_of_pos (inv_pos.mpr hcι_pos)]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : ι → κ → ℝ ↦ |∑ i : ι, z[ε i] * φ i (t i)|)
        (Finset.mem_image_of_mem t_fn hε)) (inv_nonneg.mpr hcι_pos.le)
  have hcontr := expect_sup'_abs_sum_rademacher_vec_lipschitz_le hT₀ hK φ hφ hφ0
  have hrhs :
      (Fintype.card (ι × κ) : ℝ)⁻¹ *
        (𝔼 σ : ι × κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k|) ≤
        𝔼 σ : ι × κ → ℤˣ, sSup ((fun w : ι × κ → ℝ ↦
          |(Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * w p|) ''
            (Function.uncurry '' T)) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun σ _ ↦ ?_
    rw [Finset.mul₀_sup' (inv_nonneg.mpr hcικ_pos.le) _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    have hsum_eq : (Fintype.card (ι × κ) : ℝ)⁻¹ * |∑ i : ι, ∑ k : κ, z[σ (i, k)] * t_fn δ i k| =
        |(Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * Function.uncurry (t_fn δ) p| := by
      rw [abs_mul, abs_of_pos (inv_pos.mpr hcικ_pos),
        Fintype.sum_prod_type fun p : ι × κ ↦ z[σ p] * Function.uncurry (t_fn δ) p]
      rfl
    rw [hsum_eq]
    exact le_csSup (bddAbove_uncurry_radPair hbdd abs (fun _ ↦ le_rfl) σ)
      (mem_image_of_mem _ (mem_image_of_mem _ (ht_mem δ)))
  have hcard : (Fintype.card ι : ℝ)⁻¹ =
      (Fintype.card κ : ℝ) * (Fintype.card (ι × κ) : ℝ)⁻¹ := by
    rw [Fintype.card_prod, Nat.cast_mul]
    field_simp [hcι_pos.ne', hcκ_pos.ne']
  refine sub_le_iff_le_add.mp ?_
  calc
    (𝔼 ε : ι → ℤˣ, sSup ((fun v : ι → ℝ ↦
      |(Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, z[ε i] * v i|) '' (Φ '' T))) - η
      ≤ (Fintype.card ι : ℝ)⁻¹ *
          𝔼 ε : ι → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : ι, z[ε i] * φ i (t i)| := hlhs
    _ ≤ (Fintype.card ι : ℝ)⁻¹ *
          (2 * √2 * K * 𝔼 σ : ι × κ → ℤˣ,
            T₀.sup' hT₀ fun t ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k|) :=
        mul_le_mul_of_nonneg_left hcontr (inv_nonneg.mpr hcι_pos.le)
    _ = 2 * √2 * K * (Fintype.card κ : ℝ) *
          ((Fintype.card (ι × κ) : ℝ)⁻¹ *
            𝔼 σ : ι × κ → ℤˣ, T₀.sup' hT₀ fun t ↦ |∑ i : ι, ∑ k : κ, z[σ (i, k)] * t i k|) := by
        rw [hcard]; ring
    _ ≤ 2 * √2 * K * (Fintype.card κ : ℝ) *
          𝔼 σ : ι × κ → ℤˣ, sSup ((fun w : ι × κ → ℝ ↦
            |(Fintype.card (ι × κ) : ℝ)⁻¹ * ∑ p : ι × κ, z[σ p] * w p|) ''
              (Function.uncurry '' T)) :=
        mul_le_mul_of_nonneg_left hrhs (by positivity)

/-- **Maurer's empirical vector-contraction inequality** (subset-Lipschitz form). For a class
$\mathcal{F} \subseteq (\alpha \to \kappa \to \mathbb{R})$ bounded on a sample $x : \iota \to
\alpha$ and a loss $\varphi : \alpha \to (\kappa \to \mathbb{R}) \to \mathbb{R}$ that is
$K$-Lipschitz in $\ell_2$ across evaluations of $\mathcal{F}$ at each $x_i$, the empirical
Rademacher complexity of $\{a \mapsto \varphi(a, f(a)) \mid f \in \mathcal{F}\}$ on $x$ is at most
$\sqrt{2} K |\kappa|$ times the empirical Rademacher complexity of
$\{\mathrm{uncurry}(f) \mid f \in \mathcal{F}\}$ on $(i, k) \mapsto (x_i, k)$. -/
theorem empiricalRademacherComplexity_vec_comp_lipschitz_le_of_mem {ℱ : Set (α → κ → ℝ)}
    {x : ι → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : ι, ∀ k : κ, |f (x i) k| ≤ C) {K : ℝ} (hK : 0 ≤ K)
    (φ : α → (κ → ℝ) → ℝ)
    (hφ : ∀ i : ι, ∀ f ∈ ℱ, ∀ g ∈ ℱ,
      |φ (x i) (f (x i)) - φ (x i) (g (x i))| ≤ K * ‖WithLp.toLp 2 (f (x i) - g (x i))‖) :
    empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      √2 * K * (Fintype.card κ : ℝ) *
        empiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) := by
  let T : Set (ι → κ → ℝ) := (fun f i ↦ f (x i)) '' ℱ
  have hT_bdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ i k
    exact hC f hf i k
  have hlhs : empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x =
      rademacherComplexity ((fun t i ↦ φ (x i) (t i)) '' T) := by
    rw [empiricalRademacherComplexity_eq_rademacherComplexity]
    congr 1
    ext v
    simp [T]
  have hrhs : empiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) =
      rademacherComplexity (Function.uncurry '' T) := by
    rw [empiricalRademacherComplexity_eq_rademacherComplexity]
    congr 1
    ext w
    simp only [T, mem_image, exists_exists_and_eq_and]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    rw [show (fun p : ι × κ ↦ Function.uncurry f (Prod.map x id p)) =
      Function.uncurry (fun i ↦ f (x i)) from funext fun ⟨_, _⟩ ↦ rfl]
  rw [hlhs, hrhs]
  refine rademacherComplexity_vec_comp_lipschitz_le_of_mem hT_bdd hK (fun i u ↦ φ (x i) u) ?_
  rintro i _ ⟨f, hf, rfl⟩ _ ⟨g, hg, rfl⟩
  exact hφ i f hf g hg

/-- **Maurer's empirical vector-contraction inequality** (one-sided form). For a class
$\mathcal{F} \subseteq (\alpha \to \kappa \to \mathbb{R})$ bounded on $x : \iota \to \alpha$ and a
samplewise $K$-Lipschitz map $\varphi : \alpha \to (\kappa \to \mathbb{R}) \to \mathbb{R}$,
$\widehat{\mathfrak{R}}_x(\varphi \circ \mathcal{F}) \le \sqrt{2} K |\kappa|
\widehat{\mathfrak{R}}_{x \times \mathrm{id}}(\mathrm{uncurry}(\mathcal{F}))$. -/
theorem empiricalRademacherComplexity_vec_comp_lipschitz_le {ℱ : Set (α → κ → ℝ)} {x : ι → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : ι, ∀ k : κ, |f (x i) k| ≤ C) {K : ℝ} (hK : 0 ≤ K)
    (φ : α → (κ → ℝ) → ℝ)
    (hφ : ∀ i : ι, ∀ u v : κ → ℝ, |φ (x i) u - φ (x i) v| ≤ K * ‖WithLp.toLp 2 (u - v)‖) :
    empiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      √2 * K * (Fintype.card κ : ℝ) *
        empiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) :=
  empiricalRademacherComplexity_vec_comp_lipschitz_le_of_mem hbdd hK φ fun i f _ g _ ↦
    hφ i (f (x i)) (g (x i))

/-- **Maurer's empirical vector-contraction inequality** (centered two-sided form). When
$\varphi(x_i, 0) = 0$ and $\varphi(x_i, \cdot)$ is $K$-Lipschitz with respect to the Euclidean
$\ell_2$ norm at each sample point $x_i$, `absEmpiricalRademacherComplexity` contracts with factor
$2 \sqrt{2} K |\kappa|$. -/
theorem absEmpiricalRademacherComplexity_vec_comp_lipschitz_le {ℱ : Set (α → κ → ℝ)} {x : ι → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : ι, ∀ k : κ, |f (x i) k| ≤ C) {K : ℝ} (hK : 0 ≤ K)
    (φ : α → (κ → ℝ) → ℝ)
    (hφ : ∀ i : ι, ∀ u v : κ → ℝ, |φ (x i) u - φ (x i) v| ≤ K * ‖WithLp.toLp 2 (u - v)‖)
    (hφ0 : ∀ i : ι, φ (x i) 0 = 0) :
    absEmpiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x ≤
      2 * √2 * K * (Fintype.card κ : ℝ) *
        absEmpiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) := by
  let T : Set (ι → κ → ℝ) := (fun f i ↦ f (x i)) '' ℱ
  have hT_bdd : ∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd
    refine ⟨C, ?_⟩
    rintro _ ⟨f, hf, rfl⟩ i k
    exact hC f hf i k
  have hlhs : absEmpiricalRademacherComplexity ((fun f a ↦ φ a (f a)) '' ℱ) x =
      absRademacherComplexity ((fun t i ↦ φ (x i) (t i)) '' T) := by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
    congr 1
    ext v
    simp [T]
  have hrhs : absEmpiricalRademacherComplexity (Function.uncurry '' ℱ) (Prod.map x id) =
      absRademacherComplexity (Function.uncurry '' T) := by
    rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
    congr 1
    ext w
    simp only [T, mem_image, exists_exists_and_eq_and]
    refine exists_congr fun f ↦ and_congr_right fun _ ↦ ?_
    rw [show (fun p : ι × κ ↦ Function.uncurry f (Prod.map x id p)) =
      Function.uncurry (fun i ↦ f (x i)) from funext fun ⟨_, _⟩ ↦ rfl]
  rw [hlhs, hrhs]
  exact absRademacherComplexity_vec_comp_lipschitz_le hT_bdd hK (fun i u ↦ φ (x i) u) hφ hφ0

end NormalizedVectorContraction

/-! ### Sharpness Witness on `Fin 1 → Fin 2 → ℝ` -/

section SharpnessWitness

private lemma norm_toLp_two_fin_two_ones :
    ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ = √2 := by
  have hsq : ‖WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2 (fun _ : Fin 2 ↦ ℝ) (WithLp.toLp 2 (![1, 1] : Fin 2 → ℝ)),
      Fin.sum_univ_two]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

private lemma rad_fin_one_pair {r : ℝ} (hr : 0 ≤ r) :
    rademacherComplexity ({(0 : Fin 1 → ℝ), fun _ ↦ r} : Set (Fin 1 → ℝ)) = r / 2 := by
  let S : Finset (Fin 1 → ℝ) := {0, fun _ ↦ r}
  have hcoe : (S : Set (Fin 1 → ℝ)) = {0, fun _ ↦ r} := by simp [S]
  rw [← hcoe, rademacherComplexity_coe_finset S ⟨0, Finset.mem_insert_self _ _⟩]
  let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
  rw [univ_pi_units_congr (Classical.decEq (Fin 1)) inferInstance,
    ← Fintype.expect_equiv e (fun u ↦ S.sup' ⟨0, Finset.mem_insert_self _ _⟩ fun v ↦
      (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, z[e u i] * v i) _ fun _ ↦ rfl]
  rw [Fintype.expect_eq_sum_div_card, show Fintype.card ℤˣ = 2 by decide,
    show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl, Finset.sum_pair (by decide)]
  have hsup (u : ℤˣ) :
      (S.sup' ⟨0, Finset.mem_insert_self _ _⟩ fun v : Fin 1 → ℝ ↦
        (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i : Fin 1, z[e u i] * v i) = max 0 (z[u] * r) := by
    simp [S, e]
  rw [hsup 1, hsup (-1)]
  simp only [Units.val_one, Int.cast_one, one_mul, Units.val_neg, Int.cast_neg, neg_mul,
    Nat.cast_ofNat]
  rw [max_eq_right hr, max_eq_left (neg_nonpos.mpr hr)]
  ring

private lemma rad_uncurry_fin_one_fin_two_pair :
    rademacherComplexity
      (Function.uncurry '' ({(0 : Fin 1 → Fin 2 → ℝ), fun _ ↦ (![1, 1] : Fin 2 → ℝ)} :
        Set (Fin 1 → Fin 2 → ℝ))) = 1 / 4 := by
  let t₁ : Fin 1 → Fin 2 → ℝ := fun _ ↦ ![1, 1]
  let S : Finset (Fin 1 × Fin 2 → ℝ) := {0, Function.uncurry t₁}
  have hcoe : (S : Set (Fin 1 × Fin 2 → ℝ)) =
      Function.uncurry '' ({0, t₁} : Set (Fin 1 → Fin 2 → ℝ)) := by
    ext w
    simp only [S, Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff,
      mem_image]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨0, Or.inl rfl, rfl⟩
      · exact ⟨t₁, Or.inr rfl, rfl⟩
    · rintro ⟨_, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
  rw [← hcoe, rademacherComplexity_coe_finset S ⟨0, Finset.mem_insert_self _ _⟩,
    univ_pi_units_congr (Classical.decEq (Fin 1 × Fin 2)) inferInstance]
  let e : ℤˣ × ℤˣ ≃ (Fin 1 × Fin 2 → ℤˣ) :=
    ((finTwoArrowEquiv ℤˣ).symm).trans
      ((Equiv.uniqueProd (Fin 2) (Fin 1)).symm.arrowCongr (Equiv.refl ℤˣ))
  rw [← Fintype.expect_equiv e
    (fun q ↦ S.sup' ⟨0, Finset.mem_insert_self _ _⟩ fun w ↦
      (Fintype.card (Fin 1 × Fin 2) : ℝ)⁻¹ * ∑ p : Fin 1 × Fin 2, z[e q p] * w p) _ fun _ ↦ rfl]
  rw [Fintype.expect_eq_sum_div_card, ← Finset.univ_product_univ, Finset.sum_product,
    show Fintype.card (ℤˣ × ℤˣ) = 4 by decide, show (Finset.univ : Finset ℤˣ) = {1, -1} from rfl,
    Finset.sum_pair (by decide), Finset.sum_pair (by decide), Finset.sum_pair (by decide)]
  have hsup (a b : ℤˣ) :
      (S.sup' ⟨0, Finset.mem_insert_self _ _⟩ fun w : Fin 1 × Fin 2 → ℝ ↦
        (Fintype.card (Fin 1 × Fin 2) : ℝ)⁻¹ * ∑ p : Fin 1 × Fin 2, z[e (a, b) p] * w p) =
        max 0 ((2 : ℝ)⁻¹ * (z[a] + z[b])) := by
    have hsum1 : ∑ p : Fin 1 × Fin 2, z[e (a, b) p] * Function.uncurry t₁ p = z[a] + z[b] := by
      rw [Fintype.sum_prod_type, Fin.sum_univ_one, Fin.sum_univ_two]
      simp [t₁, e]
    simp [S, hsum1]
  rw [hsup 1 1, hsup 1 (-1), hsup (-1) 1, hsup (-1) (-1)]
  norm_num

/-- **Sharpness witness on `Fin 1 → Fin 2 → ℝ`.** There exist a nonempty bounded two-point set
$T \subseteq (\mathrm{Fin}\,1 \to \mathrm{Fin}\,2 \to \mathbb{R})$ and a centered $1$-Lipschitz map
$\varphi : \mathrm{Fin}\,1 \to (\mathrm{Fin}\,2 \to \mathbb{R}) \to \mathbb{R}$ (`WithLp.toLp 2`)
on the nontrivial space $\mathrm{Fin}\,2 \to \mathbb{R}$ such that both Rademacher complexities are
strictly positive and Maurer's vector-contraction inequality holds with exact equality:
$\mathfrak{R}(\Phi(T)) = \sqrt{2} / 2 = \sqrt{2} \cdot 1 \cdot |\mathrm{Fin}\,2| \cdot
\mathfrak{R}(\mathrm{uncurry}(T))$. -/
theorem exists_vector_contraction_sharpness_witness :
    Nontrivial (Fin 2 → ℝ) ∧
      ∃ (T : Set (Fin 1 → Fin 2 → ℝ)) (φ : Fin 1 → (Fin 2 → ℝ) → ℝ),
        T.Nonempty ∧
        Bornology.IsBounded T ∧
        (∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) ∧
        (∀ i, φ i 0 = 0) ∧
        (∀ i u v, |φ i u - φ i v| ≤ 1 * ‖WithLp.toLp 2 (u - v)‖) ∧
        0 < rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ∧
        0 < rademacherComplexity (Function.uncurry '' T) ∧
        rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) =
          √2 * 1 * (Fintype.card (Fin 2) : ℝ) * rademacherComplexity (Function.uncurry '' T) := by
  refine ⟨inferInstance, {0, fun _ ↦ (![1, 1] : Fin 2 → ℝ)},
    fun _ u ↦ ‖WithLp.toLp 2 u‖, ⟨0, mem_insert _ _⟩,
    ((finite_singleton _).insert _).isBounded, ?_, fun _ ↦ by simp, ?_, ?_, ?_, ?_⟩
  · refine ⟨1, ?_⟩
    rintro _ (rfl | rfl) i k
    · norm_num
    · fin_cases k <;> norm_num
  · intro _ u v
    rw [one_mul, WithLp.toLp_sub]
    exact abs_norm_sub_norm_le (WithLp.toLp 2 u) (WithLp.toLp 2 v)
  · have himg : ((fun (t : Fin 1 → Fin 2 → ℝ) (i : Fin 1) ↦ ‖WithLp.toLp 2 (t i)‖) ''
        ({0, fun _ ↦ (![1, 1] : Fin 2 → ℝ)} : Set (Fin 1 → Fin 2 → ℝ))) =
        {(0 : Fin 1 → ℝ), fun _ ↦ √2} := by
      ext v
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl | rfl, rfl⟩
        · left; ext; simp
        · right; ext; exact norm_toLp_two_fin_two_ones
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by ext; simp⟩
        · exact ⟨fun _ ↦ ![1, 1], Or.inr rfl, by ext; exact norm_toLp_two_fin_two_ones⟩
    rw [himg, rad_fin_one_pair (Real.sqrt_nonneg 2)]
    positivity
  · rw [rad_uncurry_fin_one_fin_two_pair]
    norm_num
  · have himg : ((fun (t : Fin 1 → Fin 2 → ℝ) (i : Fin 1) ↦ ‖WithLp.toLp 2 (t i)‖) ''
        ({0, fun _ ↦ (![1, 1] : Fin 2 → ℝ)} : Set (Fin 1 → Fin 2 → ℝ))) =
        {(0 : Fin 1 → ℝ), fun _ ↦ √2} := by
      ext v
      simp only [mem_image, mem_insert_iff, mem_singleton_iff]
      constructor
      · rintro ⟨_, rfl | rfl, rfl⟩
        · left; ext; simp
        · right; ext; exact norm_toLp_two_fin_two_ones
      · rintro (rfl | rfl)
        · exact ⟨0, Or.inl rfl, by ext; simp⟩
        · exact ⟨fun _ ↦ ![1, 1], Or.inr rfl, by ext; exact norm_toLp_two_fin_two_ones⟩
    rw [himg, rad_fin_one_pair (Real.sqrt_nonneg 2), rad_uncurry_fin_one_fin_two_pair,
      Fintype.card_fin]
    norm_num
    ring

/-- **Sharpness of Maurer's $\sqrt{2}$ factor.** No constant $c < \sqrt{2}$ can replace $\sqrt{2}$
in `rademacherComplexity_vec_comp_lipschitz_le`, even when $\iota = \mathrm{Fin}\,1$,
$\kappa = \mathrm{Fin}\,2$, $K = 1$, and $\varphi_i(0) = 0$. -/
theorem not_forall_vector_contraction_lt_sqrt_two {c : ℝ} (hc : c < √2) :
    ¬ ∀ (T : Set (Fin 1 → Fin 2 → ℝ)) (φ : Fin 1 → (Fin 2 → ℝ) → ℝ),
        (∃ C, ∀ t ∈ T, ∀ i k, |t i k| ≤ C) →
        (∀ i, φ i 0 = 0) →
        (∀ i u v, |φ i u - φ i v| ≤ 1 * ‖WithLp.toLp 2 (u - v)‖) →
        rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ≤
          c * 1 * (Fintype.card (Fin 2) : ℝ) * rademacherComplexity (Function.uncurry '' T) := by
  intro hall
  obtain ⟨_, T, φ, _, _, hbdd, hφ0, hφ, _, hrhs_pos, heq⟩ :=
    exists_vector_contraction_sharpness_witness
  have hle := hall T φ hbdd hφ0 hφ
  have hpos : (0 : ℝ) < 1 * (Fintype.card (Fin 2) : ℝ) *
      rademacherComplexity (Function.uncurry '' T) := by
    rw [Fintype.card_fin]
    positivity
  have hstrict : c * 1 * (Fintype.card (Fin 2) : ℝ) *
      rademacherComplexity (Function.uncurry '' T) <
      √2 * 1 * (Fintype.card (Fin 2) : ℝ) * rademacherComplexity (Function.uncurry '' T) := by
    have h1 := mul_lt_mul_of_pos_right hc hpos
    linarith
  linarith

end SharpnessWitness

end ProbabilityTheory

end
