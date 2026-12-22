module

public import PaperLib.Probability.EmpiricalProcess.Generalization

import TauCeti.Probability.McDiarmid.Basic

/-!
# Contraction, Affine-Layer Rademacher Progression, Empirical PAC Bounds, and $L^2$ Dudley

This module develops four reusable pillars of empirical-process and Rademacher generalization
theory under standard Lean axioms:

1. **Coordinate-dependent Ledoux–Talagrand contraction** on arbitrary coordinatewise-bounded sets
   in $\mathbb{R}^\kappa$, together with sample-evaluation and supervised loss-composition
   corollaries.
2. **Affine-layer Rademacher progression** for Lipschitz-activated $\ell^1$-bounded linear
   combinations $x \mapsto \sigma\bigl(v + \sum_{j \in \iota} w_j f_j(x)\bigr)$ (`|v| ≤ a`,
   `∑ j, |w j| ≤ b`, `f j ∈ ℱ₀`), both for zero-containing classes (`2 b` factor) and negation-
   symmetric classes (`b` factor).
3. **McDiarmid concentration of empirical Rademacher complexity** and the **one-sided empirical-
   Rademacher PAC generalization inequality** controlling $\sup_{g \in \mathcal{G}} (\mathbb{E}_P g
   - \hat{P}_x g)$ simultaneously by $2 \widehat{\mathfrak{R}}_x(\mathcal{G}) +
   3 c \sqrt{\log(2 / \delta) / (2 n)}$ with probability at least $1 - \delta$ over $P^{\otimes n}$.
4. **Truncated empirical-$L^2$ Dudley metric entropy integral bounds** controlling
   $\widehat{\mathfrak{R}}_x(\mathcal{G})$ directly via internal covering numbers
   $N(\beta, \mathcal{G}, d_{2, x})$ in `EmpiricalL2 x` without uniform-$L^\infty$ covering or
   separability assumptions.

## Main declarations

- `ProbabilityTheory.rademacherComplexity_coord_lipschitz_le`,
  `ProbabilityTheory.empiricalRademacherComplexity_coord_lipschitz_le`,
  `ProbabilityTheory.empiricalRademacherComplexity_lossComp_le`:
  coordinate-dependent Lipschitz contraction on arbitrary bounded subsets and loss classes.
- `ProbabilityTheory.affineActivationClass`,
  `ProbabilityTheory.empiricalRademacherComplexity_affineActivationClass_le`,
  `ProbabilityTheory.empiricalRademacherComplexity_affineActivationClass_le_of_neg_eq`:
  one-step affine-layer empirical Rademacher progression bounds.
- `ProbabilityTheory.abs_empiricalRademacherComplexity_sub_le_of_coord`,
  `ProbabilityTheory.hasSubgaussianMGF_empiricalRademacherComplexity_sub_population`,
  `ProbabilityTheory.measureReal_population_sub_empiricalRademacherComplexity_ge_le`,
  `ProbabilityTheory.measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge`
: McDiarmid concentration of empirical Rademacher complexity and the one-sided empirical-
  Rademacher PAC generalization bound.
- `ProbabilityTheory.coveringNumber_toEmpiricalL2_lt_top`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_envelope`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_truncated_of_pos`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_truncated`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_sInf_Ioc`,
  `ProbabilityTheory.empiricalRademacherComplexity_le_dudley_empiricalL2_sInf`:
  finiteness of empirical-$L^2$ covering numbers and truncated empirical-$L^2$ Dudley bounds.
- `ProbabilityTheory.exists_rademacherGeneralization_witness`:
  non-vacuity witness on $\mathbb{R}$ under `TauCeti.Probability.rademacherMeasure`.

## Source correspondence

- /: coordinate-dependent contraction
  (Mohri, Rostamizadeh, and Talwalkar, *Foundations of Machine Learning*, 2nd ed., MIT Press, 2018).
-: affine-layer Rademacher
  progression (Bartlett and Mendelson, *J. Mach. Learn. Res.* 3 (2002), 463–482).
- McDiarmid concentration of empirical Rademacher complexity and
  one-sided empirical-Rademacher PAC bound (Mohri, Rostamizadeh, and Talwalkar, 2018).
- truncated empirical-$L^2$ Dudley entropy integral bound
  (Dudley, *Uniform Central Limit Theorems*, Cambridge Univ. Press, 1999; Vershynin, *High-
  Dimensional Probability*, Cambridge Univ. Press, 2018).
- active `[0, 1]`-valued parametric witness on $\mathbb{R}$.

## References

* Matthias C. Caro, Elies Gil-Fuster, Johannes Jakob Meyer, Jens Eisert, Ryan Sweke,
  *Encoding-dependent generalization bounds for parametrized quantum circuits*, arXiv:2106.03880
  (2021) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory Set
open scoped BigOperators ENNReal NNReal ProbabilityTheory Topology

namespace ProbabilityTheory

/-! ### 1. Coordinate-Dependent Ledoux–Talagrand Contraction -/
section CoordContraction

private lemma abs_unit_cast (u : ℤˣ) : |((u : ℤ) : ℝ)| = 1 := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> norm_num

private lemma abs_rad_vec_le {κ : Type*} [Fintype κ] {C : ℝ} (hC : 0 ≤ C) {v : κ → ℝ}
    (hv : ∀ i : κ, |v i| ≤ C) (ε : κ → ℤˣ) :
    |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * v i| ≤ C := by
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simpa using hC
  · have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    calc (Fintype.card κ : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ) * v i|
        ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, |((ε i : ℤ) : ℝ) * v i| :=
          mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (inv_nonneg.mpr hpos.le)
      _ ≤ (Fintype.card κ : ℝ)⁻¹ * ∑ _i : κ, C := by
          refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hpos.le)
          rw [abs_mul, abs_unit_cast, one_mul]
          exact hv i
      _ = C := by simp [hpos.ne']

/-- Coordinate-dependent one-sided Ledoux–Talagrand Lipschitz contraction for
`rademacherComplexity` on an arbitrary coordinatewise-bounded subset
$T \subseteq \mathbb{R}^\kappa$. -/
theorem rademacherComplexity_coord_lipschitz_le {κ : Type*} [Fintype κ] {T : Set (κ → ℝ)}
    (hbdd : ∃ C, ∀ t ∈ T, ∀ i : κ, |t i| ≤ C) {L : ℝ} (hL : 0 ≤ L) (φ : κ → ℝ → ℝ)
    (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) :
    rademacherComplexity ((fun t i ↦ φ i (t i)) '' T) ≤ L * rademacherComplexity T := by
  rcases T.eq_empty_or_nonempty with rfl | hT
  · simp
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp [rademacherComplexity_of_isEmpty]
  let _ := Classical.decEq κ
  let _ := Classical.decEq (κ → ℝ)
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  have hT_bdd : ∀ ε : κ → ℤˣ,
      BddAbove ((fun v : κ → ℝ ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i) '' T) :=
    fun ε ↦ ⟨C, fun _ ⟨v, hv, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (abs_rad_vec_le hC_nn (fun i ↦ (hC₀ v hv i).trans (le_max_left _ _)) ε)⟩
  let Φ : (κ → ℝ) → (κ → ℝ) := fun t i ↦ φ i (t i)
  let rad : (κ → ℤˣ) → (κ → ℝ) → ℝ :=
    fun ε v ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i
  have hinv_nn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  rw [rademacherComplexity_def, rademacherComplexity_def]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ t ∈ T, sSup (rad ε '' (Φ '' T)) - η < rad ε (Φ t) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hT.image Φ).image (rad ε)) (sub_lt_self _ hη)
    exact ⟨t, ht, hlt⟩
  choose t ht_mem ht_lt using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image t
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image t
  have hlhs : (𝔼 ε : κ → ℤˣ, sSup (rad ε '' (Φ '' T))) - η ≤
      (Fintype.card κ : ℝ)⁻¹ *
        𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun u ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (u i)) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ (ht_lt ε).le.trans ?_
    dsimp only [rad, Φ]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun u : κ → ℝ ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (u i))
        (Finset.mem_image_of_mem t (Finset.mem_univ ε))) hinv_nn
  have hmid : (Fintype.card κ : ℝ)⁻¹ *
      (𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun u ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (u i))) ≤
      L * ((Fintype.card κ : ℝ)⁻¹ *
        𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun u ↦ ∑ i, ((ε i : ℤ) : ℝ) * u i)) := by
    have hlt := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL φ hφ
    exact (mul_le_mul_of_nonneg_left hlt hinv_nn).trans_eq (mul_left_comm _ L _)
  have hrhs : (Fintype.card κ : ℝ)⁻¹ *
      (𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ (fun u ↦ ∑ i, ((ε i : ℤ) : ℝ) * u i)) ≤
      𝔼 ε : κ → ℤˣ, sSup (rad ε '' T) := by
    rw [Finset.mul_expect]
    refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hinv_nn _ T₀ hT₀]
    refine (Finset.sup'_le_iff hT₀ _).mpr fun u hu ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp hu
    exact le_csSup (hT_bdd ε) (mem_image_of_mem (rad ε) (ht_mem δ))
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))]

/-- Sample-evaluated coordinate-dependent Ledoux–Talagrand contraction bounding the Rademacher
complexity of `{(φ i (f (x i)))_i : f ∈ ℱ}` by `L * empiricalRademacherComplexity ℱ x`. -/
theorem empiricalRademacherComplexity_coord_lipschitz_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) {L : ℝ}
    (hL : 0 ≤ L) (φ : κ → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) :
    rademacherComplexity ((fun f i ↦ φ i (f (x i))) '' ℱ) ≤
      L * empiricalRademacherComplexity ℱ x := by
  obtain ⟨C, hC⟩ := hbdd
  have himg : ((fun f i ↦ φ i (f (x i))) '' ℱ) =
      (fun t i ↦ φ i (t i)) '' ((fun f i ↦ f (x i)) '' ℱ) := by ext; simp
  rw [himg, empiricalRademacherComplexity_eq_rademacherComplexity]
  exact rademacherComplexity_coord_lipschitz_le
    ⟨C, by rintro _ ⟨f, hf, rfl⟩ i; exact hC f hf i⟩ hL φ hφ

/-- Supervised loss-composition contraction: for an $L$-Lipschitz per-label loss
$\ell : \mathcal{Y} \to \mathbb{R} \to \mathbb{R}$, composing $\mathcal{F} \subseteq
\mathbb{R}^{\mathcal{X}}$ with $\ell$ on a labeled sample $z : \kappa \to \mathcal{X} \times
\mathcal{Y}$ contracts empirical Rademacher complexity by at most $L$. -/
theorem empiricalRademacherComplexity_lossComp_le {𝒳 𝒴 κ : Type*} [Fintype κ]
    {ℱ : Set (𝒳 → ℝ)} (z : κ → 𝒳 × 𝒴) (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (z i).1| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (ℓ : 𝒴 → ℝ → ℝ) (hℓ : ∀ y a b, |ℓ y a - ℓ y b| ≤ L * |a - b|) :
    empiricalRademacherComplexity ((fun f (p : 𝒳 × 𝒴) ↦ ℓ p.2 (f p.1)) '' ℱ) z ≤
      L * empiricalRademacherComplexity ℱ (fun i ↦ (z i).1) := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity, Set.image_image]
  exact empiricalRademacherComplexity_coord_lipschitz_le (x := fun i ↦ (z i).1) hbdd hL
    (fun i a ↦ ℓ (z i).2 a) (fun i ↦ hℓ (z i).2)

end CoordContraction

/-! ### 2. Affine-Layer Rademacher Progression -/
section AffineProgression

/-- Single-layer affine-activation hypothesis class built from a base class
$\mathcal{F}_0 \subseteq \mathbb{R}^\alpha$ with bias bound $|v| \le a$, $\ell^1$ weight bound
$\sum_{j \in \iota} |w_j| \le b$, and activation $\sigma : \mathbb{R} \to \mathbb{R}$. -/
def affineActivationClass {α ι : Type*} [Fintype ι] (σ : ℝ → ℝ) (a b : ℝ)
    (ℱ₀ : Set (α → ℝ)) : Set (α → ℝ) :=
  {g : α → ℝ | ∃ (v : ℝ) (w : ι → ℝ) (f : ι → α → ℝ),
    |v| ≤ a ∧ (∑ j, |w j|) ≤ b ∧ (∀ j, f j ∈ ℱ₀) ∧
    g = fun x ↦ σ (v + ∑ j, w j * f j x)}

lemma affineActivationClass_def {α ι : Type*} [Fintype ι] (σ : ℝ → ℝ) (a b : ℝ)
    (ℱ₀ : Set (α → ℝ)) :
    affineActivationClass (ι := ι) σ a b ℱ₀ =
      {g : α → ℝ | ∃ (v : ℝ) (w : ι → ℝ) (f : ι → α → ℝ),
        |v| ≤ a ∧ (∑ j, |w j|) ≤ b ∧ (∀ j, f j ∈ ℱ₀) ∧
        g = fun x ↦ σ (v + ∑ j, w j * f j x)} := by rfl

@[simp]
theorem mem_affineActivationClass_iff {α ι : Type*} [Fintype ι] {σ : ℝ → ℝ} {a b : ℝ}
    {ℱ₀ : Set (α → ℝ)} {g : α → ℝ} :
    g ∈ affineActivationClass (ι := ι) σ a b ℱ₀ ↔
      ∃ (v : ℝ) (w : ι → ℝ) (f : ι → α → ℝ),
        |v| ≤ a ∧ (∑ j, |w j|) ≤ b ∧ (∀ j, f j ∈ ℱ₀) ∧
        g = fun x ↦ σ (v + ∑ j, w j * f j x) := by rfl

private lemma expect_sign_prod_eq {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) :
    (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have hsq : ∀ ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 := fun ε ↦ by
      rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp_rw [hsq]
    exact Finset.expect_const Finset.univ_nonempty 1
  · let flip : (κ → ℤˣ) ≃ (κ → ℤˣ) :=
      { toFun := fun ε ↦ Function.update ε i (-ε i)
        invFun := fun ε ↦ Function.update ε i (-ε i)
        left_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk]
        right_inv := fun ε ↦ by ext k; by_cases hk : k = i <;> simp [hk] }
    have hneg : (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      exact (Fintype.expect_equiv flip _ _ fun ε ↦ by
        simp [flip, Function.update_of_ne (Ne.symm hij)]).symm
    linarith

private lemma expect_abs_rad_ones_le {κ : Type*} [Fintype κ] [Nonempty κ] [DecidableEq κ] :
    (𝔼 ε : κ → ℤˣ, |(Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ)|) ≤
      1 / √(Fintype.card κ : ℝ) := by
  let N : ℝ := Fintype.card κ
  have hN_pos : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have hsqrt_pos : 0 < √N := Real.sqrt_pos.mpr hN_pos
  let S : (κ → ℤˣ) → ℝ := fun ε ↦ ∑ i : κ, ((ε i : ℤ) : ℝ)
  have hexp_sq : (𝔼 ε : κ → ℤˣ, (S ε) ^ 2) = N := by
    have hsq_sum : ∀ ε : κ → ℤˣ, (S ε) ^ 2 =
        ∑ i : κ, ∑ j : κ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) := fun ε ↦ by
      rw [sq, Finset.sum_mul_sum]
    simp_rw [hsq_sum, Finset.expect_sum_comm, expect_sign_prod_eq]
    simp [N]
  have hpt : ∀ ε : κ → ℤˣ, |S ε| ≤ (2 * √N)⁻¹ * ((S ε) ^ 2 + N) := fun ε ↦ by
    have hsq_nonneg : 0 ≤ (|S ε| - √N) ^ 2 := sq_nonneg _
    have hexp : (|S ε| - √N) ^ 2 = (S ε) ^ 2 - 2 * √N * |S ε| + N := by
      calc (|S ε| - √N) ^ 2 = |S ε| ^ 2 - 2 * √N * |S ε| + (√N) ^ 2 := by ring
        _ = (S ε) ^ 2 - 2 * √N * |S ε| + N := by rw [sq_abs, Real.sq_sqrt hN_pos.le]
    have h2pos : 0 < 2 * √N := by positivity
    exact (le_inv_mul_iff₀ h2pos).mpr (by linarith)
  have hexp_abs : (𝔼 ε : κ → ℤˣ, |S ε|) ≤ √N := by
    have hle := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε
    rw [← Finset.mul_expect, Finset.expect_add_distrib, hexp_sq,
      Finset.expect_const Finset.univ_nonempty] at hle
    refine hle.trans_eq ?_
    have hne : √N ≠ 0 := hsqrt_pos.ne'
    calc (2 * √N)⁻¹ * (N + N) = (2 * √N)⁻¹ * (2 * (√N) ^ 2) := by
          rw [Real.sq_sqrt hN_pos.le]; ring
      _ = √N := by field_simp
  have hpull : (𝔼 ε : κ → ℤˣ, |N⁻¹ * S ε|) = N⁻¹ * 𝔼 ε : κ → ℤˣ, |S ε| := by
    simp_rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hN_pos.le), ← Finset.mul_expect]
  rw [hpull]
  calc N⁻¹ * (𝔼 ε : κ → ℤˣ, |S ε|) ≤ N⁻¹ * √N :=
        mul_le_mul_of_nonneg_left hexp_abs (inv_nonneg.mpr hN_pos.le)
    _ = 1 / √N := by
        have hne : √N ≠ 0 := hsqrt_pos.ne'
        calc N⁻¹ * √N = ((√N) ^ 2)⁻¹ * √N := by rw [Real.sq_sqrt hN_pos.le]
          _ = 1 / √N := by field_simp

private lemma empiricalRademacherComplexity_affine_id_le_abs {α κ ι : Type*} [Fintype κ]
    [Nonempty κ] [Fintype ι] {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {ℱ₀ : Set (α → ℝ)}
    (hne : ℱ₀.Nonempty) (x : κ → α) (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity (affineActivationClass (ι := ι) id a b ℱ₀) x ≤
      a / √(Fintype.card κ : ℝ) + b * absEmpiricalRademacherComplexity ℱ₀ x := by
  let _ := Classical.decEq κ
  obtain ⟨f₀, hf₀⟩ := hne
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  let ℋ : Set (α → ℝ) := affineActivationClass (ι := ι) id a b ℱ₀
  have hℋ_ne : ℋ.Nonempty := ⟨fun _ ↦ 0, 0, 0, fun _ ↦ f₀, by simpa using ha,
    by simpa using hb, fun _ ↦ hf₀, funext fun _ ↦ by simp⟩
  let rad : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε g ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * g (x i)
  let rad₁ : (κ → ℤˣ) → ℝ := fun ε ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ)
  have hℱ₀_bdd : ∀ ε : κ → ℤˣ, BddAbove ((fun f ↦ |rad ε f|) '' ℱ₀) := fun ε ↦
    ⟨C, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ abs_rad_vec_le hC_nn
      (fun i ↦ (hC₀ f hf i).trans (le_max_left _ _)) ε⟩
  have hsup_nn : ∀ ε : κ → ℤˣ, 0 ≤ sSup ((fun f ↦ |rad ε f|) '' ℱ₀) := fun ε ↦
    (abs_nonneg (rad ε f₀)).trans (le_csSup (hℱ₀_bdd ε) (mem_image_of_mem _ hf₀))
  have hpt : ∀ ε : κ → ℤˣ, sSup (rad ε '' ℋ) ≤
      a * |rad₁ ε| + b * sSup ((fun f ↦ |rad ε f|) '' ℱ₀) := fun ε ↦ by
    refine csSup_le (hℋ_ne.image (rad ε)) ?_
    rintro _ ⟨h, ⟨v, w, f, hv, hw, hf, rfl⟩, rfl⟩
    have hexpand : rad ε (fun z ↦ id (v + ∑ j, w j * f j z)) =
        v * rad₁ ε + ∑ j : ι, w j * rad ε (f j) := by
      dsimp only [rad, rad₁, id_eq]
      simp_rw [mul_add, Finset.sum_add_distrib, mul_add, Finset.mul_sum]
      congr 1
      · exact Finset.sum_congr rfl fun i _ ↦ by ring
      · rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ by ring
    have hv_le : v * rad₁ ε ≤ a * |rad₁ ε| :=
      (le_abs_self _).trans ((abs_mul v (rad₁ ε)).trans_le
        (mul_le_mul_of_nonneg_right hv (abs_nonneg _)))
    have hw_le : ∑ j : ι, w j * rad ε (f j) ≤ b * sSup ((fun g ↦ |rad ε g|) '' ℱ₀) := by
      calc ∑ j : ι, w j * rad ε (f j)
          ≤ ∑ j : ι, |w j| * |rad ε (f j)| := Finset.sum_le_sum fun j _ ↦
            (le_abs_self _).trans (abs_mul (w j) (rad ε (f j))).le
        _ ≤ ∑ j : ι, |w j| * sSup ((fun g ↦ |rad ε g|) '' ℱ₀) := Finset.sum_le_sum fun j _ ↦
            mul_le_mul_of_nonneg_left
              (le_csSup (hℱ₀_bdd ε) (mem_image_of_mem _ (hf j))) (abs_nonneg _)
        _ = (∑ j : ι, |w j|) * sSup ((fun g ↦ |rad ε g|) '' ℱ₀) := (Finset.sum_mul ..).symm
        _ ≤ b * sSup ((fun g ↦ |rad ε g|) '' ℱ₀) :=
            mul_le_mul_of_nonneg_right hw (hsup_nn ε)
    linarith
  rw [empiricalRademacherComplexity_def, absEmpiricalRademacherComplexity_def]
  have hexp := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε
  rw [Finset.expect_add_distrib, ← Finset.mul_expect, ← Finset.mul_expect] at hexp
  refine hexp.trans (add_le_add ?_ le_rfl)
  exact (mul_le_mul_of_nonneg_left expect_abs_rad_ones_le ha).trans_eq (div_eq_mul_one_div a _).symm

private lemma absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem_sample {α κ : Type*}
    [Fintype κ] {ℱ₀ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ₀) {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C) :
    absEmpiricalRademacherComplexity ℱ₀ x ≤ 2 * empiricalRademacherComplexity ℱ₀ x := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · simp
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  let rad : (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun ε f ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ i : κ, ((ε i : ℤ) : ℝ) * f (x i)
  have hbd : ∀ ε : κ → ℤˣ, BddAbove ((fun f ↦ rad ε f) '' ℱ₀) := fun ε ↦
    ⟨C, fun _ ⟨f, hf, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (abs_rad_vec_le hC_nn (fun i ↦ (hC₀ f hf i).trans (le_max_left _ _)) ε)⟩
  have hpos_sup : ∀ ε : κ → ℤˣ, 0 ≤ sSup ((fun f ↦ rad ε f) '' ℱ₀) := fun ε ↦
    (show rad ε 0 = 0 by simp [rad]).symm.le.trans (le_csSup (hbd ε) (mem_image_of_mem _ h0))
  have hpt : ∀ ε : κ → ℤˣ, sSup ((fun f ↦ |rad ε f|) '' ℱ₀) ≤
      sSup ((fun f ↦ rad ε f) '' ℱ₀) + sSup ((fun f ↦ rad (-ε) f) '' ℱ₀) := fun ε ↦
    csSup_le (Set.Nonempty.image _ ⟨0, h0⟩) <| by
      rintro _ ⟨f, hf, rfl⟩
      have hneg : -rad ε f = rad (-ε) f := by simp [rad, Finset.sum_neg_distrib, mul_neg]
      exact abs_le'.mpr
        ⟨(le_csSup (hbd ε) (mem_image_of_mem _ hf)).trans (le_add_of_nonneg_right (hpos_sup (-ε))),
         hneg ▸ (le_csSup (hbd (-ε)) (mem_image_of_mem _ hf)).trans
           (le_add_of_nonneg_left (hpos_sup ε))⟩
  rw [absEmpiricalRademacherComplexity_def, empiricalRademacherComplexity_def]
  have hexp_le := Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε
  have hneg_exp : (𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ rad (-ε) f) '' ℱ₀)) =
      𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ rad ε f) '' ℱ₀) :=
    Fintype.expect_equiv (Equiv.neg (κ → ℤˣ)) _ _ fun _ ↦ rfl
  rwa [Finset.expect_add_distrib, hneg_exp, ← two_mul] at hexp_le

private lemma affineActivationClass_eq_image_id {α ι : Type*} [Fintype ι] (σ : ℝ → ℝ) (a b : ℝ)
    (ℱ₀ : Set (α → ℝ)) :
    affineActivationClass (ι := ι) σ a b ℱ₀ =
      (fun h z ↦ σ (h z)) '' affineActivationClass (ι := ι) id a b ℱ₀ := by
  ext g
  refine ⟨?_, ?_⟩
  · rintro ⟨v, w, f, hv, hw, hf, rfl⟩
    exact ⟨fun z ↦ v + ∑ j, w j * f j z, ⟨v, w, f, hv, hw, hf, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨v, w, f, hv, hw, hf, rfl⟩, rfl⟩
    exact ⟨v, w, f, hv, hw, hf, rfl⟩

private lemma bdd_affineActivationClass_id {α κ ι : Type*} [Fintype ι] (a b : ℝ)
    {ℱ₀ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C) :
    ∃ C', ∀ h ∈ affineActivationClass (ι := ι) id a b ℱ₀, ∀ i : κ, |h (x i)| ≤ C' := by
  obtain ⟨C₀, hC₀⟩ := hbdd
  let C : ℝ := max C₀ 0
  have hC_nn : 0 ≤ C := le_max_right _ _
  refine ⟨a + b * C, ?_⟩
  rintro _ ⟨v, w, f, hv, hw, hf, rfl⟩ i
  dsimp only [id_eq]
  calc |v + ∑ j : ι, w j * f j (x i)|
      ≤ |v| + |∑ j : ι, w j * f j (x i)| := abs_add_le _ _
    _ ≤ a + ∑ j : ι, |w j * f j (x i)| := add_le_add hv (Finset.abs_sum_le_sum_abs _ _)
    _ ≤ a + ∑ j : ι, |w j| * C := by
        refine add_le_add le_rfl (Finset.sum_le_sum fun j _ ↦ ?_)
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left ((hC₀ (f j) (hf j) i).trans (le_max_left _ _))
          (abs_nonneg _)
    _ = a + (∑ j : ι, |w j|) * C := by rw [← Finset.sum_mul]
    _ ≤ a + b * C := add_le_add le_rfl (mul_le_mul_of_nonneg_right hw hC_nn)

/-- Affine-layer empirical Rademacher progression for a zero-containing base class:
if $0 \in \mathcal{F}_0$ and $\sigma$ is $L$-Lipschitz, then
$\widehat{\mathfrak{R}}_x(\mathrm{affineActivationClass}\,\sigma\,a\,b\,\mathcal{F}_0) \le
L \bigl(a / \sqrt{|\kappa|} + 2 b \widehat{\mathfrak{R}}_x(\mathcal{F}_0)\bigr)$. -/
theorem empiricalRademacherComplexity_affineActivationClass_le {α κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] {σ : ℝ → ℝ} {a b L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hσ : ∀ u₁ u₂, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|)
    {ℱ₀ : Set (α → ℝ)} (h0 : (0 : α → ℝ) ∈ ℱ₀) (x : κ → α)
    (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity (affineActivationClass (ι := ι) σ a b ℱ₀) x ≤
      L * (a / √(Fintype.card κ : ℝ) + 2 * b * empiricalRademacherComplexity ℱ₀ x) := by
  rw [affineActivationClass_eq_image_id (ι := ι)]
  have hcomp := empiricalRademacherComplexity_comp_lipschitz_le
    (bdd_affineActivationClass_id (ι := ι) a b hbdd) hL σ hσ
  have hid := empiricalRademacherComplexity_affine_id_le_abs (ι := ι) ha hb ⟨0, h0⟩ x hbdd
  have habs := absEmpiricalRademacherComplexity_le_two_mul_of_zero_mem_sample h0 hbdd
  refine hcomp.trans (mul_le_mul_of_nonneg_left (hid.trans ?_) hL)
  linarith [mul_le_mul_of_nonneg_left habs hb]

/-- Sharpened affine-layer empirical Rademacher progression for a negation-symmetric nonempty
base class ($-\mathcal{F}_0 = \mathcal{F}_0$), eliminating the factor of $2$ on $b$. -/
theorem empiricalRademacherComplexity_affineActivationClass_le_of_neg_eq {α κ ι : Type*}
    [Fintype κ] [Nonempty κ] [Fintype ι] {σ : ℝ → ℝ} {a b L : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hL : 0 ≤ L) (hσ : ∀ u₁ u₂, |σ u₁ - σ u₂| ≤ L * |u₁ - u₂|)
    {ℱ₀ : Set (α → ℝ)} (hsym : (-·) '' ℱ₀ = ℱ₀) (hne : ℱ₀.Nonempty) (x : κ → α)
    (hbdd : ∃ C, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity (affineActivationClass (ι := ι) σ a b ℱ₀) x ≤
      L * (a / √(Fintype.card κ : ℝ) + b * empiricalRademacherComplexity ℱ₀ x) := by
  rw [affineActivationClass_eq_image_id (ι := ι)]
  have hcomp := empiricalRademacherComplexity_comp_lipschitz_le
    (bdd_affineActivationClass_id (ι := ι) a b hbdd) hL σ hσ
  have hid := empiricalRademacherComplexity_affine_id_le_abs (ι := ι) ha hb hne x hbdd
  rw [absEmpiricalRademacherComplexity_eq_of_neg_eq hsym x] at hid
  exact hcomp.trans (mul_le_mul_of_nonneg_left hid hL)

end AffineProgression

/-! ### 3. McDiarmid Concentration and One-Sided Empirical-Rademacher PAC Bound -/
section EmpiricalRademacherPAC

private lemma abs_csSup_image_sub_le_aux {β : Type*} {s : Set β} {u v : β → ℝ} {d : ℝ}
    (hd : 0 ≤ d) (hu : BddAbove (u '' s)) (hv : BddAbove (v '' s))
    (huv : ∀ b ∈ s, |u b - v b| ≤ d) : |sSup (u '' s) - sSup (v '' s)| ≤ d := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · simpa using hd
  · refine abs_sub_le_iff.mpr ⟨?_, ?_⟩
    · refine sub_le_iff_le_add.mpr (csSup_le (hne.image u) fun _ ⟨b, hb, hEq⟩ ↦ hEq ▸ ?_)
      linarith [(abs_sub_le_iff.mp (huv b hb)).1, le_csSup hv (mem_image_of_mem v hb)]
    · refine sub_le_iff_le_add.mpr (csSup_le (hne.image v) fun _ ⟨b, hb, hEq⟩ ↦ hEq ▸ ?_)
      linarith [(abs_sub_le_iff.mp (huv b hb)).2, le_csSup hu (mem_image_of_mem u hb)]

/-- Single-coordinate Lipschitz stability of `empiricalRademacherComplexity`: changing sample
coordinate $i \in \kappa$ changes $\widehat{\mathfrak{R}}_x(\mathcal{G})$ by at most
$c / |\kappa|$ whenever $\mathcal{G}$ is uniformly bounded and has pairwise oscillation at most
$c \ge 0$. -/
theorem abs_empiricalRademacherComplexity_sub_le_of_coord {α κ : Type*} [Fintype κ]
    {𝒢 : Set (α → ℝ)} (hbdd : ∃ M, ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂, |g z₁ - g z₂| ≤ c) {i : κ} {x x' : κ → α}
    (hxx' : ∀ l, l ≠ i → x l = x' l) :
    |empiricalRademacherComplexity 𝒢 x - empiricalRademacherComplexity 𝒢 x'| ≤
      c / (Fintype.card κ : ℝ) := by
  let _ := Classical.decEq κ
  obtain ⟨M₀, hM₀⟩ := hbdd
  let M : ℝ := max M₀ 0
  have hM_nn : 0 ≤ M := le_max_right _ _
  let rad : (κ → α) → (κ → ℤˣ) → (α → ℝ) → ℝ :=
    fun y ε g ↦ (Fintype.card κ : ℝ)⁻¹ * ∑ j : κ, ((ε j : ℤ) : ℝ) * g (y j)
  have hbd : ∀ (y : κ → α) (ε : κ → ℤˣ), BddAbove (rad y ε '' 𝒢) := fun y ε ↦
    ⟨M, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
      (abs_rad_vec_le hM_nn (fun j ↦ (hM₀ g hg (y j)).trans (le_max_left _ _)) ε)⟩
  have hpt : ∀ ε : κ → ℤˣ,
      |sSup (rad x ε '' 𝒢) - sSup (rad x' ε '' 𝒢)| ≤ c / (Fintype.card κ : ℝ) := fun ε ↦ by
    refine abs_csSup_image_sub_le_aux (div_nonneg hc (Nat.cast_nonneg _))
      (hbd x ε) (hbd x' ε) fun g hg ↦ ?_
    dsimp only [rad]
    rw [← mul_sub, ← Finset.sum_sub_distrib,
      Finset.sum_eq_single i (fun l _ hli ↦ by rw [hxx' l hli, sub_self]) (by simp),
      ← mul_sub, abs_mul, abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)), abs_mul,
      abs_unit_cast, one_mul, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (hosc g hg (x i) (x' i)) (inv_nonneg.mpr (Nat.cast_nonneg _))
  rw [empiricalRademacherComplexity_def, empiricalRademacherComplexity_def,
    ← Finset.expect_sub_distrib, Fintype.expect_eq_sum_div_card, abs_div,
    abs_of_nonneg (a := (Fintype.card (κ → ℤˣ) : ℝ)) (Nat.cast_nonneg _)]
  calc |∑ ε : κ → ℤˣ, (sSup (rad x ε '' 𝒢) - sSup (rad x' ε '' 𝒢))| /
        (Fintype.card (κ → ℤˣ) : ℝ)
      ≤ (∑ ε : κ → ℤˣ, |sSup (rad x ε '' 𝒢) - sSup (rad x' ε '' 𝒢)|) /
          (Fintype.card (κ → ℤˣ) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)
    _ ≤ (∑ _ε : κ → ℤˣ, c / (Fintype.card κ : ℝ)) / (Fintype.card (κ → ℤˣ) : ℝ) :=
        div_le_div_of_nonneg_right (Finset.sum_le_sum fun ε _ ↦ hpt ε) (Nat.cast_nonneg _)
    _ = c / (Fintype.card κ : ℝ) := by simp

private lemma sum_rad_var_proxy_eq (κ : Type*) [Fintype κ] [Nonempty κ] {c : ℝ} (hc : 0 ≤ c) :
    (∑ _ : κ, (c / (Fintype.card κ : ℝ)).toNNReal ^ 2 / 4) =
      c.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0)) := by
  have hne : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ext
  push_cast
  rw [Real.coe_toNNReal _ (div_nonneg hc (Nat.cast_nonneg _)), Real.coe_toNNReal _ hc]
  field_simp

private lemma rad_osc_exponent_eq (κ : Type*) [Fintype κ] [Nonempty κ] {c t : ℝ} (hc : 0 < c) :
    -t ^ 2 / (2 * ((c.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0)) : ℝ≥0) : ℝ)) =
      -2 * (Fintype.card κ : ℝ) * t ^ 2 / c ^ 2 := by
  have hcard : (Fintype.card κ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_ne : c ≠ 0 := hc.ne'
  push_cast
  rw [Real.coe_toNNReal _ hc.le]
  field_simp
  ring

/-- McDiarmid sub-Gaussian MGF bound for `empiricalRademacherComplexity 𝒢 x -
populationRademacherComplexity κ P 𝒢` with variance proxy $c^2 / (4 |\kappa|)$ on countable
measurable classes with pairwise oscillation at most $c \ge 0$. -/
theorem hasSubgaussianMGF_empiricalRademacherComplexity_sub_population {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {𝒢 : Set (α → ℝ)} (hcount : 𝒢.Countable) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    (hbdd : ∃ M, ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M) {c : ℝ} (hc : 0 ≤ c)
    (hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂, |g z₁ - g z₂| ≤ c) :
    HasSubgaussianMGF
      (fun x : κ → α ↦ empiricalRademacherComplexity 𝒢 x - populationRademacherComplexity κ P 𝒢)
      (c.toNNReal ^ 2 / (4 * (Fintype.card κ : ℝ≥0))) (Measure.pi fun _ : κ ↦ P) := by
  simp_rw [populationRademacherComplexity_def]
  exact sum_rad_var_proxy_eq κ hc ▸
    TauCeti.Probability.hasSubgaussianMGF_of_bounded_differences (fun _ : κ ↦ P)
      (empiricalRademacherComplexity 𝒢) (measurable_empiricalRademacherComplexity hcount hmeas)
      (fun _ ↦ c / (Fintype.card κ : ℝ))
      (fun _ _ _ hxx' ↦ abs_empiricalRademacherComplexity_sub_le_of_coord hbdd hc hosc hxx')

/-- Lower McDiarmid tail bound for `empiricalRademacherComplexity` on pointwise-separable classes:
$\mathbb{P}(\mathfrak{R}_\kappa(\mathcal{G}) - \widehat{\mathfrak{R}}_x(\mathcal{G}) \ge t) \le
\exp(-2 |\kappa| t^2 / c^2)$ for $c > 0$ and $t \ge 0$. -/
theorem measureReal_population_sub_empiricalRademacherComplexity_ge_le {α κ : Type*}
    [MeasurableSpace α] [Fintype κ] [Nonempty κ] (P : Measure α) [IsProbabilityMeasure P]
    {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢) (hmeas : ∀ g ∈ 𝒢, Measurable g)
    {M : ℝ} (hbdd : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ M) {c : ℝ} (hc : 0 < c)
    (hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂, |g z₁ - g z₂| ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    (Measure.pi fun _ : κ ↦ P).real
        {x : κ → α |
          t ≤ populationRademacherComplexity κ P 𝒢 - empiricalRademacherComplexity 𝒢 x} ≤
      Real.exp (-2 * (Fintype.card κ : ℝ) * t ^ 2 / c ^ 2) := by
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := hsep
  have hsubg := (hasSubgaussianMGF_empiricalRademacherComplexity_sub_population (κ := κ) P hcnt
    (fun g hg ↦ hmeas g (hsub hg)) ⟨M, fun g hg ↦ hbdd g (hsub hg)⟩ hc.le
    (fun g hg ↦ hosc g (hsub hg))).neg
  have htail := rad_osc_exponent_eq κ hc ▸ hsubg.measure_ge_le ht
  have hpop := populationRademacherComplexity_eq_of_pointwiseDense P κ hsub hbdd hlim
  have hemp := empiricalRademacherComplexity_eq_of_pointwiseDense (κ := κ) hsub hbdd hlim
  have heq_set : {x : κ → α |
        t ≤ populationRademacherComplexity κ P 𝒢 - empiricalRademacherComplexity 𝒢 x} =
      {x : κ → α |
        t ≤ -(empiricalRademacherComplexity 𝒢₀ x - populationRademacherComplexity κ P 𝒢₀)} := by
    ext x
    simp only [Set.mem_ofPred_eq, hpop, hemp x, neg_sub]
  rwa [heq_set]

/-- One-sided empirical-Rademacher PAC generalization bound: for a pointwise-separable measurable
class $\mathcal{G}$ taking values in $[0, c]$ ($c \ge 0$), sample size $n \ge 1$, and confidence
parameter $\delta \in (0, 1]$, with probability at least $1 - \delta$ over $x \sim P^{\otimes n}$,
every $g \in \mathcal{G}$ satisfies
$\int g\,\mathrm{d}P - \hat{P}_x g \le 2 \widehat{\mathfrak{R}}_x(\mathcal{G}) +
3 c \sqrt{\log(2 / \delta) / (2 n)}$. -/
theorem measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge
    {α : Type*} [MeasurableSpace α] (P : Measure α) [IsProbabilityMeasure P] {n : ℕ}
    (hn : 0 < n) {𝒢 : Set (α → ℝ)} (hsep : HasCountablePointwiseDense 𝒢)
    (hmeas : ∀ g ∈ 𝒢, Measurable g) {c : ℝ} (hc : 0 ≤ c)
    (hbdd : ∀ g ∈ 𝒢, ∀ z, g z ∈ Set.Icc 0 c) {δ : ℝ} (hδ : 0 < δ) (hδ1 : δ ≤ 1) :
    1 - δ ≤ (Measure.pi fun _ : Fin n ↦ P).real
      {x : Fin n → α | ∀ g ∈ 𝒢, (∫ z, g z ∂P) - empiricalExpectation x g ≤
        2 * empiricalRademacherComplexity 𝒢 x +
          3 * c * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
  let Pn : Measure (Fin n → α) := Measure.pi fun _ : Fin n ↦ P
  have : Nonempty (Fin n) := Fin.pos_iff_nonempty.mp hn
  rcases 𝒢.eq_empty_or_nonempty with rfl | hne
  · have huniv : {x : Fin n → α | ∀ g ∈ (∅ : Set (α → ℝ)),
        (∫ z, g z ∂P) - empiricalExpectation x g ≤
          2 * empiricalRademacherComplexity ∅ x +
            3 * c * √(Real.log (2 / δ) / (2 * (n : ℝ)))} = Set.univ := by ext; simp
    rw [huniv, probReal_univ]; linarith
  rcases eq_or_lt_of_le hc with rfl | hc_pos
  · have hg0 : ∀ g ∈ 𝒢, g = 0 := fun g hg ↦
      funext fun z ↦ le_antisymm (hbdd g hg z).2 (hbdd g hg z).1
    have hrad_nn : ∀ x : Fin n → α, 0 ≤ empiricalRademacherComplexity 𝒢 x := fun x ↦
      empiricalRademacherComplexity_nonneg ⟨0, fun g hg i ↦ by rw [hg0 g hg]; simp⟩
    have huniv : {x : Fin n → α | ∀ g ∈ 𝒢, (∫ z, g z ∂P) - empiricalExpectation x g ≤
        2 * empiricalRademacherComplexity 𝒢 x +
          3 * 0 * √(Real.log (2 / δ) / (2 * (n : ℝ)))} = Set.univ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, mul_zero, zero_mul, add_zero]
      intro g hg
      rw [hg0 g hg]
      simpa using mul_nonneg zero_le_two (hrad_nn x)
    rw [huniv, probReal_univ]; linarith
  have habs : ∀ g ∈ 𝒢, ∀ z, |g z| ≤ c := fun g hg z ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg z).1], (hbdd g hg z).2⟩
  have hosc : ∀ g ∈ 𝒢, ∀ z₁ z₂, |g z₁ - g z₂| ≤ c := fun g hg z₁ z₂ ↦
    abs_le.mpr ⟨by linarith [(hbdd g hg z₁).1, (hbdd g hg z₂).2],
      by linarith [(hbdd g hg z₁).2, (hbdd g hg z₂).1]⟩
  obtain ⟨𝒢₀, hsub, hcnt, hlim⟩ := id hsep
  let ℋ : Set (α → ℝ) := (-·) '' 𝒢
  let ℋ₀ : Set (α → ℝ) := (-·) '' 𝒢₀
  have hℋ_sub : ℋ₀ ⊆ ℋ := Set.image_mono hsub
  have hℋ₀_cnt : ℋ₀.Countable := hcnt.image _
  have hℋ_meas : ∀ h ∈ ℋ, Measurable h := by
    rintro _ ⟨g, hg, rfl⟩; exact (hmeas g hg).neg
  have hℋ_abs : ∀ h ∈ ℋ, ∀ z, |h z| ≤ c := by
    rintro _ ⟨g, hg, rfl⟩ z; simpa using habs g hg z
  have hℋ_osc : ∀ h ∈ ℋ, ∀ z₁ z₂, |h z₁ - h z₂| ≤ c := by
    rintro _ ⟨g, hg, rfl⟩ z₁ z₂
    calc |(-g) z₁ - (-g) z₂| = |g z₁ - g z₂| := by
          simp only [Pi.neg_apply]; rw [← abs_neg]; ring_nf
      _ ≤ c := hosc g hg z₁ z₂
  have hℋ_int : ∀ h ∈ ℋ, Integrable h P := fun h hh ↦
    Integrable.of_bound (hℋ_meas h hh).aestronglyMeasurable c
      (ae_of_all P fun z ↦ (Real.norm_eq_abs _).trans_le (hℋ_abs h hh z))
  have hℋ_dense : ∀ h ∈ ℋ, ∃ u : ℕ → α → ℝ,
      (∀ k, u k ∈ ℋ₀) ∧ ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (h z)) := by
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨u, hu_mem, hu_tend⟩ := hlim g hg
    exact ⟨fun k ↦ -u k, fun k ↦ mem_image_of_mem _ (hu_mem k), fun z ↦ (hu_tend z).neg⟩
  let t : ℝ := c * √(Real.log (2 / δ) / (2 * (n : ℝ)))
  have h2δ_ge : 1 ≤ 2 / δ := (one_le_div hδ).mpr (by linarith)
  have hlog_nn : 0 ≤ Real.log (2 / δ) := Real.log_nonneg h2δ_ge
  have ht_nn : 0 ≤ t := mul_nonneg hc_pos.le (Real.sqrt_nonneg _)
  have hexp_eq : Real.exp (-2 * (n : ℝ) * t ^ 2 / c ^ 2) = δ / 2 := by
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
    have hc_ne : c ≠ 0 := hc_pos.ne'
    have harg : -2 * (n : ℝ) * t ^ 2 / c ^ 2 = -Real.log (2 / δ) := by
      dsimp only [t]
      rw [mul_pow, Real.sq_sqrt (div_nonneg hlog_nn (by positivity))]
      field_simp
    rw [harg, Real.exp_neg, Real.exp_log (div_pos zero_lt_two hδ)]
    field_simp
  let B₁ : Set (Fin n → α) :=
    {x | t ≤ empiricalSupExcess P ℋ₀ x - ∫ y, empiricalSupExcess P ℋ₀ y ∂Pn}
  let B₂ : Set (Fin n → α) :=
    {x | t ≤ populationRademacherComplexity (Fin n) P 𝒢 - empiricalRademacherComplexity 𝒢 x}
  have hB₁_le : Pn.real B₁ ≤ δ / 2 := by
    have hmc := measureReal_empiricalSupExcess_sub_ge_le_of_osc (κ := Fin n) P hℋ₀_cnt
      (fun h hh ↦ hℋ_meas h (hℋ_sub hh)) (fun h hh ↦ hℋ_int h (hℋ_sub hh)) hc_pos
      (fun h hh ↦ hℋ_osc h (hℋ_sub hh)) ht_nn
    exact hmc.trans_eq ((by simp [Fintype.card_fin] :
      Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / c ^ 2) =
        Real.exp (-2 * (n : ℝ) * t ^ 2 / c ^ 2)).trans hexp_eq)
  have hB₂_le : Pn.real B₂ ≤ δ / 2 := by
    have hmc := measureReal_population_sub_empiricalRademacherComplexity_ge_le (κ := Fin n) P
      hsep hmeas habs hc_pos hosc ht_nn
    exact hmc.trans_eq ((by simp [Fintype.card_fin] :
      Real.exp (-2 * (Fintype.card (Fin n) : ℝ) * t ^ 2 / c ^ 2) =
        Real.exp (-2 * (n : ℝ) * t ^ 2 / c ^ 2)).trans hexp_eq)
  have hsym_int : ∫ y, empiricalSupExcess P ℋ₀ y ∂Pn ≤
      2 * populationRademacherComplexity (Fin n) P 𝒢 := by
    have hle := integral_empiricalSupExcess_le_two_mul_of_bdd (κ := Fin n) P hℋ₀_cnt
      (fun h hh ↦ hℋ_meas h (hℋ_sub hh)) hc_pos.le (fun h hh ↦ hℋ_abs h (hℋ_sub hh))
    have hpop_neg : populationRademacherComplexity (Fin n) P ℋ₀ =
        populationRademacherComplexity (Fin n) P 𝒢₀ := by
      simp_rw [populationRademacherComplexity_def, ℋ₀, empiricalRademacherComplexity_neg]
    have hpop_dense :=
      populationRademacherComplexity_eq_of_pointwiseDense P (Fin n) hsub habs hlim
    rwa [hpop_neg, ← hpop_dense] at hle
  have hexcess_eq := empiricalSupExcess_eq_of_pointwiseDense (κ := Fin n) P
    hℋ_sub hℋ_meas hℋ_abs hℋ_dense
  let G : Set (Fin n → α) :=
    {x : Fin n → α | ∀ g ∈ 𝒢, (∫ z, g z ∂P) - empiricalExpectation x g ≤
      2 * empiricalRademacherComplexity 𝒢 x + 3 * t}
  have huniv : Set.univ ⊆ G ∪ (B₁ ∪ B₂) := fun x _ ↦ by
    by_cases hx₁ : x ∈ B₁
    · exact Or.inr (Or.inl hx₁)
    by_cases hx₂ : x ∈ B₂
    · exact Or.inr (Or.inr hx₂)
    refine Or.inl fun g hg ↦ ?_
    have hnot₁ : empiricalSupExcess P ℋ₀ x - ∫ y, empiricalSupExcess P ℋ₀ y ∂Pn < t :=
      lt_of_not_ge hx₁
    have hnot₂ : populationRademacherComplexity (Fin n) P 𝒢 -
        empiricalRademacherComplexity 𝒢 x < t := lt_of_not_ge hx₂
    have hmem_neg : -g ∈ ℋ := mem_image_of_mem _ hg
    have hle_sup : (∫ z, g z ∂P) - empiricalExpectation x g ≤ empiricalSupExcess P ℋ x := by
      have heq_val : (∫ z, g z ∂P) - empiricalExpectation x g =
          empiricalExpectation x (-g) - ∫ z, (-g) z ∂P := by
        change (∫ z, g z ∂P) - empiricalExpectation x g =
          empiricalExpectation x (fun z ↦ -g z) - ∫ z, -g z ∂P
        rw [empiricalExpectation_neg, integral_neg]; ring
      rw [heq_val]
      exact le_empiricalSupExcess
        (bddAbove_empiricalSupExcess_of_osc P hℋ_int hℋ_osc x) hmem_neg
    rw [hexcess_eq x] at hle_sup
    linarith
  have hB_le : Pn.real (B₁ ∪ B₂) ≤ δ :=
    (measureReal_union_le B₁ B₂).trans (by linarith)
  have hprob : 1 ≤ Pn.real G + Pn.real (B₁ ∪ B₂) :=
    (probReal_univ (μ := Pn)).symm.le.trans
      ((measureReal_mono huniv).trans (measureReal_union_le G (B₁ ∪ B₂)))
  change 1 - δ ≤ Pn.real
    {x : Fin n → α | ∀ g ∈ 𝒢, (∫ z, g z ∂P) - empiricalExpectation x g ≤
      2 * empiricalRademacherComplexity 𝒢 x + 3 * c * √(Real.log (2 / δ) / (2 * (n : ℝ)))}
  have hG_eq : G = {x : Fin n → α | ∀ g ∈ 𝒢, (∫ z, g z ∂P) - empiricalExpectation x g ≤
      2 * empiricalRademacherComplexity 𝒢 x +
        3 * c * √(Real.log (2 / δ) / (2 * (n : ℝ)))} := by
    ext x; simp only [G, t, mul_assoc]
  rw [← hG_eq]
  linarith

end EmpiricalRademacherPAC

/-! ### 4. Truncated Empirical-$L^2$ Dudley Entropy Integral Bounds -/
section EmpiricalL2Dudley

private lemma empiricalL2Dist_le_pi_dist {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    (f g : α → ℝ) :
    empiricalL2Dist x f g ≤ dist (fun i : Fin n ↦ f (x i)) (fun i : Fin n ↦ g (x i)) := by
  let d : ℝ := dist (fun i : Fin n ↦ f (x i)) (fun i : Fin n ↦ g (x i))
  have hd_nn : 0 ≤ d := dist_nonneg
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  refine Real.sqrt_le_iff.mpr ⟨hd_nn, ?_⟩
  calc ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, (f (x i) - g (x i)) ^ 2
      ≤ ((n : ℕ) : ℝ)⁻¹ * ∑ _i : Fin n, d ^ 2 := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ ?_) (inv_nonneg.mpr hpos.le)
        have hi : |f (x i) - g (x i)| ≤ d := by
          rw [← Real.dist_eq]
          exact dist_le_pi_dist (fun j ↦ f (x j)) (fun j ↦ g (x j)) i
        exact (sq_abs _).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hi 2)
    _ = d ^ 2 := by simp [hpos.ne']

private lemma pi_dist_zero_le_of_empiricalL2Dist_le {α : Type*} {n : ℕ} (x : Fin n → α)
    {g : α → ℝ} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (hg : empiricalL2Dist x g 0 ≤ γ₀) :
    dist (fun i : Fin n ↦ g (x i)) 0 ≤ √(n : ℝ) * γ₀ := by
  refine (dist_pi_le_iff (by positivity : 0 ≤ √(n : ℝ) * γ₀)).mpr fun i ↦ ?_
  rw [Pi.zero_apply, Real.dist_0_eq_abs]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Fin.elim0 i
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hsq_le : (g (x i)) ^ 2 ≤ (√(n : ℝ) * γ₀) ^ 2 := by
    have hsingle : (g (x i)) ^ 2 ≤ ∑ j : Fin n, (g (x j) - 0) ^ 2 := by
      simpa using Finset.single_le_sum (f := fun j : Fin n ↦ (g (x j) - 0) ^ 2)
        (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
    have hsum : ∑ j : Fin n, (g (x j) - 0) ^ 2 ≤ (n : ℝ) * γ₀ ^ 2 := by
      have hsq := empiricalL2Dist_sq x g 0
      rw [empiricalExpectation_def, Fintype.card_fin] at hsq
      have h1 : (empiricalL2Dist x g 0) ^ 2 ≤ γ₀ ^ 2 :=
        pow_le_pow_left₀ (empiricalL2Dist_nonneg x g 0) hg 2
      rw [hsq] at h1
      exact (inv_mul_le_iff₀ hpos).mp h1
    calc (g (x i)) ^ 2 ≤ (n : ℝ) * γ₀ ^ 2 := hsingle.trans hsum
      _ = (√(n : ℝ) * γ₀) ^ 2 := by rw [mul_pow, Real.sq_sqrt hpos.le]
  exact (Real.sqrt_sq_eq_abs (g (x i))).symm.trans_le
    ((Real.sqrt_le_sqrt hsq_le).trans_eq (Real.sqrt_sq (by positivity)))

/-- Every empirical-$L^2$-bounded function class $\mathcal{G} \subseteq \mathbb{R}^\alpha$ has
finite internal covering number $N(\beta, \mathcal{G}, d_{2, x}) < \infty$ in `EmpiricalL2 x` at
every positive scale $\beta > 0$. -/
theorem coveringNumber_toEmpiricalL2_lt_top {α : Type*} {n : ℕ} (hn : 0 < n)
    (x : Fin n → α) {𝒢 : Set (α → ℝ)} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀) {β : ℝ≥0} (hβ : 0 < β) :
    Metric.coveringNumber β (toEmpiricalL2 x '' 𝒢) < ⊤ := by
  let ψ : (α → ℝ) → (Fin n → ℝ) := fun g i ↦ g (x i)
  have hsub_ball : ψ '' 𝒢 ⊆ Metric.closedBall (0 : Fin n → ℝ) (√(n : ℝ) * γ₀) := by
    rintro _ ⟨g, hg, rfl⟩
    exact Metric.mem_closedBall.mpr (pi_dist_zero_le_of_empiricalL2Dist_le x hγ₀ (hrad g hg))
  have htb : TotallyBounded (ψ '' 𝒢) :=
    (isCompact_closedBall (0 : Fin n → ℝ) (√(n : ℝ) * γ₀)).totallyBounded.subset hsub_ball
  have hβ_pos : (0 : ℝ≥0∞) < (β : ℝ≥0∞) := ENNReal.coe_pos.mpr hβ
  obtain ⟨W, hW_sub, hW_fin, hW_cov⟩ := EMetric.totallyBounded_iff'.mp htb (β : ℝ≥0∞) hβ_pos
  choose liftG hlift_mem hlift_eq using fun w : W ↦ hW_sub w.property
  let C : Set (EmpiricalL2 x) := Set.range fun w : W ↦ toEmpiricalL2 x (liftG w)
  have hC_sub : C ⊆ toEmpiricalL2 x '' 𝒢 := by
    rintro _ ⟨w, rfl⟩
    exact mem_image_of_mem _ (hlift_mem w)
  have : Finite W := hW_fin.to_subtype
  have hC_fin : C.Finite := Set.finite_range _
  have hC_cov : Metric.IsCover β (toEmpiricalL2 x '' 𝒢) C := by
    refine Metric.isCover_iff_subset_iUnion_closedBall.mpr ?_
    rintro _ ⟨g, hg, rfl⟩
    obtain ⟨w, hwW, hgw⟩ := Set.mem_iUnion₂.mp (hW_cov (mem_image_of_mem ψ hg))
    refine Set.mem_iUnion₂.mpr ⟨toEmpiricalL2 x (liftG ⟨w, hwW⟩), ⟨⟨w, hwW⟩, rfl⟩, ?_⟩
    rw [Metric.mem_closedBall, dist_toEmpiricalL2]
    have hdist_w : dist (ψ g) w ≤ (β : ℝ) := by
      rw [Metric.mem_eball, eDist_nnDist] at hgw
      exact NNReal.coe_le_coe.mpr (ENNReal.coe_le_coe.mp hgw.le)
    refine (empiricalL2Dist_le_pi_dist hn x g (liftG ⟨w, hwW⟩)).trans ?_
    change dist (ψ g) (ψ (liftG ⟨w, hwW⟩)) ≤ (β : ℝ)
    rwa [hlift_eq ⟨w, hwW⟩]
  exact (Metric.IsCover.coveringNumber_le_encard hC_sub hC_cov).trans_lt
    (Set.encard_lt_top_iff.mpr hC_fin)

private lemma abs_rad_le_empiricalL2Dist {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    (g : α → ℝ) (σ : Fin n → ℤˣ) :
    |((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * g (x i)| ≤ empiricalL2Dist x g 0 := by
  have hpos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have habs_le : |((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * g (x i)| ≤
      ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, |g (x i)| := by
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le)]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
    refine (Finset.abs_sum_le_sum_abs _ _).trans_eq (Finset.sum_congr rfl fun i _ ↦ ?_)
    rw [abs_mul, abs_unit_cast, one_mul]
  refine habs_le.trans ?_
  rw [empiricalL2Dist_def, empiricalExpectation_def, Fintype.card_fin]
  simp only [Pi.zero_apply, sub_zero]
  refine Real.le_sqrt_of_sq_le ?_
  have hcs : (∑ i : Fin n, |g (x i)| * (1 : ℝ)) ^ 2 ≤
      (∑ i : Fin n, |g (x i)| ^ 2) * (∑ _i : Fin n, (1 : ℝ) ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ |g (x i)|) (fun _ ↦ (1 : ℝ))
  simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul] at hcs
  calc (((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, |g (x i)|) ^ 2
      = ((n : ℝ)⁻¹) ^ 2 * (∑ i : Fin n, |g (x i)|) ^ 2 := mul_pow _ _ 2
    _ ≤ ((n : ℝ)⁻¹) ^ 2 * ((∑ i : Fin n, (g (x i)) ^ 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
    _ = ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, (g (x i)) ^ 2 := by
        have hne : (n : ℝ) ≠ 0 := hpos.ne'
        field_simp

private lemma expect_sup'_finset_pair_l2_le {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {P : Finset ((α → ℝ) × (α → ℝ))} (hP : P.Nonempty) {r : ℝ} (hr : 0 ≤ r)
    (hdist : ∀ p ∈ P, empiricalL2Dist x p.1 p.2 ≤ r) :
    (𝔼 σ : Fin n → ℤˣ, P.sup' hP
      (fun p ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i)))) ≤
      r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) := by
  let _ := Classical.decEq (Fin n → ℝ)
  let A : Finset (Fin n → ℝ) := P.image (fun p i ↦ p.1 (x i) - p.2 (x i))
  have hA : A.Nonempty := hP.image _
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hR : ∀ a ∈ A, √(∑ i, (a i) ^ 2) ≤ r * √(n : ℝ) := fun a ha ↦ by
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp ha
    have hsq := empiricalL2Dist_sq x p.1 p.2
    rw [empiricalExpectation_def, Fintype.card_fin] at hsq
    have hsum : ∑ i : Fin n, (p.1 (x i) - p.2 (x i)) ^ 2 ≤ (n : ℝ) * r ^ 2 := by
      have h1 : (empiricalL2Dist x p.1 p.2) ^ 2 ≤ r ^ 2 :=
        pow_le_pow_left₀ (empiricalL2Dist_nonneg x p.1 p.2) (hdist p hp) 2
      rw [hsq] at h1
      exact (inv_mul_le_iff₀ hn_pos).mp h1
    exact (Real.sqrt_le_sqrt hsum).trans_eq
      (by rw [Real.sqrt_mul hn_pos.le, Real.sqrt_sq hr, mul_comm])
  have hmass := expect_sup'_sum_rademacher_le hA (by positivity : 0 ≤ r * √(n : ℝ)) hR
  have hlog : Real.log (A.card : ℝ) ≤ Real.log (P.card : ℝ) :=
    Real.log_le_log (Nat.cast_pos.mpr hA.card_pos) (Nat.cast_le.mpr Finset.card_image_le)
  have hsup_eq : ∀ σ : Fin n → ℤˣ,
      P.sup' hP (fun p ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i))) =
        ((n : ℕ) : ℝ)⁻¹ * A.sup' hA (fun a ↦ ∑ i, ((σ i : ℤ) : ℝ) * a i) := fun σ ↦ by
    rw [← Finset.mul₀_sup' (inv_nonneg.mpr hn_pos.le) _ P hP, Finset.sup'_image]; rfl
  simp_rw [hsup_eq, ← Finset.mul_expect]
  have hinv_sqrt : (n : ℝ)⁻¹ * √(n : ℝ) = (√(n : ℝ))⁻¹ := by
    field_simp; exact Real.sq_sqrt hn_pos.le
  calc ((n : ℕ) : ℝ)⁻¹ * 𝔼 σ : Fin n → ℤˣ, A.sup' hA (fun a ↦ ∑ i, ((σ i : ℤ) : ℝ) * a i)
      ≤ ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (A.card : ℝ))) :=
        mul_le_mul_of_nonneg_left hmass (inv_nonneg.mpr hn_pos.le)
    _ ≤ ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (P.card : ℝ))) := by gcongr
    _ = r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) := by
        rw [show ((n : ℕ) : ℝ)⁻¹ * (r * √(n : ℝ) * √(2 * Real.log (P.card : ℝ))) =
          ((n : ℝ)⁻¹ * √(n : ℝ)) * r * √(2 * Real.log (P.card : ℝ)) by ring, hinv_sqrt]; ring

private lemma dyadic_l2_chain_step {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {S : Finset (α → ℝ)} (hS : S.Nonempty) {C₀ C₁ : Finset (α → ℝ)}
    {π₀ π₁ : (α → ℝ) → (α → ℝ)} (hπ₀_mem : ∀ f ∈ S, π₀ f ∈ C₀)
    (hπ₁_mem : ∀ f ∈ S, π₁ f ∈ C₁) {r : ℝ} (hr : 0 ≤ r)
    (hlink : ∀ f ∈ S, empiricalL2Dist x (π₀ f) (π₁ f) ≤ 3 * r)
    {Nbound : ℝ} (hN_ge : 1 ≤ Nbound) (hC₀ : (C₀.card : ℝ) ≤ Nbound)
    (hC₁ : (C₁.card : ℝ) ≤ Nbound) :
    (𝔼 σ : Fin n → ℤˣ, S.sup' hS
      (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (π₀ f (x i) - π₁ f (x i)))) ≤
      6 / √(n : ℝ) * (r * √(Real.log Nbound)) := by
  let _ := Classical.decEq ((α → ℝ) × (α → ℝ))
  let _ := Classical.decEq (α → ℝ)
  let P : Finset ((α → ℝ) × (α → ℝ)) := S.image (fun f ↦ (π₀ f, π₁ f))
  have hP : P.Nonempty := hS.image _
  have hP_sub : P ⊆ C₀ ×ˢ C₁ := by
    rintro p hp; obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.mem_product.mpr ⟨hπ₀_mem f hf, hπ₁_mem f hf⟩
  have hP_card : (P.card : ℝ) ≤ Nbound ^ 2 :=
    (Nat.cast_le.mpr (Finset.card_le_card hP_sub)).trans <| by
      rw [Finset.card_product, Nat.cast_mul, sq]
      exact mul_le_mul hC₀ hC₁ (Nat.cast_nonneg _) (by positivity)
  let evalP : (α → ℝ) × (α → ℝ) → (Fin n → ℤˣ) → ℝ :=
    fun p σ ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (p.1 (x i) - p.2 (x i))
  have hmass := expect_sup'_finset_pair_l2_le hn x hP (by positivity : 0 ≤ 3 * r) fun p hp ↦ by
    obtain ⟨f, hf, rfl⟩ := Finset.mem_image.mp hp; exact hlink f hf
  have hlog : Real.log (P.card : ℝ) ≤ 2 * Real.log Nbound :=
    (Real.log_le_log (Nat.cast_pos.mpr hP.card_pos) hP_card).trans_eq
      (by rw [Real.log_pow]; norm_num)
  calc (𝔼 σ : Fin n → ℤˣ, S.sup' hS
        (fun f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * (π₀ f (x i) - π₁ f (x i))))
      ≤ 3 * r * √(2 * Real.log (P.card : ℝ)) / √(n : ℝ) :=
        (Finset.expect_le_expect fun σ _ ↦ Finset.sup'_le hS _ fun f hf ↦
          Finset.le_sup' (s := P) (fun p ↦ evalP p σ) (Finset.mem_image_of_mem _ hf)).trans hmass
    _ ≤ 3 * r * √(2 * (2 * Real.log Nbound)) / √(n : ℝ) := by gcongr
    _ = 6 / √(n : ℝ) * (r * √(Real.log Nbound)) := by
        rw [show 2 * (2 * Real.log Nbound) = 2 ^ 2 * Real.log Nbound by ring,
          Real.sqrt_mul (sq_nonneg 2), Real.sqrt_sq zero_le_two]; ring

private lemma exists_finset_l2_net {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {𝒢 : Set (α → ℝ)} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {r : ℝ} (hr : 0 < r) :
    ∃ (C : Finset (α → ℝ)) (π : (α → ℝ) → (α → ℝ)),
      (C.card : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal r) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ∧
      ∀ g ∈ 𝒢, π g ∈ C ∧ empiricalL2Dist x g (π g) ≤ r := by
  classical
  let r_nn : ℝ≥0 := Real.toNNReal r
  have hr_nn_pos : 0 < r_nn := Real.toNNReal_pos.mpr hr
  have hlt_top := coveringNumber_toEmpiricalL2_lt_top hn x hγ₀ hrad hr_nn_pos
  let A : Set (EmpiricalL2 x) := toEmpiricalL2 x '' 𝒢
  let M : Finset (EmpiricalL2 x) := (Metric.finite_minimalCover (ε := r_nn) (A := A)).toFinset
  have hM_coe : (M : Set (EmpiricalL2 x)) = Metric.minimalCover r_nn A := Set.Finite.coe_toFinset _
  have hM_sub : (M : Set (EmpiricalL2 x)) ⊆ A := hM_coe.trans_subset Metric.minimalCover_subset
  have hM_cov : Metric.IsCover r_nn A (M : Set (EmpiricalL2 x)) :=
    hM_coe ▸ Metric.isCover_minimalCover hlt_top.ne
  have hM_card : M.card = (Metric.coveringNumber r_nn A).toNat := by
    have henc := Metric.encard_minimalCover hlt_top.ne
    rw [← hM_coe, Set.encard_coe_eq_coe_finsetCard] at henc
    exact (ENat.toNat_natCast M.card).symm.trans (congrArg ENat.toNat henc)
  let lift : EmpiricalL2 x → (α → ℝ) := fun u ↦
    if hu : u ∈ A then Classical.choose hu else 0
  have hlift : ∀ u ∈ M, lift u ∈ 𝒢 ∧ toEmpiricalL2 x (lift u) = u := fun u hu ↦ by
    have huA : u ∈ A := hM_sub (Finset.mem_coe.mpr hu)
    dsimp only [lift]
    rw [dite_eq_left_of_eq_true (eq_true huA)]
    exact Classical.choose_spec huA
  let C : Finset (α → ℝ) := M.image lift
  have hC_card : (C.card : ℝ) ≤ ((Metric.coveringNumber r_nn A).toNat : ℝ) := by
    exact_mod_cast Finset.card_image_le.trans_eq hM_card
  have hex_π : ∀ g : α → ℝ, ∃ h : α → ℝ, g ∈ 𝒢 → h ∈ C ∧ empiricalL2Dist x g h ≤ r := fun g ↦
    if hg : g ∈ 𝒢 then
      let ⟨u, huM, hgu⟩ := Set.mem_iUnion₂.mp
        (hM_cov.subset_iUnion_closedBall (mem_image_of_mem _ hg))
      ⟨lift u, fun _ ↦ ⟨Finset.mem_image_of_mem lift (Finset.mem_coe.mp huM), by
        have hdist : dist (toEmpiricalL2 x g) u ≤ (r_nn : ℝ) := Metric.mem_closedBall.mp hgu
        rw [← (hlift u (Finset.mem_coe.mp huM)).2, dist_toEmpiricalL2,
          Real.coe_toNNReal r hr.le] at hdist
        exact hdist⟩⟩
    else ⟨0, fun h ↦ False.elim (hg h)⟩
  choose π hπ using hex_π
  exact ⟨C, π, hC_card, hπ⟩

private lemma expect_sup'_le_dudley_l2_pos {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {𝒢 : Set (α → ℝ)} {S : Finset (α → ℝ)} (hS : S.Nonempty) (hS_sub : (S : Set (α → ℝ)) ⊆ 𝒢)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {N : ℝ → ℝ} (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < γ₀ → N b ≤ N a)
    (hN_ge : ∀ β ∈ Set.Ioo 0 γ₀, 1 ≤ N β)
    (hN_cov : ∀ β ∈ Set.Ioo 0 γ₀,
      ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ≤ N β)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ γ₀)
    (hint : IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume ε γ₀) :
    (𝔼 σ : Fin n → ℤˣ, S.sup' hS
      (fun g ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * g (x i))) ≤
      2 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) := by
  have hint_nn : 0 ≤ ∫ β in ε..γ₀, √(Real.log (N β)) :=
    intervalIntegral.integral_nonneg hε_le fun _ _ ↦ Real.sqrt_nonneg _
  by_cases h2ε : γ₀ ≤ 2 * ε
  · refine (Finset.expect_le Finset.univ_nonempty fun σ _ ↦ Finset.sup'_le hS _ fun g hg ↦ ?_).trans
      (le_add_of_nonneg_right (by positivity))
    exact (le_abs_self _).trans ((abs_rad_le_empiricalL2Dist hn x g σ).trans
      ((hrad g (hS_sub hg)).trans h2ε))
  have h2ε_lt : 2 * ε < γ₀ := lt_of_not_ge h2ε
  obtain ⟨K, hrK_le, hγ_lt⟩ : ∃ K : ℕ, 2 ^ (K + 1) * ε ≤ γ₀ ∧ γ₀ < 2 ^ (K + 2) * ε := by
    have hpow : Tendsto (fun m : ℕ ↦ (2 : ℝ) ^ (m + 1) * ε) atTop atTop :=
      ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).comp
        (tendsto_add_atTop_nat 1)).atTop_mul_const hε_pos
    obtain ⟨m₀, hm₀⟩ := (tendsto_atTop.mp hpow (γ₀ + 1)).exists
    have hex : ∃ m : ℕ, γ₀ < (2 : ℝ) ^ (m + 1) * ε := ⟨m₀, by linarith⟩
    have hK_lt : γ₀ < (2 : ℝ) ^ (Nat.find hex + 1) * ε := Nat.find_spec hex
    have hK_pos : 0 < Nat.find hex := by
      by_contra h0
      have hz : Nat.find hex = 0 := Nat.le_zero.mp (not_lt.mp h0)
      rw [hz] at hK_lt; simp only [zero_add, pow_one] at hK_lt; linarith
    have hmin := not_lt.mp (Nat.find_min hex (Nat.sub_lt hK_pos zero_lt_one))
    exact ⟨Nat.find hex - 1, hmin, by rwa [show Nat.find hex - 1 + 2 = Nat.find hex + 1 by omega]⟩
  let r : ℕ → ℝ := fun j ↦ 2 ^ (j + 1) * ε
  have hr_pos : ∀ j, 0 < r j := fun j ↦ by dsimp [r]; positivity
  have hr_lt : ∀ j < K, r j < γ₀ := fun j hj ↦
    (mul_lt_mul_of_pos_right (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega))
      hε_pos).trans_le hrK_le
  let N_eff : ℕ → ℝ := fun j ↦ if j < K then N (r j) else if r K < γ₀ then N (r K) else 1
  have hN_eff_ge : ∀ j ≤ K, 1 ≤ N_eff j := fun j _ ↦ by
    dsimp [N_eff]; split_ifs with h1 h2
    · exact hN_ge (r j) ⟨hr_pos j, hr_lt j h1⟩
    · exact hN_ge (r K) ⟨hr_pos K, h2⟩
    · exact le_rfl
  let _ := Classical.decEq (α → ℝ)
  have hex_net : ∀ j : ℕ, ∃ C : Finset (α → ℝ), ∃ π : (α → ℝ) → (α → ℝ),
      (j ≤ K → (C.card : ℝ) ≤ N_eff j ∧ ∀ f ∈ S, π f ∈ C ∧ empiricalL2Dist x f (π f) ≤ r j) ∧
      (K < j → C = {0} ∧ ∀ f, π f = 0) := fun j ↦ by
    by_cases hj : j ≤ K
    · by_cases hj_top : j = K ∧ r K = γ₀
      · refine ⟨{0}, fun _ ↦ 0,
          fun _ ↦ ⟨?_, fun f hf ↦ ⟨Finset.mem_singleton_self _, ?_⟩⟩,
          fun h ↦ False.elim (not_lt_of_ge hj h)⟩
        · simp [N_eff, hj_top.1, hj_top.2]
        · simpa [hj_top.1, hj_top.2] using hrad f (hS_sub hf)
      · have hltγ : r j < γ₀ := hj.lt_or_eq.elim (hr_lt j) fun h ↦
          lt_of_le_of_ne (h ▸ hrK_le) fun heq ↦ hj_top ⟨h, h ▸ heq⟩
        have hNeff_eq : N_eff j = N (r j) := by
          dsimp [N_eff]; rcases hj.lt_or_eq with hlt | rfl <;> simp [*]
        obtain ⟨C, π, hC_card, hπ⟩ := exists_finset_l2_net hn x hγ₀.le hrad (hr_pos j)
        exact ⟨C, π, fun _ ↦ ⟨hNeff_eq ▸ hC_card.trans (hN_cov (r j) ⟨hr_pos j, hltγ⟩),
          fun f hf ↦ hπ f (hS_sub hf)⟩, fun h ↦ False.elim (not_lt_of_ge hj h)⟩
    · exact ⟨{0}, fun _ ↦ 0, fun h ↦ False.elim (hj h), fun _ ↦ ⟨rfl, fun _ ↦ rfl⟩⟩
  choose C π hCπ_le hCπ_gt using hex_net
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun σ f ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i, ((σ i : ℤ) : ℝ) * f (x i)
  have htel : ∀ f ∈ S, ∀ σ, rad σ f =
      rad σ (f - π 0 f) + ∑ j ∈ Finset.range (K + 1), rad σ (π j f - π (j + 1) f) := by
    intro f _ σ
    have hK0 : π (K + 1) f = 0 := (hCπ_gt (K + 1) (Nat.lt_succ_self K)).2 f
    have hrad_sum : ∀ m, (∑ j ∈ Finset.range m, rad σ (π j f - π (j + 1) f)) =
        rad σ (π 0 f) - rad σ (π m f) := fun m ↦ by
      induction m with
      | zero => simp
      | succ m ih =>
        rw [Finset.sum_range_succ, ih, sub_add]; congr 1
        simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
    rw [hrad_sum (K + 1), hK0, show rad σ 0 = 0 by simp [rad]]
    simp only [rad, Pi.sub_apply, mul_sub, Finset.sum_sub_distrib]; ring
  have hsup_pt : ∀ σ, S.sup' hS (rad σ) ≤
      2 * ε + ∑ j ∈ Finset.range (K + 1), S.sup' hS (fun f ↦ rad σ (π j f - π (j + 1) f)) := by
    intro σ; refine Finset.sup'_le hS _ fun f hf ↦ ?_
    have h0 : rad σ (f - π 0 f) ≤ 2 * ε := by
      refine (le_abs_self _).trans ((abs_rad_le_empiricalL2Dist hn x (f - π 0 f) σ).trans ?_)
      have hsub0 : empiricalL2Dist x (f - π 0 f) 0 = empiricalL2Dist x f (π 0 f) := by
        simpa using empiricalL2Dist_sub_right x f (π 0 f) (π 0 f)
      rw [hsub0]
      exact (((hCπ_le 0 (Nat.zero_le K)).2 f hf).2).trans_eq (by simp [r])
    rw [htel f hf σ]
    exact add_le_add h0 (Finset.sum_le_sum fun j _ ↦
      Finset.le_sup' (fun g ↦ rad σ (π j g - π (j + 1) g)) hf)
  have hexp_le : (𝔼 σ, S.sup' hS (rad σ)) ≤ 2 * ε +
      ∑ j ∈ Finset.range (K + 1), 𝔼 σ, S.sup' hS (fun f ↦ rad σ (π j f - π (j + 1) f)) :=
    (Finset.expect_le_expect fun σ _ ↦ hsup_pt σ).trans_eq (by
      rw [Finset.expect_add_distrib, Finset.expect_const Finset.univ_nonempty,
        Finset.expect_sum_comm])
  have hchain_j : ∀ j ∈ Finset.range (K + 1),
      (𝔼 σ, S.sup' hS (fun f ↦ rad σ (π j f - π (j + 1) f))) ≤
        6 / √(n : ℝ) * (r j * √(Real.log (N_eff j))) := by
    intro j hj
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hC0 : ((C j).card : ℝ) ≤ N_eff j := (hCπ_le j hj_le).1
    have hC1 : ((C (j + 1)).card : ℝ) ≤ N_eff j := by
      rcases hj_le.lt_or_eq with hj_lt | rfl
      · have hNj : N_eff j = N (r j) := by dsimp [N_eff]; simp [hj_lt]
        have hrm : r j ≤ r (j + 1) := mul_le_mul_of_nonneg_right
          (pow_le_pow_right₀ (by norm_num) (by omega)) hε_pos.le
        refine (hCπ_le (j + 1) hj_lt).1.trans ?_
        rw [hNj]; dsimp only [N_eff]
        split_ifs with hj1 hrK
        · exact hN_anti (hr_pos j) hrm (hr_lt (j + 1) hj1)
        · exact hN_anti (hr_pos j) ((show j + 1 = K by omega) ▸ hrm) hrK
        · exact hN_ge (r j) ⟨hr_pos j, hr_lt j hj_lt⟩
      · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).1]
        simpa using hN_eff_ge j le_rfl
    have hlink : ∀ f ∈ S, empiricalL2Dist x (π j f) (π (j + 1) f) ≤ 3 * r j := fun f hf ↦ by
      have hj_bd := ((hCπ_le j hj_le).2 f hf).2
      rcases hj_le.lt_or_eq with hj_lt | rfl
      · have hj1_bd := ((hCπ_le (j + 1) hj_lt).2 f hf).2
        have h2r : r (j + 1) = 2 * r j := by dsimp [r]; ring
        calc empiricalL2Dist x (π j f) (π (j + 1) f)
            ≤ empiricalL2Dist x (π j f) f + empiricalL2Dist x f (π (j + 1) f) :=
              empiricalL2Dist_triangle x _ _ _
          _ = empiricalL2Dist x f (π j f) + empiricalL2Dist x f (π (j + 1) f) := by
              rw [empiricalL2Dist_comm x (π j f) f]
          _ ≤ r j + 2 * r j := add_le_add hj_bd (h2r ▸ hj1_bd)
          _ = 3 * r j := by ring
      · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).2 f]
        have hγ_2r : γ₀ ≤ 2 * r j := by
          dsimp [r]; linarith [show 2 ^ (j + 2) * ε = 2 * (2 ^ (j + 1) * ε) by ring]
        calc empiricalL2Dist x (π j f) 0
            ≤ empiricalL2Dist x (π j f) f + empiricalL2Dist x f 0 :=
              empiricalL2Dist_triangle x _ _ _
          _ = empiricalL2Dist x f (π j f) + empiricalL2Dist x f 0 := by
              rw [empiricalL2Dist_comm x (π j f) f]
          _ ≤ r j + γ₀ := add_le_add hj_bd (hrad f (hS_sub hf))
          _ ≤ 3 * r j := by linarith
    exact dyadic_l2_chain_step hn x hS (fun f hf ↦ ((hCπ_le j hj_le).2 f hf).1)
      (fun f hf ↦ by
        rcases hj_le.lt_or_eq with hj_lt | rfl
        · exact ((hCπ_le (j + 1) hj_lt).2 f hf).1
        · rw [(hCπ_gt (j + 1) (Nat.lt_succ_self j)).1, (hCπ_gt (j + 1) (Nat.lt_succ_self j)).2 f]
          exact Finset.mem_singleton_self _)
      (hr_pos j).le hlink (hN_eff_ge j hj_le) hC0 hC1
  let I : ℕ → Set ℝ := fun j ↦ Set.Ioc (r j / 2) (r j)
  have hI_sub : ∀ j ∈ Finset.range (K + 1), I j ⊆ Set.Ioc ε γ₀ := fun j hj β hβ ↦ by
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hr_ge : ε ≤ r j / 2 := by
      have hp1 : (1 : ℝ) ≤ (2 : ℝ) ^ j := one_le_pow₀ (by norm_num)
      have heq : r j / 2 = (2 : ℝ) ^ j * ε := by dsimp [r]; rw [pow_succ]; ring
      rw [heq]; nlinarith
    have hr_le : r j ≤ γ₀ := (mul_le_mul_of_nonneg_right
      (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right hj_le 1)) hε_pos.le).trans hrK_le
    exact ⟨hr_ge.trans_lt hβ.1, hβ.2.trans hr_le⟩
  have hI_int : IntegrableOn (fun β ↦ √(Real.log (N β))) (Set.Ioc ε γ₀) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hε_le).mp hint
  have hI_term : ∀ j ∈ Finset.range (K + 1),
      r j * √(Real.log (N_eff j)) ≤ 2 * ∫ β in I j, √(Real.log (N β)) := fun j hj ↦ by
    have hj_le : j ≤ K := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    by_cases hj_top : j = K ∧ ¬ r K < γ₀
    · have h1 : N_eff j = 1 := by simp [N_eff, hj_top.1, hj_top.2]
      rw [h1, Real.log_one, Real.sqrt_zero, mul_zero]
      exact mul_nonneg zero_le_two
        (setIntegral_nonneg measurableSet_Ioc fun _ _ ↦ Real.sqrt_nonneg _)
    · have hltγ : r j < γ₀ := hj_le.lt_or_eq.elim (hr_lt j) fun h ↦ by
        subst h; exact lt_of_le_of_ne hrK_le fun heq ↦ hj_top ⟨rfl, not_lt.mpr heq.ge⟩
      have hNeff_eq : N_eff j = N (r j) := by
        dsimp [N_eff]; rcases hj_le.lt_or_eq with hlt | rfl <;> simp [*]
      have hmono : ∫ _ in I j, √(Real.log (N (r j))) ≤ ∫ β in I j, √(Real.log (N β)) :=
        setIntegral_mono_on (integrableOn_const (hs := measure_Ioc_lt_top.ne))
          (hI_int.mono_set (hI_sub j hj)) measurableSet_Ioc fun β hβ ↦ Real.sqrt_le_sqrt
            (Real.log_le_log (by linarith [hN_ge (r j) ⟨hr_pos j, hltγ⟩])
              (hN_anti (lt_trans (by positivity) hβ.1) hβ.2 hltγ))
      rw [setIntegral_const, Real.volume_real_Ioc_of_le (by linarith [hr_pos j]), smul_eq_mul]
        at hmono
      rw [hNeff_eq, show r j * √(Real.log (N (r j))) =
        2 * ((r j - r j / 2) * √(Real.log (N (r j)))) by ring]
      exact mul_le_mul_of_nonneg_left hmono zero_le_two
  have hI_disj : ((Finset.range (K + 1) : Set ℕ)).Pairwise (Function.onFun Disjoint I) := by
    have haux : ∀ a b : ℕ, a < b → Disjoint (I a) (I b) := fun a b hab ↦
      Set.disjoint_left.mpr fun β hβa hβb ↦ by
        have hbd : r a ≤ r b / 2 := by
          have hp : (2 : ℝ) ^ (a + 1) ≤ (2 : ℝ) ^ b := pow_le_pow_right₀ (by norm_num) hab
          have heq : r b / 2 = (2 : ℝ) ^ b * ε := by dsimp [r]; rw [pow_succ]; ring
          dsimp [r]; rw [heq]; nlinarith
        linarith [hβa.2, hβb.1]
    intro j₁ _ j₂ _ hne_j
    exact (lt_or_gt_of_ne hne_j).elim (haux j₁ j₂) fun hgt ↦ (haux j₂ j₁ hgt).symm
  have hsum_int : (∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j))) ≤
      2 * ∫ β in ε..γ₀, √(Real.log (N β)) := by
    calc (∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j)))
        ≤ 2 * ∑ j ∈ Finset.range (K + 1), ∫ β in I j, √(Real.log (N β)) :=
          (Finset.sum_le_sum hI_term).trans_eq (Finset.mul_sum _ _ _).symm
      _ = 2 * ∫ β in ⋃ j ∈ Finset.range (K + 1), I j, √(Real.log (N β)) := by
          rw [integral_biUnion_finset (Finset.range (K + 1)) (fun _ _ ↦ measurableSet_Ioc)
            hI_disj (fun j hj ↦ hI_int.mono_set (hI_sub j hj))]
      _ ≤ 2 * ∫ β in Set.Ioc ε γ₀, √(Real.log (N β)) :=
          mul_le_mul_of_nonneg_left (setIntegral_mono_set hI_int
            (ae_of_all _ fun _ ↦ Real.sqrt_nonneg _) (Set.iUnion₂_subset hI_sub).eventuallySubset)
            zero_le_two
      _ = 2 * ∫ β in ε..γ₀, √(Real.log (N β)) := by rw [intervalIntegral.integral_of_le hε_le]
  calc (𝔼 σ, S.sup' hS (rad σ))
      ≤ 2 * ε + ∑ j ∈ Finset.range (K + 1), 𝔼 σ, S.sup' hS (fun f ↦ rad σ (π j f - π (j + 1) f)) :=
        hexp_le
    _ ≤ 2 * ε + ∑ j ∈ Finset.range (K + 1), 6 / √(n : ℝ) * (r j * √(Real.log (N_eff j))) :=
        add_le_add le_rfl (Finset.sum_le_sum hchain_j)
    _ = 2 * ε + (6 / √(n : ℝ)) * ∑ j ∈ Finset.range (K + 1), r j * √(Real.log (N_eff j)) := by
        rw [Finset.mul_sum]
    _ ≤ 2 * ε + (6 / √(n : ℝ)) * (2 * ∫ β in ε..γ₀, √(Real.log (N β))) := by gcongr
    _ = 2 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) := by ring

private lemma expect_fin_units_classical_eq {n : ℕ} (f : (Fin n → ℤˣ) → ℝ) :
    (let _ := Classical.decEq (Fin n); 𝔼 σ : Fin n → ℤˣ, f σ) = 𝔼 σ : Fin n → ℤˣ, f σ :=
  congrArg (fun s : Finset (Fin n → ℤˣ) ↦ s.expect f) (by ext; simp)

private lemma empRad_le_dudley_l2_pos_envelope {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ} (hγ₀ : 0 < γ₀)
    (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {N : ℝ → ℝ} (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < γ₀ → N b ≤ N a)
    (hN_ge : ∀ β ∈ Set.Ioo 0 γ₀, 1 ≤ N β)
    (hN_cov : ∀ β ∈ Set.Ioo 0 γ₀,
      ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ≤ N β)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ γ₀)
    (hint : IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume ε γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      2 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) := by
  let _ := Classical.decEq (α → ℝ)
  let rad : (Fin n → ℤˣ) → (α → ℝ) → ℝ :=
    fun σ g ↦ ((n : ℕ) : ℝ)⁻¹ * ∑ i : Fin n, ((σ i : ℤ) : ℝ) * g (x i)
  have hemp_eq : empiricalRademacherComplexity 𝒢 x = 𝔼 σ : Fin n → ℤˣ, sSup (rad σ '' 𝒢) := by
    rw [empiricalRademacherComplexity_def, expect_fin_units_classical_eq]
    simp only [Fintype.card_fin, rad]
  rw [hemp_eq]
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ σ : Fin n → ℤˣ, ∃ g ∈ 𝒢, sSup (rad σ '' 𝒢) - η < rad σ g := fun σ ↦ by
    obtain ⟨_, ⟨g, hg, rfl⟩, hlt⟩ := exists_lt_of_lt_csSup (hne.image (rad σ)) (sub_lt_self _ hη)
    exact ⟨g, hg, hlt⟩
  choose g hg_mem hg_lt using hex
  let S : Finset (α → ℝ) := Finset.univ.image g
  have hS : S.Nonempty := Finset.univ_nonempty.image g
  have hS_sub : (S : Set (α → ℝ)) ⊆ 𝒢 := by
    rintro _ hf; obtain ⟨σ, _, rfl⟩ := Finset.mem_image.mp hf; exact hg_mem σ
  have hlhs : (𝔼 σ : Fin n → ℤˣ, sSup (rad σ '' 𝒢)) - η ≤ 𝔼 σ : Fin n → ℤˣ, S.sup' hS (rad σ) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (Fin n → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib]
    exact Finset.expect_le_expect fun σ _ ↦ (hg_lt σ).le.trans
      (Finset.le_sup' (rad σ) (Finset.mem_image_of_mem g (Finset.mem_univ σ)))
  have hstep : (𝔼 σ : Fin n → ℤˣ, S.sup' hS (rad σ)) ≤
      2 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) :=
    expect_sup'_le_dudley_l2_pos hn x hS hS_sub hγ₀ hrad hN_anti hN_ge hN_cov hε_pos hε_le hint
  linarith

/-- Truncated empirical-$L^2$ Dudley entropy integral bound with an explicit antitone upper
envelope $N(\beta) \ge N(\beta, \mathcal{G}, d_{2, x})$ on $(0, \gamma_0)$: for every
$\varepsilon \in [0, \gamma_0]$ such that $\beta \mapsto \sqrt{\log N(\beta)}$ is interval-
integrable on $[\varepsilon, \gamma_0]$,
$\widehat{\mathfrak{R}}_x(\mathcal{G}) \le 4 \varepsilon +
\frac{12}{\sqrt{n}} \int_\varepsilon^{\gamma_0} \sqrt{\log N(\beta)}\,\mathrm{d}\beta$. -/
theorem empiricalRademacherComplexity_le_dudley_empiricalL2_envelope {α : Type*} {n : ℕ}
    (hn : 0 < n) (x : Fin n → α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ}
    (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀) {N : ℝ → ℝ}
    (hN_anti : ∀ ⦃a b : ℝ⦄, 0 < a → a ≤ b → b < γ₀ → N b ≤ N a)
    (hN_ge : ∀ β ∈ Set.Ioo 0 γ₀, 1 ≤ N β)
    (hN_cov : ∀ β ∈ Set.Ioo 0 γ₀,
      ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) ≤ N β)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 γ₀)
    (hint : IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume ε γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      4 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) := by
  have h2le : empiricalRademacherComplexity 𝒢 x ≤
      2 * ε + (12 / √(n : ℝ)) * ∫ β in ε..γ₀, √(Real.log (N β)) := by
    rcases eq_or_lt_of_le hε.1 with rfl | hε_pos
    · let εm : ℕ → ℝ := fun m ↦ γ₀ / 2 ^ (m + 2)
      have hεm_pos : ∀ m, 0 < εm m := fun m ↦ by dsimp [εm]; positivity
      have hεm_le : ∀ m, εm m ≤ γ₀ := fun m ↦ div_le_self hγ₀.le (one_le_pow₀ (by norm_num))
      have hint_sub : ∀ t ∈ Set.Icc 0 γ₀,
          IntervalIntegrable (fun β ↦ √(Real.log (N β))) volume t γ₀ := fun t ht ↦
        hint.mono_set (by
          rw [uIcc_of_le ht.2, uIcc_of_le hγ₀.le]
          exact Set.Icc_subset_Icc ht.1 le_rfl)
      have hstep : ∀ m, empiricalRademacherComplexity 𝒢 x ≤
          2 * εm m + (12 / √(n : ℝ)) * ∫ β in εm m..γ₀, √(Real.log (N β)) := fun m ↦
        empRad_le_dudley_l2_pos_envelope hn x hne hγ₀ hrad hN_anti hN_ge hN_cov
          (hεm_pos m) (hεm_le m) (hint_sub (εm m) ⟨(hεm_pos m).le, hεm_le m⟩)
      have hεm_tend : Tendsto εm atTop (𝓝 0) := by
        have hp : Tendsto (fun m : ℕ ↦ (1 / 2 : ℝ) ^ (m + 2)) atTop (𝓝 0) :=
          (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
            (tendsto_add_atTop_nat 2)
        simpa [εm, div_eq_mul_inv, one_div] using hp.const_mul γ₀
      have hcont : ContinuousOn (fun t ↦ ∫ β in t..γ₀, √(Real.log (N β))) (Set.Icc 0 γ₀) := by
        have h0γ := (intervalIntegral.continuousOn_primitive_interval'
          hint right_mem_uIcc).neg.congr fun t _ ↦ intervalIntegral.integral_symm γ₀ t
        rwa [uIcc_of_le hγ₀.le] at h0γ
      have hint_tend : Tendsto (fun m ↦ ∫ β in εm m..γ₀, √(Real.log (N β))) atTop
          (𝓝 (∫ β in (0 : ℝ)..γ₀, √(Real.log (N β)))) :=
        (hcont.continuousWithinAt ⟨le_rfl, hγ₀.le⟩).tendsto.comp (tendsto_nhdsWithin_iff.mpr
          ⟨hεm_tend, Filter.Eventually.of_forall fun m ↦ ⟨(hεm_pos m).le, hεm_le m⟩⟩)
      exact (ge_of_tendsto ((hεm_tend.const_mul 2).add (hint_tend.const_mul (12 / √(n : ℝ))))
        (Filter.Eventually.of_forall hstep)).trans_eq (by ring)
    · exact empRad_le_dudley_l2_pos_envelope hn x hne hγ₀ hrad hN_anti hN_ge hN_cov
        hε_pos hε.2 hint
  exact h2le.trans (add_le_add (by linarith [hε.1]) le_rfl)

private lemma antitoneOn_sqrt_log_coveringNumber {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {𝒢 : Set (α → ℝ)} {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {ε : ℝ} (hε_pos : 0 < ε) :
    AntitoneOn
      (fun β : ℝ ↦
        √(Real.log ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)))
      (Set.Ici ε) := by
  intro a ha b hb hab
  dsimp only
  have ha_pos : 0 < a := lt_of_lt_of_le hε_pos ha
  have hlt_top :=
    coveringNumber_toEmpiricalL2_lt_top hn x hγ₀ hrad (Real.toNNReal_pos.mpr ha_pos)
  have htoNat : (Metric.coveringNumber (Real.toNNReal b) (toEmpiricalL2 x '' 𝒢)).toNat ≤
      (Metric.coveringNumber (Real.toNNReal a) (toEmpiricalL2 x '' 𝒢)).toNat :=
    ENat.toNat_le_toNat (Metric.coveringNumber_anti (Real.toNNReal_mono hab)) hlt_top.ne
  rcases Nat.eq_zero_or_pos
      (Metric.coveringNumber (Real.toNNReal b) (toEmpiricalL2 x '' 𝒢)).toNat with hz | hpos
  · rw [hz]; simp [Real.sqrt_nonneg]
  · exact Real.sqrt_le_sqrt
      (Real.log_le_log (Nat.cast_pos.mpr hpos) (Nat.cast_le.mpr htoNat))

private lemma coveringNumber_toNat_ge_one {α : Type*} {n : ℕ} (hn : 0 < n) (x : Fin n → α)
    {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty) {γ₀ : ℝ} (hγ₀ : 0 ≤ γ₀)
    (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀) {β : ℝ} (hβ : 0 < β) :
    (1 : ℝ) ≤ ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ) := by
  have hlt_top := coveringNumber_toEmpiricalL2_lt_top hn x hγ₀ hrad (Real.toNNReal_pos.mpr hβ)
  have hpos_cov : 0 < Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢) :=
    Metric.coveringNumber_pos_iff.mpr (hne.image _)
  have hpos_nat : 0 < (Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat :=
    Nat.pos_of_ne_zero fun hz ↦
      hpos_cov.ne' ((ENat.natCast_toNat hlt_top.ne).symm.trans (by simp [hz]))
  exact_mod_cast Nat.succ_le_of_lt hpos_nat

/-- Truncated empirical-$L^2$ Dudley entropy integral bound for any positive truncation scale
$\varepsilon \in (0, \gamma_0]$ (requiring no integrability or separability assumptions):
$\widehat{\mathfrak{R}}_x(\mathcal{G}) \le 4 \varepsilon +
\frac{12}{\sqrt{n}} \int_\varepsilon^{\gamma_0}
\sqrt{\log N(\beta, \mathcal{G}, d_{2, x})}\,\mathrm{d}\beta$. -/
theorem empiricalRademacherComplexity_le_dudley_empiricalL2_truncated_of_pos {α : Type*}
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {ε : ℝ} (hε_pos : 0 < ε) (hε_le : ε ≤ γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      4 * ε + (12 / √(n : ℝ)) *
        ∫ β in ε..γ₀,
          √(Real.log
            ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)) := by
  have hanti_Ici := antitoneOn_sqrt_log_coveringNumber hn x hγ₀.le hrad hε_pos
  have hint : IntervalIntegrable
      (fun β ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)))
      volume ε γ₀ :=
    (hanti_Ici.mono (by rw [uIcc_of_le hε_le]; exact fun _ hβ ↦ hβ.1)).intervalIntegrable
  exact empiricalRademacherComplexity_le_dudley_empiricalL2_envelope hn x hne hγ₀ hrad
    (fun a b ha hab _ ↦ by
      have hlt_top :=
        coveringNumber_toEmpiricalL2_lt_top hn x hγ₀.le hrad (Real.toNNReal_pos.mpr ha)
      exact_mod_cast ENat.toNat_le_toNat
        (Metric.coveringNumber_anti (Real.toNNReal_mono hab)) hlt_top.ne)
    (fun β hβ ↦ coveringNumber_toNat_ge_one hn x hne hγ₀.le hrad hβ.1)
    (fun _ _ ↦ le_rfl) ⟨hε_pos.le, hε_le⟩ hint

/-- Truncated empirical-$L^2$ Dudley entropy integral bound for $\varepsilon \in [0, \gamma_0]$
under interval integrability of $\beta \mapsto \sqrt{\log N(\beta, \mathcal{G}, d_{2, x})}$ on
$[\varepsilon, \gamma_0]$ (automatic whenever $\varepsilon > 0$). -/
theorem empiricalRademacherComplexity_le_dudley_empiricalL2_truncated {α : Type*}
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    {ε : ℝ} (hε : ε ∈ Set.Icc 0 γ₀)
    (hint : IntervalIntegrable
      (fun β ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)))
      volume ε γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      4 * ε + (12 / √(n : ℝ)) *
        ∫ β in ε..γ₀,
          √(Real.log
            ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)) :=
  empiricalRademacherComplexity_le_dudley_empiricalL2_envelope hn x hne hγ₀ hrad
    (fun a b ha hab _ ↦ by
      have hlt_top :=
        coveringNumber_toEmpiricalL2_lt_top hn x hγ₀.le hrad (Real.toNNReal_pos.mpr ha)
      exact_mod_cast ENat.toNat_le_toNat
        (Metric.coveringNumber_anti (Real.toNNReal_mono hab)) hlt_top.ne)
    (fun β hβ ↦ coveringNumber_toNat_ge_one hn x hne hγ₀.le hrad hβ.1)
    (fun _ _ ↦ le_rfl) hε hint

/-- Infimum-truncated empirical-$L^2$ Dudley entropy integral bound over
$\varepsilon \in (0, \gamma_0 / 2]$, requiring no integrability assumptions. -/
theorem empiricalRademacherComplexity_le_dudley_empiricalL2_sInf_Ioc {α : Type*}
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      sInf ((fun ε ↦ 4 * ε + (12 / √(n : ℝ)) *
        ∫ β in ε..γ₀,
          √(Real.log
            ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ))) ''
        Set.Ioc 0 (γ₀ / 2)) :=
  le_csInf (Set.Nonempty.image _ ⟨γ₀ / 2, half_pos hγ₀, le_rfl⟩) fun _ ⟨ε, hε, hEq⟩ ↦
    hEq ▸ empiricalRademacherComplexity_le_dudley_empiricalL2_truncated_of_pos hn x hne hγ₀ hrad
      hε.1 (hε.2.trans (by linarith))

/-- Infimum-truncated empirical-$L^2$ Dudley entropy integral bound over
$\varepsilon \in [0, \gamma_0 / 2]$ when the entropy integrand is interval-integrable on
$[0, \gamma_0]$. -/
theorem empiricalRademacherComplexity_le_dudley_empiricalL2_sInf {α : Type*}
    {n : ℕ} (hn : 0 < n) (x : Fin n → α) {𝒢 : Set (α → ℝ)} (hne : 𝒢.Nonempty)
    {γ₀ : ℝ} (hγ₀ : 0 < γ₀) (hrad : ∀ g ∈ 𝒢, empiricalL2Dist x g 0 ≤ γ₀)
    (hint : IntervalIntegrable
      (fun β ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)))
      volume 0 γ₀) :
    empiricalRademacherComplexity 𝒢 x ≤
      sInf ((fun ε ↦ 4 * ε + (12 / √(n : ℝ)) *
        ∫ β in ε..γ₀,
          √(Real.log
            ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ))) ''
        Set.Icc 0 (γ₀ / 2)) := by
  refine le_csInf (Set.Nonempty.image _ ⟨0, le_rfl, (half_pos hγ₀).le⟩) fun _ ⟨ε, hε, hEq⟩ ↦ ?_
  subst hEq
  have hε_Icc : ε ∈ Set.Icc 0 γ₀ := ⟨hε.1, hε.2.trans (by linarith)⟩
  have hint_ε : IntervalIntegrable
      (fun β ↦ √(Real.log
        ((Metric.coveringNumber (Real.toNNReal β) (toEmpiricalL2 x '' 𝒢)).toNat : ℝ)))
      volume ε γ₀ :=
    hint.mono_set (by
      rw [uIcc_of_le hε_Icc.2, uIcc_of_le hγ₀.le]
      exact Set.Icc_subset_Icc hε.1 le_rfl)
  exact empiricalRademacherComplexity_le_dudley_empiricalL2_truncated hn x hne hγ₀ hrad
    hε_Icc hint_ε

end EmpiricalL2Dudley

/-! ### 5. Non-Vacuity Witness -/
section Witness

/-- Non-vacuity witness on $\mathbb{R}$ under `TauCeti.Probability.rademacherMeasure`: the
continuous $[0, 1]$-valued parametric rectified-linear class
$\mathcal{G} = \{z \mapsto \max(0, \min(1, \theta z)) : \theta \in [0, 1]\}$ has strictly positive
empirical Rademacher complexity and jointly satisfies all hypotheses and the high-probability
conclusion of `measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge`. -/
theorem exists_rademacherGeneralization_witness :
    Nontrivial ℝ ∧ IsProbabilityMeasure TauCeti.Probability.rademacherMeasure ∧
      let 𝒢 : Set (ℝ → ℝ) := (fun θ z ↦ max (0 : ℝ) (min 1 (θ * z))) '' Set.Icc (0 : ℝ) 1
      HasCountablePointwiseDense 𝒢 ∧
        (∀ g ∈ 𝒢, Measurable g) ∧
        (∀ g ∈ 𝒢, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1) ∧
        0 < empiricalRademacherComplexity 𝒢 (fun _ : Fin 1 ↦ (1 : ℝ)) ∧
        1 - (1 / 2 : ℝ) ≤
          (Measure.pi fun _ : Fin 8 ↦ TauCeti.Probability.rademacherMeasure).real
            {x : Fin 8 → ℝ | ∀ g ∈ 𝒢,
              (∫ z, g z ∂TauCeti.Probability.rademacherMeasure) - empiricalExpectation x g ≤
                2 * empiricalRademacherComplexity 𝒢 x +
                  3 * 1 * √(Real.log (2 / (1 / 2 : ℝ)) / (2 * (8 : ℝ)))} := by
  let 𝒢 : Set (ℝ → ℝ) := (fun θ z ↦ max (0 : ℝ) (min 1 (θ * z))) '' Set.Icc (0 : ℝ) 1
  have hsep : HasCountablePointwiseDense 𝒢 := hasCountablePointwiseDense_image_of_continuous
    (Set.Icc (0 : ℝ) 1) (fun θ z ↦ max (0 : ℝ) (min 1 (θ * z)))
    fun _ ↦ continuous_const.max (continuous_const.min (continuous_id.mul continuous_const))
  have hmeas : ∀ g ∈ 𝒢, Measurable g := by
    rintro _ ⟨θ, _, rfl⟩
    exact measurable_const.max (measurable_const.min (measurable_const.mul measurable_id))
  have hbdd : ∀ g ∈ 𝒢, ∀ z, g z ∈ Set.Icc (0 : ℝ) 1 := by
    rintro _ ⟨θ, _, rfl⟩ z
    exact ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  have hpos : 0 < empiricalRademacherComplexity 𝒢 (fun _ : Fin 1 ↦ (1 : ℝ)) := by
    let _ := Classical.decEq (Fin 1)
    let x₁ : Fin 1 → ℝ := fun _ ↦ 1
    rw [empiricalRademacherComplexity_def]
    let e : ℤˣ ≃ (Fin 1 → ℤˣ) := (Equiv.funUnique (Fin 1) ℤˣ).symm
    rw [← Fintype.expect_equiv e _ _ (fun _ ↦ rfl), Fintype.expect_eq_sum_div_card]
    let radU : ℤˣ → (ℝ → ℝ) → ℝ :=
      fun u f ↦ (Fintype.card (Fin 1) : ℝ)⁻¹ * ∑ i, ((e u i : ℤ) : ℝ) * f (x₁ i)
    have hbdU : ∀ u : ℤˣ, BddAbove (radU u '' 𝒢) := fun u ↦
      ⟨1, fun _ ⟨g, hg, hEq⟩ ↦ hEq ▸ (le_abs_self _).trans
        (abs_rad_vec_le zero_le_one
          (fun i ↦ abs_le.mpr ⟨by linarith [(hbdd g hg (x₁ i)).1], (hbdd g hg (x₁ i)).2⟩) (e u))⟩
    have hg0_mem : (fun _ : ℝ ↦ (0 : ℝ)) ∈ 𝒢 :=
      ⟨0, ⟨le_rfl, zero_le_one⟩, funext fun z ↦ by simp⟩
    have hg1_mem : (fun z : ℝ ↦ max (0 : ℝ) (min 1 (1 * z))) ∈ 𝒢 :=
      ⟨1, ⟨zero_le_one, le_rfl⟩, rfl⟩
    have hge_pos : 1 ≤ sSup (radU 1 '' 𝒢) := by
      have hval : radU 1 (fun z : ℝ ↦ max (0 : ℝ) (min 1 (1 * z))) = 1 := by
        simp [radU, x₁, e]
      exact hval.symm.le.trans (le_csSup (hbdU 1) (mem_image_of_mem _ hg1_mem))
    have hge_neg : 0 ≤ sSup (radU (-1) '' 𝒢) := by
      have hval : radU (-1) (fun _ : ℝ ↦ (0 : ℝ)) = 0 := by simp [radU]
      exact hval.symm.le.trans (le_csSup (hbdU (-1)) (mem_image_of_mem _ hg0_mem))
    have hsum_univ : (∑ u : ℤˣ, sSup (radU u '' 𝒢)) =
        sSup (radU 1 '' 𝒢) + sSup (radU (-1) '' 𝒢) := by
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by ext u; simp [Int.units_eq_one_or u]
      rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
    have hcard : (Fintype.card ℤˣ : ℝ) = 2 := by norm_num
    rw [hsum_univ, hcard]
    linarith
  exact ⟨inferInstance, inferInstance, hsep, hmeas, hbdd, hpos,
    measureReal_forall_integral_sub_empiricalExpectation_le_empiricalRademacher_ge
      TauCeti.Probability.rademacherMeasure (by decide : 0 < 8) hsep hmeas zero_le_one hbdd
      (by norm_num) (by norm_num)⟩

end Witness

end ProbabilityTheory
