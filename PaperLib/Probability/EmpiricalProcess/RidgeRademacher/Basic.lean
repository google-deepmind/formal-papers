module

public import PaperLib.Probability.EmpiricalProcess.Generalization

import Mathlib.Algebra.Order.Chebyshev

/-!
# Rademacher Complexity Calculus and Bounded-Weight Ridge Classes

Additive, multiplicative, and quadratic Rademacher complexity calculus (`prop:rr-calculus`),
bounded-weight ridge classes (`boundedRidgeClass`, `doublyBoundedRidgeClass`,
`boundedRidgeDerivDict`), and $O(N_p^{-1/2})$ empirical Rademacher complexity bounds for Lipschitz
activations with bounded bias or exponentially converging tails
(`thm:rr-ridge-rademacher` (i)–(ii)).

## Main declarations

- `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_add_class`,
  `PaperLib.ProbabilityTheory.absEmpiricalRademacherComplexity_add_class_le`,
  `PaperLib.ProbabilityTheory.absEmpiricalRademacherComplexity_union_le`,
  `PaperLib.ProbabilityTheory.rademacherComplexity_comp_coord_lipschitz_le`,
  `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_mul_le`,
  `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_sq_le`,
  `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_sq_sub_le`,
  `PaperLib.ProbabilityTheory.empiricalRademacherComplexity_sub_sq_le`,
  `PaperLib.ProbabilityTheory.populationRademacherComplexity_mul_le`,
  `PaperLib.ProbabilityTheory.populationRademacherComplexity_sq_le`,
  `PaperLib.ProbabilityTheory.populationRademacherComplexity_sq_sub_le`,
  `PaperLib.ProbabilityTheory.populationRademacherComplexity_sub_sq_le`:
  Rademacher complexity calculus (`prop:rr-basic-calculus`).
- `PaperLib.ProbabilityTheory.boundedRidgeClass`,
  `PaperLib.ProbabilityTheory.doublyBoundedRidgeClass`,
  `PaperLib.ProbabilityTheory.boundedRidgeDerivDict`: ridge activation classes and multi-index
  derivative dictionaries on `EuclideanSpace ℝ (Fin d)`.
- `PaperLib.ProbabilityTheory.hasCountablePointwiseDense_boundedRidgeClass`,
  `PaperLib.ProbabilityTheory.hasCountablePointwiseDense_doublyBoundedRidgeClass`,
  `PaperLib.ProbabilityTheory.hasCountablePointwiseDense_boundedRidgeDerivDict`:
  pointwise separability of continuous ridge classes.
- `PaperLib.ProbabilityTheory.absEmpiricalRademacherComplexity_doublyBoundedRidgeClass_le`,
  `PaperLib.ProbabilityTheory.ridgeExpTailConst`,
  `PaperLib.ProbabilityTheory.absEmpiricalRademacherComplexity_boundedRidgeClass_le_of_expTail`,
  `PaperLib.ProbabilityTheory.absEmpiricalRademacherComplexity_scale_boundedRidgeClass_le`:
  $O(N_p^{-1/2})$ bounds (`thm:rr-basic-ridge-rademacher` (i)–(iii)).

## References

* Umberto Zerbinati, *PINNs and GaLS: A Priori Error Estimates for Shallow Physics Informed
  Neural Networks Applied to Elliptic Problems*, arXiv:2202.01059 (2022) (source licensed under
  CC BY 4.0).
-/

public section
noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators InnerProductSpace Pointwise ProbabilityTheory Topology

namespace PaperLib.ProbabilityTheory

/-! ### 1. Additive, Multiplicative, and Quadratic Rademacher Calculus -/

section RademacherCalculus

private abbrev radSum {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (v : κ → ℝ) : ℝ :=
  (Fintype.card κ : ℝ)⁻¹ * ∑ i, ((ε i : ℤ) : ℝ) * v i

private lemma radSum_add {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) (u v : κ → ℝ) :
    radSum ε (u + v) = radSum ε u + radSum ε v := by
  simp only [radSum, Pi.add_apply, mul_add, Finset.sum_add_distrib]

private lemma abs_unit_mul_real (u : ℤˣ) (r : ℝ) : |((u : ℤ) : ℝ) * r| = |r| := by
  rcases Int.units_eq_one_or u with rfl | rfl <;> simp

private lemma abs_radSum_le_of_bdd {κ : Type*} [Fintype κ] (ε : κ → ℤˣ) {v : κ → ℝ} {C : ℝ}
    (hC : 0 ≤ C) (hv : ∀ i : κ, |v i| ≤ C) : |radSum ε v| ≤ C := by
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simpa [radSum, Fintype.card_eq_zero] using hC
  have hp : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [radSum, abs_mul, abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_congr rfl fun i _ ↦ abs_unit_mul_real (ε i) (v i)).trans_le
      (Finset.sum_le_sum fun i _ ↦ hv i))) (inv_nonneg.mpr hp.le)).trans_eq ?_
  simp [hp.ne']

private lemma bddAbove_radSum {α κ : Type*} [Fintype κ] {ℱ : Set (α → ℝ)} {x : κ → α}
    (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) (ε : κ → ℤˣ) :
    BddAbove ((fun f ↦ radSum ε (f ∘ x)) '' ℱ) ∧
      BddAbove ((fun f ↦ |radSum ε (f ∘ x)|) '' ℱ) := by
  obtain ⟨C, hC⟩ := hbdd
  have hle (f) (hf : f ∈ ℱ) : |radSum ε (f ∘ x)| ≤ max C 0 :=
    abs_radSum_le_of_bdd ε (le_max_right C 0) fun i ↦ (hC f hf i).trans (le_max_left C 0)
  exact ⟨⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ (le_abs_self _).trans (hle f hf)⟩,
    ⟨max C 0, fun _ ⟨f, hf, h⟩ ↦ h ▸ hle f hf⟩⟩

private lemma univ_pi_units_congr' {κ : Type*} [Fintype κ] (d₁ d₂ : DecidableEq κ) :
    @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₁ _ _) =
      @Finset.univ (κ → ℤˣ) (@Pi.instFintype κ (fun _ ↦ ℤˣ) d₂ _ _) := by ext; simp

private lemma empRad_eq_radSum {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (ℱ : Set (α → ℝ)) (x : κ → α) :
    empiricalRademacherComplexity ℱ x = 𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ radSum ε (f ∘ x)) '' ℱ) := by
  rw [empiricalRademacherComplexity_def, univ_pi_units_congr' (Classical.decEq κ) ‹DecidableEq κ›]
  rfl

private lemma absEmpRad_eq_radSum {α κ : Type*} [Fintype κ] [DecidableEq κ]
    (ℱ : Set (α → ℝ)) (x : κ → α) :
    absEmpiricalRademacherComplexity ℱ x =
      𝔼 ε : κ → ℤˣ, sSup ((fun f ↦ |radSum ε (f ∘ x)|) '' ℱ) := by
  rw [absEmpiricalRademacherComplexity_def,
    univ_pi_units_congr' (Classical.decEq κ) ‹DecidableEq κ›]; rfl

private lemma rad_eq_radSum {κ : Type*} [Fintype κ] [DecidableEq κ] (T : Set (κ → ℝ)) :
    rademacherComplexity T = 𝔼 ε : κ → ℤˣ, sSup ((fun v ↦ radSum ε v) '' T) := by
  rw [rademacherComplexity_def, univ_pi_units_congr' (Classical.decEq κ) ‹DecidableEq κ›]

private lemma real_sSup_add {A B : Set ℝ} (hA : A.Nonempty) (hbA : BddAbove A)
    (hB : B.Nonempty) (hbB : BddAbove B) : sSup (A + B) = sSup A + sSup B := by
  have hbAB : BddAbove (A + B) :=
    ⟨sSup A + sSup B, fun _ ⟨a, ha, b, hb, h⟩ ↦ h ▸ add_le_add (le_csSup hbA ha) (le_csSup hbB hb)⟩
  refine le_antisymm (csSup_le (hA.add hB) fun _ ⟨a, ha, b, hb, h⟩ ↦
      h ▸ add_le_add (le_csSup hbA ha) (le_csSup hbB hb)) (le_of_forall_pos_le_add fun ε hε ↦ ?_)
  obtain ⟨a, ha, hA'⟩ := exists_lt_of_lt_csSup hA (sub_lt_self _ (half_pos hε))
  obtain ⟨b, hb, hB'⟩ := exists_lt_of_lt_csSup hB (sub_lt_self _ (half_pos hε))
  linarith [le_csSup hbAB ⟨a, ha, b, hb, rfl⟩]

/-- **Minkowski sum identity** for one-sided empirical Rademacher complexity
(`prop:rr-calculus` (i)). -/
theorem empiricalRademacherComplexity_add_class {α κ : Type*} [Fintype κ]
    {ℱ 𝒢 : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (h𝒢 : 𝒢.Nonempty) {x : κ → α}
    (hbℱ : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    (hb𝒢 : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ C) :
    empiricalRademacherComplexity {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f + g} x =
      empiricalRademacherComplexity ℱ x + empiricalRademacherComplexity 𝒢 x := by
  classical
  rw [empRad_eq_radSum, empRad_eq_radSum, empRad_eq_radSum, ← Finset.expect_add_distrib]
  refine Finset.expect_congr rfl fun ε _ ↦ ?_
  have himg : (fun h : α → ℝ ↦ radSum ε (h ∘ x)) '' {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f + g} =
      (fun f ↦ radSum ε (f ∘ x)) '' ℱ + (fun g ↦ radSum ε (g ∘ x)) '' 𝒢 := by
    ext y; simp only [mem_image, mem_ofPred_eq, Set.mem_add]
    exact ⟨fun ⟨_, ⟨f, hf, g, hg, rfl⟩, h⟩ ↦ ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩,
        h ▸ (radSum_add ε (f ∘ x) (g ∘ x)).symm⟩,
      fun ⟨_, ⟨f, hf, rfl⟩, _, ⟨g, hg, rfl⟩, h⟩ ↦ ⟨f + g, ⟨f, hf, g, hg, rfl⟩,
        h ▸ radSum_add ε (f ∘ x) (g ∘ x)⟩⟩
  rw [himg]
  exact real_sSup_add (hℱ.image _) (bddAbove_radSum hbℱ ε).1
    (h𝒢.image _) (bddAbove_radSum hb𝒢 ε).1

/-- Subadditivity of absolute empirical Rademacher complexity under Minkowski class addition. -/
theorem absEmpiricalRademacherComplexity_add_class_le {α κ : Type*} [Fintype κ]
    {ℱ 𝒢 : Set (α → ℝ)} (hℱ : ℱ.Nonempty) (h𝒢 : 𝒢.Nonempty) {x : κ → α}
    (hbℱ : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    (hb𝒢 : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ C) :
    absEmpiricalRademacherComplexity {h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f + g} x ≤
      absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity 𝒢 x := by
  classical
  rw [absEmpRad_eq_radSum, absEmpRad_eq_radSum, absEmpRad_eq_radSum, ← Finset.expect_add_distrib]
  obtain ⟨f₀, hf₀⟩ := hℱ; obtain ⟨g₀, hg₀⟩ := h𝒢
  have hne : ({h | ∃ f ∈ ℱ, ∃ g ∈ 𝒢, h = f + g} : Set (α → ℝ)).Nonempty :=
    ⟨f₀ + g₀, f₀, hf₀, g₀, hg₀, rfl⟩
  refine Finset.expect_le_expect fun ε _ ↦ csSup_le (hne.image _) ?_
  rintro _ ⟨_, ⟨f, hf, g, hg, rfl⟩, rfl⟩
  have htri : |radSum ε ((f + g) ∘ x)| ≤ |radSum ε (f ∘ x)| + |radSum ε (g ∘ x)| := by
    rw [show (f + g) ∘ x = f ∘ x + g ∘ x from rfl, radSum_add]; exact abs_add_le _ _
  exact htri.trans (add_le_add (le_csSup (bddAbove_radSum hbℱ ε).2 (mem_image_of_mem _ hf))
    (le_csSup (bddAbove_radSum hb𝒢 ε).2 (mem_image_of_mem _ hg)))

/-- Subadditivity of absolute empirical Rademacher complexity under binary union. -/
theorem absEmpiricalRademacherComplexity_union_le {α κ : Type*} [Fintype κ]
    {ℱ 𝒢 : Set (α → ℝ)} {x : κ → α}
    (hbℱ : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    (hb𝒢 : ∃ C, ∀ g ∈ 𝒢, ∀ i : κ, |g (x i)| ≤ C) :
    absEmpiricalRademacherComplexity (ℱ ∪ 𝒢) x ≤
      absEmpiricalRademacherComplexity ℱ x + absEmpiricalRademacherComplexity 𝒢 x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hℱ; · simp
  rcases 𝒢.eq_empty_or_nonempty with rfl | h𝒢; · simp
  rw [absEmpRad_eq_radSum, absEmpRad_eq_radSum, absEmpRad_eq_radSum, ← Finset.expect_add_distrib]
  refine Finset.expect_le_expect fun ε _ ↦ csSup_le ((hℱ.mono subset_union_left).image _) ?_
  have hm1 : 0 ≤ sSup ((fun f ↦ |radSum ε (f ∘ x)|) '' ℱ) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  have hm2 : 0 ≤ sSup ((fun g ↦ |radSum ε (g ∘ x)|) '' 𝒢) :=
    Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  rintro _ ⟨h, hf | hg, rfl⟩
  · exact (le_csSup (bddAbove_radSum hbℱ ε).2 (mem_image_of_mem _ hf)).trans
      (le_add_of_nonneg_right hm2)
  · exact (le_csSup (bddAbove_radSum hb𝒢 ε).2 (mem_image_of_mem _ hg)).trans
      (le_add_of_nonneg_left hm1)

/-- **Coordinatewise Ledoux–Talagrand contraction** on `rademacherComplexity` (`Set (κ → ℝ)`). -/
theorem rademacherComplexity_comp_coord_lipschitz_le {κ : Type*} [Fintype κ]
    {T : Set (κ → ℝ)} (hbdd : ∃ C, ∀ v ∈ T, ∀ i : κ, |v i| ≤ C)
    {L : ℝ} (hL : 0 ≤ L) (φ : κ → ℝ → ℝ) (hφ : ∀ i a b, |φ i a - φ i b| ≤ L * |a - b|) :
    rademacherComplexity ((fun v i ↦ φ i (v i)) '' T) ≤ L * rademacherComplexity T := by
  classical
  rcases isEmpty_or_nonempty κ with hκ | hκ; · simp
  rcases T.eq_empty_or_nonempty with rfl | hT; · simp
  let Φ : (κ → ℝ) → (κ → ℝ) := fun v i ↦ φ i (v i)
  rw [rad_eq_radSum, rad_eq_radSum]
  have hnn : 0 ≤ (Fintype.card κ : ℝ)⁻¹ := by positivity
  refine le_of_forall_pos_le_add fun η hη ↦ ?_
  have hex : ∀ ε : κ → ℤˣ, ∃ v ∈ T,
      sSup ((fun w ↦ radSum ε w) '' (Φ '' T)) - η < radSum ε (Φ v) := fun ε ↦ by
    obtain ⟨_, ⟨_, ⟨v, hv, rfl⟩, rfl⟩, hlt⟩ :=
      exists_lt_of_lt_csSup ((hT.image Φ).image _) (sub_lt_self _ hη)
    exact ⟨v, hv, hlt⟩
  choose v hv_mem hv_lt using hex
  let T₀ : Finset (κ → ℝ) := Finset.univ.image v
  have hT₀ : T₀.Nonempty := Finset.univ_nonempty.image v
  have hlhs : (𝔼 ε : κ → ℤˣ, sSup ((fun w ↦ radSum ε w) '' (Φ '' T))) - η ≤
      (Fintype.card κ : ℝ)⁻¹ * 𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦
        ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i) := by
    rw [← Finset.expect_const (s := (Finset.univ : Finset (κ → ℤˣ))) Finset.univ_nonempty η,
      ← Finset.expect_sub_distrib, Finset.mul_expect]
    exact Finset.expect_le_expect fun ε _ ↦ (hv_lt ε).le.trans (mul_le_mul_of_nonneg_left
      (Finset.le_sup' (fun t : κ → ℝ ↦ ∑ i, ((ε i : ℤ) : ℝ) * φ i (t i))
        (Finset.mem_image_of_mem v (Finset.mem_univ ε))) hnn)
  have hcontr := expect_sup'_sum_rademacher_lipschitz_le hT₀ hL φ hφ
  have hrhs : (Fintype.card κ : ℝ)⁻¹ *
      (𝔼 ε : κ → ℤˣ, T₀.sup' hT₀ fun t ↦ ∑ i, ((ε i : ℤ) : ℝ) * t i) ≤
      𝔼 ε : κ → ℤˣ, sSup ((fun t ↦ radSum ε t) '' T) := by
    rw [Finset.mul_expect]; refine Finset.expect_le_expect fun ε _ ↦ ?_
    rw [Finset.mul₀_sup' hnn _ T₀ hT₀]; refine (Finset.sup'_le_iff hT₀ _).mpr fun t ht ↦ ?_
    obtain ⟨δ, _, rfl⟩ := Finset.mem_image.mp ht
    exact le_csSup (bddAbove_radSum (x := id) hbdd ε).1 (mem_image_of_mem _ (hv_mem δ))
  have hmid := (mul_le_mul_of_nonneg_left hcontr hnn).trans_eq (mul_left_comm _ L _)
  linarith [hlhs.trans (hmid.trans (mul_le_mul_of_nonneg_left hrhs hL))]

/-- **Bounded multiplier contraction** (`prop:rr-calculus` (ii)). -/
theorem empiricalRademacherComplexity_mul_le {α κ : Type*} [Fintype κ]
    {ℱ : Set (α → ℝ)} {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C)
    (a : α → ℝ) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ i : κ, |a (x i)| ≤ K) :
    empiricalRademacherComplexity ((fun f z ↦ a z * f z) '' ℱ) x ≤
      K * empiricalRademacherComplexity ℱ x := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity,
    empiricalRademacherComplexity_eq_rademacherComplexity, Set.image_image,
    show (fun f i ↦ a (x i) * f (x i)) '' ℱ =
      (fun v i ↦ a (x i) * v i) '' ((fun f i ↦ f (x i)) '' ℱ) by rw [Set.image_image]]
  obtain ⟨C, hC⟩ := hbdd
  refine rademacherComplexity_comp_coord_lipschitz_le ⟨C, fun _ hv i ↦ by
      obtain ⟨f, hf, rfl⟩ := hv; exact hC f hf i⟩ hK (fun i t ↦ a (x i) * t) fun i s t ↦ ?_
  rw [← mul_sub, abs_mul]; exact mul_le_mul_of_nonneg_right (ha i) (abs_nonneg _)

private def sqClamp (R₀ t : ℝ) : ℝ := (max (-R₀) (min R₀ t)) ^ 2

private lemma sqClamp_lip {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (s t : ℝ) :
    |sqClamp R₀ s - sqClamp R₀ t| ≤ 2 * R₀ * |s - t| := by
  dsimp only [sqClamp]; rw [sq_sub_sq, abs_mul]
  have hb : ∀ u, |max (-R₀) (min R₀ u)| ≤ R₀ :=
    fun u ↦ abs_le.mpr ⟨le_max_left _ _, max_le (neg_le_self hR₀) (min_le_left _ _)⟩
  have hcl : |max (-R₀) (min R₀ s) - max (-R₀) (min R₀ t)| ≤ |s - t| :=
    (abs_max_sub_max_le_max (-R₀) (min R₀ s) (-R₀) (min R₀ t)).trans (by
      simpa using (abs_min_sub_min_le_max R₀ s R₀ t).trans (by simp))
  exact mul_le_mul ((abs_add_le _ _).trans (by linarith [hb s, hb t])) hcl (abs_nonneg _)
    (by positivity)

private lemma sqClamp_eq_sq {R₀ t : ℝ} (ht : |t| ≤ R₀) : sqClamp R₀ t = t ^ 2 := by
  obtain ⟨h1, h2⟩ := abs_le.mp ht; simp [sqClamp, min_eq_right h2, max_eq_right h1]

/-- **Squaring contraction** for bounded classes (`prop:rr-calculus` (iii)). -/
theorem empiricalRademacherComplexity_sq_le {α κ : Type*} [Fintype κ]
    {ℋ : Set (α → ℝ)} {x : κ → α} {R₀ : ℝ} (hR₀ : 0 ≤ R₀)
    (hbdd : ∀ h ∈ ℋ, ∀ i : κ, |h (x i)| ≤ R₀) :
    empiricalRademacherComplexity ((fun h z ↦ (h z) ^ 2) '' ℋ) x ≤
      2 * R₀ * empiricalRademacherComplexity ℋ x := by
  rw [empiricalRademacherComplexity_eq_rademacherComplexity,
    empiricalRademacherComplexity_eq_rademacherComplexity, Set.image_image]
  have himg : (fun h i ↦ (h (x i)) ^ 2) '' ℋ =
      (fun v i ↦ sqClamp R₀ (v i)) '' ((fun h i ↦ h (x i)) '' ℋ) := by
    rw [Set.image_image]; ext w; simp only [mem_image]
    exact exists_congr fun h ↦ and_congr_right fun hh ↦ by
      rw [show (fun i ↦ sqClamp R₀ (h (x i))) = fun i ↦ (h (x i)) ^ 2 from
        funext fun i ↦ sqClamp_eq_sq (hbdd h hh i)]
  rw [himg]
  exact rademacherComplexity_comp_coord_lipschitz_le
    ⟨R₀, fun _ hv i ↦ by obtain ⟨h, hh, rfl⟩ := hv; exact hbdd h hh i⟩ (by positivity)
    (fun _ t ↦ sqClamp R₀ t) (fun _ ↦ sqClamp_lip hR₀)

/-- **Shifted quadratic residual contraction** (`prop:rr-calculus` (iii)). -/
theorem empiricalRademacherComplexity_sq_sub_le {α κ : Type*} [Fintype κ]
    {ℋ : Set (α → ℝ)} {x : κ → α} {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (hB : 0 ≤ B)
    (hbdd : ∀ h ∈ ℋ, ∀ i : κ, |h (x i)| ≤ R₀) (f : α → ℝ) (hf : ∀ i : κ, |f (x i)| ≤ B) :
    empiricalRademacherComplexity ((fun h z ↦ (h z - f z) ^ 2 - (f z) ^ 2) '' ℋ) x ≤
      2 * (R₀ + B) * empiricalRademacherComplexity ℋ x := by
  rcases ℋ.eq_empty_or_nonempty with rfl | hℋ; · simp
  let ℋsq : Set (α → ℝ) := (fun h z ↦ (h z) ^ 2) '' ℋ
  let ℋlin : Set (α → ℝ) := (fun h z ↦ (-2 * f z) * h z) '' ℋ
  have hsub : (fun h z ↦ (h z - f z) ^ 2 - (f z) ^ 2) '' ℋ ⊆
      {g | ∃ u ∈ ℋsq, ∃ v ∈ ℋlin, g = u + v} := fun _ ⟨h, hh, hEq⟩ ↦
    ⟨_, ⟨h, hh, rfl⟩, _, ⟨h, hh, rfl⟩, hEq ▸ funext fun z ↦ by simp only [Pi.add_apply]; ring⟩
  have hb1 : ∃ C, ∀ g ∈ ℋsq, ∀ i : κ, |g (x i)| ≤ C := by
    refine ⟨R₀ ^ 2, ?_⟩; rintro _ ⟨h, hh, rfl⟩ i
    rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd h hh i) 2
  have hb2 : ∃ C, ∀ g ∈ ℋlin, ∀ i : κ, |g (x i)| ≤ C := by
    refine ⟨2 * B * R₀, ?_⟩; rintro _ ⟨h, hh, rfl⟩ i
    rw [abs_mul, abs_mul, abs_neg, abs_of_nonneg zero_le_two]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hf i) zero_le_two) (hbdd h hh i)
      (abs_nonneg _) (by positivity)
  have hbSum : ∃ C, ∀ g ∈ {g | ∃ u ∈ ℋsq, ∃ v ∈ ℋlin, g = u + v}, ∀ i : κ, |g (x i)| ≤ C := by
    obtain ⟨C₁, h1⟩ := hb1; obtain ⟨C₂, h2⟩ := hb2
    refine ⟨C₁ + C₂, ?_⟩; rintro _ ⟨u, hu, v, hv, rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add (h1 u hu i) (h2 v hv i))
  have hmono := empiricalRademacherComplexity_mono hsub hbSum
  have hadd := empiricalRademacherComplexity_add_class (hℋ.image (fun h z ↦ (h z) ^ 2))
    (hℋ.image (fun h z ↦ (-2 * f z) * h z)) hb1 hb2
  have hsq := empiricalRademacherComplexity_sq_le hR₀ hbdd
  have hlin := empiricalRademacherComplexity_mul_le ⟨R₀, hbdd⟩ (fun z ↦ -2 * f z) (K := 2 * B)
    (by positivity) fun i ↦ by
      rw [abs_mul, abs_neg, abs_of_nonneg zero_le_two]
      exact mul_le_mul_of_nonneg_left (hf i) zero_le_two
  linarith

/-- **Unshifted quadratic residual contraction** (`prop:rr-calculus` (iii)). -/
theorem empiricalRademacherComplexity_sub_sq_le {α κ : Type*} [Fintype κ]
    {ℋ : Set (α → ℝ)} {x : κ → α} {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (hB : 0 ≤ B)
    (hbdd : ∀ h ∈ ℋ, ∀ i : κ, |h (x i)| ≤ R₀) (f : α → ℝ) (hf : ∀ i : κ, |f (x i)| ≤ B) :
    empiricalRademacherComplexity ((fun h z ↦ (h z - f z) ^ 2) '' ℋ) x ≤
      2 * (R₀ + B) * empiricalRademacherComplexity ℋ x := by
  have himg : (fun h z ↦ (h z - f z) ^ 2) '' ℋ =
      (· + fun z ↦ (f z) ^ 2) '' ((fun h z ↦ (h z - f z) ^ 2 - (f z) ^ 2) '' ℋ) := by
    rw [Set.image_image]; ext g; simp only [mem_image]
    exact exists_congr fun h ↦ and_congr_right fun _ ↦
      ⟨fun hEq ↦ hEq ▸ funext fun z ↦ by simp, fun hEq ↦ hEq ▸ funext fun z ↦ by simp⟩
  have hbdd_shift : ∃ C, ∀ g ∈ (fun h z ↦ (h z - f z) ^ 2 - (f z) ^ 2) '' ℋ,
      ∀ i : κ, |g (x i)| ≤ C := by
    refine ⟨(R₀ + B) ^ 2 + B ^ 2, ?_⟩; rintro _ ⟨h, hh, rfl⟩ i
    refine (abs_sub _ _).trans (add_le_add ?_ ?_)
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hbdd h hh i) (hf i))) 2
    · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf i) 2
  rw [himg, empiricalRademacherComplexity_translate hbdd_shift]
  exact empiricalRademacherComplexity_sq_sub_le hR₀ hB hbdd f hf

private lemma ae_pi_mem_of_ae {α κ : Type*} [MeasurableSpace α] [Fintype κ]
    (P : Measure α) [IsProbabilityMeasure P] {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) :
    ∀ᵐ x : κ → α ∂Measure.pi (fun _ : κ ↦ P), ∀ i : κ, x i ∈ Ω :=
  ae_all_iff.mpr fun i ↦ ae_of_ae_map (measurable_pi_apply i).aemeasurable
    ((measurePreserving_eval (fun _ : κ ↦ P) i).map_eq.symm ▸ hsupp)

private lemma empRad_eq_of_pointwiseDense_on {α κ : Type*} [Fintype κ]
    {ℱ ℱ₀ : Set (α → ℝ)} (hsub : ℱ₀ ⊆ ℱ)
    (hdense : ∀ f ∈ ℱ, ∃ u : ℕ → α → ℝ, (∀ k, u k ∈ ℱ₀) ∧
      ∀ z, Tendsto (fun k ↦ u k z) atTop (𝓝 (f z)))
    {x : κ → α} (hbdd : ∃ C, ∀ f ∈ ℱ, ∀ i : κ, |f (x i)| ≤ C) :
    empiricalRademacherComplexity ℱ x = empiricalRademacherComplexity ℱ₀ x := by
  classical
  rcases ℱ.eq_empty_or_nonempty with rfl | hne; · simp [subset_empty_iff.mp hsub]
  have hne₀ : ℱ₀.Nonempty := let ⟨f, hf⟩ := hne; let ⟨u, hu, _⟩ := hdense f hf; ⟨u 0, hu 0⟩
  rw [empRad_eq_radSum, empRad_eq_radSum]
  refine Finset.expect_congr rfl fun ε _ ↦ le_antisymm (csSup_le (hne.image _) ?_)
    (csSup_le_csSup (bddAbove_radSum hbdd ε).1 (hne₀.image _) (image_mono hsub))
  rintro _ ⟨f, hf, rfl⟩; obtain ⟨u, hu, hlim⟩ := hdense f hf
  exact le_of_tendsto (tendsto_const_nhds.mul (tendsto_finsetSum Finset.univ fun i _ ↦
    tendsto_const_nhds.mul (hlim (x i)))) (Eventually.of_forall fun k ↦
      le_csSup ((bddAbove_radSum hbdd ε).1.mono (image_mono hsub)) (mem_image_of_mem _ (hu k)))

private lemma integrable_empRad_of_pointwiseDense_on {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℱ : Set (α → ℝ)} (hsep : HasCountablePointwiseDense ℱ)
    (hmeas : ∀ f ∈ ℱ, Measurable f) {C : ℝ} (hC : 0 ≤ C) (hbdd : ∀ f ∈ ℱ, ∀ z ∈ Ω, |f z| ≤ C) :
    Integrable (empiricalRademacherComplexity ℱ : (κ → α) → ℝ) (Measure.pi fun _ : κ ↦ P) := by
  let μ : Measure (κ → α) := Measure.pi fun _ : κ ↦ P
  rcases ℱ.eq_empty_or_nonempty with rfl | _
  · simp [show (empiricalRademacherComplexity ∅ : (κ → α) → ℝ) = 0 from
      funext empiricalRademacherComplexity_empty]
  rw [hasCountablePointwiseDense_def] at hsep; obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
  have hpi := ae_pi_mem_of_ae (κ := κ) P hsupp
  have heq : (empiricalRademacherComplexity ℱ : (κ → α) → ℝ) =ᵐ[μ]
      empiricalRademacherComplexity ℱ₀ := hpi.mono fun x hx ↦
    empRad_eq_of_pointwiseDense_on hsub hlim ⟨C, fun f hf i ↦ hbdd f hf (x i) (hx i)⟩
  have hm₀ := measurable_empiricalRademacherComplexity (κ := κ) hcnt fun f hf ↦ hmeas f (hsub hf)
  refine (Integrable.of_bound hm₀.aestronglyMeasurable C (hpi.mono fun x hx ↦ ?_)).congr heq.symm
  have hbx : ∃ B, ∀ f ∈ ℱ₀, ∀ i : κ, |f (x i)| ≤ B :=
    ⟨C, fun f hf i ↦ hbdd f (hsub hf) (x i) (hx i)⟩
  rw [Real.norm_of_nonneg (empiricalRademacherComplexity_nonneg hbx)]
  exact (empiricalRademacherComplexity_le_absEmpiricalRademacherComplexity hbx).trans
    (absEmpiricalRademacherComplexity_le_of_bdd hC fun f hf i ↦ hbdd f (hsub hf) (x i) (hx i))

private lemma populationRademacherComplexity_comp_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    (C : ℝ) (hC : 0 ≤ C) (hbdd : ∀ f ∈ ℱ, ∀ z ∈ Ω, |f z| ≤ C)
    (Φ : α → ℝ → ℝ) (hcont : ∀ z, Continuous (Φ z))
    (hΦ_meas : ∀ f ∈ ℱ, Measurable fun z ↦ Φ z (f z))
    (C' : ℝ) (hC' : 0 ≤ C') (hbdd' : ∀ f ∈ ℱ, ∀ z ∈ Ω, |Φ z (f z)| ≤ C')
    {K : ℝ} (hemp : ∀ x : κ → α, (∀ i, x i ∈ Ω) →
      empiricalRademacherComplexity ((fun f z ↦ Φ z (f z)) '' ℱ) x ≤
        K * empiricalRademacherComplexity ℱ x) :
    populationRademacherComplexity κ P ((fun f z ↦ Φ z (f z)) '' ℱ) ≤
      K * populationRademacherComplexity κ P ℱ := by
  let 𝒢 : Set (α → ℝ) := (fun f z ↦ Φ z (f z)) '' ℱ
  have hsep_𝒢 : HasCountablePointwiseDense 𝒢 := by
    rw [hasCountablePointwiseDense_def] at hsep ⊢; obtain ⟨ℱ₀, hsub, hcnt, hlim⟩ := hsep
    refine ⟨(fun f z ↦ Φ z (f z)) '' ℱ₀, image_mono hsub, hcnt.image _, fun _ ⟨f, hf, h⟩ ↦ ?_⟩
    obtain ⟨u, hu, huf⟩ := hlim f hf
    exact ⟨fun k z ↦ Φ z (u k z), fun k ↦ mem_image_of_mem _ (hu k),
      fun z ↦ h ▸ (hcont z).continuousAt.tendsto.comp (huf z)⟩
  have hint_ℱ := integrable_empRad_of_pointwiseDense_on P κ hsupp hsep hmeas hC hbdd
  have hint_𝒢 := integrable_empRad_of_pointwiseDense_on P κ hsupp hsep_𝒢
    (fun _ ⟨f, hf, h⟩ ↦ h ▸ hΦ_meas f hf) hC' fun _ ⟨f, hf, h⟩ z hz ↦ h ▸ hbdd' f hf z hz
  rw [populationRademacherComplexity_def, populationRademacherComplexity_def, ← integral_const_mul]
  exact integral_mono_ae hint_𝒢 (hint_ℱ.const_mul K)
    ((ae_pi_mem_of_ae P hsupp).mono fun x hx ↦ hemp x hx)

/-- Population version of bounded multiplier contraction over $P^{\otimes \kappa}$. -/
theorem populationRademacherComplexity_mul_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℱ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℱ) (hmeas : ∀ f ∈ ℱ, Measurable f)
    {C : ℝ} (hbdd : ∀ f ∈ ℱ, ∀ z ∈ Ω, |f z| ≤ C)
    {a : α → ℝ} (ha_meas : Measurable a) {K : ℝ} (hK : 0 ≤ K) (ha : ∀ z ∈ Ω, |a z| ≤ K) :
    populationRademacherComplexity κ P ((fun f z ↦ a z * f z) '' ℱ) ≤
      K * populationRademacherComplexity κ P ℱ :=
  populationRademacherComplexity_comp_le P κ hsupp hsep hmeas (max C 0) (le_max_right C 0)
    (fun f hf z hz ↦ (hbdd f hf z hz).trans (le_max_left C 0))
    (fun z t ↦ a z * t) (fun _ ↦ continuous_const.mul continuous_id)
    (fun f hf ↦ ha_meas.mul (hmeas f hf)) (K * max C 0) (by positivity)
    (fun f hf z hz ↦ by
      rw [abs_mul]
      exact mul_le_mul (ha z hz) ((hbdd f hf z hz).trans (le_max_left C 0)) (abs_nonneg _) hK)
    fun x hx ↦ empiricalRademacherComplexity_mul_le ⟨C, fun f hf i ↦ hbdd f hf (x i) (hx i)⟩
      a hK fun i ↦ ha (x i) (hx i)

/-- Population version of squaring contraction over $P^{\otimes \kappa}$. -/
theorem populationRademacherComplexity_sq_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℋ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {R₀ : ℝ} (hR₀ : 0 ≤ R₀) (hbdd : ∀ h ∈ ℋ, ∀ z ∈ Ω, |h z| ≤ R₀) :
    populationRademacherComplexity κ P ((fun h z ↦ (h z) ^ 2) '' ℋ) ≤
      2 * R₀ * populationRademacherComplexity κ P ℋ :=
  populationRademacherComplexity_comp_le P κ hsupp hsep hmeas R₀ hR₀ hbdd
    (fun _ t ↦ t ^ 2) (fun _ ↦ continuous_pow 2) (fun h hh ↦ (hmeas h hh).pow_const 2)
    (R₀ ^ 2) (by positivity) (fun h hh z hz ↦ by
      rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hbdd h hh z hz) 2)
    fun x hx ↦ empiricalRademacherComplexity_sq_le hR₀ fun h hh i ↦ hbdd h hh (x i) (hx i)

/-- Population version of shifted quadratic residual contraction over $P^{\otimes \kappa}$. -/
theorem populationRademacherComplexity_sq_sub_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℋ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (hB : 0 ≤ B) (hbdd : ∀ h ∈ ℋ, ∀ z ∈ Ω, |h z| ≤ R₀)
    {f : α → ℝ} (hf_meas : Measurable f) (hf : ∀ z ∈ Ω, |f z| ≤ B) :
    populationRademacherComplexity κ P ((fun h z ↦ (h z - f z) ^ 2 - (f z) ^ 2) '' ℋ) ≤
      2 * (R₀ + B) * populationRademacherComplexity κ P ℋ :=
  populationRademacherComplexity_comp_le P κ hsupp hsep hmeas R₀ hR₀ hbdd
    (fun z t ↦ (t - f z) ^ 2 - (f z) ^ 2)
    (fun _ ↦ ((continuous_id.sub continuous_const).pow 2).sub continuous_const)
    (fun h hh ↦ (((hmeas h hh).sub hf_meas).pow_const 2).sub (hf_meas.pow_const 2))
    ((R₀ + B) ^ 2 + B ^ 2) (by positivity) (fun h hh z hz ↦ by
      refine (abs_sub _ _).trans (add_le_add ?_ ?_)
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _)
          ((abs_sub _ _).trans (add_le_add (hbdd h hh z hz) (hf z hz))) 2
      · rw [abs_pow]; exact pow_le_pow_left₀ (abs_nonneg _) (hf z hz) 2)
    fun x hx ↦ empiricalRademacherComplexity_sq_sub_le hR₀ hB
      (fun h hh i ↦ hbdd h hh (x i) (hx i)) f fun i ↦ hf (x i) (hx i)

/-- Population version of unshifted quadratic residual contraction over $P^{\otimes \kappa}$. -/
theorem populationRademacherComplexity_sub_sq_le {α : Type*} [MeasurableSpace α]
    (P : Measure α) [IsProbabilityMeasure P] (κ : Type*) [Fintype κ]
    {Ω : Set α} (hsupp : ∀ᵐ z ∂P, z ∈ Ω) {ℋ : Set (α → ℝ)}
    (hsep : HasCountablePointwiseDense ℋ) (hmeas : ∀ h ∈ ℋ, Measurable h)
    {R₀ B : ℝ} (hR₀ : 0 ≤ R₀) (hB : 0 ≤ B) (hbdd : ∀ h ∈ ℋ, ∀ z ∈ Ω, |h z| ≤ R₀)
    {f : α → ℝ} (hf_meas : Measurable f) (hf : ∀ z ∈ Ω, |f z| ≤ B) :
    populationRademacherComplexity κ P ((fun h z ↦ (h z - f z) ^ 2) '' ℋ) ≤
      2 * (R₀ + B) * populationRademacherComplexity κ P ℋ :=
  populationRademacherComplexity_comp_le P κ hsupp hsep hmeas R₀ hR₀ hbdd
    (fun z t ↦ (t - f z) ^ 2) (fun _ ↦ (continuous_id.sub continuous_const).pow 2)
    (fun h hh ↦ ((hmeas h hh).sub hf_meas).pow_const 2) ((R₀ + B) ^ 2) (by positivity)
    (fun h hh z hz ↦ by
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _)
        ((abs_sub _ _).trans (add_le_add (hbdd h hh z hz) (hf z hz))) 2)
    fun x hx ↦ empiricalRademacherComplexity_sub_sq_le hR₀ hB
      (fun h hh i ↦ hbdd h hh (x i) (hx i)) f fun i ↦ hf (x i) (hx i)

end RademacherCalculus

/-! ### 2. Bounded-Weight Ridge Classes and Bounded-Bias Complexity Bound -/

section RidgeClasses

/-- Bounded-weight ridge activation class $\mathcal{R}_{B_w}(\varphi)$. -/
def boundedRidgeClass (d : ℕ) (φ : ℝ → ℝ) (Bw : ℝ) : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)}

/-- Definitional expansion of `boundedRidgeClass`. -/
lemma boundedRidgeClass_def (d : ℕ) (φ : ℝ → ℝ) (Bw : ℝ) :
    boundedRidgeClass d φ Bw = {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖w‖ ≤ Bw ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)} := by rfl

/-- Membership characterization for `boundedRidgeClass`. -/
@[simp, grind =] theorem mem_boundedRidgeClass {d : ℕ} {φ : ℝ → ℝ} {Bw : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ boundedRidgeClass d φ Bw ↔
      ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b) :=
  Iff.rfl

/-- Doubly bounded ridge activation class $\mathcal{R}_{B_w, B_b}(\varphi)$. -/
def doublyBoundedRidgeClass (d : ℕ) (φ : ℝ → ℝ) (Bw Bb : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
    ‖w‖ ≤ Bw ∧ |b| ≤ Bb ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)}

/-- Definitional expansion of `doublyBoundedRidgeClass`. -/
lemma doublyBoundedRidgeClass_def (d : ℕ) (φ : ℝ → ℝ) (Bw Bb : ℝ) :
    doublyBoundedRidgeClass d φ Bw Bb = {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
      ‖w‖ ≤ Bw ∧ |b| ≤ Bb ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)} := by rfl

/-- Membership characterization for `doublyBoundedRidgeClass`. -/
@[simp, grind =] theorem mem_doublyBoundedRidgeClass {d : ℕ} {φ : ℝ → ℝ} {Bw Bb : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ doublyBoundedRidgeClass d φ Bw Bb ↔
      ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
        ‖w‖ ≤ Bw ∧ |b| ≤ Bb ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b) := Iff.rfl

/-- Bounded-weight ridge derivative dictionary $\partial^\beta \mathbb{D}_{\sigma, B_w}$. -/
def boundedRidgeDerivDict (d : ℕ) (σ : ℝ → ℝ) (Bw : ℝ) (β : Fin d → ℕ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
    f = fun z ↦ (∏ j : Fin d, (w.ofLp j) ^ (β j)) *
      iteratedDeriv (∑ j : Fin d, β j) σ (⟪w, z⟫_ℝ + b)}

/-- Definitional expansion of `boundedRidgeDerivDict`. -/
lemma boundedRidgeDerivDict_def (d : ℕ) (σ : ℝ → ℝ) (Bw : ℝ) (β : Fin d → ℕ) :
    boundedRidgeDerivDict d σ Bw β = {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
      f = fun z ↦ (∏ j : Fin d, (w.ofLp j) ^ (β j)) *
        iteratedDeriv (∑ j : Fin d, β j) σ (⟪w, z⟫_ℝ + b)} := by rfl

/-- Membership characterization for `boundedRidgeDerivDict`. -/
@[simp, grind =] theorem mem_boundedRidgeDerivDict {d : ℕ} {σ : ℝ → ℝ} {Bw : ℝ}
    {β : Fin d → ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ} :
    f ∈ boundedRidgeDerivDict d σ Bw β ↔
      ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
        f = fun z ↦ (∏ j : Fin d, (w.ofLp j) ^ (β j)) *
          iteratedDeriv (∑ j : Fin d, β j) σ (⟪w, z⟫_ℝ + b) := Iff.rfl

/-- Inclusion of `doublyBoundedRidgeClass` into `boundedRidgeClass`. -/
theorem doublyBoundedRidgeClass_subset_boundedRidgeClass (d : ℕ) (φ : ℝ → ℝ) (Bw Bb : ℝ) :
    doublyBoundedRidgeClass d φ Bw Bb ⊆ boundedRidgeClass d φ Bw :=
  fun _ ⟨w, b, hw, _, h⟩ ↦ ⟨w, b, hw, h⟩

/-- Monotonicity of `boundedRidgeClass` in $B_w$. -/
theorem boundedRidgeClass_mono {d : ℕ} {φ : ℝ → ℝ} {Bw Bw' : ℝ} (hBw : Bw ≤ Bw') :
    boundedRidgeClass d φ Bw ⊆ boundedRidgeClass d φ Bw' :=
  fun _ ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw.trans hBw, h⟩

/-- Monotonicity of `doublyBoundedRidgeClass` in $(B_w, B_b)$. -/
theorem doublyBoundedRidgeClass_mono {d : ℕ} {φ : ℝ → ℝ} {Bw Bw' Bb Bb' : ℝ}
    (hBw : Bw ≤ Bw') (hBb : Bb ≤ Bb') :
    doublyBoundedRidgeClass d φ Bw Bb ⊆ doublyBoundedRidgeClass d φ Bw' Bb' :=
  fun _ ⟨w, b, hw, hb, h⟩ ↦ ⟨w, b, hw.trans hBw, hb.trans hBb, h⟩

/-- Monotonicity of `boundedRidgeDerivDict` in $B_w$. -/
theorem boundedRidgeDerivDict_mono {d : ℕ} {σ : ℝ → ℝ} {Bw Bw' : ℝ} {β : Fin d → ℕ}
    (hBw : Bw ≤ Bw') : boundedRidgeDerivDict d σ Bw β ⊆ boundedRidgeDerivDict d σ Bw' β :=
  fun _ ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw.trans hBw, h⟩

/-- `boundedRidgeClass d φ Bw` is nonempty iff $B_w \ge 0$. -/
@[simp] theorem boundedRidgeClass_nonempty_iff {d : ℕ} {φ : ℝ → ℝ} {Bw : ℝ} :
    (boundedRidgeClass d φ Bw).Nonempty ↔ 0 ≤ Bw :=
  ⟨fun ⟨_, w, _, hw, _⟩ ↦ (norm_nonneg w).trans hw,
   fun hBw ↦ ⟨_, 0, 0, by simpa using hBw, rfl⟩⟩

/-- `doublyBoundedRidgeClass d φ Bw Bb` is nonempty iff $B_w \ge 0$ and $B_b \ge 0$. -/
@[simp] theorem doublyBoundedRidgeClass_nonempty_iff {d : ℕ} {φ : ℝ → ℝ} {Bw Bb : ℝ} :
    (doublyBoundedRidgeClass d φ Bw Bb).Nonempty ↔ 0 ≤ Bw ∧ 0 ≤ Bb :=
  ⟨fun ⟨_, w, b, hw, hb, _⟩ ↦ ⟨(norm_nonneg w).trans hw, (abs_nonneg b).trans hb⟩,
   fun ⟨hBw, hBb⟩ ↦ ⟨_, 0, 0, by simpa using hBw, by simpa using hBb, rfl⟩⟩

/-- `boundedRidgeDerivDict d σ Bw β` is nonempty iff $B_w \ge 0$. -/
@[simp] theorem boundedRidgeDerivDict_nonempty_iff {d : ℕ} {σ : ℝ → ℝ} {Bw : ℝ}
    {β : Fin d → ℕ} : (boundedRidgeDerivDict d σ Bw β).Nonempty ↔ 0 ≤ Bw :=
  ⟨fun ⟨_, w, _, hw, _⟩ ↦ (norm_nonneg w).trans hw,
   fun hBw ↦ ⟨_, 0, 0, by simpa using hBw, rfl⟩⟩

/-- Every continuous `φ` gives a pointwise-separable `boundedRidgeClass`. -/
theorem hasCountablePointwiseDense_boundedRidgeClass (d : ℕ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (Bw : ℝ) : HasCountablePointwiseDense (boundedRidgeClass d φ Bw) := by
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p z ↦ φ (⟪p.1, z⟫_ℝ + p.2)
  have heq : Φ '' {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ≤ Bw} = boundedRidgeClass d φ Bw := by
    ext f; simp only [mem_image, mem_ofPred_eq, mem_boundedRidgeClass, Prod.exists, Φ]
    exact ⟨fun ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw, h.symm⟩, fun ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw, h.symm⟩⟩
  exact heq ▸ hasCountablePointwiseDense_image_of_continuous _ Φ fun _ ↦
    hφ.comp ((continuous_fst.inner continuous_const).add continuous_snd)

/-- Every continuous `φ` gives a pointwise-separable `doublyBoundedRidgeClass`. -/
theorem hasCountablePointwiseDense_doublyBoundedRidgeClass (d : ℕ) {φ : ℝ → ℝ}
    (hφ : Continuous φ) (Bw Bb : ℝ) :
    HasCountablePointwiseDense (doublyBoundedRidgeClass d φ Bw Bb) := by
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p z ↦ φ (⟪p.1, z⟫_ℝ + p.2)
  have heq : Φ '' {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ≤ Bw ∧ |p.2| ≤ Bb} =
      doublyBoundedRidgeClass d φ Bw Bb := by
    ext f; simp only [mem_image, mem_ofPred_eq, mem_doublyBoundedRidgeClass, Prod.exists, Φ]
    exact ⟨fun ⟨w, b, ⟨hw, hb⟩, h⟩ ↦ ⟨w, b, hw, hb, h.symm⟩,
      fun ⟨w, b, hw, hb, h⟩ ↦ ⟨w, b, ⟨hw, hb⟩, h.symm⟩⟩
  exact heq ▸ hasCountablePointwiseDense_image_of_continuous _ Φ fun _ ↦
    hφ.comp ((continuous_fst.inner continuous_const).add continuous_snd)

/-- Continuous iterated derivative gives a pointwise-separable `boundedRidgeDerivDict`. -/
theorem hasCountablePointwiseDense_boundedRidgeDerivDict (d : ℕ) {σ : ℝ → ℝ} (Bw : ℝ)
    (β : Fin d → ℕ) (hcont : Continuous (iteratedDeriv (∑ j : Fin d, β j) σ)) :
    HasCountablePointwiseDense (boundedRidgeDerivDict d σ Bw β) := by
  let Φ : EuclideanSpace ℝ (Fin d) × ℝ → EuclideanSpace ℝ (Fin d) → ℝ :=
    fun p z ↦ (∏ j : Fin d, (p.1.ofLp j) ^ (β j)) *
      iteratedDeriv (∑ j : Fin d, β j) σ (⟪p.1, z⟫_ℝ + p.2)
  have heq : Φ '' {p : EuclideanSpace ℝ (Fin d) × ℝ | ‖p.1‖ ≤ Bw} =
      boundedRidgeDerivDict d σ Bw β := by
    ext f; simp only [mem_image, mem_ofPred_eq, mem_boundedRidgeDerivDict, Prod.exists, Φ]
    exact ⟨fun ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw, h.symm⟩, fun ⟨w, b, hw, h⟩ ↦ ⟨w, b, hw, h.symm⟩⟩
  exact heq ▸ hasCountablePointwiseDense_image_of_continuous _ Φ fun _ ↦
    (continuous_finsetProd _ fun j _ ↦
      ((PiLp.continuous_apply 2 (fun _ : Fin d ↦ ℝ) j).comp continuous_fst).pow (β j)).mul
      (hcont.comp ((continuous_fst.inner continuous_const).add continuous_snd))

private lemma expect_sign_mul_sign {κ : Type*} [Fintype κ] [DecidableEq κ] (i j : κ) :
    (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) = if i = j then 1 else 0 := by
  split_ifs with hij
  · subst hij
    have h1 : ∀ ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε i : ℤ) : ℝ) = 1 :=
      fun ε ↦ by rcases Int.units_eq_one_or (ε i) with h | h <;> simp [h]
    simp [h1]
  · let flip : (κ → ℤˣ) → (κ → ℤˣ) := fun ε ↦ Function.update ε i (-ε i)
    have hinv : Function.Involutive flip :=
      fun ε ↦ by ext k; by_cases hk : k = i <;> simp [flip, hk]
    have heq : (𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) =
        -(𝔼 ε : κ → ℤˣ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) := by
      rw [← Finset.expect_neg_distrib]
      exact Fintype.expect_equiv hinv.toPerm _ _ fun ε ↦ by simp [flip, Ne.symm hij]
    linarith

private lemma expect_sq_sum_sign_smul_norm {d : ℕ} {κ : Type*} [Fintype κ] [DecidableEq κ]
    (x : κ → EuclideanSpace ℝ (Fin d)) :
    (𝔼 ε : κ → ℤˣ, ‖∑ i : κ, ((ε i : ℤ) : ℝ) • x i‖ ^ 2) = ∑ i : κ, ‖x i‖ ^ 2 := by
  have hexp : ∀ ε : κ → ℤˣ, ‖∑ i : κ, ((ε i : ℤ) : ℝ) • x i‖ ^ 2 =
      ∑ i : κ, ∑ j : κ, (((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ)) * ⟪x i, x j⟫_ℝ := fun ε ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_; rw [real_inner_smul_left, real_inner_smul_right]; ring
  simp_rw [hexp, Finset.expect_sum_comm, ← Finset.expect_mul, expect_sign_mul_sign]
  simp

private lemma expect_sq_sum_sign {κ : Type*} [Fintype κ] [DecidableEq κ] :
    (𝔼 ε : κ → ℤˣ, (∑ i : κ, ((ε i : ℤ) : ℝ)) ^ 2) = (Fintype.card κ : ℝ) := by
  have hexp : ∀ ε : κ → ℤˣ, (∑ i : κ, ((ε i : ℤ) : ℝ)) ^ 2 =
      ∑ i : κ, ∑ j : κ, ((ε i : ℤ) : ℝ) * ((ε j : ℤ) : ℝ) :=
    fun ε ↦ by rw [sq, Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ ↦ Finset.mul_sum _ _ _
  simp_rw [hexp, Finset.expect_sum_comm, expect_sign_mul_sign]; simp

private lemma expect_le_sqrt_expect_sq {ι : Type*} [Fintype ι] [Nonempty ι] {g : ι → ℝ} :
    (𝔼 j : ι, g j) ≤ √(𝔼 j : ι, (g j) ^ 2) := by
  have hpos : (0 : ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  refine Real.le_sqrt_of_sq_le ?_
  rw [Fintype.expect_eq_sum_div_card, Fintype.expect_eq_sum_div_card, div_pow,
    div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset ι)) (f := g)
  rw [Finset.card_univ] at hcs; exact (mul_le_mul_of_nonneg_right hcs hpos.le).trans_eq (by ring)

private lemma absEmpRad_singleton_const_le {α κ : Type*} [Fintype κ] [Nonempty κ]
    (c : ℝ) (x : κ → α) :
    absEmpiricalRademacherComplexity {fun _ ↦ c} x ≤ |c| / √(Fintype.card κ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  rw [absEmpRad_eq_radSum]
  have hterm : ∀ ε : κ → ℤˣ, sSup ((fun f : α → ℝ ↦ |radSum ε (f ∘ x)|) '' {fun _ ↦ c}) =
      |c| * (Fintype.card κ : ℝ)⁻¹ * |∑ i : κ, ((ε i : ℤ) : ℝ)| := fun ε ↦ by
    rw [Set.image_singleton, csSup_singleton, radSum]
    simp_rw [Function.comp_apply, ← Finset.sum_mul, ← mul_assoc, abs_mul,
      abs_of_nonneg (inv_nonneg.mpr hpos.le)]; ring
  simp_rw [hterm, ← Finset.mul_expect]
  have hkh : (𝔼 ε : κ → ℤˣ, |∑ i : κ, ((ε i : ℤ) : ℝ)|) ≤ √(Fintype.card κ) :=
    expect_le_sqrt_expect_sq.trans (by simp_rw [sq_abs, expect_sq_sum_sign, le_rfl])
  refine (mul_le_mul_of_nonneg_left hkh (by positivity)).trans_eq ?_
  have hsq : √(Fintype.card κ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv : (Fintype.card κ : ℝ)⁻¹ * √(Fintype.card κ : ℝ) = (√(Fintype.card κ : ℝ))⁻¹ := by
    refine (inv_mul_eq_iff_eq_mul₀ hpos.ne').mpr ?_
    calc √(Fintype.card κ : ℝ)
        = (√(Fintype.card κ : ℝ))⁻¹ * (√(Fintype.card κ : ℝ) * √(Fintype.card κ : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
      _ = (Fintype.card κ : ℝ) * (√(Fintype.card κ : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le, mul_comm]
  rw [mul_assoc, div_eq_mul_inv, hinv]

private lemma cauchy_schwarz_two {a b u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hu : 0 ≤ u)
    (hv : 0 ≤ v) : a * u + b * v ≤ √(a ^ 2 + b ^ 2) * √(u ^ 2 + v ^ 2) := by
  refine (sq_le_sq₀ (by positivity) (by positivity)).mp ?_
  rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  nlinarith only [sq_nonneg (a * v - b * u)]

private lemma absEmpRad_linear_doublyBounded_le {d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    (x : κ → EuclideanSpace ℝ (Fin d)) {RΩ Bw Bb : ℝ} (hRΩ : 0 ≤ RΩ) (hx : ∀ i, ‖x i‖ ≤ RΩ)
    (hBw : 0 ≤ Bw) (hBb : 0 ≤ Bb) :
    absEmpiricalRademacherComplexity (doublyBoundedRidgeClass d id Bw Bb) x ≤
      √(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1) / √(Fintype.card κ) := by
  classical
  have hpos : (0 : ℝ) < Fintype.card κ := Nat.cast_pos.mpr Fintype.card_pos
  have hne : (doublyBoundedRidgeClass d id Bw Bb).Nonempty :=
    doublyBoundedRidgeClass_nonempty_iff.mpr ⟨hBw, hBb⟩
  rw [absEmpRad_eq_radSum]
  let G : (κ → ℤˣ) → ℝ := fun ε ↦
    √(‖∑ i : κ, ((ε i : ℤ) : ℝ) • x i‖ ^ 2 + (∑ i : κ, ((ε i : ℤ) : ℝ)) ^ 2)
  have hpt : ∀ ε : κ → ℤˣ,
      sSup ((fun f ↦ |radSum ε (f ∘ x)|) '' doublyBoundedRidgeClass d id Bw Bb) ≤
        (Fintype.card κ : ℝ)⁻¹ * √(Bw ^ 2 + Bb ^ 2) * G ε := fun ε ↦ by
    refine csSup_le (hne.image _) ?_
    rintro _ ⟨_, ⟨w, b, hw, hb, rfl⟩, rfl⟩
    dsimp only [radSum, Function.comp_apply, id_eq]
    rw [abs_mul, abs_of_nonneg (inv_nonneg.mpr hpos.le), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr hpos.le)
    have hsum : ∑ i : κ, ((ε i : ℤ) : ℝ) * (⟪w, x i⟫_ℝ + b) =
        ⟪w, ∑ i : κ, ((ε i : ℤ) : ℝ) • x i⟫_ℝ + b * ∑ i : κ, ((ε i : ℤ) : ℝ) := by
      simp_rw [mul_add, Finset.sum_add_distrib, inner_sum, real_inner_smul_right, Finset.mul_sum]
      congr 1; exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hsum]
    have htri : |⟪w, ∑ i : κ, ((ε i : ℤ) : ℝ) • x i⟫_ℝ + b * ∑ i : κ, ((ε i : ℤ) : ℝ)| ≤
        Bw * ‖∑ i : κ, ((ε i : ℤ) : ℝ) • x i‖ + Bb * |∑ i : κ, ((ε i : ℤ) : ℝ)| :=
      (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hw (norm_nonneg _)))
        (by rw [abs_mul]; exact mul_le_mul_of_nonneg_right hb (abs_nonneg _)))
    exact htri.trans ((cauchy_schwarz_two hBw hBb (norm_nonneg _) (abs_nonneg _)).trans_eq
      (by simp [G, sq_abs]))
  have hexp_le : (𝔼 ε : κ → ℤˣ, G ε) ≤ √(Fintype.card κ) * √(RΩ ^ 2 + 1) := by
    have h2 : (𝔼 ε : κ → ℤˣ, (G ε) ^ 2) ≤ (Fintype.card κ : ℝ) * (RΩ ^ 2 + 1) := by
      have hsq : ∀ ε : κ → ℤˣ, (G ε) ^ 2 =
          ‖∑ i : κ, ((ε i : ℤ) : ℝ) • x i‖ ^ 2 + (∑ i : κ, ((ε i : ℤ) : ℝ)) ^ 2 :=
        fun ε ↦ Real.sq_sqrt (by positivity)
      simp_rw [hsq, Finset.expect_add_distrib, expect_sq_sum_sign_smul_norm, expect_sq_sum_sign]
      have hns : ∑ i : κ, ‖x i‖ ^ 2 ≤ (Fintype.card κ : ℝ) * RΩ ^ 2 :=
        (Finset.sum_le_sum fun i _ ↦ (sq_le_sq₀ (norm_nonneg _) hRΩ).mpr (hx i)).trans_eq
          (by simp)
      linarith
    exact expect_le_sqrt_expect_sq.trans
      ((Real.sqrt_le_sqrt h2).trans_eq (Real.sqrt_mul (Nat.cast_nonneg _) _))
  have havg : (𝔼 ε : κ → ℤˣ,
      sSup ((fun f ↦ |radSum ε (f ∘ x)|) '' doublyBoundedRidgeClass d id Bw Bb)) ≤
      (Fintype.card κ : ℝ)⁻¹ * √(Bw ^ 2 + Bb ^ 2) * (𝔼 ε : κ → ℤˣ, G ε) := by
    refine (Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt ε).trans_eq ?_
    rw [← Finset.mul_expect]
  have hsq : √(Fintype.card κ : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hinv : (Fintype.card κ : ℝ)⁻¹ * √(Fintype.card κ : ℝ) = (√(Fintype.card κ : ℝ))⁻¹ := by
    refine (inv_mul_eq_iff_eq_mul₀ hpos.ne').mpr ?_
    calc √(Fintype.card κ : ℝ)
        = (√(Fintype.card κ : ℝ))⁻¹ * (√(Fintype.card κ : ℝ) * √(Fintype.card κ : ℝ)) := by
          rw [← mul_assoc, inv_mul_cancel₀ hsq, one_mul]
      _ = (Fintype.card κ : ℝ) * (√(Fintype.card κ : ℝ))⁻¹ := by
          rw [Real.mul_self_sqrt hpos.le, mul_comm]
  calc (𝔼 ε : κ → ℤˣ,
          sSup ((fun f ↦ |radSum ε (f ∘ x)|) '' doublyBoundedRidgeClass d id Bw Bb))
      ≤ (Fintype.card κ : ℝ)⁻¹ * √(Bw ^ 2 + Bb ^ 2) * (𝔼 ε : κ → ℤˣ, G ε) := havg
    _ ≤ (Fintype.card κ : ℝ)⁻¹ * √(Bw ^ 2 + Bb ^ 2) * (√(Fintype.card κ) * √(RΩ ^ 2 + 1)) :=
        mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = √(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1) *
          ((Fintype.card κ : ℝ)⁻¹ * √(Fintype.card κ : ℝ)) := by ring
    _ = √(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1) / √(Fintype.card κ) := by rw [hinv, div_eq_mul_inv]

/-- **Bounded-bias ridge Rademacher bound** (`thm:rr-ridge-rademacher` (i)). -/
theorem absEmpiricalRademacherComplexity_doublyBoundedRidgeClass_le {d : ℕ} {κ : Type*}
    [Fintype κ] [Nonempty κ] {φ : ℝ → ℝ} {L Bw Bb RΩ : ℝ} (hL : 0 ≤ L) (hBw : 0 ≤ Bw)
    (hBb : 0 ≤ Bb) (hRΩ : 0 ≤ RΩ) (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|)
    (x : κ → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ RΩ) :
    absEmpiricalRademacherComplexity (doublyBoundedRidgeClass d φ Bw Bb) x ≤
      (|φ 0| + 2 * L * √(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1)) / √(Fintype.card κ) := by
  let φ₀ : ℝ → ℝ := fun t ↦ φ t - φ 0
  have hφ₀0 : φ₀ 0 = 0 := sub_self (φ 0)
  have hφ₀_lip : ∀ a b, |φ₀ a - φ₀ b| ≤ L * |a - b| :=
    fun a b ↦ by simpa [φ₀, sub_sub_sub_cancel_right] using hφ a b
  let ℱ₀ := doublyBoundedRidgeClass d φ₀ Bw Bb
  let ℱlin := doublyBoundedRidgeClass d id Bw Bb
  have hℱ₀_eq : ℱ₀ = (fun g z ↦ φ₀ (g z)) '' ℱlin := by
    ext f; simp only [ℱ₀, ℱlin, mem_doublyBoundedRidgeClass, mem_image, id_eq]
    exact ⟨fun ⟨w, b, hw, hb, h⟩ ↦ ⟨_, ⟨w, b, hw, hb, rfl⟩, h.symm⟩,
      fun ⟨_, ⟨w, b, hw, hb, rfl⟩, h⟩ ↦ ⟨w, b, hw, hb, h.symm⟩⟩
  have hbdd_lin : ∃ C, ∀ g ∈ ℱlin, ∀ i : κ, |g (x i)| ≤ C := by
    refine ⟨Bw * RΩ + Bb, ?_⟩; rintro _ ⟨w, b, hw, hb, rfl⟩ i
    exact (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hx i) (norm_nonneg _) hBw)) hb)
  have hbdd_ℱ₀ : ∃ C, ∀ g ∈ ℱ₀, ∀ i : κ, |g (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd_lin; refine ⟨L * C, fun g hg i ↦ ?_⟩
    rw [hℱ₀_eq] at hg; obtain ⟨h, hh, rfl⟩ := hg
    have h0 : |φ₀ (h (x i))| ≤ L * |h (x i)| := by simpa [hφ₀0] using hφ₀_lip (h (x i)) 0
    exact h0.trans (mul_le_mul_of_nonneg_left (hC h hh i) hL)
  have hsub : doublyBoundedRidgeClass d φ Bw Bb ⊆
      {h | ∃ c ∈ ({fun _ ↦ φ 0} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∃ g ∈ ℱ₀, h = c + g} :=
    fun _ ⟨w, b, hw, hb, h⟩ ↦ ⟨_, mem_singleton _, _, ⟨w, b, hw, hb, rfl⟩,
      h ▸ funext fun z ↦ by simp [φ₀]⟩
  have hbdd_sum : ∃ C, ∀ h ∈ {h | ∃ c ∈ ({fun _ ↦ φ 0} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
      ∃ g ∈ ℱ₀, h = c + g}, ∀ i : κ, |h (x i)| ≤ C := by
    obtain ⟨C, hC⟩ := hbdd_ℱ₀
    refine ⟨|φ 0| + C, fun _ ⟨c, hc, g, hg, hEq⟩ i ↦ ?_⟩
    subst hEq; rw [mem_singleton_iff.mp hc]
    exact (abs_add_le _ _).trans (add_le_add le_rfl (hC g hg i))
  have hmono := absEmpiricalRademacherComplexity_mono hsub hbdd_sum
  have hadd := absEmpiricalRademacherComplexity_add_class_le
    (singleton_nonempty (fun _ : EuclideanSpace ℝ (Fin d) ↦ φ 0))
    (doublyBoundedRidgeClass_nonempty_iff.mpr ⟨hBw, hBb⟩)
    ⟨|φ 0|, fun _ hc _ ↦ (mem_singleton_iff.mp hc) ▸ le_rfl⟩ hbdd_ℱ₀
  have hcontr : absEmpiricalRademacherComplexity ℱ₀ x ≤
      2 * L * absEmpiricalRademacherComplexity ℱlin x :=
    hℱ₀_eq ▸ absEmpiricalRademacherComplexity_comp_lipschitz_le hbdd_lin hL φ₀ hφ₀_lip hφ₀0
  have h2L := mul_le_mul_of_nonneg_left (absEmpRad_linear_doublyBounded_le x hRΩ hx hBw hBb)
    (by positivity : 0 ≤ 2 * L)
  linarith [hmono.trans hadd, absEmpRad_singleton_const_le (φ 0) x, hcontr.trans h2L,
    show (|φ 0| / √(Fintype.card κ) +
        2 * L * (√(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1) / √(Fintype.card κ))) =
      (|φ 0| + 2 * L * √(Bw ^ 2 + Bb ^ 2) * √(RΩ ^ 2 + 1)) / √(Fintype.card κ) by ring]

end RidgeClasses

/-! ### 3. Unrestricted-Bias Exponential-Tail Bound and Weight Scaling -/

section ExpTailRidge

/-- Explicit constant in the $O(N_p^{-1/2})$ Rademacher bound for exponentially decaying ridge
activations (`thm:rr-ridge-rademacher` (ii)). -/
def ridgeExpTailConst (L C₀ C₁ α cNeg cPos cZero Bw RΩ : ℝ) : ℝ :=
  cZero + 2 * L * √(Bw ^ 2 + (Bw * RΩ + 1) ^ 2) * √(RΩ ^ 2 + 1) + cNeg + cPos +
    2 * (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹

/-- Definitional expansion of `ridgeExpTailConst`. -/
lemma ridgeExpTailConst_def (L C₀ C₁ α cNeg cPos cZero Bw RΩ : ℝ) :
    ridgeExpTailConst L C₀ C₁ α cNeg cPos cZero Bw RΩ =
      cZero + 2 * L * √(Bw ^ 2 + (Bw * RΩ + 1) ^ 2) * √(RΩ ^ 2 + 1) + cNeg + cPos +
        2 * (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹ := by rfl

/-- Nonnegativity of `ridgeExpTailConst` for nonnegative parameters and $\alpha > 0$. -/
theorem ridgeExpTailConst_nonneg {L C₀ C₁ α cNeg cPos cZero Bw RΩ : ℝ}
    (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hα : 0 < α)
    (hcNeg : 0 ≤ cNeg) (hcPos : 0 ≤ cPos) (hcZero : 0 ≤ cZero) :
    0 ≤ ridgeExpTailConst L C₀ C₁ α cNeg cPos cZero Bw RΩ := by
  have hexp : 0 < Real.exp α - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)
  rw [ridgeExpTailConst_def]; positivity

/-- Monotonicity of `ridgeExpTailConst` in all nonnegative scale and tail parameters. -/
theorem ridgeExpTailConst_mono {L L' C₀ C₀' C₁ C₁' α cNeg cNeg' cPos cPos' cZero cZero' Bw Bw'
    RΩ RΩ' : ℝ}
    (hL : L ≤ L') (hL0 : 0 ≤ L) (hC₀ : C₀ ≤ C₀') (hC₁ : C₁ ≤ C₁') (hC₁0 : 0 ≤ C₁)
    (hα : 0 < α) (hcNeg : cNeg ≤ cNeg') (hcPos : cPos ≤ cPos') (hcZero : cZero ≤ cZero')
    (hBw : Bw ≤ Bw') (hBw0 : 0 ≤ Bw) (hRΩ : RΩ ≤ RΩ') (hRΩ0 : 0 ≤ RΩ) :
    ridgeExpTailConst L C₀ C₁ α cNeg cPos cZero Bw RΩ ≤
      ridgeExpTailConst L' C₀' C₁' α cNeg' cPos' cZero' Bw' RΩ' := by
  have hexp : 0 ≤ (Real.exp α - 1)⁻¹ := inv_nonneg.mpr (sub_nonneg.mpr (Real.one_le_exp hα.le))
  have hL' : 0 ≤ L' := hL0.trans hL; have hC₁' : 0 ≤ C₁' := hC₁0.trans hC₁
  have hBw' : 0 ≤ Bw' := hBw0.trans hBw; have hRΩ' : 0 ≤ RΩ' := hRΩ0.trans hRΩ
  rw [ridgeExpTailConst_def, ridgeExpTailConst_def]; gcongr

private lemma tsum_exp_neg_succ (α : ℝ) (hα : 0 < α) :
    (∑' m : ℕ, Real.exp (-α * ((m + 1 : ℕ) : ℝ))) = (Real.exp α - 1)⁻¹ := by
  have heq : (fun m : ℕ ↦ Real.exp (-α * ((m + 1 : ℕ) : ℝ))) =
      fun m : ℕ ↦ Real.exp (-α) * (Real.exp (-α)) ^ m := funext fun m ↦ by
    rw [← exp_natCast_mul, ← Real.exp_add]; congr 1; push_cast; ring
  rw [heq, tsum_mul_left, tsum_geometric_of_lt_one (Real.exp_pos _).le
    (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))]
  have hne1 : Real.exp α ≠ 0 := (Real.exp_pos α).ne'
  have hne2 : Real.exp α - 1 ≠ 0 := (sub_pos.mpr (Real.one_lt_exp_iff.mpr hα)).ne'
  rw [Real.exp_neg]; field_simp

private def upperRidgeTail (d : ℕ) (φ : ℝ → ℝ) (Bw A : ℝ) :
    Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
  {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
    ‖w‖ ≤ Bw ∧ A + 1 < b ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)}

private lemma absEmpRad_upperRidgeTail_le {d : ℕ} {κ : Type*} [Fintype κ] [Nonempty κ]
    {φ : ℝ → ℝ} {C₀ C₁ α cPos Bw RΩ : ℝ}
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hα : 0 < α) (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ)
    (htail : ∀ t ≥ 0, |φ t - cPos| ≤ C₀ * Real.exp (-α * t))
    (hlip : ∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b → |φ a - φ b| ≤ C₁ * Real.exp (-α * t) * |a - b|)
    (x : κ → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ RΩ) :
    absEmpiricalRademacherComplexity (upperRidgeTail d φ Bw (Bw * RΩ)) x ≤
      (|cPos| + (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹) /
        √(Fintype.card κ) := by
  classical
  let A : ℝ := Bw * RΩ; have hA : 0 ≤ A := mul_nonneg hBw hRΩ
  let ℱpos := upperRidgeTail d φ Bw A
  let ℱsh : Set (EuclideanSpace ℝ (Fin d) → ℝ) := (fun f z ↦ f z - cPos) '' ℱpos
  have hℱpos_ne : ℱpos.Nonempty := ⟨_, 0, A + 2, by simpa using hBw, by linarith, rfl⟩
  have hinner_ge : ∀ (w : EuclideanSpace ℝ (Fin d)), ‖w‖ ≤ Bw → ∀ i, -A ≤ ⟪w, x i⟫_ℝ :=
    fun w hw i ↦ neg_le_of_abs_le
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hx i) (norm_nonneg _) hBw))
  have hbdd_sh : ∃ C, ∀ g ∈ ℱsh, ∀ i : κ, |g (x i)| ≤ C := by
    refine ⟨C₀, ?_⟩; rintro _ ⟨_, ⟨w, b, hw, hb, rfl⟩, rfl⟩ i
    have harg : 0 ≤ ⟪w, x i⟫_ℝ + b := by linarith [hinner_ge w hw i]
    exact (htail _ harg).trans (mul_le_of_le_one_right hC₀ (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) harg)))
  have hsplit : absEmpiricalRademacherComplexity ℱpos x ≤
      |cPos| / √(Fintype.card κ) + absEmpiricalRademacherComplexity ℱsh x := by
    obtain ⟨C, hC⟩ := hbdd_sh
    have hsub : ℱpos ⊆ {h | ∃ c ∈ ({fun _ ↦ cPos} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∃ g ∈ ℱsh, h = c + g} :=
      fun f hf ↦ ⟨_, mem_singleton _, _, mem_image_of_mem _ hf, funext fun z ↦ by simp⟩
    have hbSum : ∃ C', ∀ h ∈ {h | ∃ c ∈ ({fun _ ↦ cPos} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∃ g ∈ ℱsh, h = c + g}, ∀ i : κ, |h (x i)| ≤ C' := by
      refine ⟨|cPos| + C, ?_⟩; rintro _ ⟨c, hc, g, hg, rfl⟩ i
      rw [mem_singleton_iff.mp hc]
      exact (abs_add_le _ _).trans (add_le_add le_rfl (hC g hg i))
    have h1 := absEmpiricalRademacherComplexity_mono hsub hbSum
    have hb_cPos : ∃ C', ∀ c ∈ ({fun _ ↦ cPos} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∀ i : κ, |c (x i)| ≤ C' := by
      refine ⟨|cPos|, ?_⟩; intro c hc _; rw [mem_singleton_iff.mp hc]
    have h2 := absEmpiricalRademacherComplexity_add_class_le
      (singleton_nonempty (fun _ : EuclideanSpace ℝ (Fin d) ↦ cPos)) (hℱpos_ne.image _)
      hb_cPos ⟨C, hC⟩
    linarith [h1.trans h2, absEmpRad_singleton_const_le cPos x]
  let shell : ℕ → Set (EuclideanSpace ℝ (Fin d) → ℝ) := fun m ↦
    {g | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
      A + ((m + 1 : ℕ) : ℝ) < b ∧ b ≤ A + ((m + 1 : ℕ) : ℝ) + 1 ∧
      g = fun z ↦ φ (⟪w, z⟫_ℝ + b) - cPos}
  have hshell_cov : ∀ g ∈ ℱsh, ∃ m : ℕ, g ∈ shell m := by
    rintro _ ⟨_, ⟨w, b, hw, hb, rfl⟩, rfl⟩
    have ht : 0 < b - (A + 1) := sub_pos.mpr hb
    let n : ℕ := Nat.ceil (b - (A + 1)); have hn : 0 < n := Nat.ceil_pos.mpr ht
    have h1 : ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    have h2 : ((n - 1 + 1 : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast Nat.sub_add_cancel hn
    exact ⟨n - 1, w, b, hw, by linarith [Nat.ceil_lt_add_one ht.le],
      by linarith [Nat.le_ceil (b - (A + 1))], rfl⟩
  have hshell_bdd : ∀ m (ε : κ → ℤˣ), ∀ g ∈ shell m,
      |radSum ε (g ∘ x)| ≤ C₀ * Real.exp (-α * ((m + 1 : ℕ) : ℝ)) := by
    rintro m ε _ ⟨w, b, hw, hb1, _, rfl⟩
    refine abs_radSum_le_of_bdd ε (mul_nonneg hC₀ (Real.exp_pos _).le) fun i ↦ ?_
    have hk_le : ((m + 1 : ℕ) : ℝ) ≤ ⟪w, x i⟫_ℝ + b := by linarith [hinner_ge w hw i]
    have hexp_le : Real.exp (-α * (⟪w, x i⟫_ℝ + b)) ≤ Real.exp (-α * ((m + 1 : ℕ) : ℝ)) := by
      refine Real.exp_le_exp.mpr ?_
      rw [neg_mul, neg_mul, neg_le_neg_iff]
      exact mul_le_mul_of_nonneg_left hk_le hα.le
    exact (htail _ (le_trans (Nat.cast_nonneg _) hk_le)).trans
      (mul_le_mul_of_nonneg_left hexp_le hC₀)
  let S : ℕ → (κ → ℤˣ) → ℝ := fun m ε ↦ sSup ((fun g ↦ |radSum ε (g ∘ x)|) '' shell m)
  have hS_nn : ∀ m ε, 0 ≤ S m ε := fun _ _ ↦ Real.sSup_nonneg fun _ ⟨_, _, h⟩ ↦ h ▸ abs_nonneg _
  have hS_le : ∀ m ε, S m ε ≤ C₀ * Real.exp (-α * ((m + 1 : ℕ) : ℝ)) := fun m ε ↦ by
    have hne_m : (shell m).Nonempty := ⟨_, 0, A + ((m + 1 : ℕ) : ℝ) + 1,
      by simpa using hBw, by linarith, by linarith, rfl⟩
    exact csSup_le (hne_m.image _) fun _ ⟨g, hg, h⟩ ↦ h ▸ hshell_bdd m ε g hg
  have hsum_exp : Summable fun m : ℕ ↦ C₀ * Real.exp (-α * ((m + 1 : ℕ) : ℝ)) := by
    rw [show (fun m : ℕ ↦ C₀ * Real.exp (-α * ((m + 1 : ℕ) : ℝ))) =
        fun m : ℕ ↦ (C₀ * Real.exp (-α)) * (Real.exp (-α)) ^ m from funext fun m ↦ by
      rw [← exp_natCast_mul, mul_assoc, ← Real.exp_add]; congr 2; push_cast; ring]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left _
  have hS_sum : ∀ ε, Summable fun m : ℕ ↦ S m ε :=
    fun ε ↦ Summable.of_nonneg_of_le (fun m ↦ hS_nn m ε) (fun m ↦ hS_le m ε) hsum_exp
  have hsh_le_tsum : absEmpiricalRademacherComplexity ℱsh x ≤
      ∑' m : ℕ, absEmpiricalRademacherComplexity (shell m) x := by
    rw [absEmpRad_eq_radSum]
    have hpt_ε : ∀ ε : κ → ℤˣ, sSup ((fun g ↦ |radSum ε (g ∘ x)|) '' ℱsh) ≤ ∑' m : ℕ, S m ε :=
      fun ε ↦ csSup_le ((hℱpos_ne.image _).image _) fun _ ⟨g, hg, h⟩ ↦ by
        obtain ⟨m, hm⟩ := hshell_cov g hg
        have hbm : BddAbove ((fun g ↦ |radSum ε (g ∘ x)|) '' shell m) := by
          refine ⟨C₀ * Real.exp (-α * ((m + 1 : ℕ) : ℝ)), ?_⟩
          rintro _ ⟨g', hg', rfl⟩; exact hshell_bdd m ε g' hg'
        exact h ▸ (le_csSup hbm (mem_image_of_mem _ hm)).trans
          ((hS_sum ε).le_tsum m fun _ _ ↦ hS_nn _ _)
    refine (Finset.expect_le_expect (s := Finset.univ) fun ε _ ↦ hpt_ε ε).trans_eq ?_
    rw [Fintype.expect_eq_sum_div_card,
      ← Summable.tsum_finsetSum (f := fun ε m ↦ S m ε) fun ε _ ↦ hS_sum ε, ← tsum_div_const]
    refine tsum_congr fun m ↦ ?_
    rw [absEmpRad_eq_radSum, Fintype.expect_eq_sum_div_card]
  have hshell_rad : ∀ m : ℕ, absEmpiricalRademacherComplexity (shell m) x ≤
      (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) *
        Real.exp (-α * ((m + 1 : ℕ) : ℝ)) / √(Fintype.card κ) := fun m ↦ by
    let k : ℝ := ((m + 1 : ℕ) : ℝ); have hk_nn : 0 ≤ k := Nat.cast_nonneg _
    let ψ : ℝ → ℝ := fun t ↦ φ (max k (t + (A + k + 1))) - φ (A + k + 1)
    have hψ_lip : ∀ a b, |ψ a - ψ b| ≤ C₁ * Real.exp (-α * k) * |a - b| := fun a b ↦ by
      dsimp only [ψ]; rw [sub_sub_sub_cancel_right]
      refine (hlip k hk_nn _ _ (le_max_left _ _) (le_max_left _ _)).trans
        (mul_le_mul_of_nonneg_left ?_ (mul_nonneg hC₁ (Real.exp_pos _).le))
      rw [max_comm k, max_comm k]
      simpa [add_sub_add_right_eq_sub] using
        abs_max_sub_max_le_abs (a + (A + k + 1)) (b + (A + k + 1)) k
    let 𝒞 : Set (EuclideanSpace ℝ (Fin d) → ℝ) :=
      {h | ∃ c ∈ ({fun _ ↦ φ (A + k + 1) - cPos} : Set (EuclideanSpace ℝ (Fin d) → ℝ)),
        ∃ u ∈ doublyBoundedRidgeClass d ψ Bw 1, h = c + u}
    have himg_sub : (fun g i ↦ g (x i)) '' shell m ⊆ (fun h i ↦ h (x i)) '' 𝒞 := by
      rintro _ ⟨_, ⟨w, b, hw, hb1, hb2, rfl⟩, rfl⟩
      refine ⟨_, ⟨_, mem_singleton _, _, ⟨w, b - (A + k + 1), hw, abs_le.mpr
        ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩, funext fun i ↦ ?_⟩
      have harg : k ≤ ⟪w, x i⟫_ℝ + (b - (A + k + 1)) + (A + k + 1) := by
        linarith [hinner_ge w hw i]
      simp only [Pi.add_apply, ψ, max_eq_right harg]; ring_nf
    have hψ0 : ψ 0 = 0 := by simp [ψ, max_eq_right (by linarith : k ≤ A + k + 1)]
    have hbdd_ψ : ∃ C, ∀ u ∈ doublyBoundedRidgeClass d ψ Bw 1, ∀ i : κ, |u (x i)| ≤ C := by
      refine ⟨C₁ * Real.exp (-α * k) * (A + 1), ?_⟩
      rintro _ ⟨w, b, hw, hb, rfl⟩ i
      have harg : |⟪w, x i⟫_ℝ + b| ≤ A + 1 := (abs_add_le _ _).trans (add_le_add
        ((abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hx i) (norm_nonneg _) hBw)) hb)
      have h1 : |ψ (⟪w, x i⟫_ℝ + b)| ≤ C₁ * Real.exp (-α * k) * |⟪w, x i⟫_ℝ + b| := by
        simpa [hψ0] using hψ_lip (⟪w, x i⟫_ℝ + b) 0
      exact h1.trans (mul_le_mul_of_nonneg_left harg (mul_nonneg hC₁ (Real.exp_pos _).le))
    have hmono_x : absEmpiricalRademacherComplexity (shell m) x ≤
        absEmpiricalRademacherComplexity 𝒞 x := by
      obtain ⟨C, hC⟩ := hbdd_ψ
      rw [absEmpiricalRademacherComplexity_eq_absRademacherComplexity,
        absEmpiricalRademacherComplexity_eq_absRademacherComplexity]
      refine absEmpiricalRademacherComplexity_mono (x := id) himg_sub
        ⟨|φ (A + k + 1) - cPos| + C, ?_⟩
      rintro _ ⟨_, ⟨c, hc, u, hu, rfl⟩, rfl⟩ i
      rw [mem_singleton_iff.mp hc]; exact (abs_add_le _ _).trans (add_le_add le_rfl (hC u hu i))
    have hadd_𝒞 := absEmpiricalRademacherComplexity_add_class_le
      (singleton_nonempty (fun _ : EuclideanSpace ℝ (Fin d) ↦ φ (A + k + 1) - cPos))
      (doublyBoundedRidgeClass_nonempty_iff.mpr ⟨hBw, zero_le_one⟩)
      ⟨|φ (A + k + 1) - cPos|, fun _ hc _ ↦ by rw [mem_singleton_iff.mp hc]⟩ hbdd_ψ
    have hconst_k : absEmpiricalRademacherComplexity
        ({fun _ : EuclideanSpace ℝ (Fin d) ↦ φ (A + k + 1) - cPos}) x ≤
        C₀ * Real.exp (-α * k) / √(Fintype.card κ) := by
      refine (absEmpRad_singleton_const_le _ x).trans
        (div_le_div_of_nonneg_right ((htail (A + k + 1) (by linarith)).trans ?_)
          (Real.sqrt_nonneg _))
      exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (by
        rw [neg_mul, neg_mul, neg_le_neg_iff]
        exact mul_le_mul_of_nonneg_left (by linarith : k ≤ A + k + 1) hα.le)) hC₀
    have hdoub_k := absEmpiricalRademacherComplexity_doublyBoundedRidgeClass_le
      (mul_nonneg hC₁ (Real.exp_pos _).le) hBw zero_le_one hRΩ hψ_lip x hx
    rw [hψ0, abs_zero, zero_add, one_pow] at hdoub_k
    have hsum_k : C₀ * Real.exp (-α * k) / √(Fintype.card κ) +
        (2 * (C₁ * Real.exp (-α * k)) * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) / √(Fintype.card κ) =
        (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) *
          Real.exp (-α * ((m + 1 : ℕ) : ℝ)) / √(Fintype.card κ) := by dsimp [k]; ring
    linarith [hmono_x.trans hadd_𝒞, hconst_k, hdoub_k]
  have hsum_rhs : Summable fun m : ℕ ↦ (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) *
      Real.exp (-α * ((m + 1 : ℕ) : ℝ)) / √(Fintype.card κ) := by
    rw [show (fun m : ℕ ↦ (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) *
        Real.exp (-α * ((m + 1 : ℕ) : ℝ)) / √(Fintype.card κ)) = fun m : ℕ ↦
        ((C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) / √(Fintype.card κ) * Real.exp (-α)) *
          (Real.exp (-α)) ^ m from funext fun m ↦ by
      rw [← exp_natCast_mul, mul_div_right_comm, mul_assoc _ (Real.exp (-α)), ← Real.exp_add]
      congr 2; push_cast; ring]
    exact (summable_geometric_of_lt_one (Real.exp_pos _).le
      (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hα))).mul_left _
  have htsum_le := hsh_le_tsum.trans ((Summable.of_nonneg_of_le
    (fun _ ↦ absEmpiricalRademacherComplexity_nonneg _ _) hshell_rad hsum_rhs).tsum_le_tsum
    hshell_rad hsum_rhs)
  simp_rw [div_eq_mul_inv, tsum_mul_right, tsum_mul_left, tsum_exp_neg_succ α hα] at htsum_le
  exact (hsplit.trans (add_le_add le_rfl htsum_le)).trans_eq (by ring)

/-- **Exponential-tail ridge Rademacher bound** (`thm:rr-ridge-rademacher` (ii)). -/
theorem absEmpiricalRademacherComplexity_boundedRidgeClass_le_of_expTail {d : ℕ} {κ : Type*}
    [Fintype κ] [Nonempty κ] {φ : ℝ → ℝ} {L C₀ C₁ α cNeg cPos Bw RΩ : ℝ}
    (hL : 0 ≤ L) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hα : 0 < α) (hBw : 0 ≤ Bw) (hRΩ : 0 ≤ RΩ)
    (hφ : ∀ a b, |φ a - φ b| ≤ L * |a - b|)
    (htailPos : ∀ t ≥ 0, |φ t - cPos| ≤ C₀ * Real.exp (-α * t))
    (htailNeg : ∀ t ≥ 0, |φ (-t) - cNeg| ≤ C₀ * Real.exp (-α * t))
    (hlipPos : ∀ t ≥ 0, ∀ a b, t ≤ a → t ≤ b → |φ a - φ b| ≤ C₁ * Real.exp (-α * t) * |a - b|)
    (hlipNeg : ∀ t ≥ 0, ∀ a b, a ≤ -t → b ≤ -t → |φ a - φ b| ≤ C₁ * Real.exp (-α * t) * |a - b|)
    (x : κ → EuclideanSpace ℝ (Fin d)) (hx : ∀ i, ‖x i‖ ≤ RΩ) :
    absEmpiricalRademacherComplexity (boundedRidgeClass d φ Bw) x ≤
      ridgeExpTailConst L C₀ C₁ α (|cNeg|) (|cPos|) (|φ 0|) Bw RΩ / √(Fintype.card κ) := by
  let A : ℝ := Bw * RΩ
  let ℱc := doublyBoundedRidgeClass d φ Bw (A + 1)
  let ℱp := upperRidgeTail d φ Bw A
  let ℱn : Set (EuclideanSpace ℝ (Fin d) → ℝ) := {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ),
    ‖w‖ ≤ Bw ∧ b < -(A + 1) ∧ f = fun z ↦ φ (⟪w, z⟫_ℝ + b)}
  have hsub : boundedRidgeClass d φ Bw ⊆ (ℱc ∪ ℱp) ∪ ℱn := by
    rintro _ ⟨w, b, hw, rfl⟩
    by_cases h1 : |b| ≤ A + 1
    · exact Or.inl (Or.inl ⟨w, b, hw, h1, rfl⟩)
    · rcases lt_abs.mp (not_le.mp h1) with hb | hb
      · exact Or.inl (Or.inr ⟨w, b, hw, hb, rfl⟩)
      · exact Or.inr ⟨w, b, hw, by linarith, rfl⟩
  have hbdd_c : ∃ C, ∀ f ∈ ℱc, ∀ i : κ, |f (x i)| ≤ C := by
    refine ⟨|φ 0| + L * (A + (A + 1)), ?_⟩; rintro _ ⟨w, b, hw, hb, rfl⟩ i
    have harg : |⟪w, x i⟫_ℝ + b| ≤ A + (A + 1) := (abs_add_le _ _).trans (add_le_add
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hx i) (norm_nonneg _) hBw)) hb)
    have h0 : |φ (⟪w, x i⟫_ℝ + b) - φ 0| ≤ L * (A + (A + 1)) :=
      (hφ _ 0).trans (by simpa using mul_le_mul_of_nonneg_left harg hL)
    linarith [abs_sub_abs_le_abs_sub (φ (⟪w, x i⟫_ℝ + b)) (φ 0)]
  have hbdd_tail : ∀ {ψ : ℝ → ℝ} {c : ℝ}, (∀ t ≥ 0, |ψ t - c| ≤ C₀ * Real.exp (-α * t)) →
      ∃ C, ∀ f ∈ upperRidgeTail d ψ Bw A, ∀ i : κ, |f (x i)| ≤ C := fun {ψ c} ht ↦ by
    refine ⟨|c| + C₀, ?_⟩; rintro _ ⟨w, b, hw, hb, rfl⟩ i
    have hi : -A ≤ ⟪w, x i⟫_ℝ := neg_le_of_abs_le
      ((abs_real_inner_le_norm _ _).trans (mul_le_mul hw (hx i) (norm_nonneg _) hBw))
    have harg : 0 ≤ ⟪w, x i⟫_ℝ + b := by linarith
    have h1 := (ht _ harg).trans (mul_le_of_le_one_right hC₀
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hα.le) harg)))
    linarith [abs_sub_abs_le_abs_sub (ψ (⟪w, x i⟫_ℝ + b)) c]
  have hbdd_p := hbdd_tail htailPos
  have hbdd_rev := hbdd_tail (ψ := fun t ↦ φ (-t)) htailNeg
  have hbdd_n_rev : ℱn ⊆ upperRidgeTail d (fun t ↦ φ (-t)) Bw A := by
    rintro _ ⟨w, b, hw, hb, rfl⟩
    refine ⟨-w, -b, by simpa using hw, by linarith, funext fun z ↦ ?_⟩
    dsimp only; rw [inner_neg_left, ← neg_add, neg_neg]
  have hbdd_n : ∃ C, ∀ f ∈ ℱn, ∀ i : κ, |f (x i)| ≤ C :=
    let ⟨C, hC⟩ := hbdd_rev; ⟨C, fun f hf i ↦ hC f (hbdd_n_rev hf) i⟩
  have hbdd_cp : ∃ C, ∀ f ∈ ℱc ∪ ℱp, ∀ i : κ, |f (x i)| ≤ C :=
    let ⟨C₁', h1⟩ := hbdd_c; let ⟨C₂', h2⟩ := hbdd_p
    ⟨max C₁' C₂', fun f hf i ↦ hf.elim (fun h ↦ (h1 f h i).trans (le_max_left _ _))
      fun h ↦ (h2 f h i).trans (le_max_right _ _)⟩
  have hbdd_all : ∃ C, ∀ f ∈ (ℱc ∪ ℱp) ∪ ℱn, ∀ i : κ, |f (x i)| ≤ C :=
    let ⟨C₁', h1⟩ := hbdd_cp; let ⟨C₂', h2⟩ := hbdd_n
    ⟨max C₁' C₂', fun f hf i ↦ hf.elim (fun h ↦ (h1 f h i).trans (le_max_left _ _))
      fun h ↦ (h2 f h i).trans (le_max_right _ _)⟩
  have hsplit1 := (absEmpiricalRademacherComplexity_mono hsub hbdd_all).trans
    (absEmpiricalRademacherComplexity_union_le hbdd_cp hbdd_n)
  have hsplit2 := absEmpiricalRademacherComplexity_union_le hbdd_c hbdd_p
  have hc := absEmpiricalRademacherComplexity_doublyBoundedRidgeClass_le
    hL hBw (add_nonneg (mul_nonneg hBw hRΩ) zero_le_one) hRΩ hφ x hx
  have hp := absEmpRad_upperRidgeTail_le hC₀ hC₁ hα hBw hRΩ htailPos hlipPos x hx
  have hn := (absEmpiricalRademacherComplexity_mono hbdd_n_rev hbdd_rev).trans
    (absEmpRad_upperRidgeTail_le (φ := fun t ↦ φ (-t)) hC₀ hC₁ hα hBw hRΩ htailNeg
      (fun t ht a b ha hb ↦ by
        rw [show a - b = -(-a - -b) by ring, abs_neg]
        exact hlipNeg t ht (-a) (-b) (by linarith) (by linarith)) x hx)
  rw [ridgeExpTailConst_def]
  have hsum_eq : (|φ 0| + 2 * L * √(Bw ^ 2 + (A + 1) ^ 2) * √(RΩ ^ 2 + 1)) / √(Fintype.card κ) +
      ((|cPos| + (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹) /
        √(Fintype.card κ) +
      (|cNeg| + (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹) /
        √(Fintype.card κ)) =
      (|φ 0| + 2 * L * √(Bw ^ 2 + (Bw * RΩ + 1) ^ 2) * √(RΩ ^ 2 + 1) + |cNeg| + |cPos| +
        2 * (C₀ + 2 * C₁ * √(Bw ^ 2 + 1) * √(RΩ ^ 2 + 1)) * (Real.exp α - 1)⁻¹) /
        √(Fintype.card κ) := by dsimp [A]; ring
  linarith

/-- Weight-dependent scaling bound via `absEmpiricalRademacherComplexity_convexHull`. -/
theorem absEmpiricalRademacherComplexity_scale_boundedRidgeClass_le {d : ℕ} {φ : ℝ → ℝ}
    {Bw M : ℝ} (hM : 0 ≤ M) {c : EuclideanSpace ℝ (Fin d) → ℝ}
    (hc : ∀ w, ‖w‖ ≤ Bw → |c w| ≤ M) {κ : Type*} [Fintype κ]
    (x : κ → EuclideanSpace ℝ (Fin d))
    (hbdd : ∃ C, ∀ f ∈ boundedRidgeClass d φ Bw, ∀ i : κ, |f (x i)| ≤ C) :
    absEmpiricalRademacherComplexity
        {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
          f = fun z ↦ c w * φ (⟪w, z⟫_ℝ + b)} x ≤
      M * absEmpiricalRademacherComplexity (boundedRidgeClass d φ Bw) x := by
  classical
  let ℱ := boundedRidgeClass d φ Bw
  let ℱpm := ℱ ∪ (-·) '' ℱ
  let 𝒢 := (M • ·) '' ℱpm
  have hsub : {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
      f = fun z ↦ c w * φ (⟪w, z⟫_ℝ + b)} ⊆ convexHull ℝ 𝒢 := by
    rintro _ ⟨w, b, hw, rfl⟩
    let g : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ φ (⟪w, z⟫_ℝ + b)
    have hg : g ∈ ℱ := ⟨w, b, hw, rfl⟩
    have hg1 : M • g ∈ 𝒢 := ⟨g, Or.inl hg, rfl⟩
    have hg2 : M • (-g) ∈ 𝒢 := ⟨-g, Or.inr ⟨g, hg, rfl⟩, rfl⟩
    rcases eq_or_lt_of_le hM with rfl | hM_pos
    · have hcw : c w = 0 := abs_nonpos_iff.mp (hc w hw)
      have hmem : (fun z ↦ c w * φ (⟪w, z⟫_ℝ + b)) = (0 : ℝ) • g := by ext z; simp [hcw]
      rw [hmem]; simpa using subset_convexHull ℝ 𝒢 hg1
    · let a : ℝ := (M + c w) / (2 * M); let b' : ℝ := (M - c w) / (2 * M)
      have hcw := abs_le.mp (hc w hw)
      have hcomb : (fun z ↦ c w * φ (⟪w, z⟫_ℝ + b)) = a • (M • g) + b' • (M • (-g)) := by
        ext z; simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul, g]
        dsimp [a, b']; field_simp; ring
      rw [hcomb]
      exact convex_convexHull ℝ 𝒢 (subset_convexHull ℝ 𝒢 hg1) (subset_convexHull ℝ 𝒢 hg2)
        (div_nonneg (by linarith) (by positivity)) (div_nonneg (by linarith) (by positivity))
        (by dsimp [a, b']; field_simp; ring)
  obtain ⟨C, hC⟩ := hbdd
  have hbdd_pm : ∃ C', ∀ f ∈ ℱpm, ∀ i : κ, |f (x i)| ≤ C' :=
    ⟨C, fun f hf i ↦ hf.elim (fun h ↦ hC f h i) fun ⟨g, hg, hEq⟩ ↦ hEq ▸ by simpa using hC g hg i⟩
  have hbdd_𝒢 : ∃ C', ∀ f ∈ 𝒢, ∀ i : κ, |f (x i)| ≤ C' := by
    obtain ⟨C', hC'⟩ := hbdd_pm
    refine ⟨M * max C' 0, fun _ ⟨f, hf, hEq⟩ i ↦ ?_⟩
    rw [← hEq]; simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg hM]
    exact mul_le_mul_of_nonneg_left ((hC' f hf i).trans (le_max_left _ _)) hM
  have hbdd_cvx : ∃ C', ∀ f ∈ convexHull ℝ 𝒢, ∀ i : κ, |f (x i)| ≤ C' := by
    obtain ⟨C', hC'⟩ := hbdd_𝒢
    refine ⟨max C' 0, fun g hg i ↦ mem_convexHull_iff.mp hg
      {h : EuclideanSpace ℝ (Fin d) → ℝ | |h (x i)| ≤ max C' 0}
      (fun f hf ↦ (hC' f hf i).trans (le_max_left _ _)) (fun u hu v hv a b ha hb hab ↦ ?_)⟩
    simp only [mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hu hv ⊢
    calc |a * u (x i) + b * v (x i)|
        ≤ |a * u (x i)| + |b * v (x i)| := abs_add_le _ _
      _ = a * |u (x i)| + b * |v (x i)| := by rw [abs_mul, abs_mul, abs_of_nonneg ha,
          abs_of_nonneg hb]
      _ ≤ a * max C' 0 + b * max C' 0 := add_le_add (mul_le_mul_of_nonneg_left hu ha)
          (mul_le_mul_of_nonneg_left hv hb)
      _ = max C' 0 := by rw [← add_mul, hab, one_mul]
  have hpm_eq : absEmpiricalRademacherComplexity ℱpm x = absEmpiricalRademacherComplexity ℱ x := by
    rw [absEmpRad_eq_radSum, absEmpRad_eq_radSum]
    refine Finset.expect_congr rfl fun ε _ ↦ congrArg sSup ?_
    ext y; simp only [mem_image, ℱpm, mem_union]
    constructor
    · rintro ⟨_, hf | ⟨f, hf, rfl⟩, rfl⟩
      · exact ⟨_, hf, rfl⟩
      · exact ⟨f, hf, by
          rw [show (-f) ∘ x = -(f ∘ x) from rfl, radSum]; simp [Finset.sum_neg_distrib, mul_neg]⟩
    · rintro ⟨f, hf, rfl⟩; exact ⟨f, Or.inl hf, rfl⟩
  calc absEmpiricalRademacherComplexity
        {f | ∃ (w : EuclideanSpace ℝ (Fin d)) (b : ℝ), ‖w‖ ≤ Bw ∧
          f = fun z ↦ c w * φ (⟪w, z⟫_ℝ + b)} x
      ≤ absEmpiricalRademacherComplexity (convexHull ℝ 𝒢) x :=
        absEmpiricalRademacherComplexity_mono hsub hbdd_cvx
    _ = absEmpiricalRademacherComplexity 𝒢 x := absEmpiricalRademacherComplexity_convexHull hbdd_𝒢
    _ = |M| * absEmpiricalRademacherComplexity ℱpm x :=
        absEmpiricalRademacherComplexity_smul M ℱpm x
    _ = M * absEmpiricalRademacherComplexity ℱ x := by rw [abs_of_nonneg hM, hpm_eq]

end ExpTailRidge

end PaperLib.ProbabilityTheory
