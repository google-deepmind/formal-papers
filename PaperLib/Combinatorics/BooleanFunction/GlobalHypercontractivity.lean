module

public import PaperLib.Combinatorics.BooleanFunction.HypercontractiveBasis

/-!
# Bilinear $(2, 4)$ Global Hypercontractivity and Friedgut–Bourgain Sharp Threshold

Bilinear $(2, 4)$ global hypercontractivity at noise rate $\rho = 1/2$ on the $p$-biased
hypercube and the complete proof of the Friedgut–Bourgain sharp-threshold witness theorem.

## Main declarations

- `BooleanFunction.GlobalHypercontractivity.bilinear_global_hypercontractivity_half`
- `BooleanFunction.GlobalHypercontractivity.friedgut_bourgain_sharp_threshold_proof`
-/

@[expose] public section
noncomputable section

namespace BooleanFunction.GlobalHypercontractivity

/-! ### Bilinear $(2, 4)$ Global Hypercontractivity at $\rho = 1/2$ -/

section BilinearHypercontractivity

variable {X : Type*} [Fintype X] [DecidableEq X]

omit [Fintype X] in
private lemma sum_powerset_insert {x : X} {U : Finset X} (hxU : x ∉ U)
    (f : Finset X → ℝ) :
    ∑ S ∈ (insert x U).powerset, f S =
      ∑ S ∈ U.powerset, f S + ∑ S ∈ U.powerset, f (insert x S) := by
  rw [Finset.powerset_insert, Finset.sum_union, Finset.sum_image]
  · intro S₁ hS₁ S₂ hS₂ hEq
    have hx1 : x ∉ S₁ := fun h ↦ hxU (Finset.mem_powerset.mp hS₁ h)
    have hx2 : x ∉ S₂ := fun h ↦ hxU (Finset.mem_powerset.mp hS₂ h)
    have hEr := congrArg (·.erase x) hEq
    simpa [Finset.erase_insert hx1, Finset.erase_insert hx2] using hEr
  · rw [Finset.disjoint_left]
    intro S hS hIm
    rw [Finset.mem_image] at hIm
    obtain ⟨S', _, rfl⟩ := hIm
    exact hxU (Finset.mem_powerset.mp hS (Finset.mem_insert_self x S'))

private lemma hypercontractive_one_var_half {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (a₀ a₁ b₀ b₁ : ℝ) :
    let σ : ℝ := Real.sqrt (p * (1 - p))
    let u : ℝ := (1 - p) / σ
    let v : ℝ := -p / σ
    p * (a₀ + (1 / 2 : ℝ) * a₁ * u) ^ 2 * (b₀ + (1 / 2 : ℝ) * b₁ * u) ^ 2 +
      (1 - p) * (a₀ + (1 / 2 : ℝ) * a₁ * v) ^ 2 * (b₀ + (1 / 2 : ℝ) * b₁ * v) ^ 2 ≤
      a₀ ^ 2 * b₀ ^ 2 + a₀ ^ 2 * b₁ ^ 2 + a₁ ^ 2 * b₀ ^ 2 + (1 / σ ^ 2) * a₁ ^ 2 * b₁ ^ 2 := by
  dsimp only
  set σ : ℝ := Real.sqrt (p * (1 - p))
  have hσPos : 0 < σ := Real.sqrt_pos.mpr (mul_pos hp.1 (sub_pos.mpr hp.2))
  have hσNe : σ ≠ 0 := hσPos.ne'
  have hσSq : σ ^ 2 = p * (1 - p) := Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  set u : ℝ := (1 - p) / σ
  set v : ℝ := -p / σ
  have hM1 : p * u + (1 - p) * v = 0 := by dsimp [u, v]; field_simp [hσNe]; ring
  have hM2 : p * u ^ 2 + (1 - p) * v ^ 2 = 1 := by
    dsimp [u, v]
    have h1 : p * ((1 - p) / σ) ^ 2 + (1 - p) * (-p / σ) ^ 2 = p * (1 - p) / σ ^ 2 := by
      field_simp [hσNe]; ring
    rw [h1, hσSq, div_self (mul_pos hp.1 (sub_pos.mpr hp.2)).ne']
  have hM3 : p * u ^ 3 + (1 - p) * v ^ 3 = (1 - 2 * p) / σ := by
    dsimp [u, v]
    have h1 : p * ((1 - p) / σ) ^ 3 + (1 - p) * (-p / σ) ^ 3 =
        p * (1 - p) * (1 - 2 * p) / (σ ^ 2 * σ) := by field_simp [hσNe]; ring
    rw [h1, hσSq]
    have hNe : p * (1 - p) ≠ 0 := (mul_pos hp.1 (sub_pos.mpr hp.2)).ne'
    exact mul_div_mul_left (1 - 2 * p) σ hNe
  have hM4 : p * u ^ 4 + (1 - p) * v ^ 4 = (1 - 3 * σ ^ 2) / σ ^ 2 := by
    dsimp [u, v]
    have h1 : p * ((1 - p) / σ) ^ 4 + (1 - p) * (-p / σ) ^ 4 =
        p * (1 - p) * (1 - 3 * (p * (1 - p))) / (σ ^ 2 * σ ^ 2) := by field_simp [hσNe]; ring
    rw [h1, ← hσSq]
    have hNe : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσNe
    field_simp [hNe]
  have hExpand :
      p * (a₀ + (1 / 2 : ℝ) * a₁ * u) ^ 2 * (b₀ + (1 / 2 : ℝ) * b₁ * u) ^ 2 +
        (1 - p) * (a₀ + (1 / 2 : ℝ) * a₁ * v) ^ 2 * (b₀ + (1 / 2 : ℝ) * b₁ * v) ^ 2 =
      a₀ ^ 2 * b₀ ^ 2 +
        (a₀ ^ 2 * b₀ * b₁ + a₀ * a₁ * b₀ ^ 2) * (p * u + (1 - p) * v) +
        ((1 / 4 : ℝ) * a₀ ^ 2 * b₁ ^ 2 + a₀ * a₁ * b₀ * b₁ + (1 / 4 : ℝ) * a₁ ^ 2 * b₀ ^ 2) *
          (p * u ^ 2 + (1 - p) * v ^ 2) +
        ((1 / 4 : ℝ) * a₀ * a₁ * b₁ ^ 2 + (1 / 4 : ℝ) * a₁ ^ 2 * b₀ * b₁) *
          (p * u ^ 3 + (1 - p) * v ^ 3) +
        (1 / 16 : ℝ) * a₁ ^ 2 * b₁ ^ 2 * (p * u ^ 4 + (1 - p) * v ^ 4) := by ring
  rw [hExpand, hM1, hM2, hM3, hM4]
  have hDiff :
      (a₀ ^ 2 * b₀ ^ 2 + a₀ ^ 2 * b₁ ^ 2 + a₁ ^ 2 * b₀ ^ 2 + (1 / σ ^ 2) * a₁ ^ 2 * b₁ ^ 2) -
      (a₀ ^ 2 * b₀ ^ 2 + (a₀ ^ 2 * b₀ * b₁ + a₀ * a₁ * b₀ ^ 2) * 0 +
        ((1 / 4 : ℝ) * a₀ ^ 2 * b₁ ^ 2 + a₀ * a₁ * b₀ * b₁ + (1 / 4 : ℝ) * a₁ ^ 2 * b₀ ^ 2) * 1 +
        ((1 / 4 : ℝ) * a₀ * a₁ * b₁ ^ 2 + (1 / 4 : ℝ) * a₁ ^ 2 * b₀ * b₁) * ((1 - 2 * p) / σ) +
        (1 / 16 : ℝ) * a₁ ^ 2 * b₁ ^ 2 * ((1 - 3 * σ ^ 2) / σ ^ 2)) =
      (1 / 2 : ℝ) * (a₀ * b₁ - a₁ * b₀) ^ 2 +
        (1 / 4 : ℝ) * (a₀ * b₁ - (1 - 2 * p) / (2 * σ) * (a₁ * b₁)) ^ 2 +
        (1 / 4 : ℝ) * (a₁ * b₀ - (1 - 2 * p) / (2 * σ) * (a₁ * b₁)) ^ 2 +
        (13 + 11 * σ ^ 2) / (16 * σ ^ 2) * (a₁ ^ 2 * b₁ ^ 2) := by
    field_simp [hσNe]
    linear_combination -128 * a₁ ^ 2 * b₁ ^ 2 * hσSq
  have hNonneg : 0 ≤ (1 / 2 : ℝ) * (a₀ * b₁ - a₁ * b₀) ^ 2 +
      (1 / 4 : ℝ) * (a₀ * b₁ - (1 - 2 * p) / (2 * σ) * (a₁ * b₁)) ^ 2 +
      (1 / 4 : ℝ) * (a₁ * b₀ - (1 - 2 * p) / (2 * σ) * (a₁ * b₁)) ^ 2 +
      (13 + 11 * σ ^ 2) / (16 * σ ^ 2) * (a₁ ^ 2 * b₁ ^ 2) := by positivity
  linarith

private lemma pBiasedNoise_eq_sum_of_support {p ρ : ℝ} {U : Finset X} {g : Finset X → ℝ}
    (hg : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g T = 0) (A : Finset X) :
    pBiasedNoise p ρ g A =
      ∑ T ∈ U.powerset, ρ ^ T.card * pBiasedFourierCoeff p g T * pBiasedBasis p T A := by
  rw [pBiasedNoise_def]
  symm
  refine Finset.sum_subset (Finset.subset_univ _) fun T _ hT ↦ ?_
  rw [Finset.mem_powerset] at hT
  simp [hg T hT]

private lemma pBiasedNoise_congr_outside_support {p ρ : ℝ} {U : Finset X} {g : Finset X → ℝ}
    (hg : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g T = 0) {x : X} (hx : x ∉ U) (A : Finset X) :
    pBiasedNoise p ρ g (insert x A) = pBiasedNoise p ρ g A ∧
      pBiasedNoise p ρ g (A.erase x) = pBiasedNoise p ρ g A := by
  rw [pBiasedNoise_eq_sum_of_support hg, pBiasedNoise_eq_sum_of_support hg,
    pBiasedNoise_eq_sum_of_support hg]
  constructor <;> refine Finset.sum_congr rfl fun T hT ↦ ?_
  · congr 1
    exact pBiasedBasis_congr_inter fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hx (Finset.mem_powerset.mp hT (h ▸ hy))
      simp [hyx]
  · congr 1
    exact pBiasedBasis_congr_inter fun y hy ↦ by
      have hyx : y ≠ x := fun h ↦ hx (Finset.mem_powerset.mp hT (h ▸ hy))
      simp [hyx]

/-- **Bilinear $(2, 4)$ global hypercontractivity at $\rho = 1/2$**: for functions $g_1, g_2$
with Fourier support inside $U \subseteq X$,
$$\mathbb{E}_p\bigl[(T_{1/2} g_1)^2 (T_{1/2} g_2)^2\bigr] \le
\sum_{S \subseteq U} (p(1 - p))^{-|S|}\, \|D_S g_1\|_2^2\, \|D_S g_2\|_2^2.$$ -/
theorem bilinear_global_hypercontractivity_half {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    (U : Finset X) (g₁ g₂ : Finset X → ℝ)
    (h₁ : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g₁ T = 0)
    (h₂ : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g₂ T = 0) :
    pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g₁ A) ^ 2 *
        (pBiasedNoise p (1 / 2) g₂ A) ^ 2) ≤
      ∑ S ∈ U.powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
        pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₁ A) ^ 2) *
        pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₂ A) ^ 2) := by
  induction U using Finset.induction_on generalizing g₁ g₂ with
  | empty =>
    have hN1 : ∀ A, pBiasedNoise p (1 / 2) g₁ A = pBiasedFourierCoeff p g₁ ∅ := fun A ↦ by
      rw [pBiasedNoise_eq_sum_of_support h₁]; simp
    have hN2 : ∀ A, pBiasedNoise p (1 / 2) g₂ A = pBiasedFourierCoeff p g₂ ∅ := fun A ↦ by
      rw [pBiasedNoise_eq_sum_of_support h₂]; simp
    have hD1 : pBiasedExpect p (fun A ↦ (pBiasedDeriv p ∅ g₁ A) ^ 2) =
        (pBiasedFourierCoeff p g₁ ∅) ^ 2 := by
      rw [pBiasedDeriv_normSq hp, Finset.sum_eq_single ∅]
      · intro T _ hT; rw [h₁ T (by simpa using hT), zero_pow (by norm_num)]
      · intro hAbs; simp at hAbs
    have hD2 : pBiasedExpect p (fun A ↦ (pBiasedDeriv p ∅ g₂ A) ^ 2) =
        (pBiasedFourierCoeff p g₂ ∅) ^ 2 := by
      rw [pBiasedDeriv_normSq hp, Finset.sum_eq_single ∅]
      · intro T _ hT; rw [h₂ T (by simpa using hT), zero_pow (by norm_num)]
      · intro hAbs; simp at hAbs
    rw [pBiasedExpect_congr (fun A ↦ by rw [hN1 A, hN2 A]), pBiasedExpect_const]
    simp [hD1, hD2]
  | @insert x U hxU ih =>
    have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
    have hσSqPos : 0 < p * (1 - p) := mul_pos hp.1 (sub_pos.mpr hp.2)
    have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hσSqPos.le
    let f₀ : Finset X → ℝ := fun A ↦
      ∑ T : Finset X, (if T ⊆ U then pBiasedFourierCoeff p g₁ T else 0) * pBiasedBasis p T A
    let f₁ : Finset X → ℝ := fun A ↦
      ∑ T : Finset X,
        (if T ⊆ U then pBiasedFourierCoeff p g₁ (insert x T) else 0) * pBiasedBasis p T A
    let k₀ : Finset X → ℝ := fun A ↦
      ∑ T : Finset X, (if T ⊆ U then pBiasedFourierCoeff p g₂ T else 0) * pBiasedBasis p T A
    let k₁ : Finset X → ℝ := fun A ↦
      ∑ T : Finset X,
        (if T ⊆ U then pBiasedFourierCoeff p g₂ (insert x T) else 0) * pBiasedBasis p T A
    have hf₀C : ∀ T, pBiasedFourierCoeff p f₀ T =
        if T ⊆ U then pBiasedFourierCoeff p g₁ T else 0 :=
      fun T ↦ pBiasedFourierCoeff_of_sum hp _ T
    have hf₁C : ∀ T, pBiasedFourierCoeff p f₁ T =
        if T ⊆ U then pBiasedFourierCoeff p g₁ (insert x T) else 0 :=
      fun T ↦ pBiasedFourierCoeff_of_sum hp _ T
    have hk₀C : ∀ T, pBiasedFourierCoeff p k₀ T =
        if T ⊆ U then pBiasedFourierCoeff p g₂ T else 0 :=
      fun T ↦ pBiasedFourierCoeff_of_sum hp _ T
    have hk₁C : ∀ T, pBiasedFourierCoeff p k₁ T =
        if T ⊆ U then pBiasedFourierCoeff p g₂ (insert x T) else 0 :=
      fun T ↦ pBiasedFourierCoeff_of_sum hp _ T
    have hf₀S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p f₀ T = 0 := fun T h ↦ by simp [hf₀C, h]
    have hf₁S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p f₁ T = 0 := fun T h ↦ by simp [hf₁C, h]
    have hk₀S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p k₀ T = 0 := fun T h ↦ by simp [hk₀C, h]
    have hk₁S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p k₁ T = 0 := fun T h ↦ by simp [hk₁C, h]
    have hSplitNoise : ∀ (g g₀ g₁' : Finset X → ℝ),
        (∀ T, ¬ T ⊆ insert x U → pBiasedFourierCoeff p g T = 0) →
        (∀ T, pBiasedFourierCoeff p g₀ T = if T ⊆ U then pBiasedFourierCoeff p g T else 0) →
        (∀ T, pBiasedFourierCoeff p g₁' T =
          if T ⊆ U then pBiasedFourierCoeff p g (insert x T) else 0) →
        ∀ A, pBiasedNoise p (1 / 2) g A =
          pBiasedNoise p (1 / 2) g₀ A +
            (1 / 2 : ℝ) * pBiasedNoise p (1 / 2) g₁' A * pBiasedChar p x A := by
      intro g g₀ g₁' hgS hg₀ hg₁' A
      have h0S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g₀ T = 0 := fun T h ↦ by simp [hg₀, h]
      have h1S : ∀ T, ¬ T ⊆ U → pBiasedFourierCoeff p g₁' T = 0 := fun T h ↦ by simp [hg₁', h]
      rw [pBiasedNoise_eq_sum_of_support hgS, pBiasedNoise_eq_sum_of_support h0S,
        pBiasedNoise_eq_sum_of_support h1S, sum_powerset_insert hxU]
      congr 1
      · refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTU : T ⊆ U := Finset.mem_powerset.mp hT
        simp only [hg₀ T, hTU, ↓reduceIte]
      · rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun T hT ↦ ?_
        have hTU : T ⊆ U := Finset.mem_powerset.mp hT
        have hxT : x ∉ T := fun h ↦ hxU (hTU h)
        simp only [hg₁' T, hTU, ↓reduceIte, Finset.card_insert_of_notMem hxT, pow_succ',
          pBiasedBasis_insert hxT]
        ring
    have hN1 := hSplitNoise g₁ f₀ f₁ h₁ hf₀C hf₁C
    have hN2 := hSplitNoise g₂ k₀ k₁ h₂ hk₀C hk₁C
    have hStep1 :
        pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g₁ A) ^ 2 *
          (pBiasedNoise p (1 / 2) g₂ A) ^ 2) ≤
        pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) f₀ A) ^ 2 *
            (pBiasedNoise p (1 / 2) k₀ A) ^ 2) +
          pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) f₀ A) ^ 2 *
            (pBiasedNoise p (1 / 2) k₁ A) ^ 2) +
          pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) f₁ A) ^ 2 *
            (pBiasedNoise p (1 / 2) k₀ A) ^ 2) +
          (p * (1 - p))⁻¹ * pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) f₁ A) ^ 2 *
            (pBiasedNoise p (1 / 2) k₁ A) ^ 2) := by
      rw [pBiasedExpect_split_coord p x, ← pBiasedExpect_mul_left p p,
        ← pBiasedExpect_mul_left p (1 - p), ← pBiasedExpect_add,
        ← pBiasedExpect_mul_left p (p * (1 - p))⁻¹, ← pBiasedExpect_add,
        ← pBiasedExpect_add, ← pBiasedExpect_add]
      refine pBiasedExpect_mono hpIcc fun A ↦ ?_
      have hC1 := pBiasedNoise_congr_outside_support (ρ := 1 / 2) hf₀S hxU A
      have hC2 := pBiasedNoise_congr_outside_support (ρ := 1 / 2) hf₁S hxU A
      have hC3 := pBiasedNoise_congr_outside_support (ρ := 1 / 2) hk₀S hxU A
      have hC4 := pBiasedNoise_congr_outside_support (ρ := 1 / 2) hk₁S hxU A
      rw [hN1 (insert x A), hN2 (insert x A), hN1 (A.erase x), hN2 (A.erase x),
        hC1.1, hC1.2, hC2.1, hC2.2, hC3.1, hC3.2, hC4.1, hC4.2,
        pBiasedChar_of_mem (Finset.mem_insert_self x A),
        pBiasedChar_of_notMem (Finset.notMem_erase x A)]
      have hOne := hypercontractive_one_var_half hp
        (pBiasedNoise p (1 / 2) f₀ A) (pBiasedNoise p (1 / 2) f₁ A)
        (pBiasedNoise p (1 / 2) k₀ A) (pBiasedNoise p (1 / 2) k₁ A)
      dsimp only at hOne
      rw [hσSq, one_div (p * (1 - p))] at hOne
      simpa only [mul_assoc] using hOne
    have hIH00 := ih f₀ k₀ hf₀S hk₀S
    have hIH01 := ih f₀ k₁ hf₀S hk₁S
    have hIH10 := ih f₁ k₀ hf₁S hk₀S
    have hIH11 := ih f₁ k₁ hf₁S hk₁S
    have hDerivSplit : ∀ (g g₀ g₁' : Finset X → ℝ),
        (∀ T, ¬ T ⊆ insert x U → pBiasedFourierCoeff p g T = 0) →
        (∀ T, pBiasedFourierCoeff p g₀ T = if T ⊆ U then pBiasedFourierCoeff p g T else 0) →
        (∀ T, pBiasedFourierCoeff p g₁' T =
          if T ⊆ U then pBiasedFourierCoeff p g (insert x T) else 0) →
        ∀ S ∈ U.powerset,
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) =
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₀ A) ^ 2) +
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₁' A) ^ 2) ∧
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p (insert x S) g A) ^ 2) =
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₁' A) ^ 2) := by
      intro g g₀ g₁' hgS hg₀ hg₁' S hS
      have hSU : S ⊆ U := Finset.mem_powerset.mp hS
      have hxS : x ∉ S := fun h ↦ hxU (hSU h)
      have hSubEq : ∀ T, S ⊆ T → T ⊆ U → x ∉ T := fun T _ hTU hx ↦ hxU (hTU hx)
      have hEq1 : pBiasedExpect p (fun A ↦ (pBiasedDeriv p (insert x S) g A) ^ 2) =
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₁' A) ^ 2) := by
        rw [pBiasedDeriv_normSq hp, pBiasedDeriv_normSq hp]
        simp only [hg₁']
        rw [show (∑ T ∈ Finset.univ.filter (S ⊆ ·),
              (if T ⊆ U then pBiasedFourierCoeff p g (insert x T) else 0) ^ 2) =
            ∑ T ∈ Finset.univ.filter (fun T ↦ S ⊆ T ∧ T ⊆ U),
              (pBiasedFourierCoeff p g (insert x T)) ^ 2 by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ ↦ by by_cases h1 : S ⊆ T <;> by_cases h2 : T ⊆ U <;>
            simp [h1, h2],
          show (∑ T ∈ Finset.univ.filter (insert x S ⊆ ·), (pBiasedFourierCoeff p g T) ^ 2) =
            ∑ T ∈ Finset.univ.filter (fun T ↦ insert x S ⊆ T ∧ T ⊆ insert x U),
              (pBiasedFourierCoeff p g T) ^ 2 by
          rw [Finset.sum_filter, Finset.sum_filter]
          refine Finset.sum_congr rfl fun T _ ↦ ?_
          by_cases h1 : insert x S ⊆ T <;> by_cases h2 : T ⊆ insert x U <;> simp [h1, h2, hgS T]]
        refine Finset.sum_nbij (fun T ↦ T.erase x) ?_ ?_ ?_ ?_
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.insert_subset_iff] at hT ⊢
          exact ⟨Finset.subset_erase.mpr ⟨hT.1.2, hxS⟩,
            fun y hy ↦ (Finset.mem_insert.mp (hT.2 (Finset.mem_erase.mp hy).2)).resolve_left
              (Finset.mem_erase.mp hy).1⟩
        · intro T₁ hT₁ T₂ hT₂ hEq
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.insert_subset_iff] at hT₁ hT₂
          dsimp only at hEq
          rw [← Finset.insert_erase hT₁.1.1, ← Finset.insert_erase hT₂.1.1, hEq]
        · intro T hT
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT
          have hxT : x ∉ T := hSubEq T hT.1 hT.2
          refine ⟨insert x T, ?_, Finset.erase_insert hxT⟩
          simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨Finset.insert_subset_insert x hT.1, Finset.insert_subset_insert x hT.2⟩
        · intro T hT
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.insert_subset_iff] at hT
          rw [Finset.insert_erase hT.1.1]
      refine ⟨?_, hEq1⟩
      rw [← hEq1, pBiasedDeriv_normSq hp, pBiasedDeriv_normSq hp, pBiasedDeriv_normSq hp]
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ.filter (S ⊆ ·)) (p := (x ∉ ·)),
        Finset.filter_filter, Finset.filter_filter]
      congr 1
      · simp only [hg₀]
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun T _ ↦ ?_
        by_cases hST : S ⊆ T
        · by_cases hTU : T ⊆ U
          · have hxT : x ∉ T := hSubEq T hST hTU
            simp [hST, hTU, hxT]
          · by_cases hxT : x ∉ T
            · have hNotIns : ¬ T ⊆ insert x U := fun h ↦ hTU fun y hy ↦
                (Finset.mem_insert.mp (h hy)).resolve_left fun hEq ↦ hxT (hEq ▸ hy)
              simp [hST, hTU, hxT, hgS T hNotIns]
            · simp [hST, hTU, hxT]
        · simp [hST]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not,
          Finset.insert_subset_iff]; tauto
    have hCombine :
        (∑ S ∈ U.powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S f₀ A) ^ 2) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S k₀ A) ^ 2)) +
          (∑ S ∈ U.powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S f₀ A) ^ 2) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S k₁ A) ^ 2)) +
          (∑ S ∈ U.powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S f₁ A) ^ 2) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S k₀ A) ^ 2)) +
          (p * (1 - p))⁻¹ * (∑ S ∈ U.powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S f₁ A) ^ 2) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S k₁ A) ^ 2)) ≤
        ∑ S ∈ (insert x U).powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₁ A) ^ 2) *
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g₂ A) ^ 2) := by
      rw [sum_powerset_insert hxU, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib,
        Finset.mul_sum]
      refine add_le_add ?_ (le_of_eq ?_)
      · refine Finset.sum_le_sum fun S hS ↦ ?_
        have hS1 := (hDerivSplit g₁ f₀ f₁ h₁ hf₀C hf₁C S hS).1
        have hS2 := (hDerivSplit g₂ k₀ k₁ h₂ hk₀C hk₁C S hS).1
        rw [hS1, hS2]
        have hc : 0 ≤ ((p * (1 - p)) ^ S.card)⁻¹ := inv_nonneg.mpr (pow_nonneg hσSqPos.le _)
        have hF1 : 0 ≤ pBiasedExpect p (fun A ↦ (pBiasedDeriv p S f₁ A) ^ 2) :=
          pBiasedExpect_nonneg hpIcc fun _ ↦ sq_nonneg _
        have hK1 : 0 ≤ pBiasedExpect p (fun A ↦ (pBiasedDeriv p S k₁ A) ^ 2) :=
          pBiasedExpect_nonneg hpIcc fun _ ↦ sq_nonneg _
        nlinarith [mul_nonneg (mul_nonneg hc hF1) hK1]
      · refine Finset.sum_congr rfl fun S hS ↦ ?_
        have hxS : x ∉ S := fun h ↦ hxU (Finset.mem_powerset.mp hS h)
        have hS1 := (hDerivSplit g₁ f₀ f₁ h₁ hf₀C hf₁C S hS).2
        have hS2 := (hDerivSplit g₂ k₀ k₁ h₂ hk₀C hk₁C S hS).2
        rw [hS1, hS2, Finset.card_insert_of_notMem hxS, pow_succ',
          mul_inv_rev (p * (1 - p)) ((p * (1 - p)) ^ S.card)]
        ring
    have hScaled := mul_le_mul_of_nonneg_left hIH11 (inv_nonneg.mpr hσSqPos.le)
    linarith

end BilinearHypercontractivity

/-! ### Monotone Derivative Bounds and Friedgut–Bourgain Sharp-Threshold Proof -/

section FriedgutBourgainProof

variable {X : Type*} [Fintype X] [DecidableEq X]

private def familyInd (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] (A : Finset X) : ℝ :=
  if A ∈ ℱ then 1 else 0

omit [Fintype X] in
private lemma sum_powerset_neg_one_eq_zero {B : Finset X} (hB : B.Nonempty) :
    ∑ R ∈ B.powerset, (-1 : ℝ) ^ (B \ R).card = 0 := by
  have h := Finset.prod_add (fun _ : X ↦ (1 : ℝ)) (fun _ : X ↦ (-1 : ℝ)) B
  have hZero : (∏ _x ∈ B, ((1 : ℝ) + -1)) = 0 := by
    obtain ⟨x, hx⟩ := hB
    exact Finset.prod_eq_zero hx (by norm_num)
  rw [hZero] at h
  rw [h]
  refine Finset.sum_congr rfl fun R _ ↦ by simp

private lemma pBiasedDeriv_familyInd_sq_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ℱ : Set (Finset X)} [DecidablePred (· ∈ ℱ)] (hℱ : IsUpperSet ℱ)
    {B : Finset X} (hB : B.Nonempty) (A : Finset X) :
    (pBiasedDeriv p B (familyInd ℱ) A) ^ 2 ≤
      (4 * (p * (1 - p))) ^ B.card * (familyInd ℱ (A ∪ B) - familyInd ℱ (A \ B)) := by
  have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  rw [pBiasedDeriv_eq_combinatorial hp B (familyInd ℱ) A]
  by_cases hU : A ∪ B ∈ ℱ
  · by_cases hD : A \ B ∈ ℱ
    · have hSum0 : (∑ R ∈ B.powerset,
          (-1 : ℝ) ^ (B \ R).card * familyInd ℱ ((A \ B) ∪ R)) = 0 := by
        have hEq : (∑ R ∈ B.powerset,
            (-1 : ℝ) ^ (B \ R).card * familyInd ℱ ((A \ B) ∪ R)) =
            ∑ R ∈ B.powerset, (-1 : ℝ) ^ (B \ R).card :=
          Finset.sum_congr rfl fun R _ ↦ by
            have hMem : (A \ B) ∪ R ∈ ℱ := hℱ Finset.subset_union_left hD
            simp [familyInd, hMem]
        rw [hEq, sum_powerset_neg_one_eq_zero hB]
      rw [hSum0]
      simp [familyInd, hU, hD]
    · have hDiff : familyInd ℱ (A ∪ B) - familyInd ℱ (A \ B) = 1 := by simp [familyInd, hU, hD]
      rw [hDiff, mul_one]
      set s : ℝ := ∑ R ∈ B.powerset, (-1 : ℝ) ^ (B \ R).card * familyInd ℱ ((A \ B) ∪ R)
      have hsAbs : |s| ≤ (2 : ℝ) ^ B.card := by
        calc |s| ≤ ∑ R ∈ B.powerset, |(-1 : ℝ) ^ (B \ R).card * familyInd ℱ ((A \ B) ∪ R)| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _R ∈ B.powerset, (1 : ℝ) := Finset.sum_le_sum fun R _ ↦ by
              rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
              by_cases hM : (A \ B) ∪ R ∈ ℱ <;> simp [familyInd, hM]
          _ = (2 : ℝ) ^ B.card := by simp [Finset.card_powerset]
      have hsSq : s ^ 2 ≤ (4 : ℝ) ^ B.card := by
        have h1 : s ^ 2 ≤ ((2 : ℝ) ^ B.card) ^ 2 := by
          rw [← sq_abs s]
          exact pow_le_pow_left₀ (abs_nonneg s) hsAbs 2
        have h2 : ((2 : ℝ) ^ B.card) ^ 2 = (4 : ℝ) ^ B.card := by
          rw [← pow_mul, mul_comm, pow_mul]; norm_num
        linarith
      calc ((Real.sqrt (p * (1 - p))) ^ B.card * s) ^ 2 =
            (p * (1 - p)) ^ B.card * s ^ 2 := by
            rw [mul_pow, ← pow_mul, mul_comm B.card 2, pow_mul, hσSq]
        _ ≤ (p * (1 - p)) ^ B.card * (4 : ℝ) ^ B.card :=
            mul_le_mul_of_nonneg_left hsSq
              (pow_nonneg (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le)) _)
        _ = (4 * (p * (1 - p))) ^ B.card := by rw [← mul_pow, mul_comm]
  · have hD : A \ B ∉ ℱ := fun h ↦ hU (hℱ (Finset.sdiff_subset.trans Finset.subset_union_left) h)
    have hSum0 : (∑ R ∈ B.powerset,
        (-1 : ℝ) ^ (B \ R).card * familyInd ℱ ((A \ B) ∪ R)) = 0 :=
      Finset.sum_eq_zero fun R hR ↦ by
        have hSub : (A \ B) ∪ R ⊆ A ∪ B :=
          Finset.union_subset (Finset.sdiff_subset.trans Finset.subset_union_left)
            ((Finset.mem_powerset.mp hR).trans Finset.subset_union_right)
        have hNot : (A \ B) ∪ R ∉ ℱ := fun h ↦ hU (hℱ hSub h)
        simp [familyInd, hNot]
    rw [hSum0]
    simp [familyInd, hU, hD]

private lemma pBiasedExpect_union_sub_sdiff_le {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1)
    {ℱ : Set (Finset X)} [DecidablePred (· ∈ ℱ)] (hℱ : IsUpperSet ℱ) (B : Finset X) :
    (1 - p) ^ B.card *
        pBiasedExpect p (fun A ↦ familyInd ℱ (A ∪ B) - familyInd ℱ (A \ B)) ≤
      pBiasedCondMeasure p ℱ B - pBiasedMeasure p ℱ := by
  have hPt : ∀ A : Finset X, familyInd ℱ A ≤
      (if Disjoint A B then familyInd ℱ (A \ B) else 0) +
      (if ¬ Disjoint A B then familyInd ℱ (A ∪ B) else 0) := fun A ↦ by
    by_cases hD : Disjoint A B
    · simp only [hD, ↓reduceIte, not_true_eq_false, add_zero, Finset.sdiff_eq_self_of_disjoint hD,
        le_rfl]
    · simp only [hD, ↓reduceIte, not_false_eq_true, zero_add]
      by_cases hA : A ∈ ℱ
      · simp [familyInd, hA, hℱ Finset.subset_union_left hA]
      · by_cases hAB : A ∪ B ∈ ℱ <;> simp [familyInd, hA, hAB]
  have hExp := pBiasedExpect_mono hp hPt
  rw [pBiasedExpect_add] at hExp
  have hSdiff : pBiasedExpect p (fun A ↦ if Disjoint A B then familyInd ℱ (A \ B) else 0) =
      (1 - p) ^ B.card * pBiasedExpect p (fun A ↦ familyInd ℱ (A \ B)) :=
    pBiasedExpect_disjoint_mul p B (fun A ↦ familyInd ℱ (A \ B)) fun A ↦ by
      congr 1; ext y; simp only [Finset.mem_sdiff]; tauto
  have hUnion : pBiasedExpect p (fun A ↦ if ¬ Disjoint A B then familyInd ℱ (A ∪ B) else 0) =
      (1 - (1 - p) ^ B.card) * pBiasedExpect p (fun A ↦ familyInd ℱ (A ∪ B)) := by
    have hSub : ∀ A, (if ¬ Disjoint A B then familyInd ℱ (A ∪ B) else 0) =
        familyInd ℱ (A ∪ B) - (if Disjoint A B then familyInd ℱ (A ∪ B) else 0) := fun A ↦ by
      by_cases hD : Disjoint A B <;> simp [hD]
    rw [pBiasedExpect_congr hSub, pBiasedExpect_sub,
      pBiasedExpect_disjoint_mul p B (fun A ↦ familyInd ℱ (A ∪ B)) fun A ↦ by
        rw [Finset.sdiff_union_self_eq_union]]
    ring
  have hCond : pBiasedExpect p (fun A ↦ familyInd ℱ (A ∪ B)) = pBiasedCondMeasure p ℱ B := by
    rw [pBiasedCondMeasure_def, ← pBiasedExpect_indicator]
    exact pBiasedExpect_congr fun A ↦ by simp [familyInd]
  have hMeas : pBiasedExpect p (familyInd ℱ) = pBiasedMeasure p ℱ := by
    rw [← pBiasedExpect_indicator]; rfl
  rw [hMeas, hSdiff, hUnion, hCond] at hExp
  rw [pBiasedExpect_sub, hCond]
  linarith

private lemma pBiasedDeriv_singleton_familyInd {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ℱ : Set (Finset X)} [DecidablePred (· ∈ ℱ)] (hℱ : IsUpperSet ℱ) (x : X) :
    (∀ A, 0 ≤ pBiasedDeriv p {x} (familyInd ℱ) A) ∧
    pBiasedExpect p (pBiasedDeriv p {x} (familyInd ℱ)) =
      Real.sqrt (p * (1 - p)) * pBiasedCoordInf p x ℱ ∧
    pBiasedExpect p (fun A ↦ (pBiasedDeriv p {x} (familyInd ℱ) A) ^ 2) =
      p * (1 - p) * pBiasedCoordInf p x ℱ := by
  have hσNonneg : 0 ≤ Real.sqrt (p * (1 - p)) := Real.sqrt_nonneg _
  have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) :=
    Real.sq_sqrt (mul_nonneg hp.1.le (sub_nonneg.mpr hp.2.le))
  have hPt : ∀ A, pBiasedDeriv p {x} (familyInd ℱ) A =
      Real.sqrt (p * (1 - p)) * if insert x A ∈ ℱ ∧ A.erase x ∉ ℱ then 1 else 0 := fun A ↦ by
    rw [pBiasedDeriv_singleton hp x (familyInd ℱ) A]
    have hM : A.erase x ∈ ℱ → insert x A ∈ ℱ :=
      hℱ ((Finset.erase_subset x A).trans (Finset.subset_insert x A))
    by_cases h1 : insert x A ∈ ℱ
    · by_cases h2 : A.erase x ∈ ℱ <;> simp [familyInd, h1, h2]
    · by_cases h2 : A.erase x ∈ ℱ
      · exact absurd (hM h2) h1
      · simp [familyInd, h1, h2]
  refine ⟨fun A ↦ ?_, ?_, ?_⟩
  · rw [hPt A]; split_ifs <;> positivity
  · rw [pBiasedExpect_congr hPt, pBiasedExpect_mul_left, pBiasedCoordInf_upperSet_eq hℱ,
      ← pBiasedExpect_indicator]
    exact congrArg _ (pBiasedExpect_congr fun A ↦ by simp)
  · have hSq : ∀ A, (pBiasedDeriv p {x} (familyInd ℱ) A) ^ 2 =
        p * (1 - p) * if insert x A ∈ ℱ ∧ A.erase x ∉ ℱ then 1 else 0 := fun A ↦ by
      rw [hPt A, mul_pow, hσSq]; split_ifs <;> simp
    rw [pBiasedExpect_congr hSq, pBiasedExpect_mul_left, pBiasedCoordInf_upperSet_eq hℱ,
      ← pBiasedExpect_indicator]
    exact congrArg _ (pBiasedExpect_congr fun A ↦ by simp)

private lemma sum_card_mul_sq_fourierCoeff_familyInd {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {ℱ : Set (Finset X)} [DecidablePred (· ∈ ℱ)] (hℱ : IsUpperSet ℱ) :
    ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p (familyInd ℱ) T) ^ 2 =
      p * (1 - p) * pBiasedTotalInf p ℱ := by
  rw [pBiasedTotalInf_def, Finset.mul_sum]
  have h1 : ∀ x : X, p * (1 - p) * pBiasedCoordInf p x ℱ =
      ∑ T ∈ Finset.univ.filter ({x} ⊆ ·), (pBiasedFourierCoeff p (familyInd ℱ) T) ^ 2 := fun x ↦ by
    rw [← (pBiasedDeriv_singleton_familyInd hp hℱ x).2.2, pBiasedDeriv_normSq hp]
  simp_rw [h1, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  simp only [Finset.singleton_subset_iff, Finset.sum_ite_mem, Finset.univ_inter,
    Finset.sum_const, nsmul_eq_mul]

omit [DecidableEq X] in
private lemma pBiasedExpect_fourth_cauchy {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {u v : Finset X → ℝ} (hu : ∀ A, 0 ≤ u A) :
    (pBiasedExpect p (fun A ↦ u A * v A)) ^ 4 ≤
      (pBiasedExpect p u) ^ 2 *
        pBiasedExpect p (fun A ↦ (u A) ^ 2) *
        pBiasedExpect p (fun A ↦ (v A) ^ 4) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  have hCS1 := pBiasedExpect_cauchy_schwarz hp
    (fun A ↦ Real.sqrt (u A)) (fun A ↦ Real.sqrt (u A) * v A)
  have h1 : pBiasedExpect p (fun A ↦ Real.sqrt (u A) * (Real.sqrt (u A) * v A)) =
      pBiasedExpect p (fun A ↦ u A * v A) :=
    pBiasedExpect_congr fun A ↦ by rw [← mul_assoc, Real.mul_self_sqrt (hu A)]
  have h2 : pBiasedExpect p (fun A ↦ (Real.sqrt (u A)) ^ 2) = pBiasedExpect p u :=
    pBiasedExpect_congr fun A ↦ Real.sq_sqrt (hu A)
  have h3 : pBiasedExpect p (fun A ↦ (Real.sqrt (u A) * v A) ^ 2) =
      pBiasedExpect p (fun A ↦ u A * (v A) ^ 2) :=
    pBiasedExpect_congr fun A ↦ by rw [mul_pow, Real.sq_sqrt (hu A)]
  rw [h1, h2, h3] at hCS1
  have hCS2 := pBiasedExpect_cauchy_schwarz hp u (fun A ↦ (v A) ^ 2)
  have h4 : pBiasedExpect p (fun A ↦ ((v A) ^ 2) ^ 2) = pBiasedExpect p (fun A ↦ (v A) ^ 4) :=
    pBiasedExpect_congr fun A ↦ by ring
  rw [h4] at hCS2
  have hSq1 : (pBiasedExpect p (fun A ↦ u A * v A)) ^ 4 ≤
      (pBiasedExpect p u) ^ 2 * (pBiasedExpect p (fun A ↦ u A * (v A) ^ 2)) ^ 2 := by
    have hPow : (pBiasedExpect p (fun A ↦ u A * v A)) ^ 4 =
        ((pBiasedExpect p (fun A ↦ u A * v A)) ^ 2) ^ 2 := by ring
    rw [hPow, ← mul_pow]
    exact pow_le_pow_left₀ (sq_nonneg _) hCS1 2
  calc (pBiasedExpect p (fun A ↦ u A * v A)) ^ 4 ≤
        (pBiasedExpect p u) ^ 2 * (pBiasedExpect p (fun A ↦ u A * (v A) ^ 2)) ^ 2 := hSq1
    _ ≤ (pBiasedExpect p u) ^ 2 *
          (pBiasedExpect p (fun A ↦ (u A) ^ 2) * pBiasedExpect p (fun A ↦ (v A) ^ 4)) :=
        mul_le_mul_of_nonneg_left hCS2 (sq_nonneg _)
    _ = (pBiasedExpect p u) ^ 2 *
          pBiasedExpect p (fun A ↦ (u A) ^ 2) * pBiasedExpect p (fun A ↦ (v A) ^ 4) := by ring

end FriedgutBourgainProof

/-- Proof of the Friedgut–Bourgain sharp-threshold witness theorem via bilinear $(2, 4)$ global
hypercontractivity at $\rho = 1/2$. -/
theorem friedgut_bourgain_sharp_threshold_proof.{u} :
    ∀ {C τ : ℝ}, 0 < C → 0 < τ → τ ≤ 1 / 2 →
      ∃ (k : ℕ) (δ : ℝ), 0 < δ ∧
        ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
          ∀ (ℱ : Set (Finset X)), IsUpperSet ℱ →
            τ ≤ pBiasedMeasure p ℱ → pBiasedMeasure p ℱ ≤ 1 - τ →
            p * pBiasedTotalInf p ℱ ≤ C →
            ∃ B : Finset X, B.Nonempty ∧ B.card ≤ k ∧
              pBiasedMeasure p ℱ + δ ≤ pBiasedCondMeasure p ℱ B := by
  intro C τ hC hτ0 hτ1
  have h1τ : 0 < 1 - τ := by linarith
  have hVarPos : 0 < τ * (1 - τ) := mul_pos hτ0 h1τ
  let c₀ : ℝ := τ * (1 - τ) / C
  have hc₀Pos : 0 < c₀ := div_pos hVarPos hC
  let k : ℕ := Nat.floor (2 * C / (τ * (1 - τ))) + 1
  have hk1 : 1 ≤ k := Nat.succ_le_succ (Nat.zero_le _)
  have hkGt : 2 * C / (τ * (1 - τ)) < (k : ℝ) := by
    simpa [k, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (2 * C / (τ * (1 - τ)))
  let η : ℝ := τ * (1 - τ) / ((2 : ℝ) ^ (k + 1) * C)
  have hηPos : 0 < η := by positivity
  let δ : ℝ := η ^ 4 * c₀ ^ k / (8 : ℝ) ^ k
  have hδPos : 0 < δ := by positivity
  refine ⟨k, δ, hδPos, fun {X} _ {p} hp0 hp1 ℱ hℱ hLow hHigh hInf ↦ ?_⟩
  classical
  by_contra hNo
  push Not at hNo
  have hp : p ∈ Set.Ioo (0 : ℝ) 1 := ⟨hp0, hp1⟩
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have h1p : 0 < 1 - p := sub_pos.mpr hp1
  have hσSqPos : 0 < p * (1 - p) := mul_pos hp0 h1p
  let f : Finset X → ℝ := familyInd ℱ
  have hVar : τ * (1 - τ) ≤
      ∑ T ∈ Finset.univ.filter (· ≠ ∅), (pBiasedFourierCoeff p f T) ^ 2 := by
    have hParseval := pBiasedParseval_sq hp f
    have hSq : pBiasedExpect p (fun A ↦ (f A) ^ 2) = pBiasedMeasure p ℱ := by
      rw [← pBiasedExpect_indicator]
      exact pBiasedExpect_congr fun A ↦ by by_cases hA : A ∈ ℱ <;> simp [f, familyInd, hA]
    have hE0 : pBiasedFourierCoeff p f ∅ = pBiasedMeasure p ℱ := by
      rw [pBiasedFourierCoeff_empty, ← pBiasedExpect_indicator]; rfl
    have hSplit : (∑ T : Finset X, (pBiasedFourierCoeff p f T) ^ 2) =
        (pBiasedFourierCoeff p f ∅) ^ 2 +
          ∑ T ∈ Finset.univ.filter (· ≠ ∅), (pBiasedFourierCoeff p f T) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· = ∅))]
      congr 1
      · rw [show Finset.univ.filter (· = (∅ : Finset X)) = {∅} by ext T; simp]
        simp
    rw [hSq, hSplit, hE0] at hParseval
    nlinarith
  have hTot : ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 =
      p * (1 - p) * pBiasedTotalInf p ℱ :=
    sum_card_mul_sq_fourierCoeff_familyInd hp hℱ
  have hTotLe : ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 ≤ (1 - p) * C := by
    rw [hTot, show p * (1 - p) * pBiasedTotalInf p ℱ = (1 - p) * (p * pBiasedTotalInf p ℱ) by ring]
    exact mul_le_mul_of_nonneg_left hInf h1p.le
  have hc₀Le : c₀ ≤ 1 - p := by
    have hPoinc : ∑ T ∈ Finset.univ.filter (· ≠ ∅), (pBiasedFourierCoeff p f T) ^ 2 ≤
        ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 := by
      calc ∑ T ∈ Finset.univ.filter (· ≠ ∅), (pBiasedFourierCoeff p f T) ^ 2 ≤
            ∑ T ∈ Finset.univ.filter (· ≠ ∅), (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 :=
            Finset.sum_le_sum fun T hT ↦ by
              have hNe : T ≠ ∅ := (Finset.mem_filter.mp hT).2
              have h1 : (1 : ℝ) ≤ (T.card : ℝ) :=
                Nat.one_le_cast.mpr (Finset.ne_empty_iff_nonempty.mp hNe).card_pos
              nlinarith [sq_nonneg (pBiasedFourierCoeff p f T)]
        _ ≤ ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 :=
            Finset.sum_le_univ_sum_of_nonneg fun T ↦ by positivity
    exact (div_le_iff₀ hC).mpr (by linarith)
  have hTail : ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ k < T.card),
      (pBiasedFourierCoeff p f T) ^ 2 ≤ τ * (1 - τ) / 2 := by
    have hKmul : ((k : ℝ) + 1) *
        ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ k < T.card),
          (pBiasedFourierCoeff p f T) ^ 2 ≤ C := by
      rw [Finset.mul_sum]
      calc ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ k < T.card),
            ((k : ℝ) + 1) * (pBiasedFourierCoeff p f T) ^ 2 ≤
          ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ k < T.card),
            (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 :=
          Finset.sum_le_sum fun T hT ↦ by
            have hGt : k + 1 ≤ T.card := (Finset.mem_filter.mp hT).2
            have hCast : (k : ℝ) + 1 ≤ (T.card : ℝ) := by exact_mod_cast hGt
            exact mul_le_mul_of_nonneg_right hCast (sq_nonneg _)
        _ ≤ ∑ T : Finset X, (T.card : ℝ) * (pBiasedFourierCoeff p f T) ^ 2 :=
          Finset.sum_le_univ_sum_of_nonneg fun T ↦ by positivity
        _ ≤ (1 - p) * C := hTotLe
        _ ≤ C := by nlinarith
    have hk2 : 2 * C < (k : ℝ) * (τ * (1 - τ)) := (div_lt_iff₀ hVarPos).mp hkGt
    nlinarith [Finset.sum_nonneg (s := Finset.univ.filter (fun T : Finset X ↦ k < T.card))
      fun T _ ↦ sq_nonneg (pBiasedFourierCoeff p f T)]
  have hLowEnergy : τ * (1 - τ) / 2 ≤
      ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
        (pBiasedFourierCoeff p f T) ^ 2 := by
    have hSplit : ∑ T ∈ Finset.univ.filter (· ≠ ∅), (pBiasedFourierCoeff p f T) ^ 2 =
        ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
          (pBiasedFourierCoeff p f T) ^ 2 +
        ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ k < T.card),
          (pBiasedFourierCoeff p f T) ^ 2 := by
      rw [← Finset.sum_filter_add_sum_filter_not
          (s := Finset.univ.filter (· ≠ ∅)) (p := (·.card ≤ k)),
        Finset.filter_filter, Finset.filter_filter]
      congr 1
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.one_le_card, Finset.ne_empty_iff_nonempty]
      · refine Finset.sum_congr ?_ fun _ _ ↦ rfl
        ext T; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_le]
        constructor
        · exact fun h ↦ h.2
        · intro h; refine ⟨fun hE ↦ ?_, h⟩; rw [hE, Finset.card_empty] at h; omega
    linarith
  have hCoordBound : ∀ x : X,
      ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
        (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2 ≤
      η * (p * (1 - p) * pBiasedCoordInf p x ℱ) := by
    intro x
    let g : Finset X → ℝ := fun A ↦
      ∑ U : Finset X,
        (if x ∉ U ∧ U.card + 1 ≤ k then pBiasedFourierCoeff p f (insert x U) else 0) *
          pBiasedBasis p U A
    have hgC : ∀ U : Finset X, pBiasedFourierCoeff p g U =
        if x ∉ U ∧ U.card + 1 ≤ k then pBiasedFourierCoeff p f (insert x U) else 0 :=
      fun U ↦ pBiasedFourierCoeff_of_sum hp _ U
    have hgSupp : ∀ U : Finset X, ¬ U ⊆ Finset.univ.erase x → pBiasedFourierCoeff p g U = 0 := by
      intro U hU
      have hxU : x ∈ U := by
        by_contra hNot
        exact hU fun y hy ↦ Finset.mem_erase.mpr ⟨fun hEq ↦ hNot (hEq ▸ hy), Finset.mem_univ y⟩
      simp [hgC U, hxU]
    have hInnerEq :
        pBiasedExpect p (fun A ↦ pBiasedDeriv p {x} f A * pBiasedNoise p (1 / 2) g A) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
          (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2 := by
      rw [pBiasedParseval hp]
      simp only [pBiasedFourierCoeff_pBiasedDeriv hp {x} f,
        pBiasedFourierCoeff_pBiasedNoise hp (1 / 2) g, hgC]
      rw [show (∑ U : Finset X,
            (if Disjoint U {x} then pBiasedFourierCoeff p f (U ∪ {x}) else 0) *
              ((1 / 2 : ℝ) ^ U.card *
                if x ∉ U ∧ U.card + 1 ≤ k then pBiasedFourierCoeff p f (insert x U) else 0)) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset X ↦ x ∉ U ∧ U.card + 1 ≤ k),
            (1 / 2 : ℝ) ^ U.card * (pBiasedFourierCoeff p f (insert x U)) ^ 2 by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ ↦ ?_
        by_cases h1 : x ∉ U
        · have hDisj : Disjoint U {x} := Finset.disjoint_singleton_right.mpr h1
          have hIns : U ∪ {x} = insert x U := by ext y; simp
          by_cases h2 : U.card + 1 ≤ k
          · simp only [hDisj, h1, h2, not_false_eq_true, and_self, ↓reduceIte, hIns]; ring
          · simp [hDisj, h1, h2]
        · simp [h1]]
      symm
      refine Finset.sum_nbij (fun T ↦ T.erase x) ?_ ?_ ?_ ?_
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        refine ⟨Finset.notMem_erase x T, ?_⟩
        rw [Finset.card_erase_add_one hT.1]; exact hT.2
      · intro T₁ hT₁ T₂ hT₂ hEq
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
        dsimp only at hEq
        rw [← Finset.insert_erase hT₁.1, ← Finset.insert_erase hT₂.1, hEq]
      · intro U hU
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hU
        refine ⟨insert x U, ?_, Finset.erase_insert hU.1⟩
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_insert_self, true_and, Finset.card_insert_of_notMem hU.1, hU.2]
      · intro T hT
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT
        rw [Finset.insert_erase hT.1, Finset.card_erase_of_mem hT.1]
    have hDerivLe : ∀ S : Finset X, x ∉ S →
        pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
          pBiasedExpect p (fun A ↦ (pBiasedDeriv p (insert x S) f A) ^ 2) := by
      intro S hxS
      rw [pBiasedDeriv_normSq hp, pBiasedDeriv_normSq hp]
      simp only [hgC]
      rw [show (∑ U ∈ Finset.univ.filter (S ⊆ ·),
            (if x ∉ U ∧ U.card + 1 ≤ k then pBiasedFourierCoeff p f (insert x U) else 0) ^ 2) =
          ∑ U ∈ Finset.univ.filter (fun U : Finset X ↦ S ⊆ U ∧ x ∉ U ∧ U.card + 1 ≤ k),
            (pBiasedFourierCoeff p f (insert x U)) ^ 2 by
        rw [Finset.sum_filter, Finset.sum_filter]
        refine Finset.sum_congr rfl fun U _ ↦ by
          by_cases h1 : S ⊆ U <;> by_cases h2 : x ∉ U ∧ U.card + 1 ≤ k <;> simp [h1, h2]]
      have hInj :
          (∑ U ∈ Finset.univ.filter (fun U : Finset X ↦ S ⊆ U ∧ x ∉ U ∧ U.card + 1 ≤ k),
            (pBiasedFourierCoeff p f (insert x U)) ^ 2) =
          ∑ T ∈ (Finset.univ.filter (fun U : Finset X ↦ S ⊆ U ∧ x ∉ U ∧ U.card + 1 ≤ k)).image
            (insert x), (pBiasedFourierCoeff p f T) ^ 2 := by
        symm
        refine Finset.sum_image fun U₁ hU₁ U₂ hU₂ hEq ↦ ?_
        have h1 : x ∉ U₁ := (Finset.mem_filter.mp hU₁).2.2.1
        have h2 : x ∉ U₂ := (Finset.mem_filter.mp hU₂).2.2.1
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase x) hEq
      rw [hInj]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
      intro T hT
      rw [Finset.mem_image] at hT
      obtain ⟨U, hU, rfl⟩ := hT
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, Finset.insert_subset_insert x (Finset.mem_filter.mp hU).2.1⟩
    have hFourth :
        pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g A) ^ 4) ≤
          η ^ 4 * (p * (1 - p)) ^ 2 * pBiasedCoordInf p x ℱ := by
      have hHyp := bilinear_global_hypercontractivity_half hp (Finset.univ.erase x) g g
        hgSupp hgSupp
      have hPow4 : pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g A) ^ 4) =
          pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g A) ^ 2 *
            (pBiasedNoise p (1 / 2) g A) ^ 2) :=
        pBiasedExpect_congr fun A ↦ by ring
      rw [hPow4]
      have hTerm : ∀ S ∈ (Finset.univ.erase x).powerset,
          ((p * (1 - p)) ^ S.card)⁻¹ *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
          (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) *
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) := by
        intro S hS
        have hxS : x ∉ S := fun h ↦ (Finset.mem_erase.mp (Finset.mem_powerset.mp hS h)).1 rfl
        by_cases hSk : S.card < k
        · let B : Finset X := insert x S
          have hBne : B.Nonempty := Finset.insert_nonempty x S
          have hBcard : B.card = S.card + 1 := Finset.card_insert_of_notMem hxS
          have hBle : B.card ≤ k := by omega
          have hBoost : pBiasedCondMeasure p ℱ B - pBiasedMeasure p ℱ ≤ δ := by
            linarith [hNo B hBne hBle]
          have h1pPow : c₀ ^ k ≤ (1 - p) ^ B.card :=
            (pow_le_pow_left₀ hc₀Pos.le hc₀Le k).trans
              (pow_le_pow_of_le_one h1p.le (by linarith) hBle)
          have hDiffLe : pBiasedExpect p (fun A ↦ f (A ∪ B) - f (A \ B)) ≤ δ / c₀ ^ k := by
            have hE := pBiasedExpect_union_sub_sdiff_le hpIcc hℱ B
            have hNonneg : 0 ≤ pBiasedExpect p (fun A ↦ f (A ∪ B) - f (A \ B)) :=
              pBiasedExpect_nonneg hpIcc fun A ↦ by
                by_cases h1 : A \ B ∈ ℱ
                · have h2 : A ∪ B ∈ ℱ :=
                    hℱ (Finset.sdiff_subset.trans Finset.subset_union_left) h1
                  simp [f, familyInd, h1, h2]
                · by_cases h2 : A ∪ B ∈ ℱ <;> simp [f, familyInd, h1, h2]
            have hMul : c₀ ^ k * pBiasedExpect p (fun A ↦ f (A ∪ B) - f (A \ B)) ≤ δ :=
              (mul_le_mul_of_nonneg_right h1pPow hNonneg).trans (hE.trans hBoost)
            exact (le_div_iff₀ (pow_pos hc₀Pos k)).mpr (by linarith)
          have hDBf : pBiasedExpect p (fun A ↦ (pBiasedDeriv p B f A) ^ 2) ≤
              (4 * (p * (1 - p))) ^ B.card * (δ / c₀ ^ k) := by
            calc pBiasedExpect p (fun A ↦ (pBiasedDeriv p B f A) ^ 2) ≤
                  pBiasedExpect p (fun A ↦
                    (4 * (p * (1 - p))) ^ B.card * (f (A ∪ B) - f (A \ B))) :=
                  pBiasedExpect_mono hpIcc fun A ↦ pBiasedDeriv_familyInd_sq_le hp hℱ hBne A
              _ = (4 * (p * (1 - p))) ^ B.card *
                    pBiasedExpect p (fun A ↦ f (A ∪ B) - f (A \ B)) :=
                  pBiasedExpect_mul_left _ _ _
              _ ≤ (4 * (p * (1 - p))) ^ B.card * (δ / c₀ ^ k) :=
                  mul_le_mul_of_nonneg_left hDiffLe (pow_nonneg (by positivity) _)
          have hCancel : ((p * (1 - p)) ^ S.card)⁻¹ * (4 * (p * (1 - p))) ^ B.card ≤
              (4 : ℝ) ^ k * (p * (1 - p)) := by
            rw [hBcard, mul_pow (4 : ℝ), pow_succ (p * (1 - p)),
              show ((p * (1 - p)) ^ S.card)⁻¹ *
                  ((4 : ℝ) ^ (S.card + 1) * ((p * (1 - p)) ^ S.card * (p * (1 - p)))) =
                (4 : ℝ) ^ (S.card + 1) * (p * (1 - p)) *
                  (((p * (1 - p)) ^ S.card)⁻¹ * (p * (1 - p)) ^ S.card) by ring,
              inv_mul_cancel₀ (pow_ne_zero _ hσSqPos.ne'), mul_one]
            exact mul_le_mul_of_nonneg_right
              (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 4) (by omega)) hσSqPos.le
          have hFirst : ((p * (1 - p)) ^ S.card)⁻¹ *
              pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
              (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) :=
            calc ((p * (1 - p)) ^ S.card)⁻¹ *
                  pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
                ((p * (1 - p)) ^ S.card)⁻¹ *
                  pBiasedExpect p (fun A ↦ (pBiasedDeriv p B f A) ^ 2) :=
                mul_le_mul_of_nonneg_left (hDerivLe S hxS)
                  (inv_nonneg.mpr (pow_nonneg hσSqPos.le _))
              _ ≤ ((p * (1 - p)) ^ S.card)⁻¹ * ((4 * (p * (1 - p))) ^ B.card * (δ / c₀ ^ k)) :=
                mul_le_mul_of_nonneg_left hDBf (inv_nonneg.mpr (pow_nonneg hσSqPos.le _))
              _ = (((p * (1 - p)) ^ S.card)⁻¹ * (4 * (p * (1 - p))) ^ B.card) * (δ / c₀ ^ k) := by
                ring
              _ ≤ (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) :=
                mul_le_mul_of_nonneg_right hCancel (div_nonneg hδPos.le (pow_nonneg hc₀Pos.le _))
          exact mul_le_mul_of_nonneg_right hFirst
            (pBiasedExpect_nonneg hpIcc fun _ ↦ sq_nonneg _)
        · have hZero : pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) = 0 := by
            rw [pBiasedDeriv_normSq hp]
            refine Finset.sum_eq_zero fun U hU ↦ ?_
            have hSU : S ⊆ U := (Finset.mem_filter.mp hU).2
            have hCard : S.card ≤ U.card := Finset.card_le_card hSU
            have hNot : ¬ U.card + 1 ≤ k := by omega
            simp [hgC U, hNot]
          simp [hZero]
      have hSumDeriv :
          ∑ S ∈ (Finset.univ.erase x).powerset,
            pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
          (2 : ℝ) ^ k * (p * (1 - p) * pBiasedCoordInf p x ℱ) := by
        calc ∑ S ∈ (Finset.univ.erase x).powerset,
              pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) ≤
            ∑ S : Finset X, pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) :=
            Finset.sum_le_univ_sum_of_nonneg fun S ↦ pBiasedExpect_nonneg hpIcc fun _ ↦ sq_nonneg _
          _ = ∑ S : Finset X, ∑ U ∈ Finset.univ.filter (S ⊆ ·),
                (pBiasedFourierCoeff p g U) ^ 2 :=
            Finset.sum_congr rfl fun S _ ↦ pBiasedDeriv_normSq hp S g
          _ = ∑ U : Finset X, (2 : ℝ) ^ U.card * (pBiasedFourierCoeff p g U) ^ 2 := by
            simp_rw [Finset.sum_filter]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun U _ ↦ ?_
            rw [show (∑ S : Finset X, if S ⊆ U then (pBiasedFourierCoeff p g U) ^ 2 else 0) =
                ∑ _S ∈ U.powerset, (pBiasedFourierCoeff p g U) ^ 2 by
              rw [← Finset.sum_filter]
              congr 1; ext S; simp [Finset.mem_powerset]]
            simp [Finset.card_powerset]
          _ ≤ ∑ U : Finset X, (2 : ℝ) ^ k * (pBiasedFourierCoeff p g U) ^ 2 :=
            Finset.sum_le_sum fun U _ ↦ by
              by_cases hU : x ∉ U ∧ U.card + 1 ≤ k
              · exact mul_le_mul_of_nonneg_right
                  (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega)) (sq_nonneg _)
              · rw [hgC U]; simp only [hU, ↓reduceIte, zero_pow two_ne_zero, mul_zero, le_rfl]
          _ = (2 : ℝ) ^ k * pBiasedExpect p (fun A ↦ (pBiasedDeriv p ∅ g A) ^ 2) := by
            rw [← Finset.mul_sum, pBiasedDeriv_normSq hp]
            congr 1; refine Finset.sum_congr ?_ fun _ _ ↦ rfl; ext U; simp
          _ ≤ (2 : ℝ) ^ k * pBiasedExpect p (fun A ↦ (pBiasedDeriv p {x} f A) ^ 2) :=
            mul_le_mul_of_nonneg_left (hDerivLe ∅ (Finset.notMem_empty x)) (by positivity)
          _ = (2 : ℝ) ^ k * (p * (1 - p) * pBiasedCoordInf p x ℱ) := by
            rw [(pBiasedDeriv_singleton_familyInd hp hℱ x).2.2]
      calc pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g A) ^ 2 *
              (pBiasedNoise p (1 / 2) g A) ^ 2) ≤
            ∑ S ∈ (Finset.univ.erase x).powerset, ((p * (1 - p)) ^ S.card)⁻¹ *
              pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) *
              pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) := hHyp
        _ ≤ ∑ S ∈ (Finset.univ.erase x).powerset,
              (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) *
                pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) :=
            Finset.sum_le_sum hTerm
        _ = (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) *
              ∑ S ∈ (Finset.univ.erase x).powerset,
                pBiasedExpect p (fun A ↦ (pBiasedDeriv p S g A) ^ 2) := by
            rw [← Finset.mul_sum]
        _ ≤ (4 : ℝ) ^ k * (p * (1 - p)) * (δ / c₀ ^ k) *
              ((2 : ℝ) ^ k * (p * (1 - p) * pBiasedCoordInf p x ℱ)) :=
            mul_le_mul_of_nonneg_left hSumDeriv (by positivity)
        _ = η ^ 4 * (p * (1 - p)) ^ 2 * pBiasedCoordInf p x ℱ := by
            have h8 : (4 : ℝ) ^ k * (2 : ℝ) ^ k = (8 : ℝ) ^ k := by rw [← mul_pow]; norm_num
            have h8ne : (8 : ℝ) ^ k ≠ 0 := by positivity
            have hcne : c₀ ^ k ≠ 0 := (pow_pos hc₀Pos k).ne'
            dsimp only [δ]
            calc (4 : ℝ) ^ k * (p * (1 - p)) * (η ^ 4 * c₀ ^ k / (8 : ℝ) ^ k / c₀ ^ k) *
                  ((2 : ℝ) ^ k * (p * (1 - p) * pBiasedCoordInf p x ℱ)) =
                ((4 : ℝ) ^ k * (2 : ℝ) ^ k) * (η ^ 4 * c₀ ^ k / (8 : ℝ) ^ k / c₀ ^ k) *
                  (p * (1 - p)) ^ 2 * pBiasedCoordInf p x ℱ := by ring
              _ = η ^ 4 * (p * (1 - p)) ^ 2 * pBiasedCoordInf p x ℱ := by
                rw [h8]; field_simp [h8ne, hcne]
    have hD := pBiasedDeriv_singleton_familyInd hp hℱ x
    have hPow4Le :
        (pBiasedExpect p (fun A ↦ pBiasedDeriv p {x} f A * pBiasedNoise p (1 / 2) g A)) ^ 4 ≤
          (η * (p * (1 - p) * pBiasedCoordInf p x ℱ)) ^ 4 := by
      have hCS := pBiasedExpect_fourth_cauchy hp (v := pBiasedNoise p (1 / 2) g) hD.1
      rw [hD.2.1, hD.2.2] at hCS
      have hInfNonneg : 0 ≤ pBiasedCoordInf p x ℱ := pBiasedCoordInf_nonneg hpIcc x ℱ
      have hσSq : (Real.sqrt (p * (1 - p))) ^ 2 = p * (1 - p) := Real.sq_sqrt hσSqPos.le
      calc (pBiasedExpect p (fun A ↦ pBiasedDeriv p {x} f A * pBiasedNoise p (1 / 2) g A)) ^ 4 ≤
            (Real.sqrt (p * (1 - p)) * pBiasedCoordInf p x ℱ) ^ 2 *
              (p * (1 - p) * pBiasedCoordInf p x ℱ) *
              pBiasedExpect p (fun A ↦ (pBiasedNoise p (1 / 2) g A) ^ 4) := hCS
        _ ≤ (Real.sqrt (p * (1 - p)) * pBiasedCoordInf p x ℱ) ^ 2 *
              (p * (1 - p) * pBiasedCoordInf p x ℱ) *
              (η ^ 4 * (p * (1 - p)) ^ 2 * pBiasedCoordInf p x ℱ) :=
            mul_le_mul_of_nonneg_left hFourth (by positivity)
        _ = (η * (p * (1 - p) * pBiasedCoordInf p x ℱ)) ^ 4 := by
            rw [mul_pow, hσSq]; ring
    rw [← hInnerEq]
    have hLHSNonneg : 0 ≤ pBiasedExpect p
        (fun A ↦ pBiasedDeriv p {x} f A * pBiasedNoise p (1 / 2) g A) := by
      rw [hInnerEq]
      exact Finset.sum_nonneg fun T _ ↦ by positivity
    have hRHSNonneg : 0 ≤ η * (p * (1 - p) * pBiasedCoordInf p x ℱ) :=
      mul_nonneg hηPos.le (mul_nonneg hσSqPos.le (pBiasedCoordInf_nonneg hpIcc x ℱ))
    exact (pow_le_pow_iff_left₀ hLHSNonneg hRHSNonneg (by norm_num : 4 ≠ 0)).mp hPow4Le
  have hSumUpper :
      (∑ x : X, ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
        (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2) ≤
      η * C := by
    calc (∑ x : X, ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
            (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2) ≤
          ∑ x : X, η * (p * (1 - p) * pBiasedCoordInf p x ℱ) :=
          Finset.sum_le_sum fun x _ ↦ hCoordBound x
      _ = η * (p * (1 - p) * pBiasedTotalInf p ℱ) := by
          rw [pBiasedTotalInf_def, Finset.mul_sum, Finset.mul_sum]
      _ ≤ η * ((1 - p) * C) := by
          rw [← hTot]; exact mul_le_mul_of_nonneg_left hTotLe hηPos.le
      _ ≤ η * C := by nlinarith [mul_pos hηPos hC]
  have hSumLower : τ * (1 - τ) / (2 : ℝ) ^ k ≤
      ∑ x : X, ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
        (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2 := by
    have hSwap :
        (∑ x : X, ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ x ∈ T ∧ T.card ≤ k),
          (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2) =
        ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
          (T.card : ℝ) * (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2 := by
      simp_rw [Finset.sum_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun T _ ↦ ?_
      by_cases hTk : T.card ≤ k
      · by_cases hT1 : 1 ≤ T.card
        · simp only [hT1, hTk, and_self, ↓reduceIte, and_true, Finset.sum_ite_mem,
            Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_assoc]
        · have hT0 : T = ∅ := Finset.card_eq_zero.mp (by omega)
          subst hT0; simp
      · simp [hTk]
    rw [hSwap]
    calc τ * (1 - τ) / (2 : ℝ) ^ k = (1 / 2 : ℝ) ^ (k - 1) * (τ * (1 - τ) / 2) := by
          rw [one_div, inv_pow, show (2 : ℝ) ^ k = (2 : ℝ) ^ (k - 1) * 2 by
            rw [← pow_succ, Nat.sub_add_cancel hk1]]
          ring
      _ ≤ (1 / 2 : ℝ) ^ (k - 1) *
            ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
              (pBiasedFourierCoeff p f T) ^ 2 :=
          mul_le_mul_of_nonneg_left hLowEnergy (by positivity)
      _ = ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
            (1 / 2 : ℝ) ^ (k - 1) * (pBiasedFourierCoeff p f T) ^ 2 := Finset.mul_sum _ _ _
      _ ≤ ∑ T ∈ Finset.univ.filter (fun T : Finset X ↦ 1 ≤ T.card ∧ T.card ≤ k),
            (T.card : ℝ) * (1 / 2 : ℝ) ^ (T.card - 1) * (pBiasedFourierCoeff p f T) ^ 2 :=
          Finset.sum_le_sum fun T hT ↦ by
            have h1 : 1 ≤ T.card := (Finset.mem_filter.mp hT).2.1
            have h2 : T.card ≤ k := (Finset.mem_filter.mp hT).2.2
            have hC1 : (1 : ℝ) ≤ (T.card : ℝ) := Nat.one_le_cast.mpr h1
            have hPow : (1 / 2 : ℝ) ^ (k - 1) ≤ (1 / 2 : ℝ) ^ (T.card - 1) :=
              pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
            have hMul : (1 / 2 : ℝ) ^ (k - 1) ≤ (T.card : ℝ) * (1 / 2 : ℝ) ^ (T.card - 1) := by
              nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2) (T.card - 1)]
            exact mul_le_mul_of_nonneg_right hMul (sq_nonneg _)
  have hηC : η * C = τ * (1 - τ) / (2 : ℝ) ^ (k + 1) := by
    dsimp only [η]
    field_simp [hC.ne']
  have hContra : τ * (1 - τ) / (2 : ℝ) ^ k ≤ τ * (1 - τ) / (2 : ℝ) ^ (k + 1) := by
    linarith [hSumLower, hSumUpper, hηC]
  have hPow2 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by rw [pow_succ']
  have h2kPos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
  rw [hPow2] at hContra
  have hMul := (div_le_div_iff₀ h2kPos (by positivity : (0 : ℝ) < 2 * (2 : ℝ) ^ k)).mp hContra
  nlinarith

end BooleanFunction.GlobalHypercontractivity
