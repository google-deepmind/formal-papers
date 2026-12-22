module

public import PaperLib.Analysis.FiniteFieldRestriction.Basic
public import Mathlib.Basic.ENNReal.Inv

import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Tactic.Positivity

/-!
# Finite-Field Kakeya Maximal Operator and Elementary Bounds

Foundational definitions and unconditional estimates under standard Lean axioms for the Kakeya
maximal operator over a finite ring or finite field $F$ in dimension $d = m + 1 \ge 1$:
non-horizontal affine lines $\ell(z_0, v) \subset F^m \times F$, the Kakeya maximal function
$h^* : F^m \to \mathbb{R}$, extended-exponent norms $\| \cdot \|_{L^r(F^m, dv)}$ and
$\| \cdot \|_{L^p(F^m \times F, dm)}$, the Kakeya best constants $K_{F, d}(p \to r)$,
ring-equivalence invariance, the elementary endpoints $K_{F, d}(1 \to \infty) = 1$ and
$K_{F, 1}(1 \to r) = 1$, the planar $d = 2$ Córdoba $L^2$ bound $K_{F, 2}(2 \to 2) \le \sqrt{2}$,
sharpness lower bounds, prime-field unboundedness obstructions, and non-degeneracy witnesses over
$\mathbb{F}_3$.

## Main declarations

* `FiniteFieldRestriction.kakeyaLine`: non-horizontal affine line $\ell(z_0, v)$ in
  $F^m \times F$.
* `FiniteFieldRestriction.kakeyaMaximal`: Kakeya maximal function $h^*(v)$ on $F^m$.
* `FiniteFieldRestriction.kakeyaDirLpNorm`, `FiniteFieldRestriction.kakeyaDomLpNorm`:
  extended-exponent $L^r(F^m, dv)$ and $L^p(F^m \times F, dm)$ norms.
* `FiniteFieldRestriction.kakeyaBestConst`, `FiniteFieldRestriction.kakeyaBestConst_nonneg`,
  `FiniteFieldRestriction.kakeyaDirLpNorm_kakeyaMaximal_le`,
  `FiniteFieldRestriction.kakeyaBestConst_le_iff`,
  `FiniteFieldRestriction.kakeyaBestConst_congr_ringEquiv`: Kakeya best constants and
  ring-equivalence invariance.
* `FiniteFieldRestriction.kakeyaBestConst_one_top`,
  `FiniteFieldRestriction.kakeyaBestConst_dim_one_one`,
  `FiniteFieldRestriction.kakeyaBestConst_dim_one_le`,
  `FiniteFieldRestriction.kakeyaBestConst_planar_two_le`: elementary endpoints and the planar
  $L^2$ bound $K_{F, 2}(2 \to 2) \le \sqrt{2}$.
* `FiniteFieldRestriction.kakeyaBestConst_ge_const_one`,
  `FiniteFieldRestriction.kakeyaBestConst_ge_single_line`,
  `FiniteFieldRestriction.not_bddAbove_kakeyaBestConst_of_gt_dim`,
  `FiniteFieldRestriction.not_bddAbove_kakeyaBestConst_of_gt_line_exp`: sharpness lower bounds
  and prime-field unboundedness obstructions.

## References

* Doowon Koh, *Restriction estimates for the flat disks over finite fields*, arXiv:2208.07784
  (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped BigOperators ENNReal NNReal

namespace FiniteFieldRestriction

private lemma rpow_inv_cancel {x r : ℝ} (hx : 0 ≤ x) (hr : r ≠ 0) :
    (x ^ (1 / r)) ^ r = x := by
  rw [← Real.rpow_mul hx, one_div_mul_cancel hr, Real.rpow_one]

private lemma exists_prime_pow_gt {α : ℝ} (hα : 0 < α) (C : ℝ) :
    ∃ q : ℕ, Nat.Prime q ∧ C < (q : ℝ) ^ α := by
  let M : ℝ := max C 1 + 1
  have hCM : C < M := by dsimp [M]; linarith [le_max_left C 1]
  have hM0 : 0 ≤ M := by dsimp [M]; linarith [le_max_right C 1]
  obtain ⟨q, hq_ge, hq_prime⟩ := Nat.exists_infinite_primes (Nat.ceil (M ^ (1 / α)) + 2)
  refine ⟨q, hq_prime, hCM.trans_le ?_⟩
  have hceil : M ^ (1 / α) ≤ (q : ℝ) := by
    calc
      M ^ (1 / α) ≤ (Nat.ceil (M ^ (1 / α)) : ℝ) := Nat.le_ceil _
      _ ≤ ((Nat.ceil (M ^ (1 / α)) + 2 : ℕ) : ℝ) := by exact_mod_cast Nat.le_add_right _ 2
      _ ≤ (q : ℝ) := by exact_mod_cast hq_ge
  have hpow := Real.rpow_le_rpow (Real.rpow_nonneg hM0 _) hceil hα.le
  rwa [← Real.rpow_mul hM0, one_div_mul_cancel hα.ne', Real.rpow_one] at hpow

/-! ### 1. Kakeya Lines and Maximal Function -/

section KakeyaMaximalDef

variable {F : Type*} [Ring F] [Fintype F] {m : ℕ}

/-- Non-horizontal affine line $\ell(z_0, v) = \{(z_0 + t v, t) : t \in F\} \subset F^m \times F$
with basepoint $z_0 \in F^m$ and direction $v \in F^m$. -/
def kakeyaLine [DecidableEq F] (z₀ v : Fin m → F) : Finset ((Fin m → F) × F) :=
  Finset.univ.image (fun t : F ↦ (z₀ + t • v, t))

theorem kakeyaLine_def [DecidableEq F] (z₀ v : Fin m → F) :
    kakeyaLine z₀ v = Finset.univ.image (fun t : F ↦ (z₀ + t • v, t)) := rfl

@[simp, grind =] theorem mem_kakeyaLine_iff [DecidableEq F] {z₀ v : Fin m → F}
    {η : (Fin m → F) × F} :
    η ∈ kakeyaLine z₀ v ↔ η.1 = z₀ + η.2 • v := by
  simp only [kakeyaLine, Finset.mem_image, Finset.mem_univ, true_and]
  exact ⟨fun ⟨t, ht⟩ ↦ by subst ht; rfl, fun h ↦ ⟨η.2, Prod.ext h.symm rfl⟩⟩

@[simp] theorem card_kakeyaLine [DecidableEq F] (z₀ v : Fin m → F) :
    (kakeyaLine z₀ v).card = Fintype.card F := by
  rw [kakeyaLine, Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
    Finset.card_univ]

/-- Evaluation of a sum over the affine line $\ell(z_0, v)$ in terms of the parameter $t \in F$. -/
theorem sum_kakeyaLine [DecidableEq F] {M : Type*} [AddCommMonoid M] (z₀ v : Fin m → F)
    (g : (Fin m → F) × F → M) :
    ∑ η ∈ kakeyaLine z₀ v, g η = ∑ t : F, g (z₀ + t • v, t) := by
  rw [kakeyaLine, Finset.sum_image (fun _ _ _ _ h ↦ (Prod.mk.inj h).2)]

/-- The finite-field Kakeya maximal function
$h^*(v) = \max_{z_0 \in F^m} \sum_{t \in F} |h(z_0 + t v, t)|$. -/
noncomputable def kakeyaMaximal (h : (Fin m → F) × F → ℂ) (v : Fin m → F) : ℝ :=
  ((Finset.univ : Finset (Fin m → F)).image (fun z₀ ↦ ∑ t : F, ‖h (z₀ + t • v, t)‖)).max'
    (by simp)

theorem kakeyaMaximal_def (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal h v =
      ((Finset.univ : Finset (Fin m → F)).image
        (fun z₀ ↦ ∑ t : F, ‖h (z₀ + t • v, t)‖)).max' (by simp) := rfl

/-- Every line sum is bounded above by the Kakeya maximal function. -/
theorem sum_norm_le_kakeyaMaximal (h : (Fin m → F) × F → ℂ) (z₀ v : Fin m → F) :
    ∑ t : F, ‖h (z₀ + t • v, t)‖ ≤ kakeyaMaximal h v := by
  rw [kakeyaMaximal]
  exact Finset.le_max' _ _
    (Finset.mem_image_of_mem (fun z₀ : Fin m → F ↦ ∑ t : F, ‖h (z₀ + t • v, t)‖)
      (Finset.mem_univ z₀))

/-- Nonnegativity of the Kakeya maximal function. -/
theorem kakeyaMaximal_nonneg (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    0 ≤ kakeyaMaximal h v :=
  (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _).trans (sum_norm_le_kakeyaMaximal h 0 v)

/-- Existence of a maximizing basepoint $z_0 \in F^m$ attaining $h^*(v)$. -/
theorem exists_sum_norm_eq_kakeyaMaximal (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    ∃ z₀ : Fin m → F, ∑ t : F, ‖h (z₀ + t • v, t)‖ = kakeyaMaximal h v := by
  have hmem : kakeyaMaximal h v ∈ (Finset.univ : Finset (Fin m → F)).image
      (fun z₀ ↦ ∑ t : F, ‖h (z₀ + t • v, t)‖) := by
    rw [kakeyaMaximal]; exact Finset.max'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨z₀, _, hz₀⟩
  exact ⟨z₀, hz₀⟩

/-- Supremum formulation of `kakeyaMaximal` directly over `kakeyaLine z₀ v`. -/
theorem kakeyaMaximal_eq_sup_kakeyaLine [DecidableEq F] (h : (Fin m → F) × F → ℂ)
    (v : Fin m → F) :
    kakeyaMaximal h v =
      (Finset.univ : Finset (Fin m → F)).sup' Finset.univ_nonempty
        (fun z₀ ↦ ∑ η ∈ kakeyaLine z₀ v, ‖h η‖) := by
  refine le_antisymm ?_ ?_
  · obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h v
    rw [← hz₀, ← sum_kakeyaLine z₀ v (fun η ↦ ‖h η‖)]
    exact Finset.le_sup' (fun z₀ ↦ ∑ η ∈ kakeyaLine z₀ v, ‖h η‖) (Finset.mem_univ z₀)
  · refine Finset.sup'_le Finset.univ_nonempty _ fun z₀ _ ↦ ?_
    rw [sum_kakeyaLine]
    exact sum_norm_le_kakeyaMaximal h z₀ v

@[simp] theorem kakeyaMaximal_zero (v : Fin m → F) :
    kakeyaMaximal (0 : (Fin m → F) × F → ℂ) v = 0 := by
  obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal (0 : (Fin m → F) × F → ℂ) v
  simpa using hz₀.symm

/-- Positive homogeneity of the Kakeya maximal function under complex scalar multiplication. -/
theorem kakeyaMaximal_smul (c : ℂ) (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal (c • h) v = ‖c‖ * kakeyaMaximal h v := by
  have hsum : ∀ z₀ : Fin m → F,
      ∑ t : F, ‖(c • h) (z₀ + t • v, t)‖ = ‖c‖ * ∑ t : F, ‖h (z₀ + t • v, t)‖ := fun z₀ ↦ by
    simp only [Pi.smul_apply, smul_eq_mul, norm_mul, ← Finset.mul_sum]
  refine le_antisymm ?_ ?_
  · obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal (c • h) v
    rw [← hz₀, hsum]
    exact mul_le_mul_of_nonneg_left (sum_norm_le_kakeyaMaximal h z₀ v) (norm_nonneg c)
  · obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h v
    rw [← hz₀, ← hsum]
    exact sum_norm_le_kakeyaMaximal (c • h) z₀ v

/-- Subadditivity of the Kakeya maximal function. -/
theorem kakeyaMaximal_add_le (h₁ h₂ : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal (h₁ + h₂) v ≤ kakeyaMaximal h₁ v + kakeyaMaximal h₂ v := by
  obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal (h₁ + h₂) v
  calc
    kakeyaMaximal (h₁ + h₂) v
      = ∑ t : F, ‖(h₁ + h₂) (z₀ + t • v, t)‖ := hz₀.symm
    _ ≤ ∑ t : F, (‖h₁ (z₀ + t • v, t)‖ + ‖h₂ (z₀ + t • v, t)‖) :=
        Finset.sum_le_sum fun t _ ↦ norm_add_le _ _
    _ = (∑ t : F, ‖h₁ (z₀ + t • v, t)‖) + ∑ t : F, ‖h₂ (z₀ + t • v, t)‖ :=
        Finset.sum_add_distrib
    _ ≤ kakeyaMaximal h₁ v + kakeyaMaximal h₂ v :=
        add_le_add (sum_norm_le_kakeyaMaximal h₁ z₀ v) (sum_norm_le_kakeyaMaximal h₂ z₀ v)

/-- Pointwise norm monotonicity of `kakeyaMaximal`. -/
theorem kakeyaMaximal_mono_norm {h₁ h₂ : (Fin m → F) × F → ℂ}
    (hle : ∀ η, ‖h₁ η‖ ≤ ‖h₂ η‖) (v : Fin m → F) :
    kakeyaMaximal h₁ v ≤ kakeyaMaximal h₂ v := by
  obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h₁ v
  calc
    kakeyaMaximal h₁ v
      = ∑ t : F, ‖h₁ (z₀ + t • v, t)‖ := hz₀.symm
    _ ≤ ∑ t : F, ‖h₂ (z₀ + t • v, t)‖ := Finset.sum_le_sum fun t _ ↦ hle _
    _ ≤ kakeyaMaximal h₂ v := sum_norm_le_kakeyaMaximal h₂ z₀ v

@[simp] theorem kakeyaMaximal_neg (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal (-h) v = kakeyaMaximal h v :=
  le_antisymm (kakeyaMaximal_mono_norm (fun _ ↦ by simp) v)
    (kakeyaMaximal_mono_norm (fun _ ↦ by simp) v)

end KakeyaMaximalDef

/-! ### 2. Extended-Exponent Norms on Direction and Ambient Spaces -/

section KakeyaNorms

/-- Extended-exponent $L^r(F^m, dv)$ norm on the direction space $F^m$ with normalized probability
measure $dv$ assigning mass $|F|^{-m}$ to each direction $v \in F^m$. -/
noncomputable def kakeyaDirLpNorm {F : Type*} [Fintype F] {m : ℕ} (r : ℝ≥0∞)
    (g : (Fin m → F) → ℝ) : ℝ :=
  if r = 0 then 0
  else if r = ⊤ then
    (((Finset.univ : Finset (Fin m → F)).sup (fun v ↦ ‖g v‖₊) : ℝ≥0) : ℝ)
  else
    ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal) ^ (1 / r.toReal)

/-- Extended-exponent $L^p(F^m \times F, dm)$ norm on the ambient space $F^m \times F$ with
counting measure $dm$. -/
noncomputable def kakeyaDomLpNorm {F : Type*} [Fintype F] {m : ℕ} (p : ℝ≥0∞)
    (h : (Fin m → F) × F → ℂ) : ℝ :=
  if p = 0 then 0
  else if p = ⊤ then
    (((Finset.univ : Finset ((Fin m → F) × F)).sup (fun η ↦ ‖h η‖₊) : ℝ≥0) : ℝ)
  else
    ffLpNorm p.toReal h

section KakeyaDirLpNormAPI

variable {F : Type*} [Fintype F] {m : ℕ}

theorem kakeyaDirLpNorm_def (r : ℝ≥0∞) (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm r g =
      if r = 0 then 0
      else if r = ⊤ then
        (((Finset.univ : Finset (Fin m → F)).sup (fun v ↦ ‖g v‖₊) : ℝ≥0) : ℝ)
      else
        ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal) ^
          (1 / r.toReal) := rfl

theorem kakeyaDirLpNorm_zero_exp (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm (0 : ℝ≥0∞) g = 0 := by simp [kakeyaDirLpNorm]

theorem kakeyaDirLpNorm_top (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm (⊤ : ℝ≥0∞) g =
      (((Finset.univ : Finset (Fin m → F)).sup (fun v ↦ ‖g v‖₊) : ℝ≥0) : ℝ) := by
  simp [kakeyaDirLpNorm]

theorem kakeyaDirLpNorm_of_ne_zero_of_ne_top {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm r g =
      ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal) ^
        (1 / r.toReal) := by
  simp [kakeyaDirLpNorm, hr0, hrtop]

theorem kakeyaDirLpNorm_nonneg (r : ℝ≥0∞) (g : (Fin m → F) → ℝ) :
    0 ≤ kakeyaDirLpNorm r g := by
  by_cases hr0 : r = 0
  · simp [kakeyaDirLpNorm_zero_exp, hr0]
  by_cases hrtop : r = ∞
  · rw [hrtop, kakeyaDirLpNorm_top]; exact NNReal.coe_nonneg _
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  exact Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
    (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)) _

@[simp] theorem kakeyaDirLpNorm_zero (r : ℝ≥0∞) :
    kakeyaDirLpNorm r (0 : (Fin m → F) → ℝ) = 0 := by
  by_cases hr0 : r = 0
  · simp [kakeyaDirLpNorm_zero_exp, hr0]
  by_cases hrtop : r = ∞
  · rw [hrtop, kakeyaDirLpNorm_top]; simp
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  simp [hrpos.ne']

theorem abs_le_kakeyaDirLpNorm_top (g : (Fin m → F) → ℝ) (v : Fin m → F) :
    |g v| ≤ kakeyaDirLpNorm (⊤ : ℝ≥0∞) g := by
  rw [kakeyaDirLpNorm_top]
  simpa using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun w ↦ ‖g w‖₊) (Finset.mem_univ v))

theorem kakeyaDirLpNorm_top_le {g : (Fin m → F) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ v : Fin m → F, |g v| ≤ M) :
    kakeyaDirLpNorm (⊤ : ℝ≥0∞) g ≤ M := by
  rw [kakeyaDirLpNorm_top]
  have hsup : (Finset.univ : Finset (Fin m → F)).sup (fun v ↦ ‖g v‖₊) ≤ ⟨M, hM⟩ :=
    Finset.sup_le fun v _ ↦ show (‖g v‖₊ : ℝ) ≤ M by simpa using hle v
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq rfl

theorem kakeyaDirLpNorm_rpow {r : ℝ≥0∞} (hr0 : r ≠ 0) (hrtop : r ≠ ∞)
    (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm r g ^ r.toReal =
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal := by
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  exact rpow_inv_cancel
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    hrpos.ne'

theorem kakeyaDirLpNorm_mono_abs (r : ℝ≥0∞) {g₁ g₂ : (Fin m → F) → ℝ}
    (hle : ∀ v : Fin m → F, |g₁ v| ≤ |g₂ v|) :
    kakeyaDirLpNorm r g₁ ≤ kakeyaDirLpNorm r g₂ := by
  by_cases hr0 : r = 0
  · simp [hr0, kakeyaDirLpNorm_zero_exp]
  by_cases hrtop : r = ∞
  · rw [hrtop]
    exact kakeyaDirLpNorm_top_le (kakeyaDirLpNorm_nonneg ⊤ g₂) fun v ↦
      (hle v).trans (abs_le_kakeyaDirLpNorm_top g₂ v)
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  exact Real.rpow_le_rpow
    (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
    (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hle v) hrpos.le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _))
    (by positivity)

theorem kakeyaDirLpNorm_smul (r : ℝ≥0∞) (c : ℝ) (g : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm r (c • g) = |c| * kakeyaDirLpNorm r g := by
  by_cases hr0 : r = 0
  · simp [hr0, kakeyaDirLpNorm_zero_exp]
  by_cases hrtop : r = ∞
  · rw [hrtop]
    refine le_antisymm ?_ ?_
    · refine kakeyaDirLpNorm_top_le (mul_nonneg (abs_nonneg _) (kakeyaDirLpNorm_nonneg ⊤ g))
        fun v ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (abs_le_kakeyaDirLpNorm_top g v) (abs_nonneg _)
    · by_cases hc : c = 0
      · simp [hc]
      have hinv : kakeyaDirLpNorm ⊤ g ≤ |c|⁻¹ * kakeyaDirLpNorm ⊤ (c • g) := by
        refine kakeyaDirLpNorm_top_le
          (mul_nonneg (inv_nonneg.mpr (abs_nonneg _)) (kakeyaDirLpNorm_nonneg ⊤ _)) fun v ↦ ?_
        calc
          |g v| = |c|⁻¹ * |(c • g) v| := by
            simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (abs_ne_zero.mpr hc), one_mul]
          _ ≤ |c|⁻¹ * kakeyaDirLpNorm ⊤ (c • g) :=
            mul_le_mul_of_nonneg_left (abs_le_kakeyaDirLpNorm_top _ v)
              (inv_nonneg.mpr (abs_nonneg _))
      calc
        |c| * kakeyaDirLpNorm ⊤ g ≤ |c| * (|c|⁻¹ * kakeyaDirLpNorm ⊤ (c • g)) :=
          mul_le_mul_of_nonneg_left hinv (abs_nonneg _)
        _ = kakeyaDirLpNorm ⊤ (c • g) := by
          rw [← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hc), one_mul]
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  have hsum : ∑ v : Fin m → F, |(c • g) v| ^ r.toReal =
      |c| ^ r.toReal * ∑ v : Fin m → F, |g v| ^ r.toReal := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    simp only [Pi.smul_apply, smul_eq_mul, abs_mul, Real.mul_rpow (abs_nonneg c) (abs_nonneg (g v))]
  rw [hsum, mul_left_comm,
    Real.mul_rpow (Real.rpow_nonneg (abs_nonneg c) _)
      (mul_nonneg (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)),
    ← Real.rpow_mul (abs_nonneg c), mul_one_div_cancel hrpos.ne', Real.rpow_one]

theorem kakeyaDirLpNorm_add_le {r : ℝ≥0∞} (hr : 1 ≤ r) (g₁ g₂ : (Fin m → F) → ℝ) :
    kakeyaDirLpNorm r (g₁ + g₂) ≤ kakeyaDirLpNorm r g₁ + kakeyaDirLpNorm r g₂ := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases hrtop : r = ∞
  · rw [hrtop]
    refine kakeyaDirLpNorm_top_le
      (add_nonneg (kakeyaDirLpNorm_nonneg ⊤ g₁) (kakeyaDirLpNorm_nonneg ⊤ g₂)) fun v ↦ ?_
    exact (abs_add_le _ _).trans
      (add_le_add (abs_le_kakeyaDirLpNorm_top g₁ v) (abs_le_kakeyaDirLpNorm_top g₂ v))
  have hr1 : 1 ≤ r.toReal := by simpa using ENNReal.toReal_mono hrtop hr
  have hrpos : 0 < r.toReal := lt_of_lt_of_le zero_lt_one hr1
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  have htri : (∑ v : Fin m → F, |(g₁ + g₂) v| ^ r.toReal) ^ (1 / r.toReal) ≤
      (∑ v : Fin m → F, |g₁ v| ^ r.toReal) ^ (1 / r.toReal) +
        (∑ v : Fin m → F, |g₂ v| ^ r.toReal) ^ (1 / r.toReal) := by
    have hle : ∑ v : Fin m → F, |(g₁ + g₂) v| ^ r.toReal ≤
        ∑ v : Fin m → F, (|g₁ v| + |g₂ v|) ^ r.toReal :=
      Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow (abs_nonneg _) (abs_add_le _ _) hrpos.le
    exact (Real.rpow_le_rpow (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
      hle (by positivity)).trans
      (Real.Lp_add_le_of_nonneg Finset.univ hr1 (fun v _ ↦ abs_nonneg (g₁ v))
        (fun v _ ↦ abs_nonneg (g₂ v)))
  have hrew : ∀ g : (Fin m → F) → ℝ,
      ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal) ^
        (1 / r.toReal) =
      (Fintype.card F : ℝ) ^ (-(m : ℝ) / r.toReal) *
        (∑ v : Fin m → F, |g v| ^ r.toReal) ^ (1 / r.toReal) := fun g ↦ by
    rw [Real.mul_rpow (Real.rpow_nonneg (Nat.cast_nonneg _) _)
        (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (Nat.cast_nonneg _), mul_one_div]
  rw [hrew (g₁ + g₂), hrew g₁, hrew g₂, ← mul_add]
  exact mul_le_mul_of_nonneg_left htri (Real.rpow_nonneg (Nat.cast_nonneg _) _)

end KakeyaDirLpNormAPI

section KakeyaDomLpNormAPI

variable {F : Type*} [Fintype F] {m : ℕ}

theorem kakeyaDomLpNorm_def (p : ℝ≥0∞) (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm p h =
      if p = 0 then 0
      else if p = ⊤ then
        (((Finset.univ : Finset ((Fin m → F) × F)).sup (fun η ↦ ‖h η‖₊) : ℝ≥0) : ℝ)
      else
        ffLpNorm p.toReal h := rfl

theorem kakeyaDomLpNorm_zero_exp (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm (0 : ℝ≥0∞) h = 0 := by simp [kakeyaDomLpNorm]

theorem kakeyaDomLpNorm_top (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm (⊤ : ℝ≥0∞) h =
      (((Finset.univ : Finset ((Fin m → F) × F)).sup (fun η ↦ ‖h η‖₊) : ℝ≥0) : ℝ) := by
  simp [kakeyaDomLpNorm]

theorem kakeyaDomLpNorm_of_ne_zero_of_ne_top {p : ℝ≥0∞} (hp0 : p ≠ 0) (hptop : p ≠ ∞)
    (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm p h = ffLpNorm p.toReal h := by
  simp [kakeyaDomLpNorm, hp0, hptop]

theorem kakeyaDomLpNorm_nonneg (p : ℝ≥0∞) (h : (Fin m → F) × F → ℂ) :
    0 ≤ kakeyaDomLpNorm p h := by
  by_cases hp0 : p = 0
  · simp [kakeyaDomLpNorm_zero_exp, hp0]
  by_cases hptop : p = ∞
  · rw [hptop, kakeyaDomLpNorm_top]; exact NNReal.coe_nonneg _
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop]
  exact ffLpNorm_nonneg _ _

@[simp] theorem kakeyaDomLpNorm_zero (p : ℝ≥0∞) :
    kakeyaDomLpNorm p (0 : (Fin m → F) × F → ℂ) = 0 := by
  by_cases hp0 : p = 0
  · simp [kakeyaDomLpNorm_zero_exp, hp0]
  by_cases hptop : p = ∞
  · rw [hptop, kakeyaDomLpNorm_top]; simp
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    ffLpNorm_zero (ENNReal.toReal_pos hp0 hptop).ne']

theorem kakeyaDomLpNorm_one (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm (1 : ℝ≥0∞) h = ∑ η : (Fin m → F) × F, ‖h η‖ := by
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top one_ne_zero ENNReal.one_ne_top,
    ENNReal.toReal_one, ffLpNorm_one]

theorem norm_le_kakeyaDomLpNorm_top (h : (Fin m → F) × F → ℂ) (η : (Fin m → F) × F) :
    ‖h η‖ ≤ kakeyaDomLpNorm (⊤ : ℝ≥0∞) h := by
  rw [kakeyaDomLpNorm_top]
  simpa using NNReal.coe_le_coe.mpr
    (Finset.le_sup (f := fun ζ ↦ ‖h ζ‖₊) (Finset.mem_univ η))

theorem kakeyaDomLpNorm_top_le {h : (Fin m → F) × F → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hle : ∀ η : (Fin m → F) × F, ‖h η‖ ≤ M) :
    kakeyaDomLpNorm (⊤ : ℝ≥0∞) h ≤ M := by
  rw [kakeyaDomLpNorm_top]
  have hsup : (Finset.univ : Finset ((Fin m → F) × F)).sup (fun η ↦ ‖h η‖₊) ≤ ⟨M, hM⟩ :=
    Finset.sup_le fun η _ ↦ show (‖h η‖₊ : ℝ) ≤ M by simpa using hle η
  exact (NNReal.coe_le_coe.mpr hsup).trans_eq rfl

theorem norm_le_kakeyaDomLpNorm {p : ℝ≥0∞} (hp : 1 ≤ p) (h : (Fin m → F) × F → ℂ)
    (η : (Fin m → F) × F) :
    ‖h η‖ ≤ kakeyaDomLpNorm p h := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hptop : p = ∞
  · exact hptop ▸ norm_le_kakeyaDomLpNorm_top h η
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop]
  exact norm_le_ffLpNorm (ENNReal.toReal_pos hp0 hptop) h η

theorem kakeyaDomLpNorm_mono_norm (p : ℝ≥0∞) {h₁ h₂ : (Fin m → F) × F → ℂ}
    (hle : ∀ η : (Fin m → F) × F, ‖h₁ η‖ ≤ ‖h₂ η‖) :
    kakeyaDomLpNorm p h₁ ≤ kakeyaDomLpNorm p h₂ := by
  by_cases hp0 : p = 0
  · simp [hp0, kakeyaDomLpNorm_zero_exp]
  by_cases hptop : p = ∞
  · rw [hptop]
    exact kakeyaDomLpNorm_top_le (kakeyaDomLpNorm_nonneg ⊤ h₂) fun η ↦
      (hle η).trans (norm_le_kakeyaDomLpNorm_top h₂ η)
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop]
  exact ffLpNorm_mono_norm (ENNReal.toReal_pos hp0 hptop) hle

theorem kakeyaDomLpNorm_smul (p : ℝ≥0∞) (c : ℂ) (h : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm p (c • h) = ‖c‖ * kakeyaDomLpNorm p h := by
  by_cases hp0 : p = 0
  · simp [hp0, kakeyaDomLpNorm_zero_exp]
  by_cases hptop : p = ∞
  · rw [hptop]
    refine le_antisymm ?_ ?_
    · refine kakeyaDomLpNorm_top_le (mul_nonneg (norm_nonneg _) (kakeyaDomLpNorm_nonneg ⊤ h))
        fun η ↦ ?_
      simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
      exact mul_le_mul_of_nonneg_left (norm_le_kakeyaDomLpNorm_top h η) (norm_nonneg _)
    · by_cases hc : c = 0
      · simp [hc]
      have hinv : kakeyaDomLpNorm ⊤ h ≤ ‖c‖⁻¹ * kakeyaDomLpNorm ⊤ (c • h) := by
        refine kakeyaDomLpNorm_top_le
          (mul_nonneg (inv_nonneg.mpr (norm_nonneg _)) (kakeyaDomLpNorm_nonneg ⊤ _)) fun η ↦ ?_
        calc
          ‖h η‖ = ‖c‖⁻¹ * ‖(c • h) η‖ := by
            simp only [Pi.smul_apply, smul_eq_mul, norm_mul]
            rw [← mul_assoc, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
          _ ≤ ‖c‖⁻¹ * kakeyaDomLpNorm ⊤ (c • h) :=
            mul_le_mul_of_nonneg_left (norm_le_kakeyaDomLpNorm_top _ η)
              (inv_nonneg.mpr (norm_nonneg _))
      calc
        ‖c‖ * kakeyaDomLpNorm ⊤ h ≤ ‖c‖ * (‖c‖⁻¹ * kakeyaDomLpNorm ⊤ (c • h)) :=
          mul_le_mul_of_nonneg_left hinv (norm_nonneg _)
        _ = kakeyaDomLpNorm ⊤ (c • h) := by
          rw [← mul_assoc, mul_inv_cancel₀ (norm_ne_zero_iff.mpr hc), one_mul]
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop]
  exact ffLpNorm_smul (ENNReal.toReal_pos hp0 hptop) c h

theorem kakeyaDomLpNorm_add_le {p : ℝ≥0∞} (hp : 1 ≤ p) (h₁ h₂ : (Fin m → F) × F → ℂ) :
    kakeyaDomLpNorm p (h₁ + h₂) ≤ kakeyaDomLpNorm p h₁ + kakeyaDomLpNorm p h₂ := by
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  by_cases hptop : p = ∞
  · rw [hptop]
    refine kakeyaDomLpNorm_top_le
      (add_nonneg (kakeyaDomLpNorm_nonneg ⊤ h₁) (kakeyaDomLpNorm_nonneg ⊤ h₂)) fun η ↦ ?_
    exact (norm_add_le _ _).trans
      (add_le_add (norm_le_kakeyaDomLpNorm_top h₁ η) (norm_le_kakeyaDomLpNorm_top h₂ η))
  have hp1 : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop]
  exact ffLpNorm_add_le hp1 h₁ h₂

end KakeyaDomLpNormAPI

end KakeyaNorms

/-! ### 3. Kakeya Best Constants and Ring-Equivalence Invariance -/

section KakeyaBestConst

/-- Optimal $L^p(F^m \times F, dm) \to L^r(F^m, dv)$ constant $K_{F, m + 1}(p \to r)$ for the
Kakeya maximal operator over a finite ring $F$. -/
noncomputable def kakeyaBestConst (F : Type*) [Ring F] [Fintype F] (m : ℕ) (p r : ℝ≥0∞) : ℝ :=
  sInf {C : ℝ | 0 ≤ C ∧ ∀ h : (Fin m → F) × F → ℂ,
    kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h}

theorem kakeyaBestConst_def (F : Type*) [Ring F] [Fintype F] (m : ℕ) (p r : ℝ≥0∞) :
    kakeyaBestConst F m p r =
      sInf {C : ℝ | 0 ≤ C ∧ ∀ h : (Fin m → F) × F → ℂ,
        kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h} := rfl

/-- Nonnegativity of `kakeyaBestConst`. -/
theorem kakeyaBestConst_nonneg (F : Type*) [Ring F] [Fintype F] (m : ℕ) (p r : ℝ≥0∞) :
    0 ≤ kakeyaBestConst F m p r :=
  Real.sInf_nonneg fun _ hC ↦ hC.1

private lemma kakeyaMaximal_le_kakeyaDomLpNorm_one {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    (h : (Fin m → F) × F → ℂ) (v : Fin m → F) :
    kakeyaMaximal h v ≤ kakeyaDomLpNorm 1 h := by
  classical
  obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h v
  rw [← hz₀, ← sum_kakeyaLine z₀ v (fun η ↦ ‖h η‖), kakeyaDomLpNorm_one]
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ norm_nonneg _

private lemma kakeyaDirLpNorm_const_le_of_one_le {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    {r : ℝ≥0∞} (hr : 1 ≤ r) {g : (Fin m → F) → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hg : ∀ v, |g v| ≤ M) :
    kakeyaDirLpNorm r g ≤ M := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  by_cases hrtop : r = ∞
  · exact hrtop ▸ kakeyaDirLpNorm_top_le hM hg
  have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
  have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  have hsum : ∑ v : Fin m → F, |g v| ^ r.toReal ≤ (Fintype.card F : ℝ) ^ m * M ^ r.toReal := by
    calc
      ∑ v : Fin m → F, |g v| ^ r.toReal
        ≤ ∑ _v : Fin m → F, M ^ r.toReal :=
          Finset.sum_le_sum fun v _ ↦ Real.rpow_le_rpow (abs_nonneg _) (hg v) hrpos.le
      _ = (Fintype.card F : ℝ) ^ m * M ^ r.toReal := by
          simp [nsmul_eq_mul, Fintype.card_fin]
  have hmul : (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal ≤
      M ^ r.toReal := by
    calc
      (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal
        ≤ (Fintype.card F : ℝ) ^ (-(m : ℝ)) * ((Fintype.card F : ℝ) ^ m * M ^ r.toReal) :=
          mul_le_mul_of_nonneg_left hsum (Real.rpow_nonneg hcard_pos.le _)
      _ = ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * (Fintype.card F : ℝ) ^ (m : ℝ)) * M ^ r.toReal := by
          rw [← Real.rpow_natCast (Fintype.card F : ℝ) m]; ring
      _ = M ^ r.toReal := by
          rw [← Real.rpow_add hcard_pos, neg_add_cancel, Real.rpow_zero, one_mul]
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
  calc
    ((Fintype.card F : ℝ) ^ (-(m : ℝ)) * ∑ v : Fin m → F, |g v| ^ r.toReal) ^ (1 / r.toReal)
      ≤ (M ^ r.toReal) ^ (1 / r.toReal) :=
        Real.rpow_le_rpow
          (mul_nonneg (Real.rpow_nonneg hcard_pos.le _)
            (Finset.sum_nonneg fun _ _ ↦ Real.rpow_nonneg (abs_nonneg _) _))
          hmul (by positivity)
    _ = M := by rw [← Real.rpow_mul hM, mul_one_div_cancel hrpos.ne', Real.rpow_one]

private lemma kakeyaBestConst_set_nonempty {F : Type*} [Ring F] [Fintype F] (m : ℕ)
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) :
    {C : ℝ | 0 ≤ C ∧ ∀ h : (Fin m → F) × F → ℂ,
      kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h}.Nonempty := by
  refine ⟨(Fintype.card F : ℝ) ^ (m + 1), by positivity, fun h ↦ ?_⟩
  have hdom : ∀ v : Fin m → F,
      |kakeyaMaximal h v| ≤ (Fintype.card F : ℝ) ^ (m + 1) * kakeyaDomLpNorm p h := fun v ↦ by
    rw [abs_of_nonneg (kakeyaMaximal_nonneg h v)]
    calc
      kakeyaMaximal h v ≤ kakeyaDomLpNorm 1 h := kakeyaMaximal_le_kakeyaDomLpNorm_one h v
      _ = ∑ η : (Fin m → F) × F, ‖h η‖ := kakeyaDomLpNorm_one h
      _ ≤ ∑ _η : (Fin m → F) × F, kakeyaDomLpNorm p h :=
          Finset.sum_le_sum fun η _ ↦ norm_le_kakeyaDomLpNorm hp h η
      _ = (Fintype.card F : ℝ) ^ (m + 1) * kakeyaDomLpNorm p h := by
          simp [nsmul_eq_mul, Fintype.card_prod, Fintype.card_fin, pow_succ]
  exact kakeyaDirLpNorm_const_le_of_one_le hr
    (mul_nonneg (by positivity) (kakeyaDomLpNorm_nonneg p h)) hdom

/-- Attainment of the Kakeya best constant $K_{F, m + 1}(p \to r)$ for all $1 \le p, r \le \infty$.
-/
theorem kakeyaDirLpNorm_kakeyaMaximal_le {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) (h : (Fin m → F) × F → ℂ) :
    kakeyaDirLpNorm r (kakeyaMaximal h) ≤ kakeyaBestConst F m p r * kakeyaDomLpNorm p h := by
  let S : Set ℝ := {C : ℝ | 0 ≤ C ∧ ∀ f : (Fin m → F) × F → ℂ,
    kakeyaDirLpNorm r (kakeyaMaximal f) ≤ C * kakeyaDomLpNorm p f}
  have hS_ne : S.Nonempty := kakeyaBestConst_set_nonempty m hp hr
  by_cases hdom0 : kakeyaDomLpNorm p h = 0
  · obtain ⟨C, hC⟩ := hS_ne
    have hle0 : kakeyaDirLpNorm r (kakeyaMaximal h) ≤ 0 := by
      simpa [hdom0] using hC.2 h
    rw [le_antisymm hle0 (kakeyaDirLpNorm_nonneg r _), hdom0, mul_zero]
  have hdom_pos : 0 < kakeyaDomLpNorm p h :=
    lt_of_le_of_ne (kakeyaDomLpNorm_nonneg p h) (Ne.symm hdom0)
  have hdiv_le : kakeyaDirLpNorm r (kakeyaMaximal h) / kakeyaDomLpNorm p h ≤ sInf S :=
    le_csInf hS_ne fun C hC ↦ (div_le_iff₀ hdom_pos).mpr (hC.2 h)
  exact (div_le_iff₀ hdom_pos).mp hdiv_le

/-- Characterization of upper bounds on `kakeyaBestConst` for $1 \le p, r \le \infty$:
$K_{F, m + 1}(p \to r) \le C$ holds if and only if $C \ge 0$ bounds the maximal operator from
$L^p$ to $L^r$. -/
theorem kakeyaBestConst_le_iff {F : Type*} [Ring F] [Fintype F] {m : ℕ}
    {p r : ℝ≥0∞} (hp : 1 ≤ p) (hr : 1 ≤ r) {C : ℝ} (hC : 0 ≤ C) :
    kakeyaBestConst F m p r ≤ C ↔
      ∀ h : (Fin m → F) × F → ℂ, kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h := by
  constructor
  · intro hle h
    exact (kakeyaDirLpNorm_kakeyaMaximal_le hp hr h).trans
      (mul_le_mul_of_nonneg_right hle (kakeyaDomLpNorm_nonneg p h))
  · intro hall
    exact csInf_le ⟨0, fun _ hS ↦ hS.1⟩ ⟨hC, hall⟩

private lemma kakeyaMaximal_comp_ringEquiv {F₁ F₂ : Type*} [Ring F₁] [Fintype F₁]
    [Ring F₂] [Fintype F₂] {m : ℕ} (e : F₁ ≃+* F₂) (h : (Fin m → F₂) × F₂ → ℂ)
    (v : Fin m → F₁) :
    kakeyaMaximal (fun η ↦ h (fun i ↦ e (η.1 i), e η.2)) v =
      kakeyaMaximal h (fun i ↦ e (v i)) := by
  let eVec : (Fin m → F₁) ≃ (Fin m → F₂) := Equiv.piCongrRight fun _ ↦ e.toEquiv
  have heq : ∀ z₀ : Fin m → F₁,
      ∑ t : F₁, ‖h (fun i ↦ e ((z₀ + t • v) i), e t)‖ =
        ∑ t : F₂, ‖h (eVec z₀ + t • eVec v, t)‖ := fun z₀ ↦ by
    refine Fintype.sum_equiv e.toEquiv _ _ fun t ↦ ?_
    congr 2
    refine Prod.ext (funext fun i ↦ ?_) rfl
    simp [eVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul, map_add, map_mul]
  refine le_antisymm ?_ ?_
  · obtain ⟨z₀, hz₀⟩ :=
      exists_sum_norm_eq_kakeyaMaximal (fun η ↦ h (fun i ↦ e (η.1 i), e η.2)) v
    rw [← hz₀]
    dsimp only at *
    rw [heq z₀]
    exact sum_norm_le_kakeyaMaximal h (eVec z₀) (eVec v)
  · obtain ⟨w₀, hw₀⟩ := exists_sum_norm_eq_kakeyaMaximal h (eVec v)
    change kakeyaMaximal h (eVec v) ≤ _
    rw [← hw₀]
    have hinv := heq (eVec.symm w₀)
    have hvec : eVec (eVec.symm w₀) = w₀ := eVec.apply_symm_apply w₀
    rw [hvec] at hinv
    rw [← hinv]
    exact sum_norm_le_kakeyaMaximal (fun η ↦ h (fun i ↦ e (η.1 i), e η.2)) (eVec.symm w₀) v

private lemma kakeyaDirLpNorm_comp_equiv {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂] {m : ℕ}
    (e : F₁ ≃ F₂) (r : ℝ≥0∞) (g : (Fin m → F₂) → ℝ) :
    kakeyaDirLpNorm r (fun v : Fin m → F₁ ↦ g (fun i ↦ e (v i))) = kakeyaDirLpNorm r g := by
  let eVec : (Fin m → F₁) ≃ (Fin m → F₂) := Equiv.piCongrRight fun _ ↦ e
  have hcard : Fintype.card F₁ = Fintype.card F₂ := Fintype.card_congr e
  by_cases hr0 : r = 0
  · simp [hr0, kakeyaDirLpNorm_zero_exp]
  by_cases hrtop : r = ∞
  · rw [hrtop]
    refine le_antisymm ?_ ?_
    · exact kakeyaDirLpNorm_top_le (kakeyaDirLpNorm_nonneg ⊤ g) fun v ↦
        abs_le_kakeyaDirLpNorm_top g (eVec v)
    · refine kakeyaDirLpNorm_top_le (kakeyaDirLpNorm_nonneg ⊤ _) fun w ↦ ?_
      simpa [eVec] using
        abs_le_kakeyaDirLpNorm_top (fun v : Fin m → F₁ ↦ g (fun i ↦ e (v i))) (eVec.symm w)
  rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop,
    kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop, hcard]
  congr 2
  exact Fintype.sum_equiv eVec _ _ fun _ ↦ rfl

private lemma kakeyaDomLpNorm_comp_equiv {F₁ F₂ : Type*} [Fintype F₁] [Fintype F₂] {m : ℕ}
    (e : F₁ ≃ F₂) (p : ℝ≥0∞) (h : (Fin m → F₂) × F₂ → ℂ) :
    kakeyaDomLpNorm p (fun η : (Fin m → F₁) × F₁ ↦ h (fun i ↦ e (η.1 i), e η.2)) =
      kakeyaDomLpNorm p h := by
  let eProd : ((Fin m → F₁) × F₁) ≃ ((Fin m → F₂) × F₂) :=
    Equiv.prodCongr (Equiv.piCongrRight fun _ ↦ e) e
  by_cases hp0 : p = 0
  · simp [hp0, kakeyaDomLpNorm_zero_exp]
  by_cases hptop : p = ∞
  · rw [hptop]
    refine le_antisymm ?_ ?_
    · exact kakeyaDomLpNorm_top_le (kakeyaDomLpNorm_nonneg ⊤ h) fun η ↦
        norm_le_kakeyaDomLpNorm_top h (eProd η)
    · refine kakeyaDomLpNorm_top_le (kakeyaDomLpNorm_nonneg ⊤ _) fun ζ ↦ ?_
      simpa [eProd] using
        norm_le_kakeyaDomLpNorm_top
          (fun η : (Fin m → F₁) × F₁ ↦ h (fun i ↦ e (η.1 i), e η.2)) (eProd.symm ζ)
  rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop,
    kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop, ffLpNorm_def, ffLpNorm_def]
  congr 1
  exact Fintype.sum_equiv eProd _ _ fun _ ↦ rfl

/-- Ring-equivalence invariance of `kakeyaBestConst`: isomorphic finite rings have the same
Kakeya maximal constant $K_{F, m + 1}(p \to r)$. -/
theorem kakeyaBestConst_congr_ringEquiv {F₁ F₂ : Type*} [Ring F₁] [Fintype F₁]
    [Ring F₂] [Fintype F₂] (e : F₁ ≃+* F₂) (m : ℕ) (p r : ℝ≥0∞) :
    kakeyaBestConst F₁ m p r = kakeyaBestConst F₂ m p r := by
  have hset :
      {C : ℝ | 0 ≤ C ∧ ∀ h : (Fin m → F₁) × F₁ → ℂ,
        kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h} =
      {C : ℝ | 0 ≤ C ∧ ∀ h : (Fin m → F₂) × F₂ → ℂ,
        kakeyaDirLpNorm r (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm p h} := by
    ext C
    refine and_congr_right fun _ ↦ ⟨fun hF₁ h₂ ↦ ?_, fun hF₂ h₁ ↦ ?_⟩
    · let h₁ : (Fin m → F₁) × F₁ → ℂ := fun η ↦ h₂ (fun i ↦ e (η.1 i), e η.2)
      have hmax : kakeyaMaximal h₁ = fun v : Fin m → F₁ ↦ kakeyaMaximal h₂ (fun i ↦ e (v i)) :=
        funext fun v ↦ kakeyaMaximal_comp_ringEquiv e h₂ v
      have hL : kakeyaDirLpNorm r (fun v : Fin m → F₁ ↦ kakeyaMaximal h₂ (fun i ↦ e (v i))) =
          kakeyaDirLpNorm r (kakeyaMaximal h₂) :=
        kakeyaDirLpNorm_comp_equiv e.toEquiv r (kakeyaMaximal h₂)
      have hR : kakeyaDomLpNorm p h₁ = kakeyaDomLpNorm p h₂ :=
        kakeyaDomLpNorm_comp_equiv e.toEquiv p h₂
      rw [← hL, ← hR, ← hmax]
      exact hF₁ h₁
    · let h₂ : (Fin m → F₂) × F₂ → ℂ := fun η ↦ h₁ (fun i ↦ e.symm (η.1 i), e.symm η.2)
      have hmax : kakeyaMaximal h₂ =
          fun v : Fin m → F₂ ↦ kakeyaMaximal h₁ (fun i ↦ e.symm (v i)) :=
        funext fun v ↦ kakeyaMaximal_comp_ringEquiv e.symm h₁ v
      have hL :
          kakeyaDirLpNorm r (fun v : Fin m → F₂ ↦ kakeyaMaximal h₁ (fun i ↦ e.symm (v i))) =
            kakeyaDirLpNorm r (kakeyaMaximal h₁) :=
        kakeyaDirLpNorm_comp_equiv e.symm.toEquiv r (kakeyaMaximal h₁)
      have hR : kakeyaDomLpNorm p h₂ = kakeyaDomLpNorm p h₁ :=
        kakeyaDomLpNorm_comp_equiv e.symm.toEquiv p h₁
      rw [← hL, ← hR, ← hmax]
      exact hF₂ h₂
  rw [kakeyaBestConst, kakeyaBestConst, hset]

end KakeyaBestConst

/-! ### 4. Elementary Endpoints, Planar $L^2$ Bound, and Sharpness Obstructions -/

section ElementaryAndSharpness

/-- Elementary $L^1 \to L^\infty$ endpoint: $K_{F, m + 1}(1 \to \infty) = 1$ for every finite
ring $F$ and every $m \ge 0$. -/
theorem kakeyaBestConst_one_top (F : Type*) [Ring F] [Fintype F] (m : ℕ) :
    kakeyaBestConst F m 1 ⊤ = 1 := by
  classical
  refine le_antisymm ?_ ?_
  · rw [kakeyaBestConst_le_iff le_rfl le_top zero_le_one]
    intro h
    rw [one_mul]
    refine kakeyaDirLpNorm_top_le (kakeyaDomLpNorm_nonneg 1 h) fun v ↦ ?_
    rw [abs_of_nonneg (kakeyaMaximal_nonneg h v)]
    exact kakeyaMaximal_le_kakeyaDomLpNorm_one h v
  · have hle : ∀ C : ℝ,
        (0 ≤ C ∧ ∀ h : (Fin m → F) × F → ℂ,
          kakeyaDirLpNorm ⊤ (kakeyaMaximal h) ≤ C * kakeyaDomLpNorm 1 h) →
        1 ≤ C := by
      rintro C ⟨_, hC⟩
      let δ₀ : (Fin m → F) × F → ℂ := fun η ↦ if η = 0 then 1 else 0
      have hdom : kakeyaDomLpNorm 1 δ₀ = 1 := by
        rw [kakeyaDomLpNorm_one]
        simp [δ₀, apply_ite norm]
      have h0 : 1 ≤ kakeyaMaximal δ₀ 0 := by
        have hsum : ∑ t : F, ‖δ₀ (0 + t • (0 : Fin m → F), t)‖ = 1 := by
          simp only [smul_zero, add_zero, δ₀, Prod.ext_iff]
          simp [apply_ite norm]
        exact hsum.symm.le.trans (sum_norm_le_kakeyaMaximal δ₀ 0 0)
      have hdir : 1 ≤ kakeyaDirLpNorm ⊤ (kakeyaMaximal δ₀) :=
        h0.trans ((le_abs_self _).trans (abs_le_kakeyaDirLpNorm_top _ 0))
      have hbound := hC δ₀
      rw [hdom, mul_one] at hbound
      exact hdir.trans hbound
    exact le_csInf (kakeyaBestConst_set_nonempty m le_rfl le_top) hle

private lemma kakeyaDomLpNorm_one_le_of_dim_one {F : Type*} [Fintype F]
    {p : ℝ≥0∞} (hp : 1 ≤ p) (h : (Fin 0 → F) × F → ℂ) :
    kakeyaDomLpNorm 1 h ≤ (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal) * kakeyaDomLpNorm p h := by
  have hcard_prod : Fintype.card ((Fin 0 → F) × F) = Fintype.card F := by
    simp [Fintype.card_prod]
  rw [kakeyaDomLpNorm_one]
  by_cases hptop : p = ∞
  · rw [hptop, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero, Real.rpow_one]
    calc
      ∑ η : (Fin 0 → F) × F, ‖h η‖
        ≤ ∑ _η : (Fin 0 → F) × F, kakeyaDomLpNorm ⊤ h :=
          Finset.sum_le_sum fun η _ ↦ norm_le_kakeyaDomLpNorm_top h η
      _ = (Fintype.card F : ℝ) * kakeyaDomLpNorm ⊤ h := by simp [nsmul_eq_mul, hcard_prod]
  by_cases hp1 : p = 1
  · simp [hp1, kakeyaDomLpNorm_one]
  have hp_gt1 : 1 < p.toReal := by
    have hp1' : 1 ≤ p.toReal := by simpa using ENNReal.toReal_mono hptop hp
    refine lt_of_le_of_ne hp1' fun heq ↦ hp1 ?_
    rw [← ENNReal.ofReal_toReal hptop, ← heq, ENNReal.ofReal_one]
  have hp0 : p.toReal ≠ 0 := (zero_lt_one.trans hp_gt1).ne'
  have hp1_ne : p.toReal - 1 ≠ 0 := (sub_pos.mpr hp_gt1).ne'
  have hpq : p.toReal.HolderConjugate (p.toReal / (p.toReal - 1)) := by
    rw [Real.holderConjugate_iff]
    exact ⟨hp_gt1, by field_simp; ring⟩
  have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ hpq
    (fun η _ ↦ norm_nonneg (h η)) (fun _ _ ↦ zero_le_one)
  have hq : (∑ _η : (Fin 0 → F) × F, (1 : ℝ) ^ (p.toReal / (p.toReal - 1))) ^
      (1 / (p.toReal / (p.toReal - 1))) = (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal) := by
    simp only [Real.one_rpow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      hcard_prod]
    congr 1
    rw [ENNReal.toReal_inv]
    field_simp
  rw [mul_comm, kakeyaDomLpNorm_of_ne_zero_of_ne_top (zero_lt_one.trans_le hp).ne' hptop,
    ffLpNorm_def, ← hq]
  simpa [mul_one] using hcs

/-- One-dimensional ($d = 1$, $m = 0$) Kakeya upper bound:
$K_{F, 1}(p \to r) \le |F|^{1 - 1/p}$ for all $1 \le p, r \le \infty$. -/
theorem kakeyaBestConst_dim_one_le (F : Type*) [Ring F] [Fintype F] {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    kakeyaBestConst F 0 p r ≤ (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal) := by
  have hC_nn : 0 ≤ (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  rw [kakeyaBestConst_le_iff hp hr hC_nn]
  intro h
  have hmax : ∀ v : Fin 0 → F,
      |kakeyaMaximal h v| ≤ (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal) * kakeyaDomLpNorm p h :=
    fun v ↦ by
      rw [abs_of_nonneg (kakeyaMaximal_nonneg h v)]
      exact (kakeyaMaximal_le_kakeyaDomLpNorm_one h v).trans
        (kakeyaDomLpNorm_one_le_of_dim_one hp h)
  exact kakeyaDirLpNorm_const_le_of_one_le hr
    (mul_nonneg hC_nn (kakeyaDomLpNorm_nonneg p h)) hmax

/-- One-dimensional ($d = 1$, $m = 0$) Kakeya identity: $K_{F, 1}(1 \to r) = 1$ for every
$1 \le r \le \infty$. -/
theorem kakeyaBestConst_dim_one_one (F : Type*) [Ring F] [Fintype F] {r : ℝ≥0∞} (hr : 1 ≤ r) :
    kakeyaBestConst F 0 1 r = 1 := by
  refine le_antisymm ?_ ?_
  · simpa using kakeyaBestConst_dim_one_le F (p := 1) le_rfl hr
  · have hcard_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
    let h1 : (Fin 0 → F) × F → ℂ := fun _ ↦ 1
    have hdom : kakeyaDomLpNorm 1 h1 = (Fintype.card F : ℝ) := by
      rw [kakeyaDomLpNorm_one]
      simp [h1, Fintype.card_prod]
    have hdir_val : ∀ v : Fin 0 → F, kakeyaMaximal h1 v = (Fintype.card F : ℝ) := fun v ↦
      le_antisymm
        (by simpa [hdom] using kakeyaMaximal_le_kakeyaDomLpNorm_one h1 v)
        (by simpa [h1] using sum_norm_le_kakeyaMaximal h1 0 v)
    have hdir : (Fintype.card F : ℝ) ≤ kakeyaDirLpNorm r (kakeyaMaximal h1) := by
      by_cases hrtop : r = ∞
      · rw [hrtop, ← abs_of_nonneg hcard_pos.le, ← hdir_val 0]
        exact abs_le_kakeyaDirLpNorm_top (kakeyaMaximal h1) 0
      have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
      have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
      rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
      simp only [hdir_val, abs_of_nonneg hcard_pos.le, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, pow_zero, nsmul_eq_mul, Nat.cast_zero, neg_zero,
        Real.rpow_zero, one_mul, one_div, Nat.cast_one]
      rw [← Real.rpow_mul hcard_pos.le, mul_inv_cancel₀ hrpos.ne', Real.rpow_one]
    have hbound := kakeyaDirLpNorm_kakeyaMaximal_le (F := F) (m := 0) le_rfl hr h1
    rw [hdom] at hbound
    exact le_of_mul_le_mul_right (by simpa using hdir.trans hbound) hcard_pos

private lemma card_inter_kakeyaLine_le_one {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (z₀ : (Fin 1 → F) → Fin 1 → F) {v₁ v₂ : Fin 1 → F} (hne : v₁ ≠ v₂) :
    ((kakeyaLine (z₀ v₁) v₁ ∩ kakeyaLine (z₀ v₂) v₂).card : ℝ) ≤ 1 := by
  have hv0 : v₁ 0 ≠ v₂ 0 := fun h0 ↦ hne (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)
  refine Nat.cast_le_one.mpr (Finset.card_le_one.mpr fun η₁ hη₁ η₂ hη₂ ↦ ?_)
  simp only [Finset.mem_inter, mem_kakeyaLine_iff] at hη₁ hη₂
  have hcoord : ∀ {η : (Fin 1 → F) × F},
      η.1 = z₀ v₁ + η.2 • v₁ → η.1 = z₀ v₂ + η.2 • v₂ →
        η.2 * (v₁ 0 - v₂ 0) = z₀ v₂ 0 - z₀ v₁ 0 := fun {η} ha hb ↦ by
    have h1 : z₀ v₁ 0 + η.2 * v₁ 0 = η.1 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using (congrFun ha 0).symm
    have h2 : η.1 0 = z₀ v₂ 0 + η.2 * v₂ 0 := by
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using congrFun hb 0
    have h3 : z₀ v₁ 0 + η.2 * v₁ 0 = z₀ v₂ 0 + η.2 * v₂ 0 := h1.trans h2
    calc
      η.2 * (v₁ 0 - v₂ 0) = (z₀ v₁ 0 + η.2 * v₁ 0) - z₀ v₁ 0 - η.2 * v₂ 0 := by ring
      _ = (z₀ v₂ 0 + η.2 * v₂ 0) - z₀ v₁ 0 - η.2 * v₂ 0 := by rw [h3]
      _ = z₀ v₂ 0 - z₀ v₁ 0 := by ring
  have hsnd : η₁.2 = η₂.2 := mul_right_cancel₀ (sub_ne_zero.mpr hv0)
    ((hcoord hη₁.1 hη₁.2).trans (hcoord hη₂.1 hη₂.2).symm)
  exact Prod.ext (hη₁.1.trans (hsnd ▸ hη₂.1.symm)) hsnd

private lemma sum_sq_kakeyaLine_mult_le {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (z₀ : (Fin 1 → F) → Fin 1 → F) {w : (Fin 1 → F) → ℝ} (hw : ∀ v, 0 ≤ w v) :
    ∑ η : (Fin 1 → F) × F,
        (∑ v : Fin 1 → F, if η ∈ kakeyaLine (z₀ v) v then w v else 0) ^ 2 ≤
      2 * ((Fintype.card F : ℝ) * ∑ v : Fin 1 → F, w v ^ 2) := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set q : ℝ := (Fintype.card F : ℝ)
  set S : ℝ := ∑ v : Fin 1 → F, w v ^ 2
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ sq_nonneg (w v)
  let L : (Fin 1 → F) → Finset ((Fin 1 → F) × F) := fun v ↦ kakeyaLine (z₀ v) v
  let mult : (Fin 1 → F) × F → ℝ := fun η ↦ ∑ v : Fin 1 → F, if η ∈ L v then w v else 0
  have hmult_exp : ∑ η : (Fin 1 → F) × F, mult η ^ 2 =
      ∑ v₁ : Fin 1 → F, ∑ v₂ : Fin 1 → F, w v₁ * w v₂ * ((L v₁ ∩ L v₂).card : ℝ) := by
    have hsq : ∀ η : (Fin 1 → F) × F, mult η ^ 2 =
        ∑ v₁ : Fin 1 → F, ∑ v₂ : Fin 1 → F,
          if η ∈ L v₁ ∩ L v₂ then w v₁ * w v₂ else 0 := fun η ↦ by
      dsimp only [mult]
      simp only [sq, Finset.sum_mul, Finset.mul_sum, Finset.mem_inter]
      refine Finset.sum_congr rfl fun v₁ _ ↦ Finset.sum_congr rfl fun v₂ _ ↦ ?_
      by_cases h1 : η ∈ L v₁ <;> by_cases h2 : η ∈ L v₂ <;> simp [h1, h2, mul_comm]
    simp_rw [hsq]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v₂ _ ↦ ?_
    rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter,
      Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hmult_le : ∑ η : (Fin 1 → F) × F, mult η ^ 2 ≤ q * S + (∑ v : Fin 1 → F, w v) ^ 2 := by
    rw [hmult_exp]
    have hsplit :
        ∑ v₁ : Fin 1 → F, ∑ v₂ : Fin 1 → F, w v₁ * w v₂ * ((L v₁ ∩ L v₂).card : ℝ) ≤
          ∑ v₁ : Fin 1 → F, (q * w v₁ ^ 2 + ∑ v₂ : Fin 1 → F, w v₁ * w v₂) := by
      refine Finset.sum_le_sum fun v₁ _ ↦ ?_
      rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v₁)]
      have hdiag : w v₁ * w v₁ * ((L v₁ ∩ L v₁).card : ℝ) = q * w v₁ ^ 2 := by
        simp [L, q, sq]; ring
      have hoff :
          ∑ v₂ ∈ Finset.univ.erase v₁, w v₁ * w v₂ * ((L v₁ ∩ L v₂).card : ℝ) ≤
            ∑ v₂ : Fin 1 → F, w v₁ * w v₂ := by
        calc
          ∑ v₂ ∈ Finset.univ.erase v₁, w v₁ * w v₂ * ((L v₁ ∩ L v₂).card : ℝ)
            ≤ ∑ v₂ ∈ Finset.univ.erase v₁, w v₁ * w v₂ := by
              refine Finset.sum_le_sum fun v₂ hv₂ ↦ ?_
              have hne : v₁ ≠ v₂ := (Finset.mem_erase.mp hv₂).1.symm
              simpa using mul_le_mul_of_nonneg_left (card_inter_kakeyaLine_le_one z₀ hne)
                (mul_nonneg (hw v₁) (hw v₂))
          _ ≤ ∑ v₂ : Fin 1 → F, w v₁ * w v₂ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
                fun v₂ _ _ ↦ mul_nonneg (hw v₁) (hw v₂)
      linarith
    calc
      ∑ v₁ : Fin 1 → F, ∑ v₂ : Fin 1 → F, w v₁ * w v₂ * ((L v₁ ∩ L v₂).card : ℝ)
        ≤ ∑ v₁ : Fin 1 → F, (q * w v₁ ^ 2 + ∑ v₂ : Fin 1 → F, w v₁ * w v₂) := hsplit
      _ = q * S + (∑ v : Fin 1 → F, w v) ^ 2 := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, sq, Finset.sum_mul]
          congr 1; exact Finset.sum_congr rfl fun v₁ _ ↦ (Finset.mul_sum _ _ _).symm
  have hw_sum_sq : (∑ v : Fin 1 → F, w v) ^ 2 ≤ q * S := by
    have hcs_w := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ Real.HolderConjugate.two_two
      (fun _ _ ↦ zero_le_one) (fun v _ ↦ hw v)
    have hcard_fin1 : (Finset.univ : Finset (Fin 1 → F)).card = Fintype.card F := by simp
    have h1 : (∑ _v : Fin 1 → F, (1 : ℝ) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = q ^ (1 / 2 : ℝ) := by
      simp [q, hcard_fin1]
    have hw_le : ∑ v : Fin 1 → F, w v ≤ q ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ) := by
      simpa [one_mul, h1, Real.rpow_two, S] using hcs_w
    calc
      (∑ v : Fin 1 → F, w v) ^ 2 ≤ (q ^ (1 / 2 : ℝ) * S ^ (1 / 2 : ℝ)) ^ 2 :=
        pow_le_pow_left₀ (Finset.sum_nonneg fun v _ ↦ hw v) hw_le 2
      _ = (q ^ (1 / 2 : ℝ)) ^ 2 * (S ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
      _ = q * S := by
        rw [← Real.rpow_two, ← Real.rpow_two,
          rpow_inv_cancel hq_pos.le (by norm_num), rpow_inv_cancel hS_nn (by norm_num)]
  change ∑ η : (Fin 1 → F) × F, mult η ^ 2 ≤ 2 * (q * S)
  linarith

/-- Planar ($d = 2$, $m = 1$) Córdoba $L^2$ Kakeya estimate: $K_{F, 2}(2 \to 2) \le \sqrt{2}$ for
every finite field $F$. -/
theorem kakeyaBestConst_planar_two_le (F : Type*) [Field F] [Fintype F] :
    kakeyaBestConst F 1 2 2 ≤ Real.sqrt 2 := by
  classical
  have h2_ne0 : (2 : ℝ≥0∞) ≠ 0 := by norm_num
  have h2_netop : (2 : ℝ≥0∞) ≠ ∞ := by norm_num
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  rw [kakeyaBestConst_le_iff h12 h12 (Real.sqrt_nonneg 2)]
  intro h
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set q : ℝ := (Fintype.card F : ℝ)
  set w : (Fin 1 → F) → ℝ := kakeyaMaximal h
  set S : ℝ := ∑ v : Fin 1 → F, w v ^ 2
  have hw_nn : ∀ v, 0 ≤ w v := kakeyaMaximal_nonneg h
  have hS_nn : 0 ≤ S := Finset.sum_nonneg fun v _ ↦ sq_nonneg (w v)
  have hdir_sq : kakeyaDirLpNorm 2 (kakeyaMaximal h) ^ 2 = q⁻¹ * S := by
    have hr := kakeyaDirLpNorm_rpow h2_ne0 h2_netop (kakeyaMaximal h)
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, Real.rpow_two, Nat.cast_one, Real.rpow_neg_one] at hr
    simpa [q, S, w, Real.rpow_two, abs_of_nonneg (hw_nn _)] using hr
  have hdom_sq : kakeyaDomLpNorm 2 h ^ 2 = ∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2 := by
    rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top h2_ne0 h2_netop]
    have h2 : (2 : ℝ≥0∞).toReal = 2 := by norm_num
    rw [h2, ffLpNorm_two_sq]
  have hmain_sq : q⁻¹ * S ≤ 2 * ∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2 := by
    rcases eq_or_lt_of_le hS_nn with hS0 | hS_pos
    · rw [← hS0, mul_zero]
      exact mul_nonneg zero_le_two (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    choose z₀ hz₀ using fun v : Fin 1 → F ↦ exists_sum_norm_eq_kakeyaMaximal h v
    let mult : (Fin 1 → F) × F → ℝ := fun η ↦
      ∑ v : Fin 1 → F, if η ∈ kakeyaLine (z₀ v) v then w v else 0
    have hS_eq : S = ∑ η : (Fin 1 → F) × F, ‖h η‖ * mult η := by
      calc
        S = ∑ v : Fin 1 → F, w v * ∑ η ∈ kakeyaLine (z₀ v) v, ‖h η‖ := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [sq]; congr 1; rw [sum_kakeyaLine, hz₀ v]
        _ = ∑ v : Fin 1 → F, ∑ η : (Fin 1 → F) × F,
              if η ∈ kakeyaLine (z₀ v) v then ‖h η‖ * w v else 0 := by
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            rw [Finset.mul_sum, ← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
            exact Finset.sum_congr rfl fun η _ ↦ mul_comm _ _
        _ = ∑ η : (Fin 1 → F) × F, ∑ v : Fin 1 → F,
              if η ∈ kakeyaLine (z₀ v) v then ‖h η‖ * w v else 0 := Finset.sum_comm
        _ = ∑ η : (Fin 1 → F) × F, ‖h η‖ * mult η := by
            refine Finset.sum_congr rfl fun η _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun v _ ↦ ?_
            split_ifs <;> simp
    have hmult_nn : ∀ η : (Fin 1 → F) × F, 0 ≤ mult η := fun η ↦
      Finset.sum_nonneg fun v _ ↦ by
        by_cases hmem : η ∈ kakeyaLine (z₀ v) v
        · simp [hmem, hw_nn v]
        · simp [hmem]
    have hcs := Real.inner_le_Lp_mul_Lq_of_nonneg Finset.univ Real.HolderConjugate.two_two
      (fun η _ ↦ norm_nonneg (h η)) (fun η _ ↦ hmult_nn η)
    have hmul_le : S ≤
        (∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) ^ (1 / 2 : ℝ) *
          (∑ η : (Fin 1 → F) × F, mult η ^ 2) ^ (1 / 2 : ℝ) := by
      simpa [hS_eq, Real.rpow_two] using hcs
    have hcs_sq : S ^ 2 ≤
        (∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) * ∑ η : (Fin 1 → F) × F, mult η ^ 2 := by
      calc
        S ^ 2 ≤ ((∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) ^ (1 / 2 : ℝ) *
              (∑ η : (Fin 1 → F) × F, mult η ^ 2) ^ (1 / 2 : ℝ)) ^ 2 :=
            pow_le_pow_left₀ hS_nn hmul_le 2
        _ = ((∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) ^ (1 / 2 : ℝ)) ^ 2 *
              ((∑ η : (Fin 1 → F) × F, mult η ^ 2) ^ (1 / 2 : ℝ)) ^ 2 := mul_pow _ _ _
        _ = (∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) * ∑ η : (Fin 1 → F) × F, mult η ^ 2 := by
            rw [← Real.rpow_two, ← Real.rpow_two,
              rpow_inv_cancel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num),
              rpow_inv_cancel (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by norm_num)]
    have hS_sq_le : S ^ 2 ≤ (∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) * (2 * (q * S)) :=
      hcs_sq.trans (mul_le_mul_of_nonneg_left (sum_sq_kakeyaLine_mult_le z₀ hw_nn)
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
    have hcancel : S ≤ 2 * q * ∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2 :=
      le_of_mul_le_mul_right (by linarith [hS_sq_le] : S * S ≤ _) hS_pos
    calc
      q⁻¹ * S ≤ q⁻¹ * (2 * q * ∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcancel (inv_nonneg.mpr hq_pos.le)
      _ = 2 * ∑ η : (Fin 1 → F) × F, ‖h η‖ ^ 2 := by
        rw [← mul_assoc, mul_left_comm q⁻¹ 2 q, inv_mul_cancel₀ hq_pos.ne']; ring
  have hsq : kakeyaDirLpNorm 2 (kakeyaMaximal h) ^ 2 ≤
      (Real.sqrt 2 * kakeyaDomLpNorm 2 h) ^ 2 := by
    rw [hdir_sq, mul_pow, Real.sq_sqrt zero_le_two, hdom_sq]
    exact hmain_sq
  nlinarith [kakeyaDirLpNorm_nonneg 2 (kakeyaMaximal h),
    mul_nonneg (Real.sqrt_nonneg 2) (kakeyaDomLpNorm_nonneg 2 h)]

/-- Volume sharpness lower bound obtained by testing the constant function
$\mathbf{1}_{F^m \times F}$: $K_{F, m + 1}(p \to r) \ge |F|^{1 - (m + 1)/p}$ for all
$1 \le p, r \le \infty$. -/
theorem kakeyaBestConst_ge_const_one (F : Type*) [Ring F] [Fintype F] (m : ℕ) {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (Fintype.card F : ℝ) ^ (1 - ((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal) ≤ kakeyaBestConst F m p r := by
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set q : ℝ := (Fintype.card F : ℝ)
  let h1 : (Fin m → F) × F → ℂ := fun _ ↦ 1
  have hmax_val : ∀ v : Fin m → F, kakeyaMaximal h1 v = q := fun v ↦
    le_antisymm
      (by
        obtain ⟨z₀, hz₀⟩ := exists_sum_norm_eq_kakeyaMaximal h1 v
        simpa [h1, q] using hz₀.symm.le)
      (by simpa [h1, q] using sum_norm_le_kakeyaMaximal h1 0 v)
  have hdir : q ≤ kakeyaDirLpNorm r (kakeyaMaximal h1) := by
    by_cases hrtop : r = ∞
    · rw [hrtop, ← abs_of_nonneg hq_pos.le, ← hmax_val 0]
      exact abs_le_kakeyaDirLpNorm_top (kakeyaMaximal h1) 0
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop]
    have hcard_vec : (Finset.univ : Finset (Fin m → F)).card = Fintype.card F ^ m := by
      simp [Fintype.card_fin]
    have hsum : ∑ v : Fin m → F, |kakeyaMaximal h1 v| ^ r.toReal = q ^ m * q ^ r.toReal := by
      simp [hmax_val, abs_of_nonneg hq_pos.le, hcard_vec, q]
    rw [hsum, ← mul_assoc, ← Real.rpow_natCast q m, ← Real.rpow_add hq_pos, neg_add_cancel,
      Real.rpow_zero, one_mul, one_div, ← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hrpos.ne',
      Real.rpow_one]
  have hdom : kakeyaDomLpNorm p h1 = q ^ (((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal) := by
    by_cases hptop : p = ∞
    · rw [hptop, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, Real.rpow_zero]
      exact le_antisymm
        (kakeyaDomLpNorm_top_le zero_le_one fun η ↦ by simp [h1])
        (by simpa [h1] using norm_le_kakeyaDomLpNorm_top h1 0)
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop, ffLpNorm_def, ENNReal.toReal_inv]
    have hcard_amb : Fintype.card ((Fin m → F) × F) = Fintype.card F ^ (m + 1) := by
      simp [Fintype.card_prod, Fintype.card_fin, pow_succ]
    simp only [h1, norm_one, Real.one_rpow, Finset.sum_const, Finset.card_univ, hcard_amb,
      nsmul_eq_mul, mul_one, Nat.cast_pow]
    rw [← Real.rpow_natCast q (m + 1), ← Real.rpow_mul hq_pos.le, one_div]
  have hdom_pos : 0 < kakeyaDomLpNorm p h1 := by
    rw [hdom]; exact Real.rpow_pos_of_pos hq_pos _
  have hbound := kakeyaDirLpNorm_kakeyaMaximal_le hp hr h1
  rw [hdom] at hdom_pos hbound
  have hdiv : q / q ^ (((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal) ≤ kakeyaBestConst F m p r :=
    (div_le_iff₀ hdom_pos).mpr (hdir.trans hbound)
  have hexp : q / q ^ (((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal) =
      q ^ (1 - ((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le]
    conv_lhs => arg 1; rw [← Real.rpow_one q]
    rw [← Real.rpow_add hq_pos, sub_eq_add_neg]
  exact hexp ▸ hdiv

/-- Single-line sharpness lower bound obtained by testing $\mathbf{1}_{\ell(0, 0)}$:
$K_{F, m + 1}(p \to r) \ge |F|^{1 - 1/p - m/r}$ for all $1 \le p, r \le \infty$. -/
theorem kakeyaBestConst_ge_single_line (F : Type*) [Ring F] [Fintype F] (m : ℕ) {p r : ℝ≥0∞}
    (hp : 1 ≤ p) (hr : 1 ≤ r) :
    (Fintype.card F : ℝ) ^ (1 - (p⁻¹).toReal - (m : ℝ) * (r⁻¹).toReal) ≤
      kakeyaBestConst F m p r := by
  classical
  have hq_pos : (0 : ℝ) < Fintype.card F := Nat.cast_pos.mpr Fintype.card_pos
  set q : ℝ := (Fintype.card F : ℝ)
  let hL : (Fin m → F) × F → ℂ := fun η ↦ if η.1 = 0 then 1 else 0
  have hmax0 : q ≤ kakeyaMaximal hL 0 := by
    simpa [hL, q] using sum_norm_le_kakeyaMaximal hL 0 (0 : Fin m → F)
  have hdir : q ^ (1 - (m : ℝ) * (r⁻¹).toReal) ≤ kakeyaDirLpNorm r (kakeyaMaximal hL) := by
    by_cases hrtop : r = ∞
    · rw [hrtop, ENNReal.inv_top, ENNReal.toReal_zero, mul_zero, sub_zero, Real.rpow_one]
      exact hmax0.trans ((le_abs_self _).trans (abs_le_kakeyaDirLpNorm_top (kakeyaMaximal hL) 0))
    have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
    have hrpos : 0 < r.toReal := ENNReal.toReal_pos hr0 hrtop
    rw [kakeyaDirLpNorm_of_ne_zero_of_ne_top hr0 hrtop, ENNReal.toReal_inv]
    have hsingle : q ^ r.toReal ≤ ∑ v : Fin m → F, |kakeyaMaximal hL v| ^ r.toReal := by
      calc
        q ^ r.toReal ≤ |kakeyaMaximal hL 0| ^ r.toReal :=
          Real.rpow_le_rpow hq_pos.le (hmax0.trans (le_abs_self _)) hrpos.le
        _ ≤ ∑ v : Fin m → F, |kakeyaMaximal hL v| ^ r.toReal :=
          Finset.single_le_sum (fun v _ ↦ Real.rpow_nonneg (abs_nonneg _) _) (Finset.mem_univ 0)
    have hmul : q ^ (-(m : ℝ) + r.toReal) ≤
        q ^ (-(m : ℝ)) * ∑ v : Fin m → F, |kakeyaMaximal hL v| ^ r.toReal := by
      rw [Real.rpow_add hq_pos]
      exact mul_le_mul_of_nonneg_left hsingle (Real.rpow_nonneg hq_pos.le _)
    calc
      q ^ (1 - (m : ℝ) * r.toReal⁻¹)
        = (q ^ (-(m : ℝ) + r.toReal)) ^ (1 / r.toReal) := by
          rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp; ring
      _ ≤ (q ^ (-(m : ℝ)) * ∑ v : Fin m → F, |kakeyaMaximal hL v| ^ r.toReal) ^ (1 / r.toReal) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hq_pos.le _) hmul (by positivity)
  have hdom : kakeyaDomLpNorm p hL = q ^ (p⁻¹).toReal := by
    by_cases hptop : p = ∞
    · rw [hptop, ENNReal.inv_top, ENNReal.toReal_zero, Real.rpow_zero]
      exact le_antisymm
        (kakeyaDomLpNorm_top_le zero_le_one fun η ↦ by dsimp [hL]; split_ifs <;> norm_num)
        (by simpa [hL] using norm_le_kakeyaDomLpNorm_top hL (0, 0))
    have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
    have hppos : 0 < p.toReal := ENNReal.toReal_pos hp0 hptop
    rw [kakeyaDomLpNorm_of_ne_zero_of_ne_top hp0 hptop, ffLpNorm_def, ENNReal.toReal_inv]
    have hsum : ∑ η : (Fin m → F) × F, ‖hL η‖ ^ p.toReal = q := by
      rw [Fintype.sum_prod_type]
      have hinner : ∀ u : Fin m → F,
          ∑ _t : F, ‖hL (u, _t)‖ ^ p.toReal = if u = 0 then q else 0 := fun u ↦ by
        by_cases hu : u = 0 <;> simp [hL, hu, q, Real.zero_rpow hppos.ne']
      simp_rw [hinner]
      simp
    rw [hsum, one_div]
  have hdom_pos : 0 < kakeyaDomLpNorm p hL := by
    rw [hdom]; exact Real.rpow_pos_of_pos hq_pos _
  have hbound := kakeyaDirLpNorm_kakeyaMaximal_le hp hr hL
  rw [hdom] at hdom_pos hbound
  have hdiv : q ^ (1 - (m : ℝ) * (r⁻¹).toReal) / q ^ (p⁻¹).toReal ≤ kakeyaBestConst F m p r :=
    (div_le_iff₀ hdom_pos).mpr (hdir.trans hbound)
  rwa [div_eq_mul_inv, ← Real.rpow_neg hq_pos.le, ← Real.rpow_add hq_pos,
    show 1 - (m : ℝ) * (r⁻¹).toReal + -(p⁻¹).toReal =
      1 - (p⁻¹).toReal - (m : ℝ) * (r⁻¹).toReal by ring] at hdiv

/-- Prime-field unboundedness obstruction for $p > m + 1$: whenever $p < \infty$, $p > m + 1$,
and $1 \le r \le \infty$, the constants $K_{\mathbb{F}_q, m + 1}(p \to r)$ are unbounded as
$q \to \infty$ along primes. -/
theorem not_bddAbove_kakeyaBestConst_of_gt_dim (m : ℕ) {p r : ℝ≥0∞} (hr : 1 ≤ r)
    (hptop : p ≠ ∞) (hp_gt : (m + 1 : ℝ) < p.toReal) :
    ∀ C : ℝ, ∃ q : ℕ, ∃ _ : Fact (Nat.Prime q), C < kakeyaBestConst (ZMod q) m p r := by
  have hp_gt1 : 1 < p.toReal := lt_of_le_of_lt (by exact_mod_cast Nat.succ_pos m) hp_gt
  have hp1 : 1 ≤ p := by
    rw [← ENNReal.ofReal_toReal hptop]
    exact ENNReal.one_le_ofReal.mpr hp_gt1.le
  have hα : 0 < 1 - ((m + 1 : ℕ) : ℝ) * (p⁻¹).toReal := by
    rw [ENNReal.toReal_inv, sub_pos]
    have hmul := mul_lt_mul_of_pos_right (by exact_mod_cast hp_gt : ((m + 1 : ℕ) : ℝ) < p.toReal)
      (inv_pos.mpr (zero_lt_one.trans hp_gt1))
    rwa [mul_inv_cancel₀ (zero_lt_one.trans hp_gt1).ne'] at hmul
  intro C
  obtain ⟨q, hq_prime, hqC⟩ := exists_prime_pow_gt hα C
  let _ : Fact (Nat.Prime q) := ⟨hq_prime⟩
  refine ⟨q, ⟨hq_prime⟩, hqC.trans_le ?_⟩
  simpa [ZMod.card] using kakeyaBestConst_ge_const_one (ZMod q) m hp1 hr

/-- Prime-field unboundedness obstruction for $r > m p'$: whenever $m \ge 1$, $1 < p$, $r < \infty$,
and $r > m / (1 - 1/p)$, the constants $K_{\mathbb{F}_q, m + 1}(p \to r)$ are unbounded as
$q \to \infty$ along primes. -/
theorem not_bddAbove_kakeyaBestConst_of_gt_line_exp {m : ℕ} (hm : 1 ≤ m) {p r : ℝ≥0∞}
    (hp : 1 < p) (hrtop : r ≠ ∞) (hr_gt : (m : ℝ) * (1 - (p⁻¹).toReal)⁻¹ < r.toReal) :
    ∀ C : ℝ, ∃ q : ℕ, ∃ _ : Fact (Nat.Prime q), C < kakeyaBestConst (ZMod q) m p r := by
  have hp_inv_lt1 : (p⁻¹).toReal < 1 := by
    have hinv : p⁻¹ < 1 := ENNReal.inv_lt_one.mpr hp
    simpa using ENNReal.toReal_strict_mono ENNReal.one_ne_top hinv
  have h1mp_pos : 0 < 1 - (p⁻¹).toReal := sub_pos.mpr hp_inv_lt1
  have h1mp_le1 : 1 - (p⁻¹).toReal ≤ 1 := by linarith [ENNReal.toReal_nonneg (a := p⁻¹)]
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hr_gt1 : 1 < r.toReal := by
    have h1 : 1 ≤ (1 - (p⁻¹).toReal)⁻¹ := (one_le_inv₀ h1mp_pos).mpr h1mp_le1
    have h2 : 1 ≤ (m : ℝ) * (1 - (p⁻¹).toReal)⁻¹ := by nlinarith
    exact h2.trans_lt hr_gt
  have hr1 : 1 ≤ r := by
    rw [← ENNReal.ofReal_toReal hrtop]
    exact ENNReal.one_le_ofReal.mpr hr_gt1.le
  have hrpos : 0 < r.toReal := zero_lt_one.trans hr_gt1
  have hα : 0 < 1 - (p⁻¹).toReal - (m : ℝ) * (r⁻¹).toReal := by
    have hmul : (m : ℝ) < (1 - (p⁻¹).toReal) * r.toReal :=
      by simpa [mul_comm] using (mul_inv_lt_iff₀ h1mp_pos).mp hr_gt
    have hdiv : (m : ℝ) * (r.toReal)⁻¹ < 1 - (p⁻¹).toReal := (mul_inv_lt_iff₀ hrpos).mpr hmul
    rw [ENNReal.toReal_inv (a := r)]
    linarith
  intro C
  obtain ⟨q, hq_prime, hqC⟩ := exists_prime_pow_gt hα C
  let _ : Fact (Nat.Prime q) := ⟨hq_prime⟩
  refine ⟨q, ⟨hq_prime⟩, hqC.trans_le ?_⟩
  simpa [ZMod.card] using kakeyaBestConst_ge_single_line (ZMod q) m hp.le hr1

end ElementaryAndSharpness

/-! ### 5. Non-Degeneracy Witnesses over `ZMod 3` -/

section Witnesses

/-- Active witness over $\mathbb{F}_3$ for the planar $d = 2$ Kakeya best constant:
$1 \le K_{\mathbb{F}_3, 2}(2 \to 2) \le \sqrt{2}$. -/
theorem kakeyaBestConst_zmod3_planar :
    1 ≤ kakeyaBestConst (ZMod 3) 1 2 2 ∧ kakeyaBestConst (ZMod 3) 1 2 2 ≤ Real.sqrt 2 := by
  have h12 : (1 : ℝ≥0∞) ≤ 2 := by norm_num
  have hlow := kakeyaBestConst_ge_const_one (ZMod 3) 1 (p := 2) (r := 2) h12 h12
  have hexp : 1 - ((1 + 1 : ℕ) : ℝ) * ((2 : ℝ≥0∞)⁻¹).toReal = 0 := by
    rw [ENNReal.toReal_inv]; norm_num
  rw [hexp, Real.rpow_zero] at hlow
  exact ⟨hlow, kakeyaBestConst_planar_two_le (ZMod 3)⟩

end Witnesses

end FiniteFieldRestriction
