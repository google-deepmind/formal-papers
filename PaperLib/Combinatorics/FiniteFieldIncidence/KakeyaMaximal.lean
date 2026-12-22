module

public import PaperLib.Analysis.Interpolation.FiniteLp
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.Combinatorics.FiniteFieldIncidence.Kakeya.HasseFiltration
import Mathlib.Algebra.Field.ULift
import Mathlib.Algebra.Field.ZMod
import Mathlib.LinearAlgebra.Projectivization.Cardinality
import Mathlib.Tactic.Positivity

/-!
# Finite Field Kakeya Maximal Operator, Planar $L^2$ Bound, and Ellenberg–Oberlin–Tao Theorem

This module defines affine lines in `Fin d → F` indexed by projective directions
`Projectivization F (Fin d → F)` over a finite field `F`, defines the discrete Kakeya maximal
operator `FiniteFieldIncidence.kakeyaMaximal`, develops its basic API, and proves unconditionally
under standard Lean axioms:
- the `d = 1` bound (`kakeyaMaximal_one_bound`),
- the planar `d = 2` $\ell^2$ bound via $T T^* = (q - 1) I + J$
  (`planar_kakeyaMaximal_l2_bound`),
- the exponent-sharpness counterexample refuting any exponent strictly smaller than `(d - 1) / d`
  (`not_exists_const_kakeyaMaximal_lt_exponent`), and
- the general-dimension Ellenberg–Oberlin–Tao (2010) Kakeya maximal inequality
  (`ellenberg_oberlin_tao_kakeya_maximal`) together with its Kakeya-set cardinality corollary
  (`exists_const_card_kakeyaSet_ge`).

## Main declarations

- `FiniteFieldIncidence.vecAffineLine`, `FiniteFieldIncidence.vecAffineLine_def`,
  `FiniteFieldIncidence.mem_vecAffineLine_iff`, `FiniteFieldIncidence.card_vecAffineLine`,
  `FiniteFieldIncidence.vecAffineLine_smul_unit`: affine lines in `Fin d → F` and their basic API.
- `FiniteFieldIncidence.vecAffineLineOfDir`, `FiniteFieldIncidence.vecAffineLineOfDir_def`,
  `FiniteFieldIncidence.vecAffineLineOfDir_mk`,
  `FiniteFieldIncidence.card_vecAffineLineOfDir`,
  `FiniteFieldIncidence.card_inter_vecAffineLineOfDir_le_one`: direction-indexed affine lines and
  the intersection bound for distinct projective directions.
- `FiniteFieldIncidence.kakeyaMaximal`, `FiniteFieldIncidence.kakeyaMaximal_def`,
  `FiniteFieldIncidence.kakeyaMaximal_nonneg`, `FiniteFieldIncidence.kakeyaMaximal_abs`,
  `FiniteFieldIncidence.sum_vecAffineLineOfDir_le_kakeyaMaximal`,
  `FiniteFieldIncidence.exists_vecAffineLineOfDir_eq_kakeyaMaximal`,
  `FiniteFieldIncidence.kakeyaMaximal_le_sum`,
  `FiniteFieldIncidence.kakeyaMaximal_le_card_mul_sup`,
  `FiniteFieldIncidence.kakeyaMaximal_delta_zero`: finite-field Kakeya maximal operator and API.
- `FiniteFieldIncidence.kakeyaMaximal_one_bound`: unconditional `d = 1` bound under standard
  Lean axioms.
- `FiniteFieldIncidence.planar_kakeyaMaximal_l2_bound`: unconditional planar `d = 2` $\ell^2$
  bound (`‖M f‖_2 ≤ √2 |F|^(1/2) ‖f‖_2`) under standard Lean axioms.
- `FiniteFieldIncidence.not_exists_const_kakeyaMaximal_lt_exponent`: unconditional sharpness
  counterexample for any exponent `α < (d - 1) / d` under standard Lean axioms.
- `FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal`: Kakeya maximal inequality of
  Ellenberg, Oberlin, and Tao (*Mathematika* 56 (2010), no. 1, 1–25, Theorem 1.3), proved under
  standard Lean axioms.
- `FiniteFieldIncidence.exists_const_card_kakeyaSet_ge`: Kakeya-set cardinality lower bound
  deduced from `FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal` under standard Lean
  axioms.

## References

* Thang Pham, Andrea Pinamonti, Dung The Tran, Boqing Xue, *Horizontal Kakeya maximal operators
  in finite Heisenberg groups: Exact exponents and applications*, arXiv:2603.02111 (2026)
  (source licensed under CC BY 4.0).
-/

public section

namespace FiniteFieldIncidence

open MeasureTheory
open scoped ENNReal LinearAlgebra.Projectivization

universe u

/-! ### 1. Affine lines and projective directions in `Fin d → F` -/

section AffineLines

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- The affine line in `Fin d → F` through `p` with direction vector `v`. -/
noncomputable def vecAffineLine (p v : Fin d → F) : Finset (Fin d → F) := by
  classical
  exact Finset.univ.image (fun s : F ↦ p + s • v)

/-- Membership characterization for `FiniteFieldIncidence.vecAffineLine`. -/
@[simp]
theorem mem_vecAffineLine_iff {p v x : Fin d → F} :
    x ∈ vecAffineLine p v ↔ ∃ s : F, p + s • v = x := by
  rw [vecAffineLine]
  simp only [Finset.mem_image, Finset.mem_univ, true_and]

/-- Definitional characterization of `FiniteFieldIncidence.vecAffineLine`. -/
theorem vecAffineLine_def [DecidableEq (Fin d → F)] (p v : Fin d → F) :
    vecAffineLine p v = Finset.univ.image (fun s : F ↦ p + s • v) := by
  ext x
  simp only [mem_vecAffineLine_iff, Finset.mem_image, Finset.mem_univ, true_and]

/-- Every affine line with a nonzero direction vector has cardinality `Fintype.card F`. -/
theorem card_vecAffineLine {p v : Fin d → F} (hv : v ≠ 0) :
    (vecAffineLine p v).card = Fintype.card F := by
  classical
  rw [vecAffineLine_def, Finset.card_image_of_injective, Finset.card_univ]
  intro s₁ s₂ h
  have hsub : (s₁ - s₂) • v = 0 := by
    rw [sub_smul, sub_eq_zero]
    exact add_left_cancel h
  exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)

/-- Scaling the direction vector of an affine line by a unit leaves the line unchanged. -/
@[simp]
theorem vecAffineLine_smul_unit (u : Fˣ) (p v : Fin d → F) :
    vecAffineLine p (u • v) = vecAffineLine p v := by
  classical
  ext x
  simp only [mem_vecAffineLine_iff]
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s * (u : F), by simp [Units.smul_def, mul_smul]⟩
  · rintro ⟨s, rfl⟩
    refine ⟨s * ((u⁻¹ : Fˣ) : F), ?_⟩
    simp [Units.smul_def, mul_smul]

/-- The affine line in `Fin d → F` passing through `p` with projective direction `ω`. -/
noncomputable def vecAffineLineOfDir (p : Fin d → F) (ω : Projectivization F (Fin d → F)) :
    Finset (Fin d → F) :=
  vecAffineLine p ω.rep

/-- Definitional characterization of `FiniteFieldIncidence.vecAffineLineOfDir`. -/
theorem vecAffineLineOfDir_def (p : Fin d → F) (ω : Projectivization F (Fin d → F)) :
    vecAffineLineOfDir p ω = vecAffineLine p ω.rep := by
  rw [vecAffineLineOfDir]

/-- Evaluating `vecAffineLineOfDir` at `Projectivization.mk F v hv` yields `vecAffineLine p v`. -/
@[simp]
theorem vecAffineLineOfDir_mk (p v : Fin d → F) (hv : v ≠ 0) :
    vecAffineLineOfDir p (Projectivization.mk F v hv) = vecAffineLine p v := by
  obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv
  rw [vecAffineLineOfDir_def, ← ha, vecAffineLine_smul_unit]

/-- Every direction-indexed affine line has cardinality `Fintype.card F`. -/
@[simp]
theorem card_vecAffineLineOfDir (p : Fin d → F) (ω : Projectivization F (Fin d → F)) :
    (vecAffineLineOfDir p ω).card = Fintype.card F :=
  card_vecAffineLine ω.rep_ne_zero

/-- Two affine lines with distinct projective directions intersect in at most one point. -/
theorem card_inter_vecAffineLineOfDir_le_one [DecidableEq (Fin d → F)]
    {p₁ p₂ : Fin d → F} {ω₁ ω₂ : Projectivization F (Fin d → F)} (hω : ω₁ ≠ ω₂) :
    (vecAffineLineOfDir p₁ ω₁ ∩ vecAffineLineOfDir p₂ ω₂).card ≤ 1 := by
  refine Finset.card_le_one.2 fun x hx y hy ↦ ?_
  by_contra hxy
  rw [Finset.mem_inter, vecAffineLineOfDir_def, mem_vecAffineLine_iff,
    vecAffineLineOfDir_def, mem_vecAffineLine_iff] at hx hy
  rcases hx with ⟨⟨s₁, hs₁⟩, ⟨s₂, hs₂⟩⟩
  rcases hy with ⟨⟨t₁, ht₁⟩, ⟨t₂, ht₂⟩⟩
  have hdiff₁ : y - x = (t₁ - s₁) • ω₁.rep := by
    rw [← ht₁, ← hs₁, sub_smul]
    abel
  have hdiff₂ : y - x = (t₂ - s₂) • ω₂.rep := by
    rw [← ht₂, ← hs₂, sub_smul]
    abel
  have hneq : y - x ≠ 0 := sub_ne_zero.mpr (Ne.symm hxy)
  have ht₁_ne : t₁ - s₁ ≠ 0 := by
    intro h0
    apply hneq
    rw [hdiff₁, h0, zero_smul]
  have heq_smul : ((t₂ - s₂) / (t₁ - s₁)) • ω₂.rep = ω₁.rep := by
    rw [div_eq_mul_inv, mul_comm, mul_smul, ← hdiff₂, hdiff₁, smul_smul, inv_mul_cancel₀ ht₁_ne,
      one_smul]
  have hmk : Projectivization.mk F ω₁.rep ω₁.rep_ne_zero =
      Projectivization.mk F ω₂.rep ω₂.rep_ne_zero :=
    (Projectivization.mk_eq_mk_iff' F ω₁.rep ω₂.rep ω₁.rep_ne_zero ω₂.rep_ne_zero).2
      ⟨(t₂ - s₂) / (t₁ - s₁), heq_smul⟩
  rw [Projectivization.mk_rep, Projectivization.mk_rep] at hmk
  exact hω hmk

end AffineLines

/-! ### 2. The finite-field Kakeya maximal operator and basic API -/

section MaximalOperator

variable {F : Type*} [Field F] [Fintype F] {d : ℕ}

/-- The finite-field Kakeya maximal operator on `Fin d → F`, returning for each projective
direction `ω` the maximum of `∑ z ∈ ℓ, |f z|` over all affine lines `ℓ` of direction `ω`. -/
noncomputable def kakeyaMaximal (f : (Fin d → F) → ℝ)
    (ω : Projectivization F (Fin d → F)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty
    (fun p : Fin d → F ↦ ∑ z ∈ vecAffineLineOfDir p ω, |f z|)

/-- Definitional characterization of `FiniteFieldIncidence.kakeyaMaximal`. -/
theorem kakeyaMaximal_def (f : (Fin d → F) → ℝ) (ω : Projectivization F (Fin d → F)) :
    kakeyaMaximal f ω =
      Finset.univ.sup' Finset.univ_nonempty
        (fun p : Fin d → F ↦ ∑ z ∈ vecAffineLineOfDir p ω, |f z|) := by
  rw [kakeyaMaximal]

/-- Every line sum `∑ z ∈ vecAffineLineOfDir p ω, |f z|` is at most `kakeyaMaximal f ω`. -/
theorem sum_vecAffineLineOfDir_le_kakeyaMaximal (f : (Fin d → F) → ℝ) (p : Fin d → F)
    (ω : Projectivization F (Fin d → F)) :
    ∑ z ∈ vecAffineLineOfDir p ω, |f z| ≤ kakeyaMaximal f ω := by
  rw [kakeyaMaximal_def]
  exact Finset.le_sup' (fun q : Fin d → F ↦ ∑ z ∈ vecAffineLineOfDir q ω, |f z|)
    (Finset.mem_univ p)

/-- The finite-field Kakeya maximal operator is always nonnegative. -/
@[simp]
theorem kakeyaMaximal_nonneg (f : (Fin d → F) → ℝ) (ω : Projectivization F (Fin d → F)) :
    0 ≤ kakeyaMaximal f ω := by
  have hsum : 0 ≤ ∑ z ∈ vecAffineLineOfDir (0 : Fin d → F) ω, |f z| :=
    Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  exact hsum.trans (sum_vecAffineLineOfDir_le_kakeyaMaximal f 0 ω)

/-- Taking pointwise absolute values does not change `FiniteFieldIncidence.kakeyaMaximal`. -/
@[simp]
theorem kakeyaMaximal_abs (f : (Fin d → F) → ℝ) (ω : Projectivization F (Fin d → F)) :
    kakeyaMaximal (fun z ↦ |f z|) ω = kakeyaMaximal f ω := by
  simp only [kakeyaMaximal_def, abs_abs]

/-- For each direction `ω`, there exists a base point `p` attaining `kakeyaMaximal f ω`. -/
theorem exists_vecAffineLineOfDir_eq_kakeyaMaximal (f : (Fin d → F) → ℝ)
    (ω : Projectivization F (Fin d → F)) :
    ∃ p : Fin d → F, kakeyaMaximal f ω = ∑ z ∈ vecAffineLineOfDir p ω, |f z| := by
  rw [kakeyaMaximal_def]
  obtain ⟨p, -, hp⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun q : Fin d → F ↦ ∑ z ∈ vecAffineLineOfDir q ω, |f z|)
  exact ⟨p, hp⟩

/-- The Kakeya maximal operator is bounded pointwise by the total `ℓ^1` sum `∑ z, |f z|`. -/
theorem kakeyaMaximal_le_sum (f : (Fin d → F) → ℝ) (ω : Projectivization F (Fin d → F)) :
    kakeyaMaximal f ω ≤ ∑ z : Fin d → F, |f z| := by
  rw [kakeyaMaximal_def]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦ abs_nonneg _

/-- Pointwise `ℓ^∞` bound: `kakeyaMaximal f ω ≤ |F| * sup_z |f z|`. -/
theorem kakeyaMaximal_le_card_mul_sup (f : (Fin d → F) → ℝ)
    (ω : Projectivization F (Fin d → F)) :
    kakeyaMaximal f ω ≤
      (Fintype.card F : ℝ) *
        Finset.univ.sup' Finset.univ_nonempty (fun z : Fin d → F ↦ |f z|) := by
  rw [kakeyaMaximal_def]
  refine Finset.sup'_le _ _ fun p _ ↦ ?_
  have hle :
      ∑ z ∈ vecAffineLineOfDir p ω, |f z| ≤
        ∑ _z ∈ vecAffineLineOfDir p ω,
          Finset.univ.sup' Finset.univ_nonempty (fun z : Fin d → F ↦ |f z|) :=
    Finset.sum_le_sum fun z _ ↦
      Finset.le_sup' (fun w : Fin d → F ↦ |f w|) (Finset.mem_univ z)
  refine hle.trans_eq ?_
  rw [Finset.sum_const, card_vecAffineLineOfDir, nsmul_eq_mul]

/-- The Kakeya maximal operator of the Dirac delta `1_{0}` equals `1` in every direction. -/
theorem kakeyaMaximal_delta_zero [DecidableEq (Fin d → F)]
    (ω : Projectivization F (Fin d → F)) :
    kakeyaMaximal (fun z : Fin d → F ↦ if z = 0 then (1 : ℝ) else 0) ω = 1 := by
  let f : (Fin d → F) → ℝ := fun z ↦ if z = 0 then 1 else 0
  have hf_sum : ∀ p : Fin d → F,
      ∑ z ∈ vecAffineLineOfDir p ω, |f z| =
        if (0 : Fin d → F) ∈ vecAffineLineOfDir p ω then 1 else 0 := by
    intro p
    have hcongr : ∑ z ∈ vecAffineLineOfDir p ω, |f z| =
        ∑ z ∈ vecAffineLineOfDir p ω, if z = 0 then (1 : ℝ) else 0 := by
      refine Finset.sum_congr rfl fun z _ ↦ ?_
      dsimp [f]
      by_cases hz : z = 0
      · simp [hz]
      · simp [hz]
    rw [hcongr, Finset.sum_ite_eq']
  refine le_antisymm ?_ ?_
  · rw [kakeyaMaximal_def]
    refine Finset.sup'_le _ _ fun p _ ↦ ?_
    rw [hf_sum p]
    by_cases hmem : (0 : Fin d → F) ∈ vecAffineLineOfDir p ω
    · simp [hmem]
    · simp [hmem]
  · have h0 : (0 : Fin d → F) ∈ vecAffineLineOfDir (0 : Fin d → F) ω := by
      rw [vecAffineLineOfDir_def, mem_vecAffineLine_iff]
      exact ⟨0, by simp⟩
    have h1 : (1 : ℝ) = ∑ z ∈ vecAffineLineOfDir (0 : Fin d → F) ω, |f z| := by
      rw [hf_sum 0, ite_eq_left_iff.mpr fun h ↦ absurd h0 h]
    calc (1 : ℝ) = ∑ z ∈ vecAffineLineOfDir (0 : Fin d → F) ω, |f z| := h1
      _ ≤ kakeyaMaximal f ω := sum_vecAffineLineOfDir_le_kakeyaMaximal f 0 ω

end MaximalOperator

/-! ### 3. Unconditional `d = 1`, planar `d = 2`, and sharpness theorems -/

section UnconditionalBounds

private lemma card_projectivization_fin {F : Type*} [Field F] [Fintype F] (d : ℕ)
    [Fintype (Projectivization F (Fin d → F))] :
    Fintype.card (Projectivization F (Fin d → F)) =
      ∑ i ∈ Finset.range d, Fintype.card F ^ i := by
  rw [← Nat.card_eq_fintype_card,
    Projectivization.card_of_finrank F (Fin d → F) (Module.finrank_fin_fun F)]
  simp only [Nat.card_eq_fintype_card]

/-- Unconditional `d = 1` Kakeya maximal bound under standard Lean axioms. -/
theorem kakeyaMaximal_one_bound {F : Type*} [Field F] [Fintype F]
    [Fintype (Projectivization F (Fin 1 → F))] (f : (Fin 1 → F) → ℝ) :
    finiteLpNorm 1 (kakeyaMaximal (d := 1) f) ≤
      1 * (Fintype.card F : ℝ) ^ (((1 : ℝ) - 1) / 1) * finiteLpNorm 1 f := by
  have hcard : Fintype.card (Projectivization F (Fin 1 → F)) = 1 := by
    rw [card_projectivization_fin]
    simp
  have hpow : (Fintype.card F : ℝ) ^ (((1 : ℝ) - 1) / 1) = 1 := by
    simp
  rw [one_mul, hpow, one_mul, finiteLpNorm_one, finiteLpNorm_one]
  calc ∑ ω : Projectivization F (Fin 1 → F), ‖kakeyaMaximal (d := 1) f ω‖
      = ∑ ω : Projectivization F (Fin 1 → F), kakeyaMaximal (d := 1) f ω := by
        refine Finset.sum_congr rfl fun ω _ ↦ ?_
        rw [Real.norm_of_nonneg (kakeyaMaximal_nonneg f ω)]
    _ ≤ ∑ _ω : Projectivization F (Fin 1 → F), ∑ z : Fin 1 → F, |f z| :=
        Finset.sum_le_sum fun ω _ ↦ kakeyaMaximal_le_sum f ω
    _ = (Fintype.card (Projectivization F (Fin 1 → F)) : ℝ) * ∑ z : Fin 1 → F, |f z| := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = ∑ z : Fin 1 → F, ‖f z‖ := by
        simp [hcard, Real.norm_eq_abs]

/-- Unconditional planar `d = 2` Kakeya maximal $\ell^2$ bound (`‖M f‖_2 ≤ √2 |F|^(1/2) ‖f‖_2`)
via Cauchy–Schwarz and `|ℓ_{ω₁} ∩ ℓ_{ω₂}| ≤ 1` (`TT^* = (q - 1) I + J`), under standard Lean
axioms. -/
theorem planar_kakeyaMaximal_l2_bound {F : Type*} [Field F] [Fintype F]
    [Fintype (Projectivization F (Fin 2 → F))] (f : (Fin 2 → F) → ℝ) :
    finiteLpNorm 2 (kakeyaMaximal (d := 2) f) ≤
      Real.sqrt 2 * (Fintype.card F : ℝ) ^ (1 / 2 : ℝ) * finiteLpNorm 2 f := by
  classical
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_nonneg : 0 ≤ q := Nat.cast_nonneg _
  let a : Projectivization F (Fin 2 → F) → ℝ := fun ω ↦ kakeyaMaximal (d := 2) f ω
  let p : Projectivization F (Fin 2 → F) → (Fin 2 → F) := fun ω ↦
    Classical.choose (exists_vecAffineLineOfDir_eq_kakeyaMaximal f ω)
  have hp : ∀ ω, a ω = ∑ z ∈ vecAffineLineOfDir (p ω) ω, |f z| := fun ω ↦
    Classical.choose_spec (exists_vecAffineLineOfDir_eq_kakeyaMaximal f ω)
  let L : Projectivization F (Fin 2 → F) → Finset (Fin 2 → F) :=
    fun ω ↦ vecAffineLineOfDir (p ω) ω
  let S : (Fin 2 → F) → ℝ :=
    fun z ↦ ∑ ω : Projectivization F (Fin 2 → F), if z ∈ L ω then a ω else 0
  let A : ℝ := ∑ ω : Projectivization F (Fin 2 → F), a ω ^ 2
  have hA_nonneg : 0 ≤ A := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hA_eq_norm : finiteLpNorm 2 (kakeyaMaximal (d := 2) f) ^ 2 = A := by
    rw [finiteLpNorm_two_sq]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hf_norm : ∑ z : Fin 2 → F, |f z| ^ 2 = finiteLpNorm 2 f ^ 2 := by
    rw [finiteLpNorm_two_sq]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Real.norm_eq_abs, sq_abs]
  have hA_swap : A = ∑ z : Fin 2 → F, |f z| * S z := by
    have h1 : A = ∑ ω : Projectivization F (Fin 2 → F), ∑ z ∈ L ω, a ω * |f z| := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [sq, ← Finset.mul_sum]
      exact congrArg (a ω * ·) (hp ω)
    have h2 :
        ∑ ω : Projectivization F (Fin 2 → F), ∑ z ∈ L ω, a ω * |f z| =
          ∑ ω : Projectivization F (Fin 2 → F), ∑ z : Fin 2 → F,
            if z ∈ L ω then a ω * |f z| else 0 := by
      refine Finset.sum_congr rfl fun ω _ ↦ ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter]
    rw [h1, h2, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    simp only [S, Finset.mul_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    by_cases hmem : z ∈ L ω
    · simp [hmem, mul_comm]
    · simp [hmem]
  have hS_sq : ∑ z : Fin 2 → F, S z ^ 2 ≤ 2 * q * A := by
    have h_expand :
        ∑ z : Fin 2 → F, S z ^ 2 =
          ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
            ((L ω₁ ∩ L ω₂).card : ℝ) * (a ω₁ * a ω₂) := by
      have hterm : ∀ z : Fin 2 → F, S z ^ 2 =
          ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
            if z ∈ L ω₁ ∩ L ω₂ then a ω₁ * a ω₂ else 0 := by
        intro z
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
        by_cases h1 : z ∈ L ω₁
        · by_cases h2 : z ∈ L ω₂
          · simp [h1, h2]
          · simp [h1, h2]
        · simp [h1]
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω₁ _ ↦ ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ω₂ _ ↦ ?_
      rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    have h_entry :
        ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
            ((L ω₁ ∩ L ω₂).card : ℝ) * (a ω₁ * a ω₂) ≤
          ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
            ((if ω₁ = ω₂ then q - 1 else 0) + 1) * (a ω₁ * a ω₂) := by
      refine Finset.sum_le_sum fun ω₁ _ ↦ Finset.sum_le_sum fun ω₂ _ ↦ ?_
      have ha_nonneg : 0 ≤ a ω₁ * a ω₂ :=
        mul_nonneg (kakeyaMaximal_nonneg f ω₁) (kakeyaMaximal_nonneg f ω₂)
      refine mul_le_mul_of_nonneg_right ?_ ha_nonneg
      by_cases hω : ω₁ = ω₂
      · subst hω
        rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Finset.inter_self]
        have hc : (L ω₁).card = Fintype.card F := card_vecAffineLineOfDir _ _
        rw [hc]
        norm_num [q]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hω, zero_add]
        have hle : (L ω₁ ∩ L ω₂).card ≤ 1 := card_inter_vecAffineLineOfDir_le_one hω
        exact_mod_cast hle
    have h_split :
        ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
            ((if ω₁ = ω₂ then q - 1 else 0) + 1) * (a ω₁ * a ω₂) =
          (q - 1) * A + (∑ ω : Projectivization F (Fin 2 → F), a ω) ^ 2 := by
      have hterm : ∀ ω₁ ω₂ : Projectivization F (Fin 2 → F),
          ((if ω₁ = ω₂ then q - 1 else 0) + 1) * (a ω₁ * a ω₂) =
            (if ω₁ = ω₂ then (q - 1) * a ω₁ ^ 2 else 0) + a ω₁ * a ω₂ := fun ω₁ ω₂ ↦ by
        split_ifs with h
        · subst h
          ring
        · ring
      simp_rw [hterm]
      rw [Finset.sum_congr rfl fun ω₁ _ ↦ Finset.sum_add_distrib]
      rw [Finset.sum_add_distrib]
      have hdiag :
          ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
              (if ω₁ = ω₂ then (q - 1) * a ω₁ ^ 2 else 0) =
            (q - 1) * A := by
        simp_rw [Finset.sum_ite_eq, Finset.mem_univ, ite_true, ← Finset.mul_sum]
        rfl
      have hoff :
          ∑ ω₁ : Projectivization F (Fin 2 → F), ∑ ω₂ : Projectivization F (Fin 2 → F),
              a ω₁ * a ω₂ =
            (∑ ω : Projectivization F (Fin 2 → F), a ω) ^ 2 := by
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul, sq]
      rw [hdiag, hoff]
    have h_cs_dir :
        (∑ ω : Projectivization F (Fin 2 → F), a ω) ^ 2 ≤ (q + 1) * A := by
      have hcard2 : Fintype.card (Projectivization F (Fin 2 → F)) = Fintype.card F + 1 := by
        rw [card_projectivization_fin]
        simp [Finset.sum_range_succ, add_comm]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
        (fun _ : Projectivization F (Fin 2 → F) ↦ (1 : ℝ)) a
      simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        mul_one] at hcs
      rw [hcard2] at hcs
      push_cast at hcs
      simpa [q, A] using hcs
    linarith [h_expand, h_entry, h_split, h_cs_dir]
  have hA_sq : A ^ 2 ≤ finiteLpNorm 2 f ^ 2 * (2 * q * A) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun z : Fin 2 → F ↦ |f z|) S
    rw [← hA_swap, hf_norm] at hcs
    exact hcs.trans (mul_le_mul_of_nonneg_left hS_sq (sq_nonneg _))
  have hA_le : A ≤ 2 * q * finiteLpNorm 2 f ^ 2 := by
    rcases hA_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0]
      positivity
    · have hmul : A * A ≤ (2 * q * finiteLpNorm 2 f ^ 2) * A := by
        linarith [hA_sq]
      exact le_of_mul_le_mul_right hmul hpos
  have hrhs_sq :
      (Real.sqrt 2 * q ^ (1 / 2 : ℝ) * finiteLpNorm 2 f) ^ 2 = 2 * q * finiteLpNorm 2 f ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), ← Real.rpow_natCast (q ^ (1 / 2 : ℝ)) 2,
      ← Real.rpow_mul hq_nonneg]
    norm_num
  have h_sq : finiteLpNorm 2 (kakeyaMaximal (d := 2) f) ^ 2 ≤
      (Real.sqrt 2 * q ^ (1 / 2 : ℝ) * finiteLpNorm 2 f) ^ 2 := by
    rw [hA_eq_norm, hrhs_sq]
    exact hA_le
  have hrhs_nonneg : 0 ≤ Real.sqrt 2 * q ^ (1 / 2 : ℝ) * finiteLpNorm 2 f :=
    mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.rpow_nonneg hq_nonneg _))
      (finiteLpNorm_nonneg 2 f)
  exact le_of_sq_le_sq h_sq hrhs_nonneg

/-- Unconditional sharpness counterexample under standard Lean axioms: for every `d ≥ 1`, every
exponent `α < (d - 1) / d`, and every `C > 0`, there exist a finite field `F : Type u` and
`f : (Fin d → F) → ℝ` violating `‖M f‖_d ≤ C |F|^α ‖f‖_d`. -/
theorem not_exists_const_kakeyaMaximal_lt_exponent {d : ℕ} (hd : 1 ≤ d) {α : ℝ}
    (hα : α < ((d : ℝ) - 1) / (d : ℝ)) {C : ℝ} (hC : 0 < C) :
    ∃ (F : Type u) (_ : Field F) (_ : Fintype F)
      (_ : Fintype (Projectivization F (Fin d → F))) (f : (Fin d → F) → ℝ),
      C * (Fintype.card F : ℝ) ^ α * finiteLpNorm (d : ℝ≥0∞) f <
        finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) := by
  classical
  let β : ℝ := ((d : ℝ) - 1) / (d : ℝ)
  let δ : ℝ := β - α
  have hδ : 0 < δ := sub_pos.mpr hα
  let N : ℕ := max (Nat.ceil (C ^ (1 / δ)) + 1) 2
  obtain ⟨p, hpN, hp_prime⟩ := Nat.exists_infinite_primes N
  have : Fact p.Prime := ⟨hp_prime⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_prime.pos
  have hC_lt_p : C < (p : ℝ) ^ δ := by
    have hceil : C ^ (1 / δ) ≤ (Nat.ceil (C ^ (1 / δ)) : ℝ) := Nat.le_ceil _
    have hlt_N : (Nat.ceil (C ^ (1 / δ)) : ℝ) < (N : ℝ) := by
      have : Nat.ceil (C ^ (1 / δ)) < N :=
        lt_of_lt_of_le (Nat.lt_succ_self _) (le_max_left _ _)
      exact_mod_cast this
    have hlt_p : C ^ (1 / δ) < (p : ℝ) :=
      lt_of_lt_of_le (hceil.trans_lt hlt_N) (by exact_mod_cast hpN)
    have hrpow := Real.rpow_lt_rpow (by positivity) hlt_p hδ
    rwa [← Real.rpow_mul hC.le, one_div_mul_cancel hδ.ne', Real.rpow_one] at hrpow
  let instF : Fintype (ULift.{u} (ZMod p)) := Fintype.ofFinite _
  let instP : Fintype (Projectivization (ULift.{u} (ZMod p)) (Fin d → ULift.{u} (ZMod p))) :=
    Fintype.ofFinite _
  have hcardF : Fintype.card (ULift.{u} (ZMod p)) = p := by
    rw [← Nat.card_eq_fintype_card, Nat.card_ulift, Nat.card_eq_fintype_card, ZMod.card p]
  let f : (Fin d → ULift.{u} (ZMod p)) → ℝ := fun z ↦ if z = 0 then 1 else 0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hf_norm : finiteLpNorm (d : ℝ≥0∞) f = 1 := by
    rw [finiteLpNorm_eq_sum_rpow hd0 hd_top]
    simp only [ENNReal.toReal_natCast]
    have hsum : ∑ z : Fin d → ULift.{u} (ZMod p), ‖f z‖ ^ (d : ℝ) = 1 := by
      rw [Finset.sum_eq_single (0 : Fin d → ULift.{u} (ZMod p))]
      · simp [f]
      · intro z _ hz
        simp [f, hz, Real.zero_rpow hd_pos.ne']
      · intro h
        exact absurd (Finset.mem_univ 0) h
    rw [hsum, Real.one_rpow]
  have hMf_norm :
      finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) =
        (Fintype.card (Projectivization (ULift.{u} (ZMod p))
          (Fin d → ULift.{u} (ZMod p))) : ℝ) ^ (1 / (d : ℝ)) := by
    rw [finiteLpNorm_eq_sum_rpow hd0 hd_top]
    simp only [ENNReal.toReal_natCast]
    have hterm :
        ∀ ω : Projectivization (ULift.{u} (ZMod p)) (Fin d → ULift.{u} (ZMod p)),
          ‖kakeyaMaximal f ω‖ ^ (d : ℝ) = 1 := fun ω ↦ by
      rw [kakeyaMaximal_delta_zero ω, norm_one, Real.one_rpow]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  have hcard_ge : p ^ (d - 1) ≤
      Fintype.card (Projectivization (ULift.{u} (ZMod p)) (Fin d → ULift.{u} (ZMod p))) := by
    rw [card_projectivization_fin, hcardF]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
  have hrpow_ge : (p : ℝ) ^ β ≤ finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) := by
    rw [hMf_norm]
    have hcast : (p : ℝ) ^ ((d : ℝ) - 1) ≤
        (Fintype.card (Projectivization (ULift.{u} (ZMod p))
          (Fin d → ULift.{u} (ZMod p))) : ℝ) := by
      have hnat : ((p ^ (d - 1) : ℕ) : ℝ) ≤
          (Fintype.card (Projectivization (ULift.{u} (ZMod p))
            (Fin d → ULift.{u} (ZMod p))) : ℝ) := by
        exact_mod_cast hcard_ge
      rwa [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one] at hnat
    calc (p : ℝ) ^ β
        = (p : ℝ) ^ (((d : ℝ) - 1) * (1 / (d : ℝ))) := by simp [β, div_eq_mul_inv]
      _ = ((p : ℝ) ^ ((d : ℝ) - 1)) ^ (1 / (d : ℝ)) := by rw [Real.rpow_mul hp_pos.le]
      _ ≤ (Fintype.card (Projectivization (ULift.{u} (ZMod p))
            (Fin d → ULift.{u} (ZMod p))) : ℝ) ^ (1 / (d : ℝ)) :=
          Real.rpow_le_rpow (Real.rpow_nonneg hp_pos.le _) hcast (by positivity)
  have hlt_main :
      C * (Fintype.card (ULift.{u} (ZMod p)) : ℝ) ^ α * finiteLpNorm (d : ℝ≥0∞) f <
        (p : ℝ) ^ β := by
    rw [hcardF, hf_norm, mul_one]
    have hpα_pos : 0 < (p : ℝ) ^ α := Real.rpow_pos_of_pos hp_pos α
    calc C * (p : ℝ) ^ α < (p : ℝ) ^ δ * (p : ℝ) ^ α := mul_lt_mul_of_pos_right hC_lt_p hpα_pos
      _ = (p : ℝ) ^ (δ + α) := (Real.rpow_add hp_pos δ α).symm
      _ = (p : ℝ) ^ β := by simp [δ]
  exact ⟨ULift.{u} (ZMod p), inferInstance, instF, instP, f, lt_of_lt_of_le hlt_main hrpow_ge⟩

end UnconditionalBounds

/-! ### 4. Ellenberg–Oberlin–Tao Kakeya maximal theorem and Kakeya set corollary -/

section EllenbergOberlinTao

private lemma kakeyaMaximal_natCast_bound {d : ℕ} (hd : 1 ≤ d)
    {F : Type*} [Field F] [Fintype F] [Fintype (Projectivization F (Fin d → F))]
    (g : (Fin d → F) → ℕ) :
    finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal (fun x ↦ (g x : ℝ))) ≤
      (8 * (d : ℝ)) * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
        finiteLpNorm (d : ℝ≥0∞) (fun x ↦ (g x : ℝ)) := by
  classical
  let gR : (Fin d → F) → ℝ := fun x ↦ (g x : ℝ)
  let p : Projectivization F (Fin d → F) → (Fin d → F) := fun ω ↦
    (exists_vecAffineLineOfDir_eq_kakeyaMaximal gR ω).choose
  have hp : ∀ ω, kakeyaMaximal gR ω = ∑ z ∈ vecAffineLineOfDir (p ω) ω, |gR z| := fun ω ↦
    (exists_vecAffineLineOfDir_eq_kakeyaMaximal gR ω).choose_spec
  have hline_eq : ∀ ω : Projectivization F (Fin d → F),
      kakeyaMaximal gR ω = ((∑ t : F, g (p ω + t • ω.rep) : ℕ) : ℝ) := by
    intro ω
    have hinj : Function.Injective (fun t : F ↦ p ω + t • ω.rep) := by
      intro s₁ s₂ h
      have hsub : (s₁ - s₂) • ω.rep = 0 := by
        rw [sub_smul, sub_eq_zero]
        exact add_left_cancel h
      exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right ω.rep_ne_zero)
    rw [hp ω, vecAffineLineOfDir_def, vecAffineLine_def,
      Finset.sum_image fun _ _ _ _ h ↦ hinj h]
    push_cast
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    exact abs_of_nonneg (Nat.cast_nonneg _)
  have hnat := sum_pow_line_sum_nat_le hd g p
  have hd_pow : d * 8 ^ d ≤ (8 * d) ^ d := by
    rw [mul_pow, mul_comm (8 ^ d) (d ^ d)]
    exact Nat.mul_le_mul_right (8 ^ d) (Nat.le_self_pow (by omega) d)
  have hnat' :
      ∑ ω : Projectivization F (Fin d → F),
          (∑ t : F, g (p ω + t • ω.rep)) ^ d ≤
        (8 * d) ^ d * Fintype.card F ^ (d - 1) * ∑ x : Fin d → F, (g x) ^ d :=
    hnat.trans (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hd_pow))
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hlhs_sum :
      (∑ ω : Projectivization F (Fin d → F), ‖kakeyaMaximal gR ω‖ ^ (d : ℝ)) =
        ((∑ ω : Projectivization F (Fin d → F),
          (∑ t : F, g (p ω + t • ω.rep)) ^ d : ℕ) : ℝ) := by
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun ω _ ↦ ?_
    rw [Real.norm_of_nonneg (kakeyaMaximal_nonneg gR ω), hline_eq ω, Real.rpow_natCast,
      Nat.cast_pow]
  have hrhs_sum :
      (∑ x : Fin d → F, ‖gR x‖ ^ (d : ℝ)) =
        ((∑ x : Fin d → F, (g x) ^ d : ℕ) : ℝ) := by
    push_cast
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [Real.norm_of_nonneg (Nat.cast_nonneg (g x)), Real.rpow_natCast]
  have hreal_ineq :
      ∑ ω : Projectivization F (Fin d → F), ‖kakeyaMaximal gR ω‖ ^ (d : ℝ) ≤
        ((8 * (d : ℝ)) ^ d * (Fintype.card F : ℝ) ^ ((d : ℝ) - 1)) *
          ∑ x : Fin d → F, ‖gR x‖ ^ (d : ℝ) := by
    rw [hlhs_sum, hrhs_sum]
    have hcast :
        ((∑ ω : Projectivization F (Fin d → F),
            (∑ t : F, g (p ω + t • ω.rep)) ^ d : ℕ) : ℝ) ≤
          (((8 * d) ^ d * Fintype.card F ^ (d - 1) *
            ∑ x : Fin d → F, (g x) ^ d : ℕ) : ℝ) := by
      exact_mod_cast hnat'
    refine hcast.trans_eq ?_
    push_cast
    rw [← Real.rpow_natCast (Fintype.card F : ℝ) (d - 1), Nat.cast_sub hd, Nat.cast_one]
  rw [finiteLpNorm_eq_sum_rpow hd0 hd_top, finiteLpNorm_eq_sum_rpow hd0 hd_top]
  simp only [ENNReal.toReal_natCast]
  have hrpow := Real.rpow_le_rpow
    (Finset.sum_nonneg fun _ _ ↦ by positivity)
    hreal_ineq
    (by positivity : 0 ≤ 1 / (d : ℝ))
  refine hrpow.trans_eq ?_
  dsimp only [gR]
  rw [Real.mul_rpow (by positivity) (Finset.sum_nonneg fun _ _ ↦ by positivity),
    Real.mul_rpow (by positivity) (by positivity),
    ← Real.rpow_natCast (8 * (d : ℝ)) d, ← Real.rpow_mul (by positivity),
    ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one, mul_one_div]

/-- **Ellenberg–Oberlin–Tao finite-field Kakeya maximal inequality** (J. S. Ellenberg, R. Oberlin,
and T. Tao, *The Kakeya set and maximal conjectures for algebraic varieties over finite fields*,
Mathematika 56 (2010), no. 1, 1–25, Theorem 1.3): for every dimension `d ≥ 1`, there exists a
constant `C > 0` depending only on `d` such that for every finite field `F` and every
`f : (Fin d → F) → ℝ`,
`finiteLpNorm d (kakeyaMaximal f) ≤ C * |F| ^ ((d - 1) / d) * finiteLpNorm d f`. -/
theorem ellenberg_oberlin_tao_kakeya_maximal :
    ∀ (d : ℕ), 1 ≤ d → ∃ C : ℝ, 0 < C ∧
      ∀ {F : Type u} [Field F] [Fintype F]
        [Fintype (Projectivization F (Fin d → F))] (f : (Fin d → F) → ℝ),
        finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) ≤
          C * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) *
            finiteLpNorm (d : ℝ≥0∞) f := by
  classical
  intro d hd
  let C : ℝ := 8 * (d : ℝ)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun {F} _ _ _ f ↦ ?_⟩
  let q : ℝ := (Fintype.card F : ℝ)
  have hq_pos : 0 < q := Nat.cast_pos.mpr Fintype.card_pos
  let K : ℝ := C * q ^ (((d : ℝ) - 1) / (d : ℝ))
  have hK_pos : 0 < K := by positivity
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd_ge1 : (1 : ℝ≥0∞) ≤ (d : ℝ≥0∞) := by exact_mod_cast hd
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  let δ : ℝ := ε / (2 * K * q)
  have hδ_pos : 0 < δ := by positivity
  let g : (Fin d → F) → ℕ := fun x ↦ Nat.ceil (|f x| / δ)
  let gR : (Fin d → F) → ℝ := fun x ↦ (g x : ℝ)
  let h : (Fin d → F) → ℝ := δ • gR
  let fAbs : (Fin d → F) → ℝ := fun z ↦ |f z|
  let δConst : (Fin d → F) → ℝ := fun _ ↦ δ
  have hf_le_h : ∀ x : Fin d → F, |f x| ≤ δ * gR x := fun x ↦ by
    rw [mul_comm]
    exact (div_le_iff₀ hδ_pos).1 (Nat.le_ceil (|f x| / δ))
  have hM_dom : ∀ ω : Projectivization F (Fin d → F),
      ‖kakeyaMaximal f ω‖ ≤ ‖(δ • kakeyaMaximal gR) ω‖ := by
    intro ω
    rw [Real.norm_of_nonneg (kakeyaMaximal_nonneg f ω), Pi.smul_apply, smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hδ_pos.le (kakeyaMaximal_nonneg gR ω)),
      kakeyaMaximal_def]
    refine Finset.sup'_le _ _ fun p₀ _ ↦ ?_
    calc ∑ z ∈ vecAffineLineOfDir p₀ ω, |f z|
        ≤ ∑ z ∈ vecAffineLineOfDir p₀ ω, δ * |gR z| := by
          refine Finset.sum_le_sum fun z _ ↦ ?_
          have hg_abs : |gR z| = gR z := abs_of_nonneg (Nat.cast_nonneg (g z))
          rw [hg_abs]
          exact hf_le_h z
      _ = δ * ∑ z ∈ vecAffineLineOfDir p₀ ω, |gR z| := (Finset.mul_sum _ _ _).symm
      _ ≤ δ * kakeyaMaximal gR ω :=
          mul_le_mul_of_nonneg_left (sum_vecAffineLineOfDir_le_kakeyaMaximal gR p₀ ω) hδ_pos.le
  have h1 : finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) ≤ K * finiteLpNorm (d : ℝ≥0∞) h := by
    calc finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f)
        ≤ finiteLpNorm (d : ℝ≥0∞) (δ • kakeyaMaximal gR) := finiteLpNorm_mono_of_le hM_dom
      _ = δ * finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal gR) := by
          rw [finiteLpNorm_smul, Real.norm_of_nonneg hδ_pos.le]
      _ ≤ δ * (K * finiteLpNorm (d : ℝ≥0∞) gR) :=
          mul_le_mul_of_nonneg_left (kakeyaMaximal_natCast_bound hd g) hδ_pos.le
      _ = K * (δ * finiteLpNorm (d : ℝ≥0∞) gR) := by ring
      _ = K * finiteLpNorm (d : ℝ≥0∞) h := by
          rw [finiteLpNorm_smul, Real.norm_of_nonneg hδ_pos.le]
  have hh_upper : ∀ x : Fin d → F,
      ‖h x‖ ≤ ‖(fAbs + δConst) x‖ := by
    intro x
    have hh_nn : 0 ≤ h x := mul_nonneg hδ_pos.le (Nat.cast_nonneg _)
    have hrhs_nn : 0 ≤ |f x| + δ := by positivity
    rw [Pi.add_apply, Real.norm_of_nonneg hh_nn]
    dsimp only [fAbs, δConst]
    rw [Real.norm_of_nonneg hrhs_nn]
    dsimp [h, gR, g]
    rcases (abs_nonneg (f x)).eq_or_lt with h0 | hpos
    · rw [← h0, zero_div, Nat.ceil_zero, Nat.cast_zero, mul_zero, zero_add]
      exact hδ_pos.le
    · have hceil : (Nat.ceil (|f x| / δ) : ℝ) < |f x| / δ + 1 :=
        Nat.ceil_lt_add_one (div_pos hpos hδ_pos).le
      have hmul := mul_lt_mul_of_pos_left hceil hδ_pos
      rw [mul_add, mul_div_cancel₀ _ hδ_pos.ne', mul_one] at hmul
      exact hmul.le
  have hconst_norm :
      finiteLpNorm (d : ℝ≥0∞) δConst = δ * q := by
    have hconst_eq :
        δConst =
          δ • (fun x : Fin d → F ↦
            if x ∈ (Finset.univ : Finset (Fin d → F)) then (1 : ℝ) else 0) := by
      ext x
      simp [δConst]
    rw [hconst_eq, finiteLpNorm_smul, Real.norm_of_nonneg hδ_pos.le,
      finiteLpNorm_indicator_finset hd_ge1 Finset.univ (Or.inr hd_top),
      Finset.card_univ, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ENNReal.toReal_inv, ENNReal.toReal_natCast, Nat.cast_pow,
      ← Real.rpow_natCast q d, ← Real.rpow_mul hq_pos.le, mul_inv_cancel₀ hd_pos.ne',
      Real.rpow_one]
  have h2 : finiteLpNorm (d : ℝ≥0∞) h ≤ finiteLpNorm (d : ℝ≥0∞) f + δ * q := by
    calc finiteLpNorm (d : ℝ≥0∞) h
        ≤ finiteLpNorm (d : ℝ≥0∞) (fAbs + δConst) :=
          finiteLpNorm_mono_of_le hh_upper
      _ ≤ finiteLpNorm (d : ℝ≥0∞) fAbs +
            finiteLpNorm (d : ℝ≥0∞) δConst :=
          finiteLpNorm_add_le hd_ge1 _ _
      _ = finiteLpNorm (d : ℝ≥0∞) f + δ * q := by
          rw [show fAbs = fun z ↦ |f z| from rfl, finiteLpNorm_abs, hconst_norm]
  have hKδ : K * (δ * q) = ε / 2 := by
    dsimp [δ]
    field_simp [hK_pos.ne', hq_pos.ne']
  calc finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f)
      ≤ K * finiteLpNorm (d : ℝ≥0∞) h := h1
    _ ≤ K * (finiteLpNorm (d : ℝ≥0∞) f + δ * q) := mul_le_mul_of_nonneg_left h2 hK_pos.le
    _ = K * finiteLpNorm (d : ℝ≥0∞) f + K * (δ * q) := mul_add _ _ _
    _ = K * finiteLpNorm (d : ℝ≥0∞) f + ε / 2 := by rw [hKδ]
    _ ≤ K * finiteLpNorm (d : ℝ≥0∞) f + ε := by linarith

/-- Finite-field Kakeya set cardinality bound deduced from
`FiniteFieldIncidence.ellenberg_oberlin_tao_kakeya_maximal`: any `S : Finset (Fin d → F)`
containing a line in every projective direction has cardinality at least `c * |F| ^ d` for a
constant `c > 0` depending only on `d`. -/
theorem exists_const_card_kakeyaSet_ge :
    ∀ (d : ℕ), 1 ≤ d → ∃ c : ℝ, 0 < c ∧
      ∀ {F : Type u} [Field F] [Fintype F]
        [Fintype (Projectivization F (Fin d → F))] (S : Finset (Fin d → F)),
        (∀ ω : Projectivization F (Fin d → F), ∃ p : Fin d → F, vecAffineLineOfDir p ω ⊆ S) →
          c * (Fintype.card F : ℝ) ^ d ≤ (S.card : ℝ) := by
  classical
  intro d hd
  obtain ⟨C, hC, hEOT⟩ := ellenberg_oberlin_tao_kakeya_maximal d hd
  refine ⟨C⁻¹ ^ d, by positivity, fun {F} _ _ _ S hS ↦ ?_⟩
  let f : (Fin d → F) → ℝ := fun z ↦ if z ∈ S then 1 else 0
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hd_top : (d : ℝ≥0∞) ≠ ∞ := ENNReal.natCast_ne_top d
  have hq_pos : (0 : ℝ) < (Fintype.card F : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hf_norm : finiteLpNorm (d : ℝ≥0∞) f = (S.card : ℝ) ^ (1 / (d : ℝ)) := by
    rw [finiteLpNorm_eq_sum_rpow hd0 hd_top]
    simp only [ENNReal.toReal_natCast]
    have hterm : ∀ z : Fin d → F, ‖f z‖ ^ (d : ℝ) = if z ∈ S then 1 else 0 := fun z ↦ by
      dsimp [f]
      split_ifs
      · simp
      · simp [Real.zero_rpow hd_pos.ne']
    simp_rw [hterm, Finset.sum_boole, Finset.filter_mem_eq_inter, Finset.univ_inter]
  have hM_pointwise : ∀ ω : Projectivization F (Fin d → F),
      (Fintype.card F : ℝ) ≤ kakeyaMaximal f ω := by
    intro ω
    obtain ⟨p, hp⟩ := hS ω
    calc (Fintype.card F : ℝ)
        = ∑ _z ∈ vecAffineLineOfDir p ω, (1 : ℝ) := by
          rw [Finset.sum_const, card_vecAffineLineOfDir, nsmul_eq_mul, mul_one]
      _ = ∑ z ∈ vecAffineLineOfDir p ω, |f z| := by
          refine Finset.sum_congr rfl fun z hz ↦ ?_
          simp [f, hp hz]
      _ ≤ kakeyaMaximal f ω := sum_vecAffineLineOfDir_le_kakeyaMaximal f p ω
  have hM_norm :
      (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        finiteLpNorm (d : ℝ≥0∞) (kakeyaMaximal f) := by
    rw [finiteLpNorm_eq_sum_rpow hd0 hd_top]
    simp only [ENNReal.toReal_natCast]
    have hsum :
        (Fintype.card (Projectivization F (Fin d → F)) : ℝ) * (Fintype.card F : ℝ) ^ (d : ℝ) ≤
          ∑ ω : Projectivization F (Fin d → F), ‖kakeyaMaximal f ω‖ ^ (d : ℝ) := by
      have hterm : ∀ ω : Projectivization F (Fin d → F),
          (Fintype.card F : ℝ) ^ (d : ℝ) ≤ ‖kakeyaMaximal f ω‖ ^ (d : ℝ) := fun ω ↦ by
        rw [Real.norm_of_nonneg (kakeyaMaximal_nonneg f ω)]
        exact Real.rpow_le_rpow hq_pos.le (hM_pointwise ω) hd_pos.le
      calc (Fintype.card (Projectivization F (Fin d → F)) : ℝ) * (Fintype.card F : ℝ) ^ (d : ℝ)
          = ∑ _ω : Projectivization F (Fin d → F), (Fintype.card F : ℝ) ^ (d : ℝ) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ ≤ ∑ ω : Projectivization F (Fin d → F), ‖kakeyaMaximal f ω‖ ^ (d : ℝ) :=
            Finset.sum_le_sum fun ω _ ↦ hterm ω
    have hcard_ge :
        (Fintype.card F : ℝ) ^ ((d : ℝ) - 1) ≤
          (Fintype.card (Projectivization F (Fin d → F)) : ℝ) := by
      have hnat : Fintype.card F ^ (d - 1) ≤ Fintype.card (Projectivization F (Fin d → F)) := by
        rw [card_projectivization_fin]
        exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_range.2 (by omega))
      have hcast : ((Fintype.card F ^ (d - 1) : ℕ) : ℝ) ≤
          (Fintype.card (Projectivization F (Fin d → F)) : ℝ) := by exact_mod_cast hnat
      rwa [Nat.cast_pow, ← Real.rpow_natCast, Nat.cast_sub hd, Nat.cast_one] at hcast
    have hsum2 :
        (Fintype.card F : ℝ) ^ ((d : ℝ) - 1) * (Fintype.card F : ℝ) ^ (d : ℝ) ≤
          ∑ ω : Projectivization F (Fin d → F), ‖kakeyaMaximal f ω‖ ^ (d : ℝ) :=
      (mul_le_mul_of_nonneg_right hcard_ge (by positivity)).trans hsum
    have hrpow := Real.rpow_le_rpow (by positivity) hsum2 (by positivity : 0 ≤ 1 / (d : ℝ))
    refine le_trans ?_ hrpow
    rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_mul hq_pos.le, mul_one_div_cancel hd_pos.ne', Real.rpow_one, mul_comm]
    simp [div_eq_mul_inv]
  have hmain := hM_norm.trans (hEOT f)
  rw [hf_norm] at hmain
  have hqexp_pos : 0 < (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) :=
    Real.rpow_pos_of_pos hq_pos _
  have hcancel : (Fintype.card F : ℝ) ≤ C * (S.card : ℝ) ^ (1 / (d : ℝ)) := by
    have h1 : (Fintype.card F : ℝ) * (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) ≤
        (C * (S.card : ℝ) ^ (1 / (d : ℝ))) *
          (Fintype.card F : ℝ) ^ (((d : ℝ) - 1) / (d : ℝ)) := by
      linarith [hmain]
    exact le_of_mul_le_mul_right h1 hqexp_pos
  have hinv : C⁻¹ * (Fintype.card F : ℝ) ≤ (S.card : ℝ) ^ (1 / (d : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hcancel (inv_nonneg.2 hC.le)
    rwa [← mul_assoc, inv_mul_cancel₀ hC.ne', one_mul] at this
  have hpow := pow_le_pow_left₀ (by positivity) hinv d
  rw [mul_pow] at hpow
  refine hpow.trans_eq ?_
  rw [← Real.rpow_natCast ((S.card : ℝ) ^ (1 / (d : ℝ))) d, ← Real.rpow_mul (Nat.cast_nonneg _),
    one_div_mul_cancel hd_pos.ne', Real.rpow_one]

end EllenbergOberlinTao

end FiniteFieldIncidence
