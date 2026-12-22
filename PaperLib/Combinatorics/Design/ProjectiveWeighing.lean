module

public import PaperLib.Combinatorics.BlockDesign.Hadamard
public import Mathlib.Algebra.IsPrimePow
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Projectivization.Basic

import PaperLib.NumberTheory.LegendreSymbol.PaleySeidel
import Mathlib.Data.Matrix.Block
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.LinearAlgebra.Projectivization.Cardinality

/-!
# Projective Balanced Generalized Weighing Matrices and Paley Hadamard Designs

This module develops two paper-independent building blocks for symmetric block designs over finite
fields, proved under standard Lean axioms:

1. **Projective balanced generalized weighing matrices (`PaperLib.Matrix.projectiveBGW`)**: over
   any finite field `F` of cardinality `q` and integer `h`, the projective inner-product matrix
   `PaperLib.Matrix.projectiveBGW F h` indexed by `Projectivization F (Fin h → F)` has `(x, y)`
   entry `x.rep ⬝ᵥ y.rep`. We prove its symmetry, the projective cardinality formulas, the row and
   column support sizes `q ^ (h - 1)` for `1 ≤ h`, and the pairwise zero/nonzero and ratio
   multiplicity identities `q ^ (h - 2)` for `2 ≤ h` and `x₁ ≠ x₂`.
2. **Paley Hadamard symmetric `2`-designs
   (`PaperLib.Finset.exists_isSymmetricBIBD_paleyHadamard`)**: for every odd prime power `q`, we
   construct the `(q + 1) × (q + 1)` integer Paley conference matrix over `GaloisField p k`,
   derive an integer Hadamard matrix of order `2 * (q + 1)` via Paley's two constructions
   (`q ≡ 3 mod 4` with Sylvester doubling, `q ≡ 1 mod 4` with block doubling), and extract a
   symmetric `(2 * q + 1, q, (q - 1) / 2)`-BIBD.

## Main declarations

- `PaperLib.Matrix.projectiveBGW`, `PaperLib.Matrix.projectiveBGW_def`,
  `PaperLib.Matrix.projectiveBGW_apply`, `PaperLib.Matrix.projectiveBGW_symm`: the projective
  balanced generalized weighing matrix and its basic API.
- `PaperLib.Matrix.card_projectivization_fin_mul`,
  `PaperLib.Matrix.card_projectivization_fin_eq_sum`: projective space cardinality formulas over
  finite fields.
- `PaperLib.Matrix.card_filter_projectiveBGW_ne_zero`,
  `PaperLib.Matrix.card_filter_projectiveBGW_col_ne_zero`,
  `PaperLib.Matrix.card_filter_projectiveBGW_zero_ne`,
  `PaperLib.Matrix.card_filter_projectiveBGW_ne_zero_zero`,
  `PaperLib.Matrix.card_filter_projectiveBGW_ratio`: row/column weight and balanced ratio counting
  properties.
- `PaperLib.Finset.exists_isSymmetricBIBD_paleyHadamard`: existence of Paley Hadamard symmetric
  `(2 * q + 1, q, (q - 1) / 2)`-BIBDs for every odd prime power `q`.
- `PaperLib.Matrix.card_projectivization_fin_two_zmod_three`,
  `PaperLib.Finset.exists_isSymmetricBIBD_paleyHadamard_nine`,
  `PaperLib.Finset.exists_isSymmetricBIBD_paleyHadamard_three`: concrete non-degenerate witnesses.
-/

public section

namespace PaperLib.Matrix

section ProjectiveBGW

/-- The projective balanced generalized weighing matrix over a field `F` of dimension `h`, whose
`(x, y)` entry is the dot product `x.rep ⬝ᵥ y.rep` of the canonical representatives of the
projective points `x, y : Projectivization F (Fin h → F)`. -/
noncomputable def projectiveBGW (F : Type*) [Field F] (h : ℕ) :
    Matrix (Projectivization F (Fin h → F)) (Projectivization F (Fin h → F)) F :=
  Matrix.of fun x y ↦ dotProduct x.rep y.rep

/-- Unapplied definitional equation for `PaperLib.Matrix.projectiveBGW`. -/
theorem projectiveBGW_def (F : Type*) [Field F] (h : ℕ) :
    projectiveBGW F h = Matrix.of fun x y ↦ dotProduct x.rep y.rep := by
  rfl

/-- Entrywise evaluation of `PaperLib.Matrix.projectiveBGW`. -/
@[simp, grind =]
theorem projectiveBGW_apply (F : Type*) [Field F] (h : ℕ)
    (x y : Projectivization F (Fin h → F)) :
    projectiveBGW F h x y = dotProduct x.rep y.rep := by
  rfl

/-- `PaperLib.Matrix.projectiveBGW` is symmetric. -/
theorem projectiveBGW_symm (F : Type*) [Field F] (h : ℕ)
    (x y : Projectivization F (Fin h → F)) :
    projectiveBGW F h x y = projectiveBGW F h y x := by
  simpa only [projectiveBGW_apply] using dotProduct_comm x.rep y.rep

/-- Multiplicative cardinality formula for projective space over a finite field:
`|ℙ(F^h)| * (|F| - 1) = |F|^h - 1`. -/
theorem card_projectivization_fin_mul (F : Type*) [Field F] [Fintype F] (h : ℕ)
    [Fintype (Projectivization F (Fin h → F))] :
    Fintype.card (Projectivization F (Fin h → F)) * (Fintype.card F - 1) =
      Fintype.card F ^ h - 1 := by
  have hcard := Projectivization.card F (Fin h → F)
  simp only [Nat.card_eq_fintype_card, Fintype.card_fun, Fintype.card_fin] at hcard
  exact hcard.symm

/-- Geometric-sum cardinality formula for projective space over a finite field:
`|ℙ(F^h)| = ∑ i ∈ Ico 0 h, |F|^i`. -/
theorem card_projectivization_fin_eq_sum (F : Type*) [Field F] [Fintype F] (h : ℕ)
    [Fintype (Projectivization F (Fin h → F))] :
    Fintype.card (Projectivization F (Fin h → F)) =
      ∑ i ∈ Finset.Ico 0 h, Fintype.card F ^ i := by
  have hcard := Projectivization.card_of_finrank F (Fin h → F) (Module.finrank_fin_fun F)
  simp only [Nat.card_eq_fintype_card] at hcard
  rw [Nat.Ico_zero_eq_range]
  exact hcard

private theorem card_filter_projectivization_mul_units {F : Type*} [Field F] [Fintype F] {h : ℕ}
    [Fintype (Projectivization F (Fin h → F))]
    (P : (Fin h → F) → Prop) [DecidablePred P]
    (hP : ∀ (c : Fˣ) (v : Fin h → F), P (c • v) ↔ P v) (h0 : ¬ P 0) :
    (Finset.univ.filter fun y : Projectivization F (Fin h → F) ↦ P y.rep).card *
        (Fintype.card F - 1) =
      (Finset.univ.filter fun v : Fin h → F ↦ P v).card := by
  classical
  have hbij :
      Fintype.card ({ y : Projectivization F (Fin h → F) // P y.rep } × Fˣ) =
        Fintype.card { v : Fin h → F // P v } := by
    refine Fintype.card_congr (Equiv.ofBijective
      (fun p ↦ ⟨p.2 • p.1.val.rep, (hP p.2 p.1.val.rep).mpr p.1.property⟩) ⟨?_, ?_⟩)
    · rintro ⟨⟨y₁, hy₁⟩, c₁⟩ ⟨⟨y₂, hy₂⟩, c₂⟩ heq
      have hsmul : c₁ • y₁.rep = c₂ • y₂.rep := congrArg Subtype.val heq
      have hy : y₁ = y₂ := by
        rw [← Projectivization.mk_rep y₁, ← Projectivization.mk_rep y₂,
          Projectivization.mk_eq_mk_iff]
        exact ⟨c₁⁻¹ * c₂, by rw [mul_smul, ← hsmul, inv_smul_smul]⟩
      subst hy
      have hc : c₁ = c₂ := by
        have hsub : ((c₁ : F) - (c₂ : F)) • y₁.rep = 0 := by
          rw [sub_smul]; exact sub_eq_zero.mpr hsmul
        rcases smul_eq_zero.mp hsub with hdiff | hy0
        · exact Units.ext (sub_eq_zero.mp hdiff)
        · exact absurd hy0 y₁.rep_ne_zero
      subst hc; rfl
    · rintro ⟨v, hv⟩
      have hv0 : v ≠ 0 := fun hzv ↦ h0 (hzv ▸ hv)
      let y : Projectivization F (Fin h → F) := Projectivization.mk F v hv0
      obtain ⟨a, ha⟩ := Projectivization.exists_smul_eq_mk_rep F v hv0
      refine ⟨⟨⟨y, ha ▸ (hP a v).mpr hv⟩, a⁻¹⟩, Subtype.ext ?_⟩
      change a⁻¹ • y.rep = v
      rw [← ha, inv_smul_smul]
  rw [Fintype.card_prod, Fintype.card_units, Fintype.card_subtype, Fintype.card_subtype] at hbij
  simpa using hbij

private theorem card_fiber_of_surjective_linearMap {F V W : Type*} [Field F]
    [AddCommGroup V] [Module F V] [Fintype V]
    [AddCommGroup W] [Module F W] [Fintype W] [DecidableEq W]
    (f : V →ₗ[F] W) (hf : Function.Surjective f) (w : W) :
    Fintype.card W * (Finset.univ.filter fun v : V ↦ f v = w).card = Fintype.card V := by
  have heq : ∀ w' : W,
      (Finset.univ.filter fun v : V ↦ f v = w').card =
        (Finset.univ.filter fun v : V ↦ f v = w).card := by
    intro w'
    obtain ⟨v', hv'⟩ := hf w'
    obtain ⟨v₀, hv₀⟩ := hf w
    rw [← Fintype.card_subtype, ← Fintype.card_subtype]
    refine Fintype.card_congr
      { toFun := fun x ↦ ⟨x.val - v' + v₀, by simp [x.property, hv', hv₀]⟩
        invFun := fun y ↦ ⟨y.val - v₀ + v', by simp [y.property, hv', hv₀]⟩
        left_inv := fun x ↦ Subtype.ext (by simp)
        right_inv := fun y ↦ Subtype.ext (by simp) }
  have hsum := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset V)) (t := (Finset.univ : Finset W)) (f := f)
    (fun _ _ ↦ Finset.mem_univ _)
  simp only [Finset.card_univ] at hsum
  rw [hsum]
  calc
    Fintype.card W * (Finset.univ.filter fun v : V ↦ f v = w).card
        = ∑ _w' ∈ (Finset.univ : Finset W), (Finset.univ.filter fun v : V ↦ f v = w).card := by
          simp
    _ = ∑ w' ∈ (Finset.univ : Finset W), (Finset.univ.filter fun v : V ↦ f v = w').card :=
          Finset.sum_congr rfl fun w' _ ↦ (heq w').symm

private noncomputable def dotProductLinearMap {F : Type*} [Field F] {h : ℕ}
    (x : Projectivization F (Fin h → F)) : (Fin h → F) →ₗ[F] F where
  toFun v := dotProduct x.rep v
  map_add' u v := dotProduct_add x.rep u v
  map_smul' a v := dotProduct_smul a x.rep v

private theorem dotProductLinearMap_surjective {F : Type*} [Field F] {h : ℕ}
    (x : Projectivization F (Fin h → F)) :
    Function.Surjective (dotProductLinearMap x) := by
  have hne : ∃ i : Fin h, x.rep i ≠ 0 := by
    by_contra hall; push Not at hall; exact x.rep_ne_zero (funext hall)
  obtain ⟨i, hi⟩ := hne
  intro a
  refine ⟨Pi.single i ((x.rep i)⁻¹ * a), ?_⟩
  change dotProduct x.rep (Pi.single i ((x.rep i)⁻¹ * a)) = a
  rw [dotProduct_single, ← mul_assoc, mul_inv_cancel₀ hi, one_mul]

private noncomputable def dotProductPairLinearMap {F : Type*} [Field F] {h : ℕ}
    (x₁ x₂ : Projectivization F (Fin h → F)) : (Fin h → F) →ₗ[F] F × F where
  toFun v := (dotProduct x₁.rep v, dotProduct x₂.rep v)
  map_add' u v := Prod.ext (dotProduct_add x₁.rep u v) (dotProduct_add x₂.rep u v)
  map_smul' a v := Prod.ext (dotProduct_smul a x₁.rep v) (dotProduct_smul a x₂.rep v)

private theorem dotProductPairLinearMap_surjective {F : Type*} [Field F] {h : ℕ}
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂) :
    Function.Surjective (dotProductPairLinearMap x₁ x₂) := by
  have hi_ex : ∃ i : Fin h, x₁.rep i ≠ 0 := by
    by_contra hall; push Not at hall; exact x₁.rep_ne_zero (funext hall)
  obtain ⟨i, hi⟩ := hi_ex
  have hj_ex : ∃ j : Fin h, x₁.rep i * x₂.rep j - x₂.rep i * x₁.rep j ≠ 0 := by
    by_contra hall; push Not at hall
    have hsmul : (x₂.rep i * (x₁.rep i)⁻¹) • x₁.rep = x₂.rep := by
      funext j
      have hj := sub_eq_zero.mp (hall j)
      simp only [Pi.smul_apply, smul_eq_mul]
      calc x₂.rep i * (x₁.rep i)⁻¹ * x₁.rep j
          = (x₁.rep i)⁻¹ * (x₂.rep i * x₁.rep j) := by ring
        _ = (x₁.rep i)⁻¹ * (x₁.rep i * x₂.rep j) := by rw [← hj]
        _ = x₂.rep j := by rw [← mul_assoc, inv_mul_cancel₀ hi, one_mul]
    have heq : x₂ = x₁ := by
      rw [← Projectivization.mk_rep x₂, ← Projectivization.mk_rep x₁,
        Projectivization.mk_eq_mk_iff']
      exact ⟨x₂.rep i * (x₁.rep i)⁻¹, hsmul⟩
    exact hne heq.symm
  obtain ⟨j, hj⟩ := hj_ex
  set d : F := x₁.rep i * x₂.rep j - x₂.rep i * x₁.rep j
  intro ⟨a, b⟩
  refine ⟨Pi.single i (d⁻¹ * (x₂.rep j * a - x₁.rep j * b)) +
    Pi.single j (d⁻¹ * (x₁.rep i * b - x₂.rep i * a)), Prod.ext ?_ ?_⟩
  · change dotProduct x₁.rep _ = a
    rw [dotProduct_add, dotProduct_single, dotProduct_single]
    have hlin : x₁.rep i * (d⁻¹ * (x₂.rep j * a - x₁.rep j * b)) +
        x₁.rep j * (d⁻¹ * (x₁.rep i * b - x₂.rep i * a)) = d⁻¹ * d * a := by simp only [d]; ring
    rw [hlin, inv_mul_cancel₀ hj, one_mul]
  · change dotProduct x₂.rep _ = b
    rw [dotProduct_add, dotProduct_single, dotProduct_single]
    have hlin : x₂.rep i * (d⁻¹ * (x₂.rep j * a - x₁.rep j * b)) +
        x₂.rep j * (d⁻¹ * (x₁.rep i * b - x₂.rep i * a)) = d⁻¹ * d * b := by simp only [d]; ring
    rw [hlin, inv_mul_cancel₀ hj, one_mul]

/-- Every row of `Matrix.projectiveBGW F h` (`1 ≤ h`) has exactly `|F| ^ (h - 1)` nonzero
entries. -/
theorem card_filter_projectiveBGW_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 1 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    (x : Projectivization F (Fin h → F)) :
    (Finset.univ.filter fun y ↦ projectiveBGW F h x y ≠ 0).card = Fintype.card F ^ (h - 1) := by
  have hfib := card_fiber_of_surjective_linearMap
    (dotProductLinearMap x) (dotProductLinearMap_surjective x) 0
  rw [Fintype.card_fun, Fintype.card_fin] at hfib
  have hqgt : 1 < Fintype.card F := Fintype.one_lt_card
  have hzero : (Finset.univ.filter fun v : Fin h → F ↦ dotProduct x.rep v = 0).card =
      Fintype.card F ^ (h - 1) := by
    apply Nat.mul_left_cancel (Fintype.card_pos (α := F))
    exact hfib.trans (by conv_lhs => rw [← Nat.sub_add_cancel hh, pow_succ'])
  have hcomp := Finset.card_filter_add_card_filter_not
    (s := (Finset.univ : Finset (Fin h → F))) (p := fun v ↦ dotProduct x.rep v = 0)
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin] at hcomp
  have hne_v : (Finset.univ.filter fun v : Fin h → F ↦ dotProduct x.rep v ≠ 0).card =
      Fintype.card F ^ (h - 1) * (Fintype.card F - 1) := by
    have hpow : Fintype.card F ^ h =
        Fintype.card F ^ (h - 1) + Fintype.card F ^ (h - 1) * (Fintype.card F - 1) := by
      rw [← mul_one_add, Nat.add_sub_of_le hqgt.le, ← pow_succ, Nat.sub_add_cancel hh]
    change (Finset.univ.filter fun v : Fin h → F ↦ ¬dotProduct x.rep v = 0).card = _
    omega
  have hmul := card_filter_projectivization_mul_units
    (P := fun v : Fin h → F ↦ dotProduct x.rep v ≠ 0)
    (fun c v ↦ by
      simp only [Units.smul_def, dotProduct_smul, smul_eq_mul, ne_eq, mul_eq_zero,
        Units.ne_zero, false_or])
    (by simp)
  simp only [projectiveBGW_apply]
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt hqgt) (hmul.trans hne_v)

/-- Every column of `Matrix.projectiveBGW F h` (`1 ≤ h`) has exactly `|F| ^ (h - 1)` nonzero
entries. -/
theorem card_filter_projectiveBGW_col_ne_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 1 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    (y : Projectivization F (Fin h → F)) :
    (Finset.univ.filter fun x ↦ projectiveBGW F h x y ≠ 0).card = Fintype.card F ^ (h - 1) := by
  have hcong : (Finset.univ.filter fun x ↦ projectiveBGW F h x y ≠ 0) =
      (Finset.univ.filter fun x ↦ projectiveBGW F h y x ≠ 0) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; rw [projectiveBGW_symm]
  rw [hcong]
  exact card_filter_projectiveBGW_ne_zero hh y

private theorem card_filter_projectivization_pair_image {F : Type*} [Field F] [Fintype F]
    {h : ℕ} (hh : 2 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂)
    (P : (Fin h → F) → Prop) [DecidablePred P]
    (hP : ∀ (c : Fˣ) (v : Fin h → F), P (c • v) ↔ P v) (h0 : ¬ P 0)
    (φ : F → F × F) (hφ : Function.Injective φ)
    (hiff : ∀ v : Fin h → F,
      P v ↔ ∃ b : F, b ≠ 0 ∧ φ b = (dotProduct x₁.rep v, dotProduct x₂.rep v)) :
    (Finset.univ.filter fun y : Projectivization F (Fin h → F) ↦ P y.rep).card =
      Fintype.card F ^ (h - 2) := by
  classical
  let f := dotProductPairLinearMap x₁ x₂
  let S : Finset (F × F) := (Finset.univ.filter (· ≠ (0 : F))).image φ
  have hScard : S.card = Fintype.card F - 1 := by
    rw [Finset.card_image_of_injective _ hφ]
    have herase : Finset.univ.filter (· ≠ (0 : F)) = Finset.univ.erase 0 := by ext b; simp
    rw [herase, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ]
  have hfib : ∀ p : F × F,
      (Finset.univ.filter fun v : Fin h → F ↦ f v = p).card = Fintype.card F ^ (h - 2) := by
    intro p
    have hcard := card_fiber_of_surjective_linearMap f
      (dotProductPairLinearMap_surjective hne) p
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at hcard
    apply Nat.mul_left_cancel (mul_pos (Fintype.card_pos (α := F)) (Fintype.card_pos (α := F)))
    rw [hcard]
    have hpow : Fintype.card F ^ h = Fintype.card F ^ 2 * Fintype.card F ^ (h - 2) := by
      rw [← pow_add, Nat.add_sub_of_le hh]
    rw [hpow, sq]
  have hfilt : (Finset.univ.filter fun v : Fin h → F ↦ P v) =
      (Finset.univ.filter fun v : Fin h → F ↦ f v ∈ S) := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, Finset.mem_image, hiff v, f,
      dotProductPairLinearMap, LinearMap.coe_mk, AddHom.coe_mk]
  have hS_cnt : (Finset.univ.filter fun v : Fin h → F ↦ f v ∈ S).card =
      Fintype.card F ^ (h - 2) * (Fintype.card F - 1) := by
    rw [← Finset.sum_card_fiberwise_eq_card_filter (s := Finset.univ) (t := S) (g := f)]
    calc ∑ p ∈ S, (Finset.univ.filter fun v : Fin h → F ↦ f v = p).card
        = ∑ _p ∈ S, Fintype.card F ^ (h - 2) := Finset.sum_congr rfl fun p _ ↦ hfib p
      _ = Fintype.card F ^ (h - 2) * (Fintype.card F - 1) := by simp [hScard, mul_comm]
  have hmul := card_filter_projectivization_mul_units P hP h0
  rw [hfilt, hS_cnt] at hmul
  exact Nat.mul_right_cancel (Nat.sub_pos_of_lt Fintype.one_lt_card) hmul

/-- For distinct rows `x₁ ≠ x₂` of `Matrix.projectiveBGW F h` (`2 ≤ h`), there are exactly
`|F| ^ (h - 2)` columns `y` where entry `(x₁, y)` is zero and `(x₂, y)` is nonzero. -/
theorem card_filter_projectiveBGW_zero_ne {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 2 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂) :
    (Finset.univ.filter fun y ↦
        projectiveBGW F h x₁ y = 0 ∧ projectiveBGW F h x₂ y ≠ 0).card =
      Fintype.card F ^ (h - 2) := by
  simp only [projectiveBGW_apply]
  refine card_filter_projectivization_pair_image hh hne
    (fun v ↦ dotProduct x₁.rep v = 0 ∧ dotProduct x₂.rep v ≠ 0)
    (fun c v ↦ by
      simp only [Units.smul_def, dotProduct_smul, smul_eq_mul, mul_eq_zero, Units.ne_zero,
        false_or, ne_eq])
    (by simp) (fun b ↦ (0, b)) (fun _ _ h' ↦ (Prod.mk.inj h').2) (fun v ↦ ?_)
  simp only [Prod.mk.injEq]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨dotProduct x₂.rep v, h2, h1.symm, rfl⟩,
    fun ⟨b, hb, h1, h2⟩ ↦ ⟨h1.symm, h2 ▸ hb⟩⟩

/-- For distinct rows `x₁ ≠ x₂` of `Matrix.projectiveBGW F h` (`2 ≤ h`), there are exactly
`|F| ^ (h - 2)` columns `y` where entry `(x₁, y)` is nonzero and `(x₂, y)` is zero. -/
theorem card_filter_projectiveBGW_ne_zero_zero {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 2 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂) :
    (Finset.univ.filter fun y ↦
        projectiveBGW F h x₁ y ≠ 0 ∧ projectiveBGW F h x₂ y = 0).card =
      Fintype.card F ^ (h - 2) := by
  have hcong : (Finset.univ.filter fun y ↦
        projectiveBGW F h x₁ y ≠ 0 ∧ projectiveBGW F h x₂ y = 0) =
      (Finset.univ.filter fun y ↦
        projectiveBGW F h x₂ y = 0 ∧ projectiveBGW F h x₁ y ≠ 0) := by
    ext y; simp [and_comm]
  rw [hcong]
  exact card_filter_projectiveBGW_zero_ne hh hne.symm

/-- Balanced ratio property of `Matrix.projectiveBGW F h` (`2 ≤ h`): for any distinct rows
`x₁ ≠ x₂` and any unit `g : Fˣ`, there are exactly `|F| ^ (h - 2)` columns `y` where both entries
are nonzero and `(projectiveBGW F h x₁ y) * (projectiveBGW F h x₂ y)⁻¹ = g`. -/
theorem card_filter_projectiveBGW_ratio {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {h : ℕ} (hh : 2 ≤ h) [Fintype (Projectivization F (Fin h → F))]
    {x₁ x₂ : Projectivization F (Fin h → F)} (hne : x₁ ≠ x₂) (g : Fˣ) :
    (Finset.univ.filter fun y ↦
        projectiveBGW F h x₁ y ≠ 0 ∧ projectiveBGW F h x₂ y ≠ 0 ∧
        projectiveBGW F h x₁ y * (projectiveBGW F h x₂ y)⁻¹ = (g : F)).card =
      Fintype.card F ^ (h - 2) := by
  simp only [projectiveBGW_apply]
  refine card_filter_projectivization_pair_image hh hne
    (fun v ↦ dotProduct x₁.rep v ≠ 0 ∧ dotProduct x₂.rep v ≠ 0 ∧
      dotProduct x₁.rep v * (dotProduct x₂.rep v)⁻¹ = (g : F))
    (fun c v ↦ by
      simp only [Units.smul_def, dotProduct_smul, smul_eq_mul, ne_eq, mul_eq_zero,
        Units.ne_zero, false_or]
      have hc : (c : F) ≠ 0 := c.ne_zero
      have hrat : ((c : F) * dotProduct x₁.rep v) * ((c : F) * dotProduct x₂.rep v)⁻¹ =
          dotProduct x₁.rep v * (dotProduct x₂.rep v)⁻¹ := by rw [mul_inv]; field_simp [hc]
      rw [hrat])
    (by simp) (fun b ↦ ((g : F) * b, b)) (fun _ _ h' ↦ (Prod.mk.inj h').2) (fun v ↦ ?_)
  simp only [Prod.mk.injEq]
  constructor
  · rintro ⟨_, h2, hrat⟩
    exact ⟨dotProduct x₂.rep v, h2, by rw [← hrat, mul_assoc, inv_mul_cancel₀ h2, mul_one], rfl⟩
  · rintro ⟨b, hb, h1, h2⟩
    rw [← h1, ← h2]
    exact ⟨mul_ne_zero g.ne_zero hb, hb, by rw [mul_assoc, mul_inv_cancel₀ hb, mul_one]⟩

/-- Concrete witness: the projective line `ℙ¹(𝔽₃)` has exactly `4` points. -/
theorem card_projectivization_fin_two_zmod_three :
    Nat.card (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) = 4 := by
  have : Fintype (Projectivization (ZMod 3) (Fin 2 → ZMod 3)) := Fintype.ofFinite _
  rw [Nat.card_eq_fintype_card, card_projectivization_fin_eq_sum (ZMod 3) 2]
  simp

end ProjectiveBGW

end PaperLib.Matrix

namespace PaperLib.Finset

section PaleyHadamard

open scoped _root_.Matrix

private def paleyConference (F : Type*) [Field F] [Fintype F] [DecidableEq F] :
    Matrix (Option F) (Option F) ℤ :=
  Matrix.of fun a b ↦
    match a, b with
    | none, none => 0
    | none, some _ => 1
    | some _, none => if Fintype.card F % 4 = 1 then 1 else -1
    | some x, some y => quadraticChar F (y - x)

private theorem paleyConference_diag {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (a : Option F) : paleyConference F a a = 0 := by
  cases a <;> simp [paleyConference]

private theorem paleyConference_offDiag_pm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {a b : Option F} (hab : a ≠ b) :
    paleyConference F a b = 1 ∨ paleyConference F a b = -1 := by
  cases a with
  | none =>
    cases b with
    | none => exact absurd rfl hab
    | some _ => left; rfl
  | some x =>
    cases b with
    | none => simp only [paleyConference, Matrix.of_apply]; split_ifs <;> simp
    | some y =>
      have hxy : y - x ≠ 0 := sub_ne_zero.mpr (fun h ↦ hab (congrArg some h.symm))
      simp only [paleyConference, Matrix.of_apply, quadraticChar_apply, quadraticCharFun, hxy,
        ↓reduceIte]
      split_ifs <;> simp

private theorem paleyConference_mul_transpose {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) :
    paleyConference F * (paleyConference F)ᵀ =
      (Fintype.card F : ℤ) • (1 : Matrix (Option F) _ ℤ) := by
  have hsum0 : ∀ x : F, ∑ z : F, quadraticChar F (z - x) = 0 := by
    intro x
    have hR := FiniteField.sum_paleySeidelMatrix_col hF x
    simp only [FiniteField.paleySeidelMatrix_apply, Finset.sum_neg_distrib, neg_eq_zero] at hR
    exact_mod_cast hR
  have hsum2 : ∀ x y : F,
      ∑ z : F, quadraticChar F (z - x) * quadraticChar F (z - y) =
        (if x = y then (Fintype.card F : ℤ) else 0) - 1 := by
    intro x y
    have hmat := congrFun (congrFun (FiniteField.paleySeidelMatrix_transpose_mul_self hF) x) y
    simp only [Matrix.mul_apply, Matrix.transpose_apply, FiniteField.paleySeidelMatrix_apply,
      neg_mul_neg, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply, mul_ite, mul_one, mul_zero] at hmat
    exact_mod_cast hmat
  ext a b
  rw [Matrix.mul_apply, Fintype.sum_option, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
  cases a with
  | none =>
    cases b with
    | none => simp [paleyConference]
    | some y =>
      simp only [Matrix.transpose_apply, paleyConference, Matrix.of_apply, zero_mul, one_mul,
        zero_add, reduceCtorEq, ↓reduceIte, mul_zero]
      exact hsum0 y
  | some x =>
    cases b with
    | none =>
      simp only [Matrix.transpose_apply, paleyConference, Matrix.of_apply, mul_zero, mul_one,
        zero_add, reduceCtorEq, ↓reduceIte]
      exact hsum0 x
    | some y =>
      have hs : (if Fintype.card F % 4 = 1 then (1 : ℤ) else -1) *
          (if Fintype.card F % 4 = 1 then (1 : ℤ) else -1) = 1 := by
        split_ifs <;> norm_num
      simp only [Matrix.transpose_apply, paleyConference, Matrix.of_apply, hs, hsum2 x y,
        Option.some.injEq, mul_ite, mul_one, mul_zero]
      omega

private theorem paleyConference_transpose_of_mod_four_eq_one
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F % 4 = 1) :
    (paleyConference F)ᵀ = paleyConference F := by
  ext a b
  cases a with
  | none => cases b with | none => rfl | some _ => simp [paleyConference, hF]
  | some x =>
    cases b with
    | none => simp [paleyConference, hF]
    | some y =>
      have hsym := congrFun (congrFun (FiniteField.isSymm_paleySeidelMatrix hF) x) y
      simp only [Matrix.transpose_apply, FiniteField.paleySeidelMatrix_apply, neg_inj] at hsym
      simp only [Matrix.transpose_apply, paleyConference, Matrix.of_apply]
      exact_mod_cast hsym.symm

private theorem paleyConference_transpose_of_mod_four_eq_three
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] (hF : Fintype.card F % 4 = 3) :
    (paleyConference F)ᵀ = -paleyConference F := by
  ext a b
  cases a with
  | none => cases b with | none => simp [paleyConference] | some _ => simp [paleyConference, hF]
  | some x =>
    cases b with
    | none => simp [paleyConference, hF]
    | some y =>
      have hskew := congrFun
        (congrFun (FiniteField.paleySeidelMatrix_transpose_of_card_mod_four_eq_three hF) x) y
      simp only [Matrix.transpose_apply, Matrix.neg_apply, FiniteField.paleySeidelMatrix_apply,
        neg_neg] at hskew
      simp only [Matrix.transpose_apply, Matrix.neg_apply, paleyConference, Matrix.of_apply]
      have h' : (quadraticChar F (x - y) : ℝ) = -(quadraticChar F (y - x) : ℝ) := by linarith
      exact_mod_cast h'

private theorem mem_unitary_int_of_eq_one_or_neg_one {z : ℤ} (hz : z = 1 ∨ z = -1) :
    z ∈ unitary ℤ := by
  rw [Unitary.mem_iff]
  rcases hz with rfl | rfl <;> simp

private theorem exists_isHadamard_paley_double {F : Type*} [Field F] [Fintype F]
    (hodd : Odd (Fintype.card F)) (hchar : ringChar F ≠ 2) :
    ∃ H : Matrix (Fin (2 * (Fintype.card F + 1))) (Fin (2 * (Fintype.card F + 1))) ℤ,
      H.IsHadamard := by
  classical
  set C := paleyConference F
  have hCCt : C * Cᵀ = (Fintype.card F : ℤ) • (1 : Matrix (Option F) _ ℤ) :=
    paleyConference_mul_transpose hchar
  have hmod : Fintype.card F % 4 = 1 ∨ Fintype.card F % 4 = 3 := by
    obtain ⟨t, ht⟩ := hodd; omega
  have hpm_add : ∀ a b : Option F, (C + 1) a b = 1 ∨ (C + 1) a b = -1 := by
    intro a b
    by_cases hab : a = b
    · subst hab; left; simp [C, paleyConference_diag]
    · simp only [Matrix.add_apply, Matrix.one_apply_ne hab, add_zero]
      exact paleyConference_offDiag_pm hab
  have hpm_sub : ∀ a b : Option F, (C - 1) a b = 1 ∨ (C - 1) a b = -1 := by
    intro a b
    by_cases hab : a = b
    · subst hab; right; simp [C, paleyConference_diag]
    · simp only [Matrix.sub_apply, Matrix.one_apply_ne hab, sub_zero]
      exact paleyConference_offDiag_pm hab
  rcases hmod with h1 | h3
  · have hsym : Cᵀ = C := paleyConference_transpose_of_mod_four_eq_one h1
    have hCC : C * C = (Fintype.card F : ℤ) • (1 : Matrix (Option F) _ ℤ) := by
      simpa [hsym] using hCCt
    let H0 : Matrix (Option F ⊕ Option F) (Option F ⊕ Option F) ℤ :=
      Matrix.fromBlocks (C + 1) (C - 1) (C - 1) (-(C + 1))
    have hH0_entry : ∀ i j, H0 i j ∈ unitary ℤ := by
      intro i j
      apply mem_unitary_int_of_eq_one_or_neg_one
      cases i with
      | inl a => cases j with | inl b => exact hpm_add a b | inr b => exact hpm_sub a b
      | inr a =>
        cases j with
        | inl b => exact hpm_sub a b
        | inr b =>
          change (-(C + 1)) a b = 1 ∨ (-(C + 1)) a b = -1
          rw [Matrix.neg_apply]
          rcases hpm_add a b with h | h <;> simp [h]
    have hH0_conj : H0ᴴ = H0 := by
      change H0ᵀ = H0
      simp only [H0, Matrix.fromBlocks_transpose, Matrix.transpose_add, Matrix.transpose_sub,
        Matrix.transpose_neg, Matrix.transpose_one, hsym]
    have hH0_mul : H0 * H0ᴴ =
        (Fintype.card (Option F ⊕ Option F) : ℤ) • (1 : Matrix (Option F ⊕ Option F) _ ℤ) := by
      rw [hH0_conj]; simp only [H0, Matrix.fromBlocks_multiply]
      have hdiag : (C + 1) * (C + 1) + (C - 1) * (C - 1) =
          (2 * (Fintype.card F + 1) : ℤ) • (1 : Matrix (Option F) _ ℤ) := by
        have hexp : (C + 1) * (C + 1) + (C - 1) * (C - 1) = (2 : ℤ) • (C * C + 1) := by
          noncomm_ring
        rw [hexp, hCC]
        ext a b
        simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
        split_ifs <;> ring
      have hdiag' : (C - 1) * (C - 1) + -(C + 1) * -(C + 1) =
          (2 * (Fintype.card F + 1) : ℤ) • (1 : Matrix (Option F) _ ℤ) := by
        rw [neg_mul_neg, add_comm]; exact hdiag
      rw [hdiag, hdiag', show (C + 1) * (C - 1) + (C - 1) * -(C + 1) = 0 by noncomm_ring,
        show (C - 1) * (C + 1) + -(C + 1) * (C - 1) = 0 by noncomm_ring]
      ext i j
      cases i <;> cases j <;>
        simp only [Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
          Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.smul_apply,
          Matrix.zero_apply, Matrix.one_apply, smul_eq_mul, Fintype.card_sum,
          Fintype.card_option, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, ↓reduceIte,
          mul_zero] <;> push_cast <;> split_ifs <;> ring
    have hH0 : H0.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose hH0_entry hH0_mul
      (isRegular_iff_ne_zero.mpr (by positivity))
    let e := Fintype.equivFinOfCardEq (show Fintype.card (Option F ⊕ Option F) =
      2 * (Fintype.card F + 1) by simp [Fintype.card_sum, Fintype.card_option]; omega)
    exact ⟨Matrix.reindex e e H0, hH0.reindex e e⟩
  · have hskew : Cᵀ = -C := paleyConference_transpose_of_mod_four_eq_three h3
    let H1 : Matrix (Option F) (Option F) ℤ := C + 1
    have hH1_mul : H1 * H1ᴴ = (Fintype.card (Option F) : ℤ) • (1 : Matrix (Option F) _ ℤ) := by
      change (C + 1) * (C + 1)ᵀ = _
      rw [Matrix.transpose_add, Matrix.transpose_one, hskew,
        show (C + 1) * (-C + 1) = C * (-C) + 1 by noncomm_ring, ← hskew, hCCt]
      ext a b
      simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        Fintype.card_option]
      push_cast; split_ifs <;> ring
    have hH1 : H1.IsHadamard := Matrix.IsHadamard.of_mul_conjTranspose
      (fun i j ↦ mem_unitary_int_of_eq_one_or_neg_one (hpm_add i j)) hH1_mul
      (isRegular_iff_ne_zero.mpr (by positivity))
    let e := Fintype.equivFinOfCardEq (Fintype.card_option : Fintype.card (Option F) = _)
    exact ⟨Matrix.sylvesterDouble (Matrix.reindex e e H1), (hH1.reindex e e).sylvesterDouble⟩

/-- **Paley Hadamard `2`-design existence**: for every odd prime power `q`, there exists a
symmetric `(2 * q + 1, q, (q - 1) / 2)`-BIBD on `Fin (2 * q + 1)`. -/
theorem exists_isSymmetricBIBD_paleyHadamard {q : ℕ} (hq : IsPrimePow q) (hodd : Odd q) :
    ∃ B : Finset (Finset (Fin (2 * q + 1))), B.IsSymmetricBIBD (2 * q + 1) q ((q - 1) / 2) := by
  rw [isPrimePow_def] at hq
  obtain ⟨p, k, hp_prime, hk_pos, hpk⟩ := hq
  have hp : Nat.Prime p := Nat.prime_iff.mpr hp_prime
  have : Fact p.Prime := ⟨hp⟩
  classical
  let F := GaloisField p k
  have : Fintype F := Fintype.ofFinite F
  have hFcard : Fintype.card F = q := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p k hk_pos.ne', hpk]
  have hp_ne_two : p ≠ 2 := by
    rintro rfl
    exact (Nat.not_even_iff_odd.mpr hodd)
      (hpk ▸ even_iff_two_dvd.mpr (dvd_pow_self 2 hk_pos.ne'))
  obtain ⟨H, hH⟩ := exists_isHadamard_paley_double (hFcard ▸ hodd)
    (by rw [ringChar.eq F p]; exact hp_ne_two)
  have hq3 : 3 ≤ q := by
    have hp3 : 3 ≤ p := by have := hp.two_le; omega
    calc 3 ≤ p := hp3
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk_pos
      _ = q := hpk
  set m : ℕ := (q + 1) / 2
  obtain ⟨t, ht⟩ := hodd
  have hm : 2 ≤ m := by omega
  have h4m : 2 * (Fintype.card F + 1) = 4 * m := by rw [hFcard]; omega
  rw [show 2 * q + 1 = 4 * m - 1 by omega, show (q - 1) / 2 = m - 1 by omega,
    show q = 2 * m - 1 by omega]
  exact (Matrix.exists_isHadamard_iff_exists_isSymmetricBIBD hm).mp
    ⟨Matrix.reindex (finCongr h4m) (finCongr h4m) H, hH.reindex _ _⟩

/-- Concrete non-prime odd prime-power witness (`q = 9 = 3²`): existence of a symmetric
`(19, 9, 4)`-BIBD. -/
theorem exists_isSymmetricBIBD_paleyHadamard_nine :
    ∃ B : Finset (Finset (Fin 19)), B.IsSymmetricBIBD 19 9 4 := by
  have hq : IsPrimePow 9 := by
    rw [isPrimePow_def]
    exact ⟨3, 2, Nat.prime_iff.mp (by decide), by omega, by norm_num⟩
  simpa using exists_isSymmetricBIBD_paleyHadamard hq ⟨4, by omega⟩

/-- Concrete `q ≡ 3 (mod 4)` witness (`q = 3`): existence of a symmetric `(7, 3, 1)`-BIBD. -/
theorem exists_isSymmetricBIBD_paleyHadamard_three :
    ∃ B : Finset (Finset (Fin 7)), B.IsSymmetricBIBD 7 3 1 := by
  have hq : IsPrimePow 3 := Nat.Prime.isPrimePow (by decide)
  simpa using exists_isSymmetricBIBD_paleyHadamard hq ⟨1, by omega⟩

end PaleyHadamard

end PaperLib.Finset
