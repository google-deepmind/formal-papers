/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldEuler

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Jet Truncations, Line-Adapted Frames, and 1-Variable Bézout CRT

Defines finite jet truncations `jetTrunc` and `lineJetTrunc`, vanishing orders `VanishOrder`,
fixed line-adapted frames `lineFrame` independent of the basepoint, coordinate equivalences
`lineCoordEquiv`, transition formulas to `stdFrame`, and 1-variable Bézout partitions of unity
used to bound `dim_ℂ (orbifoldCoker A n)_{(X₂)}`.
-/

@[expose] public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

/-! ### Part 1: Jet index sets, truncations, and affine coordinate changes -/

/-- Index set of monomials `(a, b)` of total degree `< N`. -/
def jetIdx (N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range N ×ˢ Finset.range N).filter fun ab ↦ ab.1 + ab.2 < N

/-- Index set of monomials `(a, b)` with `a < c` and `a + b < N`. -/
def lineJetIdx (c N : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range c ×ˢ Finset.range N).filter fun ab ↦ ab.1 + ab.2 < N

private lemma card_lineJetIdx_eq_sum (c N : ℕ) :
    (lineJetIdx c N).card = ∑ a ∈ Finset.range c, (N - a) := by
  classical
  have hbi : lineJetIdx c N =
      (Finset.range c).biUnion fun a ↦ (Finset.range (N - a)).image fun b ↦ (a, b) := by
    ext ⟨a, b⟩
    simp only [lineJetIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
      Finset.mem_biUnion, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, _⟩, hab⟩; exact ⟨a, ha, b, by omega, rfl, rfl⟩
    · rintro ⟨a', ha', b', hb', rfl, rfl⟩; exact ⟨⟨ha', by omega⟩, by omega⟩
  rw [hbi, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), Finset.card_range]
  · intro a₁ _ a₂ _ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    rintro ⟨x, y⟩ h1 h2
    rcases Finset.mem_image.mp h1 with ⟨_, _, hx1⟩
    rcases Finset.mem_image.mp h2 with ⟨_, _, hx2⟩
    exact hne ((Prod.mk.inj hx1).1.trans (Prod.mk.inj hx2).1.symm)

theorem two_mul_card_lineJetIdx {c N : ℕ} (hcN : c ≤ N) :
    2 * ((lineJetIdx c N).card : ℤ) = (c : ℤ) * (2 * (N : ℤ) - (c : ℤ) + 1) := by
  rw [card_lineJetIdx_eq_sum]
  induction c with
  | zero => simp
  | succ c ih =>
    rw [Finset.sum_range_succ, Nat.cast_add, mul_add, ih (by omega)]
    have hsub : ((N - c : ℕ) : ℤ) = (N : ℤ) - (c : ℤ) := Int.ofNat_sub (by omega)
    rw [hsub]; push_cast; ring

theorem two_mul_card_jetIdx (N : ℕ) :
    2 * ((jetIdx N).card : ℤ) = (N : ℤ) * ((N : ℤ) + 1) := by
  have heq : jetIdx N = lineJetIdx N N := rfl
  rw [heq, two_mul_card_lineJetIdx le_rfl]; ring

/-- Order-`< N` Taylor jet truncation map on two-variable polynomials. -/
noncomputable def jetTrunc (N : ℕ) : Poly2 →ₗ[ℂ] (jetIdx N → ℂ) where
  toFun q ab := q.coeff (Finsupp.single 0 ab.val.1 + Finsupp.single 1 ab.val.2)
  map_add' p q := funext fun _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, add_apply]; rfl
  map_smul' c q := funext fun _ ↦ AddMonoidAlgebra.coeff_smul_apply _ _ _

/-- Order-`< N` Taylor jet truncation restricted to `x`-degree `< c`. -/
noncomputable def lineJetTrunc (c N : ℕ) : Poly2 →ₗ[ℂ] (lineJetIdx c N → ℂ) where
  toFun q ab := q.coeff (Finsupp.single 0 ab.val.1 + Finsupp.single 1 ab.val.2)
  map_add' p q := funext fun _ ↦ by
    rw [AddMonoidAlgebra.coeff_add, add_apply]; rfl
  map_smul' c q := funext fun _ ↦ AddMonoidAlgebra.coeff_smul_apply _ _ _

theorem lineJetTrunc_surjective (c N : ℕ) : Function.Surjective (lineJetTrunc c N) := by
  classical
  intro v
  refine ⟨∑ ab : lineJetIdx c N,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) ab.val.1 + Finsupp.single 1 ab.val.2)
        (v ab), ?_⟩
  funext ab0
  change (∑ ab : lineJetIdx c N,
      MvPolynomial.monomial (Finsupp.single (0 : Fin 2) ab.val.1 + Finsupp.single 1 ab.val.2)
        (v ab)).coeff
      (Finsupp.single (0 : Fin 2) ab0.val.1 + Finsupp.single 1 ab0.val.2) = v ab0
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ ab : lineJetIdx c N,
      (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) ab.val.1 + Finsupp.single 1 ab.val.2)
          (v ab)).coeff
        (Finsupp.single (0 : Fin 2) ab0.val.1 + Finsupp.single 1 ab0.val.2) =
      if ab = ab0 then v ab0 else 0 := by
    intro ab
    rw [MvPolynomial.coeff_monomial]
    by_cases h : ab = ab0
    · subst h; simp
    · have hne : ¬ (Finsupp.single (0 : Fin 2) ab.val.1 + Finsupp.single 1 ab.val.2 =
          Finsupp.single (0 : Fin 2) ab0.val.1 + Finsupp.single 1 ab0.val.2) := by
        intro heq; apply h; apply Subtype.ext; apply Prod.ext
        · simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
        · simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
      simp only [Ne.symm hne, ↓reduceIte, h]
  calc ∑ ab : lineJetIdx c N,
        (MvPolynomial.monomial (Finsupp.single (0 : Fin 2) ab.val.1 + Finsupp.single 1 ab.val.2)
            (v ab)).coeff
          (Finsupp.single (0 : Fin 2) ab0.val.1 + Finsupp.single 1 ab0.val.2)
      = ∑ ab : lineJetIdx c N, if ab = ab0 then v ab0 else 0 :=
        Finset.sum_congr rfl fun ab _ ↦ hterm ab
    _ = v ab0 := by simp

/-- Predicate that a two-variable polynomial vanishes to order at least `N` at `(0, 0)`. -/
def VanishOrder (N : ℕ) (q : Poly2) : Prop :=
  ∀ e : Fin 2 →₀ ℕ, e 0 + e 1 < N → q.coeff e = 0

private lemma fin2_finsupp_eq (e : Fin 2 →₀ ℕ) :
    e = Finsupp.single 0 (e 0) + Finsupp.single 1 (e 1) := by
  ext j; fin_cases j <;> simp

theorem vanishOrder_iff_jetTrunc (N : ℕ) (q : Poly2) :
    VanishOrder N q ↔ jetTrunc N q = 0 := by
  constructor
  · intro h; funext ab
    have hab : ab.val.1 + ab.val.2 < N := (Finset.mem_filter.mp ab.property).2
    let m : Fin 2 →₀ ℕ := Finsupp.single 0 ab.val.1 + Finsupp.single 1 ab.val.2
    have hdeg : m 0 + m 1 < N := by simpa [m] using hab
    exact h m hdeg
  · intro h e he
    have hmem : (e 0, e 1) ∈ jetIdx N := by
      simp only [jetIdx, Finset.mem_filter, Finset.mem_product, Finset.mem_range]
      exact ⟨⟨by omega, by omega⟩, he⟩
    have h0 := congr_fun h ⟨(e 0, e 1), hmem⟩
    rw [fin2_finsupp_eq e]
    exact h0

private lemma vanishOrder_add {N : ℕ} {p q : Poly2} (hp : VanishOrder N p) (hq : VanishOrder N q) :
    VanishOrder N (p + q) := fun e he ↦ by
  rw [AddMonoidAlgebra.coeff_add, add_apply]
  change p.coeff e + q.coeff e = 0
  rw [hp e he, hq e he, add_zero]

theorem vanishOrder_smul {N : ℕ} (c : ℂ) {q : Poly2} (hq : VanishOrder N q) :
    VanishOrder N (c • q) := fun e he ↦ by
  rw [AddMonoidAlgebra.coeff_smul_apply, hq e he, smul_zero]

theorem vanishOrder_sum {N : ℕ} {α : Type*} (s : Finset α) (f : α → Poly2)
    (hf : ∀ x ∈ s, VanishOrder N (f x)) : VanishOrder N (∑ x ∈ s, f x) := fun e he ↦ by
  rw [MvPolynomial.coeff_sum]
  exact Finset.sum_eq_zero fun x hx ↦ hf x hx e he

theorem lineJetTrunc_eq_zero_of_vanishOrder (c N : ℕ) {q : Poly2} (hq : VanishOrder N q) :
    lineJetTrunc c N q = 0 := by
  funext ab
  have hab : ab.val.1 + ab.val.2 < N := (Finset.mem_filter.mp ab.property).2
  let m : Fin 2 →₀ ℕ := Finsupp.single 0 ab.val.1 + Finsupp.single 1 ab.val.2
  exact hq m (by simpa [m] using hab)

theorem lineJetTrunc_eq_zero_of_X0_pow_dvd (c N : ℕ) {q : Poly2}
    (hdvd : MvPolynomial.X 0 ^ c ∣ q) : lineJetTrunc c N q = 0 := by
  rcases hdvd with ⟨r, rfl⟩
  funext ab
  have ha : ab.val.1 < c := (Finset.mem_range.mp (Finset.mem_product.mp
    (Finset.mem_filter.mp ab.property).1).1)
  change (MvPolynomial.X 0 ^ c * r).coeff (Finsupp.single 0 ab.val.1 +
      Finsupp.single 1 ab.val.2) = 0
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hadd := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) (Finset.mem_antidiagonal.mp hx)
  simp only [FunLike.coe_add, Pi.add_apply, Finsupp.single_eq_same,
    Finsupp.single_eq_of_ne (by decide : (0 : Fin 2) ≠ 1), add_zero] at hadd
  have hmon : (MvPolynomial.X (0 : Fin 2) : Poly2) ^ c =
      MvPolynomial.monomial (Finsupp.single 0 c) 1 := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : Poly2) ^ e) (pow_zero _),
      map_one, one_mul]
  rw [hmon, MvPolynomial.coeff_monomial]
  have hne : x.1 ≠ Finsupp.single (0 : Fin 2) c := by
    intro heq
    have h0 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) heq
    simp only [Finsupp.single_eq_same] at h0; omega
  simp [hne]

theorem vanishOrder_of_X1_pow_dvd (N : ℕ) {q : Poly2} (hdvd : MvPolynomial.X 1 ^ N ∣ q) :
    VanishOrder N q := by
  rcases hdvd with ⟨r, rfl⟩
  intro e he
  rw [MvPolynomial.coeff_mul]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  have hadd := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) (Finset.mem_antidiagonal.mp hx)
  simp only [FunLike.coe_add, Pi.add_apply] at hadd
  have hmon : (MvPolynomial.X (1 : Fin 2) : Poly2) ^ N =
      MvPolynomial.monomial (Finsupp.single 1 N) 1 := by
    rw [MvPolynomial.monomial_eq,
      Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : Poly2) ^ e) (pow_zero _),
      map_one, one_mul]
  rw [hmon, MvPolynomial.coeff_monomial]
  have hne : x.1 ≠ Finsupp.single (1 : Fin 2) N := by
    intro heq
    have h1 := congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) heq
    simp only [Finsupp.single_eq_same] at h1; omega
  simp [hne]

/-- Translation automorphism `(x, y) ↦ (x + x0, y + y0)` on `Poly2`. -/
noncomputable def shiftToOrigin (x0 y0 : ℂ) : Poly2 ≃ₐ[ℂ] Poly2 :=
  AlgEquiv.ofAlgHom
    (MvPolynomial.aeval ![MvPolynomial.X 0 + MvPolynomial.C x0,
      MvPolynomial.X 1 + MvPolynomial.C y0])
    (MvPolynomial.aeval ![MvPolynomial.X 0 - MvPolynomial.C x0,
      MvPolynomial.X 1 - MvPolynomial.C y0])
    (MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp)
    (MvPolynomial.algHom_ext fun j ↦ by fin_cases j <;> simp)

/-- Translation automorphism `(x, y) ↦ (x, y + lam)` along the second coordinate on `Poly2`. -/
noncomputable def shiftY (lam : ℂ) : Poly2 ≃ₐ[ℂ] Poly2 := shiftToOrigin 0 lam

@[simp] theorem shiftY_X0 (lam : ℂ) : shiftY lam (MvPolynomial.X 0) = MvPolynomial.X 0 := by
  simp [shiftY, shiftToOrigin]

@[simp] theorem shiftY_X1 (lam : ℂ) :
    shiftY lam (MvPolynomial.X 1) = MvPolynomial.X 1 + MvPolynomial.C lam := by
  simp [shiftY, shiftToOrigin]

theorem shiftY_X1_sub (lam : ℂ) :
    shiftY lam (MvPolynomial.X 1 - MvPolynomial.C lam) = MvPolynomial.X 1 := by
  simp [shiftY, shiftToOrigin]

private noncomputable def linMap2 (a00 a01 a10 a11 : ℂ) : Poly2 →ₐ[ℂ] Poly2 :=
  MvPolynomial.aeval
    ![MvPolynomial.C a00 * MvPolynomial.X 0 + MvPolynomial.C a01 * MvPolynomial.X 1,
      MvPolynomial.C a10 * MvPolynomial.X 0 + MvPolynomial.C a11 * MvPolynomial.X 1]

private lemma vanishOrder_of_isHomogeneous {N k : ℕ} (hk : N ≤ k) {P : Poly2}
    (hP : P.IsHomogeneous k) : VanishOrder N P := by
  intro e he
  by_contra hne
  have hdeg := hP hne
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hdeg
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
  omega

private lemma vanishOrder_linMap2 (N : ℕ) (a00 a01 a10 a11 : ℂ) {q : Poly2}
    (hq : VanishOrder N q) : VanishOrder N (linMap2 a00 a01 a10 a11 q) := by
  classical
  have hL : ∀ (c0 c1 : ℂ), (MvPolynomial.C c0 * MvPolynomial.X 0 +
      MvPolynomial.C c1 * MvPolynomial.X 1 : Poly2).IsHomogeneous 1 := fun c0 c1 ↦ by
    have h0 : (MvPolynomial.C c0 * MvPolynomial.X (0 : Fin 2) : Poly2).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c0).mul (MvPolynomial.isHomogeneous_X ℂ 0)
    have h1 : (MvPolynomial.C c1 * MvPolynomial.X (1 : Fin 2) : Poly2).IsHomogeneous 1 := by
      simpa using (MvPolynomial.isHomogeneous_C (Fin 2) c1).mul (MvPolynomial.isHomogeneous_X ℂ 1)
    exact h0.add h1
  conv_rhs => rw [q.as_sum, map_sum]
  refine vanishOrder_sum q.support _ fun e he ↦ ?_
  have hge : N ≤ e 0 + e 1 := by
    by_contra hlt; exact MvPolynomial.mem_support_iff.mp he (hq e (by omega))
  rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
    MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
    Fin.prod_univ_two, map_mul, map_pow, map_pow]
  have hhom : (MvPolynomial.C (q.coeff e) *
      ((linMap2 a00 a01 a10 a11 (MvPolynomial.X 0)) ^ (e 0) *
        (linMap2 a00 a01 a10 a11 (MvPolynomial.X 1)) ^ (e 1))).IsHomogeneous (e 0 + e 1) := by
    have h0 := ((hL a00 a01).pow (e 0))
    have h1 := ((hL a10 a11).pow (e 1))
    have h01 := (MvPolynomial.isHomogeneous_C (Fin 2) (q.coeff e)).mul (h0.mul h1)
    simpa only [linMap2, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      one_mul, zero_add] using h01
  exact vanishOrder_of_isHomogeneous hge hhom

/-! ### Part 2: Fixed line-adapted frames, `stdFrame` comparison, and 1-variable Bézout CRT -/

/-- Fixed line-adapted `LinearFrame` preserving `X₂` as the third frame form. -/
noncomputable def lineFrame {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    LinearFrame (A.forms i) := by
  classical
  let a0 := A.forms i 0
  let a1 := A.forms i 1
  let a2 := A.forms i 2
  exact if h0 : a0 ≠ 0 then
    { M := Matrix.of ![![a0, a1, a2], ![0, 1, 0], ![0, 0, 1]],
      B := Matrix.of ![![a0⁻¹, -a1 * a0⁻¹, -a2 * a0⁻¹], ![0, 1, 0], ![0, 0, 1]],
      row0 := fun j ↦ by fin_cases j <;> simp [a0, a1, a2],
      mul_MB := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h0] <;> ring,
      mul_BM := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h0] <;> ring }
  else
    have h1 : a1 ≠ 0 := (A.not_Z i).resolve_left h0
    have h0eq : a0 = 0 := not_not.mp h0
    { M := Matrix.of ![![0, a1, a2], ![1, 0, 0], ![0, 0, 1]],
      B := Matrix.of ![![0, 1, 0], ![a1⁻¹, 0, -a2 * a1⁻¹], ![0, 0, 1]],
      row0 := fun j ↦ by fin_cases j <;> simp [a0, a1, a2, h0eq],
      mul_MB := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h1]; ring,
      mul_BM := by
        ext r c; fin_cases r <;> fin_cases c <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;> field_simp [h1]; ring }

theorem lineFrame_form2 {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    (lineFrame A i).form 2 = MvPolynomial.X 2 := by
  classical
  change linearFormPoly ((lineFrame A i).M 2) = MvPolynomial.X 2
  dsimp only [lineFrame]
  split_ifs <;> simp [linearFormPoly_def]

theorem lineFrame_B2 {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    (lineFrame A i).B 2 0 = 0 ∧ (lineFrame A i).B 2 1 = 0 := by
  classical
  dsimp only [lineFrame]
  split_ifs <;> simp

/-- Affine coordinate equivalence on `Poly2` mapping the `i`-th line form to `X 0`. -/
noncomputable def lineCoordEquiv {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    Poly2 ≃ₐ[ℂ] Poly2 := by
  classical
  let a0 := A.forms i 0
  let a1 := A.forms i 1
  let a2 := A.forms i 2
  exact if h0 : a0 ≠ 0 then
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![(MvPolynomial.X 0 - MvPolynomial.C a1 * MvPolynomial.X 1 -
        MvPolynomial.C a2) * MvPolynomial.C a0⁻¹, MvPolynomial.X 1])
      (MvPolynomial.aeval ![MvPolynomial.C a0 * MvPolynomial.X 0 +
        MvPolynomial.C a1 * MvPolynomial.X 1 + MvPolynomial.C a2, MvPolynomial.X 1])
      (MvPolynomial.algHom_ext fun j ↦ by
        fin_cases j
        · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, map_add, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, Matrix.cons_val_one]
          have hc : (MvPolynomial.C a0 * MvPolynomial.C a0⁻¹ : Poly2) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h0, map_one]
          linear_combination
            (MvPolynomial.X 0 - MvPolynomial.C a1 * MvPolynomial.X 1 - MvPolynomial.C a2) * hc
        · simp)
      (MvPolynomial.algHom_ext fun j ↦ by
        fin_cases j
        · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, map_mul, map_sub, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq, Matrix.cons_val_one]
          have hc : (MvPolynomial.C a0 * MvPolynomial.C a0⁻¹ : Poly2) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h0, map_one]
          linear_combination MvPolynomial.X 0 * hc
        · simp)
  else
    have h1 : a1 ≠ 0 := (A.not_Z i).resolve_left h0
    AlgEquiv.ofAlgHom
      (MvPolynomial.aeval ![MvPolynomial.X 1,
        (MvPolynomial.X 0 - MvPolynomial.C a2) * MvPolynomial.C a1⁻¹])
      (MvPolynomial.aeval ![MvPolynomial.C a1 * MvPolynomial.X 1 + MvPolynomial.C a2,
        MvPolynomial.X 0])
      (MvPolynomial.algHom_ext fun j ↦ by
        fin_cases j
        · simp only [Fin.zero_eta, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
            Matrix.cons_val_zero, Matrix.cons_val_one, map_add, map_mul, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          have hc : (MvPolynomial.C a1 * MvPolynomial.C a1⁻¹ : Poly2) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h1, map_one]
          linear_combination (MvPolynomial.X 0 - MvPolynomial.C a2) * hc
        · simp)
      (MvPolynomial.algHom_ext fun j ↦ by
        fin_cases j
        · simp
        · simp only [Fin.mk_one, AlgHom.comp_apply, AlgHom.id_apply, MvPolynomial.aeval_X,
            Matrix.cons_val_one, Matrix.cons_val_zero, map_mul, map_sub, MvPolynomial.aeval_C,
            MvPolynomial.algebraMap_eq]
          have hc : (MvPolynomial.C a1 * MvPolynomial.C a1⁻¹ : Poly2) = 1 := by
            rw [← map_mul, mul_inv_cancel₀ h1, map_one]
          linear_combination MvPolynomial.X 1 * hc)

theorem lineCoordEquiv_form0 {d : ℕ} (A : LineArrangementForms d) (i : Fin d) :
    lineCoordEquiv A i (dehomog2 ((lineFrame A i).form 0)) = MvPolynomial.X 0 := by
  classical
  have hde : dehomog2 ((lineFrame A i).form 0) =
      MvPolynomial.C (A.forms i 0) * MvPolynomial.X 0 +
      MvPolynomial.C (A.forms i 1) * MvPolynomial.X 1 +
      MvPolynomial.C (A.forms i 2) := by
    rw [LinearFrame.form_zero, linearFormPoly_def, map_add, map_add, map_smul, map_smul, map_smul,
      dehomog2_X0, dehomog2_X1, dehomog2_X2]
    simp only [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_one]
  rw [hde, map_add, map_add, map_mul, map_mul]
  dsimp only [lineCoordEquiv]
  split_ifs with h0
  · simp only [AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
      MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    have hc : (MvPolynomial.C (A.forms i 0) * MvPolynomial.C (A.forms i 0)⁻¹ : Poly2) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    linear_combination (MvPolynomial.X 0 - MvPolynomial.C (A.forms i 1) * MvPolynomial.X 1 -
      MvPolynomial.C (A.forms i 2)) * hc
  · have h1 : A.forms i 1 ≠ 0 := (A.not_Z i).resolve_left h0
    have h0eq : A.forms i 0 = 0 := not_not.mp h0
    simp only [h0eq, map_zero, zero_mul, zero_add, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_C,
      MvPolynomial.algebraMap_eq, MvPolynomial.aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hc : (MvPolynomial.C (A.forms i 1) * MvPolynomial.C (A.forms i 1)⁻¹ : Poly2) = 1 := by
      rw [← map_mul, mul_inv_cancel₀ h1, map_one]
    linear_combination (MvPolynomial.X 0 - MvPolynomial.C (A.forms i 2)) * hc

/-- Coordinate parameter of a point `p` along the `i`-th line in `lineCoordEquiv A i`. -/
noncomputable def lineParam {d : ℕ} (A : LineArrangementForms d) (i : Fin d)
    (p : ℙ ℂ (Fin 3 → ℂ)) : ℂ := by
  classical
  exact if A.forms i 0 ≠ 0 then p.rep 1 / p.rep 2 else p.rep 0 / p.rep 2

theorem lineParam_injOn {d : ℕ} (A : LineArrangementForms d) (i : Fin d)
    {p q : ℙ ℂ (Fin 3 → ℂ)} (hp : p ∈ A.pts) (hq : q ∈ A.pts)
    (hpi : p.rep ⬝ᵥ A.forms i = 0) (hqi : q.rep ⬝ᵥ A.forms i = 0)
    (heq : lineParam A i p = lineParam A i q) : p = q := by
  classical
  have hp2 : p.rep 2 ≠ 0 := (A.pts_nonzero p hp).2.2
  have hq2 : q.rep 2 ≠ 0 := (A.pts_nonzero q hq).2.2
  have hpeq : A.forms i 0 * (p.rep 0 / p.rep 2) + A.forms i 1 * (p.rep 1 / p.rep 2) +
      A.forms i 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hpi
    apply (mul_eq_zero.mp ?_).resolve_left hp2
    have h0 : p.rep 2 * (p.rep 0 / p.rep 2) = p.rep 0 := mul_div_cancel₀ _ hp2
    have h1 : p.rep 2 * (p.rep 1 / p.rep 2) = p.rep 1 := mul_div_cancel₀ _ hp2
    calc p.rep 2 * (A.forms i 0 * (p.rep 0 / p.rep 2) + A.forms i 1 * (p.rep 1 / p.rep 2) +
            A.forms i 2)
        = A.forms i 0 * (p.rep 2 * (p.rep 0 / p.rep 2)) +
          A.forms i 1 * (p.rep 2 * (p.rep 1 / p.rep 2)) + p.rep 2 * A.forms i 2 := by ring
      _ = p.rep 0 * A.forms i 0 + p.rep 1 * A.forms i 1 + p.rep 2 * A.forms i 2 := by
          rw [h0, h1]; ring
      _ = 0 := hpi
  have hqeq : A.forms i 0 * (q.rep 0 / q.rep 2) + A.forms i 1 * (q.rep 1 / q.rep 2) +
      A.forms i 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hqi
    apply (mul_eq_zero.mp ?_).resolve_left hq2
    have h0 : q.rep 2 * (q.rep 0 / q.rep 2) = q.rep 0 := mul_div_cancel₀ _ hq2
    have h1 : q.rep 2 * (q.rep 1 / q.rep 2) = q.rep 1 := mul_div_cancel₀ _ hq2
    calc q.rep 2 * (A.forms i 0 * (q.rep 0 / q.rep 2) + A.forms i 1 * (q.rep 1 / q.rep 2) +
            A.forms i 2)
        = A.forms i 0 * (q.rep 2 * (q.rep 0 / q.rep 2)) +
          A.forms i 1 * (q.rep 2 * (q.rep 1 / q.rep 2)) + q.rep 2 * A.forms i 2 := by ring
      _ = q.rep 0 * A.forms i 0 + q.rep 1 * A.forms i 1 + q.rep 2 * A.forms i 2 := by
          rw [h0, h1]; ring
      _ = 0 := hqi
  have hxy : p.rep 0 / p.rep 2 = q.rep 0 / q.rep 2 ∧ p.rep 1 / p.rep 2 = q.rep 1 / q.rep 2 := by
    dsimp only [lineParam] at heq
    split_ifs at heq with h0
    · refine ⟨?_, heq⟩
      have hdiff : A.forms i 0 * (p.rep 0 / p.rep 2 - q.rep 0 / q.rep 2) = 0 := by
        rw [heq] at hpeq; linear_combination hpeq - hqeq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h0)
    · have h1 : A.forms i 1 ≠ 0 := (A.not_Z i).resolve_left h0
      refine ⟨heq, ?_⟩
      have hdiff : A.forms i 1 * (p.rep 1 / p.rep 2 - q.rep 1 / q.rep 2) = 0 := by
        rw [heq] at hpeq; linear_combination hpeq - hqeq
      exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_left h1)
  rw [← mk_rep p, ← mk_rep q, mk_eq_mk_iff' ℂ]
  refine ⟨p.rep 2 / q.rep 2, ?_⟩
  ext t; fin_cases t
  · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul]
    have h0 := congr_arg (· * p.rep 2) hxy.1
    rw [div_mul_cancel₀ _ hp2] at h0; rw [h0]; ring
  · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul]
    have h1 := congr_arg (· * p.rep 2) hxy.2
    rw [div_mul_cancel₀ _ hp2] at h1; rw [h1]; ring
  · simp only [Fin.reduceFinMk, Pi.smul_apply, smul_eq_mul]
    rw [div_mul_cancel₀ _ hq2]

theorem vanishOrder_shiftY_lineCoord {d : ℕ} (A : LineArrangementForms d) (i : Fin d)
    {p : ℙ ℂ (Fin 3 → ℂ)} (hp : p ∈ A.pts) (hpi : p.rep ⬝ᵥ A.forms i = 0)
    (N : ℕ) {q : Poly2}
    (hq : VanishOrder N (shiftToOrigin (p.rep 0 / p.rep 2) (p.rep 1 / p.rep 2) q)) :
    VanishOrder N (shiftY (lineParam A i p) (lineCoordEquiv A i q)) := by
  classical
  have hp2 : p.rep 2 ≠ 0 := (A.pts_nonzero p hp).2.2
  let x0 := p.rep 0 / p.rep 2
  let y0 := p.rep 1 / p.rep 2
  have hpeq : A.forms i 0 * x0 + A.forms i 1 * y0 + A.forms i 2 = 0 := by
    simp only [dotProduct, Fin.sum_univ_three] at hpi
    apply (mul_eq_zero.mp ?_).resolve_left hp2
    have h0 : p.rep 2 * x0 = p.rep 0 := mul_div_cancel₀ _ hp2
    have h1 : p.rep 2 * y0 = p.rep 1 := mul_div_cancel₀ _ hp2
    calc p.rep 2 * (A.forms i 0 * x0 + A.forms i 1 * y0 + A.forms i 2)
        = A.forms i 0 * (p.rep 2 * x0) + A.forms i 1 * (p.rep 2 * y0) + p.rep 2 * A.forms i 2 := by
          ring
      _ = p.rep 0 * A.forms i 0 + p.rep 1 * A.forms i 1 + p.rep 2 * A.forms i 2 := by
          rw [h0, h1]; ring
      _ = 0 := hpi
  by_cases h0 : A.forms i 0 ≠ 0
  · have hcomp : (shiftY (lineParam A i p)).toAlgHom.comp (lineCoordEquiv A i).toAlgHom =
        (linMap2 (A.forms i 0)⁻¹ (-(A.forms i 1) * (A.forms i 0)⁻¹) 0 1).comp
          (shiftToOrigin x0 y0).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro j
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, lineCoordEquiv, lineParam, shiftY,
        shiftToOrigin, linMap2]
      simp only [ne_eq, h0, not_false_eq_true, ↓reduceDIte, ↓reduceIte]
      fin_cases j
      · simp only [Fin.zero_eta, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, map_add,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
        have hx0 : -(A.forms i 1 * y0 + A.forms i 2) * (A.forms i 0)⁻¹ = x0 := by
          have : -(A.forms i 1 * y0 + A.forms i 2) = A.forms i 0 * x0 := by linear_combination -hpeq
          rw [this, mul_comm, inv_mul_cancel_left₀ h0]
        rw [← hx0]; simp only [map_neg, map_add, map_mul, map_zero, div_eq_mul_inv, y0]; ring
      · simp only [Fin.mk_one, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, map_zero, zero_mul, zero_add, map_one, one_mul, y0]
    have heq := congrArg (fun f : Poly2 →ₐ[ℂ] Poly2 ↦ f q) hcomp
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at heq
    rw [heq]
    exact vanishOrder_linMap2 N _ _ _ _ hq
  · have h1 : A.forms i 1 ≠ 0 := (A.not_Z i).resolve_left h0
    have h0eq : A.forms i 0 = 0 := not_not.mp h0
    have hcomp : (shiftY (lineParam A i p)).toAlgHom.comp (lineCoordEquiv A i).toAlgHom =
        (linMap2 0 1 (A.forms i 1)⁻¹ 0).comp (shiftToOrigin x0 y0).toAlgHom := by
      apply MvPolynomial.algHom_ext; intro j
      dsimp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, lineCoordEquiv, lineParam, shiftY,
        shiftToOrigin, linMap2]
      simp only [h0, ↓reduceDIte, ↓reduceIte]
      fin_cases j
      · simp only [Fin.zero_eta, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_add, MvPolynomial.aeval_C,
          MvPolynomial.algebraMap_eq, map_zero, zero_mul, zero_add, map_one, one_mul, x0]
      · simp only [Fin.mk_one, AlgEquiv.ofAlgHom_apply, MvPolynomial.aeval_X,
          Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_sub, map_add,
          MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_zero, zero_mul, add_zero]
        have hy0 : -(A.forms i 2) * (A.forms i 1)⁻¹ = y0 := by
          have : -(A.forms i 2) = A.forms i 1 * y0 := by
            rw [h0eq, zero_mul, zero_add] at hpeq; linear_combination -hpeq
          rw [this, mul_comm, inv_mul_cancel_left₀ h1]
        rw [← hy0]; simp only [map_neg, map_mul]; ring
    have heq := congrArg (fun f : Poly2 →ₐ[ℂ] Poly2 ↦ f q) hcomp
    simp only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom] at heq
    rw [heq]
    exact vanishOrder_linMap2 N _ _ _ _ hq

private noncomputable def evalX2Zero : SymPoly →ₐ[Poly3] MvPolynomial (Fin 2) Poly3 :=
  MvPolynomial.aeval ![MvPolynomial.X 0, MvPolynomial.X 1, (0 : MvPolynomial (Fin 2) Poly3)]

private lemma coeff_evalX2Zero (Q : SymPoly) (a b : ℕ) :
    (evalX2Zero Q).coeff (Finsupp.single 0 a + Finsupp.single 1 b) =
      Q.coeff (Finsupp.single 0 a + Finsupp.single 1 b) := by
  classical
  conv_lhs => rw [Q.as_sum, map_sum, MvPolynomial.coeff_sum]
  conv_rhs => rw [Q.as_sum, MvPolynomial.coeff_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  conv_lhs =>
    rw [MvPolynomial.monomial_eq, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes,
      MvPolynomial.algebraMap_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
      Fin.prod_univ_three, map_mul, map_mul, map_pow, map_pow, map_pow]
    simp only [evalX2Zero, MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
  by_cases hd2 : d 2 = 0
  · rw [hd2, pow_zero, mul_one]
    have hmon : (MvPolynomial.C (Q.coeff d) * (MvPolynomial.X 0 ^ d 0 * MvPolynomial.X 1 ^ d 1) :
        MvPolynomial (Fin 2) Poly3) =
        MvPolynomial.monomial (Finsupp.single 0 (d 0) + Finsupp.single 1 (d 1)) (Q.coeff d) := by
      rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
        Fin.prod_univ_two]
      simp
    rw [hmon, MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hiff : Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) =
        Finsupp.single 0 a + Finsupp.single 1 b ↔
        d = Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b := by
      constructor
      · intro h; ext j; fin_cases j
        · simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 0) h
        · simpa using congr_arg (fun f : Fin 2 →₀ ℕ ↦ f 1) h
        · simp [hd2]
      · intro h; ext j; fin_cases j
        · simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        · simpa using congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 1) h
    by_cases he : d = Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b
    · have h1 := hiff.mpr he
      rw [h1, he]; simp
    · have h1 : ¬ (Finsupp.single (0 : Fin 2) (d 0) + Finsupp.single 1 (d 1) =
          Finsupp.single 0 a + Finsupp.single 1 b) := fun h ↦ he (hiff.mp h)
      simp only [Ne.symm h1, Ne.symm he, ↓reduceIte]
  · rw [zero_pow hd2, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero, zero_apply,
      MvPolynomial.coeff_monomial]
    have hne : ¬ (d = Finsupp.single (0 : Fin 3) a + Finsupp.single 1 b) := by
      intro h
      have h2 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 2) h
      simp only [FunLike.coe_add, Pi.add_apply,
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 0),
        Finsupp.single_eq_of_ne (by decide : (2 : Fin 3) ≠ 1), add_zero] at h2
      exact hd2 h2
    simp only [Ne.symm hne, ↓reduceIte]

private noncomputable def polyB (B : Matrix (Fin 3) (Fin 3) ℂ) (n : ℕ)
    (v : Fin (2 * n + 1)) : Poly2 :=
  (MvPolynomial.C (B 0 0) * MvPolynomial.X 0 + MvPolynomial.C (B 0 1) * MvPolynomial.X 1) ^ v.val *
    (MvPolynomial.C (B 1 0) * MvPolynomial.X 0 +
      MvPolynomial.C (B 1 1) * MvPolynomial.X 1) ^ (2 * n - v.val)

theorem frameLocMap_linear_comb_std {a : Fin 3 → ℂ} (F : LinearFrame a)
    (hB20 : F.B 2 0 = 0) (hB21 : F.B 2 1 = 0) (n : ℕ) :
    ∃ C : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ,
      ∀ (x : GradedLoc (E0 n) 1 (step1 (E0 n) 2)) (u : Fin (2 * n + 1)),
        frameLocMap F n x u = ∑ v : Fin (2 * n + 1), C u v • frameLocMap stdFrame n x v := by
  classical
  let C : Fin (2 * n + 1) → Fin (2 * n + 1) → ℂ := fun u v ↦
    ((triMultinom (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) : ℂ)⁻¹ *
      (triMultinom (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) : ℂ)) *
      (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val))
  refine ⟨C, fun x u ↦ ?_⟩
  induction x using Quotient.ind with | _ p =>
  change dehomog2 (frameCoeff F p.2 (mkTri (2 * n) u.val (2 * n - u.val) (by omega))) =
    ∑ v : Fin (2 * n + 1),
      C u v • dehomog2 (frameCoeff stdFrame p.2 (mkTri (2 * n) v.val (2 * n - v.val) (by omega)))
  have hfc : frameCoeff F p.2 (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) =
      ∑ v : Fin (2 * n + 1),
        C u v • frameCoeff stdFrame p.2 (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) := by
    let P := toSymPoly p.2.val
    have hP_hom : P.IsHomogeneous (2 * n) := toSymPoly_isHomogeneous p.2.val
    have htri_u : triExp (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) =
        Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val) := by
      ext j; fin_cases j
      · simpa using (triExp_zero (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).trans
          (triA_mkTri (2 * n) u.val (2 * n - u.val) (by omega))
      · simpa using (triExp_one (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).trans
          (triB_mkTri (2 * n) u.val (2 * n - u.val) (by omega))
      · have h2 := (triExp_two (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega))).trans
          (triC_mkTri (2 * n) u.val (2 * n - u.val) (by omega))
        simp [h2]
    rw [frameCoeff_def, symCoeff_def, htri_u, ← coeff_evalX2Zero]
    have hev : ∀ j : Fin 3, evalX2Zero (symSubst F.B (MvPolynomial.X j)) =
        if j = 0 then
          MvPolynomial.C (MvPolynomial.C (F.B 0 0)) * MvPolynomial.X 0 +
            MvPolynomial.C (MvPolynomial.C (F.B 0 1)) * MvPolynomial.X 1
        else if j = 1 then
          MvPolynomial.C (MvPolynomial.C (F.B 1 0)) * MvPolynomial.X 0 +
            MvPolynomial.C (MvPolynomial.C (F.B 1 1)) * MvPolynomial.X 1
        else 0 := fun j ↦ by
      have hX : symSubst F.B (MvPolynomial.X j) =
          MvPolynomial.C (MvPolynomial.C (F.B j 0)) * MvPolynomial.X 0 +
          MvPolynomial.C (MvPolynomial.C (F.B j 1)) * MvPolynomial.X 1 +
          MvPolynomial.C (MvPolynomial.C (F.B j 2)) * MvPolynomial.X 2 :=
        MvPolynomial.aeval_X _ j
      rw [hX, map_add, map_add, map_mul, map_mul, map_mul]
      simp only [evalX2Zero, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq,
        MvPolynomial.aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        mul_zero, add_zero]
      fin_cases j <;> simp [hB20, hB21]
    have hQ : (evalX2Zero (symSubst F.B P)).coeff
        (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) =
        ∑ v : Fin (2 * n + 1),
          (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) •
            P.coeff (triExp (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega))) := by
      conv_lhs => rw [P.as_sum, map_sum, map_sum, MvPolynomial.coeff_sum]
      have hdeg_of_mem : ∀ {d : Fin 3 →₀ ℕ}, d ∈ P.support → d 0 + d 1 + d 2 = 2 * n := by
        intro d hd
        have hdeg := hP_hom (MvPolynomial.mem_support_iff.mp hd)
        rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp),
          Fin.sum_univ_three] at hdeg
        simp only [Pi.one_apply, smul_eq_mul, mul_one] at hdeg
        exact hdeg
      let cap : (Fin 3 →₀ ℕ) → Fin (2 * n + 1) :=
        fun d ↦ ⟨min (d 0) (2 * n), Nat.lt_succ_of_le (min_le_right _ _)⟩
      have hterm : ∀ d ∈ P.support,
          (evalX2Zero (symSubst F.B (MvPolynomial.monomial d (P.coeff d)))).coeff
            (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) =
          if d 2 = 0 then
            (polyB F.B n (cap d)).coeff
              (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) • P.coeff d
          else 0 := by
        intro d hd
        have hdeg := hdeg_of_mem hd
        rw [MvPolynomial.monomial_eq, map_mul, map_mul, ← MvPolynomial.algebraMap_eq,
          AlgHom.commutes, AlgHom.commutes, MvPolynomial.algebraMap_eq,
          Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fin.prod_univ_three,
          map_mul, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
          map_pow, map_pow, map_pow, hev 0, hev 1, hev 2]
        simp only [↓reduceIte, (by decide : (1 : Fin 3) ≠ 0), (by decide : (2 : Fin 3) ≠ 0),
          (by decide : (2 : Fin 3) ≠ 1)]
        split_ifs with hd2
        · have hd1 : d 1 = 2 * n - d 0 := by omega
          have hcap : (cap d).val = d 0 := Nat.min_eq_left (by omega)
          rw [hd2, pow_zero, mul_one, hd1]
          have hmap : ((MvPolynomial.C (MvPolynomial.C (F.B 0 0)) * MvPolynomial.X 0 +
              MvPolynomial.C (MvPolynomial.C (F.B 0 1)) * MvPolynomial.X 1) ^ d 0 *
            (MvPolynomial.C (MvPolynomial.C (F.B 1 0)) * MvPolynomial.X 0 +
              MvPolynomial.C (MvPolynomial.C (F.B 1 1)) * MvPolynomial.X 1) ^ (2 * n - d 0) :
              MvPolynomial (Fin 2) Poly3) =
              MvPolynomial.map MvPolynomial.C (polyB F.B n (cap d)) := by
            simp only [polyB, hcap, map_mul, map_pow, map_add, MvPolynomial.map_C,
              MvPolynomial.map_X]
          rw [hmap, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_map, mul_comm, MvPolynomial.C_mul']
        · rw [zero_pow hd2, mul_zero, mul_zero, AddMonoidAlgebra.coeff_zero, zero_apply]
      rw [Finset.sum_congr rfl hterm]
      let emb : Fin (2 * n + 1) → (Fin 3 →₀ ℕ) :=
        fun v ↦ triExp (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega))
      have hemb0 : ∀ v : Fin (2 * n + 1), emb v 0 = v.val := fun v ↦
        (triExp_zero (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega))).trans
          (triA_mkTri (2 * n) v.val (2 * n - v.val) (by omega))
      have hemb1 : ∀ v : Fin (2 * n + 1), emb v 1 = 2 * n - v.val := fun v ↦
        (triExp_one (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega))).trans
          (triB_mkTri (2 * n) v.val (2 * n - v.val) (by omega))
      have hemb2 : ∀ v : Fin (2 * n + 1), emb v 2 = 0 := fun v ↦ by
        change triExp (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) 2 = 0
        rw [triExp_two]
        change 2 * n - v.val - (2 * n - v.val) = 0
        omega
      have hemb_inj : Function.Injective emb := fun v₁ v₂ h ↦ by
        apply Fin.ext
        have h0 := congr_arg (fun f : Fin 3 →₀ ℕ ↦ f 0) h
        rwa [hemb0, hemb0] at h0
      symm
      calc ∑ v : Fin (2 * n + 1),
            (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) •
              P.coeff (emb v)
          = ∑ v ∈ (Finset.univ.filter fun v : Fin (2 * n + 1) ↦ emb v ∈ P.support),
              (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) •
                P.coeff (emb v) := by
            symm; refine Finset.sum_subset (Finset.filter_subset _ _) fun v _ hv ↦ ?_
            rw [Finset.mem_filter] at hv
            have h0 : P.coeff (emb v) = 0 :=
              Classical.not_not.mp fun h ↦
                hv ⟨Finset.mem_univ _, MvPolynomial.mem_support_iff.mpr h⟩
            rw [h0, smul_zero]
        _ = ∑ d ∈ (P.support.filter fun d ↦ d 2 = 0),
              (polyB F.B n (cap d)).coeff
                (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) • P.coeff d := by
            refine Finset.sum_bij (fun v _ ↦ emb v) ?_ ?_ ?_ ?_
            · intro v hv
              rw [Finset.mem_filter] at hv ⊢
              exact ⟨hv.2, hemb2 v⟩
            · intro v₁ _ v₂ _ h; exact hemb_inj h
            · intro d hd
              rw [Finset.mem_filter] at hd
              have hdeg := hdeg_of_mem hd.1
              have hd_eq : emb ⟨d 0, by omega⟩ = d := by
                ext j; fin_cases j
                · exact hemb0 ⟨d 0, by omega⟩
                · change emb ⟨d 0, by omega⟩ 1 = d 1
                  rw [hemb1]; dsimp; omega
                · change emb ⟨d 0, by omega⟩ 2 = d 2
                  rw [hemb2]; omega
              exact ⟨⟨d 0, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hd_eq.symm ▸ hd.1⟩,
                hd_eq⟩
            · intro v _
              have hv0 : emb v 0 = v.val := hemb0 v
              have hfin : cap (emb v) = v := Fin.ext (by
                change min (emb v 0) (2 * n) = v.val
                rw [hv0]; exact Nat.min_eq_left (Nat.lt_succ_iff.mp v.isLt))
              rw [hfin]
        _ = _ := by
            rw [Finset.sum_filter]
    rw [hQ, Finset.smul_sum]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [frameCoeff_def, show stdFrame.B = 1 from rfl, symSubst_one, symCoeff_def]
    dsimp only [C, P]
    have hmul_ne : (triMultinom (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) : ℂ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (triMultinom_pos (2 * n) _).ne'
    rw [smul_smul, smul_smul]
    congr 1
    calc ((triMultinom (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) : ℂ)⁻¹ *
            (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)))
        = (triMultinom (2 * n) (mkTri (2 * n) u.val (2 * n - u.val) (by omega)) : ℂ)⁻¹ *
            ((triMultinom (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) : ℂ) *
              (triMultinom (2 * n) (mkTri (2 * n) v.val (2 * n - v.val) (by omega)) : ℂ)⁻¹) *
            (polyB F.B n v).coeff (Finsupp.single 0 u.val + Finsupp.single 1 (2 * n - u.val)) := by
          rw [mul_inv_cancel₀ hmul_ne, mul_one]
      _ = _ := by ring
  rw [hfc, map_sum]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [map_smul]

theorem exists_partition_of_unity_Y {α : Type*} (S : Finset α)
    (lam : α → ℂ) (hinj : Set.InjOn lam S) (N : α → ℕ) :
    ∃ e : α → Poly2,
      (∀ p ∈ S, (MvPolynomial.X 1 - MvPolynomial.C (lam p)) ^ N p ∣ e p - 1) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q →
        (MvPolynomial.X 1 - MvPolynomial.C (lam q)) ^ N q ∣ e p) := by
  classical
  have hex : ∀ p : α, p ∈ S → ∃ ep : Poly2,
      (MvPolynomial.X 1 - MvPolynomial.C (lam p)) ^ N p ∣ ep - 1 ∧
      ∀ q ∈ S, p ≠ q → (MvPolynomial.X 1 - MvPolynomial.C (lam q)) ^ N q ∣ ep := by
    intro p hp
    let ap : Poly2 := (MvPolynomial.X 1 - MvPolynomial.C (lam p)) ^ N p
    let bp : Poly2 := ∏ q ∈ S.erase p, (MvPolynomial.X 1 - MvPolynomial.C (lam q)) ^ N q
    have hcop : IsCoprime ap bp := by
      refine IsCoprime.prod_right fun q hq ↦ ?_
      have hqp : q ≠ p := (Finset.mem_erase.mp hq).1
      have hqS : q ∈ S := (Finset.mem_erase.mp hq).2
      have hne : lam q - lam p ≠ 0 := sub_ne_zero.mpr fun h ↦ hqp (hinj hqS hp h)
      have h1 : IsCoprime (MvPolynomial.X 1 - MvPolynomial.C (lam p) : Poly2)
          (MvPolynomial.X 1 - MvPolynomial.C (lam q)) := by
        refine ⟨MvPolynomial.C (lam q - lam p)⁻¹, -MvPolynomial.C (lam q - lam p)⁻¹, ?_⟩
        have hc : MvPolynomial.C (lam q - lam p)⁻¹ *
            (MvPolynomial.C (lam q) - MvPolynomial.C (lam p)) = (1 : Poly2) := by
          rw [← map_sub, ← map_mul, inv_mul_cancel₀ hne, map_one]
        calc MvPolynomial.C (lam q - lam p)⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C (lam p)) +
              -MvPolynomial.C (lam q - lam p)⁻¹ * (MvPolynomial.X 1 - MvPolynomial.C (lam q))
            = MvPolynomial.C (lam q - lam p)⁻¹ *
                (MvPolynomial.C (lam q) - MvPolynomial.C (lam p)) := by ring
          _ = 1 := hc
      exact (h1.pow_left (m := N p)).pow_right (n := N q)
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨v * bp, ⟨-u, by linear_combination huv⟩, fun q hq hpq ↦ ?_⟩
    exact dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem
      (fun r ↦ (MvPolynomial.X 1 - MvPolynomial.C (lam r)) ^ N r)
      (Finset.mem_erase.mpr ⟨Ne.symm hpq, hq⟩)) v
  choose e he using fun p ↦ (by
    by_cases hp : p ∈ S
    · obtain ⟨ep, h1, h2⟩ := hex p hp; exact ⟨ep, fun _ ↦ ⟨h1, h2⟩⟩
    · exact ⟨0, fun h ↦ (hp h).elim⟩ :
    ∃ ep : Poly2, p ∈ S →
      (MvPolynomial.X 1 - MvPolynomial.C (lam p)) ^ N p ∣ ep - 1 ∧
      ∀ q ∈ S, p ≠ q → (MvPolynomial.X 1 - MvPolynomial.C (lam q)) ^ N q ∣ ep)
  exact ⟨e, fun p hp ↦ (he p hp).1, fun p hp q hq hpq ↦ (he p hp).2 q hq hpq⟩


end Projectivization

end
