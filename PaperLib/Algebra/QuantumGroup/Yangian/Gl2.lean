/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.QuantumGroup.Yangian.Basic
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.RingTheory.PowerSeries.Basic

/-!
# The RTT Yangian $Y(\mathfrak{gl}_2)$, Comultiplication, and Gauss Embedding

This file defines the RTT presentation of the Yangian `YangianGl2` for $\mathfrak{gl}_2$,
constructs its comultiplication `comulGl2 : YangianGl2 →ₐ[ℂ] YangianGl2 ⊗[ℂ] YangianGl2`
and transpose anti-homomorphism `transposeGl2 : YangianGl2 →ₐ[ℂ] YangianGl2ᵐᵒᵖ`, and
establishes the Gauss decomposition (`d1Inv`, `gaussE`, `gaussF`, `gaussD2`, `gaussH`) together
with the Drinfeld–Gauss embedding `embedSl2ToGl2 : YangianSl2 →ₐ[ℂ] YangianGl2`.

Evaluation representations, tensor products of modules, and Drinfeld-polynomial applications live
in `PaperLib.QuantumGroups.Yangian.Gl2Eval`.

## Main declarations

* `Yangian.Gl2Generator`, `Yangian.Gl2Rel`, `Yangian.YangianGl2`, `Yangian.tGen`,
  `Yangian.tCoeff`, `Yangian.tCoeff_rtt`, `Yangian.liftGl2`, `Yangian.gl2_hom_ext`,
  `Yangian.gl2_induction`: RTT presentation of $Y(\mathfrak{gl}_2)$.
* `Yangian.comulGl2`, `Yangian.comulGl2_tGen`, `Yangian.comulGl2_tCoeff`: comultiplication on
  $Y(\mathfrak{gl}_2)$.
* `Yangian.transposeGl2`: transpose anti-homomorphism $t_{ij}(u) \mapsto t_{ji}(u)$.
* `Yangian.d1Inv`, `Yangian.gaussE`, `Yangian.gaussF`, `Yangian.gaussD2`, `Yangian.gaussH`,
  `Yangian.embedSl2ToGl2`: Gauss decomposition and embedding $Y(\mathfrak{sl}_2) \to
  Y(\mathfrak{gl}_2)$.

## References

* Mikhail Gradov, Aleksei Ilin, *Finite-dimensional irreducible representations of Yangians*,
  arXiv:2610.39589 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace Yangian

open scoped TensorProduct

/-! ### RTT Presentation of `YangianGl2` -/

section Presentation

/-- Generator labels `t^{(r+1)}_{ij}` (`i, j : Fin 2`, `r : ℕ`) for the RTT presentation of
$Y(\mathfrak{gl}_2)$. -/
structure Gl2Generator where
  /-- Row index in `Fin 2`. -/
  row : Fin 2
  /-- Column index in `Fin 2`. -/
  col : Fin 2
  /-- Degree index `r` corresponding to the coefficient `t^{(r+1)}_{ij}`. -/
  deg : ℕ
  deriving DecidableEq

/-- Free-algebra coefficient `t^{(m)}_{ij}`, equal to `δ_{ij}` for `m = 0` and the generator
`t^{(r+1)}_{ij}` for `m = r + 1`. -/
def gl2FreeCoeff (i j : Fin 2) : ℕ → FreeAlgebra ℂ Gl2Generator
  | 0 => if i = j then 1 else 0
  | r + 1 => FreeAlgebra.ι ℂ ⟨i, j, r⟩

/-- Defining RTT relation of $Y(\mathfrak{gl}_2)$ on `FreeAlgebra ℂ Gl2Generator` in the
convention `(u - v)[t_{ij}(u), t_{kl}(v)] = -(t_{kj}(u) t_{il}(v) - t_{kj}(v) t_{il}(u))`. -/
inductive Gl2Rel : FreeAlgebra ℂ Gl2Generator → FreeAlgebra ℂ Gl2Generator → Prop
  | rtt (i j k l : Fin 2) (r s : ℕ) :
      Gl2Rel
        ((gl2FreeCoeff i j (r + 1) * gl2FreeCoeff k l s -
            gl2FreeCoeff k l s * gl2FreeCoeff i j (r + 1)) -
          (gl2FreeCoeff i j r * gl2FreeCoeff k l (s + 1) -
            gl2FreeCoeff k l (s + 1) * gl2FreeCoeff i j r))
        (gl2FreeCoeff k j s * gl2FreeCoeff i l r - gl2FreeCoeff k j r * gl2FreeCoeff i l s)

end Presentation

/-- The RTT Yangian $Y(\mathfrak{gl}_2)$, presented as a quotient of
`FreeAlgebra ℂ Yangian.Gl2Generator` by the RTT relation `Yangian.Gl2Rel`. -/
@[expose] def YangianGl2 : Type := RingQuot Gl2Rel

/-- Ring structure on `YangianGl2` inherited from `RingQuot`. -/
instance : Ring YangianGl2 := inferInstanceAs (Ring (RingQuot Gl2Rel))

/-- Complex algebra structure on `YangianGl2` inherited from `RingQuot`. -/
instance : Algebra ℂ YangianGl2 := inferInstanceAs (Algebra ℂ (RingQuot Gl2Rel))

section PresentationAPI

/-- The canonical quotient algebra homomorphism from the free algebra to `YangianGl2`. -/
def gl2MkAlgHom : FreeAlgebra ℂ Gl2Generator →ₐ[ℂ] YangianGl2 := RingQuot.mkAlgHom ℂ Gl2Rel

/-- The RTT generator `t^{(r+1)}_{ij}` of `YangianGl2`. -/
def tGen (i j : Fin 2) (r : ℕ) : YangianGl2 := gl2MkAlgHom (FreeAlgebra.ι ℂ ⟨i, j, r⟩)

theorem tGen_def (i j : Fin 2) (r : ℕ) :
    tGen i j r = gl2MkAlgHom (FreeAlgebra.ι ℂ ⟨i, j, r⟩) := by rfl

/-- The generating series coefficient `t^{(m)}_{ij}` of `YangianGl2`, equal to `δ_{ij}` for
`m = 0` and `tGen i j r` for `m = r + 1`. -/
def tCoeff (i j : Fin 2) : ℕ → YangianGl2
  | 0 => if i = j then 1 else 0
  | r + 1 => tGen i j r

theorem tCoeff_def (i j : Fin 2) (m : ℕ) :
    tCoeff i j m = match m with | 0 => (if i = j then 1 else 0) | r + 1 => tGen i j r := by rfl

@[simp] theorem tCoeff_zero (i j : Fin 2) : tCoeff i j 0 = if i = j then 1 else 0 := by rfl

@[simp] theorem tCoeff_succ (i j : Fin 2) (r : ℕ) : tCoeff i j (r + 1) = tGen i j r := by rfl

private theorem gl2MkAlgHom_gl2FreeCoeff (i j : Fin 2) (m : ℕ) :
    gl2MkAlgHom (gl2FreeCoeff i j m) = tCoeff i j m := by
  cases m with | zero => simp only [gl2FreeCoeff, tCoeff_zero]; split_ifs <;> simp | succ r => rfl

/-- Defining RTT relation of `YangianGl2`. -/
theorem tCoeff_rtt (i j k l : Fin 2) (r s : ℕ) :
    (tCoeff i j (r + 1) * tCoeff k l s - tCoeff k l s * tCoeff i j (r + 1)) -
      (tCoeff i j r * tCoeff k l (s + 1) - tCoeff k l (s + 1) * tCoeff i j r) =
      tCoeff k j s * tCoeff i l r - tCoeff k j r * tCoeff i l s := by
  have h := RingQuot.mkAlgHom_rel ℂ (Gl2Rel.rtt i j k l r s)
  change gl2MkAlgHom _ = gl2MkAlgHom _ at h
  simpa only [map_sub, map_mul, gl2MkAlgHom_gl2FreeCoeff] using h

/-- Extend a generator family `t : Fin 2 → Fin 2 → ℕ → B` by setting the degree-`0` coefficient
to `δ_{ij}` and degree `r + 1` to `t i j r`. -/
def coeffOfGen {B : Type*} [Ring B] (t : Fin 2 → Fin 2 → ℕ → B) (i j : Fin 2) : ℕ → B
  | 0 => if i = j then 1 else 0
  | r + 1 => t i j r

theorem coeffOfGen_def {B : Type*} [Ring B] (t : Fin 2 → Fin 2 → ℕ → B) (i j : Fin 2) (m : ℕ) :
    coeffOfGen t i j m =
      match m with | 0 => (if i = j then 1 else 0) | r + 1 => t i j r := by rfl

@[simp] theorem coeffOfGen_zero {B : Type*} [Ring B] (t : Fin 2 → Fin 2 → ℕ → B) (i j : Fin 2) :
    coeffOfGen t i j 0 = if i = j then 1 else 0 := by rfl

@[simp] theorem coeffOfGen_succ {B : Type*} [Ring B] (t : Fin 2 → Fin 2 → ℕ → B) (i j : Fin 2)
    (r : ℕ) : coeffOfGen t i j (r + 1) = t i j r := by rfl

/-- Universal property of `YangianGl2`: any family `t : Fin 2 → Fin 2 → ℕ → B` in a complex
algebra `B` whose `coeffOfGen`-extension satisfies the RTT relation induces a complex algebra
homomorphism `YangianGl2 →ₐ[ℂ] B`. -/
def liftGl2 {B : Type*} [Ring B] [Algebra ℂ B] (t : Fin 2 → Fin 2 → ℕ → B)
    (hrtt : ∀ i j k l r s,
      (coeffOfGen t i j (r + 1) * coeffOfGen t k l s -
          coeffOfGen t k l s * coeffOfGen t i j (r + 1)) -
        (coeffOfGen t i j r * coeffOfGen t k l (s + 1) -
          coeffOfGen t k l (s + 1) * coeffOfGen t i j r) =
        coeffOfGen t k j s * coeffOfGen t i l r - coeffOfGen t k j r * coeffOfGen t i l s) :
    YangianGl2 →ₐ[ℂ] B :=
  RingQuot.liftAlgHom ℂ ⟨FreeAlgebra.lift ℂ (fun g : Gl2Generator ↦ t g.row g.col g.deg), by
    rintro _ _ ⟨i, j, k, l, r, s⟩
    have hfree : ∀ a b m,
        FreeAlgebra.lift ℂ (fun g : Gl2Generator ↦ t g.row g.col g.deg) (gl2FreeCoeff a b m) =
          coeffOfGen t a b m := fun a b m ↦ by
      cases m with
      | zero => simp only [gl2FreeCoeff, coeffOfGen_zero]; split_ifs <;> simp
      | succ p => simp [gl2FreeCoeff, coeffOfGen_succ]
    simpa only [map_sub, map_mul, hfree] using hrtt i j k l r s⟩

@[simp] theorem liftGl2_tGen {B : Type*} [Ring B] [Algebra ℂ B] (t : Fin 2 → Fin 2 → ℕ → B)
    (hrtt) (i j : Fin 2) (r : ℕ) : liftGl2 t hrtt (tGen i j r) = t i j r :=
  (RingQuot.liftAlgHom_mkAlgHom_apply ℂ _ _ _).trans (FreeAlgebra.lift_ι_apply _ _)

theorem liftGl2_tCoeff {B : Type*} [Ring B] [Algebra ℂ B] (t : Fin 2 → Fin 2 → ℕ → B) (hrtt)
    (i j : Fin 2) (m : ℕ) : liftGl2 t hrtt (tCoeff i j m) = coeffOfGen t i j m := by
  cases m with
  | zero => simp only [tCoeff_zero, coeffOfGen_zero]; split_ifs <;> simp
  | succ r => exact liftGl2_tGen t hrtt i j r

/-- Two algebra homomorphisms from `YangianGl2` agreeing on all generators `tGen` are equal. -/
@[ext high]
theorem gl2_hom_ext {B : Type*} [Ring B] [Algebra ℂ B] {F G : YangianGl2 →ₐ[ℂ] B}
    (h : ∀ i j r, F (tGen i j r) = G (tGen i j r)) : F = G := by
  apply RingQuot.ringQuot_ext' ℂ F G; apply FreeAlgebra.hom_ext; funext g; exact h g.row g.col g.deg

/-- Induction principle for `YangianGl2`. -/
@[elab_as_elim]
theorem gl2_induction {C : YangianGl2 → Prop}
    (algebraMap : ∀ c, C (algebraMap ℂ YangianGl2 c))
    (tGen : ∀ i j r, C (tGen i j r))
    (mul : ∀ a b, C a → C b → C (a * b))
    (add : ∀ a b, C a → C b → C (a + b)) (a : YangianGl2) : C a := by
  have hadj : Algebra.adjoin ℂ
      (Set.range (fun g : Gl2Generator ↦ gl2MkAlgHom (FreeAlgebra.ι ℂ g))) = ⊤ := by
    rw [Algebra.adjoin_range_eq_range_freeAlgebra_lift,
      show FreeAlgebra.lift ℂ (fun g : Gl2Generator ↦ gl2MkAlgHom (FreeAlgebra.ι ℂ g)) =
        gl2MkAlgHom by apply FreeAlgebra.hom_ext; funext g; simp, AlgHom.range_eq_top]
    exact RingQuot.mkAlgHom_surjective ℂ Gl2Rel
  have ha : a ∈ Algebra.adjoin ℂ
      (Set.range (fun g : Gl2Generator ↦ gl2MkAlgHom (FreeAlgebra.ι ℂ g))) := by
    rw [hadj]; exact Algebra.mem_top
  induction ha using Algebra.adjoin_induction with
  | mem x hx => obtain ⟨g, rfl⟩ := hx; exact tGen g.row g.col g.deg
  | algebraMap c => exact algebraMap c
  | add x y _ _ hx hy => exact add x y hx hy
  | mul x y _ _ hx hy => exact mul x y hx hy

end PresentationAPI

/-! ### Private Bivariate Power Series Infrastructure -/

section BivariateSeries

private noncomputable def invSeriesCoeff {B : Type*} [Ring B] (f : ℕ → B) : ℕ → B
  | 0 => 1
  | m + 1 => -∑ r : Fin (m + 1), invSeriesCoeff f r.val * f (m + 1 - r.val)

private noncomputable def invSeriesRightCoeff {B : Type*} [Ring B] (f : ℕ → B) : ℕ → B
  | 0 => 1
  | m + 1 => -∑ r : Fin (m + 1), f (m + 1 - r.val) * invSeriesRightCoeff f r.val

private noncomputable def invConstOne {B : Type*} [Ring B] (F : PowerSeries B) : PowerSeries B :=
  PowerSeries.mk (invSeriesCoeff fun n ↦ F.coeff n)

private lemma invConstOne_coeff_zero {B : Type*} [Ring B] (F : PowerSeries B) :
    (invConstOne F).coeff 0 = 1 := by rw [invConstOne, PowerSeries.coeff_mk, invSeriesCoeff]

private lemma invConstOne_mul {B : Type*} [Ring B] {F : PowerSeries B} (hF : F.coeff 0 = 1) :
    invConstOne F * F = 1 := by
  ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j ↦ (invConstOne F).coeff i * F.coeff j), PowerSeries.coeff_one]
  cases n with
  | zero => simp [invConstOne_coeff_zero, hF]
  | succ m =>
    rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ, Nat.sub_self, hF, mul_one,
      invConstOne, PowerSeries.coeff_mk, invSeriesCoeff, Fin.sum_univ_eq_sum_range
        (fun r ↦ invSeriesCoeff (fun k ↦ F.coeff k) r * F.coeff (m + 1 - r))]
    simp only [PowerSeries.coeff_mk, add_neg_cancel]

private lemma mul_invConstOne {B : Type*} [Ring B] {F : PowerSeries B} (hF : F.coeff 0 = 1) :
    F * invConstOne F = 1 := by
  let R := PowerSeries.mk (invSeriesRightCoeff fun n ↦ F.coeff n)
  have hR : F * R = 1 := by
    ext n; rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ F.coeff i * R.coeff j), PowerSeries.coeff_one]
    cases n with
    | zero => simp [R, invSeriesRightCoeff, hF]
    | succ m =>
      rw [ite_eq_right (Nat.succ_ne_zero m), Finset.sum_range_succ', Nat.sub_zero, hF, one_mul]
      simp only [R, PowerSeries.coeff_mk, invSeriesRightCoeff, Fin.sum_univ_eq_sum_range
        (fun r ↦ F.coeff (m + 1 - r) * invSeriesRightCoeff (fun k ↦ F.coeff k) r)]
      rw [← Finset.sum_range_reflect (fun r ↦ F.coeff (m + 1 - r) *
        invSeriesRightCoeff (fun k ↦ F.coeff k) r) (m + 1)]
      have heq : ∑ x ∈ Finset.range (m + 1),
            F.coeff (x + 1) * invSeriesRightCoeff (fun k ↦ F.coeff k) (m + 1 - (x + 1)) =
          ∑ x ∈ Finset.range (m + 1), F.coeff (m + 1 - (m + 1 - 1 - x)) *
            invSeriesRightCoeff (fun k ↦ F.coeff k) (m + 1 - 1 - x) :=
        Finset.sum_congr rfl fun x hx ↦ by
          have := Finset.mem_range.mp hx
          rw [show m + 1 - (x + 1) = m + 1 - 1 - x by omega,
            show m + 1 - (m + 1 - 1 - x) = x + 1 by omega]
      rw [heq, add_neg_cancel]
  rw [show invConstOne F = R by
    rw [← mul_one (invConstOne F), ← hR, ← mul_assoc, invConstOne_mul hF, one_mul], hR]

private noncomputable def inX {B : Type*} [Ring B] :
    PowerSeries B →+* PowerSeries (PowerSeries B) := PowerSeries.C

private noncomputable def inY {B : Type*} [Ring B] :
    PowerSeries B →+* PowerSeries (PowerSeries B) := PowerSeries.map PowerSeries.C

private noncomputable def varX {B : Type*} [Ring B] : PowerSeries (PowerSeries B) :=
  inX PowerSeries.X

private noncomputable def varY {B : Type*} [Ring B] : PowerSeries (PowerSeries B) := PowerSeries.X

private lemma varX_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B)) :
    varX * F = F * varX := by
  ext n m; rw [varX, inX, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul_C, PowerSeries.X_mul]

private lemma varY_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B)) :
    varY * F = F * varY := PowerSeries.X_mul

private lemma varX_mul_varY {B : Type*} [Ring B] :
    (varX : PowerSeries (PowerSeries B)) * varY = varY * varX := varX_mul varY

private lemma bicoeff_inX_mul_inY {B : Type*} [Ring B] (F G : PowerSeries B) (m n : ℕ) :
    ((inX F * inY G).coeff n).coeff m = F.coeff m * G.coeff n := by
  rw [inX, inY, PowerSeries.coeff_C_mul, PowerSeries.coeff_map, PowerSeries.coeff_mul_C]

private lemma bicoeff_inY_mul_inX {B : Type*} [Ring B] (F G : PowerSeries B) (m n : ℕ) :
    ((inY G * inX F).coeff n).coeff m = G.coeff n * F.coeff m := by
  rw [inX, inY, PowerSeries.coeff_mul_C, PowerSeries.coeff_map, PowerSeries.coeff_C_mul]

private lemma bicoeff_inX {B : Type*} [Ring B] (F : PowerSeries B) (m n : ℕ) :
    ((inX F).coeff n).coeff m = if n = 0 then F.coeff m else 0 := by
  rw [inX, PowerSeries.coeff_C]; split_ifs <;> simp

private lemma bicoeff_inY {B : Type*} [Ring B] (G : PowerSeries B) (m n : ℕ) :
    ((inY G).coeff n).coeff m = if m = 0 then G.coeff n else 0 := by
  rw [inY, PowerSeries.coeff_map, PowerSeries.coeff_C]

private lemma bicoeff_varX_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B)) (m n : ℕ) :
    ((varX * F).coeff n).coeff m = match m with | 0 => 0 | m' + 1 => (F.coeff n).coeff m' := by
  rw [varX, inX, PowerSeries.coeff_C_mul]
  cases m with
  | zero => simp [PowerSeries.coeff_zero_eq_constantCoeff]
  | succ m' => exact PowerSeries.coeff_succ_X_mul m' (F.coeff n)

private lemma bicoeff_varY_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B)) (m n : ℕ) :
    ((varY * F).coeff n).coeff m = match n with | 0 => 0 | n' + 1 => (F.coeff n').coeff m := by
  cases n with
  | zero => simp [varY, PowerSeries.coeff_zero_eq_constantCoeff]
  | succ n' => rw [varY, PowerSeries.coeff_succ_X_mul]

private lemma bicoeff_varY_sub_varX_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B))
    (r s : ℕ) : (((varY - varX) * F).coeff (s + 1)).coeff (r + 1) =
      (F.coeff s).coeff (r + 1) - (F.coeff (s + 1)).coeff r := by
  rw [sub_mul, map_sub, map_sub, bicoeff_varY_mul, bicoeff_varX_mul]

private lemma bicoeff_varX_mul_varY_mul {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B))
    (r s : ℕ) : ((varX * varY * F).coeff (s + 1)).coeff (r + 1) = (F.coeff s).coeff r := by
  rw [mul_assoc, bicoeff_varX_mul]; exact bicoeff_varY_mul F r (s + 1)

private lemma varY_sub_varX_mul_eq_zero {B : Type*} [Ring B] {F : PowerSeries (PowerSeries B)}
    (h : (varY - varX) * F = 0) : F = 0 := by
  have hcoeff : ∀ n, F.coeff n = 0 := fun n ↦ by
    induction n with
    | zero =>
      have h0 := congrArg (fun H : PowerSeries (PowerSeries B) ↦ H.coeff 0) h
      have hY0 : (PowerSeries.X * F).coeff 0 = 0 := by
        simp [PowerSeries.coeff_zero_eq_constantCoeff]
      rw [sub_mul, map_sub, map_zero, varY, varX, inX, PowerSeries.coeff_C_mul, hY0, zero_sub,
        neg_eq_zero] at h0
      ext m; simpa only [PowerSeries.coeff_succ_X_mul, map_zero] using
        congrArg (fun G : PowerSeries B ↦ G.coeff (m + 1)) h0
    | succ n' ih =>
      have hn := congrArg (fun H : PowerSeries (PowerSeries B) ↦ H.coeff (n' + 1)) h
      rw [sub_mul, map_sub, map_zero, varY, PowerSeries.coeff_succ_X_mul, ih, zero_sub,
        neg_eq_zero, varX, inX, PowerSeries.coeff_C_mul] at hn
      ext m; simpa only [PowerSeries.coeff_succ_X_mul, map_zero] using
        congrArg (fun G : PowerSeries B ↦ G.coeff (m + 1)) hn
  ext n m; rw [hcoeff n]; simp

private noncomputable def swapXY {B : Type*} [Ring B] :
    PowerSeries (PowerSeries B) →+* PowerSeries (PowerSeries B) where
  toFun F := PowerSeries.mk fun n ↦ PowerSeries.mk fun m ↦ (F.coeff m).coeff n
  map_one' := by
    ext n m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs <;> simp_all
  map_mul' F G := by
    ext n m; simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, map_sum]; rw [Finset.sum_comm]
  map_zero' := by ext n m; simp
  map_add' F G := by ext n m; simp

private lemma bicoeff_swapXY {B : Type*} [Ring B] (F : PowerSeries (PowerSeries B)) (m n : ℕ) :
    ((swapXY F).coeff n).coeff m = (F.coeff m).coeff n := by
  simp only [swapXY, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, PowerSeries.coeff_mk]

private lemma swapXY_inX {B : Type*} [Ring B] (F : PowerSeries B) : swapXY (inX F) = inY F := by
  ext n m; rw [bicoeff_swapXY, bicoeff_inX, bicoeff_inY]

private lemma swapXY_inY {B : Type*} [Ring B] (F : PowerSeries B) : swapXY (inY F) = inX F := by
  ext n m; rw [bicoeff_swapXY, bicoeff_inY, bicoeff_inX]

private lemma swapXY_varX {B : Type*} [Ring B] :
    swapXY (varX : PowerSeries (PowerSeries B)) = varY := by
  ext n m; rw [bicoeff_swapXY, varX, varY, bicoeff_inX, PowerSeries.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> simp_all

private lemma swapXY_varY {B : Type*} [Ring B] :
    swapXY (varY : PowerSeries (PowerSeries B)) = varX := by
  ext n m; rw [bicoeff_swapXY, varX, varY, bicoeff_inX, PowerSeries.coeff_X, PowerSeries.coeff_X]
  split_ifs <;> simp_all

private lemma rtt_iff_bivariate {B : Type*} [Ring B] (c : Fin 2 → Fin 2 → ℕ → B)
    (hc0 : ∀ i j, c i j 0 = if i = j then 1 else 0) :
    (∀ i j k l r s,
      (c i j (r + 1) * c k l s - c k l s * c i j (r + 1)) -
        (c i j r * c k l (s + 1) - c k l (s + 1) * c i j r) =
        c k j s * c i l r - c k j r * c i l s) ↔
    (∀ i j k l,
      (varY - varX) * (inX (PowerSeries.mk (c i j)) * inY (PowerSeries.mk (c k l)) -
          inY (PowerSeries.mk (c k l)) * inX (PowerSeries.mk (c i j))) =
        varX * varY * (inY (PowerSeries.mk (c k j)) * inX (PowerSeries.mk (c i l)) -
          inX (PowerSeries.mk (c k j)) * inY (PowerSeries.mk (c i l)))) := by
  have hcomm0 : ∀ i j (x : B), c i j 0 * x = x * c i j 0 := fun i j x ↦ by
    rw [hc0]; split_ifs <;> simp
  have hbi : ∀ i j k l m n,
      (((varY - varX) * (inX (PowerSeries.mk (c i j)) * inY (PowerSeries.mk (c k l)) -
          inY (PowerSeries.mk (c k l)) * inX (PowerSeries.mk (c i j)))).coeff n).coeff m =
      ((varX * varY * (inY (PowerSeries.mk (c k j)) * inX (PowerSeries.mk (c i l)) -
          inX (PowerSeries.mk (c k j)) * inY (PowerSeries.mk (c i l)))).coeff n).coeff m ↔
      (match m, n with
      | 0, _ | _, 0 => True
      | r + 1, s + 1 => (c i j (r + 1) * c k l s - c k l s * c i j (r + 1)) -
          (c i j r * c k l (s + 1) - c k l (s + 1) * c i j r) =
          c k j s * c i l r - c k j r * c i l s) := fun i j k l m n ↦ by
    rw [sub_mul, map_sub, map_sub, bicoeff_varY_mul, bicoeff_varX_mul, mul_assoc, bicoeff_varX_mul]
    cases m <;> cases n <;> simp only [map_sub, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX,
      PowerSeries.coeff_mk, bicoeff_varY_mul, hcomm0, sub_self]
  exact ⟨fun h i j k l ↦ by
      ext n m; rw [hbi]; cases m <;> cases n <;> first | trivial | exact h i j k l _ _,
    fun h i j k l r s ↦ (hbi i j k l (r + 1) (s + 1)).mp <| congrArg
      (fun F : PowerSeries (PowerSeries B) ↦ (F.coeff (s + 1)).coeff (r + 1)) (h i j k l)⟩

end BivariateSeries

/-! ### Comultiplication on `YangianGl2` -/

section Comultiplication

private def comulCoeff (i j : Fin 2) (m : ℕ) : YangianGl2 ⊗[ℂ] YangianGl2 :=
  ∑ k : Fin 2, ∑ r ∈ Finset.range (m + 1), tCoeff i k r ⊗ₜ[ℂ] tCoeff k j (m - r)

private lemma comulCoeff_zero (i j : Fin 2) : comulCoeff i j 0 = if i = j then 1 else 0 := by
  fin_cases i <;> fin_cases j <;> simp [comulCoeff, Fin.sum_univ_two, Algebra.TensorProduct.one_def]

private noncomputable def tSeriesGl2 (i j : Fin 2) : PowerSeries YangianGl2 :=
  PowerSeries.mk (tCoeff i j)

private lemma tSeriesGl2_rtt_bivariate (i j k l : Fin 2) :
    (varY - varX) * (inX (tSeriesGl2 i j) * inY (tSeriesGl2 k l) -
        inY (tSeriesGl2 k l) * inX (tSeriesGl2 i j)) =
      varX * varY * (inY (tSeriesGl2 k j) * inX (tSeriesGl2 i l) -
        inX (tSeriesGl2 k j) * inY (tSeriesGl2 i l)) :=
  (rtt_iff_bivariate tCoeff (fun _ _ ↦ rfl)).mp tCoeff_rtt i j k l

private lemma rtt_prod_step {R : Type*} [Ring R] {z w ax ay bx by_ rA rB : R}
    (h1 : bx * ay = ay * bx) (h2 : by_ * ax = ax * by_)
    (hz : z * (ay * ax) = ay * ax * z) (hw : w * (ay * ax) = ay * ax * w)
    (hA : z * (ax * ay - ay * ax) = w * rA) (hB : z * (bx * by_ - by_ * bx) = w * rB) :
    z * (ax * bx * (ay * by_) - ay * by_ * (ax * bx)) =
      w * (rA * (bx * by_) + ay * ax * rB) := by
  rw [show ax * bx * (ay * by_) = ax * ay * (bx * by_) by
      rw [mul_assoc ax bx, ← mul_assoc bx ay, h1, mul_assoc ay bx, ← mul_assoc ax ay],
    show ay * by_ * (ax * bx) = ay * ax * (by_ * bx) by
      rw [mul_assoc ay by_, ← mul_assoc by_ ax, h2, mul_assoc ax by_, ← mul_assoc ay ax],
    show z * (ax * ay * (bx * by_) - ay * ax * (by_ * bx)) =
      z * (ax * ay - ay * ax) * (bx * by_) + (z * (ay * ax)) * (bx * by_ - by_ * bx) by
        noncomm_ring,
    hz, mul_assoc (ay * ax), hA, hB,
    show w * rA * (bx * by_) + ay * ax * (w * rB) =
      w * (rA * (bx * by_)) + (ay * ax * w) * rB by noncomm_ring, ← hw]; noncomm_ring

private lemma rtt_comul_abstract {R : Type*} [Ring R] (z w : R) (AX AY BX BY : Fin 2 → Fin 2 → R)
    (hcommXY : ∀ p q u v, BX u v * AY p q = AY p q * BX u v)
    (hcommYX : ∀ p q u v, BY u v * AX p q = AX p q * BY u v)
    (hz : ∀ x, z * x = x * z) (hw : ∀ x, w * x = x * w)
    (hA : ∀ p q u v,
      z * (AX p q * AY u v - AY u v * AX p q) = w * (AY u q * AX p v - AX u q * AY p v))
    (hB : ∀ p q u v,
      z * (BX p q * BY u v - BY u v * BX p q) = w * (BY u q * BX p v - BX u q * BY p v))
    (a b c d : Fin 2) :
    z * ((∑ p : Fin 2, AX a p * BX p b) * (∑ q : Fin 2, AY c q * BY q d) -
        (∑ q : Fin 2, AY c q * BY q d) * (∑ p : Fin 2, AX a p * BX p b)) =
      w * ((∑ q : Fin 2, AY c q * BY q b) * (∑ p : Fin 2, AX a p * BX p d) -
        (∑ p : Fin 2, AX c p * BX p b) * (∑ q : Fin 2, AY a q * BY q d)) := by
  rw [Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum, Finset.sum_mul_sum]
  conv_lhs => arg 2; arg 2; rw [Finset.sum_comm]
  rw [← Finset.sum_sub_distrib, Finset.mul_sum,
    show ∑ p : Fin 2, z * (∑ q : Fin 2, AX a p * BX p b * (AY c q * BY q d) -
        ∑ q : Fin 2, AY c q * BY q d * (AX a p * BX p b)) =
      w * (∑ p : Fin 2, ∑ q : Fin 2, ((AY c p * AX a q - AX c p * AY a q) * (BX p b * BY q d) +
        AY c q * AX a p * (BY q b * BX p d - BX q b * BY p d))) by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun p _ ↦ ?_
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun q _ ↦
        rtt_prod_step (hcommXY c q p b) (hcommYX a p q d) (hz _) (hw _) (hA a p c q) (hB p b q d)]
  congr 1; simp_rw [Finset.sum_add_distrib, sub_mul, mul_sub, Finset.sum_sub_distrib]
  rw [show (∑ p : Fin 2, ∑ q : Fin 2, AY c p * AX a q * (BX p b * BY q d)) =
    (∑ p : Fin 2, ∑ q : Fin 2, AY c q * AX a p * (BX q b * BY p d)) from Finset.sum_comm,
    sub_add_sub_cancel']; congr 1
  · rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun p _ ↦ by
      rw [mul_assoc (AY c q), ← mul_assoc (AX a p), ← hcommYX a p q b, mul_assoc (BY q b),
        ← mul_assoc (AY c q)]
  · exact Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ by
      rw [mul_assoc (AX c p), ← mul_assoc (AY a q), ← hcommXY a q p b, mul_assoc (BX p b),
        ← mul_assoc (AX c p)]

private lemma comulCoeff_rtt (i j k l : Fin 2) (r s : ℕ) :
    (comulCoeff i j (r + 1) * comulCoeff k l s - comulCoeff k l s * comulCoeff i j (r + 1)) -
      (comulCoeff i j r * comulCoeff k l (s + 1) - comulCoeff k l (s + 1) * comulCoeff i j r) =
      comulCoeff k j s * comulCoeff i l r - comulCoeff k j r * comulCoeff i l s := by
  refine (rtt_iff_bivariate comulCoeff comulCoeff_zero).mpr (fun a b c d ↦ ?_) i j k l r s
  let L : YangianGl2 →+* YangianGl2 ⊗[ℂ] YangianGl2 :=
    (Algebra.TensorProduct.includeLeft (R := ℂ) (S := ℂ)
      (A := YangianGl2) (B := YangianGl2)).toRingHom
  let R : YangianGl2 →+* YangianGl2 ⊗[ℂ] YangianGl2 :=
    (Algebra.TensorProduct.includeRight (R := ℂ) (A := YangianGl2) (B := YangianGl2)).toRingHom
  let A (p q : Fin 2) := PowerSeries.map L (tSeriesGl2 p q)
  let B (p q : Fin 2) := PowerSeries.map R (tSeriesGl2 p q)
  have hD : ∀ p q, PowerSeries.mk (comulCoeff p q) = ∑ u : Fin 2, A p u * B u q := fun p q ↦ by
    ext m; rw [PowerSeries.coeff_mk, comulCoeff, map_sum]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun x y ↦ (A p u).coeff x * (B u q).coeff y)]
    exact Finset.sum_congr rfl fun x _ ↦ by
      simp [A, B, L, R, tSeriesGl2, Algebra.TensorProduct.tmul_mul_tmul]
  have hLR : ∀ x y : YangianGl2, L x * R y = R y * L x := fun x y ↦ by
    simp [L, R, Algebra.TensorProduct.tmul_mul_tmul]
  have hmap_rtt : ∀ (φ : YangianGl2 →+* YangianGl2 ⊗[ℂ] YangianGl2) (p q u v : Fin 2),
      (varY - varX) * (inX (PowerSeries.map φ (tSeriesGl2 p q)) *
          inY (PowerSeries.map φ (tSeriesGl2 u v)) -
        inY (PowerSeries.map φ (tSeriesGl2 u v)) * inX (PowerSeries.map φ (tSeriesGl2 p q))) =
      varX * varY * (inY (PowerSeries.map φ (tSeriesGl2 u q)) *
          inX (PowerSeries.map φ (tSeriesGl2 p v)) -
        inX (PowerSeries.map φ (tSeriesGl2 u q)) * inY (PowerSeries.map φ (tSeriesGl2 p v))) := by
    intro φ p q u v; let Φ := PowerSeries.map (PowerSeries.map φ)
    simpa only [map_mul, map_sub,
      show Φ varX = varX by ext n m; simp [Φ, varX, inX, PowerSeries.coeff_C],
      show Φ varY = varY by ext n m; simp [Φ, varY, PowerSeries.coeff_X],
      show ∀ F, Φ (inX F) = inX (PowerSeries.map φ F) from fun F ↦ by
        ext n m; simp [Φ, inX, PowerSeries.coeff_C],
      show ∀ F, Φ (inY F) = inY (PowerSeries.map φ F) from fun F ↦ by
        ext n m; simp [Φ, inY, PowerSeries.coeff_C]] using
      congrArg Φ (tSeriesGl2_rtt_bivariate p q u v)
  simp only [hD, map_sum, map_mul]
  exact rtt_comul_abstract (varY - varX) (varX * varY)
    (fun p q ↦ inX (A p q)) (fun p q ↦ inY (A p q))
    (fun p q ↦ inX (B p q)) (fun p q ↦ inY (B p q))
    (fun p q u v ↦ by ext n m; simp [bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, A, B, hLR])
    (fun p q u v ↦ by ext n m; simp [bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, A, B, hLR])
    (fun Z ↦ by rw [sub_mul, mul_sub, varY_mul, varX_mul])
    (fun Z ↦ by rw [mul_assoc, varY_mul, ← mul_assoc, varX_mul, mul_assoc])
    (hmap_rtt L) (hmap_rtt R) a b c d

/-- Comultiplication `Δ : YangianGl2 →ₐ[ℂ] YangianGl2 ⊗[ℂ] YangianGl2` sending
`t^{(m)}_{ij} ↦ ∑_k ∑_{r=0}^m t^{(r)}_{ik} ⊗ t^{(m-r)}_{kj}`. -/
def comulGl2 : YangianGl2 →ₐ[ℂ] YangianGl2 ⊗[ℂ] YangianGl2 :=
  liftGl2 (fun i j r ↦ comulCoeff i j (r + 1)) fun i j k l r s ↦ by
    have hcoeff : ∀ a b m,
        coeffOfGen (fun p q t ↦ comulCoeff p q (t + 1)) a b m = comulCoeff a b m := fun a b m ↦ by
      cases m with | zero => exact (comulCoeff_zero a b).symm | succ p => rfl
    simpa only [hcoeff] using comulCoeff_rtt i j k l r s

@[simp] theorem comulGl2_tGen (i j : Fin 2) (r : ℕ) :
    comulGl2 (tGen i j r) =
      ∑ k : Fin 2, ∑ s ∈ Finset.range (r + 2), tCoeff i k s ⊗ₜ[ℂ] tCoeff k j (r + 1 - s) :=
  liftGl2_tGen ..

theorem comulGl2_tCoeff (i j : Fin 2) (m : ℕ) :
    comulGl2 (tCoeff i j m) =
      ∑ k : Fin 2, ∑ s ∈ Finset.range (m + 1), tCoeff i k s ⊗ₜ[ℂ] tCoeff k j (m - s) := by
  cases m with
  | zero =>
    rw [tCoeff_zero]; change _ = comulCoeff i j 0; rw [comulCoeff_zero]; split_ifs <;> simp
  | succ r => exact comulGl2_tGen i j r

end Comultiplication

/-! ### Gauss Decomposition and Embedding `YangianSl2 →ₐ[ℂ] YangianGl2` -/

section GaussEmbedding

private lemma tCoeff_same_comm (i j : Fin 2) (r s : ℕ) :
    tCoeff i j r * tCoeff i j s = tCoeff i j s * tCoeff i j r := by
  induction s generalizing r with
  | zero => simp only [tCoeff_zero]; split_ifs <;> simp
  | succ s ih =>
    have h := tCoeff_rtt i j i j r s
    rw [ih (r + 1), sub_self, zero_sub, ih r, sub_self, neg_eq_zero] at h; exact sub_eq_zero.mp h

private lemma tSeriesGl2_same_comm (i j : Fin 2) :
    inX (tSeriesGl2 i j) * inY (tSeriesGl2 i j) = inY (tSeriesGl2 i j) * inX (tSeriesGl2 i j) := by
  ext n m; simp [bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, tSeriesGl2, tCoeff_same_comm]

private noncomputable def d1Series : PowerSeries YangianGl2 := tSeriesGl2 0 0

private lemma d1Series_coeff_zero : d1Series.coeff 0 = 1 := by simp [d1Series, tSeriesGl2]

private noncomputable def d1InvSeries : PowerSeries YangianGl2 := invConstOne d1Series

private noncomputable def gaussESeries : PowerSeries YangianGl2 := -(d1InvSeries * tSeriesGl2 0 1)

private noncomputable def gaussFSeries : PowerSeries YangianGl2 := -(tSeriesGl2 1 0 * d1InvSeries)

private noncomputable def gaussD2Series : PowerSeries YangianGl2 :=
  tSeriesGl2 1 1 - tSeriesGl2 1 0 * d1InvSeries * tSeriesGl2 0 1

private noncomputable def gaussHSeries : PowerSeries YangianGl2 := d1InvSeries * gaussD2Series

/-- The `m`-th coefficient of the formal inverse `d₁(u)⁻¹ = t₀₀(u)⁻¹` in `YangianGl2`. -/
noncomputable def d1Inv (m : ℕ) : YangianGl2 := d1InvSeries.coeff m

@[simp] theorem d1Inv_zero : d1Inv 0 = 1 := invConstOne_coeff_zero d1Series

theorem d1Inv_succ (m : ℕ) :
    d1Inv (m + 1) = -∑ r ∈ Finset.range (m + 1), d1Inv r * tCoeff 0 0 (m + 1 - r) := by
  change (invConstOne d1Series).coeff (m + 1) = _
  rw [invConstOne, PowerSeries.coeff_mk, invSeriesCoeff,
    Fin.sum_univ_eq_sum_range (fun r ↦ invSeriesCoeff (fun k ↦ d1Series.coeff k) r *
      d1Series.coeff (m + 1 - r))]
  congr 1; exact Finset.sum_congr rfl fun r _ ↦ by
    simp [d1Inv, d1InvSeries, invConstOne, d1Series, tSeriesGl2]

/-- The `r`-th Gauss raising element `e_r` in `YangianGl2`, extracted from `-d₁(u)⁻¹ t₀₁(u)`. -/
noncomputable def gaussE (r : ℕ) : YangianGl2 := gaussESeries.coeff (r + 1)

/-- The `r`-th Gauss lowering element `f_r` in `YangianGl2`, extracted from `-t₁₀(u) d₁(u)⁻¹`. -/
noncomputable def gaussF (r : ℕ) : YangianGl2 := gaussFSeries.coeff (r + 1)

/-- The `m`-th coefficient of `d₂(u) = t₁₁(u) - t₁₀(u) d₁(u)⁻¹ t₀₁(u)` in `YangianGl2`. -/
noncomputable def gaussD2 (m : ℕ) : YangianGl2 := gaussD2Series.coeff m

/-- The `r`-th Gauss Cartan element `h_r` in `YangianGl2`, extracted from `d₁(u)⁻¹ d₂(u)`. -/
noncomputable def gaussH (r : ℕ) : YangianGl2 := gaussHSeries.coeff (r + 1)

theorem gaussE_eq_sum (r : ℕ) :
    gaussE r = -∑ s ∈ Finset.range (r + 2), d1Inv s * tCoeff 0 1 (r + 1 - s) := by
  change (-(d1InvSeries * tSeriesGl2 0 1)).coeff (r + 1) = _
  rw [map_neg, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ d1InvSeries.coeff a * (tSeriesGl2 0 1).coeff b)]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp [d1Inv, tSeriesGl2]

theorem gaussF_eq_sum (r : ℕ) :
    gaussF r = -∑ s ∈ Finset.range (r + 2), tCoeff 1 0 s * d1Inv (r + 1 - s) := by
  change (-(tSeriesGl2 1 0 * d1InvSeries)).coeff (r + 1) = _
  rw [map_neg, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (tSeriesGl2 1 0).coeff a * d1InvSeries.coeff b)]
  congr 1; exact Finset.sum_congr rfl fun s _ ↦ by simp [d1Inv, tSeriesGl2]

private lemma gaussESeries_coeff_zero : gaussESeries.coeff 0 = 0 := by
  rw [gaussESeries, map_neg, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]; simp [tSeriesGl2]

private lemma gaussD2Series_coeff_zero : gaussD2Series.coeff 0 = 1 := by
  rw [gaussD2Series, map_sub, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero,
    Finset.sum_singleton]; simp [tSeriesGl2]

private lemma gaussHSeries_coeff_zero : gaussHSeries.coeff 0 = 1 := by
  rw [gaussHSeries, PowerSeries.coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
    d1InvSeries, invConstOne_coeff_zero, gaussD2Series_coeff_zero, one_mul]

theorem gaussD2_eq_sum (m : ℕ) :
    gaussD2 m = tCoeff 1 1 m + ∑ a ∈ Finset.range m, tCoeff 1 0 a * gaussE (m - 1 - a) := by
  have heq : gaussD2Series = tSeriesGl2 1 1 + tSeriesGl2 1 0 * gaussESeries := by
    rw [gaussD2Series, gaussESeries, mul_neg, mul_assoc, sub_eq_add_neg]
  change gaussD2Series.coeff m = _
  rw [heq, map_add, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ (tSeriesGl2 1 0).coeff a * gaussESeries.coeff b),
    Finset.sum_range_succ, Nat.sub_self, gaussESeries_coeff_zero, mul_zero, add_zero]
  simp only [tSeriesGl2, PowerSeries.coeff_mk]
  congr 1; refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [show m - a = m - 1 - a + 1 by have := Finset.mem_range.mp ha; omega]; rfl

theorem gaussH_eq_sum (r : ℕ) :
    gaussH r = ∑ s ∈ Finset.range (r + 2), d1Inv s * gaussD2 (r + 1 - s) := by
  change (d1InvSeries * gaussD2Series).coeff (r + 1) = _
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b ↦ d1InvSeries.coeff a * gaussD2Series.coeff b)]; rfl

private lemma d1Series_comm_inXY :
    inX d1Series * inY d1Series = inY d1Series * inX d1Series := tSeriesGl2_same_comm 0 0

private lemma d1InvSeries_mul_d1Series : d1InvSeries * d1Series = 1 :=
  invConstOne_mul d1Series_coeff_zero

private lemma d1Series_mul_d1InvSeries : d1Series * d1InvSeries = 1 :=
  mul_invConstOne d1Series_coeff_zero

private lemma inX_d1Inv_mul : inX d1InvSeries * inX d1Series = 1 := by
  rw [← map_mul, d1InvSeries_mul_d1Series, map_one]

private lemma inX_d1_mul_inv : inX d1Series * inX d1InvSeries = 1 := by
  rw [← map_mul, d1Series_mul_d1InvSeries, map_one]

private lemma inY_d1Inv_mul : inY d1InvSeries * inY d1Series = 1 := by
  rw [← map_mul, d1InvSeries_mul_d1Series, map_one]

private lemma inY_d1_mul_inv : inY d1Series * inY d1InvSeries = 1 := by
  rw [← map_mul, d1Series_mul_d1InvSeries, map_one]

private lemma inX_d1_comm_inY_d1Inv :
    inX d1Series * inY d1InvSeries = inY d1InvSeries * inX d1Series := by
  rw [← one_mul (inX d1Series * inY d1InvSeries), ← inY_d1Inv_mul, mul_assoc (inY d1InvSeries),
    ← mul_assoc (inY d1Series), ← d1Series_comm_inXY, mul_assoc (inX d1Series), inY_d1_mul_inv,
    mul_one]

private lemma t01_eq_neg_d1_e : tSeriesGl2 0 1 = -(d1Series * gaussESeries) := by
  rw [gaussESeries, mul_neg, neg_neg, ← mul_assoc, d1Series_mul_d1InvSeries, one_mul]

private lemma t10_eq_neg_f_d1 : tSeriesGl2 1 0 = -(gaussFSeries * d1Series) := by
  rw [gaussFSeries, neg_mul, neg_neg, mul_assoc, d1InvSeries_mul_d1Series, mul_one]

private lemma t11_eq_d2_add_f_d1_e :
    tSeriesGl2 1 1 = gaussD2Series + gaussFSeries * d1Series * gaussESeries := by
  have h : gaussFSeries * d1Series * gaussESeries =
      tSeriesGl2 1 0 * d1InvSeries * tSeriesGl2 0 1 := by
    rw [gaussFSeries, gaussESeries, neg_mul, neg_mul, mul_neg, neg_neg, mul_assoc (tSeriesGl2 1 0),
      d1InvSeries_mul_d1Series, mul_one, ← mul_assoc]
  rw [gaussD2Series, h, sub_add_cancel]

private lemma cent_varY_sub_varX {B : Type*} [Ring B] (Z : PowerSeries (PowerSeries B)) :
    (varY - varX) * Z = Z * (varY - varX) := by rw [sub_mul, mul_sub, varY_mul, varX_mul]

private lemma cent_varX_mul_varY {B : Type*} [Ring B] (Z : PowerSeries (PowerSeries B)) :
    (varX * varY) * Z = Z * (varX * varY) := by
  rw [mul_assoc, varY_mul, ← mul_assoc, varX_mul, mul_assoc]

private lemma gauss_d1_comm_e_abs {R : Type*} [Ring R] {z w d1X d1Y d1iY eX eY : R}
    (hz : z * d1iY = d1iY * z) (hw : w * d1iY = d1iY * w)
    (hcomm : d1iY * d1X = d1X * d1iY) (hinv : d1iY * d1Y = 1)
    (hrtt : z * (d1X * (-(d1Y * eY)) - (-(d1Y * eY)) * d1X) =
      w * (d1Y * (-(d1X * eX)) - d1X * (-(d1Y * eY)))) :
    z * (d1X * eY - eY * d1X) = w * (d1X * (eX - eY)) := by
  have h1 := congrArg (d1iY * ·) hrtt
  rw [← mul_assoc d1iY z, ← hz, mul_assoc z, ← mul_assoc d1iY w, ← hw, mul_assoc w,
    show d1iY * (d1X * -(d1Y * eY) - -(d1Y * eY) * d1X) =
      -((d1iY * d1X) * d1Y * eY) + (d1iY * d1Y) * eY * d1X by noncomm_ring,
    show d1iY * (d1Y * -(d1X * eX) - d1X * -(d1Y * eY)) =
      -((d1iY * d1Y) * d1X * eX) + (d1iY * d1X) * d1Y * eY by noncomm_ring,
    hcomm, mul_assoc d1X, hinv] at h1
  exact neg_inj.mp (by rw [show -(z * (d1X * eY - eY * d1X)) =
    z * (-(d1X * 1 * eY) + 1 * eY * d1X) by noncomm_ring, h1]; noncomm_ring)

private lemma gauss_d1_comm_f_abs {R : Type*} [Ring R] {z w d1X d1Y d1iY fX fY : R}
    (hcomm : d1X * d1iY = d1iY * d1X) (hinv : d1Y * d1iY = 1)
    (hrtt : z * (d1X * (-(fY * d1Y)) - (-(fY * d1Y)) * d1X) =
      w * ((-(fY * d1Y)) * d1X - (-(fX * d1X)) * d1Y)) :
    z * (d1X * fY - fY * d1X) = -(w * ((fX - fY) * d1X)) := by
  have h1 := congrArg (· * d1iY) hrtt
  rw [show z * (d1X * -(fY * d1Y) - -(fY * d1Y) * d1X) * d1iY =
      z * (-(d1X * fY * (d1Y * d1iY)) + fY * d1Y * (d1X * d1iY)) by noncomm_ring,
    show w * (-(fY * d1Y) * d1X - -(fX * d1X) * d1Y) * d1iY =
      w * (-(fY * d1Y * (d1X * d1iY)) + fX * d1X * (d1Y * d1iY)) by noncomm_ring,
    hcomm, ← mul_assoc (fY * d1Y), mul_assoc fY, hinv] at h1
  exact neg_eq_iff_eq_neg.mp (by rw [show -(z * (d1X * fY - fY * d1X)) =
    z * (-(d1X * fY * 1) + fY * 1 * d1X) by noncomm_ring, h1]; noncomm_ring)

private lemma gauss_e_rel_abs {R : Type*} [Ring R] {z w d1X d1Y d1iX d1iY eX eY : R}
    (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w)
    (hcomm : d1X * d1Y = d1Y * d1X) (hinvX : d1iX * d1X = 1) (hinvY : d1iY * d1Y = 1)
    (hT : (-(d1X * eX)) * (-(d1Y * eY)) = (-(d1Y * eY)) * (-(d1X * eX)))
    (hXY : z * (d1X * eY - eY * d1X) = w * (d1X * (eX - eY)))
    (hYX : z * (d1Y * eX - eX * d1Y) = w * (d1Y * (eX - eY))) :
    z * (eX * eY - eY * eX) + w * ((eX - eY) * (eX - eY)) = 0 := by
  have hsw : ∀ {a b c : R}, z * (a * b - b * a) = w * (a * c) →
      z * (b * a) = a * (z * b - w * c) := fun {a b c} h ↦ by
    rw [show z * (b * a) = (z * a) * b - z * (a * b - b * a) by noncomm_ring,
      h, hz a, ← mul_assoc w a, hw a]; noncomm_ring
  have hT' : z * (d1X * eX * (d1Y * eY)) = z * (d1Y * eY * (d1X * eX)) :=
    congrArg (z * ·) (by simpa [neg_mul, mul_neg, neg_neg] using hT)
  rw [show z * (d1X * eX * (d1Y * eY)) = (z * d1X) * (eX * d1Y) * eY by noncomm_ring,
    hz d1X, show d1X * z * (eX * d1Y) * eY = d1X * (z * (eX * d1Y)) * eY by noncomm_ring,
    hsw hYX, show z * (d1Y * eY * (d1X * eX)) = (z * d1Y) * (eY * d1X) * eX by noncomm_ring,
    hz d1Y, show d1Y * z * (eY * d1X) * eX = d1Y * (z * (eY * d1X)) * eX by noncomm_ring,
    hsw hXY, show d1Y * (d1X * (z * eY - w * (eX - eY))) * eX =
      (d1Y * d1X) * ((z * eY - w * (eX - eY)) * eX) by noncomm_ring, ← hcomm,
    show d1X * (d1Y * (z * eX - w * (eX - eY))) * eY =
      (d1X * d1Y) * ((z * eX - w * (eX - eY)) * eY) by noncomm_ring] at hT'
  have hc : (d1iY * d1iX) * (d1X * d1Y) = 1 := by
    rw [mul_assoc, ← mul_assoc d1iX d1X, hinvX, one_mul, hinvY]
  have h2 : (z * eX - w * (eX - eY)) * eY = (z * eY - w * (eX - eY)) * eX := by
    simpa only [← mul_assoc, hc, one_mul] using congrArg ((d1iY * d1iX) * ·) hT'
  rw [show z * (eX * eY - eY * eX) + w * ((eX - eY) * (eX - eY)) =
    (z * eX - w * (eX - eY)) * eY - (z * eY - w * (eX - eY)) * eX by noncomm_ring, h2, sub_self]

private lemma gauss_d1_comm_d2_abs {R : Type*} [Ring R] {z w d1X d1Y eX eY fX fY d2Y : R}
    (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w) (hcomm : d1X * d1Y = d1Y * d1X)
    (hE : z * (d1X * eY - eY * d1X) = w * (d1X * (eX - eY)))
    (hF : z * (d1X * fY - fY * d1X) = -(w * ((fX - fY) * d1X)))
    (hrtt : z * (d1X * (d2Y + fY * d1Y * eY) - (d2Y + fY * d1Y * eY) * d1X) =
      w * ((-(fY * d1Y)) * (-(d1X * eX)) - (-(fX * d1X)) * (-(d1Y * eY)))) :
    z * (d1X * d2Y - d2Y * d1X) = 0 := by
  have h2 : fY * d1Y * (z * (d1X * eY - eY * d1X)) =
      z * (fY * d1X * d1Y * eY - fY * d1Y * eY * d1X) := by
    rw [← mul_assoc, ← hz (fY * d1Y), mul_assoc z, mul_sub, ← mul_assoc (fY * d1Y),
      mul_assoc fY d1Y d1X, ← hcomm]; noncomm_ring
  have hpart : z * (d1X * (fY * d1Y * eY) - fY * d1Y * eY * d1X) =
      w * (fY * d1Y * (d1X * eX) - fX * d1X * (d1Y * eY)) := by
    rw [show z * (d1X * (fY * d1Y * eY) - fY * d1Y * eY * d1X) =
      z * (d1X * fY - fY * d1X) * (d1Y * eY) + fY * d1Y * (z * (d1X * eY - eY * d1X)) by
        rw [h2]; noncomm_ring,
      hF, hE, ← mul_assoc (fY * d1Y) w, ← hw (fY * d1Y),
      show -(w * ((fX - fY) * d1X)) * (d1Y * eY) + w * (fY * d1Y) * (d1X * (eX - eY)) =
        w * (fY * d1Y * (d1X * eX) - fX * d1X * (d1Y * eY) +
          (fY * (d1X * d1Y) * eY - fY * (d1Y * d1X) * eY)) by noncomm_ring,
      hcomm, sub_self, add_zero]
  rw [show z * (d1X * (d2Y + fY * d1Y * eY) - (d2Y + fY * d1Y * eY) * d1X) =
      z * (d1X * d2Y - d2Y * d1X) + z * (d1X * (fY * d1Y * eY) - fY * d1Y * eY * d1X) by
        noncomm_ring,
    show (-(fY * d1Y)) * (-(d1X * eX)) - (-(fX * d1X)) * (-(d1Y * eY)) =
      fY * d1Y * (d1X * eX) - fX * d1X * (d1Y * eY) by noncomm_ring, hpart] at hrtt
  exact add_right_cancel (hrtt.trans (zero_add _).symm)

private lemma gauss_e_comm_f_abs {R : Type*} [Ring R]
    {z w d1X d1Y d1iX d1iY eX eY fX fY d2X d2Y : R}
    (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w)
    (hcomm : d1X * d1Y = d1Y * d1X) (hinvX : d1iX * d1X = 1) (hinvY : d1Y * d1iY = 1)
    (hd1d2 : d1X * d2Y = d2Y * d1X) (hd2iY : d2Y * d1iY = d1iY * d2Y)
    (hEXY : z * (d1X * eY - eY * d1X) = w * (d1X * (eX - eY)))
    (hEYX : z * (d1Y * eX - eX * d1Y) = w * (d1Y * (eX - eY)))
    (hFXY : z * (d1X * fY - fY * d1X) = -(w * ((fX - fY) * d1X)))
    (hrtt : z * ((-(d1X * eX)) * (-(fY * d1Y)) - (-(fY * d1Y)) * (-(d1X * eX))) =
      w * ((d2Y + fY * d1Y * eY) * d1X - (d2X + fX * d1X * eX) * d1Y)) :
    z * (z * (eX * fY - fY * eX) - w * (d1iY * d2Y - d1iX * d2X)) = 0 := by
  have heYd1X : z * (eY * d1X) = d1X * ((z + w) * eY - w * eX) := by
    rw [show z * (eY * d1X) = (z * d1X) * eY - z * (d1X * eY - eY * d1X) by noncomm_ring,
      hEXY, hz d1X, ← mul_assoc w d1X, hw d1X]; noncomm_ring
  have heXd1Y : z * (eX * d1Y) = d1Y * ((z - w) * eX + w * eY) := by
    rw [show z * (eX * d1Y) = (z * d1Y) * eX - z * (d1Y * eX - eX * d1Y) by noncomm_ring,
      hEYX, hz d1Y, ← mul_assoc w d1Y, hw d1Y]; noncomm_ring
  have hf : -(w * (fX * d1X)) - z * (d1X * fY) = -((z + w) * (fY * d1X)) := by
    rw [show -(w * (fX * d1X)) - z * (d1X * fY) =
      -(w * (fX * d1X)) - z * (fY * d1X) - z * (d1X * fY - fY * d1X) by noncomm_ring, hFXY]
    noncomm_ring
  have hT : z * (w * (fY * d1Y * eY * d1X) + z * (fY * d1Y * d1X * eX) -
      w * (fX * d1X * eX * d1Y) - z * (d1X * fY * eX * d1Y)) = 0 := by
    rw [show w * (fY * d1Y * eY * d1X) + z * (fY * d1Y * d1X * eX) - w * (fX * d1X * eX * d1Y) -
        z * (d1X * fY * eX * d1Y) = w * (fY * d1Y * eY * d1X) + z * (fY * d1Y * d1X * eX) +
          (-(w * (fX * d1X)) - z * (d1X * fY)) * (eX * d1Y) by noncomm_ring, hf,
      show w * (fY * d1Y * eY * d1X) + z * (fY * d1Y * d1X * eX) +
        -((z + w) * (fY * d1X)) * (eX * d1Y) = w * (fY * d1Y * (eY * d1X)) +
          z * (fY * (d1Y * d1X) * eX) - (z + w) * (fY * d1X * (eX * d1Y)) by noncomm_ring,
      mul_sub, mul_add]
    have hA : z * (w * (fY * d1Y * (eY * d1X))) =
        fY * (d1X * d1Y) * (w * ((z + w) * eY - w * eX)) := by
      rw [← mul_assoc, hz w, mul_assoc w, ← mul_assoc z, hz (fY * d1Y), mul_assoc (fY * d1Y),
        heYd1X, show w * (fY * d1Y * (d1X * ((z + w) * eY - w * eX))) =
          (w * (fY * (d1Y * d1X))) * ((z + w) * eY - w * eX) by noncomm_ring,
        ← hcomm, hw (fY * (d1X * d1Y))]; noncomm_ring
    have hB : z * (z * (fY * (d1Y * d1X) * eX)) = fY * (d1X * d1Y) * (z * z * eX) := by
      rw [← hcomm, ← mul_assoc z (fY * (d1X * d1Y)), hz (fY * (d1X * d1Y)),
        mul_assoc (fY * (d1X * d1Y)), ← mul_assoc z (fY * (d1X * d1Y)), hz (fY * (d1X * d1Y)),
        mul_assoc (fY * (d1X * d1Y)), ← mul_assoc z z]
    have hC : z * ((z + w) * (fY * d1X * (eX * d1Y))) =
        fY * (d1X * d1Y) * ((z + w) * ((z - w) * eX + w * eY)) := by
      rw [← mul_assoc, hz (z + w), mul_assoc (z + w), ← mul_assoc z, hz (fY * d1X),
        mul_assoc (fY * d1X), heXd1Y,
        show (z + w) * (fY * d1X * (d1Y * ((z - w) * eX + w * eY))) =
          ((z + w) * (fY * (d1X * d1Y))) * ((z - w) * eX + w * eY) by noncomm_ring,
        show (z + w) * (fY * (d1X * d1Y)) = fY * (d1X * d1Y) * (z + w) by
          rw [add_mul, mul_add, hz, hw]]; noncomm_ring
    rw [hA, hB, hC, ← mul_add, ← mul_sub,
      show w * ((z + w) * eY - w * eX) + z * z * eX - (z + w) * ((z - w) * eX + w * eY) =
        (w * z - z * w) * eY + (z * w - w * z) * eX by noncomm_ring, hz w]; noncomm_ring
  have hmain : z * (d1X * (z * (eX * fY - fY * eX)) * d1Y - w * (d2Y * d1X - d2X * d1Y)) = 0 := by
    rw [show (-(d1X * eX)) * (-(fY * d1Y)) - (-(fY * d1Y)) * (-(d1X * eX)) =
      d1X * eX * fY * d1Y - fY * d1Y * d1X * eX by noncomm_ring] at hrtt
    rw [← mul_assoc d1X z, ← hz d1X,
      show z * d1X * (eX * fY - fY * eX) * d1Y - w * (d2Y * d1X - d2X * d1Y) =
        z * (d1X * eX * fY * d1Y - fY * d1Y * d1X * eX) + z * (fY * d1Y * d1X * eX) -
          z * (d1X * fY * eX * d1Y) - w * (d2Y * d1X - d2X * d1Y) by noncomm_ring,
      hrtt, show w * ((d2Y + fY * d1Y * eY) * d1X - (d2X + fX * d1X * eX) * d1Y) +
        z * (fY * d1Y * d1X * eX) - z * (d1X * fY * eX * d1Y) - w * (d2Y * d1X - d2X * d1Y) =
        w * (fY * d1Y * eY * d1X) + z * (fY * d1Y * d1X * eX) - w * (fX * d1X * eX * d1Y) -
          z * (d1X * fY * eX * d1Y) by noncomm_ring, hT]
  have hmid : d1iX * (d1X * (z * (eX * fY - fY * eX)) * d1Y -
      w * (d2Y * d1X - d2X * d1Y)) * d1iY =
      z * (eX * fY - fY * eX) - w * (d1iY * d2Y - d1iX * d2X) := by
    rw [mul_sub, sub_mul, ← mul_assoc d1iX, ← mul_assoc d1iX, hinvX, one_mul, mul_assoc, hinvY,
      mul_one, ← mul_assoc d1iX w, ← hw d1iX,
      show w * d1iX * (d2Y * d1X - d2X * d1Y) * d1iY =
        w * (d1iX * (d2Y * d1X) * d1iY - d1iX * d2X * (d1Y * d1iY)) by noncomm_ring,
      ← hd1d2, show d1iX * (d1X * d2Y) * d1iY = (d1iX * d1X) * (d2Y * d1iY) by noncomm_ring,
      hinvX, hinvY, one_mul, mul_one, hd2iY]
  rw [← hmid, ← mul_assoc, ← mul_assoc, hz d1iX, mul_assoc d1iX, mul_assoc d1iX, hmain,
    zero_mul, mul_zero]

private lemma gauss_d2_comm_e_abs {R : Type*} [Ring R]
    {z w d1X d1Y d1iX d1iY eX eY fX fY d2X d2Y : R}
    (hz : ∀ a, z * a = a * z) (hw : ∀ a, w * a = a * w)
    (hinvX : d1iX * d1X = 1) (hinvY : d1iY * d1Y = 1) (hinvY' : d1Y * d1iY = 1)
    (hd1d2XY : d2X * d1Y = d1Y * d2X) (hd1d2XX : d2X * d1iX = d1iX * d2X)
    (hT01comm : (-(d1X * eX)) * (-(d1Y * eY)) = (-(d1Y * eY)) * (-(d1X * eX)))
    (hFYX : z * (fX * d1Y - d1Y * fX) = w * ((fX - fY) * d1Y))
    (hEF : z * (fX * eY - eY * fX) = w * (d1iX * d2X - d1iY * d2Y))
    (hrtt : z * ((d2X - fX * (-(d1X * eX))) * (-(d1Y * eY)) -
        (-(d1Y * eY)) * (d2X - fX * (-(d1X * eX)))) =
      w * ((d2X - fX * (-(d1X * eX))) * (-(d1Y * eY)) -
        (d2Y - fY * (-(d1Y * eY))) * (-(d1X * eX)))) :
    z * (d2X * eY - eY * d2X) = -(w * (d2X * (eX - eY))) := by
  let tX := -(d1X * eX); let tY := -(d1Y * eY)
  have hTc : tX * tY = tY * tX := hT01comm
  have hftY : z * (fX * tY - tY * fX) =
      w * ((fX - fY) * tY) - w * (d1Y * (d1iX * d2X - d1iY * d2Y)) := by
    rw [show z * (fX * tY - tY * fX) =
      -(z * (fX * d1Y - d1Y * fX) * eY) - (z * d1Y) * (fX * eY - eY * fX) by
        simp only [tY]; noncomm_ring,
      hFYX, hz d1Y, show d1Y * z * (fX * eY - eY * fX) = d1Y * (z * (fX * eY - eY * fX)) by
        noncomm_ring, hEF, ← mul_assoc d1Y w, ← hw d1Y]; simp only [tY]; noncomm_ring
  have hmid : d1Y * (d1iX * d2X - d1iY * d2Y) * tX = -(d1Y * d2X * eX) - d2Y * tX := by
    rw [mul_sub, sub_mul, ← hd1d2XX, ← mul_assoc d1Y d1iY, hinvY', one_mul,
      show d1Y * (d2X * d1iX) * tX = -(d1Y * d2X * (d1iX * d1X) * eX) by
        simp only [tX]; noncomm_ring, hinvX, mul_one]
  change z * ((d2X - fX * tX) * tY - tY * (d2X - fX * tX)) =
      w * ((d2X - fX * tX) * tY - (d2Y - fY * tY) * tX) at hrtt
  rw [show z * ((d2X - fX * tX) * tY - tY * (d2X - fX * tX)) =
      -(z * ((d2X * d1Y) * eY - d1Y * eY * d2X)) - z * (fX * (tX * tY) - tY * fX * tX) by
        simp only [tY]; noncomm_ring,
    hd1d2XY, hTc, show z * (d1Y * d2X * eY - d1Y * eY * d2X) = (z * d1Y) * (d2X * eY - eY * d2X) by
      noncomm_ring, hz d1Y, mul_assoc d1Y,
    show z * (fX * (tY * tX) - tY * fX * tX) = z * (fX * tY - tY * fX) * tX by noncomm_ring,
    hftY, show -(d1Y * (z * (d2X * eY - eY * d2X))) -
      (w * ((fX - fY) * tY) - w * (d1Y * (d1iX * d2X - d1iY * d2Y))) * tX =
      -(d1Y * (z * (d2X * eY - eY * d2X))) - w * ((fX - fY) * tY * tX) +
        w * (d1Y * (d1iX * d2X - d1iY * d2Y) * tX) by noncomm_ring, hmid,
    show w * ((d2X - fX * tX) * tY - (d2Y - fY * tY) * tX) =
      w * (-((d2X * d1Y) * eY) - fX * (tX * tY) - d2Y * tX + fY * tY * tX) by
        simp only [tY]; noncomm_ring, hd1d2XY, hTc] at hrtt
  have h3 : -(d1Y * (z * (d2X * eY - eY * d2X))) = d1Y * (w * (d2X * (eX - eY))) := by
    have hdiff := sub_eq_zero.mpr hrtt
    rw [show -(d1Y * (z * (d2X * eY - eY * d2X))) - w * ((fX - fY) * tY * tX) +
        w * (-(d1Y * d2X * eX) - d2Y * tX) -
      w * (-(d1Y * d2X * eY) - fX * (tY * tX) - d2Y * tX + fY * tY * tX) =
      -(d1Y * (z * (d2X * eY - eY * d2X))) - (w * d1Y) * (d2X * (eX - eY)) by noncomm_ring,
      hw d1Y, mul_assoc] at hdiff
    exact sub_eq_zero.mp hdiff
  simpa only [← mul_assoc, hinvY, one_mul, mul_neg] using
    congrArg (d1iY * ·) (neg_eq_iff_eq_neg.mp h3)

private lemma gauss_comm_h_of_sl2_rels {R : Type*} [Ring R] [Algebra ℂ R] (e f h : ℕ → R)
    (h0e : ∀ s, h 0 * e s - e s * h 0 = (2 : ℂ) • e s)
    (h0f : ∀ s, h 0 * f s - f s * h 0 = -(2 : ℂ) • f s)
    (he : ∀ r s, (h (r + 1) * e s - e s * h (r + 1)) - (h r * e (s + 1) - e (s + 1) * h r) =
      h r * e s + e s * h r)
    (hf : ∀ r s, (h (r + 1) * f s - f s * h (r + 1)) - (h r * f (s + 1) - f (s + 1) * h r) =
      -(h r * f s + f s * h r))
    (hef : ∀ r s, e r * f s - f s * e r = h (r + s)) : ∀ r s, h r * h s = h s * h r := by
  let comm (x y : R) : R := x * y - y * x
  let D (r a b : ℕ) : R :=
    comm (comm (h r) (e (a + 1))) (f b) + comm (e a) (comm (h r) (f (b + 1))) +
      (comm (h r) (f b) * e a + e a * comm (h r) (f b)) +
      (comm (h r) (e a) * f b + f b * comm (h r) (e a))
  have hhe : ∀ r s, comm (h (r + 1)) (e s) = comm (h r) (e (s + 1)) + (h r * e s + e s * h r) :=
    fun r s ↦ sub_eq_iff_eq_add'.mp (he r s)
  have hhf : ∀ r s, comm (h (r + 1)) (f s) = comm (h r) (f (s + 1)) - (h r * f s + f s * h r) :=
    fun r s ↦ (sub_eq_iff_eq_add'.mp (hf r s)).trans (sub_eq_add_neg ..).symm
  have hD_eq : ∀ r a b, comm (h (r + 1)) (h (a + b)) = D r a b := fun r a b ↦ by
    rw [← hef a b, show comm (h (r + 1)) (e a * f b - f b * e a) =
      comm (comm (h (r + 1)) (e a)) (f b) + comm (e a) (comm (h (r + 1)) (f b)) by
        simp only [comm]; noncomm_ring, hhe r a, hhf r b]
    simp only [D, comm]; noncomm_ring
  have hD_step : ∀ r a b, D (r + 1) a b = D r (a + 1) b + D r a (b + 1) -
      comm (h r) (h (a + b + 2)) + comm (h r) (h (a + b)) := fun r a b ↦ by
    have hef1 : e (a + 1) * f b - f b * e (a + 1) = e a * f (b + 1) - f (b + 1) * e a := by
      rw [hef, hef, show a + 1 + b = a + (b + 1) by omega]
    simp only [D]
    rw [hhe r (a + 1), hhf r (b + 1), hhf r b, hhe r a,
      show h (a + b + 2) = e (a + 1) * f (b + 1) - f (b + 1) * e (a + 1) by
        rw [hef, show a + 1 + (b + 1) = a + b + 2 by omega], ← hef a b]
    refine sub_eq_zero.mp (Eq.trans (b := h r * ((e (a + 1) * f b - f b * e (a + 1)) -
        (e a * f (b + 1) - f (b + 1) * e a)) + ((e (a + 1) * f b - f b * e (a + 1)) -
        (e a * f (b + 1) - f (b + 1) * e a)) * h r) (by simp only [comm]; noncomm_ring) ?_)
    rw [hef1, sub_self, mul_zero, zero_mul, add_zero]
  have hall : ∀ r s, comm (h r) (h s) = 0 := fun r ↦ by
    induction r using Nat.strong_induction_on with
    | _ r ih =>
      intro s
      match r with
      | 0 =>
        rw [← Nat.add_zero s, ← hef s 0, show comm (h 0) (e s * f 0 - f 0 * e s) =
          comm (h 0 * e s - e s * h 0) (f 0) + comm (e s) (h 0 * f 0 - f 0 * h 0) by
            simp only [comm]; noncomm_ring, h0e s, h0f 0]
        simp only [comm, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg]; abel
      | 1 =>
        rw [← Nat.add_zero s, hD_eq 0 s 0]; simp only [D]
        change comm (h 0 * e (s + 1) - e (s + 1) * h 0) (f 0) +
          comm (e s) (h 0 * f 1 - f 1 * h 0) +
          ((h 0 * f 0 - f 0 * h 0) * e s + e s * (h 0 * f 0 - f 0 * h 0)) +
          ((h 0 * e s - e s * h 0) * f 0 + f 0 * (h 0 * e s - e s * h 0)) = 0
        rw [h0e (s + 1), h0f 1, h0f 0, h0e s, ← (show (2 : ℂ) • (e (s + 1) * f 0 - f 0 * e (s + 1))
          - (2 : ℂ) • (e s * f 1 - f 1 * e s) = 0 by
            rw [hef (s + 1) 0, hef s 1, show s + 1 + 0 = s + 1 by omega, sub_self])]
        simp only [comm, smul_mul_assoc, mul_smul_comm, neg_smul, neg_mul, mul_neg, smul_sub]; abel
      | k + 2 =>
        have hstep := hD_step k s 0
        rw [← hD_eq (k + 1) s 0, ← hD_eq k (s + 1) 0, ← hD_eq k s 1] at hstep
        simp only [Nat.add_zero] at hstep
        rw [hstep, ih (k + 1) (by omega) (s + 1), ih k (by omega) (s + 2),
          ih k (by omega) s]; simp
  exact fun r s ↦ sub_eq_zero.mp (hall r s)

private lemma d1_comm_e_biv :
    (varY - varX) * (inX d1Series * inY gaussESeries - inY gaussESeries * inX d1Series) =
      varX * varY * (inX d1Series * (inX gaussESeries - inY gaussESeries)) := by
  have hrtt := tSeriesGl2_rtt_bivariate 0 0 0 1
  change (varY - varX) * (inX d1Series * inY (tSeriesGl2 0 1) -
      inY (tSeriesGl2 0 1) * inX d1Series) =
    varX * varY * (inY d1Series * inX (tSeriesGl2 0 1) -
      inX d1Series * inY (tSeriesGl2 0 1)) at hrtt
  rw [t01_eq_neg_d1_e, map_neg, map_mul, map_neg, map_mul] at hrtt
  exact gauss_d1_comm_e_abs (cent_varY_sub_varX _) (cent_varX_mul_varY _)
    inX_d1_comm_inY_d1Inv.symm inY_d1Inv_mul hrtt

private lemma d1_comm_f_biv :
    (varY - varX) * (inX d1Series * inY gaussFSeries - inY gaussFSeries * inX d1Series) =
      -(varX * varY * ((inX gaussFSeries - inY gaussFSeries) * inX d1Series)) := by
  have hrtt := tSeriesGl2_rtt_bivariate 0 0 1 0
  change (varY - varX) * (inX d1Series * inY (tSeriesGl2 1 0) -
      inY (tSeriesGl2 1 0) * inX d1Series) =
    varX * varY * (inY (tSeriesGl2 1 0) * inX d1Series -
      inX (tSeriesGl2 1 0) * inY d1Series) at hrtt
  rw [t10_eq_neg_f_d1, map_neg, map_mul, map_neg, map_mul] at hrtt
  exact gauss_d1_comm_f_abs inX_d1_comm_inY_d1Inv inY_d1_mul_inv hrtt

private lemma d1_comm_e_swap :
    (varY - varX) * (inY d1Series * inX gaussESeries - inX gaussESeries * inY d1Series) =
      varX * varY * (inY d1Series * (inX gaussESeries - inY gaussESeries)) := by
  have h := congrArg swapXY d1_comm_e_biv
  simp only [map_mul, map_sub, swapXY_varX, swapXY_varY, swapXY_inX, swapXY_inY] at h
  rw [← varX_mul_varY] at h
  rw [show (varY - varX) * (inY d1Series * inX gaussESeries - inX gaussESeries * inY d1Series) =
    -((varX - varY) * (inY d1Series * inX gaussESeries - inX gaussESeries * inY d1Series)) by
      noncomm_ring, h]; noncomm_ring

private lemma d1_comm_f_swap :
    (varY - varX) * (inY d1Series * inX gaussFSeries - inX gaussFSeries * inY d1Series) =
      -(varX * varY * ((inX gaussFSeries - inY gaussFSeries) * inY d1Series)) := by
  have h := congrArg swapXY d1_comm_f_biv
  simp only [map_mul, map_sub, map_neg, swapXY_varX, swapXY_varY, swapXY_inX, swapXY_inY] at h
  rw [← varX_mul_varY] at h
  rw [show (varY - varX) * (inY d1Series * inX gaussFSeries - inX gaussFSeries * inY d1Series) =
    -((varX - varY) * (inY d1Series * inX gaussFSeries - inX gaussFSeries * inY d1Series)) by
      noncomm_ring, h]; noncomm_ring

private lemma gaussE_biv_rel :
    (varY - varX) * (inX gaussESeries * inY gaussESeries - inY gaussESeries * inX gaussESeries) +
      varX * varY * ((inX gaussESeries - inY gaussESeries) *
        (inX gaussESeries - inY gaussESeries)) = 0 := by
  have hT := tSeriesGl2_same_comm 0 1
  rw [t01_eq_neg_d1_e, map_neg, map_mul, map_neg, map_mul] at hT
  exact gauss_e_rel_abs cent_varY_sub_varX cent_varX_mul_varY d1Series_comm_inXY
    inX_d1Inv_mul inY_d1Inv_mul hT d1_comm_e_biv d1_comm_e_swap

private lemma d1_comm_d2_biv :
    inX d1Series * inY gaussD2Series = inY gaussD2Series * inX d1Series := by
  have hrtt := tSeriesGl2_rtt_bivariate 0 0 1 1
  change (varY - varX) * (inX d1Series * inY (tSeriesGl2 1 1) -
      inY (tSeriesGl2 1 1) * inX d1Series) =
    varX * varY * (inY (tSeriesGl2 1 0) * inX (tSeriesGl2 0 1) -
      inX (tSeriesGl2 1 0) * inY (tSeriesGl2 0 1)) at hrtt
  rw [t11_eq_d2_add_f_d1_e, t10_eq_neg_f_d1, t01_eq_neg_d1_e, map_add, map_neg, map_mul,
    map_mul, map_neg, map_mul, map_neg, map_mul, map_neg, map_mul] at hrtt
  exact sub_eq_zero.mp (varY_sub_varX_mul_eq_zero
    (gauss_d1_comm_d2_abs cent_varY_sub_varX cent_varX_mul_varY d1Series_comm_inXY
      d1_comm_e_biv d1_comm_f_biv hrtt))

private lemma d1Series_mul_d2Series : d1Series * gaussD2Series = gaussD2Series * d1Series := by
  have hcoeff : ∀ m n, d1Series.coeff m * gaussD2Series.coeff n =
      gaussD2Series.coeff n * d1Series.coeff m := fun m n ↦ by
    simpa only [bicoeff_inX_mul_inY, bicoeff_inY_mul_inX] using
      congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦ (F.coeff n).coeff m) d1_comm_d2_biv
  ext m; simp only [PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ d1Series.coeff a * gaussD2Series.coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ gaussD2Series.coeff a * d1Series.coeff b),
    ← Finset.sum_range_reflect (fun a ↦ gaussD2Series.coeff a * d1Series.coeff (m - a)) (m + 1)]
  exact Finset.sum_congr rfl fun t ht ↦ by
    have := Finset.mem_range.mp ht
    rw [show m + 1 - 1 - t = m - t by omega, show m - (m - t) = t by omega, hcoeff]

private lemma d2Series_mul_d1InvSeries :
    gaussD2Series * d1InvSeries = d1InvSeries * gaussD2Series := by
  rw [← one_mul (gaussD2Series * d1InvSeries), ← d1InvSeries_mul_d1Series,
    mul_assoc d1InvSeries, ← mul_assoc d1Series, d1Series_mul_d2Series,
    mul_assoc gaussD2Series, d1Series_mul_d1InvSeries, mul_one]

private lemma gaussE_comm_gaussF_biv :
    (varY - varX) * (inX gaussESeries * inY gaussFSeries - inY gaussFSeries * inX gaussESeries) =
      varX * varY * (inY gaussHSeries - inX gaussHSeries) := by
  have hrtt := tSeriesGl2_rtt_bivariate 0 1 1 0
  change (varY - varX) * (inX (tSeriesGl2 0 1) * inY (tSeriesGl2 1 0) -
      inY (tSeriesGl2 1 0) * inX (tSeriesGl2 0 1)) =
    varX * varY * (inY (tSeriesGl2 1 1) * inX d1Series -
      inX (tSeriesGl2 1 1) * inY d1Series) at hrtt
  rw [t01_eq_neg_d1_e, t10_eq_neg_f_d1, t11_eq_d2_add_f_d1_e, map_neg, map_mul, map_neg,
    map_mul, map_add, map_mul, map_mul, map_add, map_mul, map_mul] at hrtt
  have h := gauss_e_comm_f_abs cent_varY_sub_varX cent_varX_mul_varY d1Series_comm_inXY
    inX_d1Inv_mul inY_d1_mul_inv d1_comm_d2_biv
    (by rw [← map_mul, ← map_mul, d2Series_mul_d1InvSeries])
    d1_comm_e_biv d1_comm_e_swap d1_comm_f_biv hrtt
  simpa only [gaussHSeries, map_mul] using sub_eq_zero.mp (varY_sub_varX_mul_eq_zero h)

private lemma d2_comm_e_biv :
    (varY - varX) * (inX gaussD2Series * inY gaussESeries -
        inY gaussESeries * inX gaussD2Series) =
      -(varX * varY * (inX gaussD2Series * (inX gaussESeries - inY gaussESeries))) := by
  have hrtt := congrArg swapXY (tSeriesGl2_rtt_bivariate 0 1 1 1)
  simp only [map_mul, map_sub, swapXY_varX, swapXY_varY, swapXY_inX, swapXY_inY] at hrtt
  rw [← varX_mul_varY] at hrtt
  have hrtt' :
      (varY - varX) * (inX (tSeriesGl2 1 1) * inY (tSeriesGl2 0 1) -
        inY (tSeriesGl2 0 1) * inX (tSeriesGl2 1 1)) =
      varX * varY * (inX (tSeriesGl2 1 1) * inY (tSeriesGl2 0 1) -
        inY (tSeriesGl2 1 1) * inX (tSeriesGl2 0 1)) := by rw [← hrtt]; noncomm_ring
  have ht11 : tSeriesGl2 1 1 = gaussD2Series - gaussFSeries * tSeriesGl2 0 1 := by
    rw [t11_eq_d2_add_f_d1_e, t01_eq_neg_d1_e, mul_neg, sub_neg_eq_add, mul_assoc]
  rw [ht11, t01_eq_neg_d1_e,
    map_sub, map_mul, map_neg, map_mul, map_sub, map_mul, map_neg, map_mul] at hrtt'
  have hT01 := tSeriesGl2_same_comm 0 1
  rw [t01_eq_neg_d1_e, map_neg, map_mul, map_neg, map_mul] at hT01
  have hFYX : (varY - varX) * (inX gaussFSeries * inY d1Series - inY d1Series * inX gaussFSeries) =
      varX * varY * ((inX gaussFSeries - inY gaussFSeries) * inY d1Series) := by
    rw [show (varY - varX) * (inX gaussFSeries * inY d1Series - inY d1Series * inX gaussFSeries) =
      -((varY - varX) * (inY d1Series * inX gaussFSeries - inX gaussFSeries * inY d1Series)) by
        noncomm_ring, d1_comm_f_swap, neg_neg]
  have hEF : (varY - varX) * (inX gaussFSeries * inY gaussESeries -
      inY gaussESeries * inX gaussFSeries) =
      varX * varY * (inX d1InvSeries * inX gaussD2Series -
        inY d1InvSeries * inY gaussD2Series) := by
    have hs := congrArg swapXY gaussE_comm_gaussF_biv
    simp only [map_mul, map_sub, swapXY_varX, swapXY_varY, swapXY_inX, swapXY_inY] at hs
    rw [← varX_mul_varY] at hs
    simpa only [gaussHSeries, map_mul] using (show (varY - varX) * (inX gaussFSeries *
      inY gaussESeries - inY gaussESeries * inX gaussFSeries) =
      varX * varY * (inX gaussHSeries - inY gaussHSeries) by rw [← hs]; noncomm_ring)
  have hd2d1 : inX gaussD2Series * inY d1Series = inY d1Series * inX gaussD2Series := by
    have hs := congrArg swapXY d1_comm_d2_biv
    simp only [map_mul, swapXY_inX, swapXY_inY] at hs; exact hs.symm
  exact gauss_d2_comm_e_abs cent_varY_sub_varX cent_varX_mul_varY
    inX_d1Inv_mul inY_d1Inv_mul inY_d1_mul_inv hd2d1
    (by rw [← map_mul, ← map_mul, d2Series_mul_d1InvSeries]) hT01 hFYX hEF hrtt'

private lemma d1Inv_comm_e_biv :
    (varY - varX) * (inX d1InvSeries * inY gaussESeries - inY gaussESeries * inX d1InvSeries) =
      -(varX * varY * ((inX gaussESeries - inY gaussESeries) * inX d1InvSeries)) := by
  have h1 := congrArg (fun u ↦ inX d1InvSeries * u * inX d1InvSeries) d1_comm_e_biv
  rw [← mul_assoc, ← cent_varY_sub_varX (inX d1InvSeries), ← mul_assoc (inX d1InvSeries),
    ← cent_varX_mul_varY (inX d1InvSeries),
    show (varY - varX) * inX d1InvSeries * (inX d1Series * inY gaussESeries -
      inY gaussESeries * inX d1Series) * inX d1InvSeries =
      (varY - varX) * ((inX d1InvSeries * inX d1Series) * inY gaussESeries * inX d1InvSeries -
        inX d1InvSeries * inY gaussESeries * (inX d1Series * inX d1InvSeries)) by noncomm_ring,
    show varX * varY * inX d1InvSeries * (inX d1Series * (inX gaussESeries - inY gaussESeries)) *
      inX d1InvSeries = varX * varY * ((inX d1InvSeries * inX d1Series) *
        (inX gaussESeries - inY gaussESeries) * inX d1InvSeries) by noncomm_ring,
    inX_d1Inv_mul, inX_d1_mul_inv, one_mul, mul_one, one_mul] at h1
  exact neg_eq_iff_eq_neg.mp (by rw [← h1]; noncomm_ring)

private lemma gaussH_comm_gaussE_biv :
    (varY - varX) * (inX gaussHSeries * inY gaussESeries - inY gaussESeries * inX gaussHSeries) =
      varX * varY * (inX gaussHSeries * inY gaussESeries + inY gaussESeries * inX gaussHSeries -
        inX gaussHSeries * inX gaussESeries - inX gaussESeries * inX gaussHSeries) := by
  rw [show inX gaussHSeries = inX d1InvSeries * inX gaussD2Series by rw [gaussHSeries, map_mul],
    show (varY - varX) * (inX d1InvSeries * inX gaussD2Series * inY gaussESeries -
      inY gaussESeries * (inX d1InvSeries * inX gaussD2Series)) =
      (varY - varX) * (inX d1InvSeries * inY gaussESeries - inY gaussESeries * inX d1InvSeries) *
        inX gaussD2Series + inX d1InvSeries * ((varY - varX) *
          (inX gaussD2Series * inY gaussESeries - inY gaussESeries * inX gaussD2Series)) by
      rw [← mul_assoc (inX d1InvSeries), ← cent_varY_sub_varX (inX d1InvSeries)]; noncomm_ring,
    d1Inv_comm_e_biv, d2_comm_e_biv, mul_neg, ← mul_assoc (inX d1InvSeries),
    ← cent_varX_mul_varY (inX d1InvSeries)]; noncomm_ring

private lemma gaussE_comm_gaussF (r s : ℕ) :
    gaussE r * gaussF s - gaussF s * gaussE r = gaussH (r + s) := by
  induction r generalizing s with
  | zero =>
    have hc := congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦
      (F.coeff (s + 2)).coeff 1) gaussE_comm_gaussF_biv
    rw [bicoeff_varY_sub_varX_mul _ 0 (s + 1), bicoeff_varX_mul_varY_mul _ 0 (s + 1)] at hc
    simp only [map_sub, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, bicoeff_inX, bicoeff_inY,
      gaussESeries_coeff_zero, zero_mul, mul_zero, sub_self, sub_zero, ↓reduceIte,
      Nat.add_eq_zero_iff, one_ne_zero, and_false] at hc
    rw [Nat.zero_add]; exact hc
  | succ r ih =>
    have hc := congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦
      (F.coeff (s + 2)).coeff (r + 2)) gaussE_comm_gaussF_biv
    rw [bicoeff_varY_sub_varX_mul, bicoeff_varX_mul_varY_mul] at hc
    simp only [map_sub, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, bicoeff_inX, bicoeff_inY,
      Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_self] at hc
    have hstep : gaussE (r + 1) * gaussF s - gaussF s * gaussE (r + 1) =
        gaussE r * gaussF (s + 1) - gaussF (s + 1) * gaussE r := sub_eq_zero.mp hc
    rw [hstep, ih (s + 1), show r + (s + 1) = r + 1 + s by omega]

private lemma gaussE_succ_comm_gaussE (r s : ℕ) :
    (gaussE (r + 1) * gaussE s - gaussE s * gaussE (r + 1)) -
      (gaussE r * gaussE (s + 1) - gaussE (s + 1) * gaussE r) =
      gaussE r * gaussE s + gaussE s * gaussE r := by
  have hc := congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦
    (F.coeff (s + 2)).coeff (r + 2)) gaussE_biv_rel
  rw [show (inX gaussESeries - inY gaussESeries) * (inX gaussESeries - inY gaussESeries) =
      inX (gaussESeries * gaussESeries) + inY (gaussESeries * gaussESeries) -
        inX gaussESeries * inY gaussESeries - inY gaussESeries * inX gaussESeries by
      rw [map_mul, map_mul]; noncomm_ring,
    map_add, map_add, map_zero, map_zero, bicoeff_varY_sub_varX_mul,
    bicoeff_varX_mul_varY_mul] at hc
  simp only [map_sub, map_add, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, bicoeff_inX, bicoeff_inY,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, add_zero, zero_sub] at hc
  change ((gaussE (r + 1) * gaussE s - gaussE s * gaussE (r + 1)) -
    (gaussE r * gaussE (s + 1) - gaussE (s + 1) * gaussE r)) +
    (-(gaussE r * gaussE s) - gaussE s * gaussE r) = 0 at hc
  exact sub_eq_zero.mp (by rw [← hc]; abel)

private lemma gaussH_zero_comm_gaussE (s : ℕ) :
    gaussH 0 * gaussE s - gaussE s * gaussH 0 = (2 : ℂ) • gaussE s := by
  have hc := congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦
    (F.coeff (s + 2)).coeff 1) gaussH_comm_gaussE_biv
  rw [← map_mul inX gaussHSeries gaussESeries, ← map_mul inX gaussESeries gaussHSeries,
    bicoeff_varY_sub_varX_mul _ 0 (s + 1), bicoeff_varX_mul_varY_mul _ 0 (s + 1)] at hc
  simp only [map_sub, map_add, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, bicoeff_inX,
    gaussHSeries_coeff_zero, one_mul, mul_one, sub_self, sub_zero,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte] at hc
  rw [two_smul]; exact hc

private lemma gaussH_succ_comm_gaussE (r s : ℕ) :
    (gaussH (r + 1) * gaussE s - gaussE s * gaussH (r + 1)) -
      (gaussH r * gaussE (s + 1) - gaussE (s + 1) * gaussH r) =
      gaussH r * gaussE s + gaussE s * gaussH r := by
  have hc := congrArg (fun F : PowerSeries (PowerSeries YangianGl2) ↦
    (F.coeff (s + 2)).coeff (r + 2)) gaussH_comm_gaussE_biv
  rw [← map_mul inX gaussHSeries gaussESeries, ← map_mul inX gaussESeries gaussHSeries,
    bicoeff_varY_sub_varX_mul, bicoeff_varX_mul_varY_mul] at hc
  simp only [map_sub, map_add, bicoeff_inX_mul_inY, bicoeff_inY_mul_inX, bicoeff_inX,
    Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, sub_zero] at hc
  exact hc

/-- Transpose anti-automorphism `YangianGl2 →ₐ[ℂ] YangianGl2ᵐᵒᵖ` sending
`t^{(m)}_{ij} ↦ op (t^{(m)}_{ji})`. -/
def transposeGl2 : YangianGl2 →ₐ[ℂ] YangianGl2ᵐᵒᵖ :=
  liftGl2 (fun i j r ↦ MulOpposite.op (tGen j i r)) fun i j k l r s ↦ by
    have hc : ∀ a b m, coeffOfGen (fun p q t ↦ MulOpposite.op (tGen q p t)) a b m =
        MulOpposite.op (tCoeff b a m) := fun a b m ↦ by
      cases m with
      | zero => simp only [coeffOfGen_zero, tCoeff_zero, eq_comm]; split_ifs <;> simp
      | succ p => rfl
    simp only [hc, ← MulOpposite.op_mul, ← MulOpposite.op_sub]; congr 1
    have h := tCoeff_rtt j i l k r s
    rw [show (tCoeff l k s * tCoeff j i (r + 1) - tCoeff j i (r + 1) * tCoeff l k s) -
      (tCoeff l k (s + 1) * tCoeff j i r - tCoeff j i r * tCoeff l k (s + 1)) =
      -((tCoeff j i (r + 1) * tCoeff l k s - tCoeff l k s * tCoeff j i (r + 1)) -
        (tCoeff j i r * tCoeff l k (s + 1) - tCoeff l k (s + 1) * tCoeff j i r)) by abel, h]; abel

private lemma transposeGl2_tCoeff (i j : Fin 2) (m : ℕ) :
    transposeGl2 (tCoeff i j m) = MulOpposite.op (tCoeff j i m) := by
  cases m with
  | zero => simp only [tCoeff_zero, eq_comm]; split_ifs <;> simp
  | succ r => exact liftGl2_tGen ..

private noncomputable def opSeries (F : PowerSeries YangianGl2) : PowerSeries YangianGl2ᵐᵒᵖ :=
  PowerSeries.mk fun n ↦ MulOpposite.op (F.coeff n)

private lemma opSeries_mul (F G : PowerSeries YangianGl2) :
    opSeries (F * G) = opSeries G * opSeries F := by
  ext m; simp only [opSeries, PowerSeries.coeff_mk, PowerSeries.coeff_mul]
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun a b ↦ F.coeff a * G.coeff b),
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b ↦ MulOpposite.op (G.coeff a) * MulOpposite.op (F.coeff b))]
  change MulOpposite.opAddEquiv (∑ k ∈ Finset.range (m + 1), F.coeff k * G.coeff (m - k)) = _
  rw [map_sum, ← Finset.sum_range_reflect (fun a ↦ MulOpposite.op (G.coeff a) *
    MulOpposite.op (F.coeff (m - a))) (m + 1)]
  exact Finset.sum_congr rfl fun t ht ↦ by
    have := Finset.mem_range.mp ht
    rw [show m + 1 - 1 - t = m - t by omega, show m - (m - t) = t by omega]
    exact MulOpposite.op_mul ..

private lemma map_transposeGl2_gauss :
    (∀ r, transposeGl2 (gaussE r) = MulOpposite.op (gaussF r)) ∧
    (∀ r, transposeGl2 (gaussH r) = MulOpposite.op (gaussH r)) := by
  let Φ := PowerSeries.map transposeGl2.toRingHom
  have hT : ∀ i j, Φ (tSeriesGl2 i j) = opSeries (tSeriesGl2 j i) := fun i j ↦ by
    ext m; simp [Φ, opSeries, tSeriesGl2, transposeGl2_tCoeff]
  have hd1Inv : Φ d1InvSeries = opSeries d1InvSeries := by
    have h1 : Φ d1InvSeries * opSeries d1Series = 1 := by
      change Φ d1InvSeries * opSeries (tSeriesGl2 0 0) = 1
      rw [← hT 0 0, ← map_mul, show d1InvSeries * tSeriesGl2 0 0 = 1 from d1InvSeries_mul_d1Series,
        map_one]
    have h2 : opSeries d1Series * opSeries d1InvSeries = 1 := by
      rw [← opSeries_mul, d1InvSeries_mul_d1Series]
      ext m; simp only [opSeries, PowerSeries.coeff_mk, PowerSeries.coeff_one]; split_ifs <;> simp
    rw [← mul_one (Φ d1InvSeries), ← h2, ← mul_assoc, h1, one_mul]
  have hE : Φ gaussESeries = opSeries gaussFSeries := by
    rw [gaussESeries, gaussFSeries, map_neg, map_mul, hd1Inv, hT 0 1, ← opSeries_mul]
    ext m; simp [opSeries]
  have hD2 : Φ gaussD2Series = opSeries gaussD2Series := by
    rw [gaussD2Series, map_sub, map_mul, map_mul, hT 1 1, hT 1 0, hd1Inv, hT 0 1,
      mul_assoc (tSeriesGl2 1 0) d1InvSeries, ← opSeries_mul, ← opSeries_mul]
    ext m; simp [opSeries]
  have hH : Φ gaussHSeries = opSeries gaussHSeries := by
    rw [gaussHSeries, map_mul, hd1Inv, hD2, ← opSeries_mul, d2Series_mul_d1InvSeries]
  exact ⟨fun r ↦ by
      simpa [Φ, opSeries, gaussE, gaussF] using congrArg (PowerSeries.coeff (r + 1)) hE,
    fun r ↦ by simpa [Φ, opSeries, gaussH] using congrArg (PowerSeries.coeff (r + 1)) hH⟩

private lemma gaussF_succ_comm_gaussF (r s : ℕ) :
    (gaussF (r + 1) * gaussF s - gaussF s * gaussF (r + 1)) -
      (gaussF r * gaussF (s + 1) - gaussF (s + 1) * gaussF r) =
      -(gaussF r * gaussF s + gaussF s * gaussF r) := by
  have h := congrArg transposeGl2 (gaussE_succ_comm_gaussE r s)
  simp only [map_sub, map_add, map_mul, map_transposeGl2_gauss.1,
    ← MulOpposite.op_mul, ← MulOpposite.op_add, ← MulOpposite.op_sub] at h
  rw [show (gaussF (r + 1) * gaussF s - gaussF s * gaussF (r + 1)) -
    (gaussF r * gaussF (s + 1) - gaussF (s + 1) * gaussF r) =
    -((gaussF s * gaussF (r + 1) - gaussF (r + 1) * gaussF s) -
      (gaussF (s + 1) * gaussF r - gaussF r * gaussF (s + 1))) by abel,
    MulOpposite.op_injective h]; abel

private lemma gaussH_zero_comm_gaussF (s : ℕ) :
    gaussH 0 * gaussF s - gaussF s * gaussH 0 = -(2 : ℂ) • gaussF s := by
  have h := congrArg transposeGl2 (gaussH_zero_comm_gaussE s)
  simp only [map_sub, map_mul, map_smul, map_transposeGl2_gauss.1, map_transposeGl2_gauss.2,
    ← MulOpposite.op_mul, ← MulOpposite.op_sub, ← MulOpposite.op_smul] at h
  rw [neg_smul, ← MulOpposite.op_injective h]; abel

private lemma gaussH_succ_comm_gaussF (r s : ℕ) :
    (gaussH (r + 1) * gaussF s - gaussF s * gaussH (r + 1)) -
      (gaussH r * gaussF (s + 1) - gaussF (s + 1) * gaussH r) =
      -(gaussH r * gaussF s + gaussF s * gaussH r) := by
  have h := congrArg transposeGl2 (gaussH_succ_comm_gaussE r s)
  simp only [map_sub, map_add, map_mul, map_transposeGl2_gauss.1, map_transposeGl2_gauss.2,
    ← MulOpposite.op_mul, ← MulOpposite.op_add, ← MulOpposite.op_sub] at h
  rw [show (gaussH (r + 1) * gaussF s - gaussF s * gaussH (r + 1)) -
    (gaussH r * gaussF (s + 1) - gaussF (s + 1) * gaussH r) =
    -((gaussF s * gaussH (r + 1) - gaussH (r + 1) * gaussF s) -
      (gaussF (s + 1) * gaussH r - gaussH r * gaussF (s + 1))) by abel,
    MulOpposite.op_injective h]; abel

private lemma gaussH_comm (r s : ℕ) : gaussH r * gaussH s = gaussH s * gaussH r :=
  gauss_comm_h_of_sl2_rels gaussE gaussF gaussH
    gaussH_zero_comm_gaussE gaussH_zero_comm_gaussF
    gaussH_succ_comm_gaussE gaussH_succ_comm_gaussF gaussE_comm_gaussF r s

/-- The Drinfeld–Gauss embedding `YangianSl2 →ₐ[ℂ] YangianGl2` sending `sl2E r ↦ gaussE r`,
`sl2F r ↦ gaussF r`, and `sl2H r ↦ gaussH r`. -/
noncomputable def embedSl2ToGl2 : YangianSl2 →ₐ[ℂ] YangianGl2 :=
  liftSl2 gaussE gaussF gaussH gaussH_comm
    gaussH_zero_comm_gaussE gaussH_zero_comm_gaussF
    gaussH_succ_comm_gaussE gaussH_succ_comm_gaussF
    gaussE_comm_gaussF gaussE_succ_comm_gaussE gaussF_succ_comm_gaussF

@[simp] theorem embedSl2ToGl2_sl2E (r : ℕ) : embedSl2ToGl2 (sl2E r) = gaussE r := liftSl2_sl2E ..

@[simp] theorem embedSl2ToGl2_sl2F (r : ℕ) : embedSl2ToGl2 (sl2F r) = gaussF r := liftSl2_sl2F ..

@[simp] theorem embedSl2ToGl2_sl2H (r : ℕ) : embedSl2ToGl2 (sl2H r) = gaussH r := liftSl2_sl2H ..

end GaussEmbedding

end Yangian
