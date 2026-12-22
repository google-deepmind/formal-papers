/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Algebra.Tropical.RationalFunction.Basic
public import PaperLib.AlgebraicGeometry.Tropical.Curve.Basic

import PaperLib.AlgebraicGeometry.Tropical.Curve.ChipFiring
import Mathlib.Data.Finset.Sort

/-!
# Finite Generation of the Rational Function Semifield of a Tropical Curve

Evaluation algebra homomorphisms from multivariate tropical rational functions
`Tropical.RatFunc (Fin n)` into the semifield `Γ.RatFunc` of rational functions on a tropical
curve `Γ`, together with the finite generation theorem showing that `Γ.RatFunc` is finitely
generated as a semifield over `MaxTropical (WithBot ℝ)`. All results are proved unconditionally
under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main definitions

* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.evalHomOfFin`: evaluation
  `MaxTropical (WithBot ℝ)`-algebra homomorphism `Tropical.RatFunc (Fin n) →ₐ[...] Γ.RatFunc`
  induced by a finite family of nonzero rational functions.

## Main results

* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.evalHomOfFin_X`
* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.evalHomOfFin_C`
* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.evalHomOfFin_unique`
* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.evalFinite_evalHomOfFin`
* `PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc.exists_finite_generators`

## References

* G. Mikhalkin and I. Zharkov, *Tropical curves, their Jacobians and theta functions*, in
  *Curves and Abelian Varieties*, Contemp. Math. 465, Amer. Math. Soc., 2008,
  `doi:10.1090/conm/465/09104`.
* D. Maclagan and B. Sturmfels, *Introduction to Tropical Geometry*, Grad. Stud. Math. 161,
  Amer. Math. Soc., 2015, `doi:10.1090/gsm/161`.
* J. Song, *Internat. J. Algebra Comput.* 32 (2022), no. 8, 1575–1594.
* JuAe Song, *Congruences on tropical rational function semifields and tropical curves*,
  arXiv:2305.04204 (2023) (source licensed under CC BY 4.0).

## Tags

tropical curve, rational function semifield, finite generation, piecewise integral-affine
-/

public section

namespace PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc

open _root_.AlgebraicGeometry.Tropical
open _root_.AlgebraicGeometry.Tropical.TropicalCurve
open _root_.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc

variable {V BEdge Ray : Type*}

/-! ### 1. Evaluation Homomorphisms from Multivariate Tropical Rational Functions -/

private lemma trop_unbotD_evalFinite_of_ne_zero {Γ : TropicalCurve V BEdge Ray} {f : Γ.RatFunc}
    (hf : f ≠ 0) (x : Γ.graph.Point) :
    MaxTropical.trop (((MaxTropical.untrop (evalFinite x f)).unbotD 0 : ℝ) : WithBot ℝ) =
      evalFinite x f := by
  cases f with
  | bot => exact absurd rfl hf
  | finite val _ => simp [evalFinite_finite]

private lemma evalFinite_aeval {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    (f : Fin n → Γ.RatFunc) (x : Γ.graph.Point)
    (p : MvPolynomial (Fin n) (MaxTropical (WithBot ℝ))) :
    evalFinite x (MvPolynomial.aeval f p) =
      MvPolynomial.eval (fun i ↦ evalFinite x (f i)) p := by
  have h : (evalFinite x).comp (MvPolynomial.aeval f) =
      MvPolynomial.aeval (fun i ↦ evalFinite x (f i)) :=
    MvPolynomial.algHom_ext fun i ↦ by simp
  simpa [MvPolynomial.coe_aeval_eq_eval] using congrArg (fun φ ↦ φ p) h

/-- Evaluation `MaxTropical (WithBot ℝ)`-algebra homomorphism from `Tropical.RatFunc (Fin n)`
into `Γ.RatFunc` induced by a finite family of nonzero rational functions `f : Fin n → Γ.RatFunc`.
-/
noncomputable def evalHomOfFin (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) :
    _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc :=
  _root_.Tropical.RatFunc.liftFromEval (MvPolynomial.aeval f)
    (fun p q hpq ↦ by
      change MvPolynomial.aeval f p = MvPolynomial.aeval f q
      refine ext_finite fun x ↦ ?_
      rw [evalFinite_aeval, evalFinite_aeval]
      exact (_root_.Tropical.polyEvalCon_apply _ _ _ _).mp hpq
        (fun i ↦ evalFinite x (f i)) (Set.mem_univ _))
    (fun p hp ↦ by
      have hne : _root_.Tropical.polyFuncMk (Fin n) p ≠ 0 := fun h0 ↦ hp <| by
        rw [_root_.Tropical.polyEvalCon_univ]
        intro y
        have hy := (_root_.Tropical.polyFuncMk_eq_iff.mp (h0.trans (map_zero _).symm)) y
        simpa using hy
      obtain ⟨x⟩ : Nonempty Γ.graph.Point := inferInstance
      let v : Fin n → ℝ := fun i ↦ (MaxTropical.untrop (evalFinite x (f i))).unbotD 0
      have hv : (fun i ↦ MaxTropical.trop (v i : WithBot ℝ)) = fun i ↦ evalFinite x (f i) :=
        funext fun i ↦ trop_unbotD_evalFinite_of_ne_zero (hf i) x
      have hval : evalFinite x (MvPolynomial.aeval f p) ≠ 0 := by
        rw [evalFinite_aeval, ← hv, ← _root_.Tropical.PolyFunc.evalReal_mk]
        exact _root_.Tropical.PolyFunc.evalReal_ne_zero_of_ne_zero hne v
      intro h0
      rw [h0, map_zero] at hval
      exact hval rfl)

/-- Evaluating `evalHomOfFin Γ f hf` at the `i`-th coordinate returns `f i`. -/
@[simp]
theorem evalHomOfFin_X (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (i : Fin n) :
    evalHomOfFin Γ f hf (_root_.Tropical.RatFunc.X i) = f i := by
  simp [evalHomOfFin]

/-- Evaluating `evalHomOfFin Γ f hf` on a constant scalar returns the constant rational function. -/
@[simp]
theorem evalHomOfFin_C (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (c : MaxTropical (WithBot ℝ)) :
    evalHomOfFin Γ f hf (_root_.Tropical.RatFunc.C (Fin n) c) =
      algebraMap (MaxTropical (WithBot ℝ)) Γ.RatFunc c := by
  have hC : _root_.Tropical.RatFunc.C (Fin n) c =
      algebraMap (MaxTropical (WithBot ℝ)) (_root_.Tropical.RatFunc (Fin n)) c :=
    _root_.Tropical.RatFunc.ext_real fun x ↦ by simp [AlgHom.commutes]
  rw [hC, AlgHom.commutes]

/-- Uniqueness of `evalHomOfFin`: any algebra homomorphism sending each coordinate `X i` to `f i`
equals `evalHomOfFin Γ f hf`. -/
theorem evalHomOfFin_unique (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0)
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    (hψ : ∀ i, ψ (_root_.Tropical.RatFunc.X i) = f i) :
    ψ = evalHomOfFin Γ f hf :=
  _root_.Tropical.RatFunc.algHom_ext fun i ↦ by rw [hψ i, evalHomOfFin_X]

/-- Pointwise evaluation at `x : Γ.graph.Point` intertwines `evalHomOfFin` with real evaluation
of tropical rational functions. -/
theorem evalFinite_evalHomOfFin (Γ : TropicalCurve V BEdge Ray) {n : ℕ}
    (f : Fin n → Γ.RatFunc) (hf : ∀ i, f i ≠ 0) (x : Γ.graph.Point)
    (g : _root_.Tropical.RatFunc (Fin n)) :
    evalFinite x (evalHomOfFin Γ f hf g) =
      _root_.Tropical.RatFunc.evalReal
        (fun i ↦ (MaxTropical.untrop (evalFinite x (f i))).unbotD 0) g := by
  have h : (evalFinite x).comp (evalHomOfFin Γ f hf) =
      _root_.Tropical.RatFunc.evalReal
        (fun i ↦ (MaxTropical.untrop (evalFinite x (f i))).unbotD 0) :=
    _root_.Tropical.RatFunc.algHom_ext fun i ↦ by
      simp only [AlgHom.comp_apply, evalHomOfFin_X, _root_.Tropical.RatFunc.evalReal_X]
      exact (trop_unbotD_evalFinite_of_ne_zero (hf i) x).symm
  exact congrArg (fun φ ↦ φ g) h

/-! ### 2. Closure Properties of the Generated Subsemifield -/

private def InGen {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    (ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc)
    (val : Γ.graph.Point → ℝ) : Prop :=
  ∃ hPIA : Γ.graph.IsPiecewiseIntegralAffine val, RatFunc.finite val hPIA ∈ Set.range ψ

private lemma inGen_congr {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u v : Γ.graph.Point → ℝ} (hu : InGen ψ u) (huv : ∀ x, u x = v x) : InGen ψ v := by
  have h : u = v := funext huv; subst h; exact hu

private lemma inGen_const {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    (ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc) (c : ℝ) :
    InGen ψ (fun _ ↦ c) := by
  refine ⟨isPiecewiseIntegralAffine_const Γ.graph c,
    algebraMap (MaxTropical (WithBot ℝ)) (_root_.Tropical.RatFunc (Fin n))
      (MaxTropical.trop (c : WithBot ℝ)), ?_⟩
  rw [AlgHom.commutes]
  exact ext_finite fun x ↦ by simp [AlgHom.commutes]

private lemma inGen_add {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u v : Γ.graph.Point → ℝ} (hu : InGen ψ u) (hv : InGen ψ v) :
    InGen ψ (fun x ↦ u x + v x) := by
  obtain ⟨huPIA, p, hp⟩ := hu; obtain ⟨hvPIA, q, hq⟩ := hv
  exact ⟨huPIA.add hvPIA, p * q, by rw [map_mul, hp, hq, finite_mul_finite]⟩

private lemma inGen_neg {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u : Γ.graph.Point → ℝ} (hu : InGen ψ u) :
    InGen ψ (fun x ↦ -u x) := by
  obtain ⟨huPIA, p, hp⟩ := hu
  exact ⟨huPIA.neg, p⁻¹, by rw [map_inv₀, hp, inv_finite]⟩

private lemma inGen_sub {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u v : Γ.graph.Point → ℝ} (hu : InGen ψ u) (hv : InGen ψ v) :
    InGen ψ (fun x ↦ u x - v x) :=
  inGen_congr (inGen_add hu (inGen_neg hv)) fun x ↦ (sub_eq_add_neg (u x) (v x)).symm

private lemma inGen_max {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u v : Γ.graph.Point → ℝ} (hu : InGen ψ u) (hv : InGen ψ v) :
    InGen ψ (fun x ↦ max (u x) (v x)) := by
  obtain ⟨huPIA, p, hp⟩ := hu; obtain ⟨hvPIA, q, hq⟩ := hv
  exact ⟨isPiecewiseIntegralAffine_max huPIA hvPIA, p + q, by
    rw [map_add, hp, hq, finite_add_finite]⟩

private lemma inGen_min {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u v : Γ.graph.Point → ℝ} (hu : InGen ψ u) (hv : InGen ψ v) :
    InGen ψ (fun x ↦ min (u x) (v x)) :=
  inGen_congr (inGen_neg (inGen_max (inGen_neg hu) (inGen_neg hv))) fun x ↦ by
    rcases le_total (u x) (v x) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]

private lemma inGen_nsmul {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u : Γ.graph.Point → ℝ} (k : ℕ) (hu : InGen ψ u) :
    InGen ψ (fun x ↦ (k : ℝ) * u x) := by
  induction k with
  | zero => exact inGen_congr (inGen_const ψ 0) fun _ ↦ by simp
  | succ k ih => exact inGen_congr (inGen_add ih hu) fun x ↦ by push_cast; ring

private lemma inGen_zsmul {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {u : Γ.graph.Point → ℝ} (k : ℤ) (hu : InGen ψ u) :
    InGen ψ (fun x ↦ (k : ℝ) * u x) := by
  cases k with
  | ofNat m => simpa using inGen_nsmul m hu
  | negSucc m =>
    exact inGen_congr (inGen_neg (inGen_nsmul (m + 1) hu)) fun x ↦ by
      simp [Int.cast_negSucc]; ring

private lemma inGen_finset_sum {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {ι : Type*} (s : Finset ι) (F : ι → Γ.graph.Point → ℝ) (hF : ∀ i ∈ s, InGen ψ (F i)) :
    InGen ψ (fun x ↦ ∑ i ∈ s, F i x) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact inGen_congr (inGen_const ψ 0) fun _ ↦ by simp
  | insert a s ha ih =>
    have h1 := hF a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    exact inGen_congr (inGen_add h1 h2) fun x ↦ (Finset.sum_insert (f := fun i ↦ F i x) ha).symm

private lemma inGen_hinge {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {A : Γ.graph.Point → ℝ} (hA : InGen ψ A)
    (s₀ : ℤ) {k : ℕ} (t : Fin k → ℝ) (Δ : Fin k → ℤ) :
    InGen ψ (fun x ↦ (s₀ : ℝ) * A x + ∑ j : Fin k, (Δ j : ℝ) * max (A x - t j) 0) :=
  inGen_add (inGen_zsmul s₀ hA)
    (inGen_finset_sum Finset.univ _ fun j _ ↦
      inGen_zsmul (Δ j) (inGen_max (inGen_sub hA (inGen_const ψ (t j))) (inGen_const ψ 0)))

private lemma inGen_clamp_sub {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    {A C out : Γ.graph.Point → ℝ} (hA : InGen ψ A) (hC : InGen ψ C)
    (K : ℕ) (s₀ : ℤ) {m : ℕ} (tj : Fin m → ℝ) (Δj : Fin m → ℤ)
    (hpt : ∀ x : Γ.graph.Point,
      (out x = 0 ∧ C x = 0) ∨
      (let fx := (s₀ : ℝ) * A x + ∑ j : Fin m, (Δj j : ℝ) * max (A x - tj j) 0
       0 ≤ fx ∧ fx ≤ ((2 * K : ℕ) : ℝ) * C x ∧ fx - (K : ℝ) * C x = out x)) :
    InGen ψ out := by
  let F : Γ.graph.Point → ℝ := fun x ↦
    (s₀ : ℝ) * A x + ∑ j : Fin m, (Δj j : ℝ) * max (A x - tj j) 0
  have hF_gen : InGen ψ F := inGen_hinge hA s₀ tj Δj
  let g : Γ.graph.Point → ℝ := fun x ↦ max 0 (min (F x) (((2 * K : ℕ) : ℝ) * C x))
  have hg_gen : InGen ψ g :=
    inGen_max (inGen_const ψ 0) (inGen_min hF_gen (inGen_nsmul (2 * K) hC))
  refine inGen_congr (inGen_sub hg_gen (inGen_nsmul K hC)) fun x ↦ ?_
  rcases hpt x with ⟨hout, hC0⟩ | ⟨hlo, hhi, heq⟩
  · simp [g, hout, hC0]
  · dsimp only [g]
    rw [min_eq_left hhi, max_eq_right hlo]
    exact heq

/-! ### 3. One-Dimensional Piecewise Integral-Affine Decomposition Lemmas -/

private lemma exists_partition_Icc {a b : ℝ} (hab : a < b) (S : Finset ℝ)
    (hS : (↑S : Set ℝ) ⊆ Set.Ioo a b) :
    ∃ (n : ℕ) (p : Fin (n + 1) → ℝ),
      0 < n ∧ StrictMono p ∧ p 0 = a ∧ p (Fin.last n) = b ∧
      ∀ i : Fin n, Disjoint (↑S : Set ℝ) (Set.Ioo (p i.castSucc) (p i.succ)) := by
  classical
  let T : Finset ℝ := insert a (insert b S)
  have haT : a ∈ T := Finset.mem_insert_self _ _
  have hbT : b ∈ T := Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have h2 : 2 ≤ T.card := by
    calc 2 = ({a, b} : Finset ℝ).card := (Finset.card_pair hab.ne).symm
      _ ≤ T.card := Finset.card_le_card fun x hx ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        exacts [haT, hbT]
  let n := T.card - 1
  have hn : 0 < n := by omega
  have hcard : T.card = n + 1 := by omega
  let e : Fin (n + 1) ↪o ℝ := T.orderEmbOfFin hcard
  have hp0 : e 0 = a := le_antisymm (by
    obtain ⟨j, hj⟩ : a ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr haT
    exact hj ▸ e.monotone (Fin.zero_le j)) (by
    have hx := T.orderEmbOfFin_mem hcard 0
    simp only [T, Finset.mem_insert] at hx
    rcases hx with h | h | h
    exacts [h.symm.le, h ▸ hab.le, (hS (Finset.mem_coe.mpr h)).1.le])
  have hplast : e (Fin.last n) = b := le_antisymm (by
    have hx := T.orderEmbOfFin_mem hcard (Fin.last n)
    simp only [T, Finset.mem_insert] at hx
    rcases hx with h | h | h
    exacts [h ▸ hab.le, h.le, (hS (Finset.mem_coe.mpr h)).2.le]) (by
    obtain ⟨j, hj⟩ : b ∈ Set.range e := by
      rw [Finset.range_orderEmbOfFin]; exact Finset.mem_coe.mpr hbT
    exact hj ▸ e.monotone (Fin.le_last j))
  refine ⟨n, e, hn, e.strictMono, hp0, hplast,
    fun i ↦ Set.disjoint_left.mpr fun x hxS hxI ↦ ?_⟩
  obtain ⟨j, rfl⟩ : x ∈ Set.range e := by
    rw [Finset.range_orderEmbOfFin]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_coe.mp hxS))
  have h1 : i.val < j.val := e.strictMono.lt_iff_lt.mp hxI.1
  have h2' : j.val < i.val + 1 := e.strictMono.lt_iff_lt.mp hxI.2
  omega

private lemma telescoping_fin_sum {k : ℕ} (a : Fin (k + 1) → ℝ) :
    ∀ (m : ℕ) (hm : m ≤ k),
      a 0 + ∑ j : Fin k, (if j.val < m then a j.succ - a j.castSucc else 0) =
        a ⟨m, Nat.lt_succ_of_le hm⟩ := by
  intro m hm
  induction m with
  | zero => simp
  | succ m ih =>
    let jm : Fin k := ⟨m, Nat.lt_of_succ_le hm⟩
    have hsplit :
        (∑ j : Fin k, if j.val < m + 1 then a j.succ - a j.castSucc else 0) =
          (∑ j : Fin k, if j.val < m then a j.succ - a j.castSucc else 0) +
            (a jm.succ - a jm.castSucc) := by
      rw [← Finset.add_sum_erase Finset.univ
            (fun j : Fin k ↦ if j.val < m + 1 then a j.succ - a j.castSucc else 0)
            (Finset.mem_univ jm),
        ← Finset.add_sum_erase Finset.univ
            (fun j : Fin k ↦ if j.val < m then a j.succ - a j.castSucc else 0)
            (Finset.mem_univ jm)]
      have hjm1 : jm.val < m + 1 := Nat.lt_succ_self m
      have hjm0 : ¬ jm.val < m := Nat.lt_irrefl m
      simp only [hjm1, hjm0, ↓reduceIte, zero_add]
      rw [add_comm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hne : j.val ≠ m := fun heq ↦ (Finset.mem_erase.mp hj).1 (Fin.ext heq)
      have hiff : j.val < m + 1 ↔ j.val < m := by omega
      simp [hiff]
    rw [hsplit, ← add_assoc, ih (Nat.le_of_succ_le hm)]
    change a jm.castSucc + (a jm.succ - a jm.castSucc) = a jm.succ
    ring

private lemma exists_subinterval_of_mem_Icc {n : ℕ} {p : Fin (n + 1) → ℝ}
    (hp : StrictMono p) {x : ℝ} (hx0 : p 0 ≤ x) (hxn : x ≤ p (Fin.last n)) (hn : 0 < n) :
    ∃ i : Fin n, x ∈ Set.Icc (p i.castSucc) (p i.succ) := by
  classical
  rcases eq_or_lt_of_le hxn with rfl | hxlt
  · let i : Fin n := ⟨n - 1, Nat.sub_lt hn Nat.one_pos⟩
    have hsucc : i.succ = Fin.last n := Fin.ext (by dsimp [i]; omega)
    exact ⟨i, (hp i.castSucc_lt_succ).le.trans_eq (congrArg p hsucc), (congrArg p hsucc).ge⟩
  · let s : Finset (Fin (n + 1)) := Finset.univ.filter fun j ↦ p j ≤ x
    have hs : s.Nonempty := ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ 0, hx0⟩⟩
    let j := s.max' hs
    have hjx : p j ≤ x := (Finset.mem_filter.mp (s.max'_mem hs)).2
    have hj_lt : j.val < n := by
      by_contra hge
      have hjl : j = Fin.last n := Fin.ext (by have := j.isLt; simp only [Fin.val_last]; omega)
      linarith [hjl ▸ hjx]
    let i : Fin n := ⟨j.val, hj_lt⟩
    refine ⟨i, hjx, ?_⟩
    by_contra hgt; push Not at hgt
    have hle : i.succ ≤ j := s.le_max' i.succ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt.le⟩)
    have : i.val + 1 ≤ j.val := hle
    have : i.val = j.val := rfl
    omega

private lemma exists_hinge_decomp_Icc {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MetricGraph.IsPiecewiseAffineOnIcc 0 L h)
    (hint : ∀ t ∈ Set.Ico 0 L,
      MetricGraph.rightSlopeOnIcc 0 L h t ∈ Set.range ((↑) : ℤ → ℝ))
    (h0 : h 0 = 0) :
    ∃ (s₀ : ℤ) (k : ℕ) (t : Fin k → ℝ) (Δ : Fin k → ℤ),
      (∀ j : Fin k, t j ∈ Set.Ioo 0 L) ∧
      ∀ x ∈ Set.Icc 0 L,
        h x = (s₀ : ℝ) * x + ∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0 := by
  classical
  -- Step 1: Partition `[0, L]` at breakpoints and extract integer slopes on each subinterval.
  obtain ⟨_, S, hSsub, hS⟩ := hh
  obtain ⟨n, p, hn, hp_mono, hp0, hplast, hdisj⟩ := exists_partition_Icc hL S hSsub
  have hseg : ∀ i : Fin n, ∃ mZ : ℤ, ∀ x ∈ Set.Icc (p i.castSucc) (p i.succ),
      h x - h (p i.castSucc) = (mZ : ℝ) * (x - p i.castSucc) := fun i ↦ by
    have h0le : 0 ≤ p i.castSucc := hp0 ▸ hp_mono.monotone (Fin.zero_le _)
    have hlt : p i.castSucc < p i.succ := hp_mono i.castSucc_lt_succ
    have hleL : p i.succ ≤ L := hplast ▸ hp_mono.monotone (Fin.le_last _)
    obtain ⟨m, c, hmc⟩ := hS (p i.castSucc) (p i.succ) h0le hlt hleL (hdisj i)
    have hslope : MetricGraph.rightSlopeOnIcc 0 L h (p i.castSucc) = m :=
      MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add h0le hleL le_rfl hlt hmc
    obtain ⟨mZ, hmZ⟩ := hint (p i.castSucc) ⟨h0le, hlt.trans_le hleL⟩
    exact ⟨mZ, fun x hx ↦ by
      rw [hmc x hx, hmc (p i.castSucc) ⟨le_rfl, hlt.le⟩, hmZ, hslope]; ring⟩
  choose mZ hmZ using hseg
  -- Step 2: Assemble the hinge-sum candidate `G` from successive slope jumps.
  let k := n - 1
  have hnk : k + 1 = n := Nat.sub_add_cancel hn
  let eFin : Fin (k + 1) ≃ Fin n := finCongr hnk
  let a : Fin (k + 1) → ℝ := fun i ↦ (mZ (eFin i) : ℝ)
  let s₀ : ℤ := mZ (eFin 0)
  let t : Fin k → ℝ := fun j ↦ p (eFin j.succ).castSucc
  let Δ : Fin k → ℤ := fun j ↦ mZ (eFin j.succ) - mZ (eFin j.castSucc)
  let G : ℝ → ℝ := fun x ↦ (s₀ : ℝ) * x + ∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0
  have ht_mem : ∀ j : Fin k, t j ∈ Set.Ioo 0 L := fun j ↦ by
    have h1 : (0 : Fin (n + 1)) < (eFin j.succ).castSucc := by change 0 < j.val + 1; omega
    have h2 : (eFin j.succ).castSucc < Fin.last n := by
      change j.val + 1 < n; have := j.isLt; omega
    exact ⟨hp0 ▸ hp_mono h1, hplast ▸ hp_mono h2⟩
  -- Step 3: Verify `G` has the same slope `a i` as `h` on each subinterval.
  have hG_diff : ∀ (i : Fin (k + 1)), ∀ x ∈ Set.Icc (p (eFin i).castSucc) (p (eFin i).succ),
      G x - G (p (eFin i).castSucc) = a i * (x - p (eFin i).castSucc) := fun i x hx ↦ by
    set u := p (eFin i).castSucc
    have hterm : ∀ j : Fin k,
        (Δ j : ℝ) * (max (x - t j) 0 - max (u - t j) 0) =
          (if j.val < i.val then a j.succ - a j.castSucc else 0) * (x - u) := fun j ↦ by
      by_cases hji : j.val < i.val
      · have hle : t j ≤ u := hp_mono.monotone (show (eFin j.succ).castSucc ≤ (eFin i).castSucc by
          change j.val + 1 ≤ i.val; omega)
        rw [max_eq_left (sub_nonneg.mpr (hle.trans hx.1)), max_eq_left (sub_nonneg.mpr hle)]
        simp only [hji, ↓reduceIte, Δ, a, Int.cast_sub]; ring
      · have hge : x ≤ t j := hx.2.trans (hp_mono.monotone
          (show (eFin i).succ ≤ (eFin j.succ).castSucc by change i.val + 1 ≤ j.val + 1; omega))
        rw [max_eq_right (sub_nonpos.mpr hge), max_eq_right (sub_nonpos.mpr (hx.1.trans hge))]
        simp only [hji, ↓reduceIte, sub_self, mul_zero, zero_mul]
    have hGsub : G x - G u = (a 0 + ∑ j : Fin k,
        if j.val < i.val then a j.succ - a j.castSucc else 0) * (x - u) := by
      have h1 : G x - G u = (s₀ : ℝ) * (x - u) +
          ((∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0) -
            ∑ j : Fin k, (Δ j : ℝ) * max (u - t j) 0) := by dsimp only [G]; ring
      rw [h1, ← Finset.sum_sub_distrib]
      simp_rw [← mul_sub, hterm, ← Finset.sum_mul]
      change a 0 * (x - u) + _ * (x - u) = _
      rw [← add_mul]
    rw [hGsub, telescoping_fin_sum a i.val (Nat.le_of_lt_succ i.isLt)]
  -- Step 4: Match `G` and `h` inductively at the partition nodes, then across `[0, L]`.
  have hG0 : G 0 = 0 := by
    have hsum0 : ∑ j : Fin k, (Δ j : ℝ) * max (0 - t j) 0 = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by
        rw [max_eq_right (by linarith [(ht_mem j).1]), mul_zero]
    dsimp only [G]; rw [mul_zero, zero_add, hsum0]
  have hnodes : ∀ (r : ℕ) (hr : r ≤ n), G (p ⟨r, Nat.lt_succ_of_le hr⟩) =
      h (p ⟨r, Nat.lt_succ_of_le hr⟩) := by
    intro r hr
    induction r with
    | zero => change G (p 0) = h (p 0); rw [hp0, hG0, h0]
    | succ r ih =>
      let i : Fin (k + 1) := ⟨r, by omega⟩
      have hcast : (eFin i).castSucc = ⟨r, Nat.lt_succ_of_le (Nat.le_of_succ_le hr)⟩ :=
        Fin.ext rfl
      have hsucc : (eFin i).succ = ⟨r + 1, Nat.lt_succ_of_le hr⟩ := Fin.ext rfl
      have h1 := hG_diff i (p (eFin i).succ) ⟨(hp_mono (eFin i).castSucc_lt_succ).le, le_rfl⟩
      have h2 := hmZ (eFin i) (p (eFin i).succ) ⟨(hp_mono (eFin i).castSucc_lt_succ).le, le_rfl⟩
      have hprev : G (p (eFin i).castSucc) = h (p (eFin i).castSucc) :=
        hcast ▸ ih (Nat.le_of_succ_le hr)
      rw [← hsucc]
      change G (p (eFin i).succ) - G (p (eFin i).castSucc) =
        (mZ (eFin i) : ℝ) * (p (eFin i).succ - p (eFin i).castSucc) at h1
      linarith
  refine ⟨s₀, k, t, Δ, ht_mem, fun x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := exists_subinterval_of_mem_Icc hp_mono (hp0.symm ▸ hx.1) (hplast.symm ▸ hx.2) hn
  let j : Fin (k + 1) := eFin.symm i
  have hji : eFin j = i := eFin.apply_symm_apply i
  have h1 := hG_diff j x (hji.symm ▸ hxi)
  have h2 := hmZ i x hxi
  have hnode : G (p i.castSucc) = h (p i.castSucc) := hnodes i.val i.isLt.le
  rw [hji] at h1
  change G x - G (p i.castSucc) = (mZ i : ℝ) * (x - p i.castSucc) at h1
  linarith

private lemma exists_hinge_decomp_Ici {h : ℝ → ℝ}
    (hh : MetricGraph.IsPiecewiseAffineOnIci h)
    (hint : ∀ t ≥ 0, MetricGraph.rightSlopeOnIci h t ∈ Set.range ((↑) : ℤ → ℝ))
    (h0 : h 0 = 0) :
    ∃ (s₀ : ℤ) (k : ℕ) (t : Fin k → ℝ) (Δ : Fin k → ℤ),
      (∀ j : Fin k, 0 < t j) ∧
      ∀ x ≥ 0,
        h x = (s₀ : ℝ) * x + ∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0 := by
  classical
  -- Step 1: Decompose `h` on `[0, R + 1]` beyond the terminal-affine threshold `R`.
  have hh' := hh
  obtain ⟨R, hR, _, m, c, htail⟩ := hh
  let L := R + 1
  have hL : 0 < L := by linarith
  have hintL : ∀ u ∈ Set.Ico 0 L,
      MetricGraph.rightSlopeOnIcc 0 L h u ∈ Set.range ((↑) : ℤ → ℝ) := fun u hu ↦ by
    rw [← MetricGraph.rightSlopeOnIci_eq_Icc hh' hu.1 hu.2]; exact hint u hu.1
  obtain ⟨s₀, k, t, Δ, ht_mem, hformula⟩ := exists_hinge_decomp_Icc hL (hh'.toIcc L) hintL h0
  -- Step 2: Match the linear tail on `[a, L]` to extend the formula to all `x ≥ 0`.
  refine ⟨s₀, k, t, Δ, fun j ↦ (ht_mem j).1, fun x hx ↦ ?_⟩
  rcases le_or_gt x L with hxL | hLx
  · exact hformula x ⟨hx, hxL⟩
  · have hex_a : ∃ a : ℝ, R ≤ a ∧ a < L ∧ ∀ j : Fin k, t j ≤ a := by
      by_cases hk : (Finset.univ : Finset (Fin k)).Nonempty
      · refine ⟨max R (Finset.univ.sup' hk t), le_max_left _ _, max_lt (by linarith) ?_,
          fun j ↦ (Finset.le_sup' t (Finset.mem_univ j)).trans (le_max_right _ _)⟩
        exact (Finset.sup'_lt_iff hk).mpr fun j _ ↦ (ht_mem j).2
      · rw [Finset.not_nonempty_iff_eq_empty] at hk
        exact ⟨R, le_rfl, by linarith, fun j ↦
          absurd (hk ▸ Finset.mem_univ j) (Finset.notMem_empty j)⟩
    obtain ⟨a, hRa, haL, hta⟩ := hex_a
    let M : ℝ := (s₀ : ℝ) + ∑ j : Fin k, (Δ j : ℝ)
    let C : ℝ := ∑ j : Fin k, (Δ j : ℝ) * t j
    have heval_ge : ∀ y ≥ a,
        (s₀ : ℝ) * y + ∑ j : Fin k, (Δ j : ℝ) * max (y - t j) 0 = M * y - C := fun y hy ↦ by
      have hterm : ∀ j : Fin k, (Δ j : ℝ) * max (y - t j) 0 =
          (Δ j : ℝ) * y - (Δ j : ℝ) * t j := fun j ↦ by
        rw [max_eq_left (sub_nonneg.mpr ((hta j).trans hy))]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.sum_mul]; dsimp only [M, C]; ring
    have ha_eq : m * a + c = M * a - C := by
      rw [← htail a hRa, hformula a ⟨hR.trans hRa, haL.le⟩, heval_ge a le_rfl]
    have hL_eq : m * L + c = M * L - C := by
      rw [← htail L (by linarith), hformula L ⟨hL.le, le_rfl⟩, heval_ge L haL.le]
    have hM_eq : m = M :=
      sub_eq_zero.mp ((mul_eq_zero.mp (by linarith : (m - M) * (L - a) = 0)).resolve_right
        (sub_pos.mpr haL).ne')
    have hC_eq : c = -C := by linarith [hM_eq ▸ ha_eq]
    rw [htail x (by linarith), heval_ge x (haL.le.trans hLx.le), hM_eq, hC_eq]; ring

private lemma exists_nat_lipschitz_envelope_Icc {L : ℝ} (hL : 0 < L) {h : ℝ → ℝ}
    (hh : MetricGraph.IsPiecewiseAffineOnIcc 0 L h)
    (hint : ∀ t ∈ Set.Ico 0 L,
      MetricGraph.rightSlopeOnIcc 0 L h t ∈ Set.range ((↑) : ℤ → ℝ))
    (h0 : h 0 = 0) (hL0 : h L = 0) :
    ∃ K : ℕ, ∀ x ∈ Set.Icc 0 L, |h x| ≤ (K : ℝ) * min x (L - x) := by
  -- Step 1: Bound the Lipschitz constant of `h` from its hinge representation.
  obtain ⟨s₀, k, t, Δ, _, hform⟩ := exists_hinge_decomp_Icc hL hh hint h0
  let K : ℕ := s₀.natAbs + ∑ j : Fin k, (Δ j).natAbs
  have hlip : ∀ x ∈ Set.Icc 0 L, ∀ y ∈ Set.Icc 0 L, |h x - h y| ≤ (K : ℝ) * |x - y| := by
    intro x hx y hy
    rw [hform x hx, hform y hy]
    have hdiff :
        ((s₀ : ℝ) * x + ∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0) -
          ((s₀ : ℝ) * y + ∑ j : Fin k, (Δ j : ℝ) * max (y - t j) 0) =
          (s₀ : ℝ) * (x - y) +
            ∑ j : Fin k, (Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0) := by
      have h1 : ((s₀ : ℝ) * x + ∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0) -
          ((s₀ : ℝ) * y + ∑ j : Fin k, (Δ j : ℝ) * max (y - t j) 0) =
          (s₀ : ℝ) * (x - y) +
            ((∑ j : Fin k, (Δ j : ℝ) * max (x - t j) 0) -
              ∑ j : Fin k, (Δ j : ℝ) * max (y - t j) 0) := by ring
      rw [h1, ← Finset.sum_sub_distrib]; simp_rw [← mul_sub]
    rw [hdiff]
    have hhinge : ∀ j : Fin k, |max (x - t j) 0 - max (y - t j) 0| ≤ |x - y| := fun j ↦ by
      refine (abs_max_sub_max_le_max (x - t j) 0 (y - t j) 0).trans ?_
      rw [sub_self, abs_zero, max_eq_left (abs_nonneg _), sub_sub_sub_cancel_right]
    have hsum : |∑ j : Fin k, (Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0)| ≤
        (∑ j : Fin k, ((Δ j).natAbs : ℝ)) * |x - y| := by
      calc |∑ j : Fin k, (Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0)|
          ≤ ∑ j : Fin k, |(Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ j : Fin k, ((Δ j).natAbs : ℝ) * |x - y| := Finset.sum_le_sum fun j _ ↦ by
            rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
            exact mul_le_mul_of_nonneg_left (hhinge j) (Nat.cast_nonneg _)
        _ = (∑ j : Fin k, ((Δ j).natAbs : ℝ)) * |x - y| := (Finset.sum_mul _ _ _).symm
    calc |(s₀ : ℝ) * (x - y) +
            ∑ j : Fin k, (Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0)|
        ≤ |(s₀ : ℝ) * (x - y)| +
            |∑ j : Fin k, (Δ j : ℝ) * (max (x - t j) 0 - max (y - t j) 0)| := abs_add_le _ _
      _ ≤ ((s₀.natAbs : ℝ) * |x - y|) + (∑ j : Fin k, ((Δ j).natAbs : ℝ)) * |x - y| :=
          add_le_add (by rw [abs_mul, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]) hsum
      _ = (K : ℝ) * |x - y| := by dsimp only [K]; push_cast; ring
  -- Step 2: Apply the Lipschitz bound from whichever endpoint `0` or `L` is closer.
  refine ⟨K, fun x hx ↦ ?_⟩
  rcases le_total x (L - x) with hle | hge
  · rw [min_eq_left hle]
    have h1 := hlip x hx 0 ⟨le_rfl, hL.le⟩
    rwa [h0, sub_zero, sub_zero, abs_of_nonneg hx.1] at h1
  · rw [min_eq_right hge]
    have h1 := hlip x hx L ⟨hL.le, le_rfl⟩
    rwa [hL0, sub_zero, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hx.2)] at h1

/-! ### 4. Reversal and Right-Slope Helpers on Bounded Edges -/

private lemma rightSlopeOnIcc_min_mem {a b t : ℝ} {f g : ℝ → ℝ}
    (hf : MetricGraph.IsPiecewiseAffineOnIcc a b f)
    (hg : MetricGraph.IsPiecewiseAffineOnIcc a b g) (ha : a ≤ t) (hb : t < b) :
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ min (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b f t ∨
    MetricGraph.rightSlopeOnIcc a b (fun s ↦ min (f s) (g s)) t =
      MetricGraph.rightSlopeOnIcc a b g t := by
  have hmin : ∀ s ∈ Set.Icc a b, min (f s) (g s) = -(max (-f s) (-g s)) := fun s _ ↦ by
    rcases le_total (f s) (g s) with h | h
    · rw [min_eq_left h, max_eq_left (neg_le_neg h), neg_neg]
    · rw [min_eq_right h, max_eq_right (neg_le_neg h), neg_neg]
  rw [MetricGraph.rightSlopeOnIcc_congr (hf.neg.max hg.neg).neg hmin ha hb]
  have h1 := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) (hf.neg.max hg.neg) ha hb
  have h2 := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) hf ha hb
  have h3 := MetricGraph.rightSlopeOnIcc_smul (-1 : ℝ) hg ha hb
  simp only [neg_one_mul] at h1 h2 h3
  rw [h1]
  rcases rightSlopeOnIcc_max_mem hf.neg hg.neg ha hb with hm | hm
  · left; rw [hm, h2, neg_neg]
  · right; rw [hm, h3, neg_neg]

private lemma isPA_and_intSlope_rev_Icc {L : ℝ} {f : ℝ → ℝ}
    (hf : MetricGraph.IsPiecewiseAffineOnIcc 0 L f)
    (hint : ∀ t ∈ Set.Ico 0 L,
      MetricGraph.rightSlopeOnIcc 0 L f t ∈ Set.range ((↑) : ℤ → ℝ)) :
    MetricGraph.IsPiecewiseAffineOnIcc 0 L (fun s ↦ f (L - s)) ∧
      ∀ s ∈ Set.Ico 0 L,
        MetricGraph.rightSlopeOnIcc 0 L (fun u ↦ f (L - u)) s ∈ Set.range ((↑) : ℤ → ℝ) := by
  classical
  have hf' := hf
  obtain ⟨hcont, S, hSsub, hS⟩ := hf
  have hpa : MetricGraph.IsPiecewiseAffineOnIcc 0 L (fun s ↦ f (L - s)) := by
    refine ⟨hcont.comp (continuous_const.sub continuous_id).continuousOn
        (fun s hs ↦ ⟨by linarith [hs.2], by linarith [hs.1]⟩),
      S.image (L - ·), fun x hx ↦ ?_, fun u v hu huv hv hd ↦ ?_⟩
    · obtain ⟨y, hyS, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hx)
      have hy := hSsub (Finset.mem_coe.mpr hyS)
      exact ⟨by linarith [hy.2], by linarith [hy.1]⟩
    · obtain ⟨m, c, hmc⟩ := hS (L - v) (L - u) (by linarith) (by linarith) (by linarith)
        (Set.disjoint_left.mpr fun x hxS hxI ↦ Set.disjoint_left.mp hd
          (Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨x, Finset.mem_coe.mp hxS, rfl⟩))
          ⟨by linarith [hxI.2], by linarith [hxI.1]⟩)
      exact ⟨-m, m * L + c, fun t ht ↦ by
        dsimp only; rw [hmc (L - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩]; ring⟩
  refine ⟨hpa, fun s hs ↦ ?_⟩
  obtain ⟨ε, hε, haff⟩ := hf'.exists_left_affine (sub_pos.mpr hs.2) (by linarith [hs.1])
  set m := MetricGraph.leftSlopeOnIcc 0 L f (L - s)
  have hrev_slope : MetricGraph.rightSlopeOnIcc 0 L (fun u ↦ f (L - u)) s = -m :=
    MetricGraph.rightSlopeOnIcc_eq_of_affine hs.1 hs.2 hε fun u hu ↦ by
      have hmem : L - u ∈ Set.Icc (max 0 (L - s - ε)) (L - s) :=
        ⟨max_le (by linarith [hu.2.trans (min_le_left _ _)])
          (by linarith [hu.2.trans (min_le_right _ _)]), by linarith [hu.1]⟩
      rw [haff (L - u) hmem]; ring
  set t₀ := max 0 (L - s - ε)
  have ht₀_ge : 0 ≤ t₀ := le_max_left _ _
  have ht₀_lt : t₀ < L - s := max_lt (sub_pos.mpr hs.2) (by linarith)
  have ht₀_ltL : t₀ < L := ht₀_lt.trans_le (by linarith [hs.1])
  have hrm : MetricGraph.rightSlopeOnIcc 0 L f t₀ = m :=
    MetricGraph.rightSlopeOnIcc_eq_of_affine ht₀_ge ht₀_ltL (sub_pos.mpr ht₀_lt) fun u hu ↦ by
      rw [haff u ⟨hu.1, by linarith [hu.2.trans (min_le_right _ _)]⟩,
        haff t₀ ⟨le_rfl, ht₀_lt.le⟩]; ring
  obtain ⟨k, hk⟩ := hint t₀ ⟨ht₀_ge, ht₀_ltL⟩
  exact ⟨-k, by rw [hrev_slope, ← hrm, ← hk, Int.cast_neg]⟩

/-! ### 5. Explicit Finite Generating Family on `Γ` -/

private noncomputable def edgeProfileFun (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    (p : ℝ → ℝ) : Γ.graph.Point → ℝ := by
  classical
  exact Γ.graph.mkFun (fun _ ↦ 0) (fun e' t ↦ if e' = e then p t else 0) (fun _ _ ↦ 0)

private lemma isPA_and_intSlope_zero_edge {L : ℝ} {f : ℝ → ℝ}
    (hf : ∀ t ∈ Set.Icc 0 L, f t = 0) :
    MetricGraph.IsPiecewiseAffineOnIcc 0 L f ∧
      ∀ t ∈ Set.Ico 0 L, MetricGraph.rightSlopeOnIcc 0 L f t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have h0 := MetricGraph.isPiecewiseAffineOnIcc_const 0 L 0
  refine ⟨h0.congr hf, fun t ht ↦ ⟨0, ?_⟩⟩
  rw [MetricGraph.rightSlopeOnIcc_congr h0 hf ht.1 ht.2,
    MetricGraph.rightSlopeOnIcc_const 0 ht.1 ht.2, Int.cast_zero]

private lemma isPA_and_intSlope_zero_ray {f : ℝ → ℝ} (hf : ∀ t ≥ 0, f t = 0) :
    MetricGraph.IsPiecewiseAffineOnIci f ∧
      ∀ t ≥ 0, MetricGraph.rightSlopeOnIci f t ∈ Set.range ((↑) : ℤ → ℝ) := by
  have h0 := MetricGraph.isPiecewiseAffineOnIci_const 0
  refine ⟨h0.congr hf, fun t ht ↦ ⟨0, ?_⟩⟩
  rw [MetricGraph.rightSlopeOnIci_def]
  have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
  rw [MetricGraph.rightSlopeOnIcc_congr (h0.toIcc _) (fun s hs ↦ hf s hs.1) ht hlt,
    MetricGraph.rightSlopeOnIcc_const 0 ht hlt, Int.cast_zero]

private lemma isPiecewiseIntegralAffine_edgeProfileFun (Γ : TropicalCurve V BEdge Ray)
    (e : BEdge) {p : ℝ → ℝ} (hp0 : p 0 = 0) (hpL : p (Γ.graph.edgeLen e) = 0)
    (hpa : MetricGraph.IsPiecewiseAffineOnIcc 0 (Γ.graph.edgeLen e) p)
    (hint : ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e),
      MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e) p t ∈ Set.range ((↑) : ℤ → ℝ)) :
    Γ.graph.IsPiecewiseIntegralAffine (edgeProfileFun Γ e p) := by
  classical
  have hedge : ∀ e' : BEdge,
      MetricGraph.IsPiecewiseAffineOnIcc 0 (Γ.graph.edgeLen e')
          (fun t ↦ edgeProfileFun Γ e p (Γ.graph.edgeMap e' t)) ∧
        ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e'),
          MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e')
              (fun s ↦ edgeProfileFun Γ e p (Γ.graph.edgeMap e' s)) t ∈
            Set.range ((↑) : ℤ → ℝ) := fun e' ↦ by
    by_cases he : e' = e
    · subst he
      have hcongr : ∀ t ∈ Set.Icc 0 (Γ.graph.edgeLen e'),
          edgeProfileFun Γ e' p (Γ.graph.edgeMap e' t) = p t := fun t ht ↦ by
        rw [edgeProfileFun, Γ.graph.mkFun_edgeMap _ _ _ e' (by simp [hp0]) (by simp [hpL]) ht]; simp
      refine ⟨hpa.congr hcongr, fun t ht ↦ ?_⟩
      rw [MetricGraph.rightSlopeOnIcc_congr hpa hcongr ht.1 ht.2]; exact hint t ht
    · exact isPA_and_intSlope_zero_edge fun t ht ↦ by
        rw [edgeProfileFun, Γ.graph.mkFun_edgeMap _ _ _ e' (by simp [he]) (by simp [he]) ht]
        simp [he]
  have hray : ∀ r : Ray,
      MetricGraph.IsPiecewiseAffineOnIci (fun t ↦ edgeProfileFun Γ e p (Γ.graph.rayMap r t)) ∧
        ∀ t ≥ 0, MetricGraph.rightSlopeOnIci
            (fun s ↦ edgeProfileFun Γ e p (Γ.graph.rayMap r s)) t ∈
          Set.range ((↑) : ℤ → ℝ) := fun r ↦
    isPA_and_intSlope_zero_ray fun t ht ↦ by
      rw [edgeProfileFun, Γ.graph.mkFun_rayMap _ _ _ r rfl ht]
  exact ⟨⟨fun e' ↦ (hedge e').1, fun r ↦ (hray r).1⟩,
    fun e' ↦ (hedge e').2, fun r ↦ (hray r).2⟩

private lemma isPA_and_intSlope_min_affine {L : ℝ} (m₁ m₂ : ℤ) (c₁ c₂ : ℝ) :
    MetricGraph.IsPiecewiseAffineOnIcc 0 L (fun t ↦ min ((m₁ : ℝ) * t + c₁) ((m₂ : ℝ) * t + c₂)) ∧
      ∀ t ∈ Set.Ico 0 L,
        MetricGraph.rightSlopeOnIcc 0 L
            (fun s ↦ min ((m₁ : ℝ) * s + c₁) ((m₂ : ℝ) * s + c₂)) t ∈
          Set.range ((↑) : ℤ → ℝ) := by
  have hf := MetricGraph.isPiecewiseAffineOnIcc_affine 0 L (m₁ : ℝ) c₁
  have hg := MetricGraph.isPiecewiseAffineOnIcc_affine 0 L (m₂ : ℝ) c₂
  refine ⟨hf.min hg, fun t ht ↦ ?_⟩
  rcases rightSlopeOnIcc_min_mem hf hg ht.1 ht.2 with h | h <;> rw [h]
  · exact ⟨m₁, (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2
      (f := fun s ↦ (m₁ : ℝ) * s + c₁) (fun _ _ ↦ rfl)).symm⟩
  · exact ⟨m₂, (MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht.1 ht.2
      (f := fun s ↦ (m₂ : ℝ) * s + c₂) (fun _ _ ↦ rfl)).symm⟩

private noncomputable def vertexTentFun (Γ : TropicalCurve V BEdge Ray) (ε : ℝ) (v : V) :
    Γ.graph.Point → ℝ :=
  fun x ↦ max 0 (ε - dist (.vertex v) x)

private lemma isPiecewiseIntegralAffine_vertexTentFun (Γ : TropicalCurve V BEdge Ray)
    (ε : ℝ) (v : V) : Γ.graph.IsPiecewiseIntegralAffine (vertexTentFun Γ ε v) :=
  isPiecewiseIntegralAffine_max (isPiecewiseIntegralAffine_const Γ.graph 0)
    ((isPiecewiseIntegralAffine_const Γ.graph ε).sub (Γ.isPiecewiseIntegralAffine_dist (.vertex v)))

private noncomputable def rayCoordFun (Γ : TropicalCurve V BEdge Ray) (r : Ray) :
    Γ.graph.Point → ℝ := by
  classical
  exact Γ.graph.mkFun (fun _ ↦ 0) (fun _ _ ↦ 0) (fun r' t ↦ if r' = r then t else 0)

private lemma isPiecewiseIntegralAffine_rayCoordFun (Γ : TropicalCurve V BEdge Ray) (r : Ray) :
    Γ.graph.IsPiecewiseIntegralAffine (rayCoordFun Γ r) := by
  classical
  have hedge : ∀ e : BEdge,
      MetricGraph.IsPiecewiseAffineOnIcc 0 (Γ.graph.edgeLen e)
          (fun t ↦ rayCoordFun Γ r (Γ.graph.edgeMap e t)) ∧
        ∀ t ∈ Set.Ico 0 (Γ.graph.edgeLen e),
          MetricGraph.rightSlopeOnIcc 0 (Γ.graph.edgeLen e)
              (fun s ↦ rayCoordFun Γ r (Γ.graph.edgeMap e s)) t ∈
            Set.range ((↑) : ℤ → ℝ) := fun e ↦
    isPA_and_intSlope_zero_edge fun t ht ↦ by
      rw [rayCoordFun, Γ.graph.mkFun_edgeMap _ _ _ e rfl rfl ht]
  have hray : ∀ r' : Ray,
      MetricGraph.IsPiecewiseAffineOnIci (fun t ↦ rayCoordFun Γ r (Γ.graph.rayMap r' t)) ∧
        ∀ t ≥ 0, MetricGraph.rightSlopeOnIci
            (fun s ↦ rayCoordFun Γ r (Γ.graph.rayMap r' s)) t ∈
          Set.range ((↑) : ℤ → ℝ) := fun r' ↦ by
    by_cases hr : r' = r
    · subst hr
      have hcongr : ∀ t ≥ 0, rayCoordFun Γ r' (Γ.graph.rayMap r' t) = (1 : ℝ) * t + 0 :=
        fun t ht ↦ by rw [rayCoordFun, Γ.graph.mkFun_rayMap _ _ _ r' (by simp) ht]; simp
      have h1 := MetricGraph.isPiecewiseAffineOnIci_affine 1 0
      refine ⟨h1.congr hcongr, fun t ht ↦ ⟨1, ?_⟩⟩
      rw [MetricGraph.rightSlopeOnIci_def]
      have hlt : t < max 1 (t + 1) := lt_of_lt_of_le (lt_add_one t) (le_max_right 1 (t + 1))
      rw [MetricGraph.rightSlopeOnIcc_congr (h1.toIcc _) (fun s hs ↦ hcongr s hs.1) ht hlt,
        MetricGraph.rightSlopeOnIcc_eq_of_eq_mul_add le_rfl le_rfl ht hlt
          (f := fun s ↦ (1 : ℝ) * s + 0) (fun _ _ ↦ rfl), Int.cast_one]
    · exact isPA_and_intSlope_zero_ray fun t ht ↦ by
        rw [rayCoordFun, Γ.graph.mkFun_rayMap _ _ _ r' (by simp [hr]) ht]; simp [hr]
  exact ⟨⟨fun e ↦ (hedge e).1, fun r' ↦ (hray r').1⟩,
    fun e ↦ (hedge e).2, fun r' ↦ (hray r').2⟩

private noncomputable def edgeTentAFun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.Point → ℝ :=
  edgeProfileFun Γ e (fun t ↦ min t (Γ.graph.edgeLen e - t))

private noncomputable def edgeTentBFun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.Point → ℝ :=
  edgeProfileFun Γ e (fun t ↦ min (2 * t) (Γ.graph.edgeLen e - t))

private noncomputable def edgeTentB'Fun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.Point → ℝ :=
  edgeProfileFun Γ e (fun t ↦ min t (2 * (Γ.graph.edgeLen e - t)))

private lemma edgeTentAFun_edgeMap (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    edgeTentAFun Γ e (Γ.graph.edgeMap e t) = min t (Γ.graph.edgeLen e - t) := by
  classical
  have hL := Γ.graph.edgeLen_nonneg e
  rw [edgeTentAFun, edgeProfileFun,
    Γ.graph.mkFun_edgeMap _ _ _ e (by simp [hL]) (by simp [hL]) ht]
  simp

private lemma edgeTentBFun_edgeMap (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    edgeTentBFun Γ e (Γ.graph.edgeMap e t) = min (2 * t) (Γ.graph.edgeLen e - t) := by
  classical
  have hL := Γ.graph.edgeLen_nonneg e
  rw [edgeTentBFun, edgeProfileFun,
    Γ.graph.mkFun_edgeMap _ _ _ e (by simp [hL]) (by simp; linarith) ht]
  simp

private lemma edgeTentB'Fun_edgeMap (Γ : TropicalCurve V BEdge Ray) (e : BEdge)
    {t : ℝ} (ht : t ∈ Set.Icc 0 (Γ.graph.edgeLen e)) :
    edgeTentB'Fun Γ e (Γ.graph.edgeMap e t) = min t (2 * (Γ.graph.edgeLen e - t)) := by
  classical
  have hL := Γ.graph.edgeLen_nonneg e
  rw [edgeTentB'Fun, edgeProfileFun,
    Γ.graph.mkFun_edgeMap _ _ _ e (by simp; linarith) (by simp [hL]) ht]
  simp

private lemma isPiecewiseIntegralAffine_edgeTentAFun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.IsPiecewiseIntegralAffine (edgeTentAFun Γ e) := by
  set L := Γ.graph.edgeLen e
  have hL := Γ.graph.edgeLen_nonneg e
  have hEq : (fun t ↦ min t (L - t)) =
      fun t ↦ min (((1 : ℤ) : ℝ) * t + 0) (((-1 : ℤ) : ℝ) * t + L) := by
    ext t; push_cast; ring_nf
  obtain ⟨hpa, hint⟩ := isPA_and_intSlope_min_affine (L := L) 1 (-1) 0 L
  rw [← hEq] at hpa hint
  exact isPiecewiseIntegralAffine_edgeProfileFun Γ e (by simp [hL]) (by simp [hL]) hpa hint

private lemma isPiecewiseIntegralAffine_edgeTentBFun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.IsPiecewiseIntegralAffine (edgeTentBFun Γ e) := by
  set L := Γ.graph.edgeLen e
  have hL := Γ.graph.edgeLen_nonneg e
  have hEq : (fun t ↦ min (2 * t) (L - t)) =
      fun t ↦ min (((2 : ℤ) : ℝ) * t + 0) (((-1 : ℤ) : ℝ) * t + L) := by
    ext t; push_cast; ring_nf
  obtain ⟨hpa, hint⟩ := isPA_and_intSlope_min_affine (L := L) 2 (-1) 0 L
  rw [← hEq] at hpa hint
  exact isPiecewiseIntegralAffine_edgeProfileFun Γ e (by simp [hL]) (by simp; linarith) hpa hint

private lemma isPiecewiseIntegralAffine_edgeTentB'Fun (Γ : TropicalCurve V BEdge Ray) (e : BEdge) :
    Γ.graph.IsPiecewiseIntegralAffine (edgeTentB'Fun Γ e) := by
  set L := Γ.graph.edgeLen e
  have hL := Γ.graph.edgeLen_nonneg e
  have hEq : (fun t ↦ min t (2 * (L - t))) =
      fun t ↦ min (((1 : ℤ) : ℝ) * t + 0) (((-2 : ℤ) : ℝ) * t + 2 * L) := by
    ext t; push_cast; ring_nf
  obtain ⟨hpa, hint⟩ := isPA_and_intSlope_min_affine (L := L) 1 (-2) 0 (2 * L)
  rw [← hEq] at hpa hint
  exact isPiecewiseIntegralAffine_edgeProfileFun Γ e (by simp; linarith) (by simp [hL]) hpa hint

/-! ### 6. Surjectivity on Rays and Bounded Edges -/

private lemma inGen_ray_piece {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    (hψr : ∀ r : Ray, InGen ψ (rayCoordFun Γ r))
    {val : Γ.graph.Point → ℝ} (hPIA : Γ.graph.IsPiecewiseIntegralAffine val)
    (hV0 : ∀ v : V, val (.vertex v) = 0) (r : Ray) :
    InGen ψ (fun x ↦ by
      classical
      exact Γ.graph.mkFun (fun _ ↦ 0) (fun _ _ ↦ 0)
        (fun r' t ↦ if r' = r then val (Γ.graph.rayMap r t) else 0) x) := by
  classical
  have h0 : val (Γ.graph.rayMap r 0) = 0 := by
    rw [Γ.graph.rayMap_zero]; exact hV0 (Γ.graph.rayOrigin r)
  obtain ⟨s₀, k, t, Δ, ht_pos, hform⟩ :=
    exists_hinge_decomp_Ici (hPIA.1.2 r) (hPIA.2.2 r) h0
  have hgen := inGen_hinge (hψr r) s₀ t Δ
  have hsum : ∑ j : Fin k, (Δ j : ℝ) * max (-t j) 0 = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by rw [max_eq_right (by linarith [ht_pos j]), mul_zero]
  refine inGen_congr hgen fun x ↦ ?_
  cases x with
  | vertex v => simp [rayCoordFun, hsum]
  | edge e u => simp [rayCoordFun, hsum]
  | ray r' u =>
    by_cases hr : r' = r
    · subst hr; simpa [rayCoordFun] using (hform u.val u.property.le).symm
    · simp [rayCoordFun, hr, hsum]

private lemma inGen_edge_half_left {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    (hA : ∀ e : BEdge, InGen ψ (edgeTentAFun Γ e))
    (hB : ∀ e : BEdge, InGen ψ (edgeTentBFun Γ e))
    (e : BEdge) {h : Γ.graph.Point → ℝ} (hhPIA : Γ.graph.IsPiecewiseIntegralAffine h)
    (h0 : h (Γ.graph.edgeMap e 0) = 0)
    (hmid : h (Γ.graph.edgeMap e (Γ.graph.edgeLen e / 2)) = 0) :
    InGen ψ (edgeProfileFun Γ e (fun t ↦ if t ≤ Γ.graph.edgeLen e / 2 then
      h (Γ.graph.edgeMap e t) else 0)) := by
  classical
  set L := Γ.graph.edgeLen e
  have hL : 0 < L := Γ.graph.edgeLen_pos e
  have hL2 : 0 < L / 2 := half_pos hL
  set Ce : Γ.graph.Point → ℝ := fun x ↦ edgeTentBFun Γ e x - edgeTentAFun Γ e x
  have hCe_gen : InGen ψ Ce := inGen_sub (hB e) (hA e)
  have hCe_PIA : Γ.graph.IsPiecewiseIntegralAffine Ce :=
    (isPiecewiseIntegralAffine_edgeTentBFun Γ e).sub (isPiecewiseIntegralAffine_edgeTentAFun Γ e)
  have hCe_val : ∀ t ∈ Set.Icc 0 L,
      Ce (Γ.graph.edgeMap e t) = min (2 * t) (L - t) - min t (L - t) := fun t ht ↦ by
    dsimp only [Ce]; rw [edgeTentBFun_edgeMap Γ e ht, edgeTentAFun_edgeMap Γ e ht]
  have hCe_ge : ∀ t ∈ Set.Icc 0 (L / 2), min t (L / 2 - t) ≤ Ce (Γ.graph.edgeMap e t) := by
    intro t ht
    have hAt : min t (L - t) = t := min_eq_left (by linarith [ht.2])
    rw [hCe_val t ⟨ht.1, by linarith [ht.2]⟩, hAt]
    rcases le_total (2 * t) (L - t) with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_left t (L / 2 - t)]
    · rw [min_eq_right h1]; linarith [min_le_right t (L / 2 - t), ht.2]
  have hCe_zero_right : ∀ t ∈ Set.Icc (L / 2) L, Ce (Γ.graph.edgeMap e t) = 0 := fun t ht ↦ by
    rw [hCe_val t ⟨by linarith [ht.1], ht.2⟩,
      min_eq_right (by linarith [ht.1]), min_eq_right (by linarith [ht.1]), sub_self]
  have hfL_int : ∀ t ∈ Set.Ico 0 (L / 2),
      MetricGraph.rightSlopeOnIcc 0 (L / 2) (fun s ↦ h (Γ.graph.edgeMap e s)) t ∈
        Set.range ((↑) : ℤ → ℝ) := fun t ht ↦ by
    rw [MetricGraph.rightSlopeOnIcc_mono (hhPIA.1.1 e) le_rfl (by linarith) ht.1 ht.2]
    exact hhPIA.2.1 e t ⟨ht.1, by linarith [ht.2]⟩
  obtain ⟨K, hK⟩ := exists_nat_lipschitz_envelope_Icc hL2
    ((hhPIA.1.1 e).mono le_rfl (by linarith)) hfL_int h0 hmid
  have hqPIA : Γ.graph.IsPiecewiseIntegralAffine (fun x ↦ h x + (K : ℝ) * Ce x) :=
    hhPIA.add (by simpa using hCe_PIA.zsmul (K : ℤ))
  have hq_int : ∀ t ∈ Set.Ico 0 (L / 2),
      MetricGraph.rightSlopeOnIcc 0 (L / 2)
          (fun s ↦ h (Γ.graph.edgeMap e s) + (K : ℝ) * Ce (Γ.graph.edgeMap e s)) t ∈
        Set.range ((↑) : ℤ → ℝ) := fun t ht ↦ by
    rw [MetricGraph.rightSlopeOnIcc_mono (hqPIA.1.1 e) le_rfl (by linarith) ht.1 ht.2]
    exact hqPIA.2.1 e t ⟨ht.1, by linarith [ht.2]⟩
  have hq0 : h (Γ.graph.edgeMap e 0) + (K : ℝ) * Ce (Γ.graph.edgeMap e 0) = 0 := by
    rw [h0, hCe_val 0 ⟨le_rfl, hL.le⟩]; simp [hL.le]
  obtain ⟨s₀, m, tj, Δj, _, hform⟩ := exists_hinge_decomp_Icc hL2
    ((hqPIA.1.1 e).mono le_rfl (by linarith)) hq_int hq0
  refine inGen_clamp_sub (hA e) hCe_gen K s₀ tj Δj fun x ↦ ?_
  cases x with
  | vertex v => left; simp [Ce, edgeTentBFun, edgeTentAFun, edgeProfileFun]
  | ray r u => left; simp [Ce, edgeTentBFun, edgeTentAFun, edgeProfileFun]
  | edge e' u =>
    by_cases he : e' = e
    · subst he
      by_cases hu : u.val ≤ L / 2
      · right
        have hmem : u.val ∈ Set.Icc 0 (L / 2) := ⟨u.property.1.le, hu⟩
        have hAe : edgeTentAFun Γ e' (.edge e' u) = u.val := by
          rw [← Γ.graph.edgeMap_coe_Ioo e' u,
            edgeTentAFun_edgeMap Γ e' ⟨u.property.1.le, u.property.2.le⟩, min_eq_left
                (by linarith [hu])]
        have hFx : (s₀ : ℝ) * edgeTentAFun Γ e' (.edge e' u) +
            ∑ j : Fin m, (Δj j : ℝ) * max (edgeTentAFun Γ e' (.edge e' u) - tj j) 0 =
            h (Γ.graph.edgeMap e' u.val) + (K : ℝ) * Ce (Γ.graph.edgeMap e' u.val) := by
          rw [hAe, ← hform u.val hmem]
        have hCe_eq : Ce (.edge e' u) = Ce (Γ.graph.edgeMap e' u.val) := by
          rw [Γ.graph.edgeMap_coe_Ioo e' u]
        have hbd := abs_le.mp ((hK u.val hmem).trans
          (mul_le_mul_of_nonneg_left (hCe_ge u.val hmem) (Nat.cast_nonneg K)))
        refine ⟨by rw [hFx]; linarith [hbd.1], by rw [hFx, hCe_eq]; push_cast; linarith [hbd.2], ?_⟩
        rw [hFx, hCe_eq]
        simp only [edgeProfileFun, MetricGraph.mkFun_edge, ↓reduceIte, hu, L]; ring
      · left
        push Not at hu
        have hCe0 : Ce (.edge e' u) = 0 := by
          rw [← Γ.graph.edgeMap_coe_Ioo e' u]; exact hCe_zero_right u.val ⟨hu.le, u.property.2.le⟩
        exact ⟨by simp [edgeProfileFun, not_le.mpr hu, L], hCe0⟩
    · left; simp [Ce, edgeTentBFun, edgeTentAFun, edgeProfileFun, he]

private lemma inGen_edge_half_right {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    (hA : ∀ e : BEdge, InGen ψ (edgeTentAFun Γ e))
    (hB' : ∀ e : BEdge, InGen ψ (edgeTentB'Fun Γ e))
    (e : BEdge) {h : Γ.graph.Point → ℝ} (hhPIA : Γ.graph.IsPiecewiseIntegralAffine h)
    (hL0 : h (Γ.graph.edgeMap e (Γ.graph.edgeLen e)) = 0)
    (hmid : h (Γ.graph.edgeMap e (Γ.graph.edgeLen e / 2)) = 0) :
    InGen ψ (edgeProfileFun Γ e (fun t ↦ if Γ.graph.edgeLen e / 2 ≤ t then
      h (Γ.graph.edgeMap e t) else 0)) := by
  classical
  set L := Γ.graph.edgeLen e
  have hL : 0 < L := Γ.graph.edgeLen_pos e
  have hL2 : 0 < L / 2 := half_pos hL
  set Ce' : Γ.graph.Point → ℝ := fun x ↦ edgeTentB'Fun Γ e x - edgeTentAFun Γ e x
  have hCe'_gen : InGen ψ Ce' := inGen_sub (hB' e) (hA e)
  have hCe'_PIA : Γ.graph.IsPiecewiseIntegralAffine Ce' :=
    (isPiecewiseIntegralAffine_edgeTentB'Fun Γ e).sub (isPiecewiseIntegralAffine_edgeTentAFun Γ e)
  have hCe'_val : ∀ t ∈ Set.Icc 0 L,
      Ce' (Γ.graph.edgeMap e t) = min t (2 * (L - t)) - min t (L - t) := fun t ht ↦ by
    dsimp only [Ce']; rw [edgeTentB'Fun_edgeMap Γ e ht, edgeTentAFun_edgeMap Γ e ht]
  have hCe'_ge : ∀ s ∈ Set.Icc 0 (L / 2), min s (L / 2 - s) ≤ Ce' (Γ.graph.edgeMap e (L - s)) := by
    intro s hs
    have hAs : min (L - s) s = s := min_eq_right (by linarith [hs.2])
    rw [hCe'_val (L - s) ⟨by linarith [hs.2], by linarith [hs.1]⟩,
      show L - (L - s) = s by ring, hAs]
    rcases le_total (L - s) (2 * s) with h1 | h1
    · rw [min_eq_left h1]; linarith [min_le_right s (L / 2 - s), hs.2]
    · rw [min_eq_right h1]; linarith [min_le_left s (L / 2 - s)]
  have hCe'_zero_left : ∀ t ∈ Set.Icc 0 (L / 2), Ce' (Γ.graph.edgeMap e t) = 0 := fun t ht ↦ by
    rw [hCe'_val t ⟨ht.1, by linarith [ht.2]⟩,
      min_eq_left (by linarith [ht.1, ht.2]), min_eq_left (by linarith [ht.2]), sub_self]
  obtain ⟨hrev_pa, hrev_int⟩ := isPA_and_intSlope_rev_Icc (hhPIA.1.1 e) (hhPIA.2.1 e)
  have hfR_int : ∀ s ∈ Set.Ico 0 (L / 2),
      MetricGraph.rightSlopeOnIcc 0 (L / 2) (fun u ↦ h (Γ.graph.edgeMap e (L - u))) s ∈
        Set.range ((↑) : ℤ → ℝ) := fun s hs ↦ by
    rw [MetricGraph.rightSlopeOnIcc_mono hrev_pa le_rfl (by linarith) hs.1 hs.2]
    exact hrev_int s ⟨hs.1, by linarith [hs.2]⟩
  obtain ⟨K, hK⟩ := exists_nat_lipschitz_envelope_Icc hL2 (hrev_pa.mono le_rfl (by linarith))
    hfR_int (by rw [sub_zero]; exact hL0) (by rw [show L - L / 2 = L / 2 by ring]; exact hmid)
  have hqPIA : Γ.graph.IsPiecewiseIntegralAffine (fun x ↦ h x + (K : ℝ) * Ce' x) :=
    hhPIA.add (by simpa using hCe'_PIA.zsmul (K : ℤ))
  obtain ⟨hqrev_pa, hqrev_int⟩ := isPA_and_intSlope_rev_Icc (hqPIA.1.1 e) (hqPIA.2.1 e)
  have hq_int : ∀ s ∈ Set.Ico 0 (L / 2),
      MetricGraph.rightSlopeOnIcc 0 (L / 2)
          (fun u ↦ h (Γ.graph.edgeMap e (L - u)) + (K : ℝ) * Ce' (Γ.graph.edgeMap e (L - u))) s ∈
        Set.range ((↑) : ℤ → ℝ) := fun s hs ↦ by
    rw [MetricGraph.rightSlopeOnIcc_mono hqrev_pa le_rfl (by linarith) hs.1 hs.2]
    exact hqrev_int s ⟨hs.1, by linarith [hs.2]⟩
  have hq0 : h (Γ.graph.edgeMap e (L - 0)) + (K : ℝ) * Ce' (Γ.graph.edgeMap e (L - 0)) = 0 := by
    rw [sub_zero, hL0, hCe'_val L ⟨hL.le, le_rfl⟩]; simp [hL.le]
  obtain ⟨s₀, m, tj, Δj, _, hform⟩ := exists_hinge_decomp_Icc hL2
    (hqrev_pa.mono le_rfl (by linarith)) hq_int hq0
  refine inGen_clamp_sub (hA e) hCe'_gen K s₀ tj Δj fun x ↦ ?_
  cases x with
  | vertex v => left; simp [Ce', edgeTentB'Fun, edgeTentAFun, edgeProfileFun]
  | ray r u => left; simp [Ce', edgeTentB'Fun, edgeTentAFun, edgeProfileFun]
  | edge e' u =>
    by_cases he : e' = e
    · subst he
      by_cases hu : L / 2 ≤ u.val
      · right
        set s := L - u.val
        have hs_mem : s ∈ Set.Icc 0 (L / 2) := ⟨by linarith [u.property.2], by linarith⟩
        have hLs : L - s = u.val := by dsimp only [s]; ring
        have hAe : edgeTentAFun Γ e' (.edge e' u) = s := by
          rw [← Γ.graph.edgeMap_coe_Ioo e' u,
            edgeTentAFun_edgeMap Γ e' ⟨u.property.1.le, u.property.2.le⟩, min_eq_right
                (by linarith [hu])]
        have hFx : (s₀ : ℝ) * edgeTentAFun Γ e' (.edge e' u) +
            ∑ j : Fin m, (Δj j : ℝ) * max (edgeTentAFun Γ e' (.edge e' u) - tj j) 0 =
            h (Γ.graph.edgeMap e' u.val) + (K : ℝ) * Ce' (Γ.graph.edgeMap e' u.val) := by
          rw [hAe, ← hform s hs_mem, hLs]
        have hCe_eq : Ce' (.edge e' u) = Ce' (Γ.graph.edgeMap e' u.val) := by
          rw [Γ.graph.edgeMap_coe_Ioo e' u]
        have hbd := abs_le.mp ((hK s hs_mem).trans
          (mul_le_mul_of_nonneg_left (hCe'_ge s hs_mem) (Nat.cast_nonneg K)))
        rw [hLs] at hbd
        refine ⟨by rw [hFx]; linarith [hbd.1], by rw [hFx, hCe_eq]; push_cast; linarith [hbd.2], ?_⟩
        rw [hFx, hCe_eq]
        simp only [edgeProfileFun, MetricGraph.mkFun_edge, ↓reduceIte, hu, L]; ring
      · left
        push Not at hu
        have hCe0 : Ce' (.edge e' u) = 0 := by
          rw [← Γ.graph.edgeMap_coe_Ioo e' u]; exact hCe'_zero_left u.val ⟨u.property.1.le, hu.le⟩
        exact ⟨by simp [edgeProfileFun, not_le.mpr hu, L], hCe0⟩
    · left; simp [Ce', edgeTentB'Fun, edgeTentAFun, edgeProfileFun, he]

private lemma inGen_edge_piece {Γ : TropicalCurve V BEdge Ray} {n : ℕ}
    {ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc}
    (hA : ∀ e : BEdge, InGen ψ (edgeTentAFun Γ e))
    (hB : ∀ e : BEdge, InGen ψ (edgeTentBFun Γ e))
    (hB' : ∀ e : BEdge, InGen ψ (edgeTentB'Fun Γ e))
    {val : Γ.graph.Point → ℝ} (hPIA : Γ.graph.IsPiecewiseIntegralAffine val)
    (hV0 : ∀ v : V, val (.vertex v) = 0) (e : BEdge) :
    InGen ψ (edgeProfileFun Γ e (fun t ↦ val (Γ.graph.edgeMap e t))) := by
  classical
  set L := Γ.graph.edgeLen e
  have hL : 0 < L := Γ.graph.edgeLen_pos e
  have hL2 : 0 < L / 2 := half_pos hL
  set gE := edgeProfileFun Γ e (fun t ↦ val (Γ.graph.edgeMap e t))
  have hgE_PIA : Γ.graph.IsPiecewiseIntegralAffine gE :=
    isPiecewiseIntegralAffine_edgeProfileFun Γ e
      (by rw [Γ.graph.edgeMap_zero]; exact hV0 _)
      (by rw [Γ.graph.edgeMap_edgeLen]; exact hV0 _)
      (hPIA.1.1 e) (hPIA.2.1 e)
  set c := val (Γ.graph.edgeMap e (L / 2))
  obtain ⟨k, hk⟩ := exists_nat_gt (|c| / (L / 2))
  have hkL : |c| ≤ (k : ℝ) * (L / 2) := ((div_lt_iff₀ hL2).mp hk).le
  let w : Γ.graph.Point → ℝ :=
    if 0 ≤ c then fun x ↦ min c ((k : ℝ) * edgeTentAFun Γ e x)
    else fun x ↦ -min (-c) ((k : ℝ) * edgeTentAFun Γ e x)
  have hw_gen : InGen ψ w := by
    dsimp only [w]
    split_ifs
    · exact inGen_min (inGen_const ψ c) (inGen_nsmul k (hA e))
    · exact inGen_neg (inGen_min (inGen_const ψ (-c)) (inGen_nsmul k (hA e)))
  have hAe_mid : edgeTentAFun Γ e (Γ.graph.edgeMap e (L / 2)) = L / 2 := by
    rw [edgeTentAFun_edgeMap Γ e ⟨hL2.le, by linarith⟩, min_eq_left (by linarith)]
  have hw_mid : w (Γ.graph.edgeMap e (L / 2)) = c := by
    dsimp only [w]; split_ifs with hc <;> dsimp only
    · rw [hAe_mid, min_eq_left (by rwa [abs_of_nonneg hc] at hkL)]
    · push Not at hc
      rw [hAe_mid, min_eq_left (by rwa [abs_of_neg hc] at hkL), neg_neg]
  have hw_out : ∀ x : Γ.graph.Point, edgeTentAFun Γ e x = 0 → w x = 0 := fun x hx ↦ by
    dsimp only [w]; split_ifs with hc <;> dsimp only
    · rw [hx, mul_zero, min_eq_right hc]
    · push Not at hc
      rw [hx, mul_zero, min_eq_right (neg_nonneg.mpr hc.le), neg_zero]
  set h : Γ.graph.Point → ℝ := fun x ↦ gE x - w x
  have hh_PIA : Γ.graph.IsPiecewiseIntegralAffine h := hgE_PIA.sub hw_gen.1
  have hh0 : h (Γ.graph.edgeMap e 0) = 0 := by
    dsimp only [h, gE, edgeProfileFun]
    rw [Γ.graph.edgeMap_zero, MetricGraph.mkFun_vertex,
      hw_out (.vertex (Γ.graph.src e)) (by simp [edgeTentAFun, edgeProfileFun]), sub_zero]
  have hhL : h (Γ.graph.edgeMap e L) = 0 := by
    dsimp only [h, gE, edgeProfileFun]
    rw [Γ.graph.edgeMap_edgeLen, MetricGraph.mkFun_vertex,
      hw_out (.vertex (Γ.graph.tgt e)) (by simp [edgeTentAFun, edgeProfileFun]), sub_zero]
  have hhmid : h (Γ.graph.edgeMap e (L / 2)) = 0 := by
    have hgE_mid : gE (Γ.graph.edgeMap e (L / 2)) = c := by
      dsimp only [gE, edgeProfileFun]
      rw [Γ.graph.mkFun_edgeMap _ _ _ e
        (by simp [Γ.graph.edgeMap_zero, hV0]) (by simp [Γ.graph.edgeMap_edgeLen, hV0])
        ⟨hL2.le, by linarith⟩]
      simp [c]
    dsimp only [h]; rw [hgE_mid, hw_mid, sub_self]
  have hh_gen : InGen ψ h := by
    refine inGen_congr
      (inGen_add (inGen_edge_half_left hA hB e hh_PIA hh0 hhmid)
        (inGen_edge_half_right hA hB' e hh_PIA hhL hhmid)) fun x ↦ ?_
    cases x with
    | vertex v =>
      simp [h, gE, edgeProfileFun, hw_out (.vertex v) (by simp [edgeTentAFun, edgeProfileFun])]
    | ray r u =>
      simp [h, gE, edgeProfileFun, hw_out (.ray r u) (by simp [edgeTentAFun, edgeProfileFun])]
    | edge e' u =>
      by_cases he : e' = e
      · subst he
        simp only [edgeProfileFun, MetricGraph.mkFun_edge, ↓reduceIte]
        rcases lt_trichotomy u.val (Γ.graph.edgeLen e' / 2) with hlt | heq | hgt
        · simp [hlt.le, not_le.mpr hlt, Γ.graph.edgeMap_coe_Ioo e' u]
        · have hu_eq : h (.edge e' u) = 0 := by
            rw [← Γ.graph.edgeMap_coe_Ioo e' u, heq]; exact hhmid
          simp only [heq, le_refl, ↓reduceIte, hu_eq]
          change h (Γ.graph.edgeMap e' (L / 2)) + h (Γ.graph.edgeMap e' (L / 2)) = 0
          rw [hhmid, add_zero]
        · simp [not_le.mpr hgt, hgt.le, Γ.graph.edgeMap_coe_Ioo e' u]
      · simp [h, gE, edgeProfileFun, he,
          hw_out (.edge e' u) (by simp [edgeTentAFun, edgeProfileFun, he])]
  exact inGen_congr (inGen_add hh_gen hw_gen) fun x ↦ by dsimp only [h]; ring

/-! ### 7. Main Finite Generation Theorem -/

/-- Finite generation of the rational function semifield of a tropical curve: for every tropical
curve `Γ`, there exist finitely many nonzero rational functions `f : Fin n → Γ.RatFunc` and a
surjective `MaxTropical (WithBot ℝ)`-algebra homomorphism
`ψ : Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc` sending each coordinate
`X i` to `f i`. -/
theorem exists_finite_generators (Γ : TropicalCurve V BEdge Ray) :
    ∃ (n : ℕ) (f : Fin n → Γ.RatFunc),
      (∀ i, f i ≠ 0) ∧
        ∃ ψ : _root_.Tropical.RatFunc (Fin n) →ₐ[MaxTropical (WithBot ℝ)] Γ.RatFunc,
          (∀ i, ψ (_root_.Tropical.RatFunc.X i) = f i) ∧ Function.Surjective ψ := by
  classical
  -- Step 1: Assemble the finite family of vertex tents, ray coordinates, and three tents per edge.
  have := Γ.finiteV; have := Γ.finiteBEdge; have := Γ.finiteRay
  cases nonempty_fintype V; cases nonempty_fintype BEdge; cases nonempty_fintype Ray
  obtain ⟨ℓ₀, hℓ₀_pos, hℓ₀⟩ := Fact.out (p := Γ.graph.HasPosInfEdgeLen)
  let ε : ℝ := ℓ₀ / 4
  have hε_pos : 0 < ε := by positivity
  let GenIdx := V ⊕ Ray ⊕ BEdge ⊕ BEdge ⊕ BEdge
  obtain ⟨n, ⟨eIdx⟩⟩ := Finite.exists_equiv_fin GenIdx
  let genOfIdx : GenIdx → Γ.RatFunc
    | .inl v => .finite (vertexTentFun Γ ε v) (isPiecewiseIntegralAffine_vertexTentFun Γ ε v)
    | .inr (.inl r) => .finite (rayCoordFun Γ r) (isPiecewiseIntegralAffine_rayCoordFun Γ r)
    | .inr (.inr (.inl e)) =>
      .finite (edgeTentAFun Γ e) (isPiecewiseIntegralAffine_edgeTentAFun Γ e)
    | .inr (.inr (.inr (.inl e))) =>
      .finite (edgeTentBFun Γ e) (isPiecewiseIntegralAffine_edgeTentBFun Γ e)
    | .inr (.inr (.inr (.inr e))) =>
      .finite (edgeTentB'Fun Γ e) (isPiecewiseIntegralAffine_edgeTentB'Fun Γ e)
  let f : Fin n → Γ.RatFunc := fun i ↦ genOfIdx (eIdx.symm i)
  have hf : ∀ i, f i ≠ 0 := fun i h0 ↦ by
    rw [zero_eq_bot] at h0
    dsimp only [f] at h0
    rcases hidx : eIdx.symm i with v | (r | (e | (e | e))) <;>
      · rw [hidx] at h0; cases h0
  let ψ := evalHomOfFin Γ f hf
  have hψ_mem : ∀ idx : GenIdx, genOfIdx idx ∈ Set.range ψ := fun idx ↦
    ⟨_root_.Tropical.RatFunc.X (eIdx idx), by simp [ψ, f]⟩
  have hV_gen : ∀ v : V, InGen ψ (vertexTentFun Γ ε v) := fun v ↦ ⟨_, hψ_mem (.inl v)⟩
  have hR_gen : ∀ r : Ray, InGen ψ (rayCoordFun Γ r) := fun r ↦ ⟨_, hψ_mem (.inr (.inl r))⟩
  have hA_gen : ∀ e : BEdge, InGen ψ (edgeTentAFun Γ e) := fun e ↦
    ⟨_, hψ_mem (.inr (.inr (.inl e)))⟩
  have hB_gen : ∀ e : BEdge, InGen ψ (edgeTentBFun Γ e) := fun e ↦
    ⟨_, hψ_mem (.inr (.inr (.inr (.inl e))))⟩
  have hB'_gen : ∀ e : BEdge, InGen ψ (edgeTentB'Fun Γ e) := fun e ↦
    ⟨_, hψ_mem (.inr (.inr (.inr (.inr e))))⟩
  -- Step 2: Prove surjectivity of `ψ`; the zero function `.bot` is hit by `0`.
  refine ⟨n, f, hf, ψ, fun i ↦ evalHomOfFin_X Γ f hf i, fun g ↦ ?_⟩
  cases g with
  | bot => exact ⟨0, map_zero ψ⟩
  | finite val hPIA =>
    suffices hgen : InGen ψ val by obtain ⟨_, p, hp⟩ := hgen; exact ⟨p, hp⟩
    -- Step 3: Shift `val` to be nonnegative on vertices and cancel vertex values with vertex tents.
    obtain ⟨v₀⟩ : Nonempty V := Γ.isConnected.1
    have hneV : (Finset.univ : Finset V).Nonempty := ⟨v₀, Finset.mem_univ v₀⟩
    let M : ℝ := -(Finset.univ.inf' hneV fun v ↦ val (.vertex v))
    let val₀ : Γ.graph.Point → ℝ := fun x ↦ val x + M
    have hval₀_nonneg : ∀ v : V, 0 ≤ val₀ (.vertex v) := fun v ↦ by
      dsimp only [val₀, M]
      linarith [Finset.inf'_le (fun w : V ↦ val (.vertex w)) (Finset.mem_univ v)]
    have hkv : ∀ v : V, ∃ k : ℕ, val₀ (.vertex v) ≤ (k : ℝ) * ε := fun v ↦ by
      obtain ⟨k, hk⟩ := exists_nat_gt (val₀ (.vertex v) / ε)
      exact ⟨k, ((div_lt_iff₀ hε_pos).mp hk).le⟩
    choose kv hkv using hkv
    let hv : V → Γ.graph.Point → ℝ := fun v x ↦
      min (val₀ (.vertex v)) ((kv v : ℝ) * vertexTentFun Γ ε v x)
    have hsumV_gen : InGen ψ (fun x ↦ ∑ v : V, hv v x) :=
      inGen_finset_sum Finset.univ hv fun v _ ↦
        inGen_min (inGen_const ψ (val₀ (.vertex v))) (inGen_nsmul (kv v) (hV_gen v))
    have hhv_self : ∀ v : V, hv v (.vertex v) = val₀ (.vertex v) := fun v ↦ by
      dsimp only [hv, vertexTentFun]
      rw [dist_self, sub_zero, max_eq_right hε_pos.le, min_eq_left (hkv v)]
    have hhv_ne : ∀ v w : V, v ≠ w → hv v (.vertex w) = 0 := fun v w hvw ↦ by
      dsimp only [hv, vertexTentFun]
      have hd : ℓ₀ ≤ dist (MetricGraph.Point.vertex v : Γ.graph.Point) (.vertex w) :=
        Γ.graph.le_dist_vertex_of_ne hℓ₀_pos hℓ₀ hvw
      rw [max_eq_left (by dsimp only [ε]; linarith), mul_zero, min_eq_right (hval₀_nonneg v)]
    let val₁ : Γ.graph.Point → ℝ := fun x ↦ val₀ x - ∑ v : V, hv v x
    have hval₁_PIA : Γ.graph.IsPiecewiseIntegralAffine val₁ :=
      (hPIA.add (isPiecewiseIntegralAffine_const Γ.graph M)).sub hsumV_gen.1
    have hval₁_V0 : ∀ w : V, val₁ (.vertex w) = 0 := fun w ↦ by
      dsimp only [val₁]
      rw [Finset.sum_eq_single w (fun v _ hvw ↦ hhv_ne v w hvw)
        (fun hw ↦ absurd (Finset.mem_univ w) hw), hhv_self w, sub_self]
    -- Step 4: Decompose `val₁` into open-ray and open-edge pieces, then restore vertex/shift terms.
    have hR_sum : InGen ψ (fun x ↦ ∑ r : Ray,
        Γ.graph.mkFun (fun _ ↦ 0) (fun _ _ ↦ 0)
          (fun r' t ↦ if r' = r then val₁ (Γ.graph.rayMap r t) else 0) x) :=
      inGen_finset_sum Finset.univ _ fun r _ ↦ inGen_ray_piece hR_gen hval₁_PIA hval₁_V0 r
    have hE_sum : InGen ψ (fun x ↦ ∑ e : BEdge,
        edgeProfileFun Γ e (fun t ↦ val₁ (Γ.graph.edgeMap e t)) x) :=
      inGen_finset_sum Finset.univ _ fun e _ ↦
        inGen_edge_piece hA_gen hB_gen hB'_gen hval₁_PIA hval₁_V0 e
    have hval₁_gen : InGen ψ val₁ := by
      refine inGen_congr (inGen_add hR_sum hE_sum) fun x ↦ ?_
      cases x with
      | vertex v => simp [hval₁_V0 v, edgeProfileFun]
      | edge e u =>
        have h1 : (∑ _r : Ray, (0 : ℝ)) = 0 := by simp
        simp only [MetricGraph.mkFun_edge, h1, zero_add, edgeProfileFun]
        rw [Finset.sum_eq_single e (fun e' _ he' ↦ by simp [he'.symm])
          (fun he ↦ absurd (Finset.mem_univ e) he)]
        simp [Γ.graph.edgeMap_coe_Ioo e u]
      | ray r u =>
        have h1 : (∑ _e : BEdge, (0 : ℝ)) = 0 := by simp
        simp only [edgeProfileFun, MetricGraph.mkFun_ray, h1, add_zero]
        rw [Finset.sum_eq_single r (fun r' _ hr' ↦ by simp [hr'.symm])
          (fun hr ↦ absurd (Finset.mem_univ r) hr)]
        simp [Γ.graph.rayMap_coe_Ioi r u]
    have hval₀_gen : InGen ψ val₀ :=
      inGen_congr (inGen_add hval₁_gen hsumV_gen) fun x ↦ by dsimp only [val₁]; ring
    exact inGen_congr (inGen_sub hval₀_gen (inGen_const ψ M)) fun x ↦ by dsimp only [val₀]; ring

end PaperLib.AlgebraicGeometry.Tropical.TropicalCurve.RatFunc
