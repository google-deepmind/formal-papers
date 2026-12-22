/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Geometry.ComplexGeometricAnalysis.OrbifoldFrame

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Single-Line Vanishing-Order Filtrations on `symCotangent N` and Their Euler Characteristics

Defines the compatible vanishing-order filtrations `frameSubmodule F N e ⊆ symCotangent N` on
the graded module representing `(Sym^N Ω¹_{ℙ²})(3N)`, proves the `c = 0` divisibility
criterion, frame-independence for antitone exponent profiles, and the single-step Čech short
exact sequence via a universal coordinate-chart lift. Establishes finite Čech cohomology and
the exact Euler characteristic formula for any compatible profile, and specializes to the
intrinsic single-line orbifold filtration `lineFiltrationSubmodule ha N p d` with rational-weight
exponents `c_a = ⌈p(N - a) / d⌉` (`0 < d`, `p ≤ d`).

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `PaperLib.Geometry.ComplexGeometricAnalysis.IsCompatExp`
* `PaperLib.Geometry.ComplexGeometricAnalysis.frameSubmodule`
* `PaperLib.Geometry.ComplexGeometricAnalysis.mem_frameSubmodule_iff_cZero`
* `PaperLib.Geometry.ComplexGeometricAnalysis.frameSubmodule_eq_of_antitone`
* `PaperLib.Geometry.ComplexGeometricAnalysis.isFiniteCohomology_frameSubmodule`
* `PaperLib.Geometry.ComplexGeometricAnalysis.isFiniteCohomology_frameQuot`
* `PaperLib.Geometry.ComplexGeometricAnalysis.eulerChar_frameQuot`
* `PaperLib.Geometry.ComplexGeometricAnalysis.orbifoldExp`
* `PaperLib.Geometry.ComplexGeometricAnalysis.lineFiltrationSubmodule`
* `PaperLib.Geometry.ComplexGeometricAnalysis.lineFiltrationQuot`
* `PaperLib.Geometry.ComplexGeometricAnalysis.isFiniteCohomology_lineFiltrationSubmodule`
* `PaperLib.Geometry.ComplexGeometricAnalysis.isFiniteCohomology_lineFiltrationQuot`
* `PaperLib.Geometry.ComplexGeometricAnalysis.eulerChar_lineFiltrationQuot`

## References

* A. Langer, *Logarithmic orbifold Euler numbers of surfaces with applications*,
  Proc. London Math. Soc. 86 (2003), 358–396.
* Y. Miyaoka, *The maximal number of quotient singularities on surfaces with given numerical
  invariants*, Math. Ann. 268 (1984), 159–171.
-/

public section

namespace PaperLib.Geometry.ComplexGeometricAnalysis

open Projectivization

/-! ### Compatible vanishing-order filtrations, `c = 0` criterion, and intrinsicness -/

/-- Compatibility condition `e_a ≤ e_{a + 1} + 1` on a vanishing-order profile along a line. -/
@[expose] def IsCompatExp (N : ℕ) (e : Fin (N + 1) → ℕ) : Prop :=
  ∀ a : Fin N, e a.castSucc ≤ e a.succ + 1

/-- Definitional unfolding of `IsCompatExp`. -/
theorem isCompatExp_def (N : ℕ) (e : Fin (N + 1) → ℕ) :
    IsCompatExp N e ↔ ∀ a : Fin N, e a.castSucc ≤ e a.succ + 1 := Iff.rfl

/-- The graded submodule `M(e) ⊆ symCotangent N` cut out by `L₀^{e_a} ∣ g_{a, b, c}` in frame
`F`. -/
@[expose] noncomputable def frameSubmodule {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) : GradedP2Submodule (symCotangent N) where
  sub k :=
    { carrier := { f | ∀ idx : TriIndex N,
        F.form 0 ^ (e ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩) ∣
          frameCoeffOf F f idx },
      zero_mem' := fun idx ↦ by rw [frameCoeffOf_zero]; exact dvd_zero _,
      add_mem' := fun hf hg idx ↦ by rw [frameCoeffOf_add]; exact dvd_add (hf idx) (hg idx),
      smul_mem' := fun c f hf idx ↦ by
        rw [frameCoeffOf_smul]
        rcases hf idx with ⟨q, hq⟩
        exact ⟨c • q, by rw [hq, mul_smul_comm]⟩ }
  act_mem j k f hf idx := by
    rw [frameCoeffOf_act]
    exact dvd_mul_of_dvd_right (hf idx) _

/-- Under compatibility `e_a ≤ e_{a + 1} + 1`, membership in `frameSubmodule F N e` is equivalent
to divisibility on the `c = 0` components `g_{a, N - a, 0}` alone. -/
theorem mem_frameSubmodule_iff_cZero {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e) (k : ℤ) (f : (symCotangent N).piece k) :
    f ∈ (frameSubmodule F N e).sub k ↔
      ∀ u : Fin (N + 1),
        F.form 0 ^ (e u) ∣ frameCoeffOf F f (mkTri N u.val (N - u.val) (by omega)) := by
  constructor
  · intro hf u
    have hfin : (⟨triA (mkTri N u.val (N - u.val) (by omega)),
        by rw [triA_mkTri]; omega⟩ : Fin (N + 1)) = u :=
      Fin.ext (triA_mkTri N u.val (N - u.val) (by omega))
    simpa only [hfin] using hf (mkTri N u.val (N - u.val) (by omega))
  · intro h0
    have hind : ∀ (c u v : ℕ) (h : u + v + c = N),
        F.form 0 ^ (e ⟨u, by omega⟩) ∣ frameCoeffOf F f (mkTri N u v (by omega)) := by
      intro c
      induction c with
      | zero =>
        intro u v h
        have hv : v = N - u := by omega
        subst hv
        exact h0 ⟨u, by omega⟩
      | succ c ih =>
        intro u v h
        rw [form0_pow_dvd_iff]
        have heul := congrArg (linearSubst F.B) (frameCoeffOf_euler F f u v c (by omega))
        simp only [map_add, map_mul, map_zero, linearSubst_B_form] at heul
        have h1 : MvPolynomial.X 0 ^ (e ⟨u + 1, by omega⟩) ∣
            linearSubst F.B (frameCoeffOf F f (mkTri N (u + 1) v (by omega))) :=
          (form0_pow_dvd_iff F _ _).mp (ih (u + 1) v (by omega))
        have h2 : MvPolynomial.X 0 ^ (e ⟨u, by omega⟩) ∣
            linearSubst F.B (frameCoeffOf F f (mkTri N u (v + 1) (by omega))) :=
          (form0_pow_dvd_iff F _ _).mp (ih u (v + 1) (by omega))
        have hcomp : e ⟨u, by omega⟩ ≤ e ⟨u + 1, by omega⟩ + 1 := he ⟨u, by omega⟩
        have hterm1 : MvPolynomial.X 0 ^ (e ⟨u, by omega⟩) ∣
            MvPolynomial.X 0 *
              linearSubst F.B (frameCoeffOf F f (mkTri N (u + 1) v (by omega))) := by
          refine dvd_trans (pow_dvd_pow _ hcomp) ?_
          rw [pow_succ']
          exact mul_dvd_mul_left _ h1
        have hterm2 : MvPolynomial.X 0 ^ (e ⟨u, by omega⟩) ∣
            MvPolynomial.X 1 *
              linearSubst F.B (frameCoeffOf F f (mkTri N u (v + 1) (by omega))) :=
          dvd_mul_of_dvd_right h2 _
        have hterm3 : MvPolynomial.X 0 ^ (e ⟨u, by omega⟩) ∣
            MvPolynomial.X 2 *
              linearSubst F.B (frameCoeffOf F f (mkTri N u v (by omega))) := by
          have heq : MvPolynomial.X 2 *
              linearSubst F.B (frameCoeffOf F f (mkTri N u v (by omega))) =
              -(MvPolynomial.X 0 *
                linearSubst F.B (frameCoeffOf F f (mkTri N (u + 1) v (by omega))) +
                MvPolynomial.X 1 *
                linearSubst F.B (frameCoeffOf F f (mkTri N u (v + 1) (by omega)))) := by
            linear_combination heul
          rw [heq]
          exact dvd_neg.mpr (dvd_add hterm1 hterm2)
        exact X_pow_dvd_of_mul_X (by decide : (0 : Fin 3) ≠ 2) hterm3
    intro idx
    have := hind (triC idx) (triA idx) (triB idx) (triA_add_triB_add_triC idx)
    rwa [mkTri_triA_triB] at this

private lemma gradedP2Submodule_eq {M : GradedP2Module} {N₁ N₂ : GradedP2Submodule M}
    (h : ∀ k, N₁.sub k = N₂.sub k) : N₁ = N₂ := by
  cases N₁; cases N₂; simp only [GradedP2Submodule.mk.injEq]; exact funext h

/-- Intrinsicness: for any antitone exponent vector `e`, `frameSubmodule F N e` depends only on
the first linear form `a` and is independent of the choice of completing linear frame `F`. -/
theorem frameSubmodule_eq_of_antitone {a : Fin 3 → ℂ} (F₁ F₂ : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (he : Antitone e) :
    frameSubmodule F₁ N e = frameSubmodule F₂ N e := by
  have hle : ∀ (G₁ G₂ : LinearFrame a) (k : ℤ) (f : (symCotangent N).piece k),
      f ∈ (frameSubmodule G₁ N e).sub k → f ∈ (frameSubmodule G₂ N e).sub k := by
    intro G₁ G₂ k f hf idx
    let C : Matrix (Fin 3) (Fin 3) ℂ := G₁.M * G₂.B
    have hC0 : ∀ j : Fin 3, C 0 j = if j = 0 then 1 else 0 := fun j ↦ by
      have hmb := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X 0 j) G₂.mul_MB
      simp only [C, Matrix.mul_apply, Fin.sum_univ_three, G₁.row0]
      simp only [Matrix.mul_apply, Fin.sum_univ_three, G₂.row0, Matrix.one_apply] at hmb
      by_cases hj : j = 0
      · subst hj; simpa using hmb
      · have h0j : (0 : Fin 3) ≠ j := Ne.symm hj
        simpa [hj, h0j] using hmb
    have hC_X0 : linearSubst C (MvPolynomial.X 0) = MvPolynomial.X 0 := by
      simp [linearSubst_X, linearFormPoly_def, hC0]
    have hQ : symSubst G₂.B (toSymPolyOf f.val) =
        symSubst C (symSubst G₁.B (toSymPolyOf f.val)) := by
      rw [symSubst_comp]
      have hmul : G₁.B * C = G₂.B := by
        dsimp only [C]
        rw [← Matrix.mul_assoc, G₁.mul_BM, Matrix.one_mul]
      rw [hmul]
    rw [frameCoeffOf_def, symCoeffOf_def, hQ, symSubst_coeff]
    have hsm : G₂.form 0 ^ (e ⟨triA idx,
        by have := triA_add_triB_add_triC idx; omega⟩) ∣
        ∑ u ∈ (symSubst G₁.B (toSymPolyOf f.val)).support,
          ((linearSubst C (MvPolynomial.monomial u 1)).coeff (triExp N idx)) •
            (symSubst G₁.B (toSymPolyOf f.val)).coeff u := by
      refine Finset.dvd_sum fun u hu ↦ ?_
      by_cases hcz : (linearSubst C (MvPolynomial.monomial u 1)).coeff (triExp N idx) = 0
      · rw [hcz, zero_smul]; exact dvd_zero _
      · have hu_deg : u 0 + u 1 + u 2 = N := by
          have := symSubst_isHomogeneous G₁.B (toSymPolyOf_isHomogeneous f.val)
            (MvPolynomial.mem_support_iff.mp hu)
          rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_three]
            at this
          simp only [Pi.one_apply, smul_eq_mul, mul_one] at this
          exact this
        have hX0_dvd : MvPolynomial.X 0 ^ u 0 ∣ linearSubst C (MvPolynomial.monomial u 1) := by
          rw [MvPolynomial.monomial_eq, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
            Fin.prod_univ_three, map_one, one_mul, map_mul, map_mul, map_pow, hC_X0]
          exact dvd_mul_of_dvd_left (dvd_mul_right _ _) _
        have hu0_le : u 0 ≤ triA idx := by
          have := (X_pow_dvd_iff 0 (u 0) _).mp hX0_dvd (triExp N idx)
            (MvPolynomial.mem_support_iff.mpr hcz)
          exact this
        let idxu : TriIndex N := mkTri N (u 0) (u 1) (by omega)
        have htriu : triExp N idxu = u := by
          ext t; fin_cases t
          · rfl
          · rfl
          · change N - u 0 - u 1 = u 2; omega
        have hdiv_u : G₁.form 0 ^ (e ⟨u 0, by omega⟩) ∣
            (symSubst G₁.B (toSymPolyOf f.val)).coeff u := by
          have hfu := hf idxu
          rw [frameCoeffOf_def, symCoeffOf_def, htriu] at hfu
          have hne : (triMultinom N idxu : ℂ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (triMultinom_pos _ _).ne'
          rcases hfu with ⟨q, hq⟩
          refine ⟨(triMultinom N idxu : ℂ) • q, ?_⟩
          have := congrArg ((triMultinom N idxu : ℂ) • ·) hq
          rw [smul_smul, mul_inv_cancel₀ hne, one_smul, ← mul_smul_comm] at this
          have hfin : (⟨triA idxu, by have := triA_add_triB_add_triC idxu; omega⟩ :
              Fin (N + 1)) = ⟨u 0, by omega⟩ :=
            Fin.ext (triA_mkTri N (u 0) (u 1) (by omega))
          simpa only [hfin] using this
        have hform_eq : G₂.form 0 = G₁.form 0 := by simp
        have hexp_le : e ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ ≤
            e ⟨u 0, by omega⟩ :=
          he (Fin.mk_le_mk.mpr hu0_le)
        rw [hform_eq]
        rcases dvd_trans (pow_dvd_pow _ hexp_le) hdiv_u with ⟨q, hq⟩
        exact ⟨((linearSubst C (MvPolynomial.monomial u 1)).coeff (triExp N idx)) • q, by
          rw [hq, mul_smul_comm]⟩
    rcases hsm with ⟨q, hq⟩
    exact ⟨((triMultinom N idx : ℂ)⁻¹) • q, by rw [hq, mul_smul_comm]⟩
  exact gradedP2Submodule_eq fun k ↦
    Submodule.ext fun f ↦ ⟨hle F₁ F₂ k f, hle F₂ F₁ k f⟩

/-! ### Single-step Čech short exact sequence and Euler characteristic -/

private lemma linearFrame_ne_zero {a : Fin 3 → ℂ} (F : LinearFrame a) : a ≠ 0 := by
  intro ha
  have h1 := congrArg (fun X : Matrix (Fin 3) (Fin 3) ℂ ↦ X 0 0) F.mul_MB
  simp only [Matrix.mul_apply, Fin.sum_univ_three, F.row0, ha, Pi.zero_apply, zero_mul,
    add_zero, Matrix.one_apply_eq] at h1
  exact one_ne_zero h1.symm

private lemma frameCoeff_dvd_X0 {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1)) (k : ℤ)
    (f : (frameSubmodule F N e).toModule.piece k) (b : ℕ) (hb : a₀.val + b ≤ N) :
    MvPolynomial.X 0 ^ (e a₀) ∣
      linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val b hb)) := by
  have hfin : (⟨triA (mkTri N a₀.val b hb),
      by rw [triA_mkTri]; omega⟩ : Fin (N + 1)) = a₀ :=
    Fin.ext (triA_mkTri N a₀.val b hb)
  simpa only [hfin] using (form0_pow_dvd_iff F _ _).mp (f.property (mkTri N a₀.val b hb))

private lemma divXPow_add {j : Fin 3} {m : ℕ} {p q : Poly3}
    (hp : MvPolynomial.X j ^ m ∣ p) (hq : MvPolynomial.X j ^ m ∣ q) :
    divXPow j m (p + q) = divXPow j m p + divXPow j m q :=
  mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero j)) (by
    rw [mul_add, X_pow_mul_divXPow (dvd_add hp hq), X_pow_mul_divXPow hp, X_pow_mul_divXPow hq])

private lemma divXPow_smul {j : Fin 3} {m : ℕ} (c : ℂ) {p : Poly3}
    (hp : MvPolynomial.X j ^ m ∣ p) :
    divXPow j m (c • p) = c • divXPow j m p :=
  mul_left_cancel₀ (pow_ne_zero m (MvPolynomial.X_ne_zero j)) (by
    have hc : MvPolynomial.X j ^ m ∣ c • p := by
      rcases hp with ⟨q, hq⟩; exact ⟨c • q, by rw [hq, mul_smul_comm]⟩
    rw [X_pow_mul_divXPow hc, mul_smul_comm, X_pow_mul_divXPow hp])

private noncomputable def stepExtract {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1)) (k : ℤ)
    (f : (frameSubmodule F N e).toModule.piece k) : Poly3 :=
  linearSubst F.M (divXPow 2 (N - a₀.val)
    (evalX0Zero (divXPow 0 (e a₀)
      (linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))))))

private lemma stepExtract_h_chain {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) (k : ℤ)
    (f : (frameSubmodule F N e).toModule.piece k) :
    let htilde : ∀ b : ℕ, b ≤ N - a₀.val → Poly3 := fun b hb ↦
      evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val b (by omega)))))
    (∀ b (hb : b < N - a₀.val),
      MvPolynomial.X 1 * htilde (b + 1) (by omega) +
      MvPolynomial.X 2 * htilde b (by omega) = 0) ∧
    (∀ b (hb : b ≤ N - a₀.val), MvPolynomial.X 2 ^ b ∣ htilde b hb) ∧
    (∀ b (hb : b ≤ N - a₀.val),
      htilde b hb = (-1 : ℂ) ^ (N - a₀.val - b) •
        (MvPolynomial.X 2 ^ b * MvPolynomial.X 1 ^ (N - a₀.val - b) *
          divXPow 2 (N - a₀.val) (htilde (N - a₀.val) le_rfl))) := by
  intro htilde
  have hrel : ∀ b (hb : b < N - a₀.val),
      MvPolynomial.X 1 * htilde (b + 1) (by omega) +
      MvPolynomial.X 2 * htilde b (by omega) = 0 := by
    intro b hb
    have ha0_lt : a₀.val < N := by omega
    have he_le : e a₀ ≤ e ⟨a₀.val + 1, by omega⟩ := ha₀ ha0_lt
    have heul := congrArg (linearSubst F.B)
      (frameCoeffOf_euler F f.val a₀.val b (N - a₀.val - b - 1) (by omega))
    simp only [map_add, map_mul, map_zero, linearSubst_B_form] at heul
    have hd1 : MvPolynomial.X 0 ^ (e a₀) ∣
        linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (b + 1) (by omega))) :=
      (form0_pow_dvd_iff F _ _).mp (f.property (mkTri N a₀.val (b + 1) (by omega)))
    have hd2 : MvPolynomial.X 0 ^ (e a₀) ∣
        linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val b (by omega))) :=
      (form0_pow_dvd_iff F _ _).mp (f.property (mkTri N a₀.val b (by omega)))
    have hd0 : MvPolynomial.X 0 ^ (e a₀) ∣
        linearSubst F.B (frameCoeffOf F f.val (mkTri N (a₀.val + 1) b (by omega))) :=
      dvd_trans (pow_dvd_pow _ he_le)
        ((form0_pow_dvd_iff F _ _).mp (f.property (mkTri N (a₀.val + 1) b (by omega))))
    set q0 := divXPow 0 (e a₀)
      (linearSubst F.B (frameCoeffOf F f.val (mkTri N (a₀.val + 1) b (by omega))))
    set q1 := divXPow 0 (e a₀)
      (linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (b + 1) (by omega))))
    set q2 := divXPow 0 (e a₀)
      (linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val b (by omega))))
    have hmul : MvPolynomial.X 0 ^ (e a₀) *
        (MvPolynomial.X 0 * q0 + MvPolynomial.X 1 * q1 + MvPolynomial.X 2 * q2) = 0 := by
      have hq0 : MvPolynomial.X 0 ^ (e a₀) * q0 =
          linearSubst F.B (frameCoeffOf F f.val (mkTri N (a₀.val + 1) b (by omega))) :=
        X_pow_mul_divXPow hd0
      have hq1 : MvPolynomial.X 0 ^ (e a₀) * q1 =
          linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (b + 1) (by omega))) :=
        X_pow_mul_divXPow hd1
      have hq2 : MvPolynomial.X 0 ^ (e a₀) * q2 =
          linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val b (by omega))) :=
        X_pow_mul_divXPow hd2
      linear_combination heul + MvPolynomial.X 0 * hq0 + MvPolynomial.X 1 * hq1 +
        MvPolynomial.X 2 * hq2
    have hsum0 : MvPolynomial.X 0 * q0 + MvPolynomial.X 1 * q1 + MvPolynomial.X 2 * q2 = 0 :=
      (mul_eq_zero.mp hmul).resolve_left (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
    have hev := congrArg evalX0Zero hsum0
    simp only [map_add, map_mul, map_zero, evalX0Zero_X0, evalX0Zero_X1, evalX0Zero_X2,
      zero_mul, zero_add] at hev
    exact hev
  have hdvd : ∀ b (hb : b ≤ N - a₀.val), MvPolynomial.X 2 ^ b ∣ htilde b hb := by
    intro b
    induction b with
    | zero => intro _; rw [pow_zero]; exact one_dvd _
    | succ b ih =>
      intro hb
      rw [X_pow_dvd_iff]
      intro u hu
      have hne : (MvPolynomial.X 1 * htilde (b + 1) hb).coeff (u + Finsupp.single 1 1) ≠ 0 := by
        rw [MvPolynomial.coeff_X_mul']
        have hmem : (1 : Fin 3) ∈ (u + Finsupp.single 1 1).support := by
          rw [Finsupp.mem_support_iff]; simp
        simp only [hmem, ↓reduceIte]
        have hsub : u + Finsupp.single 1 1 - Finsupp.single 1 1 = u := by
          ext t; simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply]
          split_ifs <;> omega
        rw [hsub]; exact MvPolynomial.mem_support_iff.mp hu
      have heq : MvPolynomial.X 1 * htilde (b + 1) hb =
          -(MvPolynomial.X 2 * htilde b (by omega)) := by linear_combination hrel b (by omega)
      rw [heq, AddMonoidAlgebra.coeff_neg, neg_apply, neg_ne_zero,
        MvPolynomial.coeff_X_mul'] at hne
      by_cases h2 : (2 : Fin 3) ∈ (u + Finsupp.single 1 1).support
      · simp only [h2, ↓reduceIte] at hne
        have hu2 : 1 ≤ u 2 := by
          have h2' := Finsupp.mem_support_iff.mp h2
          simp only [add_apply, Finsupp.single_apply, Fin.reduceEq, ↓reduceIte,
            add_zero] at h2'
          omega
        have hle := (X_pow_dvd_iff 2 b _).mp (ih (by omega)) _
          (MvPolynomial.mem_support_iff.mpr hne)
        simp only [Finsupp.tsub_apply, add_apply, Finsupp.single_apply, Fin.reduceEq,
          ↓reduceIte, add_zero] at hle
        omega
      · simp only [h2, ↓reduceIte] at hne; exact absurd rfl hne
  have hform : ∀ b (hb : b ≤ N - a₀.val),
      htilde b hb = (-1 : ℂ) ^ (N - a₀.val - b) •
        (MvPolynomial.X 2 ^ b * MvPolynomial.X 1 ^ (N - a₀.val - b) *
          divXPow 2 (N - a₀.val) (htilde (N - a₀.val) le_rfl)) := by
    have hdesc : ∀ d (hd : d ≤ N - a₀.val),
        htilde (N - a₀.val - d) (by omega) = (-1 : ℂ) ^ d •
          (MvPolynomial.X 2 ^ (N - a₀.val - d) * MvPolynomial.X 1 ^ d *
            divXPow 2 (N - a₀.val) (htilde (N - a₀.val) le_rfl)) := by
      intro d
      induction d with
      | zero =>
        intro _
        simp only [Nat.sub_zero, pow_zero, one_smul, mul_one]
        exact (X_pow_mul_divXPow (hdvd (N - a₀.val) le_rfl)).symm
      | succ d ih =>
        intro hd
        have hr := hrel (N - a₀.val - (d + 1)) (by omega)
        have hidx : N - a₀.val - (d + 1) + 1 = N - a₀.val - d := by omega
        have hprev : htilde (N - a₀.val - (d + 1) + 1) (by omega) =
            htilde (N - a₀.val - d) (by omega) := by
          simp only [htilde, hidx]
        rw [hprev, ih (by omega)] at hr
        apply mul_left_cancel₀ (MvPolynomial.X_ne_zero 2)
        have hpow : (MvPolynomial.X 2 : Poly3) ^ (N - a₀.val - d) =
            MvPolynomial.X 2 * MvPolynomial.X 2 ^ (N - a₀.val - (d + 1)) := by
          rw [← pow_succ', hidx]
        have hstep : MvPolynomial.X 2 * htilde (N - a₀.val - (d + 1)) (by omega) =
            -(MvPolynomial.X 1 * ((-1 : ℂ) ^ d •
              (MvPolynomial.X 2 ^ (N - a₀.val - d) * MvPolynomial.X 1 ^ d *
                divXPow 2 (N - a₀.val) (htilde (N - a₀.val) le_rfl)))) := by
          linear_combination hr
        rw [hstep, hpow, pow_succ', mul_smul_comm, mul_smul_comm, mul_smul, neg_one_smul]
        congr 2; ring
    intro b hb
    have := hdesc (N - a₀.val - b) (by omega)
    have hbb : N - a₀.val - (N - a₀.val - b) = b := by omega
    simpa [hbb] using this
  exact ⟨hrel, hdvd, hform⟩

private lemma stepExtract_mem_homogSubmodule {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) (k : ℤ)
    (f : (frameSubmodule F N e).toModule.piece k) :
    stepExtract F N e a₀ k f ∈ homogSubmodule (k + (N + a₀.val - e a₀ : ℤ)) := by
  by_cases hneg : k + (N + a₀.val - e a₀ : ℤ) < 0
  · have hdeg_lt : k + 2 * (N : ℤ) < (e a₀ + (N - a₀.val) : ℕ) := by omega
    have hcoeff0 :
        divXPow 2 (N - a₀.val)
          (evalX0Zero (divXPow 0 (e a₀)
            (linearSubst F.B (frameCoeffOf F f.val
              (mkTri N a₀.val (N - a₀.val) (by omega)))))) = 0 := by
      have hfmem := frameCoeffOf_mem_homogSubmodule F f.val
        (mkTri N a₀.val (N - a₀.val) (by omega))
      by_cases hk2 : k + 2 * (N : ℤ) < 0
      · have h0 : frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)) = 0 := by
          have hsub : Subsingleton (HomogPoly (k + 2 * (N : ℤ))) :=
            subsingleton_homogPoly_of_neg hk2
          exact congrArg Subtype.val (@Subsingleton.elim (HomogPoly (k + 2 * (N : ℤ))) hsub
            ⟨_, hfmem⟩ 0)
        simp [h0]
      · have hhom : (linearSubst F.B
            (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))).IsHomogeneous
            (k + 2 * (N : ℤ)).toNat := by
          apply linearSubst_isHomogeneous
          exact mem_homogSubmodule_iff_isHomogeneous.mp (by
            rw [Int.toNat_of_nonneg (by omega)]; exact hfmem)
        have hd0 := frameCoeff_dvd_X0 F N e a₀ k f (N - a₀.val) (by omega)
        have hd2 := (stepExtract_h_chain F N e a₀ ha₀ k f).2.1 (N - a₀.val) le_rfl
        have hlt : (k + 2 * (N : ℤ)).toNat < e a₀ + (N - a₀.val) := by omega
        by_cases he_le : e a₀ ≤ (k + 2 * (N : ℤ)).toNat
        · have hhom1 := evalX0Zero_isHomogeneous (divXPow_isHomogeneous (i := 0) hhom he_le)
          have h0 : evalX0Zero (divXPow 0 (e a₀)
              (linearSubst F.B (frameCoeffOf F f.val
                (mkTri N a₀.val (N - a₀.val) (by omega))))) = 0 := by
            ext u; rw [AddMonoidAlgebra.coeff_zero, zero_apply]; by_contra hne
            have hu_deg := mem_homogSubmodule_iff_isHomogeneous.mpr hhom1 u
              (MvPolynomial.mem_support_iff.mpr hne)
            have hu2 := (X_pow_dvd_iff 2 _ _).mp hd2 u (MvPolynomial.mem_support_iff.mpr hne)
            omega
          simp [h0]
        · have h0 : linearSubst F.B (frameCoeffOf F f.val
              (mkTri N a₀.val (N - a₀.val) (by omega))) = 0 := by
            ext u; rw [AddMonoidAlgebra.coeff_zero, zero_apply]; by_contra hne
            have hu_deg := mem_homogSubmodule_iff_isHomogeneous.mpr hhom u
              (MvPolynomial.mem_support_iff.mpr hne)
            have hu0 := (X_pow_dvd_iff 0 _ _).mp hd0 u (MvPolynomial.mem_support_iff.mpr hne)
            omega
          simp [h0]
    rw [stepExtract, hcoeff0, map_zero]; exact Submodule.zero_mem _
  · have hhom0 : (linearSubst F.B (frameCoeffOf F f.val
        (mkTri N a₀.val (N - a₀.val) (by omega)))).IsHomogeneous (k + 2 * (N : ℤ)).toNat := by
      apply linearSubst_isHomogeneous
      have hfmem := frameCoeffOf_mem_homogSubmodule F f.val
        (mkTri N a₀.val (N - a₀.val) (by omega))
      exact mem_homogSubmodule_iff_isHomogeneous.mp (by
        rw [Int.toNat_of_nonneg (by omega)]; exact hfmem)
    have hhom1 := evalX0Zero_isHomogeneous
      (divXPow_isHomogeneous (i := 0) hhom0 (by omega : e a₀ ≤ (k + 2 * (N : ℤ)).toNat))
    have hhom2 := linearSubst_isHomogeneous F.M
      (divXPow_isHomogeneous (i := 2) hhom1
        (by omega : N - a₀.val ≤ (k + 2 * (N : ℤ)).toNat - e a₀))
    intro u hu
    have := mem_homogSubmodule_iff_isHomogeneous.mpr hhom2 u hu
    omega

private noncomputable def stepExtractPiece {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) (k : ℤ)
    (f : (frameSubmodule F N e).toModule.piece k) :
    (twistedPoly ((N + a₀.val : ℤ) - e a₀)).piece k :=
  ⟨stepExtract F N e a₀ k f, stepExtract_mem_homogSubmodule F N e a₀ ha₀ k f⟩

private noncomputable def stepQuotHom {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) :
    GradedP2Hom (frameSubmodule F N e).toModule
      (quotLinear a ((N + a₀.val : ℤ) - e a₀)) where
  map k :=
    { toFun := fun f ↦ Submodule.Quotient.mk (stepExtractPiece F N e a₀ ha₀ k f),
      map_add' := fun f g ↦ by
        let qk := (gradedQuotMk (linearFormSubmodule a ((N + a₀.val : ℤ) - e a₀))).map k
        change qk (stepExtractPiece F N e a₀ ha₀ k (f + g)) =
          qk (stepExtractPiece F N e a₀ ha₀ k f) + qk (stepExtractPiece F N e a₀ ha₀ k g)
        rw [← map_add]; congr 1; apply Subtype.ext
        change stepExtract F N e a₀ k (f + g) =
          stepExtract F N e a₀ k f + stepExtract F N e a₀ k g
        simp only [stepExtract]; rw [← map_add]; congr 1
        have hpf := frameCoeff_dvd_X0 F N e a₀ k f (N - a₀.val) (by omega)
        have hpg := frameCoeff_dvd_X0 F N e a₀ k g (N - a₀.val) (by omega)
        have h2f := (stepExtract_h_chain F N e a₀ ha₀ k f).2.1 (N - a₀.val) le_rfl
        have h2g := (stepExtract_h_chain F N e a₀ ha₀ k g).2.1 (N - a₀.val) le_rfl
        dsimp only at h2f h2g
        change divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
          (linearSubst F.B (frameCoeffOf F (f.val + g.val) _)))) = _
        rw [frameCoeffOf_add, map_add, divXPow_add hpf hpg, map_add, divXPow_add h2f h2g],
      map_smul' := fun c f ↦ by
        let qk := (gradedQuotMk (linearFormSubmodule a ((N + a₀.val : ℤ) - e a₀))).map k
        change qk (stepExtractPiece F N e a₀ ha₀ k (c • f)) =
          c • qk (stepExtractPiece F N e a₀ ha₀ k f)
        rw [← map_smul]; congr 1; apply Subtype.ext
        change stepExtract F N e a₀ k (c • f) = c • stepExtract F N e a₀ k f
        simp only [stepExtract]; rw [← map_smul]; congr 1
        have hpf := frameCoeff_dvd_X0 F N e a₀ k f (N - a₀.val) (by omega)
        have h2f := (stepExtract_h_chain F N e a₀ ha₀ k f).2.1 (N - a₀.val) le_rfl
        dsimp only at h2f
        change divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
          (linearSubst F.B (frameCoeffOf F (c • f.val) _)))) = _
        rw [frameCoeffOf_smul, map_smul, divXPow_smul c hpf, map_smul, divXPow_smul c h2f] }
  map_act j k f := by
    change Submodule.Quotient.mk (stepExtractPiece F N e a₀ ha₀ (k + 1) _) =
      Submodule.Quotient.mk ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).act j k
        (stepExtractPiece F N e a₀ ha₀ k f))
    rw [Submodule.Quotient.eq]
    have hpf := frameCoeff_dvd_X0 F N e a₀ k f (N - a₀.val) (by omega)
    have h2f := (stepExtract_h_chain F N e a₀ ha₀ k f).2.1 (N - a₀.val) le_rfl
    dsimp only at h2f
    have hdiv0 : divXPow 0 (e a₀) (linearSubst F.B (MvPolynomial.X j) *
        linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))) =
        linearSubst F.B (MvPolynomial.X j) * divXPow 0 (e a₀)
          (linearSubst F.B
            (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))) := by
      apply mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
      rw [X_pow_mul_divXPow (dvd_mul_of_dvd_right hpf _)]
      have := X_pow_mul_divXPow hpf
      linear_combination -linearSubst F.B (MvPolynomial.X j) * this
    have hdiv2 : divXPow 2 (N - a₀.val)
        (evalX0Zero (linearSubst F.B (MvPolynomial.X j)) *
          evalX0Zero (divXPow 0 (e a₀)
            (linearSubst F.B (frameCoeffOf F f.val
              (mkTri N a₀.val (N - a₀.val) (by omega)))))) =
        evalX0Zero (linearSubst F.B (MvPolynomial.X j)) *
          divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
            (linearSubst F.B (frameCoeffOf F f.val
              (mkTri N a₀.val (N - a₀.val) (by omega)))))) := by
      apply mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 2))
      rw [X_pow_mul_divXPow (dvd_mul_of_dvd_right h2f _)]
      have := X_pow_mul_divXPow h2f
      linear_combination -evalX0Zero (linearSubst F.B (MvPolynomial.X j)) * this
    have hdiff_X0 : MvPolynomial.X 0 ∣
        evalX0Zero (linearSubst F.B (MvPolynomial.X j)) - linearSubst F.B (MvPolynomial.X j) := by
      rw [← evalX0Zero_eq_zero_iff, map_sub]
      ext u
      simp only [AddMonoidAlgebra.coeff_sub, sub_apply, evalX0Zero_coeff,
        AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs <;> simp
    have hdiff : linearFormPoly a ∣
        stepExtract F N e a₀ (k + 1) ((frameSubmodule F N e).toModule.act j k f) -
          MvPolynomial.X j * stepExtract F N e a₀ k f := by
      rw [← F.form_zero, show F.form 0 = F.form 0 ^ 1 by rw [pow_one], form0_pow_dvd_iff, pow_one]
      change MvPolynomial.X 0 ∣ linearSubst F.B (stepExtract F N e a₀ (k + 1) _ - _)
      simp only [stepExtract, map_sub, map_mul, linearSubst_B_M]
      change MvPolynomial.X 0 ∣
        divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
          (linearSubst F.B (frameCoeffOf F ((symCotangent N).act j k f.val) _)))) - _
      rw [frameCoeffOf_act, map_mul, hdiv0, map_mul, hdiv2, ← sub_mul]
      exact dvd_mul_of_dvd_left hdiff_X0 _
    apply mem_linearFormSubmodule_of_dvd F
    change linearFormPoly a ∣
      stepExtract F N e a₀ (k + 1) ((frameSubmodule F N e).toModule.act j k f) -
        MvPolynomial.X j * stepExtract F N e a₀ k f
    exact hdiff

private lemma stepQuotHom_surj {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (he : IsCompatExp N e) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) :
    ∀ (j : Fin 3) (k : ℤ) (c : (quotLinear a ((N + a₀.val : ℤ) - e a₀)).piece k),
      ∃ (r : ℕ) (b : (frameSubmodule F N e).toModule.piece (k + r)),
        (stepQuotHom F N e a₀ ha₀).map (k + r) b =
          (quotLinear a ((N + a₀.val : ℤ) - e a₀)).actPow j r k c := by
  intro j k c
  refine ⟨a₀.val, ?_⟩
  by_cases hneg : k + ((N + a₀.val : ℤ) - e a₀) < 0
  · refine ⟨0, ?_⟩
    have hsub : Subsingleton ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).piece k) :=
      subsingleton_homogPoly_of_neg hneg
    obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    have hq0 : q = 0 := @Subsingleton.elim _ hsub q 0
    subst hq0
    change (stepQuotHom F N e a₀ ha₀).map (k + a₀.val) 0 =
      (quotLinear a ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k 0
    simp only [map_zero]
  · obtain ⟨q, rfl⟩ := Submodule.Quotient.mk_surjective _ c
    let Aj : SymPoly :=
      MvPolynomial.C (MvPolynomial.X j - F.B j 0 • F.form 0) * MvPolynomial.X 0 -
      MvPolynomial.C (F.form 0) *
        (MvPolynomial.C (MvPolynomial.C (F.B j 1)) * MvPolynomial.X 1 +
         MvPolynomial.C (MvPolynomial.C (F.B j 2)) * MvPolynomial.X 2)
    let W : SymPoly :=
      MvPolynomial.C (F.form 2) * MvPolynomial.X 1 -
      MvPolynomial.C (F.form 1) * MvPolynomial.X 2
    let Q : SymPoly :=
      MvPolynomial.C (((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val))) *
        Aj ^ a₀.val * W ^ (N - a₀.val)
    have hAj_eul : eulerDeriv F.form Aj = 0 := by
      dsimp only [Aj]
      rw [map_sub, eulerDeriv_C_mul, eulerDeriv_X, eulerDeriv_C_mul, map_add,
        eulerDeriv_C_mul, eulerDeriv_X, eulerDeriv_C_mul, eulerDeriv_X]
      simp only [← map_mul, ← map_add, ← map_sub]
      have hB := F.sum_B_form j
      have h0 : (MvPolynomial.X j - F.B j 0 • F.form 0) * F.form 0 -
          F.form 0 * (MvPolynomial.C (F.B j 1) * F.form 1 +
            MvPolynomial.C (F.B j 2) * F.form 2) = 0 := by
        simp only [MvPolynomial.C_mul']
        linear_combination F.form 0 * hB.symm
      rw [h0, map_zero]
    have hW_eul : eulerDeriv F.form W = 0 := by
      simp only [W, map_sub, eulerDeriv_C_mul, eulerDeriv_X]
      simp only [← map_mul, ← map_sub]
      rw [mul_comm (F.form 2) (F.form 1), sub_self, map_zero]
    have hQ_eul : eulerDeriv F.form Q = 0 := by
      dsimp only [Q]
      rw [eulerDeriv_mul, eulerDeriv_C_mul, eulerDeriv_pow, eulerDeriv_pow, hAj_eul, hW_eul]
      simp only [mul_zero, zero_mul, add_zero]
    have hAj_hom : Aj.IsHomogeneous 1 := by
      have h0 : (MvPolynomial.C (MvPolynomial.X j - F.B j 0 • F.form 0) *
          MvPolynomial.X 0 : SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X Poly3 0)
      have h1 : (MvPolynomial.C (MvPolynomial.C (F.B j 1)) *
          MvPolynomial.X 1 : SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X Poly3 1)
      have h2 : (MvPolynomial.C (MvPolynomial.C (F.B j 2)) *
          MvPolynomial.X 2 : SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X Poly3 2)
      have h12 : (MvPolynomial.C (F.form 0) *
          (MvPolynomial.C (MvPolynomial.C (F.B j 1)) * MvPolynomial.X 1 +
           MvPolynomial.C (MvPolynomial.C (F.B j 2)) * MvPolynomial.X 2) :
          SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) (F.form 0)).mul (h1.add h2)
      exact h0.sub h12
    have hW_hom : W.IsHomogeneous 1 := by
      have h1 : (MvPolynomial.C (F.form 2) * MvPolynomial.X 1 : SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X Poly3 1)
      have h2 : (MvPolynomial.C (F.form 1) * MvPolynomial.X 2 : SymPoly).IsHomogeneous 1 := by
        simpa only [zero_add] using
          (MvPolynomial.isHomogeneous_C (Fin 3) _).mul (MvPolynomial.isHomogeneous_X Poly3 2)
      exact h1.sub h2
    have hQ_hom : Q.IsHomogeneous N := by
      have hA := hAj_hom.pow a₀.val
      have hW' := hW_hom.pow (N - a₀.val)
      have hC := MvPolynomial.isHomogeneous_C (Fin 3)
        (((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)))
      simpa only [zero_add, one_mul, show a₀.val + (N - a₀.val) = N by omega] using
        (hC.mul hA).mul hW'
    have hmul_coeff_hom : ∀ (P₁ P₂ : SymPoly) (d₁ d₂ : ℕ),
        (∀ u, (P₁.coeff u).IsHomogeneous d₁) →
        (∀ u, (P₂.coeff u).IsHomogeneous d₂) →
        ∀ u, ((P₁ * P₂).coeff u).IsHomogeneous (d₁ + d₂) := by
      intro P₁ P₂ d₁ d₂ h₁ h₂ u
      rw [MvPolynomial.coeff_mul]
      exact MvPolynomial.IsHomogeneous.sum _ _ _ fun x _ ↦ (h₁ x.1).mul (h₂ x.2)
    have hpow_coeff_hom : ∀ (P₁ : SymPoly) (m : ℕ),
        (∀ u, (P₁.coeff u).IsHomogeneous 1) →
        ∀ u, ((P₁ ^ m).coeff u).IsHomogeneous m := by
      intro P₁ m h₁
      induction m with
      | zero =>
        intro u; rw [pow_zero, MvPolynomial.coeff_one]
        split_ifs
        · exact MvPolynomial.isHomogeneous_one (Fin 3) ℂ
        · exact MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 0
      | succ m ih =>
        intro u; rw [pow_succ]; exact hmul_coeff_hom _ _ m 1 ih h₁ u
    have hAj_chom : ∀ u, (Aj.coeff u).IsHomogeneous 1 := fun u ↦ by
      simp only [Aj, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
        AddMonoidAlgebra.coeff_add, add_apply, MvPolynomial.coeff_X]
      have h0f : (F.B j 0 • F.form 0).IsHomogeneous 1 := by
        simpa only [zero_add, MvPolynomial.C_mul'] using
          (MvPolynomial.isHomogeneous_C (Fin 3) (F.B j 0)).mul (F.form_isHomogeneous 0)
      have h0 : (MvPolynomial.X j - F.B j 0 • F.form 0 : Poly3).IsHomogeneous 1 :=
        (MvPolynomial.isHomogeneous_X ℂ j).sub h0f
      have h1 : (F.form 0 * MvPolynomial.C (F.B j 1)).IsHomogeneous 1 := by
        simpa only [zero_add, mul_comm] using
          (MvPolynomial.isHomogeneous_C (Fin 3) (F.B j 1)).mul (F.form_isHomogeneous 0)
      have h2 : (F.form 0 * MvPolynomial.C (F.B j 2)).IsHomogeneous 1 := by
        simpa only [zero_add, mul_comm] using
          (MvPolynomial.isHomogeneous_C (Fin 3) (F.B j 2)).mul (F.form_isHomogeneous 0)
      rw [mul_add, ← mul_assoc, ← mul_assoc]
      apply MvPolynomial.IsHomogeneous.sub
      · split_ifs
        · simpa only [mul_one] using h0
        · simpa only [mul_zero] using MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
      · apply MvPolynomial.IsHomogeneous.add
        · split_ifs
          · simpa only [mul_one] using h1
          · simpa only [mul_zero] using MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
        · split_ifs
          · simpa only [mul_one] using h2
          · simpa only [mul_zero] using MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    have hW_chom : ∀ u, (W.coeff u).IsHomogeneous 1 := fun u ↦ by
      simp only [W, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X]
      apply MvPolynomial.IsHomogeneous.sub
      · split_ifs
        · simpa only [mul_one] using F.form_isHomogeneous 2
        · simpa only [mul_zero] using MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
      · split_ifs
        · simpa only [mul_one] using F.form_isHomogeneous 1
        · simpa only [mul_zero] using MvPolynomial.isHomogeneous_zero (Fin 3) ℂ 1
    have hQ_coeff : ∀ u, Q.coeff u ∈ homogSubmodule ((k + a₀.val) + 2 * (N : ℤ)) := by
      intro u
      have hq_hom : q.val.IsHomogeneous (k + ((N + a₀.val : ℤ) - e a₀)).toNat :=
        mem_homogSubmodule_iff_isHomogeneous.mp (by
          rw [Int.toNat_of_nonneg (by omega)]; exact q.property)
      have hlead : ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)).IsHomogeneous
          (e a₀ + (k + ((N + a₀.val : ℤ) - e a₀)).toNat) := by
        have hf0 := (F.form_isHomogeneous 0).pow (e a₀)
        rw [one_mul] at hf0
        have hC : (MvPolynomial.C (N.choose a₀.val : ℂ) : Poly3).IsHomogeneous 0 :=
          MvPolynomial.isHomogeneous_C (Fin 3) _
        simpa only [zero_add, MvPolynomial.C_mul'] using hC.mul (hf0.mul hq_hom)
      have hprod := hmul_coeff_hom (Aj ^ a₀.val) (W ^ (N - a₀.val)) a₀.val (N - a₀.val)
        (hpow_coeff_hom Aj a₀.val hAj_chom) (hpow_coeff_hom W (N - a₀.val) hW_chom) u
      have hQ' : (Q.coeff u).IsHomogeneous
          (e a₀ + (k + ((N + a₀.val : ℤ) - e a₀)).toNat +
            (a₀.val + (N - a₀.val))) := by
        rw [show Q =
            MvPolynomial.C ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)) *
            (Aj ^ a₀.val * W ^ (N - a₀.val)) by simp only [Q, mul_assoc],
          MvPolynomial.coeff_C_mul]
        exact hlead.mul hprod
      intro w hw
      have hmem := mem_homogSubmodule_iff_isHomogeneous.mpr hQ' w hw
      omega
    let b0 : (symCotangent N).piece (k + a₀.val) :=
      ofFrameSymPolyOf F Q hQ_hom hQ_coeff hQ_eul
    have hU0_zero : ∀ (P : SymPoly), (∀ u ∈ P.support, u 0 = 0) →
        ∀ (m : ℕ) (u : Fin 3 →₀ ℕ), u ∈ (P ^ m).support → u 0 = 0 := by
      intro P hP m; induction m with
      | zero =>
        intro u hu; rw [pow_zero] at hu
        have := MvPolynomial.mem_support_iff.mp hu; rw [MvPolynomial.coeff_one] at this
        split_ifs at this with hu0
        · subst hu0; simp
        · exact absurd rfl this
      | succ m ih =>
        intro u hu; rw [pow_succ] at hu
        have hne := MvPolynomial.mem_support_iff.mp hu; rw [MvPolynomial.coeff_mul] at hne
        obtain ⟨⟨x, y⟩, hxy, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hne
        have hx0 := ih x (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne'))
        have hy0 := hP y (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne'))
        have hadd := congrArg (fun w : Fin 3 →₀ ℕ ↦ w 0) (Finset.mem_antidiagonal.mp hxy)
        simpa [hx0, hy0] using hadd.symm
    let V : SymPoly :=
      -(MvPolynomial.C (MvPolynomial.C (F.B j 1)) * MvPolynomial.X 1 +
        MvPolynomial.C (MvPolynomial.C (F.B j 2)) * MvPolynomial.X 2)
    have hV0 : ∀ u ∈ V.support, u 0 = 0 := by
      intro u hu; have hne := MvPolynomial.mem_support_iff.mp hu
      simp only [V, AddMonoidAlgebra.coeff_neg, neg_apply, AddMonoidAlgebra.coeff_add,
        add_apply, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X] at hne
      by_cases h1 : u = Finsupp.single 1 1
      · rw [h1]; simp
      · by_cases h2 : u = Finsupp.single 2 1
        · rw [h2]; simp
        · simp [h1, h2] at hne
    have hW0 : ∀ u ∈ W.support, u 0 = 0 := by
      intro u hu; have hne := MvPolynomial.mem_support_iff.mp hu
      simp only [W, AddMonoidAlgebra.coeff_sub, sub_apply, MvPolynomial.coeff_C_mul,
        MvPolynomial.coeff_X] at hne
      by_cases h1 : u = Finsupp.single 1 1
      · rw [h1]; simp
      · by_cases h2 : u = Finsupp.single 2 1
        · rw [h2]; simp
        · simp [h1, h2] at hne
    have hcoeff_VW_zero : ∀ s (w : Fin 3 →₀ ℕ), w 0 ≠ s →
        (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s) * W ^ (N - a₀.val) : SymPoly).coeff w = 0 := by
      intro s w hne; by_contra hnz
      rw [mul_assoc, show (MvPolynomial.X 0 : SymPoly) ^ s =
          MvPolynomial.monomial (Finsupp.single 0 s) 1 by
            rw [MvPolynomial.monomial_eq,
              Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : SymPoly) ^ e)
                (pow_zero _), map_one, one_mul],
          MvPolynomial.coeff_monomial_mul'] at hnz
      split_ifs at hnz with hle
      · rw [one_mul, MvPolynomial.coeff_mul] at hnz
        obtain ⟨⟨x, y⟩, hxy, hne'⟩ := Finset.exists_ne_zero_of_sum_ne_zero hnz
        have hx0 := hU0_zero V hV0 (a₀.val - s) x
          (MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hne'))
        have hy0 := hU0_zero W hW0 (N - a₀.val) y
          (MvPolynomial.mem_support_iff.mpr (right_ne_zero_of_mul hne'))
        have hadd := congrArg (fun z : Fin 3 →₀ ℕ ↦ z 0) (Finset.mem_antidiagonal.mp hxy)
        simp only [add_apply, Finsupp.tsub_apply, Finsupp.single_apply,
          hx0, hy0, add_zero, ↓reduceIte] at hadd
        have hle0 := hle 0; simp only [Finsupp.single_apply, ↓reduceIte] at hle0
        exact hne (by omega)
      · exact hnz rfl
    have hAj_eq : Aj = MvPolynomial.C (MvPolynomial.X j - F.B j 0 • F.form 0) *
        MvPolynomial.X 0 + MvPolynomial.C (F.form 0) * V := by simp only [Aj, V]; ring
    have hAj_pow : Aj ^ a₀.val = ∑ s ∈ Finset.range (a₀.val + 1),
        (a₀.val.choose s : ℕ) •
          (MvPolynomial.C ((MvPolynomial.X j - F.B j 0 • F.form 0) ^ s *
            F.form 0 ^ (a₀.val - s)) * (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s))) := by
      rw [hAj_eq, add_pow]; refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_pow, mul_pow, ← map_pow, ← map_pow, nsmul_eq_mul]; simp only [map_mul]; ring
    have hCompat_le :
        ∀ (s : ℕ) (hs : s ≤ a₀.val), e ⟨s, by omega⟩ ≤ e a₀ + (a₀.val - s) := by
      have hdesc : ∀ t (ht : t ≤ a₀.val), e ⟨a₀.val - t, by omega⟩ ≤ e a₀ + t := by
        intro t; induction t with
        | zero => intro _; simp
        | succ t ih =>
          intro ht
          have h1 := he ⟨a₀.val - (t + 1), by omega⟩
          have h2 : a₀.val - (t + 1) + 1 = a₀.val - t := by omega
          have h3 := ih (by omega)
          have hc1 : (⟨a₀.val - (t + 1), by omega⟩ : Fin N).castSucc =
              ⟨a₀.val - (t + 1), by omega⟩ := rfl
          have hc2 : (⟨a₀.val - (t + 1), by omega⟩ : Fin N).succ = ⟨a₀.val - t, by omega⟩ :=
            Fin.ext h2
          rw [hc1, hc2] at h1; omega
      intro s hs; have hds := hdesc (a₀.val - s) (by omega)
      have hs' : (⟨a₀.val - (a₀.val - s), by omega⟩ : Fin (N + 1)) = ⟨s, by omega⟩ :=
        Fin.ext (show a₀.val - (a₀.val - s) = s by omega)
      rwa [hs'] at hds
    have hb0_mem : b0 ∈ (frameSubmodule F N e).sub (k + a₀.val) := by
      intro idx; rw [frameCoeffOf_ofFrameSymPolyOf, symCoeffOf_def]
      have hQ_dvd : F.form 0 ^ (e ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩) ∣
          Q.coeff (triExp N idx) := by
        rw [show Q =
              MvPolynomial.C ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)) *
              (Aj ^ a₀.val * W ^ (N - a₀.val)) by simp only [Q, mul_assoc],
          hAj_pow, Finset.sum_mul, Finset.mul_sum, MvPolynomial.coeff_sum]
        refine Finset.dvd_sum fun s hs ↦ ?_
        have hs_le : s ≤ a₀.val := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hterm :
            MvPolynomial.C ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)) *
              ((a₀.val.choose s : ℕ) •
                (MvPolynomial.C ((MvPolynomial.X j - F.B j 0 • F.form 0) ^ s *
                  F.form 0 ^ (a₀.val - s)) * (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s))) *
                W ^ (N - a₀.val)) =
            MvPolynomial.C (F.form 0 ^ (e a₀ + (a₀.val - s)) *
              ((N.choose a₀.val : ℂ) • ((a₀.val.choose s : ℕ) •
                (q.val * (MvPolynomial.X j - F.B j 0 • F.form 0) ^ s)))) *
              (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s) * W ^ (N - a₀.val)) := by
          rw [pow_add]; simp only [nsmul_eq_mul, ← MvPolynomial.C_mul', map_mul, map_natCast]; ring
        rw [hterm, MvPolynomial.coeff_C_mul]
        by_cases hsu : s = triA idx
        · refine dvd_trans (pow_dvd_pow _ ?_) (dvd_mul_of_dvd_left (dvd_mul_right _ _) _)
          have hcl := hCompat_le s hs_le
          have hidx_eq : (⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ :
              Fin (N + 1)) = ⟨s, by omega⟩ := Fin.ext hsu.symm
          rwa [hidx_eq]
        · rw [hcoeff_VW_zero s (triExp N idx) (fun h ↦ hsu (h.symm.trans rfl)), mul_zero]
          exact dvd_zero _
      rcases hQ_dvd with ⟨r, hr⟩
      exact ⟨((triMultinom N idx : ℂ)⁻¹) • r, by rw [hr, mul_smul_comm]⟩
    refine ⟨(⟨b0, hb0_mem⟩ : (frameSubmodule F N e).toModule.piece (k + a₀.val)), ?_⟩
    have hcoeff_top : frameCoeffOf F b0 (mkTri N a₀.val (N - a₀.val) (by omega)) =
        F.form 0 ^ (e a₀) * q.val * (MvPolynomial.X j - F.B j 0 • F.form 0) ^ a₀.val *
          F.form 2 ^ (N - a₀.val) := by
      rw [frameCoeffOf_ofFrameSymPolyOf, symCoeffOf_def, triMultinom_cZero _ _ (by omega)]
      let u0 := triExp N (mkTri N a₀.val (N - a₀.val) (by omega))
      have hu0_0 : u0 0 = a₀.val := rfl
      have hu0_1 : u0 1 = N - a₀.val := rfl
      have hu0_2 : u0 2 = 0 := by change N - a₀.val - (N - a₀.val) = 0; omega
      have hQ_u0 : Q.coeff u0 = ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)) *
          ((MvPolynomial.X j - F.B j 0 • F.form 0) ^ a₀.val * F.form 2 ^ (N - a₀.val)) := by
        rw [show Q =
              MvPolynomial.C ((N.choose a₀.val : ℂ) • (F.form 0 ^ (e a₀) * q.val)) *
              (Aj ^ a₀.val * W ^ (N - a₀.val)) by simp only [Q, mul_assoc],
          MvPolynomial.coeff_C_mul]
        congr 1; rw [hAj_pow, Finset.sum_mul, MvPolynomial.coeff_sum, Finset.sum_eq_single a₀.val]
        · simp only [Nat.choose_self, one_smul, Nat.sub_self, pow_zero, mul_one]
          rw [mul_assoc, MvPolynomial.coeff_C_mul]; congr 1
          rw [show (MvPolynomial.X 0 : SymPoly) ^ a₀.val =
              MvPolynomial.monomial (Finsupp.single 0 a₀.val) 1 by
              rw [MvPolynomial.monomial_eq,
                Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : SymPoly) ^ e)
                  (pow_zero _), map_one, one_mul],
            MvPolynomial.coeff_monomial_mul']
          have hle : Finsupp.single 0 a₀.val ≤ u0 := by
            intro t; fin_cases t <;> simp [hu0_0, hu0_1, hu0_2]
          simp only [hle, ↓reduceIte]
          have hsub : u0 - Finsupp.single 0 a₀.val = Finsupp.single 1 (N - a₀.val) := by
            ext t; fin_cases t <;> simp [hu0_0, hu0_1, hu0_2]
          rw [hsub, one_mul]
          have hW_pow : ∀ m : ℕ, (W ^ m).coeff (Finsupp.single 1 m) = F.form 2 ^ m := by
            intro m; induction m with
            | zero => simp
            | succ m ih =>
              rw [pow_succ, show W = MvPolynomial.C (F.form 2) * MvPolynomial.X 1 -
                MvPolynomial.C (F.form 1) * MvPolynomial.X 2 from rfl, mul_sub,
                AddMonoidAlgebra.coeff_sub, sub_apply]
              have h2z : (W ^ m * (MvPolynomial.C (F.form 1) * MvPolynomial.X 2)).coeff
                  (Finsupp.single 1 (m + 1)) = 0 := by
                rw [mul_comm (W ^ m), mul_assoc, MvPolynomial.coeff_C_mul,
                  MvPolynomial.coeff_X_mul']
                have h2n : (2 : Fin 3) ∉ (Finsupp.single 1 (m + 1) : Fin 3 →₀ ℕ).support := by simp
                simp only [h2n, ↓reduceIte, mul_zero]
              rw [h2z, sub_zero, mul_comm (W ^ m), mul_assoc, MvPolynomial.coeff_C_mul,
                MvPolynomial.coeff_X_mul']
              have h1m : (1 : Fin 3) ∈ (Finsupp.single 1 (m + 1) : Fin 3 →₀ ℕ).support := by
                rw [Finsupp.mem_support_iff]; simp
              simp only [h1m, ↓reduceIte]
              rw [show Finsupp.single (1 : Fin 3) (m + 1) - Finsupp.single 1 1 =
                Finsupp.single 1 m by ext t; by_cases h : (1 : Fin 3) = t <;> simp [h],
                ih, pow_succ']
          exact hW_pow (N - a₀.val)
        · intro s hs hne
          rw [show (a₀.val.choose s : ℕ) •
              (MvPolynomial.C ((MvPolynomial.X j - F.B j 0 • F.form 0) ^ s *
                F.form 0 ^ (a₀.val - s)) * (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s))) *
              W ^ (N - a₀.val) =
              MvPolynomial.C ((a₀.val.choose s : ℕ) •
                ((MvPolynomial.X j - F.B j 0 • F.form 0) ^ s * F.form 0 ^ (a₀.val - s))) *
                (MvPolynomial.X 0 ^ s * V ^ (a₀.val - s) * W ^ (N - a₀.val)) by
            simp only [nsmul_eq_mul, map_mul, map_natCast]; ring,
            MvPolynomial.coeff_C_mul,
            hcoeff_VW_zero s u0 (fun h ↦ hne (by omega)), mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self _)) h
      rw [hQ_u0]
      have hne : (N.choose a₀.val : ℂ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
      rw [smul_mul_assoc, smul_smul, inv_mul_cancel₀ hne, one_smul]
      ring
    have hactPow_mk :
        (quotLinear a ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k
            (Submodule.Quotient.mk q) =
          Submodule.Quotient.mk
            ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k q) := by
      have hmap :=
        (gradedQuotMk (linearFormSubmodule a ((N + a₀.val : ℤ) - e a₀))).map_actPow
          j a₀.val k q
      exact hmap.symm
    rw [hactPow_mk]
    change Submodule.Quotient.mk
        (stepExtractPiece F N e a₀ ha₀ (k + a₀.val) ⟨b0, hb0_mem⟩) =
      Submodule.Quotient.mk
        ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k q)
    rw [Submodule.Quotient.eq]
    have hactPow_val :
        (((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k q).val) =
          MvPolynomial.X j ^ a₀.val * q.val := by
      have hcast : ∀ {u v : ℤ} (h : u = v)
          (x : (twistedPoly ((N + a₀.val : ℤ) - e a₀)).piece u),
          ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).castPiece h x).val = x.val := fun h _ ↦ by
        subst h; rfl
      have hgen : ∀ (m : ℕ),
          (((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j m k q).val) =
            MvPolynomial.X j ^ m * q.val := by
        intro m
        induction m with
        | zero =>
          rw [GradedP2Module.actPow_zero, pow_zero, one_mul]; exact hcast _ _
        | succ m ih =>
          rw [GradedP2Module.actPow_succ, hcast, twistedPoly_act_val, ih, pow_succ']; ring
      exact hgen a₀.val
    have hstep_val : stepExtract F N e a₀ (k + a₀.val) ⟨b0, hb0_mem⟩ =
        linearSubst F.M (evalX0Zero (linearSubst F.B (MvPolynomial.X j ^ a₀.val * q.val))) := by
      simp only [stepExtract]
      congr 1
      change divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B (frameCoeffOf F b0 (mkTri N a₀.val (N - a₀.val) (by omega)))))) = _
      rw [hcoeff_top, map_mul, map_mul, map_mul, map_pow, map_pow, map_pow,
        linearSubst_B_form, linearSubst_B_form, mul_assoc, mul_assoc, divXPow_mul_X_pow,
        map_mul, map_mul, map_pow, map_pow, map_sub, map_smul, linearSubst_B_form,
        map_sub, map_smul, evalX0Zero_X0, smul_zero, sub_zero, evalX0Zero_X2,
        mul_comm _ (MvPolynomial.X 2 ^ (N - a₀.val)), ← mul_assoc,
        mul_comm _ (MvPolynomial.X 2 ^ (N - a₀.val)), mul_assoc, divXPow_mul_X_pow,
        map_mul, map_pow, map_mul, map_pow, mul_comm]
    have hdiff_X0 : MvPolynomial.X 0 ∣
        evalX0Zero (linearSubst F.B (MvPolynomial.X j ^ a₀.val * q.val)) -
          linearSubst F.B (MvPolynomial.X j ^ a₀.val * q.val) := by
      rw [← evalX0Zero_eq_zero_iff, map_sub]
      ext u
      simp only [AddMonoidAlgebra.coeff_sub, sub_apply, evalX0Zero_coeff,
        AddMonoidAlgebra.coeff_zero, zero_apply]
      split_ifs <;> simp
    have hdiv : linearFormPoly a ∣
        stepExtract F N e a₀ (k + a₀.val) ⟨b0, hb0_mem⟩ -
          ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k q).val := by
      rw [hstep_val, hactPow_val, ← F.form_zero, show F.form 0 = F.form 0 ^ 1 by rw [pow_one],
        form0_pow_dvd_iff, pow_one, map_sub, linearSubst_B_M]
      exact hdiff_X0
    apply mem_linearFormSubmodule_of_dvd F
    change linearFormPoly a ∣
      stepExtract F N e a₀ (k + a₀.val) ⟨b0, hb0_mem⟩ -
        ((twistedPoly ((N + a₀.val : ℤ) - e a₀)).actPow j a₀.val k q).val
    exact hdiv

private lemma frameSubmodule_step_ses {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) (he : IsCompatExp N e) (a₀ : Fin (N + 1))
    (ha₀ : ∀ h : a₀.val < N, e a₀ ≤ e ⟨a₀.val + 1, by omega⟩) :
    let e' := Function.update e a₀ (e a₀ + 1)
    have hle : ∀ k f,
        f ∈ (frameSubmodule F N e').sub k → f ∈ (frameSubmodule F N e).sub k :=
      fun k f hf idx ↦ by
        by_cases h :
            (⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ : Fin (N + 1)) = a₀
        · have h1 := hf idx
          rw [h] at h1 ⊢
          dsimp only [e'] at h1
          rw [Function.update_self] at h1
          exact dvd_trans (pow_dvd_pow _ (Nat.le_succ _)) h1
        · simpa [e', Function.update_of_ne h] using hf idx
    let inc : GradedP2Hom (frameSubmodule F N e').toModule (frameSubmodule F N e).toModule :=
      { map := fun k ↦
          { toFun := fun f ↦ ⟨f.val, hle k f.val f.property⟩,
            map_add' := fun _ _ ↦ rfl,
            map_smul' := fun _ _ ↦ rfl },
        map_act := fun _ _ _ ↦ rfl }
    ThreeTermComplex.IsShortExact (cechMap inc) (cechMap (stepQuotHom F N e a₀ ha₀)) := by
  intro e' hle inc
  refine cechComplex_isShortExact inc (stepQuotHom F N e a₀ ha₀)
    (fun k _ _ hfg ↦ Subtype.ext (congrArg (fun x : (frameSubmodule F N e).sub k ↦ x.val) hfg))
    ?_ ?_ (fun j (k : ℕ) c ↦ stepQuotHom_surj F N e he a₀ ha₀ j k c)
  · intro k f
    change Submodule.Quotient.mk (stepExtractPiece F N e a₀ ha₀ k (inc.map k f)) = 0
    rw [Submodule.Quotient.mk_eq_zero]
    have h1 : F.form 0 ^ (e a₀ + 1) ∣
        frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)) := by
      have hfin : (⟨triA (mkTri N a₀.val (N - a₀.val) (by omega)),
          by rw [triA_mkTri]; omega⟩ : Fin (N + 1)) = a₀ :=
        Fin.ext (triA_mkTri N a₀.val (N - a₀.val) (by omega))
      have := f.property (mkTri N a₀.val (N - a₀.val) (by omega))
      rw [hfin] at this
      dsimp only [e'] at this
      rwa [Function.update_self] at this
    have hX0 : MvPolynomial.X 0 ∣ divXPow 0 (e a₀)
        (linearSubst F.B
          (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))) := by
      rcases (form0_pow_dvd_iff F _ _).mp h1 with ⟨q, hq⟩
      refine ⟨q, ?_⟩
      apply mul_left_cancel₀ (pow_ne_zero _ (MvPolynomial.X_ne_zero 0))
      rw [X_pow_mul_divXPow (dvd_trans (pow_dvd_pow _ (Nat.le_succ _))
        ((form0_pow_dvd_iff F _ _).mp h1)), ← mul_assoc, ← pow_succ, hq]
    have hev0 : evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B
          (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega))))) = 0 :=
      (evalX0Zero_eq_zero_iff _).mpr hX0
    have hst0 : stepExtract F N e a₀ k (inc.map k f) = 0 := by
      change linearSubst F.M (divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B (frameCoeffOf F f.val _))))) = 0
      rw [hev0, divXPow_zero, map_zero]
    refine ⟨0, Subtype.ext ?_⟩
    change linearFormPoly a * 0 = stepExtract F N e a₀ k (inc.map k f)
    rw [mul_zero, hst0]
  · intro k f hf
    change Submodule.Quotient.mk (stepExtractPiece F N e a₀ ha₀ k f) = 0 at hf
    rw [Submodule.Quotient.mk_eq_zero] at hf
    rcases hf with ⟨r, hr⟩
    have hrval : linearFormPoly a * r.val = stepExtract F N e a₀ k f := congrArg Subtype.val hr
    have hX0_div : MvPolynomial.X 0 ∣ divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B
          (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))))) := by
      have := congrArg (linearSubst F.B) hrval
      simp only [stepExtract, map_mul, ← F.form_zero, linearSubst_B_form, linearSubst_B_M] at this
      exact ⟨linearSubst F.B r.val, this.symm⟩
    have hq0 : divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
        (linearSubst F.B (frameCoeffOf F f.val (mkTri N a₀.val (N - a₀.val) (by omega)))))) =
        0 := by
      have h0_deg : ∀ u ∈ (divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
          (linearSubst F.B (frameCoeffOf F f.val
            (mkTri N a₀.val (N - a₀.val) (by omega))))))).support, u 0 = 0 := by
        intro u hu
        have h2 := (stepExtract_h_chain F N e a₀ ha₀ k f).2.1 (N - a₀.val) le_rfl
        have hne : (MvPolynomial.X 2 ^ (N - a₀.val) *
            divXPow 2 (N - a₀.val) (evalX0Zero (divXPow 0 (e a₀)
              (linearSubst F.B (frameCoeffOf F f.val
                (mkTri N a₀.val (N - a₀.val) (by omega))))))).coeff
            (u + Finsupp.single 2 (N - a₀.val)) ≠ 0 := by
          rw [show (MvPolynomial.X 2 : Poly3) ^ (N - a₀.val) =
              MvPolynomial.monomial (Finsupp.single 2 (N - a₀.val)) 1 by
              rw [MvPolynomial.monomial_eq,
                Finsupp.prod_single_index (h := fun n e ↦ (MvPolynomial.X n : Poly3) ^ e)
                  (pow_zero _), map_one, one_mul],
            MvPolynomial.coeff_monomial_mul']
          have hle : Finsupp.single 2 (N - a₀.val) ≤ u + Finsupp.single 2 (N - a₀.val) :=
            le_add_self
          simp only [hle, ↓reduceIte]
          have hsub :
              u + Finsupp.single 2 (N - a₀.val) - Finsupp.single 2 (N - a₀.val) = u := by
            ext t; by_cases h : (2 : Fin 3) = t <;> simp [h]
          rw [hsub, one_mul]; exact MvPolynomial.mem_support_iff.mp hu
        rw [X_pow_mul_divXPow h2, evalX0Zero_coeff] at hne
        split_ifs at hne with hzero
        · simpa using hzero
        · exact absurd rfl hne
      ext u; rw [AddMonoidAlgebra.coeff_zero, zero_apply]; by_contra hne
      have hu0 := h0_deg u (MvPolynomial.mem_support_iff.mpr hne)
      have hge := (X_pow_dvd_iff 0 1 _).mp (by rwa [pow_one]) u
        (MvPolynomial.mem_support_iff.mpr hne)
      omega
    have hf' : f.val ∈ (frameSubmodule F N e').sub k := by
      intro idx
      by_cases ha_eq :
          (⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ : Fin (N + 1)) = a₀
      · rw [ha_eq]
        dsimp only [e']
        rw [Function.update_self, form0_pow_dvd_iff]
        have hA : triA idx = a₀.val := congrArg Fin.val ha_eq
        have hB_le : triB idx ≤ N - a₀.val := by have := triA_add_triB_add_triC idx; omega
        have hidx_eq : idx = mkTri N a₀.val (triB idx) (by omega) := by
          ext
          · exact hA
          · rfl
        rw [hidx_eq]
        have hform := (stepExtract_h_chain F N e a₀ ha₀ k f).2.2 (triB idx) hB_le
        rw [hq0, mul_zero, smul_zero] at hform
        have hX0 := (evalX0Zero_eq_zero_iff _).mp hform
        rcases hX0 with ⟨s, hs⟩
        refine ⟨s, ?_⟩
        have hd := frameCoeff_dvd_X0 F N e a₀ k f (triB idx) (by omega)
        have hmul := X_pow_mul_divXPow hd
        rw [hs] at hmul
        rw [pow_succ, mul_assoc, hmul]
      · simpa [e', Function.update_of_ne ha_eq] using f.property idx
    exact ⟨⟨f.val, hf'⟩, rfl⟩

private def interpExp {N : ℕ} (e : Fin (N + 1) → ℕ) (t r : ℕ) (a : Fin (N + 1)) : ℕ :=
  if r ≤ a.val then min (e a) (t + 1) else min (e a) t

private lemma interpExp_compat {N : ℕ} {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e)
    (t r : ℕ) : IsCompatExp N (interpExp e t r) := by
  intro a
  have hc := he a
  simp only [interpExp, Fin.val_castSucc, Fin.val_succ]
  split_ifs <;> omega

private lemma frameSubmodule_finite_and_euler {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e) :
    (cechComplex (frameSubmodule F N e).toModule).IsFiniteCohomology ∧
    (cechComplex (frameSubmodule F N e).toModule).eulerChar =
      (cechComplex (symCotangent N)).eulerChar -
        ∑ u : Fin (N + 1), ∑ t ∈ Finset.range (e u),
          ((N + u.val : ℤ) - t + 1) := by
  have ha : a ≠ 0 := linearFrame_ne_zero F
  let c0 : ℕ := (Finset.univ : Finset (Fin (N + 1))).sup'
    ⟨⟨0, Nat.zero_lt_succ N⟩, Finset.mem_univ _⟩ e
  have hle_c0 : ∀ u : Fin (N + 1), e u ≤ c0 :=
    fun u ↦ Finset.le_sup' e (Finset.mem_univ u)
  have hbase_fin : ∀ t',
      (cechComplex
        (frameSubmodule F N (interpExp e t' (N + 1))).toModule).IsFiniteCohomology →
      ∀ s (hs : s ≤ N + 1),
        (cechComplex
          (frameSubmodule F N (interpExp e t' (N + 1 - s))).toModule).IsFiniteCohomology ∧
        (cechComplex (frameSubmodule F N (interpExp e t' (N + 1 - s))).toModule).eulerChar =
          (cechComplex (frameSubmodule F N (interpExp e t' (N + 1))).toModule).eulerChar -
            ∑ u : Fin (N + 1),
              if N + 1 - s ≤ u.val ∧ t' < e u then
                ((N + u.val : ℤ) - t' + 1) else 0 := by
    intro t' hfin0 s
    induction s with
    | zero =>
      intro _
      refine ⟨hfin0, ?_⟩
      have hz : ∑ u : Fin (N + 1),
          (if N + 1 ≤ u.val ∧ t' < e u then
            ((N + u.val : ℤ) - t' + 1) else 0) = 0 :=
        Finset.sum_eq_zero fun u _ ↦ by
          have hfalse : ¬ (N + 1 ≤ u.val ∧ t' < e u) := by omega
          simp only [hfalse, ↓reduceIte]
      rw [Nat.sub_zero, hz, sub_zero]
    | succ s ih =>
      intro hs
      obtain ⟨hfin_prev, hchi_prev⟩ := ih (by omega)
      let r0 := N + 1 - (s + 1)
      let a₀ : Fin (N + 1) := ⟨r0, by omega⟩
      have ha₀_val : a₀.val = r0 := rfl
      by_cases hlt : t' < e a₀
      · have hupd : interpExp e t' r0 =
            Function.update (interpExp e t' (N + 1 - s)) a₀
              (interpExp e t' (N + 1 - s) a₀ + 1) := by
          funext u
          by_cases hu : u = a₀
          · subst hu
            simp only [Function.update_self, interpExp, ha₀_val]
            have hle1 : r0 ≤ r0 := le_rfl
            have hnot : ¬ (N + 1 - s ≤ r0) := by omega
            simp only [hle1, hnot, ↓reduceIte]
            omega
          · have hu' : u.val ≠ r0 := fun h ↦ hu (Fin.ext h)
            simp only [Function.update_of_ne hu, interpExp]
            split_ifs <;> omega
        have ha₀_cond : ∀ h : a₀.val < N,
            interpExp e t' (N + 1 - s) a₀ ≤
              interpExp e t' (N + 1 - s) ⟨a₀.val + 1, by omega⟩ := by
          intro h
          have hc := he ⟨a₀.val, h⟩
          have hc1 : (⟨a₀.val, h⟩ : Fin N).castSucc = a₀ := Fin.ext rfl
          have hc2 : (⟨a₀.val, h⟩ : Fin N).succ = ⟨a₀.val + 1, by omega⟩ := Fin.ext rfl
          rw [hc1, hc2] at hc
          simp only [interpExp]
          have hnot : ¬ (N + 1 - s ≤ a₀.val) := by omega
          have hle2 : N + 1 - s ≤ a₀.val + 1 := by omega
          simp only [hnot, hle2, ↓reduceIte]
          omega
        have hses := frameSubmodule_step_ses F N (interpExp e t' (N + 1 - s))
          (interpExp_compat he t' (N + 1 - s)) a₀ ha₀_cond
        have hval : interpExp e t' (N + 1 - s) a₀ = t' := by
          simp only [interpExp, ha₀_val]
          have hnot : ¬ (N + 1 - s ≤ r0) := by omega
          simp only [hnot, ↓reduceIte]
          omega
        have hfin_q := isFiniteCohomology_quotLinear ha
          ((N + a₀.val : ℤ) - interpExp e t' (N + 1 - s) a₀)
        have hchi_q := eulerChar_quotLinear ha
          ((N + a₀.val : ℤ) - interpExp e t' (N + 1 - s) a₀)
        have hfin_new :
            (cechComplex
              (frameSubmodule F N (interpExp e t' r0)).toModule).IsFiniteCohomology := by
          rw [hupd]; exact ThreeTermComplex.isFiniteCohomology_left hses hfin_prev hfin_q
        have hchi_ses := ThreeTermComplex.eulerChar_ses hses
          (by rwa [← hupd]) hfin_prev hfin_q
        have hsum_diff :
            ∑ u : Fin (N + 1),
              (if r0 ≤ u.val ∧ t' < e u then
                ((N + u.val : ℤ) - t' + 1) else 0) =
            (∑ u : Fin (N + 1),
              if N + 1 - s ≤ u.val ∧ t' < e u then
                ((N + u.val : ℤ) - t' + 1) else 0) +
            ((N + a₀.val : ℤ) - t' + 1) := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a₀),
            ← Finset.add_sum_erase _ _ (Finset.mem_univ a₀)]
          have hite1 : (if r0 ≤ a₀.val ∧ t' < e a₀ then
              ((N + a₀.val : ℤ) - t' + 1) else 0) = ((N + a₀.val : ℤ) - t' + 1) := by
            split_ifs <;> first | rfl | omega
          have hite2 : (if N + 1 - s ≤ a₀.val ∧ t' < e a₀ then
              ((N + a₀.val : ℤ) - t' + 1) else 0) = 0 := by
            split_ifs <;> first | rfl | omega
          rw [hite1, hite2, zero_add, add_comm]
          congr 1
          refine Finset.sum_congr rfl fun u hu ↦ ?_
          have hne : u.val ≠ r0 := fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
          split_ifs <;> first | rfl | omega
        refine ⟨hfin_new, ?_⟩
        rw [hupd, hsum_diff, hval]
        rw [hval] at hchi_q hchi_ses
        linarith
      · have heq : interpExp e t' r0 = interpExp e t' (N + 1 - s) := by
          funext u; simp only [interpExp]
          by_cases hu : u = a₀
          · subst hu
            have hle1 : r0 ≤ a₀.val := le_rfl
            have hnot : ¬ (N + 1 - s ≤ a₀.val) := by omega
            simp only [hle1, hnot, ↓reduceIte]
            omega
          · have hne : u.val ≠ r0 := fun h ↦ hu (Fin.ext h)
            split_ifs <;> first | rfl | omega
        have hsum_eq :
            ∑ u : Fin (N + 1),
              (if r0 ≤ u.val ∧ t' < e u then
                ((N + u.val : ℤ) - t' + 1) else 0) =
            ∑ u : Fin (N + 1),
              if N + 1 - s ≤ u.val ∧ t' < e u then
                ((N + u.val : ℤ) - t' + 1) else 0 := by
          refine Finset.sum_congr rfl fun u _ ↦ ?_
          by_cases hu : u = a₀
          · subst hu
            split_ifs <;> first | rfl | omega
          · have hne : u.val ≠ r0 := fun h ↦ hu (Fin.ext h)
            split_ifs <;> first | rfl | omega
        rw [show N + 1 - (s + 1) = r0 from rfl, heq, hsum_eq]
        exact ⟨hfin_prev, hchi_prev⟩
  have ht_ind : ∀ t',
      (cechComplex
        (frameSubmodule F N (interpExp e t' (N + 1))).toModule).IsFiniteCohomology ∧
      (cechComplex (frameSubmodule F N (interpExp e t' (N + 1))).toModule).eulerChar =
        (cechComplex (symCotangent N)).eulerChar -
          ∑ u : Fin (N + 1), ∑ j ∈ Finset.range (min (e u) t'),
            ((N + u.val : ℤ) - j + 1) := by
    intro t'
    induction t' with
    | zero =>
      have hmem : ∀ (k : ℤ) (x : (symCotangent N).piece k),
          x ∈ (frameSubmodule F N (interpExp e 0 (N + 1))).sub k := by
        intro k x idx
        have h0 : interpExp e 0 (N + 1)
            ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ = 0 := by
          simp only [interpExp]
          have hnot : ¬ (N + 1 ≤ triA idx) := by
            have := triA_add_triB_add_triC idx; omega
          simp only [hnot, ↓reduceIte]
          exact Nat.min_zero _
        rw [h0, pow_zero]; exact one_dvd _
      let f1 : GradedP2Hom (frameSubmodule F N (interpExp e 0 (N + 1))).toModule
          (symCotangent N) := (frameSubmodule F N (interpExp e 0 (N + 1))).inclusion
      let f2 : GradedP2Hom (symCotangent N)
          (frameSubmodule F N (interpExp e 0 (N + 1))).toModule :=
        { map := fun k ↦
            { toFun := fun x ↦ ⟨x, hmem k x⟩,
              map_add' := fun _ _ ↦ rfl,
              map_smul' := fun _ _ ↦ rfl },
          map_act := fun _ _ _ ↦ rfl }
      have hiso : ThreeTermComplex.Iso
          (cechComplex (frameSubmodule F N (interpExp e 0 (N + 1))).toModule)
          (cechComplex (symCotangent N)) :=
        cechIsoOfInv f1 f2 (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
      refine ⟨hiso.isFiniteCohomology_iff.mpr (isFiniteCohomology_symCotangent N), ?_⟩
      rw [hiso.eulerChar_eq]; simp
    | succ t' ih =>
      obtain ⟨hfin_t', hchi_t'⟩ := ih
      have h0 := hbase_fin t' hfin_t' (N + 1) le_rfl
      have heq_exp : interpExp e (t' + 1) (N + 1) = interpExp e t' 0 := by
        funext u; simp only [interpExp]
        have hnot : ¬ (N + 1 ≤ u.val) := by omega
        have hle0 : 0 ≤ u.val := Nat.zero_le _
        simp only [hnot, hle0, ↓reduceIte]
      rw [Nat.sub_self] at h0
      rw [heq_exp]
      refine ⟨h0.1, ?_⟩
      rw [h0.2, hchi_t']
      have hsum_step :
          (∑ u : Fin (N + 1), ∑ j ∈ Finset.range (min (e u) (t' + 1)),
            ((N + u.val : ℤ) - j + 1)) =
          (∑ u : Fin (N + 1), ∑ j ∈ Finset.range (min (e u) t'),
            ((N + u.val : ℤ) - j + 1)) +
          ∑ u : Fin (N + 1),
            if 0 ≤ u.val ∧ t' < e u then ((N + u.val : ℤ) - t' + 1) else 0 := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun u _ ↦ ?_
        by_cases hlt : t' < e u
        · have hite : (if 0 ≤ u.val ∧ t' < e u then
              ((N + u.val : ℤ) - t' + 1) else 0) = ((N + u.val : ℤ) - t' + 1) := by
            split_ifs <;> first | rfl | omega
          rw [hite, show min (e u) (t' + 1) = t' + 1 by omega,
            show min (e u) t' = t' by omega, Finset.sum_range_succ]
        · have hite : (if 0 ≤ u.val ∧ t' < e u then
              ((N + u.val : ℤ) - t' + 1) else 0) = 0 := by
            split_ifs <;> first | rfl | omega
          rw [hite, add_zero, show min (e u) (t' + 1) = e u by omega,
            show min (e u) t' = e u by omega]
      linarith
  have hfinal := ht_ind c0
  have heq_c0 : interpExp e c0 (N + 1) = e := by
    funext u; simp only [interpExp]
    have hnot : ¬ (N + 1 ≤ u.val) := by omega
    simp only [hnot, ↓reduceIte]
    exact Nat.min_eq_left (hle_c0 u)
  rw [heq_c0] at hfinal
  refine ⟨hfinal.1, ?_⟩
  rw [hfinal.2]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [Nat.min_eq_left (hle_c0 u)]

private lemma frameSubmodule_ses {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    (e : Fin (N + 1) → ℕ) :
    ThreeTermComplex.IsShortExact
      (cechMap (frameSubmodule F N e).inclusion)
      (cechMap (gradedQuotMk (frameSubmodule F N e))) :=
  cechComplex_isShortExact
    (frameSubmodule F N e).inclusion
    (gradedQuotMk (frameSubmodule F N e))
    (fun _ _ _ h ↦ Subtype.ext h)
    (fun _ x ↦ by
      change Submodule.Quotient.mk x.val = 0
      rw [Submodule.Quotient.mk_eq_zero]; exact x.property)
    (fun _ y hy ↦ by
      change Submodule.Quotient.mk y = 0 at hy
      rw [Submodule.Quotient.mk_eq_zero] at hy
      exact ⟨⟨y, hy⟩, rfl⟩)
    (fun i k c ↦ by
      obtain ⟨y, rfl⟩ := Submodule.Quotient.mk_surjective _ c
      refine ⟨0, (symCotangent N).castPiece (by omega) y, ?_⟩
      change (gradedQuotMk (frameSubmodule F N e)).map _ _ =
        (gradedQuot (frameSubmodule F N e)).actPow i 0 _
          ((gradedQuotMk (frameSubmodule F N e)).map _ y)
      rw [(gradedQuotMk (frameSubmodule F N e)).map_castPiece,
        GradedP2Module.actPow_zero])

/-- Any compatible vanishing-order filtration `frameSubmodule F N e` has finite-dimensional Čech
cohomology in every degree. -/
theorem isFiniteCohomology_frameSubmodule {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e) :
    (cechComplex (frameSubmodule F N e).toModule).IsFiniteCohomology :=
  (frameSubmodule_finite_and_euler F N he).1

/-- The quotient `symCotangent N / frameSubmodule F N e` has finite-dimensional Čech cohomology
for every compatible exponent profile `e`. -/
theorem isFiniteCohomology_frameQuot {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e) :
    (cechComplex (gradedQuot (frameSubmodule F N e))).IsFiniteCohomology :=
  ThreeTermComplex.isFiniteCohomology_right (frameSubmodule_ses F N e)
    (isFiniteCohomology_frameSubmodule F N he)
    (isFiniteCohomology_symCotangent N)

/-- Exact Čech Euler characteristic of the quotient `symCotangent N / frameSubmodule F N e` for
any compatible exponent profile `e`. -/
theorem eulerChar_frameQuot {a : Fin 3 → ℂ} (F : LinearFrame a) (N : ℕ)
    {e : Fin (N + 1) → ℕ} (he : IsCompatExp N e) :
    (cechComplex (gradedQuot (frameSubmodule F N e))).eulerChar =
      ∑ u : Fin (N + 1), ∑ t ∈ Finset.range (e u),
        ((N + u.val : ℤ) - t + 1) := by
  have hchi := ThreeTermComplex.eulerChar_ses (frameSubmodule_ses F N e)
    (isFiniteCohomology_frameSubmodule F N he)
    (isFiniteCohomology_symCotangent N)
    (isFiniteCohomology_frameQuot F N he)
  have hsub := (frameSubmodule_finite_and_euler F N he).2
  linarith

/-! ### Rational-weight single-line orbifold filtration and its Euler characteristic -/

/-- The rational-weight orbifold vanishing exponent `c_a = ⌈p(N - a) / d⌉` along a line for
symmetric degree `N` and rational weight `p / d`. -/
@[expose] def orbifoldExp (N p d : ℕ) (a : Fin (N + 1)) : ℕ :=
  (p * (N - a.val) + d - 1) / d

/-- Definitional unfolding of `orbifoldExp`. -/
theorem orbifoldExp_def (N p d : ℕ) (a : Fin (N + 1)) :
    orbifoldExp N p d a = (p * (N - a.val) + d - 1) / d := rfl

@[simp] theorem orbifoldExp_zero (p d : ℕ) (a : Fin 1) : orbifoldExp 0 p d a = 0 := by
  have ha : a.val = 0 := by omega
  simp only [orbifoldExp, ha, Nat.sub_zero, mul_zero, zero_add]
  cases d with
  | zero => simp
  | succ d => exact Nat.div_eq_of_lt (by omega)

theorem orbifoldExp_antitone (N p d : ℕ) : Antitone (orbifoldExp N p d) := by
  intro a b hab
  have hmul : p * (N - b.val) ≤ p * (N - a.val) := Nat.mul_le_mul_left p (by omega)
  exact Nat.div_le_div_right (by omega)

theorem orbifoldExp_compat (N p d : ℕ) (hd : 0 < d) (hpd : p ≤ d) :
    IsCompatExp N (orbifoldExp N p d) := by
  intro a
  simp only [orbifoldExp, Fin.val_castSucc, Fin.val_succ]
  have hle : p * (N - a.val) + d - 1 ≤ p * (N - (a.val + 1)) + d - 1 + d := by
    have hsub : N - a.val = (N - (a.val + 1)) + 1 := by omega
    rw [hsub, mul_add, mul_one]
    omega
  calc
    (p * (N - a.val) + d - 1) / d
      ≤ (p * (N - (a.val + 1)) + d - 1 + d) / d := Nat.div_le_div_right hle
    _ = (p * (N - (a.val + 1)) + d - 1) / d + 1 := Nat.add_div_right _ hd

theorem orbifoldExp_le_zero (N p d : ℕ) (a : Fin (N + 1)) :
    orbifoldExp N p d a ≤ orbifoldExp N p d ⟨0, by omega⟩ :=
  orbifoldExp_antitone N p d (Fin.zero_le a)

/-- The canonical intrinsic single-line orbifold filtration submodule `H_{N, p, d}(a) ⊆
symCotangent N`. -/
@[expose] noncomputable def lineFiltrationSubmodule {a : Fin 3 → ℂ} (ha : a ≠ 0)
    (N p d : ℕ) : GradedP2Submodule (symCotangent N) :=
  frameSubmodule (linearFrameOfNeZero ha) N (orbifoldExp N p d)

theorem lineFiltrationSubmodule_eq_frameSubmodule {a : Fin 3 → ℂ} (ha : a ≠ 0)
    (F : LinearFrame a) (N p d : ℕ) :
    lineFiltrationSubmodule ha N p d = frameSubmodule F N (orbifoldExp N p d) :=
  frameSubmodule_eq_of_antitone (linearFrameOfNeZero ha) F N (orbifoldExp N p d)
    (orbifoldExp_antitone N p d)

/-- The single-line quotient module `Q_{N, p, d}(a) = symCotangent N / H_{N, p, d}(a)`. -/
@[expose] noncomputable def lineFiltrationQuot {a : Fin 3 → ℂ} (ha : a ≠ 0) (N p d : ℕ) :
    GradedP2Module :=
  gradedQuot (lineFiltrationSubmodule ha N p d)

/-- Definitional unfolding of `lineFiltrationQuot`. -/
theorem lineFiltrationQuot_def {a : Fin 3 → ℂ} (ha : a ≠ 0) (N p d : ℕ) :
    lineFiltrationQuot ha N p d = gradedQuot (lineFiltrationSubmodule ha N p d) := rfl

theorem isFiniteCohomology_lineFiltrationSubmodule {a : Fin 3 → ℂ} (ha : a ≠ 0)
    (N p d : ℕ) (hd : 0 < d) (hpd : p ≤ d) :
    (cechComplex (lineFiltrationSubmodule ha N p d).toModule).IsFiniteCohomology :=
  isFiniteCohomology_frameSubmodule (linearFrameOfNeZero ha) N (orbifoldExp_compat N p d hd hpd)

theorem isFiniteCohomology_lineFiltrationQuot {a : Fin 3 → ℂ} (ha : a ≠ 0)
    (N p d : ℕ) (hd : 0 < d) (hpd : p ≤ d) :
    (cechComplex (lineFiltrationQuot ha N p d)).IsFiniteCohomology :=
  isFiniteCohomology_frameQuot (linearFrameOfNeZero ha) N (orbifoldExp_compat N p d hd hpd)

theorem eulerChar_lineFiltrationQuot {a : Fin 3 → ℂ} (ha : a ≠ 0)
    (N p d : ℕ) (hd : 0 < d) (hpd : p ≤ d) :
    (cechComplex (lineFiltrationQuot ha N p d)).eulerChar =
      ∑ u : Fin (N + 1), ∑ t ∈ Finset.range (orbifoldExp N p d u),
        ((N + u.val : ℤ) - t + 1) :=
  eulerChar_frameQuot (linearFrameOfNeZero ha) N (orbifoldExp_compat N p d hd hpd)

theorem mem_lineFiltrationSubmodule_iff_frame {a : Fin 3 → ℂ} (ha : a ≠ 0) (F : LinearFrame a)
    (N p d : ℕ) (k : ℤ) (f : (symCotangent N).piece k) :
    f ∈ (lineFiltrationSubmodule ha N p d).sub k ↔
      ∀ idx : TriIndex N,
        F.form 0 ^ orbifoldExp N p d ⟨triA idx, by have := triA_add_triB_add_triC idx; omega⟩ ∣
          frameCoeffOf F f idx := by
  rw [lineFiltrationSubmodule_eq_frameSubmodule ha F N p d]; rfl

example : IsCompatExp 2 (orbifoldExp 2 3 3) := orbifoldExp_compat 2 3 3 (by omega) le_rfl

end PaperLib.Geometry.ComplexGeometricAnalysis

end
