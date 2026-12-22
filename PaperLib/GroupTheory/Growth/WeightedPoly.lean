module

public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Equiv
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Monad
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Rat.Cast.Defs

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Degree.Operations
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weighted-Degree Multivariate Polynomials, Discrete Antiderivatives, and Graded Parts

This module develops an elementary toolkit on `MvPolynomial σ ℚ` supporting the construction of
Hall multiplication polynomials on finitely generated torsion-free nilpotent groups and their
associated graded Carnot group laws.

## Main declarations

* `PaperLib.GroupTheory.Growth.HasWeightedDeg`: predicate stating that every monomial in the
  support of `p : MvPolynomial σ ℚ` has weighted degree at most `D` under `wt : σ → ℕ`.
* `PaperLib.GroupTheory.Growth.hasWeightedDeg_bind₁` and
  `PaperLib.GroupTheory.Growth.hasWeightedDeg_bind₁_drop`: weighted-degree bounds under polynomial
  substitution, including degree drops when a distinguished subset of variables is weight-dropped.
* `PaperLib.GroupTheory.Growth.mvPoly_eq_of_nat_eval`: two polynomials in `MvPolynomial σ ℚ`
  (with `[Finite σ]`) agreeing on all `ℕ`-valued inputs are equal.
* `PaperLib.GroupTheory.Growth.poly_int_of_nat_eval`: a univariate polynomial `p : Polynomial ℚ`
  taking integer values on all `ℕ` takes integer values on all `ℤ`.
* `PaperLib.GroupTheory.Growth.discreteAntideriv`: explicit discrete antiderivative on
  `MvPolynomial (Option σ) ℚ` increasing weighted degree by `wt none`.
* `PaperLib.GroupTheory.Growth.topWeightedPart` and
  `PaperLib.GroupTheory.Growth.topWeightedPart_bind₁`: homogeneous top weighted-degree component
  and its compatibility with substitution.
-/

public section

namespace PaperLib.GroupTheory.Growth

section WeightedDegree

/-- The weighted degree of a monomial `m : σ →₀ ℕ` with respect to weights `wt : σ → ℕ`. -/
@[expose] def monoWeight {σ : Type*} (wt : σ → ℕ) (m : σ →₀ ℕ) : ℕ :=
  m.sum fun i k ↦ k * wt i

lemma monoWeight_def {σ : Type*} (wt : σ → ℕ) (m : σ →₀ ℕ) :
    monoWeight wt m = m.sum fun i k ↦ k * wt i := rfl

@[simp] lemma monoWeight_zero {σ : Type*} (wt : σ → ℕ) : monoWeight wt 0 = 0 := by
  simp [monoWeight]

@[simp] lemma monoWeight_single {σ : Type*} (wt : σ → ℕ) (i : σ) (k : ℕ) :
    monoWeight wt (Finsupp.single i k) = k * wt i := by
  simp [monoWeight]

@[simp] lemma monoWeight_add {σ : Type*} (wt : σ → ℕ) (m₁ m₂ : σ →₀ ℕ) :
    monoWeight wt (m₁ + m₂) = monoWeight wt m₁ + monoWeight wt m₂ := by
  classical
  simp only [monoWeight]
  rw [Finsupp.sum_add_index']
  · intro _; simp
  · intro _ _ _; ring

lemma monoWeight_smul {σ : Type*} (wt : σ → ℕ) (k : ℕ) (m : σ →₀ ℕ) :
    monoWeight wt (k • m) = k * monoWeight wt m := by
  induction k with
  | zero => simp [monoWeight_zero]
  | succ k ih =>
    rw [succ_nsmul, monoWeight_add, ih]
    ring

/-- Every monomial in `p.support` has weighted degree at most `D` under `wt`. -/
@[expose] def HasWeightedDeg {σ : Type*} (wt : σ → ℕ) (D : ℕ) (p : MvPolynomial σ ℚ) : Prop :=
  ∀ m ∈ p.support, monoWeight wt m ≤ D

lemma HasWeightedDeg.mono {σ : Type*} {wt : σ → ℕ} {D₁ D₂ : ℕ} {p : MvPolynomial σ ℚ}
    (h : HasWeightedDeg wt D₁ p) (hD : D₁ ≤ D₂) : HasWeightedDeg wt D₂ p :=
  fun m hm ↦ (h m hm).trans hD

lemma hasWeightedDeg_zero {σ : Type*} (wt : σ → ℕ) (D : ℕ) :
    HasWeightedDeg wt D (0 : MvPolynomial σ ℚ) := by
  intro m hm
  simp at hm

lemma hasWeightedDeg_monomial {σ : Type*} (wt : σ → ℕ) {D : ℕ} {m : σ →₀ ℕ} (c : ℚ)
    (hm : monoWeight wt m ≤ D) : HasWeightedDeg wt D (MvPolynomial.monomial m c) := by
  intro m' hm'
  have heq : m' = m := Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hm')
  subst heq
  exact hm

lemma hasWeightedDeg_C {σ : Type*} (wt : σ → ℕ) (D : ℕ) (c : ℚ) :
    HasWeightedDeg wt D (MvPolynomial.C c) := by
  rw [MvPolynomial.C_apply]
  exact hasWeightedDeg_monomial wt c (by simp [monoWeight_zero])

lemma hasWeightedDeg_X {σ : Type*} (wt : σ → ℕ) (i : σ) :
    HasWeightedDeg wt (wt i) (MvPolynomial.X i) := by
  intro m hm
  rw [MvPolynomial.support_X, Finset.mem_singleton] at hm
  subst hm
  simp [monoWeight_single]

lemma hasWeightedDeg_add {σ : Type*} {wt : σ → ℕ} {D : ℕ} {p q : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) (hq : HasWeightedDeg wt D q) :
    HasWeightedDeg wt D (p + q) := by
  classical
  intro m hm
  rcases Finset.mem_union.mp (MvPolynomial.support_add hm) with h1 | h2
  · exact hp m h1
  · exact hq m h2

lemma hasWeightedDeg_neg {σ : Type*} {wt : σ → ℕ} {D : ℕ} {p : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) : HasWeightedDeg wt D (-p) := by
  intro m hm
  rw [MvPolynomial.support_neg] at hm
  exact hp m hm

lemma hasWeightedDeg_sub {σ : Type*} {wt : σ → ℕ} {D : ℕ} {p q : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) (hq : HasWeightedDeg wt D q) :
    HasWeightedDeg wt D (p - q) := by
  rw [sub_eq_add_neg]
  exact hasWeightedDeg_add hp (hasWeightedDeg_neg hq)

lemma hasWeightedDeg_smul {σ : Type*} {wt : σ → ℕ} {D : ℕ} (c : ℚ) {p : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) : HasWeightedDeg wt D (c • p) := by
  intro m hm
  have hmem : m ∈ p.support := by
    rw [MvPolynomial.mem_support_iff] at hm ⊢
    rw [show (c • p).coeff m = c • p.coeff m from rfl, smul_eq_mul] at hm
    exact right_ne_zero_of_mul hm
  exact hp m hmem

lemma hasWeightedDeg_sum {σ ι : Type*} {wt : σ → ℕ} {D : ℕ} (s : Finset ι)
    (f : ι → MvPolynomial σ ℚ) (hf : ∀ i ∈ s, HasWeightedDeg wt D (f i)) :
    HasWeightedDeg wt D (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasWeightedDeg_zero wt D
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact hasWeightedDeg_add (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasWeightedDeg_mul {σ : Type*} {wt : σ → ℕ} {D₁ D₂ : ℕ} {p q : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D₁ p) (hq : HasWeightedDeg wt D₂ q) :
    HasWeightedDeg wt (D₁ + D₂) (p * q) := by
  classical
  intro m hm
  have hmem := MvPolynomial.support_mul p q hm
  rw [Finset.mem_add] at hmem
  rcases hmem with ⟨m₁, hm₁, m₂, hm₂, rfl⟩
  rw [monoWeight_add]
  exact Nat.add_le_add (hp m₁ hm₁) (hq m₂ hm₂)

lemma hasWeightedDeg_pow {σ : Type*} {wt : σ → ℕ} {D : ℕ} {p : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) (k : ℕ) : HasWeightedDeg wt (k * D) (p ^ k) := by
  induction k with
  | zero =>
    rw [pow_zero, zero_mul]
    simpa using hasWeightedDeg_C wt 0 1
  | succ k ih =>
    rw [pow_succ, Nat.succ_mul]
    exact hasWeightedDeg_mul ih hp

lemma hasWeightedDeg_prod {σ ι : Type*} {wt : σ → ℕ} (s : Finset ι)
    (D : ι → ℕ) (f : ι → MvPolynomial σ ℚ) (hf : ∀ i ∈ s, HasWeightedDeg wt (D i) (f i)) :
    HasWeightedDeg wt (∑ i ∈ s, D i) (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty, Finset.sum_empty]
    simpa using hasWeightedDeg_C wt 0 1
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact hasWeightedDeg_mul (hf a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

lemma hasWeightedDeg_rename {σ τ : Type*} {wt : σ → ℕ} {wt' : τ → ℕ} {D : ℕ}
    (f : σ → τ) (hf : ∀ i, wt' (f i) ≤ wt i) {p : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) :
    HasWeightedDeg wt' D (MvPolynomial.rename f p) := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine hasWeightedDeg_sum _ _ fun m hm ↦ ?_
  rw [MvPolynomial.rename_monomial]
  refine hasWeightedDeg_monomial wt' _ ?_
  have hle : monoWeight wt' (Finsupp.mapDomain f m) ≤ monoWeight wt m := by
    simp only [monoWeight]
    rw [Finsupp.sum_mapDomain_index (by simp) (by intros; ring)]
    exact Finset.sum_le_sum fun i _ ↦ Nat.mul_le_mul_left _ (hf i)
  exact hle.trans (hp m hm)

lemma hasWeightedDeg_bind₁ {σ τ : Type*} {wt : σ → ℕ} {wt' : τ → ℕ} {D : ℕ}
    {f : σ → MvPolynomial τ ℚ} (hf : ∀ i, HasWeightedDeg wt' (wt i) (f i))
    {p : MvPolynomial σ ℚ} (hp : HasWeightedDeg wt D p) :
    HasWeightedDeg wt' D (MvPolynomial.aeval f p) := by
  classical
  rw [MvPolynomial.as_sum p, map_sum]
  refine hasWeightedDeg_sum _ _ fun m hm ↦ ?_
  rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
  have hprod : HasWeightedDeg wt' (monoWeight wt m) (m.prod fun i k ↦ f i ^ k) := by
    simpa [monoWeight, Finsupp.prod, Finsupp.sum] using
      hasWeightedDeg_prod m.support (fun i ↦ m i * wt i) (fun i ↦ f i ^ m i)
        (fun i _ ↦ hasWeightedDeg_pow (hf i) (m i))
  have hcm := hasWeightedDeg_mul (hasWeightedDeg_C wt' 0 (p.coeff m)) hprod
  rw [zero_add] at hcm
  exact hcm.mono (hp m hm)

/-- Weight-drop under substitution: if every monomial of `p` uses at least one variable in `S`, and
every `f i` for `i ∈ S` drops weighted degree by at least `c` (vanishing when `wt i < c`), then
`aeval f p` drops weighted degree by `c` (and vanishes when `D < c`). -/
lemma hasWeightedDeg_bind₁_drop {σ τ : Type*} {wt : σ → ℕ} {wt' : τ → ℕ} {D c : ℕ}
    {S : Set σ} {f : σ → MvPolynomial τ ℚ}
    (hf : ∀ i, HasWeightedDeg wt' (wt i) (f i))
    (hf_drop : ∀ i ∈ S, (wt i < c → f i = 0) ∧ (c ≤ wt i → HasWeightedDeg wt' (wt i - c) (f i)))
    {p : MvPolynomial σ ℚ} (hp : HasWeightedDeg wt D p)
    (hp_S : ∀ m ∈ p.support, ∃ i ∈ S, 0 < m i) :
    (D < c → MvPolynomial.aeval f p = 0) ∧
      (c ≤ D → HasWeightedDeg wt' (D - c) (MvPolynomial.aeval f p)) := by
  classical
  have hterm : ∀ m ∈ p.support,
      (D < c → MvPolynomial.C (p.coeff m) * (m.prod fun i k ↦ f i ^ k) = 0) ∧
      (c ≤ D → HasWeightedDeg wt' (D - c)
        (MvPolynomial.C (p.coeff m) * (m.prod fun i k ↦ f i ^ k))) := by
    intro m hm
    obtain ⟨i₀, hi₀S, hi₀pos⟩ := hp_S m hm
    have hi₀_supp : i₀ ∈ m.support := Finsupp.mem_support_iff.mpr (Nat.pos_iff_ne_zero.mp hi₀pos)
    have hwt_m : monoWeight wt m ≤ D := hp m hm
    by_cases hlt : wt i₀ < c
    · have hzero : f i₀ = 0 := (hf_drop i₀ hi₀S).1 hlt
      have hprod0 : (m.prod fun i k ↦ f i ^ k) = 0 := by
        rw [Finsupp.prod]
        exact Finset.prod_eq_zero hi₀_supp (by rw [hzero, zero_pow (Nat.pos_iff_ne_zero.mp hi₀pos)])
      rw [hprod0, mul_zero]
      exact ⟨fun _ ↦ rfl, fun _ ↦ hasWeightedDeg_zero wt' (D - c)⟩
    · push Not at hlt
      have hwt_i0_le : wt i₀ ≤ monoWeight wt m := by
        have h1 : m i₀ * wt i₀ ≤ ∑ i ∈ m.support, m i * wt i :=
          Finset.single_le_sum (f := fun i ↦ m i * wt i) (fun _ _ ↦ Nat.zero_le _) hi₀_supp
        have h2 : wt i₀ ≤ m i₀ * wt i₀ := Nat.le_mul_of_pos_left (wt i₀) hi₀pos
        exact h2.trans h1
      have hcD : c ≤ D := hlt.trans (hwt_i0_le.trans hwt_m)
      refine ⟨fun hDc ↦ (Nat.not_lt.mpr hcD hDc).elim, fun _ ↦ ?_⟩
      let Dfn (i : σ) : ℕ := if i = i₀ then m i₀ * wt i₀ - c else m i * wt i
      have hprod_deg : HasWeightedDeg wt' (∑ i ∈ m.support, Dfn i)
          (m.prod fun i k ↦ f i ^ k) := by
        rw [Finsupp.prod]
        refine hasWeightedDeg_prod m.support Dfn (fun i ↦ f i ^ m i) fun i _ ↦ ?_
        by_cases hi : i = i₀
        · rw [hi]
          simp only [Dfn, ↓reduceIte]
          rw [← Nat.sub_add_cancel hi₀pos, pow_succ]
          have h1 := hasWeightedDeg_pow (hf i₀) (m i₀ - 1)
          have h2 := (hf_drop i₀ hi₀S).2 hlt
          have h3 := hasWeightedDeg_mul h1 h2
          refine h3.mono ?_
          have hsub : (m i₀ - 1) * wt i₀ + (wt i₀ - c) ≤ (m i₀ - 1 + 1) * wt i₀ - c := by
            rw [Nat.add_mul, one_mul]
            omega
          exact hsub
        · simp only [Dfn, hi, ↓reduceIte]
          exact hasWeightedDeg_pow (hf i) (m i)
      have hsum_le : ∑ i ∈ m.support, Dfn i ≤ D - c := by
        have hsum_add : (∑ i ∈ m.support, Dfn i) + c = monoWeight wt m := by
          rw [← Finset.add_sum_erase _ _ hi₀_supp,
            show monoWeight wt m = m i₀ * wt i₀ + ∑ i ∈ m.support.erase i₀, m i * wt i from
              (Finset.add_sum_erase m.support (fun i ↦ m i * wt i) hi₀_supp).symm]
          have hcongr : ∑ i ∈ m.support.erase i₀, Dfn i =
              ∑ i ∈ m.support.erase i₀, m i * wt i :=
            Finset.sum_congr rfl fun i hi ↦ by
              simp [Dfn, (Finset.mem_erase.mp hi).1]
          rw [hcongr]
          simp only [Dfn, ↓reduceIte]
          have hge : c ≤ m i₀ * wt i₀ := hlt.trans (Nat.le_mul_of_pos_left _ hi₀pos)
          omega
        omega
      have hcm := hasWeightedDeg_mul (hasWeightedDeg_C wt' 0 (p.coeff m)) hprod_deg
      rw [zero_add] at hcm
      exact hcm.mono hsum_le
  constructor
  · intro hDc
    rw [MvPolynomial.as_sum p, map_sum]
    exact Finset.sum_eq_zero fun m hm ↦ by
      rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
      exact (hterm m hm).1 hDc
  · intro hcD
    rw [MvPolynomial.as_sum p, map_sum]
    refine hasWeightedDeg_sum _ _ fun m hm ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq]
    exact (hterm m hm).2 hcD

end WeightedDegree

section NatEvalUniqueness

private lemma poly_eq_zero_of_nat_eval (r : Polynomial ℚ)
    (hr : ∀ k : ℕ, r.eval (k : ℚ) = 0) : r = 0 := by
  by_contra hne
  let s : Finset ℚ := (Finset.range (r.natDegree + 1)).image (Nat.cast : ℕ → ℚ)
  have hsub : s ⊆ r.roots.toFinset := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨k, _, rfl⟩
    exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hne).mpr (hr k))
  have hcard_s : s.card = r.natDegree + 1 := by
    rw [Finset.card_image_of_injective _ Nat.cast_injective, Finset.card_range]
  have hle : s.card ≤ r.natDegree :=
    (Finset.card_le_card hsub).trans
      ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' r))
  omega

private lemma mvPoly_eq_zero_of_nat_eval_fin :
    ∀ {n : ℕ} (p : MvPolynomial (Fin n) ℚ),
      (∀ v : Fin n → ℕ, MvPolynomial.eval (fun i ↦ (v i : ℚ)) p = 0) → p = 0
  | 0, p, hp => by
    have h0 := hp Fin.elim0
    have hp_eq : p = MvPolynomial.C (p.coeff 0) := by
      ext m
      have hm0 : m = 0 := Subsingleton.elim m 0
      subst hm0
      simp [MvPolynomial.coeff_C]
    rw [hp_eq, MvPolynomial.eval_C] at h0
    rw [hp_eq, h0, map_zero]
  | n + 1, p, hp => by
    let q : Polynomial (MvPolynomial (Fin n) ℚ) := MvPolynomial.finSuccEquiv ℚ n p
    have hq0 : q = 0 := by
      refine AddMonoidAlgebra.ext_iff.mpr (Finsupp.ext fun d ↦ ?_)
      change q.coeff d = 0
      refine mvPoly_eq_zero_of_nat_eval_fin (q.coeff d) fun v ↦ ?_
      let r : Polynomial ℚ := q.map (MvPolynomial.eval (fun i ↦ (v i : ℚ)))
      have hr_zero : r = 0 := by
        refine poly_eq_zero_of_nat_eval r fun k ↦ ?_
        let kv : Fin (n + 1) → ℕ := Fin.cons k v
        have hev : r.eval (k : ℚ) =
            MvPolynomial.eval (fun i : Fin (n + 1) ↦ (kv i : ℚ)) p := by
          dsimp only [r, q, kv]
          rw [← MvPolynomial.eval_eq_eval_mv_eval']
          have harg : Fin.cons (k : ℚ) (fun i ↦ (v i : ℚ)) = fun i ↦ (kv i : ℚ) := by
            funext i
            refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [kv]
          rw [harg]
        rw [hev]
        exact hp kv
      have hcoeff : r.coeff d = 0 := by rw [hr_zero, Polynomial.coeff_zero]
      simpa [r] using hcoeff
    exact (MvPolynomial.finSuccEquiv ℚ n).injective (by simpa [q] using hq0)

/-- Two polynomials in `MvPolynomial σ ℚ` (over a finite variable type `σ`) agreeing on all
natural-number inputs are equal. -/
theorem mvPoly_eq_of_nat_eval {σ : Type*} [Finite σ] {p q : MvPolynomial σ ℚ}
    (h : ∀ v : σ → ℕ, MvPolynomial.eval (fun i ↦ (v i : ℚ)) p =
      MvPolynomial.eval (fun i ↦ (v i : ℚ)) q) : p = q := by
  let _ : Fintype σ := Fintype.ofFinite σ
  let e : σ ≃ Fin (Fintype.card σ) := Fintype.equivFin σ
  suffices h0 : MvPolynomial.rename e (p - q) = 0 by
    have hsub : p - q = 0 := (MvPolynomial.renameEquiv ℚ e).injective (by simpa using h0)
    exact sub_eq_zero.mp hsub
  refine mvPoly_eq_zero_of_nat_eval_fin (MvPolynomial.rename e (p - q)) fun v ↦ ?_
  rw [MvPolynomial.eval_rename, map_sub]
  have heq := h (v ∘ e)
  simpa [Function.comp_def] using sub_eq_zero.mpr heq

end NatEvalUniqueness

section BinomPolyAndAntideriv

/-- The binomial polynomial $\binom{X}{d} \in \mathbb{Q}[X]$, defined recursively. -/
@[expose] noncomputable def binomPoly : ℕ → Polynomial ℚ
  | 0 => 1
  | d + 1 => Polynomial.C ((d + 1 : ℚ)⁻¹) * (binomPoly d * (Polynomial.X - Polynomial.C (d : ℚ)))

lemma binomPoly_eval_nat (d n : ℕ) :
    (binomPoly d).eval (n : ℚ) = (Nat.choose n d : ℚ) := by
  induction d with
  | zero => simp [binomPoly]
  | succ d ih =>
    simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih]
    have hch : (Nat.choose n (d + 1) : ℚ) * (d + 1 : ℚ) =
        (Nat.choose n d : ℚ) * ((n : ℚ) - (d : ℚ)) := by
      by_cases hdn : d ≤ n
      · have hnat : Nat.choose n (d + 1) * (d + 1) = Nat.choose n d * (n - d) := by
          have := Nat.choose_succ_right_eq n d
          linarith
        have hq : ((Nat.choose n (d + 1) * (d + 1) : ℕ) : ℚ) =
            ((Nat.choose n d * (n - d) : ℕ) : ℚ) := by exact_mod_cast hnat
        push_cast [Nat.cast_sub hdn] at hq
        exact hq
      · have h1 : Nat.choose n (d + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        have h2 : Nat.choose n d = 0 := Nat.choose_eq_zero_of_lt (by omega)
        simp [h1, h2]
    have hd_ne : (d + 1 : ℚ) ≠ 0 := by positivity
    field_simp [hd_ne]
    linarith

lemma binomPoly_eval_neg_succ (d n : ℕ) :
    (binomPoly d).eval (-(n + 1 : ℚ)) = (-1 : ℚ) ^ d * (Nat.choose (n + d) d : ℚ) := by
  induction d with
  | zero => simp [binomPoly]
  | succ d ih =>
    simp only [binomPoly, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_X, Polynomial.eval_C, ih]
    have hnat : Nat.choose (n + (d + 1)) (d + 1) * (d + 1) =
        Nat.choose (n + d) d * (n + d + 1) := by
      have := Nat.add_one_mul_choose_eq (n + d) d
      rw [show n + (d + 1) = n + d + 1 by omega]
      linarith
    have hq : (Nat.choose (n + (d + 1)) (d + 1) : ℚ) * (d + 1 : ℚ) =
        (Nat.choose (n + d) d : ℚ) * ((n : ℚ) + (d : ℚ) + 1) := by
      exact_mod_cast hnat
    have hd_ne : (d + 1 : ℚ) ≠ 0 := by positivity
    rw [pow_succ]
    field_simp [hd_ne]
    nlinarith

lemma binomPoly_eval_int (d : ℕ) (z : ℤ) :
    ∃ m : ℤ, (binomPoly d).eval (z : ℚ) = (m : ℚ) := by
  cases z with
  | ofNat n =>
    refine ⟨(Nat.choose n d : ℤ), ?_⟩
    simpa using binomPoly_eval_nat d n
  | negSucc n =>
    refine ⟨(-1 : ℤ) ^ d * (Nat.choose (n + d) d : ℤ), ?_⟩
    have hcast : ((Int.negSucc n : ℤ) : ℚ) = -(n + 1 : ℚ) := by
      simp only [Int.cast_negSucc, Nat.cast_add, Nat.cast_one]
    rw [hcast, binomPoly_eval_neg_succ]
    push_cast
    rfl

lemma binomPoly_eval_zero (d : ℕ) :
    (binomPoly (d + 1)).eval (0 : ℚ) = 0 := by
  simpa using binomPoly_eval_nat (d + 1) 0

lemma binomPoly_natDegree_and_leadingCoeff (d : ℕ) :
    (binomPoly d).natDegree = d ∧ (binomPoly d).leadingCoeff = ((d.factorial : ℚ)⁻¹) := by
  induction d with
  | zero => simp [binomPoly]
  | succ d ih =>
    have hX : (Polynomial.X - Polynomial.C (d : ℚ) : Polynomial ℚ).natDegree = 1 :=
      Polynomial.natDegree_X_sub_C (d : ℚ)
    have hXlc : (Polynomial.X - Polynomial.C (d : ℚ) : Polynomial ℚ).leadingCoeff = 1 :=
      Polynomial.leadingCoeff_X_sub_C (d : ℚ)
    have hne_d : binomPoly d ≠ 0 := fun h ↦ by
      have := ih.2
      rw [h, Polynomial.leadingCoeff_zero] at this
      exact (inv_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero d))) this.symm
    have hne_X : (Polynomial.X - Polynomial.C (d : ℚ) : Polynomial ℚ) ≠ 0 :=
      Polynomial.X_sub_C_ne_zero (d : ℚ)
    have hprod_deg : (binomPoly d * (Polynomial.X - Polynomial.C (d : ℚ))).natDegree = d + 1 := by
      rw [Polynomial.natDegree_mul hne_d hne_X, ih.1, hX]
    have hprod_lc : (binomPoly d * (Polynomial.X - Polynomial.C (d : ℚ))).leadingCoeff =
        (d.factorial : ℚ)⁻¹ := by
      rw [Polynomial.leadingCoeff_mul, ih.2, hXlc, mul_one]
    have hinv_ne : ((d + 1 : ℚ)⁻¹) ≠ 0 := inv_ne_zero (by positivity)
    refine ⟨?_, ?_⟩
    · simp only [binomPoly]
      rw [Polynomial.natDegree_C_mul hinv_ne, hprod_deg]
    · simp only [binomPoly]
      rw [Polynomial.leadingCoeff_mul, Polynomial.leadingCoeff_C, hprod_lc,
        Nat.factorial_succ, Nat.cast_mul, mul_inv]
      push_cast
      ring

lemma binomPoly_natDegree (d : ℕ) : (binomPoly d).natDegree = d :=
  (binomPoly_natDegree_and_leadingCoeff d).1

lemma binomPoly_succ_comp_add_one (d : ℕ) :
    (binomPoly (d + 1)).comp (Polynomial.X + 1) - binomPoly (d + 1) = binomPoly d := by
  apply sub_eq_zero.mp
  refine poly_eq_zero_of_nat_eval _ fun n ↦ ?_
  simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
    Polynomial.eval_X, Polynomial.eval_one]
  rw [show (n : ℚ) + 1 = ((n + 1 : ℕ) : ℚ) by push_cast; ring,
    binomPoly_eval_nat, binomPoly_eval_nat, binomPoly_eval_nat, Nat.choose_succ_succ]
  push_cast
  ring

/-- Every univariate rational polynomial `p` is a `ℚ`-linear combination of `binomPoly d` for
`d ≤ p.natDegree`. -/
lemma exists_binomPoly_comb :
    ∀ (k : ℕ) (p : Polynomial ℚ), p.natDegree ≤ k →
      ∃ c : Fin (k + 1) → ℚ, p = ∑ d : Fin (k + 1), Polynomial.C (c d) * binomPoly d.val
  | 0, p, hp => by
    refine ⟨fun _ ↦ p.coeff 0, ?_⟩
    rw [Fin.sum_univ_one]
    have hdeg0 : p.natDegree = 0 := Nat.eq_zero_of_le_zero hp
    rw [Polynomial.eq_C_of_natDegree_eq_zero hdeg0]
    simp [binomPoly]
  | k + 1, p, hp => by
    let ctop : ℚ := p.coeff (k + 1) * ((k + 1).factorial : ℚ)
    let r : Polynomial ℚ := p - Polynomial.C ctop * binomPoly (k + 1)
    have hr_deg : r.natDegree ≤ k := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun m hm ↦ ?_
      rw [Polynomial.coeff_sub, Polynomial.coeff_C_mul]
      by_cases hmk : m = k + 1
      · subst hmk
        have hlc : (binomPoly (k + 1)).coeff (k + 1) = ((k + 1).factorial : ℚ)⁻¹ := by
          have h := (binomPoly_natDegree_and_leadingCoeff (k + 1)).2
          rw [Polynomial.leadingCoeff, binomPoly_natDegree (k + 1)] at h
          exact h
        rw [hlc]
        have hf : ((k + 1).factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
        dsimp only [ctop]
        field_simp [hf]
        ring
      · have hm_gt : k + 1 < m := by omega
        have h1 : p.coeff m = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (hp.trans_lt hm_gt)
        have h2 : (binomPoly (k + 1)).coeff m = 0 :=
          Polynomial.coeff_eq_zero_of_natDegree_lt ((binomPoly_natDegree (k + 1)).le.trans_lt hm_gt)
        simp [h1, h2]
    obtain ⟨c', hc'⟩ := exists_binomPoly_comb k r hr_deg
    refine ⟨Fin.snoc c' ctop, ?_⟩
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]
    rw [← hc']
    dsimp only [r]
    abel

private lemma eval_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (t : ℚ) :
    (∑ i ∈ s, f i).eval t = ∑ i ∈ s, (f i).eval t :=
  map_sum (Polynomial.evalRingHom t) f s

private lemma natDegree_sum_le_of_forall {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ)
    {D : ℕ} (hf : ∀ i ∈ s, (f i).natDegree ≤ D) : (∑ i ∈ s, f i).natDegree ≤ D := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (Polynomial.natDegree_add_le _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

/-- A univariate polynomial over `ℚ` that takes integer values at all natural numbers takes integer
values at all integers. -/
theorem poly_int_of_nat_eval (p : Polynomial ℚ)
    (hnat : ∀ n : ℕ, ∃ m : ℤ, p.eval (n : ℚ) = (m : ℚ)) :
    ∀ z : ℤ, ∃ m : ℤ, p.eval (z : ℚ) = (m : ℚ) := by
  obtain ⟨c, hc⟩ := exists_binomPoly_comb p.natDegree p le_rfl
  have hc_int : ∀ d : Fin (p.natDegree + 1), ∃ a : ℤ, c d = (a : ℚ) := by
    intro d
    induction hval : d.val using Nat.strong_induction_on generalizing d with
    | ind k ih =>
      obtain ⟨m, hm⟩ := hnat k
      rw [hc, eval_finset_sum_poly] at hm
      simp only [Polynomial.eval_mul, Polynomial.eval_C, binomPoly_eval_nat] at hm
      have hsplit : ∑ j : Fin (p.natDegree + 1), c j * (Nat.choose k j.val : ℚ) =
          c d + ∑ j ∈ Finset.univ.filter (fun j : Fin (p.natDegree + 1) ↦ j.val < k),
            c j * (Nat.choose k j.val : ℚ) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ d), hval, Nat.choose_self, Nat.cast_one,
          mul_one]
        congr 1
        refine (Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)).symm
        · have hlt : j.val < k := (Finset.mem_filter.mp hj).2
          exact Finset.mem_erase.mpr ⟨fun h ↦ by subst h; omega, Finset.mem_univ j⟩
        · have hne : j ≠ d := (Finset.mem_erase.mp hj).1
          have hnotlt : ¬ j.val < k := fun h ↦ hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ j, h⟩)
          have hgt : k < j.val :=
            lt_of_le_of_ne (not_lt.mp hnotlt) (fun h ↦ hne (Fin.ext (h.symm.trans hval.symm)))
          simp [Nat.choose_eq_zero_of_lt hgt]
      rw [hsplit] at hm
      have hprev_int : ∀ j ∈ Finset.univ.filter (fun j : Fin (p.natDegree + 1) ↦ j.val < k),
          ∃ b : ℤ, c j * (Nat.choose k j.val : ℚ) = (b : ℚ) := fun j hj ↦ by
        have hlt : j.val < k := (Finset.mem_filter.mp hj).2
        obtain ⟨a, ha⟩ := ih j.val hlt j rfl
        exact ⟨a * (Nat.choose k j.val : ℤ), by rw [ha]; push_cast; ring⟩
      choose b hb using hprev_int
      refine ⟨m - ∑ j ∈ (Finset.univ.filter
          (fun j : Fin (p.natDegree + 1) ↦ j.val < k)).attach, b j.val j.property, ?_⟩
      have hsum_eq : ∑ j ∈ Finset.univ.filter (fun j : Fin (p.natDegree + 1) ↦ j.val < k),
          c j * (Nat.choose k j.val : ℚ) =
          ((∑ j ∈ (Finset.univ.filter
            (fun j : Fin (p.natDegree + 1) ↦ j.val < k)).attach, b j.val j.property : ℤ) : ℚ) := by
        rw [Int.cast_sum, ← Finset.sum_attach]
        exact Finset.sum_congr rfl fun j _ ↦ hb j.val j.property
      rw [hsum_eq] at hm
      rw [Int.cast_sub]
      linarith
  intro z
  have hterm : ∀ d : Fin (p.natDegree + 1),
      ∃ b : ℤ, (Polynomial.C (c d) * binomPoly d.val).eval (z : ℚ) = (b : ℚ) := fun d ↦ by
    obtain ⟨a, ha⟩ := hc_int d
    obtain ⟨m, hm⟩ := binomPoly_eval_int d.val z
    refine ⟨a * m, ?_⟩
    rw [Polynomial.eval_mul, Polynomial.eval_C, ha, hm]
    push_cast
    rfl
  choose b hb using hterm
  refine ⟨∑ d : Fin (p.natDegree + 1), b d, ?_⟩
  conv_lhs => rw [hc]
  rw [eval_finset_sum_poly, Int.cast_sum]
  exact Finset.sum_congr rfl fun d _ ↦ hb d

/-- Univariate discrete antiderivative of `X ^ k`: a polynomial `antiPowPoly k : Polynomial ℚ` of
degree `k + 1` with `eval 0 = 0` and `eval (t + 1) - eval t = t ^ k`. -/
noncomputable def antiPowPoly (k : ℕ) : Polynomial ℚ :=
  let c := (exists_binomPoly_comb k (Polynomial.X ^ k) (by simp)).choose
  ∑ d : Fin (k + 1), Polynomial.C (c d) * binomPoly (d.val + 1)

lemma antiPowPoly_natDegree_le (k : ℕ) : (antiPowPoly k).natDegree ≤ k + 1 := by
  dsimp only [antiPowPoly]
  refine natDegree_sum_le_of_forall _ _ fun d _ ↦ ?_
  exact (Polynomial.natDegree_C_mul_le _ _).trans ((binomPoly_natDegree (d.val + 1)).le.trans
    (Nat.succ_le_succ (Nat.le_of_lt_succ d.isLt)))

lemma antiPowPoly_eval_zero (k : ℕ) : (antiPowPoly k).eval (0 : ℚ) = 0 := by
  dsimp only [antiPowPoly]
  rw [eval_finset_sum_poly]
  exact Finset.sum_eq_zero fun d _ ↦ by
    simp [binomPoly_eval_zero]

lemma antiPowPoly_eval_succ_sub (k : ℕ) (t : ℚ) :
    (antiPowPoly k).eval (t + 1) - (antiPowPoly k).eval t = t ^ k := by
  dsimp only [antiPowPoly]
  set c := (exists_binomPoly_comb k (Polynomial.X ^ k) (by simp)).choose
  have hc : (Polynomial.X : Polynomial ℚ) ^ k =
      ∑ d : Fin (k + 1), Polynomial.C (c d) * binomPoly d.val :=
    (exists_binomPoly_comb k (Polynomial.X ^ k) (by simp)).choose_spec
  rw [eval_finset_sum_poly, eval_finset_sum_poly, ← Finset.sum_sub_distrib]
  have hterm (d : Fin (k + 1)) :
      (Polynomial.C (c d) * binomPoly (d.val + 1)).eval (t + 1) -
        (Polynomial.C (c d) * binomPoly (d.val + 1)).eval t =
        (Polynomial.C (c d) * binomPoly d.val).eval t := by
    have hdiff := congrArg (Polynomial.eval t) (binomPoly_succ_comp_add_one d.val)
    simp only [Polynomial.eval_sub, Polynomial.eval_comp, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_one] at hdiff
    simp only [Polynomial.eval_mul, Polynomial.eval_C, ← mul_sub, hdiff]
  simp_rw [hterm, ← eval_finset_sum_poly, ← hc, Polynomial.eval_pow, Polynomial.eval_X]

/-- Lift a univariate rational polynomial `r : Polynomial ℚ` into `MvPolynomial (Option σ) ℚ` in
the distinguished variable `none`. -/
noncomputable def liftNone {σ : Type*} (r : Polynomial ℚ) : MvPolynomial (Option σ) ℚ :=
  r.eval₂ MvPolynomial.C (MvPolynomial.X none)

lemma hasWeightedDeg_liftNone {σ : Type*} {w₀ : ℕ} {wt : σ → ℕ} {r : Polynomial ℚ} {k : ℕ}
    (hr : r.natDegree ≤ k) :
    HasWeightedDeg (Option.elim' w₀ wt) (k * w₀) (liftNone (σ := σ) r) := by
  classical
  dsimp only [liftNone]
  rw [Polynomial.eval₂_eq_sum_range' (f := MvPolynomial.C) (x := MvPolynomial.X none)
    (n := k + 1) (Nat.lt_succ_of_le hr)]
  refine hasWeightedDeg_sum _ _ fun j hj ↦ ?_
  have hj_le : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have h1 := hasWeightedDeg_C (Option.elim' w₀ wt) 0 (r.coeff j)
  have h2 : HasWeightedDeg (Option.elim' w₀ wt) (j * w₀) ((MvPolynomial.X none :
      MvPolynomial (Option σ) ℚ) ^ j) := by
    simpa using hasWeightedDeg_pow (hasWeightedDeg_X (Option.elim' w₀ wt) none) j
  have h3 := hasWeightedDeg_mul h1 h2
  rw [zero_add] at h3
  exact h3.mono (Nat.mul_le_mul_right w₀ hj_le)

lemma eval_liftNone {σ : Type*} (r : Polynomial ℚ) (t : ℚ) (v : σ → ℚ) :
    MvPolynomial.eval (Option.elim' t v) (liftNone (σ := σ) r) = r.eval t := by
  classical
  dsimp only [liftNone]
  rw [Polynomial.eval₂_eq_sum_range, map_sum, Polynomial.eval_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp

/-- Explicit discrete antiderivative on `MvPolynomial (Option σ) ℚ` with respect to the
distinguished variable `none`. -/
noncomputable def discreteAntideriv {σ : Type*} (q : MvPolynomial (Option σ) ℚ) :
    MvPolynomial (Option σ) ℚ := by
  classical
  exact ∑ m ∈ q.support, MvPolynomial.C (q.coeff m) * liftNone (antiPowPoly (m none)) *
    ∏ i ∈ m.support.erase none, (MvPolynomial.X i) ^ (m i)

lemma hasWeightedDeg_discreteAntideriv {σ : Type*} {w₀ D : ℕ} {wt : σ → ℕ}
    {q : MvPolynomial (Option σ) ℚ} (hq : HasWeightedDeg (Option.elim' w₀ wt) D q) :
    HasWeightedDeg (Option.elim' w₀ wt) (D + w₀) (discreteAntideriv q) := by
  classical
  dsimp only [discreteAntideriv]
  refine hasWeightedDeg_sum _ _ fun m hm ↦ ?_
  have h1 := hasWeightedDeg_C (Option.elim' w₀ wt) 0 (q.coeff m)
  have h2 := hasWeightedDeg_liftNone (σ := σ) (w₀ := w₀) (wt := wt)
    (antiPowPoly_natDegree_le (m none))
  have h3 : HasWeightedDeg (Option.elim' w₀ wt)
      (∑ i ∈ m.support.erase none, m i * Option.elim' w₀ wt i)
      (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) :=
    hasWeightedDeg_prod (m.support.erase none) (fun i ↦ m i * Option.elim' w₀ wt i)
      (fun i ↦ (MvPolynomial.X i) ^ (m i)) (fun i _ ↦ hasWeightedDeg_pow (hasWeightedDeg_X _ i) _)
  have h12 := hasWeightedDeg_mul h1 h2
  rw [zero_add] at h12
  have h123 := hasWeightedDeg_mul h12 h3
  refine h123.mono ?_
  have hsplit : m none * w₀ + ∑ i ∈ m.support.erase none, m i * Option.elim' w₀ wt i =
      monoWeight (Option.elim' w₀ wt) m := by
    by_cases hnone : none ∈ m.support
    · simpa [monoWeight, Finsupp.sum] using
        Finset.add_sum_erase m.support (fun i ↦ m i * Option.elim' w₀ wt i) hnone
    · have h0 : m none = 0 := Finsupp.notMem_support_iff.mp hnone
      rw [h0, zero_mul, zero_add, Finset.erase_eq_of_notMem hnone]
      rfl
  have hmD : monoWeight (Option.elim' w₀ wt) m ≤ D := hq m hm
  have : (m none + 1) * w₀ + ∑ i ∈ m.support.erase none, m i * Option.elim' w₀ wt i =
      monoWeight (Option.elim' w₀ wt) m + w₀ := by
    rw [Nat.add_mul, one_mul, ← hsplit]; ring
  omega

lemma eval_discreteAntideriv_zero {σ : Type*} (q : MvPolynomial (Option σ) ℚ) (v : σ → ℚ) :
    MvPolynomial.eval (Option.elim' 0 v) (discreteAntideriv q) = 0 := by
  classical
  dsimp only [discreteAntideriv]
  rw [map_sum]
  exact Finset.sum_eq_zero fun m _ ↦ by
    simp only [map_mul, eval_liftNone, antiPowPoly_eval_zero, mul_zero, zero_mul]

lemma eval_discreteAntideriv_succ {σ : Type*} (q : MvPolynomial (Option σ) ℚ) (t : ℚ) (v : σ → ℚ) :
    MvPolynomial.eval (Option.elim' (t + 1) v) (discreteAntideriv q) -
      MvPolynomial.eval (Option.elim' t v) (discreteAntideriv q) =
      MvPolynomial.eval (Option.elim' t v) q := by
  classical
  dsimp only [discreteAntideriv]
  rw [map_sum, map_sum, ← Finset.sum_sub_distrib]
  conv_rhs => rw [MvPolynomial.as_sum q, map_sum]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have hprod_eq :
      MvPolynomial.eval (Option.elim' (t + 1) v)
          (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) =
        MvPolynomial.eval (Option.elim' t v)
          (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) := by
    rw [map_prod, map_prod]
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hne : i ≠ none := (Finset.mem_erase.mp hi).1
    cases i with
    | none => exact (hne rfl).elim
    | some j => simp
  simp only [map_mul, MvPolynomial.eval_C, eval_liftNone, hprod_eq]
  have hfact :
      q.coeff m * (antiPowPoly (m none)).eval (t + 1) *
          MvPolynomial.eval (Option.elim' t v)
            (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) -
        q.coeff m * (antiPowPoly (m none)).eval t *
          MvPolynomial.eval (Option.elim' t v)
            (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) =
      q.coeff m * ((antiPowPoly (m none)).eval (t + 1) - (antiPowPoly (m none)).eval t) *
        MvPolynomial.eval (Option.elim' t v)
          (∏ i ∈ m.support.erase none, (MvPolynomial.X i : MvPolynomial (Option σ) ℚ) ^ (m i)) := by
    ring
  rw [hfact, antiPowPoly_eval_succ_sub, MvPolynomial.eval_monomial, Finsupp.prod]
  by_cases hnone : none ∈ m.support
  · rw [← Finset.mul_prod_erase _ _ hnone]
    simp only [Option.elim'_none, map_prod, map_pow, MvPolynomial.eval_X, mul_assoc]
  · have h0 : m none = 0 := Finsupp.notMem_support_iff.mp hnone
    rw [h0, pow_zero, mul_one, Finset.erase_eq_of_notMem hnone]
    simp only [map_prod, map_pow, MvPolynomial.eval_X]

end BinomPolyAndAntideriv

section TopWeightedPart

/-- The homogeneous top weighted-degree-`D` part of `p : MvPolynomial σ ℚ`. -/
@[expose] noncomputable def topWeightedPart {σ : Type*} (wt : σ → ℕ) (D : ℕ)
    (p : MvPolynomial σ ℚ) : MvPolynomial σ ℚ := by
  classical
  exact ∑ m ∈ p.support.filter (fun m ↦ monoWeight wt m = D),
    MvPolynomial.monomial m (p.coeff m)

lemma topWeightedPart_def {σ : Type*} (wt : σ → ℕ) (D : ℕ)
    (p : MvPolynomial σ ℚ) :
    topWeightedPart wt D p =
      ∑ m ∈ p.support.filter (fun m ↦ monoWeight wt m = D),
        MvPolynomial.monomial m (p.coeff m) := by
  rfl

lemma coeff_topWeightedPart {σ : Type*} (wt : σ → ℕ) (D : ℕ) (p : MvPolynomial σ ℚ)
    (m : σ →₀ ℕ) :
    (topWeightedPart wt D p).coeff m = if monoWeight wt m = D then p.coeff m else 0 := by
  classical
  dsimp only [topWeightedPart]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  by_cases hD : monoWeight wt m = D
  · simp only [hD, ↓reduceIte]
    by_cases hm : m ∈ p.support
    · rw [Finset.sum_eq_single m]
      · simp
      · intro b _ hbm; simp [hbm.symm]
      · intro hnot
        exact (hnot (Finset.mem_filter.mpr ⟨hm, hD⟩)).elim
    · rw [Finset.sum_eq_zero]
      · exact (MvPolynomial.notMem_support_iff.mp hm).symm
      · intro b hb
        have hbm : b ≠ m := fun h ↦ hm (h ▸ (Finset.mem_filter.mp hb).1)
        simp [hbm.symm]
  · simp only [hD, ↓reduceIte]
    refine Finset.sum_eq_zero fun b hb ↦ ?_
    have hbm : b ≠ m := fun h ↦ hD (h ▸ (Finset.mem_filter.mp hb).2)
    simp [hbm.symm]

lemma support_topWeightedPart_subset {σ : Type*} (wt : σ → ℕ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    ∀ m ∈ (topWeightedPart wt D p).support, m ∈ p.support ∧ monoWeight wt m = D := by
  intro m hm
  rw [MvPolynomial.mem_support_iff, coeff_topWeightedPart] at hm
  split_ifs at hm with hD
  · exact ⟨MvPolynomial.mem_support_iff.mpr hm, hD⟩
  · exact (hm rfl).elim

lemma hasWeightedDeg_topWeightedPart {σ : Type*} (wt : σ → ℕ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    HasWeightedDeg wt D (topWeightedPart wt D p) := fun m hm ↦
  (support_topWeightedPart_subset wt D p m hm).2.le

lemma hasWeightedDeg_sub_topWeightedPart {σ : Type*} {wt : σ → ℕ} {D : ℕ} {p : MvPolynomial σ ℚ}
    (hp : HasWeightedDeg wt D p) :
    HasWeightedDeg wt (D - 1) (p - topWeightedPart wt D p) := by
  intro m hm
  rw [MvPolynomial.mem_support_iff,
    show (p - topWeightedPart wt D p).coeff m = p.coeff m - (topWeightedPart wt D p).coeff m from
      rfl,
    coeff_topWeightedPart] at hm
  by_cases hD : monoWeight wt m = D
  · simp [hD] at hm
  · simp only [hD, ↓reduceIte, sub_zero] at hm
    have hle := hp m (MvPolynomial.mem_support_iff.mpr hm)
    omega

lemma topWeightedPart_zero {σ : Type*} (wt : σ → ℕ) (D : ℕ) :
    topWeightedPart wt D (0 : MvPolynomial σ ℚ) = 0 := by
  ext m; simp [coeff_topWeightedPart]

lemma topWeightedPart_add {σ : Type*} (wt : σ → ℕ) (D : ℕ) (p q : MvPolynomial σ ℚ) :
    topWeightedPart wt D (p + q) = topWeightedPart wt D p + topWeightedPart wt D q := by
  ext m
  have h1 : (p + q).coeff m = p.coeff m + q.coeff m := rfl
  have h2 : (topWeightedPart wt D p + topWeightedPart wt D q).coeff m =
      (topWeightedPart wt D p).coeff m + (topWeightedPart wt D q).coeff m := rfl
  rw [coeff_topWeightedPart, h1, h2, coeff_topWeightedPart, coeff_topWeightedPart]
  split_ifs <;> ring

lemma topWeightedPart_X {σ : Type*} (wt : σ → ℕ) (i : σ) :
    topWeightedPart wt (wt i) (MvPolynomial.X i) = MvPolynomial.X i := by
  classical
  ext m
  rw [coeff_topWeightedPart]
  by_cases hm : m = Finsupp.single i 1
  · subst hm; simp [monoWeight_single]
  · have hX : (MvPolynomial.X i : MvPolynomial σ ℚ).coeff m = 0 := by
      rw [MvPolynomial.coeff_X]
      exact ite_eq_right hm
    simp [hX]

/-- Exact weighted homogeneity of `topWeightedPart` under real dilation `x i ↦ t ^ wt i * x i`. -/
lemma aeval_dilate_topWeightedPart {σ : Type*} {wt : σ → ℕ} {D : ℕ}
    (p : MvPolynomial σ ℚ) (t : ℝ) (x : σ → ℝ) :
    MvPolynomial.aeval (fun i ↦ t ^ wt i * x i) (topWeightedPart wt D p) =
      t ^ D * MvPolynomial.aeval x (topWeightedPart wt D p) := by
  classical
  dsimp only [topWeightedPart]
  rw [map_sum, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmD : monoWeight wt m = D := (Finset.mem_filter.mp hm).2
  simp only [MvPolynomial.aeval_monomial, Finsupp.prod, mul_pow, Finset.prod_mul_distrib]
  have hpow : (∏ i ∈ m.support, (t ^ wt i) ^ m i) = t ^ D := by
    rw [← hmD]
    simp only [monoWeight, Finsupp.sum]
    conv_lhs => arg 2; ext i; rw [← pow_mul, mul_comm (wt i) (m i)]
    rw [Finset.prod_pow_eq_pow_sum]
  rw [hpow]
  ring

/-- Polynomial dilation in a univariate scalar `t : Polynomial ℚ`: maps `p` to
`p(t ^ wt i * x i)` evaluated at `x : σ → ℚ`. -/
private noncomputable def dilateUnivar {σ : Type*} (wt : σ → ℕ) (x : σ → ℚ) :
    MvPolynomial σ ℚ →+* Polynomial ℚ :=
  MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ Polynomial.C (x i) * Polynomial.X ^ wt i)

private lemma coeff_finset_sum_poly {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) (d : ℕ) :
    (∑ i ∈ s, f i).coeff d = ∑ i ∈ s, (f i).coeff d :=
  map_sum (Polynomial.lcoeff ℚ d) f s

private lemma dilateUnivar_coeff_eq_top {σ : Type*} {wt : σ → ℕ} {D : ℕ} (x : σ → ℚ)
    {p : MvPolynomial σ ℚ} (hp : HasWeightedDeg wt D p) :
    (dilateUnivar wt x p).natDegree ≤ D ∧
      (dilateUnivar wt x p).coeff D = MvPolynomial.eval x (topWeightedPart wt D p) := by
  classical
  have hsum : dilateUnivar wt x p =
      ∑ m ∈ p.support, Polynomial.C (p.coeff m * (m.prod fun i k ↦ x i ^ k)) *
        Polynomial.X ^ monoWeight wt m := by
    conv_lhs => rw [MvPolynomial.as_sum p]
    rw [map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    dsimp only [dilateUnivar]
    rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, Finsupp.prod]
    simp_rw [mul_pow, ← pow_mul, Finset.prod_mul_distrib, ← Polynomial.C_pow]
    rw [← map_prod Polynomial.C]
    have hX : (∏ i ∈ m.support, (Polynomial.X : Polynomial ℚ) ^ (wt i * m i)) =
        Polynomial.X ^ monoWeight wt m := by
      rw [Finset.prod_pow_eq_pow_sum]
      congr 1
      simp only [monoWeight, Finsupp.sum]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [hX, map_mul, mul_assoc]
    rfl
  constructor
  · rw [hsum]
    refine natDegree_sum_le_of_forall _ _ fun m hm ↦ ?_
    exact (Polynomial.natDegree_C_mul_X_pow_le _ _).trans (hp m hm)
  · rw [hsum, coeff_finset_sum_poly]
    dsimp only [topWeightedPart]
    rw [map_sum]
    simp_rw [Polynomial.coeff_C_mul_X_pow, MvPolynomial.eval_monomial]
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    by_cases h : monoWeight wt m = D
    · simp [h]
    · simp [h, Ne.symm h]

/-- `topWeightedPart` commutes with weighted-degree-preserving polynomial substitution `aeval`. -/
theorem topWeightedPart_bind₁ {σ τ : Type*} [Finite τ] {wt : σ → ℕ} {wt' : τ → ℕ} {D : ℕ}
    {f : σ → MvPolynomial τ ℚ} (hf : ∀ i, HasWeightedDeg wt' (wt i) (f i))
    {p : MvPolynomial σ ℚ} (hp : HasWeightedDeg wt D p) :
    topWeightedPart wt' D (MvPolynomial.aeval f p) =
      MvPolynomial.aeval (fun i ↦ topWeightedPart wt' (wt i) (f i)) (topWeightedPart wt D p) := by
  classical
  refine mvPoly_eq_of_nat_eval fun v ↦ ?_
  set x : τ → ℚ := fun j ↦ (v j : ℚ)
  have hcomp : dilateUnivar wt' x (MvPolynomial.aeval f p) =
      MvPolynomial.eval₂Hom Polynomial.C (fun i ↦ dilateUnivar wt' x (f i)) p := by
    rw [MvPolynomial.as_sum p, map_sum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, MvPolynomial.coe_eval₂Hom,
      MvPolynomial.eval₂_monomial, map_mul,
      show dilateUnivar wt' x (MvPolynomial.C (p.coeff m)) = Polynomial.C (p.coeff m) by
        simp [dilateUnivar]]
    congr 1
    simp only [Finsupp.prod, map_prod, map_pow]
  have hlhs := (dilateUnivar_coeff_eq_top x (hasWeightedDeg_bind₁ hf hp)).2
  rw [← hlhs, hcomp]
  conv_lhs => rw [MvPolynomial.as_sum p]
  rw [map_sum, coeff_finset_sum_poly]
  have hrhs_bind : MvPolynomial.eval x
      (MvPolynomial.aeval (fun i ↦ topWeightedPart wt' (wt i) (f i)) (topWeightedPart wt D p)) =
      MvPolynomial.eval (fun i ↦ MvPolynomial.eval x (topWeightedPart wt' (wt i) (f i)))
        (topWeightedPart wt D p) := by
    rw [MvPolynomial.map_aeval]
    have hcomp_id :
        (MvPolynomial.eval x).comp (algebraMap ℚ (MvPolynomial τ ℚ)) = RingHom.id ℚ := by
      ext q
      simp [MvPolynomial.algebraMap_eq]
    rw [hcomp_id]
    rfl
  rw [hrhs_bind]
  dsimp only [topWeightedPart]
  rw [map_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [MvPolynomial.coe_eval₂Hom, MvPolynomial.eval₂_monomial, MvPolynomial.eval_monomial]
  have hdeg_i : ∀ i ∈ m.support, (dilateUnivar wt' x (f i) ^ m i).natDegree ≤ m i * wt i := by
    intro i _
    exact (Polynomial.natDegree_pow_le).trans
      (Nat.mul_le_mul_left _ (dilateUnivar_coeff_eq_top x (hf i)).1)
  have hprod_deg : (∏ i ∈ m.support, dilateUnivar wt' x (f i) ^ m i).natDegree ≤
      monoWeight wt m := by
    simpa [monoWeight, Finsupp.sum] using (Polynomial.natDegree_prod_le m.support
      (fun i ↦ dilateUnivar wt' x (f i) ^ m i)).trans (Finset.sum_le_sum hdeg_i)
  by_cases hmD : monoWeight wt m = D
  · simp only [hmD, ↓reduceIte, Polynomial.coeff_C_mul]
    congr 1
    have hcoeff_mul : ∀ (p₁ p₂ : Polynomial ℚ) (d₁ d₂ : ℕ),
        p₁.natDegree ≤ d₁ → p₂.natDegree ≤ d₂ →
        (p₁ * p₂).coeff (d₁ + d₂) = p₁.coeff d₁ * p₂.coeff d₂ := by
      intro p₁ p₂ d₁ d₂ h1 h2
      rw [Polynomial.coeff_mul, Finset.sum_eq_single (d₁, d₂)]
      · intro x hx hne
        have hsum : x.1 + x.2 = d₁ + d₂ := Finset.mem_antidiagonal.mp hx
        have hcase : d₁ < x.1 ∨ d₂ < x.2 := by
          by_contra h
          push Not at h
          exact hne (Prod.ext (by omega) (by omega))
        rcases hcase with hlt | hlt
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h1.trans_lt hlt), zero_mul]
        · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (h2.trans_lt hlt), mul_zero]
      · intro hnot
        exact (hnot (Finset.mem_antidiagonal.mpr rfl)).elim
    have hcoeff_prod :
        ∀ (s : Finset σ) (g : σ → Polynomial ℚ) (d : σ → ℕ),
          (∀ i ∈ s, (g i).natDegree ≤ d i) →
          (∏ i ∈ s, g i).coeff (∑ i ∈ s, d i) = ∏ i ∈ s, (g i).coeff (d i) := by
      intro s g d hg
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
        have hs_deg : (∏ i ∈ s, g i).natDegree ≤ ∑ i ∈ s, d i :=
          (Polynomial.natDegree_prod_le s g).trans
            (Finset.sum_le_sum fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        rw [hcoeff_mul _ _ _ _ (hg a (Finset.mem_insert_self a s)) hs_deg,
          ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi)]
    have hcoeff_pow : ∀ (q : Polynomial ℚ) (n e : ℕ), q.natDegree ≤ e →
        (q ^ n).coeff (n * e) = (q.coeff e) ^ n := by
      intro q n e hq
      induction n with
      | zero => simp
      | succ n ih =>
        rw [pow_succ, pow_succ, Nat.succ_mul]
        have h1 : (q ^ n).natDegree ≤ n * e := Polynomial.natDegree_pow_le.trans
          (Nat.mul_le_mul_left n hq)
        rw [hcoeff_mul _ _ _ _ h1 hq, ih]
    rw [Finsupp.prod, ← hmD]
    have hEq := hcoeff_prod m.support (fun i ↦ dilateUnivar wt' x (f i) ^ m i)
      (fun i ↦ m i * wt i) hdeg_i
    change (∏ i ∈ m.support, dilateUnivar wt' x (f i) ^ m i).coeff
      (∑ i ∈ m.support, m i * wt i) = _
    rw [hEq]
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    rw [hcoeff_pow _ _ _ (dilateUnivar_coeff_eq_top x (hf i)).1,
      (dilateUnivar_coeff_eq_top x (hf i)).2]
    rfl
  · simp only [hmD, ↓reduceIte, Polynomial.coeff_C_mul]
    have hlt : monoWeight wt m < D := lt_of_le_of_ne (hp m hm) hmD
    have hzero : (m.prod fun i k ↦ dilateUnivar wt' x (f i) ^ k).coeff D = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (hprod_deg.trans_lt hlt)
    rw [hzero, mul_zero]

end TopWeightedPart

end PaperLib.GroupTheory.Growth
