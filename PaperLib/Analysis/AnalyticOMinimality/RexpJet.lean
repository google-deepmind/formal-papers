/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import PaperLib.Analysis.AnalyticOMinimality.RexpCutting
public import PaperLib.Analysis.AnalyticOMinimality.RexpFamily

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.Exponential
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Truncated Puiseux–Taylor Jets and Newton–Kantorovich Lifting for `ℝ_{rexp}`

Constructs the exponential-polynomial jet calculus along Puiseux curves
`t ↦ (x, s₀ + σ t^N, y(t))` of order `D`, keeping exponentials strictly on the bounded base
coordinates `(x, s₀, c₀) ∈ [-1, 1]^{(n + 1) + m}` while leaving the higher jet coefficients
`cTail ∈ ℝ^{m * D}` purely polynomial.

## Main declarations

* `Real.packJet`, `Real.jetX`, `Real.jetS0`, `Real.jetC0`, `Real.jetTail`: coordinates on the
  order-`D` jet space `Fin (((n + 1) + m) + m * D) → ℝ`.
* `Real.jetCurvePoly`, `Real.jetCurve`: degree-`D` Taylor curve `t ↦ c₀ + ∑ c_{j,d} t^{d+1}`.
* `Real.jetPolyHom`, `Real.jetCoeffPoly`: exact exponential polynomials extracting the order-`k`
  Taylor coefficient (`k ≤ D`) of any exponential polynomial along a degree-`D` Puiseux jet.
* `Real.AgreesToOrder`: order-`(D + 1)` asymptotic agreement at `0`.
* `Real.exists_jetTail_agreesToOrder_of_analyticAt`: forward jet extraction from real-analytic
  curves at `0`.
* `Real.jetCoeffPoly_eq_zero_of_eventually_eq_zero`,
  `Real.exists_jetCoeffPoly_pos_of_eventually_pos_ge_pow`,
  `Real.exists_jetCoeffPoly_ne_zero_of_eventually_ge_pow`: forward vanishing and leading-order
  sign extraction.
* `Real.exists_newton_lift_of_jet`, `Real.eventually_pos_of_lift_jetCoeffPoly_pos`,
  `Real.eventually_abs_le_of_lift_jetCoeffPoly_zero`: reverse Newton–Kantorovich lifting of
  approximate jet solutions to exact nonsingular solutions of `H = 0`, preserving positivity and
  order-`(D + 1 - E)` residual bounds.
-/

@[expose] public section

open Filter Set Topology
open scoped Matrix

namespace Real

/-! ### Section 1: Jet-Space Coordinates and Degree-`D` Curves -/

/-- Pack `(x, s₀, c₀, cTail)` into a single jet-space vector in
`Fin (((n + 1) + m) + m * D) → ℝ`. -/
def packJet {n m D : ℕ} (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ)
    (cTail : Fin m → Fin D → ℝ) : Fin (((n + 1) + m) + m * D) → ℝ :=
  Fin.append (Fin.append (Fin.snoc x s₀) c₀)
    (fun idx ↦ cTail (finProdFinEquiv.symm idx).1 (finProdFinEquiv.symm idx).2)

/-- Extract the base parameter `x : Fin n → ℝ` from a jet vector. -/
def jetX {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) : Fin n → ℝ :=
  fun i ↦ w (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc))

/-- Extract the base slice coordinate `s₀ : ℝ` from a jet vector. -/
def jetS0 {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) : ℝ :=
  w (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n)))

/-- Extract the constant fiber term `c₀ : Fin m → ℝ` from a jet vector. -/
def jetC0 {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) : Fin m → ℝ :=
  fun j ↦ w (Fin.castAdd (m * D) (Fin.natAdd (n + 1) j))

/-- Extract the higher Taylor coefficients `cTail : Fin m → Fin D → ℝ` from a jet vector. -/
def jetTail {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) (j : Fin m) (d : Fin D) : ℝ :=
  w (Fin.natAdd ((n + 1) + m) (finProdFinEquiv (j, d)))

@[simp] lemma jetX_packJet {n m D : ℕ} (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ)
    (cTail : Fin m → Fin D → ℝ) : jetX (packJet x s₀ c₀ cTail) = x := by
  ext i; simp [jetX, packJet]

@[simp] lemma jetS0_packJet {n m D : ℕ} (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ)
    (cTail : Fin m → Fin D → ℝ) : jetS0 (packJet x s₀ c₀ cTail) = s₀ := by
  simp [jetS0, packJet]

@[simp] lemma jetC0_packJet {n m D : ℕ} (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ)
    (cTail : Fin m → Fin D → ℝ) : jetC0 (packJet x s₀ c₀ cTail) = c₀ := by
  ext j; simp [jetC0, packJet]

@[simp] lemma jetTail_packJet {n m D : ℕ} (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ)
    (cTail : Fin m → Fin D → ℝ) (j : Fin m) (d : Fin D) :
    jetTail (packJet x s₀ c₀ cTail) j d = cTail j d := by
  simp only [jetTail, packJet, Fin.append_right, Equiv.symm_apply_apply]

lemma packJet_eta {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) :
    packJet (jetX w) (jetS0 w) (jetC0 w) (jetTail w) = w := by
  ext idx
  refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx
  · refine Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) a
    · refine Fin.lastCases ?_ (fun i ↦ ?_) u
      · simp [packJet, jetS0]
      · simp [packJet, jetX]
    · simp [packJet, jetC0]
  · simp only [packJet, jetTail, Fin.append_right, Prod.mk.eta, Equiv.apply_symm_apply]

/-- The degree-`D` real polynomial curve for coordinate `j` encoded by jet vector `w`. -/
noncomputable def jetCurvePoly {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) (j : Fin m) :
    Polynomial ℝ :=
  Polynomial.C (jetC0 w j) +
    ∑ d : Fin D, Polynomial.C (jetTail w j d) * Polynomial.X ^ (d.val + 1)

/-- Evaluation of the degree-`D` Taylor curve encoded by `w` at parameter `t : ℝ`. -/
noncomputable def jetCurve {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) (t : ℝ) :
    Fin m → ℝ :=
  fun j ↦ (jetCurvePoly w j).eval t

@[simp] lemma jetCurve_apply {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ)
    (t : ℝ) (j : Fin m) : jetCurve w t j = (jetCurvePoly w j).eval t := rfl

lemma jetCurvePoly_eval {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ)
    (j : Fin m) (t : ℝ) :
    (jetCurvePoly w j).eval t = jetC0 w j + ∑ d : Fin D, jetTail w j d * t ^ (d.val + 1) := by
  simp only [jetCurvePoly, Polynomial.eval_add, Polynomial.eval_C]
  congr 1
  change Polynomial.evalRingHom t _ = _
  rw [map_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

@[simp] lemma jetCurve_zero {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) :
    jetCurve w 0 = jetC0 w := by
  ext j
  simp [jetCurve_apply, jetCurvePoly_eval, zero_pow (Nat.succ_ne_zero _)]

lemma jetCurvePoly_coeff_zero {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) (j : Fin m) :
    (jetCurvePoly w j).coeff 0 = jetC0 w j := by
  rw [Polynomial.coeff_zero_eq_eval_zero, jetCurvePoly_eval]
  simp [zero_pow (Nat.succ_ne_zero _)]

lemma continuous_jetCurve {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ) :
    Continuous (jetCurve w) :=
  continuous_pi fun j ↦ (jetCurvePoly w j).continuous

/-! ### Section 2: Algebraic Jet Homomorphism and Coefficient Polynomials -/

/-- Degree-`D` Taylor truncation of `exp(q)` in `Polynomial R`. -/
noncomputable def expTruncPoly {R : Type*} [CommSemiring R] [Algebra ℝ R]
    (D : ℕ) (q : Polynomial R) : Polynomial R :=
  ∑ k ∈ Finset.range (D + 1), Polynomial.C (algebraMap ℝ R ((k.factorial : ℝ)⁻¹)) * q ^ k

lemma map_expTruncPoly {R S : Type*} [CommSemiring R] [Algebra ℝ R]
    [CommSemiring S] [Algebra ℝ S] (f : R →ₐ[ℝ] S) (D : ℕ) (q : Polynomial R) :
    (expTruncPoly D q).map (f : R →+* S) = expTruncPoly D (q.map (f : R →+* S)) := by
  simp [expTruncPoly, Polynomial.map_sum, Polynomial.map_pow, AlgHom.commutes]

/-- Evaluation of a jet-space exponential polynomial at `w` as an `ℝ`-algebra homomorphism. -/
private noncomputable def evalJetAlgHom {n m D : ℕ}
    (w : Fin (((n + 1) + m) + m * D) → ℝ) :
    MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ →ₐ[ℝ] ℝ :=
  MvPolynomial.aeval
    (Sum.elim w fun j : Fin ((n + 1) + m) ↦
      Real.exp (w ⟨j.val, lt_of_lt_of_le j.isLt (Nat.le_add_right _ _)⟩))

private lemma evalJetAlgHom_apply {n m D : ℕ}
    (w : Fin (((n + 1) + m) + m * D) → ℝ)
    (P : MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ) :
    evalJetAlgHom w P = evalExpPoly (Nat.le_add_right _ _) P w := by
  rw [evalJetAlgHom, evalExpPoly_def]; rfl

/-- Symbolic Puiseux-jet substitution `t ↦ (x, s₀ + σ t^N, c₀ + ∑ c_{j,d} t^{d+1})` on
exponential polynomials in `Fin ((n + 1) + m)`. -/
noncomputable def jetPolyHom (n m N D : ℕ) (σ : ℝ) :
    MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ →ₐ[ℝ]
      Polynomial (MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ) :=
  MvPolynomial.aeval (Sum.elim
    (Fin.addCases
      (Fin.lastCases
        (Polynomial.C (MvPolynomial.X
            (Sum.inl (Fin.castAdd (m * D) (Fin.castAdd m (Fin.last n))))) +
          Polynomial.C (MvPolynomial.C σ) * Polynomial.X ^ N)
        (fun i ↦ Polynomial.C (MvPolynomial.X
          (Sum.inl (Fin.castAdd (m * D) (Fin.castAdd m i.castSucc))))))
      (fun j ↦
        Polynomial.C (MvPolynomial.X
            (Sum.inl (Fin.castAdd (m * D) (Fin.natAdd (n + 1) j)))) +
        ∑ d : Fin D, Polynomial.C (MvPolynomial.X
          (Sum.inl (Fin.natAdd ((n + 1) + m) (finProdFinEquiv (j, d))))) *
            Polynomial.X ^ (d.val + 1)))
    (Fin.addCases
      (Fin.lastCases
        (Polynomial.C (MvPolynomial.X (Sum.inr (Fin.castAdd m (Fin.last n)))) *
          expTruncPoly D (Polynomial.C (MvPolynomial.C σ) * Polynomial.X ^ N))
        (fun i ↦ Polynomial.C (MvPolynomial.X (Sum.inr (Fin.castAdd m i.castSucc)))))
      (fun j ↦
        Polynomial.C (MvPolynomial.X (Sum.inr (Fin.natAdd (n + 1) j))) *
        expTruncPoly D (∑ d : Fin D, Polynomial.C (MvPolynomial.X
          (Sum.inl (Fin.natAdd ((n + 1) + m) (finProdFinEquiv (j, d))))) *
            Polynomial.X ^ (d.val + 1)))))

/-- The order-`k` Taylor coefficient (`k : Fin (D + 1)`) of `P` along the generic degree-`D`
Puiseux jet, represented as an exponential polynomial in jet space. -/
noncomputable def jetCoeffPoly (n m N D : ℕ) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (k : Fin (D + 1)) :
    MvPolynomial (Fin (((n + 1) + m) + m * D) ⊕ Fin ((n + 1) + m)) ℝ :=
  (jetPolyHom n m N D σ P).coeff k.val

lemma jetCoeffPoly_def (n m N D : ℕ) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) (k : Fin (D + 1)) :
    jetCoeffPoly n m N D σ P k = (jetPolyHom n m N D σ P).coeff k.val := rfl

/-- Evaluate the symbolic jet polynomial of `P` at jet vector `w`, yielding a real polynomial in
`t`. -/
private noncomputable def evalJetPoly {n m D : ℕ} (N : ℕ) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) : Polynomial ℝ :=
  (jetPolyHom n m N D σ P).map (evalJetAlgHom w).toRingHom

private lemma evalJetPoly_coeff {n m D : ℕ} (N : ℕ) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) (k : Fin (D + 1)) :
    (evalJetPoly N σ P w).coeff k.val =
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P k) w := by
  rw [evalJetPoly, Polynomial.coeff_map, jetCoeffPoly_def, ← evalJetAlgHom_apply]
  rfl

/-! ### Section 3: Order-`(D + 1)` Asymptotic Agreement -/

/-- Function `f : ℝ → ℝ` agrees with polynomial `p : Polynomial ℝ` to order `D` at `0`,
i.e., `f t - p.eval t = O(|t|^(D + 1))` as `t → 0`. -/
def AgreesToOrder (D : ℕ) (f : ℝ → ℝ) (p : Polynomial ℝ) : Prop :=
  (fun t : ℝ ↦ f t - p.eval t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (D + 1))

lemma agreesToOrder_const (D : ℕ) (c : ℝ) :
    AgreesToOrder D (fun _ ↦ c) (Polynomial.C c) := by
  simpa [AgreesToOrder] using
    (Asymptotics.isBigO_zero (fun t : ℝ ↦ |t| ^ (D + 1)) (𝓝 (0 : ℝ)))

lemma agreesToOrder_add {D : ℕ} {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : Polynomial ℝ}
    (h₁ : AgreesToOrder D f₁ p₁) (h₂ : AgreesToOrder D f₂ p₂) :
    AgreesToOrder D (fun t ↦ f₁ t + f₂ t) (p₁ + p₂) := by
  have heq : (fun t ↦ (f₁ t + f₂ t) - (p₁ + p₂).eval t) =
      (fun t ↦ (f₁ t - p₁.eval t) + (f₂ t - p₂.eval t)) := by
    ext t; simp [Polynomial.eval_add]; ring
  rw [AgreesToOrder, heq]
  exact h₁.add h₂

private lemma isBigO_one_of_continuousAt {g : ℝ → ℝ} (hg : ContinuousAt g 0) :
    g =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  refine Asymptotics.isBigO_iff.mpr ⟨|g 0| + 1, ?_⟩
  filter_upwards [hg.eventually (Metric.ball_mem_nhds (g 0) zero_lt_one)] with t ht
  rw [Real.dist_eq] at ht
  simp only [Real.norm_eq_abs, abs_one, mul_one]
  linarith [abs_sub_abs_le_abs_sub (g t) (g 0)]

private lemma isBigO_one_of_agreesToOrder {D : ℕ} {f : ℝ → ℝ} {p : Polynomial ℝ}
    (h : AgreesToOrder D f p) : f =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
  have hpow : (fun t : ℝ ↦ |t| ^ (D + 1)) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨1, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    simp only [Real.norm_eq_abs, abs_pow, abs_abs, abs_one, one_mul]
    exact pow_le_one₀ (abs_nonneg t) ht.le
  have hdiff : (fun t ↦ f t - p.eval t) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    h.trans hpow
  have hp : (fun t ↦ p.eval t) =O[𝓝 (0 : ℝ)] (fun _ : ℝ ↦ (1 : ℝ)) :=
    isBigO_one_of_continuousAt p.continuous.continuousAt
  have heq : f = fun t ↦ (f t - p.eval t) + p.eval t := by ext t; ring
  rw [heq]
  exact hdiff.add hp

lemma agreesToOrder_mul {D : ℕ} {f₁ f₂ : ℝ → ℝ} {p₁ p₂ : Polynomial ℝ}
    (h₁ : AgreesToOrder D f₁ p₁) (h₂ : AgreesToOrder D f₂ p₂) :
    AgreesToOrder D (fun t ↦ f₁ t * f₂ t) (p₁ * p₂) := by
  have heq : (fun t ↦ f₁ t * f₂ t - (p₁ * p₂).eval t) =
      fun t ↦ (f₁ t - p₁.eval t) * f₂ t + p₁.eval t * (f₂ t - p₂.eval t) := by
    ext t; simp [Polynomial.eval_mul]; ring
  rw [AgreesToOrder, heq]
  have hm1 : (fun t ↦ (f₁ t - p₁.eval t) * f₂ t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ |t| ^ (D + 1)) := by
    simpa only [mul_one] using h₁.mul (isBigO_one_of_agreesToOrder h₂)
  have hm2 : (fun t ↦ p₁.eval t * (f₂ t - p₂.eval t)) =O[𝓝 (0 : ℝ)]
      (fun t ↦ |t| ^ (D + 1)) := by
    simpa only [one_mul] using
      (isBigO_one_of_continuousAt p₁.continuous.continuousAt).mul h₂
  exact hm1.add hm2

private lemma abs_exp_sub_exp_le_of_le {a b B : ℝ} (ha : |a| ≤ B) (hb : |b| ≤ B) :
    |Real.exp a - Real.exp b| ≤ Real.exp B * |a - b| := by
  have hconv : Convex ℝ (Set.Icc (-B) B) := convex_Icc _ _
  have hmemA : a ∈ Set.Icc (-B) B := abs_le.mp ha
  have hmemB : b ∈ Set.Icc (-B) B := abs_le.mp hb
  have hderiv : ∀ x ∈ Set.Icc (-B) B,
      HasDerivWithinAt Real.exp (Real.exp x) (Set.Icc (-B) B) x :=
    fun x _ ↦ (Real.hasDerivAt_exp x).hasDerivWithinAt
  have hbd : ∀ x ∈ Set.Icc (-B) B, ‖Real.exp x‖ ≤ Real.exp B := fun x hx ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
    exact Real.exp_le_exp.mpr hx.2
  simpa [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasDerivWithin_le hderiv hbd hmemB hmemA

lemma agreesToOrder_exp {D : ℕ} {g : ℝ → ℝ} {q : Polynomial ℝ}
    (hg : AgreesToOrder D g q) :
    let c₀ := q.coeff 0
    let δ := q - Polynomial.C c₀
    AgreesToOrder D (fun t ↦ Real.exp (g t))
      (Polynomial.C (Real.exp c₀) * expTruncPoly D δ) := by
  intro c₀ δ
  have hδ0 : δ.coeff 0 = 0 := by simp [δ, c₀]
  have hδ_fac : δ = Polynomial.X * δ.divX := by
    have h := Polynomial.X_mul_divX_add δ
    rw [hδ0, map_zero, add_zero] at h
    exact h.symm
  have hq_eq : ∀ t : ℝ, q.eval t = c₀ + δ.eval t := fun t ↦ by simp [δ, c₀]
  obtain ⟨Cg, hCg⟩ := Asymptotics.isBigO_iff.mp (isBigO_one_of_agreesToOrder hg)
  obtain ⟨Cq, hCq⟩ := Asymptotics.isBigO_iff.mp
    (isBigO_one_of_continuousAt q.continuous.continuousAt)
  let B : ℝ := max (max Cg Cq) 0
  have hstep1 : (fun t ↦ Real.exp (g t) - Real.exp (q.eval t)) =O[𝓝 (0 : ℝ)]
      (fun t ↦ |t| ^ (D + 1)) := by
    have hlip : (fun t ↦ Real.exp (g t) - Real.exp (q.eval t)) =O[𝓝 (0 : ℝ)]
        (fun t ↦ g t - q.eval t) := by
      refine Asymptotics.isBigO_iff.mpr ⟨Real.exp B, ?_⟩
      filter_upwards [hCg, hCq] with t hgt hqt
      simp only [Real.norm_eq_abs, abs_one, mul_one] at hgt hqt ⊢
      exact abs_exp_sub_exp_le_of_le
        (le_trans hgt (le_trans (le_max_left _ _) (le_max_left _ _)))
        (le_trans hqt (le_trans (le_max_right _ _) (le_max_left _ _)))
    exact hlip.trans hg
  have hstep2 : (fun t ↦ Real.exp (δ.eval t) - (expTruncPoly D δ).eval t) =O[𝓝 (0 : ℝ)]
      (fun t ↦ |t| ^ (D + 1)) := by
    obtain ⟨Cd, hCd⟩ := Asymptotics.isBigO_iff.mp
      (isBigO_one_of_continuousAt δ.divX.continuous.continuousAt)
    have hδ_cont : ContinuousAt (fun t ↦ δ.eval t) 0 := δ.continuous.continuousAt
    have hδ_eval0 : δ.eval 0 = 0 := by rwa [← Polynomial.coeff_zero_eq_eval_zero]
    have hδ_le1 : ∀ᶠ t in 𝓝 (0 : ℝ), |δ.eval t| ≤ 1 := by
      have hmem : Metric.ball (0 : ℝ) 1 ∈ 𝓝 (δ.eval 0) := by
        rw [hδ_eval0]; exact Metric.ball_mem_nhds 0 zero_lt_one
      filter_upwards [hδ_cont.eventually hmem] with t ht
      rw [Real.dist_eq, sub_zero] at ht
      exact ht.le
    let F : ℝ := ((D + 1).succ : ℝ) / (((D + 1).factorial : ℝ) * ((D + 1 : ℕ) : ℝ))
    let K : ℝ := (max Cd 0) ^ (D + 1) * F
    refine Asymptotics.isBigO_iff.mpr ⟨K, ?_⟩
    filter_upwards [hδ_le1, hCd] with t hle1 hdiv
    simp only [Real.norm_eq_abs, abs_one, mul_one] at hdiv ⊢
    have htrunc_eval : (expTruncPoly D δ).eval t =
        ∑ k ∈ Finset.range (D + 1), (δ.eval t) ^ k / (k.factorial : ℝ) := by
      change Polynomial.evalRingHom t (expTruncPoly D δ) = _
      rw [expTruncPoly, map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp [div_eq_inv_mul]
    rw [htrunc_eval]
    have hbd : |Real.exp (δ.eval t) -
        ∑ k ∈ Finset.range (D + 1), (δ.eval t) ^ k / (k.factorial : ℝ)| ≤
        |δ.eval t| ^ (D + 1) * F := Real.exp_bound hle1 (Nat.succ_pos D)
    have hδ_abs : |δ.eval t| ≤ max Cd 0 * |t| := by
      have hfac : δ.eval t = t * δ.divX.eval t := by
        conv_lhs => rw [hδ_fac]
        simp [Polynomial.eval_mul]
      rw [hfac, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_trans hdiv (le_max_left _ _)) (abs_nonneg t)
    have hpow_le : |δ.eval t| ^ (D + 1) ≤ (max Cd 0) ^ (D + 1) * |t| ^ (D + 1) := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) hδ_abs (D + 1)
    have hF0 : 0 ≤ F := by dsimp only [F]; positivity
    calc |Real.exp (δ.eval t) -
            ∑ k ∈ Finset.range (D + 1), (δ.eval t) ^ k / (k.factorial : ℝ)|
        ≤ |δ.eval t| ^ (D + 1) * F := hbd
      _ ≤ ((max Cd 0) ^ (D + 1) * |t| ^ (D + 1)) * F :=
          mul_le_mul_of_nonneg_right hpow_le hF0
      _ = K * |t| ^ (D + 1) := by simp only [K]; ring
      _ = K * |(|t| ^ (D + 1))| := by rw [abs_of_nonneg (pow_nonneg (abs_nonneg t) _)]
  have hstep2_mul :
      (fun t ↦ Real.exp c₀ * (Real.exp (δ.eval t) - (expTruncPoly D δ).eval t))
        =O[𝓝 (0 : ℝ)] (fun t ↦ |t| ^ (D + 1)) :=
    hstep2.const_mul_left (Real.exp c₀)
  have heq :
      (fun t ↦ Real.exp (g t) - (Polynomial.C (Real.exp c₀) * expTruncPoly D δ).eval t) =
      fun t ↦ (Real.exp (g t) - Real.exp (q.eval t)) +
        Real.exp c₀ * (Real.exp (δ.eval t) - (expTruncPoly D δ).eval t) := by
    ext t
    simp only [Polynomial.eval_mul, Polynomial.eval_C, hq_eq t, Real.exp_add]
    ring
  rw [AgreesToOrder, heq]
  exact hstep1.add hstep2_mul

private lemma evalExpPoly_X_inr_self {N : ℕ} (j : Fin N) (x : Fin N → ℝ) :
    evalExpPoly le_rfl (MvPolynomial.X (Sum.inr j)) x = Real.exp (x j) := by
  rw [evalExpPoly_X_inr]

private lemma evalJetAlgHom_X_inr_castAdd {n m D : ℕ} (w : Fin (((n + 1) + m) + m * D) → ℝ)
    (a : Fin ((n + 1) + m)) :
    evalJetAlgHom w (MvPolynomial.X (Sum.inr a)) = Real.exp (w (Fin.castAdd (m * D) a)) := by
  simp only [evalJetAlgHom, MvPolynomial.aeval_X, Sum.elim_inr]
  rfl

/-- Main jet-agreement theorem: for any exponential polynomial `P`, if `γ` agrees with
`jetCurvePoly w` to order `D` at `0`, then `t ↦ P(x, s₀ + σ t^N, γ t)` agrees to order `D` at
`0` with `evalJetPoly N σ P w`. -/
private lemma agreesToOrder_evalExpPoly_evalJetPoly {n m N D : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {γ : ℝ → Fin m → ℝ}
    (hγ : ∀ j : Fin m, AgreesToOrder D (fun t ↦ γ t j) (jetCurvePoly w j)) :
    AgreesToOrder D
      (fun t ↦ evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t)))
      (evalJetPoly N σ P w) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hmap : evalJetPoly N σ (MvPolynomial.C c) w = Polynomial.C c := by
      simp [evalJetPoly, jetPolyHom]
    rw [hmap]
    simpa [evalExpPoly_C] using agreesToOrder_const D c
  | add p q ihp ihq =>
    have hmap : evalJetPoly N σ (p + q) w = evalJetPoly N σ p w + evalJetPoly N σ q w := by
      simp [evalJetPoly]
    rw [hmap]
    simpa [evalExpPoly_add] using agreesToOrder_add ihp ihq
  | mul_X p s ihp =>
    have hmap : evalJetPoly N σ (p * MvPolynomial.X s) w =
        evalJetPoly N σ p w * evalJetPoly N σ (MvPolynomial.X s) w := by
      simp [evalJetPoly]
    rw [hmap]
    have hX : AgreesToOrder D
        (fun t ↦ evalExpPoly le_rfl (MvPolynomial.X s)
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t)))
        (evalJetPoly N σ (MvPolynomial.X s) w) := by
      rcases s with idx | idx
      · refine Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) idx
        · refine Fin.lastCases ?_ (fun i ↦ ?_) u
          · have hpol : evalJetPoly N σ
                (MvPolynomial.X (Sum.inl (Fin.castAdd m (Fin.last n)))) w =
                Polynomial.C (jetS0 w) + Polynomial.C σ * Polynomial.X ^ N := by
              simp [evalJetPoly, jetPolyHom, evalJetAlgHom, jetS0]
            rw [hpol]
            have heval : (fun t : ℝ ↦ evalExpPoly le_rfl
                (MvPolynomial.X (Sum.inl (Fin.castAdd m (Fin.last n))))
                (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))) =
                fun t ↦ (Polynomial.C (jetS0 w) + Polynomial.C σ * Polynomial.X ^ N).eval t := by
              ext t; simp [evalExpPoly_X_inl]
            rw [heval, AgreesToOrder]
            simpa using (Asymptotics.isBigO_zero (fun t : ℝ ↦ |t| ^ (D + 1)) (𝓝 (0 : ℝ)))
          · have hpol : evalJetPoly N σ
                (MvPolynomial.X (Sum.inl (Fin.castAdd m i.castSucc))) w =
                Polynomial.C (jetX w i) := by
              simp [evalJetPoly, jetPolyHom, evalJetAlgHom, jetX]
            rw [hpol]
            simpa [evalExpPoly_X_inl] using agreesToOrder_const D (jetX w i)
        · have hpol : evalJetPoly N σ (MvPolynomial.X (Sum.inl (Fin.natAdd (n + 1) j))) w =
              jetCurvePoly w j := by
            simp [evalJetPoly, jetPolyHom, evalJetAlgHom, jetCurvePoly, jetC0, jetTail,
              Polynomial.map_sum]
          rw [hpol]
          simpa [evalExpPoly_X_inl] using hγ j
      · refine Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) idx
        · refine Fin.lastCases ?_ (fun i ↦ ?_) u
          · let qS : Polynomial ℝ := Polynomial.C (jetS0 w) + Polynomial.C σ * Polynomial.X ^ N
            have hqS0 : qS.coeff 0 = jetS0 w := by
              rw [Polynomial.coeff_zero_eq_eval_zero]
              simp [qS, zero_pow (by omega : N ≠ 0)]
            have hδS : qS - Polynomial.C (qS.coeff 0) = Polynomial.C σ * Polynomial.X ^ N := by
              rw [hqS0]; simp [qS]
            have hpol : evalJetPoly N σ
                (MvPolynomial.X (Sum.inr (Fin.castAdd m (Fin.last n)))) w =
                Polynomial.C (Real.exp (qS.coeff 0)) *
                  expTruncPoly D (qS - Polynomial.C (qS.coeff 0)) := by
              rw [hδS, hqS0]
              simp only [evalJetPoly, jetPolyHom, MvPolynomial.aeval_X, Sum.elim_inr,
                Fin.addCases_left, Fin.lastCases_last, Polynomial.map_mul, Polynomial.map_C,
                AlgHom.toRingHom_eq_coe, map_expTruncPoly, AlgHom.coe_toRingHom,
                evalJetAlgHom_X_inr_castAdd]
              simp [evalJetAlgHom, jetS0]
            rw [hpol]
            have harg : AgreesToOrder D (fun t : ℝ ↦ jetS0 w + σ * t ^ N) qS := by
              rw [AgreesToOrder]
              have h0 : (fun t : ℝ ↦ jetS0 w + σ * t ^ N - qS.eval t) = 0 := by
                ext t; simp [qS]
              rw [h0]
              exact Asymptotics.isBigO_zero _ _
            have hev : (fun t : ℝ ↦ evalExpPoly le_rfl
                (MvPolynomial.X (Sum.inr (Fin.castAdd m (Fin.last n))))
                (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))) =
                fun t ↦ Real.exp (jetS0 w + σ * t ^ N) := by
              ext t; rw [evalExpPoly_X_inr_self]; simp
            rw [hev]
            exact agreesToOrder_exp harg
          · have hpol : evalJetPoly N σ
                (MvPolynomial.X (Sum.inr (Fin.castAdd m i.castSucc))) w =
                Polynomial.C (Real.exp (jetX w i)) := by
              simp only [evalJetPoly, jetPolyHom, MvPolynomial.aeval_X, Sum.elim_inr,
                Fin.addCases_left, Fin.lastCases_castSucc, Polynomial.map_C,
                AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, evalJetAlgHom_X_inr_castAdd, jetX]
            rw [hpol]
            have hev : (fun t : ℝ ↦ evalExpPoly le_rfl
                (MvPolynomial.X (Sum.inr (Fin.castAdd m i.castSucc)))
                (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))) =
                fun _ ↦ Real.exp (jetX w i) := by
              ext t; rw [evalExpPoly_X_inr_self]; simp
            rw [hev]
            exact agreesToOrder_const D (Real.exp (jetX w i))
        · have hc0 : (jetCurvePoly w j).coeff 0 = jetC0 w j := jetCurvePoly_coeff_zero w j
          have hδ : jetCurvePoly w j - Polynomial.C ((jetCurvePoly w j).coeff 0) =
              ∑ d : Fin D, Polynomial.C (jetTail w j d) * Polynomial.X ^ (d.val + 1) := by
            rw [hc0]; simp [jetCurvePoly]
          have hpol : evalJetPoly N σ (MvPolynomial.X (Sum.inr (Fin.natAdd (n + 1) j))) w =
              Polynomial.C (Real.exp ((jetCurvePoly w j).coeff 0)) *
                expTruncPoly D (jetCurvePoly w j - Polynomial.C ((jetCurvePoly w j).coeff 0)) := by
            rw [hδ, hc0]
            simp only [evalJetPoly, jetPolyHom, MvPolynomial.aeval_X, Sum.elim_inr,
              Fin.addCases_right, Polynomial.map_mul, Polynomial.map_C, AlgHom.toRingHom_eq_coe,
              map_expTruncPoly, AlgHom.coe_toRingHom, evalJetAlgHom_X_inr_castAdd]
            simp [evalJetAlgHom, jetC0, jetTail, Polynomial.map_sum]
          rw [hpol]
          have hev : (fun t : ℝ ↦ evalExpPoly le_rfl
              (MvPolynomial.X (Sum.inr (Fin.natAdd (n + 1) j)))
              (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))) =
              fun t ↦ Real.exp (γ t j) := by
            ext t; rw [evalExpPoly_X_inr_self]; simp
          rw [hev]
          exact agreesToOrder_exp (hγ j)
    simpa [evalExpPoly_mul] using agreesToOrder_mul ihp hX

/-- Every real polynomial agrees to order `D` at `0` with its degree-`≤ D` truncation. -/
private lemma agreesToOrder_poly_trunc (D : ℕ) (p : Polynomial ℝ) :
    (fun t : ℝ ↦ p.eval t - ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ |t| ^ (D + 1)) := by
  let q : Polynomial ℝ := ∑ k : Fin (D + 1), Polynomial.C (p.coeff k.val) * Polynomial.X ^ k.val
  let r : Polynomial ℝ := p - q
  have hrcoeff : ∀ k < D + 1, r.coeff k = 0 := fun k hk ↦ by
    have hqcoeff : q.coeff k = p.coeff k := by
      change Polynomial.lcoeff ℝ k q = p.coeff k
      dsimp only [q]
      rw [map_sum]
      rw [Finset.sum_eq_single (⟨k, hk⟩ : Fin (D + 1))]
      · simp [Polynomial.lcoeff_apply]
      · intro b _ hne
        have hval : k ≠ b.val := fun h ↦ hne (Fin.ext h.symm)
        simp [Polynomial.lcoeff_apply, hval]
      · intro h; exact (h (Finset.mem_univ _)).elim
    simp [r, hqcoeff]
  have hrem : (fun t : ℝ ↦ r.eval t) =O[𝓝 (0 : ℝ)] (fun t : ℝ ↦ |t| ^ (D + 1)) := by
    refine Asymptotics.isBigO_iff.mpr ⟨∑ k ∈ r.support, |r.coeff k|, ?_⟩
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) zero_lt_one] with t ht
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _),
      Polynomial.eval_eq_sum, Polynomial.sum_def]
    calc |∑ k ∈ r.support, r.coeff k * t ^ k|
        ≤ ∑ k ∈ r.support, |r.coeff k * t ^ k| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ r.support, |r.coeff k| * |t| ^ (D + 1) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          rw [abs_mul, abs_pow]
          have hge : D + 1 ≤ k := by
            by_contra hlt
            exact (Polynomial.mem_support_iff.mp hk) (hrcoeff k (not_le.mp hlt))
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one (abs_nonneg t) ht.le hge) (abs_nonneg _)
      _ = (∑ k ∈ r.support, |r.coeff k|) * |t| ^ (D + 1) := (Finset.sum_mul _ _ _).symm
  have heq : (fun t : ℝ ↦ p.eval t - ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val) =
      fun t ↦ r.eval t := by
    ext t
    have hqeval : q.eval t = ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val := by
      change Polynomial.evalRingHom t q = _
      dsimp only [q]
      rw [map_sum]
      refine Finset.sum_congr rfl fun k _ ↦ by simp
    simp [r, Polynomial.eval_sub, hqeval]
  rwa [heq]

/-- Combining `AgreesToOrder` with polynomial truncation: `f t - ∑_{k ≤ D} p.coeff k * t^k =
O(|t|^(D + 1))`. -/
private lemma isBigO_sub_trunc_of_agreesToOrder {D : ℕ} {f : ℝ → ℝ} {p : Polynomial ℝ}
    (h : AgreesToOrder D f p) :
    (fun t : ℝ ↦ f t - ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ |t| ^ (D + 1)) := by
  have heq : (fun t : ℝ ↦ f t - ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val) =
      fun t ↦ (f t - p.eval t) + (p.eval t - ∑ k : Fin (D + 1), p.coeff k.val * t ^ k.val) := by
    ext t; ring
  rw [heq]
  exact h.add (agreesToOrder_poly_trunc D p)

/-! ### Section 4: Leading-Order Asymptotics and Forward Extraction -/

/-- If `f t = ∑_{k ≤ D} a_k t^k + O(|t|^(D + 1))` and `a_j = 0` for `j < k₀`, then for any
`ε > 0`, eventually `|f t - a_{k₀} t^{k₀}| ≤ ε * t^{k₀}` as `t → 0+`. -/
private lemma eventually_abs_sub_leading_le {D : ℕ} {a : Fin (D + 1) → ℝ} {f : ℝ → ℝ}
    (hrem : (fun t : ℝ ↦ f t - ∑ k : Fin (D + 1), a k * t ^ k.val) =O[𝓝 (0 : ℝ)]
      (fun t : ℝ ↦ |t| ^ (D + 1)))
    (k₀ : Fin (D + 1)) (hprev : ∀ j : Fin (D + 1), j.val < k₀.val → a j = 0)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), |f t - a k₀ * t ^ k₀.val| ≤ ε * t ^ k₀.val := by
  obtain ⟨C, hC⟩ := Asymptotics.isBigO_iff.mp hrem
  let M : ℝ := |C| + ∑ j : Fin (D + 1), |a j|
  have hC' : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |f t - ∑ j : Fin (D + 1), a j * t ^ j.val| ≤ C * |t| ^ (D + 1) := by
    filter_upwards [nhdsWithin_le_nhds hC] with t ht
    simpa [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg (abs_nonneg t) _)] using ht
  have hlt1 : ∀ᶠ t in 𝓝[>] (0 : ℝ), t < 1 := nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)
  have hltM : ∀ᶠ t in 𝓝[>] (0 : ℝ), M * t < ε := by
    have hc : ContinuousAt (fun t : ℝ ↦ M * t) 0 :=
      (continuous_const.mul continuous_id).continuousAt
    exact nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds (by simpa using hε)))
  filter_upwards [hC', self_mem_nhdsWithin, hlt1, hltM] with t hCt htpos ht1 htM
  have ht0 : (0 : ℝ) < t := htpos
  rw [abs_of_pos ht0] at hCt
  have hsplit : ∑ j : Fin (D + 1), a j * t ^ j.val - a k₀ * t ^ k₀.val =
      ∑ j ∈ Finset.univ.erase k₀, a j * t ^ j.val := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀)]; ring
  have htail : |∑ j ∈ Finset.univ.erase k₀, a j * t ^ j.val| ≤
      (∑ j : Fin (D + 1), |a j|) * t ^ (k₀.val + 1) := by
    calc |∑ j ∈ Finset.univ.erase k₀, a j * t ^ j.val|
        ≤ ∑ j ∈ Finset.univ.erase k₀, |a j * t ^ j.val| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j ∈ Finset.univ.erase k₀, |a j| * t ^ (k₀.val + 1) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [abs_mul, abs_of_pos (pow_pos ht0 _)]
          by_cases hlt : j.val < k₀.val
          · rw [hprev j hlt, abs_zero, zero_mul, zero_mul]
          · have hne' : j.val ≠ k₀.val := fun h ↦ (Finset.mem_erase.mp hj).1 (Fin.ext h)
            exact mul_le_mul_of_nonneg_left
              (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) (abs_nonneg _)
      _ ≤ ∑ j : Fin (D + 1), |a j| * t ^ (k₀.val + 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
            (fun _ _ _ ↦ by positivity)
      _ = (∑ j : Fin (D + 1), |a j|) * t ^ (k₀.val + 1) := (Finset.sum_mul _ _ _).symm
  have hrem_bd : C * t ^ (D + 1) ≤ |C| * t ^ (k₀.val + 1) := by
    calc C * t ^ (D + 1) ≤ |C| * t ^ (D + 1) :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (pow_nonneg ht0.le _)
      _ ≤ |C| * t ^ (k₀.val + 1) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) (abs_nonneg _)
  have htri : |f t - a k₀ * t ^ k₀.val| ≤
      |f t - ∑ j : Fin (D + 1), a j * t ^ j.val| +
      |∑ j ∈ Finset.univ.erase k₀, a j * t ^ j.val| := by
    rw [← hsplit]
    simpa only [sub_add_sub_cancel] using abs_add_le
      (f t - ∑ j : Fin (D + 1), a j * t ^ j.val)
      (∑ j : Fin (D + 1), a j * t ^ j.val - a k₀ * t ^ k₀.val)
  have hsum_le : |f t - a k₀ * t ^ k₀.val| ≤ M * t ^ (k₀.val + 1) := by
    have : |C| * t ^ (k₀.val + 1) + (∑ j : Fin (D + 1), |a j|) * t ^ (k₀.val + 1) =
        M * t ^ (k₀.val + 1) := by dsimp only [M]; ring
    linarith
  have hp : M * t ^ (k₀.val + 1) = (M * t) * t ^ k₀.val := by rw [pow_succ]; ring
  rw [hp] at hsum_le
  exact le_trans hsum_le (mul_le_mul_of_nonneg_right htM.le (pow_nonneg ht0.le _))

/-- Any curve `γ : ℝ → Fin m → ℝ` real-analytic at `0` admits higher jet coefficients
`cTail` agreeing with `γ` to order `D` at `0`. -/
theorem exists_jetTail_agreesToOrder_of_analyticAt {n m : ℕ} (D : ℕ)
    (x : Fin n → ℝ) (s₀ : ℝ) {γ : ℝ → Fin m → ℝ} (hγ : AnalyticAt ℝ γ 0) :
    ∃ cTail : Fin m → Fin D → ℝ,
      ∀ j : Fin m,
        AgreesToOrder D (fun t ↦ γ t j) (jetCurvePoly (packJet x s₀ (γ 0) cTail) j) := by
  have hcoord : ∀ j : Fin m, ∃ p : FormalMultilinearSeries ℝ ℝ ℝ,
      HasFPowerSeriesAt (fun t ↦ γ t j) p 0 := fun j ↦
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).analyticAt
      (γ 0)).comp hγ
  choose p hp using hcoord
  let cTail : Fin m → Fin D → ℝ := fun j d ↦ p j (d.val + 1) (fun _ ↦ 1)
  refine ⟨cTail, fun j ↦ ?_⟩
  have hsum_eq : ∀ t : ℝ, (p j).partialSum (D + 1) t =
      (jetCurvePoly (packJet x s₀ (γ 0) cTail) j).eval t := fun t ↦ by
    rw [FormalMultilinearSeries.partialSum, Finset.sum_range_succ', jetCurvePoly_eval,
      jetC0_packJet]
    have h0 : p j 0 (fun _ ↦ t) = γ 0 j := (hp j).coeff_zero (fun _ ↦ t)
    rw [h0, add_comm]
    congr 1
    rw [← Fin.sum_univ_eq_sum_range (fun d ↦ p j (d + 1) (fun _ ↦ t)) D]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    have hsm : (fun _ : Fin (d.val + 1) ↦ t) = fun _ ↦ t • (1 : ℝ) := by ext _; simp
    rw [hsm, (p j (d.val + 1)).map_smul_univ]
    simp [cTail, mul_comm]
  have hbig := (hp j).isBigO_sub_partialSum_pow (D + 1)
  rw [AgreesToOrder]
  simpa only [zero_add, Real.norm_eq_abs, hsum_eq] using hbig

/-- Forward vanishing extraction: if `P` vanishes along `t ↦ (x, s₀ + σ t^N, γ t)` near `0+`
and `γ` agrees with `jetCurvePoly w` to order `D`, then every `jetCoeffPoly` of `P` vanishes at
`w`. -/
theorem jetCoeffPoly_eq_zero_of_eventually_eq_zero {n m N D : ℕ} (hN : 1 ≤ N) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {γ : ℝ → Fin m → ℝ}
    (hγ : ∀ j : Fin m, AgreesToOrder D (fun t ↦ γ t j) (jetCurvePoly w j))
    (hzero : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t)) = 0) :
    ∀ k : Fin (D + 1),
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P k) w = 0 := by
  have hag := isBigO_sub_trunc_of_agreesToOrder
    (agreesToOrder_evalExpPoly_evalJetPoly hN σ P w hγ)
  let a : Fin (D + 1) → ℝ := fun k ↦ (evalJetPoly N σ P w).coeff k.val
  intro k
  rw [← evalJetPoly_coeff]
  by_contra hne_k
  have hex : ∃ idx : ℕ, ∃ hk : idx < D + 1, a ⟨idx, hk⟩ ≠ 0 := ⟨k.val, k.isLt, hne_k⟩
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, ha₀⟩ := Nat.find_spec hex
  have hprev : ∀ j : Fin (D + 1), j.val < k₀ → a j = 0 := fun j hj ↦ by
    by_contra hja; exact Nat.find_min hex hj ⟨j.isLt, hja⟩
  have hbd := eventually_abs_sub_leading_le hag ⟨k₀, hk₀⟩ hprev
    (half_pos (abs_pos.mpr ha₀))
  obtain ⟨t, ht0, htle, htpos⟩ := (hzero.and (hbd.and self_mem_nhdsWithin)).exists
  rw [ht0, zero_sub, abs_neg, abs_mul, abs_of_pos (pow_pos htpos _)] at htle
  have hpos_mul : 0 < |a ⟨k₀, hk₀⟩| * t ^ k₀ :=
    mul_pos (abs_pos.mpr ha₀) (pow_pos htpos _)
  linarith

/-- Forward leading-order extraction: if `|P(x, s₀ + σ t^N, γ t)| ≥ t ^ E` near `0+` with
`E ≤ D`, then the first nonzero jet coefficient occurs at some index `k ≤ E`. -/
theorem exists_jetCoeffPoly_ne_zero_of_eventually_ge_pow {n m N D E : ℕ} (hN : 1 ≤ N)
    (hED : E ≤ D) (σ : ℝ) (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {γ : ℝ → Fin m → ℝ}
    (hγ : ∀ j : Fin m, AgreesToOrder D (fun t ↦ γ t j) (jetCurvePoly w j))
    (hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ E ≤ |evalExpPoly le_rfl P
      (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))|) :
    ∃ k : Fin (E + 1),
      (∀ j : Fin (D + 1), j.val < k.val →
        evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P j) w = 0) ∧
      evalExpPoly (Nat.le_add_right _ _)
        (jetCoeffPoly n m N D σ P ⟨k.val, by omega⟩) w ≠ 0 := by
  have hag := isBigO_sub_trunc_of_agreesToOrder
    (agreesToOrder_evalExpPoly_evalJetPoly hN σ P w hγ)
  let a : Fin (D + 1) → ℝ := fun k ↦ (evalJetPoly N σ P w).coeff k.val
  have hex : ∃ k : ℕ, ∃ hk : k < E + 1, a ⟨k, by omega⟩ ≠ 0 := by
    by_contra hall
    push Not at hall
    have hprev : ∀ j : Fin (D + 1), j.val < E → a j = 0 := fun j hj ↦ hall j.val (by omega)
    have haE : (evalJetPoly N σ P w).coeff E = 0 := hall E (Nat.lt_succ_self E)
    have hbd := eventually_abs_sub_leading_le hag ⟨E, by omega⟩ hprev
      (by norm_num : (0 : ℝ) < 1 / 2)
    obtain ⟨t, htge, htle, htpos⟩ := (hge.and (hbd.and self_mem_nhdsWithin)).exists
    dsimp only at htle
    rw [haE, zero_mul, sub_zero] at htle
    have hpow_pos : 0 < t ^ E := pow_pos htpos E
    linarith
  let k₀ : ℕ := Nat.find hex
  obtain ⟨hk₀, ha₀⟩ := Nat.find_spec hex
  refine ⟨⟨k₀, hk₀⟩, fun j hj ↦ ?_, ?_⟩
  · rw [← evalJetPoly_coeff]
    by_contra hja; exact Nat.find_min hex hj ⟨by omega, hja⟩
  · rw [← evalJetPoly_coeff]; exact ha₀

/-- Forward positivity extraction: if `0 < P(x, s₀ + σ t^N, γ t)` and `t ^ E ≤ |P(...)|` near
`0+` (`E ≤ D`), then the first nonzero jet coefficient occurs at some `k ≤ E` and is strictly
positive. -/
theorem exists_jetCoeffPoly_pos_of_eventually_pos_ge_pow {n m N D E : ℕ} (hN : 1 ≤ N)
    (hED : E ≤ D) (σ : ℝ) (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {γ : ℝ → Fin m → ℝ}
    (hγ : ∀ j : Fin m, AgreesToOrder D (fun t ↦ γ t j) (jetCurvePoly w j))
    (hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t)))
    (hge : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ E ≤ |evalExpPoly le_rfl P
      (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (γ t))|) :
    ∃ k : Fin (E + 1),
      (∀ j : Fin (D + 1), j.val < k.val →
        evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P j) w = 0) ∧
      0 < evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P ⟨k.val, by omega⟩) w := by
  obtain ⟨k, hprev, hne⟩ :=
    exists_jetCoeffPoly_ne_zero_of_eventually_ge_pow hN hED σ P w hγ hge
  refine ⟨k, hprev, ?_⟩
  by_contra hle
  push Not at hle
  have hneg :
      evalExpPoly (Nat.le_add_right _ _)
        (jetCoeffPoly n m N D σ P ⟨k.val, by omega⟩) w < 0 :=
    lt_of_le_of_ne hle hne
  have hag := isBigO_sub_trunc_of_agreesToOrder
    (agreesToOrder_evalExpPoly_evalJetPoly hN σ P w hγ)
  let a : Fin (D + 1) → ℝ := fun j ↦ (evalJetPoly N σ P w).coeff j.val
  have hak_neg : a ⟨k.val, by omega⟩ < 0 := by simpa [a, evalJetPoly_coeff] using hneg
  have hbd := eventually_abs_sub_leading_le hag ⟨k.val, by omega⟩
    (fun j hj ↦ by simpa [a, evalJetPoly_coeff] using hprev j hj)
    (half_pos (neg_pos.mpr hak_neg))
  obtain ⟨t, htpos_f, htle, htpos⟩ := (hpos.and (hbd.and self_mem_nhdsWithin)).exists
  have hup := (abs_le.mp htle).2
  have hneg_rhs : (a ⟨k.val, by omega⟩ + (-a ⟨k.val, by omega⟩) / 2) * t ^ k.val < 0 :=
    mul_neg_of_neg_of_pos (by linarith) (pow_pos htpos k.val)
  linarith

/-! ### Section 5: Fiber Derivatives, Lipschitz Bounds, and Newton–Kantorovich Lifting -/

/-- Fiber embedding `y ↦ (0, y)` from `Fin m → ℝ` into `Fin ((n + 1) + m) → ℝ`. -/
private def fiberInclCLM (n m : ℕ) : (Fin m → ℝ) →L[ℝ] (Fin ((n + 1) + m) → ℝ) :=
  ContinuousLinearMap.pi fun idx ↦
    Fin.addCases (fun _ ↦ 0) (fun j ↦ ContinuousLinearMap.proj (R := ℝ) j) idx

private lemma hasFDerivAt_append_fiber {n m : ℕ} (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) :
    HasFDerivAt (fun y' : Fin m → ℝ ↦ Fin.append z y') (fiberInclCLM n m) y := by
  have heq : (fun y' : Fin m → ℝ ↦ Fin.append z y') =
      fun y' ↦ Fin.append z 0 + fiberInclCLM n m y' := by
    ext y' idx
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) idx <;> simp [fiberInclCLM]
  rw [heq]
  simpa using
    (hasFDerivAt_const (Fin.append z (0 : Fin m → ℝ)) y).add (fiberInclCLM n m).hasFDerivAt

/-- Fiber Fréchet derivative of a single exponential polynomial `P(x, s, y)` in `y`. -/
private lemma hasFDerivAt_evalExpPoly_fiber {n m : ℕ}
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) :
    HasFDerivAt (fun y' : Fin m → ℝ ↦ evalExpPoly le_rfl P (Fin.append z y'))
      (∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
        (Fin.append z y) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j) y := by
  have hcomp := (hasFDerivAt_evalExpPoly le_rfl P (Fin.append z y)).comp y
    (hasFDerivAt_append_fiber z y)
  have hderiv :
      (∑ j : Fin ((n + 1) + m), evalExpPoly le_rfl (partialExpPoly j P) (Fin.append z y) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin ((n + 1) + m) ↦ ℝ) j).comp
          (fiberInclCLM n m) =
      ∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
        (Fin.append z y) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    refine ContinuousLinearMap.ext fun v ↦ ?_
    simp only [ContinuousLinearMap.comp_apply, FunLike.coe_sum, Finset.sum_apply,
      FunLike.coe_smul, Pi.smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul,
      fiberInclCLM, ContinuousLinearMap.pi_apply]
    rw [Fin.sum_univ_add]
    simp
  rw [hderiv] at hcomp
  exact hcomp

/-- The `m × m` fiber Jacobian matrix of `H` with respect to `y`. -/
private noncomputable def fiberJacMat {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  fun i j ↦ evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) (H i)) (Fin.append z y)

private lemma fiberJacMat_det {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) :
    (fiberJacMat H z y).det = evalExpPoly le_rfl (fiberJacDet H) (Fin.append z y) := by
  let M : Matrix (Fin m) (Fin m)
      (MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ) :=
    Matrix.of fun i j ↦ partialExpPoly (Fin.natAdd (n + 1) j) (H i)
  have hdet : fiberJacDet H = M.det := rfl
  rw [hdet, evalExpPoly_def, RingHom.map_det]
  rfl

private lemma hasFDerivAt_evalExpPoly_fiber_pi {n m : ℕ}
    (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (z : Fin (n + 1) → ℝ) (y : Fin m → ℝ) :
    HasFDerivAt
      (fun y' : Fin m → ℝ ↦ fun i : Fin m ↦ evalExpPoly le_rfl (H i) (Fin.append z y'))
      ((fiberJacMat H z y).mulVecLin.toContinuousLinearMap) y := by
  have hpi : (fiberJacMat H z y).mulVecLin.toContinuousLinearMap =
      ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) (H i))
          (Fin.append z y) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j := by
    ext v i
    simp [fiberJacMat, Matrix.mulVec, dotProduct]
  rw [hpi, hasFDerivAt_pi]
  intro i
  exact hasFDerivAt_evalExpPoly_fiber (H i) z y

/-- Operator-norm bound for a matrix with uniformly bounded entries. -/
private lemma opNorm_mulVecLin_le_of_entry_le {m : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    {M : ℝ} (hM : 0 ≤ M) (hA : ∀ i j : Fin m, |A i j| ≤ M) :
    ‖A.mulVecLin.toContinuousLinearMap‖ ≤ (m : ℝ) * M := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun v ↦ ?_
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
  change |∑ j : Fin m, A i j * v j| ≤ (m : ℝ) * M * ‖v‖
  calc |∑ j : Fin m, A i j * v j|
      ≤ ∑ j : Fin m, |A i j * v j| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _j : Fin m, M * ‖v‖ := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [abs_mul]
        exact mul_le_mul (hA i j) (norm_le_pi_norm v j) (abs_nonneg _) hM
    _ = (m : ℝ) * M * ‖v‖ := by simp [mul_assoc]

private lemma continuous_append_snoc_prod {n m : ℕ} (x : Fin n → ℝ) :
    Continuous (fun p : ℝ × (Fin m → ℝ) ↦ Fin.append (Fin.snoc x p.1) p.2) := by
  refine continuous_pi fun idx ↦ Fin.addCases (fun u ↦ ?_) (fun j ↦ ?_) idx
  · refine Fin.lastCases ?_ (fun i ↦ ?_) u
    · simpa using continuous_fst
    · simpa using continuous_const
  · convert ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j).comp
        (ContinuousLinearMap.snd ℝ ℝ (Fin m → ℝ))).continuous using 1
    ext p; simp

/-- Uniform fiber Lipschitz bound for any exponential polynomial on `Icc (s₀ - 1) (s₀ + 1) ×
closedBall c₀ 2`. -/
private lemma exists_lipschitz_evalExpPoly_fiber {n m : ℕ}
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (x : Fin n → ℝ) (s₀ : ℝ) (c₀ : Fin m → ℝ) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y₁ ∈ Metric.closedBall c₀ 2, ∀ y₂ ∈ Metric.closedBall c₀ 2,
        |evalExpPoly le_rfl P (Fin.append (Fin.snoc x s) y₁) -
          evalExpPoly le_rfl P (Fin.append (Fin.snoc x s) y₂)| ≤ L * ‖y₁ - y₂‖ := by
  let K : Set (ℝ × (Fin m → ℝ)) :=
    Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall c₀ 2
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall c₀ 2)
  have hcont_app := continuous_append_snoc_prod (m := m) x
  have hbd_j : ∀ j : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
      |evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
        (Fin.append (Fin.snoc x p.1) p.2)| ≤ M := fun j ↦ by
    have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        |evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
          (Fin.append (Fin.snoc x p.1) p.2)|) :=
      continuous_abs.comp ((contDiff_evalExpPoly le_rfl _).continuous.comp hcont_app)
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have := hM p hp
    rw [Real.norm_eq_abs, abs_abs] at this
    exact le_trans this (le_max_left _ _)
  choose Mj hMj0 hMj using hbd_j
  let L : ℝ := ∑ j : Fin m, Mj j
  refine ⟨L, Finset.sum_nonneg fun j _ ↦ hMj0 j, fun s hs y₁ hy₁ y₂ hy₂ ↦ ?_⟩
  have hconv : Convex ℝ (Metric.closedBall c₀ 2) := convex_closedBall c₀ 2
  have hfd : ∀ y ∈ Metric.closedBall c₀ 2,
      HasFDerivWithinAt (fun y' ↦ evalExpPoly le_rfl P (Fin.append (Fin.snoc x s) y'))
        (∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
          (Fin.append (Fin.snoc x s) y) •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j)
        (Metric.closedBall c₀ 2) y :=
    fun y _ ↦ (hasFDerivAt_evalExpPoly_fiber P (Fin.snoc x s) y).hasFDerivWithinAt
  have hnorm : ∀ y ∈ Metric.closedBall c₀ 2,
      ‖∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
        (Fin.append (Fin.snoc x s) y) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) j‖ ≤ L := by
    intro y hy
    refine ContinuousLinearMap.opNorm_le_bound _ (Finset.sum_nonneg fun j _ ↦ hMj0 j) fun v ↦ ?_
    simp only [FunLike.coe_sum, FunLike.coe_smul, Finset.sum_apply, Pi.smul_apply,
      ContinuousLinearMap.proj_apply, smul_eq_mul, Real.norm_eq_abs]
    calc |∑ j : Fin m, evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
            (Fin.append (Fin.snoc x s) y) * v j|
        ≤ ∑ j : Fin m, |evalExpPoly le_rfl (partialExpPoly (Fin.natAdd (n + 1) j) P)
            (Fin.append (Fin.snoc x s) y) * v j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ j : Fin m, Mj j * ‖v‖ := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [abs_mul]
          exact mul_le_mul (hMj j (s, y) ⟨hs, hy⟩) (norm_le_pi_norm v j) (abs_nonneg _) (hMj0 j)
      _ = L * ‖v‖ := (Finset.sum_mul _ _ _).symm
  simpa [Real.norm_eq_abs] using
    hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le hfd hnorm hy₂ hy₁

/-- Lower-order approximation of `P` along `jetCurve w` from a leading nonzero jet coefficient
at order `k₀ ≤ E`. -/
private lemma eventually_ge_pow_of_leading_jetCoeff {n m N D E : ℕ} (hN : 1 ≤ N) (hED : E ≤ D)
    (σ : ℝ) (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) (k₀ : Fin (E + 1))
    (hprev : ∀ j : Fin (D + 1), j.val < k₀.val →
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P j) w = 0)
    (hne : evalExpPoly (Nat.le_add_right _ _)
      (jetCoeffPoly n m N D σ P ⟨k₀.val, by omega⟩) w ≠ 0) :
    let a0 := evalExpPoly (Nat.le_add_right _ _)
      (jetCoeffPoly n m N D σ P ⟨k₀.val, by omega⟩) w
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t)) -
        a0 * t ^ k₀.val| ≤ (|a0| / 2) * t ^ k₀.val := by
  intro a0
  have hγ : ∀ j : Fin m, AgreesToOrder D (fun t ↦ jetCurve w t j) (jetCurvePoly w j) :=
    fun j ↦ by
      rw [AgreesToOrder]
      have h0 : (fun t : ℝ ↦ jetCurve w t j - (jetCurvePoly w j).eval t) = 0 := by ext t; simp
      rw [h0]; exact Asymptotics.isBigO_zero _ _
  have hag := isBigO_sub_trunc_of_agreesToOrder
    (agreesToOrder_evalExpPoly_evalJetPoly hN σ P w hγ)
  have hbd := eventually_abs_sub_leading_le hag ⟨k₀.val, by omega⟩
    (fun j hj ↦ by rw [evalJetPoly_coeff]; exact hprev j hj) (half_pos (abs_pos.mpr hne))
  have ha0 : (evalJetPoly N σ P w).coeff k₀.val = a0 :=
    evalJetPoly_coeff N σ P w ⟨k₀.val, by omega⟩
  simpa only [ha0] using hbd

/-- Helper packaging the eventually-in-compact-box conditions for `s₀ + σ t^N`, `jetCurve w t`,
and `C * t^p ≤ 1` near `0+`. -/
private lemma eventually_curve_in_compact_box {n m N D p : ℕ} (hN : 1 ≤ N) (hp : 1 ≤ p)
    (σ : ℝ) (w : Fin (((n + 1) + m) + m * D) → ℝ) (C : ℝ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      jetS0 w + σ * t ^ N ∈ Set.Icc (jetS0 w - 1) (jetS0 w + 1) ∧
      jetCurve w t ∈ Metric.closedBall (jetC0 w) 1 ∧
      C * t ^ p ≤ 1 := by
  let sCurve : ℝ → ℝ := fun t ↦ jetS0 w + σ * t ^ N
  have hs_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), sCurve t ∈ Set.Icc (jetS0 w - 1) (jetS0 w + 1) := by
    have hc : ContinuousAt sCurve 0 :=
      (continuous_const.add (continuous_const.mul (continuous_pow N))).continuousAt
    have h0 : sCurve 0 = jetS0 w := by simp [sCurve, zero_pow (by omega : N ≠ 0)]
    have hmem : Set.Icc (jetS0 w - 1) (jetS0 w + 1) ∈ 𝓝 (sCurve 0) := by
      rw [h0]; exact Icc_mem_nhds (by linarith) (by linarith)
    exact nhdsWithin_le_nhds (hc.eventually hmem)
  have hy_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), jetCurve w t ∈ Metric.closedBall (jetC0 w) 1 := by
    have hc : ContinuousAt (jetCurve w) 0 := (continuous_jetCurve w).continuousAt
    have hmem : Metric.closedBall (jetC0 w) 1 ∈ 𝓝 (jetCurve w 0) := by
      rw [jetCurve_zero]; exact Metric.closedBall_mem_nhds _ zero_lt_one
    exact nhdsWithin_le_nhds (hc.eventually hmem)
  have hr_ev : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ p ≤ 1 := by
    have hc : ContinuousAt (fun t : ℝ ↦ C * t ^ p) 0 :=
      (continuous_const.mul (continuous_pow p)).continuousAt
    have h0 : C * (0 : ℝ) ^ p < 1 := by
      rw [zero_pow (by omega : p ≠ 0), mul_zero]; exact zero_lt_one
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ), C * t ^ p < 1 :=
      nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds h0))
    exact hlt.mono fun _ h ↦ h.le
  filter_upwards [hs_ev, hy_ev, hr_ev] with t hs hy hr
  exact ⟨hs, hy, hr⟩

/-- **Newton–Kantorovich Jet Lifting Lemma**: if all order-`≤ D` jet coefficients of `H_i`
vanish at `w` and the fiber Jacobian determinant `fiberJacDet H` has a first nonzero jet
coefficient at order `k₀ ≤ E` with `2 * E + 1 ≤ D`, then for all sufficiently small `t > 0`
there exists an exact nonsingular root `yStar t` of `H(x, s₀ + σ t^N, ·) = 0` at distance
`O(t ^ (D + 1 - E))` from `jetCurve w t`. -/
theorem exists_newton_lift_of_jet {n m N D E : ℕ} (hN : 1 ≤ N) (hD : 2 * E + 1 ≤ D)
    (σ : ℝ) (H : Fin m → MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ)
    (hH : ∀ (i : Fin m) (k : Fin (D + 1)),
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ (H i) k) w = 0)
    (hΔ : ∃ k₀ : Fin (E + 1),
      (∀ j : Fin (D + 1), j.val < k₀.val →
        evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ (fiberJacDet H) j) w = 0) ∧
      evalExpPoly (Nat.le_add_right _ _)
        (jetCoeffPoly n m N D σ (fiberJacDet H) ⟨k₀.val, by omega⟩) w ≠ 0) :
    ∃ (yStar : ℝ → Fin m → ℝ) (C : ℝ), 0 ≤ C ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ),
        ‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E) ∧
        (∀ i : Fin m, evalExpPoly le_rfl (H i)
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) = 0) ∧
        evalExpPoly le_rfl (fiberJacDet H)
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) ≠ 0 := by
  classical
  obtain ⟨k₀, hΔprev, hΔne⟩ := hΔ
  let x := jetX w
  let s₀ := jetS0 w
  let c₀ := jetC0 w
  let sCurve : ℝ → ℝ := fun t ↦ s₀ + σ * t ^ N
  let yTilde : ℝ → Fin m → ℝ := jetCurve w
  -- Step 1: Lower bound on `|Δ(t)|` along `(x, sCurve t, yTilde t)`.
  let a0 : ℝ := evalExpPoly (Nat.le_add_right _ _)
    (jetCoeffPoly n m N D σ (fiberJacDet H) ⟨k₀.val, by omega⟩) w
  let cΔ : ℝ := |a0| / 2
  have hcΔ_pos : 0 < cΔ := half_pos (abs_pos.mpr hΔne)
  have hΔ_approx := eventually_ge_pow_of_leading_jetCoeff hN (by omega : E ≤ D) σ
    (fiberJacDet H) w k₀ hΔprev hΔne
  have hΔ_lb : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      cΔ * t ^ E ≤ |evalExpPoly le_rfl (fiberJacDet H)
        (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))| := by
    filter_upwards [hΔ_approx, self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t ht htpos ht1
    have ht0 : (0 : ℝ) < t := htpos
    have htri := abs_sub_abs_le_abs_sub (a0 * t ^ k₀.val)
      (evalExpPoly le_rfl (fiberJacDet H) (Fin.append (Fin.snoc x (sCurve t)) (yTilde t)))
    rw [abs_sub_comm, abs_mul, abs_of_pos (pow_pos ht0 _)] at htri
    have h1 : cΔ * t ^ k₀.val ≤ |evalExpPoly le_rfl (fiberJacDet H)
        (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))| := by
      dsimp only [cΔ, a0, x, sCurve, s₀, yTilde] at ht htri ⊢; linarith
    exact le_trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) hcΔ_pos.le) h1
  -- Step 2: Residual bound `‖H(x, sCurve t, yTilde t)‖ ≤ CH * t ^ (D + 1)`.
  have hγ_self : ∀ j : Fin m, AgreesToOrder D (fun t ↦ yTilde t j) (jetCurvePoly w j) :=
    fun j ↦ by
      rw [AgreesToOrder]
      have h0 : (fun t : ℝ ↦ yTilde t j - (jetCurvePoly w j).eval t) = 0 := by
        ext t; simp [yTilde]
      rw [h0]; exact Asymptotics.isBigO_zero _ _
  have hHi_bd : ∀ i : Fin m, ∃ Ci : ℝ, 0 ≤ Ci ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |evalExpPoly le_rfl (H i) (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))| ≤
        Ci * t ^ (D + 1) := fun i ↦ by
    have hag := isBigO_sub_trunc_of_agreesToOrder
      (agreesToOrder_evalExpPoly_evalJetPoly hN σ (H i) w hγ_self)
    obtain ⟨Ci, hCi⟩ := Asymptotics.isBigO_iff.mp hag
    refine ⟨max Ci 0, le_max_right _ _, ?_⟩
    filter_upwards [nhdsWithin_le_nhds hCi, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0 : ℝ) < t := htpos
    have hsum0 : ∑ k : Fin (D + 1), (evalJetPoly N σ (H i) w).coeff k.val * t ^ k.val = 0 := by
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      rw [evalJetPoly_coeff, hH i k, zero_mul]
    rw [hsum0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos ht0, abs_of_pos (pow_pos ht0 _)] at ht
    exact le_trans ht (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _))
  choose Ci hCi0 hCi using hHi_bd
  let CH : ℝ := ∑ i : Fin m, Ci i
  have hCH0 : 0 ≤ CH := Finset.sum_nonneg fun i _ ↦ hCi0 i
  have hH_res : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      ‖fun i : Fin m ↦ evalExpPoly le_rfl (H i)
        (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))‖ ≤ CH * t ^ (D + 1) := by
    have hall : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i : Fin m,
        |evalExpPoly le_rfl (H i) (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))| ≤
          Ci i * t ^ (D + 1) := Filter.eventually_all.mpr hCi
    filter_upwards [hall, self_mem_nhdsWithin] with t ht htpos
    have ht0 : (0 : ℝ) < t := htpos
    refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun i ↦ ?_
    calc |evalExpPoly le_rfl (H i) (Fin.append (Fin.snoc x (sCurve t)) (yTilde t))|
        ≤ Ci i * t ^ (D + 1) := ht i
      _ ≤ CH * t ^ (D + 1) := mul_le_mul_of_nonneg_right
          (Finset.single_le_sum (fun j _ ↦ hCi0 j) (Finset.mem_univ i)) (pow_nonneg ht0.le _)
  -- Step 3: Compact bounds on `adjugate(J)`, fiber Lipschitz of `J`, and fiber Lipschitz of `Δ`.
  let K : Set (ℝ × (Fin m → ℝ)) :=
    Set.Icc (s₀ - 1) (s₀ + 1) ×ˢ Metric.closedBall c₀ 2
  have hK_comp : IsCompact K := isCompact_Icc.prod (isCompact_closedBall c₀ 2)
  have hcont_app := continuous_append_snoc_prod (m := m) x
  have hJ_entry_cont : ∀ i j : Fin m, Continuous (fun p : ℝ × (Fin m → ℝ) ↦
      fiberJacMat H (Fin.snoc x p.1) p.2 i j) := fun i j ↦
    (contDiff_evalExpPoly le_rfl _).continuous.comp hcont_app
  have hadj_bd : ∀ i j : Fin m, ∃ M : ℝ, 0 ≤ M ∧ ∀ p ∈ K,
      |Matrix.adjugate (fiberJacMat H (Fin.snoc x p.1) p.2) i j| ≤ M := fun i j ↦ by
    have hcont : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
        |Matrix.adjugate (fiberJacMat H (Fin.snoc x p.1) p.2) i j|) := by
      have hdet : Continuous (fun p : ℝ × (Fin m → ℝ) ↦
          Matrix.adjugate (fiberJacMat H (Fin.snoc x p.1) p.2) i j) := by
        simp only [Matrix.adjugate_apply, Matrix.det_apply]
        refine continuous_finsetSum _ fun τ _ ↦ continuous_const.smul ?_
        refine continuous_finsetProd _ fun a _ ↦ ?_
        by_cases h : τ a = j
        · simp only [h, Matrix.updateRow_self]; exact continuous_const
        · simp only [Matrix.updateRow_ne h]; exact hJ_entry_cont (τ a) a
      exact continuous_abs.comp hdet
    obtain ⟨M, hM⟩ := hK_comp.exists_bound_of_continuousOn hcont.continuousOn
    refine ⟨max M 0, le_max_right _ _, fun p hp ↦ ?_⟩
    have := hM p hp
    rw [Real.norm_eq_abs, abs_abs] at this
    exact le_trans this (le_max_left _ _)
  choose Madj hMadj0 hMadj using hadj_bd
  let M_adj_entry : ℝ := ∑ i : Fin m, ∑ j : Fin m, Madj i j
  have hM_adj_entry0 : 0 ≤ M_adj_entry :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hMadj0 i j
  let M_adj : ℝ := (m : ℝ) * M_adj_entry
  have hM_adj0 : 0 ≤ M_adj := by positivity
  have hM_adj_op : ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1), ∀ y ∈ Metric.closedBall c₀ 2,
      ‖(Matrix.adjugate (fiberJacMat H (Fin.snoc x s) y)).mulVecLin.toContinuousLinearMap‖ ≤
        M_adj := fun s hs y hy ↦ by
    refine opNorm_mulVecLin_le_of_entry_le _ hM_adj_entry0 fun i j ↦ ?_
    exact le_trans (hMadj i j (s, y) ⟨hs, hy⟩)
      (le_trans (Finset.single_le_sum (fun j' _ ↦ hMadj0 i j') (Finset.mem_univ j))
        (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hMadj0 i' j')
          (Finset.mem_univ i)))
  have hJ_lip_entry : ∀ i j : Fin m, ∃ L : ℝ, 0 ≤ L ∧
      ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y₁ ∈ Metric.closedBall c₀ 2, ∀ y₂ ∈ Metric.closedBall c₀ 2,
        |(fiberJacMat H (Fin.snoc x s) y₁) i j - (fiberJacMat H (Fin.snoc x s) y₂) i j| ≤
          L * ‖y₁ - y₂‖ := fun i j ↦
    exists_lipschitz_evalExpPoly_fiber (partialExpPoly (Fin.natAdd (n + 1) j) (H i)) x s₀ c₀
  choose Lij hLij0 hLij using hJ_lip_entry
  let L_J_entry : ℝ := ∑ i : Fin m, ∑ j : Fin m, Lij i j
  have hLJ_entry0 : 0 ≤ L_J_entry :=
    Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ hLij0 i j
  let L_J : ℝ := (m : ℝ) * L_J_entry
  have hLJ0 : 0 ≤ L_J := by positivity
  have hJ_lip : ∀ s ∈ Set.Icc (s₀ - 1) (s₀ + 1),
      ∀ y₁ ∈ Metric.closedBall c₀ 2, ∀ y₂ ∈ Metric.closedBall c₀ 2,
        ‖(fiberJacMat H (Fin.snoc x s) y₁ -
            fiberJacMat H (Fin.snoc x s) y₂).mulVecLin.toContinuousLinearMap‖ ≤
          L_J * ‖y₁ - y₂‖ := fun s hs y₁ hy₁ y₂ hy₂ ↦ by
    have hbound := opNorm_mulVecLin_le_of_entry_le
      (fiberJacMat H (Fin.snoc x s) y₁ - fiberJacMat H (Fin.snoc x s) y₂)
      (mul_nonneg hLJ_entry0 (norm_nonneg _)) fun i j ↦ by
        simp only [Matrix.sub_apply]
        exact le_trans (hLij i j s hs y₁ hy₁ y₂ hy₂) (mul_le_mul_of_nonneg_right
          (le_trans (Finset.single_le_sum (fun j' _ ↦ hLij0 i j') (Finset.mem_univ j))
            (Finset.single_le_sum (fun i' _ ↦ Finset.sum_nonneg fun j' _ ↦ hLij0 i' j')
              (Finset.mem_univ i))) (norm_nonneg _))
    simpa only [L_J, mul_assoc] using hbound
  obtain ⟨LΔ, hLΔ0, hLΔ⟩ := exists_lipschitz_evalExpPoly_fiber (fiberJacDet H) x s₀ c₀
  -- Step 4: Radius `ρ(t) = C_rad * t ^ (D + 1 - E)` and contraction for small `t > 0`.
  let C_rad : ℝ := 2 * ((M_adj / cΔ) * CH + 1)
  have hC_rad0 : 0 ≤ C_rad := by positivity
  have hbox := eventually_curve_in_compact_box hN (by omega : 1 ≤ D + 1 - E) σ w C_rad
  have hpow2 : ∀ᶠ t in 𝓝[>] (0 : ℝ),
      (M_adj / cΔ) * L_J * C_rad * t ^ (D + 1 - 2 * E) ≤ 1 / 2 := by
    have hc : ContinuousAt (fun t : ℝ ↦ (M_adj / cΔ) * L_J * C_rad * t ^ (D + 1 - 2 * E)) 0 :=
      (continuous_const.mul (continuous_pow _)).continuousAt
    have h0 : (M_adj / cΔ) * L_J * C_rad * (0 : ℝ) ^ (D + 1 - 2 * E) < 1 / 2 := by
      rw [zero_pow (by omega : D + 1 - 2 * E ≠ 0), mul_zero]; norm_num
    have hlt : ∀ᶠ t in 𝓝[>] (0 : ℝ),
        (M_adj / cΔ) * L_J * C_rad * t ^ (D + 1 - 2 * E) < 1 / 2 :=
      nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds h0))
    exact hlt.mono fun _ h ↦ h.le
  have hpow3 : ∀ᶠ t in 𝓝[>] (0 : ℝ), LΔ * C_rad * t ^ (D + 1 - 2 * E) < cΔ / 2 := by
    have hc : ContinuousAt (fun t : ℝ ↦ LΔ * C_rad * t ^ (D + 1 - 2 * E)) 0 :=
      (continuous_const.mul (continuous_pow _)).continuousAt
    have h0 : LΔ * C_rad * (0 : ℝ) ^ (D + 1 - 2 * E) < cΔ / 2 := by
      rw [zero_pow (by omega : D + 1 - 2 * E ≠ 0), mul_zero]; exact half_pos hcΔ_pos
    exact nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds h0))
  have hex_t : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ y : Fin m → ℝ,
      ‖y - yTilde t‖ ≤ C_rad * t ^ (D + 1 - E) ∧
      (∀ i : Fin m, evalExpPoly le_rfl (H i) (Fin.append (Fin.snoc x (sCurve t)) y) = 0) ∧
      evalExpPoly le_rfl (fiberJacDet H) (Fin.append (Fin.snoc x (sCurve t)) y) ≠ 0 := by
    filter_upwards [hΔ_lb, hH_res, self_mem_nhdsWithin, hbox, hpow2, hpow3] with
      t hΔt hHt htpos ⟨hst, hyt, hρ1⟩ hcontr hΔpert
    have ht0 : (0 : ℝ) < t := htpos
    let zt : Fin (n + 1) → ℝ := Fin.snoc x (sCurve t)
    let J0 : Matrix (Fin m) (Fin m) ℝ := fiberJacMat H zt (yTilde t)
    let Δ0 : ℝ := J0.det
    have hΔ0_eq : Δ0 = evalExpPoly le_rfl (fiberJacDet H) (Fin.append zt (yTilde t)) :=
      fiberJacMat_det H zt (yTilde t)
    have hΔ0_ge : cΔ * t ^ E ≤ |Δ0| := by rwa [hΔ0_eq]
    have hΔ0_ne : Δ0 ≠ 0 := by
      have : 0 < |Δ0| := lt_of_lt_of_le (mul_pos hcΔ_pos (pow_pos ht0 E)) hΔ0_ge
      exact abs_pos.mp this
    let A : Matrix (Fin m) (Fin m) ℝ := Δ0⁻¹ • Matrix.adjugate J0
    have hAJ : A * J0 = 1 := by
      simp [A, Matrix.adjugate_mul, hΔ0_ne, Δ0]
    have hJA : J0 * A = 1 := by
      simp [A, Matrix.mul_adjugate, hΔ0_ne, Δ0]
    have hyt2 : yTilde t ∈ Metric.closedBall c₀ 2 :=
      Metric.closedBall_subset_closedBall (by norm_num) hyt
    have hA_op : ‖A.mulVecLin.toContinuousLinearMap‖ ≤ (M_adj / cΔ) / t ^ E := by
      have hsc : A.mulVecLin.toContinuousLinearMap =
          Δ0⁻¹ • (Matrix.adjugate J0).mulVecLin.toContinuousLinearMap := by
        ext v i; simp [A]
      rw [hsc, norm_smul, Real.norm_eq_abs, abs_inv]
      have hinv : |Δ0|⁻¹ ≤ (cΔ * t ^ E)⁻¹ :=
        inv_anti₀ (mul_pos hcΔ_pos (pow_pos ht0 E)) hΔ0_ge
      calc |Δ0|⁻¹ * ‖(Matrix.adjugate J0).mulVecLin.toContinuousLinearMap‖
          ≤ (cΔ * t ^ E)⁻¹ * M_adj :=
            mul_le_mul hinv (hM_adj_op (sCurve t) hst (yTilde t) hyt2)
              (norm_nonneg _) (by positivity)
        _ = (M_adj / cΔ) / t ^ E := by
            field_simp [hcΔ_pos.ne', (pow_pos ht0 E).ne']
    let Φ : (Fin m → ℝ) → (Fin m → ℝ) :=
      fun y i ↦ evalExpPoly le_rfl (H i) (Fin.append zt y)
    let T : (Fin m → ℝ) → (Fin m → ℝ) := fun y ↦ y - A.mulVec (Φ y)
    let ρ : ℝ := C_rad * t ^ (D + 1 - E)
    have hρ0 : 0 ≤ ρ := by positivity
    let B : Set (Fin m → ℝ) := Metric.closedBall (yTilde t) ρ
    have hB_sub : B ⊆ Metric.closedBall c₀ 2 := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy hyt ⊢
      have htri : ‖y - c₀‖ ≤ ‖y - yTilde t‖ + ‖yTilde t - c₀‖ := by
        simpa only [sub_add_sub_cancel] using norm_add_le (y - yTilde t) (yTilde t - c₀)
      linarith
    have hT_fderiv : ∀ y : Fin m → ℝ,
        HasFDerivAt T ((A * (J0 - fiberJacMat H zt y)).mulVecLin.toContinuousLinearMap) y :=
      fun y ↦ by
        have hΦ := hasFDerivAt_evalExpPoly_fiber_pi H zt y
        have hsub :=
          (hasFDerivAt_id y).sub (A.mulVecLin.toContinuousLinearMap.hasFDerivAt.comp y hΦ)
        have hTeq : T = id - (A.mulVecLin.toContinuousLinearMap ∘ Φ) := by
          ext y' i; simp [T]
        have hDeq :
            (A * (J0 - fiberJacMat H zt y)).mulVecLin.toContinuousLinearMap =
            ContinuousLinearMap.id ℝ (Fin m → ℝ) -
              A.mulVecLin.toContinuousLinearMap.comp
                (fiberJacMat H zt y).mulVecLin.toContinuousLinearMap := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (A * (J0 - fiberJacMat H zt y)).mulVec v =
            v - A.mulVec ((fiberJacMat H zt y).mulVec v)
          rw [Matrix.mul_sub, Matrix.sub_mulVec, hAJ, Matrix.one_mulVec, Matrix.mulVec_mulVec]
        rw [hTeq, hDeq]
        exact hsub
    have hDT_bd : ∀ y ∈ B,
        ‖(A * (J0 - fiberJacMat H zt y)).mulVecLin.toContinuousLinearMap‖ ≤ 1 / 2 :=
      fun y hy ↦ by
        have hcomp_op : (A * (J0 - fiberJacMat H zt y)).mulVecLin.toContinuousLinearMap =
            A.mulVecLin.toContinuousLinearMap.comp
              (J0 - fiberJacMat H zt y).mulVecLin.toContinuousLinearMap := by
          refine ContinuousLinearMap.ext fun v ↦ ?_
          change (A * (J0 - fiberJacMat H zt y)).mulVec v =
            A.mulVec ((J0 - fiberJacMat H zt y).mulVec v)
          rw [Matrix.mulVec_mulVec]
        rw [hcomp_op]
        have hy_dist : ‖yTilde t - y‖ ≤ ρ := by
          rw [norm_sub_rev]; simpa [B, Metric.mem_closedBall, dist_eq_norm] using hy
        have hpow_div : t ^ (D + 1 - E) / t ^ E = t ^ (D + 1 - 2 * E) := by
          have hsum : (D + 1 - 2 * E) + E = D + 1 - E := by omega
          conv_lhs => rw [← hsum, pow_add]
          rw [mul_div_cancel_right₀ _ (pow_pos ht0 E).ne']
        calc ‖A.mulVecLin.toContinuousLinearMap.comp
              (J0 - fiberJacMat H zt y).mulVecLin.toContinuousLinearMap‖
            ≤ ‖A.mulVecLin.toContinuousLinearMap‖ *
              ‖(J0 - fiberJacMat H zt y).mulVecLin.toContinuousLinearMap‖ :=
              ContinuousLinearMap.opNorm_comp_le _ _
          _ ≤ ((M_adj / cΔ) / t ^ E) * (L_J * ‖yTilde t - y‖) :=
              mul_le_mul hA_op (hJ_lip (sCurve t) hst (yTilde t) hyt2 y (hB_sub hy))
                (norm_nonneg _) (by positivity)
          _ ≤ ((M_adj / cΔ) / t ^ E) * (L_J * ρ) :=
              mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hy_dist hLJ0)
                (by positivity)
          _ = (M_adj / cΔ) * L_J * C_rad * (t ^ (D + 1 - E) / t ^ E) := by
              dsimp only [ρ]; ring
          _ = (M_adj / cΔ) * L_J * C_rad * t ^ (D + 1 - 2 * E) := by rw [hpow_div]
          _ ≤ 1 / 2 := hcontr
    have hT_lip :
        ∀ y₁ ∈ B, ∀ y₂ ∈ B, ‖T y₁ - T y₂‖ ≤ (1 / 2) * ‖y₁ - y₂‖ :=
      fun y₁ hy₁ y₂ hy₂ ↦
        (convex_closedBall (yTilde t) ρ).norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun y _ ↦ (hT_fderiv y).hasFDerivWithinAt) hDT_bd hy₂ hy₁
    have hT0 : ‖T (yTilde t) - yTilde t‖ ≤ ρ / 2 := by
      have hsub : T (yTilde t) - yTilde t = -(A.mulVec (Φ (yTilde t))) := by simp [T]
      rw [hsub, norm_neg]
      have hpow_div : t ^ (D + 1) / t ^ E = t ^ (D + 1 - E) := by
        have hsum : (D + 1 - E) + E = D + 1 := by omega
        conv_lhs => rw [← hsum, pow_add]
        rw [mul_div_cancel_right₀ _ (pow_pos ht0 E).ne']
      calc ‖A.mulVec (Φ (yTilde t))‖
          ≤ ‖A.mulVecLin.toContinuousLinearMap‖ * ‖Φ (yTilde t)‖ :=
            A.mulVecLin.toContinuousLinearMap.le_opNorm (Φ (yTilde t))
        _ ≤ ((M_adj / cΔ) / t ^ E) * (CH * t ^ (D + 1)) :=
            mul_le_mul hA_op hHt (norm_nonneg _) (by positivity)
        _ = (M_adj / cΔ) * CH * (t ^ (D + 1) / t ^ E) := by ring
        _ = (M_adj / cΔ) * CH * t ^ (D + 1 - E) := by rw [hpow_div]
        _ ≤ ((M_adj / cΔ) * CH + 1) * t ^ (D + 1 - E) :=
            mul_le_mul_of_nonneg_right (by linarith) (pow_nonneg ht0.le _)
        _ = ρ / 2 := by dsimp only [ρ, C_rad]; ring
    have hMaps : Set.MapsTo T B B := fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_eq_norm] at hy ⊢
      have htri :
          ‖T y - yTilde t‖ ≤ ‖T y - T (yTilde t)‖ + ‖T (yTilde t) - yTilde t‖ := by
        simpa only [sub_add_sub_cancel] using
          norm_add_le (T y - T (yTilde t)) (T (yTilde t) - yTilde t)
      have h1 := hT_lip y hy (yTilde t) (Metric.mem_closedBall_self hρ0)
      linarith
    have hContr : ContractingWith (⟨1 / 2, by norm_num⟩ : NNReal) (hMaps.restrict T B B) := by
      refine ⟨?_, LipschitzWith.of_dist_le_mul fun a b ↦ ?_⟩
      · exact NNReal.coe_lt_coe.mp (show (1 / 2 : ℝ) < 1 by norm_num)
      · rw [Subtype.dist_eq, Subtype.dist_eq, dist_eq_norm, dist_eq_norm]
        exact hT_lip a.val a.property b.val b.property
    obtain ⟨yStar, hyB, hfix, _, _⟩ := hContr.exists_fixedPoint'
      Metric.isClosed_closedBall.isComplete hMaps (Metric.mem_closedBall_self hρ0)
      (edist_ne_top _ _)
    have hΦ0 : Φ yStar = 0 := by
      have hA0 : A.mulVec (Φ yStar) = 0 := sub_eq_self.mp hfix
      calc Φ yStar
          = (1 : Matrix (Fin m) (Fin m) ℝ).mulVec (Φ yStar) := (Matrix.one_mulVec _).symm
        _ = (J0 * A).mulVec (Φ yStar) := by rw [hJA]
        _ = J0.mulVec (A.mulVec (Φ yStar)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = 0 := by rw [hA0, Matrix.mulVec_zero]
    have hΔ_star : evalExpPoly le_rfl (fiberJacDet H) (Fin.append zt yStar) ≠ 0 := by
      have hdiff := hLΔ (sCurve t) hst yStar (hB_sub hyB) (yTilde t) hyt2
      have hyn : ‖yStar - yTilde t‖ ≤ ρ := by
        simpa [B, Metric.mem_closedBall, dist_eq_norm] using hyB
      have hpow_mul : t ^ (D + 1 - E) = t ^ (D + 1 - 2 * E) * t ^ E := by
        rw [← pow_add]; congr 1; omega
      have hpert : |evalExpPoly le_rfl (fiberJacDet H) (Fin.append zt yStar) - Δ0| <
          cΔ * t ^ E := by
        rw [hΔ0_eq]
        calc |evalExpPoly le_rfl (fiberJacDet H) (Fin.append zt yStar) -
              evalExpPoly le_rfl (fiberJacDet H) (Fin.append zt (yTilde t))|
            ≤ LΔ * ‖yStar - yTilde t‖ := hdiff
          _ ≤ LΔ * ρ := mul_le_mul_of_nonneg_left hyn hLΔ0
          _ = (LΔ * C_rad * t ^ (D + 1 - 2 * E)) * t ^ E := by
              dsimp only [ρ]; rw [hpow_mul]; ring
          _ < (cΔ / 2) * t ^ E := mul_lt_mul_of_pos_right hΔpert (pow_pos ht0 E)
          _ < cΔ * t ^ E := mul_lt_mul_of_pos_right (by linarith) (pow_pos ht0 E)
      intro h0
      rw [h0, zero_sub, abs_neg] at hpert
      linarith
    refine ⟨yStar, by simpa [B, Metric.mem_closedBall, dist_eq_norm, ρ] using hyB,
      fun i ↦ congrFun hΦ0 i, hΔ_star⟩
  let yStar : ℝ → Fin m → ℝ := fun t ↦
    if h : ∃ y : Fin m → ℝ,
        ‖y - yTilde t‖ ≤ C_rad * t ^ (D + 1 - E) ∧
        (∀ i : Fin m, evalExpPoly le_rfl (H i) (Fin.append (Fin.snoc x (sCurve t)) y) = 0) ∧
        evalExpPoly le_rfl (fiberJacDet H) (Fin.append (Fin.snoc x (sCurve t)) y) ≠ 0
    then Classical.choose h else yTilde t
  refine ⟨yStar, C_rad, hC_rad0, ?_⟩
  filter_upwards [hex_t] with t ht
  dsimp only [yStar]
  rw [dite_eq_left ht]
  exact Classical.choose_spec ht

/-- Sign preservation along a Newton-lifted curve: if `P` has positive leading jet coefficient
at order `k₀ ≤ E` (`2 * E + 1 ≤ D`) with `‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E)`,
then `0 < P(x, s₀ + σ t^N, yStar t)` for all sufficiently small `t > 0`. -/
theorem eventually_pos_of_lift_jetCoeffPoly_pos {n m N D E : ℕ} (hN : 1 ≤ N)
    (hD : 2 * E + 1 ≤ D) (σ : ℝ)
    (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {yStar : ℝ → Fin m → ℝ} {C : ℝ}
    (hlift : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E))
    (k₀ : Fin (E + 1))
    (hprev : ∀ j : Fin (D + 1), j.val < k₀.val →
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P j) w = 0)
    (hpos : 0 < evalExpPoly (Nat.le_add_right _ _)
      (jetCoeffPoly n m N D σ P ⟨k₀.val, by omega⟩) w) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      0 < evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) := by
  let a0 := evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P ⟨k₀.val, by omega⟩) w
  have happrox :=
    eventually_ge_pow_of_leading_jetCoeff hN (by omega : E ≤ D) σ P w k₀ hprev hpos.ne'
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_evalExpPoly_fiber P (jetX w) (jetS0 w) (jetC0 w)
  have hbox := eventually_curve_in_compact_box hN (by omega : 1 ≤ D + 1 - E) σ w C
  have hpert : ∀ᶠ t in 𝓝[>] (0 : ℝ), L * max C 0 * t ^ (D + 1 - E - k₀.val) < a0 / 2 := by
    have hc : ContinuousAt (fun t : ℝ ↦ L * max C 0 * t ^ (D + 1 - E - k₀.val)) 0 :=
      (continuous_const.mul (continuous_pow _)).continuousAt
    have h0 : L * max C 0 * (0 : ℝ) ^ (D + 1 - E - k₀.val) < a0 / 2 := by
      rw [zero_pow (by omega : D + 1 - E - k₀.val ≠ 0), mul_zero]; exact half_pos hpos
    exact nhdsWithin_le_nhds (hc.eventually (Iio_mem_nhds h0))
  filter_upwards [happrox, hlift, hbox, hpert, self_mem_nhdsWithin] with
    t hap hl ⟨hst, hyt, hr1⟩ hpt htpos
  have ht0 : (0 : ℝ) < t := htpos
  have hyt2 : jetCurve w t ∈ Metric.closedBall (jetC0 w) 2 :=
    Metric.closedBall_subset_closedBall (by norm_num) hyt
  have hys2 : yStar t ∈ Metric.closedBall (jetC0 w) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hyt ⊢
    have htri := dist_triangle (yStar t) (jetCurve w t) (jetC0 w)
    simp only [dist_eq_norm] at htri; linarith
  have hlip := hL (jetS0 w + σ * t ^ N) hst (yStar t) hys2 (jetCurve w t) hyt2
  have hbase : (a0 / 2) * t ^ k₀.val ≤
      evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t)) := by
    rw [abs_of_pos hpos] at hap
    linarith [(abs_le.mp hap).1]
  have hpow_mul : t ^ (D + 1 - E) = t ^ (D + 1 - E - k₀.val) * t ^ k₀.val := by
    rw [← pow_add]; congr 1; omega
  have hdiff_lt :
      |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
        evalExpPoly le_rfl P
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))| <
      (a0 / 2) * t ^ k₀.val := by
    calc |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
          evalExpPoly le_rfl P
            (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))|
        ≤ L * ‖yStar t - jetCurve w t‖ := hlip
      _ ≤ L * (max C 0 * t ^ (D + 1 - E)) :=
          mul_le_mul_of_nonneg_left (le_trans hl (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg ht0.le _))) hL0
      _ = (L * max C 0 * t ^ (D + 1 - E - k₀.val)) * t ^ k₀.val := by rw [hpow_mul]; ring
      _ < (a0 / 2) * t ^ k₀.val := mul_lt_mul_of_pos_right hpt (pow_pos ht0 k₀.val)
  linarith [(abs_lt.mp hdiff_lt).1]

/-- Residual bound along a Newton-lifted curve: if all order-`≤ D` jet coefficients of `P` vanish
at `w` and `‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E)`, then
`|P(x, s₀ + σ t^N, yStar t)| ≤ C' * t ^ (D + 1 - E)` for all sufficiently small `t > 0`. -/
theorem eventually_abs_le_of_lift_jetCoeffPoly_zero {n m N D E : ℕ} (hN : 1 ≤ N) (hD : E ≤ D)
    (σ : ℝ) (P : MvPolynomial (Fin ((n + 1) + m) ⊕ Fin ((n + 1) + m)) ℝ)
    (w : Fin (((n + 1) + m) + m * D) → ℝ) {yStar : ℝ → Fin m → ℝ} {C : ℝ}
    (hlift : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖yStar t - jetCurve w t‖ ≤ C * t ^ (D + 1 - E))
    (hzero : ∀ k : Fin (D + 1),
      evalExpPoly (Nat.le_add_right _ _) (jetCoeffPoly n m N D σ P k) w = 0) :
    ∃ C' : ℝ, ∀ᶠ t in 𝓝[>] (0 : ℝ),
      |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t))| ≤
        C' * t ^ (D + 1 - E) := by
  have hγ_self : ∀ j : Fin m, AgreesToOrder D (fun t ↦ jetCurve w t j) (jetCurvePoly w j) :=
    fun j ↦ by
      rw [AgreesToOrder]
      have h0 : (fun t : ℝ ↦ jetCurve w t j - (jetCurvePoly w j).eval t) = 0 := by ext t; simp
      rw [h0]; exact Asymptotics.isBigO_zero _ _
  have hag := isBigO_sub_trunc_of_agreesToOrder
    (agreesToOrder_evalExpPoly_evalJetPoly hN σ P w hγ_self)
  obtain ⟨CP, hCP⟩ := Asymptotics.isBigO_iff.mp hag
  obtain ⟨L, hL0, hL⟩ := exists_lipschitz_evalExpPoly_fiber P (jetX w) (jetS0 w) (jetC0 w)
  have hbox := eventually_curve_in_compact_box hN (by omega : 1 ≤ D + 1 - E) σ w C
  refine ⟨max CP 0 + L * max C 0, ?_⟩
  filter_upwards [nhdsWithin_le_nhds hCP, hlift, hbox, self_mem_nhdsWithin,
    nhdsWithin_le_nhds (Iio_mem_nhds zero_lt_one)] with t hCPt hl ⟨hst, hyt, hr1⟩ htpos ht1
  have ht0 : (0 : ℝ) < t := htpos
  have hsum0 : ∑ k : Fin (D + 1), (evalJetPoly N σ P w).coeff k.val * t ^ k.val = 0 := by
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [evalJetPoly_coeff, hzero k, zero_mul]
  rw [hsum0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_pos ht0, abs_of_pos (pow_pos ht0 _)] at hCPt
  have hyt2 : jetCurve w t ∈ Metric.closedBall (jetC0 w) 2 :=
    Metric.closedBall_subset_closedBall (by norm_num) hyt
  have hys2 : yStar t ∈ Metric.closedBall (jetC0 w) 2 := by
    rw [Metric.mem_closedBall, dist_eq_norm] at hyt ⊢
    have htri := dist_triangle (yStar t) (jetCurve w t) (jetC0 w)
    simp only [dist_eq_norm] at htri; linarith
  have hlip := hL (jetS0 w + σ * t ^ N) hst (yStar t) hys2 (jetCurve w t) hyt2
  have htri :
      |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t))| ≤
      |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
        evalExpPoly le_rfl P
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))| +
      |evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))| := by
    simpa only [sub_add_cancel] using abs_add_le
      (evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
        evalExpPoly le_rfl P
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t)))
      (evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t)))
  have h1 :
      |evalExpPoly le_rfl P
        (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))| ≤
      max CP 0 * t ^ (D + 1 - E) := by
    calc |evalExpPoly le_rfl P
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))|
        ≤ max CP 0 * t ^ (D + 1) :=
          le_trans hCPt (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg ht0.le _))
      _ ≤ max CP 0 * t ^ (D + 1 - E) :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one ht0.le ht1.le (by omega)) (le_max_right _ _)
  have h2 :
      |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
        evalExpPoly le_rfl P
          (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))| ≤
      (L * max C 0) * t ^ (D + 1 - E) := by
    calc |evalExpPoly le_rfl P (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (yStar t)) -
          evalExpPoly le_rfl P
            (Fin.append (Fin.snoc (jetX w) (jetS0 w + σ * t ^ N)) (jetCurve w t))|
        ≤ L * ‖yStar t - jetCurve w t‖ := hlip
      _ ≤ L * (max C 0 * t ^ (D + 1 - E)) :=
          mul_le_mul_of_nonneg_left (le_trans hl (mul_le_mul_of_nonneg_right (le_max_left _ _)
            (pow_nonneg ht0.le _))) hL0
      _ = (L * max C 0) * t ^ (D + 1 - E) := by ring
  linarith

end Real
