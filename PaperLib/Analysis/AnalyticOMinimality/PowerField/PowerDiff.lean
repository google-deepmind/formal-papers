module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Analysis.Analytic.Inverse
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.AnalyticTame
public import PaperLib.Analysis.AnalyticOMinimality.PowerField.ExistentialDim

/-!
# Differential Algebra, Real-Analytic IFT Charts, and Tangent Derivations

This module develops the real-analytic differential algebra on `MvPolynomial (PowerVar n m s) ℝ`:

1. **Formal partial derivatives** `pderivX`, `pderivY`, `pderivPower` preserving the polynomial
   ring `MvPolynomial (PowerVar n m s) ℝ` with exact `HasFDerivAt` and `AnalyticAt` witnesses on
   `posYDomain n m`, plus `ℝ_an`-definability on `closedPowerBox n m`.
2. **Boundary face restrictions** (`FaceSpec m`, `restrictPolyToFace`) decomposing
   `(-1, 1)^n × [1/2, 2]^m` into `3^m` open `PowerVar`-faces.
3. **Real-analytic IFT local graph charts** (`exists_analytic_chart_of_jacDet_ne_zero`),
   tangent derivations `tangentDerivPoly`, derivation laws, and the sign-free `M * U`
   determinant chain rule.
-/

@[expose] public section

open Filter Topology

namespace Real

/-! ### 1. Vector Evaluation, Boxes, and Formal Partial Derivatives -/

/-- Evaluation of a `PowerVar` polynomial at a concatenated vector `z : Fin (n + m) → ℝ`. -/
noncomputable def evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) : ℝ :=
  evalPowerPoly exps P (fun i ↦ z (Fin.castAdd m i)) (fun j ↦ z (Fin.natAdd n j))

lemma evalPowerPolyVec_def {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps P z =
      evalPowerPoly exps P (fun i ↦ z (Fin.castAdd m i)) (fun j ↦ z (Fin.natAdd n j)) := rfl

@[simp] lemma evalPowerPolyVec_append {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (x : Fin n → ℝ) (y : Fin m → ℝ) :
    evalPowerPolyVec exps P (Fin.append x y) = evalPowerPoly exps P x y := by
  simp only [evalPowerPolyVec_def, Fin.append_left, Fin.append_right]

@[simp] lemma evalPowerPolyVec_C {n m s : ℕ} (exps : Fin s → ℝ) (c : ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (MvPolynomial.C c) z = c := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_zero {n m s : ℕ} (exps : Fin s → ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps 0 z = 0 := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_one {n m s : ℕ} (exps : Fin s → ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps 1 z = 1 := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_add {n m s : ℕ} (exps : Fin s → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (P + Q) z = evalPowerPolyVec exps P z + evalPowerPolyVec exps Q z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_sub {n m s : ℕ} (exps : Fin s → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (P - Q) z = evalPowerPolyVec exps P z - evalPowerPolyVec exps Q z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_neg {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (-P) z = -evalPowerPolyVec exps P z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_mul {n m s : ℕ} (exps : Fin s → ℝ)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (P * Q) z = evalPowerPolyVec exps P z * evalPowerPolyVec exps Q z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

@[simp] lemma evalPowerPolyVec_pow {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) (k : ℕ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (P ^ k) z = (evalPowerPolyVec exps P z) ^ k := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

lemma evalPowerPolyVec_sum {n m s : ℕ} {ι : Type*} (exps : Fin s → ℝ)
    (t : Finset ι) (f : ι → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (∑ a ∈ t, f a) z = ∑ a ∈ t, evalPowerPolyVec exps (f a) z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

lemma evalPowerPolyVec_prod {n m s : ℕ} {ι : Type*} (exps : Fin s → ℝ)
    (t : Finset ι) (f : ι → MvPolynomial (PowerVar n m s) ℝ) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps (∏ a ∈ t, f a) z = ∏ a ∈ t, evalPowerPolyVec exps (f a) z := by
  simp [evalPowerPolyVec_def, evalPowerPoly_def]

/-- Positive-`y` domain `ℝ^n × (0, ∞)^m` in `Fin (n + m) → ℝ`. -/
def posYDomain (n m : ℕ) : Set (Fin (n + m) → ℝ) :=
  {z | ∀ j : Fin m, (0 : ℝ) < z (Fin.natAdd n j)}

lemma posYDomain_def (n m : ℕ) :
    posYDomain n m = {z | ∀ j : Fin m, (0 : ℝ) < z (Fin.natAdd n j)} := rfl

lemma isOpen_posYDomain (n m : ℕ) : IsOpen (posYDomain n m) := by
  have hEq : posYDomain n m = ⋂ j : Fin m, {z : Fin (n + m) → ℝ | (0 : ℝ) < z (Fin.natAdd n j)} :=
    by ext z; simp [posYDomain_def]
  rw [hEq]
  exact isOpen_iInter_of_finite fun j ↦ isOpen_lt continuous_const (continuous_apply _)

/-- Open power box `(-1, 1)^n × (1/2, 2)^m` in `Fin (n + m) → ℝ`. -/
def powerBox (n m : ℕ) : Set (Fin (n + m) → ℝ) :=
  {z | (∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1) ∧
    (∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2)}

lemma powerBox_def (n m : ℕ) :
    powerBox n m =
      {z | (∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1) ∧
        (∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2)} := rfl

/-- Closed power box `[-1, 1]^n × [1/2, 2]^m` in `Fin (n + m) → ℝ`. -/
def closedPowerBox (n m : ℕ) : Set (Fin (n + m) → ℝ) :=
  {z | (∀ i : Fin n, -1 ≤ z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) ≤ 1) ∧
    (∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2)}

lemma closedPowerBox_def (n m : ℕ) :
    closedPowerBox n m =
      {z | (∀ i : Fin n, -1 ≤ z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) ≤ 1) ∧
        (∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2)} := rfl

lemma powerBox_subset_closedPowerBox (n m : ℕ) : powerBox n m ⊆ closedPowerBox n m :=
  fun _ hz ↦ ⟨fun i ↦ ⟨(hz.1 i).1.le, (hz.1 i).2.le⟩, fun j ↦ ⟨(hz.2 j).1.le, (hz.2 j).2.le⟩⟩

lemma closedPowerBox_subset_posYDomain (n m : ℕ) : closedPowerBox n m ⊆ posYDomain n m :=
  fun _ hz j ↦ lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) (hz.2 j).1

lemma powerBox_subset_posYDomain (n m : ℕ) : powerBox n m ⊆ posYDomain n m :=
  (powerBox_subset_closedPowerBox n m).trans (closedPowerBox_subset_posYDomain n m)

lemma isOpen_powerBox (n m : ℕ) : IsOpen (powerBox n m) := by
  have h1 : IsOpen {z : Fin (n + m) → ℝ |
      ∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1} =
        ⋂ i : Fin n, {z | -1 < z (Fin.castAdd m i)} ∩ {z | z (Fin.castAdd m i) < 1} := by
      ext z; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun i ↦
      (isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
  have h2 : IsOpen {z : Fin (n + m) → ℝ |
      ∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2} =
        ⋂ j : Fin m, {z | (1 / 2 : ℝ) < z (Fin.natAdd n j)} ∩
          {z | z (Fin.natAdd n j) < 2} := by
      ext z; simp
    rw [hEq]
    exact isOpen_iInter_of_finite fun j ↦
      (isOpen_lt continuous_const (continuous_apply _)).inter
        (isOpen_lt (continuous_apply _) continuous_const)
  exact h1.inter h2

lemma isCompact_closedPowerBox (n m : ℕ) : IsCompact (closedPowerBox n m) := by
  let I : Fin (n + m) → Set ℝ :=
    Fin.addCases (fun _ ↦ Set.Icc (-1 : ℝ) 1) (fun _ ↦ Set.Icc (1 / 2 : ℝ) 2)
  have hEq : closedPowerBox n m = Set.pi Set.univ I := by
    ext z
    simp only [closedPowerBox_def, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const]
    constructor
    · intro hz r
      refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
      · simpa only [I, Fin.addCases_left, Set.mem_Icc] using hz.1 i
      · simpa only [I, Fin.addCases_right, Set.mem_Icc] using hz.2 j
    · intro hz
      exact ⟨fun i ↦ by simpa only [I, Fin.addCases_left, Set.mem_Icc] using hz (Fin.castAdd m i),
        fun j ↦ by simpa only [I, Fin.addCases_right, Set.mem_Icc] using hz (Fin.natAdd n j)⟩
  rw [hEq]
  refine isCompact_univ_pi fun r ↦ ?_
  refine Fin.addCases (fun _ ↦ ?_) (fun _ ↦ ?_) r
  · simpa only [I, Fin.addCases_left] using isCompact_Icc
  · simpa only [I, Fin.addCases_right] using isCompact_Icc

/-- Formal partial derivative in the `i`-th `x`-coordinate on `MvPolynomial (PowerVar n m s) ℝ`. -/
noncomputable def pderivX {n m s : ℕ} (i : Fin n)
    (P : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  MvPolynomial.pderiv (Sum.inl i) P

lemma pderivX_def {n m s : ℕ} (i : Fin n) (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivX i P = MvPolynomial.pderiv (Sum.inl i) P := rfl

/-- Formal partial derivative in the `j`-th `y`-coordinate on `MvPolynomial (PowerVar n m s) ℝ`,
using `d(y_j⁻¹)/dy_j = -(y_j⁻¹)²` and `d(y_j^{r_l})/dy_j = r_l · y_j^{r_l} · y_j⁻¹`. -/
noncomputable def pderivY {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  MvPolynomial.pderiv (Sum.inr (Sum.inl j)) P -
    (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2 *
      MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inl j))) P +
    ∑ l : Fin s,
      MvPolynomial.C (exps l) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
        MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
        MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) P

lemma pderivY_def {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivY exps j P =
      MvPolynomial.pderiv (Sum.inr (Sum.inl j)) P -
        (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) ^ 2 *
          MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inl j))) P +
        ∑ l : Fin s,
          MvPolynomial.C (exps l) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
            MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) P := rfl

/-- Formal partial derivative along coordinate `k : Fin (n + m)`. -/
noncomputable def pderivPower {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m))
    (P : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  Fin.addCases (fun i ↦ pderivX i P) (fun j ↦ pderivY exps j P) k

lemma pderivPower_def {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m))
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps k P =
      Fin.addCases (fun i ↦ pderivX i P) (fun j ↦ pderivY exps j P) k := rfl

@[simp] lemma pderivPower_castAdd {n m s : ℕ} (exps : Fin s → ℝ) (i : Fin n)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps (Fin.castAdd m i) P = pderivX i P := by
  simp [pderivPower_def]

@[simp] lemma pderivPower_natAdd {n m s : ℕ} (exps : Fin s → ℝ) (j : Fin m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps (Fin.natAdd n j) P = pderivY exps j P := by
  simp [pderivPower_def]

lemma pderivPower_C {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m)) (c : ℝ) :
    pderivPower exps k (MvPolynomial.C c) = 0 := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pderivX_def]
  · simp [pderivY_def]

lemma pderivPower_add {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m))
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps k (P + Q) = pderivPower exps k P + pderivPower exps k Q := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pderivX_def]
  · simp only [pderivPower_natAdd, pderivY_def, map_add, mul_add, Finset.sum_add_distrib]
    ring

lemma pderivPower_mul {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m))
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps k (P * Q) =
      pderivPower exps k P * Q + P * pderivPower exps k Q := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp only [pderivPower_castAdd, pderivX_def, Derivation.leibniz, smul_eq_mul]; ring
  · simp only [pderivPower_natAdd, pderivY_def, Derivation.leibniz, smul_eq_mul, mul_add,
      add_mul, Finset.sum_mul, Finset.mul_sum]
    have hsum :
        (∑ l : Fin s,
          (MvPolynomial.C (exps l) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
              (P * MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) Q) +
            MvPolynomial.C (exps l) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
              MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
              (Q * MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) P))) =
        (∑ l : Fin s,
          MvPolynomial.C (exps l) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
            MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) P * Q) +
        (∑ l : Fin s,
          P * (MvPolynomial.C (exps l) * MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
            MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l)))) Q)) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ by ring
    rw [hsum]
    ring

lemma analyticAt_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) {z₀ : Fin (n + m) → ℝ}
    (hz₀ : z₀ ∈ posYDomain n m) :
    AnalyticAt ℝ (evalPowerPolyVec exps P) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hEq : evalPowerPolyVec (n := n) (m := m) exps (MvPolynomial.C c) = fun _ ↦ c :=
      funext fun z ↦ evalPowerPolyVec_C exps c z
    rw [hEq]
    exact analyticAt_const
  | add p q ihp ihq =>
    have hEq : evalPowerPolyVec (n := n) (m := m) exps (p + q) =
        fun z ↦ evalPowerPolyVec exps p z + evalPowerPolyVec exps q z :=
      funext fun z ↦ evalPowerPolyVec_add exps p q z
    rw [hEq]; exact ihp.add ihq
  | mul_X p v ihp =>
    have hEq : evalPowerPolyVec (n := n) (m := m) exps (p * MvPolynomial.X v) =
        fun z ↦ evalPowerPolyVec exps p z * evalPowerPolyVec exps (MvPolynomial.X v) z :=
      funext fun z ↦ evalPowerPolyVec_mul exps p (MvPolynomial.X v) z
    rw [hEq]
    refine ihp.mul ?_
    rcases v with i | j | j | ⟨j, l⟩
    · have hX : evalPowerPolyVec exps (MvPolynomial.X (Sum.inl i)) =
          fun z : Fin (n + m) → ℝ ↦ z (Fin.castAdd m i) := by
        ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
      rw [hX]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
        (Fin.castAdd m i)).analyticAt z₀
    · have hX : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inl j))) =
          fun z : Fin (n + m) → ℝ ↦ z (Fin.natAdd n j) := by
        ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
      rw [hX]
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
        (Fin.natAdd n j)).analyticAt z₀
    · have hX : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) =
          fun z : Fin (n + m) → ℝ ↦ (z (Fin.natAdd n j))⁻¹ := by
        ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
      rw [hX]
      exact ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
        (Fin.natAdd n j)).analyticAt z₀).inv (hz₀ j).ne'
    · have hX : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l))))) =
          fun z : Fin (n + m) → ℝ ↦ (z (Fin.natAdd n j)) ^ (exps l) := by
        ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
      rw [hX]
      have hproj : AnalyticAt ℝ (fun z : Fin (n + m) → ℝ ↦ z (Fin.natAdd n j)) z₀ :=
        (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
          (Fin.natAdd n j)).analyticAt z₀
      have hlog : AnalyticAt ℝ (fun z : Fin (n + m) → ℝ ↦ Real.log (z (Fin.natAdd n j))) z₀ :=
        (_root_.analyticAt_log (hz₀ j)).comp_of_eq hproj rfl
      have hexp : AnalyticAt ℝ
          (fun z : Fin (n + m) → ℝ ↦ Real.exp (Real.log (z (Fin.natAdd n j)) * exps l)) z₀ :=
        _root_.analyticAt_rexp.comp (hlog.mul analyticAt_const)
      refine hexp.congr ?_
      have hpos : ∀ᶠ z : Fin (n + m) → ℝ in 𝓝 z₀, (0 : ℝ) < z (Fin.natAdd n j) :=
        (continuous_apply (Fin.natAdd n j)).continuousAt.eventually (Ioi_mem_nhds (hz₀ j))
      exact hpos.mono fun z hz ↦ (Real.rpow_def_of_pos hz (exps l)).symm

lemma analyticOnNhd_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    AnalyticOnNhd ℝ (evalPowerPolyVec exps P) (posYDomain n m) :=
  fun _ hz ↦ analyticAt_evalPowerPolyVec exps P hz

/-- Exact Fréchet derivative of `evalPowerPolyVec exps P` at any `z₀ ∈ posYDomain n m`. -/
theorem hasFDerivAt_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) {z₀ : Fin (n + m) → ℝ}
    (hz₀ : z₀ ∈ posYDomain n m) :
    HasFDerivAt (evalPowerPolyVec exps P)
      (∑ k : Fin (n + m),
        evalPowerPolyVec exps (pderivPower exps k P) z₀ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) z₀ := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hfn : evalPowerPolyVec (n := n) (m := m) exps (MvPolynomial.C c) = fun _ ↦ c :=
      funext fun z ↦ evalPowerPolyVec_C exps c z
    have hL : (∑ k : Fin (n + m),
        evalPowerPolyVec exps (pderivPower exps k (MvPolynomial.C c)) z₀ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) = 0 := by
      simp [pderivPower_C]
    rw [hfn, hL]
    exact hasFDerivAt_const c z₀
  | add p q ihp ihq =>
    have hfn : evalPowerPolyVec (n := n) (m := m) exps (p + q) =
        fun z ↦ evalPowerPolyVec exps p z + evalPowerPolyVec exps q z :=
      funext fun z ↦ evalPowerPolyVec_add exps p q z
    have hL : (∑ k : Fin (n + m),
        evalPowerPolyVec exps (pderivPower exps k (p + q)) z₀ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
        (∑ k : Fin (n + m),
          evalPowerPolyVec exps (pderivPower exps k p) z₀ •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) +
        (∑ k : Fin (n + m),
          evalPowerPolyVec exps (pderivPower exps k q) z₀ •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderivPower_add, evalPowerPolyVec_add, add_smul]
    rw [hfn, hL]
    exact ihp.add ihq
  | mul_X p v ihp =>
    have hX : HasFDerivAt (evalPowerPolyVec exps (MvPolynomial.X v))
        (∑ k : Fin (n + m),
          evalPowerPolyVec exps (pderivPower exps k (MvPolynomial.X v)) z₀ •
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) z₀ := by
      rcases v with i | j | j | ⟨j, l⟩
      · have hfn : evalPowerPolyVec exps (MvPolynomial.X (Sum.inl i)) =
            fun z : Fin (n + m) → ℝ ↦ z (Fin.castAdd m i) := by
          ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
        have hL : (∑ k : Fin (n + m),
            evalPowerPolyVec exps (pderivPower exps k (MvPolynomial.X (Sum.inl i))) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) (Fin.castAdd m i) := by
          rw [Finset.sum_eq_single (Fin.castAdd m i)]
          · simp [pderivX_def]
          · intro k _ hne
            revert hne
            refine Fin.addCases (fun i' hne ↦ ?_) (fun j' _ ↦ ?_) k
            · have hi' : i' ≠ i := fun h ↦ hne (by subst h; rfl)
              simp [pderivX_def, hi']
            · simp [pderivY_def]
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hfn, hL]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
          (Fin.castAdd m i)).hasFDerivAt
      · have hfn : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inl j))) =
            fun z : Fin (n + m) → ℝ ↦ z (Fin.natAdd n j) := by
          ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
        have hL : (∑ k : Fin (n + m),
            evalPowerPolyVec exps (pderivPower exps k (MvPolynomial.X (Sum.inr (Sum.inl j)))) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
            ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) (Fin.natAdd n j) := by
          rw [Finset.sum_eq_single (Fin.natAdd n j)]
          · simp [pderivY_def]
          · intro k _ hne
            revert hne
            refine Fin.addCases (fun i' _ ↦ ?_) (fun j' hne ↦ ?_) k
            · simp [pderivX_def]
            · have hj' : j' ≠ j := fun h ↦ hne (by subst h; rfl)
              simp [pderivY_def, hj']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hfn, hL]
        exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
          (Fin.natAdd n j)).hasFDerivAt
      · have hfn : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j)))) =
            fun z : Fin (n + m) → ℝ ↦ (z (Fin.natAdd n j))⁻¹ := by
          ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
        have hL : (∑ k : Fin (n + m),
            evalPowerPolyVec exps
              (pderivPower exps k (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))))) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
            (-((z₀ (Fin.natAdd n j)) ^ 2)⁻¹) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
                (Fin.natAdd n j) := by
          rw [Finset.sum_eq_single (Fin.natAdd n j)]
          · simp [pderivY_def, evalPowerPolyVec_def, evalPowerPoly_def, inv_pow]
          · intro k _ hne
            revert hne
            refine Fin.addCases (fun i' _ ↦ ?_) (fun j' hne ↦ ?_) k
            · simp [pderivX_def]
            · have hj' : j' ≠ j := fun h ↦ hne (by subst h; rfl)
              simp [pderivY_def, hj']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hfn, hL]
        have hcomp := (hasDerivAt_inv (hz₀ j).ne').comp_hasFDerivAt z₀
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
            (Fin.natAdd n j)).hasFDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hcomp
      · have hfn : evalPowerPolyVec exps (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l))))) =
            fun z : Fin (n + m) → ℝ ↦ (z (Fin.natAdd n j)) ^ (exps l) := by
          ext z; simp [evalPowerPolyVec_def, evalPowerPoly_def]
        have hpow_eq : exps l * (z₀ (Fin.natAdd n j)) ^ (exps l - 1) =
            exps l * (z₀ (Fin.natAdd n j)) ^ (exps l) * (z₀ (Fin.natAdd n j))⁻¹ := by
          rw [Real.rpow_sub (hz₀ j), Real.rpow_one, div_eq_mul_inv]; ring
        have hL : (∑ k : Fin (n + m),
            evalPowerPolyVec exps
              (pderivPower exps k (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))))) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
            (exps l * (z₀ (Fin.natAdd n j)) ^ (exps l - 1)) •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
                (Fin.natAdd n j) := by
          rw [Finset.sum_eq_single (Fin.natAdd n j)]
          · have hsum : (∑ l' : Fin s,
                (MvPolynomial.C (exps l') *
                  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l')))) *
                  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) *
                  MvPolynomial.pderiv (Sum.inr (Sum.inr (Sum.inr (j, l'))))
                    (MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l))))) :
                  MvPolynomial (PowerVar n m s) ℝ)) =
                MvPolynomial.C (exps l) *
                  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (j, l)))) *
                  MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl j))) := by
              rw [Finset.sum_eq_single l]
              · simp
              · intro l' _ hl'
                simp [hl']
              · intro h; exact False.elim (h (Finset.mem_univ _))
            rw [pderivPower_natAdd, pderivY_def, hsum, hpow_eq]
            simp [evalPowerPolyVec_def, evalPowerPoly_def]
          · intro k _ hne
            revert hne
            refine Fin.addCases (fun i' _ ↦ ?_) (fun j' hne ↦ ?_) k
            · simp [pderivX_def]
            · have hj' : j' ≠ j := fun h ↦ hne (by subst h; rfl)
              simp [pderivY_def, hj']
          · intro h; exact False.elim (h (Finset.mem_univ _))
        rw [hfn, hL]
        have hcomp := (Real.hasDerivAt_rpow_const (p := exps l)
          (Or.inl (hz₀ j).ne')).comp_hasFDerivAt z₀
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ)
            (Fin.natAdd n j)).hasFDerivAt
        simpa only [Function.comp_def, ContinuousLinearMap.proj_apply] using hcomp
    have hfn : evalPowerPolyVec (n := n) (m := m) exps (p * MvPolynomial.X v) =
        fun z ↦ evalPowerPolyVec exps p z * evalPowerPolyVec exps (MvPolynomial.X v) z :=
      funext fun z ↦ evalPowerPolyVec_mul exps p (MvPolynomial.X v) z
    have hL : (∑ k : Fin (n + m),
        evalPowerPolyVec exps (pderivPower exps k (p * MvPolynomial.X v)) z₀ •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) =
        evalPowerPolyVec exps p z₀ •
          (∑ k : Fin (n + m),
            evalPowerPolyVec exps (pderivPower exps k (MvPolynomial.X v)) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) +
        evalPowerPolyVec exps (MvPolynomial.X v) z₀ •
          (∑ k : Fin (n + m),
            evalPowerPolyVec exps (pderivPower exps k p) z₀ •
              ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + m) ↦ ℝ) k) := by
      rw [Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [pderivPower_mul, evalPowerPolyVec_add, evalPowerPolyVec_mul, evalPowerPolyVec_mul,
        smul_smul, smul_smul, ← add_smul]
      congr 1; ring
    rw [hfn, hL]
    exact ihp.mul hX

lemma differentiableAt_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) {z₀ : Fin (n + m) → ℝ}
    (hz₀ : z₀ ∈ posYDomain n m) :
    DifferentiableAt ℝ (evalPowerPolyVec exps P) z₀ :=
  (hasFDerivAt_evalPowerPolyVec exps P hz₀).differentiableAt

lemma continuousOn_evalPowerPolyVec {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    ContinuousOn (evalPowerPolyVec exps P) (posYDomain n m) :=
  fun _ hz ↦ (differentiableAt_evalPowerPolyVec exps P hz).continuousAt.continuousWithinAt

lemma isDefinable_closedPowerBox_analytic (n m : ℕ) :
    analyticOMinimalStructure.IsDefinable (closedPowerBox n m) := by
  let D := analyticOMinimalStructure
  have h1 : D.IsDefinable {z : Fin (n + m) → ℝ |
      ∀ i : Fin n, -1 ≤ z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) ≤ 1} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ i : Fin n, -1 ≤ z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) ≤ 1} =
        ⋂ i : Fin n, {z : Fin (n + m) → ℝ |
          -1 ≤ z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) ≤ 1} := by
      ext z; simp
    rw [hEq]
    exact OMinimalStructure.isDef_iInter_fin fun i ↦
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_const D _ (-1))
          (OMinimalStructure.isDef_fun_proj D (Fin.castAdd m i)))
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_proj D (Fin.castAdd m i))
          (OMinimalStructure.isDef_fun_const D _ 1))
  have h2 : D.IsDefinable {z : Fin (n + m) → ℝ |
      ∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2} =
        ⋂ j : Fin m, {z : Fin (n + m) → ℝ |
          (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2} := by
      ext z; simp
    rw [hEq]
    exact OMinimalStructure.isDef_iInter_fin fun j ↦
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_const D _ (1 / 2 : ℝ))
          (OMinimalStructure.isDef_fun_proj D (Fin.natAdd n j)))
        (OMinimalStructure.isDef_fun_le (OMinimalStructure.isDef_fun_proj D (Fin.natAdd n j))
          (OMinimalStructure.isDef_fun_const D _ 2))
  exact h1.inter h2

lemma isDefinable_powerBox_analytic (n m : ℕ) :
    analyticOMinimalStructure.IsDefinable (powerBox n m) := by
  let D := analyticOMinimalStructure
  have h1 : D.IsDefinable {z : Fin (n + m) → ℝ |
      ∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1} =
        ⋂ i : Fin n, {z : Fin (n + m) → ℝ |
          -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1} := by
      ext z; simp
    rw [hEq]
    exact OMinimalStructure.isDef_iInter_fin fun i ↦
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ (-1))
          (OMinimalStructure.isDef_fun_proj D (Fin.castAdd m i)))
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_proj D (Fin.castAdd m i))
          (OMinimalStructure.isDef_fun_const D _ 1))
  have h2 : D.IsDefinable {z : Fin (n + m) → ℝ |
      ∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2} := by
    have hEq : {z : Fin (n + m) → ℝ |
        ∀ j : Fin m, (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2} =
        ⋂ j : Fin m, {z : Fin (n + m) → ℝ |
          (1 / 2 : ℝ) < z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) < 2} := by
      ext z; simp
    rw [hEq]
    exact OMinimalStructure.isDef_iInter_fin fun j ↦
      OMinimalStructure.isDef_and
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_const D _ (1 / 2 : ℝ))
          (OMinimalStructure.isDef_fun_proj D (Fin.natAdd n j)))
        (OMinimalStructure.isDef_fun_lt (OMinimalStructure.isDef_fun_proj D (Fin.natAdd n j))
          (OMinimalStructure.isDef_fun_const D _ 2))
  exact h1.inter h2

/-- Every `PowerVar` polynomial evaluates to an `ℝ_an`-definable function on
`closedPowerBox n m`. -/
theorem isDefinableFun_evalPowerPolyVec_analytic {n m s : ℕ} (exps : Fin s → ℝ)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    analyticOMinimalStructure.IsDefinableFun (closedPowerBox n m) (evalPowerPolyVec exps P) := by
  let D := analyticOMinimalStructure
  have hB : D.IsDefinable (closedPowerBox n m) := isDefinable_closedPowerBox_analytic n m
  induction P using MvPolynomial.induction_on with
  | C c =>
    exact (OMinimalStructure.IsDefinableFun.const hB c).congr fun z _ ↦
      (evalPowerPolyVec_C exps c z).symm
  | add p q ihp ihq =>
    exact (OMinimalStructure.IsDefinableFun.add ihp ihq).congr fun z _ ↦
      (evalPowerPolyVec_add exps p q z).symm
  | mul_X p v ihp =>
    refine (OMinimalStructure.IsDefinableFun.mul ihp ?_).congr fun z _ ↦
      (evalPowerPolyVec_mul exps p (MvPolynomial.X v) z).symm
    rcases v with i | j | j | ⟨j, l⟩
    · exact (OMinimalStructure.IsDefinableFun.proj hB (Fin.castAdd m i)).congr fun z _ ↦ by
        simp [evalPowerPolyVec_def, evalPowerPoly_def]
    · exact (OMinimalStructure.IsDefinableFun.proj hB (Fin.natAdd n j)).congr fun z _ ↦ by
        simp [evalPowerPolyVec_def, evalPowerPoly_def]
    · exact (OMinimalStructure.IsDefinableFun.inv
        (OMinimalStructure.IsDefinableFun.proj hB (Fin.natAdd n j))
        fun z hz ↦ (closedPowerBox_subset_posYDomain n m hz j).ne').congr fun z _ ↦ by
        simp [evalPowerPolyVec_def, evalPowerPoly_def]
    · have hpow := isDefinableFun_restrictedPowerUnaryFun_analytic (exps l)
      have hmap : D.IsDefinableMap (closedPowerBox n m)
          (fun z : Fin (n + m) → ℝ ↦ ![z (Fin.natAdd n j)]) :=
        OMinimalStructure.isDefinableMap_iff.mpr ⟨hB, fun u ↦ by
          fin_cases u; exact OMinimalStructure.IsDefinableFun.proj hB (Fin.natAdd n j)⟩
      refine (OMinimalStructure.IsDefinableFun.comp_map hpow hmap fun _ _ ↦ Set.mem_univ _).congr
        fun z hz ↦ ?_
      have hy : (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2 := hz.2 j
      simp only [Function.comp_apply, restrictedPowerUnaryFun_apply, Matrix.cons_val_zero,
        hy.1, hy.2, and_self, ↓reduceIte, evalPowerPolyVec_def, evalPowerPoly_def,
        MvPolynomial.eval_X, Sum.elim_inr]

/-! ### 2. Boundary Face Restrictions of `(-1, 1)^n × [1/2, 2]^m` -/

/-- Specification of an open face of `[1/2, 2]^m`: `none` means free in `(1/2, 2)`,
`some false` fixes `y_j = 1/2`, and `some true` fixes `y_j = 2`. -/
abbrev FaceSpec (m : ℕ) : Type := Fin m → Option Bool

/-- Number of free `y`-coordinates on a face `F`. -/
noncomputable def faceDim {m : ℕ} (F : FaceSpec m) : ℕ :=
  Fintype.card {j : Fin m // F j = none}

lemma faceDim_def {m : ℕ} (F : FaceSpec m) :
    faceDim F = Fintype.card {j : Fin m // F j = none} := rfl

lemma faceDim_le {m : ℕ} (F : FaceSpec m) : faceDim F ≤ m := by
  simpa only [faceDim_def, Fintype.card_fin] using
    Fintype.card_subtype_le (fun j : Fin m ↦ F j = none)

/-- Equivalence indexing the free `y`-coordinates of face `F` by `Fin (faceDim F)`. -/
noncomputable def faceFreeEquiv {m : ℕ} (F : FaceSpec m) :
    Fin (faceDim F) ≃ {j : Fin m // F j = none} :=
  (Fintype.equivFin {j : Fin m // F j = none}).symm

lemma faceFreeEquiv_def {m : ℕ} (F : FaceSpec m) :
    faceFreeEquiv F = (Fintype.equivFin {j : Fin m // F j = none}).symm := rfl

/-- Embedding `(1/2, 2)^{faceDim F} → [1/2, 2]^m` for face `F`. -/
noncomputable def faceEmbedY {m : ℕ} (F : FaceSpec m) (y' : Fin (faceDim F) → ℝ) : Fin m → ℝ :=
  fun j ↦ match h : F j with
    | none => y' ((faceFreeEquiv F).symm ⟨j, h⟩)
    | some false => (1 / 2 : ℝ)
    | some true => (2 : ℝ)

lemma faceEmbedY_def {m : ℕ} (F : FaceSpec m) (y' : Fin (faceDim F) → ℝ) :
    faceEmbedY F y' = fun j ↦ match h : F j with
      | none => y' ((faceFreeEquiv F).symm ⟨j, h⟩)
      | some false => (1 / 2 : ℝ)
      | some true => (2 : ℝ) := rfl

/-- Embedding `Fin (n + faceDim F) → ℝ` into `Fin (n + m) → ℝ` preserving `x` coordinates. -/
noncomputable def faceEmbedVec {n m : ℕ} (F : FaceSpec m)
    (z' : Fin (n + faceDim F) → ℝ) : Fin (n + m) → ℝ :=
  Fin.append (fun i ↦ z' (Fin.castAdd (faceDim F) i))
    (faceEmbedY F (fun k ↦ z' (Fin.natAdd n k)))

lemma faceEmbedVec_def {n m : ℕ} (F : FaceSpec m) (z' : Fin (n + faceDim F) → ℝ) :
    faceEmbedVec F z' = Fin.append (fun i ↦ z' (Fin.castAdd (faceDim F) i))
      (faceEmbedY F (fun k ↦ z' (Fin.natAdd n k))) := rfl

lemma continuous_faceEmbedVec {n m : ℕ} (F : FaceSpec m) :
    Continuous (faceEmbedVec (n := n) F) := by
  refine continuous_pi fun r ↦ ?_
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
  · simpa only [faceEmbedVec_def, Fin.append_left] using
      continuous_apply (Fin.castAdd (faceDim F) i)
  · simp only [faceEmbedVec_def, Fin.append_right, faceEmbedY_def]
    split
    · exact continuous_apply _
    · exact continuous_const
    · exact continuous_const

lemma faceEmbedVec_mem_closedPowerBox {n m : ℕ} (F : FaceSpec m)
    {z' : Fin (n + faceDim F) → ℝ} (hz' : z' ∈ powerBox n (faceDim F)) :
    faceEmbedVec F z' ∈ closedPowerBox n m := by
  refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [faceEmbedVec_def, Fin.append_left]
    exact ⟨(hz'.1 i).1.le, (hz'.1 i).2.le⟩
  · simp only [faceEmbedVec_def, Fin.append_right, faceEmbedY_def]
    split
    · exact ⟨(hz'.2 _).1.le, (hz'.2 _).2.le⟩
    · norm_num
    · norm_num

/-- Ring homomorphism restricting a `PowerVar n m s` polynomial to face `F`. -/
noncomputable def restrictPolyToFace {n m s : ℕ} (exps : Fin s → ℝ) (F : FaceSpec m) :
    MvPolynomial (PowerVar n m s) ℝ →+* MvPolynomial (PowerVar n (faceDim F) s) ℝ :=
  MvPolynomial.eval₂Hom MvPolynomial.C fun v ↦ match v with
    | Sum.inl i => MvPolynomial.X (Sum.inl i)
    | Sum.inr (Sum.inl j) => match h : F j with
        | none => MvPolynomial.X (Sum.inr (Sum.inl ((faceFreeEquiv F).symm ⟨j, h⟩)))
        | some false => MvPolynomial.C (1 / 2 : ℝ)
        | some true => MvPolynomial.C (2 : ℝ)
    | Sum.inr (Sum.inr (Sum.inl j)) => match h : F j with
        | none => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ((faceFreeEquiv F).symm ⟨j, h⟩))))
        | some false => MvPolynomial.C ((1 / 2 : ℝ)⁻¹)
        | some true => MvPolynomial.C ((2 : ℝ)⁻¹)
    | Sum.inr (Sum.inr (Sum.inr (j, l))) => match h : F j with
        | none =>
            MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (((faceFreeEquiv F).symm ⟨j, h⟩), l))))
        | some false => MvPolynomial.C ((1 / 2 : ℝ) ^ (exps l))
        | some true => MvPolynomial.C ((2 : ℝ) ^ (exps l))

lemma restrictPolyToFace_def {n m s : ℕ} (exps : Fin s → ℝ) (F : FaceSpec m)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    restrictPolyToFace (n := n) exps F P =
      MvPolynomial.eval₂Hom MvPolynomial.C (fun v ↦ match v with
        | Sum.inl i => MvPolynomial.X (Sum.inl i)
        | Sum.inr (Sum.inl j) => match h : F j with
            | none => MvPolynomial.X (Sum.inr (Sum.inl ((faceFreeEquiv F).symm ⟨j, h⟩)))
            | some false => MvPolynomial.C (1 / 2 : ℝ)
            | some true => MvPolynomial.C (2 : ℝ)
        | Sum.inr (Sum.inr (Sum.inl j)) => match h : F j with
            | none => MvPolynomial.X (Sum.inr (Sum.inr (Sum.inl ((faceFreeEquiv F).symm ⟨j, h⟩))))
            | some false => MvPolynomial.C ((1 / 2 : ℝ)⁻¹)
            | some true => MvPolynomial.C ((2 : ℝ)⁻¹)
        | Sum.inr (Sum.inr (Sum.inr (j, l))) => match h : F j with
            | none =>
                MvPolynomial.X (Sum.inr (Sum.inr (Sum.inr (((faceFreeEquiv F).symm ⟨j, h⟩), l))))
            | some false => MvPolynomial.C ((1 / 2 : ℝ) ^ (exps l))
            | some true => MvPolynomial.C ((2 : ℝ) ^ (exps l))) P := rfl

@[simp] lemma evalPowerPolyVec_restrictPolyToFace {n m s : ℕ} (exps : Fin s → ℝ) (F : FaceSpec m)
    (P : MvPolynomial (PowerVar n m s) ℝ) (z' : Fin (n + faceDim F) → ℝ) :
    evalPowerPolyVec exps (restrictPolyToFace exps F P) z' =
      evalPowerPolyVec exps P (faceEmbedVec F z') := by
  induction P using MvPolynomial.induction_on with
  | C c => simp [restrictPolyToFace_def]
  | add p q ihp ihq => simp [map_add, ihp, ihq]
  | mul_X p v ihp =>
    rw [map_mul, evalPowerPolyVec_mul, evalPowerPolyVec_mul, ihp]
    congr 1
    rcases v with i | j | j | ⟨j, l⟩
    · simp [restrictPolyToFace_def, evalPowerPolyVec_def, evalPowerPoly_def, faceEmbedVec_def]
    · simp only [restrictPolyToFace_def, evalPowerPolyVec_def, evalPowerPoly_def,
        faceEmbedVec_def, faceEmbedY_def, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        Sum.elim_inr, Sum.elim_inl, Fin.append_right]
      split <;> simp
    · simp only [restrictPolyToFace_def, evalPowerPolyVec_def, evalPowerPoly_def,
        faceEmbedVec_def, faceEmbedY_def, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        Sum.elim_inr, Sum.elim_inl, Fin.append_right]
      split <;> simp
    · simp only [restrictPolyToFace_def, evalPowerPolyVec_def, evalPowerPoly_def,
        faceEmbedVec_def, faceEmbedY_def, MvPolynomial.eval₂Hom_X', MvPolynomial.eval_X,
        Sum.elim_inr, Fin.append_right]
      split <;> simp

lemma exists_face_of_mem_closedPowerBox {n m : ℕ} {z : Fin (n + m) → ℝ}
    (hx : ∀ i : Fin n, -1 < z (Fin.castAdd m i) ∧ z (Fin.castAdd m i) < 1)
    (hy : ∀ j : Fin m, (1 / 2 : ℝ) ≤ z (Fin.natAdd n j) ∧ z (Fin.natAdd n j) ≤ 2) :
    ∃ (F : FaceSpec m) (z' : Fin (n + faceDim F) → ℝ),
      z' ∈ powerBox n (faceDim F) ∧ faceEmbedVec F z' = z := by
  classical
  let F : FaceSpec m := fun j ↦
    if z (Fin.natAdd n j) = (1 / 2 : ℝ) then some false
    else if z (Fin.natAdd n j) = (2 : ℝ) then some true
    else none
  let z' : Fin (n + faceDim F) → ℝ :=
    Fin.append (fun i ↦ z (Fin.castAdd m i))
      (fun k ↦ z (Fin.natAdd n (faceFreeEquiv F k).val))
  refine ⟨F, z', ⟨fun i ↦ ?_, fun k ↦ ?_⟩, ?_⟩
  · simpa only [z', Fin.append_left] using hx i
  · simp only [z', Fin.append_right]
    have hnone : F (faceFreeEquiv F k).val = none := (faceFreeEquiv F k).property
    have hne1 : z (Fin.natAdd n (faceFreeEquiv F k).val) ≠ (1 / 2 : ℝ) := by
      intro hEq; simp [F, hEq] at hnone
    have hne2 : z (Fin.natAdd n (faceFreeEquiv F k).val) ≠ (2 : ℝ) := by
      intro hEq
      simp only [F, hEq] at hnone
      split_ifs at hnone
    exact ⟨lt_of_le_of_ne (hy _).1 hne1.symm, lt_of_le_of_ne (hy _).2 hne2⟩
  · ext r
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) r
    · simp [faceEmbedVec_def, z']
    · simp only [faceEmbedVec_def, Fin.append_right, faceEmbedY_def]
      split
      · rename_i hF
        simp [z']
      · rename_i hF
        dsimp only [F] at hF
        split_ifs at hF with h1 h2 <;> first | exact h1.symm | cases hF
      · rename_i hF
        dsimp only [F] at hF
        split_ifs at hF with h1 h2 <;> first | exact h2.symm | cases hF

/-! ### 3. Real-Analytic Local IFT Charts and Tangent Derivations -/

/-- The `c × c` Jacobian polynomial matrix of `H : Fin c → MvPolynomial (PowerVar n m s) ℝ` with
respect to the dependent coordinates `e (Sum.inl k)`. -/
noncomputable def jacMatrixPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) :
    Matrix (Fin c) (Fin c) (MvPolynomial (PowerVar n m s) ℝ) :=
  Matrix.of fun r k ↦ pderivPower exps (e (Sum.inl k)) (H r)

lemma jacMatrixPoly_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) :
    jacMatrixPoly exps e H = Matrix.of fun r k ↦ pderivPower exps (e (Sum.inl k)) (H r) := rfl

/-- The Jacobian determinant polynomial `Δ_I = det(∂_I H)`. -/
noncomputable def jacDetPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  (jacMatrixPoly exps e H).det

lemma jacDetPoly_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) :
    jacDetPoly exps e H = (jacMatrixPoly exps e H).det := rfl

/-- Tangent derivation `D_j(f)` as the `(c + 1) × (c + 1)` determinant
`det [∂_I H, ∂_{J_j} H; ∂_I f, ∂_{J_j} f]`, satisfying `D_j(f) = Δ_I · ∂_{u_j}(f ∘ Ψ)` with
zero sign bookkeeping. -/
noncomputable def tangentDerivPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (f : MvPolynomial (PowerVar n m s) ℝ) : MvPolynomial (PowerVar n m s) ℝ :=
  (Matrix.of fun (r k : Fin (c + 1)) ↦
    let fn := Fin.lastCases f H r
    let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
    pderivPower exps coord fn).det

lemma tangentDerivPoly_def {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j f =
      (Matrix.of fun (r k : Fin (c + 1)) ↦
        let fn := Fin.lastCases f H r
        let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
        pderivPower exps coord fn).det := rfl

/-- Iterated tangent derivation along a list of free coordinate indices. -/
noncomputable def iterTangentDerivPoly {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) :
    List (Fin d) → MvPolynomial (PowerVar n m s) ℝ → MvPolynomial (PowerVar n m s) ℝ
  | [], f => f
  | j :: α, f => tangentDerivPoly exps e H j (iterTangentDerivPoly exps e H α f)

lemma iterTangentDerivPoly_nil {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H [] f = f := rfl

lemma iterTangentDerivPoly_cons {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d) (α : List (Fin d))
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H (j :: α) f =
      tangentDerivPoly exps e H j (iterTangentDerivPoly exps e H α f) := rfl

lemma evalPowerPolyVec_det {n m s k : ℕ} (exps : Fin s → ℝ)
    (M : Matrix (Fin k) (Fin k) (MvPolynomial (PowerVar n m s) ℝ)) (z : Fin (n + m) → ℝ) :
    evalPowerPolyVec exps M.det z =
      (Matrix.of fun r j ↦ evalPowerPolyVec exps (M r j) z).det := by
  let φ : MvPolynomial (PowerVar n m s) ℝ →+* ℝ :=
    evalPowerPolyHom exps (fun i ↦ z (Fin.castAdd m i)) (fun j ↦ z (Fin.natAdd n j))
  have hmap := RingHom.map_det φ M
  rw [evalPowerPolyVec_def, ← evalPowerPolyHom_apply, hmap]
  rfl

/-- Continuous linear equivalence induced by a real matrix with nonzero determinant. -/
private noncomputable def matrixCLE {N : ℕ} (M : Matrix (Fin N) (Fin N) ℝ)
    (hdet : M.det ≠ 0) : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) :=
  let hu : IsUnit M.det := isUnit_iff_ne_zero.mpr hdet
  (LinearEquiv.ofLinearMap (Matrix.toLin' M) (Matrix.toLin' M⁻¹)
    (LinearMap.ext fun v ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv M hu])
    (LinearMap.ext fun v ↦ by
      simp [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul M hu])
  ).toContinuousLinearEquiv

/-- **Real-Analytic Local IFT Graph Chart**: near any point `z₀ ∈ posYDomain n m` where
`H r z₀ = 0` and `jacDetPoly exps e H z₀ ≠ 0`, the locus `{H = 0}` is locally the graph of a
real-analytic map `Ψ : U ⊆ ℝ^d → W ⊆ posYDomain n m` over the free coordinates `e (Sum.inr j)`. -/
theorem exists_analytic_chart_of_jacDet_ne_zero {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {z₀ : Fin (n + m) → ℝ} (hz₀ : z₀ ∈ posYDomain n m)
    (hH₀ : ∀ r : Fin c, evalPowerPolyVec exps (H r) z₀ = 0)
    (hdet₀ : evalPowerPolyVec exps (jacDetPoly exps e H) z₀ ≠ 0) :
    ∃ (Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ))
      (U : Set (Fin d → ℝ)) (W : Set (Fin (n + m) → ℝ)),
      IsOpen U ∧ IsOpen W ∧
      (fun j : Fin d ↦ z₀ (e (Sum.inr j))) ∈ U ∧
      z₀ ∈ W ∧ W ⊆ posYDomain n m ∧
      AnalyticOnNhd ℝ Ψ U ∧
      Ψ (fun j : Fin d ↦ z₀ (e (Sum.inr j))) = z₀ ∧
      (∀ u ∈ U, Ψ u ∈ W ∧
        (∀ j : Fin d, Ψ u (e (Sum.inr j)) = u j) ∧
        (∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u) = 0) ∧
        evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0) ∧
      (∀ z ∈ W, (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) →
        (fun j : Fin d ↦ z (e (Sum.inr j))) ∈ U ∧
        Ψ (fun j : Fin d ↦ z (e (Sum.inr j))) = z) := by
  let N := n + m
  let hcd : c + d = N := by
    have hcard := Fintype.card_congr e
    simpa only [Fintype.card_sum, Fintype.card_fin] using hcard
  let eqv : Fin (c + d) ≃ Fin N := finCongr hcd
  let σ : Fin c ⊕ Fin d ≃ Fin (c + d) := finSumFinEquiv
  let Φ : (Fin N → ℝ) → (Fin (c + d) → ℝ) := fun z t ↦
    match σ.symm t with
    | Sum.inl r => evalPowerPolyVec exps (H r) z
    | Sum.inr j => z (e (Sum.inr j))
  let Φ_N : (Fin N → ℝ) → (Fin N → ℝ) := fun z t ↦ Φ z (eqv.symm t)
  have hΦ_an : AnalyticAt ℝ Φ_N z₀ := by
    refine analyticAt_pi_iff.mpr fun t ↦ ?_
    simp only [Φ]
    cases h : σ.symm (eqv.symm t) with
    | inl r => exact analyticAt_evalPowerPolyVec exps (H r) hz₀
    | inr j =>
      exact (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
        (e (Sum.inr j))).analyticAt z₀
  let A : Matrix (Fin (c + d)) (Fin (c + d)) ℝ := Matrix.of fun row col ↦
    match σ.symm row, σ.symm col with
    | Sum.inl r, Sum.inl k => evalPowerPolyVec exps (pderivPower exps (e (Sum.inl k)) (H r)) z₀
    | Sum.inl r, Sum.inr j => evalPowerPolyVec exps (pderivPower exps (e (Sum.inr j)) (H r)) z₀
    | Sum.inr j₁, Sum.inl _ => 0
    | Sum.inr j₁, Sum.inr j₂ => if j₁ = j₂ then 1 else 0
  let M : Matrix (Fin N) (Fin N) ℝ := Matrix.of fun r k ↦
    A (eqv.symm r) (σ (e.symm k))
  have hM_fderiv : HasFDerivAt Φ_N
      (LinearMap.toContinuousLinearMap (Matrix.toLin' M)) z₀ := by
    refine hasFDerivAt_pi'' fun t ↦ ?_
    have hrow : ∀ v : Fin N → ℝ,
        LinearMap.toContinuousLinearMap (Matrix.toLin' M) v t =
          ∑ k : Fin N, M t k * v k := fun v ↦ by
      simp [Matrix.mulVec, dotProduct]
    simp only [Φ_N, Φ]
    cases h : σ.symm (eqv.symm t) with
    | inl r =>
      have hfd := hasFDerivAt_evalPowerPolyVec exps (H r) hz₀
      refine hfd.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply,
        sum_apply, smul_apply, smul_eq_mul, hrow]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      have hMtk : M t k = evalPowerPolyVec exps (pderivPower exps k (H r)) z₀ := by
        simp only [M, Matrix.of_apply, A, Equiv.symm_apply_apply, h]
        cases hk : e.symm k with
        | inl a =>
          have : e (Sum.inl a) = k := by rw [← hk, Equiv.apply_symm_apply]
          simp [this]
        | inr j =>
          have : e (Sum.inr j) = k := by rw [← hk, Equiv.apply_symm_apply]
          simp [this]
      rw [hMtk]
    | inr j =>
      have hfd := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin N ↦ ℝ)
        (e (Sum.inr j))).hasFDerivAt (x := z₀)
      refine hfd.congr_fderiv ?_
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hrow]
      rw [Finset.sum_eq_single (e (Sum.inr j))]
      · simp [M, A, h]
      · intro k _ hne
        have hzero : M t k = 0 := by
          simp only [M, Matrix.of_apply, A, Equiv.symm_apply_apply, h]
          cases hk : e.symm k with
          | inl a => rfl
          | inr j' =>
            have hne' : j ≠ j' := fun hEq ↦ hne (by subst hEq; rw [← hk, Equiv.apply_symm_apply])
            simp [hne']
        rw [hzero, zero_mul]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hA_det : A.det = evalPowerPolyVec exps (jacDetPoly exps e H) z₀ := by
    let B : Matrix (Fin c ⊕ Fin d) (Fin c ⊕ Fin d) ℝ :=
      Matrix.fromBlocks
        (Matrix.of fun r k ↦ evalPowerPolyVec exps (pderivPower exps (e (Sum.inl k)) (H r)) z₀)
        (Matrix.of fun r j ↦ evalPowerPolyVec exps (pderivPower exps (e (Sum.inr j)) (H r)) z₀)
        0 1
    have hAB : A = B.reindex σ σ := by
      ext row col
      simp only [A, B, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.of_apply]
      cases h1 : σ.symm row <;> cases h2 : σ.symm col <;>
        simp [Matrix.fromBlocks, Matrix.one_apply]
    rw [hAB, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, mul_one,
      jacDetPoly_def, evalPowerPolyVec_det]
    rfl
  have hM_det : M.det ≠ 0 := by
    let P_col : Matrix (Fin N) (Fin N) ℝ :=
      Matrix.submatrix A eqv.symm (fun k ↦ σ (e.symm k))
    have hP_eq : P_col = (A.reindex eqv eqv).submatrix id (fun k ↦ eqv (σ (e.symm k))) := by
      ext r k; simp [P_col, Matrix.reindex_apply]
    let π_perm : Equiv.Perm (Fin N) := (e.symm.trans σ).trans eqv
    have hM_eq : M = (A.reindex eqv eqv).submatrix id π_perm := hP_eq
    rw [hM_eq, Matrix.det_permute', Matrix.det_reindex_self, hA_det]
    exact mul_ne_zero (Int.cast_ne_zero.mpr (Units.ne_zero _)) hdet₀
  let L_equiv : (Fin N → ℝ) ≃L[ℝ] (Fin N → ℝ) := matrixCLE M hM_det
  have hL_coe : (L_equiv : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) =
      LinearMap.toContinuousLinearMap (Matrix.toLin' M) := by
    ext v i; simp [L_equiv, matrixCLE]
  obtain ⟨p, hp⟩ := hΦ_an
  have hstrict_p := hp.hasStrictFDerivAt
  have hp1_fderiv : continuousMultilinearCurryFin1 ℝ (Fin N → ℝ) (Fin N → ℝ) (p 1) =
      (L_equiv : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) := by
    rw [hL_coe]
    exact hstrict_p.hasFDerivAt.unique hM_fderiv
  have hp1 : p 1 = (continuousMultilinearCurryFin1 ℝ (Fin N → ℝ) (Fin N → ℝ)).symm L_equiv :=
    (continuousMultilinearCurryFin1 ℝ (Fin N → ℝ) (Fin N → ℝ)).injective
      (by simpa only [LinearIsometryEquiv.apply_symm_apply] using hp1_fderiv)
  have hstrict : HasStrictFDerivAt Φ_N (L_equiv : (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) z₀ := by
    rwa [hp1_fderiv] at hstrict_p
  let φ_homeo := hstrict.toOpenPartialHomeomorph Φ_N
  have hz₀_src : z₀ ∈ φ_homeo.source := hstrict.mem_toOpenPartialHomeomorph_source
  have hinv_an : AnalyticAt ℝ φ_homeo.symm (Φ_N z₀) :=
    ⟨_, φ_homeo.hasFPowerSeriesAt_symm hz₀_src hp hp1⟩
  have hinv_nhd : ∀ᶠ w in 𝓝 (Φ_N z₀), AnalyticAt ℝ φ_homeo.symm w :=
    hinv_an.eventually_analyticAt
  obtain ⟨V₀, hV₀_sub, hV₀_open, hV₀_mem⟩ := eventually_nhds_iff.mp hinv_nhd
  let W : Set (Fin N → ℝ) :=
    φ_homeo.source ∩ posYDomain n m ∩
      {z | evalPowerPolyVec exps (jacDetPoly exps e H) z ≠ 0} ∩
      Φ_N ⁻¹' V₀
  have hW_open : IsOpen W := by
    rw [isOpen_iff_mem_nhds]
    intro z hz
    have hsrc : φ_homeo.source ∈ 𝓝 z := φ_homeo.open_source.mem_nhds hz.1.1.1
    have hpos : posYDomain n m ∈ 𝓝 z := (isOpen_posYDomain n m).mem_nhds hz.1.1.2
    have hdet : {w | evalPowerPolyVec exps (jacDetPoly exps e H) w ≠ 0} ∈ 𝓝 z :=
      (differentiableAt_evalPowerPolyVec exps _ hz.1.1.2).continuousAt.eventually_ne hz.1.2
    have hcontΦ : ContinuousAt Φ_N z :=
      φ_homeo.continuousOn.continuousAt hsrc
    have hpre : Φ_N ⁻¹' V₀ ∈ 𝓝 z := hcontΦ.preimage_mem_nhds (hV₀_open.mem_nhds hz.2)
    exact Filter.inter_mem (Filter.inter_mem (Filter.inter_mem hsrc hpos) hdet) hpre
  let V : Set (Fin N → ℝ) := φ_homeo.target ∩ φ_homeo.symm ⁻¹' W
  have hV_open : IsOpen V := by
    rw [isOpen_iff_mem_nhds]
    intro w hw
    have htgt : φ_homeo.target ∈ 𝓝 w := φ_homeo.open_target.mem_nhds hw.1
    have hcontS : ContinuousAt φ_homeo.symm w :=
      φ_homeo.continuousOn_symm.continuousAt htgt
    exact Filter.inter_mem htgt (hcontS.preimage_mem_nhds (hW_open.mem_nhds hw.2))
  let embedFreeLin : (Fin d → ℝ) →ₗ[ℝ] (Fin N → ℝ) :=
    { toFun := fun u t ↦ match σ.symm (eqv.symm t) with
        | Sum.inl _ => 0
        | Sum.inr j => u j
      map_add' := fun u₁ u₂ ↦ by
        ext t; simp only [Pi.add_apply]; cases σ.symm (eqv.symm t) <;> simp
      map_smul' := fun c u ↦ by
        ext t; simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
        cases σ.symm (eqv.symm t) <;> simp }
  let embedFreeCLM : (Fin d → ℝ) →L[ℝ] (Fin N → ℝ) :=
    LinearMap.toContinuousLinearMap embedFreeLin
  let U : Set (Fin d → ℝ) := embedFreeCLM ⁻¹' V
  let Ψ : (Fin d → ℝ) → (Fin N → ℝ) := fun u ↦ φ_homeo.symm (embedFreeCLM u)
  have hEmbed_eq : ∀ z : Fin N → ℝ, (∀ r : Fin c, evalPowerPolyVec exps (H r) z = 0) →
      embedFreeCLM (fun j : Fin d ↦ z (e (Sum.inr j))) = Φ_N z := by
    intro z hHz
    ext t
    change embedFreeLin (fun j : Fin d ↦ z (e (Sum.inr j))) t = Φ_N z t
    simp only [embedFreeLin, LinearMap.coe_mk, AddHom.coe_mk, Φ_N, Φ]
    cases h : σ.symm (eqv.symm t) with
    | inl r => exact (hHz r).symm
    | inr j => rfl
  have hz₀_W : z₀ ∈ W := ⟨⟨⟨hz₀_src, hz₀⟩, hdet₀⟩, hV₀_mem⟩
  have hu₀_U : (fun j : Fin d ↦ z₀ (e (Sum.inr j))) ∈ U := by
    change embedFreeCLM (fun j : Fin d ↦ z₀ (e (Sum.inr j))) ∈ V
    rw [hEmbed_eq z₀ hH₀]
    refine ⟨φ_homeo.mapsTo hz₀_src, ?_⟩
    change φ_homeo.symm (φ_homeo z₀) ∈ W
    rw [φ_homeo.left_inv hz₀_src]
    exact hz₀_W
  refine ⟨Ψ, U, W, hV_open.preimage embedFreeCLM.continuous, hW_open, hu₀_U, hz₀_W,
    fun _ hz ↦ hz.1.1.2, ?_, ?_, ?_, ?_⟩
  · intro u hu
    have hw_V : embedFreeCLM u ∈ V := hu
    have hw_W : φ_homeo.symm (embedFreeCLM u) ∈ W := hw_V.2
    have hw_V₀ : embedFreeCLM u ∈ V₀ := by
      have hΦ_mem : Φ_N (φ_homeo.symm (embedFreeCLM u)) ∈ V₀ := hw_W.2
      have hri : Φ_N (φ_homeo.symm (embedFreeCLM u)) = embedFreeCLM u :=
        φ_homeo.right_inv hw_V.1
      rwa [hri] at hΦ_mem
    exact (hV₀_sub _ hw_V₀).comp (embedFreeCLM.analyticAt u)
  · change φ_homeo.symm (embedFreeCLM (fun j : Fin d ↦ z₀ (e (Sum.inr j)))) = z₀
    rw [hEmbed_eq z₀ hH₀]
    exact φ_homeo.left_inv hz₀_src
  · intro u hu
    have hw_V : embedFreeCLM u ∈ V := hu
    have hΨW : Ψ u ∈ W := hw_V.2
    have hΦΨ : Φ_N (Ψ u) = embedFreeCLM u := φ_homeo.right_inv hw_V.1
    refine ⟨hΨW, fun j ↦ ?_, fun r ↦ ?_, hΨW.1.2⟩
    · have ht := congrFun hΦΨ (eqv (σ (Sum.inr j)))
      simpa only [Φ_N, Φ, Equiv.symm_apply_apply, embedFreeCLM,
        LinearMap.coe_toContinuousLinearMap', embedFreeLin, LinearMap.coe_mk,
        AddHom.coe_mk] using ht
    · have ht := congrFun hΦΨ (eqv (σ (Sum.inl r)))
      simpa only [Φ_N, Φ, Equiv.symm_apply_apply, embedFreeCLM,
        LinearMap.coe_toContinuousLinearMap', embedFreeLin, LinearMap.coe_mk,
        AddHom.coe_mk] using ht
  · intro z hz hHz
    have hEm := hEmbed_eq z hHz
    have hz_src : z ∈ φ_homeo.source := hz.1.1.1
    have hu_U : (fun j : Fin d ↦ z (e (Sum.inr j))) ∈ U := by
      change embedFreeCLM (fun j : Fin d ↦ z (e (Sum.inr j))) ∈ V
      rw [hEm]
      refine ⟨φ_homeo.mapsTo hz_src, ?_⟩
      change φ_homeo.symm (φ_homeo z) ∈ W
      rw [φ_homeo.left_inv hz_src]
      exact hz
    refine ⟨hu_U, ?_⟩
    change φ_homeo.symm (embedFreeCLM (fun j : Fin d ↦ z (e (Sum.inr j)))) = z
    rw [hEm]
    exact φ_homeo.left_inv hz_src

/-! ### 4. Derivation Algebra for `tangentDerivPoly` and Chart Chain Rules -/

lemma pderivPower_sub {n m s : ℕ} (exps : Fin s → ℝ) (k : Fin (n + m))
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    pderivPower exps k (P - Q) = pderivPower exps k P - pderivPower exps k Q := by
  refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
  · simp [pderivX_def]
  · simp only [pderivPower_natAdd, pderivY_def, map_sub, mul_sub, Finset.sum_sub_distrib]
    ring

lemma tangentDerivPoly_C {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d) (a : ℝ) :
    tangentDerivPoly exps e H j (MvPolynomial.C a) = 0 := by
  rw [tangentDerivPoly_def]
  exact Matrix.det_eq_zero_of_row_eq_zero (Fin.last c) fun k ↦ by
    simp [pderivPower_C]

lemma tangentDerivPoly_add {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (P + Q) =
      tangentDerivPoly exps e H j P + tangentDerivPoly exps e H j Q := by
  let M : Matrix (Fin (c + 1)) (Fin (c + 1)) (MvPolynomial (PowerVar n m s) ℝ) :=
    Matrix.of fun r k ↦
      let fn := Fin.lastCases (0 : MvPolynomial (PowerVar n m s) ℝ) H r
      let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
      pderivPower exps coord fn
  let rowOf (f : MvPolynomial (PowerVar n m s) ℝ) :
      Fin (c + 1) → MvPolynomial (PowerVar n m s) ℝ := fun k ↦
    pderivPower exps (Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k) f
  have hmat : ∀ f, Matrix.of (fun r k ↦
      let fn := Fin.lastCases f H r
      let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
      pderivPower exps coord fn) = M.updateRow (Fin.last c) (rowOf f) := by
    intro f
    ext r k
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · simp [M, rowOf]
    · simp [M]
  have hrow : rowOf (P + Q) = rowOf P + rowOf Q := by
    ext k; simp [rowOf, pderivPower_add]
  rw [tangentDerivPoly_def, tangentDerivPoly_def, tangentDerivPoly_def,
    hmat (P + Q), hmat P, hmat Q, hrow, Matrix.det_updateRow_add]

lemma tangentDerivPoly_mul {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (P * Q) =
      tangentDerivPoly exps e H j P * Q + P * tangentDerivPoly exps e H j Q := by
  let M : Matrix (Fin (c + 1)) (Fin (c + 1)) (MvPolynomial (PowerVar n m s) ℝ) :=
    Matrix.of fun r k ↦
      let fn := Fin.lastCases (0 : MvPolynomial (PowerVar n m s) ℝ) H r
      let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
      pderivPower exps coord fn
  let rowOf (f : MvPolynomial (PowerVar n m s) ℝ) :
      Fin (c + 1) → MvPolynomial (PowerVar n m s) ℝ := fun k ↦
    pderivPower exps (Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k) f
  have hmat : ∀ f, Matrix.of (fun r k ↦
      let fn := Fin.lastCases f H r
      let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
      pderivPower exps coord fn) = M.updateRow (Fin.last c) (rowOf f) := by
    intro f
    ext r k
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · simp [M, rowOf]
    · simp [M]
  have hrow : rowOf (P * Q) = Q • rowOf P + P • rowOf Q := by
    funext k
    dsimp only [rowOf, Pi.add_apply, Pi.smul_apply]
    rw [smul_eq_mul, smul_eq_mul, pderivPower_mul, mul_comm Q]
  rw [tangentDerivPoly_def, tangentDerivPoly_def, tangentDerivPoly_def,
    hmat (P * Q), hmat P, hmat Q, hrow, Matrix.det_updateRow_add,
    Matrix.det_updateRow_smul, Matrix.det_updateRow_smul]
  ring

lemma tangentDerivPoly_neg {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (P : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (-P) = -tangentDerivPoly exps e H j P := by
  have h : -P = MvPolynomial.C (-1 : ℝ) * P := by rw [map_neg, map_one, neg_one_mul]
  rw [h, tangentDerivPoly_mul, tangentDerivPoly_C, zero_mul, zero_add, map_neg, map_one,
    neg_one_mul]

lemma tangentDerivPoly_sub {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (j : Fin d)
    (P Q : MvPolynomial (PowerVar n m s) ℝ) :
    tangentDerivPoly exps e H j (P - Q) =
      tangentDerivPoly exps e H j P - tangentDerivPoly exps e H j Q := by
  rw [sub_eq_add_neg, tangentDerivPoly_add, tangentDerivPoly_neg, ← sub_eq_add_neg]

lemma iterTangentDerivPoly_append {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ) (α β : List (Fin d))
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    iterTangentDerivPoly exps e H (α ++ β) f =
      iterTangentDerivPoly exps e H α (iterTangentDerivPoly exps e H β f) := by
  induction α with
  | nil => rfl
  | cons j α ih =>
    simp only [List.cons_append, iterTangentDerivPoly_cons, ih]

/-- **Sign-Free `M * U` Tangent Derivation Chain Rule**: along any differentiable local graph
chart `Ψ : U ⊆ ℝ^d → posYDomain n m` for `{H = 0}`, the `j`-th coordinate partial derivative of
`f ∘ Ψ` satisfies `Δ(Ψ u) · ∂_{u_j}(f ∘ Ψ)(u) = (tangentDerivPoly exps e H j f)(Ψ u)`. -/
theorem hasDerivAt_evalPowerPolyVec_comp_chart {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u : Fin d → ℝ} (hu : u ∈ U)
    (hΨ_diff : DifferentiableAt ℝ Ψ u)
    (hΨ_pos : Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u' ∈ U, ∀ j' : Fin d, Ψ u' (e (Sum.inr j')) = u' j')
    (hΨ_H : ∀ u' ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u') = 0)
    (j : Fin d) (f : MvPolynomial (PowerVar n m s) ℝ) :
    ∃ D : ℝ,
      HasDerivAt (fun t ↦ evalPowerPolyVec exps f (Ψ (Function.update u j t))) D (u j) ∧
      evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) * D =
        evalPowerPolyVec exps (tangentDerivPoly exps e H j f) (Ψ u) := by
  let γ : ℝ → (Fin d → ℝ) := fun t ↦ Function.update u j t
  have hγ_u : γ (u j) = u := by simp [γ]
  have hγ_deriv : HasDerivAt γ (Pi.single j (1 : ℝ)) (u j) := by
    rw [hasDerivAt_pi]
    intro j'
    by_cases hjj : j' = j
    · subst hjj
      simpa [γ, Pi.single_eq_same] using hasDerivAt_id' (u j')
    · simpa [γ, hjj, Pi.single_eq_of_ne] using hasDerivAt_const (u j) (u j')
  have hΨγ : HasDerivAt (fun t ↦ Ψ (γ t)) (fderiv ℝ Ψ u (Pi.single j 1)) (u j) := by
    have hfd : HasFDerivAt Ψ (fderiv ℝ Ψ u) (γ (u j)) := by
      rw [hγ_u]; exact hΨ_diff.hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt (u j) hγ_deriv
  let v : Fin (n + m) → ℝ := fderiv ℝ Ψ u (Pi.single j 1)
  have hγ_nhds : ∀ᶠ t in 𝓝 (u j), γ t ∈ U :=
    hγ_deriv.continuousAt.eventually (by rw [hγ_u]; exact hU.mem_nhds hu)
  have hv_free : ∀ j' : Fin d, v (e (Sum.inr j')) = if j' = j then 1 else 0 := by
    intro j'
    have hcoord : HasDerivAt (fun t ↦ Ψ (γ t) (e (Sum.inr j'))) (v (e (Sum.inr j'))) (u j) :=
      (hasDerivAt_pi.mp hΨγ) (e (Sum.inr j'))
    have hev : (fun t ↦ Ψ (γ t) (e (Sum.inr j'))) =ᶠ[𝓝 (u j)]
        (fun t ↦ if j' = j then t else u j') :=
      hγ_nhds.mono fun t ht ↦ by
        dsimp only
        rw [hΨ_free (γ t) ht j']
        by_cases hjj : j' = j
        · subst hjj; simp [γ]
        · simp [γ, hjj]
    have hcoord2 : HasDerivAt (fun t ↦ Ψ (γ t) (e (Sum.inr j')))
        (if j' = j then 1 else 0) (u j) := by
      refine HasDerivAt.congr_of_eventuallyEq ?_ hev
      by_cases hjj : j' = j
      · simpa [hjj] using hasDerivAt_id' (u j)
      · simpa [hjj] using hasDerivAt_const (u j) (u j')
    exact hcoord.unique hcoord2
  have hpoly_deriv : ∀ P : MvPolynomial (PowerVar n m s) ℝ,
      HasDerivAt (fun t ↦ evalPowerPolyVec exps P (Ψ (γ t)))
        (∑ a : Fin c, evalPowerPolyVec exps (pderivPower exps (e (Sum.inl a)) P) (Ψ u) *
            v (e (Sum.inl a)) +
          evalPowerPolyVec exps (pderivPower exps (e (Sum.inr j)) P) (Ψ u)) (u j) := by
    intro P
    have hfd := hasFDerivAt_evalPowerPolyVec exps P (by rwa [← hγ_u] at hΨ_pos)
    have hcomp := hfd.comp_hasDerivAt (u j) hΨγ
    refine hcomp.congr_deriv ?_
    have hv_eq : fderiv ℝ Ψ u (Pi.single j 1) = v := rfl
    simp only [hγ_u, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, hv_eq]
    rw [← Equiv.sum_comp e, Fintype.sum_sum_type]
    congr 1
    rw [Finset.sum_eq_single j]
    · simp [hv_free j]
    · intro j' _ hne; simp [hv_free j', hne]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hH_zero : ∀ r : Fin c,
      ∑ a : Fin c, evalPowerPolyVec exps (pderivPower exps (e (Sum.inl a)) (H r)) (Ψ u) *
          v (e (Sum.inl a)) +
        evalPowerPolyVec exps (pderivPower exps (e (Sum.inr j)) (H r)) (Ψ u) = 0 := by
    intro r
    have hd1 := hpoly_deriv (H r)
    have hev : (fun t ↦ evalPowerPolyVec exps (H r) (Ψ (γ t))) =ᶠ[𝓝 (u j)] fun _ ↦ (0 : ℝ) :=
      hγ_nhds.mono fun t ht ↦ hΨ_H (γ t) ht r
    have hd2 : HasDerivAt (fun t ↦ evalPowerPolyVec exps (H r) (Ψ (γ t))) 0 (u j) :=
      (hasDerivAt_const (u j) (0 : ℝ)).congr_of_eventuallyEq hev
    exact hd1.unique hd2
  let D : ℝ :=
    ∑ a : Fin c, evalPowerPolyVec exps (pderivPower exps (e (Sum.inl a)) f) (Ψ u) *
        v (e (Sum.inl a)) +
      evalPowerPolyVec exps (pderivPower exps (e (Sum.inr j)) f) (Ψ u)
  refine ⟨D, hpoly_deriv f, ?_⟩
  let M_mat : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := Matrix.of fun r k ↦
    let fn := Fin.lastCases f H r
    let coord := Fin.lastCases (e (Sum.inr j)) (fun a ↦ e (Sum.inl a)) k
    evalPowerPolyVec exps (pderivPower exps coord fn) (Ψ u)
  let U_mat : Matrix (Fin (c + 1)) (Fin (c + 1)) ℝ := Matrix.of fun r k ↦
    Fin.lastCases
      (Fin.lastCases (1 : ℝ) (fun _ ↦ 0) k)
      (fun a ↦ Fin.lastCases (v (e (Sum.inl a))) (fun b ↦ if a = b then 1 else 0) k)
      r
  have hU_upper : U_mat.IsUpperTriangular := by
    intro r k hkr
    revert hkr
    refine Fin.lastCases ?_ (fun a ↦ ?_) r
    · refine Fin.lastCases ?_ (fun b ↦ ?_) k
      · intro hkr; exact False.elim ((lt_irrefl _) hkr)
      · intro _; simp [U_mat]
    · refine Fin.lastCases ?_ (fun b ↦ ?_) k
      · intro hkr; exact False.elim (not_lt_of_ge (Fin.le_last _) hkr)
      · intro hkr
        have hne : a ≠ b := fun hEq ↦ (ne_of_gt hkr) (by subst hEq; rfl)
        simp [U_mat, hne]
  have hU_det : U_mat.det = 1 := by
    rw [Matrix.det_of_isUpperTriangular hU_upper]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    refine Fin.lastCases ?_ (fun a ↦ ?_) r <;> simp [U_mat]
  let τ : Fin c ⊕ Fin 1 ≃ Fin (c + 1) := finSumFinEquiv
  let B : Matrix (Fin c ⊕ Fin 1) (Fin c ⊕ Fin 1) ℝ :=
    Matrix.fromBlocks
      (Matrix.of fun r k ↦ evalPowerPolyVec exps (pderivPower exps (e (Sum.inl k)) (H r)) (Ψ u))
      0
      (Matrix.of fun _ k ↦ evalPowerPolyVec exps (pderivPower exps (e (Sum.inl k)) f) (Ψ u))
      (Matrix.of fun _ _ ↦ D)
  have hτ_last : τ.symm (Fin.last c) = Sum.inr 0 := by
    apply τ.injective; exact Fin.ext (by simp [τ, Fin.last])
  have hτ_cast : ∀ a : Fin c, τ.symm a.castSucc = Sum.inl a := fun a ↦ by
    apply τ.injective; exact Fin.ext (by simp [τ])
  have hMU : (M_mat * U_mat) = B.reindex τ τ := by
    ext r k
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply]
    rw [Fin.sum_univ_castSucc]
    refine Fin.lastCases ?_ (fun r₀ ↦ ?_) r
    · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · simp only [M_mat, U_mat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          mul_one, hτ_last, B, Matrix.fromBlocks_apply₂₂]
        rfl
      · simp only [M_mat, U_mat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          mul_zero, add_zero, hτ_last, hτ_cast, B, Matrix.fromBlocks_apply₂₁]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro a _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    · refine Fin.lastCases ?_ (fun k₀ ↦ ?_) k
      · simp only [M_mat, U_mat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          mul_one, hτ_cast, hτ_last, B, Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
        exact hH_zero r₀
      · simp only [M_mat, U_mat, Matrix.of_apply, Fin.lastCases_last, Fin.lastCases_castSucc,
          mul_zero, add_zero, hτ_cast, B, Matrix.fromBlocks_apply₁₁]
        rw [Finset.sum_eq_single k₀]
        · simp
        · intro a _ hne; simp [hne]
        · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  have hdet_eq : (M_mat * U_mat).det =
      evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) * D := by
    rw [hMU, Matrix.det_reindex_self, Matrix.det_fromBlocks_zero₁₂, Matrix.det_fin_one,
      jacDetPoly_def, evalPowerPolyVec_det]
    rfl
  rw [Matrix.det_mul, hU_det, mul_one] at hdet_eq
  rw [← hdet_eq, tangentDerivPoly_def, evalPowerPolyVec_det]
  rfl

/-- Exact Fréchet derivative of `f ∘ Ψ` at `u ∈ U` in terms of `tangentDerivPoly` and
`jacDetPoly`. -/
theorem hasFDerivAt_evalPowerPolyVec_comp_chart {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u : Fin d → ℝ} (hu : u ∈ U)
    (hΨ_diff : DifferentiableAt ℝ Ψ u)
    (hΨ_pos : Ψ u ∈ posYDomain n m)
    (hΨ_free : ∀ u' ∈ U, ∀ j' : Fin d, Ψ u' (e (Sum.inr j')) = u' j')
    (hΨ_H : ∀ u' ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u') = 0)
    (hdet : evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) ≠ 0)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    HasFDerivAt (fun u' ↦ evalPowerPolyVec exps f (Ψ u'))
      (∑ j : Fin d,
        (evalPowerPolyVec exps (tangentDerivPoly exps e H j f) (Ψ u) /
          evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u)) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin d ↦ ℝ) j) u := by
  have hcomp_diff : DifferentiableAt ℝ (fun u' ↦ evalPowerPolyVec exps f (Ψ u')) u :=
    (differentiableAt_evalPowerPolyVec exps f hΨ_pos).comp u hΨ_diff
  refine hcomp_diff.hasFDerivAt.congr_fderiv ?_
  ext w
  have hw : w = ∑ j : Fin d, w j • Pi.single j (1 : ℝ) := by
    ext j'
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw]
  rw [map_sum]
  simp only [map_smul, sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  obtain ⟨D, hD_deriv, hD_eq⟩ := hasDerivAt_evalPowerPolyVec_comp_chart exps e H hU hu
    hΨ_diff hΨ_pos hΨ_free hΨ_H j f
  have hγ_deriv : HasDerivAt (fun t ↦ Function.update u j t) (Pi.single j (1 : ℝ)) (u j) := by
    rw [hasDerivAt_pi]
    intro j'
    by_cases hjj : j' = j
    · subst hjj; simpa [Pi.single_eq_same] using hasDerivAt_id' (u j')
    · simpa [hjj, Pi.single_eq_of_ne] using hasDerivAt_const (u j) (u j')
  have hcomp_j : HasDerivAt (fun t ↦ evalPowerPolyVec exps f (Ψ (Function.update u j t)))
      (fderiv ℝ (fun u' ↦ evalPowerPolyVec exps f (Ψ u')) u (Pi.single j 1)) (u j) := by
    have hfd : HasFDerivAt (fun u' ↦ evalPowerPolyVec exps f (Ψ u'))
        (fderiv ℝ (fun u' ↦ evalPowerPolyVec exps f (Ψ u')) u) (Function.update u j (u j)) := by
      simpa only [Function.update_eq_self] using hcomp_diff.hasFDerivAt
    simpa only [Function.comp_def] using hfd.comp_hasDerivAt (u j) hγ_deriv
  have hval : fderiv ℝ (fun u' ↦ evalPowerPolyVec exps f (Ψ u')) u (Pi.single j 1) = D :=
    hcomp_j.unique hD_deriv
  have hD_div : D = evalPowerPolyVec exps (tangentDerivPoly exps e H j f) (Ψ u) /
      evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ u) := by
    rw [eq_div_iff hdet, mul_comm]; exact hD_eq
  rw [hval, hD_div, mul_comm]

/-- Directional derivative along a ray `s ↦ u₀ + s • w` inside a local graph chart `Ψ`. -/
theorem hasDerivAt_evalPowerPolyVec_comp_chart_ray {n m s c d : ℕ} (exps : Fin s → ℝ)
    (e : Fin c ⊕ Fin d ≃ Fin (n + m))
    (H : Fin c → MvPolynomial (PowerVar n m s) ℝ)
    {Ψ : (Fin d → ℝ) → (Fin (n + m) → ℝ)} {U : Set (Fin d → ℝ)}
    (hU : IsOpen U) {u₀ w : Fin d → ℝ} {t : ℝ} (ht : u₀ + t • w ∈ U)
    (hΨ_diff : DifferentiableAt ℝ Ψ (u₀ + t • w))
    (hΨ_pos : Ψ (u₀ + t • w) ∈ posYDomain n m)
    (hΨ_free : ∀ u' ∈ U, ∀ j' : Fin d, Ψ u' (e (Sum.inr j')) = u' j')
    (hΨ_H : ∀ u' ∈ U, ∀ r : Fin c, evalPowerPolyVec exps (H r) (Ψ u') = 0)
    (hdet : evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w)) ≠ 0)
    (f : MvPolynomial (PowerVar n m s) ℝ) :
    HasDerivAt (fun τ ↦ evalPowerPolyVec exps f (Ψ (u₀ + τ • w)))
      (∑ j : Fin d,
        w j * evalPowerPolyVec exps (tangentDerivPoly exps e H j f) (Ψ (u₀ + t • w)) /
          evalPowerPolyVec exps (jacDetPoly exps e H) (Ψ (u₀ + t • w))) t := by
  have hfd := hasFDerivAt_evalPowerPolyVec_comp_chart exps e H hU ht hΨ_diff hΨ_pos
    hΨ_free hΨ_H hdet f
  have hray : HasDerivAt (fun τ : ℝ ↦ u₀ + τ • w) w t := by
    rw [hasDerivAt_pi]
    intro j
    simpa only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, one_mul] using
      ((hasDerivAt_id' t).mul_const (w j)).const_add (u₀ j)
  refine (hfd.comp_hasDerivAt t hray).congr_deriv ?_
  simp only [sum_apply, smul_apply, ContinuousLinearMap.proj_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

end Real
