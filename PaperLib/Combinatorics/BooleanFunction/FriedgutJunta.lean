module

public import PaperLib.Combinatorics.BooleanFunction.ProductMeasure

/-!
# $p$-Biased Fourier Analysis, Hypercontractivity, and Friedgut's Junta Proof

Elementary $p$-biased Fourier analysis on `Finset X`, two-point and tensorized $(2, 4)$
hypercontractivity for the $p$-biased noise operator $T_\rho$, hypercontractive low-degree
coordinate-influence bounds, and the complete proof under standard Lean axioms engine for
Friedgut's $p$-biased junta
theorem (`BooleanFunction.friedgut_pBiased_junta`).

## Main declarations

- `BooleanFunction.pBiasedLocalWeight`, `BooleanFunction.pBiasedLocalExpect`,
  `BooleanFunction.pBiasedPos`, `BooleanFunction.pBiasedNeg`, `BooleanFunction.pBiasedChar`,
  `BooleanFunction.pBiasedFourier`, `BooleanFunction.pBiasedNoise`,
  `BooleanFunction.pBiasedCoordDeriv`
- `BooleanFunction.pBiasedFourier_inversion`,
  `BooleanFunction.pBiasedLocalExpect_mul_eq_sum_fourier`,
  `BooleanFunction.pBiasedLocalExpect_sq_eq_sum_fourier`
- `BooleanFunction.twoPoint_pBiased_hypercontractive`,
  `BooleanFunction.pBiased_hypercontractivity_two_four`
- `BooleanFunction.friedgut_pBiased_junta_aux`
-/

@[expose] public section
noncomputable section

namespace BooleanFunction

/-! ### Local $p$-Biased Product Weights and Expectations -/

section LocalExpectation

variable {X : Type*} [DecidableEq X]

/-- Product weight $\prod_{x \in U} (p \text{ if } x \in A \text{ else } 1 - p)$ restricted to
$U \subseteq X$. -/
def pBiasedLocalWeight (p : ℝ) (U A : Finset X) : ℝ :=
  ∏ x ∈ U, if x ∈ A then p else 1 - p

lemma pBiasedLocalWeight_def (p : ℝ) (U A : Finset X) :
    pBiasedLocalWeight p U A = ∏ x ∈ U, if x ∈ A then p else 1 - p := rfl

@[simp, grind =] lemma pBiasedLocalWeight_empty (p : ℝ) (A : Finset X) :
    pBiasedLocalWeight p ∅ A = 1 := by
  simp [pBiasedLocalWeight_def]

lemma pBiasedLocalWeight_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U A : Finset X) :
    0 ≤ pBiasedLocalWeight p U A :=
  Finset.prod_nonneg fun _ _ ↦ by split_ifs; exacts [hp.1, sub_nonneg.mpr hp.2]

lemma pBiasedLocalWeight_pos {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (U A : Finset X) :
    0 < pBiasedLocalWeight p U A :=
  Finset.prod_pos fun _ _ ↦ by split_ifs; exacts [hp.1, sub_pos.mpr hp.2]

lemma pBiasedLocalWeight_congr_inter {p : ℝ} {U A B : Finset X} (h : A ∩ U = B ∩ U) :
    pBiasedLocalWeight p U A = pBiasedLocalWeight p U B :=
  Finset.prod_congr rfl fun x hx ↦ by
    have hiff : x ∈ A ↔ x ∈ B := by
      simpa [Finset.mem_inter, hx] using Finset.ext_iff.mp h x
    simp [hiff]

lemma pBiasedLocalWeight_insert_of_notMem (p : ℝ) {x : X} {U A : Finset X}
    (hxU : x ∉ U) (hxA : x ∉ A) :
    pBiasedLocalWeight p (insert x U) A = (1 - p) * pBiasedLocalWeight p U A := by
  rw [pBiasedLocalWeight_def, Finset.prod_insert hxU, pBiasedLocalWeight_def]
  simp only [hxA, ↓reduceIte]

lemma pBiasedLocalWeight_insert_of_mem (p : ℝ) {x : X} {U A : Finset X} (hxU : x ∉ U) :
    pBiasedLocalWeight p (insert x U) (insert x A) = p * pBiasedLocalWeight p U A := by
  rw [pBiasedLocalWeight_def, Finset.prod_insert hxU, pBiasedLocalWeight_def]
  simp only [Finset.mem_insert_self, ↓reduceIte]
  congr 1
  refine Finset.prod_congr rfl fun y hyU ↦ ?_
  have hyx : y ≠ x := fun hEq ↦ hxU (hEq ▸ hyU)
  simp [Finset.mem_insert, hyx]

private lemma sum_powerset_insert_eq {x : X} {U : Finset X} (hx : x ∉ U) (F : Finset X → ℝ) :
    ∑ A ∈ (insert x U).powerset, F A =
      ∑ A ∈ U.powerset, F A + ∑ A ∈ U.powerset, F (insert x A) := by
  have hDisj : Disjoint U.powerset (U.powerset.image (insert x)) :=
    Finset.disjoint_left.mpr fun A h1 h2 ↦ by
      obtain ⟨B, _, rfl⟩ := Finset.mem_image.mp h2
      exact hx (Finset.mem_powerset.mp h1 (Finset.mem_insert_self x B))
  have hInj : Set.InjOn (insert x) (U.powerset : Set (Finset X)) := fun A₁ h₁ A₂ h₂ hEq ↦ by
    have hx₁ : x ∉ A₁ := fun h ↦ hx (Finset.mem_powerset.mp h₁ h)
    have hx₂ : x ∉ A₂ := fun h ↦ hx (Finset.mem_powerset.mp h₂ h)
    have hEr := congrArg (fun S : Finset X ↦ S.erase x) hEq
    simpa [Finset.erase_insert hx₁, Finset.erase_insert hx₂] using hEr
  rw [Finset.powerset_insert, Finset.sum_union hDisj, Finset.sum_image hInj]

/-- Local $p$-biased expectation $\mathbb{E}_{p, U}[f] := \sum_{A \subseteq U} w_{p, U}(A) f(A)$. -/
def pBiasedLocalExpect (p : ℝ) (U : Finset X) (f : Finset X → ℝ) : ℝ :=
  ∑ A ∈ U.powerset, pBiasedLocalWeight p U A * f A

lemma pBiasedLocalExpect_def (p : ℝ) (U : Finset X) (f : Finset X → ℝ) :
    pBiasedLocalExpect p U f = ∑ A ∈ U.powerset, pBiasedLocalWeight p U A * f A := rfl

@[simp, grind =] lemma pBiasedLocalExpect_empty (p : ℝ) (f : Finset X → ℝ) :
    pBiasedLocalExpect p ∅ f = f ∅ := by
  simp [pBiasedLocalExpect_def]

lemma pBiasedLocalExpect_insert (p : ℝ) {x : X} {U : Finset X} (hx : x ∉ U)
    (f : Finset X → ℝ) :
    pBiasedLocalExpect p (insert x U) f =
      (1 - p) * pBiasedLocalExpect p U f +
        p * pBiasedLocalExpect p U (fun A ↦ f (insert x A)) := by
  rw [pBiasedLocalExpect_def, sum_powerset_insert_eq hx]
  congr 1
  · rw [pBiasedLocalExpect_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA ↦ ?_
    have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
    rw [pBiasedLocalWeight_insert_of_notMem p hx hxA, mul_assoc]
  · rw [pBiasedLocalExpect_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A _ ↦ ?_
    rw [pBiasedLocalWeight_insert_of_mem p hx, mul_assoc]

lemma pBiasedLocalExpect_congr {p : ℝ} {U : Finset X} {f g : Finset X → ℝ}
    (h : ∀ A ∈ U.powerset, f A = g A) :
    pBiasedLocalExpect p U f = pBiasedLocalExpect p U g :=
  Finset.sum_congr rfl fun A hA ↦ by rw [h A hA]

@[simp] lemma pBiasedLocalExpect_const (p : ℝ) (U : Finset X) (c : ℝ) :
    pBiasedLocalExpect p U (fun _ ↦ c) = c := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [pBiasedLocalExpect_insert p hx, ih]
    ring

lemma pBiasedLocalExpect_add (p : ℝ) (U : Finset X) (f g : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ f A + g A) =
      pBiasedLocalExpect p U f + pBiasedLocalExpect p U g := by
  simp only [pBiasedLocalExpect_def, mul_add, Finset.sum_add_distrib]

lemma pBiasedLocalExpect_sub (p : ℝ) (U : Finset X) (f g : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ f A - g A) =
      pBiasedLocalExpect p U f - pBiasedLocalExpect p U g := by
  simp only [pBiasedLocalExpect_def, mul_sub, Finset.sum_sub_distrib]

lemma pBiasedLocalExpect_const_mul (p : ℝ) (U : Finset X) (c : ℝ) (f : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ c * f A) = c * pBiasedLocalExpect p U f := by
  rw [pBiasedLocalExpect_def, pBiasedLocalExpect_def, Finset.mul_sum]
  exact Finset.sum_congr rfl fun A _ ↦ by ring

lemma pBiasedLocalExpect_sum {ι : Type*} (p : ℝ) (U : Finset X) (s : Finset ι)
    (F : ι → Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ ∑ i ∈ s, F i A) =
      ∑ i ∈ s, pBiasedLocalExpect p U (F i) := by
  simp only [pBiasedLocalExpect_def, Finset.mul_sum]
  exact Finset.sum_comm

lemma pBiasedLocalExpect_nonneg {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Finset X)
    {f : Finset X → ℝ} (hf : ∀ A ∈ U.powerset, 0 ≤ f A) :
    0 ≤ pBiasedLocalExpect p U f :=
  Finset.sum_nonneg fun A hA ↦ mul_nonneg (pBiasedLocalWeight_nonneg hp U A) (hf A hA)

lemma pBiasedLocalExpect_mono {p : ℝ} (hp : p ∈ Set.Icc (0 : ℝ) 1) (U : Finset X)
    {f g : Finset X → ℝ} (hfg : ∀ A ∈ U.powerset, f A ≤ g A) :
    pBiasedLocalExpect p U f ≤ pBiasedLocalExpect p U g :=
  Finset.sum_le_sum fun A hA ↦
    mul_le_mul_of_nonneg_left (hfg A hA) (pBiasedLocalWeight_nonneg hp U A)

lemma pBiasedLocalExpect_prod (p : ℝ) (U : Finset X) (u v : X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ ∏ x ∈ U, if x ∈ A then u x else v x) =
      ∏ x ∈ U, (p * u x + (1 - p) * v x) := by
  induction U using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    rw [pBiasedLocalExpect_insert p hx, Finset.prod_insert hx]
    have h0 : pBiasedLocalExpect p s
        (fun A ↦ ∏ y ∈ insert x s, if y ∈ A then u y else v y) =
        v x * pBiasedLocalExpect p s (fun A ↦ ∏ y ∈ s, if y ∈ A then u y else v y) := by
      rw [← pBiasedLocalExpect_const_mul]
      refine pBiasedLocalExpect_congr fun A hA ↦ ?_
      have hxA : x ∉ A := fun h ↦ hx (Finset.mem_powerset.mp hA h)
      rw [Finset.prod_insert hx]
      simp only [hxA, ↓reduceIte]
    have h1 : pBiasedLocalExpect p s
        (fun A ↦ ∏ y ∈ insert x s, if y ∈ insert x A then u y else v y) =
        u x * pBiasedLocalExpect p s (fun A ↦ ∏ y ∈ s, if y ∈ A then u y else v y) := by
      rw [← pBiasedLocalExpect_const_mul]
      refine pBiasedLocalExpect_congr fun A _ ↦ ?_
      rw [Finset.prod_insert hx]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      congr 1
      refine Finset.prod_congr rfl fun y hys ↦ ?_
      have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hys)
      simp [Finset.mem_insert, hyx]
    rw [h0, h1, ih]
    ring

/-- Weighted Cauchy–Schwarz inequality for `BooleanFunction.pBiasedLocalExpect`. -/
lemma pBiasedLocalExpect_mul_sq_le {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) (U : Finset X)
    (u v : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ u A * v A) ^ 2 ≤
      pBiasedLocalExpect p U (fun A ↦ u A ^ 2) * pBiasedLocalExpect p U (fun A ↦ v A ^ 2) := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1.le, hp.2.le⟩
  set a0 := pBiasedLocalExpect p U (fun A ↦ u A ^ 2)
  set b0 := pBiasedLocalExpect p U (fun A ↦ u A * v A)
  set c0 := pBiasedLocalExpect p U (fun A ↦ v A ^ 2)
  have ha0 : 0 ≤ a0 := pBiasedLocalExpect_nonneg hpIcc U fun A _ ↦ sq_nonneg (u A)
  rcases ha0.eq_or_lt with hZero | hPos
  · have hAll : ∀ A ∈ U.powerset, u A = 0 := fun A hA ↦ by
      have hTerm := (Finset.sum_eq_zero_iff_of_nonneg fun B _ ↦
        mul_nonneg (pBiasedLocalWeight_nonneg hpIcc U B) (sq_nonneg (u B))).mp hZero.symm A hA
      have hSq : u A ^ 2 = 0 :=
        (mul_eq_zero.mp hTerm).resolve_left (pBiasedLocalWeight_pos hp U A).ne'
      exact sq_eq_zero_iff.mp hSq
    have hb0 : b0 = 0 := by
      have hEq : pBiasedLocalExpect p U (fun A ↦ u A * v A) =
          pBiasedLocalExpect p U (fun _ ↦ (0 : ℝ)) :=
        pBiasedLocalExpect_congr fun A hA ↦ by simp [hAll A hA]
      simpa [b0] using hEq
    rw [hb0, ← hZero]
    simp
  · have hQuad : 0 ≤ pBiasedLocalExpect p U (fun A ↦ (a0 * v A - b0 * u A) ^ 2) :=
      pBiasedLocalExpect_nonneg hpIcc U fun A _ ↦ sq_nonneg _
    have hExp : pBiasedLocalExpect p U (fun A ↦ (a0 * v A - b0 * u A) ^ 2) =
        a0 * (a0 * c0 - b0 ^ 2) := by
      have hRewrite : (fun A ↦ (a0 * v A - b0 * u A) ^ 2) =
          fun A ↦ (a0 ^ 2 * v A ^ 2 - (2 * a0 * b0) * (u A * v A)) + b0 ^ 2 * u A ^ 2 := by
        funext A; ring
      rw [hRewrite, pBiasedLocalExpect_add, pBiasedLocalExpect_sub,
        pBiasedLocalExpect_const_mul, pBiasedLocalExpect_const_mul, pBiasedLocalExpect_const_mul]
      change a0 ^ 2 * c0 - 2 * a0 * b0 * b0 + b0 ^ 2 * a0 = a0 * (a0 * c0 - b0 ^ 2)
      ring
    rw [hExp] at hQuad
    have hDiff : 0 ≤ a0 * c0 - b0 ^ 2 := nonneg_of_mul_nonneg_right hQuad hPos
    linarith

lemma pBiasedLocalWeight_univ [Fintype X] (p : ℝ) (A : Finset X) :
    pBiasedLocalWeight p Finset.univ A = pBiasedWeight p A := by
  rw [pBiasedLocalWeight_def, Finset.prod_ite, Finset.prod_const, Finset.prod_const,
    show (Finset.univ : Finset X).filter (· ∈ A) = A by ext x; simp,
    show (Finset.univ : Finset X).filter (· ∉ A) = Finset.univ \ A by ext x; simp,
    Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, pBiasedWeight_def]

lemma pBiasedLocalExpect_univ [Fintype X] (p : ℝ) (f : Finset X → ℝ) :
    pBiasedLocalExpect p Finset.univ f = ∑ A : Finset X, pBiasedWeight p A * f A := by
  rw [pBiasedLocalExpect_def, Finset.powerset_univ]
  exact Finset.sum_congr rfl fun A _ ↦ by rw [pBiasedLocalWeight_univ]

lemma pBiasedLocalExpect_univ_indicator [Fintype X] (p : ℝ) (ℱ : Set (Finset X))
    [DecidablePred (· ∈ ℱ)] :
    pBiasedLocalExpect p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) =
      pBiasedMeasure p ℱ := by
  rw [pBiasedLocalExpect_univ, pBiasedMeasure_def]
  exact Finset.sum_congr rfl fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [hA]

end LocalExpectation

/-! ### $p$-Biased Orthonormal Fourier Basis, Inversion, Parseval, and Noise Operator -/

section FourierAnalysis

variable {X : Type*} [DecidableEq X]

/-- Positive normalized coordinate character value $(1 - p) / \sqrt{p(1 - p)}$. -/
def pBiasedPos (p : ℝ) : ℝ := (1 - p) / Real.sqrt (p * (1 - p))

lemma pBiasedPos_def (p : ℝ) : pBiasedPos p = (1 - p) / Real.sqrt (p * (1 - p)) := rfl

/-- Negative normalized coordinate character value $-p / \sqrt{p(1 - p)}$. -/
def pBiasedNeg (p : ℝ) : ℝ := -p / Real.sqrt (p * (1 - p))

lemma pBiasedNeg_def (p : ℝ) : pBiasedNeg p = -p / Real.sqrt (p * (1 - p)) := rfl

private lemma pBiased_moment_one (p : ℝ) :
    p * pBiasedPos p + (1 - p) * pBiasedNeg p = 0 := by
  rw [pBiasedPos_def, pBiasedNeg_def]; ring

private lemma pBiased_moment_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * pBiasedPos p ^ 2 + (1 - p) * pBiasedNeg p ^ 2 = 1 := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedPos_def, pBiasedNeg_def]
  field_simp [hσne]
  rw [Real.sq_sqrt hlam.le]
  ring

private lemma pBiased_moment_three {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * pBiasedPos p ^ 3 + (1 - p) * pBiasedNeg p ^ 3 =
      (1 - 2 * p) / Real.sqrt (p * (1 - p)) := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hσ2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hlam.le
  rw [pBiasedPos_def, pBiasedNeg_def]
  field_simp [hσne]
  have hPow3 : Real.sqrt (p * (1 - p)) ^ 3 = p * (1 - p) * Real.sqrt (p * (1 - p)) := by
    rw [pow_succ', hσ2, mul_comm]
  rw [hσ2]
  ring

private lemma pBiased_moment_four {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    p * pBiasedPos p ^ 4 + (1 - p) * pBiasedNeg p ^ 4 =
      (1 - 3 * (p * (1 - p))) / (p * (1 - p)) := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  have hσ4 : Real.sqrt (p * (1 - p)) ^ 4 = (p * (1 - p)) ^ 2 := by
    calc Real.sqrt (p * (1 - p)) ^ 4 = (Real.sqrt (p * (1 - p)) ^ 2) ^ 2 := by ring
      _ = (p * (1 - p)) ^ 2 := by rw [Real.sq_sqrt hlam.le]
  rw [pBiasedPos_def, pBiasedNeg_def]
  field_simp [hσne, hlam.ne']
  rw [hσ4]
  ring

private lemma pBiasedPos_sub_neg (p : ℝ) :
    pBiasedPos p - pBiasedNeg p = 1 / Real.sqrt (p * (1 - p)) := by
  rw [pBiasedPos_def, pBiasedNeg_def]; ring

private lemma one_add_pBiasedPos_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 + pBiasedPos p * pBiasedPos p = p⁻¹ := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedPos_def]
  field_simp [hp0.ne', hσne]
  rw [Real.sq_sqrt hlam.le]
  ring

private lemma one_add_pBiasedNeg_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 + pBiasedNeg p * pBiasedNeg p = (1 - p)⁻¹ := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have h1p : (1 - p) ≠ 0 := (sub_pos.mpr hp1).ne'
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedNeg_def]
  field_simp [h1p, hσne]
  rw [Real.sq_sqrt hlam.le]
  ring

private lemma one_add_pBiasedPos_mul_neg {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    1 + pBiasedPos p * pBiasedNeg p = 0 := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedPos_def, pBiasedNeg_def]
  field_simp [hσne]
  rw [Real.sq_sqrt hlam.le]
  ring

/-- The $p$-biased orthonormal Fourier character
$\chi_{p, S}(A) := \prod_{x \in S} \phi_p(x \in A)$. -/
def pBiasedChar (p : ℝ) (S A : Finset X) : ℝ :=
  ∏ x ∈ S, if x ∈ A then pBiasedPos p else pBiasedNeg p

lemma pBiasedChar_def (p : ℝ) (S A : Finset X) :
    pBiasedChar p S A = ∏ x ∈ S, if x ∈ A then pBiasedPos p else pBiasedNeg p := rfl

@[simp, grind =] lemma pBiasedChar_empty (p : ℝ) (A : Finset X) :
    pBiasedChar p ∅ A = 1 := by
  simp [pBiasedChar_def]

lemma pBiasedChar_insert (p : ℝ) {x : X} {S : Finset X} (hx : x ∉ S) (A : Finset X) :
    pBiasedChar p (insert x S) A =
      (if x ∈ A then pBiasedPos p else pBiasedNeg p) * pBiasedChar p S A := by
  rw [pBiasedChar_def, Finset.prod_insert hx, pBiasedChar_def]

lemma pBiasedChar_congr {p : ℝ} {S A B : Finset X} (h : ∀ x ∈ S, x ∈ A ↔ x ∈ B) :
    pBiasedChar p S A = pBiasedChar p S B :=
  Finset.prod_congr rfl fun x hx ↦ by simp [h x hx]

lemma pBiasedChar_insert_notMem (p : ℝ) {x : X} {S : Finset X} (hx : x ∉ S) (A : Finset X) :
    pBiasedChar p S (insert x A) = pBiasedChar p S A :=
  pBiasedChar_congr fun y hy ↦ by
    have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hy)
    simp [Finset.mem_insert, hyx]

lemma pBiasedChar_erase_notMem (p : ℝ) {x : X} {S : Finset X} (hx : x ∉ S) (A : Finset X) :
    pBiasedChar p S (A.erase x) = pBiasedChar p S A :=
  pBiasedChar_congr fun y hy ↦ by
    have hyx : y ≠ x := fun hEq ↦ hx (hEq ▸ hy)
    simp [Finset.mem_erase, hyx]

/-- Orthonormality of `BooleanFunction.pBiasedChar` under `BooleanFunction.pBiasedLocalExpect`. -/
lemma pBiasedLocalExpect_char_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) {U S T : Finset X}
    (hSU : S ⊆ U) (hTU : T ⊆ U) :
    pBiasedLocalExpect p U (fun A ↦ pBiasedChar p S A * pBiasedChar p T A) =
      if S = T then 1 else 0 := by
  let u : X → ℝ := fun x ↦
    (if x ∈ S then pBiasedPos p else 1) * (if x ∈ T then pBiasedPos p else 1)
  let v : X → ℝ := fun x ↦
    (if x ∈ S then pBiasedNeg p else 1) * (if x ∈ T then pBiasedNeg p else 1)
  have hProd : ∀ A : Finset X,
      pBiasedChar p S A * pBiasedChar p T A = ∏ x ∈ U, if x ∈ A then u x else v x := fun A ↦ by
    have hS : pBiasedChar p S A =
        ∏ x ∈ U, if x ∈ S then (if x ∈ A then pBiasedPos p else pBiasedNeg p) else 1 := by
      rw [pBiasedChar_def, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hSU]
    have hT : pBiasedChar p T A =
        ∏ x ∈ U, if x ∈ T then (if x ∈ A then pBiasedPos p else pBiasedNeg p) else 1 := by
      rw [pBiasedChar_def, Finset.prod_ite_mem, Finset.inter_eq_right.mpr hTU]
    rw [hS, hT, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun x _ ↦ ?_
    by_cases hxA : x ∈ A <;> simp [u, v, hxA]
  rw [pBiasedLocalExpect_congr (fun A _ ↦ hProd A), pBiasedLocalExpect_prod]
  have hFactor : ∀ x ∈ U, p * u x + (1 - p) * v x = if (x ∈ S ↔ x ∈ T) then (1 : ℝ) else 0 :=
    fun x _ ↦ by
      by_cases hxS : x ∈ S <;> by_cases hxT : x ∈ T
      · simp only [u, v, hxS, hxT, ↓reduceIte, iff_self, ← sq]
        exact pBiased_moment_two hp0 hp1
      · simp only [u, v, hxS, hxT, ↓reduceIte, mul_one, iff_false, not_true_eq_false]
        exact pBiased_moment_one p
      · simp only [u, v, hxS, hxT, ↓reduceIte, one_mul, false_iff, not_true_eq_false]
        exact pBiased_moment_one p
      · simp only [u, v, hxS, hxT, ↓reduceIte, mul_one, iff_self]
        ring
  rw [Finset.prod_congr rfl hFactor]
  by_cases hST : S = T
  · subst hST; simp
  · simp only [hST, ↓reduceIte]
    have hDiff : ∃ x ∈ U, ¬ (x ∈ S ↔ x ∈ T) := by
      by_contra hAll
      push Not at hAll
      apply hST
      ext x
      by_cases hxU : x ∈ U
      · exact hAll x hxU
      · exact ⟨fun h ↦ absurd (hSU h) hxU, fun h ↦ absurd (hTU h) hxU⟩
    obtain ⟨x, hxU, hxDiff⟩ := hDiff
    exact Finset.prod_eq_zero hxU (by simp only [hxDiff, ↓reduceIte])

private lemma sum_char_mul_char {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (U : Finset X) :
    ∀ {A B : Finset X}, A ⊆ U → B ⊆ U →
      ∑ S ∈ U.powerset, pBiasedChar p S A * pBiasedChar p S B =
        if A = B then (pBiasedLocalWeight p U A)⁻¹ else 0 := by
  induction U using Finset.induction_on with
  | empty =>
    intro A B hA hB
    rw [Finset.subset_empty.mp hA, Finset.subset_empty.mp hB]
    simp
  | @insert x s hx ih =>
    intro A B hA hB
    rw [sum_powerset_insert_eq hx]
    have hSubA : A.erase x ⊆ s := fun y hy ↦ by
      have ⟨hyx, hyA⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hA hyA)).resolve_left hyx
    have hSubB : B.erase x ⊆ s := fun y hy ↦ by
      have ⟨hyx, hyB⟩ := Finset.mem_erase.mp hy
      exact (Finset.mem_insert.mp (hB hyB)).resolve_left hyx
    have hSum1 : ∑ S ∈ s.powerset, pBiasedChar p S A * pBiasedChar p S B =
        ∑ S ∈ s.powerset, pBiasedChar p S (A.erase x) * pBiasedChar p S (B.erase x) := by
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
      rw [pBiasedChar_erase_notMem p hxS A, pBiasedChar_erase_notMem p hxS B]
    let cA : ℝ := if x ∈ A then pBiasedPos p else pBiasedNeg p
    let cB : ℝ := if x ∈ B then pBiasedPos p else pBiasedNeg p
    have hSum2 : ∑ S ∈ s.powerset,
        pBiasedChar p (insert x S) A * pBiasedChar p (insert x S) B =
        (cA * cB) * ∑ S ∈ s.powerset, pBiasedChar p S A * pBiasedChar p S B := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
      rw [pBiasedChar_insert p hxS A, pBiasedChar_insert p hxS B]
      change (cA * pBiasedChar p S A) * (cB * pBiasedChar p S B) =
        cA * cB * (pBiasedChar p S A * pBiasedChar p S B)
      ring
    rw [hSum2, show (∑ S ∈ s.powerset, pBiasedChar p S A * pBiasedChar p S B) +
          cA * cB * ∑ S ∈ s.powerset, pBiasedChar p S A * pBiasedChar p S B =
        (1 + cA * cB) * ∑ S ∈ s.powerset, pBiasedChar p S A * pBiasedChar p S B by ring,
      hSum1, ih hSubA hSubB]
    by_cases hxA : x ∈ A <;> by_cases hxB : x ∈ B
    · have h1c : 1 + cA * cB = p⁻¹ := by
        simp only [cA, cB, hxA, hxB, ↓reduceIte]; exact one_add_pBiasedPos_sq hp0 hp1
      have hIff : A.erase x = B.erase x ↔ A = B := by
        refine ⟨fun hEq ↦ ?_, fun hEq ↦ by rw [hEq]⟩
        rw [← Finset.insert_erase hxA, ← Finset.insert_erase hxB, hEq]
      have hW : pBiasedLocalWeight p (insert x s) A = p * pBiasedLocalWeight p s (A.erase x) := by
        conv_lhs => rw [← Finset.insert_erase hxA]
        exact pBiasedLocalWeight_insert_of_mem p hx
      rw [h1c, hW, mul_inv]
      by_cases hAB : A = B
      · simp [hAB]
      · simp [hAB, mt hIff.mp hAB]
    · have h1c : 1 + cA * cB = 0 := by
        simp only [cA, cB, hxA, hxB, ↓reduceIte]; exact one_add_pBiasedPos_mul_neg hp0 hp1
      have hNe : A ≠ B := fun hEq ↦ hxB (hEq ▸ hxA)
      simp [h1c, hNe]
    · have h1c : 1 + cA * cB = 0 := by
        simp only [cA, cB, hxA, hxB, ↓reduceIte]
        rw [mul_comm]
        exact one_add_pBiasedPos_mul_neg hp0 hp1
      have hNe : A ≠ B := fun hEq ↦ hxA (hEq.symm ▸ hxB)
      simp [h1c, hNe]
    · have h1c : 1 + cA * cB = (1 - p)⁻¹ := by
        simp only [cA, cB, hxA, hxB, ↓reduceIte]; exact one_add_pBiasedNeg_sq hp0 hp1
      have hErA : A.erase x = A := Finset.erase_eq_of_notMem hxA
      have hErB : B.erase x = B := Finset.erase_eq_of_notMem hxB
      have hW : pBiasedLocalWeight p (insert x s) A = (1 - p) * pBiasedLocalWeight p s A :=
        pBiasedLocalWeight_insert_of_notMem p hx hxA
      rw [h1c, hErA, hErB, hW, mul_inv]
      by_cases hAB : A = B <;> simp [hAB]

/-- The $p$-biased Fourier coefficient
$\hat{f}_{p, U}(S) := \mathbb{E}_{p, U}[f \cdot \chi_{p, S}]$. -/
def pBiasedFourier (p : ℝ) (U : Finset X) (f : Finset X → ℝ) (S : Finset X) : ℝ :=
  pBiasedLocalExpect p U (fun A ↦ f A * pBiasedChar p S A)

lemma pBiasedFourier_def (p : ℝ) (U : Finset X) (f : Finset X → ℝ) (S : Finset X) :
    pBiasedFourier p U f S = pBiasedLocalExpect p U (fun A ↦ f A * pBiasedChar p S A) := rfl

lemma pBiasedFourier_empty (p : ℝ) (U : Finset X) (f : Finset X → ℝ) :
    pBiasedFourier p U f ∅ = pBiasedLocalExpect p U f := by
  simp [pBiasedFourier_def]

lemma pBiasedFourier_add (p : ℝ) (U : Finset X) (f g : Finset X → ℝ) (S : Finset X) :
    pBiasedFourier p U (fun A ↦ f A + g A) S =
      pBiasedFourier p U f S + pBiasedFourier p U g S := by
  simp only [pBiasedFourier_def, add_mul, pBiasedLocalExpect_add]

lemma pBiasedFourier_sub (p : ℝ) (U : Finset X) (f g : Finset X → ℝ) (S : Finset X) :
    pBiasedFourier p U (fun A ↦ f A - g A) S =
      pBiasedFourier p U f S - pBiasedFourier p U g S := by
  simp only [pBiasedFourier_def, sub_mul, pBiasedLocalExpect_sub]

lemma pBiasedFourier_const_mul (p : ℝ) (U : Finset X) (c : ℝ) (f : Finset X → ℝ) (S : Finset X) :
    pBiasedFourier p U (fun A ↦ c * f A) S = c * pBiasedFourier p U f S := by
  simp only [pBiasedFourier_def, mul_assoc, pBiasedLocalExpect_const_mul]

/-- **Fourier inversion** for the $p$-biased orthonormal basis on $U \subseteq X$. -/
theorem pBiasedFourier_inversion {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (U : Finset X)
    (f : Finset X → ℝ) {A : Finset X} (hAU : A ⊆ U) :
    ∑ S ∈ U.powerset, pBiasedFourier p U f S * pBiasedChar p S A = f A := by
  calc ∑ S ∈ U.powerset, pBiasedFourier p U f S * pBiasedChar p S A
      = ∑ S ∈ U.powerset, ∑ B ∈ U.powerset,
          pBiasedLocalWeight p U B * f B * (pBiasedChar p S B * pBiasedChar p S A) := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [pBiasedFourier_def, pBiasedLocalExpect_def, Finset.sum_mul]
        exact Finset.sum_congr rfl fun B _ ↦ by ring
    _ = ∑ B ∈ U.powerset, pBiasedLocalWeight p U B * f B *
          ∑ S ∈ U.powerset, pBiasedChar p S B * pBiasedChar p S A := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun B _ ↦ by rw [Finset.mul_sum]
    _ = ∑ B ∈ U.powerset, pBiasedLocalWeight p U B * f B *
          (if B = A then (pBiasedLocalWeight p U B)⁻¹ else 0) := by
        refine Finset.sum_congr rfl fun B hB ↦ ?_
        rw [sum_char_mul_char hp0 hp1 U (Finset.mem_powerset.mp hB) hAU]
    _ = pBiasedLocalWeight p U A * f A * (pBiasedLocalWeight p U A)⁻¹ := by
        rw [Finset.sum_eq_single A]
        · simp
        · intro B _ hNe; simp [hNe]
        · intro hNot; exact absurd (Finset.mem_powerset.mpr hAU) hNot
    _ = f A := by
        have hWne : pBiasedLocalWeight p U A ≠ 0 := (pBiasedLocalWeight_pos ⟨hp0, hp1⟩ U A).ne'
        field_simp [hWne]

lemma pBiasedFourier_sum_char {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (U : Finset X)
    (c : Finset X → ℝ) {T : Finset X} (hTU : T ⊆ U) :
    pBiasedFourier p U (fun A ↦ ∑ S ∈ U.powerset, c S * pBiasedChar p S A) T = c T := by
  rw [pBiasedFourier_def]
  have hSwap : pBiasedLocalExpect p U
      (fun A ↦ (∑ S ∈ U.powerset, c S * pBiasedChar p S A) * pBiasedChar p T A) =
      ∑ S ∈ U.powerset, c S *
        pBiasedLocalExpect p U (fun A ↦ pBiasedChar p S A * pBiasedChar p T A) := by
    calc pBiasedLocalExpect p U
            (fun A ↦ (∑ S ∈ U.powerset, c S * pBiasedChar p S A) * pBiasedChar p T A)
        = pBiasedLocalExpect p U
            (fun A ↦ ∑ S ∈ U.powerset, c S * (pBiasedChar p S A * pBiasedChar p T A)) :=
          pBiasedLocalExpect_congr fun A _ ↦ by
            rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun S _ ↦ by ring
      _ = ∑ S ∈ U.powerset,
            pBiasedLocalExpect p U (fun A ↦ c S * (pBiasedChar p S A * pBiasedChar p T A)) :=
          pBiasedLocalExpect_sum p U U.powerset _
      _ = ∑ S ∈ U.powerset, c S *
            pBiasedLocalExpect p U (fun A ↦ pBiasedChar p S A * pBiasedChar p T A) :=
          Finset.sum_congr rfl fun S _ ↦ pBiasedLocalExpect_const_mul _ _ _ _
  rw [hSwap, Finset.sum_eq_single T]
  · rw [pBiasedLocalExpect_char_mul hp0 hp1 hTU hTU]; simp
  · intro S hS hNe
    rw [pBiasedLocalExpect_char_mul hp0 hp1 (Finset.mem_powerset.mp hS) hTU]
    simp only [hNe, ↓reduceIte, mul_zero]
  · intro hNot; exact absurd (Finset.mem_powerset.mpr hTU) hNot

/-- **Plancherel's identity** for $p$-biased Fourier analysis on $U \subseteq X$. -/
theorem pBiasedLocalExpect_mul_eq_sum_fourier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (U : Finset X)
    (f g : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ f A * g A) =
      ∑ S ∈ U.powerset, pBiasedFourier p U f S * pBiasedFourier p U g S := by
  have hRewrite : pBiasedLocalExpect p U (fun A ↦ f A * g A) =
      pBiasedLocalExpect p U
        (fun A ↦ ∑ S ∈ U.powerset, pBiasedFourier p U f S * (g A * pBiasedChar p S A)) := by
    refine pBiasedLocalExpect_congr fun A hA ↦ ?_
    rw [← pBiasedFourier_inversion hp0 hp1 U f (Finset.mem_powerset.mp hA), Finset.sum_mul]
    exact Finset.sum_congr rfl fun S _ ↦ by ring
  rw [hRewrite, pBiasedLocalExpect_sum]
  exact Finset.sum_congr rfl fun S _ ↦ by
    rw [pBiasedLocalExpect_const_mul]; rfl

/-- **Parseval's identity** for $p$-biased Fourier analysis on $U \subseteq X$. -/
theorem pBiasedLocalExpect_sq_eq_sum_fourier {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (U : Finset X)
    (f : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ f A ^ 2) =
      ∑ S ∈ U.powerset, pBiasedFourier p U f S ^ 2 := by
  simpa only [sq] using pBiasedLocalExpect_mul_eq_sum_fourier hp0 hp1 U f f

/-- The $p$-biased noise operator $(T_\rho f)(A) := \sum_{S \subseteq U} \rho^{|S|}
\hat{f}_{p, U}(S) \chi_{p, S}(A)$. -/
def pBiasedNoise (p ρ : ℝ) (U : Finset X) (f : Finset X → ℝ) (A : Finset X) : ℝ :=
  ∑ S ∈ U.powerset, ρ ^ S.card * pBiasedFourier p U f S * pBiasedChar p S A

lemma pBiasedNoise_def (p ρ : ℝ) (U : Finset X) (f : Finset X → ℝ) (A : Finset X) :
    pBiasedNoise p ρ U f A =
      ∑ S ∈ U.powerset, ρ ^ S.card * pBiasedFourier p U f S * pBiasedChar p S A := rfl

lemma pBiasedFourier_noise {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (U : Finset X)
    (f : Finset X → ℝ) {T : Finset X} (hTU : T ⊆ U) :
    pBiasedFourier p U (pBiasedNoise p ρ U f) T = ρ ^ T.card * pBiasedFourier p U f T :=
  pBiasedFourier_sum_char hp0 hp1 U (fun S ↦ ρ ^ S.card * pBiasedFourier p U f S) hTU

lemma pBiasedLocalExpect_noise_mul {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (U : Finset X)
    (f g : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ pBiasedNoise p ρ U f A * g A) =
      pBiasedLocalExpect p U (fun A ↦ f A * pBiasedNoise p ρ U g A) := by
  rw [pBiasedLocalExpect_mul_eq_sum_fourier hp0 hp1, pBiasedLocalExpect_mul_eq_sum_fourier hp0 hp1]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  have hSU := Finset.mem_powerset.mp hS
  rw [pBiasedFourier_noise hp0 hp1 ρ U f hSU, pBiasedFourier_noise hp0 hp1 ρ U g hSU]
  ring

lemma pBiasedLocalExpect_noise_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ) (U : Finset X)
    (f : Finset X → ℝ) :
    pBiasedLocalExpect p U (fun A ↦ pBiasedNoise p ρ U f A ^ 2) =
      ∑ S ∈ U.powerset, ρ ^ (2 * S.card) * pBiasedFourier p U f S ^ 2 := by
  rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1]
  refine Finset.sum_congr rfl fun S hS ↦ ?_
  rw [pBiasedFourier_noise hp0 hp1 ρ U f (Finset.mem_powerset.mp hS), mul_pow, ← pow_mul,
    mul_comm S.card 2]

end FourierAnalysis

/-! ### Two-Point and Tensorized $(2, 4)$ $p$-Biased Hypercontractivity -/

section Hypercontractivity

variable {X : Type*} [DecidableEq X]

/-- **Two-point $(2, 4)$ $p$-biased hypercontractive inequality**: for $p \in (0, 1)$ and
$0 \le \rho$ with $\rho^2 \le p(1 - p) / 4$,
$\mathbb{E}_p[(a + \rho b \phi_p)^4] \le (a^2 + b^2)^2$ for all $a, b \in \mathbb{R}$. -/
theorem twoPoint_pBiased_hypercontractive {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : ρ ^ 2 ≤ p * (1 - p) / 4) (a b : ℝ) :
    p * (a + ρ * b * pBiasedPos p) ^ 4 + (1 - p) * (a + ρ * b * pBiasedNeg p) ^ 4 ≤
      (a ^ 2 + b ^ 2) ^ 2 := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlamLe : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  set α : ℝ := (1 - 2 * p) / Real.sqrt (p * (1 - p))
  set β : ℝ := (1 - 3 * (p * (1 - p))) / (p * (1 - p))
  have hExpand : p * (a + ρ * b * pBiasedPos p) ^ 4 + (1 - p) * (a + ρ * b * pBiasedNeg p) ^ 4 =
      a ^ 4 + 6 * ρ ^ 2 * a ^ 2 * b ^ 2 + 4 * α * ρ ^ 3 * a * b ^ 3 + β * ρ ^ 4 * b ^ 4 := by
    have hAlg : p * (a + ρ * b * pBiasedPos p) ^ 4 + (1 - p) * (a + ρ * b * pBiasedNeg p) ^ 4 =
        a ^ 4 * (p + (1 - p)) +
          4 * a ^ 3 * ρ * b * (p * pBiasedPos p + (1 - p) * pBiasedNeg p) +
          6 * a ^ 2 * ρ ^ 2 * b ^ 2 * (p * pBiasedPos p ^ 2 + (1 - p) * pBiasedNeg p ^ 2) +
          4 * a * ρ ^ 3 * b ^ 3 * (p * pBiasedPos p ^ 3 + (1 - p) * pBiasedNeg p ^ 3) +
          ρ ^ 4 * b ^ 4 * (p * pBiasedPos p ^ 4 + (1 - p) * pBiasedNeg p ^ 4) := by ring
    rw [hAlg, pBiased_moment_one p, pBiased_moment_two hp0 hp1,
      pBiased_moment_three hp0 hp1, pBiased_moment_four hp0 hp1]
    change a ^ 4 * (p + (1 - p)) + 4 * a ^ 3 * ρ * b * 0 + 6 * a ^ 2 * ρ ^ 2 * b ^ 2 * 1 +
      4 * a * ρ ^ 3 * b ^ 3 * α + ρ ^ 4 * b ^ 4 * β = _
    ring
  have hDiff : (a ^ 2 + b ^ 2) ^ 2 -
      (a ^ 4 + 6 * ρ ^ 2 * a ^ 2 * b ^ 2 + 4 * α * ρ ^ 3 * a * b ^ 3 + β * ρ ^ 4 * b ^ 4) =
      b ^ 2 * ((1 - 6 * ρ ^ 2) * a ^ 2 + (a - 2 * α * ρ ^ 3 * b) ^ 2 +
        (1 - β * ρ ^ 4 - 4 * α ^ 2 * ρ ^ 6) * b ^ 2) := by ring
  have hρ2Le : ρ ^ 2 ≤ 1 / 16 := by linarith
  have hC1 : 0 ≤ 1 - 6 * ρ ^ 2 := by linarith
  have hβLe : β ≤ 1 / (p * (1 - p)) := by
    rw [div_le_div_iff_of_pos_right hlam]; linarith
  have hα2Eq : α ^ 2 = (1 - 4 * (p * (1 - p))) / (p * (1 - p)) := by
    dsimp [α]; rw [div_pow, Real.sq_sqrt hlam.le]; ring
  have hα2Le : α ^ 2 ≤ 1 / (p * (1 - p)) := by
    rw [hα2Eq, div_le_div_iff_of_pos_right hlam]; linarith
  have hρ4Le : ρ ^ 4 ≤ (p * (1 - p)) ^ 2 / 16 := by
    have hSq := pow_le_pow_left₀ (sq_nonneg ρ) hρ 2
    linarith [show (ρ ^ 2) ^ 2 = ρ ^ 4 by ring,
      show (p * (1 - p) / 4) ^ 2 = (p * (1 - p)) ^ 2 / 16 by ring]
  have hρ6Le : ρ ^ 6 ≤ (p * (1 - p)) ^ 3 / 64 := by
    have hCube := pow_le_pow_left₀ (sq_nonneg ρ) hρ 3
    linarith [show (ρ ^ 2) ^ 3 = ρ ^ 6 by ring,
      show (p * (1 - p) / 4) ^ 3 = (p * (1 - p)) ^ 3 / 64 by ring]
  have hβρ4 : β * ρ ^ 4 ≤ 1 / 64 := by
    calc β * ρ ^ 4 ≤ (1 / (p * (1 - p))) * ((p * (1 - p)) ^ 2 / 16) := by
          have hStep1 : β * ρ ^ 4 ≤ (1 / (p * (1 - p))) * ρ ^ 4 :=
            mul_le_mul_of_nonneg_right hβLe (by positivity)
          have hStep2 : (1 / (p * (1 - p))) * ρ ^ 4 ≤
              (1 / (p * (1 - p))) * ((p * (1 - p)) ^ 2 / 16) :=
            mul_le_mul_of_nonneg_left hρ4Le (by positivity)
          exact hStep1.trans hStep2
      _ = p * (1 - p) / 16 := by field_simp [hlam.ne']
      _ ≤ 1 / 64 := by linarith
  have hα2ρ6 : 4 * α ^ 2 * ρ ^ 6 ≤ 1 / 256 := by
    have hStep : α ^ 2 * ρ ^ 6 ≤ (p * (1 - p)) ^ 2 / 64 := by
      calc α ^ 2 * ρ ^ 6 ≤ (1 / (p * (1 - p))) * ((p * (1 - p)) ^ 3 / 64) :=
            mul_le_mul hα2Le hρ6Le (by positivity) (by positivity)
        _ = (p * (1 - p)) ^ 2 / 64 := by field_simp [hlam.ne']
    have hLamSq : (p * (1 - p)) ^ 2 ≤ 1 / 16 := by nlinarith
    linarith
  have hC2 : 0 ≤ 1 - β * ρ ^ 4 - 4 * α ^ 2 * ρ ^ 6 := by linarith
  rw [hExpand]
  have hNonneg : 0 ≤ b ^ 2 * ((1 - 6 * ρ ^ 2) * a ^ 2 + (a - 2 * α * ρ ^ 3 * b) ^ 2 +
      (1 - β * ρ ^ 4 - 4 * α ^ 2 * ρ ^ 6) * b ^ 2) := by positivity
  linarith

private lemma pBiasedNoise_insert_eval {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    {x : X} {U : Finset X} (hx : x ∉ U) (f : Finset X → ℝ) {A : Finset X} (hAU : A ⊆ U) :
    let u₀ := pBiasedNoise p ρ U f A
    let u₁ := pBiasedNoise p ρ U (fun B ↦ f (insert x B)) A
    let a := (1 - p) * u₀ + p * u₁
    let b := Real.sqrt (p * (1 - p)) * (u₁ - u₀)
    pBiasedNoise p ρ (insert x U) f A = a + ρ * b * pBiasedNeg p ∧
      pBiasedNoise p ρ (insert x U) f (insert x A) = a + ρ * b * pBiasedPos p := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  set f₁ : Finset X → ℝ := fun B ↦ f (insert x B)
  have hF0 : ∀ S ∈ U.powerset,
      pBiasedFourier p (insert x U) f S =
        (1 - p) * pBiasedFourier p U f S + p * pBiasedFourier p U f₁ S := fun S hS ↦ by
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
    rw [pBiasedFourier_def, pBiasedLocalExpect_insert p hx]
    congr 1
    congr 1
    exact pBiasedLocalExpect_congr fun B _ ↦ by rw [pBiasedChar_insert_notMem p hxS B]
  have hF1 : ∀ S ∈ U.powerset,
      pBiasedFourier p (insert x U) f (insert x S) =
        Real.sqrt (p * (1 - p)) * (pBiasedFourier p U f₁ S - pBiasedFourier p U f S) :=
    fun S hS ↦ by
    have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
    rw [pBiasedFourier_def, pBiasedLocalExpect_insert p hx]
    have hLeft : pBiasedLocalExpect p U (fun B ↦ f B * pBiasedChar p (insert x S) B) =
        pBiasedNeg p * pBiasedFourier p U f S := by
      rw [pBiasedFourier_def, ← pBiasedLocalExpect_const_mul]
      refine pBiasedLocalExpect_congr fun B hB ↦ ?_
      have hxB : x ∉ B := fun h ↦ hx (Finset.mem_powerset.mp hB h)
      rw [pBiasedChar_insert p hxS B]
      simp only [hxB, ↓reduceIte]
      ring
    have hRight : pBiasedLocalExpect p U (fun B ↦ f₁ B * pBiasedChar p (insert x S) (insert x B)) =
        pBiasedPos p * pBiasedFourier p U f₁ S := by
      rw [pBiasedFourier_def, ← pBiasedLocalExpect_const_mul]
      refine pBiasedLocalExpect_congr fun B _ ↦ ?_
      rw [pBiasedChar_insert p hxS (insert x B), pBiasedChar_insert_notMem p hxS B]
      simp only [Finset.mem_insert_self, ↓reduceIte]
      ring
    rw [hLeft, hRight, pBiasedPos_def, pBiasedNeg_def]
    have hσ2 : Real.sqrt (p * (1 - p)) ^ 2 = p * (1 - p) := Real.sq_sqrt hlam.le
    field_simp [hσne]
    rw [hσ2]
    ring
  have hGeneral : ∀ C : Finset X, (∀ S ∈ U.powerset, pBiasedChar p S C = pBiasedChar p S A) →
      pBiasedNoise p ρ (insert x U) f C =
        ((1 - p) * pBiasedNoise p ρ U f A + p * pBiasedNoise p ρ U f₁ A) +
          ρ * (Real.sqrt (p * (1 - p)) * (pBiasedNoise p ρ U f₁ A - pBiasedNoise p ρ U f A)) *
            (if x ∈ C then pBiasedPos p else pBiasedNeg p) := fun C hC ↦ by
    rw [pBiasedNoise_def, sum_powerset_insert_eq hx]
    have hPart1 : ∑ S ∈ U.powerset,
        ρ ^ S.card * pBiasedFourier p (insert x U) f S * pBiasedChar p S C =
        (1 - p) * pBiasedNoise p ρ U f A + p * pBiasedNoise p ρ U f₁ A := by
      rw [pBiasedNoise_def, pBiasedNoise_def, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      rw [hF0 S hS, hC S hS]; ring
    have hPart2 : ∑ S ∈ U.powerset,
        ρ ^ (insert x S).card * pBiasedFourier p (insert x U) f (insert x S) *
          pBiasedChar p (insert x S) C =
        ρ * (Real.sqrt (p * (1 - p)) * (pBiasedNoise p ρ U f₁ A - pBiasedNoise p ρ U f A)) *
          (if x ∈ C then pBiasedPos p else pBiasedNeg p) := by
      rw [pBiasedNoise_def, pBiasedNoise_def, ← Finset.sum_sub_distrib, Finset.mul_sum,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun S hS ↦ ?_
      have hxS : x ∉ S := fun h ↦ hx (Finset.mem_powerset.mp hS h)
      rw [Finset.card_insert_of_notMem hxS, pow_succ, hF1 S hS, pBiasedChar_insert p hxS C, hC S hS]
      ring
    rw [hPart1, hPart2]
  have hxA : x ∉ A := fun h ↦ hx (hAU h)
  refine ⟨?_, ?_⟩
  · simpa [hxA] using hGeneral A (fun _ _ ↦ rfl)
  · simpa [Finset.mem_insert_self x A] using hGeneral (insert x A) fun S hS ↦
      pBiasedChar_insert_notMem p (fun h ↦ hx (Finset.mem_powerset.mp hS h)) A

/-- **Tensorized $(2, 4)$ $p$-biased hypercontractivity**: for $p \in (0, 1)$,
$\rho^2 \le p(1 - p) / 4$, any finite subset $U \subseteq X$, and any
$f : \mathrm{Finset}\ X \to \mathbb{R}$,
$\mathbb{E}_{p, U}[(T_\rho f)^4] \le (\mathbb{E}_{p, U}[f^2])^2$. -/
theorem pBiased_hypercontractivity_two_four {p ρ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : ρ ^ 2 ≤ p * (1 - p) / 4) (U : Finset X) :
    ∀ f : Finset X → ℝ,
      pBiasedLocalExpect p U (fun A ↦ pBiasedNoise p ρ U f A ^ 4) ≤
        pBiasedLocalExpect p U (fun A ↦ f A ^ 2) ^ 2 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  induction U using Finset.induction_on with
  | empty =>
    intro f
    simp only [pBiasedLocalExpect_empty, pBiasedNoise_def, Finset.powerset_empty,
      Finset.sum_singleton, Finset.card_empty, pow_zero, one_mul, pBiasedFourier_empty,
      pBiasedChar_empty, mul_one]
    ring_nf
    exact le_rfl
  | @insert x s hx ih =>
    intro f
    set f₁ : Finset X → ℝ := fun B ↦ f (insert x B)
    set u₀ : Finset X → ℝ := pBiasedNoise p ρ s f
    set u₁ : Finset X → ℝ := pBiasedNoise p ρ s f₁
    have hStep1 : pBiasedLocalExpect p (insert x s)
        (fun A ↦ pBiasedNoise p ρ (insert x s) f A ^ 4) ≤
        pBiasedLocalExpect p s (fun A ↦ ((1 - p) * u₀ A ^ 2 + p * u₁ A ^ 2) ^ 2) := by
      rw [pBiasedLocalExpect_insert p hx, ← pBiasedLocalExpect_const_mul,
        ← pBiasedLocalExpect_const_mul, ← pBiasedLocalExpect_add]
      refine pBiasedLocalExpect_mono hpIcc s fun A hA ↦ ?_
      have hEval := pBiasedNoise_insert_eval hp0 hp1 ρ hx f (Finset.mem_powerset.mp hA)
      set a := (1 - p) * u₀ A + p * u₁ A
      set b := Real.sqrt (p * (1 - p)) * (u₁ A - u₀ A)
      have hSq : a ^ 2 + b ^ 2 = (1 - p) * u₀ A ^ 2 + p * u₁ A ^ 2 := by
        dsimp [a, b]
        rw [mul_pow, Real.sq_sqrt hlam.le]
        ring
      have h2pt := twoPoint_pBiased_hypercontractive hp0 hp1 hρ a b
      rw [hEval.1, hEval.2, ← hSq]
      linarith
    set E04 := pBiasedLocalExpect p s (fun A ↦ u₀ A ^ 4)
    set E14 := pBiasedLocalExpect p s (fun A ↦ u₁ A ^ 4)
    set E01 := pBiasedLocalExpect p s (fun A ↦ u₀ A ^ 2 * u₁ A ^ 2)
    set F0 := pBiasedLocalExpect p s (fun A ↦ f A ^ 2)
    set F1 := pBiasedLocalExpect p s (fun A ↦ f₁ A ^ 2)
    have hExpand : pBiasedLocalExpect p s (fun A ↦ ((1 - p) * u₀ A ^ 2 + p * u₁ A ^ 2) ^ 2) =
        (1 - p) ^ 2 * E04 + 2 * (1 - p) * p * E01 + p ^ 2 * E14 := by
      have hFun : (fun A ↦ ((1 - p) * u₀ A ^ 2 + p * u₁ A ^ 2) ^ 2) =
          fun A ↦ ((1 - p) ^ 2 * u₀ A ^ 4 + (2 * (1 - p) * p) * (u₀ A ^ 2 * u₁ A ^ 2)) +
            p ^ 2 * u₁ A ^ 4 := by funext A; ring
      rw [hFun, pBiasedLocalExpect_add, pBiasedLocalExpect_add, pBiasedLocalExpect_const_mul,
        pBiasedLocalExpect_const_mul, pBiasedLocalExpect_const_mul]
    have hIH0 : E04 ≤ F0 ^ 2 := ih f
    have hIH1 : E14 ≤ F1 ^ 2 := ih f₁
    have hE04nn : 0 ≤ E04 := pBiasedLocalExpect_nonneg hpIcc s fun A _ ↦ by positivity
    have hE14nn : 0 ≤ E14 := pBiasedLocalExpect_nonneg hpIcc s fun A _ ↦ by positivity
    have hE01nn : 0 ≤ E01 := pBiasedLocalExpect_nonneg hpIcc s fun A _ ↦ by positivity
    have hF0nn : 0 ≤ F0 := pBiasedLocalExpect_nonneg hpIcc s fun A _ ↦ sq_nonneg _
    have hF1nn : 0 ≤ F1 := pBiasedLocalExpect_nonneg hpIcc s fun A _ ↦ sq_nonneg _
    have hCS : E01 ^ 2 ≤ E04 * E14 := by
      refine (pBiasedLocalExpect_mul_sq_le ⟨hp0, hp1⟩ s
        (fun A ↦ u₀ A ^ 2) (fun A ↦ u₁ A ^ 2)).trans_eq ?_
      congr 1
      · exact pBiasedLocalExpect_congr fun A _ ↦ by ring
      · exact pBiasedLocalExpect_congr fun A _ ↦ by ring
    have hE01Le : E01 ≤ F0 * F1 := by
      have hProdLe : E01 ^ 2 ≤ (F0 * F1) ^ 2 := by
        calc E01 ^ 2 ≤ E04 * E14 := hCS
          _ ≤ F0 ^ 2 * F1 ^ 2 := mul_le_mul hIH0 hIH1 hE14nn (sq_nonneg F0)
          _ = (F0 * F1) ^ 2 := by ring
      nlinarith [mul_nonneg hF0nn hF1nn]
    have hRHS : pBiasedLocalExpect p (insert x s) (fun A ↦ f A ^ 2) ^ 2 =
        (1 - p) ^ 2 * F0 ^ 2 + 2 * (1 - p) * p * (F0 * F1) + p ^ 2 * F1 ^ 2 := by
      rw [pBiasedLocalExpect_insert p hx]
      change ((1 - p) * F0 + p * F1) ^ 2 = _
      ring
    rw [hExpand] at hStep1
    rw [hRHS]
    have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1.le
    nlinarith [mul_le_mul_of_nonneg_left hIH0 (sq_nonneg (1 - p)),
      mul_le_mul_of_nonneg_left hIH1 (sq_nonneg p),
      mul_le_mul_of_nonneg_left hE01Le (show 0 ≤ 2 * (1 - p) * p by positivity)]

/-- Dual hypercontractive $L^2$ bound for functions of constant magnitude $c$ on a support $P$:
$\mathbb{E}_{p, U}[(T_\rho g)^2]^2 \le c^4 \cdot \mu_{p, U}(P)^3$. -/
lemma pBiasedLocalExpect_noise_sq_sq_le {p ρ c : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ : ρ ^ 2 ≤ p * (1 - p) / 4) (U : Finset X) (P : Set (Finset X)) [DecidablePred (· ∈ P)]
    (g : Finset X → ℝ) (hg : ∀ A ∈ U.powerset, g A ^ 2 = if A ∈ P then c ^ 2 else 0) :
    pBiasedLocalExpect p U (fun A ↦ pBiasedNoise p ρ U g A ^ 2) ^ 2 ≤
      c ^ 4 * pBiasedLocalExpect p U (fun A ↦ if A ∈ P then (1 : ℝ) else 0) ^ 3 := by
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  set h : Finset X → ℝ := pBiasedNoise p ρ U g
  set E2 := pBiasedLocalExpect p U (fun A ↦ h A ^ 2)
  set μP := pBiasedLocalExpect p U (fun A ↦ if A ∈ P then (1 : ℝ) else 0)
  have hE2nn : 0 ≤ E2 := pBiasedLocalExpect_nonneg hpIcc U fun A _ ↦ sq_nonneg _
  have hμPnn : 0 ≤ μP := pBiasedLocalExpect_nonneg hpIcc U fun A _ ↦ by split_ifs <;> norm_num
  rcases hE2nn.eq_or_lt with hZero | hPos
  · rw [← hZero, show (0 : ℝ) ^ 2 = 0 by norm_num]
    positivity
  · set Th : Finset X → ℝ := pBiasedNoise p ρ U h
    have hSelfAdj : E2 = pBiasedLocalExpect p U
        (fun A ↦ g A * ((if A ∈ P then (1 : ℝ) else 0) * Th A)) := by
      have h1 : E2 = pBiasedLocalExpect p U (fun A ↦ g A * Th A) := by
        dsimp only [E2, Th]
        simpa only [sq] using pBiasedLocalExpect_noise_mul hp0 hp1 ρ U g h
      rw [h1]
      refine pBiasedLocalExpect_congr fun A hA ↦ ?_
      by_cases hAP : A ∈ P
      · simp [hAP]
      · have hg0 : g A = 0 := sq_eq_zero_iff.mp (by simpa [hAP] using hg A hA)
        simp [hAP, hg0]
    have hEg2 : pBiasedLocalExpect p U (fun A ↦ g A ^ 2) = c ^ 2 * μP := by
      rw [show c ^ 2 * μP =
          pBiasedLocalExpect p U (fun A ↦ c ^ 2 * if A ∈ P then (1 : ℝ) else 0) from
        (pBiasedLocalExpect_const_mul p U (c ^ 2) _).symm]
      refine pBiasedLocalExpect_congr fun A hA ↦ ?_
      rw [hg A hA]; split_ifs <;> ring
    have hCS1 : E2 ^ 2 ≤ (c ^ 2 * μP) *
        pBiasedLocalExpect p U (fun A ↦ (if A ∈ P then (1 : ℝ) else 0) * Th A ^ 2) := by
      rw [hSelfAdj, ← hEg2]
      refine (pBiasedLocalExpect_mul_sq_le ⟨hp0, hp1⟩ U g
        (fun A ↦ (if A ∈ P then (1 : ℝ) else 0) * Th A)).trans_eq ?_
      congr 1
      refine pBiasedLocalExpect_congr fun A _ ↦ ?_
      by_cases hAP : A ∈ P <;> simp [hAP]
    set M2 := pBiasedLocalExpect p U (fun A ↦ (if A ∈ P then (1 : ℝ) else 0) * Th A ^ 2)
    have hM2nn : 0 ≤ M2 := pBiasedLocalExpect_nonneg hpIcc U fun A _ ↦ by
      split_ifs <;> positivity
    have hCS2 : M2 ^ 2 ≤ μP * pBiasedLocalExpect p U (fun A ↦ Th A ^ 4) := by
      have hRaw := pBiasedLocalExpect_mul_sq_le ⟨hp0, hp1⟩ U
        (fun A ↦ if A ∈ P then (1 : ℝ) else 0) (fun A ↦ Th A ^ 2)
      refine hRaw.trans_eq ?_
      congr 1
      · exact pBiasedLocalExpect_congr fun A _ ↦ by split_ifs <;> norm_num
      · exact pBiasedLocalExpect_congr fun A _ ↦ by ring
    have hHC : pBiasedLocalExpect p U (fun A ↦ Th A ^ 4) ≤ E2 ^ 2 :=
      pBiased_hypercontractivity_two_four hp0 hp1 hρ U h
    have hFour : E2 ^ 4 ≤ c ^ 4 * μP ^ 3 * E2 ^ 2 := by
      calc E2 ^ 4 = (E2 ^ 2) ^ 2 := by ring
        _ ≤ (c ^ 2 * μP * M2) ^ 2 := pow_le_pow_left₀ (sq_nonneg E2) hCS1 2
        _ = c ^ 4 * μP ^ 2 * M2 ^ 2 := by ring
        _ ≤ c ^ 4 * μP ^ 2 * (μP * pBiasedLocalExpect p U (fun A ↦ Th A ^ 4)) :=
            mul_le_mul_of_nonneg_left hCS2 (by positivity)
        _ ≤ c ^ 4 * μP ^ 2 * (μP * E2 ^ 2) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hHC hμPnn) (by positivity)
        _ = c ^ 4 * μP ^ 3 * E2 ^ 2 := by ring
    have hE2sqPos : 0 < E2 ^ 2 := pow_pos hPos 2
    nlinarith

end Hypercontractivity

/-! ### Normalized Coordinate Derivatives and Friedgut's $p$-Biased Junta Theorem -/

section FriedgutJuntaEngine

variable {X : Type*} [DecidableEq X]

/-- Normalized $p$-biased coordinate derivative
$(D_x f)(A) := \sqrt{p(1 - p)}\,(f(A \cup \{x\}) - f(A \setminus \{x\}))$. -/
def pBiasedCoordDeriv (p : ℝ) (x : X) (f : Finset X → ℝ) (A : Finset X) : ℝ :=
  Real.sqrt (p * (1 - p)) * (f (insert x A) - f (A.erase x))

lemma pBiasedCoordDeriv_def (p : ℝ) (x : X) (f : Finset X → ℝ) (A : Finset X) :
    pBiasedCoordDeriv p x f A = Real.sqrt (p * (1 - p)) * (f (insert x A) - f (A.erase x)) := rfl

private lemma pBiasedCoordDeriv_char {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (S A : Finset X) :
    pBiasedCoordDeriv p x (pBiasedChar p S) A =
      if x ∈ S then pBiasedChar p (S.erase x) A else 0 := by
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hσne : Real.sqrt (p * (1 - p)) ≠ 0 := (Real.sqrt_pos.mpr hlam).ne'
  rw [pBiasedCoordDeriv_def]
  by_cases hxS : x ∈ S
  · simp only [hxS, ↓reduceIte]
    have hxEr : x ∉ S.erase x := Finset.notMem_erase x S
    have hIns : pBiasedChar p S (insert x A) = pBiasedPos p * pBiasedChar p (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert p hxEr, pBiasedChar_insert_notMem p hxEr]
      simp only [Finset.mem_insert_self, ↓reduceIte]
    have hEr : pBiasedChar p S (A.erase x) = pBiasedNeg p * pBiasedChar p (S.erase x) A := by
      conv_lhs => rw [← Finset.insert_erase hxS]
      rw [pBiasedChar_insert p hxEr, pBiasedChar_erase_notMem p hxEr]
      simp only [Finset.notMem_erase, ↓reduceIte]
    rw [hIns, hEr, ← sub_mul, pBiasedPos_sub_neg p]
    field_simp [hσne]
  · simp only [hxS, ↓reduceIte, pBiasedChar_insert_notMem p hxS, pBiasedChar_erase_notMem p hxS,
      sub_self, mul_zero]

variable [Fintype X]

private lemma sum_filter_mem_eq_sum_filter_notMem (x : X) (G : Finset X → ℝ) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·), G S =
      ∑ T ∈ (Finset.univ : Finset (Finset X)).filter (x ∉ ·), G (insert x T) := by
  symm
  refine Finset.sum_bij (fun T _ ↦ insert x T) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro T _; simp
  · intro T₁ hT₁ T₂ hT₂ hEq
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT₁ hT₂
    have hEr := congrArg (fun S : Finset X ↦ S.erase x) hEq
    simpa [Finset.erase_insert hT₁, Finset.erase_insert hT₂] using hEr
  · intro S hS
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS
    exact ⟨S.erase x, by simp, Finset.insert_erase hS⟩

private lemma pBiasedFourier_coordDeriv {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (f : Finset X → ℝ) (T : Finset X) :
    pBiasedFourier p Finset.univ (pBiasedCoordDeriv p x f) T =
      if x ∈ T then 0 else pBiasedFourier p Finset.univ f (insert x T) := by
  have hFun : pBiasedCoordDeriv p x f = fun A ↦
      ∑ S ∈ (Finset.univ : Finset X).powerset,
        (if x ∈ S then (0 : ℝ) else pBiasedFourier p Finset.univ f (insert x S)) *
          pBiasedChar p S A := by
    funext A
    have hf1 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (insert x A))
    have hf0 := pBiasedFourier_inversion hp0 hp1 Finset.univ f (Finset.subset_univ (A.erase x))
    rw [pBiasedCoordDeriv_def, ← hf1, ← hf0, ← Finset.sum_sub_distrib, Finset.mul_sum]
    have h1 : (∑ S ∈ (Finset.univ : Finset X).powerset,
        Real.sqrt (p * (1 - p)) *
          (pBiasedFourier p Finset.univ f S * pBiasedChar p S (insert x A) -
            pBiasedFourier p Finset.univ f S * pBiasedChar p S (A.erase x))) =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier p Finset.univ f S * pBiasedChar p (S.erase x) A := by
      rw [Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      have hStep : Real.sqrt (p * (1 - p)) *
          (pBiasedFourier p Finset.univ f S * pBiasedChar p S (insert x A) -
            pBiasedFourier p Finset.univ f S * pBiasedChar p S (A.erase x)) =
          pBiasedFourier p Finset.univ f S * pBiasedCoordDeriv p x (pBiasedChar p S) A := by
        rw [pBiasedCoordDeriv_def]; ring
      rw [hStep, pBiasedCoordDeriv_char hp0 hp1 x S A]
      split_ifs <;> ring
    rw [h1, sum_filter_mem_eq_sum_filter_notMem x
      (fun S ↦ pBiasedFourier p Finset.univ f S * pBiasedChar p (S.erase x) A),
      Finset.powerset_univ, Finset.sum_filter]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    by_cases hxS : x ∈ S
    · simp [hxS]
    · simp [hxS, Finset.erase_insert hxS]
  rw [hFun]
  exact pBiasedFourier_sum_char hp0 hp1 Finset.univ _ (Finset.subset_univ T)

private lemma pBiasedLocalExpect_noise_coordDeriv_sq {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (ρ : ℝ)
    (x : X) (f : Finset X → ℝ) :
    pBiasedLocalExpect p Finset.univ
      (fun A ↦ pBiasedNoise p ρ Finset.univ (pBiasedCoordDeriv p x f) A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2 := by
  rw [pBiasedLocalExpect_noise_sq hp0 hp1, Finset.powerset_univ,
    sum_filter_mem_eq_sum_filter_notMem x
      (fun S ↦ ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2),
    Finset.sum_filter]
  refine Finset.sum_congr rfl fun T _ ↦ ?_
  rw [pBiasedFourier_coordDeriv hp0 hp1 x f T]
  by_cases hxT : x ∈ T
  · simp [hxT]
  · simp [hxT, Finset.card_insert_of_notMem hxT]

private lemma sum_fourier_sq_mem_eq_coordInf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) (x : X)
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      p * (1 - p) * pBiasedCoordInf p x ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hLHS : pBiasedLocalExpect p Finset.univ (fun A ↦ pBiasedCoordDeriv p x f A ^ 2) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        pBiasedFourier p Finset.univ f S ^ 2 := by
    rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1, Finset.powerset_univ,
      sum_filter_mem_eq_sum_filter_notMem x (fun S ↦ pBiasedFourier p Finset.univ f S ^ 2),
      Finset.sum_filter]
    refine Finset.sum_congr rfl fun T _ ↦ ?_
    rw [pBiasedFourier_coordDeriv hp0 hp1 x f T]
    by_cases hxT : x ∈ T <;> simp [hxT]
  rw [← hLHS, pBiasedCoordInf_def, ← pBiasedLocalExpect_univ_indicator,
    ← pBiasedLocalExpect_const_mul]
  refine pBiasedLocalExpect_congr fun A _ ↦ ?_
  rw [pBiasedCoordDeriv_def, mul_pow, Real.sq_sqrt hlam.le]
  by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;>
    simp [f, h1, h2]

private lemma sum_card_mul_fourier_sq_eq_totalInf {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    ∑ S : Finset X, (S.card : ℝ) *
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 =
      p * (1 - p) * pBiasedTotalInf p ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  rw [pBiasedTotalInf_def, Finset.mul_sum]
  calc ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2
      = ∑ S : Finset X, ∑ x : X,
          if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by
        refine Finset.sum_congr rfl fun S _ ↦ ?_
        rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ x : X, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
          pBiasedFourier p Finset.univ f S ^ 2 := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun x _ ↦ by rw [Finset.sum_filter]
    _ = ∑ x : X, p * (1 - p) * pBiasedCoordInf p x ℱ :=
        Finset.sum_congr rfl fun x _ ↦ sum_fourier_sq_mem_eq_coordInf hp0 hp1 x ℱ

private lemma sum_low_degree_coord_le {p ρ θ : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (hρ : ρ ^ 2 ≤ p * (1 - p) / 4) (hθ : 0 < θ) (M : ℕ)
    (x : X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)]
    (hSmall : pBiasedCoordInf p x ℱ ≤ θ ^ 2) :
    ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ (fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0) S ^ 2 ≤
      (θ / ρ ^ (2 * M)) * pBiasedCoordInf p x ℱ := by
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set g : Finset X → ℝ := pBiasedCoordDeriv p x f
  set P : Set (Finset X) := {A | (insert x A ∈ ℱ) ≠ (A.erase x ∈ ℱ)}
  have hlam : 0 < p * (1 - p) := mul_pos hp0 (sub_pos.mpr hp1)
  have hlamLe : p * (1 - p) ≤ 1 := by nlinarith
  have hgSq : ∀ A ∈ (Finset.univ : Finset X).powerset,
      g A ^ 2 = if A ∈ P then Real.sqrt (p * (1 - p)) ^ 2 else 0 := fun A _ ↦ by
    dsimp only [g]
    rw [pBiasedCoordDeriv_def, mul_pow]
    by_cases h1 : insert x A ∈ ℱ <;> by_cases h2 : A.erase x ∈ ℱ <;> simp [f, P, h1, h2]
  have hDual := pBiasedLocalExpect_noise_sq_sq_le hp0 hp1 hρ Finset.univ P g hgSq
  rw [pBiasedLocalExpect_univ_indicator, ← pBiasedCoordInf_def] at hDual
  set E2 := pBiasedLocalExpect p Finset.univ (fun A ↦ pBiasedNoise p ρ Finset.univ g A ^ 2)
  set Ix := pBiasedCoordInf p x ℱ
  have hE2nn : 0 ≤ E2 :=
    pBiasedLocalExpect_nonneg ⟨hp0.le, hp1.le⟩ Finset.univ fun A _ ↦ sq_nonneg _
  have hIxnn : 0 ≤ Ix := pBiasedCoordInf_nonneg ⟨hp0.le, hp1.le⟩ x ℱ
  have hσ4 : Real.sqrt (p * (1 - p)) ^ 4 = (p * (1 - p)) ^ 2 := by
    calc Real.sqrt (p * (1 - p)) ^ 4 = (Real.sqrt (p * (1 - p)) ^ 2) ^ 2 := by ring
      _ = (p * (1 - p)) ^ 2 := by rw [Real.sq_sqrt hlam.le]
  rw [hσ4] at hDual
  have hE2Le : E2 ≤ θ * Ix := by
    have hSqLe : E2 ^ 2 ≤ (p * (1 - p) * θ * Ix) ^ 2 := by
      calc E2 ^ 2 ≤ (p * (1 - p)) ^ 2 * Ix ^ 3 := hDual
        _ = (p * (1 - p)) ^ 2 * Ix ^ 2 * Ix := by ring
        _ ≤ (p * (1 - p)) ^ 2 * Ix ^ 2 * θ ^ 2 :=
            mul_le_mul_of_nonneg_left hSmall (by positivity)
        _ = (p * (1 - p) * θ * Ix) ^ 2 := by ring
    have hStep : E2 ≤ p * (1 - p) * θ * Ix := by
      nlinarith [show 0 ≤ p * (1 - p) * θ * Ix by positivity]
    have hDrop : p * (1 - p) * θ * Ix ≤ θ * Ix := by nlinarith [mul_nonneg hθ.le hIxnn]
    exact hStep.trans hDrop
  have hLow : ρ ^ (2 * M) *
      ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
        pBiasedFourier p Finset.univ f S ^ 2 ≤ E2 := by
    rw [show E2 = ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (x ∈ ·),
        ρ ^ (2 * (S.card - 1)) * pBiasedFourier p Finset.univ f S ^ 2 from
      pBiasedLocalExpect_noise_coordDeriv_sq hp0 hp1 ρ x f, Finset.mul_sum]
    have hSub : (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M) ⊆
        (Finset.univ : Finset (Finset X)).filter (x ∈ ·) := fun S hS ↦
      Finset.mem_filter.mpr ⟨Finset.mem_univ S, (Finset.mem_filter.mp hS).2.1⟩
    refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ by positivity)
    have hSM : S.card ≤ M := (Finset.mem_filter.mp hS).2.2
    have hPow : ρ ^ (2 * M) ≤ ρ ^ (2 * (S.card - 1)) :=
      pow_le_pow_of_le_one hρ0.le hρ1 (by omega)
    exact mul_le_mul_of_nonneg_right hPow (sq_nonneg _)
  have hρPos : 0 < ρ ^ (2 * M) := pow_pos hρ0 _
  rw [div_mul_eq_mul_div, le_div_iff₀ hρPos, mul_comm]
  exact hLow.trans hE2Le

private lemma pBiasedMeasure_symmDiff_round_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (J : Finset X) (ℱ : Set (Finset X)) [DecidablePred (· ∈ ℱ)] :
    let f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
    let g : Finset X → ℝ := fun A ↦
      ∑ S ∈ J.powerset, pBiasedFourier p Finset.univ f S * pBiasedChar p S A
    let 𝒢 : Set (Finset X) := {A | (1 / 2 : ℝ) ≤ g A}
    FamilyDependsOnlyOn J 𝒢 ∧
      pBiasedMeasure p (symmDiff ℱ 𝒢) ≤
        4 * ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
          pBiasedFourier p Finset.univ f S ^ 2 := by
  classical
  dsimp only
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  set g : Finset X → ℝ := fun A ↦
    ∑ S ∈ J.powerset, pBiasedFourier p Finset.univ f S * pBiasedChar p S A
  set 𝒢 : Set (Finset X) := {A | (1 / 2 : ℝ) ≤ g A}
  refine ⟨fun A B hEq ↦ ?_, ?_⟩
  · have hgEq : g A = g B := Finset.sum_congr rfl fun S hS ↦ by
      rw [pBiasedChar_congr fun x hx ↦ hEq x (Finset.mem_powerset.mp hS hx)]
    simp [𝒢, hgEq]
  · have hPt : ∀ A ∈ (Finset.univ : Finset X).powerset,
        (if A ∈ symmDiff ℱ 𝒢 then (1 : ℝ) else 0) ≤ 4 * (f A - g A) ^ 2 := fun A _ ↦ by
      by_cases hF : A ∈ ℱ <;> by_cases hG : A ∈ 𝒢
      · simp only [Set.mem_symmDiff, hF, hG, not_true_eq_false, and_false, or_self, ↓reduceIte]
        positivity
      · have hLt : g A < 1 / 2 := not_le.mp hG
        simp only [Set.mem_symmDiff, hF, hG, not_false_eq_true, and_self, false_and, or_false,
          ↓reduceIte, f]
        nlinarith
      · have hGe : (1 / 2 : ℝ) ≤ g A := hG
        simp only [Set.mem_symmDiff, hF, hG, not_false_eq_true, and_self, false_and, or_true,
          ↓reduceIte, f]
        nlinarith
      · simp only [Set.mem_symmDiff, hF, hG, false_and, or_self, ↓reduceIte]
        positivity
    have hMeas : pBiasedMeasure p (symmDiff ℱ 𝒢) ≤
        4 * pBiasedLocalExpect p Finset.univ (fun A ↦ (f A - g A) ^ 2) := by
      rw [← pBiasedLocalExpect_univ_indicator, ← pBiasedLocalExpect_const_mul]
      exact pBiasedLocalExpect_mono ⟨hp0.le, hp1.le⟩ Finset.univ hPt
    have hgRewrite : g = fun A ↦ ∑ S ∈ (Finset.univ : Finset X).powerset,
        (if S ⊆ J then pBiasedFourier p Finset.univ f S else 0) * pBiasedChar p S A := by
      funext A
      simp only [g, Finset.powerset_univ, ite_mul, zero_mul, ← Finset.sum_filter]
      congr 1; ext S; simp
    have hFg : ∀ S : Finset X, pBiasedFourier p Finset.univ g S =
        if S ⊆ J then pBiasedFourier p Finset.univ f S else 0 := fun S ↦ by
      rw [hgRewrite]
      exact pBiasedFourier_sum_char hp0 hp1 Finset.univ _ (Finset.subset_univ S)
    have hParseval : pBiasedLocalExpect p Finset.univ (fun A ↦ (f A - g A) ^ 2) =
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
          pBiasedFourier p Finset.univ f S ^ 2 := by
      rw [pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1, Finset.powerset_univ, Finset.sum_filter]
      refine Finset.sum_congr rfl fun S _ ↦ ?_
      rw [pBiasedFourier_sub, hFg S]
      by_cases hSJ : S ⊆ J <;> simp [hSJ]
    rw [hParseval] at hMeas
    exact hMeas

end FriedgutJuntaEngine

private lemma variance_le_mul_totalInf {X : Type*} [Fintype X] {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1)
    (ℱ : Set (Finset X)) :
    pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) ≤ p * (1 - p) * pBiasedTotalInf p ℱ := by
  classical
  set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
  have hExp : pBiasedLocalExpect p Finset.univ f = pBiasedMeasure p ℱ :=
    pBiasedLocalExpect_univ_indicator p ℱ
  have hSq : pBiasedLocalExpect p Finset.univ (fun A ↦ f A ^ 2) = pBiasedMeasure p ℱ := by
    rw [← hExp]
    exact pBiasedLocalExpect_congr fun A _ ↦ by by_cases hA : A ∈ ℱ <;> simp [f, hA]
  have hF0 : pBiasedFourier p Finset.univ f ∅ = pBiasedMeasure p ℱ := by
    rw [pBiasedFourier_empty, hExp]
  have hVar : pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) =
      ∑ S ∈ (Finset.univ : Finset (Finset X)).erase ∅, pBiasedFourier p Finset.univ f S ^ 2 := by
    have hP := pBiasedLocalExpect_sq_eq_sum_fourier hp0 hp1 Finset.univ f
    rw [hSq, Finset.powerset_univ, ← Finset.add_sum_erase _ _ (Finset.mem_univ ∅), hF0] at hP
    linarith
  rw [hVar, ← sum_card_mul_fourier_sq_eq_totalInf hp0 hp1 ℱ]
  have hSub : (Finset.univ : Finset (Finset X)).erase ∅ ⊆ Finset.univ := Finset.erase_subset _ _
  refine (Finset.sum_le_sum fun S hS ↦ ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg hSub fun S _ _ ↦ by positivity)
  have hCard : (1 : ℝ) ≤ (S.card : ℝ) := by
    have hNe : S ≠ ∅ := (Finset.mem_erase.mp hS).1
    exact Nat.one_le_cast.mpr (Finset.ne_empty_iff_nonempty.mp hNe).card_pos
  nlinarith [sq_nonneg (pBiasedFourier p Finset.univ f S)]

/-- **Friedgut's $p$-Biased Junta Theorem** (complete proof under standard Lean axioms engine). -/
theorem friedgut_pBiased_junta_aux.{u} {C ε : ℝ} (hC : 0 < C) (hε : 0 < ε) :
    ∃ K : ℕ, ∀ {X : Type u} [Fintype X] {p : ℝ}, 0 < p → p < 1 →
      ∀ (ℱ : Set (Finset X)),
        pBiasedTotalInf p ℱ ≤ C →
        ∃ (J : Finset X) (𝒢 : Set (Finset X)),
          J.card ≤ K ∧ FamilyDependsOnlyOn J 𝒢 ∧
          pBiasedMeasure p (symmDiff ℱ 𝒢) ≤ ε := by
  let δ : ℝ := min (1 / 4) (ε / (2 * C))
  have hδ0 : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδQuarter : δ ≤ 1 / 4 := min_le_left _ _
  have hδRatio : δ ≤ ε / (2 * C) := min_le_right _ _
  let ρ : ℝ := Real.sqrt δ / 2
  have hρ0 : 0 < ρ := div_pos (Real.sqrt_pos.mpr hδ0) zero_lt_two
  have hρSq : ρ ^ 2 = δ / 4 := by
    dsimp [ρ]; rw [div_pow, Real.sq_sqrt hδ0.le]; norm_num
  have hρ1 : ρ ≤ 1 := by
    have hSq1 : ρ ^ 2 ≤ 1 := by linarith
    nlinarith
  let M : ℕ := Nat.floor (8 * C / ε) + 1
  have hMPos : (0 : ℝ) < (M : ℝ) := by positivity
  have hMGt : 8 * C / ε < (M : ℝ) := by
    simpa [M, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (8 * C / ε)
  let θ : ℝ := ε * ρ ^ (2 * M) / (8 * C)
  have hθ0 : 0 < θ := div_pos (mul_pos hε (pow_pos hρ0 _)) (by positivity)
  let τ : ℝ := θ ^ 2
  have hτ0 : 0 < τ := pow_pos hθ0 2
  refine ⟨Nat.floor (C / τ), fun {X} _ {p} hp0 hp1 ℱ hInf ↦ ?_⟩
  classical
  have hpIcc : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp0.le, hp1.le⟩
  by_cases hSmallP : p * (1 - p) ≤ δ
  · have hVar : pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ) ≤ ε / 2 := by
      calc pBiasedMeasure p ℱ * (1 - pBiasedMeasure p ℱ)
          ≤ p * (1 - p) * pBiasedTotalInf p ℱ := variance_le_mul_totalInf hp0 hp1 ℱ
        _ ≤ δ * C := mul_le_mul hSmallP hInf (pBiasedTotalInf_nonneg hpIcc ℱ) hδ0.le
        _ ≤ (ε / (2 * C)) * C := mul_le_mul_of_nonneg_right hδRatio hC.le
        _ = ε / 2 := by field_simp [hC.ne']
    by_cases hHalf : pBiasedMeasure p ℱ ≤ 1 / 2
    · refine ⟨∅, ∅, Nat.zero_le _, familyDependsOnlyOn_empty ∅, ?_⟩
      rw [show symmDiff ℱ (∅ : Set (Finset X)) = ℱ by ext A; simp [Set.mem_symmDiff]]
      nlinarith [pBiasedMeasure_nonneg hpIcc ℱ]
    · push Not at hHalf
      refine ⟨∅, Set.univ, Nat.zero_le _, familyDependsOnlyOn_univ ∅, ?_⟩
      rw [show symmDiff ℱ (Set.univ : Set (Finset X)) = ℱᶜ by ext A; simp [Set.mem_symmDiff],
        pBiasedMeasure_compl]
      nlinarith [pBiasedMeasure_le_one hpIcc ℱ]
  · push Not at hSmallP
    have hρBound : ρ ^ 2 ≤ p * (1 - p) / 4 := by linarith
    let J : Finset X := Finset.univ.filter (fun x : X ↦ τ ≤ pBiasedCoordInf p x ℱ)
    have hJCard : J.card ≤ Nat.floor (C / τ) := by
      have hMul : (J.card : ℝ) * τ ≤ C := by
        calc (J.card : ℝ) * τ = ∑ _x ∈ J, τ := by simp
          _ ≤ ∑ x ∈ J, pBiasedCoordInf p x ℱ :=
              Finset.sum_le_sum fun x hx ↦ (Finset.mem_filter.mp hx).2
          _ ≤ ∑ x : X, pBiasedCoordInf p x ℱ :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ J)
                fun x _ _ ↦ pBiasedCoordInf_nonneg hpIcc x ℱ
          _ = pBiasedTotalInf p ℱ := (pBiasedTotalInf_def p ℱ).symm
          _ ≤ C := hInf
      exact Nat.le_floor ((le_div_iff₀ hτ0).mpr hMul)
    set f : Finset X → ℝ := fun A ↦ if A ∈ ℱ then (1 : ℝ) else 0
    have hSplit :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J),
            pBiasedFourier p Finset.univ f S ^ 2 =
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
              pBiasedFourier p Finset.univ f S ^ 2 +
            ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
              pBiasedFourier p Finset.univ f S ^ 2 := by
      rw [← Finset.sum_union]
      · congr 1; ext S; simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_univ, true_and]
        by_cases hSub : S ⊆ J <;> by_cases hCard : S.card ≤ M <;> simp [hSub, hCard]; omega
      · refine Finset.disjoint_left.mpr fun S h1 h2 ↦ ?_
        have hLe := (Finset.mem_filter.mp h1).2.2
        have hGt := (Finset.mem_filter.mp h2).2.2
        omega
    have hHigh :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
            pBiasedFourier p Finset.univ f S ^ 2 ≤ ε / 8 := by
      have hMulM : (M : ℝ) *
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
            pBiasedFourier p Finset.univ f S ^ 2 ≤ C := by
        rw [Finset.mul_sum]
        calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
                (M : ℝ) * pBiasedFourier p Finset.univ f S ^ 2
            ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ M < S.card),
                (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2 :=
              Finset.sum_le_sum fun S hS ↦ mul_le_mul_of_nonneg_right
                (Nat.cast_le.mpr (Finset.mem_filter.mp hS).2.2.le) (sq_nonneg _)
          _ ≤ ∑ S : Finset X, (S.card : ℝ) * pBiasedFourier p Finset.univ f S ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity
          _ = p * (1 - p) * pBiasedTotalInf p ℱ := sum_card_mul_fourier_sq_eq_totalInf hp0 hp1 ℱ
          _ ≤ 1 * C := mul_le_mul (by nlinarith) hInf (pBiasedTotalInf_nonneg hpIcc ℱ) zero_le_one
          _ = C := one_mul C
      have hDiv : C / (M : ℝ) ≤ ε / 8 := by
        rw [div_le_div_iff₀ hMPos (by norm_num : (0 : ℝ) < 8)]
        have hStep := (div_lt_iff₀ hε).mp hMGt
        linarith
      exact ((le_div_iff₀' hMPos).mpr hMulM).trans hDiv
    have hLow :
        ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
            pBiasedFourier p Finset.univ f S ^ 2 ≤ ε / 8 := by
      have hCover :
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
              pBiasedFourier p Finset.univ f S ^ 2 ≤
            ∑ x ∈ Jᶜ, ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
              pBiasedFourier p Finset.univ f S ^ 2 := by
        calc ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
                pBiasedFourier p Finset.univ f S ^ 2
            ≤ ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
                ∑ x ∈ Jᶜ, if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by
              refine Finset.sum_le_sum fun S hS ↦ ?_
              have hNotSub : ¬ S ⊆ J := (Finset.mem_filter.mp hS).2.1
              rw [Finset.not_subset] at hNotSub
              obtain ⟨x₀, hx₀S, hx₀J⟩ := hNotSub
              have hx₀Jc : x₀ ∈ Jᶜ := Finset.mem_compl.mpr hx₀J
              calc pBiasedFourier p Finset.univ f S ^ 2
                  = if x₀ ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := by simp [hx₀S]
                _ ≤ ∑ x ∈ Jᶜ, if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 :=
                    Finset.single_le_sum
                      (f := fun x : X ↦ if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0)
                      (fun x _ ↦ by split_ifs <;> positivity) hx₀Jc
          _ = ∑ x ∈ Jᶜ,
                ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ ¬ S ⊆ J ∧ S.card ≤ M),
                  if x ∈ S then pBiasedFourier p Finset.univ f S ^ 2 else 0 := Finset.sum_comm
          _ ≤ ∑ x ∈ Jᶜ,
                ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
                  pBiasedFourier p Finset.univ f S ^ 2 := by
              refine Finset.sum_le_sum fun x _ ↦ ?_
              rw [← Finset.sum_filter, Finset.filter_filter]
              refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ sq_nonneg _
              intro S hS
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hS ⊢
              exact ⟨hS.2, hS.1.2⟩
      have hEach : ∑ x ∈ Jᶜ,
          ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
            pBiasedFourier p Finset.univ f S ^ 2 ≤
          (θ / ρ ^ (2 * M)) * C := by
        calc ∑ x ∈ Jᶜ,
                ∑ S ∈ (Finset.univ : Finset (Finset X)).filter (fun S ↦ x ∈ S ∧ S.card ≤ M),
                  pBiasedFourier p Finset.univ f S ^ 2
            ≤ ∑ x ∈ Jᶜ, (θ / ρ ^ (2 * M)) * pBiasedCoordInf p x ℱ := by
              refine Finset.sum_le_sum fun x hx ↦ ?_
              have hxNotJ : x ∉ J := Finset.mem_compl.mp hx
              have hLt : pBiasedCoordInf p x ℱ < τ := by
                simpa [J] using hxNotJ
              exact sum_low_degree_coord_le hp0 hp1 hρ0 hρ1 hρBound hθ0 M x ℱ hLt.le
          _ = (θ / ρ ^ (2 * M)) * ∑ x ∈ Jᶜ, pBiasedCoordInf p x ℱ := (Finset.mul_sum _ _ _).symm
          _ ≤ (θ / ρ ^ (2 * M)) * pBiasedTotalInf p ℱ := by
              rw [pBiasedTotalInf_def]
              exact mul_le_mul_of_nonneg_left
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ Jᶜ)
                  fun x _ _ ↦ pBiasedCoordInf_nonneg hpIcc x ℱ) (by positivity)
          _ ≤ (θ / ρ ^ (2 * M)) * C := mul_le_mul_of_nonneg_left hInf (by positivity)
      have hThetaEq : (θ / ρ ^ (2 * M)) * C = ε / 8 := by
        have hρPowNe : ρ ^ (2 * M) ≠ 0 := (pow_pos hρ0 _).ne'
        dsimp [θ]
        field_simp [hρPowNe, hC.ne']
      exact (hCover.trans hEach).trans_eq hThetaEq
    have hRound := pBiasedMeasure_symmDiff_round_le hp0 hp1 J ℱ
    refine ⟨J, _, hJCard, hRound.1, ?_⟩
    linarith [hRound.2, hSplit, hHigh, hLow]

end BooleanFunction
