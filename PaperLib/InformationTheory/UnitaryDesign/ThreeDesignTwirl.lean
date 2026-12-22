module

public import PaperLib.InformationTheory.QuantumEntropy.Gibbs
public import PaperLib.InformationTheory.UnitaryDesign.HaarTwirl

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Matrix.PEquiv
import TauCeti.LinearAlgebra.Matrix.UnitaryGroup.Basic
import TauCeti.RepresentationTheory.Compact.Averaging
import TauCeti.Topology.Instances.Matrix

/-!
# Unitary Design-Order Monotonicity and Second- and Third-Order Haar Column Moments

Linearity and right-translation invariance of `k`-fold Haar and empirical tensor twirling on
finite-dimensional complex unitary groups `Matrix.unitaryGroup d ℂ`, monotonicity of finite
unitary `k`-designs in the design order `k`, and exact second- and third-order Haar and empirical
column-moment formulas under standard Lean axioms.

## Main declarations
* `Matrix.IsUnitaryDesign.mono`, `Matrix.IsUnitaryDesign.two_of_three`,
  `Matrix.IsUnitaryDesign.one_of_two`, `Matrix.IsUnitaryDesign.isUnitaryOneDesign`: design-order
  monotonicity `t ≤ k → IsUnitaryDesign k S → IsUnitaryDesign t S` over nonempty finite index sets.
* `Matrix.haarTensorTwirl_two_single_const`, `Matrix.haarTensorTwirl_three_single_const`,
  `Matrix.empiricalTensorTwirl_two_single_const_of_isUnitaryDesign`,
  `Matrix.empiricalTensorTwirl_three_single_const_of_isUnitaryDesign`: exact second- and
  third-order Haar and unitary-design column moments on `Matrix.unitaryGroup d ℂ`.

## References

* Mohsen Heidari, Wojciech Szpankowski, *New Bounds on Quantum Sample Complexity of Measurement
  Classes*, arXiv:2408.12683 (2024) (source licensed under CC BY 4.0).
-/

public section
noncomputable section

open MeasureTheory
open scoped Matrix Matrix.Norms.L2Operator ComplexOrder MatrixOrder

namespace Matrix

/-! ### 1. Linearity of `k`-fold twirling and unitary design-order monotonicity -/

section DesignHierarchy

private lemma bochner_integrable_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x ↦ ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private lemma bochner_integral_finset_sum {α ι E : Type*} [MeasurableSpace α]
    [NormedAddCommGroup E] [NormedSpace ℝ E] {μ : Measure α} (s : Finset ι)
    {f : ι → α → E} (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [integral_add (hf a (Finset.mem_insert_self a s))
          (bochner_integrable_finset_sum s fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)]

private def tensorApplyCLM {m : Type*} [Fintype m] [DecidableEq m] (i j : m) :
    Matrix m m ℂ →L[ℂ] ℂ :=
  LinearMap.mkContinuous
    { toFun := fun M ↦ M i j
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun M ↦ by
      change ‖M i j‖ ≤ 1 * ‖M‖
      rw [one_mul]
      exact norm_apply_le_l2_opNorm M i j

private lemma integral_matrix_entry {α m : Type*} [MeasurableSpace α] [Fintype m] [DecidableEq m]
    {μ : Measure α} {f : α → Matrix m m ℂ} (hf : Integrable f μ) (i j : m) :
    (∫ x, f x ∂μ) i j = ∫ x, f x i j ∂μ :=
  ((tensorApplyCLM i j).integral_comp_comm hf).symm

section EmpiricalTensorLinearity

variable {d : Type*} [Fintype d]

/-- The `k`-fold empirical twirl of the zero matrix is `0`. -/
@[simp]
theorem empiricalTensorTwirl_zero (S : Finset (Matrix d d ℂ)) (k : ℕ) :
    empiricalTensorTwirl S k (0 : Matrix (Fin k → d) (Fin k → d) ℂ) = 0 := by
  simp [empiricalTensorTwirl_def]

/-- The `k`-fold empirical twirl is additive in the input operator `O`. -/
theorem empiricalTensorTwirl_add (S : Finset (Matrix d d ℂ)) (k : ℕ)
    (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    empiricalTensorTwirl S k (O₁ + O₂) =
      empiricalTensorTwirl S k O₁ + empiricalTensorTwirl S k O₂ := by
  simp only [empiricalTensorTwirl_def, mul_add, add_mul, Finset.sum_add_distrib, smul_add]

/-- The `k`-fold empirical twirl is `ℂ`-homogeneous in the input operator `O`. -/
theorem empiricalTensorTwirl_smul (S : Finset (Matrix d d ℂ)) (k : ℕ) (c : ℂ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    empiricalTensorTwirl S k (c • O) = c • empiricalTensorTwirl S k O := by
  rw [empiricalTensorTwirl_def, empiricalTensorTwirl_def]
  simp only [mul_smul_comm, smul_mul_assoc, ← Finset.smul_sum]
  exact smul_comm _ _ _

end EmpiricalTensorLinearity

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- The `k`-fold Haar twirl of the zero matrix is `0`. -/
@[simp]
theorem haarTensorTwirl_zero (k : ℕ) :
    haarTensorTwirl k (0 : Matrix (Fin k → d) (Fin k → d) ℂ) = 0 := by
  simp [haarTensorTwirl_def]

private lemma piKronecker_unitary_mul_conjTranspose {k : ℕ} (V : Matrix d d ℂ)
    (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    piKronecker (fun _ : Fin k ↦ V) * (piKronecker (fun _ : Fin k ↦ V))ᴴ = 1 := by
  rw [piKronecker_conjTranspose, piKronecker_mul]
  have hVV : (fun _ : Fin k ↦ V * Vᴴ) = fun _ : Fin k ↦ (1 : Matrix d d ℂ) := by
    funext _
    rw [← star_eq_conjTranspose]
    exact Unitary.mul_star_self_of_mem hV
  rw [hVV, piKronecker_one]

/-- The `k`-fold Haar twirl fixes the identity matrix `1`. -/
@[simp]
theorem haarTensorTwirl_one (k : ℕ) :
    haarTensorTwirl k (1 : Matrix (Fin k → d) (Fin k → d) ℂ) = 1 := by
  rw [haarTensorTwirl_def]
  have hcongr : (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * 1 *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) = fun _ ↦ 1 := by
    funext U
    rw [Matrix.mul_one]
    exact piKronecker_unitary_mul_conjTranspose (U : Matrix d d ℂ) U.property
  rw [hcongr, integral_const]
  simp

/-- The `k`-fold Haar twirl is additive in the input operator `O`. -/
theorem haarTensorTwirl_add (k : ℕ) (O₁ O₂ : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k (O₁ + O₂) = haarTensorTwirl k O₁ + haarTensorTwirl k O₂ := by
  rw [haarTensorTwirl_def, haarTensorTwirl_def, haarTensorTwirl_def,
    ← integral_add (integrable_unitaryGroup_piKronecker_conj k O₁)
      (integrable_unitaryGroup_piKronecker_conj k O₂)]
  congr 1
  funext U
  simp [mul_add, add_mul]

/-- The `k`-fold Haar twirl is `ℂ`-homogeneous in the input operator `O`. -/
theorem haarTensorTwirl_smul (k : ℕ) (c : ℂ) (O : Matrix (Fin k → d) (Fin k → d) ℂ) :
    haarTensorTwirl k (c • O) = c • haarTensorTwirl k O := by
  rw [haarTensorTwirl_def, haarTensorTwirl_def, ← integral_smul]
  congr 1
  funext U
  rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Pre-conjugating the input operator `O` by `V^{\otimes k}` for any `V ∈ Matrix.unitaryGroup d ℂ`
leaves `haarTensorTwirl k O` invariant by right-translation invariance of Haar measure. -/
theorem haarTensorTwirl_unitary_piKronecker_conj (k : ℕ)
    (O : Matrix (Fin k → d) (Fin k → d) ℂ) {V : Matrix d d ℂ}
    (hV : V ∈ Matrix.unitaryGroup d ℂ) :
    haarTensorTwirl k
        (piKronecker (fun _ : Fin k ↦ V) * O * (piKronecker (fun _ : Fin k ↦ V))ᴴ) =
      haarTensorTwirl k O := by
  let Vg : Matrix.unitaryGroup d ℂ := ⟨V, hV⟩
  rw [haarTensorTwirl_def, haarTensorTwirl_def]
  have hfun : (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) *
        (piKronecker (fun _ : Fin k ↦ V) * O * (piKronecker (fun _ : Fin k ↦ V))ᴴ) *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) =
      fun U : Matrix.unitaryGroup d ℂ ↦
        piKronecker (fun _ : Fin k ↦ ((U * Vg : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)) * O *
          (piKronecker (fun _ : Fin k ↦ ((U * Vg : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ)))ᴴ := by
    funext U
    simp only [Vg, Submonoid.coe_mul, ← piKronecker_mul, piKronecker_conjTranspose,
      conjTranspose_mul, Matrix.mul_assoc]
  rw [hfun]
  exact integral_unitaryGroup_mul_right
    (fun U : Matrix.unitaryGroup d ℂ ↦
      piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)) * O *
        (piKronecker (fun _ : Fin k ↦ (U : Matrix d d ℂ)))ᴴ) Vg

private def padLastOne {t : ℕ} (O : Matrix (Fin t → d) (Fin t → d) ℂ) :
    Matrix (Fin (t + 1) → d) (Fin (t + 1) → d) ℂ :=
  Matrix.of fun σ τ ↦ if σ (Fin.last t) = τ (Fin.last t) then O (Fin.init σ) (Fin.init τ) else 0

private lemma sum_snoc_piKronecker_padLastOne {t : ℕ} (O : Matrix (Fin t → d) (Fin t → d) ℂ)
    {V : Matrix d d ℂ} (hV : V ∈ Matrix.unitaryGroup d ℂ) (α β : Fin t → d) :
    (∑ j : d,
      (piKronecker (fun _ : Fin (t + 1) ↦ V) * padLastOne O *
        (piKronecker (fun _ : Fin (t + 1) ↦ V))ᴴ) (Fin.snoc α j) (Fin.snoc β j)) =
      (Fintype.card d : ℂ) *
        (piKronecker (fun _ : Fin t ↦ V) * O * (piKronecker (fun _ : Fin t ↦ V))ᴴ) α β := by
  have hcol (x : d) : ∑ j : d, V j x * star (V j x) = 1 := by
    have h1 : (Vᴴ * V) x x = 1 := by
      have hVV : Vᴴ * V = 1 := by
        rw [← star_eq_conjTranspose]
        exact Unitary.star_mul_self_of_mem hV
      rw [hVV, one_apply_eq]
    rw [← h1, Matrix.mul_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  have hentry (j : d) :
      (piKronecker (fun _ : Fin (t + 1) ↦ V) * padLastOne O *
        (piKronecker (fun _ : Fin (t + 1) ↦ V))ᴴ) (Fin.snoc α j) (Fin.snoc β j) =
        (∑ x : d, V j x * star (V j x)) *
          (piKronecker (fun _ : Fin t ↦ V) * O * (piKronecker (fun _ : Fin t ↦ V))ᴴ) α β := by
    simp only [Matrix.mul_apply, piKronecker_conjTranspose, piKronecker_apply, conjTranspose_apply,
      padLastOne, Matrix.of_apply, Finset.sum_mul]
    rw [← (Fin.snocEquiv fun _ : Fin (t + 1) ↦ d).sum_comp]
    simp only [Fin.snocEquiv_apply]
    have hstep (p : d × (Fin t → d)) :
        (∑ τ : Fin (t + 1) → d,
            ((∏ i : Fin (t + 1), V ((Fin.snoc α j : Fin (t + 1) → d) i) (τ i)) *
              if τ (Fin.last t) = Fin.snoc (α := fun _ ↦ d) p.2 p.1 (Fin.last t) then
                O (Fin.init τ) (Fin.init (Fin.snoc (α := fun _ ↦ d) p.2 p.1)) else 0) *
              ∏ i : Fin (t + 1),
                star (V ((Fin.snoc β j : Fin (t + 1) → d) i)
                  (Fin.snoc (α := fun _ ↦ d) p.2 p.1 i))) =
          (V j p.1 * star (V j p.1)) *
            ∑ τ₀ : Fin t → d,
              (∏ i : Fin t, V (α i) (τ₀ i)) * O τ₀ p.2 *
                ∏ i : Fin t, star (V (β i) (p.2 i)) := by
      rw [← (Fin.snocEquiv fun _ : Fin (t + 1) ↦ d).sum_comp]
      simp only [Fin.snocEquiv_apply, Fin.snoc_last, Fin.init_snoc, Fin.prod_univ_castSucc,
        Fin.snoc_castSucc]
      rw [Fintype.sum_prod_type,
        Finset.sum_eq_single p.1 (fun y _ hy ↦ ?_) (fun hp ↦ False.elim (hp (Finset.mem_univ _))),
        Finset.mul_sum]
      · refine Finset.sum_congr rfl fun τ₀ _ ↦ ?_
        rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]
        ring
      · refine Finset.sum_eq_zero fun τ₀ _ ↦ ?_
        rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hy h)]
        ring
    refine (Finset.sum_congr rfl fun p _ ↦ hstep p).trans ?_
    rw [Fintype.sum_prod_type]
    simp only [← Finset.mul_sum, ← Finset.sum_mul]
  simp_rw [hentry]
  rw [← Finset.sum_mul, Finset.sum_comm]
  simp_rw [hcol]
  simp [Finset.sum_const]

private lemma isUnitaryDesign_of_succ [Nonempty d] {t : ℕ} {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign (t + 1) S) : IsUnitaryDesign t S := by
  rcases (isUnitaryDesign_def (t + 1) S).mp hS with ⟨hne, hU, htw⟩
  rw [isUnitaryDesign_def]
  refine ⟨hne, hU, fun O ↦ ?_⟩
  ext α β
  have hcard : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  apply mul_left_cancel₀ hcard
  have hemp :
      (∑ j : d, (empiricalTensorTwirl S (t + 1) (padLastOne O)) (Fin.snoc α j) (Fin.snoc β j)) =
        (Fintype.card d : ℂ) * (empiricalTensorTwirl S t O) α β := by
    simp only [empiricalTensorTwirl_def, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul,
      ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hV : ∀ V ∈ S,
        (∑ j : d,
          (piKronecker (fun _ : Fin (t + 1) ↦ V) * padLastOne O *
            (piKronecker (fun _ : Fin (t + 1) ↦ V))ᴴ) (Fin.snoc α j) (Fin.snoc β j)) =
          (Fintype.card d : ℂ) *
            (piKronecker (fun _ : Fin t ↦ V) * O * (piKronecker (fun _ : Fin t ↦ V))ᴴ) α β :=
      fun V hVS ↦ sum_snoc_piKronecker_padLastOne O (hU V hVS) α β
    rw [Finset.sum_congr rfl hV, ← Finset.mul_sum, mul_left_comm]
  have hhaar :
      (∑ j : d, (haarTensorTwirl (t + 1) (padLastOne O)) (Fin.snoc α j) (Fin.snoc β j)) =
        (Fintype.card d : ℂ) * (haarTensorTwirl t O) α β := by
    have hint1 (j : d) : Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
        (piKronecker (fun _ : Fin (t + 1) ↦ (U : Matrix d d ℂ)) * padLastOne O *
          (piKronecker (fun _ : Fin (t + 1) ↦ (U : Matrix d d ℂ)))ᴴ)
            (Fin.snoc α j) (Fin.snoc β j))
          (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
      TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
        ⟨_, (continuous_unitaryGroup_piKronecker_conj (t + 1) (padLastOne O)).matrix_elem
          (Fin.snoc α j) (Fin.snoc β j)⟩
    have hent1 (j : d) : (haarTensorTwirl (t + 1) (padLastOne O)) (Fin.snoc α j) (Fin.snoc β j) =
        ∫ U : Matrix.unitaryGroup d ℂ,
          (piKronecker (fun _ : Fin (t + 1) ↦ (U : Matrix d d ℂ)) * padLastOne O *
            (piKronecker (fun _ : Fin (t + 1) ↦ (U : Matrix d d ℂ)))ᴴ)
              (Fin.snoc α j) (Fin.snoc β j)
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
      rw [haarTensorTwirl_def]
      exact integral_matrix_entry
        (integrable_unitaryGroup_piKronecker_conj (t + 1) (padLastOne O)) _ _
    have hent0 : (haarTensorTwirl t O) α β =
        ∫ U : Matrix.unitaryGroup d ℂ,
          (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)) * O *
            (piKronecker (fun _ : Fin t ↦ (U : Matrix d d ℂ)))ᴴ) α β
          ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ) := by
      rw [haarTensorTwirl_def]
      exact integral_matrix_entry (integrable_unitaryGroup_piKronecker_conj t O) _ _
    rw [Finset.sum_congr rfl fun j _ ↦ hent1 j, hent0,
      ← bochner_integral_finset_sum Finset.univ fun j _ ↦ hint1 j, ← integral_const_mul]
    congr 1
    funext U
    exact sum_snoc_piKronecker_padLastOne O U.property α β
  rw [← hemp, ← hhaar, htw (padLastOne O)]

/-- **Design-order monotonicity:** over a nonempty finite index set `d`, if `t ≤ k` and `S` is a
unitary `k`-design, then `S` is also a unitary `t`-design. -/
theorem IsUnitaryDesign.mono [Nonempty d] {t k : ℕ} (htk : t ≤ k) {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign k S) : IsUnitaryDesign t S := by
  induction k, htk using Nat.le_induction generalizing S with
  | base => exact hS
  | succ _ _ ih => exact ih (isUnitaryDesign_of_succ hS)

/-- Over a nonempty finite index set `d`, every unitary `3`-design is a unitary `2`-design. -/
theorem IsUnitaryDesign.two_of_three [Nonempty d] {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 3 S) : IsUnitaryDesign 2 S :=
  hS.mono (by decide)

/-- Over a nonempty finite index set `d`, every unitary `2`-design is a unitary `1`-design
(`IsUnitaryDesign 1 S`). -/
theorem IsUnitaryDesign.one_of_two [Nonempty d] {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 2 S) : IsUnitaryDesign 1 S :=
  hS.mono (by decide)

/-- Over a nonempty finite index set `d`, every unitary `k`-design of order `1 ≤ k` is a direct
unitary `1`-design (`IsUnitaryOneDesign S`). -/
theorem IsUnitaryDesign.isUnitaryOneDesign [Nonempty d] {k : ℕ} (hk : 1 ≤ k)
    {S : Finset (Matrix d d ℂ)} (hS : IsUnitaryDesign k S) : IsUnitaryOneDesign S :=
  isUnitaryDesign_one_iff.mp (hS.mono hk)

end DesignHierarchy

/-! ### 2. Second- and third-order Haar column moments on `Matrix.unitaryGroup d ℂ` -/

section HaarColumnMoments

private lemma complex_I_pow_mul_neg_I_pow_ne_one {a b : ℕ} (ha : a ≤ 3) (hb : b ≤ 3)
    (hab : a ≠ b) : Complex.I ^ a * (-Complex.I) ^ b ≠ 1 := by
  interval_cases a <;> interval_cases b <;>
    simp_all [pow_three, Complex.ext_iff] <;> norm_num

private lemma inv_sqrt_two_sq_complex :
    ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
  have h2 : ((Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ)) = 2 := by
    norm_cast
    exact Real.mul_self_sqrt (by norm_num)
  rw [← mul_inv, h2]

private def bitWeight {k : ℕ} (σ : Fin k → Fin 2) : ℕ :=
  (Finset.univ.filter fun r : Fin k ↦ σ r = 1).card

private def canonBit2 (w : ℕ) : Fin 2 → Fin 2 :=
  if w = 0 then ![0, 0] else if w = 1 then ![0, 1] else ![1, 1]

private def sortPerm2 (σ : Fin 2 → Fin 2) : Equiv.Perm (Fin 2) :=
  if σ = ![1, 0] then Equiv.swap 0 1 else 1

private lemma comp_sortPerm2_eq_canonBit2 (σ : Fin 2 → Fin 2) :
    ∀ r : Fin 2, σ (sortPerm2 σ r) = canonBit2 (bitWeight σ) r := by
  revert σ
  decide

private def canonBit3 (w : ℕ) : Fin 3 → Fin 2 :=
  if w = 0 then ![0, 0, 0]
  else if w = 1 then ![0, 0, 1]
  else if w = 2 then ![0, 1, 1]
  else ![1, 1, 1]

private def sortPerm3 (σ : Fin 3 → Fin 2) : Equiv.Perm (Fin 3) :=
  if σ = ![0, 1, 0] then Equiv.swap 1 2
  else if σ = ![1, 0, 0] then Equiv.swap 0 2
  else if σ = ![1, 0, 1] then Equiv.swap 0 1
  else if σ = ![1, 1, 0] then Equiv.swap 0 2
  else 1

private lemma comp_sortPerm3_eq_canonBit3 (σ : Fin 3 → Fin 2) :
    ∀ r : Fin 3, σ (sortPerm3 σ r) = canonBit3 (bitWeight σ) r := by
  revert σ
  decide

private lemma card_perm_fin_three_fix (s : Fin 3) :
    (Finset.univ.filter fun τ : Equiv.Perm (Fin 3) ↦ τ s = s).card = 2 := by
  fin_cases s <;> decide

variable {d : Type*} [Fintype d] [DecidableEq d]

private def colMoment (k : ℕ) (j : d) (α β : Fin k → d) : ℂ :=
  ∫ U : Matrix.unitaryGroup d ℂ,
    (∏ r : Fin k, (U : Matrix d d ℂ) (α r) j) *
      (∏ r : Fin k, star ((U : Matrix d d ℂ) (β r) j))
      ∂TauCeti.haarProb (Matrix.unitaryGroup d ℂ)

private lemma continuous_colMoment_integrand (k : ℕ) (j : d) (α β : Fin k → d) :
    Continuous (fun U : Matrix.unitaryGroup d ℂ ↦
      (∏ r : Fin k, (U : Matrix d d ℂ) (α r) j) *
        (∏ r : Fin k, star ((U : Matrix d d ℂ) (β r) j))) :=
  (continuous_finsetProd _ fun r _ ↦ continuous_subtypeVal.matrix_elem (α r) j).mul
    (continuous_finsetProd _ fun r _ ↦
      (continuous_subtypeVal.matrix_elem (β r) j).star)

private lemma integrable_colMoment_integrand (k : ℕ) (j : d) (α β : Fin k → d) :
    Integrable (fun U : Matrix.unitaryGroup d ℂ ↦
      (∏ r : Fin k, (U : Matrix d d ℂ) (α r) j) *
        (∏ r : Fin k, star ((U : Matrix d d ℂ) (β r) j)))
        (TauCeti.haarProb (Matrix.unitaryGroup d ℂ)) :=
  TauCeti.integrable_continuousMap (Matrix.unitaryGroup d ℂ)
    ⟨_, continuous_colMoment_integrand k j α β⟩

private lemma piKronecker_single_const_conj_apply (M : Matrix d d ℂ) (k : ℕ) (j : d)
    (α β : Fin k → d) :
    (piKronecker (fun _ : Fin k ↦ M) *
        Matrix.single (fun _ : Fin k ↦ j) (fun _ : Fin k ↦ j) (1 : ℂ) *
        (piKronecker (fun _ : Fin k ↦ M))ᴴ) α β =
      (∏ r : Fin k, M (α r) j) * (∏ r : Fin k, star (M (β r) j)) := by
  let cj : Fin k → d := fun _ ↦ j
  simp only [Matrix.mul_apply, piKronecker_conjTranspose, piKronecker_apply, conjTranspose_apply]
  have hinner (σ : Fin k → d) :
      (∑ τ : Fin k → d, (∏ i : Fin k, M (α i) (τ i)) * Matrix.single cj cj (1 : ℂ) τ σ) =
        if σ = cj then ∏ i : Fin k, M (α i) j else 0 := by
    rw [Finset.sum_eq_single cj (fun τ _ hτ ↦ by simp [hτ.symm])
      (fun hcj ↦ False.elim (hcj (Finset.mem_univ _)))]
    simp only [Matrix.single_apply, true_and, eq_comm (a := cj)]
    split_ifs with hσ
    · subst hσ; simp [cj]
    · simp
  rw [Finset.sum_congr rfl fun σ _ ↦ by rw [hinner σ],
    Finset.sum_eq_single cj (fun σ _ hσ ↦ by simp [hσ])
      (fun hcj ↦ False.elim (hcj (Finset.mem_univ _))),
    ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl)]

private lemma haarTensorTwirl_single_const_eq_colMoment (k : ℕ) (j : d) (α β : Fin k → d) :
    haarTensorTwirl k (Matrix.single (fun _ : Fin k ↦ j) (fun _ : Fin k ↦ j) 1) α β =
      colMoment k j α β := by
  rw [haarTensorTwirl_def,
    integral_matrix_entry
      (integrable_unitaryGroup_piKronecker_conj k
        (Matrix.single (fun _ : Fin k ↦ j) (fun _ : Fin k ↦ j) 1)) α β,
    colMoment]
  congr 1
  funext U
  exact piKronecker_single_const_conj_apply (U : Matrix d d ℂ) k j α β

private lemma colMoment_perm_coords (k : ℕ) (j : d) (α β : Fin k → d)
    (π σ : Equiv.Perm (Fin k)) :
    colMoment k j (α ∘ π) (β ∘ σ) = colMoment k j α β := by
  simp only [colMoment, Function.comp_apply]
  congr 1
  funext U
  rw [Equiv.prod_comp π (fun r : Fin k ↦ (U : Matrix d d ℂ) (α r) j),
    Equiv.prod_comp σ (fun r : Fin k ↦ star ((U : Matrix d d ℂ) (β r) j))]

private lemma colMoment_perm_left (k : ℕ) (j : d) (α β : Fin k → d) (π : Equiv.Perm (Fin k)) :
    colMoment k j (α ∘ π) β = colMoment k j α β :=
  colMoment_perm_coords k j α β π 1

private lemma colMoment_perm_right (k : ℕ) (j : d) (α β : Fin k → d) (σ : Equiv.Perm (Fin k)) :
    colMoment k j α (β ∘ σ) = colMoment k j α β :=
  colMoment_perm_coords k j α β 1 σ

private lemma colMoment_perm_rows (k : ℕ) (j : d) (α β : Fin k → d) (τ : Equiv.Perm d) :
    colMoment k j (τ ∘ α) (τ ∘ β) = colMoment k j α β := by
  let P : Matrix.unitaryGroup d ℂ := ⟨τ.toPEquiv.toMatrix, permMatrix_mem_unitary τ⟩
  conv_rhs => rw [colMoment, ← integral_unitaryGroup_mul_left _ P]
  rw [colMoment]
  congr 1
  funext U
  have hPU (x : d) : ((P * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j =
      (U : Matrix d d ℂ) (τ x) j := by
    have hmul : ((P * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
        τ.toPEquiv.toMatrix * (U : Matrix d d ℂ) := rfl
    rw [hmul, PEquiv.toMatrix_toPEquiv_mul]
    simp
  simp_rw [hPU, Function.comp_apply]

private def phaseFourDiag (x : d) : Matrix d d ℂ :=
  diagonal fun y : d ↦ if y = x then Complex.I else 1

private lemma phaseFourDiag_mem_unitaryGroup (x : d) :
    phaseFourDiag x ∈ Matrix.unitaryGroup d ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose]
  have hct : (phaseFourDiag x)ᴴ = diagonal fun y : d ↦ if y = x then -Complex.I else 1 := by
    ext a b
    rcases eq_or_ne a b with rfl | hab
    · rcases eq_or_ne a x with hax | hax <;> simp [phaseFourDiag, hax]
    · simp [phaseFourDiag, diagonal_apply_ne _ hab, diagonal_apply_ne _ hab.symm]
  rw [hct, phaseFourDiag, diagonal_mul_diagonal]
  ext a b
  rcases eq_or_ne a b with rfl | hab
  · rcases eq_or_ne a x with hax | hax <;> simp [hax]
  · simp [diagonal_apply_ne _ hab, one_apply_ne hab]

private def idxCount {k : ℕ} (α : Fin k → d) (x : d) : ℕ :=
  (Finset.univ.filter fun r : Fin k ↦ α r = x).card

omit [Fintype d] in
private lemma prod_ite_eq_pow_idxCount {k : ℕ} (α : Fin k → d) (x : d) (ζ : ℂ) :
    (∏ r : Fin k, if α r = x then ζ else 1) = ζ ^ idxCount α x := by
  rw [← Finset.prod_filter, Finset.prod_const, idxCount]

private lemma colMoment_eq_zero_of_idxCount_ne {k : ℕ} (hk : k ≤ 3) (j : d) (α β : Fin k → d)
    {x : d} (hne : idxCount α x ≠ idxCount β x) :
    colMoment k j α β = 0 := by
  let D : Matrix.unitaryGroup d ℂ := ⟨phaseFourDiag x, phaseFourDiag_mem_unitaryGroup x⟩
  have hinv : colMoment k j α β =
      (Complex.I ^ idxCount α x * (-Complex.I) ^ idxCount β x) * colMoment k j α β := by
    conv_lhs => rw [colMoment, ← integral_unitaryGroup_mul_left _ D]
    conv_rhs => rw [colMoment, ← integral_const_mul]
    congr 1
    funext U
    have hDU (y : d) : ((D * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) y j =
        (if y = x then Complex.I else 1) * (U : Matrix d d ℂ) y j := by
      have hmul : ((D * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
          phaseFourDiag x * (U : Matrix d d ℂ) := rfl
      rw [hmul, phaseFourDiag, diagonal_mul]
    simp_rw [hDU, star_mul', Finset.prod_mul_distrib]
    have hstar (r : Fin k) :
        star (if β r = x then Complex.I else (1 : ℂ)) =
          if β r = x then -Complex.I else 1 := by
      rcases eq_or_ne (β r) x with hr | hr <;> simp [hr]
    simp_rw [hstar, prod_ite_eq_pow_idxCount]
    ring
  have ha : idxCount α x ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simpa using hk)
  have hb : idxCount β x ≤ 3 :=
    (Finset.card_filter_le _ _).trans (by simpa using hk)
  have hζ : Complex.I ^ idxCount α x * (-Complex.I) ^ idxCount β x ≠ 1 :=
    complex_I_pow_mul_neg_I_pow_ne_one ha hb hne
  have hsub : (1 - Complex.I ^ idxCount α x * (-Complex.I) ^ idxCount β x) * colMoment k j α β =
      0 := by linear_combination hinv
  exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hζ.symm)

private def hadamardGivens (x y : d) : Matrix d d ℂ :=
  Matrix.of fun a b ↦
    if a = x then if b = x ∨ b = y then (Real.sqrt 2 : ℂ)⁻¹ else 0
    else if a = y then
      if b = x then (Real.sqrt 2 : ℂ)⁻¹ else if b = y then -(Real.sqrt 2 : ℂ)⁻¹ else 0
    else if a = b then 1 else 0

omit [Fintype d] in
private lemma hadamardGivens_conjTranspose {x y : d} (hxy : x ≠ y) :
    (hadamardGivens x y)ᴴ = hadamardGivens x y := by
  ext a b
  simp only [conjTranspose_apply, hadamardGivens, Matrix.of_apply]
  rcases eq_or_ne a x with hax | hax <;> rcases eq_or_ne a y with hay | hay <;>
    rcases eq_or_ne b x with hbx | hbx <;> rcases eq_or_ne b y with hby | hby <;>
    rcases eq_or_ne a b with hab | hab <;>
    simp_all [eq_comm]

private lemma hadamardGivens_mul_first {x y : d} (hxy : x ≠ y) (M : Matrix d d ℂ) (j : d) :
    (hadamardGivens x y * M) x j = (Real.sqrt 2 : ℂ)⁻¹ * (M x j + M y j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add x y hxy fun z ⟨hzx, hzy⟩ ↦ by
    simp [hadamardGivens, hzx, hzy]]
  simp only [hadamardGivens, Matrix.of_apply, ↓reduceIte, true_or, or_true]
  ring

private lemma hadamardGivens_mul_second {x y : d} (hxy : x ≠ y) (M : Matrix d d ℂ) (j : d) :
    (hadamardGivens x y * M) y j = (Real.sqrt 2 : ℂ)⁻¹ * (M x j - M y j) := by
  rw [Matrix.mul_apply, Fintype.sum_eq_add x y hxy fun z ⟨hzx, hzy⟩ ↦ by
    simp [hadamardGivens, hxy.symm, hzx, hzy]]
  simp only [hadamardGivens, Matrix.of_apply, hxy.symm, ↓reduceIte]
  ring

private lemma hadamardGivens_mul_other {x y z : d} (hzx : z ≠ x) (hzy : z ≠ y)
    (M : Matrix d d ℂ) (j : d) :
    (hadamardGivens x y * M) z j = M z j := by
  rw [Matrix.mul_apply, Finset.sum_eq_single z
    (fun b _ hbz ↦ by simp [hadamardGivens, hzx, hzy, Ne.symm hbz])
    (fun hz ↦ False.elim (hz (Finset.mem_univ _)))]
  simp [hadamardGivens, hzx, hzy]

private lemma hadamardGivens_mem_unitaryGroup {x y : d} (hxy : x ≠ y) :
    hadamardGivens x y ∈ Matrix.unitaryGroup d ℂ := by
  rw [mem_unitaryGroup_iff, star_eq_conjTranspose, hadamardGivens_conjTranspose hxy]
  ext a c
  rcases eq_or_ne a x with hax | hax
  · rw [hax, hadamardGivens_mul_first hxy]
    rcases eq_or_ne c x with hcx | hcx
    · rw [hcx]
      simp only [hadamardGivens, Matrix.of_apply, hxy.symm, ↓reduceIte, true_or, one_apply_eq,
        ← two_mul, mul_left_comm, inv_sqrt_two_sq_complex]
      norm_num
    · rcases eq_or_ne c y with hcy | hcy
      · rw [hcy]
        simp only [hadamardGivens, Matrix.of_apply, hxy.symm, ↓reduceIte, or_true,
          one_apply_ne hxy]
        ring
      · simp only [hadamardGivens, Matrix.of_apply, hxy.symm, hcx, hcy, or_self, ↓reduceIte,
          one_apply_ne hcx.symm]
        ring
  · rcases eq_or_ne a y with hay | hay
    · rw [hay, hadamardGivens_mul_second hxy]
      rcases eq_or_ne c y with hcy | hcy
      · rw [hcy]
        simp only [hadamardGivens, Matrix.of_apply, hxy.symm, ↓reduceIte, or_true, one_apply_eq,
          sub_neg_eq_add, ← two_mul, mul_left_comm, inv_sqrt_two_sq_complex]
        norm_num
      · rcases eq_or_ne c x with hcx | hcx
        · rw [hcx]
          simp only [hadamardGivens, Matrix.of_apply, hxy.symm, ↓reduceIte, true_or,
            one_apply_ne hxy.symm]
          ring
        · simp only [hadamardGivens, Matrix.of_apply, hxy.symm, hcx, hcy, or_self, ↓reduceIte,
            one_apply_ne hcy.symm]
          ring
    · rw [hadamardGivens_mul_other hax hay]
      rcases eq_or_ne a c with hac | hac
      · rw [← hac]
        simp [hadamardGivens, hax, hay]
      · simp [hadamardGivens, hax, hay, hac, one_apply_ne hac]

private lemma sum_unitary_col_normSq {U : Matrix d d ℂ} (hU : U ∈ Matrix.unitaryGroup d ℂ)
    (j : d) : ∑ x : d, U x j * star (U x j) = 1 := by
  have h1 : (Uᴴ * U) j j = 1 := by
    have hUU : Uᴴ * U = 1 := by
      rw [← star_eq_conjTranspose]
      exact Unitary.star_mul_self_of_mem hU
    rw [hUU, one_apply_eq]
  rw [← h1, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun x _ ↦ mul_comm _ _

private lemma sum_snoc_colMoment_diag {t : ℕ} (j : d) (α : Fin t → d) :
    (∑ b : d, colMoment (t + 1) j (Fin.snoc α b) (Fin.snoc α b)) = colMoment t j α α := by
  simp_rw [colMoment]
  rw [← bochner_integral_finset_sum Finset.univ
    (fun b _ ↦ integrable_colMoment_integrand (t + 1) j (Fin.snoc α b) (Fin.snoc α b))]
  congr 1
  funext U
  simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last]
  have hmul (b : d) :
      ((∏ i : Fin t, (U : Matrix d d ℂ) (α i) j) * (U : Matrix d d ℂ) b j) *
          ((∏ i : Fin t, star ((U : Matrix d d ℂ) (α i) j)) * star ((U : Matrix d d ℂ) b j)) =
        ((∏ i : Fin t, (U : Matrix d d ℂ) (α i) j) *
            (∏ i : Fin t, star ((U : Matrix d d ℂ) (α i) j))) *
          ((U : Matrix d d ℂ) b j * star ((U : Matrix d d ℂ) b j)) := by ring
  simp_rw [hmul, ← Finset.mul_sum, sum_unitary_col_normSq U.property j, mul_one]

private lemma colMoment_diag_of_forall_eq (k : ℕ) (j x : d) (hall : ∀ y : d, y = x) :
    colMoment k j (fun _ ↦ x) (fun _ ↦ x) = 1 := by
  rw [colMoment]
  have hcongr : (fun U : Matrix.unitaryGroup d ℂ ↦
      (∏ _r : Fin k, (U : Matrix d d ℂ) x j) *
        (∏ _r : Fin k, star ((U : Matrix d d ℂ) x j))) = fun _ ↦ 1 := by
    funext U
    have hu : (U : Matrix d d ℂ) x j * star ((U : Matrix d d ℂ) x j) = 1 := by
      have hs := sum_unitary_col_normSq U.property j
      rwa [Finset.sum_eq_single x (fun y _ hyx ↦ False.elim (hyx (hall y)))
        (fun hx ↦ False.elim (hx (Finset.mem_univ x)))] at hs
    rw [Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      ← mul_pow, hu, one_pow]
  rw [hcongr, integral_const]
  simp

private lemma colMoment_hadamard_sum (k : ℕ) {j x y : d} (hxy : x ≠ y) :
    colMoment k j (fun _ ↦ x) (fun _ ↦ x) =
      (((2 : ℂ)⁻¹) ^ k) * ∑ σ : Fin k → Fin 2, ∑ τ : Fin k → Fin 2,
        colMoment k j (![x, y] ∘ σ) (![x, y] ∘ τ) := by
  let H : Matrix.unitaryGroup d ℂ := ⟨hadamardGivens x y, hadamardGivens_mem_unitaryGroup hxy⟩
  let f : Fin 2 → d := ![x, y]
  conv_lhs => rw [colMoment, ← integral_unitaryGroup_mul_left _ H]
  have hpt (U : Matrix.unitaryGroup d ℂ) :
      (∏ _r : Fin k, ((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j) *
        (∏ _r : Fin k, star (((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j)) =
        (((2 : ℂ)⁻¹) ^ k) * ∑ σ : Fin k → Fin 2, ∑ τ : Fin k → Fin 2,
          (∏ r : Fin k, (U : Matrix d d ℂ) ((f ∘ σ) r) j) *
            (∏ r : Fin k, star ((U : Matrix d d ℂ) ((f ∘ τ) r) j)) := by
    have hHU : ((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j =
        (Real.sqrt 2 : ℂ)⁻¹ * ∑ s : Fin 2, (U : Matrix d d ℂ) (f s) j := by
      have hmul : ((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) =
          hadamardGivens x y * (U : Matrix d d ℂ) := rfl
      rw [hmul, hadamardGivens_mul_first hxy (U : Matrix d d ℂ) j, Fin.sum_univ_two]
      rfl
    have hprod1 : (∏ _r : Fin k, ∑ s : Fin 2, (U : Matrix d d ℂ) (f s) j) =
        ∑ σ : Fin k → Fin 2, ∏ r : Fin k, (U : Matrix d d ℂ) (f (σ r)) j := by
      simpa using (Fintype.prod_sum fun (_ : Fin k) (s : Fin 2) ↦ (U : Matrix d d ℂ) (f s) j)
    have hprod2 : (∏ _r : Fin k, ∑ s : Fin 2, star ((U : Matrix d d ℂ) (f s) j)) =
        ∑ τ : Fin k → Fin 2, ∏ r : Fin k, star ((U : Matrix d d ℂ) (f (τ r)) j) := by
      simpa using
        (Fintype.prod_sum fun (_ : Fin k) (s : Fin 2) ↦ star ((U : Matrix d d ℂ) (f s) j))
    have hpow : ((Real.sqrt 2 : ℂ)⁻¹) ^ k * ((Real.sqrt 2 : ℂ)⁻¹) ^ k = ((2 : ℂ)⁻¹) ^ k := by
      rw [← mul_pow, inv_sqrt_two_sq_complex]
    have hlhs :
        (∏ _r : Fin k, ((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j) *
          (∏ _r : Fin k, star (((H * U : Matrix.unitaryGroup d ℂ) : Matrix d d ℂ) x j)) =
          (((Real.sqrt 2 : ℂ)⁻¹) ^ k * ((Real.sqrt 2 : ℂ)⁻¹) ^ k) *
            ((∏ _r : Fin k, ∑ s : Fin 2, (U : Matrix d d ℂ) (f s) j) *
              (∏ _r : Fin k, ∑ s : Fin 2, star ((U : Matrix d d ℂ) (f s) j))) := by
      simp only [hHU, star_mul', star_inv₀, Complex.star_def, Complex.conj_ofReal, map_sum,
        Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      ring
    rw [hlhs, hpow, hprod1, hprod2, Finset.sum_mul]
    simp only [Finset.mul_sum, Function.comp_apply]
  simp_rw [hpt]
  rw [integral_const_mul, bochner_integral_finset_sum _ fun σ _ ↦
    bochner_integrable_finset_sum _ fun τ _ ↦ integrable_colMoment_integrand k j (f ∘ σ) (f ∘ τ)]
  congr 1
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  rw [bochner_integral_finset_sum _ fun τ _ ↦ integrable_colMoment_integrand k j (f ∘ σ) (f ∘ τ)]
  rfl

omit [Fintype d] in
private lemma idxCount_twoPoint_snd {k : ℕ} {x y : d} (hxy : x ≠ y) (σ : Fin k → Fin 2) :
    idxCount (![x, y] ∘ σ) y = bitWeight σ := by
  simp only [idxCount, bitWeight, Function.comp_apply]
  congr 1
  ext r
  rcases Fin.exists_fin_two.mp ⟨σ r, rfl⟩ with hr | hr <;> simp [hr, hxy]

private lemma colMoment_one_diag (j x : d) :
    colMoment 1 j ![x] ![x] = ((Fintype.card d : ℂ))⁻¹ := by
  have hconst (y : d) : colMoment 1 j ![y] ![y] = colMoment 1 j ![x] ![x] := by
    have hτ := colMoment_perm_rows 1 j ![x] ![x] (Equiv.swap x y)
    have hcomp : (Equiv.swap x y ∘ ![x] : Fin 1 → d) = ![y] := by
      funext r; fin_cases r; simp
    rwa [hcomp] at hτ
  have hsum : (∑ y : d, colMoment 1 j ![y] ![y]) = 1 := by
    have hs := sum_snoc_colMoment_diag j (![] : Fin 0 → d)
    have hsnoc (y : d) : Fin.snoc (![] : Fin 0 → d) y = ![y] := by funext r; fin_cases r; rfl
    simp_rw [hsnoc] at hs
    rw [hs, colMoment]
    simp
  simp_rw [hconst] at hsum
  rw [Finset.sum_const, nsmul_eq_mul] at hsum
  exact eq_inv_of_mul_eq_one_right hsum

private lemma colMoment_two_diag_ratio {j x y : d} (hxy : x ≠ y) :
    colMoment 2 j ![x, x] ![x, x] = 2 * colMoment 2 j ![x, y] ![x, y] := by
  have hxx : (fun _ : Fin 2 ↦ x) = ![x, x] := by funext r; fin_cases r <;> rfl
  have hsum_eq := colMoment_hadamard_sum 2 (j := j) hxy
  rw [hxx] at hsum_eq
  let f : Fin 2 → d := ![x, y]
  have hcanon (σ : Fin 2 → Fin 2) :
      f ∘ σ = (f ∘ canonBit2 (bitWeight σ)) ∘ (sortPerm2 σ).symm := by
    funext r
    have h := comp_sortPerm2_eq_canonBit2 σ ((sortPerm2 σ).symm r)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h ⊢
    rw [h]
  have hterm (σ τ : Fin 2 → Fin 2) :
      colMoment 2 j (f ∘ σ) (f ∘ τ) =
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 2 then colMoment 2 j ![x, x] ![x, x]
           else colMoment 2 j ![x, y] ![x, y])
        else 0 := by
    split_ifs with hw h02
    · rw [hcanon σ, hcanon τ, hw, colMoment_perm_coords]
      rcases h02 with hw0 | hw2
      · rw [hw] at hw0
        have hc : f ∘ canonBit2 0 = ![x, x] := by funext r; fin_cases r <;> rfl
        rw [hw0, hc]
      · rw [hw] at hw2
        have hc : f ∘ canonBit2 2 = Equiv.swap x y ∘ ![x, x] := by
          funext r; fin_cases r <;> simp [f, canonBit2]
        rw [hw2, hc, colMoment_perm_rows]
    · rw [hcanon σ, hcanon τ, hw, colMoment_perm_coords]
      have hle : bitWeight τ ≤ 2 := (Finset.card_filter_le _ _).trans (by decide)
      have hw1 : bitWeight τ = 1 := by omega
      have hc : f ∘ canonBit2 1 = ![x, y] := by funext r; fin_cases r <;> rfl
      rw [hw1, hc]
    · refine colMoment_eq_zero_of_idxCount_ne (by decide) j (f ∘ σ) (f ∘ τ) (x := y) ?_
      rwa [idxCount_twoPoint_snd hxy σ, idxCount_twoPoint_snd hxy τ]
  change _ = ((2 : ℂ)⁻¹) ^ 2 * _ at hsum_eq
  have hsum_eq' : colMoment 2 j ![x, x] ![x, x] =
      ((2 : ℂ)⁻¹) ^ 2 * ∑ σ : Fin 2 → Fin 2, ∑ τ : Fin 2 → Fin 2,
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 2 then colMoment 2 j ![x, x] ![x, x]
           else colMoment 2 j ![x, y] ![x, y])
        else 0 := by
    conv_lhs => rw [hsum_eq]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ hterm σ τ
  have hcount_w_nat : ∀ σ : Fin 2 → Fin 2,
      (Finset.univ.filter fun τ : Fin 2 → Fin 2 ↦ bitWeight σ = bitWeight τ).card =
        if bitWeight σ = 0 ∨ bitWeight σ = 2 then 1 else 2 := by decide
  have hsum_inner (σ : Fin 2 → Fin 2) :
      (∑ τ : Fin 2 → Fin 2,
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 2 then colMoment 2 j ![x, x] ![x, x]
           else colMoment 2 j ![x, y] ![x, y])
        else 0) =
        if bitWeight σ = 0 ∨ bitWeight σ = 2 then colMoment 2 j ![x, x] ![x, x]
        else 2 * colMoment 2 j ![x, y] ![x, y] := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_w_nat σ]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsum_inner] at hsum_eq'
  have hc02 : (Finset.univ.filter fun σ : Fin 2 → Fin 2 ↦
      bitWeight σ = 0 ∨ bitWeight σ = 2).card = 2 := by decide
  have hc1 : (Finset.univ.filter fun σ : Fin 2 → Fin 2 ↦
      ¬(bitWeight σ = 0 ∨ bitWeight σ = 2)).card = 2 := by decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc02, hc1] at hsum_eq'
  push_cast at hsum_eq'
  linear_combination 2 * hsum_eq'

private lemma colMoment_two_diag_ne {j x y : d} (hxy : x ≠ y) :
    colMoment 2 j ![x, y] ![x, y] =
      1 / ((Fintype.card d : ℂ) * (Fintype.card d + 1)) := by
  have hsum := sum_snoc_colMoment_diag j ![x]
  have hsnoc (b : d) : Fin.snoc ![x] b = ![x, b] := by funext r; fin_cases r <;> rfl
  simp_rw [hsnoc] at hsum
  have hterm (b : d) :
      colMoment 2 j ![x, b] ![x, b] =
        colMoment 2 j ![x, y] ![x, y] +
          if b = x then colMoment 2 j ![x, y] ![x, y] else 0 := by
    rcases eq_or_ne b x with hbx | hbx
    · rw [hbx, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), colMoment_two_diag_ratio hxy]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbx h), add_zero]
      have hτ := colMoment_perm_rows 2 j ![x, y] ![x, y] (Equiv.swap y b)
      have hcomp : (Equiv.swap y b ∘ ![x, y] : Fin 2 → d) = ![x, b] := by
        funext r
        fin_cases r
        · exact Equiv.swap_apply_of_ne_of_ne hxy hbx.symm
        · exact Equiv.swap_apply_left y b
      rwa [hcomp] at hτ
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ x))),
    colMoment_one_diag j x] at hsum
  have hcard : (Fintype.card d : ℂ) ≠ 0 := by
    have : Nonempty d := ⟨j⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  field_simp [hcard, hcard1] at hsum ⊢
  linear_combination hsum

private lemma colMoment_two_diag_eq (j x : d) :
    colMoment 2 j ![x, x] ![x, x] =
      2 / ((Fintype.card d : ℂ) * (Fintype.card d + 1)) := by
  by_cases hex : ∃ y : d, x ≠ y
  · rcases hex with ⟨y, hxy⟩
    rw [colMoment_two_diag_ratio hxy, colMoment_two_diag_ne hxy]
    ring
  · push Not at hex
    have hcard : Fintype.card d = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ (hex y).symm⟩
    have hxx : (![x, x] : Fin 2 → d) = fun _ ↦ x := by funext r; fin_cases r <;> rfl
    rw [hxx, colMoment_diag_of_forall_eq 2 j x fun y ↦ (hex y).symm, hcard]
    norm_num

/-- **Second-order Haar column moment on `Matrix.unitaryGroup d ℂ`:** for every column index
`j : d` and `α, β : Fin 2 → d`, twirling the rank-one basis projector `|j, j⟩⟨j, j|` against
normalized Haar measure yields `(δ_{α₀,β₀} δ_{α₁,β₁} + δ_{α₀,β₁} δ_{α₁,β₀}) / (|d| (|d| + 1))`. -/
theorem haarTensorTwirl_two_single_const (j : d) (α β : Fin 2 → d) :
    haarTensorTwirl 2 (Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) 1) α β =
      ((if α 0 = β 0 ∧ α 1 = β 1 then (1 : ℂ) else 0) +
        (if α 0 = β 1 ∧ α 1 = β 0 then 1 else 0)) /
        ((Fintype.card d : ℂ) * (Fintype.card d + 1)) := by
  rw [haarTensorTwirl_single_const_eq_colMoment]
  have hα : α = ![α 0, α 1] := by funext r; fin_cases r <;> rfl
  by_cases h1 : α 0 = β 0 ∧ α 1 = β 1
  · rcases h1 with ⟨h00, h11⟩
    have hαβ : β = α := by funext r; fin_cases r <;> simp [h00, h11]
    rw [hαβ]
    by_cases hdiag : α 0 = α 1
    · have hconst : α = ![α 1, α 1] := by funext r; fin_cases r <;> simp [hdiag]
      conv_lhs => rw [hconst]
      rw [colMoment_two_diag_eq j (α 1)]
      simp [hdiag]
      ring
    · conv_lhs => rw [hα]
      rw [colMoment_two_diag_ne hdiag]
      simp [hdiag]
  · by_cases h2 : α 0 = β 1 ∧ α 1 = β 0
    · rcases h2 with ⟨h01, h10⟩
      have hdiag : α 0 ≠ α 1 := fun heq ↦ h1 ⟨by rw [heq, h10], by rw [← heq, h01]⟩
      have hswap : β = α ∘ Equiv.swap 0 1 := by funext r; fin_cases r <;> simp [h01, h10]
      rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
        ite_eq_left_iff.mpr fun h ↦ False.elim (h ⟨h01, h10⟩), zero_add, hswap,
        colMoment_perm_right]
      conv_lhs => rw [hα]
      exact colMoment_two_diag_ne hdiag
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (h1 h),
        ite_eq_right_iff.mpr fun h ↦ False.elim (h2 h), add_zero, zero_div]
      by_contra hne0
      have hcnt (z : d) : (if α 0 = z then 1 else 0) + (if α 1 = z then 1 else 0) =
          (if β 0 = z then 1 else 0) + (if β 1 = z then 1 else 0) := by
        have hz : idxCount α z = idxCount β z := by
          by_contra hcz
          exact hne0 (colMoment_eq_zero_of_idxCount_ne (by decide) j α β hcz)
        simpa only [idxCount, Finset.card_filter, Fin.sum_univ_two] using hz
      have hc0 := hcnt (α 0)
      have hc1 := hcnt (α 1)
      clear hcnt
      by_cases ha : α 0 = α 1
      · rw [ha] at h1 hc0
        simp only [↓reduceIte] at hc0
        split_ifs at hc0 with hb0 hb1
        · exact h1 ⟨hb0.symm, hb1.symm⟩
        all_goals omega
      · have ha' : α 1 ≠ α 0 := Ne.symm ha
        simp only [ha, ha', ↓reduceIte] at hc0 hc1
        split_ifs at hc0 hc1 with hb00 hb10 hb01 hb11
        all_goals first
          | omega
          | exact h1 ⟨‹β 0 = α 0›.symm, ‹β 1 = α 1›.symm⟩
          | exact h2 ⟨‹β 1 = α 0›.symm, ‹β 0 = α 1›.symm⟩
          | exact ha (‹β 0 = α 0›.symm.trans ‹β 0 = α 1›)
          | exact ha (‹β 1 = α 0›.symm.trans ‹β 1 = α 1›)

/-- Over any unitary `2`-design `S`, the empirical `2`-fold twirl of `|j, j⟩⟨j, j|` matches the
exact second-order Haar column formula. -/
theorem empiricalTensorTwirl_two_single_const_of_isUnitaryDesign {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 2 S) (j : d) (α β : Fin 2 → d) :
    empiricalTensorTwirl S 2 (Matrix.single (fun _ : Fin 2 ↦ j) (fun _ : Fin 2 ↦ j) 1) α β =
      ((if α 0 = β 0 ∧ α 1 = β 1 then (1 : ℂ) else 0) +
        (if α 0 = β 1 ∧ α 1 = β 0 then 1 else 0)) /
        ((Fintype.card d : ℂ) * (Fintype.card d + 1)) := by
  rw [((isUnitaryDesign_def 2 S).mp hS).2.2, haarTensorTwirl_two_single_const]

private lemma colMoment_three_diag_ratio_two {j x y : d} (hxy : x ≠ y) :
    colMoment 3 j ![x, x, x] ![x, x, x] = 3 * colMoment 3 j ![x, x, y] ![x, x, y] := by
  have hxxx : (fun _ : Fin 3 ↦ x) = ![x, x, x] := by funext r; fin_cases r <;> rfl
  have hsum_eq := colMoment_hadamard_sum 3 (j := j) hxy
  rw [hxxx] at hsum_eq
  let f : Fin 2 → d := ![x, y]
  have hcanon (σ : Fin 3 → Fin 2) :
      f ∘ σ = (f ∘ canonBit3 (bitWeight σ)) ∘ (sortPerm3 σ).symm := by
    funext r
    have h := comp_sortPerm3_eq_canonBit3 σ ((sortPerm3 σ).symm r)
    simp only [Function.comp_apply, Equiv.apply_symm_apply] at h ⊢
    rw [h]
  have hterm (σ τ : Fin 3 → Fin 2) :
      colMoment 3 j (f ∘ σ) (f ∘ τ) =
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 3 then colMoment 3 j ![x, x, x] ![x, x, x]
           else colMoment 3 j ![x, x, y] ![x, x, y])
        else 0 := by
    split_ifs with hw h03
    · rw [hcanon σ, hcanon τ, hw, colMoment_perm_coords]
      rcases h03 with hw0 | hw3
      · rw [hw] at hw0
        have hc : f ∘ canonBit3 0 = ![x, x, x] := by funext r; fin_cases r <;> rfl
        rw [hw0, hc]
      · rw [hw] at hw3
        have hc : f ∘ canonBit3 3 = Equiv.swap x y ∘ ![x, x, x] := by
          funext r; fin_cases r <;> simp [f, canonBit3]
        rw [hw3, hc, colMoment_perm_rows]
    · rw [hcanon σ, hcanon τ, hw, colMoment_perm_coords]
      have hle : bitWeight τ ≤ 3 := (Finset.card_filter_le _ _).trans (by decide)
      have hne03 : bitWeight τ = 1 ∨ bitWeight τ = 2 := by omega
      rcases hne03 with hw1 | hw2
      · have hc : f ∘ canonBit3 1 = ![x, x, y] := by funext r; fin_cases r <;> rfl
        rw [hw1, hc]
      · have hs02_0 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
        have hs02_1 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 := by decide
        have hs02_2 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
        have hc : f ∘ canonBit3 2 =
            (Equiv.swap x y ∘ ![x, x, y]) ∘ (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) := by
          funext r
          fin_cases r <;> simp [Function.comp_apply, hs02_0, hs02_1, hs02_2, f, canonBit3]
        rw [hw2, hc, colMoment_perm_coords, colMoment_perm_rows]
    · refine colMoment_eq_zero_of_idxCount_ne le_rfl j (f ∘ σ) (f ∘ τ) (x := y) ?_
      rwa [idxCount_twoPoint_snd hxy σ, idxCount_twoPoint_snd hxy τ]
  have hsum_eq' : colMoment 3 j ![x, x, x] ![x, x, x] =
      ((2 : ℂ)⁻¹) ^ 3 * ∑ σ : Fin 3 → Fin 2, ∑ τ : Fin 3 → Fin 2,
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 3 then colMoment 3 j ![x, x, x] ![x, x, x]
           else colMoment 3 j ![x, x, y] ![x, x, y])
        else 0 := by
    conv_lhs => rw [hsum_eq]
    congr 1
    exact Finset.sum_congr rfl fun σ _ ↦ Finset.sum_congr rfl fun τ _ ↦ hterm σ τ
  have hcount_w_nat : ∀ σ : Fin 3 → Fin 2,
      (Finset.univ.filter fun τ : Fin 3 → Fin 2 ↦ bitWeight σ = bitWeight τ).card =
        if bitWeight σ = 0 ∨ bitWeight σ = 3 then 1 else 3 := by decide
  have hsum_inner (σ : Fin 3 → Fin 2) :
      (∑ τ : Fin 3 → Fin 2,
        if bitWeight σ = bitWeight τ then
          (if bitWeight σ = 0 ∨ bitWeight σ = 3 then colMoment 3 j ![x, x, x] ![x, x, x]
           else colMoment 3 j ![x, x, y] ![x, x, y])
        else 0) =
        if bitWeight σ = 0 ∨ bitWeight σ = 3 then colMoment 3 j ![x, x, x] ![x, x, x]
        else 3 * colMoment 3 j ![x, x, y] ![x, x, y] := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, hcount_w_nat σ]
    split_ifs <;> push_cast <;> ring
  simp_rw [hsum_inner] at hsum_eq'
  have hc03 : (Finset.univ.filter fun σ : Fin 3 → Fin 2 ↦
      bitWeight σ = 0 ∨ bitWeight σ = 3).card = 2 := by decide
  have hc12 : (Finset.univ.filter fun σ : Fin 3 → Fin 2 ↦
      ¬(bitWeight σ = 0 ∨ bitWeight σ = 3)).card = 6 := by decide
  rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul,
    hc03, hc12] at hsum_eq'
  push_cast at hsum_eq'
  linear_combination (4 / 3 : ℂ) * hsum_eq'

private lemma colMoment_three_diag_two_one {j x y : d} (hxy : x ≠ y) :
    colMoment 3 j ![x, x, y] ![x, x, y] =
      2 / ((Fintype.card d : ℂ) * (Fintype.card d + 1) * (Fintype.card d + 2)) := by
  have hsum := sum_snoc_colMoment_diag j ![x, x]
  have hsnoc (b : d) : Fin.snoc ![x, x] b = ![x, x, b] := by funext r; fin_cases r <;> rfl
  simp_rw [hsnoc] at hsum
  have hterm (b : d) :
      colMoment 3 j ![x, x, b] ![x, x, b] =
        colMoment 3 j ![x, x, y] ![x, x, y] +
          if b = x then 2 * colMoment 3 j ![x, x, y] ![x, x, y] else 0 := by
    rcases eq_or_ne b x with hbx | hbx
    · rw [hbx, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
        colMoment_three_diag_ratio_two hxy]
      ring
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbx h), add_zero]
      have hτ := colMoment_perm_rows 3 j ![x, x, y] ![x, x, y] (Equiv.swap y b)
      have hcomp : (Equiv.swap y b ∘ ![x, x, y] : Fin 3 → d) = ![x, x, b] := by
        funext r
        fin_cases r
        · exact Equiv.swap_apply_of_ne_of_ne hxy hbx.symm
        · exact Equiv.swap_apply_of_ne_of_ne hxy hbx.symm
        · exact Equiv.swap_apply_left y b
      rwa [hcomp] at hτ
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    Finset.sum_ite_eq', ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ x))),
    colMoment_two_diag_eq j x] at hsum
  have hcard : (Fintype.card d : ℂ) ≠ 0 := by
    have : Nonempty d := ⟨j⟩
    exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  have hcard2 : ((Fintype.card d : ℂ) + 2) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d + 1)
  field_simp [hcard, hcard1, hcard2] at hsum ⊢
  linear_combination hsum

private lemma colMoment_three_diag_all_eq (j x : d) :
    colMoment 3 j ![x, x, x] ![x, x, x] =
      6 / ((Fintype.card d : ℂ) * (Fintype.card d + 1) * (Fintype.card d + 2)) := by
  by_cases hex : ∃ y : d, x ≠ y
  · rcases hex with ⟨y, hxy⟩
    rw [colMoment_three_diag_ratio_two hxy, colMoment_three_diag_two_one hxy]
    ring
  · push Not at hex
    have hcard : Fintype.card d = 1 := Fintype.card_eq_one_iff.mpr ⟨x, fun y ↦ (hex y).symm⟩
    have hxxx : (![x, x, x] : Fin 3 → d) = fun _ ↦ x := by funext r; fin_cases r <;> rfl
    rw [hxxx, colMoment_diag_of_forall_eq 3 j x fun y ↦ (hex y).symm, hcard]
    norm_num

private lemma colMoment_three_diag_distinct {j x y z : d} (hxy : x ≠ y) (hxz : x ≠ z)
    (hyz : y ≠ z) :
    colMoment 3 j ![x, y, z] ![x, y, z] =
      1 / ((Fintype.card d : ℂ) * (Fintype.card d + 1) * (Fintype.card d + 2)) := by
  have hsum := sum_snoc_colMoment_diag j ![x, y]
  have hsnoc (b : d) : Fin.snoc ![x, y] b = ![x, y, b] := by funext r; fin_cases r <;> rfl
  simp_rw [hsnoc] at hsum
  let diff := colMoment 3 j ![x, x, y] ![x, x, y] - colMoment 3 j ![x, y, z] ![x, y, z]
  have hterm (b : d) :
      colMoment 3 j ![x, y, b] ![x, y, b] =
        colMoment 3 j ![x, y, z] ![x, y, z] +
          (if b = x then diff else 0) + (if b = y then diff else 0) := by
    rcases eq_or_ne b x with hbx | hbx
    · rw [hbx, ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl),
        ite_eq_right_iff.mpr fun h ↦ False.elim (hxy h), add_zero]
      dsimp only [diff]
      have hc : (![x, x, y] ∘ (Equiv.swap 1 2 : Equiv.Perm (Fin 3))) = ![x, y, x] := by
        funext r; fin_cases r <;> rfl
      have hp := colMoment_perm_coords 3 j ![x, x, y] ![x, x, y] (Equiv.swap 1 2) (Equiv.swap 1 2)
      rw [hc] at hp
      linear_combination hp
    · rcases eq_or_ne b y with hby | hby
      · rw [hby, ite_eq_right_iff.mpr fun h ↦ False.elim (hxy.symm h),
          ite_eq_left_iff.mpr fun h ↦ False.elim (h rfl), add_zero]
        dsimp only [diff]
        have hs02_0 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 0 = 2 := by decide
        have hs02_1 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 1 = 1 := by decide
        have hs02_2 : (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) 2 = 0 := by decide
        have hc : ((Equiv.swap x y ∘ ![x, x, y]) ∘ (Equiv.swap 0 2 : Equiv.Perm (Fin 3))) =
            ![x, y, y] := by
          funext r
          fin_cases r <;> simp [Function.comp_apply, hs02_0, hs02_1, hs02_2]
        have hp : colMoment 3 j ![x, y, y] ![x, y, y] = colMoment 3 j ![x, x, y] ![x, x, y] := by
          rw [← hc, colMoment_perm_coords, colMoment_perm_rows]
        linear_combination hp
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hbx h),
          ite_eq_right_iff.mpr fun h ↦ False.elim (hby h), add_zero, add_zero]
        have hτ := colMoment_perm_rows 3 j ![x, y, z] ![x, y, z] (Equiv.swap z b)
        have hcomp : (Equiv.swap z b ∘ ![x, y, z] : Fin 3 → d) = ![x, y, b] := by
          funext r
          fin_cases r
          · exact Equiv.swap_apply_of_ne_of_ne hxz hbx.symm
          · exact Equiv.swap_apply_of_ne_of_ne hyz hby.symm
          · exact Equiv.swap_apply_left z b
        rwa [hcomp] at hτ
  rw [Finset.sum_congr rfl fun b _ ↦ hterm b] at hsum
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Finset.sum_ite_eq', Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ x))),
    ite_eq_left_iff.mpr (fun h ↦ False.elim (h (Finset.mem_univ y)))] at hsum
  dsimp only [diff] at hsum
  rw [colMoment_three_diag_two_one hxy, colMoment_two_diag_ne hxy] at hsum
  have hcard3 : 3 ≤ Fintype.card d := by
    have hsub : ({x, y, z} : Finset d).card ≤ Fintype.card d := Finset.card_le_univ _
    have hxyz : ({x, y, z} : Finset d).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
        Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]
    omega
  have hcard : (Fintype.card d : ℂ) ≠ 0 := by
    exact_mod_cast (by omega : Fintype.card d ≠ 0)
  have hcard1 : ((Fintype.card d : ℂ) + 1) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d)
  have hcard2 : ((Fintype.card d : ℂ) + 2) ≠ 0 := by
    exact_mod_cast Nat.succ_ne_zero (Fintype.card d + 1)
  have hcardm2 : ((Fintype.card d : ℂ) - 2) ≠ 0 := by
    intro h0
    have : (Fintype.card d : ℂ) = (2 : ℕ) := by linear_combination h0
    have : Fintype.card d = 2 := Nat.cast_injective this
    omega
  field_simp [hcard, hcard1, hcard2] at hsum ⊢
  apply mul_left_cancel₀ hcardm2
  linear_combination hsum

omit [Fintype d] in
private lemma exists_perm_fin_three_of_idxCount_eq {α β : Fin 3 → d}
    (hcnt : ∀ x : d, idxCount α x = idxCount β x) :
    ∃ π : Equiv.Perm (Fin 3), ∀ r : Fin 3, α r = β (π r) := by
  have hc0 : 0 < idxCount β (α 0) := by
    rw [← hcnt (α 0)]
    exact Finset.card_pos.mpr ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp hc0
  have hβr0 : β r0 = α 0 := (Finset.mem_filter.mp hr0).2
  let β' : Fin 3 → d := β ∘ Equiv.swap 0 r0
  have hβ'0 : β' 0 = α 0 := by simp [β', hβr0]
  have hcnt' (x : d) : idxCount α x = idxCount β' x := by
    rw [hcnt x]
    simp only [idxCount, β', Function.comp_apply]
    exact Finset.card_bij (fun r _ ↦ Equiv.swap 0 r0 r)
      (fun r hr ↦ by simpa using hr)
      (fun r₁ _ r₂ _ h ↦ (Equiv.swap 0 r0).injective h)
      (fun r hr ↦ ⟨Equiv.swap 0 r0 r, by simpa using hr, by simp⟩)
  have htail (x : d) :
      (if α 1 = x then 1 else 0) + (if α 2 = x then 1 else 0) =
        (if β' 1 = x then 1 else 0) + (if β' 2 = x then 1 else 0) := by
    have h := hcnt' x
    simp only [idxCount, Finset.card_filter, Fin.sum_univ_three, hβ'0] at h
    omega
  by_cases h1 : α 1 = β' 1
  · have h2 : α 2 = β' 2 := by
      have ht := htail (α 2)
      rw [h1] at ht
      by_cases ha12 : α 1 = α 2 <;> by_cases hb12 : β' 1 = α 2 <;>
        by_cases hb22 : β' 2 = α 2 <;> simp_all
    refine ⟨Equiv.swap 0 r0, fun r ↦ ?_⟩
    fin_cases r
    · exact hβ'0.symm
    · exact h1
    · exact h2
  · have h12 : α 1 = β' 2 := by
      have ht := htail (α 1)
      by_cases ha12 : α 2 = α 1 <;> by_cases hb11 : β' 1 = α 1 <;>
        by_cases hb21 : β' 2 = α 1 <;> simp_all
    have h21 : α 2 = β' 1 := by
      have ht := htail (β' 1)
      rw [h12] at ht
      by_cases hb12 : β' 2 = β' 1 <;> by_cases ha2 : α 2 = β' 1 <;> simp_all
    have hs12_0 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 0 = 0 := by decide
    have hs12_1 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 1 = 2 := by decide
    have hs12_2 : (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) 2 = 1 := by decide
    refine ⟨Equiv.swap 0 r0 * Equiv.swap 1 2, fun r ↦ ?_⟩
    fin_cases r
    · change α 0 = β ((Equiv.swap 0 r0) ((Equiv.swap 1 2) 0))
      rw [hs12_0]; exact hβ'0.symm
    · change α 1 = β ((Equiv.swap 0 r0) ((Equiv.swap 1 2) 1))
      rw [hs12_1]; exact h12
    · change α 2 = β ((Equiv.swap 0 r0) ((Equiv.swap 1 2) 2))
      rw [hs12_2]; exact h21

omit [Fintype d] in
private lemma perm_fin_three_self_count (α : Fin 3 → d) :
    (∑ τ : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = α (τ r) then (1 : ℂ) else 0) =
      if α 0 = α 1 ∧ α 1 = α 2 then 6
      else if α 0 = α 1 ∨ α 0 = α 2 ∨ α 1 = α 2 then 2
      else 1 := by
  by_cases hall : α 0 = α 1 ∧ α 1 = α 2
  · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
    rcases hall with ⟨h01, h12⟩
    have hconst (r : Fin 3) : α r = α 0 := by fin_cases r <;> simp [h01, ← h12]
    have htrue (τ : Equiv.Perm (Fin 3)) : ∀ r : Fin 3, α r = α (τ r) :=
      fun r ↦ by rw [hconst r, hconst (τ r)]
    have hsum :
        (∑ τ : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = α (τ r) then (1 : ℂ) else 0) =
          ∑ _τ : Equiv.Perm (Fin 3), (1 : ℂ) :=
      Finset.sum_congr rfl fun τ _ ↦ ite_eq_left_iff.mpr fun h ↦ False.elim (h (htrue τ))
    rw [hsum, Finset.sum_const]
    have hcard : Fintype.card (Equiv.Perm (Fin 3)) = 6 := by decide
    simp [hcard]
  · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]
    by_cases htwo : α 0 = α 1 ∨ α 0 = α 2 ∨ α 1 = α 2
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htwo)]
      have hsub : ∃ s : Fin 3, ∀ r₁ r₂ : Fin 3, r₁ ≠ s → r₂ ≠ s → α r₁ = α r₂ ∧ α r₁ ≠ α s := by
        rcases htwo with h01 | h02 | h12
        · refine ⟨2, fun r₁ r₂ hr1 hr2 ↦ ?_⟩
          have hne : α 0 ≠ α 2 := fun h02 ↦ hall ⟨h01, h01.symm.trans h02⟩
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all
        · refine ⟨1, fun r₁ r₂ hr1 hr2 ↦ ?_⟩
          have hne : α 0 ≠ α 1 := fun h01 ↦ hall ⟨h01, h01.symm.trans h02⟩
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all
        · refine ⟨0, fun r₁ r₂ hr1 hr2 ↦ ?_⟩
          have hne : α 1 ≠ α 0 := fun h10 ↦ hall ⟨h10.symm, h12⟩
          fin_cases r₁ <;> fin_cases r₂ <;> simp_all
      rcases hsub with ⟨s, hs⟩
      have hiff (τ : Equiv.Perm (Fin 3)) : (∀ r : Fin 3, α r = α (τ r)) ↔ τ s = s := by
        refine ⟨fun h ↦ ?_, fun hts r ↦ ?_⟩
        · by_contra hne
          exact (hs (τ s) (τ s) hne hne).2 (h s).symm
        · by_cases hrs : r = s
          · rw [hrs, hts]
          · have htrs : τ r ≠ s := fun htr ↦ hrs (τ.injective (htr.trans hts.symm))
            exact (hs r (τ r) hrs htrs).1
      simp_rw [hiff]
      rw [← Finset.sum_filter, Finset.sum_const, card_perm_fin_three_fix s]
      norm_num
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htwo h)]
      push Not at htwo
      rcases htwo with ⟨h01, h02, h12⟩
      have hinj : Function.Injective α := by
        intro r₁ r₂ h
        fin_cases r₁ <;> fin_cases r₂ <;> simp_all [Ne.symm h01, Ne.symm h02, Ne.symm h12]
      have hiff (τ : Equiv.Perm (Fin 3)) : (∀ r : Fin 3, α r = α (τ r)) ↔ τ = 1 :=
        ⟨fun h ↦ Equiv.ext fun r ↦ (hinj (h r)).symm, fun h r ↦ by simp [h]⟩
      simp_rw [hiff]
      simp

/-- **Third-order Haar column moment on `Matrix.unitaryGroup d ℂ`:** for every column index
`j : d` and `α, β : Fin 3 → d`, twirling `|j, j, j⟩⟨j, j, j|` against normalized Haar measure
equals `(∑ π ∈ S₃, ∏_{r=0}^2 δ_{α_r, β_{π(r)}}) / (|d| (|d| + 1) (|d| + 2))`. -/
theorem haarTensorTwirl_three_single_const (j : d) (α β : Fin 3 → d) :
    haarTensorTwirl 3 (Matrix.single (fun _ : Fin 3 ↦ j) (fun _ : Fin 3 ↦ j) 1) α β =
      (∑ π : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = β (π r) then (1 : ℂ) else 0) /
        ((Fintype.card d : ℂ) * (Fintype.card d + 1) * (Fintype.card d + 2)) := by
  rw [haarTensorTwirl_single_const_eq_colMoment]
  by_cases hex : ∃ π₀ : Equiv.Perm (Fin 3), ∀ r : Fin 3, α r = β (π₀ r)
  · rcases hex with ⟨π₀, hπ₀⟩
    have hαeq : α = β ∘ π₀ := funext hπ₀
    have hcol : colMoment 3 j α β = colMoment 3 j α α := by
      rw [hαeq, colMoment_perm_left 3 j β β π₀, colMoment_perm_coords 3 j β β π₀ π₀]
    have hnum :
        (∑ π : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = β (π r) then (1 : ℂ) else 0) =
          ∑ τ : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = α (τ r) then (1 : ℂ) else 0 := by
      refine (Fintype.sum_bijective (fun τ ↦ π₀ * τ)
        (Group.mulLeft_bijective π₀) _ _ fun τ ↦ ?_).symm
      have hiff : (∀ r : Fin 3, α r = α (τ r)) ↔ ∀ r : Fin 3, α r = β ((π₀ * τ) r) := by
        simp only [Equiv.Perm.mul_apply]
        exact ⟨fun h r ↦ (h r).trans (hπ₀ (τ r)), fun h r ↦ (h r).trans (hπ₀ (τ r)).symm⟩
      simp only [hiff]
    rw [hcol, hnum, perm_fin_three_self_count]
    have hα3 : α = ![α 0, α 1, α 2] := by funext r; fin_cases r <;> rfl
    by_cases hall : α 0 = α 1 ∧ α 1 = α 2
    · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h hall)]
      rcases hall with ⟨h01, h12⟩
      have hconst : α = ![α 0, α 0, α 0] := by
        funext r; fin_cases r <;> simp [h01.symm, ← h12]
      conv_lhs => rw [hconst]
      exact colMoment_three_diag_all_eq j (α 0)
    · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (hall h)]
      by_cases htwo : α 0 = α 1 ∨ α 0 = α 2 ∨ α 1 = α 2
      · rw [ite_eq_left_iff.mpr fun h ↦ False.elim (h htwo)]
        rcases htwo with h01 | h02 | h12
        · have hne : α 0 ≠ α 2 := fun h02 ↦ hall ⟨h01, h01.symm.trans h02⟩
          have hrew : α = ![α 0, α 0, α 2] := by funext r; fin_cases r <;> simp [h01.symm]
          conv_lhs => rw [hrew]
          exact colMoment_three_diag_two_one hne
        · have hne : α 0 ≠ α 1 := fun h01 ↦ hall ⟨h01, h01.symm.trans h02⟩
          have hrew : α = ![α 0, α 0, α 1] ∘ (Equiv.swap 1 2 : Equiv.Perm (Fin 3)) := by
            funext r
            fin_cases r
            · rfl
            · rfl
            · exact h02.symm
          conv_lhs => rw [hrew]
          rw [colMoment_perm_coords]
          exact colMoment_three_diag_two_one hne
        · have hne : α 1 ≠ α 0 := fun h10 ↦ hall ⟨h10.symm, h12⟩
          have hrew : α = ![α 1, α 1, α 0] ∘ (Equiv.swap 0 2 : Equiv.Perm (Fin 3)) := by
            funext r
            fin_cases r
            · rfl
            · rfl
            · exact h12.symm
          conv_lhs => rw [hrew]
          rw [colMoment_perm_coords]
          exact colMoment_three_diag_two_one hne
      · rw [ite_eq_right_iff.mpr fun h ↦ False.elim (htwo h)]
        push Not at htwo
        rcases htwo with ⟨h01, h02, h12⟩
        conv_lhs => rw [hα3]
        exact colMoment_three_diag_distinct h01 h02 h12
  · have hnum0 :
        (∑ π : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = β (π r) then (1 : ℂ) else 0) = 0 :=
      Finset.sum_eq_zero fun π _ ↦ ite_eq_right_iff.mpr fun h ↦ False.elim (hex ⟨π, h⟩)
    rw [hnum0, zero_div]
    by_contra hne0
    refine hex (exists_perm_fin_three_of_idxCount_eq fun x ↦ ?_)
    by_contra hcx
    exact hne0 (colMoment_eq_zero_of_idxCount_ne le_rfl j α β hcx)

/-- Over any unitary `3`-design `S`, the empirical `3`-fold twirl of `|j, j, j⟩⟨j, j, j|` matches
the exact third-order Haar column formula. -/
theorem empiricalTensorTwirl_three_single_const_of_isUnitaryDesign {S : Finset (Matrix d d ℂ)}
    (hS : IsUnitaryDesign 3 S) (j : d) (α β : Fin 3 → d) :
    empiricalTensorTwirl S 3 (Matrix.single (fun _ : Fin 3 ↦ j) (fun _ : Fin 3 ↦ j) 1) α β =
      (∑ π : Equiv.Perm (Fin 3), if ∀ r : Fin 3, α r = β (π r) then (1 : ℂ) else 0) /
        ((Fintype.card d : ℂ) * (Fintype.card d + 1) * (Fintype.card d + 2)) := by
  rw [((isUnitaryDesign_def 3 S).mp hS).2.2, haarTensorTwirl_three_single_const]

end HaarColumnMoments

end Matrix
