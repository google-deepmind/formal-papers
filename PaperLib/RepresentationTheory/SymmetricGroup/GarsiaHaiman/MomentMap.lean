/-
Copyright (c) 2026 Caius Folkerts. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Caius Folkerts
-/
module

/- Source paper attribution (adapted work):
Stephen Griffeth, The n! theorem via quaternionic rotation of Cherednik algebras,
https://arxiv.org/abs/2611.27113v2 (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/).
Adapted to the real regular representation and the bigraded character calculation.
-/

public import Mathlib.Combinatorics.Young.YoungDiagram
public import Mathlib.LinearAlgebra.Matrix.Permutation
import Mathlib.Algebra.Lie.Classical
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Algebra.Ring.Semiconj
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.LinearAlgebra.Eigenspace.Pi
import PaperLib.Analysis.DegenerateExponential
import TauCeti.LinearAlgebra.Matrix.ConjTranspose

/-!
# Balancing the orbit of a Young diagram

Place the cells of a Young diagram on a grid of spacing ε and take all
labellings. The two coordinate families are diagonal matrices on the regular
representation. We seek an equivariant change of basis making their total
self-commutator equal to minus the ordered transposition sum.

For ε positive, minimize the squared Frobenius norm of the error. A nonzero
equivariant intertwiner into a commuting tuple is invertible, since its columns
are nonzero eigenvectors of distinct joint weights. Thus we can normalize the
intertwiner to norm one and minimize on a compact set. Differentiating along
conjugation by the error shows that it commutes with the tuple. It is scalar
by equivariance and has trace zero.

The compactness estimate is uniform as ε tends to zero. Otherwise rescaling
would produce a norm-one commuting nilpotent tuple with zero moment, impossible
by the trace identity below. Falling factorial relations on the grid become
the required monomial relations in the limit.

Griffeth minimizes the norm of a tuple on a given irreducible Cherednik module.
Here we minimize a shifted moment on the orbit of a commuting tuple and recover
the Cherednik operators later.

## References

* S. Griffeth, *The $n!$ theorem via quaternionic rotation of Cherednik algebras*,
  arXiv:2611.27113v2, Lemmas 2.2–2.4, (2.4) and (3.1).
-/

public section

namespace PaperLib.GarsiaHaiman

open Matrix Equiv

noncomputable section

section Regular

variable {G : Type*} [Group G] [Fintype G] [DecidableEq G]

/-- Matrices of the left regular action in the group basis. -/
def regularMatrix : G →* Matrix G G ℝ :=
  (Matrix.permMatrixHom (R := ℝ)).comp (MulAction.toPermHom G G)

theorem regularMatrix_mulVec (σ : G) (v : G → ℝ) :
    regularMatrix σ *ᵥ v = fun τ ↦ v (σ⁻¹ * τ) := by
  rw [regularMatrix, MonoidHom.comp_apply, permMatrixHom_apply, permMatrix_mulVec]
  rfl

theorem regularMatrix_transpose (σ : G) :
    (regularMatrix σ)ᵀ = regularMatrix σ⁻¹ := by
  simp only [regularMatrix, MonoidHom.comp_apply, permMatrixHom_apply, map_inv,
    transpose_permMatrix, inv_inv]

/-- Transposition preserves an intertwining identity for a regular permutation matrix. -/
theorem regularMatrix_mul_transpose {σ : G} {A B : Matrix G G ℝ}
    (h : regularMatrix σ * A = B * regularMatrix σ) :
    regularMatrix σ * Aᵀ = Bᵀ * regularMatrix σ := by
  have hi : regularMatrix σ⁻¹ * B = A * regularMatrix σ⁻¹ :=
    (SemiconjBy.units_inv_symm_left
      (a := (regularMatrix (G := G)).toHomUnits σ) h).eq
  simpa only [transpose_mul, regularMatrix_transpose, inv_inv] using congrArg transpose hi.symm

/-- Summing all translations of a vector gives the constant vector of its sum. -/
theorem sum_regularMatrix_mulVec (v : G → ℝ) :
    (∑ σ : G, regularMatrix σ) *ᵥ v = (∑ σ, v σ) • (1 : G → ℝ) := by
  funext g
  simp only [sum_mulVec, Finset.sum_apply, regularMatrix_mulVec, Pi.smul_apply, Pi.one_apply,
    smul_eq_mul, mul_one]
  exact Equiv.sum_comp ((Equiv.inv G).trans (Equiv.mulRight g)) v

theorem trace_regularMatrix {σ : G} (h : σ ≠ 1) :
    (regularMatrix σ).trace = 0 := by
  rw [regularMatrix, MonoidHom.comp_apply, permMatrixHom_apply, trace_permutation]
  have he : Function.fixedPoints (((MulAction.toPermHom G G) σ)⁻¹ : Perm G) = ∅ := by
    ext τ
    change σ⁻¹ * τ = τ ↔ False
    simp [h]
  rw [he, Set.ncard_empty, Nat.cast_zero]

end Regular

section Moment

variable {d κ : Type*} [Fintype d] [Fintype κ]

private lemma trace_lie_mul (X Y Z : Matrix d d ℝ) :
    trace (⁅X, Y⁆ * Z) = trace (X * ⁅Y, Z⁆) := by
  rw [Ring.lie_def, Ring.lie_def, sub_mul, mul_sub, trace_sub, trace_sub,
    Matrix.mul_assoc, Matrix.mul_assoc Y, trace_mul_cycle' X Z Y]

/-- Exchange the two commuting entries in a product of commutators under the trace.
This is the specialization of Griffeth (2.4) in which one bracket vanishes. -/
theorem trace_commutator_mul_commutator {X Y U V : Matrix d d ℝ} (h : Commute Y V) :
    trace (⁅X, Y⁆ * ⁅U, V⁆) = trace (⁅X, V⁆ * ⁅U, Y⁆) := by
  classical
  let : LieRing (Matrix d d ℝ) := LieRing.ofAssociativeRing
  have hj := lie_jacobi Y U V
  rw [← lie_skew V Y, h.lie_eq, neg_zero, lie_zero, add_zero, ← lie_skew Y U, lie_neg,
    ← sub_eq_add_neg, sub_eq_zero] at hj
  rw [trace_lie_mul, trace_lie_mul X V, hj]

/-- Total self-commutator of a family of operators. -/
def moment (Z : κ → Matrix d d ℝ) : Matrix d d ℝ :=
  ∑ i, ⁅Z i, (Z i)ᵀ⁆

theorem moment_def (Z : κ → Matrix d d ℝ) :
    moment Z = ∑ i, ⁅Z i, (Z i)ᵀ⁆ := by rfl

theorem moment_transpose (Z : κ → Matrix d d ℝ) : (moment Z)ᵀ = moment Z := by
  simp only [moment, transpose_sum, lie_transpose, transpose_transpose]

/-- For commuting matrices the total squared norm of all mixed commutators
equals the squared norm of the total self-commutator. Compare Griffeth, Lemma 2.2. -/
theorem sum_sq_commutator (Z : κ → Matrix d d ℝ) (h : ∀ i j, Commute (Z i) (Z j)) :
    ∑ i, ∑ j, ((⁅Z i, (Z j)ᵀ⁆)ᵀ * ⁅Z i, (Z j)ᵀ⁆).trace =
      ((moment Z)ᵀ * moment Z).trace := by
  rw [moment_transpose]
  simp only [moment, Finset.sum_mul, Finset.mul_sum, trace_sum, lie_transpose, transpose_transpose]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact trace_commutator_mul_commutator (commute_transpose_iff.mpr (h i j))

/-- At moment zero the commutant is closed under transpose. -/
theorem commute_transpose_of_moment_eq_zero {Z : κ → Matrix d d ℝ}
    (hz : moment Z = 0) {T : Matrix d d ℝ}
    (ht : ∀ i, Commute T (Z i)) (i : κ) : Commute Tᵀ (Z i) := by
  have he (j : κ) :
      trace ((⁅Tᵀ, Z j⁆)ᴴ * ⁅Tᵀ, Z j⁆) = trace (⁅(Z j)ᵀ, Z j⁆ * ⁅Tᵀ, T⁆) := by
    rw [conjTranspose_eq_transpose_of_trivial, lie_transpose, transpose_transpose]
    exact trace_commutator_mul_commutator (ht j)
  have hs : ∑ j, trace ((⁅Tᵀ, Z j⁆)ᴴ * ⁅Tᵀ, Z j⁆) = 0 := by
    have hskew (l : κ) : ⁅(Z l)ᵀ, Z l⁆ = -⁅Z l, (Z l)ᵀ⁆ := by
      rw [Ring.lie_def, Ring.lie_def, neg_sub]
    simp_rw [he, ← trace_sum, ← Finset.sum_mul, hskew]
    rw [Finset.sum_neg_distrib, ← moment_def, hz, neg_zero, zero_mul, trace_zero]
  have hi := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦
    (posSemidef_conjTranspose_mul_self ⁅Tᵀ, Z j⁆).trace_nonneg).mp hs i (Finset.mem_univ _)
  exact commute_iff_lie_eq.mpr (trace_conjTranspose_mul_self_eq_zero_iff.mp hi)

end Moment

/-- Twice the transposition class sum in the left regular action. -/
def swapSum (ι : Type*) [Fintype ι] [DecidableEq ι] : Matrix (Perm ι) (Perm ι) ℝ :=
  ∑ i : ι, ∑ j : ι, if i = j then 0 else regularMatrix (swap i j)

theorem swapSum_def (ι : Type*) [Fintype ι] [DecidableEq ι] :
    swapSum ι = ∑ i : ι, ∑ j : ι, if i = j then 0 else regularMatrix (swap i j) := by rfl

open Filter Topology
open scoped Matrix.Norms.Frobenius

section Compactness

variable {d κ : Type*} [Fintype d] [Fintype κ]

private lemma frobenius_eq (X : Matrix d d ℝ) :
    (Xᵀ * X).trace = ‖X‖ ^ 2 := by
  rw [trace_mul_comm, ← conjTranspose_eq_transpose_of_trivial, ← frobenius_norm_sq_eq_trace]
  rfl

private lemma moment_smul (Z : κ → Matrix d d ℝ) (r : ℝ) :
    moment (r • Z) = r ^ 2 • moment Z := by
  simp only [moment_def, Ring.lie_def, Pi.smul_apply, transpose_smul, Matrix.smul_mul,
    Matrix.mul_smul, smul_sub, Finset.smul_sum, smul_smul, sq]

private lemma continuous_moment : Continuous (moment (d := d) (κ := κ)) := by
  simp only [funext moment_def, Ring.lie_def]
  fun_prop

variable [DecidableEq d]

/-- At moment zero a commuting nilpotent family must vanish. -/
private lemma eq_zero_of_moment_eq_zero {Z : κ → Matrix d d ℝ}
    (hc : ∀ i j, Commute (Z i) (Z j)) (hn : ∀ i, IsNilpotent (Z i)) (hm : moment Z = 0) :
    Z = 0 := by
  funext i
  have hcomm := commute_transpose_of_moment_eq_zero hm (hc i) i
  have htr := (isNilpotent_trace_of_isNilpotent (hcomm.isNilpotent_mul_left (hn i))).eq_zero
  rw [frobenius_eq] at htr
  simpa using htr

/-- The matrix falling factorial at scalar step ε. -/
private def falling (X : Matrix d d ℝ) (ε : ℝ) (n : ℕ) : Matrix d d ℝ :=
  degFallingFactorial X n (ε • 1)

private lemma falling_succ (X : Matrix d d ℝ) (ε : ℝ) (n : ℕ) :
    falling X ε (n + 1) = falling X ε n * (X - (ε * n) • 1) := by
  rw [falling, degFallingFactorial_succ_right, falling, Matrix.mul_smul, mul_one, mul_smul,
    Nat.cast_smul_eq_nsmul, nsmul_eq_mul, mul_one]

private lemma falling_zero (X : Matrix d d ℝ) (n : ℕ) :
    falling X 0 n = X ^ n := by simp [falling]

private lemma falling_smul (X : Matrix d d ℝ) (ε r : ℝ) (n : ℕ) :
    falling (r • X) (r * ε) n = r ^ n • falling X ε n := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling_succ, ih, mul_assoc r ε, ← smul_smul r (ε * n : ℝ), ← smul_sub,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, falling_succ, pow_succ]

private lemma continuous_falling {A : Type*} [TopologicalSpace A] {X : A → Matrix d d ℝ}
    {ε : A → ℝ} (hX : Continuous X) (hε : Continuous ε) (n : ℕ) :
    Continuous (fun t ↦ falling (X t) (ε t) n) := by
  induction n with
  | zero => simpa only [falling, degFallingFactorial_zero] using
      (continuous_const : Continuous fun _ : A ↦ (1 : Matrix d d ℝ))
  | succ n ih =>
    simp only [falling_succ]
    exact ih.mul (hX.sub ((hε.mul continuous_const).smul continuous_const))

private lemma falling_eigenvector {X : Matrix d d ℝ} {ε : ℝ} {m : ℕ} {v : d → ℝ}
    (hv : X *ᵥ v = (ε * m) • v) (n : ℕ) :
    falling X ε n *ᵥ v = (∏ k ∈ Finset.range n, (ε * m - ε * k)) • v := by
  induction n with
  | zero => simp [falling]
  | succ n ih =>
    rw [falling_succ, ← mulVec_mulVec, sub_mulVec, smul_mulVec, one_mulVec, hv, ← sub_smul,
      mulVec_smul, ih, smul_smul, Finset.prod_range_succ, mul_comm (ε * m - ε * n)]

private lemma falling_eigenvector_zero {X : Matrix d d ℝ} {ε : ℝ} {m n : ℕ} {v : d → ℝ}
    (hv : X *ᵥ v = (ε * m) • v) (h : m < n) :
    falling X ε n *ᵥ v = 0 := by
  rw [falling_eigenvector hv, Finset.prod_eq_zero (Finset.mem_range.mpr h) (sub_self _), zero_smul]

/-- The norm of the moment has bounded sublevel sets on the commuting tuples satisfying
the grid relations, uniformly in the spacing. At spacing zero the falling factorials
force nilpotence. A tuple of moment zero then cannot lie on the unit sphere. -/
private lemma bounded_of_moment (n : ℕ) (L : ℝ) :
    ∃ B : ℝ, ∀ (Z : κ → Matrix d d ℝ) (ε : ℝ), ε ∈ Set.Icc (0 : ℝ) 1 →
      (∀ i j, Commute (Z i) (Z j)) → (∀ i, falling (Z i) ε n = 0) →
      ‖moment Z‖ ≤ L → ‖Z‖ ≤ B := by
  let K : Set ((κ → Matrix d d ℝ) × ℝ) :=
    (Metric.sphere 0 1 ×ˢ Set.Icc 0 1) ∩
      {p | (∀ i j, Commute (p.1 i) (p.1 j)) ∧ ∀ i, falling (p.1 i) p.2 n = 0}
  have hK : IsCompact K := by
    refine ((isCompact_sphere _ _).prod isCompact_Icc).inter_right ?_
    simp only [Set.ofPred_and, Set.ofPred_forall, commute_iff_eq]
    exact .inter (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq
      (by fun_prop) (by fun_prop)) (isClosed_iInter fun _ ↦
        isClosed_eq (continuous_falling (by fun_prop) continuous_snd _) continuous_const)
  let f : ((κ → Matrix d d ℝ) × ℝ) → ℝ := fun p ↦ ‖moment p.1‖ + p.2
  have hf : Continuous f := (continuous_moment.comp continuous_fst).norm.add continuous_snd
  have hp : ∀ p ∈ K, 0 < f p := by
    rintro ⟨Z, ε⟩ ⟨⟨hs, he⟩, hc, hz⟩
    dsimp only [f]
    by_cases h : ε = 0
    · subst ε
      rw [add_zero, norm_pos_iff]
      intro hm
      have hZ : Z = 0 := eq_zero_of_moment_eq_zero hc (fun i ↦
        ⟨n, by simpa only [falling_zero] using hz i⟩) hm
      simp [hZ] at hs
    · exact add_pos_of_nonneg_of_pos (norm_nonneg _) (lt_of_le_of_ne he.1 (Ne.symm h))
  obtain ⟨c, hc, hbound⟩ := hK.exists_forall_le' hf.continuousOn hp
  refine ⟨max 1 ((L + 1) / c), fun Z ε he hcomm hz hm ↦ ?_⟩
  rcases le_total ‖Z‖ 1 with hZ | hZ
  · exact le_max_of_le_left hZ
  have hpos : 0 < ‖Z‖ := lt_of_lt_of_le zero_lt_one hZ
  have hi : ‖Z‖⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hZ
  have hk : (‖Z‖⁻¹ • Z, ‖Z‖⁻¹ * ε) ∈ K := by
    refine ⟨⟨?_, mul_nonneg (inv_nonneg.mpr hpos.le) he.1,
      (mul_le_of_le_one_left he.1 hi).trans he.2⟩, ?_, ?_⟩
    · simp [norm_smul, hpos.ne']
    · intro i j
      exact ((hcomm i j).smul_left ‖Z‖⁻¹).smul_right ‖Z‖⁻¹
    · intro i
      simp only [Pi.smul_apply, falling_smul, hz, smul_zero]
  have hb := hbound _ hk
  simp only [f, moment_smul, norm_smul, norm_mul, norm_inv, norm_norm, sq, mul_assoc] at hb
  apply le_max_of_le_right
  rw [le_div_iff₀' hc]
  calc
    c * ‖Z‖ ≤ (‖Z‖⁻¹ * (‖Z‖⁻¹ * ‖moment Z‖) + ‖Z‖⁻¹ * ε) * ‖Z‖ :=
      mul_le_mul_of_nonneg_right hb hpos.le
    _ = ‖Z‖⁻¹ * ‖moment Z‖ + ε := by
      rw [← mul_add, mul_comm _ ‖Z‖, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
    _ ≤ L + 1 := add_le_add ((mul_le_of_le_one_left (norm_nonneg _) hi).trans hm) he.2

end Compactness

section Derivative

variable {d κ : Type*} [Fintype d] [DecidableEq d]

private def vary (T : Matrix d d ℝ) (Z : κ → Matrix d d ℝ) (s : ℝ)
    (i : κ) : Matrix d d ℝ :=
  (1 + s • T) * Z i * Ring.inverse (1 + s • T)

private lemma vary_zero (T : Matrix d d ℝ) (Z : κ → Matrix d d ℝ) :
    vary T Z 0 = Z := by
  funext i
  simp [vary]

private lemma hasDerivAt_vary (T : Matrix d d ℝ) (Z : κ → Matrix d d ℝ) (i : κ) :
    HasDerivAt (fun s ↦ vary T Z s i) ⁅T, Z i⁆ 0 := by
  have ha : HasDerivAt (fun s : ℝ ↦ 1 + s • T) T 0 := by
    simpa only [one_smul] using!
      (((hasDerivAt_id' (0 : ℝ)).smul_const T).const_add (1 : Matrix d d ℝ))
  have hi : HasDerivAt (fun s : ℝ ↦ Ring.inverse (1 + s • T)) (-T) 0 := by
    simpa [Function.comp_def] using!
      (hasFDerivAt_ringInverse (𝕜 := ℝ) (1 : (Matrix d d ℝ)ˣ)).comp_hasDerivAt_of_eq 0 ha
        (by simp)
  simpa [vary, Ring.lie_def, sub_eq_add_neg] using! (ha.mul_const (Z i)).fun_mul hi

omit [DecidableEq d] [Fintype d] in
private lemma hasDerivAt_transpose [Finite d] {f : ℝ → Matrix d d ℝ} {a : Matrix d d ℝ}
    (h : HasDerivAt f a 0) : HasDerivAt (fun t ↦ (f t)ᵀ) aᵀ 0 := by
  let := Fintype.ofFinite d
  let L := (transposeLinearEquiv d d ℝ ℝ).toLinearMap.toContinuousLinearMap
  exact L.hasFDerivAt.comp_hasDerivAt (0 : ℝ) h

omit [DecidableEq d] in
private lemma hasDerivAt_trace {f : ℝ → Matrix d d ℝ} {a : Matrix d d ℝ}
    (h : HasDerivAt f a 0) : HasDerivAt (fun t ↦ (f t).trace) a.trace 0 :=
  (traceLinearMap d ℝ ℝ).toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 h

private lemma hasDerivAt_moment [Fintype κ] (T : Matrix d d ℝ) (Z : κ → Matrix d d ℝ) :
    HasDerivAt (fun s ↦ moment (vary T Z s))
      (∑ i, (⁅⁅T, Z i⁆, (Z i)ᵀ⁆ + ⁅Z i, ⁅T, Z i⁆ᵀ⁆)) 0 := by
  simp only [moment_def]
  refine HasDerivAt.fun_sum fun i _ ↦ ?_
  have h := hasDerivAt_vary T Z i
  have h' := hasDerivAt_transpose h
  convert (h.fun_mul h').sub (h'.fun_mul h) using 1
  simp only [vary_zero, Ring.lie_def]
  abel

private lemma trace_variation {T : Matrix d d ℝ} (ht : Tᵀ = T) (X : Matrix d d ℝ) :
    trace (T * (⁅⁅T, X⁆, Xᵀ⁆ + ⁅X, ⁅T, X⁆ᵀ⁆)) = 2 * ‖⁅T, X⁆‖ ^ 2 := by
  have he : trace (T * ⁅⁅T, X⁆, Xᵀ⁆) = trace (T * ⁅X, ⁅T, X⁆ᵀ⁆) := by
    rw [← trace_transpose (T * ⁅⁅T, X⁆, Xᵀ⁆), transpose_mul, ht, lie_transpose,
      transpose_transpose, trace_mul_comm]
  rw [mul_add, trace_add, he, ← trace_lie_mul, trace_mul_comm, frobenius_eq, two_mul]

private lemma derivative_sq_norm {f : ℝ → Matrix d d ℝ} {a : Matrix d d ℝ}
    (h : HasDerivAt f a 0) (ht : (f 0)ᵀ = f 0) :
    HasDerivAt (fun t ↦ ‖f t‖ ^ 2) (2 * trace (f 0 * a)) 0 := by
  simp only [← frobenius_eq]
  refine (hasDerivAt_trace ((hasDerivAt_transpose h).fun_mul h)).congr_deriv ?_
  rw [trace_add, ht, ← trace_transpose (aᵀ * f 0), transpose_mul, ht, transpose_transpose, two_mul]

/-- At a minimum of the squared residual, the residual commutes with the tuple.
Conjugating by `1 + s • T`, with `T` the residual at `s = 0`, gives derivative
four times the sum of squared commutator norms. -/
private lemma commute_of_minimal [Fintype κ] (Z : κ → Matrix d d ℝ)
    (C : Matrix d d ℝ) (hc : Cᵀ = C)
    (hm : IsLocalMin (fun s : ℝ ↦ ‖moment (vary (moment Z + C) Z s) + C‖ ^ 2) 0) :
    ∀ i, Commute (moment Z + C) (Z i) := by
  let T := moment Z + C
  have ht : Tᵀ = T := by rw [transpose_add, moment_transpose, hc]
  have h := hm.hasDerivAt_eq_zero (derivative_sq_norm ((hasDerivAt_moment T Z).add_const C)
    (by rw [vary_zero]; exact ht))
  rw [vary_zero, Finset.mul_sum, trace_sum] at h
  simp only [T, trace_variation (T := moment Z + C) ht, ← Finset.mul_sum, mul_eq_zero,
    OfNat.ofNat_ne_zero, false_or] at h
  intro i
  have hi := (Finset.sum_eq_zero_iff_of_nonneg
    (fun _ _ ↦ sq_nonneg _)).mp h i (Finset.mem_univ _)
  rw [commute_iff_lie_eq]
  simpa using hi

end Derivative

section Orbit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "G" => Perm ι
local notation "M" => Matrix (Perm ι) (Perm ι) ℝ

private lemma regular_mul_apply (σ : G) (A : M) (x y : G) :
    (regularMatrix σ * A) x y = A (σ⁻¹ * x) y :=
  congrFun (regularMatrix_mulVec σ (A.col y)) x

private lemma mul_regular_apply (A : M) (σ x y : G) :
    (A * regularMatrix σ) x y = A x (σ * y) :=
  congrFun (vecMul_permMatrix (((MulAction.toPermHom G G) σ)⁻¹) (v := A x)) y

private lemma column_ne_zero {g : M} (h : ∀ σ, Commute g (regularMatrix σ)) (hg : g ≠ 0)
    (i : G) : g.col i ≠ 0 := by
  intro hi
  apply hg
  ext x y
  have he := congr($(h (y * i⁻¹)) x i)
  rw [mul_regular_apply, regular_mul_apply, inv_mul_cancel_right] at he
  exact he.trans (congrFun hi _)

private def weights (c : ι ⊕ ι → ℕ) (ε : ℝ) (σ : G) (i : ι ⊕ ι) : ℝ :=
  ε * c (sumCongr (σ⁻¹) (σ⁻¹) i)

private def grid (c : ι ⊕ ι → ℕ) (ε : ℝ) (i : ι ⊕ ι) : M :=
  diagonal (fun σ ↦ weights c ε σ i)

private lemma grid_equivariant (c : ι ⊕ ι → ℕ) (ε : ℝ) (σ : G) (i : ι ⊕ ι) :
    regularMatrix σ * grid c ε i = grid c ε (sumCongr σ σ i) * regularMatrix σ := by
  ext x y
  rw [regular_mul_apply, mul_regular_apply]
  simp only [grid, diagonal_apply, inv_mul_eq_iff_eq_mul]
  split_ifs with h
  · subst x
    cases i <;> simp [weights]
  · rfl

omit [Fintype ι] [DecidableEq ι] in
private lemma weights_injective {c : ι ⊕ ι → ℕ} {ε : ℝ} (he : ε ≠ 0)
    (hc : Function.Injective (fun i ↦ (c (.inl i), c (.inr i)))) :
    Function.Injective (weights c ε) := by
  intro σ τ h
  refine inv_injective (Perm.ext fun i ↦ hc (Prod.ext ?_ ?_))
  · simpa [weights, he] using congrFun h (.inl i)
  · simpa [weights, he] using congrFun h (.inr i)

/-- A regular-equivariant intertwiner from the grid orbit. -/
private def IsGridIntertwiner (D Z : ι ⊕ ι → M) (g : M) : Prop :=
  (∀ σ, Commute g (regularMatrix σ)) ∧ ∀ i, SemiconjBy g (D i) (Z i)

private lemma IsGridIntertwiner.column_eigen {c : ι ⊕ ι → ℕ} {ε : ℝ} {Z : ι ⊕ ι → M}
    {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (i : ι ⊕ ι) (σ : G) :
    Z i *ᵥ g.col σ = weights c ε σ i • g.col σ := by
  rw [← col_mul_eq_mulVec_col, ← (h.2 i).eq]
  ext j
  simp [grid, mul_diagonal, mul_comm]

open Module.End in
/-- The nonzero columns have distinct simultaneous weights. -/
private lemma IsGridIntertwiner.isUnit {c : ι ⊕ ι → ℕ} {ε : ℝ}
    {Z : ι ⊕ ι → M} {g : M} (h : IsGridIntertwiner (grid c ε) Z g)
    (hg : g ≠ 0) (hw : Function.Injective (weights c ε))
    (hc : ∀ i j, Commute (Z i) (Z j)) : IsUnit g := by
  rw [← linearIndependent_col_iff_isUnit]
  let f i := (Z i).toLin'
  have hind := independent_iInf_maxGenEigenspace_of_forall_mapsTo f
    (fun i j ↦ mapsTo_maxGenEigenspace_of_comm ((hc j i).map Matrix.toLinAlgEquiv'))
  refine (hind.comp hw).linearIndependent _ ?_ (column_ne_zero h.1 hg)
  intro σ
  refine (Submodule.mem_iInf _).mpr fun i ↦ eigenspace_le_maxGenEigenspace ?_
  exact mem_eigenspace_iff.mpr (h.column_eigen i σ)

private lemma IsGridIntertwiner.equivariant {c : ι ⊕ ι → ℕ} {ε : ℝ} {Z : ι ⊕ ι → M}
    {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (hg : IsUnit g) (σ : G) (i : ι ⊕ ι) :
    regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ := by
  apply hg.mul_right_cancel
  rw [← (SemiconjBy.mul_right (h.1 σ) (h.2 i)).eq, grid_equivariant]
  exact ((h.2 _).mul_right (h.1 σ)).eq

private lemma IsGridIntertwiner.commute {c : ι ⊕ ι → ℕ} {ε : ℝ} {Z : ι ⊕ ι → M}
    {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (hg : IsUnit g) (i j : ι ⊕ ι) :
    Commute (Z i) (Z j) := by
  have hd : grid c ε i * grid c ε j = grid c ε j * grid c ε i := by
    simp only [grid, diagonal_mul_diagonal, mul_comm]
  apply hg.mul_right_cancel
  rw [← ((h.2 i).mul_right (h.2 j)).eq, hd, ((h.2 j).mul_right (h.2 i)).eq]

private lemma grid_central {c : ι ⊕ ι → ℕ} {ε : ℝ}
    (hw : Function.Injective (weights c ε)) (T : M) (ht : T.trace = 0)
    (hr : ∀ σ, Commute T (regularMatrix σ)) (hd : ∀ i, Commute T (grid c ε i)) : T = 0 := by
  have hdiag (x : G) : T x x = T 1 1 := by
    have hh := congr($(hr x) x 1)
    rwa [mul_regular_apply, regular_mul_apply, mul_one, inv_mul_cancel] at hh
  have hzero : T 1 1 = 0 := by
    simpa [Matrix.trace, Matrix.diag_apply, hdiag, nsmul_eq_mul] using ht
  ext x y
  by_cases h : x = y
  · subst y
    exact (hdiag x).trans hzero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp (hw.ne h)
  have he := congr($(hd i) x y)
  rw [grid, mul_diagonal, diagonal_mul, mul_comm (T x y)] at he
  exact (mul_eq_mul_right_iff.mp he).resolve_left (Ne.symm hi)

private lemma IsGridIntertwiner.central {c : ι ⊕ ι → ℕ} {ε : ℝ} {Z : ι ⊕ ι → M}
    {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (hg : IsUnit g)
    (hw : Function.Injective (weights c ε)) (T : M) (ht : T.trace = 0)
    (hr : ∀ σ, Commute T (regularMatrix σ)) (hz : ∀ i, Commute T (Z i)) : T = 0 := by
  obtain ⟨u, rfl⟩ := hg
  have hc {A B : M} (hs : SemiconjBy (u : M) A B) (htb : Commute T B) :
      Commute ((↑u⁻¹ : M) * T * (u : M)) A :=
    (hs.units_inv_symm_left.mul_left htb).mul_left hs
  have ha := grid_central hw _ ((trace_units_conj' u T).trans ht)
    (fun σ ↦ hc (h.1 σ) (hr σ)) (fun i ↦ hc (h.2 i) (hz i))
  apply u.isUnit.mul_right_cancel
  apply u⁻¹.isUnit.mul_left_cancel
  rw [← Matrix.mul_assoc, ha, zero_mul, mul_zero]

private lemma IsGridIntertwiner.annihilate {c : ι ⊕ ι → ℕ} {ε : ℝ} {Z : ι ⊕ ι → M}
    {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (hg : IsUnit g) (n : ℕ)
    (hc : ∀ i, c i < n) (i : ι ⊕ ι) : falling (Z i) ε n = 0 := by
  apply hg.mul_right_cancel
  rw [zero_mul]
  refine Matrix.ext_col fun σ ↦ ?_
  rw [col_mul_eq_mulVec_col]
  exact falling_eigenvector_zero (h.column_eigen i σ) (hc _)

private lemma IsGridIntertwiner.outside {μ : YoungDiagram} {c : ι ⊕ ι → ℕ} {ε : ℝ}
    {Z : ι ⊕ ι → M} {g : M} (h : IsGridIntertwiner (grid c ε) Z g) (hg : IsUnit g)
    (hc : ∀ i, (c (.inl i), c (.inr i)) ∈ μ) (i : ι) (a b : ℕ) (hab : (a, b) ∉ μ) :
    falling (Z (.inl i)) ε a * falling (Z (.inr i)) ε b = 0 := by
  apply hg.mul_right_cancel
  rw [zero_mul]
  refine Matrix.ext_col fun σ ↦ ?_
  rw [col_mul_eq_mulVec_col, ← mulVec_mulVec]
  by_cases hlt : c (.inl (σ⁻¹ i)) < a
  · rw [falling_eigenvector (h.column_eigen (.inr i) σ), mulVec_smul,
      falling_eigenvector_zero (h.column_eigen (.inl i) σ) hlt, smul_zero]
    rfl
  · have hb : c (.inr (σ⁻¹ i)) < b := by
      by_contra! hle
      exact hab (μ.isLowerSet ⟨le_of_not_gt hlt, hle⟩ (hc _))
    rw [falling_eigenvector_zero (h.column_eigen (.inr i) σ) hb, mulVec_zero]
    rfl

private lemma moment_grid (c : ι ⊕ ι → ℕ) (ε : ℝ) : moment (grid c ε) = 0 := by
  simp [moment_def, grid, Ring.lie_def]

private lemma moment_commutes {Z : ι ⊕ ι → M}
    (h : ∀ (σ : G) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ)
    (σ : G) : Commute (moment Z) (regularMatrix σ) := by
  symm
  rw [commute_iff_eq, moment_def, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv (sumCongr σ σ) _ _ fun i ↦ ?_
  have ht := regularMatrix_mul_transpose (h σ i)
  exact SemiconjBy.sub_right (SemiconjBy.mul_right (h σ i) ht)
    (SemiconjBy.mul_right ht (h σ i))

private lemma swapSum_commutes (σ : G) : Commute (swapSum ι) (regularMatrix σ) := by
  symm
  rw [commute_iff_eq, swapSum_def, Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv σ _ _ fun i ↦ ?_
  rw [Finset.mul_sum, Finset.sum_mul]
  refine Fintype.sum_equiv σ _ _ fun j ↦ ?_
  by_cases he : i = j
  · simp [he]
  · simp only [he, σ.injective.eq_iff, ite_false, ← map_mul, mul_swap_eq_swap_mul]

private lemma swapSum_transpose : (swapSum ι)ᵀ = swapSum ι := by
  simp only [swapSum_def, transpose_sum, apply_ite Matrix.transpose, transpose_zero,
    regularMatrix_transpose, swap_inv]

private lemma trace_residual (Z : ι ⊕ ι → M) : trace (moment Z + swapSum ι) = 0 := by
  rw [trace_add, moment_def, swapSum_def, trace_sum, trace_sum]
  simp only [LieAlgebra.matrix_trace_commutator_zero, Finset.sum_const_zero, zero_add]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [trace_sum]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  split
  · exact trace_zero _ _
  · exact trace_regularMatrix (fun h ↦ ‹i ≠ j› (swap_eq_refl_iff.mp h))

private lemma IsGridIntertwiner.smul {D Z : ι ⊕ ι → M} {g : M}
    (h : IsGridIntertwiner D Z g) (r : ℝ) :
    IsGridIntertwiner D Z (r • g) :=
  ⟨fun σ ↦ (h.1 σ).smul_left r, fun i ↦ (h.2 i).smul_left r⟩

private lemma IsGridIntertwiner.conjugate {D Z : ι ⊕ ι → M} {g : M} (h : IsGridIntertwiner D Z g)
    {T : M} (hr : ∀ σ, Commute T (regularMatrix σ)) {s : ℝ} (hs : IsUnit (1 + s • T)) :
    IsGridIntertwiner D (vary T Z s) ((1 + s • T) * g) := by
  refine ⟨fun σ ↦ ((Commute.one_left _).add_left ((hr σ).smul_left s)).mul_left (h.1 σ), ?_⟩
  intro i
  refine SemiconjBy.mul_left ?_ (h.2 i)
  rw [SemiconjBy, vary, Matrix.mul_assoc _ (Ring.inverse _),
    Ring.inverse_mul_cancel _ hs, mul_one]

/-- Normalizing the intertwiner makes the sublevel containing the grid compact.
Since the weights are distinct, no singular intertwiners are added. -/
private lemma compact_grid {c : ι ⊕ ι → ℕ} {ε : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) 1)
    (hw : Function.Injective (weights c ε)) (C : M) :
    ∃ K : Set ((ι ⊕ ι → M) × M), IsCompact K ∧
      (∀ p ∈ K, IsGridIntertwiner (grid c ε) p.1 p.2 ∧ IsUnit p.2) ∧
      (∀ {Y : ι ⊕ ι → M} {f : M}, IsGridIntertwiner (grid c ε) Y f → IsUnit f →
        ‖moment Y + C‖ ≤ ‖C‖ → (Y, ‖f‖⁻¹ • f) ∈ K) := by
  let n := iSup c + 1
  have hc : ∀ i, c i < n := fun i ↦ Nat.lt_succ_of_le (Finite.le_ciSup c i)
  obtain ⟨B, hB⟩ := bounded_of_moment (d := G) (κ := ι ⊕ ι) n (‖C‖ + ‖C‖)
  let K : Set ((ι ⊕ ι → M) × M) :=
    (Metric.closedBall 0 B ×ˢ Metric.sphere 0 1) ∩
      {p | IsGridIntertwiner (grid c ε) p.1 p.2 ∧ ∀ i j, Commute (p.1 i) (p.1 j)}
  have hK : IsCompact K := by
    refine ((isCompact_closedBall _ _).prod (isCompact_sphere _ _)).inter_right ?_
    simp only [IsGridIntertwiner, Set.ofPred_and, Set.ofPred_forall, commute_iff_eq, SemiconjBy]
    exact .inter (.inter (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))
      (isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)))
      (isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop))
  have mem {Y : ι ⊕ ι → M} {f : M} (h : IsGridIntertwiner (grid c ε) Y f) (hf : IsUnit f)
      (hm : ‖moment Y + C‖ ≤ ‖C‖) : (Y, ‖f‖⁻¹ • f) ∈ K := by
    refine ⟨⟨?_, ?_⟩, h.smul _, h.commute hf⟩
    · rw [Metric.mem_closedBall, dist_zero_right]
      apply hB Y ε he (h.commute hf) (h.annihilate hf n hc)
      calc
        ‖moment Y‖ = ‖(moment Y + C) - C‖ := by rw [add_sub_cancel_right]
        _ ≤ ‖moment Y + C‖ + ‖C‖ := norm_sub_le _ _
        _ ≤ ‖C‖ + ‖C‖ := add_le_add_left hm _
    · rw [Metric.mem_sphere, dist_zero_right]
      exact norm_smul_inv_norm (𝕜 := ℝ) hf.ne_zero
  refine ⟨K, hK, ?_, mem⟩
  rintro ⟨Y, f⟩ ⟨⟨_, hf⟩, h, hcomm⟩
  exact ⟨h, h.isUnit (Metric.ne_of_mem_sphere hf one_ne_zero) hw hcomm⟩

private lemma minimum_grid {c : ι ⊕ ι → ℕ} {ε : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) 1)
    (hw : Function.Injective (weights c ε)) (C : M) :
    ∃ (Z : ι ⊕ ι → M) (g : M), IsGridIntertwiner (grid c ε) Z g ∧ IsUnit g ∧
      ∀ (Y : ι ⊕ ι → M) (f : M), IsGridIntertwiner (grid c ε) Y f → IsUnit f →
        ‖moment Z + C‖ ≤ ‖moment Y + C‖ := by
  obtain ⟨K, hK, hspec, mem⟩ := compact_grid he hw C
  have hd : (grid c ε, ‖(1 : M)‖⁻¹ • (1 : M)) ∈ K :=
    mem ⟨fun _ ↦ Commute.one_left _, fun _ ↦ SemiconjBy.one_left _⟩ isUnit_one
      (by simp [moment_grid])
  obtain ⟨⟨Z, g⟩, hp, hmin⟩ := hK.exists_isMinOn ⟨_, hd⟩
    (((continuous_moment.comp continuous_fst).add continuous_const :
      Continuous (fun p : (ι ⊕ ι → M) × M ↦ moment p.1 + C)).norm.continuousOn)
  change ∀ ⦃p⦄, p ∈ K → ‖moment Z + C‖ ≤ ‖moment p.1 + C‖ at hmin
  obtain ⟨h, hg⟩ := hspec _ hp
  refine ⟨Z, g, h, hg, ?_⟩
  intro Y f hy hf
  rcases le_total ‖moment Y + C‖ ‖C‖ with hle | hge
  · exact hmin (p := (Y, ‖f‖⁻¹ • f)) (mem hy hf hle)
  · apply le_trans _ hge
    simpa only [moment_grid, zero_add] using hmin hd

private lemma balanced_grid {c : ι ⊕ ι → ℕ} {ε : ℝ} (he : ε ∈ Set.Icc (0 : ℝ) 1)
    (hw : Function.Injective (weights c ε)) :
    ∃ (Z : ι ⊕ ι → M) (g : M), IsGridIntertwiner (grid c ε) Z g ∧ IsUnit g ∧
      moment Z = -swapSum ι := by
  obtain ⟨Z, g, h, hg, hmin⟩ := minimum_grid he hw (swapSum ι)
  let T := moment Z + swapSum ι
  have hr (σ : G) : Commute T (regularMatrix σ) :=
    (moment_commutes (h.equivariant hg) σ).add_left (swapSum_commutes σ)
  refine ⟨Z, g, h, hg, eq_neg_of_add_eq_zero_left
    (h.central hg hw T (trace_residual Z) hr (commute_of_minimal Z _ swapSum_transpose ?_))⟩
  have ho : IsOpen {s : ℝ | IsUnit (1 + s • T)} :=
    Units.isOpen.preimage (show Continuous (fun s : ℝ ↦ 1 + s • T) by fun_prop)
  have hn : ∀ᶠ s : ℝ in 𝓝 0, IsUnit (1 + s • T) := ho.mem_nhds (by simp)
  filter_upwards [hn] with s hs
  rw [vary_zero]
  exact pow_le_pow_left₀ (norm_nonneg _) (hmin _ _ (h.conjugate hr hs) (hs.mul hg)) _

end Orbit

section Limit

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

local notation "G" => Perm ι
local notation "M" => Matrix (Perm ι) (Perm ι) ℝ

private def GridRelations (μ : YoungDiagram) (n : ℕ) (Z : ι ⊕ ι → M) (ε : ℝ) : Prop :=
  (∀ i j, Commute (Z i) (Z j)) ∧
  (∀ (σ : G) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ) ∧
  (∀ i, falling (Z i) ε n = 0) ∧
  (∀ i a b, (a, b) ∉ μ → falling (Z (.inl i)) ε a * falling (Z (.inr i)) ε b = 0) ∧
  moment Z = -swapSum ι

private lemma isClosed_GridRelations (μ : YoungDiagram) (n : ℕ) :
    IsClosed {p : (ι ⊕ ι → M) × ℝ | GridRelations μ n p.1 p.2} := by
  have hf (i : ι ⊕ ι) (a : ℕ) : Continuous (fun p : (ι ⊕ ι → M) × ℝ ↦ falling (p.1 i) p.2 a) :=
    continuous_falling (by fun_prop) continuous_snd _
  simp only [GridRelations, Set.ofPred_and, Set.ofPred_forall, commute_iff_eq]
  refine .inter ?_ (.inter ?_ (.inter ?_ (.inter ?_ ?_)))
  · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_eq (by fun_prop) (by fun_prop)
  · exact isClosed_iInter fun _ ↦ isClosed_eq (hf _ _) continuous_const
  · exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
      isClosed_iInter fun _ ↦ isClosed_eq ((hf _ _).mul (hf _ _)) continuous_const
  · exact isClosed_eq (continuous_moment.comp continuous_fst) continuous_const

/-- The possible step sizes form a closed set, obtained by projecting a compact
set of tuples and step sizes. Hence this set contains zero. -/
private lemma contract_grid (μ : YoungDiagram) (c : ι ⊕ ι → ℕ)
    (hi : Function.Injective (fun i ↦ (c (.inl i), c (.inr i))))
    (hc : ∀ i, (c (.inl i), c (.inr i)) ∈ μ) :
    ∃ (Z : ι ⊕ ι → M) (n : ℕ), GridRelations μ n Z 0 := by
  let n := iSup c + 1
  have hn : ∀ i, c i < n := fun i ↦ Nat.lt_succ_of_le (Finite.le_ciSup c i)
  obtain ⟨B, hB⟩ := bounded_of_moment (d := G) (κ := ι ⊕ ι) n ‖swapSum ι‖
  let K : Set ((ι ⊕ ι → M) × ℝ) :=
    (Metric.closedBall 0 B ×ˢ Set.Icc 0 1) ∩ {p | GridRelations μ n p.1 p.2}
  have hK : IsCompact K :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).inter_right (isClosed_GridRelations μ n)
  have he : Set.Ioc (0 : ℝ) 1 ⊆ Prod.snd '' K := by
    intro ε he
    have hε := Set.Ioc_subset_Icc_self he
    obtain ⟨Z, g, h, hg, hm⟩ := balanced_grid hε (weights_injective he.1.ne' hi)
    have hz := h.annihilate hg n hn
    have hle := hB Z ε hε (h.commute hg) hz (by rw [hm, norm_neg])
    exact ⟨(Z, ε), ⟨⟨by simpa using hle, hε⟩, h.commute hg, h.equivariant hg, hz,
      h.outside hg hc, hm⟩, rfl⟩
  have hzero : (0 : ℝ) ∈ closure (Set.Ioc (0 : ℝ) 1) := by
    rw [closure_Ioc zero_ne_one]
    exact Set.left_mem_Icc.mpr zero_le_one
  obtain ⟨⟨Z, ε⟩, ⟨_, hz⟩, heq⟩ := closure_minimal he (hK.image continuous_snd).isClosed hzero
  dsimp only at heq
  subst ε
  exact ⟨Z, n, hz⟩

/-- The diagram admits commuting nilpotent coordinate operators on the regular
representation, with total self-commutator minus the ordered transposition sum.
A monomial in any one pair of coordinates vanishes outside the diagram. -/
theorem exists_balanced_orbit (μ : YoungDiagram) (e : ι ≃ ↥μ.cells) :
    ∃ Z : (ι ⊕ ι) → Matrix (Perm ι) (Perm ι) ℝ,
      (∀ i j, Commute (Z i) (Z j)) ∧
      (∀ (σ : Perm ι) i, regularMatrix σ * Z i = Z (sumCongr σ σ i) * regularMatrix σ) ∧
      (∀ i, IsNilpotent (Z i)) ∧
      (∀ i a b, (a, b) ∉ μ → Z (.inl i) ^ a * Z (.inr i) ^ b = 0) ∧
      moment Z = -swapSum ι := by
  let c : ι ⊕ ι → ℕ := Sum.elim (fun i ↦ (e i).val.1) (fun i ↦ (e i).val.2)
  obtain ⟨Z, n, hz, he, hn, ho, hm⟩ := contract_grid μ c
    (fun _ _ h ↦ e.injective (Subtype.ext h))
    (fun i ↦ (YoungDiagram.mem_cells _).mp (e i).property)
  refine ⟨Z, hz, he, fun i ↦ ⟨n, ?_⟩, ?_, hm⟩
  · simpa only [falling_zero] using hn i
  · simpa only [falling_zero] using ho

end Limit

end

end PaperLib.GarsiaHaiman
