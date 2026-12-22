module

public import PaperLib.LinearAlgebra.BilinearForm.Transvection
public import Mathlib.InformationTheory.Hamming

import TauCeti.InformationTheory.Coding.Binary.Basic

/-!
# Weight-Modulo-4 Boolean Functions, Off-Diagonal Symplectic Forms, and Symplectic Groups

Formalizes upper-triangular quadratic forms over $\mathbb{F}_2$, Rifà–Zinoviev quadratic
representations of weight-modulo-$4$ Boolean functions, the canonical off-diagonal symplectic
bilinear form on $\mathbb{F}_2^m$, Riesz duality, and the off-diagonal symplectic group
$\mathrm{Sp}(m, 2)$ (realized via `LinearMap.BilinForm.isometryGroup`,
`LinearMap.BilinForm.IsAlt.symplecticTransvection`, and `LinearEquiv.transvection`, with
transitivity and level-set counts).

## Main declarations

* `BooleanFunction.allOnesForm`, `BooleanFunction.allOnesLinearForm`,
  `BooleanFunction.weightModFourBool`, `BooleanFunction.weightModFourConst`: parity form $\ell_m$
  and weight-modulo-$4$ Boolean functions $f_{i_1, i_2}$.
* `BooleanFunction.upperTriangularOnes`, `BooleanFunction.quadUpperForm`,
  `BooleanFunction.quadUpperForm_eq_cast_choose_two`,
  `BooleanFunction.weightModFourBool_eq_quadUpperForm_add`: upper-triangular quadratic form
  $q_{\mathrm{up}}$ and Rifà–Zinoviev representations.
* `BooleanFunction.weightModFourBilin`, `BooleanFunction.offDiagSymplecticForm`,
  `BooleanFunction.offDiagSymplecticBilin`, `BooleanFunction.isAlt_offDiagSymplecticBilin`,
  `BooleanFunction.separatingLeft_offDiagSymplecticBilin`,
  `BooleanFunction.nondegenerate_offDiagSymplecticBilin_iff`, `BooleanFunction.symplecticDualVec`:
  off-diagonal symplectic form $\mathcal{B}_m$, alternating and nondegeneracy properties, and
  Riesz dual.
* `BooleanFunction.offDiagSymplecticGroup`,
  `BooleanFunction.offDiagSymplecticGroup_eq_isometryGroup`,
  `BooleanFunction.symplecticTransvection`, `BooleanFunction.elemTransvection`,
  `BooleanFunction.exists_mem_offDiagSymplecticGroup_apply_eq`: symplectic group
  $\mathrm{Sp}(m, 2)$, transvections, and transitivity.
-/

@[expose] public section

namespace BooleanFunction

open Finset

section WeightModFourAndQuadraticRepresentation
variable {m : ℕ}

private lemma zmod_two_mul_self (a : ZMod 2) : a * a = a := by fin_cases a <;> rfl

private lemma zmod_two_ne_zero_iff {a : ZMod 2} : a ≠ 0 ↔ a = 1 := by
  fin_cases a
  · exact ⟨fun h ↦ absurd rfl h, fun h ↦ absurd h zero_ne_one⟩
  · exact ⟨fun _ ↦ rfl, fun _ ↦ one_ne_zero⟩

private lemma zmod_two_eq_zero_of_ne_one {a : ZMod 2} (h : a ≠ 1) : a = 0 := by
  fin_cases a
  · rfl
  · exact absurd rfl h

private lemma cast_zmod_two_mod_four (w : ℕ) : (w : ZMod 2) = ((w % 4 : ℕ) : ZMod 2) := by
  conv_lhs => rw [← Nat.mod_add_div w 4]
  push_cast; rw [show (4 : ZMod 2) = 0 from rfl, zero_mul, add_zero]

/-- The all-ones parity linear form $\ell_m(x) := \sum_j x_j$ on $\mathbb{F}_2^m$. -/
def allOnesForm {m : ℕ} (x : Fin m → ZMod 2) : ZMod 2 := ∑ j : Fin m, x j

/-- Definitional unfolding of `BooleanFunction.allOnesForm`. -/
theorem allOnesForm_def (x : Fin m → ZMod 2) : allOnesForm x = ∑ j : Fin m, x j := rfl

/-- `BooleanFunction.allOnesForm` vanishes at the zero vector. -/
@[simp, grind =]
theorem allOnesForm_zero : allOnesForm (0 : Fin m → ZMod 2) = 0 := by simp [allOnesForm]

/-- `BooleanFunction.allOnesForm` is additive. -/
@[simp, grind =] theorem allOnesForm_add (x y : Fin m → ZMod 2) :
    allOnesForm (x + y) = allOnesForm x + allOnesForm y := by
  simp [allOnesForm, Finset.sum_add_distrib]

/-- `BooleanFunction.allOnesForm` is homogeneous with respect to $\mathbb{F}_2$-scaling. -/
@[simp, grind =] theorem allOnesForm_smul (c : ZMod 2) (x : Fin m → ZMod 2) :
    allOnesForm (c • x) = c * allOnesForm x := by simp [allOnesForm, Finset.mul_sum]

/-- `BooleanFunction.allOnesForm` evaluated on a coordinate basis vector `Pi.single k c` equals
$c$. -/
@[simp, grind =] theorem allOnesForm_single (k : Fin m) (c : ZMod 2) :
    allOnesForm (Pi.single k c : Fin m → ZMod 2) = c := by simp [allOnesForm]

/-- Splitting off the last coordinate of $x \in \mathbb{F}_2^{n+1}$ in `allOnesForm`. -/
theorem allOnesForm_snoc {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    allOnesForm x = allOnesForm (x ∘ Fin.castSucc) + x (Fin.last n) := by
  simp only [allOnesForm, Fin.sum_univ_castSucc, Function.comp_apply]

/-- `BooleanFunction.allOnesForm` equals the dot product with the all-ones vector. -/
theorem allOnesForm_eq_dotProduct_ones (x : Fin m → ZMod 2) :
    allOnesForm x = dotProduct (fun _ ↦ 1) x := by simp [allOnesForm, dotProduct]

/-- `BooleanFunction.allOnesForm` bundled as an $\mathbb{F}_2$-linear form on $\mathbb{F}_2^m$. -/
def allOnesLinearForm (m : ℕ) : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 where
  toFun := allOnesForm
  map_add' := allOnesForm_add
  map_smul' c x := by simp [allOnesForm_smul]

/-- Definitional unfolding of `BooleanFunction.allOnesLinearForm`. -/
theorem allOnesLinearForm_def (m : ℕ) :
    allOnesLinearForm m =
      { toFun := allOnesForm
        map_add' := allOnesForm_add
        map_smul' := fun c x ↦ by simp [allOnesForm_smul] } := rfl

/-- Applying `BooleanFunction.allOnesLinearForm` evaluates `BooleanFunction.allOnesForm`. -/
@[simp, grind =] theorem allOnesLinearForm_apply (x : Fin m → ZMod 2) :
    allOnesLinearForm m x = allOnesForm x := rfl

/-- `BooleanFunction.allOnesForm` at $x$ equals $\mathrm{wt}_H(x)$ cast to $\mathbb{F}_2$. -/
theorem allOnesForm_eq_cast_hammingNorm {m : ℕ} (x : Fin m → ZMod 2) :
    allOnesForm x = (hammingNorm x : ZMod 2) := by
  simpa [allOnesForm, dotProduct] using TauCeti.dotProduct_one_eq_hammingNorm x

/-- Splitting off the last coordinate of $x \in \mathbb{F}_2^{n+1}$ in `hammingNorm`. -/
theorem hammingNorm_snoc {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    hammingNorm x = hammingNorm (x ∘ Fin.castSucc) + (if x (Fin.last n) ≠ 0 then 1 else 0) := by
  simp only [hammingNorm, Finset.card_filter]; rw [Fin.sum_univ_castSucc]; rfl

/-- Weight-modulo-$4$ Boolean function $f_{i_1, i_2} : \mathbb{F}_2^m \to \mathbb{F}_2$. -/
def weightModFourBool {m : ℕ} (i₁ i₂ : ZMod 4) (x : Fin m → ZMod 2) : ZMod 2 :=
  if (hammingNorm x : ZMod 4) = i₁ ∨ (hammingNorm x : ZMod 4) = i₂ then 1 else 0

/-- Definitional unfolding of `BooleanFunction.weightModFourBool`. -/
@[simp] theorem weightModFourBool_eq_ite (i₁ i₂ : ZMod 4) (x : Fin m → ZMod 2) :
    weightModFourBool i₁ i₂ x =
      if (hammingNorm x : ZMod 4) = i₁ ∨ (hammingNorm x : ZMod 4) = i₂ then 1 else 0 := rfl

/-- For $\{i_1, i_2\} = \{1, 3\}$, $f_{1, 3}$ coincides with `BooleanFunction.allOnesForm`. -/
theorem weightModFourBool_one_three (x : Fin m → ZMod 2) :
    weightModFourBool 1 3 x = allOnesForm x := by
  rw [weightModFourBool_eq_ite, allOnesForm_eq_cast_hammingNorm,
    (ZMod.natCast_mod _ 4).symm, cast_zmod_two_mod_four (hammingNorm x)]
  generalize hr : hammingNorm x % 4 = r
  lift r to Fin 4 using hr ▸ Nat.mod_lt _ (by decide); fin_cases r <;> decide

/-- For $\{i_1, i_2\} = \{0, 2\}$, $f_{0, 2}(x) = \ell_m(x) + 1$. -/
theorem weightModFourBool_zero_two (x : Fin m → ZMod 2) :
    weightModFourBool 0 2 x = allOnesForm x + 1 := by
  rw [weightModFourBool_eq_ite, allOnesForm_eq_cast_hammingNorm,
    (ZMod.natCast_mod _ 4).symm, cast_zmod_two_mod_four (hammingNorm x)]
  generalize hr : hammingNorm x % 4 = r
  lift r to Fin 4 using hr ▸ Nat.mod_lt _ (by decide); fin_cases r <;> decide

/-- Constant term $\epsilon(i_1, i_2) := \mathbf{1}_{0 \in \{i_1, i_2\}} \in \mathbb{F}_2$. -/
def weightModFourConst (i₁ i₂ : ZMod 4) : ZMod 2 :=
  if (0 : ZMod 4) = i₁ ∨ (0 : ZMod 4) = i₂ then 1 else 0

/-- Definitional unfolding of `BooleanFunction.weightModFourConst`. -/
theorem weightModFourConst_def (i₁ i₂ : ZMod 4) :
    weightModFourConst i₁ i₂ = if (0 : ZMod 4) = i₁ ∨ (0 : ZMod 4) = i₂ then 1 else 0 := rfl

/-- Evaluating $f_{i_1, i_2}$ at the zero vector returns the constant term $\epsilon(i_1, i_2)$. -/
@[grind =] theorem weightModFourBool_zero {m : ℕ} (i₁ i₂ : ZMod 4) :
    weightModFourBool i₁ i₂ (0 : Fin m → ZMod 2) = weightModFourConst i₁ i₂ := by
  simp [weightModFourConst_def]

/-- Strictly upper-triangular matrix $Q_m$ with entries $(Q_m)_{j, k} = \mathbf{1}_{j < k}$. -/
def upperTriangularOnes (m : ℕ) : Matrix (Fin m) (Fin m) (ZMod 2) :=
  fun j k ↦ if j < k then 1 else 0

/-- Entrywise evaluation of `BooleanFunction.upperTriangularOnes`. -/
@[simp, grind =] theorem upperTriangularOnes_apply (j k : Fin m) :
    upperTriangularOnes m j k = if j < k then 1 else 0 := rfl

/-- Upper-triangular quadratic form $q_{\mathrm{up}}(x) = \sum_{j < k} x_j x_k$. -/
def quadUpperForm {m : ℕ} (x : Fin m → ZMod 2) : ZMod 2 :=
  ∑ j : Fin m, ∑ k : Fin m, if j < k then x j * x k else 0

/-- Definitional unfolding of `BooleanFunction.quadUpperForm`. -/
theorem quadUpperForm_def (x : Fin m → ZMod 2) :
    quadUpperForm x = ∑ j : Fin m, ∑ k : Fin m, if j < k then x j * x k else 0 := rfl

/-- `BooleanFunction.quadUpperForm` vanishes at the zero vector. -/
@[simp, grind =]
theorem quadUpperForm_zero : quadUpperForm (0 : Fin m → ZMod 2) = 0 := by simp [quadUpperForm]

/-- Splitting off the last coordinate of $x \in \mathbb{F}_2^{n+1}$ in `quadUpperForm`. -/
theorem quadUpperForm_snoc {n : ℕ} (x : Fin (n + 1) → ZMod 2) :
    quadUpperForm x =
      quadUpperForm (x ∘ Fin.castSucc) + allOnesForm (x ∘ Fin.castSucc) * x (Fin.last n) := by
  simp only [quadUpperForm, allOnesForm]; rw [Fin.sum_univ_castSucc]
  have hlast : (∑ k : Fin (n + 1), if Fin.last n < k then x (Fin.last n) * x k else 0) = 0 :=
    Finset.sum_eq_zero fun k _ ↦ by simp [not_lt.mpr (Fin.le_last k)]
  rw [hlast, add_zero]
  have hsplit : (∑ i : Fin n, ∑ k : Fin (n + 1),
      if Fin.castSucc i < k then x (Fin.castSucc i) * x k else 0) =
      ∑ i : Fin n, ((∑ j : Fin n,
        if i < j then x (Fin.castSucc i) * x (Fin.castSucc j) else 0) +
        x (Fin.castSucc i) * x (Fin.last n)) :=
    Finset.sum_congr rfl fun i _ ↦ by
      rw [Fin.sum_univ_castSucc]; simp [Fin.castSucc_lt_last i, Fin.castSucc_lt_castSucc_iff]
  rw [hsplit, Finset.sum_add_distrib, Finset.sum_mul]; rfl

/-- `BooleanFunction.quadUpperForm` at $x$ equals the matrix-vector evaluation $x \cdot (Q_m x)$. -/
theorem quadUpperForm_eq_dotProduct_mulVec (x : Fin m → ZMod 2) :
    quadUpperForm x = dotProduct x (Matrix.mulVec (upperTriangularOnes m) x) := by
  simp only [quadUpperForm, dotProduct, Matrix.mulVec, upperTriangularOnes]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ ↦ ?_; split_ifs <;> ring

/-- `quadUpperForm` at $x \in \mathbb{F}_2^m$ equals $\binom{\mathrm{wt}_H(x)}{2} \bmod 2$. -/
theorem quadUpperForm_eq_cast_choose_two (x : Fin m → ZMod 2) :
    quadUpperForm x = ((hammingNorm x).choose 2 : ZMod 2) := by
  induction m with
  | zero => rw [Subsingleton.elim x 0, quadUpperForm_zero, hammingNorm_zero]; rfl
  | succ n ih =>
    rw [quadUpperForm_snoc, hammingNorm_snoc, ih (x ∘ Fin.castSucc),
      allOnesForm_eq_cast_hammingNorm]
    by_cases hlast : x (Fin.last n) = 0
    · simp [hlast]
    · have h1 : x (Fin.last n) = 1 := zmod_two_ne_zero_iff.mp hlast
      rw [show (if x (Fin.last n) ≠ 0 then 1 else 0) = 1 by simp [hlast], h1, mul_one]
      have hc := Nat.choose_succ_succ (hammingNorm (x ∘ Fin.castSucc)) 1
      rw [Nat.choose_one_right] at hc; rw [hc, Nat.cast_add, add_comm]

private lemma choose_two_add_four (w : ℕ) : (w + 4).choose 2 = w.choose 2 + 2 * (2 * w + 3) := by
  simp only [Nat.choose_succ_succ _ 1, Nat.choose_one_right]; ring

private lemma cast_zmod_two_choose_two_mod_four (w : ℕ) :
    (w.choose 2 : ZMod 2) = ((w % 4).choose 2 : ZMod 2) := by
  have h (q r : ℕ) : ((r + 4 * q).choose 2 : ZMod 2) = (r.choose 2 : ZMod 2) := by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [show r + 4 * (q + 1) = (r + 4 * q) + 4 by omega, choose_two_add_four, Nat.cast_add, ih]
      have htwo : ((2 * (2 * (r + 4 * q) + 3) : ℕ) : ZMod 2) = 0 := by
        rw [Nat.cast_mul, show ((2 : ℕ) : ZMod 2) = 0 from rfl, zero_mul]
      rw [htwo, add_zero]
  simpa [Nat.mod_add_div w 4] using h (w / 4) (w % 4)

/-- Unified Rifà–Zinoviev quadratic-plus-linear formula for $f_{i_1, i_2}$ whenever
$i_1 - i_2 \in \{1, 3\} \subseteq \mathbb{Z}/4\mathbb{Z}$. -/
theorem weightModFourBool_eq_quadUpperForm_add {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (x : Fin m → ZMod 2) :
    weightModFourBool i₁ i₂ x =
      quadUpperForm x + (if i₁ + i₂ = 3 then allOnesForm x else 0) +
        weightModFourConst i₁ i₂ := by
  rw [weightModFourBool_eq_ite, weightModFourConst_def, quadUpperForm_eq_cast_choose_two,
    allOnesForm_eq_cast_hammingNorm, (ZMod.natCast_mod _ 4).symm,
    cast_zmod_two_choose_two_mod_four (hammingNorm x), cast_zmod_two_mod_four (hammingNorm x)]
  generalize hr : hammingNorm x % 4 = r
  lift r to Fin 4 using hr ▸ Nat.mod_lt _ (by decide)
  fin_cases r <;> fin_cases i₁ <;> fin_cases i₂ <;> revert hi <;> decide

/-- Rifà–Zinoviev formula for $\{i_1, i_2\} = \{2, 3\}$: $f_{2, 3}(x) = q_{\mathrm{up}}(x)$. -/
theorem weightModFourBool_two_three (x : Fin m → ZMod 2) :
    weightModFourBool 2 3 x = quadUpperForm x := by
  rw [weightModFourBool_eq_quadUpperForm_add (by decide) x, weightModFourConst_def]
  simp [show ((2 : ZMod 4) + 3 = 3) ↔ False by decide,
    show ((0 : ZMod 4) = 2 ∨ (0 : ZMod 4) = 3) ↔ False by decide]

/-- Rifà–Zinoviev formula: $f_{1, 2}(x) = q_{\mathrm{up}}(x) + \ell_m(x)$. -/
theorem weightModFourBool_one_two (x : Fin m → ZMod 2) :
    weightModFourBool 1 2 x = quadUpperForm x + allOnesForm x := by
  rw [weightModFourBool_eq_quadUpperForm_add (by decide) x, weightModFourConst_def]
  simp [show (1 : ZMod 4) + 2 = 3 by decide,
    show ((0 : ZMod 4) = 1 ∨ (0 : ZMod 4) = 2) ↔ False by decide]

/-- Rifà–Zinoviev formula: $f_{0, 1}(x) = q_{\mathrm{up}}(x) + 1$. -/
theorem weightModFourBool_zero_one (x : Fin m → ZMod 2) :
    weightModFourBool 0 1 x = quadUpperForm x + 1 := by
  rw [weightModFourBool_eq_quadUpperForm_add (by decide) x, weightModFourConst_def]
  have h01 : ¬ ((0 : ZMod 4) + 1 = 3) := by decide
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h h01,
    ite_eq_left_iff.mpr fun h ↦ absurd (Or.inl rfl) h, add_zero]

/-- Rifà–Zinoviev formula: $f_{0, 3}(x) = q_{\mathrm{up}}(x) + \ell_m(x) + 1$. -/
theorem weightModFourBool_zero_three (x : Fin m → ZMod 2) :
    weightModFourBool 0 3 x = quadUpperForm x + allOnesForm x + 1 := by
  rw [weightModFourBool_eq_quadUpperForm_add (by decide) x, weightModFourConst_def]
  simp [show (0 : ZMod 4) + 3 = 3 by decide]

end WeightModFourAndQuadraticRepresentation

section AssociatedSymplecticForm
variable {m : ℕ}

/-- The bilinear polarization form associated to $f_{i_1, i_2}$:
$\mathcal{B}_{i_1, i_2}(u, v) = f_{i_1, i_2}(u + v) + f_{i_1, i_2}(u) + f_{i_1, i_2}(v) +
\epsilon(i_1, i_2)$. -/
def weightModFourBilin (i₁ i₂ : ZMod 4) (u v : Fin m → ZMod 2) : ZMod 2 :=
  weightModFourBool i₁ i₂ (u + v) + weightModFourBool i₁ i₂ u +
    weightModFourBool i₁ i₂ v + weightModFourConst i₁ i₂

/-- Definitional unfolding of `BooleanFunction.weightModFourBilin`. -/
theorem weightModFourBilin_def (i₁ i₂ : ZMod 4) (u v : Fin m → ZMod 2) :
    weightModFourBilin i₁ i₂ u v = weightModFourBool i₁ i₂ (u + v) + weightModFourBool i₁ i₂ u +
      weightModFourBool i₁ i₂ v + weightModFourConst i₁ i₂ := rfl

/-- Off-diagonal symplectic form $\mathcal{B}_m(u, v) = \sum_{j \ne k} u_j v_k$. -/
def offDiagSymplecticForm (m : ℕ) (u v : Fin m → ZMod 2) : ZMod 2 :=
  ∑ j : Fin m, ∑ k : Fin m, if j ≠ k then u j * v k else 0

/-- Definitional unfolding of `BooleanFunction.offDiagSymplecticForm`. -/
theorem offDiagSymplecticForm_def (u v : Fin m → ZMod 2) :
    offDiagSymplecticForm m u v = ∑ j : Fin m, ∑ k : Fin m, if j ≠ k then u j * v k else 0 := rfl

/-- Decomposition $\mathcal{B}_m(u, v) = \ell_m(u)\,\ell_m(v) + u \cdot v$. -/
theorem offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct (u v : Fin m → ZMod 2) :
    offDiagSymplecticForm m u v = allOnesForm u * allOnesForm v + dotProduct u v := by
  have hmul : allOnesForm u * allOnesForm v = ∑ j : Fin m, ∑ k : Fin m, u j * v k := by
    simp only [allOnesForm, Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_comm
  have hdot : dotProduct u v = ∑ j : Fin m, ∑ k : Fin m, if j = k then u j * v k else 0 := by
    simp [dotProduct]
  rw [offDiagSymplecticForm, hmul, hdot, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun k _ ↦ ?_
  by_cases hjk : j = k
  · subst hjk; simp [CharTwo.add_self_eq_zero]
  · simp [hjk]

private lemma dotProduct_snoc {n : ℕ} (u v : Fin (n + 1) → ZMod 2) :
    dotProduct u v =
      dotProduct (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) + u (Fin.last n) * v (Fin.last n) := by
  simp only [dotProduct, Fin.sum_univ_castSucc, Function.comp_apply]

/-- Quadratic polarization identity:
$q_{\mathrm{up}}(u + v) = q_{\mathrm{up}}(u) + q_{\mathrm{up}}(v) + \mathcal{B}_m(u, v)$. -/
theorem quadUpperForm_add (u v : Fin m → ZMod 2) :
    quadUpperForm (u + v) = quadUpperForm u + quadUpperForm v + offDiagSymplecticForm m u v := by
  induction m with
  | zero =>
    rw [Subsingleton.elim u 0, Subsingleton.elim v 0, add_zero, quadUpperForm_zero]
    simp [offDiagSymplecticForm]
  | succ n ih =>
    have hcomp : (u + v) ∘ Fin.castSucc = u ∘ Fin.castSucc + v ∘ Fin.castSucc := rfl
    rw [quadUpperForm_snoc, hcomp, ih (u ∘ Fin.castSucc) (v ∘ Fin.castSucc),
      quadUpperForm_snoc u, quadUpperForm_snoc v,
      offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct u v,
      offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct (u ∘ Fin.castSucc),
      allOnesForm_snoc u, allOnesForm_snoc v, dotProduct_snoc u v, allOnesForm_add, Pi.add_apply]
    generalize quadUpperForm (u ∘ Fin.castSucc) = qu, quadUpperForm (v ∘ Fin.castSucc) = qv,
      allOnesForm (u ∘ Fin.castSucc) = lu, allOnesForm (v ∘ Fin.castSucc) = lv,
      dotProduct (u ∘ Fin.castSucc) (v ∘ Fin.castSucc) = d,
      u (Fin.last n) = ul, v (Fin.last n) = vl
    rw [show qu + lu * ul + (qv + lv * vl) + ((lu + ul) * (lv + vl) + (d + ul * vl)) =
      (qu + qv + (lu * lv + d) + (lu + lv) * (ul + vl)) + (ul * vl + ul * vl) by ring,
      CharTwo.add_self_eq_zero, add_zero]

/-- Whenever $i_1 - i_2 \in \{1, 3\} \subseteq \mathbb{Z}/4\mathbb{Z}$,
$\mathcal{B}_{i_1, i_2}(u, v) = \mathcal{B}_m(u, v)$. -/
theorem weightModFourBilin_eq_offDiagSymplecticForm {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (u v : Fin m → ZMod 2) :
    weightModFourBilin i₁ i₂ u v = offDiagSymplecticForm m u v := by
  rw [weightModFourBilin_def, weightModFourBool_eq_quadUpperForm_add hi (u + v),
    weightModFourBool_eq_quadUpperForm_add hi u, weightModFourBool_eq_quadUpperForm_add hi v,
    quadUpperForm_add, allOnesForm_add]
  have hlin : (if i₁ + i₂ = 3 then allOnesForm u + allOnesForm v else 0) =
      (if i₁ + i₂ = 3 then allOnesForm u else 0) +
        (if i₁ + i₂ = 3 then allOnesForm v else 0) := by split_ifs <;> simp
  rw [hlin]
  generalize quadUpperForm u = qu, quadUpperForm v = qv, offDiagSymplecticForm m u v = b,
    (if i₁ + i₂ = 3 then allOnesForm u else 0) = lu,
    (if i₁ + i₂ = 3 then allOnesForm v else 0) = lv, weightModFourConst i₁ i₂ = c
  rw [show qu + qv + b + (lu + lv) + c + (qu + lu + c) + (qv + lv + c) + c =
    b + (qu + qu) + (qv + qv) + (lu + lu) + (lv + lv) + (c + c) + (c + c) by ring]
  simp only [CharTwo.add_self_eq_zero, add_zero]

/-- Symmetry of the off-diagonal symplectic form: $\mathcal{B}_m(u, v) = \mathcal{B}_m(v, u)$. -/
theorem offDiagSymplecticForm_comm (u v : Fin m → ZMod 2) :
    offDiagSymplecticForm m u v = offDiagSymplecticForm m v u := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, mul_comm, dotProduct_comm]

/-- Alternating property of the off-diagonal symplectic form: $\mathcal{B}_m(u, u) = 0$. -/
@[simp, grind =] theorem offDiagSymplecticForm_self (u : Fin m → ZMod 2) :
    offDiagSymplecticForm m u u = 0 := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, zmod_two_mul_self]
  have hdot : dotProduct u u = allOnesForm u :=
    Finset.sum_congr rfl fun j _ ↦ zmod_two_mul_self (u j)
  rw [hdot, CharTwo.add_self_eq_zero]

/-- `BooleanFunction.offDiagSymplecticForm` vanishes when its left argument is zero. -/
@[simp, grind =] theorem offDiagSymplecticForm_zero_left (v : Fin m → ZMod 2) :
    offDiagSymplecticForm m 0 v = 0 := by simp [offDiagSymplecticForm]

/-- `BooleanFunction.offDiagSymplecticForm` vanishes when its right argument is zero. -/
@[simp, grind =] theorem offDiagSymplecticForm_zero_right (u : Fin m → ZMod 2) :
    offDiagSymplecticForm m u 0 = 0 := by simp [offDiagSymplecticForm]

/-- `BooleanFunction.offDiagSymplecticForm` is additive in its left argument. -/
@[simp, grind =] theorem offDiagSymplecticForm_add_left (u₁ u₂ v : Fin m → ZMod 2) :
    offDiagSymplecticForm m (u₁ + u₂) v =
      offDiagSymplecticForm m u₁ v + offDiagSymplecticForm m u₂ v := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, allOnesForm_add, add_dotProduct]; ring

/-- `BooleanFunction.offDiagSymplecticForm` is additive in its right argument. -/
@[simp, grind =] theorem offDiagSymplecticForm_add_right (u v₁ v₂ : Fin m → ZMod 2) :
    offDiagSymplecticForm m u (v₁ + v₂) =
      offDiagSymplecticForm m u v₁ + offDiagSymplecticForm m u v₂ := by
  rw [offDiagSymplecticForm_comm u (v₁ + v₂), offDiagSymplecticForm_add_left,
    offDiagSymplecticForm_comm v₁ u, offDiagSymplecticForm_comm v₂ u]

/-- `BooleanFunction.offDiagSymplecticForm` is $\mathbb{F}_2$-homogeneous in its left argument. -/
@[simp, grind =] theorem offDiagSymplecticForm_smul_left (c : ZMod 2) (u v : Fin m → ZMod 2) :
    offDiagSymplecticForm m (c • u) v = c * offDiagSymplecticForm m u v := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct,
    offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, smul_dotProduct, smul_eq_mul,
    allOnesForm_smul]; ring

/-- `BooleanFunction.offDiagSymplecticForm` is $\mathbb{F}_2$-homogeneous in its right
argument. -/
@[simp, grind =] theorem offDiagSymplecticForm_smul_right (c : ZMod 2) (u v : Fin m → ZMod 2) :
    offDiagSymplecticForm m u (c • v) = c * offDiagSymplecticForm m u v := by
  rw [offDiagSymplecticForm_comm u (c • v), offDiagSymplecticForm_smul_left,
    offDiagSymplecticForm_comm v u]

/-- Evaluating the off-diagonal symplectic form against $e_k$ yields $\ell_m(u) + u_k$. -/
@[simp, grind =] theorem offDiagSymplecticForm_single_right (u : Fin m → ZMod 2) (k : Fin m) :
    offDiagSymplecticForm m u (Pi.single k 1) = allOnesForm u + u k := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, allOnesForm_single, mul_one,
    dotProduct_single, mul_one]

/-- Evaluating the off-diagonal symplectic form with $e_k$ on the left yields $\ell_m(v) + v_k$. -/
@[simp, grind =] theorem offDiagSymplecticForm_single_left (k : Fin m) (v : Fin m → ZMod 2) :
    offDiagSymplecticForm m (Pi.single k 1) v = allOnesForm v + v k := by
  rw [offDiagSymplecticForm_comm, offDiagSymplecticForm_single_right]

/-- `BooleanFunction.offDiagSymplecticForm` bundled as a `LinearMap.BilinForm` over `ZMod 2`. -/
def offDiagSymplecticBilin (m : ℕ) : LinearMap.BilinForm (ZMod 2) (Fin m → ZMod 2) :=
  LinearMap.mk₂ (ZMod 2) (offDiagSymplecticForm m) offDiagSymplecticForm_add_left
    offDiagSymplecticForm_smul_left offDiagSymplecticForm_add_right offDiagSymplecticForm_smul_right

/-- Definitional unfolding of `BooleanFunction.offDiagSymplecticBilin`. -/
theorem offDiagSymplecticBilin_def (m : ℕ) :
    offDiagSymplecticBilin m =
      LinearMap.mk₂ (ZMod 2) (offDiagSymplecticForm m) offDiagSymplecticForm_add_left
        offDiagSymplecticForm_smul_left offDiagSymplecticForm_add_right
        offDiagSymplecticForm_smul_right := rfl

/-- Applying `BooleanFunction.offDiagSymplecticBilin` evaluates
`BooleanFunction.offDiagSymplecticForm`. -/
@[simp, grind =] theorem offDiagSymplecticBilin_apply (u v : Fin m → ZMod 2) :
    offDiagSymplecticBilin m u v = offDiagSymplecticForm m u v := rfl

/-- `BooleanFunction.offDiagSymplecticBilin` is an alternating bilinear form for every $m$. -/
theorem isAlt_offDiagSymplecticBilin (m : ℕ) : (offDiagSymplecticBilin m).IsAlt :=
  offDiagSymplecticForm_self

/-- Nondegeneracy for even $m$: $(\forall v,\, \mathcal{B}_m(u, v) = 0) \iff u = 0$. -/
theorem offDiagSymplecticForm_eq_zero_iff (hm : Even m) (u : Fin m → ZMod 2) :
    (∀ v : Fin m → ZMod 2, offDiagSymplecticForm m u v = 0) ↔ u = 0 := by
  refine ⟨fun h ↦ ?_, by rintro rfl v; exact offDiagSymplecticForm_zero_left v⟩
  have hcoord (k : Fin m) : u k = allOnesForm u := by
    have hk := h (Pi.single k 1); rw [offDiagSymplecticForm_single_right] at hk
    simpa [← add_assoc, CharTwo.add_self_eq_zero] using
      congr_arg (fun z ↦ allOnesForm u + z) hk
  have hall : allOnesForm u = 0 := by
    calc allOnesForm u = ∑ _k : Fin m, allOnesForm u := Finset.sum_congr rfl fun k _ ↦ hcoord k
      _ = 0 := by simp [hm.natCast_zmod_two]
  ext k; rw [hcoord k, hall, Pi.zero_apply]

/-- For even $m$, `BooleanFunction.offDiagSymplecticBilin` is left-separating. -/
theorem separatingLeft_offDiagSymplecticBilin (hm : Even m) :
    (offDiagSymplecticBilin m).SeparatingLeft :=
  fun u hu ↦ (offDiagSymplecticForm_eq_zero_iff hm u).mp hu

/-- For even $m$, the left kernel of `BooleanFunction.offDiagSymplecticBilin` is trivial. -/
theorem ker_offDiagSymplecticBilin_eq_bot (hm : Even m) :
    LinearMap.ker (offDiagSymplecticBilin m) = ⊥ := by
  ext u; simp only [LinearMap.mem_ker, LinearMap.ext_iff, LinearMap.zero_apply,
    offDiagSymplecticBilin_apply, Submodule.mem_bot]
  exact offDiagSymplecticForm_eq_zero_iff hm u

/-- For odd $m$, the all-ones vector lies in the radical of `offDiagSymplecticForm`. -/
theorem offDiagSymplecticForm_ones_left_of_odd (hm : Odd m) (v : Fin m → ZMod 2) :
    offDiagSymplecticForm m (fun _ ↦ 1) v = 0 := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct]
  have h1 : allOnesForm (fun _ : Fin m ↦ (1 : ZMod 2)) = 1 := by
    simp [allOnesForm, hm.natCast_zmod_two]
  rw [h1, one_mul, show dotProduct (fun _ : Fin m ↦ (1 : ZMod 2)) v = allOnesForm v by
    simp [dotProduct, allOnesForm], CharTwo.add_self_eq_zero]

/-- `BooleanFunction.offDiagSymplecticBilin` has trivial left kernel if and only if $m$ is even. -/
theorem ker_offDiagSymplecticBilin_eq_bot_iff :
    LinearMap.ker (offDiagSymplecticBilin m) = ⊥ ↔ Even m := by
  refine ⟨fun hker ↦ ?_, ker_offDiagSymplecticBilin_eq_bot⟩
  by_contra hne; have hodd : Odd m := Nat.not_even_iff_odd.mp hne
  have hm1 : 1 ≤ m := by rcases hodd with ⟨k, hk⟩; omega
  have hmem : (fun _ : Fin m ↦ (1 : ZMod 2)) ∈ LinearMap.ker (offDiagSymplecticBilin m) :=
    LinearMap.mem_ker.mpr (LinearMap.ext fun v ↦ offDiagSymplecticForm_ones_left_of_odd hodd v)
  rw [hker, Submodule.mem_bot] at hmem; exact one_ne_zero (congr_fun hmem ⟨0, hm1⟩)

/-- `BooleanFunction.offDiagSymplecticBilin` is nondegenerate if and only if $m$ is even. -/
theorem nondegenerate_offDiagSymplecticBilin_iff :
    LinearMap.BilinForm.Nondegenerate (offDiagSymplecticBilin m) ↔ Even m := by
  refine ⟨fun hnd ↦ ?_, fun hm ↦ ⟨separatingLeft_offDiagSymplecticBilin hm,
    fun v hv ↦ separatingLeft_offDiagSymplecticBilin hm v fun u ↦ by
      rw [offDiagSymplecticBilin_apply, offDiagSymplecticForm_comm]; exact hv u⟩⟩
  rw [← ker_offDiagSymplecticBilin_eq_bot_iff, Submodule.eq_bot_iff]
  intro u hu; rw [LinearMap.mem_ker] at hu
  exact hnd.1 u fun v ↦ congr_arg (fun f : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2 ↦ f v) hu

/-- The symplectic dual transformation $a \mapsto \tilde{a} = (k \mapsto a_k + \ell_m(a))$. -/
def symplecticDualVec (a : Fin m → ZMod 2) : Fin m → ZMod 2 := fun k ↦ a k + allOnesForm a

/-- Definitional unfolding of `BooleanFunction.symplecticDualVec`. -/
theorem symplecticDualVec_def (a : Fin m → ZMod 2) :
    symplecticDualVec a = fun k ↦ a k + allOnesForm a := rfl

/-- Coordinatewise evaluation of `BooleanFunction.symplecticDualVec`:
$\tilde{a}_k = a_k + \ell_m(a)$. -/
@[simp, grind =] theorem symplecticDualVec_apply (a : Fin m → ZMod 2) (k : Fin m) :
    symplecticDualVec a k = a k + allOnesForm a := rfl

/-- For even $m$, `allOnesForm` is invariant under `symplecticDualVec`. -/
theorem allOnesForm_symplecticDualVec (hm : Even m) (a : Fin m → ZMod 2) :
    allOnesForm (symplecticDualVec a) = allOnesForm a := by
  simp only [allOnesForm, symplecticDualVec, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hm.natCast_zmod_two, zero_mul, add_zero]

/-- For even $m$, `BooleanFunction.symplecticDualVec` is an involution on $\mathbb{F}_2^m$. -/
@[simp, grind =] theorem symplecticDualVec_symplecticDualVec (hm : Even m) (v : Fin m → ZMod 2) :
    symplecticDualVec (symplecticDualVec v) = v := by
  ext k; rw [symplecticDualVec_apply, symplecticDualVec_apply, allOnesForm_symplecticDualVec hm,
    add_assoc, CharTwo.add_self_eq_zero, add_zero]

/-- Evaluating $\mathcal{B}_m(x, \tilde{a})$ yields $a \cdot x$ when $m$ is even. -/
@[simp, grind =]
theorem offDiagSymplecticForm_symplecticDualVec_right (hm : Even m) (x a : Fin m → ZMod 2) :
    offDiagSymplecticForm m x (symplecticDualVec a) = dotProduct a x := by
  rw [offDiagSymplecticForm_eq_allOnesForm_mul_add_dotProduct, allOnesForm_symplecticDualVec hm]
  have hdot : dotProduct x (symplecticDualVec a) =
      dotProduct a x + allOnesForm x * allOnesForm a := by
    calc dotProduct x (symplecticDualVec a) = ∑ k : Fin m, (a k * x k + x k * allOnesForm a) :=
        Finset.sum_congr rfl fun k _ ↦ by simp only [symplecticDualVec_apply]; ring
      _ = dotProduct a x + allOnesForm x * allOnesForm a := by
        rw [Finset.sum_add_distrib, ← Finset.sum_mul]; rfl
  rw [hdot, add_comm (dotProduct a x), ← add_assoc, CharTwo.add_self_eq_zero, zero_add]

/-- For even $m$, $x \mapsto a \cdot x$ is uniquely represented as $x \mapsto \mathcal{B}_m(x, v)$
by $v = \mathrm{symplecticDualVec}(a)$. -/
theorem existsUnique_offDiagSymplecticForm_eq_dotProduct (hm : Even m) (a : Fin m → ZMod 2) :
    ∃! v : Fin m → ZMod 2, ∀ x : Fin m → ZMod 2, offDiagSymplecticForm m x v = dotProduct a x := by
  refine ⟨symplecticDualVec a, fun x ↦ offDiagSymplecticForm_symplecticDualVec_right hm x a,
    fun v hv ↦ ?_⟩
  have hdiff (x : Fin m → ZMod 2) : offDiagSymplecticForm m (v + symplecticDualVec a) x = 0 := by
    rw [offDiagSymplecticForm_comm, offDiagSymplecticForm_add_right, hv x,
      offDiagSymplecticForm_symplecticDualVec_right hm x a, CharTwo.add_self_eq_zero]
  have hzero := (offDiagSymplecticForm_eq_zero_iff hm (v + symplecticDualVec a)).mp hdiff
  ext k; have hk := congr_fun hzero k; simp only [Pi.add_apply, Pi.zero_apply] at hk
  have hadd := congr_arg (fun z ↦ z + symplecticDualVec a k) hk
  rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd; exact hadd

end AssociatedSymplecticForm

section SymplecticGroupAndTransitivity
variable {m : ℕ}

/-- The off-diagonal symplectic group $\mathrm{Sp}(m, 2)$ of linear automorphisms preserving
`BooleanFunction.offDiagSymplecticForm`, realized as the canonical isometry group of
`BooleanFunction.offDiagSymplecticBilin`. -/
def offDiagSymplecticGroup (m : ℕ) : Subgroup ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :=
  (offDiagSymplecticBilin m).isometryGroup

/-- Definitional identification of `BooleanFunction.offDiagSymplecticGroup` with the canonical
isometry group of `BooleanFunction.offDiagSymplecticBilin`. -/
lemma offDiagSymplecticGroup_eq_isometryGroup :
    offDiagSymplecticGroup m = (offDiagSymplecticBilin m).isometryGroup := rfl

/-- Carrier characterization of `BooleanFunction.offDiagSymplecticGroup`. -/
theorem offDiagSymplecticGroup_def (m : ℕ) :
    (offDiagSymplecticGroup m : Set ((Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))) =
      {K | ∀ u v : Fin m → ZMod 2,
        offDiagSymplecticForm m (K u) (K v) = offDiagSymplecticForm m u v} := by
  ext K; exact LinearMap.mem_isometryGroup_iff

/-- A linear automorphism $K$ belongs to `BooleanFunction.offDiagSymplecticGroup` if and only if
it preserves `BooleanFunction.offDiagSymplecticForm`. -/
@[simp, grind =]
theorem mem_offDiagSymplecticGroup_iff {K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)} :
    K ∈ offDiagSymplecticGroup m ↔
      ∀ u v : Fin m → ZMod 2, offDiagSymplecticForm m (K u) (K v) = offDiagSymplecticForm m u v :=
  LinearMap.mem_isometryGroup_iff

private lemma weightModFourBool_comp_add_polarization {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2))
    (u v : Fin m → ZMod 2) :
    (weightModFourBool i₁ i₂ (K (u + v)) + weightModFourBool i₁ i₂ (u + v)) +
      (weightModFourBool i₁ i₂ (K u) + weightModFourBool i₁ i₂ u) +
      (weightModFourBool i₁ i₂ (K v) + weightModFourBool i₁ i₂ v) =
      offDiagSymplecticForm m (K u) (K v) + offDiagSymplecticForm m u v := by
  rw [← weightModFourBilin_eq_offDiagSymplecticForm hi (K u) (K v),
    ← weightModFourBilin_eq_offDiagSymplecticForm hi u v, map_add,
    weightModFourBilin_def, weightModFourBilin_def]
  generalize weightModFourBool i₁ i₂ (K u + K v) = a1, weightModFourBool i₁ i₂ (u + v) = a2,
    weightModFourBool i₁ i₂ (K u) = b1, weightModFourBool i₁ i₂ u = b2,
    weightModFourBool i₁ i₂ (K v) = c1, weightModFourBool i₁ i₂ v = c2,
    weightModFourConst i₁ i₂ = e
  rw [show a1 + b1 + c1 + e + (a2 + b2 + c2 + e) =
      (a1 + a2 + (b1 + b2) + (c1 + c2)) + (e + e) by ring,
    CharTwo.add_self_eq_zero, add_zero]

/-- For $i_1 - i_2 \in \{1, 3\}$, $K \in \mathrm{Sp}(m, 2)$ iff $x \mapsto f_{i_1, i_2}(K x) +
f_{i_1, i_2}(x)$ is $\mathbb{F}_2$-linear. -/
theorem mem_offDiagSymplecticGroup_iff_exists_linear {i₁ i₂ : ZMod 4}
    (hi : i₁ - i₂ = 1 ∨ i₁ - i₂ = 3) (K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2)) :
    K ∈ offDiagSymplecticGroup m ↔
      ∃ ℓ : (Fin m → ZMod 2) →ₗ[ZMod 2] ZMod 2,
        ∀ x : Fin m → ZMod 2, weightModFourBool i₁ i₂ (K x) + weightModFourBool i₁ i₂ x = ℓ x := by
  rw [mem_offDiagSymplecticGroup_iff]
  constructor
  · intro hK
    refine ⟨{
      toFun := fun x ↦ weightModFourBool i₁ i₂ (K x) + weightModFourBool i₁ i₂ x
      map_add' := fun u v ↦ ?_
      map_smul' := fun c x ↦ by
        by_cases hc : c = 0
        · rw [hc, RingHom.id_apply, zero_smul, map_zero, CharTwo.add_self_eq_zero, zero_smul]
        · rw [zmod_two_ne_zero_iff.mp hc, RingHom.id_apply, one_smul, one_smul]
    }, fun _ ↦ rfl⟩
    have hpol := weightModFourBool_comp_add_polarization hi K u v
    rw [hK u v, CharTwo.add_self_eq_zero] at hpol
    generalize weightModFourBool i₁ i₂ (K (u + v)) + weightModFourBool i₁ i₂ (u + v) = a at hpol ⊢
    generalize weightModFourBool i₁ i₂ (K u) + weightModFourBool i₁ i₂ u = b at hpol ⊢
    generalize weightModFourBool i₁ i₂ (K v) + weightModFourBool i₁ i₂ v = d at hpol ⊢
    have hadd : a + b + d + (b + d) = 0 + (b + d) := congr_arg (fun z ↦ z + (b + d)) hpol
    rw [show a + b + d + (b + d) = a + (b + b) + (d + d) by ring, CharTwo.add_self_eq_zero,
      CharTwo.add_self_eq_zero, add_zero, add_zero, zero_add] at hadd
    exact hadd
  · rintro ⟨ℓ, hℓ⟩ u v
    have hpol := weightModFourBool_comp_add_polarization hi K u v
    rw [hℓ (u + v), hℓ u, hℓ v, map_add] at hpol
    have hzero : ℓ u + ℓ v + ℓ u + ℓ v = 0 := by
      rw [show ℓ u + ℓ v + ℓ u + ℓ v = (ℓ u + ℓ u) + (ℓ v + ℓ v) by ring,
        CharTwo.add_self_eq_zero, CharTwo.add_self_eq_zero, add_zero]
    rw [hzero] at hpol
    have hadd : offDiagSymplecticForm m (K u) (K v) + offDiagSymplecticForm m u v +
        offDiagSymplecticForm m u v = 0 + offDiagSymplecticForm m u v :=
      congr_arg (fun z ↦ z + offDiagSymplecticForm m u v) hpol.symm
    rw [add_assoc, CharTwo.add_self_eq_zero, add_zero, zero_add] at hadd; exact hadd

/-- Symplectic transvection $T_w(x) = x + \mathcal{B}_m(x, w)\, w$ along $w \in \mathbb{F}_2^m$,
realized as the unit-parameter symplectic transvection of
`BooleanFunction.offDiagSymplecticBilin`. -/
def symplecticTransvection (m : ℕ) (w : Fin m → ZMod 2) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  (isAlt_offDiagSymplecticBilin m).symplecticTransvection w 1

/-- Definitional unfolding of `BooleanFunction.symplecticTransvection`. -/
theorem symplecticTransvection_def (m : ℕ) (w : Fin m → ZMod 2) :
    symplecticTransvection m w =
      (isAlt_offDiagSymplecticBilin m).symplecticTransvection w 1 := rfl

/-- Evaluating `BooleanFunction.symplecticTransvection` on $x \in \mathbb{F}_2^m$. -/
@[simp, grind =] theorem symplecticTransvection_apply (w x : Fin m → ZMod 2) :
    symplecticTransvection m w x = x + offDiagSymplecticForm m x w • w := by
  rw [symplecticTransvection_def, LinearMap.BilinForm.symplecticTransvection_apply, one_mul,
    offDiagSymplecticBilin_apply, offDiagSymplecticForm_comm]

/-- Every symplectic transvection over $\mathbb{F}_2$ is involutive. -/
@[simp, grind =] theorem symplecticTransvection_symm (w : Fin m → ZMod 2) :
    (symplecticTransvection m w).symm = symplecticTransvection m w := by
  rw [symplecticTransvection_def, LinearMap.BilinForm.symplecticTransvection_symm,
    show (-1 : ZMod 2) = 1 by decide]

/-- Every symplectic transvection $T_w$ belongs to `BooleanFunction.offDiagSymplecticGroup`. -/
theorem symplecticTransvection_mem_offDiagSymplecticGroup (w : Fin m → ZMod 2) :
    symplecticTransvection m w ∈ offDiagSymplecticGroup m :=
  LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
    (isAlt_offDiagSymplecticBilin m) w 1

/-- If $\mathcal{B}_m(u, v) = 1$, then $T_{u+v}(u) = v$. -/
theorem symplecticTransvection_add_apply_left {u v : Fin m → ZMod 2}
    (h : offDiagSymplecticForm m u v = 1) : symplecticTransvection m (u + v) u = v := by
  have hsub : v - u = u + v := by
    ext k; rw [Pi.sub_apply, Pi.add_apply, sub_eq_add_neg, CharTwo.neg_eq, add_comm]
  have hvu : offDiagSymplecticBilin m v u = 1 := by
    rw [offDiagSymplecticBilin_apply, offDiagSymplecticForm_comm, h]
  simpa [symplecticTransvection_def, hsub, hvu] using
    LinearMap.BilinForm.symplecticTransvection_sub_inv_apply (isAlt_offDiagSymplecticBilin m)
      (x := u) (y := v) (by rw [offDiagSymplecticBilin_apply, h]; exact one_ne_zero)

/-- Elementary coordinate transvection $E_{i, j}(x) = x + x_i e_j$ for distinct $i \ne j$,
realized via `LinearEquiv.transvection`. -/
def elemTransvection (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2) :=
  LinearEquiv.transvection
    (f := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin m ↦ ZMod 2) i)
    (v := Pi.single j (1 : ZMod 2)) (by simp [hij])

/-- Definitional unfolding of `BooleanFunction.elemTransvection`. -/
theorem elemTransvection_def (m : ℕ) (i j : Fin m) (hij : i ≠ j) :
    elemTransvection m i j hij =
      LinearEquiv.transvection
        (f := LinearMap.proj (R := ZMod 2) (φ := fun _ : Fin m ↦ ZMod 2) i)
        (v := Pi.single j (1 : ZMod 2)) (by simp [hij]) := rfl

/-- Evaluating `BooleanFunction.elemTransvection` on $x \in \mathbb{F}_2^m$. -/
@[simp, grind =] theorem elemTransvection_apply (i j : Fin m) (hij : i ≠ j) (x : Fin m → ZMod 2) :
    elemTransvection m i j hij x = x + x i • Pi.single j 1 := rfl

/-- Every elementary coordinate transvection over $\mathbb{F}_2$ is involutive. -/
@[simp, grind =] theorem elemTransvection_symm (i j : Fin m) (hij : i ≠ j) :
    (elemTransvection m i j hij).symm = elemTransvection m i j hij := by
  ext x k
  rw [elemTransvection_def, LinearEquiv.transvection.symm_eq (hv' := by simp [hij]),
    LinearEquiv.transvection.apply, LinearEquiv.transvection.apply]
  simp [CharTwo.neg_eq]

/-- Whenever `Fin m` contains a third coordinate $k$ distinct from $i$ and $j$,
`elemTransvection m i j hij` does not belong to `offDiagSymplecticGroup m`. -/
theorem elemTransvection_notMem_offDiagSymplecticGroup {i j k : Fin m} (hij : i ≠ j)
    (hik : i ≠ k) (hjk : j ≠ k) : elemTransvection m i j hij ∉ offDiagSymplecticGroup m := by
  rw [mem_offDiagSymplecticGroup_iff]; intro h
  have hspec := h (Pi.single i 1) (Pi.single k 1)
  have hei : elemTransvection m i j hij (Pi.single i 1) = Pi.single i 1 + Pi.single j 1 := by
    simp [elemTransvection_apply]
  have hek : elemTransvection m i j hij (Pi.single k 1) = Pi.single k 1 := by
    simp [elemTransvection_apply, Pi.single_eq_of_ne hik]
  have hik1 : offDiagSymplecticForm m (Pi.single i 1) (Pi.single k 1) = 1 := by
    rw [offDiagSymplecticForm_single_right, allOnesForm_single, Pi.single_eq_of_ne hik.symm,
      add_zero]
  have hjk1 : offDiagSymplecticForm m (Pi.single j 1) (Pi.single k 1) = 1 := by
    rw [offDiagSymplecticForm_single_right, allOnesForm_single, Pi.single_eq_of_ne hjk.symm,
      add_zero]
  rw [hei, hek, offDiagSymplecticForm_add_left, hik1, hjk1,
    CharTwo.add_self_eq_zero] at hspec
  exact zero_ne_one hspec

/-- For $m \ge 3$, $\mathrm{Sp}(m, 2)$ is a proper subgroup of $\mathrm{GL}(m, \mathbb{F}_2)$. -/
theorem exists_notMem_offDiagSymplecticGroup (hm : 3 ≤ m) :
    ∃ K : (Fin m → ZMod 2) ≃ₗ[ZMod 2] (Fin m → ZMod 2), K ∉ offDiagSymplecticGroup m :=
  ⟨elemTransvection m ⟨0, by omega⟩ ⟨1, by omega⟩ (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)),
    elemTransvection_notMem_offDiagSymplecticGroup (k := ⟨2, by omega⟩)
      (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 1)) (Fin.ne_of_val_ne (by decide : (0 : ℕ) ≠ 2))
      (Fin.ne_of_val_ne (by decide : (1 : ℕ) ≠ 2))⟩

private lemma exists_offDiagSymplecticForm_eq_one (hm : Even m) {u : Fin m → ZMod 2} (hu : u ≠ 0) :
    ∃ w : Fin m → ZMod 2, offDiagSymplecticForm m u w = 1 := by
  by_contra! h
  exact hu (separatingLeft_offDiagSymplecticBilin hm u fun w ↦ zmod_two_eq_zero_of_ne_one (h w))

private lemma exists_common_offDiagSymplecticForm_eq_one {u v w₁ w₂ : Fin m → ZMod 2}
    (hw₁ : offDiagSymplecticForm m u w₁ = 1) (hw₂ : offDiagSymplecticForm m v w₂ = 1) :
    ∃ z : Fin m → ZMod 2, (z = w₁ ∨ z = w₂ ∨ z = w₁ + w₂) ∧
      offDiagSymplecticForm m u z = 1 ∧ offDiagSymplecticForm m v z = 1 := by
  by_cases hvw₁ : offDiagSymplecticForm m v w₁ = 1
  · exact ⟨w₁, Or.inl rfl, hw₁, hvw₁⟩
  · by_cases huw₂ : offDiagSymplecticForm m u w₂ = 1
    · exact ⟨w₂, Or.inr (Or.inl rfl), huw₂, hw₂⟩
    · have hvw₁0 : offDiagSymplecticForm m v w₁ = 0 := zmod_two_eq_zero_of_ne_one hvw₁
      have huw₂0 : offDiagSymplecticForm m u w₂ = 0 := zmod_two_eq_zero_of_ne_one huw₂
      exact ⟨w₁ + w₂, Or.inr (Or.inr rfl),
        by rw [offDiagSymplecticForm_add_right, hw₁, huw₂0, add_zero],
        by rw [offDiagSymplecticForm_add_right, hvw₁0, hw₂, zero_add]⟩

private lemma exists_offDiagSymplecticForm_eq_one_and_zero (hm : Even m) {v w : Fin m → ZMod 2}
    (hw : w ≠ 0) (hne : v ≠ w) :
    ∃ x : Fin m → ZMod 2, offDiagSymplecticForm m w x = 1 ∧ offDiagSymplecticForm m v x = 0 := by
  obtain ⟨x, hwx, hsum⟩ := LinearMap.BilinForm.exists_apply_ne_zero_and_apply_ne_zero
    (isAlt_offDiagSymplecticBilin m) (separatingLeft_offDiagSymplecticBilin hm)
    hw (sub_ne_zero.mpr hne)
  have hwx1 : offDiagSymplecticForm m w x = 1 := zmod_two_ne_zero_iff.mp hwx
  refine ⟨x, hwx1, zmod_two_eq_zero_of_ne_one fun hvx1 ↦ hsum ?_⟩
  rw [map_sub, offDiagSymplecticBilin_apply, offDiagSymplecticBilin_apply,
    offDiagSymplecticForm_comm x v, offDiagSymplecticForm_comm x w, hvx1, hwx1, sub_self]

/-- Transitivity of $\mathrm{Sp}(m, 2)$ on nonzero vectors for even $m$. -/
theorem exists_mem_offDiagSymplecticGroup_apply_eq (hm : Even m) {u v : Fin m → ZMod 2}
    (hu : u ≠ 0) (hv : v ≠ 0) : ∃ K ∈ offDiagSymplecticGroup m, K u = v := by
  obtain ⟨w₁, w₂, c₁, c₂, hK⟩ :=
    LinearMap.BilinForm.exists_mul_symplecticTransvection_apply_eq
      (isAlt_offDiagSymplecticBilin m) (separatingLeft_offDiagSymplecticBilin hm) hu hv
  exact ⟨_, mul_mem
    (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
      (isAlt_offDiagSymplecticBilin m) w₁ c₁)
    (LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
      (isAlt_offDiagSymplecticBilin m) w₂ c₂), hK⟩

/-- Transitivity of $\mathrm{Sp}(m, 2)$ on hyperbolic pairs for even $m$. -/
theorem exists_mem_offDiagSymplecticGroup_apply_pair_eq_of_symplectic_one (hm : Even m)
    {u₁ u₂ v₁ v₂ : Fin m → ZMod 2}
    (hu : offDiagSymplecticForm m u₁ u₂ = 1) (hv : offDiagSymplecticForm m v₁ v₂ = 1) :
    ∃ K ∈ offDiagSymplecticGroup m, K u₁ = v₁ ∧ K u₂ = v₂ := by
  obtain ⟨L, -, h₁, h₂⟩ :=
    LinearMap.BilinForm.exists_list_symplecticTransvection_hyperbolic_pair
      (isAlt_offDiagSymplecticBilin m) (separatingLeft_offDiagSymplecticBilin hm) hu hv
  refine ⟨_, ?_, h₁, h₂⟩
  rw [offDiagSymplecticGroup_eq_isometryGroup]
  refine Subgroup.list_prod_mem _ fun g hg ↦ ?_
  rcases List.mem_map.mp hg with ⟨⟨w, c⟩, _, rfl⟩
  exact LinearMap.BilinForm.symplecticTransvection_mem_isometryGroup
    (isAlt_offDiagSymplecticBilin m) w c

/-- Transitivity of $\mathrm{Sp}(m, 2)$ on orthogonal distinct nonzero pairs for even $m$. -/
theorem exists_mem_offDiagSymplecticGroup_apply_pair_eq_of_symplectic_zero (hm : Even m)
    {u₁ u₂ v₁ v₂ : Fin m → ZMod 2}
    (hu₁ : u₁ ≠ 0) (hu₂ : u₂ ≠ 0) (hne_u : u₁ ≠ u₂) (hu : offDiagSymplecticForm m u₁ u₂ = 0)
    (hv₁ : v₁ ≠ 0) (hv₂ : v₂ ≠ 0) (hne_v : v₁ ≠ v₂) (hv : offDiagSymplecticForm m v₁ v₂ = 0) :
    ∃ K ∈ offDiagSymplecticGroup m, K u₁ = v₁ ∧ K u₂ = v₂ := by
  rcases exists_mem_offDiagSymplecticGroup_apply_eq hm hu₁ hv₁ with ⟨K₁, hK₁, hK₁u₁⟩
  let u₂' := K₁ u₂
  have hu₂' : u₂' ≠ 0 := fun h ↦ hu₂ (K₁.injective (h.trans (map_zero K₁).symm))
  have hne_u' : v₁ ≠ u₂' := fun h ↦ hne_u (K₁.injective (hK₁u₁.trans h))
  have hu' : offDiagSymplecticForm m v₁ u₂' = 0 := by
    rw [← hK₁u₁, (mem_offDiagSymplecticGroup_iff.mp hK₁) u₁ u₂, hu]
  rcases exists_offDiagSymplecticForm_eq_one_and_zero hm hu₂' hne_u' with ⟨x₁, hx₁u, hx₁v₁⟩
  rcases exists_offDiagSymplecticForm_eq_one_and_zero hm hv₂ hne_v with ⟨x₂, hx₂v, hx₂v₁⟩
  rcases exists_common_offDiagSymplecticForm_eq_one hx₁u hx₂v with ⟨z, hz_mem, hzu, hzv⟩
  have hzv₁ : offDiagSymplecticForm m v₁ z = 0 := by
    rcases hz_mem with rfl | rfl | rfl
    · exact hx₁v₁
    · exact hx₂v₁
    · rw [offDiagSymplecticForm_add_right, hx₁v₁, hx₂v₁, add_zero]
  have hzv_comm : offDiagSymplecticForm m z v₂ = 1 := by rw [offDiagSymplecticForm_comm, hzv]
  have hfix1 : symplecticTransvection m (u₂' + z) v₁ = v₁ :=
    LinearMap.BilinForm.symplecticTransvection_apply_eq_self (isAlt_offDiagSymplecticBilin m) 1
      (by rw [offDiagSymplecticBilin_apply, offDiagSymplecticForm_comm,
        offDiagSymplecticForm_add_right, hu', hzv₁, add_zero])
  have hfix2 : symplecticTransvection m (z + v₂) v₁ = v₁ :=
    LinearMap.BilinForm.symplecticTransvection_apply_eq_self (isAlt_offDiagSymplecticBilin m) 1
      (by rw [offDiagSymplecticBilin_apply, offDiagSymplecticForm_comm,
        offDiagSymplecticForm_add_right, hzv₁, hv, add_zero])
  refine ⟨symplecticTransvection m (z + v₂) * (symplecticTransvection m (u₂' + z) * K₁),
    Subgroup.mul_mem _ (symplecticTransvection_mem_offDiagSymplecticGroup _)
      (Subgroup.mul_mem _ (symplecticTransvection_mem_offDiagSymplecticGroup _) hK₁),
    by simp only [mul_apply_eq_comp, hK₁u₁, hfix1, hfix2], ?_⟩
  simp only [mul_apply_eq_comp, u₂', symplecticTransvection_add_apply_left hzu,
    symplecticTransvection_add_apply_left hzv_comm]

private lemma card_filter_offDiagSymplecticForm_eq_zero_eq_card_filter_eq_one (hm : Even m)
    {x : Fin m → ZMod 2} (hx : x ≠ 0) :
    #{y : Fin m → ZMod 2 | offDiagSymplecticForm m x y = 0} =
      #{y : Fin m → ZMod 2 | offDiagSymplecticForm m x y = 1} := by
  rcases exists_offDiagSymplecticForm_eq_one hm hx with ⟨w, hx_w⟩
  refine Finset.card_bij (fun y _ ↦ y + w) (fun y hy ↦ ?_) (fun _ _ _ _ h ↦ add_right_cancel h)
    (fun z hz ↦ ?_)
  · simp only [mem_filter, mem_univ, true_and] at hy ⊢
    rw [offDiagSymplecticForm_add_right, hy, hx_w, zero_add]
  · simp only [mem_filter, mem_univ, true_and] at hz
    refine ⟨z + w, ?_, by ext i; simp [add_assoc, CharTwo.add_self_eq_zero]⟩
    simp only [mem_filter, mem_univ, true_and]
    rw [offDiagSymplecticForm_add_right, hz, hx_w, CharTwo.add_self_eq_zero]

/-- For even $m$ and nonzero $x \in \mathbb{F}_2^m$,
$|\{y \in \mathbb{F}_2^m \mid \mathcal{B}_m(x, y) = 1\}| = 2^{m-1}$. -/
theorem card_filter_offDiagSymplecticForm_eq_one (hm : Even m) {x : Fin m → ZMod 2}
    (hx : x ≠ 0) : #{y : Fin m → ZMod 2 | offDiagSymplecticForm m x y = 1} = 2 ^ (m - 1) := by
  have hm1 : 1 ≤ m := Nat.pos_of_ne_zero fun h ↦ hx (by subst h; exact Subsingleton.elim _ _)
  have hbij := card_filter_offDiagSymplecticForm_eq_zero_eq_card_filter_eq_one hm hx
  have hnot : univ.filter (fun y : Fin m → ZMod 2 ↦ ¬ offDiagSymplecticForm m x y = 0) =
      univ.filter (fun y : Fin m → ZMod 2 ↦ offDiagSymplecticForm m x y = 1) := by
    ext y; simp [zmod_two_ne_zero_iff]
  have hsum := Finset.card_filter_add_card_filter_not
    (fun y : Fin m → ZMod 2 ↦ offDiagSymplecticForm m x y = 0)
    (s := (univ : Finset (Fin m → ZMod 2)))
  rw [hnot, hbij, card_univ, Fintype.card_fun, ZMod.card, Fintype.card_fin] at hsum
  have hpow : 2 ^ m = 2 ^ (m - 1) + 2 ^ (m - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hm1, pow_succ, mul_two]
  omega

/-- For even $m$ and nonzero $x \in \mathbb{F}_2^m$,
$|\{y \in \mathbb{F}_2^m \mid \mathcal{B}_m(x, y) = 0\}| = 2^{m-1}$. -/
theorem card_filter_offDiagSymplecticForm_eq_zero (hm : Even m) {x : Fin m → ZMod 2}
    (hx : x ≠ 0) : #{y : Fin m → ZMod 2 | offDiagSymplecticForm m x y = 0} = 2 ^ (m - 1) := by
  rw [card_filter_offDiagSymplecticForm_eq_zero_eq_card_filter_eq_one hm hx,
    card_filter_offDiagSymplecticForm_eq_one hm hx]

/-- For even $m$ and nonzero $x \in \mathbb{F}_2^m$,
$|\{y \notin \{0, x\} \mid \mathcal{B}_m(x, y) = 1\}| = 2^{m-1}$. -/
theorem card_filter_ne_zero_ne_self_offDiagSymplecticForm_eq_one (hm : Even m)
    {x : Fin m → ZMod 2} (hx : x ≠ 0) :
    #{y : Fin m → ZMod 2 | y ≠ 0 ∧ y ≠ x ∧ offDiagSymplecticForm m x y = 1} = 2 ^ (m - 1) := by
  have hset :
      univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0 ∧ y ≠ x ∧ offDiagSymplecticForm m x y = 1) =
        univ.filter (fun y : Fin m → ZMod 2 ↦ offDiagSymplecticForm m x y = 1) := by
    ext y; simp only [mem_filter, mem_univ, true_and]
    refine ⟨fun h ↦ h.2.2, fun h ↦ ⟨?_, ?_, h⟩⟩
    · rintro rfl; rw [offDiagSymplecticForm_zero_right] at h; exact zero_ne_one h
    · rintro rfl; rw [offDiagSymplecticForm_self] at h; exact zero_ne_one h
  rw [hset, card_filter_offDiagSymplecticForm_eq_one hm hx]

/-- For even $m$ and nonzero $x \in \mathbb{F}_2^m$,
$|\{y \notin \{0, x\} \mid \mathcal{B}_m(x, y) = 0\}| = 2^{m-1} - 2$. -/
theorem card_filter_ne_zero_ne_self_offDiagSymplecticForm_eq_zero (hm : Even m)
    {x : Fin m → ZMod 2} (hx : x ≠ 0) :
    #{y : Fin m → ZMod 2 | y ≠ 0 ∧ y ≠ x ∧ offDiagSymplecticForm m x y = 0} = 2 ^ (m - 1) - 2 := by
  have hset :
      univ.filter (fun y : Fin m → ZMod 2 ↦ y ≠ 0 ∧ y ≠ x ∧ offDiagSymplecticForm m x y = 0) =
        ((univ.filter (fun y : Fin m → ZMod 2 ↦
          offDiagSymplecticForm m x y = 0)).erase x).erase 0 := by
    ext y; simp only [mem_filter, mem_univ, true_and, mem_erase]
  have hxS₀ : x ∈ univ.filter (fun y : Fin m → ZMod 2 ↦ offDiagSymplecticForm m x y = 0) := by
    simp [offDiagSymplecticForm_self]
  have h0S₀ : (0 : Fin m → ZMod 2) ∈
      (univ.filter (fun y : Fin m → ZMod 2 ↦ offDiagSymplecticForm m x y = 0)).erase x := by
    simp [hx.symm]
  rw [hset, card_erase_of_mem h0S₀, card_erase_of_mem hxS₀,
    card_filter_offDiagSymplecticForm_eq_zero hm hx]
  omega

/-- For even $m \ge 4$, distinct nonzero orthogonal vectors $u_1, u_2$ exist. -/
theorem exists_ne_zero_ne_self_offDiagSymplecticForm_eq_zero (hm : Even m) (hm4 : 4 ≤ m) :
    ∃ u₁ u₂ : Fin m → ZMod 2,
      u₁ ≠ 0 ∧ u₂ ≠ 0 ∧ u₁ ≠ u₂ ∧ offDiagSymplecticForm m u₁ u₂ = 0 := by
  let u₁ : Fin m → ZMod 2 := Pi.single ⟨0, by omega⟩ 1
  have hu₁ : u₁ ≠ 0 := fun h0 ↦ by have h := congr_fun h0 ⟨0, by omega⟩; simp [u₁] at h
  have hcard := card_filter_ne_zero_ne_self_offDiagSymplecticForm_eq_zero hm hu₁
  have hpos : 0 < #{y : Fin m → ZMod 2 | y ≠ 0 ∧ y ≠ u₁ ∧ offDiagSymplecticForm m u₁ y = 0} := by
    rw [hcard]
    have hpow : 2 ^ 3 ≤ 2 ^ (m - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  rcases Finset.card_pos.mp hpos with ⟨u₂, hu₂⟩
  simp only [mem_filter, mem_univ, true_and] at hu₂
  exact ⟨u₁, u₂, hu₁, hu₂.1, hu₂.2.1.symm, hu₂.2.2⟩

end SymplecticGroupAndTransitivity

end BooleanFunction
