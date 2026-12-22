module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import Mathlib.LinearAlgebra.Matrix.Trace

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Matrix.Basis
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Generalized Gell-Mann Matrices and the $\mathfrak{su}(N)$ Basis

This module axiomatizes orthogonal traceless Hermitian $\mathfrak{su}(N)$ generator families
`Matrix.IsSUNGeneratorFamily`, constructs the canonical generalized Gell-Mann matrices
`Matrix.gellMann`, establishes the Bloch / Frobenius matrix expansion together with the totally
antisymmetric and totally symmetric structure constants, and proves the $\mathfrak{su}(N)$
completeness and quadratic Casimir identities.

## Main declarations

* `Matrix.IsSUNGeneratorFamily`, `Matrix.isSUNGeneratorFamily_def`,
  `Matrix.isSUNGeneratorFamily_iff`, `Matrix.IsSUNGeneratorFamily.trace_mul_eq_ite`:
  axiomatic characterization of $N^2 - 1$ traceless Hermitian matrices satisfying
  $\mathrm{Tr}(T_a T_b) = 2\delta_{ab}$.
* `Matrix.gellMann`, `Matrix.isHermitian_gellMann`, `Matrix.trace_gellMann`,
  `Matrix.trace_gellMann_mul_self`, `Matrix.trace_gellMann_mul_ne`,
  `Matrix.isSUNGeneratorFamily_gellMann`: explicit construction of the $N^2 - 1$ generalized
  Gell-Mann matrices from symmetric off-diagonal, antisymmetric off-diagonal, and Cartan
  diagonal blocks, with concrete $N = 2$ (Pauli) and $N = 3$ sanity checks.
* `Matrix.IsSUNGeneratorFamily.linearIndependent_option`, `Matrix.IsSUNGeneratorFamily.basis`,
  `Matrix.bloch_expansion`, `Matrix.IsHermitian.im_trace_mul_eq_zero`,
  `Matrix.IsHermitian.coe_re_trace_mul`, `Matrix.trace_mul_eq_bloch`: basis property of
  $\{I\} \cup \{T_a\}$, Bloch coordinate expansion, realness of Hermitian trace pairings, and
  trace product expansion.
* `Matrix.sunAntisymConst`, `Matrix.sunSymConst`, `Matrix.commutator_eq_sum_sunAntisymConst`,
  `Matrix.anticommutator_eq_sum_sunSymConst`: totally antisymmetric ($f_{abc}$) and totally
  symmetric ($d_{abc}$) structure constants and Lie / Jordan bracket expansions.
* `Matrix.sum_mul_mul_eq_of_isSUNGeneratorFamily`,
  `Matrix.sum_sq_eq_of_isSUNGeneratorFamily`: the $\mathfrak{su}(N)$ completeness identity
  $\sum_a T_a X T_a = 2(\mathrm{Tr}(X) I - N^{-1} X)$ and quadratic Casimir sum
  $\sum_a T_a^2 = 2(N - N^{-1}) I$.

## References

* Dorje C. Brody, Rishindra Melanathuru, *Decoherence from universal tomographic measurements*,
  arXiv:2511.07369 (2025) (source licensed under CC BY 4.0).
-/

public section

open scoped ComplexConjugate Matrix

namespace Matrix

/-! ### 1. $\mathfrak{su}(N)$ Generator Families -/

section SUNGeneratorFamily

/-- A family `T : ι → Matrix m m ℂ` is an **`𝔰𝔲(N)` generator family** if
`Fintype.card ι + 1 = Fintype.card m ^ 2`, each `T a` is Hermitian and traceless,
`(T a * T a).trace = 2` for all `a`, and `(T a * T b).trace = 0` whenever `a ≠ b`. -/
def IsSUNGeneratorFamily {m ι : Type*} [Fintype m] [Fintype ι] (T : ι → Matrix m m ℂ) : Prop :=
  Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
    (∀ a, (T a).IsHermitian) ∧
    (∀ a, (T a).trace = 0) ∧
    (∀ a, (T a * T a).trace = 2) ∧
    (∀ a b, a ≠ b → (T a * T b).trace = 0)

/-- Definitional equality for `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_def {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T =
      (Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0)) := by
  rfl

/-- Characterization of `Matrix.IsSUNGeneratorFamily`. -/
theorem isSUNGeneratorFamily_iff {m ι : Type*} [Fintype m] [Fintype ι]
    (T : ι → Matrix m m ℂ) :
    IsSUNGeneratorFamily T ↔
      Fintype.card ι + 1 = Fintype.card m ^ 2 ∧
        (∀ a, (T a).IsHermitian) ∧
        (∀ a, (T a).trace = 0) ∧
        (∀ a, (T a * T a).trace = 2) ∧
        (∀ a b, a ≠ b → (T a * T b).trace = 0) := by
  rfl

namespace IsSUNGeneratorFamily

variable {m ι : Type*} [Fintype m] [Fintype ι] {T : ι → Matrix m m ℂ}

/-- Cardinality relation `|ι| + 1 = |m| ^ 2` for an `𝔰𝔲(N)` generator family. -/
theorem card_add_one (hT : IsSUNGeneratorFamily T) :
    Fintype.card ι + 1 = Fintype.card m ^ 2 := by
  exact hT.1

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is Hermitian. -/
theorem isHermitian (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).IsHermitian := by
  exact hT.2.1 a

/-- Each generator `T a` in an `𝔰𝔲(N)` generator family is traceless. -/
@[simp]
theorem trace_eq_zero (hT : IsSUNGeneratorFamily T) (a : ι) : (T a).trace = 0 := by
  exact hT.2.2.1 a

/-- Self-product trace normalization `(T a * T a).trace = 2`. -/
@[simp]
theorem trace_mul_self (hT : IsSUNGeneratorFamily T) (a : ι) : (T a * T a).trace = 2 := by
  exact hT.2.2.2.1 a

/-- Orthogonality `(T a * T b).trace = 0` for distinct indices `a ≠ b`. -/
theorem trace_mul_of_ne (hT : IsSUNGeneratorFamily T) {a b : ι} (hab : a ≠ b) :
    (T a * T b).trace = 0 := by
  exact hT.2.2.2.2 a b hab

/-- Unified orthogonality formula `(T a * T b).trace = if a = b then 2 else 0`. -/
theorem trace_mul_eq_ite [DecidableEq ι] (hT : IsSUNGeneratorFamily T) (a b : ι) :
    (T a * T b).trace = if a = b then 2 else 0 := by
  split_ifs with h
  · subst h
    exact hT.trace_mul_self a
  · exact hT.trace_mul_of_ne h

end IsSUNGeneratorFamily

end SUNGeneratorFamily

/-! ### 2. Explicit Generalized Gell-Mann Matrices -/

section GellMannConstruction

private def strictPairFinValAux {N : ℕ} (p : {p : Fin N × Fin N // p.1 < p.2}) :
    {k : ℕ // k < N.choose 2} :=
  ⟨p.val.2.val.choose 2 + p.val.1.val, by
    have hij : p.val.1.val < p.val.2.val := p.property
    have hjN : p.val.2.val + 1 ≤ N := p.val.2.isLt
    have hsucc : p.val.2.val.choose 2 + p.val.2.val = (p.val.2.val + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have hle : (p.val.2.val + 1).choose 2 ≤ N.choose 2 := Nat.choose_le_choose 2 hjN
    omega⟩

private def strictPairFinVal {N : ℕ} (p : {p : Fin N × Fin N // p.1 < p.2}) :
    Fin (N.choose 2) :=
  ⟨(strictPairFinValAux p).val, (strictPairFinValAux p).property⟩

private lemma strictPairFinVal_injective (N : ℕ) :
    Function.Injective (strictPairFinVal (N := N)) := by
  rintro ⟨⟨i₁, j₁⟩, hij₁⟩ ⟨⟨i₂, j₂⟩, hij₂⟩ h
  have hv : j₁.val.choose 2 + i₁.val = j₂.val.choose 2 + i₂.val :=
    congrArg Fin.val h
  rcases lt_trichotomy j₁.val j₂.val with hj | hj | hj
  · have hsucc : j₁.val.choose 2 + j₁.val = (j₁.val + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have hle : (j₁.val + 1).choose 2 ≤ j₂.val.choose 2 := Nat.choose_le_choose 2 hj
    have hi₁ : i₁.val < j₁.val := hij₁
    omega
  · rw [hj] at hv
    have hi : i₁ = i₂ := Fin.ext (by omega)
    have hj' : j₁ = j₂ := Fin.ext hj
    subst hi
    subst hj'
    rfl
  · have hsucc : j₂.val.choose 2 + j₂.val = (j₂.val + 1).choose 2 := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right]
      ring
    have hle : (j₂.val + 1).choose 2 ≤ j₁.val.choose 2 := Nat.choose_le_choose 2 hj
    have hi₂ : i₂.val < j₂.val := hij₂
    omega

private lemma card_strictPair (N : ℕ) :
    Fintype.card {p : Fin N × Fin N // p.1 < p.2} = N.choose 2 := by
  have hfilter : Fintype.card {p : Fin N × Fin N // p.1 < p.2} =
      ({p ∈ (Finset.univ : Finset (Fin N)) ×ˢ (Finset.univ : Finset (Fin N)) |
        p.1 < p.2}).card := by
    rw [Fintype.card_subtype, Finset.univ_product_univ]
  rw [hfilter, Finset.card_product_filter_lt, Finset.card_univ, Fintype.card_fin]

private noncomputable def strictPairEquiv (N : ℕ) :
    {p : Fin N × Fin N // p.1 < p.2} ≃ Fin (N.choose 2) :=
  Equiv.ofBijective strictPairFinVal
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨strictPairFinVal_injective N, by simp [card_strictPair]⟩)

private lemma two_mul_choose_two_add_sub_one (N : ℕ) :
    N.choose 2 + N.choose 2 + (N - 1) = N ^ 2 - 1 := by
  rcases N with _ | n
  · simp
  · have hmul : 2 * (n + 1).choose 2 = (n + 1) * n := by
      rw [Nat.choose_two_right, Nat.add_sub_cancel]
      have heven : 2 ∣ (n + 1) * n := by
        rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · exact ⟨(k + k + 1) * k, by ring⟩
        · exact ⟨(k + 1) * (2 * k + 1), by ring⟩
      exact Nat.mul_div_cancel' heven
    have hsq : (n + 1) ^ 2 - 1 = (n + 1) * n + n := by
      calc (n + 1) ^ 2 - 1 = n ^ 2 + 2 * n + 1 - 1 := by ring_nf
        _ = n ^ 2 + 2 * n := by omega
        _ = (n + 1) * n + n := by ring
    omega

private noncomputable def gellMannIndexEquiv (N : ℕ) :
    ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ⊕ Fin (N - 1) ≃
      Fin (N ^ 2 - 1) :=
  ((strictPairEquiv N |>.sumCongr (strictPairEquiv N)).sumCongr (Equiv.refl _)).trans
    ((finSumFinEquiv.sumCongr (Equiv.refl _)).trans
      (finSumFinEquiv.trans (finCongr (two_mul_choose_two_add_sub_one N))))

private def gellMannSym (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.single i j 1 + Matrix.single j i 1

private def gellMannAntisym (N : ℕ) (i j : Fin N) : Matrix (Fin N) (Fin N) ℂ :=
  (-Complex.I) • Matrix.single i j 1 + Complex.I • Matrix.single j i 1

private noncomputable def gellMannDiagCoeff (k : ℕ) : ℝ :=
  Real.sqrt (2 / (((k : ℝ) + 1) * ((k : ℝ) + 2)))

private noncomputable def gellMannDiagVec (N : ℕ) (k : Fin (N - 1)) : Fin N → ℂ :=
  fun j ↦
    if j.val ≤ k.val then (gellMannDiagCoeff k.val : ℂ)
    else if j.val = k.val + 1 then -(((k.val + 1 : ℕ) : ℂ) * (gellMannDiagCoeff k.val : ℂ))
    else 0

private noncomputable def gellMannDiag (N : ℕ) (k : Fin (N - 1)) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal (gellMannDiagVec N k)

private noncomputable def gellMannOfIndex (N : ℕ) :
    ({p : Fin N × Fin N // p.1 < p.2} ⊕ {p : Fin N × Fin N // p.1 < p.2}) ⊕ Fin (N - 1) →
      Matrix (Fin N) (Fin N) ℂ
  | Sum.inl (Sum.inl p) => gellMannSym N p.val.1 p.val.2
  | Sum.inl (Sum.inr p) => gellMannAntisym N p.val.1 p.val.2
  | Sum.inr k => gellMannDiag N k

/-- The explicit family of $N^2 - 1$ generalized Gell-Mann matrices in `Matrix (Fin N) (Fin N) ℂ`:
symmetric off-diagonal matrices $E_{ij} + E_{ji}$ ($i < j$), antisymmetric off-diagonal matrices
$-i E_{ij} + i E_{ji}$ ($i < j$), and normalized Cartan diagonal matrices
$\sqrt{\frac{2}{(k+1)(k+2)}} \bigl(\sum_{j \le k} E_{jj} - (k+1) E_{k+1,k+1}\bigr)$
($0 \le k < N - 1$). -/
noncomputable def gellMann (N : ℕ) : Fin (N ^ 2 - 1) → Matrix (Fin N) (Fin N) ℂ :=
  fun a ↦ gellMannOfIndex N ((gellMannIndexEquiv N).symm a)

private lemma isHermitian_gellMannSym {N : ℕ} (i j : Fin N) :
    (gellMannSym N i j).IsHermitian := by
  rw [gellMannSym, IsHermitian, conjTranspose_add, conjTranspose_single, conjTranspose_single,
    star_one, add_comm]

private lemma isHermitian_gellMannAntisym {N : ℕ} (i j : Fin N) :
    (gellMannAntisym N i j).IsHermitian := by
  rw [gellMannAntisym, IsHermitian, conjTranspose_add, conjTranspose_smul, conjTranspose_smul,
    conjTranspose_single, conjTranspose_single, star_one, star_neg, Complex.star_def,
    Complex.conj_I, neg_neg, add_comm]

private lemma isHermitian_gellMannDiag {N : ℕ} (k : Fin (N - 1)) :
    (gellMannDiag N k).IsHermitian := by
  rw [gellMannDiag, isHermitian_diagonal_iff]
  intro j
  simp only [gellMannDiagVec, IsSelfAdjoint]
  split_ifs
  · exact Complex.conj_ofReal _
  · rw [star_neg, star_mul, Complex.star_def, Complex.conj_ofReal, Complex.conj_natCast,
      mul_comm]
  · exact star_zero ℂ

private lemma trace_single_apply {m : Type*} [Fintype m] [DecidableEq m]
    (i j : m) (c : ℂ) :
    (Matrix.single i j c).trace = if i = j then c else 0 := by
  by_cases h : i = j
  · subst h
    simp [Matrix.trace]
  · simp [Matrix.trace, h]

private lemma trace_single_mul_single {m : Type*} [Fintype m] [DecidableEq m]
    (i j k l : m) (a b : ℂ) :
    (Matrix.single i j a * Matrix.single k l b).trace = if j = k ∧ i = l then a * b else 0 := by
  by_cases hjk : j = k
  · subst hjk
    rw [Matrix.single_mul_single_same, trace_single_apply]
    by_cases hil : i = l <;> simp [hil]
  · rw [Matrix.single_mul_single_of_ne a i j k hjk b, Matrix.trace_zero]
    simp [hjk]

private lemma trace_single_mul_diagonal_of_ne {N : ℕ} {i j : Fin N} (hij : i ≠ j)
    (a : ℂ) (d : Fin N → ℂ) :
    (Matrix.single i j a * Matrix.diagonal d).trace = 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_diagonal]
  refine Finset.sum_eq_zero fun r _ ↦ ?_
  rw [Matrix.single_apply_of_ne i j a r r (fun ⟨h₁, h₂⟩ ↦ hij (h₁.trans h₂.symm)), zero_mul]

private lemma trace_gellMannSym_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    (gellMannSym N i j).trace = 0 := by
  rw [gellMannSym, Matrix.trace_add, trace_single_apply, trace_single_apply]
  simp [hij.ne, hij.ne.symm]

private lemma trace_gellMannAntisym_of_lt {N : ℕ} {i j : Fin N} (hij : i < j) :
    (gellMannAntisym N i j).trace = 0 := by
  rw [gellMannAntisym, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_single_apply, trace_single_apply]
  simp [hij.ne, hij.ne.symm]

private lemma card_filter_le_of_lt {N : ℕ} (k : Fin (N - 1)) :
    (Finset.univ.filter fun j : Fin N ↦ j.val ≤ k.val).card = k.val + 1 := by
  have hkN : k.val + 1 < N := Nat.add_lt_of_lt_sub k.isLt
  have hbij : Finset.filter (fun j : Fin N ↦ j.val ≤ k.val) Finset.univ =
      Finset.image (fun t : Fin (k.val + 1) ↦ ⟨t.val, lt_trans t.isLt hkN⟩) Finset.univ := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro hj
      refine ⟨⟨j.val, Nat.lt_succ_of_le hj⟩, rfl⟩
    · rintro ⟨t, rfl⟩
      exact Nat.le_of_lt_succ t.isLt
  rw [hbij, Finset.card_image_of_injective]
  · simp
  · intro a b hab
    exact Fin.ext (by simpa using congrArg Fin.val hab)

private lemma trace_gellMannDiag {N : ℕ} (k : Fin (N - 1)) :
    (gellMannDiag N k).trace = 0 := by
  rw [gellMannDiag, Matrix.trace_diagonal]
  have hkN : k.val + 1 < N := Nat.add_lt_of_lt_sub k.isLt
  let k1 : Fin N := ⟨k.val + 1, hkN⟩
  have hk1_not_le : ¬ k1.val ≤ k.val := by simp [k1]
  let s₁ : Finset (Fin N) := Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val)
  have hsum : ∑ j : Fin N, gellMannDiagVec N k j =
      ∑ j ∈ s₁, (gellMannDiagCoeff k.val : ℂ) +
        (-(((k.val + 1 : ℕ) : ℂ) * (gellMannDiagCoeff k.val : ℂ))) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin N ↦ j.val ≤ k.val)]
    have hleft : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val),
        gellMannDiagVec N k j = ∑ _j ∈ s₁, (gellMannDiagCoeff k.val : ℂ) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
      simp [gellMannDiagVec, hjle]
    have hright : ∑ j ∈ Finset.univ.filter (fun j : Fin N ↦ ¬ j.val ≤ k.val),
        gellMannDiagVec N k j =
        -(((k.val + 1 : ℕ) : ℂ) * (gellMannDiagCoeff k.val : ℂ)) := by
      rw [Finset.sum_eq_single k1]
      · simp [gellMannDiagVec, k1]
      · intro j hj hjk1
        have hjnot : ¬ j.val ≤ k.val := (Finset.mem_filter.mp hj).2
        have hjne : j.val ≠ k.val + 1 := fun h ↦ hjk1 (Fin.ext h)
        simp [gellMannDiagVec, hjnot, hjne]
      · intro hk1_nmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, hk1_not_le⟩) hk1_nmem
    rw [hleft, hright]
  rw [hsum]
  simp only [Finset.sum_const, s₁, nsmul_eq_mul, card_filter_le_of_lt k]
  ring

private lemma trace_gellMannSym_mul_self {N : ℕ} {i j : Fin N} (hij : i < j) :
    (gellMannSym N i j * gellMannSym N i j).trace = 2 := by
  simp only [gellMannSym, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    trace_single_mul_single, hij.ne, hij.ne.symm, and_self, ↓reduceIte, add_zero, zero_add]
  norm_num

private lemma trace_gellMannAntisym_mul_self {N : ℕ} {i j : Fin N} (hij : i < j) :
    (gellMannAntisym N i j * gellMannAntisym N i j).trace = 2 := by
  simp only [gellMannAntisym, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_single_mul_single,
    hij.ne, hij.ne.symm, and_self, ↓reduceIte, mul_one, mul_zero, add_zero, zero_add]
  calc (-Complex.I) * Complex.I + Complex.I * (-Complex.I)
      = -2 * (Complex.I * Complex.I) := by ring
    _ = 2 := by rw [Complex.I_mul_I]; norm_num

private lemma trace_gellMannDiag_mul_self {N : ℕ} (k : Fin (N - 1)) :
    (gellMannDiag N k * gellMannDiag N k).trace = 2 := by
  rw [gellMannDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hkN : k.val + 1 < N := Nat.add_lt_of_lt_sub k.isLt
  let k1 : Fin N := ⟨k.val + 1, hkN⟩
  have hk1_not_le : ¬ k1.val ≤ k.val := by simp [k1]
  let c : ℝ := gellMannDiagCoeff k.val
  have hc2 : c ^ 2 = 2 / (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2)) :=
    Real.sq_sqrt (by positivity)
  have hsum : ∑ j : Fin N, gellMannDiagVec N k j * gellMannDiagVec N k j =
      (∑ _j ∈ Finset.univ.filter (fun j : Fin N ↦ j.val ≤ k.val), (c : ℂ) ^ 2) +
        (((k.val + 1 : ℕ) : ℂ) ^ 2 * (c : ℂ) ^ 2) := by
    rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
      (p := fun j : Fin N ↦ j.val ≤ k.val)]
    congr 1
    · refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjle : j.val ≤ k.val := (Finset.mem_filter.mp hj).2
      simp [gellMannDiagVec, hjle, c, sq]
    · rw [Finset.sum_eq_single k1]
      · simp only [gellMannDiagVec, k1, hk1_not_le, ↓reduceIte, c]
        ring
      · intro j hj hjk1
        have hjnot : ¬ j.val ≤ k.val := (Finset.mem_filter.mp hj).2
        have hjne : j.val ≠ k.val + 1 := fun h ↦ hjk1 (Fin.ext h)
        simp [gellMannDiagVec, hjnot, hjne]
      · intro hk1_nmem
        exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ k1, hk1_not_le⟩) hk1_nmem
  rw [hsum, Finset.sum_const, card_filter_le_of_lt k, nsmul_eq_mul]
  have hc2C : (c : ℂ) ^ 2 = ((2 / (((k.val : ℝ) + 1) * ((k.val : ℝ) + 2)) : ℝ) : ℂ) := by
    rw [← hc2, Complex.ofReal_pow]
  rw [hc2C]
  push_cast
  have hk1_ne : ((k.val : ℂ) + 1) ≠ 0 := by exact_mod_cast (by positivity : (k.val : ℝ) + 1 ≠ 0)
  have hk2_ne : ((k.val : ℂ) + 2) ≠ 0 := by exact_mod_cast (by positivity : (k.val : ℝ) + 2 ≠ 0)
  field_simp [hk1_ne, hk2_ne]
  ring

private lemma trace_gellMannSym_mul_sym_of_ne {N : ℕ}
    {p q : {p : Fin N × Fin N // p.1 < p.2}} (hpq : p ≠ q) :
    (gellMannSym N p.val.1 p.val.2 * gellMannSym N q.val.1 q.val.2).trace = 0 := by
  rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
  have hi₁ : i₁.val < j₁.val := hij₁
  have hi₂ : i₂.val < j₂.val := hij₂
  have hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
    by_contra h
    push Not at h
    exact hpq (Subtype.ext (Prod.ext h.1 h.2))
  simp only [gellMannSym, Matrix.mul_add, Matrix.add_mul, Matrix.trace_add,
    trace_single_mul_single]
  have h1 : ¬ (j₁ = i₂ ∧ i₁ = j₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  have h2 : ¬ (j₁ = j₂ ∧ i₁ = i₂) := fun ⟨h₁, h₂⟩ ↦ by
    rcases hne with h | h <;> exact h (by simp [h₁, h₂])
  have h3 : ¬ (i₁ = i₂ ∧ j₁ = j₂) := fun ⟨h₁, h₂⟩ ↦ by
    rcases hne with h | h <;> exact h (by simp [h₁, h₂])
  have h4 : ¬ (i₁ = j₂ ∧ j₁ = i₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  simp [h1, h2, h3, h4]

private lemma trace_gellMannAntisym_mul_antisym_of_ne {N : ℕ}
    {p q : {p : Fin N × Fin N // p.1 < p.2}} (hpq : p ≠ q) :
    (gellMannAntisym N p.val.1 p.val.2 * gellMannAntisym N q.val.1 q.val.2).trace = 0 := by
  rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
  have hi₁ : i₁.val < j₁.val := hij₁
  have hi₂ : i₂.val < j₂.val := hij₂
  have hne : i₁ ≠ i₂ ∨ j₁ ≠ j₂ := by
    by_contra h
    push Not at h
    exact hpq (Subtype.ext (Prod.ext h.1 h.2))
  simp only [gellMannAntisym, Matrix.mul_add, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_single_mul_single]
  have h1 : ¬ (j₁ = i₂ ∧ i₁ = j₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  have h2 : ¬ (j₁ = j₂ ∧ i₁ = i₂) := fun ⟨h₁, h₂⟩ ↦ by
    rcases hne with h | h <;> exact h (by simp [h₁, h₂])
  have h3 : ¬ (i₁ = i₂ ∧ j₁ = j₂) := fun ⟨h₁, h₂⟩ ↦ by
    rcases hne with h | h <;> exact h (by simp [h₁, h₂])
  have h4 : ¬ (i₁ = j₂ ∧ j₁ = i₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  simp [h1, h2, h3, h4]

private lemma trace_gellMannSym_mul_antisym {N : ℕ}
    (p q : {p : Fin N × Fin N // p.1 < p.2}) :
    (gellMannSym N p.val.1 p.val.2 * gellMannAntisym N q.val.1 q.val.2).trace = 0 := by
  rcases p with ⟨⟨i₁, j₁⟩, hij₁⟩
  rcases q with ⟨⟨i₂, j₂⟩, hij₂⟩
  have hi₁ : i₁.val < j₁.val := hij₁
  have hi₂ : i₂.val < j₂.val := hij₂
  simp only [gellMannSym, gellMannAntisym, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul,
    Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, trace_single_mul_single]
  have h1 : ¬ (j₁ = i₂ ∧ i₁ = j₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  have h4 : ¬ (i₁ = j₂ ∧ j₁ = i₂) := fun ⟨h₁, h₂⟩ ↦ by
    have := congrArg Fin.val h₁
    have := congrArg Fin.val h₂
    omega
  simp only [h1, ↓reduceIte, h4, add_zero, zero_add]
  by_cases h : i₁ = i₂ ∧ j₁ = j₂
  · rcases h with ⟨rfl, rfl⟩
    simp
  · have h2 : ¬ (j₁ = j₂ ∧ i₁ = i₂) := fun ⟨a, b⟩ ↦ h ⟨b, a⟩
    simp [h, h2]

private lemma trace_gellMannSym_mul_diag {N : ℕ} {i j : Fin N} (hij : i < j) (k : Fin (N - 1)) :
    (gellMannSym N i j * gellMannDiag N k).trace = 0 := by
  rw [gellMannSym, gellMannDiag, Matrix.add_mul, Matrix.trace_add,
    trace_single_mul_diagonal_of_ne hij.ne, trace_single_mul_diagonal_of_ne hij.ne.symm, add_zero]

private lemma trace_gellMannAntisym_mul_diag {N : ℕ} {i j : Fin N} (hij : i < j)
    (k : Fin (N - 1)) :
    (gellMannAntisym N i j * gellMannDiag N k).trace = 0 := by
  rw [gellMannAntisym, gellMannDiag, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    trace_single_mul_diagonal_of_ne hij.ne, trace_single_mul_diagonal_of_ne hij.ne.symm,
    smul_zero, smul_zero, add_zero]

private lemma trace_gellMannDiag_mul_diag_of_lt {N : ℕ} {k l : Fin (N - 1)} (hkl : k < l) :
    (gellMannDiag N k * gellMannDiag N l).trace = 0 := by
  rw [gellMannDiag, gellMannDiag, Matrix.diagonal_mul_diagonal, Matrix.trace_diagonal]
  have hkl' : k.val < l.val := hkl
  have hprod : ∀ j : Fin N,
      gellMannDiagVec N k j * gellMannDiagVec N l j =
        (gellMannDiagCoeff l.val : ℂ) * gellMannDiagVec N k j := by
    intro j
    by_cases hjk : j.val ≤ k.val
    · have hjl : j.val ≤ l.val := le_trans hjk hkl'.le
      simp [gellMannDiagVec, hjk, hjl, mul_comm]
    · by_cases hjk1 : j.val = k.val + 1
      · simp [gellMannDiagVec, hjk1, hkl]
        ring
      · simp [gellMannDiagVec, hjk, hjk1]
  simp_rw [hprod, ← Finset.mul_sum]
  have htr : ∑ j : Fin N, gellMannDiagVec N k j = 0 := by
    simpa [gellMannDiag, Matrix.trace_diagonal] using trace_gellMannDiag k
  rw [htr, mul_zero]

/-- Every generalized Gell-Mann matrix `gellMann N a` is Hermitian. -/
theorem isHermitian_gellMann (N : ℕ) (a : Fin (N ^ 2 - 1)) : (gellMann N a).IsHermitian := by
  dsimp only [gellMann]
  rcases (gellMannIndexEquiv N).symm a with (p | p) | k
  · exact isHermitian_gellMannSym p.val.1 p.val.2
  · exact isHermitian_gellMannAntisym p.val.1 p.val.2
  · exact isHermitian_gellMannDiag k

/-- Every generalized Gell-Mann matrix `gellMann N a` has zero trace. -/
@[simp]
theorem trace_gellMann (N : ℕ) (a : Fin (N ^ 2 - 1)) : (gellMann N a).trace = 0 := by
  dsimp only [gellMann]
  rcases (gellMannIndexEquiv N).symm a with (p | p) | k
  · exact trace_gellMannSym_of_lt p.property
  · exact trace_gellMannAntisym_of_lt p.property
  · exact trace_gellMannDiag k

/-- Every generalized Gell-Mann matrix satisfies `(gellMann N a * gellMann N a).trace = 2`. -/
@[simp]
theorem trace_gellMann_mul_self (N : ℕ) (a : Fin (N ^ 2 - 1)) :
    (gellMann N a * gellMann N a).trace = 2 := by
  dsimp only [gellMann]
  rcases (gellMannIndexEquiv N).symm a with (p | p) | k
  · exact trace_gellMannSym_mul_self p.property
  · exact trace_gellMannAntisym_mul_self p.property
  · exact trace_gellMannDiag_mul_self k

/-- Distinct generalized Gell-Mann matrices are trace-orthogonal:
`(gellMann N a * gellMann N b).trace = 0` for `a ≠ b`. -/
theorem trace_gellMann_mul_ne (N : ℕ) {a b : Fin (N ^ 2 - 1)} (hab : a ≠ b) :
    (gellMann N a * gellMann N b).trace = 0 := by
  have hxy : (gellMannIndexEquiv N).symm a ≠ (gellMannIndexEquiv N).symm b :=
    fun h ↦ hab ((gellMannIndexEquiv N).symm.injective h)
  dsimp only [gellMann]
  rcases hxa : (gellMannIndexEquiv N).symm a with (p | p) | k <;>
    rcases hyb : (gellMannIndexEquiv N).symm b with (q | q) | l
  · exact trace_gellMannSym_mul_sym_of_ne (fun h ↦ hxy (by rw [hxa, hyb, h]))
  · exact trace_gellMannSym_mul_antisym p q
  · exact trace_gellMannSym_mul_diag p.property l
  · rw [Matrix.trace_mul_comm]
    exact trace_gellMannSym_mul_antisym q p
  · exact trace_gellMannAntisym_mul_antisym_of_ne (fun h ↦ hxy (by rw [hxa, hyb, h]))
  · exact trace_gellMannAntisym_mul_diag p.property l
  · rw [Matrix.trace_mul_comm]
    exact trace_gellMannSym_mul_diag q.property k
  · rw [Matrix.trace_mul_comm]
    exact trace_gellMannAntisym_mul_diag q.property k
  · have hkl : k ≠ l := fun h ↦ hxy (by rw [hxa, hyb, h])
    rcases lt_or_gt_of_ne hkl with h | h
    · exact trace_gellMannDiag_mul_diag_of_lt h
    · rw [Matrix.trace_mul_comm]
      exact trace_gellMannDiag_mul_diag_of_lt h

/-- For every `n : ℕ`, the generalized Gell-Mann matrices `gellMann (n + 1)` form an `𝔰𝔲(n + 1)`
generator family. -/
theorem isSUNGeneratorFamily_gellMann (n : ℕ) : IsSUNGeneratorFamily (gellMann (n + 1)) := by
  refine ⟨?_, isHermitian_gellMann (n + 1), trace_gellMann (n + 1),
    trace_gellMann_mul_self (n + 1), fun a b hab ↦ trace_gellMann_mul_ne (n + 1) hab⟩
  simp only [Fintype.card_fin]
  have hpos : 0 < (n + 1) ^ 2 := by positivity
  omega

/-- Concrete sanity check: for `N = 2`, index `0` of `gellMann 2` is the Pauli-$X$ matrix. -/
theorem gellMann_two_zero :
    gellMann 2 ⟨0, by decide⟩ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 1 => 1
      | 1, 0 => 1
      | _, _ => 0 := by
  have hp : (gellMannIndexEquiv 2) (Sum.inl (Sum.inl ⟨(0, 1), by decide⟩)) = ⟨0, by decide⟩ := by
    ext
    simp [gellMannIndexEquiv, strictPairEquiv, strictPairFinVal, strictPairFinValAux,
      finSumFinEquiv_apply_left]
  have hsymm : (gellMannIndexEquiv 2).symm ⟨0, by decide⟩ =
      Sum.inl (Sum.inl ⟨(0, 1), by decide⟩) := by
    rw [← hp, Equiv.symm_apply_apply]
  dsimp only [gellMann]
  rw [hsymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gellMannOfIndex, gellMannSym]

/-- Concrete sanity check: for `N = 2`, index `1` of `gellMann 2` is the Pauli-$Y$ matrix. -/
theorem gellMann_two_one :
    gellMann 2 ⟨1, by decide⟩ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 1 => -Complex.I
      | 1, 0 => Complex.I
      | _, _ => 0 := by
  have hp : (gellMannIndexEquiv 2) (Sum.inl (Sum.inr ⟨(0, 1), by decide⟩)) = ⟨1, by decide⟩ := by
    ext
    simp [gellMannIndexEquiv, strictPairEquiv, strictPairFinVal, strictPairFinValAux,
      finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  have hsymm : (gellMannIndexEquiv 2).symm ⟨1, by decide⟩ =
      Sum.inl (Sum.inr ⟨(0, 1), by decide⟩) := by
    rw [← hp, Equiv.symm_apply_apply]
  dsimp only [gellMann]
  rw [hsymm]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gellMannOfIndex, gellMannAntisym]

/-- Concrete sanity check: for `N = 2`, index `2` of `gellMann 2` is the Pauli-$Z$ matrix. -/
theorem gellMann_two_two :
    gellMann 2 ⟨2, by decide⟩ = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 1
      | 1, 1 => -1
      | _, _ => 0 := by
  have hp : (gellMannIndexEquiv 2) (Sum.inr 0) = ⟨2, by decide⟩ := by
    ext
    simp [gellMannIndexEquiv, finSumFinEquiv_apply_right]
  have hsymm : (gellMannIndexEquiv 2).symm ⟨2, by decide⟩ = Sum.inr 0 := by
    rw [← hp, Equiv.symm_apply_apply]
  dsimp only [gellMann]
  rw [hsymm]
  have hc : gellMannDiagCoeff 0 = 1 := by
    simp [gellMannDiagCoeff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gellMannOfIndex, gellMannDiag, gellMannDiagVec, hc]

/-- Concrete sanity check: `gellMann 2` (the Pauli matrices) is an `𝔰𝔲(2)` generator family. -/
theorem isSUNGeneratorFamily_gellMann_two : IsSUNGeneratorFamily (gellMann 2) :=
  isSUNGeneratorFamily_gellMann 1

/-- Concrete sanity check: `gellMann 3` (the eight Gell-Mann matrices) is an `𝔰𝔲(3)` generator
family. -/
theorem isSUNGeneratorFamily_gellMann_three : IsSUNGeneratorFamily (gellMann 3) :=
  isSUNGeneratorFamily_gellMann 2

end GellMannConstruction

/-! ### 3. Bloch / Frobenius Expansion and Structure Constants -/

section BlochExpansion

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, the trace `(X * B).trace` is
real (`(X * B).trace.im = 0`). -/
theorem IsHermitian.im_trace_mul_eq_zero {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (X * B).trace.im = 0 := by
  have hconj : star (X * B).trace = (X * B).trace := by
    calc star (X * B).trace = ((X * B)ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (Bᴴ * Xᴴ).trace := by rw [conjTranspose_mul]
      _ = (B * X).trace := by rw [hB.eq, hX.eq]
      _ = (X * B).trace := Matrix.trace_mul_comm B X
  have him : -(X * B).trace.im = (X * B).trace.im := by
    simpa [Complex.star_def, Complex.conj_im] using congrArg Complex.im hconj
  linarith

/-- When two square matrices `X` and `B` over `ℂ` are Hermitian, `(X * B).trace` equals the
coercion of its real part. -/
theorem IsHermitian.coe_re_trace_mul {m : Type*} [Fintype m]
    {X B : Matrix m m ℂ} (hX : X.IsHermitian) (hB : B.IsHermitian) :
    (((X * B).trace.re : ℝ) : ℂ) = (X * B).trace := by
  apply Complex.ext
  · rfl
  · simp [hX.im_trace_mul_eq_zero hB]

namespace IsSUNGeneratorFamily

private lemma card_pos_of_isSUN {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : 0 < Fintype.card m := by
  have hsq : 0 < Fintype.card m ^ 2 := by
    rw [← hT.card_add_one]
    exact Nat.succ_pos _
  exact Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hsq

private lemma card_cast_ne_zero {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) : (Fintype.card m : ℂ) ≠ 0 :=
  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (card_pos_of_isSUN hT))

variable {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
  {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T)

include hT in
/-- The family `Option.elim' (1 : Matrix m m ℂ) T : Option ι → Matrix m m ℂ` is linearly
independent over `ℂ`. -/
theorem linearIndependent_option :
    LinearIndependent ℂ (Option.elim' (1 : Matrix m m ℂ) T) := by
  classical
  rw [linearIndependent_iff']
  intro s g hsum x hx
  rcases x with _ | b
  · have htr := congrArg Matrix.trace hsum
    rw [Matrix.trace_sum, Matrix.trace_zero] at htr
    have hcollapse : ∑ y ∈ s, (g y • Option.elim' (1 : Matrix m m ℂ) T y).trace =
        g none * (Fintype.card m : ℂ) := by
      rw [Finset.sum_eq_single none]
      · simp
      · rintro (_ | a) _ hne
        · exact absurd rfl hne
        · simp [hT.trace_eq_zero a]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at htr
    exact (mul_eq_zero.mp htr).resolve_right (card_cast_ne_zero hT)
  · have hmul := congrArg (fun M ↦ (M * T b).trace) hsum
    rw [Matrix.sum_mul, Matrix.trace_sum, Matrix.zero_mul, Matrix.trace_zero] at hmul
    have hcollapse : ∑ y ∈ s, ((g y • Option.elim' (1 : Matrix m m ℂ) T y) * T b).trace =
        g (some b) * 2 := by
      rw [Finset.sum_eq_single (some b)]
      · simp [hT.trace_mul_self b]
      · rintro (_ | a) _ hne
        · simp [hT.trace_eq_zero b]
        · have hab : a ≠ b := fun h ↦ hne (congrArg some h)
          simp [hT.trace_mul_of_ne hab]
      · intro hnmem
        exact absurd hx hnmem
    rw [hcollapse] at hmul
    exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)

/-- The canonical basis of `Matrix m m ℂ` indexed by `Option ι`, sending `none ↦ 1` and
`some a ↦ T a`. -/
noncomputable def basis : Module.Basis (Option ι) ℂ (Matrix m m ℂ) :=
  basisOfLinearIndependentOfCardEqFinrank hT.linearIndependent_option <| by
    rw [Fintype.card_option, hT.card_add_one, Module.finrank_matrix, Module.finrank_self,
      mul_one, sq]

/-- Underlying function of `IsSUNGeneratorFamily.basis`. -/
theorem coe_basis : ⇑hT.basis = Option.elim' (1 : Matrix m m ℂ) T := by
  exact coe_basisOfLinearIndependentOfCardEqFinrank _ _

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `none` is the identity matrix. -/
@[simp]
theorem basis_none : hT.basis none = 1 := by
  rw [coe_basis]
  rfl

/-- Evaluation of `IsSUNGeneratorFamily.basis` at `some a` is `T a`. -/
@[simp]
theorem basis_some (a : ι) : hT.basis (some a) = T a := by
  rw [coe_basis]
  rfl

end IsSUNGeneratorFamily

/-- **Bloch / Frobenius expansion**: any square matrix `X : Matrix m m ℂ` expands uniquely in
the `Option ι` basis attached to an `𝔰𝔲(N)` generator family `T` as
`X = (|m|⁻¹ * X.trace) • 1 + 2⁻¹ • ∑ a, (X * T a).trace • T a`. -/
theorem bloch_expansion {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    X = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
      (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
  classical
  let b := hT.basis
  have hsum : X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := by
    have hr := (b.sum_repr X).symm
    rw [Fintype.sum_option] at hr
    simpa [b] using hr
  have hnone : b.repr X none = (Fintype.card m : ℂ)⁻¹ * X.trace := by
    have htr := congrArg Matrix.trace hsum
    have hsum0 : (∑ a : ι, b.repr X (some a) • T a).trace = 0 := by
      simp [hT.trace_eq_zero]
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_one, hsum0, add_zero, smul_eq_mul] at htr
    have hm : (Fintype.card m : ℂ) ≠ 0 := IsSUNGeneratorFamily.card_cast_ne_zero hT
    rw [htr, mul_comm (b.repr X none), inv_mul_cancel_left₀ hm]
  have hsome : ∀ a : ι, b.repr X (some a) = (2⁻¹ : ℂ) * (X * T a).trace := by
    intro a
    have hmul := congrArg (fun M ↦ (M * T a).trace) hsum
    have h1 : ((b.repr X none • (1 : Matrix m m ℂ)) * T a).trace = 0 := by
      simp [hT.trace_eq_zero a]
    have h2 : ((∑ c : ι, b.repr X (some c) • T c) * T a).trace = b.repr X (some a) * 2 := by
      rw [Matrix.sum_mul, Matrix.trace_sum, Finset.sum_eq_single a]
      · simp [hT.trace_mul_self a]
      · intro c _ hca
        simp [hT.trace_mul_of_ne hca]
      · intro ha
        exact absurd (Finset.mem_univ a) ha
    rw [Matrix.add_mul, Matrix.trace_add, h1, h2, zero_add] at hmul
    rw [hmul, mul_comm (b.repr X (some a)), inv_mul_cancel_left₀ (by norm_num : (2 : ℂ) ≠ 0)]
  calc X = b.repr X none • (1 : Matrix m m ℂ) + ∑ a : ι, b.repr X (some a) • T a := hsum
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          ∑ a : ι, ((2⁻¹ : ℂ) * (X * T a).trace) • T a := by
        simp_rw [hnone, hsome]
    _ = ((Fintype.card m : ℂ)⁻¹ * X.trace) • (1 : Matrix m m ℂ) +
          (2⁻¹ : ℂ) • ∑ a, (X * T a).trace • T a := by
        congr 1
        rw [Finset.smul_sum]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        rw [smul_smul]

/-- **Bloch trace product formula**:
`(Y * Z).trace = |m|⁻¹ * Y.trace * Z.trace + 2⁻¹ * ∑ a, (Y * T a).trace * (T a * Z).trace`. -/
theorem trace_mul_eq_bloch {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (Y Z : Matrix m m ℂ) :
    (Y * Z).trace =
      (Fintype.card m : ℂ)⁻¹ * Y.trace * Z.trace +
        (2⁻¹ : ℂ) * ∑ a, (Y * T a).trace * (T a * Z).trace := by
  classical
  have hY := bloch_expansion hT Y
  conv_lhs => rw [hY]
  rw [Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul,
    smul_eq_mul, Matrix.smul_mul, Matrix.sum_mul, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  simp only [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_assoc]

end BlochExpansion

/-! ### 4. Structure Constants $f_{abc}$ and $d_{abc}$ -/

section StructureConstants

/-- The totally antisymmetric $\mathfrak{su}(N)$ structure constant
$f_{abc} = \frac{1}{4}\mathrm{Re}\bigl(-i\,\mathrm{Tr}((T_a T_b - T_b T_a) T_c)\bigr)$. -/
noncomputable def sunAntisymConst {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) : ℝ :=
  (4⁻¹ : ℝ) * (((T a * T b - T b * T a) * T c).trace * (-Complex.I)).re

/-- Definitional function equality for `Matrix.sunAntisymConst`. -/
theorem sunAntisymConst_def {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) :
    sunAntisymConst T = fun a b c ↦
      (4⁻¹ : ℝ) * (((T a * T b - T b * T a) * T c).trace * (-Complex.I)).re := by
  rfl

/-- Evaluation formula for `Matrix.sunAntisymConst`. -/
theorem sunAntisymConst_apply {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) (a b c : ι) :
    sunAntisymConst T a b c =
      (4⁻¹ : ℝ) * (((T a * T b - T b * T a) * T c).trace * (-Complex.I)).re := by
  rfl

/-- The totally symmetric $\mathfrak{su}(N)$ structure constant
$d_{abc} = \frac{1}{4}\mathrm{Re}\bigl(\mathrm{Tr}((T_a T_b + T_b T_a) T_c)\bigr)$. -/
noncomputable def sunSymConst {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) : ℝ :=
  (4⁻¹ : ℝ) * ((T a * T b + T b * T a) * T c).trace.re

/-- Definitional function equality for `Matrix.sunSymConst`. -/
theorem sunSymConst_def {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) :
    sunSymConst T = fun a b c ↦
      (4⁻¹ : ℝ) * ((T a * T b + T b * T a) * T c).trace.re := by
  rfl

/-- Evaluation formula for `Matrix.sunSymConst`. -/
theorem sunSymConst_apply {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ) (a b c : ι) :
    sunSymConst T a b c = (4⁻¹ : ℝ) * ((T a * T b + T b * T a) * T c).trace.re := by
  rfl

/-- Antisymmetry in the first two indices: `sunAntisymConst T b a c = -sunAntisymConst T a b c`. -/
theorem sunAntisymConst_swap_left {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunAntisymConst T b a c = -sunAntisymConst T a b c := by
  simp only [sunAntisymConst_apply]
  have h : ((T b * T a - T a * T b) * T c).trace = -((T a * T b - T b * T a) * T c).trace := by
    rw [← neg_sub (T a * T b) (T b * T a), Matrix.neg_mul, Matrix.trace_neg]
  rw [h, neg_mul, Complex.neg_re, mul_neg]

/-- Cyclic invariance: `sunAntisymConst T b c a = sunAntisymConst T a b c`. -/
theorem sunAntisymConst_cycle {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunAntisymConst T b c a = sunAntisymConst T a b c := by
  simp only [sunAntisymConst_apply]
  have htr : ((T b * T c - T c * T b) * T a).trace =
      ((T a * T b - T b * T a) * T c).trace := by
    simp only [Matrix.sub_mul, Matrix.trace_sub]
    rw [Matrix.trace_mul_cycle (T b) (T c) (T a), Matrix.trace_mul_cycle (T a) (T b) (T c),
      Matrix.trace_mul_cycle (T c) (T b) (T a), Matrix.trace_mul_cycle (T a) (T c) (T b)]
  rw [htr]

/-- Antisymmetry in the last two indices:
`sunAntisymConst T a c b = -sunAntisymConst T a b c`. -/
theorem sunAntisymConst_swap_right {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunAntisymConst T a c b = -sunAntisymConst T a b c := by
  rw [← sunAntisymConst_cycle, sunAntisymConst_swap_left, sunAntisymConst_cycle,
    sunAntisymConst_cycle]

/-- Antisymmetry in the outer indices:
`sunAntisymConst T c b a = -sunAntisymConst T a b c`. -/
theorem sunAntisymConst_swap_outer {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunAntisymConst T c b a = -sunAntisymConst T a b c := by
  rw [sunAntisymConst_cycle, sunAntisymConst_swap_right]

/-- `sunAntisymConst T a a c = 0`. -/
@[simp]
theorem sunAntisymConst_self_left {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a c : ι) :
    sunAntisymConst T a a c = 0 := by
  simp [sunAntisymConst_apply]

/-- `sunAntisymConst T a b b = 0`. -/
@[simp]
theorem sunAntisymConst_self_right {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b : ι) :
    sunAntisymConst T a b b = 0 := by
  rw [← sunAntisymConst_cycle, sunAntisymConst_self_left]

/-- `sunAntisymConst T a b a = 0`. -/
@[simp]
theorem sunAntisymConst_self_outer {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b : ι) :
    sunAntisymConst T a b a = 0 := by
  rw [sunAntisymConst_cycle, sunAntisymConst_self_left]

/-- Symmetry in the first two indices: `sunSymConst T b a c = sunSymConst T a b c`. -/
theorem sunSymConst_swap_left {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunSymConst T b a c = sunSymConst T a b c := by
  simp only [sunSymConst_apply, add_comm (T b * T a)]

/-- Cyclic invariance: `sunSymConst T b c a = sunSymConst T a b c`. -/
theorem sunSymConst_cycle {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunSymConst T b c a = sunSymConst T a b c := by
  simp only [sunSymConst_apply]
  have htr : ((T b * T c + T c * T b) * T a).trace =
      ((T a * T b + T b * T a) * T c).trace := by
    simp only [Matrix.add_mul, Matrix.trace_add]
    rw [Matrix.trace_mul_cycle (T b) (T c) (T a), Matrix.trace_mul_cycle (T c) (T b) (T a),
      Matrix.trace_mul_cycle (T b) (T a) (T c), Matrix.trace_mul_cycle (T c) (T b) (T a)]
  rw [htr]

/-- Symmetry in the last two indices: `sunSymConst T a c b = sunSymConst T a b c`. -/
theorem sunSymConst_swap_right {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunSymConst T a c b = sunSymConst T a b c := by
  rw [← sunSymConst_cycle, sunSymConst_swap_left, sunSymConst_cycle, sunSymConst_cycle]

/-- Symmetry in the outer indices: `sunSymConst T c b a = sunSymConst T a b c`. -/
theorem sunSymConst_swap_outer {m ι : Type*} [Fintype m] (T : ι → Matrix m m ℂ)
    (a b c : ι) :
    sunSymConst T c b a = sunSymConst T a b c := by
  rw [sunSymConst_cycle, sunSymConst_swap_right]

/-- Commutator expansion in terms of the antisymmetric structure constants `sunAntisymConst`:
`T a * T b - T b * T a = (2 * Complex.I) • ∑ c, (sunAntisymConst T a b c : ℂ) • T c`. -/
theorem commutator_eq_sum_sunAntisymConst {m ι : Type*} [Fintype m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (a b : ι) :
    T a * T b - T b * T a =
      (2 * Complex.I) • ∑ c, (sunAntisymConst T a b c : ℂ) • T c := by
  classical
  let K : Matrix m m ℂ := T a * T b - T b * T a
  have hK_exp := bloch_expansion hT K
  have hK_tr : K.trace = 0 := by
    rw [Matrix.trace_sub, Matrix.trace_mul_comm (T a) (T b), sub_self]
  have hIK_herm : ((-Complex.I) • K).IsHermitian := by
    rw [IsHermitian, conjTranspose_smul, star_neg, Complex.star_def, Complex.conj_I, neg_neg]
    have hK_skew : Kᴴ = -K := by
      simp [K, conjTranspose_mul, (hT.isHermitian a).eq, (hT.isHermitian b).eq]
    rw [hK_skew, smul_neg, neg_smul]
  have hcoeff : ∀ c : ι, (K * T c).trace =
      (4 * Complex.I) * (sunAntisymConst T a b c : ℂ) := by
    intro c
    have hreal : (((((-Complex.I) • K) * T c).trace.re : ℝ) : ℂ) =
        (((-Complex.I) • K) * T c).trace :=
      hIK_herm.coe_re_trace_mul (hT.isHermitian c)
    have hmul_eq : (((-Complex.I) • K) * T c).trace = (K * T c).trace * (-Complex.I) := by
      rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_comm]
    rw [hmul_eq] at hreal
    calc (K * T c).trace
        = Complex.I * ((K * T c).trace * (-Complex.I)) := by
          calc (K * T c).trace = (K * T c).trace * (-(Complex.I * Complex.I)) := by
                rw [Complex.I_mul_I]; norm_num
            _ = Complex.I * ((K * T c).trace * (-Complex.I)) := by ring
      _ = Complex.I * ((((K * T c).trace * (-Complex.I)).re : ℝ) : ℂ) :=
          congrArg (Complex.I * ·) hreal.symm
      _ = (4 * Complex.I) * (sunAntisymConst T a b c : ℂ) := by
          simp only [sunAntisymConst_apply, K]
          push_cast
          ring
  rw [hK_tr, mul_zero, zero_smul, zero_add] at hK_exp
  calc K = (2⁻¹ : ℂ) • ∑ c, ((4 * Complex.I) * (sunAntisymConst T a b c : ℂ)) • T c := by
        simpa [hcoeff] using hK_exp
    _ = (2 * Complex.I) • ∑ c, (sunAntisymConst T a b c : ℂ) • T c := by
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring

/-- Anticommutator expansion in terms of the symmetric structure constants `sunSymConst`:
`T a * T b + T b * T a = (if a = b then (4 / |m|) else 0) • 1 + 2 • ∑ c, d_{abc} • T c`. -/
theorem anticommutator_eq_sum_sunSymConst {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    [DecidableEq ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (a b : ι) :
    T a * T b + T b * T a =
      (if a = b then (4 / (Fintype.card m : ℂ)) else 0) • (1 : Matrix m m ℂ) +
        (2 : ℂ) • ∑ c, (sunSymConst T a b c : ℂ) • T c := by
  let A : Matrix m m ℂ := T a * T b + T b * T a
  have hA_exp := bloch_expansion hT A
  have hA_herm : A.IsHermitian := by
    rw [IsHermitian]
    simp [A, conjTranspose_mul, (hT.isHermitian a).eq, (hT.isHermitian b).eq, add_comm]
  have hA_tr : (Fintype.card m : ℂ)⁻¹ * A.trace =
      if a = b then (4 / (Fintype.card m : ℂ)) else 0 := by
    have htr : A.trace = if a = b then 4 else 0 := by
      simp only [A, Matrix.trace_add, Matrix.trace_mul_comm (T b) (T a), hT.trace_mul_eq_ite]
      split_ifs <;> norm_num
    rw [htr]
    split_ifs <;> ring
  have hcoeff : ∀ c : ι, (A * T c).trace = (4 : ℂ) * (sunSymConst T a b c : ℂ) := by
    intro c
    have hreal := (hA_herm.coe_re_trace_mul (hT.isHermitian c)).symm
    rw [hreal]
    simp only [sunSymConst_apply, A]
    push_cast
    ring
  rw [hA_tr] at hA_exp
  calc A = (if a = b then (4 / (Fintype.card m : ℂ)) else 0) • (1 : Matrix m m ℂ) +
          (2⁻¹ : ℂ) • ∑ c, ((4 : ℂ) * (sunSymConst T a b c : ℂ)) • T c := by
        simpa [hcoeff] using hA_exp
    _ = (if a = b then (4 / (Fintype.card m : ℂ)) else 0) • (1 : Matrix m m ℂ) +
          (2 : ℂ) • ∑ c, (sunSymConst T a b c : ℂ) • T c := by
        congr 1
        rw [Finset.smul_sum, Finset.smul_sum]
        refine Finset.sum_congr rfl fun c _ ↦ ?_
        rw [smul_smul, smul_smul]
        congr 1
        ring

end StructureConstants

/-! ### 5. $\mathfrak{su}(N)$ Completeness Identities -/

section Completeness

private lemma trace_single_mul_left {m : Type*} [Fintype m] [DecidableEq m]
    (j l : m) (M : Matrix m m ℂ) :
    (Matrix.single j l (1 : ℂ) * M).trace = M l j := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.single_mul_apply_same, one_mul]
  · intro r _ hrj
    exact Matrix.single_mul_apply_of_ne (1 : ℂ) j l r r hrj M
  · intro hj
    exact absurd (Finset.mem_univ j) hj

private lemma trace_mul_single_right {m : Type*} [Fintype m] [DecidableEq m]
    (k i : m) (M : Matrix m m ℂ) :
    (M * Matrix.single k i (1 : ℂ)).trace = M i k := by
  simp only [Matrix.trace, Matrix.diag_apply]
  rw [Finset.sum_eq_single i]
  · rw [Matrix.mul_single_apply_same, mul_one]
  · intro r _ hri
    exact Matrix.mul_single_apply_of_ne (1 : ℂ) k i r r hri M
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private lemma sum_entry_mul_entry_eq {m ι : Type*} [Fintype m] [DecidableEq m] [Fintype ι]
    {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (i j k l : m) :
    ∑ a : ι, T a i k * T a l j =
      2 * ((if l = k ∧ j = i then 1 else 0) -
        (Fintype.card m : ℂ)⁻¹ *
          ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
  let Y : Matrix m m ℂ := Matrix.single j l 1
  let Z : Matrix m m ℂ := Matrix.single k i 1
  have hbl := trace_mul_eq_bloch hT Y Z
  have hYZ : (Y * Z).trace = if l = k ∧ j = i then (1 : ℂ) else 0 := by
    simpa [Y, Z] using trace_single_mul_single j l k i (1 : ℂ) (1 : ℂ)
  have hY_tr : Y.trace = if j = l then 1 else 0 := by
    simpa [Y] using trace_single_apply j l (1 : ℂ)
  have hZ_tr : Z.trace = if k = i then 1 else 0 := by
    simpa [Z] using trace_single_apply k i (1 : ℂ)
  have hsum : ∑ a : ι, (Y * T a).trace * (T a * Z).trace = ∑ a : ι, T a i k * T a l j := by
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [trace_single_mul_left j l (T a), trace_mul_single_right k i (T a), mul_comm]
  rw [hYZ, hY_tr, hZ_tr, hsum] at hbl
  have hsub := eq_sub_of_add_eq' hbl.symm
  have h2 : (2 : ℂ) * (2⁻¹ : ℂ) = 1 := by norm_num
  calc ∑ a : ι, T a i k * T a l j
      = 2 * ((2⁻¹ : ℂ) * ∑ a : ι, T a i k * T a l j) := by
        rw [← mul_assoc, h2, one_mul]
    _ = 2 * ((if l = k ∧ j = i then (1 : ℂ) else 0) -
          (Fintype.card m : ℂ)⁻¹ *
            ((if j = l then 1 else 0) * (if k = i then 1 else 0))) := by
        rw [hsub, mul_assoc ((Fintype.card m : ℂ)⁻¹)]

/-- **$\mathfrak{su}(N)$ completeness identity**: for any `X : Matrix m m ℂ`,
`∑ a, T a * X * T a = 2 • (X.trace • 1 - |m|⁻¹ • X)`. -/
theorem sum_mul_mul_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) (X : Matrix m m ℂ) :
    ∑ a, T a * X * T a =
      (2 : ℂ) • (X.trace • (1 : Matrix m m ℂ) - (Fintype.card m : ℂ)⁻¹ • X) := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.smul_apply, Matrix.sub_apply,
    Matrix.one_apply, smul_eq_mul]
  have hlhs : (∑ a : ι, ∑ l : m, (∑ k : m, T a i k * X k l) * T a l j) =
      ∑ k : m, ∑ l : m, X k l * (∑ a : ι, T a i k * T a l j) := by
    simp_rw [Finset.sum_mul]
    have hswap : ∀ a : ι, (∑ l : m, ∑ k : m, T a i k * X k l * T a l j) =
        ∑ k : m, ∑ l : m, T a i k * X k l * T a l j := fun a ↦ Finset.sum_comm
    simp_rw [hswap]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    ring
  rw [hlhs]
  have hstep : ∀ k l : m, X k l * (∑ a : ι, T a i k * T a l j) =
      2 * (X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) -
        2 * (Fintype.card m : ℂ)⁻¹ *
          (X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) := by
    intro k l
    rw [sum_entry_mul_entry_eq hT i j k l]
    ring
  simp_rw [hstep, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hterm1 : (∑ k : m, ∑ l : m, X k l * (if l = k ∧ j = i then (1 : ℂ) else 0)) =
      X.trace * (if i = j then 1 else 0) := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte, and_true, mul_ite, mul_one, mul_zero, mul_one]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hlk
        simp [hlk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · have hji : j ≠ i := fun h ↦ hij h.symm
      simp [hij, hji]
  have hterm2 : (∑ k : m, ∑ l : m,
      X k l * ((if j = l then (1 : ℂ) else 0) * (if k = i then (1 : ℂ) else 0))) = X i j := by
    rw [Finset.sum_eq_single i]
    · rw [Finset.sum_eq_single j]
      · simp
      · intro l _ hlj
        simp [Ne.symm hlj]
      · intro hj
        exact absurd (Finset.mem_univ j) hj
    · intro k _ hki
      simp [hki]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  rw [hterm1, hterm2]
  ring

/-- **Quadratic Casimir identity**: summing the squares of the generators of an `𝔰𝔲(N)`
generator family gives `∑ a, T a ^ 2 = (2 * (|m| - |m|⁻¹)) • 1`. -/
theorem sum_sq_eq_of_isSUNGeneratorFamily {m ι : Type*} [Fintype m] [DecidableEq m]
    [Fintype ι] {T : ι → Matrix m m ℂ} (hT : IsSUNGeneratorFamily T) :
    ∑ a, T a ^ 2 =
      (2 * ((Fintype.card m : ℂ) - (Fintype.card m : ℂ)⁻¹)) • (1 : Matrix m m ℂ) := by
  have h := sum_mul_mul_eq_of_isSUNGeneratorFamily hT (1 : Matrix m m ℂ)
  simp only [Matrix.mul_one, ← sq, Matrix.trace_one] at h
  rw [h]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.one_apply, smul_eq_mul]
  split_ifs <;> ring

end Completeness

end Matrix
