module

public import PaperLib.NumberTheory.UnitEquation.ExceptionalUnit
public import PaperLib.RingTheory.EuclideanDomain.MinimalEuclideanFunction
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import TauCeti.NumberTheory.NumberField.Quadratic.Model

import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Invariants
import TauCeti.NumberTheory.NumberField.WorkedExamples.Sqrt5.Units

/-!
# Exceptional Sequences, the Lenstra Constant, and Lenstra's Norm-Euclidean Criterion

This module develops H. W. Lenstra's 1977 exceptional-unit method for commutative rings and
algebraic number fields, building on `Ring.IsExceptionalUnit` and `Ring.IsExceptionalClique` from
`PaperLib.NumberTheory.UnitEquation.ExceptionalUnit`:

- **Exceptional sequences and the Lenstra constant**: for any commutative ring $R$,
  `Ring.IsExceptionalSeq` characterizes tuples $\omega : \mathrm{Fin}\,m \to R$ whose pairwise
  differences $\omega_i - \omega_j$ ($i \ne j$) are units, bridged directly to
  `Ring.IsExceptionalClique`, and `Ring.lenstraConstant` defines $L(R) \in \mathbb{N} \cup
  \{\infty\}$ as the supremum of lengths of exceptional sequences in $R$.
- **Dihedral `Ring.inverse` symmetry, affine normalization, and residue-quotient bounds**: six-fold
  dihedral closure of `Ring.IsExceptionalUnit` under $u \mapsto 1 - u$ and $u \mapsto u^{-1}$ (via
  `Ring.inverse` on $R$ and on $R^\times$), invariance under invertible affine transformations
  $x \mapsto v x + a$ ($v \in R^\times$), the lower bound $2 \le L(R)$ on commutative rings,
  equivalence between length-$3$ exceptional sequences and exceptional units, injectivity of
  exceptional sequences into proper quotients $R / I$ yielding $m \le |R / I|$ and
  $L(R) \le |R / I|$, and exact evaluations $L(\mathbb{Z}) = 2$ and
  $L(\mathcal{O}_{\mathbb{Q}(\sqrt{5})}) = 4$.
- **Lenstra's norm-Euclidean criterion**: for a number field $K$ with Minkowski constant
  `NumberField.minkowskiConstant`, if $\mathcal{O}_K$ admits an exceptional sequence of length $m$
  with $M_K < m$, then (1) $\mathcal{O}_K$ is a principal ideal domain ($h_K = 1$), (2) every
  $x \in K$ admits $q \in \mathcal{O}_K$ with $|\mathrm{N}_{K/\mathbb{Q}}(x - q)| < 1$, and
  (3) $\alpha \mapsto |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha)|$ is a Euclidean function on
  $\mathcal{O}_K$ (`NumberField.normEuclideanDomain`). Instantiated concretely on
  `QuadraticAlgebra ℚ 5 0` ($\mathbb{Q}(\sqrt{5})$) with $M_{\mathbb{Q}(\sqrt{5})} = \sqrt{5} / 2
  < 4 = L(\mathcal{O}_{\mathbb{Q}(\sqrt{5})})$.

## Main declarations

- `Ring.IsExceptionalSeq`, `Ring.IsExceptionalSeq.isExceptionalClique_range`,
  `Ring.lenstraConstant`: exceptional sequences, clique bridge, and the Lenstra constant
  $L(R) \in \mathbb{N} \cup \{\infty\}$ of a commutative ring $R$.
- `Ring.IsExceptionalUnit.inverse`, `Ring.IsExceptionalUnit.inverse_one_sub`,
  `Ring.IsExceptionalUnit.one_sub_inverse`, `Ring.IsExceptionalUnit.inverse_one_sub_inverse`,
  `Ring.IsExceptionalUnit.inv_units`: six-fold dihedral `Ring.inverse` symmetry.
- `Ring.IsExceptionalSeq.affine`, `Ring.two_le_lenstraConstant`,
  `Ring.exists_isExceptionalSeq_three_iff`, `Ring.three_le_lenstraConstant_iff`: affine invariance,
  lower bound $2 \le L(R)$, and length-$3$ characterization.
- `Ring.IsExceptionalSeq.injective_quotientMk`, `Ring.IsExceptionalSeq.le_natCard_quotient`,
  `Ring.lenstraConstant_le_natCard_quotient`, `Ring.lenstraConstant_int`: residue-quotient
  pigeonhole bounds and exact evaluation on $\mathbb{Z}$.
- `NumberField.isExceptionalUnit_of_minpoly_eq_X_sq_sub_X_sub_one`,
  `NumberField.isExceptionalSeq_four_of_minpoly_eq_X_sq_sub_X_sub_one`,
  `NumberField.natCard_quotient_span_two_of_minpoly_eq_X_sq_sub_X_sub_one`,
  `NumberField.lenstraConstant_ringOfIntegers_of_minpoly_eq_X_sq_sub_X_sub_one`,
  `NumberField.goldenRatioInt`, `NumberField.lenstraConstant_ringOfIntegers_sqrtFive`: golden-ratio
  exceptional sequence of length $4$ and $L(\mathbb{Z}[\varphi]) = 4$.
- `NumberField.minkowskiConstant`, `NumberField.isPrincipalIdealRing_of_minkowskiConstant_lt`,
  `NumberField.classNumber_eq_one_of_minkowskiConstant_lt`,
  `NumberField.exists_norm_sub_lt_one_of_minkowskiConstant_lt`,
  `NumberField.exists_rat_norm_sub_lt_one_of_minkowskiConstant_lt`,
  `NumberField.isEuclideanFunction_natAbs_norm_of_minkowskiConstant_lt`,
  `NumberField.normEuclideanDomain`, `NumberField.normEuclideanDomainSqrtFive`: Lenstra's
  norm-Euclidean criterion and its concrete instantiation on $\mathbb{Q}(\sqrt{5})$.
-/

public section

namespace Ring

section Defs

variable {R : Type*} [CommRing R]

/-- A tuple $\omega : \mathrm{Fin}\,m \to R$ in a commutative ring $R$ is an *exceptional sequence*
of length $m$ if $\omega_i - \omega_j \in R^\times$ for all $i \ne j$. -/
def IsExceptionalSeq {m : ℕ} (ω : Fin m → R) : Prop :=
  ∀ i j : Fin m, i ≠ j → IsUnit (ω i - ω j)

/-- Definitional equality for `Ring.IsExceptionalSeq`. -/
lemma isExceptionalSeq_def {m : ℕ} (ω : Fin m → R) :
    IsExceptionalSeq ω = ∀ i j : Fin m, i ≠ j → IsUnit (ω i - ω j) := by rfl

/-- Unfolding equivalence characterizing `Ring.IsExceptionalSeq`. -/
@[simp, grind =]
theorem isExceptionalSeq_iff {m : ℕ} {ω : Fin m → R} :
    IsExceptionalSeq ω ↔ ∀ i j : Fin m, i ≠ j → IsUnit (ω i - ω j) := by rfl

/-- Every length-$0$ tuple in $R$ is vacuously an exceptional sequence. -/
theorem isExceptionalSeq_zero (ω : Fin 0 → R) : IsExceptionalSeq ω := fun i ↦ Fin.elim0 i

/-- Every length-$1$ tuple in $R$ is vacuously an exceptional sequence. -/
theorem isExceptionalSeq_one (ω : Fin 1 → R) : IsExceptionalSeq ω :=
  fun i j hij ↦ absurd (Subsingleton.elim i j) hij

/-- The range of any exceptional sequence $\omega : \mathrm{Fin}\,m \to R$ is an exceptional clique
(`Ring.IsExceptionalClique`). -/
theorem IsExceptionalSeq.isExceptionalClique_range {m : ℕ} {ω : Fin m → R}
    (hω : IsExceptionalSeq ω) : IsExceptionalClique (Set.range ω) := by
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
  exact hω i j fun hij ↦ hne (congrArg ω hij)

/-- Precomposing an exceptional sequence with an injective index map yields an exceptional
sequence. -/
theorem IsExceptionalSeq.comp_injective {m k : ℕ} {ω : Fin m → R} (hω : IsExceptionalSeq ω)
    {f : Fin k → Fin m} (hf : Function.Injective f) : IsExceptionalSeq (ω ∘ f) :=
  fun i j hij ↦ hω (f i) (f j) fun h ↦ hij (hf h)

/-- Postcomposing an exceptional sequence with a ring homomorphism $f : R \to+* S$ yields an
exceptional sequence in $S$. -/
theorem IsExceptionalSeq.map {S : Type*} [CommRing S] (f : R →+* S) {m : ℕ} {ω : Fin m → R}
    (hω : IsExceptionalSeq ω) : IsExceptionalSeq (f ∘ ω) :=
  fun i j hij ↦ by simpa only [Function.comp_apply, map_sub] using (hω i j hij).map f

/-- A ring isomorphism preserves exceptional sequences. -/
theorem isExceptionalSeq_ringEquiv_iff {S : Type*} [CommRing S] (e : R ≃+* S) {m : ℕ}
    {ω : Fin m → R} : IsExceptionalSeq (e ∘ ω) ↔ IsExceptionalSeq ω :=
  ⟨fun h ↦ by
      have h' := h.map (e.symm : S →+* R)
      rwa [show ((e.symm : S →+* R) ∘ (e ∘ ω)) = ω by ext; simp] at h',
    fun h ↦ h.map (e : R →+* S)⟩

end Defs

/-- The *Lenstra constant* $L(R) \in \mathbb{N} \cup \{\infty\}$ of a commutative ring $R$ is the
supremum in `ℕ∞` of all natural numbers $m$ for which $R$ admits an exceptional sequence of length
$m$. -/
noncomputable def lenstraConstant (R : Type*) [CommRing R] : ℕ∞ :=
  ⨆ (m : ℕ) (_ : ∃ ω : Fin m → R, IsExceptionalSeq ω), (m : ℕ∞)

/-- Definitional equality for `Ring.lenstraConstant`. -/
lemma lenstraConstant_def (R : Type*) [CommRing R] :
    lenstraConstant R = ⨆ (m : ℕ) (_ : ∃ ω : Fin m → R, IsExceptionalSeq ω), (m : ℕ∞) := by rfl

section BasicProperties

variable {R : Type*} [CommRing R]

/-- Every exceptional sequence $\omega : \mathrm{Fin}\,m \to R$ witnesses $m \le L(R)$. -/
theorem le_lenstraConstant_of_isExceptionalSeq {m : ℕ} {ω : Fin m → R}
    (hω : IsExceptionalSeq ω) : (m : ℕ∞) ≤ lenstraConstant R :=
  le_iSup₂_of_le m ⟨ω, hω⟩ le_rfl

/-- Universal upper-bound characterization of `Ring.lenstraConstant`: $L(R) \le b$ if and only if
every exceptional sequence in $R$ of length $m$ satisfies $m \le b$. -/
theorem lenstraConstant_le_iff {b : ℕ∞} :
    lenstraConstant R ≤ b ↔ ∀ (m : ℕ) (ω : Fin m → R), IsExceptionalSeq ω → (m : ℕ∞) ≤ b := by
  rw [lenstraConstant_def, iSup₂_le_iff]
  exact ⟨fun h m ω hω ↦ h m ⟨ω, hω⟩, fun h m ⟨ω, hω⟩ ↦ h m ω hω⟩

/-- Isomorphic commutative rings have equal Lenstra constants. -/
theorem lenstraConstant_congr {S : Type*} [CommRing S] (e : R ≃+* S) :
    lenstraConstant R = lenstraConstant S :=
  le_antisymm
    (lenstraConstant_le_iff.mpr fun _ _ hω ↦ le_lenstraConstant_of_isExceptionalSeq
      (hω.map e.toRingHom))
    (lenstraConstant_le_iff.mpr fun _ _ hω ↦ le_lenstraConstant_of_isExceptionalSeq
      (hω.map e.symm.toRingHom))

/-! ### Six-fold dihedral `Ring.inverse` symmetry of exceptional units -/

/-- If $u \in R$ is an exceptional unit, then its ring inverse $u^{-1}$ (`Ring.inverse u`) is an
exceptional unit. -/
theorem IsExceptionalUnit.inverse {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (Ring.inverse u) := by
  refine ⟨hu.1.ringInverse, ?_⟩
  have h1 : 1 - Ring.inverse u = -(Ring.inverse u * (1 - u)) := by
    calc 1 - Ring.inverse u
        = Ring.inverse u * u - Ring.inverse u * 1 := by rw [Ring.inverse_mul_cancel u hu.1, mul_one]
      _ = -(Ring.inverse u * (1 - u)) := by ring
  exact h1 ▸ (hu.1.ringInverse.mul hu.2).neg

/-- If $u \in R^\times$ is an exceptional unit as a ring element, then $(u^{-1} : R^\times)$ is an
exceptional unit. -/
theorem IsExceptionalUnit.inv_units {u : Rˣ} (hu : IsExceptionalUnit (u : R)) :
    IsExceptionalUnit ((u⁻¹ : Rˣ) : R) := by
  simpa only [Ring.inverse_unit] using hu.inverse

/-- If $u \in R$ is an exceptional unit, then $(1 - u)^{-1}$ (`Ring.inverse (1 - u)`) is an
exceptional unit. -/
theorem IsExceptionalUnit.inverse_one_sub {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (Ring.inverse (1 - u)) := hu.one_sub.inverse

/-- If $u \in R$ is an exceptional unit, then $1 - u^{-1}$ (`1 - Ring.inverse u`) is an
exceptional unit. -/
theorem IsExceptionalUnit.one_sub_inverse {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (1 - Ring.inverse u) := hu.inverse.one_sub

/-- If $u \in R$ is an exceptional unit, then $(1 - u^{-1})^{-1}$
(`Ring.inverse (1 - Ring.inverse u)`) is an exceptional unit. -/
theorem IsExceptionalUnit.inverse_one_sub_inverse {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalUnit (Ring.inverse (1 - Ring.inverse u)) := hu.one_sub_inverse.inverse

/-! ### Affine normalization and length-3 characterization -/

/-- Invertible affine invariance of exceptional sequences: for any exceptional sequence
$\omega : \mathrm{Fin}\,m \to R$, any $v \in R^\times$, and any $a \in R$, the affine image
$i \mapsto v \omega_i + a$ is an exceptional sequence of length $m$. -/
theorem IsExceptionalSeq.affine {m : ℕ} {ω : Fin m → R} (hω : IsExceptionalSeq ω) {v : R}
    (hv : IsUnit v) (a : R) : IsExceptionalSeq (fun i ↦ v * ω i + a) := by
  intro i j hij
  rw [show (v * ω i + a) - (v * ω j + a) = v * (ω i - ω j) by ring]
  exact hv.mul (hω i j hij)

/-- In any commutative ring $R$, the pair $(0, 1) : \mathrm{Fin}\,2 \to R$ is an exceptional
sequence of length $2$. -/
theorem isExceptionalSeq_zero_one : IsExceptionalSeq (![0, 1] : Fin 2 → R) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hij
    | (dsimp; rw [zero_sub]; exact (isUnit_one (M := R)).neg)
    | (dsimp; rw [sub_zero]; exact isUnit_one)

/-- For every exceptional unit $u \in R$, the triple $(0, 1, u) : \mathrm{Fin}\,3 \to R$ is an
exceptional sequence of length $3$. -/
theorem isExceptionalSeq_zero_one_of_isExceptionalUnit {u : R} (hu : IsExceptionalUnit u) :
    IsExceptionalSeq (![0, 1, u] : Fin 3 → R) := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · rw [zero_sub]; exact (isUnit_one (M := R)).neg
  · rw [zero_sub]; exact hu.1.neg
  · rw [sub_zero]; exact isUnit_one
  · exact absurd rfl hij
  · exact hu.2
  · rw [sub_zero]; exact hu.1
  · rw [show u - 1 = -(1 - u) by ring]; exact hu.2.neg
  · exact absurd rfl hij

/-- A commutative ring $R$ admits an exceptional sequence of length $3$ if and only if $R$ contains
an exceptional unit. -/
theorem exists_isExceptionalSeq_three_iff :
    (∃ ω : Fin 3 → R, IsExceptionalSeq ω) ↔ ∃ u : R, IsExceptionalUnit u := by
  refine ⟨?_, fun ⟨u, hu⟩ ↦ ⟨![0, 1, u], isExceptionalSeq_zero_one_of_isExceptionalUnit hu⟩⟩
  rintro ⟨ω, hω⟩
  have h10 : IsUnit (ω 1 - ω 0) := hω 1 0 (by decide)
  refine ⟨Ring.inverse (ω 1 - ω 0) * (ω 2 - ω 0), h10.ringInverse.mul (hω 2 0 (by decide)), ?_⟩
  have heq : 1 - Ring.inverse (ω 1 - ω 0) * (ω 2 - ω 0) =
      Ring.inverse (ω 1 - ω 0) * (ω 1 - ω 2) := by
    calc 1 - Ring.inverse (ω 1 - ω 0) * (ω 2 - ω 0)
        = Ring.inverse (ω 1 - ω 0) * (ω 1 - ω 0) - Ring.inverse (ω 1 - ω 0) * (ω 2 - ω 0) := by
            rw [Ring.inverse_mul_cancel _ h10]
      _ = Ring.inverse (ω 1 - ω 0) * (ω 1 - ω 2) := by ring
  exact heq ▸ h10.ringInverse.mul (hω 1 2 (by decide))

/-- A commutative ring $R$ satisfies $3 \le L(R)$ if and only if $R$ contains an exceptional
unit. -/
theorem three_le_lenstraConstant_iff :
    3 ≤ lenstraConstant R ↔ ∃ u : R, IsExceptionalUnit u := by
  rw [← exists_isExceptionalSeq_three_iff]
  refine ⟨fun h3 ↦ ?_, fun ⟨ω, hω⟩ ↦ le_lenstraConstant_of_isExceptionalSeq hω⟩
  by_contra hno
  have hle2 : lenstraConstant R ≤ 2 := lenstraConstant_le_iff.mpr fun m ω hω ↦ by
    by_contra hgt
    push Not at hgt
    have hm3 : 3 ≤ m := by exact_mod_cast Order.add_one_le_of_lt hgt
    exact hno ⟨ω ∘ Fin.castLE hm3, hω.comp_injective (Fin.castLE_injective hm3)⟩
  exact absurd (h3.trans hle2) (by norm_num)

/-! ### Residue-quotient pigeonhole bounds and integer evaluation -/

/-- For every proper ideal $I \subsetneq R$ and every exceptional sequence
$\omega : \mathrm{Fin}\,m \to R$, the composite $\mathrm{Fin}\,m \xrightarrow{\omega} R \to R / I$
is injective. -/
theorem IsExceptionalSeq.injective_quotientMk {m : ℕ} {ω : Fin m → R} (hω : IsExceptionalSeq ω)
    {I : Ideal R} (hI : I ≠ ⊤) : Function.Injective (fun i ↦ Ideal.Quotient.mk I (ω i)) :=
  fun i j hij ↦ by_contra fun hne ↦ hI (I.eq_top_of_isUnit_mem (Ideal.Quotient.eq.mp hij)
    (hω i j hne))

/-- Residue-quotient pigeonhole bound for exceptional sequences: if $I \subsetneq R$ is a proper
ideal with finite quotient $R / I$, then every exceptional sequence $\omega : \mathrm{Fin}\,m \to R$
satisfies $m \le |R / I|$. -/
theorem IsExceptionalSeq.le_natCard_quotient {m : ℕ} {ω : Fin m → R} (hω : IsExceptionalSeq ω)
    {I : Ideal R} (hI : I ≠ ⊤) [Finite (R ⧸ I)] : m ≤ Nat.card (R ⧸ I) := by
  simpa only [Nat.card_eq_fintype_card, Fintype.card_fin] using
    Nat.card_le_card_of_injective (fun i ↦ Ideal.Quotient.mk I (ω i)) (hω.injective_quotientMk hI)

/-- Residue-quotient upper bound for the Lenstra constant: for every proper ideal $I \subsetneq R$
with finite quotient $R / I$, we have $L(R) \le |R / I|$. -/
theorem lenstraConstant_le_natCard_quotient {I : Ideal R} (hI : I ≠ ⊤) [Finite (R ⧸ I)] :
    lenstraConstant R ≤ (Nat.card (R ⧸ I) : ℕ∞) :=
  lenstraConstant_le_iff.mpr fun _ _ hω ↦ Nat.cast_le.mpr (hω.le_natCard_quotient hI)

end BasicProperties

/-- Every commutative ring $R$ satisfies $2 \le L(R)$, witnessed by $(0, 1)$. -/
theorem two_le_lenstraConstant (R : Type*) [CommRing R] : 2 ≤ lenstraConstant R :=
  le_lenstraConstant_of_isExceptionalSeq (isExceptionalSeq_zero_one (R := R))

/-- On a trivial (subsingleton) commutative ring $R$, every tuple is an exceptional sequence and
$L(R) = \infty$. -/
@[simp]
theorem lenstraConstant_of_subsingleton (R : Type*) [CommRing R] [Subsingleton R] :
    lenstraConstant R = ⊤ := by
  rw [eq_top_iff, ← ENat.iSup_natCast]
  exact iSup_le fun m ↦ le_lenstraConstant_of_isExceptionalSeq
    (ω := fun _ : Fin m ↦ (0 : R)) fun _ _ _ ↦ isUnit_of_subsingleton _

/-- Non-vacuity witness: there exists an element of $\mathbb{Z}$ that is not an exceptional
unit. -/
theorem exists_not_isExceptionalUnit_int : ∃ u : ℤ, ¬ IsExceptionalUnit u :=
  ⟨0, not_isExceptionalUnit_int 0⟩

/-- Exact evaluation of the Lenstra constant on $\mathbb{Z}$: $L(\mathbb{Z}) = 2$. -/
@[simp]
theorem lenstraConstant_int : lenstraConstant ℤ = 2 := by
  refine le_antisymm ?_ (two_le_lenstraConstant ℤ)
  by_contra hgt
  push Not at hgt
  obtain ⟨u, hu⟩ := three_le_lenstraConstant_iff.mp (Order.add_one_le_of_lt hgt)
  exact not_isExceptionalUnit_int u hu

end Ring

namespace NumberField

open Module NumberField NumberField.InfinitePlace NumberField.mixedEmbedding
open MeasureTheory MeasureTheory.Measure ZSpan Submodule Polynomial
open scoped NumberField nonZeroDivisors Real ENNReal NNReal Pointwise

/-! ### Exact evaluation on the golden-ratio ring -/

section GoldenRatioPresentation

variable {K : Type*} [Field K] [NumberField K] {θ : 𝓞 K}

omit [NumberField K] in
/-- Any root $\theta \in \mathcal{O}_K$ of $X^2 - X - 1$ is an exceptional unit of
$\mathcal{O}_K$: $\theta (\theta - 1) = 1$ and $(1 - \theta)(-\theta) = 1$. -/
theorem isExceptionalUnit_of_minpoly_eq_X_sq_sub_X_sub_one
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) : Ring.IsExceptionalUnit θ := by
  have hmul := TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin
  exact ⟨isUnit_iff_exists_inv.mpr ⟨θ - 1, hmul⟩,
    isUnit_iff_exists_inv.mpr ⟨-θ, by linear_combination hmul⟩⟩

omit [NumberField K] in
/-- For any root $\theta \in \mathcal{O}_K$ of $X^2 - X - 1$, the tuple
$(0, 1, \theta, \theta + 1) : \mathrm{Fin}\,4 \to \mathcal{O}_K$ is an exceptional sequence of
length $4$ in $\mathcal{O}_K$. -/
theorem isExceptionalSeq_four_of_minpoly_eq_X_sq_sub_X_sub_one
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) :
    Ring.IsExceptionalSeq (![0, 1, θ, θ + 1] : Fin 4 → 𝓞 K) := by
  have hmul := TauCeti.NumberField.Sqrt5.mul_sub_one_eq_one hmin
  have huθ : IsUnit θ := isUnit_iff_exists_inv.mpr ⟨θ - 1, hmul⟩
  have hu_sub : IsUnit (1 - θ) := isUnit_iff_exists_inv.mpr ⟨-θ, by linear_combination hmul⟩
  have hu_add : IsUnit (θ + 1) := (show θ + 1 = θ * θ by linear_combination -hmul) ▸ huθ.mul huθ
  intro i j hij
  fin_cases i <;> fin_cases j <;> dsimp
  · exact absurd rfl hij
  · rw [zero_sub]; exact (isUnit_one (M := 𝓞 K)).neg
  · rw [zero_sub]; exact huθ.neg
  · rw [zero_sub]; exact hu_add.neg
  · rw [sub_zero]; exact isUnit_one
  · exact absurd rfl hij
  · exact hu_sub
  · rw [show 1 - (θ + 1) = -θ by ring]; exact huθ.neg
  · rw [sub_zero]; exact huθ
  · rw [show θ - 1 = -(1 - θ) by ring]; exact hu_sub.neg
  · exact absurd rfl hij
  · rw [show θ - (θ + 1) = -1 by ring]; exact (isUnit_one (M := 𝓞 K)).neg
  · rw [sub_zero]; exact hu_add
  · rw [add_sub_cancel_right]; exact huθ
  · rw [add_sub_cancel_left]; exact isUnit_one
  · exact absurd rfl hij

/-- In $\mathbb{Q}(\sqrt{5})$ presented by an algebraic integer $\theta$ with minimal polynomial
$X^2 - X - 1$, the residue quotient $\mathcal{O}_K / 2\mathcal{O}_K$ has cardinality $4$. -/
theorem natCard_quotient_span_two_of_minpoly_eq_X_sq_sub_X_sub_one
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Nat.card (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) = 4 := by
  have : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
  rw [← Ideal.absNorm_eq_natCard, show (2 : 𝓞 K) = ((2 : ℕ) : 𝓞 K) by norm_cast,
    Ideal.absNorm_span_natCast, RingOfIntegers.rank,
    TauCeti.NumberField.Sqrt5.finrank_eq_two hmin hgen]
  norm_num

/-- Exact evaluation of the Lenstra constant on $\mathcal{O}_K$ for $\mathbb{Q}(\sqrt{5})$:
$L(\mathcal{O}_K) = 4$. -/
theorem lenstraConstant_ringOfIntegers_of_minpoly_eq_X_sq_sub_X_sub_one
    (hmin : minpoly ℤ θ = X ^ 2 - X - 1) (hgen : Algebra.adjoin ℚ {(θ : K)} = ⊤) :
    Ring.lenstraConstant (𝓞 K) = 4 := by
  have hprime : (Ideal.span {(2 : 𝓞 K)}).IsPrime := by
    simpa only [Ideal.map_span, Set.image_singleton, map_ofNat] using
      TauCeti.NumberField.Sqrt5.isPrime_map_span_two hmin hgen
  have hcard := natCard_quotient_span_two_of_minpoly_eq_X_sq_sub_X_sub_one hmin hgen
  have : Finite (𝓞 K ⧸ Ideal.span {(2 : 𝓞 K)}) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; decide)
  refine le_antisymm ?_ (Ring.le_lenstraConstant_of_isExceptionalSeq
    (isExceptionalSeq_four_of_minpoly_eq_X_sq_sub_X_sub_one hmin))
  exact (Ring.lenstraConstant_le_natCard_quotient hprime.ne_top).trans_eq (by rw [hcard]; rfl)

end GoldenRatioPresentation

/-! ### Lenstra's norm-Euclidean criterion -/

/-- The *Minkowski constant* of an algebraic number field $K$ of degree $n = [K : \mathbb{Q}]$ with
$r_2$ complex places and discriminant $\Delta_K$:
\[
  M_K := \left(\frac{4}{\pi}\right)^{r_2} \frac{n!}{n^n} \sqrt{|\Delta_K|}.
\] -/
noncomputable def minkowskiConstant (K : Type*) [Field K] [NumberField K] : ℝ :=
  (4 / Real.pi) ^ nrComplexPlaces K * ((finrank ℚ K).factorial : ℝ) /
    (finrank ℚ K : ℝ) ^ finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)|

/-- Definitional formula for `NumberField.minkowskiConstant`. -/
lemma minkowskiConstant_def (K : Type*) [Field K] [NumberField K] :
    minkowskiConstant K =
      (4 / Real.pi) ^ nrComplexPlaces K * ((finrank ℚ K).factorial : ℝ) /
        (finrank ℚ K : ℝ) ^ finrank ℚ K * Real.sqrt |(NumberField.discr K : ℝ)| := by rfl

/-- For every number field $K$, the Minkowski constant $M_K$ is strictly positive. -/
theorem minkowskiConstant_pos (K : Type*) [Field K] [NumberField K] :
    0 < minkowskiConstant K := by
  rw [minkowskiConstant_def]
  have hn : 0 < finrank ℚ K := finrank_pos
  have hd : (NumberField.discr K : ℝ) ≠ 0 := Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K)
  positivity

private lemma minkowski_vol_ident {n r₁ r₂ : ℕ} {ρ d : ℝ}
    (hn : 0 < n) (hd : 0 < d) (hrank : r₁ + 2 * r₂ = n) :
    (2 : ℝ) ^ r₁ * (Real.pi / 2) ^ r₂ / (n.factorial : ℝ) * (ρ * (n : ℝ) / 2) ^ n =
      ρ ^ n / ((4 / Real.pi) ^ r₂ * (n.factorial : ℝ) / (n : ℝ) ^ n * Real.sqrt d) *
        ((2 : ℝ)⁻¹ ^ r₂ * Real.sqrt d) := by
  have hpow2 : (2 : ℝ) ^ r₁ * (ρ * (n : ℝ) / 2) ^ n =
      ρ ^ n * (n : ℝ) ^ n * (2 : ℝ)⁻¹ ^ (2 * r₂) := by
    rw [← hrank, div_pow, mul_pow, pow_add (2 : ℝ) r₁ (2 * r₂), inv_pow]; field_simp
  have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
  have hsq0 : Real.sqrt d ≠ 0 := (Real.sqrt_pos.mpr hd).ne'
  have hfn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hfac0 : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2r : (2 : ℝ)⁻¹ ^ (2 * r₂) * (Real.pi / 2) ^ r₂ = (Real.pi / 4) ^ r₂ * (2 : ℝ)⁻¹ ^ r₂ := by
    rw [pow_mul, show ((2 : ℝ)⁻¹) ^ 2 = (1 / 4 : ℝ) by norm_num, ← mul_pow, ← mul_pow]
    congr 1; ring
  calc (2 : ℝ) ^ r₁ * (Real.pi / 2) ^ r₂ / (n.factorial : ℝ) * (ρ * (n : ℝ) / 2) ^ n
      = ((2 : ℝ) ^ r₁ * (ρ * (n : ℝ) / 2) ^ n) * (Real.pi / 2) ^ r₂ / (n.factorial : ℝ) := by ring
    _ = ρ ^ n * (n : ℝ) ^ n * ((2 : ℝ)⁻¹ ^ (2 * r₂) * (Real.pi / 2) ^ r₂) / (n.factorial : ℝ) := by
        rw [hpow2]; ring
    _ = ρ ^ n * (n : ℝ) ^ n * ((Real.pi / 4) ^ r₂ * (2 : ℝ)⁻¹ ^ r₂) / (n.factorial : ℝ) := by
        rw [h2r]
    _ = ρ ^ n / ((4 / Real.pi) ^ r₂ * (n.factorial : ℝ) / (n : ℝ) ^ n * Real.sqrt d) *
          ((2 : ℝ)⁻¹ ^ r₂ * Real.sqrt d) := by rw [div_pow, div_pow]; field_simp

private lemma norm_le_of_convexBodySumFun_le {K : Type*} [Field K] [NumberField K]
    {y : K} {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hy : convexBodySumFun (mixedEmbedding K y) ≤ ρ * (finrank ℚ K : ℝ)) :
    |(Algebra.norm ℚ y : ℝ)| ≤ ρ ^ finrank ℚ K := by
  have hn_pos : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr finrank_pos
  rw [← Real.rpow_natCast, ← Real.rpow_le_rpow_iff (abs_nonneg _) (Real.rpow_nonneg hρ _)
    (inv_pos.mpr hn_pos), ← Real.rpow_mul hρ, mul_inv_cancel₀ hn_pos.ne', Real.rpow_one]
  refine le_of_mul_le_mul_right (le_trans ?_ ((convexBodySum_mem K _).mp hy)) hn_pos
  rw [← le_div_iff₀ hn_pos, ← sum_mult_eq, Nat.cast_sum]
  refine le_trans ?_ (Real.geom_mean_le_arith_mean Finset.univ _ _ (fun _ _ ↦ Nat.cast_nonneg _)
    (by rw [← Nat.cast_sum, sum_mult_eq, Nat.cast_pos]; exact finrank_pos)
    (fun _ _ ↦ AbsoluteValue.nonneg _ _))
  rw [← Rat.cast_abs, ← prod_eq_abs_norm]; simp_rw [Real.rpow_natCast]; exact le_rfl

private lemma norm_lt_of_eq_sub_convexBodySum {K : Type*} [Field K] [NumberField K]
    {y : K} {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_pow_lt_one : ρ ^ finrank ℚ K < 1)
    {s₁ s₂ : mixedSpace K}
    (hs₁ : s₁ ∈ convexBodySum K (ρ * (finrank ℚ K : ℝ) / 2))
    (hs₂ : s₂ ∈ convexBodySum K (ρ * (finrank ℚ K : ℝ) / 2))
    (hdiff : mixedEmbedding K y = s₂ + (-s₁)) :
    |(Algebra.norm ℚ y : ℝ)| < 1 := by
  refine (norm_le_of_convexBodySumFun_le hρ_pos.le ?_).trans_lt hρ_pow_lt_one
  rw [hdiff]
  calc convexBodySumFun (s₂ + -s₁)
      ≤ convexBodySumFun s₂ + convexBodySumFun (-s₁) := convexBodySumFun_add_le _ _
    _ = convexBodySumFun s₂ + convexBodySumFun s₁ := by rw [convexBodySumFun_neg]
    _ ≤ ρ * (finrank ℚ K : ℝ) / 2 + ρ * (finrank ℚ K : ℝ) / 2 := add_le_add hs₂ hs₁
    _ = ρ * (finrank ℚ K : ℝ) := by ring

private lemma exists_ringOfIntegers_of_mem_lattice {K : Type*} [Field K] [NumberField K]
    (g : (span ℤ (Set.range (latticeBasis K))).toAddSubgroup) :
    ∃ a : 𝓞 K, mixedEmbedding K (a : K) = (g : mixedSpace K) := by
  obtain ⟨a, ha⟩ := (mem_span_latticeBasis _).mp g.prop
  change (mixedEmbedding K).comp (algebraMap (𝓞 K) K) a = (g : mixedSpace K) at ha
  exact ⟨a, by rwa [RingHom.comp_apply, ← RingOfIntegers.coe_eq_algebraMap] at ha⟩

private lemma pairwise_disjoint_translates_convexBodySum {K : Type*} [Field K] [NumberField K]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_pow_lt_one : ρ ^ finrank ℚ K < 1) (c : mixedSpace K) :
    let Λ := (span ℤ (Set.range (latticeBasis K))).toAddSubgroup
    let S := convexBodySum K (ρ * (finrank ℚ K : ℝ) / 2)
    Pairwise fun g₁ g₂ : Λ ↦ Disjoint (g₁ +ᵥ (c +ᵥ S)) (g₂ +ᵥ (c +ᵥ S)) := by
  intro Λ S g₁ g₂ hne
  rw [Set.disjoint_iff_inter_eq_empty]
  by_contra hnon
  obtain ⟨w, ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩, _, ⟨s₂, hs₂, rfl⟩, hweq⟩ :=
    Set.ne_empty_iff_nonempty.mp hnon
  change (g₂ : mixedSpace K) + (c + s₂) = (g₁ : mixedSpace K) + (c + s₁) at hweq
  have hdiff : ((g₁ - g₂ : Λ) : mixedSpace K) = s₂ - s₁ := by
    rw [AddSubgroup.coe_sub]
    exact sub_eq_sub_iff_add_eq_add.mpr (by
      calc (g₁ : mixedSpace K) + s₁ = (g₁ : mixedSpace K) + (c + s₁) - c := by abel
        _ = (g₂ : mixedSpace K) + (c + s₂) - c := by rw [hweq]
        _ = s₂ + (g₂ : mixedSpace K) := by abel)
  obtain ⟨a, ha⟩ := exists_ringOfIntegers_of_mem_lattice (g₁ - g₂)
  have hnorm_lt : |(Algebra.norm ℚ (a : K) : ℝ)| < 1 :=
    norm_lt_of_eq_sub_convexBodySum hρ_pos hρ_pow_lt_one hs₁ hs₂
      (by rw [ha, hdiff, sub_eq_add_neg])
  have ha0 : a = 0 := by_contra fun ha_ne ↦ by
    have h1 : (1 : ℝ) ≤ |(Algebra.norm ℚ (a : K) : ℝ)| := by
      rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, ← Int.cast_one, Int.cast_le]
      exact Int.one_le_abs (Algebra.norm_ne_zero_iff.mpr ha_ne)
    linarith
  refine hne (sub_eq_zero.mp (Subtype.ext ?_))
  change ((g₁ - g₂ : Λ) : mixedSpace K) = 0
  rw [← ha, ha0, RingOfIntegers.coe_eq_algebraMap, map_zero, map_zero]

private lemma norm_sub_unit_inv_mul {K : Type*} [Field K] [NumberField K]
    (u : (𝓞 K)ˣ) (b : 𝓞 K) (x : K) :
    |(Algebra.norm ℚ (x - (((↑u⁻¹ : 𝓞 K) * b : 𝓞 K) : K)) : ℝ)| =
      |(Algebra.norm ℚ (((u : 𝓞 K) : K) * x - (b : K)) : ℝ)| := by
  have hu_inv : ((u : 𝓞 K) : K) * ((↑u⁻¹ : 𝓞 K) : K) = 1 := by
    simpa only [map_mul, map_one, RingOfIntegers.coe_eq_algebraMap] using
      congrArg (algebraMap (𝓞 K) K) (Units.mul_inv u)
  have hmul : ((u : 𝓞 K) : K) * (x - (((↑u⁻¹ : 𝓞 K) * b : 𝓞 K) : K)) =
      ((u : 𝓞 K) : K) * x - (b : K) := by
    rw [show (((↑u⁻¹ : 𝓞 K) * b : 𝓞 K) : K) = ((↑u⁻¹ : 𝓞 K) : K) * (b : K) by
      simp only [← RingOfIntegers.coe_eq_algebraMap, map_mul]]
    calc ((u : 𝓞 K) : K) * (x - ((↑u⁻¹ : 𝓞 K) : K) * (b : K))
        = ((u : 𝓞 K) : K) * x - (((u : 𝓞 K) : K) * ((↑u⁻¹ : 𝓞 K) : K)) * (b : K) := by ring
      _ = ((u : 𝓞 K) : K) * x - (b : K) := by rw [hu_inv, one_mul]
  have hunorm : |(Algebra.norm ℚ ((u : 𝓞 K) : K) : ℝ)| = 1 := by
    have habsZ : |Algebra.norm ℤ (u : 𝓞 K)| = 1 :=
      Int.isUnit_iff_abs_eq.mp ((Units.isUnit u).map (Algebra.norm ℤ))
    rw [← Algebra.coe_norm_int, Rat.cast_intCast, ← Int.cast_abs, habsZ, Int.cast_one]
  rw [← hmul, map_mul, Rat.cast_mul, abs_mul, hunorm, one_mul]

section LenstraCriterion

variable {K : Type*} [Field K] [NumberField K]

/-- **Lenstra's Norm-Euclidean Criterion, Part (1a)**: if $\mathcal{O}_K$ admits an exceptional
sequence $\omega : \mathrm{Fin}\,m \to \mathcal{O}_K$ with $M_K < m$, then $\mathcal{O}_K$ is a
principal ideal domain. -/
theorem isPrincipalIdealRing_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) :
    IsPrincipalIdealRing (𝓞 K) := by
  have : Infinite (𝓞 K) := Module.Free.infinite ℤ (𝓞 K)
  refine RingOfIntegers.isPrincipalIdealRing_of_isPrincipal_of_norm_le fun I hI ↦ ?_
  have hI_nat : Ideal.absNorm (I : Ideal (𝓞 K)) < m := Nat.cast_lt.mp <|
    (hI.trans_eq (by rw [minkowskiNormBound, minkowskiConstant_def]; ring)).trans_lt hm
  by_cases htop : (I : Ideal (𝓞 K)) = ⊤
  · exact htop ▸ top_isPrincipal
  · exfalso
    have hcard := (Ideal.absNorm_eq_natCard (I : Ideal (𝓞 K))).symm
    have : Finite (𝓞 K ⧸ (I : Ideal (𝓞 K))) := Nat.finite_of_card_ne_zero
      (by rw [hcard]; exact (Ideal.absNorm_pos_of_nonZeroDivisors I).ne')
    exact not_lt_of_ge (hcard ▸ hω.le_natCard_quotient htop) hI_nat

/-- **Lenstra's Norm-Euclidean Criterion, Part (1b)**: if $\mathcal{O}_K$ admits an exceptional
sequence $\omega : \mathrm{Fin}\,m \to \mathcal{O}_K$ with $M_K < m$, then $K$ has class number
$h_K = 1$. -/
theorem classNumber_eq_one_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) :
    NumberField.classNumber K = 1 :=
  NumberField.classNumber_eq_one_iff.mpr (isPrincipalIdealRing_of_minkowskiConstant_lt hω hm)

/-- **Lenstra's Norm-Euclidean Criterion, Part (2)** (real-valued norm form): if $\mathcal{O}_K$
admits an exceptional sequence $\omega : \mathrm{Fin}\,m \to \mathcal{O}_K$ with $M_K < m$, then
for every $x \in K$ there exists $q \in \mathcal{O}_K$ such that
$|(\mathrm{N}_{K/\mathbb{Q}}(x - q) : \mathbb{R})| < 1$. -/
theorem exists_norm_sub_lt_one_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) (x : K) :
    ∃ q : 𝓞 K, |(Algebra.norm ℚ (x - (q : K)) : ℝ)| < 1 := by
  classical
  have hM_pos : 0 < minkowskiConstant K := minkowskiConstant_pos K
  have hm_pos : 0 < (m : ℝ) := hM_pos.trans hm
  have hratio_pos : 0 < minkowskiConstant K / (m : ℝ) := div_pos hM_pos hm_pos
  have hn_pos_nat : 0 < finrank ℚ K := finrank_pos
  have hn_pos : 0 < (finrank ℚ K : ℝ) := Nat.cast_pos.mpr hn_pos_nat
  let r₀ : ℝ := (minkowskiConstant K / (m : ℝ)) ^ (finrank ℚ K : ℝ)⁻¹
  have hr₀_pos : 0 < r₀ := Real.rpow_pos_of_pos hratio_pos _
  have hr₀_lt_one : r₀ < 1 :=
    Real.rpow_lt_one hratio_pos.le ((div_lt_one hm_pos).mpr hm) (inv_pos.mpr hn_pos)
  let ρ : ℝ := (r₀ + 1) / 2
  have hρ_gt : r₀ < ρ := by dsimp [ρ]; linarith
  have hρ_pos : 0 < ρ := hr₀_pos.trans hρ_gt
  have hρ_pow_lt_one : ρ ^ finrank ℚ K < 1 :=
    pow_lt_one₀ hρ_pos.le (by dsimp [ρ]; linarith) hn_pos_nat.ne'
  have hρ_pow_gt : minkowskiConstant K / (m : ℝ) < ρ ^ finrank ℚ K := by
    have hr₀_pow : r₀ ^ finrank ℚ K = minkowskiConstant K / (m : ℝ) := by
      dsimp only [r₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
        inv_mul_cancel₀ hn_pos.ne', Real.rpow_one]
    exact hr₀_pow ▸ pow_lt_pow_left₀ hρ_gt hr₀_pos.le hn_pos_nat.ne'
  let S : Set (mixedSpace K) := convexBodySum K (ρ * (finrank ℚ K : ℝ) / 2)
  let F : Set (mixedSpace K) := fundamentalDomain (latticeBasis K)
  let Λ : AddSubgroup (mixedSpace K) := (span ℤ (Set.range (latticeBasis K))).toAddSubgroup
  have h_fund : IsAddFundamentalDomain Λ F volume :=
    ZSpan.isAddFundamentalDomain' (latticeBasis K) volume
  have h_cnt : Countable Λ := by
    change Countable (span ℤ (Set.range (latticeBasis K))); infer_instance
  have hS_null : NullMeasurableSet S volume :=
    (convexBodySum_compact K _).isClosed.measurableSet.nullMeasurableSet
  have hF_null : NullMeasurableSet F volume := h_fund.nullMeasurableSet
  have hvol_S : volume S =
      ENNReal.ofReal (ρ ^ finrank ℚ K / minkowskiConstant K) * volume F := by
    dsimp only [S, F]
    rw [convexBodySum_volume, volume_fundamentalDomain_latticeBasis]
    have hd_pos : 0 < |(NumberField.discr K : ℝ)| :=
      abs_pos.mpr (Int.cast_ne_zero.mpr (NumberField.discr_ne_zero K))
    have hfac : (convexBodySumFactor K : ℝ≥0∞) =
        ENNReal.ofReal ((2 : ℝ) ^ nrRealPlaces K * (Real.pi / 2) ^ nrComplexPlaces K /
          ((finrank ℚ K).factorial : ℝ)) := by
      rw [convexBodySumFactor, ENNReal.ofReal_div_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos _)),
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow zero_le_two,
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_div_of_pos zero_lt_two,
        ENNReal.ofReal_ofNat, ← NNReal.coe_real_pi, ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_natCast, ENNReal.coe_div (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)),
        ENNReal.coe_mul, ENNReal.coe_pow, ENNReal.coe_pow, ENNReal.coe_ofNat,
        ENNReal.coe_div two_ne_zero, ENNReal.coe_ofNat, ENNReal.coe_natCast]
    have hlat : (2 : ℝ≥0∞)⁻¹ ^ nrComplexPlaces K * ↑(NNReal.sqrt ‖NumberField.discr K‖₊) =
        ENNReal.ofReal ((2 : ℝ)⁻¹ ^ nrComplexPlaces K * Real.sqrt |(NumberField.discr K : ℝ)|) := by
      have hsq : ENNReal.ofReal (Real.sqrt |(NumberField.discr K : ℝ)|) =
          ↑(NNReal.sqrt ‖NumberField.discr K‖₊) := by
        rw [show |(NumberField.discr K : ℝ)| = (‖NumberField.discr K‖₊ : ℝ) by
          rw [coe_nnNorm, Int.norm_eq_abs], ← Real.coe_sqrt, ENNReal.ofReal_coe_nnreal]
      rw [ENNReal.ofReal_mul (by positivity), hsq, ENNReal.ofReal_pow (by positivity),
        ENNReal.ofReal_inv_of_pos zero_lt_two, ENNReal.ofReal_ofNat]
    rw [hfac, hlat, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), minkowskiConstant_def]
    exact congrArg ENNReal.ofReal
      (minkowski_vol_ident hn_pos_nat hd_pos (card_add_two_mul_card_eq_rank K))
  have hm_vol_gt : volume F < (m : ℝ≥0∞) * volume S := by
    rw [hvol_S, ← mul_assoc, ← ENNReal.ofReal_natCast m, ← ENNReal.ofReal_mul hm_pos.le]
    have hgt1 : 1 < (m : ℝ) * (ρ ^ finrank ℚ K / minkowskiConstant K) := by
      rw [← mul_div_assoc, one_lt_div hM_pos, mul_comm]; exact (div_lt_iff₀ hm_pos).mp hρ_pow_gt
    have hlt_one :
        (1 : ℝ≥0∞) < ENNReal.ofReal ((m : ℝ) * (ρ ^ finrank ℚ K / minkowskiConstant K)) := by
      rw [← ENNReal.ofReal_one]
      exact (ENNReal.ofReal_lt_ofReal_iff (zero_lt_one.trans hgt1)).mpr hgt1
    have hF0 : volume F ≠ 0 := ZSpan.measure_fundamentalDomain_ne_zero (latticeBasis K)
    simpa only [one_mul, mul_one, mul_comm (volume F)] using ENNReal.mul_lt_mul_right hF0
      (fundamentalDomain_isBounded (latticeBasis K)).measure_lt_top.ne hlt_one
  let T : Fin m → Set (mixedSpace K) := fun i ↦ mixedEmbedding K (((ω i : 𝓞 K) : K) * x) +ᵥ S
  let E : Fin m → Set (mixedSpace K) := fun i ↦ ⋃ g : Λ, (g +ᵥ T i) ∩ F
  have hT_null : ∀ i : Fin m, NullMeasurableSet (T i) volume := fun _ ↦ hS_null.vadd _
  have hE_vol : ∀ i : Fin m, volume (E i) = volume S := fun i ↦ by
    have haedisj :
        Pairwise fun g₁ g₂ : Λ ↦ AEDisjoint volume ((g₁ +ᵥ T i) ∩ F) ((g₂ +ᵥ T i) ∩ F) :=
      (pairwise_disjoint_translates_convexBodySum hρ_pos hρ_pow_lt_one _).mono
        fun _ _ h ↦ (h.mono inf_le_left inf_le_left).aedisjoint
    have hTv : volume (T i) = volume S :=
      measure_vadd (volume : Measure (mixedSpace K)) (mixedEmbedding K (((ω i : 𝓞 K) : K) * x)) S
    rw [measure_iUnion₀ haedisj (fun g ↦ ((hT_null i).vadd g).inter hF_null),
      ← h_fund.measure_eq_tsum (T i), hTv]
  have hnot_disj : ¬ Pairwise (Function.onFun Disjoint E) := fun hpair ↦ by
    have hE_null : ∀ i : Fin m, NullMeasurableSet (E i) volume :=
      fun i ↦ NullMeasurableSet.iUnion fun g ↦ ((hT_null i).vadd g).inter hF_null
    have hle : ∑ i : Fin m, volume (E i) ≤ volume F := by
      rw [← tsum_fintype (L := .unconditional _) (fun i : Fin m ↦ volume (E i)),
        ← measure_iUnion₀ (hpair.mono fun _ _ hij ↦ hij.aedisjoint) hE_null]
      exact measure_mono fun z hz ↦ by
        rcases Set.mem_iUnion.mp hz with ⟨i, hz⟩
        rcases Set.mem_iUnion.mp hz with ⟨g, hg⟩
        exact hg.2
    simp only [hE_vol, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hle
    exact not_lt_of_ge hle hm_vol_gt
  rw [Pairwise] at hnot_disj; push Not at hnot_disj
  rcases hnot_disj with ⟨i, j, hij, hnd⟩
  obtain ⟨w, hw₁, hw₂⟩ := Set.not_disjoint_iff.mp hnd
  simp only [E, Set.mem_iUnion] at hw₁ hw₂
  rcases hw₁ with ⟨g₁, ⟨_, ⟨s₁, hs₁, rfl⟩, rfl⟩, -⟩
  rcases hw₂ with ⟨g₂, ⟨_, ⟨s₂, hs₂, rfl⟩, hweq⟩, -⟩
  obtain ⟨b, hb⟩ := exists_ringOfIntegers_of_mem_lattice (g₂ - g₁)
  rcases hω i j hij with ⟨u, hu⟩
  have hdiff : mixedEmbedding K (((u : 𝓞 K) : K) * x - (b : K)) = s₂ + (-s₁) := by
    have hdu : ((u : 𝓞 K) : K) = ((ω i : 𝓞 K) : K) - ((ω j : 𝓞 K) : K) := by
      simp only [hu, ← RingOfIntegers.coe_eq_algebraMap, map_sub]
    change (g₂ : mixedSpace K) + (mixedEmbedding K (((ω j : 𝓞 K) : K) * x) + s₂) =
      (g₁ : mixedSpace K) + (mixedEmbedding K (((ω i : 𝓞 K) : K) * x) + s₁) at hweq
    rw [map_sub, hb, hdu, sub_mul, map_sub, AddSubgroup.coe_sub]
    calc mixedEmbedding K (((ω i : 𝓞 K) : K) * x) - mixedEmbedding K (((ω j : 𝓞 K) : K) * x) -
            ((g₂ : mixedSpace K) - (g₁ : mixedSpace K))
        = ((g₁ : mixedSpace K) + (mixedEmbedding K (((ω i : 𝓞 K) : K) * x) + s₁)) -
            (g₂ : mixedSpace K) - mixedEmbedding K (((ω j : 𝓞 K) : K) * x) - s₁ := by abel
      _ = ((g₂ : mixedSpace K) + (mixedEmbedding K (((ω j : 𝓞 K) : K) * x) + s₂)) -
            (g₂ : mixedSpace K) - mixedEmbedding K (((ω j : 𝓞 K) : K) * x) - s₁ := by rw [hweq]
      _ = s₂ + -s₁ := by abel
  exact ⟨(↑u⁻¹ : 𝓞 K) * b, (norm_sub_unit_inv_mul u b x).trans_lt
    (norm_lt_of_eq_sub_convexBodySum hρ_pos hρ_pow_lt_one hs₁ hs₂ hdiff)⟩

/-- **Lenstra's Norm-Euclidean Criterion, Part (2)** (rational norm form): if $\mathcal{O}_K$
admits an exceptional sequence $\omega : \mathrm{Fin}\,m \to \mathcal{O}_K$ with $M_K < m$, then
for every $x \in K$ there exists $q \in \mathcal{O}_K$ such that
$|\mathrm{N}_{K/\mathbb{Q}}(x - q)| < 1$ in $\mathbb{Q}$. -/
theorem exists_rat_norm_sub_lt_one_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) (x : K) :
    ∃ q : 𝓞 K, |Algebra.norm ℚ (x - (q : K))| < 1 := by
  obtain ⟨q, hq⟩ := exists_norm_sub_lt_one_of_minkowskiConstant_lt hω hm x
  exact ⟨q, by rwa [← Rat.cast_abs, ← Rat.cast_one, Rat.cast_lt] at hq⟩

/-- **Lenstra's Norm-Euclidean Criterion, Part (3a)**: if $\mathcal{O}_K$ admits an exceptional
sequence $\omega : \mathrm{Fin}\,m \to \mathcal{O}_K$ with $M_K < m$, then the absolute norm
$\alpha \mapsto |\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(\alpha)| \in \mathbb{N}$ is a Euclidean
function on $\mathcal{O}_K$. -/
theorem isEuclideanFunction_natAbs_norm_of_minkowskiConstant_lt {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) :
    EuclideanDomain.IsEuclideanFunction (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) := by
  rw [EuclideanDomain.isEuclideanFunction_iff_forall]
  intro α β hβ
  have hβK : (β : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hβ
  obtain ⟨q, hq⟩ := exists_rat_norm_sub_lt_one_of_minkowskiConstant_lt hω hm ((α : K) / (β : K))
  refine ⟨q, α - q * β, by ring, Or.inr ?_⟩
  have hdiff : ((α - q * β : 𝓞 K) : K) = (β : K) * ((α : K) / (β : K) - (q : K)) := by
    simp only [← RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul]
    rw [mul_sub, mul_div_cancel₀ _ hβK, mul_comm]
  have hnormK : |Algebra.norm ℚ ((α - q * β : 𝓞 K) : K)| < |Algebra.norm ℚ (β : K)| := by
    rw [hdiff, map_mul, abs_mul]
    simpa only [mul_one] using mul_lt_mul_of_pos_left hq
      (abs_pos.mpr (Algebra.norm_ne_zero_iff.mpr hβK))
  rwa [← Algebra.coe_norm_int, ← Algebra.coe_norm_int, ← Int.cast_abs, ← Int.cast_abs,
    Int.cast_lt, Int.abs_eq_natAbs, Int.abs_eq_natAbs, Int.ofNat_lt] at hnormK

/-- **Lenstra's Norm-Euclidean Criterion, Part (3b)**: Euclidean domain structure on
$\mathcal{O}_K$ with remainder relation $|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(a)| <
|\mathrm{N}_{\mathcal{O}_K/\mathbb{Z}}(b)|$ whenever $\mathcal{O}_K$ admits an exceptional sequence
whose length $m$ satisfies $M_K < m$. -/
@[instance_reducible]
noncomputable def normEuclideanDomain {m : ℕ} {ω : Fin m → 𝓞 K}
    (hω : Ring.IsExceptionalSeq ω) (hm : minkowskiConstant K < (m : ℝ)) :
    EuclideanDomain (𝓞 K) :=
  let f : 𝓞 K → ℕ := fun α ↦ (Algebra.norm ℤ α).natAbs
  have hdiv : ∀ (a : 𝓞 K) {b : 𝓞 K}, b ≠ 0 → ∃ q r : 𝓞 K, b * q + r = a ∧ f r < f b :=
    fun a {b} hb ↦ by
      obtain ⟨q, r, hqr, rfl | hlt⟩ :=
        (isEuclideanFunction_natAbs_norm_of_minkowskiConstant_lt hω hm).exists_div_mod a hb
      · refine ⟨q, 0, by rw [hqr, mul_comm], ?_⟩
        simpa only [f, Algebra.norm_zero, Int.natAbs_zero, Int.natAbs_pos] using
          (Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 K)).mpr hb
      · exact ⟨q, r, by rw [hqr, mul_comm], hlt⟩
  { quotient := fun a b ↦ by classical exact if hb : b = 0 then 0 else (hdiv a hb).choose
    quotient_zero := fun _ ↦ by simp
    remainder := fun a b ↦ by
      classical exact if hb : b = 0 then a else (hdiv a hb).choose_spec.choose
    quotient_mul_add_remainder_eq := fun a b ↦ by
      classical
      by_cases hb : b = 0
      · simp [hb]
      · simp only [hb, ↓reduceDIte]; exact (hdiv a hb).choose_spec.choose_spec.1
    r := fun a b ↦ (Algebra.norm ℤ a).natAbs < (Algebra.norm ℤ b).natAbs
    r_wellFounded := InvImage.wf (fun α : 𝓞 K ↦ (Algebra.norm ℤ α).natAbs) wellFounded_lt
    remainder_lt := fun a {b} hb ↦ by
      classical simp only [hb, ↓reduceDIte]; exact (hdiv a hb).choose_spec.choose_spec.2
    mul_left_not_lt := fun a {b} hb ↦ by
      simp only [not_lt, map_mul, Int.natAbs_mul]
      exact Nat.le_mul_of_pos_right _
        (Int.natAbs_pos.mpr ((Algebra.norm_ne_zero_iff (R := ℤ) (S := 𝓞 K)).mpr hb)) }

end LenstraCriterion

/-! ### Concrete instantiation on `QuadraticAlgebra ℚ 5 0` ($\mathbb{Q}(\sqrt{5})$) -/

section SqrtFiveWitness

/-- The integer $5$ is not a square in $\mathbb{Z}$. -/
scoped instance instFactNotIsSquareFiveInt : Fact (¬ IsSquare (5 : ℤ)) :=
  ⟨(Int.prime_iff_natAbs_prime.mpr (by decide)).not_isSquare⟩

/-- The rational $5$ is not a square in $\mathbb{Q}$, endowing `QuadraticAlgebra ℚ 5 0` with its
canonical `Field` and `NumberField` instances. -/
scoped instance instFactNotIsSquareFiveRat : Fact (¬ IsSquare (5 : ℚ)) :=
  ⟨by simpa using (Rat.isSquare_intCast_iff (z := 5)).not.mpr instFactNotIsSquareFiveInt.out⟩

private lemma five_mod_four : (5 : ℤ) % 4 = 1 := by decide

private lemma minpoly_sqrtFive_omega :
    minpoly ℤ (NumberField.integralSqrt
      (by simpa using (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 5)) :
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 5 0) ^ 2 =
          algebraMap ℤ (QuadraticAlgebra ℚ 5 0) 5)) = X ^ 2 - C (5 : ℤ) :=
  NumberField.minpoly_integralSqrt (d := (5 : ℤ)) _ (Fact.out : ¬ IsSquare (5 : ℚ))

private lemma adjoin_sqrtFive_omega :
    Algebra.adjoin ℚ {((NumberField.integralSqrt
      (by simpa using (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := 5)) :
        (QuadraticAlgebra.omega : QuadraticAlgebra ℚ 5 0) ^ 2 =
          algebraMap ℤ (QuadraticAlgebra ℚ 5 0) 5) :
      𝓞 (QuadraticAlgebra ℚ 5 0)) : QuadraticAlgebra ℚ 5 0)} = ⊤ := by
  rw [RingOfIntegers.coe_eq_algebraMap, NumberField.algebraMap_integralSqrt]
  exact QuadraticAlgebra.adjoin_omega_eq_top

/-- The golden ratio $\varphi = (1 + \sqrt{5}) / 2$ as an element of the ring of integers
$\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$ of the concrete quadratic field `QuadraticAlgebra ℚ 5 0`. -/
noncomputable def goldenRatioInt : 𝓞 (QuadraticAlgebra ℚ 5 0) :=
  NumberField.halfGen minpoly_sqrtFive_omega five_mod_four

/-- Definitional formula for `NumberField.goldenRatioInt` coerced into `QuadraticAlgebra ℚ 5 0`. -/
@[simp, grind =]
theorem coe_goldenRatioInt :
    (goldenRatioInt : QuadraticAlgebra ℚ 5 0) = (1 + QuadraticAlgebra.omega) / 2 := by
  rw [goldenRatioInt, NumberField.coe_halfGen, RingOfIntegers.coe_eq_algebraMap,
    NumberField.algebraMap_integralSqrt]

/-- The minimal polynomial of `NumberField.goldenRatioInt` over $\mathbb{Z}$ is $X^2 - X - 1$. -/
theorem minpoly_goldenRatioInt : minpoly ℤ goldenRatioInt = X ^ 2 - X - 1 := by
  rw [goldenRatioInt, NumberField.minpoly_halfGen minpoly_sqrtFive_omega five_mod_four]
  norm_num [sub_eq_add_neg]

/-- The golden ratio `NumberField.goldenRatioInt` generates `QuadraticAlgebra ℚ 5 0` over
$\mathbb{Q}$. -/
theorem adjoin_rat_goldenRatioInt :
    Algebra.adjoin ℚ {(goldenRatioInt : QuadraticAlgebra ℚ 5 0)} = ⊤ :=
  NumberField.adjoin_rat_halfGen_eq_top minpoly_sqrtFive_omega adjoin_sqrtFive_omega five_mod_four

/-- In $\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$, the golden ratio $\varphi$ is an exceptional unit. -/
theorem isExceptionalUnit_goldenRatioInt : Ring.IsExceptionalUnit goldenRatioInt :=
  isExceptionalUnit_of_minpoly_eq_X_sq_sub_X_sub_one minpoly_goldenRatioInt

/-- Non-vacuity witness: there exists an exceptional unit in the nontrivial integral domain
$\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$. -/
theorem exists_isExceptionalUnit_ringOfIntegers_sqrtFive :
    ∃ u : 𝓞 (QuadraticAlgebra ℚ 5 0), Ring.IsExceptionalUnit u :=
  ⟨goldenRatioInt, isExceptionalUnit_goldenRatioInt⟩

/-- Non-vacuity negative witness: $0 \in \mathcal{O}_{\mathbb{Q}(\sqrt{5})}$ is not an exceptional
unit. -/
theorem exists_not_isExceptionalUnit_ringOfIntegers_sqrtFive :
    ∃ u : 𝓞 (QuadraticAlgebra ℚ 5 0), ¬ Ring.IsExceptionalUnit u :=
  ⟨0, fun h ↦ not_isUnit_zero h.1⟩

/-- The quadruple $(0, 1, \varphi, \varphi + 1)$ is an exceptional sequence of length $4$ in
$\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$. -/
theorem isExceptionalSeq_goldenRatioInt :
    Ring.IsExceptionalSeq
      (![0, 1, goldenRatioInt, goldenRatioInt + 1] : Fin 4 → 𝓞 (QuadraticAlgebra ℚ 5 0)) :=
  isExceptionalSeq_four_of_minpoly_eq_X_sq_sub_X_sub_one minpoly_goldenRatioInt

/-- Non-vacuity negative witness for `Ring.IsExceptionalSeq`: the constant-zero sequence of length
$2$ in $\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$ is not an exceptional sequence. -/
theorem not_isExceptionalSeq_const_zero_sqrtFive :
    ¬ Ring.IsExceptionalSeq (fun _ : Fin 2 ↦ (0 : 𝓞 (QuadraticAlgebra ℚ 5 0))) :=
  fun h ↦ not_isUnit_zero (M₀ := 𝓞 (QuadraticAlgebra ℚ 5 0)) (by simpa using h 0 1 (by decide))

/-- The quotient $\mathcal{O}_{\mathbb{Q}(\sqrt{5})} / (2)$ has cardinality $4$. -/
@[simp]
theorem natCard_quotient_span_two_sqrtFive :
    Nat.card (𝓞 (QuadraticAlgebra ℚ 5 0) ⧸
      Ideal.span {(2 : 𝓞 (QuadraticAlgebra ℚ 5 0))}) = 4 :=
  natCard_quotient_span_two_of_minpoly_eq_X_sq_sub_X_sub_one minpoly_goldenRatioInt
    adjoin_rat_goldenRatioInt

/-- Exact evaluation of the Lenstra constant on $\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$:
$L(\mathcal{O}_{\mathbb{Q}(\sqrt{5})}) = 4$. -/
@[simp]
theorem lenstraConstant_ringOfIntegers_sqrtFive :
    Ring.lenstraConstant (𝓞 (QuadraticAlgebra ℚ 5 0)) = 4 :=
  lenstraConstant_ringOfIntegers_of_minpoly_eq_X_sq_sub_X_sub_one minpoly_goldenRatioInt
    adjoin_rat_goldenRatioInt

/-- The Minkowski constant of $\mathbb{Q}(\sqrt{5})$ satisfies
$M_{\mathbb{Q}(\sqrt{5})} = \sqrt{5} / 2 < 4$. -/
theorem minkowskiConstant_sqrtFive_lt_four :
    minkowskiConstant (QuadraticAlgebra ℚ 5 0) < 4 := by
  rw [minkowskiConstant_def,
    TauCeti.NumberField.Sqrt5.nrComplexPlaces_eq_zero minpoly_goldenRatioInt
      adjoin_rat_goldenRatioInt,
    TauCeti.NumberField.Sqrt5.finrank_eq_two minpoly_goldenRatioInt adjoin_rat_goldenRatioInt,
    TauCeti.NumberField.Sqrt5.discr_eq_five minpoly_goldenRatioInt adjoin_rat_goldenRatioInt]
  have hsqrt : Real.sqrt 5 < 3 := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  norm_num [Nat.factorial]; linarith

/-- Applying Lenstra's norm-Euclidean criterion to the exceptional sequence
$(0, 1, \varphi, \varphi + 1)$ of length $4 > \sqrt{5} / 2 = M_{\mathbb{Q}(\sqrt{5})}$, the
absolute norm is a Euclidean function on $\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$. -/
theorem isEuclideanFunction_natAbs_norm_sqrtFive :
    EuclideanDomain.IsEuclideanFunction
      (fun α : 𝓞 (QuadraticAlgebra ℚ 5 0) ↦ (Algebra.norm ℤ α).natAbs) :=
  isEuclideanFunction_natAbs_norm_of_minkowskiConstant_lt isExceptionalSeq_goldenRatioInt
    (by exact_mod_cast minkowskiConstant_sqrtFive_lt_four)

/-- Active `EuclideanDomain` witness on $\mathcal{O}_{\mathbb{Q}(\sqrt{5})}$ constructed directly
from Lenstra's norm-Euclidean criterion. -/
@[instance_reducible]
noncomputable def normEuclideanDomainSqrtFive :
    EuclideanDomain (𝓞 (QuadraticAlgebra ℚ 5 0)) :=
  normEuclideanDomain isExceptionalSeq_goldenRatioInt
    (by exact_mod_cast minkowskiConstant_sqrtFive_lt_four)

end SqrtFiveWitness

end NumberField
