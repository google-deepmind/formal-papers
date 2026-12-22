module

public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.AdjointReflection
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.CartanScheme
public import PaperLib.RepresentationTheory.NicholsAlgebraClassification.RankOne
public import Mathlib.Basic.Complex.Basic

import Mathlib.RingTheory.RootsOfUnity.Complex

/-!
# Standard Cartan Reflection Stability, Disconnected Commutation, and Rank-Two Regimes

Combining braided skew derivations and quantum Serre factors with Lusztig–Heckenberger reflections
separates disconnected braided commutation from connected generalized Dynkin diagrams, establishes
Rosso–Lusztig twist stability of standard Drinfeld–Jimbo Cartan braidings (`reflectBraidingWord`)
and exact Cartan-matrix recovery under `quantumTruncOrder` bounds, proves the single-bond diagonal
preservation criterion, and separates the three connected rank-two regimes: standard Cartan type
$A_2$ (`drinfeldJimboA2Braiding`), odd-isotropic $\mathfrak{sl}(2 \mid 1)$ (`superSl21Braiding`),
and Heckenberger's `12`-th root `5`-chamber non-Cartan scheme (`heckenbergerTwelveBraiding`).

## Main declarations

- `NicholsAlgebra.IsStandardCartanBraiding`, `NicholsAlgebra.reflectBraidingWord`,
  `NicholsAlgebra.isTwistEquiv_reflectBraiding_of_row_cartan`,
  `NicholsAlgebra.IsStandardCartanBraiding.isTwistEquiv_reflectBraidingWord`,
  `NicholsAlgebra.IsStandardCartanBraiding.braidedCartanMatrix_eq_of_lt_quantumTruncOrder`,
  `NicholsAlgebra.IsStandardCartanBraiding.braidedCartanMatrix_eq_of_quantumTruncOrder_eq_top`
- `NicholsAlgebra.reflectBraiding_diag_of_eq_neg_one`,
  `NicholsAlgebra.reflectBraiding_diag_eq_self_iff_of_eq_neg_one`,
  `NicholsAlgebra.comm_mem_nicholsRadical_iff`, `NicholsAlgebra.mul_ι_eq_smul_comm_iff_not_adj`,
  `NicholsAlgebra.finTwo_diagramGraph_connected_iff`,
  `NicholsAlgebra.mul_ι_zero_one_eq_smul_comm_iff_not_connected`
- `NicholsAlgebra.drinfeldJimboA2Braiding`, `NicholsAlgebra.superSl21Braiding`,
  `NicholsAlgebra.heckenbergerTwelveExps`, `NicholsAlgebra.heckenbergerTwelveBraiding`,
  `NicholsAlgebra.isTwistEquiv_heckenbergerTwelveBraiding_iff`,
  `NicholsAlgebra.braidedCartanMatrix_heckenbergerTwelveBraiding`,
  `NicholsAlgebra.isTwistEquiv_reflectBraiding_heckenbergerTwelveBraiding`,
  `NicholsAlgebra.exists_complex_five_chamber_nichols_braiding`
-/

@[expose] public section

open scoped Matrix

namespace NicholsAlgebra

/-! ### 1. Standard Drinfeld–Jimbo Cartan braidings and Rosso–Lusztig reflection stability -/

section StandardCartanGroup

variable {I G : Type*} [CommGroup G]

/-- A diagonal braiding matrix `q : Matrix I I G` over a commutative group `G` is of **standard
Drinfeld–Jimbo Cartan type** with integer matrix `A : Matrix I I ℤ` when
`mutualBraiding q i j = q i i ^ A i j` for all `i, j : I`. -/
def IsStandardCartanBraiding (A : Matrix I I ℤ) (q : Matrix I I G) : Prop :=
  ∀ i j : I, mutualBraiding q i j = q i i ^ A i j

theorem isStandardCartanBraiding_def (A : Matrix I I ℤ) (q : Matrix I I G) :
    IsStandardCartanBraiding A q = ∀ i j : I, mutualBraiding q i j = q i i ^ A i j := rfl

@[simp, grind =] theorem isStandardCartanBraiding_iff {A : Matrix I I ℤ} {q : Matrix I I G} :
    IsStandardCartanBraiding A q ↔ ∀ i j : I, mutualBraiding q i j = q i i ^ A i j := Iff.rfl

/-- Twist-equivalent diagonal braiding matrices satisfy `IsStandardCartanBraiding A`
simultaneously. -/
theorem IsTwistEquiv.isStandardCartanBraiding_iff {A : Matrix I I ℤ} {q q' : Matrix I I G}
    (h : IsTwistEquiv q q') : IsStandardCartanBraiding A q ↔ IsStandardCartanBraiding A q' := by
  rcases isTwistEquiv_iff.mp h with ⟨hdiag, hmut⟩
  simp only [NicholsAlgebra.isStandardCartanBraiding_iff, hdiag, hmut]

/-- Transposing a diagonal braiding matrix preserves `IsStandardCartanBraiding A`. -/
theorem IsStandardCartanBraiding.of_transpose {A : Matrix I I ℤ} {q : Matrix I I G}
    (hq : IsStandardCartanBraiding A q) : IsStandardCartanBraiding A qᵀ :=
  ((isTwistEquiv_transpose q).isStandardCartanBraiding_iff).mpr hq

/-- Equivalence form of `IsStandardCartanBraiding.of_transpose`. -/
@[grind =] theorem isStandardCartanBraiding_transpose_iff {A : Matrix I I ℤ}
    {q : Matrix I I G} : IsStandardCartanBraiding A qᵀ ↔ IsStandardCartanBraiding A q :=
  (isTwistEquiv_transpose q).isStandardCartanBraiding_iff

/-- Entrywise inversion `invBraiding q` preserves `IsStandardCartanBraiding A`. -/
theorem IsStandardCartanBraiding.of_invBraiding {A : Matrix I I ℤ} {q : Matrix I I G}
    (hq : IsStandardCartanBraiding A q) : IsStandardCartanBraiding A (invBraiding q) := by
  rw [isStandardCartanBraiding_iff] at hq ⊢
  intro i j
  rw [mutualBraiding_invBraiding, hq i j, invBraiding_apply, inv_zpow]

/-- Equivalence form of `IsStandardCartanBraiding.of_invBraiding`. -/
@[grind =] theorem isStandardCartanBraiding_invBraiding_iff {A : Matrix I I ℤ}
    {q : Matrix I I G} :
    IsStandardCartanBraiding A (invBraiding q) ↔ IsStandardCartanBraiding A q :=
  ⟨fun h ↦ by simpa using h.of_invBraiding, IsStandardCartanBraiding.of_invBraiding⟩

/-- Row-`i` Rosso–Lusztig diagonal invariance: if `q : Matrix I I G` satisfies
`∀ k, mutualBraiding q i k = q i i ^ A i k`, then reflecting `q` at `i` along row `A i` fixes
every diagonal entry `q j j`. -/
theorem reflectBraiding_diag_eq_of_row_cartan {A : Matrix I I ℤ} {i : I}
    {q : Matrix I I G} (hrow : ∀ k : I, mutualBraiding q i k = q i i ^ A i k) (j : I) :
    reflectBraiding i (A i) q j j = q j j := by
  rw [reflectBraiding_diag, hrow j, ← zpow_mul, mul_assoc, ← zpow_add,
    show A i j ^ 2 + A i j * -A i j = 0 by ring, zpow_zero, mul_one]

/-- Row-`i` Rosso–Lusztig mutual-braiding invariance: if `q : Matrix I I G` satisfies
`∀ k, mutualBraiding q i k = q i i ^ A i k`, then reflecting `q` at `i` along row `A i` preserves
every symmetrized mutual braiding `mutualBraiding q j k`. -/
theorem mutualBraiding_reflectBraiding_eq_of_row_cartan {A : Matrix I I ℤ} {i : I}
    {q : Matrix I I G} (hrow : ∀ k : I, mutualBraiding q i k = q i i ^ A i k) (j k : I) :
    mutualBraiding (reflectBraiding i (A i) q) j k = mutualBraiding q j k := by
  rw [mutualBraiding_reflectBraiding, hrow k, hrow j, ← zpow_mul, ← zpow_mul]
  calc
    mutualBraiding q j k * q i i ^ (2 * A i j * A i k) * q i i ^ (A i k * -A i j) *
        q i i ^ (A i j * -A i k)
        = mutualBraiding q j k *
            ((q i i ^ (2 * A i j * A i k) * q i i ^ (A i k * -A i j)) *
              q i i ^ (A i j * -A i k)) := by simp only [mul_assoc]
    _ = mutualBraiding q j k := by
          rw [← zpow_add, ← zpow_add,
            show 2 * A i j * A i k + A i k * -A i j + A i j * -A i k = 0 by ring,
            zpow_zero, mul_one]

/-- **Row-`i` Rosso–Lusztig twist-stability theorem**: if `A i i = 2` and `q` satisfies the row-`i`
Cartan condition `∀ k, mutualBraiding q i k = q i i ^ A i k`, then `reflectBraiding i (A i) q` is
twist equivalent to `q` itself. -/
theorem isTwistEquiv_reflectBraiding_of_row_cartan {A : Matrix I I ℤ} {i : I} (ha : A i i = 2)
    {q : Matrix I I G} (hrow : ∀ k : I, mutualBraiding q i k = q i i ^ A i k) :
    IsTwistEquiv (reflectBraiding i (A i) q) q := by
  classical
  exact isTwistEquiv_iff.mpr ⟨fun j ↦ if hij : j = i then hij ▸ reflectBraiding_self_self ha q
    else reflectBraiding_diag_eq_of_row_cartan hrow j,
    mutualBraiding_reflectBraiding_eq_of_row_cartan hrow⟩

/-- Global single-step twist stability of a standard Drinfeld–Jimbo Cartan braiding: when
`∀ i, A i i = 2` and `IsStandardCartanBraiding A q`, every reflection `reflectBraiding i (A i) q`
is twist equivalent to `q`. -/
theorem IsStandardCartanBraiding.isTwistEquiv_reflectBraiding {A : Matrix I I ℤ}
    (hA : ∀ i : I, A i i = 2) {q : Matrix I I G} (hq : IsStandardCartanBraiding A q) (i : I) :
    IsTwistEquiv (reflectBraiding i (A i) q) q :=
  isTwistEquiv_reflectBraiding_of_row_cartan (hA i) (isStandardCartanBraiding_iff.mp hq i)

/-- Global single-step Cartan-type preservation: when `∀ i, A i i = 2` and
`IsStandardCartanBraiding A q`, `reflectBraiding i (A i) q` is again of standard Cartan type with
the same matrix `A` for every `i : I`. -/
theorem IsStandardCartanBraiding.of_reflectBraiding {A : Matrix I I ℤ}
    (hA : ∀ i : I, A i i = 2) {q : Matrix I I G} (hq : IsStandardCartanBraiding A q) (i : I) :
    IsStandardCartanBraiding A (reflectBraiding i (A i) q) :=
  ((hq.isTwistEquiv_reflectBraiding hA i).isStandardCartanBraiding_iff).mpr hq

/-- Equivalence form of `IsStandardCartanBraiding.of_reflectBraiding` when `∀ i, A i i = 2`. -/
theorem isStandardCartanBraiding_reflectBraiding_iff {A : Matrix I I ℤ}
    (hA : ∀ i : I, A i i = 2) {q : Matrix I I G} (i : I) :
    IsStandardCartanBraiding A (reflectBraiding i (A i) q) ↔ IsStandardCartanBraiding A q :=
  ⟨fun h ↦ by simpa [reflectBraiding_reflectBraiding (hA i)] using h.of_reflectBraiding hA i,
    fun h ↦ h.of_reflectBraiding hA i⟩

/-- Iterated Lusztig–Heckenberger reflection along a word `w : List I` with row-assignment
`c : I → I → ℤ`, applying the head reflection first:
`reflectBraidingWord c [] q = q` and
`reflectBraidingWord c (i :: w) q = reflectBraidingWord c w (reflectBraiding i (c i) q)`. -/
def reflectBraidingWord (c : I → I → ℤ) : List I → Matrix I I G → Matrix I I G
  | [], q => q
  | i :: w, q => reflectBraidingWord c w (reflectBraiding i (c i) q)

theorem reflectBraidingWord_def (c : I → I → ℤ) (w : List I) (q : Matrix I I G) :
    reflectBraidingWord c w q =
      match w with
      | [] => q
      | i :: rest => reflectBraidingWord c rest (reflectBraiding i (c i) q) := by
  cases w <;> rfl

@[simp, grind =] theorem reflectBraidingWord_nil (c : I → I → ℤ) (q : Matrix I I G) :
    reflectBraidingWord c [] q = q := rfl

@[simp, grind =] theorem reflectBraidingWord_cons (c : I → I → ℤ) (i : I) (w : List I)
    (q : Matrix I I G) :
    reflectBraidingWord c (i :: w) q = reflectBraidingWord c w (reflectBraiding i (c i) q) := rfl

/-- Concatenation law for `reflectBraidingWord`. -/
@[simp, grind =] theorem reflectBraidingWord_append (c : I → I → ℤ) (v w : List I)
    (q : Matrix I I G) :
    reflectBraidingWord c (v ++ w) q = reflectBraidingWord c w (reflectBraidingWord c v q) := by
  induction v generalizing q with
  | nil => rfl
  | cons i v ih => exact ih (reflectBraiding i (c i) q)

/-- `reflectBraidingWord` preserves twist equivalence of diagonal braiding matrices. -/
theorem IsTwistEquiv.reflectBraidingWord {q q' : Matrix I I G} (h : IsTwistEquiv q q')
    (c : I → I → ℤ) (w : List I) :
    IsTwistEquiv (NicholsAlgebra.reflectBraidingWord c w q)
      (NicholsAlgebra.reflectBraidingWord c w q') := by
  induction w generalizing q q' with
  | nil => exact h
  | cons i w ih => exact ih (h.reflectBraiding i (c i))

/-- **Iterated Rosso–Lusztig word stability**: if `∀ i, A i i = 2` and
`IsStandardCartanBraiding A q`, then `reflectBraidingWord A w q` remains in `[q]_{\mathrm{tw}}` for
every reflection word `w : List I`. -/
theorem IsStandardCartanBraiding.isTwistEquiv_reflectBraidingWord {A : Matrix I I ℤ}
    (hA : ∀ i : I, A i i = 2) {q : Matrix I I G} (hq : IsStandardCartanBraiding A q)
    (w : List I) : IsTwistEquiv (reflectBraidingWord A w q) q := by
  induction w generalizing q with
  | nil => exact IsTwistEquiv.refl q
  | cons i w ih =>
    exact (ih (hq.of_reflectBraiding hA i)).trans (hq.isTwistEquiv_reflectBraiding hA i)

/-- **Iterated Cartan-type word preservation**: if `∀ i, A i i = 2` and
`IsStandardCartanBraiding A q`, then `reflectBraidingWord A w q` satisfies
`IsStandardCartanBraiding A` for every reflection word `w : List I`. -/
theorem IsStandardCartanBraiding.of_reflectBraidingWord {A : Matrix I I ℤ}
    (hA : ∀ i : I, A i i = 2) {q : Matrix I I G} (hq : IsStandardCartanBraiding A q)
    (w : List I) : IsStandardCartanBraiding A (reflectBraidingWord A w q) :=
  ((hq.isTwistEquiv_reflectBraidingWord hA w).isStandardCartanBraiding_iff).mpr hq

end StandardCartanGroup

section StandardCartanField

variable {I K : Type*} [Field K]

/-- Off-diagonal Cartan-integer recovery for a standard Drinfeld–Jimbo Cartan braiding
`q : Matrix I I Kˣ` at `i ≠ j` when `A i j = -(m : ℤ)` (`m : ℕ`), `(q i i : K) ≠ 1`, and
`(m : ℕ∞) < quantumTruncOrder (q i i : K)`. -/
theorem IsStandardCartanBraiding.braidedCartanInt_eq_neg_of_lt_quantumTruncOrder
    {A : Matrix I I ℤ} {q : Matrix I I Kˣ} (hq : IsStandardCartanBraiding A q)
    {i j : I} (hij : i ≠ j) {m : ℕ} (haij : A i j = -(m : ℤ))
    (hqi : (q i i : K) ≠ 1) (htrunc : (m : ℕ∞) < quantumTruncOrder (q i i : K)) :
    IsAdmissibleAt (valMatrix q) i j ∧ braidedCartanInt (valMatrix q) i j = A i j := by
  let u : Kˣ := q i i
  have hmut : ((mutualBraiding q i j : Kˣ) : K) = ((u ^ (-(m : ℤ)) : Kˣ) : K) := by
    rw [(isStandardCartanBraiding_iff.mp hq) i j, haij]
  have hz : serreFactor (valMatrix q) i j m = 0 := by
    rw [serreFactor_def, valMatrix_apply, mutualBraiding_valMatrix, hmut, zpow_neg, zpow_natCast,
      Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
      mul_inv_cancel₀ (pow_ne_zero m (Units.ne_zero u)), sub_self, mul_zero]
  have hmin : ∀ s < m, serreFactor (valMatrix q) i j s ≠ 0 := fun s hs ↦ by
    rw [serreFactor_def, valMatrix_apply, mutualBraiding_valMatrix, hmut]
    have hs1_lt : ((s + 1 : ℕ) : ℕ∞) < quantumTruncOrder (u : K) :=
      lt_of_le_of_lt (Nat.cast_le.mpr (by omega : s + 1 ≤ m)) htrunc
    refine mul_ne_zero (qInt_ne_zero_of_lt_quantumTruncOrder (by omega) hs1_lt) fun hsub ↦ ?_
    have hpow_eq : (u : K) ^ s * ((u ^ (-(m : ℤ)) : Kˣ) : K) = 1 :=
      (sub_eq_zero.mp hsub).symm
    have hd : 1 ≤ m - s := by omega
    have hpow_diff : (u : K) ^ (m - s) = 1 := by
      have hmul : (u : K) ^ (m - s) * ((u : K) ^ s * ((u ^ (-(m : ℤ)) : Kˣ) : K)) =
          (u : K) ^ (m - s) := by rw [hpow_eq, mul_one]
      rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel (by omega : s ≤ m), zpow_neg, zpow_natCast,
        Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
        mul_inv_cancel₀ (pow_ne_zero m (Units.ne_zero u))] at hmul
      exact hmul.symm
    have hq_zero : QAnalogue.qInt (u : K) (m - s) = 0 :=
      (qInt_eq_zero_iff_pow_eq_one hqi).mpr hpow_diff
    have hd_lt : ((m - s : ℕ) : ℕ∞) < quantumTruncOrder (u : K) :=
      lt_of_le_of_lt (Nat.cast_le.mpr (by omega : m - s ≤ m)) htrunc
    exact qInt_ne_zero_of_lt_quantumTruncOrder hd hd_lt hq_zero
  exact ⟨(rootStringLen_eq_of_serreFactor_eq_zero hij hz hmin).1,
    (braidedCartanInt_eq_neg_of_serreFactor_eq_zero hij hz hmin).trans haij.symm⟩

/-- Exact Cartan-matrix recovery for a standard Drinfeld–Jimbo Cartan braiding `q : Matrix I I Kˣ`
associated to a generalized Cartan matrix `A` under the sharp truncation bound: whenever for every
`i ≠ j` and `m : ℕ` with `A i j = -(m : ℤ)`, `(q i i : K) ≠ 1` and
`(m : ℕ∞) < quantumTruncOrder (q i i : K)`, `q` is everywhere admissible and
`braidedCartanMatrix (valMatrix q) = A`. -/
theorem IsStandardCartanBraiding.braidedCartanMatrix_eq_of_lt_quantumTruncOrder
    {A : Matrix I I ℤ} (hA : A.IsGeneralizedCartan) {q : Matrix I I Kˣ}
    (hq : IsStandardCartanBraiding A q)
    (hqi : ∀ i j : I, i ≠ j → (q i i : K) ≠ 1)
    (htrunc : ∀ i j : I, i ≠ j → ∀ m : ℕ, A i j = -(m : ℤ) →
      (m : ℕ∞) < quantumTruncOrder (q i i : K)) :
    (∀ i j : I, IsAdmissibleAt (valMatrix q) i j) ∧ braidedCartanMatrix (valMatrix q) = A := by
  have hpair : ∀ i j : I, IsAdmissibleAt (valMatrix q) i j ∧
      braidedCartanInt (valMatrix q) i j = A i j := fun i j ↦ by
    classical
    by_cases hij : i = j
    · subst hij
      exact ⟨isAdmissibleAt_self _ i, (braidedCartanInt_self _ i).trans (hA.diag i).symm⟩
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (neg_nonneg.mpr (hA.offDiag_nonpos i j hij))
      have haij : A i j = -(m : ℤ) := by omega
      exact hq.braidedCartanInt_eq_neg_of_lt_quantumTruncOrder hij haij (hqi i j hij)
        (htrunc i j hij m haij)
  exact ⟨fun i j ↦ (hpair i j).1, Matrix.ext fun i j ↦
    (braidedCartanMatrix_apply _ i j).trans (hpair i j).2⟩

/-- Generic Drinfeld–Jimbo Cartan-matrix recovery: if `A.IsGeneralizedCartan`,
`IsStandardCartanBraiding A q`, and for every `i : I` one has `(q i i : K) ≠ 1` and
`quantumTruncOrder (q i i : K) = ⊤`, then `q` is everywhere admissible and
`braidedCartanMatrix (valMatrix q) = A` unconditionally. -/
theorem IsStandardCartanBraiding.braidedCartanMatrix_eq_of_quantumTruncOrder_eq_top
    {A : Matrix I I ℤ} (hA : A.IsGeneralizedCartan) {q : Matrix I I Kˣ}
    (hq : IsStandardCartanBraiding A q) (hqi : ∀ i : I, (q i i : K) ≠ 1)
    (htop : ∀ i : I, quantumTruncOrder (q i i : K) = ⊤) :
    (∀ i j : I, IsAdmissibleAt (valMatrix q) i j) ∧ braidedCartanMatrix (valMatrix q) = A :=
  hq.braidedCartanMatrix_eq_of_lt_quantumTruncOrder hA (fun i _ _ ↦ hqi i)
    (fun i _ _ m _ ↦ by rw [htop i]; exact ENat.natCast_lt_top m)

end StandardCartanField

/-! ### 2. Single-bond diagonal preservation criterion -/

section SingleBondCriterion

variable {I G : Type*} [CommGroup G]

/-- Single-bond reflected diagonal entry: when `c : I → ℤ` satisfies `c j = -1`,
`reflectBraiding i c q j j = q j j * q i i * mutualBraiding q i j`. -/
theorem reflectBraiding_diag_of_eq_neg_one {i j : I} {c : I → ℤ} (hcj : c j = -1)
    (q : Matrix I I G) :
    reflectBraiding i c q j j = q j j * q i i * mutualBraiding q i j := by
  rw [reflectBraiding_diag, hcj, show (-1 : ℤ) ^ 2 = 1 by ring, neg_neg, zpow_one, zpow_one]

/-- **Single-bond diagonal preservation criterion**: for any `i, j : I` and integer row `c : I → ℤ`
with `c j = -1`, reflecting `q` at `i` preserves the diagonal self-braiding at `j` if and only if
`mutualBraiding q i j = (q i i)⁻¹`. -/
theorem reflectBraiding_diag_eq_self_iff_of_eq_neg_one {i j : I} {c : I → ℤ}
    (hcj : c j = -1) (q : Matrix I I G) :
    reflectBraiding i c q j j = q j j ↔ mutualBraiding q i j = (q i i)⁻¹ := by
  rw [reflectBraiding_diag_of_eq_neg_one hcj, mul_assoc, mul_eq_left, mul_comm,
    mul_eq_one_iff_eq_inv]

end SingleBondCriterion

/-! ### 3. Disconnected braided commutation criterion -/

section DisconnectedCommutation

variable {I R : Type*} [CommRing R]

/-- For distinct generators `i ≠ j` over a commutative ring `R`, the braided commutator
`x_i x_j - q_{i,j} x_j x_i` lies in `nicholsRadical q` if and only if `mutualBraiding q i j = 1`. -/
theorem comm_mem_nicholsRadical_iff (q : Matrix I I R) {i j : I} (hij : i ≠ j) :
    FreeAlgebra.ι R i * FreeAlgebra.ι R j - q i j • (FreeAlgebra.ι R j * FreeAlgebra.ι R i) ∈
      nicholsRadical q ↔ mutualBraiding q i j = 1 := by
  rw [← rootVector_one, rootVector_succ_mem_nicholsRadical_iff q hij 0, serreProd_zero,
    sub_eq_zero, eq_comm]

/-- For distinct generators `i ≠ j` over a commutative ring `R`, the braided commutation relation
`ι q i * ι q j = q i j • (ι q j * ι q i)` holds in `NicholsAlgebra q` if and only if `i` and `j`
are non-adjacent in `diagramGraph q`. -/
theorem mul_ι_eq_smul_comm_iff_not_adj (q : Matrix I I R) {i j : I} (hij : i ≠ j) :
    ι q i * ι q j = q i j • (ι q j * ι q i) ↔ ¬ (diagramGraph q).Adj i j := by
  rw [mul_ι_eq_smul_comm_iff q hij, diagramGraph_adj, not_and, Classical.not_not]
  exact ⟨fun hm _ ↦ hm, fun h ↦ h hij⟩

/-- On `I = Fin 2` over any commutative monoid `M`, the generalized Dynkin graph `diagramGraph q`
is connected if and only if `mutualBraiding q 0 1 ≠ 1`. -/
theorem finTwo_diagramGraph_connected_iff {M : Type*} [CommMonoid M]
    (q : Matrix (Fin 2) (Fin 2) M) :
    (diagramGraph q).Connected ↔ mutualBraiding q 0 1 ≠ 1 := by
  refine ⟨fun hconn hm ↦ ?_, fun hne ↦ ?_⟩
  · obtain ⟨w⟩ := hconn.preconnected 0 1
    cases w with
    | @cons _ u _ hadj _ =>
      rw [diagramGraph_adj] at hadj
      fin_cases u
      · exact hadj.1 rfl
      · exact hadj.2 hm
  · refine (diagramGraph q).connected_iff_exists_forall_reachable.mpr ⟨0, fun j ↦ ?_⟩
    fin_cases j
    · exact SimpleGraph.Reachable.refl 0
    · exact SimpleGraph.Adj.reachable ((diagramGraph_adj q 0 1).mpr ⟨by decide, hne⟩)

/-- **Rank-two disconnected braided commutation criterion**: on `I = Fin 2` over any commutative
ring `R`, the braided commutation relation `ι q 0 * ι q 1 = q 0 1 • (ι q 1 * ι q 0)` holds in
`NicholsAlgebra q` if and only if `diagramGraph q` is disconnected. -/
theorem mul_ι_zero_one_eq_smul_comm_iff_not_connected (q : Matrix (Fin 2) (Fin 2) R) :
    ι q 0 * ι q 1 = q 0 1 • (ι q 1 * ι q 0) ↔ ¬ (diagramGraph q).Connected := by
  rw [mul_ι_eq_smul_comm_iff q (by decide : (0 : Fin 2) ≠ 1), finTwo_diagramGraph_connected_iff,
    Classical.not_not]

end DisconnectedCommutation

/-! ### 4. Connected rank-two regime (a): Standard Cartan type $A_2$ -/

section RegimeStandardCartanA2

/-- Standard Drinfeld–Jimbo rank-two diagonal braiding of Cartan type $A_2$ at parameter `v : G`:
`[[v, 1], [v⁻¹, v]]`. -/
def drinfeldJimboA2Braiding {G : Type*} [CommGroup G] (v : G) : Matrix (Fin 2) (Fin 2) G :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => v | 0, 1 => 1 | 1, 0 => v⁻¹ | 1, 1 => v

theorem drinfeldJimboA2Braiding_def {G : Type*} [CommGroup G] (v : G) :
    drinfeldJimboA2Braiding v = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => v | 0, 1 => 1 | 1, 0 => v⁻¹ | 1, 1 => v := rfl

@[simp, grind =] theorem drinfeldJimboA2Braiding_zero_zero {G : Type*} [CommGroup G] (v : G) :
    drinfeldJimboA2Braiding v 0 0 = v := rfl

@[simp, grind =] theorem drinfeldJimboA2Braiding_zero_one {G : Type*} [CommGroup G] (v : G) :
    drinfeldJimboA2Braiding v 0 1 = 1 := rfl

@[simp, grind =] theorem drinfeldJimboA2Braiding_one_zero {G : Type*} [CommGroup G] (v : G) :
    drinfeldJimboA2Braiding v 1 0 = v⁻¹ := rfl

@[simp, grind =] theorem drinfeldJimboA2Braiding_one_one {G : Type*} [CommGroup G] (v : G) :
    drinfeldJimboA2Braiding v 1 1 = v := rfl

@[simp, grind =] theorem mutualBraiding_drinfeldJimboA2Braiding_zero_one {G : Type*} [CommGroup G]
    (v : G) : mutualBraiding (drinfeldJimboA2Braiding v) 0 1 = v⁻¹ := by
  rw [mutualBraiding_def, drinfeldJimboA2Braiding_zero_one, drinfeldJimboA2Braiding_one_zero,
    one_mul]

/-- `drinfeldJimboA2Braiding v` is of standard Drinfeld–Jimbo Cartan type with matrix
`CartanMatrix.A 2` over any commutative group `G`. -/
theorem isStandardCartanBraiding_drinfeldJimboA2 {G : Type*} [CommGroup G] (v : G) :
    IsStandardCartanBraiding (CartanMatrix.A 2) (drinfeldJimboA2Braiding v) := by
  rw [isStandardCartanBraiding_iff]
  intro i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · have h00 : CartanMatrix.A 2 0 0 = 2 := by decide
    rw [mutualBraiding_self, drinfeldJimboA2Braiding_zero_zero, h00, zpow_two, sq]
  · have h01 : CartanMatrix.A 2 0 1 = -1 := by decide
    rw [mutualBraiding_drinfeldJimboA2Braiding_zero_one, drinfeldJimboA2Braiding_zero_zero, h01,
      zpow_neg_one]
  · have h10 : CartanMatrix.A 2 1 0 = -1 := by decide
    rw [mutualBraiding_symm, mutualBraiding_drinfeldJimboA2Braiding_zero_one,
      drinfeldJimboA2Braiding_one_one, h10, zpow_neg_one]
  · have h11 : CartanMatrix.A 2 1 1 = 2 := by decide
    rw [mutualBraiding_self, drinfeldJimboA2Braiding_one_one, h11, zpow_two, sq]

/-- Non-tautology witness for `IsStandardCartanBraiding`: `sampleBraidingLeft` on `Fin 2` over `ℚˣ`
is not of standard Cartan type `CartanMatrix.A 2`. -/
theorem not_isStandardCartanBraiding_sampleBraidingLeft_A2 :
    ¬ IsStandardCartanBraiding (CartanMatrix.A 2) sampleBraidingLeft := by
  intro h
  have h01 := congrArg Units.val ((isStandardCartanBraiding_iff.mp h) 0 1)
  have hc : CartanMatrix.A 2 0 1 = -1 := by decide
  rw [hc, zpow_neg_one, mutualBraiding_def] at h01
  have h00 : (sampleBraidingLeft 0 0 : ℚ) = -1 := rfl
  have h01' : (sampleBraidingLeft 0 1 : ℚ) = 2 := rfl
  have h10' : (sampleBraidingLeft 1 0 : ℚ) = 3 := rfl
  norm_num [Units.val_mul, Units.val_inv_eq_inv_val, h00, h01', h10'] at h01

/-- Whenever `v ≠ 1`, `drinfeldJimboA2Braiding v` has a connected generalized Dynkin graph. -/
theorem connected_diagramGraph_drinfeldJimboA2Braiding {G : Type*} [CommGroup G] {v : G}
    (hv : v ≠ 1) : (diagramGraph (drinfeldJimboA2Braiding v)).Connected := by
  rw [finTwo_diagramGraph_connected_iff, mutualBraiding_drinfeldJimboA2Braiding_zero_one]
  exact inv_ne_one.mpr hv

/-- Over any field `K` and `v : Kˣ` with `v ≠ 1`, `drinfeldJimboA2Braiding v` has braided Cartan
matrix `CartanMatrix.A 2` (including at `v = -1`, where `[2]_{-1} (1 - (-1)(-1)⁻¹) = 0`). -/
theorem braidedCartanMatrix_drinfeldJimboA2Braiding {K : Type*} [Field K] {v : Kˣ} (hv : v ≠ 1) :
    braidedCartanMatrix (valMatrix (drinfeldJimboA2Braiding v)) = CartanMatrix.A 2 := by
  have hv_val : (v : K) ≠ 1 := fun h ↦ hv (Units.ext h)
  have h1 : (1 : ℕ∞) < quantumTruncOrder (v : K) :=
    lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) (two_le_quantumTruncOrder (v : K))
  exact ((isStandardCartanBraiding_drinfeldJimboA2 v).braidedCartanMatrix_eq_of_lt_quantumTruncOrder
    (Matrix.isGeneralizedCartan_cartanMatrix_A 2)
    (fun i _ _ ↦ by rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> exact hv_val)
    (fun i j hij m hm ↦ by
      have haij : CartanMatrix.A 2 i j = -1 := by
        rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
          rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
          (try exact False.elim (hij rfl)) <;> decide
      obtain rfl : m = 1 := by omega
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> exact h1)).2

/-- Over any commutative group `G` and `v : G`, `drinfeldJimboA2Braiding v` remains in its own
twist equivalence class under reflection at both vertices `0` and `1` along `CartanMatrix.A 2`. -/
theorem isTwistEquiv_reflectBraiding_drinfeldJimboA2Braiding {G : Type*} [CommGroup G] (v : G)
    (i : Fin 2) :
    IsTwistEquiv (reflectBraiding i (CartanMatrix.A 2 i) (drinfeldJimboA2Braiding v))
      (drinfeldJimboA2Braiding v) :=
  (isStandardCartanBraiding_drinfeldJimboA2 v).isTwistEquiv_reflectBraiding
    (Matrix.isGeneralizedCartan_cartanMatrix_A 2).diag i

/-- Concrete `ℚ` specialization of the connected rank-two type $A_2$ regime at `v = 2`:
`quantumTruncOrder (2 : ℚ) = ⊤`, `diagramGraph` is connected, `braidedCartanMatrix` equals
`CartanMatrix.A 2`, and both reflections preserve the twist equivalence class. -/
theorem drinfeldJimboA2RatTwo_properties :
    let v : ℚˣ := Units.mk0 2 (by decide)
    quantumTruncOrder (2 : ℚ) = ⊤ ∧
      (diagramGraph (drinfeldJimboA2Braiding v)).Connected ∧
      braidedCartanMatrix (valMatrix (drinfeldJimboA2Braiding v)) = CartanMatrix.A 2 ∧
      ∀ i : Fin 2,
        IsTwistEquiv (reflectBraiding i (CartanMatrix.A 2 i) (drinfeldJimboA2Braiding v))
          (drinfeldJimboA2Braiding v) := by
  intro v
  have hv1 : v ≠ 1 := by
    intro h; have hv_eq := congrArg Units.val h; norm_num [v] at hv_eq
  exact ⟨finite_sampleRankOneNegOne_and_not_finite_sampleRankOneTwo.2.2.2.1,
    connected_diagramGraph_drinfeldJimboA2Braiding hv1,
    braidedCartanMatrix_drinfeldJimboA2Braiding hv1,
    isTwistEquiv_reflectBraiding_drinfeldJimboA2Braiding v⟩

end RegimeStandardCartanA2

/-! ### 5. Connected rank-two regime (b): Odd-isotropic $\mathfrak{sl}(2 \mid 1)$ super braiding -/

section RegimeSuperSl21

/-- Connected rank-two odd-isotropic Lie super braiding of $\mathfrak{sl}(2 \mid 1)$ at parameter
`v : Kˣ`: `[[-1, 1], [v⁻¹, v]]`, with odd isotropic vertex `0` (`q 0 0 = -1`) and non-isotropic
vertex `1` (`q 1 1 = v`). -/
def superSl21Braiding {K : Type*} [Field K] (v : Kˣ) : Matrix (Fin 2) (Fin 2) Kˣ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => v⁻¹ | 1, 1 => v

theorem superSl21Braiding_def {K : Type*} [Field K] (v : Kˣ) :
    superSl21Braiding v = Matrix.of fun i j : Fin 2 ↦
      match i, j with | 0, 0 => -1 | 0, 1 => 1 | 1, 0 => v⁻¹ | 1, 1 => v := rfl

@[simp, grind =] theorem superSl21Braiding_zero_zero {K : Type*} [Field K] (v : Kˣ) :
    superSl21Braiding v 0 0 = -1 := rfl

@[simp, grind =] theorem superSl21Braiding_zero_one {K : Type*} [Field K] (v : Kˣ) :
    superSl21Braiding v 0 1 = 1 := rfl

@[simp, grind =] theorem superSl21Braiding_one_zero {K : Type*} [Field K] (v : Kˣ) :
    superSl21Braiding v 1 0 = v⁻¹ := rfl

@[simp, grind =] theorem superSl21Braiding_one_one {K : Type*} [Field K] (v : Kˣ) :
    superSl21Braiding v 1 1 = v := rfl

@[simp, grind =] theorem mutualBraiding_superSl21Braiding_zero_one {K : Type*} [Field K] (v : Kˣ) :
    mutualBraiding (superSl21Braiding v) 0 1 = v⁻¹ := by
  rw [mutualBraiding_def, superSl21Braiding_zero_one, superSl21Braiding_one_zero, one_mul]

/-- Isotropic square vanishing at vertex `0` in `NicholsAlgebra (valMatrix (superSl21Braiding v))`:
`ι _ 0 ^ 2 = 0` over every field `K` (since `[2]_{-1} = 1 + (-1) = 0`). -/
@[simp, grind =] theorem ι_zero_sq_eq_zero_superSl21Braiding {K : Type*} [Field K] (v : Kˣ) :
    ι (valMatrix (superSl21Braiding v)) 0 ^ 2 = 0 := by
  rw [ι_pow_eq_zero_iff, valMatrix_apply, superSl21Braiding_zero_zero, Units.val_neg, Units.val_one,
    qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe (n := 2) quantumTruncOrder_neg_one]

/-- Whenever `(v : K) ≠ 1`, `superSl21Braiding v` has a connected generalized Dynkin graph. -/
theorem connected_diagramGraph_superSl21Braiding {K : Type*} [Field K] {v : Kˣ}
    (hv1 : (v : K) ≠ 1) : (diagramGraph (superSl21Braiding v)).Connected := by
  rw [finTwo_diagramGraph_connected_iff, mutualBraiding_superSl21Braiding_zero_one]
  exact inv_ne_one.mpr fun h ↦ hv1 (congrArg Units.val h)

private lemma braidedCartanMatrix_finTwo_eq_A2 {R : Type*} [CommRing R]
    {q : Matrix (Fin 2) (Fin 2) R} (hm : mutualBraiding q 0 1 ≠ 1)
    (hz01 : serreFactor q 0 1 1 = 0) (hz10 : serreFactor q 1 0 1 = 0) :
    braidedCartanMatrix q = CartanMatrix.A 2 := by
  have hmin01 : ∀ s < 1, serreFactor q 0 1 s ≠ 0 := fun s hs ↦ by
    obtain rfl : s = 0 := by omega
    rw [serreFactor_zero]; exact sub_ne_zero.mpr hm.symm
  have hmin10 : ∀ s < 1, serreFactor q 1 0 s ≠ 0 := fun s hs ↦ by
    obtain rfl : s = 0 := by omega
    rw [serreFactor_zero, mutualBraiding_symm]; exact sub_ne_zero.mpr hm.symm
  ext i j; rw [braidedCartanMatrix_apply]
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · rw [braidedCartanInt_self]; decide
  · rw [braidedCartanInt_eq_neg_of_serreFactor_eq_zero (by decide) hz01 hmin01]; decide
  · rw [braidedCartanInt_eq_neg_of_serreFactor_eq_zero (by decide) hz10 hmin10]; decide
  · rw [braidedCartanInt_self]; decide

/-- Over any field `K` and `v : Kˣ` with `(v : K) ≠ 1`, `superSl21Braiding v` has symmetric braided
Cartan matrix `CartanMatrix.A 2` (`c_{0,1} = -1` by odd truncation `[2]_{-1} = 0` and `c_{1,0} = -1`
by root-string truncation `1 - v * v⁻¹ = 0`). -/
theorem braidedCartanMatrix_superSl21Braiding {K : Type*} [Field K] {v : Kˣ} (hv1 : (v : K) ≠ 1) :
    braidedCartanMatrix (valMatrix (superSl21Braiding v)) = CartanMatrix.A 2 := by
  refine braidedCartanMatrix_finTwo_eq_A2 ?_ ?_ ?_
  · rw [mutualBraiding_valMatrix, mutualBraiding_superSl21Braiding_zero_one,
      Units.val_inv_eq_inv_val, Ne, inv_eq_one]
    exact hv1
  · rw [serreFactor_def, valMatrix_apply, superSl21Braiding_zero_zero, Units.val_neg, Units.val_one,
      qInt_eq_zero_of_quantumTruncOrder_eq_coe (n := 2) quantumTruncOrder_neg_one, zero_mul]
  · rw [serreFactor_def, valMatrix_apply, superSl21Braiding_one_one, mutualBraiding_valMatrix,
      mutualBraiding_symm, mutualBraiding_superSl21Braiding_zero_one, pow_one,
      Units.val_inv_eq_inv_val, mul_inv_cancel₀ (Units.ne_zero v), sub_self, mul_zero]

/-- Explicit matrix formula for reflecting `superSl21Braiding v` at the odd isotropic vertex `0`
along row `0` of `CartanMatrix.A 2`:
`reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v) = [[-1, -1], [-v, -1]]`. -/
theorem reflectBraiding_zero_superSl21Braiding_eq {K : Type*} [Field K] (v : Kˣ) :
    reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v) =
      Matrix.of fun i j : Fin 2 ↦
        match i, j with
        | 0, 0 => -1 | 0, 1 => -1
        | 1, 0 => -v | 1, 1 => -1 := by
  have hc0 : CartanMatrix.A 2 0 0 = 2 := by decide
  have hc1 : CartanMatrix.A 2 0 1 = -1 := by decide
  ext i j
  rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
  · exact congrArg Units.val ((reflectBraiding_self_self hc0 (superSl21Braiding v)).trans
      (superSl21Braiding_zero_zero v))
  · have h := reflectBraiding_self_left hc0 (superSl21Braiding v) 1
    rw [hc1, superSl21Braiding_zero_zero, superSl21Braiding_zero_one, zpow_neg_one, inv_neg,
      inv_one, mul_one] at h
    exact congrArg Units.val h
  · have h := reflectBraiding_self_right hc0 (superSl21Braiding v) 1
    rw [hc1, superSl21Braiding_zero_zero, superSl21Braiding_one_zero, zpow_neg_one, inv_neg,
      inv_one, inv_inv, neg_one_mul] at h
    exact congrArg Units.val h
  · have h := reflectBraiding_diag_of_eq_neg_one (i := (0 : Fin 2)) hc1 (superSl21Braiding v)
    rw [superSl21Braiding_one_one, superSl21Braiding_zero_zero,
      mutualBraiding_superSl21Braiding_zero_one, mul_neg, mul_one, neg_mul, mul_inv_cancel] at h
    exact congrArg Units.val h

/-- After reflecting `superSl21Braiding v` at the odd isotropic vertex `0`, **both** generators
`0` and `1` of the reflected Nichols algebra become odd-isotropic (`ι _ i ^ 2 = 0`). -/
theorem ι_sq_eq_zero_reflectBraiding_zero_superSl21Braiding {K : Type*} [Field K] (v : Kˣ)
    (i : Fin 2) :
    ι (valMatrix (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v))) i ^ 2 = 0 := by
  have hdiag : valMatrix (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v)) i i =
      (-1 : K) := by
    rw [valMatrix_apply, reflectBraiding_zero_superSl21Braiding_eq]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
  rw [ι_pow_eq_zero_iff, hdiag,
    qFactorial_eq_zero_iff_of_quantumTruncOrder_eq_coe (n := 2) quantumTruncOrder_neg_one]

/-- When `(v : K) ≠ -1` (in particular over any field of characteristic `≠ 2` with
`(v : K) ∉ {1, -1}`), reflecting `superSl21Braiding v` at `0` changes the adjacent diagonal entry
from `v` to `-1` and hence leaves the twist equivalence class (`¬ IsTwistEquiv`). -/
theorem not_isTwistEquiv_reflectBraiding_zero_superSl21Braiding {K : Type*} [Field K] {v : Kˣ}
    (hvm1 : (v : K) ≠ -1) :
    ¬ IsTwistEquiv (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v))
      (superSl21Braiding v) := by
  intro htw
  have h11 := congrArg Units.val ((isTwistEquiv_iff.mp htw).1 1)
  rw [reflectBraiding_zero_superSl21Braiding_eq] at h11
  simp only [Matrix.of_apply, superSl21Braiding_one_one, Units.val_neg, Units.val_one] at h11
  exact hvm1 h11.symm

/-- Whenever `(v : K) ≠ 1`, the reflected odd-isotropic braiding
`reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v)` still has symmetric braided Cartan
matrix `CartanMatrix.A 2` (despite being twist-inequivalent to `superSl21Braiding v` when
`(v : K) ≠ -1`). -/
theorem braidedCartanMatrix_reflectBraiding_zero_superSl21Braiding {K : Type*} [Field K] {v : Kˣ}
    (hv1 : (v : K) ≠ 1) :
    braidedCartanMatrix
      (valMatrix (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v))) =
      CartanMatrix.A 2 := by
  have hz : ∀ i j : Fin 2,
      serreFactor (valMatrix (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v)))
        i j 1 = 0 := fun i j ↦ by
    have hdiag : valMatrix (reflectBraiding 0 (CartanMatrix.A 2 0) (superSl21Braiding v)) i i =
        (-1 : K) := by
      rw [valMatrix_apply, reflectBraiding_zero_superSl21Braiding_eq]
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> simp
    rw [serreFactor_def, hdiag,
      qInt_eq_zero_of_quantumTruncOrder_eq_coe (n := 2) quantumTruncOrder_neg_one, zero_mul]
  refine braidedCartanMatrix_finTwo_eq_A2 ?_ (hz 0 1) (hz 1 0)
  rw [mutualBraiding_valMatrix, mutualBraiding_def, reflectBraiding_zero_superSl21Braiding_eq]
  simpa using hv1

end RegimeSuperSl21

/-! ### 6. Connected rank-two regime (c): Heckenberger's 12th-root 5-chamber non-Cartan scheme -/

section RegimeHeckenbergerTwelve

/-- Twist-invariant exponent triples `(e_0, e_m, e_1)` modulo `12` for the five chambers
`a : Fin 5` of Heckenberger's `12`-th root of unity rank-two Nichols algebra:
`0 ↦ (1, 9, 6)`, `1 ↦ (4, 3, 6)`, `2 ↦ (4, 5, 4)`, `3 ↦ (6, 3, 4)`, `4 ↦ (6, 9, 1)`. -/
def heckenbergerTwelveExps : Fin 5 → ℕ × ℕ × ℕ
  | 0 => (1, 9, 6) | 1 => (4, 3, 6) | 2 => (4, 5, 4) | 3 => (6, 3, 4) | 4 => (6, 9, 1)

/-- Heckenberger's `a`-th chamber diagonal braiding matrix `q^{(a)} : Matrix (Fin 2) (Fin 2) G`
built from an element `ζ : G` of a commutative group `G`, with upper-normalized entries
`q^{(a)}_{0,0} = ζ^{e_0}`, `q^{(a)}_{0,1} = 1`, `q^{(a)}_{1,0} = ζ^{e_m}`, and
`q^{(a)}_{1,1} = ζ^{e_1}` for `(e_0, e_m, e_1) = heckenbergerTwelveExps a`. -/
def heckenbergerTwelveBraiding {G : Type*} [CommGroup G] (ζ : G) (a : Fin 5) :
    Matrix (Fin 2) (Fin 2) G :=
  Matrix.of fun i j : Fin 2 ↦ match i, j with
    | 0, 0 => ζ ^ (heckenbergerTwelveExps a).1 | 0, 1 => 1
    | 1, 0 => ζ ^ (heckenbergerTwelveExps a).2.1 | 1, 1 => ζ ^ (heckenbergerTwelveExps a).2.2

theorem heckenbergerTwelveBraiding_def {G : Type*} [CommGroup G] (ζ : G) (a : Fin 5) :
    heckenbergerTwelveBraiding ζ a = Matrix.of fun i j : Fin 2 ↦ match i, j with
      | 0, 0 => ζ ^ (heckenbergerTwelveExps a).1 | 0, 1 => 1
      | 1, 0 => ζ ^ (heckenbergerTwelveExps a).2.1 | 1, 1 => ζ ^ (heckenbergerTwelveExps a).2.2 :=
  rfl

@[simp, grind =] theorem heckenbergerTwelveBraiding_zero_zero {G : Type*} [CommGroup G] (ζ : G)
    (a : Fin 5) : heckenbergerTwelveBraiding ζ a 0 0 = ζ ^ (heckenbergerTwelveExps a).1 := rfl

@[simp, grind =] theorem heckenbergerTwelveBraiding_zero_one {G : Type*} [CommGroup G] (ζ : G)
    (a : Fin 5) : heckenbergerTwelveBraiding ζ a 0 1 = 1 := rfl

@[simp, grind =] theorem heckenbergerTwelveBraiding_one_zero {G : Type*} [CommGroup G] (ζ : G)
    (a : Fin 5) : heckenbergerTwelveBraiding ζ a 1 0 = ζ ^ (heckenbergerTwelveExps a).2.1 := rfl

@[simp, grind =] theorem heckenbergerTwelveBraiding_one_one {G : Type*} [CommGroup G] (ζ : G)
    (a : Fin 5) : heckenbergerTwelveBraiding ζ a 1 1 = ζ ^ (heckenbergerTwelveExps a).2.2 := rfl

@[simp, grind =] theorem mutualBraiding_heckenbergerTwelveBraiding_zero_one {G : Type*}
    [CommGroup G] (ζ : G) (a : Fin 5) :
    mutualBraiding (heckenbergerTwelveBraiding ζ a) 0 1 = ζ ^ (heckenbergerTwelveExps a).2.1 := by
  rw [mutualBraiding_def, heckenbergerTwelveBraiding_zero_one,
    heckenbergerTwelveBraiding_one_zero, one_mul]

section PrimitiveTwelveField

variable {K : Type*} [Field K] {ζ : Kˣ}

/-- Over any field `K` with a primitive `12`-th root of unity `ζ : Kˣ`, the five chambers
`heckenbergerTwelveBraiding ζ a` (`a : Fin 5`) represent **five pairwise distinct twist equivalence
classes**. -/
@[grind =] theorem isTwistEquiv_heckenbergerTwelveBraiding_iff
    (hζ : IsPrimitiveRoot (ζ : K) 12) {a b : Fin 5} :
    IsTwistEquiv (heckenbergerTwelveBraiding ζ a) (heckenbergerTwelveBraiding ζ b) ↔ a = b := by
  refine ⟨fun htw ↦ ?_, fun h ↦ h ▸ IsTwistEquiv.refl _⟩
  rcases isTwistEquiv_iff.mp htw with ⟨hdiag, hmut⟩
  have h00_val : (ζ : K) ^ (heckenbergerTwelveExps a).1 =
      (ζ : K) ^ (heckenbergerTwelveExps b).1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hdiag 0)
  have hm_val : (ζ : K) ^ (heckenbergerTwelveExps a).2.1 =
      (ζ : K) ^ (heckenbergerTwelveExps b).2.1 := by
    have hm := congrArg Units.val (hmut 0 1)
    rwa [mutualBraiding_heckenbergerTwelveBraiding_zero_one,
      mutualBraiding_heckenbergerTwelveBraiding_zero_one,
      Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val] at hm
  have h11_val : (ζ : K) ^ (heckenbergerTwelveExps a).2.2 =
      (ζ : K) ^ (heckenbergerTwelveExps b).2.2 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val (hdiag 1)
  have hlt : ∀ c : Fin 5, (heckenbergerTwelveExps c).1 < 12 ∧
      (heckenbergerTwelveExps c).2.1 < 12 ∧ (heckenbergerTwelveExps c).2.2 < 12 := by
    intro c; fin_cases c <;> decide
  have he1 := hζ.pow_inj (hlt a).1 (hlt b).1 h00_val
  have he2 := hζ.pow_inj (hlt a).2.1 (hlt b).2.1 hm_val
  have he3 := hζ.pow_inj (hlt a).2.2 (hlt b).2.2 h11_val
  revert he1 he2 he3
  fin_cases a <;> fin_cases b <;> decide

/-- Every chamber `heckenbergerTwelveBraiding ζ a` (`a : Fin 5`) has a connected generalized Dynkin
diagram. -/
theorem connected_diagramGraph_heckenbergerTwelveBraiding (hζ : IsPrimitiveRoot (ζ : K) 12)
    (a : Fin 5) : (diagramGraph (heckenbergerTwelveBraiding ζ a)).Connected := by
  rw [finTwo_diagramGraph_connected_iff, mutualBraiding_heckenbergerTwelveBraiding_zero_one]
  intro h1
  have hval : (ζ : K) ^ (heckenbergerTwelveExps a).2.1 = 1 := by
    simpa [Units.val_pow_eq_pow_val] using congrArg Units.val h1
  have hdvd : 12 ∣ (heckenbergerTwelveExps a).2.1 := (hζ.pow_eq_one_iff_dvd _).mp hval
  revert hdvd
  fin_cases a <;> decide

private def twelveSerreLen : Fin 2 → Fin 5 → ℕ
  | 0, 0 => 3 | 0, 1 => 2 | 0, 2 => 2 | 0, 3 => 1 | 0, 4 => 1
  | 1, 0 => 1 | 1, 1 => 1 | 1, 2 => 2 | 1, 3 => 2 | 1, 4 => 3

private lemma heckenbergerTwelve_serreFactor_spec (hζ : IsPrimitiveRoot (ζ : K) 12)
    (a : Fin 5) {i j : Fin 2} (hij : i ≠ j) :
    let m := twelveSerreLen i a
    nonCartanScheme.cartan a i j = -(m : ℤ) ∧
      serreFactor (valMatrix (heckenbergerTwelveBraiding ζ a)) i j m = 0 ∧
      ∀ s < m, serreFactor (valMatrix (heckenbergerTwelveBraiding ζ a)) i j s ≠ 0 := by
  intro m
  let ed : ℕ := if i = 0 then (heckenbergerTwelveExps a).1 else (heckenbergerTwelveExps a).2.2
  let em : ℕ := (heckenbergerTwelveExps a).2.1
  have hsf : ∀ s : ℕ, serreFactor (valMatrix (heckenbergerTwelveBraiding ζ a)) i j s =
      QAnalogue.qInt ((ζ : K) ^ ed) (s + 1) * (1 - (ζ : K) ^ (ed * s + em)) := fun s ↦ by
    rw [serreFactor_def]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;> (try exact False.elim (hij rfl))
    · simp [ed, em, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add]
    · rw [mutualBraiding_symm]; simp [ed, em, Units.val_pow_eq_pow_val, ← pow_mul, ← pow_add]
  have htrunc : (m : ℕ∞) < quantumTruncOrder ((ζ : K) ^ ed) := by
    have hN1 : quantumTruncOrder ((ζ : K) ^ 1) = (12 : ℕ) := by
      rw [pow_one]; exact hζ.quantumTruncOrder_twelve
    have hN4 := hζ.quantumTruncOrder_twelve_pow_four
    have hN6 := hζ.quantumTruncOrder_twelve_pow_six
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> fin_cases a <;>
      dsimp only [m, ed, twelveSerreLen, heckenbergerTwelveExps] <;>
      simp only [↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, hN1, hN4, hN6] <;> decide
  have hvanish : QAnalogue.qInt ((ζ : K) ^ ed) (m + 1) = 0 ∨ ed * m + em = 12 := by
    have hq4 := qInt_eq_zero_of_quantumTruncOrder_eq_coe hζ.quantumTruncOrder_twelve_pow_four
    have hq6 := qInt_eq_zero_of_quantumTruncOrder_eq_coe hζ.quantumTruncOrder_twelve_pow_six
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> fin_cases a <;>
      dsimp only [m, ed, em, twelveSerreLen, heckenbergerTwelveExps] <;>
      first | exact .inl hq4 | exact .inl hq6 | exact .inr rfl
  have hcart : nonCartanScheme.cartan a i j = -(m : ℤ) := by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
      (try exact False.elim (hij rfl)) <;> fin_cases a <;> decide
  have hndvd : ∀ s < m, ¬ (12 ∣ (ed * s + em)) := by
    intro s hs; have hs3 : s < 3 := by
      have hm3 : m ≤ 3 := by fin_cases i <;> fin_cases a <;> decide
      omega
    revert hs; interval_cases s <;> fin_cases i <;> fin_cases a <;> decide
  refine ⟨hcart, ?_, fun s hs ↦ ?_⟩
  · rw [hsf m]
    rcases hvanish with hq0 | heq12
    · rw [hq0, zero_mul]
    · rw [heq12, hζ.pow_eq_one, sub_self, mul_zero]
  · rw [hsf s]
    have hs_lt : ((s + 1 : ℕ) : ℕ∞) < quantumTruncOrder ((ζ : K) ^ ed) :=
      lt_of_le_of_lt (Nat.cast_le.mpr (by omega : s + 1 ≤ m)) htrunc
    refine mul_ne_zero (qInt_ne_zero_of_lt_quantumTruncOrder (by omega) hs_lt) fun hsub ↦ ?_
    exact hndvd s hs ((hζ.pow_eq_one_iff_dvd _).mp (sub_eq_zero.mp hsub).symm)

/-- Every chamber `heckenbergerTwelveBraiding ζ a` (`a : Fin 5`) is both `0`-admissible and
`1`-admissible. -/
theorem isAdmissibleAt_heckenbergerTwelveBraiding (hζ : IsPrimitiveRoot (ζ : K) 12)
    (a : Fin 5) (i j : Fin 2) :
    IsAdmissibleAt (valMatrix (heckenbergerTwelveBraiding ζ a)) i j := by
  by_cases hij : i = j
  · subst hij; exact isAdmissibleAt_self _ i
  · exact (isAdmissibleAt_of_ne_iff hij).mpr ⟨_, (heckenbergerTwelve_serreFactor_spec hζ a hij).2.1⟩

/-- **Exact chamber Cartan matrix realization**: for every `a : Fin 5`, the braided Cartan matrix of
`heckenbergerTwelveBraiding ζ a` equals the `a`-th chamber matrix `nonCartanScheme.cartan a` of
Heckenberger's `5`-chamber Cartan scheme ($G_2$, $B_2$,
$\begin{psmallmatrix} 2 & -2 \\ -2 & 2 \end{psmallmatrix}$, $C_2$, $G_2^{\mathsf{T}}$). -/
@[simp] theorem braidedCartanMatrix_heckenbergerTwelveBraiding (hζ : IsPrimitiveRoot (ζ : K) 12)
    (a : Fin 5) :
    braidedCartanMatrix (valMatrix (heckenbergerTwelveBraiding ζ a)) =
      nonCartanScheme.cartan a := by
  ext i j
  rw [braidedCartanMatrix_apply]
  by_cases hij : i = j
  · subst hij; rw [braidedCartanInt_self, nonCartanScheme.cartan_diag]
  · rcases heckenbergerTwelve_serreFactor_spec hζ a hij with ⟨hcart, hz, hmin⟩
    rw [braidedCartanInt_eq_neg_of_serreFactor_eq_zero hij hz hmin, hcart]

/-- **Exact Lusztig–Heckenberger reflection action on the 5 chambers**: for every `a : Fin 5` and
`i : Fin 2`, reflecting `heckenbergerTwelveBraiding ζ a` at `i` along row `i` of
`nonCartanScheme.cartan a` yields a diagonal braiding twist equivalent to
`heckenbergerTwelveBraiding ζ (nonCartanScheme.reflectObj i a)`. -/
theorem isTwistEquiv_reflectBraiding_heckenbergerTwelveBraiding (hζ : IsPrimitiveRoot (ζ : K) 12)
    (a : Fin 5) (i : Fin 2) :
    IsTwistEquiv
      (reflectBraiding i (nonCartanScheme.cartan a i) (heckenbergerTwelveBraiding ζ a))
      (heckenbergerTwelveBraiding ζ (nonCartanScheme.reflectObj i a)) := by
  have hci : nonCartanScheme.cartan a i i = 2 := nonCartanScheme.cartan_diag a i
  have hord : orderOf ζ = 12 := by rw [← orderOf_units, ← hζ.eq_orderOf]
  have hpow_diag : ∀ {e₁ e₂ e₃ r : ℕ} {c : ℤ},
      ((e₁ : ℤ) + (e₂ : ℤ) * c ^ 2 + (e₃ : ℤ) * -c) % 12 = (r : ℤ) →
      (ζ ^ e₁) * (ζ ^ e₂) ^ (c ^ 2) * (ζ ^ e₃) ^ (-c) = ζ ^ r := fun {_ _ _ _ _} hm ↦ by
    rw [← zpow_natCast ζ, ← zpow_natCast ζ, ← zpow_natCast ζ, ← zpow_mul, ← zpow_mul,
      ← zpow_add, ← zpow_add, ← zpow_mod_orderOf ζ, hord, Nat.cast_ofNat, hm, zpow_natCast]
  have hpow_mut : ∀ {e₁ e₂ r : ℕ} {c : ℤ},
      ((e₁ : ℤ) * (2 * c) + -(e₂ : ℤ)) % 12 = (r : ℤ) →
      (ζ ^ e₁) ^ (2 * c) * (ζ ^ e₂)⁻¹ = ζ ^ r := fun {_ _ _ _} hm ↦ by
    rw [← zpow_natCast ζ, ← zpow_natCast ζ, ← zpow_mul, ← zpow_neg, ← zpow_add,
      ← zpow_mod_orderOf ζ, hord, Nat.cast_ofNat, hm, zpow_natCast]
  have hdiag_eq : ∀ j : Fin 2,
      reflectBraiding i (nonCartanScheme.cartan a i) (heckenbergerTwelveBraiding ζ a) j j =
        heckenbergerTwelveBraiding ζ (nonCartanScheme.reflectObj i a) j j := fun j ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;>
      rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
    · rw [reflectBraiding_self_self hci]; fin_cases a <;> rfl
    · rw [reflectBraiding_diag, heckenbergerTwelveBraiding_one_one,
        heckenbergerTwelveBraiding_zero_zero, mutualBraiding_heckenbergerTwelveBraiding_zero_one,
        heckenbergerTwelveBraiding_one_one]
      exact hpow_diag (by fin_cases a <;> decide)
    · rw [reflectBraiding_diag, heckenbergerTwelveBraiding_zero_zero,
        heckenbergerTwelveBraiding_one_one, mutualBraiding_symm,
        mutualBraiding_heckenbergerTwelveBraiding_zero_one, heckenbergerTwelveBraiding_zero_zero]
      exact hpow_diag (by fin_cases a <;> decide)
    · rw [reflectBraiding_self_self hci]; fin_cases a <;> rfl
  have hm01 :
      mutualBraiding
        (reflectBraiding i (nonCartanScheme.cartan a i) (heckenbergerTwelveBraiding ζ a)) 0 1 =
      mutualBraiding (heckenbergerTwelveBraiding ζ (nonCartanScheme.reflectObj i a)) 0 1 := by
    rw [mutualBraiding_heckenbergerTwelveBraiding_zero_one]
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · rw [mutualBraiding_reflectBraiding_self_left hci, heckenbergerTwelveBraiding_zero_zero,
        mutualBraiding_heckenbergerTwelveBraiding_zero_one]
      exact hpow_mut (by fin_cases a <;> decide)
    · rw [mutualBraiding_reflectBraiding_self_right hci, heckenbergerTwelveBraiding_one_one,
        mutualBraiding_heckenbergerTwelveBraiding_zero_one]
      exact hpow_mut (by fin_cases a <;> decide)
  rw [isTwistEquiv_iff]
  refine ⟨hdiag_eq, fun j k ↦ ?_⟩
  rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨k, rfl⟩ with rfl | rfl
  · rw [mutualBraiding_self, mutualBraiding_self, hdiag_eq 0]
  · exact hm01
  · exact (mutualBraiding_symm _ 0 1).trans (hm01.trans (mutualBraiding_symm _ 0 1).symm)
  · rw [mutualBraiding_self, mutualBraiding_self, hdiag_eq 1]

end PrimitiveTwelveField

/-- **Unconditional complex realization of Heckenberger's 5-chamber non-Cartan rank-two Nichols
braiding**: over `ℂ`, there exists an explicit `5`-chamber family
`q : Fin 5 → Matrix (Fin 2) (Fin 2) ℂˣ` of connected, everywhere-admissible diagonal braidings whose
twist classes are pairwise distinct, whose braided Cartan matrices realize all five chamber matrices
of `nonCartanScheme`, and whose Lusztig–Heckenberger reflections act on twist classes by
`nonCartanScheme.reflectObj`. -/
theorem exists_complex_five_chamber_nichols_braiding :
    ∃ q : Fin 5 → Matrix (Fin 2) (Fin 2) ℂˣ,
      (∀ a b : Fin 5, IsTwistEquiv (q a) (q b) ↔ a = b) ∧
      (∀ a : Fin 5, (diagramGraph (q a)).Connected) ∧
      (∀ a : Fin 5, ∀ i j : Fin 2, IsAdmissibleAt (valMatrix (q a)) i j) ∧
      (∀ a : Fin 5, braidedCartanMatrix (valMatrix (q a)) = nonCartanScheme.cartan a) ∧
      ∀ a : Fin 5, ∀ i : Fin 2,
        IsTwistEquiv (reflectBraiding i (nonCartanScheme.cartan a i) (q a))
          (q (nonCartanScheme.reflectObj i a)) := by
  have hζ_val : IsPrimitiveRoot (Complex.exp (2 * ↑Real.pi * Complex.I / 12)) 12 :=
    Complex.isPrimitiveRoot_exp 12 (by decide)
  obtain ⟨ζ, hζ_eq⟩ := hζ_val.isUnit (by decide)
  have hζ : IsPrimitiveRoot (ζ : ℂ) 12 := hζ_eq.symm ▸ hζ_val
  exact ⟨heckenbergerTwelveBraiding ζ,
    fun a b ↦ isTwistEquiv_heckenbergerTwelveBraiding_iff hζ,
    connected_diagramGraph_heckenbergerTwelveBraiding hζ,
    isAdmissibleAt_heckenbergerTwelveBraiding hζ,
    braidedCartanMatrix_heckenbergerTwelveBraiding hζ,
    isTwistEquiv_reflectBraiding_heckenbergerTwelveBraiding hζ⟩

end RegimeHeckenbergerTwelve

end NicholsAlgebra
