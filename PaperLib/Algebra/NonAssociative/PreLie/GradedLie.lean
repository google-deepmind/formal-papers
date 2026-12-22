module

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Algebra.DirectSum.Module
public import PaperLib.Algebra.NonAssociative.PreLie.CircleRightSymm
public import PaperLib.Algebra.DifferentialGraded.Lie

/-!
# Matsushima--Nijenhuis Graded Lie Algebra and Differential Graded Structure

This module establishes the graded Lie algebra and differential graded Lie algebra structures on
the Matsushima--Nijenhuis pre-Lie cochain complex `C^*(g; g) = ⨁ p : ℕ, PreLieCochain R g g p`
over an arbitrary commutative ring `R`:

1. **Bilinearity of `mnBracket`**: `mnBracket_zero_left`, `mnBracket_zero_right`,
   `mnBracket_add_left`, `mnBracket_add_right`, `mnBracket_smul_left`, `mnBracket_smul_right`.
2. **Koszul skew-symmetry and graded Jacobi identity**: `mnBracket_skew` and `mnBracket_jacobi`.
3. **Degree-`1` Maurer--Cartan square-zero and anticommutativity**:
   `two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero`,
   `mnBracket_self_mnBracket_of_mnCircle_eq_zero`,
   `mnBracket_self_mnBracket_of_invertibleTwo`, and `mnBracket_anticomm_of_mnBracket_eq_zero`.
4. **Internally `ℤ`-graded Lie algebra and DG Lie algebra on `⨁ p : ℕ, PreLieCochain R g g p`**:
   `mnCochainSubmodule`, `mnTotalBracket`, `mnAdjointDiff`, `isGradedLieAlgebra_mnTotalBracket`,
   `isDGLieAlgebra_mnAdjointDiff`, and `isDGLieAlgebra_mnAdjointDiff_of_invertibleTwo`.

## Main declarations

- `PreLie.mnBracket_zero_left`, `PreLie.mnBracket_zero_right`, `PreLie.mnBracket_add_left`,
  `PreLie.mnBracket_add_right`, `PreLie.mnBracket_smul_left`, `PreLie.mnBracket_smul_right`.
- `PreLie.mnBracket_skew`, `PreLie.mnBracket_jacobi`.
- `PreLie.two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero`,
  `PreLie.mnBracket_self_mnBracket_of_mnCircle_eq_zero`,
  `PreLie.mnBracket_self_mnBracket_of_invertibleTwo`,
  `PreLie.mnBracket_anticomm_of_mnBracket_eq_zero`.
- `PreLie.mnCochainSubmodule`, `PreLie.mnTotalBracket`, `PreLie.mnAdjointDiff`,
  `PreLie.isGradedLieAlgebra_mnTotalBracket`, `PreLie.isDGLieAlgebra_mnAdjointDiff`,
  `PreLie.isDGLieAlgebra_mnAdjointDiff_of_invertibleTwo`.

## References

* Shanshan Liu, Liangyun Chen, *Deformations and abelian extensions of compatible pre-Lie
  algebras*, arXiv:2302.07178 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped DirectSum

namespace PreLie

/-! ### 1. Bilinearity and Degree Transport of `mnBracket` -/

section Bilinear

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma negOnePow_even_mul_two (a : ℕ) : (-1 : ℤ) ^ (2 * a) = 1 := by
  rw [pow_mul]; norm_num

private lemma negOnePow_mod_two_eq {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℤ) ^ a = (-1 : ℤ) ^ b := by
  rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add,
    negOnePow_even_mul_two, negOnePow_even_mul_two]

@[simp]
theorem mnBracket_zero_left {p q : ℕ} (Q : PreLieCochain R g g q) :
    mnBracket (0 : PreLieCochain R g g p) Q = 0 := by
  simp [mnBracket_def]

@[simp]
theorem mnBracket_zero_right {p q : ℕ} (P : PreLieCochain R g g p) :
    mnBracket P (0 : PreLieCochain R g g q) = 0 := by
  simp [mnBracket_def]

theorem mnBracket_add_left {p q : ℕ} (P₁ P₂ : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnBracket (P₁ + P₂) Q = mnBracket P₁ Q + mnBracket P₂ Q := by
  simp only [mnBracket_def, mnCircle_add_left, mnCircle_add_right, map_add, smul_add]
  abel

theorem mnBracket_add_right {p q : ℕ} (P : PreLieCochain R g g p)
    (Q₁ Q₂ : PreLieCochain R g g q) :
    mnBracket P (Q₁ + Q₂) = mnBracket P Q₁ + mnBracket P Q₂ := by
  simp only [mnBracket_def, mnCircle_add_right, mnCircle_add_left, map_add, smul_add]
  abel

theorem mnBracket_smul_left {p q : ℕ} (c : R) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnBracket (c • P) Q = c • mnBracket P Q := by
  simp only [mnBracket_def, mnCircle_smul_left, mnCircle_smul_right, map_smul, smul_sub,
    smul_comm c]

theorem mnBracket_smul_right {p q : ℕ} (c : R) (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnBracket P (c • Q) = c • mnBracket P Q := by
  simp only [mnBracket_def, mnCircle_smul_right, mnCircle_smul_left, map_smul, smul_sub,
    smul_comm c]

private lemma domCongr_zsmul {p q : ℕ} (h : p = q) (k : ℤ) (P : PreLieCochain R g g p) :
    (k • P).domCongr h = k • P.domCongr h := by
  subst h; rfl

private lemma domCongr_sub {p q : ℕ} (h : p = q) (P Q : PreLieCochain R g g p) :
    (P - Q).domCongr h = P.domCongr h - Q.domCongr h := by
  subst h; rfl

private lemma domCongr_add {p q : ℕ} (h : p = q) (P Q : PreLieCochain R g g p) :
    (P + Q).domCongr h = P.domCongr h + Q.domCongr h := by
  subst h; rfl

private lemma nsmul_two_eq_zero_of_isAddTorsionFree [IsAddTorsionFree g] {p : ℕ}
    {P : PreLieCochain R g g p} (h : (2 : ℕ) • P = 0) : P = 0 := by
  ext xs z
  have hz : (2 : ℕ) • P.apply xs z = (2 : ℕ) • (0 : g) := by
    simpa only [PreLieCochain.nsmul_apply, PreLieCochain.zero_apply, nsmul_zero] using
      congrArg (fun Q : PreLieCochain R g g p ↦ Q.apply xs z) h
  exact eq_of_nsmul_eq_nsmul_of_addCommute (by decide : 2 ≠ 0) (add_comm _ _) hz

private lemma nsmul_two_eq_zero_of_invertibleTwo (h2 : IsUnit (2 : R)) {p : ℕ}
    {P : PreLieCochain R g g p} (h : (2 : ℕ) • P = 0) : P = 0 := by
  have h1 : ((2 : R) • P) = 0 := by
    rw [← Nat.cast_smul_eq_nsmul R 2 P] at h
    exact h
  have hinv : ((h2.unit⁻¹ : Rˣ) : R) * (2 : R) = 1 :=
    (congrArg (((h2.unit⁻¹ : Rˣ) : R) * ·) h2.unit_spec.symm).trans
      (by rw [← Units.val_mul, inv_mul_cancel, Units.val_one])
  calc
    P = (((h2.unit⁻¹ : Rˣ) : R) * (2 : R)) • P := by rw [hinv, one_smul]
    _ = ((h2.unit⁻¹ : Rˣ) : R) • ((2 : R) • P) := mul_smul _ _ _
    _ = 0 := by rw [h1, smul_zero]

private lemma mnCircle_neg_left {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle (-P) Q = -mnCircle P Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mnCircle_add_left, neg_add_cancel, mnCircle_zero_left]

private lemma mnCircle_neg_right {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle P (-Q) = -mnCircle P Q := by
  apply eq_neg_of_add_eq_zero_left
  rw [← mnCircle_add_right, neg_add_cancel, mnCircle_zero_right]

private lemma mnCircle_sub_left {p q : ℕ} (P₁ P₂ : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle (P₁ - P₂) Q = mnCircle P₁ Q - mnCircle P₂ Q := by
  rw [sub_eq_add_neg, mnCircle_add_left, mnCircle_neg_left, ← sub_eq_add_neg]

private lemma mnCircle_sub_right {p q : ℕ} (P : PreLieCochain R g g p)
    (Q₁ Q₂ : PreLieCochain R g g q) :
    mnCircle P (Q₁ - Q₂) = mnCircle P Q₁ - mnCircle P Q₂ := by
  rw [sub_eq_add_neg, mnCircle_add_right, mnCircle_neg_right, ← sub_eq_add_neg]

private lemma mnCircle_nsmul_left (n : ℕ) {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle (n • P) Q = n • mnCircle P Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mnCircle_add_left, ih, ← succ_nsmul]

private lemma mnCircle_nsmul_right (n : ℕ) {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle P (n • Q) = n • mnCircle P Q := by
  induction n with
  | zero => simp
  | succ n ih => rw [succ_nsmul, mnCircle_add_right, ih, ← succ_nsmul]

private lemma mnCircle_zsmul_left (k : ℤ) {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle (k • P) Q = k • mnCircle P Q := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact mnCircle_nsmul_left n P Q
  | negSucc n =>
    simp only [negSucc_zsmul, mnCircle_neg_left, mnCircle_nsmul_left]

private lemma mnCircle_zsmul_right (k : ℤ) {p q : ℕ} (P : PreLieCochain R g g p)
    (Q : PreLieCochain R g g q) :
    mnCircle P (k • Q) = k • mnCircle P Q := by
  cases k with
  | ofNat n =>
    simp only [Int.ofNat_eq_natCast, natCast_zsmul]
    exact mnCircle_nsmul_right n P Q
  | negSucc n =>
    simp only [negSucc_zsmul, mnCircle_neg_right, mnCircle_nsmul_right]

end Bilinear


/-! ### 3. Koszul Skew-Symmetry, Graded Jacobi Identity, and Degree-`1` Specializations -/

section GradedLieBracket

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private lemma domCongr_zero {p q : ℕ} (h : p = q) :
    (0 : PreLieCochain R g g p).domCongr h = 0 := by
  subst h; rfl

/-- **Koszul skew-symmetry** of the Matsushima--Nijenhuis bracket:
`[Q, P] = -((-1)^(p * q) • [P, Q])`. -/
theorem mnBracket_skew {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnBracket Q P = -((-1 : ℤ) ^ (p * q) • (mnBracket P Q).domCongr (Nat.add_comm p q)) := by
  simp only [mnBracket_def, domCongr_sub, domCongr_zsmul, PreLieCochain.domCongr_trans,
    PreLieCochain.domCongr_rfl, smul_sub, smul_smul, ← pow_add, neg_sub, mul_comm q p]
  have h2 : (-1 : ℤ) ^ (p * q + p * q) = 1 := by
    rw [← two_mul]; exact negOnePow_even_mul_two (p * q)
  rw [h2, one_smul]

private lemma mnCircle_domCongr_left {p p' q : ℕ} (h : p = p')
    (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle (P.domCongr h) Q = (mnCircle P Q).domCongr (by subst h; rfl) := by
  subst h; rfl

private lemma mnCircle_domCongr_right {p q q' : ℕ} (h : q = q')
    (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnCircle P (Q.domCongr h) = (mnCircle P Q).domCongr (by subst h; rfl) := by
  subst h; rfl

private lemma eq_zero_of_add_eq_zero {M : Type*} [AddCommGroup M] {a b : M}
    (ha : a = 0) (hab : a + b = 0) : b = 0 := by
  rw [ha, zero_add] at hab
  exact hab

/-- **Graded Jacobi identity** for the Matsushima--Nijenhuis bracket:
`[P, [Q, S]] = [[P, Q], S] + (-1)^(p * q) • [Q, [P, S]]`. -/
theorem mnBracket_jacobi {p q r : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q)
    (S : PreLieCochain R g g r) :
    mnBracket P (mnBracket Q S) =
      (mnBracket (mnBracket P Q) S).domCongr (Nat.add_assoc p q r) +
        (-1 : ℤ) ^ (p * q) • (mnBracket Q (mnBracket P S)).domCongr (by omega) := by
  have h1 := congrArg (fun X : PreLieCochain R g g (p + q + r) ↦
    X.domCongr (Nat.add_assoc p q r)) (mnCircle_gradedRightSymm P Q S)
  have h2 := congrArg (fun X : PreLieCochain R g g (q + p + r) ↦
    (-1 : ℤ) ^ (p * q) • X.domCongr (by omega : q + p + r = p + (q + r)))
    (mnCircle_gradedRightSymm Q P S)
  have h3 := congrArg (fun X : PreLieCochain R g g (r + p + q) ↦
    (-1 : ℤ) ^ (p * r + q * r) • X.domCongr (by omega : r + p + q = p + (q + r)))
    (mnCircle_gradedRightSymm S P Q)
  simp only [mnBracket_def, mnCircle_sub_left, mnCircle_sub_right, mnCircle_zsmul_left,
    mnCircle_zsmul_right, mnCircle_domCongr_left, mnCircle_domCongr_right,
    domCongr_sub, domCongr_zsmul, PreLieCochain.domCongr_trans,
    PreLieCochain.domCongr_rfl, smul_sub] at h1 h2 h3 ⊢
  simp_rw [← mul_smul, ← pow_add] at h1 h2 h3 ⊢
  simp only [Nat.mul_add, Nat.add_mul] at h1 h2 h3 ⊢
  have hs1 : (-1 : ℤ) ^ (p * r + q * r + p * q) = (-1 : ℤ) ^ (p * q + p * r + q * r) := by
    congr 1; ring
  have hs16 : (-1 : ℤ) ^ (p * q + (q * p + q * r)) = (-1 : ℤ) ^ (q * r) :=
    negOnePow_mod_two_eq (by
      have : p * q + (q * p + q * r) = q * r + 2 * (p * q) := by ring
      omega)
  have hs17 : (-1 : ℤ) ^ (p * q + (q * p + q * r + p * r)) = (-1 : ℤ) ^ (p * r + q * r) :=
    negOnePow_mod_two_eq (by
      have : p * q + (q * p + q * r + p * r) = p * r + q * r + 2 * (p * q) := by ring
      omega)
  simp only [hs1, hs16, hs17] at h1 h2 h3 ⊢
  apply eq_of_sub_eq_zero
  have hcomb := sub_eq_zero.mpr (congrArg₂ (· + ·) (congrArg₂ (· - ·) h1 h2) h3)
  exact eq_zero_of_add_eq_zero hcomb (by abel)

/-- Over any commutative ring `R`, if a degree-`1` cochain `π` satisfies `π ∘ π = 0`, then
`2 • [π, [π, S]] = 0` for every cochain `S`. -/
theorem two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero
    {π : PreLieCochain R g g 1} (hπ : mnCircle π π = 0) {r : ℕ}
    (S : PreLieCochain R g g r) :
    (2 : ℕ) • mnBracket π (mnBracket π S) = 0 := by
  have hbr : mnBracket π π = 0 := by simp [mnBracket_def, hπ]
  have hjac := mnBracket_jacobi π π S
  rw [hbr, mnBracket_zero_left, domCongr_zero, mul_one, pow_one,
    neg_one_zsmul, PreLieCochain.domCongr_rfl, zero_add] at hjac
  rw [two_nsmul]
  conv_lhs => rhs; rw [hjac]
  exact add_neg_cancel _

/-- Over a `2`-torsion-free `R`-module `g`, if a degree-`1` cochain `π` satisfies `π ∘ π = 0`,
then `[π, [π, S]] = 0` for every cochain `S`. -/
theorem mnBracket_self_mnBracket_of_mnCircle_eq_zero [IsAddTorsionFree g]
    {π : PreLieCochain R g g 1} (hπ : mnCircle π π = 0) {r : ℕ}
    (S : PreLieCochain R g g r) :
    mnBracket π (mnBracket π S) = 0 :=
  nsmul_two_eq_zero_of_isAddTorsionFree
    (two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero hπ S)

/-- When `2` is invertible in `R`, if a degree-`1` cochain `π` satisfies `π ∘ π = 0`, then
`[π, [π, S]] = 0` for every cochain `S`. -/
theorem mnBracket_self_mnBracket_of_invertibleTwo (h2 : IsUnit (2 : R))
    {π : PreLieCochain R g g 1} (hπ : mnCircle π π = 0) {r : ℕ}
    (S : PreLieCochain R g g r) :
    mnBracket π (mnBracket π S) = 0 :=
  nsmul_two_eq_zero_of_invertibleTwo h2
    (two_nsmul_mnBracket_self_mnBracket_of_mnCircle_eq_zero hπ S)

/-- Over any commutative ring `R`, if two degree-`1` cochains `π₁, π₂` satisfy `[π₁, π₂] = 0`,
then `[π₁, [π₂, S]] + [π₂, [π₁, S]] = 0` for every cochain `S`. -/
theorem mnBracket_anticomm_of_mnBracket_eq_zero
    {π₁ π₂ : PreLieCochain R g g 1} (h12 : mnBracket π₁ π₂ = 0) {r : ℕ}
    (S : PreLieCochain R g g r) :
    mnBracket π₁ (mnBracket π₂ S) + mnBracket π₂ (mnBracket π₁ S) = 0 := by
  have hjac := mnBracket_jacobi π₁ π₂ S
  rw [h12, mnBracket_zero_left, domCongr_zero, mul_one, pow_one,
    neg_one_zsmul, PreLieCochain.domCongr_rfl, zero_add] at hjac
  rw [hjac, neg_add_cancel]

end GradedLieBracket

/-! ### 4. Direct-Sum Graded and Differential Graded Lie Algebra -/

section DirectSumDGLA

/-- The `ℤ`-grading on `⨁ p : ℕ, PreLieCochain R g g p` placing `PreLieCochain R g g p` in
degree `p : ℕ` and `⊥` in negative degrees. -/
noncomputable def mnCochainSubmodule (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g]
    (n : ℤ) : Submodule R (⨁ p : ℕ, PreLieCochain R g g p) :=
  match n with
  | Int.ofNat p => LinearMap.range (DirectSum.lof R ℕ (PreLieCochain R g g) p)
  | Int.negSucc _ => ⊥

/-- Every homogeneous cochain `DirectSum.of _ p P` lies in `mnCochainSubmodule R g p`. -/
theorem of_mem_mnCochainSubmodule {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    (p : ℕ) (P : PreLieCochain R g g p) :
    DirectSum.of (PreLieCochain R g g) p P ∈ mnCochainSubmodule R g p :=
  ⟨P, rfl⟩

/-- The `R`-bilinear extension of `mnBracket` to `⨁ p : ℕ, PreLieCochain R g g p`. -/
noncomputable def mnTotalBracket (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g] :
    (⨁ p : ℕ, PreLieCochain R g g p) →ₗ[R]
      (⨁ p : ℕ, PreLieCochain R g g p) →ₗ[R] (⨁ p : ℕ, PreLieCochain R g g p) :=
  DirectSum.toModule R ℕ
    ((⨁ p : ℕ, PreLieCochain R g g p) →ₗ[R] (⨁ p : ℕ, PreLieCochain R g g p)) fun p ↦
    { toFun := fun P ↦
        DirectSum.toModule R ℕ (⨁ p : ℕ, PreLieCochain R g g p) fun q ↦
          { toFun := fun Q ↦ DirectSum.of (PreLieCochain R g g) (p + q) (mnBracket P Q)
            map_add' := fun Q₁ Q₂ ↦ by simp [mnBracket_add_right]
            map_smul' := fun c Q ↦ by rw [mnBracket_smul_right, DirectSum.of_smul]; rfl }
      map_add' := fun P₁ P₂ ↦ by ext q Q; simp [mnBracket_add_left]
      map_smul' := fun c P ↦ by ext q Q; simp [mnBracket_smul_left, DirectSum.of_smul] }

@[simp]
theorem mnTotalBracket_of_of {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    {p q : ℕ} (P : PreLieCochain R g g p) (Q : PreLieCochain R g g q) :
    mnTotalBracket R g (DirectSum.of (PreLieCochain R g g) p P)
      (DirectSum.of (PreLieCochain R g g) q Q) =
      DirectSum.of (PreLieCochain R g g) (p + q) (mnBracket P Q) := by
  rw [← DirectSum.lof_eq_of R, ← DirectSum.lof_eq_of R]
  simp only [mnTotalBracket, DirectSum.toModule_lof, LinearMap.coe_mk, AddHom.coe_mk]

/-- The adjoint operator `d_π(x) = [π, x]` on `⨁ p : ℕ, PreLieCochain R g g p` induced by a
degree-`1` cochain `π : PreLieCochain R g g 1`. -/
noncomputable def mnAdjointDiff {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    (π : PreLieCochain R g g 1) :
    (⨁ p : ℕ, PreLieCochain R g g p) →ₗ[R] (⨁ p : ℕ, PreLieCochain R g g p) :=
  mnTotalBracket R g (DirectSum.of (PreLieCochain R g g) 1 π)

@[simp]
theorem mnAdjointDiff_of {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    (π : PreLieCochain R g g 1) {p : ℕ} (P : PreLieCochain R g g p) :
    mnAdjointDiff π (DirectSum.of (PreLieCochain R g g) p P) =
      DirectSum.of (PreLieCochain R g g) (1 + p) (mnBracket π P) :=
  mnTotalBracket_of_of π P

private lemma directSum_of_domCongr {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]
    {p q : ℕ} (h : p = q) (P : PreLieCochain R g g p) :
    DirectSum.of (PreLieCochain R g g) q (P.domCongr h) =
      DirectSum.of (PreLieCochain R g g) p P := by
  subst h; rfl

private lemma coe_negOnePow_nat (k : ℕ) : ((k : ℤ).negOnePow : ℤ) = (-1 : ℤ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, Int.negOnePow_add, Units.val_mul, Int.negOnePow_one, Units.val_neg,
      Units.val_one, ih, pow_succ]

/-- `(⨁ p : ℕ, PreLieCochain R g g p, mnCochainSubmodule R g, mnTotalBracket R g)` is a
graded Lie algebra of degree shift `s = 0` over any commutative ring `R`. -/
theorem isGradedLieAlgebra_mnTotalBracket (R g : Type*) [CommRing R] [AddCommGroup g] [Module R g] :
    TauCeti.IsGradedLieAlgebra (mnCochainSubmodule R g) 0 (mnTotalBracket R g) where
  bracket_mem {p q x y} hx hy := by
    cases p with
    | negSucc k =>
      rw [mnCochainSubmodule, Submodule.mem_bot] at hx; subst hx
      rw [map_zero, LinearMap.zero_apply]; exact Submodule.zero_mem _
    | ofNat m =>
      cases q with
      | negSucc k =>
        rw [mnCochainSubmodule, Submodule.mem_bot] at hy; subst hy
        rw [map_zero]; exact Submodule.zero_mem _
      | ofNat n =>
        obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy
        simp only [DirectSum.lof_eq_of, mnTotalBracket_of_of]
        simpa only [Int.ofNat_eq_natCast, Int.natCast_add, add_zero] using
          of_mem_mnCochainSubmodule (m + n) (mnBracket P Q)
  skew {p q x y} hx hy := by
    cases p with
    | negSucc k =>
      rw [mnCochainSubmodule, Submodule.mem_bot] at hx; subst hx; simp
    | ofNat m =>
      cases q with
      | negSucc k =>
        rw [mnCochainSubmodule, Submodule.mem_bot] at hy; subst hy; simp
      | ofNat n =>
        obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy
        simp only [DirectSum.lof_eq_of, mnTotalBracket_of_of]
        rw [mnBracket_skew, ← DirectSum.lof_eq_of R, map_neg, map_zsmul, DirectSum.lof_eq_of,
          directSum_of_domCongr]
        simp only [Int.ofNat_eq_natCast, add_zero, Units.smul_def, ← Int.natCast_mul,
          coe_negOnePow_nat]
  jacobi {p q r x y z} hx hy hz := by
    cases p with
    | negSucc k =>
      rw [mnCochainSubmodule, Submodule.mem_bot] at hx; subst hx; simp
    | ofNat m =>
      cases q with
      | negSucc k =>
        rw [mnCochainSubmodule, Submodule.mem_bot] at hy; subst hy; simp
      | ofNat n =>
        cases r with
        | negSucc k =>
          rw [mnCochainSubmodule, Submodule.mem_bot] at hz; subst hz; simp
        | ofNat l =>
          obtain ⟨P, rfl⟩ := hx; obtain ⟨Q, rfl⟩ := hy; obtain ⟨S, rfl⟩ := hz
          simp only [DirectSum.lof_eq_of, mnTotalBracket_of_of]
          rw [mnBracket_jacobi, ← DirectSum.lof_eq_of R, map_add, map_zsmul,
            DirectSum.lof_eq_of, DirectSum.lof_eq_of, directSum_of_domCongr,
            directSum_of_domCongr]
          simp only [Int.ofNat_eq_natCast, add_zero, Units.smul_def, ← Int.natCast_mul,
            coe_negOnePow_nat]

section DirectSumDGLADiff

variable {R g : Type*} [CommRing R] [AddCommGroup g] [Module R g]

private theorem isDGLieAlgebra_mnAdjointDiff_of_sq_zero {π : PreLieCochain R g g 1}
    (hsq : ∀ {r : ℕ} (S : PreLieCochain R g g r), mnBracket π (mnBracket π S) = 0) :
    TauCeti.IsDGLieAlgebra (mnCochainSubmodule R g) 0 (mnTotalBracket R g) (mnAdjointDiff π) where
  __ := isGradedLieAlgebra_mnTotalBracket R g
  map_mem {p x} hx := by
    have hm := (isGradedLieAlgebra_mnTotalBracket R g).bracket_mem
      (of_mem_mnCochainSubmodule 1 π) hx
    rwa [add_zero, add_comm] at hm
  sq_zero x := by
    induction x using DirectSum.induction_on with
    | zero => simp
    | of p P => simp only [mnAdjointDiff_of, hsq P, map_zero]
    | add x y hx hy => simp only [map_add, hx, hy, add_zero]
  leibniz {p x} hx y := by
    induction y using DirectSum.induction_on with
    | zero => simp
    | of q Q =>
      have hj := (isGradedLieAlgebra_mnTotalBracket R g).jacobi
        (of_mem_mnCochainSubmodule 1 π) hx (of_mem_mnCochainSubmodule q Q)
      rw [show mnTotalBracket R g (DirectSum.of (PreLieCochain R g g) 1 π) =
        mnAdjointDiff π from rfl] at hj
      simpa only [Nat.cast_one, add_zero, one_mul] using hj
    | add y₁ y₂ hy₁ hy₂ =>
      simp only [map_add, smul_add, hy₁, hy₂]; abel

/-- Over a `2`-torsion-free `R`-module `g`, any degree-`1` cochain `π` with `π ∘ π = 0` makes
`(⨁ p : ℕ, PreLieCochain R g g p, mnCochainSubmodule R g, mnTotalBracket R g, mnAdjointDiff π)`
a differential graded Lie algebra of degree shift `s = 0`. -/
theorem isDGLieAlgebra_mnAdjointDiff [IsAddTorsionFree g] {π : PreLieCochain R g g 1}
    (hπ : mnCircle π π = 0) :
    TauCeti.IsDGLieAlgebra (mnCochainSubmodule R g) 0 (mnTotalBracket R g) (mnAdjointDiff π) :=
  isDGLieAlgebra_mnAdjointDiff_of_sq_zero (mnBracket_self_mnBracket_of_mnCircle_eq_zero hπ)

/-- Invertible-`2` variant of `isDGLieAlgebra_mnAdjointDiff`. -/
theorem isDGLieAlgebra_mnAdjointDiff_of_invertibleTwo (h2 : IsUnit (2 : R))
    {π : PreLieCochain R g g 1} (hπ : mnCircle π π = 0) :
    TauCeti.IsDGLieAlgebra (mnCochainSubmodule R g) 0 (mnTotalBracket R g) (mnAdjointDiff π) :=
  isDGLieAlgebra_mnAdjointDiff_of_sq_zero (mnBracket_self_mnBracket_of_invertibleTwo h2 hπ)

end DirectSumDGLADiff

end DirectSumDGLA


end PreLie
