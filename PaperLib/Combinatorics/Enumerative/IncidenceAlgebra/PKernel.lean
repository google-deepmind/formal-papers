module

public import PaperLib.Combinatorics.Enumerative.IncidenceAlgebra.GradedIncidence

/-!
# $P$-Kernels, Characteristic Kernels, and Kazhdan–Lusztig–Stanley Interfaces

This module introduces Stanley's $P$-kernels, the characteristic $P$-kernel, strict half-rank
degree predicates, right and left Kazhdan–Lusztig–Stanley (KLS) predicates, and the
Proudfoot–Wakefield–Young $Z$-pairing in polynomial incidence algebras of locally finite
`ℤ`-graded partial orders:

- Canonical `ℕ`- and `ℤ`-gradings on `Fin n` (`PaperLib.Fin.instGradeMinOrderNat`,
  `PaperLib.Fin.grade_int_eq`, `PaperLib.IncidenceAlgebra.relRank_fin`).
- $P$-kernels (`PaperLib.IncidenceAlgebra.IsPKernel`), two-sided reflection orthogonality
  (`PaperLib.IncidenceAlgebra.IsPKernel.mul_gradeReflect_self`,
  `PaperLib.IncidenceAlgebra.isPKernel_iff_mul_gradeReflect`), and the characteristic element
  `PaperLib.IncidenceAlgebra.charKernel` (`μ * rankZeta`).
- Strict half-rank degree (`PaperLib.IncidenceAlgebra.HasStrictHalfRankDegree`), right and left KLS
  predicates (`PaperLib.IncidenceAlgebra.IsRightKLS`, `PaperLib.IncidenceAlgebra.IsLeftKLS`), and
  the $Z$-pairing (`PaperLib.IncidenceAlgebra.zFunction`).
- Realization of `PaperLib.IncidenceAlgebra.charKernel` as a two-sided $P$-kernel
  (`PaperLib.IncidenceAlgebra.IsPKernel.charKernel`) admitting `zeta` as a right KLS function
  (`PaperLib.IncidenceAlgebra.isRightKLS_zeta_charKernel`).

## Main declarations

- `PaperLib.Fin.instGradeMinOrderNat`, `PaperLib.Fin.grade_int_eq`,
  `PaperLib.IncidenceAlgebra.relRank_fin`: canonical grading and relative rank on `Fin n`.
- `PaperLib.IncidenceAlgebra.IsPKernel`, `PaperLib.IncidenceAlgebra.charKernel`,
  `PaperLib.IncidenceAlgebra.HasStrictHalfRankDegree`, `PaperLib.IncidenceAlgebra.IsRightKLS`,
  `PaperLib.IncidenceAlgebra.IsLeftKLS`, `PaperLib.IncidenceAlgebra.zFunction`: $P$-kernels,
  characteristic kernel, strict half-rank degree, KLS predicates, and $Z$-pairing.
- `PaperLib.IncidenceAlgebra.IsPKernel.charKernel`,
  `PaperLib.IncidenceAlgebra.isRightKLS_zeta_charKernel`: the characteristic element is a
  $P$-kernel admitting `zeta` as a right KLS function.
- `PaperLib.IncidenceAlgebra.exists_hasStrictHalfRankDegree_and_not_finTwo`,
  `PaperLib.IncidenceAlgebra.exists_isPKernel_and_not_isPKernel_finTwo`: nontrivial
  positive/negative separation witnesses on `Fin 2` over any nontrivial semiring $R$.

## References

* Piotr Krylov, Askar Tuganbaev, *Incidence Coalgebras: Automorphisms and Derivations*,
  arXiv:2312.05504 (2023) (source licensed under CC BY 4.0).
-/

public section

open Finset
open scoped Polynomial

namespace PaperLib.Fin

/-- Canonical `ℕ`-grading `i ↦ i.1` on the finite chain `Fin n`. -/
scoped instance instGradeMinOrderNat (n : ℕ) : GradeMinOrder ℕ (Fin n) := GradeMinOrder.finToNat n

/-- The `ℤ`-grade of `i : Fin n` equals `(i.1 : ℤ)`. -/
@[simp]
theorem grade_int_eq (n : ℕ) (i : Fin n) : grade ℤ i = (i.val : ℤ) := rfl

end PaperLib.Fin

namespace PaperLib.IncidenceAlgebra

open scoped PaperLib.Fin
open _root_.IncidenceAlgebra (zeta mu zeta_of_le zeta_mul_mu mu_eq_neg_sum_Ico_of_ne
  sum_Icc_mu_right apply_eq_zero_of_not_le)

/-- On `Fin n`, `PaperLib.IncidenceAlgebra.relRank i j` equals `j.1 - i.1`. -/
@[simp]
theorem relRank_fin {n : ℕ} (i j : Fin n) :
    relRank i j = j.val - i.val := by
  rw [relRank_def, PaperLib.Fin.grade_int_eq, PaperLib.Fin.grade_int_eq]; omega

/-! ### Part 1: $P$-Kernels, Characteristic Kernel, KLS Functions, and $Z$-Pairing -/

section PKernelSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- An element $\kappa \in I(\alpha, R[X])$ is a $P$-kernel if it is grade-bounded, unitriangular,
and satisfies $\kappa^{\mathrm{ref}} * \kappa = 1$. -/
def IsPKernel (κ : IncidenceAlgebra R[X] α) : Prop :=
  IsGradeBounded κ ∧ IsUnitriangular κ ∧ gradeReflect κ * κ = 1

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsPKernel`. -/
lemma isPKernel_def (κ : IncidenceAlgebra R[X] α) :
    IsPKernel κ = (IsGradeBounded κ ∧ IsUnitriangular κ ∧ gradeReflect κ * κ = 1) := by
  rw [IsPKernel]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsPKernel`. -/
@[grind =]
lemma isPKernel_iff {κ : IncidenceAlgebra R[X] α} :
    IsPKernel κ ↔ IsGradeBounded κ ∧ IsUnitriangular κ ∧ gradeReflect κ * κ = 1 := by
  rw [IsPKernel]

/-- Every $P$-kernel is grade-bounded. -/
lemma IsPKernel.isGradeBounded {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    IsGradeBounded κ := hκ.1

/-- Every $P$-kernel is unitriangular. -/
lemma IsPKernel.isUnitriangular {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    IsUnitriangular κ := hκ.2.1

/-- Every $P$-kernel satisfies $\kappa^{\mathrm{ref}} * \kappa = 1$. -/
lemma IsPKernel.gradeReflect_mul_self {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    gradeReflect κ * κ = 1 := hκ.2.2

/-- The multiplicative identity of $I(\alpha, R[X])$ is a $P$-kernel. -/
lemma IsPKernel.one : IsPKernel (1 : IncidenceAlgebra R[X] α) :=
  ⟨IsGradeBounded.one, IsUnitriangular.one, by rw [gradeReflect_one, one_mul]⟩

end PKernelSemiring

section PKernelRing
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α]

/-- Over a ring $R$, the grade reflection of a $P$-kernel equals its unitriangular inverse. -/
theorem IsPKernel.gradeReflect_eq_unitriangularInv {κ : IncidenceAlgebra R[X] α}
    (hκ : IsPKernel κ) : gradeReflect κ = unitriangularInv κ :=
  hκ.isUnitriangular.eq_unitriangularInv_of_mul_eq_one_left hκ.gradeReflect_mul_self

/-- Over a ring $R$, every $P$-kernel satisfies $\kappa * \kappa^{\mathrm{ref}} = 1$. -/
theorem IsPKernel.mul_gradeReflect_self {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    κ * gradeReflect κ = 1 := by
  rw [hκ.gradeReflect_eq_unitriangularInv]; exact hκ.isUnitriangular.mul_unitriangularInv

/-- Over a ring $R$, $\kappa$ is a $P$-kernel if and only if it is grade-bounded, unitriangular,
and satisfies $\kappa * \kappa^{\mathrm{ref}} = 1$. -/
theorem isPKernel_iff_mul_gradeReflect {κ : IncidenceAlgebra R[X] α} :
    IsPKernel κ ↔ IsGradeBounded κ ∧ IsUnitriangular κ ∧ κ * gradeReflect κ = 1 := by
  refine ⟨fun hκ ↦ ⟨hκ.isGradeBounded, hκ.isUnitriangular, hκ.mul_gradeReflect_self⟩, ?_⟩
  rintro ⟨hgb, huni, hmul⟩
  refine ⟨hgb, huni, ?_⟩
  rw [huni.eq_unitriangularInv_of_mul_eq_one_right hmul]; exact huni.unitriangularInv_mul

/-- Grade reflection preserves $P$-kernels over a ring $R$. -/
theorem IsPKernel.gradeReflect {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    IsPKernel (IncidenceAlgebra.gradeReflect κ) :=
  ⟨hκ.isGradeBounded.gradeReflect, hκ.isUnitriangular.gradeReflect, by
    rw [gradeReflect_gradeReflect]; exact hκ.mul_gradeReflect_self⟩

/-- Unitriangular inversion preserves $P$-kernels over a ring $R$. -/
theorem IsPKernel.unitriangularInv {κ : IncidenceAlgebra R[X] α} (hκ : IsPKernel κ) :
    IsPKernel (IncidenceAlgebra.unitriangularInv κ) := by
  rw [← hκ.gradeReflect_eq_unitriangularInv]; exact hκ.gradeReflect

end PKernelRing

section MuPolynomial
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [DecidableEq α]

/-- Entries of $\mu \in I(\alpha, R[X])$ are constant polynomials equal to $\mu(a, b) \in R$. -/
theorem mu_polynomial_eq_C (a b : α) :
    (mu R[X] : IncidenceAlgebra R[X] α) a b = Polynomial.C (mu R a b) := by
  by_cases hab : a ≤ b
  · induction hn : #(Icc a b) using Nat.strong_induction_on generalizing b with
    | _ n ih =>
      obtain rfl | hne := eq_or_ne a b
      · simp
      · rw [mu_eq_neg_sum_Ico_of_ne hne, mu_eq_neg_sum_Ico_of_ne hne, map_neg, map_sum]
        congr 1
        refine sum_congr rfl fun x hx ↦ ?_
        obtain ⟨hax, hxb⟩ := mem_Ico.1 hx
        exact ih #(Icc a x) (hn ▸ card_lt_card (Icc_ssubset_Icc_right hab le_rfl hxb)) x hax rfl
  · rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hab, map_zero]

end MuPolynomial

section CharKernel
variable (R α : Type*) [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α] [DecidableLE α]

/-- The characteristic element $\chi_{\mathrm{char}} = \mu * \zeta_X \in I(\alpha, R[X])$. -/
noncomputable def charKernel : IncidenceAlgebra R[X] α := mu R[X] * rankZeta R α

/-- Definitional equality for `PaperLib.IncidenceAlgebra.charKernel`. -/
lemma charKernel_def : charKernel R α = mu R[X] * rankZeta R α := by rw [charKernel]

variable {R α}

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.charKernel`. -/
lemma charKernel_apply (a b : α) :
    charKernel R α a b = ∑ z ∈ Icc a b, mu R[X] a z * rankZeta R α z b := by
  rw [charKernel_def, _root_.IncidenceAlgebra.mul_apply]

/-- Interval sum formula
$\chi_{\mathrm{char}}(a, b) = \sum_{z \in [a, b]} \mu(a, z) X^{\mathrm{relRank}(z, b)}$. -/
lemma charKernel_eq_sum_Icc (a b : α) :
    charKernel R α a b = ∑ z ∈ Icc a b, mu R[X] a z * Polynomial.X ^ relRank z b := by
  rw [charKernel_apply]
  exact sum_congr rfl fun z hz ↦ by rw [rankZeta_of_le (mem_Icc.1 hz).2]

/-- Every diagonal entry of $\chi_{\mathrm{char}}$ equals $1$. -/
@[simp]
lemma charKernel_self (a : α) : charKernel R α a a = 1 :=
  ((IsUnitriangular.mu (𝕜 := R[X])).mul IsUnitriangular.rankZeta).apply_self a

/-- The constant term of $\chi_{\mathrm{char}}(a, b)$ equals the scalar Möbius value $\mu(a, b)$. -/
@[simp]
theorem coeff_zero_charKernel (a b : α) : (charKernel R α a b).coeff 0 = mu R a b := by
  by_cases hab : a ≤ b
  · rw [charKernel_eq_sum_Icc, Polynomial.finsetSum_coeff,
      ← sum_erase_add _ _ (mem_Icc.2 ⟨hab, le_rfl⟩)]
    have hzero : ∑ x ∈ (Icc a b).erase b,
        (mu R[X] a x * (Polynomial.X : R[X]) ^ relRank x b).coeff 0 = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      obtain ⟨hxb_ne, hx_icc⟩ := mem_erase.1 hx
      have hpos : 0 < relRank x b := relRank_pos_of_lt ((mem_Icc.1 hx_icc).2.lt_of_ne hxb_ne)
      rw [mu_polynomial_eq_C, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]; simp [hpos.ne]
    rw [hzero, zero_add, relRank_self, pow_zero, mul_one, mu_polynomial_eq_C,
      Polynomial.coeff_C_zero]
  · rw [apply_eq_zero_of_not_le hab, apply_eq_zero_of_not_le hab, Polynomial.coeff_zero]

/-- The constant term of $\chi_{\mathrm{char}}(a, b)$ agrees with that of $\mu(a, b) \in R[X]$. -/
theorem coeff_zero_charKernel_eq_coeff_zero_mu (a b : α) :
    (charKernel R α a b).coeff 0 = (mu R[X] a b).coeff 0 := by
  rw [coeff_zero_charKernel, mu_polynomial_eq_C, Polynomial.coeff_C_zero]

end CharKernel

section StrictHalfRankSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [GradeOrder ℤ α]

/-- An element $f \in I(\alpha, R[X])$ has strict half-rank degree if $(f(a, b))_k = 0$ whenever
$a < b$ and $\mathrm{relRank}(a, b) \le 2 k$. -/
def HasStrictHalfRankDegree (f : IncidenceAlgebra R[X] α) : Prop :=
  ∀ ⦃a b : α⦄, a < b → ∀ k : ℕ, relRank a b ≤ 2 * k → (f a b).coeff k = 0

/-- Definitional equality for `PaperLib.IncidenceAlgebra.HasStrictHalfRankDegree`. -/
lemma hasStrictHalfRankDegree_def (f : IncidenceAlgebra R[X] α) :
    HasStrictHalfRankDegree f =
      (∀ ⦃a b : α⦄, a < b → ∀ k : ℕ, relRank a b ≤ 2 * k → (f a b).coeff k = 0) := by
  rw [HasStrictHalfRankDegree]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.HasStrictHalfRankDegree`. -/
@[grind =]
lemma hasStrictHalfRankDegree_iff {f : IncidenceAlgebra R[X] α} :
    HasStrictHalfRankDegree f ↔
      ∀ ⦃a b : α⦄, a < b → ∀ k : ℕ, relRank a b ≤ 2 * k → (f a b).coeff k = 0 := by
  rw [HasStrictHalfRankDegree]

/-- Coefficient vanishing $(f(a, b))_k = 0$ for $a < b$ and $\mathrm{relRank}(a, b) \le 2 k$. -/
lemma HasStrictHalfRankDegree.coeff_eq_zero {f : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) {a b : α} (hab : a < b) {k : ℕ} (hk : relRank a b ≤ 2 * k) :
    (f a b).coeff k = 0 := hf hab k hk

/-- For $f$ of strict half-rank degree and $a < b$, $(f(a, b))_{\mathrm{relRank}(a, b)} = 0$. -/
lemma HasStrictHalfRankDegree.coeff_relRank_eq_zero {f : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) {a b : α} (hab : a < b) :
    (f a b).coeff (relRank a b) = 0 := hf hab (relRank a b) (by omega)

/-- For $f$ of strict half-rank degree and $a < b$, $(f^{\mathrm{ref}}(a, b))_0 = 0$. -/
lemma HasStrictHalfRankDegree.coeff_zero_gradeReflect_eq_zero {f : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) {a b : α} (hab : a < b) :
    (gradeReflect f a b).coeff 0 = 0 := by
  rw [gradeReflect_apply, Polynomial.coeff_reflect, Polynomial.revAt_zero]
  exact hf.coeff_relRank_eq_zero hab

/-- The zero incidence algebra element has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.zero : HasStrictHalfRankDegree (0 : IncidenceAlgebra R[X] α) :=
  fun _ _ _ _ _ ↦ by simp [_root_.IncidenceAlgebra.zero_apply]

/-- The multiplicative identity of $I(\alpha, R[X])$ has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.one [DecidableEq α] :
    HasStrictHalfRankDegree (1 : IncidenceAlgebra R[X] α) :=
  fun _ _ hab _ _ ↦ by
    rw [_root_.IncidenceAlgebra.one_apply, ite_eq_right hab.ne, Polynomial.coeff_zero]

/-- The zeta function $\zeta \in I(\alpha, R[X])$ has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.zeta [DecidableLE α] :
    HasStrictHalfRankDegree (zeta R[X] : IncidenceAlgebra R[X] α) := by
  intro a b hab k hk
  have hpos : 0 < relRank a b := relRank_pos_of_lt hab
  have hk_ne : k ≠ 0 := by omega
  rw [zeta_of_le hab.le, Polynomial.coeff_one]; simp [hk_ne]

/-- Elements of strict half-rank degree are closed under addition. -/
lemma HasStrictHalfRankDegree.add {f g : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) (hg : HasStrictHalfRankDegree g) :
    HasStrictHalfRankDegree (f + g) :=
  fun a b hab k hk ↦ by
    rw [_root_.IncidenceAlgebra.add_apply, Polynomial.coeff_add, hf hab k hk, hg hab k hk, add_zero]

end StrictHalfRankSemiring

section StrictHalfRankRing
variable {R α : Type*} [Ring R] [PartialOrder α] [GradeOrder ℤ α]

/-- Elements of strict half-rank degree are closed under negation. -/
lemma HasStrictHalfRankDegree.neg {f : IncidenceAlgebra R[X] α} (hf : HasStrictHalfRankDegree f) :
    HasStrictHalfRankDegree (-f) :=
  fun a b hab k hk ↦ by
    rw [_root_.IncidenceAlgebra.neg_apply, Polynomial.coeff_neg, hf hab k hk, neg_zero]

/-- Elements of strict half-rank degree are closed under subtraction. -/
lemma HasStrictHalfRankDegree.sub {f g : IncidenceAlgebra R[X] α}
    (hf : HasStrictHalfRankDegree f) (hg : HasStrictHalfRankDegree g) :
    HasStrictHalfRankDegree (f - g) := by
  rw [sub_eq_add_neg]; exact hf.add hg.neg

/-- The Möbius function $\mu \in I(\alpha, R[X])$ has strict half-rank degree. -/
lemma HasStrictHalfRankDegree.mu [LocallyFiniteOrder α] [DecidableEq α] :
    HasStrictHalfRankDegree (mu R[X] : IncidenceAlgebra R[X] α) := by
  intro a b hab k hk
  have hpos : 0 < relRank a b := relRank_pos_of_lt hab
  rw [mu_polynomial_eq_C, Polynomial.coeff_C_of_ne_zero (by omega)]

end StrictHalfRankRing

section KLSSemiring
variable {R α : Type*} [Semiring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]

/-- An element $f \in I(\alpha, R[X])$ is a right Kazhdan–Lusztig–Stanley (KLS) function of
$\kappa$ if $f$ is grade-bounded, unitriangular, has strict half-rank degree, and satisfies
$f^{\mathrm{ref}} = f * \kappa$. -/
def IsRightKLS (κ f : IncidenceAlgebra R[X] α) : Prop :=
  IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = f * κ

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsRightKLS`. -/
lemma isRightKLS_def (κ f : IncidenceAlgebra R[X] α) :
    IsRightKLS κ f =
      (IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = f * κ) :=
  by rw [IsRightKLS]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsRightKLS`. -/
@[grind =]
lemma isRightKLS_iff {κ f : IncidenceAlgebra R[X] α} :
    IsRightKLS κ f ↔
      IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = f * κ :=
  by rw [IsRightKLS]

/-- Every right KLS function is grade-bounded. -/
lemma IsRightKLS.isGradeBounded {κ f : IncidenceAlgebra R[X] α} (hf : IsRightKLS κ f) :
    IsGradeBounded f := hf.1

/-- Every right KLS function is unitriangular. -/
lemma IsRightKLS.isUnitriangular {κ f : IncidenceAlgebra R[X] α} (hf : IsRightKLS κ f) :
    IsUnitriangular f := hf.2.1

/-- Every right KLS function has strict half-rank degree. -/
lemma IsRightKLS.hasStrictHalfRankDegree {κ f : IncidenceAlgebra R[X] α} (hf : IsRightKLS κ f) :
    HasStrictHalfRankDegree f := hf.2.2.1

/-- Every right KLS function $f$ of $\kappa$ satisfies $f^{\mathrm{ref}} = f * \kappa$. -/
lemma IsRightKLS.gradeReflect_eq {κ f : IncidenceAlgebra R[X] α} (hf : IsRightKLS κ f) :
    gradeReflect f = f * κ := hf.2.2.2

/-- An element $f \in I(\alpha, R[X])$ is a left Kazhdan–Lusztig–Stanley (KLS) function of
$\kappa$ if $f$ is grade-bounded, unitriangular, has strict half-rank degree, and satisfies
$f^{\mathrm{ref}} = \kappa * f$. -/
def IsLeftKLS (κ f : IncidenceAlgebra R[X] α) : Prop :=
  IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = κ * f

/-- Definitional equality for `PaperLib.IncidenceAlgebra.IsLeftKLS`. -/
lemma isLeftKLS_def (κ f : IncidenceAlgebra R[X] α) :
    IsLeftKLS κ f =
      (IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = κ * f) :=
  by rw [IsLeftKLS]

/-- Unfolding equivalence characterizing `PaperLib.IncidenceAlgebra.IsLeftKLS`. -/
@[grind =]
lemma isLeftKLS_iff {κ f : IncidenceAlgebra R[X] α} :
    IsLeftKLS κ f ↔
      IsGradeBounded f ∧ IsUnitriangular f ∧ HasStrictHalfRankDegree f ∧ gradeReflect f = κ * f :=
  by rw [IsLeftKLS]

/-- Every left KLS function is grade-bounded. -/
lemma IsLeftKLS.isGradeBounded {κ f : IncidenceAlgebra R[X] α} (hf : IsLeftKLS κ f) :
    IsGradeBounded f := hf.1

/-- Every left KLS function is unitriangular. -/
lemma IsLeftKLS.isUnitriangular {κ f : IncidenceAlgebra R[X] α} (hf : IsLeftKLS κ f) :
    IsUnitriangular f := hf.2.1

/-- Every left KLS function has strict half-rank degree. -/
lemma IsLeftKLS.hasStrictHalfRankDegree {κ f : IncidenceAlgebra R[X] α} (hf : IsLeftKLS κ f) :
    HasStrictHalfRankDegree f := hf.2.2.1

/-- Every left KLS function $f$ of $\kappa$ satisfies $f^{\mathrm{ref}} = \kappa * f$. -/
lemma IsLeftKLS.gradeReflect_eq {κ f : IncidenceAlgebra R[X] α} (hf : IsLeftKLS κ f) :
    gradeReflect f = κ * f := hf.2.2.2

/-- The multiplicative identity $1$ is a right KLS function of the identity $P$-kernel $1$. -/
lemma isRightKLS_one_one [DecidableEq α] : IsRightKLS (1 : IncidenceAlgebra R[X] α) 1 :=
  ⟨IsGradeBounded.one, IsUnitriangular.one, HasStrictHalfRankDegree.one, by
    rw [gradeReflect_one, one_mul]⟩

/-- The multiplicative identity $1$ is a left KLS function of the identity $P$-kernel $1$. -/
lemma isLeftKLS_one_one [DecidableEq α] : IsLeftKLS (1 : IncidenceAlgebra R[X] α) 1 :=
  ⟨IsGradeBounded.one, IsUnitriangular.one, HasStrictHalfRankDegree.one, by
    rw [gradeReflect_one, one_mul]⟩

/-- The Proudfoot–Wakefield–Young $Z$-pairing $Z(f_R, f_L) = f_R^{\mathrm{ref}} * f_L$ in
$I(\alpha, R[X])$. -/
noncomputable def zFunction (fR fL : IncidenceAlgebra R[X] α) : IncidenceAlgebra R[X] α :=
  gradeReflect fR * fL

/-- Definitional equality for `PaperLib.IncidenceAlgebra.zFunction`. -/
lemma zFunction_def (fR fL : IncidenceAlgebra R[X] α) :
    zFunction fR fL = gradeReflect fR * fL := by rw [zFunction]

/-- Entrywise convolution formula for `PaperLib.IncidenceAlgebra.zFunction`. -/
lemma zFunction_apply (fR fL : IncidenceAlgebra R[X] α) (a b : α) :
    zFunction fR fL a b = ∑ z ∈ Icc a b, gradeReflect fR a z * fL z b := by
  rw [zFunction_def, _root_.IncidenceAlgebra.mul_apply]

end KLSSemiring

/-! ### Part 2: Characteristic $P$-Kernel Identity and Zeta Right-KLS Realization -/

section CharacteristicPKernel
variable {R α : Type*} [Ring R] [PartialOrder α] [LocallyFiniteOrder α] [GradeOrder ℤ α]
  [DecidableEq α] [DecidableLE α]

/-- Left convolution of $\zeta$ with $\chi_{\mathrm{char}} = \mu * \zeta_X$ recovers $\zeta_X$. -/
theorem zeta_mul_charKernel : zeta R[X] * charKernel R α = rankZeta R α := by
  rw [charKernel_def, ← mul_assoc, zeta_mul_mu, one_mul]

/-- The reflected Möbius function $\mu^{\mathrm{ref}}$ is the left inverse of $\zeta_X$. -/
theorem gradeReflect_mu_mul_rankZeta :
    gradeReflect (mu R[X] : IncidenceAlgebra R[X] α) * rankZeta R α = 1 := by
  ext a b hab
  rw [_root_.IncidenceAlgebra.mul_apply, _root_.IncidenceAlgebra.one_apply]
  have hsum : ∑ z ∈ Icc a b,
        gradeReflect (mu R[X] : IncidenceAlgebra R[X] α) a z * rankZeta R α z b =
      (∑ z ∈ Icc a b, mu R[X] a z) * (Polynomial.X : R[X]) ^ relRank a b := by
    rw [sum_mul]
    refine sum_congr rfl fun z hz ↦ ?_
    obtain ⟨haz, hzb⟩ := mem_Icc.1 hz
    rw [gradeReflect_apply, mu_polynomial_eq_C a z, Polynomial.reflect_C, ← mu_polynomial_eq_C a z,
      rankZeta_of_le hzb, mul_assoc, ← pow_add, relRank_add_relRank haz hzb]
  rw [hsum, sum_Icc_mu_right]
  split_ifs with heq
  · subst heq; simp
  · simp

/-- The reflected Möbius function $\mu^{\mathrm{ref}}$ is the right inverse of $\zeta_X$. -/
theorem rankZeta_mul_gradeReflect_mu :
    rankZeta R α * gradeReflect (mu R[X] : IncidenceAlgebra R[X] α) = 1 := by
  rw [IsUnitriangular.rankZeta.eq_unitriangularInv_of_mul_eq_one_left gradeReflect_mu_mul_rankZeta]
  exact IsUnitriangular.rankZeta.mul_unitriangularInv

/-- Left reflection orthogonality $\chi_{\mathrm{char}}^{\mathrm{ref}} * \chi_{\mathrm{char}} = 1$
for the characteristic element. -/
theorem gradeReflect_charKernel_mul_charKernel :
    gradeReflect (charKernel R α) * charKernel R α = 1 := by
  rw [charKernel_def, IsGradeBounded.mu.gradeReflect_mul IsGradeBounded.rankZeta,
    gradeReflect_rankZeta, mul_assoc, ← mul_assoc (zeta R[X]), zeta_mul_mu, one_mul,
    gradeReflect_mu_mul_rankZeta]

/-- The characteristic element $\chi_{\mathrm{char}} = \mu * \zeta_X$ is a $P$-kernel over any
ring $R$. -/
theorem IsPKernel.charKernel : IsPKernel (IncidenceAlgebra.charKernel R α) :=
  ⟨charKernel_def R α ▸ IsGradeBounded.mu.mul IsGradeBounded.rankZeta,
    charKernel_def R α ▸ (IsUnitriangular.mu (𝕜 := R[X])).mul IsUnitriangular.rankZeta,
    gradeReflect_charKernel_mul_charKernel⟩

/-- Right reflection orthogonality $\chi_{\mathrm{char}} * \chi_{\mathrm{char}}^{\mathrm{ref}} = 1$
for the characteristic element. -/
theorem charKernel_mul_gradeReflect_charKernel :
    charKernel R α * gradeReflect (charKernel R α) = 1 :=
  IsPKernel.charKernel.mul_gradeReflect_self

/-- The zeta function $\zeta \in I(\alpha, R[X])$ is a right KLS function of
$\chi_{\mathrm{char}}$. -/
theorem isRightKLS_zeta_charKernel : IsRightKLS (charKernel R α) (zeta R[X]) :=
  ⟨IsGradeBounded.zeta, IsUnitriangular.zeta, HasStrictHalfRankDegree.zeta, by
    rw [gradeReflect_zeta, zeta_mul_charKernel]⟩

end CharacteristicPKernel

section PKernelSeparationWitnesses
variable {R : Type*} [Semiring R] [Nontrivial R]

/-- Over any nontrivial semiring $R$, $\zeta_X \in I(\mathrm{Fin}\, 2, R[X])$ does not have strict
half-rank degree. -/
theorem not_hasStrictHalfRankDegree_rankZeta_finTwo :
    ¬ HasStrictHalfRankDegree (rankZeta R (Fin 2)) := by
  intro h
  have h01 := h.coeff_eq_zero (by decide : (0 : Fin 2) < 1) (k := 1) (by simp)
  rw [rankZeta_of_le (by decide : (0 : Fin 2) ≤ 1), relRank_fin] at h01
  simp at h01

/-- Over any nontrivial semiring $R$, $I(\mathrm{Fin}\, 2, R[X])$ contains elements both with and
without strict half-rank degree. -/
theorem exists_hasStrictHalfRankDegree_and_not_finTwo :
    ∃ f g : IncidenceAlgebra R[X] (Fin 2),
      HasStrictHalfRankDegree f ∧ ¬ HasStrictHalfRankDegree g :=
  ⟨zeta R[X], rankZeta R (Fin 2), HasStrictHalfRankDegree.zeta,
    not_hasStrictHalfRankDegree_rankZeta_finTwo⟩

/-- Over any nontrivial semiring $R$, $\zeta \in I(\mathrm{Fin}\, 2, R[X])$ is not a $P$-kernel. -/
theorem not_isPKernel_zeta_finTwo : ¬ IsPKernel (zeta R[X] : IncidenceAlgebra R[X] (Fin 2)) := by
  intro h
  have h01 := congrFun (DFunLike.congr_fun h.gradeReflect_mul_self 0) 1
  have hsum : (rankZeta R (Fin 2) * (zeta R[X] : IncidenceAlgebra R[X] (Fin 2))) 0 1 =
      1 + Polynomial.X := by
    have hicc : Icc (0 : Fin 2) 1 = {0, 1} := by decide
    rw [_root_.IncidenceAlgebra.mul_apply, hicc]; simp
  rw [gradeReflect_zeta, hsum, _root_.IncidenceAlgebra.one_apply,
    ite_eq_right (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hc0 := congrArg (fun p : R[X] ↦ p.coeff 0) h01
  rw [Polynomial.coeff_add, (AddMonoidAlgebra.coeff_one_zero (M :=
    ℕ)), Polynomial.coeff_X_zero, add_zero,
    Polynomial.coeff_zero] at hc0
  exact one_ne_zero hc0

/-- Over any nontrivial semiring $R$, $I(\mathrm{Fin}\, 2, R[X])$ contains both $P$-kernels and
non-$P$-kernel grade-bounded unitriangular elements. -/
theorem exists_isPKernel_and_not_isPKernel_finTwo :
    ∃ κ τ : IncidenceAlgebra R[X] (Fin 2), IsPKernel κ ∧ ¬ IsPKernel τ :=
  ⟨1, zeta R[X], IsPKernel.one, not_isPKernel_zeta_finTwo⟩

end PKernelSeparationWitnesses

end PaperLib.IncidenceAlgebra
end
