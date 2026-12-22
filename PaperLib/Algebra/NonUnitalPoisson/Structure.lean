module

public import PaperLib.Algebra.NonUnitalPoisson.Basic
public import PaperLib.Algebra.NonAssoc.PowerAssociative.Basic
public import PaperLib.Geometry.Lie.ComplexProduct

import Mathlib.Algebra.Algebra.Unitization
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Associative Powers, Finite-Dimensional Unit Existence, Lie Rigidity, and Outcalt Bridge

Reusable structural results for non-unital commutative associative algebras and non-unital Poisson
algebras over arbitrary commutative rings and fields:

1. **Associative lower powers and unit existence (`NonAssocAlgebra`)**:
   `mulSubmodule_lowerPower`, `lowerPower_succ_eq_mulSubmodule_top`, `rightPower_eq_lowerPower`,
   `principalPow_add`, `principalPow_mem_lowerPower`, and existence of a multiplicative identity
   element in any finitely generated free (in particular, finite-dimensional over a field)
   commutative associative algebra satisfying `A^2 = A`
   (`exists_mul_identity_of_squareSubmodule_eq_top_of_basis`,
   `exists_mul_identity_of_squareSubmodule_eq_top`), proved via `Unitization` and `Matrix.adjugate`.
2. **Lie ideal rigidity and derived inclusion (`LinearMap`)**:
   `IsNonUnitalPoissonBracket.isLieBracket`, `IsLieBracket.eq_zero_of_forall_span_singleton_ideal`
   (over an arbitrary field, a Lie algebra whose `1`-dimensional subspaces are ideals is abelian),
   `IsDedekindPoisson.derivedSubmodule_le_squareSubmodule` (`[P, P] ≤ P^2`), and
   `IsDedekindPoisson.derivedSubmodule_eq_bot_of_squareSubmodule_eq_bot`.
3. **Outcalt `$H$-algebra` bridge (`NonAssocAlgebra.IsHAlgebra`, `LinearMap`)**:
   unconditional power-associativity of `(P, *)` where `x * y = x y + B x y`
   (`isPowerAssociative_bilinAlg_add`), and when `2` is invertible, exact correspondence of
   subalgebras, two-sided ideals, and the Dedekind/$H$-algebra condition
   (`isDedekindPoisson_iff_isHAlgebra_bilinAlg_add`).

## Main declarations

- `NonAssocAlgebra.mulSubmodule_lowerPower`, `NonAssocAlgebra.lowerPower_succ_eq_mulSubmodule_top`,
  `NonAssocAlgebra.rightPower_eq_lowerPower`, `NonAssocAlgebra.principalPow_add`,
  `NonAssocAlgebra.principalPow_mem_lowerPower`,
  `NonAssocAlgebra.lowerPower_eq_of_lowerPower_succ_eq`,
  `NonAssocAlgebra.squareSubmodule_eq_top_of_mulSubmodule_self_eq`,
  `NonAssocAlgebra.exists_mul_identity_of_squareSubmodule_eq_top_of_basis`,
  `NonAssocAlgebra.exists_mul_identity_of_squareSubmodule_eq_top`.
- `LinearMap.IsNonUnitalPoissonBracket.isLieBracket`,
  `LinearMap.IsLieBracket.eq_zero_of_forall_span_singleton_ideal`,
  `LinearMap.IsDedekindPoisson.derivedSubmodule_le_squareSubmodule`,
  `LinearMap.IsDedekindPoisson.derivedSubmodule_eq_bot_of_squareSubmodule_eq_bot`.
- `NonAssocAlgebra.IsHAlgebra`, `LinearMap.IsNonUnitalPoissonBracket.rightMulPow_toBilinAlg_add`,
  `LinearMap.IsNonUnitalPoissonBracket.isPowerAssociative_bilinAlg_add`,
  `LinearMap.isNonUnitalPoissonSubalgebra_iff_bilinAlg_add_closed`,
  `LinearMap.isNonUnitalPoissonIdeal_iff_bilinAlg_add_ideal`,
  `LinearMap.isDedekindPoisson_iff_isHAlgebra_bilinAlg_add`,
  `LinearMap.isDedekindPoisson_iff_isHAlgebra_bilinAlg_add_of_two_ne_zero`.

## References

* A. I. Plakosh, O. O. Pypka, *Dedekind Poisson Algebras over Arbitrary Fields*,
  arXiv:2609.13767 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace NonAssocAlgebra

section AssocPowers

variable (R A : Type*) [CommSemiring R] [NonUnitalRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private theorem lowerPower_add_le_mulSubmodule :
    ∀ s i j : ℕ, i + j = s → 1 ≤ i → 1 ≤ j →
      lowerPower R A (i + j) ≤ mulSubmodule R (lowerPower R A i) (lowerPower R A j) := by
  intro s
  induction s using Nat.strong_induction_on with
  | ind s ih =>
    intro i j hs hi hj
    rw [lowerPower_eq_iSup R A (by omega)]
    refine iSup₂_le fun a ha ↦ ?_
    simp only [Finset.mem_Ico] at ha
    rw [mulSubmodule_le_iff]
    intro u hu v hv
    rcases lt_trichotomy a i with hai | rfl | hia
    · have hsub : lowerPower R A (i + j - a) ≤
          mulSubmodule R (lowerPower R A (i - a)) (lowerPower R A j) := by
        rw [show i + j - a = (i - a) + j by omega]
        exact ih (i - a + j) (by omega) (i - a) j rfl (by omega) hj
      have hv' := hsub hv
      clear hv
      rw [mulSubmodule_def] at hv'
      induction hv' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨v₁, hv₁, v₂, hv₂, rfl⟩
        rw [← mul_assoc]
        have huv₁ : u * v₁ ∈ lowerPower R A i := by
          rw [show i = a + (i - a) by omega]
          exact mul_mem_lowerPower ha.1 (by omega) hu hv₁
        exact mul_mem_mulSubmodule huv₁ hv₂
      | zero => rw [mul_zero]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [mul_add]; exact add_mem ih₁ ih₂
      | smul r w _ ihw => rw [mul_smul_comm]; exact Submodule.smul_mem _ r ihw
    · rw [Nat.add_sub_cancel_left] at hv
      exact mul_mem_mulSubmodule hu hv
    · have hsub : lowerPower R A a ≤
          mulSubmodule R (lowerPower R A i) (lowerPower R A (a - i)) := by
        nth_rw 1 [show a = i + (a - i) by omega]
        exact ih (i + (a - i)) (by omega) i (a - i) rfl hi (by omega)
      have hu' := hsub hu
      clear hu
      rw [mulSubmodule_def] at hu'
      induction hu' using Submodule.span_induction with
      | mem _ h =>
        rcases h with ⟨u₁, hu₁, u₂, hu₂, rfl⟩
        rw [mul_assoc]
        have hu₂v : u₂ * v ∈ lowerPower R A j := by
          rw [show j = (a - i) + (i + j - a) by omega]
          exact mul_mem_lowerPower (by omega) (by omega) hu₂ hv
        exact mul_mem_mulSubmodule hu₁ hu₂v
      | zero => rw [zero_mul]; exact zero_mem _
      | add w₁ w₂ _ _ ih₁ ih₂ => rw [add_mul]; exact add_mem ih₁ ih₂
      | smul r w _ ihw => rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ihw

/-- In an associative non-unital `R`-algebra `A`, lower powers multiply additively:
`A^i * A^j = A^{i + j}` for all `i, j ≥ 1`. -/
theorem mulSubmodule_lowerPower {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) :
    mulSubmodule R (lowerPower R A i) (lowerPower R A j) = lowerPower R A (i + j) := by
  refine le_antisymm ?_ (lowerPower_add_le_mulSubmodule R A (i + j) i j rfl hi hj)
  rw [mulSubmodule_le_iff]
  exact fun _ hx _ hy ↦ mul_mem_lowerPower hi hj hx hy

/-- In an associative non-unital `R`-algebra `A`, `A^{n + 1} = A^n * A` for `n ≥ 1`. -/
theorem lowerPower_succ_eq_mulSubmodule_top {n : ℕ} (hn : 1 ≤ n) :
    lowerPower R A (n + 1) = mulSubmodule R (lowerPower R A n) ⊤ := by
  rw [← lowerPower_one R A, mulSubmodule_lowerPower R A hn le_rfl]

/-- In an associative non-unital `R`-algebra `A`, right powers agree with lower powers for
`n ≥ 1`. -/
theorem rightPower_eq_lowerPower {n : ℕ} (hn : 1 ≤ n) :
    rightPower R A n = lowerPower R A n := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction m with
  | zero => simp
  | succ m ih =>
    have hm1 : 1 ≤ m + 1 := Nat.succ_le_succ (Nat.zero_le m)
    rw [rightPower_succ R A hm1, ih, lowerPower_succ_eq_mulSubmodule_top R A hm1]

/-- In an associative semigroup `A`, positive principal powers satisfy
`principalPow x (m + n) = principalPow x m * principalPow x n` for `1 ≤ m` and `1 ≤ n`. -/
theorem principalPow_add {A' : Type*} [Semigroup A'] (x : A') {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    principalPow x (m + n) = principalPow x m * principalPow x n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  clear hn
  induction k with
  | zero => rw [principalPow_one, principalPow_succ x hm]
  | succ k ih =>
    have hk : 1 ≤ k + 1 := Nat.succ_le_succ (Nat.zero_le k)
    have hmk : 1 ≤ m + (k + 1) := le_trans hm (Nat.le_add_right m (k + 1))
    rw [show m + (k + 1 + 1) = (m + (k + 1)) + 1 by omega, principalPow_succ x hmk, ih,
      principalPow_succ x hk, mul_assoc]

/-- In an associative non-unital `R`-algebra `A`, `principalPow x n ∈ lowerPower R A n` for
`n ≥ 1`. -/
theorem principalPow_mem_lowerPower (x : A) {n : ℕ} (hn : 1 ≤ n) :
    principalPow x n ∈ lowerPower R A n := by
  rw [← rightPower_eq_lowerPower R A hn]
  exact principalPow_mem_rightPower x hn

/-- If the descending chain of lower powers stabilizes at step `m ≥ 1` (`A^{m+1} = A^m`), then
all subsequent terms `A^k` (`k ≥ m`) equal `A^m`. -/
theorem lowerPower_eq_of_lowerPower_succ_eq {m : ℕ} (hm : 1 ≤ m)
    (hstab : lowerPower R A (m + 1) = lowerPower R A m) {k : ℕ} (hk : m ≤ k) :
    lowerPower R A k = lowerPower R A m := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero => simp
  | succ d ih =>
    rw [← add_assoc, lowerPower_succ_eq_mulSubmodule_top R A (by omega), ih,
      ← lowerPower_succ_eq_mulSubmodule_top R A hm, hstab]

omit [IsScalarTower R A A] [SMulCommClass R A A] in
/-- If a `NonUnitalSubalgebra R A` satisfies
`mulSubmodule R S.toSubmodule S.toSubmodule = S.toSubmodule`, then as an algebra in its own right
`S` satisfies `squareSubmodule R S = ⊤`. -/
theorem squareSubmodule_eq_top_of_mulSubmodule_self_eq (S : NonUnitalSubalgebra R A)
    (hS : mulSubmodule R S.toSubmodule S.toSubmodule = S.toSubmodule) :
    squareSubmodule R S = ⊤ := by
  rw [eq_top_iff]
  rintro ⟨x, hx⟩ -
  have hx' : x ∈ mulSubmodule R S.toSubmodule S.toSubmodule := by
    rw [hS]
    exact hx
  rw [mulSubmodule_def] at hx'
  have hmem : ∀ z : A, z ∈ Submodule.span R {w : A | ∃ a ∈ S.toSubmodule, ∃ b ∈ S.toSubmodule,
      w = a * b} → ∀ hz : z ∈ S, (⟨z, hz⟩ : S) ∈ squareSubmodule R S := by
    intro z hz
    induction hz using Submodule.span_induction with
    | mem w hw =>
      rcases hw with ⟨a, ha, b, hb, rfl⟩
      intro _
      exact mul_mem_squareSubmodule (⟨a, ha⟩ : S) (⟨b, hb⟩ : S)
    | zero => intro _; exact zero_mem _
    | add u v hu hv ihu ihv =>
      have huS : u ∈ S := by
        rw [← S.mem_toSubmodule, ← hS, mulSubmodule_def]
        exact hu
      have hvS : v ∈ S := by
        rw [← S.mem_toSubmodule, ← hS, mulSubmodule_def]
        exact hv
      intro _
      exact Submodule.add_mem _ (ihu huS) (ihv hvS)
    | smul r u hu ihu =>
      have huS : u ∈ S := by
        rw [← S.mem_toSubmodule, ← hS, mulSubmodule_def]
        exact hu
      intro _
      exact Submodule.smul_mem _ r (ihu huS)
  exact hmem x hx' hx

end AssocPowers

section UnitExistence

variable {R A : Type*} [CommRing R] [NonUnitalCommRing A] [Module R A]
  [IsScalarTower R A A] [SMulCommClass R A A]

private theorem exists_sum_mul_basis_of_mem_squareSubmodule {ι : Type*} [Fintype ι]
    (b : Module.Basis ι R A) {z : A} (hz : z ∈ squareSubmodule R A) :
    ∃ c : ι → A, z = ∑ j : ι, c j * b j := by
  classical
  rw [squareSubmodule_def, mulSubmodule_def] at hz
  induction hz using Submodule.span_induction with
  | mem _ h =>
    rcases h with ⟨x, _, y, _, rfl⟩
    refine ⟨fun j ↦ b.repr y j • x, ?_⟩
    have hy : y = ∑ j : ι, b.repr y j • b j := (b.sum_repr y).symm
    conv_lhs => rw [hy]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [mul_smul_comm, smul_mul_assoc]
  | zero => exact ⟨0, by simp⟩
  | add u v _ _ ihu ihv =>
    rcases ihu with ⟨cu, rfl⟩
    rcases ihv with ⟨cv, rfl⟩
    refine ⟨cu + cv, ?_⟩
    simp only [Pi.add_apply, add_mul, Finset.sum_add_distrib]
  | smul r u _ ihu =>
    rcases ihu with ⟨cu, rfl⟩
    refine ⟨r • cu, ?_⟩
    simp only [Pi.smul_apply, smul_mul_assoc, Finset.smul_sum]

/-- **Identity element in finitely generated free perfect commutative algebras**: if `A` is a
commutative associative `R`-algebra admitting a finite basis `b : Module.Basis ι R A` and
satisfying `A^2 = A` (`squareSubmodule R A = ⊤`), then `A` has a multiplicative identity element. -/
theorem exists_mul_identity_of_squareSubmodule_eq_top_of_basis {ι : Type*} [Finite ι]
    (b : Module.Basis ι R A) (hsq : squareSubmodule R A = ⊤) :
    ∃ e : A, ∀ x : A, e * x = x ∧ x * e = x := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  have hrow : ∀ i : ι, ∃ c : ι → A, b i = ∑ j : ι, c j * b j := fun i ↦
    exists_sum_mul_basis_of_mem_squareSubmodule b (hsq ▸ Submodule.mem_top)
  choose C hC using hrow
  let M : Matrix ι ι (Unitization R A) :=
    1 - Matrix.of fun i j ↦ (C i j : Unitization R A)
  let v : ι → Unitization R A := fun j ↦ (b j : Unitization R A)
  have hMv : Matrix.mulVec M v = 0 := by
    funext i
    simp only [M, v, Matrix.mulVec, dotProduct, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
      sub_mul, Finset.sum_sub_distrib, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq,
      Finset.mem_univ, ↓reduceIte, Pi.zero_apply]
    rw [sub_eq_zero]
    conv_lhs => rw [hC i]
    change Unitization.inrNonUnitalAlgHom R A (∑ j : ι, C i j * b j) =
      ∑ j : ι, Unitization.inrNonUnitalAlgHom R A (C i j) *
        Unitization.inrNonUnitalAlgHom R A (b j)
    rw [map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ map_mul (Unitization.inrNonUnitalAlgHom R A) _ _
  have hdet_mul : ∀ i : ι, M.det * v i = 0 := by
    intro i
    have h1 : M.det • v = 0 := by
      calc
        M.det • v = Matrix.mulVec (M.det • (1 : Matrix ι ι (Unitization R A))) v := by
          rw [Matrix.smul_mulVec, Matrix.one_mulVec]
        _ = Matrix.mulVec (M.adjugate * M) v := by rw [Matrix.adjugate_mul]
        _ = Matrix.mulVec M.adjugate (Matrix.mulVec M v) :=
          (Matrix.mulVec_mulVec v M.adjugate M).symm
        _ = 0 := by rw [hMv, Matrix.mulVec_zero]
    exact congrFun h1 i
  have hfst : M.det.fst = 1 := by
    have hmap : M.map (Unitization.fstHom R A).toRingHom = 1 := by
      ext i j
      by_cases hij : i = j
      · subst hij; simp [M]
      · simp [M, hij]
    calc
      M.det.fst = (Unitization.fstHom R A).toRingHom M.det := rfl
      _ = (M.map (Unitization.fstHom R A).toRingHom).det :=
        (Unitization.fstHom R A).toRingHom.map_det M
      _ = 1 := by rw [hmap, Matrix.det_one]
  let e : A := -M.det.snd
  have hdet_eq : M.det = Unitization.inl 1 - (e : Unitization R A) := by
    apply Unitization.ext
    · simp [hfst]
    · simp [e]
  have heb : ∀ i : ι, e * b i = b i := by
    intro i
    have h0 := hdet_mul i
    rw [hdet_eq, sub_mul, Unitization.inl_mul_inr, one_smul] at h0
    dsimp only [v] at h0
    rw [← Unitization.inr_mul R, ← Unitization.inr_sub R, ← Unitization.inr_zero R] at h0
    exact (sub_eq_zero.mp (Unitization.inr_injective h0)).symm
  refine ⟨e, fun x ↦ ?_⟩
  have hx : x = ∑ i : ι, b.repr x i • b i := (b.sum_repr x).symm
  have hex : e * x = x := by
    conv_lhs => rw [hx, Finset.mul_sum]
    conv_rhs => rw [hx]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_smul_comm, heb i]
  exact ⟨hex, mul_comm x e ▸ hex⟩

end UnitExistence

section FieldUnitExistence

/-- **Identity element in finite-dimensional perfect commutative algebras**: every
finite-dimensional commutative associative algebra `A` over a field `F` satisfying `A^2 = A`
has a multiplicative identity element. -/
theorem exists_mul_identity_of_squareSubmodule_eq_top {F A : Type*} [Field F] [NonUnitalCommRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] [Module.Finite F A]
    (hsq : squareSubmodule F A = ⊤) :
    ∃ e : A, ∀ x : A, e * x = x ∧ x * e = x :=
  exists_mul_identity_of_squareSubmodule_eq_top_of_basis (Module.finBasis F A) hsq

end FieldUnitExistence

section HAlgebra

/-- An `R`-algebra `A` is an *$H$-algebra* if every `R`-submodule closed under multiplication is
a two-sided ideal submodule of `A`. -/
def IsHAlgebra (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] : Prop :=
  ∀ H : Submodule R A, (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → IsTwoSidedIdealSubmodule R H

/-- Definitional unfolding of `NonAssocAlgebra.IsHAlgebra`. -/
theorem isHAlgebra_def (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    IsHAlgebra R A =
      (∀ H : Submodule R A, (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → IsTwoSidedIdealSubmodule R H) := rfl

/-- Characterization of `NonAssocAlgebra.IsHAlgebra`. -/
@[simp, grind =]
theorem isHAlgebra_iff (R A : Type*) [CommSemiring R] [NonUnitalNonAssocSemiring A] [Module R A] :
    IsHAlgebra R A ↔
      ∀ H : Submodule R A, (∀ x ∈ H, ∀ y ∈ H, x * y ∈ H) → IsTwoSidedIdealSubmodule R H := Iff.rfl

end HAlgebra

end NonAssocAlgebra

namespace LinearMap

section LieIdealRigidity

/-- Every non-unital Poisson bracket is a Lie bracket in the sense of `LinearMap.IsLieBracket`. -/
theorem IsNonUnitalPoissonBracket.isLieBracket {R P : Type*} [CommRing R] [NonUnitalCommRing P]
    [Module R P] {B : P →ₗ[R] P →ₗ[R] P} (hB : B.IsNonUnitalPoissonBracket) :
    B.IsLieBracket :=
  ⟨hB.apply_self, hB.jacobi⟩

/-- Over an arbitrary field `F`, any Lie algebra (`B.IsLieBracket`) in which every `1`-dimensional
subspace is a Lie ideal is abelian (`B = 0`). -/
theorem IsLieBracket.eq_zero_of_forall_span_singleton_ideal {F L : Type*} [Field F]
    [AddCommGroup L] [Module F L] {B : L →ₗ[F] L →ₗ[F] L} (hB : B.IsLieBracket)
    (hIdeal : ∀ x y : L, B x y ∈ Submodule.span F {y}) : ∀ x y : L, B x y = 0 := by
  intro x y
  by_cases hxy : ∃ a : F, a • x = y
  · rcases hxy with ⟨a, rfl⟩
    rw [map_smul, hB.1 x, smul_zero]
  · by_cases hyx : ∃ a : F, a • y = x
    · rcases hyx with ⟨a, rfl⟩
      rw [map_smul, LinearMap.smul_apply, hB.1 y, smul_zero]
    · have hmemy : B x y ∈ Submodule.span F {y} := hIdeal x y
      have hmemx : B x y ∈ Submodule.span F {x} := by
        rw [hB.skew y x]
        exact Submodule.neg_mem _ (hIdeal y x)
      rcases Submodule.mem_span_singleton.mp hmemy with ⟨b, hby⟩
      rcases Submodule.mem_span_singleton.mp hmemx with ⟨a, hax⟩
      by_cases ha : a = 0
      · rw [← hax, ha, zero_smul]
      · exfalso
        apply hyx
        refine ⟨a⁻¹ * b, ?_⟩
        calc
          (a⁻¹ * b) • y = a⁻¹ • (b • y) := mul_smul _ _ _
          _ = a⁻¹ • (a • x) := by rw [hby, ← hax]
          _ = x := inv_smul_smul₀ ha x

/-- **Derived inclusion (`[P, P] ≤ P^2`)**: every Dedekind Poisson algebra over an arbitrary
field `F` satisfies `B.derivedSubmodule ≤ NonAssocAlgebra.squareSubmodule F P`. -/
theorem IsDedekindPoisson.derivedSubmodule_le_squareSubmodule {F P : Type*} [Field F]
    [NonUnitalCommRing P] [Module F P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson) :
    B.derivedSubmodule ≤ NonAssocAlgebra.squareSubmodule F P := by
  let I : Submodule F P := NonAssocAlgebra.squareSubmodule F P
  have hI : B.IsNonUnitalPoissonIdeal I := hB.isNonUnitalPoissonIdeal_squareSubmodule
  let BQ := hB.quotient hI.toTwoSidedIdeal fun x y hy ↦
    hI.mem_toTwoSidedIdeal.mpr (hI.2 x y (hI.mem_toTwoSidedIdeal.mp hy))
  have hBQ : BQ.IsNonUnitalPoissonBracket := hB.isNonUnitalPoissonBracket_quotient _ _
  have hDQ : BQ.IsDedekindPoisson := hD.quotient hB I hI
  have hmul0 : ∀ p q : P ⧸ hI.toTwoSidedIdeal, p * q = 0 := by
    intro p q
    obtain ⟨x, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective hI.toTwoSidedIdeal p
    obtain ⟨y, rfl⟩ := TwoSidedIdeal.Quotient.mk_surjective hI.toTwoSidedIdeal q
    rw [← map_mul (TwoSidedIdeal.Quotient.mk hI.toTwoSidedIdeal),
      TwoSidedIdeal.Quotient.eq_zero_iff_mem, hI.mem_toTwoSidedIdeal]
    exact NonAssocAlgebra.mul_mem_squareSubmodule x y
  have hspan_ideal : ∀ p q : P ⧸ hI.toTwoSidedIdeal, BQ p q ∈ Submodule.span F {q} := by
    intro p q
    have hsub : BQ.IsNonUnitalPoissonSubalgebra (Submodule.span F {q}) := by
      refine ⟨fun u _ v _ ↦ ?_, fun u hu v hv ↦ ?_⟩
      · rw [hmul0]
        exact zero_mem _
      · rcases Submodule.mem_span_singleton.mp hu with ⟨a, rfl⟩
        rcases Submodule.mem_span_singleton.mp hv with ⟨b, rfl⟩
        simp [hBQ.apply_self]
    exact (hDQ _ hsub).2 p q (Submodule.subset_span (Set.mem_singleton q))
  have hBQ0 := hBQ.isLieBracket.eq_zero_of_forall_span_singleton_ideal hspan_ideal
  rw [derivedSubmodule_le_iff]
  intro x y
  have hx := hBQ0 (TwoSidedIdeal.Quotient.mk hI.toTwoSidedIdeal x)
    (TwoSidedIdeal.Quotient.mk hI.toTwoSidedIdeal y)
  change BQ (TwoSidedIdeal.Quotient.mk hI.toTwoSidedIdeal x)
    (TwoSidedIdeal.Quotient.mk hI.toTwoSidedIdeal y) = 0 at hx
  rw [IsNonUnitalPoissonBracket.quotient_mk_mk, TwoSidedIdeal.Quotient.eq_zero_iff_mem,
    hI.mem_toTwoSidedIdeal] at hx
  exact hx

/-- If `(P, B)` is a Dedekind Poisson algebra over a field `F` with `P^2 = 0`, then `[P, P] = 0`. -/
theorem IsDedekindPoisson.derivedSubmodule_eq_bot_of_squareSubmodule_eq_bot {F P : Type*} [Field F]
    [NonUnitalCommRing P] [Module F P] [SMulCommClass F P P]
    {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) (hD : B.IsDedekindPoisson)
    (hsq : NonAssocAlgebra.squareSubmodule F P = ⊥) :
    B.derivedSubmodule = ⊥ :=
  le_bot_iff.mp ((hD.derivedSubmodule_le_squareSubmodule hB).trans (le_of_eq hsq))

end LieIdealRigidity

section OutcaltBridge

variable {R P : Type*} [CommRing R] [NonUnitalCommRing P] [Module R P]
  [IsScalarTower R P P] [SMulCommClass R P P]

/-- Right-nested powers of `x` in `(P, *)` (`LinearMap.BilinAlg (LinearMap.mul R P + B)`) coincide
with the associative powers `NonAssocAlgebra.principalPow x (k + 1)`. -/
theorem IsNonUnitalPoissonBracket.rightMulPow_toBilinAlg_add {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (x : P) (k : ℕ) :
    rightMulPow (toBilinAlg (LinearMap.mul R P + B) x) k =
      toBilinAlg (LinearMap.mul R P + B) (NonAssocAlgebra.principalPow x (k + 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [rightMulPow_succ, ih, ← toBilinAlg_mul, LinearMap.add_apply, LinearMap.add_apply,
      LinearMap.mul_apply',
      mul_comm x (NonAssocAlgebra.principalPow x (k + 1)),
      ← NonAssocAlgebra.principalPow_succ x (Nat.succ_le_succ (Nat.zero_le k)),
      hB.skew x _, hB.apply_principalPow_self_left x (Nat.succ_le_succ (Nat.zero_le k)),
      neg_zero, add_zero]

/-- For any non-unital Poisson `R`-algebra `(P, B)`, the combined algebra
`LinearMap.BilinAlg (LinearMap.mul R P + B)` with product `x * y = x y + B x y` is
power-associative. -/
theorem IsNonUnitalPoissonBracket.isPowerAssociative_bilinAlg_add {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    IsPowerAssociative (BilinAlg (LinearMap.mul R P + B)) := by
  refine ⟨fun u a b ↦ ?_⟩
  let x : P := ofBilinAlg (LinearMap.mul R P + B) u
  have hu : u = toBilinAlg (LinearMap.mul R P + B) x := (toBilinAlg_ofBilinAlg u).symm
  rw [hu, hB.rightMulPow_toBilinAlg_add x a, hB.rightMulPow_toBilinAlg_add x b,
    hB.rightMulPow_toBilinAlg_add x (a + b + 1), ← toBilinAlg_mul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.mul_apply']
  have hmul : NonAssocAlgebra.principalPow x (a + 1) * NonAssocAlgebra.principalPow x (b + 1) =
      NonAssocAlgebra.principalPow x (a + b + 1 + 1) := by
    rw [← NonAssocAlgebra.principalPow_add x (Nat.succ_le_succ (Nat.zero_le a))
      (Nat.succ_le_succ (Nat.zero_le b))]
    exact congrArg (NonAssocAlgebra.principalPow x) (by omega)
  rw [hmul, hB.apply_principalPow_principalPow x (Nat.succ_le_succ (Nat.zero_le a))
    (Nat.succ_le_succ (Nat.zero_le b)), add_zero]

section InvertibleTwo

variable [Invertible (2 : R)]

private lemma mul_recover_from_add (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsNonUnitalPoissonBracket)
    (x y : P) :
    x * y = ⅟(2 : R) • ((LinearMap.mul R P + B) x y + (LinearMap.mul R P + B) y x) := by
  simp only [LinearMap.add_apply, LinearMap.mul_apply']
  rw [mul_comm y x, hB.skew y x]
  have h2 : (x * y + B x y) + (x * y + -B x y) = (2 : R) • (x * y) := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul, two_nsmul]
    abel
  rw [h2, invOf_smul_smul]

private lemma bracket_recover_from_add (B : P →ₗ[R] P →ₗ[R] P) (hB : B.IsNonUnitalPoissonBracket)
    (x y : P) :
    B x y = ⅟(2 : R) • ((LinearMap.mul R P + B) x y - (LinearMap.mul R P + B) y x) := by
  simp only [LinearMap.add_apply, LinearMap.mul_apply']
  rw [mul_comm y x, hB.skew y x]
  have h2 : (x * y + B x y) - (x * y + -B x y) = (2 : R) • B x y := by
    rw [← Nat.cast_ofNat (n := 2) (R := R), Nat.cast_smul_eq_nsmul, two_nsmul]
    abel
  rw [h2, invOf_smul_smul]

/-- When `2` is invertible in `R`, a submodule `H : Submodule R P` is a non-unital Poisson
subalgebra iff its image in `BilinAlg (LinearMap.mul R P + B)` is closed under `*`. -/
theorem isNonUnitalPoissonSubalgebra_iff_bilinAlg_add_closed {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (H : Submodule R P) :
    B.IsNonUnitalPoissonSubalgebra H ↔
      ∀ u ∈ H.map (toBilinAlg (LinearMap.mul R P + B)).toLinearMap,
        ∀ v ∈ H.map (toBilinAlg (LinearMap.mul R P + B)).toLinearMap,
          u * v ∈ H.map (toBilinAlg (LinearMap.mul R P + B)).toLinearMap := by
  let e := toBilinAlg (LinearMap.mul R P + B)
  constructor
  · intro hH _ hu _ hv
    rcases Submodule.mem_map.mp hu with ⟨x, hx, rfl⟩
    rcases Submodule.mem_map.mp hv with ⟨y, hy, rfl⟩
    refine Submodule.mem_map.mpr ⟨x * y + B x y, H.add_mem (hH.1 x hx y hy) (hH.2 x hx y hy), ?_⟩
    rfl
  · intro hC
    refine ⟨fun x hx y hy ↦ ?_, fun x hx y hy ↦ ?_⟩
    · have hxy : e (x * y + B x y) ∈ H.map e.toLinearMap :=
        hC (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
      have hyx : e (y * x + B y x) ∈ H.map e.toLinearMap :=
        hC (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩) (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Submodule.mem_map.mp hxy with ⟨u, hu, hu_eq⟩
      rcases Submodule.mem_map.mp hyx with ⟨v, hv, hv_eq⟩
      have hu' : x * y + B x y ∈ H := e.injective hu_eq ▸ hu
      have hv' : y * x + B y x ∈ H := e.injective hv_eq ▸ hv
      rw [mul_recover_from_add B hB x y]
      exact H.smul_mem _ (H.add_mem hu' hv')
    · have hxy : e (x * y + B x y) ∈ H.map e.toLinearMap :=
        hC (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩) (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
      have hyx : e (y * x + B y x) ∈ H.map e.toLinearMap :=
        hC (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩) (e x) (Submodule.mem_map.mpr ⟨x, hx, rfl⟩)
      rcases Submodule.mem_map.mp hxy with ⟨u, hu, hu_eq⟩
      rcases Submodule.mem_map.mp hyx with ⟨v, hv, hv_eq⟩
      have hu' : x * y + B x y ∈ H := e.injective hu_eq ▸ hu
      have hv' : y * x + B y x ∈ H := e.injective hv_eq ▸ hv
      rw [bracket_recover_from_add B hB x y]
      exact H.smul_mem _ (H.sub_mem hu' hv')

/-- When `2` is invertible in `R`, a submodule `I : Submodule R P` is a non-unital Poisson ideal
iff its image in `BilinAlg (LinearMap.mul R P + B)` is a two-sided ideal submodule. -/
theorem isNonUnitalPoissonIdeal_iff_bilinAlg_add_ideal {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) (I : Submodule R P) :
    B.IsNonUnitalPoissonIdeal I ↔
      NonAssocAlgebra.IsTwoSidedIdealSubmodule R
        (I.map (toBilinAlg (LinearMap.mul R P + B)).toLinearMap) := by
  let e := toBilinAlg (LinearMap.mul R P + B)
  constructor
  · intro hI
    refine ⟨fun a _ hu ↦ ?_, fun _ hu b ↦ ?_⟩
    · rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
      let x := ofBilinAlg (LinearMap.mul R P + B) a
      refine Submodule.mem_map.mpr ⟨x * y + B x y, I.add_mem (hI.1 x y hy) (hI.2 x y hy), ?_⟩
      have ha : a = e x := (toBilinAlg_ofBilinAlg a).symm
      rw [ha]
      rfl
    · rcases Submodule.mem_map.mp hu with ⟨y, hy, rfl⟩
      let x := ofBilinAlg (LinearMap.mul R P + B) b
      have hByx : B y x ∈ I := by
        rw [← neg_neg (B y x), ← hB.skew x y]
        exact I.neg_mem (hI.2 x y hy)
      refine Submodule.mem_map.mpr
        ⟨y * x + B y x, I.add_mem (mul_comm x y ▸ hI.1 x y hy) hByx, ?_⟩
      have hb : b = e x := (toBilinAlg_ofBilinAlg b).symm
      rw [hb]
      rfl
  · intro hId
    refine ⟨fun x y hy ↦ ?_, fun x y hy ↦ ?_⟩
    · have hxy : e (x * y + B x y) ∈ I.map e.toLinearMap :=
        hId.1 (e x) (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
      have hyx : e (y * x + B y x) ∈ I.map e.toLinearMap :=
        hId.2 (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩) (e x)
      rcases Submodule.mem_map.mp hxy with ⟨u, hu, hu_eq⟩
      rcases Submodule.mem_map.mp hyx with ⟨v, hv, hv_eq⟩
      have hu' : x * y + B x y ∈ I := e.injective hu_eq ▸ hu
      have hv' : y * x + B y x ∈ I := e.injective hv_eq ▸ hv
      rw [mul_recover_from_add B hB x y]
      exact I.smul_mem _ (I.add_mem hu' hv')
    · have hxy : e (x * y + B x y) ∈ I.map e.toLinearMap :=
        hId.1 (e x) (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩)
      have hyx : e (y * x + B y x) ∈ I.map e.toLinearMap :=
        hId.2 (e y) (Submodule.mem_map.mpr ⟨y, hy, rfl⟩) (e x)
      rcases Submodule.mem_map.mp hxy with ⟨u, hu, hu_eq⟩
      rcases Submodule.mem_map.mp hyx with ⟨v, hv, hv_eq⟩
      have hu' : x * y + B x y ∈ I := e.injective hu_eq ▸ hu
      have hv' : y * x + B y x ∈ I := e.injective hv_eq ▸ hv
      rw [bracket_recover_from_add B hB x y]
      exact I.smul_mem _ (I.sub_mem hu' hv')

/-- **Outcalt bridge** (when `2` is invertible in `R`): `(P, B)` is a Dedekind Poisson algebra
iff `LinearMap.BilinAlg (LinearMap.mul R P + B)` is an `H`-algebra. -/
theorem isDedekindPoisson_iff_isHAlgebra_bilinAlg_add {B : P →ₗ[R] P →ₗ[R] P}
    (hB : B.IsNonUnitalPoissonBracket) :
    B.IsDedekindPoisson ↔ NonAssocAlgebra.IsHAlgebra R (BilinAlg (LinearMap.mul R P + B)) := by
  let e := toBilinAlg (LinearMap.mul R P + B)
  have hmap_comap : ∀ K : Submodule R (BilinAlg (LinearMap.mul R P + B)),
      (K.comap e.toLinearMap).map e.toLinearMap = K := fun K ↦
    Submodule.map_comap_eq_of_surjective e.surjective K
  constructor
  · intro hD K hK
    have hK' : ∀ u ∈ (K.comap e.toLinearMap).map e.toLinearMap,
        ∀ v ∈ (K.comap e.toLinearMap).map e.toLinearMap,
          u * v ∈ (K.comap e.toLinearMap).map e.toLinearMap := by
      simpa only [hmap_comap K] using hK
    have hsub := (isNonUnitalPoissonSubalgebra_iff_bilinAlg_add_closed hB _).mpr hK'
    have hid := (isNonUnitalPoissonIdeal_iff_bilinAlg_add_ideal hB _).mp (hD _ hsub)
    change NonAssocAlgebra.IsTwoSidedIdealSubmodule R
      ((K.comap e.toLinearMap).map e.toLinearMap) at hid
    rwa [hmap_comap K] at hid
  · intro hH H hsub
    have hclosed := (isNonUnitalPoissonSubalgebra_iff_bilinAlg_add_closed hB H).mp hsub
    exact (isNonUnitalPoissonIdeal_iff_bilinAlg_add_ideal hB H).mpr (hH _ hclosed)

end InvertibleTwo

end OutcaltBridge

section FieldOutcaltBridge

/-- Field specialization of the Outcalt bridge: over any field `F` with `(2 : F) ≠ 0`, a Poisson
algebra `(P, B)` is Dedekind iff `BilinAlg (LinearMap.mul F P + B)` is an `H`-algebra. -/
theorem isDedekindPoisson_iff_isHAlgebra_bilinAlg_add_of_two_ne_zero {F P : Type*} [Field F]
    [NonUnitalCommRing P] [Module F P] [IsScalarTower F P P] [SMulCommClass F P P]
    (h2 : (2 : F) ≠ 0) {B : P →ₗ[F] P →ₗ[F] P} (hB : B.IsNonUnitalPoissonBracket) :
    B.IsDedekindPoisson ↔ NonAssocAlgebra.IsHAlgebra F (BilinAlg (LinearMap.mul F P + B)) := by
  let inv2 : Invertible (2 : F) := invertibleOfNonzero h2
  exact isDedekindPoisson_iff_isHAlgebra_bilinAlg_add hB

end FieldOutcaltBridge

end LinearMap

end
