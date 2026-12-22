module

public import PaperLib.Algebra.NonAssoc.Series
public import PaperLib.Algebra.PolynomialIdentity.NonUnital
public import PaperLib.AlgebraicGeometry.Motives.NagataHigman
public import Mathlib.Algebra.Algebra.Unitization
public import Mathlib.Analysis.Normed.Ring.Basic

import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas

/-!
# Grabiner's Nilpotency Theorem for Banach Nil Algebras

This module proves Grabiner's theorem (1969): every principal-nil Banach algebra over a
characteristic-zero nontrivially normed field $F$ (in particular, over $\mathbb{R}$ or
$\mathbb{C}$) is nilpotent, together with non-degenerate and sharpness witnesses:

1. **Uniform nilindex to global nilpotence
   (`NonAssocAlgebra.isNilpotent_of_forall_principalPow_eq_zero`)**:
   if every element of an associative algebra `A` over a characteristic-zero field `F` satisfies
   `principalPow x n = 0` for a uniform `n ≥ 1`, then every `(2 ^ n - 1)`-fold product in `A`
   vanishes via `Unitization F A` and `TwoSidedIdeal.list_prod_eq_zero_of_pow_eq_zero`, so
   `NonAssocAlgebra.IsNilpotent F A` holds.
2. **Baire-category uniform bound and Grabiner's theorem**:
   applying the Baire category theorem (`BaireSpace A`) to the closed sets
   `{x | principalPow x (k + 1) = 0}` yields a ball of uniform nilindex `n`, and a Vandermonde
   scalar-interpolation argument in `Unitization F A` transfers `x^n = 0` to every `y ∈ A`.
3. **Non-degenerate and sharpness witnesses**:
   - `StrictUpper3Real`: a nontrivial noncommutative nil Banach `ℝ`-algebra that is nilpotent of
     index `3`.
   - `StrictUpperDirectSumReal`: a nontrivial noncommutative nil normed `ℝ`-algebra that is not
     nilpotent, witnessing that `CompleteSpace A` cannot be dropped from Grabiner's theorem.
   - `ℝ`: a complete normed `ℝ`-algebra witnessing that the nil hypothesis is essential.

## Main declarations

- `NonAssocAlgebra.inr_pow_eq_zero_of_principalPow_eq_zero`,
  `NonAssocAlgebra.isNilpotent_of_forall_principalPow_eq_zero`,
  `NonAssocAlgebra.forall_lift_ofFin_eq_zero_of_forall_principalPow_eq_zero`
- `NonAssocAlgebra.exists_principalPow_eq_zero_of_isPrincipalNil`,
  `NonAssocAlgebra.IsPrincipalNil.isNilpotent_of_complete`,
  `NonAssocAlgebra.IsPrincipalNil.exists_lift_ofFin_eq_zero_of_complete`
- `NonAssocAlgebra.StrictUpperMat`, `NonAssocAlgebra.StrictUpper3Real`,
  `NonAssocAlgebra.isPrincipalNil_strictUpper3Real`,
  `NonAssocAlgebra.isNilpotent_strictUpper3Real`,
  `NonAssocAlgebra.StrictUpperDirectSumReal`,
  `NonAssocAlgebra.isPrincipalNil_strictUpperDirectSumReal`,
  `NonAssocAlgebra.not_isNilpotent_strictUpperDirectSumReal`,
  `NonAssocAlgebra.not_completeSpace_strictUpperDirectSumReal`,
  `NonAssocAlgebra.not_isNilpotent_real`

## References

* Leandro Cioletti, José Antônio Freitas, Dimas José Gonçalves, *Multihomogeneous Normed
  Algebras and Polynomial Identities*, arXiv:1304.2451 (2013) (source licensed under CC BY 3.0).
-/

public section

open scoped Topology

namespace NonAssocAlgebra

/-! ### 1. Unitization powers, Vandermonde expansion, and Nagata–Higman bridge -/

section AlgebraicBridge

private lemma inr_principalPow {F A : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (x : A) :
    ∀ n : ℕ, 1 ≤ n → ((principalPow x n : A) : Unitization F A) = (x : Unitization F A) ^ n
  | 0, hn => absurd hn (Nat.not_succ_le_zero 0)
  | 1, _ => by simp [principalPow_one]
  | n + 2, _ => by
    rw [principalPow_succ x (Nat.succ_pos n), Unitization.inr_mul,
      inr_principalPow x (n + 1) (Nat.succ_pos n), ← pow_succ]

private lemma prod_list_inr {F A X : Type*} [CommRing F] [NonUnitalRing A] [Module F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (v : X → A) :
    ∀ {n : ℕ} (hn : 0 < n) (u : Fin n → X),
      ((FreeSemigroup.lift v (FreeSemigroup.ofFin hn u) : A) : Unitization F A) =
        (List.ofFn fun i : Fin n ↦ (v (u i) : Unitization F A)).prod
  | 0, hn, _ => absurd hn (Nat.not_lt_zero 0)
  | 1, _, u => by simp [FreeSemigroup.ofFin_one]
  | n + 2, _, u => by
    rw [FreeSemigroup.lift_ofFin_succ v (Nat.succ_pos n) u, Unitization.inr_mul, List.ofFn_succ,
      List.prod_cons, prod_list_inr v (Nat.succ_pos n) (u ∘ Fin.succ)]
    rfl

private noncomputable def linPowCoeff {R : Type*} [Ring R] (a b : R) : ℕ → ℕ → R
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | m + 1, 0 => linPowCoeff a b m 0 * a
  | m + 1, k + 1 => linPowCoeff a b m (k + 1) * a + linPowCoeff a b m k * b

private lemma linPowCoeff_eq_zero_of_lt {R : Type*} [Ring R] (a b : R) :
    ∀ {m k : ℕ}, m < k → linPowCoeff a b m k = 0
  | 0, _ + 1, _ => rfl
  | m + 1, k + 1, hlt => by
    have h1 : m < k + 1 := Nat.lt_trans (Nat.lt_succ_self m) hlt
    have h2 : m < k := Nat.succ_lt_succ_iff.mp hlt
    rw [linPowCoeff, linPowCoeff_eq_zero_of_lt a b h1, linPowCoeff_eq_zero_of_lt a b h2,
      zero_mul, zero_mul, add_zero]

private lemma linPowCoeff_self {R : Type*} [Ring R] (a b : R) :
    ∀ m : ℕ, linPowCoeff a b m m = b ^ m
  | 0 => by simp [linPowCoeff]
  | m + 1 => by
    rw [linPowCoeff, linPowCoeff_eq_zero_of_lt a b (Nat.lt_succ_self m), zero_mul, zero_add,
      linPowCoeff_self a b m, pow_succ]

private lemma add_smul_pow_eq_sum {F R : Type*} [CommRing F] [Ring R] [Algebra F R]
    (a b : R) (t : F) :
    ∀ m : ℕ,
      (a + t • b) ^ m = ∑ k ∈ Finset.range (m + 1), (t ^ k) • linPowCoeff a b m k
  | 0 => by simp [linPowCoeff]
  | m + 1 => by
    rw [pow_succ, add_smul_pow_eq_sum a b t m, mul_add, Finset.sum_mul, Finset.sum_mul,
      Finset.sum_range_succ' _ (m + 1)]
    simp only [linPowCoeff, pow_zero, one_smul]
    have h1 : (∑ k ∈ Finset.range (m + 1), (t ^ k) • linPowCoeff a b m k * a) =
        linPowCoeff a b m 0 * a +
          ∑ k ∈ Finset.range (m + 1),
            (t ^ (k + 1)) • (linPowCoeff a b m (k + 1) * a) := by
      rw [Finset.sum_range_succ' _ m, pow_zero, one_smul, Finset.sum_range_succ _ m,
        linPowCoeff_eq_zero_of_lt a b (Nat.lt_succ_self m), zero_mul, smul_zero, add_zero,
        add_comm]
      exact congrArg (linPowCoeff a b m 0 * a + ·)
        (Finset.sum_congr rfl fun k _ ↦ smul_mul_assoc _ _ _)
    have h2 : (∑ k ∈ Finset.range (m + 1), (t ^ k) • linPowCoeff a b m k * (t • b)) =
        ∑ k ∈ Finset.range (m + 1), (t ^ (k + 1)) • (linPowCoeff a b m k * b) :=
      Finset.sum_congr rfl fun k _ ↦ by
        rw [mul_smul_comm, smul_mul_assoc, smul_smul, mul_comm t, ← pow_succ]
    rw [h1, h2]
    simp_rw [smul_add, Finset.sum_add_distrib]
    abel

private lemma eq_zero_of_vandermonde_sum_eq_zero {F R : Type*} [Field F] [Ring R] [Module F R]
    {n : ℕ} {t : Fin n → F} (ht : Function.Injective t) (c : Fin n → R)
    (hsum : ∀ i : Fin n, ∑ j : Fin n, (t i ^ (j : ℕ)) • c j = 0) :
    ∀ j : Fin n, c j = 0 := by
  classical
  let M : Matrix (Fin n) (Fin n) F := Matrix.vandermonde t
  have hdet : IsUnit M.det := isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr ht)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M hdet
  intro k
  have h0 : ∑ i : Fin n, M⁻¹ k i • (∑ j : Fin n, M i j • c j) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      have hi : (∑ j : Fin n, M i j • c j) = 0 := by
        simpa [M, Matrix.vandermonde_apply] using hsum i
      rw [hi, smul_zero]
  calc
    c k = ∑ j : Fin n, (1 : Matrix (Fin n) (Fin n) F) k j • c j := by
      simp [Matrix.one_apply]
    _ = ∑ j : Fin n, (M⁻¹ * M) k j • c j := by rw [hinv]
    _ = ∑ j : Fin n, (∑ i : Fin n, M⁻¹ k i * M i j) • c j := by
      refine Finset.sum_congr rfl fun j _ ↦ by rw [Matrix.mul_apply]
    _ = ∑ i : Fin n, M⁻¹ k i • (∑ j : Fin n, M i j • c j) := by
      simp_rw [Finset.sum_smul, mul_smul, Finset.smul_sum]
      exact Finset.sum_comm
    _ = 0 := h0

private def wordProdSubmodule (F A : Type*) [CommRing F] [NonUnitalRing A] [Module F A]
    (k : ℕ) (hk : 1 ≤ k) : Submodule F A :=
  Submodule.span F {z : A | ∃ v : Fin k → A, FreeSemigroup.lift v (FreeSemigroup.ofFin hk id) = z}

private lemma lift_map {X Y S : Type*} [Semigroup S] (g : Y → S) (f : X → Y)
    (w : FreeSemigroup X) :
    FreeSemigroup.lift g (FreeSemigroup.map f w) = FreeSemigroup.lift (g ∘ f) w := by
  induction w using FreeSemigroup.recOnMul with
  | ih1 x => rfl
  | ih2 x u _ ih => simp [ih]

private lemma lift_ofFin_snoc {A : Type*} [NonUnitalRing A] {k : ℕ} (hk : 1 ≤ k)
    (v : Fin k → A) (y : A) :
    FreeSemigroup.lift (Fin.snoc v y) (FreeSemigroup.ofFin (Nat.succ_pos k) id) =
      FreeSemigroup.lift v (FreeSemigroup.ofFin hk id) * y := by
  have heq : (FreeSemigroup.ofFin (Nat.succ_pos k) id : FreeSemigroup (Fin (k + 1))) =
      FreeSemigroup.map Fin.castSucc (FreeSemigroup.ofFin hk id) *
        FreeSemigroup.of (Fin.last k) := by
    apply FreeSemigroup.toFreeMonoid_injective
    rw [map_mul, FreeSemigroup.map_ofFin, FreeSemigroup.toFreeMonoid_ofFin,
      FreeSemigroup.toFreeMonoid_ofFin, FreeSemigroup.toFreeMonoid_of,
      ← FreeMonoid.ofList_singleton, ← FreeMonoid.ofList_append]
    congr 1
    rw [List.ofFn_succ_last]
    rfl
  rw [heq, map_mul, lift_map, FreeSemigroup.lift_of]
  have hcomp : Fin.snoc v y ∘ (Fin.castSucc : Fin k → Fin (k + 1)) = v := funext fun i ↦ by
    simp
  rw [hcomp, Fin.snoc_last]

private lemma rightPower_le_wordProdSubmodule {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] :
    ∀ {k : ℕ} (hk : 1 ≤ k), rightPower F A k ≤ wordProdSubmodule F A k hk
  | 0, hk => absurd hk (Nat.not_succ_le_zero 0)
  | 1, hk => by
    rw [rightPower_one, top_le_iff, eq_top_iff]
    intro x _
    exact Submodule.subset_span ⟨fun _ ↦ x, by simp [FreeSemigroup.ofFin_one]⟩
  | k + 2, hk => by
    have hk1 : 1 ≤ k + 1 := Nat.succ_pos k
    have ih := rightPower_le_wordProdSubmodule (F := F) (A := A) hk1
    rw [rightPower_succ F A hk1, mulSubmodule_le_iff]
    intro x hx y _
    have hx' : x ∈ wordProdSubmodule F A (k + 1) hk1 := ih hx
    refine Submodule.span_induction
      (p := fun a _ ↦ a * y ∈ wordProdSubmodule F A (k + 2) hk)
      ?_ (by simp) ?_ ?_ hx'
    · rintro _ ⟨v, rfl⟩
      exact Submodule.subset_span ⟨Fin.snoc v y, lift_ofFin_snoc hk1 v y⟩
    · intro a b _ _ ha hb; rw [add_mul]; exact Submodule.add_mem _ ha hb
    · intro r a _ ha; rw [smul_mul_assoc]; exact Submodule.smul_mem _ r ha

/-- Characterization of augmentation-ideal powers in `Unitization F A`: if `principalPow x n = 0`
for all `x : A` (`1 ≤ n`), then `x ^ n = 0` for every `x` in `ker (Unitization.fstHom F A)`. -/
theorem inr_pow_eq_zero_of_principalPow_eq_zero {F A : Type*} [CommRing F] [NonUnitalRing A]
    [Module F A] [IsScalarTower F A A] [SMulCommClass F A A] {n : ℕ} (hn : 1 ≤ n)
    (hpow : ∀ x : A, principalPow x n = 0) {x : Unitization F A}
    (hx : x ∈ TwoSidedIdeal.ker (Unitization.fstHom F A)) : x ^ n = 0 := by
  have hfst : x.fst = 0 := (TwoSidedIdeal.mem_ker _).mp hx
  have hxeq : x = (x.snd : Unitization F A) := by
    apply Unitization.ext <;> simp [hfst]
  rw [hxeq, ← inr_principalPow x.snd n hn, hpow x.snd, Unitization.inr_zero]

/-- If every element of an associative `F`-algebra `A` over a characteristic-zero field `F`
satisfies `principalPow x n = 0` (`1 ≤ n`), then every `(2 ^ n - 1)`-fold product in `A`
vanishes. -/
theorem forall_lift_ofFin_eq_zero_of_forall_principalPow_eq_zero {F A : Type*} [Field F]
    [CharZero F] [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hn : 1 ≤ n) (hpow : ∀ x : A, principalPow x n = 0) :
    ∀ v : Fin (2 ^ n - 1) → A,
      FreeSemigroup.lift v
        (FreeSemigroup.ofFin (Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))) id) = 0 := by
  let _ : Algebra ℚ (Unitization F A) :=
    RingHom.toAlgebra' ((algebraMap F (Unitization F A)).comp (algebraMap ℚ F)) fun q x ↦ by
      simp only [RingHom.comp_apply]
      exact Algebra.commutes (algebraMap ℚ F q) x
  let J : TwoSidedIdeal (Unitization F A) := TwoSidedIdeal.ker (Unitization.fstHom F A)
  have hJ : ∀ x ∈ J, x ^ n = 0 := fun _ hx ↦ inr_pow_eq_zero_of_principalPow_eq_zero hn hpow hx
  have hN : 0 < 2 ^ n - 1 := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  intro v
  apply Unitization.inr_injective (R := F)
  rw [prod_list_inr v hN id, Unitization.inr_zero]
  refine TwoSidedIdeal.list_prod_eq_zero_of_pow_eq_zero hn hJ (fun y hy ↦ ?_) (by simp)
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hy
  rw [TwoSidedIdeal.mem_ker, Unitization.fstHom_apply, Unitization.fst_inr]

/-- **Uniform nilindex implies nilpotence** (Nagata–Higman bridge): if `A` is an associative
algebra over a characteristic-zero field `F` and `principalPow x n = 0` for all `x : A` for some
uniform `1 ≤ n`, then `NonAssocAlgebra.IsNilpotent F A`. -/
theorem isNilpotent_of_forall_principalPow_eq_zero {F A : Type*} [Field F] [CharZero F]
    [NonUnitalRing A] [Module F A] [IsScalarTower F A A] [SMulCommClass F A A]
    {n : ℕ} (hn : 1 ≤ n) (hpow : ∀ x : A, principalPow x n = 0) :
    IsNilpotent F A := by
  let N := 2 ^ n - 1
  have hN : 1 ≤ N := Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega))
  have hprod := forall_lift_ofFin_eq_zero_of_forall_principalPow_eq_zero (F := F) (A := A) hn hpow
  have hbot : rightPower F A N = ⊥ := by
    rw [eq_bot_iff]
    refine (rightPower_le_wordProdSubmodule (F := F) (A := A) hN).trans ?_
    change Submodule.span F _ ≤ ⊥
    rw [Submodule.span_le]
    rintro _ ⟨v, rfl⟩
    simp [hprod v]
  refine ⟨N, hN, ?_⟩
  rw [lowerPower_eq_rightPower_of_assoc F hN, hbot]

end AlgebraicBridge

/-! ### 2. Baire category uniform bound and Grabiner's theorem -/

section Grabiner

private lemma continuous_principalPow {A : Type*} [TopologicalSpace A] [Mul A]
    [ContinuousMul A] : ∀ k : ℕ, Continuous fun x : A ↦ principalPow x k
  | 0 => continuous_id
  | 1 => continuous_id
  | k + 2 => (continuous_principalPow (k + 1)).mul continuous_id

/-- **Grabiner's uniform-nilindex lemma**: in any complete non-unital normed algebra `A` over a
nontrivially normed field `F` that is principal-nil (`IsPrincipalNil A`), there exists a uniform
exponent `n ≥ 1` such that `principalPow x n = 0` for every `x : A`. -/
theorem exists_principalPow_eq_zero_of_isPrincipalNil {F A : Type*} [NontriviallyNormedField F]
    [NonUnitalNormedRing A] [CompleteSpace A] [NormedSpace F A] [IsScalarTower F A A]
    [SMulCommClass F A A] (hnil : IsPrincipalNil A) :
    ∃ n ≥ 1, ∀ x : A, principalPow x n = 0 := by
  have : BaireSpace A := BaireSpace.of_completelyPseudoMetrizable
  let S : ℕ → Set A := fun k ↦ {x : A | principalPow x (k + 1) = 0}
  have hclosed : ∀ k : ℕ, IsClosed (S k) := fun k ↦
    isClosed_eq (continuous_principalPow (k + 1)) continuous_const
  have huniv : (⋃ k : ℕ, S k) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S]
    obtain ⟨m, hm, hmx⟩ := hnil x
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    exact ⟨k, hmx⟩
  have hnonempty : ∃ k : ℕ, (interior (S k)).Nonempty := by
    by_contra hnone
    push Not at hnone
    have hnowhere : ∀ k : ℕ, IsNowhereDense (S k) := fun k ↦ by
      rw [IsNowhereDense, (hclosed k).closure_eq]
      exact hnone k
    have hempty := (baireSpace_iff_interior_iUnion_eq_empty.mp inferInstance) S hclosed hnowhere
    rw [huniv, interior_univ] at hempty
    exact Set.univ_nonempty.ne_empty hempty
  obtain ⟨k₀, x₀, hx₀⟩ := hnonempty
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp isOpen_interior x₀ hx₀
  let n := k₀ + 1
  have hn : 1 ≤ n := Nat.succ_pos k₀
  have hball_nil : ∀ x ∈ Metric.ball x₀ r, principalPow x n = 0 := fun x hx ↦
    interior_subset (hr_ball hx)
  refine ⟨n, hn, fun y ↦ ?_⟩
  by_cases hy : y = 0
  · subst hy
    change principalPow 0 (k₀ + 1) = 0
    clear hn hball_nil
    induction k₀ with
    | zero => rfl
    | succ k _ => rw [principalPow_succ 0 (Nat.succ_pos k), mul_zero]
  · obtain ⟨c, hc_pos, hc_lt⟩ := NormedField.exists_norm_lt_one F
    have htend : Filter.Tendsto (fun m : ℕ ↦ ‖c‖ ^ m * ‖y‖) Filter.atTop (𝓝 (0 * ‖y‖)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_pos.le hc_lt).mul_const ‖y‖
    rw [zero_mul] at htend
    obtain ⟨m₀, hm₀⟩ := Filter.eventually_atTop.mp (htend (Iio_mem_nhds hr_pos))
    have hm₀_lt : ‖c‖ ^ m₀ * ‖y‖ < r := hm₀ m₀ le_rfl
    let t : Fin (n + 1) → F := fun i ↦ c ^ (m₀ + (i : ℕ))
    have ht_inj : Function.Injective t := by
      have hc0 : c ≠ 0 := norm_pos_iff.mp hc_pos
      have hpow_inj : ∀ {a b : ℕ}, a < b → c ^ (m₀ + a) ≠ c ^ (m₀ + b) := fun {a b} hab h ↦ by
        have hpow_eq : c ^ (m₀ + a) * 1 = c ^ (m₀ + a) * c ^ (b - a) := by
          rw [mul_one, ← pow_add, show m₀ + a + (b - a) = m₀ + b by omega]
          exact h
        have h1 : (1 : F) = c ^ (b - a) := mul_left_cancel₀ (pow_ne_zero _ hc0) hpow_eq
        have hn1 : (1 : ℝ) = ‖c‖ ^ (b - a) := by simpa using congrArg norm h1
        have hle : ‖c‖ ^ (b - a) ≤ ‖c‖ := pow_le_of_le_one hc_pos.le hc_lt.le (by omega)
        linarith
      intro i j hij
      by_contra hne
      rcases lt_trichotomy (i : ℕ) (j : ℕ) with hlt | heq | hgt
      · exact hpow_inj hlt hij
      · exact hne (Fin.ext heq)
      · exact hpow_inj hgt hij.symm
    have hti_zero : ∀ i : Fin (n + 1),
        ((x₀ : Unitization F A) + t i • (y : Unitization F A)) ^ n = 0 := by
      intro i
      have hle : ‖t i‖ ≤ ‖c‖ ^ m₀ := by
        rw [norm_pow, pow_add]
        exact mul_le_of_le_one_right (pow_nonneg (norm_nonneg c) m₀)
          (pow_le_one₀ (norm_nonneg c) hc_lt.le)
      have hdist : dist (x₀ + t i • y) x₀ < r := by
        rw [dist_eq_norm, add_sub_cancel_left, norm_smul]
        exact (mul_le_mul_of_nonneg_right hle (norm_nonneg y)).trans_lt hm₀_lt
      have hpow_xy : principalPow (x₀ + t i • y) n = 0 := hball_nil _ hdist
      rw [← Unitization.inr_smul, ← Unitization.inr_add, ← inr_principalPow _ n hn, hpow_xy,
        Unitization.inr_zero]
    let C : Fin (n + 1) → Unitization F A :=
      fun j ↦ linPowCoeff (x₀ : Unitization F A) (y : Unitization F A) n j
    have hsum : ∀ i : Fin (n + 1), ∑ j : Fin (n + 1), (t i ^ (j : ℕ)) • C j = 0 := fun i ↦ by
      dsimp only [C]
      rw [Fin.sum_univ_eq_sum_range (fun k ↦ (t i ^ k) • linPowCoeff _ _ n k),
        ← add_smul_pow_eq_sum]
      exact hti_zero i
    have hCn : C ⟨n, Nat.lt_succ_self n⟩ = 0 :=
      eq_zero_of_vandermonde_sum_eq_zero ht_inj C hsum ⟨n, Nat.lt_succ_self n⟩
    have hyn : (y : Unitization F A) ^ n = 0 := by
      simpa [C, linPowCoeff_self] using hCn
    apply Unitization.inr_injective (R := F)
    rw [inr_principalPow y n hn, hyn, Unitization.inr_zero]

/-- **Grabiner's Theorem (1969)**: every principal-nil complete non-unital normed algebra `A` over
a characteristic-zero nontrivially normed field `F` is nilpotent
(`NonAssocAlgebra.IsNilpotent F A`). -/
theorem IsPrincipalNil.isNilpotent_of_complete {F A : Type*} [NontriviallyNormedField F]
    [CharZero F] [NonUnitalNormedRing A] [CompleteSpace A] [NormedSpace F A]
    [IsScalarTower F A A] [SMulCommClass F A A] (hnil : IsPrincipalNil A) :
    IsNilpotent F A := by
  obtain ⟨n, hn, hpow⟩ := exists_principalPow_eq_zero_of_isPrincipalNil (F := F) hnil
  exact isNilpotent_of_forall_principalPow_eq_zero (F := F) hn hpow

/-- **Grabiner's Theorem (tuple-product form)**: every principal-nil complete non-unital normed
algebra `A` over a characteristic-zero nontrivially normed field `F` admits `N ≥ 1` such that every
`N`-fold product in `A` vanishes. -/
theorem IsPrincipalNil.exists_lift_ofFin_eq_zero_of_complete {F A : Type*}
    [NontriviallyNormedField F] [CharZero F] [NonUnitalNormedRing A] [CompleteSpace A]
    [NormedSpace F A] [IsScalarTower F A A] [SMulCommClass F A A] (hnil : IsPrincipalNil A) :
    ∃ (N : ℕ) (hN : 0 < N),
      ∀ v : Fin N → A, FreeSemigroup.lift v (FreeSemigroup.ofFin hN id) = 0 := by
  obtain ⟨n, hn, hpow⟩ := exists_principalPow_eq_zero_of_isPrincipalNil (F := F) hnil
  exact ⟨2 ^ n - 1, Nat.sub_pos_of_lt (Nat.one_lt_two_pow (by omega)),
    forall_lift_ofFin_eq_zero_of_forall_principalPow_eq_zero (F := F) hn hpow⟩

end Grabiner

/-! ### 3. Non-degenerate and sharpness witnesses -/

section Witnesses

/-- Real strictly upper-triangular `n × n` matrices, endowed with the entrywise $\ell^1$ norm. -/
@[ext]
structure StrictUpperMat (n : ℕ) where
  /-- Underlying `n × n` real matrix. -/
  mat : Matrix (Fin n) (Fin n) ℝ
  /-- Strict upper-triangularity condition (`mat i j = 0` for `j ≤ i`). -/
  strict_upper : ∀ i j : Fin n, j ≤ i → mat i j = 0

namespace StrictUpperMat

variable {n : ℕ}

instance : Zero (StrictUpperMat n) := ⟨⟨0, fun _ _ _ ↦ rfl⟩⟩

instance : Add (StrictUpperMat n) :=
  ⟨fun A B ↦ ⟨A.mat + B.mat, fun i j h ↦ by simp [A.strict_upper i j h, B.strict_upper i j h]⟩⟩

instance : Neg (StrictUpperMat n) :=
  ⟨fun A ↦ ⟨-A.mat, fun i j h ↦ by simp [A.strict_upper i j h]⟩⟩

instance : Sub (StrictUpperMat n) :=
  ⟨fun A B ↦ ⟨A.mat - B.mat, fun i j h ↦ by simp [A.strict_upper i j h, B.strict_upper i j h]⟩⟩

instance : SMul ℝ (StrictUpperMat n) :=
  ⟨fun r A ↦ ⟨r • A.mat, fun i j h ↦ by simp [A.strict_upper i j h]⟩⟩

instance : Mul (StrictUpperMat n) :=
  ⟨fun A B ↦ ⟨A.mat * B.mat, fun i j h ↦ by
    rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k ≤ i
    · rw [A.strict_upper i k hki, zero_mul]
    · rw [B.strict_upper k j (le_trans h (Nat.le_of_not_ge hki)), mul_zero]⟩⟩

@[simp] theorem mat_zero : (0 : StrictUpperMat n).mat = 0 := rfl

@[simp] theorem mat_add (A B : StrictUpperMat n) : (A + B).mat = A.mat + B.mat := rfl

@[simp] theorem mat_neg (A : StrictUpperMat n) : (-A).mat = -A.mat := rfl

@[simp] theorem mat_sub (A B : StrictUpperMat n) : (A - B).mat = A.mat - B.mat := rfl

@[simp] theorem mat_smul (r : ℝ) (A : StrictUpperMat n) : (r • A).mat = r • A.mat := rfl

@[simp] theorem mat_mul (A B : StrictUpperMat n) : (A * B).mat = A.mat * B.mat := rfl

instance : NonUnitalRing (StrictUpperMat n) where
  add_assoc a b c := by ext i j; simp [add_assoc]
  zero_add a := by ext i j; simp
  add_zero a := by ext i j; simp
  neg_add_cancel a := by ext i j; simp
  add_comm a b := by ext i j; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext i j; simp [mul_add]
  right_distrib a b c := by ext i j; simp [add_mul]
  zero_mul a := by ext i j; simp
  mul_zero a := by ext i j; simp
  mul_assoc a b c := by ext i j; simp [mul_assoc]

instance : Module ℝ (StrictUpperMat n) where
  one_smul a := by ext i j; simp
  mul_smul r s a := by ext i j; simp [mul_assoc]
  smul_zero r := by ext i j; simp
  smul_add r a b := by ext i j; simp [mul_add]
  add_smul r s a := by ext i j; simp [add_mul]
  zero_smul a := by ext i j; simp

instance : IsScalarTower ℝ (StrictUpperMat n) (StrictUpperMat n) where
  smul_assoc r a b := by ext i j; simp

instance : SMulCommClass ℝ (StrictUpperMat n) (StrictUpperMat n) where
  smul_comm r a b := by ext i j; simp

/-- Entrywise $\ell^1$ matrix norm on `StrictUpperMat n`. -/
noncomputable def l1Norm (A : StrictUpperMat n) : ℝ :=
  ∑ i : Fin n, ∑ j : Fin n, |A.mat i j|

/-- `l1Norm A = 0` iff `A = 0`. -/
theorem l1Norm_eq_zero_iff (A : StrictUpperMat n) : l1Norm A = 0 ↔ A = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [l1Norm]⟩
  ext i j
  have hi : ∑ j : Fin n, |A.mat i j| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _).mp h i
      (Finset.mem_univ i)
  have hj : |A.mat i j| = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ abs_nonneg _).mp hi j (Finset.mem_univ j)
  exact abs_eq_zero.mp hj

/-- Subadditivity of `l1Norm`. -/
theorem l1Norm_add_le (A B : StrictUpperMat n) :
    l1Norm (A + B) ≤ l1Norm A + l1Norm B := by
  simp only [l1Norm, mat_add, Matrix.add_apply, ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ abs_add_le _ _

/-- Scalar homogeneity of `l1Norm`. -/
theorem l1Norm_smul (r : ℝ) (A : StrictUpperMat n) :
    l1Norm (r • A) = |r| * l1Norm A := by
  simp only [l1Norm, mat_smul, Matrix.smul_apply, smul_eq_mul, abs_mul, ← Finset.mul_sum]

/-- Submultiplicativity of `l1Norm`. -/
theorem l1Norm_mul_le (A B : StrictUpperMat n) :
    l1Norm (A * B) ≤ l1Norm A * l1Norm B := by
  calc
    l1Norm (A * B)
        = ∑ i : Fin n, ∑ j : Fin n, |∑ k : Fin n, A.mat i k * B.mat k j| := by
          simp [l1Norm, Matrix.mul_apply]
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, |A.mat i k| * |B.mat k j| := by
          refine Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
          simpa only [abs_mul] using
            Finset.abs_sum_le_sum_abs (fun k ↦ A.mat i k * B.mat k j) Finset.univ
    _ ≤ ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n, ∑ m : Fin n, |A.mat i k| * |B.mat m j| := by
          gcongr with i _ j _ k _
          exact Finset.single_le_sum (f := fun m ↦ |A.mat i k| * |B.mat m j|)
            (fun m _ ↦ mul_nonneg (abs_nonneg _) (abs_nonneg _)) (Finset.mem_univ k)
    _ = ∑ i : Fin n, ∑ j : Fin n, (∑ k : Fin n, |A.mat i k|) * (∑ m : Fin n, |B.mat m j|) := by
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          exact (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i : Fin n, (∑ k : Fin n, |A.mat i k|) * (∑ j : Fin n, ∑ m : Fin n, |B.mat m j|) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          exact (Finset.mul_sum _ _ _).symm
    _ = (∑ i : Fin n, ∑ k : Fin n, |A.mat i k|) * (∑ j : Fin n, ∑ m : Fin n, |B.mat m j|) :=
          (Finset.sum_mul _ _ _).symm
    _ = l1Norm A * l1Norm B := by
          rw [l1Norm, l1Norm, Finset.sum_comm (f := fun j m ↦ |B.mat m j|)]

noncomputable instance : Norm (StrictUpperMat n) := ⟨l1Norm⟩

noncomputable instance : NonUnitalNormedRing (StrictUpperMat n) :=
  let g : NormedAddCommGroup (StrictUpperMat n) :=
    AddGroupNorm.toNormedAddCommGroup
      { toFun := l1Norm
        map_zero' := by simp [l1Norm]
        add_le' := l1Norm_add_le
        neg' := fun A ↦ by simp [l1Norm]
        eq_zero_of_map_eq_zero' := fun A h ↦ (l1Norm_eq_zero_iff A).mp h }
  { toMetricSpace := g.toMetricSpace
    dist_eq := g.dist_eq
    norm_mul_le := l1Norm_mul_le }

instance : NormedSpace ℝ (StrictUpperMat n) where
  norm_smul_le r A := (l1Norm_smul r A).le

private lemma principalPow_entry_eq_zero (A : StrictUpperMat n) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (i j : Fin n), (j : ℕ) < (i : ℕ) + m →
      (principalPow A m).mat i j = 0
  | 0, hm, _, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _, i, j, hij => A.strict_upper i j (by omega)
  | m + 2, _, i, j, hij => by
    rw [principalPow_succ A (Nat.succ_pos m), mat_mul, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : (k : ℕ) < (i : ℕ) + (m + 1)
    · rw [principalPow_entry_eq_zero A (m + 1) (Nat.succ_pos m) i k hki, zero_mul]
    · rw [A.strict_upper k j (by omega), mul_zero]

/-- Every element of `StrictUpperMat n` vanishes at `principalPow · n` for `1 ≤ n`. -/
theorem principalPow_self_eq_zero {n : ℕ} (hn : 1 ≤ n) (A : StrictUpperMat n) :
    principalPow A n = 0 := by
  ext i j
  exact principalPow_entry_eq_zero A n hn i j (by omega)

/-- Superdiagonal shift matrix `J_n ∈ StrictUpperMat n` (`J i j = 1` iff `i.1 + 1 = j.1`). -/
def shiftMat (n : ℕ) : StrictUpperMat n where
  mat := Matrix.of fun i j ↦ if (i : ℕ) + 1 = (j : ℕ) then 1 else 0
  strict_upper i j h := by
    have hne : (i : ℕ) + 1 ≠ (j : ℕ) := by omega
    simp [hne]

private lemma principalPow_shiftMat_entry (n : ℕ) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (i j : Fin n),
      (principalPow (shiftMat n) m).mat i j = if (i : ℕ) + m = (j : ℕ) then 1 else 0
  | 0, hm, _, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _, i, j => by rfl
  | m + 2, _, i, j => by
    rw [principalPow_succ _ (Nat.succ_pos m), mat_mul, Matrix.mul_apply]
    have hstep : ∀ k : Fin n,
        (principalPow (shiftMat n) (m + 1)).mat i k * (shiftMat n).mat k j =
          if (i : ℕ) + (m + 1) = (k : ℕ) ∧ (k : ℕ) + 1 = (j : ℕ) then 1 else 0 := fun k ↦ by
      rw [principalPow_shiftMat_entry n (m + 1) (Nat.succ_pos m) i k]
      change (if (i : ℕ) + (m + 1) = (k : ℕ) then (1 : ℝ) else 0) *
        (if (k : ℕ) + 1 = (j : ℕ) then 1 else 0) = _
      split_ifs <;> simp_all
    simp_rw [hstep]
    by_cases hsum : (i : ℕ) + (m + 2) = (j : ℕ)
    · rw [ite_eq_left hsum]
      have hk_lt : (i : ℕ) + (m + 1) < n := by omega
      let k₀ : Fin n := ⟨(i : ℕ) + (m + 1), hk_lt⟩
      rw [Finset.sum_eq_single k₀]
      · simp [k₀]; omega
      · intro k _ hkne
        exact ite_eq_right fun ⟨h1, _⟩ ↦ hkne (Fin.ext h1.symm)
      · intro hk; exact absurd (Finset.mem_univ k₀) hk
    · rw [ite_eq_right hsum]
      refine Finset.sum_eq_zero fun k _ ↦ ?_
      exact ite_eq_right fun ⟨h1, h2⟩ ↦ hsum (by omega)

end StrictUpperMat

/-- Positive noncommutative `[Nontrivial]` nil Banach `ℝ`-algebra witness: strictly
upper-triangular `3 × 3` real matrices. -/
abbrev StrictUpper3Real : Type := StrictUpperMat 3

private noncomputable def strictUpperEquivFun (n : ℕ) :
    StrictUpperMat n ≃ₗ[ℝ] ({p : Fin n × Fin n // p.1 < p.2} → ℝ) where
  toFun A p := A.mat p.val.1 p.val.2
  invFun f :=
    ⟨Matrix.of fun i j ↦ if hij : i < j then f ⟨(i, j), hij⟩ else 0,
      fun i j h ↦ by simp [not_lt.mpr h]⟩
  left_inv A := by
    ext i j
    by_cases hij : i < j
    · simp [hij]
    · simp [hij, A.strict_upper i j (Nat.le_of_not_lt hij)]
  right_inv f := by
    ext p
    simp [p.property]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

instance (n : ℕ) : FiniteDimensional ℝ (StrictUpperMat n) :=
  (strictUpperEquivFun n).symm.finiteDimensional

instance : CompleteSpace StrictUpper3Real :=
  FiniteDimensional.completeSpace ℝ StrictUpper3Real

instance : Nontrivial StrictUpper3Real :=
  ⟨⟨StrictUpperMat.shiftMat 3, 0, fun h ↦ by
    have h01 := congrArg (fun M : StrictUpper3Real ↦ M.mat 0 1) h
    simp [StrictUpperMat.shiftMat] at h01⟩⟩

/-- `StrictUpper3Real` is principal-nil (`principalPow A 3 = 0` for all `A`). -/
theorem isPrincipalNil_strictUpper3Real : IsPrincipalNil StrictUpper3Real :=
  fun A ↦ ⟨3, by decide, StrictUpperMat.principalPow_self_eq_zero (by decide) A⟩

/-- `StrictUpper3Real` is nilpotent (`NonAssocAlgebra.IsNilpotent ℝ StrictUpper3Real`). -/
theorem isNilpotent_strictUpper3Real : IsNilpotent ℝ StrictUpper3Real :=
  isPrincipalNil_strictUpper3Real.isNilpotent_of_complete

/-- Noncommutative check on `StrictUpper3Real`: `StrictUpperMat.shiftMat 3` has nonzero square. -/
theorem strictUpper3Real_shift_sq_ne_zero :
    StrictUpperMat.shiftMat 3 * StrictUpperMat.shiftMat 3 ≠ 0 := fun h ↦ by
  have h02 := congrArg (fun M : StrictUpper3Real ↦ M.mat 0 2) h
  have hs := StrictUpperMat.principalPow_shiftMat_entry 3 2 (by decide) 0 2
  change (StrictUpperMat.shiftMat 3 * StrictUpperMat.shiftMat 3).mat 0 2 = _ at hs
  rw [h02] at hs
  simp at hs

/-- Finitely supported sequences of strictly upper-triangular real matrices of sizes
`(k + 2) × (k + 2)`, equipped with the $\ell^1$ direct-sum norm. -/
@[ext]
structure StrictUpperDirectSumReal where
  /-- Component `(k + 2) × (k + 2)` strictly upper-triangular matrix at index `k`. -/
  toFun : ∀ k : ℕ, StrictUpperMat (k + 2)
  /-- Eventual vanishing of matrix components. -/
  eventually_zero : ∃ N : ℕ, ∀ k, N ≤ k → toFun k = 0

namespace StrictUpperDirectSumReal

instance : Zero StrictUpperDirectSumReal :=
  ⟨⟨fun _ ↦ 0, ⟨0, fun _ _ ↦ rfl⟩⟩⟩

instance : Add StrictUpperDirectSumReal :=
  ⟨fun f g ↦ ⟨fun k ↦ f.toFun k + g.toFun k, by
    obtain ⟨N₁, hN₁⟩ := f.eventually_zero
    obtain ⟨N₂, hN₂⟩ := g.eventually_zero
    exact ⟨max N₁ N₂, fun k hk ↦ by
      rw [hN₁ k (le_trans (le_max_left _ _) hk), hN₂ k (le_trans (le_max_right _ _) hk),
        add_zero]⟩⟩⟩

instance : Neg StrictUpperDirectSumReal :=
  ⟨fun f ↦ ⟨fun k ↦ -f.toFun k, by
    obtain ⟨N, hN⟩ := f.eventually_zero
    exact ⟨N, fun k hk ↦ by rw [hN k hk, neg_zero]⟩⟩⟩

instance : Sub StrictUpperDirectSumReal :=
  ⟨fun f g ↦ ⟨fun k ↦ f.toFun k - g.toFun k, by
    obtain ⟨N₁, hN₁⟩ := f.eventually_zero
    obtain ⟨N₂, hN₂⟩ := g.eventually_zero
    exact ⟨max N₁ N₂, fun k hk ↦ by
      rw [hN₁ k (le_trans (le_max_left _ _) hk), hN₂ k (le_trans (le_max_right _ _) hk),
        sub_zero]⟩⟩⟩

instance : SMul ℝ StrictUpperDirectSumReal :=
  ⟨fun r f ↦ ⟨fun k ↦ r • f.toFun k, by
    obtain ⟨N, hN⟩ := f.eventually_zero
    exact ⟨N, fun k hk ↦ by rw [hN k hk, smul_zero]⟩⟩⟩

instance : Mul StrictUpperDirectSumReal :=
  ⟨fun f g ↦ ⟨fun k ↦ f.toFun k * g.toFun k, by
    obtain ⟨N₁, hN₁⟩ := f.eventually_zero
    obtain ⟨N₂, hN₂⟩ := g.eventually_zero
    exact ⟨max N₁ N₂, fun k hk ↦ by
      rw [hN₁ k (le_trans (le_max_left _ _) hk), zero_mul]⟩⟩⟩

@[simp] theorem toFun_zero (k : ℕ) : (0 : StrictUpperDirectSumReal).toFun k = 0 := rfl

@[simp] theorem toFun_add (f g : StrictUpperDirectSumReal) (k : ℕ) :
    (f + g).toFun k = f.toFun k + g.toFun k := rfl

@[simp] theorem toFun_neg (f : StrictUpperDirectSumReal) (k : ℕ) :
    (-f).toFun k = -f.toFun k := rfl

@[simp] theorem toFun_sub (f g : StrictUpperDirectSumReal) (k : ℕ) :
    (f - g).toFun k = f.toFun k - g.toFun k := rfl

@[simp] theorem toFun_smul (r : ℝ) (f : StrictUpperDirectSumReal) (k : ℕ) :
    (r • f).toFun k = r • f.toFun k := rfl

@[simp] theorem toFun_mul (f g : StrictUpperDirectSumReal) (k : ℕ) :
    (f * g).toFun k = f.toFun k * g.toFun k := rfl

instance : NonUnitalRing StrictUpperDirectSumReal where
  add_assoc a b c := by ext k; simp [add_assoc]
  zero_add a := by ext k; simp
  add_zero a := by ext k; simp
  neg_add_cancel a := by ext k; simp
  add_comm a b := by ext k; simp [add_comm]
  nsmul := nsmulRec
  zsmul := zsmulRec
  left_distrib a b c := by ext k; simp [mul_add]
  right_distrib a b c := by ext k; simp [add_mul]
  zero_mul a := by ext k; simp
  mul_zero a := by ext k; simp
  mul_assoc a b c := by ext k; simp [mul_assoc]

instance : Module ℝ StrictUpperDirectSumReal where
  one_smul a := by ext k; simp
  mul_smul r s a := by ext k; simp [mul_smul]
  smul_zero r := by ext k; simp
  smul_add r a b := by ext k; simp [smul_add]
  add_smul r s a := by ext k; simp [add_smul]
  zero_smul a := by ext k; simp

instance : IsScalarTower ℝ StrictUpperDirectSumReal StrictUpperDirectSumReal where
  smul_assoc r a b := by ext k; simp [smul_mul_assoc]

instance : SMulCommClass ℝ StrictUpperDirectSumReal StrictUpperDirectSumReal where
  smul_comm r a b := by ext k; simp [mul_smul_comm]

/-- Direct-sum $\ell^1$ norm on `StrictUpperDirectSumReal`. -/
noncomputable def blockNormSum (f : StrictUpperDirectSumReal) : ℝ :=
  ∑' k : ℕ, ‖f.toFun k‖

private lemma blockNormSum_eq_sum (f : StrictUpperDirectSumReal) {N : ℕ}
    (hN : ∀ k, N ≤ k → f.toFun k = 0) :
    blockNormSum f = ∑ k ∈ Finset.range N, ‖f.toFun k‖ :=
  tsum_eq_sum fun k hk ↦ by
    rw [Finset.mem_range, not_lt] at hk
    rw [hN k hk, norm_zero]

/-- Definiteness of `blockNormSum`. -/
theorem blockNormSum_eq_zero_iff (f : StrictUpperDirectSumReal) :
    blockNormSum f = 0 ↔ f = 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ by subst h; simp [blockNormSum]⟩
  obtain ⟨N, hN⟩ := f.eventually_zero
  rw [blockNormSum_eq_sum f hN] at h
  have hzero : ∀ k ∈ Finset.range N, ‖f.toFun k‖ = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _).mp h
  apply StrictUpperDirectSumReal.ext
  funext k
  by_cases hk : k < N
  · exact norm_eq_zero.mp (hzero k (Finset.mem_range.mpr hk))
  · exact hN k (Nat.le_of_not_lt hk)

/-- Subadditivity of `blockNormSum`. -/
theorem blockNormSum_add_le (f g : StrictUpperDirectSumReal) :
    blockNormSum (f + g) ≤ blockNormSum f + blockNormSum g := by
  obtain ⟨N₁, hN₁⟩ := f.eventually_zero
  obtain ⟨N₂, hN₂⟩ := g.eventually_zero
  let N := max N₁ N₂
  have hf : ∀ k, N ≤ k → f.toFun k = 0 := fun k hk ↦ hN₁ k (le_trans (le_max_left _ _) hk)
  have hg : ∀ k, N ≤ k → g.toFun k = 0 := fun k hk ↦ hN₂ k (le_trans (le_max_right _ _) hk)
  have hfg : ∀ k, N ≤ k → (f + g).toFun k = 0 := fun k hk ↦ by
    rw [toFun_add, hf k hk, hg k hk, add_zero]
  rw [blockNormSum_eq_sum _ hfg, blockNormSum_eq_sum _ hf, blockNormSum_eq_sum _ hg,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun k _ ↦ norm_add_le _ _

/-- Scalar homogeneity of `blockNormSum`. -/
theorem blockNormSum_smul (r : ℝ) (f : StrictUpperDirectSumReal) :
    blockNormSum (r • f) = |r| * blockNormSum f := by
  obtain ⟨N, hN⟩ := f.eventually_zero
  have hrf : ∀ k, N ≤ k → (r • f).toFun k = 0 := fun k hk ↦ by rw [toFun_smul, hN k hk, smul_zero]
  rw [blockNormSum_eq_sum _ hrf, blockNormSum_eq_sum _ hN, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ norm_smul r (f.toFun k)

/-- Submultiplicativity of `blockNormSum`. -/
theorem blockNormSum_mul_le (f g : StrictUpperDirectSumReal) :
    blockNormSum (f * g) ≤ blockNormSum f * blockNormSum g := by
  obtain ⟨N₁, hN₁⟩ := f.eventually_zero
  obtain ⟨N₂, hN₂⟩ := g.eventually_zero
  let N := max N₁ N₂
  have hf : ∀ k, N ≤ k → f.toFun k = 0 := fun k hk ↦ hN₁ k (le_trans (le_max_left _ _) hk)
  have hg : ∀ k, N ≤ k → g.toFun k = 0 := fun k hk ↦ hN₂ k (le_trans (le_max_right _ _) hk)
  have hfg : ∀ k, N ≤ k → (f * g).toFun k = 0 := fun k hk ↦ by
    rw [toFun_mul, hf k hk, zero_mul]
  rw [blockNormSum_eq_sum _ hfg, blockNormSum_eq_sum _ hf, blockNormSum_eq_sum _ hg]
  calc
    ∑ k ∈ Finset.range N, ‖f.toFun k * g.toFun k‖
        ≤ ∑ k ∈ Finset.range N, ‖f.toFun k‖ * ‖g.toFun k‖ :=
          Finset.sum_le_sum fun k _ ↦ norm_mul_le _ _
    _ ≤ ∑ k ∈ Finset.range N, ‖f.toFun k‖ * ∑ m ∈ Finset.range N, ‖g.toFun m‖ := by
          refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
          exact Finset.single_le_sum (fun m _ ↦ norm_nonneg _) hk
    _ = (∑ k ∈ Finset.range N, ‖f.toFun k‖) * (∑ m ∈ Finset.range N, ‖g.toFun m‖) :=
          (Finset.sum_mul _ _ _).symm

noncomputable instance : Norm StrictUpperDirectSumReal := ⟨blockNormSum⟩

noncomputable instance : NonUnitalNormedRing StrictUpperDirectSumReal :=
  let g : NormedAddCommGroup StrictUpperDirectSumReal :=
    AddGroupNorm.toNormedAddCommGroup
      { toFun := blockNormSum
        map_zero' := by simp [blockNormSum]
        add_le' := blockNormSum_add_le
        neg' := fun f ↦ by simp [blockNormSum]
        eq_zero_of_map_eq_zero' := fun f h ↦ (blockNormSum_eq_zero_iff f).mp h }
  { toMetricSpace := g.toMetricSpace
    dist_eq := g.dist_eq
    norm_mul_le := blockNormSum_mul_le }

instance : NormedSpace ℝ StrictUpperDirectSumReal where
  norm_smul_le r f := (blockNormSum_smul r f).le

/-- Single-block embedding into `StrictUpperDirectSumReal` at block index `k₀`. -/
def singleBlock (k₀ : ℕ) (A : StrictUpperMat (k₀ + 2)) : StrictUpperDirectSumReal where
  toFun k := if h : k = k₀ then h ▸ A else 0
  eventually_zero := ⟨k₀ + 1, fun k hk ↦ by
    have hne : k ≠ k₀ := by omega
    simp [hne]⟩

private lemma toFun_principalPow (f : StrictUpperDirectSumReal) :
    ∀ (m : ℕ) (_ : 1 ≤ m) (k : ℕ), (principalPow f m).toFun k = principalPow (f.toFun k) m
  | 0, hm, _ => absurd hm (Nat.not_succ_le_zero 0)
  | 1, _, k => rfl
  | m + 2, _, k => by
    rw [principalPow_succ f (Nat.succ_pos m), toFun_mul,
      toFun_principalPow f (m + 1) (Nat.succ_pos m), principalPow_succ _ (Nat.succ_pos m)]

end StrictUpperDirectSumReal

instance : Nontrivial StrictUpperDirectSumReal :=
  ⟨⟨StrictUpperDirectSumReal.singleBlock 0 (StrictUpperMat.shiftMat 2), 0, fun h ↦ by
    have h0 := congrArg (fun f : StrictUpperDirectSumReal ↦ (f.toFun 0).mat 0 1) h
    simp [StrictUpperDirectSumReal.singleBlock, StrictUpperMat.shiftMat] at h0⟩⟩

/-- `StrictUpperDirectSumReal` is principal-nil (`IsPrincipalNil`). -/
theorem isPrincipalNil_strictUpperDirectSumReal : IsPrincipalNil StrictUpperDirectSumReal := by
  intro f
  obtain ⟨N, hN⟩ := f.eventually_zero
  refine ⟨N + 2, by omega, ?_⟩
  apply StrictUpperDirectSumReal.ext
  funext k
  rw [StrictUpperDirectSumReal.toFun_principalPow f (N + 2) (by omega) k,
    StrictUpperDirectSumReal.toFun_zero]
  by_cases hk : k < N
  · have hpow0 := StrictUpperMat.principalPow_self_eq_zero (by omega : 1 ≤ k + 2) (f.toFun k)
    have hm_le : k + 2 ≤ N + 2 := by omega
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hm_le
    rw [hr]
    clear hr hN hm_le hk
    induction r with
    | zero => simpa using hpow0
    | succ r ih =>
      rw [← add_assoc, principalPow_succ _ (by omega), ih, zero_mul]
  · have hfk : f.toFun k = 0 := hN k (Nat.le_of_not_lt hk)
    rw [hfk, principalPow_succ 0 (Nat.succ_pos N), mul_zero]

/-- `StrictUpperDirectSumReal` is NOT nilpotent (`¬ NonAssocAlgebra.IsNilpotent ℝ _`),
witnessed by arbitrarily large nilpotent shift blocks. -/
theorem not_isNilpotent_strictUpperDirectSumReal :
    ¬ IsNilpotent ℝ StrictUpperDirectSumReal := by
  rintro ⟨N, hN, hbot⟩
  let f := StrictUpperDirectSumReal.singleBlock N (StrictUpperMat.shiftMat (N + 2))
  have hpow0 : principalPow f N = 0 := by
    have hmem : principalPow f N ∈ lowerPower ℝ StrictUpperDirectSumReal N := by
      rw [lowerPower_eq_rightPower_of_assoc ℝ hN]
      exact principalPow_mem_rightPower (R := ℝ) f hN
    rwa [hbot, Submodule.mem_bot] at hmem
  have hval := congrArg (fun g : StrictUpperDirectSumReal ↦ (g.toFun N).mat ⟨0, by omega⟩
    ⟨N, by omega⟩) hpow0
  rw [StrictUpperDirectSumReal.toFun_principalPow f N hN N] at hval
  have hfN : f.toFun N = StrictUpperMat.shiftMat (N + 2) := by
    simp [f, StrictUpperDirectSumReal.singleBlock]
  rw [hfN, StrictUpperMat.principalPow_shiftMat_entry (N + 2) N hN] at hval
  simp at hval

/-- Completeness-sharpness witness: `StrictUpperDirectSumReal` cannot be complete (by Grabiner's
theorem), proving completeness is essential. -/
theorem not_completeSpace_strictUpperDirectSumReal :
    ¬ CompleteSpace StrictUpperDirectSumReal := fun _ ↦
  not_isNilpotent_strictUpperDirectSumReal
    isPrincipalNil_strictUpperDirectSumReal.isNilpotent_of_complete

/-- Nilness-sharpness witness: `ℝ` is a complete normed `ℝ`-algebra that is neither principal-nil
nor nilpotent. -/
theorem not_isNilpotent_real : ¬ IsNilpotent ℝ ℝ := by
  rintro ⟨k, hk, hbot⟩
  have hmem : principalPow (1 : ℝ) k ∈ lowerPower ℝ ℝ k := by
    rw [lowerPower_eq_rightPower_of_assoc ℝ hk]
    exact principalPow_mem_rightPower (R := ℝ) (1 : ℝ) hk
  rw [hbot, Submodule.mem_bot] at hmem
  have h1 : ∀ m : ℕ, 1 ≤ m → principalPow (1 : ℝ) m = 1 := fun m hm ↦ by
    induction m with
    | zero => exact absurd hm (Nat.not_succ_le_zero 0)
    | succ r ih =>
      cases r with
      | zero => rfl
      | succ s => rw [principalPow_succ (1 : ℝ) (Nat.succ_pos s), ih (Nat.succ_pos s), mul_one]
  rw [h1 k hk] at hmem
  exact one_ne_zero hmem

end Witnesses

end NonAssocAlgebra
