module

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.NumberTheory.NumberField.Basic

import PaperLib.NumberTheory.DiophantineApproximation.SUnitEquation
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.FieldTheory.Separable
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Pell
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Algebra.Field.LinearFractional
import TauCeti.NumberTheory.NumberField.Ideal.DvdAway
import TauCeti.NumberTheory.UnitEquation.Thue.Mahler
import TauCeti.RingTheory.DedekindDomain.SInteger.SelmerGroup.NumberField

/-!
# Exponential-Free Power Differences $a x^m - b y^n = c$ and Pell Infinitude

Unconditional finiteness and infinitude theory under standard Lean axioms for binomial power
differences $a x^m - b y^n = c$ over $\mathbb{Z}$ and rings of algebraic integers $\mathcal{O}_K$:

- **Thue finiteness over rings of integers** (`NumberField.finite_setOf_mul_pow_sub_mul_pow_eq`):
  for any number field $K$, exponent $n \ge 3$, and nonzero $a, b, c \in \mathcal{O}_K$, the
  equal-exponent equation $a x^n - b y^n = c$ has finitely many solutions $(x, y) \in
  \mathcal{O}_K^2$ via splitting fields and two-term unit equations in finitely generated
  subgroups.
- **General power-difference finiteness over $\mathbb{Z}$**
  (`Int.finite_setOf_mul_pow_sub_mul_pow_eq`, `Int.finite_setOf_mul_pow_add_mul_pow_eq`,
  `Int.finite_setOf_binomialConst_of_two_le`):
  for integers $m, n \ge 2$ with $\max(m, n) \ge 3$ and nonzero $a, b, c \in \mathbb{Z}$, the
  equations $a x^m - b y^n = c$, $a x^m + b y^n = c$, and $a y^m = b x^n + c$ each have only
  finitely many integer solutions $(x, y) \in \mathbb{Z}^2$, proved via Selmer-group reduction from
  the splitting field of $X^m - c a^{m-1}$ to equal-exponent Thue finiteness in $\mathcal{O}_K$.
- **Quadratic cases and Pell infinitude**: when $m = n = 2$, finite solution sets hold
  unconditionally whenever $a b$ is a square (`Int.finite_setOf_mul_sq_sub_mul_sq_eq_of_isSquare`)
  or negative (`Int.finite_setOf_mul_sq_sub_mul_sq_eq_of_mul_neg`), whereas for positive
  non-square $d \in \mathbb{Z}$, Pell's equation $x^2 - d y^2 = 1$ has infinitely many positive
  integer solutions (`Int.infinite_setOf_sq_sub_mul_sq_eq_one`,
  `Nat.infinite_setOf_sq_sub_mul_sq_eq_one`).
- **Sharpness witnesses**: counterexamples showing that $\max(m, n) \ge 3$, $c \neq 0$, and
  $m, n \ge 2$ are each essential in `Int.finite_setOf_mul_pow_sub_mul_pow_eq`.

## Main declarations

- `NumberField.finite_setOf_mul_pow_sub_mul_pow_eq`: equal-exponent Thue finiteness over rings of
  integers $\mathcal{O}_K$ for $n \ge 3$ and $a, b, c \neq 0$.
- `Int.finite_setOf_mul_pow_sub_mul_pow_eq`, `Int.finite_setOf_mul_pow_add_mul_pow_eq`,
  `Int.finite_setOf_binomialConst_of_two_le`: unconditional finiteness of integer solutions for
  $m, n \ge 2$ with $\max(m, n) \ge 3$ and $a, b, c \neq 0$.
- `Int.finite_setOf_mul_sq_sub_mul_sq_eq_of_isSquare`,
  `Int.finite_setOf_mul_sq_sub_mul_sq_eq_of_mul_neg`: finiteness for quadratic forms with
  square or negative discriminant coefficient product.
- `Int.infinite_setOf_sq_sub_mul_sq_eq_one`, `Nat.infinite_setOf_sq_sub_mul_sq_eq_one`:
  infinitude of positive solutions to Pell's equation $x^2 - d y^2 = 1$ for positive non-square
  $d$.
- `Int.infinite_setOf_mul_pow_sub_mul_pow_eq_sq_witness`,
  `Int.infinite_setOf_mul_pow_sub_mul_pow_eq_zero_const_witness`,
  `Int.infinite_setOf_mul_pow_sub_mul_pow_eq_one_exp_witness`: sharpness witnesses.

## References

* Shintaro Murakami, Yohei Tachiya, *Linear independence of certain numbers in the base-$b$
  number system*, arXiv:2205.15601 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

open IsDedekindDomain NumberField Polynomial

/-! ### Section 1: Splitting Fields, Denominator Clearing, and Unit-Equation Helper -/

private lemma abs_le_of_mul_pow_eq {a x c : ℤ} {m : ℕ} (hm : 1 ≤ m) (ha : a ≠ 0)
    (h : a * x ^ m = c) : |x| ≤ |c| := by
  have hxpow : |x| ≤ |x ^ m| := by
    rw [abs_pow]
    rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · calc |x| = |x| ^ 1 := (pow_one _).symm
        _ ≤ |x| ^ m := pow_le_pow_right₀ (Int.one_le_abs hx0) hm
  have ha1 : 1 ≤ |a| := Int.one_le_abs ha
  have hmul : |x ^ m| ≤ |a| * |x ^ m| := le_mul_of_one_le_left (abs_nonneg _) ha1
  rw [← abs_mul, h] at hmul
  exact hxpow.trans hmul

private lemma separable_C_mul_X_pow_sub_C {F : Type*} [Field F] {a b : F}
    (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n) (hnF : (n : F) ≠ 0) :
    (C a * X ^ n - C b : F[X]).Separable := by
  set f : F[X] := C a * X ^ n - C b
  have hder : derivative f = C (a * (n : F)) * X ^ (n - 1) := by
    simp [f, derivative_X_pow, mul_assoc]
  refine ⟨C (-b⁻¹), C (b⁻¹ * (n : F)⁻¹) * X, ?_⟩
  rw [hder]
  have hxp : (X : F[X]) * X ^ (n - 1) = X ^ n := by
    rw [← pow_succ', Nat.sub_add_cancel hn]
  have hzero : (-b⁻¹) * a + b⁻¹ * (n : F)⁻¹ * (a * (n : F)) = 0 := by
    field_simp [hb, hnF]
    ring
  have hone : (-b⁻¹) * (-b) = 1 := by
    rw [neg_mul_neg, inv_mul_cancel₀ hb]
  have hid :
      C (-b⁻¹) * (C a * X ^ n - C b) +
          (C (b⁻¹ * (n : F)⁻¹) * X) * (C (a * (n : F)) * X ^ (n - 1)) =
        C ((-b⁻¹) * a + b⁻¹ * (n : F)⁻¹ * (a * (n : F))) * X ^ n + C ((-b⁻¹) * (-b)) := by
    calc C (-b⁻¹) * (C a * X ^ n - C b) +
            (C (b⁻¹ * (n : F)⁻¹) * X) * (C (a * (n : F)) * X ^ (n - 1))
        = C ((-b⁻¹) * a) * X ^ n + C (b⁻¹ * (n : F)⁻¹ * (a * (n : F))) * (X * X ^ (n - 1)) +
            C ((-b⁻¹) * (-b)) := by
          simp only [C_mul, map_neg]
          ring
      _ = C ((-b⁻¹) * a + b⁻¹ * (n : F)⁻¹ * (a * (n : F))) * X ^ n + C ((-b⁻¹) * (-b)) := by
          rw [hxp, C_add]
          ring
  rw [hid, hzero, hone, map_zero, zero_mul, zero_add, map_one]

private lemma exists_injective_roots_C_mul_X_pow_sub_C {K : Type*} [Field K] [CharZero K]
    {a b : K} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ} (hn : 1 ≤ n) :
    ∃ η : Fin n → (C a * X ^ n - C b : K[X]).SplittingField,
      Function.Injective η ∧
      (∀ r, algebraMap K _ a * (η r) ^ n - algebraMap K _ b = 0) ∧
      (∀ t : (C a * X ^ n - C b : K[X]).SplittingField,
        algebraMap K _ a * t ^ n - algebraMap K _ b =
          algebraMap K _ a * ∏ r : Fin n, (t - η r)) := by
  classical
  set f : K[X] := C a * X ^ n - C b
  let L := f.SplittingField
  set fL : L[X] := f.map (algebraMap K L)
  have hsep : f.Separable :=
    separable_C_mul_X_pow_sub_C hb hn (Nat.cast_ne_zero.mpr (by omega))
  have hsepL : fL.Separable := hsep.map
  have hsplits : fL.Splits := SplittingField.splits f
  have hnodup : fL.roots.Nodup := nodup_roots hsepL
  have hf_deg : f.natDegree = n := by
    dsimp [f]
    rw [natDegree_sub_C, natDegree_C_mul ha, natDegree_X_pow]
  have hf_lc : f.leadingCoeff = a := by
    rw [leadingCoeff, hf_deg]
    change (C a * X ^ n - C b).coeff n = a
    rw [coeff_sub, coeff_C_mul_X_pow, coeff_C_of_ne_zero (by omega), sub_zero]
    simp only [↓reduceIte]
  have hfL_deg : fL.natDegree = n := by
    rw [natDegree_map_eq_of_injective (algebraMap K L).injective, hf_deg]
  have hfL_lc : fL.leadingCoeff = algebraMap K L a := by
    rw [leadingCoeff_map_of_injective (algebraMap K L).injective, hf_lc]
  have hfL_ne : fL ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hfL_deg
    omega
  have hcard_roots : fL.roots.card = n := by
    rw [← hsplits.natDegree_eq_card_roots, hfL_deg]
  have hcard_toFinset : fL.roots.toFinset.card = n := by
    rw [Multiset.toFinset_card_of_nodup hnodup, hcard_roots]
  let e : Fin n ≃ fL.roots.toFinset := (Finset.equivFinOfCardEq hcard_toFinset).symm
  let η : Fin n → L := fun r ↦ (e r).val
  have hfL_eval : ∀ t : L, fL.eval t = algebraMap K L a * t ^ n - algebraMap K L b := by
    intro t
    simp [fL, f]
  refine ⟨η, fun r₁ r₂ h ↦ e.injective (Subtype.ext h), fun r ↦ ?_, fun t ↦ ?_⟩
  · have hmem : η r ∈ fL.roots := Multiset.mem_toFinset.mp (e r).property
    have hroot : fL.eval (η r) = 0 := (mem_roots hfL_ne).mp hmem
    rwa [hfL_eval] at hroot
  · rw [← hfL_eval t, hsplits.eval_eq_prod_roots t, hfL_lc]
    congr 1
    have hroots_eq : fL.roots = fL.roots.toFinset.val :=
      (Multiset.dedup_eq_self.mpr hnodup).symm
    have hprod_fin :
        (fL.roots.map (t - ·)).prod = ∏ x ∈ fL.roots.toFinset, (t - x) := by
      conv_lhs => rw [hroots_eq]
      rfl
    rw [hprod_fin, ← Finset.prod_coe_sort fL.roots.toFinset (fun x ↦ t - x)]
    exact (Fintype.prod_equiv e (fun r ↦ t - η r) (fun x ↦ t - x.val) fun _ ↦ rfl).symm

private lemma exists_pos_nat_mul_mem_ringOfIntegers_single {K : Type*} [Field K] [NumberField K]
    (x : K) : ∃ D : ℕ, 1 ≤ D ∧ ∃ r : 𝓞 K, (D : K) * x = (r : K) := by
  obtain ⟨⟨a, d, hd_mem⟩, hx⟩ :=
    IsLocalization.surj (Algebra.algebraMapSubmonoid (𝓞 K) (nonZeroDivisors ℤ)) x
  obtain ⟨z, hz_mem, rfl⟩ := hd_mem
  have hz0 : z ≠ 0 := nonZeroDivisors.ne_zero hz_mem
  have hD_pos : 1 ≤ z.natAbs := Nat.succ_le_of_lt (Int.natAbs_pos.mpr hz0)
  have hmul : x * (z : K) = (a : K) := by
    simpa [IsScalarTower.algebraMap_apply ℤ (𝓞 K) K] using hx
  have hDZ : (z.natAbs : ℤ) = z * z.sign := by
    rcases lt_or_gt_of_ne hz0 with hz | hz
    · rw [Int.sign_eq_neg_one_of_neg hz, mul_neg_one, Int.ofNat_natAbs_of_nonpos hz.le]
    · rw [Int.sign_eq_one_of_pos hz, mul_one, Int.natAbs_of_nonneg hz.le]
  have hDK : ((z.natAbs : ℕ) : K) = (z : K) * (z.sign : K) := by
    rw [← Int.cast_natCast, hDZ, Int.cast_mul]
  refine ⟨z.natAbs, hD_pos, a * (z.sign : 𝓞 K), ?_⟩
  calc ((z.natAbs : ℕ) : K) * x
      = (z.sign : K) * (x * (z : K)) := by rw [hDK]; ring
    _ = (z.sign : K) * (a : K) := by rw [hmul]
    _ = ((a * (z.sign : 𝓞 K) : 𝓞 K) : K) := by
        simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_intCast]
        ring

private lemma exists_pos_nat_mul_mem_ringOfIntegers {K : Type*} [Field K] [NumberField K]
    (T : Finset K) : ∃ D : ℕ, 1 ≤ D ∧ ∀ x ∈ T, ∃ r : 𝓞 K, (D : K) * x = (r : K) := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨1, le_rfl, fun x hx ↦ False.elim (Finset.notMem_empty x hx)⟩
  | @insert x s _ ih =>
      obtain ⟨D₁, hD₁, r₁, hr₁⟩ := exists_pos_nat_mul_mem_ringOfIntegers_single x
      obtain ⟨D₂, hD₂, hs⟩ := ih
      refine ⟨D₁ * D₂, Nat.mul_pos hD₁ hD₂, fun y hy ↦ ?_⟩
      rcases Finset.mem_insert.mp hy with rfl | hys
      · refine ⟨(D₂ : 𝓞 K) * r₁, ?_⟩
        calc ((D₁ * D₂ : ℕ) : K) * y
            = (D₂ : K) * ((D₁ : K) * y) := by push_cast; ring
          _ = (D₂ : K) * (r₁ : K) := by rw [hr₁]
          _ = (((D₂ : 𝓞 K) * r₁ : 𝓞 K) : K) := by push_cast; ring
      · obtain ⟨r₂, hr₂⟩ := hs y hys
        refine ⟨(D₁ : 𝓞 K) * r₂, ?_⟩
        calc ((D₁ * D₂ : ℕ) : K) * y
            = (D₁ : K) * ((D₂ : K) * y) := by push_cast; ring
          _ = (D₁ : K) * (r₂ : K) := by rw [hr₂]
          _ = (((D₁ : 𝓞 K) * r₂ : 𝓞 K) : K) := by push_cast; ring

private lemma finite_two_unitEq_of_fg {L : Type*} [Field L] [CharZero L] {Γ : Subgroup Lˣ}
    (hΓ : Γ.FG) {a b : L} (ha : a ≠ 0) (hb : b ≠ 0) :
    {XY : Lˣ × Lˣ | XY.1 ∈ Γ ∧ XY.2 ∈ Γ ∧ a * (XY.1 : L) + b * (XY.2 : L) = 1}.Finite := by
  have hcoeff : ∀ i : Fin 2, (![a, b] : Fin 2 → L) i ≠ 0 := by
    intro i
    fin_cases i
    · exact ha
    · exact hb
  have hfin := TauCeti.hasFiniteNondegenerateSolutions_of_fg hΓ 2 ![a, b] hcoeff
  refine (hfin.image fun x : Fin 2 → Γ ↦ ((x 0 : Lˣ), (x 1 : Lˣ))).subset ?_
  rintro ⟨X, Y⟩ ⟨hX, hY, hXY⟩
  let x : Fin 2 → Γ := ![⟨X, hX⟩, ⟨Y, hY⟩]
  refine ⟨x, ?_, rfl⟩
  change TauCeti.IsNondegenerateSolution ![a, b] (fun i : Fin 2 ↦ ((x i : Lˣ) : L))
  rw [TauCeti.isNondegenerateSolution_fin_two_iff]
  simpa [x, mul_ne_zero ha X.ne_zero, mul_ne_zero hb Y.ne_zero] using hXY

/-! ### Section 2: Equal-Exponent Thue Finiteness Over Rings of Integers -/

/-- **Equal-exponent Thue finiteness over rings of integers**: for any number field $K$, exponent
$n \ge 3$, and nonzero algebraic integers $a, b, c \in \mathcal{O}_K$, the equation
$a x^n - b y^n = c$ has only finitely many solutions $(x, y) \in \mathcal{O}_K^2$. -/
theorem NumberField.finite_setOf_mul_pow_sub_mul_pow_eq {K : Type*} [Field K]
    [NumberField K] {n : ℕ} (hn : 3 ≤ n) {a b c : 𝓞 K} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : 𝓞 K × 𝓞 K | a * p.1 ^ n - b * p.2 ^ n = c}.Finite := by
  classical
  have haK : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  have hbK : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb
  have hcK : (c : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hc
  let g₀ : K[X] := C (a : K) * X ^ n - C (c : K)
  have hg₀_ne : g₀ ≠ 0 := by
    intro h0
    have hev : g₀.eval 0 = 0 := by rw [h0, eval_zero]
    simp [g₀, show n ≠ 0 by omega, hcK] at hev
  have hfin_zero : {p : 𝓞 K × 𝓞 K | p.2 = 0 ∧ a * p.1 ^ n - b * p.2 ^ n = c}.Finite := by
    have hS0 : {x : 𝓞 K | (x : K) ∈ g₀.roots.toFinset}.Finite :=
      g₀.roots.toFinset.finite_toSet.preimage RingOfIntegers.coe_injective.injOn
    refine (hS0.image fun x : 𝓞 K ↦ (x, (0 : 𝓞 K))).subset ?_
    rintro ⟨x, y⟩ ⟨rfl, hxy⟩
    refine ⟨x, ?_, rfl⟩
    rw [Set.mem_ofPred_eq, Multiset.mem_toFinset, mem_roots hg₀_ne, IsRoot.def]
    simp only [g₀, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
    have hxK : (a : K) * (x : K) ^ n = (c : K) := by
      have h' := congr_arg (fun z : 𝓞 K ↦ (z : K)) hxy
      simpa [show n ≠ 0 by omega] using h'
    exact sub_eq_zero.mpr hxK
  set f : K[X] := C (a : K) * X ^ n - C (b : K)
  let L := f.SplittingField
  have : NumberField L := NumberField.of_module_finite K L
  let toOL : 𝓞 K →+* 𝓞 L :=
    { toFun := fun x ↦ ⟨algebraMap K L (x : K), (x.isIntegral_coe).algebraMap⟩
      map_one' := Subtype.ext (by simp only [map_one]; rfl)
      map_mul' := fun x y ↦ Subtype.ext
        (by simp only [RingOfIntegers.coe_eq_algebraMap, map_mul]; rfl)
      map_zero' := Subtype.ext (by simp only [map_zero]; rfl)
      map_add' := fun x y ↦ Subtype.ext
        (by simp only [RingOfIntegers.coe_eq_algebraMap, map_add]; rfl) }
  have htoOL_coe : ∀ x : 𝓞 K, (toOL x : L) = algebraMap K L (x : K) := fun _ ↦ rfl
  have htoOL_inj : Function.Injective toOL := fun x y h ↦
    RingOfIntegers.coe_injective ((algebraMap K L).injective (congr_arg Subtype.val h))
  obtain ⟨η, hη_inj, _, hη_prod⟩ :=
    exists_injective_roots_C_mul_X_pow_sub_C haK hbK (by omega : 1 ≤ n)
  obtain ⟨D, hD1, hD⟩ := exists_pos_nat_mul_mem_ringOfIntegers (Finset.univ.image η)
  have hDK_ne : (D : L) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hη_mem : ∀ r : Fin n, ∃ w : 𝓞 L, (D : L) * η r = (w : L) :=
    fun r ↦ hD (η r) (Finset.mem_image_of_mem η (Finset.mem_univ r))
  choose ηtilde hηtilde using hη_mem
  have hηtilde_inj : Function.Injective ηtilde := by
    intro r₁ r₂ h
    have hL : (D : L) * η r₁ = (D : L) * η r₂ := by
      rw [hηtilde r₁, hηtilde r₂, h]
    exact hη_inj (mul_left_cancel₀ hDK_ne hL)
  set θ' : Fin 3 → 𝓞 L := fun i ↦ ηtilde ⟨i.val, by omega⟩
  have hθ'_inj : Function.Injective θ' := fun i j h ↦ by
    have hij := hηtilde_inj h
    exact Fin.ext (by simpa using congr_arg Fin.val hij)
  have hθ'10 : θ' 1 ≠ θ' 0 := hθ'_inj.ne (by decide)
  have hθ'02 : θ' 0 ≠ θ' 2 := hθ'_inj.ne (by decide)
  have hθ'10L : (θ' 1 : L) - θ' 0 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ'10 (RingOfIntegers.coe_injective h)
  have hθ'02L : (θ' 0 : L) - θ' 2 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ'02 (RingOfIntegers.coe_injective h)
  have hθ'12L : (θ' 1 : L) - θ' 2 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ'_inj.ne (by decide) (RingOfIntegers.coe_injective h)
  have hθ'20L : (θ' 2 : L) - θ' 0 ≠ 0 :=
    sub_ne_zero.mpr fun h ↦ hθ'_inj.ne (by decide) (RingOfIntegers.coe_injective h)
  set m₀ : 𝓞 L := (D : 𝓞 L) ^ n * toOL c
  have hm₀_ne : m₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero n (Nat.cast_ne_zero.mpr (by omega)))
      (by intro h0; exact hc (htoOL_inj (by simpa using h0)))
  obtain ⟨M_L, Γ, hΓ, -, hMΓ⟩ :=
    TauCeti.NumberField.exists_finset_subgroup_forall_eq_mul
      (∅ : Finset (HeightOneSpectrum (𝓞 L))) hm₀_ne
  let Tμ : Set (Fin 3 → 𝓞 L) := {μ | ∀ i, μ i ∈ (M_L : Set (𝓞 L)) ∧ μ i ≠ 0}
  have hTμ : Tμ.Finite :=
    (Set.Finite.pi' fun _ ↦ M_L.finite_toSet).subset fun μ hμ i ↦ (hμ i).1
  let coeffA : (Fin 3 → 𝓞 L) → L :=
    fun μ ↦ ((θ' 1 : L) - θ' 2) / ((θ' 1 : L) - θ' 0) * ((μ 0 : L) / μ 2)
  let coeffB : (Fin 3 → 𝓞 L) → L :=
    fun μ ↦ ((θ' 2 : L) - θ' 0) / ((θ' 1 : L) - θ' 0) * ((μ 1 : L) / μ 2)
  let unitS : (Fin 3 → 𝓞 L) → Set (Lˣ × Lˣ) :=
    fun μ ↦ {XY | XY.1 ∈ Γ ∧ XY.2 ∈ Γ ∧ coeffA μ * (XY.1 : L) + coeffB μ * (XY.2 : L) = 1}
  have hunitS : ∀ μ ∈ Tμ, (unitS μ).Finite := by
    intro μ hμ
    have hμ0 : (μ 0 : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hμ 0).2
    have hμ1 : (μ 1 : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hμ 1).2
    have hμ2 : (μ 2 : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hμ 2).2
    exact finite_two_unitEq_of_fg hΓ
      (mul_ne_zero (div_ne_zero hθ'12L hθ'10L) (div_ne_zero hμ0 hμ2))
      (mul_ne_zero (div_ne_zero hθ'20L hθ'10L) (div_ne_zero hμ1 hμ2))
  let ratioFrom : (Fin 3 → 𝓞 L) → Lˣ × Lˣ → L := fun μ XY ↦
    let t := ((μ 0 : L) / μ 2) * (XY.1 : L)
    (((θ' 0 : L) - t * θ' 2) / (1 - t)) / (D : L)
  let Q : Set L := ⋃ μ ∈ Tμ, ratioFrom μ '' unitS μ
  have hQ : Q.Finite := hTμ.biUnion fun μ hμ ↦ (hunitS μ hμ).image (ratioFrom μ)
  let rootsFor : L → Set L := fun q ↦
    ((C (algebraMap K L (a : K) * q ^ n - algebraMap K L (b : K)) * X ^ n -
      C (algebraMap K L (c : K))).roots.toFinset : Set L)
  have hPairFin : (⋃ q ∈ Q, (fun w : L ↦ (q * w, w)) '' rootsFor q).Finite :=
    hQ.biUnion fun q _ ↦ (Finset.finite_toSet _).image _
  have hfin_nz : {p : 𝓞 K × 𝓞 K | p.2 ≠ 0 ∧ a * p.1 ^ n - b * p.2 ^ n = c}.Finite := by
    let emb : 𝓞 K × 𝓞 K → L × L := fun p ↦ (algebraMap K L (p.1 : K), algebraMap K L (p.2 : K))
    have hemb_inj : Function.Injective emb := by
      intro p₁ p₂ h
      have h1 : (p₁.1 : K) = (p₂.1 : K) := (algebraMap K L).injective (Prod.ext_iff.mp h).1
      have h2 : (p₁.2 : K) = (p₂.2 : K) := (algebraMap K L).injective (Prod.ext_iff.mp h).2
      exact Prod.ext (RingOfIntegers.coe_injective h1) (RingOfIntegers.coe_injective h2)
    refine (hPairFin.preimage hemb_inj.injOn).subset fun p hp ↦ ?_
    · rcases p with ⟨x, y⟩
      rcases hp with ⟨hy0, hxy⟩
      have hyK : (y : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hy0
      have hyL : algebraMap K L (y : K) ≠ 0 :=
        (map_ne_zero_iff _ (algebraMap K L).injective).mpr hyK
      let xL : 𝓞 L := (D : 𝓞 L) * toOL x
      let yL : 𝓞 L := toOL y
      have hprod_id :
          toOL a * ∏ r : Fin n, (xL - ηtilde r * yL) = m₀ := by
        apply RingOfIntegers.coe_injective
        have hfac :
            ∏ r : Fin n, ((xL : L) - (ηtilde r : L) * (yL : L)) =
              ((D : L) * algebraMap K L (y : K)) ^ n *
                ∏ r : Fin n, (algebraMap K L (x : K) / algebraMap K L (y : K) - η r) := by
          have hterm : ∀ r : Fin n,
              (xL : L) - (ηtilde r : L) * (yL : L) =
                ((D : L) * algebraMap K L (y : K)) *
                  (algebraMap K L (x : K) / algebraMap K L (y : K) - η r) := by
            intro r
            rw [← hηtilde r, show (xL : L) = (D : L) * algebraMap K L (x : K) from by
              simp [xL, htoOL_coe], htoOL_coe]
            field_simp [hyL]
          simp_rw [hterm, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
            Fintype.card_fin]
          ring
        calc ((toOL a * ∏ r : Fin n, (xL - ηtilde r * yL) : 𝓞 L) : L)
            = algebraMap K L (a : K) * ∏ r : Fin n, ((xL : L) - (ηtilde r : L) * (yL : L)) := by
              simp [htoOL_coe]
          _ = (D : L) ^ n * (algebraMap K L (y : K) ^ n *
                (algebraMap K L (a : K) *
                  ∏ r : Fin n, (algebraMap K L (x : K) / algebraMap K L (y : K) - η r))) := by
              rw [hfac]; ring
          _ = (D : L) ^ n * (algebraMap K L (y : K) ^ n *
                (algebraMap K L (a : K) * (algebraMap K L (x : K) / algebraMap K L (y : K)) ^ n -
                  algebraMap K L (b : K))) := by
              rw [hη_prod (algebraMap K L (x : K) / algebraMap K L (y : K))]
          _ = (D : L) ^ n * (algebraMap K L (a : K) * algebraMap K L (x : K) ^ n -
                algebraMap K L (b : K) * algebraMap K L (y : K) ^ n) := by
              rw [div_pow]
              field_simp [hyL]
          _ = (D : L) ^ n * algebraMap K L (c : K) := by
              have hxyL : algebraMap K L (a : K) * algebraMap K L (x : K) ^ n -
                  algebraMap K L (b : K) * algebraMap K L (y : K) ^ n = algebraMap K L (c : K) := by
                have h' := congr_arg (fun z : 𝓞 K ↦ algebraMap K L (z : K)) hxy
                simpa using h'
              rw [hxyL]
          _ = (m₀ : L) := by simp [m₀, htoOL_coe]
      have hdvd : ∀ r : Fin n, xL - ηtilde r * yL ∣ m₀ := fun r ↦
        dvd_trans (Finset.dvd_prod_of_mem (fun r : Fin n ↦ xL - ηtilde r * yL) (Finset.mem_univ r))
          ⟨toOL a, by rw [← hprod_id, mul_comm]⟩
      have hne : ∀ i : Fin 3, xL - θ' i * yL ≠ 0 := by
        intro i h0
        apply hm₀_ne
        exact zero_dvd_iff.mp (h0 ▸ hdvd ⟨i.val, by omega⟩)
      have hval : ∀ i : Fin 3, ∀ v ∉ (∅ : Set (HeightOneSpectrum (𝓞 L))),
          v.intValuation m₀ ≤ v.intValuation (xL - θ' i * yL) := by
        intro i v _
        obtain ⟨w, hw⟩ := hdvd ⟨i.val, by omega⟩
        calc v.intValuation m₀
            = v.intValuation (xL - θ' i * yL) * v.intValuation w := by rw [hw, map_mul]
          _ ≤ v.intValuation (xL - θ' i * yL) :=
              mul_le_of_le_one_right' (v.intValuation_le_one w)
      obtain ⟨μ, hμ, γ, hγ, hfac, hunit⟩ :=
        TauCeti.NumberField.exists_mul_add_mul_eq_one_of_forall_intValuation_le
          (fun β hβ hv ↦ hMΓ β hβ fun v hvP ↦ hv v hvP) hθ'10 hne
          (fun i v hv ↦ hval i v (by simp))
      let XY : Lˣ × Lˣ := (γ 0 / γ 2, γ 1 / γ 2)
      have hXY_mem : XY ∈ unitS μ :=
        ⟨div_mem (hγ 0) (hγ 2), div_mem (hγ 1) (hγ 2), hunit⟩
      have hq_mem : algebraMap K L (x : K) / algebraMap K L (y : K) ∈ Q := by
        have ht : (((μ 0 : L) / μ 2) * (XY.1 : L)) * ((xL : L) - (θ' 2 : L) * (yL : L)) =
            (xL : L) - (θ' 0 : L) * (yL : L) := by
          have hμ2 : (μ 2 : L) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr (hμ 2).2
          rw [hfac 2, hfac 0]
          simp only [XY, Units.val_div_eq_div_val]
          field_simp [hμ2, (γ 2).ne_zero]
        have hyL_int : (yL : L) ≠ 0 := by simpa [yL, htoOL_coe] using hyL
        have hdiv := TauCeti.div_eq_sub_mul_div_one_sub_of_mul_sub_mul_eq
          (sub_ne_zero.mp hθ'02L) hyL_int ht
        have hq_eq : algebraMap K L (x : K) / algebraMap K L (y : K) = ratioFrom μ XY := by
          have h1 : (xL : L) / (yL : L) =
              (D : L) * (algebraMap K L (x : K) / algebraMap K L (y : K)) := by
            simp [xL, yL, htoOL_coe]; ring
          dsimp [ratioFrom]
          rw [← hdiv, h1, mul_div_cancel_left₀ _ hDK_ne]
        rw [hq_eq]
        exact Set.mem_biUnion (x := μ) hμ ⟨XY, hXY_mem, rfl⟩
      set q : L := algebraMap K L (x : K) / algebraMap K L (y : K)
      have hroot_y : algebraMap K L (y : K) ∈ rootsFor q := by
        set Pq : L[X] :=
          C (algebraMap K L (a : K) * q ^ n - algebraMap K L (b : K)) * X ^ n -
            C (algebraMap K L (c : K))
        have hcL : algebraMap K L (c : K) ≠ 0 :=
          (map_ne_zero_iff _ (algebraMap K L).injective).mpr hcK
        have hPq_ne : Pq ≠ 0 := by
          intro h0
          have hev : Pq.eval 0 = 0 := by rw [h0, eval_zero]
          simp [Pq, show n ≠ 0 by omega, hcL] at hev
        rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hPq_ne, IsRoot.def]
        simp only [Pq, eval_sub, eval_mul, eval_C, eval_pow, eval_X]
        have hq_pow : q * algebraMap K L (y : K) = algebraMap K L (x : K) :=
          div_mul_cancel₀ _ hyL
        have hxyL : algebraMap K L (a : K) * algebraMap K L (x : K) ^ n -
            algebraMap K L (b : K) * algebraMap K L (y : K) ^ n = algebraMap K L (c : K) := by
          have h' := congr_arg (fun z : 𝓞 K ↦ algebraMap K L (z : K)) hxy
          simpa using h'
        calc (algebraMap K L (a : K) * q ^ n - algebraMap K L (b : K)) *
                algebraMap K L (y : K) ^ n - algebraMap K L (c : K)
            = algebraMap K L (a : K) * (q * algebraMap K L (y : K)) ^ n -
                algebraMap K L (b : K) * algebraMap K L (y : K) ^ n -
                algebraMap K L (c : K) := by ring
          _ = 0 := by rw [hq_pow, hxyL, sub_self]
      refine Set.mem_biUnion hq_mem ⟨algebraMap K L (y : K), hroot_y, ?_⟩
      simp [emb, q, div_mul_cancel₀ _ hyL]
  exact (hfin_zero.union hfin_nz).subset fun p hp ↦ by
    by_cases hy : p.2 = 0
    · exact Or.inl ⟨hy, hp⟩
    · exact Or.inr ⟨hy, hp⟩

/-! ### Section 3: Selmer-Group Reduction for $a x^m - b y^n = c$ ($m \ge 2, n \ge 3$) -/

private lemma finite_setOf_mul_pow_sub_mul_pow_eq_of_three_le_right {m n : ℕ} (hm : 2 ≤ m)
    (hn : 3 ≤ n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.1 ^ m - b * p.2 ^ n = c}.Finite := by
  classical
  have hfin_zero : {p : ℤ × ℤ | p.2 = 0 ∧ a * p.1 ^ m - b * p.2 ^ n = c}.Finite := by
    refine ((Set.finite_Icc (-|c|) |c|).prod (Set.finite_singleton (0 : ℤ))).subset ?_
    rintro ⟨x, y⟩ ⟨rfl, hxy⟩
    have hxpow : a * x ^ m = c := by simpa [show n ≠ 0 by omega] using hxy
    exact ⟨abs_le.mp (abs_le_of_mul_pow_eq (by omega) ha hxpow), rfl⟩
  let C' : ℤ := c * a ^ (m - 1)
  let B' : ℤ := b * a ^ (m - 1)
  have hC' : C' ≠ 0 := mul_ne_zero hc (pow_ne_zero (m - 1) ha)
  have hB' : B' ≠ 0 := mul_ne_zero hb (pow_ne_zero (m - 1) ha)
  have hC'Q : (C' : ℚ) ≠ 0 := Int.cast_ne_zero.mpr hC'
  let g : ℚ[X] := C (1 : ℚ) * X ^ m - C (C' : ℚ)
  let K := g.SplittingField
  have : NumberField K := NumberField.of_module_finite ℚ K
  obtain ⟨θQ, hθQ_inj, hθQ_root, hθQ_prod⟩ :=
    exists_injective_roots_C_mul_X_pow_sub_C (K := ℚ) one_ne_zero hC'Q (by omega : 1 ≤ m)
  have hθ_int : ∀ k : Fin m, IsIntegral ℤ (θQ k) := by
    intro k
    refine ⟨X ^ m - C C', monic_X_pow_sub_C C' (by omega : m ≠ 0), ?_⟩
    have hr := hθQ_root k
    simp only [map_one, one_mul, map_intCast] at hr
    rw [eval₂_sub, eval₂_X_pow, eval₂_C, eq_intCast]
    exact hr
  let θ : Fin m → 𝓞 K := fun k ↦ ⟨θQ k, hθ_int k⟩
  have hθ_inj : Function.Injective θ := fun j k h ↦ hθQ_inj (congr_arg Subtype.val h)
  let M₀ : 𝓞 K := (B' : 𝓞 K) * ∏ j : Fin m, ∏ k ∈ Finset.univ.erase j, (θ j - θ k)
  have hM₀_ne : M₀ ≠ 0 := by
    refine mul_ne_zero (Int.cast_ne_zero.mpr hB') ?_
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ Finset.prod_ne_zero_iff.mpr fun k hk ↦ ?_
    exact sub_ne_zero.mpr (hθ_inj.ne (Finset.ne_of_mem_erase hk).symm)
  have hP_fin : {v : HeightOneSpectrum (𝓞 K) | M₀ ∈ v.asIdeal}.Finite := by
    have hI : Ideal.span {M₀} ≠ ⊥ := by
      rwa [ne_eq, Ideal.span_singleton_eq_bot]
    refine (Ideal.finite_factors hI).subset fun v hv ↦ ?_
    rw [Set.mem_ofPred_eq, Ideal.dvd_span_singleton]
    exact hv
  let P : Set (HeightOneSpectrum (𝓞 K)) := {v | M₀ ∈ v.asIdeal}
  have : NeZero n := ⟨by omega⟩
  have : Finite (selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n)) :=
    finite_selmerGroup_of_numberField K P n hP_fin
  let rep : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) → Kˣ :=
    fun s ↦ (Quotient.exists_rep (s : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)).choose
  have hrep : ∀ s : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n),
      QuotientGroup.mk (rep s) = (s : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) :=
    fun s ↦ (Quotient.exists_rep (s : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range)).choose_spec
  let Tinv : Finset K := (Set.finite_range fun s ↦ ((rep s)⁻¹ : K)).toFinset
  let Tdir : Finset K := (Set.finite_range fun s ↦ (rep s : K)).toFinset
  obtain ⟨D, hD1, hD⟩ := exists_pos_nat_mul_mem_ringOfIntegers (Tinv ∪ Tdir)
  have hDK_ne : (D : K) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hrInv_ex : ∀ s, ∃ r : 𝓞 K, (D : K) * ((rep s)⁻¹ : K) = (r : K) := fun s ↦
    hD _ (Finset.mem_union_left Tdir ((Set.Finite.mem_toFinset _).mpr ⟨s, rfl⟩))
  have hrDir_ex : ∀ s, ∃ r : 𝓞 K, (D : K) * (rep s : K) = (r : K) := fun s ↦
    hD _ (Finset.mem_union_right Tinv ((Set.Finite.mem_toFinset _).mpr ⟨s, rfl⟩))
  choose rInv hrInv using hrInv_ex
  choose rDir hrDir using hrDir_ex
  let k₀ : Fin m := ⟨0, by omega⟩
  let k₁ : Fin m := ⟨1, by omega⟩
  have hk_ne : k₁ ≠ k₀ := fun h ↦ by
    have hv := congr_arg Fin.val h
    simp [k₀, k₁] at hv
  have hθ_diff_ne : (D : 𝓞 K) ^ (n + 1) * (θ k₁ - θ k₀) ≠ 0 :=
    mul_ne_zero (pow_ne_zero (n + 1) (Nat.cast_ne_zero.mpr (by omega)))
      (sub_ne_zero.mpr (hθ_inj.ne hk_ne))
  have hrDir_ne : ∀ s, rDir s ≠ 0 := by
    intro s h0
    have hK : (D : K) * (rep s : K) = 0 := by
      rw [hrDir s, h0, RingOfIntegers.coe_eq_zero_iff]
    exact (mul_ne_zero hDK_ne (rep s).ne_zero) hK
  let ringSols : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) →
      selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) → Set (𝓞 K × 𝓞 K) :=
    fun s₀ s₁ ↦ {p : 𝓞 K × 𝓞 K |
      rDir s₀ * p.1 ^ n - rDir s₁ * p.2 ^ n = (D : 𝓞 K) ^ (n + 1) * (θ k₁ - θ k₀)}
  have hringSols_fin : ∀ s₀ s₁, (ringSols s₀ s₁).Finite := fun s₀ s₁ ↦
    NumberField.finite_setOf_mul_pow_sub_mul_pow_eq hn (hrDir_ne s₀) (hrDir_ne s₁) hθ_diff_ne
  let zKSet : Set K := ⋃ s₀, ⋃ s₁,
    (fun p : 𝓞 K × 𝓞 K ↦ (θ k₀ : K) + (rep s₀ : K) * ((p.1 : K) / (D : K)) ^ n) ''
      ringSols s₀ s₁
  have hzK_fin : zKSet.Finite := Set.finite_iUnion fun s₀ ↦ Set.finite_iUnion fun s₁ ↦
    (hringSols_fin s₀ s₁).image _
  have hz_fin : {z : ℤ | ∃ y : ℤ, y ≠ 0 ∧ z ^ m - C' = B' * y ^ n}.Finite := by
    refine (hzK_fin.preimage Int.cast_injective.injOn).subset ?_
    rintro z ⟨y, hy0, hzy⟩
    have hzyK : ∏ k : Fin m, ((z : 𝓞 K) - θ k) = (B' : 𝓞 K) * (y : 𝓞 K) ^ n := by
      apply RingOfIntegers.coe_injective
      have hprodK := hθQ_prod (z : K)
      simp only [map_one, one_mul, map_intCast] at hprodK
      have hzyK' : (z : K) ^ m - (C' : K) = (B' : K) * (y : K) ^ n := by exact_mod_cast hzy
      push_cast [θ, IsScalarTower.algebraMap_apply ℤ (𝓞 K) K]
      exact hprodK.symm.trans hzyK'
    have hfactor_ne : ∀ k : Fin m, (z : 𝓞 K) - θ k ≠ 0 := by
      intro k hk0
      have hprod0 : ∏ j : Fin m, ((z : 𝓞 K) - θ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ k) hk0
      rw [hzyK] at hprod0
      exact (mul_ne_zero (Int.cast_ne_zero.mpr hB')
        (pow_ne_zero n (Int.cast_ne_zero.mpr hy0))) hprod0
    let u : Fin m → Kˣ := fun k ↦
      Units.mk0 (((z : 𝓞 K) - θ k : 𝓞 K) : K) (RingOfIntegers.coe_ne_zero_iff.mpr (hfactor_ne k))
    have hsel : ∀ k : Fin m,
        (QuotientGroup.mk (u k) : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) ∈
          selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) := by
      intro k v hvP
      rw [HeightOneSpectrum.valuationOfNeZeroMod_mk_eq_one_iff]
      have hv_M0 : M₀ ∉ v.asIdeal := hvP
      have hv_B' : v.intValuation (B' : 𝓞 K) = 1 := by
        rw [HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl, Ideal.mem_primeCompl_iff]
        intro hmem
        exact hv_M0 (Ideal.mem_of_dvd v.asIdeal (dvd_mul_right (B' : 𝓞 K) _) hmem)
      by_cases hvk : (z : 𝓞 K) - θ k ∈ v.asIdeal
      · have hv_other : ∀ j ∈ Finset.univ.erase k,
            v.intValuation ((z : 𝓞 K) - θ j) = 1 := by
          intro j hj
          have hjk : j ≠ k := Finset.ne_of_mem_erase hj
          rw [HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl, Ideal.mem_primeCompl_iff]
          intro hvj
          have hdiff : θ j - θ k ∈ v.asIdeal := by
            have hsub : θ j - θ k = ((z : 𝓞 K) - θ k) - ((z : 𝓞 K) - θ j) := by ring
            rw [hsub]
            exact v.asIdeal.sub_mem hvk hvj
          have hdvd_diff : θ j - θ k ∣ M₀ := by
            refine dvd_trans ?_ (dvd_mul_left _ (B' : 𝓞 K))
            refine dvd_trans ?_ (Finset.dvd_prod_of_mem _ (Finset.mem_univ j))
            exact Finset.dvd_prod_of_mem _ (Finset.mem_erase.mpr ⟨hjk.symm, Finset.mem_univ k⟩)
          exact hv_M0 (Ideal.mem_of_dvd v.asIdeal hdvd_diff hdiff)
        have hval_prod : v.intValuation ((z : 𝓞 K) - θ k) = v.intValuation (y : 𝓞 K) ^ n := by
          have hvp := congr_arg v.intValuation hzyK
          rw [map_prod, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k),
            Finset.prod_eq_one hv_other, mul_one, map_mul, map_pow, hv_B', one_mul] at hvp
          exact hvp
        have hvalK : v.valuation K (u k : K) = v.valuation K ((y : 𝓞 K) : K) ^ n := by
          calc v.valuation K (u k : K)
              = v.intValuation ((z : 𝓞 K) - θ k) := v.valuation_of_algebraMap _
            _ = v.intValuation (y : 𝓞 K) ^ n := hval_prod
            _ = v.valuation K ((y : 𝓞 K) : K) ^ n := by rw [v.valuation_of_algebraMap]
        rw [hvalK, WithZero.log_pow, nsmul_eq_mul]
        exact dvd_mul_right _ _
      · have hv_1 : v.intValuation ((z : 𝓞 K) - θ k) = 1 :=
          (HeightOneSpectrum.intValuation_eq_one_iff_mem_primeCompl v _).mpr hvk
        have hvalK : v.valuation K (u k : K) = 1 := by
          calc v.valuation K (u k : K)
              = v.intValuation ((z : 𝓞 K) - θ k) := v.valuation_of_algebraMap _
            _ = 1 := hv_1
        simp [hvalK]
    let s₀ : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) :=
      ⟨QuotientGroup.mk (u k₀), hsel k₀⟩
    let s₁ : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n) :=
      ⟨QuotientGroup.mk (u k₁), hsel k₁⟩
    have ex_α : ∀ (k : Fin m) (s : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n)),
        QuotientGroup.mk (u k) = (s : Kˣ ⧸ (powMonoidHom n : Kˣ →* Kˣ).range) →
        ∃ α : Kˣ, u k = rep s * α ^ n := by
      intro k s hs
      have hq : QuotientGroup.mk (rep s) = QuotientGroup.mk (u k) := (hrep s).trans hs.symm
      obtain ⟨α, hα⟩ := QuotientGroup.eq.mp hq
      refine ⟨α, ?_⟩
      change α ^ n = (rep s)⁻¹ * u k at hα
      rw [hα, mul_inv_cancel_left]
    obtain ⟨α₀, hα₀⟩ := ex_α k₀ s₀ rfl
    obtain ⟨α₁, hα₁⟩ := ex_α k₁ s₁ rfl
    have ex_αtilde :
        ∀ (k : Fin m) (s : selmerGroup (R := 𝓞 K) (K := K) (S := P) (n := n)) (α : Kˣ),
        u k = rep s * α ^ n → ∃ αtilde : 𝓞 K, (αtilde : K) = (D : K) * (α : K) := by
      intro k s α hfac
      have hpow : ((D : K) * (α : K)) ^ n =
          (((D : 𝓞 K) ^ (n - 1) * rInv s * ((z : 𝓞 K) - θ k) : 𝓞 K) : K) := by
        have hpow_fac : (α : K) ^ n = (rep s : K)⁻¹ * (u k : K) := by
          have hK := congr_arg (fun g : Kˣ ↦ (g : K)) hfac
          rw [Units.val_mul, Units.val_pow_eq_pow_val] at hK
          rw [hK, inv_mul_cancel_left₀ (rep s).ne_zero]
        calc ((D : K) * (α : K)) ^ n
            = (D : K) ^ n * (α : K) ^ n := mul_pow _ _ n
          _ = (D : K) ^ (n - 1) * (D : K) * (((rep s)⁻¹ : K) * (u k : K)) := by
              rw [hpow_fac, ← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ n)]
          _ = (D : K) ^ (n - 1) * ((D : K) * ((rep s)⁻¹ : K)) * (u k : K) := by ring
          _ = (D : K) ^ (n - 1) * (rInv s : K) * (((z : 𝓞 K) - θ k : 𝓞 K) : K) := by
              rw [hrInv s]
              rfl
          _ = (((D : 𝓞 K) ^ (n - 1) * rInv s * ((z : 𝓞 K) - θ k) : 𝓞 K) : K) := by
              push_cast; ring
      have hint : IsIntegral (𝓞 K) (((D : K) * (α : K)) ^ n) := by
        rw [hpow]
        exact isIntegral_algebraMap
      exact IsIntegrallyClosed.exists_algebraMap_eq_of_isIntegral_pow (R := 𝓞 K)
        (by omega : 0 < n) hint
    obtain ⟨αtilde₀, hαtilde₀⟩ := ex_αtilde k₀ s₀ α₀ hα₀
    obtain ⟨αtilde₁, hαtilde₁⟩ := ex_αtilde k₁ s₁ α₁ hα₁
    have hring_mem : (αtilde₀, αtilde₁) ∈ ringSols s₀ s₁ := by
      apply RingOfIntegers.coe_injective
      have hsub : (u k₀ : K) - (u k₁ : K) = (θ k₁ : K) - (θ k₀ : K) := by
        simp only [u, Units.val_mk0, RingOfIntegers.coe_eq_algebraMap, map_sub]
        ring
      have h0K : (u k₀ : K) = (rep s₀ : K) * (α₀ : K) ^ n := by
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congr_arg (fun g : Kˣ ↦ (g : K)) hα₀
      have h1K : (u k₁ : K) = (rep s₁ : K) * (α₁ : K) ^ n := by
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congr_arg (fun g : Kˣ ↦ (g : K)) hα₁
      have hα0' : algebraMap (𝓞 K) K αtilde₀ = (D : K) * (α₀ : K) := hαtilde₀
      have hα1' : algebraMap (𝓞 K) K αtilde₁ = (D : K) * (α₁ : K) := hαtilde₁
      calc ((rDir s₀ * αtilde₀ ^ n - rDir s₁ * αtilde₁ ^ n : 𝓞 K) : K)
          = (rDir s₀ : K) * ((D : K) * (α₀ : K)) ^ n -
              (rDir s₁ : K) * ((D : K) * (α₁ : K)) ^ n := by
            simp only [RingOfIntegers.coe_eq_algebraMap, map_sub, map_mul, map_pow, hα0', hα1']
        _ = (D : K) ^ (n + 1) *
              ((rep s₀ : K) * (α₀ : K) ^ n - (rep s₁ : K) * (α₁ : K) ^ n) := by
            rw [← hrDir s₀, ← hrDir s₁, pow_succ']
            ring
        _ = (D : K) ^ (n + 1) * ((θ k₁ : K) - (θ k₀ : K)) := by rw [← h0K, ← h1K, hsub]
        _ = (((D : 𝓞 K) ^ (n + 1) * (θ k₁ - θ k₀) : 𝓞 K) : K) := by
            simp only [RingOfIntegers.coe_eq_algebraMap, map_mul, map_pow, map_natCast, map_sub]
    have hzK_eq : (z : K) = (θ k₀ : K) + (rep s₀ : K) * ((αtilde₀ : K) / (D : K)) ^ n := by
      have h0K : (u k₀ : K) = (rep s₀ : K) * (α₀ : K) ^ n := by
        simpa [Units.val_mul, Units.val_pow_eq_pow_val] using congr_arg (fun g : Kˣ ↦ (g : K)) hα₀
      have hα_div : (αtilde₀ : K) / (D : K) = (α₀ : K) := by
        rw [hαtilde₀, mul_div_cancel_left₀ _ hDK_ne]
      rw [hα_div, ← h0K]
      simp [u]
    refine Set.mem_iUnion.mpr ⟨s₀, Set.mem_iUnion.mpr ⟨s₁, ⟨(αtilde₀, αtilde₁), hring_mem, ?_⟩⟩⟩
    exact hzK_eq.symm
  have hfin_nz : {p : ℤ × ℤ | p.2 ≠ 0 ∧ a * p.1 ^ m - b * p.2 ^ n = c}.Finite := by
    let B : ℤ → ℤ := fun z ↦ |z ^ m - C'|
    have hU :
        (⋃ z ∈ {z : ℤ | ∃ y : ℤ, y ≠ 0 ∧ z ^ m - C' = B' * y ^ n},
          {z / a} ×ˢ Set.Icc (-B z) (B z)).Finite :=
      hz_fin.biUnion fun z _ ↦ (Set.finite_singleton _).prod (Set.finite_Icc (-B z) (B z))
    refine hU.subset fun ⟨x, y⟩ ⟨hy0, hxy⟩ ↦ ?_
    set z : ℤ := a * x
    have hzm : z ^ m - C' = B' * y ^ n := by
      have hmul := congr_arg (fun w : ℤ ↦ a ^ (m - 1) * w) hxy
      have hm1 : a ^ (m - 1) * (a * x ^ m) = z ^ m := by
        calc a ^ (m - 1) * (a * x ^ m)
            = (a ^ (m - 1) * a) * x ^ m := by ring
          _ = a ^ m * x ^ m := by rw [← pow_succ, Nat.sub_add_cancel (by omega : 1 ≤ m)]
          _ = (a * x) ^ m := (mul_pow a x m).symm
      calc z ^ m - C'
          = a ^ (m - 1) * (a * x ^ m - b * y ^ n) + B' * y ^ n - C' := by
            rw [mul_sub, hm1]; simp [B']; ring
        _ = B' * y ^ n := by rw [hmul]; simp [C']; ring
    have hx_eq : x = z / a := by
      rw [show z = a * x from rfl, Int.mul_ediv_cancel_left x ha]
    have hy_bd : |y| ≤ B z := by
      have hby : B' * y ^ n = z ^ m - C' := hzm.symm
      exact abs_le_of_mul_pow_eq (by omega) hB' hby
    exact Set.mem_biUnion ⟨y, hy0, hzm⟩ ⟨hx_eq, abs_le.mp hy_bd⟩
  exact (hfin_zero.union hfin_nz).subset fun p hp ↦ by
    by_cases hy : p.2 = 0
    · exact Or.inl ⟨hy, hp⟩
    · exact Or.inr ⟨hy, hp⟩

/-! ### Section 4: Public API for Power Differences, Quadratic Cases, Pell, and Sharpness -/

namespace Int

/-- **Finiteness of exponential-free power differences**: for exponents $m, n \ge 2$ with
$\max(m, n) \ge 3$ and nonzero integers $a, b, c \in \mathbb{Z}$, the equation
$a x^m - b y^n = c$ has only finitely many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_mul_pow_sub_mul_pow_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : 3 ≤ max m n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.1 ^ m - b * p.2 ^ n = c}.Finite := by
  rcases le_max_iff.mp hmn with hm3 | hn3
  · have hswap :
        {p : ℤ × ℤ | (-b) * p.1 ^ n - (-a) * p.2 ^ m = c}.Finite :=
      finite_setOf_mul_pow_sub_mul_pow_eq_of_three_le_right hn hm3
        (neg_ne_zero.mpr hb) (neg_ne_zero.mpr ha) hc
    refine (hswap.image fun p : ℤ × ℤ ↦ (p.2, p.1)).subset ?_
    rintro ⟨x, y⟩ hxy
    refine ⟨(y, x), ?_, rfl⟩
    change (-b) * y ^ n - (-a) * x ^ m = c
    change a * x ^ m - b * y ^ n = c at hxy
    linarith
  · exact finite_setOf_mul_pow_sub_mul_pow_eq_of_three_le_right hm hn3 ha hb hc

/-- **Finiteness of exponential-free power sums**: for exponents $m, n \ge 2$ with
$\max(m, n) \ge 3$ and nonzero integers $a, b, c \in \mathbb{Z}$, the equation
$a x^m + b y^n = c$ has only finitely many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_mul_pow_add_mul_pow_eq {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : 3 ≤ max m n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.1 ^ m + b * p.2 ^ n = c}.Finite := by
  refine (finite_setOf_mul_pow_sub_mul_pow_eq hm hn hmn ha (neg_ne_zero.mpr hb) hc).subset ?_
  intro ⟨x, y⟩ hxy
  change a * x ^ m - (-b) * y ^ n = c
  change a * x ^ m + b * y ^ n = c at hxy
  linarith

/-- **Finiteness of binomial-plus-constant equations for all $m, n \ge 2$ with $\max(m, n) \ge 3$**:
for nonzero integers $a, b, c \in \mathbb{Z}$, the equation $a y^m = b x^n + c$ has only finitely
many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_binomialConst_of_two_le {m n : ℕ} (hm : 2 ≤ m) (hn : 2 ≤ n)
    (hmn : 3 ≤ max m n) {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    {p : ℤ × ℤ | a * p.2 ^ m = b * p.1 ^ n + c}.Finite := by
  have hswap := finite_setOf_mul_pow_sub_mul_pow_eq hm hn hmn ha hb hc
  refine (hswap.image fun p : ℤ × ℤ ↦ (p.2, p.1)).subset ?_
  rintro ⟨x, y⟩ hxy
  refine ⟨(y, x), ?_, rfl⟩
  change a * y ^ m - b * x ^ n = c
  change a * y ^ m = b * x ^ n + c at hxy
  linarith

/-- **Quadratic factorable difference finiteness**: when $a, b, c \in \mathbb{Z}$ are nonzero and
$a b$ is a square, the quadratic difference equation $a x^2 - b y^2 = c$ has only finitely many
integer solutions $(x, y) \in \mathbb{Z}^2$ (covering in particular $i x^2 - i y^2 = c$). -/
theorem finite_setOf_mul_sq_sub_mul_sq_eq_of_isSquare {a b c : ℤ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (hab : IsSquare (a * b)) :
    {p : ℤ × ℤ | a * p.1 ^ 2 - b * p.2 ^ 2 = c}.Finite := by
  rcases hab with ⟨k, hk⟩
  have hk_ne : k ≠ 0 := by
    intro hk0
    rw [hk0, mul_zero] at hk
    exact (mul_ne_zero ha hb) hk
  have hac : a * c ≠ 0 := mul_ne_zero ha hc
  let D : Set ℤ := Set.Icc (-|a * c|) |a * c|
  have hUV : (D ×ˢ D).Finite :=
    (Set.finite_Icc (-|a * c|) |a * c|).prod (Set.finite_Icc (-|a * c|) |a * c|)
  let decode : ℤ × ℤ → ℤ × ℤ := fun uv ↦ ((uv.1 + uv.2) / (2 * a), (uv.2 - uv.1) / (2 * k))
  refine (hUV.image decode).subset ?_
  rintro ⟨x, y⟩ hxy
  change a * x ^ 2 - b * y ^ 2 = c at hxy
  let u : ℤ := a * x - k * y
  let v : ℤ := a * x + k * y
  have huv : u * v = a * c := by
    calc (a * x - k * y) * (a * x + k * y)
        = a * (a * x ^ 2) - (k * k) * y ^ 2 := by ring
      _ = a * (a * x ^ 2 - b * y ^ 2) := by rw [← hk]; ring
      _ = a * c := by rw [hxy]
  have hu_dvd : u ∣ a * c := ⟨v, huv.symm⟩
  have hv_dvd : v ∣ a * c := ⟨u, by rw [mul_comm v u, huv]⟩
  have huD : u ∈ D :=
    abs_le.mp (Int.le_of_dvd (abs_pos.mpr hac) ((abs_dvd_abs u (a * c)).mpr hu_dvd))
  have hvD : v ∈ D :=
    abs_le.mp (Int.le_of_dvd (abs_pos.mpr hac) ((abs_dvd_abs v (a * c)).mpr hv_dvd))
  refine ⟨(u, v), ⟨huD, hvD⟩, ?_⟩
  have hx_eq : (u + v) / (2 * a) = x := by
    rw [show u + v = (2 * a) * x by dsimp [u, v]; ring]
    exact Int.mul_ediv_cancel_left x (mul_ne_zero two_ne_zero ha)
  have hy_eq : (v - u) / (2 * k) = y := by
    rw [show v - u = (2 * k) * y by dsimp [u, v]; ring]
    exact Int.mul_ediv_cancel_left y (mul_ne_zero two_ne_zero hk_ne)
  exact Prod.ext hx_eq hy_eq

/-- **Definite quadratic equation finiteness**: when $a, b, c \in \mathbb{Z}$ satisfy $a b < 0$, the
equation $a x^2 - b y^2 = c$ defines a compact ellipse over $\mathbb{R}$ and hence has only
finitely many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem finite_setOf_mul_sq_sub_mul_sq_eq_of_mul_neg {a b c : ℤ} (hab : a * b < 0) :
    {p : ℤ × ℤ | a * p.1 ^ 2 - b * p.2 ^ 2 = c}.Finite := by
  have ha_ne : a ≠ 0 := fun h ↦ by simp [h] at hab
  have hb_ne : b ≠ 0 := fun h ↦ by simp [h] at hab
  refine ((Set.finite_Icc (-|c|) |c|).prod (Set.finite_Icc (-|c|) |c|)).subset ?_
  rintro ⟨x, y⟩ hxy
  change a * x ^ 2 - b * y ^ 2 = c at hxy
  have hsum : |a| * x ^ 2 + |b| * y ^ 2 = |c| := by
    rcases lt_or_gt_of_ne ha_ne with ha | ha <;> rcases lt_or_gt_of_ne hb_ne with hb | hb
    · exfalso; nlinarith
    · have hnonpos : a * x ^ 2 - b * y ^ 2 ≤ 0 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [abs_of_neg ha, abs_of_pos hb, ← hxy, abs_of_nonpos hnonpos]
      linarith
    · have hnonneg : 0 ≤ a * x ^ 2 - b * y ^ 2 := by nlinarith [sq_nonneg x, sq_nonneg y]
      rw [abs_of_pos ha, abs_of_neg hb, ← hxy, abs_of_nonneg hnonneg]
      linarith
    · exfalso; nlinarith
  have hx_sq : x ^ 2 ≤ |c| := by
    have h1 : 1 * x ^ 2 ≤ |a| * x ^ 2 :=
      mul_le_mul_of_nonneg_right (Int.one_le_abs ha_ne) (sq_nonneg x)
    have hb_nn : 0 ≤ |b| * y ^ 2 := mul_nonneg (abs_nonneg b) (sq_nonneg y)
    linarith
  have hy_sq : y ^ 2 ≤ |c| := by
    have h1 : 1 * y ^ 2 ≤ |b| * y ^ 2 :=
      mul_le_mul_of_nonneg_right (Int.one_le_abs hb_ne) (sq_nonneg y)
    have ha_nn : 0 ≤ |a| * x ^ 2 := mul_nonneg (abs_nonneg a) (sq_nonneg x)
    linarith
  have hx_abs : |x| ≤ |c| :=
    ((abs_le_of_mul_pow_eq (by omega : 1 ≤ 2) one_ne_zero (one_mul (x ^ 2))).trans_eq
      (abs_of_nonneg (sq_nonneg x))).trans hx_sq
  have hy_abs : |y| ≤ |c| :=
    ((abs_le_of_mul_pow_eq (by omega : 1 ≤ 2) one_ne_zero (one_mul (y ^ 2))).trans_eq
      (abs_of_nonneg (sq_nonneg y))).trans hy_sq
  exact ⟨abs_le.mp hx_abs, abs_le.mp hy_abs⟩

/-- **Infinitude of positive Pell solutions over $\mathbb{Z}$**: for every positive integer $d \in
\mathbb{Z}$ that is not a square, Pell's equation $x^2 - d y^2 = 1$ admits infinitely many
solutions $(x, y) \in \mathbb{Z}^2$ with $x > 0$ and $y > 0$. -/
theorem infinite_setOf_sq_sub_mul_sq_eq_one {d : ℤ} (hd_pos : 0 < d) (hd_nsq : ¬IsSquare d) :
    {p : ℤ × ℤ | 0 < p.1 ∧ 0 < p.2 ∧ p.1 ^ 2 - d * p.2 ^ 2 = 1}.Infinite := by
  obtain ⟨a, ha⟩ := Pell.IsFundamental.exists_of_not_isSquare hd_pos hd_nsq
  let f : ℕ → ℤ × ℤ := fun k ↦ ((a ^ (k + 1)).x, (a ^ (k + 1)).y)
  have hf_inj : Function.Injective f := by
    intro k₁ k₂ h
    have hy : (a ^ ((k₁ + 1 : ℕ) : ℤ)).y = (a ^ ((k₂ + 1 : ℕ) : ℤ)).y := by
      simpa only [f, zpow_natCast] using congr_arg Prod.snd h
    have hkZ : ((k₁ + 1 : ℕ) : ℤ) = (k₂ + 1 : ℕ) := ha.y_strictMono.injective hy
    omega
  refine Set.infinite_of_injective_forall_mem hf_inj fun k ↦ ?_
  refine ⟨Pell.Solution₁.x_pow_pos ha.x_pos (k + 1),
    Pell.Solution₁.y_pow_succ_pos ha.x_pos ha.2.1 k, (a ^ (k + 1)).prop⟩

/-- **Sharpness witness (`max m n ≥ 3` needed)**: at $m = n = 2$, $x^2 - 2 y^2 = 1$ has infinitely
many integer solutions $(x, y) \in \mathbb{Z}^2$. -/
theorem infinite_setOf_mul_pow_sub_mul_pow_eq_sq_witness :
    {p : ℤ × ℤ | (1 : ℤ) * p.1 ^ 2 - 2 * p.2 ^ 2 = 1}.Infinite := by
  have hnsq : ¬IsSquare (2 : ℤ) := by
    rintro ⟨k, hk⟩
    rcases le_or_gt (|k|) 1 with h1 | h2
    · have hk_sq : k ^ 2 ≤ 1 := by
        calc k ^ 2 = |k| ^ 2 := (sq_abs k).symm
          _ ≤ 1 ^ 2 := by gcongr
          _ = 1 := by norm_num
      nlinarith [show k * k = 2 from hk.symm]
    · have hk_sq : 4 ≤ k ^ 2 := by
        calc (4 : ℤ) = 2 ^ 2 := by norm_num
          _ ≤ |k| ^ 2 := pow_le_pow_left₀ (by norm_num) (by omega) 2
          _ = k ^ 2 := sq_abs k
      nlinarith [show k * k = 2 from hk.symm]
  refine (infinite_setOf_sq_sub_mul_sq_eq_one (by omega : (0 : ℤ) < 2) hnsq).mono ?_
  rintro ⟨x, y⟩ ⟨_, _, h⟩
  simpa using h

/-- **Sharpness witness (`c ≠ 0` needed)**: at $c = 0$, $x^3 - y^3 = 0$ has infinitely many
integer solutions $(x, x)$. -/
theorem infinite_setOf_mul_pow_sub_mul_pow_eq_zero_const_witness :
    {p : ℤ × ℤ | (1 : ℤ) * p.1 ^ 3 - 1 * p.2 ^ 3 = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun x : ℤ ↦ (x, x))
    (fun _ _ h ↦ (Prod.ext_iff.mp h).1) fun x ↦ ?_
  change (1 : ℤ) * x ^ 3 - 1 * x ^ 3 = 0
  ring

/-- **Sharpness witness (`2 ≤ m, n` needed)**: at $m = 1, n = 3$, $x^1 - y^3 = 1$ has infinitely
many integer solutions $(y^3 + 1, y)$. -/
theorem infinite_setOf_mul_pow_sub_mul_pow_eq_one_exp_witness :
    {p : ℤ × ℤ | (1 : ℤ) * p.1 ^ 1 - 1 * p.2 ^ 3 = 1}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun y : ℤ ↦ (y ^ 3 + 1, y))
    (fun _ _ h ↦ (Prod.ext_iff.mp h).2) fun y ↦ ?_
  change (1 : ℤ) * (y ^ 3 + 1) ^ 1 - 1 * y ^ 3 = 1
  ring

end Int

namespace Nat

/-- **Infinitude of positive Pell solutions over $\mathbb{N}$**: for every nonzero non-square
natural number $d \in \mathbb{N}$, Pell's equation $x^2 - d y^2 = 1$ in $\mathbb{Z}$ admits
infinitely many positive integer pairs $(x, y) \in \mathbb{N}^2$ with $x > 0$ and $y > 0$. -/
theorem infinite_setOf_sq_sub_mul_sq_eq_one {d : ℕ} (hd_pos : 0 < d) (hd_nsq : ¬IsSquare d) :
    {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 1}.Infinite := by
  have hd_nsqZ : ¬IsSquare (d : ℤ) := by
    rintro ⟨k, hk⟩
    refine hd_nsq ⟨k.natAbs, ?_⟩
    zify
    rw [← sq, sq_abs, sq, hk]
  have hinfZ := Int.infinite_setOf_sq_sub_mul_sq_eq_one (Int.natCast_pos.mpr hd_pos) hd_nsqZ
  let cast : ℕ × ℕ → ℤ × ℤ := fun p ↦ ((p.1 : ℤ), (p.2 : ℤ))
  have himg_eq :
      cast '' {p : ℕ × ℕ | 0 < p.1 ∧ 0 < p.2 ∧ (p.1 : ℤ) ^ 2 - (d : ℤ) * (p.2 : ℤ) ^ 2 = 1} =
        {q : ℤ × ℤ | 0 < q.1 ∧ 0 < q.2 ∧ q.1 ^ 2 - (d : ℤ) * q.2 ^ 2 = 1} := by
    ext ⟨x, y⟩
    constructor
    · rintro ⟨⟨a, b⟩, ⟨ha, hb, hab⟩, hEq⟩
      obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp hEq
      exact ⟨Int.natCast_pos.mpr ha, Int.natCast_pos.mpr hb, hab⟩
    · rintro ⟨hx, hy, hxy⟩
      lift x to ℕ using hx.le
      lift y to ℕ using hy.le
      exact ⟨(x, y), ⟨Int.natCast_pos.mp hx, Int.natCast_pos.mp hy, hxy⟩, rfl⟩
  rw [← himg_eq] at hinfZ
  exact Set.Infinite.of_image cast hinfZ

end Nat
