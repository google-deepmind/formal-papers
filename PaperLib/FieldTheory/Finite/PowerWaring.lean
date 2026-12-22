module

public import PaperLib.NumberTheory.GaussSum.JacobiSum
public import Mathlib.NumberTheory.MulChar.Lemmas

import TauCeti.LinearAlgebra.Matrix.RationalCanonicalFormFinTwo

/-!
# Diagonal Power Equations and Two-Power Waring Representations over Finite Fields

This module develops the finite-field character theory of $k$-th powers, the Jacobi-sum
representation formula and Weil error bound for two-$k$-th-power sums over finite fields, Small's
two-power Waring theorem and its distinct-power refinement, explicit $2 \times 2$ regular
semisimple additive decompositions over arbitrary fields, and the $2 \times 2$ finite-field matrix
Waring theorem:

1. **Power reduction and order-$e$ multiplicative characters (`FiniteField`)**:
   over a finite field $F$ of cardinality $q = |F|$, $k$-th powers ($k \ge 1$) coincide with
   $\gcd(k, q - 1)$-th powers (`FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq`). For any
   positive divisor $e \mid (q - 1)$ and cyclic generator $g \in F^\times$,
   `FiniteField.orderPowChar` constructs the canonical complex multiplicative character $\chi$ of
   exact order $e$ sending $g^j \mapsto e^{2\pi i j / e}$, whose power sum $\sum_{j=0}^{e-1}
   \chi^j(v)$ detects $e$-th powers and counts the exact root fiber $|\{u \in F : u^e = v\}|$
   across all $v \in F$.
2. **Jacobi-sum expansion, refined Weil bound, and Small's theorem (`FiniteField`)**:
   for `FiniteField.twoPowRepCount F k a` (the number of pairs $(x, y) \in F^2$ with
   $x^k + y^k = a$), expanding via `orderPowChar` at $e \mid (q - 1)$ and $a \neq 0$ expresses
   `twoPowRepCount F e a` in terms of Jacobi sums `jacobiSum (χ ^ i) (χ ^ j)`
   (`FiniteField.twoPowRepCount_eq_card_add_sum_jacobiSum`). Separating the $e - 1$ resonant pairs
   $i + j = e$ (norm $1$) from the $(e - 1)(e - 2)$ generic pairs $i + j \neq e$ (norm $\sqrt{q}$)
   via `PaperLib.NumberTheory.GaussSum.JacobiSum` yields the refined Weil bound
   $|N_e(a) - q| \le (e - 1)(e - 2)\sqrt{q} + (e - 1)$
   (`FiniteField.abs_twoPowRepCount_sub_natCard_le`). From this we deduce Small's theorem: every
   $a \in F$ is a sum of two $k$-th powers whenever $(k - 1)^4 < q$
   (`FiniteField.exists_pow_add_pow_eq`), and every nonzero $a \in F^\times$ is a sum of two
   distinct $k$-th powers whenever $(k - 1)^4 + 6k < q$
   (`FiniteField.exists_pow_add_pow_eq_and_ne`).
3. **$2 \times 2$ regular semisimple decompositions and matrix Waring theorem (`Matrix`)**:
   over an arbitrary field $F$, via `TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo`,
   every nonscalar $2 \times 2$ matrix $Z$ decomposes as a sum of conjugates of
   $\mathrm{diag}(a_1, a_2)$ and $\mathrm{diag}(b_1, b_2)$ whenever $a_1 \neq a_2$, $b_1 \neq b_2$,
   and $\mathrm{tr}(Z) = (a_1 + a_2) + (b_1 + b_2)$
   (`Matrix.exists_conj_diagonal_add_conj_diagonal_eq_fin_two`). Combining this with Small's
   theorem and its distinct-power refinement establishes that every $2 \times 2$ matrix over a
   finite field $F$ is a sum of two $k$-th powers whenever $(k - 1)^4 + 6k < |F|$
   (`Matrix.exists_pow_add_pow_eq_fin_two`), together with concrete `[Nontrivial]` witnesses over
   `ZMod 5` and `ZMod 17`.

## Main declarations

* `FiniteField.exists_pow_eq_iff_exists_pow_gcd_eq`,
  `FiniteField.exists_pow_ne_zero_and_ne_one_iff`: reduction of $k$-th powers to
  $\gcd(k, |F| - 1)$-th powers and nontrivial power-subgroup criterion.
* `FiniteField.orderPowChar`, `FiniteField.orderPowChar_def`, `FiniteField.orderPowChar_apply_gen`,
  `FiniteField.orderPowChar_apply_zpow_gen`, `FiniteField.orderPowChar_apply_pow_gen`,
  `FiniteField.orderOf_orderPowChar`, `FiniteField.orderPowChar_apply_eq_one_iff`,
  `FiniteField.sum_pow_orderPowChar_eq_natCard`,
  `FiniteField.one_add_sum_Ico_orderPowChar_eq_natCard`: explicit order-$e$ complex multiplicative
  character and $e$-th power root-multiplicity formulas.
* `FiniteField.twoPowRepCount`, `FiniteField.twoPowRepCount_def`,
  `FiniteField.twoPowRepCount_eq_card_filter`, `FiniteField.twoPowRepCount_pos_iff`,
  `FiniteField.twoPowRepCount_eq_card_add_sum_jacobiSum`,
  `FiniteField.abs_twoPowRepCount_sub_natCard_le`: two-power representation count, Jacobi-sum
  expansion, and refined Weil archimedean error bound.
* `FiniteField.exists_pow_add_pow_eq`, `FiniteField.exists_pow_add_pow_eq_and_ne`: Small's
  two-$k$-th-power Waring theorem and its distinct-power refinement over finite fields.
* `Matrix.exists_conj_diagonal_add_conj_diagonal_eq_fin_two`,
  `Matrix.exists_pow_add_pow_eq_fin_two`: $2 \times 2$ regular semisimple additive decomposition
  over arbitrary fields and the $2 \times 2$ finite-field matrix Waring theorem.
* `FiniteField.twoPowRepCount_zmod_five_pow_four_three`,
  `FiniteField.not_exists_pow_four_add_pow_four_eq_three_zmod_five`,
  `FiniteField.exists_sq_add_sq_eq_zmod_five`, `FiniteField.twoPowRepCount_zmod_five_sq_one`,
  `Matrix.exists_sq_add_sq_eq_fin_two_zmod_seventeen`: sharpness and positive `[Nontrivial]`
  witnesses over `ZMod 5` and `ZMod 17`.

## References

* Krishna Kishore, Sunil Kumar Mallick, *Matrix Waring Problem-III*, arXiv:2610.17698 (2026)
  (source licensed under CC BY 4.0).
-/

public section

open Finset

/-!
### 1. Coincidence of $k$-th powers and $\gcd(k, |F| - 1)$-th powers, and order-$e$ characters
-/

section GeneralPowFiber

namespace FiniteField

/-- When `v` is not an `e`-th power in `F`, the fiber `{u : F // u ^ e = v}` has cardinality `0`. -/
theorem natCard_pow_fiber_of_not_exists {F : Type*} [Monoid F] {e : ℕ} {v : F}
    (hnex : ¬ ∃ u : F, u ^ e = v) :
    Nat.card {u : F // u ^ e = v} = 0 :=
  Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨u, hu⟩ ↦ hnex ⟨u, hu⟩⟩)

/-- For `1 ≤ e`, the zero fiber `{u : F // u ^ e = 0}` over a domain has cardinality `1`. -/
theorem natCard_pow_fiber_zero {F : Type*} [MonoidWithZero F] [NoZeroDivisors F] {e : ℕ}
    (he : 1 ≤ e) :
    Nat.card {u : F // u ^ e = (0 : F)} = 1 := by
  have hne : Nonempty {u : F // u ^ e = (0 : F)} := ⟨⟨0, zero_pow (by omega)⟩⟩
  have hsub : Subsingleton {u : F // u ^ e = (0 : F)} :=
    ⟨fun ⟨u₁, h₁⟩ ⟨u₂, h₂⟩ ↦ Subtype.ext <|
      (pow_eq_zero_iff (by omega) |>.mp h₁).trans (pow_eq_zero_iff (by omega) |>.mp h₂).symm⟩
  exact @Nat.card_unique _ hne hsub

end FiniteField

end GeneralPowFiber

section OrderPowChar

namespace FiniteField

variable {F : Type*} [Field F] [Finite F]

private lemma natCard_units_eq_natCard_sub_one : Nat.card Fˣ = Nat.card F - 1 := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card, Fintype.card_units, ← Nat.card_eq_fintype_card]

private lemma one_lt_natCard_field : 1 < Nat.card F := by
  let _ : Fintype F := Fintype.ofFinite F
  rw [Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card

private lemma natCard_sub_one_pos : 0 < Nat.card F - 1 :=
  Nat.sub_pos_of_lt one_lt_natCard_field

/-- Over a finite field `F` and for any `k ≥ 1`, an element `x : F` is a `k`-th power in `F` if
and only if `x` is a `gcd(k, |F| - 1)`-th power in `F`. -/
theorem exists_pow_eq_iff_exists_pow_gcd_eq {k : ℕ} (hk : 1 ≤ k) (x : F) :
    (∃ y : F, y ^ k = x) ↔ (∃ y : F, y ^ Nat.gcd k (Nat.card F - 1) = x) := by
  set e := Nat.gcd k (Nat.card F - 1)
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left (Nat.card F - 1) (by omega)
  rcases eq_or_ne x 0 with rfl | hx
  · exact ⟨fun _ ↦ ⟨0, zero_pow he_pos.ne'⟩, fun _ ↦ ⟨0, zero_pow (by omega)⟩⟩
  · refine ⟨fun ⟨y, hy⟩ ↦ ?_, fun ⟨y, hy⟩ ↦ ?_⟩
    · obtain ⟨m, hm⟩ := Nat.gcd_dvd_left k (Nat.card F - 1)
      exact ⟨y ^ m, by rw [← pow_mul, mul_comm, ← hm, hy]⟩
    · have hy0 : y ≠ 0 := fun h0 ↦ hx (by rw [← hy, h0, zero_pow he_pos.ne'])
      let u : Fˣ := Units.mk0 y hy0
      have hu_card : u ^ (Nat.card F - 1) = 1 := by
        rw [← natCard_units_eq_natCard_sub_one]
        exact pow_card_eq_one'
      set a : ℤ := Nat.gcdA k (Nat.card F - 1)
      set b : ℤ := Nat.gcdB k (Nat.card F - 1)
      have hbez : (e : ℤ) = (k : ℤ) * a + ((Nat.card F - 1 : ℕ) : ℤ) * b :=
        Nat.gcd_eq_gcd_ab k (Nat.card F - 1)
      have hpow_u : (u ^ a) ^ k = u ^ e := by
        rw [← zpow_natCast (u ^ a) k, ← zpow_mul, mul_comm a (k : ℤ)]
        have h1 : u ^ (((Nat.card F - 1 : ℕ) : ℤ) * b) = 1 := by
          rw [zpow_mul, zpow_natCast, hu_card, one_zpow]
        rw [← mul_one (u ^ ((k : ℤ) * a)), ← h1, ← zpow_add, ← hbez, zpow_natCast]
      refine ⟨((u ^ a : Fˣ) : F), ?_⟩
      rw [← Units.val_pow_eq_pow_val, hpow_u, Units.val_pow_eq_pow_val, Units.val_mk0, hy]

/-- Over a finite field `F` and for any `k ≥ 1`, there exists `u : F` whose `k`-th power is neither
`0` nor `1` if and only if `gcd(k, |F| - 1) < |F| - 1`. -/
theorem exists_pow_ne_zero_and_ne_one_iff {k : ℕ} (hk : 1 ≤ k) :
    (∃ u : F, u ^ k ≠ 0 ∧ u ^ k ≠ 1) ↔ Nat.gcd k (Nat.card F - 1) < Nat.card F - 1 := by
  set e := Nat.gcd k (Nat.card F - 1)
  have he_le : e ≤ Nat.card F - 1 :=
    Nat.le_of_dvd natCard_sub_one_pos (Nat.gcd_dvd_right k (Nat.card F - 1))
  have he_pos : 0 < e := Nat.gcd_pos_of_pos_left _ (by omega)
  refine ⟨fun ⟨u, hu0, hu1⟩ ↦ ?_, fun hlt ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk (u ^ k)).mp ⟨u, rfl⟩
    by_contra hge
    have heq : e = Nat.card F - 1 := Nat.le_antisymm he_le (not_lt.mp hge)
    have hy0 : y ≠ 0 := fun h0 ↦ hu0 (by rw [← hy, h0, zero_pow he_pos.ne'])
    let yu : Fˣ := Units.mk0 y hy0
    have hy_one : y ^ e = 1 := by
      have h1 : yu ^ e = 1 := by
        rw [heq, ← natCard_units_eq_natCard_sub_one]; exact pow_card_eq_one'
      exact (Units.val_pow_eq_pow_val yu e).symm.trans (congrArg Units.val h1)
    exact hu1 (hy.symm.trans hy_one)
  · obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
    have hord : orderOf g = Nat.card F - 1 :=
      (orderOf_eq_card_of_forall_mem_zpowers hg).trans natCard_units_eq_natCard_sub_one
    have hge_ne : g ^ e ≠ 1 := pow_ne_one_of_lt_orderOf he_pos.ne' (hord ▸ hlt)
    obtain ⟨u, hu⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk ((g ^ e : Fˣ) : F)).mpr
      ⟨(g : F), Units.val_pow_eq_pow_val g e⟩
    exact ⟨u, hu ▸ (g ^ e).ne_zero, fun h1 ↦ hge_ne (Units.ext (hu.symm.trans h1))⟩

private noncomputable def orderPowRoot (e : ℕ) : ℂˣ :=
  Units.mk0 (Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))) (Complex.exp_ne_zero _)

private lemma orderOf_orderPowRoot {e : ℕ} (he : 1 ≤ e) : orderOf (orderPowRoot e) = e :=
  orderOf_units (y := orderPowRoot e) ▸ (Complex.isPrimitiveRoot_exp e (by omega)).eq_orderOf.symm

private lemma orderPowRoot_dvd_orderOf_gen {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    orderOf (orderPowRoot e) ∣ orderOf g := by
  rw [orderOf_orderPowRoot he, orderOf_eq_card_of_forall_mem_zpowers hg,
    natCard_units_eq_natCard_sub_one]
  exact hdvd

/-- Canonical complex multiplicative character of exact order `e` on a finite field `F` associated
to a divisor `e ∣ |F| - 1` (`1 ≤ e`) and a cyclic generator `g` of `Fˣ`, sending
`g ^ j ↦ exp (2π i j / e)`. -/
noncomputable def orderPowChar {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) : MulChar F ℂ :=
  MulChar.ofUnitHom
    (monoidHomOfForallMemZpowers (g' := orderPowRoot e) hg
      (orderPowRoot_dvd_orderOf_gen he hdvd hg))

/-- Value of `orderPowChar` at the chosen generator `g : Fˣ`. -/
@[simp, grind =]
theorem orderPowChar_apply_gen {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    orderPowChar he hdvd hg (g : F) = Complex.exp (2 * Real.pi / (e : ℂ) * Complex.I) := by
  have h1 : orderPowChar he hdvd hg (g : F) = ((orderPowRoot e : ℂˣ) : ℂ) := by
    simp only [orderPowChar, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe,
      monoidHomOfForallMemZpowers_apply_gen]
  rw [h1]; simp only [orderPowRoot, Units.val_mk0]; congr 1; ring

/-- Defining `MulChar.ofUnitHom` characterization of `FiniteField.orderPowChar`. -/
theorem orderPowChar_def {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    ∃ φ : Fˣ →* ℂˣ, orderPowChar he hdvd hg = MulChar.ofUnitHom φ ∧
      ((φ g : ℂˣ) : ℂ) = Complex.exp (2 * Real.pi / (e : ℂ) * Complex.I) := by
  refine ⟨monoidHomOfForallMemZpowers (g' := orderPowRoot e) hg
    (orderPowRoot_dvd_orderOf_gen he hdvd hg), rfl, ?_⟩
  rw [monoidHomOfForallMemZpowers_apply_gen]
  simp only [orderPowRoot, Units.val_mk0]; congr 1; ring

/-- Value of `orderPowChar` on any integer power `g ^ j` of the generator `g : Fˣ`. -/
theorem orderPowChar_apply_zpow_gen {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) (j : ℤ) :
    orderPowChar he hdvd hg ((g ^ j : Fˣ) : F) =
      Complex.exp (2 * Real.pi * (j : ℂ) / (e : ℂ) * Complex.I) := by
  have h1 : orderPowChar he hdvd hg ((g ^ j : Fˣ) : F) = (((orderPowRoot e) ^ j : ℂˣ) : ℂ) := by
    simp only [orderPowChar, MulChar.ofUnitHom_eq, MulChar.equivToUnitHom_symm_coe, map_zpow,
      monoidHomOfForallMemZpowers_apply_gen]
  rw [h1, Units.val_zpow_eq_zpow_val]
  simp only [orderPowRoot, Units.val_mk0, ← Complex.exp_intCast_mul]; congr 1; ring

/-- Value of `orderPowChar` on any natural-number power `g ^ j` of the generator `g : Fˣ`. -/
theorem orderPowChar_apply_pow_gen {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) (j : ℕ) :
    orderPowChar he hdvd hg ((g ^ j : Fˣ) : F) =
      Complex.exp (2 * Real.pi * (j : ℂ) / (e : ℂ) * Complex.I) := by
  simpa using orderPowChar_apply_zpow_gen he hdvd hg (j : ℤ)

/-- Raising `orderPowChar` to the `e`-th power yields the trivial character `1`. -/
@[simp, grind =]
theorem orderPowChar_pow_eq_one {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    orderPowChar he hdvd hg ^ e = 1 := by
  set χ := orderPowChar he hdvd hg
  refine MulChar.ext' fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl | hx
  · rw [(χ ^ e).map_zero, (1 : MulChar F ℂ).map_zero]
  · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 x hx))
    have hx_eq : x = ((g ^ j : Fˣ) : F) := (congrArg Units.val hj).symm
    rw [hx_eq, MulChar.pow_apply_coe, MulChar.one_apply_coe,
      orderPowChar_apply_zpow_gen he hdvd hg j, ← Complex.exp_natCast_mul]
    have he_ne : (e : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have harg : (e : ℂ) * (2 * Real.pi * (j : ℂ) / (e : ℂ) * Complex.I) =
        (j : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [he_ne]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]

/-- The multiplicative character `orderPowChar he hdvd hg` has exact order `e`. -/
theorem orderOf_orderPowChar {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) :
    orderOf (orderPowChar he hdvd hg) = e := by
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi / (e : ℂ) * Complex.I)) e := by
    rw [show (2 : ℂ) * Real.pi / (e : ℂ) * Complex.I = 2 * Real.pi * Complex.I / (e : ℂ) by ring]
    exact Complex.isPrimitiveRoot_exp e (by omega)
  rw [orderOf_eq_iff (by omega)]
  refine ⟨orderPowChar_pow_eq_one he hdvd hg, fun m hm hm0 hpow ↦ ?_⟩
  have hg1 : (orderPowChar he hdvd hg ^ m) (g : F) = 1 := by rw [hpow, MulChar.one_apply_coe]
  rw [MulChar.pow_apply_coe, orderPowChar_apply_gen he hdvd hg] at hg1
  exact (Nat.le_of_dvd hm0 (hprim.dvd_of_pow_eq_one m hg1)).not_gt hm

/-- For `1 ≤ j < e`, the `j`-th power of `orderPowChar` is nontrivial. -/
theorem orderPowChar_pow_ne_one {e j : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) (hj1 : 1 ≤ j) (hje : j < e) :
    orderPowChar he hdvd hg ^ j ≠ 1 :=
  pow_ne_one_of_lt_orderOf (by omega) (by rw [orderOf_orderPowChar he hdvd hg]; exact hje)

/-- On nonzero elements `v : F`, `orderPowChar` evaluates to `1` if and only if `v` is an `e`-th
power in `F`. -/
theorem orderPowChar_apply_eq_one_iff {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) {v : F} (hv : v ≠ 0) :
    orderPowChar he hdvd hg v = 1 ↔ ∃ u : F, u ^ e = v := by
  set χ := orderPowChar he hdvd hg
  have hprim : IsPrimitiveRoot (Complex.exp (2 * Real.pi * Complex.I / (e : ℂ))) e :=
    Complex.isPrimitiveRoot_exp e (by omega)
  refine ⟨fun h1 ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
  · obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg (Units.mk0 v hv))
    have hv_eq : v = ((g ^ j : Fˣ) : F) := (congrArg Units.val hj).symm
    rw [hv_eq, orderPowChar_apply_zpow_gen he hdvd hg j] at h1
    have hpow : Complex.exp (2 * Real.pi * Complex.I / (e : ℂ)) ^ j = 1 := by
      rw [← Complex.exp_intCast_mul]; convert h1 using 2; ring
    obtain ⟨m, hm⟩ := (hprim.zpow_eq_one_iff_dvd j).mp hpow
    refine ⟨((g ^ m : Fˣ) : F), ?_⟩
    rw [← Units.val_pow_eq_pow_val, ← zpow_natCast (g ^ m) e, ← zpow_mul, mul_comm, ← hm, hv_eq]
  · subst hu
    have hu0 : u ≠ 0 := fun h0 ↦ hv (by rw [h0, zero_pow (by omega)])
    have hu_eq : u = ((Units.mk0 u hu0 : Fˣ) : F) := rfl
    rw [map_pow, hu_eq, ← MulChar.pow_apply_coe χ e (Units.mk0 u hu0),
      orderPowChar_pow_eq_one he hdvd hg, MulChar.one_apply_coe]

/-- For `e ∣ |F| - 1` (`1 ≤ e`) and any nonzero `e`-th power `v : F`, the fiber
`{u : F // u ^ e = v}` has exact cardinality `e`. -/
theorem natCard_pow_fiber_of_exists {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {v : F} (hv : v ≠ 0) (hex : ∃ u : F, u ^ e = v) :
    Nat.card {u : F // u ^ e = v} = e := by
  obtain ⟨u₀, hu₀⟩ := hex
  have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ hv (by rw [← hu₀, h0, zero_pow (by omega)])
  let w : Fˣ := Units.mk0 u₀ hu₀_ne
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  have hord : orderOf g = Nat.card F - 1 :=
    (orderOf_eq_card_of_forall_mem_zpowers hg).trans natCard_units_eq_natCard_sub_one
  set m := (Nat.card F - 1) / e
  have hem : e * m = Nat.card F - 1 := Nat.mul_div_cancel' hdvd
  have hq1_pos : 0 < Nat.card F - 1 := natCard_sub_one_pos
  have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ by rw [hm0, mul_zero] at hem; omega
  have hgm_pow : (g ^ m) ^ e = 1 := by
    rw [← pow_mul, mul_comm, hem, ← hord]; exact pow_orderOf_eq_one g
  let φ : Fin e → {u : F // u ^ e = v} := fun r ↦
    ⟨((w * g ^ (m * r.val) : Fˣ) : F), by
      have hpow : (w * g ^ (m * r.val) : Fˣ) ^ e = Units.mk0 v hv := by
        rw [mul_pow, pow_mul, ← pow_mul, mul_comm r.val e, pow_mul, hgm_pow, one_pow, mul_one]
        exact Units.ext (by rw [Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hu₀])
      exact (Units.val_pow_eq_pow_val _ e).symm.trans (congrArg Units.val hpow)⟩
  have hbij : Function.Bijective φ := by
    refine ⟨fun r₁ r₂ h ↦ ?_, fun ⟨u, hu⟩ ↦ ?_⟩
    · have hg_eq : g ^ (m * r₁.val) = g ^ (m * r₂.val) :=
        mul_left_cancel (Units.ext (congrArg Subtype.val h))
      have hmod := pow_eq_pow_iff_modEq.mp hg_eq
      have hlt (r : Fin e) : m * r.val < orderOf g := by
        rw [hord, ← hem, mul_comm e m]; exact Nat.mul_lt_mul_of_pos_left r.isLt hm_pos
      rw [Nat.ModEq, Nat.mod_eq_of_lt (hlt r₁), Nat.mod_eq_of_lt (hlt r₂)] at hmod
      exact Fin.ext (Nat.eq_of_mul_eq_mul_left hm_pos hmod)
    · have hu_ne : u ≠ 0 := fun h0 ↦ hv (by rw [← hu, h0, zero_pow (by omega)])
      let z : Fˣ := w⁻¹ * Units.mk0 u hu_ne
      have hz_pow : z ^ e = 1 := by
        rw [mul_pow, inv_pow]; apply Units.ext
        rw [Units.val_mul, Units.val_one, Units.val_inv_eq_inv_val, Units.val_pow_eq_pow_val,
          Units.val_pow_eq_pow_val, Units.val_mk0, Units.val_mk0, hu₀, hu, inv_mul_cancel₀ hv]
      obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp (hg z)
      set k' := (j % (orderOf g : ℤ)).toNat
      have hk'_cast : (k' : ℤ) = j % (orderOf g : ℤ) :=
        Int.toNat_of_nonneg (Int.emod_nonneg j (by omega))
      have hk'_lt : k' < orderOf g := by
        exact_mod_cast hk'_cast.trans_lt (Int.emod_lt_of_pos j (by omega))
      have hgk' : g ^ k' = z := by rw [← zpow_natCast, hk'_cast, zpow_mod_orderOf, hj]
      obtain ⟨r, hr⟩ : orderOf g ∣ k' * e :=
        orderOf_dvd_of_pow_eq_one (by rw [pow_mul, hgk', hz_pow])
      rw [hord, ← hem] at hr
      have hkr : k' = m * r := Nat.eq_of_mul_eq_mul_left (by omega : 0 < e) (by linarith)
      have hr_lt : r < e := Nat.lt_of_mul_lt_mul_left
        (by rw [hkr, hord, ← hem, mul_comm e m] at hk'_lt; exact hk'_lt)
      refine ⟨⟨r, hr_lt⟩, Subtype.ext ?_⟩
      change ((w * g ^ (m * r) : Fˣ) : F) = u
      rw [← hkr, hgk']; simp [z]
  exact (Nat.card_congr (Equiv.ofBijective φ hbij)).symm.trans (Nat.card_fin e)

/-- Power-character sum at a nonzero `e`-th power `v : F`:
`∑ j ∈ Finset.range e, (χ ^ j) v = e`. -/
theorem sum_pow_orderPowChar_of_exists {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) {v : F} (hv : v ≠ 0)
    (hex : ∃ u : F, u ^ e = v) :
    ∑ j ∈ range e, (orderPowChar he hdvd hg ^ j) v = (e : ℂ) := by
  set χ := orderPowChar he hdvd hg
  have h1 : χ v = 1 := (orderPowChar_apply_eq_one_iff he hdvd hg hv).mpr hex
  have hterm : ∀ j ∈ range e, (χ ^ j) v = 1 := fun j _ ↦ by
    have hv_eq : v = ((Units.mk0 v hv : Fˣ) : F) := rfl
    rw [hv_eq, MulChar.pow_apply_coe, ← hv_eq, h1, one_pow]
  rw [sum_congr rfl hterm, sum_const, card_range, nsmul_eq_mul, mul_one]

/-- Power-character sum at a nonzero non-`e`-th power `v : F`:
`∑ j ∈ Finset.range e, (χ ^ j) v = 0`. -/
theorem sum_pow_orderPowChar_of_not_exists {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) {v : F} (hv : v ≠ 0)
    (hnex : ¬ ∃ u : F, u ^ e = v) :
    ∑ j ∈ range e, (orderPowChar he hdvd hg ^ j) v = 0 := by
  set χ := orderPowChar he hdvd hg
  have hne1 : χ v ≠ 1 := mt (orderPowChar_apply_eq_one_iff he hdvd hg hv).mp hnex
  have hterm : ∀ j ∈ range e, (χ ^ j) v = (χ v) ^ j := fun j _ ↦ by
    have hv_eq : v = ((Units.mk0 v hv : Fˣ) : F) := rfl
    rw [hv_eq, MulChar.pow_apply_coe]
  rw [sum_congr rfl hterm, geom_sum_eq hne1]
  have hpow : (χ v) ^ e = 1 := by
    have hv_eq : v = ((Units.mk0 v hv : Fˣ) : F) := rfl
    rw [hv_eq, ← MulChar.pow_apply_coe, orderPowChar_pow_eq_one he hdvd hg, MulChar.one_apply_coe]
  rw [hpow, sub_self, zero_div]

/-- For every nonzero `v : F`, `∑ j ∈ Finset.range e, (χ ^ j) v` equals the cardinality of the
`e`-th power root fiber `{u : F // u ^ e = v}`. -/
theorem sum_pow_orderPowChar_eq_natCard {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) {v : F} (hv : v ≠ 0) :
    ∑ j ∈ range e, (orderPowChar he hdvd hg ^ j) v = (Nat.card {u : F // u ^ e = v} : ℂ) := by
  by_cases hex : ∃ u : F, u ^ e = v
  · rw [sum_pow_orderPowChar_of_exists he hdvd hg hv hex,
      natCard_pow_fiber_of_exists he hdvd hv hex]
  · rw [sum_pow_orderPowChar_of_not_exists he hdvd hg hv hex,
      natCard_pow_fiber_of_not_exists hex, Nat.cast_zero]

/-- Uniform root-multiplicity identity across all `v : F` (both `v = 0` and `v ≠ 0`):
`1 + ∑ j ∈ Finset.Ico 1 e, (χ ^ j) v = Nat.card {u : F // u ^ e = v}`. -/
theorem one_add_sum_Ico_orderPowChar_eq_natCard {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) (v : F) :
    1 + ∑ j ∈ Ico 1 e, (orderPowChar he hdvd hg ^ j) v = (Nat.card {u : F // u ^ e = v} : ℂ) := by
  set χ := orderPowChar he hdvd hg
  rcases eq_or_ne v 0 with rfl | hv
  · rw [natCard_pow_fiber_zero he, Nat.cast_one]
    have hzero : ∑ j ∈ Ico 1 e, (χ ^ j) (0 : F) = 0 :=
      sum_eq_zero fun j _ ↦ (χ ^ j).map_zero
    rw [hzero, add_zero]
  · have hrange : range e = insert 0 (Ico 1 e) := by
      ext j
      simp only [mem_range, mem_insert, mem_Ico]
      omega
    rw [← sum_pow_orderPowChar_eq_natCard he hdvd hg hv, hrange, sum_insert (by simp), pow_zero,
      MulChar.one_apply (isUnit_iff_ne_zero.mpr hv)]

end FiniteField

end OrderPowChar

/-!
### 2. Two-$k$-th-power representation count, Jacobi-sum formula, Weil bound, and Small's theorem
-/

section TwoPowWaring

namespace FiniteField

/-- Number of ordered pairs `(x, y) : F × F` satisfying `x ^ k + y ^ k = a`. -/
noncomputable def twoPowRepCount (F : Type*) [Semiring F] (k : ℕ) (a : F) : ℕ :=
  Nat.card {p : F × F // p.1 ^ k + p.2 ^ k = a}

/-- Defining `Nat.card` presentation of `FiniteField.twoPowRepCount`. -/
theorem twoPowRepCount_def (F : Type*) [Semiring F] (k : ℕ) (a : F) :
    twoPowRepCount F k a = Nat.card {p : F × F // p.1 ^ k + p.2 ^ k = a} := by
  rfl

/-- `Finset.filter` bridge for `FiniteField.twoPowRepCount` when `F` has `Fintype` and
`DecidableEq` instances. -/
theorem twoPowRepCount_eq_card_filter (F : Type*) [Semiring F] [Fintype F] [DecidableEq F]
    (k : ℕ) (a : F) :
    twoPowRepCount F k a = (univ.filter fun p : F × F ↦ p.1 ^ k + p.2 ^ k = a).card := by
  rw [twoPowRepCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype]

/-- Over a finite semiring `F`, `0 < twoPowRepCount F k a` if and only if `a` is a sum of two
`k`-th powers in `F`. -/
theorem twoPowRepCount_pos_iff {F : Type*} [Semiring F] [Finite F] (k : ℕ) (a : F) :
    0 < twoPowRepCount F k a ↔ ∃ x y : F, x ^ k + y ^ k = a := by
  rw [twoPowRepCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨⟨x, y⟩, hxy⟩, _⟩ ↦ ⟨x, y, hxy⟩, fun ⟨x, y, hxy⟩ ↦ ⟨⟨⟨(x, y), hxy⟩⟩, inferInstance⟩⟩

/-- Fiber-sum decomposition of `twoPowRepCount` over any finite ring `F`:
`twoPowRepCount F k a = ∑ u : F, Nat.card {x : F // x ^ k = u} * Nat.card {y : F // y ^ k = a - u}`.
-/
theorem twoPowRepCount_eq_sum_natCard_fiber {F : Type*} [Ring F] [Fintype F] (k : ℕ) (a : F) :
    twoPowRepCount F k a =
      ∑ u : F, Nat.card {x : F // x ^ k = u} * Nat.card {y : F // y ^ k = a - u} := by
  classical
  rw [twoPowRepCount_eq_card_filter]
  have hpart : (univ.filter fun p : F × F ↦ p.1 ^ k + p.2 ^ k = a) =
      univ.biUnion (fun u : F ↦
        (univ.filter fun x : F ↦ x ^ k = u) ×ˢ (univ.filter fun y : F ↦ y ^ k = a - u)) := by
    ext ⟨x, y⟩
    simp only [mem_filter, mem_univ, true_and, mem_biUnion, mem_product]
    exact ⟨fun h ↦ ⟨x ^ k, rfl, eq_sub_of_add_eq' h⟩,
      fun ⟨_, hx, hy⟩ ↦ by rw [hx, hy, add_sub_cancel]⟩
  rw [hpart, card_biUnion]
  · refine sum_congr rfl fun u _ ↦ ?_
    rw [card_product, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_subtype,
      Fintype.card_subtype]
  · intro u₁ _ u₂ _ hne
    refine disjoint_left.mpr fun p hp₁ hp₂ ↦ ?_
    simp only [mem_product, mem_filter, mem_univ, true_and] at hp₁ hp₂
    exact hne (hp₁.1.symm.trans hp₂.1)

/-- **Jacobi-sum formula for two-$e$-th-power representations** over a finite field `F`: for
`e ∣ |F| - 1` (`1 ≤ e`), cyclic generator `g` of `Fˣ`, and `a ≠ 0`,
`twoPowRepCount F e a = |F| + ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e, (χ ^ (i + j)) a * J(χ ^ i, χ ^ j)`.
-/
theorem twoPowRepCount_eq_card_add_sum_jacobiSum {F : Type*} [Field F] [Fintype F]
    {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1)
    {g : Fˣ} (hg : ∀ u : Fˣ, u ∈ Subgroup.zpowers g) {a : F} (ha : a ≠ 0) :
    (twoPowRepCount F e a : ℂ) =
      (Nat.card F : ℂ) +
        ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e,
          (orderPowChar he hdvd hg ^ (i + j)) a *
            jacobiSum (orderPowChar he hdvd hg ^ i) (orderPowChar he hdvd hg ^ j) := by
  set χ := orderPowChar he hdvd hg
  rw [twoPowRepCount_eq_sum_natCard_fiber, Nat.cast_sum]
  have hsubst (u : F) :
      ((Nat.card {x : F // x ^ e = u} * Nat.card {y : F // y ^ e = a - u} : ℕ) : ℂ) =
        ((1 + ∑ i ∈ Ico 1 e, (χ ^ i) u) +
          ((∑ j ∈ Ico 1 e, (χ ^ j) (a - u)) +
            ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e, (χ ^ i) u * (χ ^ j) (a - u))) := by
    rw [Nat.cast_mul, ← one_add_sum_Ico_orderPowChar_eq_natCard he hdvd hg u,
      ← one_add_sum_Ico_orderPowChar_eq_natCard he hdvd hg (a - u)]
    have hmul : (∑ i ∈ Ico 1 e, (χ ^ i) u) * (∑ j ∈ Ico 1 e, (χ ^ j) (a - u)) =
        ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e, (χ ^ i) u * (χ ^ j) (a - u) := by
      rw [sum_mul]; simp_rw [mul_sum]
    linear_combination hmul
  rw [sum_congr rfl (fun u _ ↦ hsubst u), sum_add_distrib, sum_add_distrib, sum_add_distrib]
  have h1 : (∑ _u : F, (1 : ℂ)) = (Nat.card F : ℂ) := by
    rw [sum_const, card_univ, nsmul_eq_mul, mul_one, Nat.card_eq_fintype_card]
  have h2 : ∑ u : F, ∑ i ∈ Ico 1 e, (χ ^ i) u = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun i hi ↦ ?_
    exact MulChar.sum_eq_zero_of_ne_one
      (orderPowChar_pow_ne_one he hdvd hg (mem_Ico.mp hi).1 (mem_Ico.mp hi).2)
  have h3 : ∑ u : F, ∑ j ∈ Ico 1 e, (χ ^ j) (a - u) = 0 := by
    rw [sum_comm]; refine sum_eq_zero fun j hj ↦ ?_
    have hshift : ∑ u : F, (χ ^ j) (a - u) = ∑ x : F, (χ ^ j) x :=
      Fintype.sum_equiv (Equiv.subLeft a) _ _ (fun _ ↦ rfl)
    rw [hshift]
    exact MulChar.sum_eq_zero_of_ne_one
      (orderPowChar_pow_ne_one he hdvd hg (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)
  have h4 : ∑ u : F, ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e, (χ ^ i) u * (χ ^ j) (a - u) =
      ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e, (χ ^ (i + j)) a * jacobiSum (χ ^ i) (χ ^ j) := by
    rw [sum_comm]; refine sum_congr rfl fun i _ ↦ ?_
    rw [sum_comm]; refine sum_congr rfl fun j _ ↦ ?_
    have hscale : ∑ u : F, (χ ^ i) u * (χ ^ j) (a - u) =
        ∑ x : F, (χ ^ i) (a * x) * (χ ^ j) (a - a * x) :=
      (Fintype.sum_equiv (Equiv.mulLeft₀ a ha) _ _ (fun _ ↦ rfl)).symm
    rw [hscale, jacobiSum, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [show a - a * x = a * (1 - x) by ring, map_mul, map_mul, pow_add, MulChar.mul_apply]; ring
  rw [h1, h2, h3, h4, add_zero, zero_add]

/-- **Refined Weil archimedean error bound for two-$e$-th-power representations** over a finite
field `F`: for `e ∣ |F| - 1` (`1 ≤ e`) and `a ≠ 0`,
`|(twoPowRepCount F e a : ℝ) - |F|| ≤ (e - 1) * (e - 2) * √|F| + (e - 1)`. -/
theorem abs_twoPowRepCount_sub_natCard_le {F : Type*} [Field F] [Finite F]
    {e : ℕ} (he : 1 ≤ e) (hdvd : e ∣ Nat.card F - 1) {a : F} (ha : a ≠ 0) :
    |(twoPowRepCount F e a : ℝ) - (Nat.card F : ℝ)| ≤
      ((e : ℝ) - 1) * ((e : ℝ) - 2) * Real.sqrt (Nat.card F) + ((e : ℝ) - 1) := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Fˣ)
  set χ := orderPowChar he hdvd hg
  have hexp := twoPowRepCount_eq_card_add_sum_jacobiSum he hdvd hg ha
  set δ : ℝ := (twoPowRepCount F e a : ℝ) - (Nat.card F : ℝ)
  have hdiff : (δ : ℂ) = ∑ i ∈ Ico 1 e, ∑ j ∈ Ico 1 e,
      (χ ^ (i + j)) a * jacobiSum (χ ^ i) (χ ^ j) := by
    dsimp only [δ]
    rw [Complex.ofReal_sub, Complex.ofReal_natCast, Complex.ofReal_natCast]; linear_combination hexp
  change |δ| ≤ _
  rw [← (Complex.norm_real δ).trans (Real.norm_eq_abs δ), hdiff]
  rcases eq_or_lt_of_le he with rfl | he2
  · simp
  · have hnorm_a (m : ℕ) : ‖(χ ^ m) a‖ = 1 := by
      have hpow : ((χ ^ m) a) ^ e = 1 := by
        have ha_eq : a = ((Units.mk0 a ha : Fˣ) : F) := rfl
        rw [ha_eq, ← MulChar.pow_apply_coe, ← pow_mul, mul_comm m e, pow_mul,
          orderPowChar_pow_eq_one he hdvd hg, one_pow, MulChar.one_apply_coe]
      exact Complex.norm_eq_one_of_pow_eq_one hpow (by omega)
    refine (norm_sum_le (Ico 1 e) _).trans ?_
    have hinner : ∀ i ∈ Ico 1 e,
        ‖∑ j ∈ Ico 1 e, (χ ^ (i + j)) a * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
          ((e : ℝ) - 2) * Real.sqrt (Nat.card F) + 1 := fun i hi ↦ by
      rw [mem_Ico] at hi
      have hmem : e - i ∈ Ico 1 e := mem_Ico.mpr ⟨by omega, by omega⟩
      rw [← sum_erase_add _ _ hmem]
      refine (norm_add_le _ _).trans ?_
      have hres : ‖(χ ^ (i + (e - i))) a * jacobiSum (χ ^ i) (χ ^ (e - i))‖ = 1 := by
        rw [norm_mul, hnorm_a, one_mul]
        exact MulChar.norm_jacobiSum_of_mul_eq_one
          (by rw [← pow_add, show i + (e - i) = e by omega, orderPowChar_pow_eq_one he hdvd hg])
          (orderPowChar_pow_ne_one he hdvd hg hi.1 hi.2)
      rw [hres]
      have herase_le :
          ‖∑ j ∈ (Ico 1 e).erase (e - i), (χ ^ (i + j)) a * jacobiSum (χ ^ i) (χ ^ j)‖ ≤
            ((e : ℝ) - 2) * Real.sqrt (Nat.card F) := by
        refine (norm_sum_le ((Ico 1 e).erase (e - i)) _).trans ?_
        have hterm : ∀ j ∈ (Ico 1 e).erase (e - i),
            ‖(χ ^ (i + j)) a * jacobiSum (χ ^ i) (χ ^ j)‖ ≤ Real.sqrt (Nat.card F) := fun _ _ ↦ by
          rw [norm_mul, hnorm_a, one_mul, Nat.card_eq_fintype_card]
          exact MulChar.norm_jacobiSum_le_sqrt_card
            (Or.inl (orderPowChar_pow_ne_one he hdvd hg hi.1 hi.2))
        refine (sum_le_sum hterm).trans ?_
        rw [sum_const, nsmul_eq_mul, card_erase_of_mem hmem, Nat.card_Ico, Nat.sub_sub,
          Nat.cast_sub (Nat.succ_le_of_lt he2)]
        norm_num
      linarith
    refine (sum_le_sum hinner).trans ?_
    rw [sum_const, Nat.card_Ico, nsmul_eq_mul, Nat.cast_sub he, Nat.cast_one]; linarith

private lemma sub_one_sq_lt_sqrt {e q : ℕ} (he : 1 ≤ e) (hbound : (e - 1) ^ 4 < q) :
    ((e : ℝ) - 1) ^ 2 < Real.sqrt q := by
  have ht_sq : Real.sqrt q ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have hlt : (((e - 1) ^ 4 : ℕ) : ℝ) < (q : ℝ) := by exact_mod_cast hbound
  rw [Nat.cast_pow, Nat.cast_sub he, Nat.cast_one] at hlt
  have hsq : (((e : ℝ) - 1) ^ 2) ^ 2 < Real.sqrt q ^ 2 := by
    rw [ht_sq]; linarith [show (((e : ℝ) - 1) ^ 2) ^ 2 = ((e : ℝ) - 1) ^ 4 by ring]
  nlinarith [Real.sqrt_nonneg q, sq_nonneg ((e : ℝ) - 1)]

private lemma weil_error_lt_card {e q : ℕ} (he : 1 ≤ e) (hq : 2 ≤ q) (hbound : (e - 1) ^ 4 < q) :
    ((e : ℝ) - 1) * ((e : ℝ) - 2) * Real.sqrt q + ((e : ℝ) - 1) < (q : ℝ) := by
  set t : ℝ := Real.sqrt q
  have ht_sq : t ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg q
  rcases eq_or_lt_of_le he with rfl | he2
  · norm_num; exact_mod_cast lt_of_lt_of_le (by decide : 0 < 2) hq
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he2) with rfl | he3
    · norm_num; exact_mod_cast lt_of_lt_of_le (by decide : 1 < 2) hq
    · set m : ℝ := (e : ℝ) - 1
      have hm2 : (2 : ℝ) ≤ m := by
        dsimp only [m]; linarith [show (3 : ℝ) ≤ (e : ℝ) by exact_mod_cast he3]
      have ht_gt : m ^ 2 < t := sub_one_sq_lt_sqrt he hbound
      rw [← ht_sq]
      have hpos1 : 0 < (t - m ^ 2) * (t + m) := mul_pos (by linarith) (by linarith)
      have hpos2 : 0 < m * (m ^ 2 - 1) := mul_pos (by linarith) (by nlinarith)
      have hfactor : t ^ 2 - (((e : ℝ) - 1) * ((e : ℝ) - 2) * t + ((e : ℝ) - 1)) =
          (t - m ^ 2) * (t + m) + m * (m ^ 2 - 1) := by dsimp only [m]; ring
      linarith

private lemma weil_error_add_sq_lt_card {e q : ℕ} (he : 1 ≤ e)
    (hbound : (e - 1) ^ 4 + 6 * e < q) :
    ((e : ℝ) - 1) * ((e : ℝ) - 2) * Real.sqrt q + ((e : ℝ) - 1) + (e : ℝ) ^ 2 < (q : ℝ) := by
  set t : ℝ := Real.sqrt q
  have ht_sq : t ^ 2 = (q : ℝ) := Real.sq_sqrt (Nat.cast_nonneg q)
  have ht_nonneg : 0 ≤ t := Real.sqrt_nonneg q
  rcases eq_or_lt_of_le he with rfl | he2
  · norm_num at hbound ⊢; exact_mod_cast (by omega : 1 < q)
  · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he2) with rfl | he3
    · norm_num at hbound ⊢; exact_mod_cast (by omega : 5 < q)
    · rcases eq_or_lt_of_le (Nat.succ_le_of_lt he3) with rfl | he4
      · norm_num at hbound ⊢
        have hq34 : (34 : ℝ) < (q : ℝ) := by exact_mod_cast hbound
        have ht5 : (5 : ℝ) < t := by
          have : (5 : ℝ) ^ 2 < t ^ 2 := by rw [ht_sq]; linarith
          nlinarith
        rw [← ht_sq]; nlinarith
      · set m : ℝ := (e : ℝ) - 1
        have hm3 : (3 : ℝ) ≤ m := by
          dsimp only [m]; linarith [show (4 : ℝ) ≤ (e : ℝ) by exact_mod_cast he4]
        have ht_gt : m ^ 2 < t := sub_one_sq_lt_sqrt he (by omega)
        rw [← ht_sq]
        have hpos1 : 0 < (t - m ^ 2) * (t + m) := mul_pos (by linarith) (by linarith)
        have hpos2 : 0 ≤ (m - 3) * (m ^ 2 + 2 * m + 3) :=
          mul_nonneg (by linarith) (by nlinarith)
        have hfactor : t ^ 2 - (((e : ℝ) - 1) * ((e : ℝ) - 2) * t + ((e : ℝ) - 1) + (e : ℝ) ^ 2) =
            (t - m ^ 2) * (t + m) + ((m - 3) * (m ^ 2 + 2 * m + 3) + 8) := by
          dsimp only [m]; ring
        linarith

/-- **Small's two-power Waring theorem** over finite fields: for any finite field `F` and integer
`k ≥ 1` satisfying `(k - 1) ^ 4 < |F|`, every element `a : F` is a sum of two `k`-th powers
`x ^ k + y ^ k = a`. -/
theorem exists_pow_add_pow_eq {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k)
    (hcard : (k - 1) ^ 4 < Nat.card F) (a : F) :
    ∃ x y : F, x ^ k + y ^ k = a := by
  rcases eq_or_ne a 0 with rfl | ha
  · exact ⟨0, 0, by rw [zero_pow (by omega), add_zero]⟩
  · set e := Nat.gcd k (Nat.card F - 1)
    have he_pos : 1 ≤ e := Nat.gcd_pos_of_pos_left _ (by omega)
    have he_dvd : e ∣ Nat.card F - 1 := Nat.gcd_dvd_right k (Nat.card F - 1)
    have he_le : e ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k (Nat.card F - 1))
    have he_bound : (e - 1) ^ 4 < Nat.card F :=
      lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.sub_le_sub_right he_le 1) 4) hcard
    have hq2 : 2 ≤ Nat.card F := one_lt_natCard_field
    have hweil := abs_twoPowRepCount_sub_natCard_le he_pos he_dvd ha
    have herr := weil_error_lt_card he_pos hq2 he_bound
    have hpos_real : (0 : ℝ) < (twoPowRepCount F e a : ℝ) := by
      linarith [(abs_le.mp hweil).1]
    have hpos : 0 < twoPowRepCount F e a := by exact_mod_cast hpos_real
    obtain ⟨u, v, huv⟩ := (twoPowRepCount_pos_iff e a).mp hpos
    obtain ⟨x, hx⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk (u ^ e)).mpr ⟨u, rfl⟩
    obtain ⟨y, hy⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk (v ^ e)).mpr ⟨v, rfl⟩
    exact ⟨x, y, by rw [hx, hy, huv]⟩

/-- **Distinct-power refinement of Small's theorem** over finite fields: for any finite field `F`
and integer `k ≥ 1` satisfying `(k - 1) ^ 4 + 6 * k < |F|`, every nonzero element `a : F` admits
`x, y : F` with `x ^ k + y ^ k = a` and `x ^ k ≠ y ^ k`. -/
theorem exists_pow_add_pow_eq_and_ne {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k)
    (hcard : (k - 1) ^ 4 + 6 * k < Nat.card F) {a : F} (ha : a ≠ 0) :
    ∃ x y : F, x ^ k + y ^ k = a ∧ x ^ k ≠ y ^ k := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  set e := Nat.gcd k (Nat.card F - 1)
  have he_pos : 1 ≤ e := Nat.gcd_pos_of_pos_left _ (by omega)
  have he_dvd : e ∣ Nat.card F - 1 := Nat.gcd_dvd_right k (Nat.card F - 1)
  have he_le : e ≤ k := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k (Nat.card F - 1))
  have he_bound : (e - 1) ^ 4 + 6 * e < Nat.card F := by
    have h1 : (e - 1) ^ 4 ≤ (k - 1) ^ 4 := Nat.pow_le_pow_left (Nat.sub_le_sub_right he_le 1) 4
    omega
  have hweil := abs_twoPowRepCount_sub_natCard_le he_pos he_dvd ha
  have herr := weil_error_add_sq_lt_card he_pos he_bound
  have hgt_real : (e : ℝ) ^ 2 < (twoPowRepCount F e a : ℝ) := by
    linarith [(abs_le.mp hweil).1]
  have hgt : e ^ 2 < twoPowRepCount F e a := by exact_mod_cast hgt_real
  set S : Finset (F × F) := univ.filter fun p : F × F ↦ p.1 ^ e + p.2 ^ e = a
  set Seq : Finset (F × F) := S.filter fun p : F × F ↦ p.1 ^ e = p.2 ^ e
  have hSeq_le : Seq.card ≤ e ^ 2 := by
    by_cases h2 : (2 : F) = 0
    · have hempty : Seq = ∅ := by
        rw [eq_empty_iff_forall_notMem]
        intro p hp
        simp only [Seq, S, mem_filter, mem_univ, true_and] at hp
        have hsum : (2 : F) * p.1 ^ e = a := by
          linear_combination hp.1 + hp.2
        rw [h2, zero_mul] at hsum
        exact ha hsum.symm
      rw [hempty, card_empty]
      exact Nat.zero_le _
    · set c : F := a / 2
      have hc : c ≠ 0 := div_ne_zero ha h2
      set R : Finset F := univ.filter fun x : F ↦ x ^ e = c
      have hsub : Seq ⊆ R ×ˢ R := by
        intro p hp
        simp only [Seq, S, R, mem_filter, mem_univ, true_and, mem_product] at hp ⊢
        have h2x : (2 : F) * p.1 ^ e = a := by
          linear_combination hp.1 + hp.2
        have hx : p.1 ^ e = c := eq_div_of_mul_eq h2 (by rw [mul_comm]; exact h2x)
        exact ⟨hx, hp.2.symm.trans hx⟩
      have hR_le : R.card ≤ e := by
        have hR_eq : R.card = Nat.card {x : F // x ^ e = c} := by
          rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
        rw [hR_eq]
        by_cases hex : ∃ x : F, x ^ e = c
        · rw [natCard_pow_fiber_of_exists he_pos he_dvd hc hex]
        · rw [natCard_pow_fiber_of_not_exists hex]
          exact Nat.zero_le e
      calc Seq.card
        _ ≤ (R ×ˢ R).card := card_le_card hsub
        _ = R.card * R.card := card_product R R
        _ ≤ e * e := Nat.mul_le_mul hR_le hR_le
        _ = e ^ 2 := (sq e).symm
  have hS_card : S.card = twoPowRepCount F e a :=
    (twoPowRepCount_eq_card_filter F e a).symm
  have hne : (S \ Seq).Nonempty := by
    rw [← ne_empty_iff_nonempty]
    intro hemp
    have hsub : S ⊆ Seq := sdiff_eq_empty_iff_subset.mp hemp
    have hle : S.card ≤ Seq.card := card_le_card hsub
    omega
  obtain ⟨⟨u, v⟩, huv⟩ := hne
  simp only [mem_sdiff, Seq, S, mem_filter, mem_univ, true_and, not_and] at huv
  have huv_eq : u ^ e + v ^ e = a := huv.1
  have huv_ne : u ^ e ≠ v ^ e := huv.2 huv.1
  obtain ⟨x, hx⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk (u ^ e)).mpr ⟨u, rfl⟩
  obtain ⟨y, hy⟩ := (exists_pow_eq_iff_exists_pow_gcd_eq hk (v ^ e)).mpr ⟨v, rfl⟩
  exact ⟨x, y, by rw [hx, hy, huv_eq], by rw [hx, hy]; exact huv_ne⟩

end FiniteField

end TwoPowWaring

/-!
### 3. $2 \times 2$ regular semisimple decompositions and the $2 \times 2$ matrix Waring theorem
-/

section MatrixFinTwoWaring

namespace Matrix

private lemma conj_eq_of_mul_eq {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (g : GeneralLinearGroup n F) {A B : Matrix n n F} (hmul : g.val * A = B * g.val) :
    g.val * A * g⁻¹.val = B := by
  have hg_inv : g.val * g⁻¹.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (mul_inv_cancel g)
  calc g.val * A * g⁻¹.val
    _ = (B * g.val) * g⁻¹.val := by rw [hmul]
    _ = B * (g.val * g⁻¹.val) := mul_assoc B g.val g⁻¹.val
    _ = B := by rw [hg_inv, mul_one]

private lemma conj_mul_eq {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (g₁ g₂ : GeneralLinearGroup n F) (M : Matrix n n F) :
    (g₁ * g₂).val * M * (g₁ * g₂)⁻¹.val = g₁.val * (g₂.val * M * g₂⁻¹.val) * g₁⁻¹.val := by
  have hmul : (g₁ * g₂).val = g₁.val * g₂.val := rfl
  have hinv : (g₁ * g₂)⁻¹.val = g₂⁻¹.val * g₁⁻¹.val :=
    congrArg Units.val (_root_.mul_inv_rev g₁ g₂)
  rw [hmul, hinv]
  simp only [mul_assoc]

/-- **$2 \times 2$ regular semisimple additive decomposition** over an arbitrary field `F`: if
`Z : Matrix (Fin 2) (Fin 2) F` is nonscalar and `a₁ ≠ a₂`, `b₁ ≠ b₂` satisfy the trace condition
`Z.trace = (a₁ + a₂) + (b₁ + b₂)`, then `Z` is the sum of a `GL₂(F)`-conjugate of
`diagonal ![a₁, a₂]` and a `GL₂(F)`-conjugate of `diagonal ![b₁, b₂]`. -/
theorem exists_conj_diagonal_add_conj_diagonal_eq_fin_two {F : Type*} [Field F]
    (Z : Matrix (Fin 2) (Fin 2) F) (hns : ¬ ∃ c : F, Z = scalar (Fin 2) c)
    {a₁ a₂ b₁ b₂ : F} (ha : a₁ ≠ a₂) (hb : b₁ ≠ b₂)
    (htr : Z.trace = (a₁ + a₂) + (b₁ + b₂)) :
    ∃ g₁ g₂ : GeneralLinearGroup (Fin 2) F,
      (g₁.val * diagonal ![a₁, a₂] * g₁⁻¹.val) + (g₂.val * diagonal ![b₁, b₂] * g₂⁻¹.val) = Z := by
  obtain ⟨P, hP_det, hP_mul⟩ := TauCeti.exists_det_ne_zero_mul_eq_mul_companionFinTwo
    (fun ⟨c, hc⟩ ↦ hns ⟨c, hc.symm⟩)
  let gP : GeneralLinearGroup (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero P hP_det
  set Z' : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![0, -Z.det], ![1, Z.trace]]
  have hgP : gP.val * Z' * gP⁻¹.val = Z := by
    refine conj_eq_of_mul_eq gP ?_
    change P * Z' = Z * P
    rw [hP_mul, TauCeti.companionFinTwo_def]
  set r : F := a₁ * a₂ - Z.det + b₁ * (Z.trace - b₂)
  set Y' : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![b₁, r], ![0, b₂]]
  set X' : Matrix (Fin 2) (Fin 2) F := Z' - Y'
  let Q : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![1, r], ![0, b₂ - b₁]]
  have hQ_det : Q.det ≠ 0 := by
    have : Q.det = b₂ - b₁ := by simp [Q, det_fin_two]
    exact this ▸ sub_ne_zero.mpr hb.symm
  let gQ : GeneralLinearGroup (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero Q hQ_det
  have hY'_eq : gQ.val * diagonal ![b₁, b₂] * gQ⁻¹.val = Y' := by
    refine conj_eq_of_mul_eq gQ ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gQ, Q, Y'] <;> ring
  let R : Matrix (Fin 2) (Fin 2) F := Matrix.of ![![-a₂ - b₁, -a₁ - b₁], ![1, 1]]
  have hR_det : R.det ≠ 0 := by
    have : R.det = a₁ - a₂ := by
      simp only [R, det_fin_two, of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    exact this ▸ sub_ne_zero.mpr ha
  let gR : GeneralLinearGroup (Fin 2) F := GeneralLinearGroup.mkOfDetNeZero R hR_det
  have hX'_eq : gR.val * diagonal ![a₁, a₂] * gR⁻¹.val = X' := by
    refine conj_eq_of_mul_eq gR ?_
    ext i j
    rw [Matrix.mul_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [gR, R, X', Z', Y', r, htr] <;> ring
  refine ⟨gP * gR, gP * gQ, ?_⟩
  rw [conj_mul_eq, conj_mul_eq, hX'_eq, hY'_eq, ← add_mul, ← mul_add, sub_add_cancel, hgP]

private lemma conj_pow_eq {F : Type*} [Field F] {n : Type*} [Fintype n] [DecidableEq n]
    (g : GeneralLinearGroup n F) (M : Matrix n n F) (k : ℕ) :
    (g.val * M * g⁻¹.val) ^ k = g.val * M ^ k * g⁻¹.val := by
  have hg_inv : g⁻¹.val * g.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (inv_mul_cancel g)
  have hg_inv' : g.val * g⁻¹.val = 1 := by
    simpa only [Units.val_mul, Units.val_one] using congrArg Units.val (mul_inv_cancel g)
  induction k with
  | zero => rw [pow_zero, pow_zero, mul_one, hg_inv']
  | succ k ih =>
    rw [pow_succ, ih, pow_succ]
    calc g.val * M ^ k * g⁻¹.val * (g.val * M * g⁻¹.val)
      _ = g.val * M ^ k * (g⁻¹.val * g.val) * M * g⁻¹.val := by simp only [mul_assoc]
      _ = g.val * (M ^ k * M) * g⁻¹.val := by rw [hg_inv, mul_one]; simp only [mul_assoc]

/-- **$2 \times 2$ finite-field matrix Waring theorem**: over any finite field `F`, if `1 ≤ k` and
`(k - 1) ^ 4 + 6 * k < |F|`, then every `2 × 2` matrix `Z : Matrix (Fin 2) (Fin 2) F` is a sum of
two `k`-th powers `A ^ k + B ^ k = Z`. -/
theorem exists_pow_add_pow_eq_fin_two {F : Type*} [Field F] [Finite F] {k : ℕ} (hk : 1 ≤ k)
    (hcard : (k - 1) ^ 4 + 6 * k < Nat.card F) (Z : Matrix (Fin 2) (Fin 2) F) :
    ∃ A B : Matrix (Fin 2) (Fin 2) F, A ^ k + B ^ k = Z := by
  by_cases hsc : ∃ c : F, Z = scalar (Fin 2) c
  · obtain ⟨c, rfl⟩ := hsc
    obtain ⟨x, y, hxy⟩ := FiniteField.exists_pow_add_pow_eq hk (by omega) c
    refine ⟨scalar (Fin 2) x, scalar (Fin 2) y, ?_⟩
    rw [← map_pow, ← map_pow, ← map_add, hxy]
  · have hpick : ∃ w : F, w ^ k ≠ 0 ∧ w ^ k ≠ Z.trace := by
      by_cases htr1 : Z.trace = 1
      · have hgcd_lt : Nat.gcd k (Nat.card F - 1) < Nat.card F - 1 := by
          have hle : Nat.gcd k (Nat.card F - 1) ≤ k :=
            Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k (Nat.card F - 1))
          omega
        obtain ⟨w, hw0, hw1⟩ := (FiniteField.exists_pow_ne_zero_and_ne_one_iff hk).mpr hgcd_lt
        exact ⟨w, hw0, htr1 ▸ hw1⟩
      · exact ⟨1, by rw [one_pow]; exact one_ne_zero, by rw [one_pow]; exact Ne.symm htr1⟩
    obtain ⟨w, hw0, hwt⟩ := hpick
    have hrem : Z.trace - w ^ k ≠ 0 := sub_ne_zero.mpr hwt.symm
    obtain ⟨x, y, hxy_sum, hxy_ne⟩ := FiniteField.exists_pow_add_pow_eq_and_ne hk hcard hrem
    have h0pow : (0 : F) ^ k = 0 := zero_pow (by omega)
    have htr : Z.trace = (w ^ k + (0 : F) ^ k) + (x ^ k + y ^ k) := by
      rw [h0pow, add_zero, hxy_sum, add_sub_cancel]
    obtain ⟨g₁, g₂, hdecomp⟩ := exists_conj_diagonal_add_conj_diagonal_eq_fin_two Z hsc
      (by rw [h0pow]; exact hw0) hxy_ne htr
    refine ⟨g₁.val * diagonal ![w, 0] * g₁⁻¹.val, g₂.val * diagonal ![x, y] * g₂⁻¹.val, ?_⟩
    rw [conj_pow_eq, conj_pow_eq, diagonal_pow, diagonal_pow]
    have hd1 : (![w, (0 : F)] ^ k) = ![w ^ k, (0 : F) ^ k] := by
      ext i
      fin_cases i <;> rfl
    have hd2 : (![x, y] ^ k) = ![x ^ k, y ^ k] := by
      ext i
      fin_cases i <;> rfl
    rw [hd1, hd2]
    exact hdecomp

end Matrix

end MatrixFinTwoWaring

/-!
### 4. Concrete `[Nontrivial]` witnesses over `ZMod 5` and `ZMod 17`
-/

section Witnesses

private local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private local instance : Fact (Nat.Prime 17) := ⟨by decide⟩

/-- `[Nontrivial]` sharpness witness on `ZMod 5` at `k = 4` (where `(4 - 1)^4 = 81 ≥ 5`):
`twoPowRepCount (ZMod 5) 4 3 = 0`. -/
theorem FiniteField.twoPowRepCount_zmod_five_pow_four_three :
    FiniteField.twoPowRepCount (ZMod 5) 4 (3 : ZMod 5) = 0 := by
  rw [FiniteField.twoPowRepCount_eq_card_filter]
  decide

/-- `[Nontrivial]` sharpness counterexample on `ZMod 5` at `k = 4` (where `(4 - 1)^4 = 81 ≥ 5`):
`3 : ZMod 5` is not a sum of two `4`-th powers in `ZMod 5`. -/
theorem FiniteField.not_exists_pow_four_add_pow_four_eq_three_zmod_five :
    ¬ ∃ x y : ZMod 5, x ^ 4 + y ^ 4 = (3 : ZMod 5) := by
  rw [← FiniteField.twoPowRepCount_pos_iff, FiniteField.twoPowRepCount_zmod_five_pow_four_three]
  exact Nat.lt_irrefl 0

/-- `[Nontrivial]` positive witness of Small's theorem on `ZMod 5` at `k = 2`
(`(2 - 1)^4 = 1 < 5`): every element of `ZMod 5` is a sum of two squares. -/
theorem FiniteField.exists_sq_add_sq_eq_zmod_five (a : ZMod 5) :
    ∃ x y : ZMod 5, x ^ 2 + y ^ 2 = a :=
  FiniteField.exists_pow_add_pow_eq (by decide : 1 ≤ 2)
    (by rw [Nat.card_zmod 5]; decide) a

/-- `[Nontrivial]` exact representation-count witness on `ZMod 5` for `x ^ 2 + y ^ 2 = 1`:
`twoPowRepCount (ZMod 5) 2 1 = 4`, saturating the refined Weil bound `|4 - 5| = 1 ≤ 1`. -/
theorem FiniteField.twoPowRepCount_zmod_five_sq_one :
    FiniteField.twoPowRepCount (ZMod 5) 2 (1 : ZMod 5) = 4 := by
  rw [FiniteField.twoPowRepCount_eq_card_filter]
  decide

/-- `[Nontrivial]` positive witness of the `2 × 2` finite-field matrix Waring theorem on `ZMod 17`
at `k = 2` (`(2 - 1)^4 + 6 * 2 = 13 < 17`): every `2 × 2` matrix over `ZMod 17` is a sum of two
squares. -/
theorem Matrix.exists_sq_add_sq_eq_fin_two_zmod_seventeen
    (Z : Matrix (Fin 2) (Fin 2) (ZMod 17)) :
    ∃ A B : Matrix (Fin 2) (Fin 2) (ZMod 17), A ^ 2 + B ^ 2 = Z :=
  Matrix.exists_pow_add_pow_eq_fin_two (by decide : 1 ≤ 2)
    (by rw [Nat.card_zmod 17]; decide) Z

end Witnesses
