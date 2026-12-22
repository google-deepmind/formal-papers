module

public import PaperLib.Combinatorics.DifferenceSet.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic

import PaperLib.Combinatorics.DifferenceSet.Multiplier
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.Cyclotomic.Basic
import Mathlib.NumberTheory.Cyclotomic.Gal
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Type II Cyclic Partial Difference Set Triviality Theorem

This module proves the triviality theorem for Type II regular partial difference sets in finite
cyclic groups (Ma 1984 / Leung–Ma 1990): if `D` is a Type II regular `(v, k, l, m)`-partial
difference set in `ZMod v` (or any finite cyclic group of order `v`) with `k < v - 1`, then
necessarily `m = 0` or `m = k`.

Equivalently, no regular `(v, k, l, m)`-partial difference set in `ZMod v` (or a finite cyclic
group) satisfying `0 < m < k < v - 1` can be of Type II; combining this with Ma's discriminant
dichotomy (`PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne`) forces
`pdsDiscriminant k l m = v` and shows that `pdsDiscriminant k l m` is not a square in `ℤ`.

## Main declarations

- `Finset.mulDiffCount_le_card_left`, `Finset.addDiffCount_le_card_left`: upper bound
  `mulDiffCount A B g ≤ #A` (and additive counterpart) for difference multiplicities.
- `Finset.IsTypeIIPDS.eq_zero_or_eq_card_of_zmod`,
  `Finset.IsTypeIIMulPDS.eq_zero_or_eq_card_of_zmod`,
  `Finset.IsTypeIIPDS.eq_zero_or_eq_card_of_isAddCyclic`,
  `Finset.IsTypeIIMulPDS.eq_zero_or_eq_card_of_isCyclic`: Type II cyclic PDS triviality theorem.
- `Finset.IsRegularPDS.not_isSquare_pdsDiscriminant_of_zmod`,
  `Finset.IsRegularPDS.not_isTypeIIPDS_of_zmod`,
  `Finset.IsRegularPDS.pdsDiscriminant_eq_of_zmod`: non-Type-II and discriminant consequences
  for proper regular cyclic PDSs with `0 < m < k < v - 1` (plus general cyclic counterparts).
- `Finset.isTypeIIPDS_zmod_six`, `Finset.not_isTypeIIPDS_paleyFive_of_cyclic`,
  `Finset.pdsDiscriminant_paleyFive_eq`, `Finset.isTypeIIPDS_zmod_five_erase_zero`:
  active `[Nontrivial]` Type II witness in `ZMod 6`, Paley `ZMod 5` non-Type-II witness,
  and sharpness witness for `k < v - 1`.

## References

* Mojtaba Jazaeri, *Neumaier Cayley graphs*, arXiv:2308.11572 (2023) (source licensed under CC
  BY 4.0).
-/

public section

namespace Finset

open PaperLib.Finset (mulCharSum mulCharSum_def)

section DiffCountBounds

variable {G : Type*} [Group G] [DecidableEq G]

/-- Every difference multiplicity `Finset.mulDiffCount A B g` is at most `#A`. -/
@[to_additive
/-- Every additive difference multiplicity `Finset.addDiffCount A B g` is at most `#A`. -/]
theorem mulDiffCount_le_card_left (A B : Finset G) (g : G) :
    mulDiffCount A B g ≤ #A := by
  rw [mulDiffCount_def]
  refine Finset.card_le_card_of_injOn (fun p ↦ p.1) ?_ ?_
  · rintro ⟨a, b⟩ hp
    rw [mem_coe, mem_filter, mem_product] at hp
    exact mem_coe.mpr hp.1.1
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : a₁ = a₂)
    rw [mem_coe, mem_filter] at hp₁ hp₂
    exact Prod.ext rfl (inv_injective (mul_left_cancel (hp₁.2.trans hp₂.2.symm)))

private lemma addDiffCount_eq_card_filter_add {H : Type*} [AddCommGroup H] [DecidableEq H]
    (D : Finset H) (h : H) :
    addDiffCount D D h = #(D.filter (fun b ↦ b + h ∈ D)) := by
  rw [addDiffCount_eq_card_filter_sub]
  refine Finset.card_bij (fun p _ ↦ p.2) ?_ ?_ ?_
  · rintro ⟨a', b'⟩ hp'
    rw [Finset.mem_filter, Finset.mem_product] at hp'
    rw [Finset.mem_filter, ← eq_add_of_sub_eq' hp'.2]; exact ⟨hp'.1.2, hp'.1.1⟩
  · rintro ⟨a₁, b₁⟩ hp₁ ⟨a₂, b₂⟩ hp₂ (rfl : b₁ = b₂)
    rw [Finset.mem_filter] at hp₁ hp₂
    exact Prod.ext (by rw [eq_add_of_sub_eq' hp₁.2, eq_add_of_sub_eq' hp₂.2]) rfl
  · intro b hb; rw [Finset.mem_filter] at hb
    exact ⟨(b + h, b), Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hb.2, hb.1⟩, add_sub_cancel_left b h⟩, rfl⟩

end DiffCountBounds

section ZModCyclotomic

private lemma pow_mod_eq_pow {M : Type*} [Monoid M] {u : M} {v : ℕ} (hv : u ^ v = 1) (n : ℕ) :
    u ^ (n % v) = u ^ n := by
  conv_rhs => rw [← Nat.div_add_mod n v, pow_add, pow_mul, hv, one_pow, one_mul]

private lemma sum_range_pow_eq_ite {K : Type*} [CommRing K] [IsDomain K] [DecidableEq K] {N : ℕ}
    {ω : K} (hω : ω ^ N = 1) :
    ∑ j ∈ Finset.range N, ω ^ j = if ω = 1 then (N : K) else 0 := by
  classical
  split_ifs with h1
  · simp [h1]
  · have hshift : (∑ j ∈ Finset.range N, ω * ω ^ j) + 1 =
        (∑ j ∈ Finset.range N, ω ^ j) + ω ^ N := by
      have hl := Finset.sum_range_succ (fun j ↦ ω ^ j) N
      have hr := Finset.sum_range_succ' (fun j ↦ ω ^ j) N
      simp only [pow_zero, pow_succ'] at hl hr
      exact hr.symm.trans hl
    have hmul : (ω - 1) * ∑ j ∈ Finset.range N, ω ^ j = 0 := by
      rw [sub_mul, one_mul, Finset.mul_sum]; linear_combination hshift + hω
    exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr h1)

private lemma isCyclotomicExtension_cyclotomicField (v : ℕ) [NeZero v] :
    IsCyclotomicExtension {v} ℚ (CyclotomicField v ℚ) :=
  CyclotomicField.isCyclotomicExtension v ℚ

private noncomputable def zetaUnit (v : ℕ) [NeZero v] : (CyclotomicField v ℚ)ˣ :=
  let _ := isCyclotomicExtension_cyclotomicField v
  ((IsCyclotomicExtension.zeta_spec v ℚ (CyclotomicField v ℚ)).isUnit (NeZero.ne v)).unit

private lemma zetaUnit_isPrimitiveRoot (v : ℕ) [NeZero v] :
    IsPrimitiveRoot (zetaUnit v) v := by
  have := isCyclotomicExtension_cyclotomicField v
  exact (IsCyclotomicExtension.zeta_spec v ℚ (CyclotomicField v ℚ)).isUnit_unit (NeZero.ne v)

private lemma zetaUnit_pow_eq_one (v : ℕ) [NeZero v] : zetaUnit v ^ v = 1 :=
  (zetaUnit_isPrimitiveRoot v).pow_eq_one

private noncomputable def zmodChar {v : ℕ} [NeZero v] (c : ZMod v) :
    Multiplicative (ZMod v) →* (CyclotomicField v ℚ)ˣ where
  toFun x := zetaUnit v ^ (c * Multiplicative.toAdd x).val
  map_one' := by simp
  map_mul' x y := by
    change zetaUnit v ^ (c * (Multiplicative.toAdd x + Multiplicative.toAdd y)).val =
      zetaUnit v ^ (c * Multiplicative.toAdd x).val *
        zetaUnit v ^ (c * Multiplicative.toAdd y).val
    rw [mul_add, ZMod.val_add, ← pow_add]
    exact pow_mod_eq_pow (zetaUnit_pow_eq_one v) _

private lemma zmodChar_zero {v : ℕ} [NeZero v] : zmodChar (0 : ZMod v) = 1 := by
  ext x; simp [zmodChar]

private lemma zmodChar_ne_one {v : ℕ} [NeZero v] {c : ZMod v} (hc : c ≠ 0) : zmodChar c ≠ 1 := by
  intro h
  have h1 := congrArg (fun φ : Multiplicative (ZMod v) →* (CyclotomicField v ℚ)ˣ ↦
    φ (Multiplicative.ofAdd 1)) h
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_one,
    MonoidHom.one_apply] at h1
  exact (zetaUnit_isPrimitiveRoot v).pow_ne_one_of_pos_of_lt
    (by rwa [ne_eq, ZMod.val_eq_zero]) (ZMod.val_lt c) h1

private lemma zmodChar_add {v : ℕ} [NeZero v] (c₁ c₂ : ZMod v) (x : Multiplicative (ZMod v)) :
    zmodChar (c₁ + c₂) x = zmodChar c₁ x * zmodChar c₂ x := by
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, add_mul, ZMod.val_add, ← pow_add]
  exact pow_mod_eq_pow (zetaUnit_pow_eq_one v) _

private lemma zmodChar_nsmul_left {v : ℕ} [NeZero v] (t : ℕ) (c x : ZMod v) :
    zmodChar (t • c) (Multiplicative.ofAdd x) = zmodChar c (Multiplicative.ofAdd (t • x)) := by
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, nsmul_eq_mul]
  congr 2; ring

private lemma zmodChar_comm {v : ℕ} [NeZero v] (c x : ZMod v) :
    zmodChar c (Multiplicative.ofAdd x) = zmodChar x (Multiplicative.ofAdd c) := by
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, mul_comm c x]

private lemma zmodChar_pow_eq_zmodChar_nsmul {v : ℕ} [NeZero v] (c x : ZMod v) (t : ℕ) :
    (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) ^ t =
      (zmodChar c (Multiplicative.ofAdd (t • x)) : CyclotomicField v ℚ) := by
  rw [← Units.val_pow_eq_pow_val]; congr 1
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd, nsmul_eq_mul, ← pow_mul]
  have hmod : (c * x).val * t ≡ (c * ((t : ZMod v) * x)).val [MOD v] := by
    rw [← ZMod.natCast_eq_natCast_iff, Nat.cast_mul, ZMod.natCast_zmod_val,
      ZMod.natCast_zmod_val]; ring
  conv_lhs => rw [← pow_mod_eq_pow (zetaUnit_pow_eq_one v) ((c * x).val * t)]
  conv_rhs => rw [← pow_mod_eq_pow (zetaUnit_pow_eq_one v) ((c * ((t : ZMod v) * x)).val)]
  rw [hmod]

private lemma zmodChar_pow_card_eq_one {v : ℕ} [NeZero v] (c : ZMod v)
    (x : Multiplicative (ZMod v)) : (zmodChar c x : CyclotomicField v ℚ) ^ v = 1 := by
  rw [← Units.val_pow_eq_pow_val]; simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, ← pow_mul]
  rw [mul_comm, pow_mul, zetaUnit_pow_eq_one, one_pow, Units.val_one]

private lemma zmodChar_eq_one_iff {v : ℕ} [NeZero v] (c x : ZMod v) :
    (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) = 1 ↔ c * x = 0 := by
  rw [← Units.val_one, Units.val_inj]
  simp only [zmodChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd]
  constructor
  · intro h
    exact (ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt
      ((zetaUnit_isPrimitiveRoot v).dvd_of_pow_eq_one _ h) (ZMod.val_lt _))
  · intro h; rw [h, ZMod.val_zero, pow_zero]

private lemma sum_zmodChar_eq_ite {v : ℕ} [NeZero v] (x : ZMod v) :
    ∑ c : ZMod v, (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) =
      if x = 0 then (v : CyclotomicField v ℚ) else 0 := by
  split_ifs with hx
  · subst hx; simp [zmodChar, ZMod.card]
  · have hne : (zmodChar (1 : ZMod v) (Multiplicative.ofAdd x) : CyclotomicField v ℚ) ≠ 1 := by
      rw [ne_eq, zmodChar_eq_one_iff, one_mul]; exact hx
    have hmul : (zmodChar (1 : ZMod v) (Multiplicative.ofAdd x) : CyclotomicField v ℚ) *
        ∑ c : ZMod v, (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) =
        ∑ c : ZMod v, (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.addLeft (1 : ZMod v)) _ _ fun c ↦ by
        dsimp; rw [zmodChar_add, Units.val_mul]
    have hsub : ((zmodChar (1 : ZMod v) (Multiplicative.ofAdd x) : CyclotomicField v ℚ) - 1) *
        ∑ c : ZMod v, (zmodChar c (Multiplicative.ofAdd x) : CyclotomicField v ℚ) = 0 := by
      rw [sub_mul, one_mul, hmul, sub_self]
    exact (mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hne)

private lemma exists_int_sum_zmodChar_of_image_nsmul {v : ℕ} [NeZero v] {S : Finset (ZMod v)}
    (hS : ∀ t : ℕ, Nat.Coprime t v → S.image (t • ·) = S) (y : ZMod v) :
    ∃ z : ℤ, ∑ x ∈ S, (zmodChar y (Multiplicative.ofAdd x) : CyclotomicField v ℚ) =
      (z : CyclotomicField v ℚ) := by
  classical
  let K := CyclotomicField v ℚ
  have : IsCyclotomicExtension {v} ℚ K := isCyclotomicExtension_cyclotomicField v
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {v} ℚ K
  have : FiniteDimensional ℚ K := IsCyclotomicExtension.finiteDimensional {v} ℚ K
  let α : K := ∑ x ∈ S, (zmodChar y (Multiplicative.ofAdd x) : K)
  have hirr := Polynomial.cyclotomic.irreducible_rat (n := v) (NeZero.pos v)
  have hfix : α ∈ IntermediateField.fixedField (F := ℚ) (E := K) ⊤ := by
    rw [IntermediateField.mem_fixedField_iff]; intro σ _
    let u : (ZMod v)ˣ := IsCyclotomicExtension.autEquivPow K hirr σ
    let t : ℕ := (u : ZMod v).val
    have ht : Nat.Coprime t v := ZMod.val_coe_unit_coprime u
    have hbij := (AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).injective
    calc
      σ α = ∑ x ∈ S, σ (zmodChar y (Multiplicative.ofAdd x) : K) := map_sum σ _ S
      _ = ∑ x ∈ S, (zmodChar y (Multiplicative.ofAdd (t • x)) : K) :=
          Finset.sum_congr rfl fun x _ ↦ by
            rw [IsCyclotomicExtension.autEquivPow_apply_of_pow_eq_one K hirr σ
              (zmodChar_pow_card_eq_one y (Multiplicative.ofAdd x)), zmodChar_pow_eq_zmodChar_nsmul]
      _ = ∑ x ∈ S.image (t • ·), (zmodChar y (Multiplicative.ofAdd x) : K) :=
          (Finset.sum_image (f := fun x ↦ (zmodChar y (Multiplicative.ofAdd x) : K))
            (fun _ _ _ _ h ↦ hbij h)).symm
      _ = α := by rw [hS t ht]
  rw [IsGalois.fixedField_top, IntermediateField.mem_bot] at hfix
  rcases hfix with ⟨q, hq⟩
  have hint_q : IsIntegral ℤ q := by
    rw [← isIntegral_algebraMap_iff (A := ℚ) (B := K), hq]
    exact IsIntegral.sum _ fun x _ ↦ IsIntegral.of_pow (NeZero.pos v)
      (by rw [zmodChar_pow_card_eq_one]; exact isIntegral_one)
  rcases IsIntegrallyClosed.algebraMap_eq_of_integral (R := ℤ) (K := ℚ) hint_q with ⟨z, hz⟩
  exact ⟨z, by change α = (z : K); rw [← hq, ← hz]; simp⟩

private lemma mulCharSum_zmodChar_nsmul {v : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D) {t : ℕ} (ht : Nat.Coprime t v)
    (c : ZMod v) :
    mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar (t • c)) =
      mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar c) := by
  have hbij := (AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).injective
  simp only [mulCharSum_def, Finset.sum_map, Equiv.coe_toEmbedding]
  have h1 : ∑ d ∈ D, (zmodChar (t • c) (Multiplicative.ofAdd d) : CyclotomicField v ℚ) =
      ∑ d ∈ D, (zmodChar c (Multiplicative.ofAdd (t • d)) : CyclotomicField v ℚ) :=
    Finset.sum_congr rfl fun d _ ↦ by rw [zmodChar_nsmul_left]
  have hsum_img : ∑ d ∈ D.image (t • ·),
      (zmodChar c (Multiplicative.ofAdd d) : CyclotomicField v ℚ) =
      ∑ d ∈ D, (zmodChar c (Multiplicative.ofAdd (t • d)) : CyclotomicField v ℚ) :=
    Finset.sum_image (f := fun d ↦ (zmodChar c (Multiplicative.ofAdd d) : CyclotomicField v ℚ))
      (fun _ _ _ _ h ↦ hbij h)
  rw [h1, ← hsum_img, hD t ht]

private lemma coprime_of_modEq {a b m : ℕ} (hab : a ≡ b [MOD m]) (hb : Nat.Coprime b m) :
    Nat.Coprime a m :=
  Nat.coprime_of_dvd fun _ hk hka hkm ↦ hk.not_dvd_one <|
    hb ▸ Nat.dvd_gcd ((Nat.dvd_mod_iff hkm).mp (hab ▸ (Nat.dvd_mod_iff hkm).mpr hka)) hkm

private lemma chineseRemainder_coprime_one {m w a : ℕ} (hcop : Nat.Coprime m w)
    (ha : Nat.Coprime a m) :
    ∃ u : ℕ, u ≡ a [MOD m] ∧ u ≡ 1 [MOD w] ∧ Nat.Coprime u (m * w) := by
  obtain ⟨u, hum, huw⟩ := Nat.chineseRemainder hcop a 1
  exact ⟨u, hum, huw,
    Nat.Coprime.mul_right (coprime_of_modEq hum ha) (coprime_of_modEq huw (Nat.coprime_one_left w))⟩

private lemma dvd_val_nsmul_iff {v m t : ℕ} (hm : m ∣ v) (ht : Nat.Coprime t v) (x : ZMod v) :
    m ∣ (t • x).val ↔ m ∣ x.val := by
  rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod, Nat.dvd_mod_iff hm]
  exact (ht.coprime_dvd_right hm).symm.dvd_mul_left

private lemma mul_cast_eq_zero_iff_dvd {v m : ℕ} [NeZero v] (hm : m ∣ v) (x : ZMod v) :
    ((v / m : ℕ) : ZMod v) * x = 0 ↔ m ∣ x.val := by
  have hmul : ((v / m : ℕ) : ZMod v) * x = (((v / m) * x.val : ℕ) : ZMod v) := by simp
  rw [hmul, ZMod.natCast_eq_zero_iff]
  have hv_pos : 0 < v := NeZero.pos v
  have hqm_pos : 0 < v / m :=
    Nat.div_pos (Nat.le_of_dvd hv_pos hm) (Nat.pos_of_dvd_of_pos hm hv_pos)
  have hdvd_eq : (v ∣ v / m * x.val) ↔ (m * (v / m) ∣ v / m * x.val) := by
    rw [Nat.mul_div_cancel' hm]
  rw [hdvd_eq, mul_comm m (v / m)]; exact mul_dvd_mul_iff_left hqm_pos.ne'

private lemma sum_range_zmodChar_add_nsmul {v N : ℕ} [NeZero v] (hN : N ∣ v) (c d : ZMod v) :
    ∑ j ∈ Finset.range N,
      (zmodChar (c + j • ((v / N : ℕ) : ZMod v)) (Multiplicative.ofAdd d) :
        CyclotomicField v ℚ) =
      if N ∣ d.val then (N : CyclotomicField v ℚ) *
        (zmodChar c (Multiplicative.ofAdd d) : CyclotomicField v ℚ) else 0 := by
  let step : ZMod v := ((v / N : ℕ) : ZMod v)
  have hstep : N • step = 0 := by
    dsimp [step]; rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hN, ZMod.natCast_self]
  have hpow1 : (zmodChar step (Multiplicative.ofAdd d) : CyclotomicField v ℚ) ^ N = 1 := by
    rw [zmodChar_pow_eq_zmodChar_nsmul, ← zmodChar_nsmul_left, hstep, zmodChar_zero,
      MonoidHom.one_apply, Units.val_one]
  have hfac : ∀ j : ℕ, (zmodChar (c + j • step) (Multiplicative.ofAdd d) : CyclotomicField v ℚ) =
      (zmodChar c (Multiplicative.ofAdd d) : CyclotomicField v ℚ) *
        (zmodChar step (Multiplicative.ofAdd d) : CyclotomicField v ℚ) ^ j := fun j ↦ by
    rw [zmodChar_add, Units.val_mul, zmodChar_pow_eq_zmodChar_nsmul, ← zmodChar_nsmul_left]
  have hiff : (zmodChar step (Multiplicative.ofAdd d) : CyclotomicField v ℚ) = 1 ↔ N ∣ d.val := by
    rw [zmodChar_eq_one_iff]; exact mul_cast_eq_zero_iff_dvd hN d
  change ∑ j ∈ Finset.range N,
    (zmodChar (c + j • step) (Multiplicative.ofAdd d) : CyclotomicField v ℚ) = _
  by_cases hNd : N ∣ d.val
  · simp_rw [hfac, hiff.mpr hNd, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      mul_one]
    simp [hNd]
  · have hne : (zmodChar step (Multiplicative.ofAdd d) : CyclotomicField v ℚ) ≠ 1 := mt hiff.mp hNd
    have hsum0 : ∑ j ∈ Finset.range N,
        (zmodChar step (Multiplicative.ofAdd d) : CyclotomicField v ℚ) ^ j = 0 := by
      classical
      rw [sum_range_pow_eq_ite hpow1]
      simp [hne]
    simp_rw [hfac, ← Finset.mul_sum, hsum0, mul_zero]
    simp [hNd]

private lemma dvd_of_eq_dvd {a b n : ℕ} (h : a = b) (hb : b ∣ n) : a ∣ n := h ▸ hb

private lemma modEq_of_modEq_mul {a b m w v : ℕ} (hv : v = m * w) (hcop : Nat.Coprime m w)
    (hm : a ≡ b [MOD m]) (hw : a ≡ b [MOD w]) : a ≡ b [MOD v] :=
  hv ▸ (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm, hw⟩

private lemma not_dvd_add_one_val {v p : ℕ} [NeZero v] (hp : p.Prime) (hpv : p ∣ v)
    (hv1 : 1 < v) {x : ZMod v} (hx : p ∣ x.val) : ¬ p ∣ (x + 1).val := by
  intro h
  have h1val : (1 : ZMod v).val = 1 := ZMod.val_one'' hv1.ne'
  rw [ZMod.val_add, h1val, Nat.dvd_mod_iff hpv] at h
  exact hp.not_dvd_one ((Nat.dvd_add_right hx).mp h)

end ZModCyclotomic

section TypeIICyclicProof

private lemma telescoping_int_identity (n : ℕ) (p : ℤ) (A : ℕ → ℤ) :
    A n + ∑ t ∈ Finset.range n, p ^ (n - 1 - t) * (p - 1) * A t =
      p ^ n * A 0 + ∑ t ∈ Finset.range n, p ^ (n - 1 - t) * (A (t + 1) - A t) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hsplit_lhs : ∑ t ∈ Finset.range (n + 1), p ^ (n - t) * (p - 1) * A t =
        (∑ t ∈ Finset.range n, p * (p ^ (n - 1 - t) * (p - 1) * A t)) + (p - 1) * A n := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      refine congrArg (· + (p - 1) * A n) (Finset.sum_congr rfl fun t ht ↦ ?_)
      rw [show n - t = (n - 1 - t) + 1 by have := Finset.mem_range.mp ht; omega, pow_succ']; ring
    have hsplit_rhs : ∑ t ∈ Finset.range (n + 1), p ^ (n - t) * (A (t + 1) - A t) =
        (∑ t ∈ Finset.range n, p * (p ^ (n - 1 - t) * (A (t + 1) - A t))) + (A (n + 1) - A n) := by
      rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul]
      refine congrArg (· + (A (n + 1) - A n)) (Finset.sum_congr rfl fun t ht ↦ ?_)
      rw [show n - t = (n - 1 - t) + 1 by have := Finset.mem_range.mp ht; omega, pow_succ']; ring
    simp only [Nat.add_sub_cancel] at hsplit_lhs hsplit_rhs ⊢
    rw [hsplit_lhs, hsplit_rhs, ← Finset.mul_sum, ← Finset.mul_sum, pow_succ']
    linear_combination congrArg (p * ·) ih

private lemma card_filter_not_dvd_range_pow {p m : ℕ} (hp : p.Prime) (hm : 0 < m) :
    #((Finset.range (p ^ m)).filter (fun q ↦ ¬ p ∣ q)) = p ^ (m - 1) * (p - 1) := by
  classical
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.range (p ^ m))
    (p := fun q ↦ p ∣ q)
  have hdvd : (Finset.range (p ^ m)).filter (fun q ↦ p ∣ q) =
      (Finset.range (p ^ (m - 1))).image (p * ·) := by
    ext q; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨hq, i, rfl⟩
      have hmul : p * i < p * p ^ (m - 1) := by
        simpa [← pow_succ', Nat.sub_add_cancel hm] using hq
      exact ⟨i, Nat.lt_of_mul_lt_mul_left hmul, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact ⟨(Nat.mul_lt_mul_left hp.pos).mpr hi |>.trans_eq
        (by rw [← pow_succ', Nat.sub_add_cancel hm]), i, rfl⟩
  have hcard_dvd : #((Finset.range (p ^ m)).filter (fun q ↦ p ∣ q)) = p ^ (m - 1) := by
    rw [hdvd, Finset.card_image_of_injective _ (mul_right_injective₀ hp.ne_zero),
      Finset.card_range]
  rw [hcard_dvd, Finset.card_range] at hsplit
  have hsub : #((Finset.range (p ^ m)).filter (fun q ↦ ¬ p ∣ q)) = p ^ m - p ^ (m - 1) := by omega
  have hpow : p ^ m = p ^ (m - 1) * p := by conv_lhs => rw [← Nat.sub_add_cancel hm, pow_succ]
  rw [hsub, hpow, Nat.mul_sub_left_distrib, mul_one]

private lemma exists_roots_and_dvd_of_isTypeIIPDS {v k l m : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsTypeIIPDS v k l m) (hm0 : 0 < m) (hmk : m < k)
    (hkv : k < v - 1) :
    ∃ r r' : ℤ, ∃ s : ℕ, (s : ℤ) = r - r' ∧ 0 < s ∧ s < v ∧ s ∣ v ∧
      ∀ c : ZMod v, c ≠ 0 →
        mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar c) =
          (r : CyclotomicField v ℚ) ∨
        mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar c) =
          (r' : CyclotomicField v ℚ) := by
  classical
  let K := CyclotomicField v ℚ
  let D_mul := D.map Multiplicative.ofAdd.toEmbedding
  have hD_mul : D_mul.IsTypeIIMulPDS v k l m := isTypeIIMulPDS_map_ofAdd_iff.mpr hD
  have hk_pos : 0 < k := by omega
  have hmul_inv : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D := fun t ht ↦
    PaperLib.Finset.IsTypeIIPDS.image_nsmul_eq_self hD (by rwa [ZMod.card v])
  rcases hD.2 with ⟨δ, hδ⟩
  set d : ℤ := (δ.natAbs : ℤ)
  have hd_nn : 0 ≤ d := Int.natCast_nonneg _
  have hd_sq : d * d = pdsDiscriminant k l m := by
    dsimp [d]; rw [← Int.natCast_mul, Int.natAbs_mul_self, ← hδ]
  have hd_pos : 0 < d := by
    have hΔ : 0 < pdsDiscriminant k l m := by
      rw [pdsDiscriminant_def]
      have h1 : (0 : ℤ) ≤ ((l : ℤ) - m) ^ 2 := sq_nonneg _
      have h2 : (0 : ℤ) < (k : ℤ) - m := by omega
      linarith
    nlinarith
  have hpar : Even ((l : ℤ) - m + d) ∧ Even ((l : ℤ) - m - d) := by
    have hmod : d * d = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := by
      rw [← pdsDiscriminant_def, hd_sq]
    have h2 : (2 : ℤ) ∣ (d - ((l : ℤ) - m)) * (d + ((l : ℤ) - m)) :=
      ⟨2 * ((k : ℤ) - m), by linarith⟩
    rcases Int.prime_two.dvd_or_dvd h2 with ⟨c, hc⟩ | ⟨c, hc⟩
    · exact ⟨⟨(l : ℤ) - m + c, by linarith⟩, ⟨-c, by linarith⟩⟩
    · exact ⟨⟨c, by linarith⟩, ⟨(l : ℤ) - m - c, by linarith⟩⟩
  set r : ℤ := ((l : ℤ) - m + d) / 2
  set r' : ℤ := ((l : ℤ) - m - d) / 2
  have h2r : 2 * r = (l : ℤ) - m + d := by rcases hpar.1 with ⟨c, hc⟩; dsimp [r]; omega
  have h2r' : 2 * r' = (l : ℤ) - m - d := by rcases hpar.2 with ⟨c, hc⟩; dsimp [r']; omega
  have hr_mul_r' : r * r' = (m : ℤ) - k := by
    have h4 : 4 * (r * r') = 4 * ((m : ℤ) - k) := by
      have hsq' : d * d = ((l : ℤ) - m) ^ 2 + 4 * ((k : ℤ) - m) := by
        rw [← pdsDiscriminant_def, hd_sq]
      have hmul : (2 * r) * (2 * r') = ((l : ℤ) - m + d) * ((l : ℤ) - m - d) := by rw [h2r, h2r']
      linear_combination hmul - hsq'
    linarith
  have hr_pos : 0 < r := by nlinarith
  have hr'_neg : r' < 0 := by nlinarith
  set s : ℕ := (r - r').toNat
  have hs_cast : (s : ℤ) = r - r' := by dsimp [s]; omega
  have hs_pos : 0 < s := by omega
  have hs_lt_v : s < v := by
    have hprod : 0 ≤ (r - 1) * (-r' - 1) := mul_nonneg (by omega) (by omega)
    have hle : r - r' ≤ (k : ℤ) - m + 1 := by linarith
    omega
  have hchar_roots : ∀ c : ZMod v, c ≠ 0 →
      mulCharSum D_mul (zmodChar c) = (r : K) ∨
        mulCharSum D_mul (zmodChar c) = (r' : K) := by
    intro c hc
    have hsq :=
      PaperLib.Finset.IsRegularMulPDS.two_mul_charSum_sub_sq_eq hD_mul.1 (zmodChar_ne_one hc)
    have hdK : (pdsDiscriminant k l m : K) = (d : K) ^ 2 := by
      rw [← hd_sq, sq]; push_cast; rfl
    rw [hdK] at hsq
    have hfact : (2 * mulCharSum D_mul (zmodChar c) - ((l : K) - (m : K)) - (d : K)) *
        (2 * mulCharSum D_mul (zmodChar c) - ((l : K) - (m : K)) + (d : K)) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfact with hpos | hneg
    · left; refine mul_left_cancel₀ two_ne_zero ?_
      have hcast := congrArg (Int.cast (R := K)) h2r; push_cast at hcast
      linear_combination hpos - hcast
    · right; refine mul_left_cancel₀ two_ne_zero ?_
      have hcast := congrArg (Int.cast (R := K)) h2r'; push_cast at hcast
      linear_combination hneg - hcast
  let X : Finset (ZMod v) :=
    univ.filter (fun c : ZMod v ↦ c ≠ 0 ∧ mulCharSum D_mul (zmodChar c) = (r : K))
  have hX_inv : ∀ t : ℕ, Nat.Coprime t v → X.image (t • ·) = X := by
    intro t ht
    have hbij := (AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).bijective
    refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective X hbij.1).ge
    rintro y hy; rcases Finset.mem_image.mp hy with ⟨c, hc, rfl⟩
    rw [Finset.mem_filter] at hc ⊢
    refine ⟨Finset.mem_univ _, fun h0 ↦ hc.2.1 (hbij.1 (by simpa using h0)), ?_⟩
    rw [mulCharSum_zmodChar_nsmul hmul_inv ht c]; exact hc.2.2
  have hfourier : ∀ g : ZMod v, g ≠ 0 →
      ∃ z : ℤ, (if g ∈ D then (v : ℤ) else 0) = ((k : ℤ) - r') + (s : ℤ) * z := by
    intro g hg
    obtain ⟨z, hz⟩ := exists_int_sum_zmodChar_of_image_nsmul hX_inv (-g)
    refine ⟨z, ?_⟩
    have hz' : ∑ c ∈ X, (zmodChar c (Multiplicative.ofAdd (-g)) : K) = (z : K) := by
      simpa only [zmodChar_comm _ (-g)] using hz
    have hsum_erase : ∑ c ∈ (univ : Finset (ZMod v)).erase 0,
        (zmodChar c (Multiplicative.ofAdd (-g)) : K) = -1 := by
      have hall := sum_zmodChar_eq_ite (-g)
      rw [ite_eq_right_iff.mpr (fun h ↦ (neg_ne_zero.mpr hg h).elim),
        ← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : ZMod v)), zmodChar_zero] at hall
      exact eq_neg_of_add_eq_zero_right (by simpa using hall)
    have hXsub : X ⊆ (univ : Finset (ZMod v)).erase 0 := fun c hc ↦
      Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hc).2.1, Finset.mem_univ _⟩
    have hcomp_sum : ∑ c ∈ (univ : Finset (ZMod v)).erase 0 \ X,
        (zmodChar c (Multiplicative.ofAdd (-g)) : K) = -1 - (z : K) := by
      have hsp := Finset.sum_sdiff hXsub (f := fun c ↦ (zmodChar c (Multiplicative.ofAdd (-g)) : K))
      rw [hsum_erase, hz'] at hsp; linear_combination hsp
    have hinv_lhs : ∑ c : ZMod v, mulCharSum D_mul (zmodChar c) *
        (zmodChar c (Multiplicative.ofAdd (-g)) : K) = if g ∈ D then (v : K) else 0 := by
      simp_rw [mulCharSum_def, D_mul, Finset.sum_map, Equiv.coe_toEmbedding, Finset.sum_mul]
      rw [Finset.sum_comm]
      have hterm : ∀ d ∈ D, ∑ c : ZMod v, (zmodChar c (Multiplicative.ofAdd d) : K) *
            (zmodChar c (Multiplicative.ofAdd (-g)) : K) =
          if d = g then (v : K) else 0 := fun d _ ↦ by
        simp_rw [← Units.val_mul, ← map_mul, ← ofAdd_add, ← sub_eq_add_neg,
          sum_zmodChar_eq_ite, sub_eq_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
    have hinv_rhs : ∑ c : ZMod v, mulCharSum D_mul (zmodChar c) *
        (zmodChar c (Multiplicative.ofAdd (-g)) : K) =
        ((k : K) - (r' : K)) + (s : K) * (z : K) := by
      rw [← Finset.add_sum_erase univ _ (Finset.mem_univ (0 : ZMod v))]
      have h0 : mulCharSum D_mul (zmodChar (0 : ZMod v)) *
          (zmodChar (0 : ZMod v) (Multiplicative.ofAdd (-g)) : K) = (k : K) := by
        simp [zmodChar_zero, D_mul, hD.1.1.card]
      rw [h0, ← Finset.sum_sdiff hXsub]
      have hXsum : ∑ c ∈ X, mulCharSum D_mul (zmodChar c) *
          (zmodChar c (Multiplicative.ofAdd (-g)) : K) = (r : K) * (z : K) := by
        rw [Finset.sum_congr rfl fun c hc ↦ ?_, ← Finset.mul_sum, hz']
        rw [(Finset.mem_filter.mp hc).2.2]
      have hCsum : ∑ c ∈ (univ : Finset (ZMod v)).erase 0 \ X,
          mulCharSum D_mul (zmodChar c) * (zmodChar c (Multiplicative.ofAdd (-g)) : K) =
          (r' : K) * (-1 - (z : K)) := by
        rw [Finset.sum_congr rfl fun c hc ↦ ?_, ← Finset.mul_sum, hcomp_sum]
        rw [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_filter] at hc
        rw [(hchar_roots c hc.1.1).resolve_left (fun h ↦ hc.2 ⟨Finset.mem_univ _, hc.1.1, h⟩)]
      have hsK : (s : K) = (r : K) - (r' : K) := by
        rw [← Int.cast_natCast, hs_cast]; push_cast; rfl
      rw [hXsum, hCsum, hsK]; ring
    have heqK := hinv_lhs.symm.trans hinv_rhs
    apply Int.cast_injective (α := K); split_ifs at heqK ⊢ <;> simpa using heqK
  have hs_dvd_v : s ∣ v := by
    obtain ⟨g₁, hg₁⟩ := Finset.card_pos.mp (hD.1.1.card.symm ▸ hk_pos)
    have hg₁0 : g₁ ≠ 0 := fun h ↦ hD.1.zero_notMem (h ▸ hg₁)
    have hsub : D ⊆ (univ : Finset (ZMod v)).erase 0 :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hD.1.zero_notMem (h ▸ hx), Finset.mem_univ _⟩
    have hCpos : 0 < #((univ : Finset (ZMod v)).erase 0 \ D) := by
      rw [Finset.card_sdiff_of_subset hsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card v, hD.1.1.card]; omega
    obtain ⟨g₂, hg₂⟩ := Finset.card_pos.mp hCpos
    rw [Finset.mem_sdiff, Finset.mem_erase] at hg₂
    obtain ⟨z₁, hz₁⟩ := hfourier g₁ hg₁0
    obtain ⟨z₂, hz₂⟩ := hfourier g₂ hg₂.1.1
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hg₁).elim)] at hz₁
    rw [ite_eq_right_iff.mpr (fun h ↦ (hg₂.2 h).elim)] at hz₂
    exact Int.natCast_dvd_natCast.mp ⟨z₁ - z₂, by linarith⟩
  exact ⟨r, r', s, hs_cast, hs_pos, hs_lt_v, hs_dvd_v, hchar_roots⟩

private lemma cyclic_typeII_prime_pow_contradiction {v k l m p a : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsTypeIIPDS v k l m) (hm0 : 0 < m) (hmk : m < k)
    (hkv : k < v - 1) (hp : p.Prime) (ha_pos : 0 < a) (hv_pa : v = p ^ a) : False := by
  classical
  have hk_pos : 0 < k := by omega
  have hmul_inv : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D := fun t ht ↦
    PaperLib.Finset.IsTypeIIPDS.image_nsmul_eq_self hD (by rwa [ZMod.card v])
  by_cases ha1 : a = 1
  · have hv_p : v = p := by rw [hv_pa, ha1, pow_one]
    have : Fact v.Prime := ⟨hv_p ▸ hp⟩
    obtain ⟨d₀, hd₀⟩ := Finset.card_pos.mp (hD.1.1.card.symm ▸ hk_pos)
    have hd₀0 : d₀ ≠ 0 := fun h ↦ hD.1.zero_notMem (h ▸ hd₀)
    have hall_D : (univ : Finset (ZMod v)).erase 0 ⊆ D := by
      intro y hy; rw [Finset.mem_erase] at hy
      let u : ZMod v := y * d₀⁻¹
      have hu0 : u ≠ 0 := mul_ne_zero hy.1 (inv_ne_zero hd₀0)
      have hu_pos : 0 < u.val := Nat.pos_of_ne_zero (mt (ZMod.val_eq_zero u).mp hu0)
      have hu_lt : u.val < p := hv_p ▸ ZMod.val_lt u
      have hcop_up : Nat.Coprime u.val p :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hu_pos hu_lt)).symm
      have hcop_u : Nat.Coprime u.val v := hv_p ▸ hcop_up
      have heq_y : u.val • d₀ = y := by
        rw [nsmul_eq_mul, ZMod.natCast_zmod_val]; dsimp [u]
        rw [mul_assoc, inv_mul_cancel₀ hd₀0, mul_one]
      rw [← heq_y, ← hmul_inv u.val hcop_u]; exact Finset.mem_image_of_mem _ hd₀
    have hle := Finset.card_le_card hall_D
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card v,
      hD.1.1.card] at hle
    omega
  · let h : ZMod v := ((p ^ (a - 1) : ℕ) : ZMod v)
    have hh0 : h ≠ 0 := by
      intro h0
      have hh_lt : p ^ (a - 1) < v := hv_pa ▸ Nat.pow_lt_pow_right hp.one_lt (by omega : a - 1 < a)
      have hval0 := congrArg ZMod.val h0
      rw [ZMod.val_natCast_of_lt hh_lt, ZMod.val_zero] at hval0
      exact (pow_pos hp.pos (a - 1)).ne' hval0
    have hph0 : p • h = 0 := by
      dsimp [h]; rw [nsmul_eq_mul, ← Nat.cast_mul, ← pow_succ',
        Nat.sub_add_cancel ha_pos, ← hv_pa, ZMod.natCast_self]
    have hstep_not_dvd : ∀ x : ZMod v, ¬ p ^ (a - 1) ∣ x.val →
        ∃ t : ℕ, Nat.Coprime t v ∧ t • x = x + h := by
      intro x hx
      have hx0 : x.val ≠ 0 := fun h0 ↦ hx (h0 ▸ dvd_zero _)
      let b : ℕ := x.val.factorization p
      have hpb_dvd : p ^ b ∣ x.val := Nat.ordProj_dvd x.val p
      let u : ℕ := x.val / p ^ b
      have hx_eq : x.val = p ^ b * u := (Nat.mul_div_cancel' hpb_dvd).symm
      have hnot_pu : ¬ p ∣ u := by
        intro hpu
        have hpb1 : p ^ (b + 1) ∣ p ^ b * u := by
          rw [pow_succ]; exact Nat.mul_dvd_mul_left (p ^ b) hpu
        rw [← hx_eq] at hpb1
        exact Nat.pow_succ_factorization_not_dvd hx0 hp hpb1
      have hb_lt : b < a - 1 := by
        by_contra hle; push Not at hle
        exact hx (dvd_trans (Nat.pow_dvd_pow p hle) hpb_dvd)
      have hcop_uv : Nat.Coprime u v :=
        hv_pa ▸ (hp.coprime_iff_not_dvd.mpr hnot_pu).symm.pow_right a
      let u' : ℕ := ((u : ZMod v)⁻¹).val
      have hu'_mul : (u' : ZMod v) * (u : ZMod v) = 1 := by
        dsimp [u']; rw [ZMod.natCast_zmod_val]
        exact ZMod.inv_mul_of_unit (u : ZMod v) ((ZMod.isUnit_iff_coprime u v).mpr hcop_uv)
      let t : ℕ := 1 + p ^ (a - 1 - b) * u'
      have hcop_tv : Nat.Coprime t v := hv_pa ▸ Nat.Coprime.pow_right a
        (hp.coprime_iff_not_dvd.mpr fun hpt ↦ hp.not_dvd_one ((Nat.dvd_add_left
          (dvd_mul_of_dvd_left (dvd_pow_self p (by omega : a - 1 - b ≠ 0)) u')).mp hpt)).symm
      refine ⟨t, hcop_tv, ?_⟩
      have hxZ : x = ((p ^ b : ℕ) : ZMod v) * (u : ZMod v) := by
        conv_lhs => rw [← ZMod.natCast_zmod_val x, hx_eq, Nat.cast_mul]
      have hpowp : ((p : ZMod v) ^ (a - 1 - b)) * ((p ^ b : ℕ) : ZMod v) = h := by
        dsimp [h]; push_cast; rw [← pow_add, show a - 1 - b + b = a - 1 by omega]
      rw [nsmul_eq_mul]; dsimp [t]; push_cast; rw [add_mul, one_mul]
      congr 1
      calc
        ((p : ZMod v) ^ (a - 1 - b) * (u' : ZMod v)) * x
          = ((p : ZMod v) ^ (a - 1 - b) * (u' : ZMod v)) *
              (((p ^ b : ℕ) : ZMod v) * (u : ZMod v)) := by rw [hxZ]
        _ = ((p : ZMod v) ^ (a - 1 - b) * ((p ^ b : ℕ) : ZMod v)) *
              ((u' : ZMod v) * (u : ZMod v)) := by ring
        _ = h := by rw [hpowp, hu'_mul, mul_one]
    have hq_form : ∀ b : ZMod v, b ≠ 0 → p ^ (a - 1) ∣ b.val →
        ∃ q : ℕ, 0 < q ∧ q < p ∧ b = q • h := by
      rintro b hb0 ⟨q, hq⟩
      have hq0 : 0 < q := by
        by_contra h0; simp only [not_lt, Nat.le_zero] at h0
        rw [h0, mul_zero, ZMod.val_eq_zero] at hq; exact hb0 hq
      have hqp : q < p := Nat.lt_of_mul_lt_mul_left <| by
        rw [← hq, ← pow_succ, Nat.sub_add_cancel ha_pos, ← hv_pa]; exact ZMod.val_lt b
      exact ⟨q, hq0, hqp, by
        rw [← ZMod.natCast_zmod_val b, hq, Nat.cast_mul, nsmul_eq_mul, mul_comm]⟩
    by_cases hhD : h ∈ D
    · have hp2 : 2 ≤ p := hp.two_le
      have hq_mem : ∀ q : ℕ, 0 < q → q < p → q • h ∈ D := fun q hq0 hqp ↦ by
        have hcop : Nat.Coprime q v := hv_pa ▸
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq0 hqp)).symm.pow_right a
        rw [← hmul_inv q hcop]; exact Finset.mem_image_of_mem _ hhD
      have hpm1_mem : (p - 1) • h ∈ D := hq_mem (p - 1) (by omega) (by omega)
      have hfilter_eq : D.filter (fun b ↦ b + h ∈ D) = D.erase ((p - 1) • h) := by
        ext b; simp only [Finset.mem_filter, Finset.mem_erase]
        constructor
        · rintro ⟨hbD, hbhD⟩
          refine ⟨fun hbeq ↦ ?_, hbD⟩
          have h0 : (p - 1) • h + h = 0 := by
            have := congrArg (·) (show (p - 1) • h + 1 • h = p • h by
              rw [← add_nsmul, Nat.sub_add_cancel hp.pos])
            simpa [one_nsmul, hph0] using this
          exact hD.1.zero_notMem (h0 ▸ hbeq ▸ hbhD)
        · rintro ⟨hbne, hbD⟩; refine ⟨hbD, ?_⟩
          by_cases hdiv : p ^ (a - 1) ∣ b.val
          · obtain ⟨q, hq0, hqp, hbq⟩ := hq_form b (fun h0 ↦ hD.1.zero_notMem (h0 ▸ hbD)) hdiv
            have hqne : q ≠ p - 1 := fun hq1 ↦ hbne (by rw [hbq, hq1])
            rw [hbq, show q • h + h = (q + 1) • h by rw [add_nsmul, one_nsmul]]
            exact hq_mem (q + 1) (by omega) (by omega)
          · obtain ⟨t, hcop, hteq⟩ := hstep_not_dvd b hdiv
            rw [← hteq, ← hmul_inv t hcop]; exact Finset.mem_image_of_mem _ hbD
      have hl_eq : l = k - 1 := by
        have hl' := (hD.1.1.addDiffCount_eq_of_mem hh0 hhD).symm
        rwa [addDiffCount_eq_card_filter_add, hfilter_eq, Finset.card_erase_of_mem hpm1_mem,
          hD.1.1.card] at hl'
      have hcnt : k * (k - 1) + k * m = k * l + (v - 1) * m := hD.1.counting_add_eq
      rw [hl_eq] at hcnt
      have hmul : k * m = (v - 1) * m := by omega
      have hlt_mul : k * m < (v - 1) * m := (Nat.mul_lt_mul_right hm0).mpr hkv
      omega
    · have hadd_mem : ∀ b ∈ D, b + h ∈ D := by
        intro b hbD
        by_cases hdiv : p ^ (a - 1) ∣ b.val
        · obtain ⟨q, hq0, hqp, hbq⟩ := hq_form b (fun h0 ↦ hD.1.zero_notMem (h0 ▸ hbD)) hdiv
          have hcop : Nat.Coprime q v := hv_pa ▸
            (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hq0 hqp)).symm.pow_right a
          have hmem : q • h ∈ D.image (q • ·) := by rw [hmul_inv q hcop, ← hbq]; exact hbD
          rcases Finset.mem_image.mp hmem with ⟨x, hxD, hxq⟩
          exact absurd (((AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).injective hxq) ▸ hxD) hhD
        · obtain ⟨t, hcop, hteq⟩ := hstep_not_dvd b hdiv
          rw [← hteq, ← hmul_inv t hcop]; exact Finset.mem_image_of_mem _ hbD
      have hdiff_h : addDiffCount D D h = k := by
        rw [addDiffCount_eq_card_filter_add, Finset.filter_eq_self.mpr hadd_mem, hD.1.1.card]
      have hm_eq : m = k := by
        rw [← hdiff_h]; exact (hD.1.1.addDiffCount_eq_of_notMem hh0 hhD).symm
      omega

private lemma cyclic_typeII_composite_step_const {v k l m p e a w s : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsTypeIIPDS v k l m) {r r' : ℤ}
    (hs_cast : (s : ℤ) = r - r') (hp : p.Prime) (ha_pos : 0 < a) (hea : e < a)
    (hv_eq : v = p ^ a * w) (hnot_pw : ¬ p ∣ w) (hcop_paw : Nat.Coprime (p ^ a) w)
    (hpe_dvd_s : p ^ e ∣ s) (hpe1_not_dvd_s : ¬ p ^ (e + 1) ∣ s)
    (chiVal : ZMod v → ℤ)
    (hchiVal_cast : ∀ c : ZMod v, (chiVal c : CyclotomicField v ℚ) =
      mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar c))
    (hchiVal_mem : ∀ c : ZMod v, c ≠ 0 → chiVal c = r ∨ chiVal c = r')
    (hchiVal_nsmul : ∀ {t : ℕ}, Nat.Coprime t v → ∀ c : ZMod v, chiVal (t • c) = chiVal c) :
    ∀ c : ZMod v, c ∉ (Finset.range p).image (· • ((v / p : ℕ) : ZMod v)) →
      ∀ j : ℕ, chiVal (c + j • ((v / p : ℕ) : ZMod v)) = chiVal c := by
  classical
  let K := CyclotomicField v ℚ
  have hmul_inv : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D := fun t ht ↦
    PaperLib.Finset.IsTypeIIPDS.image_nsmul_eq_self hD (by rwa [ZMod.card v])
  have hpa_dvd_v : p ^ a ∣ v := by rw [hv_eq]; exact dvd_mul_right _ _
  have hp_dvd_v : p ∣ v := dvd_trans (dvd_pow_self p ha_pos.ne') hpa_dvd_v
  have hpe1_dvd_v : p ^ (e + 1) ∣ v :=
    dvd_trans (Nat.pow_dvd_pow p (by omega : e + 1 ≤ a)) hpa_dvd_v
  let c_step : ZMod v := ((v / p : ℕ) : ZMod v)
  let c_phi : ZMod v := ((v / p ^ (e + 1) : ℕ) : ZMod v)
  have hpc_step : p • c_step = 0 := by
    dsimp [c_step]
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hp_dvd_v, ZMod.natCast_self]
  have hpe_cphi : (p ^ e) • c_phi = c_step := by
    dsimp [c_phi, c_step]; rw [nsmul_eq_mul, ← Nat.cast_mul]
    have hdiv : p ^ e * (v / p ^ (e + 1)) = v / p := by
      apply Nat.eq_of_mul_eq_mul_left hp.pos
      calc
        p * (p ^ e * (v / p ^ (e + 1))) = p ^ (e + 1) * (v / p ^ (e + 1)) := by
          rw [pow_succ']; ring
        _ = v := Nat.mul_div_cancel' hpe1_dvd_v
        _ = p * (v / p) := (Nat.mul_div_cancel' hp_dvd_v).symm
    rw [hdiv]
  have hpe1_cphi : (p ^ (e + 1)) • c_phi = 0 := by
    dsimp [c_phi]
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hpe1_dvd_v, ZMod.natCast_self]
  have hw_dvd_v_div_pe1 : w ∣ v / p ^ (e + 1) := by
    have hv1 : v = p ^ (e + 1) * (p ^ (a - (e + 1)) * w) := by
      rw [hv_eq, ← mul_assoc, ← pow_add, show e + 1 + (a - (e + 1)) = a by omega]
    conv_lhs at hv1 => rw [← Nat.mul_div_cancel' hpe1_dvd_v]
    rw [Nat.mul_left_cancel (pow_pos hp.pos (e + 1)) hv1]; exact dvd_mul_left w _
  have hdiv_step : v / p = p ^ (a - 1) * w := by
    apply Nat.eq_of_mul_eq_mul_left hp.pos
    calc
      p * (v / p) = v := Nat.mul_div_cancel' hp_dvd_v
      _ = p ^ a * w := hv_eq
      _ = p * (p ^ (a - 1) * w) := by rw [← mul_assoc, ← pow_succ', Nat.sub_add_cancel ha_pos]
  have hw_dvd_v_div_p : w ∣ v / p := by rw [hdiv_step]; exact dvd_mul_left w _
  have hconst_pa_dvd : ∀ c' : ZMod v, c' ≠ 0 → p ^ a ∣ c'.val →
      ∀ j : ℕ, chiVal (c' + j • c_step) = chiVal c' := by
    intro c' hc'0 hpa_c'
    have hc'_plus_ne_zero : ∀ j : ℕ, c' + j • c_phi ≠ 0 := by
      intro j hj
      have hneg : c' = -(j • c_phi) := eq_neg_of_add_eq_zero_left hj
      have hwv : w ∣ v := by rw [hv_eq]; exact dvd_mul_left w (p ^ a)
      have hw_c' : w ∣ c'.val := by
        have hw_neg : w ∣ (-(j • c_phi)).val := by
          have h0 : ((j • c_phi : ZMod v) + -(j • c_phi)).val = 0 := by
            rw [add_neg_cancel, ZMod.val_zero]
          have h0' : v ∣ (j • c_phi).val + (-(j • c_phi)).val := by
            rw [ZMod.val_add] at h0; exact Nat.dvd_of_mod_eq_zero h0
          have hw_jc : w ∣ (j • c_phi).val := by
            dsimp [c_phi]; rw [nsmul_eq_mul, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod,
              Nat.dvd_mod_iff hwv]
            exact dvd_mul_of_dvd_right (by
              rw [ZMod.val_natCast, Nat.dvd_mod_iff hwv]; exact hw_dvd_v_div_pe1) j
          exact (Nat.dvd_add_right hw_jc).mp (dvd_trans hwv h0')
        rwa [hneg]
      have hpaw_c' : p ^ a * w ∣ c'.val := hcop_paw.mul_dvd_of_dvd_of_dvd hpa_c' hw_c'
      have hv_c' : v ∣ c'.val := dvd_of_eq_dvd hv_eq hpaw_c'
      exact hc'0 ((ZMod.val_eq_zero _).mp (Nat.eq_zero_of_dvd_of_lt hv_c' (ZMod.val_lt c')))
    let D_div : Finset (ZMod v) := D.filter (fun x ↦ p ^ (e + 1) ∣ x.val)
    have hD_div_inv : ∀ t : ℕ, Nat.Coprime t v → D_div.image (t • ·) = D_div := by
      intro t ht
      have hbij := (AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).bijective
      refine Finset.eq_of_subset_of_card_le ?_ (Finset.card_image_of_injective D_div hbij.1).ge
      rintro y hy; rcases Finset.mem_image.mp hy with ⟨x, hx, rfl⟩
      rw [Finset.mem_filter] at hx ⊢
      refine ⟨?_, (dvd_val_nsmul_iff hpe1_dvd_v ht x).mpr hx.2⟩
      rw [← hmul_inv t ht]; exact Finset.mem_image_of_mem _ hx.1
    obtain ⟨z_div, hz_div⟩ := exists_int_sum_zmodChar_of_image_nsmul hD_div_inv c'
    have hT_eq_div : ∑ j ∈ Finset.range (p ^ (e + 1)), chiVal (c' + j • c_phi) =
        ((p ^ (e + 1) : ℕ) : ℤ) * z_div := by
      apply Int.cast_injective (α := K); push_cast
      simp_rw [hchiVal_cast, mulCharSum_def, Finset.sum_map, Equiv.coe_toEmbedding]
      rw [Finset.sum_comm]
      have hterm : ∀ d ∈ D, ∑ j ∈ Finset.range (p ^ (e + 1)),
          (zmodChar (c' + j • c_phi) (Multiplicative.ofAdd d) : K) =
          if p ^ (e + 1) ∣ d.val then
            ((p ^ (e + 1) : ℕ) : K) * (zmodChar c' (Multiplicative.ofAdd d) : K) else 0 :=
        fun d _ ↦ sum_range_zmodChar_add_nsmul hpe1_dvd_v c' d
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum, hz_div]
      push_cast; rfl
    let A : ℕ → ℤ := fun t ↦ chiVal (c' + (p ^ t) • c_phi)
    have hA_top : A (e + 1) = chiVal c' := by dsimp [A]; rw [hpe1_cphi, add_zero]
    have hA_step : A e = chiVal (c' + c_step) := by dsimp [A]; rw [hpe_cphi]
    have hA_mem : ∀ t : ℕ, A t = r ∨ A t = r' := fun t ↦ hchiVal_mem _ (hc'_plus_ne_zero (p ^ t))
    have hA_group : ∀ t ∈ Finset.range (e + 1), ∀ q ∈ (Finset.range (p ^ (e + 1 - t))).filter
        (fun q ↦ ¬ p ∣ q), chiVal (c' + (p ^ t * q) • c_phi) = A t := by
      intro t _ q hq
      have hcop_qpa : Nat.Coprime q (p ^ a) :=
        (hp.coprime_iff_not_dvd.mpr (Finset.mem_filter.mp hq).2).symm.pow_right a
      obtain ⟨u, hu_pa, hu_w, hcop_upaw⟩ := chineseRemainder_coprime_one hcop_paw hcop_qpa
      have hcop_uv : Nat.Coprime u v := hv_eq ▸ hcop_upaw
      have hmod_pa : u * (c'.val + p ^ t * (v / p ^ (e + 1))) ≡
          c'.val + p ^ t * q * (v / p ^ (e + 1)) [MOD p ^ a] := by
        have h1 : u * c'.val ≡ c'.val [MOD p ^ a] :=
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpa_c' u)).trans
            (Nat.modEq_zero_iff_dvd.mpr hpa_c').symm
        have h2 : u * (p ^ t * (v / p ^ (e + 1))) ≡
            p ^ t * q * (v / p ^ (e + 1)) [MOD p ^ a] := by
          simpa [mul_left_comm, mul_assoc] using hu_pa.mul_right (p ^ t * (v / p ^ (e + 1)))
        rw [mul_add]; exact h1.add h2
      have hmod_w : u * (c'.val + p ^ t * (v / p ^ (e + 1))) ≡
          c'.val + p ^ t * q * (v / p ^ (e + 1)) [MOD w] := by
        have hw1 : u * c'.val ≡ 1 * c'.val [MOD w] := hu_w.mul_right _
        rw [one_mul] at hw1; rw [mul_add]
        exact hw1.add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right
          (dvd_mul_of_dvd_right hw_dvd_v_div_pe1 _) _)).trans
            (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw_dvd_v_div_pe1 _)).symm)
      have heq_nat : u * (c'.val + p ^ t * (v / p ^ (e + 1))) ≡
          c'.val + p ^ t * q * (v / p ^ (e + 1)) [MOD v] :=
        modEq_of_modEq_mul hv_eq hcop_paw hmod_pa hmod_w
      have hu_eq : u • (c' + (p ^ t) • c_phi) = c' + (p ^ t * q) • c_phi := by
        have hcast := (ZMod.natCast_eq_natCast_iff _ _ v).mpr heq_nat
        dsimp [c_phi]; push_cast at hcast ⊢; rw [ZMod.natCast_zmod_val] at hcast
        simpa [nsmul_eq_mul, mul_add, mul_assoc, mul_left_comm] using hcast
      rw [← hu_eq, hchiVal_nsmul hcop_uv]
    let R : ℕ → Finset ℕ := fun t ↦ (Finset.range (p ^ (e + 1 - t))).filter (fun q ↦ ¬ p ∣ q)
    let B : ℕ → Finset ℕ := fun t ↦ (R t).image (p ^ t * ·)
    have hB_inj : ∀ t : ℕ, Function.Injective (fun q : ℕ ↦ p ^ t * q) :=
      fun t ↦ mul_right_injective₀ (pow_pos hp.pos t).ne'
    have hpart : (Finset.range (p ^ (e + 1))).erase 0 = (Finset.range (e + 1)).biUnion B := by
      ext j
      simp only [Finset.mem_erase, Finset.mem_range, Finset.mem_biUnion, B, R,
        Finset.mem_image, Finset.mem_filter]
      constructor
      · rintro ⟨hj0, hjlt⟩
        let t : ℕ := j.factorization p; let q : ℕ := j / p ^ t
        have hpt_dvd : p ^ t ∣ j := Nat.ordProj_dvd j p
        have hjq : j = p ^ t * q := (Nat.mul_div_cancel' hpt_dvd).symm
        have hnpq : ¬ p ∣ q := by
          intro hpq
          have hpt1 : p ^ (t + 1) ∣ p ^ t * q := by
            rw [pow_succ]; exact Nat.mul_dvd_mul_left (p ^ t) hpq
          rw [← hjq] at hpt1
          exact Nat.pow_succ_factorization_not_dvd hj0 hp hpt1
        have ht_le : t < e + 1 := by
          by_contra hle; push Not at hle
          exact absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hj0)
            (dvd_trans (Nat.pow_dvd_pow p hle) hpt_dvd)) (not_le_of_gt hjlt)
        have hq_lt : q < p ^ (e + 1 - t) := Nat.lt_of_mul_lt_mul_left <| by
          rw [← hjq, ← pow_add, show t + (e + 1 - t) = e + 1 by omega]; exact hjlt
        exact ⟨t, ht_le, q, ⟨hq_lt, hnpq⟩, hjq.symm⟩
      · rintro ⟨t, ht, q, ⟨hq_lt, hnpq⟩, rfl⟩
        refine ⟨mul_ne_zero (pow_pos hp.pos t).ne' (fun h0 ↦ hnpq (h0 ▸ dvd_zero p)), ?_⟩
        calc
          p ^ t * q < p ^ t * p ^ (e + 1 - t) :=
            (Nat.mul_lt_mul_left (pow_pos hp.pos t)).mpr hq_lt
          _ = p ^ (e + 1) := by rw [← pow_add, show t + (e + 1 - t) = e + 1 by omega]
    have hdisj : Set.PairwiseDisjoint ↑(Finset.range (e + 1)) B := by
      have hfacp : ∀ t q : ℕ, ¬ p ∣ q → (p ^ t * q).factorization p = t := fun t q hnq ↦ by
        have hq0 : q ≠ 0 := fun h0 ↦ hnq (h0 ▸ dvd_zero p)
        rw [Nat.factorization_mul (pow_pos hp.pos t).ne' hq0, FunLike.coe_add, Pi.add_apply,
          hp.factorization_pow, Finsupp.single_eq_same,
          Nat.factorization_eq_zero_of_not_dvd hnq, add_zero]
      intro t₁ _ t₂ _ hne; rw [Function.onFun, Finset.disjoint_left]
      intro j hj₁ hj₂; simp only [B, R, Finset.mem_image, Finset.mem_filter] at hj₁ hj₂
      rcases hj₁ with ⟨q₁, hq₁, rfl⟩; rcases hj₂ with ⟨q₂, hq₂, heq⟩
      exact hne ((hfacp t₁ q₁ hq₁.2).symm.trans
        ((congrArg (fun n ↦ n.factorization p) heq.symm).trans (hfacp t₂ q₂ hq₂.2)))
    have hT_eq_group : ∑ j ∈ Finset.range (p ^ (e + 1)), chiVal (c' + j • c_phi) =
        A (e + 1) + ∑ t ∈ Finset.range (e + 1),
          ((p : ℤ) ^ (e - t) * ((p : ℤ) - 1)) * A t := by
      have h0mem : 0 ∈ Finset.range (p ^ (e + 1)) := Finset.mem_range.mpr (pow_pos hp.pos _)
      rw [← Finset.add_sum_erase _ _ h0mem, zero_nsmul, add_zero, ← hA_top, hpart,
        Finset.sum_biUnion hdisj]
      congr 1; refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hte : t < e + 1 := Finset.mem_range.mp ht
      rw [Finset.sum_image (fun _ _ _ _ h ↦ hB_inj t h),
        Finset.sum_congr rfl fun q hq ↦ hA_group t ht q hq, Finset.sum_const, nsmul_eq_mul]
      change (#(R t) : ℤ) * A t = _
      rw [card_filter_not_dvd_range_pow hp (by omega : 0 < e + 1 - t),
        Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hp.pos, show e + 1 - t - 1 = e - t by omega]
      push_cast; rfl
    have htel := telescoping_int_identity (e + 1) (p : ℤ) A
    simp only [Nat.add_sub_cancel] at htel
    have hT_tel : ((p ^ (e + 1) : ℕ) : ℤ) * z_div =
        (p : ℤ) ^ (e + 1) * A 0 +
          (∑ t ∈ Finset.range e, (p : ℤ) ^ (e - t) * (A (t + 1) - A t)) +
          (A (e + 1) - A e) := by
      rw [← hT_eq_div, hT_eq_group, htel, Finset.sum_range_succ, Nat.sub_self, pow_zero, one_mul,
        add_assoc]
    have hpe1_dvd_diff : (p : ℤ) ^ (e + 1) ∣ (A (e + 1) - A e) := by
      have hsum_dvd : (p : ℤ) ^ (e + 1) ∣
          ∑ t ∈ Finset.range e, (p : ℤ) ^ (e - t) * (A (t + 1) - A t) := by
        refine Finset.dvd_sum fun t ht ↦ ?_
        have hte : t < e := Finset.mem_range.mp ht
        have hs_diff : (s : ℤ) ∣ A (t + 1) - A t := by
          rcases hA_mem (t + 1) with h1 | h1 <;> rcases hA_mem t with h2 | h2 <;> rw [h1, h2]
          · simp
          · exact ⟨1, by rw [hs_cast, mul_one]⟩
          · exact ⟨-1, by rw [hs_cast]; ring⟩
          · simp
        have hdiv_pow : (p : ℤ) ^ (e + 1) ∣ (p : ℤ) ^ (e - t) * (p : ℤ) ^ e := by
          rw [← pow_add]; exact pow_dvd_pow (p : ℤ) (by omega)
        exact dvd_trans hdiv_pow
          (mul_dvd_mul_left _ (dvd_trans (Int.natCast_dvd_natCast.mpr hpe_dvd_s) hs_diff))
      have h1 : (p : ℤ) ^ (e + 1) ∣ ((p ^ (e + 1) : ℕ) : ℤ) * z_div :=
        dvd_mul_of_dvd_left (by push_cast; exact dvd_refl _) z_div
      have heq : A (e + 1) - A e = ((p ^ (e + 1) : ℕ) : ℤ) * z_div -
          ((p : ℤ) ^ (e + 1) * A 0 +
            ∑ t ∈ Finset.range e, (p : ℤ) ^ (e - t) * (A (t + 1) - A t)) := by linarith
      rw [heq]; exact dvd_sub h1 (dvd_add (dvd_mul_right _ _) hsum_dvd)
    have hA_eq : A (e + 1) = A e := by
      rcases hA_mem (e + 1) with h1 | h1 <;> rcases hA_mem e with h2 | h2
      · rw [h1, h2]
      · exfalso; rw [h1, h2, ← hs_cast] at hpe1_dvd_diff
        exact hpe1_not_dvd_s (Int.natCast_dvd_natCast.mp hpe1_dvd_diff)
      · exfalso; rw [h1, h2] at hpe1_dvd_diff
        have hneg : r' - r = -(s : ℤ) := by omega
        rw [hneg, dvd_neg] at hpe1_dvd_diff
        exact hpe1_not_dvd_s (Int.natCast_dvd_natCast.mp hpe1_dvd_diff)
      · rw [h1, h2]
    have hstep1 : chiVal (c' + c_step) = chiVal c' := by rw [← hA_step, ← hA_top, hA_eq]
    intro j
    have hj_mod : j • c_step = (j % p) • c_step := by
      conv_lhs => rw [← Nat.div_add_mod j p, add_nsmul, mul_nsmul, hpc_step, smul_zero, zero_add]
    rw [hj_mod]
    by_cases hj0 : j % p = 0
    · rw [hj0, zero_nsmul, add_zero]
    · have hcop_jpa : Nat.Coprime (j % p) (p ^ a) :=
        (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.pos_of_ne_zero hj0)
          (Nat.mod_lt j hp.pos))).symm.pow_right a
      obtain ⟨u, hu_pa, hu_w, hcop_upaw⟩ := chineseRemainder_coprime_one hcop_paw hcop_jpa
      have hcop_uv : Nat.Coprime u v := hv_eq ▸ hcop_upaw
      have hmod_pa : u * (c'.val + v / p) ≡ c'.val + (j % p) * (v / p) [MOD p ^ a] := by
        have hc'm : u * c'.val ≡ c'.val [MOD p ^ a] :=
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hpa_c' u)).trans
            (Nat.modEq_zero_iff_dvd.mpr hpa_c').symm
        rw [mul_add]; exact hc'm.add (hu_pa.mul_right _)
      have hmod_w : u * (c'.val + v / p) ≡ c'.val + (j % p) * (v / p) [MOD w] := by
        have hw1 : u * c'.val ≡ 1 * c'.val [MOD w] := hu_w.mul_right _
        rw [one_mul] at hw1; rw [mul_add]
        exact hw1.add ((Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw_dvd_v_div_p u)).trans
          (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw_dvd_v_div_p (j % p))).symm)
      have heq_nat : u * (c'.val + v / p) ≡ c'.val + (j % p) * (v / p) [MOD v] :=
        modEq_of_modEq_mul hv_eq hcop_paw hmod_pa hmod_w
      have hu_eq : u • (c' + c_step) = c' + (j % p) • c_step := by
        have hcast := (ZMod.natCast_eq_natCast_iff _ _ v).mpr heq_nat
        dsimp [c_step]; push_cast at hcast ⊢; rw [ZMod.natCast_zmod_val] at hcast
        simpa [nsmul_eq_mul, mul_add, mul_assoc] using hcast
      rw [← hu_eq, hchiVal_nsmul hcop_uv, hstep1]
  intro c hc_not j
  by_cases hpa1_c : p ^ (a - 1) ∣ c.val
  · rcases hpa1_c with ⟨q, hq⟩
    have : Fact p.Prime := ⟨hp⟩
    have hw_ne0 : (w : ZMod p) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hnot_pw
    let j₀ : ℕ := (-(q : ZMod p) * (w : ZMod p)⁻¹).val
    let j₁ : ℕ := (p - j₀ % p) % p
    let c' : ZMod v := c + j₀ • c_step
    have hj01 : (j₀ + j₁) • c_step = 0 := by
      have hp_dvd_sum : p ∣ j₀ + j₁ := by
        have hlt : j₀ % p < p := Nat.mod_lt j₀ hp.pos
        by_cases h0 : j₀ % p = 0
        · have hj1 : j₁ = 0 := by simp [j₁, h0]
          rw [hj1, add_zero]; exact Nat.dvd_of_mod_eq_zero h0
        · have hj1 : j₁ = p - j₀ % p := Nat.mod_eq_of_lt (by omega)
          have hdiv := Nat.div_add_mod j₀ p
          exact ⟨j₀ / p + 1, by rw [Nat.mul_add, mul_one]; omega⟩
      rcases hp_dvd_sum with ⟨m', hm'⟩
      rw [hm', mul_nsmul, hpc_step, smul_zero]
    have hc_eq : c = c' + j₁ • c_step := by
      dsimp [c']; rw [add_assoc, ← add_nsmul, hj01, add_zero]
    have hc'0 : c' ≠ 0 := fun h0 ↦ hc_not (by
      rw [hc_eq, h0, zero_add]
      exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr (Nat.mod_lt _ hp.pos)))
    have hpa_c' : p ^ a ∣ c'.val := by
      have hc'eq : c' = ((c.val + j₀ * (v / p) : ℕ) : ZMod v) := by
        dsimp [c', c_step]; push_cast; rw [ZMod.natCast_zmod_val, nsmul_eq_mul]
      rw [hc'eq, ZMod.val_natCast, Nat.dvd_mod_iff hpa_dvd_v, hq, hdiv_step]
      have hsum_eq : p ^ (a - 1) * q + j₀ * (p ^ (a - 1) * w) = p ^ (a - 1) * (q + j₀ * w) := by
        ring
      have hpa_eq : p ^ a = p ^ (a - 1) * p := by
        conv_lhs => rw [← Nat.sub_add_cancel ha_pos, pow_succ]
      rw [hsum_eq, hpa_eq]; refine mul_dvd_mul_left (p ^ (a - 1)) ?_
      rw [← ZMod.natCast_eq_zero_iff]; push_cast; dsimp [j₀]
      rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hw_ne0, mul_one, add_neg_cancel]
    have hcj_eq : c + j • c_step = c' + (j + j₁) • c_step := by
      conv_lhs => rw [hc_eq]; rw [add_assoc, ← add_nsmul, add_comm j₁ j]
    rw [hcj_eq, hconst_pa_dvd c' hc'0 hpa_c', ← hconst_pa_dvd c' hc'0 hpa_c' j₁, ← hc_eq]
  · have hc0 : c.val ≠ 0 := fun h0 ↦ hpa1_c (h0 ▸ dvd_zero _)
    let b : ℕ := c.val.factorization p; have hpb_dvd : p ^ b ∣ c.val := Nat.ordProj_dvd c.val p
    let u : ℕ := c.val / p ^ b; have hc_eq : c.val = p ^ b * u := (Nat.mul_div_cancel' hpb_dvd).symm
    have hnot_pu : ¬ p ∣ u := fun hpu ↦ by
      have hpb1 : p ^ (b + 1) ∣ p ^ b * u := by
        rw [pow_succ]; exact Nat.mul_dvd_mul_left (p ^ b) hpu
      rw [← hc_eq] at hpb1; exact Nat.pow_succ_factorization_not_dvd hc0 hp hpb1
    have hb_lt : b < a - 1 := by
      by_contra hle; push Not at hle; exact hpa1_c (dvd_trans (Nat.pow_dvd_pow p hle) hpb_dvd)
    have hcop_upa : Nat.Coprime u (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr hnot_pu).symm.pow_right a
    have : NeZero (p ^ a) := ⟨(pow_pos hp.pos a).ne'⟩
    let u' : ℕ := ((u : ZMod (p ^ a))⁻¹).val
    have hu'_mul : u' * u ≡ 1 [MOD p ^ a] := by
      rw [← ZMod.natCast_eq_natCast_iff]; push_cast; dsimp [u']; rw [ZMod.natCast_zmod_val]
      exact ZMod.inv_mul_of_unit (u : ZMod (p ^ a))
        ((ZMod.isUnit_iff_coprime u (p ^ a)).mpr hcop_upa)
    let t_p : ℕ := 1 + p ^ (a - 1 - b) * j * w * u'
    have hcop_tp_pa : Nat.Coprime t_p (p ^ a) := Nat.Coprime.pow_right a
      (hp.coprime_iff_not_dvd.mpr fun hpt ↦ hp.not_dvd_one ((Nat.dvd_add_left
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
          (dvd_pow_self p (by omega : a - 1 - b ≠ 0)) j) w) u')).mp hpt)).symm
    obtain ⟨t, ht_pa, ht_w, hcop_tpaw⟩ := chineseRemainder_coprime_one hcop_paw hcop_tp_pa
    have hcop_tv : Nat.Coprime t v := hv_eq ▸ hcop_tpaw
    have hmod_pa : t * c.val ≡ c.val + j * (v / p) [MOD p ^ a] := by
      have ht1 : t * c.val ≡ t_p * c.val [MOD p ^ a] := ht_pa.mul_right _
      have ht2 : t_p * c.val ≡ c.val + j * (v / p) [MOD p ^ a] := by
        dsimp [t_p]; rw [add_mul, one_mul, hc_eq, hdiv_step]
        have hpow : p ^ (a - 1 - b) * p ^ b = p ^ (a - 1) := by
          rw [← pow_add, show a - 1 - b + b = a - 1 by omega]
        have hprod_eq : p ^ (a - 1 - b) * j * w * u' * (p ^ b * u) =
            (j * (p ^ (a - 1) * w)) * (u' * u) := by
          calc
            p ^ (a - 1 - b) * j * w * u' * (p ^ b * u)
              = (j * ((p ^ (a - 1 - b) * p ^ b) * w)) * (u' * u) := by ring
            _ = (j * (p ^ (a - 1) * w)) * (u' * u) := by rw [hpow]
        rw [hprod_eq]; exact (Nat.ModEq.refl _).add (by simpa [mul_one] using hu'_mul.mul_left _)
      exact ht1.trans ht2
    have hmod_w : t * c.val ≡ c.val + j * (v / p) [MOD w] := by
      have hw1 : t * c.val ≡ 1 * c.val [MOD w] := ht_w.mul_right _
      rw [one_mul] at hw1
      exact hw1.trans (Nat.ModEq.add_left _
        (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_right hw_dvd_v_div_p j)).symm)
    have htc_eq : t • c = c + j • c_step := by
      have heq_nat : t * c.val ≡ c.val + j * (v / p) [MOD v] :=
        modEq_of_modEq_mul hv_eq hcop_paw hmod_pa hmod_w
      have hcast := (ZMod.natCast_eq_natCast_iff _ _ v).mpr heq_nat
      dsimp [c_step]; push_cast at hcast ⊢; rw [ZMod.natCast_zmod_val] at hcast
      simpa [nsmul_eq_mul] using hcast
    rw [← htc_eq, hchiVal_nsmul hcop_tv]

private lemma cyclic_typeII_composite_contradiction {v k l m p a w : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsTypeIIPDS v k l m) (hm0 : 0 < m) (hmk : m < k)
    (hkv : k < v - 1) (hp : p.Prime) (ha_pos : 0 < a) (hv_eq : v = p ^ a * w)
    (hcop_paw : Nat.Coprime (p ^ a) w)
    (hstep_const : ∀ c : ZMod v,
      c ∉ (Finset.range p).image (· • ((v / p : ℕ) : ZMod v)) →
      ∀ j : ℕ, mulCharSum (D.map Multiplicative.ofAdd.toEmbedding)
        (zmodChar (c + j • ((v / p : ℕ) : ZMod v))) =
        mulCharSum (D.map Multiplicative.ofAdd.toEmbedding) (zmodChar c)) : False := by
  classical
  let K := CyclotomicField v ℚ
  let D_mul := D.map Multiplicative.ofAdd.toEmbedding
  have hk_pos : 0 < k := by omega
  have hmul_inv : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D := fun t ht ↦
    PaperLib.Finset.IsTypeIIPDS.image_nsmul_eq_self hD (by rwa [ZMod.card v])
  have hpa_dvd_v : p ^ a ∣ v := by rw [hv_eq]; exact dvd_mul_right _ _
  have hp_dvd_v : p ∣ v := dvd_trans (dvd_pow_self p ha_pos.ne') hpa_dvd_v
  let c_step : ZMod v := ((v / p : ℕ) : ZMod v)
  have hpc_step : p • c_step = 0 := by
    dsimp [c_step]
    rw [nsmul_eq_mul, ← Nat.cast_mul, Nat.mul_div_cancel' hp_dvd_v, ZMod.natCast_self]
  let H_perp : Finset (ZMod v) := (Finset.range p).image (· • c_step)
  let D' : Finset (ZMod v) := D.filter (fun x ↦ ¬ p ∣ x.val)
  let D'_mul := D'.map Multiplicative.ofAdd.toEmbedding
  have hD'_zero : ∀ c : ZMod v, c ∉ H_perp → mulCharSum D'_mul (zmodChar c) = 0 := by
    intro c hc_not
    let D_p : Finset (ZMod v) := D.filter (fun x ↦ p ∣ x.val)
    have h1 : ∑ j ∈ Finset.range p, mulCharSum D_mul (zmodChar (c + j • c_step)) =
        (p : K) * mulCharSum D_mul (zmodChar c) := by
      have hterms : ∀ j ∈ Finset.range p,
          mulCharSum D_mul (zmodChar (c + j • c_step)) = mulCharSum D_mul (zmodChar c) :=
        fun j _ ↦ hstep_const c hc_not j
      rw [Finset.sum_congr rfl hterms, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h2 : ∑ j ∈ Finset.range p, mulCharSum D_mul (zmodChar (c + j • c_step)) =
        (p : K) * ∑ d ∈ D_p, (zmodChar c (Multiplicative.ofAdd d) : K) := by
      simp_rw [mulCharSum_def, D_mul, Finset.sum_map, Equiv.coe_toEmbedding]
      rw [Finset.sum_comm]
      have hterm : ∀ d ∈ D, ∑ j ∈ Finset.range p,
          (zmodChar (c + j • c_step) (Multiplicative.ofAdd d) : K) =
          if p ∣ d.val then (p : K) * (zmodChar c (Multiplicative.ofAdd d) : K) else 0 :=
        fun d _ ↦ sum_range_zmodChar_add_nsmul hp_dvd_v c d
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
    have hDp_eq := mul_left_cancel₀ (Nat.cast_ne_zero.mpr hp.ne_zero) (h1.symm.trans h2)
    have hsplit : ∑ d ∈ D_p, (zmodChar c (Multiplicative.ofAdd d) : K) +
        mulCharSum D'_mul (zmodChar c) = mulCharSum D_mul (zmodChar c) := by
      simp only [mulCharSum_def, D_mul, D'_mul, D_p, D', Finset.sum_map, Equiv.coe_toEmbedding]
      exact Finset.sum_filter_add_sum_filter_not D (fun x ↦ p ∣ x.val)
        (fun d ↦ (zmodChar c (Multiplicative.ofAdd d) : K))
    linear_combination hsplit + hDp_eq
  have hD'_add_p : ∀ x : ZMod v, x ∈ D' ↔ x + (p : ZMod v) ∈ D' := by
    have hite : ∀ x : ZMod v, (if x ∈ D' then (v : K) else 0) =
        ∑ c ∈ H_perp, mulCharSum D'_mul (zmodChar c) *
          (zmodChar c (Multiplicative.ofAdd (-x)) : K) := by
      intro x
      have hinv_all : (if x ∈ D' then (v : K) else 0) =
          ∑ c : ZMod v, mulCharSum D'_mul (zmodChar c) *
            (zmodChar c (Multiplicative.ofAdd (-x)) : K) := by
        simp_rw [mulCharSum_def, D'_mul, Finset.sum_map, Equiv.coe_toEmbedding, Finset.sum_mul]
        rw [Finset.sum_comm]
        have hterm : ∀ d ∈ D', ∑ c : ZMod v,
            (zmodChar c (Multiplicative.ofAdd d) : K) *
              (zmodChar c (Multiplicative.ofAdd (-x)) : K) =
            if d = x then (v : K) else 0 := fun d _ ↦ by
          simp_rw [← Units.val_mul, ← map_mul, ← ofAdd_add, ← sub_eq_add_neg,
            sum_zmodChar_eq_ite, sub_eq_zero]
        rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
      rw [hinv_all, ← Finset.sum_sdiff (Finset.subset_univ H_perp)]
      have hzero : ∑ c ∈ univ \ H_perp, mulCharSum D'_mul (zmodChar c) *
          (zmodChar c (Multiplicative.ofAdd (-x)) : K) = 0 :=
        Finset.sum_eq_zero fun c hc ↦ by
          rw [hD'_zero c (Finset.mem_sdiff.mp hc).2, zero_mul]
      rw [hzero, zero_add]
    have hchar_p : ∀ c ∈ H_perp, ∀ x : ZMod v,
        (zmodChar c (Multiplicative.ofAdd (-(x + (p : ZMod v)))) : K) =
          (zmodChar c (Multiplicative.ofAdd (-x)) : K) := by
      intro c hc x; rcases Finset.mem_image.mp hc with ⟨j, _, rfl⟩
      have hp_c : zmodChar (j • c_step) (Multiplicative.ofAdd (p : ZMod v)) = 1 := by
        rw [show (p : ZMod v) = p • (1 : ZMod v) by simp [nsmul_eq_mul], ← zmodChar_nsmul_left,
          smul_comm, hpc_step, smul_zero, zmodChar_zero, MonoidHom.one_apply]
      have hneg_p : zmodChar (j • c_step) (Multiplicative.ofAdd (-(p : ZMod v))) = 1 := by
        rw [ofAdd_neg, map_inv, hp_c, inv_one]
      rw [show -(x + (p : ZMod v)) = -x + -(p : ZMod v) by ring, ofAdd_add, map_mul,
        hneg_p, mul_one]
    intro x
    have heqK : (if x ∈ D' then (v : K) else 0) =
        (if x + (p : ZMod v) ∈ D' then (v : K) else 0) := by
      rw [hite x, hite (x + (p : ZMod v))]
      exact Finset.sum_congr rfl fun c hc ↦ by rw [hchar_p c hc x]
    have hvK : (v : K) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne v)
    by_cases hx : x ∈ D' <;> by_cases hxp : x + (p : ZMod v) ∈ D' <;>
      simp [hx, hxp, hvK, hvK.symm] at heqK ⊢
  have hD'_add_nsmul_p : ∀ n : ℕ, ∀ x : ZMod v, x ∈ D' ↔ x + n • (p : ZMod v) ∈ D' := by
    intro n; induction n with
    | zero => simp
    | succ n ih =>
      intro x; rw [add_nsmul, one_nsmul, ← add_assoc, ← hD'_add_p (x + n • (p : ZMod v)), ih x]
  have hD'_all_not_dvd : ∀ x y : ZMod v, ¬ p ∣ x.val → ¬ p ∣ y.val → (x ∈ D' ↔ y ∈ D') := by
    intro x y hnx hny
    have : Fact p.Prime := ⟨hp⟩
    have hx0 : (x.val : ZMod p) ≠ 0 := by rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hnx
    let q : ℕ := ((y.val : ZMod p) * (x.val : ZMod p)⁻¹).val
    have hnpq : ¬ p ∣ q := by
      rw [← ZMod.natCast_eq_zero_iff]; dsimp [q]; rw [ZMod.natCast_zmod_val]
      exact mul_ne_zero (by rw [ne_eq, ZMod.natCast_eq_zero_iff]; exact hny) (inv_ne_zero hx0)
    have hcop_qpa : Nat.Coprime q (p ^ a) :=
      (hp.coprime_iff_not_dvd.mpr hnpq).symm.pow_right a
    obtain ⟨t, ht_pa, _, hcop_tpaw⟩ := chineseRemainder_coprime_one hcop_paw hcop_qpa
    have hcop_tv : Nat.Coprime t v := hv_eq ▸ hcop_tpaw
    have hx_t : x ∈ D' ↔ t • x ∈ D' := by
      have htx : t • x ∈ D' ↔ x ∈ D' := by
        simp only [D', Finset.mem_filter]; constructor
        · rintro ⟨htxD, hntx⟩
          have hxD : x ∈ D := by
            rw [← hmul_inv t hcop_tv] at htxD
            rcases Finset.mem_image.mp htxD with ⟨z, hzD, htz⟩
            exact ((AddEquiv.nsmulAddEquiv (by rwa [ZMod.card v])).injective htz) ▸ hzD
          exact ⟨hxD, (dvd_val_nsmul_iff hp_dvd_v hcop_tv x).not.mp hntx⟩
        · rintro ⟨hxD, hnx⟩
          exact ⟨by rw [← hmul_inv t hcop_tv]; exact Finset.mem_image_of_mem _ hxD,
            (dvd_val_nsmul_iff hp_dvd_v hcop_tv x).not.mpr hnx⟩
      exact htx.symm
    have hp_dvd_diff : p ∣ (y - t • x).val := by
      rw [← ZMod.natCast_eq_zero_iff]
      let π : ZMod v →+* ZMod p := ZMod.castHom hp_dvd_v (ZMod p)
      have hπ_val : ∀ z : ZMod v, (z.val : ZMod p) = π z := fun z ↦ by
        have h1 := congrArg π (ZMod.natCast_zmod_val z); rw [map_natCast] at h1; exact h1
      have ht_p : (t : ZMod p) = (q : ZMod p) :=
        (ZMod.natCast_eq_natCast_iff t q p).mpr (ht_pa.of_dvd (dvd_pow_self p ha_pos.ne'))
      rw [hπ_val, map_sub, nsmul_eq_mul, map_mul, map_natCast, ← hπ_val y, ← hπ_val x, ht_p]
      dsimp [q]; rw [ZMod.natCast_zmod_val, mul_assoc, inv_mul_cancel₀ hx0, mul_one, sub_self]
    rcases hp_dvd_diff with ⟨n, hn⟩
    have hy_eq : y = t • x + n • (p : ZMod v) := by
      have hdiff : y - t • x = n • (p : ZMod v) := by
        rw [← ZMod.natCast_zmod_val (y - t • x), hn, Nat.cast_mul, nsmul_eq_mul, mul_comm]
      rw [add_comm]; exact eq_add_of_sub_eq hdiff
    rw [hx_t, hy_eq]; exact hD'_add_nsmul_p n (t • x)
  have h1ne0 : (1 : ZMod v) ≠ 0 := by
    intro h0; have hval := congrArg ZMod.val h0
    rw [ZMod.val_one'' (by omega : v ≠ 1), ZMod.val_zero] at hval; omega
  have h1_not_dvd : ¬ p ∣ (1 : ZMod v).val := by
    rw [ZMod.val_one'' (by omega : v ≠ 1)]; exact hp.not_dvd_one
  by_cases h1D' : (1 : ZMod v) ∈ D'
  · have hnot_dvd_mem : ∀ x : ZMod v, ¬ p ∣ x.val → x ∈ D := fun x hnx ↦
      (Finset.mem_filter.mp ((hD'_all_not_dvd 1 x h1_not_dvd hnx).mp h1D')).1
    have h1D : (1 : ZMod v) ∈ D := hnot_dvd_mem 1 h1_not_dvd
    let C : Finset (ZMod v) := (univ : Finset (ZMod v)).erase 0 \ D
    have hC_sub_D : ∀ b ∈ C, b + 1 ∈ D := fun b hb ↦ by
      rw [Finset.mem_sdiff] at hb
      have hpb : p ∣ b.val := by by_contra hnb; exact hb.2 (hnot_dvd_mem b hnb)
      exact hnot_dvd_mem (b + 1) (not_dvd_add_one_val hp hp_dvd_v (by omega) hpb)
    have hDsub : D ⊆ (univ : Finset (ZMod v)).erase 0 :=
      fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hD.1.zero_notMem (h ▸ hx), Finset.mem_univ _⟩
    have hCcard : #C = v - 1 - k := by
      dsimp [C]
      rw [Finset.card_sdiff_of_subset hDsub, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, ZMod.card v, hD.1.1.card]
    have hl_one : #(D.filter (fun b ↦ b + 1 ∈ D)) = l := by
      rw [← addDiffCount_eq_card_filter_add]; exact hD.1.1.addDiffCount_eq_of_mem h1ne0 h1D
    have hC_filter : C.filter (fun b ↦ b + 1 ∈ D) = C := Finset.filter_eq_self.mpr hC_sub_D
    have hU_card : #((univ : Finset (ZMod v)).filter (fun b ↦ b + 1 ∈ D)) = k := by
      rw [← hD.1.1.card]
      refine Finset.card_bij (fun b _ ↦ b + 1) (fun _ hb ↦ (Finset.mem_filter.mp hb).2)
        (fun _ _ _ _ h ↦ add_right_cancel h)
        (fun y hy ↦ ⟨y - 1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa⟩,
          sub_add_cancel y 1⟩)
    have hsplit_univ : ((univ : Finset (ZMod v)).filter (fun b ↦ b + 1 ∈ D)) =
        insert 0 (D.filter (fun b ↦ b + 1 ∈ D) ∪ C.filter (fun b ↦ b + 1 ∈ D)) := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_union, C, Finset.mem_sdiff, Finset.mem_erase]
      by_cases hb0 : b = 0
      · subst hb0; simpa using h1D
      · by_cases hbD : b ∈ D <;> simp [hb0, hbD]
    have h0_notMem : (0 : ZMod v) ∉
        D.filter (fun b ↦ b + 1 ∈ D) ∪ C.filter (fun b ↦ b + 1 ∈ D) := by
      simp only [Finset.mem_union, Finset.mem_filter]
      rintro (⟨h0D, _⟩ | ⟨h0C, _⟩)
      · exact hD.1.zero_notMem h0D
      · exact (Finset.mem_erase.mp (Finset.mem_sdiff.mp h0C).1).1 rfl
    have hdisj_DC : Disjoint (D.filter (fun b ↦ b + 1 ∈ D)) (C.filter (fun b ↦ b + 1 ∈ D)) := by
      rw [Finset.disjoint_left]; intro b hbD hbC; rw [Finset.mem_filter] at hbD hbC
      exact (Finset.mem_sdiff.mp hbC.1).2 hbD.1
    rw [hsplit_univ, Finset.card_insert_of_notMem h0_notMem,
      Finset.card_union_of_disjoint hdisj_DC, hl_one, hC_filter, hCcard] at hU_card
    have hcntZ : (k : ℤ) * ((k : ℤ) - 1) + (k : ℤ) * m = (k : ℤ) * l + ((v : ℤ) - 1) * m := by
      have hnatZ := congrArg (Nat.cast (R := ℤ)) hD.1.counting_add_eq
      push_cast [Nat.cast_sub hk_pos, Nat.cast_sub (by omega : 1 ≤ v)] at hnatZ; linarith
    have hvk : (k : ℤ) = 1 + (l : ℤ) + ((v : ℤ) - 1 - k) := by
      have hnatZ := congrArg (Nat.cast (R := ℤ)) hU_card
      push_cast [Nat.cast_sub (by omega : 1 ≤ v), Nat.cast_sub (by omega : k ≤ v - 1)] at hnatZ
      linarith
    have hzero : ((k : ℤ) - m) * ((v : ℤ) - 1 - k) = 0 := by
      linear_combination hcntZ - (k : ℤ) * hvk
    have hpos : 0 < ((k : ℤ) - m) * ((v : ℤ) - 1 - k) := mul_pos (by omega) (by omega)
    linarith
  · have hD_dvd : ∀ x ∈ D, p ∣ x.val := fun x hxD ↦ by
      by_contra hnx
      exact h1D' ((hD'_all_not_dvd 1 x h1_not_dvd hnx).mpr (Finset.mem_filter.mpr ⟨hxD, hnx⟩))
    have h1_notMem_D : (1 : ZMod v) ∉ D := fun h1 ↦ h1_not_dvd (hD_dvd 1 h1)
    have hdiff_zero : addDiffCount D D 1 = 0 := by
      rw [addDiffCount_eq_card_filter_sub, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      rintro ⟨a', b'⟩ hab hsub; rw [Finset.mem_product] at hab
      change a' - b' = 1 at hsub
      have hpa' := hD_dvd a' hab.1; rw [eq_add_of_sub_eq' hsub] at hpa'
      exact not_dvd_add_one_val hp hp_dvd_v (by omega) (hD_dvd b' hab.2) hpa'
    have hm_zero : m = 0 := by
      rw [← hdiff_zero]; exact (hD.1.1.addDiffCount_eq_of_notMem h1ne0 h1_notMem_D).symm
    omega

private lemma cyclic_typeII_contradiction {v k l m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsTypeIIPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) : False := by
  classical
  obtain ⟨r, r', s, hs_cast, hs_pos, hs_lt_v, hs_dvd_v, hchar_roots⟩ :=
    exists_roots_and_dvd_of_isTypeIIPDS hD hm0 hmk hkv
  have hex_prime : ∃ p : ℕ, p.Prime ∧ s.factorization p < v.factorization p := by
    by_contra h; push Not at h
    have hv_dvd_s : v ∣ s := (Nat.factorization_le_iff_dvd (NeZero.ne v) hs_pos.ne').mp
      fun p ↦ by
        by_cases hp : p.Prime
        · exact h p hp
        · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
    exact absurd (Nat.le_of_dvd hs_pos hv_dvd_s) (not_le_of_gt hs_lt_v)
  rcases hex_prime with ⟨p, hp, hea⟩
  set e : ℕ := s.factorization p
  set a : ℕ := v.factorization p
  have ha_pos : 0 < a := by omega
  have hpa_dvd_v : p ^ a ∣ v := Nat.ordProj_dvd v p
  set w : ℕ := v / p ^ a
  have hv_eq : v = p ^ a * w := (Nat.mul_div_cancel' hpa_dvd_v).symm
  have hnot_pw : ¬ p ∣ w := fun hpw ↦ by
    have hpa1 : p ^ (a + 1) ∣ p ^ a * w := by
      rw [pow_succ]; exact Nat.mul_dvd_mul_left (p ^ a) hpw
    rw [← hv_eq] at hpa1; exact Nat.pow_succ_factorization_not_dvd (NeZero.ne v) hp hpa1
  have hcop_paw : Nat.Coprime (p ^ a) w := (hp.coprime_iff_not_dvd.mpr hnot_pw).pow_left a
  by_cases hw1 : w = 1
  · exact cyclic_typeII_prime_pow_contradiction hD hm0 hmk hkv hp ha_pos
      (by rw [hv_eq, hw1, mul_one])
  · let K := CyclotomicField v ℚ; let D_mul := D.map Multiplicative.ofAdd.toEmbedding
    have hmul_inv : ∀ t : ℕ, Nat.Coprime t v → D.image (t • ·) = D := fun t ht ↦
      PaperLib.Finset.IsTypeIIPDS.image_nsmul_eq_self hD (by rwa [ZMod.card v])
    let chiVal : ZMod v → ℤ := fun c ↦
      if c = 0 then (k : ℤ)
      else if mulCharSum D_mul (zmodChar c) = (r : K) then r else r'
    have hchiVal_cast : ∀ c : ZMod v, (chiVal c : K) = mulCharSum D_mul (zmodChar c) := by
      intro c; dsimp [chiVal]; split_ifs with hc hr
      · subst hc; simp [zmodChar_zero, D_mul, hD.1.1.card]
      · exact hr.symm
      · exact ((hchar_roots c hc).resolve_left hr).symm
    have hchiVal_mem : ∀ c : ZMod v, c ≠ 0 → chiVal c = r ∨ chiVal c = r' := fun c hc ↦ by
      dsimp [chiVal]; rw [ite_eq_right_iff.mpr (fun h ↦ (hc h).elim)]; split_ifs <;> simp
    have hchiVal_nsmul : ∀ {t : ℕ}, Nat.Coprime t v → ∀ c : ZMod v,
        chiVal (t • c) = chiVal c := fun ht c ↦ Int.cast_injective (α := K)
      (by rw [hchiVal_cast, hchiVal_cast, mulCharSum_zmodChar_nsmul hmul_inv ht c])
    have hstep_const := cyclic_typeII_composite_step_const hD hs_cast hp ha_pos hea hv_eq
      hnot_pw hcop_paw (Nat.ordProj_dvd s p)
      (Nat.pow_succ_factorization_not_dvd hs_pos.ne' hp) chiVal hchiVal_cast
      hchiVal_mem hchiVal_nsmul
    exact cyclic_typeII_composite_contradiction hD hm0 hmk hkv hp ha_pos hv_eq hcop_paw
      fun c hc j ↦ by rw [← hchiVal_cast, ← hchiVal_cast, hstep_const c hc j]

end TypeIICyclicProof

section MainTheorems

/-- **Type II Cyclic Partial Difference Set Triviality Theorem (`ZMod v`)**: if `D` is a Type II
regular `(v, k, l, m)`-partial difference set in `ZMod v` with `k < v - 1`, then `m = 0` or
`m = k`. -/
theorem IsTypeIIPDS.eq_zero_or_eq_card_of_zmod {v k l m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsTypeIIPDS v k l m) (hk : k < v - 1) : m = 0 ∨ m = k := by
  by_contra hne
  push Not at hne
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hne.1
  have hsub : D ⊆ (univ : Finset (ZMod v)).erase 0 :=
    fun x hx ↦ mem_erase.mpr ⟨fun h ↦ hD.1.zero_notMem (h ▸ hx), mem_univ _⟩
  have hCpos : 0 < #((univ : Finset (ZMod v)).erase 0 \ D) := by
    rw [card_sdiff_of_subset hsub, card_erase_of_mem (mem_univ _), card_univ, ZMod.card v,
      hD.1.1.card]
    omega
  obtain ⟨g, hg⟩ := card_pos.mp hCpos
  rw [mem_sdiff, mem_erase] at hg
  have hm_le : m ≤ k := by
    rw [← hD.1.1.addDiffCount_eq_of_notMem hg.1.1 hg.2, ← hD.1.1.card]
    exact addDiffCount_le_card_left D D g
  exact cyclic_typeII_contradiction hD hm_pos (lt_of_le_of_ne hm_le hne.2) hk

/-- Multiplicative form of the Type II cyclic PDS triviality theorem on
`Multiplicative (ZMod v)`. -/
theorem IsTypeIIMulPDS.eq_zero_or_eq_card_of_zmod {v k l m : ℕ} [NeZero v]
    {D : Finset (Multiplicative (ZMod v))} (hD : D.IsTypeIIMulPDS v k l m) (hk : k < v - 1) :
    m = 0 ∨ m = k := by
  have hmap :
      (D.map Multiplicative.toAdd.toEmbedding).map Multiplicative.ofAdd.toEmbedding = D := by
    ext x; simp
  have hadd : (D.map Multiplicative.toAdd.toEmbedding).IsTypeIIPDS v k l m := by
    rw [← isTypeIIMulPDS_map_ofAdd_iff, hmap]
    exact hD
  exact hadd.eq_zero_or_eq_card_of_zmod hk

/-- **Type II Cyclic PDS Triviality Theorem (general additive cyclic group)**: if `D` is a Type II
regular `(v, k, l, m)`-partial difference set in any finite additive cyclic group `G` with
`k < v - 1`, then `m = 0` or `m = k`. -/
theorem IsTypeIIPDS.eq_zero_or_eq_card_of_isAddCyclic {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [hcyc : IsAddCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIPDS v k l m) (hk : k < v - 1) : m = 0 ∨ m = k := by
  have hv : Nat.card G = v := Nat.card_eq_fintype_card.trans hD.1.1.1
  subst hv
  have : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩⟩
  let e : G ≃+ ZMod (Nat.card G) := (zmodAddCyclicAddEquiv hcyc).symm
  exact (e.isTypeIIPDS_map_iff.mpr hD).eq_zero_or_eq_card_of_zmod hk

/-- **Type II Cyclic PDS Triviality Theorem (general multiplicative cyclic group)**: if `D` is a
Type II regular `(v, k, l, m)`-partial difference set in any finite cyclic group `G` with
`k < v - 1`, then `m = 0` or `m = k`. -/
theorem IsTypeIIMulPDS.eq_zero_or_eq_card_of_isCyclic {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [hcyc : IsCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsTypeIIMulPDS v k l m) (hk : k < v - 1) : m = 0 ∨ m = k := by
  have hv : Nat.card G = v := Nat.card_eq_fintype_card.trans hD.1.1.1
  subst hv
  have : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩⟩
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv hcyc).symm
  exact (e.isTypeIIMulPDS_map_iff.mpr hD).eq_zero_or_eq_card_of_zmod hk

/-- A regular `(v, k, l, m)`-PDS in `ZMod v` with `0 < m < k < v - 1` cannot have a square
discriminant. -/
theorem IsRegularPDS.not_isSquare_pdsDiscriminant_of_zmod {v k l m : ℕ} [NeZero v]
    {D : Finset (ZMod v)} (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k)
    (hkv : k < v - 1) : ¬ IsSquare (pdsDiscriminant k l m) := by
  intro hsq
  rcases IsTypeIIPDS.eq_zero_or_eq_card_of_zmod ⟨hD, hsq⟩ hkv with rfl | rfl <;> omega

/-- A regular `(v, k, l, m)`-PDS in `ZMod v` with `0 < m < k < v - 1` is never of Type II. -/
theorem IsRegularPDS.not_isTypeIIPDS_of_zmod {v k l m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    ¬ D.IsTypeIIPDS v k l m :=
  fun hII ↦ hD.not_isSquare_pdsDiscriminant_of_zmod hm0 hmk hkv hII.2

/-- **Discriminant rigidity for proper cyclic regular PDSs**: any regular `(v, k, l, m)`-PDS
in `ZMod v` with `0 < m < k < v - 1` satisfies `pdsDiscriminant k l m = v`. -/
theorem IsRegularPDS.pdsDiscriminant_eq_of_zmod {v k l m : ℕ} [NeZero v] {D : Finset (ZMod v)}
    (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    pdsDiscriminant k l m = (v : ℤ) := by
  by_contra hne
  have hmul : (D.map Multiplicative.ofAdd.toEmbedding).IsRegularMulPDS v k l m :=
    isRegularMulPDS_map_ofAdd_iff.mpr hD
  have hII_mul :=
    PaperLib.Finset.IsRegularMulPDS.isTypeIIMulPDS_of_pdsDiscriminant_ne hmul (by omega) hne
  exact hD.not_isTypeIIPDS_of_zmod hm0 hmk hkv (isTypeIIMulPDS_map_ofAdd_iff.mp hII_mul)

/-- Any regular `(v, k, l, m)`-PDS in a finite additive cyclic group with `0 < m < k < v - 1`
cannot have a square discriminant. -/
theorem IsRegularPDS.not_isSquare_pdsDiscriminant_of_isAddCyclic {G : Type*} [AddGroup G]
    [Fintype G] [DecidableEq G] [IsAddCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    ¬ IsSquare (pdsDiscriminant k l m) := by
  intro hsq
  rcases IsTypeIIPDS.eq_zero_or_eq_card_of_isAddCyclic ⟨hD, hsq⟩ hkv with rfl | rfl <;> omega

/-- Any regular `(v, k, l, m)`-PDS in a finite additive cyclic group with `0 < m < k < v - 1`
is never of Type II. -/
theorem IsRegularPDS.not_isTypeIIPDS_of_isAddCyclic {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [IsAddCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    ¬ D.IsTypeIIPDS v k l m :=
  fun hII ↦ hD.not_isSquare_pdsDiscriminant_of_isAddCyclic hm0 hmk hkv hII.2

/-- Any regular `(v, k, l, m)`-PDS in a finite additive cyclic group with `0 < m < k < v - 1`
satisfies `pdsDiscriminant k l m = v`. -/
theorem IsRegularPDS.pdsDiscriminant_eq_of_isAddCyclic {G : Type*} [AddGroup G] [Fintype G]
    [DecidableEq G] [hcyc : IsAddCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    pdsDiscriminant k l m = (v : ℤ) := by
  have hv : Nat.card G = v := Nat.card_eq_fintype_card.trans hD.1.1
  subst hv
  have : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨⟨0⟩, inferInstance⟩⟩
  let e : G ≃+ ZMod (Nat.card G) := (zmodAddCyclicAddEquiv hcyc).symm
  exact (e.isRegularPDS_map_iff.mpr hD).pdsDiscriminant_eq_of_zmod hm0 hmk hkv

/-- Any multiplicative regular `(v, k, l, m)`-PDS in a finite cyclic group with
`0 < m < k < v - 1` cannot be of Type II. -/
theorem IsRegularMulPDS.not_isTypeIIMulPDS_of_isCyclic {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [IsCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    ¬ D.IsTypeIIMulPDS v k l m := by
  intro hII
  rcases hII.eq_zero_or_eq_card_of_isCyclic hkv with rfl | rfl <;> omega

/-- Any multiplicative regular `(v, k, l, m)`-PDS in a finite cyclic group with
`0 < m < k < v - 1` satisfies `pdsDiscriminant k l m = v`. -/
theorem IsRegularMulPDS.pdsDiscriminant_eq_of_isCyclic {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] [hcyc : IsCyclic G] {v k l m : ℕ} {D : Finset G}
    (hD : D.IsRegularMulPDS v k l m) (hm0 : 0 < m) (hmk : m < k) (hkv : k < v - 1) :
    pdsDiscriminant k l m = (v : ℤ) := by
  have hv : Nat.card G = v := Nat.card_eq_fintype_card.trans hD.1.1
  subst hv
  have : NeZero (Nat.card G) := ⟨Nat.card_ne_zero.mpr ⟨⟨1⟩, inferInstance⟩⟩
  let e : G ≃* Multiplicative (ZMod (Nat.card G)) := (zmodCyclicMulEquiv hcyc).symm
  have hmap : ((D.map e.toEmbedding).map Multiplicative.toAdd.toEmbedding).map
      Multiplicative.ofAdd.toEmbedding = D.map e.toEmbedding := by
    ext x; simp
  have hadd : ((D.map e.toEmbedding).map Multiplicative.toAdd.toEmbedding).IsRegularPDS
      (Nat.card G) k l m := by
    rw [← isRegularMulPDS_map_ofAdd_iff, hmap]
    exact e.isRegularMulPDS_map_iff.mpr hD
  exact hadd.pdsDiscriminant_eq_of_zmod hm0 hmk hkv

end MainTheorems

section Witnesses

/-- Positive Type II witness (`v = 6`, composite): `{1, 2, 4, 5} ⊆ ZMod 6` is a Type II regular
`(6, 4, 2, 4)`-partial difference set. -/
theorem isTypeIIPDS_zmod_six :
    ({1, 2, 4, 5} : Finset (ZMod 6)).IsTypeIIPDS 6 4 2 4 := by
  refine ⟨⟨?_, by decide, ?_⟩, 2, by decide⟩
  · rw [isPartialDifferenceSet_iff, ZMod.card 6]; decide
  · rw [isNegClosed_iff]; decide

/-- Non-Type-II witness via `IsRegularPDS.not_isTypeIIPDS_of_zmod`: the Paley
`(5, 2, 0, 1)`-PDS `{1, 4} ⊆ ZMod 5` has `0 < 1 < 2 < 4`, hence cannot be of Type II. -/
theorem not_isTypeIIPDS_paleyFive_of_cyclic :
    ¬ ({1, 4} : Finset (ZMod 5)).IsTypeIIPDS 5 2 0 1 :=
  isRegularPDS_paleyFive.not_isTypeIIPDS_of_zmod (by decide) (by decide) (by decide)

/-- Discriminant rigidity witness via `IsRegularPDS.pdsDiscriminant_eq_of_zmod`:
for the Paley `(5, 2, 0, 1)`-PDS `{1, 4} ⊆ ZMod 5`, `pdsDiscriminant 2 0 1 = 5`. -/
theorem pdsDiscriminant_paleyFive_eq : pdsDiscriminant 2 0 1 = (5 : ℤ) :=
  isRegularPDS_paleyFive.pdsDiscriminant_eq_of_zmod (by decide) (by decide) (by decide)

/-- Sharpness witness for `k < v - 1`: `{1, 2, 3, 4} ⊆ ZMod 5` has `k = 4 = v - 1`, satisfies
`IsTypeIIPDS 5 4 3 3` (since `(univ.erase 0) \ D = ∅`), yet `m = 3` satisfies `0 < m < k`. -/
theorem isTypeIIPDS_zmod_five_erase_zero :
    ({1, 2, 3, 4} : Finset (ZMod 5)).IsTypeIIPDS 5 4 3 3 := by
  refine ⟨⟨?_, by decide, ?_⟩, 2, by decide⟩
  · rw [isPartialDifferenceSet_iff, ZMod.card 5]; decide
  · rw [isNegClosed_iff]; decide

end Witnesses

end Finset
