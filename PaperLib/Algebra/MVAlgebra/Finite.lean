module

public import PaperLib.Algebra.MVAlgebra.Hom
public import PaperLib.Algebra.MVAlgebra.Ideal
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.SetTheory.Cardinal.Finite

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Nat.Prime.Basic

/-!
# Finite MV-Algebras, Łukasiewicz Chains, and Direct-Product Decomposition

This module develops the finite structure theory of Chang MV-algebras (`MVAlgebra`):

1. Finite Łukasiewicz chains `MVAlgebra.LukasiewiczChain n = Set.Icc (0 : ℤ) (n : ℤ)` (`Ł_{n+1}`),
   including their canonical `MVAlgebra` and `Fintype` structures, equivalences with `Fin (n + 1)`,
   linearity, Archimedeanity, simplicity, Hölder unit-interval embeddings, and divisibility
   classification of homomorphisms `Ł_{m+1} → Ł_{n+1}`.
2. Invariance of chainhood, Archimedeanity, simplicity, and semisimplicity under `MVEquiv`,
   automatic Archimedeanity and semisimplicity of every finite MV-algebra
   (`MVAlgebra.isArchimedeanMV_of_finite`, `MVAlgebra.isSemisimple_of_finite`), simplicity of finite
   MV-chains (`MVAlgebra.IsMVChain.isSimple_of_finite`), and classification of finite MV-chains
   as finite Łukasiewicz chains (`MVAlgebra.IsMVChain.exists_mvEquiv_lukasiewiczChain_of_finite`).
3. Bundled Chinese Remainder isomorphism (`MVAlgebra.Ideal.chineseRemainderMVEquiv`), ideal-lattice
   primality (`MVAlgebra.Ideal.IsPrime.inf_le_iff`), finite direct-product decomposition over
   maximal ideals (`MVAlgebra.maximalQuotientMVEquiv`,
   `MVAlgebra.exists_finite_prod_lukasiewiczChain`), and chainhood of prime-cardinality finite
   MV-algebras (`MVAlgebra.isMVChain_of_prime_card`).

## Main declarations

- `MVAlgebra.LukasiewiczChain`, `MVAlgebra.instMVAlgebraLukasiewiczChain`,
  `MVAlgebra.lukasiewiczChainEquivFin`, `Fintype.card_lukasiewiczChain`,
  `MVAlgebra.isMVChain_lukasiewiczChain`, `MVAlgebra.isArchimedeanMV_lukasiewiczChain`,
  `MVAlgebra.isSimple_lukasiewiczChain`, `MVAlgebra.LukasiewiczChain.nonempty_mvHom_iff_dvd`.
- `MVAlgebra.isMVChain_of_mvEquiv`, `MVAlgebra.isArchimedeanMV_of_finite`,
  `MVAlgebra.isSemisimple_of_finite`, `MVAlgebra.IsMVChain.isSimple_of_finite`,
  `MVAlgebra.IsMVChain.exists_mvEquiv_lukasiewiczChain_of_finite`.
- `MVAlgebra.Ideal.chineseRemainderMVEquiv`, `MVAlgebra.Ideal.IsPrime.inf_le_iff`,
  `MVAlgebra.maximalQuotientMVEquiv`, `MVAlgebra.exists_finite_prod_lukasiewiczChain`,
  `MVAlgebra.isMVChain_of_prime_card`.

## References

* Cristina Flaut, Radu Vasile, *Wajsberg algebras arising from binary block codes*,
  arXiv:1904.07169 (2019) (source licensed under CC BY 4.0).
-/

@[expose] public section

/-! ### Section 1: Finite Łukasiewicz Chains (`MVAlgebra.LukasiewiczChain`) -/

namespace MVAlgebra

/-- The finite `(n + 1)`-element Łukasiewicz chain `Ł_{n+1} = Γ(ℤ, n) = [0, n] ⊆ ℤ`. -/
abbrev LukasiewiczChain (n : ℕ) : Type := Set.Icc (0 : ℤ) (n : ℤ)

namespace LukasiewiczChain

/-- Nonnegativity fact `0 ≤ (n : ℤ)` enabling `MVAlgebra.instMVAlgebraIcc` on
`MVAlgebra.LukasiewiczChain n`. -/
scoped instance instFactZeroLeNatCast (n : ℕ) : Fact ((0 : ℤ) ≤ (n : ℤ)) :=
  ⟨Int.natCast_nonneg n⟩

end LukasiewiczChain

/-- Canonical Chang `MVAlgebra` structure on `MVAlgebra.LukasiewiczChain n = [0, n] ⊆ ℤ`. -/
instance instMVAlgebraLukasiewiczChain (n : ℕ) : MVAlgebra (LukasiewiczChain n) :=
  let _ : Fact ((0 : ℤ) ≤ (n : ℤ)) := ⟨Int.natCast_nonneg n⟩
  instMVAlgebraIcc (n : ℤ)

namespace LukasiewiczChain
open scoped MVAlgebra.LukasiewiczChain

theorem coe_mvZero (n : ℕ) : ((mvZero : LukasiewiczChain n) : ℤ) = 0 :=
  coe_mvZero_icc

theorem coe_mvOne (n : ℕ) : ((mvOne : LukasiewiczChain n) : ℤ) = n :=
  coe_mvOne_icc

@[grind =] theorem coe_mvNeg {n : ℕ} (x : LukasiewiczChain n) :
    ((mvNeg x : LukasiewiczChain n) : ℤ) = n - x :=
  coe_mvNeg_icc x

@[grind =] theorem coe_mvAdd {n : ℕ} (x y : LukasiewiczChain n) :
    ((mvAdd x y : LukasiewiczChain n) : ℤ) = ((x : ℤ) + y) ⊓ n :=
  coe_mvAdd_icc x y

@[grind =] theorem coe_mvSup {n : ℕ} (x y : LukasiewiczChain n) :
    ((mvSup x y : LukasiewiczChain n) : ℤ) = (x : ℤ) ⊔ y :=
  coe_mvSup_icc x y

@[grind =] theorem coe_mvInf {n : ℕ} (x y : LukasiewiczChain n) :
    ((mvInf x y : LukasiewiczChain n) : ℤ) = (x : ℤ) ⊓ y :=
  coe_mvInf_icc x y

@[grind =] theorem coe_mvMul {n : ℕ} (x y : LukasiewiczChain n) :
    ((mvMul x y : LukasiewiczChain n) : ℤ) = ((x : ℤ) + y - n) ⊔ 0 :=
  coe_mvMul_icc x y

@[grind =] theorem mvLe_iff {n : ℕ} {x y : LukasiewiczChain n} : mvLe x y ↔ x ≤ y :=
  mvLe_icc_iff

@[simp, grind =] theorem coe_mvNSMul {n : ℕ} (k : ℕ) (x : LukasiewiczChain n) :
    ((mvNSMul k x : LukasiewiczChain n) : ℤ) = ((k : ℤ) * x) ⊓ n := by
  induction k with
  | zero =>
    rw [mvNSMul_zero, coe_mvZero, Nat.cast_zero, zero_mul]
    exact (inf_eq_left.mpr (Int.natCast_nonneg n)).symm
  | succ k ih =>
    rw [mvNSMul_succ, coe_mvAdd, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
    have hx : (0 : ℤ) ≤ x := x.property.1
    have hn : (0 : ℤ) ≤ n := Int.natCast_nonneg n
    omega

/-- The minimal nonzero element (atom) `1` in `LukasiewiczChain n` for `n ≠ 0`. -/
def atom (n : ℕ) [NeZero n] : LukasiewiczChain n :=
  ⟨1, by decide, by have := NeZero.pos n; omega⟩

@[simp] theorem coe_atom (n : ℕ) [NeZero n] : ((atom n : LukasiewiczChain n) : ℤ) = 1 := rfl

/-- The atom `1` in `LukasiewiczChain n` (`n ≠ 0`) is nonzero. -/
theorem atom_ne_mvZero (n : ℕ) [NeZero n] : atom n ≠ mvZero := fun h ↦ by
  have hv := congrArg Subtype.val h
  rw [coe_atom, coe_mvZero] at hv
  exact one_ne_zero hv

/-- `LukasiewiczChain n` is nontrivial whenever `n ≠ 0` (scoped to `MVAlgebra.LukasiewiczChain`
since `LukasiewiczChain` is a reducible `abbrev` for `Set.Icc`). -/
scoped instance instNontrivialLukasiewiczChain (n : ℕ) [NeZero n] :
    Nontrivial (LukasiewiczChain n) :=
  ⟨⟨atom n, mvZero, atom_ne_mvZero n⟩⟩

/-- For `k ≤ n`, the `k`-fold MV-sum of `atom n` has integer value `k`. -/
theorem mvNSMul_atom {n k : ℕ} [NeZero n] (hk : k ≤ n) :
    ((mvNSMul k (atom n) : LukasiewiczChain n) : ℤ) = k := by
  rw [coe_mvNSMul, coe_atom, mul_one]
  exact inf_eq_left.mpr (Int.ofNat_le.mpr hk)

/-- The `n`-fold MV-sum of `atom n` equals the top element `mvOne`. -/
theorem mvNSMul_atom_self (n : ℕ) [NeZero n] : mvNSMul n (atom n) = mvOne :=
  Subtype.ext <| by rw [mvNSMul_atom le_rfl, coe_mvOne]

/-- The `n`-fold partial MV-sum of `atom n` is defined without truncation. -/
theorem isPartialNSMulDefined_atom (n : ℕ) [NeZero n] : IsPartialNSMulDefined n (atom n) := by
  suffices h : ∀ m : ℕ, m ≤ n → IsPartialNSMulDefined m (atom n) from h n le_rfl
  intro m hm
  induction m with
  | zero => exact isPartialNSMulDefined_zero _
  | succ m ih =>
    rw [isPartialNSMulDefined_succ, isPartialAddDefined_iff_mvLe_mvNeg, mvLe_iff,
      Subtype.mk_le_mk, mvNSMul_atom (Nat.le_of_succ_le hm), coe_mvNeg, coe_atom]
    exact ⟨ih (Nat.le_of_succ_le hm), by omega⟩

/-- Every element `x` of `LukasiewiczChain n` (`n ≠ 0`) equals `x.toNat • atom n`. -/
theorem eq_mvNSMul_atom {n : ℕ} [NeZero n] (x : LukasiewiczChain n) :
    mvNSMul x.val.toNat (atom n) = x := by
  refine Subtype.ext ?_
  have hx0 := x.property.1
  have hxn := x.property.2
  rw [mvNSMul_atom (by omega), Int.toNat_of_nonneg hx0]

end LukasiewiczChain

/-- Canonical equivalence `LukasiewiczChain n ≃ Fin (n + 1)` given by `k ↦ k.toNat`. -/
def lukasiewiczChainEquivFin (n : ℕ) : LukasiewiczChain n ≃ Fin (n + 1) where
  toFun x := ⟨x.val.toNat, by have := x.property.1; have := x.property.2; omega⟩
  invFun k := ⟨(k.val : ℤ), Int.natCast_nonneg k.val, by omega⟩
  left_inv x := Subtype.ext (Int.toNat_of_nonneg x.property.1)
  right_inv k := Fin.ext (Int.toNat_natCast k.val)

theorem lukasiewiczChainEquivFin_apply (n : ℕ) (x : LukasiewiczChain n) :
    (lukasiewiczChainEquivFin n x : ℕ) = x.val.toNat := rfl

@[simp, grind =] theorem coe_lukasiewiczChainEquivFin_symm (n : ℕ) (k : Fin (n + 1)) :
    ((lukasiewiczChainEquivFin n).symm k : ℤ) = k.val := rfl

/-- Canonical order isomorphism `LukasiewiczChain n ≃o Fin (n + 1)`. -/
def lukasiewiczChainOrderIsoFin (n : ℕ) : LukasiewiczChain n ≃o Fin (n + 1) where
  toEquiv := lukasiewiczChainEquivFin n
  map_rel_iff' {x y} := by
    have hx := x.property.1; have hy := y.property.1
    change x.val.toNat ≤ y.val.toNat ↔ x.val ≤ y.val
    omega

/-- `LukasiewiczChain n` is nontrivial if and only if `0 < n`. -/
theorem nontrivial_lukasiewiczChain_iff (n : ℕ) :
    Nontrivial (LukasiewiczChain n) ↔ 0 < n := by
  refine ⟨fun hnt ↦ Nat.pos_of_ne_zero fun hn ↦ ?_, fun hpos ↦ ?_⟩
  · subst hn
    obtain ⟨x, y, hxy⟩ := hnt
    have hx0 := x.property.1; have hx1 := x.property.2; have hy0 := y.property.1; have hy1 :=
        y.property.2
    simp only [Nat.cast_zero] at hx1 hy1
    exact hxy (Subtype.ext (by omega))
  · have : NeZero n := ⟨hpos.ne'⟩
    exact LukasiewiczChain.instNontrivialLukasiewiczChain n

/-- `LukasiewiczChain 0` is a subsingleton. -/
theorem subsingleton_lukasiewiczChain_zero : Subsingleton (LukasiewiczChain 0) :=
  ⟨fun x y ↦ Subtype.ext (by
    have hx0 := x.property.1; have hx1 := x.property.2; have hy0 := y.property.1; have hy1 :=
        y.property.2
    simp only [Nat.cast_zero] at hx1 hy1
    omega)⟩

/-- `Nat.card` of the finite Łukasiewicz chain `MVAlgebra.LukasiewiczChain n` is `n + 1`. -/
theorem card_lukasiewiczChain (n : ℕ) : Nat.card (LukasiewiczChain n) = n + 1 :=
  (Nat.card_congr (lukasiewiczChainEquivFin n)).trans (Nat.card_fin (n + 1))

end MVAlgebra

namespace Fintype

/-- Cardinality of the finite Łukasiewicz chain `MVAlgebra.LukasiewiczChain n` is `n + 1`. -/
theorem card_lukasiewiczChain (n : ℕ) :
    Fintype.card (MVAlgebra.LukasiewiczChain n) = n + 1 :=
  (Fintype.card_congr (MVAlgebra.lukasiewiczChainEquivFin n)).trans (Fintype.card_fin (n + 1))

end Fintype

namespace MVAlgebra
open scoped MVAlgebra.LukasiewiczChain

/-- Every `LukasiewiczChain n` with `n ≠ 0` is an MV-chain. -/
theorem isMVChain_lukasiewiczChain (n : ℕ) [NeZero n] : IsMVChain (LukasiewiczChain n) := by
  refine ⟨inferInstance, fun x y ↦ ?_⟩
  rw [LukasiewiczChain.mvLe_iff, LukasiewiczChain.mvLe_iff]
  exact le_total x y

/-- `LukasiewiczChain n` is an MV-chain if and only if `0 < n`. -/
theorem isMVChain_lukasiewiczChain_iff (n : ℕ) : IsMVChain (LukasiewiczChain n) ↔ 0 < n := by
  refine ⟨fun h ↦ (nontrivial_lukasiewiczChain_iff n).mp h.1, fun h ↦ ?_⟩
  have : NeZero n := ⟨h.ne'⟩
  exact isMVChain_lukasiewiczChain n

/-- Every `LukasiewiczChain n` is Archimedean. -/
theorem isArchimedeanMV_lukasiewiczChain (n : ℕ) : IsArchimedeanMV (LukasiewiczChain n) := by
  intro x hx
  have hn := (isInfinitesimal_iff_forall_mvNSMul_le_mvNeg x).mp hx n
  rw [LukasiewiczChain.mvLe_iff, Subtype.mk_le_mk, LukasiewiczChain.coe_mvNSMul,
    LukasiewiczChain.coe_mvNeg] at hn
  ext
  change (x : ℤ) = 0
  have hx0 := x.property.1; have hxn := x.property.2
  by_contra hxne
  have hx1 : (1 : ℤ) ≤ x := by omega
  have hnx : (n : ℤ) ≤ (n : ℤ) * x := le_mul_of_one_le_right (Int.natCast_nonneg n) hx1
  rw [inf_eq_right.mpr hnx] at hn
  omega

/-- Every `LukasiewiczChain n` with `n ≠ 0` is a simple MV-algebra. -/
theorem isSimple_lukasiewiczChain (n : ℕ) [NeZero n] : IsSimple (LukasiewiczChain n) :=
  (isSimple_iff_isArchimedean_and_isChain (LukasiewiczChain n)).mpr
    ⟨isArchimedeanMV_lukasiewiczChain n, isMVChain_lukasiewiczChain n⟩

/-- `LukasiewiczChain n` is a simple MV-algebra if and only if `0 < n`. -/
theorem isSimple_lukasiewiczChain_iff (n : ℕ) : IsSimple (LukasiewiczChain n) ↔ 0 < n := by
  refine ⟨fun h ↦ (nontrivial_lukasiewiczChain_iff n).mp h.nontrivial, fun h ↦ ?_⟩
  have : NeZero n := ⟨h.ne'⟩
  exact isSimple_lukasiewiczChain n

namespace LukasiewiczChain

/-- Canonical Hölder embedding `k ↦ k / n` from `LukasiewiczChain n` (`n ≠ 0`) into
`unitInterval = [0, 1]`. -/
noncomputable def toUnitIntervalHom (n : ℕ) [NeZero n] :
    MVHom (LukasiewiczChain n) unitInterval where
  toFun k := ⟨(k : ℝ) / (n : ℝ),
    div_nonneg (by exact_mod_cast k.property.1) (Nat.cast_nonneg n),
    div_le_one_of_le₀ (by exact_mod_cast k.property.2) (Nat.cast_nonneg n)⟩
  map_mvZero' := Subtype.ext <| by
    change ((mvZero : LukasiewiczChain n) : ℝ) / (n : ℝ) = ((mvZero : unitInterval) : ℝ)
    rw [coe_mvZero, coe_mvZero_icc, Int.cast_zero, zero_div]
  map_mvNeg' k := Subtype.ext <| by
    have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
    change ((mvNeg k : LukasiewiczChain n) : ℝ) / (n : ℝ) = 1 - (k : ℝ) / (n : ℝ)
    rw [coe_mvNeg, Int.cast_sub, Int.cast_natCast, sub_div, div_self hn]
  map_mvAdd' j k := Subtype.ext <| by
    let _ : Fact ((0 : ℝ) ≤ 1) := ⟨zero_le_one⟩
    have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
    change ((mvAdd j k : LukasiewiczChain n) : ℝ) / (n : ℝ) =
      min ((j : ℝ) / (n : ℝ) + (k : ℝ) / (n : ℝ)) 1
    rw [coe_mvAdd]
    rcases le_total ((j : ℤ) + k) n with h | h
    · rw [inf_eq_left.mpr h, Int.cast_add, add_div]
      exact (min_eq_left (by rw [← add_div, div_le_one hn]; exact_mod_cast h)).symm
    · rw [inf_eq_right.mpr h, Int.cast_natCast, div_self hn.ne']
      exact (min_eq_right (by rw [← add_div, le_div_iff₀ hn, one_mul]; exact_mod_cast h)).symm

@[simp, grind =] theorem coe_toUnitIntervalHom_apply (n : ℕ) [NeZero n] (k : LukasiewiczChain n) :
    (toUnitIntervalHom n k : ℝ) = (k : ℝ) / (n : ℝ) := rfl

/-- The normalized Hölder homomorphism `toUnitIntervalHom n : LukasiewiczChain n → unitInterval`
(`n ≠ 0`) is injective. -/
theorem toUnitIntervalHom_injective (n : ℕ) [NeZero n] :
    Function.Injective (toUnitIntervalHom n) :=
  (isSimple_lukasiewiczChain n).eq_unitIntervalHom (toUnitIntervalHom n) ▸
    (isSimple_lukasiewiczChain n).unitIntervalHom_injective

private lemma mul_coe_map_atom_eq_mvNSMul {m n : ℕ} [NeZero m]
    (f : MVHom (LukasiewiczChain m) (LukasiewiczChain n)) :
    ∀ k : ℕ, k ≤ m → ((f (mvNSMul k (atom m)) : LukasiewiczChain n) : ℤ) =
      (k : ℤ) * (f (atom m) : ℤ) := by
  intro k hk
  induction k with
  | zero => rw [mvNSMul_zero, f.map_mvZero, coe_mvZero, Nat.cast_zero, zero_mul]
  | succ k ih =>
    have ihk := ih (Nat.le_of_lt hk)
    rw [f.map_mvNSMul] at ihk
    have hle : mvLe (mvNSMul k (atom m)) (mvNeg (atom m)) := by
      rw [mvLe_iff, Subtype.mk_le_mk, mvNSMul_atom (Nat.le_of_lt hk), coe_mvNeg, coe_atom]
      omega
    have hfle := f.map_mvLe hle
    rw [f.map_mvNSMul, f.map_mvNeg, mvLe_iff, Subtype.mk_le_mk, ihk, coe_mvNeg] at hfle
    rw [mvNSMul_succ, f.map_mvAdd, coe_mvAdd, f.map_mvNSMul, ihk, Nat.cast_add, Nat.cast_one,
      add_mul, one_mul]
    exact inf_eq_left.mpr (by omega)

/-- Any MV-homomorphism `Ł_{m+1} → Ł_{n+1}` (`m, n ≥ 1`) satisfies `m ∣ n`, is given by
`k ↦ (n / m) * k`, and is injective and unique. -/
theorem dvd_and_eq_mul_of_mvHom {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f : MVHom (LukasiewiczChain m) (LukasiewiczChain n)) :
    m ∣ n ∧ (∀ x : LukasiewiczChain m, (f x : ℤ) = ((n / m : ℕ) : ℤ) * x.val) ∧
      Function.Injective f := by
  have : NeZero m := ⟨hm.ne'⟩
  have hfull := mul_coe_map_atom_eq_mvNSMul f m le_rfl
  rw [mvNSMul_atom_self, f.map_mvOne, coe_mvOne] at hfull
  have hm_dvd : m ∣ n := Int.natCast_dvd_natCast.mp ⟨(f (atom m) : ℤ), hfull⟩
  have ha_eq : (f (atom m) : ℤ) = ((n / m : ℕ) : ℤ) := by
    obtain ⟨d, hd⟩ := hm_dvd
    have hnz : (n : ℤ) = (m : ℤ) * (d : ℤ) := by exact_mod_cast hd
    have hdz : (m : ℤ) * (d : ℤ) = (m : ℤ) * (f (atom m) : ℤ) := hnz.symm.trans hfull
    have heq : (d : ℤ) = (f (atom m) : ℤ) :=
      mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') hdz
    have hdiv : n / m = d := by rw [hd, Nat.mul_div_cancel_left d hm]
    rw [hdiv, heq]
  have hformula : ∀ x : LukasiewiczChain m, (f x : ℤ) = ((n / m : ℕ) : ℤ) * x.val := by
    intro x
    have hx0 := x.property.1; have hxm := x.property.2
    have hm1 := mul_coe_map_atom_eq_mvNSMul f x.val.toNat (by omega)
    rw [eq_mvNSMul_atom x, ha_eq, Int.toNat_of_nonneg hx0, mul_comm] at hm1
    exact hm1
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have h0 : 0 < n / m := Nat.div_pos (Nat.le_of_dvd hn hm_dvd) hm
    have hv := congrArg Subtype.val hxy
    rw [hformula x, hformula y] at hv
    exact Subtype.ext (mul_left_cancel₀ (Int.natCast_ne_zero.mpr h0.ne') hv)
  exact ⟨hm_dvd, hformula, hinj⟩

/-- Existence of an MV-homomorphism `LukasiewiczChain m → LukasiewiczChain n` (`m, n > 0`) is
equivalent to divisibility `m ∣ n`. -/
theorem nonempty_mvHom_iff_dvd {m n : ℕ} (hm : 0 < m) (hn : 0 < n) :
    Nonempty (MVHom (LukasiewiczChain m) (LukasiewiczChain n)) ↔ m ∣ n := by
  refine ⟨fun ⟨f⟩ ↦ (dvd_and_eq_mul_of_mvHom hm hn f).1, fun hdvd ↦ ?_⟩
  obtain ⟨d, hd⟩ := hdvd
  have hnd : (n : ℤ) = (d : ℤ) * m := by exact_mod_cast hd.trans (mul_comm m d)
  have hd0 : (0 : ℤ) ≤ d := Int.natCast_nonneg d
  refine ⟨{
    toFun x := ⟨(d : ℤ) * x.val, mul_nonneg hd0 x.property.1, by
      have := x.property.2; nlinarith⟩
    map_mvZero' := Subtype.ext <| by
      change (d : ℤ) * ((mvZero : LukasiewiczChain m) : ℤ) = ((mvZero : LukasiewiczChain n) : ℤ)
      rw [coe_mvZero, coe_mvZero, mul_zero]
    map_mvNeg' x := Subtype.ext <| by
      change (d : ℤ) * ((m : ℤ) - x.val) = (n : ℤ) - (d : ℤ) * x.val
      rw [hnd]; ring
    map_mvAdd' x y := Subtype.ext <| by
      change (d : ℤ) * (((x : ℤ) + y) ⊓ m) = ((d : ℤ) * x + (d : ℤ) * y) ⊓ n
      rcases le_total ((x : ℤ) + y) m with h | h
      · have h' : (d : ℤ) * x + (d : ℤ) * y ≤ n := by
          rw [← mul_add, hnd]; exact mul_le_mul_of_nonneg_left h hd0
        rw [inf_eq_left.mpr h, inf_eq_left.mpr h', mul_add]
      · have h' : (n : ℤ) ≤ (d : ℤ) * x + (d : ℤ) * y := by
          rw [← mul_add, hnd]; exact mul_le_mul_of_nonneg_left h hd0
        rw [inf_eq_right.mpr h, inf_eq_right.mpr h', hnd] }⟩

/-- Uniqueness of MV-homomorphisms `LukasiewiczChain m → LukasiewiczChain n` for `m, n > 0`. -/
theorem eq_of_mvHom {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (f g : MVHom (LukasiewiczChain m) (LukasiewiczChain n)) : f = g := by
  ext x
  exact (dvd_and_eq_mul_of_mvHom hm hn f).2.1 x |>.trans
    ((dvd_and_eq_mul_of_mvHom hm hn g).2.1 x).symm

/-- Two finite Łukasiewicz chains `LukasiewiczChain m` and `LukasiewiczChain n` are MV-isomorphic
if and only if `m = n`. -/
theorem nonempty_mvEquiv_iff_eq (m n : ℕ) :
    Nonempty (MVEquiv (LukasiewiczChain m) (LukasiewiczChain n)) ↔ m = n := by
  refine ⟨fun ⟨e⟩ ↦ ?_, fun h ↦ ?_⟩
  · have hc := Nat.card_congr e.toEquiv
    rw [card_lukasiewiczChain, card_lukasiewiczChain] at hc
    omega
  · subst h; exact ⟨MVEquiv.refl (LukasiewiczChain m)⟩

end LukasiewiczChain

/-! ### Section 2: Invariance, Finite Archimedeanity, Semisimplicity, and Finite MV-Chains -/

section EquivalenceInvariance
variable {A B : Type*} [MVAlgebra A] [MVAlgebra B]

/-- `IsMVChain` transfers forward along an `MVEquiv`. -/
theorem isMVChain_of_mvEquiv (e : MVEquiv A B) (h : IsMVChain A) : IsMVChain B := by
  have _ : Nontrivial A := h.1
  rw [isMVChain_iff] at h ⊢
  refine ⟨e.toEquiv.symm.nontrivial, fun x y ↦ ?_⟩
  rcases h.2 (e.symm x) (e.symm y) with hxy | hyx
  · left
    have h' := (e.map_mvLe_iff).mpr hxy
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h'
  · right
    have h' := (e.map_mvLe_iff).mpr hyx
    rwa [e.apply_symm_apply, e.apply_symm_apply] at h'

/-- `IsMVChain` is invariant under `MVEquiv`. -/
theorem isMVChain_congr (e : MVEquiv A B) : IsMVChain A ↔ IsMVChain B :=
  ⟨isMVChain_of_mvEquiv e, isMVChain_of_mvEquiv e.symm⟩

/-- `IsArchimedeanMV` transfers forward along an `MVEquiv`. -/
theorem isArchimedeanMV_of_mvEquiv (e : MVEquiv A B) (h : IsArchimedeanMV A) :
    IsArchimedeanMV B := by
  rw [isArchimedeanMV_iff] at h ⊢
  intro y hy
  have hx : IsInfinitesimal (e.symm y) := by
    rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hy ⊢
    intro n
    rw [← e.map_mvLe_iff, ← e.toMVHom_apply, e.toMVHom.map_mvNSMul, e.toMVHom_apply,
      e.map_mvNeg, e.apply_symm_apply]
    exact hy n
  rw [← e.apply_symm_apply y, h hx, e.map_mvZero]

/-- `IsArchimedeanMV` is invariant under `MVEquiv`. -/
theorem isArchimedeanMV_congr (e : MVEquiv A B) : IsArchimedeanMV A ↔ IsArchimedeanMV B :=
  ⟨isArchimedeanMV_of_mvEquiv e, isArchimedeanMV_of_mvEquiv e.symm⟩

/-- `IsSimple` is invariant under `MVEquiv`. -/
theorem isSimple_congr (e : MVEquiv A B) : IsSimple A ↔ IsSimple B := by
  rw [isSimple_iff_isArchimedean_and_isChain, isSimple_iff_isArchimedean_and_isChain,
    isArchimedeanMV_congr e, isMVChain_congr e]

/-- `IsSemisimple` is invariant under `MVEquiv`. -/
theorem isSemisimple_congr (e : MVEquiv A B) : IsSemisimple A ↔ IsSemisimple B := by
  rw [isSemisimple_iff_isArchimedeanMV, isSemisimple_iff_isArchimedeanMV, isArchimedeanMV_congr e]

end EquivalenceInvariance

section FiniteClassification

private lemma mvNSMul_mono_nat_fin {A : Type*} [MVAlgebra A] (x : A) {m n : ℕ} (hmn : m ≤ n) :
    mvLe (mvNSMul m x) (mvNSMul n x) := by
  induction hmn with
  | refl => exact mvLe_refl _
  | step _ ih => exact mvLe_trans ih (mvLe_mvAdd_left _ x)

/-- Partial summability `x ⊥ (y ⊕ z)` from `x ⊥ y` and `(x ⊕ y) ⊥ z`. -/
theorem isPartialAddDefined_mvAdd_right {A : Type*} [MVAlgebra A] {x y z : A}
    (hxy : IsPartialAddDefined x y) (hxyz : IsPartialAddDefined (mvAdd x y) z) :
    IsPartialAddDefined x (mvAdd y z) := by
  rw [isPartialAddDefined_iff_mvLe_mvNeg] at hxyz ⊢
  have hsub := mvSub_mono hxyz (mvLe_refl y)
  have hleft : mvSub (mvAdd x y) y = x := by
    rw [mvAdd_comm x y]
    exact hxy.symm.mvSub_mvAdd_self
  have hright : mvSub (mvNeg z) y = mvNeg (mvAdd y z) := by
    rw [mvSub_def, mvNeg_mvAdd, mvMul_comm]
  rwa [hleft, hright] at hsub

/-- Downward monotonicity of `IsPartialNSMulDefined` in the step index `n`. -/
theorem IsPartialNSMulDefined.mono {A : Type*} [MVAlgebra A] {m n : ℕ} {x : A}
    (hmn : m ≤ n) (hn : IsPartialNSMulDefined n x) : IsPartialNSMulDefined m x := by
  induction hmn with
  | refl => exact hn
  | step _ ih => exact ih (isPartialNSMulDefined_succ _ _ |>.mp hn).1

/-- Defined `k`-fold partial multiple makes any two multiples `i · x` and `j · x` with `i + j ≤ k`
partially summable. -/
theorem IsPartialNSMulDefined.isPartialAddDefined_mvNSMul {A : Type*} [MVAlgebra A]
    {k : ℕ} {x : A} (hx : IsPartialNSMulDefined k x) :
    ∀ {i j : ℕ}, i + j ≤ k → IsPartialAddDefined (mvNSMul i x) (mvNSMul j x)
  | _, 0, _ => isPartialAddDefined_zero_right _
  | i, j + 1, hij => by
    have ih := hx.isPartialAddDefined_mvNSMul (Nat.le_of_succ_le hij)
    have hstep := (isPartialNSMulDefined_succ (i + j) x).mp (hx.mono hij)
    have hsum : IsPartialAddDefined (mvAdd (mvNSMul i x) (mvNSMul j x)) x := by
      rw [← mvNSMul_add]; exact hstep.2
    rw [mvNSMul_succ]
    exact isPartialAddDefined_mvAdd_right ih hsum

/-- Any two natural multiples of an infinitesimal element are partially summable. -/
theorem IsInfinitesimal.isPartialAddDefined_mvNSMul {A : Type*} [MVAlgebra A]
    {x : A} (hx : IsInfinitesimal x) (i j : ℕ) :
    IsPartialAddDefined (mvNSMul i x) (mvNSMul j x) :=
  (hx (i + j)).isPartialAddDefined_mvNSMul (Nat.le_succ (i + j))

/-- The map `k ↦ k · x` is injective on `ℕ` for every nonzero infinitesimal `x`. -/
theorem IsInfinitesimal.mvNSMul_injective {A : Type*} [MVAlgebra A]
    {x : A} (hx : IsInfinitesimal x) (hx0 : x ≠ mvZero) :
    Function.Injective (fun k : ℕ ↦ mvNSMul k x) := by
  intro i j hij
  dsimp only at hij
  by_contra hne
  wlog hlt : i < j
  · exact this hx hx0 hij.symm (Ne.symm hne) (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne))
  have hadd : mvAdd (mvNSMul i x) mvZero = mvAdd (mvNSMul i x) (mvNSMul (j - i) x) := by
    rw [mvAdd_zero, ← mvNSMul_add, Nat.add_sub_of_le hlt.le, hij]
  have hcancel := IsPartialAddDefined.cancel_left (isPartialAddDefined_zero_right (mvNSMul i x))
    (hx.isPartialAddDefined_mvNSMul i (j - i)) hadd
  have hxle : mvLe x (mvNSMul (j - i) x) := by
    have h1 : mvLe (mvNSMul 1 x) (mvNSMul (j - i) x) :=
      mvNSMul_mono_nat_fin x (Nat.sub_pos_of_lt hlt)
    rwa [mvNSMul_one] at h1
  rw [← hcancel, mvLe_zero_iff] at hxle
  exact hx0 hxle

/-- Every finite MV-algebra is Archimedean. -/
theorem isArchimedeanMV_of_finite (A : Type*) [MVAlgebra A] [Finite A] : IsArchimedeanMV A := by
  rw [isArchimedeanMV_iff]
  intro x hx
  by_contra hx0
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite (fun k : ℕ ↦ mvNSMul k x)
  exact hij (hx.mvNSMul_injective hx0 heq)

/-- Every finite MV-algebra is semisimple. -/
theorem isSemisimple_of_finite (A : Type*) [MVAlgebra A] [Finite A] : IsSemisimple A :=
  (isSemisimple_iff_isArchimedeanMV A).mpr (isArchimedeanMV_of_finite A)

/-- Every finite MV-chain is simple. -/
theorem IsMVChain.isSimple_of_finite {A : Type*} [MVAlgebra A] [Finite A] (h : IsMVChain A) :
    IsSimple A :=
  (isSimple_iff_isArchimedean_and_isChain A).mpr ⟨isArchimedeanMV_of_finite A, h⟩

/-- Classification of finite MV-chains: every finite MV-chain `A` is MV-isomorphic to
`LukasiewiczChain n` for `n + 1 = Nat.card A ≥ 2`. -/
theorem IsMVChain.exists_mvEquiv_lukasiewiczChain_of_finite {A : Type*} [MVAlgebra A] [Finite A]
    (hchain : IsMVChain A) :
    ∃ n : ℕ, 0 < n ∧ n + 1 = Nat.card A ∧ Nonempty (MVEquiv A (LukasiewiczChain n)) := by
  classical
  have _ : Fintype A := Fintype.ofFinite A
  have _ : Fintype (AsResiduatedLattice A) := Fintype.ofEquiv A toAsResiduatedLattice
  have _ : Nontrivial A := hchain.1
  let _ : LinearOrder (AsResiduatedLattice A) :=
    @Lattice.toLinearOrder (AsResiduatedLattice A) inferInstance (Classical.decEq _)
      (Classical.decRel _) (Classical.decRel _)
      ⟨fun x y ↦ hchain.2 (ofAsResiduatedLattice x) (ofAsResiduatedLattice y)⟩
  let S : Finset (AsResiduatedLattice A) := Finset.univ.filter (fun x ↦ x ≠ ⊥)
  have hSne : S.Nonempty := ⟨⊤, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    fun htop ↦ nontrivial_iff_mvOne_ne_mvZero.mp hchain.1
      (congrArg ofAsResiduatedLattice htop)⟩⟩
  let e_rl := S.min' hSne
  let e : A := ofAsResiduatedLattice e_rl
  have he_ne : e ≠ mvZero := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
  have he_min : ∀ x : A, x ≠ mvZero → mvLe e x := fun x hx ↦
    Finset.min'_le S (toAsResiduatedLattice x)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun hbot ↦
        hx (congrArg ofAsResiduatedLattice hbot)⟩)
  have hnot_inf : ¬ IsInfinitesimal e := fun hinf ↦ he_ne (isArchimedeanMV_of_finite A hinf)
  rw [isInfinitesimal_iff_forall_mvNSMul_le_mvNeg] at hnot_inf
  push Not at hnot_inf
  obtain ⟨m₀, hm₀⟩ := hnot_inf
  have hneg_le : mvLe (mvNeg e) (mvNSMul m₀ e) :=
    (hchain.2 (mvNSMul m₀ e) (mvNeg e)).resolve_left hm₀
  have hreach : ∃ k : ℕ, mvNSMul k e = mvOne := ⟨m₀ + 1, mvLe_antisymm (mvLe_one _) (by
    have hadd := mvAdd_mono hneg_le (mvLe_refl e)
    rwa [mvNeg_mvAdd_self, ← mvNSMul_succ] at hadd)⟩
  let n : ℕ := Nat.find hreach
  have hn_spec : mvNSMul n e = mvOne := Nat.find_spec hreach
  have hn_pos : 0 < n := Nat.pos_of_ne_zero fun hn0 ↦ by
    have h0 : (mvZero : A) = mvOne := by
      have hspec := hn_spec; rwa [hn0, mvNSMul_zero] at hspec
    exact nontrivial_iff_mvOne_ne_mvZero.mp hchain.1 h0.symm
  have hlt_ne_one : ∀ k < n, mvNSMul k e ≠ mvOne := fun k hk ↦ Nat.find_min hreach hk
  have hn_partial : IsPartialNSMulDefined n e := by
    suffices h : ∀ m : ℕ, m ≤ n → IsPartialNSMulDefined m e from h n le_rfl
    intro m hm
    induction m with
    | zero => exact isPartialNSMulDefined_zero e
    | succ m ih =>
      rw [isPartialNSMulDefined_succ, isPartialAddDefined_iff_mvLe_mvNeg]
      refine ⟨ih (Nat.le_of_succ_le hm), mvNeg_mvLe_mvNeg_iff.mp ?_⟩
      rw [mvNeg_neg]
      refine he_min _ fun hneg0 ↦ ?_
      apply hlt_ne_one m (Nat.lt_of_succ_le hm)
      have hnn := congrArg mvNeg hneg0
      rwa [mvNeg_neg, ← mvOne_def] at hnn
  let fwd : MVHom (LukasiewiczChain n) A :=
    { toFun k := mvNSMul k.val.toNat e
      map_mvZero' := by rw [LukasiewiczChain.coe_mvZero]; rfl
      map_mvNeg' k := by
        have hk0 := k.property.1; have hkn := k.property.2
        have hsum : k.val.toNat + (n - k.val.toNat) = n := Nat.add_sub_of_le (by omega)
        have hpart := hn_partial.isPartialAddDefined_mvNSMul hsum.le
        have hadd1 : mvAdd (mvNSMul k.val.toNat e) (mvNSMul (n - k.val.toNat) e) = mvOne := by
          rw [← mvNSMul_add, hsum, hn_spec]
        have hle1 : mvLe (mvNeg (mvNSMul k.val.toNat e)) (mvNSMul (n - k.val.toNat) e) := by
          rwa [mvLe_def, mvNeg_neg]
        have hle2 : mvLe (mvNSMul (n - k.val.toNat) e) (mvNeg (mvNSMul k.val.toNat e)) :=
          isPartialAddDefined_iff_mvLe_mvNeg.mp hpart.symm
        have heq_sub : ((mvNeg k : LukasiewiczChain n) : ℤ).toNat = n - k.val.toNat := by
          rw [LukasiewiczChain.coe_mvNeg]; omega
        rw [heq_sub]
        exact (mvLe_antisymm hle1 hle2).symm
      map_mvAdd' j k := by
        have hj0 := j.property.1; have hjn := j.property.2
        have hk0 := k.property.1; have hkn := k.property.2
        rw [LukasiewiczChain.coe_mvAdd, ← mvNSMul_add]
        rcases le_total ((j : ℤ) + k) n with h | h
        · rw [inf_eq_left.mpr h, show ((j : ℤ) + k).toNat = j.val.toNat + k.val.toNat by omega]
        · rw [inf_eq_right.mpr h, Int.toNat_natCast, hn_spec]
          have hle_sum : n ≤ j.val.toNat + k.val.toNat := by
            have := Int.toNat_of_nonneg hj0; have := Int.toNat_of_nonneg hk0; omega
          exact mvLe_antisymm (hn_spec ▸ mvNSMul_mono_nat_fin e hle_sum) (mvLe_one _) }
  have hfwd_inj : Function.Injective fwd := by
    have hinj_lt : ∀ a b : LukasiewiczChain n, a.val.toNat < b.val.toNat → fwd a = fwd b →
        False := by
      intro a b hlt hab
      have hbn : b.val.toNat ≤ n := by have := b.property.2; omega
      have hsum : a.val.toNat + (b.val.toNat - a.val.toNat) = b.val.toNat :=
          Nat.add_sub_of_le hlt.le
      have hpart := hn_partial.isPartialAddDefined_mvNSMul (hsum.le.trans hbn)
      have hadd : mvAdd (mvNSMul a.val.toNat e) mvZero =
          mvAdd (mvNSMul a.val.toNat e) (mvNSMul (b.val.toNat - a.val.toNat) e) := by
        rw [mvAdd_zero, ← mvNSMul_add, hsum]; exact hab
      have hcancel := IsPartialAddDefined.cancel_left
        (isPartialAddDefined_zero_right (mvNSMul a.val.toNat e)) hpart hadd
      have hle : mvLe e (mvNSMul (b.val.toNat - a.val.toNat) e) := by
        have h1 : mvLe (mvNSMul 1 e) (mvNSMul (b.val.toNat - a.val.toNat) e) :=
          mvNSMul_mono_nat_fin e (Nat.sub_pos_of_lt hlt)
        rwa [mvNSMul_one] at h1
      rw [← hcancel, mvLe_zero_iff] at hle
      exact he_ne hle
    intro a b hab
    rcases lt_trichotomy a.val.toNat b.val.toNat with hlt | heq | hlt
    · exact False.elim (hinj_lt a b hlt hab)
    · exact Subtype.ext (by have := a.property.1; have := b.property.1; omega)
    · exact False.elim (hinj_lt b a hlt hab.symm)
  have hfwd_surj : Function.Surjective fwd := by
    intro a
    let T : Finset ℕ := (Finset.range (n + 1)).filter (fun k ↦ mvLe (mvNSMul k e) a)
    have hTne : T.Nonempty := ⟨0, Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_pos n), by rw [mvNSMul_zero]; exact zero_mvLe a⟩⟩
    let k := T.max' hTne
    have hk_mem : k ∈ T := Finset.max'_mem T hTne
    have hk_le_n : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_filter.mp hk_mem).1)
    have hk_le_a : mvLe (mvNSMul k e) a := (Finset.mem_filter.mp hk_mem).2
    refine ⟨⟨(k : ℤ), Int.natCast_nonneg k, Int.ofNat_le.mpr hk_le_n⟩, ?_⟩
    change mvNSMul ((k : ℤ).toNat) e = a
    rw [Int.toNat_natCast]
    by_contra hne
    have hk_lt_n : k < n := lt_of_le_of_ne hk_le_n fun hkn ↦ hne <| by
      rw [hkn, hn_spec] at hk_le_a ⊢; exact (one_mvLe_iff.mp hk_le_a).symm
    have hsub_ne : mvSub a (mvNSMul k e) ≠ mvZero := fun h0 ↦
      hne (mvLe_antisymm hk_le_a (mvLe_iff_mvSub_eq_zero.mpr h0))
    have hstep : mvLe (mvNSMul (k + 1) e) a := by
      rw [mvNSMul_succ]
      have hadd := mvAdd_mono (mvLe_refl (mvNSMul k e)) (he_min _ hsub_ne)
      rwa [mvAdd_mvSub_of_mvLe hk_le_a] at hadd
    have hk1_mem : k + 1 ∈ T := Finset.mem_filter.mpr
      ⟨Finset.mem_range.mpr (Nat.succ_lt_succ hk_lt_n), hstep⟩
    have hcontra := Finset.le_max' T (k + 1) hk1_mem
    omega
  let eEquiv : MVEquiv A (LukasiewiczChain n) :=
    (MVEquiv.ofBijective fwd ⟨hfwd_inj, hfwd_surj⟩).symm
  exact ⟨n, hn_pos, ((Nat.card_congr eEquiv.toEquiv).trans (card_lukasiewiczChain n)).symm,
    ⟨eEquiv⟩⟩

end FiniteClassification

/-! ### Section 3: Bundled CRT, Prime Lattice Criterion, and Finite Product Decomposition -/

namespace Ideal

/-- Bundled `MVEquiv` version of the Chinese Remainder Theorem for comaximal MV-ideals
`I ⊔ J = ⊤`. -/
noncomputable def chineseRemainderMVEquiv {A : Type*} [MVAlgebra A] {I J : Ideal A}
    (hIJ : I ⊔ J = ⊤) : MVEquiv (I ⊓ J).Quotient (I.Quotient × J.Quotient) where
  toEquiv := chineseRemainderEquiv hIJ
  map_mvZero' := chineseRemainderEquiv_mvZero hIJ
  map_mvNeg' := chineseRemainderEquiv_mvNeg hIJ
  map_mvAdd' := chineseRemainderEquiv_mvAdd hIJ

@[simp, grind =] theorem chineseRemainderMVEquiv_quotientMk {A : Type*} [MVAlgebra A]
    {I J : Ideal A} (hIJ : I ⊔ J = ⊤) (x : A) :
    chineseRemainderMVEquiv hIJ ((I ⊓ J).quotientMk x) = (I.quotientMk x, J.quotientMk x) :=
  chineseRemainderEquiv_quotientMk hIJ x

/-- Ideal-lattice characterization of primality on `MVAlgebra.Ideal`:
`I ⊓ J ≤ P ↔ I ≤ P ∨ J ≤ P`. -/
theorem IsPrime.inf_le_iff {A : Type*} [MVAlgebra A] {I J P : Ideal A} (hP : P.IsPrime) :
    I ⊓ J ≤ P ↔ I ≤ P ∨ J ≤ P := by
  refine ⟨fun hIJ ↦ ?_, fun h ↦ h.elim (fun hI ↦ inf_le_left.trans hI)
    (fun hJ ↦ inf_le_right.trans hJ)⟩
  by_contra hnot
  push Not at hnot
  obtain ⟨hIP, hJP⟩ := hnot
  obtain ⟨x, hxI, hxP⟩ : ∃ x ∈ I, x ∉ P := by
    by_contra hall; push Not at hall; exact hIP hall
  obtain ⟨y, hyJ, hyP⟩ : ∃ y ∈ J, y ∉ P := by
    by_contra hall; push Not at hall; exact hJP hall
  exact (hP.mem_or_mem (hIJ ⟨I.mvInf_mem_left hxI y, J.mvInf_mem_right x hyJ⟩)).elim hxP hyP

/-- Any finite MV-algebra has finitely many ideals. -/
instance instFinite {A : Type*} [MVAlgebra A] [Finite A] : Finite (Ideal A) :=
  Finite.of_injective SetLike.coe SetLike.coe_injective

/-- Any quotient of a finite MV-algebra is finite. -/
instance instFiniteQuotient {A : Type*} [MVAlgebra A] [Finite A] (I : Ideal A) :
    Finite I.Quotient :=
  Finite.of_surjective I.quotientMk I.quotientMk_surjective

end Ideal

section FiniteProductDecomposition

private lemma mem_finset_inf_ideal {A ι : Type*} [MVAlgebra A] (s : Finset ι)
    (f : ι → Ideal A) (x : A) :
    x ∈ s.inf f ↔ ∀ i ∈ s, x ∈ f i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.inf_insert, Ideal.mem_inf, ih]
    exact ⟨fun ⟨hxa, hxs⟩ i hi ↦ (Finset.mem_insert.mp hi).elim (fun h ↦ h ▸ hxa) (hxs i),
      fun h ↦ ⟨h a (Finset.mem_insert_self a s), fun i hi ↦ h i (Finset.mem_insert_of_mem hi)⟩⟩

private lemma exists_mem_le_of_finset_inf_le_isPrime {A ι : Type*} [MVAlgebra A]
    (s : Finset ι) (hne : s.Nonempty) (f : ι → Ideal A) {P : Ideal A} (hP : P.IsPrime)
    (hle : s.inf f ≤ P) : ∃ i ∈ s, f i ≤ P := by
  classical
  induction s using Finset.induction with
  | empty => exact False.elim (Finset.not_nonempty_empty hne)
  | insert a s ha ih =>
    rw [Finset.inf_insert] at hle
    rcases (hP.inf_le_iff).mp hle with haP | hsP
    · exact ⟨a, Finset.mem_insert_self a s, haP⟩
    · rcases s.eq_empty_or_nonempty with rfl | hsne
      · simp only [Finset.inf_empty, top_le_iff] at hsP
        exact False.elim (hP.ne_top hsP)
      · obtain ⟨i, hi, hiP⟩ := ih hsne hsP
        exact ⟨i, Finset.mem_insert_of_mem hi, hiP⟩

private lemma sup_finset_inf_isMaximal_eq_top {A : Type*} [MVAlgebra A]
    (s : Finset {M : Ideal A // M.IsMaximal}) {M₀ : {M : Ideal A // M.IsMaximal}}
    (hM₀ : M₀ ∉ s) :
    M₀.val ⊔ s.inf (fun M ↦ M.val) = ⊤ := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  · rcases M₀.property.eq_or_eq_top (le_sup_left : M₀.val ≤
      M₀.val ⊔ s.inf (fun M ↦ M.val)) with h | h
    · exfalso
      have hle : s.inf (fun M ↦ M.val) ≤ M₀.val := h ▸ le_sup_right
      obtain ⟨M, hM, hMM₀⟩ := exists_mem_le_of_finset_inf_le_isPrime s hsne (fun M ↦ M.val)
        M₀.property.isPrime hle
      rcases M.property.eq_or_eq_top hMM₀ with hEq | htop
      · exact hM₀ (Subtype.ext hEq ▸ hM)
      · exact M₀.property.ne_top htop
    · exact h

private def evalMaximalSubset {A : Type*} [MVAlgebra A]
    (s : Finset {M : Ideal A // M.IsMaximal}) :
    MVHom A (∀ M : s, M.val.val.Quotient) where
  toFun x M := M.val.val.quotientMk x
  map_mvZero' := funext fun _ ↦ rfl
  map_mvNeg' _ := funext fun _ ↦ rfl
  map_mvAdd' _ _ := funext fun _ ↦ rfl

private lemma surjective_evalMaximalSubset {A : Type*} [MVAlgebra A]
    (s : Finset {M : Ideal A // M.IsMaximal}) :
    Function.Surjective (evalMaximalSubset s) := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro g
    exact ⟨mvZero, funext fun M ↦ False.elim (Finset.notMem_empty M.val M.property)⟩
  | @insert M₀ s hM₀ ih =>
    intro g
    obtain ⟨a, ha⟩ := ih (fun M ↦ g ⟨M.val, Finset.mem_insert_of_mem M.property⟩)
    obtain ⟨b, hb⟩ := M₀.val.quotientMk_surjective (g ⟨M₀, Finset.mem_insert_self M₀ s⟩)
    let J := s.inf (fun M ↦ M.val)
    have hIJ : M₀.val ⊔ J = ⊤ := sup_finset_inf_isMaximal_eq_top s hM₀
    obtain ⟨q, hq⟩ := (Ideal.chineseRemainderEquiv hIJ).surjective
      (M₀.val.quotientMk b, J.quotientMk a)
    obtain ⟨c, rfl⟩ := (M₀.val ⊓ J).quotientMk_surjective q
    rw [Ideal.chineseRemainderEquiv_quotientMk, Prod.ext_iff] at hq
    refine ⟨c, funext fun M ↦ ?_⟩
    rcases Finset.mem_insert.mp M.property with hMeq | hMs
    · have hMsub : M = ⟨M₀, Finset.mem_insert_self M₀ s⟩ := Subtype.ext hMeq
      rw [hMsub]
      exact hq.1.trans hb
    · have hcJ : mvDist c a ∈ J := (J.quotientMk_eq_iff).mp hq.2
      have hcM : M.val.val.quotientMk c = M.val.val.quotientMk a :=
        (M.val.val.quotientMk_eq_iff).mpr ((mem_finset_inf_ideal s (fun N ↦ N.val) (mvDist c a)).mp
          hcJ M.val hMs)
      exact hcM.trans (congrFun ha ⟨M.val, hMs⟩)

/-- Canonical evaluation MV-homomorphism `A → ∏ M, M.1.Quotient` over all maximal ideals of `A`. -/
def maximalQuotientMVHom (A : Type*) [MVAlgebra A] :
    MVHom A (∀ M : {M : Ideal A // M.IsMaximal}, M.val.Quotient) where
  toFun x M := M.val.quotientMk x
  map_mvZero' := funext fun _ ↦ rfl
  map_mvNeg' _ := funext fun _ ↦ rfl
  map_mvAdd' _ _ := funext fun _ ↦ rfl

@[simp, grind =] theorem maximalQuotientMVHom_apply {A : Type*} [MVAlgebra A]
    (x : A) (M : {M : Ideal A // M.IsMaximal}) :
    maximalQuotientMVHom A x M = M.val.quotientMk x := rfl

/-- For any finite MV-algebra `A`, `maximalQuotientMVHom A` is bijective. -/
theorem maximalQuotientMVHom_bijective (A : Type*) [MVAlgebra A] [Finite A] :
    Function.Bijective (maximalQuotientMVHom A) := by
  classical
  have _ : Fintype {M : Ideal A // M.IsMaximal} := Fintype.ofFinite _
  have hsurj : Function.Surjective (maximalQuotientMVHom A) := fun g ↦ by
    obtain ⟨x, hx⟩ := surjective_evalMaximalSubset Finset.univ (fun M ↦ g M.val)
    exact ⟨x, funext fun M ↦ congrFun hx ⟨M, Finset.mem_univ M⟩⟩
  have hker : Ideal.ker (maximalQuotientMVHom A) = ⊥ := by
    have hrad : Ideal.ker (maximalQuotientMVHom A) = radical A := by
      ext x
      rw [Ideal.mem_ker, mem_radical]
      refine ⟨fun h M hM ↦ ?_, fun h ↦ funext fun M ↦ ?_⟩
      · exact M.quotientMk_eq_zero_iff.mp (congrFun h ⟨M, hM⟩)
      · exact M.val.quotientMk_eq_zero_iff.mpr (h M.val M.property)
    rw [hrad, ← isSemisimple_iff]
    exact isSemisimple_of_finite A
  exact ⟨(Ideal.ker_eq_bot_iff_injective (maximalQuotientMVHom A)).mp hker, hsurj⟩

/-- For any finite MV-algebra `A`, the canonical evaluation map into the product of quotients
over all maximal ideals is an `MVEquiv`. -/
noncomputable def maximalQuotientMVEquiv (A : Type*) [MVAlgebra A] [Finite A] :
    MVEquiv A (∀ M : {M : Ideal A // M.IsMaximal}, M.val.Quotient) :=
  MVEquiv.ofBijective (maximalQuotientMVHom A) (maximalQuotientMVHom_bijective A)

@[simp, grind =] theorem maximalQuotientMVEquiv_apply {A : Type*} [MVAlgebra A] [Finite A]
    (x : A) (M : {M : Ideal A // M.IsMaximal}) :
    maximalQuotientMVEquiv A x M = M.val.quotientMk x := rfl

/-- Coordinatewise `MVEquiv` on indexed products `∀ i, F i → ∀ i, G i`. -/
def piMVEquiv {ι : Type*} {F G : ι → Type*} [∀ i, MVAlgebra (F i)] [∀ i, MVAlgebra (G i)]
    (h : ∀ i, MVEquiv (F i) (G i)) : MVEquiv (∀ i, F i) (∀ i, G i) where
  toFun f i := h i (f i)
  invFun g i := (h i).symm (g i)
  left_inv f := funext fun i ↦ (h i).symm_apply_apply (f i)
  right_inv g := funext fun i ↦ (h i).apply_symm_apply (g i)
  map_mvZero' := funext fun i ↦ (h i).map_mvZero
  map_mvNeg' f := funext fun i ↦ (h i).map_mvNeg (f i)
  map_mvAdd' f₁ f₂ := funext fun i ↦ (h i).map_mvAdd (f₁ i) (f₂ i)

/-- Transporting a finite product of Łukasiewicz chains along an index equivalence `e : ι ≃ κ`
with matching ranks `∀ i, m i = n (e i)`. -/
def piLukasiewiczChainEquiv {ι κ : Type*} {m : ι → ℕ} {n : κ → ℕ} (e : ι ≃ κ)
    (h : ∀ i, m i = n (e i)) :
    MVEquiv (∀ i, LukasiewiczChain (m i)) (∀ j, LukasiewiczChain (n j)) where
  toFun f j := ⟨(f (e.symm j)).val, (Set.mem_Icc.mp (f (e.symm j)).property).1, by
    have h2 := (Set.mem_Icc.mp (f (e.symm j)).property).2
    have heq := h (e.symm j)
    rw [e.apply_symm_apply] at heq
    omega⟩
  invFun g i := ⟨(g (e i)).val, (Set.mem_Icc.mp (g (e i)).property).1, by
    have h2 := (Set.mem_Icc.mp (g (e i)).property).2
    have heq := h i
    omega⟩
  left_inv f := funext fun i ↦ Subtype.ext (congrArg (fun k ↦ (f k).val) (e.symm_apply_apply i))
  right_inv g := funext fun j ↦ Subtype.ext (congrArg (fun k ↦ (g k).val) (e.apply_symm_apply j))
  map_mvZero' := funext fun j ↦ Subtype.ext (by simp)
  map_mvNeg' f := funext fun j ↦ Subtype.ext <| by
    have heq := h (e.symm j)
    rw [e.apply_symm_apply] at heq
    simp only [mvNeg_pi_apply, LukasiewiczChain.coe_mvNeg]
    omega
  map_mvAdd' f₁ f₂ := funext fun j ↦ Subtype.ext <| by
    have heq := h (e.symm j)
    rw [e.apply_symm_apply] at heq
    simp only [mvAdd_pi_apply, LukasiewiczChain.coe_mvAdd]
    omega

/-- Every finite MV-algebra is MV-isomorphic to a finite direct product of finite Łukasiewicz
chains `LukasiewiczChain (q i)` with `0 < q i`. -/
theorem exists_finite_prod_lukasiewiczChain (A : Type*) [MVAlgebra A] [Finite A] :
    ∃ (t : ℕ) (q : Fin t → ℕ), (∀ i : Fin t, 0 < q i) ∧
      Nonempty (MVEquiv A (∀ i : Fin t, LukasiewiczChain (q i))) := by
  classical
  have _ : Fintype {M : Ideal A // M.IsMaximal} := Fintype.ofFinite _
  let t := Fintype.card {M : Ideal A // M.IsMaximal}
  let idxEquiv : {M : Ideal A // M.IsMaximal} ≃ Fin t := Fintype.equivFin _
  have hex : ∀ M : {M : Ideal A // M.IsMaximal},
      ∃ n : ℕ, 0 < n ∧ Nonempty (MVEquiv M.val.Quotient (LukasiewiczChain n)) := fun M ↦ by
    have hsimple : IsSimple M.val.Quotient := (M.val.isSimple_quotient_iff_isMaximal).mpr M.property
    have hchain : IsMVChain M.val.Quotient :=
      ((isSimple_iff_isArchimedean_and_isChain M.val.Quotient).mp hsimple).2
    obtain ⟨n, hn, _, he⟩ := hchain.exists_mvEquiv_lukasiewiczChain_of_finite
    exact ⟨n, hn, he⟩
  choose m hm he using hex
  let q : Fin t → ℕ := fun i ↦ m (idxEquiv.symm i)
  have hq : ∀ i : Fin t, 0 < q i := fun i ↦ hm (idxEquiv.symm i)
  have e₁ : MVEquiv (∀ M : {M : Ideal A // M.IsMaximal}, M.val.Quotient)
      (∀ M : {M : Ideal A // M.IsMaximal}, LukasiewiczChain (m M)) :=
    piMVEquiv fun M ↦ Classical.choice (he M)
  have e₂ : MVEquiv (∀ M : {M : Ideal A // M.IsMaximal}, LukasiewiczChain (m M))
      (∀ i : Fin t, LukasiewiczChain (q i)) :=
    piLukasiewiczChainEquiv idxEquiv fun M ↦ by dsimp only [q]; rw [idxEquiv.symm_apply_apply]
  exact ⟨t, q, hq, ⟨(maximalQuotientMVEquiv A).trans (e₁.trans e₂)⟩⟩

/-- When `A` is finite and nontrivial, the product decomposition has at least one factor
(`0 < t`). -/
theorem exists_pos_finite_prod_lukasiewiczChain (A : Type*) [MVAlgebra A] [Finite A]
    [Nontrivial A] :
    ∃ (t : ℕ) (q : Fin t → ℕ), 0 < t ∧ (∀ i : Fin t, 0 < q i) ∧
      Nonempty (MVEquiv A (∀ i : Fin t, LukasiewiczChain (q i))) := by
  obtain ⟨t, q, hq, ⟨e⟩⟩ := exists_finite_prod_lukasiewiczChain A
  refine ⟨t, q, Nat.pos_of_ne_zero fun ht ↦ ?_, hq, ⟨e⟩⟩
  subst ht
  obtain ⟨x, y, hxy⟩ := ‹Nontrivial A›
  exact e.toEquiv.injective.ne hxy (funext fun i ↦ Fin.elim0 i)

/-- Any finite MV-algebra of prime cardinality is an MV-chain. -/
theorem isMVChain_of_prime_card (A : Type*) [MVAlgebra A] [Finite A]
    (hp : Nat.Prime (Nat.card A)) : IsMVChain A := by
  obtain ⟨t, q, hq, ⟨e⟩⟩ := exists_finite_prod_lukasiewiczChain A
  have hcard : Nat.card A = ∏ i : Fin t, (q i + 1) := by
    rw [Nat.card_congr e.toEquiv, Nat.card_eq_fintype_card, Fintype.card_pi]
    simp only [Fintype.card_lukasiewiczChain]
  have ht : t = 1 := by
    rcases lt_trichotomy t 1 with ht0 | ht1 | ht2
    · have ht0' : t = 0 := by omega
      subst ht0'
      simp only [Finset.univ_eq_empty, Finset.prod_empty] at hcard
      rw [hcard] at hp
      exact absurd hp Nat.not_prime_one
    · exact ht1
    · exfalso
      have hsplit : ∏ i : Fin t, (q i + 1) = (q ⟨0, by omega⟩ + 1) *
          ∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q i + 1) :=
        (Finset.mul_prod_erase Finset.univ (fun i ↦ q i + 1) (Finset.mem_univ _)).symm
      rw [hsplit] at hcard
      have hge1 : 2 ≤ q ⟨0, by omega⟩ + 1 := by have := hq ⟨0, by omega⟩; omega
      have hge2 : 2 ≤ ∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q i + 1) := by
        have hmem : (⟨1, by omega⟩ : Fin t) ∈ Finset.univ.erase ⟨0, by omega⟩ :=
          Finset.mem_erase.mpr ⟨by simp [Fin.ext_iff], Finset.mem_univ _⟩
        calc 2 ≤ q ⟨1, by omega⟩ + 1 := by have := hq ⟨1, by omega⟩; omega
          _ ≤ ∏ i ∈ Finset.univ.erase ⟨0, by omega⟩, (q i + 1) :=
              Finset.single_le_prod (f := fun i ↦ q i + 1) (fun i _ ↦ Nat.succ_pos (q i)) hmem
      rcases hp.eq_one_or_self_of_dvd (q ⟨0, by omega⟩ + 1) ⟨_, hcard⟩ with h1 | hself
      · omega
      · nlinarith
  subst ht
  let e2 : MVEquiv (∀ i : Fin 1, LukasiewiczChain (q i)) (LukasiewiczChain (q 0)) :=
    { toFun f := f 0
      invFun x i := (Fin.eq_zero i).symm ▸ x
      left_inv f := funext fun i ↦ by obtain rfl := Fin.eq_zero i; rfl
      right_inv _ := rfl
      map_mvZero' := rfl
      map_mvNeg' _ := rfl
      map_mvAdd' _ _ := rfl }
  have : NeZero (q 0) := ⟨(hq 0).ne'⟩
  exact isMVChain_of_mvEquiv (e.trans e2).symm (isMVChain_lukasiewiczChain (q 0))

/-- Any finite MV-algebra of prime cardinality is MV-isomorphic to `LukasiewiczChain n` with
`n + 1 = Nat.card A`. -/
theorem exists_mvEquiv_lukasiewiczChain_of_prime_card (A : Type*) [MVAlgebra A] [Finite A]
    (hp : Nat.Prime (Nat.card A)) :
    ∃ n : ℕ, 0 < n ∧ n + 1 = Nat.card A ∧ Nonempty (MVEquiv A (LukasiewiczChain n)) :=
  (isMVChain_of_prime_card A hp).exists_mvEquiv_lukasiewiczChain_of_finite

end FiniteProductDecomposition

end MVAlgebra

/-! ### Section 4: Nontrivial Witnesses -/

namespace MVAlgebra
open scoped MVAlgebra.LukasiewiczChain

/-- Positive witness: `LukasiewiczChain 2` (`Ł₃`) is a finite simple MV-chain of cardinality `3`. -/
theorem isSimple_lukasiewiczChain_two :
    IsSimple (LukasiewiczChain 2) ∧ Fintype.card (LukasiewiczChain 2) = 3 :=
  ⟨isSimple_lukasiewiczChain 2, Fintype.card_lukasiewiczChain 2⟩

/-- Negative witness: `LukasiewiczChain 1 × LukasiewiczChain 1` is finite and semisimple, but not
an MV-chain. -/
theorem not_isMVChain_prod_lukasiewiczChain_one :
    IsSemisimple (LukasiewiczChain 1 × LukasiewiczChain 1) ∧
      ¬ IsMVChain (LukasiewiczChain 1 × LukasiewiczChain 1) := by
  refine ⟨isSemisimple_of_finite _, fun h ↦ ?_⟩
  rcases h.2 (mvOne, mvZero) (mvZero, mvOne) with h1 | h2
  · rw [mvLe_prod_iff] at h1
    exact (nontrivial_iff_mvOne_ne_mvZero.mp inferInstance) (mvLe_zero_iff.mp h1.1)
  · rw [mvLe_prod_iff] at h2
    exact (nontrivial_iff_mvOne_ne_mvZero.mp inferInstance) (mvLe_zero_iff.mp h2.2)

/-- Divisibility witness: there is an MV-homomorphism `Ł₂ → Ł₄` (`1 ∣ 3`), but no MV-homomorphism
`Ł₃ → Ł₄` (`¬ (2 ∣ 3)`). -/
theorem lukasiewiczChain_hom_divisibility_witness :
    Nonempty (MVHom (LukasiewiczChain 1) (LukasiewiczChain 3)) ∧
      ¬ Nonempty (MVHom (LukasiewiczChain 2) (LukasiewiczChain 3)) := by
  rw [LukasiewiczChain.nonempty_mvHom_iff_dvd (by decide) (by decide),
    LukasiewiczChain.nonempty_mvHom_iff_dvd (by decide) (by decide)]
  decide

end MVAlgebra
