module

public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.Additive.FreimanHom
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.GeneralizedProgression.Freiman
import PaperLib.Combinatorics.Additive.HigherOrderRectification
import PaperLib.Combinatorics.Additive.ModularProgressionCompression
import Mathlib.Combinatorics.Additive.CauchyDavenport
import Mathlib.Combinatorics.Additive.RuzsaCovering
import Mathlib.Data.Int.NatAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Freiman's Rectification Principle in Prime Cyclic Groups

This module proves Freiman's rectification principle in `ZMod p` (Freiman 1973; Bilu, Lev, and
Ruzsa 1998) unconditionally under standard Lean axioms, alongside low-order, small-cardinality,
short-interval, and density-sharpness results.

1. **Unconditional low-order, small-cardinality, and short-interval rectification**: under
   standard Lean axioms, every subset `A ⊆ ZMod p` with Freiman order `s ≤ 1` or cardinality
   `#A ≤ 1`, as well as every modular interval `{0, ..., m - 1} ⊆ ZMod p` satisfying
   `s * (m - 1) < p`, is Freiman `s`-isomorphic to a finite subset of `ℤ`.
2. **Sharpness of the linear density threshold**: under standard Lean axioms, no prime-order group
   `ZMod p` admits a Freiman `2`-isomorphism into `ℤ` on all of `Finset.univ`, and `{0, 1, 2}`
   in `ZMod 5` forces the density parameter `c` for `(lam = 2, s = 3)` to satisfy `c ≤ 3 / 5`.
3. **Freiman–Bilu–Lev–Ruzsa rectification principle**: for every `lam > 0` and every `s : ℕ`, there
   exists `c > 0` such that every subset `A ⊆ ZMod p` (with `p` prime) satisfying `#A < c * p` and
   `#(A + A) ≤ lam * #A` is Freiman `s`-isomorphic to a finite subset of `ℤ`. The proof combines
   2-bucket interval splitting into `ℤ`, Freiman's theorem on `ℤ`, Ruzsa covering, and modular
   `s`-proper progression compression in `ZMod p`.

## Main results

* `PaperLib.ZMod.exists_isAddFreimanIso_int_small_card_or_order`: unconditional base case for
  `s ≤ 1` or `#A ≤ 1`.
* `PaperLib.ZMod.exists_isAddFreimanIso_int_interval`: unconditional Freiman `s`-rectification of
  short modular intervals `{0, ..., m - 1} ⊆ ZMod p` with `s * (m - 1) < p`.
* `PaperLib.ZMod.not_exists_isAddFreimanIso_int_univ` and
  `PaperLib.ZMod.not_freiman_rectification_above_three_fifths`: unconditional density-threshold
  sharpness witnesses under standard Lean axioms.
* `PaperLib.ZMod.freiman_rectification`: unconditional Freiman–Bilu–Lev–Ruzsa rectification
  principle in `ZMod p`.

## References

* G. A. Freiman, *Foundations of a Structural Theory of Set Addition*, Transl. Math. Monogr. **37**,
  Amer. Math. Soc., Providence, 1973.
* Y. Bilu, V. Lev, and I. Z. Ruzsa, "Rectification principles in additive number theory",
  *Discrete Comput. Geom.* **19** (1998), 343–353.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).
-/

public section

open ZMod
open scoped Finset Pointwise

namespace PaperLib.ZMod

section UnconditionalBaseCasesAndSharpness

/-- **Unconditional low-order and small-cardinality rectification base case**: if `s ≤ 1` or
`#A ≤ 1`, then `A : Finset (ZMod p)` is Freiman `s`-isomorphic to a finite subset of `ℤ`. -/
theorem exists_isAddFreimanIso_int_small_card_or_order {p : ℕ} (A : Finset (ZMod p)) {s : ℕ}
    (h : s ≤ 1 ∨ #A ≤ 1) :
    ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso s (A : Set (ZMod p)) (Z : Set ℤ) φ :=
  Finset.exists_isAddFreimanIso_int_of_le_one_or_card_le_one A h

/-- **Unconditional short-interval rectification**: if `1 ≤ p`, `1 ≤ s`, and `s * (m - 1) < p`,
then the modular interval `{0, ..., m - 1} ⊆ ZMod p` is Freiman `s`-isomorphic to
`{0, ..., m - 1} ⊆ ℤ` via `x ↦ (x.val : ℤ)`. -/
theorem exists_isAddFreimanIso_int_interval {p m s : ℕ} (hp : 1 ≤ p) (hs : 1 ≤ s)
    (hsm : s * (m - 1) < p) :
    ∃ φ : ZMod p → ℤ,
      IsAddFreimanIso s
        (((Finset.range m).image (Nat.cast : ℕ → ZMod p) : Finset (ZMod p)) : Set (ZMod p))
        (((Finset.range m).image (Nat.cast : ℕ → ℤ) : Finset ℤ) : Set ℤ) φ := by
  have : NeZero p := ⟨by omega⟩
  have hmp : m ≤ p := by
    by_cases hm1 : m ≤ 1
    · omega
    · rcases Nat.eq_or_lt_of_le hs with rfl | hs2
      · omega
      · have h2m : m ≤ 2 * (m - 1) := by omega
        have hsm2 : 2 * (m - 1) ≤ s * (m - 1) := Nat.mul_le_mul_right (m - 1) hs2
        omega
  let A : Finset (ZMod p) := (Finset.range m).image (Nat.cast : ℕ → ZMod p)
  let φ : ZMod p → ℤ := fun x ↦ (x.val : ℤ)
  refine ⟨φ, ⟨⟨?_, ?_, ?_⟩, ?_⟩⟩
  · intro x hx
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, hk, rfl⟩
    have hk_lt : k < p := lt_of_lt_of_le (Finset.mem_range.mp hk) hmp
    refine Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, ?_⟩)
    dsimp only [φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  · intro x₁ _ x₂ _ h
    exact ZMod.val_injective p (Int.ofNat.inj h)
  · intro y hy
    rcases Finset.mem_image.mp (Finset.mem_coe.mp hy) with ⟨k, hk, rfl⟩
    have hk_lt : k < p := lt_of_lt_of_le (Finset.mem_range.mp hk) hmp
    refine ⟨(k : ZMod p), Finset.mem_coe.mpr (Finset.mem_image.mpr ⟨k, hk, rfl⟩), ?_⟩
    dsimp only [φ]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt]
  · intro m₁ m₂ hm₁ hm₂ hcard₁ hcard₂
    have hval_lt : ∀ {x : ZMod p}, x ∈ (A : Set (ZMod p)) → x.val ≤ m - 1 := by
      intro x hx
      rcases Finset.mem_image.mp (Finset.mem_coe.mp hx) with ⟨k, hk, rfl⟩
      have hk_lt_m : k < m := Finset.mem_range.mp hk
      have hk_lt_p : k < p := lt_of_lt_of_le hk_lt_m hmp
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hk_lt_p]
      omega
    have hsum_nat : ∀ t : Multiset (ZMod p),
        (∀ ⦃x : ZMod p⦄, x ∈ t → x ∈ (A : Set (ZMod p))) → Multiset.card t = s →
        (t.map ZMod.val).sum < p := by
      intro t ht ht_card
      have hle : (t.map ZMod.val).sum ≤ (t.map (fun _ ↦ m - 1)).sum :=
        Multiset.sum_map_le_sum_map ZMod.val (fun _ ↦ m - 1) fun x hx ↦ hval_lt (ht hx)
      rw [Multiset.map_const', Multiset.sum_replicate, ht_card, smul_eq_mul] at hle
      exact lt_of_le_of_lt hle hsm
    have hmap_sum : ∀ t : Multiset (ZMod p), (t.sum).val = (t.map ZMod.val).sum % p := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp [ZMod.val_zero]
      | cons a t ih =>
        rw [Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons, ZMod.val_add, ih,
          Nat.add_mod_mod]
    have hsum₁ := hsum_nat m₁ hm₁ hcard₁
    have hsum₂ := hsum_nat m₂ hm₂ hcard₂
    have hmod₁ : (m₁.sum).val = (m₁.map ZMod.val).sum := by
      rw [hmap_sum, Nat.mod_eq_of_lt hsum₁]
    have hmod₂ : (m₂.sum).val = (m₂.map ZMod.val).sum := by
      rw [hmap_sum, Nat.mod_eq_of_lt hsum₂]
    have hcast_sum : ∀ t : Multiset (ZMod p),
        (t.map φ).sum = ((t.map ZMod.val).sum : ℤ) := by
      intro t
      induction t using Multiset.induction_on with
      | empty => simp
      | cons a t ih =>
        rw [Multiset.map_cons, Multiset.sum_cons, Multiset.map_cons, Multiset.sum_cons,
          Nat.cast_add, ih]
    rw [hcast_sum m₁, hcast_sum m₂]
    constructor
    · intro h
      have hval : (m₁.sum).val = (m₂.sum).val := by
        rw [hmod₁, hmod₂]
        exact Int.ofNat.inj h
      exact ZMod.val_injective p hval
    · intro h
      have hval : (m₁.sum).val = (m₂.sum).val := congrArg ZMod.val h
      rw [hmod₁, hmod₂] at hval
      exact congrArg (Nat.cast : ℕ → ℤ) hval

/-- **Full-group density obstruction**: for every prime `p`, the full group
`A = Finset.univ : Finset (ZMod p)` satisfies `#(A + A) ≤ 1 * #A`, yet admits no Freiman
`2`-isomorphism into `ℤ`. -/
theorem not_exists_isAddFreimanIso_int_univ {p : ℕ} [Fact p.Prime] :
    let A : Finset (ZMod p) := Finset.univ
    (#(A + A) : ℝ) ≤ 1 * (#A : ℝ) ∧
      ¬ ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ),
        IsAddFreimanIso 2 (A : Set (ZMod p)) (Z : Set ℤ) φ := by
  have hp : p.Prime := Fact.out
  let A : Finset (ZMod p) := Finset.univ
  refine ⟨?_, ?_⟩
  · have hle : #(A + A) ≤ #A := by
      calc #(A + A) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
        _ = #A := (Finset.card_univ).symm
    have hler : (#(A + A) : ℝ) ≤ (#A : ℝ) := Nat.cast_le.mpr hle
    linarith
  · rintro ⟨Z, φ, hφ⟩
    have hcard_Z : #Z = #A := (Finset.card_bij (fun a _ ↦ φ a)
      (fun a ha ↦ hφ.bijOn.mapsTo (Finset.mem_coe.mpr ha))
      (fun a₁ ha₁ a₂ ha₂ h ↦
        hφ.bijOn.injOn (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂) h)
      (fun z hz ↦ by
        obtain ⟨a, ha, rfl⟩ := hφ.bijOn.surjOn (Finset.mem_coe.mpr hz)
        exact ⟨a, ha, rfl⟩)).symm
    have hZ_ne : Z.Nonempty := Finset.card_pos.mp (hcard_Z ▸ Finset.univ_nonempty.card_pos)
    have hCD : 2 * p - 1 ≤ #(Z + Z) := by
      have h1 := cauchy_davenport_of_isAddTorsionFree hZ_ne hZ_ne
      rw [hcard_Z] at h1
      simpa [A, ZMod.card, two_mul] using h1
    have hrep : ∀ y : ↥(Z + Z), ∃ ab : ↥A × ↥A, φ ab.1 + φ ab.2 = (y : ℤ) := by
      rintro ⟨y, hy⟩
      rcases Finset.mem_add.mp hy with ⟨z₁, hz₁, z₂, hz₂, rfl⟩
      rcases hφ.bijOn.surjOn (Finset.mem_coe.mpr hz₁) with ⟨a₁, ha₁, rfl⟩
      rcases hφ.bijOn.surjOn (Finset.mem_coe.mpr hz₂) with ⟨a₂, ha₂, rfl⟩
      exact ⟨(⟨a₁, ha₁⟩, ⟨a₂, ha₂⟩), rfl⟩
    choose rep hrep_eq using hrep
    have hZZ_eq_AA : #(Z + Z) = #(A + A) := by
      refine Finset.card_bij (fun y hy ↦ ((rep ⟨y, hy⟩).1 : ZMod p) + ((rep ⟨y, hy⟩).2 : ZMod p))
        (fun y hy ↦ Finset.add_mem_add (rep ⟨y, hy⟩).1.property (rep ⟨y, hy⟩).2.property) ?_ ?_
      · intro y₁ hy₁ y₂ hy₂ heq
        have h1 := (hφ.add_eq_add (Finset.mem_coe.mpr (rep ⟨y₁, hy₁⟩).1.property)
          (Finset.mem_coe.mpr (rep ⟨y₁, hy₁⟩).2.property)
          (Finset.mem_coe.mpr (rep ⟨y₂, hy₂⟩).1.property)
          (Finset.mem_coe.mpr (rep ⟨y₂, hy₂⟩).2.property)).mpr heq
        exact (hrep_eq ⟨y₁, hy₁⟩).symm.trans (h1.trans (hrep_eq ⟨y₂, hy₂⟩))
      · intro x hx
        rcases Finset.mem_add.mp hx with ⟨a₁, ha₁, a₂, ha₂, rfl⟩
        have hy : φ a₁ + φ a₂ ∈ Z + Z := Finset.add_mem_add
          (Finset.mem_coe.mp (hφ.bijOn.mapsTo (Finset.mem_coe.mpr ha₁)))
          (Finset.mem_coe.mp (hφ.bijOn.mapsTo (Finset.mem_coe.mpr ha₂)))
        refine ⟨φ a₁ + φ a₂, hy, (hφ.add_eq_add
          (Finset.mem_coe.mpr (rep ⟨φ a₁ + φ a₂, hy⟩).1.property)
          (Finset.mem_coe.mpr (rep ⟨φ a₁ + φ a₂, hy⟩).2.property) (Finset.mem_coe.mpr ha₁)
          (Finset.mem_coe.mpr ha₂)).mp (hrep_eq ⟨φ a₁ + φ a₂, hy⟩)⟩
    have hAA_le : #(A + A) ≤ p := by
      calc #(A + A) ≤ Fintype.card (ZMod p) := Finset.card_le_univ _
        _ = p := ZMod.card p
    have hp2 : 2 ≤ p := hp.two_le
    omega

/-- **Density-threshold sharpness in `ZMod 5`**: any constant `c > 0` validating Freiman
`3`-rectification in `ZMod p` for sets of doubling at most `lam = 2` must satisfy `c ≤ 3 / 5`. -/
theorem not_freiman_rectification_above_three_fifths {c : ℝ}
    (hc : ∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
      (#A : ℝ) < c * (p : ℝ) → (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) →
      ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ), IsAddFreimanIso 3 (A : Set (ZMod p)) (Z : Set ℤ) φ) :
    c ≤ 3 / 5 := by
  by_contra! hgt
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let A : Finset (ZMod 5) := {0, 1, 2}
  have hcard_nat : #A = 3 := by decide
  have hcard : (#A : ℝ) = 3 := by exact_mod_cast hcard_nat
  have hAp : (#A : ℝ) < c * ((5 : ℕ) : ℝ) := by rw [hcard]; norm_num; linarith
  have hAA : (#(A + A) : ℝ) ≤ 2 * (#A : ℝ) := by
    have hnat : #(A + A) ≤ 2 * #A := by decide
    exact_mod_cast hnat
  obtain ⟨Z, φ, hφ⟩ := hc A hAp hAA
  exact ZMod.not_exists_isAddFreimanIso_three_int_five ⟨(Z : Set ℤ), φ, hφ⟩

end UnconditionalBaseCasesAndSharpness

section FreimanRectificationTheorem

private theorem exists_bucket_isAddFreimanIso_two {p : ℕ} [Fact p.Prime] {A : Finset (ZMod p)}
    (hA : A.Nonempty) :
    ∃ A₁ ⊆ A, A₁.Nonempty ∧ #A ≤ 2 * #A₁ ∧
      IsAddFreimanIso 2 (A₁ : Set (ZMod p))
        ((A₁.image fun a : ZMod p ↦ (a.val : ℤ)) : Set ℤ) (fun a : ZMod p ↦ (a.val : ℤ)) := by
  let B₀ : Finset (ZMod p) := A.filter fun a ↦ 2 * a.val < p
  let B₁ : Finset (ZMod p) := A.filter fun a ↦ p ≤ 2 * a.val
  have hcover : A ⊆ B₀ ∪ B₁ := fun a ha ↦ Finset.mem_union.mpr <| by
    by_cases h : 2 * a.val < p
    · exact Or.inl (Finset.mem_filter.mpr ⟨ha, h⟩)
    · exact Or.inr (Finset.mem_filter.mpr ⟨ha, Nat.le_of_not_lt h⟩)
  have hcard_sum : #A ≤ #B₀ + #B₁ := (Finset.card_le_card hcover).trans (Finset.card_union_le B₀ B₁)
  let A₁ : Finset (ZMod p) := if #B₁ ≤ #B₀ then B₀ else B₁
  have hA₁_sub : A₁ ⊆ A := by
    dsimp only [A₁]
    split_ifs <;> exact Finset.filter_subset _ _
  have hA_le : #A ≤ 2 * #A₁ := by
    dsimp only [A₁]
    split_ifs <;> omega
  have hA₁_ne : A₁.Nonempty := Finset.card_pos.mp (by have := hA.card_pos; omega)
  have hdiff_lt : ∀ ⦃a₁ a₂ b₁ b₂ : ZMod p⦄, a₁ ∈ A₁ → a₂ ∈ A₁ → b₁ ∈ A₁ → b₂ ∈ A₁ →
      |((a₁.val : ℤ) + (a₂.val : ℤ)) - ((b₁.val : ℤ) + (b₂.val : ℤ))| < (p : ℤ) := by
    intro a₁ a₂ b₁ b₂ ha₁ ha₂ hb₁ hb₂
    dsimp only [A₁] at ha₁ ha₂ hb₁ hb₂
    split_ifs at ha₁ ha₂ hb₁ hb₂
    · have ha₁v := (Finset.mem_filter.mp ha₁).2
      have ha₂v := (Finset.mem_filter.mp ha₂).2
      have hb₁v := (Finset.mem_filter.mp hb₁).2
      have hb₂v := (Finset.mem_filter.mp hb₂).2
      rw [abs_lt]
      omega
    · have ha₁lo := (Finset.mem_filter.mp ha₁).2
      have ha₂lo := (Finset.mem_filter.mp ha₂).2
      have hb₁lo := (Finset.mem_filter.mp hb₁).2
      have hb₂lo := (Finset.mem_filter.mp hb₂).2
      have ha₁hi := _root_.ZMod.val_lt a₁
      have ha₂hi := _root_.ZMod.val_lt a₂
      have hb₁hi := _root_.ZMod.val_lt b₁
      have hb₂hi := _root_.ZMod.val_lt b₂
      rw [abs_lt]
      omega
  let φ₀ : ZMod p → ℤ := fun a ↦ (a.val : ℤ)
  have hbij : Set.BijOn φ₀ (A₁ : Set (ZMod p)) ((A₁.image φ₀) : Set ℤ) := by
    refine ⟨fun a ha ↦ Finset.mem_coe.mpr (Finset.mem_image_of_mem φ₀ (Finset.mem_coe.mp ha)),
      fun a _ b _ h ↦ _root_.ZMod.val_injective p (Int.ofNat.inj h), fun z hz ↦ ?_⟩
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp hz)
    exact ⟨a, Finset.mem_coe.mpr ha, rfl⟩
  refine ⟨A₁, hA₁_sub, hA₁_ne, hA_le, hbij, fun m₁ m₂ hm₁ hm₂ hc₁ hc₂ ↦ ?_⟩
  obtain ⟨a₁, a₂, rfl⟩ := Multiset.card_eq_two.mp hc₁
  obtain ⟨b₁, b₂, rfl⟩ := Multiset.card_eq_two.mp hc₂
  have ha₁ : a₁ ∈ A₁ := Finset.mem_coe.mp (hm₁ (by simp))
  have ha₂ : a₂ ∈ A₁ := Finset.mem_coe.mp (hm₁ (by simp))
  have hb₁ : b₁ ∈ A₁ := Finset.mem_coe.mp (hm₂ (by simp))
  have hb₂ : b₂ ∈ A₁ := Finset.mem_coe.mp (hm₂ (by simp))
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.sum_cons, Multiset.sum_singleton]
  constructor
  · intro heq
    have hcast := congrArg (Int.cast : ℤ → ZMod p) heq
    simpa only [Int.cast_add, Int.cast_natCast, _root_.ZMod.natCast_zmod_val] using hcast
  · intro heq
    let d : ℤ := ((a₁.val : ℤ) + (a₂.val : ℤ)) - ((b₁.val : ℤ) + (b₂.val : ℤ))
    have hd_mod : (d : ZMod p) = 0 := by
      dsimp only [d]
      simp only [Int.cast_sub, Int.cast_add, Int.cast_natCast, _root_.ZMod.natCast_zmod_val]
      rw [heq, sub_self]
    have hdvd : p ∣ d.natAbs :=
      Int.natCast_dvd.mp ((_root_.ZMod.intCast_zmod_eq_zero_iff_dvd d p).mp hd_mod)
    have hlt : d.natAbs < p := by
      have h1 := hdiff_lt ha₁ ha₂ hb₁ hb₂
      change |d| < (p : ℤ) at h1
      rw [Int.abs_eq_natAbs] at h1
      exact Int.ofNat_lt.mp h1
    have hd0 : d = 0 := Int.natAbs_eq_zero.mp (Nat.eq_zero_of_dvd_of_lt hdvd hlt)
    exact sub_eq_zero.mp hd0

private noncomputable def catCentered {G : Type*}
    (P Q : _root_.AddCommGroup.CenteredProgression G) :
    _root_.AddCommGroup.CenteredProgression G :=
  ⟨P.dim + Q.dim, Fin.addCases P.step Q.step, Fin.addCases P.length Q.length⟩

private theorem catCentered_volume {G : Type*}
    (P Q : _root_.AddCommGroup.CenteredProgression G) :
    (catCentered P Q).volume = P.volume * Q.volume := by
  rw [_root_.AddCommGroup.CenteredProgression.volume_def,
    _root_.AddCommGroup.CenteredProgression.volume_def,
    _root_.AddCommGroup.CenteredProgression.volume_def]
  change (∏ j : Fin (P.dim + Q.dim), (2 * Fin.addCases P.length Q.length j + 1)) =
    (∏ j : Fin P.dim, (2 * P.length j + 1)) * (∏ j : Fin Q.dim, (2 * Q.length j + 1))
  rw [Fin.prod_univ_add]
  congr 1 <;> refine Finset.prod_congr rfl fun i _ ↦ ?_
  · simp [Fin.addCases_left]
  · simp [Fin.addCases_right]

private theorem add_toFinset_subset_catCentered {G : Type*} [AddCommGroup G] [DecidableEq G]
    (P Q : _root_.AddCommGroup.CenteredProgression G) :
    P.toFinset + Q.toFinset ⊆ (catCentered P Q).toFinset := by
  intro x hx
  obtain ⟨a, ha, b, hb, rfl⟩ := Finset.mem_add.mp hx
  obtain ⟨ℓ₁, hℓ₁, rfl⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp ha
  obtain ⟨ℓ₂, hℓ₂, rfl⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp hb
  let ℓ : Fin (P.dim + Q.dim) → ℤ := Fin.addCases ℓ₁ ℓ₂
  have hℓ : ∀ k, |ℓ k| ≤ ((catCentered P Q).length k : ℤ) := fun k ↦ by
    induction k using Fin.addCases with
    | left i => simpa [ℓ, catCentered, Fin.addCases_left] using hℓ₁ i
    | right j => simpa [ℓ, catCentered, Fin.addCases_right] using hℓ₂ j
  have hev : (catCentered P Q).eval ℓ = P.eval ℓ₁ + Q.eval ℓ₂ := by
    unfold catCentered
    rw [_root_.AddCommGroup.CenteredProgression.eval_def,
      _root_.AddCommGroup.CenteredProgression.eval_def,
      _root_.AddCommGroup.CenteredProgression.eval_def, Fin.sum_univ_add]
    congr 1 <;> refine Finset.sum_congr rfl fun i _ ↦ ?_
    · simp [ℓ, Fin.addCases_left]
    · simp [ℓ, Fin.addCases_right]
  exact hev ▸ _root_.AddCommGroup.CenteredProgression.eval_mem_toFinset hℓ

private theorem exists_centered_cover_finset {G : Type*} [AddCommGroup G]
    (F : Finset G) :
    ∃ Q : _root_.AddCommGroup.CenteredProgression G,
      Q.dim = #F ∧ F ⊆ Q.toFinset ∧ Q.volume = 3 ^ #F := by
  let L := F.toList
  let Q : _root_.AddCommGroup.CenteredProgression G :=
    ⟨L.length, fun i ↦ L[i], fun _ ↦ 1⟩
  refine ⟨Q, F.length_toList, fun f hf ↦ ?_, ?_⟩
  · obtain ⟨i, hi⟩ := List.mem_iff_get.mp (Finset.mem_toList.mpr hf)
    let ℓ : Fin Q.dim → ℤ := Pi.single i 1
    have hℓ : ∀ j, |ℓ j| ≤ (Q.length j : ℤ) := fun j ↦ by
      by_cases hj : j = i <;> simp [ℓ, Q, hj]
    have hev : Q.eval ℓ = f := by
      rw [_root_.AddCommGroup.CenteredProgression.eval_def,
        Finset.sum_eq_single i (fun b _ hb ↦ by simp [ℓ, hb])
          (fun h ↦ absurd (Finset.mem_univ i) h)]
      simpa [ℓ, Q] using hi
    exact hev ▸ _root_.AddCommGroup.CenteredProgression.eval_mem_toFinset hℓ
  · rw [_root_.AddCommGroup.CenteredProgression.volume_def]
    simp [Q, L, F.length_toList]

/-- **Freiman's Rectification Principle in `ZMod p`** (G. A. Freiman, *Foundations of a
Structural Theory of Set Addition*, Transl. Math. Monogr. **37**, Amer. Math. Soc., Providence,
1973; Y. Bilu, V. Lev, and I. Z. Ruzsa, "Rectification principles in additive number theory",
*Discrete Comput. Geom.* **19** (1998), 343–353): for every real `lam > 0` and integer `s : ℕ`,
there exists `c > 0` such that every prime `p` and subset `A ⊆ ZMod p` satisfying `#A < c * p` and
`#(A + A) ≤ lam * #A` admits a finite subset `Z ⊆ ℤ` and a Freiman `s`-isomorphism
`φ : ZMod p → ℤ` between `A` and `Z`. -/
theorem freiman_rectification (lam : ℝ) (s : ℕ) (hlam : 0 < lam) :
    ∃ c : ℝ, 0 < c ∧
      ∀ {p : ℕ} [Fact p.Prime] (A : Finset (ZMod p)),
        (#A : ℝ) < c * (p : ℝ) → (#(A + A) : ℝ) ≤ lam * (#A : ℝ) →
        ∃ (Z : Finset ℤ) (φ : ZMod p → ℤ),
          IsAddFreimanIso s (A : Set (ZMod p)) (Z : Set ℤ) φ := by
  by_cases hs1 : s ≤ 1
  · exact ⟨1, zero_lt_one, fun A _ _ ↦
      exists_isAddFreimanIso_int_small_card_or_order A (Or.inl hs1)⟩
  by_cases hlam1 : lam < 1
  · refine ⟨1, zero_lt_one, fun {p} _ A _ hAA ↦ ?_⟩
    rcases A.eq_empty_or_nonempty with rfl | hA
    · exact exists_isAddFreimanIso_int_small_card_or_order ∅ (Or.inr (by simp))
    · have hle : (#A : ℝ) ≤ (#(A + A) : ℝ) :=
        Nat.cast_le.mpr (Finset.card_le_card_add_left hA)
      have hpos : (0 : ℝ) < (#A : ℝ) := Nat.cast_pos.mpr hA.card_pos
      have hlt : lam * (#A : ℝ) < (#A : ℝ) := by nlinarith
      linarith
  have hs2 : 2 ≤ s := Nat.lt_of_not_ge hs1
  have hs_pos : 1 ≤ s := by omega
  have hlam_ge : 1 ≤ lam := not_lt.mp hlam1
  let D₀ : ℕ := Nat.floor (2 * lam) + _root_.AddCommGroup.freimanDimBound (2 * lam)
  let C₀ : ℝ :=
    (3 : ℝ) ^ Nat.floor (2 * lam) * _root_.AddCommGroup.freimanCenteredVolBound (2 * lam)
  have hC₀_pos : 0 < C₀ := by
    have := _root_.AddCommGroup.freimanCenteredVolBound_pos (2 * lam)
    positivity
  let M_bd : ℝ := (s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s D₀ : ℝ) * C₀
  have hM_bd_pos : 0 < M_bd := by
    have h1 := PaperLib.AddCommGroup.one_le_modCompressionBound s D₀
    positivity
  let c : ℝ := 1 / (M_bd + 1)
  refine ⟨c, by positivity, fun {p} hp A hAp hAA ↦ ?_⟩
  by_cases hA1 : #A ≤ 1
  · exact exists_isAddFreimanIso_int_small_card_or_order A (Or.inr hA1)
  have hA_ne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨A₁, hA₁_sub, hA₁_ne, hA_le, hiso₀⟩ := exists_bucket_isAddFreimanIso_two hA_ne
  let φ₀ : ZMod p → ℤ := fun a ↦ (a.val : ℤ)
  let Z₁ : Finset ℤ := A₁.image φ₀
  have hZ₁_ne : Z₁.Nonempty := hA₁_ne.image φ₀
  have hZ₁_card : #Z₁ = #A₁ := Finset.card_image_of_injOn hiso₀.bijOn.injOn
  have hZ₁_add_le : #(Z₁ + Z₁) ≤ #(A₁ + A₁) := by
    refine Finset.card_le_card_of_injOn (Int.cast : ℤ → ZMod p)
      (fun z hz ↦ ?_) (fun z₁ hz₁ z₂ hz₂ heq ↦ ?_)
    · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp hz
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hw₂
      have hcast : ((φ₀ a₁ + φ₀ a₂ : ℤ) : ZMod p) = a₁ + a₂ := by
        simp only [φ₀, Int.cast_add, Int.cast_natCast, _root_.ZMod.natCast_zmod_val]
      exact Finset.mem_coe.mpr (hcast ▸ Finset.add_mem_add ha₁ ha₂)
    · obtain ⟨w₁, hw₁, w₂, hw₂, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hz₁)
      obtain ⟨a₁, ha₁, rfl⟩ := Finset.mem_image.mp hw₁
      obtain ⟨a₂, ha₂, rfl⟩ := Finset.mem_image.mp hw₂
      obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Finset.mem_add.mp (Finset.mem_coe.mp hz₂)
      obtain ⟨b₁, hb₁, rfl⟩ := Finset.mem_image.mp hu₁
      obtain ⟨b₂, hb₂, rfl⟩ := Finset.mem_image.mp hu₂
      have hcast : a₁ + a₂ = b₁ + b₂ := by
        have := heq
        simp only [φ₀, Int.cast_add, Int.cast_natCast, _root_.ZMod.natCast_zmod_val] at this
        exact this
      exact (hiso₀.add_eq_add (Finset.mem_coe.mpr ha₁) (Finset.mem_coe.mpr ha₂)
        (Finset.mem_coe.mpr hb₁) (Finset.mem_coe.mpr hb₂)).mpr hcast
  have hZ₁_doub : (#(Z₁ + Z₁) : ℝ) ≤ (2 * lam) * (#Z₁ : ℝ) := by
    have h1 : (#(Z₁ + Z₁) : ℝ) ≤ (#(A + A) : ℝ) :=
      Nat.cast_le.mpr
        (hZ₁_add_le.trans (Finset.card_le_card (Finset.add_subset_add hA₁_sub hA₁_sub)))
    have h2 : (#A : ℝ) ≤ 2 * (#Z₁ : ℝ) := by
      rw [hZ₁_card]
      exact_mod_cast hA_le
    calc
      (#(Z₁ + Z₁) : ℝ) ≤ (#(A + A) : ℝ) := h1
      _ ≤ lam * (#A : ℝ) := hAA
      _ ≤ lam * (2 * (#Z₁ : ℝ)) := mul_le_mul_of_nonneg_left h2 hlam.le
      _ = (2 * lam) * (#Z₁ : ℝ) := by ring
  obtain ⟨Q_Z, hQZ_dim, hQZ_prop, hQZ_sub, _, hQZ_card⟩ :=
    Finset.exists_proper_centeredProgression_of_doubling hZ₁_ne hZ₁_doub
  have hcov_bd : (#(A + A₁) : ℝ) ≤ (2 * lam) * (#A₁ : ℝ) := by
    have h1 : (#(A + A₁) : ℝ) ≤ (#(A + A) : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card (Finset.add_subset_add_left hA₁_sub))
    have h2 : (#A : ℝ) ≤ 2 * (#A₁ : ℝ) := by exact_mod_cast hA_le
    calc
      (#(A + A₁) : ℝ) ≤ (#(A + A) : ℝ) := h1
      _ ≤ lam * (#A : ℝ) := hAA
      _ ≤ lam * (2 * (#A₁ : ℝ)) := mul_le_mul_of_nonneg_left h2 hlam.le
      _ = (2 * lam) * (#A₁ : ℝ) := by ring
  obtain ⟨F, _, hF_card_real, hA_cov⟩ := Finset.ruzsa_covering_add hA₁_ne hcov_bd
  have hF_card : #F ≤ Nat.floor (2 * lam) := Nat.le_floor hF_card_real
  let Q_Z_mod : _root_.AddCommGroup.CenteredProgression (ZMod p) :=
    ⟨Q_Z.dim, fun j ↦ (Q_Z.step j : ZMod p), Q_Z.length⟩
  have hA₁_diff : A₁ - A₁ ⊆ Q_Z_mod.toFinset := by
    intro x hx
    obtain ⟨a₁, ha₁, a₂, ha₂, rfl⟩ := Finset.mem_sub.mp hx
    have hz_mem : φ₀ a₁ - φ₀ a₂ ∈ Q_Z.toFinset := hQZ_sub (Finset.sub_mem_sub
      (Finset.mem_image_of_mem φ₀ ha₁) (Finset.mem_image_of_mem φ₀ ha₂))
    obtain ⟨ℓ, hℓ, heval⟩ := _root_.AddCommGroup.CenteredProgression.mem_toFinset.mp hz_mem
    refine _root_.AddCommGroup.CenteredProgression.mem_toFinset.mpr ⟨ℓ, hℓ, ?_⟩
    have hcast := congrArg (Int.cast : ℤ → ZMod p) heval
    rw [_root_.AddCommGroup.CenteredProgression.eval_def] at hcast ⊢
    simp only [smul_eq_mul, Int.cast_sum, Int.cast_mul, Int.cast_sub, φ₀, Int.cast_natCast,
      _root_.ZMod.natCast_zmod_val] at hcast
    simpa [zsmul_eq_mul] using hcast
  obtain ⟨Q_F, hQF_dim, hF_sub_QF, hQF_vol⟩ := exists_centered_cover_finset F
  let Q₀ : _root_.AddCommGroup.CenteredProgression (ZMod p) := catCentered Q_F Q_Z_mod
  have hA_sub_Q₀ : A ⊆ Q₀.toFinset :=
    hA_cov.trans ((Finset.add_subset_add hF_sub_QF hA₁_diff).trans
      (add_toFinset_subset_catCentered Q_F Q_Z_mod))
  have hQ₀_dim : Q₀.dim ≤ D₀ := by
    dsimp only [Q₀, catCentered, Q_Z_mod, D₀]
    rw [hQF_dim]
    exact Nat.add_le_add hF_card hQZ_dim
  have hQ₀_vol_real : (Q₀.volume : ℝ) ≤ C₀ * (#A : ℝ) := by
    have hQZ_vol : (Q_Z_mod.volume : ℝ) = (#Q_Z.toFinset : ℝ) := by
      have hveq : Q_Z_mod.volume = Q_Z.volume := by
        simp [Q_Z_mod, _root_.AddCommGroup.CenteredProgression.volume_def]
      rw [hveq, ← hQZ_prop.card_toFinset_eq_volume]
    have hQZ_le : (Q_Z_mod.volume : ℝ) ≤
        _root_.AddCommGroup.freimanCenteredVolBound (2 * lam) * (#A : ℝ) := by
      rw [hQZ_vol]
      refine hQZ_card.trans (mul_le_mul_of_nonneg_left ?_
        (_root_.AddCommGroup.freimanCenteredVolBound_pos (2 * lam)).le)
      rw [hZ₁_card]
      exact_mod_cast (Finset.card_le_card hA₁_sub)
    have hpow : (3 : ℝ) ^ #F ≤ (3 : ℝ) ^ Nat.floor (2 * lam) :=
      pow_le_pow_right₀ (by norm_num) hF_card
    calc
      (Q₀.volume : ℝ) = (Q_F.volume : ℝ) * (Q_Z_mod.volume : ℝ) := by
        exact_mod_cast catCentered_volume Q_F Q_Z_mod
      _ = (3 : ℝ) ^ #F * (Q_Z_mod.volume : ℝ) := by rw [hQF_vol]; push_cast; rfl
      _ ≤ (3 : ℝ) ^ Nat.floor (2 * lam) *
          (_root_.AddCommGroup.freimanCenteredVolBound (2 * lam) * (#A : ℝ)) :=
        mul_le_mul hpow hQZ_le (Nat.cast_nonneg _) (by positivity)
      _ = C₀ * (#A : ℝ) := by dsimp only [C₀]; ring
  have hvol_real :
      ((s * PaperLib.AddCommGroup.modCompressionBound s Q₀.dim * Q₀.volume : ℕ) : ℝ) < (p : ℝ) := by
    have hmod_le :
        (PaperLib.AddCommGroup.modCompressionBound s Q₀.dim : ℝ) ≤
          (PaperLib.AddCommGroup.modCompressionBound s D₀ : ℝ) :=
      Nat.cast_le.mpr (PaperLib.AddCommGroup.modCompressionBound_mono le_rfl hQ₀_dim)
    have hbound1 :
        ((s * PaperLib.AddCommGroup.modCompressionBound s Q₀.dim * Q₀.volume : ℕ) : ℝ) ≤
          M_bd * (#A : ℝ) := by
      push_cast
      dsimp only [M_bd]
      have h1 : (s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s Q₀.dim : ℝ) ≤
          (s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s D₀ : ℝ) :=
        mul_le_mul_of_nonneg_left hmod_le (Nat.cast_nonneg _)
      calc
        (s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s Q₀.dim : ℝ) * (Q₀.volume : ℝ)
          ≤ ((s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s D₀ : ℝ)) * (C₀ * (#A : ℝ)) :=
          mul_le_mul h1 hQ₀_vol_real (Nat.cast_nonneg _) (by positivity)
        _ = (s : ℝ) * (PaperLib.AddCommGroup.modCompressionBound s D₀ : ℝ) * C₀ * (#A : ℝ) := by
          ring
    have hbound2 : M_bd * (#A : ℝ) < M_bd * (c * (p : ℝ)) :=
      mul_lt_mul_of_pos_left hAp hM_bd_pos
    have hbound3 : M_bd * (c * (p : ℝ)) ≤ (p : ℝ) := by
      have hp_nn : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg _
      have hmc : M_bd * c ≤ 1 := by
        dsimp only [c]
        rw [mul_one_div, div_le_one (by positivity)]
        linarith
      calc
        M_bd * (c * (p : ℝ)) = (M_bd * c) * (p : ℝ) := by ring
        _ ≤ 1 * (p : ℝ) := mul_le_mul_of_nonneg_right hmc hp_nn
        _ = (p : ℝ) := one_mul _
    exact hbound1.trans_lt (hbound2.trans_le hbound3)
  have hvol_nat : s * PaperLib.AddCommGroup.modCompressionBound s Q₀.dim * Q₀.volume ≤ p :=
    (Nat.cast_lt.mp hvol_real).le
  exact exists_isAddFreimanIso_int_of_centeredProgression Q₀ hs_pos hA_sub_Q₀ hvol_nat

end FreimanRectificationTheorem

end PaperLib.ZMod
