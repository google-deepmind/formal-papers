module

public import PaperLib.Analysis.Complex.NonarchimedeanNevanlinna.Coprime
public import TauCeti.RingTheory.PowerSeries.Entire.Basic

/-!
# Local Orders, Zeros, and Poles of Non-Archimedean Meromorphic Functions

This module defines the vanishing order `entireOrder h z` of an entire power series, the divisor
order `divOrder f z : ℤ`, the zero order `zeroOrder f z : ℕ`, and the pole order
`poleOrder f z : ℕ` of a non-Archimedean meromorphic function `f : MeromorphicFun K` at `z : K`,
together with their ultrametric and algebraic calculus and the theorem that a nonzero meromorphic
function with zero divisor order everywhere is a nonzero constant.

## Main declarations

* `PaperLib.NonarchimedeanNevanlinna.entireOrder`: order of vanishing of an entire power series at
  `z`.
* `PaperLib.NonarchimedeanNevanlinna.divOrder`, `PaperLib.NonarchimedeanNevanlinna.zeroOrder`,
  `PaperLib.NonarchimedeanNevanlinna.poleOrder`: divisor, zero, and pole orders of a meromorphic
  function.
* `PaperLib.NonarchimedeanNevanlinna.zeroOrder_of_coprime`,
  `PaperLib.NonarchimedeanNevanlinna.poleOrder_of_coprime`: identification of zero and pole orders
  with numerator and denominator orders in a common-zero-free representation.
* `PaperLib.NonarchimedeanNevanlinna.exists_const_of_forall_divOrder_eq_zero`: a nonzero
  meromorphic function without zeros or poles in `K` is a nonzero constant.

## References

* Ta Thi Hoai An, Nguyen Viet Phuong, *Non-Archimedean second main theorem sharing small
  functions*, arXiv:2111.08917 (2021) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib.NonarchimedeanNevanlinna

open Filter PowerSeries
open scoped Topology

section EntireOrderBasic

variable {K : Type*} [NormedField K]

/-- Order of vanishing of an entire power series `h` at `z : K` (defaulting to `0` when `h = 0`). -/
noncomputable def entireOrder (h : PowerSeries.IsEntire.subring K) (z : K) : ℕ :=
  (PowerSeries.taylor z (h : K⟦X⟧)).order.toNat

/-- Unfolding of `entireOrder`. -/
theorem entireOrder_def (h : PowerSeries.IsEntire.subring K) (z : K) :
    entireOrder h z = (PowerSeries.taylor z (h : K⟦X⟧)).order.toNat := by
  rfl

/-- `entireOrder 0 z = 0`. -/
@[simp]
theorem entireOrder_zero (z : K) : entireOrder (0 : PowerSeries.IsEntire.subring K) z = 0 := by
  simp [entireOrder]

/-- `entireOrder 1 z = 0`. -/
@[simp]
theorem entireOrder_one (z : K) : entireOrder (1 : PowerSeries.IsEntire.subring K) z = 0 := by
  simp [entireOrder]

/-- `entireOrder` of a constant series is `0`. -/
@[simp]
theorem entireOrder_algebraMap (c : K) (z : K) :
    entireOrder ⟨PowerSeries.C c,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ z = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp [entireOrder]
  · have h0 : (PowerSeries.taylor z (PowerSeries.C c)).order = 0 := by
      simpa using (PowerSeries.order_eq_nat (n := 0)).mpr
        ⟨by simp [hc], fun i hi ↦ absurd hi i.not_lt_zero⟩
    simp [entireOrder, h0]

end EntireOrderBasic

section LocalOrders

variable {K : Type*} [NormedField K] [CompleteSpace K]

/-- For nonzero `h`, `(entireOrder h z : ℕ∞)` equals `(taylor z h).order`. -/
theorem coe_entireOrder {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (z : K) :
    (entireOrder h z : ℕ∞) = (PowerSeries.taylor z (h : K⟦X⟧)).order := by
  rw [entireOrder, ENat.natCast_toNat_eq_self, ne_eq, PowerSeries.order_eq_top]
  exact ((isEntire_coe h).taylor_eq_zero_iff z).not.mpr (Subtype.coe_ne_coe.mpr hh)

/-- For nonzero `h`, `0 < entireOrder h z ↔ h.evalAt z = 0`. -/
theorem entireOrder_pos_iff {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (z : K) :
    0 < entireOrder h z ↔ (h : K⟦X⟧).evalAt z = 0 := by
  rw [← Nat.cast_pos (α := ℕ∞), coe_entireOrder hh z, ← PowerSeries.constantCoeff_taylor,
    ← PowerSeries.order_ne_zero_iff_constCoeff_eq_zero, pos_iff_ne_zero]

/-- For nonzero `h`, `entireOrder h z = 0 ↔ h.evalAt z ≠ 0`. -/
theorem entireOrder_eq_zero_iff {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (z : K) :
    entireOrder h z = 0 ↔ (h : K⟦X⟧).evalAt z ≠ 0 := by
  have hpos := (entireOrder_pos_iff hh z).not
  rw [not_lt, Nat.le_zero] at hpos
  exact hpos

/-- Additivity of `entireOrder` on products of nonzero entire series. -/
theorem entireOrder_mul {h₁ h₂ : PowerSeries.IsEntire.subring K} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (z : K) : entireOrder (h₁ * h₂) z = entireOrder h₁ z + entireOrder h₂ z := by
  apply Nat.cast_injective (R := ℕ∞)
  rw [Nat.cast_add, coe_entireOrder (mul_ne_zero hh₁ hh₂) z, coe_entireOrder hh₁ z,
    coe_entireOrder hh₂ z, Subring.coe_mul, (isEntire_coe h₁).taylor_mul (isEntire_coe h₂) z,
    PowerSeries.order_mul]

/-- Ultrametric inequality for `entireOrder` on sums of entire series. -/
theorem entireOrder_add_ge {h₁ h₂ : PowerSeries.IsEntire.subring K} (hh₁ : h₁ ≠ 0) (hh₂ : h₂ ≠ 0)
    (hadd : h₁ + h₂ ≠ 0) (z : K) :
    min (entireOrder h₁ z) (entireOrder h₂ z) ≤ entireOrder (h₁ + h₂) z := by
  have hmin_cast :
      ((min (entireOrder h₁ z) (entireOrder h₂ z) : ℕ) : ℕ∞) =
        min (entireOrder h₁ z : ℕ∞) (entireOrder h₂ z : ℕ∞) :=
    (Nat.mono_cast (α := ℕ∞)).map_min
  have hadd_coe : ((h₁ + h₂ : PowerSeries.IsEntire.subring K) : K⟦X⟧) =
      (h₁ : K⟦X⟧) + (h₂ : K⟦X⟧) := rfl
  rw [← Nat.cast_le (α := ℕ∞), hmin_cast, coe_entireOrder hh₁ z, coe_entireOrder hh₂ z,
    coe_entireOrder hadd z, hadd_coe, (isEntire_coe h₁).taylor_add (isEntire_coe h₂) z]
  exact PowerSeries.min_order_le_order_add _ _

/-- Negation preserves `entireOrder`. -/
@[simp]
theorem entireOrder_neg (h : PowerSeries.IsEntire.subring K) (z : K) :
    entireOrder (-h) z = entireOrder h z := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · apply Nat.cast_injective (R := ℕ∞)
    have hneg : ((-h : PowerSeries.IsEntire.subring K) : K⟦X⟧) = -(h : K⟦X⟧) := rfl
    rw [coe_entireOrder (neg_ne_zero.mpr hh) z, coe_entireOrder hh z, hneg,
      ← neg_one_smul K (h : K⟦X⟧), (isEntire_coe h).taylor_smul (-1) z, neg_one_smul,
      PowerSeries.order_neg]

/-- Ultrametric equality for `entireOrder` when two entire series have distinct orders at `z`. -/
theorem entireOrder_add_eq_min {h₁ h₂ : PowerSeries.IsEntire.subring K} (hh₁ : h₁ ≠ 0)
    (hh₂ : h₂ ≠ 0) (z : K) (hne : entireOrder h₁ z ≠ entireOrder h₂ z) :
    entireOrder (h₁ + h₂) z = min (entireOrder h₁ z) (entireOrder h₂ z) := by
  have hadd : h₁ + h₂ ≠ 0 := by
    intro h0
    have h12 : h₁ = -h₂ := eq_neg_of_add_eq_zero_left h0
    exact hne (by rw [h12, entireOrder_neg])
  wlog hlt : entireOrder h₁ z < entireOrder h₂ z generalizing h₁ h₂
  · rw [add_comm, min_comm]
    exact this hh₂ hh₁ hne.symm (by rwa [add_comm]) (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  rw [min_eq_left hlt.le]
  refine le_antisymm ?_
    ((min_eq_left hlt.le).symm.trans_le (entireOrder_add_ge hh₁ hh₂ hadd z))
  by_contra! hgt
  have hneg₂ : -h₂ ≠ 0 := neg_ne_zero.mpr hh₂
  have hsub1 : (h₁ + h₂) + (-h₂) = h₁ := add_neg_cancel_right h₁ h₂
  have hmin := entireOrder_add_ge hadd hneg₂ (by rwa [hsub1]) z
  rw [hsub1, entireOrder_neg] at hmin
  omega

end LocalOrders

section DivOrderDef

variable {K : Type*} [NormedField K]

/-- Pair-level divisor order `(h, g) ↦ ord_z(h) - ord_z(g)` (returning `0` when `h = 0`). -/
noncomputable def divOrderPair (z : K) (h : PowerSeries.IsEntire.subring K)
    (g : nonZeroDivisors (PowerSeries.IsEntire.subring K)) : ℤ := by
  classical
  exact if h = 0 then 0 else
    (entireOrder h z : ℤ) - (entireOrder (g : PowerSeries.IsEntire.subring K) z : ℤ)

private theorem divOrderPair_eq_zero {z : K} {h : PowerSeries.IsEntire.subring K} (hh : h = 0)
    (g : nonZeroDivisors (PowerSeries.IsEntire.subring K)) : divOrderPair z h g = 0 := by
  classical
  rw [divOrderPair, ite_eq_left hh]

private theorem divOrderPair_eq_sub {z : K} {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0)
    (g : nonZeroDivisors (PowerSeries.IsEntire.subring K)) :
    divOrderPair z h g =
      (entireOrder h z : ℤ) - (entireOrder (g : PowerSeries.IsEntire.subring K) z : ℤ) := by
  classical
  rw [divOrderPair, ite_eq_right hh]

/-- Well-definedness of `divOrderPair` under fraction-ring equivalence. -/
theorem divOrder_lift_wd [CompleteSpace K] (z : K) {h₁ h₂ : PowerSeries.IsEntire.subring K}
    {g₁ g₂ : nonZeroDivisors (PowerSeries.IsEntire.subring K)}
    (heq : Localization.r (nonZeroDivisors (PowerSeries.IsEntire.subring K))
      (h₁, g₁) (h₂, g₂)) :
    divOrderPair z h₁ g₁ = divOrderPair z h₂ g₂ := by
  classical
  obtain ⟨c, hmul⟩ := Localization.r_iff_exists.mp heq
  have hc0 : (c : PowerSeries.IsEntire.subring K) ≠ 0 :=
    mem_nonZeroDivisors_iff_ne_zero.mp c.property
  have hmul' : h₁ * (g₂ : PowerSeries.IsEntire.subring K) =
      h₂ * (g₁ : PowerSeries.IsEntire.subring K) := by
    simpa [mul_comm] using mul_left_cancel₀ hc0 hmul
  by_cases hh₁ : h₁ = 0
  · have hh₂ : h₂ = 0 := by
      subst hh₁
      rw [zero_mul, eq_comm, mul_eq_zero] at hmul'
      exact hmul'.resolve_right (mem_nonZeroDivisors_iff_ne_zero.mp g₁.property)
    rw [divOrderPair_eq_zero hh₁, divOrderPair_eq_zero hh₂]
  · have hg₁ : (g₁ : PowerSeries.IsEntire.subring K) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp g₁.property
    have hg₂ : (g₂ : PowerSeries.IsEntire.subring K) ≠ 0 :=
      mem_nonZeroDivisors_iff_ne_zero.mp g₂.property
    have hh₂ : h₂ ≠ 0 := by
      intro hh₂
      rw [hh₂, zero_mul, mul_eq_zero] at hmul'
      rcases hmul' with h1 | h2
      · exact hh₁ h1
      · exact hg₂ h2
    rw [divOrderPair_eq_sub hh₁, divOrderPair_eq_sub hh₂]
    have hord := congrArg (fun u : PowerSeries.IsEntire.subring K ↦ entireOrder u z) hmul'
    rw [entireOrder_mul hh₁ hg₂ z, entireOrder_mul hh₂ hg₁ z] at hord
    omega

/-- Divisor order `ord_z(f) ∈ ℤ` of a meromorphic function `f` at `z : K` (defaulting to `0` at
`f = 0`). -/
noncomputable def divOrder [CompleteSpace K] (f : MeromorphicFun K) (z : K) : ℤ :=
  Localization.liftOn (f : FractionRing (PowerSeries.IsEntire.subring K))
    (divOrderPair z) (divOrder_lift_wd z)

end DivOrderDef

section MeromorphicOrders

variable {K : Type*} [NormedField K] [CompleteSpace K]

/-- Zero order `ord_z⁺(f) = max(ord_z(f), 0)` of a meromorphic function `f` at `z : K`. -/
noncomputable def zeroOrder (f : MeromorphicFun K) (z : K) : ℕ :=
  (divOrder f z).toNat

/-- Pole order `ord_z⁻(f) = max(-ord_z(f), 0)` of a meromorphic function `f` at `z : K`. -/
noncomputable def poleOrder (f : MeromorphicFun K) (z : K) : ℕ :=
  (-divOrder f z).toNat

/-- Unfolding of `zeroOrder`. -/
theorem zeroOrder_def (f : MeromorphicFun K) (z : K) : zeroOrder f z = (divOrder f z).toNat := by
  rfl

/-- Unfolding of `poleOrder`. -/
theorem poleOrder_def (f : MeromorphicFun K) (z : K) : poleOrder f z = (-divOrder f z).toNat := by
  rfl

/-- `divOrder 0 z = 0`. -/
@[simp]
theorem divOrder_zero (z : K) : divOrder (0 : MeromorphicFun K) z = 0 := by
  have hmk : ((0 : MeromorphicFun K) : FractionRing (PowerSeries.IsEntire.subring K)) =
      Localization.mk 0 1 := by
    rw [Localization.mk_zero]
    rfl
  rw [divOrder, hmk, Localization.liftOn_mk, divOrderPair_eq_zero rfl]

/-- Evaluation of `divOrder` on `ofEntire h / ofEntire g` for nonzero `h, g`. -/
theorem divOrder_ofEntire_div {h g : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (hg : g ≠ 0)
    (z : K) :
    divOrder (ofEntire K h / ofEntire K g) z = (entireOrder h z : ℤ) - (entireOrder g z : ℤ) := by
  rw [divOrder, ofEntire_div_eq_mk h g hg, Localization.liftOn_mk, divOrderPair_eq_sub hh]

/-- `divOrder` of a nonzero entire function `ofEntire h` equals `entireOrder h z`. -/
theorem divOrder_ofEntire {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (z : K) :
    divOrder (ofEntire K h) z = entireOrder h z := by
  have h1 : ofEntire K h = ofEntire K h / ofEntire K 1 := by simp
  rw [h1, divOrder_ofEntire_div hh one_ne_zero z, entireOrder_one, Nat.cast_zero, sub_zero]

/-- `divOrder 1 z = 0`. -/
@[simp]
theorem divOrder_one (z : K) : divOrder (1 : MeromorphicFun K) z = 0 := by
  have h1 : (1 : MeromorphicFun K) = ofEntire K 1 := (map_one _).symm
  rw [h1, divOrder_ofEntire one_ne_zero z, entireOrder_one, Nat.cast_zero]

/-- `divOrder` of a constant meromorphic function is `0`. -/
@[simp]
theorem divOrder_algebraMap (c : K) (z : K) :
    divOrder (algebraMap K (MeromorphicFun K) c) z = 0 := by
  rcases eq_or_ne c 0 with rfl | hc
  · simp
  · have hc0 : (⟨PowerSeries.C c,
        PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C c)⟩ :
        PowerSeries.IsEntire.subring K) ≠ 0 := by
      intro h
      have hval := congrArg Subtype.val h
      rw [ZeroMemClass.coe_zero, ← map_zero PowerSeries.C] at hval
      exact hc (PowerSeries.C_injective hval)
    rw [algebraMap_eq_ofEntire, divOrder_ofEntire hc0 z, entireOrder_algebraMap, Nat.cast_zero]

/-- Additivity of `divOrder` on nonzero meromorphic products. -/
theorem divOrder_mul {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (z : K) :
    divOrder (f * g) z = divOrder f z + divOrder g z := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hh₁ : h₁ ≠ 0 := by rintro rfl; exact hf (by simp)
      have hh₂ : h₂ ≠ 0 := by rintro rfl; exact hg (by simp)
      have hmul : (ofEntire K h₁ / ofEntire K g₁) * (ofEntire K h₂ / ofEntire K g₂) =
          ofEntire K (h₁ * h₂) / ofEntire K (g₁ * g₂) := by
        rw [map_mul, map_mul]
        ring
      rw [hmul, divOrder_ofEntire_div (mul_ne_zero hh₁ hh₂) (mul_ne_zero hg₁ hg₂) z,
        divOrder_ofEntire_div hh₁ hg₁ z, divOrder_ofEntire_div hh₂ hg₂ z,
        entireOrder_mul hh₁ hh₂ z, entireOrder_mul hg₁ hg₂ z]
      push_cast
      ring

/-- Negation of `divOrder` under inversion. -/
@[simp]
theorem divOrder_inv (f : MeromorphicFun K) (z : K) : divOrder f⁻¹ z = -divOrder f z := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have h := divOrder_mul (inv_ne_zero hf) hf z
    rw [inv_mul_cancel₀ hf, divOrder_one] at h
    omega

/-- Subtraction of `divOrder` under division of nonzero meromorphic functions. -/
theorem divOrder_div {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (z : K) :
    divOrder (f / g) z = divOrder f z - divOrder g z := by
  rw [div_eq_mul_inv, divOrder_mul hf (inv_ne_zero hg) z, divOrder_inv, sub_eq_add_neg]

/-- `divOrder` of natural-number powers. -/
@[simp]
theorem divOrder_pow (f : MeromorphicFun K) (n : ℕ) (z : K) :
    divOrder (f ^ n) z = n * divOrder f z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rcases eq_or_ne f 0 with rfl | hf
    · simp
    · rw [pow_succ, divOrder_mul (pow_ne_zero n hf) hf z, ih]
      push_cast
      ring

/-- `divOrder` of integer powers. -/
@[simp]
theorem divOrder_zpow (f : MeromorphicFun K) (n : ℤ) (z : K) :
    divOrder (f ^ n) z = n * divOrder f z := by
  cases n with
  | ofNat n =>
    rw [Int.ofNat_eq_natCast, zpow_natCast, divOrder_pow]
  | negSucc n =>
    rw [zpow_negSucc, divOrder_inv, divOrder_pow, Int.negSucc_eq]
    push_cast
    ring

/-- Negation preserves `divOrder`. -/
@[simp]
theorem divOrder_neg (f : MeromorphicFun K) (z : K) : divOrder (-f) z = divOrder f z := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  · have hm : -f = algebraMap K (MeromorphicFun K) (-1) * f := by simp
    rw [hm, divOrder_mul (by simp) hf z, divOrder_algebraMap, zero_add]

/-- Ultrametric inequality for `divOrder` on sums of meromorphic functions. -/
theorem divOrder_add_ge {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f + g ≠ 0)
    (z : K) : min (divOrder f z) (divOrder g z) ≤ divOrder (f + g) z := by
  induction f using MeromorphicFun.induction_on with
  | H h₁ g₁ hg₁ =>
    induction g using MeromorphicFun.induction_on with
    | H h₂ g₂ hg₂ =>
      have hh₁ : h₁ ≠ 0 := by rintro rfl; exact hf (by simp)
      have hh₂ : h₂ ≠ 0 := by rintro rfl; exact hg (by simp)
      have hfg' : ofEntire K h₁ / ofEntire K g₁ + ofEntire K h₂ / ofEntire K g₂ ≠ 0 := hfg
      have hsum : ofEntire K h₁ / ofEntire K g₁ + ofEntire K h₂ / ofEntire K g₂ =
          ofEntire K (h₁ * g₂ + h₂ * g₁) / ofEntire K (g₁ * g₂) := by
        have hg1' : ofEntire K g₁ ≠ 0 := by simpa using hg₁
        have hg2' : ofEntire K g₂ ≠ 0 := by simpa using hg₂
        rw [map_add, map_mul, map_mul, map_mul]
        field_simp
      have hadd0 : h₁ * g₂ + h₂ * g₁ ≠ 0 := by
        intro h0
        apply hfg'
        rw [hsum, h0, map_zero, zero_div]
      rw [hsum, divOrder_ofEntire_div hadd0 (mul_ne_zero hg₁ hg₂) z,
        divOrder_ofEntire_div hh₁ hg₁ z, divOrder_ofEntire_div hh₂ hg₂ z,
        entireOrder_mul hg₁ hg₂ z]
      have hge := entireOrder_add_ge (mul_ne_zero hh₁ hg₂) (mul_ne_zero hh₂ hg₁) hadd0 z
      rw [entireOrder_mul hh₁ hg₂ z, entireOrder_mul hh₂ hg₁ z] at hge
      omega

/-- Ultrametric inequality for `divOrder` on differences of meromorphic functions. -/
theorem divOrder_sub_ge {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (hfg : f - g ≠ 0)
    (z : K) : min (divOrder f z) (divOrder g z) ≤ divOrder (f - g) z := by
  rw [sub_eq_add_neg]
  simpa using divOrder_add_ge hf (neg_ne_zero.mpr hg) (by rwa [← sub_eq_add_neg]) z

/-- Ultrametric equality for `divOrder` when two meromorphic functions have distinct orders. -/
theorem divOrder_add_eq_min {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (z : K)
    (hne : divOrder f z ≠ divOrder g z) :
    divOrder (f + g) z = min (divOrder f z) (divOrder g z) := by
  have hfg : f + g ≠ 0 := by
    intro h0
    have h12 : f = -g := eq_neg_of_add_eq_zero_left h0
    exact hne (by rw [h12, divOrder_neg])
  wlog hlt : divOrder f z < divOrder g z generalizing f g
  · rw [add_comm, min_comm]
    exact this hg hf hne.symm (by rwa [add_comm]) (lt_of_le_of_ne (le_of_not_gt hlt) hne.symm)
  rw [min_eq_left hlt.le]
  refine le_antisymm ?_
    ((min_eq_left hlt.le).symm.trans_le (divOrder_add_ge hf hg hfg z))
  by_contra! hgt
  have hneg : -g ≠ 0 := neg_ne_zero.mpr hg
  have hsub1 : (f + g) + (-g) = f := add_neg_cancel_right f g
  have hmin := divOrder_add_ge hfg hneg (by rwa [hsub1]) z
  rw [hsub1, divOrder_neg] at hmin
  omega

/-- Ultrametric equality for `divOrder` on differences with distinct orders. -/
theorem divOrder_sub_eq_min {f g : MeromorphicFun K} (hf : f ≠ 0) (hg : g ≠ 0) (z : K)
    (hne : divOrder f z ≠ divOrder g z) :
    divOrder (f - g) z = min (divOrder f z) (divOrder g z) := by
  rw [sub_eq_add_neg]
  exact (divOrder_add_eq_min hf (neg_ne_zero.mpr hg) z (by simpa using hne)).trans (by simp)

/-- Decomposition `divOrder f z = zeroOrder f z - poleOrder f z`. -/
theorem divOrder_eq_zeroOrder_sub_poleOrder (f : MeromorphicFun K) (z : K) :
    divOrder f z = (zeroOrder f z : ℤ) - (poleOrder f z : ℤ) := by
  rw [zeroOrder_def, poleOrder_def]
  omega

/-- Unconditional lower bound `-poleOrder f z ≤ divOrder f z` (including at `f = 0`). -/
theorem neg_poleOrder_le_divOrder (f : MeromorphicFun K) (z : K) :
    -(poleOrder f z : ℤ) ≤ divOrder f z := by
  rw [divOrder_eq_zeroOrder_sub_poleOrder]
  omega

/-- At every point `z`, either `zeroOrder f z = 0` or `poleOrder f z = 0`. -/
theorem zeroOrder_eq_zero_or_poleOrder_eq_zero (f : MeromorphicFun K) (z : K) :
    zeroOrder f z = 0 ∨ poleOrder f z = 0 := by
  rw [zeroOrder_def, poleOrder_def]
  omega

@[simp]
theorem zeroOrder_zero (z : K) : zeroOrder (0 : MeromorphicFun K) z = 0 := by
  simp [zeroOrder]

@[simp]
theorem zeroOrder_one (z : K) : zeroOrder (1 : MeromorphicFun K) z = 0 := by
  simp [zeroOrder]

@[simp]
theorem zeroOrder_algebraMap (c : K) (z : K) :
    zeroOrder (algebraMap K (MeromorphicFun K) c) z = 0 := by
  simp [zeroOrder]

@[simp]
theorem poleOrder_zero (z : K) : poleOrder (0 : MeromorphicFun K) z = 0 := by
  simp [poleOrder]

@[simp]
theorem poleOrder_one (z : K) : poleOrder (1 : MeromorphicFun K) z = 0 := by
  simp [poleOrder]

@[simp]
theorem poleOrder_algebraMap (c : K) (z : K) :
    poleOrder (algebraMap K (MeromorphicFun K) c) z = 0 := by
  simp [poleOrder]

@[simp]
theorem zeroOrder_inv (f : MeromorphicFun K) (z : K) : zeroOrder f⁻¹ z = poleOrder f z := by
  simp [zeroOrder, poleOrder]

@[simp]
theorem poleOrder_inv (f : MeromorphicFun K) (z : K) : poleOrder f⁻¹ z = zeroOrder f z := by
  simp [zeroOrder, poleOrder]

@[simp]
theorem zeroOrder_neg (f : MeromorphicFun K) (z : K) : zeroOrder (-f) z = zeroOrder f z := by
  simp [zeroOrder]

@[simp]
theorem poleOrder_neg (f : MeromorphicFun K) (z : K) : poleOrder (-f) z = poleOrder f z := by
  simp [poleOrder]

/-- For a common-zero-free representation `f = h / g` with `h ≠ 0` and `g ≠ 0`, `zeroOrder f z`
equals `entireOrder h z`. -/
theorem zeroOrder_of_coprime {h g : PowerSeries.IsEntire.subring K}
    (hh : h ≠ 0) (hg : g ≠ 0) (hc : AreCoprimeEntire h g) (z : K) :
    zeroOrder (ofEntire K h / ofEntire K g) z = entireOrder h z := by
  rw [zeroOrder_def, divOrder_ofEntire_div hh hg z]
  rcases (areCoprimeEntire_def h g).mp hc z with hz | hz
  · have he : entireOrder h z = 0 := (entireOrder_eq_zero_iff hh z).mpr hz
    omega
  · have he : entireOrder g z = 0 := (entireOrder_eq_zero_iff hg z).mpr hz
    omega

/-- For a common-zero-free representation `f = h / g` with `h ≠ 0` and `g ≠ 0`, `poleOrder f z`
equals `entireOrder g z`. -/
theorem poleOrder_of_coprime {h g : PowerSeries.IsEntire.subring K}
    (hh : h ≠ 0) (hg : g ≠ 0) (hc : AreCoprimeEntire h g) (z : K) :
    poleOrder (ofEntire K h / ofEntire K g) z = entireOrder g z := by
  rw [poleOrder_def, divOrder_ofEntire_div hh hg z]
  rcases (areCoprimeEntire_def h g).mp hc z with hz | hz
  · have he : entireOrder h z = 0 := (entireOrder_eq_zero_iff hh z).mpr hz
    omega
  · have he : entireOrder g z = 0 := (entireOrder_eq_zero_iff hg z).mpr hz
    omega

/-- For a nonzero entire function, `zeroOrder (ofEntire K h) z = entireOrder h z`. -/
theorem zeroOrder_ofEntire {h : PowerSeries.IsEntire.subring K} (hh : h ≠ 0) (z : K) :
    zeroOrder (ofEntire K h) z = entireOrder h z := by
  rw [zeroOrder_def, divOrder_ofEntire hh z]
  omega

/-- An entire function has `poleOrder (ofEntire K h) z = 0` everywhere. -/
@[simp]
theorem poleOrder_ofEntire (h : PowerSeries.IsEntire.subring K) (z : K) :
    poleOrder (ofEntire K h) z = 0 := by
  rcases eq_or_ne h 0 with rfl | hh
  · simp
  · rw [poleOrder_def, divOrder_ofEntire hh z]
    omega

/-- Pole order of a sum is at most the maximum of the pole orders of the summands. -/
theorem poleOrder_add_le_max (f g : MeromorphicFun K) (z : K) :
    poleOrder (f + g) z ≤ max (poleOrder f z) (poleOrder g z) := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  rcases eq_or_ne (f + g) 0 with hfg | hfg
  · simp [hfg]
  have h := divOrder_add_ge hf hg hfg z
  rw [poleOrder_def, poleOrder_def, poleOrder_def]
  omega

/-- Pole order of a difference is at most the maximum of the pole orders. -/
theorem poleOrder_sub_le_max (f g : MeromorphicFun K) (z : K) :
    poleOrder (f - g) z ≤ max (poleOrder f z) (poleOrder g z) := by
  rw [sub_eq_add_neg]
  simpa using poleOrder_add_le_max f (-g) z

/-- Pole order of a finite sum is at most the supremum of the pole orders. -/
theorem poleOrder_sum_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) (z : K) :
    poleOrder (∑ i ∈ s, u i) z ≤ s.sup (fun i ↦ poleOrder (u i) z) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sup_insert]
    exact (poleOrder_add_le_max _ _ z).trans (max_le_max_left _ ih)

/-- Pole order of a product is at most the sum of the pole orders. -/
theorem poleOrder_mul_le (f g : MeromorphicFun K) (z : K) :
    poleOrder (f * g) z ≤ poleOrder f z + poleOrder g z := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h := divOrder_mul hf hg z
  rw [poleOrder_def, poleOrder_def, poleOrder_def]
  omega

/-- Pole order of a quotient is at most `poleOrder f z + zeroOrder g z`. -/
theorem poleOrder_div_le (f g : MeromorphicFun K) (z : K) :
    poleOrder (f / g) z ≤ poleOrder f z + zeroOrder g z := by
  rw [div_eq_mul_inv]
  simpa using poleOrder_mul_le f g⁻¹ z

/-- Pole order of a finite product is at most the sum of the pole orders. -/
theorem poleOrder_prod_le {ι : Type*} (s : Finset ι) (u : ι → MeromorphicFun K) (z : K) :
    poleOrder (∏ i ∈ s, u i) z ≤ ∑ i ∈ s, poleOrder (u i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    exact (poleOrder_mul_le _ _ z).trans (Nat.add_le_add_left ih _)

/-- Zero order of a product is at most the sum of the zero orders. -/
theorem zeroOrder_mul_le (f g : MeromorphicFun K) (z : K) :
    zeroOrder (f * g) z ≤ zeroOrder f z + zeroOrder g z := by
  rcases eq_or_ne f 0 with rfl | hf
  · simp
  rcases eq_or_ne g 0 with rfl | hg
  · simp
  have h := divOrder_mul hf hg z
  rw [zeroOrder_def, zeroOrder_def, zeroOrder_def]
  omega

/-- Zero order of a quotient is at most `zeroOrder f z + poleOrder g z`. -/
theorem zeroOrder_div_le (f g : MeromorphicFun K) (z : K) :
    zeroOrder (f / g) z ≤ zeroOrder f z + poleOrder g z := by
  rw [div_eq_mul_inv]
  simpa using zeroOrder_mul_le f g⁻¹ z

/-- Over an algebraically closed complete ultrametric field, a nonzero meromorphic function with
zero divisor order everywhere in `K` is a nonzero constant. -/
theorem exists_const_of_forall_divOrder_eq_zero [IsUltrametricDist K] [IsAlgClosed K]
    {f : MeromorphicFun K} (hf : f ≠ 0) (hord : ∀ z : K, divOrder f z = 0) :
    ∃ c : K, c ≠ 0 ∧ f = algebraMap K (MeromorphicFun K) c := by
  obtain ⟨h, g, hg, hc, rfl⟩ := exists_coprime_entire_rep f
  have hh : h ≠ 0 := by rintro rfl; exact hf (by simp)
  have hg_ne : ∀ z : K, (g : K⟦X⟧).evalAt z ≠ 0 := by
    intro z
    rw [← entireOrder_eq_zero_iff hg z, ← poleOrder_of_coprime hh hg hc z, poleOrder_def, hord z]
    simp
  have hh_ne : ∀ z : K, (h : K⟦X⟧).evalAt z ≠ 0 := by
    intro z
    rw [← entireOrder_eq_zero_iff hh z, ← zeroOrder_of_coprime hh hg hc z, zeroOrder_def, hord z]
    simp
  obtain ⟨ch, hch, hheq⟩ :=
    exists_const_of_forall_evalAt_ne_zero (isEntire_coe h) (Subtype.coe_ne_coe.mpr hh) hh_ne
  obtain ⟨cg, hcg, hgeq⟩ :=
    exists_const_of_forall_evalAt_ne_zero (isEntire_coe g) (Subtype.coe_ne_coe.mpr hg) hg_ne
  refine ⟨ch / cg, div_ne_zero hch hcg, ?_⟩
  have hh' : h = ⟨PowerSeries.C ch,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C ch)⟩ := Subtype.ext hheq
  have hg' : g = ⟨PowerSeries.C cg,
      PowerSeries.IsEntire.mem_subring.mpr (PowerSeries.isEntire_C cg)⟩ := Subtype.ext hgeq
  rw [hh', hg', ← algebraMap_eq_ofEntire, ← algebraMap_eq_ofEntire, ← map_div₀]

end MeromorphicOrders

end PaperLib.NonarchimedeanNevanlinna
