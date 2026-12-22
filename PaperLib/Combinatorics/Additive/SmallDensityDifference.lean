module

public import PaperLib.Combinatorics.Additive.Bohr
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Data.ZMod.Basic

import PaperLib.Combinatorics.Additive.FreimanDifference
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.CircleAddChar
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Density Difference Sets in Prime Cyclic Groups

This module establishes Freiman-type arithmetic-progression covering for sparse subsets `H` of a
prime cyclic group `ZMod p` satisfying a parametric difference-set bound `#(H - H) ≤ K * #H`
together with Fourier-bias, Freiman `3k - 4`, and wraparound conditions in terms of `(K, γ)`.

The argument combines three standard tools of additive combinatorics:

1. **Large Fourier bias** (`PaperLib.AddChar.exists_nontrivial_charSum_ge_of_card_sub_le`): for
   any nonempty proper subset `H` of a finite abelian group `G` with `#(H - H) ≤ K * #H`, combining
   Parseval's identity, the fourth-moment additive energy identity, and Cauchy–Schwarz on `H - H`
   produces a nontrivial additive character `ψ : AddChar G ℂ` with large `‖ψ.charSum H‖`.
2. **Semicircle lifting** (`PaperLib.ZMod.exists_semicircle_subset_of_norm_charSum_ge`): rotating
   the character sum by its argument isolates a large subset `H₁ ⊆ H` whose image under the
   frequency multiplier lies inside an open semicircle of `ℝ / ℤ`, hence lifts without wraparound
   to an integer subset `Z₁ ⊆ [0, (p - 1) / 2]`.
3. **Bootstrap via Freiman's `3k - 4` theorem**
   (`PaperLib.ZMod.exists_ap_cover_of_small_density_sub_self`): applying Freiman's `3k - 4`
   theorem for integer difference sets (`PaperLib.Finset.exists_ap_int_of_card_sub_le`) to `Z₁`
   covers `H₁` by a short arithmetic progression of `#(Z₁ - Z₁) - #Z₁ + 1` terms (span
   `#(Z₁ - Z₁) - #Z₁`); an outlier-elimination argument then forces every element of `H` into a
   bounded dilation of that progression, so a second application of Freiman's `3k - 4` theorem
   covers all of `H` by a nontrivial arithmetic progression of `#(H - H) - #H + 1` terms (span
   `#(H - H) - #H`).

## Main results

- `PaperLib.AddChar.exists_nontrivial_charSum_ge_of_card_sub_le`: existence of a nontrivial
  additive character with large Fourier coefficient from a small difference set in an arbitrary
  finite abelian group.
- `PaperLib.ZMod.exists_semicircle_subset_of_norm_charSum_ge`: lifting a large subset of `H` from
  a nontrivial large Fourier coefficient to `[0, (p - 1) / 2] ∩ ℤ`.
- `PaperLib.ZMod.exists_ap_cover_of_small_density_sub_self`: parametric arithmetic-progression
  covering for subsets `H ⊆ ZMod p` with `#(H - H) ≤ K * #H`, showing `H` lies in a nontrivial
  arithmetic progression of `#(H - H) - #H + 1` terms (span `#(H - H) - #H`).

## References

- G. A. Freiman, *Foundations of a Structural Theory of Set Addition*, Translations of
  Mathematical Monographs, Vol. 37, American Mathematical Society, Providence, RI, 1973,
  ISBN 978-0-8218-1587-8.
- T. Tao and V. Vu, *Additive Combinatorics*, Cambridge Studies in Advanced Mathematics, Vol. 105,
  Cambridge University Press, Cambridge, 2006, ISBN 978-0-521-85386-6.
* Jacob Fox, Sammy Luo, Huy Tuan Pham, Yunkun Zhou, *Small subsets with large sumset: Beyond the
  Cauchy--Davenport bound*, arXiv:2210.07196 (2022) (source licensed under CC BY 4.0).

## Tags

additive combinatorics, Freiman theorem, difference set, Fourier analysis, cyclic group
-/

public section

open Finset
open scoped BigOperators Pointwise Combinatorics.Additive

namespace PaperLib.AddChar

/-! ### Step 1: Large Nontrivial Fourier Coefficient -/

/-- If `H` is a nonempty proper subset of a finite abelian group `G` with difference-set bound
`#(H - H) ≤ K * #H` for `0 < K`, then some nontrivial additive character `ψ : AddChar G ℂ`
satisfies
`(|G| - K * #H) * #H ^ 2 ≤ K * (|G| - #H) * ‖ψ.charSum H‖ ^ 2`. -/
theorem exists_nontrivial_charSum_ge_of_card_sub_le
    {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {H : Finset G} (hH_pos : 0 < #H) (hH_lt : #H < Fintype.card G)
    {K : ℝ} (hK : 0 < K) (hdiff : (#(H - H) : ℝ) ≤ K * (#H : ℝ)) :
    ∃ ψ : _root_.AddChar G ℂ, ψ ≠ 0 ∧
      ((Fintype.card G : ℝ) - K * (#H : ℝ)) * (#H : ℝ) ^ 2 ≤
        K * ((Fintype.card G : ℝ) - (#H : ℝ)) * ‖ψ.charSum H‖ ^ 2 := by
  classical
  have hsum4 :
      ∑ ψ : _root_.AddChar G ℂ, ‖ψ.charSum H‖ ^ 4 = (Fintype.card G : ℝ) * (E[H] : ℝ) :=
    _root_.AddChar.sum_norm_charSum_pow_four H
  have hsum2 :
      ∑ ψ : _root_.AddChar G ℂ, ‖ψ.charSum H‖ ^ 2 = (Fintype.card G : ℝ) * (#H : ℝ) :=
    _root_.AddChar.sum_norm_charSum_sq H
  have hzero_norm : ‖(0 : _root_.AddChar G ℂ).charSum H‖ = (#H : ℝ) := by
    rw [_root_.AddChar.zero_charSum, Complex.norm_natCast]
  have hsum4_erase :
      ∑ ψ ∈ (Finset.univ : Finset (_root_.AddChar G ℂ)).erase 0, ‖ψ.charSum H‖ ^ 4 =
        (Fintype.card G : ℝ) * (E[H] : ℝ) - (#H : ℝ) ^ 4 := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (_root_.AddChar G ℂ))
      (fun ψ ↦ ‖ψ.charSum H‖ ^ 4) (Finset.mem_univ 0)
    rw [hsum4, hzero_norm] at hsplit
    linarith
  have hsum2_erase :
      ∑ ψ ∈ (Finset.univ : Finset (_root_.AddChar G ℂ)).erase 0, ‖ψ.charSum H‖ ^ 2 =
        (#H : ℝ) * ((Fintype.card G : ℝ) - (#H : ℝ)) := by
    have hsplit := Finset.add_sum_erase (Finset.univ : Finset (_root_.AddChar G ℂ))
      (fun ψ ↦ ‖ψ.charSum H‖ ^ 2) (Finset.mem_univ 0)
    rw [hsum2, hzero_norm] at hsplit
    linarith
  have hcs_nat : #H ^ 2 * #H ^ 2 ≤ #(H - H) * E[H] := by
    have hE_neg : E[H, -H] = E[H] := by
      rw [Finset.addEnergy_eq_card_filter, Finset.addEnergy_eq_card_filter]
      refine Finset.card_bij (fun x _ ↦ ((x.1.1, -x.2.2), (x.2.1, -x.1.2))) ?_ ?_ ?_
      · intro x hx
        simp only [Finset.mem_filter, Finset.mem_product] at hx ⊢
        obtain ⟨y₁, hy₁, h₁⟩ := Finset.mem_neg.mp hx.1.1.2
        obtain ⟨y₂, hy₂, h₂⟩ := Finset.mem_neg.mp hx.1.2.2
        refine ⟨⟨⟨hx.1.1.1, by simpa [← h₂] using hy₂⟩,
          ⟨hx.1.2.1, by simpa [← h₁] using hy₁⟩⟩, ?_⟩
        refine sub_eq_zero.mp ?_
        calc x.1.1 + -x.2.2 - (x.2.1 + -x.1.2)
            = (x.1.1 + x.1.2) - (x.2.1 + x.2.2) := by abel
          _ = 0 := sub_eq_zero.mpr hx.2
      · intro x₁ _ x₂ _ h
        simp only [Prod.mk.injEq, neg_inj] at h
        ext <;> simp [h]
      · intro y hy
        simp only [Finset.mem_filter, Finset.mem_product] at hy
        refine ⟨((y.1.1, -y.2.2), (y.2.1, -y.1.2)), ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_product]
          refine ⟨⟨⟨hy.1.1.1, by simpa [Finset.mem_neg] using hy.1.2.2⟩,
            ⟨hy.1.2.1, by simpa [Finset.mem_neg] using hy.1.1.2⟩⟩, ?_⟩
          refine sub_eq_zero.mp ?_
          calc y.1.1 + -y.2.2 - (y.2.1 + -y.1.2)
              = (y.1.1 + y.1.2) - (y.2.1 + y.2.2) := by abel
            _ = 0 := sub_eq_zero.mpr hy.2
        · simp
    have h := Finset.le_card_add_mul_addEnergy H (-H)
    simpa [sub_eq_add_neg, Finset.card_neg, hE_neg] using h
  have hcs : (#H : ℝ) ^ 4 ≤ (#(H - H) : ℝ) * (E[H] : ℝ) := by
    have h := (Nat.cast_le (α := ℝ)).mpr hcs_nat
    push_cast at h
    linarith
  have hE_ge : (Fintype.card G : ℝ) * (#H : ℝ) ^ 3 ≤ K * ((Fintype.card G : ℝ) * (E[H] : ℝ)) := by
    have hH_pos_r : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH_pos
    have hG_nonneg : (0 : ℝ) ≤ (Fintype.card G : ℝ) := Nat.cast_nonneg _
    have hE_nonneg : (0 : ℝ) ≤ (E[H] : ℝ) := Nat.cast_nonneg _
    have h1 : (#H : ℝ) ^ 4 ≤ K * (#H : ℝ) * (E[H] : ℝ) :=
      hcs.trans (mul_le_mul_of_nonneg_right hdiff hE_nonneg)
    have h2 : (#H : ℝ) * (#H : ℝ) ^ 3 ≤ (#H : ℝ) * (K * (E[H] : ℝ)) := by
      linarith
    have h3 : (#H : ℝ) ^ 3 ≤ K * (E[H] : ℝ) := le_of_mul_le_mul_left h2 hH_pos_r
    nlinarith
  have herase_ne : ((Finset.univ : Finset (_root_.AddChar G ℂ)).erase 0).Nonempty := by
    rw [Finset.erase_nonempty (Finset.mem_univ 0)]
    have hcard_char : Fintype.card (_root_.AddChar G ℂ) = Fintype.card G :=
      _root_.AddChar.card_eq
    have hcard_gt : 1 < #(Finset.univ : Finset (_root_.AddChar G ℂ)) := by
      rw [Finset.card_univ, hcard_char]
      omega
    exact Finset.one_lt_card.mp hcard_gt
  obtain ⟨ψ₀, hψ₀_mem, hψ₀_max⟩ :=
    Finset.exists_max_image _ (fun ψ : _root_.AddChar G ℂ ↦ ‖ψ.charSum H‖ ^ 2) herase_ne
  have hψ₀_ne : ψ₀ ≠ 0 := (Finset.mem_erase.mp hψ₀_mem).1
  have hsum4_le :
      ∑ ψ ∈ (Finset.univ : Finset (_root_.AddChar G ℂ)).erase 0, ‖ψ.charSum H‖ ^ 4 ≤
        ‖ψ₀.charSum H‖ ^ 2 *
          ∑ ψ ∈ (Finset.univ : Finset (_root_.AddChar G ℂ)).erase 0, ‖ψ.charSum H‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun ψ hψ ↦ ?_
    have hle := hψ₀_max ψ hψ
    have hsq_nonneg : 0 ≤ ‖ψ.charSum H‖ ^ 2 := sq_nonneg _
    calc
      ‖ψ.charSum H‖ ^ 4 = ‖ψ.charSum H‖ ^ 2 * ‖ψ.charSum H‖ ^ 2 := by ring
      _ ≤ ‖ψ₀.charSum H‖ ^ 2 * ‖ψ.charSum H‖ ^ 2 :=
        mul_le_mul_of_nonneg_right hle hsq_nonneg
  rw [hsum4_erase, hsum2_erase] at hsum4_le
  refine ⟨ψ₀, hψ₀_ne, ?_⟩
  have hH_pos_r : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hmul :
      (#H : ℝ) * (((Fintype.card G : ℝ) - K * (#H : ℝ)) * (#H : ℝ) ^ 2) ≤
        (#H : ℝ) * (K * ((Fintype.card G : ℝ) - (#H : ℝ)) * ‖ψ₀.charSum H‖ ^ 2) := by
    have hK_le : K * ((Fintype.card G : ℝ) * (E[H] : ℝ) - (#H : ℝ) ^ 4) ≤
        K * (‖ψ₀.charSum H‖ ^ 2 * ((#H : ℝ) * ((Fintype.card G : ℝ) - (#H : ℝ)))) :=
      mul_le_mul_of_nonneg_left hsum4_le hK.le
    nlinarith
  exact le_of_mul_le_mul_left hmul hH_pos_r

end PaperLib.AddChar

namespace PaperLib.ZMod

/-! ### Step 2: Semicircle Extraction -/

/-- Any nontrivial additive character `ψ : AddChar (ZMod p) ℂ` on a prime cyclic group with
character sum bound `c ≤ ‖ψ.charSum H‖` yields a subset `H₁ ⊆ H` of cardinality at least `c`
that lifts via a nonzero dilation `r` and shift `m₀` to an integer subset
`Z₁ ⊆ [0, (p - 1) / 2]`. -/
theorem exists_semicircle_subset_of_norm_charSum_ge {p : ℕ} [Fact p.Prime]
    {H : Finset (ZMod p)} {c : ℝ}
    {ψ : AddChar (ZMod p) ℂ} (hψ : ψ ≠ 0) (hnorm : c ≤ ‖ψ.charSum H‖) :
    ∃ (H₁ : Finset (ZMod p)) (Z₁ : Finset ℤ) (r : ZMod p) (m₀ : ℤ),
      H₁ ⊆ H ∧ c ≤ (#H₁ : ℝ) ∧ r ≠ 0 ∧
      (∀ z ∈ Z₁, 0 ≤ z ∧ z ≤ (((p - 1) / 2 : ℕ) : ℤ)) ∧
      #Z₁ = #H₁ ∧
      Z₁.image (fun z : ℤ ↦ r⁻¹ * ((m₀ + z : ℤ) : ZMod p)) = H₁ := by
  classical
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (Fact.out : p.Prime).pos
  have hp_ge_one : 1 ≤ p := (Fact.out : p.Prime).one_le
  let toChar : ZMod p → AddChar (ZMod p) ℂ := fun k ↦
    { toFun := fun x ↦ _root_.ZMod.stdAddChar (k * x)
      map_zero_eq_one' := by rw [mul_zero, AddChar.map_zero_eq_one]
      map_add_eq_mul' := fun x y ↦ by rw [mul_add, AddChar.map_add_eq_mul] }
  have htoChar_inj : Function.Injective toChar := by
    intro k₁ k₂ h
    have h1 := DFunLike.congr_fun h 1
    change _root_.ZMod.stdAddChar (k₁ * 1) = _root_.ZMod.stdAddChar (k₂ * 1) at h1
    rw [mul_one, mul_one] at h1
    exact _root_.ZMod.injective_stdAddChar h1
  have htoChar_surj : Function.Surjective toChar :=
    ((Fintype.bijective_iff_injective_and_card toChar).mpr
      ⟨htoChar_inj, AddChar.card_eq.symm⟩).2
  obtain ⟨r, hr_eq⟩ := htoChar_surj ψ
  have hr_ne : r ≠ 0 := by
    intro hr0
    apply hψ
    ext x
    rw [← hr_eq, hr0]
    simp [toChar]
  have hψ_eval : ∀ x : ZMod p,
      ψ x = Complex.exp (↑(2 * Real.pi * ((r * x).val : ℝ) / (p : ℝ)) * Complex.I) := by
    intro x
    have h1 : ψ x = _root_.ZMod.stdAddChar ((((r * x).val : ℤ) : ZMod p)) := by
      have hcast : ((((r * x).val : ℤ) : ZMod p)) = r * x := by simp
      rw [hcast, ← hr_eq]
      rfl
    rw [h1, _root_.ZMod.stdAddChar_coe]
    congr 1
    push_cast
    ring
  set S : ℂ := ψ.charSum H
  set φ : ℝ := Complex.arg S
  have hS_norm_eq : ‖S‖ =
      ∑ h ∈ H, Real.cos (2 * Real.pi * ((r * h).val : ℝ) / (p : ℝ) - φ) := by
    have hrot : (‖S‖ : ℂ) = Complex.exp (-(φ : ℂ) * Complex.I) * S := by
      have harg := Complex.norm_mul_exp_arg_mul_I S
      calc
        (‖S‖ : ℂ) = (‖S‖ : ℂ) * 1 := (mul_one _).symm
        _ = (‖S‖ : ℂ) * (Complex.exp (-(φ : ℂ) * Complex.I) *
              Complex.exp ((φ : ℂ) * Complex.I)) := by
          rw [← Complex.exp_add]
          simp
        _ = Complex.exp (-(φ : ℂ) * Complex.I) *
              ((‖S‖ : ℂ) * Complex.exp ((φ : ℂ) * Complex.I)) := by ring
        _ = Complex.exp (-(φ : ℂ) * Complex.I) * S := by rw [harg]
    have hre : ‖S‖ = (Complex.exp (-(φ : ℂ) * Complex.I) * S).re := by
      rw [← hrot, Complex.ofReal_re]
    rw [hre, show S = ∑ h ∈ H, ψ h from AddChar.charSum_def ψ H, Finset.mul_sum,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun h _ ↦ ?_
    rw [hψ_eval h, ← Complex.exp_add]
    have hexp_eq :
        -(φ : ℂ) * Complex.I +
            ↑(2 * Real.pi * ((r * h).val : ℝ) / (p : ℝ)) * Complex.I =
          ↑(2 * Real.pi * ((r * h).val : ℝ) / (p : ℝ) - φ) * Complex.I := by
      push_cast
      ring
    rw [hexp_eq, Complex.exp_ofReal_mul_I_re]
  set θ : ZMod p → ℝ := fun h ↦ 2 * Real.pi * ((r * h).val : ℝ) / (p : ℝ) - φ
  set H₁ : Finset (ZMod p) := H.filter fun h ↦ 0 < Real.cos (θ h)
  have hH₁_sub : H₁ ⊆ H := Finset.filter_subset _ H
  have hH₁_card : c ≤ (#H₁ : ℝ) := by
    have hsplit := Finset.sum_filter_add_sum_filter_not H (fun h ↦ 0 < Real.cos (θ h))
      (fun h ↦ Real.cos (θ h))
    have hpos_le : ∑ h ∈ H₁, Real.cos (θ h) ≤ (#H₁ : ℝ) := by
      calc
        ∑ h ∈ H₁, Real.cos (θ h) ≤ ∑ _h ∈ H₁, (1 : ℝ) :=
          Finset.sum_le_sum fun h _ ↦ Real.cos_le_one _
        _ = (#H₁ : ℝ) := by simp
    have hnonpos_le : ∑ h ∈ H.filter (fun h ↦ ¬ 0 < Real.cos (θ h)), Real.cos (θ h) ≤ 0 := by
      refine Finset.sum_nonpos fun h hh ↦ ?_
      exact le_of_not_gt (Finset.mem_filter.mp hh).2
    have hnorm' : c ≤ ∑ h ∈ H, Real.cos (θ h) := hS_norm_eq ▸ hnorm
    linarith
  set c₀ : ℝ := φ * (p : ℝ) / (2 * Real.pi)
  set m₀ : ℤ := ⌈c₀ - (p : ℝ) / 4⌉
  set q : ZMod p → ℤ := fun h ↦ ⌊(((r * h).val : ℝ) - c₀) / (p : ℝ) + 1 / 2⌋
  set lift : ZMod p → ℤ := fun h ↦ ((r * h).val : ℤ) - q h * (p : ℤ) - m₀
  have hlift_inv : ∀ h : ZMod p, r⁻¹ * ((m₀ + lift h : ℤ) : ZMod p) = h := by
    intro h
    have h1 : m₀ + lift h = ((r * h).val : ℤ) - q h * (p : ℤ) := by
      dsimp only [lift]
      ring
    rw [h1]
    push_cast
    simp only [ZMod.natCast_self, mul_zero, sub_zero, ZMod.natCast_zmod_val]
    rw [← mul_assoc, inv_mul_cancel₀ hr_ne, one_mul]
  have hlift_bounds : ∀ h ∈ H₁, 0 ≤ lift h ∧ lift h ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
    intro h hh
    have hcos_pos : 0 < Real.cos (θ h) := (Finset.mem_filter.mp hh).2
    set x : ℝ := (((r * h).val : ℝ) - c₀) / (p : ℝ)
    set t : ℝ := x - (q h : ℝ)
    have hq_le : (q h : ℝ) ≤ x + 1 / 2 := Int.floor_le _
    have hlt_q : x + 1 / 2 < (q h : ℝ) + 1 := Int.lt_floor_add_one _
    have ht_lo : -1 / 2 ≤ t := by linarith
    have ht_hi : t < 1 / 2 := by linarith
    have ht_abs_le : |t| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hθ_eq : θ h = 2 * Real.pi * t + (q h : ℤ) * (2 * Real.pi) := by
      have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      dsimp only [θ, t, x, c₀]
      field_simp [hpi, hp0]
      ring
    have hcos_t : 0 < Real.cos (2 * Real.pi * |t|) := by
      have h1 : Real.cos (θ h) = Real.cos (2 * Real.pi * t) := by
        rw [hθ_eq, Real.cos_add_int_mul_two_pi]
      have h2 : Real.cos (2 * Real.pi * t) = Real.cos (2 * Real.pi * |t|) := by
        rw [← Real.cos_abs (2 * Real.pi * t), abs_mul, abs_of_pos Real.two_pi_pos]
      linarith
    have ht_abs_lt : |t| < 1 / 4 := by
      by_contra hge
      push Not at hge
      have hpi_pos : 0 < Real.pi := Real.pi_pos
      have hle_nonpos : Real.cos (2 * Real.pi * |t|) ≤ 0 :=
        Real.cos_nonpos_of_pi_div_two_le_of_le (by nlinarith) (by nlinarith)
      linarith
    have ht_bounds := abs_lt.mp ht_abs_lt
    set z₀ : ℤ := ((r * h).val : ℤ) - q h * (p : ℤ)
    have hz₀_eq : (z₀ : ℝ) - c₀ = t * (p : ℝ) := by
      have hp0 : (p : ℝ) ≠ 0 := hp_pos.ne'
      dsimp only [z₀, t, x]
      push_cast
      field_simp [hp0]
      ring
    have hz₀_lo : c₀ - (p : ℝ) / 4 < (z₀ : ℝ) := by nlinarith
    have hz₀_hi : (z₀ : ℝ) < c₀ + (p : ℝ) / 4 := by nlinarith
    have hm₀_le_z₀ : m₀ ≤ z₀ := Int.ceil_le.mpr hz₀_lo.le
    have hle_m₀ : c₀ - (p : ℝ) / 4 ≤ (m₀ : ℝ) := Int.le_ceil _
    have hdiff_lt : (lift h : ℝ) < (p : ℝ) / 2 := by
      have hlift_eq : (lift h : ℝ) = (z₀ : ℝ) - (m₀ : ℝ) := by
        dsimp only [lift, z₀]
        push_cast
        ring
      linarith
    have h2lift_lt : 2 * lift h < (p : ℤ) := by
      have h1 : ((2 * lift h : ℤ) : ℝ) < ((p : ℤ) : ℝ) := by
        push_cast
        linarith
      exact_mod_cast h1
    have hlift_nonneg : 0 ≤ lift h := by
      dsimp only [lift, z₀] at hm₀_le_z₀ ⊢
      omega
    refine ⟨hlift_nonneg, ?_⟩
    omega
  set Z₁ : Finset ℤ := H₁.image lift
  have hlift_inj : Set.InjOn lift (H₁ : Set (ZMod p)) := by
    intro h₁ _ h₂ _ heq
    have := congrArg (fun z : ℤ ↦ r⁻¹ * ((m₀ + z : ℤ) : ZMod p)) heq
    simpa only [hlift_inv] using this
  have hZ₁_card : #Z₁ = #H₁ := Finset.card_image_of_injOn hlift_inj
  have hZ₁_image : Z₁.image (fun z : ℤ ↦ r⁻¹ * ((m₀ + z : ℤ) : ZMod p)) = H₁ := by
    rw [Finset.image_image]
    have hcomp :
        H₁.image ((fun z : ℤ ↦ r⁻¹ * ((m₀ + z : ℤ) : ZMod p)) ∘ lift) = H₁.image id :=
      Finset.image_congr fun h _ ↦ hlift_inv h
    rw [hcomp, Finset.image_id]
  have hZ₁_bounds : ∀ z ∈ Z₁, 0 ≤ z ∧ z ≤ (((p - 1) / 2 : ℕ) : ℤ) := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    exact hlift_bounds h hh
  exact ⟨H₁, Z₁, r, m₀, hH₁_sub, hH₁_card, hr_ne, hZ₁_bounds, hZ₁_card, hZ₁_image⟩

/-! ### Helper Lemmas for Lifting and Integer Difference Sets -/

/-- If `Z ⊆ [0, M] ∩ ℤ` with `2 * M < p` maps affinely onto `S ⊆ ZMod p` via `z ↦ a + b * z`
with `b ≠ 0`, then `#(Z - Z) = #(S - S)`. -/
private lemma card_sub_eq_of_affine_lift {p : ℕ} [Fact p.Prime]
    {Z : Finset ℤ} {S : Finset (ZMod p)} {M : ℕ} (hM : 2 * M < p)
    {a b : ZMod p} (hb : b ≠ 0)
    (hZ_bounds : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ (M : ℤ))
    (himg : Z.image (fun z : ℤ ↦ a + b * (z : ZMod p)) = S) :
    #(Z - Z) = #(S - S) := by
  have hsub_img : (Z - Z).image (fun d : ℤ ↦ b * (d : ZMod p)) = S - S := by
    ext x
    simp only [Finset.mem_image, Finset.mem_sub]
    constructor
    · rintro ⟨d, ⟨z₁, hz₁, z₂, hz₂, rfl⟩, rfl⟩
      refine ⟨a + b * (z₁ : ZMod p), ?_, a + b * (z₂ : ZMod p), ?_, ?_⟩
      · rw [← himg]; exact Finset.mem_image_of_mem _ hz₁
      · rw [← himg]; exact Finset.mem_image_of_mem _ hz₂
      · push_cast; ring
    · rintro ⟨s₁, hs₁, s₂, hs₂, rfl⟩
      rw [← himg] at hs₁ hs₂
      obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨z₂, hz₂, rfl⟩ := Finset.mem_image.mp hs₂
      refine ⟨z₁ - z₂, ⟨z₁, hz₁, z₂, hz₂, rfl⟩, ?_⟩
      push_cast
      ring
  have hinj : Set.InjOn (fun d : ℤ ↦ b * (d : ZMod p)) ((Z - Z : Finset ℤ) : Set ℤ) := by
    intro d₁ hd₁ d₂ hd₂ heq
    have hd_bound : ∀ d ∈ Z - Z, -(M : ℤ) ≤ d ∧ d ≤ (M : ℤ) := by
      intro d hd
      obtain ⟨z₁, hz₁, z₂, hz₂, rfl⟩ := Finset.mem_sub.mp hd
      have h1 := hZ_bounds z₁ hz₁
      have h2 := hZ_bounds z₂ hz₂
      omega
    have h1 := hd_bound d₁ hd₁
    have h2 := hd_bound d₂ hd₂
    have hcast_eq : (d₁ : ZMod p) = (d₂ : ZMod p) := mul_left_cancel₀ hb heq
    have hzero : ((d₁ - d₂ : ℤ) : ZMod p) = 0 := by
      push_cast
      exact sub_eq_zero.mpr hcast_eq
    have hdvd : (p : ℤ) ∣ (d₁ - d₂) := (ZMod.intCast_zmod_eq_zero_iff_dvd (d₁ - d₂) p).mp hzero
    obtain ⟨k, hk⟩ := hdvd
    have hp_gt : 2 * (M : ℤ) < (p : ℤ) := by exact_mod_cast hM
    have hk_zero : k = 0 := by
      by_contra hk0
      rcases lt_or_gt_of_ne hk0 with hneg | hpos
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    rw [hk_zero, mul_zero] at hk
    omega
  rw [← hsub_img, Finset.card_image_of_injOn hinj]

/-- Elementary lower bound `2 * #Z - 1 ≤ #(Z - Z)` for any nonempty finite set `Z : Finset ℤ`. -/
private lemma two_mul_card_sub_one_le_card_sub_self {Z : Finset ℤ} (hne : Z.Nonempty) :
    2 * #Z - 1 ≤ #(Z - Z) := by
  set m := Z.min' hne
  have hm : m ∈ Z := Finset.min'_mem Z hne
  set P : Finset ℤ := Z.image (· - m)
  set Q : Finset ℤ := (Z.erase m).image (m - ·)
  have hP_sub : P ⊆ Z - Z := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.sub_mem_sub hz hm
  have hQ_sub : Q ⊆ Z - Z := by
    intro x hx
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact Finset.sub_mem_sub hm (Finset.mem_of_mem_erase hz)
  have hdisj : Disjoint P Q := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨z₁, hz₁, rfl⟩ := Finset.mem_image.mp hxP
    obtain ⟨z₂, hz₂, heq⟩ := Finset.mem_image.mp hxQ
    have h1 : m ≤ z₁ := Finset.min'_le Z z₁ hz₁
    have h2 : m ≤ z₂ := Finset.min'_le Z z₂ (Finset.mem_of_mem_erase hz₂)
    have h2ne : z₂ ≠ m := (Finset.mem_erase.mp hz₂).1
    omega
  have hP_card : #P = #Z :=
    Finset.card_image_of_injective Z fun a b h ↦ by omega
  have hQ_card : #Q = #Z - 1 := by
    rw [Finset.card_image_of_injective _ fun a b h ↦ by omega, Finset.card_erase_of_mem hm]
  have hcard_le : #(P ∪ Q) ≤ #(Z - Z) := Finset.card_le_card (Finset.union_subset hP_sub hQ_sub)
  rw [Finset.card_union_of_disjoint hdisj, hP_card, hQ_card] at hcard_le
  have hpos : 1 ≤ #Z := Finset.one_le_card.mpr hne
  omega

/-! ### Step 3: Arithmetic-Progression Covering via Freiman's `3k - 4` Bootstrap -/

/-- **Freiman-type arithmetic-progression covering for small-density difference sets in `ZMod p`**:
if `p` is prime, `H ⊆ ZMod p` satisfies `2 ≤ #H`, `#H < p`, and `#(H - H) ≤ K * #H` with
real parameters `K, γ > 0` satisfying the Fourier-bias condition
`K * (p - #H) * γ ^ 2 ≤ p - K * #H`, the Freiman `3k - 4` condition `K * #H + 4 ≤ 3 * γ * #H`,
and the wraparound bound `6 * (K - γ) * #H < p`, then `H` is contained in a nontrivial arithmetic
progression `{x₀ + i • d | 0 ≤ i ≤ #(H - H) - #H}` of `#(H - H) - #H + 1` terms (span
`#(H - H) - #H`) with `d ≠ 0`. -/
theorem exists_ap_cover_of_small_density_sub_self {p : ℕ} [Fact p.Prime]
    {H : Finset (ZMod p)} {K γ : ℝ} (hK : 0 < K) (hγ : 0 < γ)
    (hH_lo : 2 ≤ #H) (hH_lt : #H < p)
    (hdiff : (#(H - H) : ℝ) ≤ K * (#H : ℝ))
    (hbias : K * ((p : ℝ) - (#H : ℝ)) * γ ^ 2 ≤ (p : ℝ) - K * (#H : ℝ))
    (hfreiman : K * (#H : ℝ) + 4 ≤ 3 * γ * (#H : ℝ))
    (hwrap : 6 * (K - γ) * (#H : ℝ) < (p : ℝ)) :
    ∃ (x₀ d : ZMod p), d ≠ 0 ∧
      ∀ h ∈ H, ∃ i : ℕ, i ≤ #(H - H) - #H ∧ h = x₀ + i • d := by
  classical
  have hH_pos : 0 < #H := by omega
  have hH_pos_r : (0 : ℝ) < (#H : ℝ) := Nat.cast_pos.mpr hH_pos
  have hp_sub_H_pos : (0 : ℝ) < (p : ℝ) - (#H : ℝ) := by
    have : (#H : ℝ) < (p : ℝ) := by exact_mod_cast hH_lt
    linarith
  -- Step 1: Extract a nontrivial character with `‖ψ.charSum H‖ ≥ γ * #H`.
  obtain ⟨ψ, hψ_ne, hψ_bound⟩ :=
    PaperLib.AddChar.exists_nontrivial_charSum_ge_of_card_sub_le
      hH_pos (by simpa only [ZMod.card] using hH_lt) hK hdiff
  rw [ZMod.card p] at hψ_bound
  have hnorm_ge : γ * (#H : ℝ) ≤ ‖ψ.charSum H‖ := by
    have hcoeff_pos : 0 < K * ((p : ℝ) - (#H : ℝ)) := mul_pos hK hp_sub_H_pos
    have hmul_sq :
        K * ((p : ℝ) - (#H : ℝ)) * (γ * (#H : ℝ)) ^ 2 ≤
          K * ((p : ℝ) - (#H : ℝ)) * ‖ψ.charSum H‖ ^ 2 := by
      have h1 : K * ((p : ℝ) - (#H : ℝ)) * (γ * (#H : ℝ)) ^ 2 =
          (K * ((p : ℝ) - (#H : ℝ)) * γ ^ 2) * (#H : ℝ) ^ 2 := by ring
      have h2 : (K * ((p : ℝ) - (#H : ℝ)) * γ ^ 2) * (#H : ℝ) ^ 2 ≤
          ((p : ℝ) - K * (#H : ℝ)) * (#H : ℝ) ^ 2 :=
        mul_le_mul_of_nonneg_right hbias (sq_nonneg _)
      exact h1 ▸ h2.trans hψ_bound
    have hsq_le : (γ * (#H : ℝ)) ^ 2 ≤ ‖ψ.charSum H‖ ^ 2 :=
      le_of_mul_le_mul_left hmul_sq hcoeff_pos
    have hγH_nonneg : 0 ≤ γ * (#H : ℝ) := mul_nonneg hγ.le hH_pos_r.le
    have hnonneg : 0 ≤ ‖ψ.charSum H‖ := norm_nonneg _
    nlinarith
  -- Step 2: Semicircle extraction lifting `H₁ ⊆ H` to `Z₁ ⊆ [0, (p - 1) / 2]`.
  obtain ⟨H₁, Z₁, r, m₀, hH₁_sub, hH₁_card_ge, hr_ne, hZ₁_bounds, hZ₁_card, hZ₁_image⟩ :=
    exists_semicircle_subset_of_norm_charSum_ge (c := γ * (#H : ℝ)) hψ_ne hnorm_ge
  have hZ₁_sub_eq : #(Z₁ - Z₁) = #(H₁ - H₁) := by
    refine card_sub_eq_of_affine_lift (M := (p - 1) / 2) (by omega)
      (a := r⁻¹ * (m₀ : ZMod p)) (b := r⁻¹) (inv_ne_zero hr_ne) hZ₁_bounds ?_
    rw [← hZ₁_image]
    refine Finset.image_congr fun z _ ↦ ?_
    push_cast
    ring
  have hH₁_sub_le : #(H₁ - H₁) ≤ #(H - H) :=
    Finset.card_le_card (Finset.sub_subset_sub hH₁_sub hH₁_sub)
  have hZ₁_card_r : γ * (#H : ℝ) ≤ (#Z₁ : ℝ) := by
    rw [hZ₁_card]
    exact hH₁_card_ge
  have hZ₁_card_ge : 2 ≤ #Z₁ := by
    have hK_pos_H : 0 < K * (#H : ℝ) := mul_pos hK hH_pos_r
    have h3_gt : (4 : ℝ) < 3 * (#Z₁ : ℝ) := by linarith
    have h3_nat : 4 < 3 * #Z₁ := by exact_mod_cast h3_gt
    omega
  have hZ₁_sub_le_r : (#(Z₁ - Z₁) : ℝ) ≤ K * (#H : ℝ) := by
    rw [hZ₁_sub_eq]
    exact ((Nat.cast_le (α := ℝ)).mpr hH₁_sub_le).trans hdiff
  have hZ₁_freiman_cond : #(Z₁ - Z₁) ≤ 3 * #Z₁ - 4 := by
    have h1 : (#(Z₁ - Z₁) : ℝ) ≤ 3 * (#Z₁ : ℝ) - 4 := by linarith
    have h2 : (#(Z₁ - Z₁) : ℝ) + 4 ≤ 3 * (#Z₁ : ℝ) := by linarith
    have h3 : #(Z₁ - Z₁) + 4 ≤ 3 * #Z₁ := by exact_mod_cast h2
    omega
  -- Step 3: First Freiman `3k - 4` application on `Z₁`.
  obtain ⟨z₁, g₁, hg₁_pos, hg₁_le_span, hZ₁_ap⟩ :=
    PaperLib.Finset.exists_ap_int_of_card_sub_le hZ₁_card_ge hZ₁_freiman_cond
  have hg₁_lt_p : g₁ < p := by
    have hneZ₁ : Z₁.Nonempty := Finset.card_pos.mp (by omega)
    have hmax := hZ₁_bounds (Z₁.max' hneZ₁) (Finset.max'_mem Z₁ hneZ₁)
    have hmin := hZ₁_bounds (Z₁.min' hneZ₁) (Finset.min'_mem Z₁ hneZ₁)
    omega
  have hg₁_zmod_ne : (g₁ : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g₁ := (ZMod.natCast_eq_zero_iff g₁ p).mp h0
    have := Nat.le_of_dvd hg₁_pos hdvd
    omega
  set x₁ : ZMod p := r⁻¹ * ((m₀ + z₁ : ℤ) : ZMod p)
  set d₁ : ZMod p := r⁻¹ * (g₁ : ZMod p)
  have hd₁_ne : d₁ ≠ 0 := mul_ne_zero (inv_ne_zero hr_ne) hg₁_zmod_ne
  set L₁ : ℕ := #(Z₁ - Z₁) - #Z₁
  have hH₁_ap : ∀ h ∈ H₁, ∃ i : ℕ, i ≤ L₁ ∧ h = x₁ + i • d₁ := by
    intro h hh
    rw [← hZ₁_image] at hh
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
    obtain ⟨i, hi, rfl⟩ := hZ₁_ap z hz
    refine ⟨i, hi, ?_⟩
    dsimp only [x₁, d₁]
    rw [nsmul_eq_mul]
    push_cast
    ring
  have hZ₁_le_sub : #Z₁ ≤ #(Z₁ - Z₁) := by
    have hneZ₁ : Z₁.Nonempty := Finset.card_pos.mp (by omega)
    have := two_mul_card_sub_one_le_card_sub_self hneZ₁
    omega
  have h6L₁_lt_p : 6 * L₁ < p := by
    have hL₁_r : (L₁ : ℝ) = (#(Z₁ - Z₁) : ℝ) - (#Z₁ : ℝ) := by
      dsimp only [L₁]
      exact Nat.cast_sub hZ₁_le_sub
    have hL₁_le : (L₁ : ℝ) ≤ (K - γ) * (#H : ℝ) := by linarith
    have h6r : (6 * L₁ : ℝ) < (p : ℝ) := by
      have : (6 * (L₁ : ℝ)) < (p : ℝ) := by linarith
      simpa using this
    exact_mod_cast h6r
  -- Step 4: Normalize by `φ h = d₁⁻¹ * (h - x₁)` and eliminate outliers outside `[-L₁, 2 * L₁]`.
  set φ : ZMod p → ZMod p := fun h ↦ d₁⁻¹ * (h - x₁)
  have hφ_inj : Function.Injective φ := by
    intro a b hab
    have hsub : a - x₁ = b - x₁ := mul_left_cancel₀ (inv_ne_zero hd₁_ne) hab
    exact sub_left_inj.mp hsub
  set H' : Finset (ZMod p) := H.image φ
  set H₁' : Finset (ZMod p) := H₁.image φ
  have hH₁'_sub : H₁' ⊆ H' := Finset.image_subset_image hH₁_sub
  have hH'_card : #H' = #H := Finset.card_image_of_injective H hφ_inj
  have hH₁'_card : #H₁' = #H₁ := Finset.card_image_of_injective H₁ hφ_inj
  have hsub_φ_card : ∀ A : Finset (ZMod p), #(A.image φ - A.image φ) = #(A - A) := by
    intro A
    have himg : (A - A).image (fun u : ZMod p ↦ d₁⁻¹ * u) = A.image φ - A.image φ := by
      ext y
      simp only [Finset.mem_image, Finset.mem_sub, φ]
      constructor
      · rintro ⟨u, ⟨a, ha, b, hb, rfl⟩, rfl⟩
        exact ⟨d₁⁻¹ * (a - x₁), ⟨a, ha, rfl⟩, d₁⁻¹ * (b - x₁), ⟨b, hb, rfl⟩, by ring⟩
      · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
        exact ⟨a - b, ⟨a, ha, b, hb, rfl⟩, by ring⟩
    rw [← himg]
    exact Finset.card_image_of_injective _ (mul_right_injective₀ (inv_ne_zero hd₁_ne))
  have hH'_sub_card : #(H' - H') = #(H - H) := hsub_φ_card H
  have hH₁'_sub_card : #(H₁' - H₁') = #(H₁ - H₁) := hsub_φ_card H₁
  have hH₁'_range : ∀ a ∈ H₁', ∃ i : ℕ, i ≤ L₁ ∧ a = (i : ZMod p) := by
    intro a ha
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨i, hi, rfl⟩ := hH₁_ap h hh
    refine ⟨i, hi, ?_⟩
    dsimp only [φ]
    rw [add_sub_cancel_left, nsmul_eq_mul]
    calc
      d₁⁻¹ * ((i : ZMod p) * d₁) = (d₁⁻¹ * d₁) * (i : ZMod p) := by ring
      _ = (i : ZMod p) := by rw [inv_mul_cancel₀ hd₁_ne, one_mul]
  have hno_outlier : ∀ h ∈ H', (h + (L₁ : ZMod p)).val ≤ 3 * L₁ := by
    intro h hh
    by_contra hgt
    push Not at hgt
    have hdisj : Disjoint (H₁'.image (h - ·)) (H₁' - H₁') := by
      rw [Finset.disjoint_left]
      intro y hy1 hy2
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy1
      obtain ⟨b, hb, c, hc, hbc⟩ := Finset.mem_sub.mp hy2
      obtain ⟨i, hi, rfl⟩ := hH₁'_range a ha
      obtain ⟨j, hj, rfl⟩ := hH₁'_range b hb
      obtain ⟨k, hk, rfl⟩ := hH₁'_range c hc
      have heq : h + (L₁ : ZMod p) = ((i + j + (L₁ - k) : ℕ) : ZMod p) := by
        have hsub_cast : ((L₁ - k : ℕ) : ZMod p) = (L₁ : ZMod p) - (k : ZMod p) :=
          Nat.cast_sub hk
        push_cast
        rw [hsub_cast]
        linear_combination -hbc
      have hlt_p : i + j + (L₁ - k) < p := by omega
      have hval : (h + (L₁ : ZMod p)).val = i + j + (L₁ - k) := by
        rw [heq, ZMod.val_natCast_of_lt hlt_p]
      omega
    have hunion_sub : H₁'.image (h - ·) ∪ (H₁' - H₁') ⊆ H' - H' := by
      refine Finset.union_subset ?_ (Finset.sub_subset_sub hH₁'_sub hH₁'_sub)
      intro y hy
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.sub_mem_sub hh (hH₁'_sub ha)
    have hcard_ge : #(H₁'.image (h - ·)) + #(H₁' - H₁') ≤ #(H' - H') := by
      rw [← Finset.card_union_of_disjoint hdisj]
      exact Finset.card_le_card hunion_sub
    have himg_card : #(H₁'.image (h - ·)) = #Z₁ := by
      rw [Finset.card_image_of_injective _ (sub_right_injective), hH₁'_card, hZ₁_card]
    have hsub_ge : 2 * #Z₁ - 1 ≤ #(H₁' - H₁') := by
      rw [hH₁'_sub_card, ← hZ₁_sub_eq]
      exact two_mul_card_sub_one_le_card_sub_self (Finset.card_pos.mp (by omega))
    have h3_le : 3 * #Z₁ - 1 ≤ #(H - H) := by
      rw [← hH'_sub_card]
      omega
    have h3_le_r : 3 * (#Z₁ : ℝ) - 1 ≤ (#(H - H) : ℝ) := by
      have : 3 * #Z₁ ≤ #(H - H) + 1 := by omega
      have : (3 * (#Z₁ : ℝ)) ≤ (#(H - H) : ℝ) + 1 := by exact_mod_cast this
      linarith
    linarith
  -- Step 5: Lift all of `H'` to `Z ⊆ [0, 3 * L₁]` and apply Freiman `3k - 4` a second time.
  set lift₂ : ZMod p → ℤ := fun h ↦ ((h + (L₁ : ZMod p)).val : ℤ)
  set Z : Finset ℤ := H'.image lift₂
  have hlift₂_inv : ∀ h : ZMod p, (lift₂ h : ZMod p) - (L₁ : ZMod p) = h := by
    intro h
    dsimp only [lift₂]
    simp only [Int.cast_natCast, ZMod.natCast_zmod_val, add_sub_cancel_right]
  have hlift₂_inj : Function.Injective lift₂ := by
    intro a b hab
    have := congrArg (fun z : ℤ ↦ (z : ZMod p) - (L₁ : ZMod p)) hab
    simpa only [hlift₂_inv] using this
  have hZ_card : #Z = #H := by
    rw [Finset.card_image_of_injective _ hlift₂_inj, hH'_card]
  have hZ_bounds : ∀ z ∈ Z, 0 ≤ z ∧ z ≤ ((3 * L₁ : ℕ) : ℤ) := by
    intro z hz
    obtain ⟨h, hh, rfl⟩ := Finset.mem_image.mp hz
    exact ⟨Nat.cast_nonneg _, Int.ofNat_le.mpr (hno_outlier h hh)⟩
  have hZ_img_H : Z.image (fun z : ℤ ↦ (x₁ - d₁ * (L₁ : ZMod p)) + d₁ * (z : ZMod p)) = H := by
    ext h
    simp only [Finset.mem_image, Z, H']
    constructor
    · rintro ⟨_, ⟨_, ⟨h₀, hh₀, rfl⟩, rfl⟩, rfl⟩
      have hback : (x₁ - d₁ * (L₁ : ZMod p)) + d₁ * (lift₂ (φ h₀) : ZMod p) = h₀ := by
        have hv : (lift₂ (φ h₀) : ZMod p) = φ h₀ + (L₁ : ZMod p) := by
          dsimp only [lift₂]
          simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
        rw [hv]
        dsimp only [φ]
        calc
          (x₁ - d₁ * (L₁ : ZMod p)) + d₁ * (d₁⁻¹ * (h₀ - x₁) + (L₁ : ZMod p))
              = x₁ + (d₁ * d₁⁻¹) * (h₀ - x₁) := by ring
          _ = h₀ := by rw [mul_inv_cancel₀ hd₁_ne]; ring
      rw [hback]
      exact hh₀
    · intro hh
      refine ⟨lift₂ (φ h), ⟨φ h, ⟨h, hh, rfl⟩, rfl⟩, ?_⟩
      have hv : (lift₂ (φ h) : ZMod p) = φ h + (L₁ : ZMod p) := by
        dsimp only [lift₂]
        simp only [Int.cast_natCast, ZMod.natCast_zmod_val]
      rw [hv]
      dsimp only [φ]
      calc
        (x₁ - d₁ * (L₁ : ZMod p)) + d₁ * (d₁⁻¹ * (h - x₁) + (L₁ : ZMod p))
            = x₁ + (d₁ * d₁⁻¹) * (h - x₁) := by ring
        _ = h := by rw [mul_inv_cancel₀ hd₁_ne]; ring
  have hZ_sub_eq : #(Z - Z) = #(H - H) :=
    card_sub_eq_of_affine_lift (M := 3 * L₁) (by omega) hd₁_ne hZ_bounds hZ_img_H
  have hZ_card_ge : 2 ≤ #Z := by omega
  have hZ_freiman_cond : #(Z - Z) ≤ 3 * #Z - 4 := by
    rw [hZ_sub_eq, hZ_card]
    have hH₁_le_H : (#H₁ : ℝ) ≤ (#H : ℝ) :=
      Nat.cast_le.mpr (Finset.card_le_card hH₁_sub)
    have h1 : (#(H - H) : ℝ) + 4 ≤ 3 * (#H : ℝ) := by linarith
    have h2 : #(H - H) + 4 ≤ 3 * #H := by exact_mod_cast h1
    omega
  obtain ⟨z₂, g₂, hg₂_pos, hg₂_le_span, hZ_ap⟩ :=
    PaperLib.Finset.exists_ap_int_of_card_sub_le hZ_card_ge hZ_freiman_cond
  have hg₂_lt_p : g₂ < p := by
    have hneZ : Z.Nonempty := Finset.card_pos.mp (by omega)
    have hmax := hZ_bounds (Z.max' hneZ) (Finset.max'_mem Z hneZ)
    have hmin := hZ_bounds (Z.min' hneZ) (Finset.min'_mem Z hneZ)
    omega
  have hg₂_zmod_ne : (g₂ : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ g₂ := (ZMod.natCast_eq_zero_iff g₂ p).mp h0
    have := Nat.le_of_dvd hg₂_pos hdvd
    omega
  refine ⟨(x₁ - d₁ * (L₁ : ZMod p)) + d₁ * (z₂ : ZMod p), d₁ * (g₂ : ZMod p),
    mul_ne_zero hd₁_ne hg₂_zmod_ne, fun h hh ↦ ?_⟩
  rw [← hZ_img_H] at hh
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hh
  obtain ⟨i, hi, rfl⟩ := hZ_ap z hz
  refine ⟨i, by omega, ?_⟩
  rw [nsmul_eq_mul]
  push_cast
  ring

/-! ### Non-Vacuity Witness -/

private lemma interval_satisfies_hypotheses {p n : ℕ} [Fact p.Prime]
    (hn : 40 ≤ n) (hp : 51 * n ≤ p) :
    let H : Finset (ZMod p) := (Finset.range n).image (Nat.cast : ℕ → ZMod p)
    let K : ℝ := 2
    let γ : ℝ := 7 / 10
    0 < K ∧ 0 < γ ∧ 2 ≤ #H ∧ #H < p ∧
      (#(H - H) : ℝ) ≤ K * (#H : ℝ) ∧
      K * ((p : ℝ) - (#H : ℝ)) * γ ^ 2 ≤ (p : ℝ) - K * (#H : ℝ) ∧
      K * (#H : ℝ) + 4 ≤ 3 * γ * (#H : ℝ) ∧
      6 * (K - γ) * (#H : ℝ) < (p : ℝ) := by
  intro H K γ
  have hcard : #H = n := by
    have hinj : Set.InjOn (Nat.cast : ℕ → ZMod p) ((Finset.range n : Finset ℕ) : Set ℕ) := by
      intro a ha b hb hab
      have ha' : a < p := by
        have := Finset.mem_range.mp ha
        omega
      have hb' : b < p := by
        have := Finset.mem_range.mp hb
        omega
      have hval := congrArg ZMod.val hab
      simpa only [ZMod.val_natCast_of_lt ha', ZMod.val_natCast_of_lt hb'] using hval
    rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hsub_card : #(H - H) ≤ 2 * n := by
    have hsub : H - H ⊆ (Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).image (Int.cast : ℤ → ZMod p) := by
      intro x hx
      obtain ⟨y₁, hy₁, y₂, hy₂, rfl⟩ := Finset.mem_sub.mp hx
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hy₁
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy₂
      have ha' := Finset.mem_range.mp ha
      have hb' := Finset.mem_range.mp hb
      refine Finset.mem_image.mpr ⟨(a : ℤ) - (b : ℤ), Finset.mem_Icc.mpr ⟨by omega, by omega⟩, ?_⟩
      push_cast
      rfl
    calc
      #(H - H) ≤ #((Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)).image (Int.cast : ℤ → ZMod p)) :=
        Finset.card_le_card hsub
      _ ≤ #(Finset.Icc (-(n : ℤ)) ((n : ℤ) - 1)) := Finset.card_image_le
      _ = 2 * n := by
        rw [Int.card_Icc]
        omega
  have hn_r : (40 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hp_r : 51 * (n : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have hsub_r : (#(H - H) : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast hsub_card
  refine ⟨by norm_num, by norm_num, by omega, by omega, ?_, ?_, ?_, ?_⟩ <;>
    rw [hcard] <;> dsimp only [K, γ] <;> linarith

/-- Non-vacuity check: for any prime `p ≥ 2040`, the interval `{0, 1, ..., 39}` inside `ZMod p`
with `K = 2` and `γ = 7 / 10` satisfies all hypotheses of
`PaperLib.ZMod.exists_ap_cover_of_small_density_sub_self`. -/
example :
    ∃ (p : ℕ) (_ : Fact p.Prime) (H : Finset (ZMod p)) (K γ : ℝ),
      0 < K ∧ 0 < γ ∧ 2 ≤ #H ∧ #H < p ∧
      (#(H - H) : ℝ) ≤ K * (#H : ℝ) ∧
      K * ((p : ℝ) - (#H : ℝ)) * γ ^ 2 ≤ (p : ℝ) - K * (#H : ℝ) ∧
      K * (#H : ℝ) + 4 ≤ 3 * γ * (#H : ℝ) ∧
      6 * (K - γ) * (#H : ℝ) < (p : ℝ) := by
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes 2040
  have : Fact p.Prime := ⟨hp⟩
  exact ⟨p, ⟨hp⟩, _, 2, 7 / 10,
    interval_satisfies_hypotheses (p := p) (n := 40) (by omega) (by omega)⟩

end PaperLib.ZMod
