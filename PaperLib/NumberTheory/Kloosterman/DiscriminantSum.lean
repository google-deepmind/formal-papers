module

public import PaperLib.NumberTheory.Kloosterman.Defs

import TauCeti.NumberTheory.GaussSum.Basic
import TauCeti.NumberTheory.LegendreSymbol.AddCharacter
import TauCeti.NumberTheory.MulChar.Real

/-!
# Quadratic Discriminant Folding, Salié's Formula, and Kloosterman Fourth Moments

Over a finite field $F$ of odd characteristic, the fibers of the rational Laurent phase
$u \mapsto a u + b u^{-1}$ ($a, b \in F^\times$) over $s \in F$ are governed by the quadratic
discriminant $\Delta(s) = s^2 - 4 a b$, folding the untwisted Kloosterman sum into a character sum
twisted by `quadraticChar F`. Twisting instead by `quadraticChar F` yields Salié's sum
`AddChar.salieSum`, whose fibers over $t = w + w^{-1}$ satisfy
$\sum_{w + w^{-1} = t} \chi_F(w) = \chi_F(t + 2) + \chi_F(t - 2)$, collapsing Salié's sum to zero
when $a b$ is a non-square and to $\chi_F(a)\,g(\chi_F, \psi)\,(\psi(2 r) + \psi(-2 r))$ when
$a b = r^2$, with unconditional bound $\|T(\psi; a, b)\| \le 2\sqrt{|F|}$. Over arbitrary finite
fields (including characteristic $2$), counting the inversive-additive shift quadruples
$u + v = x + y$, $u^{-1} + v^{-1} = x^{-1} + y^{-1}$ in $(F^\times)^4$ yields the exact fourth
moments of Kloosterman sums, exhibiting the characteristic-$2$ jump between
$2|F|^3 - 3|F|^2 - 3|F| - 1$ ($\mathrm{char}(F) \ne 2$) and $2|F|^3 - 2|F|^2 - 3|F| - 1$
($\mathrm{char}(F) = 2$).

## Main declarations

- `AddChar.kloostermanSum_eq_sum_quadraticChar_discriminant`,
  `AddChar.kloostermanSum_eq_sum_quadraticChar_discriminant_complex`: quadratic discriminant folding
  $K(\psi; a, b) = \sum_{s \in F} \chi_F(s^2 - 4 a b)\,\psi(s)$ for $a, b \ne 0$ and
  `ringChar F ≠ 2`.
- `AddChar.sum_quadraticChar_fiber_add_inv`, `AddChar.salieSum_eq_zero_of_not_isSquare`,
  `AddChar.salieSum_eq_zero_of_quadraticChar_eq_neg_one`, `AddChar.salieSum_eq_of_mul_eq_sq`,
  `AddChar.salieSum_eq_of_mul_eq_sq_complex`, `AddChar.norm_salieSum_le_two_mul_sqrt_card`:
  Salié's fiber identity, non-square vanishing, closed-form Gauss-sum evaluation on squares, and
  unconditional $2\sqrt{|F|}$ bound.
- `Units.inversiveShiftQuadruples`, `Units.card_inversiveShiftQuadruples_of_char_ne_two`,
  `Units.card_inversiveShiftQuadruples_of_char_eq_two`, `Units.card_inversiveShiftQuadruples`,
  `AddChar.sum_prod_norm_kloostermanSum_pow_four`,
  `AddChar.sum_unit_norm_kloostermanSum_pow_four_of_char_ne_two`,
  `AddChar.sum_unit_norm_kloostermanSum_pow_four_of_char_eq_two`,
  `AddChar.sum_unit_norm_kloostermanSum_pow_four`: inversive shift quadruple counting and exact
  Kloosterman fourth moments across all characteristics, with `ZMod 2`, `ZMod 3`, and `ZMod 5`
  witnesses.

## References

* Alex Iosevich, Gail Jardine, Brian McDonald, *Cycles of arbitrary length in distance graphs on
  $\mathbb{F}_q^d$*, arXiv:2101.00748 (2021) (source licensed under CC BY 4.0).
-/

public section

open Finset

namespace AddChar

/-! ### 1. Quadratic discriminant folding of untwisted Kloosterman sums -/

section DiscriminantFolding

/-- **Quadratic discriminant folding of `AddChar.kloostermanSum`**: over a finite field $F$ with
$\mathrm{char}(F) \ne 2$, for any nontrivial $\psi : F \to S$ valued in an integral domain $S$ and
any $a, b \ne 0$ in $F$,
$K(\psi; a, b) = \sum_{s \in F} \chi_F(s^2 - 4 a b)\,\psi(s)$. -/
theorem kloostermanSum_eq_sum_quadraticChar_discriminant
    {F S : Type*} [Field F] [Fintype F] [Fintype Fˣ] [DecidableEq F] [CommRing S] [IsDomain S]
    (hF : ringChar F ≠ 2) {ψ : AddChar F S} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    kloostermanSum ψ a b = ∑ s : F, (quadraticChar F (s ^ 2 - 4 * a * b) : S) * ψ s := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h2a : 2 * a ≠ 0 := mul_ne_zero h2 ha
  have h4a : 4 * a ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by norm_num, mul_assoc]; exact mul_ne_zero h2 h2a
  rw [kloostermanSum_def, ← sum_fiberwise univ (fun u : Fˣ ↦ a * (u : F) + b * ↑u⁻¹)]
  have hfib (s : F) :
      (#(univ.filter fun u : Fˣ ↦ a * (u : F) + b * ↑u⁻¹ = s) : ℤ) =
        quadraticChar F (s ^ 2 - 4 * a * b) + 1 := by
    rw [← quadraticChar_card_sqrts hF (s ^ 2 - 4 * a * b), Set.toFinset_ofPred]
    congr 1
    refine card_bij (fun u _ ↦ 2 * a * (u : F) - s) ?_ ?_ ?_
    · intro u hu; rw [mem_filter] at hu ⊢
      refine ⟨mem_univ _, ?_⟩
      have hu0 : (u : F) * ↑u⁻¹ = 1 := Units.mul_inv u
      linear_combination (4 * a * (u : F)) * hu.2 - 4 * a * b * hu0
    · intro u₁ _ u₂ _ h
      exact Units.ext (mul_left_cancel₀ h2a (sub_left_inj.mp h))
    · intro z hz; rw [mem_filter] at hz
      let x : F := (z + s) * (2 * a)⁻¹
      have h2ax : 2 * a * x = z + s := by
        dsimp [x]; rw [mul_comm (2 * a), mul_assoc, inv_mul_cancel₀ h2a, mul_one]
      have hquad : a * x ^ 2 - s * x + b = 0 := by
        refine mul_left_cancel₀ h4a ?_
        linear_combination (2 * a * x + z - s) * h2ax + hz.2
      have hx0 : x ≠ 0 := by intro hx0; rw [hx0] at hquad; norm_num at hquad; exact hb hquad
      let u : Fˣ := Units.mk0 x hx0
      refine ⟨u, ?_, ?_⟩
      · rw [mem_filter]; refine ⟨mem_univ _, ?_⟩
        have hu0 : (u : F) * ↑u⁻¹ = 1 := Units.mul_inv u
        have hux : (u : F) = x := rfl
        rw [hux] at hu0 ⊢
        refine mul_left_cancel₀ hx0 ?_
        linear_combination hquad + b * hu0
      · have hux : (u : F) = x := rfl
        rw [hux]; linear_combination h2ax
  have hstep (s : F) :
      (∑ u ∈ univ.filter (fun u : Fˣ ↦ a * (u : F) + b * ↑u⁻¹ = s),
        ψ (a * (u : F) + b * ↑u⁻¹)) =
        (quadraticChar F (s ^ 2 - 4 * a * b) : S) * ψ s + ψ s := by
    rw [sum_congr rfl fun u hu ↦ by rw [(mem_filter.mp hu).2], sum_const, nsmul_eq_mul,
      ← Int.cast_natCast (R := S), hfib s]
    push_cast; ring
  simp_rw [hstep, sum_add_distrib, sum_eq_zero_of_ne_one hψ, add_zero]

/-- Complex specialization of quadratic discriminant folding:
$K(\psi; a, b) = \sum_{s \in F} \chi_F(s^2 - 4 a b)\,\psi(s)$ for $\psi \ne 1$ and $a, b \ne 0$. -/
theorem kloostermanSum_eq_sum_quadraticChar_discriminant_complex
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] [DecidableEq F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) {a b : F} (ha : a ≠ 0) (hb : b ≠ 0) :
    kloostermanSum ψ a b = ∑ s : F, (quadraticChar F (s ^ 2 - 4 * a * b) : ℂ) * ψ s :=
  kloostermanSum_eq_sum_quadraticChar_discriminant hF hψ ha hb

end DiscriminantFolding

/-! ### 2. Salié's closed-form evaluation and square-root bound -/

section SalieEvaluation

/-- **Salié fiber character identity**: over a finite field $F$ with $\mathrm{char}(F) \ne 2$, for
every $t \in F$,
$\sum_{w \in F^\times,\, w + w^{-1} = t} \chi_F(w) = \chi_F(t + 2) + \chi_F(t - 2)$. -/
theorem sum_quadraticChar_fiber_add_inv {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]
    [DecidableEq F] (hF : ringChar F ≠ 2) (t : F) :
    ∑ w ∈ univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t), quadraticChar F (w : F) =
      quadraticChar F (t + 2) + quadraticChar F (t - 2) := by
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 * 2 by norm_num]; exact mul_ne_zero h2 h2
  have hfib_iff (w : Fˣ) : (w : F) + ↑w⁻¹ = t ↔ (2 * (w : F) - t) ^ 2 = t ^ 2 - 4 := by
    have hw : (w : F) * ↑w⁻¹ = 1 := Units.mul_inv w
    refine ⟨fun h ↦ by linear_combination 4 * (w : F) * h - 4 * hw, fun h ↦ ?_⟩
    refine mul_left_cancel₀ (mul_ne_zero h4 w.ne_zero) ?_
    linear_combination h + 4 * hw
  by_cases ht2 : t = 2
  · subst ht2
    have hflt : univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = 2) = {1} := by
      ext w; rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · rw [hfib_iff] at hw
        have hsq0 : 2 * (w : F) - 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hw)
        exact Units.ext (mul_left_cancel₀ h2 (by rw [Units.val_one]; linear_combination hsq0))
      · subst hw; simp only [mem_univ, Units.val_one, inv_one, true_and]; norm_num
    rw [hflt, sum_singleton, Units.val_one, map_one, sub_self, quadraticChar_zero, add_zero,
      show (2 + 2 : F) = 2 ^ 2 by ring, quadraticChar_sq_one' h2]
  by_cases htm2_eq : t = -2
  · subst htm2_eq
    have hflt : univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = -2) = {-1} := by
      ext w; rw [mem_filter, mem_singleton]
      refine ⟨fun ⟨_, hw⟩ ↦ ?_, fun hw ↦ ?_⟩
      · rw [hfib_iff] at hw
        have hsq0 : 2 * (w : F) + 2 = 0 := sq_eq_zero_iff.mp (by linear_combination hw)
        exact Units.ext
          (mul_left_cancel₀ h2 (by rw [Units.val_neg, Units.val_one]; linear_combination hsq0))
      · subst hw; simp only [mem_univ, inv_neg, inv_one, Units.val_neg, Units.val_one, true_and]
        ring
    rw [hflt, sum_singleton, Units.val_neg, Units.val_one, neg_add_cancel, quadraticChar_zero,
      zero_add, show (-2 - 2 : F) = -1 * 2 ^ 2 by ring, map_mul, quadraticChar_sq_one' h2, mul_one]
  · have htp2_ne : t + 2 ≠ 0 := fun h ↦ htm2_eq (eq_neg_of_add_eq_zero_left h)
    have htm2_ne : t - 2 ≠ 0 := sub_ne_zero.mpr ht2
    have hdisc_ne : t ^ 2 - 4 ≠ 0 := by
      rw [show t ^ 2 - 4 = (t + 2) * (t - 2) by ring]; exact mul_ne_zero htp2_ne htm2_ne
    have hcard_sq : #{z : F | z ^ 2 = t ^ 2 - 4}.toFinset =
        (quadraticChar F (t ^ 2 - 4) + 1).toNat := by
      have hc := quadraticChar_card_sqrts hF (t ^ 2 - 4); omega
    have hcard_fib : #(univ.filter fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t) =
        #{z : F | z ^ 2 = t ^ 2 - 4}.toFinset := by
      rw [Set.toFinset_ofPred]
      refine card_bij (fun w _ ↦ 2 * (w : F) - t) ?_ ?_ ?_
      · intro w hw; rw [mem_filter] at hw ⊢; exact ⟨mem_univ _, (hfib_iff w).mp hw.2⟩
      · intro w₁ _ w₂ _ h; exact Units.ext (mul_left_cancel₀ h2 (sub_left_inj.mp h))
      · intro z hz; rw [mem_filter] at hz
        let x : F := (z + t) * 2⁻¹
        have h2x : 2 * x = z + t := by
          dsimp [x]; rw [mul_comm 2, mul_assoc, inv_mul_cancel₀ h2, mul_one]
        have hquad : x ^ 2 - t * x + 1 = 0 := by
          refine mul_left_cancel₀ h4 ?_
          linear_combination (2 * x + z - t) * h2x + hz.2
        have hx0 : x ≠ 0 := by intro h0; rw [h0] at hquad; norm_num at hquad
        let w : Fˣ := Units.mk0 x hx0
        refine ⟨w, ?_, ?_⟩
        · rw [mem_filter]; refine ⟨mem_univ _, (hfib_iff w).mpr ?_⟩
          have hwx : (w : F) = x := rfl
          rw [hwx]; linear_combination (2 * x + z - t) * h2x + hz.2
        · have hwx : (w : F) = x := rfl
          rw [hwx, h2x]; ring
    have hval_tp2 : ∀ w ∈ univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t),
        quadraticChar F (w : F) = quadraticChar F (t + 2) := by
      intro w hw; rw [mem_filter] at hw
      have hwu : (w : F) * ↑w⁻¹ = 1 := Units.mul_inv w
      have htp2 : t + 2 = ((w : F) + 1) ^ 2 * ↑w⁻¹ := by
        linear_combination -hw.2 - ((w : F) + 2) * hwu
      have hwp1_ne : (w : F) + 1 ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at htp2; exact htp2_ne htp2
      rw [htp2, map_mul, quadraticChar_sq_one' hwp1_ne, one_mul, Units.val_inv_eq_inv_val,
        ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv]
    have hval_tm2 : ∀ w ∈ univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t),
        quadraticChar F (w : F) = quadraticChar F (t - 2) := by
      intro w hw; rw [mem_filter] at hw
      have hwu : (w : F) * ↑w⁻¹ = 1 := Units.mul_inv w
      have htm2 : t - 2 = ((w : F) - 1) ^ 2 * ↑w⁻¹ := by
        linear_combination -hw.2 - ((w : F) - 2) * hwu
      have hwm1_ne : (w : F) - 1 ≠ 0 := by
        intro h0; rw [h0, zero_pow two_ne_zero, zero_mul] at htm2; exact htm2_ne htm2
      rw [htm2, map_mul, quadraticChar_sq_one' hwm1_ne, one_mul, Units.val_inv_eq_inv_val,
        ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv]
    by_cases hsq : IsSquare (t ^ 2 - 4)
    · have hq1 : quadraticChar F (t ^ 2 - 4) = 1 :=
        (quadraticChar_one_iff_isSquare hdisc_ne).mpr hsq
      have hcard2 : #(univ.filter fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t) = 2 := by
        rw [hcard_fib, hcard_sq, hq1]; rfl
      rcases card_pos.mp (by omega : 0 < #(univ.filter fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t))
        with ⟨w₀, hw₀⟩
      rw [sum_congr rfl fun w hw ↦ hval_tp2 w hw, sum_const, hcard2, nsmul_eq_mul,
        ← hval_tp2 w₀ hw₀, hval_tm2 w₀ hw₀]
      ring
    · have hqm1 : quadraticChar F (t ^ 2 - 4) = -1 :=
        quadraticChar_neg_one_iff_not_isSquare.mpr hsq
      have hcard0 : univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t) = ∅ := by
        rw [← card_eq_zero, hcard_fib, hcard_sq, hqm1]; rfl
      rw [hcard0, sum_empty]
      have hprod : quadraticChar F (t + 2) * quadraticChar F (t - 2) = -1 := by
        rw [← map_mul, show (t + 2) * (t - 2) = t ^ 2 - 4 by ring, hqm1]
      rcases quadraticChar_dichotomy htp2_ne with h1 | h1 <;>
        rcases quadraticChar_dichotomy htm2_ne with h2' | h2' <;>
        rw [h1, h2'] at hprod ⊢ <;> omega

/-- **Salié's vanishing on non-squares**: for $a, b \ne 0$ in a finite field $F$ such that $a b$ is
not a square in $F$, `AddChar.salieSum ψ a b = 0` in any commutative ring $S$ without $2$-torsion
(in particular over `ℂ`, `ℝ`, `ℚ`, or `ℤ`). -/
theorem salieSum_eq_zero_of_not_isSquare {F S : Type*} [Field F] [Fintype F] [CommRing S]
    (hS : Function.Injective (fun x : S ↦ 2 * x)) (ψ : AddChar F S) {a b : F} (ha : a ≠ 0)
    (hb : b ≠ 0) (hab : ¬ IsSquare (a * b)) :
    salieSum ψ a b = 0 := by
  classical
  have hqab : quadraticChar F (a * b) = -1 := quadraticChar_neg_one_iff_not_isSquare.mpr hab
  let c : Fˣ := Units.mk0 b hb * (Units.mk0 a ha)⁻¹
  let e : Fˣ ≃ Fˣ := (Equiv.inv Fˣ).trans (Equiv.mulLeft c)
  have hdouble : salieSum ψ a b = -salieSum ψ a b := by
    conv_lhs => rw [salieSum_eq_sum]
    conv_rhs => rw [salieSum_eq_sum, ← sum_neg_distrib]
    refine (Fintype.sum_equiv e _ _ fun u ↦ ?_).symm
    have he : e u = c * u⁻¹ := rfl
    have heu : (e u : F) = b * a⁻¹ * ↑u⁻¹ := by
      rw [he, Units.val_mul, Units.val_mul, Units.val_inv_eq_inv_val]; rfl
    have heu_inv : (↑(e u)⁻¹ : F) = a * b⁻¹ * (u : F) := by
      rw [he, mul_inv_rev, inv_inv, Units.val_mul]
      have hcinv : (↑c⁻¹ : F) = a * b⁻¹ := by
        dsimp [c]; rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val]; rfl
      rw [hcinv]; ring
    have hphase : a * (e u : F) + b * ↑(e u)⁻¹ = a * (u : F) + b * ↑u⁻¹ := by
      rw [heu, heu_inv]
      have ha1 : a * a⁻¹ = 1 := mul_inv_cancel₀ ha
      have hb1 : b * b⁻¹ = 1 := mul_inv_cancel₀ hb
      linear_combination b * ↑u⁻¹ * ha1 + a * (u : F) * hb1
    have hchar : quadraticChar F (e u : F) = -quadraticChar F (u : F) := by
      rw [heu, map_mul, map_mul, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv,
        Units.val_inv_eq_inv_val, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv,
        ← map_mul, mul_comm b a, hqab, neg_one_mul]
    rw [hphase, hchar, Int.cast_neg, neg_mul]
  exact hS (by dsimp; linear_combination hdouble)

/-- Quadratic-character formulation of Salié non-square vanishing over `ℂ`: if
$\chi_F(a b) = -1$, then $T(\psi; a, b) = 0$. -/
theorem salieSum_eq_zero_of_quadraticChar_eq_neg_one {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (ψ : AddChar F ℂ) {a b : F} (hq : quadraticChar F (a * b) = -1) :
    salieSum ψ a b = 0 := by
  have hab_nsq : ¬ IsSquare (a * b) := quadraticChar_neg_one_iff_not_isSquare.mp hq
  have hab_ne : a * b ≠ 0 := fun h0 ↦ hab_nsq (h0 ▸ IsSquare.zero)
  exact salieSum_eq_zero_of_not_isSquare (mul_right_injective₀ two_ne_zero) ψ
    (left_ne_zero_of_mul hab_ne) (right_ne_zero_of_mul hab_ne) hab_nsq

/-- **Salié's closed-form evaluation on squares**: over a finite field $F$ with
$\mathrm{char}(F) \ne 2$, for any commutative target ring $S$, additive character
$\psi : F \to S$, and $a, b, r \in F$ with $r \ne 0$ satisfying $a b = r^2$ (whence $a, b \ne 0$),
$T(\psi; a, b) = \chi_F(a)\,g(\chi_F, \psi)\,(\psi(2 r) + \psi(-2 r))$. -/
theorem salieSum_eq_of_mul_eq_sq {F S : Type*} [Field F] [Fintype F] [DecidableEq F] [CommRing S]
    (hF : ringChar F ≠ 2) (ψ : AddChar F S) {a b r : F} (hr : r ≠ 0) (hab : a * b = r ^ 2) :
    salieSum ψ a b =
      (quadraticChar F a : S) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom S)) ψ *
        (ψ (2 * r) + ψ (-(2 * r))) := by
  have ha : a ≠ 0 := left_ne_zero_of_mul (hab.symm ▸ pow_ne_zero 2 hr)
  let c : Fˣ := Units.mk0 r hr * (Units.mk0 a ha)⁻¹
  have hc_coe : (c : F) = r * a⁻¹ := rfl
  have hcinv_coe : (↑c⁻¹ : F) = a * r⁻¹ := by
    dsimp [c]
    rw [mul_inv_rev, inv_inv, Units.val_mul, Units.val_inv_eq_inv_val, Units.val_mk0, Units.val_mk0]
  have hac : a * (c : F) = r := by rw [hc_coe, mul_comm r, ← mul_assoc, mul_inv_cancel₀ ha, one_mul]
  have hbc : b * ↑c⁻¹ = r := by
    rw [hcinv_coe]
    have hr1 : r * r⁻¹ = 1 := mul_inv_cancel₀ hr
    linear_combination r⁻¹ * hab + r * hr1
  have hqc : quadraticChar F (c : F) = quadraticChar F a * quadraticChar F r := by
    rw [hc_coe, map_mul, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv, mul_comm]
  rw [salieSum_eq_sum]
  have hreidx : (∑ u : Fˣ, (quadraticChar F (u : F) : S) * ψ (a * (u : F) + b * ↑u⁻¹)) =
      (quadraticChar F a : S) * (quadraticChar F r : S) *
        ∑ w : Fˣ, (quadraticChar F (w : F) : S) * ψ (r * ((w : F) + ↑w⁻¹)) := by
    rw [mul_sum]
    refine (Fintype.sum_equiv (Equiv.mulLeft c) _ _ fun w ↦ ?_).symm
    have hcw0 : Equiv.mulLeft c w = c * w := rfl
    rw [hcw0]
    have hcw : ((c * w : Fˣ) : F) = (c : F) * (w : F) := rfl
    have hcwinv : (↑(c * w)⁻¹ : F) = ↑c⁻¹ * ↑w⁻¹ := by rw [mul_inv_rev, Units.val_mul, mul_comm]
    have hphase : a * ((c * w : Fˣ) : F) + b * ↑(c * w)⁻¹ = r * ((w : F) + ↑w⁻¹) := by
      rw [hcw, hcwinv, ← mul_assoc a, hac, ← mul_assoc b, hbc, mul_add]
    rw [hphase, hcw, map_mul (quadraticChar F), hqc, Int.cast_mul, Int.cast_mul]; ring
  rw [hreidx]
  have hgroup : (∑ w : Fˣ, (quadraticChar F (w : F) : S) * ψ (r * ((w : F) + ↑w⁻¹))) =
      ∑ t : F, ((quadraticChar F (t + 2) : S) + (quadraticChar F (t - 2) : S)) * ψ (r * t) := by
    rw [← sum_fiberwise univ (fun w : Fˣ ↦ (w : F) + ↑w⁻¹)]
    refine sum_congr rfl fun t _ ↦ ?_
    have h1 : (∑ w ∈ univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t),
        (quadraticChar F (w : F) : S) * ψ (r * ((w : F) + ↑w⁻¹))) =
        (∑ w ∈ univ.filter (fun w : Fˣ ↦ (w : F) + ↑w⁻¹ = t),
          (quadraticChar F (w : F) : S)) * ψ (r * t) := by
      rw [sum_mul]; exact sum_congr rfl fun w hw ↦ by rw [(mem_filter.mp hw).2]
    rw [h1, ← Int.cast_sum, sum_quadraticChar_fiber_add_inv hF t, Int.cast_add]
  rw [hgroup]
  let χS : MulChar F S := (quadraticChar F).ringHomComp (Int.castRingHom S)
  have hχS (y : F) : χS y = (quadraticChar F y : S) := rfl
  have hsum_plus : (∑ t : F, (quadraticChar F (t + 2) : S) * ψ (r * t)) =
      (quadraticChar F r : S) * gaussSum χS ψ * ψ (-(2 * r)) := by
    have hbij : (∑ t : F, (quadraticChar F (t + 2) : S) * ψ (r * t)) =
        ∑ y : F, (quadraticChar F (r⁻¹ * y) : S) * (ψ y * ψ (-(2 * r))) := by
      refine Fintype.sum_bijective (fun t : F ↦ r * (t + 2))
        ((Equiv.addRight (2 : F)).trans (Equiv.mulLeft₀ r hr)).bijective _ _ fun t ↦ ?_
      have hrt : r⁻¹ * (r * (t + 2)) = t + 2 := inv_mul_cancel_left₀ hr (t + 2)
      have hpsi : ψ (r * (t + 2)) * ψ (-(2 * r)) = ψ (r * t) := by
        rw [← ψ.map_add_eq_mul]; exact congrArg ψ (by ring)
      rw [hrt, hpsi]
    rw [hbij]
    have hpull (y : F) : (quadraticChar F (r⁻¹ * y) : S) * (ψ y * ψ (-(2 * r))) =
        (quadraticChar F r : S) * (χS y * ψ y) * ψ (-(2 * r)) := by
      rw [map_mul, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv, Int.cast_mul, ← hχS y]
      ring
    simp_rw [hpull, ← sum_mul, ← mul_sum]; rfl
  have hsum_minus : (∑ t : F, (quadraticChar F (t - 2) : S) * ψ (r * t)) =
      (quadraticChar F r : S) * gaussSum χS ψ * ψ (2 * r) := by
    have hbij : (∑ t : F, (quadraticChar F (t - 2) : S) * ψ (r * t)) =
        ∑ y : F, (quadraticChar F (r⁻¹ * y) : S) * (ψ y * ψ (2 * r)) := by
      refine Fintype.sum_bijective (fun t : F ↦ r * (t - 2))
        ((Equiv.subRight (2 : F)).trans (Equiv.mulLeft₀ r hr)).bijective _ _ fun t ↦ ?_
      have hrt : r⁻¹ * (r * (t - 2)) = t - 2 := inv_mul_cancel_left₀ hr (t - 2)
      have hpsi : ψ (r * (t - 2)) * ψ (2 * r) = ψ (r * t) := by
        rw [← ψ.map_add_eq_mul]; exact congrArg ψ (by ring)
      rw [hrt, hpsi]
    rw [hbij]
    have hpull (y : F) : (quadraticChar F (r⁻¹ * y) : S) * (ψ y * ψ (2 * r)) =
        (quadraticChar F r : S) * (χS y * ψ y) * ψ (2 * r) := by
      rw [map_mul, ← MulChar.inv_apply', (quadraticChar_isQuadratic F).inv, Int.cast_mul, ← hχS y]
      ring
    simp_rw [hpull, ← sum_mul, ← mul_sum]; rfl
  have hsplit :
      (∑ t : F, ((quadraticChar F (t + 2) : S) + (quadraticChar F (t - 2) : S)) * ψ (r * t)) =
        (∑ t : F, (quadraticChar F (t + 2) : S) * ψ (r * t)) +
          ∑ t : F, (quadraticChar F (t - 2) : S) * ψ (r * t) := by
    simp_rw [add_mul, sum_add_distrib]
  rw [hsplit, hsum_plus, hsum_minus]
  have hqr2 : (quadraticChar F r : S) * (quadraticChar F r : S) = 1 := by
    rw [← Int.cast_mul, ← sq, quadraticChar_sq_one hr, Int.cast_one]
  linear_combination (quadraticChar F a : S) * gaussSum χS ψ * (ψ (2 * r) + ψ (-(2 * r))) * hqr2

/-- Complex specialization of Salié's closed-form evaluation on squares. -/
theorem salieSum_eq_of_mul_eq_sq_complex {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (ψ : AddChar F ℂ) {a b r : F} (hr : r ≠ 0) (hab : a * b = r ^ 2) :
    salieSum ψ a b =
      (quadraticChar F a : ℂ) * gaussSum ((quadraticChar F).ringHomComp (Int.castRingHom ℂ)) ψ *
        (ψ (2 * r) + ψ (-(2 * r))) :=
  salieSum_eq_of_mul_eq_sq hF ψ hr hab

/-- **Salié's sharp square-root bound**: over a finite field $F$ with $\mathrm{char}(F) \ne 2$,
for every nontrivial complex additive character $\psi \ne 1$ and all $a, b \in F$,
$\|T(\psi; a, b)\| \le 2\sqrt{|F|}$. -/
theorem norm_salieSum_le_two_mul_sqrt_card {F : Type*} [Field F] [Fintype F]
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) (a b : F) :
    ‖salieSum ψ a b‖ ≤ 2 * Real.sqrt (Fintype.card F) := by
  classical
  let χC : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
  have hχ_ne : χC ≠ 1 :=
    (MulChar.ringHomComp_ne_one_iff Int.cast_injective).mpr (quadraticChar_ne_one hF)
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  have hg_norm : ‖gaussSum χC ψ‖ = Real.sqrt (Fintype.card F) :=
    TauCeti.norm_gaussSum hχ_ne hprim
  have hg_inv_norm : ‖gaussSum χC⁻¹ ψ‖ = Real.sqrt (Fintype.card F) := by
    have hq : χC.IsQuadratic := (quadraticChar_isQuadratic F).comp _
    rw [hq.inv, hg_norm]
  by_cases ha : a = 0
  · subst ha
    by_cases hb : b = 0
    · subst hb
      rw [salieSum_def, mulCharKloostermanSum_zero_zero_of_ne_one ψ hχ_ne, norm_zero]
      positivity
    · rw [salieSum_def, mulCharKloostermanSum_zero_left ψ χC hb, norm_mul,
        show ‖χC b‖ = 1 by simpa using χC.norm_apply_unit (Units.mk0 b hb), one_mul, hg_inv_norm]
      linarith [Real.sqrt_nonneg (Fintype.card F)]
  · by_cases hb : b = 0
    · subst hb
      rw [salieSum_def, mulCharKloostermanSum_zero_right ψ χC ha, norm_mul,
        show ‖χC⁻¹ a‖ = 1 by simpa using χC⁻¹.norm_apply_unit (Units.mk0 a ha), one_mul, hg_norm]
      linarith [Real.sqrt_nonneg (Fintype.card F)]
    · by_cases hsq : IsSquare (a * b)
      · rcases hsq with ⟨r, hr_eq⟩
        have hr : r ≠ 0 := fun h0 ↦ mul_ne_zero ha hb (by rw [hr_eq, h0, mul_zero])
        rw [salieSum_eq_of_mul_eq_sq hF ψ hr (hr_eq.trans (sq r).symm), norm_mul, norm_mul]
        have hqa_norm : ‖(quadraticChar F a : ℂ)‖ = 1 := by
          change ‖χC a‖ = 1
          simpa using χC.norm_apply_unit (Units.mk0 a ha)
        have hpsi_le : ‖ψ (2 * r) + ψ (-(2 * r))‖ ≤ 2 :=
          (norm_add_le _ _).trans (by rw [ψ.norm_apply, ψ.norm_apply]; norm_num)
        rw [hqa_norm, one_mul, hg_norm]
        nlinarith [Real.sqrt_nonneg (Fintype.card F)]
      · rw [salieSum_eq_zero_of_not_isSquare (mul_right_injective₀ two_ne_zero) ψ ha hb hsq,
          norm_zero]
        positivity

end SalieEvaluation

end AddChar

/-! ### 3. Multiplicative-additive shift counting and exact Kloosterman fourth moments -/

section InversiveShiftQuadruples

/-- Finite set $\mathcal{N}(F)$ of unit quadruples $(u, v, x, y) \in (F^\times)^4$ over a field $F$
satisfying the simultaneous additive and inversive shift equations
$u + v = x + y$ and $u^{-1} + v^{-1} = x^{-1} + y^{-1}$. -/
def Units.inversiveShiftQuadruples (F : Type*) [Field F] [Fintype Fˣ] [DecidableEq F] :
    Finset (Fˣ × Fˣ × Fˣ × Fˣ) :=
  univ.filter fun q ↦
    (q.1 : F) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
      ((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) = ((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F)

/-- Defining filter characterization of `Units.inversiveShiftQuadruples`. -/
theorem Units.inversiveShiftQuadruples_def (F : Type*) [Field F] [Fintype Fˣ] [DecidableEq F] :
    Units.inversiveShiftQuadruples F =
      univ.filter fun q ↦
        (q.1 : F) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
          ((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) =
            ((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F) := by rfl

/-- Membership criterion for `Units.inversiveShiftQuadruples F`: a unit quadruple lies in
$\mathcal{N}(F)$ if and only if its first two and last two coordinates share both their sum and the
sum of their inverses. -/
@[simp, grind =] theorem Units.mem_inversiveShiftQuadruples {F : Type*} [Field F] [Fintype Fˣ]
    [DecidableEq F] {q : Fˣ × Fˣ × Fˣ × Fˣ} :
    q ∈ Units.inversiveShiftQuadruples F ↔
      (q.1 : F) + q.2.1 = q.2.2.1 + q.2.2.2 ∧
        ((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) =
          ((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F) := by
  simp only [Units.inversiveShiftQuadruples_def, mem_filter, mem_univ, true_and]

private lemma shift_eq_iff_pair_eq_or_swap {F : Type*} [Field F] {u v x y : Fˣ}
    (hsum_ne : (u : F) + (v : F) ≠ 0) :
    ((u : F) + (v : F) = (x : F) + (y : F) ∧
      (↑u⁻¹ : F) + ↑v⁻¹ = ↑x⁻¹ + ↑y⁻¹) ↔
      (x = u ∧ y = v) ∨ (x = v ∧ y = u) := by
  refine ⟨fun ⟨hadd, hinv⟩ ↦ ?_, ?_⟩
  · have hu : (u : F) * ↑u⁻¹ = 1 := Units.mul_inv u
    have hv : (v : F) * ↑v⁻¹ = 1 := Units.mul_inv v
    have hx : (x : F) * ↑x⁻¹ = 1 := Units.mul_inv x
    have hy : (y : F) * ↑y⁻¹ = 1 := Units.mul_inv y
    have huv_inv : ((u : F) + (v : F)) = ((u : F) * (v : F)) * ((↑u⁻¹ : F) + ↑v⁻¹) := by
      linear_combination -(v : F) * hu - (u : F) * hv
    have hxy_inv : ((x : F) + (y : F)) = ((x : F) * (y : F)) * ((↑x⁻¹ : F) + ↑y⁻¹) := by
      linear_combination -(y : F) * hx - (x : F) * hy
    have hinv_ne : (↑x⁻¹ : F) + ↑y⁻¹ ≠ 0 := by
      intro h0; rw [h0, mul_zero, ← hadd] at hxy_inv; exact hsum_ne hxy_inv
    have hprod : (u : F) * (v : F) = (x : F) * (y : F) := by
      refine mul_right_cancel₀ hinv_ne ?_
      calc (u : F) * (v : F) * ((↑x⁻¹ : F) + ↑y⁻¹)
          = (u : F) * (v : F) * ((↑u⁻¹ : F) + ↑v⁻¹) := by rw [hinv]
        _ = (u : F) + (v : F) := huv_inv.symm
        _ = (x : F) + (y : F) := hadd
        _ = (x : F) * (y : F) * ((↑x⁻¹ : F) + ↑y⁻¹) := hxy_inv
    have hfac : ((x : F) - (u : F)) * ((x : F) - (v : F)) = 0 := by
      linear_combination -(x : F) * hadd + hprod
    rcases mul_eq_zero.mp hfac with hxu | hxv
    · have hx_eq : (x : F) = (u : F) := sub_eq_zero.mp hxu
      exact Or.inl ⟨Units.ext hx_eq, Units.ext (by linear_combination -hadd - hx_eq)⟩
    · have hx_eq : (x : F) = (v : F) := sub_eq_zero.mp hxv
      exact Or.inr ⟨Units.ext hx_eq, Units.ext (by linear_combination -hadd - hx_eq)⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨rfl, rfl⟩
    · exact ⟨add_comm _ _, add_comm _ _⟩

private lemma shift_eq_of_sum_eq_zero {F : Type*} [Field F] {u v x y : Fˣ}
    (huv : (u : F) + (v : F) = 0) :
    ((u : F) + (v : F) = (x : F) + (y : F) ∧
      (↑u⁻¹ : F) + ↑v⁻¹ = ↑x⁻¹ + ↑y⁻¹) ↔ y = -x := by
  have hv : v = -u := Units.ext (by rw [Units.val_neg]; exact eq_neg_of_add_eq_zero_right huv)
  subst hv
  have hinv_neg (z : Fˣ) : (↑z⁻¹ : F) + ↑(-z)⁻¹ = 0 := by
    rw [inv_neg, Units.val_neg, add_neg_cancel]
  rw [huv, hinv_neg u]
  refine ⟨fun ⟨hxy, _⟩ ↦
    Units.ext (by rw [Units.val_neg]; exact eq_neg_of_add_eq_zero_right hxy.symm),
    fun hy ↦ by subst hy; exact ⟨by rw [Units.val_neg, add_neg_cancel], (hinv_neg x).symm⟩⟩

private lemma card_inversiveShiftQuadruples_eq_sum {F : Type*} [Field F] [Fintype Fˣ]
    [DecidableEq F] :
    #(Units.inversiveShiftQuadruples F) =
      ∑ u : Fˣ, ∑ v : Fˣ, if v = -u then Fintype.card Fˣ else if v = u then 1 else 2 := by
  have hbij : #(Units.inversiveShiftQuadruples F) =
      ∑ u : Fˣ, ∑ v : Fˣ,
        #(univ.filter fun xy : Fˣ × Fˣ ↦
          (u : F) + (v : F) = (xy.1 : F) + (xy.2 : F) ∧
            (↑u⁻¹ : F) + ↑v⁻¹ = ↑xy.1⁻¹ + ↑xy.2⁻¹) := by
    rw [Units.inversiveShiftQuadruples_def, card_eq_sum_ones, sum_filter]
    simp_rw [card_eq_sum_ones, sum_filter]
    have hprod_uv :
        (∑ u : Fˣ, ∑ v : Fˣ, ∑ xy : Fˣ × Fˣ,
          if (u : F) + (v : F) = (xy.1 : F) + (xy.2 : F) ∧
            ((u⁻¹ : Fˣ) : F) + ((v⁻¹ : Fˣ) : F) = ((xy.1⁻¹ : Fˣ) : F) + ((xy.2⁻¹ : Fˣ) : F)
          then 1 else 0) =
        ∑ p : (Fˣ × Fˣ) × (Fˣ × Fˣ),
          if (p.1.1 : F) + p.1.2 = p.2.1 + p.2.2 ∧
            ((p.1.1⁻¹ : Fˣ) : F) + ((p.1.2⁻¹ : Fˣ) : F) =
              ((p.2.1⁻¹ : Fˣ) : F) + ((p.2.2⁻¹ : Fˣ) : F)
          then 1 else 0 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    rw [hprod_uv]
    let e : (Fˣ × Fˣ) × (Fˣ × Fˣ) ≃ Fˣ × Fˣ × Fˣ × Fˣ :=
      { toFun := fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
        invFun := fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    exact (Fintype.sum_equiv e _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl).symm
  rw [hbij]
  refine sum_congr rfl fun u _ ↦ sum_congr rfl fun v _ ↦ ?_
  have hzero_iff : (u : F) + (v : F) = 0 ↔ v = -u :=
    ⟨fun h ↦ Units.ext (by rw [Units.val_neg]; exact eq_neg_of_add_eq_zero_right h),
      fun h ↦ by subst h; rw [Units.val_neg, add_neg_cancel]⟩
  split_ifs with hv_neg hv_eq
  · have huv0 : (u : F) + (v : F) = 0 := hzero_iff.mpr hv_neg
    simp_rw [shift_eq_of_sum_eq_zero huv0]
    refine card_bij (fun xy _ ↦ xy.1) (fun _ _ ↦ mem_univ _) ?_ ?_
    · rintro ⟨x₁, y₁⟩ h₁ ⟨x₂, y₂⟩ h₂ hxeq
      rw [mem_filter] at h₁ h₂; dsimp at hxeq h₁ h₂
      subst hxeq; exact Prod.ext rfl (h₁.2.trans h₂.2.symm)
    · intro x _; exact ⟨(x, -x), mem_filter.mpr ⟨mem_univ _, rfl⟩, rfl⟩
  · have huv_ne : (u : F) + (v : F) ≠ 0 := mt hzero_iff.mp hv_neg
    subst hv_eq
    simp_rw [shift_eq_iff_pair_eq_or_swap huv_ne, or_self]
    have hflt : (univ.filter fun xy : Fˣ × Fˣ ↦ xy.1 = v ∧ xy.2 = v) = {(v, v)} := by
      ext ⟨x, y⟩; simp
    rw [hflt, card_singleton]
  · have huv_ne : (u : F) + (v : F) ≠ 0 := mt hzero_iff.mp hv_neg
    simp_rw [shift_eq_iff_pair_eq_or_swap huv_ne]
    have hflt : (univ.filter fun xy : Fˣ × Fˣ ↦ (xy.1 = u ∧ xy.2 = v) ∨ (xy.1 = v ∧ xy.2 = u)) =
        {(u, v), (v, u)} := by ext ⟨x, y⟩; simp [Prod.ext_iff]
    rw [hflt, card_pair (fun h ↦ hv_eq (Prod.mk.inj h).2)]

/-- **Odd-characteristic inversive shift quadruple count**: when $\mathrm{char}(F) \ne 2$,
$|\mathcal{N}(F)| = 3(|F| - 1)(|F| - 2)$. -/
theorem Units.card_inversiveShiftQuadruples_of_char_ne_two
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] [DecidableEq F] (hF : ringChar F ≠ 2) :
    #(Units.inversiveShiftQuadruples F) = 3 * (Fintype.card F - 1) * (Fintype.card F - 2) := by
  rw [card_inversiveShiftQuadruples_eq_sum]
  have h2 : (2 : F) ≠ 0 := Ring.two_ne_zero hF
  have hrow (u : Fˣ) :
      (∑ v : Fˣ, if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) =
        Fintype.card Fˣ + 1 + 2 * (Fintype.card Fˣ - 2) := by
    have hne : -u ≠ u := fun h ↦
      mul_ne_zero h2 u.ne_zero (by
        have hval := congrArg Units.val h; rw [Units.val_neg] at hval; linear_combination -hval)
    have hsplit1 := add_sum_erase univ
      (fun v : Fˣ ↦ if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) (mem_univ (-u))
    rw [← hsplit1, ite_eq_left rfl]
    have hmem_u : u ∈ univ.erase (-u) := mem_erase.mpr ⟨hne.symm, mem_univ u⟩
    have hsplit2 := add_sum_erase (univ.erase (-u))
      (fun v : Fˣ ↦ if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) hmem_u
    rw [← hsplit2, ite_eq_right hne.symm, ite_eq_left rfl]
    have hrest : ∑ v ∈ (univ.erase (-u)).erase u,
        (if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) =
        2 * (Fintype.card Fˣ - 2) := by
      have hc1 : ∀ v ∈ (univ.erase (-u)).erase u,
          (if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) = 2 := by
        intro v hv; rw [mem_erase, mem_erase] at hv; rw [ite_eq_right hv.2.1, ite_eq_right hv.1]
      rw [sum_congr rfl hc1, sum_const, card_erase_of_mem hmem_u, card_erase_of_mem (mem_univ _),
        card_univ, Nat.nsmul_eq_mul]
      omega
    rw [hrest]; omega
  simp_rw [hrow, sum_const, card_univ, ← Nat.card_eq_fintype_card, Nat.card_units,
    Nat.card_eq_fintype_card, Nat.nsmul_eq_mul]
  have hcard : 3 ≤ Fintype.card F := by
    have h1 : 1 < Fintype.card F := Fintype.one_lt_card
    have hodd : Fintype.card F % 2 = 1 := FiniteField.odd_card_of_char_ne_two hF
    omega
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 3 := ⟨Fintype.card F - 3, by omega⟩
  rw [hm]
  have hs1 : m + 3 - 1 = m + 2 := by omega
  have hs2 : m + 3 - 2 = m + 1 := by omega
  have hs3 : m + 2 - 2 = m := by omega
  rw [hs1, hs2, hs3]; ring

/-- **Characteristic-$2$ inversive shift quadruple count**: when $\mathrm{char}(F) = 2$,
$|\mathcal{N}(F)| = (|F| - 1)(3|F| - 5)$. -/
theorem Units.card_inversiveShiftQuadruples_of_char_eq_two
    {F : Type*} [Field F] [Fintype F] [Fintype Fˣ] [DecidableEq F] (hF : ringChar F = 2) :
    #(Units.inversiveShiftQuadruples F) = (Fintype.card F - 1) * (3 * Fintype.card F - 5) := by
  rw [card_inversiveShiftQuadruples_eq_sum]
  have hchar : CharP F 2 := hF ▸ ringChar.charP F
  have hneg (u : Fˣ) : -u = u := Units.ext (by rw [Units.val_neg]; exact CharTwo.neg_eq (u : F))
  have hrow (u : Fˣ) :
      (∑ v : Fˣ, if v = -u then Fintype.card Fˣ else if v = u then 1 else 2) =
        Fintype.card Fˣ + 2 * (Fintype.card Fˣ - 1) := by
    simp_rw [hneg]
    have hsplit := add_sum_erase univ
      (fun v : Fˣ ↦ if v = u then Fintype.card Fˣ else if v = u then 1 else 2) (mem_univ u)
    rw [← hsplit, ite_eq_left rfl]
    have hrest : ∑ v ∈ univ.erase u,
        (if v = u then Fintype.card Fˣ else if v = u then 1 else 2) =
        2 * (Fintype.card Fˣ - 1) := by
      have hc1 : ∀ v ∈ univ.erase u,
          (if v = u then Fintype.card Fˣ else if v = u then 1 else 2) = 2 := by
        intro v hv; rw [mem_erase] at hv; rw [ite_eq_right hv.1, ite_eq_right hv.1]
      rw [sum_congr rfl hc1, sum_const, card_erase_of_mem (mem_univ u), card_univ, Nat.nsmul_eq_mul]
      omega
    rw [hrest]
  simp_rw [hrow, sum_const, card_univ, ← Nat.card_eq_fintype_card, Nat.card_units,
    Nat.card_eq_fintype_card, Nat.nsmul_eq_mul]
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨m, hm⟩ : ∃ m, Fintype.card F = m + 2 := ⟨Fintype.card F - 2, by omega⟩
  rw [hm]
  have hs1 : m + 2 - 1 = m + 1 := by omega
  have hs2 : m + 1 - 1 = m := by omega
  have hs3 : 3 * (m + 2) - 5 = 3 * m + 1 := by omega
  rw [hs1, hs2, hs3]; ring

/-- **Unified inversive shift quadruple count** over any finite field $F$:
$|\mathcal{N}(F)| = (|F| - 1)(3|F| - 5)$ if $\mathrm{char}(F) = 2$, and
$3(|F| - 1)(|F| - 2)$ otherwise. -/
theorem Units.card_inversiveShiftQuadruples (F : Type*) [Field F] [Fintype F] [Fintype Fˣ]
    [DecidableEq F] :
    #(Units.inversiveShiftQuadruples F) =
      if ringChar F = 2 then (Fintype.card F - 1) * (3 * Fintype.card F - 5)
      else 3 * (Fintype.card F - 1) * (Fintype.card F - 2) := by
  split_ifs with hF
  · exact Units.card_inversiveShiftQuadruples_of_char_eq_two hF
  · exact Units.card_inversiveShiftQuadruples_of_char_ne_two hF

end InversiveShiftQuadruples

namespace AddChar

section FourthMoments

variable {F : Type*} [Field F] [Fintype F] [Fintype Fˣ]

/-- **Two-parameter Kloosterman fourth moment** via additive character orthogonality:
$\sum_{(a, b) \in F \times F} \|K(\psi; a, b)\|^4 = |F|^2\,|\mathcal{N}(F)|$ for $\psi \ne 1$. -/
theorem sum_prod_norm_kloostermanSum_pow_four [DecidableEq F] {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ ab : F × F, ‖kloostermanSum ψ ab.1 ab.2‖ ^ 4 =
      (Fintype.card F : ℝ) ^ 2 * (#(Units.inversiveShiftQuadruples F) : ℝ) := by
  have hprim : ψ.IsPrimitive := IsPrimitive.of_ne_one hψ
  suffices hC : (∑ ab : F × F, (‖kloostermanSum ψ ab.1 ab.2‖ ^ 4 : ℂ)) =
      (Fintype.card F : ℂ) ^ 2 * (#(Units.inversiveShiftQuadruples F) : ℂ) by exact_mod_cast hC
  have hnorm4 (a b : F) : (‖kloostermanSum ψ a b‖ ^ 4 : ℂ) =
      (kloostermanSum ψ a b * kloostermanSum ψ a b) *
        (star (kloostermanSum ψ a b) * star (kloostermanSum ψ a b)) := by
    have h2 : (‖kloostermanSum ψ a b‖ ^ 2 : ℂ) =
        kloostermanSum ψ a b * star (kloostermanSum ψ a b) := by
      rw [RCLike.star_def, Complex.mul_conj']
    calc (‖kloostermanSum ψ a b‖ ^ 4 : ℂ)
        = (‖kloostermanSum ψ a b‖ ^ 2 : ℂ) * (‖kloostermanSum ψ a b‖ ^ 2 : ℂ) := by ring
      _ = _ := by rw [h2]; ring
  have hstar_neg (a b : F) : star (kloostermanSum ψ a b) =
      ∑ x : Fˣ, ψ (-(a * (x : F) + b * ↑x⁻¹)) := by
    rw [kloostermanSum_def, star_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    rw [RCLike.star_def, ← map_neg_eq_conj]
  have h4sum (ab : F × F) : (‖kloostermanSum ψ ab.1 ab.2‖ ^ 4 : ℂ) =
      ∑ q : Fˣ × Fˣ × Fˣ × Fˣ,
        ψ (ab.1 * ((q.1 : F) + q.2.1 - (q.2.2.1 + q.2.2.2))) *
          ψ (ab.2 * (((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) -
            (((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F)))) := by
    rw [hnorm4, hstar_neg, kloostermanSum_def, sum_mul_sum, sum_mul_sum,
      ← Fintype.sum_prod_type', ← Fintype.sum_prod_type', sum_mul_sum, ← Fintype.sum_prod_type']
    let e : (Fˣ × Fˣ) × (Fˣ × Fˣ) ≃ Fˣ × Fˣ × Fˣ × Fˣ :=
      { toFun := fun p ↦ (p.1.1, p.1.2, p.2.1, p.2.2)
        invFun := fun q ↦ ((q.1, q.2.1), (q.2.2.1, q.2.2.2))
        left_inv := fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl
        right_inv := fun ⟨_, _, _, _⟩ ↦ rfl }
    refine Fintype.sum_equiv e _ _ fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ ?_
    simp only [e, Equiv.coe_fn_mk, ← ψ.map_add_eq_mul]
    exact congrArg ψ (by ring)
  simp_rw [h4sum]; rw [sum_comm]
  have hshift (d : F) : ∑ x : F, ψ (x * d) = if d = 0 then (Fintype.card F : ℂ) else 0 := by
    rw [sum_mulShift d hprim]
    by_cases hd : d = 0
    · rw [ite_eq_left hd, ite_eq_left hd]
    · rw [ite_eq_right hd, ite_eq_right hd, Nat.cast_zero]
  have hinner (q : Fˣ × Fˣ × Fˣ × Fˣ) :
      (∑ ab : F × F,
        ψ (ab.1 * ((q.1 : F) + q.2.1 - (q.2.2.1 + q.2.2.2))) *
          ψ (ab.2 * (((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) -
            (((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F))))) =
      if q ∈ Units.inversiveShiftQuadruples F then (Fintype.card F : ℂ) ^ 2 else 0 := by
    rw [Fintype.sum_prod_type]
    change (∑ a : F, ∑ b : F,
      ψ (a * ((q.1 : F) + q.2.1 - (q.2.2.1 + q.2.2.2))) *
        ψ (b * (((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) -
          (((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F))))) = _
    rw [← sum_mul_sum, hshift, hshift]
    simp only [Units.mem_inversiveShiftQuadruples, sub_eq_zero]
    by_cases h1 : (q.1 : F) + q.2.1 = q.2.2.1 + q.2.2.2
    · by_cases h2 :
        ((q.1⁻¹ : Fˣ) : F) + ((q.2.1⁻¹ : Fˣ) : F) =
          ((q.2.2.1⁻¹ : Fˣ) : F) + ((q.2.2.2⁻¹ : Fˣ) : F)
      · rw [ite_eq_left h1, ite_eq_left h2, ite_eq_left ⟨h1, h2⟩, sq]
      · rw [ite_eq_right h2, mul_zero, ite_eq_right (fun h : _ ∧ _ ↦ h2 h.2)]
    · rw [ite_eq_right h1, zero_mul, ite_eq_right (fun h : _ ∧ _ ↦ h1 h.1)]
  simp_rw [hinner, sum_ite_mem, univ_inter, sum_const, nsmul_eq_mul, mul_comm]

private lemma sum_prod_norm_kloostermanSum_pow_four_split {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ ab : F × F, ‖kloostermanSum ψ ab.1 ab.2‖ ^ 4 =
      ((Fintype.card F : ℝ) - 1) ^ 4 + 2 * ((Fintype.card F : ℝ) - 1) +
        ((Fintype.card F : ℝ) - 1) * ∑ x : Fˣ, ‖kloostermanSum ψ 1 (x : F)‖ ^ 4 := by
  have hcard_ge : 1 ≤ Fintype.card F := Fintype.card_pos
  have hcard_units : (Fintype.card Fˣ : ℝ) = (Fintype.card F : ℝ) - 1 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_units, Nat.card_eq_fintype_card,
      Nat.cast_sub hcard_ge, Nat.cast_one]
  rw [Fintype.sum_prod_type,
    Fintype.sum_eq_zero_add_sum_units (fun a : F ↦ ∑ b : F, ‖kloostermanSum ψ a b‖ ^ 4)]
  have h0 : ∑ b : F, ‖kloostermanSum ψ 0 b‖ ^ 4 =
      ((Fintype.card F : ℝ) - 1) ^ 4 + ((Fintype.card F : ℝ) - 1) := by
    rw [Fintype.sum_eq_zero_add_sum_units (fun b : F ↦ ‖kloostermanSum ψ 0 b‖ ^ 4),
      kloostermanSum_zero_zero, norm_natCast, hcard_units]
    have h0u (u : Fˣ) : ‖kloostermanSum ψ 0 (u : F)‖ ^ 4 = 1 := by
      rw [kloostermanSum_zero_left hψ u.ne_zero, norm_neg, norm_one, one_pow]
    simp_rw [h0u, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard_units]
  have hu (u : Fˣ) : ∑ b : F, ‖kloostermanSum ψ (u : F) b‖ ^ 4 =
      1 + ∑ x : Fˣ, ‖kloostermanSum ψ 1 (x : F)‖ ^ 4 := by
    rw [Fintype.sum_eq_zero_add_sum_units (fun b : F ↦ ‖kloostermanSum ψ (u : F) b‖ ^ 4),
      kloostermanSum_zero_right hψ u.ne_zero, norm_neg, norm_one, one_pow]
    congr 1
    refine Fintype.sum_equiv (Equiv.mulLeft u) _ _ fun v ↦ ?_
    change ‖kloostermanSum ψ (u : F) (v : F)‖ ^ 4 =
      ‖kloostermanSum ψ 1 ((u * v : Fˣ) : F)‖ ^ 4
    rw [Units.val_mul, ← kloostermanSum_unit_left]
  simp_rw [h0, hu, sum_add_distrib, sum_const, card_univ, nsmul_eq_mul, mul_one, hcard_units]
  ring

/-- **Exact Kloosterman fourth moment in odd characteristic**: for $\mathrm{char}(F) \ne 2$ and
$\psi \ne 1$,
$\sum_{x \in F^\times} \|K(\psi; 1, x)\|^4 = 2|F|^3 - 3|F|^2 - 3|F| - 1$. -/
theorem sum_unit_norm_kloostermanSum_pow_four_of_char_ne_two
    (hF : ringChar F ≠ 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : Fˣ, ‖kloostermanSum ψ 1 (x : F)‖ ^ 4 =
      2 * (Fintype.card F : ℝ) ^ 3 - 3 * (Fintype.card F : ℝ) ^ 2 -
        3 * (Fintype.card F : ℝ) - 1 := by
  classical
  have h1 := sum_prod_norm_kloostermanSum_pow_four hψ
  rw [sum_prod_norm_kloostermanSum_pow_four_split hψ,
    Units.card_inversiveShiftQuadruples_of_char_ne_two hF] at h1
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqm1_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    linarith
  have hcast : ((3 * (Fintype.card F - 1) * (Fintype.card F - 2) : ℕ) : ℝ) =
      3 * ((Fintype.card F : ℝ) - 1) * ((Fintype.card F : ℝ) - 2) := by
    push_cast [Nat.one_le_of_lt Fintype.one_lt_card, hcard]; rfl
  rw [hcast] at h1
  refine mul_left_cancel₀ hqm1_ne ?_
  linarith

/-- **Exact Kloosterman fourth moment in characteristic $2$**: for $\mathrm{char}(F) = 2$ and
$\psi \ne 1$,
$\sum_{x \in F^\times} \|K(\psi; 1, x)\|^4 = 2|F|^3 - 2|F|^2 - 3|F| - 1$. -/
theorem sum_unit_norm_kloostermanSum_pow_four_of_char_eq_two
    (hF : ringChar F = 2) {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : Fˣ, ‖kloostermanSum ψ 1 (x : F)‖ ^ 4 =
      2 * (Fintype.card F : ℝ) ^ 3 - 2 * (Fintype.card F : ℝ) ^ 2 -
        3 * (Fintype.card F : ℝ) - 1 := by
  classical
  have h1 := sum_prod_norm_kloostermanSum_pow_four hψ
  rw [sum_prod_norm_kloostermanSum_pow_four_split hψ,
    Units.card_inversiveShiftQuadruples_of_char_eq_two hF] at h1
  have hcard : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have hqm1_ne : (Fintype.card F : ℝ) - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (Fintype.card F : ℝ) := by exact_mod_cast Fintype.one_lt_card (α := F)
    linarith
  have hcast : (((Fintype.card F - 1) * (3 * Fintype.card F - 5) : ℕ) : ℝ) =
      ((Fintype.card F : ℝ) - 1) * (3 * (Fintype.card F : ℝ) - 5) := by
    have h5 : 5 ≤ 3 * Fintype.card F := by omega
    rw [Nat.cast_mul, Nat.cast_sub (by omega), Nat.cast_sub h5, Nat.cast_mul]
    norm_num
  rw [hcast] at h1
  refine mul_left_cancel₀ hqm1_ne ?_
  linarith

/-- **Unified Kloosterman fourth moment across all characteristics**: for any finite field $F$ and
nontrivial $\psi : F \to \mathbb{C}$,
$\sum_{x \in F^\times} \|K(\psi; 1, x)\|^4$ equals $2|F|^3 - 2|F|^2 - 3|F| - 1$ when
$\mathrm{char}(F) = 2$ and $2|F|^3 - 3|F|^2 - 3|F| - 1$ when $\mathrm{char}(F) \ne 2$. -/
theorem sum_unit_norm_kloostermanSum_pow_four {ψ : AddChar F ℂ} (hψ : ψ ≠ 1) :
    ∑ x : Fˣ, ‖kloostermanSum ψ 1 (x : F)‖ ^ 4 =
      if ringChar F = 2 then
        2 * (Fintype.card F : ℝ) ^ 3 - 2 * (Fintype.card F : ℝ) ^ 2 -
          3 * (Fintype.card F : ℝ) - 1
      else
        2 * (Fintype.card F : ℝ) ^ 3 - 3 * (Fintype.card F : ℝ) ^ 2 -
          3 * (Fintype.card F : ℝ) - 1 := by
  split_ifs with hF
  · exact sum_unit_norm_kloostermanSum_pow_four_of_char_eq_two hF hψ
  · exact sum_unit_norm_kloostermanSum_pow_four_of_char_ne_two hF hψ

end FourthMoments

end AddChar

/-! ### 4. Concrete `[Nontrivial]` witnesses across odd and even characteristics -/

section Witnesses

/-- Active positive and negative membership witnesses for `Units.inversiveShiftQuadruples` on the
nontrivial finite field `ZMod 5`, together with its exact cardinality $3 \cdot 4 \cdot 3 = 36$. -/
theorem Units.exists_inversiveShiftQuadruples_mem_and_not_mem_zmod_five :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        #(Units.inversiveShiftQuadruples (ZMod 5)) = 36 ∧
        (∃ q : (ZMod 5)ˣ × (ZMod 5)ˣ × (ZMod 5)ˣ × (ZMod 5)ˣ,
          q ∈ Units.inversiveShiftQuadruples (ZMod 5)) ∧
        (∃ q : (ZMod 5)ˣ × (ZMod 5)ˣ × (ZMod 5)ˣ × (ZMod 5)ˣ,
          q ∉ Units.inversiveShiftQuadruples (ZMod 5)) := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  have hcard : #(Units.inversiveShiftQuadruples (ZMod 5)) = 36 := by
    rw [Units.card_inversiveShiftQuadruples_of_char_ne_two hchar, ZMod.card]
  let u2 : (ZMod 5)ˣ := Units.mk0 2 (by decide)
  refine ⟨hp, inferInstance, hcard, ⟨(1, 1, 1, 1), by simp⟩, ⟨(1, 1, 1, u2), ?_⟩⟩
  rw [Units.mem_inversiveShiftQuadruples]
  rintro ⟨hadd, -⟩
  exact absurd hadd (by decide)

/-- Characteristic-$2$ witness on `ZMod 2`: $\sum_{x \in (\mathrm{ZMod}\,2)^\times}
\|K(\psi_2; 1, x)\|^4 = 1$, matching $2 \cdot 2^3 - 2 \cdot 2^2 - 3 \cdot 2 - 1 = 1$. -/
theorem AddChar.sum_unit_norm_kloostermanSum_pow_four_zmod_two :
    ∃ _ : Fact (Nat.Prime 2),
      Nontrivial (ZMod 2) ∧
        ∑ x : (ZMod 2)ˣ, ‖AddChar.kloostermanSum (ZMod.stdAddChar (N := 2)) 1 (x : ZMod 2)‖ ^ 4 =
          1 := by
  let hp : Fact (Nat.Prime 2) := ⟨by decide⟩
  refine ⟨hp, inferInstance, ?_⟩
  have hchar : ringChar (ZMod 2) = 2 := ZMod.ringChar_zmod_n 2
  rw [AddChar.sum_unit_norm_kloostermanSum_pow_four_of_char_eq_two hchar
    (AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 2)), ZMod.card]
  norm_num

/-- Odd-characteristic witness on `ZMod 3`: $\sum_{x \in (\mathrm{ZMod}\,3)^\times}
\|K(\psi_3; 1, x)\|^4 = 17$, matching $2 \cdot 3^3 - 3 \cdot 3^2 - 3 \cdot 3 - 1 = 17$. -/
theorem AddChar.sum_unit_norm_kloostermanSum_pow_four_zmod_three :
    ∃ _ : Fact (Nat.Prime 3),
      Nontrivial (ZMod 3) ∧
        ∑ x : (ZMod 3)ˣ, ‖AddChar.kloostermanSum (ZMod.stdAddChar (N := 3)) 1 (x : ZMod 3)‖ ^ 4 =
          17 := by
  let hp : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨hp, inferInstance, ?_⟩
  have hchar : ringChar (ZMod 3) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  rw [AddChar.sum_unit_norm_kloostermanSum_pow_four_of_char_ne_two hchar
    (AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 3)), ZMod.card]
  norm_num

/-- Concrete Salié witness on `ZMod 5`: $T(\psi_5; 1, 2) = 0$ (non-square $1 \cdot 2 = 2$),
$T(\psi_5; 1, 1) = g(\chi_5, \psi_5)\,(\psi_5(2) + \psi_5(-2))$ (square $1 \cdot 1 = 1^2$), and
$\|T(\psi_5; a, b)\| \le 2\sqrt{5}$ for all $a, b \in \mathrm{ZMod}\,5$. -/
theorem AddChar.salieSum_zmod_five_nonsquare_and_square :
    ∃ _ : Fact (Nat.Prime 5),
      Nontrivial (ZMod 5) ∧
        AddChar.salieSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 2 = 0 ∧
        AddChar.salieSum (ZMod.stdAddChar (N := 5)) (1 : ZMod 5) 1 =
          gaussSum ((quadraticChar (ZMod 5)).ringHomComp (Int.castRingHom ℂ))
            (ZMod.stdAddChar (N := 5)) *
            (ZMod.stdAddChar (N := 5) 2 + ZMod.stdAddChar (N := 5) (-2)) ∧
        ∀ a b : ZMod 5,
          ‖AddChar.salieSum (ZMod.stdAddChar (N := 5)) a b‖ ≤ 2 * Real.sqrt 5 := by
  let hp : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hchar : ringChar (ZMod 5) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; decide
  refine ⟨hp, inferInstance, ?_, ?_, fun a b ↦ ?_⟩
  · refine AddChar.salieSum_eq_zero_of_not_isSquare (mul_right_injective₀ two_ne_zero) _
      (by decide) (by decide) ?_
    rw [one_mul]
    decide
  · have hev := AddChar.salieSum_eq_of_mul_eq_sq_complex hchar (ZMod.stdAddChar (N := 5))
      (a := 1) (b := 1) (r := 1) one_ne_zero (by norm_num)
    simpa only [map_one, Int.cast_one, one_mul, mul_one] using hev
  · simpa only [ZMod.card, Nat.cast_ofNat] using
      AddChar.norm_salieSum_le_two_mul_sqrt_card hchar
        (AddChar.IsPrimitive.ne_one (ZMod.isPrimitive_stdAddChar 5)) a b

end Witnesses
