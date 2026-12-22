module

public import PaperLib.KnotTheory.BraidWord.StrandPerm
public import PaperLib.KnotTheory.Braid.HalfTwist
public import TauCeti.KnotTheory.Burau.Normalization

import PaperLib.KnotTheory.Burau.HeckeTower
import PaperLib.KnotTheory.Burau.SquierForm
import PaperLib.KnotTheory.Braid.HomflySkein
import TauCeti.KnotTheory.Markov.Alexander
import TauCeti.KnotTheory.Markov.Skein

/-!
# Closed-Braid Alexander Duality, Symmetries, and Connected-Sum Multiplicativity

This module establishes the Markov-quotient descent, $s = 1$ component-count specialization, scalar
base change, orientation-reversal and strand-flip invariance, mirror-reflection and Laurent
parameter reciprocity laws governed by $(-1)^{c(\beta) - 1}$, disjoint-union vanishing, and
connected-sum multiplicativity for the unnormalized Burau corner-minor invariant
`TauCeti.MarkovBraid.burauAlexander` and the Markov-normalized Burau–Alexander invariant
`TauCeti.MarkovBraid.normalizedBurauAlexander` over arbitrary commutative rings.

## Main declarations

- **Markov-quotient invariant**: `TauCeti.MarkovBraid.normalizedBurauAlexander_one_param`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_def`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_toMarkovQuotient`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_one`,
  `TauCeti.MarkovQuotient.eq_normalizedBurauAlexander_iff`.
- **Symmetries and parameter reciprocity**: `TauCeti.MarkovBraid.map_burauAlexander`,
  `TauCeti.MarkovBraid.map_normalizedBurauAlexander`,
  `TauCeti.MarkovQuotient.map_normalizedBurauAlexander`,
  `TauCeti.MarkovBraid.burauAlexander_reverse`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_reverse`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_reverseMulAut`,
  `TauCeti.BraidGroup.flip_eq_strandRev`, `TauCeti.MarkovBraid.burauAlexander_flip`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_flip`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_mirror`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_inv`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_mirror_eq_inv`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_neg`,
  `TauCeti.MarkovBraid.burauAlexander_mirror`, `TauCeti.MarkovBraid.burauAlexander_inv`,
  `TauCeti.MarkovBraid.IsKnot.normalizedBurauAlexander_mirror`,
  `TauCeti.MarkovBraid.IsKnot.normalizedBurauAlexander_inv`,
  `TauCeti.MarkovBraid.IsKnot.normalizedBurauAlexander_neg`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_mirror`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_inv`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_neg`.
- **Disjoint unions and connected sums**: `TauCeti.MarkovBraid.burauAlexander_disjointUnion`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_disjointUnion`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_disjointUnion`,
  `TauCeti.MarkovQuotient.normalizedBurauAlexander_mul`,
  `TauCeti.MarkovBraid.normalizedBurauAlexander_connectedSum`,
  `TauCeti.MarkovBraid.burauAlexander_connectedSum`.

## References

* Anwesh Ray, *On the distribution of Alexander polynomials in certain families of closed
  braids*, arXiv:2212.10689 (2022) (source licensed under CC BY 4.0).
-/

public noncomputable section

namespace TauCeti

open PaperLib

/-! ### Private universal free quadratic square-root extension $R[X] / (X^2 - t)$ -/

section QuadExtension

private structure QuadSqrt (R : Type*) (t : R) where
  fst : R
  snd : R

@[ext] private theorem quadSqrt_ext {R : Type*} {t : R} {x y : QuadSqrt R t}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by cases x; cases y; congr

section CommRing
variable {R : Type*} [CommRing R]

private instance instZeroQuadSqrt {t : R} : Zero (QuadSqrt R t) := ⟨⟨0, 0⟩⟩

private instance instOneQuadSqrt {t : R} : One (QuadSqrt R t) := ⟨⟨1, 0⟩⟩

private instance instAddQuadSqrt {t : R} : Add (QuadSqrt R t) :=
  ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩

private instance instNegQuadSqrt {t : R} : Neg (QuadSqrt R t) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩

private instance instSubQuadSqrt {t : R} : Sub (QuadSqrt R t) :=
  ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩

private instance instMulQuadSqrt {t : R} : Mul (QuadSqrt R t) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst + t * x.snd * y.snd, x.fst * y.snd + x.snd * y.fst⟩⟩

private lemma quadSqrt_zero_fst {t : R} : (0 : QuadSqrt R t).fst = 0 := rfl

private lemma quadSqrt_zero_snd {t : R} : (0 : QuadSqrt R t).snd = 0 := rfl

private lemma quadSqrt_one_fst {t : R} : (1 : QuadSqrt R t).fst = 1 := rfl

private lemma quadSqrt_one_snd {t : R} : (1 : QuadSqrt R t).snd = 0 := rfl

private lemma quadSqrt_add_fst {t : R} (x y : QuadSqrt R t) :
    (x + y).fst = x.fst + y.fst := rfl

private lemma quadSqrt_add_snd {t : R} (x y : QuadSqrt R t) :
    (x + y).snd = x.snd + y.snd := rfl

private lemma quadSqrt_mul_fst {t : R} (x y : QuadSqrt R t) :
    (x * y).fst = x.fst * y.fst + t * x.snd * y.snd := rfl

private lemma quadSqrt_mul_snd {t : R} (x y : QuadSqrt R t) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst := rfl

private instance instCommRingQuadSqrt {t : R} : CommRing (QuadSqrt R t) where
  nsmul n x := ⟨n • x.fst, n • x.snd⟩
  zsmul n x := ⟨n • x.fst, n • x.snd⟩
  natCast n := ⟨n, 0⟩
  intCast n := ⟨n, 0⟩
  add_assoc x y z := quadSqrt_ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero_add x := quadSqrt_ext (zero_add _) (zero_add _)
  add_zero x := quadSqrt_ext (add_zero _) (add_zero _)
  nsmul_zero x := quadSqrt_ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n x := quadSqrt_ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul_zero' x := quadSqrt_ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n x := quadSqrt_ext (SubNegMonoid.zsmul_succ' n x.fst)
    (SubNegMonoid.zsmul_succ' n x.snd)
  zsmul_neg' n x := quadSqrt_ext (SubNegMonoid.zsmul_neg' n x.fst)
    (SubNegMonoid.zsmul_neg' n x.snd)
  neg_add_cancel x := quadSqrt_ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm x y := quadSqrt_ext (add_comm _ _) (add_comm _ _)
  sub_eq_add_neg x y := quadSqrt_ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  natCast_zero := quadSqrt_ext Nat.cast_zero rfl
  natCast_succ n := quadSqrt_ext (Nat.cast_succ n) (add_zero 0).symm
  intCast_ofNat n := quadSqrt_ext (Int.cast_natCast n) rfl
  intCast_negSucc n := quadSqrt_ext (Int.cast_negSucc n) neg_zero.symm
  mul_assoc _ _ _ := by ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd] <;> ring
  one_mul _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_one_fst, quadSqrt_one_snd,
      one_mul, mul_zero, zero_mul, add_zero]
  mul_one _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_one_fst, quadSqrt_one_snd,
      mul_one, mul_zero, add_zero, zero_add]
  left_distrib _ _ _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_add_fst, quadSqrt_add_snd] <;>
      ring
  right_distrib _ _ _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_add_fst, quadSqrt_add_snd] <;>
      ring
  zero_mul _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_zero_fst, quadSqrt_zero_snd,
      zero_mul, mul_zero, add_zero]
  mul_zero _ := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_zero_fst, quadSqrt_zero_snd,
      mul_zero, add_zero]
  mul_comm _ _ := by ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd] <;> ring

private def quadInl (t : R) : R →+* QuadSqrt R t where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' _ _ := by ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, mul_zero, zero_mul,
    add_zero]
  map_zero' := rfl
  map_add' _ _ := by ext <;> simp only [quadSqrt_add_fst, quadSqrt_add_snd, add_zero]

private lemma quadInl_injective (t : R) : Function.Injective (quadInl t) :=
  fun _ _ h ↦ congrArg QuadSqrt.fst h

private def quadSqrtUnit (t : Rˣ) : (QuadSqrt R (t : R))ˣ where
  val := ⟨0, 1⟩
  inv := ⟨0, ((t⁻¹ : Rˣ) : R)⟩
  val_inv := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_one_fst, quadSqrt_one_snd,
      zero_mul, mul_zero, mul_one, zero_add, add_zero, Units.mul_inv]
  inv_val := by
    ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrt_one_fst, quadSqrt_one_snd,
      mul_zero, mul_one, zero_add, add_zero, Units.mul_inv]

private lemma quadSqrtUnit_sq (t : Rˣ) :
    quadSqrtUnit t ^ 2 = Units.map (quadInl (t : R)).toMonoidHom t := by
  apply Units.ext; rw [Units.val_pow_eq_pow_val, sq]
  ext <;> simp only [quadSqrt_mul_fst, quadSqrt_mul_snd, quadSqrtUnit, quadInl, Units.coe_map,
    RingHom.toMonoidHom_eq_coe, MonoidHom.coe_ofClass, RingHom.coe_mk, MonoidHom.coe_mk,
    OneHom.coe_mk, mul_zero, mul_one, zero_add, add_zero]

private lemma quadSqrtUnit_zpow_two_mul (t : Rˣ) (k : ℤ) :
    quadSqrtUnit t ^ (2 * k) = Units.map (quadInl (t : R)).toMonoidHom (t ^ k) := by
  rw [zpow_mul, zpow_two, ← sq, quadSqrtUnit_sq, map_zpow]

private lemma eq_of_normalized_quadSqrt (t : Rˣ) (p : ℕ) (e₁ e₂ : ℤ)
    {a b c : QuadSqrt R (t : R)} {k : ℤ} (hk : -e₁ + e₂ = 2 * k)
    (h : (-1 : QuadSqrt R (t : R)) ^ p *
        ((quadSqrtUnit t ^ e₁ : (QuadSqrt R (t : R))ˣ) : QuadSqrt R (t : R)) * a =
      c * ((-1 : QuadSqrt R (t : R)) ^ p *
        ((quadSqrtUnit t ^ e₂ : (QuadSqrt R (t : R))ˣ) : QuadSqrt R (t : R)) * b)) :
    a = c * quadInl (t : R) ((t ^ k : Rˣ) : R) * b := by
  let v : QuadSqrt R (t : R) := (-1 : QuadSqrt R (t : R)) ^ p *
    ((quadSqrtUnit t ^ (-e₁) : (QuadSqrt R (t : R))ˣ) : QuadSqrt R (t : R))
  have hsign : (-1 : QuadSqrt R (t : R)) ^ p * (-1 : QuadSqrt R (t : R)) ^ p = 1 := by
    rw [← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]
  have hv₁ : v * ((-1 : QuadSqrt R (t : R)) ^ p *
      ((quadSqrtUnit t ^ e₁ : (QuadSqrt R (t : R))ˣ) : QuadSqrt R (t : R))) = 1 := by
    calc v * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₁))
        = ((-1 : QuadSqrt R (t : R)) ^ p * (-1 : QuadSqrt R (t : R)) ^ p) *
            (↑(quadSqrtUnit t ^ (-e₁)) * ↑(quadSqrtUnit t ^ e₁)) := by simp only [v]; ring
      _ = 1 := by
          rw [hsign, one_mul, ← Units.val_mul, ← zpow_add, neg_add_cancel, zpow_zero,
            Units.val_one]
  have hv₂ : v * ((-1 : QuadSqrt R (t : R)) ^ p *
      ((quadSqrtUnit t ^ e₂ : (QuadSqrt R (t : R))ˣ) : QuadSqrt R (t : R))) =
      quadInl (t : R) ((t ^ k : Rˣ) : R) := by
    calc v * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₂))
        = ((-1 : QuadSqrt R (t : R)) ^ p * (-1 : QuadSqrt R (t : R)) ^ p) *
            (↑(quadSqrtUnit t ^ (-e₁)) * ↑(quadSqrtUnit t ^ e₂)) := by simp only [v]; ring
      _ = quadInl (t : R) ((t ^ k : Rˣ) : R) := by
          rw [hsign, one_mul, ← Units.val_mul, ← zpow_add, hk, quadSqrtUnit_zpow_two_mul,
            Units.coe_map]
          rfl
  calc a = (v * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₁))) * a := by
        rw [hv₁, one_mul]
    _ = v * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₁) * a) := by ring
    _ = v * (c * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₂) * b)) :=
        congrArg (v * ·) h
    _ = c * (v * ((-1 : QuadSqrt R (t : R)) ^ p * ↑(quadSqrtUnit t ^ e₂))) * b := by ring
    _ = c * quadInl (t : R) ((t ^ k : Rˣ) : R) * b := by rw [hv₂]

end CommRing
end QuadExtension

/-! ### Markov-quotient Burau–Alexander invariant -/

namespace MarkovBraid
open BraidGroup

/-- At $s = 1$, the normalized Burau–Alexander invariant equals $1$ on knot presentations
($c(\beta) = 1$) and $0$ on multi-component link presentations ($c(\beta) \neq 1$). -/
theorem normalizedBurauAlexander_one_param {R : Type*} [CommRing R] (β : MarkovBraid) :
    β.normalizedBurauAlexander (1 : Rˣ) = if β.componentCount = 1 then 1 else 0 := by
  have hc : Polynomial.eval 0 β.conwayPolynomial = if β.componentCount = 1 then 1 else 0 := by
    refine congrFun (eq_of_skein (R := ℤ) (M := ℤ) 1 0 0
      (F := fun γ ↦ Polynomial.eval 0 γ.conwayPolynomial)
      (G := fun γ ↦ if γ.componentCount = 1 then 1 else 0)
      (fun _ _ h ↦ by rw [h.conwayPolynomial_eq]) (fun _ _ h ↦ by rw [h.componentCount_eq])
      (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ by simp) (fun n b ↦ ?_) (by simp)) β
    · have h := congrArg (Polynomial.eval 0) (conwayPolynomial_skein 1 c i)
      simp only [one_mul, Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_X,
        zero_mul] at h
      simpa using h
    · simp only [inv_one, Units.val_one, smul_eq_mul, one_mul, zero_mul]
      have heq : (MarkovBraid.mk n (sigma (n := n + 1) i * c)).componentCount =
          (MarkovBraid.mk n ((sigma (n := n + 1) i)⁻¹ * c)).componentCount := by
        rw [componentCount_eq_orbitCount, componentCount_eq_orbitCount]; dsimp only
        rw [map_mul, map_mul, map_inv, permHom_sigma,
          inv_eq_of_mul_eq_one_right (transposition_mul_self (n := n + 1) i)]
      rw [heq, sub_self]
    · simp only [zero_smul, componentCount_strandIncl]
      have hpos := (MarkovBraid.mk n b).componentCount_pos
      exact ite_eq_right (by omega)
  rw [β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial (1 : Rˣ), inv_one, Units.val_one,
    sub_self]
  have hev : Polynomial.eval₂ (Int.castRingHom R) 0 β.conwayPolynomial =
      Int.castRingHom R (Polynomial.eval 0 β.conwayPolynomial) := by
    rw [← Polynomial.eval₂_id, Polynomial.hom_eval₂, RingHom.comp_id, map_zero]
  rw [hev, hc]; split_ifs <;> simp

end MarkovBraid

namespace MarkovQuotient
open PaperLib.MarkovQuotient
open PaperLib.MarkovBraid (toMarkovQuotient)
section QuotientInvariant
variable {R : Type*} [CommRing R]

/-- The **Markov-quotient Burau–Alexander invariant** $\widetilde{\Delta}_R^{\mathrm{Bur}}(-; s)$
on Markov equivalence classes $q \in \mathcal{M}$ at a square-root unit parameter $s \in R^\times$,
descending `TauCeti.MarkovBraid.normalizedBurauAlexander`. -/
def normalizedBurauAlexander (q : MarkovQuotient) (s : Rˣ) : R :=
  Quotient.liftOn q (fun β ↦ β.normalizedBurauAlexander s)
    fun _ _ h ↦ h.normalizedBurauAlexander_eq s

/-- Defining equation for `TauCeti.MarkovQuotient.normalizedBurauAlexander`. -/
theorem normalizedBurauAlexander_def (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q s =
      Quotient.liftOn q (fun β ↦ β.normalizedBurauAlexander s)
        fun _ _ h ↦ h.normalizedBurauAlexander_eq s := (rfl)

/-- Evaluating `MarkovQuotient.normalizedBurauAlexander` on `toMarkovQuotient β` recovers
`β.normalizedBurauAlexander`. -/
@[simp, grind =]
theorem normalizedBurauAlexander_toMarkovQuotient (β : MarkovBraid) (s : Rˣ) :
    normalizedBurauAlexander (toMarkovQuotient β) s = β.normalizedBurauAlexander s := (rfl)

/-- At $s = 1$, the Markov-quotient Burau–Alexander invariant equals $1$ when $q$ has component
count $1$ and $0$ otherwise. -/
@[simp] theorem normalizedBurauAlexander_one (q : MarkovQuotient) :
    normalizedBurauAlexander q (1 : Rˣ) = if q.componentCount = 1 then 1 else 0 :=
  Quotient.inductionOn q fun β ↦ by
    change normalizedBurauAlexander (toMarkovQuotient β) (1 : Rˣ) =
      if (toMarkovQuotient β).componentCount = 1 then 1 else 0
    rw [normalizedBurauAlexander_toMarkovQuotient, componentCount_toMarkovQuotient,
      β.normalizedBurauAlexander_one_param]

/-- Uniqueness characterization of `TauCeti.MarkovQuotient.normalizedBurauAlexander` as the unique
function on `MarkovQuotient` factoring `MarkovBraid.normalizedBurauAlexander` along
`PaperLib.MarkovBraid.toMarkovQuotient`. -/
theorem eq_normalizedBurauAlexander_iff (F : MarkovQuotient → R) (s : Rˣ) :
    (∀ β : MarkovBraid, F (toMarkovQuotient β) = β.normalizedBurauAlexander s) ↔
      F = fun q ↦ normalizedBurauAlexander q s :=
  ⟨fun hF ↦ funext fun q ↦ Quotient.inductionOn q fun β ↦ hF β, fun hF β ↦ by rw [hF]; rfl⟩

end QuotientInvariant
end MarkovQuotient

/-! ### Scalar base change, orientation reversal, and strand-order flip -/

namespace BraidGroup

/-- The strand-order flip endomorphism `BraidGroup.flip` coincides with `BraidGroup.strandRev`. -/
theorem flip_eq_strandRev (n : ℕ) :
    (flip : BraidGroup n →* BraidGroup n) = (strandRev n).toMonoidHom :=
  hom_ext fun i ↦ by simp

end BraidGroup

namespace MarkovBraid
open BraidGroup KnotTheory

section BaseChange
variable {R S : Type*} [CommRing R] [CommRing S]

/-- **Scalar base change for the unnormalized Burau–Alexander corner minor**:
$\varphi(\Delta^{\mathrm{Bur}}(\beta; t)) = \Delta^{\mathrm{Bur}}(\beta; \varphi(t))$. -/
theorem map_burauAlexander (φ : R →+* S) (β : MarkovBraid) (t : Rˣ) :
    φ (β.burauAlexander t) = β.burauAlexander (Units.map φ.toMonoidHom t) := by
  rw [burauAlexander_def, burauAlexander_def, φ.map_det_submatrix,
    Matrix.map_sub _ (map_sub φ), map_coe_burau, Matrix.map_one φ (map_zero φ) (map_one φ)]

/-- **Scalar base change for the Markov-normalized Burau–Alexander invariant**:
$\varphi(\widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)) =
\widetilde{\Delta}^{\mathrm{Bur}}(\beta; \varphi(s))$. -/
theorem map_normalizedBurauAlexander (φ : R →+* S) (β : MarkovBraid) (s : Rˣ) :
    φ (β.normalizedBurauAlexander s) =
      β.normalizedBurauAlexander (Units.map φ.toMonoidHom s) := by
  rw [normalizedBurauAlexander_def, normalizedBurauAlexander_def, map_mul, map_mul, map_pow,
    map_neg, map_one, map_burauAlexander, ← map_pow (Units.map φ.toMonoidHom)]
  congr 2; exact (Units.coe_map φ.toMonoidHom _).symm.trans (by rw [map_zpow])

end BaseChange

section ReversalAndFlip
variable {R : Type*} [CommRing R]

/-- **Orientation-reversal invariance of the unnormalized Burau–Alexander corner minor**:
$\Delta^{\mathrm{Bur}}(\beta^{\mathrm{rev}}; t) = \Delta^{\mathrm{Bur}}(\beta; t)$. -/
@[simp] theorem burauAlexander_reverse (β : MarkovBraid) (t : Rˣ) :
    β.reverse.burauAlexander t = β.burauAlexander t := by
  rcases β with ⟨p, b⟩
  rw [reverse_mk, burauAlexander_def, burauAlexander_def]; dsimp only
  rw [← Matrix.det_transpose, Matrix.transpose_submatrix, Matrix.transpose_sub,
    Matrix.transpose_one, transpose_burau_reverse]
  let D₁ : Matrix (Fin (p + 1)) (Fin (p + 1)) R := burauDiagGauge (p + 1) t
  let D₁i : Matrix (Fin (p + 1)) (Fin (p + 1)) R := ↑((burauDiagGauge (p + 1) t)⁻¹ : GL _ R)
  let D₀ : Matrix (Fin p) (Fin p) R := burauDiagGauge p t
  let D₀i : Matrix (Fin p) (Fin p) R := ↑((burauDiagGauge p t)⁻¹ : GL _ R)
  have hD₁ : D₁ * D₁i = 1 := Units.mul_inv (burauDiagGauge (p + 1) t)
  have hD₀ : D₀ * D₀i = 1 := Units.mul_inv (burauDiagGauge p t)
  have h1 : D₁ * (burau (p + 1) t b : Matrix _ _ R) * D₁i - 1 =
      D₁ * ((burau (p + 1) t b : Matrix _ _ R) - 1) * D₁i := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hD₁]
  have hsub (X : Matrix (Fin (p + 1)) (Fin (p + 1)) R) :
      (D₁ * X * D₁i).submatrix Fin.castSucc Fin.castSucc =
        D₀ * X.submatrix Fin.castSucc Fin.castSucc * D₀i := by
    ext i j
    simp only [D₁, D₁i, D₀, D₀i, coe_burauDiagGauge, coe_burauDiagGauge_inv,
      Matrix.submatrix_apply, Matrix.diagonal_mul, Matrix.mul_diagonal, Fin.val_castSucc]
  change ((D₁ * (burau (p + 1) t b : Matrix _ _ R) * D₁i - 1).submatrix
    Fin.castSucc Fin.castSucc).det = _
  rw [h1, hsub, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hD₀,
    Matrix.det_one, one_mul]

/-- **Orientation-reversal invariance of the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta^{\mathrm{rev}}; s) =
\widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)$. -/
@[simp] theorem normalizedBurauAlexander_reverse (β : MarkovBraid) (s : Rˣ) :
    β.reverse.normalizedBurauAlexander s = β.normalizedBurauAlexander s := by
  rcases β with ⟨p, b⟩
  have hba : (MarkovBraid.mk p (BraidGroup.reverse b)).burauAlexander (s ^ 2) =
      (MarkovBraid.mk p b).burauAlexander (s ^ 2) := burauAlexander_reverse ⟨p, b⟩ (s ^ 2)
  rw [reverse_mk, normalizedBurauAlexander_def, normalizedBurauAlexander_def, hba]
  dsimp only; rw [exponentSum_reverse]

/-- **Strand-flip invariance of the unnormalized Burau–Alexander corner minor**:
$\Delta^{\mathrm{Bur}}(\beta^{\mathrm{flip}}; t) = \Delta^{\mathrm{Bur}}(\beta; t)$. -/
@[simp] theorem burauAlexander_flip (β : MarkovBraid) (t : Rˣ) :
    β.flip.burauAlexander t = β.burauAlexander t := by
  rcases β with ⟨p, b⟩
  rw [flip_mk, DFunLike.congr_fun (BraidGroup.flip_eq_strandRev (p + 1)) b,
    MulEquiv.coe_toMonoidHom, ← PaperLib.BraidGroup.halfTwist_conj, burauAlexander_conj]

/-- **Strand-flip invariance of the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta^{\mathrm{flip}}; s) =
\widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)$. -/
@[simp] theorem normalizedBurauAlexander_flip (β : MarkovBraid) (s : Rˣ) :
    β.flip.normalizedBurauAlexander s = β.normalizedBurauAlexander s := by
  rcases β with ⟨p, b⟩
  rw [flip_mk, DFunLike.congr_fun (BraidGroup.flip_eq_strandRev (p + 1)) b,
    MulEquiv.coe_toMonoidHom, ← PaperLib.BraidGroup.halfTwist_conj, normalizedBurauAlexander_conj]

end ReversalAndFlip

/-! ### Mirror reflection and Laurent parameter reciprocity -/

section MirrorAndReciprocity
variable {R : Type*} [CommRing R]

private theorem eval₂_conwayPolynomial_neg (β : MarkovBraid) (z : R) :
    Polynomial.eval₂ (Int.castRingHom R) (-z) β.conwayPolynomial =
      (-1 : R) ^ (β.componentCount - 1) *
        Polynomial.eval₂ (Int.castRingHom R) z β.conwayPolynomial := by
  have hc : β.conwayPolynomial.comp (-Polynomial.X) =
      (-1 : Polynomial ℤ) ^ (β.componentCount - 1) * β.conwayPolynomial := by
    refine congrFun (eq_of_skein (R := Polynomial ℤ) (M := Polynomial ℤ) 1 (-Polynomial.X) 0
      (F := fun γ ↦ γ.conwayPolynomial.comp (-Polynomial.X))
      (G := fun γ ↦ γ.mirror.conwayPolynomial)
      (fun _ _ h ↦ by rw [h.conwayPolynomial_eq]) (fun _ _ h ↦ h.mirror.conwayPolynomial_eq)
      (fun n c i ↦ ?_) (fun n c i ↦ ?_) (fun n b ↦ by simp) (fun n b ↦ by simp) (by simp)) β
      |>.trans (PaperLib.MarkovBraid.conwayPolynomial_mirror β)
    · have h := congrArg (·.comp (-Polynomial.X)) (conwayPolynomial_skein 1 c i)
      simp only [one_mul, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp] at h
      simpa using h
    · have h := conwayPolynomial_skein 1 (BraidGroup.mirror c) i
      simp only [one_mul] at h
      simp only [inv_one, Units.val_one, smul_eq_mul, one_mul, mirror_mk, map_mul,
        map_inv, BraidGroup.mirror_sigma, inv_inv]
      linear_combination -h
  have hev := congrArg (Polynomial.eval₂ (Int.castRingHom R) z) hc
  rwa [Polynomial.eval₂_comp, Polynomial.eval₂_neg, Polynomial.eval₂_X, Polynomial.eval₂_mul,
    Polynomial.eval₂_pow, Polynomial.eval₂_neg, Polynomial.eval₂_one] at hev

/-- **Mirror parity law for the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\overline{\beta}; s) =
(-1)^{c(\beta) - 1} \widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)$. -/
@[simp] theorem normalizedBurauAlexander_mirror (β : MarkovBraid) (s : Rˣ) :
    β.mirror.normalizedBurauAlexander s =
      (-1 : R) ^ (β.componentCount - 1) * β.normalizedBurauAlexander s := by
  rw [β.mirror.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s,
    β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s,
    PaperLib.MarkovBraid.conwayPolynomial_mirror, Polynomial.eval₂_mul, Polynomial.eval₂_pow,
    Polynomial.eval₂_neg, Polynomial.eval₂_one]

/-- **Square-root parameter reciprocity for the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta; s^{-1}) =
(-1)^{c(\beta) - 1} \widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)$. -/
theorem normalizedBurauAlexander_inv (β : MarkovBraid) (s : Rˣ) :
    β.normalizedBurauAlexander s⁻¹ =
      (-1 : R) ^ (β.componentCount - 1) * β.normalizedBurauAlexander s := by
  rw [β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s⁻¹,
    β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s, inv_inv,
    show (s : R) - ((s⁻¹ : Rˣ) : R) = -(((s⁻¹ : Rˣ) : R) - (s : R)) by ring,
    eval₂_conwayPolynomial_neg]

/-- Mirror reflection on a Markov braid agrees with inverting the square-root parameter $s$ in
`normalizedBurauAlexander`. -/
theorem normalizedBurauAlexander_mirror_eq_inv (β : MarkovBraid) (s : Rˣ) :
    β.mirror.normalizedBurauAlexander s = β.normalizedBurauAlexander s⁻¹ := by
  rw [normalizedBurauAlexander_mirror, normalizedBurauAlexander_inv]

/-- **Sign-negation parity law for the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta; -s) =
(-1)^{c(\beta) - 1} \widetilde{\Delta}^{\mathrm{Bur}}(\beta; s)$. -/
theorem normalizedBurauAlexander_neg (β : MarkovBraid) (s : Rˣ) :
    β.normalizedBurauAlexander (-s) =
      (-1 : R) ^ (β.componentCount - 1) * β.normalizedBurauAlexander s := by
  have hneg : (-s : Rˣ)⁻¹ = -s⁻¹ := inv_eq_of_mul_eq_one_right
    (Units.ext (by rw [Units.val_mul, Units.val_neg, Units.val_neg, neg_mul_neg, Units.mul_inv,
      Units.val_one]))
  rw [β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial (-s),
    β.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s, hneg, Units.val_neg, Units.val_neg,
    show -((s⁻¹ : Rˣ) : R) - -(s : R) = -(((s⁻¹ : Rˣ) : R) - (s : R)) by ring,
    eval₂_conwayPolynomial_neg]

/-- When $c(\beta)$ is odd, mirror reflection leaves `normalizedBurauAlexander` unchanged. -/
theorem normalizedBurauAlexander_mirror_of_odd {β : MarkovBraid} (h : Odd β.componentCount)
    (s : Rˣ) : β.mirror.normalizedBurauAlexander s = β.normalizedBurauAlexander s := by
  obtain ⟨k, hk⟩ := h
  rw [normalizedBurauAlexander_mirror, hk, Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow,
    one_mul]

/-- When $c(\beta)$ is odd, $s \mapsto s^{-1}$ leaves `normalizedBurauAlexander` unchanged. -/
theorem normalizedBurauAlexander_inv_of_odd {β : MarkovBraid} (h : Odd β.componentCount)
    (s : Rˣ) : β.normalizedBurauAlexander s⁻¹ = β.normalizedBurauAlexander s := by
  rw [← normalizedBurauAlexander_mirror_eq_inv, normalizedBurauAlexander_mirror_of_odd h]

/-- When $c(\beta)$ is odd, $s \mapsto -s$ leaves `normalizedBurauAlexander` unchanged. -/
theorem normalizedBurauAlexander_neg_of_odd {β : MarkovBraid} (h : Odd β.componentCount)
    (s : Rˣ) : β.normalizedBurauAlexander (-s) = β.normalizedBurauAlexander s := by
  obtain ⟨k, hk⟩ := h
  rw [normalizedBurauAlexander_neg, hk, Nat.add_sub_cancel, pow_mul, neg_one_sq, one_pow, one_mul]

/-- For a knot presentation (`β.IsKnot`), mirror reflection preserves
`normalizedBurauAlexander`. -/
theorem IsKnot.normalizedBurauAlexander_mirror {β : MarkovBraid} (hβ : β.IsKnot) (s : Rˣ) :
    β.mirror.normalizedBurauAlexander s = β.normalizedBurauAlexander s :=
  normalizedBurauAlexander_mirror_of_odd (by rw [(isKnot_iff β).mp hβ]; exact odd_one) s

/-- For a knot presentation (`β.IsKnot`), inverting $s$ preserves `normalizedBurauAlexander`. -/
theorem IsKnot.normalizedBurauAlexander_inv {β : MarkovBraid} (hβ : β.IsKnot) (s : Rˣ) :
    β.normalizedBurauAlexander s⁻¹ = β.normalizedBurauAlexander s :=
  normalizedBurauAlexander_inv_of_odd (by rw [(isKnot_iff β).mp hβ]; exact odd_one) s

/-- For a knot presentation (`β.IsKnot`), negating $s$ preserves `normalizedBurauAlexander`. -/
theorem IsKnot.normalizedBurauAlexander_neg {β : MarkovBraid} (hβ : β.IsKnot) (s : Rˣ) :
    β.normalizedBurauAlexander (-s) = β.normalizedBurauAlexander s :=
  normalizedBurauAlexander_neg_of_odd (by rw [(isKnot_iff β).mp hβ]; exact odd_one) s

/-- **Mirror law for the unnormalized Burau–Alexander corner minor** over an arbitrary commutative
ring $R$ and unit $t \in R^\times$:
$\Delta^{\mathrm{Bur}}(\overline{\beta}; t) =
(-1)^{c(\beta) - 1} t^{-w} \Delta^{\mathrm{Bur}}(\beta; t)$. -/
theorem burauAlexander_mirror (β : MarkovBraid) (t : Rˣ) :
    β.mirror.burauAlexander t =
      (-1 : R) ^ (β.componentCount - 1) *
        ((t ^ (-Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid)) : Rˣ) : R) *
        β.burauAlexander t := by
  rcases β with ⟨p, b⟩; apply quadInl_injective (t : R)
  have hm := normalizedBurauAlexander_mirror ⟨p, b⟩ (quadSqrtUnit t)
  rw [mirror_mk, normalizedBurauAlexander_def, normalizedBurauAlexander_def, quadSqrtUnit_sq,
    ← map_burauAlexander (quadInl (t : R)) ⟨p, BraidGroup.mirror b⟩ t,
    ← map_burauAlexander (quadInl (t : R)) ⟨p, b⟩ t] at hm
  dsimp only at hm; rw [exponentSum_mirror, toAdd_inv] at hm
  have heq := eq_of_normalized_quadSqrt t p
    (-(-Multiplicative.toAdd (ArtinGroup.exponentSum _ b) + p))
    (-(Multiplicative.toAdd (ArtinGroup.exponentSum _ b) + p))
    (k := -Multiplicative.toAdd (ArtinGroup.exponentSum _ b)) (by omega) hm
  simpa only [map_mul, map_pow, map_neg, map_one, mirror_mk] using heq

/-- **Parameter-inversion reciprocity for the unnormalized Burau–Alexander corner minor** over an
arbitrary commutative ring $R$ and unit $t \in R^\times$:
$\Delta^{\mathrm{Bur}}(\beta; t^{-1}) =
(-1)^{c(\beta) - 1} t^{-w - p} \Delta^{\mathrm{Bur}}(\beta; t)$. -/
theorem burauAlexander_inv (β : MarkovBraid) (t : Rˣ) :
    β.burauAlexander t⁻¹ =
      (-1 : R) ^ (β.componentCount - 1) *
        ((t ^ (-(Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid) +
          (β.predStrands : ℤ))) : Rˣ) : R) *
        β.burauAlexander t := by
  apply quadInl_injective (t : R)
  let m := Multiplicative.toAdd (ArtinGroup.exponentSum _ β.braid) + (β.predStrands : ℤ)
  have hi := normalizedBurauAlexander_inv β (quadSqrtUnit t)
  have hxinv_sq : (quadSqrtUnit t)⁻¹ ^ 2 = Units.map (quadInl (t : R)).toMonoidHom t⁻¹ := by
    rw [inv_pow, quadSqrtUnit_sq, map_inv]
  rw [normalizedBurauAlexander_def, normalizedBurauAlexander_def, quadSqrtUnit_sq, hxinv_sq,
    ← map_burauAlexander (quadInl (t : R)) β t⁻¹,
    ← map_burauAlexander (quadInl (t : R)) β t, inv_zpow, ← zpow_neg] at hi
  have heq := eq_of_normalized_quadSqrt t β.predStrands (- -m) (-m) (k := -m) (by omega) hi
  simpa only [map_mul, map_pow, map_neg, map_one] using heq

end MirrorAndReciprocity

/-! ### Disjoint-union vanishing and connected-sum multiplicativity -/

section DisjointUnionAndConnectedSum
variable {R : Type*} [CommRing R]

/-- **Disjoint-union vanishing for the unnormalized Burau–Alexander corner minor**:
$\Delta^{\mathrm{Bur}}(\beta_1 \sqcup \beta_2; t) = 0$. -/
@[simp] theorem burauAlexander_disjointUnion (β₁ β₂ : MarkovBraid) (t : Rˣ) :
    (β₁.disjointUnion β₂).burauAlexander t = 0 := by
  rcases β₁ with ⟨p₁, b₁⟩; rcases β₂ with ⟨p₂, b₂⟩
  rw [disjointUnion_mk, burauAlexander_def]; dsimp only
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := burau_castAdd_strandIncl_mul_natAdd_blocks t b₁ b₂
  let M : Matrix (Fin ((p₁ + 1) + p₂ + 1)) (Fin ((p₁ + 1) + p₂ + 1)) R :=
    (burau ((p₁ + 1) + p₂ + 1) t (BraidGroup.castAdd p₂ (BraidGroup.strandIncl b₁) *
      BraidGroup.natAdd (p₁ + 1) b₂) : Matrix _ _ R) - 1
  let A : Matrix (Fin (p₁ + 1)) (Fin (p₁ + 1)) R := (burau (p₁ + 1) t b₁ : Matrix _ _ R) - 1
  let D : Matrix (Fin p₂) (Fin p₂) R :=
    ((burau (p₂ + 1) t b₂ : Matrix _ _ R) - 1).submatrix Fin.castSucc Fin.castSucc
  let e : Fin (p₁ + 1) ⊕ Fin p₂ ≃ Fin ((p₁ + 1) + p₂) := finSumFinEquiv
  have hblock : (M.submatrix Fin.castSucc Fin.castSucc).submatrix e e =
      Matrix.fromBlocks A 0 0 D := by
    ext x y; cases x with
    | inl i =>
      have hi : (e (Sum.inl i)).castSucc = Fin.castLE (by omega) i := Fin.ext (by simp [e])
      cases y with
      | inl j =>
        have hj : (e (Sum.inl j)).castSucc = Fin.castLE (by omega) j := Fin.ext (by simp [e])
        have ha := congrArg (fun N ↦ N i j) h₁₁; dsimp only [Matrix.submatrix_apply] at ha
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, M, A, hi, hj,
          Matrix.sub_apply, ha, Matrix.one_apply, (Fin.castLE_injective _).eq_iff]
      | inr j =>
        have hj : (e (Sum.inr j)).castSucc = Fin.natAdd (p₁ + 1) j.castSucc :=
          Fin.ext (by simp [e])
        have ha := congrArg (fun N ↦ N i j.castSucc) h₁₂
        dsimp only [Matrix.submatrix_apply, Matrix.zero_apply] at ha
        have hne : (Fin.castLE (by omega) i : Fin ((p₁ + 1) + p₂ + 1)) ≠
            Fin.natAdd (p₁ + 1) j.castSucc := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₂, M, hi, hj,
          Matrix.sub_apply, ha, Matrix.one_apply_ne hne, sub_zero, Matrix.zero_apply]
    | inr i =>
      have hi : (e (Sum.inr i)).castSucc = Fin.natAdd (p₁ + 1) i.castSucc := Fin.ext (by simp [e])
      cases y with
      | inl j =>
        have hj : (e (Sum.inl j)).castSucc = Fin.castLE (by omega) j := Fin.ext (by simp [e])
        have ha := congrArg (fun N ↦ N i.castSucc j) h₂₁
        dsimp only [Matrix.submatrix_apply, Matrix.zero_apply] at ha
        have hne : (Fin.natAdd (p₁ + 1) i.castSucc : Fin ((p₁ + 1) + p₂ + 1)) ≠
            Fin.castLE (by omega) j := fun h ↦ by
          have hv := congrArg Fin.val h; simp at hv; omega
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₁, M, hi, hj,
          Matrix.sub_apply, ha, Matrix.one_apply_ne hne, sub_zero, Matrix.zero_apply]
      | inr j =>
        have hj : (e (Sum.inr j)).castSucc = Fin.natAdd (p₁ + 1) j.castSucc :=
          Fin.ext (by simp [e])
        have ha := congrArg (fun N ↦ N i.castSucc j.castSucc) h₂₂
        dsimp only [Matrix.submatrix_apply] at ha
        simp only [Matrix.submatrix_apply, Matrix.fromBlocks_apply₂₂, M, D, hi, hj,
          Matrix.sub_apply, ha, Matrix.one_apply, (Fin.natAdd_injective _ _).eq_iff,
          Fin.castSucc_inj]
  change (M.submatrix Fin.castSucc Fin.castSucc).det = 0
  rw [← Matrix.det_submatrix_equiv_self e, hblock, Matrix.det_fromBlocks_zero₂₁,
    det_burau_sub_one t b₁, zero_mul]

/-- **Disjoint-union vanishing for the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_1 \sqcup \beta_2; s) = 0$. -/
@[simp] theorem normalizedBurauAlexander_disjointUnion (β₁ β₂ : MarkovBraid) (s : Rˣ) :
    (β₁.disjointUnion β₂).normalizedBurauAlexander s = 0 := by
  rw [normalizedBurauAlexander_def, burauAlexander_disjointUnion, mul_zero]

/-- **Connected-sum multiplicativity for the Markov-normalized Burau–Alexander invariant**:
$\widetilde{\Delta}^{\mathrm{Bur}}(\beta_1 \# \beta_2; s) =
\widetilde{\Delta}^{\mathrm{Bur}}(\beta_1; s) \cdot
\widetilde{\Delta}^{\mathrm{Bur}}(\beta_2; s)$. -/
@[simp] theorem normalizedBurauAlexander_connectedSum (β₁ β₂ : MarkovBraid) (s : Rˣ) :
    (β₁.connectedSum β₂).normalizedBurauAlexander s =
      β₁.normalizedBurauAlexander s * β₂.normalizedBurauAlexander s := by
  rw [(β₁.connectedSum β₂).normalizedBurauAlexander_eq_eval₂_conwayPolynomial s,
    β₁.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s,
    β₂.normalizedBurauAlexander_eq_eval₂_conwayPolynomial s,
    PaperLib.MarkovBraid.conwayPolynomial_connectedSum, Polynomial.eval₂_mul]

/-- **Connected-sum multiplicativity for the unnormalized Burau–Alexander corner minor**:
$\Delta^{\mathrm{Bur}}(\beta_1 \# \beta_2; t) =
\Delta^{\mathrm{Bur}}(\beta_1; t) \cdot \Delta^{\mathrm{Bur}}(\beta_2; t)$. -/
@[simp] theorem burauAlexander_connectedSum (β₁ β₂ : MarkovBraid) (t : Rˣ) :
    (β₁.connectedSum β₂).burauAlexander t =
      β₁.burauAlexander t * β₂.burauAlexander t := by
  rcases β₁ with ⟨p₁, b₁⟩; rcases β₂ with ⟨p₂, b₂⟩
  apply quadInl_injective (t : R)
  let x := quadSqrtUnit t; let φ := quadInl (t : R)
  have hc := normalizedBurauAlexander_connectedSum ⟨p₁, b₁⟩ ⟨p₂, b₂⟩ x
  rw [connectedSum_mk, normalizedBurauAlexander_def, normalizedBurauAlexander_def,
    normalizedBurauAlexander_def, quadSqrtUnit_sq, ← map_burauAlexander φ _ t,
    ← map_burauAlexander φ _ t, ← map_burauAlexander φ _ t] at hc
  dsimp only at hc
  rw [map_mul, BraidGroup.exponentSum_castAdd, BraidGroup.exponentSum_natAdd, toAdd_mul,
    Nat.cast_add] at hc
  set w₁ := Multiplicative.toAdd (ArtinGroup.exponentSum _ b₁)
  set w₂ := Multiplicative.toAdd (ArtinGroup.exponentSum _ b₂)
  let u₁ : (QuadSqrt R (t : R))ˣ := (-1) ^ p₁ * x ^ (-(w₁ + p₁))
  let u₂ : (QuadSqrt R (t : R))ˣ := (-1) ^ p₂ * x ^ (-(w₂ + p₂))
  have hu : ((-1 : QuadSqrt R (t : R)) ^ (p₁ + p₂) *
      ((x ^ (-(w₁ + w₂ + ((p₁ : ℤ) + (p₂ : ℤ)))) : (QuadSqrt R (t : R))ˣ) : _)) =
      ((u₁ * u₂ : (QuadSqrt R (t : R))ˣ) : _) := by
    simp only [u₁, u₂, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
    rw [pow_add, show -(w₁ + w₂ + ((p₁ : ℤ) + (p₂ : ℤ))) = -(w₁ + p₁) + -(w₂ + p₂) by omega,
      zpow_add, Units.val_mul]; ring
  have hRHS : ((-1 : QuadSqrt R (t : R)) ^ p₁ * ((x ^ (-(w₁ + p₁)) : (QuadSqrt R (t : R))ˣ) : _) *
      φ ((MarkovBraid.mk p₁ b₁).burauAlexander t)) *
      ((-1 : QuadSqrt R (t : R)) ^ p₂ * ((x ^ (-(w₂ + p₂)) : (QuadSqrt R (t : R))ˣ) : _) *
      φ ((MarkovBraid.mk p₂ b₂).burauAlexander t)) =
      ((u₁ * u₂ : (QuadSqrt R (t : R))ˣ) : _) *
        (φ ((MarkovBraid.mk p₁ b₁).burauAlexander t) *
          φ ((MarkovBraid.mk p₂ b₂).burauAlexander t)) := by
    simp only [u₁, u₂, Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]; ring
  rw [hu, hRHS] at hc
  have hres := (Units.mul_right_inj (u₁ * u₂)).mp hc
  rwa [connectedSum_mk, map_mul]

end DisjointUnionAndConnectedSum
end MarkovBraid

namespace MarkovQuotient
open PaperLib.MarkovQuotient
open PaperLib.MarkovBraid (toMarkovQuotient)
section QuotientSymmetries
variable {R S : Type*} [CommRing R] [CommRing S]

/-- Scalar base change for `MarkovQuotient.normalizedBurauAlexander` along $\varphi : R \to S$. -/
theorem map_normalizedBurauAlexander (φ : R →+* S) (q : MarkovQuotient) (s : Rˣ) :
    φ (normalizedBurauAlexander q s) =
      normalizedBurauAlexander q (Units.map φ.toMonoidHom s) :=
  Quotient.inductionOn q fun β ↦ β.map_normalizedBurauAlexander φ s

/-- Orientation reversal on `MarkovQuotient` preserves `normalizedBurauAlexander`. -/
@[simp] theorem normalizedBurauAlexander_reverse (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q.reverse s = normalizedBurauAlexander q s :=
  Quotient.inductionOn q fun β ↦ by
    change normalizedBurauAlexander (reverse (toMarkovQuotient β)) s =
      normalizedBurauAlexander (toMarkovQuotient β) s
    rw [reverse_toMarkovQuotient, normalizedBurauAlexander_toMarkovQuotient,
      normalizedBurauAlexander_toMarkovQuotient, β.normalizedBurauAlexander_reverse]

/-- `reverseMulAut` preserves `MarkovQuotient.normalizedBurauAlexander`. -/
@[grind =] theorem normalizedBurauAlexander_reverseMulAut (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander (reverseMulAut q) s = normalizedBurauAlexander q s := by
  rw [reverseMulAut_apply, normalizedBurauAlexander_reverse]

/-- Mirror reflection on `MarkovQuotient` multiplies `normalizedBurauAlexander` by
$(-1)^{c(q) - 1}$. -/
@[simp] theorem normalizedBurauAlexander_mirror (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q.mirror s =
      (-1 : R) ^ (q.componentCount - 1) * normalizedBurauAlexander q s :=
  Quotient.inductionOn q fun β ↦ by
    change normalizedBurauAlexander (mirror (toMarkovQuotient β)) s =
      (-1 : R) ^ ((toMarkovQuotient β).componentCount - 1) *
        normalizedBurauAlexander (toMarkovQuotient β) s
    rw [mirror_toMarkovQuotient, componentCount_toMarkovQuotient,
      normalizedBurauAlexander_toMarkovQuotient, normalizedBurauAlexander_toMarkovQuotient,
      β.normalizedBurauAlexander_mirror]

/-- `mirrorMulAut` multiplies `MarkovQuotient.normalizedBurauAlexander` by $(-1)^{c(q) - 1}$. -/
@[grind =] theorem normalizedBurauAlexander_mirrorMulAut (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander (mirrorMulAut q) s =
      (-1 : R) ^ (q.componentCount - 1) * normalizedBurauAlexander q s := by
  rw [mirrorMulAut_apply, normalizedBurauAlexander_mirror]

/-- Parameter inversion $s \mapsto s^{-1}$ on `MarkovQuotient.normalizedBurauAlexander`. -/
theorem normalizedBurauAlexander_inv (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q s⁻¹ =
      (-1 : R) ^ (q.componentCount - 1) * normalizedBurauAlexander q s :=
  Quotient.inductionOn q fun β ↦ by
    change normalizedBurauAlexander (toMarkovQuotient β) s⁻¹ =
      (-1 : R) ^ ((toMarkovQuotient β).componentCount - 1) *
        normalizedBurauAlexander (toMarkovQuotient β) s
    rw [componentCount_toMarkovQuotient, normalizedBurauAlexander_toMarkovQuotient,
      normalizedBurauAlexander_toMarkovQuotient, β.normalizedBurauAlexander_inv]

/-- Mirror reflection on `MarkovQuotient` agrees with inverting the parameter $s$. -/
theorem normalizedBurauAlexander_mirror_eq_inv (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q.mirror s = normalizedBurauAlexander q s⁻¹ := by
  rw [normalizedBurauAlexander_mirror, normalizedBurauAlexander_inv]

/-- Sign negation $s \mapsto -s$ on `MarkovQuotient.normalizedBurauAlexander`. -/
theorem normalizedBurauAlexander_neg (q : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander q (-s) =
      (-1 : R) ^ (q.componentCount - 1) * normalizedBurauAlexander q s :=
  Quotient.inductionOn q fun β ↦ by
    change normalizedBurauAlexander (toMarkovQuotient β) (-s) =
      (-1 : R) ^ ((toMarkovQuotient β).componentCount - 1) *
        normalizedBurauAlexander (toMarkovQuotient β) s
    rw [componentCount_toMarkovQuotient, normalizedBurauAlexander_toMarkovQuotient,
      normalizedBurauAlexander_toMarkovQuotient, β.normalizedBurauAlexander_neg]

/-- Disjoint union on `MarkovQuotient` annihilates `normalizedBurauAlexander`. -/
@[simp] theorem normalizedBurauAlexander_disjointUnion (q₁ q₂ : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander (disjointUnion q₁ q₂) s = 0 :=
  Quotient.inductionOn₂ q₁ q₂ fun β₁ β₂ ↦ by
    change normalizedBurauAlexander (disjointUnion (toMarkovQuotient β₁) (toMarkovQuotient β₂)) s =
      0
    rw [disjointUnion_toMarkovQuotient, normalizedBurauAlexander_toMarkovQuotient,
      β₁.normalizedBurauAlexander_disjointUnion]

/-- Semigroup multiplication (disjoint union) on `MarkovQuotient` annihilates
`normalizedBurauAlexander`. -/
@[simp] theorem normalizedBurauAlexander_mul (q₁ q₂ : MarkovQuotient) (s : Rˣ) :
    normalizedBurauAlexander (q₁ * q₂) s = 0 := by
  rw [mul_def, normalizedBurauAlexander_disjointUnion]

end QuotientSymmetries
end MarkovQuotient

end TauCeti
