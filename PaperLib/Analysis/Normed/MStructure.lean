module

public import Mathlib.Analysis.Convex.StrictConvexSpace
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Module.MStructure

import Mathlib.Analysis.Convex.LinearIsometry
import Mathlib.Analysis.InnerProductSpace.Convex
import Mathlib.Analysis.InnerProductSpace.Dual
import TauCeti.Analysis.Normed.Module.Dual.Adjoint
import TauCeti.Analysis.Normed.Module.Dual.Basic
import TauCeti.Analysis.Normed.Module.Dual.Functoriality
import TauCeti.Topology.Algebra.Module.ContinuousLinearMap.Precomp

/-!
# Alfsen--Effros $M$-Structure, Boolean Algebras, and $L$--$M$ Duality

This module develops Cunningham--Alfsen--Effros $L$-projections, $M$-projections, $L$-summands,
$M$-summands, and $M$-ideals on normed additive commutative groups and normed vector spaces,
building on Mathlib's `IsLprojection` and `IsMprojection`.

For a normed additive group `X` and ring `M` acting on `X`, an idempotent `P : M` is an
$L$-projection (`IsLprojection`) if `‖x‖ = ‖P • x‖ + ‖(1 - P) • x‖`, and an
$M$-projection (`IsMprojection`) if `‖x‖ = max ‖P • x‖ ‖(1 - P) • x‖`. Any two
$M$-projections obey `‖n • (((1 - P) * Q * P) • x)‖ ≤ ‖P • x‖`; on a real normed space with
faithful `M`-action they commute and form a `BooleanAlgebra`, whereas on `ZMod 2 × ZMod 2` with
discrete/supremum norm `zmodTwoFstEnd` and `zmodTwoShearEnd` fail to commute. Over `RCLike 𝕜`,
`ContinuousLinearMap.precomp 𝕜 P` exchanges $M$- and $L$-projections on `StrongDual 𝕜 E`,
implying commutativity of $L$-projections, closedness, uniqueness, best approximation, $M$-ideal
inclusion (`Submodule.IsMSummand.isMIdeal`), strict-convexity rigidity, and `ℓ¹₂`/`ℓ^∞₂`
coordinate separations.

## Main declarations

* `IsLprojection.norm_smul_le`, `Submodule.IsLSummand`, `Submodule.IsMSummand`,
  `Submodule.IsMIdeal`
* `IsMprojection.norm_nsmul_one_sub_mul_mul_smul_le`, `IsMprojection.mul_comm`,
  `IsMprojection.instBooleanAlgebra`,
  `NormedSpace.isMProjection_zmodTwoFstEnd_and_zmodTwoShearEnd_and_mul_ne`
* `NormedSpace.isLProjection_precomp_iff`, `NormedSpace.isMProjection_precomp_iff`,
  `IsLprojection.mul_comm`, `Submodule.IsLSummand.isClosed`, `Submodule.IsMSummand.isClosed`,
  `Submodule.IsLSummand.existsUnique`, `Submodule.IsMSummand.existsUnique`,
  `IsLprojection.norm_sub_apply_lt`, `IsMprojection.norm_sub_apply_le`,
  `Submodule.IsMSummand.isMIdeal`
* `IsLprojection.eq_zero_or_eq_one_of_strictConvexSpace`,
  `IsMprojection.eq_zero_or_eq_one_of_strictConvexSpace_strongDual`,
  `IsMprojection.eq_zero_or_eq_one_of_innerProductSpace`,
  `IsLprojection.eq_zero_or_eq_one_of_innerProductSpace`,
  `NormedSpace.piLpOneCoordProj`, `NormedSpace.piSupCoordProj`

## References

* Syamantak Das, Tanmoy Paul, *A study on various generalizations of Generalized centers
  $\bm{(GC)}$ in Banach spaces*, arXiv:2311.15818 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped ENNReal

section ModuleProjections

variable {X : Type*} [NormedAddCommGroup X] {M : Type*} [Ring M] [Module M X]

namespace IsLprojection

/-- Every $L$-projection is contractive on `X`: `‖P • x‖ ≤ ‖x‖`. -/
theorem norm_smul_le {P : M} (hP : IsLprojection X P) (x : X) : ‖P • x‖ ≤ ‖x‖ := by
  rw [hP.Lnorm x]; exact le_add_of_nonneg_right (norm_nonneg _)

/-- Complementary contractivity `‖(1 - P) • x‖ ≤ ‖x‖` for an $L$-projection `P`. -/
theorem norm_one_sub_smul_le {P : M} (hP : IsLprojection X P) (x : X) : ‖(1 - P) • x‖ ≤ ‖x‖ :=
  hP.Lcomplement.norm_smul_le x

end IsLprojection

namespace IsMprojection

/-- The zero element `0 : M` is an $M$-projection on `X`. -/
@[simp, grind .] theorem zero : IsMprojection X (0 : M) := ⟨.zero, fun x ↦ by simp⟩

/-- The identity element `1 : M` is an $M$-projection on `X`. -/
@[simp, grind .] theorem one : IsMprojection X (1 : M) := ⟨.one, fun x ↦ by simp⟩

/-- If `P` is an $M$-projection on `X`, then `1 - P` is also an $M$-projection on `X`. -/
protected theorem one_sub {P : M} (hP : IsMprojection X P) : IsMprojection X (1 - P) :=
  ⟨hP.proj.one_sub, fun x ↦ by rw [sub_sub_cancel, max_comm]; exact hP.Mnorm x⟩

/-- `1 - P` is an $M$-projection on `X` iff `P` is an $M$-projection on `X`. -/
@[simp] theorem one_sub_iff {P : M} : IsMprojection X (1 - P) ↔ IsMprojection X P :=
  ⟨fun h ↦ sub_sub_cancel 1 P ▸ h.one_sub, IsMprojection.one_sub⟩

/-- Every $M$-projection is contractive on `X`: `‖P • x‖ ≤ ‖x‖`. -/
theorem norm_smul_le {P : M} (hP : IsMprojection X P) (x : X) : ‖P • x‖ ≤ ‖x‖ := by
  rw [hP.Mnorm x]; exact le_max_left _ _

/-- Complementary contractivity `‖(1 - P) • x‖ ≤ ‖x‖` for an $M$-projection `P`. -/
theorem norm_one_sub_smul_le {P : M} (hP : IsMprojection X P) (x : X) : ‖(1 - P) • x‖ ≤ ‖x‖ :=
  hP.one_sub.norm_smul_le x

/-- **Alfsen--Effros growth bound**: for any two $M$-projections `P, Q : M` on a normed
additive commutative group `X`, every `x : X`, and every `n : ℕ`,
`‖n • (((1 - P) * Q * P) • x)‖ ≤ ‖P • x‖`. -/
theorem norm_nsmul_one_sub_mul_mul_smul_le {P Q : M} (hP : IsMprojection X P)
    (hQ : IsMprojection X Q) (x : X) (n : ℕ) :
    ‖n • (((1 - P) * Q * P) • x)‖ ≤ ‖P • x‖ := by
  set u : X := P • x
  set d : X := (1 - P) • (Q • u)
  rw [show ((1 - P) * Q * P) • x = d by simp [u, d, mul_smul]]
  have hPu : P • u = u := by rw [← mul_smul, hP.proj.eq]
  have h1Pu : (1 - P) • u = 0 := by rw [← mul_smul, hP.proj.one_sub_mul_self, zero_smul]
  have hPd : P • d = 0 := by rw [← mul_smul, hP.proj.mul_one_sub_self, zero_smul]
  have h1Pd : (1 - P) • d = d := by rw [← mul_smul, hP.proj.one_sub.eq]
  induction n with
  | zero => simp
  | succ n ih =>
    set z : X := u + n • d
    have hPz : P • z = u := by rw [smul_add, ← smul_comm n, hPu, hPd, nsmul_zero, add_zero]
    have h1Pz : (1 - P) • z = n • d := by rw [smul_add, ← smul_comm n, h1Pu, h1Pd, zero_add]
    have hz_norm : ‖z‖ = ‖u‖ := by rw [hP.Mnorm z, hPz, h1Pz, max_eq_left ih]
    set w : X := Q • u + n • d
    have hQw : Q • w = Q • z := by
      have hQQu : Q • (Q • u) = Q • u := by rw [← mul_smul, hQ.proj.eq]
      simp [w, z, smul_add, hQQu]
    have h1Qw : (1 - Q) • w = (1 - Q) • (n • d) := by
      have h1QQu : (1 - Q) • (Q • u) = 0 := by
        rw [← mul_smul, hQ.proj.one_sub_mul_self, zero_smul]
      simp [w, smul_add, h1QQu]
    have hw_norm : ‖w‖ ≤ ‖u‖ := by
      rw [hQ.Mnorm w, hQw, h1Qw]
      exact max_le ((hQ.norm_smul_le z).trans_eq hz_norm)
        ((hQ.norm_one_sub_smul_le (n • d)).trans ih)
    have h1Pw : (1 - P) • w = (n + 1) • d := by
      rw [smul_add, ← smul_comm n, h1Pd, ← succ_nsmul']
    exact (congrArg norm h1Pw.symm).trans_le ((hP.norm_one_sub_smul_le w).trans hw_norm)

/-- Product closure for commuting $M$-projections: if `P` and `Q` are commuting $M$-projections
on `X`, then `P * Q` is an $M$-projection on `X`. -/
theorem mul_of_commute {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q)
    (hcomm : Commute P Q) : IsMprojection X (P * Q) := by
  refine ⟨hP.proj.mul_of_commute hcomm hQ.proj, fun x ↦ ?_⟩
  set y : X := (1 - P * Q) • x
  have hy_decomp : y = (1 - P) • (Q • x) + (1 - Q) • x := by
    have hring : 1 - P * Q = (1 - P) * Q + (1 - Q) := by noncomm_ring
    change (1 - P * Q) • x = _; rw [hring, add_smul, mul_smul]
  have h1 : Q * (1 - P) * Q = (1 - P) * Q := by
    calc Q * (1 - P) * Q = (Q - Q * P) * Q := by noncomm_ring
      _ = (Q - P * Q) * Q := by rw [hcomm.symm.eq]
      _ = (1 - P) * (Q * Q) := by noncomm_ring
      _ = (1 - P) * Q := by rw [hQ.proj.eq]
  have hQy : Q • y = (1 - P) • (Q • x) := by
    rw [hy_decomp, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
      hQ.proj.mul_one_sub_self, zero_smul, add_zero, h1, mul_smul]
  have h2 : (1 - Q) * (1 - P) * Q = 0 := by
    calc (1 - Q) * (1 - P) * Q = (1 - Q) * (Q - P * Q) := by noncomm_ring
      _ = (1 - Q) * (Q - Q * P) := by rw [hcomm.eq]
      _ = ((1 - Q) * Q) * (1 - P) := by noncomm_ring
      _ = 0 := by rw [hQ.proj.one_sub_mul_self, zero_mul]
  have h1Qy : (1 - Q) • y = (1 - Q) • x := by
    rw [hy_decomp, smul_add, ← mul_smul, ← mul_smul, ← mul_smul,
      hQ.proj.one_sub.eq, h2, zero_smul, zero_add]
  have hy_norm : ‖y‖ = max ‖(1 - P) • (Q • x)‖ ‖(1 - Q) • x‖ := by rw [hQ.Mnorm y, hQy, h1Qy]
  rw [hQ.Mnorm x, hP.Mnorm (Q • x), max_assoc, ← hy_norm, mul_smul]

/-- Join closure for commuting $M$-projections: if `P` and `Q` are commuting $M$-projections
on `X`, then `P + Q - P * Q` is an $M$-projection on `X`. -/
theorem add_sub_mul_of_commute {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q)
    (hcomm : Commute P Q) : IsMprojection X (P + Q - P * Q) := by
  have hcomm' : Commute (1 - P) (1 - Q) := by
    rw [commute_iff_eq]
    calc (1 - P) * (1 - Q) = 1 - P - Q + P * Q := by noncomm_ring
      _ = 1 - P - Q + Q * P := by rw [hcomm.eq]
      _ = (1 - Q) * (1 - P) := by noncomm_ring
  rw [show P + Q - P * Q = 1 - (1 - P) * (1 - Q) by noncomm_ring]
  exact (hP.one_sub.mul_of_commute hQ.one_sub hcomm').one_sub

end IsMprojection

end ModuleProjections

section RealBooleanAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : Type*} [Ring M] [Module M X] [FaithfulSMul M X]

namespace IsMprojection

/-- On a real normed space `X` with faithful `M`-action, any two $M$-projections satisfy
`(1 - P) * Q * P = 0`. -/
theorem one_sub_mul_mul_eq_zero {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q) :
    (1 - P) * Q * P = 0 := by
  refine eq_of_smul_eq_smul (α := X) fun x ↦ ?_
  rw [zero_smul]; by_contra hne
  have hpos : 0 < ‖((1 - P) * Q * P) • x‖ := norm_pos_iff.mpr hne
  obtain ⟨n, hn⟩ := exists_nat_gt (‖P • x‖ / ‖((1 - P) * Q * P) • x‖)
  have hbound := hP.norm_nsmul_one_sub_mul_mul_smul_le hQ x n
  rw [← Nat.cast_smul_eq_nsmul ℝ, norm_smul, Real.norm_natCast] at hbound
  exact ((div_lt_iff₀ hpos).mp hn).not_ge hbound

/-- **Alfsen--Effros commutativity theorem**: on a real normed space `X` with faithful `M`-action,
any two $M$-projections `P, Q : M` commute (`P * Q = Q * P`). -/
theorem commute {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q) : Commute P Q := by
  have hQP : Q * P = P * Q * P :=
    sub_eq_zero.mp (by simpa [sub_mul, one_mul] using hP.one_sub_mul_mul_eq_zero hQ)
  have h3 := hP.one_sub.one_sub_mul_mul_eq_zero hQ.one_sub
  have hexp : (1 - (1 - P)) * (1 - Q) * (1 - P) = P * (1 - P) - (P * Q - P * Q * P) := by
    noncomm_ring
  rw [hexp, hP.proj.mul_one_sub_self, zero_sub, neg_eq_zero] at h3
  exact (sub_eq_zero.mp h3).trans hQP.symm

/-- Explicit equality form `P * Q = Q * P` of `IsMprojection.commute`. -/
theorem mul_comm {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q) : P * Q = Q * P :=
  (hP.commute hQ).eq

/-- Product closure of $M$-projections on a real normed space with faithful `M`-action. -/
theorem mul {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q) :
    IsMprojection X (P * Q) := hP.mul_of_commute hQ (hP.commute hQ)

/-- Join closure `P + Q - P * Q` of $M$-projections on a real normed space. -/
theorem add_sub_mul {P Q : M} (hP : IsMprojection X P) (hQ : IsMprojection X Q) :
    IsMprojection X (P + Q - P * Q) := hP.add_sub_mul_of_commute hQ (hP.commute hQ)

/-- **Boolean algebra of $M$-projections**: on a real normed space `X` with faithful `M`-action,
the subtype `{P : M // IsMprojection X P}` forms a Boolean algebra under `⊥ = 0`, `⊤ = 1`,
`P ⊓ Q = P * Q`, `P ⊔ Q = P + Q - P * Q`, and `Pᶜ = 1 - P`. -/
instance instBooleanAlgebra : BooleanAlgebra {P : M // IsMprojection X P} where
  le P Q := P.val * Q.val = P.val
  le_refl P := P.property.proj.eq
  le_trans P Q R hPQ hQR := by rw [← hPQ, mul_assoc, hQR]
  le_antisymm P Q hPQ hQP := Subtype.ext <| by rw [← hPQ, P.property.mul_comm Q.property, hQP]
  sup P Q := ⟨P.val + Q.val - P.val * Q.val, P.property.add_sub_mul Q.property⟩
  le_sup_left P Q := show P.val * (P.val + Q.val - P.val * Q.val) = P.val by
    rw [mul_sub, mul_add, ← mul_assoc, P.property.proj.eq, add_sub_cancel_right]
  le_sup_right P Q := show Q.val * (P.val + Q.val - P.val * Q.val) = Q.val by
    rw [mul_sub, mul_add, Q.property.mul_comm P.property, ← mul_assoc,
      Q.property.mul_comm P.property,
      mul_assoc, Q.property.proj.eq, add_sub_cancel_left]
  sup_le P Q R hPR hQR :=
    show (P.val + Q.val - P.val * Q.val) * R.val = P.val + Q.val - P.val * Q.val by
    rw [sub_mul, add_mul, mul_assoc, hPR, hQR]
  inf P Q := ⟨P.val * Q.val, P.property.mul Q.property⟩
  inf_le_left P Q := show P.val * Q.val * P.val = P.val * Q.val by
    rw [mul_assoc, Q.property.mul_comm P.property, ← mul_assoc, P.property.proj.eq]
  inf_le_right P Q :=
    show P.val * Q.val * Q.val = P.val * Q.val by rw [mul_assoc, Q.property.proj.eq]
  le_inf P Q R hPQ hPR := show P.val * (Q.val * R.val) = P.val by rw [← mul_assoc, hPQ, hPR]
  le_sup_inf P Q R := show (P.val + Q.val - P.val * Q.val) * (P.val + R.val - P.val * R.val) *
      (P.val + Q.val * R.val - P.val * (Q.val * R.val)) =
      (P.val + Q.val - P.val * Q.val) * (P.val + R.val - P.val * R.val) by
    have hQP := Q.property.mul_comm P.property
    have hPPR : P.val * (P.val * R.val) = P.val * R.val := by rw [← mul_assoc, P.property.proj.eq]
    have hPQP : P.val * Q.val * P.val = P.val * Q.val := by
      rw [mul_assoc, hQP, ← mul_assoc, P.property.proj.eq]
    have hQPR : Q.val * (P.val * R.val) = P.val * (Q.val * R.val) := by
      rw [← mul_assoc, hQP, mul_assoc]
    have hPQPR : P.val * Q.val * (P.val * R.val) = P.val * (Q.val * R.val) := by
      rw [← mul_assoc (P.val * Q.val) P.val R.val, hPQP, mul_assoc]
    have h1 : (P.val + Q.val - P.val * Q.val) * (P.val + R.val - P.val * R.val) =
        P.val + Q.val * R.val - P.val * (Q.val * R.val) := by
      calc (P.val + Q.val - P.val * Q.val) * (P.val + R.val - P.val * R.val)
          = P.val * P.val + P.val * R.val - P.val * (P.val * R.val) + (Q.val * P.val +
            Q.val * R.val - Q.val * (P.val * R.val))
            - (P.val * Q.val * P.val + P.val * Q.val * R.val - P.val * Q.val * (P.val * R.val)) :=
              by
              noncomm_ring
        _ = P.val + Q.val * R.val - P.val * (Q.val * R.val) := by
          rw [P.property.proj.eq, hPPR, hQP, hQPR, hPQP, hPQPR]; noncomm_ring
    rw [h1, (P.property.add_sub_mul (Q.property.mul R.property)).proj.eq]
  top := ⟨1, IsMprojection.one⟩
  bot := ⟨0, IsMprojection.zero⟩
  le_top P := mul_one P.val
  bot_le P := zero_mul P.val
  compl P := ⟨1 - P.val, P.property.one_sub⟩
  inf_compl_le_bot P := show P.val * (1 - P.val) * 0 = P.val * (1 - P.val) by
    rw [mul_zero, P.property.proj.mul_one_sub_self]
  top_le_sup_compl P := show 1 * (P.val + (1 - P.val) - P.val * (1 - P.val)) = 1 by
    rw [one_mul, P.property.proj.mul_one_sub_self, sub_zero, add_sub_cancel]
  sdiff P Q := ⟨P.val * (1 - Q.val), P.property.mul Q.property.one_sub⟩
  sdiff_eq _ _ := rfl
  himp P Q := ⟨Q.val + (1 - P.val) - Q.val * (1 - P.val), Q.property.add_sub_mul P.property.one_sub⟩
  himp_eq _ _ := rfl

variable (X M) in
/-- The bottom element of the Boolean algebra of $M$-projections on `X` coerces to `0 : M`. -/
@[simp] theorem coe_bot : ((⊥ : {P : M // IsMprojection X P}) : M) = 0 := rfl

variable (X M) in
/-- The top element of the Boolean algebra of $M$-projections on `X` coerces to `1 : M`. -/
@[simp] theorem coe_top : ((⊤ : {P : M // IsMprojection X P}) : M) = 1 := rfl

/-- The complement `Pᶜ` of an $M$-projection on `X` coerces to `1 - P.1`. -/
@[simp, grind =] theorem coe_compl (P : {P : M // IsMprojection X P}) :
    ((Pᶜ : {P : M // IsMprojection X P}) : M) = 1 - P.val := rfl

/-- The infimum `P ⊓ Q` of two $M$-projections on `X` coerces to `P.1 * Q.1`. -/
@[simp, grind =] theorem coe_inf (P Q : {P : M // IsMprojection X P}) :
    ((P ⊓ Q : {P : M // IsMprojection X P}) : M) = P.val * Q.val := rfl

/-- The supremum `P ⊔ Q` of two $M$-projections on `X` coerces to `P.1 + Q.1 - P.1 * Q.1`. -/
@[simp, grind =] theorem coe_sup (P Q : {P : M // IsMprojection X P}) :
    ((P ⊔ Q : {P : M // IsMprojection X P}) : M) = P.val + Q.val - P.val * Q.val := rfl

/-- The set difference `P \ Q` of two $M$-projections on `X` coerces to `P.1 * (1 - Q.1)`. -/
@[simp, grind =] theorem coe_sdiff (P Q : {P : M // IsMprojection X P}) :
    ((P \ Q : {P : M // IsMprojection X P}) : M) = P.val * (1 - Q.val) := rfl

/-- Order characterization in the Boolean algebra of $M$-projections on `X`:
`P ≤ Q ↔ P.1 * Q.1 = P.1`. -/
@[grind =] theorem mk_le_mk {P Q : {P : M // IsMprojection X P}} :
    P ≤ Q ↔ P.val * Q.val = P.val := Iff.rfl

end IsMprojection

end RealBooleanAlgebra

namespace NormedSpace

section TwoTorsionCounterexample

/-- The discrete `{0, 1}`-valued additive group norm `(1 : AddGroupNorm (ZMod 2))` upgrades
`ZMod 2` to a `NormedAddCommGroup`, inducing `‖(a, b)‖ = max ‖a‖ ‖b‖` on `ZMod 2 × ZMod 2`. -/
abbrev zmodTwoDiscreteNormedAddCommGroup : NormedAddCommGroup (ZMod 2) :=
  (1 : AddGroupNorm (ZMod 2)).toNormedAddCommGroup

/-- The additive endomorphism `P(a, b) = (a, 0)` on `ZMod 2 × ZMod 2`. -/
def zmodTwoFstEnd : AddMonoid.End (ZMod 2 × ZMod 2) :=
  (AddMonoidHom.inl (ZMod 2) (ZMod 2)).comp (AddMonoidHom.fst (ZMod 2) (ZMod 2))

/-- The shear additive endomorphism `Q(a, b) = (a + b, 0)` on `ZMod 2 × ZMod 2`. -/
def zmodTwoShearEnd : AddMonoid.End (ZMod 2 × ZMod 2) :=
  (AddMonoidHom.inl (ZMod 2) (ZMod 2)).comp
    (AddMonoidHom.fst (ZMod 2) (ZMod 2) + AddMonoidHom.snd (ZMod 2) (ZMod 2))

/-- Evaluation formula `zmodTwoFstEnd x = (x.1, 0)` on `ZMod 2 × ZMod 2`. -/
@[simp, grind =] theorem zmodTwoFstEnd_apply (x : ZMod 2 × ZMod 2) :
    zmodTwoFstEnd x = (x.1, 0) := by rfl

/-- Evaluation formula `zmodTwoShearEnd x = (x.1 + x.2, 0)` on `ZMod 2 × ZMod 2`. -/
@[simp, grind =] theorem zmodTwoShearEnd_apply (x : ZMod 2 × ZMod 2) :
    zmodTwoShearEnd x = (x.1 + x.2, 0) := by rfl

section
attribute [local instance] zmodTwoDiscreteNormedAddCommGroup

/-- **$2$-torsion failure of commutativity for $M$-projections**: on `ZMod 2 × ZMod 2` equipped
with the discrete norm on `ZMod 2` and the supremum product norm `‖(a, b)‖ = max ‖a‖ ‖b‖`, both
`zmodTwoFstEnd` and `zmodTwoShearEnd` are $M$-projections in `AddMonoid.End (ZMod 2 × ZMod 2)`,
yet `zmodTwoFstEnd * zmodTwoShearEnd ≠ zmodTwoShearEnd * zmodTwoFstEnd`. -/
theorem isMProjection_zmodTwoFstEnd_and_zmodTwoShearEnd_and_mul_ne :
    IsMprojection (ZMod 2 × ZMod 2) zmodTwoFstEnd ∧
      IsMprojection (ZMod 2 × ZMod 2) zmodTwoShearEnd ∧
      zmodTwoFstEnd * zmodTwoShearEnd ≠ zmodTwoShearEnd * zmodTwoFstEnd := by
  have hz2 : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  have hnorm1 : ‖(1 : ZMod 2)‖ = 1 := by change (if (1 : ZMod 2) = 0 then (0 : ℝ) else 1) = 1; simp
  refine ⟨⟨by ext ⟨a, b⟩ <;> simp, fun ⟨a, b⟩ ↦ ?_⟩, ⟨by ext ⟨a, b⟩ <;> simp, fun ⟨a, b⟩ ↦ ?_⟩, ?_⟩
  · have hsub : ((1 - zmodTwoFstEnd) • (a, b) : ZMod 2 × ZMod 2) = (0, b) := by
      change (a, b) - zmodTwoFstEnd (a, b) = (0, b); ext <;> simp
    rw [show (zmodTwoFstEnd • (a, b) : ZMod 2 × ZMod 2) = (a, 0) from rfl, hsub]
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [hnorm1]
  · have hsub : ((1 - zmodTwoShearEnd) • (a, b) : ZMod 2 × ZMod 2) = (-b, b) := by
      change (a, b) - zmodTwoShearEnd (a, b) = (-b, b); ext <;> simp
    rw [show (zmodTwoShearEnd • (a, b) : ZMod 2 × ZMod 2) = (a + b, 0) from rfl, hsub]
    have h11 : (1 + 1 : ZMod 2) = 0 := by decide
    rcases hz2 a with rfl | rfl <;> rcases hz2 b with rfl | rfl <;> simp [h11, hnorm1]
  · intro hcomm
    have heval := congrArg (fun R : AddMonoid.End (ZMod 2 × ZMod 2) ↦ (R (0, 1)).1) hcomm
    change ((zmodTwoFstEnd (zmodTwoShearEnd (0, 1))).1 : ZMod 2) =
      (zmodTwoShearEnd (zmodTwoFstEnd (0, 1))).1 at heval
    simp at heval

end

end TwoTorsionCounterexample

end NormedSpace

section BoundedOperators

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm contractivity `‖P‖ ≤ 1` of a bounded linear $L$-projection. -/
theorem IsLprojection.opNorm_le_one {P : E →L[𝕜] E} (hP : IsLprojection E P) : ‖P‖ ≤ 1 :=
  P.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul]; exact hP.norm_smul_le x

/-- Operator-norm contractivity `‖P‖ ≤ 1` of a bounded linear $M$-projection. -/
theorem IsMprojection.opNorm_le_one {P : E →L[𝕜] E} (hP : IsMprojection E P) : ‖P‖ ≤ 1 :=
  P.opNorm_le_bound zero_le_one fun x ↦ by rw [one_mul]; exact hP.norm_smul_le x

/-- Forward $L$-to-$M$ duality: if `P : E →L[𝕜] E` is an $L$-projection on `E`, then its Banach
transpose `ContinuousLinearMap.precomp 𝕜 P` is an $M$-projection on `StrongDual 𝕜 E`. -/
theorem IsLprojection.precomp {P : E →L[𝕜] E} (hP : IsLprojection E P) :
    IsMprojection (StrongDual 𝕜 E)
      (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  let P' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 P
  have h1P' : (1 - P') =
      (ContinuousLinearMap.precomp 𝕜 (1 - P) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
    ext f x; simp [P']
  refine ⟨by ext f x; exact congrArg f (DFunLike.congr_fun hP.proj.eq x),
    fun f ↦ le_antisymm ?_ ?_⟩
  · refine f.opNorm_le_bound (by positivity) fun x ↦ ?_
    have hPP : P (P x) = P x := DFunLike.congr_fun hP.proj.eq x
    have hP1P : P ((1 - P) x) = 0 := DFunLike.congr_fun hP.proj.mul_one_sub_self x
    have hx_split : f x = (P' • f) (P x) + ((1 - P') • f) ((1 - P) x) := by
      change f x = f (P (P x)) + (f ((1 - P) x) - f (P ((1 - P) x)))
      rw [hPP, hP1P, map_zero, sub_zero]
      change f x = f (P x) + f (x - P x); rw [map_sub, add_sub_cancel]
    calc
      ‖f x‖ ≤ ‖(P' • f) (P x)‖ + ‖((1 - P') • f) ((1 - P) x)‖ := hx_split ▸ norm_add_le _ _
      _ ≤ ‖P' • f‖ * ‖P x‖ + ‖(1 - P') • f‖ * ‖(1 - P) x‖ :=
        add_le_add ((P' • f).le_opNorm _) (((1 - P') • f).le_opNorm _)
      _ ≤ max ‖P' • f‖ ‖(1 - P') • f‖ * ‖P x‖ +
            max ‖P' • f‖ ‖(1 - P') • f‖ * ‖(1 - P) x‖ :=
        add_le_add (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      _ = max ‖P' • f‖ ‖(1 - P') • f‖ * ‖x‖ := by
        rw [← mul_add, show ‖P x‖ + ‖(1 - P) x‖ = ‖x‖ from (hP.Lnorm x).symm]
  · exact max_le
      ((f.opNorm_comp_le P).trans
        ((mul_le_mul_of_nonneg_left hP.opNorm_le_one (norm_nonneg f)).trans_eq (mul_one _)))
      (h1P' ▸ (f.opNorm_comp_le (1 - P)).trans
        ((mul_le_mul_of_nonneg_left hP.Lcomplement.opNorm_le_one (norm_nonneg f)).trans_eq
          (mul_one _)))

/-- Forward $M$-to-$L$ duality: if `P : E →L[𝕜] E` is an $M$-projection on `E`, then its Banach
transpose `ContinuousLinearMap.precomp 𝕜 P` is an $L$-projection on `StrongDual 𝕜 E`. -/
theorem IsMprojection.precomp {P : E →L[𝕜] E} (hP : IsMprojection E P) :
    IsLprojection (StrongDual 𝕜 E)
      (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
  let P' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 P
  have h1P' : (1 - P') =
      (ContinuousLinearMap.precomp 𝕜 (1 - P) : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) := by
    ext f x; simp [P']
  refine ⟨by ext f x; exact congrArg f (DFunLike.congr_fun hP.proj.eq x),
    fun f ↦ le_antisymm ?_ ?_⟩
  · exact (congrArg norm (show f = P' • f + (1 - P') • f by ext x; simp [P'])).trans_le
      (norm_add_le _ _)
  · by_contra hlt; push Not at hlt
    set ε : ℝ := (‖P' • f‖ + ‖(1 - P') • f‖ - ‖f‖) / 3 with hε_def
    have hε : 0 < ε := by positivity
    have hex (g : StrongDual 𝕜 E) : ∃ x : E, ‖x‖ ≤ 1 ∧ ‖g‖ - ε ≤ RCLike.re (g x) := by
      by_contra h; push Not at h
      have hbound := (StrongDual.re_apply_add_mul_norm_le_iff (f := g) (x := 0) (r := 1)
        zero_le_one).mpr fun x hx ↦ (h x (mem_closedBall_zero_iff.mp hx)).le
      simp only [map_zero, zero_add, one_mul] at hbound; linarith
    obtain ⟨x, hx1, hxre⟩ := hex (P' • f)
    obtain ⟨y, hy1, hyre⟩ := hex ((1 - P') • f)
    set z : E := P x + (1 - P) y
    have hPz : P z = P x := by
      have hPP : P (P x) = P x := DFunLike.congr_fun hP.proj.eq x
      have hP1P : P ((1 - P) y) = 0 := DFunLike.congr_fun hP.proj.mul_one_sub_self y
      rw [map_add, hPP, hP1P, add_zero]
    have h1Pz : (1 - P) z = (1 - P) y := by
      have h1PP : (1 - P) (P x) = 0 := DFunLike.congr_fun hP.proj.one_sub_mul_self x
      have h1P1P : (1 - P) ((1 - P) y) = (1 - P) y :=
        DFunLike.congr_fun hP.proj.one_sub.eq y
      rw [map_add, h1PP, h1P1P, zero_add]
    have hz_norm : ‖z‖ ≤ 1 := by
      rw [show ‖z‖ = max ‖P z‖ ‖(1 - P) z‖ from hP.Mnorm z, hPz, h1Pz]
      exact max_le ((hP.norm_smul_le x).trans hx1) ((hP.norm_one_sub_smul_le y).trans hy1)
    have hfz_eq : f z = (P' • f) x + ((1 - P') • f) y := h1P' ▸ map_add f (P x) ((1 - P) y)
    have hfz_re : ‖P' • f‖ + ‖(1 - P') • f‖ - 2 * ε ≤ RCLike.re (f z) := by
      rw [hfz_eq, map_add]; linarith
    have hfz_le : RCLike.re (f z) ≤ ‖f‖ :=
      (RCLike.re_le_norm (f z)).trans
        ((f.le_opNorm z).trans (mul_le_of_le_one_right (norm_nonneg f) hz_norm))
    have h3ε : 3 * ε = ‖P' • f‖ + ‖(1 - P') • f‖ - ‖f‖ := by rw [hε_def]; ring
    linarith

end BoundedOperators

section PrimalDualEquivalence

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

namespace NormedSpace

/-- **Cunningham--Alfsen--Effros primal--dual $M$--$L$ equivalence**: `P : E →L[𝕜] E` is an
$M$-projection on `E` iff `ContinuousLinearMap.precomp 𝕜 P` is an $L$-projection on `StrongDual`. -/
@[simp] theorem isLProjection_precomp_iff {P : E →L[𝕜] E} :
    IsLprojection (StrongDual 𝕜 E)
        (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ↔
      IsMprojection E P := by
  refine ⟨fun hP' ↦ ⟨ContinuousLinearMap.precompLinearIsometry.injective <| by
      simpa only [ContinuousLinearMap.precompLinearIsometry_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.precomp_comp] using hP'.proj.eq, fun x ↦ ?_⟩,
    IsMprojection.precomp⟩
  let P' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 P
  have hJx := hP'.precomp.Mnorm (inclusionInDoubleDual 𝕜 E x)
  have h1 : (ContinuousLinearMap.precomp 𝕜 P' :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) •
      inclusionInDoubleDual 𝕜 E x = inclusionInDoubleDual 𝕜 E (P x) :=
    ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual P x
  have h2 : (1 - (ContinuousLinearMap.precomp 𝕜 P' :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))) •
      inclusionInDoubleDual 𝕜 E x = inclusionInDoubleDual 𝕜 E ((1 - P) x) := by
    rw [sub_smul, one_smul, h1, ← map_sub]; rfl
  have hnorm (y : E) : ‖inclusionInDoubleDual 𝕜 E y‖ = ‖y‖ :=
    (inclusionInDoubleDualLi (E := E) 𝕜).norm_map y
  rwa [h1, h2, hnorm, hnorm, hnorm] at hJx

/-- **Cunningham--Alfsen--Effros primal--dual $L$--$M$ equivalence**: `P : E →L[𝕜] E` is an
$L$-projection on `E` iff `ContinuousLinearMap.precomp 𝕜 P` is an $M$-projection on `StrongDual`. -/
@[simp] theorem isMProjection_precomp_iff {P : E →L[𝕜] E} :
    IsMprojection (StrongDual 𝕜 E)
        (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) ↔
      IsLprojection E P := by
  refine ⟨fun hP' ↦ ⟨ContinuousLinearMap.precompLinearIsometry.injective <| by
      simpa only [ContinuousLinearMap.precompLinearIsometry_apply, ContinuousLinearMap.mul_def,
        ContinuousLinearMap.precomp_comp] using hP'.proj.eq, fun x ↦ ?_⟩,
    IsLprojection.precomp⟩
  let P' : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E := ContinuousLinearMap.precomp 𝕜 P
  have hJx := hP'.precomp.Lnorm (inclusionInDoubleDual 𝕜 E x)
  have h1 : (ContinuousLinearMap.precomp 𝕜 P' :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E)) •
      inclusionInDoubleDual 𝕜 E x = inclusionInDoubleDual 𝕜 E (P x) :=
    ContinuousLinearMap.precomp_precomp_inclusionInDoubleDual P x
  have h2 : (1 - (ContinuousLinearMap.precomp 𝕜 P' :
      StrongDual 𝕜 (StrongDual 𝕜 E) →L[𝕜] StrongDual 𝕜 (StrongDual 𝕜 E))) •
      inclusionInDoubleDual 𝕜 E x = inclusionInDoubleDual 𝕜 E ((1 - P) x) := by
    rw [sub_smul, one_smul, h1, ← map_sub]; rfl
  have hnorm (y : E) : ‖inclusionInDoubleDual 𝕜 E y‖ = ‖y‖ :=
    (inclusionInDoubleDualLi (E := E) 𝕜).norm_map y
  rwa [h1, h2, hnorm, hnorm, hnorm] at hJx

end NormedSpace

/-- Any two bounded linear $M$-projections on a normed space over `RCLike 𝕜` commute. -/
theorem IsMprojection.commute_clm {P Q : E →L[𝕜] E} (hP : IsMprojection E P)
    (hQ : IsMprojection E Q) : Commute P Q := by
  let _ : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E; exact hP.commute hQ

/-- Explicit equality form `P * Q = Q * P` for bounded linear $M$-projections over `RCLike 𝕜`. -/
theorem IsMprojection.mul_comm_clm {P Q : E →L[𝕜] E} (hP : IsMprojection E P)
    (hQ : IsMprojection E Q) : P * Q = Q * P := (hP.commute_clm hQ).eq

/-- Explicit equality form `P * Q = Q * P` of `IsLprojection.commute`. -/
theorem IsLprojection.mul_comm {P Q : E →L[𝕜] E} (hP : IsLprojection E P)
    (hQ : IsLprojection E Q) : P * Q = Q * P := by
  exact ContinuousLinearMap.precompLinearIsometry.injective <| by
    simpa only [ContinuousLinearMap.precompLinearIsometry_apply, ContinuousLinearMap.mul_def,
      ContinuousLinearMap.precomp_comp] using (hQ.precomp.commute_clm hP.precomp).eq

private lemma idem_sub_decomp {P : E →L[𝕜] E} (hP : IsIdempotentElem P) (x : E) {y : E}
    (hy : y ∈ LinearMap.range P.toLinearMap) :
    P • (x - y) = P x - y ∧ (1 - P) • (x - y) = x - P x := by
  have hyP : P y = y := (LinearMap.IsIdempotentElem.mem_range_iff
    (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP)).mp hy
  exact ⟨by simp only [ContinuousLinearMap.smul_def, map_sub, hyP],
    by simp only [ContinuousLinearMap.smul_def, sub_apply, one_apply_eq_self, map_sub, hyP,
      sub_self, sub_zero]⟩

/-- Best-approximation inequality for an $L$-projection `P : E →L[𝕜] E`: for every `x : E` and
`y ∈ LinearMap.range P.toLinearMap`, `‖x - P x‖ ≤ ‖x - y‖`. -/
theorem IsLprojection.norm_sub_apply_le {P : E →L[𝕜] E} (hP : IsLprojection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) : ‖x - P x‖ ≤ ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := idem_sub_decomp hP.proj x hy
  have h := hP.Lnorm (x - y); rw [h1, h2] at h
  linarith [norm_nonneg (P x - y)]

/-- **Strict best-approximation inequality for an $L$-projection**: for every `x : E` and
`y ∈ LinearMap.range P.toLinearMap` with `y ≠ P x`, `‖x - P x‖ < ‖x - y‖`. -/
theorem IsLprojection.norm_sub_apply_lt {P : E →L[𝕜] E} (hP : IsLprojection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) (hne : y ≠ P x) :
    ‖x - P x‖ < ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := idem_sub_decomp hP.proj x hy
  have h := hP.Lnorm (x - y); rw [h1, h2] at h
  linarith [norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)]

/-- Best-approximation inequality for an $M$-projection `P : E →L[𝕜] E`: for every `x : E` and
`y ∈ LinearMap.range P.toLinearMap`, `‖x - P x‖ ≤ ‖x - y‖`. -/
theorem IsMprojection.norm_sub_apply_le {P : E →L[𝕜] E} (hP : IsMprojection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) : ‖x - P x‖ ≤ ‖x - y‖ := by
  obtain ⟨h1, h2⟩ := idem_sub_decomp hP.proj x hy
  have h := hP.Mnorm (x - y); rw [h1, h2] at h
  exact h ▸ le_max_right _ _

/-- Two bounded linear $L$-projections with the same range are equal. -/
theorem IsLprojection.eq_of_range_eq {P Q : E →L[𝕜] E} (hP : IsLprojection E P)
    (hQ : IsLprojection E Q) (hrange : LinearMap.range P.toLinearMap =
      LinearMap.range Q.toLinearMap) : P = Q := by
  have hQP : Q * P = P := ContinuousLinearMap.coe_inj.mp <|
    (LinearMap.IsIdempotentElem.comp_eq_right_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ.proj) P.toLinearMap).mpr
      hrange.le
  have hPQ : P * Q = Q := ContinuousLinearMap.coe_inj.mp <|
    (LinearMap.IsIdempotentElem.comp_eq_right_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP.proj) Q.toLinearMap).mpr
      hrange.ge
  rw [← hQP, ← hP.mul_comm hQ, hPQ]

/-- Two bounded linear $M$-projections with the same range are equal. -/
theorem IsMprojection.eq_of_range_eq {P Q : E →L[𝕜] E} (hP : IsMprojection E P)
    (hQ : IsMprojection E Q) (hrange : LinearMap.range P.toLinearMap =
      LinearMap.range Q.toLinearMap) : P = Q := by
  have hQP : Q * P = P := ContinuousLinearMap.coe_inj.mp <|
    (LinearMap.IsIdempotentElem.comp_eq_right_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hQ.proj) P.toLinearMap).mpr
      hrange.le
  have hPQ : P * Q = Q := ContinuousLinearMap.coe_inj.mp <|
    (LinearMap.IsIdempotentElem.comp_eq_right_iff
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP.proj) Q.toLinearMap).mpr
      hrange.ge
  rw [← hQP, ← hP.mul_comm_clm hQ, hPQ]

end PrimalDualEquivalence

namespace Submodule

section Summands

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A subspace `F : Submodule 𝕜 E` is an **$L$-summand** of `E` if it is the range of a bounded
linear $L$-projection `P : E →L[𝕜] E`. -/
def IsLSummand (F : Submodule 𝕜 E) : Prop :=
  ∃ P : E →L[𝕜] E, IsLprojection E P ∧ LinearMap.range P.toLinearMap = F

/-- A subspace `F : Submodule 𝕜 E` is an **$M$-summand** of `E` if it is the range of a bounded
linear $M$-projection `P : E →L[𝕜] E`. -/
def IsMSummand (F : Submodule 𝕜 E) : Prop :=
  ∃ P : E →L[𝕜] E, IsMprojection E P ∧ LinearMap.range P.toLinearMap = F

/-- Definitional characterization of `Submodule.IsLSummand` as the range of a bounded linear
$L$-projection. -/
@[grind =] theorem isLSummand_iff {F : Submodule 𝕜 E} :
    F.IsLSummand ↔
      ∃ P : E →L[𝕜] E, IsLprojection E P ∧ LinearMap.range P.toLinearMap = F := Iff.rfl

/-- Definitional characterization of `Submodule.IsMSummand` as the range of a bounded linear
$M$-projection. -/
@[grind =] theorem isMSummand_iff {F : Submodule 𝕜 E} :
    F.IsMSummand ↔
      ∃ P : E →L[𝕜] E, IsMprojection E P ∧ LinearMap.range P.toLinearMap = F := Iff.rfl

/-- The zero submodule `⊥` is an $L$-summand of `E`. -/
@[simp, grind .] theorem isLSummand_bot : (⊥ : Submodule 𝕜 E).IsLSummand :=
  ⟨0, (0 : {P : E →L[𝕜] E // IsLprojection E P}).prop, LinearMap.range_zero⟩

/-- The whole space `⊤` is an $L$-summand of `E`. -/
@[simp, grind .] theorem isLSummand_top : (⊤ : Submodule 𝕜 E).IsLSummand :=
  ⟨1, (1 : {P : E →L[𝕜] E // IsLprojection E P}).prop, LinearMap.range_id⟩

/-- The zero submodule `⊥` is an $M$-summand of `E`. -/
@[simp, grind .] theorem isMSummand_bot : (⊥ : Submodule 𝕜 E).IsMSummand :=
  ⟨0, IsMprojection.zero, LinearMap.range_zero⟩

/-- The whole space `⊤` is an $M$-summand of `E`. -/
@[simp, grind .] theorem isMSummand_top : (⊤ : Submodule 𝕜 E).IsMSummand :=
  ⟨1, IsMprojection.one, LinearMap.range_id⟩

/-- Every $L$-summand of a normed space is norm closed. -/
theorem IsLSummand.isClosed {F : Submodule 𝕜 E} : F.IsLSummand → IsClosed (F : Set E) :=
  fun ⟨_, hP, hF⟩ ↦ hF ▸ ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.proj

/-- Every $M$-summand of a normed space is norm closed. -/
theorem IsMSummand.isClosed {F : Submodule 𝕜 E} : F.IsMSummand → IsClosed (F : Set E) :=
  fun ⟨_, hP, hF⟩ ↦ hF ▸ ContinuousLinearMap.IsIdempotentElem.isClosed_range hP.proj

/-- Every $L$-summand is the range of a unique bounded linear $L$-projection. -/
theorem IsLSummand.existsUnique {F : Submodule 𝕜 E} : F.IsLSummand →
    ∃! P : E →L[𝕜] E, IsLprojection E P ∧ LinearMap.range P.toLinearMap = F :=
  fun ⟨P, hP, hF⟩ ↦ ⟨P, ⟨hP, hF⟩, fun _ ⟨hQ, hQr⟩ ↦ hQ.eq_of_range_eq hP (hQr.trans hF.symm)⟩

/-- Every $M$-summand is the range of a unique bounded linear $M$-projection. -/
theorem IsMSummand.existsUnique {F : Submodule 𝕜 E} : F.IsMSummand →
    ∃! P : E →L[𝕜] E, IsMprojection E P ∧ LinearMap.range P.toLinearMap = F :=
  fun ⟨P, hP, hF⟩ ↦ ⟨P, ⟨hP, hF⟩, fun _ ⟨hQ, hQr⟩ ↦ hQ.eq_of_range_eq hP (hQr.trans hF.symm)⟩

end Summands

section Ideals

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- A subspace `F : Submodule 𝕜 E` is an **$M$-ideal** in `E` if `F` is norm closed in `E` and its
continuous annihilator `F.orthogonalBilin (topDualPairing 𝕜 E).flip` is an $L$-summand of
`StrongDual 𝕜 E`. -/
def IsMIdeal (F : Submodule 𝕜 E) : Prop :=
  IsClosed (F : Set E) ∧
    IsLSummand (E := StrongDual 𝕜 E) (F.orthogonalBilin (topDualPairing 𝕜 E).flip)

/-- Definitional characterization of `Submodule.IsMIdeal` via closedness and the annihilator being
an $L$-summand of `StrongDual 𝕜 E`. -/
@[grind =] theorem isMIdeal_iff {F : Submodule 𝕜 E} :
    F.IsMIdeal ↔
      IsClosed (F : Set E) ∧
        IsLSummand (E := StrongDual 𝕜 E) (F.orthogonalBilin (topDualPairing 𝕜 E).flip) := Iff.rfl

end Ideals

section NormedSummands

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- **Every $M$-summand is an $M$-ideal**: if `F` is the range of an $M$-projection `P`, then `F`
is closed and its continuous annihilator `F.orthogonalBilin (topDualPairing 𝕜 E).flip` is the
range of the dual $L$-projection `ContinuousLinearMap.precomp 𝕜 (1 - P)`. -/
theorem IsMSummand.isMIdeal {F : Submodule 𝕜 E} (hF : F.IsMSummand) : F.IsMIdeal := by
  refine ⟨hF.isClosed, ?_⟩
  obtain ⟨P, hP, rfl⟩ := hF
  refine ⟨ContinuousLinearMap.precomp 𝕜 (1 - P), hP.one_sub.precomp, ?_⟩
  rw [← ContinuousLinearMap.ker_precomp_eq_orthogonalBilin_range P,
    LinearMap.IsIdempotentElem.range_eq_ker_one_sub
      (ContinuousLinearMap.IsIdempotentElem.toLinearMap hP.one_sub.precomp.proj)]
  congr 1; ext f x; simp

/-- The zero submodule `⊥` is an $M$-ideal in a normed space `E`. -/
@[simp, grind .] theorem isMIdeal_bot : (⊥ : Submodule 𝕜 E).IsMIdeal := isMSummand_bot.isMIdeal

/-- The whole space `⊤` is an $M$-ideal in a normed space `E`. -/
@[simp, grind .] theorem isMIdeal_top : (⊤ : Submodule 𝕜 E).IsMIdeal := isMSummand_top.isMIdeal

end NormedSummands

end Submodule

section Rigidity

/-- **Strict-convexity rigidity of $L$-projections**: on a strictly convex normed space `E`, every
bounded linear $L$-projection `P : E →L[𝕜] E` is either `0` or `1`. -/
theorem IsLprojection.eq_zero_or_eq_one_of_strictConvexSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {P : E →L[𝕜] E} (hP : IsLprojection E P) : P = 0 ∨ P = 1 := by
  by_contra hne; push Not at hne; obtain ⟨hP0, hP1⟩ := hne
  have hex0 : ∃ u : E, P u ≠ 0 := by
    by_contra hall; push Not at hall; exact hP0 (ContinuousLinearMap.ext hall)
  have hex1 : ∃ v : E, (1 - P) v ≠ 0 := by
    by_contra hall; push Not at hall
    exact hP1 (ContinuousLinearMap.ext fun x ↦ (sub_eq_zero.mp (hall x)).symm)
  obtain ⟨u, hu⟩ := hex0; obtain ⟨v, hv⟩ := hex1
  have hun : 0 < ‖P u‖ := norm_pos_iff.mpr hu
  have hvn : 0 < ‖(1 - P) v‖ := norm_pos_iff.mpr hv
  set a : E := ((‖P u‖⁻¹ : ℝ) : 𝕜) • P u
  set b : E := ((‖(1 - P) v‖⁻¹ : ℝ) : 𝕜) • (1 - P) v
  have ha_norm : ‖a‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hun.le),
      inv_mul_cancel₀ hun.ne']
  have hb_norm : ‖b‖ = 1 := by
    rw [norm_smul, RCLike.norm_ofReal, abs_of_nonneg (inv_nonneg.mpr hvn.le),
      inv_mul_cancel₀ hvn.ne']
  have hPa : P a = a := by
    have hPP : P (P u) = P u := DFunLike.congr_fun hP.proj.eq u; rw [map_smul, hPP]
  have hPb : P b = 0 := by
    have hP1P : P ((1 - P) v) = 0 := DFunLike.congr_fun hP.proj.mul_one_sub_self v
    rw [map_smul, hP1P, smul_zero]
  have hab_ne : a ≠ b := fun hab ↦ by linarith [show ‖a‖ = 0 by rw [← hPa, hab, hPb, norm_zero]]
  have h1Pa : (1 - P) a = 0 := by change a - P a = 0; rw [hPa, sub_self]
  have h1Pb : (1 - P) b = b := by change b - P b = b; rw [hPb, sub_zero]
  have hsum_norm : ‖a + b‖ = ‖a‖ + ‖b‖ := by
    have h : ‖a + b‖ = ‖P (a + b)‖ + ‖(1 - P) (a + b)‖ := hP.Lnorm (a + b)
    rwa [map_add, hPa, hPb, add_zero, map_add, h1Pa, h1Pb, zero_add] at h
  exact hab_ne (eq_of_norm_eq_of_norm_add_eq (ha_norm.trans hb_norm.symm) hsum_norm)

/-- **Dual strict-convexity rigidity of $M$-projections**: if `StrongDual 𝕜 E` is strictly convex
over `ℝ`, then every bounded linear $M$-projection `P : E →L[𝕜] E` is either `0` or `1`. -/
theorem IsMprojection.eq_zero_or_eq_one_of_strictConvexSpace_strongDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [StrictConvexSpace ℝ (StrongDual 𝕜 E)]
    {P : E →L[𝕜] E} (hP : IsMprojection E P) : P = 0 ∨ P = 1 := by
  rcases hP.precomp.eq_zero_or_eq_one_of_strictConvexSpace with h0 | h1
  · left; exact ContinuousLinearMap.precompLinearIsometry.injective <| by
      simpa only [ContinuousLinearMap.precompLinearIsometry_apply, map_zero] using h0
  · right; exact ContinuousLinearMap.precompLinearIsometry.injective <| by
      simpa only [ContinuousLinearMap.precompLinearIsometry_apply, ContinuousLinearMap.one_def,
        ContinuousLinearMap.precomp_id] using h1

/-- **Hilbert-space rigidity of $M$-projections**: on any complete inner product space `H` over
`RCLike 𝕜`, the only bounded linear $M$-projections `P : H →L[𝕜] H` are `0` and `1`. -/
theorem IsMprojection.eq_zero_or_eq_one_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P : H →L[𝕜] H} (hP : IsMprojection H P) : P = 0 ∨ P = 1 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  have _ : IsScalarTower ℝ 𝕜 H := IsScalarTower.restrictScalars ℝ 𝕜 H
  have _ : StrictConvexSpace ℝ (StrongDual 𝕜 H) :=
    LinearIsometry.strictConvexSpace (F := H)
      { toFun := (InnerProductSpace.toDual 𝕜 H).symm
        map_add' := map_add _
        map_smul' := fun r f ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul 𝕜 r f, ← algebraMap_smul 𝕜 r,
            map_smulₛₗ, RCLike.algebraMap_eq_ofReal, RCLike.conj_ofReal]
        norm_map' := (InnerProductSpace.toDual 𝕜 H).symm.norm_map }
  exact hP.eq_zero_or_eq_one_of_strictConvexSpace_strongDual

/-- **Inner-product-space rigidity of $L$-projections**: on any inner product space `H` over
`RCLike 𝕜`, the only bounded linear $L$-projections `P : H →L[𝕜] H` are `0` and `1`. -/
theorem IsLprojection.eq_zero_or_eq_one_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {P : H →L[𝕜] H} (hP : IsLprojection H P) : P = 0 ∨ P = 1 := by
  let _ : InnerProductSpace ℝ H := InnerProductSpace.rclikeToReal 𝕜 H
  exact hP.eq_zero_or_eq_one_of_strictConvexSpace

end Rigidity

namespace NormedSpace

section CoordinateSeparations

/-- First-coordinate projection `(x₀, x₁) ↦ (x₀, 0)` on `Fin 2 → ℝ` (`ℓ^∞₂(ℝ)`). -/
noncomputable def piSupCoordProj : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) :=
  (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0)

/-- First-coordinate projection `(x₀, x₁) ↦ (x₀, 0)` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (`ℓ¹₂(ℝ)`). -/
noncomputable def piLpOneCoordProj :
    PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) :=
  (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
    (piSupCoordProj.comp
      (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap)

/-- Definitional unfolding of `NormedSpace.piSupCoordProj`. -/
theorem piSupCoordProj_def : piSupCoordProj =
    (ContinuousLinearMap.single (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0).comp
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) 0) := by rfl

/-- Coordinate evaluation of `NormedSpace.piSupCoordProj` on `Fin 2 → ℝ`. -/
@[simp, grind =] theorem piSupCoordProj_apply (x : Fin 2 → ℝ) (i : Fin 2) :
    piSupCoordProj x i = if i = 0 then x 0 else 0 := by simp [piSupCoordProj_def, Pi.single_apply]

/-- Definitional unfolding of `NormedSpace.piLpOneCoordProj`. -/
theorem piLpOneCoordProj_def : piLpOneCoordProj =
    (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).symm.toContinuousLinearMap.comp
      (piSupCoordProj.comp
        (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin 2 ↦ ℝ)).toContinuousLinearMap) := by rfl

/-- Coordinate evaluation of `NormedSpace.piLpOneCoordProj` on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)`. -/
@[simp, grind =] theorem piLpOneCoordProj_apply (x : PiLp 1 (fun _ : Fin 2 ↦ ℝ)) (i : Fin 2) :
    piLpOneCoordProj x i = if i = 0 then x 0 else 0 := by simp [piLpOneCoordProj_def]

/-- First-coordinate projection on `Fin 2 → ℝ` is nonzero and distinct from `1`. -/
theorem piSupCoordProj_ne_zero : piSupCoordProj ≠ 0 := fun h ↦ by
  simpa using congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ T (fun _ ↦ 1) 0) h

/-- First-coordinate projection on `Fin 2 → ℝ` is not `1`. -/
theorem piSupCoordProj_ne_one : piSupCoordProj ≠ 1 := fun h ↦ by
  simpa using congrArg (fun T : (Fin 2 → ℝ) →L[ℝ] (Fin 2 → ℝ) ↦ T (fun _ ↦ 1) 1) h

/-- First-coordinate projection on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is nonzero. -/
theorem piLpOneCoordProj_ne_zero : piLpOneCoordProj ≠ 0 := fun h ↦ by
  simpa using congrArg (fun T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
    T (WithLp.toLp 1 fun _ ↦ 1) 0) h

/-- First-coordinate projection on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is not `1`. -/
theorem piLpOneCoordProj_ne_one : piLpOneCoordProj ≠ 1 := fun h ↦ by
  simpa using congrArg (fun T : PiLp 1 (fun _ : Fin 2 ↦ ℝ) →L[ℝ] PiLp 1 (fun _ : Fin 2 ↦ ℝ) ↦
    T (WithLp.toLp 1 fun _ ↦ 1) 1) h

/-- First-coordinate projection on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is a nontrivial $L$-projection. -/
theorem isLProjection_piLpOneCoordProj :
    IsLprojection (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) piLpOneCoordProj := by
  refine ⟨by ext y i; fin_cases i <;> simp, fun x ↦ ?_⟩
  change ‖x‖ = ‖piLpOneCoordProj x‖ + ‖x - piLpOneCoordProj x‖
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]; simp

/-- First-coordinate projection on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` is **not** an $M$-projection. -/
theorem not_isMProjection_piLpOneCoordProj :
    ¬ IsMprojection (PiLp 1 (fun _ : Fin 2 ↦ ℝ)) piLpOneCoordProj := fun hM ↦ by
  have hx := hM.Mnorm (WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ))
  change ‖(WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ))‖ =
    max ‖piLpOneCoordProj (WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ))‖
      ‖(WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ)) -
        piLpOneCoordProj (WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ))‖ at hx
  rw [PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1, PiLp.norm_eq_of_L1,
    Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two] at hx
  norm_num [PiLp.toLp_apply] at hx

/-- First-coordinate projection on `Fin 2 → ℝ` (`ℓ^∞₂(ℝ)`) is a nontrivial $M$-projection. -/
theorem isMProjection_piSupCoordProj : IsMprojection (Fin 2 → ℝ) piSupCoordProj := by
  refine ⟨by ext y i; fin_cases i <;> simp, fun x ↦ ?_⟩
  change ‖x‖ = max ‖piSupCoordProj x‖ ‖x - piSupCoordProj x‖
  simp [Pi.norm_def, Fin.univ_succ]

/-- First-coordinate projection on `Fin 2 → ℝ` (`ℓ^∞₂(ℝ)`) is **not** an $L$-projection. -/
theorem not_isLProjection_piSupCoordProj : ¬ IsLprojection (Fin 2 → ℝ) piSupCoordProj := fun hL ↦ by
  have hx := hL.Lnorm (fun _ : Fin 2 ↦ (1 : ℝ))
  change ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = ‖piSupCoordProj (fun _ : Fin 2 ↦ (1 : ℝ))‖ +
    ‖(fun _ : Fin 2 ↦ (1 : ℝ)) - piSupCoordProj (fun _ : Fin 2 ↦ (1 : ℝ))‖ at hx
  simp [Pi.norm_def, Fin.univ_succ] at hx

/-- Nontrivial positive and negative witness on `Fin 2 → ℝ` (`ℓ^∞₂(ℝ)`): the first-coordinate axis
is a proper nonzero $M$-summand (and hence an $M$-ideal) that is not an $L$-summand. -/
theorem exists_nontrivial_isMSummand_and_not_isLSummand :
    ∃ F : Submodule ℝ (Fin 2 → ℝ),
      F ≠ ⊥ ∧ F ≠ ⊤ ∧ F.IsMSummand ∧ F.IsMIdeal ∧ ¬ F.IsLSummand := by
  let F : Submodule ℝ (Fin 2 → ℝ) := LinearMap.range piSupCoordProj.toLinearMap
  have hM : F.IsMSummand := ⟨piSupCoordProj, isMProjection_piSupCoordProj, rfl⟩
  refine ⟨F, fun hbot ↦ piSupCoordProj_ne_zero (ContinuousLinearMap.ext fun x ↦ funext fun i ↦ ?_),
    fun htop ↦ ?_, hM, hM.isMIdeal, ?_⟩
  · have hx : piSupCoordProj x ∈ F := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx; exact congrFun hx i
  · obtain ⟨u, hu⟩ := (show (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ F by rw [htop]; trivial)
    have h1 := congrArg (fun v : Fin 2 → ℝ ↦ v 1) hu; simp at h1
  · rintro ⟨Q, hQL, hQr⟩
    obtain ⟨c_vec, hc_eq⟩ := (show Q (fun _ : Fin 2 ↦ (1 : ℝ)) ∈ F from hQr ▸ ⟨_, rfl⟩)
    set c : ℝ := c_vec 0
    have hQ11 : Q (fun _ : Fin 2 ↦ (1 : ℝ)) = Pi.single 0 c := by
      ext i; rw [← hc_eq]; fin_cases i <;> simp [c]
    have hnorm_x : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ = 1 := by simp
    have hnorm_Qx : ‖Q (fun _ : Fin 2 ↦ (1 : ℝ))‖ = |c| := by
      rw [hQ11, Pi.norm_single, Real.norm_eq_abs]
    have hnorm_1Qx : 1 ≤ ‖(1 - Q) (fun _ : Fin 2 ↦ (1 : ℝ))‖ := by
      have hcoord1 : ((1 - Q) (fun _ : Fin 2 ↦ (1 : ℝ))) 1 = 1 := by
        change (1 : ℝ) - Q (fun _ : Fin 2 ↦ (1 : ℝ)) 1 = 1; rw [hQ11]; simp
      simpa [hcoord1] using norm_le_pi_norm ((1 - Q) (fun _ : Fin 2 ↦ (1 : ℝ))) 1
    have hsum : ‖(fun _ : Fin 2 ↦ (1 : ℝ))‖ =
        ‖Q (fun _ : Fin 2 ↦ (1 : ℝ))‖ + ‖(1 - Q) (fun _ : Fin 2 ↦ (1 : ℝ))‖ :=
      hQL.Lnorm (fun _ : Fin 2 ↦ (1 : ℝ))
    have hc0 : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg c])
    have hbest := hQL.norm_sub_apply_lt (fun _ : Fin 2 ↦ (1 : ℝ))
      (y := Pi.single 0 1) (by rw [hQr]; exact ⟨Pi.single 0 1, by ext i; fin_cases i <;> simp⟩)
      (by rw [hQ11, hc0, Pi.single_zero]; intro h; have := congrArg (fun v ↦ v 0) h; simp at this)
    rw [hQ11, hc0, Pi.single_zero, sub_zero, hnorm_x, Pi.norm_def] at hbest
    simp [Fin.univ_succ] at hbest

/-- Nontrivial positive and negative witness on `PiLp 1 (fun _ : Fin 2 ↦ ℝ)` (`ℓ¹₂(ℝ)`): the
first-coordinate axis is a proper nonzero $L$-summand that is not an $M$-summand. -/
theorem exists_nontrivial_isLSummand_and_not_isMSummand :
    ∃ F : Submodule ℝ (PiLp 1 (fun _ : Fin 2 ↦ ℝ)),
      F ≠ ⊥ ∧ F ≠ ⊤ ∧ F.IsLSummand ∧ ¬ F.IsMSummand := by
  let E := PiLp 1 (fun _ : Fin 2 ↦ ℝ)
  let F : Submodule ℝ E := LinearMap.range piLpOneCoordProj.toLinearMap
  refine ⟨F, fun hbot ↦ piLpOneCoordProj_ne_zero ?_, fun htop ↦ ?_,
    ⟨piLpOneCoordProj, isLProjection_piLpOneCoordProj, rfl⟩, ?_⟩
  · ext x i; have hx : piLpOneCoordProj x ∈ F := ⟨x, rfl⟩
    rw [hbot, Submodule.mem_bot] at hx; exact congrArg (fun v : E ↦ v i) hx
  · obtain ⟨u, hu⟩ := (show (WithLp.toLp 1 fun _ : Fin 2 ↦ (1 : ℝ)) ∈ F by rw [htop]; trivial)
    have h1 := congrArg (fun v : E ↦ v 1) hu; simp at h1
  · rintro ⟨Q, hQM, hQr⟩
    obtain ⟨c_vec, hc_eq⟩ := (show Q (PiLp.single 1 1 1) ∈ F from hQr ▸ ⟨_, rfl⟩)
    set c : ℝ := c_vec 0
    have hQe1 : Q (PiLp.single 1 1 1) = PiLp.single 1 0 c := by
      ext i; rw [← hc_eq]; fin_cases i <;> simp [c]
    have hnorm_e1 : ‖(PiLp.single 1 (1 : Fin 2) (1 : ℝ) : E)‖ = 1 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two]; simp
    have h0 : ((1 - Q) (PiLp.single 1 1 1)) 0 = -c := by
      change (PiLp.single 1 (1 : Fin 2) (1 : ℝ) : E) 0 - Q (PiLp.single 1 1 1) 0 = -c
      rw [hQe1]; simp
    have h1 : ((1 - Q) (PiLp.single 1 1 1)) 1 = 1 := by
      change (PiLp.single 1 (1 : Fin 2) (1 : ℝ) : E) 1 - Q (PiLp.single 1 1 1) 1 = 1
      rw [hQe1]; simp
    have h1Qe1 : ‖(1 - Q) (PiLp.single 1 1 1)‖ = |c| + 1 := by
      rw [PiLp.norm_eq_of_L1, Fin.sum_univ_two, h0, h1, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_neg, abs_one]
    have hle : ‖(1 - Q) (PiLp.single 1 1 1)‖ ≤ ‖(PiLp.single 1 (1 : Fin 2) (1 : ℝ) : E)‖ :=
      hQM.norm_one_sub_smul_le (PiLp.single 1 1 1)
    have hc0 : c = 0 := abs_eq_zero.mp (by linarith [abs_nonneg c])
    have hQe0 : Q (PiLp.single 1 0 1) = PiLp.single 1 0 1 := by
      obtain ⟨v, hv⟩ : (PiLp.single 1 0 1 : E) ∈ LinearMap.range Q.toLinearMap :=
        hQr ▸ ⟨PiLp.single 1 0 1, by ext i; fin_cases i <;> simp⟩
      exact hv ▸ DFunLike.congr_fun hQM.proj.eq v
    have hQeq : Q = piLpOneCoordProj := by
      ext x i
      conv_lhs => rw [show x = x 0 • PiLp.single 1 0 1 + x 1 • PiLp.single 1 1 1 by
        ext j; fin_cases j <;> simp]
      rw [map_add, map_smul, map_smul, hQe0, hQe1, hc0]; fin_cases i <;> simp
    exact not_isMProjection_piLpOneCoordProj (hQeq ▸ hQM)

/-- Nontrivial negative witness for `Submodule.IsMIdeal` on `EuclideanSpace ℝ (Fin 2)`: the
first-coordinate axis is closed, nonzero, and proper, yet is not an $M$-ideal. -/
theorem exists_nontrivial_isClosed_and_not_isMIdeal :
    ∃ F : Submodule ℝ (EuclideanSpace ℝ (Fin 2)),
      F ≠ ⊥ ∧ F ≠ ⊤ ∧ IsClosed (F : Set (EuclideanSpace ℝ (Fin 2))) ∧ ¬ F.IsMIdeal := by
  let H := EuclideanSpace ℝ (Fin 2)
  let p0 : StrongDual ℝ H := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 0
  let p1 : StrongDual ℝ H := PiLp.proj 2 (fun _ : Fin 2 ↦ ℝ) 1
  let e0 : H := PiLp.single 2 0 1
  let e1 : H := PiLp.single 2 1 1
  let F : Submodule ℝ H := p1.ker
  refine ⟨F, fun hbot ↦ ?_, fun htop ↦ ?_, p1.isClosed_ker, ?_⟩
  · have he0 : e0 ∈ F := by change e0.ofLp 1 = 0; simp [e0]
    rw [hbot, Submodule.mem_bot] at he0; simpa [e0] using congrArg (fun v : H ↦ v 0) he0
  · simpa [e1] using (show e1.ofLp 1 = 0 from (show e1 ∈ F by rw [htop]; trivial))
  · rintro ⟨_, R, hRL, hRr⟩
    have _ : StrictConvexSpace ℝ (StrongDual ℝ H) :=
      (InnerProductSpace.toDual ℝ H).strictConvexSpace_iff.mp inferInstance
    rcases hRL.eq_zero_or_eq_one_of_strictConvexSpace with rfl | rfl
    · obtain ⟨g, hg⟩ : p1 ∈ LinearMap.range (0 : StrongDual ℝ H →L[ℝ] StrongDual ℝ H).toLinearMap :=
        by rw [hRr, Submodule.mem_orthogonalBilin]; exact fun y hy ↦ hy
      have h1 : (0 : ℝ) = e1.ofLp 1 := congrArg (fun f : StrongDual ℝ H ↦ f e1) hg
      simp [e1] at h1
    · have hp0 : p0 ∈ F.orthogonalBilin (topDualPairing ℝ H).flip := hRr ▸ ⟨p0, rfl⟩
      have he0 : e0 ∈ F := by change e0.ofLp 1 = 0; simp [e0]
      have h0 : e0.ofLp 0 = 0 := Submodule.mem_orthogonalBilin.mp hp0 e0 he0; simp [e0] at h0

end CoordinateSeparations

section CompatibilityAliases

section CompatModuleProjections

variable (X : Type*) [NormedAddCommGroup X] {M : Type*} [Ring M] [Module M X]

/-- Backward-compatible alias for Mathlib's `IsLprojection`. -/
abbrev IsLProjection (P : M) : Prop := _root_.IsLprojection X P

/-- Backward-compatible alias for Mathlib's `IsMprojection`. -/
abbrev IsMProjection (P : M) : Prop := _root_.IsMprojection X P

variable {X}

/-- Definitional unfolding of `NormedSpace.IsLProjection X P`. -/
theorem isLProjection_def {P : M} :
    IsLProjection X P ↔ IsIdempotentElem P ∧ ∀ x : X, ‖x‖ = ‖P • x‖ + ‖(1 - P) • x‖ :=
  ⟨fun h ↦ ⟨h.proj, h.Lnorm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `NormedSpace.IsLProjection X P` via `P * P = P` and the $\ell^1$ norm
decomposition. -/
theorem isLProjection_iff {P : M} :
    IsLProjection X P ↔ P * P = P ∧ ∀ x : X, ‖x‖ = ‖P • x‖ + ‖(1 - P) • x‖ :=
  isLProjection_def

/-- Definitional unfolding of `NormedSpace.IsMProjection X P`. -/
theorem isMProjection_def {P : M} :
    IsMProjection X P ↔ IsIdempotentElem P ∧ ∀ x : X, ‖x‖ = max ‖P • x‖ ‖(1 - P) • x‖ :=
  ⟨fun h ↦ ⟨h.proj, h.Mnorm⟩, fun ⟨h1, h2⟩ ↦ ⟨h1, h2⟩⟩

/-- Characterization of `NormedSpace.IsMProjection X P` via `P * P = P` and the $\ell^\infty$
norm decomposition. -/
theorem isMProjection_iff {P : M} :
    IsMProjection X P ↔ P * P = P ∧ ∀ x : X, ‖x‖ = max ‖P • x‖ ‖(1 - P) • x‖ :=
  isMProjection_def

/-- The zero element `0 : M` is an $L$-projection on `X`. -/
theorem isLProjection_zero : IsLProjection X (0 : M) := ⟨.zero, fun x ↦ by simp⟩

/-- The identity element `1 : M` is an $L$-projection on `X`. -/
theorem isLProjection_one : IsLProjection X (1 : M) := ⟨.one, fun x ↦ by simp⟩

/-- The zero element `0 : M` is an $M$-projection on `X`. -/
theorem isMProjection_zero : IsMProjection X (0 : M) := _root_.IsMprojection.zero

/-- The identity element `1 : M` is an $M$-projection on `X`. -/
theorem isMProjection_one : IsMProjection X (1 : M) := _root_.IsMprojection.one

namespace IsLProjection

/-- Underlying idempotence of an $L$-projection. -/
protected theorem isIdempotentElem {P : M} (hP : IsLProjection X P) : IsIdempotentElem P :=
  hP.proj

/-- Underlying `P * P = P` identity of an $L$-projection. -/
protected theorem mul_self {P : M} (hP : IsLProjection X P) : P * P = P :=
  hP.proj.eq

/-- Defining $\ell^1$ norm decomposition of an $L$-projection. -/
protected theorem norm_eq {P : M} (hP : IsLProjection X P) (x : X) :
    ‖x‖ = ‖P • x‖ + ‖(1 - P) • x‖ :=
  hP.Lnorm x

/-- If `P` is an $L$-projection on `X`, then `1 - P` is also an $L$-projection on `X`. -/
protected theorem one_sub {P : M} (hP : IsLProjection X P) : IsLProjection X (1 - P) :=
  hP.Lcomplement

/-- Every $L$-projection is contractive on `X`: `‖P • x‖ ≤ ‖x‖`. -/
theorem norm_smul_le {P : M} (hP : IsLProjection X P) (x : X) : ‖P • x‖ ≤ ‖x‖ :=
  _root_.IsLprojection.norm_smul_le hP x

/-- Complementary contractivity `‖(1 - P) • x‖ ≤ ‖x‖` for an $L$-projection `P`. -/
theorem norm_one_sub_smul_le {P : M} (hP : IsLProjection X P) (x : X) : ‖(1 - P) • x‖ ≤ ‖x‖ :=
  _root_.IsLprojection.norm_one_sub_smul_le hP x

end IsLProjection

/-- `1 - P` is an $L$-projection on `X` iff `P` is an $L$-projection on `X`. -/
theorem isLProjection_one_sub_iff {P : M} : IsLProjection X (1 - P) ↔ IsLProjection X P :=
  (_root_.IsLprojection.Lcomplement_iff P).symm

namespace IsMProjection

/-- Underlying idempotence of an $M$-projection. -/
protected theorem isIdempotentElem {P : M} (hP : IsMProjection X P) : IsIdempotentElem P :=
  hP.proj

/-- Underlying `P * P = P` identity of an $M$-projection. -/
protected theorem mul_self {P : M} (hP : IsMProjection X P) : P * P = P :=
  hP.proj.eq

/-- Defining $\ell^\infty$ norm decomposition of an $M$-projection. -/
protected theorem norm_eq {P : M} (hP : IsMProjection X P) (x : X) :
    ‖x‖ = max ‖P • x‖ ‖(1 - P) • x‖ :=
  hP.Mnorm x

/-- If `P` is an $M$-projection on `X`, then `1 - P` is also an $M$-projection on `X`. -/
protected theorem one_sub {P : M} (hP : IsMProjection X P) : IsMProjection X (1 - P) :=
  _root_.IsMprojection.one_sub hP

/-- Every $M$-projection is contractive on `X`: `‖P • x‖ ≤ ‖x‖`. -/
theorem norm_smul_le {P : M} (hP : IsMProjection X P) (x : X) : ‖P • x‖ ≤ ‖x‖ :=
  _root_.IsMprojection.norm_smul_le hP x

/-- Complementary contractivity `‖(1 - P) • x‖ ≤ ‖x‖` for an $M$-projection `P`. -/
theorem norm_one_sub_smul_le {P : M} (hP : IsMProjection X P) (x : X) : ‖(1 - P) • x‖ ≤ ‖x‖ :=
  _root_.IsMprojection.norm_one_sub_smul_le hP x

/-- **Alfsen--Effros growth bound** (backward-compatible wrapper). -/
theorem norm_nsmul_one_sub_mul_mul_smul_le {P Q : M} (hP : IsMProjection X P)
    (hQ : IsMProjection X Q) (x : X) (n : ℕ) :
    ‖n • (((1 - P) * Q * P) • x)‖ ≤ ‖P • x‖ :=
  _root_.IsMprojection.norm_nsmul_one_sub_mul_mul_smul_le hP hQ x n

/-- Product closure for commuting $M$-projections (backward-compatible wrapper). -/
theorem mul_of_commute {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q)
    (hcomm : Commute P Q) : IsMProjection X (P * Q) :=
  _root_.IsMprojection.mul_of_commute hP hQ hcomm

/-- Join closure for commuting $M$-projections (backward-compatible wrapper). -/
theorem add_sub_mul_of_commute {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q)
    (hcomm : Commute P Q) : IsMProjection X (P + Q - P * Q) :=
  _root_.IsMprojection.add_sub_mul_of_commute hP hQ hcomm

end IsMProjection

/-- `1 - P` is an $M$-projection on `X` iff `P` is an $M$-projection on `X`. -/
theorem isMProjection_one_sub_iff {P : M} : IsMProjection X (1 - P) ↔ IsMProjection X P :=
  _root_.IsMprojection.one_sub_iff

end CompatModuleProjections

section CompatRealBooleanAlgebra

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  {M : Type*} [Ring M] [Module M X] [FaithfulSMul M X]

namespace IsMProjection

/-- On a real normed space `X` with faithful `M`-action, `(1 - P) * Q * P = 0`. -/
theorem one_sub_mul_mul_eq_zero {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q) :
    (1 - P) * Q * P = 0 :=
  _root_.IsMprojection.one_sub_mul_mul_eq_zero hP hQ

/-- **Alfsen--Effros commutativity theorem** (backward-compatible wrapper). -/
theorem commute {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q) : Commute P Q :=
  _root_.IsMprojection.commute hP hQ

/-- Explicit equality form `P * Q = Q * P` of `NormedSpace.IsMProjection.commute`. -/
theorem mul_comm {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q) : P * Q = Q * P :=
  _root_.IsMprojection.mul_comm hP hQ

/-- Product closure of $M$-projections on a real normed space with faithful `M`-action. -/
theorem mul {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q) :
    IsMProjection X (P * Q) :=
  _root_.IsMprojection.mul hP hQ

/-- Join closure `P + Q - P * Q` of $M$-projections on a real normed space. -/
theorem add_sub_mul {P Q : M} (hP : IsMProjection X P) (hQ : IsMProjection X Q) :
    IsMProjection X (P + Q - P * Q) :=
  _root_.IsMprojection.add_sub_mul hP hQ

/-- Backward-compatible alias for `IsMprojection.instBooleanAlgebra`. -/
abbrev instBooleanAlgebra : BooleanAlgebra {P : M // IsMProjection X P} :=
  _root_.IsMprojection.instBooleanAlgebra

variable (X M) in
/-- The bottom element of the Boolean algebra of $M$-projections on `X` coerces to `0 : M`. -/
theorem coe_bot : ((⊥ : {P : M // IsMProjection X P}) : M) = 0 := rfl

variable (X M) in
/-- The top element of the Boolean algebra of $M$-projections on `X` coerces to `1 : M`. -/
theorem coe_top : ((⊤ : {P : M // IsMProjection X P}) : M) = 1 := rfl

/-- The complement `Pᶜ` of an $M$-projection on `X` coerces to `1 - P.1`. -/
theorem coe_compl (P : {P : M // IsMProjection X P}) :
    ((Pᶜ : {P : M // IsMProjection X P}) : M) = 1 - P.val := rfl

/-- The infimum `P ⊓ Q` of two $M$-projections on `X` coerces to `P.1 * Q.1`. -/
theorem coe_inf (P Q : {P : M // IsMProjection X P}) :
    ((P ⊓ Q : {P : M // IsMProjection X P}) : M) = P.val * Q.val := rfl

/-- The supremum `P ⊔ Q` of two $M$-projections on `X` coerces to `P.1 + Q.1 - P.1 * Q.1`. -/
theorem coe_sup (P Q : {P : M // IsMProjection X P}) :
    ((P ⊔ Q : {P : M // IsMProjection X P}) : M) = P.val + Q.val - P.val * Q.val := rfl

/-- The set difference `P \ Q` of two $M$-projections on `X` coerces to `P.1 * (1 - Q.1)`. -/
theorem coe_sdiff (P Q : {P : M // IsMProjection X P}) :
    ((P \ Q : {P : M // IsMProjection X P}) : M) = P.val * (1 - Q.val) := rfl

/-- Order characterization in the Boolean algebra of $M$-projections on `X`. -/
theorem mk_le_mk {P Q : {P : M // IsMProjection X P}} : P ≤ Q ↔ P.val * Q.val = P.val := Iff.rfl

end IsMProjection

end CompatRealBooleanAlgebra

section CompatBoundedAndPrimalDual

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]

/-- Operator-norm contractivity `‖P‖ ≤ 1` of a bounded linear $L$-projection. -/
theorem IsLProjection.opNorm_le_one {P : E →L[𝕜] E} (hP : IsLProjection E P) : ‖P‖ ≤ 1 :=
  _root_.IsLprojection.opNorm_le_one hP

/-- Operator-norm contractivity `‖P‖ ≤ 1` of a bounded linear $M$-projection. -/
theorem IsMProjection.opNorm_le_one {P : E →L[𝕜] E} (hP : IsMProjection E P) : ‖P‖ ≤ 1 :=
  _root_.IsMprojection.opNorm_le_one hP

/-- Forward $L$-to-$M$ duality (backward-compatible wrapper). -/
theorem IsLProjection.precomp {P : E →L[𝕜] E} (hP : IsLProjection E P) :
    IsMProjection (StrongDual 𝕜 E)
      (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) :=
  _root_.IsLprojection.precomp hP

/-- Forward $M$-to-$L$ duality (backward-compatible wrapper). -/
theorem IsMProjection.precomp {P : E →L[𝕜] E} (hP : IsMProjection E P) :
    IsLProjection (StrongDual 𝕜 E)
      (ContinuousLinearMap.precomp 𝕜 P : StrongDual 𝕜 E →L[𝕜] StrongDual 𝕜 E) :=
  _root_.IsMprojection.precomp hP

/-- Any two bounded linear $M$-projections on a normed space over `RCLike 𝕜` commute. -/
theorem IsMProjection.commute_clm {P Q : E →L[𝕜] E} (hP : IsMProjection E P)
    (hQ : IsMProjection E Q) : Commute P Q :=
  _root_.IsMprojection.commute_clm hP hQ

/-- Explicit equality form `P * Q = Q * P` for bounded linear $M$-projections over `RCLike 𝕜`. -/
theorem IsMProjection.mul_comm_clm {P Q : E →L[𝕜] E} (hP : IsMProjection E P)
    (hQ : IsMProjection E Q) : P * Q = Q * P :=
  _root_.IsMprojection.mul_comm_clm hP hQ

/-- Any two bounded linear $L$-projections on a normed space over `RCLike 𝕜` commute. -/
theorem IsLProjection.commute {P Q : E →L[𝕜] E} (hP : IsLProjection E P)
    (hQ : IsLProjection E Q) : Commute P Q :=
  _root_.IsLprojection.mul_comm hP hQ

/-- Explicit equality form `P * Q = Q * P` of `NormedSpace.IsLProjection.commute`. -/
theorem IsLProjection.mul_comm {P Q : E →L[𝕜] E} (hP : IsLProjection E P)
    (hQ : IsLProjection E Q) : P * Q = Q * P :=
  _root_.IsLprojection.mul_comm hP hQ

/-- Best-approximation inequality for an $L$-projection `P : E →L[𝕜] E`. -/
theorem IsLProjection.norm_sub_apply_le {P : E →L[𝕜] E} (hP : IsLProjection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) : ‖x - P x‖ ≤ ‖x - y‖ :=
  _root_.IsLprojection.norm_sub_apply_le hP x hy

/-- Strict best-approximation inequality for an $L$-projection `P : E →L[𝕜] E`. -/
theorem IsLProjection.norm_sub_apply_lt {P : E →L[𝕜] E} (hP : IsLProjection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) (hne : y ≠ P x) :
    ‖x - P x‖ < ‖x - y‖ :=
  _root_.IsLprojection.norm_sub_apply_lt hP x hy hne

/-- Best-approximation inequality for an $M$-projection `P : E →L[𝕜] E`. -/
theorem IsMProjection.norm_sub_apply_le {P : E →L[𝕜] E} (hP : IsMProjection E P) (x : E)
    {y : E} (hy : y ∈ LinearMap.range P.toLinearMap) : ‖x - P x‖ ≤ ‖x - y‖ :=
  _root_.IsMprojection.norm_sub_apply_le hP x hy

/-- Two bounded linear $L$-projections with the same range are equal. -/
theorem IsLProjection.eq_of_range_eq {P Q : E →L[𝕜] E} (hP : IsLProjection E P)
    (hQ : IsLProjection E Q) (hrange : LinearMap.range P.toLinearMap =
      LinearMap.range Q.toLinearMap) : P = Q :=
  _root_.IsLprojection.eq_of_range_eq hP hQ hrange

/-- Two bounded linear $M$-projections with the same range are equal. -/
theorem IsMProjection.eq_of_range_eq {P Q : E →L[𝕜] E} (hP : IsMProjection E P)
    (hQ : IsMProjection E Q) (hrange : LinearMap.range P.toLinearMap =
      LinearMap.range Q.toLinearMap) : P = Q :=
  _root_.IsMprojection.eq_of_range_eq hP hQ hrange

end CompatBoundedAndPrimalDual

section CompatRigidity

/-- Strict-convexity rigidity of $L$-projections (backward-compatible wrapper). -/
theorem IsLProjection.eq_zero_or_eq_one_of_strictConvexSpace {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [NormedSpace ℝ E]
    [StrictConvexSpace ℝ E] {P : E →L[𝕜] E} (hP : IsLProjection E P) : P = 0 ∨ P = 1 :=
  _root_.IsLprojection.eq_zero_or_eq_one_of_strictConvexSpace hP

/-- Dual strict-convexity rigidity of $M$-projections (backward-compatible wrapper). -/
theorem IsMProjection.eq_zero_or_eq_one_of_strictConvexSpace_strongDual {𝕜 E : Type*} [RCLike 𝕜]
    [NormedAddCommGroup E] [NormedSpace 𝕜 E] [StrictConvexSpace ℝ (StrongDual 𝕜 E)]
    {P : E →L[𝕜] E} (hP : IsMProjection E P) : P = 0 ∨ P = 1 :=
  _root_.IsMprojection.eq_zero_or_eq_one_of_strictConvexSpace_strongDual hP

/-- Hilbert-space rigidity of $M$-projections (backward-compatible wrapper). -/
theorem IsMProjection.eq_zero_or_eq_one_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
    {P : H →L[𝕜] H} (hP : IsMProjection H P) : P = 0 ∨ P = 1 :=
  _root_.IsMprojection.eq_zero_or_eq_one_of_innerProductSpace hP

/-- Inner-product-space rigidity of $L$-projections (backward-compatible wrapper). -/
theorem IsLProjection.eq_zero_or_eq_one_of_innerProductSpace {𝕜 H : Type*} [RCLike 𝕜]
    [NormedAddCommGroup H] [InnerProductSpace 𝕜 H]
    {P : H →L[𝕜] H} (hP : IsLProjection H P) : P = 0 ∨ P = 1 :=
  _root_.IsLprojection.eq_zero_or_eq_one_of_innerProductSpace hP

end CompatRigidity

end CompatibilityAliases

end NormedSpace
