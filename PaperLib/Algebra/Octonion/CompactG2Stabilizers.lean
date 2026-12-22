module

public import PaperLib.Algebra.Octonion.CompactG2
public import Mathlib.Algebra.Lie.OfAssociative
public import Mathlib.LinearAlgebra.UnitaryGroup

import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Stabilizers $\mathrm{Sp}(1) \simeq \mathrm{SU}(2) \subset \mathrm{SU}(3) \subset G_2$

Explicit stabilizer subgroups and derivation subalgebras of the compact exceptional group
$G_2 = \mathrm{Aut}(\mathbb{O})$ in `namespace DivisionOctonionReal`:

- The pair stabilizer $\mathrm{Stab}_{G_2}(u, v) \simeq \mathrm{Sp}(1)$ of an orthonormal imaginary
  pair, together with the Lie algebra of derivations vanishing on
  $\mathbb{H} = \langle 1, u, v, uv \rangle$ and its $\mathrm{Ad}$-equivariant isomorphism
  $\mathrm{Im}(\mathbb{H}) \simeq \mathrm{Der}_{\mathbb{H}}(\mathbb{O})$.
- The unit imaginary stabilizer $\mathrm{Stab}_{G_2}(n) \simeq \mathrm{SU}(3)$, constructed
  explicitly via the $\mathbb{C} \oplus \mathbb{C}^3$ splitting of $\mathbb{O}$.
- Exact compatibility of the block-diagonal inclusion
  $\mathrm{Sp}(1) \simeq \mathrm{SU}(2) \hookrightarrow \mathrm{SU}(3)$ with
  $\mathrm{Stab}_{G_2}(i, j) \le \mathrm{Stab}_{G_2}(i)$.

## Main declarations

- **Pair stabilizer & derivations (`namespace DivisionOctonionReal`)**: `stabPair`, `sp1ToStabPair`,
  `stabPairEquivOfTriple`, `sp1ToStabPairOfTriple`, `exists_sp1_mulEquiv_stabPair`, `imQuat`,
  `pairStabDer`, `imQuatToDer`, `imQuatToDer_lie`, `imQuatToDer_ad_equivariant`,
  `pairStabDerEquivOfTriple`, `imQuatToDerOfTriple`.
- **Unit stabilizer $\mathrm{SU}(3)$ & $\mathrm{SU}(2)$ (`namespace DivisionOctonionReal`)**:
  `stabUnit`, `stdPerp`, `octOfC1C3`, `stdPerpEquivC3`, `su3ToStabStdI`,
  `exists_su3_mulEquiv_stabUnit`, `su2BlockDiag`, `sp1ToSu2`,
  `mem_stabPair_iff_mem_range_su2BlockDiag`, `su3ToStabStdI_su2BlockDiag_sp1ToSu2`.

## References

* Sergey Grigorian, *The two-step spectral locus of the octonionic structure operator*,
  arXiv:2610.26613 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Quaternion InnerProductSpace Matrix

namespace DivisionOctonionReal

open TauCeti
open CayleyDickson TauCeti.DivisionOctonionReal

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Pair stabilizer $\mathrm{Stab}_{G_2}(u, v) \simeq \mathrm{Sp}(1)$ and derivations -/

section PairStabilizer

/-- The subgroup of $G_2 = \mathrm{RingAut}(\mathbb{O})$ fixing a pair `(u, v)`. -/
def stabPair (u v : DivisionOctonionReal) : Subgroup (RingAut DivisionOctonionReal) where
  carrier := {g | g u = u ∧ g v = v}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := fun {g h} ⟨hgu, hgv⟩ ⟨hhu, hhv⟩ ↦ ⟨by simp [hhu, hgu], by simp [hhv, hgv]⟩
  inv_mem' := fun {g} ⟨hgu, hgv⟩ ↦
    ⟨by simpa using congrArg g.symm hgu.symm, by simpa using congrArg g.symm hgv.symm⟩

/-- Membership criterion for `stabPair u v`. -/
@[simp, grind =] theorem mem_stabPair_iff {u v : DivisionOctonionReal}
    {g : RingAut DivisionOctonionReal} : g ∈ stabPair u v ↔ g u = u ∧ g v = v := by rfl

private def sp1Aut (q : unitary ℍ[ℝ]) : RingAut DivisionOctonionReal where
  toFun x := ⟨x.fst, q.val * x.snd⟩
  invFun x := ⟨x.fst, star q.val * x.snd⟩
  left_inv x := CayleyDickson.ext rfl (by simp [← mul_assoc])
  right_inv x := CayleyDickson.ext rfl (by simp [← mul_assoc])
  map_mul' x y := CayleyDickson.ext
    (by simp only [mul_fst, star_mul, ← mul_assoc]
        rw [mul_assoc (star y.snd) (star q.val) q.val, (Unitary.mem_iff.mp q.property).1, mul_one])
    (by simp [mul_add, mul_assoc])
  map_add' x y := CayleyDickson.ext rfl (by simp [mul_add])

private theorem stabPair_std_fst_zero (g : stabPair stdI stdJ) : (g.val stdL).fst = 0 := by
  have hinl : ∀ a : ℍ[ℝ], g.val (CayleyDickson.inl a) = CayleyDickson.inl a := fun a ↦ by
    have hK : g.val stdK = stdK := by rw [← stdI_mul_stdJ, map_mul, g.property.1, g.property.2]
    rw [inl_eq_sum]; simp only [map_add, map_smul_real, map_one, g.property.1, g.property.2, hK]
  have horth : ∀ a : ℍ[ℝ], ⟪CayleyDickson.inl a, g.val stdL⟫_ℝ = 0 := fun a ↦ by
    rw [← hinl a, map_inner, CayleyDickson.inner_def]; simp [stdL_def]
  have hre : (g.val stdL).fst.re = 0 := by rw [map_re]; simp [stdL_def]
  have hi := horth ⟨0, 1, 0, 0⟩; have hj := horth ⟨0, 0, 1, 0⟩; have hk := horth ⟨0, 0, 0, 1⟩
  simp [CayleyDickson.inner_def, Quaternion.inner_def] at hi hj hk
  ext <;> simp [hre, hi, hj, hk]

/-- Explicit group isomorphism `unitary ℍ[ℝ] ≃* stabPair stdI stdJ`, realizing
$\mathrm{Sp}(1) \simeq \mathrm{Stab}_{G_2}(i, j)$ via `⟨a, b⟩ ↦ ⟨a, q * b⟩`. -/
def sp1ToStabPair : unitary ℍ[ℝ] ≃* stabPair stdI stdJ where
  toFun q := ⟨sp1Aut q, by ext <;> simp [sp1Aut, stdI_def], by ext <;> simp [sp1Aut, stdJ_def]⟩
  invFun g := ⟨(g.val stdL).snd, by
    have hfst := stabPair_std_fst_zero g
    have hnm : Quaternion.normSq (g.val stdL).snd = 1 := by
      have h := map_normSq g.val stdL
      rw [CayleyDickson.normSq_def, hfst, map_zero, zero_add] at h
      simpa [CayleyDickson.normSq_def, stdL_def] using h
    rw [Unitary.mem_iff]
    exact ⟨by rw [Quaternion.star_mul_self, hnm]; simp,
      by rw [Quaternion.self_mul_star, hnm]; simp⟩⟩
  left_inv q := by ext : 1; simp [sp1Aut, stdL_def]
  right_inv g := by
    have hfst := stabPair_std_fst_zero g
    ext1; refine eq_of_map_stdTriple ?_ ?_ ?_
    · change sp1Aut _ stdI = g.val stdI; rw [g.property.1]; ext <;> simp [sp1Aut, stdI_def]
    · change sp1Aut _ stdJ = g.val stdJ; rw [g.property.2]; ext <;> simp [sp1Aut, stdJ_def]
    · change sp1Aut _ stdL = g.val stdL
      exact CayleyDickson.ext (by rw [hfst]; simp [sp1Aut, stdL_def]) (by simp [sp1Aut, stdL_def])
  map_mul' q₁ q₂ := by
    ext1; ext1 x; exact CayleyDickson.ext rfl (by simp [sp1Aut, mul_assoc])

/-- Pointwise evaluation of `sp1ToStabPair`. -/
@[simp, grind =] theorem sp1ToStabPair_apply (q : unitary ℍ[ℝ]) (x : DivisionOctonionReal) :
    (sp1ToStabPair q : RingAut DivisionOctonionReal) x = ⟨x.fst, q.val * x.snd⟩ := by rfl

/-- Evaluation of `sp1ToStabPair.symm`. -/
@[simp, grind =] theorem sp1ToStabPair_symm_apply (g : stabPair stdI stdJ) :
    (sp1ToStabPair.symm g).val = (g.val stdL).snd := by rfl

/-- Conjugation by `frameEquiv h` gives `stabPair stdI stdJ ≃* stabPair u v`. -/
noncomputable def stabPairEquivOfTriple {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : stabPair stdI stdJ ≃* stabPair u v where
  toFun g :=
    ⟨frameEquiv h * g.val * (frameEquiv h)⁻¹, ⟨by simp [g.property.1], by simp [g.property.2]⟩⟩
  invFun g :=
    ⟨(frameEquiv h)⁻¹ * g.val * frameEquiv h, ⟨by simp [g.property.1], by simp [g.property.2]⟩⟩
  left_inv g := by ext1; simp [mul_assoc]
  right_inv g := by ext1; simp [mul_assoc]
  map_mul' g₁ g₂ := by ext1; simp [mul_assoc]

/-- Explicit isomorphism `unitary ℍ[ℝ] ≃* stabPair u v` associated to a Cayley--Dickson triple. -/
noncomputable def sp1ToStabPairOfTriple {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : unitary ℍ[ℝ] ≃* stabPair u v :=
  sp1ToStabPair.trans (stabPairEquivOfTriple h)

/-- For any orthonormal imaginary pair `(u, v)`, `stabPair u v` is isomorphic to `unitary ℍ[ℝ]`. -/
theorem exists_sp1_mulEquiv_stabPair {u v : DivisionOctonionReal}
    (h : IsOrthonormalImagPair u v) : Nonempty (unitary ℍ[ℝ] ≃* stabPair u v) := by
  obtain ⟨l, ht⟩ := exists_cdTriple_of_orthonormal_pair h; exact ⟨sp1ToStabPairOfTriple ht⟩

/-- The `3`-dimensional real subspace of pure imaginary quaternions `{x : ℍ[ℝ] | x.re = 0}`. -/
def imQuat : Submodule ℝ ℍ[ℝ] where
  carrier := {x | x.re = 0}
  zero_mem' := rfl
  add_mem' := fun {x y} hx hy ↦ by change x.re = 0 at hx; change y.re = 0 at hy; simp [hx, hy]
  smul_mem' := fun r {x} hx ↦ by change x.re = 0 at hx; simp [hx]

/-- Membership criterion for `imQuat`. -/
@[simp, grind =] theorem mem_imQuat_iff {x : ℍ[ℝ]} : x ∈ imQuat ↔ x.re = 0 := by rfl

/-- The Lie subalgebra of real-linear derivations of `DivisionOctonionReal` vanishing on `u`
and `v`. -/
def pairStabDer (u v : DivisionOctonionReal) :
    LieSubalgebra ℝ (Module.End ℝ DivisionOctonionReal) where
  carrier := {D | (∀ x y, D (x * y) = D x * y + x * D y) ∧ D u = 0 ∧ D v = 0}
  zero_mem' := ⟨fun _ _ ↦ by simp, rfl, rfl⟩
  add_mem' := fun {D₁ D₂} ⟨h₁, hu₁, hv₁⟩ ⟨h₂, hu₂, hv₂⟩ ↦
    ⟨fun x y ↦ by simp only [LinearMap.add_apply, h₁, h₂, add_mul, mul_add]; abel,
     by simp [hu₁, hu₂], by simp [hv₁, hv₂]⟩
  smul_mem' := fun r {D} ⟨hD, hu, hv⟩ ↦
    ⟨fun x y ↦ by simp only [LinearMap.smul_apply, hD, smul_add, smul_mul_assoc, mul_smul_comm],
     by simp [hu], by simp [hv]⟩
  lie_mem' := fun {D₁ D₂} ⟨h₁, hu₁, hv₁⟩ ⟨h₂, hu₂, hv₂⟩ ↦
    ⟨fun x y ↦ by
      simp only [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
        h₁, h₂, map_add, sub_mul, mul_sub]; abel,
     by simp [LieRing.of_associative_ring_bracket, hu₁, hu₂],
     by simp [LieRing.of_associative_ring_bracket, hv₁, hv₂]⟩

/-- Membership criterion for `pairStabDer u v`. -/
@[simp, grind =] theorem mem_pairStabDer_iff {u v : DivisionOctonionReal}
    {D : Module.End ℝ DivisionOctonionReal} :
    D ∈ pairStabDer u v ↔ (∀ x y, D (x * y) = D x * y + x * D y) ∧ D u = 0 ∧ D v = 0 := by rfl

private def imQuatDerEnd (x : imQuat) : Module.End ℝ DivisionOctonionReal where
  toFun w := ⟨0, x.val * w.snd⟩
  map_add' w₁ w₂ := CayleyDickson.ext (by simp) (by simp [mul_add])
  map_smul' r w := CayleyDickson.ext (by simp) (by simp)

private theorem imQuatDerEnd_mem (x : imQuat) : imQuatDerEnd x ∈ pairStabDer stdI stdJ := by
  have hxre : x.val.re = 0 := x.property
  have hsx : star x.val = -x.val := by ext <;> simp [hxre]
  refine ⟨fun w₁ w₂ ↦ CayleyDickson.ext
      (by simp [imQuatDerEnd, star_mul, hsx, ← mul_assoc])
      (by simp [imQuatDerEnd, mul_add, mul_assoc, add_comm]),
    by ext <;> simp [imQuatDerEnd, stdI_def], by ext <;> simp [imQuatDerEnd, stdJ_def]⟩

/-- Explicit `ℝ`-linear isomorphism identifying pure imaginary quaternions `imQuat` with
`pairStabDer stdI stdJ` via `x ↦ (⟨a, b⟩ ↦ ⟨0, x * b⟩)`. -/
def imQuatToDer : ↥imQuat ≃ₗ[ℝ] ↥(pairStabDer stdI stdJ) where
  toFun x := ⟨imQuatDerEnd x, imQuatDerEnd_mem x⟩
  invFun D := ⟨(D.val stdL).snd, by
    have h1 : D.val 1 = 0 := by
      have h := D.property.1 1 1; simp only [mul_one, one_mul] at h
      simpa using (congrArg (· - D.val 1) h).symm
    have hsum := D.property.1 stdL stdL
    rw [show stdL * stdL = -1 by rw [stdL_def]; exact CayleyDickson.doublingUnit_mul_self,
      map_neg, h1, neg_zero] at hsum
    have hre := congrArg (fun w : DivisionOctonionReal ↦ w.fst.re) hsum
    have hfstL : stdL.fst = 0 := by simp [stdL_def]
    have hsndL : stdL.snd = 1 := by simp [stdL_def]
    simp only [zero_fst, add_fst, mul_fst, hfstL, hsndL, zero_mul, mul_zero, star_one, one_mul,
      zero_sub, Quaternion.re_zero, Quaternion.re_add, Quaternion.re_neg, Quaternion.re_star,
      mul_one] at hre
    rw [mem_imQuat_iff]; linarith⟩
  map_add' x y := by
    ext1; ext1 w; exact CayleyDickson.ext (by simp [imQuatDerEnd]) (by simp [imQuatDerEnd, add_mul])
  map_smul' r x := by
    ext1; ext1 w; exact CayleyDickson.ext (by simp [imQuatDerEnd]) (by simp [imQuatDerEnd])
  left_inv x := by ext1; simp [imQuatDerEnd, stdL_def]
  right_inv D := by
    have h1 : D.val 1 = 0 := by
      have h := D.property.1 1 1; simp only [mul_one, one_mul] at h
      simpa using (congrArg (· - D.val 1) h).symm
    have hK : D.val stdK = 0 := by
      rw [← stdI_mul_stdJ, D.property.1, D.property.2.1, D.property.2.2, zero_mul, mul_zero,
        add_zero]
    have hinl : ∀ a : ℍ[ℝ], D.val (CayleyDickson.inl a) = 0 := fun a ↦ by
      rw [inl_eq_sum]; simp [h1, D.property.2.1, D.property.2.2, hK]
    have hfst : (D.val stdL).fst = 0 := by
      have hcomm : ∀ a : ℍ[ℝ], (D.val stdL).fst * a = star a * (D.val stdL).fst := fun a ↦ by
        have heq : stdL * CayleyDickson.inl a = CayleyDickson.inl (star a) * stdL := by
          ext <;> simp [stdL_def]
        have hD := congrArg D.val heq
        rw [D.property.1, D.property.1, hinl a, hinl (star a), mul_zero, zero_mul, add_zero,
          zero_add] at hD
        simpa [stdL_def] using congrArg CayleyDickson.fst hD
      have hi := hcomm ⟨0, 1, 0, 0⟩; have hj := hcomm ⟨0, 0, 1, 0⟩; have hk := hcomm ⟨0, 0, 0, 1⟩
      have h0 := congrArg (fun q : ℍ[ℝ] ↦ q.re) hi
      have h1' := congrArg (fun q : ℍ[ℝ] ↦ q.imI) hi
      have h2 := congrArg (fun q : ℍ[ℝ] ↦ q.re) hj
      have h3 := congrArg (fun q : ℍ[ℝ] ↦ q.re) hk
      simp at h0 h1' h2 h3; ext <;> simp <;> linarith
    ext1; ext1 w
    have hw : w = CayleyDickson.inl w.fst + CayleyDickson.inl w.snd * stdL := by
      rw [stdL_def]; exact CayleyDickson.decomp_inl_doublingUnit w
    have hDw : D.val w = CayleyDickson.inl w.snd * D.val stdL := by
      conv_lhs => rw [hw]
      rw [map_add, D.property.1, hinl w.fst, hinl w.snd, zero_add, zero_mul, zero_add]
    change imQuatDerEnd ⟨(D.val stdL).snd, _⟩ w = D.val w
    rw [hDw]
    exact CayleyDickson.ext (by simp [imQuatDerEnd, hfst]) (by simp [imQuatDerEnd])

/-- Pointwise evaluation of `imQuatToDer`. -/
@[simp, grind =] theorem imQuatToDer_apply (x : imQuat) (w : DivisionOctonionReal) :
    (imQuatToDer x : Module.End ℝ DivisionOctonionReal) w = ⟨0, x.val * w.snd⟩ := by rfl

/-- Evaluation of `imQuatToDer.symm`. -/
@[simp, grind =] theorem imQuatToDer_symm_apply (D : pairStabDer stdI stdJ) :
    (imQuatToDer.symm D).val = (D.val stdL).snd := by rfl

/-- `imQuatToDer` intertwines quaternion commutators with the Lie bracket of derivations. -/
theorem imQuatToDer_lie (x y : imQuat) :
    ⁅imQuatToDer x, imQuatToDer y⁆ =
      imQuatToDer ⟨x.val * y.val - y.val * x.val, by simp [mul_comm]⟩ := by
  ext1; ext1 w
  exact CayleyDickson.ext (by simp [LieRing.of_associative_ring_bracket])
    (by simp [LieRing.of_associative_ring_bracket, sub_mul, mul_assoc])

/-- Adjoint equivariance of `imQuatToDer`: conjugating `imQuatToDer x` by `sp1ToStabPair g`
corresponds to quaternion conjugation `g * x * star g`. -/
theorem imQuatToDer_ad_equivariant (g : unitary ℍ[ℝ]) (x : imQuat) :
    (toLinearIsometryEquiv (sp1ToStabPair g : RingAut DivisionOctonionReal)).toLinearEquiv.conj
        (imQuatToDer x : Module.End ℝ DivisionOctonionReal) =
      (imQuatToDer ⟨g.val * x.val * star g.val, by
        have hxre : x.val.re = 0 := x.property
        rw [mem_imQuat_iff]; simp [hxre]; ring⟩ : Module.End ℝ DivisionOctonionReal) := by
  ext1 w
  refine CayleyDickson.ext (by simp [LinearEquiv.conj_apply]) ?_
  simp only [LinearEquiv.conj_apply, LinearMap.coe_comp, LinearEquiv.coe_toLinearMap,
    Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv, toLinearIsometryEquiv_apply,
    toLinearIsometryEquiv_toLinearEquiv_symm, imQuatToDer_apply, sp1ToStabPair_apply]
  have hinv : ((sp1ToStabPair g : RingAut DivisionOctonionReal).symm w).snd =
      star g.val * w.snd := by rfl
  rw [hinv, mul_assoc, mul_assoc]

/-- Conjugation by `frameEquiv h` yields a Lie algebra isomorphism
`pairStabDer stdI stdJ ≃ₗ⁅ℝ⁆ pairStabDer u v` for any Cayley--Dickson triple `(u, v, l)`. -/
noncomputable def pairStabDerEquivOfTriple {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) :
    ↥(pairStabDer stdI stdJ) ≃ₗ⁅ℝ⁆ ↥(pairStabDer u v) where
  toFun D := ⟨(toLinearIsometryEquiv (frameEquiv h)).toLinearEquiv.lieConj D.val,
    ⟨fun x y ↦ by
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearIsometryEquiv.coe_toLinearEquiv,
        toLinearIsometryEquiv_apply, toLinearIsometryEquiv_toLinearEquiv_symm, map_mul,
        D.property.1, map_add, (frameEquiv h).apply_symm_apply],
     by simp [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, D.property.2.1],
     by simp [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, D.property.2.2]⟩⟩
  invFun D := ⟨(toLinearIsometryEquiv (frameEquiv h)).toLinearEquiv.symm.lieConj D.val,
    ⟨fun x y ↦ by
      simp only [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, LinearMap.coe_comp,
        LinearEquiv.coe_toLinearMap, Function.comp_apply, LinearEquiv.symm_symm,
        LinearIsometryEquiv.coe_toLinearEquiv, toLinearIsometryEquiv_apply,
        toLinearIsometryEquiv_toLinearEquiv_symm, map_mul, D.property.1, map_add,
        (frameEquiv h).symm_apply_apply],
     by simp [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, D.property.2.1],
     by simp [LinearEquiv.lieConj_apply, LinearEquiv.conj_apply, D.property.2.2]⟩⟩
  left_inv D := by ext1; simp [LinearEquiv.lieConj_apply]
  right_inv D := by ext1; simp [LinearEquiv.lieConj_apply]
  map_add' D₁ D₂ := by ext1; simp [map_add]
  map_smul' r D := by ext1; simp [map_smul]
  map_lie' {D₁ D₂} := by
    ext1
    exact (toLinearIsometryEquiv (frameEquiv h)).toLinearEquiv.lieConj.map_lie D₁.val D₂.val

/-- Linear isomorphism `imQuat ≃ₗ[ℝ] pairStabDer u v` associated to a Cayley--Dickson triple. -/
noncomputable def imQuatToDerOfTriple {u v l : DivisionOctonionReal}
    (h : IsCayleyDicksonTriple u v l) : ↥imQuat ≃ₗ[ℝ] ↥(pairStabDer u v) :=
  imQuatToDer.trans (pairStabDerEquivOfTriple h).toLinearEquiv

end PairStabilizer

/-! ### 2. Unit stabilizer $\mathrm{Stab}_{G_2}(u) \simeq \mathrm{SU}(3)$ and $\mathrm{SU}(2)$ -/

section SU3Stabilizer

/-- The subgroup of $G_2 = \mathrm{RingAut}(\mathbb{O})$ fixing an octonion `n`. -/
def stabUnit (n : DivisionOctonionReal) : Subgroup (RingAut DivisionOctonionReal) where
  carrier := {g | g n = n}
  one_mem' := rfl
  mul_mem' := fun {g h} hg hh ↦ by
    change g n = n at hg; change h n = n at hh; change g (h n) = n; rw [hh, hg]
  inv_mem' := fun {g} hg ↦ by
    change g n = n at hg; change g.symm n = n; simpa using congrArg g.symm hg.symm

/-- Membership criterion for `stabUnit n`. -/
@[simp, grind =] theorem mem_stabUnit_iff {n : DivisionOctonionReal}
    {g : RingAut DivisionOctonionReal} : g ∈ stabUnit n ↔ g n = n := by rfl

/-- Fixing `(u, v)` is stronger than fixing `u`: `stabPair u v ≤ stabUnit u`. -/
theorem stabPair_le_stabUnit_left (u v : DivisionOctonionReal) :
    stabPair u v ≤ stabUnit u := fun _ h ↦ h.1

/-- Fixing `(u, v)` is stronger than fixing `v`: `stabPair u v ≤ stabUnit v`. -/
theorem stabPair_le_stabUnit_right (u v : DivisionOctonionReal) :
    stabPair u v ≤ stabUnit v := fun _ h ↦ h.2

/-- The 6-dimensional real subspace of imaginary octonions orthogonal to `stdI`. -/
def stdPerp : Submodule ℝ DivisionOctonionReal where
  carrier := {x | x ∈ CayleyDickson.imaginary ℝ ∧ ⟪x, stdI⟫_ℝ = 0}
  zero_mem' := ⟨zero_mem _, inner_zero_left _⟩
  add_mem' := fun {x y} ⟨hx, hxi⟩ ⟨hy, hyi⟩ ↦
    ⟨add_mem hx hy, by rw [inner_add_left, hxi, hyi, add_zero]⟩
  smul_mem' := fun r {x} ⟨hx, hxi⟩ ↦
    ⟨Submodule.smul_mem _ r hx, by rw [real_inner_smul_left, hxi, mul_zero]⟩

/-- Membership criterion for `stdPerp`. -/
@[simp, grind =] theorem mem_stdPerp_iff {x : DivisionOctonionReal} :
    x ∈ stdPerp ↔ x ∈ CayleyDickson.imaginary ℝ ∧ ⟪x, stdI⟫_ℝ = 0 := by rfl

/-- Coordinate characterization of `stdPerp`: `x.fst.re = 0 ∧ x.fst.imI = 0`. -/
theorem mem_stdPerp_iff_coords {x : DivisionOctonionReal} :
    x ∈ stdPerp ↔ x.fst.re = 0 ∧ x.fst.imI = 0 := by
  rw [mem_stdPerp_iff, CayleyDickson.mem_imaginary_iff_re, CayleyDickson.real_inner_eq_re_mul_star]
  simp [stdI_def]

/-- Automorphisms fixing `stdI` preserve `stdPerp`. -/
theorem map_stdPerp_of_mem_stabUnit {g : RingAut DivisionOctonionReal}
    (hg : g ∈ stabUnit stdI) {x : DivisionOctonionReal} (hx : x ∈ stdPerp) : g x ∈ stdPerp := by
  have hg' : g stdI = stdI := hg
  exact ⟨(map_imaginary g x).mp hx.1, by rw [← hg', map_inner, hx.2]⟩

private def octC1 (x : DivisionOctonionReal) : ℂ := ⟨x.fst.re, x.fst.imI⟩

private def octC3 (x : DivisionOctonionReal) : Fin 3 → ℂ :=
  ![⟨x.fst.imJ, x.fst.imK⟩, ⟨x.snd.re, x.snd.imI⟩, ⟨x.snd.imK, x.snd.imJ⟩]

/-- Decomposition map `ℂ × (Fin 3 → ℂ) → DivisionOctonionReal` aligned with `stdI` and
`stdPerpEquivC3`. -/
def octOfC1C3 (α : ℂ) (z : Fin 3 → ℂ) : DivisionOctonionReal :=
  ⟨⟨α.re, α.im, (z 0).re, (z 0).im⟩, ⟨(z 1).re, (z 1).im, (z 2).im, (z 2).re⟩⟩

/-- Definitional unfolding of `octOfC1C3`. -/
theorem octOfC1C3_def (α : ℂ) (z : Fin 3 → ℂ) :
    octOfC1C3 α z =
      ⟨⟨α.re, α.im, (z 0).re, (z 0).im⟩, ⟨(z 1).re, (z 1).im, (z 2).im, (z 2).re⟩⟩ := by rfl

private theorem octC1_octOfC1C3 (α : ℂ) (z : Fin 3 → ℂ) : octC1 (octOfC1C3 α z) = α := by
  apply Complex.ext <;> rfl

private theorem octC3_octOfC1C3 (α : ℂ) (z : Fin 3 → ℂ) : octC3 (octOfC1C3 α z) = z := by
  ext i; fin_cases i <;> rfl

private theorem octOfC1C3_decomp (x : DivisionOctonionReal) :
    octOfC1C3 (octC1 x) (octC3 x) = x := by ext <;> rfl

/-- Explicit `ℝ`-linear isomorphism `stdPerp ≃ₗ[ℝ] (Fin 3 → ℂ)` identifying the complex structure
`J_{stdI}(x) = cross stdI x` with scalar multiplication by `Complex.I`, sending the
`ℂ`-basis `(stdJ, stdL, stdK * stdL)` to the standard basis of `ℂ³`. -/
def stdPerpEquivC3 : ↥stdPerp ≃ₗ[ℝ] (Fin 3 → ℂ) where
  toFun x := octC3 x.val
  invFun z := ⟨octOfC1C3 0 z, mem_stdPerp_iff_coords.mpr ⟨rfl, rfl⟩⟩
  left_inv x := by
    obtain ⟨hre, him⟩ := mem_stdPerp_iff_coords.mp x.property
    ext1; ext <;> simp [octOfC1C3_def, octC3, hre, him]
  right_inv z := octC3_octOfC1C3 0 z
  map_add' x y := by ext i; fin_cases i <;> (apply Complex.ext <;> simp [octC3])
  map_smul' r x := by ext i; fin_cases i <;> (apply Complex.ext <;> simp [octC3])

/-- Pointwise formula for `stdPerpEquivC3`. -/
@[grind =] theorem stdPerpEquivC3_apply (x : stdPerp) :
    stdPerpEquivC3 x =
      ![⟨x.val.fst.imJ, x.val.fst.imK⟩, ⟨x.val.snd.re, x.val.snd.imI⟩,
        ⟨x.val.snd.imK, x.val.snd.imJ⟩] :=
  by rfl

/-- Pointwise formula for `stdPerpEquivC3.symm`. -/
@[simp, grind =] theorem stdPerpEquivC3_symm_apply (z : Fin 3 → ℂ) :
    (stdPerpEquivC3.symm z).val = octOfC1C3 0 z := by rfl

/-- `stdJ` maps to `![1, 0, 0]` under `stdPerpEquivC3`. -/
@[simp, grind =] theorem stdPerpEquivC3_stdJ :
    stdPerpEquivC3 ⟨stdJ, mem_stdPerp_iff_coords.mpr (by simp [stdJ_def])⟩ = ![1, 0, 0] := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [stdPerpEquivC3_apply, stdJ_def])

/-- `stdL` maps to `![0, 1, 0]` under `stdPerpEquivC3`. -/
@[simp, grind =] theorem stdPerpEquivC3_stdL :
    stdPerpEquivC3 ⟨stdL, mem_stdPerp_iff_coords.mpr (by simp [stdL_def])⟩ = ![0, 1, 0] := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [stdPerpEquivC3_apply, stdL_def])

/-- `stdK * stdL` maps to `![0, 0, 1]` under `stdPerpEquivC3`. -/
@[grind =] theorem stdPerpEquivC3_stdK_mul_stdL :
    stdPerpEquivC3 ⟨stdK * stdL, mem_stdPerp_iff_coords.mpr (by simp)⟩ = ![0, 0, 1] := by
  ext i; fin_cases i <;> (apply Complex.ext <;> simp [stdPerpEquivC3_apply])

/-- `stdPerp` is preserved by `cross stdI`. -/
theorem cross_stdI_mem_stdPerp {x : DivisionOctonionReal} (hx : x ∈ stdPerp) :
    CayleyDickson.cross stdI x ∈ stdPerp := by
  obtain ⟨hre, him⟩ := mem_stdPerp_iff_coords.mp hx
  rw [mem_stdPerp_iff_coords, CayleyDickson.cross_apply]; simp [stdI_def, hre, him]

/-- `stdPerpEquivC3` intertwines `x ↦ cross stdI x` with `Complex.I • ·` on `Fin 3 → ℂ`. -/
@[simp, grind =] theorem stdPerpEquivC3_cross_stdI (x : stdPerp) :
    stdPerpEquivC3 ⟨CayleyDickson.cross stdI x.val, cross_stdI_mem_stdPerp x.property⟩ =
      Complex.I • stdPerpEquivC3 x := by
  obtain ⟨hre, him⟩ := mem_stdPerp_iff_coords.mp x.property
  ext i; fin_cases i <;> (apply Complex.ext <;>
    simp [stdPerpEquivC3_apply, CayleyDickson.cross_apply, stdI_def, hre, him, invOf_eq_inv] <;>
    ring)

/-- `stdPerpEquivC3` preserves the real part of the standard Hermitian inner product on `ℂ³`. -/
theorem stdPerpEquivC3_inner (x y : stdPerp) :
    ⟪x.val, y.val⟫_ℝ = ∑ k : Fin 3, (stdPerpEquivC3 x k * star (stdPerpEquivC3 y k)).re := by
  obtain ⟨hxre, hxim⟩ := mem_stdPerp_iff_coords.mp x.property
  obtain ⟨hyre, hyim⟩ := mem_stdPerp_iff_coords.mp y.property
  rw [CayleyDickson.inner_def, Quaternion.inner_def, Quaternion.inner_def, Fin.sum_univ_three]
  simp [stdPerpEquivC3_apply, hxre, hxim, hyre, hyim]; ring

/-- `stdPerpEquivC3` preserves the Euclidean norm squared. -/
theorem stdPerpEquivC3_norm_sq (x : stdPerp) :
    ‖x.val‖ ^ 2 = ∑ k : Fin 3, ‖stdPerpEquivC3 x k‖ ^ 2 := by
  obtain ⟨hxre, hxim⟩ := mem_stdPerp_iff_coords.mp x.property
  rw [DivisionOctonionReal.norm_sq_eq_sum, Fin.sum_univ_three]
  simp [stdPerpEquivC3_apply, Complex.sq_norm, Complex.normSq_apply, hxre, hxim]; ring

private def cCross (u v : Fin 3 → ℂ) : Fin 3 → ℂ :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

private theorem dotProduct_cCross (t u v : Fin 3 → ℂ) :
    t ⬝ᵥ cCross u v = Matrix.det (Matrix.of ![t, u, v]) := by
  simp only [dotProduct, cCross, Fin.sum_univ_three, Matrix.det_fin_three, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]; ring

private theorem octOfC1C3_eq_add (α : ℂ) (z : Fin 3 → ℂ) :
    octOfC1C3 α z = α.re • (1 : DivisionOctonionReal) + α.im • stdI + (stdPerpEquivC3.symm z).val :=
  by ext <;> simp [octOfC1C3_def, stdI_def]

private theorem octOfC1C3_mul (α β : ℂ) (z w : Fin 3 → ℂ) :
    octOfC1C3 α z * octOfC1C3 β w =
      octOfC1C3 (α * β - ∑ k : Fin 3, z k * star (w k))
        (α • w + star β • z + Complex.I • cCross (star z) (star w)) := by
  ext <;> simp only [octOfC1C3_def, cCross, Fin.sum_univ_three, mul_fst, mul_snd,
    Quaternion.re_mul, Quaternion.imI_mul, Quaternion.imJ_mul, Quaternion.imK_mul,
    Quaternion.re_sub, Quaternion.imI_sub, Quaternion.imJ_sub, Quaternion.imK_sub,
    Quaternion.re_add, Quaternion.imI_add, Quaternion.imJ_add, Quaternion.imK_add,
    Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star, Quaternion.imK_star,
    Pi.add_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.star_def, Complex.conj_re, Complex.conj_im, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val, Fin.isValue] <;> ring

private theorem mulVec_single (A : Matrix (Fin 3) (Fin 3) ℂ) (j : Fin 3) :
    A *ᵥ Pi.single j 1 = fun i ↦ A i j := by
  ext i; simp [Matrix.mulVec, dotProduct, Pi.single_apply]

private theorem cCross_map_su3 (A : Matrix.specialUnitaryGroup (Fin 3) ℂ) (z w : Fin 3 → ℂ) :
    cCross (star (A.val *ᵥ z)) (star (A.val *ᵥ w)) = A.val *ᵥ cCross (star z) (star w) := by
  have hunitR : A.val * A.valᴴ = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
  have hdet : A.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
  let B : Matrix (Fin 3) (Fin 3) ℂ := (starRingEnd ℂ).mapMatrix A.val
  have hBmul : ∀ v : Fin 3 → ℂ, star (A.val *ᵥ v) = B *ᵥ star v := fun v ↦ by
    ext i; simp [B, Matrix.mulVec, dotProduct]
  have hBdet : B.det = 1 := by
    have h := RingHom.map_det (starRingEnd ℂ) A.val; rw [hdet, map_one] at h; exact h.symm
  have hdot : ∀ t : Fin 3 → ℂ,
      t ⬝ᵥ (A.valᴴ *ᵥ cCross (B *ᵥ star z) (B *ᵥ star w)) = t ⬝ᵥ cCross (star z) (star w) := by
    intro t
    have hM : Matrix.of ![B *ᵥ t, B *ᵥ star z, B *ᵥ star w] =
        Matrix.of ![t, star z, star w] * Bᵀ := by
      ext i j; fin_cases i <;>
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_three] <;> ring
    calc t ⬝ᵥ (A.valᴴ *ᵥ cCross (B *ᵥ star z) (B *ᵥ star w))
        = (B *ᵥ t) ⬝ᵥ cCross (B *ᵥ star z) (B *ᵥ star w) := by
            rw [show A.valᴴ = Bᵀ from rfl, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      _ = Matrix.det (Matrix.of ![B *ᵥ t, B *ᵥ star z, B *ᵥ star w]) := dotProduct_cCross _ _ _
      _ = Matrix.det (Matrix.of ![t, star z, star w]) * B.det := by
            rw [hM, Matrix.det_mul, Matrix.det_transpose]
      _ = t ⬝ᵥ cCross (star z) (star w) := by rw [hBdet, mul_one, dotProduct_cCross]
  have hAh : A.valᴴ *ᵥ cCross (B *ᵥ star z) (B *ᵥ star w) = cCross (star z) (star w) := by
    ext i; simpa [dotProduct, Pi.single_apply] using hdot (Pi.single i 1)
  rw [hBmul z, hBmul w]
  calc cCross (B *ᵥ star z) (B *ᵥ star w)
      = (A.val * A.valᴴ) *ᵥ cCross (B *ᵥ star z) (B *ᵥ star w) := by
          rw [hunitR, Matrix.one_mulVec]
    _ = A.val *ᵥ cCross (star z) (star w) := by rw [← Matrix.mulVec_mulVec, hAh]

private theorem hermitian_mulVec_su3 (A : Matrix.specialUnitaryGroup (Fin 3) ℂ) (z w : Fin 3 → ℂ) :
    ∑ k : Fin 3, (A.val *ᵥ z) k * star ((A.val *ᵥ w) k) = ∑ k : Fin 3, z k * star (w k) := by
  have hunit : A.valᴴ * A.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
  have hstar : star (A.val *ᵥ w) = star w ᵥ* A.valᴴ := by
    ext j; simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hdot : star (A.val *ᵥ w) ⬝ᵥ (A.val *ᵥ z) = star w ⬝ᵥ z := by
    rw [hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, hunit, Matrix.vecMul_one]
  simpa only [dotProduct, Pi.star_apply, mul_comm] using hdot

private def su3Aut (A : Matrix.specialUnitaryGroup (Fin 3) ℂ) : RingAut DivisionOctonionReal where
  toFun x := octOfC1C3 (octC1 x) (A.val *ᵥ octC3 x)
  invFun x := octOfC1C3 (octC1 x) (A.valᴴ *ᵥ octC3 x)
  left_inv x := by
    have hunit : A.valᴴ * A.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
    change octOfC1C3 (octC1 (octOfC1C3 _ _)) (A.valᴴ *ᵥ octC3 (octOfC1C3 _ _)) = x
    rw [octC1_octOfC1C3, octC3_octOfC1C3, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec,
      octOfC1C3_decomp]
  right_inv x := by
    have hunit : A.val * A.valᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
    change octOfC1C3 (octC1 (octOfC1C3 _ _)) (A.val *ᵥ octC3 (octOfC1C3 _ _)) = x
    rw [octC1_octOfC1C3, octC3_octOfC1C3, Matrix.mulVec_mulVec, hunit, Matrix.one_mulVec,
      octOfC1C3_decomp]
  map_mul' x y := by
    have hxy : x * y = octOfC1C3 (octC1 x * octC1 y - ∑ k : Fin 3, octC3 x k * star (octC3 y k))
        (octC1 x • octC3 y + star (octC1 y) • octC3 x +
          Complex.I • cCross (star (octC3 x)) (star (octC3 y))) := by
      conv_lhs => rw [← octOfC1C3_decomp x, ← octOfC1C3_decomp y]
      exact octOfC1C3_mul _ _ _ _
    change octOfC1C3 (octC1 (x * y)) (A.val *ᵥ octC3 (x * y)) =
      octOfC1C3 (octC1 x) (A.val *ᵥ octC3 x) * octOfC1C3 (octC1 y) (A.val *ᵥ octC3 y)
    rw [hxy, octC1_octOfC1C3, octC3_octOfC1C3, octOfC1C3_mul, hermitian_mulVec_su3 A,
      cCross_map_su3 A, Matrix.mulVec_add, Matrix.mulVec_add, Matrix.mulVec_smul,
      Matrix.mulVec_smul, Matrix.mulVec_smul]
  map_add' x y := by
    have h1 : octC1 (x + y) = octC1 x + octC1 y := by apply Complex.ext <;> rfl
    have h3 : octC3 (x + y) = octC3 x + octC3 y := by
      ext i; fin_cases i <;> (apply Complex.ext <;> simp [octC3])
    change octOfC1C3 (octC1 (x + y)) (A.val *ᵥ octC3 (x + y)) =
      octOfC1C3 (octC1 x) (A.val *ᵥ octC3 x) + octOfC1C3 (octC1 y) (A.val *ᵥ octC3 y)
    rw [h1, h3, Matrix.mulVec_add]; ext <;> simp [octOfC1C3_def]

private theorem su3Aut_apply_octOfC1C3 (A : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (α : ℂ) (z : Fin 3 → ℂ) : su3Aut A (octOfC1C3 α z) = octOfC1C3 α (A.val *ᵥ z) := by
  change octOfC1C3 (octC1 (octOfC1C3 α z)) (A.val *ᵥ octC3 (octOfC1C3 α z)) = _
  rw [octC1_octOfC1C3, octC3_octOfC1C3]

private noncomputable def stabStdIMatrix (g : stabUnit stdI) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of fun i j ↦
    stdPerpEquivC3 ⟨g.val (stdPerpEquivC3.symm (Pi.single j 1)).val,
      map_stdPerp_of_mem_stabUnit g.property (stdPerpEquivC3.symm (Pi.single j 1)).property⟩ i

private theorem stabStdIMatrix_mulVec (g : stabUnit stdI) (x : stdPerp) :
    stabStdIMatrix g *ᵥ stdPerpEquivC3 x =
      stdPerpEquivC3 ⟨g.val x.val, map_stdPerp_of_mem_stabUnit g.property x.property⟩ := by
  let L : (Fin 3 → ℂ) → (Fin 3 → ℂ) := fun z ↦
    stdPerpEquivC3 ⟨g.val (stdPerpEquivC3.symm z).val,
      map_stdPerp_of_mem_stabUnit g.property (stdPerpEquivC3.symm z).property⟩
  have hL_add : ∀ z₁ z₂, L (z₁ + z₂) = L z₁ + L z₂ := fun z₁ z₂ ↦ by
    have h2 : g.val (stdPerpEquivC3.symm (z₁ + z₂)).val =
        g.val (stdPerpEquivC3.symm z₁).val + g.val (stdPerpEquivC3.symm z₂).val := by
      rw [map_add, Submodule.coe_add, map_add]
    simpa only [L, ← map_add] using congrArg stdPerpEquivC3 (Subtype.ext h2)
  have hL_rsmul : ∀ (r : ℝ) (z : Fin 3 → ℂ), L (r • z) = r • L z := fun r z ↦ by
    have h1 : g.val (stdPerpEquivC3.symm (r • z)).val = r • g.val (stdPerpEquivC3.symm z).val := by
      rw [map_smul, SetLike.val_smul, map_smul_real]
    simpa only [L, ← map_smul] using congrArg stdPerpEquivC3 (Subtype.ext h1)
  have hL_I : ∀ z : Fin 3 → ℂ, L (Complex.I • z) = Complex.I • L z := fun z ↦ by
    let y : stdPerp := stdPerpEquivC3.symm z
    have hIz : stdPerpEquivC3.symm (Complex.I • z) =
        ⟨CayleyDickson.cross stdI y.val, cross_stdI_mem_stdPerp y.property⟩ := by
      apply stdPerpEquivC3.injective
      rw [stdPerpEquivC3.apply_symm_apply, stdPerpEquivC3_cross_stdI,
        stdPerpEquivC3.apply_symm_apply]
    have hg : g.val stdI = stdI := g.property
    have hLHS : L (Complex.I • z) =
        stdPerpEquivC3 ⟨CayleyDickson.cross stdI (g.val y.val),
          cross_stdI_mem_stdPerp (map_stdPerp_of_mem_stabUnit g.property y.property)⟩ := by
      refine congrArg stdPerpEquivC3 (Subtype.ext ?_)
      change g.val (stdPerpEquivC3.symm (Complex.I • z)).val =
        CayleyDickson.cross stdI (g.val y.val)
      rw [hIz, map_cross, hg]
    rw [hLHS, stdPerpEquivC3_cross_stdI ⟨g.val y.val,
      map_stdPerp_of_mem_stabUnit g.property y.property⟩]
  have hL_csmul : ∀ (c : ℂ) (z : Fin 3 → ℂ), L (c • z) = c • L z := fun c z ↦ by
    have split : ∀ v : Fin 3 → ℂ, c • v = c.re • v + c.im • (Complex.I • v) := fun v ↦ by
      ext i; simp only [Pi.smul_apply, Pi.add_apply, Complex.real_smul, smul_eq_mul]
      apply Complex.ext
      · simp [sub_eq_add_neg]
      · simp
    rw [split z, hL_add, hL_rsmul, hL_rsmul, hL_I, ← split]
  have hL_sum : ∀ z : Fin 3 → ℂ, L z = ∑ j : Fin 3, z j • L (Pi.single j 1) := fun z ↦ by
    have hz : z = ∑ j : Fin 3, z j • Pi.single j (1 : ℂ) := by
      ext i; simp [Finset.sum_apply, Pi.single_apply]
    conv_lhs => rw [hz]
    rw [Fin.sum_univ_three, hL_add, hL_add, hL_csmul, hL_csmul, hL_csmul, Fin.sum_univ_three]
  have hLx : L (stdPerpEquivC3 x) =
      stdPerpEquivC3 ⟨g.val x.val, map_stdPerp_of_mem_stabUnit g.property x.property⟩ := by
    simp only [L, stdPerpEquivC3.symm_apply_apply]
  rw [← hLx, hL_sum (stdPerpEquivC3 x)]
  ext i
  simp only [L, stabStdIMatrix, Matrix.mulVec, dotProduct, Matrix.of_apply, Finset.sum_apply,
    Pi.smul_apply, smul_eq_mul, mul_comm]

private theorem stabStdIMatrix_mem_su3 (g : stabUnit stdI) :
    stabStdIMatrix g ∈ Matrix.specialUnitaryGroup (Fin 3) ℂ := by
  let A := stabStdIMatrix g
  have hact : ∀ α z, g.val (octOfC1C3 α z) = octOfC1C3 α (A *ᵥ z) := fun α z ↦ by
    have hg : g.val stdI = stdI := g.property
    rw [octOfC1C3_eq_add, octOfC1C3_eq_add, map_add, map_add, map_smul_one, map_smul_real, hg]
    congr 1
    have hmul := stabStdIMatrix_mulVec g (stdPerpEquivC3.symm z)
    rw [stdPerpEquivC3.apply_symm_apply] at hmul
    have hsym := congrArg (fun v ↦ (stdPerpEquivC3.symm v).val) hmul
    rw [stdPerpEquivC3.symm_apply_apply] at hsym; exact hsym.symm
  have hprod : ∀ z w : Fin 3 → ℂ,
      (∑ k : Fin 3, (A *ᵥ z) k * star ((A *ᵥ w) k) = ∑ k : Fin 3, z k * star (w k)) ∧
      cCross (star (A *ᵥ z)) (star (A *ᵥ w)) = A *ᵥ cCross (star z) (star w) := fun z w ↦ by
    have hm := map_mul g.val (octOfC1C3 0 z) (octOfC1C3 0 w)
    rw [hact, hact, octOfC1C3_mul, octOfC1C3_mul, hact] at hm
    simp only [zero_mul, zero_sub, zero_smul, star_zero, zero_add] at hm
    have h1 : -(∑ k : Fin 3, z k * star (w k)) =
        -(∑ k : Fin 3, (A *ᵥ z) k * star ((A *ᵥ w) k)) := by
      simpa [octC1_octOfC1C3] using congrArg octC1 hm
    have h2 : A *ᵥ (Complex.I • cCross (star z) (star w)) =
        Complex.I • cCross (star (A *ᵥ z)) (star (A *ᵥ w)) := by
      simpa [octC3_octOfC1C3] using congrArg octC3 hm
    rw [Matrix.mulVec_smul] at h2
    have h2' : A *ᵥ cCross (star z) (star w) = cCross (star (A *ᵥ z)) (star (A *ᵥ w)) := by
      simpa [smul_smul] using congrArg ((-Complex.I) • ·) h2
    exact ⟨(neg_inj.mp h1).symm, h2'.symm⟩
  have hunit : Aᴴ * A = 1 := by
    ext i j
    have h := (hprod (Pi.single j 1) (Pi.single i 1)).1
    have hrhs : ∑ k : Fin 3, (Pi.single j (1 : ℂ)) k * star ((Pi.single i (1 : ℂ)) k) =
        (1 : Matrix (Fin 3) (Fin 3) ℂ) i j := by simp [Matrix.one_apply, Pi.single_apply]
    rw [mulVec_single, mulVec_single, hrhs] at h
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, mul_comm] using h
  rw [Matrix.mem_specialUnitaryGroup_iff]
  refine ⟨Matrix.mem_unitaryGroup_iff'.mpr hunit, ?_⟩
  let e₀ : Fin 3 → ℂ := Pi.single 0 1
  let e₁ : Fin 3 → ℂ := Pi.single 1 1
  let e₂ : Fin 3 → ℂ := Pi.single 2 1
  have hse₀ : star e₀ = e₀ := by ext i; fin_cases i <;> simp [e₀]
  have hse₁ : star e₁ = e₁ := by ext i; fin_cases i <;> simp [e₁]
  have hc01 : cCross e₀ e₁ = e₂ := by ext i; fin_cases i <;> simp [cCross, e₀, e₁, e₂]
  have hcross01 := (hprod e₀ e₁).2; rw [hse₀, hse₁, hc01] at hcross01
  let B : Matrix (Fin 3) (Fin 3) ℂ := (starRingEnd ℂ).mapMatrix A
  have hBdet : B.det = star A.det := (RingHom.map_det (starRingEnd ℂ) A).symm
  have hMdet : Matrix.det
      (Matrix.of ![star (A *ᵥ e₂), star (A *ᵥ e₀), star (A *ᵥ e₁)]) = B.det := by
    rw [mulVec_single, mulVec_single, mulVec_single]
    simp only [B, Matrix.det_fin_three, Matrix.of_apply, RingHom.mapMatrix_apply, Matrix.map_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Pi.star_apply, Complex.star_def,
      Fin.isValue]; ring
  have hdot : star (A *ᵥ e₂) ⬝ᵥ (A *ᵥ e₂) = 1 := by
    have h := (hprod e₂ e₂).1
    have hrhs : ∑ k : Fin 3, e₂ k * star (e₂ k) = 1 := by simp [Fin.sum_univ_three, e₂]
    rw [hrhs] at h; simpa [dotProduct, Pi.star_apply, mul_comm] using h
  have hstar_det : star A.det = 1 := by
    calc star A.det = B.det := hBdet.symm
      _ = Matrix.det (Matrix.of ![star (A *ᵥ e₂), star (A *ᵥ e₀), star (A *ᵥ e₁)]) := hMdet.symm
      _ = star (A *ᵥ e₂) ⬝ᵥ cCross (star (A *ᵥ e₀)) (star (A *ᵥ e₁)) :=
            (dotProduct_cCross _ _ _).symm
      _ = star (A *ᵥ e₂) ⬝ᵥ (A *ᵥ e₂) := by rw [hcross01]
      _ = 1 := hdot
  simpa using congrArg star hstar_det

/-- **Explicit group isomorphism $\mathrm{SU}(3) \simeq \mathrm{Stab}_{G_2}(i)$** realizing the
stabilizer of `stdI` inside `RingAut DivisionOctonionReal`. -/
noncomputable def su3ToStabStdI : Matrix.specialUnitaryGroup (Fin 3) ℂ ≃* stabUnit stdI where
  toFun A := ⟨su3Aut A, by
    change su3Aut A stdI = stdI
    have hstdI : stdI = octOfC1C3 Complex.I 0 := by ext <;> simp [stdI_def, octOfC1C3_def]
    rw [hstdI, su3Aut_apply_octOfC1C3, Matrix.mulVec_zero]⟩
  invFun g := ⟨stabStdIMatrix g, stabStdIMatrix_mem_su3 g⟩
  left_inv A := by
    ext i j
    change octC3 (su3Aut A (octOfC1C3 0 (Pi.single j 1))) i = A.val i j
    rw [su3Aut_apply_octOfC1C3, octC3_octOfC1C3, mulVec_single]
  right_inv g := by
    ext1; ext1 x; rw [← octOfC1C3_decomp x]
    change su3Aut ⟨stabStdIMatrix g, stabStdIMatrix_mem_su3 g⟩ (octOfC1C3 _ _) =
      g.val (octOfC1C3 _ _)
    have hg : g.val stdI = stdI := g.property
    rw [su3Aut_apply_octOfC1C3, octOfC1C3_eq_add, octOfC1C3_eq_add, map_add, map_add,
      map_smul_one, map_smul_real, hg]
    congr 1
    have hmul := stabStdIMatrix_mulVec g (stdPerpEquivC3.symm (octC3 x))
    rw [stdPerpEquivC3.apply_symm_apply] at hmul
    have hsym := congrArg (fun v ↦ (stdPerpEquivC3.symm v).val) hmul
    rw [stdPerpEquivC3.symm_apply_apply] at hsym; exact hsym
  map_mul' A B := by
    ext1; ext1 x; rw [← octOfC1C3_decomp x]
    change su3Aut (A * B) (octOfC1C3 _ _) = su3Aut A (su3Aut B (octOfC1C3 _ _))
    rw [su3Aut_apply_octOfC1C3, su3Aut_apply_octOfC1C3, su3Aut_apply_octOfC1C3,
      Submonoid.coe_mul, Matrix.mulVec_mulVec]

/-- Evaluation of `su3ToStabStdI` on `octOfC1C3 α z`. -/
@[simp, grind =] theorem su3ToStabStdI_apply_octOfC1C3 (A : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (α : ℂ) (z : Fin 3 → ℂ) :
    (su3ToStabStdI A : RingAut DivisionOctonionReal) (octOfC1C3 α z) =
      octOfC1C3 α (A.val *ᵥ z) :=
  su3Aut_apply_octOfC1C3 A α z

/-- Evaluation of `su3ToStabStdI` on `stdPerp` in `ℂ³` coordinates. -/
@[simp, grind =] theorem su3ToStabStdI_apply_stdPerp (A : Matrix.specialUnitaryGroup (Fin 3) ℂ)
    (x : stdPerp) :
    stdPerpEquivC3 ⟨(su3ToStabStdI A : RingAut DivisionOctonionReal) x.val,
      map_stdPerp_of_mem_stabUnit (su3ToStabStdI A).property x.property⟩ =
      A.val *ᵥ stdPerpEquivC3 x := by
  have hx : x.val = octOfC1C3 0 (stdPerpEquivC3 x) := by
    obtain ⟨hre, him⟩ := mem_stdPerp_iff_coords.mp x.property
    ext <;> simp [octOfC1C3_def, stdPerpEquivC3_apply, hre, him]
  change octC3 ((su3ToStabStdI A : RingAut DivisionOctonionReal) x.val) = _
  rw [hx, su3ToStabStdI_apply_octOfC1C3, octC3_octOfC1C3]

/-- For every unit imaginary octonion `n`, its stabilizer in $G_2$ is isomorphic to
$\mathrm{SU}(3)$. -/
theorem exists_su3_mulEquiv_stabUnit {n : DivisionOctonionReal}
    (hn : n ∈ CayleyDickson.imaginary ℝ) (hnorm : ‖n‖ = 1) :
    Nonempty (Matrix.specialUnitaryGroup (Fin 3) ℂ ≃* stabUnit n) := by
  have hstd := (isCayleyDicksonTriple_def stdI stdJ stdL).mp isCayleyDicksonTriple_std
  obtain ⟨g, hg⟩ := exists_aut_map_unit_imaginary hstd.1 hstd.2.2.2.1 hn hnorm
  refine ⟨su3ToStabStdI.trans
    { toFun := fun h ↦ ⟨g * h.val * g⁻¹, by
        have hh : h.val stdI = stdI := h.property
        change g (h.val (g.symm n)) = n; rw [← hg, g.symm_apply_apply, hh]⟩
      invFun := fun h ↦ ⟨g⁻¹ * h.val * g, by
        have hh : h.val n = n := h.property
        change g.symm (h.val (g stdI)) = stdI; rw [hg, hh, ← hg, g.symm_apply_apply]⟩
      left_inv := fun h ↦ by ext1; simp [mul_assoc]
      right_inv := fun h ↦ by ext1; simp [mul_assoc]
      map_mul' := fun h₁ h₂ ↦ by ext1; simp [mul_assoc] }⟩

/-- Standard block-diagonal embedding $\mathrm{SU}(2) \hookrightarrow \mathrm{SU}(3)$ given by
$B \mapsto \mathrm{diag}(1, B)$. -/
def su2BlockDiag :
    Matrix.specialUnitaryGroup (Fin 2) ℂ →* Matrix.specialUnitaryGroup (Fin 3) ℂ where
  toFun B :=
    ⟨Matrix.of ![![1, 0, 0], ![0, B.val 0 0, B.val 0 1], ![0, B.val 1 0, B.val 1 1]], by
      have hunit : B.valᴴ * B.val = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup B.property)
      have hdet : B.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp B.property).2
      have h00 := congrFun (congrFun hunit 0) 0; have h01 := congrFun (congrFun hunit 0) 1
      have h10 := congrFun (congrFun hunit 1) 0; have h11 := congrFun (congrFun hunit 1) 1
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Complex.star_def, Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h00 h01 h10 h11
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three, h00, h01, h10, h11]
      · rw [Matrix.det_fin_three]; rw [Matrix.det_fin_two] at hdet
        simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
          Fin.isValue]
        linear_combination hdet⟩
  map_one' := by ext i j; fin_cases i <;> fin_cases j <;> simp
  map_mul' B₁ B₂ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Pointwise matrix formula for `su2BlockDiag`. -/
@[simp, grind =] theorem su2BlockDiag_coe (B : Matrix.specialUnitaryGroup (Fin 2) ℂ) :
    (su2BlockDiag B).val =
      Matrix.of ![![1, 0, 0], ![0, B.val 0 0, B.val 0 1], ![0, B.val 1 0, B.val 1 1]] := by rfl

/-- The block-diagonal embedding `su2BlockDiag : SU(2) →* SU(3)` is injective. -/
theorem su2BlockDiag_injective : Function.Injective su2BlockDiag := by
  intro B₁ B₂ h; ext i j; fin_cases i <;> fin_cases j
  · simpa using congrFun (congrFun (congrArg Subtype.val h) 1) 1
  · simpa using congrFun (congrFun (congrArg Subtype.val h) 1) 2
  · simpa using congrFun (congrFun (congrArg Subtype.val h) 2) 1
  · simpa using congrFun (congrFun (congrArg Subtype.val h) 2) 2

/-- Under `su3ToStabStdI`, the pair stabilizer `stabPair stdI stdJ ≤ stabUnit stdI` corresponds
precisely to the block-diagonal subgroup `diag(1, B)` (`B ∈ SU(2)`). -/
theorem mem_stabPair_iff_mem_range_su2BlockDiag (A : Matrix.specialUnitaryGroup (Fin 3) ℂ) :
    (su3ToStabStdI A : RingAut DivisionOctonionReal) ∈ stabPair stdI stdJ ↔
      A ∈ su2BlockDiag.range := by
  constructor
  · intro hA
    have hstdJ : stdJ = octOfC1C3 0 ![1, 0, 0] := by ext <;> simp [stdJ_def, octOfC1C3_def]
    have hcol0 : A.val *ᵥ ![1, 0, 0] = ![1, 0, 0] := by
      have hJ := hA.2; rw [hstdJ, su3ToStabStdI_apply_octOfC1C3] at hJ
      simpa [octC3_octOfC1C3] using congrArg octC3 hJ
    have hA00 : A.val 0 0 = 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol0 0
    have hA10 : A.val 1 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol0 1
    have hA20 : A.val 2 0 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_three] using congrFun hcol0 2
    have hunitR : A.val * A.valᴴ = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
    have hunitL : A.valᴴ * A.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup A.property)
    have hrow0 : A.val 0 1 = 0 ∧ A.val 0 2 = 0 := by
      have h00 := congrFun (congrFun hunitR 0) 0
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_three,
        Fin.isValue, ite_true, hA00, star_one, mul_one] at h00
      have hre := congrArg Complex.re h00
      simp only [Complex.add_re, Complex.one_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, mul_neg, sub_neg_eq_add] at hre
      have hsq : ((A.val 0 1).re ^ 2 + (A.val 0 1).im ^ 2) +
          ((A.val 0 2).re ^ 2 + (A.val 0 2).im ^ 2) = 0 := by linarith
      exact ⟨Complex.ext (by simp; nlinarith) (by simp; nlinarith),
        Complex.ext (by simp; nlinarith) (by simp; nlinarith)⟩
    let Bmat : Matrix (Fin 2) (Fin 2) ℂ :=
      Matrix.of ![![A.val 1 1, A.val 1 2], ![A.val 2 1, A.val 2 2]]
    have hBmem : Bmat ∈ Matrix.specialUnitaryGroup (Fin 2) ℂ := by
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
      · ext i j
        have hij := congrFun (congrFun hunitL i.succ) j.succ
        fin_cases i <;> fin_cases j <;>
          simpa [Bmat, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_three,
            Fin.sum_univ_two, hrow0.1, hrow0.2] using hij
      · have hdet := (Matrix.mem_specialUnitaryGroup_iff.mp A.property).2
        rw [Matrix.det_fin_three, hA00, hA10, hA20, hrow0.1, hrow0.2] at hdet
        rw [Matrix.det_fin_two]; simpa [Bmat] using hdet
    refine ⟨⟨Bmat, hBmem⟩, ?_⟩
    ext i j; fin_cases i <;> fin_cases j <;> simp [Bmat, hA00, hA10, hA20, hrow0.1, hrow0.2]
  · rintro ⟨B, rfl⟩
    refine ⟨(su3ToStabStdI (su2BlockDiag B)).property, ?_⟩
    have hstdJ : stdJ = octOfC1C3 0 ![1, 0, 0] := by ext <;> simp [stdJ_def, octOfC1C3_def]
    rw [hstdJ, su3ToStabStdI_apply_octOfC1C3]
    congr 1; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- Explicit isomorphism `unitary ℍ[ℝ] ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ` compatible with
`sp1ToStabPair`, `su2BlockDiag`, and `su3ToStabStdI`. -/
def sp1ToSu2 : unitary ℍ[ℝ] ≃* Matrix.specialUnitaryGroup (Fin 2) ℂ where
  toFun q :=
    ⟨Matrix.of ![![⟨q.val.re, q.val.imI⟩, -star ⟨q.val.imK, q.val.imJ⟩],
       ![⟨q.val.imK, q.val.imJ⟩, star ⟨q.val.re, q.val.imI⟩]], by
      have hq : q.val.re ^ 2 + q.val.imI ^ 2 + q.val.imJ ^ 2 + q.val.imK ^ 2 = 1 := by
        have h := congrArg QuaternionAlgebra.re (Unitary.mem_iff.mp q.property).1
        simp only [Quaternion.re_mul, Quaternion.re_star, Quaternion.imI_star, Quaternion.imJ_star,
          Quaternion.imK_star, Quaternion.re_one] at h; linarith
      rw [Matrix.mem_specialUnitaryGroup_iff]
      refine ⟨Matrix.mem_unitaryGroup_iff'.mpr ?_, ?_⟩
      · ext i j; fin_cases i <;> fin_cases j <;>
          (apply Complex.ext <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> linarith)
      · rw [Matrix.det_fin_two]; apply Complex.ext <;> simp <;> linarith⟩
  invFun B :=
    ⟨⟨(B.val 0 0).re, (B.val 0 0).im, (B.val 1 0).im, (B.val 1 0).re⟩, by
      have hunit : B.valᴴ * B.val = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup B.property)
      have h00 := congrArg Complex.re (congrFun (congrFun hunit 0) 0)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
        Fin.isValue, ite_true, Complex.add_re, Complex.mul_re, Complex.star_def, Complex.conj_re,
        Complex.conj_im, Complex.one_re, neg_mul, sub_neg_eq_add] at h00
      rw [Unitary.mem_iff]; constructor <;> (ext <;> simp <;> linarith)⟩
  left_inv q := by ext <;> rfl
  right_inv B := by
    have hunit : B.valᴴ * B.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp (Matrix.specialUnitaryGroup_le_unitaryGroup B.property)
    have hdet : B.val.det = 1 := (Matrix.mem_specialUnitaryGroup_iff.mp B.property).2
    rw [Matrix.det_fin_two] at hdet
    have h00 := congrFun (congrFun hunit 0) 0; have h01 := congrFun (congrFun hunit 0) 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, Fin.sum_univ_two,
      Fin.isValue, ite_true, Fin.reduceEq, ite_false] at h00 h01
    have h11 : B.val 1 1 = star (B.val 0 0) := by
      have h := congrArg (· * B.val 1 1) h00; have h' := congrArg (· * B.val 1 0) h01
      linear_combination -h + h' + star (B.val 0 0) * hdet
    have h01' : B.val 0 1 = -star (B.val 1 0) := by
      have h := congrArg (· * B.val 0 1) h00; have h' := congrArg (· * B.val 0 0) h01
      linear_combination -h + h' - star (B.val 1 0) * hdet
    ext i j; fin_cases i <;> fin_cases j <;> simp [h11, h01']
  map_mul' q₁ q₂ := by
    ext i j; simp only [Submonoid.coe_mul, Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> (apply Complex.ext <;> (simp; ring))

/-- Exact compatibility of `sp1ToStabPair`, `sp1ToSu2`, `su2BlockDiag`, and `su3ToStabStdI`:
the inclusions $\mathrm{Sp}(1) \simeq \mathrm{SU}(2) \hookrightarrow \mathrm{SU}(3)$ commute with
$\mathrm{Stab}_{G_2}(i, j) \le \mathrm{Stab}_{G_2}(i)$. -/
theorem su3ToStabStdI_su2BlockDiag_sp1ToSu2 (q : unitary ℍ[ℝ]) :
    (su3ToStabStdI (su2BlockDiag (sp1ToSu2 q)) : RingAut DivisionOctonionReal) =
      (sp1ToStabPair q : RingAut DivisionOctonionReal) := by
  ext1 x
  conv_lhs => rw [← octOfC1C3_decomp x]
  rw [su3ToStabStdI_apply_octOfC1C3, sp1ToStabPair_apply]
  ext <;> simp [octOfC1C3_def, octC1, octC3, sp1ToSu2] <;> ring

end SU3Stabilizer

end DivisionOctonionReal

/-! ### Backward-compatibility shims -/

-- Compat shim (since := "2026-11-24"); retain until RUNNING+QUEUED papers < 2,000
namespace TauCeti.DivisionOctonionReal

/-- Compat shim for `DivisionOctonionReal.stabPair`. -/
@[reducible] alias stabPair := DivisionOctonionReal.stabPair

/-- Compat shim for `DivisionOctonionReal.mem_stabPair_iff`. -/
alias mem_stabPair_iff := DivisionOctonionReal.mem_stabPair_iff

/-- Compat shim for `DivisionOctonionReal.sp1ToStabPair`. -/
@[reducible] alias sp1ToStabPair := DivisionOctonionReal.sp1ToStabPair

/-- Compat shim for `DivisionOctonionReal.sp1ToStabPair_apply`. -/
alias sp1ToStabPair_apply := DivisionOctonionReal.sp1ToStabPair_apply

/-- Compat shim for `DivisionOctonionReal.sp1ToStabPair_symm_apply`. -/
alias sp1ToStabPair_symm_apply := DivisionOctonionReal.sp1ToStabPair_symm_apply

/-- Compat shim for `DivisionOctonionReal.stabPairEquivOfTriple`. -/
@[reducible] alias stabPairEquivOfTriple := DivisionOctonionReal.stabPairEquivOfTriple

/-- Compat shim for `DivisionOctonionReal.sp1ToStabPairOfTriple`. -/
@[reducible] alias sp1ToStabPairOfTriple := DivisionOctonionReal.sp1ToStabPairOfTriple

/-- Compat shim for `DivisionOctonionReal.exists_sp1_mulEquiv_stabPair`. -/
alias exists_sp1_mulEquiv_stabPair := DivisionOctonionReal.exists_sp1_mulEquiv_stabPair

/-- Compat shim for `DivisionOctonionReal.imQuat`. -/
@[reducible] alias imQuat := DivisionOctonionReal.imQuat

/-- Compat shim for `DivisionOctonionReal.mem_imQuat_iff`. -/
alias mem_imQuat_iff := DivisionOctonionReal.mem_imQuat_iff

/-- Compat shim for `DivisionOctonionReal.pairStabDer`. -/
@[reducible] alias pairStabDer := DivisionOctonionReal.pairStabDer

/-- Compat shim for `DivisionOctonionReal.mem_pairStabDer_iff`. -/
alias mem_pairStabDer_iff := DivisionOctonionReal.mem_pairStabDer_iff

/-- Compat shim for `DivisionOctonionReal.imQuatToDer`. -/
@[reducible] alias imQuatToDer := DivisionOctonionReal.imQuatToDer

/-- Compat shim for `DivisionOctonionReal.imQuatToDer_apply`. -/
alias imQuatToDer_apply := DivisionOctonionReal.imQuatToDer_apply

/-- Compat shim for `DivisionOctonionReal.imQuatToDer_symm_apply`. -/
alias imQuatToDer_symm_apply := DivisionOctonionReal.imQuatToDer_symm_apply

/-- Compat shim for `DivisionOctonionReal.imQuatToDer_lie`. -/
alias imQuatToDer_lie := DivisionOctonionReal.imQuatToDer_lie

/-- Compat shim for `DivisionOctonionReal.imQuatToDer_ad_equivariant`. -/
alias imQuatToDer_ad_equivariant := DivisionOctonionReal.imQuatToDer_ad_equivariant

/-- Compat shim for `DivisionOctonionReal.pairStabDerEquivOfTriple`. -/
@[reducible] alias pairStabDerEquivOfTriple := DivisionOctonionReal.pairStabDerEquivOfTriple

/-- Compat shim for `DivisionOctonionReal.imQuatToDerOfTriple`. -/
@[reducible] alias imQuatToDerOfTriple := DivisionOctonionReal.imQuatToDerOfTriple

/-- Compat shim for `DivisionOctonionReal.stabUnit`. -/
@[reducible] alias stabUnit := DivisionOctonionReal.stabUnit

/-- Compat shim for `DivisionOctonionReal.mem_stabUnit_iff`. -/
alias mem_stabUnit_iff := DivisionOctonionReal.mem_stabUnit_iff

/-- Compat shim for `DivisionOctonionReal.stabPair_le_stabUnit_left`. -/
alias stabPair_le_stabUnit_left := DivisionOctonionReal.stabPair_le_stabUnit_left

/-- Compat shim for `DivisionOctonionReal.stabPair_le_stabUnit_right`. -/
alias stabPair_le_stabUnit_right := DivisionOctonionReal.stabPair_le_stabUnit_right

/-- Compat shim for `DivisionOctonionReal.stdPerp`. -/
@[reducible] alias stdPerp := DivisionOctonionReal.stdPerp

/-- Compat shim for `DivisionOctonionReal.mem_stdPerp_iff`. -/
alias mem_stdPerp_iff := DivisionOctonionReal.mem_stdPerp_iff

/-- Compat shim for `DivisionOctonionReal.mem_stdPerp_iff_coords`. -/
alias mem_stdPerp_iff_coords := DivisionOctonionReal.mem_stdPerp_iff_coords

/-- Compat shim for `DivisionOctonionReal.map_stdPerp_of_mem_stabUnit`. -/
alias map_stdPerp_of_mem_stabUnit := DivisionOctonionReal.map_stdPerp_of_mem_stabUnit

/-- Compat shim for `DivisionOctonionReal.octOfC1C3`. -/
@[reducible] alias octOfC1C3 := DivisionOctonionReal.octOfC1C3

/-- Compat shim for `DivisionOctonionReal.octOfC1C3_def`. -/
alias octOfC1C3_def := DivisionOctonionReal.octOfC1C3_def

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3`. -/
@[reducible] alias stdPerpEquivC3 := DivisionOctonionReal.stdPerpEquivC3

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_apply`. -/
alias stdPerpEquivC3_apply := DivisionOctonionReal.stdPerpEquivC3_apply

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_symm_apply`. -/
alias stdPerpEquivC3_symm_apply := DivisionOctonionReal.stdPerpEquivC3_symm_apply

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_stdJ`. -/
alias stdPerpEquivC3_stdJ := DivisionOctonionReal.stdPerpEquivC3_stdJ

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_stdL`. -/
alias stdPerpEquivC3_stdL := DivisionOctonionReal.stdPerpEquivC3_stdL

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_stdK_mul_stdL`. -/
alias stdPerpEquivC3_stdK_mul_stdL := DivisionOctonionReal.stdPerpEquivC3_stdK_mul_stdL

/-- Compat shim for `DivisionOctonionReal.cross_stdI_mem_stdPerp`. -/
alias cross_stdI_mem_stdPerp := DivisionOctonionReal.cross_stdI_mem_stdPerp

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_cross_stdI`. -/
alias stdPerpEquivC3_cross_stdI := DivisionOctonionReal.stdPerpEquivC3_cross_stdI

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_inner`. -/
alias stdPerpEquivC3_inner := DivisionOctonionReal.stdPerpEquivC3_inner

/-- Compat shim for `DivisionOctonionReal.stdPerpEquivC3_norm_sq`. -/
alias stdPerpEquivC3_norm_sq := DivisionOctonionReal.stdPerpEquivC3_norm_sq

/-- Compat shim for `DivisionOctonionReal.su3ToStabStdI`. -/
@[reducible] alias su3ToStabStdI := DivisionOctonionReal.su3ToStabStdI

/-- Compat shim for `DivisionOctonionReal.su3ToStabStdI_apply_octOfC1C3`. -/
alias su3ToStabStdI_apply_octOfC1C3 := DivisionOctonionReal.su3ToStabStdI_apply_octOfC1C3

/-- Compat shim for `DivisionOctonionReal.su3ToStabStdI_apply_stdPerp`. -/
alias su3ToStabStdI_apply_stdPerp := DivisionOctonionReal.su3ToStabStdI_apply_stdPerp

/-- Compat shim for `DivisionOctonionReal.exists_su3_mulEquiv_stabUnit`. -/
alias exists_su3_mulEquiv_stabUnit := DivisionOctonionReal.exists_su3_mulEquiv_stabUnit

/-- Compat shim for `DivisionOctonionReal.su2BlockDiag`. -/
@[reducible] alias su2BlockDiag := DivisionOctonionReal.su2BlockDiag

/-- Compat shim for `DivisionOctonionReal.su2BlockDiag_coe`. -/
alias su2BlockDiag_coe := DivisionOctonionReal.su2BlockDiag_coe

/-- Compat shim for `DivisionOctonionReal.su2BlockDiag_injective`. -/
alias su2BlockDiag_injective := DivisionOctonionReal.su2BlockDiag_injective

/-- Compat shim for `DivisionOctonionReal.mem_stabPair_iff_mem_range_su2BlockDiag`. -/
alias mem_stabPair_iff_mem_range_su2BlockDiag :=
  DivisionOctonionReal.mem_stabPair_iff_mem_range_su2BlockDiag

/-- Compat shim for `DivisionOctonionReal.sp1ToSu2`. -/
@[reducible] alias sp1ToSu2 := DivisionOctonionReal.sp1ToSu2

/-- Compat shim for `DivisionOctonionReal.su3ToStabStdI_su2BlockDiag_sp1ToSu2`. -/
alias su3ToStabStdI_su2BlockDiag_sp1ToSu2 :=
  DivisionOctonionReal.su3ToStabStdI_su2BlockDiag_sp1ToSu2

end TauCeti.DivisionOctonionReal
