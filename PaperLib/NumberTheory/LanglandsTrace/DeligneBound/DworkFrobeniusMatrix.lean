module

public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkFrobeniusOp
public import PaperLib.NumberTheory.LanglandsTrace.DeligneBound.DworkKoszul
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

import Mathlib.LinearAlgebra.Matrix.Block

/-!
# Companion Frobenius Matrices `A_p^s` and `A_q^s` on Dwork Cohomology

Construction (under standard Lean axioms) of the companion Frobenius matrices on the Koszul
cohomology basis of
`Dwork.DworkSpace p (m + 1) ρ`:

- **Koszul descent of Frobenius operators**: `dworkAlphaPShift_relOp`, `dworkAlphaQShift_relOp`,
  `koszulProj_dworkAlphaQShift_koszulProj`, `koszulProj_dworkAlphaPShift_koszulProj`, and
  `koszulProj_dworkAlphaP_koszulProj`.
- **`p`-Frobenius matrix `A_p^s`**: `dworkConnMatrixAtPow`, `dworkFrobMatrixP`, the exact
  `p`-Frobenius ODE `dworkFrobMatrixP_ode` (directly matching
  `DifferentialIrred.isDiffIrreducible_of_dwork_data`), and the `t = 0` lower-triangular
  structure with diagonal `(1, p, …, p^m)` and nonzero determinant.
- **`q = p^d`-Frobenius matrix `A_q^s` and iterates**: `dworkFrobMatrixQ`, multiplicative
  cocycle `dworkFrobMatrixQ_add`, exact `q`-Frobenius ODE `dworkFrobMatrixQ_ode`, `t = 0`
  lower-triangular structure with diagonal `(1, q, …, q^m)`, exact `dworkAlphaQShift`
  coordinate decomposition `dworkFrobMatrixQ_eq_sum_cyclicCoord`, and Teichmüller evaluation
  `dworkFrobMatrixQIter_eval_teichmuller`.
-/

@[expose] public section

noncomputable section

namespace Dwork

open scoped BigOperators NNReal Matrix

/-! ### Part 1: Koszul Descent of Dwork Frobenius Operators -/

section KoszulDescent

lemma dworkAlphaPShift_relOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {r : ℕ} (hr : r < p)
    (i : Fin m) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaPShift p m s r (relOp DworkSpace.p_mul_dworkC_lt s i f) =
      (p : ℂ_[p]) • relOp DworkSpace.p_mul_dworkC_lt s i (dworkAlphaPShift p m s r f) := by
  have hrel : ∀ g : DworkSpace p (m + 1) ((p : ℝ) * dworkC p),
      relOp DworkSpace.p_mul_dworkC_lt s i g =
        DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s i.castSucc g -
          DworkSpace.twistedOp DworkSpace.p_mul_dworkC_lt s (Fin.last m) g := fun _ => rfl
  rw [hrel, hrel, map_sub, dworkAlphaPShift_twistedOp p m s hr,
    dworkAlphaPShift_twistedOp p m s hr, smul_sub]
  abel

lemma dworkAlphaQShift_relOp (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    {r : ℕ} (hr : r < p ^ d) (i : Fin m) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    dworkAlphaQShift p m s hd r (relOp DworkSpace.p_mul_dworkC_lt s i f) =
      ((p ^ d : ℕ) : ℂ_[p]) •
        relOp DworkSpace.p_mul_dworkC_lt s i (dworkAlphaQShift p m s hd r f) := by
  have hp : p.Prime := Fact.out
  induction d generalizing r f with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          rw [dworkAlphaQShift_one, pow_one]
          exact dworkAlphaPShift_relOp p m s (by simpa using hr) i f
      | succ d =>
          have hdiv : r = p * (r / p) + r % p := (Nat.div_add_mod r p).symm
          have hmod : r % p < p := Nat.mod_lt r hp.pos
          have hquot : r / p < p ^ (d + 1) := by
            rw [pow_succ'] at hr; exact Nat.div_lt_of_lt_mul hr
          conv_lhs => rw [hdiv]
          conv_rhs => rw [hdiv]
          rw [dworkAlphaQShift_succ_comp p m s (Nat.succ_pos d) (r / p) hmod,
            ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply,
            dworkAlphaPShift_relOp p m s hmod, map_smul, ih (Nat.succ_pos d) hquot, smul_smul]
          congr 1; push_cast; ring

lemma koszulProj_dworkAlphaQShift_koszulProj (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {d : ℕ} (hd : 1 ≤ d) {r : ℕ} (hr : r < p ^ d)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    koszulProj dworkB_le_p_mul_dworkC le_rfl s
        (dworkAlphaQShift p m s hd r (koszulProj dworkB_le_p_mul_dworkC le_rfl s f)) =
      koszulProj dworkB_le_p_mul_dworkC le_rfl s (dworkAlphaQShift p m s hd r f) := by
  obtain ⟨g, hg⟩ := sub_koszulProj_eq_sum_relOp dworkB_le_p_mul_dworkC le_rfl s f
  symm; rw [← sub_eq_zero, ← map_sub, ← map_sub, hg, map_sum, map_sum]
  refine Finset.sum_eq_zero fun i _ => ?_
  have hcomp := congr_arg (fun L => L (dworkAlphaQShift p m s hd r (g i)))
    (koszulProj_comp_relOp dworkB_le_p_mul_dworkC le_rfl s i)
  rw [ContinuousLinearMap.comp_apply, zero_apply] at hcomp
  rw [dworkAlphaQShift_relOp p m s hd hr i (g i), map_smul, hcomp, smul_zero]

lemma koszulProj_dworkAlphaPShift_koszulProj (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {r : ℕ} (hr : r < p) (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    koszulProj dworkB_le_p_mul_dworkC le_rfl s
        (dworkAlphaPShift p m s r (koszulProj dworkB_le_p_mul_dworkC le_rfl s f)) =
      koszulProj dworkB_le_p_mul_dworkC le_rfl s (dworkAlphaPShift p m s r f) := by
  simpa only [dworkAlphaQShift_one] using
    koszulProj_dworkAlphaQShift_koszulProj p m s (le_refl 1) (by simpa using hr) f

lemma koszulProj_dworkAlphaP_koszulProj (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (f : DworkSpace p (m + 1) ((p : ℝ) * dworkC p)) :
    koszulProj dworkB_le_p_mul_dworkC le_rfl s
        (dworkAlphaP p m s (koszulProj dworkB_le_p_mul_dworkC le_rfl s f)) =
      koszulProj dworkB_le_p_mul_dworkC le_rfl s (dworkAlphaP p m s f) := by
  rw [dworkAlphaP_eq_shift_zero]
  exact koszulProj_dworkAlphaPShift_koszulProj p m s (Fact.out : p.Prime).pos f

end KoszulDescent

/-! ### Part 2: The `p`-Frobenius Matrix `dworkFrobMatrixP`, ODE, and `t = 0` Structure -/

section FrobMatrixP

/-- Companion connection matrix `G^s(t)` viewed on `PosReal.pow (dworkRadius p (m+1) (dworkC p)) p`
for direct compatibility with `DifferentialIrred.isDiffIrreducible_of_dwork_data`. -/
def dworkConnMatrixAtPow (p : ℕ) [Fact p.Prime] (m : ℕ) (s : ℤˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1))
      (TateDisk p (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p)) :=
  fun i j =>
    TateDisk.restrict (dworkRadius_pow_dworkC_le p m)
      (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s i j)

lemma dworkConnMatrixAtPow_evalZero (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (i j : Fin (m + 1)) :
    TateDisk.evalZero (dworkConnMatrixAtPow p m s i j) =
      jordanShiftMatrix ℂ_[p] (m + 1) i j :=
  dworkConnMatrix_evalZero dworkB_le_p_mul_dworkC le_rfl s i j

lemma dworkConnMatrixAtPow_restrict_dworkB (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (i j : Fin (m + 1)) :
    TateDisk.restrict
        ((dworkRadius_mono (p := p) (n := m + 1) dworkB_le_p_mul_dworkC).trans_eq
          (dworkRadius_mul p (m + 1) (dworkC p)))
        (dworkConnMatrixAtPow p m s i j) =
      dworkConnMatrix le_rfl dworkB_le_p_mul_dworkC s i j := by
  rw [← dworkConnMatrix_restrict le_rfl dworkB_le_p_mul_dworkC le_rfl s i j]
  ext k; rfl

/-- The `p`-Frobenius matrix `A_p^s(t) ∈ M_{m+1}(TateDisk p (dworkRadius p (m+1) (dworkC p)))`. -/
def dworkFrobMatrixP (p : ℕ) [Fact p.Prime] (m : ℕ) (s : ℤˣ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (dworkRadius p (m + 1) (dworkC p))) :=
  fun i j =>
    ∑ r : Fin p,
      TateDisk.T ^ r.val *
        tateFrobRes p (Fact.out : p.Prime).pos (dworkRadius_pow_dworkC_le p m)
          (cyclicCoord dworkB_le_p_mul_dworkC le_rfl s i
            (dworkAlphaPShift p m s r.val (cyclicBasis dworkB_le_p_mul_dworkC le_rfl s j)))

private lemma cyclicCoord_koszulProj {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}
    (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ) (i : Fin (m + 1))
    (f : DworkSpace p (m + 1) ρ) :
    cyclicCoord hρ_lo hρ_hi s i (koszulProj hρ_lo hρ_hi s f) =
      cyclicCoord hρ_lo hρ_hi s i f := by
  rw [koszulProj_eq_sum_cyclicBasis hρ_lo hρ_hi s f, cyclicCoord_sum_cyclicBasis]

/-- Exact `p`-Frobenius ODE
`D(A_p^s) + p • frob_p(G^s) * A_p^s = A_p^s * restrict(G^s)` on
`dworkRadius p (m + 1) (dworkC p)`. -/
theorem dworkFrobMatrixP_ode (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (i j : Fin (m + 1)) :
    TateDisk.D (dworkFrobMatrixP p m s i j) +
      (p : ℂ_[p]) • ∑ k : Fin (m + 1),
        TateDisk.frob p (Fact.out : p.Prime).pos (dworkConnMatrixAtPow p m s i k) *
          dworkFrobMatrixP p m s k j =
    ∑ k : Fin (m + 1),
      dworkFrobMatrixP p m s i k *
        TateDisk.restrict (dworkRadius_dworkC_le_pow p m)
          (dworkConnMatrixAtPow p m s k j) := by
  have hp : p.Prime := Fact.out
  let hlo : dworkB p ≤ (p : ℝ) * dworkC p := dworkB_le_p_mul_dworkC
  let hhi : (p : ℝ) * dworkC p ≤ (p : ℝ) * dworkC p := le_rfl
  let hρ := hhi.trans_lt DworkSpace.p_mul_dworkC_lt
  let f := cyclicBasis (m := m) hlo hhi s
  let G : Fin (m + 1) → Fin (m + 1) →
      TateDisk p (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)) :=
    fun a b => dworkConnMatrix (m := m) hlo hhi s a b
  let C : Fin p → Fin (m + 1) → Fin (m + 1) →
      TateDisk p (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)) :=
    fun r a b => cyclicCoord hlo hhi s a (dworkAlphaPShift p m s r.val (f b))
  have hD_coord : ∀ r : Fin p,
      (r.val : ℂ_[p]) • C r i j + (p : ℂ_[p]) • TateDisk.D (C r i j) +
        (p : ℂ_[p]) • ∑ k : Fin (m + 1), G i k * C r k j =
      cyclicCoord hlo hhi s i
        (dworkAlphaPShift p m s r.val (DworkSpace.twistedOp hρ s (Fin.last m) (f j))) := by
    intro r
    have hK : koszulProj hlo hhi s (dworkAlphaPShift p m s r.val (f j)) =
        ∑ k : Fin (m + 1), DworkSpace.ofTateDisk (C r k j) * f k :=
      koszulProj_eq_sum_cyclicBasis hlo hhi s (dworkAlphaPShift p m s r.val (f j))
    have htw : koszulProj hlo hhi s
        (dworkAlphaPShift p m s r.val (DworkSpace.twistedOp hρ s (Fin.last m) (f j))) =
        ∑ a : Fin (m + 1),
          DworkSpace.ofTateDisk
            ((r.val : ℂ_[p]) • C r a j + (p : ℂ_[p]) • TateDisk.D (C r a j) +
              (p : ℂ_[p]) • ∑ k : Fin (m + 1), G a k * C r k j) * f a := by
      rw [dworkAlphaPShift_twistedOp p m s r.isLt (Fin.last m) (f j), map_add, map_smul, map_smul,
        ← koszulProj_twistedOp_koszulProj hlo hhi s (Fin.last m), hK, map_sum, map_sum]
      have h1 : ∀ k : Fin (m + 1), koszulProj hlo hhi s (f k) = f k := fun k => by
        rw [koszulProj_eq_sum_cyclicBasis hlo hhi s (f k), Finset.sum_eq_single k]
        · simp [f]
        · intro a _ ha; simp [f, ha]
        · exact fun h => absurd (Finset.mem_univ k) h
      have hterm : ∀ k : Fin (m + 1),
          koszulProj hlo hhi s
            (DworkSpace.twistedOp hρ s (Fin.last m) (DworkSpace.ofTateDisk (C r k j) * f k)) =
          DworkSpace.ofTateDisk (TateDisk.D (C r k j)) * f k +
            ∑ a : Fin (m + 1), DworkSpace.ofTateDisk (G a k * C r k j) * f a := fun k => by
        rw [DworkSpace.twistedOp_mul_ofTateDisk, map_add, koszulProj_mul_ofTateDisk,
          koszulProj_mul_ofTateDisk, h1 k, dworkConnMatrix_apply_basis hlo hhi s, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun a _ => ?_
        rw [← mul_assoc, ← map_mul, mul_comm (C r k j)]
      simp_rw [hterm, Finset.sum_add_distrib, smul_add, Finset.smul_sum]
      rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
        (f := fun k a => (p : ℂ_[p]) • (DworkSpace.ofTateDisk (G a k * C r k j) * f a))]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [map_add, map_smul, map_sum, add_mul, smul_mul_assoc, Finset.sum_mul]
      abel
    have hcoord := congr_arg (cyclicCoord hlo hhi s i) htw
    rw [cyclicCoord_koszulProj, cyclicCoord_sum_cyclicBasis hlo hhi s] at hcoord
    exact hcoord.symm
  have hLHS : TateDisk.D (dworkFrobMatrixP p m s i j) +
      (p : ℂ_[p]) • ∑ k : Fin (m + 1),
        TateDisk.frob p hp.pos (dworkConnMatrixAtPow p m s i k) * dworkFrobMatrixP p m s k j =
      ∑ r : Fin p, TateDisk.T ^ r.val *
        tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m)
          (cyclicCoord hlo hhi s i
            (dworkAlphaPShift p m s r.val (DworkSpace.twistedOp hρ s (Fin.last m) (f j)))) := by
    simp only [dworkFrobMatrixP, map_sum, TateDisk.D_mul, D_tateFrobRes, Finset.mul_sum,
      Finset.smul_sum]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ)
      (f := fun k (r : Fin p) =>
        (p : ℂ_[p]) • (TateDisk.frob p hp.pos (dworkConnMatrixAtPow p m s i k) *
          (TateDisk.T ^ r.val * tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r k j))))]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [← hD_coord r, map_add, map_add, map_smul, map_smul, map_smul, map_sum]
    have hDT : TateDisk.D ((TateDisk.T : TateDisk p (dworkRadius p (m + 1) (dworkC p))) ^ r.val) =
        (r.val : ℂ_[p]) • TateDisk.T ^ r.val := by
      cases hr0 : r.val with
      | zero => simp
      | succ k => rw [TateDisk.D_pow, TateDisk.D_T, ← pow_succ]
    have hGsum : ∑ k : Fin (m + 1), (p : ℂ_[p]) •
          (TateDisk.frob p hp.pos (dworkConnMatrixAtPow p m s i k) *
            (TateDisk.T ^ r.val * tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r k j))) =
        TateDisk.T ^ r.val * (p : ℂ_[p]) • ∑ k : Fin (m + 1),
          tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (G i k * C r k j) := by
      rw [mul_smul_comm, Finset.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [map_mul]; congr 1
      change tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (G i k) *
        (TateDisk.T ^ r.val * tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r k j)) = _
      ring
    have h1 : (r.val : ℂ_[p]) • TateDisk.T ^ r.val *
          tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r i j) =
        TateDisk.T ^ r.val * (r.val : ℂ_[p]) •
          tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r i j) := by
      rw [smul_mul_assoc, mul_smul_comm]
    rw [hDT, mul_add, mul_add]
    change (r.val : ℂ_[p]) • TateDisk.T ^ r.val *
        tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r i j) +
      TateDisk.T ^ r.val * (p : ℂ_[p]) •
        tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (TateDisk.D (C r i j)) +
      ∑ k : Fin (m + 1), (p : ℂ_[p]) •
        (TateDisk.frob p hp.pos (dworkConnMatrixAtPow p m s i k) *
          (TateDisk.T ^ r.val * tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m) (C r k j))) = _
    rw [h1, hGsum]
  rw [hLHS]
  have hstep : ∀ r : Fin p,
      cyclicCoord hlo hhi s i
        (dworkAlphaPShift p m s r.val (DworkSpace.twistedOp hρ s (Fin.last m) (f j))) =
      ∑ k : Fin (m + 1),
        ∑ u : Fin p,
          if h : u.val ≤ r.val then
            TateDisk.restrict (le_of_eq (dworkRadius_mul p (m + 1) (dworkC p)))
              (tateUShift p hp.pos u.val
                (TateDisk.restrict (dworkRadius_mono (p := p) dworkC_le_p_mul_dworkC) (G k j))) *
              C ⟨r.val - u.val, by omega⟩ i k
          else
            TateDisk.T *
              TateDisk.restrict (le_of_eq (dworkRadius_mul p (m + 1) (dworkC p)))
                (tateUShift p hp.pos u.val
                  (TateDisk.restrict (dworkRadius_mono (p := p) dworkC_le_p_mul_dworkC) (G k j))) *
              C ⟨p + r.val - u.val, by omega⟩ i k := by
    intro r
    have hKeq : koszulProj hlo hhi s
        (dworkAlphaPShift p m s r.val (DworkSpace.twistedOp hρ s (Fin.last m) (f j))) =
        koszulProj hlo hhi s (dworkAlphaPShift p m s r.val
          (∑ k : Fin (m + 1), DworkSpace.ofTateDisk (G k j) * f k)) := by
      rw [← koszulProj_dworkAlphaPShift_koszulProj p m s r.isLt, dworkConnMatrix_apply_basis hlo
          hhi s]
    rw [← cyclicCoord_koszulProj hlo hhi s i, hKeq, cyclicCoord_koszulProj, map_sum, map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [dworkAlphaPShift_apply, map_mul (DworkSpace.restrict _), DworkSpace.restrict_ofTateDisk,
      ← mul_assoc, mul_comm (dworkThetaSeries _ s), mul_assoc,
      dworkUpShift_mul_ofTateDisk hp.pos r.isLt, map_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    split_ifs <;> (rw [cyclicCoord_mul_ofTateDisk]; rfl)
  simp_rw [hstep, map_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => ?_
  set a : TateDisk p (dworkRadius p (m + 1) (dworkC p)) :=
    TateDisk.restrict (dworkRadius_mono (p := p) dworkC_le_p_mul_dworkC) (G k j)
  have ha_eq : TateDisk.restrict (dworkRadius_dworkC_le_pow p m)
      (dworkConnMatrixAtPow p m s k j) = a := by ext q; rfl
  set c : Fin p → TateDisk p (PosReal.pow (dworkRadius p (m + 1) (dworkC p)) p) :=
    fun v => TateDisk.restrict (dworkRadius_pow_dworkC_le p m) (C v i k)
  have hprod : dworkFrobMatrixP p m s i k * a =
      ∑ r : Fin p, TateDisk.T ^ r.val * TateDisk.frob p hp.pos
        (∑ u : Fin p,
          if h : u.val ≤ r.val then
            tateUShift p hp.pos u.val a * c ⟨r.val - u.val, by omega⟩
          else
            TateDisk.T * tateUShift p hp.pos u.val a * c ⟨p + r.val - u.val, by omega⟩) := by
    rw [mul_comm, ← sum_T_pow_mul_frob_conv p hp.pos a c,
      ← tateDisk_eq_sum_frob_tateUShift p hp.pos a]; rfl
  rw [ha_eq, hprod]
  refine Finset.sum_congr rfl fun r _ => ?_
  rw [← Finset.mul_sum, ← map_sum]
  congr 1; ext q; simp only [coeff_tateFrobRes, TateDisk.coeff_frob]
  split_ifs with hd
  · simp only [TateDisk.coeff_sum]
    refine Finset.sum_congr rfl fun u _ => by split_ifs <;> rfl
  · rfl

private lemma coeff_zero_mul_eq {p : ℕ} [Fact p.Prime] {n : ℕ} {ρ : ℝ} (f g : DworkSpace p n ρ) :
    (f * g).coeff 0 = f.coeff 0 * g.coeff 0 := by
  rw [DworkSpace.coeff_mul, Finset.sum_eq_single 0]
  · rw [show (0 : Fin n → ℕ) - 0 = 0 from funext fun _ => Nat.sub_zero 0]
  · intro u hu hne; exfalso; apply hne; ext l
    exact Nat.eq_zero_of_le_zero (mem_multiIic.mp hu l)
  · exact fun h => absurd (mem_multiIic.mpr le_rfl) h

private lemma coeff_zero_twistedOp {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}
    (hρ : ρ < (p : ℝ) / ((p : ℝ) - 1)) (s : ℤˣ) (j : Fin (m + 1)) (f : DworkSpace p (m + 1) ρ) :
    (DworkSpace.twistedOp hρ s j f).coeff 0 = 0 := by
  rw [DworkSpace.twistedOp_apply, DworkSpace.coeff_add, DworkSpace.coeff_eulerOp,
    Pi.zero_apply, Nat.cast_zero, zero_mul, zero_add, coeff_zero_mul_eq, DworkSpace.coeff_smul,
    DworkSpace.coeff_etaElem_eq_zero_of_zero hρ rfl, mul_zero, zero_mul]

private lemma coeff_zero_koszulProj {p : ℕ} [Fact p.Prime] {m : ℕ} {ρ : ℝ}
    (hρ_lo : dworkB p ≤ ρ) (hρ_hi : ρ ≤ (p : ℝ) * dworkC p) (s : ℤˣ)
    (f : DworkSpace p (m + 1) ρ) :
    (koszulProj hρ_lo hρ_hi s f).coeff 0 = f.coeff 0 := by
  obtain ⟨g, hg⟩ := sub_koszulProj_eq_sum_relOp hρ_lo hρ_hi s f
  have h0 : (f - koszulProj hρ_lo hρ_hi s f).coeff 0 = 0 := by
    rw [hg, DworkSpace.coeff_sum]
    exact Finset.sum_eq_zero fun i _ => by
      change (DworkSpace.twistedOp _ s i.castSucc (g i) -
        DworkSpace.twistedOp _ s (Fin.last m) (g i)).coeff 0 = 0
      rw [DworkSpace.coeff_sub, coeff_zero_twistedOp, coeff_zero_twistedOp, sub_self]
  rw [DworkSpace.coeff_sub, sub_eq_zero] at h0
  exact h0.symm

lemma dworkFrobMatrixP_evalZero_zero_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    TateDisk.evalZero (dworkFrobMatrixP p m s 0 0) = 1 := by
  have hp : p.Prime := Fact.out
  let hlo : dworkB p ≤ (p : ℝ) * dworkC p := dworkB_le_p_mul_dworkC
  let hhi : (p : ℝ) * dworkC p ≤ (p : ℝ) * dworkC p := le_rfl
  have hsum : TateDisk.evalZero (dworkFrobMatrixP p m s 0 0) =
      TateDisk.evalZero
        (cyclicCoord hlo hhi s 0 (dworkAlphaP p m s (cyclicBasis hlo hhi s 0))) := by
    rw [dworkFrobMatrixP, map_sum, Finset.sum_eq_single (⟨0, hp.pos⟩ : Fin p)]
    · simp [dworkAlphaP_eq_shift_zero]
    · intro r _ hr
      have hr0 : r.val ≠ 0 := fun h0 => hr (Fin.ext h0)
      simp [map_mul, map_pow, zero_pow hr0]
    · exact fun h => absurd (Finset.mem_univ _) h
  rw [hsum]
  have hcb_ne : ∀ i : Fin (m + 1), i ≠ 0 → (cyclicBasis hlo hhi s i).coeff 0 = 0 := by
    intro i hi
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (fun h0 => hi (Fin.ext h0))
    let j : Fin (m + 1) := ⟨k, by omega⟩
    have hlt : j.val < m := by dsimp only [j]; omega
    have happ := dworkConnMatrix_apply_basis hlo hhi s j
    have hrhs : (∑ a : Fin (m + 1),
        DworkSpace.ofTateDisk (dworkConnMatrix hlo hhi s a j) * cyclicBasis hlo hhi s a) =
        cyclicBasis hlo hhi s i := by
      rw [Finset.sum_eq_single i]
      · rw [dworkConnMatrix_col_lt hlo hhi s i hlt,
          ite_eq_left_iff.mpr (fun h => absurd hk h), map_one, one_mul]
      · intro a _ ha
        have hne : a.val ≠ j.val + 1 := fun heq => ha (Fin.ext (heq.trans hk.symm))
        rw [dworkConnMatrix_col_lt hlo hhi s a hlt,
          ite_eq_right_iff.mpr (fun h => absurd h hne), map_zero, zero_mul]
      · exact fun h => absurd (Finset.mem_univ i) h
    rw [hrhs] at happ
    rw [← happ, coeff_zero_koszulProj, coeff_zero_twistedOp]
  have hc_ne : (cyclicBasis (m := m) hlo hhi s 0).coeff 0 ≠ 0 := by
    intro hc0
    have hbd := norm_cyclicBasis_sub_leading_le (m := m) hlo hhi s (0 : Fin (m + 1))
    simp only [Fin.val_zero, Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at hbd
    have hterm := DworkSpace.term_le_norm
      (cyclicBasis (m := m) hlo hhi s 0 -
        (dworkGammaSigned p s) ^ (0 : Fin (m + 1)).val • monoBasis 0) 0
    have hle : ‖(cyclicBasis (m := m) hlo hhi s 0 -
        (dworkGammaSigned p s) ^ (0 : Fin (m + 1)).val • monoBasis 0).coeff 0‖ *
        (dworkWeight p (m + 1) ((p : ℝ) * dworkC p) 0).val ≤ (p : ℝ) ^ (-(1 : ℝ) / 4) :=
      hterm.trans (by simpa only [Fin.val_zero] using hbd)
    have hwt : (dworkWeight p (m + 1) ((p : ℝ) * dworkC p) 0).val = 1 := by
      simp [dworkWeight_val]
    have hmb : (monoBasis (p := p) (m := m) (ρ := (p : ℝ) * dworkC p) 0).coeff 0 = 1 := by
      rw [monoBasis_zero, DworkSpace.coeff_one]; simp
    rw [hwt, mul_one, DworkSpace.coeff_sub, DworkSpace.coeff_smul, Fin.val_zero, pow_zero,
      one_mul, hmb, hc0, zero_sub, norm_neg, norm_one] at hle
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
    have hlt1 : (p : ℝ) ^ (-(1 : ℝ) / 4) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg hp1 (by norm_num)
    linarith
  have hK := congr_arg (fun g : DworkSpace p (m + 1) ((p : ℝ) * dworkC p) => g.coeff 0)
    (koszulProj_eq_sum_cyclicBasis hlo hhi s (dworkAlphaP p m s (cyclicBasis hlo hhi s 0)))
  rw [coeff_zero_koszulProj, DworkSpace.coeff_sum] at hK
  have hRHS : (∑ i : Fin (m + 1),
      (DworkSpace.ofTateDisk
        (cyclicCoord hlo hhi s i (dworkAlphaP p m s (cyclicBasis hlo hhi s 0))) *
        cyclicBasis hlo hhi s i).coeff 0) =
      (cyclicCoord hlo hhi s 0 (dworkAlphaP p m s (cyclicBasis hlo hhi s 0))).coeff 0 *
        (cyclicBasis (m := m) hlo hhi s 0).coeff 0 := by
    rw [Finset.sum_eq_single 0]
    · rw [coeff_zero_mul_eq, DworkSpace.coeff_ofTateDisk]; simp
    · intro i _ hi
      rw [coeff_zero_mul_eq, hcb_ne i hi, mul_zero]
    · exact fun h => absurd (Finset.mem_univ 0) h
  have hLHS : (dworkAlphaP p m s (cyclicBasis hlo hhi s 0)).coeff 0 =
      (cyclicBasis (m := m) hlo hhi s 0).coeff 0 := by
    rw [dworkAlphaP_apply, coeff_dworkUp,
      show (fun _ : Fin (m + 1) => p * (0 : Fin (m + 1) → ℕ) _) = (0 : Fin (m + 1) → ℕ) from
        funext fun _ => mul_zero p, coeff_zero_mul_eq, coeff_dworkThetaSeries,
      DworkSpace.coeff_restrict]
    simp
  rw [hLHS, hRHS] at hK
  rw [TateDisk.evalZero_apply]
  exact mul_right_cancel₀ hc_ne (by rw [one_mul]; exact hK.symm)

private lemma evalZero_shift_intertwine {p : ℕ} [Fact p.Prime] {m : ℕ} {c : ℂ_[p]}
    (M : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ_[p])
    (hcomm : ∀ i j, c * ∑ k, jordanShiftMatrix ℂ_[p] (m + 1) i k * M k j =
      ∑ k, M i k * jordanShiftMatrix ℂ_[p] (m + 1) k j)
    (h00 : M 0 0 = 1) :
    (∀ i j : Fin (m + 1), i < j → M i j = 0) ∧ (∀ i : Fin (m + 1), M i i = c ^ i.val) := by
  have hstep_zero : ∀ (j : Fin (m + 1)) (hj : j.val < m), M 0 ⟨j.val + 1, by omega⟩ = 0 := by
    intro j hj
    have h := hcomm 0 j
    have hL : ∑ k : Fin (m + 1), jordanShiftMatrix ℂ_[p] (m + 1) 0 k * M k j = 0 :=
      Finset.sum_eq_zero fun k _ => by simp [jordanShiftMatrix_apply]
    have hR : ∑ k : Fin (m + 1), M 0 k * jordanShiftMatrix ℂ_[p] (m + 1) k j =
        M 0 ⟨j.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (m + 1))]
      · simp [jordanShiftMatrix_apply]
      · intro k _ hk
        simp [jordanShiftMatrix_apply, show k.val ≠ j.val + 1 from fun h => hk (Fin.ext h)]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hL, mul_zero, hR] at h; exact h.symm
  have hstep_succ : ∀ (i j : Fin (m + 1)) (hi : i.val < m) (hj : j.val < m),
      M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ = c * M i j := by
    intro i j hi hj
    have h := hcomm ⟨i.val + 1, by omega⟩ j
    have hL : ∑ k : Fin (m + 1),
        jordanShiftMatrix ℂ_[p] (m + 1) ⟨i.val + 1, by omega⟩ k * M k j = M i j := by
      rw [Finset.sum_eq_single i]
      · simp [jordanShiftMatrix_apply]
      · intro k _ hk
        have hne : i.val ≠ k.val := fun heq => hk (Fin.ext heq.symm)
        simp [jordanShiftMatrix_apply, hne]
      · exact fun h => absurd (Finset.mem_univ _) h
    have hR : ∑ k : Fin (m + 1),
        M ⟨i.val + 1, by omega⟩ k * jordanShiftMatrix ℂ_[p] (m + 1) k j =
        M ⟨i.val + 1, by omega⟩ ⟨j.val + 1, by omega⟩ := by
      rw [Finset.sum_eq_single (⟨j.val + 1, by omega⟩ : Fin (m + 1))]
      · simp [jordanShiftMatrix_apply]
      · intro k _ hk
        simp [jordanShiftMatrix_apply, show k.val ≠ j.val + 1 from fun h => hk (Fin.ext h)]
      · exact fun h => absurd (Finset.mem_univ _) h
    rw [hL, hR] at h; exact h.symm
  constructor
  · intro i j hij
    have hrec : ∀ (a b : ℕ) (ha : a < m + 1) (hb : b < m + 1), a < b →
        M ⟨a, ha⟩ ⟨b, hb⟩ = 0 := by
      intro a; induction a with
      | zero =>
          intro b _ hb hab
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          exact hstep_zero ⟨b', by omega⟩ (by dsimp; omega)
      | succ a ih =>
          intro b ha hb hab
          obtain ⟨b', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
          rw [hstep_succ ⟨a, by omega⟩ ⟨b', by omega⟩ (by dsimp; omega) (by dsimp; omega),
            ih b' (by omega) (by omega) (by omega), mul_zero]
    exact hrec i.val j.val i.isLt j.isLt hij
  · intro i
    have hrec : ∀ (a : ℕ) (ha : a < m + 1), M ⟨a, ha⟩ ⟨a, ha⟩ = c ^ a := by
      intro a; induction a with
      | zero => intro _; simpa using h00
      | succ a ih =>
          intro ha
          rw [hstep_succ ⟨a, by omega⟩ ⟨a, by omega⟩ (by dsimp; omega) (by dsimp; omega),
            ih (by omega), pow_succ']
    exact hrec i.val i.isLt

private lemma dworkFrobMatrixP_evalZero_comm (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    (i j : Fin (m + 1)) :
    (p : ℂ_[p]) * ∑ k : Fin (m + 1),
        jordanShiftMatrix ℂ_[p] (m + 1) i k * TateDisk.evalZero (dworkFrobMatrixP p m s k j) =
      ∑ k : Fin (m + 1),
        TateDisk.evalZero (dworkFrobMatrixP p m s i k) * jordanShiftMatrix ℂ_[p] (m + 1) k j := by
  have h := congr_arg TateDisk.evalZero (dworkFrobMatrixP_ode p m s i j)
  have hD0 : TateDisk.evalZero (TateDisk.D (dworkFrobMatrixP p m s i j)) = 0 := by
    simp [TateDisk.evalZero_apply]
  simp only [map_add, hD0, zero_add, map_smul, map_sum, map_mul, smul_eq_mul] at h
  have hfrob0 : ∀ k : Fin (m + 1),
      TateDisk.evalZero (TateDisk.frob p (Fact.out : p.Prime).pos
        (dworkConnMatrixAtPow p m s i k)) = jordanShiftMatrix ℂ_[p] (m + 1) i k := fun k => by
    rw [TateDisk.evalZero_apply, TateDisk.coeff_frob,
      ite_eq_left_iff.mpr (fun hn => absurd (dvd_zero p) hn), Nat.zero_div,
      ← TateDisk.evalZero_apply, dworkConnMatrixAtPow_evalZero]
  have hres0 : ∀ k : Fin (m + 1),
      TateDisk.evalZero (TateDisk.restrict (dworkRadius_dworkC_le_pow p m)
        (dworkConnMatrixAtPow p m s k j)) = jordanShiftMatrix ℂ_[p] (m + 1) k j := fun k => by
    rw [TateDisk.evalZero_apply, TateDisk.coeff_restrict, ← TateDisk.evalZero_apply,
      dworkConnMatrixAtPow_evalZero]
  simp_rw [hfrob0, hres0] at h
  exact h

/-- `A_p^s(0)` is strictly lower-triangular: `(A_p^s(0))_{i, j} = 0` for `i < j`. -/
theorem dworkFrobMatrixP_evalZero_eq_zero_of_lt (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {i j : Fin (m + 1)} (hij : i < j) :
    TateDisk.evalZero (dworkFrobMatrixP p m s i j) = 0 :=
  (evalZero_shift_intertwine ((dworkFrobMatrixP p m s).map TateDisk.evalZero)
    (dworkFrobMatrixP_evalZero_comm p m s) (dworkFrobMatrixP_evalZero_zero_zero p m s)).1 i j hij

/-- Diagonal entries of `A_p^s(0)` are `(1, p, …, p^m)`. -/
theorem dworkFrobMatrixP_evalZero_diag (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (i : Fin (m + 1)) :
    TateDisk.evalZero (dworkFrobMatrixP p m s i i) = (p : ℂ_[p]) ^ i.val :=
  (evalZero_shift_intertwine ((dworkFrobMatrixP p m s).map TateDisk.evalZero)
    (dworkFrobMatrixP_evalZero_comm p m s) (dworkFrobMatrixP_evalZero_zero_zero p m s)).2 i

lemma dworkFrobMatrixP_evalZero_isLowerTriangular (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    ((dworkFrobMatrixP p m s).map TateDisk.evalZero).IsLowerTriangular :=
  fun _ _ hij => dworkFrobMatrixP_evalZero_eq_zero_of_lt p m s hij

theorem dworkFrobMatrixP_evalZero_det (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    ((dworkFrobMatrixP p m s).map TateDisk.evalZero).det =
      ∏ i : Fin (m + 1), (p : ℂ_[p]) ^ i.val := by
  rw [Matrix.det_of_isLowerTriangular _ (dworkFrobMatrixP_evalZero_isLowerTriangular p m s)]
  exact Finset.prod_congr rfl fun i _ => dworkFrobMatrixP_evalZero_diag p m s i

theorem dworkFrobMatrixP_evalZero_det_ne_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    ((dworkFrobMatrixP p m s).map TateDisk.evalZero).det ≠ 0 := by
  rw [dworkFrobMatrixP_evalZero_det]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero i.val (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero)

end FrobMatrixP

/-! ### Part 3: `q = p^d`-Frobenius Matrix `dworkFrobMatrixQ`, Iterates, and Trace Bridge -/

section FrobMatrixQ

/-- The `p^d`-Frobenius matrix `A_{p^d}^s(t) = A_p^s(t^{p^{d-1}}) ⋯ A_p^s(t)` over
`TateDisk p (dworkRadiusQ p m d)`. -/
def dworkFrobMatrixQ (p : ℕ) [Fact p.Prime] (m : ℕ) (s : ℤˣ) :
    (d : ℕ) → Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (dworkRadiusQ p m d))
  | 0 => 1
  | 1 => dworkFrobMatrixP p m s
  | d + 2 =>
      (dworkFrobMatrixQ p m s (d + 1)).map
          (tateFrobRes p (Fact.out : p.Prime).pos
            (dworkRadiusQ_succ_pow_le p m (Nat.succ_pos d))) *
        (dworkFrobMatrixP p m s).map
          (TateDisk.restrict (dworkRadiusQ_le_one p m (d + 2)))

@[simp] lemma dworkFrobMatrixQ_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkFrobMatrixQ p m s 0 = 1 := rfl

@[simp] lemma dworkFrobMatrixQ_one (p m : ℕ) [Fact p.Prime] (s : ℤˣ) :
    dworkFrobMatrixQ p m s 1 = dworkFrobMatrixP p m s := rfl

lemma dworkFrobMatrixQ_succ (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d) :
    dworkFrobMatrixQ p m s (d + 1) =
      (dworkFrobMatrixQ p m s d).map
          (tateFrobRes p (Fact.out : p.Prime).pos (dworkRadiusQ_succ_pow_le p m hd)) *
        (dworkFrobMatrixP p m s).map
          (TateDisk.restrict (dworkRadiusQ_le_one p m (d + 1))) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : d ≠ 0); rfl

/-- Multiplicative cocycle law `A_{p^{d₁ + d₂}}^s(t) = A_{p^{d₁}}^s(t^{p^{d₂}}) * A_{p^{d₂}}^s(t)`
for `1 ≤ d₁, 1 ≤ d₂`. -/
theorem dworkFrobMatrixQ_add (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d₁ d₂ : ℕ}
    (hd₁ : 1 ≤ d₁) (hd₂ : 1 ≤ d₂) :
    dworkFrobMatrixQ p m s (d₁ + d₂) =
      (dworkFrobMatrixQ p m s d₁).map
          (tateFrobRes (p ^ d₂) (Nat.pow_pos (Fact.out : p.Prime).pos)
            (dworkRadiusQ_add_pow_le p m hd₁)) *
        (dworkFrobMatrixQ p m s d₂).map
          (TateDisk.restrict (dworkRadiusQ_antitone p m hd₂ (Nat.le_add_left d₂ d₁))) := by
  have hp : p.Prime := Fact.out
  induction d₂ with
  | zero => omega
  | succ d₂ ih =>
      cases d₂ with
      | zero =>
          rw [dworkFrobMatrixQ_succ p m s hd₁, dworkFrobMatrixQ_one]
          congr 1; ext i j k; simp [pow_one]
      | succ d₂ =>
          have hd₂' : 1 ≤ d₂ + 1 := Nat.succ_pos d₂
          have h12 : 1 ≤ d₁ + (d₂ + 1) := by omega
          change dworkFrobMatrixQ p m s ((d₁ + (d₂ + 1)) + 1) = _
          rw [dworkFrobMatrixQ_succ p m s h12, ih hd₂', dworkFrobMatrixQ_succ p m s hd₂']
          have hmap1 : ∀ (A B : Matrix (Fin (m + 1)) (Fin (m + 1))
              (TateDisk p (dworkRadiusQ p m (d₁ + (d₂ + 1))))),
              (A * B).map (tateFrobRes p hp.pos (dworkRadiusQ_succ_pow_le p m h12)) =
                A.map (tateFrobRes p hp.pos (dworkRadiusQ_succ_pow_le p m h12)) *
                  B.map (tateFrobRes p hp.pos (dworkRadiusQ_succ_pow_le p m h12)) := fun _ _ => by
            ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
          have hmap2 : ∀ (A B : Matrix (Fin (m + 1)) (Fin (m + 1))
              (TateDisk p (dworkRadiusQ p m (d₂ + 2)))),
              (A * B).map (TateDisk.restrict
                (dworkRadiusQ_antitone p m (by omega : 1 ≤ d₂ + 2)
                  (Nat.le_add_left (d₂ + 2) d₁))) =
                A.map (TateDisk.restrict
                  (dworkRadiusQ_antitone p m (by omega : 1 ≤ d₂ + 2)
                    (Nat.le_add_left (d₂ + 2) d₁))) *
                B.map (TateDisk.restrict
                  (dworkRadiusQ_antitone p m (by omega : 1 ≤ d₂ + 2)
                    (Nat.le_add_left (d₂ + 2) d₁))) :=
            fun _ _ => by ext i j; simp [Matrix.mul_apply, map_sum, map_mul]
          rw [hmap1, hmap2, Matrix.mul_assoc]
          congr 1
          refine Matrix.ext fun i j => ?_
          simp only [Matrix.map_apply]
          have hpow : p * p ^ (d₂ + 1) = p ^ (d₂ + 2) := (pow_succ' p (d₂ + 1)).symm
          rw [tateFrobRes_comp hp.pos (Nat.pow_pos hp.pos)
            (dworkRadiusQ_succ_pow_le p m h12) (dworkRadiusQ_add_pow_le p m hd₁)
            (by rw [hpow]; exact dworkRadiusQ_add_pow_le p m hd₁)]
          exact TateDisk.ext fun k => by simp [hpow]

/-- Exact `q = p^d`-Frobenius ODE
`D(A_q^s) + q • frob_q(G^s) * A_q^s = A_q^s * restrict(G^s)` for `1 ≤ d`. -/
theorem dworkFrobMatrixQ_ode (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ} (hd : 1 ≤ d)
    (i j : Fin (m + 1)) :
    TateDisk.D (dworkFrobMatrixQ p m s d i j) +
      ((p ^ d : ℕ) : ℂ_[p]) • ∑ k : Fin (m + 1),
        tateFrobRes (p ^ d) (Nat.pow_pos (Fact.out : p.Prime).pos)
            (dworkRadiusQ_pow_le p m hd)
            (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s i k) *
          dworkFrobMatrixQ p m s d k j =
    ∑ k : Fin (m + 1),
      dworkFrobMatrixQ p m s d i k *
        TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m d)
          (dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s k j) := by
  have hp : p.Prime := Fact.out
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          refine TateDisk.ext fun n => ?_
          have hq1 : ∀ a b k, (dworkFrobMatrixQ p m s (0 + 1) a b).coeff k =
              (dworkFrobMatrixP p m s a b).coeff k := fun _ _ _ => rfl
          have h1 := congr_arg (fun x => x.coeff n) (dworkFrobMatrixP_ode p m s i j)
          simpa only [TateDisk.coeff_add, TateDisk.coeff_smul, TateDisk.coeff_sum,
            TateDisk.coeff_mul, TateDisk.coeff_D, coeff_tateFrobRes, TateDisk.coeff_frob,
            TateDisk.coeff_restrict, dworkConnMatrixAtPow, pow_one, Nat.zero_add, hq1] using h1
      | succ d =>
          have hd' : 1 ≤ d + 1 := Nat.succ_pos d
          let F := tateFrobRes (p := p) p hp.pos (dworkRadiusQ_succ_pow_le p m hd')
          let R := TateDisk.restrict (p := p) (dworkRadiusQ_le_one p m (d + 2))
          let Aq : Fin (m + 1) → Fin (m + 1) → TateDisk p (dworkRadiusQ p m (d + 1)) :=
            fun a b => dworkFrobMatrixQ p m s (d + 1) a b
          let Ap : Fin (m + 1) → Fin (m + 1) →
              TateDisk p (dworkRadius p (m + 1) (dworkC p)) :=
            fun a b => dworkFrobMatrixP p m s a b
          let G : Fin (m + 1) → Fin (m + 1) →
              TateDisk p (dworkRadius p (m + 1) ((p : ℝ) * dworkC p)) :=
            fun a b => dworkConnMatrix dworkB_le_p_mul_dworkC le_rfl s a b
          have hAqp : ∀ a b, dworkFrobMatrixQ p m s (d + 2) a b =
              ∑ l : Fin (m + 1), F (Aq a l) * R (Ap l b) := fun a b => by
            rw [dworkFrobMatrixQ_succ p m s hd']; rfl
          have hDF : ∀ a l,
              TateDisk.D (F (Aq a l)) =
                (p : ℂ_[p]) • (∑ k, F (Aq a k) * F (TateDisk.restrict
                    (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G k l))) -
                ((p ^ (d + 2) : ℕ) : ℂ_[p]) • (∑ k,
                  tateFrobRes (p ^ (d + 2)) (Nat.pow_pos hp.pos)
                    (dworkRadiusQ_pow_le p m (Nat.succ_pos _)) (G a k) * F (Aq k l)) := by
            intro a l
            have hih : F (TateDisk.D (Aq a l)) +
                ((p ^ (d + 1) : ℕ) : ℂ_[p]) • ∑ k : Fin (m + 1),
                  F (tateFrobRes (p ^ (d + 1)) (Nat.pow_pos hp.pos)
                    (dworkRadiusQ_pow_le p m hd') (G a k)) * F (Aq k l) =
                ∑ k : Fin (m + 1), F (Aq a k) * F (TateDisk.restrict
                  (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G k l)) := by
              simpa only [map_add, map_smul, map_sum, map_mul] using congr_arg F (ih hd' a l)
            rw [D_tateFrobRes]
            have hcomp : ∀ k, F (tateFrobRes (p ^ (d + 1)) (Nat.pow_pos hp.pos)
                (dworkRadiusQ_pow_le p m hd') (G a k)) =
                tateFrobRes (p ^ (d + 2)) (Nat.pow_pos hp.pos)
                  (dworkRadiusQ_pow_le p m (Nat.succ_pos _)) (G a k) := fun k => by
              have hpow : p * p ^ (d + 1) = p ^ (d + 2) := (pow_succ' p (d + 1)).symm
              rw [tateFrobRes_comp hp.pos (Nat.pow_pos hp.pos)
                (dworkRadiusQ_succ_pow_le p m hd') (dworkRadiusQ_pow_le p m hd')
                (by rw [hpow]; exact dworkRadiusQ_pow_le p m (Nat.succ_pos _))]
              ext n; simp [hpow]
            simp_rw [hcomp] at hih
            have hsub := congr_arg (fun x => (p : ℂ_[p]) • x) (eq_sub_of_add_eq hih)
            rw [smul_sub, smul_smul, ← Nat.cast_mul, ← pow_succ'] at hsub
            exact hsub
          have hDR : ∀ l b,
              TateDisk.D (R (Ap l b)) =
                (∑ k, R (Ap l k) * TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 2))
                  (G k b)) -
                (p : ℂ_[p]) • (∑ k,
                  F (TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G l k)) *
                    R (Ap k b)) := fun l b => by
            have hode := congr_arg R (dworkFrobMatrixP_ode p m s l b)
            have hRD : R (TateDisk.D (dworkFrobMatrixP p m s l b)) =
                TateDisk.D (R (Ap l b)) := by ext k; simp [R, Ap]
            simp only [map_add, map_smul, map_sum, map_mul, hRD] at hode
            have hRG1 : ∀ k, R (TateDisk.frob p hp.pos (dworkConnMatrixAtPow p m s l k)) =
                F (TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G l k)) :=
              fun k => by ext n; simp [R, F, dworkConnMatrixAtPow, G]
            have hRG2 : ∀ k, R (TateDisk.restrict (dworkRadius_dworkC_le_pow p m)
                (dworkConnMatrixAtPow p m s k b)) =
                TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 2)) (G k b) :=
              fun k => by ext n; simp [R, dworkConnMatrixAtPow, G]
            simp_rw [hRG1, hRG2] at hode
            exact eq_sub_of_add_eq hode
          rw [hAqp i j, map_sum]
          simp_rw [TateDisk.D_mul, hDF, hDR, sub_mul, mul_sub, Finset.sum_add_distrib,
            Finset.sum_sub_distrib]
          have hcancel :
              (∑ l : Fin (m + 1), (p : ℂ_[p]) • (∑ k, F (Aq i k) *
                F (TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G k l))) *
                  R (Ap l j)) =
              (∑ l : Fin (m + 1), F (Aq i l) * ((p : ℂ_[p]) • ∑ k,
                F (TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1)) (G l k)) *
                  R (Ap k j))) := by
            simp_rw [smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum,
              Finset.smul_sum, mul_assoc]
            exact Finset.sum_comm
          have hleft2 :
              (∑ l : Fin (m + 1), ((p ^ (d + 2) : ℕ) : ℂ_[p]) • (∑ k,
                tateFrobRes (p ^ (d + 2)) (Nat.pow_pos hp.pos)
                  (dworkRadiusQ_pow_le p m (Nat.succ_pos _)) (G i k) * F (Aq k l)) *
                    R (Ap l j)) =
              ((p ^ (d + 2) : ℕ) : ℂ_[p]) • ∑ k : Fin (m + 1),
                tateFrobRes (p ^ (d + 2)) (Nat.pow_pos hp.pos)
                  (dworkRadiusQ_pow_le p m (Nat.succ_pos _)) (G i k) *
                  dworkFrobMatrixQ p m s (d + 2) k j := by
            simp_rw [hAqp, smul_mul_assoc, Finset.sum_mul, Finset.mul_sum, ← Finset.smul_sum,
              mul_assoc]
            congr 1; exact Finset.sum_comm
          have hright :
              (∑ l : Fin (m + 1), F (Aq i l) * ∑ k, R (Ap l k) *
                TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 2)) (G k j)) =
              ∑ k : Fin (m + 1), dworkFrobMatrixQ p m s (d + 2) i k *
                TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 2)) (G k j) := by
            simp_rw [hAqp, Finset.sum_mul, Finset.mul_sum, mul_assoc]
            exact Finset.sum_comm
          rw [hcancel, hleft2, hright]; abel

/-- `A_{p^d}^s(0) = (A_p^s(0))^d` for all `d : ℕ`. -/
lemma dworkFrobMatrixQ_evalZero_eq_pow (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ) :
    (dworkFrobMatrixQ p m s d).map TateDisk.evalZero =
      ((dworkFrobMatrixP p m s).map TateDisk.evalZero) ^ d := by
  induction d with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ d ih =>
      cases d with
      | zero => rw [show (0 + 1 : ℕ) = 1 from rfl, dworkFrobMatrixQ_one, pow_one] ; rfl
      | succ d =>
          rw [dworkFrobMatrixQ_succ p m s (Nat.succ_pos d), pow_succ, ← ih]
          ext i j; simp [Matrix.mul_apply, map_sum, map_mul, TateDisk.evalZero_apply]

theorem dworkFrobMatrixQ_evalZero_eq_zero_of_lt (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ)
    {i j : Fin (m + 1)} (hij : i < j) :
    TateDisk.evalZero (dworkFrobMatrixQ p m s d i j) = 0 := by
  have h := ((dworkFrobMatrixP_evalZero_isLowerTriangular p m s).pow d) hij
  rw [← dworkFrobMatrixQ_evalZero_eq_pow] at h
  exact h

theorem dworkFrobMatrixQ_evalZero_diag (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ)
    (i : Fin (m + 1)) :
    TateDisk.evalZero (dworkFrobMatrixQ p m s d i i) = ((p ^ d : ℕ) : ℂ_[p]) ^ i.val := by
  have hdiag : ∀ k : ℕ, (((dworkFrobMatrixP p m s).map TateDisk.evalZero) ^ k) i i =
      ((p ^ k : ℕ) : ℂ_[p]) ^ i.val := by
    intro k; induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single i]
        · rw [ih, Matrix.map_apply, dworkFrobMatrixP_evalZero_diag, pow_succ, Nat.cast_mul, mul_pow]
        · intro l _ hli
          rcases lt_or_gt_of_ne hli with hlt | hgt
          · rw [Matrix.map_apply, dworkFrobMatrixP_evalZero_eq_zero_of_lt p m s hlt, mul_zero]
          · have h1 : (((dworkFrobMatrixP p m s).map TateDisk.evalZero) ^ k) i l = 0 := by
              rw [← dworkFrobMatrixQ_evalZero_eq_pow]
              exact dworkFrobMatrixQ_evalZero_eq_zero_of_lt p m s k hgt
            rw [h1, zero_mul]
        · exact fun h => absurd (Finset.mem_univ i) h
  have h := hdiag d
  rw [← dworkFrobMatrixQ_evalZero_eq_pow] at h
  exact h

lemma dworkFrobMatrixQ_evalZero_isLowerTriangular (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ) :
    ((dworkFrobMatrixQ p m s d).map TateDisk.evalZero).IsLowerTriangular :=
  fun _ _ hij => dworkFrobMatrixQ_evalZero_eq_zero_of_lt p m s d hij

theorem dworkFrobMatrixQ_evalZero_det (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ) :
    ((dworkFrobMatrixQ p m s d).map TateDisk.evalZero).det =
      ∏ i : Fin (m + 1), ((p ^ d : ℕ) : ℂ_[p]) ^ i.val := by
  rw [Matrix.det_of_isLowerTriangular _ (dworkFrobMatrixQ_evalZero_isLowerTriangular p m s d)]
  exact Finset.prod_congr rfl fun i _ => dworkFrobMatrixQ_evalZero_diag p m s d i

theorem dworkFrobMatrixQ_evalZero_det_ne_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ) :
    ((dworkFrobMatrixQ p m s d).map TateDisk.evalZero).det ≠ 0 := by
  rw [dworkFrobMatrixQ_evalZero_det]
  exact Finset.prod_ne_zero_iff.mpr fun i _ =>
    pow_ne_zero i.val (Nat.cast_ne_zero.mpr (Nat.pow_pos (Fact.out : p.Prime).pos).ne')

/-- Exact `p^d`-component coordinate decomposition of `dworkFrobMatrixQ` in terms of
`dworkAlphaQShift` (bridge to the Dwork trace formula on Teichmüller fibers). -/
theorem dworkFrobMatrixQ_eq_sum_cyclicCoord (p m : ℕ) [Fact p.Prime] (s : ℤˣ) {d : ℕ}
    (hd : 1 ≤ d) (i j : Fin (m + 1)) :
    dworkFrobMatrixQ p m s d i j =
      ∑ r : Fin (p ^ d),
        TateDisk.T ^ r.val *
          tateFrobRes (p ^ d) (Nat.pow_pos (Fact.out : p.Prime).pos)
            (dworkRadiusQ_pow_le p m hd)
            (cyclicCoord dworkB_le_p_mul_dworkC le_rfl s i
              (dworkAlphaQShift p m s hd r.val
                (cyclicBasis dworkB_le_p_mul_dworkC le_rfl s j))) := by
  have hp : p.Prime := Fact.out
  let hlo : dworkB p ≤ (p : ℝ) * dworkC p := dworkB_le_p_mul_dworkC
  let hhi : (p : ℝ) * dworkC p ≤ (p : ℝ) * dworkC p := le_rfl
  let f := cyclicBasis (m := m) hlo hhi s
  induction d generalizing i j with
  | zero => omega
  | succ d ih =>
      cases d with
      | zero =>
          change dworkFrobMatrixP p m s i j = _
          rw [dworkFrobMatrixP]
          refine Finset.sum_nbij'
            (fun r : Fin p => (⟨r.val, by simpa only [pow_one] using r.isLt⟩ : Fin (p ^ 1)))
            (fun r : Fin (p ^ 1) => (⟨r.val, by simpa only [pow_one] using r.isLt⟩ : Fin p))
            (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
            (fun _ _ => Fin.ext rfl) (fun _ _ => Fin.ext rfl) fun r _ => ?_
          dsimp only; rw [dworkAlphaQShift_one]
          congr 1
          exact TateDisk.ext fun n => by
            change (if p ∣ n then
                (cyclicCoord hlo hhi s i (dworkAlphaPShift p m s r.val (f j))).coeff (n / p)
              else 0) =
              (if p ^ (0 + 1) ∣ n then
                (cyclicCoord hlo hhi s i (dworkAlphaPShift p m s r.val (f j))).coeff
                  (n / p ^ (0 + 1))
              else 0)
            simp only [Nat.zero_add, pow_one]
      | succ d =>
          have hd' : 1 ≤ d + 1 := Nat.succ_pos d
          have hpd : 0 < p ^ (d + 1) := Nat.pow_pos hp.pos
          let F := tateFrobRes (p := p) p hp.pos (dworkRadiusQ_succ_pow_le p m hd')
          let R := TateDisk.restrict (p := p) (dworkRadiusQ_le_one p m (d + 2))
          rw [dworkFrobMatrixQ_succ p m s hd', Matrix.mul_apply]
          have hstep : ∀ (v : Fin (p ^ (d + 1))) (u : Fin p),
              cyclicCoord hlo hhi s i
                (dworkAlphaQShift p m s (Nat.succ_pos (d + 1)) (p * v.val + u.val) (f j)) =
              ∑ k : Fin (m + 1),
                ∑ w : Fin (p ^ (d + 1)),
                  let a := TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1))
                    (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j)))
                  let cw := TateDisk.restrict (le_of_eq (dworkRadiusQ_pow_eq p m hd').symm)
                    (tateUShift (p ^ (d + 1)) hpd w.val a)
                  if h : w.val ≤ v.val then
                    cw * cyclicCoord hlo hhi s i
                      (dworkAlphaQShift p m s hd' (v.val - w.val) (f k))
                  else
                    TateDisk.T * cw * cyclicCoord hlo hhi s i
                      (dworkAlphaQShift p m s hd' (p ^ (d + 1) + v.val - w.val) (f k)) := by
            intro v u
            rw [dworkAlphaQShift_succ_comp p m s hd' v.val u.isLt, ContinuousLinearMap.comp_apply]
            have hKeq : koszulProj hlo hhi s
                (dworkAlphaQShift p m s hd' v.val (dworkAlphaPShift p m s u.val (f j))) =
                koszulProj hlo hhi s
                  (dworkAlphaQShift p m s hd' v.val
                    (∑ k : Fin (m + 1),
                      DworkSpace.ofTateDisk
                        (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j))) * f k)) := by
              rw [← koszulProj_dworkAlphaQShift_koszulProj p m s hd' v.isLt]
              congr 2
              exact koszulProj_eq_sum_cyclicBasis hlo hhi s _
            rw [← cyclicCoord_koszulProj hlo hhi s i, hKeq, cyclicCoord_koszulProj,
              map_sum, map_sum]
            refine Finset.sum_congr rfl fun k _ => ?_
            let ak : TateDisk p (dworkRadius p (m + 1) (dworkCQ p (d + 1))) :=
              TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1))
                (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j)))
            have hmul_eq : dworkAlphaQShift p m s hd' v.val
                (DworkSpace.ofTateDisk
                  (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j))) * f k) =
                DworkSpace.restrict (le_of_eq (pow_mul_dworkCQ p hd').symm)
                  (dworkUpShift (p ^ (d + 1)) hpd v.val
                    (DworkSpace.ofTateDisk ak *
                      (dworkThetaSeriesQ p (m + 1) s (d + 1) *
                        DworkSpace.restrict (dworkCQ_le_p_mul_dworkC p (d + 1)) (f k)))) := by
              ext z
              simp only [coeff_dworkAlphaQShift, DworkSpace.coeff_restrict, coeff_dworkUpShift,
                map_mul (DworkSpace.restrict _), DworkSpace.restrict_ofTateDisk]
              congr 1; exact mul_left_comm _ _ _
            rw [hmul_eq, dworkUpShift_mul_ofTateDisk hpd v.isLt, map_sum, map_sum]
            refine Finset.sum_congr rfl fun w _ => ?_
            split_ifs <;>
              (rw [map_mul (DworkSpace.restrict _), DworkSpace.restrict_ofTateDisk,
                cyclicCoord_mul_ofTateDisk]; congr 1)
          have hrhs_split :
              (∑ r : Fin (p ^ (d + 2)),
                TateDisk.T ^ r.val *
                  tateFrobRes (p ^ (d + 2)) (Nat.pow_pos hp.pos)
                    (dworkRadiusQ_pow_le p m (Nat.succ_pos (d + 1)))
                    (cyclicCoord hlo hhi s i
                      (dworkAlphaQShift p m s (Nat.succ_pos (d + 1)) r.val (f j)))) =
              ∑ u : Fin p, TateDisk.T ^ u.val *
                F (∑ v : Fin (p ^ (d + 1)),
                  TateDisk.T ^ v.val *
                    tateFrobRes (p ^ (d + 1)) hpd (dworkRadiusQ_pow_le p m hd')
                      (cyclicCoord hlo hhi s i
                        (dworkAlphaQShift p m s (Nat.succ_pos (d + 1))
                          (p * v.val + u.val) (f j)))) := by
            have hFT : F TateDisk.T = TateDisk.T ^ p :=
              tateFrobRes_T p hp.pos (dworkRadiusQ_succ_pow_le p m hd')
            simp_rw [map_sum, map_mul, map_pow, hFT, Finset.mul_sum]
            rw [← Finset.sum_product']
            refine Finset.sum_nbij'
              (fun r : Fin (p ^ (d + 2)) =>
                ((⟨r.val % p, Nat.mod_lt r.val hp.pos⟩ : Fin p),
                 (⟨r.val / p, Nat.div_lt_of_lt_mul (by simpa [pow_succ'] using r.isLt)⟩ :
                    Fin (p ^ (d + 1)))))
              (fun uv : Fin p × Fin (p ^ (d + 1)) =>
                ⟨p * uv.2.val + uv.1.val, by
                  have h1 : p * uv.2.val + uv.1.val < p * uv.2.val + p := by
                      have := uv.1.isLt; omega
                  have h2 : p * uv.2.val + p ≤ p * p ^ (d + 1) := by
                    calc p * uv.2.val + p = p * (uv.2.val + 1) := by ring
                      _ ≤ p * p ^ (d + 1) := Nat.mul_le_mul_left p uv.2.isLt
                  exact (h1.trans_le h2).trans_eq (pow_succ' p (d + 1)).symm⟩)
              (fun _ _ => Finset.mem_univ _) (fun _ _ => Finset.mem_univ _)
              (fun r _ => Fin.ext (by dsimp; exact Nat.div_add_mod r.val p))
              (fun uv _ => Prod.ext
                (Fin.ext (by dsimp; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt uv.1.isLt]))
                (Fin.ext (by
                  dsimp; rw [Nat.mul_add_div hp.pos, Nat.div_eq_of_lt uv.1.isLt, add_zero])))
              (fun r _ => by
                dsimp
                have hdm : p * (r.val / p) + r.val % p = r.val := Nat.div_add_mod r.val p
                rw [hdm, ← pow_mul, ← mul_assoc, ← pow_add,
                  show r.val % p + p * (r.val / p) = r.val by omega]
                congr 1
                have hpow : p * p ^ (d + 1) = p ^ (d + 2) := (pow_succ' p (d + 1)).symm
                rw [tateFrobRes_comp hp.pos hpd (dworkRadiusQ_succ_pow_le p m hd')
                  (dworkRadiusQ_pow_le p m hd')
                  (by rw [hpow]; exact dworkRadiusQ_pow_le p m (Nat.succ_pos (d + 1)))]
                ext q; simp [hpow])
          rw [hrhs_split]
          have hinner : ∀ u : Fin p,
              (∑ v : Fin (p ^ (d + 1)),
                TateDisk.T ^ v.val *
                  tateFrobRes (p ^ (d + 1)) hpd (dworkRadiusQ_pow_le p m hd')
                    (cyclicCoord hlo hhi s i
                      (dworkAlphaQShift p m s (Nat.succ_pos (d + 1)) (p * v.val + u.val) (f j)))) =
              ∑ k : Fin (m + 1),
                dworkFrobMatrixQ p m s (d + 1) i k *
                  TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1))
                    (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j))) := by
            intro u
            simp_rw [hstep _ u, map_sum, Finset.mul_sum]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun k _ => ?_
            set a := TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1))
              (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j)))
            set c : Fin (p ^ (d + 1)) →
                TateDisk p (PosReal.pow (dworkRadiusQ p m (d + 1)) (p ^ (d + 1))) :=
              fun v => TateDisk.restrict (dworkRadiusQ_pow_le p m hd')
                (cyclicCoord hlo hhi s i (dworkAlphaQShift p m s hd' v.val (f k)))
            have hprod : dworkFrobMatrixQ p m s (d + 1) i k * a =
                ∑ v : Fin (p ^ (d + 1)), TateDisk.T ^ v.val * TateDisk.frob (p ^ (d + 1)) hpd
                  (∑ w : Fin (p ^ (d + 1)),
                    if h : w.val ≤ v.val then
                      tateUShift (p ^ (d + 1)) hpd w.val a * c ⟨v.val - w.val, by omega⟩
                    else
                      TateDisk.T * tateUShift (p ^ (d + 1)) hpd w.val a *
                        c ⟨p ^ (d + 1) + v.val - w.val, by omega⟩) := by
              rw [ih hd' i k, mul_comm, ← sum_T_pow_mul_frob_conv (p ^ (d + 1)) hpd a c,
                ← tateDisk_eq_sum_frob_tateUShift (p ^ (d + 1)) hpd a]; rfl
            rw [hprod]
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.mul_sum, ← map_sum]
            congr 1; ext q; simp only [coeff_tateFrobRes, TateDisk.coeff_frob]
            split_ifs with hdiv
            · simp only [TateDisk.coeff_sum]
              refine Finset.sum_congr rfl fun w _ => by split_ifs <;> rfl
            · rfl
          simp_rw [hinner, map_sum, map_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp only [Matrix.map_apply, dworkFrobMatrixP, map_sum, map_mul, map_pow, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          have hRT : R (TateDisk.T : TateDisk p (dworkRadius p (m + 1) (dworkC p))) = TateDisk.T :=
            TateDisk.ext fun _ => rfl
          have heqF : F (TateDisk.restrict (dworkRadiusQ_le_p_mul_dworkC p m (d + 1))
              (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j)))) =
              R (tateFrobRes p hp.pos (dworkRadius_pow_dworkC_le p m)
                (cyclicCoord hlo hhi s k (dworkAlphaPShift p m s u.val (f j)))) := by
            ext q; simp [F, R]
          rw [hRT, heqF]; ring

/-- `r`-fold iterated `q`-Frobenius matrix `(A_q^s)^{(r)}(t) = A_{q^r}^s(t)` (`q = p^d`). -/
def dworkFrobMatrixQIter (p : ℕ) [Fact p.Prime] (m : ℕ) (s : ℤˣ) (d r : ℕ) :
    Matrix (Fin (m + 1)) (Fin (m + 1)) (TateDisk p (dworkRadiusQ p m (d * r))) :=
  dworkFrobMatrixQ p m s (d * r)

@[simp] lemma dworkFrobMatrixQIter_zero (p m : ℕ) [Fact p.Prime] (s : ℤˣ) (d : ℕ) :
    dworkFrobMatrixQIter p m s d 0 = 1 := by
  simp [dworkFrobMatrixQIter]

private lemma dworkFrobMatrixQ_eval_congr (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {d₁ d₂ : ℕ} (h : d₁ = d₂) (t₀ : ℂ_[p]) (ht₀_norm : ‖t₀‖ ≤ 1) :
    (dworkFrobMatrixQ p m s d₁).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m d₁).le)) =
      (dworkFrobMatrixQ p m s d₂).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m d₂).le)) := by
  subst h; rfl

/-- Evaluating `(A_q^s)^{(r)}` at a Teichmüller lift `t₀` (`t₀^(p^d) = t₀`) equals
`(A_q^s(t₀))^r`. -/
theorem dworkFrobMatrixQIter_eval_teichmuller (p m : ℕ) [Fact p.Prime] (s : ℤˣ)
    {d : ℕ} (hd : 1 ≤ d) (r : ℕ) {t₀ : ℂ_[p]} (ht₀ : t₀ ^ (p ^ d) = t₀)
    (ht₀_norm : ‖t₀‖ ≤ 1) :
    (dworkFrobMatrixQIter p m s d r).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m (d * r)).le)) =
      ((dworkFrobMatrixQ p m s d).map
        (TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m d).le))) ^ r := by
  have hp : p.Prime := Fact.out
  induction r with
  | zero => ext i j; simp [Matrix.one_apply]
  | succ r ih =>
      cases r with
      | zero =>
          rw [pow_one]
          exact dworkFrobMatrixQ_eval_congr p m s (mul_one d) t₀ ht₀_norm
      | succ r =>
          have hdr : 1 ≤ d * (r + 1) := Nat.mul_pos hd (Nat.succ_pos r)
          have hmul : d * (r + 2) = d * (r + 1) + d := by ring
          have heval : ∀ (a : TateDisk p (dworkRadiusQ p m (d * (r + 1)))),
              TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m (d * (r + 1) + d)).le)
                (tateFrobRes (p ^ d) (Nat.pow_pos hp.pos)
                  (dworkRadiusQ_add_pow_le p m hdr) a) =
              TateDisk.eval t₀ (ht₀_norm.trans (one_lt_dworkRadiusQ p m (d * (r + 1))).le) a := by
            intro a; rw [eval_tateFrobRes]; simp only [ht₀]
          refine (dworkFrobMatrixQ_eval_congr p m s hmul t₀ ht₀_norm).trans ?_
          rw [dworkFrobMatrixQ_add p m s hdr hd, pow_succ, ← ih]
          ext i j
          simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [heval]; rfl

end FrobMatrixQ

end Dwork

end
