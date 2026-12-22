module

public import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Defs
public import Mathlib.LinearAlgebra.Trace
public import Mathlib.RingTheory.TensorProduct.Finite
public import TauCeti.LinearAlgebra.JordanChevalley.Multiplicative

import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Functoriality
import PaperLib.LinearAlgebra.Jordan.JordanChevalley.Semisimple.Basic
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import TauCeti.LinearAlgebra.Charpoly.Quotient
import TauCeti.LinearAlgebra.Eigenspace.JointEigenvector.Exists

/-!
# Spectral Invariants and the Additive–Multiplicative Jordan–Chevalley Bridge

This module develops the spectral invariants of additive Jordan–Chevalley decompositions, the
algebraic equivalence between additive and multiplicative Jordan–Chevalley decompositions, and
contragredient and field-extension functoriality in `LinearMap.GeneralLinearGroup`:
1. Over any commutative ring `R`, if `IsNilpotent n`, `s.IsFinitelySemisimple`, and `Commute n s`,
   then `(n + s).maxGenEigenspace μ = s.eigenspace μ`, `(n + s).eigenspace μ = ker n ⊓
   s.eigenspace μ`, and `(n + s).HasEigenvalue μ ↔ s.HasEigenvalue μ`.
2. Without `[PerfectField K]`: invertibility (`IsUnit`, `Function.Bijective`) over any semiring,
   trace and power traces (`LinearMap.trace`) over reduced commutative rings, and characteristic
   polynomial (`LinearMap.charpoly`) and determinant (`LinearMap.det`) over arbitrary fields on
   finite-dimensional vector spaces.
3. Over any commutative ring `R`,
   `PaperLib.LinearMap.GeneralLinearGroup.IsMulJordanDecomposition` (with nontrivial witnesses on
   `ℚ × ℚ`) and `PaperLib.LinearMap.GeneralLinearGroup.addMulJordanDecompositionEquiv` bridging
   additive and multiplicative decompositions; over perfect fields, `coe_semisimplePart`,
   `nilpotentPart_coe_eq`, `coe_unipotentPart_eq`, `coe_unipotentPart_mem_adjoin`, and group `1`,
   `⁻¹`, `^ n`, `^ m` laws.
4. Extending `TauCeti.LinearAlgebra.JordanChevalley.*`, transpose, contragredient, and direct
   field-extension `baseChange` formulas on `LinearMap.GeneralLinearGroup`.

## Main declarations

* `PaperLib.Module.End.maxGenEigenspace_add_eq_eigenspace_of_isNilpotent_of_isFinitelySemisimple`,
  `PaperLib.Module.End.eigenspace_add_eq_ker_inf_eigenspace_of_isNilpotent_of_isFinitelySemisimple`,
  `PaperLib.Module.End.hasEigenvalue_add_iff_of_isNilpotent_of_isFinitelySemisimple`.
* `PaperLib.Module.End.isUnit_add_iff_of_isNilpotent_of_commute`,
  `PaperLib.Module.End.trace_add_of_isNilpotent`,
  `PaperLib.Module.End.trace_pow_add_of_isNilpotent_of_commute`,
  `PaperLib.Module.End.charpoly_add_of_isNilpotent_of_commute`,
  `PaperLib.Module.End.det_add_of_isNilpotent_of_commute`.
* `PaperLib.LinearMap.GeneralLinearGroup.IsMulJordanDecomposition`,
  `PaperLib.LinearMap.GeneralLinearGroup.addMulJordanDecompositionEquiv`,
  `PaperLib.LinearMap.GeneralLinearGroup.coe_semisimplePart`,
  `PaperLib.LinearMap.GeneralLinearGroup.nilpotentPart_coe_eq`,
  `PaperLib.LinearMap.GeneralLinearGroup.coe_unipotentPart_eq`,
  `PaperLib.LinearMap.GeneralLinearGroup.coe_unipotentPart_mem_adjoin`,
  `PaperLib.LinearMap.GeneralLinearGroup.jordanDecomposition_zpow`,
  `PaperLib.LinearMap.GeneralLinearGroup.jordanDecomposition_ofLinearEquiv_dualMap`,
  `PaperLib.LinearMap.GeneralLinearGroup.jordanDecomposition_ofLinearEquiv_symm_dualMap`,
  `PaperLib.LinearMap.GeneralLinearGroup.jordanDecomposition_ofLinearEquiv_baseChange`.

## References

* A. Borel, *Linear Algebraic Groups*, 2nd ed., Graduate Texts in Mathematics 126, Springer,
  New York (1991), doi:10.1007/978-1-4612-0941-6.
* J. E. Humphreys, *Linear Algebraic Groups*, Graduate Texts in Mathematics 21, Springer-Verlag,
  New York (1975), doi:10.1007/978-1-4684-9443-3.
* T. A. Springer, *Linear Algebraic Groups*, 2nd ed., Modern Birkhäuser Classics, Birkhäuser
  Boston (1998), doi:10.1007/978-0-8176-4840-4.
* N. Bourbaki, *Algebra II. Chapters 4–7*, Elements of Mathematics, Springer-Verlag, Berlin
  (1990), ISBN 3-540-19375-8.
-/

public section

namespace PaperLib

open _root_.Polynomial
open scoped TensorProduct

/-! ### 1. Generalized eigenspaces, eigenspaces, eigenvalues, and invertibility -/

namespace Module.End

open _root_.Module
open _root_.Module.End

section SemiringHelper
variable {R M : Type*} [Semiring R] [AddCommMonoid M] [Module R M]

private lemma add_pow_apply_eq_pow_apply_of_commute_of_apply_eq_zero
    {n t : End R M} (hc : Commute n t) {m : M} (htm : t m = 0) :
    ∀ k : ℕ, ((n + t) ^ k) m = (n ^ k) m
  | 0 => rfl
  | k + 1 => by
    rw [pow_succ', pow_succ', mul_apply_eq_comp, mul_apply_eq_comp,
      add_pow_apply_eq_pow_apply_of_commute_of_apply_eq_zero hc htm k,
      _root_.LinearMap.add_apply]
    have hcomm := congrFun (congrArg DFunLike.coe (hc.symm.pow_right k).eq) m
    rw [show t ((n ^ k) m) = 0 by simpa only [mul_apply_eq_comp, htm, map_zero] using hcomm,
      add_zero]

end SemiringHelper

section SemiringInvertibility
variable {R M : Type*} [Semiring R] [AddCommGroup M] [Module R M]

/-- If `n : End R M` is nilpotent and commutes with `s`, `(n + s) ^ k - s ^ k` is nilpotent. -/
theorem isNilpotent_add_pow_sub_pow_of_commute {n s : End R M} (hn : IsNilpotent n)
    (hc : Commute n s) : ∀ k : ℕ, IsNilpotent ((n + s) ^ k - s ^ k)
  | 0 => by simp
  | k + 1 => by
    have ih := isNilpotent_add_pow_sub_pow_of_commute hn hc k
    have hns_d : Commute (n + s) ((n + s) ^ k - s ^ k) :=
      ((Commute.refl (n + s)).pow_right k).sub_right ((hc.add_left (Commute.refl s)).pow_right k)
    have hc₁ : Commute (n + s) (n * s ^ k) := ((Commute.refl n).add_left hc.symm).mul_right
      ((hc.pow_right k).add_left ((Commute.refl s).pow_right k))
    have hc₂ : Commute ((n + s) ^ k - s ^ k) (n * s ^ k) :=
      ((((Commute.refl n).add_left hc.symm).pow_left k).mul_right
        (((hc.add_left (Commute.refl s)).pow_left k).pow_right k)).sub_left
        ((hc.symm.pow_left k).mul_right ((Commute.refl s).pow_left k |>.pow_right k))
    have heq :
        (n + s) ^ (k + 1) - s ^ (k + 1) = (n + s) * ((n + s) ^ k - s ^ k) + n * s ^ k := by
      rw [pow_succ', pow_succ', mul_sub, add_mul n s (s ^ k)]; abel
    exact heq ▸ (hc₁.mul_left hc₂).isNilpotent_add (hns_d.isNilpotent_mul_left ih)
      ((hc.pow_right k).isNilpotent_mul_right hn)

/-- If `n : End R M` is nilpotent and commutes with `s`, then `IsUnit (n + s) ↔ IsUnit s`. -/
theorem isUnit_add_iff_of_isNilpotent_of_commute {n s : End R M} (hn : IsNilpotent n)
    (hc : Commute n s) : IsUnit (n + s) ↔ IsUnit s :=
  ⟨fun h ↦ (by abel : s = n + s + -n) ▸
    hn.neg.isUnit_add_left_of_commute h (((Commute.refl n).add_right hc).neg_left),
    fun hs ↦ add_comm s n ▸ hn.isUnit_add_left_of_commute hs hc⟩

/-- If `n : End R M` is nilpotent and commutes with `s`, then `Bijective (n + s) ↔ Bijective s`. -/
theorem bijective_add_iff_of_isNilpotent_of_commute {n s : End R M} (hn : IsNilpotent n)
    (hc : Commute n s) : Function.Bijective (n + s) ↔ Function.Bijective s := by
  rw [← _root_.Module.End.isUnit_iff, ← _root_.Module.End.isUnit_iff,
    isUnit_add_iff_of_isNilpotent_of_commute hn hc]

end SemiringInvertibility

section CommRingEigenspace
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

private lemma exists_mem_ker_inf_eigenspace_ne_zero {n s : End R M} (hc : Commute n s)
    {μ : R} : ∀ {k : ℕ} {v : M}, (n ^ k) v = 0 → v ∈ s.eigenspace μ → v ≠ 0 →
      ∃ w : M, w ≠ 0 ∧ w ∈ _root_.LinearMap.ker n ⊓ s.eigenspace μ
  | 0, v, hk, _, hv0 => absurd (by simpa using hk) hv0
  | k + 1, v, hk, hv, hv0 => by
    by_cases hnv : n v = 0
    · exact ⟨v, hv0, _root_.LinearMap.mem_ker.mpr hnv, hv⟩
    · refine exists_mem_ker_inf_eigenspace_ne_zero hc (k := k) (v := n v)
        (by rwa [pow_succ, mul_apply_eq_comp] at hk) ?_ hnv
      rw [mem_eigenspace_iff] at hv ⊢
      calc
        s (n v) = (s * n) v := rfl
        _ = (n * s) v := by rw [hc.symm.eq]
        _ = μ • n v := by rw [mul_apply_eq_comp, hv, map_smul]

/-- For nilpotent `n` commuting with finitely semisimple `s`,
`(n + s).maxGenEigenspace μ = s.eigenspace μ`. -/
theorem maxGenEigenspace_add_eq_eigenspace_of_isNilpotent_of_isFinitelySemisimple
    {n s : End R M} (hn : IsNilpotent n) (hs : s.IsFinitelySemisimple)
    (hc : Commute n s) (μ : R) : (n + s).maxGenEigenspace μ = s.eigenspace μ := by
  refine le_antisymm (fun m hm ↦ mem_eigenspace_iff.mpr ?_) (fun m hm ↦ ?_)
  · exact apply_eq_of_mem_of_comm_of_isFinitelySemisimple_of_isNil hm
      (hc.add_left (Commute.refl s)) hs (by rwa [add_sub_cancel_right])
  · obtain ⟨k, hk⟩ := hn
    refine (mem_maxGenEigenspace _ _ _).mpr ⟨k, ?_⟩
    have hct := hc.sub_right ((Commute.one_right n).smul_right μ)
    have htm : (s - μ • (1 : End R M)) m = 0 := by simp [mem_eigenspace_iff.mp hm]
    rw [add_sub_assoc, add_pow_apply_eq_pow_apply_of_commute_of_apply_eq_zero hct htm k, hk]; rfl

/-- For nilpotent `n` commuting with finitely semisimple `s`,
`(n + s).eigenspace μ = ker n ⊓ s.eigenspace μ`. -/
theorem eigenspace_add_eq_ker_inf_eigenspace_of_isNilpotent_of_isFinitelySemisimple
    {n s : End R M} (hn : IsNilpotent n) (hs : s.IsFinitelySemisimple)
    (hc : Commute n s) (μ : R) :
    (n + s).eigenspace μ = _root_.LinearMap.ker n ⊓ s.eigenspace μ := by
  refine le_antisymm (fun m hm ↦ ?_) (fun m ⟨hmn, hms⟩ ↦ ?_)
  · have hms : m ∈ s.eigenspace μ :=
      maxGenEigenspace_add_eq_eigenspace_of_isNilpotent_of_isFinitelySemisimple hn hs hc μ ▸
        eigenspace_le_maxGenEigenspace hm
    have hadd : n m + s m = μ • m := mem_eigenspace_iff.mp hm
    rw [mem_eigenspace_iff.mp hms] at hadd
    exact ⟨_root_.LinearMap.mem_ker.mpr (by simpa using hadd), hms⟩
  · rw [mem_eigenspace_iff, _root_.LinearMap.add_apply, _root_.LinearMap.mem_ker.mp hmn,
      mem_eigenspace_iff.mp hms, zero_add]

/-- If `n` is nilpotent and commutes with `s`, every eigenvalue of `s` is an eigenvalue of
`n + s`. -/
theorem hasEigenvalue_add_of_isNilpotent_of_commute {n s : End R M} (hn : IsNilpotent n)
    (hc : Commute n s) {μ : R} (hμ : s.HasEigenvalue μ) : (n + s).HasEigenvalue μ := by
  obtain ⟨v, hv, hv0⟩ := (Submodule.ne_bot_iff _).mp (hasEigenvalue_iff.mp hμ)
  obtain ⟨k, hk⟩ := hn
  obtain ⟨w, hw0, hwn, hws⟩ := exists_mem_ker_inf_eigenspace_ne_zero hc
    (by rw [hk]; rfl : (n ^ k) v = 0) hv hv0
  refine hasEigenvalue_iff.mpr ((Submodule.ne_bot_iff _).mpr ⟨w, mem_eigenspace_iff.mpr ?_, hw0⟩)
  rw [_root_.LinearMap.add_apply, _root_.LinearMap.mem_ker.mp hwn,
    mem_eigenspace_iff.mp hws, zero_add]

/-- For nilpotent `n` commuting with finitely semisimple `s`, `n + s` and `s` have the same
eigenvalues. -/
theorem hasEigenvalue_add_iff_of_isNilpotent_of_isFinitelySemisimple
    {n s : End R M} (hn : IsNilpotent n) (hs : s.IsFinitelySemisimple)
    (hc : Commute n s) (μ : R) : (n + s).HasEigenvalue μ ↔ s.HasEigenvalue μ := by
  refine ⟨fun hμ ↦ ?_, hasEigenvalue_add_of_isNilpotent_of_commute hn hc⟩
  rw [hasEigenvalue_iff] at hμ ⊢
  exact fun hbot ↦ hμ (by
    rw [eigenspace_add_eq_ker_inf_eigenspace_of_isNilpotent_of_isFinitelySemisimple hn hs hc μ,
      hbot, inf_bot_eq])

/-- In any additive Jordan–Chevalley decomposition `f = n + s`, the maximal generalized
`μ`-eigenspace of `f` coincides with the `μ`-eigenspace of `s`. -/
theorem IsAdditiveJordanDecomposition.maxGenEigenspace_eq_eigenspace {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) (μ : R) : f.maxGenEigenspace μ = s.eigenspace μ :=
  h.eq_add ▸ maxGenEigenspace_add_eq_eigenspace_of_isNilpotent_of_isFinitelySemisimple
    h.isNilpotent h.isSemisimple.isFinitelySemisimple h.commute μ

/-- In any additive Jordan–Chevalley decomposition `f = n + s`, the `μ`-eigenspace of `f` equals
`ker n ⊓ s.eigenspace μ`. -/
theorem IsAdditiveJordanDecomposition.eigenspace_eq_ker_inf_eigenspace {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) (μ : R) :
    f.eigenspace μ = _root_.LinearMap.ker n ⊓ s.eigenspace μ :=
  h.eq_add ▸ eigenspace_add_eq_ker_inf_eigenspace_of_isNilpotent_of_isFinitelySemisimple
    h.isNilpotent h.isSemisimple.isFinitelySemisimple h.commute μ

/-- In any additive Jordan–Chevalley decomposition `f = n + s`, `f` and `s` have the same
eigenvalues. -/
theorem IsAdditiveJordanDecomposition.hasEigenvalue_iff {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) (μ : R) : f.HasEigenvalue μ ↔ s.HasEigenvalue μ :=
  h.eq_add ▸ hasEigenvalue_add_iff_of_isNilpotent_of_isFinitelySemisimple
    h.isNilpotent h.isSemisimple.isFinitelySemisimple h.commute μ

/-- In any additive Jordan–Chevalley decomposition `f = n + s`, `f` is a unit if and only if `s`
is a unit. -/
theorem IsAdditiveJordanDecomposition.isUnit_iff {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) : IsUnit f ↔ IsUnit s :=
  h.eq_add ▸ isUnit_add_iff_of_isNilpotent_of_commute h.isNilpotent h.commute

/-- In any additive Jordan–Chevalley decomposition `f = n + s`, `f` is bijective if and only if `s`
is bijective. -/
theorem IsAdditiveJordanDecomposition.bijective_iff {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) : Function.Bijective f ↔ Function.Bijective s :=
  h.eq_add ▸ bijective_add_iff_of_isNilpotent_of_commute h.isNilpotent h.commute

end CommRingEigenspace

/-! ### 2. Trace, characteristic polynomial, and determinant -/

section ReducedTrace
variable {R M : Type*} [CommRing R] [IsReduced R] [AddCommGroup M] [Module R M]

/-- Over a reduced commutative ring, any nilpotent endomorphism has `LinearMap.trace` zero. -/
theorem trace_eq_zero_of_isNilpotent {n : End R M} (hn : IsNilpotent n) :
    _root_.LinearMap.trace R M n = 0 :=
  (_root_.LinearMap.isNilpotent_trace_of_isNilpotent hn).eq_zero

/-- Adding a nilpotent endomorphism over a reduced commutative ring preserves `LinearMap.trace`. -/
theorem trace_add_of_isNilpotent {n : End R M} (hn : IsNilpotent n) (s : End R M) :
    _root_.LinearMap.trace R M (n + s) = _root_.LinearMap.trace R M s := by
  rw [map_add, trace_eq_zero_of_isNilpotent hn, zero_add]

/-- If `n` is nilpotent and commutes with `s` over a reduced commutative ring, then
`trace ((n + s) ^ k) = trace (s ^ k)` for every `k : ℕ`. -/
theorem trace_pow_add_of_isNilpotent_of_commute {n s : End R M} (hn : IsNilpotent n)
    (hc : Commute n s) (k : ℕ) :
    _root_.LinearMap.trace R M ((n + s) ^ k) = _root_.LinearMap.trace R M (s ^ k) :=
  sub_eq_zero.mp (map_sub (_root_.LinearMap.trace R M) ((n + s) ^ k) (s ^ k) ▸
    trace_eq_zero_of_isNilpotent (isNilpotent_add_pow_sub_pow_of_commute hn hc k))

/-- Over a reduced commutative ring, an additive Jordan–Chevalley decomposition preserves
`LinearMap.trace`. -/
theorem IsAdditiveJordanDecomposition.trace_eq {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) :
    _root_.LinearMap.trace R M f = _root_.LinearMap.trace R M s :=
  h.eq_add ▸ trace_add_of_isNilpotent h.isNilpotent s

/-- Over a reduced commutative ring, `trace (f ^ k) = trace (s ^ k)` for every `k : ℕ` in any
additive Jordan–Chevalley decomposition `f = n + s`. -/
theorem IsAdditiveJordanDecomposition.trace_pow_eq {f n s : End R M}
    (h : IsAdditiveJordanDecomposition f n s) (k : ℕ) :
    _root_.LinearMap.trace R M (f ^ k) = _root_.LinearMap.trace R M (s ^ k) :=
  h.eq_add ▸ trace_pow_add_of_isNilpotent_of_commute h.isNilpotent h.commute k

end ReducedTrace

section FieldCharpolyDet
variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

private lemma charpoly_add_of_isNilpotent_of_commute_of_isAlgClosed [IsAlgClosed K]
    {n s : End K V} (hn : IsNilpotent n) (hc : Commute n s) :
    (n + s).charpoly = s.charpoly := by
  generalize hd : _root_.Module.finrank K V = d
  induction d using Nat.strong_induction_on generalizing V with
  | ind d ih =>
    rcases subsingleton_or_nontrivial V with hsub | hnt
    · have hdim : _root_.Module.finrank K V = 0 := _root_.Module.finrank_zero_of_subsingleton
      exact (Polynomial.eq_one_of_monic_natDegree_zero (n + s).charpoly_monic
        ((n + s).charpoly_natDegree.trans hdim)).trans
        (Polynomial.eq_one_of_monic_natDegree_zero s.charpoly_monic
          (s.charpoly_natDegree.trans hdim)).symm
    · let F : Fin 2 → End K V := ![n, s]
      have hcomm : Pairwise fun i j ↦ Commute (F i) (F j) := by
        intro i j hij; fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · exact hc
        · exact hc.symm
        · exact absurd rfl hij
      obtain ⟨χ, v, hv, hv_mem⟩ :=
        TauCeti.exists_jointEigenvector_of_pairwise_commute_of_isAlgClosed F hcomm
      have hnv_ev : n v = χ 0 • v := mem_eigenspace_iff.mp (hv_mem 0)
      have hsv_ev : s v = χ 1 • v := mem_eigenspace_iff.mp (hv_mem 1)
      have hnv : n v = 0 := by
        obtain ⟨k, hk⟩ := hn
        have hpow : ∀ j : ℕ, (n ^ j) v = (χ 0 ^ j) • v := fun j ↦ by
          induction j with
          | zero => simp
          | succ j ihj =>
            rw [pow_succ', mul_apply_eq_comp, ihj, map_smul, hnv_ev, smul_smul, pow_succ]
        have hk0 : (χ 0 ^ k) • v = 0 := by rw [← hpow k, hk]; rfl
        simpa [eq_zero_of_pow_eq_zero ((smul_eq_zero.mp hk0).resolve_right hv)] using hnv_ev
      let L : Submodule K V := K ∙ v
      have hLn : L ≤ L.comap n := fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [Submodule.mem_comap, hnv]
      have hLs : L ≤ L.comap s := fun x hx ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx
        rw [Submodule.mem_comap, map_smul, hsv_ev, smul_comm]
        exact L.smul_mem (χ 1) (L.smul_mem a (Submodule.mem_span_singleton_self v))
      have hLns : L ≤ L.comap (n + s) := fun x hx ↦ L.add_mem (hLn hx) (hLs hx)
      have hrest : _root_.LinearMap.restrict (n + s) (p := L) (q := L) hLns =
          _root_.LinearMap.restrict s (p := L) (q := L) hLs := by
        ext ⟨x, hx⟩; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hx; simp [hnv]
      have hnQ : IsNilpotent (L.mapQ L n hLn) := IsNilpotent.mapQ hLn hn
      have hcQ : Commute (L.mapQ L n hLn) (L.mapQ L s hLs) := by
        rw [commute_iff_eq]; ext x
        exact congrArg L.mkQ
          (by simpa only [mul_apply_eq_comp] using congrFun (congrArg DFunLike.coe hc.eq) x)
      have hfin : _root_.Module.finrank K (V ⧸ L) < d := by
        have := Submodule.finrank_quotient_add_finrank L
        have : _root_.Module.finrank K L = 1 := finrank_span_singleton hv; omega
      have hmapQ_add : L.mapQ L (n + s) hLns = L.mapQ L n hLn + L.mapQ L s hLs := by ext; rfl
      rw [_root_.LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ L (n + s) hLns,
        _root_.LinearMap.charpoly_eq_charpoly_restrict_mul_charpoly_mapQ L s hLs, hrest, hmapQ_add,
        ih (_root_.Module.finrank K (V ⧸ L)) hfin hnQ hcQ rfl]

/-- Over an arbitrary field `K` (without `[PerfectField K]` or semisimplicity), if `n` is nilpotent
and commutes with `s`, then `(n + s).charpoly = s.charpoly`. -/
theorem charpoly_add_of_isNilpotent_of_commute {n s : End K V} (hn : IsNilpotent n)
    (hc : Commute n s) : (n + s).charpoly = s.charpoly := by
  let Ω := AlgebraicClosure K
  have hcharΩ : ((n + s).baseChange Ω).charpoly = (s.baseChange Ω).charpoly := by
    rw [_root_.LinearMap.baseChange_add]
    exact charpoly_add_of_isNilpotent_of_commute_of_isAlgClosed
      (hn.map (_root_.Module.End.baseChangeHom K Ω V))
      (hc.map (_root_.Module.End.baseChangeHom K Ω V))
  rw [_root_.LinearMap.charpoly_baseChange, _root_.LinearMap.charpoly_baseChange] at hcharΩ
  exact Polynomial.map_injective _ (RingHom.injective (algebraMap K Ω)) hcharΩ

/-- Over an arbitrary field `K`, if `n` is nilpotent and commutes with `s`, then
`((n + s) ^ k).charpoly = (s ^ k).charpoly` for all `k : ℕ`. -/
theorem charpoly_pow_add_of_isNilpotent_of_commute {n s : End K V} (hn : IsNilpotent n)
    (hc : Commute n s) (k : ℕ) : ((n + s) ^ k).charpoly = (s ^ k).charpoly := by
  have hc' : Commute ((n + s) ^ k - s ^ k) (s ^ k) :=
    (((hc.add_left (Commute.refl s)).pow_left k).pow_right k).sub_left
      ((Commute.refl s).pow_left k |>.pow_right k)
  simpa only [sub_add_cancel] using
    charpoly_add_of_isNilpotent_of_commute (isNilpotent_add_pow_sub_pow_of_commute hn hc k) hc'

/-- Over an arbitrary field `K` (without `[PerfectField K]`), if `n` is nilpotent and commutes with
`s`, then `det (n + s) = det s`. -/
theorem det_add_of_isNilpotent_of_commute {n s : End K V} (hn : IsNilpotent n)
    (hc : Commute n s) : _root_.LinearMap.det (n + s) = _root_.LinearMap.det s := by
  rw [_root_.LinearMap.det_eq_sign_charpoly_coeff, _root_.LinearMap.det_eq_sign_charpoly_coeff,
    charpoly_add_of_isNilpotent_of_commute hn hc]

/-- Over an arbitrary field `K`, if `n` is nilpotent and commutes with `s`, then
`det ((n + s) ^ k) = det (s ^ k)` for all `k : ℕ`. -/
theorem det_pow_add_of_isNilpotent_of_commute {n s : End K V} (hn : IsNilpotent n)
    (hc : Commute n s) (k : ℕ) :
    _root_.LinearMap.det ((n + s) ^ k) = _root_.LinearMap.det (s ^ k) := by
  rw [_root_.LinearMap.det_eq_sign_charpoly_coeff, _root_.LinearMap.det_eq_sign_charpoly_coeff,
    charpoly_pow_add_of_isNilpotent_of_commute hn hc k]

/-- Over an arbitrary field `K`, an additive Jordan–Chevalley decomposition preserves `charpoly`. -/
theorem IsAdditiveJordanDecomposition.charpoly_eq {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) : f.charpoly = s.charpoly :=
  h.eq_add ▸ charpoly_add_of_isNilpotent_of_commute h.isNilpotent h.commute

/-- Over an arbitrary field `K`, `(f ^ k).charpoly = (s ^ k).charpoly` for every `k : ℕ` in any
additive Jordan–Chevalley decomposition `f = n + s`. -/
theorem IsAdditiveJordanDecomposition.charpoly_pow_eq {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) (k : ℕ) : (f ^ k).charpoly = (s ^ k).charpoly :=
  h.eq_add ▸ charpoly_pow_add_of_isNilpotent_of_commute h.isNilpotent h.commute k

/-- Over an arbitrary field `K`, an additive Jordan–Chevalley decomposition preserves
`LinearMap.det`. -/
theorem IsAdditiveJordanDecomposition.det_eq {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) :
    _root_.LinearMap.det f = _root_.LinearMap.det s :=
  h.eq_add ▸ det_add_of_isNilpotent_of_commute h.isNilpotent h.commute

/-- Over an arbitrary field `K`, `det (f ^ k) = det (s ^ k)` for every `k : ℕ` in any additive
Jordan–Chevalley decomposition `f = n + s`. -/
theorem IsAdditiveJordanDecomposition.det_pow_eq {f n s : End K V}
    (h : IsAdditiveJordanDecomposition f n s) (k : ℕ) :
    _root_.LinearMap.det (f ^ k) = _root_.LinearMap.det (s ^ k) :=
  h.eq_add ▸ det_pow_add_of_isNilpotent_of_commute h.isNilpotent h.commute k

end FieldCharpolyDet

section PerfectFieldInvariants
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over a perfect field, `(semisimplePart f).eigenspace μ = f.maxGenEigenspace μ`. -/
@[simp, grind =] theorem eigenspace_semisimplePart (f : End K V) (μ : K) :
    (semisimplePart f).eigenspace μ = f.maxGenEigenspace μ :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
    f).maxGenEigenspace_eq_eigenspace μ).symm

@[simp, grind =] theorem maxGenEigenspace_semisimplePart (f : End K V) (μ : K) :
    (semisimplePart f).maxGenEigenspace μ = f.maxGenEigenspace μ := by
  rw [(isSemisimple_semisimplePart f).isFinitelySemisimple.maxGenEigenspace_eq_eigenspace,
    eigenspace_semisimplePart]

/-- Over a perfect field,
`f.eigenspace μ = ker (nilpotentPart f) ⊓ (semisimplePart f).eigenspace μ`. -/
theorem eigenspace_eq_ker_nilpotentPart_inf (f : End K V) (μ : K) :
    f.eigenspace μ =
      _root_.LinearMap.ker (nilpotentPart f) ⊓ (semisimplePart f).eigenspace μ :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart
    f).eigenspace_eq_ker_inf_eigenspace μ

/-- Over a perfect field, `(semisimplePart f).HasEigenvalue μ ↔ f.HasEigenvalue μ`. -/
@[simp, grind =] theorem hasEigenvalue_semisimplePart_iff (f : End K V) (μ : K) :
    (semisimplePart f).HasEigenvalue μ ↔ f.HasEigenvalue μ :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).hasEigenvalue_iff μ).symm

/-- Over a perfect field, `IsUnit (semisimplePart f) ↔ IsUnit f`. -/
@[simp, grind =] theorem isUnit_semisimplePart_iff (f : End K V) :
    IsUnit (semisimplePart f) ↔ IsUnit f :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).isUnit_iff.symm

@[simp, grind =] theorem bijective_semisimplePart_iff (f : End K V) :
    Function.Bijective (semisimplePart f) ↔ Function.Bijective f :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).bijective_iff.symm

/-- Over a perfect field, `(semisimplePart f).charpoly = f.charpoly`. -/
@[simp, grind =] theorem charpoly_semisimplePart (f : End K V) :
    (semisimplePart f).charpoly = f.charpoly :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).charpoly_eq.symm

/-- Over a perfect field, `det (semisimplePart f) = det f`. -/
@[simp, grind =] theorem det_semisimplePart (f : End K V) :
    _root_.LinearMap.det (semisimplePart f) = _root_.LinearMap.det f :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).det_eq.symm

/-- Over a perfect field, `trace (semisimplePart f) = trace f`. -/
@[simp, grind =] theorem trace_semisimplePart (f : End K V) :
    _root_.LinearMap.trace K V (semisimplePart f) = _root_.LinearMap.trace K V f :=
  (isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).trace_eq.symm

/-- Over a perfect field, `trace (semisimplePart f ^ k) = trace (f ^ k)` for all `k : ℕ`. -/
@[simp, grind =] theorem trace_semisimplePart_pow (f : End K V) (k : ℕ) :
    _root_.LinearMap.trace K V (semisimplePart f ^ k) = _root_.LinearMap.trace K V (f ^ k) :=
  ((isAdditiveJordanDecomposition_nilpotentPart_semisimplePart f).trace_pow_eq k).symm

end PerfectFieldInvariants

end Module.End

/-! ### 3. Multiplicative Jordan–Chevalley predicate and additive–multiplicative bridge -/

namespace LinearMap.GeneralLinearGroup

open _root_.LinearMap _root_.LinearMap.GeneralLinearGroup
open _root_.Module (End)

section CommRingBridge
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]

/-- An ordered pair `(s, u)` in `GL_R(M)` is a *multiplicative Jordan–Chevalley decomposition* of
`g` if `s` is semisimple, `u` is unipotent, `Commute s u`, and `g = s * u`. -/
@[expose] def IsMulJordanDecomposition (g s u : GeneralLinearGroup R M) : Prop :=
  IsSemisimple s ∧ IsUnipotent u ∧ Commute s u ∧ g = s * u

/-- Unfolding characterization of
`PaperLib.LinearMap.GeneralLinearGroup.IsMulJordanDecomposition`. -/
theorem isMulJordanDecomposition_def (g s u : GeneralLinearGroup R M) :
    IsMulJordanDecomposition g s u ↔ IsSemisimple s ∧ IsUnipotent u ∧ Commute s u ∧ g = s * u :=
  Iff.rfl

/-- The first factor `s` of a multiplicative Jordan–Chevalley decomposition is semisimple. -/
theorem IsMulJordanDecomposition.isSemisimple {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : IsSemisimple s := h.1

/-- The second factor `u` of a multiplicative Jordan–Chevalley decomposition is unipotent. -/
theorem IsMulJordanDecomposition.isUnipotent {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : IsUnipotent u := h.2.1

/-- The semisimple and unipotent factors of a multiplicative Jordan–Chevalley decomposition
commute. -/
theorem IsMulJordanDecomposition.commute {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : Commute s u := h.2.2.1

/-- An automorphism equals the product `s * u` of the factors of its multiplicative
Jordan–Chevalley decomposition. -/
theorem IsMulJordanDecomposition.eq_mul {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : g = s * u := h.2.2.2

/-- The product `s * u` of the factors of a multiplicative Jordan–Chevalley decomposition equals
`g`. -/
theorem IsMulJordanDecomposition.mul_eq {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : s * u = g := h.2.2.2.symm

/-- An automorphism commutes with the semisimple factor of any multiplicative Jordan–Chevalley
decomposition of itself. -/
theorem IsMulJordanDecomposition.commute_left {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : Commute g s :=
  h.eq_mul ▸ (Commute.refl s).mul_left h.commute.symm

/-- An automorphism commutes with the unipotent factor of any multiplicative Jordan–Chevalley
decomposition of itself. -/
theorem IsMulJordanDecomposition.commute_right {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : Commute g u :=
  h.eq_mul ▸ h.commute.mul_left (Commute.refl u)

/-- In any multiplicative Jordan–Chevalley decomposition `g = s * u`, `u = s⁻¹ * g`. -/
theorem IsMulJordanDecomposition.unipotent_eq_inv_mul {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) : u = s⁻¹ * g := by rw [h.eq_mul, inv_mul_cancel_left]

/-- Every semisimple automorphism `g` admits the trivial multiplicative Jordan–Chevalley
decomposition `(g, 1)`. -/
theorem IsMulJordanDecomposition.of_isSemisimple {g : GeneralLinearGroup R M}
    (hg : IsSemisimple g) : IsMulJordanDecomposition g g 1 :=
  ⟨hg, isUnipotent_one, Commute.one_right g, (mul_one g).symm⟩

@[simp, grind ←] theorem isMulJordanDecomposition_one [IsSemisimpleModule R M] :
    IsMulJordanDecomposition (1 : GeneralLinearGroup R M) 1 1 :=
  IsMulJordanDecomposition.of_isSemisimple isSemisimple_one

/-- Over a semisimple `R`-module, every unipotent automorphism `g` admits the trivial
multiplicative Jordan–Chevalley decomposition `(1, g)`. -/
theorem IsMulJordanDecomposition.of_isUnipotent [IsSemisimpleModule R M]
    {g : GeneralLinearGroup R M} (hg : IsUnipotent g) : IsMulJordanDecomposition g 1 g :=
  ⟨isSemisimple_one, hg, Commute.one_left g, (one_mul g).symm⟩

/-- Every multiplicative Jordan–Chevalley decomposition `g = s * u` in `GL_R(M)` induces the
additive Jordan–Chevalley decomposition `(s * (u - 1), s)` of `(g : End R M)`. -/
theorem IsMulJordanDecomposition.isAdditiveJordanDecomposition {g s u : GeneralLinearGroup R M}
    (h : IsMulJordanDecomposition g s u) :
    Module.End.IsAdditiveJordanDecomposition (g : End R M)
      ((s : End R M) * ((u : End R M) - 1)) (s : End R M) := by
  rw [Module.End.isAdditiveJordanDecomposition_def]
  have hsu := h.commute.units_val.sub_right (Commute.one_right _)
  refine ⟨hsu.isNilpotent_mul_left ((isUnipotent_def u).mp h.isUnipotent),
    (isSemisimple_def s).mp h.isSemisimple,
    (Commute.refl (s : End R M)).mul_left hsu.symm, ?_⟩
  rw [h.eq_mul, Units.val_mul, mul_sub, mul_one, sub_add_cancel]

/-- Over any commutative ring `R` and `R`-module `M`, additive Jordan–Chevalley decompositions
`(n, s)` of `(g : End R M)` correspond bijectively to multiplicative decompositions `(s, u)` of
`g ∈ GL_R(M)` via `(n, s) ↦ (s, s⁻¹ * g)` and `(s, u) ↦ (s * (u - 1), s)`. -/
@[expose] noncomputable def addMulJordanDecompositionEquiv (g : GeneralLinearGroup R M) :
    { p : End R M × End R M //
      Module.End.IsAdditiveJordanDecomposition (g : End R M) p.1 p.2 } ≃
    { q : GeneralLinearGroup R M × GeneralLinearGroup R M //
      IsMulJordanDecomposition g q.1 q.2 } where
  toFun p :=
    let s' : GeneralLinearGroup R M := (p.property.isUnit_iff.mp g.isUnit).unit
    ⟨(s', s'⁻¹ * g), by
      have hs'_val : (s' : End R M) = p.val.2 := (p.property.isUnit_iff.mp g.isUnit).unit_spec
      have hs'n : Commute ((s'⁻¹ : GeneralLinearGroup R M) : End R M) p.val.1 :=
        Commute.units_inv_left (by simpa only [hs'_val] using p.property.commute.symm)
      have hu'_sub : (((s'⁻¹ * g : GeneralLinearGroup R M) : End R M) - 1) =
          ((s'⁻¹ : GeneralLinearGroup R M) : End R M) * p.val.1 :=
        (congrArg (fun x ↦ ((s'⁻¹ : GeneralLinearGroup R M) : End R M) * x - 1)
          p.property.eq_add).trans (by rw [mul_add, ← hs'_val, Units.inv_mul, add_sub_cancel_right])
      have hs'g : Commute s' g :=
        Commute.units_of_val (by simpa only [hs'_val] using p.property.commute_right.symm)
      exact ⟨(isSemisimple_def s').mpr (hs'_val ▸ p.property.isSemisimple),
        (isUnipotent_def _).mpr (hu'_sub ▸ hs'n.isNilpotent_mul_left p.property.isNilpotent),
        (Commute.refl s').inv_right.mul_right hs'g, (mul_inv_cancel_left s' g).symm⟩⟩
  invFun q := ⟨((q.val.1 : End R M) * ((q.val.2 : End R M) - 1),
    (q.val.1 : End R M)), q.property.isAdditiveJordanDecomposition⟩
  left_inv := fun ⟨⟨n, s⟩, h⟩ ↦ Subtype.ext <| by
    let s' : GeneralLinearGroup R M := (h.isUnit_iff.mp g.isUnit).unit
    have hs : (s' : End R M) = s := (h.isUnit_iff.mp g.isUnit).unit_spec
    refine Prod.ext ?_ hs
    change (s' : End R M) * ((((s'⁻¹ * g : GeneralLinearGroup R M) : End R M) - 1)) = n
    rw [mul_sub, mul_one, ← Units.val_mul, hs, mul_inv_cancel_left]
    exact h.sub_semisimple_eq
  right_inv := fun ⟨⟨s, u⟩, h⟩ ↦ Subtype.ext <| by
    have hs : (h.isAdditiveJordanDecomposition.isUnit_iff.mp g.isUnit).unit = s :=
      Units.ext (h.isAdditiveJordanDecomposition.isUnit_iff.mp g.isUnit).unit_spec
    refine Prod.ext hs ?_
    change (h.isAdditiveJordanDecomposition.isUnit_iff.mp g.isUnit).unit⁻¹ * g = u
    rw [hs, h.eq_mul, inv_mul_cancel_left]

@[simp, grind =] theorem coe_fst_addMulJordanDecompositionEquiv_apply
    (g : GeneralLinearGroup R M)
    (p : { p : End R M × End R M //
      Module.End.IsAdditiveJordanDecomposition (g : End R M) p.1 p.2 }) :
    (((addMulJordanDecompositionEquiv g p).val.1 : GeneralLinearGroup R M) : End R M) = p.val.2 :=
  (p.property.isUnit_iff.mp g.isUnit).unit_spec

@[simp, grind =] theorem snd_addMulJordanDecompositionEquiv_apply (g : GeneralLinearGroup R M)
    (p : { p : End R M × End R M //
      Module.End.IsAdditiveJordanDecomposition (g : End R M) p.1 p.2 }) :
    (addMulJordanDecompositionEquiv g p).val.2 =
      ((addMulJordanDecompositionEquiv g p).val.1)⁻¹ * g := rfl

/-- Underlying endomorphism formula for the unipotent factor produced by
`addMulJordanDecompositionEquiv`: `(u : End R M) = 1 + s⁻¹ * n`. -/
theorem coe_snd_addMulJordanDecompositionEquiv_apply (g : GeneralLinearGroup R M)
    (p : { p : End R M × End R M //
      Module.End.IsAdditiveJordanDecomposition (g : End R M) p.1 p.2 }) :
    (((addMulJordanDecompositionEquiv g p).val.2 : GeneralLinearGroup R M) : End R M) =
      1 + ((((addMulJordanDecompositionEquiv g p).val.1)⁻¹ : GeneralLinearGroup R M) :
        End R M) * p.val.1 :=
  (congrArg ((((addMulJordanDecompositionEquiv g p).val.1⁻¹ : GeneralLinearGroup R M) :
    End R M) * ·) p.property.eq_add).trans (by
      rw [mul_add, ← coe_fst_addMulJordanDecompositionEquiv_apply g p, Units.inv_mul, add_comm])

@[simp, grind =] theorem coe_addMulJordanDecompositionEquiv_symm_apply
    (g : GeneralLinearGroup R M)
    (q : { q : GeneralLinearGroup R M × GeneralLinearGroup R M //
      IsMulJordanDecomposition g q.1 q.2 }) :
    ((addMulJordanDecompositionEquiv g).symm q).val =
      ((q.val.1 : End R M) * ((q.val.2 : End R M) - 1), (q.val.1 : End R M)) := rfl

end CommRingBridge

/-! ### Non-vacuity and non-tautology witnesses in `GL_ℚ(ℚ × ℚ)` -/

section RatGLWitnesses

/-- The invertible `2 × 2` rational Jordan block `(x, y) ↦ (2x + y, 2y)` in `GL_ℚ(ℚ × ℚ)`. -/
@[expose] def jordanBlockRatGL : GeneralLinearGroup ℚ (ℚ × ℚ) :=
  ofLinearEquiv (LinearEquiv.ofLinearMap Module.End.jordanBlockRat
    ((2⁻¹ : ℚ) • 1 - (4⁻¹ : ℚ) • Module.End.jordanNilpotentRat)
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp))
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp)))

@[simp, grind =] theorem coe_jordanBlockRatGL :
    (jordanBlockRatGL : End ℚ (ℚ × ℚ)) = Module.End.jordanBlockRat := rfl

/-- The semisimple factor `(x, y) ↦ (2x, 2y)` of `jordanBlockRatGL` in `GL_ℚ(ℚ × ℚ)`. -/
@[expose] def jordanSemisimpleRatGL : GeneralLinearGroup ℚ (ℚ × ℚ) :=
  ofLinearEquiv (LinearEquiv.ofLinearMap Module.End.jordanSemisimpleRat ((2⁻¹ : ℚ) • 1)
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp))
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)))

@[simp, grind =] theorem coe_jordanSemisimpleRatGL :
    (jordanSemisimpleRatGL : End ℚ (ℚ × ℚ)) = Module.End.jordanSemisimpleRat := rfl

/-- The unipotent factor `(x, y) ↦ (x + y / 2, y)` of `jordanBlockRatGL` in `GL_ℚ(ℚ × ℚ)`. -/
@[expose] def jordanUnipotentRatGL : GeneralLinearGroup ℚ (ℚ × ℚ) :=
  ofLinearEquiv (LinearEquiv.ofLinearMap (1 + (2⁻¹ : ℚ) • Module.End.jordanNilpotentRat)
    (1 - (2⁻¹ : ℚ) • Module.End.jordanNilpotentRat)
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp))
    (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp) (by simp)))

@[simp, grind =] theorem coe_jordanUnipotentRatGL :
    (jordanUnipotentRatGL : End ℚ (ℚ × ℚ)) =
      1 + (2⁻¹ : ℚ) • Module.End.jordanNilpotentRat := rfl

/-- `jordanUnipotentRatGL` is a nontrivial unipotent automorphism (`≠ 1`) on `ℚ × ℚ`. -/
theorem jordanUnipotentRatGL_ne_one : jordanUnipotentRatGL ≠ 1 := fun h ↦ by
  have h01 := congrArg (fun g : GeneralLinearGroup ℚ (ℚ × ℚ) ↦
    ((g : End ℚ (ℚ × ℚ)) (0, 2)).1) h
  norm_num [coe_jordanUnipotentRatGL] at h01

/-- Non-vacuity witness: `jordanBlockRatGL` factors in `GL_ℚ(ℚ × ℚ)` into the non-identity
semisimple automorphism `jordanSemisimpleRatGL` and commuting unipotent `jordanUnipotentRatGL`. -/
theorem isMulJordanDecomposition_jordanBlockRatGL :
    IsMulJordanDecomposition jordanBlockRatGL jordanSemisimpleRatGL jordanUnipotentRatGL := by
  refine ⟨(isSemisimple_def _).mpr ?_, (isUnipotent_def _).mpr ?_,
    Units.ext (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp)),
    Units.ext (_root_.LinearMap.ext fun _ ↦ Prod.ext (by simp; ring) (by simp))⟩
  · rw [coe_jordanSemisimpleRatGL]
    exact Module.End.isAdditiveJordanDecomposition_jordanBlockRat.isSemisimple
  · rw [coe_jordanUnipotentRatGL, add_sub_cancel_left]
    exact Module.End.isAdditiveJordanDecomposition_jordanBlockRat.isNilpotent.smul 2⁻¹

/-- Non-tautology witness: `(jordanBlockRatGL, 1)` is not a multiplicative Jordan–Chevalley
decomposition of `jordanBlockRatGL` on `ℚ × ℚ`. -/
theorem not_isMulJordanDecomposition_jordanBlockRatGL_self_one :
    ¬ IsMulJordanDecomposition jordanBlockRatGL jordanBlockRatGL 1 := fun h ↦ by
  have hs := (isSemisimple_def jordanBlockRatGL).mp h.isSemisimple
  rw [coe_jordanBlockRatGL] at hs
  exact Module.End.not_isAdditiveJordanDecomposition_jordanBlockRat_zero_self
    (Module.End.IsAdditiveJordanDecomposition.of_isSemisimple hs)

end RatGLWitnesses

/-! ### 4. Canonical bridge, power laws, duals, and scalar extension over perfect fields -/

section PerfectFieldGL
variable {K V : Type*} [Field K] [PerfectField K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V]

/-- Over a perfect field, `(semisimplePart g, unipotentPart g)` is a multiplicative
Jordan–Chevalley decomposition of `g`. -/
theorem isMulJordanDecomposition_semisimplePart_unipotentPart (g : GeneralLinearGroup K V) :
    IsMulJordanDecomposition g (semisimplePart g) (unipotentPart g) :=
  ⟨isSemisimple_semisimplePart g, isUnipotent_unipotentPart g,
    commute_semisimplePart_unipotentPart g, (semisimplePart_mul_unipotentPart g).symm⟩

/-- Over a perfect field, `IsMulJordanDecomposition g s u ↔ (s, u) = jordanDecomposition g`. -/
theorem isMulJordanDecomposition_iff_eq_jordanDecomposition (g s u : GeneralLinearGroup K V) :
    IsMulJordanDecomposition g s u ↔ (s, u) = jordanDecomposition g :=
  (isMulJordanDecomposition_def g s u).trans (eq_jordanDecomposition_iff g s u).symm

/-- Over a perfect field, the semisimple factor of any multiplicative Jordan–Chevalley
decomposition of `g` equals `semisimplePart g`. -/
theorem IsMulJordanDecomposition.semisimplePart_eq {g s u : GeneralLinearGroup K V}
    (h : IsMulJordanDecomposition g s u) : semisimplePart g = s := by
  rw [semisimplePart_def, ← (isMulJordanDecomposition_iff_eq_jordanDecomposition g s u).mp h]

/-- Over a perfect field, the unipotent factor of any multiplicative Jordan–Chevalley
decomposition of `g` equals `unipotentPart g`. -/
theorem IsMulJordanDecomposition.unipotentPart_eq {g s u : GeneralLinearGroup K V}
    (h : IsMulJordanDecomposition g s u) : unipotentPart g = u := by
  rw [unipotentPart_def, ← (isMulJordanDecomposition_iff_eq_jordanDecomposition g s u).mp h]

/-- `semisimplePart g` coerced to `End K V` coincides with `PaperLib.Module.End.semisimplePart g`.
-/
@[simp, grind =] theorem coe_semisimplePart (g : GeneralLinearGroup K V) :
    ((semisimplePart g : GeneralLinearGroup K V) : End K V) =
      Module.End.semisimplePart (g : End K V) :=
  (isMulJordanDecomposition_semisimplePart_unipotentPart
    g).isAdditiveJordanDecomposition.semisimplePart_eq.symm

/-- `PaperLib.Module.End.nilpotentPart (g : End K V) =
semisimplePart g * (unipotentPart g - 1)`. -/
theorem nilpotentPart_coe_eq (g : GeneralLinearGroup K V) :
    Module.End.nilpotentPart (g : End K V) =
      (semisimplePart g : End K V) * ((unipotentPart g : End K V) - 1) :=
  (isMulJordanDecomposition_semisimplePart_unipotentPart
    g).isAdditiveJordanDecomposition.nilpotentPart_eq

/-- `PaperLib.Module.End.nilpotentPart (g : End K V) = (g : End K V) - semisimplePart g`. -/
theorem nilpotentPart_coe_eq_sub_coe_semisimplePart (g : GeneralLinearGroup K V) :
    Module.End.nilpotentPart (g : End K V) =
      (g : End K V) - (semisimplePart g : End K V) := by
  rw [coe_semisimplePart, Module.End.sub_semisimplePart_eq_nilpotentPart]

/-- `(unipotentPart g : End K V) = 1 + (semisimplePart g)⁻¹ * nilpotentPart (g : End K V)`. -/
theorem coe_unipotentPart_eq (g : GeneralLinearGroup K V) :
    (unipotentPart g : End K V) =
      1 + (((semisimplePart g)⁻¹ : GeneralLinearGroup K V) : End K V) *
        Module.End.nilpotentPart (g : End K V) := by
  rw [nilpotentPart_coe_eq, ← mul_assoc, Units.inv_mul, one_mul, add_sub_cancel]

/-- `(unipotentPart g : End K V)` lies in the `K`-subalgebra generated by `(g : End K V)`. -/
theorem coe_unipotentPart_mem_adjoin (g : GeneralLinearGroup K V) :
    (unipotentPart g : End K V) ∈ Algebra.adjoin K {(g : End K V)} := by
  rw [unipotentPart_eq_semisimplePart_inv_mul, Units.val_mul]
  refine Subalgebra.mul_mem _ ?_ (Algebra.self_mem_adjoin_singleton K _)
  exact Algebra.adjoin_singleton_le (coe_semisimplePart_mem_adjoin g)
    (Units.inv_mem_adjoin (semisimplePart g) (IsIntegral.of_finite K _))

/-- The unipotent part of `g` is `1` if and only if `g` is semisimple. -/
theorem unipotentPart_eq_one_iff (g : GeneralLinearGroup K V) :
    unipotentPart g = 1 ↔ IsSemisimple g :=
  ⟨fun h ↦ (by simpa only [h, mul_one] using semisimplePart_mul_unipotentPart g) ▸
    isSemisimple_semisimplePart g, unipotentPart_eq_one_of_isSemisimple⟩

/-- The semisimple part of `g` is `1` if and only if `g` is unipotent. -/
theorem semisimplePart_eq_one_iff (g : GeneralLinearGroup K V) :
    semisimplePart g = 1 ↔ IsUnipotent g :=
  ⟨fun h ↦ (by simpa only [h, one_mul] using semisimplePart_mul_unipotentPart g) ▸
    isUnipotent_unipotentPart g, semisimplePart_eq_one_of_isUnipotent⟩

/-- The multiplicative Jordan–Chevalley decomposition commutes with integer powers `g ^ m`. -/
theorem jordanDecomposition_zpow (g : GeneralLinearGroup K V) (m : ℤ) :
    jordanDecomposition (g ^ m) = (semisimplePart g ^ m, unipotentPart g ^ m) := by
  symm
  refine (eq_jordanDecomposition_iff (g ^ m) _ _).mpr
    ⟨(isSemisimple_semisimplePart g).zpow m, (isUnipotent_unipotentPart g).zpow m,
      ((commute_semisimplePart_unipotentPart g).zpow_left m).zpow_right m, ?_⟩
  conv_lhs => rw [← semisimplePart_mul_unipotentPart g]
  exact (commute_semisimplePart_unipotentPart g).mul_zpow m

@[simp, grind =] theorem semisimplePart_zpow (g : GeneralLinearGroup K V) (m : ℤ) :
    semisimplePart (g ^ m) = semisimplePart g ^ m :=
  (semisimplePart_def _).trans (congrArg Prod.fst (jordanDecomposition_zpow g m))

@[simp, grind =] theorem unipotentPart_zpow (g : GeneralLinearGroup K V) (m : ℤ) :
    unipotentPart (g ^ m) = unipotentPart g ^ m :=
  (unipotentPart_def _).trans (congrArg Prod.snd (jordanDecomposition_zpow g m))

/-- The canonical multiplicative Jordan–Chevalley decomposition of `1` is `(1, 1)`. -/
theorem jordanDecomposition_one : jordanDecomposition (1 : GeneralLinearGroup K V) = (1, 1) :=
  ((eq_jordanDecomposition_iff 1 1 1).mpr isMulJordanDecomposition_one).symm

/-- The semisimple part of the identity automorphism `1` is `1`. -/
@[grind =] theorem semisimplePart_one : semisimplePart (1 : GeneralLinearGroup K V) = 1 :=
  semisimplePart_eq_self isSemisimple_one

/-- The unipotent part of the identity automorphism `1` is `1`. -/
@[grind =] theorem unipotentPart_one : unipotentPart (1 : GeneralLinearGroup K V) = 1 :=
  unipotentPart_eq_self isUnipotent_one

/-- The multiplicative Jordan–Chevalley decomposition commutes with group inversion `g⁻¹`. -/
theorem jordanDecomposition_inv (g : GeneralLinearGroup K V) :
    jordanDecomposition g⁻¹ = ((semisimplePart g)⁻¹, (unipotentPart g)⁻¹) := by
  simpa only [zpow_neg_one] using jordanDecomposition_zpow g (-1)

@[simp, grind =] theorem semisimplePart_inv (g : GeneralLinearGroup K V) :
    semisimplePart g⁻¹ = (semisimplePart g)⁻¹ := by
  simpa only [zpow_neg_one] using semisimplePart_zpow g (-1)

@[simp, grind =] theorem unipotentPart_inv (g : GeneralLinearGroup K V) :
    unipotentPart g⁻¹ = (unipotentPart g)⁻¹ := by
  simpa only [zpow_neg_one] using unipotentPart_zpow g (-1)

/-- The multiplicative Jordan–Chevalley decomposition commutes with natural powers `g ^ n`. -/
theorem jordanDecomposition_pow (g : GeneralLinearGroup K V) (n : ℕ) :
    jordanDecomposition (g ^ n) = (semisimplePart g ^ n, unipotentPart g ^ n) := by
  simpa only [zpow_natCast] using jordanDecomposition_zpow g (n : ℤ)

@[simp, grind =] theorem semisimplePart_pow (g : GeneralLinearGroup K V) (n : ℕ) :
    semisimplePart (g ^ n) = semisimplePart g ^ n := by
  simpa only [zpow_natCast] using semisimplePart_zpow g (n : ℤ)

@[simp, grind =] theorem unipotentPart_pow (g : GeneralLinearGroup K V) (n : ℕ) :
    unipotentPart (g ^ n) = unipotentPart g ^ n := by
  simpa only [zpow_natCast] using unipotentPart_zpow g (n : ℤ)

/-- The multiplicative Jordan–Chevalley decomposition of `ofLinearEquiv g.toLinearEquiv.dualMap`
acts factorwise. -/
theorem jordanDecomposition_ofLinearEquiv_dualMap (g : GeneralLinearGroup K V) :
    jordanDecomposition (ofLinearEquiv g.toLinearEquiv.dualMap) =
      (ofLinearEquiv (semisimplePart g).toLinearEquiv.dualMap,
        ofLinearEquiv (unipotentPart g).toLinearEquiv.dualMap) := by
  symm
  refine (eq_jordanDecomposition_iff (ofLinearEquiv g.toLinearEquiv.dualMap) _ _).mpr
    ⟨(isSemisimple_ofLinearEquiv_dualMap_iff _).mpr (isSemisimple_semisimplePart g),
      (isUnipotent_ofLinearEquiv_dualMap_iff _).mpr (isUnipotent_unipotentPart g), ?_, ?_⟩
  · rw [commute_iff_eq]; ext φ v
    have hc := congrFun (congrArg DFunLike.coe
      (commute_semisimplePart_unipotentPart g).units_val.eq) v
    simpa [mul_apply_eq_comp] using congrArg φ hc.symm
  · ext φ v
    have hm := congrFun (congrArg DFunLike.coe
      (congrArg Units.val (semisimplePart_mul_unipotentPart g))) v
    have hc := congrFun (congrArg DFunLike.coe
      (commute_semisimplePart_unipotentPart g).units_val.eq) v
    simpa [mul_apply_eq_comp] using congrArg φ (hm.symm.trans hc)

@[simp, grind =] theorem semisimplePart_ofLinearEquiv_dualMap (g : GeneralLinearGroup K V) :
    semisimplePart (ofLinearEquiv g.toLinearEquiv.dualMap) =
      ofLinearEquiv (semisimplePart g).toLinearEquiv.dualMap :=
  (semisimplePart_def _).trans (congrArg Prod.fst (jordanDecomposition_ofLinearEquiv_dualMap g))

@[simp, grind =] theorem unipotentPart_ofLinearEquiv_dualMap (g : GeneralLinearGroup K V) :
    unipotentPart (ofLinearEquiv g.toLinearEquiv.dualMap) =
      ofLinearEquiv (unipotentPart g).toLinearEquiv.dualMap :=
  (unipotentPart_def _).trans (congrArg Prod.snd (jordanDecomposition_ofLinearEquiv_dualMap g))

/-- The multiplicative Jordan–Chevalley decomposition of the contragredient automorphism
`ofLinearEquiv g.toLinearEquiv.symm.dualMap` acts factorwise. -/
theorem jordanDecomposition_ofLinearEquiv_symm_dualMap (g : GeneralLinearGroup K V) :
    jordanDecomposition (ofLinearEquiv g.toLinearEquiv.symm.dualMap) =
      (ofLinearEquiv (semisimplePart g).toLinearEquiv.symm.dualMap,
        ofLinearEquiv (unipotentPart g).toLinearEquiv.symm.dualMap) := by
  have hinv : ∀ h : GeneralLinearGroup K V,
      ofLinearEquiv h.toLinearEquiv.symm.dualMap = (ofLinearEquiv h.toLinearEquiv.dualMap)⁻¹ :=
    fun _ ↦ by ext; rfl
  rw [hinv g, hinv (semisimplePart g), hinv (unipotentPart g), jordanDecomposition_inv,
    semisimplePart_ofLinearEquiv_dualMap, unipotentPart_ofLinearEquiv_dualMap]

@[simp, grind =] theorem semisimplePart_ofLinearEquiv_symm_dualMap
    (g : GeneralLinearGroup K V) :
    semisimplePart (ofLinearEquiv g.toLinearEquiv.symm.dualMap) =
      ofLinearEquiv (semisimplePart g).toLinearEquiv.symm.dualMap :=
  (semisimplePart_def _).trans
    (congrArg Prod.fst (jordanDecomposition_ofLinearEquiv_symm_dualMap g))

@[simp, grind =] theorem unipotentPart_ofLinearEquiv_symm_dualMap
    (g : GeneralLinearGroup K V) :
    unipotentPart (ofLinearEquiv g.toLinearEquiv.symm.dualMap) =
      ofLinearEquiv (unipotentPart g).toLinearEquiv.symm.dualMap :=
  (unipotentPart_def _).trans
    (congrArg Prod.snd (jordanDecomposition_ofLinearEquiv_symm_dualMap g))

end PerfectFieldGL

section BaseChangeUnipotent
variable {R A M : Type*} [CommRing R] [CommRing A] [Algebra R A] [AddCommGroup M] [Module R M]

/-- Direct scalar extension `ofLinearEquiv (g.toLinearEquiv.baseChange R A M M)` preserves
unipotence of linear automorphisms over any commutative `R`-algebra `A`. -/
theorem IsUnipotent.ofLinearEquiv_baseChange {g : GeneralLinearGroup R M} (hg : IsUnipotent g) :
    IsUnipotent (ofLinearEquiv (g.toLinearEquiv.baseChange R A M M)) := by
  rw [isUnipotent_ofLinearEquiv_iff]
  have hsub : (g.toLinearEquiv.baseChange R A M M).toLinearMap - 1 =
      _root_.Module.End.baseChangeHom R A M ((g : End R M) - 1) := by rw [map_sub, map_one]; rfl
  exact hsub ▸ ((isUnipotent_def g).mp hg).map (_root_.Module.End.baseChangeHom R A M)

end BaseChangeUnipotent

section BaseChangeSemisimple
variable {K L V : Type*} [Field K] [PerfectField K] [Field L] [Algebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Extending scalars from a perfect field `K` to any field extension `L` preserves semisimplicity
of `ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)`. -/
theorem IsSemisimple.ofLinearEquiv_baseChange {g : GeneralLinearGroup K V} (hg : IsSemisimple g) :
    IsSemisimple (ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)) :=
  (isSemisimple_def _).mpr (Module.End.IsSemisimple.baseChange L ((isSemisimple_def g).mp hg))

end BaseChangeSemisimple

section BaseChangePerfect
variable {K L V : Type*} [Field K] [PerfectField K] [Field L] [PerfectField L] [Algebra K L]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- For any extension `L / K` of perfect fields, the multiplicative Jordan–Chevalley decomposition
commutes with direct scalar extension `ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)`. -/
theorem jordanDecomposition_ofLinearEquiv_baseChange (g : GeneralLinearGroup K V) :
    jordanDecomposition (ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)) =
      (ofLinearEquiv ((semisimplePart g).toLinearEquiv.baseChange K L V V),
        ofLinearEquiv ((unipotentPart g).toLinearEquiv.baseChange K L V V)) := by
  have hmul : ∀ a b : GeneralLinearGroup K V,
      ofLinearEquiv ((a * b).toLinearEquiv.baseChange K L V V) =
        ofLinearEquiv (a.toLinearEquiv.baseChange K L V V) *
          ofLinearEquiv (b.toLinearEquiv.baseChange K L V V) := fun a b ↦ by
    have hab : (a * b).toLinearEquiv = a.toLinearEquiv * b.toLinearEquiv := by ext; rfl
    rw [hab, LinearEquiv.baseChange_mul]; ext; rfl
  symm
  refine (eq_jordanDecomposition_iff
    (ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)) _ _).mpr
    ⟨IsSemisimple.ofLinearEquiv_baseChange (isSemisimple_semisimplePart g),
      IsUnipotent.ofLinearEquiv_baseChange (isUnipotent_unipotentPart g), ?_, ?_⟩
  · rw [commute_iff_eq, ← hmul, ← hmul, (commute_semisimplePart_unipotentPart g).eq]
  · rw [← hmul, semisimplePart_mul_unipotentPart]

@[simp, grind =] theorem semisimplePart_ofLinearEquiv_baseChange (g : GeneralLinearGroup K V) :
    semisimplePart (ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)) =
      ofLinearEquiv ((semisimplePart g).toLinearEquiv.baseChange K L V V) :=
  (semisimplePart_def _).trans
    (congrArg Prod.fst (jordanDecomposition_ofLinearEquiv_baseChange (L := L) g))

@[simp, grind =] theorem unipotentPart_ofLinearEquiv_baseChange (g : GeneralLinearGroup K V) :
    unipotentPart (ofLinearEquiv (g.toLinearEquiv.baseChange K L V V)) =
      ofLinearEquiv ((unipotentPart g).toLinearEquiv.baseChange K L V V) :=
  (unipotentPart_def _).trans
    (congrArg Prod.snd (jordanDecomposition_ofLinearEquiv_baseChange (L := L) g))

end BaseChangePerfect

end LinearMap.GeneralLinearGroup

end PaperLib
