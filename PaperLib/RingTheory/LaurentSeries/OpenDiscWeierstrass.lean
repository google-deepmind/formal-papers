module

public import PaperLib.RingTheory.LaurentSeries.AnalyticElement
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Basic
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Eval
public import TauCeti.RingTheory.PowerSeries.OpenDisc.Rescale
public import TauCeti.RingTheory.PowerSeries.TateAlgebra
public import Mathlib.NumberTheory.Padics.PadicNumbers
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import TauCeti.RingTheory.PowerSeries.OpenDisc.Derivative
import TauCeti.RingTheory.PowerSeries.Weierstrass.Division
import TauCeti.RingTheory.PowerSeries.Weierstrass.Preparation
import TauCeti.RingTheory.PowerSeries.Weierstrass.Strassmann
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Weierstrass Division, Multiplicative Shifts, and Maximum Modulus on the Open Unit Disc

This module develops analytic tools for power series on the open unit disc over complete
ultrametric normed fields, strictly under standard Lean axioms:

1. `weierstrass_division`: Euclidean-type Weierstrass division with sharp Gauss norm estimate on
   Tate algebras `PowerSeries.IsRestricted.subring (R := L) r`.
2. `isUnit_onOpenDisc_of_evalAt_ne_zero`: a power series on the open unit disc over an
   algebraically closed complete ultrametric field with no zeros on the open unit disc is a unit.
3. `shiftedEulerDeriv_affineAlgHom` and `hasSum_coeff_affineAlgHom`: Euler-derivative intertwining
   and infinite-sum coefficient expansion for the canonical `TauCeti` multiplicative shift
   `TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha (by simpa using ha.le)` (`f ↦ f(a (1 + X))`).
4. `isUnit_det_of_eulerDeriv_eq_mul_sub_mul`: invertibility of `det Y` for a fundamental-like
   matrix `Y` with `Y(0) = 1` solving `X Y' = A Y - Y A(0)` with nilpotent `A(0)`.
5. `norm_le_of_forall_evalAt_le`: the maximum-modulus bound on the Gauss norm of a
   `DiscAnalyticElement L L` from pointwise bounds on the punctured open unit disc.
-/

open scoped Topology Polynomial PowerSeries

universe u

namespace LaurentSeries.OpenDiscWeierstrass

public section

/-! ### Section 1: Weierstrass division on Tate algebras -/

/-- Weierstrass division on the Tate algebra `PowerSeries.IsRestricted.subring (R := L) r`:
if `f` is `d`-distinguished (its Gauss norm `‖f‖ ≠ 0` is attained at degree `d` and strictly
greater than all terms of degree `> d`), then every `g` can be written as `g = q * f + R` with
`R` a polynomial of degree `< d` and `‖q‖ * ‖f‖ ≤ ‖g‖`. -/
theorem weierstrass_division {L : Type u} [NormedField L] [IsUltrametricDist L] [CompleteSpace L]
    {r : ℝ} [Fact (0 < r)] (f : PowerSeries.IsRestricted.subring (R := L) r)
    (d : ℕ) (hf_ne : ‖f‖ ≠ 0)
    (hd : ‖(f : L⟦X⟧).coeff d‖ * r ^ d = ‖f‖)
    (hgt : ∀ m : ℕ, d < m → ‖(f : L⟦X⟧).coeff m‖ * r ^ m < ‖f‖)
    (g : PowerSeries.IsRestricted.subring (R := L) r) :
    ∃ (q : PowerSeries.IsRestricted.subring (R := L) r) (R : L[X]),
      R.degree < d ∧ g.val = q.val * f.val + (R : L⟦X⟧) ∧ ‖q‖ * ‖f‖ ≤ ‖g‖ := by
  have hr : 0 < r := Fact.out
  have hf_dist : TauCeti.PowerSeries.IsDistinguished r d (f : L⟦X⟧) := by
    refine ⟨?_, fun m hm ↦ ?_⟩
    · rw [← TauCeti.PowerSeries.norm_eq_gaussNorm]
      exact hd
    · rw [← TauCeti.PowerSeries.norm_eq_gaussNorm]
      exact hgt m hm
  have hf_mul : TauCeti.PowerSeries.IsMulDistinguished r d (f : L⟦X⟧) := by
    rw [TauCeti.PowerSeries.isMulDistinguished_iff_isUnit]
    refine ⟨hf_dist, isUnit_iff_ne_zero.mpr ?_⟩
    intro h0
    rw [h0, norm_zero, zero_mul] at hd
    exact hf_ne hd.symm
  obtain ⟨q₀, r₀, hq₀, hr₀, heq⟩ := hf_mul.exists_mul_add_eq hr f.property g.property
  refine ⟨⟨q₀, hq₀⟩, r₀.trunc d, ?_, ?_, ?_⟩
  · rw [Polynomial.degree_lt_iff_coeff_zero]
    intro m hm
    rw [PowerSeries.coeff_trunc]
    exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hm hlt).elim
  · have hR : ((r₀.trunc d : L[X]) : L⟦X⟧) = r₀ := by
      ext m
      rw [Polynomial.coeff_coe, PowerSeries.coeff_trunc]
      split_ifs with hm
      · rfl
      · exact (hr₀ m (not_lt.mp hm)).symm
    rw [hR, mul_comm, heq]
  · rw [TauCeti.PowerSeries.norm_eq_gaussNorm, TauCeti.PowerSeries.norm_eq_gaussNorm,
      TauCeti.PowerSeries.norm_eq_gaussNorm]
    rw [← heq, mul_comm (f : L⟦X⟧) q₀]
    exact hf_dist.le_gaussNorm_mul_add hr (fun x ↦ norm_mul x _) hq₀ hr₀

/-! ### Section 2: Non-vanishing unit criterion on the open unit disc -/

private lemma isRestricted_coe_poly {L : Type u} [NormedField L] {r : ℝ} (hr : 0 < r)
    (p : L[X]) : (p : L⟦X⟧).IsRestricted r :=
  (PowerSeries.onOpenDisc_coe (R₀ := r + 1) p).isRestricted (by rw [abs_of_pos hr]; linarith)

/-- A power series on the open unit disc over a complete algebraically closed ultrametric field
that does not vanish at any point of the open unit disc is a unit in the ring of analytic
functions on the open unit disc. -/
theorem isUnit_onOpenDisc_of_evalAt_ne_zero {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    (f : PowerSeries.OnOpenDisc.subring L 1)
    (hf : ∀ a : L, ‖a‖ < 1 → (f : L⟦X⟧).evalAt a ≠ 0) :
    IsUnit f := by
  have h0 : PowerSeries.constantCoeff (f : L⟦X⟧) ≠ 0 := by
    have h := hf 0 (by simp)
    simpa [PowerSeries.evalAt_at_zero] using h
  have hf_ne : (f : L⟦X⟧) ≠ 0 := fun h ↦ by simp [h] at h0
  obtain ⟨u, hu⟩ := PowerSeries.isUnit_iff_constantCoeff.mpr (isUnit_iff_ne_zero.mpr h0)
  let invf : L⟦X⟧ := (u⁻¹ : L⟦X⟧ˣ)
  have hmul : (f : L⟦X⟧) * invf = 1 := by
    dsimp [invf]
    rw [← hu]
    exact u.mul_inv
  have hinv_disc : invf.OnOpenDisc 1 := by
    rw [PowerSeries.onOpenDisc_iff]
    intro r hr0 hr1
    have hfr : (f : L⟦X⟧).IsRestricted r :=
      (PowerSeries.OnOpenDisc.mem_subring.mp f.property).isRestricted (by rwa [abs_of_pos hr0])
    obtain ⟨d, hd⟩ := TauCeti.PowerSeries.exists_isDistinguished hr0 hfr hf_ne
    have hd_zero : d = 0 := by
      by_contra hd_ne
      obtain ⟨e, ω, he, hωm, heq⟩ :=
        hd.exists_isUnit_isMonicOfDegree_mul_eq (isUnit_iff_ne_zero.mpr hd.coeff_ne_zero) hr0 hfr
      have hω_deg : ω.degree ≠ 0 := by
        rw [Polynomial.degree_eq_natDegree hωm.ne_zero, hωm.natDegree_eq]
        exact Nat.cast_ne_zero.mpr hd_ne
      obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root ω hω_deg
      have hα_mem : α ∈ ω.roots :=
        (Polynomial.mem_roots hωm.ne_zero).mpr hα_root
      have hα_norm : ‖α‖ ≤ r :=
        hd.norm_le_of_mem_roots_of_isUnit_mul hr0 he hωm.natDegree_eq.le heq hα_mem
      have heval : (f : L⟦X⟧).evalAt α = 0 := by
        rw [← heq, PowerSeries.IsRestricted.evalAt_mul e.property (isRestricted_coe_poly hr0 ω)
          hα_norm, PowerSeries.evalAt_coe, Polynomial.aeval_def, Algebra.algebraMap_self,
          Polynomial.eval₂_id, hα_root, mul_zero]
      exact hf α (hα_norm.trans_lt hr1) heval
    subst hd_zero
    have hunit_r : IsUnit (⟨f.val, hfr⟩ : PowerSeries.IsRestricted.subring (R := L) r) :=
      (TauCeti.PowerSeries.isUnit_iff_isDistinguished_zero hr0 ⟨f.val, hfr⟩).mpr hd
    obtain ⟨v, hv⟩ := hunit_r
    have hv_inv : ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
        PowerSeries.IsRestricted.subring (R := L) r).val = invf := by
      have hv_mul : (f : L⟦X⟧) * ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
          PowerSeries.IsRestricted.subring (R := L) r).val = 1 := by
        have h1 : (v : PowerSeries.IsRestricted.subring (R := L) r) * (v⁻¹ : _) = 1 := v.mul_inv
        have h2 := congrArg Subtype.val h1
        simpa [hv] using h2
      calc ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
            PowerSeries.IsRestricted.subring (R := L) r).val
          = 1 * ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
              PowerSeries.IsRestricted.subring (R := L) r).val := (one_mul _).symm
        _ = (invf * (f : L⟦X⟧)) * ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
              PowerSeries.IsRestricted.subring (R := L) r).val := by rw [mul_comm invf, hmul]
        _ = invf * ((f : L⟦X⟧) * ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
              PowerSeries.IsRestricted.subring (R := L) r).val) := mul_assoc _ _ _
        _ = invf := by rw [hv_mul, mul_one]
    rw [← hv_inv]
    exact ((v⁻¹ : (PowerSeries.IsRestricted.subring (R := L) r)ˣ) :
      PowerSeries.IsRestricted.subring (R := L) r).property
  refine ⟨⟨f, ⟨invf, PowerSeries.OnOpenDisc.mem_subring.mpr hinv_disc⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext hmul
  · exact Subtype.ext (by rw [mul_comm]; exact hmul)

/-! ### Section 3: Multiplicative shift identities on the open unit disc -/

/-- The Euler derivation `X * d⁄dX` conjugates under the canonical multiplicative shift
`TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha (by simpa using ha.le)` (`f ↦ f(a (1 + X))`) to
`(1 + X) * d⁄dX`. -/
theorem shiftedEulerDeriv_affineAlgHom {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {a : L} (ha : ‖a‖ < 1) (f : PowerSeries.OnOpenDisc.subring L 1) :
    (1 + PowerSeries.X) * PowerSeries.derivative
        (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha
          (show ‖a‖ * (1 : ℝ) ≤ 1 by simpa using ha.le) f : L⟦X⟧) =
      (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha
        (show ‖a‖ * (1 : ℝ) ≤ 1 by simpa using ha.le)
        ⟨PowerSeries.X * PowerSeries.derivative f.val,
          PowerSeries.OnOpenDisc.mem_subring.mpr
            (PowerSeries.onOpenDisc_X.mul
              (PowerSeries.OnOpenDisc.mem_subring.mp f.property).derivative)⟩ : L⟦X⟧) := by
  have ha1 : ‖a‖ * (1 : ℝ) ≤ 1 := by simpa using ha.le
  let xSub : PowerSeries.OnOpenDisc.subring L 1 :=
    PowerSeries.OnOpenDisc.polynomialHom Polynomial.X
  have hxSub : (xSub : L⟦X⟧) = PowerSeries.X := by
    simp [xSub, PowerSeries.OnOpenDisc.coe_polynomialHom]
  let dfSub : PowerSeries.OnOpenDisc.subring L 1 :=
    TauCeti.PowerSeries.OnOpenDisc.derivative f
  have hdfSub : (dfSub : L⟦X⟧) = PowerSeries.derivative f.val :=
    TauCeti.PowerSeries.OnOpenDisc.coe_derivative f
  have hsub : (⟨PowerSeries.X * PowerSeries.derivative f.val,
      PowerSeries.OnOpenDisc.mem_subring.mpr
        (PowerSeries.onOpenDisc_X.mul
          (PowerSeries.OnOpenDisc.mem_subring.mp f.property).derivative)⟩ :
      PowerSeries.OnOpenDisc.subring L 1) = xSub * dfSub :=
    Subtype.ext (by simp [hxSub, hdfSub])
  have hderiv := congrArg Subtype.val
    (TauCeti.PowerSeries.OnOpenDisc.derivative_affineAlgHom ha ha1 f)
  rw [TauCeti.PowerSeries.OnOpenDisc.coe_derivative] at hderiv
  have hX := congrArg Subtype.val (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom_X ha ha1)
  have hX' : (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha ha1 xSub : L⟦X⟧) =
      PowerSeries.C a * (1 + PowerSeries.X) := by
    rw [show xSub = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X from rfl, hX]
    simp only [Subring.coe_add, Subring.coe_mul,
      PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.coe_X]
    change PowerSeries.C a + PowerSeries.C a * PowerSeries.X = PowerSeries.C a * (1 + PowerSeries.X)
    ring
  rw [hsub, map_mul, Subring.coe_mul, hX', hderiv]
  change (1 + PowerSeries.X) * (a • (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha ha1 dfSub :
      L⟦X⟧)) = PowerSeries.C a * (1 + PowerSeries.X) *
        (TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha ha1 dfSub : L⟦X⟧)
  rw [PowerSeries.smul_eq_C_mul]
  ring

/-- Infinite-sum expansion of the `k`-th coefficient of the multiplicative shift
`TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha (by simpa using ha.le) f`. -/
theorem hasSum_coeff_affineAlgHom {L : Type u} [NormedField L] [IsUltrametricDist L]
    [CompleteSpace L] {a : L} (ha : ‖a‖ < 1) (f : PowerSeries.OnOpenDisc.subring L 1) (k : ℕ) :
    HasSum (fun m : ℕ ↦ ((m.choose k : L) * f.val.coeff m) * a ^ m)
      ((TauCeti.PowerSeries.OnOpenDisc.affineAlgHom ha
        (show ‖a‖ * (1 : ℝ) ≤ 1 by simpa using ha.le) f : L⟦X⟧).coeff k) := by
  have ha1 : ‖a‖ * (1 : ℝ) ≤ 1 := by simpa using ha.le
  rw [TauCeti.PowerSeries.OnOpenDisc.coe_affineAlgHom ha ha1 f, PowerSeries.coeff_rescale,
    PowerSeries.coeff_taylor]
  have hhd : (PowerSeries.hasseDeriv k f.val).OnOpenDisc 1 :=
    (PowerSeries.OnOpenDisc.mem_subring.mp f.property).hasseDeriv k
  have hsum : HasSum (fun n : ℕ ↦ (PowerSeries.hasseDeriv k f.val).coeff n * a ^ n)
      ((PowerSeries.hasseDeriv k f.val).evalAt a) := by
    simpa [smul_eq_mul] using hhd.hasSum_evalAt (A := L) ha
  have hmul : HasSum (fun n : ℕ ↦ a ^ k * ((PowerSeries.hasseDeriv k f.val).coeff n * a ^ n))
      (a ^ k * (PowerSeries.hasseDeriv k f.val).evalAt a) :=
    hsum.mul_left (a ^ k)
  have hzero : ∑ i ∈ Finset.range k, ((i.choose k : L) * f.val.coeff i) * a ^ i = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi), Nat.cast_zero, zero_mul, zero_mul]
  rw [← add_zero (a ^ k * _), ← hzero, ← hasSum_nat_add_iff k]
  refine hmul.congr_fun fun n ↦ ?_
  rw [PowerSeries.coeff_hasseDeriv, pow_add]
  ring

/-! ### Section 4: Invertibility of `det Y` for regular-singular uniform-part matrices -/

private lemma leibniz_prod {R ι : Type*} [CommRing R] [DecidableEq ι] (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (s : Finset ι) (f : ι → R) :
    δ (∏ i ∈ s, f i) = ∑ i ∈ s, (∏ j ∈ s.erase i, f j) * δ (f i) := by
  induction s using Finset.induction_on with
  | empty =>
    have h1 : δ 1 = 0 := by
      have h := hδ 1 1
      rw [one_mul, mul_one, one_mul] at h
      calc δ 1 = δ 1 + δ 1 - δ 1 := by ring
        _ = δ 1 - δ 1 := by rw [← h]
        _ = 0 := sub_self _
    simp [h1]
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, hδ, ih, Finset.sum_insert ha, Finset.erase_insert ha,
      Finset.mul_sum]
    rw [mul_comm (δ (f a))]
    congr 1
    apply Finset.sum_congr rfl
    intro i hi
    have hia : i ≠ a := ne_of_mem_of_not_mem hi ha
    rw [Finset.erase_insert_of_ne hia.symm, Finset.prod_insert (by simp [ha])]
    ring

private lemma map_det_derivation {R : Type*} [CommRing R] {n : ℕ} (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (M : Matrix (Fin n) (Fin n) R) :
    δ M.det = ∑ i : Fin n, (M.updateRow i (fun j ↦ δ (M i j))).det := by
  classical
  rw [Matrix.det_apply, map_sum]
  have hterm : ∀ σ : Equiv.Perm (Fin n),
      δ (Equiv.Perm.sign σ • ∏ j : Fin n, M (σ j) j) =
        ∑ i : Fin n, Equiv.Perm.sign σ •
          ∏ j : Fin n, (M.updateRow i (fun k ↦ δ (M i k))) (σ j) j := by
    intro σ
    rw [Units.smul_def, map_zsmul, ← Units.smul_def, leibniz_prod δ hδ, Finset.smul_sum]
    refine Fintype.sum_equiv σ (fun j ↦ Equiv.Perm.sign σ •
        ((∏ k ∈ Finset.univ.erase j, M (σ k) k) * δ (M (σ j) j)))
      (fun i ↦ Equiv.Perm.sign σ •
        ∏ k : Fin n, (M.updateRow i (fun l ↦ δ (M i l))) (σ k) k) fun j ↦ ?_
    congr 1
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j), mul_comm]
    congr 1
    · simp [Matrix.updateRow_apply]
    · apply Finset.prod_congr rfl
      intro k hk
      have hkj : σ k ≠ σ j := σ.injective.ne (Finset.ne_of_mem_erase hk)
      simp [Matrix.updateRow_apply, hkj]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  rw [Matrix.det_apply]

private lemma sum_det_updateRow_eq_sum_det_updateCol {R : Type*} [CommRing R] {n : ℕ}
    (M N : Matrix (Fin n) (Fin n) R) :
    ∑ i : Fin n, (M.updateRow i (N i)).det =
      ∑ j : Fin n, (M.updateCol j (fun i ↦ N i j)).det := by
  classical
  simp_rw [Matrix.det_apply]
  rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro σ _
  refine Fintype.sum_equiv σ.symm _ _ fun i ↦ ?_
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  simp only [Matrix.updateRow_apply, Matrix.updateCol_apply]
  by_cases hk : σ k = i
  · have hks : k = σ.symm i := by rw [← hk, Equiv.symm_apply_apply]
    simp [hks]
  · have hks : k ≠ σ.symm i := fun h ↦ hk (by rw [h, Equiv.apply_symm_apply])
    simp [hk, hks]

private lemma derivation_det_of_eq_mul_sub_mul {R : Type*} [CommRing R] {n : ℕ} (δ : R →+ R)
    (hδ : ∀ x y, δ (x * y) = δ x * y + x * δ y) (M P Q : Matrix (Fin n) (Fin n) R)
    (hM : M.map δ = P * M - M * Q) :
    δ M.det = (P.trace - Q.trace) * M.det := by
  classical
  have hrow : ∀ i : Fin n, (fun j ↦ δ (M i j)) = (P * M) i - (M * Q) i := by
    intro i
    ext j
    have h := congrFun (congrFun hM i) j
    simpa [Matrix.map_apply, Matrix.sub_apply] using h
  rw [map_det_derivation δ hδ M]
  have hsplit : ∑ i : Fin n, (M.updateRow i (fun j ↦ δ (M i j))).det =
      (∑ i : Fin n, (M.updateRow i ((P * M) i)).det) -
        ∑ i : Fin n, (M.updateRow i ((M * Q) i)).det := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    have hneg : -((M * Q) i) = (-1 : R) • (M * Q) i := by ext j; simp
    rw [hrow i, sub_eq_add_neg, Matrix.det_updateRow_add, hneg, Matrix.det_updateRow_smul]
    ring
  rw [hsplit]
  have hP : ∑ i : Fin n, (M.updateRow i ((P * M) i)).det = P.trace * M.det := by
    rw [Matrix.trace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    simp only [Matrix.diag_apply]
    have hpm : (P * M) i = ∑ k : Fin n, P i k • M k := by
      ext j
      simp [Matrix.mul_apply, Finset.sum_apply, smul_eq_mul]
    rw [hpm, Matrix.det_updateRow_sum, smul_eq_mul]
  have hQ : ∑ i : Fin n, (M.updateRow i ((M * Q) i)).det = Q.trace * M.det := by
    rw [sum_det_updateRow_eq_sum_det_updateCol M (M * Q), Matrix.trace, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j _
    simp only [Matrix.diag_apply]
    have hmq : (fun i ↦ (M * Q) i j) = fun i ↦ ∑ k : Fin n, Q k j • M i k := by
      ext i
      simp [Matrix.mul_apply, smul_eq_mul, mul_comm]
    rw [hmq, Matrix.det_updateCol_sum, smul_eq_mul]
  rw [hP, hQ, sub_mul]

private lemma derivative_mul_ps {L : Type u} [CommRing L] (f g : L⟦X⟧) :
    PowerSeries.derivative (f * g) =
      PowerSeries.derivative f * g + f * PowerSeries.derivative g := by
  rw [← PowerSeries.hasseDeriv_one_apply, PowerSeries.hasseDeriv_mul]
  simp [Finset.Nat.antidiagonal_succ, PowerSeries.hasseDeriv_zero,
    PowerSeries.hasseDeriv_one_apply, add_comm]

/-- If `Y` is a matrix of analytic functions on the open unit disc with `Y(0) = 1` solving the
regular-singular equation `X Y' = A Y - Y A(0)` where `A(0)` is nilpotent, then `det Y` is a unit
in `PowerSeries.OnOpenDisc.subring L 1`. -/
theorem isUnit_det_of_eulerDeriv_eq_mul_sub_mul {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L] [CharZero L]
    {n : ℕ} (A Y : Matrix (Fin n) (Fin n) (PowerSeries.OnOpenDisc.subring L 1))
    (hnil : (A.map fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)) ^ n = 0)
    (hY0 : Y.map (fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)) = 1)
    (hY : Y.map (fun g ↦ PowerSeries.X * PowerSeries.derivative (g : L⟦X⟧)) =
      A.map Subtype.val * Y.map Subtype.val -
        Y.map Subtype.val * A.map (fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧)))) :
    IsUnit Y.det := by
  let δ : L⟦X⟧ →+ L⟦X⟧ :=
    { toFun := fun f ↦ PowerSeries.X * PowerSeries.derivative f
      map_zero' := by simp
      map_add' := fun f g ↦ by rw [map_add, mul_add] }
  have hδ : ∀ f g : L⟦X⟧, δ (f * g) = δ f * g + f * δ g := by
    intro f g
    change PowerSeries.X * PowerSeries.derivative (f * g) =
      PowerSeries.X * PowerSeries.derivative f * g + f * (PowerSeries.X * PowerSeries.derivative g)
    rw [derivative_mul_ps]
    ring
  have hY' : (Y.map Subtype.val).map δ =
      A.map Subtype.val * Y.map Subtype.val -
        Y.map Subtype.val *
          A.map (fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧))) := by
    simpa [Matrix.map_map, Function.comp_def, δ] using hY
  have hdet_eq := derivation_det_of_eq_mul_sub_mul δ hδ (Y.map Subtype.val)
    (A.map Subtype.val) (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧))) hY'
  have htr0 : (A.map fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)).trace = 0 :=
    IsNilpotent.eq_zero (Matrix.isNilpotent_trace_of_isNilpotent ⟨n, hnil⟩)
  have htrC : (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧))).trace = 0 := by
    have h1 : (A.map fun g ↦ PowerSeries.C (PowerSeries.constantCoeff (g : L⟦X⟧))).trace =
        PowerSeries.C ((A.map fun g ↦ PowerSeries.constantCoeff (g : L⟦X⟧)).trace) := by
      simp [Matrix.trace, Matrix.diag, map_sum]
    rw [h1, htr0, map_zero]
  have hdet_val : (Y.map Subtype.val).det = (Y.det : L⟦X⟧) := by
    have h := RingHom.map_det (PowerSeries.OnOpenDisc.subring L 1).subtype Y
    exact h.symm
  have htr_val : (A.map Subtype.val).trace = (A.trace : L⟦X⟧) := by
    simp [Matrix.trace, Matrix.diag]
  rw [hdet_val, htr_val, htrC, sub_zero] at hdet_eq
  have hdet0 : PowerSeries.constantCoeff (Y.det : L⟦X⟧) = 1 := by
    let φ : PowerSeries.OnOpenDisc.subring L 1 →+* L :=
      PowerSeries.constantCoeff.comp (PowerSeries.OnOpenDisc.subring L 1).subtype
    have h1 : φ Y.det = (Y.map φ).det := RingHom.map_det φ Y
    change φ Y.det = 1
    rw [h1]
    have h2 : Y.map φ = 1 := hY0
    rw [h2, Matrix.det_one]
  apply isUnit_onOpenDisc_of_evalAt_ne_zero
  intro a ha hfa
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0, PowerSeries.evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply, hdet0] at hfa
    exact one_ne_zero hfa
  let g : PowerSeries.OnOpenDisc.subring L 1 := TauCeti.PowerSeries.OnOpenDisc.taylorHom ha Y.det
  let t : PowerSeries.OnOpenDisc.subring L 1 := TauCeti.PowerSeries.OnOpenDisc.taylorHom ha A.trace
  have hg_ode : (PowerSeries.C a + PowerSeries.X) * PowerSeries.derivative g.val =
      t.val * g.val := by
    let xSub : PowerSeries.OnOpenDisc.subring L 1 :=
      PowerSeries.OnOpenDisc.polynomialHom Polynomial.X
    let dYSub : PowerSeries.OnOpenDisc.subring L 1 :=
      TauCeti.PowerSeries.OnOpenDisc.derivative Y.det
    have hsub_eq : xSub * dYSub = A.trace * Y.det := Subtype.ext <| by
      simpa [xSub, dYSub, δ, PowerSeries.OnOpenDisc.coe_polynomialHom,
        TauCeti.PowerSeries.OnOpenDisc.coe_derivative] using hdet_eq
    have hshift_eq := congrArg (fun z ↦ (TauCeti.PowerSeries.OnOpenDisc.taylorHom ha z).val) hsub_eq
    simp only [map_mul, Subring.coe_mul] at hshift_eq
    have hX : (TauCeti.PowerSeries.OnOpenDisc.taylorHom ha xSub : L⟦X⟧) =
        PowerSeries.C a + PowerSeries.X := by
      have hX0 := congrArg Subtype.val
        (TauCeti.PowerSeries.OnOpenDisc.taylorHom_polynomialHom ha (Polynomial.X : L[X]))
      rw [show xSub = PowerSeries.OnOpenDisc.polynomialHom Polynomial.X from rfl, hX0,
        PowerSeries.OnOpenDisc.coe_polynomialHom, Polynomial.taylor_X]
      simp [add_comm]
    have hD : (TauCeti.PowerSeries.OnOpenDisc.taylorHom ha dYSub : L⟦X⟧) =
        PowerSeries.derivative g.val := by
      rw [← TauCeti.PowerSeries.OnOpenDisc.derivative_taylorHom ha Y.det,
        TauCeti.PowerSeries.OnOpenDisc.coe_derivative]
    rw [hX, hD] at hshift_eq
    exact hshift_eq
  have hg_zero : ∀ k : ℕ, g.val.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | ind k ih =>
      rcases k with _ | k
      · rw [show g.val = PowerSeries.taylor a Y.det.val from
            TauCeti.PowerSeries.OnOpenDisc.coe_taylorHom ha Y.det,
          PowerSeries.coeff_taylor, PowerSeries.hasseDeriv_zero, LinearMap.id_apply, hfa]
      · have hcoeff := congrArg (PowerSeries.coeff k) hg_ode
        have hrhs : (t.val * g.val).coeff k = 0 := by
          rw [PowerSeries.coeff_mul]
          apply Finset.sum_eq_zero
          intro ij hij
          have hj : ij.2 < k + 1 := by
            have := Finset.mem_antidiagonal.mp hij
            omega
          rw [ih ij.2 hj, mul_zero]
        have hlhs : ((PowerSeries.C a + PowerSeries.X) * PowerSeries.derivative g.val).coeff k =
            a * ((k + 1 : L) * g.val.coeff (k + 1)) := by
          rw [add_mul, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative]
          have hx : (PowerSeries.X * PowerSeries.derivative g.val).coeff k = 0 := by
            rcases k with _ | k'
            · simp
            · rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
                ih (k' + 1) (by omega), zero_mul]
          rw [hx, add_zero]
          ring
        rw [hlhs, hrhs] at hcoeff
        have hk1 : ((k + 1 : ℕ) : L) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
        have hmul0 : (a * ((k + 1 : ℕ) : L)) * g.val.coeff (k + 1) = 0 := by
          push_cast
          rw [mul_assoc, hcoeff]
        exact (mul_eq_zero.mp hmul0).resolve_left (mul_ne_zero ha0 hk1)
  have hg0 : g.val = 0 := by
    ext k
    rw [hg_zero k, map_zero]
  have heval_neg : g.val.evalAt (-a) = 1 := by
    rw [show g.val = PowerSeries.taylor a Y.det.val from
          TauCeti.PowerSeries.OnOpenDisc.coe_taylorHom ha Y.det,
      PowerSeries.OnOpenDisc.evalAt_taylor
        (PowerSeries.OnOpenDisc.mem_subring.mp Y.det.property) ha (by simpa using ha),
      neg_add_cancel, PowerSeries.evalAt_at_zero, Algebra.algebraMap_self, RingHom.id_apply, hdet0]
  rw [hg0, PowerSeries.evalAt_zero] at heval_neg
  exact zero_ne_one heval_neg

/-! ### Section 5: Maximum-modulus bound for open-disc analytic elements -/

private lemma norm_natCast_eq_one_of_not_dvd (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [NormedAlgebra ℚ_[p] L] {q : ℕ} (hq : ¬ p ∣ q) :
    ‖(q : L)‖ = 1 := by
  have h1 : (q : L) = algebraMap ℚ_[p] L (q : ℚ_[p]) := by simp
  rw [h1, norm_algebraMap, norm_one, mul_one]
  have h2 : (q : ℚ_[p]) = ((q : ℚ) : ℚ_[p]) := by simp
  rw [h2, Padic.eq_padicNorm]
  have hq0 : q ≠ 0 := fun h ↦ hq (by rw [h]; exact dvd_zero p)
  have hq0' : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq0
  have hval : padicValRat p (q : ℚ) = 0 := by
    rw [padicValRat.of_nat, multiplicity_eq_zero_of_not_dvd hq, Nat.cast_zero]
  rw [padicNorm.eq_zpow_of_ne_zero hq0', hval, neg_zero, zpow_zero, Rat.cast_one]

private lemma norm_prime_eq_inv (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [NormedAlgebra ℚ_[p] L] :
    ‖(p : L)‖ = (p : ℝ)⁻¹ := by
  have h1 : (p : L) = algebraMap ℚ_[p] L (p : ℚ_[p]) := by simp
  rw [h1, norm_algebraMap, norm_one, mul_one]
  have h2 : (p : ℚ_[p]) = ((p : ℚ) : ℚ_[p]) := by simp
  rw [h2, Padic.eq_padicNorm, padicNorm.padicNorm_p_of_prime]
  simp

private lemma norm_coeff_mul_le_of_forall_le {L : Type u} [NormedField L] [IsUltrametricDist L]
    {P Q : L[X]} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (hP : ∀ k, ‖P.coeff k‖ ≤ C₁) (hQ : ∀ k, ‖Q.coeff k‖ ≤ C₂) (k : ℕ) :
    ‖(P * Q).coeff k‖ ≤ C₁ * C₂ := by
  rw [Polynomial.coeff_mul]
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (mul_nonneg hC₁ hC₂) fun ij _ ↦ ?_
  rw [norm_mul]
  exact mul_le_mul (hP ij.1) (hQ ij.2) (norm_nonneg _) hC₁

private lemma norm_coeff_prod_le_one {L : Type u} {ι : Type*} [NormedField L]
    [IsUltrametricDist L] (s : Finset ι) (f : ι → L[X])
    (hf : ∀ i ∈ s, ∀ k, ‖(f i).coeff k‖ ≤ 1) (k : ℕ) :
    ‖(∏ i ∈ s, f i).coeff k‖ ≤ 1 := by
  classical
  induction s using Finset.induction_on generalizing k with
  | empty =>
    rw [Finset.prod_empty, Polynomial.coeff_one]
    split_ifs <;> simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hmul := norm_coeff_mul_le_of_forall_le zero_le_one zero_le_one
      (hf a (Finset.mem_insert_self a s))
      (fun m ↦ ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)) m) k
    simpa using hmul

private lemma finset_prod_le_one_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) :
    ∏ i ∈ s, f i ≤ 1 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hfa0 : 0 ≤ f a := h0 a (Finset.mem_insert_self a s)
    have hfa1 : f a ≤ 1 := h1 a (Finset.mem_insert_self a s)
    have hs0 : 0 ≤ ∏ i ∈ s, f i :=
      Finset.prod_nonneg fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi)
    have hs1 : ∏ i ∈ s, f i ≤ 1 :=
      ih (fun i hi ↦ h0 i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ h1 i (Finset.mem_insert_of_mem hi))
    nlinarith

private lemma exists_root_of_unity_norm_eval_eq (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [IsAlgClosed L] [NormedAlgebra ℚ_[p] L]
    {Q : L[X]} {d : ℕ} (hdeg : Q.natDegree ≤ d)
    (hM : 0 < ‖Q.coeff d‖) (hle : ∀ k, ‖Q.coeff k‖ ≤ ‖Q.coeff d‖) :
    ∃ ζ : L, ‖ζ‖ = 1 ∧ ‖Q.eval ζ‖ = ‖Q.coeff d‖ := by
  classical
  let q : ℕ := p * (d + 1) + 1
  have hp_ge2 : 2 ≤ p := (Fact.out : p.Prime).two_le
  have hq_gt : d + 1 < q := by dsimp [q]; nlinarith
  have hq_pos : 0 < q := by omega
  have hndvd : ¬ p ∣ q := by
    intro h
    have h1 : p ∣ 1 := (Nat.dvd_add_right (dvd_mul_right p (d + 1))).mp h
    exact (Fact.out : p.Prime).not_dvd_one h1
  have hnorm_q : ‖(q : L)‖ = 1 := norm_natCast_eq_one_of_not_dvd p hndvd
  have hq_ne : (q : L) ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hnorm_q
    exact zero_ne_one hnorm_q
  let Φ : L[X] := Polynomial.X ^ q - Polynomial.C (1 : L)
  have hΦ_monic : Φ.Monic := Polynomial.monic_X_pow_sub_C 1 hq_pos.ne'
  have hΦ_deg : Φ.natDegree = q := Polynomial.natDegree_X_pow_sub_C (1 : L)
  have hΦ_deriv : Polynomial.derivative Φ = Polynomial.C (q : L) * Polynomial.X ^ (q - 1) := by
    simp [Φ, Polynomial.derivative_X_pow]
  have hΦ_sep : Φ.Separable := Polynomial.separable_X_pow_sub_C (1 : L) hq_ne one_ne_zero
  have hΦ_splits : Φ.Splits := IsAlgClosed.splits Φ
  have hroots_card : Φ.roots.card = q := by
    rw [← hΦ_deg]
    exact Polynomial.splits_iff_card_roots.mp hΦ_splits
  have hroots_nodup : Φ.roots.Nodup := Polynomial.nodup_roots hΦ_sep
  let S : Finset L := Φ.roots.toFinset
  have hS_card : S.card = q := by
    rw [Multiset.toFinset_card_of_nodup hroots_nodup, hroots_card]
  have hS_norm : ∀ ζ ∈ S, ‖ζ‖ = 1 := by
    intro ζ hζ
    have hroot : Φ.IsRoot ζ := (Polynomial.mem_roots hΦ_monic.ne_zero).mp
      (Multiset.mem_toFinset.mp hζ)
    have hpow : ζ ^ q = 1 := sub_eq_zero.mp (by simpa [Φ] using hroot)
    have hn : ‖ζ‖ ^ q = 1 := by rw [← norm_pow, hpow, norm_one]
    have hnn : 0 ≤ ‖ζ‖ := norm_nonneg ζ
    rcases lt_trichotomy ‖ζ‖ 1 with hlt | heq | hgt
    · linarith [pow_lt_one₀ hnn hlt hq_pos.ne']
    · exact heq
    · linarith [one_lt_pow₀ hgt hq_pos.ne']
  have hΦ_prod : Φ = ∏ ω ∈ S, (Polynomial.X - Polynomial.C ω) := by
    have h := hΦ_splits.eq_prod_roots
    rw [hΦ_monic.leadingCoeff, map_one, one_mul] at h
    have hS_val : S.val = Φ.roots := by
      dsimp [S]
      exact Multiset.dedup_eq_self.mpr hroots_nodup
    rw [Finset.prod_eq_multiset_prod, hS_val]
    exact h
  have hS_dist : ∀ ζ ∈ S, ∀ η ∈ S, ζ ≠ η → ‖ζ - η‖ = 1 := by
    intro ζ hζ η hη hne
    have hle1 : ‖ζ - η‖ ≤ 1 := by
      rw [sub_eq_add_neg]
      calc ‖ζ + -η‖ ≤ max ‖ζ‖ ‖-η‖ := IsUltrametricDist.norm_add_le_max ζ (-η)
        _ = 1 := by rw [norm_neg, hS_norm ζ hζ, hS_norm η hη, max_self]
    have hderiv_prod : (Polynomial.derivative Φ).eval ζ = ∏ ω ∈ S.erase ζ, (ζ - ω) := by
      have hlp := leibniz_prod (Polynomial.derivative (R := L)).toAddMonoidHom
        (fun a b ↦ by simp [Polynomial.derivative_mul, mul_comm]) S
        (fun ω ↦ Polynomial.X - Polynomial.C ω)
      rw [hΦ_prod]
      change (Polynomial.derivative.toAddMonoidHom (∏ ω ∈ S, (Polynomial.X - Polynomial.C ω))).eval
        ζ = _
      rw [hlp, show (∑ i ∈ S, (∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C j)) *
          Polynomial.derivative.toAddMonoidHom (Polynomial.X - Polynomial.C i)).eval ζ =
          ∑ i ∈ S, ((∏ j ∈ S.erase i, (Polynomial.X - Polynomial.C j)) *
            Polynomial.derivative.toAddMonoidHom (Polynomial.X - Polynomial.C i)).eval ζ from
        map_sum (Polynomial.evalRingHom ζ) _ S]
      rw [Finset.sum_eq_single ζ]
      · simp [Polynomial.eval_prod]
      · intro ω hω hωζ
        rw [Polynomial.eval_mul, Polynomial.eval_prod]
        have hzero : ∏ x ∈ S.erase ω, (ζ - x) = 0 :=
          Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hωζ.symm, hζ⟩) (sub_self ζ)
        simp [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, hzero]
      · intro h; exact (h hζ).elim
    have hderiv_norm : ‖(Polynomial.derivative Φ).eval ζ‖ = 1 := by
      rw [hΦ_deriv, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X,
        norm_mul, norm_pow, hnorm_q, hS_norm ζ hζ, one_pow, mul_one]
    have hprod_norm : ∏ ω ∈ S.erase ζ, ‖ζ - ω‖ = 1 := by
      rw [← norm_prod, ← hderiv_prod, hderiv_norm]
    have hη_mem : η ∈ S.erase ζ := Finset.mem_erase.mpr ⟨hne.symm, hη⟩
    have hrest_le : ∏ ω ∈ (S.erase ζ).erase η, ‖ζ - ω‖ ≤ 1 := by
      refine finset_prod_le_one_of_nonneg _ _ (fun _ _ ↦ norm_nonneg _) fun ω hω ↦ ?_
      have hωS : ω ∈ S := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hω)
      rw [sub_eq_add_neg]
      calc ‖ζ + -ω‖ ≤ max ‖ζ‖ ‖-ω‖ := IsUltrametricDist.norm_add_le_max ζ (-ω)
        _ = 1 := by rw [norm_neg, hS_norm ζ hζ, hS_norm ω hωS, max_self]
    rw [← Finset.mul_prod_erase (S.erase ζ) _ hη_mem] at hprod_norm
    have hge1 : 1 ≤ ‖ζ - η‖ := by
      nlinarith [norm_nonneg (ζ - η),
        Finset.prod_nonneg (s := (S.erase ζ).erase η) (f := fun ω ↦ ‖ζ - ω‖)
          fun _ _ ↦ norm_nonneg _]
    exact le_antisymm hle1 hge1
  by_contra hall
  push Not at hall
  have hlt_all : ∀ ζ ∈ S, ‖Q.eval ζ‖ < ‖Q.coeff d‖ := by
    intro ζ hζ
    have hle_eval : ‖Q.eval ζ‖ ≤ ‖Q.coeff d‖ := by
      rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hdeg)]
      refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hM.le fun k _ ↦ ?_
      rw [norm_mul, norm_pow, hS_norm ζ hζ, one_pow, mul_one]
      exact hle k
    exact lt_of_le_of_ne hle_eval (hall ζ (hS_norm ζ hζ))
  obtain ⟨T, hTS, hT_card⟩ := Finset.exists_subset_card_eq (by omega : d + 1 ≤ S.card)
  have hQ_deg_lt : Q.degree < T.card := by
    rw [hT_card]
    by_cases hQ0 : Q = 0
    · rw [hQ0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe _
    · rw [Polynomial.degree_eq_natDegree hQ0]
      exact_mod_cast Nat.lt_succ_of_le hdeg
  have hinterp := Lagrange.eq_interpolate (v := id) (s := T) (Set.injOn_id (T : Set L)) hQ_deg_lt
  have hbasis_norm : ∀ ζ ∈ T, ∀ k, ‖(Lagrange.basis T id ζ).coeff k‖ ≤ 1 := by
    intro ζ hζ k
    rw [Lagrange.basis]
    refine norm_coeff_prod_le_one (T.erase ζ) _ (fun η hη m ↦ ?_) k
    have hη_ne : η ≠ ζ := Finset.ne_of_mem_erase hη
    have hζS : ζ ∈ S := hTS hζ
    have hηS : η ∈ S := hTS (Finset.mem_of_mem_erase hη)
    have hden : ‖(ζ - η)⁻¹‖ = 1 := by rw [norm_inv, hS_dist ζ hζS η hηS hη_ne.symm, inv_one]
    rw [Lagrange.basisDivisor, Polynomial.coeff_C_mul, Polynomial.coeff_sub, Polynomial.coeff_X,
      Polynomial.coeff_C, norm_mul]
    simp only [id_eq]
    rw [hden, one_mul]
    rcases m with _ | _ | m
    · simp [hS_norm η hηS]
    · simp
    · simp
  have hcoeff_lt : ‖Q.coeff d‖ < ‖Q.coeff d‖ := by
    conv_lhs => rw [hinterp]
    rw [Lagrange.interpolate_apply]
    have hcoeff_sum : (∑ ζ ∈ T, Polynomial.C (Q.eval (id ζ)) * Lagrange.basis T id ζ).coeff d =
        ∑ ζ ∈ T, (Polynomial.C (Q.eval ζ) * Lagrange.basis T id ζ).coeff d := by
      simp
    rw [hcoeff_sum]
    have hT_ne : T.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨ζ₀, hζ₀, hmax⟩ := Finset.exists_max_image T
      (fun ζ ↦ ‖(Polynomial.C (Q.eval ζ) * Lagrange.basis T id ζ).coeff d‖) hT_ne
    have hsum_le : ‖∑ ζ ∈ T, (Polynomial.C (Q.eval ζ) * Lagrange.basis T id ζ).coeff d‖ ≤
        ‖(Polynomial.C (Q.eval ζ₀) * Lagrange.basis T id ζ₀).coeff d‖ :=
      IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (norm_nonneg _) fun ζ hζ ↦ hmax ζ hζ
    calc ‖∑ ζ ∈ T, (Polynomial.C (Q.eval ζ) * Lagrange.basis T id ζ).coeff d‖
        ≤ ‖(Polynomial.C (Q.eval ζ₀) * Lagrange.basis T id ζ₀).coeff d‖ := hsum_le
      _ = ‖Q.eval ζ₀‖ * ‖(Lagrange.basis T id ζ₀).coeff d‖ := by
          rw [Polynomial.coeff_C_mul, norm_mul]
      _ ≤ ‖Q.eval ζ₀‖ * 1 := mul_le_mul_of_nonneg_left (hbasis_norm ζ₀ hζ₀ d) (norm_nonneg _)
      _ = ‖Q.eval ζ₀‖ := mul_one _
      _ < ‖Q.coeff d‖ := hlt_all ζ₀ (hTS hζ₀)
  exact lt_irrefl _ hcoeff_lt

private lemma exists_norm_tendsto_one (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsAlgClosed L] [NormedAlgebra ℚ_[p] L] :
    ∃ c : ℕ → L, (∀ k, 0 < ‖c k‖ ∧ ‖c k‖ < 1) ∧
      Filter.Tendsto (fun k ↦ ‖c k‖) Filter.atTop (𝓝 1) := by
  have hp_gt1 : (1 : ℝ) < p := Nat.one_lt_cast.mpr (Fact.out : p.Prime).one_lt
  have hpinv_pos : (0 : ℝ) < (p : ℝ)⁻¹ := inv_pos.mpr (by positivity)
  have hpinv_lt1 : (p : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hp_gt1
  have hroot : ∀ k : ℕ, ∃ x : L, x ^ (k + 1) = (p : L) := by
    intro k
    have hdeg : (Polynomial.X ^ (k + 1) - Polynomial.C (p : L)).degree ≠ 0 := by
      rw [Polynomial.degree_X_pow_sub_C (Nat.succ_pos k)]
      exact Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)
    obtain ⟨x, hx⟩ := IsAlgClosed.exists_root _ hdeg
    exact ⟨x, sub_eq_zero.mp (by simpa using hx)⟩
  choose c hc using hroot
  have hnorm_pow : ∀ k : ℕ, ‖c k‖ ^ (k + 1) = (p : ℝ)⁻¹ := by
    intro k
    rw [← norm_pow, hc k, norm_prime_eq_inv p]
  have hbounds : ∀ k : ℕ, 0 < ‖c k‖ ∧ ‖c k‖ < 1 := by
    intro k
    have h0 : 0 < ‖c k‖ := by
      by_contra h
      have h0' : ‖c k‖ = 0 := le_antisymm (not_lt.mp h) (norm_nonneg _)
      have hp0 := hnorm_pow k
      rw [h0', zero_pow (Nat.succ_ne_zero k)] at hp0
      exact hpinv_pos.ne hp0
    have h1 : ‖c k‖ < 1 := by
      by_contra h
      have hge : 1 ≤ ‖c k‖ := not_lt.mp h
      have hpow_ge : 1 ≤ ‖c k‖ ^ (k + 1) := one_le_pow₀ hge
      linarith [hnorm_pow k]
    exact ⟨h0, h1⟩
  have hnorm_rpow : ∀ k : ℕ, ‖c k‖ = ((p : ℝ)⁻¹) ^ ((k + 1 : ℝ)⁻¹) := by
    intro k
    have h := congrArg (fun t : ℝ ↦ t ^ ((k + 1 : ℝ)⁻¹)) (hnorm_pow k)
    rw [← Real.rpow_natCast ‖c k‖ (k + 1), ← Real.rpow_mul (norm_nonneg _), Nat.cast_add,
      Nat.cast_one, mul_inv_cancel₀ (by positivity), Real.rpow_one] at h
    exact h
  refine ⟨c, hbounds, ?_⟩
  simp_rw [hnorm_rpow]
  have hexp : Filter.Tendsto (fun k : ℕ ↦ ((k : ℝ) + 1)⁻¹) Filter.atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp
      (Filter.tendsto_atTop_add_const_right _ 1 tendsto_natCast_atTop_atTop)
  have hlim : Filter.Tendsto (fun k : ℕ ↦ ((p : ℝ)⁻¹) ^ (((k : ℝ) + 1)⁻¹)) Filter.atTop
      (𝓝 (((p : ℝ)⁻¹) ^ (0 : ℝ))) :=
    (Real.continuousAt_const_rpow hpinv_pos.ne').tendsto.comp hexp
  simpa [Real.rpow_zero] using hlim

/-- Maximum-modulus bound for open-disc analytic elements: if `g ∈ DiscAnalyticElement L L`
satisfies `‖(toPowerSeries g).evalAt a‖ ≤ C` on the punctured open unit disc `0 < ‖a‖ < 1`, then
the Gauss norm `‖(g : AnalyticElement L)‖` is at most `C`. -/
theorem norm_le_of_forall_evalAt_le (p : ℕ) [Fact p.Prime] {L : Type u}
    [NormedField L] [IsUltrametricDist L] [CompleteSpace L] [IsAlgClosed L]
    [NormedAlgebra ℚ_[p] L]
    (g : DiscAnalyticElement L L) {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ a : L, 0 < ‖a‖ → ‖a‖ < 1 →
      ‖(DiscAnalyticElement.toPowerSeries (fun _ ↦ rfl) g).evalAt a‖ ≤ C) :
    ‖(g : AnalyticElement L)‖ ≤ C := by
  let f : L⟦X⟧ := DiscAnalyticElement.toPowerSeries (fun _ ↦ rfl) g
  have hf_bdd : ∀ m : ℕ, ‖f.coeff m‖ ≤ ‖(g : AnalyticElement L)‖ := by
    intro m
    change ‖(DiscAnalyticElement.toPowerSeries (fun _ ↦ rfl) g).coeff m‖ ≤ ‖g.val.val‖
    rw [DiscAnalyticElement.coeff_toPowerSeries]
    exact (AmiceRing.norm_le_iff.mp le_rfl) m
  have hf_disc : f.OnOpenDisc 1 :=
    PowerSeries.onOpenDisc_of_bddAbove_norm_coeff ⟨‖(g : AnalyticElement L)‖,
      by rintro _ ⟨m, rfl⟩; exact hf_bdd m⟩
  have hgauss_le : ∀ c : L, 0 < ‖c‖ → ‖c‖ < 1 → f.gaussNorm norm ‖c‖ ≤ C := by
    intro c hc0 hc1
    by_contra hgt
    push Not at hgt
    let r : ℝ := ‖c‖
    have hfr : f.IsRestricted r := hf_disc.isRestricted (by rwa [abs_of_pos hc0])
    have hf_ne : f ≠ 0 := by
      intro hf0
      have hg0 : f.gaussNorm norm r = 0 := by
        rw [hf0]
        exact PowerSeries.gaussNorm_zero norm r norm_zero
      linarith
    obtain ⟨d, hd⟩ := TauCeti.PowerSeries.exists_isDistinguished hc0 hfr hf_ne
    let P : L[X] := f.trunc (d + 1)
    let Q : L[X] := ∑ k ∈ Finset.range (d + 1), Polynomial.monomial k (f.coeff k * c ^ k)
    have hQ_coeff : ∀ k : ℕ, Q.coeff k = if k < d + 1 then f.coeff k * c ^ k else 0 := by
      intro k
      have hsum : Q.coeff k =
          ∑ i ∈ Finset.range (d + 1), (Polynomial.monomial i (f.coeff i * c ^ i)).coeff k := by
        simp [Q]
      rw [hsum]
      simp_rw [Polynomial.coeff_monomial]
      split_ifs with hk
      · rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [hik]
        · intro h; exact (h (Finset.mem_range.mpr hk)).elim
      · apply Finset.sum_eq_zero
        intro i hi
        have hik : i ≠ k := by
          have := Finset.mem_range.mp hi
          omega
        simp [hik]
    have hQ_deg : Q.natDegree ≤ d := by
      refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk ↦ ?_
      rw [hQ_coeff]
      have hnot : ¬ k < d + 1 := by omega
      simp [hnot]
    have hQ_d : ‖Q.coeff d‖ = f.gaussNorm norm r := by
      rw [hQ_coeff, ite_eq_left_iff.mpr fun hnot ↦ (hnot (Nat.lt_succ_self d)).elim,
        norm_mul, norm_pow]
      exact hd.norm_coeff_mul_pow_eq
    have hQ_le : ∀ k : ℕ, ‖Q.coeff k‖ ≤ ‖Q.coeff d‖ := by
      intro k
      rw [hQ_d, hQ_coeff]
      split_ifs with hk
      · rw [norm_mul, norm_pow]
        exact PowerSeries.le_gaussNorm norm r f
          (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hfr) k
      · simp [PowerSeries.gaussNorm_nonneg norm r f norm_nonneg]
    have hQ_pos : 0 < ‖Q.coeff d‖ := by rw [hQ_d]; exact hd.gaussNorm_pos
    obtain ⟨ζ, hζ_norm, hζ_eval⟩ :=
      exists_root_of_unity_norm_eval_eq p hQ_deg hQ_pos hQ_le
    let a : L := c * ζ
    have ha_norm : ‖a‖ = r := by rw [norm_mul, hζ_norm, mul_one]
    have ha0 : 0 < ‖a‖ := by rw [ha_norm]; exact hc0
    have ha1 : ‖a‖ < 1 := by rw [ha_norm]; exact hc1
    have hP_eval : (P : L⟦X⟧).evalAt a = Q.eval ζ := by
      rw [PowerSeries.evalAt_coe, Polynomial.aeval_def, Algebra.algebraMap_self,
        Polynomial.eval₂_id]
      have hP_deg : P.natDegree < d + 1 := by
        by_cases hP0 : P = 0
        · rw [hP0, Polynomial.natDegree_zero]; exact Nat.succ_pos d
        · refine (Polynomial.natDegree_lt_iff_degree_lt hP0).mpr ?_
          rw [Polynomial.degree_lt_iff_coeff_zero]
          intro m hm
          rw [PowerSeries.coeff_trunc]
          exact ite_eq_right_iff.mpr fun hlt ↦ (not_lt.mpr hm hlt).elim
      rw [Polynomial.eval_eq_sum_range' hP_deg]
      rw [show Q.eval ζ =
          ∑ k ∈ Finset.range (d + 1), (Polynomial.monomial k (f.coeff k * c ^ k)).eval ζ from
        map_sum (Polynomial.evalRingHom ζ) _ (Finset.range (d + 1))]
      apply Finset.sum_congr rfl
      intro k hk
      rw [PowerSeries.coeff_trunc,
        ite_eq_left_iff.mpr fun hnot ↦ (hnot (Finset.mem_range.mp hk)).elim,
        Polynomial.eval_monomial, mul_pow]
      ring
    have htail_r : (f - (P : L⟦X⟧)).IsRestricted r :=
      hfr.sub (isRestricted_coe_poly hc0 P)
    have htail_lt : ‖(f - (P : L⟦X⟧)).evalAt a‖ < f.gaussNorm norm r := by
      calc ‖(f - (P : L⟦X⟧)).evalAt a‖
          ≤ (f - (P : L⟦X⟧)).gaussNorm norm r :=
            PowerSeries.norm_evalAt_le_gaussNorm
              (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted htail_r) ha_norm.le
        _ < f.gaussNorm norm r := hd.gaussNorm_sub_trunc_lt hc0 hfr
    have hfeval : f.evalAt a = (P : L⟦X⟧).evalAt a + (f - (P : L⟦X⟧)).evalAt a := by
      rw [← PowerSeries.IsRestricted.evalAt_add (isRestricted_coe_poly hc0 P) htail_r
        ha_norm.le, add_sub_cancel]
    have hnorm_P : ‖(P : L⟦X⟧).evalAt a‖ = f.gaussNorm norm r := by
      rw [hP_eval, hζ_eval, hQ_d]
    have hnorm_f : ‖f.evalAt a‖ = f.gaussNorm norm r := by
      rw [hfeval, IsUltrametricDist.norm_add_eq_max_of_norm_ne_norm (by linarith : _ ≠ _),
        hnorm_P, max_eq_left htail_lt.le]
    have hbound := h a ha0 ha1
    change ‖f.evalAt a‖ ≤ C at hbound
    linarith
  have hcoeff_le : ∀ m : ℕ, ‖f.coeff m‖ ≤ C := by
    intro m
    obtain ⟨c, hc_bounds, hc_tend⟩ := exists_norm_tendsto_one p (L := L)
    have hseq : ∀ k : ℕ, ‖f.coeff m‖ * ‖c k‖ ^ m ≤ C := by
      intro k
      have hfr : f.IsRestricted ‖c k‖ :=
        hf_disc.isRestricted (by rw [abs_of_pos (hc_bounds k).1]; exact (hc_bounds k).2)
      calc ‖f.coeff m‖ * ‖c k‖ ^ m
          ≤ f.gaussNorm norm ‖c k‖ :=
            PowerSeries.le_gaussNorm norm ‖c k‖ f
              (TauCeti.PowerSeries.hasGaussNorm_of_isRestricted hfr) m
        _ ≤ C := hgauss_le (c k) (hc_bounds k).1 (hc_bounds k).2
    have hlim : Filter.Tendsto (fun k : ℕ ↦ ‖f.coeff m‖ * ‖c k‖ ^ m) Filter.atTop
        (𝓝 (‖f.coeff m‖ * 1 ^ m)) :=
      (hc_tend.pow m).const_mul ‖f.coeff m‖
    simpa only [one_pow, mul_one] using le_of_tendsto hlim (Filter.Eventually.of_forall hseq)
  change ‖g.val.val‖ ≤ C
  rw [AmiceRing.norm_le_iff]
  intro n
  by_cases hn : 0 ≤ n
  · have hEq : g.val.val.coeff n = f.coeff n.toNat := by
      change (AnalyticElement.toAmice g.val).coeff n = _
      rw [DiscAnalyticElement.coeff_toPowerSeries, Int.toNat_of_nonneg hn]
    rw [hEq]
    exact hcoeff_le n.toNat
  · rw [show g.val.val.coeff n = 0 from
      (mem_discAnalyticElement_iff (fun _ ↦ rfl) g.val).mp g.property n (not_le.mp hn), norm_zero]
    exact hC

end

end LaurentSeries.OpenDiscWeierstrass
