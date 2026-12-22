module

public import PaperLib.RingTheory.KrullDimension.DimensionDrop
public import Mathlib.Algebra.Category.ModuleCat.Ext.HasExt
public import Mathlib.Algebra.DualNumber
public import Mathlib.CategoryTheory.Abelian.Projective.Dimension
public import Mathlib.RingTheory.Artinian.Defs
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import TauCeti.Algebra.Homology.Ext.DualNumbers

import PaperLib.RingTheory.Regular.Transformation
import PaperLib.RingTheory.RegularLocalRing.PowerSeries
import PaperLib.RingTheory.RegularLocalRing.Syzygy
import PaperLib.RingTheory.CompleteIntersection.CohomologicalOperators
import PaperLib.RingTheory.CompleteIntersection.ExtBaseChange
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Field.TransferInstance
import Mathlib.Algebra.Homology.AlternatingConst
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Algebra.Ring.Shrink
import Mathlib.CategoryTheory.Abelian.Projective.Ext
import Mathlib.Logic.Small.Basic
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.DualNumber
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.MvPowerSeries.Trunc
import TauCeti.Algebra.Homology.Ext.Equivalence
import TauCeti.RingTheory.AdicCompletion.Finite
import TauCeti.RingTheory.AdicCompletion.Flat.Basic
import TauCeti.RingTheory.AdicCompletion.Nilpotent
import TauCeti.RingTheory.Depth.AuslanderBuchsbaum
import TauCeti.RingTheory.Depth.Basic
import TauCeti.RingTheory.Flat.ProjectiveDimension
import TauCeti.RingTheory.KrullDimension.Module
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Self-Ext Vanishing and Projective Dimension over Complete Intersections

This module formalizes the Avramov–Buchweitz self-`Ext` vanishing criterion for finite projective
dimension over local complete intersection rings (`[AB00, Theorem 4.2]`), its Artinian local
projectivity and freeness corollaries, and regular-sequence / truncated-polynomial / sharpness
witnesses, all proved unconditionally under standard Lean axioms:

1. **Avramov–Buchweitz self-`Ext` criterion**:
   - `IsLocalRing.avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero`: over a local
     complete intersection ring `R`, any finitely generated `R`-module `M` satisfying
     `Ext^{2(n+1)}_R(M, M) = 0` for some `n : ℕ` has finite projective dimension.
2. **Even-degree and Artinian local corollaries**:
   - `IsLocalRing.projectiveDimension_ne_top_of_isCompleteIntersection_of_even`: positive even
     self-`Ext` vanishing gives finite projective dimension.
   - `IsLocalRing.projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero`,
     `IsLocalRing.free_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero`,
     `IsLocalRing.projective_of_isCompleteIntersection_of_isArtinianRing_of_even`: over an
     Artinian local complete intersection ring, vanishing of `Ext^{2(n+1)}_R(M, M)` forces `M`
     to be projective and hence free (via Auslander–Buchsbaum and `depth R = 0`).
3. **Regular-sequence, truncated-polynomial, base-case, and sharpness results**:
   - `MvPowerSeries.isRegular_X_powList`: positive coordinate powers
     `(X_0^{a_0}, …, X_{c-1}^{a_{c-1}})` form a regular sequence in `MvPowerSeries (Fin c) k`.
   - `MvPolynomial.isCompleteIntersection_quotient_span_X_pow`: any local ring isomorphic to
     `k[X_0, …, X_{c-1}] / (X_0^{a_0}, …, X_{c-1}^{a_{c-1}})` (`∀ i, 0 < a i`) is a complete
     intersection.
   - `IsRegularLocalRing.projectiveDimension_ne_top_of_isCompleteIntersection`: every regular
     local ring is a complete intersection over which every module has finite projective
     dimension.
   - `IsLocalRing.isCompleteIntersection_dualNumber` and
     `IsLocalRing.dualNumber_residue_not_finite_projectiveDimension`: `DualNumber ℚ` is a complete
     intersection whose residue module `ℚ` has `Ext^{2(n+1)}(ℚ, ℚ) ≅ ℚ ≠ 0` and infinite
     projective dimension.
   - `IsLocalRing.mvPowerSeries_prod_isCompleteIntersection_odd_selfExt_vanishing_not_finite_pd`:
     over `R = ℚ[[X_0, X_1]] / (X_0 X_1)`, the cyclic module `M = R / (X_0)` satisfies
     `Ext^{2k+1}_R(M, M) = 0` for all `k : ℕ`, yet `Ext^{2(n+1)}_R(M, M) ≠ 0` for all `n : ℕ`
     and `projectiveDimension M = ⊤`, demonstrating sharpness of the even-degree hypothesis.

## Main declarations

* `IsLocalRing.avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero`
* `IsLocalRing.projectiveDimension_ne_top_of_isCompleteIntersection_of_even`
* `IsLocalRing.projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero`
* `IsLocalRing.free_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero`
* `IsLocalRing.projective_of_isCompleteIntersection_of_isArtinianRing_of_even`
* `MvPowerSeries.isRegular_X_powList`
* `MvPolynomial.isCompleteIntersection_quotient_span_X_pow`
* `IsRegularLocalRing.projectiveDimension_ne_top_of_isCompleteIntersection`
* `IsLocalRing.isCompleteIntersection_dualNumber`
* `IsLocalRing.dualNumber_residue_not_finite_projectiveDimension`
* `IsLocalRing.mvPowerSeries_prod_isCompleteIntersection_odd_selfExt_vanishing_not_finite_pd`

## References

* Weiheng Xia, *The Auslander--Reiten conjecture for quantum complete intersections*,
  arXiv:2609.24007 (2026) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open CategoryTheory CategoryTheory.Abelian IsLocalRing

/-! ### 1. Avramov–Buchweitz self-Ext vanishing theorem and Artinian corollaries -/

namespace IsLocalRing

/-- **Avramov–Buchweitz Self-Ext Vanishing Theorem** (`[AB00, Theorem 4.2]`): over a local
complete intersection ring `R`, if a finitely generated `R`-module `M` satisfies
`Ext^{2(n+1)}_R(M, M) = 0` for some `n : ℕ`, then `M` has finite projective dimension.

Reference: L. L. Avramov and R.-O. Buchweitz, *Support varieties and cohomology over complete
intersections*, *Invent. Math.* 142 (2000), 285–318, Theorem 4.2. -/
theorem avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero
    {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
    (hCI : IsLocalRing.IsCompleteIntersection R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (n : ℕ) (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{v} M M (2 * (n + 1)))) :
    CategoryTheory.projectiveDimension M ≠ ⊤ := by
  have : IsNoetherianRing R := hCI.1
  obtain ⟨S, _, _, rs, hrs, ⟨e⟩⟩ := hCI.2
  let Rhat := AdicCompletion (maximalIdeal R) R
  have : Module.FaithfullyFlat R Rhat := AdicCompletion.faithfullyFlat_of_isLocalRing R
  have : Small.{max u v} Rhat := small_max Rhat
  have : Small.{max u v} S := small_max S
  have : Small.{max u v} (S ⧸ Ideal.ofList rs) := small_of_surjective Ideal.Quotient.mk_surjective
  let Mhat : ModuleCat.{max u v} Rhat := ModuleCat.of Rhat (TensorProduct R Rhat M)
  have hExtHat : Subsingleton (Ext.{max u v} Mhat Mhat (2 * (n + 1))) :=
    PaperLib.subsingleton_ext_baseChange_of_subsingleton (A := Rhat) M M (2 * (n + 1)) hExt
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, max u v} e.symm
  have hExtS : Subsingleton (Ext.{max u v} (E.functor.obj Mhat) (E.functor.obj Mhat)
      (2 * (n + 1))) :=
    (E.extAddEquiv Mhat Mhat (2 * (n + 1))).toEquiv.subsingleton_congr.mp hExtHat
  have hpdS : CategoryTheory.projectiveDimension (E.functor.obj Mhat) ≠ ⊤ :=
    PaperLib.projectiveDimension_ne_top_of_quotient_regularSequence rs hrs
      (E.functor.obj Mhat) n hExtS
  rw [E.projectiveDimension_functor_obj, ModuleCat.projectiveDimension_tensorProduct Rhat M] at hpdS
  exact hpdS

/-- Over a local complete intersection ring `R`, vanishing of `Ext^m_R(M, M)` in a single
positive even degree `m` implies finite projective dimension for any finite module `M`. -/
theorem projectiveDimension_ne_top_of_isCompleteIntersection_of_even
    {R : Type u} [CommRing R] [IsLocalRing R] [Small.{v} R]
    (hCI : IsLocalRing.IsCompleteIntersection R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (m : ℕ) (hm_pos : 0 < m) (hm_even : Even m)
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{v} M M m)) :
    CategoryTheory.projectiveDimension M ≠ ⊤ := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm_even
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero hCI M n hExt

/-- Over an Artinian local complete intersection ring `R`, any finitely generated `R`-module `M`
with `Ext^{2(n+1)}_R(M, M) = 0` for some `n : ℕ` is projective. -/
theorem projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Small.{v} R]
    (hCI : IsLocalRing.IsCompleteIntersection R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (n : ℕ) (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{v} M M (2 * (n + 1)))) :
    CategoryTheory.Projective M := by
  rcases subsingleton_or_nontrivial M with hsub | _
  · exact (ModuleCat.isZero_of_subsingleton M).projective
  · have : IsNoetherianRing R := hCI.1
    have hpd : CategoryTheory.projectiveDimension M ≠ ⊤ :=
      avramovBuchweitz_projectiveDimension_ne_top_of_ext_even_zero hCI M n hExt
    have hAB := ModuleCat.projectiveDimension_add_depth_eq_depth M hpd
    have hdim0 : ringKrullDim R ≤ 0 := by
      have : Ring.KrullDimLE 0 R := isArtinianRing_iff_krullDimLE_zero.mp inferInstance
      exact Ring.krullDimLE_iff.mp this
    have hdep0 : (IsLocalRing.depth (ModuleCat.of R R) : WithBot ℕ∞) ≤ 0 :=
      (IsLocalRing.depth_le_supportDim (R := R) (M := R)).trans
        (by rw [Module.supportDim_self_eq_ringKrullDim]; exact hdim0)
    have hsum_le :
        CategoryTheory.projectiveDimension M + (IsLocalRing.depth M : WithBot ℕ∞) ≤ 0 :=
      hAB.symm ▸ hdep0
    have hnonneg : (0 : WithBot ℕ∞) ≤ (IsLocalRing.depth M : WithBot ℕ∞) :=
      WithBot.coe_le_coe.mpr zero_le
    have hle0 : CategoryTheory.projectiveDimension M ≤ 0 := by
      simpa [add_zero] using (add_le_add_right hnonneg _).trans hsum_le
    have : HasProjectiveDimensionLE M 0 := (projectiveDimension_le_iff M 0).mp hle0
    exact projective_iff_hasProjectiveDimensionLT_one.mpr this

/-- Over an Artinian local complete intersection ring `R`, any finitely generated `R`-module `M`
with `Ext^{2(n+1)}_R(M, M) = 0` for some `n : ℕ` is free. -/
theorem free_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Small.{v} R]
    (hCI : IsLocalRing.IsCompleteIntersection R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (n : ℕ) (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{v} M M (2 * (n + 1)))) :
    Module.Free R M := by
  have : CategoryTheory.Projective M :=
    projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero hCI M n hExt
  have : Module.Projective R M := (IsProjective.iff_projective (R := R) (M : Type v)).mpr this
  exact Module.free_of_flat_of_isLocalRing

/-- Over an Artinian local complete intersection ring `R`, any finitely generated `R`-module `M`
with `Ext^m_R(M, M) = 0` in some positive even degree `m` is projective. -/
theorem projective_of_isCompleteIntersection_of_isArtinianRing_of_even
    {R : Type u} [CommRing R] [IsLocalRing R] [IsArtinianRing R] [Small.{v} R]
    (hCI : IsLocalRing.IsCompleteIntersection R)
    (M : ModuleCat.{v} R) [Module.Finite R M]
    (m : ℕ) (hm_pos : 0 < m) (hm_even : Even m)
    (hExt : Subsingleton (CategoryTheory.Abelian.Ext.{v} M M m)) :
    CategoryTheory.Projective M := by
  obtain ⟨k, rfl⟩ := even_iff_two_dvd.mp hm_even
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  exact projective_of_isCompleteIntersection_of_isArtinianRing_of_ext_even_zero hCI M n hExt

end IsLocalRing

/-! ### 2. Regular coordinate-power sequences and truncated polynomial rings -/

namespace MvPowerSeries

open scoped Pointwise in
private theorem isWeaklyRegular_mvPowerSeries_X (k : Type*) [CommRing k] :
    ∀ c : ℕ, RingTheory.Sequence.IsWeaklyRegular (MvPowerSeries (Fin c) k)
      (List.ofFn (MvPowerSeries.X : Fin c → MvPowerSeries (Fin c) k))
  | 0 => by
    simp only [List.ofFn_zero]
    exact RingTheory.Sequence.IsWeaklyRegular.nil _ _
  | c + 1 => by
    let R := MvPowerSeries (Fin c) k
    let P := PowerSeries R
    let e : MvPowerSeries (Fin (c + 1)) k ≃+* P := (MvPowerSeries.finSuccEquiv k c).toRingEquiv
    rw [List.ofFn_succ]
    refine (e.toAddEquiv.isWeaklyRegular_congr
      (bs := (PowerSeries.X : P) :: List.ofFn
        (fun i : Fin c ↦ (PowerSeries.C (MvPowerSeries.X i : R) : P))) ?_).mpr ?_
    · refine List.forall₂_cons.mpr ⟨fun x ↦ by
        simp [e, smul_eq_mul, MvPowerSeries.finSuccEquiv_X_zero], ?_⟩
      rw [List.forall₂_iff_get]
      refine ⟨by simp, fun i hi₁ hi₂ ↦ fun x ↦ ?_⟩
      simp only [List.get_eq_getElem, List.getElem_ofFn, smul_eq_mul]
      change e (MvPowerSeries.X (Fin.succ ⟨i, by simpa using hi₂⟩) * x) =
        PowerSeries.C (MvPowerSeries.X ⟨i, by simpa using hi₂⟩) * e x
      rw [map_mul]
      exact congrArg (· * e x) (MvPowerSeries.finSuccEquiv_X_succ ⟨i, by simpa using hi₂⟩)
    · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]
      refine ⟨?_, ?_⟩
      · intro f g hfg
        apply PowerSeries.ext
        intro n
        have h := congrArg (PowerSeries.coeff (n + 1)) hfg
        simpa [smul_eq_mul, PowerSeries.coeff_succ_X_mul] using h
      · have hEq :
            (PowerSeries.X : P) • (⊤ : Submodule P P) = Ideal.span {(PowerSeries.X : P)} := by
          ext f
          rw [Submodule.mem_smul_pointwise_iff_exists, Ideal.mem_span_singleton]
          exact ⟨fun ⟨b, _, hb⟩ ↦ ⟨b, hb.symm⟩, fun ⟨b, hb⟩ ↦ ⟨b, trivial, hb.symm⟩⟩
        let eQuot : QuotSMulTop (PowerSeries.X : P) P ≃+ R :=
          (Submodule.quotEquivOfEq _ _ hEq).toAddEquiv.trans
            (PowerSeries.quotientSpanXRingEquiv R).toAddEquiv
        refine (eQuot.isWeaklyRegular_congr
          (bs := List.ofFn (MvPowerSeries.X : Fin c → R)) ?_).mpr
          (isWeaklyRegular_mvPowerSeries_X k c)
        rw [List.forall₂_iff_get]
        refine ⟨by simp, fun i hi₁ hi₂ ↦ fun x ↦ ?_⟩
        simp only [List.get_eq_getElem, List.getElem_ofFn]
        obtain ⟨f, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        change PowerSeries.constantCoeff (PowerSeries.C (MvPowerSeries.X ⟨i, _⟩) * f) =
          MvPowerSeries.X ⟨i, _⟩ * PowerSeries.constantCoeff f
        simp

/-- Over any nontrivial commutative ring `k`, positive powers `(X_0^{a_0}, …, X_{c-1}^{a_{c-1}})`
of the coordinate variables form a regular sequence in `MvPowerSeries (Fin c) k`. -/
theorem isRegular_X_powList (k : Type u) [CommRing k] [Nontrivial k] (c : ℕ)
    (a : Fin c → ℕ) (ha : ∀ i, 0 < a i) :
    RingTheory.Sequence.IsRegular (MvPowerSeries (Fin c) k)
      (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i) := by
  let xs : List (MvPowerSeries (Fin c) k) := List.ofFn MvPowerSeries.X
  let e : Fin xs.length → ℕ := fun i ↦ a ⟨i.val, by simpa [xs] using i.isLt⟩
  have he : ∀ i, e i ≠ 0 := fun i ↦ (ha _).ne'
  have hpow : RingTheory.Sequence.powList xs e =
      List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i := by
    apply List.ext_getElem
    · simp [xs]
    · intro i hi₁ hi₂
      simp [RingTheory.Sequence.getElem_powList, xs, e]
  rw [← hpow, RingTheory.Sequence.isRegular_powList_iff _ xs he,
    RingTheory.Sequence.isRegular_iff]
  refine ⟨isWeaklyRegular_mvPowerSeries_X k c, ?_⟩
  intro htop
  rw [Ideal.smul_eq_mul, Ideal.mul_top] at htop
  have hle :
      Ideal.ofList xs ≤ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin c) (R := k)) := by
    rw [Ideal.ofList_eq_span_range_getElem, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    simp [xs, RingHom.mem_ker]
  have h1 : (1 : MvPowerSeries (Fin c) k) ∈
      RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin c) (R := k)) :=
    hle (htop ▸ Submodule.mem_top)
  rw [RingHom.mem_ker, map_one] at h1
  exact one_ne_zero h1

end MvPowerSeries

namespace MvPolynomial

private lemma coeff_sub_trunc'_eq_zero {k : Type*} [CommRing k] {c : ℕ}
    (n : Fin c →₀ ℕ) (f : MvPowerSeries (Fin c) k) {m : Fin c →₀ ℕ} (hm : m ≤ n) :
    MvPowerSeries.coeff m
      (f - (MvPowerSeries.trunc' k n f : MvPowerSeries (Fin c) k)) = 0 := by
  rw [map_sub, MvPolynomial.coeff_coe, MvPowerSeries.coeff_trunc',
    ite_eq_left_iff.mpr fun h ↦ absurd hm h, sub_self]

private lemma mem_ofList_X_pow_of_forall_lt_coeff_eq_zero {k : Type*} [CommRing k] {c : ℕ}
    (a : Fin c → ℕ) (g : MvPowerSeries (Fin c) k)
    (hg : ∀ m : Fin c →₀ ℕ, (∀ i, m i < a i) → MvPowerSeries.coeff m g = 0) :
    g ∈ Ideal.ofList
      (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i) := by
  classical
  let q : Fin c → MvPowerSeries (Fin c) k := fun i β ↦
    if ∀ j : Fin c, j < i → β j < a j then
      MvPowerSeries.coeff (β + Finsupp.single i (a i)) g
    else 0
  have hdecomp : g = ∑ i : Fin c, (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i * q i := by
    ext α
    rw [map_sum]
    have hterm (i : Fin c) :
        MvPowerSeries.coeff α ((MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i * q i) =
          if a i ≤ α i ∧ ∀ j : Fin c, j < i → α j < a j then
            MvPowerSeries.coeff α g
          else 0 := by
      rw [MvPowerSeries.X_pow_eq, MvPowerSeries.coeff_monomial_mul]
      by_cases hai : Finsupp.single i (a i) ≤ α
      · rw [ite_eq_left_iff.mpr fun h ↦ absurd hai h, one_mul]
        have hle : a i ≤ α i := by simpa using hai i
        have hlt_iff : (∀ j : Fin c, j < i → (α - Finsupp.single i (a i)) j < a j) ↔
            ∀ j : Fin c, j < i → α j < a j := by
          refine forall₂_congr fun j hj ↦ ?_
          rw [Finsupp.tsub_apply, Finsupp.single_apply,
            ite_eq_right_iff.mpr fun h ↦ absurd h (ne_of_lt hj), tsub_zero]
        by_cases hj : ∀ j : Fin c, j < i → α j < a j
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hle, hj⟩ h]
          change q i (α - Finsupp.single i (a i)) = _
          dsimp only [q]
          rw [ite_eq_left_iff.mpr fun h ↦ absurd (hlt_iff.mpr hj) h, tsub_add_cancel_of_le hai]
        · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 hj]
          change q i (α - Finsupp.single i (a i)) = 0
          dsimp only [q]
          exact ite_eq_right_iff.mpr fun h ↦ absurd (hlt_iff.mp h) hj
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hai]
        have hnot : ¬ a i ≤ α i := fun hle ↦ hai fun j ↦ by
          by_cases hji : j = i
          · subst hji; simpa using hle
          · simp [hji]
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h.1 hnot).symm
    simp_rw [hterm]
    by_cases hlt : ∀ i : Fin c, α i < a i
    · rw [hg α hlt]
      refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
      exact ite_eq_right_iff.mpr fun h ↦ absurd h.1 (not_le_of_gt (hlt i))
    · push Not at hlt
      let S : Finset (Fin c) := Finset.univ.filter fun i ↦ a i ≤ α i
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hlt
        exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
      let i₀ := S.min' hSne
      have hi₀_mem : a i₀ ≤ α i₀ := (Finset.mem_filter.mp (Finset.min'_mem S hSne)).2
      have hi₀_min : ∀ j : Fin c, j < i₀ → α j < a j := fun j hj ↦ by
        by_contra hge
        have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, not_lt.mp hge⟩
        exact not_le_of_gt hj (Finset.min'_le S j hjS)
      rw [Finset.sum_eq_single i₀]
      · exact (ite_eq_left_iff.mpr fun h ↦ absurd ⟨hi₀_mem, hi₀_min⟩ h).symm
      · intro j _ hjne
        refine ite_eq_right_iff.mpr ?_
        rintro ⟨hj_ge, hj_min⟩
        rcases lt_or_gt_of_ne hjne with hlt' | hgt'
        · exact False.elim (not_le_of_gt (hi₀_min j hlt') hj_ge)
        · exact False.elim (not_le_of_gt (hj_min i₀ hgt') hi₀_mem)
      · intro hnot
        exact absurd (Finset.mem_univ i₀) hnot
  rw [hdecomp]
  refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_right _ _ ?_
  rw [Ideal.ofList_eq_span_range_getElem]
  exact Ideal.subset_span ⟨⟨i.val, by simp⟩, by simp⟩

private lemma mem_span_X_pow_of_forall_lt_coeff_eq_zero {k : Type*} [CommRing k] {c : ℕ}
    (a : Fin c → ℕ) (p : MvPolynomial (Fin c) k)
    (hp : ∀ m : Fin c →₀ ℕ, (∀ i, m i < a i) → p.coeff m = 0) :
    p ∈ Ideal.span
      (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i) := by
  classical
  rw [p.as_sum]
  refine Ideal.sum_mem _ fun m hm ↦ ?_
  have hm0 : p.coeff m ≠ 0 := MvPolynomial.mem_support_iff.mp hm
  have hnot : ¬ ∀ i : Fin c, m i < a i := fun h ↦ hm0 (hp m h)
  push Not at hnot
  obtain ⟨i, hi⟩ := hnot
  have hm_eq : MvPolynomial.monomial m (p.coeff m) =
      MvPolynomial.X i ^ a i *
        MvPolynomial.monomial (m - Finsupp.single i (a i)) (p.coeff m) := by
    ext d
    rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul_monomial, one_mul,
      MvPolynomial.coeff_monomial, MvPolynomial.coeff_monomial]
    have hadd : Finsupp.single i (a i) + (m - Finsupp.single i (a i)) = m := by
      ext j
      by_cases hji : j = i
      · subst hji; simp [hi]
      · simp [hji]
    rw [hadd]
  rw [hm_eq]
  exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private lemma coeff_eq_zero_of_mem_ofList_X_pow {k : Type*} [CommRing k] {c : ℕ}
    (a : Fin c → ℕ) {f : MvPowerSeries (Fin c) k}
    (hf : f ∈ Ideal.ofList
      (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i))
    {m : Fin c →₀ ℕ} (hm : ∀ i, m i < a i) :
    MvPowerSeries.coeff m f = 0 := by
  classical
  let J : Ideal (MvPowerSeries (Fin c) k) :=
    { carrier := {g | ∀ d : Fin c →₀ ℕ, (∀ i, d i < a i) → MvPowerSeries.coeff d g = 0}
      zero_mem' := fun _ _ ↦ by simp
      add_mem' := fun ha' hb' d hd ↦ by simp [ha' d hd, hb' d hd]
      smul_mem' := fun p {g} hg d hd ↦ by
        rw [smul_eq_mul, MvPowerSeries.coeff_mul]
        refine Finset.sum_eq_zero fun x hx ↦ ?_
        have hsum := Finset.mem_antidiagonal.mp hx
        have hlt2 : ∀ i : Fin c, x.2 i < a i := fun i ↦ by
          have hadd : x.1 i + x.2 i = d i := DFunLike.congr_fun hsum i
          exact lt_of_le_of_lt (Nat.le_add_left _ _ |>.trans_eq hadd) (hd i)
        rw [hg x.2 hlt2, mul_zero] }
  have hle : Ideal.ofList
      (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i) ≤ J := by
    rw [Ideal.ofList_eq_span_range_getElem, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    intro d hd
    rw [Fin.getElem_fin, List.getElem_ofFn, MvPowerSeries.coeff_X_pow]
    refine ite_eq_right_iff.mpr fun heq ↦ ?_
    have hi := hd ⟨i.val, by simpa using i.isLt⟩
    rw [heq] at hi
    simp only [Finsupp.single_eq_same] at hi
    exact (lt_irrefl _ hi).elim
  exact hle hf m hm

private noncomputable def mvPowerSeriesQuotPowEquivMvPolynomialQuotPow
    (k : Type*) [CommRing k] (c : ℕ) (a : Fin c → ℕ) (ha : ∀ i, 0 < a i) :
    (MvPowerSeries (Fin c) k ⧸ Ideal.ofList
      (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i)) ≃+*
      (MvPolynomial (Fin c) k ⧸ Ideal.span
        (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i)) := by
  classical
  let Ipow : Ideal (MvPowerSeries (Fin c) k) :=
    Ideal.ofList (List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : MvPowerSeries (Fin c) k) ^ a i)
  let Ipoly : Ideal (MvPolynomial (Fin c) k) :=
    Ideal.span (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i)
  let n : Fin c →₀ ℕ :=
    Finsupp.onFinset Finset.univ (fun i ↦ a i - 1) fun _ _ ↦ Finset.mem_univ _
  have hle_iff (m : Fin c →₀ ℕ) : m ≤ n ↔ ∀ i, m i < a i := by
    refine forall_congr' fun i ↦ ?_
    have hi : 0 < a i := ha i
    change m i ≤ a i - 1 ↔ m i < a i
    omega
  let toPowRing : (MvPolynomial (Fin c) k ⧸ Ipoly) →+* (MvPowerSeries (Fin c) k ⧸ Ipow) :=
    Ideal.Quotient.lift Ipoly
      ((Ideal.Quotient.mk Ipow).comp MvPolynomial.coeToMvPowerSeries.ringHom) fun p hp ↦ by
      change Ideal.Quotient.mk Ipow (p : MvPowerSeries (Fin c) k) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      have hsub : Ipoly ≤ Ideal.comap MvPolynomial.coeToMvPowerSeries.ringHom Ipow := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, Ideal.mem_comap, MvPolynomial.coeToMvPowerSeries.ringHom_apply,
          MvPolynomial.coe_pow, MvPolynomial.coe_X]
        dsimp only [Ipow]
        rw [Ideal.ofList_eq_span_range_getElem]
        exact Ideal.subset_span ⟨⟨i.val, by simp⟩, by simp⟩
      exact hsub hp
  let truncHom : MvPowerSeries (Fin c) k →+* (MvPolynomial (Fin c) k ⧸ Ipoly) :=
    { toFun := fun f ↦ Ideal.Quotient.mk Ipoly (MvPowerSeries.trunc' k n f)
      map_one' := by rw [MvPowerSeries.trunc'_one, map_one]
      map_mul' := fun f g ↦ by
        rw [← map_mul, Ideal.Quotient.eq]
        refine mem_span_X_pow_of_forall_lt_coeff_eq_zero a _ fun m hm ↦ ?_
        have hmn : m ≤ n := (hle_iff m).mpr hm
        rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPowerSeries.coeff_trunc',
          ite_eq_left_iff.mpr fun h ↦ absurd hmn h,
          MvPowerSeries.coeff_trunc'_mul_trunc'_eq_coeff_mul n f g hmn, sub_self]
      map_zero' := by rw [map_zero, map_zero]
      map_add' := fun f g ↦ by rw [map_add, map_add] }
  let fromPowRing : (MvPowerSeries (Fin c) k ⧸ Ipow) →+* (MvPolynomial (Fin c) k ⧸ Ipoly) :=
    Ideal.Quotient.lift Ipow truncHom fun f hf ↦ by
      change Ideal.Quotient.mk Ipoly (MvPowerSeries.trunc' k n f) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem]
      refine mem_span_X_pow_of_forall_lt_coeff_eq_zero a _ fun m hm ↦ ?_
      rw [MvPowerSeries.coeff_trunc',
        ite_eq_left_iff.mpr fun h ↦ absurd ((hle_iff m).mpr hm) h]
      exact coeff_eq_zero_of_mem_ofList_X_pow a hf hm
  refine RingEquiv.ofRingHom fromPowRing toPowRing ?_ ?_
  · apply RingHom.ext
    intro x
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective x
    change fromPowRing (toPowRing (Ideal.Quotient.mk Ipoly p)) = Ideal.Quotient.mk Ipoly p
    induction p using MvPolynomial.induction_on with
    | C r =>
      dsimp only [fromPowRing, toPowRing]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
      dsimp only [truncHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_C,
        MvPowerSeries.trunc'_C]
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p i ihp =>
      rw [map_mul, map_mul, map_mul, ihp]
      congr 1
      dsimp only [fromPowRing, toPowRing]
      rw [Ideal.Quotient.lift_mk, RingHom.comp_apply, Ideal.Quotient.lift_mk]
      dsimp only [truncHom, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk]
      rw [MvPolynomial.coeToMvPowerSeries.ringHom_apply, MvPolynomial.coe_X, Ideal.Quotient.eq]
      refine mem_span_X_pow_of_forall_lt_coeff_eq_zero a _ fun m hm ↦ ?_
      rw [AddMonoidAlgebra.coeff_sub, sub_apply, MvPowerSeries.coeff_trunc',
        ite_eq_left_iff.mpr fun h ↦ absurd ((hle_iff m).mpr hm) h,
        MvPowerSeries.coeff_X, MvPolynomial.coeff_X]
      by_cases hm_eq : m = Finsupp.single i 1
      · simp [hm_eq]
      · simp [hm_eq]
  · apply RingHom.ext
    intro x
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective x
    change Ideal.Quotient.mk Ipow
      ((MvPowerSeries.trunc' k n f : MvPolynomial (Fin c) k) : MvPowerSeries (Fin c) k) =
      Ideal.Quotient.mk Ipow f
    rw [eq_comm, Ideal.Quotient.eq]
    refine mem_ofList_X_pow_of_forall_lt_coeff_eq_zero a _ fun m hm ↦ ?_
    exact coeff_sub_trunc'_eq_zero n f ((hle_iff m).mpr hm)

private structure ShrunkField (k : Type w) [Small.{u} k] where
  val : Shrink.{u} k

private noncomputable def equivShrunkField {k : Type w} [Small.{u} k] :
    ShrunkField.{u, w} k ≃ k :=
  ⟨fun x ↦ (equivShrink k).symm x.val, fun y ↦ ⟨equivShrink k y⟩,
    fun ⟨x⟩ ↦ congrArg ShrunkField.mk ((equivShrink k).apply_symm_apply x),
    fun y ↦ (equivShrink k).symm_apply_apply y⟩

private theorem isCompleteIntersection_of_ringEquiv_quotient_span_X_pow_same_univ
    {k : Type u} [Field k] (c : ℕ) (a : Fin c → ℕ) (ha : ∀ i, 0 < a i)
    {R : Type u} [CommRing R] [IsLocalRing R]
    (e : R ≃+* (MvPolynomial (Fin c) k ⧸ Ideal.span
      (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i))) :
    IsLocalRing.IsCompleteIntersection R := by
  let S := MvPowerSeries (Fin c) k
  let rs : List S := List.ofFn fun i : Fin c ↦ (MvPowerSeries.X i : S) ^ a i
  have hS_reg : IsRegularLocalRing S := MvPowerSeries.isRegularLocalRing_of_field k (Fin c)
  have hrs_reg : RingTheory.Sequence.IsRegular S rs := MvPowerSeries.isRegular_X_powList k c a ha
  let ePow := (mvPowerSeriesQuotPowEquivMvPolynomialQuotPow k c a ha).symm
  let eR : R ≃+* (S ⧸ Ideal.ofList rs) := e.trans ePow
  have : IsNoetherianRing (S ⧸ Ideal.ofList rs) :=
    isNoetherianRing_of_surjective S _ _ Ideal.Quotient.mk_surjective
  have : IsNoetherianRing R := isNoetherianRing_of_ringEquiv (S ⧸ Ideal.ofList rs) eR.symm
  have : Nontrivial (S ⧸ Ideal.ofList rs) := eR.symm.toEquiv.nontrivial
  let instLocS : IsLocalRing (S ⧸ Ideal.ofList rs) :=
    IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.ofList rs)) Ideal.Quotient.mk_surjective
  let xs : List S := List.ofFn (MvPowerSeries.X : Fin c → S)
  let exp : Fin xs.length → ℕ := fun i ↦ a ⟨i.val, by simpa [xs] using i.isLt⟩
  have hexp : ∀ i, exp i ≠ 0 := fun i ↦ (ha _).ne'
  have hpow_list : RingTheory.Sequence.powList xs exp = rs := by
    apply List.ext_getElem
    · simp [xs, rs]
    · intro i hi₁ hi₂
      simp [RingTheory.Sequence.getElem_powList, xs, rs, exp]
  have hmax_S : maximalIdeal S = Ideal.ofList xs := by
    rw [MvPowerSeries.maximalIdeal_eq_span_range_X, Ideal.ofList_eq_span_range_getElem]
    congr 1
    ext x
    simp only [Set.mem_range, xs]
    exact ⟨fun ⟨y, hy⟩ ↦ ⟨⟨y.val, by simp⟩, by simpa using hy⟩,
      fun ⟨y, hy⟩ ↦ ⟨⟨y.val, by simpa using y.isLt⟩, by simpa using hy⟩⟩
  let N : ℕ := 1 + ∑ i : Fin xs.length, (exp i - 1)
  have hpow_le : (maximalIdeal S) ^ N ≤ Ideal.ofList rs := by
    rw [hmax_S, ← hpow_list]
    exact Ideal.ofList_pow_le_ofList_powList xs hexp
  have hmax_quot_pow : (maximalIdeal (S ⧸ Ideal.ofList rs)) ^ N = ⊥ := by
    rw [← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk (Ideal.ofList rs))
        Ideal.Quotient.mk_surjective,
      ← Ideal.map_pow, eq_bot_iff, Ideal.map_le_iff_le_comap]
    intro x hx
    rw [Ideal.mem_comap, Submodule.mem_bot, Ideal.Quotient.eq_zero_iff_mem]
    exact hpow_le hx
  have hmax_R_pow : (maximalIdeal R) ^ N = ⊥ := by
    have hmap := congrArg (Ideal.map (eR.symm : _ →+* R)) hmax_quot_pow
    rw [Ideal.map_pow, IsLocalRing.map_ringEquiv_maximalIdeal, Ideal.map_bot] at hmap
    exact hmap
  have hsmul_bot : (maximalIdeal R) ^ N • (⊤ : Submodule R R) = ⊥ := by
    rw [Ideal.smul_eq_mul, Ideal.mul_top, hmax_R_pow]
  have : IsAdicComplete (maximalIdeal R) R := TauCeti.isAdicComplete_of_pow_smul_eq_bot hsmul_bot
  let eHat : AdicCompletion (maximalIdeal R) R ≃+* (S ⧸ Ideal.ofList rs) :=
    (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm.toRingEquiv.trans eR
  exact ⟨inferInstance, S, inferInstance, hS_reg, rs, hrs_reg, ⟨eHat⟩⟩

/-- For any field `k`, `c : ℕ`, positive exponents `a : Fin c → ℕ`, and local ring `R`
isomorphic to `k[X_0, …, X_{c-1}] / (X_0^{a_0}, …, X_{c-1}^{a_{c-1}})`, `R` is a local complete
intersection ring. -/
theorem isCompleteIntersection_quotient_span_X_pow {k : Type w} [Field k] (c : ℕ)
    (a : Fin c → ℕ) (ha : ∀ i, 0 < a i)
    {R : Type u} [CommRing R] [IsLocalRing R]
    (e : R ≃+* (MvPolynomial (Fin c) k ⧸ Ideal.span
      (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i))) :
    IsLocalRing.IsCompleteIntersection R := by
  let Ipoly : Ideal (MvPolynomial (Fin c) k) :=
    Ideal.span (Set.range fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i)
  have : Nontrivial (MvPolynomial (Fin c) k ⧸ Ipoly) := e.symm.toEquiv.nontrivial
  have : Small.{u} (MvPolynomial (Fin c) k ⧸ Ipoly) := small_of_surjective e.surjective
  have : Small.{u} k :=
    small_of_injective (RingHom.injective (algebraMap k (MvPolynomial (Fin c) k ⧸ Ipoly)))
  let instFieldShrunk : Field (ShrunkField.{u, w} k) :=
    (equivShrunkField.{u, w} (k := k)).field
  let ek : ShrunkField.{u, w} k ≃+* k := (equivShrunkField.{u, w} (k := k)).ringEquiv
  let ePoly : MvPolynomial (Fin c) (ShrunkField.{u, w} k) ≃+* MvPolynomial (Fin c) k :=
    RingEquiv.ofRingHom
      (MvPolynomial.map ek.toRingHom)
      (MvPolynomial.map ek.symm.toRingHom)
      (MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp))
      (MvPolynomial.ringHom_ext (fun r ↦ by simp) (fun i ↦ by simp))
  let Ipoly' : Ideal (MvPolynomial (Fin c) (ShrunkField.{u, w} k)) :=
    Ideal.span (Set.range fun i : Fin c ↦
      (MvPolynomial.X i : MvPolynomial (Fin c) (ShrunkField.{u, w} k)) ^ a i)
  have hI_map : Ipoly = Ideal.map ePoly Ipoly' := by
    dsimp only [Ipoly, Ipoly']
    rw [Ideal.map_span, ← Set.range_comp]
    have hfun : (fun i : Fin c ↦ (MvPolynomial.X i : MvPolynomial (Fin c) k) ^ a i) =
        ⇑(ePoly : _ →+* _) ∘ fun i : Fin c ↦
          (MvPolynomial.X i : MvPolynomial (Fin c) (ShrunkField.{u, w} k)) ^ a i := by
      funext i
      simp [ePoly]
    rw [hfun]
  let eQuot : (MvPolynomial (Fin c) (ShrunkField.{u, w} k) ⧸ Ipoly') ≃+*
      (MvPolynomial (Fin c) k ⧸ Ipoly) :=
    Ideal.quotientEquiv Ipoly' Ipoly ePoly hI_map
  exact isCompleteIntersection_of_ringEquiv_quotient_span_X_pow_same_univ c a ha
    (e.trans eQuot.symm)

end MvPolynomial

/-! ### 3. Regular local base case and sharpness counterexamples -/

namespace IsRegularLocalRing

/-- Unconditional base case (under standard Lean axioms): every regular local ring `R` is a
complete intersection over which every `R`-module has finite projective dimension. -/
theorem projectiveDimension_ne_top_of_isCompleteIntersection
    (R : Type u) [CommRing R] [IsRegularLocalRing R] [Small.{v} R] :
    IsLocalRing.IsCompleteIntersection R ∧
      ∀ M : ModuleCat.{v} R, CategoryTheory.projectiveDimension M ≠ ⊤ :=
  ⟨IsLocalRing.IsCompleteIntersection.of_isRegularLocalRing R,
    fun M ↦ IsRegularLocalRing.projectiveDimension_ne_top (R := R) (M := M)⟩

end IsRegularLocalRing

namespace IsLocalRing

/-- Sharpness witness 1 (part 1): the dual numbers `DualNumber ℚ` form a local complete
intersection ring. -/
theorem isCompleteIntersection_dualNumber :
    IsLocalRing.IsCompleteIntersection (DualNumber ℚ) := by
  let a : Fin 1 → ℕ := fun _ ↦ 2
  let I : Ideal (MvPolynomial (Fin 1) ℚ) :=
    Ideal.span (Set.range fun i : Fin 1 ↦ (MvPolynomial.X i : MvPolynomial (Fin 1) ℚ) ^ a i)
  have hX0_sq : (MvPolynomial.X 0 : MvPolynomial (Fin 1) ℚ) ^ 2 ∈ I :=
    Ideal.subset_span ⟨0, rfl⟩
  let toQuot : DualNumber ℚ →+* (MvPolynomial (Fin 1) ℚ ⧸ I) :=
    { toFun := fun x ↦
        Ideal.Quotient.mk I (MvPolynomial.C x.fst + MvPolynomial.C x.snd * MvPolynomial.X 0)
      map_one' := by simp
      map_zero' := by simp
      map_add' := fun x y ↦ by
        rw [← map_add]
        congr 1
        simp only [TrivSqZeroExt.fst_add, TrivSqZeroExt.snd_add, map_add]
        ring
      map_mul' := fun x y ↦ by
        rw [← map_mul, Ideal.Quotient.eq]
        convert I.neg_mem (I.mul_mem_left (MvPolynomial.C (x.snd * y.snd)) hX0_sq) using 1
        simp only [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, smul_eq_mul,
          op_smul_eq_mul, map_add, map_mul]
        ring }
  let fromQuot : (MvPolynomial (Fin 1) ℚ ⧸ I) →+* DualNumber ℚ :=
    Ideal.Quotient.lift I
      (MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (fun _ ↦ DualNumber.eps))
      fun p hp ↦ by
      have hle : I ≤ RingHom.ker (MvPolynomial.eval₂Hom
          (TrivSqZeroExt.inlHom ℚ ℚ) (fun _ ↦ (DualNumber.eps : DualNumber ℚ))) := by
        rw [Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker, map_pow, MvPolynomial.eval₂Hom_X']
        simp [a, sq, DualNumber.eps_mul_eps]
      exact hle hp
  have hfrom (p : MvPolynomial (Fin 1) ℚ) : fromQuot (Ideal.Quotient.mk I p) =
      MvPolynomial.eval₂Hom (TrivSqZeroExt.inlHom ℚ ℚ) (fun _ ↦ DualNumber.eps) p := rfl
  have h1 : fromQuot.comp toQuot = RingHom.id (DualNumber ℚ) := by
    apply RingHom.ext
    intro x
    change fromQuot (Ideal.Quotient.mk I
      (MvPolynomial.C x.fst + MvPolynomial.C x.snd * MvPolynomial.X 0)) = x
    rw [hfrom, map_add, map_mul, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X']
    apply TrivSqZeroExt.ext
    · rw [TrivSqZeroExt.fst_add, TrivSqZeroExt.fst_mul]; simp
    · rw [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_mul]; simp
  have h2 : toQuot.comp fromQuot = RingHom.id (MvPolynomial (Fin 1) ℚ ⧸ I) := by
    apply RingHom.ext
    intro y
    obtain ⟨p, rfl⟩ := Ideal.Quotient.mk_surjective y
    induction p using MvPolynomial.induction_on with
    | C r =>
      change toQuot (fromQuot (Ideal.Quotient.mk I (MvPolynomial.C r))) =
        Ideal.Quotient.mk I (MvPolynomial.C r)
      rw [hfrom, MvPolynomial.eval₂Hom_C]
      change Ideal.Quotient.mk I
        (MvPolynomial.C r + MvPolynomial.C 0 * MvPolynomial.X 0) = _
      simp
    | add p q ihp ihq =>
      rw [map_add, map_add, map_add, ihp, ihq]
    | mul_X p i ihp =>
      rw [map_mul, map_mul, map_mul, ihp]
      congr 1
      fin_cases i
      change toQuot (fromQuot (Ideal.Quotient.mk I (MvPolynomial.X 0))) =
        Ideal.Quotient.mk I (MvPolynomial.X 0)
      rw [hfrom, MvPolynomial.eval₂Hom_X']
      change Ideal.Quotient.mk I
        (MvPolynomial.C 0 + MvPolynomial.C 1 * MvPolynomial.X 0) = _
      simp
  let e : DualNumber ℚ ≃+* (MvPolynomial (Fin 1) ℚ ⧸ I) :=
    RingEquiv.ofRingHom toQuot fromQuot h2 h1
  exact MvPolynomial.isCompleteIntersection_quotient_span_X_pow 1 a (fun _ ↦ by decide) e

/-- Sharpness witness 1 (part 2): over the Artinian local complete intersection ring
`DualNumber ℚ`, the residue field `S = ℚ` is finite, non-projective, has
`Ext^{2(n+1)}(S, S) ≠ 0` for every `n : ℕ`, and has infinite projective dimension. -/
theorem dualNumber_residue_not_finite_projectiveDimension :
    let S := TauCeti.dualNumberResidue ℚ
    Module.Finite (DualNumber ℚ) S ∧ ¬ CategoryTheory.Projective S ∧
      CategoryTheory.projectiveDimension S = ⊤ ∧
      ∀ n : ℕ, Nontrivial (CategoryTheory.Abelian.Ext.{0} S S (2 * (n + 1))) := by
  intro S
  have hnontriv : ∀ k : ℕ, Nontrivial (CategoryTheory.Abelian.Ext.{0} S S k) := fun k ↦
    (TauCeti.extDualNumberResidueEquiv ℚ k).toEquiv.nontrivial
  refine ⟨inferInstance, fun hproj ↦ ?_, ?_, fun n ↦ hnontriv (2 * (n + 1))⟩
  · have hsub : Subsingleton (CategoryTheory.Abelian.Ext.{0} S S 1) :=
      CategoryTheory.Abelian.Ext.subsingleton_of_projective S S 0
    exact not_subsingleton_iff_nontrivial.mpr (hnontriv 1) hsub
  · by_contra hne
    obtain ⟨m, hm⟩ := (CategoryTheory.projectiveDimension_ne_top_iff S).mp hne
    have hsub : Subsingleton (CategoryTheory.Abelian.Ext.{0} S S (m + 1)) :=
      CategoryTheory.HasProjectiveDimensionLT.subsingleton S (m + 1) (m + 1) le_rfl S
    exact not_subsingleton_iff_nontrivial.mpr (hnontriv (m + 1)) hsub

private theorem mem_span_X_zero_of_X_one_mul_eq {f u : MvPowerSeries (Fin 2) ℚ}
    (h : (MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) * f =
      (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * u) :
    ∃ q : MvPowerSeries (Fin 2) ℚ, f = MvPowerSeries.X 0 * q := by
  let q : MvPowerSeries (Fin 2) ℚ := fun α ↦ MvPowerSeries.coeff (α + Finsupp.single 0 1) f
  refine ⟨q, ?_⟩
  ext α
  by_cases h0 : 1 ≤ α 0
  · have hle : Finsupp.single (0 : Fin 2) 1 ≤ α := fun i ↦ by
      fin_cases i
      · simpa using h0
      · simp
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
      ite_eq_left_iff.mpr fun hc ↦ absurd hle hc, one_mul]
    change MvPowerSeries.coeff α f = q (α - Finsupp.single 0 1)
    dsimp only [q]
    rw [tsub_add_cancel_of_le hle]
  · have ha0 : α 0 = 0 := by omega
    rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
      ite_eq_right_iff.mpr fun hle ↦ by
        have := hle 0; simp [ha0] at this]
    have hL : MvPowerSeries.coeff (α + Finsupp.single 1 1)
        ((MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ) * f) =
        MvPowerSeries.coeff α f := by
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul,
        ite_eq_left_iff.mpr fun hc ↦ absurd
          (le_add_self : Finsupp.single (1 : Fin 2) 1 ≤ α + Finsupp.single 1 1) hc,
        one_mul, add_tsub_cancel_right]
    have hR : MvPowerSeries.coeff (α + Finsupp.single 1 1)
        ((MvPowerSeries.X 0 : MvPowerSeries (Fin 2) ℚ) * u) = 0 := by
      rw [MvPowerSeries.X, MvPowerSeries.coeff_monomial_mul]
      refine ite_eq_right_iff.mpr fun hle ↦ ?_
      have := hle 0
      simp [ha0] at this
    have hcoeff := congrArg (MvPowerSeries.coeff (α + Finsupp.single 1 1)) h
    rw [hL, hR] at hcoeff
    exact hcoeff

/-- Sharpness witness 2 (necessity of even-degree vanishing): over the hypersurface complete
intersection `R = ℚ[[X_0, X_1]] / (X_0 X_1)`, the cyclic module `M = R / (X_0)` is finitely
generated and satisfies `Ext^{2k+1}_R(M, M) = 0` for every `k : ℕ`, yet
`Ext^{2(n+1)}_R(M, M) ≠ 0` for every `n : ℕ` and `projectiveDimension M = ⊤`. -/
theorem mvPowerSeries_prod_isCompleteIntersection_odd_selfExt_vanishing_not_finite_pd :
    let R := MvPowerSeries (Fin 2) ℚ ⧸
      Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : MvPowerSeries (Fin 2) ℚ)}
    let M : ModuleCat.{0} R :=
      ModuleCat.of R (R ⧸ Ideal.span {(Ideal.Quotient.mk _ (MvPowerSeries.X 0) : R)})
    ∃ (_ : IsLocalRing R),
      IsLocalRing.IsCompleteIntersection R ∧ Module.Finite R M ∧
        (∀ k : ℕ, Subsingleton (CategoryTheory.Abelian.Ext.{0} M M (2 * k + 1))) ∧
        (∀ n : ℕ, Nontrivial (CategoryTheory.Abelian.Ext.{0} M M (2 * (n + 1)))) ∧
        CategoryTheory.projectiveDimension M = ⊤ := by
  intro R M
  let A := MvPowerSeries (Fin 2) ℚ
  let J : Ideal A := Ideal.span {(MvPowerSeries.X 0 * MvPowerSeries.X 1 : A)}
  let π : A →+* R := Ideal.Quotient.mk J
  have hJ_ker : J ≤ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ)) := by
    rw [Ideal.span_le]
    rintro _ rfl
    rw [SetLike.mem_coe, RingHom.mem_ker, map_mul,
      MvPowerSeries.constantCoeff_X (σ := Fin 2) (R := ℚ) 0, zero_mul]
  have hJ_ne_top : J ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : A) ∈ RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin 2) (R := ℚ)) :=
      hJ_ker (htop ▸ Submodule.mem_top)
    rw [RingHom.mem_ker, map_one] at h1
    exact one_ne_zero h1
  have : Nontrivial R := Ideal.Quotient.nontrivial_iff.mpr hJ_ne_top
  let instLocR : IsLocalRing R := IsLocalRing.of_surjective' π Ideal.Quotient.mk_surjective
  have hA_reg : IsRegularLocalRing A := MvPowerSeries.isRegularLocalRing_of_field ℚ (Fin 2)
  have hA_dom : IsDomain A := TauCeti.IsRegularLocalRing.isDomain
  have hX0_ne : (MvPowerSeries.X 0 : A) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 0 1)) h0
    simp at hc
  have hX1_ne : (MvPowerSeries.X 1 : A) ≠ 0 := fun h0 ↦ by
    have hc := congrArg (MvPowerSeries.coeff (Finsupp.single 1 1)) h0
    simp at hc
  have hrs_reg :
      RingTheory.Sequence.IsRegular A [(MvPowerSeries.X 0 * MvPowerSeries.X 1 : A)] := by
    rw [RingTheory.Sequence.isRegular_iff, RingTheory.Sequence.isWeaklyRegular_singleton_iff]
    refine ⟨IsSMulRegular.of_ne_zero (mul_ne_zero hX0_ne hX1_ne), ?_⟩
    rw [Ideal.ofList_singleton, Ideal.smul_eq_mul, Ideal.mul_top]
    exact hJ_ne_top.symm
  have : IsNoetherianRing R :=
    isNoetherianRing_of_surjective A R π Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal A) A := MvPowerSeries.isAdicComplete_maximalIdeal
  have : Module.Finite A R :=
    Module.Finite.of_surjective (Ideal.Quotient.mkₐ A J).toLinearMap Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal A) R := IsAdicComplete.of_finite (maximalIdeal A) R
  have hmap_max : (maximalIdeal A).map (algebraMap A R) = maximalIdeal R :=
    IsLocalRing.map_maximalIdeal_of_surjective π Ideal.Quotient.mk_surjective
  have : IsAdicComplete (maximalIdeal R) R := by
    rw [← hmap_max]
    exact (IsAdicComplete.map_algebraMap_iff (maximalIdeal A) R).mpr inferInstance
  have hCI : IsLocalRing.IsCompleteIntersection R := by
    refine ⟨inferInstance, A, inferInstance, hA_reg, [MvPowerSeries.X 0 * MvPowerSeries.X 1],
      hrs_reg, ⟨?_⟩⟩
    exact (AdicCompletion.ofAlgEquiv (maximalIdeal R)).symm.toRingEquiv.trans
      (Ideal.quotEquivOfEq (Ideal.ofList_singleton _).symm)
  let x₀ : R := π (MvPowerSeries.X 0)
  let x₁ : R := π (MvPowerSeries.X 1)
  let I₀ : Ideal R := Ideal.span {x₀}
  have hM_fin : Module.Finite R M :=
    Module.Finite.of_surjective I₀.mkQ (Submodule.mkQ_surjective I₀)
  have hx01 : x₀ * x₁ = 0 := by
    change π (MvPowerSeries.X 0) * π (MvPowerSeries.X 1) = 0
    rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.subset_span rfl
  have hx10 : x₁ * x₀ = 0 := mul_comm x₁ x₀ ▸ hx01
  let Rfree : ModuleCat.{0} R := ModuleCat.of R R
  let mulX₀ : Rfree ⟶ Rfree := ModuleCat.ofHom (LinearMap.mulLeft R x₀)
  let mulX₁ : Rfree ⟶ Rfree := ModuleCat.ofHom (LinearMap.mulLeft R x₁)
  have h01 : mulX₀ ≫ mulX₁ = 0 := ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
    change x₁ * (x₀ * r) = 0; rw [← mul_assoc, hx10, zero_mul])
  have h10 : mulX₁ ≫ mulX₀ = 0 := ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
    change x₀ * (x₁ * r) = 0; rw [← mul_assoc, hx01, zero_mul])
  let proj : Rfree ⟶ M := ModuleCat.ofHom I₀.mkQ
  have h0p : mulX₀ ≫ proj = 0 := ModuleCat.hom_ext (LinearMap.ext fun r ↦ by
    change I₀.mkQ (x₀ * r) = 0
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Ideal.mem_span_singleton.mpr ⟨r, rfl⟩)
  have hrange0_ker1 : LinearMap.range mulX₀.hom = LinearMap.ker mulX₁.hom := by
    ext r
    simp only [LinearMap.mem_range, LinearMap.mem_ker, mulX₀, mulX₁, ModuleCat.hom_ofHom,
      LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨s, rfl⟩; rw [← mul_assoc, hx10, zero_mul]
    · intro hr
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hmem : MvPowerSeries.X 1 * f ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact hr
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
      have hmul : (MvPowerSeries.X 1 : A) * f = MvPowerSeries.X 1 * (MvPowerSeries.X 0 * g) := by
        calc MvPowerSeries.X 1 * f = (MvPowerSeries.X 0 * MvPowerSeries.X 1) * g := hg
          _ = MvPowerSeries.X 1 * (MvPowerSeries.X 0 * g) := by ring
      have hf : f = MvPowerSeries.X 0 * g := mul_left_cancel₀ hX1_ne hmul
      refine ⟨π g, ?_⟩
      change π (MvPowerSeries.X 0) * π g = π f
      rw [← map_mul, hf]
  have hrange1_ker0 : LinearMap.range mulX₁.hom = LinearMap.ker mulX₀.hom := by
    ext r
    simp only [LinearMap.mem_range, LinearMap.mem_ker, mulX₀, mulX₁, ModuleCat.hom_ofHom,
      LinearMap.mulLeft_apply]
    constructor
    · rintro ⟨s, rfl⟩; rw [← mul_assoc, hx01, zero_mul]
    · intro hr
      obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
      have hmem : MvPowerSeries.X 0 * f ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul]
        exact hr
      obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
      have hmul : (MvPowerSeries.X 0 : A) * f = MvPowerSeries.X 0 * (MvPowerSeries.X 1 * g) := by
        calc MvPowerSeries.X 0 * f = (MvPowerSeries.X 0 * MvPowerSeries.X 1) * g := hg
          _ = MvPowerSeries.X 0 * (MvPowerSeries.X 1 * g) := by ring
      have hf : f = MvPowerSeries.X 1 * g := mul_left_cancel₀ hX0_ne hmul
      refine ⟨π g, ?_⟩
      change π (MvPowerSeries.X 1) * π g = π f
      rw [← map_mul, hf]
  have hrange0_kerp : LinearMap.range mulX₀.hom = LinearMap.ker proj.hom := by
    ext r
    simp only [LinearMap.mem_range, LinearMap.mem_ker, mulX₀, proj, ModuleCat.hom_ofHom,
      LinearMap.mulLeft_apply]
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    exact ⟨fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩, fun ⟨s, hs⟩ ↦ ⟨s, hs.symm⟩⟩
  let C : ChainComplex (ModuleCat.{0} R) ℕ :=
    HomologicalComplex.alternatingConst Rfree h10 h01
      (fun _ _ ↦ ComplexShape.down_nat_odd_add)
  have hC_odd (i : ℕ) (hi : Odd i) : C.d (i + 1) i = mulX₁ := by
    have heven : Even (i + 1) := hi.add_one
    simp only [C, HomologicalComplex.alternatingConst_d, heven, ↓reduceIte]
    split_ifs with h1
    · rfl
    · exact absurd rfl h1
  have hC_even (i : ℕ) (hi : Even i) : C.d (i + 1) i = mulX₀ := by
    have hodd : ¬ Even (i + 1) := Nat.not_even_iff_odd.mpr hi.add_one
    simp only [C, HomologicalComplex.alternatingConst_d, hodd, ↓reduceIte]
    split_ifs with h1
    · rfl
    · exact absurd rfl h1
  have h0_even : Even (0 : ℕ) := Nat.even_iff.mpr rfl
  let πC : C ⟶ (ChainComplex.single₀ (ModuleCat.{0} R)).obj M :=
    (C.toSingle₀Equiv M).symm ⟨proj, by rw [hC_even 0 h0_even]; exact h0p⟩
  have hπC0 : πC.f 0 = proj := ChainComplex.toSingle₀Equiv_symm_apply_f_zero _ _
  let P : CategoryTheory.ProjectiveResolution M :=
    { complex := C
      projective := fun _ ↦ inferInstanceAs (CategoryTheory.Projective Rfree)
      π := πC
      quasiIso := by
        constructor
        intro m
        induction m with
        | zero =>
          rw [ChainComplex.quasiIsoAt₀_iff, ShortComplex.quasiIso_iff_of_zeros' _ rfl rfl rfl]
          refine ⟨?_, ?_⟩
          · rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
            simpa [hC_even 0 h0_even, hπC0] using! hrange0_kerp
          · rw [ModuleCat.epi_iff_surjective]
            exact Submodule.mkQ_surjective I₀
        | succ m _ =>
          rw [quasiIsoAt_iff_exactAt' (hL := ChainComplex.exactAt_succ_single_obj ..),
            HomologicalComplex.exactAt_iff' _ (m + 2) (m + 1) m (by simp) (by simp),
            ShortComplex.moduleCat_exact_iff_range_eq_ker]
          rcases Nat.even_or_odd m with hm | hm
          · simpa [hC_odd (m + 1) hm.add_one, hC_even m hm] using! hrange1_ker0
          · simpa [hC_even (m + 1) hm.add_one, hC_odd m hm] using! hrange0_ker1 }
  have hx1_inj : ∀ y : M, x₁ • y = 0 → y = 0 := fun y hy ↦ by
    obtain ⟨r, rfl⟩ := Submodule.mkQ_surjective I₀ y
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hmem : x₁ * π f ∈ I₀ := by
      rw [← Submodule.Quotient.mk_eq_zero I₀]
      exact hy
    obtain ⟨g, hg⟩ := Ideal.mem_span_singleton.mp hmem
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective g
    have hdiff : MvPowerSeries.X 1 * f - MvPowerSeries.X 0 * u ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, map_mul]
      change x₁ * π f - x₀ * π u = 0
      rw [sub_eq_zero, hg, mul_comm]
    obtain ⟨h, hh⟩ := Ideal.mem_span_singleton.mp hdiff
    have hmul : (MvPowerSeries.X 1 : A) * f =
        MvPowerSeries.X 0 * (u + MvPowerSeries.X 1 * h) := by
      calc MvPowerSeries.X 1 * f =
          (MvPowerSeries.X 1 * f - MvPowerSeries.X 0 * u) + MvPowerSeries.X 0 * u := by ring
        _ = (MvPowerSeries.X 0 * MvPowerSeries.X 1) * h + MvPowerSeries.X 0 * u := by rw [hh]
        _ = MvPowerSeries.X 0 * (u + MvPowerSeries.X 1 * h) := by ring
    obtain ⟨q, hq⟩ := mem_span_X_zero_of_X_one_mul_eq hmul
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero, Ideal.mem_span_singleton]
    refine ⟨π q, ?_⟩
    change π f = π (MvPowerSeries.X 0) * π q
    rw [← map_mul, hq]
  have hodd_vanish : ∀ k : ℕ, Subsingleton (CategoryTheory.Abelian.Ext.{0} M M (2 * k + 1)) := by
    intro k
    refine subsingleton_of_forall_eq 0 fun α ↦ ?_
    obtain ⟨f, hf, rfl⟩ := P.extMk_surjective α (2 * k + 2) rfl
    let f' : Rfree ⟶ M := f
    have hf' : mulX₁ ≫ f' = 0 := by
      rwa [show P.complex.d (2 * k + 2) (2 * k + 1) = mulX₁ from
        hC_odd (2 * k + 1) ⟨k, by ring⟩] at hf
    have hf1 : x₁ • f'.hom 1 = 0 := by
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hf') 1
      change f'.hom (x₁ * 1) = 0 at h1
      calc x₁ • f'.hom 1 = f'.hom (x₁ • (1 : R)) := (map_smul _ _ _).symm
        _ = f'.hom (x₁ * 1) := by rw [smul_eq_mul x₁ 1]
        _ = 0 := h1
    have hf0 : f'.hom 1 = 0 := hx1_inj (f'.hom 1) hf1
    have hfz' : f' = 0 := ModuleCat.hom_ext (LinearMap.ext fun (r : R) ↦ by
      rw [ModuleCat.hom_zero, LinearMap.zero_apply]
      calc f'.hom r = f'.hom (r • (1 : R)) := by rw [smul_eq_mul r 1, mul_one]
        _ = r • f'.hom 1 := map_smul _ _ _
        _ = 0 := by rw [hf0, smul_zero])
    have hfz : f = 0 := hfz'
    subst hfz
    exact P.extMk_zero (2 * k + 2) rfl
  have heven_nontriv :
      ∀ n : ℕ, Nontrivial (CategoryTheory.Abelian.Ext.{0} M M (2 * (n + 1))) := by
    intro n
    have hdp : P.complex.d (2 * (n + 1) + 1) (2 * (n + 1)) ≫ proj = 0 := by
      rw [show P.complex.d (2 * (n + 1) + 1) (2 * (n + 1)) = mulX₀ from
        hC_even (2 * (n + 1)) ⟨n + 1, by ring⟩]
      exact h0p
    let ξ : CategoryTheory.Abelian.Ext.{0} M M (2 * (n + 1)) :=
      P.extMk proj (2 * (n + 1) + 1) rfl hdp
    refine ⟨ξ, 0, fun hzero ↦ ?_⟩
    rw [P.extMk_eq_zero_iff proj (2 * (n + 1) + 1) rfl hdp (2 * n + 1) (by omega)] at hzero
    obtain ⟨g, hg⟩ := hzero
    let g' : Rfree ⟶ M := g
    have hg' : mulX₁ ≫ g' = proj := by
      rwa [show P.complex.d (2 * (n + 1)) (2 * n + 1) = mulX₁ from
        hC_odd (2 * n + 1) ⟨n, by ring⟩] at hg
    have hg1 : x₁ • g'.hom 1 = I₀.mkQ 1 := by
      have h1 := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hg') 1
      change g'.hom (x₁ * 1) = I₀.mkQ 1 at h1
      calc x₁ • g'.hom 1 = g'.hom (x₁ • (1 : R)) := (map_smul _ _ _).symm
        _ = g'.hom (x₁ * 1) := by rw [smul_eq_mul x₁ 1]
        _ = I₀.mkQ 1 := h1
    obtain ⟨r, hr⟩ := Submodule.mkQ_surjective I₀ (g'.hom 1)
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective r
    have hdiff : x₁ * π u - 1 ∈ I₀ := by
      rw [← Submodule.Quotient.mk_eq_zero I₀, ← Submodule.mkQ_apply, map_sub,
        ← smul_eq_mul x₁ (π u), map_smul, hr, hg1, sub_self]
    obtain ⟨s, hs⟩ := Ideal.mem_span_singleton.mp hdiff
    obtain ⟨v, rfl⟩ := Ideal.Quotient.mk_surjective s
    have hs' : x₁ * π u - 1 = x₀ * π v := hs
    have hmem : MvPowerSeries.X 1 * u - 1 - v * MvPowerSeries.X 0 ∈ J := by
      rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_sub, map_mul, map_mul]
      change x₁ * π u - 1 - π v * x₀ = 0
      rw [hs', mul_comm x₀ (π v), sub_self]
    have hc : MvPowerSeries.constantCoeff
        (MvPowerSeries.X 1 * u - 1 - v * MvPowerSeries.X 0) = 0 :=
      RingHom.mem_ker.mp (hJ_ker hmem)
    simp [MvPowerSeries.constantCoeff_X] at hc
  have hpd_top : CategoryTheory.projectiveDimension M = ⊤ := by
    by_contra hne
    obtain ⟨m, hm⟩ := (CategoryTheory.projectiveDimension_ne_top_iff M).mp hne
    have hsub : Subsingleton (CategoryTheory.Abelian.Ext.{0} M M (2 * (m + 1))) :=
      CategoryTheory.HasProjectiveDimensionLT.subsingleton M (m + 1)
        (2 * (m + 1)) (by omega) M
    exact not_subsingleton_iff_nontrivial.mpr (heven_nontriv m) hsub
  exact ⟨instLocR, hCI, hM_fin, hodd_vanish, heven_nontriv, hpd_top⟩

end IsLocalRing
