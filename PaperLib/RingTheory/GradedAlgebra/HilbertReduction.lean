/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.RingTheory.Filtration.HilbertCoeff
public import PaperLib.RingTheory.GradedAlgebra.Noetherian
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.RingTheory.MvPolynomial.WeightedHomogeneous
public import Mathlib.RingTheory.PowerSeries.Basic
public import TauCeti.RingTheory.CohenMacaulay.Ring
public import TauCeti.RingTheory.GradedAlgebra.HilbertSeries.RegularSequence
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Ideal

import Mathlib.Algebra.Module.Submodule.Union
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Flat.Equalizer
import Mathlib.RingTheory.Flat.Localization
import Mathlib.RingTheory.GradedAlgebra.AlgHom
import Mathlib.RingTheory.HopkinsLevitzki
import Mathlib.RingTheory.Ideal.AssociatedPrime.Finiteness
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.TensorProduct.Quotient
import TauCeti.LinearAlgebra.Dimension.DirectSum
import TauCeti.RingTheory.CohenMacaulay.Basic
import TauCeti.RingTheory.CohenMacaulay.RegularSequence
import TauCeti.RingTheory.GradedAlgebra.Basic
import TauCeti.RingTheory.GradedAlgebra.Degree.One
import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient
import TauCeti.RingTheory.KrullDimension.Basic
import TauCeti.RingTheory.KrullDimension.Fiber
import TauCeti.RingTheory.KrullDimension.Regular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Hilbert Series, Flat Graded Extensions, and Reduction Numbers of Standard Graded Algebras

Hilbert series of locally finite `ℕ`-graded `k`-algebras, standard graded algebras, multiplicativity
of Hilbert series along degree-preserving flat extensions, `h`-polynomial factorization modulo
linear regular sequences, and the identification of the reduction number of the homogeneous maximal
ideal (both globally and after localization at the irrelevant ideal) with the `h`-polynomial degree
for standard graded Cohen–Macaulay algebras over infinite fields.

## Main declarations

- `GradedAlgebra.hilbertSeries`, `GradedAlgebra.hilbertSeries_def`,
  `GradedAlgebra.coeff_hilbertSeries`: integer-coefficient Hilbert series `∑ₙ dim_k (𝒜 n) Xⁿ`.
- `GradedAlgebra.IsStandardGraded`, `GradedAlgebra.isStandardGraded_def`,
  `GradedAlgebra.isStandardGraded_iff`, `GradedAlgebra.IsStandardGraded.mem_irrelevant_pow_iff`,
  `GradedAlgebra.IsStandardGraded.irrelevant_pow_eq_bot_iff`,
  `GradedAlgebra.IsStandardGraded.quotient`: connected `ℕ`-graded `k`-algebras generated in
  degree `1`, powers of the irrelevant ideal, and stability under homogeneous quotients.
- `GradedAlgebra.hilbertSeries_eq_mul_of_flat`: `H_S(t) = H_R(t) * H_F(t)` for a degree-preserving
  flat extension `R → S` with fiber `F = S ⧸ ℛ₊ S`.
- `GradedAlgebra.hilbertSeries_quotient_linear_isWeaklyRegular`,
  `GradedAlgebra.exists_polynomial_hilbertSeries_of_eventually_bot`,
  `GradedAlgebra.hPoly_coeff_zero_eq_one`: `h`-polynomial factorization modulo linear regular
  sequences.
- `GradedAlgebra.IsStandardGraded.exists_linear_isWeaklyRegular_artinian_in_subspace`,
  `GradedAlgebra.IsStandardGraded.exists_linear_isWeaklyRegular_artinian`: graded prime avoidance
  producing a linear regular sequence of length `dim A_𝔪` with Artinian quotient.
- `GradedAlgebra.IsStandardGraded.reductionNumberOn_ofList_eq_natDegree_hPoly`,
  `GradedAlgebra.IsStandardGraded.reductionNumberOn_localization_ofList_eq_natDegree_hPoly`,
  `GradedAlgebra.IsStandardGraded.exists_hPoly_and_reductionNumberOn_eq_natDegree`: reduction
  number of the homogeneous maximal ideal equals the `h`-polynomial degree.
- `GradedAlgebra.hPoly_natDegree_le_of_flat_graded`: `deg h_R ≤ deg h_S` along flat graded
  extensions with Artinian fiber.
- `GradedAlgebra.isStandardGraded_mvPolynomial_fin_one`,
  `GradedAlgebra.hilbertSeries_mvPolynomial_fin_one_mul_one_sub_X`,
  `GradedAlgebra.not_isStandardGraded_mvPolynomial_weight_two`: concrete `[Nontrivial]` witnesses.

## References

* Mohsen Asgharzadeh, *Reduction numbers under flat extensions*, arXiv:2610.41659 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open DirectSum HomogeneousIdeal

namespace GradedAlgebra

/-! ### Hilbert series and standard graded `k`-algebras -/

section HilbertSeriesDefs

variable (k : Type*) [Field k] {A : Type*} [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A)

/-- The integer-coefficient Hilbert series `∑ₙ dim_k (𝒜 n) Xⁿ` of an `ℕ`-graded `k`-algebra `𝒜`. -/
noncomputable def hilbertSeries : PowerSeries ℤ :=
  PowerSeries.mk fun n ↦ (Module.finrank k (𝒜 n) : ℤ)

/-- Definitional unfolding of `GradedAlgebra.hilbertSeries`. -/
theorem hilbertSeries_def :
    hilbertSeries k 𝒜 = PowerSeries.mk fun n ↦ (Module.finrank k (𝒜 n) : ℤ) := rfl

/-- The `n`-th coefficient of `hilbertSeries k 𝒜` is `(Module.finrank k (𝒜 n) : ℤ)`. -/
@[simp, grind =]
theorem coeff_hilbertSeries (n : ℕ) :
    PowerSeries.coeff n (hilbertSeries k 𝒜) = (Module.finrank k (𝒜 n) : ℤ) :=
  PowerSeries.coeff_mk n _

/-- An `ℕ`-graded `k`-algebra `𝒜` is *standard graded* if it is connected (`𝒜 0 ⊆ k · 1`) and
generated as a `k`-algebra by its degree-`1` component `𝒜 1`. -/
def IsStandardGraded : Prop :=
  (∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) ∧ Algebra.adjoin k (𝒜 1 : Set A) = ⊤

/-- Definitional unfolding of `GradedAlgebra.IsStandardGraded`. -/
theorem isStandardGraded_def :
    IsStandardGraded k 𝒜 =
      ((∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) ∧ Algebra.adjoin k (𝒜 1 : Set A) = ⊤) := rfl

/-- Characterization of `GradedAlgebra.IsStandardGraded`. -/
@[grind =]
theorem isStandardGraded_iff :
    IsStandardGraded k 𝒜 ↔
      (∀ x ∈ 𝒜 0, x ∈ (⊥ : Subalgebra k A)) ∧ Algebra.adjoin k (𝒜 1 : Set A) = ⊤ := Iff.rfl

end HilbertSeriesDefs

/-! ### Standard graded algebras and powers of the irrelevant ideal -/

section StandardGraded

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  {𝒜 : ℕ → Submodule k A} [GradedAlgebra 𝒜]

/-- If `x ∈ (irrelevant 𝒜).toIdeal ^ n`, then every homogeneous component of `x` of degree `< n`
vanishes. -/
theorem decompose_eq_zero_of_mem_irrelevant_pow :
    ∀ {n : ℕ} {x : A}, x ∈ (irrelevant 𝒜).toIdeal ^ n →
      ∀ j < n, (decompose 𝒜 x j : A) = 0
  | 0, _, _, j, hj => (Nat.not_lt_zero j hj).elim
  | n + 1, x, hx, j, hj => by
    rw [pow_succ'] at hx
    refine Submodule.mul_induction_on hx (fun a ha b hb ↦ ?_) fun _ _ hu hv ↦ by
      rw [decompose_add, DirectSum.add_apply, AddMemClass.coe_add, hu, hv, add_zero]
    have ha0 : ∀ i < 1, decompose 𝒜 a i = 0 := fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact Subtype.ext ((mem_irrelevant_iff 𝒜 a).mp ha)
    rw [decompose_mul]
    exact congr_arg Subtype.val (mul_apply_eq_zero ha0
      (fun l hl ↦ Subtype.ext (decompose_eq_zero_of_mem_irrelevant_pow hb l hl)) (by omega))

/-- In a standard graded `k`-algebra, `𝒜 (n + 1) = 𝒜 1 * 𝒜 n` for every `n : ℕ`. -/
theorem IsStandardGraded.grade_succ_eq_mul (hstd : IsStandardGraded k 𝒜) (n : ℕ) :
    𝒜 (n + 1) = 𝒜 1 * 𝒜 n := by
  classical
  refine le_antisymm ?_ (by simpa [add_comm] using TauCeti.GradedAlgebra.mul_le_grade_add 𝒜 1 n)
  have htop : Algebra.adjoin (𝒜 0) (𝒜 1 : Set A) = ⊤ := by
    rw [← TauCeti.GradedAlgebra.adjoin_grade_zero_union_grade_one_eq_top_iff]
    exact top_unique (hstd.2 ▸ Algebra.adjoin_mono Set.subset_union_right)
  have hstep : ∀ y ∈ Subsemiring.closure (𝒜 1 : Set A), ∀ d, (decompose 𝒜 y d : A) ∈ 𝒜 1 ^ d :=
    fun y hy ↦ by
      induction hy using Subsemiring.closure_induction with
      | mem z hz =>
        intro d; by_cases hd : d = 1
        · subst hd; rwa [decompose_of_mem_same 𝒜 hz, pow_one]
        · rw [decompose_of_mem_ne 𝒜 hz (Ne.symm hd)]; exact zero_mem _
      | zero => intro d; simp
      | one =>
        intro d; by_cases hd : d = 0
        · subst hd
          rw [decompose_of_mem_same 𝒜 SetLike.GradedOne.one_mem, pow_zero, Submodule.mem_one]
          exact ⟨1, map_one _⟩
        · rw [decompose_of_mem_ne 𝒜 SetLike.GradedOne.one_mem (Ne.symm hd)]; exact zero_mem _
      | add u v _ _ hu hv =>
        intro d; rw [decompose_add, DirectSum.add_apply, Submodule.coe_add]
        exact add_mem (hu d) (hv d)
      | mul u v _ _ hu hv =>
        intro d; rw [decompose_mul, coe_mul_apply_eq_sum_antidiagonal]
        refine Submodule.sum_mem _ fun ij hij ↦ ?_
        rw [← Finset.mem_antidiagonal.mp hij, pow_add]
        exact Submodule.mul_mem_mul (hu ij.1) (hv ij.2)
  have hle : ∀ m, 𝒜 1 ^ m ≤ 𝒜 m := fun m ↦ by
    induction m with
    | zero =>
      rw [pow_zero, Submodule.one_eq_span, Submodule.span_le, Set.singleton_subset_iff]
      exact SetLike.GradedOne.one_mem
    | succ m ih =>
      rw [pow_succ']
      exact Submodule.mul_le.mpr fun a ha b hb ↦ by
        simpa [add_comm] using SetLike.mul_mem_graded ha (ih hb)
  intro x hx
  have hxpow : x ∈ 𝒜 1 ^ (n + 1) := by
    have hcl := TauCeti.GradedAlgebra.mem_closure_grade_one 𝒜 (Nat.succ_pos n) htop hx
    simpa [decompose_of_mem_same 𝒜 hx] using hstep x hcl (n + 1)
  rw [pow_succ'] at hxpow
  exact Submodule.mul_le.mpr (fun a ha b hb ↦ Submodule.mul_mem_mul ha (hle n hb)) hxpow

/-- In a standard graded `k`-algebra, every element of `𝒜 n` belongs to
`(HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n`. -/
theorem IsStandardGraded.grade_le_irrelevant_pow (hstd : IsStandardGraded k 𝒜) (n : ℕ) :
    (𝒜 n : Set A) ⊆ ((irrelevant 𝒜).toIdeal ^ n : Ideal A) := by
  induction n with
  | zero => intro x _; rw [pow_zero, Ideal.one_eq_top]; exact Submodule.mem_top
  | succ n ih =>
    intro x hx; rw [hstd.grade_succ_eq_mul n] at hx; rw [pow_succ']
    exact Submodule.mul_induction_on hx
      (fun a ha b hb ↦ Ideal.mul_mem_mul (mem_irrelevant_of_mem 𝒜 one_pos ha) (ih hb))
      (fun _ _ hu hv ↦ add_mem hu hv)

/-- In a standard graded `k`-algebra, `x ∈ (HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n` if and only
if every homogeneous component of `x` of degree `< n` vanishes. -/
theorem IsStandardGraded.mem_irrelevant_pow_iff (hstd : IsStandardGraded k 𝒜) (n : ℕ) (x : A) :
    x ∈ (irrelevant 𝒜).toIdeal ^ n ↔ ∀ j < n, (decompose 𝒜 x j : A) = 0 := by
  classical
  refine ⟨fun hx ↦ decompose_eq_zero_of_mem_irrelevant_pow hx, fun h0 ↦ ?_⟩
  rw [← sum_support_decompose 𝒜 x]
  refine Ideal.sum_mem _ fun j _ ↦ ?_
  by_cases hj : j < n
  · rw [h0 j hj]; exact Ideal.zero_mem _
  · exact Ideal.pow_le_pow_right (Nat.le_of_not_lt hj)
      (hstd.grade_le_irrelevant_pow j (decompose 𝒜 x j).property)

/-- In a standard graded `k`-algebra, `(HomogeneousIdeal.irrelevant 𝒜).toIdeal ^ n = ⊥` if and only
if `𝒜 j = ⊥` for all `j ≥ n`. -/
theorem IsStandardGraded.irrelevant_pow_eq_bot_iff (hstd : IsStandardGraded k 𝒜) (n : ℕ) :
    (irrelevant 𝒜).toIdeal ^ n = ⊥ ↔ ∀ j ≥ n, 𝒜 j = ⊥ := by
  refine ⟨fun hbot j hj ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ ?_, fun hvan ↦ ?_⟩
  · have hx' : x ∈ (irrelevant 𝒜).toIdeal ^ n :=
      Ideal.pow_le_pow_right hj (hstd.grade_le_irrelevant_pow j hx)
    rwa [hbot, Submodule.mem_bot] at hx'
  · rw [_root_.eq_bot_iff]; intro x hx; rw [Submodule.mem_bot]
    have hdec : decompose 𝒜 x = 0 := by
      ext j : 1; by_cases hj : j < n
      · exact Subtype.ext (decompose_eq_zero_of_mem_irrelevant_pow hx j hj)
      · exact Subtype.ext ((Submodule.eq_bot_iff _).mp (hvan j (Nat.le_of_not_lt hj)) _
          (decompose 𝒜 x j).property)
    simpa using congr_arg (decompose 𝒜).symm hdec

/-- In a standard graded `k`-algebra, `(HomogeneousIdeal.irrelevant 𝒜).toIdeal` is generated by
`𝒜 1`. -/
theorem IsStandardGraded.irrelevant_eq_span_grade_one (hstd : IsStandardGraded k 𝒜) :
    (irrelevant 𝒜).toIdeal = Ideal.span (𝒜 1 : Set A) := by
  refine le_antisymm ?_ (Ideal.span_le.mpr fun _ hx ↦ mem_irrelevant_of_mem 𝒜 one_pos hx)
  rw [toIdeal_irrelevant_le]; intro i hi x hx
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hi.ne'
  rw [hstd.grade_succ_eq_mul m] at hx
  exact Submodule.mul_induction_on hx
    (fun a ha b _ ↦ Ideal.mul_mem_right b _ (Ideal.subset_span ha)) (fun _ _ hu hv ↦ add_mem hu hv)

/-- For a standard graded `k`-algebra `𝒜` and any homogeneous ideal `I`, the quotient grading on
`A ⧸ I` is again standard graded. -/
theorem IsStandardGraded.quotient (hstd : IsStandardGraded k 𝒜) {I : Ideal A}
    (hI : I.IsHomogeneous 𝒜) :
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    IsStandardGraded k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I) := by
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  refine ⟨fun y hy ↦ ?_, _root_.eq_top_iff.mpr fun y _ ↦ ?_⟩
  · obtain ⟨x, hx, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp hy
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hstd.1 x hx)
    exact Algebra.mem_bot.mpr ⟨c, by rw [← Ideal.Quotient.mkₐ_eq_mk k I, ← hc, AlgHom.commutes]⟩
  · obtain ⟨x, rfl⟩ := Ideal.Quotient.mk_surjective y
    have hx : x ∈ Algebra.adjoin k (𝒜 1 : Set A) := by rw [hstd.2]; trivial
    induction hx using Algebra.adjoin_induction with
    | mem z hz =>
      exact Algebra.subset_adjoin (TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hz)
    | algebraMap c =>
      rw [← Ideal.Quotient.mkₐ_eq_mk k I, AlgHom.commutes]
      exact Subalgebra.algebraMap_mem _ c
    | add u v _ _ hu hv => rw [map_add]; exact add_mem (hu trivial) (hv trivial)
    | mul u v _ _ hu hv => rw [map_mul]; exact mul_mem (hu trivial) (hv trivial)

end StandardGraded

/-! ### Multiplicativity of Hilbert series under degree-preserving flat extensions -/

section FlatGradedExtension

open scoped TensorProduct

variable {k R S : Type*} [Field k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S]
  (ℛ : ℕ → Submodule k R) (𝒮 : ℕ → Submodule k S)
  [GradedAlgebra ℛ] [GradedAlgebra 𝒮]

omit [IsScalarTower k R S] in
/-- The image of a homogeneous ideal under a degree-preserving `k`-algebra map is homogeneous. -/
theorem isHomogeneous_map_of_graded (hgr : ∀ n, ∀ r ∈ ℛ n, algebraMap R S r ∈ 𝒮 n)
    {I : Ideal R} (hI : I.IsHomogeneous ℛ) :
    (I.map (algebraMap R S)).IsHomogeneous 𝒮 := by
  have hspan : I = Ideal.span ((↑) '' (((↑) : Subtype (SetLike.IsHomogeneousElem ℛ) → R) ⁻¹' I)) :=
    hI.toIdeal_homogeneousCore_eq_self.symm
  rw [hspan, Ideal.map_span]
  refine Ideal.homogeneous_span 𝒮 _ ?_
  rintro y ⟨_, ⟨⟨x, ⟨d, hxd⟩⟩, -, rfl⟩, rfl⟩
  exact ⟨d, hgr d x hxd⟩

/-- **Graded Nakayama surjectivity for `ℕ`-graded algebras.** If `f : R → S` is degree-preserving
and homogeneous elements `u i ∈ 𝒮 (d i)` map to a `k`-spanning family of `S ⧸ ℛ₊ S`, then `u`
spans `S` as an `R`-module. -/
private theorem span_eq_top_of_graded_fiber_span
    (hgr : ∀ n, ∀ r ∈ ℛ n, algebraMap R S r ∈ 𝒮 n)
    {ι : Type*} (d : ι → ℕ) (u : ι → S) (hu : ∀ i, u i ∈ 𝒮 (d i))
    (hspan : ∀ n, ∀ y ∈ 𝒮 n,
      Ideal.Quotient.mk ((irrelevant ℛ).toIdeal.map (algebraMap R S)) y ∈
        Submodule.span k (Set.range fun i : {i : ι // d i = n} ↦
          Ideal.Quotient.mk ((irrelevant ℛ).toIdeal.map (algebraMap R S)) (u i.val))) :
    Submodule.span R (Set.range u) = ⊤ := by
  classical
  set N : Submodule R S := Submodule.span R (Set.range u)
  set mR : Ideal R := (irrelevant ℛ).toIdeal
  have hpiece : ∀ n, ∀ y ∈ 𝒮 n, y ∈ N := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro y hy
      obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hspan n y hy)
      set z : S := ∑ i ∈ c.support, c i • u i.val
      have hzN : z ∈ N := Submodule.sum_mem _ fun i _ ↦ by
        rw [← algebraMap_smul R (c i) (u i.val)]
        exact N.smul_mem _ (Submodule.subset_span ⟨i.val, rfl⟩)
      have hz_deg : z ∈ 𝒮 n := Submodule.sum_mem _ fun ⟨i₀, hi₀⟩ _ ↦
        (𝒮 n).smul_mem (c ⟨i₀, hi₀⟩) (by simpa [hi₀] using hu i₀)
      have hsub_mem : y - z ∈ mR.map (algebraMap R S) := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, sub_eq_zero, ← hc, Finsupp.sum, map_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← Ideal.Quotient.mkₐ_eq_mk k _, map_smul]
      obtain ⟨m, a, g, hga⟩ := Submodule.mem_span_set'.mp hsub_mem
      have hproj : y - z = (decompose 𝒮 (∑ idx, a idx • (g idx : S)) n : S) := by
        rw [hga]; exact (decompose_of_mem_same 𝒮 (sub_mem hy hz_deg)).symm
      have hsubN : y - z ∈ N := by
        rw [hproj, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
        refine N.sum_mem fun idx _ ↦ ?_
        obtain ⟨r, hr_mR, hrg⟩ := (g idx).property
        rw [smul_eq_mul, ← hrg, ← DirectSum.sum_support_decompose ℛ r, map_sum,
          Finset.mul_sum, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
        refine N.sum_mem fun j hj ↦ ?_
        have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ DFinsupp.mem_support_iff.mp hj
          (hj0 ▸ Subtype.ext ((mem_irrelevant_iff ℛ r).mp hr_mR))
        rw [mul_comm (a idx), coe_decompose_mul_of_left_mem 𝒮 n (hgr j _
            (decompose ℛ r j).property)]
        split_ifs with hjn
        · rw [← Algebra.smul_def]
          exact N.smul_mem (decompose ℛ r j : R)
            (ih (n - j) (by omega) _ (decompose 𝒮 (a idx) (n - j)).property)
        · exact N.zero_mem
      simpa [sub_add_cancel] using N.add_mem hsubN hzN
  refine _root_.eq_top_iff.mpr fun s _ ↦ ?_
  rw [← sum_support_decompose 𝒮 s]
  exact N.sum_mem fun n _ ↦ hpiece n _ (decompose 𝒮 s n).property

/-- **Graded Nakayama vanishing for graded submodules of a shifted free `R`-module.** If
`K ≤ (ι →₀ R)` satisfies `K ≤ ℛ₊ • K`, then `K = ⊥`. -/
private theorem ker_eq_bot_of_graded_le_irrelevant_smul
    {ι : Type*} (d : ι → ℕ) (K : Submodule R (ι →₀ R))
    (hK_le : K ≤ (irrelevant ℛ).toIdeal • K) :
    K = ⊥ := by
  classical
  let projK (n : ℕ) (x : ι →₀ R) : ι →₀ R :=
    Finsupp.onFinset x.support
      (fun i ↦ if d i ≤ n then (decompose ℛ (x i) (n - d i) : R) else 0)
      (fun i hi ↦ by by_contra hnot; simp [Finsupp.notMem_support_iff.mp hnot] at hi)
  have hvan : ∀ n : ℕ, ∀ x ∈ K, projK n x = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro x hxK
      refine Submodule.smul_induction_on (hK_le hxK) (fun r hr y hyK ↦ ?_) fun a b ha hb ↦ ?_
      · ext i
        change (if d i ≤ n then (decompose ℛ ((r • y) i) (n - d i) : R) else 0) = 0
        split_ifs with hdi
        · rw [_root_.smul_apply, smul_eq_mul, ← DirectSum.sum_support_decompose ℛ r,
            Finset.sum_mul, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
          refine Finset.sum_eq_zero fun j hj ↦ ?_
          have hj_pos : 0 < j := Nat.pos_of_ne_zero fun hj0 ↦ DFinsupp.mem_support_iff.mp hj
            (hj0 ▸ Subtype.ext ((mem_irrelevant_iff ℛ r).mp hr))
          rw [coe_decompose_mul_of_left_mem ℛ (n - d i) (decompose ℛ r j).property]
          split_ifs with hjn
          · have hprev := congr_arg (fun f : ι →₀ R ↦ f i) (ih (n - j) (by omega) y hyK)
            have hle : d i ≤ n - j := by omega
            simp only [projK, Finsupp.onFinset_apply, hle, ↓reduceIte, FunLike.coe_zero,
              Pi.zero_apply] at hprev
            rw [show n - d i - j = n - j - d i by omega, hprev, mul_zero]
          · rfl
        · rfl
      · ext i
        have ha' := congr_arg (fun f : ι →₀ R ↦ f i) ha
        have hb' := congr_arg (fun f : ι →₀ R ↦ f i) hb
        simp only [projK, Finsupp.onFinset_apply, _root_.add_apply, decompose_add,
          DirectSum.add_apply, Submodule.coe_add, FunLike.coe_zero, Pi.zero_apply] at ha' hb' ⊢
        split_ifs with hdi
        · simp only [hdi, ↓reduceIte] at ha' hb'; rw [ha', hb', add_zero]
        · rfl
  rw [_root_.eq_bot_iff]; intro x hxK; rw [Submodule.mem_bot]; ext i
  rw [FunLike.coe_zero, Pi.zero_apply]
  have hdec : decompose ℛ (x i) = 0 := by
    ext m : 1
    have h0 := congr_arg (fun f : ι →₀ R ↦ f i) (hvan (d i + m) x hxK)
    simp only [projK, Finsupp.onFinset_apply, Nat.le_add_right, ↓reduceIte, FunLike.coe_zero,
      Pi.zero_apply] at h0
    rw [Nat.add_sub_cancel_left] at h0; exact Subtype.ext h0
  simpa using congr_arg (decompose ℛ).symm hdec

/-- **Multiplicativity of Hilbert series under degree-preserving flat extensions.** Let
`R = ⨁ ℛ n` and `S = ⨁ 𝒮 n` be locally finite `ℕ`-graded `k`-algebras with `ℛ 0 ⊆ k · 1`, and
suppose `S` is a degree-preserving flat `R`-algebra. Then the graded fiber `F := S ⧸ ℛ₊ S`
satisfies `hilbertSeries k 𝒮 = hilbertSeries k ℛ * hilbertSeries k (quotientPiece 𝒮 (ℛ₊ S))`. -/
theorem hilbertSeries_eq_mul_of_flat
    (hconn : ∀ r ∈ ℛ 0, r ∈ (⊥ : Subalgebra k R))
    (hgr : ∀ n, ∀ r ∈ ℛ n, algebraMap R S r ∈ 𝒮 n)
    [∀ n, Module.Finite k (ℛ n)] [∀ n, Module.Finite k (𝒮 n)]
    [Module.Flat R S] :
    hilbertSeries k 𝒮 =
      hilbertSeries k ℛ *
        hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒮
          ((irrelevant ℛ).toIdeal.map (algebraMap R S))) := by
  classical
  set mR : Ideal R := (irrelevant ℛ).toIdeal
  set mRS : Ideal S := mR.map (algebraMap R S)
  set ℱ : ℕ → Submodule k (S ⧸ mRS) := TauCeti.GradedAlgebra.quotientPiece 𝒮 mRS
  let b : ∀ q : ℕ, Module.Basis (Fin (Module.finrank k (ℱ q))) k (ℱ q) :=
    fun q ↦ Module.finBasis k (ℱ q)
  let ι := Σ q : ℕ, Fin (Module.finrank k (ℱ q))
  let d : ι → ℕ := Sigma.fst
  choose u hu_mem hu_mk using fun i : ι ↦
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒮 mRS).mp (b i.1 i.2).property
  let φ : (ι →₀ R) →ₗ[R] S := Finsupp.linearCombination R u
  have hφ_surj : Function.Surjective φ := by
    rw [← LinearMap.range_eq_top, Finsupp.range_linearCombination]
    refine span_eq_top_of_graded_fiber_span ℛ 𝒮 hgr d u hu_mem fun n y hy ↦ ?_
    have hyF := TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒮 mRS hy
    have hval : ∑ j, ((b n).repr ⟨Ideal.Quotient.mk mRS y, hyF⟩ j) • (b n j : S ⧸ mRS) =
        Ideal.Quotient.mk mRS y := by
      simpa only [Submodule.coe_sum, Submodule.coe_smul] using
        congr_arg Subtype.val ((b n).sum_repr ⟨Ideal.Quotient.mk mRS y, hyF⟩)
    rw [← hval]
    exact Submodule.sum_mem _ fun j _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨⟨n, j⟩, rfl⟩, hu_mk ⟨n, j⟩⟩)
  have hφ_inj : Function.Injective φ := by
    rw [← LinearMap.ker_eq_bot]
    set K : Submodule R (ι →₀ R) := LinearMap.ker φ
    refine ker_eq_bot_of_graded_le_irrelevant_smul ℛ d K ?_
    have hker_eq : LinearMap.ker (φ.lTensor (R ⧸ mR)) = ⊥ := by
      rw [_root_.eq_bot_iff]; intro t ht
      rw [LinearMap.mem_ker] at ht; rw [Submodule.mem_bot]
      let eDom : (R ⧸ mR) ⊗[R] (ι →₀ R) ≃ₗ[R] (ι →₀ (R ⧸ mR)) :=
        TensorProduct.finsuppRight R R (R ⧸ mR) R ι ≪≫ₗ
          Finsupp.mapRange.linearEquiv (TensorProduct.rid R (R ⧸ mR))
      let eCod : (R ⧸ mR) ⊗[R] S ≃ₗ[R] S ⧸ mRS :=
        TensorProduct.quotTensorEquivQuotSMul S mR ≪≫ₗ
          Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map mR) ≪≫ₗ
            Submodule.Quotient.restrictScalarsEquiv R mRS
      have hmk_out (q : R ⧸ mR) : Ideal.Quotient.mk mR (Quotient.out q) = q := Quotient.out_eq q
      let evalQ (i : ι) (q : R ⧸ mR) : S ⧸ mRS :=
        Ideal.Quotient.mk mRS (algebraMap R S (Quotient.out q) * u i)
      have heval_zero (i : ι) : evalQ i 0 = 0 :=
        Ideal.Quotient.eq_zero_iff_mem.mpr <| Ideal.mul_mem_right _ _ <| Ideal.mem_map_of_mem _ <|
          Ideal.Quotient.eq_zero_iff_mem.mp (hmk_out 0)
      have heval_add (i : ι) (p q : R ⧸ mR) : evalQ i (p + q) = evalQ i p + evalQ i q := by
        rw [← map_add, Ideal.Quotient.eq, ← add_mul, ← map_add, ← sub_mul, ← map_sub]
        refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_add, hmk_out, hmk_out, hmk_out,
          sub_self]
      have hmap : ∀ x, eCod (φ.lTensor (R ⧸ mR) x) = (eDom x).sum evalQ := fun x ↦ by
        induction x using TensorProduct.inductionOn with
        | tmul q f =>
          obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective q
          induction f using Finsupp.induction_linear with
          | zero => simp
          | add f₁ f₂ h₁ h₂ =>
            rw [TensorProduct.tmul_add, map_add, map_add, map_add, h₁, h₂,
              Finsupp.sum_add_index' heval_zero heval_add]
          | single i a =>
            rw [LinearMap.lTensor_tmul, Finsupp.linearCombination_single, Algebra.smul_def]
            change Ideal.Quotient.mk mRS (r • (algebraMap R S a * u i)) = _
            have heDom : eDom (Ideal.Quotient.mk mR r ⊗ₜ[R] Finsupp.single i a) =
                Finsupp.single i (a • Ideal.Quotient.mk mR r) := by simp [eDom]
            rw [heDom, Finsupp.sum_single_index (heval_zero i), Algebra.smul_def,
              Ideal.Quotient.eq, ← mul_assoc, ← map_mul, ← sub_mul, ← map_sub]
            refine Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ ?_)
            rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_mul, hmk_out,
              Algebra.smul_def, Ideal.Quotient.algebraMap_eq, mul_comm, sub_self]
        | add x y hx hy =>
          rw [map_add, map_add, map_add, hx, hy, Finsupp.sum_add_index' heval_zero heval_add]
      set g : ι →₀ (R ⧸ mR) := eDom t
      have hsum_eq : ∑ i ∈ g.support, evalQ i (g i) = 0 := by
        have h0 := hmap t; rw [ht, map_zero] at h0; exact h0.symm
      choose c hc using fun i : ι ↦
        TauCeti.GradedAlgebra.exists_sub_algebraMap_mem_irrelevant ℛ hconn (Quotient.out (g i))
      have hsum_k : ∑ i ∈ g.support, c i • (b i.1 i.2 : S ⧸ mRS) = 0 := by
        rw [← hsum_eq]; refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [← hu_mk i, Algebra.smul_def, ← Ideal.Quotient.mkₐ_eq_mk k mRS,
          ← (Ideal.Quotient.mkₐ k mRS).commutes (c i), ← map_mul, Ideal.Quotient.mkₐ_eq_mk,
          Ideal.Quotient.eq, IsScalarTower.algebraMap_apply k R S, ← sub_mul, ← map_sub]
        exact Ideal.mul_mem_right _ _ (Ideal.mem_map_of_mem _ (by simpa using mR.neg_mem (hc i)))
      have hF_indep := TauCeti.GradedAlgebra.iSupIndep_quotientPiece 𝒮 mRS
        (isHomogeneous_map_of_graded ℛ 𝒮 hgr (irrelevant ℛ).isHomogeneous)
      have hg_zero : g = 0 := by
        ext i; rw [FunLike.coe_zero, Pi.zero_apply]; by_contra hgi
        have hi_supp : i ∈ g.support := Finsupp.mem_support_iff.mpr hgi
        let s_q (q : ℕ) : S ⧸ mRS :=
          ∑ j ∈ g.support.filter (fun p ↦ p.1 = q), c j • (b j.1 j.2 : S ⧸ mRS)
        have hs_q_mem (q : ℕ) : s_q q ∈ ℱ q := Submodule.sum_mem _ fun j hj ↦ by
          have hq : j.1 = q := (Finset.mem_filter.mp hj).2; subst hq
          exact (ℱ j.1).smul_mem (c j) (b j.1 j.2).property
        let elem : Π₀ q : ℕ, ℱ q := ∑ q ∈ g.support.image Sigma.fst,
          DFinsupp.single (β := fun q ↦ ℱ q) q ⟨s_q q, hs_q_mem q⟩
        have helem0 : elem = 0 := hF_indep.dfinsupp_lsum_injective <| by
          simp only [elem, map_sum, DFinsupp.lsum_single, Submodule.coe_subtype, map_zero]
          rwa [Finset.sum_fiberwise_of_maps_to (fun _ hj ↦ Finset.mem_image_of_mem _ hj)]
        have hzero_q : s_q i.1 = 0 := by
          have h1 := congr_arg (fun f : Π₀ q : ℕ, ℱ q ↦ (f i.1 : S ⧸ mRS)) helem0
          rw [DFinsupp.zero_apply, ZeroMemClass.coe_zero] at h1
          exact (by simpa [elem, DFinsupp.sum_apply] using h1 :
            i.1 ∈ g.support.image Sigma.fst → s_q i.1 = 0) (Finset.mem_image_of_mem _ hi_supp)
        let f_i (j : Fin (Module.finrank k (ℱ i.1))) : k :=
          if (⟨i.1, j⟩ : ι) ∈ g.support then c ⟨i.1, j⟩ else 0
        have hlin : ∑ j : Fin (Module.finrank k (ℱ i.1)), f_i j • (b i.1 j : ℱ i.1) = 0 := by
          apply Subtype.ext; rw [Submodule.coe_sum, ZeroMemClass.coe_zero, ← hzero_q]
          simp only [s_q, f_i, Submodule.coe_smul]
          have hite : ∀ j : Fin (Module.finrank k (ℱ i.1)),
              (if (⟨i.1, j⟩ : ι) ∈ g.support then c ⟨i.1, j⟩ else 0) • (b i.1 j : S ⧸ mRS) =
                if (⟨i.1, j⟩ : ι) ∈ g.support then c ⟨i.1, j⟩ • (b i.1 j : S ⧸ mRS) else 0 :=
            fun j ↦ by split_ifs <;> simp
          simp_rw [hite, ← Finset.sum_filter]
          refine Finset.sum_bij (fun j _ ↦ ⟨i.1, j⟩)
            (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, rfl⟩)
            (fun _ _ _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2)
            (fun p hp ↦ by
              obtain ⟨hp_s, hp_e⟩ := Finset.mem_filter.mp hp; rcases p with ⟨q, j⟩
              dsimp at hp_e; subst hp_e
              exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hp_s⟩, rfl⟩) (fun _ _ ↦ rfl)
        have hci : c i = 0 := by
          have h0 := (Fintype.linearIndependent_iff.mp (b i.1).linearIndependent f_i hlin) i.2
          change (if i ∈ g.support then c i else 0) = 0 at h0
          simpa only [hi_supp, ↓reduceIte] using h0
        exact hgi <| (hmk_out (g i)).symm.trans <| Ideal.Quotient.eq_zero_iff_mem.mpr <| by
          have h := hc i; rwa [hci, map_zero, sub_zero] at h
      exact eDom.injective (hg_zero.trans (map_zero eDom).symm)
    have hbot : Subsingleton (LinearMap.ker (φ.lTensor (R ⧸ mR))) :=
      Submodule.subsingleton_iff_eq_bot.mpr hker_eq
    have : Subsingleton ((R ⧸ mR) ⊗[R] K) :=
      (φ.kerLTensorEquivOfSurjective hφ_surj (R ⧸ mR)).symm.injective.subsingleton
    have : Subsingleton (HasQuotient.Quotient (K : Type _) (mR • (⊤ : Submodule R K))) :=
      (TensorProduct.quotTensorEquivQuotSMul K mR).symm.injective.subsingleton
    intro x hxK
    have h0 : (Submodule.Quotient.mk (⟨x, hxK⟩ : K) :
        HasQuotient.Quotient (K : Type _) (mR • (⊤ : Submodule R K))) = 0 := Subsingleton.elim _ _
    rw [Submodule.Quotient.mk_eq_zero] at h0
    have hmap : (mR • (⊤ : Submodule R K)).map K.subtype = mR • K := by
      rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
    exact hmap ▸ ⟨⟨x, hxK⟩, h0, rfl⟩
  have hmap_dec (r : R) (m : ℕ) :
      (decompose 𝒮 (algebraMap R S r) m : S) = algebraMap R S (decompose ℛ r m : R) :=
    (map_directSumDecompose ℛ 𝒮
      ({ toAlgHom := IsScalarTower.toAlgHom k R S, map_mem := fun hx ↦ hgr _ _ hx } :
        ℛ →ₐᵍ[k] 𝒮)).symm
  ext n
  rw [coeff_hilbertSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q ↦ PowerSeries.coeff p (hilbertSeries k ℛ) * PowerSeries.coeff q (hilbertSeries k ℱ))]
  simp only [coeff_hilbertSeries, ← Nat.cast_mul, ← Nat.cast_sum]; congr 1
  let J := Σ q : Fin (n + 1), Fin (Module.finrank k (ℱ q.val))
  let ψComp (j : J) : ℛ (n - j.1.val) →ₗ[k] 𝒮 n :=
    { toFun := fun r ↦ ⟨algebraMap R S r.val * u ⟨j.1.val, j.2⟩, by
        have hmul := SetLike.mul_mem_graded (hgr _ _ r.property) (hu_mem ⟨j.1.val, j.2⟩)
        rwa [Nat.sub_add_cancel (Nat.lt_succ_iff.mp j.1.isLt)] at hmul⟩
      map_add' := fun a b ↦ Subtype.ext (by simp [add_mul])
      map_smul' := fun c a ↦ Subtype.ext (by
        simp [Algebra.smul_def, IsScalarTower.algebraMap_apply k R S, mul_assoc]) }
  let ψ : (⨁ j : J, ℛ (n - j.1.val)) →ₗ[k] 𝒮 n := DirectSum.toModule k J (𝒮 n) ψComp
  have hψ_of (j : J) (r : ℛ (n - j.1.val)) :
      (ψ (DirectSum.of (fun i : J ↦ ℛ (n - i.1.val)) j r) : S) =
        algebraMap R S (r : R) * u ⟨j.1.val, j.2⟩ :=
    congr_arg Subtype.val (DirectSum.toModule_lof k (φ := ψComp) j r)
  have hJ_inj : Function.Injective (fun j : J ↦ (⟨j.1.val, j.2⟩ : ι)) := by
    rintro ⟨⟨q₁, hq₁⟩, r₁⟩ ⟨⟨q₂, hq₂⟩, r₂⟩ h; dsimp at h; cases h; rfl
  have hψ_bij : Function.Bijective ψ := by
    refine ⟨fun a b hab ↦ ?_, fun ⟨s, hs⟩ ↦ ?_⟩
    · let liftFun (x : ⨁ j : J, ℛ (n - j.1.val)) : ι →₀ R :=
        Finsupp.onFinset (Finset.univ.image fun j : J ↦ (⟨j.1.val, j.2⟩ : ι))
          (fun i ↦ if h : i.1 < n + 1 then ((x ⟨⟨i.1, h⟩, i.2⟩ : ℛ (n - i.1)) : R) else 0)
          (fun i hi ↦ by
            by_cases h : i.1 < n + 1
            · exact Finset.mem_image.mpr ⟨⟨⟨i.1, h⟩, i.2⟩, Finset.mem_univ _, rfl⟩
            · simp [h] at hi)
      have hφ_lift (x : ⨁ j : J, ℛ (n - j.1.val)) : φ (liftFun x) = (ψ x : S) := by
        simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum]
        rw [Finset.sum_subset Finsupp.support_onFinset_subset
          (fun i _ hi ↦ by rw [Finsupp.notMem_support_iff.mp hi, zero_smul]),
          Finset.sum_image (fun j₁ _ j₂ _ h ↦ hJ_inj h)]
        have hψ_sum : (ψ x : S) = ∑ j : J, algebraMap R S (x j : R) * u ⟨j.1.val, j.2⟩ := by
          conv_lhs => rw [← DirectSum.sum_support_of x]
          rw [map_sum, Submodule.coe_sum, Finset.sum_subset (Finset.subset_univ _)]
          · exact Finset.sum_congr rfl fun j _ ↦ hψ_of j (x j)
          · intro j _ hj
            rw [hψ_of, DFinsupp.notMem_support_iff.mp hj, ZeroMemClass.coe_zero, map_zero, zero_mul]
        rw [hψ_sum]; refine Finset.sum_congr rfl fun ⟨⟨q, hq⟩, r⟩ _ ↦ ?_
        simp only [liftFun, Finsupp.onFinset_apply, hq, ↓reduceDIte, Algebra.smul_def]
      ext j
      simpa only [liftFun, Finsupp.onFinset_apply, j.1.isLt, ↓reduceDIte] using
        congr_arg (fun f : ι →₀ R ↦ f ⟨j.1.val, j.2⟩)
          (hφ_inj (show φ (liftFun a) = φ (liftFun b) by rw [hφ_lift, hφ_lift, hab]))
    · obtain ⟨f, hf⟩ := hφ_surj s
      refine ⟨∑ j : J, DirectSum.of (fun j : J ↦ ℛ (n - j.1.val)) j
        (decompose ℛ (f ⟨j.1.val, j.2⟩) (n - j.1.val)), Subtype.ext ?_⟩
      change (ψ _ : S) = s
      rw [map_sum, Submodule.coe_sum, show s = (decompose 𝒮 (φ f) n : S) by
        rw [hf, decompose_of_mem_same 𝒮 hs]]
      simp only [φ, Finsupp.linearCombination_apply, Finsupp.sum, decompose_sum,
        DirectSum.sum_apply, Submodule.coe_sum]
      have hterm (i : ι) : (decompose 𝒮 (f i • u i) n : S) =
          if i.1 < n + 1 then algebraMap R S (decompose ℛ (f i) (n - i.1) : R) * u i else 0 := by
        rw [Algebra.smul_def, coe_decompose_mul_of_right_mem 𝒮 n (hu_mem i)]
        by_cases h : i.1 < n + 1
        · simp [Nat.lt_succ_iff.mp h, h, hmap_dec]
        · simp [show ¬ i.1 ≤ n by omega, h]
      simp_rw [hterm]
      rw [← Finset.sum_filter (p := fun i : ι ↦ i.1 < n + 1),
        ← Finset.sum_subset (Finset.filter_subset
          (fun j : J ↦ (⟨j.1.val, j.2⟩ : ι) ∈ f.support) Finset.univ)]
      · refine Finset.sum_bij (fun j _ ↦ ⟨j.1.val, j.2⟩)
          (fun j hj ↦ Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hj).2, j.1.isLt⟩)
          (fun _ _ _ _ h ↦ hJ_inj h)
          (fun i hi ↦ let ⟨hs, hl⟩ := Finset.mem_filter.mp hi
            ⟨⟨⟨i.1, hl⟩, i.2⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs⟩, rfl⟩)
          (fun j _ ↦ hψ_of j _)
      · intro j _ hj
        have h0 : f ⟨j.1.val, j.2⟩ = 0 := Finsupp.notMem_support_iff.mp fun hmem ↦
          hj (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩)
        rw [hψ_of, h0, decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, map_zero,
          zero_mul]
  rw [← (LinearEquiv.ofBijective ψ hψ_bij).finrank_eq, Module.finrank_directSum]
  calc ∑ j : J, Module.finrank k (ℛ (n - j.1.val))
      = ∑ q : Fin (n + 1), ∑ _ : Fin (Module.finrank k (ℱ q.val)),
          Module.finrank k (ℛ (n - q.val)) := Fintype.sum_sigma _
    _ = ∑ q : Fin (n + 1), Module.finrank k (ℱ q.val) * Module.finrank k (ℛ (n - q.val)) := by
        simp [Finset.sum_const]
    _ = ∑ q ∈ Finset.range (n + 1), Module.finrank k (ℱ q) * Module.finrank k (ℛ (n - q)) :=
        Fin.sum_univ_eq_sum_range
          (fun q ↦ Module.finrank k (ℱ q) * Module.finrank k (ℛ (n - q))) (n + 1)
    _ = ∑ x ∈ Finset.range (n + 1),
          Module.finrank k (ℛ x) * Module.finrank k (ℱ (n - x)) := by
        rw [← Finset.sum_range_reflect
          (fun x ↦ Module.finrank k (ℛ x) * Module.finrank k (ℱ (n - x))) (n + 1)]
        refine Finset.sum_congr rfl fun q hq ↦ ?_
        have hqn : q ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hq)
        rw [show n + 1 - 1 - q = n - q by omega, Nat.sub_sub_self hqn, mul_comm]

end FlatGradedExtension

/-! ### Linear regular sequences, `h`-polynomials, and graded prime avoidance -/

section LinearRegularAndHPoly

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- Quotienting a locally finite `ℕ`-graded `k`-algebra by a linear weakly regular sequence
`xs ⊆ 𝒜 1` multiplies its Hilbert series by `(1 - X) ^ xs.length`. -/
theorem hilbertSeries_quotient_linear_isWeaklyRegular [∀ n, Module.Finite k (𝒜 n)]
    (xs : List A) (hlin : ∀ x ∈ xs, x ∈ 𝒜 1)
    (hreg : RingTheory.Sequence.IsWeaklyRegular A xs) :
    hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.ofList xs)) =
      hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ xs.length := by
  let fs : List (A × ℕ) := xs.map fun x ↦ (x, 1)
  have hfs_fst : fs.map Prod.fst = xs := by simp [fs, List.map_map, Function.comp_def]
  have hmk := TauCeti.GradedAlgebra.mk_finrank_quotientPiece_of_isWeaklyRegular (S := ℤ) 𝒜 fs
    (fun p hp ↦ let ⟨x, hx, hpx⟩ := List.mem_map.mp hp; hpx ▸ hlin x hx) (by rwa [hfs_fst])
  rw [hfs_fst, show (fs.map fun p ↦ (1 - PowerSeries.X ^ p.2 : PowerSeries ℤ)).prod =
    (1 - PowerSeries.X) ^ xs.length by simp [fs, List.map_map, Function.comp_def]] at hmk
  simpa only [hilbertSeries_def] using hmk

omit [GradedAlgebra 𝒜] in
/-- If every graded piece `𝒜 n` vanishes for `n > s`, then `hilbertSeries k 𝒜` is the coercion of
a polynomial `p : Polynomial ℤ` with `p.coeff n = finrank k (𝒜 n)` and `p.natDegree ≤ s`. -/
theorem exists_polynomial_hilbertSeries_of_eventually_bot {s : ℕ}
    (hvan : ∀ n > s, 𝒜 n = ⊥) :
    ∃ p : Polynomial ℤ,
      hilbertSeries k 𝒜 = (p : PowerSeries ℤ) ∧
      (∀ n, p.coeff n = (Module.finrank k (𝒜 n) : ℤ)) ∧
      p.natDegree ≤ s := by
  let p : Polynomial ℤ := ∑ n ∈ Finset.range (s + 1),
    Polynomial.monomial n (Module.finrank k (𝒜 n) : ℤ)
  have hp_coeff (n : ℕ) : p.coeff n = (Module.finrank k (𝒜 n) : ℤ) := by
    rw [show p.coeff n = ∑ m ∈ Finset.range (s + 1),
      (Polynomial.monomial m (Module.finrank k (𝒜 m) : ℤ)).coeff n by
      simp only [p, ← Polynomial.lcoeff_apply, map_sum]]
    simp only [Polynomial.coeff_monomial, Finsupp.single_apply]
    by_cases hn : n < s + 1
    · simp [hn]
    · rw [hvan n (by omega), finrank_bot, Nat.cast_zero]
      exact Finset.sum_eq_zero fun m hm ↦ by
        have := Finset.mem_range.mp hm; simp [show n ≠ m by omega]
  exact ⟨p, by ext n; rw [coeff_hilbertSeries, Polynomial.coeff_coe, hp_coeff], hp_coeff,
    Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn ↦ by
      rw [hp_coeff, hvan n hn, finrank_bot, Nat.cast_zero]⟩

/-- In a nontrivial connected `ℕ`-graded `k`-algebra, `p.coeff 0 = 1` whenever
`hilbertSeries k 𝒜 = (p : PowerSeries ℤ)`. -/
theorem hPoly_coeff_zero_eq_one [Nontrivial A] (hconn : ∀ a ∈ 𝒜 0, a ∈ (⊥ : Subalgebra k A))
    {p : Polynomial ℤ} (hp : hilbertSeries k 𝒜 = (p : PowerSeries ℤ)) :
    p.coeff 0 = 1 := by
  have h0 : p.coeff 0 = (Module.finrank k (𝒜 0) : ℤ) := by
    simpa [coeff_hilbertSeries] using (congr_arg (PowerSeries.coeff 0) hp).symm
  let f : k →ₗ[k] 𝒜 0 :=
    { toFun := fun c ↦ ⟨algebraMap k A c, by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
      map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
      map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) }
  have h1 : Module.finrank k (𝒜 0) = 1 := by
    rw [← (LinearEquiv.ofBijective f ⟨fun a b hab ↦
      (algebraMap k A).injective (congr_arg Subtype.val hab),
      fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn x hx)
        ⟨c, Subtype.ext hc⟩⟩).finrank_eq, Module.finrank_self]
  rw [h0, h1, Nat.cast_one]

/-- In a connected `ℕ`-graded `k`-algebra, multiplication by any element `u ∉ 𝒜₊` is injective on
`A`: if `u * z = 0`, then `z = 0`. -/
theorem eq_zero_of_mul_eq_zero_of_notMem_irrelevant
    (hconn : ∀ a ∈ 𝒜 0, a ∈ (⊥ : Subalgebra k A))
    {u z : A} (hu : u ∉ (irrelevant 𝒜).toIdeal) (huz : u * z = 0) : z = 0 := by
  classical
  have hu0 : (decompose 𝒜 u 0 : A) ≠ 0 := fun h0 ↦ hu ((mem_irrelevant_iff 𝒜 u).mpr h0)
  obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconn _ (decompose 𝒜 u 0).property)
  have hc0 : c ≠ 0 := fun hc0 ↦ hu0 (by rw [← hc, hc0, map_zero])
  have hvan : ∀ n : ℕ, (decompose 𝒜 z n : A) = 0 := fun n ↦ by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      have hdec := congr_arg (fun a : A ↦ (decompose 𝒜 a n : A)) huz
      rw [decompose_zero, DirectSum.zero_apply, ZeroMemClass.coe_zero, decompose_mul,
        coe_mul_apply_eq_sum_antidiagonal] at hdec
      rw [Finset.sum_eq_single (0, n) (fun ⟨a, b⟩ hab hne ↦ by
          rw [Finset.mem_antidiagonal] at hab
          have : a ≠ 0 := fun ha0 ↦ hne (Prod.ext ha0 (by omega))
          rw [ih b (by omega), mul_zero])
        fun hnot ↦ (hnot (Finset.mem_antidiagonal.mpr (zero_add n))).elim] at hdec
      rw [← hc, ← Algebra.smul_def] at hdec
      simpa [inv_smul_smul₀ hc0] using congr_arg (c⁻¹ • ·) hdec
  simpa using congr_arg (decompose 𝒜).symm
    (show decompose 𝒜 z = 0 by ext n : 1; exact Subtype.ext (hvan n))

/-- In a connected `ℕ`-graded `k`-algebra, an element `x : A` is `A`-regular if and only if its
image in `Localization.AtPrime 𝒜₊` is regular (assuming `A` is nontrivial so `𝒜₊` is prime). -/
theorem isSMulRegular_iff_localization_irrelevant [Nontrivial A]
    (hconn : ∀ a ∈ 𝒜 0, a ∈ (⊥ : Subalgebra k A)) (x : A) :
    have : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hconn
    IsSMulRegular A x ↔
      IsSMulRegular (Localization.AtPrime (irrelevant 𝒜).toIdeal)
        (algebraMap A (Localization.AtPrime (irrelevant 𝒜).toIdeal) x) := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hconn
  let Aₘ := Localization.AtPrime (irrelevant 𝒜).toIdeal
  refine ⟨fun hreg ↦ hreg.of_isLocalization Aₘ (irrelevant 𝒜).toIdeal.primeCompl,
    fun hreg a b hab ↦ ?_⟩
  have hab' : x * a = x * b := hab
  have hmap : algebraMap A Aₘ x * algebraMap A Aₘ (a - b) = 0 := by
    rw [← map_mul, mul_sub, sub_eq_zero.mpr hab', map_zero]
  have hloc0 : algebraMap A Aₘ (a - b) = 0 := hreg (by
    change algebraMap A Aₘ x * algebraMap A Aₘ (a - b) = algebraMap A Aₘ x * 0
    rw [mul_zero]; exact hmap)
  obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff
    (irrelevant 𝒜).toIdeal.primeCompl Aₘ _).mp hloc0
  exact sub_eq_zero.mp (eq_zero_of_mul_eq_zero_of_notMem_irrelevant 𝒜 hconn u.property hu)

/-- **Linear prime avoidance in a `k`-subspace over an infinite field.** Given finitely many ideals
of `A`, none containing a `k`-subspace `V ≤ A`, there exists `x ∈ V` avoiding all of them. -/
theorem exists_mem_notMem_of_finite_ideals [Infinite k] (V : Submodule k A)
    {S : Set (Ideal A)} (hS : S.Finite) (hne : ∀ p ∈ S, ¬ (V : Set A) ⊆ p) :
    ∃ x ∈ V, ∀ p ∈ S, x ∉ p := by
  have : Finite S := hS.to_subtype
  let q : S → Submodule k V := fun p ↦ (p.val.restrictScalars k).comap V.subtype
  obtain ⟨⟨x, hxV⟩, hx⟩ := Submodule.exists_forall_notMem_of_forall_ne_top q fun p htop ↦
    hne p.val p.property fun x hxV ↦ (by rw [htop]; trivial : (⟨x, hxV⟩ : V) ∈ q p)
  exact ⟨x, hxV, fun p hp hxp ↦ hx ⟨p, hp⟩ hxp⟩

private theorem isArtinianRing_of_ringKrullDim_localization_irrelevant_eq_zero
    [IsNoetherianRing A] [Nontrivial A] (hstd : IsStandardGraded k 𝒜)
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = 0) :
    IsArtinianRing A := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  let Aₘ := Localization.AtPrime (irrelevant 𝒜).toIdeal
  have : Ring.KrullDimLE 0 Aₘ := ringKrullDimZero_iff_ringKrullDim_eq_zero.mpr hdim
  have : IsArtinianRing Aₘ := IsNoetherianRing.isArtinianRing_of_krullDimLE_zero
  have hnil_elem : ∀ x ∈ (irrelevant 𝒜).toIdeal, IsNilpotent x := fun x hx ↦ by
    have hnil_loc : IsNilpotent (algebraMap A Aₘ x) := by
      rw [← mem_nilradical, nilradical_eq_sInf, Submodule.mem_sInf]
      intro p hp
      have hmax : Ideal.IsMaximal (p : Ideal Aₘ) :=
        Ring.krullDimLE_zero_iff.mp inferInstance (p : Ideal Aₘ) hp
      rw [IsLocalRing.eq_maximalIdeal hmax]
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₘ (irrelevant 𝒜).toIdeal x).mpr hx
    obtain ⟨n, hn⟩ := hnil_loc; rw [← map_pow] at hn
    obtain ⟨u, hu⟩ := (IsLocalization.map_eq_zero_iff
      (irrelevant 𝒜).toIdeal.primeCompl Aₘ _).mp hn
    exact ⟨n, eq_zero_of_mul_eq_zero_of_notMem_irrelevant 𝒜 hstd.1 u.property hu⟩
  have hle_rad : (irrelevant 𝒜).toIdeal ≤ (⊥ : Ideal A).radical := fun x hx ↦ hnil_elem x hx
  obtain ⟨N, hN⟩ := Ideal.exists_pow_le_of_le_radical_of_fg hle_rad (IsNoetherian.noetherian _)
  let f : k →+* 𝒜 0 :=
    { toFun := fun c ↦ ⟨algebraMap k A c, by
        simpa [Algebra.smul_def] using (𝒜 0).smul_mem c SetLike.GradedOne.one_mem⟩
      map_one' := Subtype.ext (map_one _), map_mul' := fun a b ↦ Subtype.ext (map_mul _ a b)
      map_zero' := Subtype.ext (map_zero _), map_add' := fun a b ↦ Subtype.ext (map_add _ a b) }
  have hArt0 : IsArtinianRing (𝒜 0) := (RingEquiv.ofBijective f
    ⟨fun a b hab ↦ (algebraMap k A).injective (congr_arg Subtype.val hab),
     fun ⟨x, hx⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hstd.1 x hx)
       ⟨c, Subtype.ext hc⟩⟩).isArtinianRing
  have hiff : IsArtinianRing A ↔
      IsNoetherianRing A ∧ IsArtinianRing (𝒜 0) ∧ ∃ M : ℕ, ∀ n ≥ M, 𝒜 n = ⊥ :=
    (GradedAlgebra.isArtinianRing_tfae 𝒜).out 1 2
  exact hiff.mpr ⟨‹IsNoetherianRing A›, hArt0, N,
    (hstd.irrelevant_pow_eq_bot_iff N).mp (le_bot_iff.mp hN)⟩

private theorem comap_irrelevant_quotientPiece {I : Ideal A} (hI : I.IsHomogeneous 𝒜)
    (hI_le : I ≤ (irrelevant 𝒜).toIdeal) :
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
    (irrelevant (TauCeti.GradedAlgebra.quotientPiece 𝒜 I)).toIdeal.comap (Ideal.Quotient.mk I) =
      (irrelevant 𝒜).toIdeal := by
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI
  ext a
  change Ideal.Quotient.mk I a ∈ irrelevant ℬ ↔ a ∈ irrelevant 𝒜
  rw [mem_irrelevant_iff, mem_irrelevant_iff]
  change (decompose ℬ (Ideal.Quotient.mk I a) 0 : A ⧸ I) = 0 ↔ (decompose 𝒜 a 0 : A) = 0
  have hmk : Ideal.Quotient.mk I (decompose 𝒜 a 0 : A) =
      (decompose ℬ (Ideal.Quotient.mk I a) 0 : A ⧸ I) :=
    map_directSumDecompose 𝒜 ℬ (GradedAlgHom.mk (Ideal.Quotient.mkₐ k I)
      fun hx ↦ TauCeti.GradedAlgebra.mk_mem_quotientPiece 𝒜 I hx)
  rw [← hmk, Ideal.Quotient.eq_zero_iff_mem]
  refine ⟨fun haI ↦ ?_, fun ha0 ↦ by rw [ha0]; exact I.zero_mem⟩
  have hmem : (decompose 𝒜 a 0 : A) ∈ irrelevant 𝒜 := hI_le haI
  rw [mem_irrelevant_iff] at hmem
  change (decompose 𝒜 (decompose 𝒜 a 0 : A) 0 : A) = 0 at hmem
  rwa [decompose_of_mem_same 𝒜 (decompose 𝒜 a 0).property] at hmem

/-- **Existence of a linear regular sequence with Artinian quotient.** Let `A = ⨁ 𝒜 n` be a
nontrivial Noetherian standard graded `k`-algebra over an infinite field `k` whose localization
`A_𝔪` at `𝔪 = 𝒜₊` is Cohen–Macaulay of Krull dimension `d`. Let `V ≤ 𝒜 1` be a `k`-subspace with
`𝔪 ≤ √(Ideal.span V)` (e.g. `V = 𝒜 1`). Then there exists a sequence `xs : List A` of length `d`
in `V` that is `A`-regular and has `IsArtinianRing (A ⧸ Ideal.ofList xs)`. -/
theorem IsStandardGraded.exists_linear_isWeaklyRegular_artinian_in_subspace
    [Infinite k] [IsNoetherianRing A] [Nontrivial A]
    (hstd : IsStandardGraded k 𝒜)
    (hCM : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      Module.IsCohenMacaulay (Localization.AtPrime (irrelevant 𝒜).toIdeal)
        (Localization.AtPrime (irrelevant 𝒜).toIdeal))
    {d : ℕ}
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = (d : WithBot ℕ∞))
    {V : Submodule k A} (hV_le : V ≤ 𝒜 1)
    (hV_rad : (irrelevant 𝒜).toIdeal ≤ (Ideal.span (V : Set A)).radical) :
    ∃ xs : List A, xs.length = d ∧ (∀ x ∈ xs, x ∈ V) ∧
      RingTheory.Sequence.IsWeaklyRegular A xs ∧
      IsArtinianRing (A ⧸ Ideal.ofList xs) := by
  induction d generalizing A with
  | zero =>
    have : IsArtinianRing A :=
      isArtinianRing_of_ringKrullDim_localization_irrelevant_eq_zero 𝒜 hstd (by simpa using hdim)
    exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim,
      RingTheory.Sequence.IsWeaklyRegular.nil A A, Ideal.Quotient.mk_surjective.isArtinianRing⟩
  | succ d ih =>
    have : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
    let m : Ideal A := (irrelevant 𝒜).toIdeal
    let Aₘ := Localization.AtPrime m
    have hne : ∀ p ∈ (Ideal.comap (algebraMap A Aₘ)) '' (associatedPrimes Aₘ Aₘ),
        ¬ (V : Set A) ⊆ p := by
      rintro _ ⟨q, hq_ass, rfl⟩ hV_sub
      have hq_ass' : IsAssociatedPrime q Aₘ := AssociatedPrimes.mem_iff.mp hq_ass
      have hm_le : m ≤ q.comap (algebraMap A Aₘ) := hV_rad.trans
        ((Ideal.radical_mono (Ideal.span_le.mpr hV_sub)).trans_eq (hq_ass'.isPrime.comap _).radical)
      have hq_eq : q = IsLocalRing.maximalIdeal Aₘ := le_antisymm
        (IsLocalRing.le_maximalIdeal hq_ass'.isPrime.ne_top)
        (by rwa [← IsLocalization.AtPrime.map_eq_maximalIdeal m Aₘ, Ideal.map_le_iff_le_comap])
      have hcm_dim := hCM.ringKrullDim_quotient_eq_supportDim hq_ass'
      rw [hq_eq, ringKrullDim_eq_zero_of_isField (Ideal.Quotient.field _).toIsField,
        Module.supportDim_self_eq_ringKrullDim, hdim] at hcm_dim
      have : (0 : ℕ) = d + 1 := by exact_mod_cast hcm_dim
      omega
    obtain ⟨x, hxV, hx_avoid⟩ :=
      exists_mem_notMem_of_finite_ideals V ((associatedPrimes.finite Aₘ Aₘ).image _) hne
    have hx1 : x ∈ 𝒜 1 := hV_le hxV
    have hx_m : x ∈ m := mem_irrelevant_of_mem 𝒜 one_pos hx1
    have hx_loc_m : algebraMap A Aₘ x ∈ IsLocalRing.maximalIdeal Aₘ :=
      (IsLocalization.AtPrime.to_map_mem_maximal_iff Aₘ m x).mpr hx_m
    have hx_loc_reg : IsSMulRegular Aₘ (algebraMap A Aₘ x) := by
      by_contra hnot
      have hmem : algebraMap A Aₘ x ∈ ⋃ q ∈ associatedPrimes Aₘ Aₘ, (q : Set Aₘ) := by
        rw [biUnion_associatedPrimes_eq_compl_regular Aₘ Aₘ]; exact hnot
      obtain ⟨q, hq_ass, hxq⟩ := Set.mem_iUnion₂.mp hmem
      exact hx_avoid (q.comap (algebraMap A Aₘ)) ⟨q, hq_ass, rfl⟩ hxq
    have hx_reg : IsSMulRegular A x :=
      (isSMulRegular_iff_localization_irrelevant 𝒜 hstd.1 x).mpr hx_loc_reg
    let I : Ideal A := Ideal.span {x}
    have hI_hom : I.IsHomogeneous 𝒜 := Ideal.isHomogeneous_span_singleton 𝒜 ⟨1, hx1⟩
    have hI_le_m : I ≤ m := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hx_m)
    let B := A ⧸ I
    let ℬ : ℕ → Submodule k B := TauCeti.GradedAlgebra.quotientPiece 𝒜 I
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 I hI_hom
    have hstdB : IsStandardGraded k ℬ := hstd.quotient hI_hom
    have : Nontrivial B := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
      (TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1).ne_top
        (top_unique (htop ▸ hI_le_m))
    have : IsNoetherianRing B :=
      isNoetherianRing_of_surjective A B (Ideal.Quotient.mk I) Ideal.Quotient.mk_surjective
    have : (irrelevant ℬ).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant ℬ hstdB.1
    have hcomap_m : (irrelevant ℬ).toIdeal.comap (Ideal.Quotient.mk I) = m :=
      comap_irrelevant_quotientPiece 𝒜 hI_hom hI_le_m
    have hmap_primeCompl :
        Algebra.algebraMapSubmonoid B m.primeCompl = (irrelevant ℬ).toIdeal.primeCompl := by
      ext y; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      constructor
      · rintro ⟨a', ha', ha_eq⟩ haB
        have ham : a ∈ m := by rw [← hcomap_m]; exact haB
        have hdiff : a' - a ∈ m := hI_le_m (Ideal.Quotient.eq.mp ha_eq)
        exact ha' (by simpa [sub_add_cancel] using m.add_mem hdiff ham)
      · intro hyB; refine ⟨a, fun ham ↦ hyB ?_, rfl⟩; rw [← hcomap_m] at ham; exact ham
    have : IsLocalization (irrelevant ℬ).toIdeal.primeCompl
        (Aₘ ⧸ I.map (algebraMap A Aₘ)) := by rw [← hmap_primeCompl]; exact inferInstance
    let eSpan : (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) ≃+*
        Localization.AtPrime (irrelevant ℬ).toIdeal :=
      (Ideal.quotientEquivAlgOfEq Aₘ (by simp [I, Ideal.map_span] :
        Ideal.span {algebraMap A Aₘ x} = I.map (algebraMap A Aₘ))).toRingEquiv.trans
        (IsLocalization.algEquiv (irrelevant ℬ).toIdeal.primeCompl
          (Aₘ ⧸ I.map (algebraMap A Aₘ))
          (Localization.AtPrime (irrelevant ℬ).toIdeal)).toRingEquiv
    have : IsLocalRing (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) := eSpan.symm.isLocalRing
    have hdimB : ringKrullDim (Localization.AtPrime (irrelevant ℬ).toIdeal) =
        (d : WithBot ℕ∞) := by
      rw [← ringKrullDim_eq_of_ringEquiv eSpan]
      have hstep := ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim hx_loc_reg hx_loc_m
      rw [hdim, Nat.cast_succ] at hstep; exact ENat.WithBot.add_one_cancel.mp hstep
    have hCMB : Module.IsCohenMacaulay (Localization.AtPrime (irrelevant ℬ).toIdeal)
        (Localization.AtPrime (irrelevant ℬ).toIdeal) := by
      rw [← eSpan.isCohenMacaulay_self_iff]
      let eQ : QuotSMulTop (algebraMap A Aₘ x) Aₘ ≃ₗ[Aₘ]
          (Aₘ ⧸ Ideal.span {algebraMap A Aₘ x}) :=
        Submodule.quotEquivOfEq _ _ (by
          rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
      exact (Module.isCohenMacaulay_iff_isCohenMacaulay_of_surjective
        Ideal.Quotient.mk_surjective).mp (eQ.isCohenMacaulay_iff.mp
          ((Module.isCohenMacaulay_quotSMulTop_iff hx_loc_reg hx_loc_m).mpr hCM))
    let V' : Submodule k B := V.map (Ideal.Quotient.mkₐ k I).toLinearMap
    have hV'_le : V' ≤ ℬ 1 := by
      change V.map (Ideal.Quotient.mkₐ k I).toLinearMap ≤
        TauCeti.GradedAlgebra.quotientPiece 𝒜 I 1
      rw [TauCeti.GradedAlgebra.quotientPiece_def]; exact Submodule.map_mono hV_le
    have hV'_rad : (irrelevant ℬ).toIdeal ≤ (Ideal.span (V' : Set B)).radical := by
      intro y hy; obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
      have ham : a ∈ m := by rw [← hcomap_m]; exact hy
      obtain ⟨n, han⟩ := hV_rad ham; refine ⟨n, ?_⟩
      have hmap_span : (Ideal.span (V : Set A)).map (Ideal.Quotient.mk I) =
          Ideal.span (V' : Set B) := by rw [Ideal.map_span]; congr 1
      rw [← map_pow, ← hmap_span]; exact Ideal.mem_map_of_mem _ han
    obtain ⟨ys, hys_len, hys_mem, hys_reg, hys_art⟩ := ih ℬ hstdB hCMB hdimB hV'_le hV'_rad
    have hex_lift : ∃ as : List A, as.length = ys.length ∧ (∀ a ∈ as, a ∈ V) ∧
        as.map (Ideal.Quotient.mk I) = ys := by
      clear hys_len hys_reg hys_art
      induction ys with
      | nil => exact ⟨[], rfl, fun _ h ↦ (List.not_mem_nil h).elim, rfl⟩
      | cons y ys ih_l =>
        obtain ⟨a, haV, ha_mk⟩ := hys_mem y List.mem_cons_self
        obtain ⟨as, has_len, has_V, has_mk⟩ :=
          ih_l fun z hz ↦ hys_mem z (List.mem_cons_of_mem y hz)
        exact ⟨a :: as, by simp [has_len], fun z hz ↦ by
          rcases List.mem_cons.mp hz with rfl | hz'
          · exact haV
          · exact has_V z hz', by rw [List.map_cons, has_mk]; exact congrArg (· :: ys) ha_mk⟩
    obtain ⟨as, has_len, has_V, has_mk⟩ := hex_lift
    refine ⟨x :: as, by simp [has_len, hys_len], fun z hz ↦ ?_, ?_, ?_⟩
    · rcases List.mem_cons.mp hz with rfl | hz'
      · exact hxV
      · exact has_V z hz'
    · rw [RingTheory.Sequence.isWeaklyRegular_cons_iff]; refine ⟨hx_reg, ?_⟩
      let eQuot : QuotSMulTop x A ≃ₗ[A] B := Submodule.quotEquivOfEq _ _ (by
        rw [← Submodule.ideal_span_singleton_smul, Ideal.smul_eq_mul, Ideal.mul_top])
      rw [← has_mk] at hys_reg
      exact (eQuot.isWeaklyRegular_congr as).mpr
        ((RingTheory.Sequence.isWeaklyRegular_map_algebraMap_iff (R := A) (S := B)
          (M := B) as).mp hys_reg)
    · let eD : (A ⧸ Ideal.ofList (x :: as)) ≃+* (B ⧸ Ideal.ofList ys) :=
        (Ideal.quotientEquivAlgOfEq A (by simp [I, Ideal.ofList_cons])).toRingEquiv.trans
          ((DoubleQuot.quotQuotEquivQuotSup I (Ideal.ofList as)).symm.trans
            (Ideal.quotientEquivAlgOfEq B (by rw [← has_mk, Ideal.map_ofList])).toRingEquiv)
      exact eD.symm.isArtinianRing

/-- **Existence of a linear regular system of parameters in `𝒜 1`.** Every nontrivial Noetherian
standard graded `k`-algebra over an infinite field whose localization at `𝒜₊` is Cohen–Macaulay
of dimension `d` admits a linear regular sequence `xs ⊆ 𝒜 1` of length `d` with Artinian
quotient. -/
theorem IsStandardGraded.exists_linear_isWeaklyRegular_artinian
    [Infinite k] [IsNoetherianRing A] [Nontrivial A]
    (hstd : IsStandardGraded k 𝒜)
    (hCM : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      Module.IsCohenMacaulay (Localization.AtPrime (irrelevant 𝒜).toIdeal)
        (Localization.AtPrime (irrelevant 𝒜).toIdeal))
    {d : ℕ}
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = (d : WithBot ℕ∞)) :
    ∃ xs : List A, xs.length = d ∧ (∀ x ∈ xs, x ∈ 𝒜 1) ∧
      RingTheory.Sequence.IsWeaklyRegular A xs ∧
      IsArtinianRing (A ⧸ Ideal.ofList xs) :=
  hstd.exists_linear_isWeaklyRegular_artinian_in_subspace 𝒜 hCM hdim le_rfl
    (by rw [← hstd.irrelevant_eq_span_grade_one]; exact Ideal.le_radical)

end LinearRegularAndHPoly

/-! ### Reduction numbers and `h`-polynomial degree -/

section ReductionNumberHPoly

variable {k A : Type*} [Field k] [CommRing A] [Algebra k A]
  (𝒜 : ℕ → Submodule k A) [GradedAlgebra 𝒜]

/-- **Reduction number of `𝒜₊` with respect to a linear reduction equals the `h`-polynomial
degree.** Let `A = ⨁ 𝒜 n` be a standard graded `k`-algebra and `xs ⊆ 𝒜 1` be a list of linear
forms whose quotient `A ⧸ (xs)` is Artinian with Hilbert series `(h : PowerSeries ℤ)`. Then
`Ideal.ofList xs` is a reduction of `(irrelevant 𝒜).toIdeal` on `A` and its reduction number
equals `h.natDegree`. -/
theorem IsStandardGraded.reductionNumberOn_ofList_eq_natDegree_hPoly
    (hstd : IsStandardGraded k 𝒜)
    {xs : List A} (hlin : ∀ x ∈ xs, x ∈ 𝒜 1)
    [IsArtinianRing (A ⧸ Ideal.ofList xs)]
    {h : Polynomial ℤ}
    (hh : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.ofList xs)) =
      (h : PowerSeries ℤ)) :
    (Ideal.ofList xs).IsReductionOn (irrelevant 𝒜).toIdeal A ∧
      (Ideal.ofList xs).reductionNumberOn (irrelevant 𝒜).toIdeal A = h.natDegree := by
  classical
  let J : Ideal A := Ideal.ofList xs
  let m : Ideal A := (irrelevant 𝒜).toIdeal
  have hJ_le : J ≤ m :=
    Ideal.span_le.mpr fun x hx ↦ mem_irrelevant_of_mem 𝒜 one_pos (hlin x hx)
  have hJ_hom : J.IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ⟨1, hlin x hx⟩
  let ℬ : ℕ → Submodule k (A ⧸ J) := TauCeti.GradedAlgebra.quotientPiece 𝒜 J
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 J hJ_hom
  have hstdB : IsStandardGraded k ℬ := hstd.quotient hJ_hom
  have hkey (n : ℕ) : J * m ^ n = m ^ (n + 1) ↔ ℬ (n + 1) = ⊥ := by
    constructor
    · intro heq; rw [TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff]; intro y hy
      have hym : y ∈ J * m ^ n := heq ▸ hstd.grade_le_irrelevant_pow (n + 1) hy
      exact Ideal.mul_le_right (I := m ^ n) (by rwa [mul_comm])
    · intro hbot
      refine le_antisymm (by rw [pow_succ']; exact Ideal.mul_mono_left hJ_le) ?_
      have hsub : ∀ r : ℕ, (𝒜 (n + 1 + r) : Set A) ⊆ (J * m ^ n : Ideal A) := fun r ↦ by
        induction r with
        | zero =>
          intro y hy
          have hyJ : y ∈ Ideal.span {x : A | x ∈ xs} :=
            (TauCeti.GradedAlgebra.quotientPiece_eq_bot_iff 𝒜 J).mp hbot y (by simpa using hy)
          obtain ⟨t, a, g, hga⟩ := Submodule.mem_span_set'.mp hyJ
          have hproj : y = (decompose 𝒜 (∑ idx, a idx • (g idx : A)) (n + 1) : A) := by
            rw [hga]; exact (decompose_of_mem_same 𝒜 (by simpa using hy)).symm
          rw [hproj, decompose_sum, DirectSum.sum_apply, Submodule.coe_sum]
          refine Ideal.sum_mem _ fun idx _ ↦ ?_
          rw [smul_eq_mul, coe_decompose_mul_of_right_mem 𝒜 (n + 1) (hlin _ (g idx).property)]
          simp only [show 1 ≤ n + 1 by omega, ↓reduceIte]
          have hmn : (decompose 𝒜 (a idx) (n + 1 - 1) : A) ∈ m ^ n :=
            hstd.grade_le_irrelevant_pow n (Nat.add_sub_cancel n 1 ▸ (decompose 𝒜
                (a idx) _).property)
          rw [mul_comm (J : Ideal A)]
          exact Ideal.mul_mem_mul hmn (Ideal.subset_span (g idx).property)
        | succ r ih_r =>
          intro y hy
          rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega, hstd.grade_succ_eq_mul] at hy
          exact Submodule.mul_induction_on hy
            (fun a _ b hb ↦ Ideal.mul_mem_left _ a (ih_r hb)) (fun _ _ hu hv ↦ add_mem hu hv)
      intro x hx; rw [← sum_support_decompose 𝒜 x]; refine Ideal.sum_mem _ fun i _ ↦ ?_
      by_cases hi : i < n + 1
      · rw [decompose_eq_zero_of_mem_irrelevant_pow hx i hi]; exact Ideal.zero_mem _
      · obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt hi)
        exact hsub r (hr ▸ (decompose 𝒜 x i).property)
  have hcoeff (i : ℕ) : h.coeff i = (Module.finrank k (ℬ i) : ℤ) := by
    simpa [coeff_hilbertSeries] using (congr_arg (PowerSeries.coeff i) hh).symm
  have hB_fin (i : ℕ) : Module.Finite k (ℬ i) := by
    have : Module.Finite (ℬ 0) (ℬ i) := GradedRing.moduleFinite_grade_of_isNoetherianRing ℬ i
    have : Module.Finite k (ℬ 0) := Module.Finite.of_surjective
      ({ toFun := fun c ↦ ⟨algebraMap k (A ⧸ J) c, by
          simpa [Algebra.smul_def] using (ℬ 0).smul_mem c SetLike.GradedOne.one_mem⟩
         map_add' := fun a b ↦ Subtype.ext (map_add _ a b)
         map_smul' := fun c a ↦ Subtype.ext (by simp [Algebra.smul_def]) } : k →ₗ[k] ℬ 0)
      fun ⟨z, hz⟩ ↦ let ⟨c, hc⟩ := Algebra.mem_bot.mp (hstdB.1 z hz); ⟨c, Subtype.ext hc⟩
    have : IsScalarTower k (ℬ 0) (ℬ i) := ⟨fun c r x ↦ Subtype.ext (by
      change ((c • r : ℬ 0) : A ⧸ J) * (x : A ⧸ J) = c • ((r : A ⧸ J) * (x : A ⧸ J))
      simp [Algebra.smul_def, mul_assoc])⟩
    exact Module.Finite.trans (ℬ 0) (ℬ i)
  have hvan_iff (n : ℕ) : ℬ (n + 1) = ⊥ ↔ h.natDegree ≤ n := by
    refine ⟨fun hbot ↦ Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun i hi ↦ ?_, fun hdeg ↦ ?_⟩
    · have hall : ∀ r : ℕ, ℬ (n + 1 + r) = ⊥ := fun r ↦ by
        induction r with
        | zero => simpa using hbot
        | succ r ih_r =>
          rw [show n + 1 + (r + 1) = (n + 1 + r) + 1 by omega, hstdB.grade_succ_eq_mul, ih_r,
            Submodule.mul_bot]
      obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt hi)
      rw [hcoeff, hall r, finrank_bot, Nat.cast_zero]
    · have h0 : h.coeff (n + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hcoeff (n + 1)] at h0
      exact Submodule.finrank_eq_zero.mp (by exact_mod_cast h0)
  have hred : J.IsReductionOn m A := (Ideal.isReductionOn_ring_iff _ _).mpr
    ⟨hJ_le, h.natDegree, (hkey h.natDegree).mpr ((hvan_iff h.natDegree).mpr le_rfl)⟩
  refine ⟨hred, le_antisymm ?_ ?_⟩
  · rw [hred.reductionNumberOn_le_iff]; simp only [Ideal.smul_eq_mul, Ideal.mul_top]
    exact (hkey h.natDegree).mpr ((hvan_iff h.natDegree).mpr le_rfl)
  · rw [hred.le_reductionNumberOn_iff]
    intro r hr heq; simp only [Ideal.smul_eq_mul, Ideal.mul_top] at heq
    have := (hvan_iff r).mp ((hkey r).mp heq); omega

/-- **Reduction number after localization at `𝒜₊` equals the `h`-polynomial degree.** Under the
hypotheses of `IsStandardGraded.reductionNumberOn_ofList_eq_natDegree_hPoly`, the localized ideal
`J A_𝔪` is a reduction of `𝔪 A_𝔪` on `A_𝔪` with reduction number `h.natDegree`. -/
theorem IsStandardGraded.reductionNumberOn_localization_ofList_eq_natDegree_hPoly
    [Nontrivial A] (hstd : IsStandardGraded k 𝒜)
    {xs : List A} (hlin : ∀ x ∈ xs, x ∈ 𝒜 1)
    [IsArtinianRing (A ⧸ Ideal.ofList xs)]
    {h : Polynomial ℤ}
    (hh : hilbertSeries k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.ofList xs)) =
      (h : PowerSeries ℤ)) :
    have : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
    let Aₘ := Localization.AtPrime (irrelevant 𝒜).toIdeal
    ((Ideal.ofList xs).map (algebraMap A Aₘ)).IsReductionOn
        (IsLocalRing.maximalIdeal Aₘ) Aₘ ∧
      ((Ideal.ofList xs).map (algebraMap A Aₘ)).reductionNumberOn
        (IsLocalRing.maximalIdeal Aₘ) Aₘ = h.natDegree := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  let m : Ideal A := (irrelevant 𝒜).toIdeal
  let J : Ideal A := Ideal.ofList xs
  let Aₘ := Localization.AtPrime m
  obtain ⟨hred, hnum⟩ := hstd.reductionNumberOn_ofList_eq_natDegree_hPoly 𝒜 hlin hh
  have hm_map : m.map (algebraMap A Aₘ) = IsLocalRing.maximalIdeal Aₘ :=
    IsLocalization.AtPrime.map_eq_maximalIdeal m Aₘ
  have hm_pow_hom : ∀ n : ℕ, (m ^ n).IsHomogeneous 𝒜 := fun n ↦ by
    induction n with
    | zero => rw [pow_zero, Ideal.one_eq_top]; intro _ _ _; trivial
    | succ n ih => rw [pow_succ]; exact ih.mul (irrelevant 𝒜).isHomogeneous
  have hloc_iff (n : ℕ) :
      J.map (algebraMap A Aₘ) * (IsLocalRing.maximalIdeal Aₘ) ^ n =
        (IsLocalRing.maximalIdeal Aₘ) ^ (n + 1) ↔ J * m ^ n = m ^ (n + 1) := by
    rw [← hm_map, ← Ideal.map_pow, ← Ideal.map_pow, ← Ideal.map_mul]
    refine ⟨fun hmap ↦ le_antisymm (by rw [pow_succ']; exact Ideal.mul_mono_left hred.le) ?_,
      fun heq ↦ by rw [heq]⟩
    intro x hx
    obtain ⟨u, hu_not_m, hux⟩ := (IsLocalization.algebraMap_mem_map_algebraMap_iff m.primeCompl
      Aₘ _ _).mp (hmap ▸ Ideal.mem_map_of_mem _ hx)
    have hK_hom : (J * m ^ n).IsHomogeneous 𝒜 :=
      (Ideal.homogeneous_span 𝒜 _ fun z hz ↦ ⟨1, hlin z hz⟩).mul (hm_pow_hom n)
    have hK_le : J * m ^ n ≤ m := (Ideal.mul_mono_left hred.le).trans
      (by rw [← pow_succ']; exact Ideal.pow_le_self (Nat.succ_ne_zero n))
    let 𝒞 := TauCeti.GradedAlgebra.quotientPiece 𝒜 (J * m ^ n)
    let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (J * m ^ n) hK_hom
    have hu_not : Ideal.Quotient.mk (J * m ^ n) u ∉ (irrelevant 𝒞).toIdeal := fun huC ↦
      hu_not_m ((SetLike.ext_iff.mp (comap_irrelevant_quotientPiece 𝒜 hK_hom hK_le) u).mp huC)
    exact Ideal.Quotient.eq_zero_iff_mem.mp (eq_zero_of_mul_eq_zero_of_notMem_irrelevant 𝒞
      (hstd.quotient hK_hom).1 hu_not
      (by rw [← map_mul]; exact Ideal.Quotient.eq_zero_iff_mem.mpr hux))
  have hspec : J * m ^ h.natDegree = m ^ (h.natDegree + 1) := by
    simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
      (hred.reductionNumberOn_le_iff h.natDegree).mp hnum.le
  have hred_loc : (J.map (algebraMap A Aₘ)).IsReductionOn (IsLocalRing.maximalIdeal Aₘ) Aₘ :=
    (Ideal.isReductionOn_ring_iff _ _).mpr
      ⟨hm_map ▸ Ideal.map_mono hred.le, h.natDegree, (hloc_iff h.natDegree).mpr hspec⟩
  refine ⟨hred_loc, le_antisymm ?_ ?_⟩
  · rw [hred_loc.reductionNumberOn_le_iff]; simpa only [Ideal.smul_eq_mul, Ideal.mul_top] using
      (hloc_iff h.natDegree).mpr hspec
  · rw [hred_loc.le_reductionNumberOn_iff]; intro r hr heq
    simp only [Ideal.smul_eq_mul, Ideal.mul_top] at heq
    have := (hred.reductionNumberOn_le_iff r).mpr
      (by simp only [Ideal.smul_eq_mul, Ideal.mul_top]; exact (hloc_iff r).mp heq)
    omega

/-- **Reduction number of a standard graded Cohen–Macaulay algebra equals the `h`-polynomial
degree.** Let `A = ⨁ 𝒜 n` be a nontrivial Noetherian standard graded `k`-algebra over an
infinite field whose localization `A_𝔪` at `𝔪 = 𝒜₊` is Cohen–Macaulay of Krull dimension `d`.
Then there exists `h : Polynomial ℤ` with `hilbertSeries k 𝒜 * (1 - X) ^ d = h`, `h.coeff 0 = 1`,
and nonnegative coefficients, together with a linear regular sequence `xs ⊆ 𝒜 1` of length `d`
whose generated ideal `J = (xs)` is a reduction of `𝔪` on `A` (and `J A_𝔪` is a reduction of
`𝔪 A_𝔪` on `A_𝔪`) with reduction number equal to `h.natDegree`. -/
theorem IsStandardGraded.exists_hPoly_and_reductionNumberOn_eq_natDegree
    [Infinite k] [IsNoetherianRing A] [Nontrivial A]
    (hstd : IsStandardGraded k 𝒜)
    [∀ n, Module.Finite k (𝒜 n)]
    (hCM : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      Module.IsCohenMacaulay (Localization.AtPrime (irrelevant 𝒜).toIdeal)
        (Localization.AtPrime (irrelevant 𝒜).toIdeal))
    {d : ℕ}
    (hdim : have : (irrelevant 𝒜).toIdeal.IsMaximal :=
        TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
      ringKrullDim (Localization.AtPrime (irrelevant 𝒜).toIdeal) = (d : WithBot ℕ∞)) :
    have : (irrelevant 𝒜).toIdeal.IsMaximal :=
      TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
    let Aₘ := Localization.AtPrime (irrelevant 𝒜).toIdeal
    ∃ h : Polynomial ℤ,
      hilbertSeries k 𝒜 * (1 - PowerSeries.X) ^ d = (h : PowerSeries ℤ) ∧
      h.coeff 0 = 1 ∧ (∀ n, 0 ≤ h.coeff n) ∧
      ∃ xs : List A, xs.length = d ∧ (∀ x ∈ xs, x ∈ 𝒜 1) ∧
        RingTheory.Sequence.IsWeaklyRegular A xs ∧
        (Ideal.ofList xs).IsReductionOn (irrelevant 𝒜).toIdeal A ∧
        (Ideal.ofList xs).reductionNumberOn (irrelevant 𝒜).toIdeal A = h.natDegree ∧
        ((Ideal.ofList xs).map (algebraMap A Aₘ)).IsReductionOn
          (IsLocalRing.maximalIdeal Aₘ) Aₘ ∧
        ((Ideal.ofList xs).map (algebraMap A Aₘ)).reductionNumberOn
          (IsLocalRing.maximalIdeal Aₘ) Aₘ = h.natDegree := by
  have : (irrelevant 𝒜).toIdeal.IsMaximal :=
    TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1
  obtain ⟨xs, hlen, hlin, hreg, hArt⟩ :=
    hstd.exists_linear_isWeaklyRegular_artinian 𝒜 hCM hdim
  have hJ_hom : (Ideal.ofList xs).IsHomogeneous 𝒜 :=
    Ideal.homogeneous_span 𝒜 _ fun x hx ↦ ⟨1, hlin x hx⟩
  let ℬ := TauCeti.GradedAlgebra.quotientPiece 𝒜 (Ideal.ofList xs)
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒜 (Ideal.ofList xs) hJ_hom
  have : Nontrivial (A ⧸ Ideal.ofList xs) := Ideal.Quotient.nontrivial_iff.mpr fun htop ↦
    (TauCeti.GradedAlgebra.isMaximal_toIdeal_irrelevant 𝒜 hstd.1).ne_top (top_unique (htop ▸
      Ideal.span_le.mpr fun x hx ↦ mem_irrelevant_of_mem 𝒜 one_pos (hlin x hx)))
  obtain ⟨_, _, N, hN⟩ := ((GradedAlgebra.isArtinianRing_tfae ℬ).out 1 2).mp hArt
  obtain ⟨h, hh, hcoeff, _⟩ := exists_polynomial_hilbertSeries_of_eventually_bot ℬ
    (s := N) (fun n hn ↦ hN n (Nat.le_of_lt hn))
  obtain ⟨hred, hnum⟩ := hstd.reductionNumberOn_ofList_eq_natDegree_hPoly 𝒜 hlin hh
  obtain ⟨hred_loc, hnum_loc⟩ :=
    hstd.reductionNumberOn_localization_ofList_eq_natDegree_hPoly 𝒜 hlin hh
  exact ⟨h,
    by rw [← hlen, ← hilbertSeries_quotient_linear_isWeaklyRegular 𝒜 xs hlin hreg, hh],
    hPoly_coeff_zero_eq_one ℬ (hstd.quotient hJ_hom).1 hh,
    fun n ↦ hcoeff n ▸ Nat.cast_nonneg _,
    xs, hlen, hlin, hreg, hred, hnum, hred_loc, hnum_loc⟩

/-- **Monotonicity of `h`-polynomial degrees along degree-preserving flat extensions.** Let
`R = ⨁ ℛ n` and `S = ⨁ 𝒮 n` be locally finite `ℕ`-graded `k`-algebras with `ℛ 0 ⊆ k · 1` and
`𝒮 0 ⊆ k · 1`, where `S` is a degree-preserving flat `R`-algebra with Artinian nontrivial fiber
`F = S ⧸ ℛ₊ S`. If `H_R(t) (1 - t)^d = h_R(t)` and `H_S(t) (1 - t)^d = h_S(t)` with `h_R ≠ 0`,
then `h_R.natDegree ≤ h_S.natDegree`. -/
theorem hPoly_natDegree_le_of_flat_graded
    {R S : Type*} [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
    [Algebra R S] [IsScalarTower k R S]
    (ℛ : ℕ → Submodule k R) (𝒮 : ℕ → Submodule k S)
    [GradedAlgebra ℛ] [GradedAlgebra 𝒮]
    [∀ n, Module.Finite k (ℛ n)] [∀ n, Module.Finite k (𝒮 n)]
    [Module.Flat R S]
    (hconnR : ∀ r ∈ ℛ 0, r ∈ (⊥ : Subalgebra k R))
    (hconnS : ∀ s ∈ 𝒮 0, s ∈ (⊥ : Subalgebra k S))
    (hgr : ∀ n, ∀ r ∈ ℛ n, algebraMap R S r ∈ 𝒮 n)
    (hArtF : IsArtinianRing (S ⧸ (irrelevant ℛ).toIdeal.map (algebraMap R S)))
    [Nontrivial (S ⧸ (irrelevant ℛ).toIdeal.map (algebraMap R S))]
    {d : ℕ} {hR hS : Polynomial ℤ} (hhR_ne : hR ≠ 0)
    (hhR : hilbertSeries k ℛ * (1 - PowerSeries.X) ^ d = (hR : PowerSeries ℤ))
    (hhS : hilbertSeries k 𝒮 * (1 - PowerSeries.X) ^ d = (hS : PowerSeries ℤ)) :
    hR.natDegree ≤ hS.natDegree := by
  let mRS : Ideal S := (irrelevant ℛ).toIdeal.map (algebraMap R S)
  let ℱ := TauCeti.GradedAlgebra.quotientPiece 𝒮 mRS
  have hmRS_hom : mRS.IsHomogeneous 𝒮 :=
    isHomogeneous_map_of_graded ℛ 𝒮 hgr (irrelevant ℛ).isHomogeneous
  let := TauCeti.GradedAlgebra.gradedAlgebraQuotientPiece 𝒮 mRS hmRS_hom
  have hconnF : ∀ z ∈ ℱ 0, z ∈ (⊥ : Subalgebra k (S ⧸ mRS)) := fun z hz ↦ by
    obtain ⟨s, hs, rfl⟩ := (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒮 mRS).mp hz
    obtain ⟨c, hc⟩ := Algebra.mem_bot.mp (hconnS s hs)
    exact Algebra.mem_bot.mpr ⟨c, by rw [← Ideal.Quotient.mkₐ_eq_mk k mRS, ← hc, AlgHom.commutes]⟩
  obtain ⟨_, _, N, hN⟩ := ((GradedAlgebra.isArtinianRing_tfae ℱ).out 1 2).mp hArtF
  obtain ⟨hF, hhF, _, _⟩ := exists_polynomial_hilbertSeries_of_eventually_bot ℱ
    (s := N) (fun n hn ↦ hN n (Nat.le_of_lt hn))
  have hhF0 : hF.coeff 0 = 1 := hPoly_coeff_zero_eq_one ℱ hconnF hhF
  have hhF_ne : hF ≠ 0 := fun h0 ↦ zero_ne_one (by rwa [h0, Polynomial.coeff_zero] at hhF0)
  have hmul : hS = hR * hF := by
    have hps : (hS : PowerSeries ℤ) = ((hR * hF : Polynomial ℤ) : PowerSeries ℤ) := by
      rw [Polynomial.coe_mul, ← hhS, ← hhR, ← hhF,
        hilbertSeries_eq_mul_of_flat ℛ 𝒮 hconnR hgr]; ring
    ext n; simpa only [Polynomial.coeff_coe] using congr_arg (PowerSeries.coeff n) hps
  rw [hmul, Polynomial.natDegree_mul hhR_ne hhF_ne]; exact Nat.le_add_right _ _

end ReductionNumberHPoly

/-! ### Concrete `[Nontrivial]` witnesses -/

section Witnesses

/-- `MvPolynomial (Fin 1) ℚ` with standard total-degree grading is standard graded over `ℚ`. -/
theorem isStandardGraded_mvPolynomial_fin_one :
    let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
    IsStandardGraded ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) := by
  let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
  refine ⟨fun p hp ↦ ?_, _root_.eq_top_iff.mpr fun p _ ↦ ?_⟩
  · rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    refine Algebra.mem_bot.mpr ⟨p.coeff 0, ?_⟩; ext d
    by_cases hd : d = 0
    · subst hd; simp [MvPolynomial.algebraMap_eq]
    · have h0 : p.coeff d = 0 := by
        by_contra hne
        have hwt : d 0 = 0 := by simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp hne
        exact hd (Finsupp.ext fun j ↦ by fin_cases j; exact hwt)
      rw [h0, MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, ite_eq_right hd]
  · induction p using MvPolynomial.induction_on with
    | C a => rw [← MvPolynomial.algebraMap_eq]; exact Subalgebra.algebraMap_mem _ a
    | add p q hp hq => exact add_mem (hp trivial) (hq trivial)
    | mul_X p i hp =>
      exact mul_mem (hp trivial) (Algebra.subset_adjoin
        ((MvPolynomial.mem_homogeneousSubmodule 1 _).mpr (MvPolynomial.isHomogeneous_X ℚ i)))

/-- The Hilbert series of `ℚ[X₀]` (graded by total degree) satisfies
`hilbertSeries ℚ (homogeneousSubmodule (Fin 1) ℚ) * (1 - X) = 1`. -/
theorem hilbertSeries_mvPolynomial_fin_one_mul_one_sub_X :
    hilbertSeries ℚ (MvPolynomial.homogeneousSubmodule (Fin 1) ℚ) *
      (1 - PowerSeries.X) = 1 := by
  let 𝒜 := MvPolynomial.homogeneousSubmodule (Fin 1) ℚ
  let := MvPolynomial.gradedAlgebra (σ := Fin 1) (R := ℚ)
  have hfin (n : ℕ) : Module.finrank ℚ (𝒜 n) = 1 := by
    let f : ℚ →ₗ[ℚ] 𝒜 n :=
      { toFun := fun c ↦ ⟨MvPolynomial.C c * (MvPolynomial.X (0 : Fin 1)) ^ n, by
          rw [MvPolynomial.mem_homogeneousSubmodule]
          simpa using (MvPolynomial.isHomogeneous_C (Fin 1) c).mul
            (by simpa using (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 1)).pow n)⟩
        map_add' := fun a b ↦ Subtype.ext (by simp [map_add, add_mul])
        map_smul' := fun c a ↦ Subtype.ext (by
          simp [Algebra.smul_def, MvPolynomial.algebraMap_eq, mul_assoc]) }
    let e := LinearEquiv.ofBijective f
      ⟨fun a b hab ↦ by
        simpa [f, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow] using congr_arg
          (fun x : 𝒜 n ↦ (x : MvPolynomial (Fin 1) ℚ).coeff (Finsupp.single 0 n)) hab,
       fun ⟨p, hp⟩ ↦ by
        rw [MvPolynomial.mem_homogeneousSubmodule] at hp
        refine ⟨p.coeff (Finsupp.single 0 n), Subtype.ext ?_⟩; ext d
        by_cases hd : d = Finsupp.single 0 n
        · subst hd; simp [f, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow]
        · have hp0 : p.coeff d = 0 := by
            by_contra hne0
            have hwt : d 0 = n := by
              simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hp hne0
            exact hd (Finsupp.ext fun j ↦ by fin_cases j; simpa using hwt)
          simp [f, hp0, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_X_pow, hd]⟩
    rw [← e.finrank_eq, Module.finrank_self]
  ext n
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun p q ↦ PowerSeries.coeff p (hilbertSeries ℚ 𝒜) * PowerSeries.coeff q (1 - PowerSeries.X))]
  cases n with
  | zero => simp [coeff_hilbertSeries, hfin]
  | succ n =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ]
    have hrest : ∑ x ∈ Finset.range n,
        PowerSeries.coeff x (hilbertSeries ℚ 𝒜) *
          PowerSeries.coeff (n + 1 - x) (1 - PowerSeries.X) = 0 :=
      Finset.sum_eq_zero fun x hx ↦ by
        have hxlt : x < n := Finset.mem_range.mp hx
        rw [map_sub, PowerSeries.coeff_one, ite_eq_right (by omega),
          PowerSeries.coeff_X, ite_eq_right (by omega), sub_self, mul_zero]
    rw [hrest, zero_add, show n + 1 - n = 1 by omega, show n + 1 - (n + 1) = 0 by omega]
    simp [coeff_hilbertSeries, hfin]

/-- Counterexample witnessing `¬ IsStandardGraded`: `ℚ[X]` weighted with `deg X = 2` has trivial
degree-`1` piece, hence is not generated in degree `1`. -/
theorem not_isStandardGraded_mvPolynomial_weight_two :
    IsStandardGraded ℚ
      (MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (2 : ℕ))) → False := by
  let 𝒜 := MvPolynomial.weightedHomogeneousSubmodule ℚ (fun _ : Fin 1 ↦ (2 : ℕ))
  let := MvPolynomial.weightedGradedAlgebra ℚ (fun _ : Fin 1 ↦ (2 : ℕ))
  intro hstd
  have h1 : 𝒜 1 = ⊥ := by
    rw [Submodule.eq_bot_iff]; intro p hp
    rw [MvPolynomial.mem_weightedHomogeneousSubmodule] at hp
    ext d; rw [AddMonoidAlgebra.coeff_zero]; by_contra hne
    have hwt := hp hne; simp [Finsupp.weight_apply, Finsupp.sum_fintype] at hwt
  have hX : (MvPolynomial.X (0 : Fin 1) : MvPolynomial (Fin 1) ℚ) ∈
      Algebra.adjoin ℚ (𝒜 1 : Set (MvPolynomial (Fin 1) ℚ)) := by rw [hstd.2]; trivial
  have hbot : Algebra.adjoin ℚ ((⊥ : Submodule ℚ (MvPolynomial (Fin 1) ℚ)) :
      Set (MvPolynomial (Fin 1) ℚ)) = ⊥ :=
    le_antisymm (Algebra.adjoin_le fun x hx ↦ by
      rw [SetLike.mem_coe, Submodule.mem_bot] at hx; rw [hx]; exact zero_mem _) bot_le
  rw [h1, hbot, Algebra.mem_bot] at hX; obtain ⟨c, hc⟩ := hX
  have hcoeff := congr_arg (fun q : MvPolynomial (Fin 1) ℚ ↦ q.coeff (Finsupp.single 0 1)) hc
  simp only [MvPolynomial.algebraMap_eq, MvPolynomial.coeff_C, MvPolynomial.coeff_X] at hcoeff
  simp at hcoeff

end Witnesses

end GradedAlgebra
