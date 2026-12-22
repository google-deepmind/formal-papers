module

public import PaperLib.Algebra.DifferentialGraded.SemifreeDifferential
public import PaperLib.Algebra.DifferentialGraded.Subalgebra.Basic

/-!
# Good Cochain Truncations and Separation Witnesses for Differential Graded Subalgebras

This module develops the good (smart) nonpositive cochain truncation `τ_{≤ 0} A` of an internally
`ℤ`-graded differential graded `R`-algebra (`TauCeti.IsDGAlgebra`) together with nontrivial
separation witnesses for differential graded subalgebras over any nontrivial commutative ring `R`:

- **Good nonpositive cochain truncation (`TauCeti.IsDGAlgebra.goodTruncation`)**: the smart
  truncation `τ_{≤ 0} A = {x ∈ A | d(π_0(x)) = 0 ∧ ∀ p > 0, π_p(x) = 0}`, its
  `TauCeti.IsDGSubalgebra` structure, its homogeneous pieces in negative, zero, and positive
  degrees, its canonical inclusion `TauCeti.IsDGAlgebra.goodTruncationIncl`, unconditional
  injectivity on cohomology, degreewise cohomology surjectivity in degrees `p ≤ 0`, cohomology
  vanishing in positive degrees, and the exact quasi-isomorphism criteria
  `TauCeti.IsDGAlgebra.isQuasiIso_goodTruncationIncl_iff` and
  `TauCeti.IsDGAlgebra.isQuasiIso_goodTruncationIncl_iff_mem_range`.
- **Nontrivial separation witnesses**: over any `[CommRing R] [Nontrivial R]`, existence of a
  homogeneous subalgebra of a nontrivial differential graded algebra failing `IsDGSubalgebra`, and
  existence of a proper (`⊥ < S ∧ S < ⊤`) nontrivial differential graded subalgebra whose canonical
  inclusion is a quasi-isomorphism.

## Main declarations

- `TauCeti.IsDGAlgebra.goodTruncation`, `TauCeti.IsDGAlgebra.mem_goodTruncation_iff`,
  `TauCeti.IsDGAlgebra.isDGSubalgebra_goodTruncation`, `TauCeti.IsDGAlgebra.goodTruncationIncl`:
  good nonpositive cochain truncation `τ_{≤ 0} A` and its canonical DG subalgebra inclusion.
- `TauCeti.IsDGAlgebra.map_val_grading_goodTruncation_of_neg`,
  `TauCeti.IsDGAlgebra.map_val_grading_goodTruncation_zero`,
  `TauCeti.IsDGAlgebra.grading_goodTruncation_eq_bot_of_pos`: degreewise homogeneous pieces of
  `τ_{≤ 0} A`.
- `TauCeti.IsDGAlgebra.cohomologyGrading_goodTruncation_eq_bot_of_pos`,
  `TauCeti.IsDGAlgebra.cohomologyMap_goodTruncationIncl_injective`,
  `TauCeti.IsDGAlgebra.cohomologyGrading_le_map_goodTruncationIncl_of_nonpos`,
  `TauCeti.IsDGAlgebra.isQuasiIso_goodTruncationIncl_iff`,
  `TauCeti.IsDGAlgebra.isQuasiIso_goodTruncationIncl_iff_mem_range`: cohomological behavior and
  sharp quasi-isomorphism criteria for `τ_{≤ 0} A ↪ A`.
- `TauCeti.exists_homogeneous_not_isDGSubalgebra`,
  `TauCeti.exists_proper_nontrivial_isDGSubalgebra_isQuasiIso`: nontrivial separation witnesses over
  any nontrivial commutative ring `R`.

## References

* Michael Wemyss, *The taming of 3-fold flops*, arXiv:2610.31079 (2026) (source licensed under
  CC BY 4.0).
-/

@[expose] public section

open scoped DirectSum
open PaperLib.Algebra.DifferentialGraded

namespace TauCeti

universe uR uA

/-! ### Good cochain truncation in nonpositive degrees -/

section GoodTruncation

variable {R : Type uR} {A : Type uA} [CommRing R] [Ring A] [Algebra R A]
  {𝒜 : ℤ → Submodule R A} [GradedAlgebra 𝒜] {d : A →ₗ[R] A}

namespace IsDGAlgebra

/-- The **good (smart) nonpositive cochain truncation** `τ_{≤ 0} A` of a differential graded
`R`-algebra `(A, 𝒜, d)`: the `R`-subalgebra of elements `x ∈ A` whose positive-degree projections
vanish and whose degree-zero projection is a cycle (`d (GradedRing.proj 𝒜 0 x) = 0`). -/
def goodTruncation (hA : IsDGAlgebra 𝒜 d) : Subalgebra R A where
  carrier := {x : A | d (GradedRing.proj 𝒜 0 x) = 0 ∧ ∀ p : ℤ, 0 < p → GradedRing.proj 𝒜 p x = 0}
  zero_mem' := by simp
  add_mem' hx hy :=
    ⟨by rw [map_add, map_add, hx.1, hy.1, add_zero],
      fun p hp ↦ by rw [map_add, hx.2 p hp, hy.2 p hp, add_zero]⟩
  one_mem' :=
    ⟨by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 (SetLike.one_mem_graded 𝒜)]
      exact hA.map_one_eq_zero,
      fun p hp ↦ by
        rw [GradedRing.proj_apply,
          DirectSum.decompose_of_mem_ne 𝒜 (SetLike.one_mem_graded 𝒜) (by omega)]⟩
  algebraMap_mem' r := by
    have hr0 : algebraMap R A r ∈ 𝒜 0 := SetLike.algebraMap_mem_graded 𝒜 r
    exact ⟨by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hr0]
      exact hA.map_algebraMap r,
      fun p hp ↦ by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hr0 (by omega)]⟩
  mul_mem' {x y} hx hy := by
    classical
    let S0 : AddSubmonoid A :=
      { carrier := {z : A | d (GradedRing.proj 𝒜 0 z) = 0 ∧
          ∀ p : ℤ, 0 < p → GradedRing.proj 𝒜 p z = 0}
        zero_mem' := by simp
        add_mem' := fun {a b} ha hb ↦
          ⟨by rw [map_add, map_add, ha.1, hb.1, add_zero],
            fun p hp ↦ by rw [map_add, ha.2 p hp, hb.2 p hp, add_zero]⟩ }
    change x * y ∈ S0
    rw [← DirectSum.sum_support_decompose 𝒜 x, Finset.sum_mul]
    refine sum_mem fun i _ ↦ ?_
    rw [← DirectSum.sum_support_decompose 𝒜 y, Finset.mul_sum]
    refine sum_mem fun j _ ↦ ?_
    let u : A := (DirectSum.decompose 𝒜 x i : A)
    let v : A := (DirectSum.decompose 𝒜 y j : A)
    have hu : u ∈ 𝒜 i := (DirectSum.decompose 𝒜 x i).property
    have hv : v ∈ 𝒜 j := (DirectSum.decompose 𝒜 y j).property
    rcases lt_or_ge 0 i with hi | hi
    · have hu0 : u = 0 := by
        simpa [u, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hu] using hx.2 i hi
      change u * v ∈ S0
      rw [hu0, zero_mul]
      exact zero_mem S0
    · rcases lt_or_ge 0 j with hj | hj
      · have hv0 : v = 0 := by
          simpa [v, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hv] using hy.2 j hj
        change u * v ∈ S0
        rw [hv0, mul_zero]
        exact zero_mem S0
      · have huv : u * v ∈ 𝒜 (i + j) := SetLike.GradedMul.mul_mem hu hv
        rcases lt_or_eq_of_le (add_nonpos hi hj) with hij | hij
        · exact ⟨by rw [GradedRing.proj_apply,
            DirectSum.decompose_of_mem_ne 𝒜 huv (by omega), map_zero],
            fun p hp ↦ by rw [GradedRing.proj_apply,
              DirectSum.decompose_of_mem_ne 𝒜 huv (by omega)]⟩
        · obtain rfl : i = 0 := by omega
          obtain rfl : j = 0 := by omega
          have huv0 : u * v ∈ 𝒜 0 := by simpa using huv
          have hdu : d u = 0 := by simpa [u, GradedRing.proj_apply] using hx.1
          have hdv : d v = 0 := by simpa [v, GradedRing.proj_apply] using hy.1
          exact ⟨by rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 huv0]
                    exact hA.toIsNonUnitalDGAlgebra.map_mul_eq_zero_of_map_eq_zero hdu hdv,
            fun p hp ↦ by rw [GradedRing.proj_apply,
              DirectSum.decompose_of_mem_ne 𝒜 huv0 (by omega)]⟩

/-- Carrier equation for `IsDGAlgebra.goodTruncation`. -/
theorem goodTruncation_def (hA : IsDGAlgebra 𝒜 d) :
    (hA.goodTruncation : Set A) =
      {x : A | d (GradedRing.proj 𝒜 0 x) = 0 ∧ ∀ p : ℤ, 0 < p → GradedRing.proj 𝒜 p x = 0} :=
  rfl

/-- An element `x : A` belongs to `τ_{≤ 0} A` if and only if its degree-`0` projection is a cycle
and all of its strictly positive homogeneous projections vanish. -/
@[simp, grind =]
theorem mem_goodTruncation_iff (hA : IsDGAlgebra 𝒜 d) {x : A} :
    x ∈ hA.goodTruncation ↔
      d (GradedRing.proj 𝒜 0 x) = 0 ∧ ∀ p : ℤ, 0 < p → GradedRing.proj 𝒜 p x = 0 := Iff.rfl

/-- The good nonpositive cochain truncation `τ_{≤ 0} A` is a differential graded subalgebra of
`(A, 𝒜, d)`. -/
theorem isDGSubalgebra_goodTruncation (hA : IsDGAlgebra 𝒜 d) :
    IsDGSubalgebra 𝒜 d hA.goodTruncation where
  isHomogeneous q x hx := by
    rw [mem_goodTruncation_iff] at hx ⊢
    have hxq : (DirectSum.decompose 𝒜 x q : A) ∈ 𝒜 q := (DirectSum.decompose 𝒜 x q).property
    refine ⟨?_, fun p hp ↦ ?_⟩
    · rcases eq_or_ne q 0 with rfl | hq0
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxq]
        exact hx.1
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hxq hq0, map_zero]
    · rcases eq_or_ne q p with rfl | hqp
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hxq]
        exact hx.2 q hp
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 hxq hqp]
  map_mem x hx := by
    rw [mem_goodTruncation_iff] at hx ⊢
    refine ⟨?_, fun p hp ↦ ?_⟩
    · have h0 : (DirectSum.decompose 𝒜 (d x) 0 : A) = d (DirectSum.decompose 𝒜 x (-1) : A) := by
        simpa using (hA.toIsNonUnitalDGAlgebra.map_decompose (-1) x).symm
      rw [GradedRing.proj_apply, h0, hA.sq_zero]
    · have hp1 : (DirectSum.decompose 𝒜 (d x) p : A) =
          d (DirectSum.decompose 𝒜 x (p - 1) : A) := by
        have hdec := (hA.toIsNonUnitalDGAlgebra.map_decompose (p - 1) x).symm
        rwa [sub_add_cancel] at hdec
      rw [GradedRing.proj_apply, hp1]
      rcases eq_or_lt_of_le (show (0 : ℤ) ≤ p - 1 by omega) with hp0 | hp0
      · rw [← hp0]; exact hx.1
      · have hzero : (DirectSum.decompose 𝒜 x (p - 1) : A) = 0 := by
          simpa [GradedRing.proj_apply] using hx.2 (p - 1) hp0
        rw [hzero, map_zero]

/-- Inherited `ℤ`-grading on the good nonpositive cochain truncation `τ_{≤ 0} A`. -/
noncomputable instance instGradedAlgebraGoodTruncation (hA : IsDGAlgebra 𝒜 d) :
    GradedAlgebra (hA.goodTruncation.grading 𝒜) :=
  Subalgebra.gradedAlgebra hA.isDGSubalgebra_goodTruncation.isHomogeneous

/-- Differential graded `R`-algebra structure on the good nonpositive cochain truncation
`τ_{≤ 0} A`. -/
theorem isDGAlgebra_goodTruncation (hA : IsDGAlgebra 𝒜 d) :
    let _ := hA.isDGSubalgebra_goodTruncation
    IsDGAlgebra (hA.goodTruncation.grading 𝒜)
      (IsDGSubalgebra.restrictDifferential (𝒜 := 𝒜) (d := d) hA.goodTruncation) :=
  let _ := hA.isDGSubalgebra_goodTruncation
  IsDGSubalgebra.isDGAlgebra hA hA.goodTruncation

/-- Every homogeneous element `a ∈ 𝒜 p` of strictly negative degree `p < 0` belongs to `τ_{≤ 0} A`.
-/
theorem mem_goodTruncation_of_mem_of_neg (hA : IsDGAlgebra 𝒜 d) {p : ℤ} (hp : p < 0) {a : A}
    (ha : a ∈ 𝒜 p) : a ∈ hA.goodTruncation := by
  rw [mem_goodTruncation_iff]
  exact ⟨by rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 ha (by omega), map_zero],
    fun q hq ↦ by rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 ha (by omega)]⟩

/-- A homogeneous degree-`0` element `a ∈ 𝒜 0` belongs to `τ_{≤ 0} A` if and only if `d a = 0`. -/
theorem mem_goodTruncation_iff_of_mem_zero (hA : IsDGAlgebra 𝒜 d) {a : A} (ha : a ∈ 𝒜 0) :
    a ∈ hA.goodTruncation ↔ d a = 0 := by
  rw [mem_goodTruncation_iff, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
  exact ⟨fun h ↦ h.1, fun hda ↦ ⟨hda, fun p hp ↦ by
    rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_ne 𝒜 ha (by omega)]⟩⟩

/-- In strictly negative degrees `p < 0`, the degree-`p` piece `(τ_{≤ 0} A)^p` maps onto `𝒜 p`. -/
theorem map_val_grading_goodTruncation_of_neg (hA : IsDGAlgebra 𝒜 d) {p : ℤ} (hp : p < 0) :
    (hA.goodTruncation.grading 𝒜 p).map hA.goodTruncation.val.toLinearMap = 𝒜 p := by
  rw [Subalgebra.map_val_grading, inf_eq_right]
  intro a ha
  exact hA.mem_goodTruncation_of_mem_of_neg hp ha

/-- In degree `0`, the degree-`0` piece `(τ_{≤ 0} A)^0` maps onto `𝒜 0 ⊓ ker(d)`. -/
theorem map_val_grading_goodTruncation_zero (hA : IsDGAlgebra 𝒜 d) :
    (hA.goodTruncation.grading 𝒜 0).map hA.goodTruncation.val.toLinearMap =
      𝒜 0 ⊓ LinearMap.ker d := by
  rw [Subalgebra.map_val_grading]
  ext a
  simp only [Submodule.mem_inf, Subalgebra.mem_toSubmodule, LinearMap.mem_ker]
  exact ⟨fun ⟨hx, ha0⟩ ↦ ⟨ha0, (hA.mem_goodTruncation_iff_of_mem_zero ha0).mp hx⟩,
    fun ⟨ha0, hda⟩ ↦ ⟨(hA.mem_goodTruncation_iff_of_mem_zero ha0).mpr hda, ha0⟩⟩

/-- In strictly positive degrees `0 < p`, the degree-`p` piece `(τ_{≤ 0} A)^p` of `τ_{≤ 0} A`
vanishes. -/
theorem grading_goodTruncation_eq_bot_of_pos (hA : IsDGAlgebra 𝒜 d) {p : ℤ} (hp : 0 < p) :
    hA.goodTruncation.grading 𝒜 p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro x hx
  apply Subtype.ext
  have hx_mem : (x : A) ∈ 𝒜 p := Subalgebra.mem_grading_iff _ _ |>.mp hx
  have hproj := (hA.mem_goodTruncation_iff.mp x.property).2 p hp
  rwa [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hx_mem] at hproj

/-- The canonical differential graded subalgebra inclusion
`ι : (τ_{≤ 0} A, d|_{τ_{≤ 0} A}) ↪ (A, d)`. -/
noncomputable def goodTruncationIncl (hA : IsDGAlgebra 𝒜 d) :
    DGAlgHom hA.isDGAlgebra_goodTruncation hA :=
  let _ := hA.isDGSubalgebra_goodTruncation
  IsDGSubalgebra.subtypeDGAlgHom hA hA.goodTruncation

/-- Definitional equality for `IsDGAlgebra.goodTruncationIncl`. -/
theorem goodTruncationIncl_def (hA : IsDGAlgebra 𝒜 d) :
    let _ := hA.isDGSubalgebra_goodTruncation
    hA.goodTruncationIncl = IsDGSubalgebra.subtypeDGAlgHom hA hA.goodTruncation := by
  dsimp only
  rfl

/-- Applying `goodTruncationIncl` to an element `x : hA.goodTruncation` returns its coercion
`(x : A)`. -/
@[simp, grind =]
theorem coe_goodTruncationIncl_apply (hA : IsDGAlgebra 𝒜 d) (x : hA.goodTruncation) :
    hA.goodTruncationIncl x = (x : A) := by
  let _ := hA.isDGSubalgebra_goodTruncation
  exact IsDGSubalgebra.coe_subtypeDGAlgHom_apply hA hA.goodTruncation x

/-- The canonical inclusion `τ_{≤ 0} A ↪ A` is injective on underlying elements. -/
theorem goodTruncationIncl_injective (hA : IsDGAlgebra 𝒜 d) :
    Function.Injective hA.goodTruncationIncl := by
  intro x y h
  apply Subtype.ext
  simpa only [coe_goodTruncationIncl_apply] using h

/-- For every strictly positive degree `0 < p`, the degree-`p` cohomology `H^p(τ_{≤ 0} A)` vanishes.
-/
theorem cohomologyGrading_goodTruncation_eq_bot_of_pos (hA : IsDGAlgebra 𝒜 d) {p : ℤ}
    (hp : 0 < p) : hA.isDGAlgebra_goodTruncation.cohomologyGrading p = ⊥ := by
  rw [Submodule.eq_bot_iff]
  intro c hc
  obtain ⟨z, hz, rfl⟩ := hA.isDGAlgebra_goodTruncation.mem_cohomologyGrading.mp hc
  have hz0 : (z : hA.goodTruncation) = 0 :=
    (Submodule.eq_bot_iff _).mp (hA.grading_goodTruncation_eq_bot_of_pos hp) z.val hz
  have hzc0 : z = 0 := Subtype.ext hz0
  rw [hzc0, map_zero]

/-- The cohomology homomorphism `H(ι) : H(τ_{≤ 0} A) → H(A)` induced by the canonical inclusion of
the good nonpositive cochain truncation is unconditionally injective. -/
theorem cohomologyMap_goodTruncationIncl_injective (hA : IsDGAlgebra 𝒜 d) :
    Function.Injective hA.goodTruncationIncl.cohomologyMap := by
  classical
  refine (injective_iff_map_eq_zero hA.goodTruncationIncl.cohomologyMap).mpr fun c hc ↦ ?_
  obtain ⟨z, rfl⟩ := Ideal.Quotient.mk_surjective c
  rw [DGAlgHom.cohomologyMap_mk, hA.quotientMk_eq_zero_iff, hA.mem_boundaries] at hc
  obtain ⟨a, ha⟩ := hc
  have hz_eq : d a = (z.val : A) := by simpa using ha
  let s := (DirectSum.decompose 𝒜 a).support.filter (· < 0)
  let b : A := ∑ q ∈ s, (DirectSum.decompose 𝒜 a q : A)
  have hb_mem : b ∈ hA.goodTruncation := by
    refine Subalgebra.sum_mem hA.goodTruncation fun q hq ↦ ?_
    exact hA.mem_goodTruncation_of_mem_of_neg (Finset.mem_filter.mp hq).2
      (DirectSum.decompose 𝒜 a q).property
  have hdb : d b = (z.val : A) := by
    apply (DirectSum.decompose 𝒜).injective
    ext r : 1
    apply Subtype.ext
    have hdr : (DirectSum.decompose 𝒜 (d b) r : A) = d (DirectSum.decompose 𝒜 b (r - 1) : A) := by
      have hdec := (hA.toIsNonUnitalDGAlgebra.map_decompose (r - 1) b).symm
      rwa [sub_add_cancel] at hdec
    rw [hdr]
    have hb_comp : (DirectSum.decompose 𝒜 b (r - 1) : A) =
        ∑ q ∈ s, (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 a q : A) (r - 1) : A) := by
      simp [b, DirectSum.decompose_sum]
    rw [hb_comp]
    rcases le_or_gt r 0 with hr | hr
    · have hr1 : r - 1 < 0 := by omega
      have hsum : ∑ q ∈ s, (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 a q : A) (r - 1) : A) =
          (DirectSum.decompose 𝒜 a (r - 1) : A) := by
        by_cases hmem : r - 1 ∈ (DirectSum.decompose 𝒜 a).support
        · have hs_mem : r - 1 ∈ s := Finset.mem_filter.mpr ⟨hmem, hr1⟩
          rw [Finset.sum_eq_single (r - 1)]
          · exact DirectSum.decompose_of_mem_same 𝒜 (DirectSum.decompose 𝒜 a (r - 1)).property
          · intro q _ hqr
            exact DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 a q).property hqr
          · intro hnot; exact absurd hs_mem hnot
        · rw [Finset.sum_eq_zero]
          · have hzero : DirectSum.decompose 𝒜 a (r - 1) = 0 :=
              DFinsupp.notMem_support_iff.mp hmem
            rw [hzero, Submodule.coe_zero]
          · intro q hq
            have hqr : q ≠ r - 1 := fun h_eq ↦ hmem (h_eq ▸ (Finset.mem_filter.mp hq).1)
            exact DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 a q).property hqr
      rw [hsum]
      have hda : d (DirectSum.decompose 𝒜 a (r - 1) : A) =
          (DirectSum.decompose 𝒜 (d a) r : A) := by
        have hdec := hA.toIsNonUnitalDGAlgebra.map_decompose (r - 1) a
        rwa [sub_add_cancel] at hdec
      rw [hda, hz_eq]
    · have hsum0 : ∑ q ∈ s, (DirectSum.decompose 𝒜 (DirectSum.decompose 𝒜 a q : A) (r - 1) : A) =
          0 := by
        refine Finset.sum_eq_zero fun q hq ↦ ?_
        have hq_lt : q < 0 := (Finset.mem_filter.mp hq).2
        exact DirectSum.decompose_of_mem_ne 𝒜 (DirectSum.decompose 𝒜 a q).property (by omega)
      rw [hsum0, map_zero]
      have hz_pos : (DirectSum.decompose 𝒜 (z.val : A) r : A) = 0 := by
        simpa [GradedRing.proj_apply] using (mem_goodTruncation_iff hA |>.mp z.val.property).2 r hr
      exact hz_pos.symm
  rw [hA.isDGAlgebra_goodTruncation.quotientMk_eq_zero_iff,
    hA.isDGAlgebra_goodTruncation.mem_boundaries]
  exact ⟨⟨b, hb_mem⟩, Subtype.ext hdb⟩

/-- In every nonpositive degree `p ≤ 0`, every cohomology class in `H^p(A)` lies in the image of
`H^p(τ_{≤ 0} A)` under `H(ι)`. -/
theorem cohomologyGrading_le_map_goodTruncationIncl_of_nonpos (hA : IsDGAlgebra 𝒜 d) {p : ℤ}
    (hp : p ≤ 0) :
    hA.cohomologyGrading p ≤
      (hA.isDGAlgebra_goodTruncation.cohomologyGrading p).map
        hA.goodTruncationIncl.cohomologyMap.toAlgHom.toLinearMap := by
  intro x hx
  obtain ⟨z, hz_deg, rfl⟩ := hA.mem_cohomologyGrading.mp hx
  have hdz : d (z : A) = 0 := hA.mem_cycles.mp z.property
  have hz_trunc : (z : A) ∈ hA.goodTruncation := by
    rcases lt_or_eq_of_le hp with hp_lt | rfl
    · exact hA.mem_goodTruncation_of_mem_of_neg hp_lt hz_deg
    · exact (hA.mem_goodTruncation_iff_of_mem_zero hz_deg).mpr hdz
  let zt : hA.isDGAlgebra_goodTruncation.cycles :=
    ⟨⟨(z : A), hz_trunc⟩, hA.isDGAlgebra_goodTruncation.mem_cycles.mpr (Subtype.ext hdz)⟩
  refine ⟨Ideal.Quotient.mk hA.isDGAlgebra_goodTruncation.boundaries.asIdeal zt, ?_, ?_⟩
  · exact hA.isDGAlgebra_goodTruncation.mem_cohomologyGrading.mpr
      ⟨zt, (Subalgebra.mem_grading_iff _ 𝒜).mpr hz_deg, rfl⟩
  · change hA.goodTruncationIncl.cohomologyMap (Ideal.Quotient.mk _ zt) = Ideal.Quotient.mk _ z
    rw [DGAlgHom.cohomologyMap_mk]
    apply congrArg (Ideal.Quotient.mk _)
    apply Subtype.ext
    simp [zt]

/-- In every nonpositive degree `p ≤ 0`, `H(ι)` maps `H^p(τ_{≤ 0} A)` onto `H^p(A)`. -/
theorem map_cohomologyGrading_goodTruncationIncl_of_nonpos (hA : IsDGAlgebra 𝒜 d) {p : ℤ}
    (hp : p ≤ 0) :
    (hA.isDGAlgebra_goodTruncation.cohomologyGrading p).map
        hA.goodTruncationIncl.cohomologyMap.toAlgHom.toLinearMap =
      hA.cohomologyGrading p := by
  refine le_antisymm ?_ (hA.cohomologyGrading_le_map_goodTruncationIncl_of_nonpos hp)
  rintro _ ⟨x, hx, rfl⟩
  exact GradedFunLike.map_mem hA.goodTruncationIncl.cohomologyMap hx

/-- **Good Nonpositive Truncation Quasi-Isomorphism Criterion**: the canonical inclusion
`ι : τ_{≤ 0} A ↪ A` is a quasi-isomorphism if and only if `H^p(A) = ⊥` for all `0 < p`. -/
theorem isQuasiIso_goodTruncationIncl_iff (hA : IsDGAlgebra 𝒜 d) :
    DGAlgHom.IsQuasiIso hA.goodTruncationIncl ↔ ∀ p : ℤ, 0 < p → hA.cohomologyGrading p = ⊥ := by
  rw [DGAlgHom.isQuasiIso_iff]
  refine ⟨fun hbij p hp ↦ ?_, fun hpos ↦ ⟨hA.cohomologyMap_goodTruncationIncl_injective, ?_⟩⟩
  · rw [Submodule.eq_bot_iff]
    intro y hy
    obtain ⟨x, rfl⟩ := hbij.2 y
    have hx_deg : x ∈ hA.isDGAlgebra_goodTruncation.cohomologyGrading p := by
      have hdecomp : hA.goodTruncationIncl.cohomologyMap
          (DirectSum.decompose hA.isDGAlgebra_goodTruncation.cohomologyGrading x p : _) =
          hA.goodTruncationIncl.cohomologyMap x := by
        rw [map_directSumDecompose, DirectSum.decompose_of_mem_same _ hy]
      rw [← hbij.1 hdecomp]
      exact (DirectSum.decompose hA.isDGAlgebra_goodTruncation.cohomologyGrading x p).property
    have hx0 : x = 0 :=
      (Submodule.eq_bot_iff _).mp (hA.cohomologyGrading_goodTruncation_eq_bot_of_pos hp) x hx_deg
    rw [hx0, map_zero]
  · intro y
    have hmem : y ∈ LinearMap.range hA.goodTruncationIncl.cohomologyMap.toAlgHom.toLinearMap := by
      induction y using DirectSum.Decomposition.inductionOn hA.cohomologyGrading with
      | zero => exact zero_mem _
      | homogeneous c =>
        rename_i p
        rcases le_or_gt p 0 with hp | hp
        · obtain ⟨x, _, hx⟩ :=
            hA.cohomologyGrading_le_map_goodTruncationIncl_of_nonpos hp c.property
          exact ⟨x, hx⟩
        · have hc0 : (c : hA.Cohomology) = 0 :=
            (Submodule.eq_bot_iff _).mp (hpos p hp) c.val c.property
          rw [hc0]
          exact zero_mem _
      | add y₁ y₂ hy₁ hy₂ => exact add_mem hy₁ hy₂
    exact hmem

/-- **Cycle-Level Quasi-Isomorphism Criterion for `τ_{≤ 0} A ↪ A`**: the canonical inclusion
`ι : τ_{≤ 0} A ↪ A` is a quasi-isomorphism if and only if every homogeneous cycle `z ∈ 𝒜 p` of
strictly positive degree `0 < p` with `d z = 0` is a coboundary (`z ∈ LinearMap.range d`). -/
theorem isQuasiIso_goodTruncationIncl_iff_mem_range (hA : IsDGAlgebra 𝒜 d) :
    DGAlgHom.IsQuasiIso hA.goodTruncationIncl ↔
      ∀ ⦃p : ℤ⦄, 0 < p → ∀ ⦃z : A⦄, z ∈ 𝒜 p → d z = 0 → z ∈ LinearMap.range d := by
  rw [hA.isQuasiIso_goodTruncationIncl_iff]
  refine ⟨fun h p hp z hz hdz ↦ ?_, fun h p hp ↦ ?_⟩
  · let zc : hA.cycles := ⟨z, hA.mem_cycles.mpr hdz⟩
    have hc_mem : Ideal.Quotient.mk hA.boundaries.asIdeal zc ∈ hA.cohomologyGrading p :=
      hA.mem_cohomologyGrading.mpr ⟨zc, hz, rfl⟩
    have hc0 : Ideal.Quotient.mk hA.boundaries.asIdeal zc = 0 :=
      (Submodule.eq_bot_iff _).mp (h p hp) _ hc_mem
    exact hA.mem_boundaries.mp (hA.quotientMk_eq_zero_iff.mp hc0)
  · rw [Submodule.eq_bot_iff]
    intro c hc
    obtain ⟨zc, hzc_deg, rfl⟩ := hA.mem_cohomologyGrading.mp hc
    exact hA.quotientMk_eq_zero_iff.mpr
      (hA.mem_boundaries.mpr (h hp hzc_deg (hA.mem_cycles.mp zc.property)))

end IsDGAlgebra

end GoodTruncation

/-! ### Nontrivial separation witnesses -/

section SeparationWitnesses

private abbrev posWitnessCarrier (R : Type*) : Type _ :=
  TrivSqZeroExt R ((R × R) × R)

private def posWitnessPiece (R : Type*) [CommRing R] (p : ℤ) :
    Submodule R (posWitnessCarrier R) :=
  if p = -1 then
    LinearMap.ker (TrivSqZeroExt.fstHom R R ((R × R) × R)).toLinearMap ⊓
      LinearMap.ker ((LinearMap.fst R (R × R) R).comp (TrivSqZeroExt.sndHom R ((R × R) × R)))
  else if p = 0 then
    LinearMap.ker ((LinearMap.snd R R R).comp
      ((LinearMap.fst R (R × R) R).comp (TrivSqZeroExt.sndHom R ((R × R) × R)))) ⊓
      LinearMap.ker ((LinearMap.snd R (R × R) R).comp (TrivSqZeroExt.sndHom R ((R × R) × R)))
  else if p = 1 then
    LinearMap.ker (TrivSqZeroExt.fstHom R R ((R × R) × R)).toLinearMap ⊓
      LinearMap.ker ((LinearMap.fst R R R).comp
        ((LinearMap.fst R (R × R) R).comp (TrivSqZeroExt.sndHom R ((R × R) × R)))) ⊓
      LinearMap.ker ((LinearMap.snd R (R × R) R).comp (TrivSqZeroExt.sndHom R ((R × R) × R)))
  else ⊥

private lemma mem_posWitnessPiece_neg_one (R : Type*) [CommRing R] {z : posWitnessCarrier R} :
    z ∈ posWitnessPiece R (-1) ↔ z.fst = 0 ∧ z.snd.1 = 0 := by
  simp [posWitnessPiece]

private lemma mem_posWitnessPiece_zero (R : Type*) [CommRing R] {z : posWitnessCarrier R} :
    z ∈ posWitnessPiece R 0 ↔ z.snd.1.2 = 0 ∧ z.snd.2 = 0 := by
  simp [posWitnessPiece]

private lemma mem_posWitnessPiece_one (R : Type*) [CommRing R] {z : posWitnessCarrier R} :
    z ∈ posWitnessPiece R 1 ↔ (z.fst = 0 ∧ z.snd.1.1 = 0) ∧ z.snd.2 = 0 := by
  simp [posWitnessPiece]

private lemma posWitnessPiece_eq_bot (R : Type*) [CommRing R] {p : ℤ}
    (hpm1 : p ≠ -1) (hp0 : p ≠ 0) (hp1 : p ≠ 1) :
    posWitnessPiece R p = ⊥ := by
  simp [posWitnessPiece, hpm1, hp0, hp1]

private def posWitnessProjNegOne (R : Type*) [CommRing R] :
    posWitnessCarrier R →ₗ[R] ↥(posWitnessPiece R (-1)) :=
  ((TrivSqZeroExt.inrHom R ((R × R) × R)).comp
    ((LinearMap.inr R (R × R) R).comp
      ((LinearMap.snd R (R × R) R).comp
        (TrivSqZeroExt.sndHom R ((R × R) × R))))).codRestrict _
    fun z ↦ by rw [mem_posWitnessPiece_neg_one]; simp

private def posWitnessProjZero (R : Type*) [CommRing R] :
    posWitnessCarrier R →ₗ[R] ↥(posWitnessPiece R 0) :=
  ((TrivSqZeroExt.inlAlgHom R R ((R × R) × R)).toLinearMap.comp
      (TrivSqZeroExt.fstHom R R ((R × R) × R)).toLinearMap +
    (TrivSqZeroExt.inrHom R ((R × R) × R)).comp
      ((LinearMap.inl R (R × R) R).comp
        ((LinearMap.inl R R R).comp
          ((LinearMap.fst R R R).comp
            ((LinearMap.fst R (R × R) R).comp
              (TrivSqZeroExt.sndHom R ((R × R) × R))))))).codRestrict _
    fun z ↦ by rw [mem_posWitnessPiece_zero]; simp

private def posWitnessProjOne (R : Type*) [CommRing R] :
    posWitnessCarrier R →ₗ[R] ↥(posWitnessPiece R 1) :=
  ((TrivSqZeroExt.inrHom R ((R × R) × R)).comp
    ((LinearMap.inl R (R × R) R).comp
      ((LinearMap.inr R R R).comp
        ((LinearMap.snd R R R).comp
          ((LinearMap.fst R (R × R) R).comp
            (TrivSqZeroExt.sndHom R ((R × R) × R))))))).codRestrict _
    fun z ↦ by rw [mem_posWitnessPiece_one]; simp

@[instance_reducible]
private noncomputable def gradedAlgebraPosWitnessPiece (R : Type*) [CommRing R] :
    GradedAlgebra (posWitnessPiece R) := by
  let dec : posWitnessCarrier R →ₗ[R] ⨁ p : ℤ, ↥(posWitnessPiece R p) :=
    (DirectSum.lof R ℤ (fun p ↦ ↥(posWitnessPiece R p)) (-1)).comp (posWitnessProjNegOne R) +
      (DirectSum.lof R ℤ (fun p ↦ ↥(posWitnessPiece R p)) 0).comp (posWitnessProjZero R) +
      (DirectSum.lof R ℤ (fun p ↦ ↥(posWitnessPiece R p)) 1).comp (posWitnessProjOne R)
  refine
    { one_mem := by rw [mem_posWitnessPiece_zero]; simp
      mul_mem := fun i j a b ha hb ↦ ?_
      decompose' := dec
      left_inv := fun z ↦ by
        ext <;> simp [dec, posWitnessProjNegOne, posWitnessProjZero, posWitnessProjOne,
          DirectSum.lof_eq_of]
      right_inv := fun w ↦ ?_ }
  · rcases eq_or_ne i 0 with rfl | hi0
    · rcases eq_or_ne j (-1) with rfl | hjm1
      · rw [zero_add, mem_posWitnessPiece_neg_one]
        obtain ⟨hb1, hb2⟩ := (mem_posWitnessPiece_neg_one R).mp hb
        have hb21 : b.snd.1.1 = 0 := congrArg Prod.fst hb2
        have hb22 : b.snd.1.2 = 0 := congrArg Prod.snd hb2
        refine ⟨by simp [TrivSqZeroExt.fst_mul, hb1], ?_⟩
        ext <;> simp [TrivSqZeroExt.snd_mul, hb1, hb21, hb22]
      · rcases eq_or_ne j 0 with rfl | hj0
        · rw [zero_add, mem_posWitnessPiece_zero]
          obtain ⟨ha1, ha2⟩ := (mem_posWitnessPiece_zero R).mp ha
          obtain ⟨hb1, hb2⟩ := (mem_posWitnessPiece_zero R).mp hb
          simp [TrivSqZeroExt.snd_mul, ha1, ha2, hb1, hb2]
        · rcases eq_or_ne j 1 with rfl | hj1
          · rw [zero_add, mem_posWitnessPiece_one]
            obtain ⟨⟨hb1, hb2⟩, hb3⟩ := (mem_posWitnessPiece_one R).mp hb
            simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, hb1, hb2, hb3]
          · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R hjm1 hj0 hj1) b hb, mul_zero]
            exact zero_mem _
    · rcases eq_or_ne j 0 with rfl | hj0
      · rcases eq_or_ne i (-1) with rfl | him1
        · rw [add_zero, mem_posWitnessPiece_neg_one]
          obtain ⟨ha1, ha2⟩ := (mem_posWitnessPiece_neg_one R).mp ha
          have ha21 : a.snd.1.1 = 0 := congrArg Prod.fst ha2
          have ha22 : a.snd.1.2 = 0 := congrArg Prod.snd ha2
          refine ⟨by simp [TrivSqZeroExt.fst_mul, ha1], ?_⟩
          ext <;> simp [TrivSqZeroExt.snd_mul, ha1, ha21, ha22]
        · rcases eq_or_ne i 1 with rfl | hi1
          · rw [add_zero, mem_posWitnessPiece_one]
            obtain ⟨⟨ha1, ha2⟩, ha3⟩ := (mem_posWitnessPiece_one R).mp ha
            simp [TrivSqZeroExt.fst_mul, TrivSqZeroExt.snd_mul, ha1, ha2, ha3]
          · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R him1 hi0 hi1) a ha, zero_mul]
            exact zero_mem _
      · have hafst : a.fst = 0 := by
          rcases eq_or_ne i (-1) with rfl | him1
          · exact ((mem_posWitnessPiece_neg_one R).mp ha).1
          · rcases eq_or_ne i 1 with rfl | hi1
            · exact ((mem_posWitnessPiece_one R).mp ha).1.1
            · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R him1 hi0 hi1) a ha]; rfl
        have hbfst : b.fst = 0 := by
          rcases eq_or_ne j (-1) with rfl | hjm1
          · exact ((mem_posWitnessPiece_neg_one R).mp hb).1
          · rcases eq_or_ne j 1 with rfl | hj1
            · exact ((mem_posWitnessPiece_one R).mp hb).1.1
            · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R hjm1 hj0 hj1) b hb]; rfl
        have hab : a * b = 0 := by ext <;> simp [hafst, hbfst]
        rw [hab]; exact zero_mem _
  · induction w using DirectSum.induction_on with
    | zero => simp
    | add x y hx hy => simp [map_add, hx, hy]
    | of k x =>
      rcases eq_or_ne k (-1) with rfl | hkm1
      · obtain ⟨hx1, hx2⟩ := (mem_posWitnessPiece_neg_one R).mp x.property
        have hx21 : x.val.snd.1.1 = 0 := congrArg Prod.fst hx2
        have hx22 : x.val.snd.1.2 = 0 := congrArg Prod.snd hx2
        have hpm1 : posWitnessProjNegOne R x.val = x := by
          apply Subtype.ext; ext <;> simp [posWitnessProjNegOne, hx1, hx21, hx22]
        have hp0 : posWitnessProjZero R x.val = 0 := by
          apply Subtype.ext; ext <;> simp [posWitnessProjZero, hx1, hx21]
        have hp1 : posWitnessProjOne R x.val = 0 := by
          apply Subtype.ext; ext <;> simp [posWitnessProjOne, hx22]
        simp [dec, DirectSum.lof_eq_of, hpm1, hp0, hp1]
      · rcases eq_or_ne k 0 with rfl | hk0
        · obtain ⟨hx1, hx2⟩ := (mem_posWitnessPiece_zero R).mp x.property
          have hpm1 : posWitnessProjNegOne R x.val = 0 := by
            apply Subtype.ext; ext <;> simp [posWitnessProjNegOne, hx2]
          have hp0 : posWitnessProjZero R x.val = x := by
            apply Subtype.ext; ext <;> simp [posWitnessProjZero, hx1, hx2]
          have hp1 : posWitnessProjOne R x.val = 0 := by
            apply Subtype.ext; ext <;> simp [posWitnessProjOne, hx1]
          simp [dec, DirectSum.lof_eq_of, hpm1, hp0, hp1]
        · rcases eq_or_ne k 1 with rfl | hk1
          · obtain ⟨⟨hx1, hx2⟩, hx3⟩ := (mem_posWitnessPiece_one R).mp x.property
            have hpm1 : posWitnessProjNegOne R x.val = 0 := by
              apply Subtype.ext; ext <;> simp [posWitnessProjNegOne, hx3]
            have hp0 : posWitnessProjZero R x.val = 0 := by
              apply Subtype.ext; ext <;> simp [posWitnessProjZero, hx1, hx2]
            have hp1 : posWitnessProjOne R x.val = x := by
              apply Subtype.ext; ext <;> simp [posWitnessProjOne, hx1, hx2, hx3]
            simp [dec, DirectSum.lof_eq_of, hpm1, hp0, hp1]
          · have hx_bot : x = 0 := Subtype.ext
              ((Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R hkm1 hk0 hk1) x.val x.property)
            subst hx_bot; simp

private def posWitnessDiff (R : Type*) [CommRing R] :
    posWitnessCarrier R →ₗ[R] posWitnessCarrier R :=
  (TrivSqZeroExt.inrHom R ((R × R) × R)).comp
    ((LinearMap.inl R (R × R) R).comp
      ((LinearMap.inr R R R).comp
        ((LinearMap.fst R R R).comp
          ((LinearMap.fst R (R × R) R).comp
            (TrivSqZeroExt.sndHom R ((R × R) × R))))))

private theorem isDGAlgebra_posWitness (R : Type*) [CommRing R] :
    let _ := gradedAlgebraPosWitnessPiece R
    IsDGAlgebra (posWitnessPiece R) (posWitnessDiff R) := by
  let _ := gradedAlgebraPosWitnessPiece R
  refine
    { map_mem := fun {p a} ha ↦ ?_
      sq_zero := fun _ ↦ by ext <;> simp [posWitnessDiff]
      leibniz := fun {p a} ha b ↦ ?_ }
  · rcases eq_or_ne p (-1) with rfl | hpm1
    · obtain ⟨_, ha2⟩ := (mem_posWitnessPiece_neg_one R).mp ha
      have ha21 : a.snd.1.1 = 0 := congrArg Prod.fst ha2
      have hda : posWitnessDiff R a = 0 := by ext <;> simp [posWitnessDiff, ha21]
      rw [hda]; exact zero_mem _
    · rcases eq_or_ne p 0 with rfl | hp0
      · rw [zero_add, mem_posWitnessPiece_one]; simp [posWitnessDiff]
      · rcases eq_or_ne p 1 with rfl | hp1
        · obtain ⟨⟨_, ha2⟩, _⟩ := (mem_posWitnessPiece_one R).mp ha
          have hda : posWitnessDiff R a = 0 := by ext <;> simp [posWitnessDiff, ha2]
          rw [hda]; exact zero_mem _
        · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R hpm1 hp0 hp1) a ha, map_zero]
          exact zero_mem _
  · rcases eq_or_ne p 0 with rfl | hp0
    · ext <;> simp [posWitnessDiff, mul_comm, add_comm]
    · rcases eq_or_ne p (-1) with rfl | hpm1
      · obtain ⟨ha1, ha2⟩ := (mem_posWitnessPiece_neg_one R).mp ha
        have ha21 : a.snd.1.1 = 0 := congrArg Prod.fst ha2
        ext <;> simp [posWitnessDiff, ha1, ha21]
      · rcases eq_or_ne p 1 with rfl | hp1
        · obtain ⟨⟨ha1, ha2⟩, _⟩ := (mem_posWitnessPiece_one R).mp ha
          ext <;> simp [posWitnessDiff, ha1, ha2]
        · rw [(Submodule.eq_bot_iff _).mp (posWitnessPiece_eq_bot R hpm1 hp0 hp1) a ha]; simp

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a proper nontrivial homogeneous `R`-subalgebra `S ⊆ A` that fails to be
a differential graded subalgebra (`¬ IsDGSubalgebra 𝒜 d S`). -/
theorem exists_homogeneous_not_isDGSubalgebra (R : Type uR) [CommRing R] [Nontrivial R] :
    ∃ (A : Type uR) (instRing : Ring A) (instAlg : Algebra R A)
      (𝒜 : ℤ → @Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (instGrad : @GradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg 𝒜)
      (d : @LinearMap R R _ _ (.id R) A A _ _
        (@Algebra.toModule R A _ instRing.toSemiring instAlg)
        (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (S : @Subalgebra R A _ instRing.toSemiring instAlg),
      @Nontrivial A ∧ @Nontrivial S ∧
      @IsDGAlgebra R A _ instRing instAlg 𝒜 instGrad d ∧
      @DirectSum.SetLike.IsHomogeneous ℤ A _ _ _ _ _ 𝒜 instGrad.toDecomposition _ _ S ∧
      ¬ @IsDGSubalgebra R A _ instRing instAlg 𝒜 instGrad d S := by
  let _ : GradedAlgebra (posWitnessPiece R) := gradedAlgebraPosWitnessPiece R
  let S : Subalgebra R (posWitnessCarrier R) :=
    (posWitnessPiece R 0).toSubalgebra (by rw [mem_posWitnessPiece_zero]; simp) fun {a b} ha hb ↦ by
      simpa using SetLike.GradedMul.mul_mem ha hb
  have hS_hom : DirectSum.SetLike.IsHomogeneous (posWitnessPiece R) S := by
    intro p z hz
    change (DirectSum.decompose (posWitnessPiece R) z p : posWitnessCarrier R) ∈ posWitnessPiece R 0
    have hz0 : z ∈ posWitnessPiece R 0 := hz
    rcases eq_or_ne p 0 with rfl | hp0
    · rw [DirectSum.decompose_of_mem_same (posWitnessPiece R) hz0]; exact hz0
    · rw [DirectSum.decompose_of_mem_ne (posWitnessPiece R) hz0 hp0.symm]; exact zero_mem _
  have hnot : ¬ IsDGSubalgebra (posWitnessPiece R) (posWitnessDiff R) S := by
    intro hS
    let x : posWitnessCarrier R := TrivSqZeroExt.inr ((1, 0), 0)
    have hx : x ∈ S := (mem_posWitnessPiece_zero R).mpr ⟨rfl, rfl⟩
    have hdx : posWitnessDiff R x ∈ S := hS.map_mem hx
    have hdx0 : (posWitnessDiff R x).snd.1.2 = 0 := ((mem_posWitnessPiece_zero R).mp hdx).1
    have hdx1 : (posWitnessDiff R x).snd.1.2 = 1 := rfl
    exact one_ne_zero (hdx1.symm.trans hdx0)
  have hNontrivS : Nontrivial S :=
    ⟨⟨0, zero_mem S⟩, ⟨1, one_mem S⟩, fun h ↦
      zero_ne_one (congrArg (fun z : S ↦ (z : posWitnessCarrier R).fst) h)⟩
  exact ⟨posWitnessCarrier R, inferInstance, inferInstance, posWitnessPiece R,
    gradedAlgebraPosWitnessPiece R, posWitnessDiff R, S, inferInstance, hNontrivS,
    isDGAlgebra_posWitness R, hS_hom, hnot⟩

/-- Over any nontrivial commutative ring `R`, there exists a nontrivial differential graded
`R`-algebra `(A, 𝒜, d)` and a strictly proper (`⊥ < S ∧ S < ⊤`) nontrivial differential graded
subalgebra `S` of `(A, 𝒜, d)` whose canonical inclusion `ι_S : (S, d|_S) ↪ (A, d)` is a
quasi-isomorphism. -/
theorem exists_proper_nontrivial_isDGSubalgebra_isQuasiIso (R : Type uR) [CommRing R]
    [Nontrivial R] :
    ∃ (A : Type uR) (instRing : Ring A) (instAlg : Algebra R A)
      (𝒜 : ℤ → @Submodule R A _ _ (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (instGrad : @GradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg 𝒜)
      (d : @LinearMap R R _ _ (.id R) A A _ _
        (@Algebra.toModule R A _ instRing.toSemiring instAlg)
        (@Algebra.toModule R A _ instRing.toSemiring instAlg))
      (hA : @IsDGAlgebra R A _ instRing instAlg 𝒜 instGrad d)
      (S : @Subalgebra R A _ instRing.toSemiring instAlg)
      (hS : @IsDGSubalgebra R A _ instRing instAlg 𝒜 instGrad d S),
      @Nontrivial A ∧ @Nontrivial S ∧ ⊥ < S ∧ S < ⊤ ∧
      (let _ := @Subalgebra.gradedAlgebra ℤ R A _ _ _ instRing.toSemiring instAlg S 𝒜 instGrad
        hS.isHomogeneous
       DGAlgHom.IsQuasiIso
         (@IsDGSubalgebra.subtypeDGAlgHom R A _ instRing instAlg 𝒜 instGrad d hA S hS)) :=
  by
  let _ : GradedAlgebra (posWitnessPiece R) := gradedAlgebraPosWitnessPiece R
  let hA : IsDGAlgebra (posWitnessPiece R) (posWitnessDiff R) := isDGAlgebra_posWitness R
  let S : Subalgebra R (posWitnessCarrier R) := hA.goodTruncation
  let hS : IsDGSubalgebra (posWitnessPiece R) (posWitnessDiff R) S :=
    hA.isDGSubalgebra_goodTruncation
  have hbot_lt : ⊥ < S := by
    rw [lt_iff_le_and_ne]
    refine ⟨bot_le, fun h_eq ↦ ?_⟩
    let w : posWitnessCarrier R := TrivSqZeroExt.inr ((0, 0), 1)
    have hw_deg : w ∈ posWitnessPiece R (-1) := (mem_posWitnessPiece_neg_one R).mpr ⟨rfl, rfl⟩
    have hw_mem : w ∈ S := hA.mem_goodTruncation_of_mem_of_neg (by omega) hw_deg
    rw [← h_eq, Algebra.mem_bot] at hw_mem
    obtain ⟨r, hr⟩ := hw_mem
    have h0 : (algebraMap R (posWitnessCarrier R) r).snd.2 = 0 := rfl
    have h1 : w.snd.2 = 1 := rfl
    exact one_ne_zero (h1.symm.trans (congrArg (fun z : posWitnessCarrier R ↦ z.snd.2) hr ▸ h0))
  have hlt_top : S < ⊤ := by
    rw [lt_iff_le_and_ne]
    refine ⟨le_top, fun h_eq ↦ ?_⟩
    let u : posWitnessCarrier R := TrivSqZeroExt.inr ((1, 0), 0)
    have hu_top : u ∈ (⊤ : Subalgebra R (posWitnessCarrier R)) := Algebra.mem_top
    rw [← h_eq] at hu_top
    have hu_deg : u ∈ posWitnessPiece R 0 := (mem_posWitnessPiece_zero R).mpr ⟨rfl, rfl⟩
    have hdu0 : posWitnessDiff R u = 0 := (hA.mem_goodTruncation_iff_of_mem_zero hu_deg).mp hu_top
    have hdu1 : (posWitnessDiff R u).snd.1.2 = 1 := rfl
    exact one_ne_zero (hdu1.symm.trans (by rw [hdu0]; rfl))
  have hqiso : DGAlgHom.IsQuasiIso hA.goodTruncationIncl := by
    rw [hA.isQuasiIso_goodTruncationIncl_iff_mem_range]
    intro p hp z hz _
    rcases eq_or_ne p 1 with rfl | hp1
    · obtain ⟨⟨hz1, hz2⟩, hz3⟩ := (mem_posWitnessPiece_one R).mp hz
      refine ⟨TrivSqZeroExt.inr ((z.snd.1.2, 0), 0), ?_⟩
      ext <;> simp [posWitnessDiff, hz1, hz2, hz3]
    · have hz0 : z = 0 := (Submodule.eq_bot_iff _).mp
        (posWitnessPiece_eq_bot R (by omega) (by omega) hp1) z hz
      rw [hz0]; exact ⟨0, map_zero _⟩
  have hNontrivS : Nontrivial S :=
    ⟨⟨0, zero_mem S⟩, ⟨1, one_mem S⟩, fun h ↦
      zero_ne_one (congrArg (fun z : S ↦ (z : posWitnessCarrier R).fst) h)⟩
  exact ⟨posWitnessCarrier R, inferInstance, inferInstance, posWitnessPiece R,
    gradedAlgebraPosWitnessPiece R, posWitnessDiff R, hA, S, hS,
    inferInstance, hNontrivS, hbot_lt, hlt_top, hqiso⟩

end SeparationWitnesses

end TauCeti
