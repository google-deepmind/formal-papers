module

public import Mathlib.Algebra.Module.LocalizedModule.Exact
public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import Mathlib.RingTheory.Noetherian.Basic
public import TauCeti.RingTheory.GradedAlgebra.Homogeneous.Quotient

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.RingTheory.Ideal.Colon

/-!
# Graded Cutting, Prime Filtrations, and Asymptotic Binomial Extraction

This module develops the commutative-algebra infrastructure used in the weighted multiplicity
estimate for Kunrui Yu's theorem:

1. **Degree-1 cutting and binomial-sum telescoping**
   (`finrank_quotientPiece_mono_of_nonZeroDivisor`, `finrank_quotientPiece_add_span_singleton`,
   `sum_choose_le_of_iterated_sum`): cutting a homogeneous quotient by a degree-1 non-zerodivisor
   drops the graded dimension by one finite difference, and iterating `c` times yields the exact
   binomial-weighted sum bound.
2. **Homogeneous prime filtration** (`exists_homogeneous_prime_filtration`): every homogeneous
   quotient `R ⧸ I` of a Noetherian `ℕ`-graded `k`-algebra has a finite homogeneous prime
   filtration whose multiplicity at any minimal prime `p` is at least the localized length
   `Module.length R_p (R ⧸ I)_p`.
3. **Asymptotic Chu–Vandermonde extraction** (`leading_coeff_le_of_sum_choose_le`): extracts the
   exact leading-coefficient inequality `C₁ * d! / (c + d)! ≤ C₂` from a binomial-weighted sum.
-/

public section

open BigOperators Filter Topology
open scoped DirectSum

namespace NumberField.YuPadic

section GradedCutting

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [∀ m, Module.Finite k (𝒜 m)]

/-- If `f ∈ 𝒜 1` is a non-zerodivisor on `R ⧸ I` (`I` homogeneous), then multiplication by `f`
injects `(R ⧸ I)_m` into `(R ⧸ I)_{m + 1}`, so `m ↦ dim_k (R ⧸ I)_m` is monotone. -/
theorem finrank_quotientPiece_mono_of_nonZeroDivisor
    {I : Ideal R} {f : R} (hf : f ∈ 𝒜 1)
    (hreg : ∀ x : R, f * x ∈ I → x ∈ I) :
    Monotone (fun m ↦ Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m)) := by
  refine monotone_nat_of_le_succ fun m ↦ ?_
  let φ : TauCeti.GradedAlgebra.quotientPiece 𝒜 I m →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m + 1) :=
    { toFun := fun x ↦
        ⟨Ideal.Quotient.mk I f * x.val, by
          rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property with ⟨a, ha, hqa⟩
          rw [← hqa, ← map_mul]
          refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mpr ⟨f * a, ?_, rfl⟩
          rw [add_comm]
          exact SetLike.mul_mem_graded hf ha⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (by
        change Ideal.Quotient.mk I f * (c • x.val) = c • (Ideal.Quotient.mk I f * x.val)
        exact mul_smul_comm c (Ideal.Quotient.mk I f) x.val) }
  have hinj : Function.Injective φ := by
    intro x y hxy
    apply Subtype.ext
    have hval : Ideal.Quotient.mk I f * (x.val - y.val) = 0 := by
      have h0 := congrArg Subtype.val hxy
      change Ideal.Quotient.mk I f * x.val = Ideal.Quotient.mk I f * y.val at h0
      rw [mul_sub, h0, sub_self]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val - y.val)
    rw [← ha, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hval
    have haI : a ∈ I := hreg a hval
    have hsub0 : x.val - y.val = 0 := by
      rw [← ha, Ideal.Quotient.eq_zero_iff_mem]
      exact haI
    exact sub_eq_zero.mp hsub0
  exact LinearMap.finrank_le_finrank_of_injective hinj

omit [GradedAlgebra 𝒜] [∀ m, Module.Finite k (𝒜 m)] in
/-- Natural `k`-linear surjection `(R ⧸ I)_m → (R ⧸ J)_m` induced by `I ≤ J`. -/
private def quotientPieceProj {I J : Ideal R} (hIJ : I ≤ J) (m : ℕ) :
    TauCeti.GradedAlgebra.quotientPiece 𝒜 I m →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 J m :=
  let projRing : R ⧸ I →ₐ[k] R ⧸ J :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ k J) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hIJ ha)
  { toFun := fun x ↦
      ⟨projRing x.val, by
        rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property with ⟨a, ha, hqa⟩
        refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mpr ⟨a, ha, ?_⟩
        rw [← hqa]; rfl⟩
    map_add' := fun x y ↦ Subtype.ext (map_add projRing x.val y.val)
    map_smul' := fun c x ↦ Subtype.ext (map_smul projRing c x.val) }

omit [GradedAlgebra 𝒜] [∀ m, Module.Finite k (𝒜 m)] in
private theorem quotientPieceProj_surjective {I J : Ideal R} (hIJ : I ≤ J) (m : ℕ) :
    Function.Surjective (quotientPieceProj 𝒜 hIJ m) := by
  intro y
  rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.property with ⟨a, ha, hqa⟩
  refine ⟨⟨Ideal.Quotient.mk I a,
    (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mpr ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
  exact hqa

/-- Exact graded dimension recursion when quotienting a homogeneous ideal `I` by a degree-`1`
non-zerodivisor `f` on `R ⧸ I`. -/
theorem finrank_quotientPiece_add_span_singleton
    {I : Ideal R} (hI : I.IsHomogeneous 𝒜) {f : R} (hf : f ∈ 𝒜 1)
    (hreg : ∀ x : R, f * x ∈ I → x ∈ I) (m : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {f}) (m + 1)) +
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m + 1)) := by
  classical
  set J : Ideal R := I ⊔ Ideal.span {f}
  have hIJ : I ≤ J := le_sup_left
  -- Multiplication by `f` from `(R ⧸ I)_m` into `(R ⧸ I)_{m + 1}`.
  let mulF : TauCeti.GradedAlgebra.quotientPiece 𝒜 I m →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 I (m + 1) :=
    { toFun := fun x ↦
        ⟨Ideal.Quotient.mk I f * x.val, by
          rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property with ⟨a, ha, hqa⟩
          rw [← hqa, ← map_mul]
          refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mpr ⟨f * a, ?_, rfl⟩
          rw [add_comm]; exact SetLike.mul_mem_graded hf ha⟩
      map_add' := fun x y ↦ Subtype.ext (mul_add _ _ _)
      map_smul' := fun c x ↦ Subtype.ext (mul_smul_comm c (Ideal.Quotient.mk I f) x.val) }
  have hmulF_inj : Function.Injective mulF := by
    intro x y hxy
    apply Subtype.ext
    have h0 : Ideal.Quotient.mk I f * (x.val - y.val) = 0 := by
      have h := congrArg Subtype.val hxy
      change Ideal.Quotient.mk I f * x.val = Ideal.Quotient.mk I f * y.val at h
      rw [mul_sub, h, sub_self]
    obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (x.val - y.val)
    rw [← ha, ← map_mul, Ideal.Quotient.eq_zero_iff_mem] at h0
    exact sub_eq_zero.mp (by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact hreg a h0)
  -- Quotient projection `(R ⧸ I)_{m + 1} → (R ⧸ J)_{m + 1}`.
  let projRing : R ⧸ I →ₐ[k] R ⧸ J :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ k J) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hIJ ha)
  let proj := quotientPieceProj 𝒜 hIJ (m + 1)
  have hproj_surj : Function.Surjective proj := quotientPieceProj_surjective 𝒜 hIJ (m + 1)
  have hker_eq : LinearMap.ker proj = LinearMap.range mulF := by
    ext x
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    constructor
    · intro hx
      rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp x.property with ⟨a, ha, hqa⟩
      have haJ : a ∈ J := by
        have h0 : projRing (Ideal.Quotient.mk I a) = 0 := by
          have := congrArg Subtype.val hx
          simpa [proj, quotientPieceProj, projRing, hqa] using this
        exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
      rw [Submodule.mem_sup] at haJ
      rcases haJ with ⟨u, huI, v, hvF, huv⟩
      rw [Ideal.mem_span_singleton] at hvF
      rcases hvF with ⟨b, rfl⟩
      -- Project `u + f * b = a` to degree `m + 1`.
      have hproj_a : GradedRing.proj 𝒜 (m + 1) a = a := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
      have hproj_u : GradedRing.proj 𝒜 (m + 1) u ∈ I := hI.mem_iff.mp huI (m + 1)
      set bₘ : R := GradedRing.proj 𝒜 m b
      have hbₘ_mem : bₘ ∈ 𝒜 m := by
        simp [bₘ, GradedRing.proj_apply]
      have hproj_fb : GradedRing.proj 𝒜 (m + 1) (f * b) = f * bₘ := by
        have hb_eq : b = ∑ i ∈ (DirectSum.decompose 𝒜 b).support,
            (DirectSum.decompose 𝒜 b i : R) := by
          have hsum := DirectSum.sum_support_decompose 𝒜 b
          simpa using hsum.symm
        conv_lhs => rw [hb_eq, Finset.mul_sum, map_sum]
        have hterm : ∀ i : ℕ,
            GradedRing.proj 𝒜 (m + 1) (f * (DirectSum.decompose 𝒜 b i : R)) =
              if i = m then f * bₘ else 0 := by
          intro i
          split_ifs with him
          · subst him
            have hmem' : f * (DirectSum.decompose 𝒜 b i : R) ∈ 𝒜 (i + 1) := by
              rw [add_comm]
              exact SetLike.mul_mem_graded hf (DirectSum.decompose 𝒜 b i).property
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem']
            rfl
          · have hmem : f * (DirectSum.decompose 𝒜 b i : R) ∈ 𝒜 (1 + i) :=
              SetLike.mul_mem_graded hf (DirectSum.decompose 𝒜 b i).property
            rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hmem,
              DirectSum.of_eq_of_ne _ _ _ (by omega : m + 1 ≠ 1 + i)]
            rfl
        rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
        split_ifs with hm_sup
        · rfl
        · have hb0 : bₘ = 0 := by
            simp only [bₘ, GradedRing.proj_apply]
            have : DirectSum.decompose 𝒜 b m = 0 :=
              DFinsupp.notMem_support_iff.mp hm_sup
            rw [this]; rfl
          simp [hb0]
      have ha_eq : a = GradedRing.proj 𝒜 (m + 1) u + f * bₘ := by
        rw [← hproj_a, ← huv, map_add, hproj_fb]
      refine ⟨⟨Ideal.Quotient.mk I bₘ,
        (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mpr ⟨bₘ, hbₘ_mem, rfl⟩⟩, ?_⟩
      apply Subtype.ext
      change Ideal.Quotient.mk I f * Ideal.Quotient.mk I bₘ = x.val
      rw [← hqa, ha_eq, map_add, map_mul, (Ideal.Quotient.eq_zero_iff_mem).mpr hproj_u, zero_add]
    · rintro ⟨y, rfl⟩
      apply Subtype.ext
      change projRing (Ideal.Quotient.mk I f * y.val) = 0
      rw [map_mul]
      have hfJ : projRing (Ideal.Quotient.mk I f) = 0 := by
        change Ideal.Quotient.mk J f = 0
        rw [Ideal.Quotient.eq_zero_iff_mem]
        exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton f))
      rw [hfJ, zero_mul]
  have hrank := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hproj_surj, finrank_top, hker_eq,
    LinearMap.finrank_range_of_inj hmulF_inj] at hrank
  exact hrank

omit [∀ m, Module.Finite k (𝒜 m)] in
/-- Degree-`0` piece is unchanged when quotienting by a degree-`1` element `f ∈ 𝒜 1`. -/
theorem finrank_quotientPiece_add_span_singleton_zero
    {I : Ideal R} (hI : I.IsHomogeneous 𝒜) {f : R} (hf : f ∈ 𝒜 1) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {f}) 0) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I 0) := by
  classical
  set J : Ideal R := I ⊔ Ideal.span {f}
  have hIJ : I ≤ J := le_sup_left
  let projRing : R ⧸ I →ₐ[k] R ⧸ J :=
    Ideal.Quotient.liftₐ I (Ideal.Quotient.mkₐ k J) fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (hIJ ha)
  let proj := quotientPieceProj 𝒜 hIJ 0
  have hbij : Function.Bijective proj := by
    refine ⟨?_, quotientPieceProj_surjective 𝒜 hIJ 0⟩
    intro x y hxy
    apply Subtype.ext
    rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 I).mp (x - y).property with ⟨a, ha, hqa⟩
    have haJ : a ∈ J := by
      have hval : projRing (x.val - y.val) = 0 := by
        rw [map_sub]
        exact sub_eq_zero.mpr (congrArg Subtype.val hxy)
      have h0 : projRing (Ideal.Quotient.mk I a) = 0 := by
        simpa [hqa] using hval
      exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
    rw [Submodule.mem_sup] at haJ
    rcases haJ with ⟨u, huI, v, hvF, huv⟩
    rw [Ideal.mem_span_singleton] at hvF
    rcases hvF with ⟨b, rfl⟩
    have hproj_a : GradedRing.proj 𝒜 0 a = a := by
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
    have hproj_fb : GradedRing.proj 𝒜 0 (f * b) = 0 := by
      have hb_eq : b = ∑ i ∈ (DirectSum.decompose 𝒜 b).support,
          (DirectSum.decompose 𝒜 b i : R) := by
        simpa using (DirectSum.sum_support_decompose 𝒜 b).symm
      conv_lhs => rw [hb_eq, Finset.mul_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hmem : f * (DirectSum.decompose 𝒜 b i : R) ∈ 𝒜 (1 + i) :=
        SetLike.mul_mem_graded hf (DirectSum.decompose 𝒜 b i).property
      rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hmem,
        DirectSum.of_eq_of_ne _ _ _ (by omega : 0 ≠ 1 + i)]
      rfl
    have haI : a ∈ I := by
      rw [← hproj_a, ← huv, map_add, hproj_fb, add_zero]
      exact hI.mem_iff.mp huI 0
    have hsub0 : x.val - y.val = 0 := by
      change (x - y).val = 0
      rw [← hqa]
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr haI
    exact sub_eq_zero.mp hsub0
  exact (LinearEquiv.ofBijective proj hbij).symm.finrank_eq

omit [GradedAlgebra 𝒜] in
/-- Monotonicity of graded quotient dimensions under ideal inclusion `I ≤ J`. -/
theorem finrank_quotientPiece_anti {I J : Ideal R} (hIJ : I ≤ J) (m : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 J m) ≤
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m) := by
  have hrank := LinearMap.finrank_range_add_finrank_ker (quotientPieceProj 𝒜 hIJ m)
  rw [LinearMap.range_eq_top.mpr (quotientPieceProj_surjective 𝒜 hIJ m), finrank_top] at hrank
  omega

/-- One-step telescoping sum bound: if `I ⊔ span {f} ≤ J` with `f ∈ 𝒜 1` regular on `R ⧸ I`,
then `∑_{m=0}^M dim_k (R ⧸ J)_m ≤ dim_k (R ⧸ I)_M`. -/
theorem sum_finrank_quotientPiece_le_of_step
    {I J : Ideal R} (hI : I.IsHomogeneous 𝒜) {f : R} (hf : f ∈ 𝒜 1)
    (hreg : ∀ x : R, f * x ∈ I → x ∈ I) (hle : I ⊔ Ideal.span {f} ≤ J) (M : ℕ) :
    ∑ m ∈ Finset.range (M + 1),
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 J m) ≤
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I M) := by
  have hstep : ∑ m ∈ Finset.range (M + 1),
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (I ⊔ Ideal.span {f}) m) =
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I M) := by
    induction M with
    | zero =>
      simp [finrank_quotientPiece_add_span_singleton_zero 𝒜 hI hf]
    | succ M ih =>
      rw [Finset.sum_range_succ, ih, add_comm]
      exact finrank_quotientPiece_add_span_singleton 𝒜 hI hf hreg M
  rw [← hstep]
  exact Finset.sum_le_sum fun m _ ↦ finrank_quotientPiece_anti 𝒜 hle m

/-- Hockey-stick binomial sum: `∑_{k = m}^M (M - k + d).choose d = (M - m + d + 1).choose (d + 1)`
for `m ≤ M`. -/
private theorem sum_Icc_sub_choose (d m M : ℕ) (hmM : m ≤ M) :
    ∑ j ∈ Finset.Icc m M, (M - j + d).choose d = (M - m + (d + 1)).choose (d + 1) := by
  have hreidx : ∑ j ∈ Finset.Icc m M, (M - j + d).choose d =
      ∑ t ∈ Finset.range (M - m + 1), (t + d).choose d := by
    refine Finset.sum_nbij' (fun j ↦ M - j) (fun t ↦ M - t) ?_ ?_ ?_ ?_ ?_
    · intro j hj; rw [Finset.mem_Icc] at hj; rw [Finset.mem_range]; omega
    · intro t ht; rw [Finset.mem_range] at ht; rw [Finset.mem_Icc]; omega
    · intro j hj; rw [Finset.mem_Icc] at hj; omega
    · intro t ht; rw [Finset.mem_range] at ht; omega
    · intro j _; rfl
  rw [hreidx]
  simpa [add_comm, add_left_comm, add_assoc] using Nat.sum_range_add_choose (M - m) d

/-- Iterated `c`-step binomial-weighted sum bound from `c` telescoping inequalities. -/
theorem sum_choose_le_of_iterated_sum {c : ℕ} (hc : 1 ≤ c)
    (a : Fin (c + 1) → ℕ → ℕ)
    (hstep : ∀ j : Fin c, ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), a j.succ m ≤ a j.castSucc M) :
    ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1), (M - m + c - 1).choose (c - 1) * a (Fin.last c) m ≤
        a 0 M := by
  induction c with
  | zero => omega
  | succ c ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · intro M
      simpa using hstep ⟨0, Nat.zero_lt_one⟩ M
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      intro M
      let a' : Fin (c + 1) → ℕ → ℕ := fun j ↦ a j.castSucc
      have hstep' : ∀ j : Fin c, ∀ N : ℕ,
          ∑ m ∈ Finset.range (N + 1), a' j.succ m ≤ a' j.castSucc N :=
        fun j N ↦ hstep j.castSucc N
      have hprev := ih hc1 a' hstep' M
      have hlast : a' (Fin.last c) = a (Fin.last c).castSucc := rfl
      have h0 : a' 0 = a 0 := rfl
      rw [hlast, h0] at hprev
      have hsub : ∑ k ∈ Finset.range (M + 1),
            (M - k + c - 1).choose (c - 1) *
              (∑ m ∈ Finset.range (k + 1), a (Fin.last (c + 1)) m) ≤
            a 0 M := by
        refine (Finset.sum_le_sum fun k _ ↦ ?_).trans hprev
        exact Nat.mul_le_mul_left _ (hstep (Fin.last c) k)
      have hswap : ∑ k ∈ Finset.range (M + 1),
            (M - k + c - 1).choose (c - 1) *
              (∑ m ∈ Finset.range (k + 1), a (Fin.last (c + 1)) m) =
          ∑ m ∈ Finset.range (M + 1),
            (M - m + c).choose c * a (Fin.last (c + 1)) m := by
        calc ∑ k ∈ Finset.range (M + 1),
              (M - k + c - 1).choose (c - 1) *
                (∑ m ∈ Finset.range (k + 1), a (Fin.last (c + 1)) m)
            = ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (k + 1),
                (M - k + c - 1).choose (c - 1) * a (Fin.last (c + 1)) m := by
              refine Finset.sum_congr rfl fun k _ ↦ Finset.mul_sum _ _ _
          _ = ∑ k ∈ Finset.range (M + 1), ∑ m ∈ Finset.range (M + 1),
                if m ≤ k then (M - k + c - 1).choose (c - 1) * a (Fin.last (c + 1)) m else 0 := by
              refine Finset.sum_congr rfl fun k hk ↦ ?_
              have hkM : k ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
              rw [← Finset.sum_filter]
              refine Finset.sum_congr ?_ fun _ _ ↦ rfl
              ext m; simp only [Finset.mem_range, Finset.mem_filter]; omega
          _ = ∑ m ∈ Finset.range (M + 1), ∑ k ∈ Finset.range (M + 1),
                if m ≤ k then (M - k + c - 1).choose (c - 1) * a (Fin.last (c + 1)) m else 0 :=
              Finset.sum_comm
          _ = ∑ m ∈ Finset.range (M + 1),
                (∑ k ∈ Finset.Icc m M, (M - k + (c - 1)).choose (c - 1)) *
                  a (Fin.last (c + 1)) m := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_mul]
              refine Finset.sum_congr ?_ fun k _ ↦ by
                have hsub_eq : M - k + c - 1 = M - k + (c - 1) := by omega
                rw [hsub_eq]
              ext k; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Icc]; omega
          _ = ∑ m ∈ Finset.range (M + 1),
                (M - m + c).choose c * a (Fin.last (c + 1)) m := by
              refine Finset.sum_congr rfl fun m hm ↦ ?_
              have hmM : m ≤ M := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
              rw [sum_Icc_sub_choose (c - 1) m M hmM, show c - 1 + 1 = c by omega]
      simpa [hswap] using hsub

end GradedCutting

section HomogeneousFiltration

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]
  (𝒜 : ℕ → Submodule k R) [GradedAlgebra 𝒜] [IsNoetherianRing R] [∀ m, Module.Finite k (𝒜 m)]

omit [IsNoetherianRing R] [∀ m, Module.Finite k (𝒜 m)] in
/-- A proper homogeneous ideal `q` of an `ℕ`-graded ring is prime as soon as it satisfies the
prime property on homogeneous elements. -/
private theorem isPrime_of_homogeneous_mul {q : Ideal R} (hq : q.IsHomogeneous 𝒜)
    (hne : q ≠ ⊤)
    (hmul : ∀ (i j : ℕ) (a b : R), a ∈ 𝒜 i → b ∈ 𝒜 j → a * b ∈ q → a ∈ q ∨ b ∈ q) :
    q.IsPrime := by
  classical
  refine ⟨hne, fun {a b} hab ↦ ?_⟩
  by_contra hnot
  push Not at hnot
  rcases hnot with ⟨ha, hb⟩
  have hex : ∀ x : R, x ∉ q → ∃ i ∈ (DirectSum.decompose 𝒜 x).support,
      (DirectSum.decompose 𝒜 x i : R) ∉ q := by
    intro x hx
    by_contra hall
    push Not at hall
    apply hx
    rw [← DirectSum.sum_support_decompose 𝒜 x]
    exact q.sum_mem fun i hi ↦ hall i hi
  let Sa := (DirectSum.decompose 𝒜 a).support.filter fun i ↦
    (DirectSum.decompose 𝒜 a i : R) ∉ q
  let Sb := (DirectSum.decompose 𝒜 b).support.filter fun j ↦
    (DirectSum.decompose 𝒜 b j : R) ∉ q
  have hSa : Sa.Nonempty := by
    rcases hex a ha with ⟨i, hi, hiq⟩; exact ⟨i, Finset.mem_filter.mpr ⟨hi, hiq⟩⟩
  have hSb : Sb.Nonempty := by
    rcases hex b hb with ⟨j, hj, hjq⟩; exact ⟨j, Finset.mem_filter.mpr ⟨hj, hjq⟩⟩
  set i₀ := Sa.max' hSa
  set j₀ := Sb.max' hSb
  have hi₀_mem : i₀ ∈ Sa := Finset.max'_mem Sa hSa
  have hj₀_mem : j₀ ∈ Sb := Finset.max'_mem Sb hSb
  have ha_i₀ : (DirectSum.decompose 𝒜 a i₀ : R) ∉ q := (Finset.mem_filter.mp hi₀_mem).2
  have hb_j₀ : (DirectSum.decompose 𝒜 b j₀ : R) ∉ q := (Finset.mem_filter.mp hj₀_mem).2
  have ha_gt : ∀ i, i₀ < i → (DirectSum.decompose 𝒜 a i : R) ∈ q := by
    intro i hi
    by_contra hni
    by_cases his : i ∈ (DirectSum.decompose 𝒜 a).support
    · have : i ≤ i₀ := Finset.le_max' Sa i (Finset.mem_filter.mpr ⟨his, hni⟩)
      omega
    · have h0 : (DirectSum.decompose 𝒜 a i : R) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp his]; rfl
      exact hni (h0.symm ▸ q.zero_mem)
  have hb_gt : ∀ j, j₀ < j → (DirectSum.decompose 𝒜 b j : R) ∈ q := by
    intro j hj
    by_contra hnj
    by_cases hjs : j ∈ (DirectSum.decompose 𝒜 b).support
    · have : j ≤ j₀ := Finset.le_max' Sb j (Finset.mem_filter.mpr ⟨hjs, hnj⟩)
      omega
    · have h0 : (DirectSum.decompose 𝒜 b j : R) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hjs]; rfl
      exact hnj (h0.symm ▸ q.zero_mem)
  -- The degree `i₀ + j₀` component of `a * b` is congruent to `a_{i₀} * b_{j₀}` modulo `q`.
  have hcomp_mem : GradedRing.proj 𝒜 (i₀ + j₀) (a * b) ∈ q := hq.mem_iff.mp hab (i₀ + j₀)
  have hprod_expand : GradedRing.proj 𝒜 (i₀ + j₀) (a * b) =
      ∑ i ∈ (DirectSum.decompose 𝒜 a).support, ∑ j ∈ (DirectSum.decompose 𝒜 b).support,
        if i + j = i₀ + j₀ then
          (DirectSum.decompose 𝒜 a i : R) * (DirectSum.decompose 𝒜 b j : R)
        else 0 := by
    have ha_sum := (DirectSum.sum_support_decompose 𝒜 a).symm
    have hb_sum := (DirectSum.sum_support_decompose 𝒜 b).symm
    conv_lhs => rw [ha_sum, hb_sum, Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hmem : (DirectSum.decompose 𝒜 a i : R) * (DirectSum.decompose 𝒜 b j : R) ∈ 𝒜 (i + j) :=
      SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a i).property
        (DirectSum.decompose 𝒜 b j).property
    split_ifs with hij
    · rw [← hij, GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hmem]
    · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hmem,
        DirectSum.of_eq_of_ne _ _ _ (Ne.symm hij)]
      rfl
  have hdiff_mem : GradedRing.proj 𝒜 (i₀ + j₀) (a * b) -
      (DirectSum.decompose 𝒜 a i₀ : R) * (DirectSum.decompose 𝒜 b j₀ : R) ∈ q := by
    rw [hprod_expand]
    have hi₀_sup : i₀ ∈ (DirectSum.decompose 𝒜 a).support := (Finset.mem_filter.mp hi₀_mem).1
    have hj₀_sup : j₀ ∈ (DirectSum.decompose 𝒜 b).support := (Finset.mem_filter.mp hj₀_mem).1
    rw [← Finset.add_sum_erase _ _ hi₀_sup, ← Finset.add_sum_erase _ _ hj₀_sup]
    simp only [↓reduceIte, add_assoc, add_sub_cancel_left]
    refine q.add_mem (q.sum_mem fun j hj ↦ ?_) (q.sum_mem fun i hi ↦ q.sum_mem fun j _ ↦ ?_)
    · split_ifs with hij
      · have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
        omega
      · exact q.zero_mem
    · split_ifs with hij
      · have hne : i ≠ i₀ := (Finset.mem_erase.mp hi).1
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact q.mul_mem_left _ (hb_gt j (by omega))
        · exact q.mul_mem_right _ (ha_gt i hgt)
      · exact q.zero_mem
  have hprod_mem : (DirectSum.decompose 𝒜 a i₀ : R) * (DirectSum.decompose 𝒜 b j₀ : R) ∈ q := by
    have := q.sub_mem hcomp_mem hdiff_mem
    simpa using this
  rcases hmul i₀ j₀ _ _ (DirectSum.decompose 𝒜 a i₀).property (DirectSum.decompose 𝒜 b j₀).property
      hprod_mem with h1 | h2
  · exact ha_i₀ h1
  · exact hb_j₀ h2

omit [IsNoetherianRing R] [∀ m, Module.Finite k (𝒜 m)] in
/-- The colon ideal `(I : x)` of a homogeneous ideal `I` by a homogeneous element `x ∈ 𝒜 d` is
homogeneous. -/
private theorem isHomogeneous_colon_singleton {I : Ideal R} (hI : I.IsHomogeneous 𝒜)
    {d : ℕ} {x : R} (hx : x ∈ 𝒜 d) :
    (I.colon (Ideal.span {x})).IsHomogeneous 𝒜 := by
  classical
  intro i a ha
  rw [Submodule.mem_colon_span_singleton, smul_eq_mul] at ha ⊢
  have hmem : GradedRing.proj 𝒜 (i + d) (a * x) ∈ I := hI.mem_iff.mp ha (i + d)
  have heq : GradedRing.proj 𝒜 (i + d) (a * x) = (DirectSum.decompose 𝒜 a i : R) * x := by
    have ha_sum := (DirectSum.sum_support_decompose 𝒜 a).symm
    conv_lhs => rw [ha_sum, Finset.sum_mul, map_sum]
    have hterm : ∀ j : ℕ, GradedRing.proj 𝒜 (i + d) ((DirectSum.decompose 𝒜 a j : R) * x) =
        if j = i then (DirectSum.decompose 𝒜 a i : R) * x else 0 := by
      intro j
      have hjm : (DirectSum.decompose 𝒜 a j : R) * x ∈ 𝒜 (j + d) :=
        SetLike.mul_mem_graded (DirectSum.decompose 𝒜 a j).property hx
      split_ifs with hji
      · subst hji; rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 hjm]
      · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 hjm,
          DirectSum.of_eq_of_ne _ _ _ (by omega : i + d ≠ j + d)]
        rfl
    rw [Finset.sum_congr rfl fun j _ ↦ hterm j, Finset.sum_ite_eq']
    split_ifs with hi_sup
    · rfl
    · have h0 : (DirectSum.decompose 𝒜 a i : R) = 0 := by
        rw [DFinsupp.notMem_support_iff.mp hi_sup]; rfl
      simp [h0]
  rw [heq] at hmem
  exact hmem

omit [IsNoetherianRing R] in
/-- Graded dimension additivity along a single cyclic step `0 → (R ⧸ (J : x))(-d) → R ⧸ J →
R ⧸ (J ⊔ span {x}) → 0` for `x ∈ 𝒜 d`. -/
private theorem finrank_quotientPiece_colon_step {J : Ideal R} (hJ : J.IsHomogeneous 𝒜)
    {d : ℕ} {x : R} (hx : x ∈ 𝒜 d) (m : ℕ) :
    Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 J m) =
      (if d ≤ m then
        Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (J.colon (Ideal.span {x})) (m - d))
      else 0) +
      Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 (J ⊔ Ideal.span {x}) m) := by
  classical
  set q : Ideal R := J.colon (Ideal.span {x})
  set J' : Ideal R := J ⊔ Ideal.span {x}
  let projRing : R ⧸ J →ₐ[k] R ⧸ J' :=
    Ideal.Quotient.liftₐ J (Ideal.Quotient.mkₐ k J') fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_sup_left ha)
  let proj : TauCeti.GradedAlgebra.quotientPiece 𝒜 J m →ₗ[k]
      TauCeti.GradedAlgebra.quotientPiece 𝒜 J' m :=
    { toFun := fun y ↦
        ⟨projRing y.val, by
          rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.property with ⟨a, ha, hqa⟩
          refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J').mpr ⟨a, ha, ?_⟩
          rw [← hqa]; rfl⟩
      map_add' := fun y z ↦ Subtype.ext (map_add projRing y.val z.val)
      map_smul' := fun c y ↦ Subtype.ext (map_smul projRing c y.val) }
  have hsurj : Function.Surjective proj := by
    intro y
    rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J').mp y.property with ⟨a, ha, hqa⟩
    refine ⟨⟨Ideal.Quotient.mk J a,
      (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mpr ⟨a, ha, rfl⟩⟩, Subtype.ext ?_⟩
    exact hqa
  have hrank := LinearMap.finrank_range_add_finrank_ker proj
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top] at hrank
  rw [← hrank, add_comm]
  congr 1
  split_ifs with hdm
  · -- Define `mulX : R ⧸ q →ₗ[k] R ⧸ J` sending `[a] ↦ [x * a]`.
    let mulBase : R →ₗ[k] R ⧸ J :=
      (Ideal.Quotient.mkₐ k J).toLinearMap.comp (LinearMap.mulLeft k x)
    have hker_le : q.restrictScalars k ≤ LinearMap.ker mulBase := by
      intro a ha
      change Ideal.Quotient.mk J (x * a) = 0
      rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
      exact Submodule.mem_colon_span_singleton.mp ha
    let mulRing : R ⧸ q →ₗ[k] R ⧸ J := Submodule.liftQ (q.restrictScalars k) mulBase hker_le
    let mulX : TauCeti.GradedAlgebra.quotientPiece 𝒜 q (m - d) →ₗ[k] LinearMap.ker proj :=
      { toFun := fun y ↦
          ⟨⟨mulRing y.val, by
            rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 q).mp y.property with ⟨a, ha, hqa⟩
            refine (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mpr ⟨x * a, ?_, ?_⟩
            · have hm_eq : d + (m - d) = m := by omega
              exact hm_eq ▸ SetLike.mul_mem_graded hx ha
            · rw [← hqa]; rfl⟩, by
            rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 q).mp y.property with ⟨a, _, hqa⟩
            apply Subtype.ext
            change projRing (mulRing y.val) = 0
            rw [← hqa]
            change Ideal.Quotient.mk J' (x * a) = 0
            rw [Ideal.Quotient.eq_zero_iff_mem]
            exact Ideal.mem_sup_right
              (Ideal.mul_mem_right a _ (Ideal.subset_span (Set.mem_singleton x)))⟩
        map_add' := fun y z ↦ Subtype.ext (Subtype.ext (map_add mulRing y.val z.val))
        map_smul' := fun c y ↦ Subtype.ext (Subtype.ext (map_smul mulRing c y.val)) }
    have hbij : Function.Bijective mulX := by
      refine ⟨?_, ?_⟩
      · intro y₁ y₂ hEq
        apply Subtype.ext
        have h0 : mulRing (y₁.val - y₂.val) = 0 := by
          have := congrArg (fun z : LinearMap.ker proj ↦ z.val.val) hEq
          change mulRing y₁.val = mulRing y₂.val at this
          rw [map_sub, this, sub_self]
        obtain ⟨a, ha⟩ := Ideal.Quotient.mk_surjective (y₁.val - y₂.val)
        rw [← ha] at h0
        change Ideal.Quotient.mk J (x * a) = 0 at h0
        rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm] at h0
        have haq : a ∈ q := Submodule.mem_colon_span_singleton.mpr h0
        have hsub0 : y₁.val - y₂.val = 0 := by rw [← ha, Ideal.Quotient.eq_zero_iff_mem]; exact haq
        exact sub_eq_zero.mp hsub0
      · rintro ⟨y, hyker⟩
        rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.property with ⟨a, ha, hqa⟩
        have haJ' : a ∈ J' := by
          have h0 : projRing (Ideal.Quotient.mk J a) = 0 := by
            have := congrArg Subtype.val hyker
            simpa [proj, hqa] using this
          exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
        rw [Submodule.mem_sup] at haJ'
        rcases haJ' with ⟨u, huJ, v, hvx, huv⟩
        rw [Ideal.mem_span_singleton] at hvx
        rcases hvx with ⟨b, rfl⟩
        have hproj_a : GradedRing.proj 𝒜 m a = a := by
          rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
        have hproj_u : GradedRing.proj 𝒜 m u ∈ J := hJ.mem_iff.mp huJ m
        set b₀ : R := GradedRing.proj 𝒜 (m - d) b
        have hb₀_mem : b₀ ∈ 𝒜 (m - d) := by
          simp [b₀, GradedRing.proj_apply]
        have hproj_xb : GradedRing.proj 𝒜 m (x * b) = x * b₀ := by
          have hb_sum := (DirectSum.sum_support_decompose 𝒜 b).symm
          conv_lhs => rw [hb_sum, Finset.mul_sum, map_sum]
          have hterm : ∀ i : ℕ,
              GradedRing.proj 𝒜 m (x * (DirectSum.decompose 𝒜 b i : R)) =
                if i = m - d then x * b₀ else 0 := by
            intro i
            have him : x * (DirectSum.decompose 𝒜 b i : R) ∈ 𝒜 (d + i) :=
              SetLike.mul_mem_graded hx (DirectSum.decompose 𝒜 b i).property
            split_ifs with hid
            · subst hid
              have him' : x * (DirectSum.decompose 𝒜 b (m - d) : R) ∈ 𝒜 m := by
                convert him using 2
                omega
              rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 him']
              rfl
            · rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 him,
                DirectSum.of_eq_of_ne _ _ _ (by omega : m ≠ d + i)]
              rfl
          rw [Finset.sum_congr rfl fun i _ ↦ hterm i, Finset.sum_ite_eq']
          split_ifs with hsup
          · rfl
          · have hb0 : b₀ = 0 := by
              simp only [b₀, GradedRing.proj_apply]
              rw [DFinsupp.notMem_support_iff.mp hsup]; rfl
            simp [hb0]
        have ha_eq : a = GradedRing.proj 𝒜 m u + x * b₀ := by
          rw [← hproj_a, ← huv, map_add, hproj_xb]
        refine ⟨⟨Ideal.Quotient.mk q b₀,
          (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 q).mpr ⟨b₀, hb₀_mem, rfl⟩⟩, ?_⟩
        apply Subtype.ext; apply Subtype.ext
        change Ideal.Quotient.mk J (x * b₀) = y.val
        rw [← hqa, ha_eq, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr hproj_u, zero_add]
    exact (LinearEquiv.ofBijective mulX hbij).symm.finrank_eq
  · -- When `m < d`, `ker proj = ⊥`.
    have hker_bot : LinearMap.ker proj = ⊥ := by
      rw [eq_bot_iff]
      intro y hy
      rw [Submodule.mem_bot]
      apply Subtype.ext
      rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 J).mp y.property with ⟨a, ha, hqa⟩
      have haJ' : a ∈ J' := by
        have h0 : projRing (Ideal.Quotient.mk J a) = 0 := by
          have := congrArg Subtype.val hy
          simpa [proj, hqa] using this
        exact (Ideal.Quotient.eq_zero_iff_mem).mp h0
      rw [Submodule.mem_sup] at haJ'
      rcases haJ' with ⟨u, huJ, v, hvx, huv⟩
      rw [Ideal.mem_span_singleton] at hvx
      rcases hvx with ⟨b, rfl⟩
      have hproj_a : GradedRing.proj 𝒜 m a = a := by
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem_same 𝒜 ha]
      have hproj_xb : GradedRing.proj 𝒜 m (x * b) = 0 := by
        have hb_sum := (DirectSum.sum_support_decompose 𝒜 b).symm
        conv_lhs => rw [hb_sum, Finset.mul_sum, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        have him : x * (DirectSum.decompose 𝒜 b i : R) ∈ 𝒜 (d + i) :=
          SetLike.mul_mem_graded hx (DirectSum.decompose 𝒜 b i).property
        rw [GradedRing.proj_apply, DirectSum.decompose_of_mem 𝒜 him,
          DirectSum.of_eq_of_ne _ _ _ (by omega : m ≠ d + i)]
        rfl
      have haJ : a ∈ J := by
        rw [← hproj_a, ← huv, map_add, hproj_xb, add_zero]
        exact hJ.mem_iff.mp huJ m
      rw [← hqa]
      change Ideal.Quotient.mk J a = 0
      exact (Ideal.Quotient.eq_zero_iff_mem).mpr haJ
    rw [hker_bot, finrank_bot]

omit [IsNoetherianRing R] in
/-- Length of `(R ⧸ q)_p` over `R_p` is `1` when `q = p` and `0` when `q ≰ p` (for prime `p`). -/
private theorem length_localized_quotient_prime (p q : Ideal R) [p.IsPrime] :
    (q = p → Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ q)) = 1) ∧
    (¬ q ≤ p → Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ q)) = 0) := by
  constructor
  · rintro rfl
    -- `(R ⧸ q)_q` is isomorphic as an `R_q`-module to `R_q ⧸ m_q`, which is a 1-dim field.
    let mk_loc : Localization.AtPrime q →ₗ[Localization.AtPrime q]
        LocalizedModule q.primeCompl (R ⧸ q) :=
      { toFun := fun z ↦ z • LocalizedModule.mk (1 : R ⧸ q) 1
        map_add' := fun z₁ z₂ ↦ add_smul z₁ z₂ _
        map_smul' := fun c z ↦ by
          change (c * z) • LocalizedModule.mk (1 : R ⧸ q) 1 =
            c • z • LocalizedModule.mk (1 : R ⧸ q) 1
          exact mul_smul c z _ }
    have hsurj : Function.Surjective mk_loc := by
      intro w
      induction w using LocalizedModule.induction_on with
      | h y s =>
        obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
        refine ⟨Localization.mk a s, ?_⟩
        change (Localization.mk a s : Localization.AtPrime q) •
            LocalizedModule.mk (1 : R ⧸ q) 1 = LocalizedModule.mk (Ideal.Quotient.mk q a) s
        rw [LocalizedModule.mk_smul_mk]
        simp [Algebra.smul_def]
    have hker : LinearMap.ker mk_loc = IsLocalRing.maximalIdeal (Localization.AtPrime q) := by
      ext z
      rw [LinearMap.mem_ker]
      obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective q.primeCompl z
      rw [IsLocalization.AtPrime.mk'_mem_maximal_iff (Localization.AtPrime q) q a s]
      change (IsLocalization.mk' (Localization.AtPrime q) a s) •
          LocalizedModule.mk (1 : R ⧸ q) (1 : q.primeCompl) = 0 ↔ a ∈ q
      rw [← Localization.mk_eq_mk', LocalizedModule.mk_smul_mk]
      simp only [Algebra.smul_def, mul_one]
      rw [show (0 : LocalizedModule q.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
        (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
      constructor
      · rintro ⟨u, hu⟩
        simp only [one_smul, smul_zero, Submonoid.smul_def, Algebra.smul_def] at hu
        change Ideal.Quotient.mk q (u : R) * Ideal.Quotient.mk q a = 0 at hu
        rw [← map_mul, Ideal.Quotient.eq_zero_iff_mem] at hu
        exact (‹q.IsPrime›.mem_or_mem hu).resolve_left u.property
      · intro haq
        refine ⟨1, ?_⟩
        simp only [one_smul, smul_zero]
        have : Ideal.Quotient.mk q a = 0 := (Ideal.Quotient.eq_zero_iff_mem).mpr haq
        simpa [Algebra.smul_def] using this
    let e := (LinearMap.quotKerEquivOfSurjective mk_loc hsurj).symm.trans
      (Submodule.quotEquivOfEq _ _ hker)
    rw [e.length_eq]
    have hmax : (IsLocalRing.maximalIdeal (Localization.AtPrime q)).IsMaximal :=
      IsLocalRing.maximalIdeal.isMaximal _
    have hsimple : IsSimpleModule (Localization.AtPrime q)
        (Localization.AtPrime q ⧸ IsLocalRing.maximalIdeal (Localization.AtPrime q)) := by
      rw [isSimpleModule_iff_quot_maximal]
      exact ⟨IsLocalRing.maximalIdeal _, hmax, ⟨LinearEquiv.refl _ _⟩⟩
    exact Module.length_eq_one_iff.mpr hsimple
  · intro hnot
    have hsub : Subsingleton (LocalizedModule p.primeCompl (R ⧸ q)) := by
      rw [subsingleton_iff]
      intro w₁ w₂
      obtain ⟨s, hsq, hsnot⟩ := not_le_iff_exists_mem_notMem.mp hnot
      have h0 : ∀ w : LocalizedModule p.primeCompl (R ⧸ q), w = 0 := fun w ↦ by
        induction w using LocalizedModule.induction_on with
        | h y t =>
          rw [show (0 : LocalizedModule p.primeCompl (R ⧸ q)) = LocalizedModule.mk 0 1 from
            (LocalizedModule.zero_mk 1).symm, LocalizedModule.mk_eq]
          refine ⟨⟨s, hsnot⟩, ?_⟩
          simp only [one_smul, smul_zero]
          obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
          change Ideal.Quotient.mk q (s * a) = 0
          rw [Ideal.Quotient.eq_zero_iff_mem]
          exact q.mul_mem_right a hsq
      rw [h0 w₁, h0 w₂]
    exact Module.length_eq_zero

omit [IsNoetherianRing R] in
/-- Localized length additivity along a single cyclic step `0 → R ⧸ (J : x) → R ⧸ J →
R ⧸ (J ⊔ span {x}) → 0`. -/
private theorem length_localized_colon_step (p J : Ideal R) [p.IsPrime] (x : R) :
    Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ J)) =
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ J.colon (Ideal.span {x}))) +
      Module.length (Localization.AtPrime p)
        (LocalizedModule p.primeCompl (R ⧸ (J ⊔ Ideal.span {x}))) := by
  set q : Ideal R := J.colon (Ideal.span {x})
  set J' : Ideal R := J ⊔ Ideal.span {x}
  let mulBase : R →ₗ[R] R ⧸ J :=
    (Ideal.Quotient.mkₐ R J).toLinearMap.comp (LinearMap.mulLeft R x)
  have hker_le : q ≤ LinearMap.ker mulBase := by
    intro a ha
    change Ideal.Quotient.mk J (x * a) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm]
    exact Submodule.mem_colon_span_singleton.mp ha
  let f : R ⧸ q →ₗ[R] R ⧸ J := Submodule.liftQ q mulBase hker_le
  let g : R ⧸ J →ₗ[R] R ⧸ J' :=
    (Ideal.Quotient.liftₐ J (Ideal.Quotient.mkₐ R J') fun a ha ↦
      (Ideal.Quotient.eq_zero_iff_mem).mpr (Ideal.mem_sup_left ha)).toLinearMap
  have hf_inj : Function.Injective f := by
    rw [injective_iff_map_eq_zero]
    intro y hy
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    change Ideal.Quotient.mk J (x * a) = 0 at hy
    rw [Ideal.Quotient.eq_zero_iff_mem, mul_comm] at hy
    exact (Ideal.Quotient.eq_zero_iff_mem).mpr (Submodule.mem_colon_span_singleton.mpr hy)
  have hg_surj : Function.Surjective g := by
    intro y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    exact ⟨Ideal.Quotient.mk J a, rfl⟩
  have hex : Function.Exact f g := by
    rw [LinearMap.exact_iff]
    ext y
    obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective y
    simp only [LinearMap.mem_ker, LinearMap.mem_range]
    change Ideal.Quotient.mk J' a = 0 ↔ ∃ z, f z = Ideal.Quotient.mk J a
    rw [Ideal.Quotient.eq_zero_iff_mem, Submodule.mem_sup]
    constructor
    · rintro ⟨u, huJ, v, hvx, huv⟩
      rw [Ideal.mem_span_singleton] at hvx
      rcases hvx with ⟨b, rfl⟩
      refine ⟨Ideal.Quotient.mk q b, ?_⟩
      change Ideal.Quotient.mk J (x * b) = Ideal.Quotient.mk J a
      rw [← huv, map_add, (Ideal.Quotient.eq_zero_iff_mem).mpr huJ, zero_add]
    · rintro ⟨z, hz⟩
      obtain ⟨b, rfl⟩ := Ideal.Quotient.mk_surjective z
      change Ideal.Quotient.mk J (x * b) = Ideal.Quotient.mk J a at hz
      have hsub : a - x * b ∈ J := by
        rw [← Ideal.Quotient.eq_zero_iff_mem, map_sub, hz, sub_self]
      refine ⟨a - x * b, hsub, x * b,
        Ideal.mul_mem_right b _ (Ideal.subset_span (Set.mem_singleton x)), by abel⟩
  let fL : LocalizedModule p.primeCompl (R ⧸ q) →ₗ[Localization.AtPrime p]
      LocalizedModule p.primeCompl (R ⧸ J) :=
    (LocalizedModule.map p.primeCompl f).extendScalarsOfIsLocalization p.primeCompl
      (Localization.AtPrime p)
  let gL : LocalizedModule p.primeCompl (R ⧸ J) →ₗ[Localization.AtPrime p]
      LocalizedModule p.primeCompl (R ⧸ J') :=
    (LocalizedModule.map p.primeCompl g).extendScalarsOfIsLocalization p.primeCompl
      (Localization.AtPrime p)
  have hfL_inj : Function.Injective fL := LocalizedModule.map_injective p.primeCompl f hf_inj
  have hgL_surj : Function.Surjective gL := LocalizedModule.map_surjective p.primeCompl g hg_surj
  have hexL : Function.Exact fL gL := LocalizedModule.map_exact p.primeCompl f g hex
  exact Module.length_eq_add_of_exact fL gL hfL_inj hgL_surj hexL

/-- Homogeneous prime filtration of `R ⧸ I` for any homogeneous ideal `I` of a Noetherian
`ℕ`-graded `k`-algebra `R`. Every minimal prime `p` of `I` appears at least
`Module.length R_p (R ⧸ I)_p` times in the filtration. -/
theorem exists_homogeneous_prime_filtration {I : Ideal R} (hI : I.IsHomogeneous 𝒜) :
    ∃ L : List (Ideal R × ℕ),
      (∀ q ∈ L, q.1.IsPrime ∧ q.1.IsHomogeneous 𝒜 ∧ I ≤ q.1) ∧
      (∀ m : ℕ, Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 I m) =
        (L.map fun q ↦
          if q.2 ≤ m then
            Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 q.1 (m - q.2))
          else 0).sum) ∧
      (∀ (p : Ideal R) [p.IsPrime], p ∈ I.minimalPrimes →
        Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ I)) ≤
          ((L.filter fun q ↦ q.1 = p).length : ℕ∞)) := by
  classical
  -- Stronger inductive statement over all homogeneous ideals `J` (well-founded by `>`).
  suffices hmain : ∀ J : Ideal R, J.IsHomogeneous 𝒜 →
      ∃ L : List (Ideal R × ℕ),
        (∀ q ∈ L, q.1.IsPrime ∧ q.1.IsHomogeneous 𝒜 ∧ J ≤ q.1) ∧
        (∀ m : ℕ, Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 J m) =
          (L.map fun q ↦
            if q.2 ≤ m then
              Module.finrank k (TauCeti.GradedAlgebra.quotientPiece 𝒜 q.1 (m - q.2))
            else 0).sum) ∧
        (∀ (p : Ideal R) [p.IsPrime], J ≤ p → (∀ q ∈ L, q.1 ≤ p → q.1 = p) →
          Module.length (Localization.AtPrime p) (LocalizedModule p.primeCompl (R ⧸ J)) ≤
            ((L.filter fun q ↦ q.1 = p).length : ℕ∞)) by
    obtain ⟨L, hL1, hL2, hL3⟩ := hmain I hI
    refine ⟨L, hL1, hL2, fun p _ hp ↦ ?_⟩
    refine hL3 p hp.1.2 fun q hq hqp ↦ ?_
    exact le_antisymm hqp (hp.2 ⟨(hL1 q hq).1, (hL1 q hq).2.2⟩ hqp)
  intro J
  induction J using WellFoundedGT.induction with
  | ind J ih =>
  intro hJ
  by_cases htop : J = ⊤
  · subst htop
    refine ⟨[], by simp, fun m ↦ ?_, fun p _ hle _ ↦ ?_⟩
    · have hbot : TauCeti.GradedAlgebra.quotientPiece 𝒜 (⊤ : Ideal R) m = ⊥ := by
        rw [eq_bot_iff]
        rintro y hy
        rw [Submodule.mem_bot]
        rcases (TauCeti.GradedAlgebra.mem_quotientPiece_iff 𝒜 (⊤ : Ideal R)).mp hy with
          ⟨a, _, rfl⟩
        exact (Ideal.Quotient.eq_zero_iff_mem).mpr Submodule.mem_top
      rw [hbot, finrank_bot]; simp
    · exact False.elim (‹p.IsPrime›.ne_top (top_le_iff.mp hle))
  -- Since `J ≠ ⊤`, there exists a homogeneous element `x ∉ J`.
  have hex_hom : ∃ (d : ℕ) (x : R), x ∈ 𝒜 d ∧ x ∉ J := by
    by_contra hall
    push Not at hall
    apply htop
    rw [eq_top_iff]
    intro a _
    rw [← DirectSum.sum_support_decompose 𝒜 a]
    exact J.sum_mem fun d _ ↦ hall d _ (DirectSum.decompose 𝒜 a d).property
  let S : Set (Ideal R) :=
    {q | ∃ (d : ℕ) (x : R), x ∈ 𝒜 d ∧ x ∉ J ∧ q = J.colon (Ideal.span {x})}
  have hSne : S.Nonempty := by
    rcases hex_hom with ⟨d, x, hxd, hxJ⟩
    exact ⟨J.colon (Ideal.span {x}), d, x, hxd, hxJ, rfl⟩
  obtain ⟨q, hqS, hqmax⟩ := set_has_maximal_iff_noetherian.mpr inferInstance S hSne
  rcases hqS with ⟨d, x, hxd, hxJ, rfl⟩
  set q : Ideal R := J.colon (Ideal.span {x})
  have hq_hom : q.IsHomogeneous 𝒜 := isHomogeneous_colon_singleton 𝒜 hJ hxd
  have hJ_le_q : J ≤ q := fun a ha ↦
    Submodule.mem_colon_span_singleton.mpr (by simpa [smul_eq_mul] using J.mul_mem_right x ha)
  have hq_ne_top : q ≠ ⊤ := by
    intro h1
    have : (1 : R) ∈ q := h1 ▸ Submodule.mem_top
    rw [Submodule.mem_colon_span_singleton, one_smul] at this
    exact hxJ this
  have hq_prime : q.IsPrime := by
    refine isPrime_of_homogeneous_mul 𝒜 hq_hom hq_ne_top fun i j a b ha hb hab ↦ ?_
    by_contra hnot
    push Not at hnot
    rcases hnot with ⟨haq, hbq⟩
    have hax_not : a * x ∉ J := fun h ↦ haq (Submodule.mem_colon_span_singleton.mpr h)
    have hax_mem : a * x ∈ 𝒜 (i + d) := SetLike.mul_mem_graded ha hxd
    have hle : q ≤ J.colon (Ideal.span {a * x}) := by
      intro c hc
      rw [Submodule.mem_colon_span_singleton, smul_eq_mul] at hc ⊢
      rw [show c * (a * x) = a * (c * x) by ring]
      exact J.mul_mem_left a hc
    have hmemS : J.colon (Ideal.span {a * x}) ∈ S := ⟨i + d, a * x, hax_mem, hax_not, rfl⟩
    have heq : q = J.colon (Ideal.span {a * x}) := eq_of_le_of_not_lt hle (hqmax _ hmemS)
    have hb_in : b ∈ J.colon (Ideal.span {a * x}) := by
      rw [Submodule.mem_colon_span_singleton, smul_eq_mul, show b * (a * x) = (a * b) * x by ring]
      exact Submodule.mem_colon_span_singleton.mp hab
    exact hbq (heq.symm ▸ hb_in)
  set J' : Ideal R := J ⊔ Ideal.span {x}
  have hJ_lt : J < J' := lt_of_le_of_ne le_sup_left fun heq ↦
    hxJ (heq.symm ▸ Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton x)))
  have hJ'_hom : J'.IsHomogeneous 𝒜 := by
    refine Ideal.IsHomogeneous.sup hJ ?_
    exact Ideal.homogeneous_span 𝒜 _ fun y hy ↦ by
      rcases Set.mem_singleton_iff.mp hy with rfl
      exact ⟨d, hxd⟩
  obtain ⟨L', hL'1, hL'2, hL'3⟩ := ih J' hJ_lt hJ'_hom
  refine ⟨(q, d) :: L', ?_, ?_, ?_⟩
  · intro r hr
    rcases List.mem_cons.mp hr with rfl | hr'
    · exact ⟨hq_prime, hq_hom, hJ_le_q⟩
    · have h := hL'1 r hr'
      exact ⟨h.1, h.2.1, le_sup_left.trans h.2.2⟩
  · intro m
    rw [List.map_cons, List.sum_cons, ← hL'2 m]
    exact finrank_quotientPiece_colon_step 𝒜 hJ hxd m
  · intro p _ hJp hmin
    rw [length_localized_colon_step p J x]
    by_cases hqp : q ≤ p
    · have hqeq : q = p := hmin (q, d) (List.mem_cons_self ..) hqp
      have hlen1 : Module.length (Localization.AtPrime p)
          (LocalizedModule p.primeCompl (R ⧸ q)) = 1 :=
        (length_localized_quotient_prime p q).1 hqeq
      by_cases hJ'p : J' ≤ p
      · have hlen2 := hL'3 p hJ'p fun r hr hrp ↦ hmin r (List.mem_cons_of_mem _ hr) hrp
        rw [List.filter_cons_of_pos (by simp [hqeq]), List.length_cons, Nat.cast_add, Nat.cast_one,
          hlen1, add_comm]
        exact add_le_add hlen2 le_rfl
      · have hlen2 : Module.length (Localization.AtPrime p)
            (LocalizedModule p.primeCompl (R ⧸ J')) = 0 :=
          (length_localized_quotient_prime p J').2 hJ'p
        rw [List.filter_cons_of_pos (by simp [hqeq]), List.length_cons, Nat.cast_add, Nat.cast_one,
          hlen1, hlen2, add_zero]
        exact le_add_self
    · have hlen1 : Module.length (Localization.AtPrime p)
          (LocalizedModule p.primeCompl (R ⧸ q)) = 0 :=
        (length_localized_quotient_prime p q).2 hqp
      have hxp : x ∈ p := by
        obtain ⟨a, haq, hap⟩ := not_le_iff_exists_mem_notMem.mp hqp
        have hax : a * x ∈ p := hJp (Submodule.mem_colon_span_singleton.mp haq)
        exact (‹p.IsPrime›.mem_or_mem hax).resolve_left hap
      have hJ'p : J' ≤ p := sup_le hJp (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hxp))
      have hlen2 := hL'3 p hJ'p fun r hr hrp ↦ hmin r (List.mem_cons_of_mem _ hr) hrp
      have hne : q ≠ p := fun h ↦ hqp h.le
      rw [List.filter_cons_of_neg (by simp [hne]), hlen1, zero_add]
      exact hlen2

end HomogeneousFiltration

section AsymptoticExtraction

/-- Exact Chu–Vandermonde identity for upper-index shifted binomial sums:
`∑_{j = 0}^N (N - j + c - 1).choose (c - 1) * (j + d).choose d = (N + c + d).choose (c + d)`
for `1 ≤ c`. -/
theorem sum_choose_mul_choose {c : ℕ} (hc : 1 ≤ c) (d N : ℕ) :
    ∑ j ∈ Finset.range (N + 1), (N - j + c - 1).choose (c - 1) * (j + d).choose d =
      (N + c + d).choose (c + d) := by
  induction c generalizing d N with
  | zero => omega
  | succ c ih =>
    rcases eq_or_ne c 0 with rfl | hc0
    · simpa [add_comm, add_left_comm, add_assoc] using Nat.sum_range_add_choose N d
    · have hc1 : 1 ≤ c := Nat.pos_of_ne_zero hc0
      have houter : ∑ k ∈ Finset.range (N + 1), (k + c + d).choose (c + d) =
          (N + (c + 1) + d).choose (c + 1 + d) := by
        simpa [add_comm, add_left_comm, add_assoc] using Nat.sum_range_add_choose N (c + d)
      rw [← houter]
      calc ∑ j ∈ Finset.range (N + 1), (N - j + c).choose c * (j + d).choose d
          = ∑ j ∈ Finset.range (N + 1),
              (∑ k ∈ Finset.Icc j N, (N - k + (c - 1)).choose (c - 1)) * (j + d).choose d := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            have hjN : j ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
            rw [sum_Icc_sub_choose (c - 1) j N hjN, show c - 1 + 1 = c by omega]
        _ = ∑ j ∈ Finset.range (N + 1), ∑ k ∈ Finset.range (N + 1),
              if j ≤ k then (N - k + (c - 1)).choose (c - 1) * (j + d).choose d else 0 := by
            refine Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.sum_mul, ← Finset.sum_filter]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext k; simp only [Finset.mem_Icc, Finset.mem_filter, Finset.mem_range]; omega
        _ = ∑ k ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (N + 1),
              if j ≤ k then (N - k + (c - 1)).choose (c - 1) * (j + d).choose d else 0 :=
            Finset.sum_comm
        _ = ∑ k ∈ Finset.range (N + 1),
              (N - k + (c - 1)).choose (c - 1) *
                (∑ j ∈ Finset.range (k + 1), (j + d).choose d) := by
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            have hkN : k ≤ N := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
            rw [← Finset.sum_filter, Finset.mul_sum]
            refine Finset.sum_congr ?_ fun _ _ ↦ rfl
            ext j; simp only [Finset.mem_filter, Finset.mem_range]; omega
        _ = ∑ k ∈ Finset.range (N + 1),
              (N - k + c - 1).choose (c - 1) * (k + (d + 1)).choose (d + 1) := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [show N - k + (c - 1) = N - k + c - 1 by omega]
            congr 1
            simpa [add_comm, add_left_comm, add_assoc] using Nat.sum_range_add_choose k d
        _ = (N + c + (d + 1)).choose (c + (d + 1)) := ih hc1 (d + 1) N
        _ = (N + (c + 1) + d).choose (c + 1 + d) := by
            have h1 : N + c + (d + 1) = N + (c + 1) + d := by omega
            have h2 : c + (d + 1) = c + 1 + d := by omega
            rw [h1, h2]
        _ = ∑ k ∈ Finset.range (N + 1), (k + c + d).choose (c + d) := houter.symm

/-- Asymptotic limit `(N + k).choose k / N ^ k → 1 / k!` as `N → ∞`. -/
theorem tendsto_choose_add_div_pow (k : ℕ) :
    Tendsto (fun N : ℕ ↦ ((N + k).choose k : ℝ) / (N : ℝ) ^ k) atTop
      (nhds (1 / (k.factorial : ℝ))) := by
  have hfact : ∀ N : ℕ, ((N + k).choose k : ℝ) =
      (∏ i ∈ Finset.range k, ((N : ℝ) + (i + 1 : ℝ))) / (k.factorial : ℝ) := by
    intro N
    have hnat : (N + k).choose k * k.factorial = (N + k).descFactorial k := by
      rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    have hprod : (N + k).descFactorial k = ∏ i ∈ Finset.range k, (N + i + 1) := by
      rw [Nat.descFactorial_eq_prod_range]
      refine Finset.prod_nbij' (fun i ↦ k - 1 - i) (fun j ↦ k - 1 - j) ?_ ?_ ?_ ?_ ?_
      · intro i hi; rw [Finset.mem_range] at hi ⊢; omega
      · intro j hj; rw [Finset.mem_range] at hj ⊢; omega
      · intro i hi; rw [Finset.mem_range] at hi; omega
      · intro j hj; rw [Finset.mem_range] at hj; omega
      · intro i hi; rw [Finset.mem_range] at hi; omega
    have hR : ((N + k).choose k : ℝ) * (k.factorial : ℝ) =
        ∏ i ∈ Finset.range k, ((N : ℝ) + (i + 1 : ℝ)) := by
      have := congrArg (Nat.cast (R := ℝ)) (hnat.trans hprod)
      push_cast at this
      simpa [add_assoc] using this
    exact eq_div_of_mul_eq (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)) hR
  have hlim_factor : ∀ i ∈ Finset.range k,
      Tendsto (fun N : ℕ ↦ ((N : ℝ) + (i + 1 : ℝ)) / (N : ℝ)) atTop (nhds 1) := by
    intro i _
    have hinv : Tendsto (fun N : ℕ ↦ (i + 1 : ℝ) / (N : ℝ)) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    have hadd := hinv.const_add (1 : ℝ)
    rw [add_zero] at hadd
    refine hadd.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN0 : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hN0]
  have hprod_lim : Tendsto (fun N : ℕ ↦
      ∏ i ∈ Finset.range k, (((N : ℝ) + (i + 1 : ℝ)) / (N : ℝ))) atTop (nhds 1) := by
    simpa using tendsto_finsetProd (Finset.range k) hlim_factor
  have hdiv_lim : Tendsto (fun N : ℕ ↦
      (∏ i ∈ Finset.range k, (((N : ℝ) + (i + 1 : ℝ)) / (N : ℝ))) / (k.factorial : ℝ))
      atTop (nhds (1 / (k.factorial : ℝ))) :=
    hprod_lim.div_const _
  refine hdiv_lim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with N hN
  rw [hfact N, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_div, mul_comm,
    ← div_div]

/-- Asymptotic beta-sum extraction: if `∑_{m=0}^M (M - m + c - 1).choose (c - 1) * f(m) ≤ u(M)`
with `u(M) / M^(c+d) → C₂`, and eventually `v(m - D_max) ≤ f(m)` with `v(m) / m^d → C₁`, then
`C₁ * d! / (c + d)! ≤ C₂`. -/
theorem leading_coeff_le_of_sum_choose_le {c d D_max : ℕ} (hc : 1 ≤ c)
    {C₁ C₂ : ℝ}
    {f : ℕ → ℕ} {u v : ℕ → ℝ}
    (hsum : ∀ M : ℕ,
      ∑ m ∈ Finset.range (M + 1),
          ((M - m + c - 1).choose (c - 1) : ℝ) * (f m : ℝ) ≤ u M)
    (hu : Tendsto (fun M : ℕ ↦ u M / (M : ℝ) ^ (c + d)) atTop (nhds C₂))
    (hlow : ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m → v (m - D_max) ≤ (f m : ℝ))
    (hv : Tendsto (fun m : ℕ ↦ v m / (m : ℝ) ^ d) atTop (nhds C₁)) :
    C₁ * (d.factorial : ℝ) / ((c + d).factorial : ℝ) ≤ C₂ := by
  -- Prove `(C₁ - ε) * d! / (c + d)! ≤ C₂` for every `ε > 0`.
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  have hfact_pos : 0 < ((c + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  have hdfact_pos : 0 < (d.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
  set δ : ℝ := ε * ((c + d).factorial : ℝ) / (d.factorial : ℝ)
  have hδ_pos : 0 < δ := by positivity
  by_cases hsmall : C₁ ≤ δ
  · have hC2_nonneg : 0 ≤ C₂ := by
      refine ge_of_tendsto hu ?_
      filter_upwards [eventually_ge_atTop 1] with M hM
      have h0 : (0 : ℝ) ≤ u M :=
        le_trans (Finset.sum_nonneg fun m _ ↦ by positivity) (hsum M)
      exact div_nonneg h0 (by positivity)
    have h1 : C₁ * (d.factorial : ℝ) / ((c + d).factorial : ℝ) ≤ ε := by
      rw [div_le_iff₀ hfact_pos]
      have : δ * (d.factorial : ℝ) = ε * ((c + d).factorial : ℝ) := by
        dsimp only [δ]; field_simp [hdfact_pos.ne']
      nlinarith
    linarith
  push Not at hsmall
  set γ : ℝ := C₁ - δ
  have hγ_pos : 0 < γ := by linarith
  -- Eventually `γ * d! * (j + d).choose d ≤ v j`.
  have hratio : Tendsto (fun j : ℕ ↦
      v j / ((d.factorial : ℝ) * ((j + d).choose d : ℝ))) atTop (nhds C₁) := by
    have h1 := tendsto_choose_add_div_pow d
    have h2 : Tendsto (fun j : ℕ ↦
        (d.factorial : ℝ) * (((j + d).choose d : ℝ) / (j : ℝ) ^ d)) atTop (nhds 1) := by
      have h := h1.const_mul (d.factorial : ℝ)
      rwa [mul_one_div_cancel hdfact_pos.ne'] at h
    have h3 := hv.div h2 one_ne_zero
    rw [div_one] at h3
    refine h3.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with j hj
    dsimp only [Pi.div_apply]
    have hj0 : (j : ℝ) ^ d ≠ 0 := pow_ne_zero d (Nat.cast_ne_zero.mpr (by omega))
    have hch0 : ((j + d).choose d : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.choose_pos (by omega)).ne'
    field_simp [hj0, hch0, hdfact_pos.ne']
  obtain ⟨m₁, hm₁⟩ := Filter.eventually_atTop.mp
    (hratio.eventually (Ioi_mem_nhds (show γ < C₁ by linarith)))
  rcases hlow with ⟨m₀, hm₀⟩
  set K : ℕ := max m₀ (m₁ + D_max) + D_max
  -- For `M ≥ K`, shift the sum to `j = m - D_max` over `j ∈ [K - D_max, M - D_max]`.
  set B_tail : ℕ := K - D_max
  have hlower_M : ∀ M : ℕ, K ≤ M →
      γ * (d.factorial : ℝ) *
        ((((M - D_max + c + d).choose (c + d) : ℝ) -
          ∑ j ∈ Finset.range B_tail,
            (((M - D_max) - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ))) ≤ u M := by
    intro M hKM
    set N : ℕ := M - D_max
    have hBN : B_tail ≤ N := by omega
    have hsplit : ∑ j ∈ Finset.range (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ) =
        (∑ j ∈ Finset.range B_tail,
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ)) +
        (∑ j ∈ Finset.Ico B_tail (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ)) :=
      (Finset.sum_range_add_sum_Ico _ (by omega)).symm
    have hcv : ∑ j ∈ Finset.range (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ) =
        ((N + c + d).choose (c + d) : ℝ) := by
      exact_mod_cast sum_choose_mul_choose hc d N
    have hIco : ((N + c + d).choose (c + d) : ℝ) -
        ∑ j ∈ Finset.range B_tail,
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ) =
        ∑ j ∈ Finset.Ico B_tail (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ) := by linarith
    rw [hIco, Finset.mul_sum]
    have hstep1 : ∑ j ∈ Finset.Ico B_tail (N + 1),
          γ * (d.factorial : ℝ) *
            (((N - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ)) ≤
        ∑ j ∈ Finset.Ico B_tail (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * (f (j + D_max) : ℝ) := by
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [Finset.mem_Ico] at hj
      have hj1 : m₁ ≤ j := by omega
      have hjm0 : m₀ ≤ j + D_max := by omega
      have hv_ge : γ * (d.factorial : ℝ) * ((j + d).choose d : ℝ) ≤ v j := by
        have hpos : 0 < (d.factorial : ℝ) * ((j + d).choose d : ℝ) := by
          have := Nat.choose_pos (show d ≤ j + d by omega)
          positivity
        have hlt := hm₁ j hj1
        have hle := (lt_div_iff₀ hpos).mp hlt
        linarith
      have hf_ge : v j ≤ (f (j + D_max) : ℝ) := by
        simpa [Nat.add_sub_cancel] using hm₀ (j + D_max) hjm0
      have hch_nn : (0 : ℝ) ≤ ((N - j + c - 1).choose (c - 1) : ℝ) := Nat.cast_nonneg _
      nlinarith
    refine hstep1.trans ?_
    -- Reindex `m = j + D_max` as a sub-sum of `Finset.range (M + 1)`.
    have hreidx : ∑ j ∈ Finset.Ico B_tail (N + 1),
          ((N - j + c - 1).choose (c - 1) : ℝ) * (f (j + D_max) : ℝ) =
        ∑ m ∈ Finset.Ico (B_tail + D_max) (M + 1),
          ((M - m + c - 1).choose (c - 1) : ℝ) * (f m : ℝ) := by
      refine Finset.sum_nbij' (fun j ↦ j + D_max) (fun m ↦ m - D_max) ?_ ?_ ?_ ?_ ?_
      · intro j hj; rw [Finset.mem_Ico] at hj ⊢; omega
      · intro m hm; rw [Finset.mem_Ico] at hm ⊢; omega
      · intro j _; omega
      · intro m hm; rw [Finset.mem_Ico] at hm; omega
      · intro j hj; rw [Finset.mem_Ico] at hj
        have hsub : N - j = M - (j + D_max) := by omega
        rw [hsub]
    rw [hreidx]
    have hsub_le : ∑ m ∈ Finset.Ico (B_tail + D_max) (M + 1),
          ((M - m + c - 1).choose (c - 1) : ℝ) * (f m : ℝ) ≤
        ∑ m ∈ Finset.range (M + 1),
          ((M - m + c - 1).choose (c - 1) : ℝ) * (f m : ℝ) := by
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ ↦ by positivity
      intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
    exact hsub_le.trans (hsum M)
  -- Divide by `M ^ (c + d)` and take `M → ∞`.
  have hmain_lim : Tendsto (fun M : ℕ ↦
      ((M - D_max + c + d).choose (c + d) : ℝ) / (M : ℝ) ^ (c + d)) atTop
      (nhds (1 / ((c + d).factorial : ℝ))) := by
    have hshift : Tendsto (fun M : ℕ ↦
        ((M - D_max + (c + d)).choose (c + d) : ℝ) / ((M - D_max : ℕ) : ℝ) ^ (c + d)) atTop
        (nhds (1 / ((c + d).factorial : ℝ))) :=
      (tendsto_choose_add_div_pow (c + d)).comp (tendsto_sub_atTop_nat D_max)
    have hpow_ratio : Tendsto (fun M : ℕ ↦
        (((M - D_max : ℕ) : ℝ) / (M : ℝ)) ^ (c + d)) atTop (nhds 1) := by
      have h1 : Tendsto (fun M : ℕ ↦ ((M - D_max : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 1) := by
        have hinv : Tendsto (fun M : ℕ ↦ (D_max : ℝ) / (M : ℝ)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have hsub := hinv.const_sub (1 : ℝ)
        rw [sub_zero] at hsub
        refine hsub.congr' ?_
        filter_upwards [eventually_ge_atTop (D_max + 1)] with M hM
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        rw [Nat.cast_sub (by omega)]
        field_simp [hM0]
      simpa using h1.pow (c + d)
    have hmul := hshift.mul hpow_ratio
    rw [mul_one] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_ge_atTop (D_max + 1)] with M hM
    have hMD0 : ((M - D_max : ℕ) : ℝ) ^ (c + d) ≠ 0 :=
      pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    have hM0 : (M : ℝ) ^ (c + d) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
    rw [div_pow, show M - D_max + (c + d) = M - D_max + c + d by omega]
    field_simp [hMD0, hM0]
  have htail_lim : Tendsto (fun M : ℕ ↦
      (∑ j ∈ Finset.range B_tail,
        (((M - D_max) - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ)) /
      (M : ℝ) ^ (c + d)) atTop (nhds 0) := by
    have hterm : ∀ j ∈ Finset.range B_tail,
        Tendsto (fun M : ℕ ↦
          (((M - D_max) - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ) /
            (M : ℝ) ^ (c + d)) atTop (nhds 0) := by
      intro j _
      -- Bound `(M - D_max - j + c - 1).choose (c - 1) ≤ (M + c).choose (c - 1) ≤ (M + c)^(c - 1)`.
      refine squeeze_zero' ?_ ?_ (show Tendsto (fun M : ℕ ↦
          (((j + d).choose d : ℝ) * ((M + c : ℕ) : ℝ) ^ (c - 1)) / (M : ℝ) ^ (c + d))
          atTop (nhds 0) from ?_)
      · exact Eventually.of_forall fun M ↦ by positivity
      · filter_upwards [eventually_ge_atTop 1] with M hM
        have hch_le : ((M - D_max) - j + c - 1).choose (c - 1) ≤ (M + c) ^ (c - 1) := by
          refine (Nat.choose_le_choose (c - 1)
            (by omega : (M - D_max) - j + c - 1 ≤ M + c)).trans ?_
          exact Nat.choose_le_pow _ _
        have hchR : (((M - D_max) - j + c - 1).choose (c - 1) : ℝ) ≤
            ((M + c : ℕ) : ℝ) ^ (c - 1) := by
          exact_mod_cast hch_le
        have hMpos : (0 : ℝ) < (M : ℝ) ^ (c + d) := by positivity
        rw [div_le_div_iff_of_pos_right hMpos, mul_comm]
        exact mul_le_mul_of_nonneg_left hchR (Nat.cast_nonneg _)
      · have hratio1 : Tendsto (fun M : ℕ ↦ (((M + c : ℕ) : ℝ) / (M : ℝ)) ^ (c - 1))
            atTop (nhds 1) := by
          have h1 : Tendsto (fun M : ℕ ↦ ((M + c : ℕ) : ℝ) / (M : ℝ)) atTop (nhds 1) := by
            have hinv : Tendsto (fun M : ℕ ↦ (c : ℝ) / (M : ℝ)) atTop (nhds 0) :=
              tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
            have hadd := hinv.const_add (1 : ℝ)
            rw [add_zero] at hadd
            refine hadd.congr' ?_
            filter_upwards [eventually_ge_atTop 1] with M hM
            have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            rw [Nat.cast_add]; field_simp [hM0]
          simpa using h1.pow (c - 1)
        have hpow_inv : Tendsto (fun M : ℕ ↦ (1 : ℝ) / (M : ℝ) ^ (d + 1)) atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop
            ((tendsto_pow_atTop (by omega : d + 1 ≠ 0)).comp tendsto_natCast_atTop_atTop)
        have hcomb := (hratio1.const_mul ((j + d).choose d : ℝ)).mul hpow_inv
        rw [mul_zero] at hcomb
        refine hcomb.congr' ?_
        filter_upwards [eventually_ge_atTop 1] with M hM
        have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hexp : c + d = (c - 1) + (d + 1) := by omega
        rw [hexp, pow_add, div_pow]
        field_simp [hM0]
        rw [pow_add, pow_succ]
        ring
    have hsum_lim := tendsto_finsetSum (Finset.range B_tail) hterm
    simp only [Finset.sum_const_zero] at hsum_lim
    refine hsum_lim.congr fun M ↦ ?_
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  have hlhs_lim : Tendsto (fun M : ℕ ↦
      γ * (d.factorial : ℝ) *
        ((((M - D_max + c + d).choose (c + d) : ℝ) -
          ∑ j ∈ Finset.range B_tail,
            (((M - D_max) - j + c - 1).choose (c - 1) : ℝ) * ((j + d).choose d : ℝ))) /
      (M : ℝ) ^ (c + d)) atTop
      (nhds (γ * (d.factorial : ℝ) * (1 / ((c + d).factorial : ℝ)))) := by
    have hsub := (hmain_lim.sub htail_lim).const_mul (γ * (d.factorial : ℝ))
    rw [sub_zero] at hsub
    refine hsub.congr fun M ↦ ?_
    rw [← sub_div, mul_div_assoc]
  have hle_lim : γ * (d.factorial : ℝ) * (1 / ((c + d).factorial : ℝ)) ≤ C₂ := by
    refine le_of_tendsto_of_tendsto hlhs_lim hu ?_
    filter_upwards [eventually_ge_atTop (max K 1)] with M hM
    have hKM : K ≤ M := le_trans (le_max_left _ _) hM
    have hM1 : 1 ≤ M := le_trans (le_max_right _ _) hM
    exact div_le_div_of_nonneg_right (hlower_M M hKM) (by positivity)
  have hγ_eq : γ * (d.factorial : ℝ) * (1 / ((c + d).factorial : ℝ)) =
      C₁ * (d.factorial : ℝ) / ((c + d).factorial : ℝ) - ε := by
    dsimp only [γ, δ]
    field_simp [hfact_pos.ne', hdfact_pos.ne']
  linarith

end AsymptoticExtraction

end NumberField.YuPadic

