module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Regular.Category

import Mathlib.Algebra.Category.Grp.Zero
import Mathlib.RingTheory.Regular.Flat
import TauCeti.Algebra.Category.ModuleCat.Ext.Basic
import TauCeti.Algebra.Module.Torsion.QuotientLinearMap
import TauCeti.RingTheory.Depth.WeaklyRegular
import TauCeti.RingTheory.Regular.RegularSequence

/-!
# Ideal Grade, Local-Global Infimum Formulas, and Quotient Reduction

This module develops the homological calculus of ideal grade (`Ideal.depth`) and relative module
depth (`ModuleCat.depth`) over commutative rings, extending `Mathlib.RingTheory.Depth.Basic`,
`TauCeti.RingTheory.Depth.Basic`, and `TauCeti.RingTheory.Depth.WeaklyRegular`:

- **Arbitrary-ring zero-grade criteria and quotient reduction**: over any commutative ring `R`
  without Noetherian or finiteness hypotheses, evaluation at `1 + I`
  (`Ideal.quotientLinearMapEquivTorsionBySet`) identifies `R ⧸ I →ₗ[R] M` with the `I`-torsion
  submodule `(0 :_M I)`, characterizing grade `0` and grade `≥ 1`, evaluating
  `(⊤ : Ideal R).depth M = ⊤` and `(⊥ : Ideal R).depth M`, splitting the covariant
  `Ext (R ⧸ I) -` long exact sequence of `0 → M →^{·r} M → M ⧸ r M → 0` into degreewise short
  exact sequences for any `M`-regular `r ∈ I`, and proving unconditional quotient reduction
  `I.depth (M ⧸ r M) + 1 = I.depth M` and Northcott's inequality for weakly `M`-regular sequences
  in `I`.
- **Local-global infimum formulas for grade**: over a Noetherian ring `R`, zero-grade and
  positive-grade associated-prime criteria, together with the prime-stalk lower-bound equivalence
  and infimum decompositions of `I.depth M` over `V(I)` and `V(I) ∩ Supp_R(M)` for finitely
  generated `M` (localization of `Ext` and local-global infimum formulas for `ModuleCat.depth` are
  developed in `PaperLib.RingTheory.Depth.ExtLocalization`).
- **Ideal lattice, radical, product, and scalar-change laws**: unconditional monotonicity of grade,
  radical and positive-power invariance, binary and finite-family intersection and product minimum
  formulas, ideal-sum lower bounds, and invariance
  `I.depth (ModuleCat.of A N) = (I.map (algebraMap A S)).depth (ModuleCat.of S N)` along any
  algebra map `A → S` from an arbitrary commutative ring `A` into a Noetherian commutative ring `S`
  for finitely generated `S`-modules `N`.
- **Arithmetic and polynomial grade witnesses**: explicit evaluations over `ℤ` and `ℚ[X₀, X₁]`
  witnessing positive grade, torsion-induced zero grade, and strict superadditivity
  `I.depth R ⊔ J.depth R < (I ⊔ J).depth R`.

## Main declarations

- `ModuleCat.depth_eq_top_of_subsingleton_left`, `Ideal.depth_top`,
  `Ideal.depth_eq_zero_iff_nontrivial_linearMap`, `Ideal.depth_eq_zero_iff_torsionBySet_ne_bot`,
  `Ideal.depth_eq_zero_tfae`, `Ideal.one_le_depth_iff_torsionBySet_eq_bot`,
  `Ideal.depth_bot_eq_zero_iff`, `Ideal.depth_bot_of_nontrivial`, `Ideal.depth_bot_eq_top_iff`:
  unit-ideal, zero-ideal, and torsion-submodule characterizations of grade over arbitrary
  commutative rings.
- `Ideal.postcomp_smulShortComplex_f_eq_zero`, `Ideal.injective_postcomp_smulShortComplex_g`,
  `Ideal.exact_postcomp_smulShortComplex`, `Ideal.surjective_postcomp_smulShortComplex_extClass`,
  `Ideal.subsingleton_ext_quotSMulTop_iff`, `Ideal.depth_quotSMulTop_succ_eq_depth`,
  `Ideal.depth_add_length_eq_depth_of_isWeaklyRegular`,
  `Ideal.length_le_depth_of_isWeaklyRegular`: degreewise short exact splitting of `Ext` and
  arbitrary-ring quotient reduction for regular elements and weakly regular sequences.
- `Ideal.depth_eq_zero_iff_exists_associatedPrimes`,
  `Ideal.depth_eq_zero_iff_forall_not_isSMulRegular`, `Ideal.one_le_depth_tfae`,
  `Ideal.one_le_depth_iff_exists_isSMulRegular`, `Ideal.le_depth_iff_forall_prime`,
  `Ideal.depth_eq_iInf_prime`, `Ideal.depth_eq_iInf_zeroLocus_inter_support`: associated-prime
  criteria and local-global infimum formulas for grade over Noetherian rings.
- `Submodule.torsionBySet_map_algebraMap_restrictScalars`, `Ideal.depth_mono`,
  `Ideal.depth_radical`, `Ideal.depth_eq_of_radical_eq`, `Ideal.depth_pow`, `Ideal.depth_inf`,
  `Ideal.depth_mul`, `Ideal.depth_biInf`, `Ideal.depth_finset_prod`,
  `Ideal.sup_depth_le_depth_sup`, `Ideal.depth_restrictScalars_eq_map`: ideal-lattice, radical,
  product, and scalar-change identities for grade.
- `Ideal.depth_span_six_int`, `Ideal.depth_span_six_quotient_six_int`,
  `Ideal.depth_span_two_quotient_four_int`, `MvPolynomial.depth_span_X`,
  `MvPolynomial.depth_span_X_zero_rat`, `MvPolynomial.depth_span_X_one_rat`,
  `MvPolynomial.depth_span_X_zero_mul_X_one_rat`,
  `MvPolynomial.depth_span_X_zero_sup_span_X_one_rat`,
  `MvPolynomial.sup_depth_lt_depth_sup_rat`: concrete arithmetic and polynomial grade witnesses.
-/

@[expose] public section

universe v u

open CategoryTheory Abelian IsLocalRing RingTheory.Sequence Pointwise

/-! ### Zero-grade criteria and quotient reduction over arbitrary commutative rings -/

namespace ModuleCat

section ArbitraryRing

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- If the source module `N` is subsingleton, every `Ext N M i` vanishes and `N.depth M = ⊤`. -/
@[simp]
theorem depth_eq_top_of_subsingleton_left (N M : ModuleCat.{v} R) [Subsingleton N] :
    N.depth M = ⊤ := by
  rw [depth_eq_top_iff]
  intro i
  apply AddCommGrpCat.isZero_of_iff_subsingleton.mp
  have hzero : Limits.IsZero (Opposite.op N) :=
    (ModuleCat.isZero_iff_subsingleton.mpr ‹_›).op
  exact ((extFunctor.{v} i).map_isZero hzero).obj M

end ArbitraryRing

end ModuleCat

namespace Ideal

section ArbitraryRing

variable {R : Type u} [CommRing R] [Small.{v} R]

/-- The grade of any module `M` with respect to the unit ideal `⊤` is `⊤`. -/
@[simp]
theorem depth_top (M : ModuleCat.{v} R) : (⊤ : Ideal R).depth M = ⊤ := by
  have : Subsingleton (R ⧸ (⊤ : Ideal R)) := Submodule.Quotient.subsingleton_iff.mpr rfl
  have : Subsingleton (Shrink.{v} (R ⧸ (⊤ : Ideal R))) :=
    (equivShrink (R ⧸ (⊤ : Ideal R))).symm.subsingleton
  exact ModuleCat.depth_eq_top_of_subsingleton_left (ModuleCat.of R (Shrink.{v} (R ⧸ ⊤))) M

/-- Over any commutative ring `R`, `I.depth M = 0` if and only if there exists a nonzero `R`-linear
map `R ⧸ I →ₗ[R] M`. -/
theorem depth_eq_zero_iff_nontrivial_linearMap (I : Ideal R) (M : ModuleCat.{v} R) :
    I.depth M = 0 ↔ Nontrivial (R ⧸ I →ₗ[R] M) := by
  rw [Ideal.depth, ModuleCat.depth_eq_zero_iff_nontrivial_linearMap]
  exact ((Shrink.linearEquiv R (R ⧸ I)).arrowCongr (LinearEquiv.refl R M)).nontrivial_congr

/-- Over any commutative ring `R`, `I.depth M = 0` if and only if the `I`-torsion submodule
`Submodule.torsionBySet R M I` is nonzero. -/
theorem depth_eq_zero_iff_torsionBySet_ne_bot (I : Ideal R) (M : ModuleCat.{v} R) :
    I.depth M = 0 ↔ Submodule.torsionBySet R M I ≠ ⊥ := by
  rw [depth_eq_zero_iff_nontrivial_linearMap,
    (I.quotientLinearMapEquivTorsionBySet M).toEquiv.nontrivial_congr,
    Submodule.nontrivial_iff_ne_bot]

/-- Over any commutative ring `R`, the conditions `I.depth M = 0`, `Nontrivial (R ⧸ I →ₗ[R] M)`,
and `Submodule.torsionBySet R M I ≠ ⊥` are equivalent. -/
theorem depth_eq_zero_tfae (I : Ideal R) (M : ModuleCat.{v} R) :
    [I.depth M = 0, Nontrivial (R ⧸ I →ₗ[R] M), Submodule.torsionBySet R M I ≠ ⊥].TFAE := by
  tfae_have 1 ↔ 2 := depth_eq_zero_iff_nontrivial_linearMap I M
  tfae_have 1 ↔ 3 := depth_eq_zero_iff_torsionBySet_ne_bot I M
  tfae_finish

/-- Over any commutative ring `R`, `1 ≤ I.depth M` if and only if the `I`-torsion submodule
`Submodule.torsionBySet R M I` vanishes. -/
theorem one_le_depth_iff_torsionBySet_eq_bot (I : Ideal R) (M : ModuleCat.{v} R) :
    1 ≤ I.depth M ↔ Submodule.torsionBySet R M I = ⊥ := by
  rw [Order.one_le_iff_ne_zero, Ne, depth_eq_zero_iff_torsionBySet_ne_bot, not_not]

/-- Over any commutative ring `R`, the grade `(⊥ : Ideal R).depth M` with respect to the zero ideal
equals `0` if and only if `M` is nontrivial. -/
theorem depth_bot_eq_zero_iff (M : ModuleCat.{v} R) :
    (⊥ : Ideal R).depth M = 0 ↔ Nontrivial M := by
  rw [depth_eq_zero_iff_nontrivial_linearMap]
  have e : (R ⧸ (⊥ : Ideal R) →ₗ[R] M) ≃ₗ[R] M :=
    ((Submodule.quotEquivOfEqBot (⊥ : Ideal R) rfl).arrowCongr (LinearEquiv.refl R M)).trans
      (LinearMap.ringLmapEquivSelf R R M)
  exact e.toEquiv.nontrivial_congr

/-- For any nontrivial module `M`, the grade with respect to `(⊥ : Ideal R)` is `0`. -/
@[simp]
theorem depth_bot_of_nontrivial (M : ModuleCat.{v} R) [Nontrivial M] :
    (⊥ : Ideal R).depth M = 0 :=
  (depth_bot_eq_zero_iff M).mpr ‹_›

/-- Over any commutative ring `R`, `(⊥ : Ideal R).depth M = ⊤` if and only if `M` is subsingleton.
-/
theorem depth_bot_eq_top_iff (M : ModuleCat.{v} R) :
    (⊥ : Ideal R).depth M = ⊤ ↔ Subsingleton M := by
  refine ⟨fun h ↦ not_nontrivial_iff_subsingleton.mp fun hM ↦ ?_, fun _ ↦
    depth_eq_top_of_subsingleton ⊥ M⟩
  have h0 : (⊥ : Ideal R).depth M = 0 := (depth_bot_eq_zero_iff M).mpr hM
  exact ENat.top_ne_zero (h.symm.trans h0)

/-- If `r ∈ I`, the homothety `(M.smulShortComplex r).f = r • 𝟙 M` induces the zero linear map on
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M i` in every degree `i`. -/
theorem postcomp_smulShortComplex_f_eq_zero (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (hr : r ∈ I) (i : ℕ) :
    Ext.postcompOfLinear (Ext.mk₀ (M.smulShortComplex r).f) R
      (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (add_zero i) = 0 := by
  have hann : r ∈ Module.annihilator R (ModuleCat.of R (Shrink.{v} (R ⧸ I))) := by
    rwa [(Shrink.linearEquiv R (R ⧸ I)).annihilator_eq, Ideal.annihilator_quotient]
  have hS : M.smulShortComplex r =
      ShortComplex.mk (r • 𝟙 M) (ModuleCat.ofHom (r • (⊤ : Submodule R M)).mkQ)
        (M.smulShortComplex r).zero := rfl
  rw [hS]
  ext x
  dsimp only
  simp only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply, LinearMap.zero_apply]
  rw [Ext.mk₀_smul, Ext.comp_smul]
  exact Ext.smul_eq_zero_of_mem_annihilator_left hann _

/-- For any `r ∈ I` that is `M`-regular, the quotient projection `M → QuotSMulTop r M` induces an
injective `R`-linear map on `Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) - i` in every degree `i`. -/
theorem injective_postcomp_smulShortComplex_g (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (hr : r ∈ I) (reg : IsSMulRegular M r) (i : ℕ) :
    Function.Injective
      (Ext.postcompOfLinear (Ext.mk₀ (M.smulShortComplex r).g) R
        (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (add_zero i)) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  rw [LinearMap.mem_ker, LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply] at hx
  obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂
    (ModuleCat.of R (Shrink.{v} (R ⧸ I))) reg.smulShortComplex_shortExact x hx
  simpa only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply, LinearMap.zero_apply]
    using LinearMap.congr_fun (postcomp_smulShortComplex_f_eq_zero I M hr i) y

/-- For any `M`-regular element `r`, the covariant `Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) -`
sequence of `0 → M →^{r} M → QuotSMulTop r M → 0` is exact at
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (QuotSMulTop r M) i`. -/
theorem exact_postcomp_smulShortComplex (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (reg : IsSMulRegular M r) (i : ℕ) :
    Function.Exact
      (Ext.postcompOfLinear (Ext.mk₀ (M.smulShortComplex r).g) R
        (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (add_zero i))
      (Ext.postcompOfLinear reg.smulShortComplex_shortExact.extClass R
        (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (rfl : i + 1 = i + 1)) :=
  (ShortComplex.ab_exact_iff_function_exact _).mp
    (Ext.covariant_sequence_exact₃' (ModuleCat.of R (Shrink.{v} (R ⧸ I)))
      reg.smulShortComplex_shortExact i (i + 1) rfl)

/-- For any `r ∈ I` that is `M`-regular, the connecting homomorphism
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (QuotSMulTop r M) i →
Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M (i + 1)` is surjective in every degree `i`. -/
theorem surjective_postcomp_smulShortComplex_extClass (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (hr : r ∈ I) (reg : IsSMulRegular M r) (i : ℕ) :
    Function.Surjective
      (Ext.postcompOfLinear reg.smulShortComplex_shortExact.extClass R
        (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (rfl : i + 1 = i + 1)) := by
  intro y
  have hy : y.comp (Ext.mk₀ (M.smulShortComplex r).f) (add_zero (i + 1)) = 0 := by
    simpa only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply, LinearMap.zero_apply]
      using LinearMap.congr_fun (postcomp_smulShortComplex_f_eq_zero I M hr (i + 1)) y
  exact Ext.covariant_sequence_exact₁ (ModuleCat.of R (Shrink.{v} (R ⧸ I)))
    reg.smulShortComplex_shortExact y hy rfl

/-- For `r ∈ I` and `IsSMulRegular M r`,
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (QuotSMulTop r M) i` vanishes if and only if both
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M i` and
`Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M (i + 1)` vanish. -/
theorem subsingleton_ext_quotSMulTop_iff (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (hr : r ∈ I) (reg : IsSMulRegular M r) (i : ℕ) :
    Subsingleton
        (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (ModuleCat.of R (QuotSMulTop r M)) i) ↔
      Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M i) ∧
        Subsingleton (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) M (i + 1)) := by
  have hinj := injective_postcomp_smulShortComplex_g I M hr reg i
  have hexact := exact_postcomp_smulShortComplex I M reg i
  have hsurj := surjective_postcomp_smulShortComplex_extClass I M hr reg i
  have hX₁ : (M.smulShortComplex r).X₁ = M := rfl
  have hX₂ : (M.smulShortComplex r).X₂ = M := rfl
  have hX₃ : (M.smulShortComplex r).X₃ = ModuleCat.of R (QuotSMulTop r M) := rfl
  refine ⟨fun hQ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨fun x y ↦ ?_⟩⟩
  · have hQ' : Subsingleton
        (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (M.smulShortComplex r).X₃ i) := hX₃ ▸ hQ
    exact ⟨hX₂ ▸ hinj.subsingleton, hX₁ ▸ hsurj.subsingleton⟩
  · have h1' : Subsingleton
        (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (M.smulShortComplex r).X₂ i) := hX₂ ▸ h1
    have h2' : Subsingleton
        (Ext (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (M.smulShortComplex r).X₁ (i + 1)) := hX₁ ▸ h2
    have hδ : Ext.postcompOfLinear reg.smulShortComplex_shortExact.extClass R
        (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (rfl : i + 1 = i + 1) (x - y) = 0 :=
      Subsingleton.elim _ _
    obtain ⟨z, hz⟩ := (hexact (x - y)).mp hδ
    have hz0 : z = 0 := Subsingleton.elim _ _
    rw [hz0, map_zero] at hz
    exact sub_eq_zero.mp hz.symm

/-- **Arbitrary-ring quotient reduction for grade.** Over any commutative ring `R`, dividing any
`R`-module `M` by an `M`-regular element `r ∈ I` satisfies
`I.depth (ModuleCat.of R (QuotSMulTop r M)) + 1 = I.depth M`, without Noetherian or finiteness
hypotheses. -/
theorem depth_quotSMulTop_succ_eq_depth (I : Ideal R) (M : ModuleCat.{v} R)
    {r : R} (hr : r ∈ I) (reg : IsSMulRegular M r) :
    I.depth (ModuleCat.of R (QuotSMulTop r M)) + 1 = I.depth M := by
  have hX₁ : (M.smulShortComplex r).X₁ = M := rfl
  have hX₂ : (M.smulShortComplex r).X₂ = M := rfl
  have hX₃ : (M.smulShortComplex r).X₃ = ModuleCat.of R (QuotSMulTop r M) := rfl
  refine le_antisymm ?_ ?_
  · have h1 := ModuleCat.depth_trd_add_one_le_fst_of_comp_mk₀_eq_zero
      (ModuleCat.of R (Shrink.{v} (R ⧸ I))) reg.smulShortComplex_shortExact fun n x ↦ by
        have h0 := LinearMap.congr_fun (postcomp_smulShortComplex_f_eq_zero I M hr n) x
        simpa only [LinearMap.flip_apply, Ext.bilinearCompOfLinear_apply_apply,
          LinearMap.zero_apply] using h0
    rw [hX₁, hX₃] at h1
    exact h1
  · have h2 := ModuleCat.depth_min_snd_fst_sub_one_le_trd_right
      (ModuleCat.of R (Shrink.{v} (R ⧸ I))) (M.smulShortComplex r)
      reg.smulShortComplex_shortExact
    rw [hX₁, hX₂, hX₃, min_eq_right tsub_le_self] at h2
    exact tsub_le_iff_right.mp h2

/-- Over any commutative ring `R`, dividing an `R`-module `M` by a weakly `M`-regular sequence
`rs` contained in `I` lowers the `I`-grade by `rs.length`:
`I.depth (M ⧸ (rs) M) + rs.length = I.depth M`. -/
theorem depth_add_length_eq_depth_of_isWeaklyRegular (I : Ideal R) (M : ModuleCat.{v} R)
    (rs : List R) (reg : IsWeaklyRegular M rs) (hmem : ∀ r ∈ rs, r ∈ I) :
    I.depth (ModuleCat.of R (M ⧸ Ideal.ofList rs • (⊤ : Submodule R M))) + rs.length =
      I.depth M := by
  induction rs generalizing M with
  | nil =>
    rw [List.length_nil, Nat.cast_zero, add_zero]
    exact I.depth_eq_of_linearEquiv (Submodule.quotEquivOfEqBot _ (by simp))
  | cons r rs ih =>
    obtain ⟨hr, hrs⟩ := (isWeaklyRegular_cons_iff M r rs).mp reg
    obtain ⟨hrI, hrsI⟩ := List.forall_mem_cons.mp hmem
    rw [I.depth_eq_of_linearEquiv (Submodule.quotOfListConsSMulTopEquivQuotSMulTopInner M r rs),
      List.length_cons, Nat.cast_succ, ← add_assoc,
      ih (ModuleCat.of R (QuotSMulTop r M)) hrs hrsI,
      I.depth_quotSMulTop_succ_eq_depth M hrI hr]

/-- **Northcott's inequality.** Over any commutative ring `R`, the length of any weakly `M`-regular
sequence contained in `I` is at most `I.depth M`. -/
theorem length_le_depth_of_isWeaklyRegular (I : Ideal R) (M : ModuleCat.{v} R)
    (rs : List R) (reg : IsWeaklyRegular M rs) (hmem : ∀ r ∈ rs, r ∈ I) :
    (rs.length : ℕ∞) ≤ I.depth M := by
  rw [← I.depth_add_length_eq_depth_of_isWeaklyRegular M rs reg hmem]
  exact le_add_self

end ArbitraryRing

/-! ### Associated primes and local-global infimum formulas for grade -/

section NoetherianGrade

variable {R : Type u} [CommRing R] [Small.{v} R] [IsNoetherianRing R]

/-- Over a Noetherian ring `R`, `I.depth M = 0` if and only if `I` is contained in some associated
prime of `M`. -/
theorem depth_eq_zero_iff_exists_associatedPrimes (I : Ideal R) (M : ModuleCat.{v} R) :
    I.depth M = 0 ↔ ∃ p ∈ associatedPrimes R M, I ≤ p := by
  rw [depth_eq_zero_iff_torsionBySet_ne_bot]
  refine ⟨fun hne ↦ ?_, fun ⟨p, hp, hIp⟩ ↦ ?_⟩
  · obtain ⟨x, hxI, hx0⟩ := (Submodule.ne_bot_iff _).mp hne
    obtain ⟨p, hp, hle⟩ := exists_le_isAssociatedPrime_of_isNoetherianRing R x hx0
    refine ⟨p, hp, fun a ha ↦ hle ?_⟩
    rw [Submodule.mem_colon_singleton, Submodule.mem_bot]
    exact (Submodule.mem_torsionBySet_iff _ _).mp hxI ⟨a, ha⟩
  · obtain ⟨hp_prime, x, rfl⟩ := isAssociatedPrime_iff.mp hp
    have hx0 : x ≠ 0 := by
      rintro rfl
      exact hp_prime.ne_top (by simp)
    refine (Submodule.ne_bot_iff _).mpr ⟨x, ?_, hx0⟩
    rw [Submodule.mem_torsionBySet_iff]
    intro ⟨a, ha⟩
    exact (Submodule.mem_bot R).mp (Submodule.mem_colon_singleton.mp (hIp ha))

/-- Over a Noetherian ring `R`, for a finitely generated `R`-module `M`, the following four
conditions are equivalent: (1) `1 ≤ I.depth M`; (2) `Submodule.torsionBySet R M I = ⊥`;
(3) `∀ p ∈ associatedPrimes R M, ¬ I ≤ p`; and (4) `∃ r ∈ I, IsSMulRegular M r`. -/
theorem one_le_depth_tfae (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    [1 ≤ I.depth M,
     Submodule.torsionBySet R M I = ⊥,
     ∀ p ∈ associatedPrimes R M, ¬ I ≤ p,
     ∃ r ∈ I, IsSMulRegular M r].TFAE := by
  tfae_have 1 ↔ 2 := one_le_depth_iff_torsionBySet_eq_bot I M
  tfae_have 1 ↔ 3 := by
    rw [Order.one_le_iff_ne_zero, Ne, depth_eq_zero_iff_exists_associatedPrimes]
    push Not
    rfl
  tfae_have 4 ↔ 3 := I.exists_mem_isSMulRegular_iff
  tfae_finish

/-- Over a Noetherian ring `R`, a finitely generated module `M` has `1 ≤ I.depth M` if and only if
`I` contains an `M`-regular element. -/
theorem one_le_depth_iff_exists_isSMulRegular (I : Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    1 ≤ I.depth M ↔ ∃ r ∈ I, IsSMulRegular M r :=
  (one_le_depth_tfae I M).out 1 4

/-- Over a Noetherian ring `R`, a finitely generated module `M` has `I.depth M = 0` if and only if
every element of `I` fails to be `M`-regular. -/
theorem depth_eq_zero_iff_forall_not_isSMulRegular (I : Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    I.depth M = 0 ↔ ∀ r ∈ I, ¬ IsSMulRegular M r := by
  rw [← not_iff_not, ← Ne, ← Order.one_le_iff_ne_zero, one_le_depth_iff_exists_isSMulRegular]
  push Not
  rfl

private lemma natCast_le_depth_iff_forall_prime (I : Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] (k : ℕ) :
    (k : ℕ∞) ≤ I.depth M ↔
      ∀ (p : Ideal R) [p.IsPrime], I ≤ p →
        (k : ℕ∞) ≤ IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  refine ⟨fun hk p _ hIp ↦ ?_, fun h ↦ ?_⟩
  · obtain ⟨rs, hlen, hmem, hreg⟩ := I.exists_isWeaklyRegular_of_le_depth M hk
    let Rₚ := Localization.AtPrime p
    let Mₚ := ModuleCat.of Rₚ (LocalizedModule p.primeCompl M)
    have hregₚ : IsWeaklyRegular Mₚ (rs.map (algebraMap R Rₚ)) :=
      hreg.of_isLocalizedModule Rₚ p.primeCompl (LocalizedModule.mkLinearMap p.primeCompl M)
    have hmemₚ : ∀ x ∈ rs.map (algebraMap R Rₚ), x ∈ maximalIdeal Rₚ := by
      intro x hx
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hx
      exact (IsLocalization.AtPrime.to_map_mem_maximal_iff Rₚ p r).mpr (hIp (hmem r hr))
    have hlenₚ : ((rs.map (algebraMap R Rₚ)).length : ℕ∞) = k := by
      rw [List.length_map, hlen]
    rw [← hlenₚ]
    exact (maximalIdeal Rₚ).length_le_depth_of_isWeaklyRegular Mₚ _ hregₚ hmemₚ
  · obtain ⟨rs, hlen, hmem, hreg⟩ :=
      TauCeti.exists_isWeaklyRegular_of_le_depth_localizedModule I k h
    rw [← hlen]
    exact I.length_le_depth_of_isWeaklyRegular M rs hreg hmem

/-- Over a Noetherian ring `R`, for any finitely generated module `M` and any `n : ℕ∞`,
`n ≤ I.depth M` holds if and only if `n ≤ IsLocalRing.depth M_p` for every prime ideal `p ≥ I`. -/
theorem le_depth_iff_forall_prime (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M]
    {n : ℕ∞} :
    n ≤ I.depth M ↔
      ∀ (p : Ideal R) [p.IsPrime], I ≤ p →
        n ≤ IsLocalRing.depth
          (ModuleCat.of (Localization.AtPrime p) (LocalizedModule p.primeCompl M)) := by
  cases n with
  | top =>
    simp only [top_le_iff, ENat.eq_top_iff_forall_ge]
    refine ⟨fun h p _ hIp k ↦ (natCast_le_depth_iff_forall_prime I M k).mp (h k) p hIp,
      fun h k ↦ (natCast_le_depth_iff_forall_prime I M k).mpr fun p _ hIp ↦ h p hIp k⟩
  | coe k =>
    exact natCast_le_depth_iff_forall_prime I M k

/-- **Local-global infimum formula for grade.** Over a Noetherian ring `R`, for any finitely
generated `R`-module `M`, `I.depth M` equals the infimum of the local depths
`IsLocalRing.depth M_p` over all primes `p ∈ Spec(R)` containing `I`. -/
theorem depth_eq_iInf_prime (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.depth M =
      ⨅ (p : PrimeSpectrum R) (_ : I ≤ p.asIdeal),
        IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M)) := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_depth_iff_forall_prime, le_iInf₂_iff]
  exact ⟨fun h p hIp ↦ h p.asIdeal hIp, fun h p hp hIp ↦ h ⟨p, hp⟩ hIp⟩

/-- Over a Noetherian ring `R`, for any finitely generated `R`-module `M`, `I.depth M` equals the
infimum of `IsLocalRing.depth M_p` over `p ∈ V(I) ∩ Supp_R(M)`. -/
theorem depth_eq_iInf_zeroLocus_inter_support (I : Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    I.depth M =
      ⨅ p ∈ PrimeSpectrum.zeroLocus (I : Set R) ∩ Module.support R M,
        IsLocalRing.depth (ModuleCat.of (Localization.AtPrime p.asIdeal)
          (LocalizedModule p.asIdeal.primeCompl M)) := by
  rw [depth_eq_iInf_prime]
  refine iInf_congr fun p ↦ ?_
  have hzl : p ∈ PrimeSpectrum.zeroLocus (I : Set R) ↔ I ≤ p.asIdeal := by
    rw [PrimeSpectrum.mem_zeroLocus, SetLike.coe_subset_coe]
  by_cases hp : p ∈ Module.support R M
  · simp [hzl, hp]
  · have hsub : Subsingleton (LocalizedModule p.asIdeal.primeCompl M) :=
      Module.notMem_support_iff.mp hp
    simp [hp, IsLocalRing.depth_eq_top_of_subsingleton]

end NoetherianGrade

end Ideal

/-! ### Ideal lattice, radical, product, and scalar-change identities for grade -/

namespace Submodule

/-- Along any algebra map `A → S`, the `A`-torsion submodule of an `S`-module `N` killed by an ideal
`I : Ideal A` coincides as an `A`-submodule with the `S`-torsion submodule killed by the extended
ideal `I.map (algebraMap A S)`. -/
theorem torsionBySet_map_algebraMap_restrictScalars {A S N : Type*} [CommSemiring A]
    [CommSemiring S] [Algebra A S] [AddCommMonoid N] [Module A N] [Module S N]
    [IsScalarTower A S N] (I : Ideal A) :
    (Submodule.torsionBySet S N (I.map (algebraMap A S))).restrictScalars A =
      Submodule.torsionBySet A N I := by
  ext x
  simp only [Submodule.restrictScalars_mem, Submodule.mem_torsionBySet_iff, Subtype.forall]
  refine ⟨fun hx a ha ↦ ?_, fun hx ↦ ?_⟩
  · rw [← algebraMap_smul S a x]
    exact hx (algebraMap A S a) (Ideal.mem_map_of_mem _ ha)
  · have hle : I.map (algebraMap A S) ≤ (⊥ : Submodule S N).colon {x} := by
      rw [Ideal.map_le_iff_le_comap]
      intro a ha
      rw [Ideal.mem_comap, Submodule.mem_colon_singleton, Submodule.mem_bot, algebraMap_smul]
      exact hx a ha
    exact fun s hs ↦ (Submodule.mem_bot S).mp (Submodule.mem_colon_singleton.mp (hle hs))

end Submodule

namespace Ideal

section LatticeCalculus

variable {R : Type u} [CommRing R] [Small.{v} R] [IsNoetherianRing R]

/-- **Unconditional monotonicity of grade.** Over a Noetherian ring `R`, for any finitely generated
`R`-module `M`, `I ≤ J` implies `I.depth M ≤ J.depth M` (without requiring `J • ⊤ < ⊤`). -/
theorem depth_mono {I J : Ideal R} (h : I ≤ J) (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.depth M ≤ J.depth M := by
  rw [le_depth_iff_forall_prime]
  intro p _ hJp
  exact (le_depth_iff_forall_prime I M).mp le_rfl p (h.trans hJp)

/-- **Radical invariance of grade.** Over a Noetherian ring `R`, for any finitely generated
`R`-module `M`, `I.radical.depth M = I.depth M`. -/
@[simp]
theorem depth_radical (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.radical.depth M = I.depth M := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  simp_rw [le_depth_iff_forall_prime, Ideal.IsPrime.radical_le_iff]

/-- Over a Noetherian ring `R`, ideals with equal radicals have equal grades on every finitely
generated `R`-module `M`. -/
theorem depth_eq_of_radical_eq {I J : Ideal R} (h : I.radical = J.radical)
    (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.depth M = J.depth M := by
  rw [← depth_radical I, h, depth_radical]

/-- Over a Noetherian ring `R`, for any nonzero exponent `n ≠ 0` and finitely generated `R`-module
`M`, `(I ^ n).depth M = I.depth M`. -/
theorem depth_pow (I : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] {n : ℕ} (hn : n ≠ 0) :
    (I ^ n).depth M = I.depth M :=
  depth_eq_of_radical_eq (I.radical_pow hn) M

/-- **Intersection minimum formula for grade.** Over a Noetherian ring `R`, for any ideals `I, J`
and finitely generated `R`-module `M`, `(I ⊓ J).depth M = I.depth M ⊓ J.depth M`. -/
@[simp]
theorem depth_inf (I J : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    (I ⊓ J).depth M = I.depth M ⊓ J.depth M := by
  refine eq_of_forall_le_iff fun n ↦ ?_
  rw [le_inf_iff, le_depth_iff_forall_prime, le_depth_iff_forall_prime, le_depth_iff_forall_prime]
  refine ⟨fun h ↦ ⟨fun p _ hIp ↦ h p (inf_le_left.trans hIp),
    fun p _ hJp ↦ h p (inf_le_right.trans hJp)⟩, fun ⟨hI, hJ⟩ p hp hIJp ↦ ?_⟩
  rcases hp.inf_le.mp hIJp with hIp | hJp
  · exact hI p hIp
  · exact hJ p hJp

/-- **Product minimum formula for grade.** Over a Noetherian ring `R`, for any ideals `I, J` and
finitely generated `R`-module `M`, `(I * J).depth M = I.depth M ⊓ J.depth M`. -/
@[simp]
theorem depth_mul (I J : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    (I * J).depth M = I.depth M ⊓ J.depth M := by
  rw [← depth_radical, Ideal.radical_mul, ← Ideal.radical_inf, depth_radical, depth_inf]

/-- Over a Noetherian ring `R`, the grade of a finite intersection `⨅ i ∈ s, f i` of ideals on a
finitely generated module `M` equals `⨅ i ∈ s, (f i).depth M`. -/
theorem depth_biInf {ι : Type*} (s : Finset ι) (f : ι → Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    (⨅ i ∈ s, f i).depth M = ⨅ i ∈ s, (f i).depth M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.iInf_insert, Finset.iInf_insert, depth_inf, ih]

/-- Over a Noetherian ring `R`, the grade of a finite product `∏ i ∈ s, f i` of ideals on a
finitely generated module `M` equals `⨅ i ∈ s, (f i).depth M`. -/
theorem depth_finset_prod {ι : Type*} (s : Finset ι) (f : ι → Ideal R) (M : ModuleCat.{v} R)
    [Module.Finite R M] :
    (∏ i ∈ s, f i).depth M = ⨅ i ∈ s, (f i).depth M := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.prod_insert ha, Finset.iInf_insert, depth_mul, ih]

/-- Over a Noetherian ring `R`, for any ideals `I, J` and finitely generated `R`-module `M`,
`I.depth M ⊔ J.depth M ≤ (I ⊔ J).depth M`. -/
theorem sup_depth_le_depth_sup (I J : Ideal R) (M : ModuleCat.{v} R) [Module.Finite R M] :
    I.depth M ⊔ J.depth M ≤ (I ⊔ J).depth M :=
  sup_le (depth_mono le_sup_left M) (depth_mono le_sup_right M)

end LatticeCalculus

section ScalarChange

universe u₁ u₂ w

private lemma depth_quotient_smul_top_algebraMap {A : Type u₁} {S : Type u₂} {M : Type w}
    [CommRing A] [CommRing S] [Algebra A S] [Small.{w} A]
    [AddCommGroup M] [Module A M] [Module S M] [IsScalarTower A S M]
    (I : Ideal A) {a : A} (haI : a ∈ I) (hregS : IsSMulRegular M (algebraMap A S a)) :
    I.depth (ModuleCat.of A M) =
      I.depth (ModuleCat.of A (M ⧸ (algebraMap A S a • (⊤ : Submodule S M)))) + 1 := by
  have hregA : IsSMulRegular M a := fun x y hxy ↦ hregS <| by
    simpa only [algebraMap_smul] using hxy
  let pS : Submodule S M := algebraMap A S a • (⊤ : Submodule S M)
  let πA : M →ₗ[A] M ⧸ pS := pS.mkQ.restrictScalars A
  have hπA_surj : Function.Surjective πA := Submodule.mkQ_surjective pS
  have hπA_ker : LinearMap.ker πA = a • (⊤ : Submodule A M) := by
    ext x
    simp only [πA, pS, LinearMap.mem_ker, LinearMap.coe_restrictScalars, Submodule.mkQ_apply,
      Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists,
      Submodule.mem_top, true_and, algebraMap_smul]
  let eQ : QuotSMulTop a M ≃ₗ[A] M ⧸ pS :=
    (Submodule.quotEquivOfEq _ _ hπA_ker.symm).trans (πA.quotKerEquivOfSurjective hπA_surj)
  rw [← I.depth_quotSMulTop_succ_eq_depth (ModuleCat.of A M) haI hregA,
    I.depth_eq_of_linearEquiv eQ]

/-- **Scalar-change invariance of grade.** Let `A` be an arbitrary (not necessarily Noetherian)
commutative ring, `S` be a Noetherian commutative `A`-algebra, `I : Ideal A` be an ideal, and `N`
be a finitely generated `S`-module equipped with the restricted `A`-module structure. Then
`I.depth (ModuleCat.of A N) = (I.map (algebraMap A S)).depth (ModuleCat.of S N)`. -/
theorem depth_restrictScalars_eq_map {A : Type u₁} {S : Type u₂} {N : Type w}
    [CommRing A] [CommRing S] [IsNoetherianRing S] [Algebra A S]
    [Small.{w} A] [Small.{w} S]
    [AddCommGroup N] [Module A N] [Module S N] [IsScalarTower A S N] [Module.Finite S N]
    (I : Ideal A) :
    I.depth (ModuleCat.of A N) = (I.map (algebraMap A S)).depth (ModuleCat.of S N) := by
  have key : ∀ (k : ℕ) (M : Type w) [AddCommGroup M] [Module A M] [Module S M]
      [IsScalarTower A S M] [Module.Finite S M],
      (k : ℕ∞) ≤ I.depth (ModuleCat.of A M) ↔
        (k : ℕ∞) ≤ (I.map (algebraMap A S)).depth (ModuleCat.of S M) := by
    intro k
    induction k with
    | zero => intro M _ _ _ _ _; simp
    | succ k ih =>
      intro M _ _ _ _ _
      let IS := I.map (algebraMap A S)
      have h1_iff : 1 ≤ I.depth (ModuleCat.of A M) ↔ 1 ≤ IS.depth (ModuleCat.of S M) := by
        rw [one_le_depth_iff_torsionBySet_eq_bot, one_le_depth_iff_torsionBySet_eq_bot,
          ← Submodule.torsionBySet_map_algebraMap_restrictScalars (A := A) (S := S) (N := M) I]
        exact ⟨fun h ↦ Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x,
          fun h ↦ Submodule.ext fun x ↦ by simpa using SetLike.ext_iff.mp h x⟩
      by_cases h1S : 1 ≤ IS.depth (ModuleCat.of S M)
      · have hno_ass : ∀ q ∈ associatedPrimes S M, ¬ I ≤ q.comap (algebraMap A S) := by
          intro q hq hIq
          refine Order.one_le_iff_ne_zero.mp h1S ?_
          exact (IS.depth_eq_zero_iff_exists_associatedPrimes (ModuleCat.of S M)).mpr
            ⟨q, hq, Ideal.map_le_iff_le_comap.mpr hIq⟩
        have hfin : (associatedPrimes S M).Finite := associatedPrimes.finite S M
        have hnot_sub : ¬ (I : Set A) ⊆
            ⋃ q ∈ associatedPrimes S M, (q.comap (algebraMap A S) : Set A) := by
          intro hsub
          obtain ⟨q, hq, hIq⟩ := (Ideal.subset_union_prime_finite hfin
            (f := fun q : Ideal S ↦ q.comap (algebraMap A S)) 0 0
            fun q hq _ _ ↦ (hq.isPrime).comap (algebraMap A S)).mp hsub
          exact hno_ass q hq hIq
        obtain ⟨a, haI, ha_notMem⟩ := Set.not_subset.mp hnot_sub
        have haS_notMem : algebraMap A S a ∉ ⋃ q ∈ associatedPrimes S M, (q : Set S) := by
          simpa [Set.mem_iUnion] using ha_notMem
        rw [biUnion_associatedPrimes_eq_compl_regular S M] at haS_notMem
        have hregS : IsSMulRegular M (algebraMap A S a) := of_not_not haS_notMem
        have haIS : algebraMap A S a ∈ IS := Ideal.mem_map_of_mem _ haI
        have hdA : I.depth (ModuleCat.of A M) =
            I.depth (ModuleCat.of A (M ⧸ (algebraMap A S a • (⊤ : Submodule S M)))) + 1 :=
          depth_quotient_smul_top_algebraMap I haI hregS
        have hdS : IS.depth (ModuleCat.of S M) =
            IS.depth (ModuleCat.of S (M ⧸ (algebraMap A S a • (⊤ : Submodule S M)))) + 1 :=
          (IS.depth_quotSMulTop_succ_eq_depth (ModuleCat.of S M) haIS hregS).symm
        rw [hdA, hdS, Nat.cast_succ, ENat.add_le_add_iff_right ENat.one_ne_top,
          ENat.add_le_add_iff_right ENat.one_ne_top]
        exact ih (M ⧸ (algebraMap A S a • (⊤ : Submodule S M)))
      · have h0S : IS.depth (ModuleCat.of S M) = 0 :=
          not_le.mp h1S |> Order.lt_one_iff.mp
        have h0A : I.depth (ModuleCat.of A M) = 0 :=
          (mt h1_iff.mp h1S) |> not_le.mp |> Order.lt_one_iff.mp
        rw [h0A, h0S]
  refine eq_of_forall_le_iff fun n ↦ ?_
  cases n with
  | top =>
    simp only [top_le_iff, ENat.eq_top_iff_forall_ge]
    exact forall_congr' fun k ↦ key k N
  | coe k =>
    exact key k N

end ScalarChange

end Ideal

/-! ### Concrete arithmetic and polynomial grade witnesses -/

namespace Ideal

/-- Over `ℤ`, the grade of `ℤ` with respect to `(6)` equals `1`. -/
theorem depth_span_six_int :
    (Ideal.span {(6 : ℤ)}).depth (ModuleCat.of ℤ ℤ) = 1 := by
  let I : Ideal ℤ := Ideal.span {(6 : ℤ)}
  have hreg : IsSMulRegular ℤ (6 : ℤ) := mul_right_injective₀ (by norm_num)
  have hmem : (6 : ℤ) ∈ I := Ideal.mem_span_singleton_self 6
  rw [← I.depth_quotSMulTop_succ_eq_depth (ModuleCat.of ℤ ℤ) hmem hreg]
  have h0 : I.depth (ModuleCat.of ℤ (QuotSMulTop (6 : ℤ) ℤ)) = 0 := by
    rw [depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk (1 : ℤ), ?_, ?_⟩
    · rw [Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, trivial, by norm_num⟩
    · rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      rintro ⟨z, -, hz⟩
      change (6 : ℤ) * z = 1 at hz
      omega
  rw [h0, zero_add]

/-- Over `ℤ`, the grade of `ℤ ⧸ (6)` with respect to `(6)` equals `0`. -/
theorem depth_span_six_quotient_six_int :
    (Ideal.span {(6 : ℤ)}).depth (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(6 : ℤ)})) = 0 := by
  rw [depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
  refine ⟨Ideal.Quotient.mk (Ideal.span {(6 : ℤ)}) 1, ?_, ?_⟩
  · rw [Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff,
      ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one,
      Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_span_singleton_self 6
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    omega

/-- Over `ℤ`, the grade of `ℤ ⧸ (4)` with respect to `(2)` equals `0`. -/
theorem depth_span_two_quotient_four_int :
    (Ideal.span {(2 : ℤ)}).depth (ModuleCat.of ℤ (ℤ ⧸ Ideal.span {(4 : ℤ)})) = 0 := by
  rw [depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
  refine ⟨Ideal.Quotient.mk (Ideal.span {(4 : ℤ)}) 2, ?_, ?_⟩
  · rw [Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff,
      ← Ideal.Quotient.mk_eq_mk, ← Submodule.Quotient.mk_smul, smul_eq_mul,
      Ideal.Quotient.mk_eq_mk, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    norm_num
  · rw [Ne, Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton]
    omega

end Ideal

namespace MvPolynomial

/-- Over any integral domain `k` and variable `i : σ`, the principal coordinate ideal
`(X i)` in `MvPolynomial σ k` has grade `1` on `MvPolynomial σ k`. -/
theorem depth_span_X {k σ : Type*} [CommRing k] [IsDomain k] (i : σ) :
    (Ideal.span ({X i} : Set (MvPolynomial σ k))).depth
      (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) = 1 := by
  let x : MvPolynomial σ k := X i
  let I : Ideal (MvPolynomial σ k) := Ideal.span {x}
  have hreg : IsSMulRegular (MvPolynomial σ k) x := fun g₁ g₂ h ↦ by
    dsimp only at h
    rw [smul_eq_mul, smul_eq_mul] at h
    exact mul_left_cancel₀ (X_ne_zero i) h
  have hmem : x ∈ I := Ideal.mem_span_singleton_self x
  rw [← I.depth_quotSMulTop_succ_eq_depth
    (ModuleCat.of (MvPolynomial σ k) (MvPolynomial σ k)) hmem hreg]
  have h0 : I.depth
      (ModuleCat.of (MvPolynomial σ k) (QuotSMulTop x (MvPolynomial σ k))) = 0 := by
    rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk (1 : MvPolynomial σ k), ?_, ?_⟩
    · rw [Submodule.torsionBySet_ideal_span_singleton_eq, Submodule.mem_torsionBy_iff,
        ← Submodule.Quotient.mk_smul, smul_eq_mul, mul_one, Submodule.Quotient.mk_eq_zero]
      exact ⟨1, trivial, mul_one x⟩
    · rw [Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      rintro ⟨f, -, hf⟩
      have heval := congrArg (MvPolynomial.eval (0 : σ → k)) hf
      simp only [x, smul_eq_mul, map_mul, eval_X, Pi.zero_apply, zero_mul, map_one] at heval
      exact zero_ne_one heval
  rw [h0, zero_add]

/-- Over `ℚ[X₀, X₁]`, the coordinate ideal `(X 0)` has grade `1` on `ℚ[X₀, X₁]`. -/
theorem depth_span_X_zero_rat :
    (Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = 1 :=
  depth_span_X 0

/-- Over `ℚ[X₀, X₁]`, the coordinate ideal `(X 1)` has grade `1` on `ℚ[X₀, X₁]`. -/
theorem depth_span_X_one_rat :
    (Ideal.span ({X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = 1 :=
  depth_span_X 1

/-- Over `ℚ[X₀, X₁]`, the principal monomial product ideal `(X 0 * X 1)` has grade `1` on
`ℚ[X₀, X₁]`. -/
theorem depth_span_X_zero_mul_X_one_rat :
    (Ideal.span ({X (0 : Fin 2) * X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
      (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = 1 := by
  rw [← Ideal.span_singleton_mul_span_singleton, Ideal.depth_mul, depth_span_X_zero_rat,
    depth_span_X_one_rat, inf_idem]

private lemma X_zero_dvd_iff_aeval_eq_zero (f : MvPolynomial (Fin 2) ℚ) :
    X (0 : Fin 2) ∣ f ↔ aeval (![(0 : MvPolynomial (Fin 2) ℚ), X (1 : Fin 2)]) f = 0 := by
  let π : MvPolynomial (Fin 2) ℚ →ₐ[ℚ] MvPolynomial (Fin 2) ℚ :=
    aeval (![(0 : MvPolynomial (Fin 2) ℚ), X (1 : Fin 2)])
  have hsub : ∀ g : MvPolynomial (Fin 2) ℚ, X (0 : Fin 2) ∣ g - π g := by
    intro g
    induction g using MvPolynomial.induction_on with
    | C q => simp [π]
    | add p q hp hq =>
      rw [map_add, add_sub_add_comm]
      exact dvd_add hp hq
    | mul_X p i ih =>
      refine (Fin.forall_fin_two
        (p := fun j ↦ X (0 : Fin 2) ∣ p * X j - π (p * X j))).mpr ⟨?_, ?_⟩ i
      · simp only [π, map_mul, aeval_X, Matrix.cons_val_zero, mul_zero, sub_zero]
        exact dvd_mul_left _ _
      · simp only [π, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero]
        rw [← sub_mul]
        exact ih.mul_right _
  refine ⟨fun ⟨g, hg⟩ ↦ ?_, fun hf0 ↦ ?_⟩
  · simp [hg]
  · have hdvd := hsub f
    rwa [show π f = 0 from hf0, sub_zero] at hdvd

/-- Over `ℚ[X₀, X₁]`, the maximal ideal `(X 0) ⊔ (X 1)` has grade `2` on `ℚ[X₀, X₁]`. -/
theorem depth_span_X_zero_sup_span_X_one_rat :
    (Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) ⊔
      Ideal.span ({X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
        (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) = 2 := by
  let x₀ : MvPolynomial (Fin 2) ℚ := X 0
  let x₁ : MvPolynomial (Fin 2) ℚ := X 1
  let J : Ideal (MvPolynomial (Fin 2) ℚ) := Ideal.span {x₀} ⊔ Ideal.span {x₁}
  have hreg : IsWeaklyRegular (MvPolynomial (Fin 2) ℚ) [x₀, x₁] := by
    rw [isWeaklyRegular_cons_iff, isWeaklyRegular_singleton_iff]
    refine ⟨fun g₁ g₂ h ↦ ?_, ?_⟩
    · dsimp only at h
      rw [smul_eq_mul, smul_eq_mul] at h
      exact mul_left_cancel₀ (X_ne_zero (0 : Fin 2)) h
    · rw [isSMulRegular_iff_right_eq_zero_of_smul]
      intro q hq
      induction q using Submodule.Quotient.induction_on with | H f => ?_
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists] at hq
      obtain ⟨g, -, hg⟩ := hq
      have hdvd : X (0 : Fin 2) ∣ x₁ * f := ⟨g, by simpa [x₀, smul_eq_mul] using hg.symm⟩
      have haeval : aeval (![(0 : MvPolynomial (Fin 2) ℚ), x₁]) (x₁ * f) = 0 :=
        (X_zero_dvd_iff_aeval_eq_zero _).mp hdvd
      simp only [x₁, map_mul, aeval_X, Matrix.cons_val_one, Matrix.cons_val_zero, mul_eq_zero,
        X_ne_zero (1 : Fin 2), false_or] at haeval
      obtain ⟨h, hh⟩ := (X_zero_dvd_iff_aeval_eq_zero f).mpr haeval
      rw [Submodule.Quotient.mk_eq_zero, Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨h, trivial, by simpa [x₀, smul_eq_mul] using hh.symm⟩
  have hmem : ∀ r ∈ ([x₀, x₁] : List (MvPolynomial (Fin 2) ℚ)), r ∈ J := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    exact ⟨Ideal.mem_sup_left (Ideal.mem_span_singleton_self _),
      Ideal.mem_sup_right (Ideal.mem_span_singleton_self _)⟩
  rw [← J.depth_add_length_eq_depth_of_isWeaklyRegular
    (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) _ hreg hmem]
  have hofList : Ideal.ofList ([x₀, x₁] : List (MvPolynomial (Fin 2) ℚ)) = J := by
    simp [J]
  have h0 : J.depth (ModuleCat.of (MvPolynomial (Fin 2) ℚ)
      (MvPolynomial (Fin 2) ℚ ⧸
        Ideal.ofList ([x₀, x₁] : List (MvPolynomial (Fin 2) ℚ)) •
          (⊤ : Submodule (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)))) = 0 := by
    rw [Ideal.depth_eq_zero_iff_torsionBySet_ne_bot, Submodule.ne_bot_iff]
    refine ⟨Submodule.Quotient.mk (1 : MvPolynomial (Fin 2) ℚ), ?_, ?_⟩
    · rw [Submodule.mem_torsionBySet_iff]
      rintro ⟨a, haJ⟩
      dsimp only
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero, hofList]
      exact Submodule.smul_mem_smul haJ Submodule.mem_top
    · rw [Ne, Submodule.Quotient.mk_eq_zero, hofList, Ideal.smul_eq_mul, Ideal.mul_top]
      intro h1J
      have hle : J ≤ RingHom.ker (MvPolynomial.eval (0 : Fin 2 → ℚ)) := by
        refine sup_le ?_ ?_ <;>
        · rw [Ideal.span_le]
          rintro _ rfl
          simp [x₀, x₁, RingHom.mem_ker]
      have h10 : MvPolynomial.eval (0 : Fin 2 → ℚ) 1 = 0 := hle h1J
      simp at h10
  rw [h0, zero_add]
  rfl

/-- Over `ℚ[X₀, X₁]`, the ideal-sum inequality `Ideal.sup_depth_le_depth_sup` is strict for
`I = (X 0)` and `J = (X 1)`: `max(1, 1) = 1 < 2`. -/
theorem sup_depth_lt_depth_sup_rat :
    (Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
        (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) ⊔
      (Ideal.span ({X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
        (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) <
      (Ideal.span ({X (0 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ)) ⊔
        Ideal.span ({X (1 : Fin 2)} : Set (MvPolynomial (Fin 2) ℚ))).depth
          (ModuleCat.of (MvPolynomial (Fin 2) ℚ) (MvPolynomial (Fin 2) ℚ)) := by
  rw [depth_span_X_zero_rat, depth_span_X_one_rat, depth_span_X_zero_sup_span_X_one_rat, sup_idem]
  decide

end MvPolynomial
