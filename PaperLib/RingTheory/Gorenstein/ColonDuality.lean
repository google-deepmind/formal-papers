module

public import PaperLib.RingTheory.Artinian.GorensteinSocle

import PaperLib.RingTheory.Ideal.Colon
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.ZMod.LocalRing
import TauCeti.Algebra.Module.ZMod.Injective
import TauCeti.RingTheory.Length

/-!
# Ikeda–Nakayama Colon Ideal Duality and Gorenstein Artinian Quotients

Building on `PaperLib.RingTheory.Artinian.GorensteinSocle` (`IsLocalRing.IsGorensteinArtin` and
`Ideal.socle`), `TauCeti.RingTheory.Length`, and `TauCeti.RingTheory.IwanagaGorenstein`, this module
establishes quotient-ideal length additivity and the colon short exact sequence, bridges
`Ideal.socle` to colon annihilators `(⊥ : Ideal R).colon I` and `Submodule.torsionBySet`, proves the
colon-ideal form of Ikeda–Nakayama length and intersection–sum duality, links Gorenstein Artinian
local rings to `TauCeti.IsIwanagaGorenstein`, and characterizes Gorenstein Artinian quotients via
principal annihilator colons.

## Main declarations

- `Ideal.length_map_mk_add_length_quotient`,
  `Ideal.length_quotient_eq_iff_eq`, `Ideal.one_le_length_quotient_iff_ne_top`,
  `Ideal.isMaximal_iff_length_quotient_eq_one`, `Ideal.isPrime_of_length_quotient_eq_one`.
- `Ideal.mulMkQ`, `Ideal.quotColonSpanSingletonEquivMap`, `Ideal.quotColonSpanSingletonLift`,
  `Ideal.length_quotient_colon_add_length_quotient_sup`.
- `Ideal.socle_self_eq_bot_colon`, `Ideal.bot_colon_eq_torsionBySet`,
  `IsLocalRing.isGorensteinArtin_iff_bot_colon`,
  `IsLocalRing.isGorensteinArtin_iff_torsionBySet`,
  `IsLocalRing.isGorensteinArtin_iff_isSimpleModule_bot_colon`.
- `Ideal.length_bot_colon_le_add_of_covBy`,
  `IsLocalRing.IsGorensteinArtin.length_bot_colon_add_length`,
  `IsLocalRing.IsGorensteinArtin.length_bot_colon_eq_length_quotient`,
  `IsLocalRing.IsGorensteinArtin.bot_colon_bot_colon_eq_self`,
  `IsLocalRing.IsGorensteinArtin.bot_colon_inf_eq_sup_bot_colon`,
  `Ideal.baer_of_bot_colon_bot_colon_eq`, `IsLocalRing.isGorensteinArtin_iff_injective`,
  `IsLocalRing.IsGorensteinArtin.isIwanagaGorenstein`,
  `IsLocalRing.IsGorensteinArtin.hasInjectiveDimensionLE_zero`,
  `IsLocalRing.IsGorensteinArtin.injectiveDimension_eq_zero`.
- `Ideal.map_mk_colon_eq_bot_colon_map`,
  `IsLocalRing.isGorensteinArtin_quotient_iff_covBy_colon_maximalIdeal`,
  `IsLocalRing.IsGorensteinArtin.covBy_bot_colon_iff`,
  `IsLocalRing.IsGorensteinArtin.quotient_iff_exists_bot_colon_span_singleton`,
  `IsLocalRing.IsGorensteinArtin.quotient_iff_exists_colon_span_singleton`.
- `IsLocalRing.instIsLocalRingZMod4`, `IsLocalRing.instIsGorensteinArtinZMod4`,
  `ZMod.not_isField_four`.
-/

@[expose] public section

section QuotientLengthAndColonExactSequence

variable {R : Type*} [CommRing R]

private lemma map_mk_restrictScalars_eq_map_mkQ (K L : Ideal R) :
    (Ideal.map (Ideal.Quotient.mk K) L).restrictScalars R = Submodule.map K.mkQ L := by
  ext x; simp [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]

/-- **Quotient Ideal Length Additivity**: for ideals `K ≤ L` in `R`,
`Module.length R (Ideal.map (Ideal.Quotient.mk K) L) + Module.length R (R ⧸ L) =
Module.length R (R ⧸ K)`. -/
theorem Ideal.length_map_mk_add_length_quotient {K L : Ideal R} (hKL : K ≤ L) :
    Module.length R (Ideal.map (Ideal.Quotient.mk K) L) + Module.length R (R ⧸ L) =
      Module.length R (R ⧸ K) := by
  have hfil := (TauCeti.length_quotient_eq_length_map_add_length_quotient_sup L K).symm
  have e : ↥((Ideal.map (Ideal.Quotient.mk K) L).restrictScalars R) ≃ₗ[R]
      ↥(Ideal.map (Ideal.Quotient.mk K) L) := LinearEquiv.refl R _
  rwa [sup_eq_right.mpr hKL, ← map_mk_restrictScalars_eq_map_mkQ, e.length_eq] at hfil

/-- **Quotient Length Equality Criterion**: when `Module.length R (R ⧸ J) ≠ ⊤` and `J ≤ K`,
`Module.length R (R ⧸ K) = Module.length R (R ⧸ J)` holds if and only if `J = K`. -/
theorem Ideal.length_quotient_eq_iff_eq {J K : Ideal R}
    (hfin : Module.length R (R ⧸ J) ≠ ⊤) (hJK : J ≤ K) :
    Module.length R (R ⧸ K) = Module.length R (R ⧸ J) ↔ J = K := by
  refine ⟨fun heq ↦ le_antisymm hJK fun x hxK ↦ ?_, fun h ↦ h ▸ rfl⟩
  have h1 := Ideal.length_map_mk_add_length_quotient hJK
  rw [heq] at h1
  have : Subsingleton ↥(Ideal.map (Ideal.Quotient.mk J) K) := Module.length_eq_zero_iff.mp
    (WithTop.add_right_cancel hfin (h1.trans (zero_add _).symm))
  have hx0 : (⟨Ideal.Quotient.mk J x, Ideal.mem_map_of_mem _ hxK⟩ :
      ↥(Ideal.map (Ideal.Quotient.mk J) K)) = 0 := Subsingleton.elim _ _
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrArg Subtype.val hx0)

/-- **Strict Quotient Length Drop**: if `J < K` are ideals in `R`, then
`Module.length R (R ⧸ K) + 1 ≤ Module.length R (R ⧸ J)` (hence `Module.length R (R ⧸ K) <
Module.length R (R ⧸ J)` whenever `Module.length R (R ⧸ J) ≠ ⊤`). -/
theorem Ideal.length_quotient_add_one_le_of_lt {J K : Ideal R} (hJK : J < K) :
    Module.length R (R ⧸ K) + 1 ≤ Module.length R (R ⧸ J) := by
  obtain ⟨x, hxK, hxJ⟩ := exists_mem_notMem_of_lt hJK
  have hne : Ideal.Quotient.mk J x ≠ 0 := by rwa [ne_eq, Ideal.Quotient.eq_zero_iff_mem]
  have : Nontrivial ↥(Ideal.map (Ideal.Quotient.mk J) K) :=
    ⟨⟨⟨Ideal.Quotient.mk J x, Ideal.mem_map_of_mem _ hxK⟩, 0, fun h ↦ hne (congrArg Subtype.val h)⟩⟩
  rw [← Ideal.length_map_mk_add_length_quotient hJK.le, add_comm]
  exact add_le_add_left (Order.one_le_iff_pos.mpr Module.length_pos) _

/-- An ideal `K` in `R` satisfies `1 ≤ Module.length R (R ⧸ K)` if and only if `K ≠ ⊤`. -/
theorem Ideal.one_le_length_quotient_iff_ne_top {K : Ideal R} :
    1 ≤ Module.length R (R ⧸ K) ↔ K ≠ ⊤ :=
  ⟨by rintro hlen rfl; simp at hlen, fun hK ↦ by
    simpa using Ideal.length_quotient_add_one_le_of_lt (lt_top_iff_ne_top.mpr hK)⟩

/-- **Multiplicity-One Criterion for Maximal Ideals**: an ideal `K` in a commutative ring `R` is
maximal if and only if `Module.length R (R ⧸ K) = 1`. -/
theorem Ideal.isMaximal_iff_length_quotient_eq_one {K : Ideal R} :
    K.IsMaximal ↔ Module.length R (R ⧸ K) = 1 :=
  ⟨fun h ↦ Module.length_eq_one_iff.mpr (isSimpleModule_iff_isCoatom.mpr h.out),
    fun hlen ↦ Ideal.isMaximal_def.mpr
      (isSimpleModule_iff_isCoatom.mp (Module.length_eq_one_iff.mp hlen))⟩

/-- If an ideal `K` in `R` has quotient length `Module.length R (R ⧸ K) = 1`, then `K` is prime. -/
theorem Ideal.isPrime_of_length_quotient_eq_one {K : Ideal R}
    (hlen : Module.length R (R ⧸ K) = 1) : K.IsPrime :=
  (Ideal.isMaximal_iff_length_quotient_eq_one.mpr hlen).isPrime

/-- The `R`-linear multiplication-projection map `R →ₗ[R] R ⧸ J` sending `r` to `r * F + J`. -/
def Ideal.mulMkQ (J : Ideal R) (F : R) : R →ₗ[R] R ⧸ J :=
  J.mkQ.comp (LinearMap.mulRight R F)

/-- Definitional characterization of `Ideal.mulMkQ` as `J.mkQ ∘ₗ LinearMap.mulRight R F`. -/
theorem Ideal.mulMkQ_def (J : Ideal R) (F : R) :
    Ideal.mulMkQ J F = J.mkQ.comp (LinearMap.mulRight R F) := rfl

/-- Evaluation of `Ideal.mulMkQ J F` on `r : R` equals `Ideal.Quotient.mk J (r * F)`. -/
@[simp, grind =]
theorem Ideal.mulMkQ_apply (J : Ideal R) (F r : R) :
    Ideal.mulMkQ J F r = Ideal.Quotient.mk J (r * F) := rfl

/-- The kernel of `Ideal.mulMkQ J F` is the colon ideal `J.colon (Ideal.span {F})`. -/
@[simp]
theorem Ideal.ker_mulMkQ_eq_colon_span_singleton (J : Ideal R) (F : R) :
    LinearMap.ker (Ideal.mulMkQ J F) = J.colon (Ideal.span {F}) := by
  ext r
  rw [LinearMap.mem_ker, Ideal.mulMkQ_apply, Ideal.Quotient.eq_zero_iff_mem,
    Ideal.mem_colon_span_singleton]

/-- The range of `Ideal.mulMkQ J F` equals the `R`-submodule restriction of the image of
`J ⊔ Ideal.span {F}` in `R ⧸ J`. -/
theorem Ideal.range_mulMkQ_eq_map_mk (J : Ideal R) (F : R) :
    LinearMap.range (Ideal.mulMkQ J F) =
      (Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {F})).restrictScalars R := by
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [LinearMap.mem_range, Submodule.restrictScalars_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun ⟨a, ha⟩ ↦ ⟨a * F, Ideal.mem_sup_right
      (Ideal.mem_span_singleton.mpr ⟨a, mul_comm a F⟩), by rwa [Ideal.mulMkQ_apply] at ha⟩,
    fun ⟨y, hy, hyr⟩ ↦ ?_⟩
  rcases Submodule.mem_sup.mp hy with ⟨j, hj, z, hz, rfl⟩
  rcases Ideal.mem_span_singleton.mp hz with ⟨a, rfl⟩
  exact ⟨a, by rw [Ideal.mulMkQ_apply, ← hyr, map_add, Ideal.Quotient.eq_zero_iff_mem.mpr hj,
    zero_add, mul_comm]⟩

/-- The canonical `R`-linear equivalence `R ⧸ (J :_R (F)) ≃ₗ[R] (J + (F)) ⧸ J` induced by right
multiplication by `F`. -/
noncomputable def Ideal.quotColonSpanSingletonEquivMap (J : Ideal R) (F : R) :
    (R ⧸ J.colon (Ideal.span {F})) ≃ₗ[R]
      Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {F}) :=
  (Submodule.quotEquivOfEq _ _ (Ideal.ker_mulMkQ_eq_colon_span_singleton J F).symm).trans
    ((LinearMap.quotKerEquivRange (Ideal.mulMkQ J F)).trans
      ((LinearEquiv.ofEq _ _ (Ideal.range_mulMkQ_eq_map_mk J F)).trans (LinearEquiv.refl R _)))

/-- Definitional characterization of `Ideal.quotColonSpanSingletonEquivMap`. -/
theorem Ideal.quotColonSpanSingletonEquivMap_def (J : Ideal R) (F : R) :
    Ideal.quotColonSpanSingletonEquivMap J F =
      (Submodule.quotEquivOfEq _ _ (Ideal.ker_mulMkQ_eq_colon_span_singleton J F).symm).trans
        ((LinearMap.quotKerEquivRange (Ideal.mulMkQ J F)).trans
          ((LinearEquiv.ofEq _ _ (Ideal.range_mulMkQ_eq_map_mk J F)).trans
            (LinearEquiv.refl R _))) := rfl

/-- Evaluation of `Ideal.quotColonSpanSingletonEquivMap J F` on `r + (J :_R (F))`. -/
@[simp, grind =]
theorem Ideal.quotColonSpanSingletonEquivMap_mk (J : Ideal R) (F r : R) :
    (Ideal.quotColonSpanSingletonEquivMap J F
        (Ideal.Quotient.mk (J.colon (Ideal.span {F})) r) : R ⧸ J) =
      Ideal.Quotient.mk J (r * F) := rfl

/-- Action of `(Ideal.quotColonSpanSingletonEquivMap J F).symm` on the product class
`mk J r * mk J F`. -/
@[simp, grind =]
theorem Ideal.quotColonSpanSingletonEquivMap_symm_mk (J : Ideal R) (F r : R)
    (h : Ideal.Quotient.mk J r * Ideal.Quotient.mk J F ∈
      Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {F})) :
    (Ideal.quotColonSpanSingletonEquivMap J F).symm
        ⟨Ideal.Quotient.mk J r * Ideal.Quotient.mk J F, h⟩ =
      Ideal.Quotient.mk (J.colon (Ideal.span {F})) r := by
  apply (Ideal.quotColonSpanSingletonEquivMap J F).injective; ext; simp [← map_mul]

/-- The injective `R`-linear map `R ⧸ J.colon (Ideal.span {F}) →ₗ[R] R ⧸ J` descended from
`Ideal.mulMkQ J F`. -/
def Ideal.quotColonSpanSingletonLift (J : Ideal R) (F : R) :
    (R ⧸ J.colon (Ideal.span {F})) →ₗ[R] R ⧸ J :=
  Submodule.liftQ (J.colon (Ideal.span {F})) (Ideal.mulMkQ J F)
    (Ideal.ker_mulMkQ_eq_colon_span_singleton J F).ge

/-- Definitional characterization of `Ideal.quotColonSpanSingletonLift` via `Submodule.liftQ`. -/
theorem Ideal.quotColonSpanSingletonLift_def (J : Ideal R) (F : R) :
    Ideal.quotColonSpanSingletonLift J F =
      Submodule.liftQ (J.colon (Ideal.span {F})) (Ideal.mulMkQ J F)
        (Ideal.ker_mulMkQ_eq_colon_span_singleton J F).ge := rfl

/-- Evaluation of `Ideal.quotColonSpanSingletonLift J F` on a residue class `r + (J :_R (F))`. -/
@[simp, grind =]
theorem Ideal.quotColonSpanSingletonLift_mk (J : Ideal R) (F r : R) :
    Ideal.quotColonSpanSingletonLift J F (Ideal.Quotient.mk (J.colon (Ideal.span {F})) r) =
      Ideal.Quotient.mk J (r * F) := rfl

/-- Multiplication by `F` induces an injective `R`-linear map
`R ⧸ J.colon (Ideal.span {F}) →ₗ[R] R ⧸ J`. -/
theorem Ideal.quotColonSpanSingletonLift_injective (J : Ideal R) (F : R) :
    Function.Injective (Ideal.quotColonSpanSingletonLift J F) :=
  LinearMap.ker_eq_bot.mp (by
    rw [Ideal.quotColonSpanSingletonLift_def, Submodule.ker_liftQ,
      Ideal.ker_mulMkQ_eq_colon_span_singleton, Submodule.mkQ_map_self])

/-- The range of `Ideal.quotColonSpanSingletonLift J F` in `R ⧸ J` is the image of
`J ⊔ Ideal.span {F}`. -/
theorem Ideal.range_quotColonSpanSingletonLift (J : Ideal R) (F : R) :
    LinearMap.range (Ideal.quotColonSpanSingletonLift J F) =
      (Ideal.map (Ideal.Quotient.mk J) (J ⊔ Ideal.span {F})).restrictScalars R := by
  rw [Ideal.quotColonSpanSingletonLift_def, Submodule.range_liftQ, Ideal.range_mulMkQ_eq_map_mk]

/-- Exactness at `R ⧸ J` of `0 → R ⧸ (J :_R (F)) → R ⧸ J → R ⧸ (J + (F)) → 0`. -/
theorem Ideal.exact_quotColonSpanSingletonLift_factor (J : Ideal R) (F : R) :
    Function.Exact (Ideal.quotColonSpanSingletonLift J F)
      (Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {F})) := by
  rw [LinearMap.exact_iff, Ideal.range_quotColonSpanSingletonLift]
  ext x
  obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hfac : Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {F}) (Ideal.Quotient.mk J r) =
      Ideal.Quotient.mk (J ⊔ Ideal.span {F}) r := rfl
  rw [LinearMap.mem_ker, hfac, Ideal.Quotient.eq_zero_iff_mem, Submodule.restrictScalars_mem,
    Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective]
  refine ⟨fun hr ↦ ⟨r, hr, rfl⟩, fun ⟨y, hy, hyr⟩ ↦ ?_⟩
  simpa using (J ⊔ Ideal.span {F}).sub_mem hy (Ideal.mem_sup_left (Ideal.Quotient.eq.mp hyr))

/-- **Colon Short Exact Sequence Length Additivity**: for any ideal `J` in `R` and element `F : R`,
`Module.length R (R ⧸ J.colon (Ideal.span {F})) + Module.length R (R ⧸ (J ⊔ Ideal.span {F})) =
Module.length R (R ⧸ J)`. -/
theorem Ideal.length_quotient_colon_add_length_quotient_sup (J : Ideal R) (F : R) :
    Module.length R (R ⧸ J.colon (Ideal.span {F})) +
      Module.length R (R ⧸ (J ⊔ Ideal.span {F})) =
      Module.length R (R ⧸ J) :=
  (Module.length_eq_add_of_exact (Ideal.quotColonSpanSingletonLift J F)
    (Submodule.factor (le_sup_left : J ≤ J ⊔ Ideal.span {F}))
    (Ideal.quotColonSpanSingletonLift_injective J F) (Submodule.factor_surjective le_sup_left)
    (Ideal.exact_quotColonSpanSingletonLift_factor J F)).symm

end QuotientLengthAndColonExactSequence

section ArtinianGorensteinColonDuality

variable {R S : Type*} [CommRing R] [CommRing S]

/-- For any ideal `I` of a commutative ring `R`, `I.socle R` coincides with the colon annihilator
`(⊥ : Ideal R).colon I`. -/
theorem Ideal.socle_self_eq_bot_colon (I : Ideal R) :
    I.socle R = (⊥ : Ideal R).colon I := by
  ext x
  simp only [Ideal.mem_socle_iff, Submodule.mem_colon, SetLike.mem_coe, Submodule.mem_bot,
    smul_eq_mul, mul_comm]

/-- For any ideal `I` of a commutative ring `R`, `(⊥ : Ideal R).colon I` coincides with
`Submodule.torsionBySet R R I`. -/
theorem Ideal.bot_colon_eq_torsionBySet (I : Ideal R) :
    (⊥ : Ideal R).colon I = Submodule.torsionBySet R R I := by
  ext x
  rw [Submodule.mem_colon, Submodule.mem_torsionBySet_iff]
  refine ⟨fun h ⟨a, ha⟩ ↦ ?_, fun h a ha ↦ ?_⟩
  · simpa only [smul_eq_mul, mul_comm] using (Submodule.mem_bot (R := R)).mp (h a ha)
  · simpa only [Submodule.mem_bot, smul_eq_mul, mul_comm] using (h ⟨a, ha⟩ : a * x = 0)

/-- Characterization of `IsLocalRing.IsGorensteinArtin S` via the maximal-ideal colon annihilator
`(⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S)` over an Artinian local ring. -/
theorem IsLocalRing.isGorensteinArtin_iff_bot_colon [IsLocalRing S] [IsArtinianRing S] :
    IsLocalRing.IsGorensteinArtin S ↔
      Module.length S ↥((⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S)) = 1 := by
  rw [IsLocalRing.isGorensteinArtin_iff, Ideal.socle_self_eq_bot_colon]

/-- Characterization of `IsLocalRing.IsGorensteinArtin S` via
`Submodule.torsionBySet S S (IsLocalRing.maximalIdeal S)` over an Artinian local ring. -/
theorem IsLocalRing.isGorensteinArtin_iff_torsionBySet [IsLocalRing S] [IsArtinianRing S] :
    IsLocalRing.IsGorensteinArtin S ↔
      Module.length S (Submodule.torsionBySet S S (IsLocalRing.maximalIdeal S)) = 1 := by
  rw [IsLocalRing.isGorensteinArtin_iff_bot_colon, Ideal.bot_colon_eq_torsionBySet]

/-- Over an Artinian local ring `S`, `IsLocalRing.IsGorensteinArtin S` holds if and only if
`(⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S)` is a simple `S`-module. -/
theorem IsLocalRing.isGorensteinArtin_iff_isSimpleModule_bot_colon [IsLocalRing S]
    [IsArtinianRing S] :
    IsLocalRing.IsGorensteinArtin S ↔
      IsSimpleModule S ↥((⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S)) := by
  rw [IsLocalRing.isGorensteinArtin_iff_bot_colon, Module.length_eq_one_iff]

/-- **Annihilator Length Bound under Ideal Covering Relations**: over a commutative local ring `R`,
`I ⋖ J` implies `Module.length R ↥((⊥ : Ideal R).colon I) ≤
Module.length R ↥((⊥ : Ideal R).colon J) +
Module.length R ↥((⊥ : Ideal R).colon (IsLocalRing.maximalIdeal R))`. -/
theorem Ideal.length_bot_colon_le_add_of_covBy [IsLocalRing R] {I J : Ideal R} (hIJ : I ⋖ J) :
    Module.length R ↥((⊥ : Ideal R).colon I) ≤
      Module.length R ↥((⊥ : Ideal R).colon J) +
        Module.length R ↥((⊥ : Ideal R).colon (IsLocalRing.maximalIdeal R)) := by
  rw [← Ideal.socle_self_eq_bot_colon, ← Ideal.socle_self_eq_bot_colon,
    ← Ideal.socle_self_eq_bot_colon]
  exact Ideal.length_socle_le_add_of_covBy hIJ

/-- **Ikeda–Nakayama Colon Length Duality**: over an Artinian Gorenstein local ring `S`, every ideal
`I` of `S` satisfies `Module.length S ↥((⊥ : Ideal S).colon I) + Module.length S I =
Module.length S S`. -/
theorem IsLocalRing.IsGorensteinArtin.length_bot_colon_add_length
    [IsLocalRing S] [IsArtinianRing S]
    (hG : IsLocalRing.IsGorensteinArtin S) (I : Ideal S) :
    Module.length S ↥((⊥ : Ideal S).colon I) + Module.length S I = Module.length S S := by
  rw [← Ideal.socle_self_eq_bot_colon]
  exact hG.length_socle_add_length I

/-- **Ikeda–Nakayama Annihilator–Quotient Length Equality**: over an Artinian Gorenstein local ring
`S`, every ideal `I` of `S` satisfies `Module.length S ↥((⊥ : Ideal S).colon I) =
Module.length S (S ⧸ I)`. -/
theorem IsLocalRing.IsGorensteinArtin.length_bot_colon_eq_length_quotient
    [IsLocalRing S] [IsArtinianRing S]
    (hG : IsLocalRing.IsGorensteinArtin S) (I : Ideal S) :
    Module.length S ↥((⊥ : Ideal S).colon I) = Module.length S (S ⧸ I) := by
  rw [← Ideal.socle_self_eq_bot_colon]
  exact hG.length_socle_eq_length_quotient I

/-- **Ikeda–Nakayama Double-Annihilator Identity**: over an Artinian Gorenstein local ring `S`,
every ideal `I` of `S` equals `(⊥ : Ideal S).colon ((⊥ : Ideal S).colon I)`. -/
theorem IsLocalRing.IsGorensteinArtin.bot_colon_bot_colon_eq_self
    [IsLocalRing S] [IsArtinianRing S]
    (hG : IsLocalRing.IsGorensteinArtin S) (I : Ideal S) :
    (⊥ : Ideal S).colon ((⊥ : Ideal S).colon I) = I := by
  have h := hG.socle_socle_eq_self I
  rwa [Ideal.socle_self_eq_bot_colon, Ideal.socle_self_eq_bot_colon] at h

private lemma bot_colon_inf_eq_sup_bot_colon_of_double_colon
    (hcol : ∀ I : Ideal S, (⊥ : Ideal S).colon ((⊥ : Ideal S).colon I) = I) (I₁ I₂ : Ideal S) :
    (⊥ : Ideal S).colon ((I₁ ⊓ I₂ : Ideal S) : Set S) =
      (⊥ : Ideal S).colon I₁ ⊔ (⊥ : Ideal S).colon I₂ := by
  have h12 : (I₁ ⊓ I₂ : Ideal S) =
      (⊥ : Ideal S).colon
        (((⊥ : Ideal S).colon I₁ ⊔ (⊥ : Ideal S).colon I₂ : Ideal S) : Set S) := by
    rw [Ideal.colon_set_sup, hcol I₁, hcol I₂]
  rw [h12, hcol ((⊥ : Ideal S).colon I₁ ⊔ (⊥ : Ideal S).colon I₂)]

/-- **Ikeda–Nakayama Intersection–Sum Duality**: over an Artinian Gorenstein local ring `S`,
`(⊥ : Ideal S).colon (I₁ ⊓ I₂) = (⊥ : Ideal S).colon I₁ ⊔ (⊥ : Ideal S).colon I₂`. -/
theorem IsLocalRing.IsGorensteinArtin.bot_colon_inf_eq_sup_bot_colon
    [IsLocalRing S] [IsArtinianRing S]
    (hG : IsLocalRing.IsGorensteinArtin S) (I₁ I₂ : Ideal S) :
    (⊥ : Ideal S).colon ((I₁ ⊓ I₂ : Ideal S) : Set S) =
      (⊥ : Ideal S).colon I₁ ⊔ (⊥ : Ideal S).colon I₂ :=
  bot_colon_inf_eq_sup_bot_colon_of_double_colon hG.bot_colon_bot_colon_eq_self I₁ I₂

/-- Over a Noetherian commutative ring `S`, if every ideal `I` satisfies
`(⊥ : Ideal S).colon ((⊥ : Ideal S).colon I) = I`, then `Module.Baer S S` holds. -/
theorem Ideal.baer_of_bot_colon_bot_colon_eq [IsNoetherianRing S]
    (hcol : ∀ I : Ideal S, (⊥ : Ideal S).colon ((⊥ : Ideal S).colon I) = I) :
    Module.Baer S S :=
  Ideal.baer_of_socle_socle_eq fun I ↦ by simpa only [Ideal.socle_self_eq_bot_colon] using hcol I

variable (S) in
/-- Over any commutative Artinian local ring `S`, the maximal-ideal colon socle satisfies
`1 ≤ Module.length S ↥((⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S))`. -/
theorem IsLocalRing.one_le_length_bot_colon_maximalIdeal [IsLocalRing S] [IsArtinianRing S] :
    1 ≤ Module.length S ↥((⊥ : Ideal S).colon (IsLocalRing.maximalIdeal S)) := by
  rw [← Ideal.socle_self_eq_bot_colon]
  exact Ideal.one_le_length_socle_maximalIdeal (R := S) (M := S)

/-- **Self-Injectivity Characterization of Artinian Gorenstein Local Rings**: over a commutative
Artinian local ring `S`, `IsLocalRing.IsGorensteinArtin S` holds if and only if
`Module.Injective S S` holds. -/
theorem IsLocalRing.isGorensteinArtin_iff_injective [IsLocalRing S] [IsArtinianRing S] :
    IsLocalRing.IsGorensteinArtin S ↔ Module.Injective S S := by
  rw [IsLocalRing.isGorensteinArtin_iff_baer, Module.Baer.iff_injective]

private theorem baer_op_of_baer (h : Module.Baer R R) : Module.Baer Rᵐᵒᵖ R := fun I g ↦ by
  let e := RingEquiv.toOpposite R
  let g' : I.comap e.toRingHom →ₗ[R] R :=
    { toFun := fun x ↦ g ⟨e x.val, x.property⟩
      map_add' := fun x y ↦
        (congrArg g (Subtype.ext (map_add e x.val y.val))).trans
            (g.map_add ⟨e x.val, x.property⟩ ⟨e y.val, y.property⟩)
      map_smul' := fun r x ↦ by
        have h : g ⟨e (r • x).val, (r • x).property⟩ = e r • g ⟨e x.val, x.property⟩ :=
          (congrArg g (Subtype.ext (map_mul e r x.val))).trans (g.map_smul
              (e r) ⟨e x.val, x.property⟩)
        rw [h]
        simp [e, MulOpposite.smul_eq_mul_unop, mul_comm] }
  obtain ⟨h', hh'⟩ := h (I.comap e.toRingHom) g'
  refine ⟨LinearMap.toSpanSingleton Rᵐᵒᵖ R (h' 1), fun x hx ↦ ?_⟩
  have h1 : x • h' 1 = h' x.unop := by
    simpa [MulOpposite.smul_eq_mul_unop, mul_comm] using (h'.map_smul x.unop 1).symm
  exact h1.trans <| (hh' x.unop (by simpa [e] using hx)).trans <|
    congrArg g (Subtype.ext (e.apply_symm_apply x))

/-- Every Artinian Gorenstein local ring `S` is two-sided Iwanaga–Gorenstein
(`TauCeti.IsIwanagaGorenstein S`). -/
theorem IsLocalRing.IsGorensteinArtin.isIwanagaGorenstein [IsLocalRing S] [IsArtinianRing S]
    (hG : IsLocalRing.IsGorensteinArtin S) : TauCeti.IsIwanagaGorenstein S := by
  let _ : Module.Injective S S := hG.injective
  let _ : Module.Injective Sᵐᵒᵖ S := (baer_op_of_baer hG.baer).injective
  have : Module.Finite S Sᵐᵒᵖ := Module.Finite.equiv (MulOpposite.opLinearEquiv S)
  have : IsNoetherianRing Sᵐᵒᵖ := isNoetherian_of_tower S inferInstance
  exact TauCeti.IsIwanagaGorenstein.of_injective S

/-- Every Artinian Gorenstein local ring `S` has bounded left and right self-injective dimension
`≤ 0`. -/
theorem IsLocalRing.IsGorensteinArtin.hasInjectiveDimensionLE_zero
    [IsLocalRing S] [IsArtinianRing S] (hG : IsLocalRing.IsGorensteinArtin S) :
    CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of S S) 0 ∧
      CategoryTheory.HasInjectiveDimensionLE (ModuleCat.of Sᵐᵒᵖ S) 0 := by
  let _ : Module.Injective S S := hG.injective
  let _ : Module.Injective Sᵐᵒᵖ S := (baer_op_of_baer hG.baer).injective
  have := Module.injective_object_of_injective_module S S
  have := Module.injective_object_of_injective_module Sᵐᵒᵖ S
  exact ⟨inferInstance, inferInstance⟩

/-- Every Artinian Gorenstein local ring `S` has exact left and right self-injective dimension
`0`. -/
theorem IsLocalRing.IsGorensteinArtin.injectiveDimension_eq_zero
    [IsLocalRing S] [IsArtinianRing S] (hG : IsLocalRing.IsGorensteinArtin S) :
    CategoryTheory.injectiveDimension (ModuleCat.of S S) = 0 ∧
      CategoryTheory.injectiveDimension (ModuleCat.of Sᵐᵒᵖ S) = 0 := by
  obtain ⟨hL, hR⟩ := hG.hasInjectiveDimensionLE_zero
  have hneL : CategoryTheory.injectiveDimension (ModuleCat.of S S) ≠ ⊥ := fun hb ↦
    not_subsingleton S ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of S S)).mp
      ((CategoryTheory.injectiveDimension_eq_bot_iff _).mp hb))
  have hneR : CategoryTheory.injectiveDimension (ModuleCat.of Sᵐᵒᵖ S) ≠ ⊥ := fun hb ↦
    not_subsingleton S ((ModuleCat.isZero_iff_subsingleton (M := ModuleCat.of Sᵐᵒᵖ S)).mp
      ((CategoryTheory.injectiveDimension_eq_bot_iff _).mp hb))
  obtain ⟨dL, hdL⟩ := WithBot.ne_bot_iff_exists.mp hneL
  obtain ⟨dR, hdR⟩ := WithBot.ne_bot_iff_exists.mp hneR
  exact ⟨le_antisymm ((CategoryTheory.injectiveDimension_le_iff _ 0).mpr hL)
      (hdL ▸ WithBot.coe_le_coe.mpr zero_le),
    le_antisymm ((CategoryTheory.injectiveDimension_le_iff _ 0).mpr hR)
      (hdR ▸ WithBot.coe_le_coe.mpr zero_le)⟩

end ArtinianGorensteinColonDuality

section PrincipalAnnihilatorQuotientDuality

variable {A : Type*} [CommRing A]

/-- For any ideals `G, J` of `A`, the image of `G.colon J` in `A ⧸ G` equals the annihilator
`(⊥ : Ideal (A ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J)`. -/
theorem Ideal.map_mk_colon_eq_bot_colon_map (G J : Ideal A) :
    Ideal.map (Ideal.Quotient.mk G) (G.colon J) =
      (⊥ : Ideal (A ⧸ G)).colon (Ideal.map (Ideal.Quotient.mk G) J) := by
  ext x; obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective x
  rw [Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective, Ideal.mem_colon_set_iff]
  constructor
  · rintro ⟨y, hy, hyr⟩ a ha
    obtain ⟨j, hjJ, rfl⟩ := (Ideal.mem_map_iff_of_surjective _ Ideal.Quotient.mk_surjective).mp ha
    rw [Submodule.mem_bot, ← hyr, ← map_mul, Ideal.Quotient.eq_zero_iff_mem]
    exact Ideal.mem_colon_set_iff.mp hy j hjJ
  · refine fun h ↦ ⟨r, Ideal.mem_colon_set_iff.mpr fun j hj ↦ ?_, rfl⟩
    rw [← Ideal.Quotient.eq_zero_iff_mem, map_mul, ← Submodule.mem_bot (R := A ⧸ G)]
    exact h (Ideal.Quotient.mk G j) (Ideal.mem_map_of_mem _ hj)

private lemma maximalIdeal_mul_span_singleton_covBy [IsLocalRing A] {u : A} (hu : u ≠ 0) :
    IsLocalRing.maximalIdeal A * Ideal.span ({u} : Set A) ⋖ Ideal.span ({u} : Set A) := by
  set U : Ideal A := Ideal.span ({u} : Set A)
  set mA : Ideal A := IsLocalRing.maximalIdeal A
  have hjac : mA ≤ Ring.jacobson A := by
    rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
  have hne : mA * U ≠ U := fun heq ↦ hu <| (Submodule.mem_bot (R := A)).mp <|
    (Submodule.eq_bot_of_le_smul_of_le_jacobson mA U (Submodule.fg_span_singleton u)
      (by rw [smul_eq_mul, heq]) hjac) ▸ Ideal.subset_span rfl
  refine ⟨lt_of_le_of_ne Ideal.mul_le_right hne, fun L h1L hLU ↦ ?_⟩
  obtain ⟨x, hxL, hx_not⟩ := exists_mem_notMem_of_lt h1L
  rcases Ideal.mem_span_singleton.mp (hLU.le hxL) with ⟨r, rfl⟩
  have hr_unit : IsUnit r := by_contra fun hr_not ↦
    hx_not (mul_comm r u ▸ Submodule.mul_mem_mul
      (by_contra fun h ↦ hr_not (IsLocalRing.notMem_maximalIdeal.mp h)) (Ideal.subset_span rfl))
  have hmul : (↑hr_unit.unit⁻¹ : A) * (u * r) = u := by
    calc (↑hr_unit.unit⁻¹ : A) * (u * r) = u * (r * ↑hr_unit.unit⁻¹) := by ring
      _ = u := by rw [IsUnit.mul_val_inv, mul_one]
  exact hLU.not_ge (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr
    (hmul ▸ L.smul_mem (↑hr_unit.unit⁻¹ : A) hxL)))

/-- **Quotient Socle Covering Criterion**: over a commutative local ring `A`, an Artinian local
quotient `A ⧸ J` satisfies `IsLocalRing.IsGorensteinArtin (A ⧸ J)` if and only if
`J ⋖ J.colon (IsLocalRing.maximalIdeal A)` is a covering relation of ideals in `A`. -/
theorem IsLocalRing.isGorensteinArtin_quotient_iff_covBy_colon_maximalIdeal [IsLocalRing A]
    (J : Ideal A) [IsLocalRing (A ⧸ J)] [IsArtinianRing (A ⧸ J)] :
    IsLocalRing.IsGorensteinArtin (A ⧸ J) ↔
      J ⋖ J.colon (IsLocalRing.maximalIdeal A) := by
  set M : Ideal A := J.colon (IsLocalRing.maximalIdeal A)
  rw [IsLocalRing.isGorensteinArtin_iff_bot_colon,
    ← IsLocalRing.map_maximalIdeal_of_surjective (Ideal.Quotient.mk J) Ideal.Quotient.mk_surjective,
    ← Ideal.map_mk_colon_eq_bot_colon_map,
    ← Module.length_eq_of_surjective (Ideal.Quotient.mk_surjective (I := J))]
  have e : ↥((Ideal.map (Ideal.Quotient.mk J) M).restrictScalars A) ≃ₗ[A]
      ↥(Ideal.map (Ideal.Quotient.mk J) M) := LinearEquiv.refl A _
  rw [← e.length_eq, map_mk_restrictScalars_eq_map_mkQ, TauCeti.length_map_mkQ,
    Module.length_eq_one_iff, covBy_iff_quot_is_simple Ideal.le_colon]

/-- Over an Artinian Gorenstein local ring `A`, double-annihilator duality reverses covering
relations of ideals: `(⊥ : Ideal A).colon I₂ ⋖ (⊥ : Ideal A).colon I₁ ↔ I₁ ⋖ I₂`. -/
theorem IsLocalRing.IsGorensteinArtin.covBy_bot_colon_iff [IsLocalRing A] [IsArtinianRing A]
    (hGA : IsLocalRing.IsGorensteinArtin A) {I₁ I₂ : Ideal A} :
    (⊥ : Ideal A).colon I₂ ⋖ (⊥ : Ideal A).colon I₁ ↔ I₁ ⋖ I₂ := by
  have hlt_iff : ∀ J₁ J₂ : Ideal A,
      (⊥ : Ideal A).colon J₂ < (⊥ : Ideal A).colon J₁ ↔ J₁ < J₂ := fun J₁ J₂ ↦
    ⟨fun h ↦ lt_of_le_of_ne (by
      rw [← hGA.bot_colon_bot_colon_eq_self J₁, ← hGA.bot_colon_bot_colon_eq_self J₂]
      exact Submodule.colon_mono le_rfl h.le) fun heq ↦ h.ne (by rw [heq]),
    fun h ↦ lt_of_le_of_ne (Submodule.colon_mono le_rfl h.le) fun heq ↦ h.ne (by
      rw [← hGA.bot_colon_bot_colon_eq_self J₁, ← hGA.bot_colon_bot_colon_eq_self J₂, heq])⟩
  refine ⟨fun ⟨hlt, hcov⟩ ↦ ⟨(hlt_iff I₁ I₂).mp hlt, fun L h1L hL2 ↦
      hcov ((hlt_iff L I₂).mpr hL2) ((hlt_iff I₁ L).mpr h1L)⟩,
    fun ⟨hlt, hcov⟩ ↦ ⟨(hlt_iff I₁ I₂).mpr hlt, fun L h2L hL1 ↦ ?_⟩⟩
  exact hcov ((hlt_iff I₁ ((⊥ : Ideal A).colon L)).mp (by rwa [hGA.bot_colon_bot_colon_eq_self L]))
    ((hlt_iff ((⊥ : Ideal A).colon L) I₂).mp (by rwa [hGA.bot_colon_bot_colon_eq_self L]))

private lemma isGorensteinArtin_quotient_iff_covBy_mul_bot_colon
    [IsLocalRing A] [IsArtinianRing A] (hGA : IsLocalRing.IsGorensteinArtin A)
    {J : Ideal A} [IsLocalRing (A ⧸ J)] :
    IsLocalRing.IsGorensteinArtin (A ⧸ J) ↔
      IsLocalRing.maximalIdeal A * ((⊥ : Ideal A).colon J) ⋖ (⊥ : Ideal A).colon J := by
  rw [IsLocalRing.isGorensteinArtin_quotient_iff_covBy_colon_maximalIdeal J]
  set K : Ideal A := (⊥ : Ideal A).colon J
  have hJK : J = (⊥ : Ideal A).colon K := (hGA.bot_colon_bot_colon_eq_self J).symm
  have hcol : J.colon (IsLocalRing.maximalIdeal A) =
      (⊥ : Ideal A).colon ((IsLocalRing.maximalIdeal A * K : Ideal A) : Set A) := by
    rw [hJK, ← Ideal.colon_set_mul, Ideal.mul_comm]
  rw [hcol]
  conv_lhs => rw [hJK]
  exact hGA.covBy_bot_colon_iff

/-- **Principal-Annihilator Characterization of Gorenstein Artinian Quotients**: over an Artinian
Gorenstein local ring `A`, a local quotient `A ⧸ J` is Artinian Gorenstein if and only if
`J = (⊥ : Ideal A).colon (Ideal.span {u})` for some nonzero element `u ∈ A`. -/
theorem IsLocalRing.IsGorensteinArtin.quotient_iff_exists_bot_colon_span_singleton
    [IsLocalRing A] [IsArtinianRing A] (hGA : IsLocalRing.IsGorensteinArtin A)
    (J : Ideal A) [IsLocalRing (A ⧸ J)] :
    IsLocalRing.IsGorensteinArtin (A ⧸ J) ↔
      ∃ u : A, u ≠ 0 ∧ J = (⊥ : Ideal A).colon (Ideal.span ({u} : Set A)) := by
  constructor
  · intro hGJ
    set K : Ideal A := (⊥ : Ideal A).colon J
    set mA : Ideal A := IsLocalRing.maximalIdeal A
    have hcov_K : mA * K ⋖ K := (isGorensteinArtin_quotient_iff_covBy_mul_bot_colon hGA).mp hGJ
    obtain ⟨u, huK, hu_not⟩ := exists_mem_notMem_of_lt hcov_K.lt
    have hle_sup : mA * K ⊔ Ideal.span ({u} : Set A) ≤ K :=
      sup_le Ideal.mul_le_right (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr huK))
    have hsup_eq : mA * K ⊔ Ideal.span ({u} : Set A) = K :=
      (hcov_K.eq_or_eq le_sup_left hle_sup).resolve_left
        fun heq ↦ hu_not (heq ▸ Ideal.mem_sup_right (Ideal.subset_span rfl))
    have hjac : mA ≤ Ring.jacobson A := by
      rw [← Ideal.jacobson_bot]; exact (IsLocalRing.jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    have hspan : K = Ideal.span ({u} : Set A) := le_antisymm
      (Submodule.le_of_le_smul_of_le_jacobson (IsNoetherian.noetherian K) hjac
        (by rw [smul_eq_mul, sup_comm, hsup_eq]))
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr huK))
    exact ⟨u, fun h0 ↦ hu_not (h0 ▸ (mA * K).zero_mem),
      by rw [← hspan, hGA.bot_colon_bot_colon_eq_self]⟩
  · rintro ⟨u, hu, hJ⟩
    have : IsLocalRing (A ⧸ (⊥ : Ideal A).colon (Ideal.span ({u} : Set A))) := hJ ▸ inferInstance
    refine (Ideal.quotEquivOfEq hJ).isGorensteinArtin_iff.mpr ?_
    rw [isGorensteinArtin_quotient_iff_covBy_mul_bot_colon hGA, hGA.bot_colon_bot_colon_eq_self]
    exact maximalIdeal_mul_span_singleton_covBy hu

/-- **Relative Principal-Colon Characterization of Gorenstein Artinian Quotients**: over a
commutative Artinian ring `A`, if `I ≤ J` and `A ⧸ I` is an Artinian Gorenstein local ring, then a
local quotient `A ⧸ J` is Artinian Gorenstein if and only if `J = I.colon (Ideal.span {u})` for
some `u ∉ I`. -/
theorem IsLocalRing.IsGorensteinArtin.quotient_iff_exists_colon_span_singleton [IsArtinianRing A]
    {I J : Ideal A} (hIJ : I ≤ J) [IsLocalRing (A ⧸ I)] [IsLocalRing (A ⧸ J)]
    (hGI : IsLocalRing.IsGorensteinArtin (A ⧸ I)) :
    IsLocalRing.IsGorensteinArtin (A ⧸ J) ↔
      ∃ u : A, u ∉ I ∧ J = I.colon (Ideal.span ({u} : Set A)) := by
  let J' : Ideal (A ⧸ I) := Ideal.map (Ideal.Quotient.mk I) J
  let e : (A ⧸ I) ⧸ J' ≃+* A ⧸ J := DoubleQuot.quotQuotEquivQuotOfLE hIJ
  have : Nontrivial ((A ⧸ I) ⧸ J') := e.toEquiv.nontrivial
  have : IsLocalRing ((A ⧸ I) ⧸ J') := IsLocalRing.of_surjective' e.symm.toRingHom e.symm.surjective
  have hmap (u : A) : Ideal.map (Ideal.Quotient.mk I) (I.colon (Ideal.span ({u} : Set A))) =
      (⊥ : Ideal (A ⧸ I)).colon (Ideal.span ({Ideal.Quotient.mk I u} : Set (A ⧸ I))) := by
    rw [Ideal.map_mk_colon_eq_bot_colon_map, Ideal.map_span, Set.image_singleton]
  rw [← e.isGorensteinArtin_iff, hGI.quotient_iff_exists_bot_colon_span_singleton J']
  constructor
  · rintro ⟨u', hu'0, hJ'eq⟩
    obtain ⟨u, rfl⟩ := Ideal.Quotient.mk_surjective u'
    refine ⟨u, fun h ↦ hu'0 (Ideal.Quotient.eq_zero_iff_mem.mpr h), ?_⟩
    rw [← hmap u] at hJ'eq
    have hcomap := congrArg (Ideal.comap (Ideal.Quotient.mk I)) hJ'eq
    simpa only [J', Ideal.comap_map_of_surjective _ Ideal.Quotient.mk_surjective,
      ← RingHom.ker_eq_comap_bot, Ideal.mk_ker, sup_of_le_left hIJ,
      sup_of_le_left (Ideal.le_colon : I ≤ I.colon _)] using hcomap
  · rintro ⟨u, huI, rfl⟩
    exact ⟨Ideal.Quotient.mk I u, fun h ↦ huI (Ideal.Quotient.eq_zero_iff_mem.mp h), hmap u⟩

end PrincipalAnnihilatorQuotientDuality

section Witnesses

namespace IsLocalRing

/-- Local ring instance on `ZMod 4`, realized as `ZMod (2 ^ 2)`. -/
scoped instance instIsLocalRingZMod4 : IsLocalRing (ZMod 4) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  exact inferInstanceAs (IsLocalRing (ZMod (2 ^ 2)))

/-- The finite non-field local ring `ZMod 4` is an Artinian Gorenstein local ring. -/
scoped instance instIsGorensteinArtinZMod4 : IsLocalRing.IsGorensteinArtin (ZMod 4) :=
  IsLocalRing.isGorensteinArtin_iff_baer.mpr (Module.Baer.zmod_self 4)

end IsLocalRing

/-- The Artinian Gorenstein local ring `ZMod 4` is not a field (`2 * 2 = 0` with `2 ≠ 0`). -/
theorem ZMod.not_isField_four : ¬ IsField (ZMod 4) := fun hF ↦ by
  obtain ⟨u, hu⟩ := hF.mul_inv_cancel (by decide : (2 : ZMod 4) ≠ 0)
  have h0 : (2 : ZMod 4) * (2 * u) = 2 * 1 := congrArg ((2 : ZMod 4) * ·) hu
  rw [← mul_assoc, show (2 : ZMod 4) * 2 = 0 by decide, zero_mul] at h0
  exact absurd h0 (by decide)

end Witnesses
