module

public import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import TauCeti.AlgebraicGeometry.BaseChangeSection

/-!
# Relative Graph Morphisms and Pullback Immersion Inheritance

For composable morphisms of schemes `f : X ⟶ Y` and `g : Y ⟶ Z`, the relative graph morphism
`f.graphOver g : X ⟶ pullback (f ≫ g) g` is the unique pullback lift with projections `𝟙 X` and
`f`, exhibiting `f` as a split-monomorphic immersion followed by `pullback.snd (f ≫ g) g` and
arising as the base change of `pullback.diagonal g` along `f ×_Z 𝟙 Y`. We bridge `f.graphOver g`
to `TauCeti.AlgebraicGeometry.graphSection`, establish unconditional split-monomorphism and
immersion structure together with quasi-compact, closed-immersion, separated, proper, and
open-immersion inheritance from `g`, witness non-vacuity on `Spec ℤ`, and prove sharpness of
`[LocallyOfFiniteType g]` in `instIsOpenImmersionGraphOver` via `ℕ → ZMod 2` over `ZMod 2`.

## Main declarations

* `AlgebraicGeometry.Scheme.Hom.graphOver`,
  `AlgebraicGeometry.Scheme.Hom.graphOver_eq_graphSection`,
  `AlgebraicGeometry.Scheme.Hom.eq_graphOver_iff`,
  `AlgebraicGeometry.Scheme.Hom.graphOver_id_left`.
* `AlgebraicGeometry.Scheme.Hom.isPullback_graphOver_diagonal`,
  `AlgebraicGeometry.Scheme.Hom.isPullback_diagonal_graphOver`,
  `AlgebraicGeometry.Scheme.Hom.instIsSplitMonoGraphOver`,
  `AlgebraicGeometry.Scheme.Hom.instIsImmersionGraphOver`.
* `AlgebraicGeometry.Scheme.Hom.instQuasiCompactGraphOver`,
  `AlgebraicGeometry.Scheme.Hom.instIsClosedImmersionGraphOver`,
  `AlgebraicGeometry.Scheme.Hom.isProper_graphOver`,
  `AlgebraicGeometry.Scheme.Hom.isOpenImmersion_graphOver_of_diagonal`,
  `AlgebraicGeometry.Scheme.Hom.instIsOpenImmersionGraphOver`.
* `AlgebraicGeometry.exists_nontrivial_isOpenImmersion_graphOver`,
  `AlgebraicGeometry.exists_formallyUnramified_not_isOpenImmersion_graphOver`.
-/

public section

open CategoryTheory Limits
open scoped TensorProduct

universe u

namespace AlgebraicGeometry

/-! ### Relative graph morphisms and pullback immersion inheritance -/

namespace Scheme.Hom

section RelativeGraph

variable {X Y Z : Scheme.{u}}

/-- The relative graph morphism `Γ_{f/Z} : X ⟶ X ×_Z Y` (`pullback (f ≫ g) g`) of `f : X ⟶ Y` over
`g : Y ⟶ Z`, defined as the unique pullback lift with projections `𝟙 X` and `f`. -/
@[expose]
noncomputable def graphOver (f : X ⟶ Y) (g : Y ⟶ Z) : X ⟶ pullback (f ≫ g) g :=
  pullback.lift (𝟙 X) f rfl

/-- Explicit `pullback.lift` unfolding equation for `Scheme.Hom.graphOver`. -/
theorem graphOver_def (f : X ⟶ Y) (g : Y ⟶ Z) : f.graphOver g = pullback.lift (𝟙 X) f rfl := rfl

/-- First projection from `f.graphOver g` recovers `𝟙 X`. -/
@[reassoc (attr := simp)]
theorem graphOver_fst (f : X ⟶ Y) (g : Y ⟶ Z) : f.graphOver g ≫ pullback.fst (f ≫ g) g = 𝟙 X :=
  pullback.lift_fst _ _ _

/-- Second projection from `f.graphOver g` recovers `f`. -/
@[reassoc (attr := simp)]
theorem graphOver_snd (f : X ⟶ Y) (g : Y ⟶ Z) : f.graphOver g ≫ pullback.snd (f ≫ g) g = f :=
  pullback.lift_snd _ _ _

/-- Bridge identifying `f.graphOver g` with `TauCeti.AlgebraicGeometry.graphSection`. -/
theorem graphOver_eq_graphSection (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.graphOver g =
      TauCeti.AlgebraicGeometry.graphSection (T := Over.mk (f ≫ g)) (Over.homMk f rfl) := by
  have h₁ := TauCeti.AlgebraicGeometry.graphSection_fst (T := Over.mk (f ≫ g)) (Over.homMk f rfl)
  have h₂ := TauCeti.AlgebraicGeometry.graphSection_snd (T := Over.mk (f ≫ g)) (Over.homMk f rfl)
  simp only [Over.mk_left, Over.mk_hom, Over.homMk_left] at h₁ h₂
  exact pullback.hom_ext (by simp [h₁]) (by simp [h₂])

/-- Universal property characterizing `f.graphOver g` by its two pullback projections. -/
theorem eq_graphOver_iff (f : X ⟶ Y) (g : Y ⟶ Z) {h : X ⟶ pullback (f ≫ g) g} :
    h = f.graphOver g ↔
      h ≫ pullback.fst (f ≫ g) g = 𝟙 X ∧ h ≫ pullback.snd (f ≫ g) g = f :=
  ⟨by rintro rfl; exact ⟨f.graphOver_fst g, f.graphOver_snd g⟩,
    fun ⟨h₁, h₂⟩ ↦ pullback.hom_ext (by simpa using h₁) (by simpa using h₂)⟩

/-- When `f = 𝟙 Y`, `graphOver (𝟙 Y) g` coincides with `pullback.diagonal g`. -/
@[simp, grind =]
theorem graphOver_id_left (g : Y ⟶ Z) : graphOver (𝟙 Y) g = pullback.diagonal g :=
  pullback.hom_ext ((graphOver_fst (𝟙 Y) g).trans (pullback.diagonal_fst g).symm)
    ((graphOver_snd (𝟙 Y) g).trans (pullback.diagonal_snd g).symm)

/-- Compatibility of `f.graphOver g` with `pullback.diagonal g` across `f ×_Z 𝟙 Y`. -/
@[reassoc]
theorem graphOver_comp_pullback_map (f : X ⟶ Y) (g : Y ⟶ Z) :
    f.graphOver g ≫ pullback.map (f ≫ g) g g g f (𝟙 Y) (𝟙 Z) (by simp) (by simp) =
      f ≫ pullback.diagonal g := by apply pullback.hom_ext <;> simp

/-- Cartesian square identifying `f.graphOver g` as the base change of `pullback.diagonal g`. -/
theorem isPullback_graphOver_diagonal (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPullback (f.graphOver g) f
      (pullback.map (f ≫ g) g g g f (𝟙 Y) (𝟙 Z) (by simp) (by simp)) (pullback.diagonal g) :=
  (pullback_lift_diagonal_isPullback f g).flip

/-- Transposed Cartesian square for `f.graphOver g` and `pullback.diagonal g`. -/
theorem isPullback_diagonal_graphOver (f : X ⟶ Y) (g : Y ⟶ Z) :
    IsPullback f (f.graphOver g) (pullback.diagonal g)
      (pullback.map (f ≫ g) g g g f (𝟙 Y) (𝟙 Z) (by simp) (by simp)) :=
  pullback_lift_diagonal_isPullback f g

/-- Every relative graph morphism `f.graphOver g` is a split monomorphism. -/
instance instIsSplitMonoGraphOver (f : X ⟶ Y) (g : Y ⟶ Z) : IsSplitMono (f.graphOver g) :=
  IsSplitMono.mk' ⟨pullback.fst (f ≫ g) g, f.graphOver_fst g⟩

/-- Every relative graph morphism `f.graphOver g` is a categorical monomorphism. -/
theorem mono_graphOver (f : X ⟶ Y) (g : Y ⟶ Z) : Mono (f.graphOver g) := inferInstance

/-- Unconditionally, every relative graph morphism `f.graphOver g` is an immersion. -/
instance instIsImmersionGraphOver (f : X ⟶ Y) (g : Y ⟶ Z) : IsImmersion (f.graphOver g) :=
  MorphismProperty.of_isPullback (f.isPullback_diagonal_graphOver g) inferInstance

/-- If `g : Y ⟶ Z` is quasi-separated, then `f.graphOver g` is quasi-compact. -/
instance instQuasiCompactGraphOver (f : X ⟶ Y) (g : Y ⟶ Z) [QuasiSeparated g] :
    QuasiCompact (f.graphOver g) :=
  MorphismProperty.of_isPullback (f.isPullback_diagonal_graphOver g) inferInstance

/-- If `g : Y ⟶ Z` is separated, then `f.graphOver g` is a closed immersion. -/
instance instIsClosedImmersionGraphOver (f : X ⟶ Y) (g : Y ⟶ Z) [IsSeparated g] :
    IsClosedImmersion (f.graphOver g) :=
  MorphismProperty.of_isPullback (f.isPullback_diagonal_graphOver g) inferInstance

/-- If `g : Y ⟶ Z` is separated, then `f.graphOver g` is separated. -/
theorem isSeparated_graphOver (f : X ⟶ Y) (g : Y ⟶ Z) [IsSeparated g] :
    IsSeparated (f.graphOver g) := inferInstance

/-- If `g : Y ⟶ Z` is separated, then `f.graphOver g` is proper. -/
theorem isProper_graphOver (f : X ⟶ Y) (g : Y ⟶ Z) [IsSeparated g] :
    IsProper (f.graphOver g) := inferInstance

/-- Whenever `pullback.diagonal g` is an open immersion, `f.graphOver g` is an open immersion. -/
theorem isOpenImmersion_graphOver_of_diagonal (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion (pullback.diagonal g)] : IsOpenImmersion (f.graphOver g) :=
  MorphismProperty.of_isPullback (f.isPullback_diagonal_graphOver g) inferInstance

/-- If `g : Y ⟶ Z` is unramified (`FormallyUnramified` and `LocallyOfFiniteType`), then
`f.graphOver g` is an open immersion. -/
instance instIsOpenImmersionGraphOver (f : X ⟶ Y) (g : Y ⟶ Z)
    [FormallyUnramified g] [LocallyOfFiniteType g] : IsOpenImmersion (f.graphOver g) :=
  f.isOpenImmersion_graphOver_of_diagonal g

end RelativeGraph

end Scheme.Hom

/-! ### Non-vacuity and sharpness witnesses -/

section Witnesses

private abbrev BoolSeq : Type := ℕ → ZMod 2

private theorem boolSeq_mul_self (a : BoolSeq) : a * a = a := by
  ext n; change a n * a n = a n; match a n with | 0 => rfl | 1 => rfl

private theorem boolSeq_add_self (a : BoolSeq) : a + a = 0 := by
  ext n; change a n + a n = 0; match a n with | 0 => rfl | 1 => rfl

private instance : Algebra.FormallyUnramified (ZMod 2) BoolSeq where
  subsingleton_kaehlerDifferential := by
    have htop : (⊤ : Submodule BoolSeq Ω[BoolSeq⁄ZMod 2]) = ⊥ := by
      rw [← KaehlerDifferential.span_range_derivation, Submodule.span_eq_bot]
      rintro _ ⟨a, rfl⟩
      have h := (KaehlerDifferential.D (ZMod 2) BoolSeq).leibniz a a
      rwa [boolSeq_mul_self a, ← add_smul, boolSeq_add_self a, zero_smul] at h
    exact subsingleton_of_forall_eq 0 fun _ ↦
      (Submodule.mem_bot BoolSeq).mp (htop ▸ Submodule.mem_top)

private theorem isPrime_bot_zmod2 : (⊥ : Ideal (ZMod 2)).IsPrime :=
  ⟨bot_ne_top, fun {a b} hab ↦ by
    match a with
    | 0 => exact Or.inl rfl
    | 1 => match b with
      | 0 => exact Or.inr rfl
      | 1 => cases hab⟩

private theorem nontrivial_spec_boolSeq : Nontrivial (Spec (.of BoolSeq)) := by
  let p₀ : PrimeSpectrum BoolSeq := PrimeSpectrum.comap (Pi.evalRingHom _ 0) ⟨⊥, isPrime_bot_zmod2⟩
  let p₁ : PrimeSpectrum BoolSeq := PrimeSpectrum.comap (Pi.evalRingHom _ 1) ⟨⊥, isPrime_bot_zmod2⟩
  refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
  have hmem : Pi.single (M := fun _ : ℕ ↦ ZMod 2) 0 1 ∈ p₁.asIdeal := by
    change (Pi.single (M := fun _ : ℕ ↦ ZMod 2) 0 1) 1 = 0; simp
  rw [← h] at hmem; change (Pi.single (M := fun _ : ℕ ↦ ZMod 2) 0 1) 0 = 0 at hmem; simp at hmem

private theorem not_isOpenImmersion_diagonal_boolSeq :
    ¬ IsOpenImmersion
      (pullback.diagonal (Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) BoolSeq)))) := by
  intro hOpen
  rw [diagonal_SpecMap (ZMod 2) BoolSeq,
    MorphismProperty.cancel_right_of_respectsIso (P := @IsOpenImmersion)] at hOpen
  have hsurj : Function.Surjective
      (CommRingCat.ofHom (Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq)).toRingHom).hom :=
    fun b ↦ ⟨1 ⊗ₜ b, by simp⟩
  obtain ⟨e, he_idem, he_ker⟩ := (isOpenImmersion_SpecMap_iff_of_surjective _ hsurj).mp hOpen
  set z : BoolSeq ⊗[ZMod 2] BoolSeq := 1 - e
  have he_zero : Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq) e = 0 := by
    change e ∈ RingHom.ker (Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq)).toRingHom
    rw [← CommRingCat.hom_ofHom (Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq)).toRingHom,
      he_ker]; exact Ideal.mem_span_singleton_self e
  have hz_lmul : Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq) z = 1 := by
    simp [z, map_sub, he_zero]
  have hz_eq (b : BoolSeq) : (b ⊗ₜ[ZMod 2] (1 : BoolSeq)) * z = (1 ⊗ₜ[ZMod 2] b) * z := by
    have hmem : b ⊗ₜ[ZMod 2] (1 : BoolSeq) - 1 ⊗ₜ[ZMod 2] b ∈ Ideal.span {e} := by
      rw [← he_ker]; change Algebra.TensorProduct.lmul' (ZMod 2) (S := BoolSeq) _ = 0
      simp [mul_comm]
    obtain ⟨c, hc⟩ := Ideal.mem_span_singleton'.mp hmem
    have hmul : (b ⊗ₜ[ZMod 2] (1 : BoolSeq) - 1 ⊗ₜ[ZMod 2] b) * z = 0 := by
      rw [← hc, mul_assoc, show e * z = 0 by simp [z, mul_sub, he_idem.eq], mul_zero]
    rwa [sub_mul, sub_eq_zero] at hmul
  obtain ⟨s, hs⟩ := TensorProduct.exists_finset z
  let π (n : ℕ) : BoolSeq ⊗[ZMod 2] BoolSeq →ₗ[ZMod 2] BoolSeq :=
    TensorProduct.lift
      { toFun := fun u ↦ u n • LinearMap.id
        map_add' := fun u v ↦ by ext; simp [add_smul]
        map_smul' := fun r u ↦ by ext; simp [mul_smul] }
  have hw_eq (n : ℕ) : π n z = Pi.single n 1 := by
    have hsingle := congrArg (π n) (hz_eq (Pi.single n 1))
    have hL : π n ((Pi.single n 1 ⊗ₜ[ZMod 2] (1 : BoolSeq)) * z) = π n z := by
      rw [hs, Finset.mul_sum, map_sum, map_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by simp [π, Pi.single_eq_same]
    have hR : π n (((1 : BoolSeq) ⊗ₜ[ZMod 2] Pi.single n 1) * z) = Pi.single n 1 * π n z := by
      rw [hs, Finset.mul_sum, map_sum, map_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun p _ ↦ by ext m; simp [π, mul_comm, mul_assoc]
    rw [hL, hR] at hsingle
    have hdiag : π n z n = 1 := by
      have h1 := congrFun hz_lmul n; rw [hs, map_sum] at h1 ⊢; simpa [π] using h1
    ext m; by_cases hmn : m = n
    · subst hmn; simpa using hdiag
    · rw [hsingle]; simp [Pi.single_eq_of_ne hmn]
  let F : (s → ZMod 2) → BoolSeq := fun c ↦ ∑ p : s, c p • p.val.2
  have hmem_range (n : ℕ) : Pi.single n (1 : ZMod 2) ∈ Set.range F :=
    ⟨fun p ↦ p.val.1 n, by
      rw [← hw_eq n, hs, map_sum]; simpa [F, π] using Finset.sum_attach s fun p ↦ p.1 n • p.2⟩
  let g : ℕ → Set.range F := fun n ↦ ⟨Pi.single n 1, hmem_range n⟩
  have hg_inj : Function.Injective g := fun m n hmn ↦ by
    by_contra hne; have hval := congrFun (congrArg Subtype.val hmn) m
    simp only [g, Pi.single_eq_same] at hval; rw [Pi.single_eq_of_ne hne] at hval
    exact zero_ne_one hval.symm
  have : Finite ℕ := Finite.of_injective g hg_inj
  exact not_finite ℕ

/-- Non-vacuity witness: on a nontrivial scheme (`Spec ℤ`), an unramified morphism `g` yields an
open immersion `f.graphOver g`. -/
theorem exists_nontrivial_isOpenImmersion_graphOver :
    ∃ (X Y Z : Scheme.{0}) (_ : Nontrivial X) (f : X ⟶ Y) (g : Y ⟶ Z),
      FormallyUnramified g ∧ LocallyOfFiniteType g ∧ IsOpenImmersion (f.graphOver g) := by
  have hnt : Nontrivial (Spec (.of ℤ)) := by
    let p₀ : PrimeSpectrum ℤ := ⟨⊥, ⟨bot_ne_top, fun hab ↦ mul_eq_zero.mp hab⟩⟩
    let p₁ : PrimeSpectrum ℤ :=
      PrimeSpectrum.comap (Int.castRingHom (ZMod 2)) ⟨⊥, isPrime_bot_zmod2⟩
    refine ⟨⟨p₀, p₁, fun h ↦ ?_⟩⟩
    have h2 : (2 : ℤ) ∈ p₀.asIdeal := h ▸ (rfl : ((2 : ℤ) : ZMod 2) = 0)
    exact (by decide : (2 : ℤ) ≠ 0) h2
  exact ⟨Spec (.of ℤ), Spec (.of ℤ), Spec (.of ℤ), hnt, 𝟙 _, 𝟙 _,
    inferInstance, inferInstance, inferInstance⟩

/-- Sharpness witness: `FormallyUnramified g` alone (without `LocallyOfFiniteType g`) does not
imply `IsOpenImmersion (f.graphOver g)`, witnessed on `Spec (ℕ → ZMod 2) ⟶ Spec (ZMod 2)`. -/
theorem exists_formallyUnramified_not_isOpenImmersion_graphOver :
    ∃ (X Y Z : Scheme.{0}) (_ : Nontrivial X) (f : X ⟶ Y) (g : Y ⟶ Z),
      FormallyUnramified g ∧ ¬ IsOpenImmersion (f.graphOver g) := by
  let g : Spec (.of BoolSeq) ⟶ Spec (.of (ZMod 2)) :=
    Spec.map (CommRingCat.ofHom (algebraMap (ZMod 2) BoolSeq))
  have hg : FormallyUnramified g := by
    rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified), CommRingCat.hom_ofHom,
      RingHom.formallyUnramified_algebraMap]; infer_instance
  refine ⟨Spec (.of BoolSeq), Spec (.of BoolSeq), Spec (.of (ZMod 2)), nontrivial_spec_boolSeq,
    𝟙 _, g, hg, ?_⟩
  rw [Scheme.Hom.graphOver_id_left]; exact not_isOpenImmersion_diagonal_boolSeq

end Witnesses

end AlgebraicGeometry
