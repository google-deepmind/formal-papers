module

public import PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Localization
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.BaseChange

/-!
# The Veronese Isomorphism of Projective Spectra

For a commutative ring `R`, a commutative `R`-algebra `A` internally `ℕ`-graded by `R`-submodules
`𝒜 : ℕ → Submodule R A`, and a positive integer `d : ℕ` (`[NeZero d]`), this module constructs the
glued scheme morphisms `projToVeroneseProj 𝒜 d : Proj 𝒜 ⟶ Proj (veroneseGrading 𝒜 d)` and
`veroneseProjToProj 𝒜 d : Proj (veroneseGrading 𝒜 d) ⟶ Proj 𝒜` from the homogeneous localization
isomorphisms in `PaperLib.AlgebraicGeometry.ProjectiveSpace.Veronese.Localization`, shows they
are mutually inverse, and packages them as the canonical isomorphism
`veroneseProjIso 𝒜 d : Proj 𝒜 ≅ Proj (veroneseGrading 𝒜 d)` over `Spec (.of R)` and
`Spec (.of (𝒜 0))`.

## Main declarations

* `AlgebraicGeometry.veroneseProjToProj` and `AlgebraicGeometry.projToVeroneseProj`:
  glued scheme morphisms between `Proj 𝒜` and `Proj (veroneseGrading 𝒜 d)`.
* `AlgebraicGeometry.awayι_veroneseProjToProj`, `AlgebraicGeometry.awayι_projToVeroneseProj`,
  `AlgebraicGeometry.projToVeroneseProj_veroneseProjToProj`, and
  `AlgebraicGeometry.veroneseProjToProj_projToVeroneseProj`: chart restrictions and inverse
  identities.
* `AlgebraicGeometry.veroneseProjIso`: canonical scheme isomorphism
  `Proj 𝒜 ≅ Proj (veroneseGrading 𝒜 d)` over `Spec (.of R)` and `Spec (.of (𝒜 0))`, with
  `AlgebraicGeometry.projToVeroneseProj_toSpecCoeff`,
  `AlgebraicGeometry.veroneseProjToProj_toSpecCoeff`,
  `AlgebraicGeometry.projToVeroneseProj_toSpecZero`,
  `AlgebraicGeometry.veroneseProjIso_preimage_basicOpen`, and
  `AlgebraicGeometry.projToVeroneseProj_preimage_basicOpen`.
-/

public section

open CategoryTheory CategoryTheory.Limits DirectSum HomogeneousLocalization

namespace AlgebraicGeometry

universe u

section ProjIso

private lemma pow_mul_eq_pow_mul_pred {M : Type*} [CommMonoid M] (x : M) {d : ℕ} [NeZero d]
    (r : ℕ) : x ^ (d * r) = x ^ r * x ^ ((d - 1) * r) := by
  rw [← pow_add, ← one_add_mul (d - 1) r, add_comm 1 (d - 1), Nat.sub_add_cancel (NeZero.pos d)]

private lemma pow_eq_mul_pred_pow {M : Type*} [CommMonoid M] (x : M) {d : ℕ} [NeZero d] :
    x ^ d = x * x ^ (d - 1) := by
  conv_lhs => rw [← Nat.sub_add_cancel (NeZero.pos d), pow_add, pow_one, mul_comm]

private lemma smul_pred_add_eq_mul {d m : ℕ} [NeZero d] : m + (d - 1) • m = m * d := by
  simp only [smul_eq_mul]
  calc m + (d - 1) * m = (1 + (d - 1)) * m := by ring
    _ = m * d := by rw [add_comm 1 (d - 1), Nat.sub_add_cancel (NeZero.pos d), mul_comm]

private lemma awayι_congr {B σ : Type u} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {f : B} {m₁ m₂ : ℕ} (hm : m₁ = m₂)
    (hf₁ : f ∈ ℬ m₁) (h₁ : 0 < m₁) (hf₂ : f ∈ ℬ m₂) (h₂ : 0 < m₂) :
    Proj.awayι ℬ f hf₁ h₁ = Proj.awayι ℬ f hf₂ h₂ := by subst hm; rfl

private lemma away_mk_congr {B σ : Type*} [CommRing B] [SetLike σ B] [AddSubgroupClass σ B]
    (ℬ : ℕ → σ) [GradedRing ℬ] {x : B} {d₁ d₂ : ℕ} (hx₁ : x ∈ ℬ d₁) (hx₂ : x ∈ ℬ d₂)
    (n : ℕ) (a : B) (ha₁ : a ∈ ℬ (n • d₁)) (ha₂ : a ∈ ℬ (n • d₂)) :
    Away.mk ℬ hx₁ n a ha₁ = Away.mk ℬ hx₂ n a ha₂ :=
  val_injective _ (Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq rfl))

variable {R A : Type u} [CommRing R] [CommRing A] [Algebra R A]
  (𝒜 : ℕ → Submodule R A) [GradedAlgebra 𝒜]

private lemma awayMap_comp_veroneseAwayAlgHom_gen {d k₁ k₂ : ℕ} [NeZero d]
    {g₁ g₂ g : veroneseSubalgebra 𝒜 d} (hg₁ : g₁ ∈ veroneseGrading 𝒜 d k₁)
    (hg₂ : g₂ ∈ veroneseGrading 𝒜 d k₂) (h : g = g₁ * g₂) :
    (awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h)).comp
      (veroneseAwayAlgHom d g₁).toRingHom =
      ((veroneseAwayAlgHom d g).toRingHom).comp (awayMap (veroneseGrading 𝒜 d) hg₂ h) := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨n, b, hb, rfl⟩ := Away.mk_surjective (veroneseGrading 𝒜 d) hg₁ z
  change awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h)
      (veroneseAwayAlgHom d g₁ (Away.mk (veroneseGrading 𝒜 d) hg₁ n b hb)) =
    veroneseAwayAlgHom d g
      (awayMap (veroneseGrading 𝒜 d) hg₂ h (Away.mk (veroneseGrading 𝒜 d) hg₁ n b hb))
  rw [veroneseAwayAlgHom_mk]
  erw [awayMap_mk 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h) n
      (mem_veroneseGrading_iff.mp hg₁), awayMap_mk (veroneseGrading 𝒜 d) hg₂ h n hg₁]
  rw [veroneseAwayAlgHom_mk]; exact val_injective _ rfl

private lemma awayMap_comp_veroneseAwayAlgEquiv_symm_gen {d k₁ k₂ k : ℕ} [NeZero d]
    {g₁ g₂ g : veroneseSubalgebra 𝒜 d} (hg₁ : g₁ ∈ veroneseGrading 𝒜 d k₁)
    (hg₂ : g₂ ∈ veroneseGrading 𝒜 d k₂) (hg : g ∈ veroneseGrading 𝒜 d k) (h : g = g₁ * g₂) :
    (awayMap (veroneseGrading 𝒜 d) hg₂ h).comp (veroneseAwayAlgEquiv hg₁).symm.toRingHom =
      ((veroneseAwayAlgEquiv hg).symm.toRingHom).comp
        (awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h)) := by
  refine RingHom.ext fun z ↦ (veroneseAwayAlgEquiv hg).injective ?_
  have hfwd : awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h)
      (veroneseAwayAlgHom d g₁ ((veroneseAwayAlgEquiv hg₁).symm z)) =
      veroneseAwayAlgHom d g
        (awayMap (veroneseGrading 𝒜 d) hg₂ h ((veroneseAwayAlgEquiv hg₁).symm z)) :=
    RingHom.congr_fun (awayMap_comp_veroneseAwayAlgHom_gen 𝒜 hg₁ hg₂ h)
      ((veroneseAwayAlgEquiv hg₁).symm z)
  simp only [RingHom.comp_apply]
  change veroneseAwayAlgEquiv hg
      (awayMap (veroneseGrading 𝒜 d) hg₂ h ((veroneseAwayAlgEquiv hg₁).symm z)) =
    veroneseAwayAlgEquiv hg ((veroneseAwayAlgEquiv hg).symm
      (awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h) z))
  rw [AlgEquiv.apply_symm_apply, veroneseAwayAlgEquiv_apply, ← hfwd,
    ← veroneseAwayAlgEquiv_apply hg₁]
  exact congrArg (awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h))
    ((veroneseAwayAlgEquiv hg₁).apply_symm_apply z)

private lemma awayMap_comp_veronesePowAwayAlgEquiv_gen {d m₁ m₂ m : ℕ} [NeZero d]
    {f₁ f₂ f : A} (hf₁ : f₁ ∈ 𝒜 m₁) (hf₂ : f₂ ∈ 𝒜 m₂) (hf : f ∈ 𝒜 m)
    (hm : m = m₁ + m₂) (h : f = f₁ * f₂) :
    (awayMap 𝒜 hf₂ h).comp (veronesePowAwayAlgEquiv (d := d) hf₁).toRingHom =
      ((veronesePowAwayAlgEquiv (d := d) hf).toRingHom).comp
        (awayMap (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf₂ d)
          (Subtype.ext (by
            rw [coe_veronesePowElem, MulMemClass.coe_mul, coe_veronesePowElem,
              coe_veronesePowElem, h, mul_pow]))) := by
  have hp : veronesePowElem hf d = veronesePowElem hf₁ d * veronesePowElem hf₂ d :=
    Subtype.ext (by
      rw [coe_veronesePowElem, MulMemClass.coe_mul, coe_veronesePowElem, coe_veronesePowElem, h,
        mul_pow])
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨k, b, hb, rfl⟩ := Away.mk_surjective (veroneseGrading 𝒜 d)
    (veronesePowElem_mem_veroneseGrading hf₁ d) z
  change awayMap 𝒜 hf₂ h (veronesePowAwayAlgEquiv hf₁ _) =
    veronesePowAwayAlgEquiv hf
      (awayMap (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf₂ d) hp _)
  rw [veronesePowAwayAlgEquiv_mk]
  erw [awayMap_mk 𝒜 hf₂ h (d * k) hf₁, awayMap_mk (veroneseGrading 𝒜 d)
    (veronesePowElem_mem_veroneseGrading hf₂ d) hp k (veronesePowElem_mem_veroneseGrading hf₁ d)]
  rw [away_mk_congr (veroneseGrading 𝒜 d) _ (veronesePowElem_mem_veroneseGrading hf d) k _ _
    (by have hmem := SetLike.mul_mem_graded hb
          (SetLike.pow_mem_graded k (veronesePowElem_mem_veroneseGrading hf₂ d))
        rwa [← smul_add, ← hm] at hmem), veronesePowAwayAlgEquiv_mk]
  refine val_injective _ <| by
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp [pow_mul]⟩

private theorem awayι_veronese_glue {d k₁ k₂ : ℕ} [NeZero d] (hk₁ : 0 < k₁) (hk₂ : 0 < k₂)
    {g₁ g₂ : veroneseSubalgebra 𝒜 d}
    (hg₁ : g₁ ∈ veroneseGrading 𝒜 d k₁) (hg₂ : g₂ ∈ veroneseGrading 𝒜 d k₂) :
    pullback.fst (Proj.awayι (veroneseGrading 𝒜 d) g₁ hg₁ hk₁)
        (Proj.awayι (veroneseGrading 𝒜 d) g₂ hg₂ hk₂) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₁).symm.toRingHom) ≫
        Proj.awayι 𝒜 (g₁ : A) (mem_veroneseGrading_iff.mp hg₁)
          (Nat.mul_pos hk₁ (NeZero.pos d))) =
    pullback.snd (Proj.awayι (veroneseGrading 𝒜 d) g₁ hg₁ hk₁)
        (Proj.awayι (veroneseGrading 𝒜 d) g₂ hg₂ hk₂) ≫
      (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₂).symm.toRingHom) ≫
        Proj.awayι 𝒜 (g₂ : A) (mem_veroneseGrading_iff.mp hg₂)
          (Nat.mul_pos hk₂ (NeZero.pos d))) := by
  have hd := NeZero.pos d
  have hg₁A := mem_veroneseGrading_iff.mp hg₁; have hg₂A := mem_veroneseGrading_iff.mp hg₂
  have hg₁₂ := SetLike.mul_mem_graded hg₁ hg₂
  have hcomm {k₁ k₂ k : ℕ} {g₁ g₂ g : veroneseSubalgebra 𝒜 d}
      (hg₁ : g₁ ∈ veroneseGrading 𝒜 d k₁) (hg₂ : g₂ ∈ veroneseGrading 𝒜 d k₂)
      (hg : g ∈ veroneseGrading 𝒜 d k) (h : g = g₁ * g₂) :
      Spec.map (CommRingCat.ofHom (awayMap (veroneseGrading 𝒜 d) hg₂ h)) ≫
        Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₁).symm.toRingHom) =
      Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg).symm.toRingHom) ≫
        Spec.map (CommRingCat.ofHom
          (awayMap 𝒜 (mem_veroneseGrading_iff.mp hg₂) (congrArg Subtype.val h))) :=
    (Spec.map_comp _ _).symm.trans <|
      (congrArg Spec.map <| (CommRingCat.ofHom_comp _ _).symm.trans <|
        (congrArg CommRingCat.ofHom
          (awayMap_comp_veroneseAwayAlgEquiv_symm_gen 𝒜 hg₁ hg₂ hg h)).trans
          (CommRingCat.ofHom_comp _ _)).trans
        (Spec.map_comp _ _)
  let e₁₂ := Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₁₂).symm.toRingHom)
  let ι₁ := Proj.awayι 𝒜 (g₁ : A) hg₁A (Nat.mul_pos hk₁ hd)
  let ι₂ := Proj.awayι 𝒜 (g₂ : A) hg₂A (Nat.mul_pos hk₂ hd)
  refine (cancel_epi
    (Proj.pullbackAwayιIso (veroneseGrading 𝒜 d) hg₁ hk₁ hg₂ hk₂ (rfl : g₁ * g₂ = _)).inv).mp ?_
  have hlhs :
      (Proj.pullbackAwayιIso (veroneseGrading 𝒜 d) hg₁ hk₁ hg₂ hk₂ (rfl : g₁ * g₂ = _)).inv ≫
        pullback.fst (Proj.awayι (veroneseGrading 𝒜 d) g₁ hg₁ hk₁)
          (Proj.awayι (veroneseGrading 𝒜 d) g₂ hg₂ hk₂) ≫
          (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₁).symm.toRingHom) ≫ ι₁) =
      e₁₂ ≫ Proj.awayι 𝒜 ((g₁ : A) * (g₂ : A)) (SetLike.mul_mem_graded hg₁A hg₂A)
        (Nat.add_pos_left (Nat.mul_pos hk₁ hd) (k₂ * d)) :=
    (Proj.pullbackAwayιIso_inv_fst_assoc (veroneseGrading 𝒜 d) hg₁ hk₁ hg₂ hk₂ rfl _).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ι₁) (hcomm hg₁ hg₂ hg₁₂ rfl)).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg (e₁₂ ≫ ·) (Proj.SpecMap_awayMap_awayι 𝒜 hg₁A (Nat.mul_pos hk₁ hd) hg₂A rfl)
  have hrhs :
      (Proj.pullbackAwayιIso (veroneseGrading 𝒜 d) hg₁ hk₁ hg₂ hk₂ (rfl : g₁ * g₂ = _)).inv ≫
        pullback.snd (Proj.awayι (veroneseGrading 𝒜 d) g₁ hg₁ hk₁)
          (Proj.awayι (veroneseGrading 𝒜 d) g₂ hg₂ hk₂) ≫
          (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg₂).symm.toRingHom) ≫ ι₂) =
      e₁₂ ≫ Proj.awayι 𝒜 ((g₁ : A) * (g₂ : A))
        ((mul_comm (g₁ : A) (g₂ : A)).symm ▸ SetLike.mul_mem_graded hg₂A hg₁A)
        (Nat.add_pos_left (Nat.mul_pos hk₂ hd) (k₁ * d)) :=
    (Proj.pullbackAwayιIso_inv_snd_assoc (veroneseGrading 𝒜 d) hg₁ hk₁ hg₂ hk₂ rfl _).trans <|
      (Category.assoc _ _ _).symm.trans <|
        (congrArg (· ≫ ι₂) (hcomm hg₂ hg₁ hg₁₂ (mul_comm g₁ g₂))).trans <|
          (Category.assoc _ _ _).trans <|
            congrArg (e₁₂ ≫ ·)
              (Proj.SpecMap_awayMap_awayι 𝒜 hg₂A (Nat.mul_pos hk₂ hd) hg₁A
                (mul_comm (g₁ : A) (g₂ : A)))
  exact hlhs.trans <|
    (congrArg (e₁₂ ≫ ·) (awayι_congr 𝒜 (add_comm (k₁ * d) (k₂ * d)) _ _ _ _)).trans hrhs.symm

private theorem awayι_proj_glue {d m₁ m₂ : ℕ} [NeZero d] (hm₁ : 0 < m₁) (hm₂ : 0 < m₂)
    {f₁ f₂ : A} (hf₁ : f₁ ∈ 𝒜 m₁) (hf₂ : f₂ ∈ 𝒜 m₂) :
    pullback.fst (Proj.awayι 𝒜 f₁ hf₁ hm₁) (Proj.awayι 𝒜 f₂ hf₂ hm₂) ≫
      (Spec.map (CommRingCat.ofHom (veronesePowAwayAlgEquiv (d := d) hf₁).toRingHom) ≫
        Proj.awayι (veroneseGrading 𝒜 d) (veronesePowElem hf₁ d)
          (veronesePowElem_mem_veroneseGrading hf₁ d) hm₁) =
    pullback.snd (Proj.awayι 𝒜 f₁ hf₁ hm₁) (Proj.awayι 𝒜 f₂ hf₂ hm₂) ≫
      (Spec.map (CommRingCat.ofHom (veronesePowAwayAlgEquiv (d := d) hf₂).toRingHom) ≫
        Proj.awayι (veroneseGrading 𝒜 d) (veronesePowElem hf₂ d)
          (veronesePowElem_mem_veroneseGrading hf₂ d) hm₂) := by
  have hxV := veronesePowElem_mem_veroneseGrading hf₁ d
  have hyV := veronesePowElem_mem_veroneseGrading hf₂ d
  have hf₁₂ := SetLike.mul_mem_graded hf₁ hf₂
  refine (cancel_epi (Proj.pullbackAwayιIso 𝒜 hf₁ hm₁ hf₂ hm₂ (rfl : f₁ * f₂ = _)).inv).mp ?_
  rw [Proj.pullbackAwayιIso_inv_fst_assoc 𝒜 hf₁ hm₁ hf₂ hm₂ rfl,
    Proj.pullbackAwayιIso_inv_snd_assoc 𝒜 hf₁ hm₁ hf₂ hm₂ rfl,
    ← Spec.map_comp_assoc, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    ← CommRingCat.ofHom_comp,
    awayMap_comp_veronesePowAwayAlgEquiv_gen 𝒜 hf₁ hf₂ hf₁₂ rfl rfl,
    awayMap_comp_veronesePowAwayAlgEquiv_gen 𝒜 hf₂ hf₁ hf₁₂ (add_comm m₁ m₂) (mul_comm f₁ f₂),
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Spec.map_comp_assoc,
    Proj.SpecMap_awayMap_awayι (veroneseGrading 𝒜 d) hxV hm₁ hyV (Subtype.ext (by
      rw [coe_veronesePowElem, MulMemClass.coe_mul, coe_veronesePowElem, coe_veronesePowElem,
        mul_pow])),
    Proj.SpecMap_awayMap_awayι (veroneseGrading 𝒜 d) hyV hm₂ hxV
      (Subtype.ext (by
        rw [coe_veronesePowElem, MulMemClass.coe_mul, coe_veronesePowElem, coe_veronesePowElem,
          mul_comm f₁ f₂, mul_pow]))]
  exact congrArg (_ ≫ ·) (awayι_congr (veroneseGrading 𝒜 d) (add_comm m₁ m₂) _ _ _ _)

/-- Canonical morphism `Proj (veroneseGrading 𝒜 d) ⟶ Proj 𝒜` glued across the standard affine
charts `Spec (Away (veroneseGrading 𝒜 d) g)` (`g ∈ veroneseGrading 𝒜 d k`, `0 < k`). -/
noncomputable def veroneseProjToProj (d : ℕ) [NeZero d] :
    Proj (veroneseGrading 𝒜 d) ⟶ Proj 𝒜 :=
  (Proj.affineOpenCover (veroneseGrading 𝒜 d)).openCover.glueMorphisms
    (fun s ↦ Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv s.2.property).symm.toRingHom) ≫
      Proj.awayι 𝒜 (s.2.val : A) (mem_veroneseGrading_iff.mp s.2.property)
        (Nat.mul_pos s.1.pos (NeZero.pos d)))
    (fun x y ↦ awayι_veronese_glue 𝒜 x.1.pos y.1.pos x.2.property y.2.property)

/-- Canonical morphism `Proj 𝒜 ⟶ Proj (veroneseGrading 𝒜 d)` glued across the standard affine
charts `Spec (Away 𝒜 f)` (`f ∈ 𝒜 m`, `0 < m`) via `veronesePowAwayAlgEquiv`. -/
noncomputable def projToVeroneseProj (d : ℕ) [NeZero d] :
    Proj 𝒜 ⟶ Proj (veroneseGrading 𝒜 d) :=
  (Proj.affineOpenCover 𝒜).openCover.glueMorphisms
    (fun s ↦ Spec.map (CommRingCat.ofHom (veronesePowAwayAlgEquiv (d :=
        d) s.2.property).toRingHom) ≫
      Proj.awayι (veroneseGrading 𝒜 d) (veronesePowElem s.2.property d)
        (veronesePowElem_mem_veroneseGrading s.2.property d) s.1.pos)
    (fun x y ↦ awayι_proj_glue 𝒜 x.1.pos y.1.pos x.2.property y.2.property)

/-- Chart restriction of `veroneseProjToProj 𝒜 d` on `Proj.awayι (veroneseGrading 𝒜 d) g`. -/
@[reassoc (attr := simp)]
theorem awayι_veroneseProjToProj {d k : ℕ} [NeZero d] (hk : 0 < k)
    {g : veroneseSubalgebra 𝒜 d} (hg : g ∈ veroneseGrading 𝒜 d k) :
    Proj.awayι (veroneseGrading 𝒜 d) g hg hk ≫ veroneseProjToProj 𝒜 d =
      Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg).symm.toRingHom) ≫
        Proj.awayι 𝒜 (g : A) (mem_veroneseGrading_iff.mp hg)
          (Nat.mul_pos hk (NeZero.pos d)) :=
  (Proj.affineOpenCover (veroneseGrading 𝒜 d)).openCover.ι_glueMorphisms _ _ ⟨⟨k, hk⟩, ⟨g, hg⟩⟩

/-- Chart restriction of `projToVeroneseProj 𝒜 d` on `Proj.awayι 𝒜 f`. -/
@[reassoc (attr := simp)]
theorem awayι_projToVeroneseProj {d m : ℕ} [NeZero d] (hm : 0 < m) {f : A} (hf : f ∈ 𝒜 m) :
    Proj.awayι 𝒜 f hf hm ≫ projToVeroneseProj 𝒜 d =
      Spec.map (CommRingCat.ofHom (veronesePowAwayAlgEquiv (d := d) hf).toRingHom) ≫
        Proj.awayι (veroneseGrading 𝒜 d) (veronesePowElem hf d)
          (veronesePowElem_mem_veroneseGrading hf d) hm :=
  (Proj.affineOpenCover 𝒜).openCover.ι_glueMorphisms _ _ ⟨⟨m, hm⟩, ⟨f, hf⟩⟩

private lemma awayMap_comp_veronesePow_symm {d m : ℕ} [NeZero d] {f : A} (hf : f ∈ 𝒜 m) :
    ((veronesePowAwayAlgEquiv (d := d) hf).toRingHom.comp
      (veroneseAwayAlgEquiv (veronesePowElem_mem_veroneseGrading hf d)).symm.toRingHom).comp
      (awayMap 𝒜 (x := (veronesePowElem hf d : A))
        (SetLike.pow_mem_graded (d - 1) hf)
        ((coe_veronesePowElem hf d).trans (pow_eq_mul_pred_pow f))) =
      RingHom.id (Away 𝒜 f) := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨r, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hf z
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
  have heq : (veronesePowElem hf d : A) = f * f ^ (d - 1) :=
    (coe_veronesePowElem hf d).trans (pow_eq_mul_pred_pow f)
  erw [awayMap_mk 𝒜 (SetLike.pow_mem_graded (d - 1) hf) heq r hf]
  have hfd := mem_veroneseGrading_iff.mp (veronesePowElem_mem_veroneseGrading hf d)
  rw [away_mk_congr 𝒜 _ hfd r _ _ (by
    have hmem := SetLike.mul_mem_graded ha
      (SetLike.pow_mem_graded r (SetLike.pow_mem_graded (d - 1) hf))
    rwa [← smul_add, smul_pred_add_eq_mul (d := d)] at hmem)]
  change veronesePowAwayAlgEquiv (d := d) hf
    ((veroneseAwayAlgEquiv (veronesePowElem_mem_veroneseGrading hf d)).symm _) = _
  rw [veroneseAwayAlgEquiv_symm_mk, veronesePowAwayAlgEquiv_mk]
  refine val_injective _ <| by
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, ← pow_mul,
      pow_mul_eq_pow_mul_pred f r]; ring⟩

private lemma awayMap_veronese_comp_veroneseAway_symm {d k : ℕ} [NeZero d]
    {g : veroneseSubalgebra 𝒜 d} (hg : g ∈ veroneseGrading 𝒜 d k) :
    ((veroneseAwayAlgEquiv hg).symm.toRingHom.comp
      (veronesePowAwayAlgEquiv (d := d) (mem_veroneseGrading_iff.mp hg)).toRingHom).comp
      (awayMap (veroneseGrading 𝒜 d) (SetLike.pow_mem_graded (d - 1) hg)
        (Subtype.ext ((coe_veronesePowElem _ d).trans (pow_eq_mul_pred_pow (g : A))))) =
      RingHom.id (Away (veroneseGrading 𝒜 d) g) := by
  refine RingHom.ext fun z ↦ ?_
  obtain ⟨r, b, hb, rfl⟩ := Away.mk_surjective (veroneseGrading 𝒜 d) hg z
  rw [RingHom.comp_apply, RingHom.comp_apply, RingHom.id_apply]
  have heq : veronesePowElem (mem_veroneseGrading_iff.mp hg) d = g * g ^ (d - 1) :=
    Subtype.ext ((coe_veronesePowElem _ d).trans (pow_eq_mul_pred_pow (g : A)))
  erw [awayMap_mk (veroneseGrading 𝒜 d) (SetLike.pow_mem_graded (d - 1) hg) heq r hg]
  rw [away_mk_congr (veroneseGrading 𝒜 d) _
    (veronesePowElem_mem_veroneseGrading (mem_veroneseGrading_iff.mp hg) d) r _ _
    (by have hmem := SetLike.mul_mem_graded hb
          (SetLike.pow_mem_graded r (SetLike.pow_mem_graded (d - 1) hg))
        rwa [← smul_add, smul_pred_add_eq_mul (d := d)] at hmem)]
  change (veroneseAwayAlgEquiv hg).symm
    (veronesePowAwayAlgEquiv (d := d) (mem_veroneseGrading_iff.mp hg) _) = _
  apply (veroneseAwayAlgEquiv hg).injective
  rw [AlgEquiv.apply_symm_apply, veronesePowAwayAlgEquiv_mk, veroneseAwayAlgEquiv_apply,
    veroneseAwayAlgHom_mk hg]
  refine val_injective _ <| by
    rw [Away.val_mk, Away.val_mk, Localization.mk_eq_mk_iff, Localization.r_iff_exists]
    exact ⟨1, by simp only [OneMemClass.coe_one, one_mul, SubmonoidClass.coe_pow,
      MulMemClass.coe_mul, ← pow_mul, pow_mul_eq_pow_mul_pred (g : A) r]; ring⟩

private theorem projToVeroneseProj_chart_inv (d : ℕ) [NeZero d] {m : ℕ} (hm : 0 < m)
    {f : A} (hf : f ∈ 𝒜 m) :
    Proj.awayι 𝒜 f hf hm ≫ projToVeroneseProj 𝒜 d ≫ veroneseProjToProj 𝒜 d =
      Proj.awayι 𝒜 f hf hm := by
  have hsV := veronesePowElem_mem_veroneseGrading hf d
  rw [awayι_projToVeroneseProj_assoc 𝒜 hm hf, awayι_veroneseProjToProj 𝒜 hm hsV,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have heq : (veronesePowElem hf d : A) = f * f ^ (d - 1) :=
    (coe_veronesePowElem hf d).trans (pow_eq_mul_pred_pow f)
  have haway : Proj.awayι 𝒜 (veronesePowElem hf d : A) (mem_veroneseGrading_iff.mp hsV)
      (Nat.mul_pos hm (NeZero.pos d)) =
      Spec.map (CommRingCat.ofHom
        (awayMap 𝒜 (SetLike.pow_mem_graded (d - 1) hf) heq)) ≫ Proj.awayι 𝒜 f hf hm := by
    rw [Proj.SpecMap_awayMap_awayι]
    exact awayι_congr 𝒜 (smul_pred_add_eq_mul (d := d)).symm _ _ _ _
  rw [haway, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    awayMap_comp_veronesePow_symm 𝒜 hf, CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

private theorem veroneseProjToProj_chart_inv (d : ℕ) [NeZero d] {k : ℕ} (hk : 0 < k)
    {g : veroneseSubalgebra 𝒜 d} (hg : g ∈ veroneseGrading 𝒜 d k) :
    Proj.awayι (veroneseGrading 𝒜 d) g hg hk ≫
      veroneseProjToProj 𝒜 d ≫ projToVeroneseProj 𝒜 d =
      Proj.awayι (veroneseGrading 𝒜 d) g hg hk := by
  have hsA := mem_veroneseGrading_iff.mp hg
  rw [awayι_veroneseProjToProj_assoc 𝒜 hk hg,
    awayι_projToVeroneseProj 𝒜 (Nat.mul_pos hk (NeZero.pos d)) hsA,
    ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp]
  have haway : Proj.awayι (veroneseGrading 𝒜 d) (veronesePowElem hsA d)
      (veronesePowElem_mem_veroneseGrading hsA d) (Nat.mul_pos hk (NeZero.pos d)) =
      Spec.map (CommRingCat.ofHom (awayMap (veroneseGrading 𝒜 d)
        (SetLike.pow_mem_graded (d - 1) hg)
        (Subtype.ext ((coe_veronesePowElem _ d).trans (pow_eq_mul_pred_pow (g : A)))))) ≫
        Proj.awayι (veroneseGrading 𝒜 d) g hg hk := by
    rw [Proj.SpecMap_awayMap_awayι]
    exact awayι_congr (veroneseGrading 𝒜 d) (smul_pred_add_eq_mul (d := d)).symm _ _ _ _
  rw [haway, ← Spec.map_comp_assoc, ← CommRingCat.ofHom_comp,
    awayMap_veronese_comp_veroneseAway_symm 𝒜 hg,
    CommRingCat.ofHom_id, Spec.map_id, Category.id_comp]

/-- `projToVeroneseProj 𝒜 d` followed by `veroneseProjToProj 𝒜 d` is the identity on `Proj 𝒜`. -/
@[reassoc (attr := simp)]
theorem projToVeroneseProj_veroneseProjToProj (d : ℕ) [NeZero d] :
    projToVeroneseProj 𝒜 d ≫ veroneseProjToProj 𝒜 d = 𝟙 (Proj 𝒜) :=
  (Proj.affineOpenCover 𝒜).openCover.hom_ext _ _ fun s ↦
    (projToVeroneseProj_chart_inv 𝒜 d s.1.pos s.2.property).trans (Category.comp_id _).symm

/-- `veroneseProjToProj 𝒜 d` followed by `projToVeroneseProj 𝒜 d` is the identity on
`Proj (veroneseGrading 𝒜 d)`. -/
@[reassoc (attr := simp)]
theorem veroneseProjToProj_projToVeroneseProj (d : ℕ) [NeZero d] :
    veroneseProjToProj 𝒜 d ≫ projToVeroneseProj 𝒜 d = 𝟙 (Proj (veroneseGrading 𝒜 d)) :=
  (Proj.affineOpenCover (veroneseGrading 𝒜 d)).openCover.hom_ext _ _ fun s ↦
    (veroneseProjToProj_chart_inv 𝒜 d s.1.pos s.2.property).trans (Category.comp_id _).symm

/-- The canonical Veronese isomorphism of projective spectra
`Proj 𝒜 ≅ Proj (veroneseGrading 𝒜 d)` for `[NeZero d]`. -/
noncomputable def veroneseProjIso (d : ℕ) [NeZero d] :
    Proj 𝒜 ≅ Proj (veroneseGrading 𝒜 d) where
  hom := projToVeroneseProj 𝒜 d
  inv := veroneseProjToProj 𝒜 d
  hom_inv_id := projToVeroneseProj_veroneseProjToProj 𝒜 d
  inv_hom_id := veroneseProjToProj_projToVeroneseProj 𝒜 d

/-- Forward morphism of `veroneseProjIso 𝒜 d` is `projToVeroneseProj 𝒜 d`. -/
@[simp, grind =]
theorem veroneseProjIso_hom (d : ℕ) [NeZero d] :
    (veroneseProjIso 𝒜 d).hom = projToVeroneseProj 𝒜 d := (rfl)

/-- Inverse morphism of `veroneseProjIso 𝒜 d` is `veroneseProjToProj 𝒜 d`. -/
@[simp, grind =]
theorem veroneseProjIso_inv (d : ℕ) [NeZero d] :
    (veroneseProjIso 𝒜 d).inv = veroneseProjToProj 𝒜 d := (rfl)

private theorem projToVeroneseProj_chart_toSpecCoeff (d : ℕ) [NeZero d] {m : ℕ} (hm : 0 < m)
    {f : A} (hf : f ∈ 𝒜 m) :
    Proj.awayι 𝒜 f hf hm ≫ projToVeroneseProj 𝒜 d ≫ Proj.toSpecCoeff (veroneseGrading 𝒜 d) =
      Proj.awayι 𝒜 f hf hm ≫ Proj.toSpecCoeff 𝒜 := by
  rw [awayι_projToVeroneseProj_assoc 𝒜 hm hf, Proj.awayι_toSpecCoeff, Proj.awayι_toSpecCoeff,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 1; apply CommRingCat.hom_ext
  exact RingHom.ext fun r ↦ (veronesePowAwayAlgEquiv (d := d) hf).commutes r

/-- `projToVeroneseProj 𝒜 d` commutes with `Proj.toSpecCoeff` to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem projToVeroneseProj_toSpecCoeff (d : ℕ) [NeZero d] :
    projToVeroneseProj 𝒜 d ≫ Proj.toSpecCoeff (veroneseGrading 𝒜 d) = Proj.toSpecCoeff 𝒜 :=
  (Proj.affineOpenCover 𝒜).openCover.hom_ext _ _ fun s ↦
    projToVeroneseProj_chart_toSpecCoeff 𝒜 d s.1.pos s.2.property

/-- `veroneseProjToProj 𝒜 d` commutes with `Proj.toSpecCoeff` to `Spec (.of R)`. -/
@[reassoc (attr := simp)]
theorem veroneseProjToProj_toSpecCoeff (d : ℕ) [NeZero d] :
    veroneseProjToProj 𝒜 d ≫ Proj.toSpecCoeff 𝒜 = Proj.toSpecCoeff (veroneseGrading 𝒜 d) := by
  rw [← projToVeroneseProj_toSpecCoeff 𝒜 d, veroneseProjToProj_projToVeroneseProj_assoc]

private theorem projToVeroneseProj_chart_toSpecZero (d : ℕ) [NeZero d] {m : ℕ} (hm : 0 < m)
    {f : A} (hf : f ∈ 𝒜 m) :
    Proj.awayι 𝒜 f hf hm ≫ projToVeroneseProj 𝒜 d ≫ Proj.toSpecZero (veroneseGrading 𝒜 d) =
      Proj.awayι 𝒜 f hf hm ≫ Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (GradedAlgebra.veroneseGradeZeroAlgEquiv 𝒜 d).toRingHom) := by
  rw [awayι_projToVeroneseProj_assoc 𝒜 hm hf, Proj.awayι_toSpecZero, Proj.awayι_toSpecZero_assoc,
    ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  congr 1; apply CommRingCat.hom_ext; refine RingHom.ext fun x ↦ val_injective _ ?_
  change (veronesePowAwayAlgEquiv (d := d) hf (fromZeroRingHom (veroneseGrading 𝒜 d) _ x)).val =
    (fromZeroRingHom 𝒜 _ (GradedAlgebra.veroneseGradeZeroAlgEquiv 𝒜 d x)).val
  have hx0 : fromZeroRingHom (veroneseGrading 𝒜 d) (Submonoid.powers (veronesePowElem hf d)) x =
      Away.mk (veroneseGrading 𝒜 d) (veronesePowElem_mem_veroneseGrading hf d) 0 x.val
        (by simp [x.property]) :=
    val_injective _ (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
  rw [hx0, veronesePowAwayAlgEquiv_mk, Away.val_mk, val_fromZeroRingHom,
    ← Localization.mk_one_eq_algebraMap]
  exact Localization.mk_eq_mk_iff.mpr (Localization.r_of_eq (by simp))

/-- `projToVeroneseProj 𝒜 d` commutes with `Proj.toSpecZero` via
`GradedAlgebra.veroneseGradeZeroAlgEquiv`. -/
@[reassoc]
theorem projToVeroneseProj_toSpecZero (d : ℕ) [NeZero d] :
    projToVeroneseProj 𝒜 d ≫ Proj.toSpecZero (veroneseGrading 𝒜 d) =
      Proj.toSpecZero 𝒜 ≫
        Spec.map (CommRingCat.ofHom (GradedAlgebra.veroneseGradeZeroAlgEquiv 𝒜 d).toRingHom) :=
  (Proj.affineOpenCover 𝒜).openCover.hom_ext _ _ fun s ↦
    projToVeroneseProj_chart_toSpecZero 𝒜 d s.1.pos s.2.property

/-- Preimage of a positive-degree Veronese standard open `D₊(g)` under `veroneseProjIso 𝒜 d` is
the ambient standard open `D₊(g : A)`. -/
theorem veroneseProjIso_preimage_basicOpen {d k : ℕ} [NeZero d] (hk : 0 < k)
    {g : veroneseSubalgebra 𝒜 d} (hg : g ∈ veroneseGrading 𝒜 d k) :
    (veroneseProjIso 𝒜 d).hom ⁻¹ᵁ Proj.basicOpen (veroneseGrading 𝒜 d) g =
      Proj.basicOpen 𝒜 (g : A) := by
  have : IsIso (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg).symm.toRingHom)) := by
    change IsIso (Spec.map (veroneseAwayAlgEquiv hg).symm.toRingEquiv.toCommRingCatIso.hom)
    infer_instance
  have : IsOpenImmersion (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg).symm.toRingHom) ≫
      Proj.awayι 𝒜 (g : A) (mem_veroneseGrading_iff.mp hg) (Nat.mul_pos hk (NeZero.pos d))) :=
    IsOpenImmersion.comp _ _
  rw [← Scheme.Hom.inv_image (veroneseProjIso 𝒜 d),
    ← Proj.opensRange_awayι (veroneseGrading 𝒜 d) g hg hk, ← Scheme.Hom.opensRange_comp]
  have hrange : (Proj.awayι (veroneseGrading 𝒜 d) g hg hk ≫ (veroneseProjIso 𝒜 d).inv).opensRange =
      (Spec.map (CommRingCat.ofHom (veroneseAwayAlgEquiv hg).symm.toRingHom) ≫
        Proj.awayι 𝒜 (g : A) (mem_veroneseGrading_iff.mp hg)
          (Nat.mul_pos hk (NeZero.pos d))).opensRange := by
    apply TopologicalSpace.Opens.ext
    change Set.range ⇑(Proj.awayι (veroneseGrading 𝒜 d) g hg hk ≫ (veroneseProjIso 𝒜 d).inv) = _
    rw [veroneseProjIso_inv, awayι_veroneseProjToProj 𝒜 hk hg]; rfl
  rw [hrange, Scheme.Hom.opensRange_comp_of_isIso, Proj.opensRange_awayι]

/-- Preimage of `D₊(g)` under `projToVeroneseProj 𝒜 d` is `D₊(g : A)`. -/
theorem projToVeroneseProj_preimage_basicOpen {d k : ℕ} [NeZero d] (hk : 0 < k)
    {g : veroneseSubalgebra 𝒜 d} (hg : g ∈ veroneseGrading 𝒜 d k) :
    projToVeroneseProj 𝒜 d ⁻¹ᵁ Proj.basicOpen (veroneseGrading 𝒜 d) g =
      Proj.basicOpen 𝒜 (g : A) :=
  veroneseProjIso_preimage_basicOpen 𝒜 hk hg

end ProjIso

end AlgebraicGeometry
