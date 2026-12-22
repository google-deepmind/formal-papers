module

public import PaperLib.CategoryTheory.Extriangulated.Defs

/-!
# Hom–Ext Exact Sequences, Two-Out-of-Three Isomorphisms, and Diagram Lemmas

This module derives the fundamental homological consequences of the Nakaoka–Palu external
triangulation axioms `(ET1)`–`(ET4)^op` on an additive category `C` equipped with
`S : ExtriangulatedStructure.{w} C`:

- Automatic zero-composition (`pullback_hom₂_ext`, `pushforward_hom₁_ext`) and the covariant and
  contravariant six-term $\mathrm{Hom}$--$\mathbb{E}$ exact sequences
  (`exists_comp_hom₁_eq_of_comp_hom₂_eq_zero`, `exists_comp_hom₂_eq_iff_pullback_eq_zero`,
  `exists_pullback_eq_of_pushforward_eq_zero`, `exists_pushforward_eq_of_pushforward_eq_zero`, and
  their contravariant duals).
- Factorization criteria and splitting equivalences for morphisms of $\mathbb{E}$-triangles
  (`ETriangle.Hom.factorsThrough_hom₁_iff_ext_eq_zero`,
  `ETriangle.Hom.factorsThrough_hom₂_iff_ext_eq_zero`,
  `ETriangle.Hom.factorsThrough_hom₁_iff_factorsThrough_hom₂`,
  `ETriangle.isSplitMono_hom₁_iff_ext_eq_zero`, `ETriangle.isSplitEpi_hom₂_iff_ext_eq_zero`,
  `ETriangle.isSplitMono_hom₁_iff_isSplitEpi_hom₂`).
- The two-out-of-three isomorphism theorem for morphisms of $\mathbb{E}$-triangles
  (`ETriangle.Hom.isIso_hom₃_of_isIso_hom₁_hom₂`,
  `ETriangle.Hom.isIso_hom₂_of_isIso_hom₁_hom₃`,
  `ETriangle.Hom.isIso_hom₁_of_isIso_hom₂_hom₃`).
- Direct-sum closure of inflations and deflations (`isInflation_biprod_lift`,
  `isDeflation_biprod_desc`), the `(ET4)` pushout-like factorization lemma
  (`exists_factor_et4_pushout`), and the octahedral composition lemma for conflations
  (`exists_noether_comp`).

## Main declarations

- `CategoryTheory.ExtriangulatedStructure.pullback_hom₂_ext`,
  `CategoryTheory.ExtriangulatedStructure.pushforward_hom₁_ext`,
  `CategoryTheory.ExtriangulatedStructure.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_comp_hom₂_eq_iff_pullback_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_pullback_eq_of_pushforward_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_pushforward_eq_of_pushforward_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_hom₂_comp_eq_of_hom₁_comp_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_hom₁_comp_eq_iff_pushforward_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_pushforward_eq_of_pullback_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.exists_pullback_eq_of_pullback_eq_zero`.
- `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.factorsThrough_hom₁_iff_ext_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.factorsThrough_hom₂_iff_ext_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.factorsThrough_hom₁_iff_factorsThrough_hom₂`
  (factorization equivalence),
  `CategoryTheory.ExtriangulatedStructure.ETriangle.isSplitMono_hom₁_iff_ext_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.isSplitEpi_hom₂_iff_ext_eq_zero`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.isSplitMono_hom₁_iff_isSplitEpi_hom₂`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.isIso_hom₃_of_isIso_hom₁_hom₂`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.isIso_hom₂_of_isIso_hom₁_hom₃`,
  `CategoryTheory.ExtriangulatedStructure.ETriangle.Hom.isIso_hom₁_of_isIso_hom₂_hom₃`.
- `CategoryTheory.ExtriangulatedStructure.isInflation_biprod_lift`,
  `CategoryTheory.ExtriangulatedStructure.isDeflation_biprod_desc`,
  `CategoryTheory.ExtriangulatedStructure.exists_factor_et4_pushout`,
  `CategoryTheory.ExtriangulatedStructure.exists_noether_comp`.

## References

* Panyue Zhou, Bin Zhu, *Triangulated quotient categories revisited*, arXiv:1608.00297 (2016)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace CategoryTheory.ExtriangulatedStructure

open CategoryTheory.Limits ZeroObject

universe w v u

section HomExtExact
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ExtriangulatedStructure.{w} C)

/-- Pulling back an extension along the second morphism of a realizing sequence vanishes. -/
theorem pullback_hom₂_ext {A B C₀ : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩) :
    S.pullback y δ = 0 := by
  obtain ⟨a, ha, _⟩ := S.realizes_et3Op (S.zero_id_realizes B) h
    (b := 𝟙 B) (c := y) (by simp)
  simp only [isExtMorphism_iff] at ha
  simpa using ha.symm

/-- Pushing forward an extension along the first morphism of a realizing sequence vanishes. -/
theorem pushforward_hom₁_ext {A B C₀ : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩) :
    S.pushforward x δ = 0 :=
  S.op.pullback_hom₂_ext ((S.op_realizes_op_iff δ ⟨B, x, y⟩).mpr h)

/-- Covariant exactness at `Hom(D, B)`: if `u ≫ y = 0` for a conflation `A ⟶ B ⟶ C₀`, then `u`
factors through `x`. -/
theorem exists_comp_hom₁_eq_of_comp_hom₂_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {u : D ⟶ B} (hu : u ≫ y = 0) : ∃ f : D ⟶ A, f ≫ x = u := by
  obtain ⟨f, _, hf⟩ := S.realizes_et3Op (S.id_zero_realizes D) h
    (b := u) (c := (0 : (0 : C) ⟶ C₀)) (by simpa using hu)
  exact ⟨f, by simpa using hf.symm⟩

/-- Covariant exactness at `Hom(D, C₀)`: `g : D ⟶ C₀` factors through `y` if and only if
`g^* δ = 0`. -/
theorem exists_comp_hom₂_eq_iff_pullback_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩) (g : D ⟶ C₀) :
    (∃ u : D ⟶ B, u ≫ y = g) ↔ S.pullback g δ = 0 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨u, rfl⟩
    rw [extPullback_comp, S.pullback_hom₂_ext h, map_zero]
  · intro hg
    have hm : S.IsExtMorphism (0 : (S.E.obj (Opposite.op D)).obj A) δ (𝟙 A) g := by
      simp only [isExtMorphism_iff, map_zero, hg]
    obtain ⟨b, _, hb₂⟩ := S.realizes_lift hm (S.split_realizes A D) h
    refine ⟨biprod.inr ≫ b, ?_⟩
    have h1 := congrArg (fun φ : A ⊞ D ⟶ C₀ ↦ biprod.inr ≫ φ) hb₂
    simpa only [ThreeTermSeq.split_hom₂, Category.id_comp, Category.comp_id,
      ← Category.assoc, biprod.inr_snd] using h1

/-- Covariant exactness at `E(D, A)`: if `x_* η = 0`, then `η = g^* δ` for some `g : D ⟶ C₀`. -/
theorem exists_pullback_eq_of_pushforward_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {η : (S.E.obj (Opposite.op D)).obj A} (hη : S.pushforward x η = 0) :
    ∃ g : D ⟶ C₀, S.pullback g δ = η := by
  obtain ⟨T, hT⟩ := S.exists_realizes η
  have hm : S.IsExtMorphism η (0 : (S.E.obj (Opposite.op D)).obj B) x (𝟙 D) := by
    simp only [isExtMorphism_iff, map_zero, hη]
  obtain ⟨b, hb₁, _⟩ := S.realizes_lift hm hT (S.split_realizes B D)
  have hb1' : T.hom₁ ≫ (b ≫ biprod.fst) = 𝟙 A ≫ x := by
    rw [← Category.assoc, hb₁]; simp
  obtain ⟨g, hg, _⟩ := S.realizes_et3 hT h hb1'
  simp only [isExtMorphism_iff] at hg
  exact ⟨g, by simpa using hg.symm⟩

/-- Covariant exactness at `E(D, B)`: if `y_* θ = 0`, then `θ = x_* η` for some
`η ∈ E(D, A)`. -/
theorem exists_pushforward_eq_of_pushforward_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {θ : (S.E.obj (Opposite.op D)).obj B} (hθ : S.pushforward y θ = 0) :
    ∃ η : (S.E.obj (Opposite.op D)).obj A, S.pushforward x η = θ := by
  obtain ⟨T, hT⟩ := S.exists_realizes θ
  obtain ⟨E₀, h', d, e, δ'', _, _, _, hde, _, hfx⟩ := S.et4 h hT
  rw [hθ] at hde
  have hm0 : S.IsExtMorphism (0 : (S.E.obj (Opposite.op D)).obj C₀)
      (0 : (S.E.obj (Opposite.op D)).obj C₀) (𝟙 C₀) (𝟙 D) := by
    simp only [isExtMorphism_iff, map_zero]
  obtain ⟨b, _, hb₂⟩ := S.realizes_lift hm0 (S.split_realizes C₀ D) hde
  have hes : (biprod.inr ≫ b) ≫ e = 𝟙 D := by
    have h1 := congrArg (fun φ : C₀ ⊞ D ⟶ D ↦ biprod.inr ≫ φ) hb₂
    simpa only [ThreeTermSeq.split_hom₂, Category.comp_id, ← Category.assoc,
      biprod.inr_snd] using h1
  refine ⟨S.pullback (biprod.inr ≫ b) δ'', ?_⟩
  change extPushforward S.E x (extPullback S.E (biprod.inr ≫ b) δ'') = θ
  rw [extPushforward_extPullback, hfx, ← extPullback_comp, hes, extPullback_id]

/-- Contravariant exactness at `Hom(B, D)`: if `x ≫ v = 0` for a conflation `A ⟶ B ⟶ C₀`, then `v`
factors through `y`. -/
theorem exists_hom₂_comp_eq_of_hom₁_comp_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {v : B ⟶ D} (hv : x ≫ v = 0) : ∃ g : C₀ ⟶ D, y ≫ g = v := by
  obtain ⟨g, hg⟩ := S.op.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero
    ((S.op_realizes_op_iff δ ⟨B, x, y⟩).mpr h) (u := v.op) (Quiver.Hom.unop_inj (by simpa using hv))
  exact ⟨g.unop, Quiver.Hom.op_inj (by simpa using hg)⟩

/-- Contravariant exactness at `Hom(A, D)`: `g : A ⟶ D` factors through `x` if and only if
`g_* δ = 0`. -/
theorem exists_hom₁_comp_eq_iff_pushforward_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩) (g : A ⟶ D) :
    (∃ f : B ⟶ D, x ≫ f = g) ↔ S.pushforward g δ = 0 := by
  have hop := S.op.exists_comp_hom₂_eq_iff_pullback_eq_zero
    ((S.op_realizes_op_iff δ ⟨B, x, y⟩).mpr h) g.op
  constructor
  · rintro ⟨f, rfl⟩
    exact hop.mp ⟨f.op, Quiver.Hom.unop_inj (by simp)⟩
  · intro hg
    obtain ⟨f, hf⟩ := hop.mpr hg
    exact ⟨f.unop, Quiver.Hom.op_inj (by simpa using hf)⟩

/-- Contravariant exactness at `E(C₀, D)`: if `y^* η = 0`, then `η = g_* δ` for some
`g : A ⟶ D`. -/
theorem exists_pushforward_eq_of_pullback_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {η : (S.E.obj (Opposite.op C₀)).obj D} (hη : S.pullback y η = 0) :
    ∃ g : A ⟶ D, S.pushforward g δ = η := by
  obtain ⟨g, hg⟩ := S.op.exists_pullback_eq_of_pushforward_eq_zero
    ((S.op_realizes_op_iff δ ⟨B, x, y⟩).mpr h) (η := η) hη
  exact ⟨g.unop, hg⟩

/-- Contravariant exactness at `E(B, D)`: if `x^* θ = 0`, then `θ = y^* η` for some
`η ∈ E(C₀, D)`. -/
theorem exists_pullback_eq_of_pullback_eq_zero {A B C₀ D : C} {x : A ⟶ B} {y : B ⟶ C₀}
    {δ : (S.E.obj (Opposite.op C₀)).obj A} (h : S.Realizes δ ⟨B, x, y⟩)
    {θ : (S.E.obj (Opposite.op B)).obj D} (hθ : S.pullback x θ = 0) :
    ∃ η : (S.E.obj (Opposite.op C₀)).obj D, S.pullback y η = θ := by
  obtain ⟨η, hη⟩ := S.op.exists_pushforward_eq_of_pushforward_eq_zero
    ((S.op_realizes_op_iff δ ⟨B, x, y⟩).mpr h) (θ := θ) hθ
  exact ⟨η, hη⟩

end HomExtExact

section FactorizationAndFiveLemma
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]

namespace ETriangle
namespace Hom
variable {S : ExtriangulatedStructure.{w} C} {T T' : S.ETriangle} (φ : T ⟶ T')

/-- In a morphism of $\mathbb{E}$-triangles `(a, b, c)`, `a` factors through `T.hom₁` iff
`a_* T.ext = 0`. -/
theorem factorsThrough_hom₁_iff_ext_eq_zero :
    (∃ s : T.obj₂ ⟶ T'.obj₁, T.hom₁ ≫ s = φ.hom₁) ↔ S.pushforward φ.hom₁ T.ext = 0 :=
  S.exists_hom₁_comp_eq_iff_pushforward_eq_zero T.realizes φ.hom₁

/-- In a morphism of $\mathbb{E}$-triangles `(a, b, c)`, `c` factors through `T'.hom₂` iff
`c^* T'.ext = 0`. -/
theorem factorsThrough_hom₂_iff_ext_eq_zero :
    (∃ t : T.obj₃ ⟶ T'.obj₂, t ≫ T'.hom₂ = φ.hom₃) ↔ S.pullback φ.hom₃ T'.ext = 0 :=
  S.exists_comp_hom₂_eq_iff_pullback_eq_zero T'.realizes φ.hom₃

/-- In a morphism of $\mathbb{E}$-triangles `(a, b, c)`, `a` factors through `T.hom₁` iff `c`
factors through `T'.hom₂`. -/
theorem factorsThrough_hom₁_iff_factorsThrough_hom₂ :
    (∃ s : T.obj₂ ⟶ T'.obj₁, T.hom₁ ≫ s = φ.hom₁) ↔
      (∃ t : T.obj₃ ⟶ T'.obj₂, t ≫ T'.hom₂ = φ.hom₃) := by
  rw [φ.factorsThrough_hom₁_iff_ext_eq_zero, φ.factorsThrough_hom₂_iff_ext_eq_zero]
  have h := φ.isExtMorphism
  simp only [isExtMorphism_iff] at h
  rw [h]

end Hom

variable {S : ExtriangulatedStructure.{w} C} (T : S.ETriangle)

/-- For an $\mathbb{E}$-triangle `T`, `T.hom₁` is a split monomorphism iff `T.ext = 0`. -/
theorem isSplitMono_hom₁_iff_ext_eq_zero : IsSplitMono T.hom₁ ↔ T.ext = 0 := by
  have h := (Hom.id T).factorsThrough_hom₁_iff_ext_eq_zero
  change (∃ s : T.obj₂ ⟶ T.obj₁, T.hom₁ ≫ s = 𝟙 T.obj₁) ↔ S.pushforward (𝟙 T.obj₁) T.ext = 0 at h
  rw [extPushforward_id] at h
  exact ⟨fun ⟨⟨r, hr⟩⟩ ↦ h.mp ⟨r, hr⟩, fun h0 ↦ let ⟨r, hr⟩ := h.mpr h0; ⟨⟨r, hr⟩⟩⟩

/-- For an $\mathbb{E}$-triangle `T`, `T.hom₂` is a split epimorphism iff `T.ext = 0`. -/
theorem isSplitEpi_hom₂_iff_ext_eq_zero : IsSplitEpi T.hom₂ ↔ T.ext = 0 := by
  have h := (Hom.id T).factorsThrough_hom₂_iff_ext_eq_zero
  change (∃ t : T.obj₃ ⟶ T.obj₂, t ≫ T.hom₂ = 𝟙 T.obj₃) ↔ S.pullback (𝟙 T.obj₃) T.ext = 0 at h
  rw [extPullback_id] at h
  exact ⟨fun ⟨⟨s, hs⟩⟩ ↦ h.mp ⟨s, hs⟩, fun h0 ↦ let ⟨s, hs⟩ := h.mpr h0; ⟨⟨s, hs⟩⟩⟩

/-- For an $\mathbb{E}$-triangle `T`, `T.hom₁` is a split monomorphism iff `T.hom₂` is a split
epimorphism. -/
theorem isSplitMono_hom₁_iff_isSplitEpi_hom₂ : IsSplitMono T.hom₁ ↔ IsSplitEpi T.hom₂ := by
  rw [T.isSplitMono_hom₁_iff_ext_eq_zero, T.isSplitEpi_hom₂_iff_ext_eq_zero]

namespace Hom
omit [HasZeroObject C] [HasBinaryBiproducts C] in
private lemma isIso_of_end_sq_zero_aux {X : C} (f : X ⟶ X)
    (he : (𝟙 X - f) ≫ (𝟙 X - f) = 0) : IsIso f := by
  refine ⟨⟨𝟙 X + (𝟙 X - f), ?_, ?_⟩⟩
  · have h1 : f ≫ (𝟙 X + (𝟙 X - f)) = 𝟙 X - (𝟙 X - f) ≫ (𝟙 X - f) := by
      simp only [Preadditive.comp_add, Preadditive.comp_sub, Preadditive.sub_comp,
        Category.comp_id, Category.id_comp]
      abel
    rw [h1, he, sub_zero]
  · have h1 : (𝟙 X + (𝟙 X - f)) ≫ f = 𝟙 X - (𝟙 X - f) ≫ (𝟙 X - f) := by
      simp only [Preadditive.add_comp, Preadditive.sub_comp, Preadditive.comp_sub,
        Category.comp_id, Category.id_comp]
      abel
    rw [h1, he, sub_zero]

variable {T T' : S.ETriangle} (φ : T ⟶ T')

private lemma isIso_comp_hom₃_of_lift [IsIso φ.hom₁] [IsIso φ.hom₂]
    {c' : T'.obj₃ ⟶ T.obj₃} (hc'ext : S.IsExtMorphism T'.ext T.ext (inv φ.hom₁) c')
    (hc'23 : T'.hom₂ ≫ c' = inv φ.hom₂ ≫ T.hom₂) : IsIso (c' ≫ φ.hom₃) := by
  let e : T'.obj₃ ⟶ T'.obj₃ := 𝟙 T'.obj₃ - c' ≫ φ.hom₃
  have hey : T'.hom₂ ≫ e = 0 := by
    dsimp [e]
    rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hc'23,
      Category.assoc, ← φ.comm₂₃, IsIso.inv_hom_id_assoc, sub_self]
  have heext : S.pullback e T'.ext = 0 := by
    dsimp [e]
    rw [extPullback_sub, extPullback_id]
    have h1 : S.IsExtMorphism T'.ext T.ext (inv φ.hom₁) c' := hc'ext
    simp only [isExtMorphism_iff] at h1
    have h2 := congrArg (extPushforward S.E φ.hom₁) h1
    rw [← extPushforward_comp, IsIso.inv_hom_id, extPushforward_id,
      ← extPullback_extPushforward] at h2
    have h3 : (extPullback S.E (c' ≫ φ.hom₃)) T'.ext = T'.ext := by
      rw [extPullback_comp]
      have hφ : (extPullback S.E φ.hom₃) T'.ext = (extPushforward S.E φ.hom₁) T.ext :=
        φ.isExtMorphism.symm
      rw [hφ, ← h2]
    rw [h3, sub_self]
  obtain ⟨s, hs⟩ := (S.exists_comp_hom₂_eq_iff_pullback_eq_zero T'.realizes e).mpr heext
  have hee : e ≫ e = 0 := by
    calc e ≫ e = (s ≫ T'.hom₂) ≫ e := by rw [hs]
      _ = s ≫ (T'.hom₂ ≫ e) := Category.assoc _ _ _
      _ = 0 := by rw [hey, comp_zero]
  exact isIso_of_end_sq_zero_aux (c' ≫ φ.hom₃) hee

/-- Two-out-of-three isomorphism theorem, part (1): if `φ.hom₁` and `φ.hom₂` are isomorphisms,
then `φ.hom₃` is an isomorphism. -/
theorem isIso_hom₃_of_isIso_hom₁_hom₂ [IsIso φ.hom₁] [IsIso φ.hom₂] : IsIso φ.hom₃ := by
  have h12 : T'.hom₁ ≫ inv φ.hom₂ = inv φ.hom₁ ≫ T.hom₁ := by
    rw [← cancel_mono φ.hom₂, Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, φ.comm₁₂, IsIso.inv_hom_id_assoc]
  obtain ⟨c', hc'ext, hc'23⟩ := S.realizes_et3 T'.realizes T.realizes h12
  have hcomp₁ : IsIso (c' ≫ φ.hom₃) := φ.isIso_comp_hom₃_of_lift hc'ext hc'23
  let ψ : T' ⟶ T := ⟨inv φ.hom₁, inv φ.hom₂, c', h12, hc'23.symm, hc'ext⟩
  have h12' : T.hom₁ ≫ inv ψ.hom₂ = inv ψ.hom₁ ≫ T'.hom₁ := by
    dsimp [ψ]
    rw [← cancel_mono (inv φ.hom₂), Category.assoc, IsIso.inv_hom_id, Category.comp_id,
      Category.assoc, h12, IsIso.inv_hom_id_assoc]
  obtain ⟨c'', hc''ext, hc''23⟩ := S.realizes_et3 T.realizes T'.realizes h12'
  have hcomp₂ : IsIso (c'' ≫ c') := ψ.isIso_comp_hom₃_of_lift hc''ext hc''23
  have hc'_iso : IsIso c' :=
    ⟨⟨φ.hom₃ ≫ inv (c' ≫ φ.hom₃),
      by calc c' ≫ (φ.hom₃ ≫ inv (c' ≫ φ.hom₃)) = (c' ≫ φ.hom₃) ≫ inv (c' ≫ φ.hom₃) :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 T'.obj₃ := IsIso.hom_inv_id _,
      by have hl : (inv (c'' ≫ c') ≫ c'') ≫ c' = 𝟙 T.obj₃ := by
           rw [Category.assoc, IsIso.inv_hom_id]
         calc (φ.hom₃ ≫ inv (c' ≫ φ.hom₃)) ≫ c'
             = ((inv (c'' ≫ c') ≫ c'') ≫ c') ≫ (φ.hom₃ ≫ inv (c' ≫ φ.hom₃)) ≫ c' := by
                 rw [hl, Category.id_comp]
           _ = (inv (c'' ≫ c') ≫ c'') ≫ ((c' ≫ φ.hom₃) ≫ inv (c' ≫ φ.hom₃)) ≫ c' := by
                 simp only [Category.assoc]
           _ = 𝟙 T.obj₃ := by rw [IsIso.hom_inv_id, Category.id_comp, hl]⟩⟩
  have heq : φ.hom₃ = inv c' ≫ (c' ≫ φ.hom₃) := by
    rw [← Category.assoc, IsIso.inv_hom_id, Category.id_comp]
  rw [heq]
  infer_instance

/-- Two-out-of-three isomorphism theorem, part (2): if `φ.hom₁` and `φ.hom₃` are isomorphisms,
then `φ.hom₂` is an isomorphism. -/
theorem isIso_hom₂_of_isIso_hom₁_hom₃ [IsIso φ.hom₁] [IsIso φ.hom₃] : IsIso φ.hom₂ := by
  have hm : S.IsExtMorphism T'.ext T.ext (inv φ.hom₁) (inv φ.hom₃) := by
    simp only [isExtMorphism_iff]
    have h := φ.isExtMorphism
    simp only [isExtMorphism_iff] at h
    have h1 := congrArg (S.pullback (inv φ.hom₃)) h
    rw [← extPullback_comp, IsIso.inv_hom_id, extPullback_id, extPullback_extPushforward] at h1
    have h2 := congrArg (S.pushforward (inv φ.hom₁)) h1
    rw [← extPushforward_comp, IsIso.hom_inv_id, extPushforward_id] at h2
    exact h2.symm
  obtain ⟨b', hb'1, hb'2⟩ := S.realizes_lift hm T'.realizes T.realizes
  have hsq : ∀ {U : S.ETriangle} (g : U.obj₂ ⟶ U.obj₂),
      U.hom₁ ≫ g = 0 → g ≫ U.hom₂ = 0 → g ≫ g = 0 := by
    intro U g hg1 hg2
    obtain ⟨u, hu⟩ := S.exists_hom₂_comp_eq_of_hom₁_comp_eq_zero U.realizes hg1
    obtain ⟨v, hv⟩ := S.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero U.realizes hg2
    have h12 : U.hom₁ ≫ U.hom₂ = 0 := S.comp_eq_zero_of_realizes U.realizes
    calc g ≫ g = (v ≫ U.hom₁) ≫ (U.hom₂ ≫ u) := by rw [hv, hu]
      _ = 0 := by rw [Category.assoc, ← Category.assoc U.hom₁, h12, zero_comp, comp_zero]
  have hb'b : IsIso (b' ≫ φ.hom₂) := isIso_of_end_sq_zero_aux (b' ≫ φ.hom₂) <| hsq _
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, hb'1, Category.assoc,
      φ.comm₁₂, IsIso.inv_hom_id_assoc, sub_self])
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, φ.comm₂₃, ← Category.assoc b',
      hb'2, Category.assoc, IsIso.inv_hom_id, Category.comp_id, sub_self])
  have hbb' : IsIso (φ.hom₂ ≫ b') := isIso_of_end_sq_zero_aux (φ.hom₂ ≫ b') <| hsq _
    (by rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc, φ.comm₁₂, Category.assoc,
      hb'1, IsIso.hom_inv_id_assoc, sub_self])
    (by rw [Preadditive.sub_comp, Category.id_comp, Category.assoc, hb'2, ← Category.assoc φ.hom₂,
      φ.comm₂₃, Category.assoc, IsIso.hom_inv_id, Category.comp_id, sub_self])
  refine ⟨⟨b' ≫ inv (φ.hom₂ ≫ b'), ?_, ?_⟩⟩
  · rw [← Category.assoc, IsIso.hom_inv_id]
  · have hl : (inv (b' ≫ φ.hom₂) ≫ b') ≫ φ.hom₂ = 𝟙 T'.obj₂ := by
      rw [Category.assoc, IsIso.inv_hom_id]
    calc (b' ≫ inv (φ.hom₂ ≫ b')) ≫ φ.hom₂
        = ((inv (b' ≫ φ.hom₂) ≫ b') ≫ φ.hom₂) ≫ (b' ≫ inv (φ.hom₂ ≫ b')) ≫ φ.hom₂ := by
            rw [hl, Category.id_comp]
      _ = (inv (b' ≫ φ.hom₂) ≫ b') ≫ ((φ.hom₂ ≫ b') ≫ inv (φ.hom₂ ≫ b')) ≫ φ.hom₂ := by
            simp only [Category.assoc]
      _ = 𝟙 T'.obj₂ := by rw [IsIso.hom_inv_id, Category.id_comp, hl]

/-- Two-out-of-three isomorphism theorem, part (3): if `φ.hom₂` and `φ.hom₃` are isomorphisms,
then `φ.hom₁` is an isomorphism. -/
theorem isIso_hom₁_of_isIso_hom₂_hom₃ [IsIso φ.hom₂] [IsIso φ.hom₃] : IsIso φ.hom₁ := by
  let Top : S.op.ETriangle :=
    ⟨Opposite.op T.obj₃, Opposite.op T.obj₂, Opposite.op T.obj₁,
      T.hom₂.op, T.hom₁.op, T.ext,
      (S.op_realizes_op_iff T.ext ⟨T.obj₂, T.hom₁, T.hom₂⟩).mpr T.realizes⟩
  let T'op : S.op.ETriangle :=
    ⟨Opposite.op T'.obj₃, Opposite.op T'.obj₂, Opposite.op T'.obj₁,
      T'.hom₂.op, T'.hom₁.op, T'.ext,
      (S.op_realizes_op_iff T'.ext ⟨T'.obj₂, T'.hom₁, T'.hom₂⟩).mpr T'.realizes⟩
  have hc12 : T'op.hom₁ ≫ φ.hom₂.op = φ.hom₃.op ≫ Top.hom₁ :=
    Quiver.Hom.unop_inj (by dsimp [Top, T'op]; exact φ.comm₂₃)
  have hc23 : φ.hom₂.op ≫ Top.hom₂ = T'op.hom₂ ≫ φ.hom₁.op :=
    Quiver.Hom.unop_inj (by dsimp [Top, T'op]; exact φ.comm₁₂)
  have hext : S.op.IsExtMorphism T'op.ext Top.ext φ.hom₃.op φ.hom₁.op := by
    simp only [isExtMorphism_iff]
    have h := φ.isExtMorphism
    simp only [isExtMorphism_iff] at h
    exact h.symm
  let φop : T'op ⟶ Top := ⟨φ.hom₃.op, φ.hom₂.op, φ.hom₁.op, hc12, hc23, hext⟩
  have _ : IsIso φop.hom₁ := inferInstanceAs (IsIso φ.hom₃.op)
  have _ : IsIso φop.hom₂ := inferInstanceAs (IsIso φ.hom₂.op)
  let _ : IsIso φop.hom₃ := φop.isIso_hom₃_of_isIso_hom₁_hom₂
  exact isIso_of_op φ.hom₁

end Hom
end ETriangle
end FactorizationAndFiveLemma

section DirectSumAndNoether
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasBinaryBiproducts C]
  (S : ExtriangulatedStructure.{w} C)

/-- Direct-sum closure of inflations (`[NP, Corollary 3.16(1)]`): if `x : A ⟶ B` is an inflation
and `f : A ⟶ C₀` is any morphism, then `biprod.lift f x : A ⟶ C₀ ⊞ B` is an inflation. -/
theorem isInflation_biprod_lift {A B C₀ : C} {x : A ⟶ B} (hx : S.IsInflation x) (f : A ⟶ C₀) :
    S.IsInflation (biprod.lift f x) := by
  obtain ⟨D, y, δ, hxy⟩ := hx
  let β : C₀ ⊞ A ≅ C₀ ⊞ A :=
    { hom := biprod.desc biprod.inl (biprod.inr + f ≫ biprod.inl)
      inv := biprod.desc biprod.inl (biprod.inr - f ≫ biprod.inl)
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · simp only [← Category.assoc, biprod.inr_desc]
          erw [Preadditive.add_comp]
          simp [biprod.inr_desc, biprod.inl_desc]
      inv_hom_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · simp only [← Category.assoc, biprod.inr_desc]
          erw [Preadditive.sub_comp]
          simp [biprod.inr_desc, biprod.inl_desc] }
  have hβ_inr : biprod.inr ≫ β.hom = biprod.lift f (𝟙 A) := by
    apply biprod.hom_ext <;> simp [β]
  have hinf₁ : S.IsInflation (biprod.lift f (𝟙 A)) := by
    rw [← hβ_inr]
    exact S.isInflation_comp_iso ⟨C₀, biprod.fst, 0, S.split_swap_realizes A C₀⟩ β
  have hinf₂ : S.IsInflation (biprod.map (𝟙 C₀) x) :=
    ⟨(0 : C) ⊞ D, biprod.map (0 : C₀ ⟶ (0 : C)) y, S.biprodExt 0 δ,
      S.realizes_biprod (S.id_zero_realizes C₀) hxy⟩
  have hcomp : biprod.lift f (𝟙 A) ≫ biprod.map (𝟙 C₀) x = biprod.lift f x := by
    apply biprod.hom_ext <;> simp
  rw [← hcomp]
  obtain ⟨E₁, g₁, δ₁, h₁⟩ := hinf₁
  obtain ⟨E₂, g₂, δ₂, h₂⟩ := hinf₂
  obtain ⟨C₁, k₁, _, _, δ''₁, hδ''₁, _⟩ := S.et4 h₁ h₂
  exact ⟨C₁, k₁, δ''₁, hδ''₁⟩

/-- Direct-sum closure of deflations (`[NP, Corollary 3.16(2)]`): if `y : D ⟶ C₀` is a deflation
and `f : A ⟶ C₀` is any morphism, then `biprod.desc y f : D ⊞ A ⟶ C₀` is a deflation. -/
theorem isDeflation_biprod_desc {A C₀ D : C} {y : D ⟶ C₀} (hy : S.IsDeflation y) (f : A ⟶ C₀) :
    S.IsDeflation (biprod.desc y f) := by
  obtain ⟨B, x, δ, hxy⟩ := hy
  have hyop : S.op.IsInflation y.op :=
    ((S.op_isConflation_op_iff x y).mpr ⟨δ, hxy⟩).isInflation
  obtain ⟨Eop, gop, δop, hgop⟩ := S.op.isInflation_biprod_lift hyop f.op
  let ψ : Opposite.op A ⊞ Opposite.op D ≅ Opposite.op (D ⊞ A) :=
    (biprod.braiding (Opposite.op A) (Opposite.op D)).trans (biprod.opIso D A).symm
  have h1 : S.op.IsConflation (biprod.lift f.op y.op ≫ ψ.hom) (ψ.inv ≫ gop) :=
    S.op.isConflation_of_iso (Iso.refl _) ψ (Iso.refl _) (by simp) (by simp) ⟨δop, hgop⟩
  have heq : (biprod.lift f.op y.op ≫ ψ.hom).unop = biprod.desc y f := by
    apply biprod.hom_ext'
    · apply Quiver.Hom.op_inj
      simp [ψ]
    · apply Quiver.Hom.op_inj
      simp [ψ]
  have h2 := (S.op_isConflation_op_iff (ψ.inv ≫ gop).unop
    (biprod.lift f.op y.op ≫ ψ.hom).unop).mp (by simpa using h1)
  rw [heq] at h2
  exact h2.isDeflation

/-- Universal pushout-like factorization in an `(ET4)` square (`[NP, Lemma 3.13]`). -/
theorem exists_factor_et4_pushout {A B C₀ D E₀ F X : C}
    {f : A ⟶ B} {f' : B ⟶ D} {g : B ⟶ C₀} {g' : C₀ ⟶ F}
    {h' : C₀ ⟶ E₀} {d : D ⟶ E₀} {e : E₀ ⟶ F}
    {δ : (S.E.obj (Opposite.op D)).obj A} {δ' : (S.E.obj (Opposite.op F)).obj B}
    (_h1 : S.Realizes δ ⟨B, f, f'⟩) (h2 : S.Realizes δ' ⟨C₀, g, g'⟩)
    (hcomm : f' ≫ d = g ≫ h') (he : h' ≫ e = g')
    (hde : S.Realizes (S.pushforward f' δ') ⟨E₀, d, e⟩)
    {α : D ⟶ X} {β : C₀ ⟶ X} (hαβ : g ≫ β = f' ≫ α) :
    ∃ γ : E₀ ⟶ X, d ≫ γ = α ∧ h' ≫ γ = β := by
  have hαext : S.pushforward α (S.pushforward f' δ') = 0 := by
    rw [← extPushforward_comp, ← hαβ, extPushforward_comp, S.pushforward_hom₁_ext h2, map_zero]
  obtain ⟨γ₀, hγ₀⟩ := (S.exists_hom₁_comp_eq_iff_pushforward_eq_zero hde α).mpr hαext
  have hgβ : g ≫ (β - h' ≫ γ₀) = 0 := by
    rw [Preadditive.comp_sub, hαβ, ← Category.assoc, ← hcomm, Category.assoc, hγ₀, sub_self]
  obtain ⟨u, hu⟩ := S.exists_hom₂_comp_eq_of_hom₁_comp_eq_zero h2 hgβ
  refine ⟨γ₀ + e ≫ u, ?_, ?_⟩
  · rw [Preadditive.comp_add, hγ₀, ← Category.assoc, S.comp_eq_zero_of_realizes hde,
      zero_comp, add_zero]
  · rw [Preadditive.comp_add, ← Category.assoc, he, hu, add_sub_cancel]

/-- Octahedral composition lemma for conflations (`[NP, Proposition 3.17]`). -/
theorem exists_noether_comp {A B C₀ D E F : C}
    {f : A ⟶ B} {f' : B ⟶ C₀} {g : A ⟶ D} {g' : D ⟶ F} {h : E ⟶ B} {h' : B ⟶ D}
    {δf : (S.E.obj (Opposite.op C₀)).obj A} {δg : (S.E.obj (Opposite.op F)).obj A}
    {δh : (S.E.obj (Opposite.op D)).obj E}
    (hf : S.Realizes δf ⟨B, f, f'⟩) (hg : S.Realizes δg ⟨D, g, g'⟩)
    (hh : S.Realizes δh ⟨B, h, h'⟩) (hcomp : f ≫ h' = g) :
    ∃ (y : C₀ ⟶ F) (δ : (S.E.obj (Opposite.op F)).obj E),
      S.Realizes δ ⟨C₀, h ≫ f', y⟩ ∧
      f' ≫ y = h' ≫ g' ∧
      S.pullback g' δ = δh ∧
      S.pullback y δg = δf := by
  obtain ⟨y, hyext, hy23⟩ := S.realizes_et3 hf hg (a := 𝟙 A) (b := h') (by simpa using hcomp)
  simp only [isExtMorphism_iff, extPushforward_id] at hyext
  obtain ⟨E₀, h₀, d₀, e₀, δ'', hδ'', he₀g, hd₀h, hd₀e₀, he₀δ'', hg'δ''⟩ := S.et4Op hg hh
  have hg_pull : S.pullback g δh = 0 := by
    rw [← hcomp, extPullback_comp, S.pullback_hom₂_ext hh, map_zero]
  rw [hg_pull] at hd₀e₀
  obtain ⟨b₀, hb₀₁, hb₀₂⟩ := S.realizes_lift
    (show S.IsExtMorphism (0 : (S.E.obj (Opposite.op A)).obj E) 0 (𝟙 E) (𝟙 A) by
      simp only [isExtMorphism_iff, map_zero])
    (S.split_realizes E A) hd₀e₀
  have hb₀_iso : IsIso b₀ := by
    let φ0 : S.ETriangle := ⟨E, E ⊞ A, A, biprod.inl, biprod.snd, 0, S.split_realizes E A⟩
    let φ1 : S.ETriangle := ⟨E, E₀, A, d₀, e₀, 0, hd₀e₀⟩
    let m0 : φ0 ⟶ φ1 := ⟨𝟙 E, b₀, 𝟙 A, hb₀₁, hb₀₂,
      by dsimp [φ0, φ1]; simp only [isExtMorphism_iff, map_zero]⟩
    have _ : IsIso m0.hom₁ := inferInstanceAs (IsIso (𝟙 E))
    have _ : IsIso m0.hom₃ := inferInstanceAs (IsIso (𝟙 A))
    exact m0.isIso_hom₂_of_isIso_hom₁_hom₃
  let h₁ : E ⊞ A ⟶ B := b₀ ≫ h₀
  have h₁_inl : biprod.inl ≫ h₁ = h := by
    dsimp [h₁]; rw [← Category.assoc]
    have _h1 : biprod.inl ≫ b₀ = d₀ := by
      simpa only [ThreeTermSeq.split_hom₁, Category.id_comp] using hb₀₁
    rw [_h1, hd₀h]
  have h₁_inr_h' : (biprod.inr ≫ h₁) ≫ h' = g := by
    have he₀_eq : b₀ ≫ e₀ = biprod.snd := by
      simpa only [ThreeTermSeq.split_hom₂, Category.comp_id] using hb₀₂
    calc (biprod.inr ≫ (b₀ ≫ h₀)) ≫ h'
        = biprod.inr ≫ b₀ ≫ (h₀ ≫ h') := by simp only [Category.assoc]
      _ = biprod.inr ≫ (b₀ ≫ e₀) ≫ g := by rw [← he₀g, Category.assoc]
      _ = biprod.inr ≫ biprod.snd ≫ g := by rw [he₀_eq]
      _ = g := by simp
  have hdiff : (biprod.inr ≫ h₁ - f) ≫ h' = 0 := by
    rw [Preadditive.sub_comp, h₁_inr_h', hcomp, sub_self]
  obtain ⟨r, hr⟩ := S.exists_comp_hom₁_eq_of_comp_hom₂_eq_zero hh hdiff
  let α : E ⊞ A ≅ E ⊞ A :=
    { hom := biprod.desc biprod.inl (biprod.inr - r ≫ biprod.inl)
      inv := biprod.desc biprod.inl (biprod.inr + r ≫ biprod.inl)
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · simp only [← Category.assoc, biprod.inr_desc]
          rw [Preadditive.sub_comp, biprod.inr_desc, Category.assoc, biprod.inl_desc]
          abel_nf
          exact (Category.comp_id _).symm
      inv_hom_id := by
        apply biprod.hom_ext'
        · rw [← Category.assoc, biprod.inl_desc, biprod.inl_desc, Category.comp_id]
        · simp only [← Category.assoc, biprod.inr_desc]
          erw [Preadditive.add_comp]
          simp [biprod.inr_desc, biprod.inl_desc] }
  let h₂ : E ⊞ A ⟶ B := α.hom ≫ h₁
  have h₂_inl : biprod.inl ≫ h₂ = h := by
    have _h1 : biprod.inl ≫ α.hom = biprod.inl := by simp [α]
    rw [← Category.assoc, _h1, h₁_inl]
  have h₂_inr : biprod.inr ≫ h₂ = f := by
    have _h1 : biprod.inr ≫ α.hom = biprod.inr - r ≫ biprod.inl := by simp [α]
    rw [← Category.assoc, _h1, Preadditive.sub_comp, Category.assoc, h₁_inl, hr]
    abel
  let b₀' : E ⊞ A ⟶ E₀ := b₀
  have hb₀'_iso : IsIso b₀' := hb₀_iso
  let eαb₀ : E ⊞ A ≅ E₀ := α.trans (asIso b₀')
  let δ₂ : (S.E.obj (Opposite.op F)).obj (E ⊞ A) := S.pushforward eαb₀.inv δ''
  have hδ₂ : S.Realizes δ₂ ⟨B, h₂, h' ≫ g'⟩ := by
    refine S.realizes_of_iso eαb₀.symm (Iso.refl B) (Iso.refl F)
      ?_ (by simp) ?_ hδ''
    · dsimp [h₂, h₁, eαb₀, b₀']
      rw [Category.assoc, ← Category.assoc α.inv, Iso.inv_hom_id, Category.id_comp,
        ← Category.assoc, IsIso.inv_hom_id, Category.id_comp, Category.comp_id]
    · dsimp [δ₂]
      simp only [isExtMorphism_iff, extPullback_id]
  have hδ₂_snd : S.pushforward biprod.snd δ₂ = δg := by
    have _h1 : eαb₀.inv ≫ biprod.snd = e₀ := by
      rw [Iso.inv_comp_eq]
      have he₀_eq : b₀' ≫ e₀ = biprod.snd := by
        simpa only [ThreeTermSeq.split_hom₂, Category.comp_id, b₀'] using hb₀₂
      dsimp [eαb₀]
      rw [Category.assoc, he₀_eq]
      apply biprod.hom_ext' <;> simp [α]
    dsimp [δ₂]; rw [← extPushforward_comp, _h1, he₀δ'']
  have hδ₂_fst_g' : S.pullback g' (S.pushforward biprod.fst δ₂) = δh := by
    have _h1 : d₀ ≫ eαb₀.inv = biprod.inl := by
      rw [Iso.comp_inv_eq]
      have ha : biprod.inl ≫ α.hom = biprod.inl := by simp [α]
      dsimp [eαb₀]
      rw [← Category.assoc, ha]
      simpa only [ThreeTermSeq.split_hom₁, Category.id_comp, b₀'] using hb₀₁.symm
    have hpull : S.pullback g' δ₂ = S.pushforward biprod.inl δh := by
      dsimp [δ₂]
      rw [extPullback_extPushforward, hg'δ'', ← extPushforward_comp, _h1]
    rw [extPullback_extPushforward, hpull, ← extPushforward_comp, biprod.inl_fst,
      extPushforward_id]
  obtain ⟨C₁, k₁, d₁, e₁, δ''₁, hδ''₁, hfd₁, hk₁e₁, hd₁e₁, _, hpush_inr⟩ :=
    S.et4 (δ' := δ₂) (S.split_swap_realizes A E) hδ₂
  have hcomp_f : (biprod.inr : A ⟶ E ⊞ A) ≫ h₂ = f := h₂_inr
  have hδ''₁_f : S.Realizes δ''₁ ⟨B, f, k₁⟩ := by
    change S.realization δ''₁ = ThreeTermSeqClass.mk ⟨B, biprod.inr ≫ h₂, k₁⟩ at hδ''₁
    change S.realization δ''₁ = ThreeTermSeqClass.mk ⟨B, f, k₁⟩
    rw [hcomp_f] at hδ''₁; exact hδ''₁
  obtain ⟨u, huext, huk₁⟩ := S.realizes_et3 hδ''₁_f hf (a := 𝟙 A) (b := 𝟙 B) (by simp)
  simp only [isExtMorphism_iff, extPushforward_id] at huext
  dsimp at huk₁
  rw [Category.id_comp] at huk₁
  have hu_iso : IsIso u := by
    let φ0 : S.ETriangle := ⟨A, B, C₁, f, k₁, δ''₁, hδ''₁_f⟩
    let φ1 : S.ETriangle := ⟨A, B, C₀, f, f', δf, hf⟩
    let m0 : φ0 ⟶ φ1 := ⟨𝟙 A, 𝟙 B, u, by dsimp [φ0, φ1]; simp,
      by dsimp [φ0, φ1]; rw [huk₁, Category.id_comp],
      by dsimp [φ0, φ1]; simp only [isExtMorphism_iff, extPushforward_id, huext]⟩
    have _ : IsIso m0.hom₁ := inferInstanceAs (IsIso (𝟙 A))
    have _ : IsIso m0.hom₂ := inferInstanceAs (IsIso (𝟙 B))
    exact m0.isIso_hom₃_of_isIso_hom₁_hom₂
  let y : C₀ ⟶ F := inv u ≫ e₁
  have hy23 : f' ≫ y = h' ≫ g' := by
    dsimp [y]
    rw [← Category.assoc, ← huk₁, Category.assoc, Category.assoc, IsIso.hom_inv_id_assoc, hk₁e₁]
  have hyext : S.pullback y δg = δf := by
    have hpull_e₁ : S.pullback e₁ δg = δ''₁ := by
      calc (S.pullback e₁) δg
          = (S.pullback e₁) ((S.pushforward biprod.snd) δ₂) := by rw [hδ₂_snd]
        _ = (S.pushforward biprod.snd) ((S.pullback e₁) δ₂) := extPullback_extPushforward _ _ _ _
        _ = (S.pushforward biprod.snd) ((S.pushforward biprod.inr) δ''₁) := by rw [← hpush_inr]
        _ = (S.pushforward (biprod.inr ≫ biprod.snd)) δ''₁ := (extPushforward_comp _ _ _ _).symm
        _ = δ''₁ := by rw [biprod.inr_snd, extPushforward_id]
    dsimp [y]
    rw [extPullback_comp, hpull_e₁, huext, ← extPullback_comp, IsIso.inv_hom_id, extPullback_id]
  let δ : (S.E.obj (Opposite.op F)).obj E := S.pushforward biprod.fst δ₂
  have hd₁e₁' : S.Realizes δ ⟨C₁, d₁, e₁⟩ := hd₁e₁
  have hδ_real : S.Realizes δ ⟨C₀, h ≫ f', y⟩ := by
    refine S.realizes_of_iso (T := ⟨C₁, d₁, e₁⟩) (T' := ⟨C₀, h ≫ f', y⟩)
      (Iso.refl E) (asIso u) (Iso.refl F) ?_ ?_
      (by simp only [isExtMorphism_iff, Iso.refl_hom, extPushforward_id, extPullback_id]) hd₁e₁'
    · have hd₁ : d₁ = h ≫ k₁ := by
        have h1 := congrArg (fun m ↦ biprod.inl ≫ m) hfd₁
        rw [← Category.assoc, biprod.inl_fst, Category.id_comp, ← Category.assoc, h₂_inl] at h1
        exact h1
      simp [hd₁, huk₁]
    · simp [y]
  refine ⟨y, δ, hδ_real, hy23, hδ₂_fst_g', hyext⟩

end DirectSumAndNoether
end CategoryTheory.ExtriangulatedStructure
