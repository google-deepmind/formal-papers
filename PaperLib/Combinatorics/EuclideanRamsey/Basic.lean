module

public import PaperLib.Geometry.Euclidean.Tetrahedron
public import PaperLib.Geometry.Euclidean.TwoDistance.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.ProdL2

import Mathlib.Analysis.Normed.Lp.PiLp
import Mathlib.Analysis.Normed.Lp.ProdLp

/-!
# Euclidean Ramsey Theory: Congruence Arrows, Product Spaces, and Affine Embeddings

Foundational metric-space and Hilbert-space infrastructure for Euclidean Ramsey theory built on
`Set.AreCongruent` (`PaperLib.Geometry.Euclidean.TwoDistance.Basic`),
`EuclideanGeometry.exists_affineIsometryEquiv_of_dist_eq`
(`PaperLib.Geometry.Euclidean.Tetrahedron`), and Mathlib's `L²` products `WithLp 2 (E × F)` and
`PiLp 2 E`.

## Main declarations

- `Set.EuclideanArrow`: the congruence arrow relation $S \xrightarrow{r} T$ between subsets of
  pseudometric spaces, with monotonicity, congruence invariance, isometric pushforward, nonzero
  dilation invariance, and boundary evaluations (`r = 0`, `r = 1`, `T = ∅`, singleton `T`).
- `Set.IsEuclideanRamsey`: finite Euclidean Ramsey configurations in arbitrary pseudometric spaces,
  with subset closure, congruence/isometry/arbitrary-dilation invariance, and direct proofs for
  empty, singleton, and two-point configurations.
- `Set.euclidProd`, `Set.euclidPi`: Euclidean $L^2$ Cartesian products on `WithLp 2 (E × F)` and
  `PiLp 2 E`, with membership, finiteness, and congruence-preservation APIs.
- `EuclideanSpace.prodEquivSum`, `EuclideanSpace.prodRealEquivSucc`,
  `EuclideanSpace.piFinSuccEquiv`: linear isometric coordinate identifications between `L²`
  products and `EuclideanSpace ℝ (Fin _)`.
- `EuclideanGeometry.exists_affineIsometryEquiv_extending_congruence`: extension of any congruence
  between subsets of a finite-dimensional real inner product space to a global affine isometry.
- `EuclideanGeometry.exists_orthogonal_height_embedding`: isometric coordinate embedding of any
  finite nonempty subset `B` and off-hull point `z ∉ affineSpan ℝ B` into `ℝ^{d₁}` and
  `WithLp 2 (ℝ^{d₁} × ℝ)` with positive perpendicular height `h > 0`.

## References

* Kenneth Moore, *A pyramid with a Ramsey base is Ramsey*, arXiv:2608.09649 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped RealInnerProductSpace

namespace Set

private lemma areCongruent_of_dist_eq_on {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {S : Set E} {f : E → F} (hinj : Set.InjOn f S)
    (hdist : ∀ x ∈ S, ∀ y ∈ S, dist x y = dist (f x) (f y)) :
    S.AreCongruent (f '' S) := by
  refine ⟨Equiv.Set.imageOfInjOn f S hinj, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩
  exact hdist x₁.val x₁.property x₂.val x₂.property

/-! ### 1. Congruence Arrow Relation `EuclideanArrow` -/

section Arrows

variable {E F G : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F] [PseudoMetricSpace G]

/-- `S.EuclideanArrow r T` (written $S \xrightarrow{r} T$) holds when every $r$-coloring of `S`
admits a monochromatic subset `T' ⊆ S` congruent to `T`. -/
def EuclideanArrow (S : Set E) (r : ℕ) (T : Set F) : Prop :=
  ∀ χ : S → Fin r, ∃ (c : Fin r) (T' : Set E) (hsub : T' ⊆ S),
    T.AreCongruent T' ∧ ∀ x (hx : x ∈ T'), χ ⟨x, hsub hx⟩ = c

/-- Definitional unfolding of `Set.EuclideanArrow`. -/
theorem euclideanArrow_def (S : Set E) (r : ℕ) (T : Set F) :
    S.EuclideanArrow r T =
      (∀ χ : S → Fin r, ∃ (c : Fin r) (T' : Set E) (hsub : T' ⊆ S),
        T.AreCongruent T' ∧ ∀ x (hx : x ∈ T'), χ ⟨x, hsub hx⟩ = c) := rfl

/-- Equivalence characterization of `Set.EuclideanArrow`. -/
theorem euclideanArrow_iff {S : Set E} {r : ℕ} {T : Set F} :
    S.EuclideanArrow r T ↔
      ∀ χ : S → Fin r, ∃ (c : Fin r) (T' : Set E) (hsub : T' ⊆ S),
        T.AreCongruent T' ∧ ∀ x (hx : x ∈ T'), χ ⟨x, hsub hx⟩ = c := Iff.rfl

/-- Characterization of `EuclideanArrow` on the full space `Set.univ` via ambient colorings
`E → Fin r` (valid for all `r : ℕ`, including `r = 0`). -/
theorem euclideanArrow_univ_iff {r : ℕ} {T : Set F} :
    (Set.univ : Set E).EuclideanArrow r T ↔
      ∀ χ : E → Fin r, ∃ (c : Fin r) (T' : Set E),
        T.AreCongruent T' ∧ ∀ x ∈ T', χ x = c := by
  rw [euclideanArrow_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨c, T', _, hcong, hmono⟩ := h (fun x ↦ χ x.val)
    exact ⟨c, T', hcong, fun x hx ↦ hmono x hx⟩
  · obtain ⟨c, T', hcong, hmono⟩ := h (fun x ↦ χ ⟨x, Set.mem_univ x⟩)
    exact ⟨c, T', Set.subset_univ T', hcong, fun x hx ↦ hmono x hx⟩

/-- For positive `r`, `S.EuclideanArrow r T` is equivalent to finding a monochromatic copy in every
ambient coloring `E → Fin r`. -/
theorem euclideanArrow_iff_ambient {S : Set E} {r : ℕ} (hr : 0 < r) {T : Set F} :
    S.EuclideanArrow r T ↔
      ∀ χ : E → Fin r, ∃ (c : Fin r) (T' : Set E),
        T' ⊆ S ∧ T.AreCongruent T' ∧ ∀ x ∈ T', χ x = c := by
  classical
  rw [euclideanArrow_iff]
  refine ⟨fun h χ ↦ ?_, fun h χ ↦ ?_⟩
  · obtain ⟨c, T', hsub, hcong, hmono⟩ := h (fun x ↦ χ x.val)
    exact ⟨c, T', hsub, hcong, fun x hx ↦ hmono x hx⟩
  · let c₀ : Fin r := ⟨0, hr⟩
    obtain ⟨c, T', hsub, hcong, hmono⟩ := h (fun x ↦ if hx : x ∈ S then χ ⟨x, hx⟩ else c₀)
    refine ⟨c, T', hsub, hcong, fun x hx ↦ ?_⟩
    simpa [hsub hx] using hmono x hx

/-- Upward monotonicity of `EuclideanArrow` in the host set `S`. -/
theorem EuclideanArrow.mono_left {S₁ S₂ : Set E} {r : ℕ} {T : Set F}
    (hsub : S₁ ⊆ S₂) (h : S₁.EuclideanArrow r T) : S₂.EuclideanArrow r T := by
  intro χ
  obtain ⟨c, T', hTsub, hcong, hmono⟩ := h (fun x ↦ χ ⟨x.val, hsub x.property⟩)
  exact ⟨c, T', hTsub.trans hsub, hcong, fun x hx ↦ hmono x hx⟩

/-- Downward monotonicity of `EuclideanArrow` in the target configuration `T`. -/
theorem EuclideanArrow.mono_right {S : Set E} {r : ℕ} {T₁ T₂ : Set F}
    (hsub : T₁ ⊆ T₂) (h : S.EuclideanArrow r T₂) : S.EuclideanArrow r T₁ := by
  intro χ
  obtain ⟨c, T₂', hT₂sub, ⟨e, he⟩, hmono⟩ := h χ
  let g : T₁ → E := fun x ↦ (e ⟨x.val, hsub x.property⟩ : E)
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hab)))
  let T₁' : Set E := Set.range g
  have hT₁sub : T₁' ⊆ T₂' := by
    rintro _ ⟨x, rfl⟩
    exact (e ⟨x.val, hsub x.property⟩).property
  let e₁ : T₁ ≃ T₁' := Equiv.ofInjective g hg_inj
  have hcong : T₁.AreCongruent T₁' := by
    refine ⟨e₁, fun x₁ x₂ ↦ ?_⟩
    exact he ⟨x₁.val, hsub x₁.property⟩ ⟨x₂.val, hsub x₂.property⟩
  exact ⟨c, T₁', hT₁sub.trans hT₂sub, hcong, fun x hx ↦ hmono x (hT₁sub hx)⟩

/-- Monotonicity of `EuclideanArrow` under decreasing positive color counts `r₁ ≤ r₂`. -/
theorem EuclideanArrow.of_le_colors {S : Set E} {r₁ r₂ : ℕ} {T : Set F}
    (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂) (h : S.EuclideanArrow r₂ T) : S.EuclideanArrow r₁ T := by
  intro χ
  obtain ⟨c, T', hsub, hcong, hmono⟩ := h (fun x ↦ Fin.castLE hr (χ x))
  rcases eq_empty_or_nonempty T' with rfl | ⟨x₀, hx₀⟩
  · exact ⟨⟨0, hr₁⟩, ∅, hsub, hcong, fun _ hx ↦ hx.elim⟩
  · refine ⟨χ ⟨x₀, hsub hx₀⟩, T', hsub, hcong, fun x hx ↦ ?_⟩
    apply Fin.ext
    have hx_eq := congrArg Fin.val (hmono x hx)
    have hx₀_eq := congrArg Fin.val (hmono x₀ hx₀)
    simpa using hx_eq.trans hx₀_eq.symm

/-- Transport of `EuclideanArrow` along a congruence of host sets. -/
theorem EuclideanArrow.of_areCongruent_left {S₁ : Set E} {S₂ : Set G} {r : ℕ} {T : Set F}
    (hS : S₁.AreCongruent S₂) (h : S₁.EuclideanArrow r T) : S₂.EuclideanArrow r T := by
  obtain ⟨eS, heS⟩ := hS
  intro χ
  obtain ⟨c, T', hsub, hcong, hmono⟩ := h (fun x ↦ χ (eS x))
  let g : T' → G := fun x ↦ (eS ⟨x.val, hsub x.property⟩ : G)
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (eS.injective (Subtype.ext hab)))
  let T'' : Set G := Set.range g
  have hT''sub : T'' ⊆ S₂ := by
    rintro _ ⟨x, rfl⟩
    exact (eS ⟨x.val, hsub x.property⟩).property
  let eT : T' ≃ T'' := Equiv.ofInjective g hg_inj
  have hcong' : T'.AreCongruent T'' := by
    refine ⟨eT, fun x₁ x₂ ↦ ?_⟩
    exact heS ⟨x₁.val, hsub x₁.property⟩ ⟨x₂.val, hsub x₂.property⟩
  refine ⟨c, T'', hT''sub, hcong.trans hcong', fun y hy ↦ ?_⟩
  rcases hy with ⟨x, rfl⟩
  exact hmono x.val x.property

/-- Congruence invariance of `EuclideanArrow` in the host set. -/
theorem AreCongruent.euclideanArrow_left_iff {S₁ : Set E} {S₂ : Set G} {r : ℕ} {T : Set F}
    (hS : S₁.AreCongruent S₂) : S₁.EuclideanArrow r T ↔ S₂.EuclideanArrow r T :=
  ⟨EuclideanArrow.of_areCongruent_left hS, EuclideanArrow.of_areCongruent_left hS.symm⟩

/-- Transport of `EuclideanArrow` along a congruence of target sets. -/
theorem EuclideanArrow.of_areCongruent_right {S : Set E} {r : ℕ} {T₁ : Set F} {T₂ : Set G}
    (hT : T₁.AreCongruent T₂) (h : S.EuclideanArrow r T₁) : S.EuclideanArrow r T₂ := by
  intro χ
  obtain ⟨c, T', hsub, hcong, hmono⟩ := h χ
  exact ⟨c, T', hsub, hT.symm.trans hcong, hmono⟩

/-- Congruence invariance of `EuclideanArrow` in the target set. -/
theorem AreCongruent.euclideanArrow_right_iff {S : Set E} {r : ℕ} {T₁ : Set F} {T₂ : Set G}
    (hT : T₁.AreCongruent T₂) : S.EuclideanArrow r T₁ ↔ S.EuclideanArrow r T₂ :=
  ⟨EuclideanArrow.of_areCongruent_right hT, EuclideanArrow.of_areCongruent_right hT.symm⟩

/-- Pushforward of `EuclideanArrow` along an injective isometry into a superset. -/
theorem EuclideanArrow.of_isometry_of_injective {S₁ : Set E} {S₂ : Set G} {r : ℕ} {T : Set F}
    {f : E → G} (hf : Isometry f) (hinj : Function.Injective f) (hsub : f '' S₁ ⊆ S₂)
    (h : S₁.EuclideanArrow r T) : S₂.EuclideanArrow r T :=
  (h.of_areCongruent_left (AreCongruent.of_isometry hf hinj)).mono_left hsub

/-- Pushforward of `EuclideanArrow` along an isometry from a metric space. -/
theorem EuclideanArrow.of_isometry {E' : Type*} [MetricSpace E'] {S₁ : Set E'} {S₂ : Set G}
    {r : ℕ} {T : Set F} {f : E' → G} (hf : Isometry f) (hsub : f '' S₁ ⊆ S₂)
    (h : S₁.EuclideanArrow r T) : S₂.EuclideanArrow r T :=
  h.of_isometry_of_injective hf hf.injective hsub

/-- Zero-color boundary characterization: `S.EuclideanArrow 0 T` holds iff `S` is nonempty. -/
theorem euclideanArrow_zero_colors_iff {S : Set E} {T : Set F} :
    S.EuclideanArrow 0 T ↔ S.Nonempty := by
  rw [euclideanArrow_iff]
  refine ⟨fun h ↦ ?_, fun ⟨x₀, hx₀⟩ χ ↦ Fin.elim0 (χ ⟨x₀, hx₀⟩)⟩
  by_contra hne
  rw [Set.not_nonempty_iff_eq_empty] at hne
  subst hne
  obtain ⟨c, _, _, _, _⟩ := h (fun x ↦ False.elim x.property)
  exact Fin.elim0 c

/-- One-color boundary characterization: `S.EuclideanArrow 1 T` holds iff `S` contains a
congruent copy of `T`. -/
theorem euclideanArrow_one_color_iff {S : Set E} {T : Set F} :
    S.EuclideanArrow 1 T ↔ ∃ T' ⊆ S, T.AreCongruent T' := by
  rw [euclideanArrow_iff]
  refine ⟨fun h ↦ ?_, fun ⟨T', hsub, hcong⟩ χ ↦ ⟨0, T', hsub, hcong, fun x hx ↦
    Fin.eq_zero (χ ⟨x, hsub hx⟩)⟩⟩
  obtain ⟨_, T', hsub, hcong, _⟩ := h (fun _ ↦ 0)
  exact ⟨T', hsub, hcong⟩

/-- Every set arrows the empty target for positive color counts `0 < r`. -/
theorem euclideanArrow_empty_right {S : Set E} {r : ℕ} (hr : 0 < r) :
    S.EuclideanArrow r (∅ : Set F) := fun _ ↦
  ⟨⟨0, hr⟩, ∅, Set.empty_subset S,
    ⟨Equiv.equivOfIsEmpty _ _, congruent_iff_dist_eq.mpr fun x ↦ False.elim x.property⟩,
    fun _ hx ↦ hx.elim⟩

/-- Any nonempty host set arrows any singleton `{y}` for arbitrary color counts `r : ℕ`. -/
theorem euclideanArrow_singleton_right {S : Set E} (hS : S.Nonempty) (r : ℕ) (y : F) :
    S.EuclideanArrow r ({y} : Set F) := by
  obtain ⟨x₀, hx₀⟩ := hS
  intro χ
  refine ⟨χ ⟨x₀, hx₀⟩, {x₀}, Set.singleton_subset_iff.mpr hx₀, ?_, fun x hx ↦ ?_⟩
  · let e : ({y} : Set F) ≃ ({x₀} : Set E) :=
      { toFun := fun _ ↦ ⟨x₀, rfl⟩
        invFun := fun _ ↦ ⟨y, rfl⟩
        left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by simpa using ha.symm)
        right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by simpa using ha.symm) }
    refine ⟨e, congruent_iff_dist_eq.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    simp only [Set.mem_singleton_iff] at ha hb
    subst ha hb
    simp [e]
  · simp only [Set.mem_singleton_iff] at hx
    subst hx
    rfl

end Arrows

section ArrowScaling

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Simultaneous nonzero scaling preserves `EuclideanArrow`. -/
theorem EuclideanArrow.image_smul {S : Set E} {r : ℕ} {T : Set F} {s : ℝ} (hs : s ≠ 0)
    (h : S.EuclideanArrow r T) : ((s • ·) '' S).EuclideanArrow r ((s • ·) '' T) := by
  intro χ
  let χ₀ : S → Fin r := fun x ↦ χ ⟨s • x.val, ⟨x.val, x.property, rfl⟩⟩
  obtain ⟨c, T', hsub, ⟨e, he⟩, hmono⟩ := h χ₀
  have hmem_inv : ∀ y ∈ (s • ·) '' T, s⁻¹ • y ∈ T := by
    rintro _ ⟨t, ht, rfl⟩
    simpa [inv_smul_smul₀ hs] using ht
  have hmem_inv' : ∀ z ∈ (s • ·) '' T', s⁻¹ • z ∈ T' := by
    rintro _ ⟨x, hx, rfl⟩
    simpa [inv_smul_smul₀ hs] using hx
  let he_scaled : ((s • ·) '' T : Set F) ≃ ((s • ·) '' T' : Set E) :=
    { toFun := fun y ↦ ⟨s • (e ⟨s⁻¹ • y.val, hmem_inv y.val y.property⟩).val, ⟨_,
        (e _).property, rfl⟩⟩
      invFun := fun z ↦ ⟨s • (e.symm ⟨s⁻¹ • z.val, hmem_inv' z.val z.property⟩).val, ⟨_,
          (e.symm _).property, rfl⟩⟩
      left_inv := fun ⟨_, t, ht, rfl⟩ ↦ Subtype.ext (by simp [inv_smul_smul₀ hs])
      right_inv := fun ⟨_, x, hx, rfl⟩ ↦ Subtype.ext (by simp [inv_smul_smul₀ hs]) }
  have hcong : ((s • ·) '' T).AreCongruent ((s • ·) '' T') := by
    refine ⟨he_scaled, congruent_iff_dist_eq.mpr fun y₁ y₂ ↦ ?_⟩
    have hd := he.dist_eq ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩ ⟨s⁻¹ • y₂.val, hmem_inv
        y₂.val y₂.property⟩
    have hnorm : ‖s⁻¹ • y₁.val - s⁻¹ • y₂.val‖ =
        ‖(e ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩).val -
          (e ⟨s⁻¹ • y₂.val, hmem_inv y₂.val y₂.property⟩).val‖ := by
      simpa [dist_eq_norm] using hd
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_inv] at hnorm
    change dist y₁.val y₂.val = dist (s • (e ⟨s⁻¹ • y₁.val, hmem_inv y₁.val y₁.property⟩).val)
      (s • (e ⟨s⁻¹ • y₂.val, hmem_inv y₂.val y₂.property⟩).val)
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, ← hnorm,
      ← mul_assoc, mul_inv_cancel₀ (abs_ne_zero.mpr hs), one_mul]
  refine ⟨c, (s • ·) '' T', Set.image_mono hsub, hcong, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact hmono x hx

/-- Simultaneous nonzero scaling equivalence for `EuclideanArrow`. -/
theorem euclideanArrow_image_smul_iff {S : Set E} {r : ℕ} {T : Set F} {s : ℝ} (hs : s ≠ 0) :
    ((s • ·) '' S).EuclideanArrow r ((s • ·) '' T) ↔ S.EuclideanArrow r T := by
  refine ⟨fun h ↦ ?_, EuclideanArrow.image_smul hs⟩
  have h' := h.image_smul (inv_ne_zero hs)
  have hS : (s⁻¹ • ·) '' ((s • ·) '' S) = S := by
    ext x
    simp [inv_smul_smul₀ hs]
  have hT : (s⁻¹ • ·) '' ((s • ·) '' T) = T := by
    ext y
    simp [inv_smul_smul₀ hs]
  rwa [hS, hT] at h'

end ArrowScaling

/-! ### 2. Euclidean Ramsey Sets -/

section Ramsey

section RamseyPseudoMetric

variable {E : Type*} [PseudoMetricSpace E]

/-- A subset `T : Set E` is **Euclidean Ramsey** if `T` is finite and for every `r ≥ 1`, there
exists `n : ℕ` such that every `r`-coloring of `ℝ^n` contains a monochromatic congruent copy of
`T`. -/
def IsEuclideanRamsey (T : Set E) : Prop :=
  T.Finite ∧ ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ,
    (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T

/-- Definitional unfolding of `Set.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_def (T : Set E) :
    T.IsEuclideanRamsey =
      (T.Finite ∧ ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ,
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T) := rfl

/-- Equivalence characterization of `Set.IsEuclideanRamsey`. -/
theorem isEuclideanRamsey_iff {T : Set E} :
    T.IsEuclideanRamsey ↔
      T.Finite ∧ ∀ r : ℕ, 1 ≤ r → ∃ n : ℕ,
        (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T := Iff.rfl

/-- A Euclidean Ramsey set is finite. -/
theorem IsEuclideanRamsey.finite {T : Set E} (h : T.IsEuclideanRamsey) : T.Finite := h.1

/-- Dimension extraction for a Euclidean Ramsey set at any color count `1 ≤ r`. -/
theorem IsEuclideanRamsey.exists_dim {T : Set E} (h : T.IsEuclideanRamsey) {r : ℕ}
    (hr : 1 ≤ r) :
    ∃ n : ℕ, (Set.univ : Set (EuclideanSpace ℝ (Fin n))).EuclideanArrow r T :=
  h.2 r hr

/-- Any subset of a Euclidean Ramsey set is Euclidean Ramsey. -/
theorem IsEuclideanRamsey.mono {T₁ T₂ : Set E} (hsub : T₁ ⊆ T₂) (h : T₂.IsEuclideanRamsey) :
    T₁.IsEuclideanRamsey :=
  ⟨h.1.subset hsub, fun r hr ↦ let ⟨n, hn⟩ := h.2 r hr; ⟨n, hn.mono_right hsub⟩⟩

/-- The empty configuration is Euclidean Ramsey. -/
@[simp]
theorem isEuclideanRamsey_empty : (∅ : Set E).IsEuclideanRamsey :=
  ⟨Set.finite_empty, fun _ hr ↦ ⟨0, euclideanArrow_empty_right hr⟩⟩

/-- Every singleton configuration `{x}` is Euclidean Ramsey. -/
@[simp]
theorem isEuclideanRamsey_singleton (x : E) : ({x} : Set E).IsEuclideanRamsey :=
  ⟨Set.finite_singleton x, fun r _ ↦
    ⟨0, euclideanArrow_singleton_right ⟨0, Set.mem_univ 0⟩ r x⟩⟩

end RamseyPseudoMetric

section RamseyMetric

variable {E : Type*} [MetricSpace E]

/-- Every two-point configuration `{x, y}` in a metric space is Euclidean Ramsey (by pigeonhole on
a scaled orthonormal basis of `ℝ^{r + 1}`). -/
theorem isEuclideanRamsey_pair (x y : E) : ({x, y} : Set E).IsEuclideanRamsey := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp
  refine ⟨(Set.finite_singleton y).insert x, fun r _ ↦ ?_⟩
  refine ⟨r + 1, ?_⟩
  rw [euclideanArrow_univ_iff]
  intro χ
  let d : ℝ := dist x y / Real.sqrt 2
  let p : Fin (r + 1) → EuclideanSpace ℝ (Fin (r + 1)) := fun i ↦ d • EuclideanSpace.single i 1
  have hp_card : Fintype.card (Fin (r + 1)) > Fintype.card (Fin r) := by simp
  obtain ⟨i, j, hij, hcol⟩ :=
    Fintype.exists_ne_map_eq_of_card_lt (fun k : Fin (r + 1) ↦ χ (p k)) hp_card
  have hdist : dist (p i) (p j) = dist x y := by
    have h1 : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      simp only [PiLp.sub_apply, EuclideanSpace.single, PiLp.single_apply, sub_sq]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      have hs1 : ∑ k : Fin (r + 1), (if k = i then (1 : ℝ) else 0) ^ 2 = 1 := by
        simp [apply_ite (fun t : ℝ ↦ t ^ 2)]
      have hs2 : ∑ k : Fin (r + 1), (if k = j then (1 : ℝ) else 0) ^ 2 = 1 := by
        simp [apply_ite (fun t : ℝ ↦ t ^ 2)]
      have hs12 : ∑ k : Fin (r + 1),
          2 * (if k = i then (1 : ℝ) else 0) * (if k = j then (1 : ℝ) else 0) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki; simp [hij]
        · simp [hki]
      rw [hs1, hs2, hs12]
      norm_num
    have hsqrt : ‖EuclideanSpace.single i (1 : ℝ) - EuclideanSpace.single j (1 : ℝ)‖ =
        Real.sqrt 2 := by
      rw [← Real.sqrt_sq (norm_nonneg _), h1]
    rw [dist_eq_norm, show p i - p j = d • (EuclideanSpace.single i 1 - EuclideanSpace.single j 1)
        by simp [p, smul_sub], norm_smul, Real.norm_eq_abs, hsqrt,
      abs_of_nonneg (div_nonneg dist_nonneg (Real.sqrt_nonneg 2))]
    field_simp
  let f : E → EuclideanSpace ℝ (Fin (r + 1)) := fun z ↦ if z = x then p i else p j
  have hf_dist : ∀ a ∈ ({x, y} : Set E), ∀ b ∈ ({x, y} : Set E), dist a b = dist (f a) (f b) := by
    intro a ha b hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · simp
    · simp only [Set.mem_singleton_iff] at hb
      subst hb
      simp [f, Ne.symm hxy, hdist]
    · simp only [Set.mem_singleton_iff] at ha
      subst ha
      simp [f, Ne.symm hxy, dist_comm, hdist]
    · simp only [Set.mem_singleton_iff] at ha hb
      subst ha hb
      simp
  have hf_inj : Set.InjOn f {x, y} := by
    intro a ha b hb heq
    have h0 : dist a b = 0 := by rw [hf_dist a ha b hb, heq, dist_self]
    exact dist_eq_zero.mp h0
  have hf_img : f '' ({x, y} : Set E) = {p i, p j} := by
    ext w
    simp only [Set.mem_image, Set.mem_insert_iff, Set.mem_singleton_iff, f]
    constructor
    · rintro ⟨a, rfl | rfl, rfl⟩
      · left; simp
      · right; simp [Ne.symm hxy]
    · rintro (rfl | rfl)
      · exact ⟨x, Or.inl rfl, by simp⟩
      · exact ⟨y, Or.inr rfl, by simp [Ne.symm hxy]⟩
  refine ⟨χ (p i), f '' {x, y}, areCongruent_of_dist_eq_on hf_inj hf_dist, fun z hz ↦ ?_⟩
  rw [hf_img] at hz
  rcases hz with rfl | hz
  · rfl
  · simp only [Set.mem_singleton_iff] at hz
    subst hz
    exact hcol.symm

end RamseyMetric

section RamseyScaling

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Scaling a Euclidean Ramsey set by any real factor `s : ℝ` preserves Ramseyness. -/
theorem IsEuclideanRamsey.image_smul {T : Set E} (s : ℝ) (h : T.IsEuclideanRamsey) :
    ((s • ·) '' T).IsEuclideanRamsey := by
  by_cases hs : s = 0
  · subst hs
    rcases T.eq_empty_or_nonempty with rfl | hne
    · simp
    · have himg : ((0 : ℝ) • ·) '' T = {(0 : E)} := by
        ext x
        simp only [Set.mem_image, zero_smul, Set.mem_singleton_iff]
        exact ⟨fun ⟨_, _, h'⟩ ↦ h'.symm, fun h' ↦ let ⟨t, ht⟩ := hne; ⟨t, ht, h'.symm⟩⟩
      rw [himg]
      exact isEuclideanRamsey_singleton 0
  · refine ⟨h.1.image _, fun r hr ↦ ?_⟩
    obtain ⟨n, hn⟩ := h.2 r hr
    refine ⟨n, ?_⟩
    have hS : (s • ·) '' (Set.univ : Set (EuclideanSpace ℝ (Fin n))) = Set.univ := by
      ext v
      simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
      exact ⟨s⁻¹ • v, smul_inv_smul₀ hs v⟩
    simpa [hS] using hn.image_smul hs

end RamseyScaling

section RamseyTransfer

/-- Transport of `IsEuclideanRamsey` across congruent configurations. -/
theorem IsEuclideanRamsey.of_areCongruent {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) (h : T₁.IsEuclideanRamsey) : T₂.IsEuclideanRamsey := by
  rcases hc with ⟨e, he⟩
  have hfin1 : Finite T₁ := h.1.to_subtype
  have hfin2 : Finite T₂ := Finite.of_equiv T₁ e
  refine ⟨Set.toFinite T₂, fun r hr ↦ ?_⟩
  obtain ⟨n, hn⟩ := h.2 r hr
  exact ⟨n, hn.of_areCongruent_right ⟨e, he⟩⟩

/-- Congruence invariance of `IsEuclideanRamsey`. -/
theorem AreCongruent.isEuclideanRamsey_iff {E F : Type*}
    [PseudoMetricSpace E] [PseudoMetricSpace F]
    {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) : T₁.IsEuclideanRamsey ↔ T₂.IsEuclideanRamsey :=
  ⟨IsEuclideanRamsey.of_areCongruent hc, IsEuclideanRamsey.of_areCongruent hc.symm⟩

/-- Isometric images of Euclidean Ramsey sets are Euclidean Ramsey. -/
theorem IsEuclideanRamsey.image_isometry {E F : Type*}
    [MetricSpace E] [PseudoMetricSpace F]
    {T : Set E} {f : E → F} (hf : Isometry f)
    (h : T.IsEuclideanRamsey) : (f '' T).IsEuclideanRamsey :=
  h.of_areCongruent (AreCongruent.of_isometry hf hf.injective)

end RamseyTransfer

end Ramsey

/-! ### 3. Euclidean `L²` Cartesian Products -/

section EuclidProd

/-- Euclidean `L²` Cartesian product `A ×₂ B` inside `WithLp 2 (E × F)`. -/
def euclidProd {E F : Type*} (A : Set E) (B : Set F) : Set (WithLp 2 (E × F)) :=
  (WithLp.equiv 2 (E × F)).symm '' (A ×ˢ B)

/-- Definitional unfolding of `Set.euclidProd`. -/
theorem euclidProd_def {E F : Type*} (A : Set E) (B : Set F) :
    A.euclidProd B = (WithLp.equiv 2 (E × F)).symm '' (A ×ˢ B) := rfl

/-- Membership characterization of `Set.euclidProd`. -/
@[simp, grind =]
theorem mem_euclidProd_iff {E F : Type*} {A : Set E} {B : Set F}
    {p : WithLp 2 (E × F)} :
    p ∈ A.euclidProd B ↔ (WithLp.equiv 2 (E × F) p).1 ∈ A ∧
      (WithLp.equiv 2 (E × F) p).2 ∈ B := by
  rw [euclidProd_def]
  constructor
  · rintro ⟨⟨a, b⟩, ⟨ha, hb⟩, rfl⟩
    exact ⟨ha, hb⟩
  · intro hp
    exact ⟨WithLp.equiv 2 (E × F) p, hp, (WithLp.equiv 2 (E × F)).symm_apply_apply p⟩

/-- Membership of `WithLp.toLp 2 (a, b)` in `Set.euclidProd`. -/
theorem toLp_mem_euclidProd_iff {E F : Type*} {A : Set E} {B : Set F} {a : E} {b : F} :
    WithLp.toLp 2 (a, b) ∈ A.euclidProd B ↔ a ∈ A ∧ b ∈ B := by
  simp [WithLp.equiv]

/-- Finiteness of `Set.euclidProd` for finite factors. -/
theorem euclidProd_finite {E F : Type*} {A : Set E} {B : Set F}
    (hA : A.Finite) (hB : B.Finite) : (A.euclidProd B).Finite :=
  (hA.prod hB).image _

/-- Product monotonicity of `Set.euclidProd`. -/
theorem euclidProd_mono {E F : Type*} {A₁ A₂ : Set E} {B₁ B₂ : Set F}
    (hA : A₁ ⊆ A₂) (hB : B₁ ⊆ B₂) : A₁.euclidProd B₁ ⊆ A₂.euclidProd B₂ := by
  intro p hp
  rw [mem_euclidProd_iff] at hp ⊢
  exact ⟨hA hp.1, hB hp.2⟩

/-- Congruence preservation for Euclidean `L²` products. -/
theorem AreCongruent.euclidProd {E₁ E₂ F₁ F₂ : Type*}
    [PseudoMetricSpace E₁] [PseudoMetricSpace E₂]
    [PseudoMetricSpace F₁] [PseudoMetricSpace F₂]
    {A₁ : Set E₁} {A₂ : Set E₂} {B₁ : Set F₁} {B₂ : Set F₂}
    (hA : A₁.AreCongruent A₂) (hB : B₁.AreCongruent B₂) :
    (A₁.euclidProd B₁).AreCongruent (A₂.euclidProd B₂) := by
  obtain ⟨eA, heA⟩ := hA
  obtain ⟨eB, heB⟩ := hB
  let e : (A₁.euclidProd B₁) ≃ (A₂.euclidProd B₂) :=
    { toFun := fun p ↦
        let hp := mem_euclidProd_iff.mp p.property
        ⟨WithLp.toLp 2 ((eA ⟨_, hp.1⟩).val, (eB ⟨_, hp.2⟩).val),
          toLp_mem_euclidProd_iff.mpr ⟨(eA _).property, (eB _).property⟩⟩
      invFun := fun q ↦
        let hq := mem_euclidProd_iff.mp q.property
        ⟨WithLp.toLp 2 ((eA.symm ⟨_, hq.1⟩).val, (eB.symm ⟨_, hq.2⟩).val),
          toLp_mem_euclidProd_iff.mpr ⟨(eA.symm _).property, (eB.symm _).property⟩⟩
      left_inv := fun ⟨p, hp⟩ ↦ Subtype.ext (by
        apply (WithLp.equiv 2 (E₁ × F₁)).injective
        ext <;> simp [WithLp.equiv])
      right_inv := fun ⟨q, hq⟩ ↦ Subtype.ext (by
        apply (WithLp.equiv 2 (E₂ × F₂)).injective
        ext <;> simp [WithLp.equiv]) }
  refine ⟨e, congruent_iff_dist_eq.mpr fun p₁ p₂ ↦ ?_⟩
  rw [WithLp.prod_dist_eq_add (p := 2) (by norm_num),
    WithLp.prod_dist_eq_add (p := 2) (by norm_num)]
  have h1 := mem_euclidProd_iff.mp p₁.property
  have h2 := mem_euclidProd_iff.mp p₂.property
  have hdA := heA.dist_eq ⟨_, h1.1⟩ ⟨_, h2.1⟩
  have hdB := heB.dist_eq ⟨_, h1.2⟩ ⟨_, h2.2⟩
  have hp1f : p₁.val.fst = (WithLp.equiv 2 (E₁ × F₁) p₁.val).1 := rfl
  have hp2f : p₂.val.fst = (WithLp.equiv 2 (E₁ × F₁) p₂.val).1 := rfl
  have hp1s : p₁.val.snd = (WithLp.equiv 2 (E₁ × F₁) p₁.val).2 := rfl
  have hp2s : p₂.val.snd = (WithLp.equiv 2 (E₁ × F₁) p₂.val).2 := rfl
  have hf1 : (e p₁).val.fst = (eA ⟨(WithLp.equiv 2 (E₁ × F₁) p₁.val).1, h1.1⟩).val := rfl
  have hf2 : (e p₂).val.fst = (eA ⟨(WithLp.equiv 2 (E₁ × F₁) p₂.val).1, h2.1⟩).val := rfl
  have hs1 : (e p₁).val.snd = (eB ⟨(WithLp.equiv 2 (E₁ × F₁) p₁.val).2, h1.2⟩).val := rfl
  have hs2 : (e p₂).val.snd = (eB ⟨(WithLp.equiv 2 (E₁ × F₁) p₂.val).2, h2.2⟩).val := rfl
  have h2r : (2 : ENNReal).toReal = (2 : ℝ) := by norm_num
  rw [h2r, hp1f, hp2f, hp1s, hp2s, hf1, hf2, hs1, hs2, hdA, hdB]

/-- Euclidean `L²` indexed Cartesian product inside `PiLp 2 E`. -/
def euclidPi {ι : Type*} {E : ι → Type*} (S : ∀ i : ι, Set (E i)) : Set (PiLp 2 E) :=
  (WithLp.equiv 2 (∀ i : ι, E i)).symm '' Set.univ.pi S

/-- Definitional unfolding of `Set.euclidPi`. -/
theorem euclidPi_def {ι : Type*} {E : ι → Type*} (S : ∀ i : ι, Set (E i)) :
    euclidPi S = (WithLp.equiv 2 (∀ i : ι, E i)).symm '' Set.univ.pi S := rfl

/-- Membership characterization of `Set.euclidPi`. -/
@[simp, grind =]
theorem mem_euclidPi_iff {ι : Type*} {E : ι → Type*} {S : ∀ i : ι, Set (E i)}
    {x : PiLp 2 E} :
    x ∈ euclidPi S ↔ ∀ i : ι, x i ∈ S i := by
  rw [euclidPi_def]
  constructor
  · rintro ⟨f, hf, rfl⟩ i
    exact hf i (Set.mem_univ i)
  · intro hx
    exact ⟨WithLp.equiv 2 (∀ i : ι, E i) x, fun i _ ↦ hx i,
      (WithLp.equiv 2 (∀ i : ι, E i)).symm_apply_apply x⟩

/-- Finiteness of `Set.euclidPi` over a finite index type. -/
theorem euclidPi_finite {ι : Type*} [Finite ι] {E : ι → Type*} {S : ∀ i : ι, Set (E i)}
    (hS : ∀ i, (S i).Finite) : (euclidPi S).Finite := by
  have hpi : (Set.univ.pi S).Finite := by
    have heq : Set.univ.pi S = {f : ∀ i : ι, E i | ∀ i : ι, f i ∈ S i} := by
      ext f
      simp
    rw [heq]
    exact Set.Finite.pi' hS
  exact hpi.image _

/-- Congruence preservation for indexed Euclidean `L²` products. -/
theorem AreCongruent.euclidPi {ι : Type*} [Fintype ι] {E F : ι → Type*}
    [∀ i, PseudoMetricSpace (E i)] [∀ i, PseudoMetricSpace (F i)]
    {S : ∀ i : ι, Set (E i)} {T : ∀ i : ι, Set (F i)}
    (h : ∀ i, (S i).AreCongruent (T i)) :
    (_root_.Set.euclidPi S).AreCongruent (_root_.Set.euclidPi T) := by
  classical
  let e_i : ∀ i, S i ≃ T i := fun i ↦ (h i).choose
  have he_i : ∀ i, Congruent (fun x : S i ↦ (x : E i)) (fun x : S i ↦ ((e_i i x : T i) : F i)) :=
    fun i ↦ (h i).choose_spec
  let e : _root_.Set.euclidPi S ≃ _root_.Set.euclidPi T :=
    { toFun := fun x ↦
        ⟨WithLp.toLp 2 (fun i ↦ (e_i i ⟨x.val i, (mem_euclidPi_iff.mp x.property) i⟩).val),
          mem_euclidPi_iff.mpr fun i ↦ (e_i i _).property⟩
      invFun := fun y ↦
        ⟨WithLp.toLp 2 (fun i ↦ ((e_i i).symm ⟨y.val i, (mem_euclidPi_iff.mp y.property) i⟩).val),
          mem_euclidPi_iff.mpr fun i ↦ ((e_i i).symm _).property⟩
      left_inv := fun ⟨x, hx⟩ ↦ Subtype.ext (PiLp.ext fun i ↦ by simp)
      right_inv := fun ⟨y, hy⟩ ↦ Subtype.ext (PiLp.ext fun i ↦ by simp) }
  refine ⟨e, congruent_iff_dist_eq.mpr fun x₁ x₂ ↦ ?_⟩
  rw [PiLp.dist_eq_sum (p := 2) (by norm_num), PiLp.dist_eq_sum (p := 2) (by norm_num)]
  congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hd := (he_i i).dist_eq ⟨x₁.val i, (mem_euclidPi_iff.mp x₁.property) i⟩
    ⟨x₂.val i, (mem_euclidPi_iff.mp x₂.property) i⟩
  simpa [e] using congrArg (fun r : ℝ ↦ r ^ (2 : ℝ)) hd

end EuclidProd

end Set

/-! ### 4. Coordinate Euclidean `L²` Identifications and Affine Isometry Extensions -/

namespace EuclideanSpace

/-- Canonical linear isometric identification between `WithLp 2 (ℝ^m × ℝ^n)` and `ℝ^{m + n}`. -/
def prodEquivSum (m n : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n)) ≃ₗᵢ[ℝ]
      EuclideanSpace ℝ (Fin (m + n)) where
  toFun p := WithLp.toLp 2 (Fin.addCases (fun i ↦ p.fst i) (fun j ↦ p.snd j))
  invFun z := WithLp.toLp 2
    (WithLp.toLp 2 (fun i ↦ z (Fin.castAdd n i)),
     WithLp.toLp 2 (fun j ↦ z (Fin.natAdd m j)))
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext i
    · simp only [WithLp.equiv_apply, WithLp.ofLp_toLp, WithLp.fst]
      exact Fin.addCases_left i
    · simp only [WithLp.equiv_apply, WithLp.ofLp_toLp, WithLp.snd]
      exact Fin.addCases_right i
  right_inv z := by
    apply PiLp.ext
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k
    · change Fin.addCases (fun i ↦ z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd m j))
        (Fin.castAdd n i) = z (Fin.castAdd n i)
      exact Fin.addCases_left i
    · change Fin.addCases (fun i ↦ z (Fin.castAdd n i)) (fun j ↦ z (Fin.natAdd m j))
        (Fin.natAdd m j) = z (Fin.natAdd m j)
      exact Fin.addCases_right j
  map_add' p q := by
    apply PiLp.ext
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  map_smul' c p := by
    apply PiLp.ext
    intro k
    refine Fin.addCases (fun i ↦ ?_) (fun j ↦ ?_) k <;> simp
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_add]
    simp

/-- Evaluation of `EuclideanSpace.prodEquivSum` on left block indices. -/
@[simp]
theorem prodEquivSum_apply_castAdd {m n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (i : Fin m) :
    prodEquivSum m n p (Fin.castAdd n i) = p.fst i := by
  simp [prodEquivSum]

/-- Evaluation of `EuclideanSpace.prodEquivSum` on right block indices. -/
@[simp]
theorem prodEquivSum_apply_natAdd {m n : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin m) × EuclideanSpace ℝ (Fin n))) (j : Fin n) :
    prodEquivSum m n p (Fin.natAdd m j) = p.snd j := by
  simp [prodEquivSum]

/-- Canonical linear isometric identification between `WithLp 2 (ℝ^d × ℝ)` and `ℝ^{d + 1}`. -/
def prodRealEquivSucc (d : ℕ) :
    WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin (d + 1)) where
  toFun p := WithLp.toLp 2 (Fin.snoc (α := fun _ ↦ ℝ) (fun i ↦ p.fst i) p.snd)
  invFun z := WithLp.toLp 2 (WithLp.toLp 2 (fun i : Fin d ↦ z i.castSucc), z (Fin.last d))
  left_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext1
    · apply PiLp.ext
      intro i
      simp [WithLp.equiv]
    · simp [WithLp.equiv]
  right_inv z := by
    apply PiLp.ext
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp
  map_add' p q := by
    apply PiLp.ext
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.snoc]
  map_smul' c p := by
    apply PiLp.ext
    intro k
    refine Fin.lastCases ?_ (fun i ↦ ?_) k <;> simp [Fin.snoc]
  norm_map' p := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      WithLp.prod_norm_sq_eq_of_L2, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_castSucc,
      Real.norm_eq_abs, sq_abs]
    simp

/-- Evaluation of `EuclideanSpace.prodRealEquivSucc` on `Fin.castSucc i`. -/
@[simp]
theorem prodRealEquivSucc_apply_castSucc {d : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) (i : Fin d) :
    prodRealEquivSucc d p i.castSucc = p.fst i := by
  simp [prodRealEquivSucc]

/-- Evaluation of `EuclideanSpace.prodRealEquivSucc` at `Fin.last d`. -/
@[simp]
theorem prodRealEquivSucc_apply_last {d : ℕ}
    (p : WithLp 2 (EuclideanSpace ℝ (Fin d) × ℝ)) :
    prodRealEquivSucc d p (Fin.last d) = p.snd := by
  simp [prodRealEquivSucc]

/-- Splitting `PiLp 2 (Fin (m + 1) → E _)` into `WithLp 2 (E 0 × PiLp 2 (Fin m → E _.succ))`. -/
def piFinSuccEquiv {m : ℕ} (E : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] :
    PiLp 2 E ≃ₗᵢ[ℝ] WithLp 2 (E 0 × PiLp 2 (fun j : Fin m ↦ E j.succ)) where
  toFun x := WithLp.toLp 2 (x 0, WithLp.toLp 2 (fun j ↦ x j.succ))
  invFun p := WithLp.toLp 2 (Fin.cons p.fst (fun j ↦ p.snd j))
  left_inv x := by
    apply PiLp.ext
    intro i
    refine Fin.cases ?_ (fun j ↦ ?_) i <;> simp [WithLp.fst, WithLp.snd]
  right_inv p := by
    apply (WithLp.equiv 2 _).injective
    ext1
    · simp only [WithLp.equiv_apply, Fin.cons_zero]
      rfl
    · simp only [WithLp.equiv_apply]
      apply PiLp.ext
      intro j
      simp only [Fin.cons_succ]
      rfl
  map_add' x y := by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [WithLp.equiv]
  map_smul' c x := by
    apply (WithLp.equiv 2 _).injective
    ext <;> simp [WithLp.equiv]
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2,
      PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_succ]
    simp

/-- First projection of `EuclideanSpace.piFinSuccEquiv`. -/
@[simp]
theorem piFinSuccEquiv_apply_fst {m : ℕ} (E : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)] (x : PiLp 2 E) :
    (piFinSuccEquiv E x).fst = x 0 := rfl

/-- Tail projection of `EuclideanSpace.piFinSuccEquiv`. -/
@[simp]
theorem piFinSuccEquiv_apply_snd {m : ℕ} (E : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (x : PiLp 2 E) (j : Fin m) :
    (piFinSuccEquiv E x).snd j = x j.succ := rfl

/-- Zero-coordinate evaluation of `(EuclideanSpace.piFinSuccEquiv E).symm`. -/
@[simp]
theorem piFinSuccEquiv_symm_apply_zero {m : ℕ} (E : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (p : WithLp 2 (E 0 × PiLp 2 (fun j : Fin m ↦ E j.succ))) :
    (piFinSuccEquiv E).symm p 0 = p.fst := rfl

/-- Successor-coordinate evaluation of `(EuclideanSpace.piFinSuccEquiv E).symm`. -/
@[simp]
theorem piFinSuccEquiv_symm_apply_succ {m : ℕ} (E : Fin (m + 1) → Type*)
    [∀ i, NormedAddCommGroup (E i)] [∀ i, InnerProductSpace ℝ (E i)]
    (p : WithLp 2 (E 0 × PiLp 2 (fun j : Fin m ↦ E j.succ))) (j : Fin m) :
    (piFinSuccEquiv E).symm p j.succ = p.snd j := rfl

end EuclideanSpace

namespace EuclideanGeometry

/-- **Global congruence extension**: in a finite-dimensional real inner product space `E`, any
congruence `e : S ≃ S'` between subsets `S, S' : Set E` extends to a global affine isometry
equivalence `f : E ≃ᵃⁱ[ℝ] E`. -/
theorem exists_affineIsometryEquiv_extending_congruence {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {S S' : Set E} (e : S ≃ S')
    (he : Congruent (fun x : S ↦ (x : E)) (fun x : S ↦ (e x : E))) :
    ∃ f : E ≃ᵃⁱ[ℝ] E, ∀ x (hx : x ∈ S), f x = (e ⟨x, hx⟩ : E) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · exact ⟨AffineIsometryEquiv.refl ℝ E, fun _ hx ↦ hx.elim⟩
  · have hneS : Nonempty S := hne.to_subtype
    obtain ⟨f, hf⟩ := exists_affineIsometryEquiv_of_dist_eq
      (fun x : S ↦ (x : E)) (fun x : S ↦ (e x : E)) (fun x y ↦ he.dist_eq x y)
    exact ⟨f, fun x hx ↦ hf ⟨x, hx⟩⟩

/-- Every finite nonempty configuration `B : Set E` in an arbitrary real inner product space `E`
together with an off-hull point `z ∉ affineSpan ℝ B` is congruent to `B₁ ⊆ ℝ^{d₁}` and
`{(b', 0) : b' ∈ B₁} ∪ {(u, h)} ⊆ WithLp 2 (ℝ^{d₁} × ℝ)` with `0 < h`. -/
theorem exists_orthogonal_height_embedding {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} (hB_fin : B.Finite) (hB_ne : B.Nonempty)
    {z : E} (hz : z ∉ affineSpan ℝ B) :
    ∃ (d₁ : ℕ) (B₁ : Set (EuclideanSpace ℝ (Fin d₁))) (u : EuclideanSpace ℝ (Fin d₁)) (h : ℝ),
      0 < h ∧ B₁.Finite ∧ B.AreCongruent B₁ ∧
        (insert z B).AreCongruent
          (insert (WithLp.toLp 2 (u, h))
            ((fun b' : EuclideanSpace ℝ (Fin d₁) ↦ WithLp.toLp 2 (b', (0 : ℝ))) '' B₁)) := by
  classical
  obtain ⟨b₀, hb₀⟩ := hB_ne
  let V : Submodule ℝ E := vectorSpan ℝ B
  have hV_fd : FiniteDimensional ℝ V := finite_vectorSpan_of_finite ℝ hB_fin
  let d₁ : ℕ := Module.finrank ℝ V
  let b : OrthonormalBasis (Fin d₁) ℝ V := stdOrthonormalBasis ℝ V
  let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d₁) := b.repr
  let u₀ : V := ⟨V.starProjection (z - b₀), Submodule.starProjection_apply_mem V (z - b₀)⟩
  let w : E := (z - b₀) - (u₀ : E)
  have hz_not_V : z - b₀ ∉ V := by
    intro hmem
    have hmem' : (z - b₀) +ᵥ b₀ ∈ affineSpan ℝ B :=
      AffineSubspace.vadd_mem_of_mem_direction (by rwa [direction_affineSpan])
        (subset_affineSpan ℝ B hb₀)
    apply hz
    simpa [vadd_eq_add, sub_add_cancel] using hmem'
  have hw_ne : w ≠ 0 := by
    intro hw0
    have heq : z - b₀ = (u₀ : E) := sub_eq_zero.mp hw0
    exact hz_not_V (heq ▸ u₀.property)
  let h : ℝ := ‖w‖
  have hh_pos : 0 < h := norm_pos_iff.mpr hw_ne
  have hmem_V : ∀ x ∈ B, x - b₀ ∈ V := fun x hx ↦ by
    change x -ᵥ b₀ ∈ vectorSpan ℝ B
    rw [← direction_affineSpan ℝ B]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hx) (subset_affineSpan ℝ B hb₀)
  let embedB : E → EuclideanSpace ℝ (Fin d₁) := fun x ↦
    if hx : x ∈ B then Φ ⟨x - b₀, hmem_V x hx⟩ else 0
  have hembedB_eq : ∀ x (hx : x ∈ B), embedB x = Φ ⟨x - b₀, hmem_V x hx⟩ := fun x hx ↦ by
    simp [embedB, hx]
  let B₁ : Set (EuclideanSpace ℝ (Fin d₁)) := embedB '' B
  let u : EuclideanSpace ℝ (Fin d₁) := Φ u₀
  let lift : EuclideanSpace ℝ (Fin d₁) → WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ) :=
    fun b' ↦ WithLp.toLp 2 (b', (0 : ℝ))
  let apex : WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ) := WithLp.toLp 2 (u, h)
  let X₁ : Set (WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ)) := insert apex (lift '' B₁)
  have hB_dist : ∀ x ∈ B, ∀ y ∈ B, dist x y = dist (embedB x) (embedB y) := by
    intro x hx y hy
    rw [hembedB_eq x hx, hembedB_eq y hy, dist_eq_norm, dist_eq_norm, ← Φ.map_sub, Φ.norm_map]
    rw [show ‖(⟨x - b₀, hmem_V x hx⟩ : V) - ⟨y - b₀, hmem_V y hy⟩‖ =
        ‖(((⟨x - b₀, hmem_V x hx⟩ : V) - ⟨y - b₀, hmem_V y hy⟩ : V) : E)‖ from rfl,
      Submodule.coe_sub, sub_sub_sub_cancel_right]
  have hz_dist : ∀ x ∈ B, dist x z = dist (lift (embedB x)) apex := by
    intro x hx
    have horth : ⟪(x - b₀) - (u₀ : E), w⟫ = 0 := by
      have hsubV : (x - b₀) - (u₀ : E) ∈ V := V.sub_mem (hmem_V x hx) u₀.property
      rw [real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero (z - b₀) _ hsubV
    have hsq1 : dist x z ^ 2 = ‖(x - b₀) - (u₀ : E)‖ ^ 2 + h ^ 2 := by
      rw [dist_eq_norm, show x - z = ((x - b₀) - (u₀ : E)) - w by simp [w],
        norm_sub_sq_real, horth]
      ring
    have hsq2 : dist (lift (embedB x)) apex ^ 2 = ‖embedB x - u‖ ^ 2 + h ^ 2 := by
      rw [dist_eq_norm, WithLp.prod_norm_sq_eq_of_L2]
      simp [lift, apex, Real.norm_eq_abs, sq_abs]
    have hnorm_eq : ‖embedB x - u‖ = ‖(x - b₀) - (u₀ : E)‖ := by
      rw [hembedB_eq x hx]
      simp only [u, ← Φ.map_sub, Φ.norm_map]
      rfl
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, hsq1, hsq2, hnorm_eq]
  have hz_not_B : z ∉ B := fun hzB ↦ hz (subset_affineSpan ℝ B hzB)
  let ψ : E → WithLp 2 (EuclideanSpace ℝ (Fin d₁) × ℝ) := fun x ↦
    if x = z then apex else lift (embedB x)
  have hψ_dist : ∀ x ∈ insert z B, ∀ y ∈ insert z B, dist x y = dist (ψ x) (ψ y) := by
    intro x hx y hy
    rcases hx with hxz | hxB <;> rcases hy with hyz | hyB
    · rw [hxz, hyz, dist_self, dist_self]
    · rw [hxz]
      have hne : y ≠ z := ne_of_mem_of_not_mem hyB hz_not_B
      simpa [ψ, hne] using by rw [dist_comm, hz_dist y hyB, dist_comm]
    · rw [hyz]
      have hne : x ≠ z := ne_of_mem_of_not_mem hxB hz_not_B
      simpa [ψ, hne] using hz_dist x hxB
    · have hnex : x ≠ z := ne_of_mem_of_not_mem hxB hz_not_B
      have hney : y ≠ z := ne_of_mem_of_not_mem hyB hz_not_B
      simp only [ψ, hnex, hney, ↓reduceIte]
      rw [hB_dist x hxB y hyB, dist_eq_norm, dist_eq_norm,
        ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), WithLp.prod_norm_sq_eq_of_L2]
      simp [lift]
  have hembedB_inj : Set.InjOn embedB B := by
    intro x hx y hy heq
    have h0 : dist x y = 0 := by rw [hB_dist x hx y hy, heq, dist_self]
    exact dist_eq_zero.mp h0
  have hψ_inj : Set.InjOn ψ (insert z B) := by
    intro x hx y hy heq
    have h0 : dist x y = 0 := by rw [hψ_dist x hx y hy, heq, dist_self]
    exact dist_eq_zero.mp h0
  have hψ_img : ψ '' insert z B = X₁ := by
    ext p
    simp only [Set.mem_image, Set.mem_insert_iff, X₁, B₁]
    constructor
    · rintro ⟨x, rfl | hxB, rfl⟩
      · left; simp [ψ]
      · right; exact ⟨embedB x, ⟨x, hxB, rfl⟩,
          by simp [ψ, ne_of_mem_of_not_mem hxB hz_not_B]⟩
    · rintro (rfl | ⟨_, ⟨x, hxB, rfl⟩, rfl⟩)
      · exact ⟨z, Or.inl rfl, by simp [ψ]⟩
      · exact ⟨x, Or.inr hxB,
          by simp [ψ, ne_of_mem_of_not_mem hxB hz_not_B]⟩
  refine ⟨d₁, B₁, u, h, hh_pos, hB_fin.image _,
    Set.areCongruent_of_dist_eq_on hembedB_inj hB_dist, ?_⟩
  change (insert z B).AreCongruent X₁
  rw [← hψ_img]
  exact Set.areCongruent_of_dist_eq_on hψ_inj hψ_dist

end EuclideanGeometry
