module

public import PaperLib.Combinatorics.EuclideanRamsey.Simplex

/-!
# Spherical, Transitive, and Subtransitive Configurations and Classification Conjectures

Euclidean Ramsey theory foundations for spherical configurations (`Set.IsSpherical`, imported from
`PaperLib.Geometry.Euclidean.TwoDistance.Basic`), finite metric transitivity
(`Set.IsMetricallyTransitive`), subtransitivity (`Set.IsSubtransitive`), the two competing open
classification conjectures (`Set.SphericalRamseyConjecture` and
`Set.SubtransitiveRamseyConjecture`), centroid circumspheres, off-hull spherical extensions, and
positive and negative benchmark witnesses.

## Main declarations

- `Set.IsMetricallyTransitive`: metric symmetry transitivity of a subset `T` of a pseudometric
  space, proved equivalent in finite-dimensional Euclidean spaces to transitive action by global
  affine isometries.
- `Set.IsSubtransitive`: congruence to a subset of a finite metrically transitive subset of some
  `EuclideanSpace ℝ (Fin n)`.
- `Set.IsMetricallyTransitive.isSpherical_of_finite`, `Set.IsSubtransitive.isSpherical`: every
  finite metrically transitive set (via its centroid) and every subtransitive set in a real inner
  product space is spherical.
- `Set.IsSpherical.insert_of_not_mem_affineSpan`: adding an off-hull point to any finite spherical
  subset of a real inner product space yields a spherical set.
- `Set.SphericalRamseyConjecture`, `Set.SubtransitiveRamseyConjecture`: canonical open
  classification conjectures equating finite Euclidean Ramsey configurations with spherical (resp.
  subtransitive) configurations, together with conditional consequences and positive/negative
  witnesses.

## References

* Kenneth Moore, *A pyramid with a Ramsey base is Ramsey*, arXiv:2608.09649 (2026) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise RealInnerProductSpace

namespace Set

/-! ### 1. Finite Euclidean Coordinate Embeddings and Congruence Sphericity -/

section CongruenceSpherical

private lemma exists_isometric_coord_of_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S : Set E} (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    ∃ (d : ℕ) (S₁ : Set (EuclideanSpace ℝ (Fin d))) (b₀ : E)
      (Φ : vectorSpan ℝ S ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)),
      b₀ ∈ S ∧ (∀ x ∈ S, x - b₀ ∈ vectorSpan ℝ S) ∧
        S₁ = Φ '' {v : vectorSpan ℝ S | b₀ + (v : E) ∈ S} ∧
        S.AreCongruent S₁ := by
  classical
  obtain ⟨b₀, hb₀⟩ := hS_ne
  let V : Submodule ℝ E := vectorSpan ℝ S
  have hspan_fin : ((S -ᵥ S) : Set E).Finite := hS_fin.vsub hS_fin
  have hV_fd : FiniteDimensional ℝ V := by
    rw [show V = Submodule.span ℝ (S -ᵥ S) from vectorSpan_def ℝ S]
    exact FiniteDimensional.span_of_finite ℝ hspan_fin
  let d : ℕ := Module.finrank ℝ V
  let Φ : V ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) := (stdOrthonormalBasis ℝ V).repr
  have hmem_V : ∀ x ∈ S, x - b₀ ∈ V := fun x hx ↦ by
    change x -ᵥ b₀ ∈ vectorSpan ℝ S
    rw [← direction_affineSpan ℝ S]
    exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ S hx) (subset_affineSpan ℝ S hb₀)
  let emb : S → EuclideanSpace ℝ (Fin d) := fun x ↦ Φ ⟨x.val - b₀, hmem_V x.val x.property⟩
  have hemb_dist : ∀ x y : S, dist x.val y.val = dist (emb x) (emb y) := by
    intro x y
    rw [dist_eq_norm, dist_eq_norm, ← Φ.map_sub, Φ.norm_map]
    change ‖x.val - y.val‖ = ‖(((⟨x.val - b₀, hmem_V x.val x.property⟩ : V) -
      ⟨y.val - b₀, hmem_V y.val y.property⟩ : V) : E)‖
    rw [Submodule.coe_sub, sub_sub_sub_cancel_right]
  have hemb_inj : Function.Injective emb := by
    intro x y hxy
    have h0 : dist x.val y.val = 0 := by rw [hemb_dist x y, hxy, dist_self]
    exact Subtype.ext (dist_eq_zero.mp h0)
  let S₁ : Set (EuclideanSpace ℝ (Fin d)) := Set.range emb
  have hS₁_eq : S₁ = Φ '' {v : V | b₀ + (v : E) ∈ S} := by
    ext z
    simp only [S₁, Set.mem_range, Set.mem_image, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨⟨x, hx⟩, rfl⟩
      refine ⟨⟨x - b₀, hmem_V x hx⟩, ?_, rfl⟩
      simpa [add_sub_cancel] using hx
    · rintro ⟨v, hv, rfl⟩
      refine ⟨⟨b₀ + (v : E), hv⟩, ?_⟩
      apply congrArg Φ
      ext
      simp
  refine ⟨d, S₁, b₀, Φ, hb₀, hmem_V, hS₁_eq, Equiv.ofInjective emb hemb_inj,
    congruent_iff_dist_eq.mpr fun x y ↦ hemb_dist x y⟩

/-- Downward subset closure of `Set.IsSpherical`. -/
theorem IsSpherical.mono {E : Type*} [NormedAddCommGroup E]
    {X₁ X₂ : Set E} (hsub : X₁ ⊆ X₂) (h : X₂.IsSpherical) : X₁.IsSpherical :=
  let ⟨c, t, hsph⟩ := h; ⟨c, t, fun x hx ↦ hsph x (hsub hx)⟩

/-- The empty set is spherical. -/
@[simp]
theorem isSpherical_empty {E : Type*} [NormedAddCommGroup E] : (∅ : Set E).IsSpherical :=
  ⟨0, 0, isSphericalOn_empty 0 0⟩

/-- Every singleton set `{x}` is spherical. -/
@[simp]
theorem isSpherical_singleton {E : Type*} [NormedAddCommGroup E] (x : E) :
    ({x} : Set E).IsSpherical :=
  ⟨x, 0, fun y hy ↦ by simp only [Set.mem_singleton_iff] at hy; subst hy; simp⟩

/-- Every two-point set `{x, y}` in a real inner product space is spherical (centered at its
midpoint). -/
theorem isSpherical_pair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (x y : E) :
    ({x, y} : Set E).IsSpherical := by
  let c : E := (1 / 2 : ℝ) • (x + y)
  refine ⟨c, ‖(1 / 2 : ℝ) • (x - y)‖ ^ 2, fun z hz ↦ ?_⟩
  rcases hz with hzx | hzy
  · rw [hzx, show x - c = (1 / 2 : ℝ) • (x - y) by dsimp [c]; module]
  · simp only [Set.mem_singleton_iff] at hzy
    rw [hzy, show y - c = -((1 / 2 : ℝ) • (x - y)) by dsimp [c]; module, norm_neg]

/-- In any real inner product space, sphericity is invariant under congruence on finite sets. -/
theorem AreCongruent.isSpherical {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {Y : Set F} (hX_fin : X.Finite) (hXY : X.AreCongruent Y) (hY : Y.IsSpherical) :
    X.IsSpherical := by
  classical
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · exact isSpherical_empty
  · obtain ⟨e, he⟩ := hXY
    have : Finite X := hX_fin.to_subtype
    have : Finite Y := Finite.of_equiv X e
    have hY_fin : Y.Finite := Set.toFinite Y
    have hY_ne : Y.Nonempty := by
      obtain ⟨x, hx⟩ := hX_ne
      exact ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩
    obtain ⟨d₁, X₁, b₀, Φ₁, _, hmemX, hX₁_eq, hX_cong⟩ :=
      exists_isometric_coord_of_finite hX_fin hX_ne
    obtain ⟨d₂, Y₁, y₀, Φ₂, _, _, hY₁_eq, hY_cong⟩ :=
      exists_isometric_coord_of_finite hY_fin hY_ne
    obtain ⟨cY, tY, hcY_sph⟩ := hY
    let V₂ : Submodule ℝ F := vectorSpan ℝ Y
    have hspan_fin₂ : ((Y -ᵥ Y) : Set F).Finite := hY_fin.vsub hY_fin
    have hV₂_fd : FiniteDimensional ℝ V₂ := by
      rw [show V₂ = Submodule.span ℝ (Y -ᵥ Y) from vectorSpan_def ℝ Y]
      exact FiniteDimensional.span_of_finite ℝ hspan_fin₂
    let pV₂ : V₂ := ⟨V₂.starProjection (cY - y₀), Submodule.starProjection_apply_mem V₂ (cY - y₀)⟩
    let cY₁ : EuclideanSpace ℝ (Fin d₂) := Φ₂ pV₂
    let tY₁ : ℝ := tY - ‖(cY - y₀) - (pV₂ : F)‖ ^ 2
    have hY₁_sph : Y₁.IsSphericalOn cY₁ tY₁ := by
      rw [hY₁_eq]
      rintro _ ⟨v, hv, rfl⟩
      have horth : ⟪(v : F) - (pV₂ : F), (cY - y₀) - (pV₂ : F)⟫ = 0 := by
        rw [real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero (cY - y₀) ((v : F) - (pV₂ : F))
          (V₂.sub_mem v.property pV₂.property)
      have hsq := norm_sub_sq_real ((v : F) - (pV₂ : F)) ((cY - y₀) - (pV₂ : F))
      have hsub : ((v : F) - (pV₂ : F)) - ((cY - y₀) - (pV₂ : F)) = (y₀ + (v : F)) - cY := by
        abel
      rw [hsub, hcY_sph (y₀ + (v : F)) hv, horth] at hsq
      have hnorm : ‖Φ₂ v - cY₁‖ ^ 2 = ‖(v : F) - (pV₂ : F)‖ ^ 2 := by
        rw [show cY₁ = Φ₂ pV₂ from rfl, ← Φ₂.map_sub, Φ₂.norm_map]
        rfl
      rw [hnorm]
      linarith
    let E₁ := EuclideanSpace ℝ (Fin d₁)
    let E₂ := EuclideanSpace ℝ (Fin d₂)
    let Emb₁ : E₁ → WithLp 2 (E₁ × E₂) := fun x ↦ WithLp.toLp 2 (x, 0)
    let Emb₂ : E₂ → WithLp 2 (E₁ × E₂) := fun y ↦ WithLp.toLp 2 (0, y)
    have hEmb₁_iso : Isometry Emb₁ := Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Emb₁]
    have hEmb₂_iso : Isometry Emb₂ := Isometry.of_dist_eq fun a b ↦ by
      rw [dist_eq_norm, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _),
        WithLp.prod_norm_sq_eq_of_L2]
      simp [Emb₂]
    have hXY_c : X.AreCongruent Y := ⟨e, he⟩
    have hcong_amb : (Emb₁ '' X₁).AreCongruent (Emb₂ '' Y₁) :=
      ((AreCongruent.of_isometry hEmb₁_iso hEmb₁_iso.injective).symm.trans
        (hX_cong.symm.trans (hXY_c.trans hY_cong))).trans
          (AreCongruent.of_isometry hEmb₂_iso hEmb₂_iso.injective)
    obtain ⟨eA, heA⟩ := hcong_amb
    obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_extending_congruence eA heA
    let cAmb : WithLp 2 (E₁ × E₂) := f.symm (WithLp.toLp 2 (0, cY₁))
    let cX₁ : E₁ := cAmb.fst
    let tX : ℝ := tY₁ - ‖cAmb.snd‖ ^ 2
    have hX₁_sph : X₁.IsSphericalOn cX₁ tX := by
      intro x₁ hx₁
      let p₁ : WithLp 2 (E₁ × E₂) := Emb₁ x₁
      have hp₁ : p₁ ∈ Emb₁ '' X₁ := ⟨x₁, hx₁, rfl⟩
      have hfp₁ : f p₁ ∈ Emb₂ '' Y₁ := by
        rw [hf p₁ hp₁]
        exact (eA ⟨p₁, hp₁⟩).property
      rcases hfp₁ with ⟨y₁, hy₁, hy₁_eq⟩
      have hdist_eq : dist p₁ cAmb = dist (f p₁) (WithLp.toLp 2 (0, cY₁)) := by
        calc dist p₁ cAmb = dist (f p₁) (f cAmb) := (f.isometry.dist_eq p₁ cAmb).symm
          _ = dist (f p₁) (WithLp.toLp 2 (0, cY₁)) := by simp [cAmb]
      have hsq_r : ‖p₁ - cAmb‖ ^ 2 = tY₁ := by
        rw [← dist_eq_norm, hdist_eq, ← hy₁_eq, dist_eq_norm]
        have hdiff : Emb₂ y₁ - WithLp.toLp 2 (0, cY₁) = WithLp.toLp 2 (0, y₁ - cY₁) := by
          apply (WithLp.equiv 2 (E₁ × E₂)).injective
          ext <;> simp [Emb₂, WithLp.equiv]
        rw [hdiff, WithLp.prod_norm_sq_eq_of_L2]
        simp [hY₁_sph y₁ hy₁]
      have hprod : ‖p₁ - cAmb‖ ^ 2 = ‖x₁ - cX₁‖ ^ 2 + ‖cAmb.snd‖ ^ 2 := by
        rw [WithLp.prod_norm_sq_eq_of_L2]
        simp [p₁, Emb₁, cX₁]
      linarith
    refine ⟨b₀ + (Φ₁.symm cX₁ : E), tX, fun x hx ↦ ?_⟩
    have hx₁ : Φ₁ ⟨x - b₀, hmemX x hx⟩ ∈ X₁ := by
      rw [hX₁_eq]
      exact ⟨⟨x - b₀, hmemX x hx⟩, by simpa [add_sub_cancel] using hx, rfl⟩
    have hsub_eq : x - (b₀ + (Φ₁.symm cX₁ : E)) =
        ((⟨x - b₀, hmemX x hx⟩ - Φ₁.symm cX₁ : vectorSpan ℝ X) : E) := by
      rw [Submodule.coe_sub]
      dsimp
      abel
    have hnorm : ‖x - (b₀ + (Φ₁.symm cX₁ : E))‖ = ‖Φ₁ ⟨x - b₀, hmemX x hx⟩ - cX₁‖ := by
      rw [hsub_eq]
      have h1 : ‖((⟨x - b₀, hmemX x hx⟩ - Φ₁.symm cX₁ : vectorSpan ℝ X) : E)‖ =
          ‖(⟨x - b₀, hmemX x hx⟩ - Φ₁.symm cX₁ : vectorSpan ℝ X)‖ := rfl
      rw [h1, ← Φ₁.norm_map, map_sub, Φ₁.apply_symm_apply]
    rw [hnorm]
    exact hX₁_sph _ hx₁

/-- Spherical-set invariance equivalence under congruence of finite sets. -/
theorem AreCongruent.isSpherical_iff {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    {X : Set E} {Y : Set F} (hX_fin : X.Finite) (hXY : X.AreCongruent Y) :
    X.IsSpherical ↔ Y.IsSpherical := by
  have : Finite X := hX_fin.to_subtype
  have hXY' := hXY
  obtain ⟨e, _⟩ := hXY'
  have : Finite Y := Finite.of_equiv X e
  exact ⟨fun h ↦ hXY.symm.isSpherical (Set.toFinite Y) h, fun h ↦ hXY.isSpherical hX_fin h⟩

end CongruenceSpherical

/-! ### 2. Metric Transitivity and Subtransitivity -/

section TransitiveAndSubtransitive

variable {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]

/-- A subset `T : Set E` is **metrically transitive** if for any two points `x, y ∈ T`, there
exists a self-congruence `e : T ≃ T` mapping `x` to `y`. -/
def IsMetricallyTransitive (T : Set E) : Prop :=
  ∀ x y : T, ∃ e : T ≃ T, Congruent (fun z : T ↦ (z : E)) (fun z : T ↦ (e z : E)) ∧ e x = y

/-- Definitional unfolding of `Set.IsMetricallyTransitive`. -/
theorem isMetricallyTransitive_def (T : Set E) :
    T.IsMetricallyTransitive =
      (∀ x y : T, ∃ e : T ≃ T,
        Congruent (fun z : T ↦ (z : E)) (fun z : T ↦ (e z : E)) ∧ e x = y) := rfl

/-- Equivalence characterization of `Set.IsMetricallyTransitive`. -/
theorem isMetricallyTransitive_iff {T : Set E} :
    T.IsMetricallyTransitive ↔
      ∀ x y : T, ∃ e : T ≃ T,
        Congruent (fun z : T ↦ (z : E)) (fun z : T ↦ (e z : E)) ∧ e x = y := Iff.rfl

/-- The empty set is metrically transitive. -/
@[simp]
theorem isMetricallyTransitive_empty : (∅ : Set E).IsMetricallyTransitive :=
  fun x ↦ False.elim x.property

/-- Every singleton set `{x}` is metrically transitive. -/
@[simp]
theorem isMetricallyTransitive_singleton (x : E) : ({x} : Set E).IsMetricallyTransitive := by
  intro a b
  refine ⟨Equiv.refl _, Congruent.refl _, ?_⟩
  apply Subtype.ext
  have ha : (a : E) = x := a.property
  have hb : (b : E) = x := b.property
  exact ha.trans hb.symm

/-- Transport of `Set.IsMetricallyTransitive` along congruence. -/
theorem IsMetricallyTransitive.of_areCongruent {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) (h : T₁.IsMetricallyTransitive) : T₂.IsMetricallyTransitive := by
  obtain ⟨φ, hφ⟩ := hc
  intro x y
  obtain ⟨e, he, hex⟩ := h (φ.symm x) (φ.symm y)
  refine ⟨(φ.symm.trans e).trans φ, congruent_iff_dist_eq.mpr fun u v ↦ ?_, ?_⟩
  · calc dist (u : F) (v : F)
        = dist (φ (φ.symm u)).val (φ (φ.symm v)).val := by simp
      _ = dist (φ.symm u).val (φ.symm v).val := (hφ.dist_eq (φ.symm u) (φ.symm v)).symm
      _ = dist (e (φ.symm u)).val (e (φ.symm v)).val := he.dist_eq (φ.symm u) (φ.symm v)
      _ = dist (φ (e (φ.symm u))).val (φ (e (φ.symm v))).val :=
          hφ.dist_eq (e (φ.symm u)) (e (φ.symm v))
  · simp [hex]

/-- Congruence invariance of `Set.IsMetricallyTransitive`. -/
theorem AreCongruent.isMetricallyTransitive_iff {T₁ : Set E} {T₂ : Set F}
    (hc : T₁.AreCongruent T₂) : T₁.IsMetricallyTransitive ↔ T₂.IsMetricallyTransitive :=
  ⟨IsMetricallyTransitive.of_areCongruent hc, IsMetricallyTransitive.of_areCongruent hc.symm⟩

/-- A subset `X : Set E` is **subtransitive** if it is congruent to a subset of some finite
metrically transitive subset `T` of a Euclidean space `ℝ^n`. -/
def IsSubtransitive (X : Set E) : Prop :=
  ∃ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))),
    T.Finite ∧ T.IsMetricallyTransitive ∧ ∃ X' ⊆ T, X.AreCongruent X'

/-- Definitional unfolding of `Set.IsSubtransitive`. -/
theorem isSubtransitive_def (X : Set E) :
    X.IsSubtransitive =
      (∃ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))),
        T.Finite ∧ T.IsMetricallyTransitive ∧ ∃ X' ⊆ T, X.AreCongruent X') := rfl

/-- Equivalence characterization of `Set.IsSubtransitive`. -/
theorem isSubtransitive_iff {X : Set E} :
    X.IsSubtransitive ↔
      ∃ (n : ℕ) (T : Set (EuclideanSpace ℝ (Fin n))),
        T.Finite ∧ T.IsMetricallyTransitive ∧ ∃ X' ⊆ T, X.AreCongruent X' := Iff.rfl

/-- Every subtransitive set is finite. -/
theorem IsSubtransitive.finite {X : Set E} (h : X.IsSubtransitive) : X.Finite := by
  rcases h with ⟨_, T, hT_fin, _, X', hX'sub, e, _⟩
  have : Finite T := hT_fin.to_subtype
  have : Finite X' := (hT_fin.subset hX'sub).to_subtype
  have : Finite X := Finite.of_equiv X' e.symm
  exact Set.toFinite X

/-- Downward subset closure of `Set.IsSubtransitive`. -/
theorem IsSubtransitive.mono {X₁ X₂ : Set E} (hsub : X₁ ⊆ X₂) (h : X₂.IsSubtransitive) :
    X₁.IsSubtransitive := by
  rcases h with ⟨n, T, hT_fin, hT_tr, X', hX'sub, e, he⟩
  let g : X₁ → EuclideanSpace ℝ (Fin n) := fun x ↦ (e ⟨x.val, hsub x.property⟩).val
  have hg_inj : Function.Injective g := fun a b hab ↦
    Subtype.ext (Subtype.mk.inj (e.injective (Subtype.ext hab)))
  let X₁' : Set (EuclideanSpace ℝ (Fin n)) := Set.range g
  have hX₁'sub : X₁' ⊆ T := by
    rintro _ ⟨x, rfl⟩
    exact hX'sub (e ⟨x.val, hsub x.property⟩).property
  refine ⟨n, T, hT_fin, hT_tr, X₁', hX₁'sub, Equiv.ofInjective g hg_inj, fun a b ↦ ?_⟩
  exact he ⟨a.val, hsub a.property⟩ ⟨b.val, hsub b.property⟩

/-- Transport of `Set.IsSubtransitive` along congruence. -/
theorem IsSubtransitive.of_areCongruent {X₁ : Set E} {X₂ : Set F}
    (hc : X₁.AreCongruent X₂) (h : X₁.IsSubtransitive) : X₂.IsSubtransitive := by
  rcases h with ⟨n, T, hT_fin, hT_tr, X', hX'sub, hcong⟩
  exact ⟨n, T, hT_fin, hT_tr, X', hX'sub, hc.symm.trans hcong⟩

/-- Congruence invariance of `Set.IsSubtransitive`. -/
theorem AreCongruent.isSubtransitive_iff {X₁ : Set E} {X₂ : Set F}
    (hc : X₁.AreCongruent X₂) : X₁.IsSubtransitive ↔ X₂.IsSubtransitive :=
  ⟨IsSubtransitive.of_areCongruent hc, IsSubtransitive.of_areCongruent hc.symm⟩

/-- The empty set is subtransitive. -/
@[simp]
theorem isSubtransitive_empty : (∅ : Set E).IsSubtransitive :=
  ⟨0, ∅, Set.finite_empty, isMetricallyTransitive_empty, ∅, Set.Subset.rfl,
    ⟨Equiv.equivOfIsEmpty _ _, congruent_iff_dist_eq.mpr fun x ↦ False.elim x.property⟩⟩

end TransitiveAndSubtransitive

/-! ### 3. Symmetry Groups, Centroid Circumspheres, and Off-Hull Extensions -/

section InnerProductGeometry

/-- In a finite-dimensional real inner product space, metric transitivity is equivalent to
transitivity under global affine isometries fixing the configuration setwise. -/
theorem isMetricallyTransitive_iff_forall_exists_affineIsometryEquiv {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {T : Set E} :
    T.IsMetricallyTransitive ↔
      ∀ x ∈ T, ∀ y ∈ T, ∃ f : E ≃ᵃⁱ[ℝ] E, f '' T = T ∧ f x = y := by
  constructor
  · intro hT x hx y hy
    obtain ⟨e, he, hex⟩ := hT ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨f, hf⟩ := EuclideanGeometry.exists_affineIsometryEquiv_extending_congruence e he
    refine ⟨f, ?_, ?_⟩
    · ext z
      simp only [Set.mem_image]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [hf w hw]
        exact (e ⟨w, hw⟩).property
      · intro hz
        refine ⟨(e.symm ⟨z, hz⟩).val, (e.symm ⟨z, hz⟩).property, ?_⟩
        rw [hf _ (e.symm ⟨z, hz⟩).property]
        simp
    · simp [hf x hx, hex]
  · intro h ⟨x, hx⟩ ⟨y, hy⟩
    obtain ⟨f, hf_img, hf_xy⟩ := h x hx y hy
    let e : T ≃ T :=
      { toFun := fun z ↦ ⟨f z.val, (Set.ext_iff.mp hf_img (f z.val)).mp ⟨z.val, z.property, rfl⟩⟩
        invFun := fun z ↦ ⟨f.symm z.val, by
          have hz : z.val ∈ f '' T := by rw [hf_img]; exact z.property
          rcases hz with ⟨w, hw, hwz⟩
          rw [← hwz]
          simpa using hw⟩
        left_inv := fun z ↦ Subtype.ext (by simp)
        right_inv := fun z ↦ Subtype.ext (by simp) }
    refine ⟨e, congruent_iff_dist_eq.mpr fun a b ↦ ?_, Subtype.ext hf_xy⟩
    exact (f.isometry.dist_eq a.val b.val).symm

private lemma isSpherical_of_isMetricallyTransitive_finDim {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {T : Set E} (hT_fin : T.Finite) (hT_ne : T.Nonempty) (hT_tr : T.IsMetricallyTransitive) :
    T.IsSpherical := by
  classical
  let s : Finset E := hT_fin.toFinset
  have hs_ne : s.Nonempty := by
    obtain ⟨x₀, hx₀⟩ := hT_ne
    exact ⟨x₀, hT_fin.mem_toFinset.mpr hx₀⟩
  let c : E := ((s.card : ℝ)⁻¹) • ∑ t ∈ s, t
  obtain ⟨x₀, hx₀⟩ := hT_ne
  refine ⟨c, ‖x₀ - c‖ ^ 2, fun y hy ↦ ?_⟩
  obtain ⟨f, hf_img, hf_xy⟩ :=
    isMetricallyTransitive_iff_forall_exists_affineIsometryEquiv.mp hT_tr x₀ hx₀ y hy
  have hf_sum : ∑ t ∈ s, f t = ∑ u ∈ s, u := by
    have himg : s.image f = s := by
      ext z
      simp only [s, Finset.mem_image, hT_fin.mem_toFinset]
      constructor
      · rintro ⟨w, hw, rfl⟩
        rw [← hf_img]
        exact ⟨w, hw, rfl⟩
      · intro hz
        rw [← hf_img] at hz
        exact hz
    conv_rhs => rw [← himg]
    rw [Finset.sum_image]
    intro a _ b _ hab
    exact f.injective hab
  have hfc_eq : f c = c := by
    have hlin : f.linear (∑ t ∈ s, (t -ᵥ c)) = ∑ t ∈ s, (f t -ᵥ f c) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      exact f.toAffineMap.linear_apply_vsub t c
    have hcard_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs_ne.card_pos.ne'
    have hsc : (s.card : ℝ) • c = ∑ t ∈ s, t := by
      simp only [c, smul_smul, mul_inv_cancel₀ hcard_ne, one_smul]
    have hzero : ∑ t ∈ s, (t -ᵥ c) = (0 : E) := by
      simp only [vsub_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ,
        hsc, sub_self]
    rw [hzero, map_zero] at hlin
    have hdiff : ∑ t ∈ s, (f t -ᵥ f c) = (∑ t ∈ s, f t) - (s.card : ℝ) • f c := by
      simp only [vsub_eq_sub, Finset.sum_sub_distrib, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℝ]
    rw [hdiff, hf_sum, ← hsc] at hlin
    have hceq : (s.card : ℝ) • c = (s.card : ℝ) • f c := eq_of_sub_eq_zero hlin.symm
    exact (smul_right_injective E hcard_ne hceq).symm
  have hdist : dist y c = dist x₀ c := by
    calc dist y c = dist (f x₀) (f c) := by rw [hf_xy, hfc_eq]
      _ = dist x₀ c := f.isometry.dist_eq x₀ c
  rw [dist_eq_norm, dist_eq_norm] at hdist
  rw [hdist]

/-- Every finite metrically transitive subset `T` of a real inner product space is spherical. -/
theorem IsMetricallyTransitive.isSpherical_of_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} (hT_fin : T.Finite) (hT_tr : T.IsMetricallyTransitive) : T.IsSpherical := by
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · exact isSpherical_empty
  · obtain ⟨d, T₁, _, _, _, _, _, hT_cong⟩ := exists_isometric_coord_of_finite hT_fin hT_ne
    have : Finite T := hT_fin.to_subtype
    have hT_cong' := hT_cong
    obtain ⟨e, _⟩ := hT_cong'
    have : Finite T₁ := Finite.of_equiv T e
    have hT₁_ne : T₁.Nonempty := by
      obtain ⟨x, hx⟩ := hT_ne
      exact ⟨(e ⟨x, hx⟩).val, (e ⟨x, hx⟩).property⟩
    have hT₁_sph : T₁.IsSpherical :=
      isSpherical_of_isMetricallyTransitive_finDim (Set.toFinite T₁) hT₁_ne
        (hT_tr.of_areCongruent hT_cong)
    exact hT_cong.isSpherical hT_fin hT₁_sph

/-- Every finite metrically transitive set in a real inner product space is subtransitive. -/
theorem isSubtransitive_of_isMetricallyTransitive_of_finite {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : Set E} (hT_fin : T.Finite) (hT_tr : T.IsMetricallyTransitive) : T.IsSubtransitive := by
  rcases T.eq_empty_or_nonempty with rfl | hT_ne
  · exact isSubtransitive_empty
  · obtain ⟨d, T₁, _, _, _, _, _, hT_cong⟩ := exists_isometric_coord_of_finite hT_fin hT_ne
    have : Finite T := hT_fin.to_subtype
    have hT_cong' := hT_cong
    obtain ⟨e, _⟩ := hT_cong'
    have : Finite T₁ := Finite.of_equiv T e
    exact ⟨d, T₁, Set.toFinite T₁, hT_tr.of_areCongruent hT_cong, T₁, Set.Subset.rfl, hT_cong⟩

/-- Every subtransitive subset of a real inner product space is spherical. -/
theorem IsSubtransitive.isSpherical {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX : X.IsSubtransitive) : X.IsSpherical := by
  have hX_fin : X.Finite := hX.finite
  rcases hX with ⟨_, T, hT_fin, hT_tr, X', hX'sub, hcong⟩
  have hT_sph : T.IsSpherical := hT_tr.isSpherical_of_finite hT_fin
  exact hcong.isSpherical hX_fin (hT_sph.mono hX'sub)

/-- Every singleton set `{x}` is subtransitive. -/
@[simp]
theorem isSubtransitive_singleton {E : Type*} [PseudoMetricSpace E] (x : E) :
    ({x} : Set E).IsSubtransitive := by
  refine ⟨0, {0}, Set.finite_singleton 0, isMetricallyTransitive_singleton 0, {0},
    Set.Subset.rfl, ?_⟩
  let e : ({x} : Set E) ≃ ({(0 : EuclideanSpace ℝ (Fin 0))} : Set _) :=
    { toFun := fun _ ↦ ⟨0, rfl⟩
      invFun := fun _ ↦ ⟨x, rfl⟩
      left_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by simpa using ha.symm)
      right_inv := fun ⟨a, ha⟩ ↦ Subtype.ext (by simpa using ha.symm) }
  refine ⟨e, congruent_iff_dist_eq.mpr fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
  simp only [Set.mem_singleton_iff] at ha hb
  subst ha hb
  simp

/-- Every two-point set `{x, y}` in a metric space is subtransitive. -/
theorem isSubtransitive_pair {E : Type*} [MetricSpace E] (x y : E) :
    ({x, y} : Set E).IsSubtransitive := by
  classical
  by_cases hxy : x = y
  · subst hxy
    simp
  let d : ℝ := dist x y
  let p₀ : EuclideanSpace ℝ (Fin 1) := 0
  let p₁ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 d
  let T : Set (EuclideanSpace ℝ (Fin 1)) := {p₀, p₁}
  have hp_ne : p₀ ≠ p₁ := by
    intro heq
    have h0 : (0 : ℝ) = d := by
      simpa [p₀, p₁] using congrArg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) heq
    exact hxy (dist_eq_zero.mp h0.symm)
  have hT_tr : T.IsMetricallyTransitive := by
    let s₀ : T := ⟨p₀, Or.inl rfl⟩
    let s₁ : T := ⟨p₁, Or.inr rfl⟩
    intro a b
    by_cases hab : a = b
    · subst hab; exact ⟨Equiv.refl _, Congruent.refl _, rfl⟩
    · refine ⟨Equiv.swap s₀ s₁, congruent_iff_dist_eq.mpr fun u v ↦ ?_, ?_⟩
      · have hswap : ∀ w : T, (Equiv.swap s₀ s₁ w : EuclideanSpace ℝ (Fin 1)) =
            if w.val = p₀ then p₁ else p₀ := by
          intro w
          rcases w.property with hw | hw
          · have hws : w = s₀ := Subtype.ext hw
            simp [hws, s₀, s₁]
          · simp only [Set.mem_singleton_iff] at hw
            have hws : w = s₁ := Subtype.ext hw
            simp [hws, hp_ne.symm, s₀, s₁]
        rw [hswap u, hswap v]
        rcases u.property with hu | hu <;> rcases v.property with hv | hv
        · rw [hu, hv]; simp
        · simp only [Set.mem_singleton_iff] at hv
          rw [hu, hv]; simp [hp_ne.symm, dist_comm]
        · simp only [Set.mem_singleton_iff] at hu
          rw [hu, hv]; simp [hp_ne.symm, dist_comm]
        · simp only [Set.mem_singleton_iff] at hu hv
          rw [hu, hv]; simp
      · rcases a.property with ha | ha <;> rcases b.property with hb | hb
        · exact False.elim (hab (Subtype.ext (ha.trans hb.symm)))
        · simp only [Set.mem_singleton_iff] at hb
          have has : a = s₀ := Subtype.ext ha
          have hbs : b = s₁ := Subtype.ext hb
          rw [has, hbs, Equiv.swap_apply_left]
        · simp only [Set.mem_singleton_iff] at ha
          have has : a = s₁ := Subtype.ext ha
          have hbs : b = s₀ := Subtype.ext hb
          rw [has, hbs, Equiv.swap_apply_right]
        · simp only [Set.mem_singleton_iff] at ha hb
          exact False.elim (hab (Subtype.ext (ha.trans hb.symm)))
  let φ : E → EuclideanSpace ℝ (Fin 1) := fun z ↦ if z = x then p₀ else p₁
  have hdist_φ : ∀ a ∈ ({x, y} : Set E), ∀ b ∈ ({x, y} : Set E), dist a b = dist (φ a) (φ b) := by
    intro a ha b hb
    have hd : dist p₀ p₁ = d := by
      simp [p₀, p₁, dist_zero_left, PiLp.norm_single, Real.norm_of_nonneg dist_nonneg, d]
    have hφx : φ x = p₀ := by simp [φ]
    have hφy : φ y = p₁ := by simp [φ, Ne.symm hxy]
    rcases ha with hax | hay <;> rcases hb with hbx | hby
    · rw [hax, hbx, dist_self, dist_self]
    · simp only [Set.mem_singleton_iff] at hby
      rw [hax, hby, hφx, hφy, hd]
    · simp only [Set.mem_singleton_iff] at hay
      rw [hay, hbx, hφy, hφx, dist_comm p₁ p₀, hd, dist_comm]
    · simp only [Set.mem_singleton_iff] at hay hby
      rw [hay, hby, dist_self, dist_self]
  have hcong : ({x, y} : Set E).AreCongruent T := by
    let e : ({x, y} : Set E) ≃ T :=
      { toFun := fun z ↦ ⟨φ z.val, by
          rcases z.property with hz | hz
          · rw [hz]; simp [φ, T]
          · simp only [Set.mem_singleton_iff] at hz; rw [hz]; simp [φ, T, Ne.symm hxy]⟩
        invFun := fun w ↦ if w.val = p₀ then ⟨x, Or.inl rfl⟩ else ⟨y, Or.inr rfl⟩
        left_inv := fun ⟨z, hz⟩ ↦ by
          rcases hz with hz | hz
          · simp [φ, hz]
          · simp only [Set.mem_singleton_iff] at hz
            simp [φ, hz, Ne.symm hxy, hp_ne.symm]
        right_inv := fun ⟨w, hw⟩ ↦ by
          rcases hw with hw | hw
          · simp [φ, hw]
          · simp only [Set.mem_singleton_iff] at hw
            simp [φ, hw, Ne.symm hxy, hp_ne.symm] }
    refine ⟨e, congruent_iff_dist_eq.mpr fun a b ↦ ?_⟩
    exact hdist_φ a.val a.property b.val b.property
  exact ⟨1, T, (Set.finite_singleton p₁).insert p₀, hT_tr, T, Set.Subset.rfl, hcong⟩

/-- Adding a point outside the affine hull of a finite spherical subset of any real inner product
space produces a spherical set. -/
theorem IsSpherical.insert_of_not_mem_affineSpan {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} (hB_fin : B.Finite) (hB_sph : B.IsSpherical) {z : E}
    (hz : z ∉ affineSpan ℝ B) : (insert z B).IsSpherical := by
  classical
  rcases B.eq_empty_or_nonempty with rfl | ⟨b₀, hb₀⟩
  · simp
  · obtain ⟨c₀, t₀, hsph⟩ := hB_sph
    let V : Submodule ℝ E := vectorSpan ℝ B
    have hspan_fin : ((B -ᵥ B) : Set E).Finite := hB_fin.vsub hB_fin
    have hV_fd : FiniteDimensional ℝ V := by
      rw [show V = Submodule.span ℝ (B -ᵥ B) from vectorSpan_def ℝ B]
      exact FiniteDimensional.span_of_finite ℝ hspan_fin
    let c : E := b₀ + V.starProjection (c₀ - b₀)
    let t : ℝ := t₀ - ‖c₀ - c‖ ^ 2
    have hc_sph : B.IsSphericalOn c t := by
      intro x hx
      have hxV : x - c ∈ V := by
        have h1 : x - b₀ ∈ V := by
          change x -ᵥ b₀ ∈ vectorSpan ℝ B
          rw [← direction_affineSpan ℝ B]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hx)
            (subset_affineSpan ℝ B hb₀)
        have h2 : c - b₀ ∈ V := by
          simpa [c] using Submodule.starProjection_apply_mem V (c₀ - b₀)
        simpa [sub_sub_sub_cancel_right] using V.sub_mem h1 h2
      have horth : ⟪x - c, c₀ - c⟫ = 0 := by
        rw [show c₀ - c = (c₀ - b₀) - V.starProjection (c₀ - b₀) by simp only [c]; abel,
          real_inner_comm]
        exact Submodule.starProjection_inner_eq_zero (c₀ - b₀) (x - c) hxV
      have hsq := norm_sub_sq_real (x - c) (c₀ - c)
      rw [show (x - c) - (c₀ - c) = x - c₀ by abel, hsph x hx, horth] at hsq
      linarith
    let u : E := b₀ + V.starProjection (z - b₀)
    let w : E := z - u
    have hw_ne : w ≠ 0 := by
      intro hw0
      have hzu : z = u := sub_eq_zero.mp hw0
      apply hz
      have hu_mem : u ∈ affineSpan ℝ B := by
        have hv : V.starProjection (z - b₀) ∈ (affineSpan ℝ B).direction := by
          rw [direction_affineSpan]
          exact Submodule.starProjection_apply_mem V (z - b₀)
        simpa [u, vadd_eq_add, add_comm] using
          AffineSubspace.vadd_mem_of_mem_direction hv (subset_affineSpan ℝ B hb₀)
      rwa [hzu]
    have hw_orth : ∀ v ∈ V, ⟪v, w⟫ = 0 := fun v hv ↦ by
      rw [show w = (z - b₀) - V.starProjection (z - b₀) by simp only [w, u]; abel,
        real_inner_comm]
      exact Submodule.starProjection_inner_eq_zero (z - b₀) v hv
    have hw_norm_pos : 0 < ‖w‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hw_ne)
    let lam : ℝ := (‖z - c‖ ^ 2 - t) / (2 * ‖w‖ ^ 2)
    let c' : E := c + lam • w
    let t' : ℝ := t + lam ^ 2 * ‖w‖ ^ 2
    refine ⟨c', t', fun x hx ↦ ?_⟩
    rcases hx with hxz | hxB
    · rw [hxz]
      have hucV : u - c ∈ V := by
        have h1 : u - b₀ ∈ V := by
          simpa [u] using Submodule.starProjection_apply_mem V (z - b₀)
        have h2 : c - b₀ ∈ V := by
          simpa [c] using Submodule.starProjection_apply_mem V (c₀ - b₀)
        simpa [sub_sub_sub_cancel_right] using V.sub_mem h1 h2
      have hzw_inner : ⟪z - c, w⟫ = ‖w‖ ^ 2 := by
        rw [show z - c = (u - c) + w by simp only [w]; abel, inner_add_left,
          hw_orth (u - c) hucV, zero_add, real_inner_self_eq_norm_sq]
      rw [show z - c' = (z - c) - lam • w by simp only [c']; abel, norm_sub_sq_real,
        real_inner_smul_right, hzw_inner, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
      have h2lam : 2 * (lam * ‖w‖ ^ 2) = ‖z - c‖ ^ 2 - t := by
        dsimp [lam]
        field_simp [hw_norm_pos.ne']
      linarith
    · have hxcV : x - c ∈ V := by
        have h1 : x - b₀ ∈ V := by
          change x -ᵥ b₀ ∈ vectorSpan ℝ B
          rw [← direction_affineSpan ℝ B]
          exact AffineSubspace.vsub_mem_direction (subset_affineSpan ℝ B hxB)
            (subset_affineSpan ℝ B hb₀)
        have h2 : c - b₀ ∈ V := by
          simpa [c] using Submodule.starProjection_apply_mem V (c₀ - b₀)
        simpa [sub_sub_sub_cancel_right] using V.sub_mem h1 h2
      rw [show x - c' = (x - c) - lam • w by simp only [c']; abel, norm_sub_sq_real,
        real_inner_smul_right, hw_orth (x - c) hxcV, hc_sph x hxB, norm_smul, Real.norm_eq_abs,
        mul_pow, sq_abs]
      ring

end InnerProductGeometry

/-! ### 4. Open Classification Conjectures (Spherical vs. Subtransitive) -/

section ClassificationConjectures

/-- **Spherical Ramsey Conjecture** (Conjecture A): for every `n : ℕ` and every finite subset
`X ⊆ ℝ^n`, `X` is Euclidean Ramsey if and only if `X` is spherical. -/
def SphericalRamseyConjecture : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    X.Finite → (X.IsEuclideanRamsey ↔ X.IsSpherical)

/-- Definitional unfolding of `Set.SphericalRamseyConjecture`. -/
theorem sphericalRamseyConjecture_def :
    SphericalRamseyConjecture =
      (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
        X.Finite → (X.IsEuclideanRamsey ↔ X.IsSpherical)) := rfl

/-- Equivalence characterization of `Set.SphericalRamseyConjecture`. -/
theorem sphericalRamseyConjecture_iff :
    SphericalRamseyConjecture ↔
      ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
        X.Finite → (X.IsEuclideanRamsey ↔ X.IsSpherical) := Iff.rfl

/-- **Subtransitive Ramsey Conjecture** (Conjecture B): for every `n : ℕ` and every finite
subset `X ⊆ ℝ^n`, `X` is Euclidean Ramsey if and only if `X` is subtransitive. -/
def SubtransitiveRamseyConjecture : Prop :=
  ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
    X.Finite → (X.IsEuclideanRamsey ↔ X.IsSubtransitive)

/-- Definitional unfolding of `Set.SubtransitiveRamseyConjecture`. -/
theorem subtransitiveRamseyConjecture_def :
    SubtransitiveRamseyConjecture =
      (∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
        X.Finite → (X.IsEuclideanRamsey ↔ X.IsSubtransitive)) := rfl

/-- Equivalence characterization of `Set.SubtransitiveRamseyConjecture`. -/
theorem subtransitiveRamseyConjecture_iff :
    SubtransitiveRamseyConjecture ↔
      ∀ (n : ℕ) (X : Set (EuclideanSpace ℝ (Fin n))),
        X.Finite → (X.IsEuclideanRamsey ↔ X.IsSubtransitive) := Iff.rfl

/-- Conditional arbitrary-space characterization from `Set.SphericalRamseyConjecture`. -/
theorem SphericalRamseyConjecture.isEuclideanRamsey_iff_isSpherical
    (hconj : SphericalRamseyConjecture) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX_fin : X.Finite) : X.IsEuclideanRamsey ↔ X.IsSpherical := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp
  · obtain ⟨d, X₁, _, _, _, _, _, hX_cong⟩ := exists_isometric_coord_of_finite hX_fin hX_ne
    have : Finite X := hX_fin.to_subtype
    have hX_cong' := hX_cong
    obtain ⟨e, _⟩ := hX_cong'
    have : Finite X₁ := Finite.of_equiv X e
    rw [AreCongruent.isEuclideanRamsey_iff hX_cong, hX_cong.isSpherical_iff hX_fin]
    exact hconj d X₁ (Set.toFinite X₁)

/-- Conditional arbitrary-space characterization from `Set.SubtransitiveRamseyConjecture`. -/
theorem SubtransitiveRamseyConjecture.isEuclideanRamsey_iff_isSubtransitive
    (hconj : SubtransitiveRamseyConjecture) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X : Set E} (hX_fin : X.Finite) : X.IsEuclideanRamsey ↔ X.IsSubtransitive := by
  rcases X.eq_empty_or_nonempty with rfl | hX_ne
  · simp
  · obtain ⟨d, X₁, _, _, _, _, _, hX_cong⟩ := exists_isometric_coord_of_finite hX_fin hX_ne
    have : Finite X := hX_fin.to_subtype
    have hX_cong' := hX_cong
    obtain ⟨e, _⟩ := hX_cong'
    have : Finite X₁ := Finite.of_equiv X e
    rw [AreCongruent.isEuclideanRamsey_iff hX_cong, AreCongruent.isSubtransitive_iff hX_cong]
    exact hconj d X₁ (Set.toFinite X₁)

/-- Conditional proof of off-hull one-point Ramsey preservation under the Spherical Ramsey
Conjecture. -/
theorem isEuclideanRamsey_insert_of_sphericalRamseyConjecture
    (hconj : SphericalRamseyConjecture) {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {B : Set E} (hB_ram : B.IsEuclideanRamsey) {z : E} (hz : z ∉ affineSpan ℝ B) :
    (insert z B).IsEuclideanRamsey := by
  have hB_sph : B.IsSpherical :=
    (hconj.isEuclideanRamsey_iff_isSpherical hB_ram.finite).mp hB_ram
  exact (hconj.isEuclideanRamsey_iff_isSpherical (hB_ram.finite.insert z)).mpr
    (hB_sph.insert_of_not_mem_affineSpan hB_ram.finite hz)

end ClassificationConjectures

end Set

/-! ### 5. Positive and Negative Benchmark Witnesses -/

section Witnesses

namespace EuclideanSpace

/-- Standard regular `(n - 1)`-simplex spanned by the orthonormal basis vectors `e₀, ..., e_{n-1}`
in `ℝ^n`. -/
noncomputable def basisSimplex (n : ℕ) : Set (EuclideanSpace ℝ (Fin n)) :=
  Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)

/-- Definitional unfolding of `EuclideanSpace.basisSimplex`. -/
theorem basisSimplex_def (n : ℕ) :
    basisSimplex n = Set.range fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ) := rfl

/-- The standard basis simplex `basisSimplex n` is finite. -/
theorem basisSimplex_finite (n : ℕ) : (basisSimplex n).Finite :=
  Set.finite_range _

/-- The standard basis simplex `basisSimplex n` is metrically transitive. -/
theorem isMetricallyTransitive_basisSimplex (n : ℕ) :
    (basisSimplex n).IsMetricallyTransitive := by
  rw [Set.isMetricallyTransitive_iff_forall_exists_affineIsometryEquiv]
  rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
  let σ : Fin n ≃ Fin n := Equiv.swap i j
  let L : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun v ↦ WithLp.toLp 2 (fun k ↦ v (σ k))
      invFun := fun v ↦ WithLp.toLp 2 (fun k ↦ v (σ.symm k))
      left_inv := fun v ↦ PiLp.ext fun k ↦ by simp
      right_inv := fun v ↦ PiLp.ext fun k ↦ by simp
      map_add' := fun u v ↦ PiLp.ext fun k ↦ by simp
      map_smul' := fun c v ↦ PiLp.ext fun k ↦ by simp
      norm_map' := fun v ↦ by
        rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
          EuclideanSpace.real_norm_sq_eq]
        exact Fintype.sum_equiv σ _ _ fun k ↦ rfl }
  have hsingle : ∀ a : Fin n,
      L (EuclideanSpace.single a (1 : ℝ)) = EuclideanSpace.single (σ.symm a) (1 : ℝ) := by
    intro a
    apply PiLp.ext
    intro k
    change (EuclideanSpace.single a (1 : ℝ)) (σ k) = (EuclideanSpace.single (σ.symm a) (1 : ℝ)) k
    simp only [EuclideanSpace.single, PiLp.single_apply]
    by_cases h : k = σ.symm a
    · subst h; simp [σ]
    · have hne : σ k ≠ a := fun h' ↦ h (σ.eq_symm_apply.mpr h')
      simp [h, hne]
  refine ⟨L.toAffineIsometryEquiv, ?_, ?_⟩
  · ext z
    simp only [Set.mem_image, basisSimplex_def, Set.mem_range,
      LinearIsometryEquiv.coe_toAffineIsometryEquiv]
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨σ.symm a, (hsingle a).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨EuclideanSpace.single (σ b) (1 : ℝ), ⟨σ b, rfl⟩,
        by simpa using hsingle (σ b)⟩
  · simpa [σ] using hsingle i

/-- `basisSimplex n` is subtransitive. -/
theorem isSubtransitive_basisSimplex (n : ℕ) : (basisSimplex n).IsSubtransitive :=
  Set.isSubtransitive_of_isMetricallyTransitive_of_finite (basisSimplex_finite n)
    (isMetricallyTransitive_basisSimplex n)

/-- `basisSimplex n` is spherical. -/
theorem isSpherical_basisSimplex (n : ℕ) : (basisSimplex n).IsSpherical :=
  (isSubtransitive_basisSimplex n).isSpherical

/-- `basisSimplex n` is Euclidean Ramsey. -/
theorem isEuclideanRamsey_basisSimplex (n : ℕ) : (basisSimplex n).IsEuclideanRamsey := by
  have hlin : LinearIndependent ℝ (fun i : Fin n ↦ EuclideanSpace.single i (1 : ℝ)) := by
    convert (EuclideanSpace.basisFun (Fin n) ℝ).orthonormal.linearIndependent
    exact (EuclideanSpace.basisFun_apply (Fin n) ℝ _).symm
  exact EuclideanGeometry.isEuclideanRamsey_range_of_affineIndependent hlin.affineIndependent

end EuclideanSpace

namespace Set

/-- Three equally spaced collinear points `{0, e₀, 2 • e₀}` in `ℝ^{n + 1}` (`n ≥ 0`). -/
noncomputable def collinearThree (n : ℕ) : Set (EuclideanSpace ℝ (Fin (n + 1))) :=
  {0, EuclideanSpace.single 0 (1 : ℝ), (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)}

/-- Definitional unfolding of `Set.collinearThree`. -/
theorem collinearThree_def (n : ℕ) :
    collinearThree n =
      {0, EuclideanSpace.single 0 (1 : ℝ), (2 : ℝ) • EuclideanSpace.single 0 (1 : ℝ)} := rfl

/-- Three equally spaced collinear points `{0, e₀, 2 • e₀}` are not spherical. -/
theorem not_isSpherical_collinearThree (n : ℕ) : ¬ (collinearThree n).IsSpherical := by
  rintro ⟨c, t, hsph⟩
  let e₀ : EuclideanSpace ℝ (Fin (n + 1)) := EuclideanSpace.single 0 (1 : ℝ)
  have h0 : ‖0 - c‖ ^ 2 = t := hsph 0 (Or.inl rfl)
  have h1 : ‖e₀ - c‖ ^ 2 = t := hsph e₀ (Or.inr (Or.inl rfl))
  have h2 : ‖(2 : ℝ) • e₀ - c‖ ^ 2 = t := hsph ((2 : ℝ) • e₀) (Or.inr (Or.inr rfl))
  have he0_norm : ‖e₀‖ ^ 2 = 1 := by
    simp [e₀, PiLp.norm_single]
  rw [zero_sub, norm_neg] at h0
  rw [norm_sub_sq_real, he0_norm] at h1
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg (by norm_num), mul_pow, he0_norm,
    real_inner_smul_left] at h2
  linarith

/-- Three equally spaced collinear points `{0, e₀, 2 • e₀}` are not subtransitive. -/
theorem not_isSubtransitive_collinearThree (n : ℕ) : ¬ (collinearThree n).IsSubtransitive :=
  fun h ↦ not_isSpherical_collinearThree n h.isSpherical

end Set

end Witnesses
