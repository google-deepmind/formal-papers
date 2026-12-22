module

public import PaperLib.AlgebraicTopology.SimplicialSpace.Basic
public import PaperLib.CategoryTheory.HigherToposAlgebra.BoorsTwoSegal.MinimalBundle
public import TauCeti.AlgebraicTopology.SimplicialSet.TopAdj
public import TauCeti.AlgebraicTopology.SimplicialSet.Realization.PiZero
public import TauCeti.Geometry.Convex.ConvexSpace.Defs
public import TauCeti.Topology.Category.TopCat.Fiber

/-!
# Normal Forms, Closed Subcomplexes, and Compact Support in Geometric Realization

This module develops elementary point-set topology for the geometric realization functor
`SSet.toTop : SSet.{u} ⥤ TopCat.{u}`:

1. **Normal Form (`SSet.toTopNormalForm`)**: every point of `|K|` is represented uniquely as
   `SSet.toTopObjMk y.1 w.1` for a nondegenerate simplex `y : K.nonDegenerate n` and strictly
   positive barycentric coordinates `w : StdSimplex ℝ (Fin (n + 1))`.
2. **Closed Subcomplex Embeddings (`SSet.isClosedEmbedding_toTop_subcomplex`)**: for every
   subcomplex `A : K.Subcomplex`, `|A.ι| : |A| → |K|` is a closed embedding; preimages of
   subcomplexes satisfy `|p|⁻¹(|A|) = |A.preimage p|`, yielding the fiber homeomorphism
   `SSet.toTopFiberHomeo : |(fiber p b : SSet.{u})| ≃ₜ (toTop.map p).fiber (toTopPoint b)`.
3. **Compact Support (`SSet.exists_finite_subcomplex_of_isCompact`)**: every compact subset of
   `|K|` lies in the realization of a finite subcomplex of `K`.
-/

public section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Opposite Simplicial
  Convexity Topology

universe u

namespace SSet

/-! ### 1. Support Extraction and Normal Form for `|K|` -/

section NormalForm

/-- The normal-form data of a point in `|K|`: a dimension `n`, a nondegenerate `n`-simplex,
and strictly interior barycentric coordinates on `Δ^n`. -/
abbrev NormalForm (K : SSet.{u}) : Type u :=
  Σ n : ℕ, K.nonDegenerate n × { w : StdSimplex ℝ (Fin (n + 1)) // ∀ j, w.weights j ≠ 0 }

private lemma exists_section_of_epi {m n : ℕ} (e : ⦋n⦌ ⟶ ⦋m⦌) [Epi e] :
    ∃ s : ⦋m⦌ ⟶ ⦋n⦌, s ≫ e = 𝟙 ⦋m⦌ := by
  obtain ⟨⟨hs⟩⟩ := isSplitEpi_of_epi e
  exact ⟨hs.section_, hs.id⟩

lemma support_nonempty {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    w.weights.support.Nonempty := by
  by_contra h
  rw [Finset.not_nonempty_iff_eq_empty] at h
  have hsum : ∑ i : Fin (n + 1), w.weights i = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    by_contra hne
    have hmem : i ∈ w.weights.support := Finsupp.mem_support_iff.2 hne
    rw [h] at hmem
    exact Finset.notMem_empty i hmem
  have htot := w.total_of_fintype
  linarith

private lemma bijOn_preimage_support {X Y : Type*} {f : X → Y}
    (hf : Function.Injective f) (w : StdSimplex ℝ Y)
    (hsupp : (w.weights.support : Set Y) ⊆ Set.range f) :
    Set.BijOn f (f ⁻¹' (w.weights.support : Set Y)) (w.weights.support : Set Y) :=
  ⟨Set.mapsTo_preimage f _, hf.injOn, fun _ hy ↦ by
    obtain ⟨x, rfl⟩ := hsupp hy
    exact ⟨x, hy, rfl⟩⟩

private noncomputable def supportDim {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) : ℕ :=
  w.weights.support.card - 1

private lemma supportDim_add_one {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    w.weights.support.card = supportDim w + 1 :=
  (Nat.sub_add_cancel (Finset.card_pos.2 (support_nonempty w))).symm

private noncomputable def supportEmb {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    ⦋supportDim w⦌ ⟶ ⦋n⦌ :=
  SimplexCategory.Hom.mk (w.weights.support.orderEmbOfFin (supportDim_add_one w)).toOrderHom

private lemma supportEmb_mono {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    Mono (supportEmb w) :=
  (SimplexCategory.mono_iff_injective (f := supportEmb w)).2
    (w.weights.support.orderEmbOfFin (supportDim_add_one w)).injective

private lemma range_supportEmb {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    Set.range (supportEmb w).toOrderHom = (w.weights.support : Set (Fin (n + 1))) :=
  Finset.range_orderEmbOfFin w.weights.support (supportDim_add_one w)

private noncomputable def supportWeights {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex ℝ (Fin (supportDim w + 1)) :=
  StdSimplex.comap w (bijOn_preimage_support
    (w.weights.support.orderEmbOfFin (supportDim_add_one w)).injective w
    (by rw [Finset.range_orderEmbOfFin]))

private lemma supportWeights_ne_zero {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1)))
    (j : Fin (supportDim w + 1)) : (supportWeights w).weights j ≠ 0 := by
  dsimp only [supportWeights]
  rw [StdSimplex.weights_comap_apply]
  have hmem : (w.weights.support.orderEmbOfFin (supportDim_add_one w)) j ∈ w.weights.support :=
    Finset.orderEmbOfFin_mem _ _ _
  exact Finsupp.mem_support_iff.1 hmem

private lemma map_supportEmb_supportWeights {n : ℕ} (w : StdSimplex ℝ (Fin (n + 1))) :
    StdSimplex.map (supportEmb w) (supportWeights w) = w :=
  StdSimplex.map_comap w (bijOn_preimage_support
    (w.weights.support.orderEmbOfFin (supportDim_add_one w)).injective w
    (by rw [Finset.range_orderEmbOfFin]))

private lemma weights_map_pos_of_mem_range {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (hw : ∀ j, w.weights j ≠ 0)
    (y : Fin (n + 1)) (hy : ∃ x, f.toOrderHom x = y) :
    0 < (StdSimplex.map f w).weights y := by
  obtain ⟨x, hx⟩ := hy
  rw [StdSimplex.weights_map_apply]
  have hx_mem :
      x ∈ Finset.univ.filter (fun a : Fin (m + 1) ↦ (f : Fin (m + 1) → Fin (n + 1)) a = y) :=
    Finset.mem_filter.2 ⟨Finset.mem_univ x, hx⟩
  have hpos : 0 < w.weights x := lt_of_le_of_ne (w.weights_nonneg x) (Ne.symm (hw x))
  exact lt_of_lt_of_le hpos (Finset.single_le_sum (fun a _ ↦ w.weights_nonneg a) hx_mem)

lemma weights_map_ne_zero_of_epi {m n : ℕ} (e : ⦋m⦌ ⟶ ⦋n⦌) [Epi e]
    (w : StdSimplex ℝ (Fin (m + 1))) (hw : ∀ j, w.weights j ≠ 0)
    (y : Fin (n + 1)) : (StdSimplex.map e w).weights y ≠ 0 := by
  have hsurj : Function.Surjective e.toOrderHom :=
    (SimplexCategory.epi_iff_surjective (f := e)).1 inferInstance
  exact ne_of_gt (weights_map_pos_of_mem_range e w hw y (hsurj y))

private lemma support_map_of_ne_zero {m n : ℕ} (f : ⦋m⦌ ⟶ ⦋n⦌)
    (w : StdSimplex ℝ (Fin (m + 1))) (hw : ∀ j, w.weights j ≠ 0) :
    ((StdSimplex.map f w).weights.support : Set (Fin (n + 1))) = Set.range f.toOrderHom := by
  ext y
  simp only [Finset.mem_coe, Finsupp.mem_support_iff, Set.mem_range]
  constructor
  · intro hne
    by_contra h
    rw [StdSimplex.weights_map_apply] at hne
    have hzero : ∑ i with (f : Fin (m + 1) → Fin (n + 1)) i = y, w.weights i = 0 :=
      Finset.sum_eq_zero fun a ha ↦ False.elim (h ⟨a, (Finset.mem_filter.1 ha).2⟩)
    exact hne hzero
  · intro hy
    exact ne_of_gt (weights_map_pos_of_mem_range f w hw y hy)

lemma mono_range_eq_imp_eq {m₁ m₂ n : ℕ}
    (ι₁ : ⦋m₁⦌ ⟶ ⦋n⦌) [Mono ι₁] (ι₂ : ⦋m₂⦌ ⟶ ⦋n⦌) [Mono ι₂]
    (hrange : Set.range ι₁.toOrderHom = Set.range ι₂.toOrderHom) :
    ∃ h : m₁ = m₂, ι₁ = eqToHom (congrArg SimplexCategory.mk h) ≫ ι₂ := by
  have hinj₁ : Function.Injective ι₁.toOrderHom :=
    (SimplexCategory.mono_iff_injective (f := ι₁)).1 inferInstance
  have hinj₂ : Function.Injective ι₂.toOrderHom :=
    (SimplexCategory.mono_iff_injective (f := ι₂)).1 inferInstance
  have himg : Finset.univ.image ι₁.toOrderHom = Finset.univ.image ι₂.toOrderHom := by
    apply Finset.coe_injective
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using hrange
  have hm : m₁ = m₂ := by
    have hcard := congrArg Finset.card himg
    rw [Finset.card_image_of_injective _ hinj₁, Finset.card_image_of_injective _ hinj₂,
      Finset.card_fin, Finset.card_fin] at hcard
    simpa only [SimplexCategory.len_mk, add_left_inj] using hcard
  subst hm
  refine ⟨rfl, ?_⟩
  rw [eqToHom_refl, Category.id_comp]
  apply SimplexCategory.Hom.ext
  apply OrderHom.ext
  exact (StrictMono.range_inj_of_wellFoundedLT
    (ι₁.toOrderHom.monotone.strictMono_of_injective hinj₁)
    (ι₂.toOrderHom.monotone.strictMono_of_injective hinj₂)).1 hrange

/-- Raw normal form of `(x, w)` obtained by Eilenberg–Zilber factorization on the support. -/
noncomputable def nfRaw (K : SSet.{u}) (n : ℕ) (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) : NormalForm K :=
  let h := K.exists_nonDegenerate (K.map (supportEmb w).op x)
  let r := Classical.choose h
  let h1 := Classical.choose_spec h
  let e : ⦋supportDim w⦌ ⟶ ⦋r⦌ := Classical.choose h1
  let h2 := Classical.choose_spec h1
  let he : Epi e := Classical.choose h2
  let h3 := Classical.choose_spec h2
  let y : K.nonDegenerate r := Classical.choose h3
  ⟨r, y, ⟨StdSimplex.map e (supportWeights w),
    @weights_map_ne_zero_of_epi _ _ e he _ (supportWeights_ne_zero w)⟩⟩

private lemma nfRaw_spec (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    ∃ (e : ⦋supportDim w⦌ ⟶ ⦋(nfRaw K n x w).1⦌), Epi e ∧
      K.map (supportEmb w).op x = K.map e.op (nfRaw K n x w).2.1.val ∧
      (nfRaw K n x w).2.2.val = StdSimplex.map e (supportWeights w) := by
  dsimp only [nfRaw]
  set h := K.exists_nonDegenerate (K.map (supportEmb w).op x)
  set r := Classical.choose h
  set h1 := Classical.choose_spec h
  set e : ⦋supportDim w⦌ ⟶ ⦋r⦌ := Classical.choose h1
  set h2 := Classical.choose_spec h1
  set he : Epi e := Classical.choose h2
  set h3 := Classical.choose_spec h2
  exact ⟨e, he, Classical.choose_spec h3, rfl⟩

private lemma nfRaw_toTopObjMk (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopObjMk (nfRaw K n x w).2.1.val (nfRaw K n x w).2.2.val = toTopObjMk x w := by
  obtain ⟨e, _, hy, hw⟩ := nfRaw_spec K x w
  rw [hw, ← toTopObjMk_map e (nfRaw K n x w).2.1.val (supportWeights w), ← hy,
    toTopObjMk_map, map_supportEmb_supportWeights]

lemma nfRaw_eq_of_factor (K : SSet.{u}) {n r m : ℕ} {x : K _⦋n⦌}
    {w : StdSimplex ℝ (Fin (n + 1))}
    (ι : ⦋r⦌ ⟶ ⦋n⦌) [Mono ι] (w₀ : StdSimplex ℝ (Fin (r + 1))) (hw₀ : ∀ j, w₀.weights j ≠ 0)
    (hw : StdSimplex.map ι w₀ = w)
    (e : ⦋r⦌ ⟶ ⦋m⦌) [Epi e] (y : K.nonDegenerate m) (hxy : K.map ι.op x = K.map e.op y.val) :
    nfRaw K n x w = ⟨m, y, ⟨StdSimplex.map e w₀, weights_map_ne_zero_of_epi e w₀ hw₀⟩⟩ := by
  have hrange : Set.range ι.toOrderHom = Set.range (supportEmb w).toOrderHom := by
    rw [range_supportEmb, ← hw, support_map_of_ne_zero ι w₀ hw₀]
  have hmono_supp : Mono (supportEmb w) := supportEmb_mono w
  obtain ⟨hr, hι⟩ := @mono_range_eq_imp_eq _ _ _ ι ‹Mono ι› (supportEmb w) hmono_supp hrange
  subst hr
  rw [eqToHom_refl, Category.id_comp] at hι
  subst hι
  have hw₀_eq : w₀ = supportWeights w := by
    apply StdSimplex.map_injective
      ((SimplexCategory.mono_iff_injective (f := supportEmb w)).1 hmono_supp)
    exact hw.trans (map_supportEmb_supportWeights w).symm
  subst hw₀_eq
  dsimp only [nfRaw]
  set h := K.exists_nonDegenerate (K.map (supportEmb w).op x)
  set r' := Classical.choose h
  set h1 := Classical.choose_spec h
  set e' : ⦋supportDim w⦌ ⟶ ⦋r'⦌ := Classical.choose h1
  set h2 := Classical.choose_spec h1
  set he' : Epi e' := Classical.choose h2
  set h3 := Classical.choose_spec h2
  set y' : K.nonDegenerate r' := Classical.choose h3
  have hy' : K.map (supportEmb w).op x = K.map e'.op y'.val := Classical.choose_spec h3
  have hdim : r' = m :=
    @unique_nonDegenerate_dim _ _ _ r' m e' he' y' hy' e ‹Epi e› y hxy
  subst hdim
  have hy_eq : y' = y :=
    @unique_nonDegenerate_simplex _ _ _ r' e' he' y' hy' e y hxy
  have he_eq : e' = e :=
    @unique_nonDegenerate_map _ _ _ r' e' he' y' hy' e y hxy
  subst hy_eq
  subst he_eq
  rfl

private lemma nfRaw_map (K : SSet.{u}) {q r : ℕ} (f : ⦋q⦌ ⟶ ⦋r⦌) (x : K _⦋r⦌)
    (w : StdSimplex ℝ (Fin (q + 1))) :
    nfRaw K q (K.map f.op x) w = nfRaw K r x (StdSimplex.map f w) := by
  let φ : ⦋supportDim w⦌ ⟶ ⦋r⦌ := supportEmb w ≫ f
  let im := Limits.image φ
  let e₁ : ⦋supportDim w⦌ ⟶ ⦋im.len⦌ := Limits.factorThruImage φ
  let ι : ⦋im.len⦌ ⟶ ⦋r⦌ := Limits.image.ι φ
  have hfac : e₁ ≫ ι = supportEmb w ≫ f := Limits.image.fac φ
  have he₁_epi : Epi e₁ := inferInstanceAs (Epi (Limits.factorThruImage φ))
  have hι_mono : Mono ι := inferInstanceAs (Mono (Limits.image.ι φ))
  let w₁ : StdSimplex ℝ (Fin (im.len + 1)) := StdSimplex.map e₁ (supportWeights w)
  have hw₁_ne : ∀ j, w₁.weights j ≠ 0 :=
    @weights_map_ne_zero_of_epi _ _ e₁ he₁_epi _ (supportWeights_ne_zero w)
  have hw₁_map : StdSimplex.map ι w₁ = StdSimplex.map f w := by
    dsimp only [w₁]
    rw [StdSimplex.map_map]
    have hfn : (fun a ↦ (ι : Fin (im.len + 1) → Fin (r + 1)) (e₁ a)) =
        (fun a ↦ (f : Fin (q + 1) → Fin (r + 1)) (supportEmb w a)) := by
      funext a
      exact congrArg (fun ψ : ⦋supportDim w⦌ ⟶ ⦋r⦌ ↦ ψ.toOrderHom a) hfac
    rw [hfn, ← StdSimplex.map_map, map_supportEmb_supportWeights]
  obtain ⟨m, e₂, he₂, y, hy⟩ := K.exists_nonDegenerate (K.map ι.op x)
  have he₁₂ : Epi (e₁ ≫ e₂) :=
    (SimplexCategory.epi_iff_surjective (f := e₁ ≫ e₂)).2
      (((SimplexCategory.epi_iff_surjective (f := e₂)).1 he₂).comp
        ((SimplexCategory.epi_iff_surjective (f := e₁)).1 he₁_epi))
  have hL : nfRaw K q (K.map f.op x) w =
      ⟨m, y, ⟨StdSimplex.map (e₁ ≫ e₂) (supportWeights w),
        @weights_map_ne_zero_of_epi _ _ (e₁ ≫ e₂) he₁₂ _ (supportWeights_ne_zero w)⟩⟩ := by
    refine @nfRaw_eq_of_factor K q (supportDim w) m (K.map f.op x) w (supportEmb w)
      (supportEmb_mono w) (supportWeights w) (supportWeights_ne_zero w)
      (map_supportEmb_supportWeights w) (e₁ ≫ e₂) he₁₂ y ?_
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp, ← hfac,
      op_comp, CategoryTheory.Functor.map_comp, ConcreteCategory.comp_apply, hy,
      ← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp]
  have hR : nfRaw K r x (StdSimplex.map f w) =
      ⟨m, y, ⟨StdSimplex.map e₂ w₁, @weights_map_ne_zero_of_epi _ _ e₂ he₂ _ hw₁_ne⟩⟩ :=
    @nfRaw_eq_of_factor K r im.len m x (StdSimplex.map f w) ι hι_mono w₁ hw₁_ne hw₁_map e₂ he₂ y hy
  rw [hL, hR]
  congr 1
  refine Prod.ext rfl (Subtype.ext ?_)
  dsimp only [w₁]
  rw [StdSimplex.map_map]
  rfl

private noncomputable def nfOnRealization (K : SSet.{u}) :
    SimplicialObject.geometricRealization (K ⋙ TopCat.discrete) → NormalForm K :=
  SimplicialObject.geometricRealization.descFun
    (fun n p ↦ nfRaw K n p.1 p.2.down)
    (fun {_ _} f x t ↦ nfRaw_map K f x t.down)

private lemma nfOnRealization_ι (K : SSet.{u}) (n : ℕ) (x : (K ⋙ TopCat.discrete) _⦋n⦌)
    (t : SimplexCategory.toTop.{u}.obj ⦋n⦌) :
    nfOnRealization K
        (SimplicialObject.geometricRealization.ι (K ⋙ TopCat.discrete) n (x, t)) =
      nfRaw K n x t.down :=
  SimplicialObject.geometricRealization.descFun_ι _ _ n (x, t)

/-- Every point of `|K|` has a unique normal form `(n, y, w)` with `y ∈ K.nonDegenerate n` and
all barycentric coordinates of `w` nonzero. -/
noncomputable def toTopNormalForm (K : SSet.{u}) : |K| ≃ NormalForm K where
  toFun z := nfOnRealization K ((toTopIsoGeometricRealization K).hom z)
  invFun c := toTopObjMk c.2.1.val c.2.2.val
  left_inv z := by
    obtain ⟨n, x, t, hq⟩ :=
      SimplicialObject.geometricRealization.ι_jointly_surjective (K ⋙ TopCat.discrete)
        ((toTopIsoGeometricRealization K).hom z)
    let x' : K _⦋n⦌ := x
    have hz : z = toTopObjMk x' t.down := by
      have h1 : (toTopIsoGeometricRealization K).inv
          ((toTopIsoGeometricRealization K).hom z) = z := by
        simp
      rw [← h1, ← hq]
      exact toTopIsoGeometricRealization_inv_ι (X := K) x' t
    dsimp only
    rw [← hq, nfOnRealization_ι K n x t]
    exact (nfRaw_toTopObjMk K x' _).trans hz.symm
  right_inv c := by
    rcases c with ⟨n, y, ⟨w, hw⟩⟩
    dsimp only
    rw [toTopIsoGeometricRealization_hom_toTopObjMk]
    refine (nfOnRealization_ι K n y.val _).trans ?_
    have h := @nfRaw_eq_of_factor K n n n y.val w (𝟙 ⦋n⦌) inferInstance w hw
      (by simp) (𝟙 ⦋n⦌) inferInstance y (by simp)
    simpa using h

lemma toTopNormalForm_toTopObjMk (K : SSet.{u}) {n : ℕ} (x : K _⦋n⦌)
    (w : StdSimplex ℝ (Fin (n + 1))) :
    toTopNormalForm K (toTopObjMk x w) = nfRaw K n x w := by
  dsimp only [toTopNormalForm, Equiv.coe_fn_mk]
  rw [toTopIsoGeometricRealization_hom_toTopObjMk]
  exact nfOnRealization_ι K n x (ULift.up w)

lemma toTopNormalForm_symm_apply (K : SSet.{u}) (p : NormalForm K) :
    (toTopNormalForm K).symm p = toTopObjMk p.2.1.val p.2.2.val := by
  dsimp only [toTopNormalForm, Equiv.symm_mk, Equiv.coe_fn_mk]

lemma toTopNormalForm_toTopObjMk_nonDegenerate (K : SSet.{u}) {n : ℕ}
    (y : K.nonDegenerate n) (w : StdSimplex ℝ (Fin (n + 1))) (hw : ∀ j, w.weights j ≠ 0) :
    toTopNormalForm K (toTopObjMk y.val w) = ⟨n, y, ⟨w, hw⟩⟩ :=
  (toTopNormalForm K).apply_symm_apply ⟨n, y, ⟨w, hw⟩⟩

lemma toTopObjMk_surjective (K : SSet.{u}) (z : |K|) :
    ∃ (n : ℕ) (x : K _⦋n⦌) (w : StdSimplex ℝ (Fin (n + 1))), toTopObjMk x w = z :=
  ⟨(toTopNormalForm K z).1, (toTopNormalForm K z).2.1.val, (toTopNormalForm K z).2.2.val,
    by rw [← toTopNormalForm_symm_apply, (toTopNormalForm K).symm_apply_apply]⟩

end NormalForm

/-! ### 2. Closed Embeddings of Subcomplexes, Preimages, Fibers, and Compact Support -/

section SubcomplexTopology

lemma mem_nonDegenerate_subcomplex_iff {K : SSet.{u}} (A : K.Subcomplex) {n : ℕ}
    (x : (A : SSet.{u}) _⦋n⦌) :
    x ∈ (A : SSet.{u}).nonDegenerate n ↔ x.val ∈ K.nonDegenerate n := by
  simp only [mem_nonDegenerate_iff_notMem_degenerate, not_iff_not]
  constructor
  · rintro ⟨m, hm, f, y, rfl⟩
    exact ⟨m, hm, f, y.val, rfl⟩
  · rintro ⟨m, hm, f, y, hy⟩
    have hf_epi : Epi (Limits.factorThruImage f) := inferInstance
    obtain ⟨s, hs⟩ :=
      @exists_section_of_epi (Limits.image f).len n (Limits.factorThruImage f) hf_epi
    have him_mem : K.map (Limits.image.ι f).op y ∈ A.obj (op (Limits.image f)) := by
      have h1 : K.map (Limits.factorThruImage f).op (K.map (Limits.image.ι f).op y) = x.val := by
        rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
          Limits.image.fac, hy]
      have h2 : K.map s.op (K.map (Limits.factorThruImage f).op (K.map (Limits.image.ι f).op y)) ∈
          A.obj (op (Limits.image f)) := A.map s.op (h1.symm ▸ x.property)
      rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
        hs, op_id, CategoryTheory.Functor.map_id, types_id_apply] at h2
      exact h2
    have hle : (Limits.image f).len ≤ m := by
      simpa using SimplexCategory.len_le_of_mono (Limits.image.ι f)
    have hlt : (Limits.image f).len < n := lt_of_le_of_lt hle hm
    refine ⟨(Limits.image f).len, hlt, Limits.factorThruImage f,
      ⟨K.map (Limits.image.ι f).op y, him_mem⟩, ?_⟩
    apply Subtype.ext
    change K.map (Limits.factorThruImage f).op (K.map (Limits.image.ι f).op y) = x.val
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      Limits.image.fac]
    exact hy

lemma mem_range_toTop_subcomplex_iff {K : SSet.{u}} (A : K.Subcomplex) (z : |K|) :
    z ∈ Set.range (toTop.map A.ι) ↔
      (toTopNormalForm K z).2.1.val ∈ A.obj (op ⦋(toTopNormalForm K z).1⦌) := by
  constructor
  · rintro ⟨a, rfl⟩
    rcases h : toTopNormalForm (A : SSet.{u}) a with ⟨n, y, ⟨w, hw⟩⟩
    have ha : a = toTopObjMk y.val w := by
      rw [← (toTopNormalForm (A : SSet.{u})).symm_apply_apply a, h]
      rfl
    have hyK : y.val.val ∈ K.nonDegenerate n :=
        (mem_nonDegenerate_subcomplex_iff A y.val).1 y.property
    have hmap : toTop.map A.ι a = toTopObjMk y.val.val w := by
      rw [ha, toTop_map_toTopObjMk]
      rfl
    have hnf : toTopNormalForm K (toTop.map A.ι a) = ⟨n, ⟨y.val.val, hyK⟩, ⟨w, hw⟩⟩ := by
      rw [hmap]
      exact toTopNormalForm_toTopObjMk_nonDegenerate K ⟨y.val.val, hyK⟩ w hw
    rw [hnf]
    exact y.val.property
  · intro hmem
    rcases h : toTopNormalForm K z with ⟨n, y, ⟨w, hw⟩⟩
    rw [h] at hmem
    refine ⟨toTopObjMk (X := A) ⟨y.val, hmem⟩ w, ?_⟩
    rw [toTop_map_toTopObjMk]
    have hz : z = toTopObjMk y.val w := by
      rw [← (toTopNormalForm K).symm_apply_apply z, h]
      rfl
    exact hz.symm

lemma toTop_map_ι_injective {K : SSet.{u}} (A : K.Subcomplex) :
    Function.Injective (toTop.map A.ι) := by
  intro a₁ a₂ h
  rcases h₁ : toTopNormalForm (A : SSet.{u}) a₁ with ⟨n₁, y₁, ⟨w₁, hw₁⟩⟩
  rcases h₂ : toTopNormalForm (A : SSet.{u}) a₂ with ⟨n₂, y₂, ⟨w₂, hw₂⟩⟩
  have ha₁ : a₁ = toTopObjMk y₁.val w₁ := by
    rw [← (toTopNormalForm (A : SSet.{u})).symm_apply_apply a₁, h₁]; rfl
  have ha₂ : a₂ = toTopObjMk y₂.val w₂ := by
    rw [← (toTopNormalForm (A : SSet.{u})).symm_apply_apply a₂, h₂]; rfl
  have hK₁ : toTopNormalForm K (toTop.map A.ι a₁) =
      ⟨n₁, ⟨y₁.val.val, (mem_nonDegenerate_subcomplex_iff A y₁.val).1 y₁.property⟩, ⟨w₁, hw₁⟩⟩ := by
    rw [ha₁, toTop_map_toTopObjMk]
    exact toTopNormalForm_toTopObjMk_nonDegenerate K
      ⟨y₁.val.val, (mem_nonDegenerate_subcomplex_iff A y₁.val).1 y₁.property⟩ w₁ hw₁
  have hK₂ : toTopNormalForm K (toTop.map A.ι a₂) =
      ⟨n₂, ⟨y₂.val.val, (mem_nonDegenerate_subcomplex_iff A y₂.val).1 y₂.property⟩, ⟨w₂, hw₂⟩⟩ := by
    rw [ha₂, toTop_map_toTopObjMk]
    exact toTopNormalForm_toTopObjMk_nonDegenerate K
      ⟨y₂.val.val, (mem_nonDegenerate_subcomplex_iff A y₂.val).1 y₂.property⟩ w₂ hw₂
  rw [h] at hK₁
  have heq := hK₁.symm.trans hK₂
  have hn : n₁ = n₂ := congrArg Sigma.fst heq
  subst hn
  have h2 := eq_of_heq (Sigma.mk.inj heq).2
  have hy_val : y₁.val.val = y₂.val.val := congrArg (fun p ↦ p.1.val) h2
  have hw_eq : w₁ = w₂ := congrArg (fun p ↦ p.2.val) h2
  have hy_eq : y₁ = y₂ := Subtype.ext (Subtype.ext hy_val)
  rw [ha₁, ha₂, hy_eq, hw_eq]

lemma isClosed_toTop_iff {K : SSet.{u}} {s : Set |K|} :
    IsClosed s ↔ ∀ (n : ℕ) (x : K _⦋n⦌), IsClosed (toTopObjMk x ⁻¹' s) := by
  rw [← (isQuotientMap_sigma_toTopObjMk K).isClosed_preimage, isClosed_sigma_iff]
  exact ⟨fun h n x ↦ h (S.mk x), fun h a ↦ h a.dim a.simplex⟩

lemma isOpen_toTop_iff {K : SSet.{u}} {s : Set |K|} :
    IsOpen s ↔ ∀ (n : ℕ) (x : K _⦋n⦌), IsOpen (toTopObjMk x ⁻¹' s) := by
  simp only [← isClosed_compl_iff, isClosed_toTop_iff, Set.preimage_compl]

lemma continuous_from_toTop_iff {K : SSet.{u}} {Z : Type*} [TopologicalSpace Z]
    {g : |K| → Z} :
    Continuous g ↔ ∀ (n : ℕ) (x : K _⦋n⦌), Continuous (g ∘ toTopObjMk x) := by
  constructor
  · intro hg n x
    exact hg.comp (continuous_toTopObjMk x)
  · intro h
    rw [continuous_def]
    intro U hU
    rw [isOpen_toTop_iff]
    intro n x
    exact (h n x).isOpen_preimage U hU

/-- The geometric realization of every subcomplex inclusion is a closed embedding. -/
theorem isClosedEmbedding_toTop_subcomplex {K : SSet.{u}} (A : K.Subcomplex) :
    IsClosedEmbedding (toTop.map A.ι) := by
  refine IsClosedEmbedding.of_continuous_injective_isClosedMap (toTop.map A.ι).hom.continuous
    (toTop_map_ι_injective A) ?_
  intro C hC
  rw [isClosed_toTop_iff]
  intro n x
  let ιS (S : { S : Finset (Fin (n + 1)) // S.Nonempty }) : ⦋S.val.card - 1⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.Hom.mk
      (S.val.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.2 S.property)).symm).toOrderHom
  have hEq : toTopObjMk x ⁻¹' (toTop.map A.ι '' C) =
      ⋃ (S : { S : Finset (Fin (n + 1)) // S.Nonempty })
        (hxS : K.map (ιS S).op x ∈ A.obj (op ⦋S.val.card - 1⦌)),
        StdSimplex.map (ιS S) '' (toTopObjMk (X := A) ⟨K.map (ιS S).op x, hxS⟩ ⁻¹' C) := by
    ext w
    simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion]
    constructor
    · rintro ⟨a, haC, ha⟩
      let S : { S : Finset (Fin (n + 1)) // S.Nonempty } := ⟨w.weights.support, support_nonempty w⟩
      have hmemA : (toTopNormalForm K (toTopObjMk x w)).2.1.val ∈ A.obj _ :=
        (mem_range_toTop_subcomplex_iff A _).1 ⟨a, ha⟩
      have hmap_mem : K.map (ιS S).op x ∈ A.obj (op ⦋S.val.card - 1⦌) := by
        change K.map (supportEmb w).op x ∈ A.obj (op ⦋supportDim w⦌)
        rw [toTopNormalForm_toTopObjMk] at hmemA
        obtain ⟨e, _, hy, _⟩ := nfRaw_spec K x w
        rw [hy]
        exact A.map e.op hmemA
      refine ⟨S, hmap_mem, supportWeights w, ?_, map_supportEmb_supportWeights w⟩
      have ha_eq : toTopObjMk (X := A) ⟨K.map (ιS S).op x, hmap_mem⟩ (supportWeights w) = a := by
        apply toTop_map_ι_injective A
        change toTop.map A.ι (toTopObjMk (X := A) ⟨K.map (supportEmb w).op x, hmap_mem⟩
          (supportWeights w)) = toTop.map A.ι a
        rw [toTop_map_toTopObjMk A.ι
          (x := (⟨K.map (supportEmb w).op x, hmap_mem⟩ : (A : SSet.{u}) _⦋supportDim w⦌))]
        change toTopObjMk (K.map (supportEmb w).op x) (supportWeights w) = toTop.map A.ι a
        rw [toTopObjMk_map, map_supportEmb_supportWeights, ha]
      rw [ha_eq]
      exact haC
    · rintro ⟨S, hxS, w₀, hw₀C, rfl⟩
      refine ⟨toTopObjMk (X := A) ⟨K.map (ιS S).op x, hxS⟩ w₀, hw₀C, ?_⟩
      rw [toTop_map_toTopObjMk A.ι
        (x := (⟨K.map (ιS S).op x, hxS⟩ : (A : SSet.{u}) _⦋S.val.card - 1⦌))]
      exact toTopObjMk_map (ιS S) x w₀
  rw [hEq]
  refine isClosed_iUnion_of_finite fun S ↦ isClosed_iUnion_of_finite fun hxS ↦ ?_
  have hcl : IsClosed (toTopObjMk (X := A) ⟨K.map (ιS S).op x, hxS⟩ ⁻¹' C) :=
    hC.preimage (continuous_toTopObjMk _)
  have hcomp : IsCompact (StdSimplex.map (ιS S) ''
      (toTopObjMk (X := A) ⟨K.map (ιS S).op x, hxS⟩ ⁻¹' C)) :=
    hcl.isCompact.image (StdSimplex.continuous_map ℝ _)
  exact hcomp.isClosed

/-- The preimage of the realization of a subcomplex `A` under `|p|` is the realization of
`A.preimage p`. -/
theorem toTop_preimage_subcomplex_eq_range {M B : SSet.{u}} (p : M ⟶ B) (A : B.Subcomplex) :
    (toTop.map p) ⁻¹' (Set.range (toTop.map A.ι)) = Set.range (toTop.map (A.preimage p).ι) := by
  ext z
  simp only [Set.mem_preimage]
  rw [mem_range_toTop_subcomplex_iff A, mem_range_toTop_subcomplex_iff (A.preimage p)]
  rcases h : toTopNormalForm M z with ⟨n, y, ⟨w, hw⟩⟩
  have hz : z = toTopObjMk y.val w := by
    rw [← (toTopNormalForm M).symm_apply_apply z, h]; rfl
  obtain ⟨m, e, he, b, hb⟩ := B.exists_nonDegenerate (p.app (op ⦋n⦌) y.val)
  have hnf : toTopNormalForm B (toTop.map p z) =
      ⟨m, b, ⟨StdSimplex.map e w, @weights_map_ne_zero_of_epi _ _ e he _ hw⟩⟩ := by
    rw [hz, toTop_map_toTopObjMk, toTopNormalForm_toTopObjMk]
    refine @nfRaw_eq_of_factor B n n m (p.app (op ⦋n⦌) y.val) w (𝟙 ⦋n⦌) inferInstance w hw
      (by simp) e he b (by simpa using hb)
  rw [hnf]
  change b.val ∈ A.obj (op ⦋m⦌) ↔ p.app (op ⦋n⦌) y.val ∈ A.obj (op ⦋n⦌)
  rw [hb]
  constructor
  · intro hbA
    exact A.map e.op hbA
  · intro hebA
    obtain ⟨s, hs⟩ := @exists_section_of_epi m n e he
    have h1 : B.map s.op (B.map e.op b.val) ∈ A.obj (op ⦋m⦌) := A.map s.op hebA
    rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← op_comp,
      hs, op_id, CategoryTheory.Functor.map_id, types_id_apply] at h1
    exact h1

lemma range_toTop_ofSimplex_zero {B : SSet.{u}} (b : B _⦋0⦌) :
    Set.range (toTop.map (Subcomplex.ofSimplex b).ι) = {toTopPoint b} := by
  ext z
  rw [mem_range_toTop_subcomplex_iff]
  rcases h : toTopNormalForm B z with ⟨n, y, ⟨w, hw⟩⟩
  have hz : z = toTopObjMk y.val w := by
    rw [← (toTopNormalForm B).symm_apply_apply z, h]; rfl
  have hpt : toTopPoint b = toTopObjMk b default := by
    have h0 : toTopPoint (stdSimplex.obj₀Equiv.{u}.symm 0) =
        toTopObjMk (stdSimplex.obj₀Equiv.{u}.symm 0) default :=
      (SimplexCategory.toTopHomeo ⦋0⦌).injective (Subsingleton.elim _ _)
    have hb : (yonedaEquiv.symm b).app (op ⦋0⦌) (stdSimplex.obj₀Equiv.{u}.symm 0) = b := by
      have h1 : stdSimplex.obj₀Equiv.{u}.symm (0 : Fin 1) =
          stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) := by
        apply stdSimplex.objEquiv.injective; ext j; fin_cases j; rfl
      rw [h1, SSet.yonedaEquiv_symm_app_objEquiv_symm, op_id, CategoryTheory.Functor.map_id,
        types_id_apply]
    rw [← hb, ← toTop_map_toTopPoint, ← toTop_map_toTopObjMk, h0]
  constructor
  · intro hmem
    obtain ⟨θ, hθ⟩ := (Subcomplex.mem_ofSimplex_obj_iff b y.val).1 hmem
    have hθ_epi : Epi θ :=
      (SimplexCategory.epi_iff_surjective (f := θ)).2
        (fun j ↦ ⟨0, (Fin.eq_zero _).trans (Fin.eq_zero j).symm⟩)
    have hdim : n = 0 :=
      @unique_nonDegenerate_dim _ _ _ n 0 (𝟙 ⦋n⦌) inferInstance y (by simp) θ hθ_epi
        ⟨b, by simp⟩ hθ.symm
    subst hdim
    have hyb : y.val = b := by
      have h1 := @unique_nonDegenerate_simplex _ _ _ 0 (𝟙 ⦋0⦌) inferInstance y (by simp) θ
        ⟨b, by simp⟩ hθ.symm
      exact congrArg Subtype.val h1
    rw [Set.mem_singleton_iff, hz, hpt, hyb, Subsingleton.elim w default]
  · intro hzeq
    rw [Set.mem_singleton_iff] at hzeq
    have hnf_pt : toTopNormalForm B (toTopPoint b) =
        ⟨0, ⟨b, by simp⟩, ⟨default, fun j ↦ by
          have := (default : StdSimplex ℝ (Fin 1)).total_of_fintype
          rw [Fin.sum_univ_one] at this
          rw [Fin.eq_zero j, this]
          exact one_ne_zero⟩⟩ := by
      rw [hpt]
      exact toTopNormalForm_toTopObjMk_nonDegenerate B ⟨b, by simp⟩ default _
    rw [hzeq, hnf_pt] at h
    cases h
    exact Subcomplex.mem_ofSimplex_obj b

/-- The geometric realization of the simplicial fiber `SSet.fiber p b` is homeomorphic to the
topological fiber `(toTop.map p) ⁻¹' {toTopPoint b}`. -/
noncomputable def toTopFiberHomeo {M B : SSet.{u}} (p : M ⟶ B) (b : B _⦋0⦌) :
    |(fiber p b : SSet.{u})| ≃ₜ (toTop.map p).fiber (toTopPoint b) := by
  have hfib_eq : fiber p b = (Subcomplex.ofSimplex b).preimage p := by
    ext n x
    rw [mem_fiber_iff, Subcomplex.preimage_obj, Set.mem_preimage,
      Subcomplex.mem_ofSimplex₀_obj_iff]
  have hpre : (toTop.map p) ⁻¹' {toTopPoint b} = Set.range (toTop.map (fiber p b).ι) := by
    rw [← range_toTop_ofSimplex_zero b, toTop_preimage_subcomplex_eq_range, ← hfib_eq]
  exact (isClosedEmbedding_toTop_subcomplex (fiber p b)).isEmbedding.toHomeomorph.trans
    (Homeomorph.setCongr hpre.symm)

@[simp]
lemma toTopFiberHomeo_apply_coe {M B : SSet.{u}} (p : M ⟶ B) (b : B _⦋0⦌)
    (x : |(fiber p b : SSet.{u})|) :
    (toTopFiberHomeo p b x).val = toTop.map (fiber p b).ι x := by
  dsimp [toTopFiberHomeo]
  rfl

private lemma isClosed_preimage_singleton_toTopObjMk {K : SSet.{u}} {n : ℕ} (x : K _⦋n⦌)
    (p : |K|) : IsClosed (toTopObjMk x ⁻¹' {p}) := by
  rcases hp : toTopNormalForm K p with ⟨d, y, ⟨wy, hwy⟩⟩
  have hp_eq : p = toTopObjMk y.val wy := by
    rw [← (toTopNormalForm K).symm_apply_apply p, hp]; rfl
  let ιS (S : { S : Finset (Fin (n + 1)) // S.Nonempty }) : ⦋S.val.card - 1⦌ ⟶ ⦋n⦌ :=
    SimplexCategory.Hom.mk
      (S.val.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.2 S.property)).symm).toOrderHom
  let piece (S : { S : Finset (Fin (n + 1)) // S.Nonempty })
      (e : ⦋S.val.card - 1⦌ ⟶ ⦋d⦌) : Set (StdSimplex ℝ (Fin (n + 1))) :=
    (⋂ i ∈ (S.val : Set (Fin (n + 1)))ᶜ, { w | w.weights i = 0 }) ∩
      ⋂ k : Fin (d + 1),
        { w | ∑ j ∈ Finset.univ.filter (fun j : Fin (S.val.card - 1 + 1) ↦ e.toOrderHom j = k),
            w.weights ((ιS S).toOrderHom j) = wy.weights k }
  have hEq : toTopObjMk x ⁻¹' {p} =
      ⋃ (S : { S : Finset (Fin (n + 1)) // S.Nonempty })
        (e : ⦋S.val.card - 1⦌ ⟶ ⦋d⦌)
        (_ : K.map (ιS S).op x = K.map e.op y.val), piece S e := by
    ext w
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_iUnion, piece, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_compl_iff, Finset.mem_coe, Set.mem_ofPred_eq]
    constructor
    · intro hw
      let S : { S : Finset (Fin (n + 1)) // S.Nonempty } := ⟨w.weights.support, support_nonempty w⟩
      have hnf := congrArg (toTopNormalForm K) hw
      rw [toTopNormalForm_toTopObjMk, hp] at hnf
      have hspec := nfRaw_spec K x w
      rw [hnf] at hspec
      dsimp only at hspec
      obtain ⟨e, _, hy', hw'⟩ := hspec
      refine ⟨S, e, hy', fun i hi ↦ by simpa [S] using hi, fun k ↦ ?_⟩
      have hterm : ∀ j : Fin (S.val.card - 1 + 1),
          w.weights ((ιS S).toOrderHom j) = (supportWeights w).weights j := fun j ↦
        (StdSimplex.weights_comap_apply w _ j).symm
      simp_rw [hterm]
      rw [hw']
      exact (StdSimplex.weights_map_apply e (supportWeights w) k).symm
    · rintro ⟨S, e, heq, ⟨hzero, hsum⟩⟩
      have hsupp : (w.weights.support : Set (Fin (n + 1))) ⊆ Set.range (ιS S).toOrderHom := by
        intro i hi
        have hiS : i ∈ S.val := by
          by_contra hni
          exact Finsupp.mem_support_iff.1 hi (hzero i hni)
        rw [show Set.range (ιS S).toOrderHom = (S.val : Set (Fin (n + 1))) from
          Finset.range_orderEmbOfFin S.val (Nat.sub_add_cancel (Finset.card_pos.2 S.property)).symm]
        exact hiS
      have hι_inj : Function.Injective (ιS S).toOrderHom :=
        (S.val.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.2 S.property)).symm).injective
      have hι_bij := bijOn_preimage_support hι_inj w hsupp
      let w₀ : StdSimplex ℝ (Fin (S.val.card - 1 + 1)) := StdSimplex.comap w hι_bij
      have hw₀_map : StdSimplex.map (ιS S) w₀ = w := StdSimplex.map_comap w hι_bij
      have he_map : StdSimplex.map e w₀ = wy := by
        apply StdSimplex.weights_inj.1
        ext k
        rw [StdSimplex.weights_map_apply]
        have hterm : ∀ i : Fin (S.val.card - 1 + 1),
            w₀.weights i = w.weights ((ιS S).toOrderHom i) := fun i ↦
          StdSimplex.weights_comap_apply w hι_bij i
        simp_rw [hterm]
        exact hsum k
      rw [← hw₀_map, ← toTopObjMk_map (ιS S) x w₀, heq, toTopObjMk_map, he_map, hp_eq]
  rw [hEq]
  refine isClosed_iUnion_of_finite fun S ↦ isClosed_iUnion_of_finite fun e ↦
    isClosed_iUnion_of_finite fun _ ↦ ?_
  refine (isClosed_biInter fun i _ ↦ isClosed_eq (StdSimplex.continuous_weights_apply ℝ i)
    continuous_const).inter ?_
  refine isClosed_iInter fun k ↦ isClosed_eq ?_ continuous_const
  fun_prop

private lemma eq_of_ofSimplex_mono_image_eq {K : SSet.{u}} {n₁ n₂ d : ℕ}
    {c : K _⦋d⦌} {x₁ : K _⦋n₁⦌} {x₂ : K _⦋n₂⦌}
    (θ₁ : ⦋n₁⦌ ⟶ ⦋d⦌) [Mono θ₁] (θ₂ : ⦋n₂⦌ ⟶ ⦋d⦌) [Mono θ₂]
    (h₁ : K.map θ₁.op c = x₁) (h₂ : K.map θ₂.op c = x₂)
    (himg : Finset.univ.image θ₁.toOrderHom = Finset.univ.image θ₂.toOrderHom) :
    (⟨n₁, x₁⟩ : Σ n : ℕ, K _⦋n⦌) = ⟨n₂, x₂⟩ := by
  have hrange : Set.range θ₁.toOrderHom = Set.range θ₂.toOrderHom := by
    simpa only [Finset.coe_image, Finset.coe_univ, Set.image_univ] using
      congrArg (fun s : Finset (Fin (d + 1)) ↦ (s : Set (Fin (d + 1)))) himg
  obtain ⟨hdim, hθeq⟩ := mono_range_eq_imp_eq θ₁ θ₂ hrange
  subst hdim
  rw [eqToHom_refl, Category.id_comp] at hθeq
  have hx : x₁ = x₂ :=
    h₁.symm.trans ((congrArg (fun φ : ⦋n₁⦌ ⟶ ⦋d⦌ ↦ K.map φ.op c) hθeq).trans h₂)
  subst hx
  rfl

/-- Every compact subset of `|K|` is contained in the geometric realization of a finite
subcomplex of `K`. -/
theorem exists_finite_subcomplex_of_isCompact (K : SSet.{u}) {S : Set |K|} (hS : IsCompact S) :
    ∃ A : K.Subcomplex, Finite (Σ n : ℕ, (A : SSet.{u}).nonDegenerate n) ∧
      S ⊆ Set.range (toTop.map A.ι) := by
  let C : Set (Σ n : ℕ, K.nonDegenerate n) :=
    { c | ∃ w : StdSimplex ℝ (Fin (c.1 + 1)), (∀ j, w.weights j ≠ 0) ∧ toTopObjMk c.2.val w ∈ S }
  have hC_fin : C.Finite := by
    let pick (c : C) : |K| :=
      toTopObjMk c.val.2.val (Classical.choose c.property)
    have hpick_mem (c : C) : pick c ∈ S := (Classical.choose_spec c.property).2
    have hpick_nf (c : C) :
        toTopNormalForm K (pick c) =
          ⟨c.val.1, c.val.2, ⟨Classical.choose c.property, (Classical.choose_spec c.property).1⟩⟩ :=
      toTopNormalForm_toTopObjMk_nonDegenerate K c.val.2 _ _
    have hpick_inj : Function.Injective pick := by
      intro c₁ c₂ h
      have hnf := congrArg (fun p : NormalForm K ↦ (⟨p.1, p.2.1⟩ : Σ k, K.nonDegenerate k))
        (congrArg (toTopNormalForm K) h)
      rw [hpick_nf c₁, hpick_nf c₂] at hnf
      exact Subtype.ext hnf
    have hD_closed : ∀ T : Set C, IsClosed (pick '' T) := by
      intro T
      rw [isClosed_toTop_iff]
      intro m x
      let ιF (F : { F : Finset (Fin (m + 1)) // F.Nonempty }) : ⦋F.val.card - 1⦌ ⟶ ⦋m⦌ :=
        SimplexCategory.Hom.mk
          (F.val.orderEmbOfFin (Nat.sub_add_cancel (Finset.card_pos.2 F.property)).symm).toOrderHom
      let faceCell (F : { F : Finset (Fin (m + 1)) // F.Nonempty }) :
          Σ k : ℕ, K.nonDegenerate k :=
        let h := K.exists_nonDegenerate (K.map (ιF F).op x)
        let r := Classical.choose h
        let h1 := Classical.choose_spec h
        let h2 := Classical.choose_spec h1
        let h3 := Classical.choose_spec h2
        ⟨r, Classical.choose h3⟩
      have hpre_eq : toTopObjMk x ⁻¹' (pick '' T) =
          ⋃ (F : { F : Finset (Fin (m + 1)) // F.Nonempty })
            (c : C) (_ : c ∈ T) (_ : c.val = faceCell F),
            toTopObjMk x ⁻¹' {pick c} := by
        ext w
        simp only [Set.mem_preimage, Set.mem_image, Set.mem_iUnion, Set.mem_singleton_iff]
        constructor
        · rintro ⟨c, hcT, hcw⟩
          let F : { F : Finset (Fin (m + 1)) // F.Nonempty } :=
            ⟨w.weights.support, support_nonempty w⟩
          refine ⟨F, c, hcT, ?_, hcw.symm⟩
          have hnf := congrArg (fun p : NormalForm K ↦ (⟨p.1, p.2.1⟩ : Σ k, K.nonDegenerate k))
            (congrArg (toTopNormalForm K) hcw)
          rw [hpick_nf c, toTopNormalForm_toTopObjMk] at hnf
          exact hnf
        · rintro ⟨_, c, hcT, _, hw⟩
          exact ⟨c, hcT, hw.symm⟩
      rw [hpre_eq]
      refine isClosed_iUnion_of_finite fun F ↦ ?_
      have hsub : Subsingleton { c : C // c.val = faceCell F } :=
        ⟨fun a b ↦ Subtype.ext (Subtype.ext (a.property.trans b.property.symm))⟩
      have hrewrite :
          (⋃ (c : C) (_ : c ∈ T) (_ : c.val = faceCell F), toTopObjMk x ⁻¹' {pick c}) =
          ⋃ (a : { c : C // c.val = faceCell F }) (_ : a.val ∈ T),
            toTopObjMk x ⁻¹' {pick a.val} := by
        ext w
        simp only [Set.mem_iUnion]
        exact ⟨fun ⟨c, hcT, hcf, hw⟩ ↦ ⟨⟨c, hcf⟩, hcT, hw⟩,
          fun ⟨a, haT, hw⟩ ↦ ⟨a.val, haT, a.property, hw⟩⟩
      rw [hrewrite]
      exact isClosed_iUnion_of_finite fun a ↦ isClosed_iUnion_of_finite fun _ ↦
        isClosed_preimage_singleton_toTopObjMk x (pick a.val)
    have hcomp_range : IsCompact (Set.range pick) :=
      hS.of_isClosed_subset (by simpa using hD_closed Set.univ)
        (by rintro _ ⟨c, rfl⟩; exact hpick_mem c)
    have hopen_single : ∀ c : C, IsOpen ((pick '' {c}ᶜ)ᶜ) := fun c ↦
      (hD_closed {c}ᶜ).isOpen_compl
    have hcov : Set.range pick ⊆ ⋃ c : C, (pick '' {c}ᶜ)ᶜ := by
      rintro _ ⟨c, rfl⟩
      refine Set.mem_iUnion.2 ⟨c, ?_⟩
      rintro ⟨c', hc', heq⟩
      exact hc' (Set.mem_singleton_iff.2 (hpick_inj heq))
    obtain ⟨t, ht⟩ := hcomp_range.elim_finite_subcover (fun c : C ↦ (pick '' {c}ᶜ)ᶜ)
      hopen_single hcov
    have hfinC : Finite C := by
      refine Finite.of_injective (f := fun c : C ↦ (⟨c, by
        have hmem := ht (Set.mem_range_self c)
        simp only [Set.mem_iUnion] at hmem
        obtain ⟨c', hc't, hc'⟩ := hmem
        have hcc' : c = c' := by
          by_contra hne
          exact hc' ⟨c, hne, rfl⟩
        exact hcc' ▸ hc't⟩ : t)) (fun a b h ↦ by simpa using congrArg Subtype.val h)
    exact Set.finite_coe_iff.1 hfinC
  let A : K.Subcomplex := ⨆ c ∈ hC_fin.toFinset, Subcomplex.ofSimplex c.2.val
  have hS_sub : S ⊆ Set.range (toTop.map A.ι) := by
    intro z hzS
    rw [mem_range_toTop_subcomplex_iff]
    rcases hnf : toTopNormalForm K z with ⟨n, y, ⟨w, hw⟩⟩
    have hz : z = toTopObjMk y.val w := by
      rw [← (toTopNormalForm K).symm_apply_apply z, hnf]; rfl
    have hcC : (⟨n, y⟩ : Σ k, K.nonDegenerate k) ∈ hC_fin.toFinset :=
      (Set.Finite.mem_toFinset hC_fin).2 ⟨w, hw, hz ▸ hzS⟩
    have hle : Subcomplex.ofSimplex y.val ≤ A := le_biSup (fun c : Σ k, K.nonDegenerate k ↦
      Subcomplex.ofSimplex c.2.val) hcC
    exact hle (op ⦋n⦌) (Subcomplex.mem_ofSimplex_obj y.val)
  have hA_fin : Finite (Σ n : ℕ, (A : SSet.{u}).nonDegenerate n) := by
    let idxType := Σ (c : hC_fin.toFinset), { S : Finset (Fin (c.val.1 + 1)) // S.Nonempty }
    have hidx_fin : Finite idxType := inferInstance
    let decode (a : Σ n : ℕ, (A : SSet.{u}).nonDegenerate n) : idxType := by
      have hmem : a.2.val.val ∈ A.obj (op ⦋a.1⦌) := a.2.val.property
      simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
      let c0 := Classical.choose hmem
      let hc0 := Classical.choose_spec hmem
      let hc0_mem : c0 ∈ hC_fin.toFinset := Classical.choose hc0
      let hof := Classical.choose_spec hc0
      let hθ := (Subcomplex.mem_ofSimplex_obj_iff c0.2.val a.2.val.val).1 hof
      let θ : ⦋a.1⦌ ⟶ ⦋c0.1⦌ := Classical.choose hθ
      exact ⟨⟨c0, hc0_mem⟩, ⟨Finset.univ.image θ.toOrderHom, Finset.univ_nonempty.image _⟩⟩
    have hdecode_spec : ∀ a : Σ n : ℕ, (A : SSet.{u}).nonDegenerate n,
        ∃ (θ : ⦋a.1⦌ ⟶ ⦋(decode a).1.val.1⦌), Mono θ ∧
          K.map θ.op (decode a).1.val.2.val = a.2.val.val ∧
          Finset.univ.image θ.toOrderHom = (decode a).2.val := by
      intro a
      have hmem : a.2.val.val ∈ A.obj (op ⦋a.1⦌) := a.2.val.property
      simp only [A, Subfunctor.iSup_obj, Set.mem_iUnion] at hmem
      let c0 := Classical.choose hmem
      let hc0 := Classical.choose_spec hmem
      let hθ := (Subcomplex.mem_ofSimplex_obj_iff c0.2.val a.2.val.val).1
          (Classical.choose_spec hc0)
      let θ : ⦋a.1⦌ ⟶ ⦋c0.1⦌ := Classical.choose hθ
      have hθ_eq : K.map θ.op c0.2.val = a.2.val.val := Classical.choose_spec hθ
      have hmono : Mono θ :=
        K.mono_of_nonDegenerate ⟨a.2.val.val,
            (mem_nonDegenerate_subcomplex_iff A a.2.val).1 a.2.property⟩
          θ c0.2.val hθ_eq
      exact ⟨θ, hmono, hθ_eq, rfl⟩
    refine @Finite.of_injective _ _ hidx_fin decode ?_
    intro a₁ a₂ heq
    obtain ⟨θ₁, hm₁, h₁, hi₁⟩ := hdecode_spec a₁
    obtain ⟨θ₂, hm₂, h₂, hi₂⟩ := hdecode_spec a₂
    have hsame : (⟨a₁.1, a₁.2.val.val⟩ : Σ n : ℕ, K _⦋n⦌) = ⟨a₂.1, a₂.2.val.val⟩ := by
      revert θ₂ hm₂ h₂ hi₂
      rw [← heq]
      intro θ₂ hm₂ h₂ hi₂
      exact @eq_of_ofSimplex_mono_image_eq K a₁.1 a₂.1 (decode a₁).1.val.1 (decode a₁).1.val.2.val
        a₁.2.val.val a₂.2.val.val θ₁ hm₁ θ₂ hm₂ h₁ h₂ (hi₁.trans hi₂.symm)
    rcases a₁ with ⟨n₁, ⟨⟨x₁, hx₁⟩, hnd₁⟩⟩
    rcases a₂ with ⟨n₂, ⟨⟨x₂, hx₂⟩, hnd₂⟩⟩
    dsimp only at hsame
    cases hsame
    rfl
  exact ⟨A, hA_fin, hS_sub⟩

end SubcomplexTopology

end SSet
