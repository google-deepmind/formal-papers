module

public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.Basic

import PaperLib.AlgebraicGeometry.ProjectiveSpectrum.Saturation

/-!
# Partial Projective Functoriality and Radical-Irrelevant Global Morphisms

Let `f : 𝒜 →+*ᵍ ℬ` be a degree-preserving homomorphism of `ℕ`-graded commutative rings. Pulling
back a relevant homogeneous prime ideal `q ∈ ProjectiveSpectrum ℬ` along `f` yields a relevant
homogeneous prime ideal of `A` if and only if `𝒜₊` is not contained in `f⁻¹(q)`. This module
constructs the Zariski open domain `G(f) = Proj ℬ \ V₊(f(𝒜₊) B)`, the continuous pullback map
`ProjectiveSpectrum.partialComap`, the partial morphism of schemes
`Proj.partialMap f : (Proj.domainOpen f).toScheme ⟶ Proj 𝒜`, and its global extension
`Proj.mapOfIrrelevantLERadical f : Proj ℬ ⟶ Proj 𝒜` whenever `ℬ₊ ≤ √(f(𝒜₊) B)`.

Over `ℚ`, the standard polynomial variable inclusion `ψ : ℚ[X₀, X₁] ↪ ℚ[X₀, X₁, X₂]` exhibits a
nonempty proper domain open `⊥ < G(ψ) < ⊤` representing linear projection from `[0 : 0 : 1]`.

## Main declarations

- `ProjectiveSpectrum.domainOpen`, `AlgebraicGeometry.Proj.domainOpen`: the Zariski open domain
  `G(f) = Proj ℬ \ V₊(f(𝒜₊) B)` of a graded ring homomorphism `f : 𝒜 →+*ᵍ ℬ`.
- `ProjectiveSpectrum.partialComap`: the continuous pullback map `G(f) → ProjectiveSpectrum 𝒜`.
- `AlgebraicGeometry.Proj.partialMap`, `AlgebraicGeometry.Proj.mapOfIrrelevantLERadical`: the
  partial projective morphism `(Proj.domainOpen f).toScheme ⟶ Proj 𝒜` and its global extension.
- `AlgebraicGeometry.Proj.domainOpen_eq_top_iff`,
  `AlgebraicGeometry.Proj.mapOfIrrelevantLERadical_eq_map`,
  `AlgebraicGeometry.Proj.partialMap_comp`, `AlgebraicGeometry.Proj.mapOfIrrelevantLERadical_comp`:
  global-domain criterion, chart and `toSpecZero` compatibilities, and functoriality laws.
- `AlgebraicGeometry.Proj.mvPolyCastSuccHom`,
  `AlgebraicGeometry.Proj.nontrivial_proj_mvPoly_fin3_rat`,
  `AlgebraicGeometry.Proj.bot_lt_domainOpen_mvPolyCastSuccHom_and_lt_top`: `[Nontrivial]` and
  separation witnesses over `ℚ` with `⊥ < G(ψ) < ⊤`.
-/

public section

open CategoryTheory Limits AlgebraicGeometry HomogeneousLocalization TopologicalSpace DirectSum

universe u

/-! ### Topological Domain Open and Continuous Point Map -/

namespace ProjectiveSpectrum

section Topology

variable {A B C σ τ ψ : Type*} [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ψ C] [AddSubgroupClass ψ C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ψ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- The Zariski open domain `G(f) = Proj ℬ \ V₊(f(𝒜₊) B)` of a graded ring homomorphism
`f : 𝒜 →+*ᵍ ℬ`, consisting of all relevant homogeneous primes `q` of `B` whose contraction
`f⁻¹(q)` does not contain the irrelevant ideal `𝒜₊`. -/
@[expose]
def domainOpen (f : 𝒜 →+*ᵍ ℬ) : Opens (ProjectiveSpectrum ℬ) where
  carrier := (zeroLocus ℬ ((HomogeneousIdeal.irrelevant 𝒜).map f : Set B))ᶜ
  is_open' := (isClosed_zeroLocus ℬ _).isOpen_compl

/-- Definitional unfolding of the carrier of `ProjectiveSpectrum.domainOpen`. -/
theorem domainOpen_def (f : 𝒜 →+*ᵍ ℬ) :
    (domainOpen f : Set (ProjectiveSpectrum ℬ)) =
      (zeroLocus ℬ ((HomogeneousIdeal.irrelevant 𝒜).map f : Set B))ᶜ := rfl

/-- Membership characterization for `ProjectiveSpectrum.domainOpen`. -/
@[grind =]
theorem mem_domainOpen_iff (f : 𝒜 →+*ᵍ ℬ) (q : ProjectiveSpectrum ℬ) :
    q ∈ domainOpen f ↔ ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ q.asHomogeneousIdeal.comap f := by
  change ¬ (((HomogeneousIdeal.irrelevant 𝒜).map f : HomogeneousIdeal ℬ) : Set B) ⊆
    q.asHomogeneousIdeal ↔ _
  rw [SetLike.coe_subset_coe, HomogeneousIdeal.map_le_iff_le_comap]

/-- A point `q ∈ ProjectiveSpectrum ℬ` belongs to `domainOpen f` iff `q` omits `f a` for some
homogeneous element `a ∈ 𝒜 d` of positive degree `d > 0`. -/
theorem mem_domainOpen_iff_exists (f : 𝒜 →+*ᵍ ℬ) (q : ProjectiveSpectrum ℬ) :
    q ∈ domainOpen f ↔ ∃ d > 0, ∃ a ∈ 𝒜 d, f a ∉ q.asHomogeneousIdeal := by
  rw [mem_domainOpen_iff, HomogeneousIdeal.irrelevant_le]
  push Not
  simp only [not_le_iff_exists_mem_notMem]
  rfl

/-- Every standard basic open `D₊(f a)` (`a ∈ 𝒜 d`, `d > 0`) lies inside `domainOpen f`. -/
theorem basicOpen_le_domainOpen (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {a : A} (ha : a ∈ 𝒜 d) :
    basicOpen ℬ (f a) ≤ domainOpen f := fun q hq ↦
  (mem_domainOpen_iff_exists f q).mpr ⟨d, hd, a, ha, hq⟩

/-- `domainOpen f` is the union of `basicOpen ℬ (f a)` over all `d > 0` and `a ∈ 𝒜 d`. -/
theorem domainOpen_eq_iSup_basicOpen (f : 𝒜 →+*ᵍ ℬ) :
    domainOpen f = ⨆ (d : ℕ+) (a : 𝒜 d), basicOpen ℬ (f a) := by
  ext q
  simp only [Opens.coe_iSup, Set.mem_iUnion, SetLike.mem_coe, mem_basicOpen,
    mem_domainOpen_iff_exists, Subtype.exists]
  exact ⟨fun ⟨d, hd, a, ha, hfa⟩ ↦ ⟨⟨d, hd⟩, a, ha, hfa⟩,
    fun ⟨d, a, ha, hfa⟩ ↦ ⟨d.val, d.property, a, ha, hfa⟩⟩

/-- **Global-domain criterion (topological form).** `domainOpen f = ⊤` iff
`ℬ₊ ≤ ((𝒜₊).map f).radical`. -/
theorem domainOpen_eq_top_iff (f : 𝒜 →+*ᵍ ℬ) :
    domainOpen f = ⊤ ↔
      HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical := by
  constructor
  · intro h
    rw [HomogeneousIdeal.irrelevant_le]
    intro d hd b hb
    apply mem_radical_of_zeroLocus_subset ((HomogeneousIdeal.irrelevant 𝒜).map f).isHomogeneous
      (HomogeneousIdeal.mem_irrelevant_of_mem ℬ hd hb)
    intro q hq
    have hqtop : q ∈ domainOpen f := by rw [h]; trivial
    exact False.elim ((Set.mem_compl_iff _ _).mp hqtop hq)
  · intro h
    ext q
    simp only [Opens.coe_top, Set.mem_univ, iff_true, SetLike.mem_coe,
      mem_domainOpen_iff, ← HomogeneousIdeal.map_le_iff_le_comap]
    intro hle
    have hle' : ((HomogeneousIdeal.irrelevant 𝒜).map f).toIdeal ≤ q.asHomogeneousIdeal.toIdeal :=
      hle
    exact q.not_irrelevant_le (h.trans (q.isPrime.radical_le_iff.mpr hle'))

variable (𝒜) in
/-- The open domain of the identity graded ring homomorphism is the whole space `⊤`. -/
@[simp, grind =]
theorem domainOpen_id : domainOpen (GradedRingHom.id 𝒜) = ⊤ := by
  rw [domainOpen_eq_top_iff, HomogeneousIdeal.map_id]
  exact fun _ hx ↦ Ideal.le_radical hx

/-- For composable graded ring homomorphisms `f` and `g`, `domainOpen (g.comp f) ≤ domainOpen g`. -/
theorem domainOpen_comp_le (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) :
    domainOpen (g.comp f) ≤ domainOpen g := fun r hr ↦ by
  obtain ⟨d, hd, a, ha, hgfa⟩ := (mem_domainOpen_iff_exists (g.comp f) r).mp hr
  exact (mem_domainOpen_iff_exists g r).mpr ⟨d, hd, f a, Graded.map_mem f ha, hgfa⟩

/-- The continuous map `G(f) → ProjectiveSpectrum 𝒜` sending `q ∈ domainOpen f` to
`q.1.asHomogeneousIdeal.comap f`. -/
@[expose]
def partialComap (f : 𝒜 →+*ᵍ ℬ) : C(domainOpen f, ProjectiveSpectrum 𝒜) where
  toFun q := ⟨q.val.asHomogeneousIdeal.comap f, q.val.isPrime.comap f.toRingHom,
    (mem_domainOpen_iff f q.val).mp q.property⟩
  continuous_toFun := by
    rw [(isTopologicalBasis_basic_opens 𝒜).continuous_iff]
    rintro _ ⟨a, rfl⟩
    exact (basicOpen ℬ (f a)).isOpen.preimage continuous_subtypeVal

/-- Definitional unfolding of `ProjectiveSpectrum.partialComap`. -/
theorem partialComap_def (f : 𝒜 →+*ᵍ ℬ) (q : domainOpen f) :
    partialComap f q = ⟨q.val.asHomogeneousIdeal.comap f, q.val.isPrime.comap f.toRingHom,
      (mem_domainOpen_iff f q.val).mp q.property⟩ := rfl

/-- The underlying homogeneous ideal of `partialComap f q` is `q.1.asHomogeneousIdeal.comap f`. -/
@[simp, grind =]
theorem partialComap_asHomogeneousIdeal (f : 𝒜 →+*ᵍ ℬ) (q : domainOpen f) :
    (partialComap f q).asHomogeneousIdeal = q.val.asHomogeneousIdeal.comap f := rfl

/-- Membership in `(partialComap f q).asHomogeneousIdeal` is membership of `f a` in `q`. -/
theorem mem_partialComap_asHomogeneousIdeal_iff (f : 𝒜 →+*ᵍ ℬ) (q : domainOpen f) (a : A) :
    a ∈ (partialComap f q).asHomogeneousIdeal ↔ f a ∈ q.val.asHomogeneousIdeal := Iff.rfl

/-- `partialComap` of the identity graded ring homomorphism is the subtype inclusion. -/
@[simp]
theorem partialComap_id_apply (q : domainOpen (GradedRingHom.id 𝒜)) :
    partialComap (GradedRingHom.id 𝒜) q = q.val := by ext1; rfl

end Topology

end ProjectiveSpectrum

/-! ### Partial and Global Projective Morphisms of Schemes -/

namespace AlgebraicGeometry.Proj

section PartialMap

variable {A B C σ τ ψ : Type u} [CommRing A] [CommRing B] [CommRing C]
  [SetLike σ A] [AddSubgroupClass σ A] [SetLike τ B] [AddSubgroupClass τ B]
  [SetLike ψ C] [AddSubgroupClass ψ C]
  {𝒜 : ℕ → σ} {ℬ : ℕ → τ} {𝒞 : ℕ → ψ} [GradedRing 𝒜] [GradedRing ℬ] [GradedRing 𝒞]

/-- The Zariski open domain `G(f) = Proj ℬ \ V₊(f(𝒜₊) B)` viewed as an open subset of `Proj ℬ`. -/
@[expose]
def domainOpen (f : 𝒜 →+*ᵍ ℬ) : (Proj ℬ).Opens := ProjectiveSpectrum.domainOpen f

/-- Definitional unfolding of `Proj.domainOpen`. -/
theorem domainOpen_def (f : 𝒜 →+*ᵍ ℬ) : domainOpen f = ProjectiveSpectrum.domainOpen f := rfl

/-- Membership characterization for `Proj.domainOpen`. -/
@[grind =]
theorem mem_domainOpen_iff (f : 𝒜 →+*ᵍ ℬ) (q : Proj ℬ) :
    q ∈ domainOpen f ↔ ¬ HomogeneousIdeal.irrelevant 𝒜 ≤ q.asHomogeneousIdeal.comap f :=
  ProjectiveSpectrum.mem_domainOpen_iff f q

/-- Membership in `Proj.domainOpen f` witnessed by `a ∈ 𝒜 d` (`d > 0`) with `f a ∉ q`. -/
theorem mem_domainOpen_iff_exists (f : 𝒜 →+*ᵍ ℬ) (q : Proj ℬ) :
    q ∈ domainOpen f ↔ ∃ d > 0, ∃ a ∈ 𝒜 d, f a ∉ q.asHomogeneousIdeal :=
  ProjectiveSpectrum.mem_domainOpen_iff_exists f q

/-- Every standard chart `D₊(f a)` (`a ∈ 𝒜 d`, `d > 0`) lies inside `Proj.domainOpen f`. -/
theorem basicOpen_le_domainOpen (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) {a : A} (ha : a ∈ 𝒜 d) :
    basicOpen ℬ (f a) ≤ domainOpen f := ProjectiveSpectrum.basicOpen_le_domainOpen f hd ha

/-- `Proj.domainOpen f` is the supremum of `Proj.basicOpen ℬ (f a)` over `d : ℕ+` and `a : 𝒜 d`. -/
theorem domainOpen_eq_iSup_basicOpen (f : 𝒜 →+*ᵍ ℬ) :
    domainOpen f = ⨆ (d : ℕ+) (a : 𝒜 d), basicOpen ℬ (f a) :=
  ProjectiveSpectrum.domainOpen_eq_iSup_basicOpen f

/-- **Global-domain criterion.** `Proj.domainOpen f = ⊤` iff `ℬ₊ ≤ ((𝒜₊).map f).radical`. -/
theorem domainOpen_eq_top_iff (f : 𝒜 →+*ᵍ ℬ) :
    domainOpen f = ⊤ ↔
      HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical :=
  ProjectiveSpectrum.domainOpen_eq_top_iff f

variable (𝒜) in
/-- The open domain of the identity graded ring homomorphism on `Proj 𝒜` is `⊤`. -/
@[simp, grind =]
theorem domainOpen_id : domainOpen (GradedRingHom.id 𝒜) = ⊤ := ProjectiveSpectrum.domainOpen_id 𝒜

/-- The domain open of a composite `g.comp f` is contained in the domain open of `g`. -/
theorem domainOpen_comp_le (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) :
    domainOpen (g.comp f) ≤ domainOpen g := ProjectiveSpectrum.domainOpen_comp_le f g

/-- The open immersion `Spec B_{(f a)} ⟶ (Proj.domainOpen f).toScheme` obtained by lifting the
standard chart `awayι ℬ (f a)` into `Proj.domainOpen f`. -/
@[expose]
noncomputable def domainAwayι (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d) :
    Spec (CommRingCat.of (Away ℬ (f a))) ⟶ (domainOpen f).toScheme :=
  IsOpenImmersion.lift (domainOpen f).ι (awayι ℬ (f a) (Graded.map_mem f ha) hd) <| by
    rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, opensRange_awayι]
    exact basicOpen_le_domainOpen f hd ha

/-- Definitional unfolding of `Proj.domainAwayι`. -/
theorem domainAwayι_def (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d) :
    domainAwayι f hd a ha =
      IsOpenImmersion.lift (domainOpen f).ι (awayι ℬ (f a) (Graded.map_mem f ha) hd)
        (by
          rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, opensRange_awayι]
          exact basicOpen_le_domainOpen f hd ha) := rfl

/-- `domainAwayι` is an open immersion into `(Proj.domainOpen f).toScheme`. -/
instance instIsOpenImmersionDomainAwayι (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) (a : A)
    (ha : a ∈ 𝒜 d) : IsOpenImmersion (domainAwayι f hd a ha) :=
  inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift _ _ _))

/-- Composing `domainAwayι` with `(domainOpen f).ι` recovers the standard chart `awayι`. -/
@[reassoc (attr := simp)]
theorem domainAwayι_ι (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d) :
    domainAwayι f hd a ha ≫ (domainOpen f).ι = awayι ℬ (f a) (Graded.map_mem f ha) hd :=
  IsOpenImmersion.lift_fac _ _ _

/-- The affine open cover of `(Proj.domainOpen f).toScheme` by `Spec B_{(f a)}` over `d : ℕ+` and
`a : 𝒜 d`. -/
noncomputable def domainAffineOpenCover (f : 𝒜 →+*ᵍ ℬ) :
    (domainOpen f).toScheme.AffineOpenCover where
  I₀ := Σ d : ℕ+, 𝒜 d
  X s := CommRingCat.of (Away ℬ (f s.2.val))
  f s := domainAwayι f s.1.pos s.2.val s.2.property
  idx q :=
    have hq := (ProjectiveSpectrum.mem_domainOpen_iff_exists f q.val).mp q.property
    ⟨⟨hq.choose, hq.choose_spec.1⟩, ⟨hq.choose_spec.2.choose, hq.choose_spec.2.choose_spec.1⟩⟩
  covers q := by
    have hq := (ProjectiveSpectrum.mem_domainOpen_iff_exists f q.val).mp q.property
    have hmem : q.val ∈ Set.range (awayι ℬ (f hq.choose_spec.2.choose)
        (Graded.map_mem f hq.choose_spec.2.choose_spec.1) hq.choose_spec.1) := by
      rw [← Scheme.Hom.coe_opensRange, opensRange_awayι]
      exact hq.choose_spec.2.choose_spec.2
    obtain ⟨x, hx⟩ := hmem
    refine ⟨x, (domainOpen f).ι.isOpenEmbedding.injective ?_⟩
    rw [← Scheme.Hom.comp_apply, domainAwayι_ι]
    exact hx

private lemma away_map_comp_awayMap (f : 𝒜 →+*ᵍ ℬ) {d d' : ℕ} {a a' x : A}
    (ha : a ∈ 𝒜 d) (ha' : a' ∈ 𝒜 d') (hx : x = a * a') :
    (awayMap ℬ (Graded.map_mem f ha') (by rw [hx, map_mul])).comp (Away.map f a) =
      (Away.map f x).comp (awayMap 𝒜 ha' hx) := by
  ext z
  obtain ⟨n, c, hc, rfl⟩ := Away.mk_surjective 𝒜 ha z
  simp only [RingHom.comp_apply, Away.map_mk, awayMap_mk, map_mul, map_pow]

private lemma partialMap_chart_overlap (f : 𝒜 →+*ᵍ ℬ) (s t : Σ d : ℕ+, 𝒜 d) :
    pullback.fst (domainAwayι f s.1.pos s.2.val s.2.property)
        (domainAwayι f t.1.pos t.2.val t.2.property) ≫
      (Spec.map (CommRingCat.ofHom (Away.map f s.2.val)) ≫ awayι 𝒜 s.2.val s.2.property s.1.pos) =
    pullback.snd (domainAwayι f s.1.pos s.2.val s.2.property)
        (domainAwayι f t.1.pos t.2.val t.2.property) ≫
      (Spec.map (CommRingCat.ofHom
          (Away.map f t.2.val)) ≫ awayι 𝒜 t.2.val t.2.property t.1.pos) := by
  have hp : IsPullback
      (pullback.fst (domainAwayι f s.1.pos s.2.val s.2.property)
          (domainAwayι f t.1.pos t.2.val t.2.property))
      (pullback.snd (domainAwayι f s.1.pos s.2.val s.2.property)
          (domainAwayι f t.1.pos t.2.val t.2.property))
      (awayι ℬ (f s.2.val) (Graded.map_mem f s.2.property) s.1.pos)
      (awayι ℬ (f t.2.val) (Graded.map_mem f t.2.property) t.1.pos) := by
    have h1 := IsPullback.of_hasPullback (domainAwayι f s.1.pos s.2.val s.2.property)
      (domainAwayι f t.1.pos t.2.val t.2.property)
    have h2 := (IsPullback.of_id_snd (f := domainAwayι f t.1.pos t.2.val t.2.property)).paste_horiz
      (IsKernelPair.id_of_mono (domainOpen f).ι)
    simpa only [Category.id_comp, Category.comp_id, domainAwayι_ι] using h1.paste_vert h2
  let e := hp.isoPullback ≪≫ pullbackAwayιIso ℬ (Graded.map_mem f s.2.property) s.1.pos
    (Graded.map_mem f t.2.property) t.1.pos (map_mul f s.2.val t.2.val)
  rw [← cancel_epi e.inv]
  have hfst : e.inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (awayMap ℬ (Graded.map_mem f t.2.property) (map_mul f s.2.val t.2.val))) := by
    rw [Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_fst, pullbackAwayιIso_inv_fst]
  have hsnd : e.inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (awayMap ℬ (Graded.map_mem f s.2.property)
        ((map_mul f s.2.val t.2.val).trans (mul_comm _ _)))) := by
    rw [Iso.trans_inv, Category.assoc, IsPullback.isoPullback_inv_snd, pullbackAwayιIso_inv_snd]
  rw [reassoc_of% hfst, reassoc_of% hsnd, ← Spec.map_comp_assoc, ← Spec.map_comp_assoc,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
    away_map_comp_awayMap f s.2.property t.2.property rfl, away_map_comp_awayMap f t.2.property
        s.2.property (mul_comm _ _),
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp_assoc, Spec.map_comp_assoc,
    SpecMap_awayMap_awayι, SpecMap_awayMap_awayι]
  congr 2
  exact add_comm s.1.val t.1.val

/-- The canonical partial projective morphism `(Proj.domainOpen f).toScheme ⟶ Proj 𝒜` induced by
an arbitrary degree-preserving homomorphism `f : 𝒜 →+*ᵍ ℬ` of `ℕ`-graded commutative rings, glued
from the standard chart morphisms `Spec (Away.map f a) ≫ awayι 𝒜 a`. -/
noncomputable def partialMap (f : 𝒜 →+*ᵍ ℬ) : (domainOpen f).toScheme ⟶ Proj 𝒜 :=
  (domainAffineOpenCover f).openCover.glueMorphisms
    (fun s ↦ Spec.map (CommRingCat.ofHom
        (Away.map f s.2.val)) ≫ awayι 𝒜 s.2.val s.2.property s.1.pos)
    (partialMap_chart_overlap f)

/-- Two morphisms out of `(Proj.domainOpen f).toScheme` agree when they agree on every chart
`domainAwayι f hd a ha`. -/
theorem domainAffineOpenCover_hom_ext (f : 𝒜 →+*ᵍ ℬ) {Y : Scheme.{u}}
    {g₁ g₂ : (domainOpen f).toScheme ⟶ Y}
    (h : ∀ {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d),
      domainAwayι f hd a ha ≫ g₁ = domainAwayι f hd a ha ≫ g₂) : g₁ = g₂ :=
  (domainAffineOpenCover f).openCover.hom_ext g₁ g₂ fun s ↦ h s.1.pos s.2.val s.2.property

/-- **Chart compatibility for `partialMap`.** On the standard chart `Spec B_{(f a)}` (`a ∈ 𝒜 d`,
`d > 0`), `partialMap f` coincides with `Spec (Away.map f a)` followed by `awayι 𝒜 a`. -/
@[reassoc (attr := simp)]
theorem domainAwayι_partialMap (f : 𝒜 →+*ᵍ ℬ) {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d) :
    domainAwayι f hd a ha ≫ partialMap f =
      Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ awayι 𝒜 a ha hd :=
  (domainAffineOpenCover f).openCover.ι_glueMorphisms _ _ ⟨⟨d, hd⟩, ⟨a, ha⟩⟩

private lemma partialMap_preimage_basicOpen_of_mem (f : 𝒜 →+*ᵍ ℬ) {n : ℕ} (hn : 0 < n) (s : A)
    (hs : s ∈ 𝒜 n) :
    partialMap f ⁻¹ᵁ basicOpen 𝒜 s = (domainOpen f).ι ⁻¹ᵁ basicOpen ℬ (f s) := by
  apply le_antisymm
  · intro y hy
    obtain ⟨d, hd, a, ha, hfa⟩ :=
        (ProjectiveSpectrum.mem_domainOpen_iff_exists f y.val).mp y.property
    have hmem : y.val ∈ Set.range (awayι ℬ (f a) (Graded.map_mem f ha) hd) := by
      rw [← Scheme.Hom.coe_opensRange, opensRange_awayι]; exact hfa
    obtain ⟨x, hx⟩ := hmem
    have hyx : domainAwayι f hd a ha x = y :=
      (domainOpen f).ι.isOpenEmbedding.injective
        ((Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [domainAwayι_ι, hx]; rfl))
    rw [← hyx] at hy
    have hcomp := Scheme.Hom.comp_preimage (domainAwayι f hd a ha) (partialMap f) (basicOpen 𝒜 s)
    rw [domainAwayι_partialMap, Scheme.Hom.comp_preimage,
      awayι_preimage_basicOpen 𝒜 ha hd hs hn, SpecMap_preimage_basicOpen] at hcomp
    have hx' : x ∈ (domainAwayι f hd a ha ⁻¹ᵁ partialMap f ⁻¹ᵁ basicOpen 𝒜 s) := hy
    rw [← hcomp] at hx'
    have helem : CommRingCat.ofHom (Away.map f a) (Away.isLocalizationElem ha hs) =
        Away.isLocalizationElem (Graded.map_mem f ha) (Graded.map_mem f hs) := by
      simp [Away.isLocalizationElem, Away.map_mk, map_pow]
    have hcomp2 := Scheme.Hom.comp_preimage (domainAwayι f hd a ha)
      (domainOpen f).ι (basicOpen ℬ (f s))
    rw [domainAwayι_ι,
      awayι_preimage_basicOpen ℬ (Graded.map_mem f ha) hd (Graded.map_mem f hs) hn] at hcomp2
    have hmem2 : x ∈ (PrimeSpectrum.basicOpen
        (Away.isLocalizationElem (Graded.map_mem f ha) (Graded.map_mem f hs)) :
        (Spec (CommRingCat.of (Away ℬ (f a)))).Opens) := by rwa [← helem]
    rw [hcomp2] at hmem2
    change domainAwayι f hd a ha x ∈ (domainOpen f).ι ⁻¹ᵁ basicOpen ℬ (f s) at hmem2
    rwa [hyx] at hmem2
  · intro y hy
    have hmem : y.val ∈ Set.range (awayι ℬ (f s) (Graded.map_mem f hs) hn) := by
      rw [← Scheme.Hom.coe_opensRange, opensRange_awayι]; exact hy
    obtain ⟨x, hx⟩ := hmem
    have hyx : domainAwayι f hn s hs x = y :=
      (domainOpen f).ι.isOpenEmbedding.injective
        ((Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [domainAwayι_ι, hx]; rfl))
    rw [← hyx, Scheme.Hom.mem_preimage, ← Scheme.Hom.comp_apply, domainAwayι_partialMap,
      Scheme.Hom.comp_apply, ← opensRange_awayι 𝒜 s hs hn]
    exact ⟨_, rfl⟩

/-- On underlying points, `partialMap f` acts via `ProjectiveSpectrum.partialComap f`. -/
@[simp]
theorem partialMap_base_apply (f : 𝒜 →+*ᵍ ℬ) (y : (domainOpen f).toScheme) :
    (partialMap f).base y = ProjectiveSpectrum.partialComap f y := by
  apply ProjectiveSpectrum.ext_of_mem_pos
  intro n hn s hs
  rw [← not_iff_not]
  exact SetLike.ext_iff.mp (partialMap_preimage_basicOpen_of_mem f hn s hs) y

/-- **Preimage of standard opens under `partialMap`.** For every `s : A`, the preimage of `D₊(s)`
under `partialMap f` is `(domainOpen f).ι ⁻¹ᵁ D₊(f s)`. -/
@[simp]
theorem partialMap_preimage_basicOpen (f : 𝒜 →+*ᵍ ℬ) (s : A) :
    partialMap f ⁻¹ᵁ basicOpen 𝒜 s = (domainOpen f).ι ⁻¹ᵁ basicOpen ℬ (f s) := by
  ext y
  change (partialMap f).base y ∈ ProjectiveSpectrum.basicOpen 𝒜 s ↔
    y.val ∈ ProjectiveSpectrum.basicOpen ℬ (f s)
  rw [partialMap_base_apply]
  rfl

/-- The image in `Proj ℬ` of `partialMap f ⁻¹ᵁ basicOpen 𝒜 s` (`s ∈ 𝒜 n`, `n > 0`) is
`basicOpen ℬ (f s)`. -/
theorem ι_image_partialMap_preimage_basicOpen (f : 𝒜 →+*ᵍ ℬ) {n : ℕ} (hn : 0 < n) (s : A)
    (hs : s ∈ 𝒜 n) :
    (domainOpen f).ι ''ᵁ (partialMap f ⁻¹ᵁ basicOpen 𝒜 s) = basicOpen ℬ (f s) := by
  rw [partialMap_preimage_basicOpen f s, Scheme.Hom.image_preimage_eq_opensRange_inf,
    Scheme.Opens.opensRange_ι, inf_eq_right]
  exact basicOpen_le_domainOpen f hn hs

/-- **Structure-morphism compatibility for `partialMap`.** `partialMap f` commutes with
`toSpecZero` along `f.gradedZeroRingHom`. -/
@[reassoc (attr := simp)]
theorem partialMap_toSpecZero (f : 𝒜 →+*ᵍ ℬ) :
    partialMap f ≫ toSpecZero 𝒜 =
      (domainOpen f).ι ≫ toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  refine domainAffineOpenCover_hom_ext f fun hd a ha ↦ ?_
  rw [domainAwayι_partialMap_assoc, awayι_toSpecZero,
    domainAwayι_ι_assoc, awayι_toSpecZero_assoc, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  ext r
  simp only [CommRingCat.hom_comp, CommRingCat.hom_ofHom, RingHom.comp_apply]
  have h𝒜 : fromZeroRingHom 𝒜 (.powers a) r = Away.mk 𝒜 ha 0 r (by simp) := by
    ext; exact (Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])).symm
  rw [h𝒜, Away.map_mk]
  exact Localization.mk_eq_mk_iff.mpr (by simp [Localization.r_iff_exists])

/-- The global projective morphism `Proj ℬ ⟶ Proj 𝒜` induced by `f : 𝒜 →+*ᵍ ℬ` when
`ℬ₊ ≤ ((𝒜₊).map f).radical` (equivalently `Proj.domainOpen f = ⊤`). -/
@[expose]
noncomputable def mapOfIrrelevantLERadical (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical) :
    Proj ℬ ⟶ Proj 𝒜 :=
  (Proj ℬ).topIso.inv ≫ ((Proj ℬ).isoOfEq ((domainOpen_eq_top_iff f).mpr hf).symm).hom ≫
    partialMap f

/-- Definitional unfolding of `Proj.mapOfIrrelevantLERadical`. -/
theorem mapOfIrrelevantLERadical_def (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical) :
    mapOfIrrelevantLERadical f hf =
      (Proj ℬ).topIso.inv ≫ ((Proj ℬ).isoOfEq ((domainOpen_eq_top_iff f).mpr hf).symm).hom ≫
        partialMap f := rfl

/-- `mapOfIrrelevantLERadical f hf` depends only on `f` and not on `hf`. -/
theorem mapOfIrrelevantLERadical_congr {f g : 𝒜 →+*ᵍ ℬ} (hfg : f = g)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (hg : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map g).radical) :
    mapOfIrrelevantLERadical f hf = mapOfIrrelevantLERadical g hg := by subst hfg; rfl

/-- Restricting `mapOfIrrelevantLERadical f hf` along `(domainOpen f).ι` recovers `partialMap f`. -/
@[reassoc (attr := simp)]
theorem ι_mapOfIrrelevantLERadical (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical) :
    (domainOpen f).ι ≫ mapOfIrrelevantLERadical f hf = partialMap f := by
  have hι : (domainOpen f).ι ≫ (Proj ℬ).topIso.inv ≫
      ((Proj ℬ).isoOfEq ((domainOpen_eq_top_iff f).mpr hf).symm).hom = 𝟙 _ := by
    rw [← cancel_mono (domainOpen f).ι]
    simp only [Category.assoc, Scheme.isoOfEq_hom_ι, Scheme.toIso_inv_ι, Category.comp_id,
      Category.id_comp]
  calc
    (domainOpen f).ι ≫ mapOfIrrelevantLERadical f hf
      = ((domainOpen f).ι ≫ (Proj ℬ).topIso.inv ≫
          ((Proj ℬ).isoOfEq ((domainOpen_eq_top_iff f).mpr hf).symm).hom) ≫ partialMap f := by
        simp only [mapOfIrrelevantLERadical, Category.assoc]
    _ = partialMap f := by rw [hι, Category.id_comp]

/-- **Chart compatibility for `mapOfIrrelevantLERadical`.** For `a ∈ 𝒜 d` (`d > 0`),
`awayι ℬ (f a) ≫ mapOfIrrelevantLERadical f hf` equals `Spec (Away.map f a) ≫ awayι 𝒜 a`. -/
@[reassoc]
theorem awayι_mapOfIrrelevantLERadical (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    {d : ℕ} (hd : 0 < d) (a : A) (ha : a ∈ 𝒜 d) :
    awayι ℬ (f a) (Graded.map_mem f ha) hd ≫ mapOfIrrelevantLERadical f hf =
      Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ awayι 𝒜 a ha hd := by
  rw [← domainAwayι_ι f hd a ha, Category.assoc, ι_mapOfIrrelevantLERadical, domainAwayι_partialMap]

/-- Whenever `ℬ₊ ≤ (𝒜₊).map f`, `mapOfIrrelevantLERadical` coincides with `Proj.map f hf`. -/
theorem mapOfIrrelevantLERadical_eq_map (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ (HomogeneousIdeal.irrelevant 𝒜).map f) :
    mapOfIrrelevantLERadical f (hf.trans (fun _ hx ↦ Ideal.le_radical hx)) = map f hf := by
  refine (mapAffineOpenCover f hf).openCover.hom_ext _ _ fun ⟨i, a, ha⟩ ↦ ?_
  exact (awayι_mapOfIrrelevantLERadical f _ i.pos a ha).trans
    (awayι_comp_map f hf i.pos a ha).symm

/-- On underlying points, `mapOfIrrelevantLERadical f hf` sends `q` to
`q.asHomogeneousIdeal.comap f`. -/
@[simp]
theorem mapOfIrrelevantLERadical_asHomogeneousIdeal (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (q : Proj ℬ) :
    ((mapOfIrrelevantLERadical f hf).base q).asHomogeneousIdeal =
      q.asHomogeneousIdeal.comap f := by
  have hq : q ∈ domainOpen f := by rw [(domainOpen_eq_top_iff f).mpr hf]; trivial
  let q' : (domainOpen f).toScheme := ⟨q, hq⟩
  have hpt : (mapOfIrrelevantLERadical f hf).base q = (partialMap f).base q' := by
    rw [← ι_mapOfIrrelevantLERadical f hf]; rfl
  rw [hpt, partialMap_base_apply f q']
  rfl

/-- Preimage of standard basic opens under `mapOfIrrelevantLERadical`. -/
@[simp]
theorem mapOfIrrelevantLERadical_preimage_basicOpen (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (s : A) :
    mapOfIrrelevantLERadical f hf ⁻¹ᵁ basicOpen 𝒜 s = basicOpen ℬ (f s) := by
  ext q
  change s ∉ ((mapOfIrrelevantLERadical f hf).base q).asHomogeneousIdeal ↔
    f s ∉ q.asHomogeneousIdeal
  rw [mapOfIrrelevantLERadical_asHomogeneousIdeal]
  rfl

/-- `mapOfIrrelevantLERadical` commutes with `toSpecZero` along `f.gradedZeroRingHom`. -/
@[reassoc (attr := simp)]
theorem mapOfIrrelevantLERadical_toSpecZero (f : 𝒜 →+*ᵍ ℬ)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical) :
    mapOfIrrelevantLERadical f hf ≫ toSpecZero 𝒜 =
      toSpecZero ℬ ≫ Spec.map (CommRingCat.ofHom f.gradedZeroRingHom) := by
  have hdom : domainOpen f = ⊤ := (domainOpen_eq_top_iff f).mpr hf
  have _ : IsIso (domainOpen f).ι := by rw [hdom, ← Scheme.topIso_hom]; infer_instance
  rw [← cancel_epi (domainOpen f).ι, ι_mapOfIrrelevantLERadical_assoc, partialMap_toSpecZero]

variable (𝒜) in
/-- Identity law for `partialMap`: `partialMap (.id 𝒜)` is `(domainOpen (.id 𝒜)).ι`. -/
@[simp]
theorem partialMap_id :
    partialMap (GradedRingHom.id 𝒜) = (domainOpen (GradedRingHom.id 𝒜)).ι := by
  refine domainAffineOpenCover_hom_ext (GradedRingHom.id 𝒜) fun hd a ha ↦ ?_
  rw [domainAwayι_partialMap, domainAwayι_ι]
  have hid : (CommRingCat.ofHom (Away.map (GradedRingHom.id 𝒜) a) :
      CommRingCat.of (Away 𝒜 a) ⟶ CommRingCat.of (Away 𝒜 a)) = 𝟙 _ :=
    CommRingCat.hom_ext (Away.map_id 𝒜 a)
  have hspec : (Spec.map (CommRingCat.ofHom (Away.map (GradedRingHom.id 𝒜) a)) :
      Spec (CommRingCat.of (Away 𝒜 a)) ⟶ Spec (CommRingCat.of (Away 𝒜 a))) = 𝟙 _ := by
    rw [hid, Spec.map_id]
  exact (by rw [hspec, Category.id_comp] :
    (Spec.map (CommRingCat.ofHom (Away.map (GradedRingHom.id 𝒜) a)) :
      Spec (CommRingCat.of (Away 𝒜 a)) ⟶ Spec (CommRingCat.of (Away 𝒜 a))) ≫
        awayι 𝒜 a ha hd = awayι 𝒜 a ha hd)

variable (𝒜) in
/-- Identity law for `mapOfIrrelevantLERadical`. -/
@[simp]
theorem mapOfIrrelevantLERadical_id
    (hf : HomogeneousIdeal.irrelevant 𝒜 ≤
      ((HomogeneousIdeal.irrelevant 𝒜).map (GradedRingHom.id 𝒜)).radical := by
      rw [HomogeneousIdeal.map_id]; exact fun _ hx ↦ Ideal.le_radical hx) :
    mapOfIrrelevantLERadical (GradedRingHom.id 𝒜) hf = 𝟙 (Proj 𝒜) := by
  have hid : HomogeneousIdeal.irrelevant 𝒜 ≤
      (HomogeneousIdeal.irrelevant 𝒜).map (GradedRingHom.id 𝒜) := by
    rw [HomogeneousIdeal.map_id]
  rw [mapOfIrrelevantLERadical_congr rfl hf (hid.trans (fun _ hx ↦ Ideal.le_radical hx)),
    mapOfIrrelevantLERadical_eq_map _ hid, map_id]

/-- **Composition domain characterization.** Given composable `f : 𝒜 →+*ᵍ ℬ` and `g : ℬ →+*ᵍ 𝒞`,
`W(f, g) = partialMap g ⁻¹ᵁ domainOpen f` maps onto `domainOpen g ⊓ domainOpen (g.comp f)`. -/
theorem partialMap_preimage_domainOpen (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) :
    (domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f) =
      domainOpen g ⊓ domainOpen (g.comp f) := by
  ext r
  simp only [Opens.mem_inf, SetLike.mem_coe]
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨y.property, ?_⟩
    have hy' : ProjectiveSpectrum.partialComap g y ∈ ProjectiveSpectrum.domainOpen f := by
      rw [← partialMap_base_apply g y]; exact hy
    rw [ProjectiveSpectrum.mem_domainOpen_iff] at hy'
    exact (mem_domainOpen_iff (g.comp f) y.val).mpr hy'
  · rintro ⟨hrg, hrgf⟩
    let y : (domainOpen g).toScheme := ⟨r, hrg⟩
    have hy' : ProjectiveSpectrum.partialComap g y ∈ ProjectiveSpectrum.domainOpen f := by
      rw [ProjectiveSpectrum.mem_domainOpen_iff]
      exact (mem_domainOpen_iff (g.comp f) r).mp hrgf
    refine ⟨y, ?_, rfl⟩
    change (partialMap g).base y ∈ ProjectiveSpectrum.domainOpen f
    rwa [partialMap_base_apply g y]

/-- Since `domainOpen (g.comp f) ≤ domainOpen g`, the image in `Proj 𝒞` of
`partialMap g ⁻¹ᵁ domainOpen f` equals `domainOpen (g.comp f)`. -/
theorem ι_image_partialMap_preimage_domainOpen_eq (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) :
    (domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f) = domainOpen (g.comp f) := by
  rw [partialMap_preimage_domainOpen, inf_eq_right]
  exact domainOpen_comp_le f g

private lemma spec_away_map_comp_awayι (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) {d : ℕ} (hd : 0 < d)
    (a : A) (ha : a ∈ 𝒜 d) :
    (Spec.map (CommRingCat.ofHom (Away.map g (f a))) ≫
      Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ awayι 𝒜 a ha hd :
      Spec (CommRingCat.of (Away 𝒞 ((g.comp f) a))) ⟶ Proj 𝒜) =
      Spec.map (CommRingCat.ofHom (Away.map (g.comp f) a)) ≫ awayι 𝒜 a ha hd := by
  have hring : CommRingCat.ofHom (Away.map (g.comp f) a) =
      (CommRingCat.ofHom (Away.map f a) :
        CommRingCat.of (Away 𝒜 a) ⟶ CommRingCat.of (Away ℬ (f a))) ≫
      (CommRingCat.ofHom (Away.map g (f a)) :
        CommRingCat.of (Away ℬ (f a)) ⟶ CommRingCat.of (Away 𝒞 ((g.comp f) a))) :=
    CommRingCat.hom_ext (Away.map_comp f g a)
  rw [hring, Spec.map_comp_assoc]

/-- **Composition law for `partialMap`.** On the overlap open
`W(f, g) = (domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f) ⊆ domainOpen (g.comp f)`, the
restriction of `partialMap (g.comp f)` agrees with `partialMap g ∣_ domainOpen f` followed by
`partialMap f`. -/
theorem partialMap_comp (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞) :
    ((domainOpen g).ι.isoImage (partialMap g ⁻¹ᵁ domainOpen f)).inv ≫
        (partialMap g ∣_ domainOpen f) ≫ partialMap f =
      (Proj 𝒞).homOfLE ((partialMap_preimage_domainOpen f g).trans_le inf_le_right) ≫
        partialMap (g.comp f) := by
  apply Scheme.hom_ext_of_forall
  intro y
  have hy : y.val ∈ domainOpen (g.comp f) :=
    ((partialMap_preimage_domainOpen f g).trans_le inf_le_right) y.property
  obtain ⟨d, hd, a, ha, hgfa⟩ := (mem_domainOpen_iff_exists (g.comp f) y.val).mp hy
  have hsub : basicOpen 𝒞 ((g.comp f) a) ≤
      (domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f) := by
    rw [ι_image_partialMap_preimage_domainOpen_eq]; exact basicOpen_le_domainOpen (g.comp f) hd ha
  let ιW : Spec (CommRingCat.of (Away 𝒞 ((g.comp f) a))) ⟶
      ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).toScheme :=
    IsOpenImmersion.lift ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).ι
      (awayι 𝒞 ((g.comp f) a) (Graded.map_mem (g.comp f) ha) hd) <| by
      rw [Scheme.Opens.range_ι, ← Scheme.Hom.coe_opensRange, opensRange_awayι]; exact hsub
  have _ : IsOpenImmersion ιW := inferInstanceAs (IsOpenImmersion (IsOpenImmersion.lift _ _ _))
  obtain ⟨x, hx⟩ : y.val ∈ Set.range (awayι 𝒞 ((g.comp f) a) (Graded.map_mem
      (g.comp f) ha) hd) := by
    rw [← Scheme.Hom.coe_opensRange, opensRange_awayι]; exact hgfa
  have hyx : ιW x = y :=
    ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).ι.isOpenEmbedding.injective
      ((Scheme.Hom.comp_apply _ _ _).symm.trans (by rw [IsOpenImmersion.lift_fac, hx]; rfl))
  refine ⟨ιW.opensRange, ⟨x, hyx⟩, ?_⟩
  rw [← cancel_epi ιW.isoOpensRange.hom, Scheme.Hom.isoOpensRange_hom_ι_assoc,
    Scheme.Hom.isoOpensRange_hom_ι_assoc]
  have hιW : ιW ≫ ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).ι =
      awayι 𝒞 ((g.comp f) a) (Graded.map_mem (g.comp f) ha) hd := IsOpenImmersion.lift_fac _ _ _
  have hRHS : ιW ≫ (Proj 𝒞).homOfLE ((partialMap_preimage_domainOpen f g).trans_le inf_le_right) =
      domainAwayι (g.comp f) hd a ha := by
    rw [← cancel_mono (domainOpen (g.comp f)).ι, Category.assoc, Scheme.homOfLE_ι, hιW,
      domainAwayι_ι]
  have hRHS2 : ιW ≫ (Proj 𝒞).homOfLE ((partialMap_preimage_domainOpen f g).trans_le inf_le_right) ≫
      partialMap (g.comp f) =
      Spec.map (CommRingCat.ofHom (Away.map (g.comp f) a)) ≫ awayι 𝒜 a ha hd := by
    rw [← Category.assoc, hRHS, domainAwayι_partialMap]
  let ιW' : Spec (CommRingCat.of (Away 𝒞 (g (f a)))) ⟶
      ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).toScheme := ιW
  have hιW' : ιW' ≫ ((domainOpen g).ι ''ᵁ (partialMap g ⁻¹ᵁ domainOpen f)).ι =
      awayι 𝒞 (g (f a)) (Graded.map_mem g (Graded.map_mem f ha)) hd := hιW
  have h1 : (ιW' ≫ ((domainOpen g).ι.isoImage (partialMap g ⁻¹ᵁ domainOpen f)).inv) ≫
      (partialMap g ⁻¹ᵁ domainOpen f).ι = domainAwayι g hd (f a) (Graded.map_mem f ha) := by
    rw [← cancel_mono (domainOpen g).ι, Category.assoc, Category.assoc,
      Scheme.Hom.isoImage_inv_ι, hιW', domainAwayι_ι]
  have hLHS1 : (ιW' ≫ ((domainOpen g).ι.isoImage (partialMap g ⁻¹ᵁ domainOpen f)).inv) ≫
      (partialMap g ∣_ domainOpen f) =
      Spec.map (CommRingCat.ofHom (Away.map g (f a))) ≫ domainAwayι f hd a ha := by
    rw [← cancel_mono (domainOpen f).ι]
    simp only [Category.assoc, morphismRestrict_ι, domainAwayι_ι]
    exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (by rw [h1, domainAwayι_partialMap]))
  have hLHS : ιW' ≫ ((domainOpen g).ι.isoImage (partialMap g ⁻¹ᵁ domainOpen f)).inv ≫
      (partialMap g ∣_ domainOpen f) ≫ partialMap f =
      Spec.map (CommRingCat.ofHom (Away.map g (f a))) ≫
        Spec.map (CommRingCat.ofHom (Away.map f a)) ≫ awayι 𝒜 a ha hd :=
    (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
      (by rw [hLHS1, Category.assoc, domainAwayι_partialMap]))
  exact (hLHS.trans (spec_away_map_comp_awayι f g hd a ha)).trans hRHS2.symm

/-- Radical functoriality hypothesis is closed under composition of graded ring homomorphisms. -/
theorem irrelevant_le_radical_map_comp {f : 𝒜 →+*ᵍ ℬ} {g : ℬ →+*ᵍ 𝒞}
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ ((HomogeneousIdeal.irrelevant ℬ).map g).radical) :
    HomogeneousIdeal.irrelevant 𝒞 ≤ ((HomogeneousIdeal.irrelevant 𝒜).map (g.comp f)).radical := by
  rw [← domainOpen_eq_top_iff] at hf hg ⊢
  have h1 := partialMap_preimage_domainOpen f g
  rw [hf, Scheme.Hom.preimage_top, Scheme.Opens.ι_image_top, hg, top_inf_eq] at h1
  exact h1.symm

/-- **Composition law for `mapOfIrrelevantLERadical`.** -/
theorem mapOfIrrelevantLERadical_comp (f : 𝒜 →+*ᵍ ℬ) (g : ℬ →+*ᵍ 𝒞)
    (hf : HomogeneousIdeal.irrelevant ℬ ≤ ((HomogeneousIdeal.irrelevant 𝒜).map f).radical)
    (hg : HomogeneousIdeal.irrelevant 𝒞 ≤ ((HomogeneousIdeal.irrelevant ℬ).map g).radical) :
    mapOfIrrelevantLERadical (g.comp f) (irrelevant_le_radical_map_comp hf hg) =
      mapOfIrrelevantLERadical g hg ≫ mapOfIrrelevantLERadical f hf := by
  have hdom : domainOpen (g.comp f) = ⊤ :=
    (domainOpen_eq_top_iff (g.comp f)).mpr (irrelevant_le_radical_map_comp hf hg)
  have _ : IsIso (domainOpen (g.comp f)).ι := by rw [hdom, ← Scheme.topIso_hom]; infer_instance
  rw [← cancel_epi (domainOpen (g.comp f)).ι, ι_mapOfIrrelevantLERadical]
  refine domainAffineOpenCover_hom_ext (g.comp f) fun hd a ha ↦ ?_
  rw [domainAwayι_partialMap, domainAwayι_ι_assoc]
  have h1 := awayι_mapOfIrrelevantLERadical_assoc g hg hd (f a) (Graded.map_mem f ha)
    (mapOfIrrelevantLERadical f hf)
  rw [awayι_mapOfIrrelevantLERadical f hf hd a ha] at h1
  exact (h1.trans (spec_away_map_comp_awayι f g hd a ha)).symm

end PartialMap

end AlgebraicGeometry.Proj

/-! ### Separation Witness (a): Proper Nonempty Domain Open over `ℚ` -/

namespace AlgebraicGeometry.Proj

section Witnesses

attribute [local instance] MvPolynomial.gradedAlgebra

/-- The standard graded polynomial inclusion `ℚ[X₀, X₁] hookrightarrow ℚ[X₀, X₁, X₂]` sending
`X₀ ↦ X₀` and `X₁ ↦ X₁`. -/
@[expose]
noncomputable def mvPolyCastSuccHom :
    MvPolynomial.homogeneousSubmodule (Fin 2) ℚ →+*ᵍ
      MvPolynomial.homogeneousSubmodule (Fin 3) ℚ where
  __ := (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)).toRingHom
  map_mem hp := hp.rename_isHomogeneous

/-- Definitional unfolding of the underlying ring homomorphism of `Proj.mvPolyCastSuccHom`. -/
theorem mvPolyCastSuccHom_def :
    mvPolyCastSuccHom.toRingHom =
      (MvPolynomial.rename (Fin.castSucc : Fin 2 → Fin 3)).toRingHom := rfl

/-- `mvPolyCastSuccHom` sends each variable `X i` (`i : Fin 2`) to `X (Fin.castSucc i)`. -/
@[simp]
theorem mvPolyCastSuccHom_X (i : Fin 2) :
    mvPolyCastSuccHom (MvPolynomial.X i) = MvPolynomial.X (Fin.castSucc i) :=
  MvPolynomial.rename_X Fin.castSucc i

private noncomputable def evalCoordHom (i : Fin 3) :
    MvPolynomial.homogeneousSubmodule (Fin 3) ℚ →+*ᵍ Polynomial.homogeneousSubmodule ℚ where
  __ := (MvPolynomial.aeval
    (fun j : Fin 3 ↦ if j = i then (Polynomial.X : Polynomial ℚ) else 0)).toRingHom
  map_mem {n p} hp := by
    rw [MvPolynomial.mem_homogeneousSubmodule] at hp
    classical
    rw [← p.support_sum_monomial_coeff, map_sum]
    refine Submodule.sum_mem _ fun d hd ↦ ?_
    have hdeg : (Finsupp.weight 1 d : ℕ) = n := hp (MvPolynomial.mem_support_iff.mp hd)
    let v : Fin 3 → Polynomial ℚ := fun j ↦ if j = i then Polynomial.X else 0
    change MvPolynomial.aeval v (MvPolynomial.monomial d (p.coeff d)) ∈
      Polynomial.homogeneousSubmodule ℚ n
    rw [MvPolynomial.aeval_monomial]
    by_cases hdi : ∀ j, j ≠ i → d j = 0
    · have hprod : (d.prod fun j k ↦ v j ^ k) = Polynomial.X ^ d i := by
        rw [Finsupp.prod_eq_single i]
        · simp [v]
        · intro j _ hji; rw [hdi j hji, pow_zero]
        · intro _; exact pow_zero _
      have hdn : d i = n := by
        rw [← hdeg, Finsupp.weight_apply, Finsupp.sum_eq_single i]
        · simp
        · intro j _ hji; simp [hdi j hji]
        · intro _; simp
      rw [hprod, hdn]
      exact ⟨p.coeff d, Polynomial.C_mul_X_pow_eq_monomial.symm⟩
    · push Not at hdi
      obtain ⟨j, hji, hdj⟩ := hdi
      have hprod : (d.prod fun k e ↦ v k ^ e) = 0 :=
        Finset.prod_eq_zero (Finsupp.mem_support_iff.mpr hdj) (by simp [v, hji, zero_pow hdj])
      rw [hprod, mul_zero]
      exact Submodule.zero_mem _

private noncomputable def coordPoint (i : Fin 3) :
    ProjectiveSpectrum (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) where
  asHomogeneousIdeal :=
    (⊥ : HomogeneousIdeal (Polynomial.homogeneousSubmodule ℚ)).comap (evalCoordHom i)
  isPrime := by
    have _ : ((⊥ : HomogeneousIdeal (Polynomial.homogeneousSubmodule ℚ)).toIdeal).IsPrime :=
      Ideal.isPrime_bot
    exact Ideal.IsPrime.comap (evalCoordHom i).toRingHom
  not_irrelevant_le h := by
    have hXi : MvPolynomial.X i ∈
        HomogeneousIdeal.irrelevant (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ) :=
      HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos (MvPolynomial.isHomogeneous_X ℚ i)
    have h0 : evalCoordHom i (MvPolynomial.X i) = 0 := h hXi
    have hX : evalCoordHom i (MvPolynomial.X i) = Polynomial.X := by simp [evalCoordHom]
    exact Polynomial.X_ne_zero (hX ▸ h0)

/-- `[Nontrivial]` witness: `Proj (ℚ[X₀, X₁, X₂])` has at least two distinct points (`[1 : 0 : 0]`
and `[0 : 0 : 1]`). -/
theorem nontrivial_proj_mvPoly_fin3_rat :
    Nontrivial (Proj (MvPolynomial.homogeneousSubmodule (Fin 3) ℚ)) := by
  refine ⟨⟨coordPoint 0, coordPoint 2, fun h ↦ Polynomial.X_ne_zero (R := ℚ) ?_⟩⟩
  have hmem : MvPolynomial.X (0 : Fin 3) ∈ (coordPoint 2).asHomogeneousIdeal := by
    change evalCoordHom 2 (MvPolynomial.X 0) = 0
    simp [evalCoordHom]
  rw [← h] at hmem
  have h0 : evalCoordHom 0 (MvPolynomial.X 0) = 0 := hmem
  have hX : evalCoordHom 0 (MvPolynomial.X 0) = Polynomial.X := by simp [evalCoordHom]
  exact hX ▸ h0

/-- **Separation witness (a).** For the standard polynomial inclusion
`ψ : ℚ[X₀, X₁] hookrightarrow ℚ[X₀, X₁, X₂]`, the domain open `G(ψ)` in `Proj(ℚ[X₀, X₁, X₂])` is
strictly between `⊥` and `⊤` (representing linear projection from `[0 : 0 : 1]`). -/
theorem bot_lt_domainOpen_mvPolyCastSuccHom_and_lt_top :
    ⊥ < domainOpen mvPolyCastSuccHom ∧ domainOpen mvPolyCastSuccHom < ⊤ := by
  refine ⟨bot_lt_iff_ne_bot.mpr ?_, lt_top_iff_ne_top.mpr ?_⟩
  · intro hbot
    have hmem : coordPoint 0 ∈ domainOpen mvPolyCastSuccHom := by
      apply basicOpen_le_domainOpen mvPolyCastSuccHom one_pos
        (MvPolynomial.isHomogeneous_X ℚ (0 : Fin 2))
      change evalCoordHom 0 (mvPolyCastSuccHom (MvPolynomial.X 0)) ≠ 0
      have hX : evalCoordHom 0 (mvPolyCastSuccHom (MvPolynomial.X 0)) = Polynomial.X := by
        simp [evalCoordHom, mvPolyCastSuccHom]
      rw [hX]; exact Polynomial.X_ne_zero
    rw [hbot] at hmem; exact hmem
  · intro htop
    have hmem : coordPoint 2 ∈ ProjectiveSpectrum.domainOpen mvPolyCastSuccHom := by
      change coordPoint 2 ∈ domainOpen mvPolyCastSuccHom; rw [htop]; trivial
    rw [ProjectiveSpectrum.mem_domainOpen_iff] at hmem
    apply hmem
    rw [HomogeneousIdeal.irrelevant_le]
    intro d hd p hp
    have hcomp : (evalCoordHom 2).toRingHom.comp mvPolyCastSuccHom.toRingHom =
        (MvPolynomial.aeval 0).toRingHom := by
      apply MvPolynomial.ringHom_ext
      · intro q; simp [evalCoordHom, mvPolyCastSuccHom]
      · intro j
        have hj : Fin.castSucc j ≠ (2 : Fin 3) := by fin_cases j <;> decide
        simp [evalCoordHom, mvPolyCastSuccHom, hj]
    change ((evalCoordHom 2).toRingHom.comp mvPolyCastSuccHom.toRingHom) p = 0
    rw [hcomp]
    change MvPolynomial.aeval 0 p = 0
    have hp' : p.IsHomogeneous d := hp
    have hc0 : MvPolynomial.constantCoeff p = 0 := by
      change p.coeff 0 = 0
      by_contra hne; have h0 := hp' hne; simp at h0; omega
    rw [MvPolynomial.aeval_zero, hc0, map_zero]

end Witnesses

end AlgebraicGeometry.Proj
