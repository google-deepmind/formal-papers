module

public import PaperLib.Analysis.OperatorAlgebraClassification.PimsnerUniversal

/-!
# Cuntz Homotopy for the Pimsner–Voiculescu Toeplitz Algebra

Constructs the ideal double $D(E, I)$ with split-exact $NK_0$/$NK_1$ projections and the compact
idealizer $\mathcal{M}(\mathcal{K}_\rho(T))$ on `HilbertSeq K`, then proves the Pimsner–Voiculescu
Toeplitz $K$-theory isomorphisms $NK_*(\iota_A) : NK_*(A) \xrightarrow{\sim}
NK_*(\mathcal{T}(A, \alpha))$ via a three-term Cuntz homotopy on `HilbertSeq K`.

## Main declarations

- **Ideal double & split-exact projections**: `idealDoubleSubalgebra`, `IdealDouble`,
  `IdealDouble.projNK0`, `IdealDouble.projNK1`, `IdealDouble.mapPairNonUnital`,
  `IdealDouble.projNK0_mapPair`, `IdealDouble.projNK1_mapPair`.
- **Compact idealizer**: `compactIdealizerSubalgebra`, `CompactIdealizer`,
  `CompactIdealizer.inclCompact`, `CompactIdealizer.shift`, `CompactIdealizer.matUnit`,
  `CompactIdealizer.twistDiag`.
- **Toeplitz $K$-theory isomorphisms**: `nk0_pvToeplitz_baseIncl_bijective`,
  `nk1_pvToeplitz_baseIncl_bijective`.
-/

public section

open scoped CStarAlgebra ComplexOrder Topology InnerProductSpace

namespace CStarAlgebra

/-! ### Section 1: Generic Ideal Double and Split-Exact Projection -/

section IdealDoubleSec

variable {I E : Type*} [NonUnitalCStarAlgebra I] [CStarAlgebra E]

/-- The double $D(E, I) = \{(x, y) \in E \times E \mid x - y \in \mathrm{range}(\iota)\}$ of a
closed two-sided ideal $\iota : I \hookrightarrow E$. -/
@[expose] def idealDoubleSubalgebra (ι : I →⋆ₙₐ[ℂ] E)
    (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    StarSubalgebra ℂ (E × E) where
  carrier := {p : E × E | p.1 - p.2 ∈ Set.range ι}
  mul_mem' {a b} ha hb := by
    obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
    obtain ⟨u, hu⟩ := hright x b.1; obtain ⟨v, hv⟩ := hleft a.2 y
    refine ⟨u + v, ?_⟩
    change ι (u + v) = a.1 * b.1 - a.2 * b.2
    rw [map_add, hu, hv, hx, hy]; noncomm_ring
  one_mem' := ⟨0, by change ι 0 = (1 : E) - 1; rw [map_zero, sub_self]⟩
  add_mem' {a b} ha hb := by
    obtain ⟨x, hx⟩ := ha; obtain ⟨y, hy⟩ := hb
    refine ⟨x + y, ?_⟩
    change ι (x + y) = (a.1 + b.1) - (a.2 + b.2)
    rw [map_add, hx, hy]; abel
  zero_mem' := ⟨0, by change ι 0 = (0 : E) - 0; rw [map_zero, sub_self]⟩
  algebraMap_mem' c :=
    ⟨0, by change ι 0 = algebraMap ℂ E c - algebraMap ℂ E c; rw [map_zero, sub_self]⟩
  star_mem' {a} ha := by
    obtain ⟨x, hx⟩ := ha
    exact ⟨star x, by change ι (star x) = star a.1 - star a.2; rw [map_star, hx, star_sub]⟩

/-- Closedness of `idealDoubleSubalgebra` when `Set.range ι` is closed. -/
lemma isClosed_idealDoubleSubalgebra {ι : I →⋆ₙₐ[ℂ] E} (hclosed : IsClosed (Set.range ι))
    (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    IsClosed (idealDoubleSubalgebra ι hleft hright : Set (E × E)) :=
  hclosed.preimage (continuous_fst.sub continuous_snd)

/-- Wrapper type for the ideal double $D(E, I)$ with `CStarAlgebra` and spectral order. -/
@[expose] def IdealDouble (ι : I →⋆ₙₐ[ℂ] E) (_ : IsClosed (Set.range ι))
    (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) : Type _ :=
  idealDoubleSubalgebra ι hleft hright

/-- Canonical $C^*$-algebra structure on `IdealDouble`. -/
noncomputable instance instCStarAlgebraIdealDouble (ι : I →⋆ₙₐ[ℂ] E)
    (hclosed : IsClosed (Set.range ι)) (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    CStarAlgebra (IdealDouble ι hclosed hleft hright) :=
  @StarSubalgebra.cstarAlgebra _ (E × E) _ _ _ _ _ (idealDoubleSubalgebra ι hleft hright)
    (isClosed_idealDoubleSubalgebra hclosed hleft hright)

/-- Spectral partial order on `IdealDouble`. -/
noncomputable instance instPartialOrderIdealDouble (ι : I →⋆ₙₐ[ℂ] E)
    (hclosed : IsClosed (Set.range ι)) (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    PartialOrder (IdealDouble ι hclosed hleft hright) :=
  CStarAlgebra.spectralOrder (IdealDouble ι hclosed hleft hright)

/-- Spectral `StarOrderedRing` structure on `IdealDouble`. -/
noncomputable instance instStarOrderedRingIdealDouble (ι : I →⋆ₙₐ[ℂ] E)
    (hclosed : IsClosed (Set.range ι)) (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    StarOrderedRing (IdealDouble ι hclosed hleft hright) :=
  CStarAlgebra.spectralOrderedRing (IdealDouble ι hclosed hleft hright)

/-- Non-unital spectral `StarOrderedRing` structure on `IdealDouble`. -/
noncomputable instance instStarOrderedRingIdealDoubleNonUnital (ι : I →⋆ₙₐ[ℂ] E)
    (hclosed : IsClosed (Set.range ι)) (hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x)
    (hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e) :
    @StarOrderedRing (IdealDouble ι hclosed hleft hright)
      (NonUnitalCStarAlgebra.toNonUnitalNormedRing.toNonUnitalRing.toNonUnitalSemiring)
      (instPartialOrderIdealDouble ι hclosed hleft hright) (NonUnitalCStarAlgebra.toStarRing) :=
  CStarAlgebra.spectralOrderedRing (IdealDouble ι hclosed hleft hright)

namespace IdealDouble

variable {ι : I →⋆ₙₐ[ℂ] E} {hclosed : IsClosed (Set.range ι)}
  {hleft : ∀ e : E, ∀ x : I, ∃ y : I, ι y = e * ι x}
  {hright : ∀ x : I, ∀ e : E, ∃ y : I, ι y = ι x * e}

/-- Constructor for `IdealDouble`. -/
@[expose] def mk (x y : E) (h : x - y ∈ Set.range ι) :
    IdealDouble ι hclosed hleft hright := ⟨(x, y), h⟩

/-- First coordinate of an element of `IdealDouble`. -/
@[expose] def fst (p : IdealDouble ι hclosed hleft hright) : E := p.val.1

/-- Second coordinate of an element of `IdealDouble`. -/
@[expose] def snd (p : IdealDouble ι hclosed hleft hright) : E := p.val.2

/-- First projection of `IdealDouble.mk`. -/
@[simp] lemma fst_mk (x y : E) (h : x - y ∈ Set.range ι) :
    fst (mk (hclosed := hclosed) (hleft := hleft) (hright := hright) x y h) = x := rfl

/-- Second projection of `IdealDouble.mk`. -/
@[simp] lemma snd_mk (x y : E) (h : x - y ∈ Set.range ι) :
    snd (mk (hclosed := hclosed) (hleft := hleft) (hright := hright) x y h) = y := rfl

/-- Extensionality for `IdealDouble` via its two coordinates. -/
lemma ext {p q : IdealDouble ι hclosed hleft hright}
    (h1 : fst p = fst q) (h2 : snd p = snd q) : p = q := Subtype.ext (Prod.ext h1 h2)

/-- The coordinate difference `fst p - snd p` lies in `Set.range ι`. -/
lemma sub_mem (p : IdealDouble ι hclosed hleft hright) : fst p - snd p ∈ Set.range ι := p.property

/-- First projection $D(E, I) \to E$. -/
@[expose] def fstHom : IdealDouble ι hclosed hleft hright →⋆ₐ[ℂ] E :=
  { toFun := fst, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

/-- Second projection $D(E, I) \to E$. -/
@[expose] def sndHom : IdealDouble ι hclosed hleft hright →⋆ₐ[ℂ] E :=
  { toFun := snd, map_one' := rfl, map_mul' := fun _ _ ↦ rfl, map_zero' := rfl,
    map_add' := fun _ _ ↦ rfl, commutes' := fun _ ↦ rfl, map_star' := fun _ ↦ rfl }

/-- Non-unital second projection $D(E, I) \to⋆ₙₐ E$. -/
@[expose] def sndNonUnitalHom : IdealDouble ι hclosed hleft hright →⋆ₙₐ[ℂ] E :=
  { toFun := snd, map_zero' := rfl, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl,
    map_mul' := fun _ _ ↦ rfl, map_star' := fun _ ↦ rfl }

/-- Diagonal splitting $E \to D(E, I)$, $e \mapsto (e, e)$. -/
@[expose] def diag : E →⋆ₐ[ℂ] IdealDouble ι hclosed hleft hright :=
  { toFun := fun e ↦ mk e e ⟨0, by rw [map_zero, sub_self]⟩, map_one' := ext rfl rfl,
    map_mul' := fun _ _ ↦ ext rfl rfl, map_zero' := ext rfl rfl, map_add' := fun _ _ ↦ ext rfl rfl,
    commutes' := fun _ ↦ ext rfl rfl, map_star' := fun _ ↦ ext rfl rfl }

/-- Non-unital diagonal splitting $E \to⋆ₙₐ D(E, I)$, $e \mapsto (e, e)$. -/
@[expose] def diagNonUnitalHom : E →⋆ₙₐ[ℂ] IdealDouble ι hclosed hleft hright :=
  { toFun := fun e ↦ mk e e ⟨0, by rw [map_zero, sub_self]⟩, map_zero' := ext rfl rfl,
    map_add' := fun _ _ ↦ ext rfl rfl, map_smul' := fun _ _ ↦ ext rfl rfl,
    map_mul' := fun _ _ ↦ ext rfl rfl, map_star' := fun _ ↦ ext rfl rfl }

/-- Ideal inclusion $I \hookrightarrow D(E, I)$, $x \mapsto (\iota(x), 0)$. -/
@[expose] def incl : I →⋆ₙₐ[ℂ] IdealDouble ι hclosed hleft hright :=
  { toFun := fun x ↦ mk (ι x) 0 ⟨x, by rw [sub_zero]⟩, map_zero' := ext (map_zero ι) rfl,
    map_add' := fun x y ↦ ext (map_add ι x y) (zero_add _).symm,
    map_smul' := fun c x ↦ ext (map_smul ι c x) (smul_zero _).symm,
    map_mul' := fun x y ↦ ext (map_mul ι x y) (zero_mul _).symm,
    map_star' := fun x ↦ ext (map_star ι x) (star_zero _).symm }

/-- First coordinate of the diagonal map `IdealDouble.diag`. -/
@[simp] lemma fst_diag (e : E) :
    fst (diag (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright) e) = e := rfl

/-- Second coordinate of the diagonal map `IdealDouble.diag`. -/
@[simp] lemma snd_diag (e : E) :
    snd (diag (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright) e) = e := rfl

/-- First coordinate of the ideal inclusion `IdealDouble.incl`. -/
@[simp] lemma fst_incl (x : I) :
    fst (incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright) x) = ι x := rfl

/-- Second coordinate of the ideal inclusion `IdealDouble.incl`. -/
@[simp] lemma snd_incl (x : I) :
    snd (incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright) x) = 0 := rfl

/-- `IdealDouble.diagNonUnitalHom` is a right inverse to `IdealDouble.sndNonUnitalHom`. -/
lemma sndNonUnitalHom_comp_diag :
    (sndNonUnitalHom (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)).comp
      (diagNonUnitalHom (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)) =
      NonUnitalStarAlgHom.id ℂ E :=
  NonUnitalStarAlgHom.ext fun _ ↦ rfl

/-- `IdealDouble.incl` is injective whenever `ι` is injective. -/
lemma incl_injective (hι : Function.Injective ι) :
    Function.Injective
      (incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)) :=
  fun _ _ h ↦ hι (congrArg fst h)

/-- Exactness of `0 → I → D(E, I) → E → 0`: the kernel of `sndNonUnitalHom` is `range incl`. -/
lemma exact (p : IdealDouble ι hclosed hleft hright) :
    (sndNonUnitalHom (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)) p = 0 ↔
      ∃ x : I, incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright) x = p := by
  refine ⟨fun hp ↦ ?_, by rintro ⟨x, rfl⟩; rfl⟩
  have hp' : snd p = 0 := hp
  obtain ⟨x, hx⟩ := p.property
  exact ⟨x, ext (by change ι x = fst p; rw [hx]; change fst p - snd p = fst p; rw [hp', sub_zero])
    hp'.symm⟩

/-- Continuity of maps into `IdealDouble` from continuity of the two coordinates. -/
lemma continuous_mk {X : Type*} [TopologicalSpace X]
    (f g : X → E) (hf : Continuous f) (hg : Continuous g)
    (hfg : ∀ t, f t - g t ∈ Set.range ι) :
    Continuous fun t ↦
      mk (hclosed := hclosed) (hleft := hleft) (hright := hright) (f t) (g t) (hfg t) :=
  Continuous.subtype_mk (hf.prodMk hg) _

/-- Existence of the split-exact lift of `g - diag_*(snd_*(g))` to `NK0 I`. -/
lemma projNK0_exists (hι : Function.Injective ι)
    (g : NK0 (IdealDouble ι hclosed hleft hright)) :
    ∃ x : NK0 I, NK0.map incl x = g - NK0.map diagNonUnitalHom (NK0.map sndNonUnitalHom g) := by
  refine ((nk0_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).2.2 _).mp
      ?_
  have hc : (NK0.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK0.map diagNonUnitalHom) = AddMonoidHom.id _ := by
    rw [← NK0.map_comp, sndNonUnitalHom_comp_diag, NK0.map_id]
  rw [map_sub, show NK0.map sndNonUnitalHom (NK0.map diagNonUnitalHom (NK0.map sndNonUnitalHom g)) =
    NK0.map sndNonUnitalHom g from DFunLike.congr_fun hc _, sub_self]

/-- Split-exact projection $NK_0(D(E, I)) \to NK_0(I)$ satisfying
$NK_0(\mathrm{incl})(\mathrm{projNK0}(g)) = g - NK_0(\mathrm{diag})(NK_0(\mathrm{snd})(g))$. -/
noncomputable def projNK0 (hι : Function.Injective ι) :
    NK0 (IdealDouble ι hclosed hleft hright) →+ NK0 I where
  toFun g := (projNK0_exists (hclosed := hclosed) (hleft := hleft) (hright := hright) hι g).choose
  map_zero' := (nk0_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
      (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1 <| by
    have h0 := (projNK0_exists (hclosed := hclosed) (hleft := hleft) (hright := hright)
      hι 0).choose_spec
    simpa only [map_zero, sub_self] using h0
  map_add' g₁ g₂ := (nk0_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
      (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1 <| by
    have h := fun g ↦ (projNK0_exists (hclosed := hclosed) (hleft := hleft) (hright := hright)
      hι g).choose_spec
    change NK0.map incl _ = NK0.map incl (_ + _)
    rw [h (g₁ + g₂), map_add (NK0.map incl), h g₁, h g₂, map_add, map_add]; abel

/-- Characteristic identity for `IdealDouble.projNK0`. -/
lemma map_incl_projNK0 (hι : Function.Injective ι)
    (g : NK0 (IdealDouble ι hclosed hleft hright)) :
    NK0.map incl (projNK0 hι g) =
      g - NK0.map diagNonUnitalHom (NK0.map sndNonUnitalHom g) :=
  (projNK0_exists (hclosed := hclosed) (hleft := hleft) (hright := hright) hι g).choose_spec

/-- `IdealDouble.projNK0` is a left inverse to `NK0.map IdealDouble.incl`. -/
@[simp] lemma projNK0_incl (hι : Function.Injective ι) (x : NK0 I) :
    projNK0 (hclosed := hclosed) (hleft := hleft) (hright := hright) hι (NK0.map incl x) = x := by
  apply (nk0_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1
  have h0 : (NK0.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK0.map incl) = 0 := by
    rw [← NK0.map_comp, show sndNonUnitalHom.comp
      (incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)) = 0 from
      NonUnitalStarAlgHom.ext fun _ ↦ rfl, NK0.map_zero_hom]
  have hx0 : NK0.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (NK0.map incl x) = 0 := by
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] using DFunLike.congr_fun h0 x
  rw [map_incl_projNK0, hx0, map_zero, sub_zero]

/-- `IdealDouble.projNK0` vanishes on the diagonal image `NK0.map diagNonUnitalHom`. -/
@[simp] lemma projNK0_diag (hι : Function.Injective ι) (e : NK0 E) :
    projNK0 (hclosed := hclosed) (hleft := hleft) (hright := hright) hι
      (NK0.map diagNonUnitalHom e) = 0 := by
  apply (nk0_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1
  have hc : (NK0.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK0.map diagNonUnitalHom) = AddMonoidHom.id _ := by
    rw [← NK0.map_comp, sndNonUnitalHom_comp_diag, NK0.map_id]
  rw [map_incl_projNK0, show NK0.map sndNonUnitalHom (NK0.map diagNonUnitalHom e) = e from
    DFunLike.congr_fun hc e, sub_self, map_zero]

/-- Existence of the split-exact lift of `g - diag_*(snd_*(g))` to `NK1 I`. -/
lemma projNK1_exists [PartialOrder I] [StarOrderedRing I]
    [PartialOrder E] [StarOrderedRing E]
    (hι : Function.Injective ι) (g : NK1 (IdealDouble ι hclosed hleft hright)) :
    ∃ x : NK1 I, NK1.map incl x = g - NK1.map diagNonUnitalHom (NK1.map sndNonUnitalHom g) := by
  refine ((nk1_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).2.2 _).mp
      ?_
  have hc : (NK1.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK1.map diagNonUnitalHom) = AddMonoidHom.id _ := by
    rw [← NK1.map_comp, sndNonUnitalHom_comp_diag, NK1.map_id]
  rw [map_sub, show NK1.map sndNonUnitalHom (NK1.map diagNonUnitalHom (NK1.map sndNonUnitalHom g)) =
    NK1.map sndNonUnitalHom g from DFunLike.congr_fun hc _, sub_self]

/-- Split-exact projection $NK_1(D(E, I)) \to NK_1(I)$. -/
noncomputable def projNK1 [PartialOrder I] [StarOrderedRing I] [PartialOrder E] [StarOrderedRing E]
    (hι : Function.Injective ι) :
    NK1 (IdealDouble ι hclosed hleft hright) →+ NK1 I where
  toFun g := (projNK1_exists (hclosed := hclosed) (hleft := hleft) (hright := hright) hι g).choose
  map_zero' := (nk1_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
      (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1 <| by
    have h0 := (projNK1_exists (hclosed := hclosed) (hleft := hleft) (hright := hright)
      hι 0).choose_spec
    simpa only [map_zero, sub_self] using h0
  map_add' g₁ g₂ := (nk1_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
      (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1 <| by
    have h := fun g ↦ (projNK1_exists (hclosed := hclosed) (hleft := hleft) (hright := hright)
      hι g).choose_spec
    change NK1.map incl _ = NK1.map incl (_ + _)
    rw [h (g₁ + g₂), map_add (NK1.map incl), h g₁, h g₂, map_add, map_add]; abel

/-- Characteristic identity for `IdealDouble.projNK1`. -/
lemma map_incl_projNK1 [PartialOrder I] [StarOrderedRing I] [PartialOrder E] [StarOrderedRing E]
    (hι : Function.Injective ι) (g : NK1 (IdealDouble ι hclosed hleft hright)) :
    NK1.map incl (projNK1 hι g) =
      g - NK1.map diagNonUnitalHom (NK1.map sndNonUnitalHom g) :=
  (projNK1_exists (hclosed := hclosed) (hleft := hleft) (hright := hright) hι g).choose_spec

/-- `IdealDouble.projNK1` is a left inverse to `NK1.map IdealDouble.incl`. -/
@[simp] lemma projNK1_incl [PartialOrder I] [StarOrderedRing I] [PartialOrder E] [StarOrderedRing E]
    (hι : Function.Injective ι) (x : NK1 I) :
    projNK1 (hclosed := hclosed) (hleft := hleft) (hright := hright) hι (NK1.map incl x) = x := by
  apply (nk1_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1
  have h0 : (NK1.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK1.map incl) = 0 := by
    rw [← NK1.map_comp, show sndNonUnitalHom.comp
      (incl (ι := ι) (hclosed := hclosed) (hleft := hleft) (hright := hright)) = 0 from
      NonUnitalStarAlgHom.ext fun _ ↦ rfl, NK1.map_zero_hom]
  have hx0 : NK1.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft) (hright := hright))
      (NK1.map incl x) = 0 := by
    simpa only [AddMonoidHom.comp_apply, AddMonoidHom.zero_apply] using DFunLike.congr_fun h0 x
  rw [map_incl_projNK1, hx0, map_zero, sub_zero]

/-- `IdealDouble.projNK1` vanishes on the diagonal image `NK1.map diagNonUnitalHom`. -/
@[simp] lemma projNK1_diag [PartialOrder I] [StarOrderedRing I] [PartialOrder E] [StarOrderedRing E]
    (hι : Function.Injective ι) (e : NK1 E) :
    projNK1 (hclosed := hclosed) (hleft := hleft) (hright := hright) hι
      (NK1.map diagNonUnitalHom e) = 0 := by
  apply (nk1_split_exact (incl_injective (hclosed := hclosed) (hleft := hleft)
    (hright := hright) hι) (exact (hclosed := hclosed) (hleft := hleft) (hright := hright))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed) (hleft := hleft) (hright := hright))).1
  have hc : (NK1.map (sndNonUnitalHom (hclosed := hclosed) (hleft := hleft)
      (hright := hright))).comp (NK1.map diagNonUnitalHom) = AddMonoidHom.id _ := by
    rw [← NK1.map_comp, sndNonUnitalHom_comp_diag, NK1.map_id]
  rw [map_incl_projNK1, show NK1.map sndNonUnitalHom (NK1.map diagNonUnitalHom e) = e from
    DFunLike.congr_fun hc e, sub_self, map_zero]

/-- Functorial non-unital morphism $D(E_1, I_1) \to⋆ₙₐ D(E_2, I_2)$ induced by a pair $(f_E, f_I)$
commuting with the ideal inclusions. -/
@[expose] def mapPairNonUnital {I₂ E₂ : Type*} [NonUnitalCStarAlgebra I₂] [CStarAlgebra E₂]
    {ι₂ : I₂ →⋆ₙₐ[ℂ] E₂} {hclosed₂ : IsClosed (Set.range ι₂)}
    {hleft₂ : ∀ e : E₂, ∀ x : I₂, ∃ y : I₂, ι₂ y = e * ι₂ x}
    {hright₂ : ∀ x : I₂, ∀ e : E₂, ∃ y : I₂, ι₂ y = ι₂ x * e}
    (fE : E →⋆ₙₐ[ℂ] E₂) (fI : I →⋆ₙₐ[ℂ] I₂)
    (hcomm : fE.comp ι = ι₂.comp fI) :
    IdealDouble ι hclosed hleft hright →⋆ₙₐ[ℂ] IdealDouble ι₂ hclosed₂ hleft₂ hright₂ where
  toFun p := mk (fE (fst p)) (fE (snd p)) (by
    obtain ⟨x, hx⟩ := p.property
    refine ⟨fI x, ?_⟩
    have hc : fE (ι x) = ι₂ (fI x) := DFunLike.congr_fun hcomm x
    rw [← hc, hx, map_sub]; rfl)
  map_zero' := ext (map_zero fE) (map_zero fE)
  map_add' p q := ext (map_add fE _ _) (map_add fE _ _)
  map_smul' c p := ext (map_smul fE c _) (map_smul fE c _)
  map_mul' p q := ext (map_mul fE _ _) (map_mul fE _ _)
  map_star' p := ext (map_star fE _) (map_star fE _)

/-- Naturality of `IdealDouble.projNK0` with respect to `IdealDouble.mapPairNonUnital`. -/
lemma projNK0_mapPair {I₂ E₂ : Type*} [NonUnitalCStarAlgebra I₂] [CStarAlgebra E₂]
    {ι₂ : I₂ →⋆ₙₐ[ℂ] E₂} {hclosed₂ : IsClosed (Set.range ι₂)}
    {hleft₂ : ∀ e : E₂, ∀ x : I₂, ∃ y : I₂, ι₂ y = e * ι₂ x}
    {hright₂ : ∀ x : I₂, ∀ e : E₂, ∃ y : I₂, ι₂ y = ι₂ x * e}
    (hι : Function.Injective ι) (hι₂ : Function.Injective ι₂)
    (fE : E →⋆ₙₐ[ℂ] E₂) (fI : I →⋆ₙₐ[ℂ] I₂)
    (hcomm : fE.comp ι = ι₂.comp fI)
    (g : NK0 (IdealDouble ι hclosed hleft hright)) :
    projNK0 hι₂ (NK0.map (mapPairNonUnital (hclosed := hclosed) (hleft := hleft)
        (hright := hright) (hclosed₂ := hclosed₂) (hleft₂ := hleft₂) (hright₂ := hright₂)
        fE fI hcomm) g) =
      NK0.map fI (projNK0 hι g) := by
  apply (nk0_split_exact (incl_injective (hclosed := hclosed₂) (hleft := hleft₂)
    (hright := hright₂) hι₂) (exact (hclosed := hclosed₂) (hleft := hleft₂) (hright := hright₂))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed₂) (hleft := hleft₂) (hright := hright₂))).1
  let F := mapPairNonUnital (hclosed := hclosed) (hleft := hleft) (hright := hright)
    (hclosed₂ := hclosed₂) (hleft₂ := hleft₂) (hright₂ := hright₂) fE fI hcomm
  have hc_incl : F.comp incl = incl.comp fI :=
    NonUnitalStarAlgHom.ext fun x ↦ ext (DFunLike.congr_fun hcomm x) (map_zero fE)
  rw [map_incl_projNK0, ← AddMonoidHom.comp_apply (NK0.map incl), ← NK0.map_comp, ← hc_incl,
    NK0.map_comp, AddMonoidHom.comp_apply, map_incl_projNK0, map_sub]
  congr 1
  simp only [← AddMonoidHom.comp_apply, ← NK0.map_comp]
  exact DFunLike.congr_fun (congrArg NK0.map (NonUnitalStarAlgHom.ext fun _ ↦ ext rfl rfl)) g

/-- Naturality of `IdealDouble.projNK1` with respect to `IdealDouble.mapPairNonUnital`. -/
lemma projNK1_mapPair {I₂ E₂ : Type*} [NonUnitalCStarAlgebra I₂] [CStarAlgebra E₂]
    [PartialOrder I] [StarOrderedRing I] [PartialOrder E] [StarOrderedRing E]
    [PartialOrder I₂] [StarOrderedRing I₂] [PartialOrder E₂] [StarOrderedRing E₂]
    {ι₂ : I₂ →⋆ₙₐ[ℂ] E₂} {hclosed₂ : IsClosed (Set.range ι₂)}
    {hleft₂ : ∀ e : E₂, ∀ x : I₂, ∃ y : I₂, ι₂ y = e * ι₂ x}
    {hright₂ : ∀ x : I₂, ∀ e : E₂, ∃ y : I₂, ι₂ y = ι₂ x * e}
    (hι : Function.Injective ι) (hι₂ : Function.Injective ι₂)
    (fE : E →⋆ₙₐ[ℂ] E₂) (fI : I →⋆ₙₐ[ℂ] I₂)
    (hcomm : fE.comp ι = ι₂.comp fI)
    (g : NK1 (IdealDouble ι hclosed hleft hright)) :
    projNK1 hι₂ (NK1.map (mapPairNonUnital (hclosed := hclosed) (hleft := hleft)
        (hright := hright) (hclosed₂ := hclosed₂) (hleft₂ := hleft₂) (hright₂ := hright₂)
        fE fI hcomm) g) =
      NK1.map fI (projNK1 hι g) := by
  apply (nk1_split_exact (incl_injective (hclosed := hclosed₂) (hleft := hleft₂)
    (hright := hright₂) hι₂) (exact (hclosed := hclosed₂) (hleft := hleft₂) (hright := hright₂))
    (sndNonUnitalHom_comp_diag (hclosed := hclosed₂) (hleft := hleft₂) (hright := hright₂))).1
  let F := mapPairNonUnital (hclosed := hclosed) (hleft := hleft) (hright := hright)
    (hclosed₂ := hclosed₂) (hleft₂ := hleft₂) (hright₂ := hright₂) fE fI hcomm
  have hc_incl : F.comp incl = incl.comp fI :=
    NonUnitalStarAlgHom.ext fun x ↦ ext (DFunLike.congr_fun hcomm x) (map_zero fE)
  rw [map_incl_projNK1, ← AddMonoidHom.comp_apply (NK1.map incl), ← NK1.map_comp, ← hc_incl,
    NK1.map_comp, AddMonoidHom.comp_apply, map_incl_projNK1, map_sub]
  congr 1
  simp only [← AddMonoidHom.comp_apply, ← NK1.map_comp]
  exact DFunLike.congr_fun (congrArg NK1.map (NonUnitalStarAlgHom.ext fun _ ↦ ext rfl rfl)) g

end IdealDouble

end IdealDoubleSec

/-! ### Section 2: Compact Idealizer on `HilbertSeq K` -/

section CompactIdealizerSec

variable {K T : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [CStarAlgebra T]

/-- The idealizer (multiplier subalgebra) of $\mathcal{K}_\rho(T)$ inside
$\mathcal{B}(\ell^2(\mathbb{N}, K))$. -/
@[expose] def compactIdealizerSubalgebra (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    StarSubalgebra ℂ (HilbertSeq K →L[ℂ] HilbertSeq K) where
  carrier := {X | ∀ y ∈ compactSubalgebra (toNonUnitalRep ρ),
    X * y ∈ compactSubalgebra (toNonUnitalRep ρ) ∧ y * X ∈ compactSubalgebra (toNonUnitalRep ρ)}
  mul_mem' {X Y} hX hY y hy :=
    ⟨by rw [mul_assoc]; exact (hX _ (hY y hy).1).1,
     by rw [← mul_assoc]; exact (hY _ (hX y hy).2).2⟩
  one_mem' y hy := ⟨by simpa using hy, by simpa using hy⟩
  add_mem' {X Y} hX hY y hy :=
    ⟨by rw [add_mul]; exact add_mem (hX y hy).1 (hY y hy).1,
     by rw [mul_add]; exact add_mem (hX y hy).2 (hY y hy).2⟩
  zero_mem' _ _ := ⟨by simp, by simp⟩
  algebraMap_mem' c y hy :=
    ⟨by rw [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul]
        exact SMulMemClass.smul_mem c hy,
     by rw [Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one]
        exact SMulMemClass.smul_mem c hy⟩
  star_mem' {X} hX y hy :=
    ⟨by simpa only [star_mul, star_star] using star_mem (hX (star y) (star_mem hy)).2,
     by simpa only [star_mul, star_star] using star_mem (hX (star y) (star_mem hy)).1⟩

/-- Norm-closedness of `compactIdealizerSubalgebra ρ`. -/
instance isClosed_compactIdealizerSubalgebra (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsClosed (compactIdealizerSubalgebra ρ : Set (HilbertSeq K →L[ℂ] HilbertSeq K)) := by
  have heq : (compactIdealizerSubalgebra ρ : Set (HilbertSeq K →L[ℂ] HilbertSeq K)) =
      ⋂ y : compactSubalgebra (toNonUnitalRep ρ),
        ({X | X * y.val ∈ compactSubalgebra (toNonUnitalRep ρ)} ∩
          {X | y.val * X ∈ compactSubalgebra (toNonUnitalRep ρ)}) := by
    ext X; simp [compactIdealizerSubalgebra]
  rw [heq]
  exact isClosed_iInter fun y ↦
    ((isClosed_compactSubalgebra (toNonUnitalRep ρ)).preimage
      (continuous_id.mul continuous_const)).inter
    ((isClosed_compactSubalgebra (toNonUnitalRep ρ)).preimage
      (continuous_const.mul continuous_id))

/-- Wrapper type for the idealizer of $\mathcal{K}_\rho(T)$ in
$\mathcal{B}(\ell^2(\mathbb{N}, K))$. -/
@[expose] def CompactIdealizer (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : Type _ :=
  compactIdealizerSubalgebra ρ

/-- Canonical $C^*$-algebra structure on `CompactIdealizer ρ`. -/
noncomputable instance instCStarAlgebraCompactIdealizer (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CStarAlgebra (CompactIdealizer ρ) :=
  inferInstanceAs (CStarAlgebra (compactIdealizerSubalgebra ρ))

/-- Spectral partial order on `CompactIdealizer ρ`. -/
noncomputable instance instPartialOrderCompactIdealizer
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : PartialOrder (CompactIdealizer ρ) :=
  CStarAlgebra.spectralOrder (CompactIdealizer ρ)

/-- Spectral `StarOrderedRing` structure on `CompactIdealizer ρ`. -/
noncomputable instance instStarOrderedRingCompactIdealizer
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : StarOrderedRing (CompactIdealizer ρ) :=
  CStarAlgebra.spectralOrderedRing (CompactIdealizer ρ)

namespace CompactIdealizer

/-- Underlying operator in $\mathcal{B}(\ell^2(\mathbb{N}, K))$. -/
@[expose] def val (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X : CompactIdealizer ρ) :
    HilbertSeq K →L[ℂ] HilbertSeq K := Subtype.val X

/-- Extensionality for `CompactIdealizer ρ` via underlying operators. -/
lemma ext {ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)} {X Y : CompactIdealizer ρ}
    (h : val ρ X = val ρ Y) : X = Y := Subtype.ext h

/-- Underlying operator of `1` in `CompactIdealizer ρ`. -/
@[simp] lemma val_one (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : val ρ 1 = 1 := rfl

/-- Underlying operator of `0` in `CompactIdealizer ρ`. -/
@[simp] lemma val_zero (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : val ρ 0 = 0 := rfl

/-- `CompactIdealizer.val` preserves addition. -/
@[simp] lemma val_add (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X Y : CompactIdealizer ρ) :
    val ρ (X + Y) = val ρ X + val ρ Y := rfl

/-- `CompactIdealizer.val` preserves subtraction. -/
@[simp] lemma val_sub (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X Y : CompactIdealizer ρ) :
    val ρ (X - Y) = val ρ X - val ρ Y := rfl

/-- `CompactIdealizer.val` preserves multiplication. -/
@[simp] lemma val_mul (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X Y : CompactIdealizer ρ) :
    val ρ (X * Y) = val ρ X * val ρ Y := rfl

/-- `CompactIdealizer.val` preserves scalar multiplication. -/
@[simp] lemma val_smul (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (c : ℂ) (X : CompactIdealizer ρ) :
    val ρ (c • X) = c • val ρ X := rfl

/-- `CompactIdealizer.val` preserves the star involution. -/
@[simp] lemma val_star (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X : CompactIdealizer ρ) :
    val ρ (star X) = star (val ρ X) := rfl

/-- Inclusion of $\mathcal{K}_\rho(T)$ as a closed two-sided ideal of `CompactIdealizer ρ`. -/
@[expose] noncomputable def inclCompact (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CompactStabAlg (toNonUnitalRep ρ) →⋆ₙₐ[ℂ] CompactIdealizer ρ :=
  { toFun := fun k ↦
      ⟨compactVal (toNonUnitalRep ρ) k, fun _ hy ↦ ⟨mul_mem k.property hy, mul_mem hy k.property⟩⟩,
    map_zero' := ext rfl, map_add' := fun _ _ ↦ ext rfl, map_smul' := fun _ _ ↦ ext rfl,
    map_mul' := fun _ _ ↦ ext rfl, map_star' := fun _ ↦ ext rfl }

/-- Underlying operator of `CompactIdealizer.inclCompact ρ k`. -/
@[simp] lemma val_inclCompact (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K))
    (k : CompactStabAlg (toNonUnitalRep ρ)) :
    val ρ (inclCompact ρ k) = compactVal (toNonUnitalRep ρ) k := rfl

/-- `CompactIdealizer.inclCompact ρ` is isometric. -/
lemma inclCompact_isometry (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : Isometry (inclCompact ρ) :=
  AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl

/-- `CompactIdealizer.inclCompact ρ` is injective. -/
lemma inclCompact_injective (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : Function.Injective (inclCompact ρ) :=
  (inclCompact_isometry ρ).injective

/-- The range of `CompactIdealizer.inclCompact ρ` is closed. -/
lemma isClosed_range_inclCompact (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsClosed (Set.range (inclCompact ρ)) :=
  (inclCompact_isometry ρ).isClosedEmbedding.isClosed_range

/-- Left-ideal absorption of `CompactIdealizer.inclCompact ρ` inside `CompactIdealizer ρ`. -/
lemma inclCompact_left_ideal (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (X : CompactIdealizer ρ)
    (k : CompactStabAlg (toNonUnitalRep ρ)) :
    ∃ k' : CompactStabAlg (toNonUnitalRep ρ), inclCompact ρ k' = X * inclCompact ρ k :=
  ⟨compactMk (toNonUnitalRep ρ) (val ρ X * compactVal (toNonUnitalRep ρ) k)
    (X.property _ k.property).1, ext rfl⟩

/-- Right-ideal absorption of `CompactIdealizer.inclCompact ρ` inside `CompactIdealizer ρ`. -/
lemma inclCompact_right_ideal (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K))
    (k : CompactStabAlg (toNonUnitalRep ρ)) (X : CompactIdealizer ρ) :
    ∃ k' : CompactStabAlg (toNonUnitalRep ρ), inclCompact ρ k' = inclCompact ρ k * X :=
  ⟨compactMk (toNonUnitalRep ρ) (compactVal (toNonUnitalRep ρ) k * val ρ X)
    (X.property _ k.property).2, ext rfl⟩

/-- The unilateral shift `hilbertShift K` as an isometry in `CompactIdealizer ρ`. -/
@[expose] noncomputable def shift (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : CompactIdealizer ρ :=
  ⟨hilbertShift K, fun y hy ↦
    ⟨hilbertShift_mul_mem_compactSubalgebra (toNonUnitalRep ρ) hy,
     by simpa only [star_mul, star_star] using
          star_mem (star_hilbertShift_mul_mem_compactSubalgebra (toNonUnitalRep ρ) (star_mem hy))⟩⟩

/-- Underlying operator of `CompactIdealizer.shift ρ`. -/
@[simp] lemma val_shift (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : val ρ (shift ρ) = hilbertShift K := rfl

/-- Isometry relation `star (shift ρ) * shift ρ = 1`. -/
lemma star_shift_mul_shift (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) : star (shift ρ) * shift ρ = 1 :=
  ext (star_hilbertShift_mul_self K)

/-- Matrix unit $E_{i, j}(x) = V_i \rho(x) V_j^*$ in $\mathcal{K}_\rho(T)$. -/
@[expose] noncomputable def matUnit (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (i j : ℕ) (x : T) :
    CompactStabAlg (toNonUnitalRep ρ) :=
  compactMk (toNonUnitalRep ρ) ((coordIncl K i).comp ((ρ x).comp (coordEval K j)))
    (coordIncl_comp_rep_comp_coordEval_mem_compactSubalgebra (toNonUnitalRep ρ) i j x)

/-- Underlying operator of the matrix unit `CompactIdealizer.matUnit ρ i j x`. -/
@[simp] lemma compactVal_matUnit (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (i j : ℕ) (x : T) :
    compactVal (toNonUnitalRep ρ) (matUnit ρ i j x) =
      (coordIncl K i).comp ((ρ x).comp (coordEval K j)) := rfl

/-- The `(0, 0)` matrix unit coincides with the top-left corner `compactTopLeft`. -/
lemma matUnit_zero_zero (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (x : T) :
    matUnit ρ 0 0 x = compactTopLeft (toNonUnitalRep ρ) x :=
  compactVal_injective (toNonUnitalRep ρ)
    (by rw [compactVal_matUnit, compactVal_compactTopLeft]; rfl)

private lemma mem_iSup_compactEmbed_h {H B : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [NonUnitalCStarAlgebra B]
    (π : B →⋆ₙₐ[ℂ] (H →L[ℂ] H)) {y : HilbertSeq H →L[ℂ] HilbertSeq H}
    (hy : y ∈ (⨆ k : ℕ, (compactEmbed π (k + 1)).range :
      NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H))) :
    ∃ (n : ℕ) (M : NonUnitalMatrix (n + 1) B), compactEmbed π (n + 1) M = y := by
  have hmono : Monotone (fun k : ℕ ↦ (compactEmbed π (k + 1)).range) := fun k m hkm _ ⟨M, hM⟩ ↦
    ⟨nonUnitalMatrixPad (Nat.add_le_add_right hkm 1) M, by
      rw [← hM]; exact DFunLike.congr_fun (compactEmbed_comp_pad π (Nat.add_le_add_right hkm 1)) M⟩
  have hdir := hmono.directed_le
  let U : NonUnitalStarSubalgebra ℂ (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    { carrier := ⋃ k : ℕ, ((compactEmbed π (k + 1)).range : Set (HilbertSeq H →L[ℂ] HilbertSeq H))
      add_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j; exact Set.mem_iUnion.mpr ⟨m, add_mem (him hi) (hjm hj)⟩
      zero_mem' := Set.mem_iUnion.mpr ⟨0, zero_mem (compactEmbed π 1).range⟩
      mul_mem' := fun {u v} hu hv ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu; obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
        obtain ⟨m, him, hjm⟩ := hdir i j; exact Set.mem_iUnion.mpr ⟨m, mul_mem (him hi) (hjm hj)⟩
      smul_mem' := fun c {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu
        exact Set.mem_iUnion.mpr ⟨i, SMulMemClass.smul_mem c hi⟩
      star_mem' := fun {u} hu ↦ by
        obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hu; exact Set.mem_iUnion.mpr ⟨i, star_mem hi⟩ }
  exact Set.mem_iUnion.mp ((iSup_le fun k _ hz ↦ Set.mem_iUnion.mpr ⟨k, hz⟩ : _ ≤ U) hy)

/-- Twisted diagonal representation $a \mapsto \mathrm{diag}(\rho(f(\alpha^{-k}(a))))$ inside
`CompactIdealizer ρ`. -/
@[expose] noncomputable def twistDiag {A : Type*} [CStarAlgebra A]
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (f : A →⋆ₐ[ℂ] T) (α : A ≃⋆ₐ[ℂ] A) :
    A →⋆ₐ[ℂ] CompactIdealizer ρ :=
  have hleft_mem : ∀ (a : A) {y : HilbertSeq K →L[ℂ] HilbertSeq K},
      y ∈ compactSubalgebra (toNonUnitalRep ρ) →
        twistDiagRep (ρ.comp f) α a * y ∈ compactSubalgebra (toNonUnitalRep ρ) := by
    intro a y hy
    refine closure_minimal (fun z hz ↦ ?_)
      ((isClosed_compactSubalgebra (toNonUnitalRep ρ)).preimage
        (continuous_const.mul continuous_id)) hy
    obtain ⟨n, M, rfl⟩ := mem_iSup_compactEmbed_h (toNonUnitalRep ρ) hz
    let M' : NonUnitalMatrix (n + 1) T :=
      ⟨CStarMatrix.ofMatrix (Matrix.of fun i j ↦
          Unitization.inr (f (autZp α (-(i.val : ℤ)) a) *
            (nonUnitalMatrixVal (n + 1) T M i j).snd)),
        fun i j ↦ by change unitizationFstHom T (Unitization.inr _) = 0; simp⟩
    have heq : twistDiagRep (ρ.comp f) α a * compactEmbed (toNonUnitalRep ρ) (n + 1) M =
        compactEmbed (toNonUnitalRep ρ) (n + 1) M' := by
      change twistDiagRep (ρ.comp f) α a * (∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (coordIncl K i.val).comp
            ((ρ (nonUnitalMatrixVal (n + 1) T M i j).snd).comp (coordEval K j.val))) =
        ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
          (coordIncl K i.val).comp
            ((ρ (nonUnitalMatrixVal (n + 1) T M' i j).snd).comp (coordEval K j.val))
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (twistDiagRep (ρ.comp f) α a).comp ((coordIncl K i.val).comp
          ((ρ (nonUnitalMatrixVal (n + 1) T M i j).snd).comp (coordEval K j.val))) = _
      rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
        ContinuousLinearMap.comp_assoc,
        ← ContinuousLinearMap.comp_assoc ((ρ.comp f) (autZp α (-(i.val : ℤ)) a)),
        show ((ρ.comp f) (autZp α (-(i.val : ℤ)) a)).comp
          (ρ (nonUnitalMatrixVal (n + 1) T M i j).snd) =
          ρ (nonUnitalMatrixVal (n + 1) T M' i j).snd from (map_mul ρ _ _).symm]
    change twistDiagRep (ρ.comp f) α a * compactEmbed (toNonUnitalRep ρ) (n + 1) M ∈
      compactSubalgebra (toNonUnitalRep ρ)
    rw [heq]
    exact NonUnitalStarSubalgebra.le_topologicalClosure _
      (le_iSup (fun k ↦ (compactEmbed (toNonUnitalRep ρ) (k + 1)).range) n ⟨M', rfl⟩)
  { toFun := fun a ↦ ⟨twistDiagRep (ρ.comp f) α a, fun y hy ↦
      ⟨hleft_mem a hy, by
        simpa only [star_mul, star_star, map_star] using
          star_mem (hleft_mem (star a) (star_mem hy))⟩⟩
    map_one' := ext (map_one _), map_mul' := fun a b ↦ ext (map_mul _ a b)
    map_zero' := ext (map_zero _), map_add' := fun a b ↦ ext (map_add _ a b)
    commutes' := fun c ↦ ext ((twistDiagRep (ρ.comp f) α).commutes c)
    map_star' := fun a ↦ ext (map_star _ a) }

/-- Underlying operator of `CompactIdealizer.twistDiag ρ f α a`. -/
@[simp] lemma val_twistDiag {A : Type*} [CStarAlgebra A]
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (f : A →⋆ₐ[ℂ] T) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    val ρ (twistDiag ρ f α a) = twistDiagRep (ρ.comp f) α a := rfl

/-- Covariance relation between `CompactIdealizer.shift` and `CompactIdealizer.twistDiag`. -/
lemma shift_mul_twistDiag {A : Type*} [CStarAlgebra A]
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (f : A →⋆ₐ[ℂ] T) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    shift ρ * twistDiag ρ f α a = twistDiag ρ f α (α a) * shift ρ :=
  ext (hilbertShift_mul_twistDiagRep (ρ.comp f) α a)

/-- Decomposition `shift ρ = E_{1,0}(1) + S^2 S^*` in `CompactIdealizer ρ`. -/
lemma shift_eq_matUnit_add (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    shift ρ = inclCompact ρ (matUnit ρ 1 0 1) + shift ρ * shift ρ * star (shift ρ) := by
  apply ext
  change hilbertShift K = (coordIncl K 1).comp ((ρ 1).comp (coordEval K 0)) +
    hilbertShift K * hilbertShift K * star (hilbertShift K)
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp]
  have h1 : (coordIncl K 1).comp (coordEval K 0) =
      hilbertShift K * ((coordIncl K 0).comp (coordEval K 0)) := by
    change _ = (hilbertShift K).comp ((coordIncl K 0).comp (coordEval K 0))
    rw [← ContinuousLinearMap.comp_assoc, hilbertShift_comp_coordIncl]
  rw [h1, mul_assoc, ← mul_add, hilbertShift_mul_star, add_sub_cancel, mul_one]

/-- Compression of `twistDiag ρ f α a` by the defect projection `1 - S S^*`. -/
lemma twistDiag_mul_one_sub_shift_mul_star {A : Type*} [CStarAlgebra A]
    (ρ : T →⋆ₐ[ℂ] (K →L[ℂ] K)) (f : A →⋆ₐ[ℂ] T) (α : A ≃⋆ₐ[ℂ] A) (a : A) :
    twistDiag ρ f α a * (1 - shift ρ * star (shift ρ)) =
      inclCompact ρ (compactTopLeft (toNonUnitalRep ρ) (f a)) := by
  apply ext
  change twistDiagRep (ρ.comp f) α a * (1 - hilbertShift K * star (hilbertShift K)) =
    compactVal (toNonUnitalRep ρ) (compactTopLeft (toNonUnitalRep ρ) (f a))
  rw [hilbertShift_mul_star, sub_sub_cancel, compactVal_compactTopLeft]
  change (twistDiagRep (ρ.comp f) α a).comp ((coordIncl K 0).comp (coordEval K 0)) =
    (coordIncl K 0).comp ((ρ (f a)).comp (coordEval K 0))
  rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
    ContinuousLinearMap.comp_assoc]
  simp

end CompactIdealizer

end CompactIdealizerSec

/-! ### Section 3: Cuntz Three-Term Homotopy and `K_*(baseIncl)` Bijectivity -/

section CuntzHomotopy

private lemma pvToeplitz_incl_isClosed_range {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) :
    IsClosed (Set.range (PVToeplitz.incl π α)) := by
  have heq : Set.range (PVToeplitz.incl π α) =
      {x : PVToeplitz π α | (PVToeplitz.symHom π α).toNonUnitalStarAlgHom x = 0} := by
    ext x; exact (PVToeplitz.exact π α x).symm
  rw [heq]
  exact isClosed_singleton.preimage (map_continuous (PVToeplitz.symHom π α))

private lemma pvToeplitz_incl_left_ideal {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (e : PVToeplitz π α) (k : CompactStabAlg (toNonUnitalRep π)) :
    ∃ k' : CompactStabAlg (toNonUnitalRep π),
      PVToeplitz.incl π α k' = e * PVToeplitz.incl π α k :=
  (PVToeplitz.exact π α _).mp (by
    change PVToeplitz.sym π α (e * PVToeplitz.incl π α k) = 0
    rw [PVToeplitz.sym_mul, PVToeplitz.sym_incl, mul_zero])

private lemma pvToeplitz_incl_right_ideal {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A)
    (k : CompactStabAlg (toNonUnitalRep π)) (e : PVToeplitz π α) :
    ∃ k' : CompactStabAlg (toNonUnitalRep π),
      PVToeplitz.incl π α k' = PVToeplitz.incl π α k * e :=
  (PVToeplitz.exact π α _).mp (by
    change PVToeplitz.sym π α (PVToeplitz.incl π α k * e) = 0
    rw [PVToeplitz.sym_mul, PVToeplitz.sym_incl, zero_mul])

private lemma pvToeplitz_incl_matUnit {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    (π : A →⋆ₐ[ℂ] (H →L[ℂ] H)) (α : A ≃⋆ₐ[ℂ] A) (i j : ℕ) (a : A) :
    PVToeplitz.incl π α (CompactIdealizer.matUnit π i j a) =
      PVToeplitz.iso π α ^ i * PVToeplitz.baseIncl π α a *
        (1 - PVToeplitz.iso π α * star (PVToeplitz.iso π α)) * star (PVToeplitz.iso π α) ^ j := by
  apply PVToeplitz.ext π α
  · change (coordIncl H i).comp ((π a).comp (coordEval H j)) =
      hilbertShift H ^ i * twistDiagRep π α a * (1 - hilbertShift H * star (hilbertShift H)) *
        star (hilbertShift H) ^ j
    rw [mul_assoc (hilbertShift H ^ i), hilbertShift_mul_star, sub_sub_cancel]
    have h0 : twistDiagRep π α a * ((coordIncl H 0).comp (coordEval H 0)) =
        (coordIncl H 0).comp ((π a).comp (coordEval H 0)) := by
      change (twistDiagRep π α a).comp ((coordIncl H 0).comp (coordEval H 0)) = _
      rw [← ContinuousLinearMap.comp_assoc, twistDiagRep_comp_coordIncl,
        ContinuousLinearMap.comp_assoc]
      simp
    rw [h0]
    have hpowL : ∀ (m : ℕ), (hilbertShift H ^ m).comp (coordIncl H 0) = coordIncl H m := fun m ↦ by
      induction m with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ m ih =>
        rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_assoc, ih,
          hilbertShift_comp_coordIncl]
    have hpowR : ∀ (m : ℕ), (coordEval H 0).comp (star (hilbertShift H) ^ m) =
        coordEval H m := fun m ↦ by
      induction m with
      | zero => simp [ContinuousLinearMap.one_def]
      | succ m ih =>
        rw [pow_succ, ContinuousLinearMap.mul_def, ← ContinuousLinearMap.comp_assoc, ih,
          coordEval_comp_star_hilbertShift]
    change (coordIncl H i).comp ((π a).comp (coordEval H j)) =
      ((hilbertShift H ^ i).comp ((coordIncl H 0).comp ((π a).comp (coordEval H 0)))).comp
        (star (hilbertShift H) ^ j)
    rw [← ContinuousLinearMap.comp_assoc (hilbertShift H ^ i), hpowL,
      ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hpowR]
  · change (0 : CrossedProductZ π α) =
      (CrossedProductZ.shift π α : CrossedProductZ π α) ^ i * CrossedProductZ.incl π α a *
        (1 - (CrossedProductZ.shift π α : CrossedProductZ π α) *
          star (CrossedProductZ.shift π α : CrossedProductZ π α)) *
        star (CrossedProductZ.shift π α : CrossedProductZ π α) ^ j
    rw [Unitary.mul_star_self_of_mem (CrossedProductZ.shift π α).property, sub_self, mul_zero,
      zero_mul]

private lemma coordEval_comp_hilbertShift_zero {K : Type*}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] :
    (coordEval K 0).comp (hilbertShift K) = 0 := by ext f; simp

private noncomputable def cuntzPhi0 {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    PVToeplitz π α →⋆ₙₐ[ℂ]
      IdealDouble (PVToeplitz.incl π α) (pvToeplitz_incl_isClosed_range π α)
        (pvToeplitz_incl_left_ideal π α) (pvToeplitz_incl_right_ideal π α) :=
  { toFun := fun x ↦ IdealDouble.mk x (PVToeplitz.beta1 hπ α x) ((PVToeplitz.exact π α _).mp (by
      change PVToeplitz.sym π α (x - PVToeplitz.beta1 hπ α x) = 0
      rw [PVToeplitz.sym_sub, PVToeplitz.sym_beta1, sub_self])),
    map_zero' := IdealDouble.ext rfl (map_zero _),
    map_add' := fun x y ↦ IdealDouble.ext rfl (map_add _ x y),
    map_smul' := fun c x ↦ IdealDouble.ext rfl (map_smul _ c x),
    map_mul' := fun x y ↦ IdealDouble.ext rfl (map_mul _ x y),
    map_star' := fun x ↦ IdealDouble.ext rfl (map_star _ x) }

private noncomputable def cuntzMu0 {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    PVToeplitz π α →⋆ₐ[ℂ] CompactIdealizer πT :=
  PVToeplitz.lift hπ α (CompactIdealizer.twistDiag πT (PVToeplitz.baseIncl π α) α)
    (CompactIdealizer.shift πT) (CompactIdealizer.star_shift_mul_shift πT)
    (CompactIdealizer.shift_mul_twistDiag πT (PVToeplitz.baseIncl π α) α)

private lemma cuntzMu0_incl_mem {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K))
    (k : CompactStabAlg (toNonUnitalRep π)) :
    ∃ k' : CompactStabAlg (toNonUnitalRep πT),
      CompactIdealizer.inclCompact πT k' = cuntzMu0 hπ α πT (PVToeplitz.incl π α k) := by
  let i_T := PVToeplitz.incl π α
  let i_M := CompactIdealizer.inclCompact πT
  let S_M := CompactIdealizer.shift πT
  let μ₀ := cuntzMu0 hπ α πT
  let S_cl : Set (HilbertSeq H →L[ℂ] HilbertSeq H) :=
    {x | ∃ hx : x ∈ compactSubalgebra (toNonUnitalRep π),
      ∃ k' : CompactStabAlg (toNonUnitalRep πT),
        i_M k' = μ₀ (i_T (compactMk (toNonUnitalRep π) x hx))}
  suffices hS : compactVal (toNonUnitalRep π) k ∈ S_cl by
    obtain ⟨_, k', hk''⟩ := hS; exact ⟨k', hk''⟩
  have hS_closed : IsClosed S_cl := by
    have hpre : IsClosed ((μ₀.toNonUnitalStarAlgHom.comp i_T) ⁻¹' Set.range i_M) :=
      (CompactIdealizer.isClosed_range_inclCompact πT).preimage
        (map_continuous (μ₀.toNonUnitalStarAlgHom.comp i_T))
    have hiso : Isometry (compactVal (toNonUnitalRep π)) :=
      AddMonoidHomClass.isometry_of_norm _ fun _ ↦ rfl
    have himg : S_cl = compactVal (toNonUnitalRep π) ''
        ((μ₀.toNonUnitalStarAlgHom.comp i_T) ⁻¹' Set.range i_M) := by
      ext x; constructor
      · rintro ⟨hx, k', hk'⟩; exact ⟨compactMk (toNonUnitalRep π) x hx, ⟨k', hk'⟩, rfl⟩
      · rintro ⟨z, ⟨k', hk'⟩, rfl⟩; exact ⟨z.property, k', hk'⟩
    rw [himg]; exact hiso.isClosedEmbedding.isClosedMap _ hpre
  refine closure_minimal (fun z hz ↦ ?_) hS_closed k.property
  obtain ⟨n, Mat, rfl⟩ := CompactIdealizer.mem_iSup_compactEmbed_h (toNonUnitalRep π) hz
  have hMat_mem : compactEmbed (toNonUnitalRep π) (n + 1) Mat ∈
      compactSubalgebra (toNonUnitalRep π) :=
    NonUnitalStarSubalgebra.le_topologicalClosure _
      (le_iSup (fun m ↦ (compactEmbed (toNonUnitalRep π) (m + 1)).range) n ⟨Mat, rfl⟩)
  refine ⟨hMat_mem, ?_⟩
  have hsum : compactMk (toNonUnitalRep π)
      (compactEmbed (toNonUnitalRep π) (n + 1) Mat) hMat_mem =
      ∑ i : Fin (n + 1), ∑ j : Fin (n + 1),
        CompactIdealizer.matUnit π i.val j.val (nonUnitalMatrixVal (n + 1) A Mat i j).snd := by
    apply compactVal_injective (toNonUnitalRep π)
    simp only [compactVal_mk, map_sum, CompactIdealizer.compactVal_matUnit]; rfl
  change ∃ k', i_M k' =
    μ₀ (i_T (compactMk (toNonUnitalRep π) (compactEmbed (toNonUnitalRep π) (n + 1) Mat) hMat_mem))
  rw [hsum, map_sum, map_sum]
  have hunit : ∀ (i j : ℕ) (a : A),
      ∃ k', i_M k' = μ₀ (i_T (CompactIdealizer.matUnit π i j a)) := fun i j a ↦ by
    dsimp only [i_T]
    rw [pvToeplitz_incl_matUnit, map_mul, map_mul, map_mul, map_pow, map_pow, map_sub, map_one,
      map_mul, map_star]
    dsimp only [μ₀, cuntzMu0]
    rw [PVToeplitz.lift_iso, PVToeplitz.lift_baseIncl]
    rw [mul_assoc (CompactIdealizer.shift πT ^ i),
      CompactIdealizer.twistDiag_mul_one_sub_shift_mul_star]
    obtain ⟨k1, hk1⟩ := CompactIdealizer.inclCompact_left_ideal πT (S_M ^ i)
      (compactTopLeft (toNonUnitalRep πT) (PVToeplitz.baseIncl π α a))
    obtain ⟨k2, hk2⟩ := CompactIdealizer.inclCompact_right_ideal πT k1 (star S_M ^ j)
    exact ⟨k2, by rw [hk2, hk1]⟩
  have hfin : ∀ {ι : Type} (s : Finset ι) (g : ι → CompactIdealizer πT),
      (∀ x ∈ s, ∃ k', i_M k' = g x) → ∃ k', i_M k' = ∑ x ∈ s, g x := by
    intro ι s g hg
    induction s using Finset.cons_induction with
    | empty => exact ⟨0, by simp⟩
    | cons x s hx ih =>
      obtain ⟨k1, hk1⟩ := hg x (Finset.mem_cons_self x s)
      obtain ⟨k2, hk2⟩ := ih fun y hy ↦ hg y (Finset.mem_cons_of_mem hy)
      exact ⟨k1 + k2, by rw [map_add, Finset.sum_cons, hk1, hk2]⟩
  exact hfin Finset.univ _ fun i _ ↦ by
    rw [map_sum, map_sum]; exact hfin Finset.univ _ fun j _ ↦ hunit i.val j.val _

private noncomputable def cuntzIotaTilde {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CompactStabAlg (toNonUnitalRep π) →⋆ₙₐ[ℂ]
      CompactStabAlg (toNonUnitalRep πT) where
  toFun k := (cuntzMu0_incl_mem hπ α πT k).choose
  map_zero' := CompactIdealizer.inclCompact_injective πT <| by
    simpa only [map_zero] using (cuntzMu0_incl_mem hπ α πT 0).choose_spec
  map_add' k₁ k₂ := CompactIdealizer.inclCompact_injective πT <| by
    have h := fun k ↦ (cuntzMu0_incl_mem hπ α πT k).choose_spec
    change CompactIdealizer.inclCompact πT _ = CompactIdealizer.inclCompact πT (_ + _)
    rw [h (k₁ + k₂), map_add (CompactIdealizer.inclCompact πT), h k₁, h k₂, map_add, map_add]
  map_smul' c k := CompactIdealizer.inclCompact_injective πT <| by
    have h := fun k ↦ (cuntzMu0_incl_mem hπ α πT k).choose_spec
    change CompactIdealizer.inclCompact πT _ = CompactIdealizer.inclCompact πT (_ • _)
    rw [h (c • k), map_smul (CompactIdealizer.inclCompact πT), h k, map_smul, map_smul]; rfl
  map_mul' k₁ k₂ := CompactIdealizer.inclCompact_injective πT <| by
    have h := fun k ↦ (cuntzMu0_incl_mem hπ α πT k).choose_spec
    change CompactIdealizer.inclCompact πT _ = CompactIdealizer.inclCompact πT (_ * _)
    rw [h (k₁ * k₂), map_mul (CompactIdealizer.inclCompact πT), h k₁, h k₂, map_mul, map_mul]
  map_star' k := CompactIdealizer.inclCompact_injective πT <| by
    have h := fun k ↦ (cuntzMu0_incl_mem hπ α πT k).choose_spec
    change CompactIdealizer.inclCompact πT _ = CompactIdealizer.inclCompact πT (star _)
    rw [h (star k), map_star (CompactIdealizer.inclCompact πT), h k, map_star, map_star]

private lemma cuntzIotaTilde_comm {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    (cuntzMu0 hπ α πT).toNonUnitalStarAlgHom.comp (PVToeplitz.incl π α) =
      (CompactIdealizer.inclCompact πT).comp (cuntzIotaTilde hπ α πT) :=
  NonUnitalStarAlgHom.ext fun k ↦ ((cuntzMu0_incl_mem hπ α πT k).choose_spec).symm

private lemma cuntzIotaTilde_kappa0 {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    (cuntzIotaTilde hπ α πT).comp (compactTopLeft (toNonUnitalRep π)) =
      (compactTopLeft (toNonUnitalRep πT)).comp
        (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom := by
  refine NonUnitalStarAlgHom.ext fun a ↦ CompactIdealizer.inclCompact_injective πT ?_
  have hc := DFunLike.congr_fun (cuntzIotaTilde_comm hπ α πT) (compactTopLeft (toNonUnitalRep π) a)
  change cuntzMu0 hπ α πT (PVToeplitz.incl π α (compactTopLeft (toNonUnitalRep π) a)) =
    CompactIdealizer.inclCompact πT
      (cuntzIotaTilde hπ α πT (compactTopLeft (toNonUnitalRep π) a)) at hc
  change CompactIdealizer.inclCompact πT
      (cuntzIotaTilde hπ α πT (compactTopLeft (toNonUnitalRep π) a)) =
    CompactIdealizer.inclCompact πT (compactTopLeft (toNonUnitalRep πT) (PVToeplitz.baseIncl π α a))
  rw [← hc, ← PVToeplitz.baseIncl_mul_proj_eq_compactTopLeft, map_mul, map_sub, map_one,
    map_mul, map_star]
  dsimp only [cuntzMu0]
  rw [PVToeplitz.lift_baseIncl, PVToeplitz.lift_iso]
  exact CompactIdealizer.twistDiag_mul_one_sub_shift_mul_star πT (PVToeplitz.baseIncl π α) α a

private noncomputable def cuntzW {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) (t : unitInterval) : CompactIdealizer πT :=
  ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) •
      CompactIdealizer.inclCompact πT (CompactIdealizer.matUnit πT 0 0 (PVToeplitz.iso π α))) +
    ((Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) •
      CompactIdealizer.inclCompact πT (CompactIdealizer.matUnit πT 1 0 1)) +
    CompactIdealizer.shift πT * CompactIdealizer.shift πT * star (CompactIdealizer.shift πT)

private lemma cuntzW_matUnit00_add_shift_mul_star {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    CompactIdealizer.inclCompact πT (CompactIdealizer.matUnit πT 0 0 1) +
      CompactIdealizer.shift πT * star (CompactIdealizer.shift πT) = 1 := by
  apply CompactIdealizer.ext
  change (coordIncl K 0).comp ((πT 1).comp (coordEval K 0)) +
      hilbertShift K * star (hilbertShift K) = 1
  rw [map_one, ContinuousLinearMap.one_def, ContinuousLinearMap.id_comp,
    hilbertShift_mul_star, add_sub_cancel]

private lemma cuntzW_props {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    Continuous (cuntzW α πT) ∧
      (∀ t, cuntzW α πT t - CompactIdealizer.shift πT ∈
        Set.range (CompactIdealizer.inclCompact πT)) ∧
      (∀ t, star (cuntzW α πT t) * cuntzW α πT t = 1) := by
  let V := PVToeplitz.iso π α
  let i_M := CompactIdealizer.inclCompact πT
  let S_M := CompactIdealizer.shift πT
  let E_V := i_M (CompactIdealizer.matUnit πT 0 0 V)
  let E_10 := i_M (CompactIdealizer.matUnit πT 1 0 1)
  have hcont : Continuous (cuntzW α πT) := by
    have hsin : Continuous fun t : unitInterval ↦ (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_sin.comp (continuous_const.mul continuous_subtypeVal))
    have hcos : Continuous fun t : unitInterval ↦ (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) :=
      Complex.continuous_ofReal.comp
        (Real.continuous_cos.comp (continuous_const.mul continuous_subtypeVal))
    exact ((hsin.smul continuous_const).add (hcos.smul continuous_const)).add continuous_const
  have hsub : ∀ t, cuntzW α πT t - S_M ∈ Set.range i_M := fun t ↦ by
    refine ⟨((Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) • CompactIdealizer.matUnit πT 0 0 V) +
        (((Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) - 1) • CompactIdealizer.matUnit πT 1 0 1), ?_⟩
    rw [map_add, map_smul, map_smul]
    change ((Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ) • E_V) +
        (((Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ) - 1) • E_10) = cuntzW α πT t - S_M
    have hS : S_M = E_10 + S_M * S_M * star S_M := CompactIdealizer.shift_eq_matUnit_add πT
    conv_rhs => rw [hS]
    rw [sub_smul, one_smul]; dsimp only [cuntzW]; abel
  have hE_V_star_E_V : star E_V * E_V = i_M (CompactIdealizer.matUnit πT 0 0 1) := by
    apply CompactIdealizer.ext
    change star ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))) *
        ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))) =
      (coordIncl K 0).comp ((πT 1).comp (coordEval K 0))
    rw [star_coordIncl_comp_coordEval, coordIncl_comp_coordEval_mul]
    simp only [V, ↓reduceIte, ← map_star, ← map_mul, PVToeplitz.star_iso_mul_iso]
  have hE_10_star_E_10 : star E_10 * E_10 = i_M (CompactIdealizer.matUnit πT 0 0 1) := by
    apply CompactIdealizer.ext
    change star ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))) *
        ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))) =
      (coordIncl K 0).comp ((πT 1).comp (coordEval K 0))
    rw [star_coordIncl_comp_coordEval, coordIncl_comp_coordEval_mul]; simp
  have hE_V_star_E_10 : star E_V * E_10 = 0 := by
    apply CompactIdealizer.ext
    change star ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))) *
        ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))) = 0
    rw [star_coordIncl_comp_coordEval, coordIncl_comp_coordEval_mul]; simp
  have hE_10_star_E_V : star E_10 * E_V = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hE_V_star_E_10
  have hS3_star_E_V : star (S_M * S_M * star S_M) * E_V = 0 := by
    apply CompactIdealizer.ext
    change star (hilbertShift K * hilbertShift K * star (hilbertShift K)) *
        ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))) = 0
    rw [star_mul, star_mul, star_star]
    change ((hilbertShift K).comp ((star (hilbertShift K)).comp (star (hilbertShift K)))).comp
        ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))) = 0
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (star (hilbertShift K)) (coordIncl K 0),
      star_hilbertShift_comp_coordIncl_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero, ContinuousLinearMap.comp_zero]
  have hE_V_star_S3 : star E_V * (S_M * S_M * star S_M) = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hS3_star_E_V
  have hS3_star_E_10 : star (S_M * S_M * star S_M) * E_10 = 0 := by
    apply CompactIdealizer.ext
    change star (hilbertShift K * hilbertShift K * star (hilbertShift K)) *
        ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))) = 0
    rw [star_mul, star_mul, star_star]
    change ((hilbertShift K).comp ((star (hilbertShift K)).comp (star (hilbertShift K)))).comp
        ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))) = 0
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (star (hilbertShift K)) (coordIncl K 1),
      star_hilbertShift_comp_coordIncl_succ,
      ← ContinuousLinearMap.comp_assoc (star (hilbertShift K)) (coordIncl K 0),
      star_hilbertShift_comp_coordIncl_zero, ContinuousLinearMap.zero_comp,
      ContinuousLinearMap.comp_zero]
  have hE_10_star_S3 : star E_10 * (S_M * S_M * star S_M) = 0 := by
    simpa only [star_mul, star_star, star_zero] using congrArg star hS3_star_E_10
  have hS3_star_S3 : star (S_M * S_M * star S_M) * (S_M * S_M * star S_M) = S_M * star S_M := by
    rw [star_mul, star_mul, star_star]
    have hSS : star S_M * S_M = 1 := CompactIdealizer.star_shift_mul_shift πT
    calc S_M * star S_M * star S_M * (S_M * S_M * star S_M)
        = S_M * star S_M * ((star S_M * S_M) * S_M) * star S_M := by simp only [mul_assoc]
      _ = S_M * (star S_M * S_M) * star S_M := by simp only [hSS, one_mul, mul_assoc]
      _ = S_M * star S_M := by rw [hSS, mul_one]
  refine ⟨hcont, hsub, fun t ↦ ?_⟩
  set s : ℝ := Real.sin (Real.pi / 2 * (t : ℝ))
  set c : ℝ := Real.cos (Real.pi / 2 * (t : ℝ))
  have hsc : ((s : ℂ) * (s : ℂ)) + ((c : ℂ) * (c : ℂ)) = 1 := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Complex.ofReal_add, ← sq, ← sq]
    exact_mod_cast Real.sin_sq_add_cos_sq (Real.pi / 2 * (t : ℝ))
  have hstar : star (cuntzW α πT t) =
      ((s : ℂ) • star E_V) + ((c : ℂ) • star E_10) + star (S_M * S_M * star S_M) := by
    dsimp only [cuntzW]
    rw [star_add, star_add, star_smul, star_smul, Complex.star_def, Complex.conj_ofReal,
      Complex.conj_ofReal]
  rw [hstar]
  change (((s : ℂ) • star E_V) + ((c : ℂ) • star E_10) + star (S_M * S_M * star S_M)) *
      (((s : ℂ) • E_V) + ((c : ℂ) • E_10) + S_M * S_M * star S_M) = 1
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_smul,
    hE_V_star_E_V, hE_10_star_E_10, hE_V_star_E_10, hE_10_star_E_V,
    hE_V_star_S3, hS3_star_E_V, hE_10_star_S3, hS3_star_E_10, hS3_star_S3,
    smul_zero, add_zero, zero_add]
  rw [← add_smul, hsc, one_smul]
  exact cuntzW_matUnit00_add_shift_mul_star α πT

private lemma cuntzW_cov {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) (t : unitInterval) (a : A) :
    cuntzW α πT t * CompactIdealizer.twistDiag πT (PVToeplitz.baseIncl π α) α a =
      CompactIdealizer.twistDiag πT (PVToeplitz.baseIncl π α) α (α a) * cuntzW α πT t := by
  let ι_A := PVToeplitz.baseIncl π α
  let V := PVToeplitz.iso π α
  let ρ_μ := CompactIdealizer.twistDiag πT ι_A α
  let S_M := CompactIdealizer.shift πT
  let E_V := CompactIdealizer.inclCompact πT (CompactIdealizer.matUnit πT 0 0 V)
  let E_10 := CompactIdealizer.inclCompact πT (CompactIdealizer.matUnit πT 1 0 1)
  have hL : (coordEval K 0).comp (twistDiagRep (πT.comp ι_A) α a) =
      (πT (ι_A a)).comp (coordEval K 0) := by
    have h' := congrArg ContinuousLinearMap.adjoint
      (twistDiagRep_comp_coordIncl (πT.comp ι_A) α (star a) 0)
    rw [ContinuousLinearMap.adjoint_comp, ContinuousLinearMap.adjoint_comp,
      adjoint_coordIncl, ← ContinuousLinearMap.star_eq_adjoint,
      ← ContinuousLinearMap.star_eq_adjoint, map_star, map_star, star_star] at h'
    simp only [Nat.cast_zero, neg_zero, autZp_zero, StarAlgEquiv.coe_refl, id_eq,
      StarAlgHom.comp_apply, map_star, star_star] at h'
    exact h'
  have h1 : E_V * ρ_μ a = ρ_μ (α a) * E_V := by
    apply CompactIdealizer.ext
    change ((coordIncl K 0).comp ((πT V).comp (coordEval K 0))).comp
        (twistDiagRep (πT.comp ι_A) α a) =
      (twistDiagRep (πT.comp ι_A) α (α a)).comp
        ((coordIncl K 0).comp ((πT V).comp (coordEval K 0)))
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hL,
      ← ContinuousLinearMap.comp_assoc (twistDiagRep (πT.comp ι_A) α (α a)) (coordIncl K 0),
      twistDiagRep_comp_coordIncl, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (πT V), ← ContinuousLinearMap.comp_assoc ((πT.comp ι_A) _)]
    congr 1; congr 1
    change πT V * πT (ι_A a) = πT (ι_A (autZp α (-(0 : ℤ)) (α a))) * πT V
    simp only [V, ι_A, neg_zero, autZp_zero, StarAlgEquiv.coe_refl, id_eq,
      ← map_mul, PVToeplitz.iso_mul_baseIncl]
  have h2 : E_10 * ρ_μ a = ρ_μ (α a) * E_10 := by
    apply CompactIdealizer.ext
    change ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0))).comp
        (twistDiagRep (πT.comp ι_A) α a) =
      (twistDiagRep (πT.comp ι_A) α (α a)).comp
        ((coordIncl K 1).comp ((πT 1).comp (coordEval K 0)))
    rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc, hL,
      ← ContinuousLinearMap.comp_assoc (twistDiagRep (πT.comp ι_A) α (α a)) (coordIncl K 1),
      twistDiagRep_comp_coordIncl, ContinuousLinearMap.comp_assoc,
      ← ContinuousLinearMap.comp_assoc (πT 1),
      ← ContinuousLinearMap.comp_assoc ((πT.comp ι_A) _)]
    congr 1; congr 1
    change πT 1 * πT (ι_A a) = πT (ι_A (autZp α (-((1 : ℕ) : ℤ)) (α a))) * πT 1
    rw [map_one, one_mul, mul_one]
    have hα : autZp α (-((1 : ℕ) : ℤ)) (α a) = a := by
      change autZp α (-1) (α a) = a; rw [autZp_neg_one, α.symm_apply_apply]
    rw [hα]
  have h3 : (S_M * S_M * star S_M) * ρ_μ a = ρ_μ (α a) * (S_M * S_M * star S_M) := by
    have hSstar : star S_M * ρ_μ a = ρ_μ (α.symm a) * star S_M :=
      CompactIdealizer.ext (star_hilbertShift_mul_twistDiagRep (πT.comp ι_A) α a)
    have hS1 : S_M * ρ_μ (α.symm a) = ρ_μ a * S_M := by
      have h := CompactIdealizer.shift_mul_twistDiag πT ι_A α (α.symm a)
      rw [α.apply_symm_apply] at h; exact h
    have hS2 : S_M * ρ_μ a = ρ_μ (α a) * S_M := CompactIdealizer.shift_mul_twistDiag πT ι_A α a
    calc (S_M * S_M * star S_M) * ρ_μ a
        = S_M * S_M * (star S_M * ρ_μ a) := by simp only [mul_assoc]
      _ = S_M * (S_M * ρ_μ (α.symm a)) * star S_M := by rw [hSstar]; simp only [mul_assoc]
      _ = (S_M * ρ_μ a) * S_M * star S_M := by rw [hS1]; simp only [mul_assoc]
      _ = ρ_μ (α a) * (S_M * S_M * star S_M) := by rw [hS2]; simp only [mul_assoc]
  set s : ℂ := (Real.sin (Real.pi / 2 * (t : ℝ)) : ℂ)
  set c : ℂ := (Real.cos (Real.pi / 2 * (t : ℝ)) : ℂ)
  change (s • E_V + c • E_10 + S_M * S_M * star S_M) * ρ_μ a =
    ρ_μ (α a) * (s • E_V + c • E_10 + S_M * S_M * star S_M)
  simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, h1, h2, h3]

private lemma cuntz_homotopy_exists {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    ∃ (hF1_orth : ∀ x y : PVToeplitz π α,
        (IdealDouble.incl (hclosed := CompactIdealizer.isClosed_range_inclCompact πT)
            (hleft := CompactIdealizer.inclCompact_left_ideal πT)
            (hright := CompactIdealizer.inclCompact_right_ideal πT)).comp
          (compactTopLeft (toNonUnitalRep πT)) x *
          ((IdealDouble.diagNonUnitalHom
              (hclosed := CompactIdealizer.isClosed_range_inclCompact πT)
              (hleft := CompactIdealizer.inclCompact_left_ideal πT)
              (hright := CompactIdealizer.inclCompact_right_ideal πT)).comp
            ((cuntzMu0 hπ α πT).toNonUnitalStarAlgHom.comp (PVToeplitz.beta1 hπ α))) y = 0),
      ∃ F_t : unitInterval → (PVToeplitz π α →⋆ₙₐ[ℂ]
        IdealDouble (CompactIdealizer.inclCompact πT)
          (CompactIdealizer.isClosed_range_inclCompact πT)
          (CompactIdealizer.inclCompact_left_ideal πT)
          (CompactIdealizer.inclCompact_right_ideal πT)),
        (∀ x, Continuous fun t ↦ F_t t x) ∧
        F_t 0 = (IdealDouble.mapPairNonUnital (cuntzMu0 hπ α πT).toNonUnitalStarAlgHom
          (cuntzIotaTilde hπ α πT) (cuntzIotaTilde_comm hπ α πT)).comp (cuntzPhi0 hπ α) ∧
        F_t 1 = NK0.orthogonalAddHom hF1_orth := by
  let T := PVToeplitz π α
  let M := CompactIdealizer πT
  let ι_A := PVToeplitz.baseIncl π α
  let V := PVToeplitz.iso π α
  let i_T := PVToeplitz.incl π α
  let i_M := CompactIdealizer.inclCompact πT
  let κ_T := compactTopLeft (toNonUnitalRep πT)
  let β₁ := PVToeplitz.beta1 hπ α
  let D_M := IdealDouble i_M (CompactIdealizer.isClosed_range_inclCompact πT)
    (CompactIdealizer.inclCompact_left_ideal πT) (CompactIdealizer.inclCompact_right_ideal πT)
  let ρ_μ : A →⋆ₐ[ℂ] M := CompactIdealizer.twistDiag πT ι_A α
  let S_M : M := CompactIdealizer.shift πT
  let μ₀ : T →⋆ₐ[ℂ] M := cuntzMu0 hπ α πT
  let ι_tilde := cuntzIotaTilde hπ α πT
  obtain ⟨hW_cont, hW_sub_S, hW_iso⟩ := cuntzW_props α πT
  let W_D : unitInterval → D_M := fun t ↦ IdealDouble.mk (cuntzW α πT t) S_M (hW_sub_S t)
  have hW_D_iso : ∀ t, star (W_D t) * W_D t = 1 := fun t ↦
    IdealDouble.ext (hW_iso t) (CompactIdealizer.star_shift_mul_shift πT)
  have hW_D_cov : ∀ t a, W_D t * (IdealDouble.diag.comp ρ_μ) a =
      (IdealDouble.diag.comp ρ_μ) (α a) * W_D t := fun t a ↦
    IdealDouble.ext (cuntzW_cov α πT t a) (CompactIdealizer.shift_mul_twistDiag πT ι_A α a)
  let H_t : unitInterval → (T →⋆ₐ[ℂ] D_M) := fun t ↦
    PVToeplitz.lift hπ α (IdealDouble.diag.comp ρ_μ) (W_D t) (hW_D_iso t) (hW_D_cov t)
  have hH_cont : ∀ x : T, Continuous fun t ↦ H_t t x :=
    PVToeplitz.continuous_lift hπ α _ W_D hW_D_iso hW_D_cov (fun _ ↦ continuous_const)
      (IdealDouble.continuous_mk (cuntzW α πT) (fun _ ↦ S_M) hW_cont continuous_const hW_sub_S)
  have hH_snd : ∀ (t : unitInterval) (x : T), IdealDouble.snd (H_t t x) = μ₀ x := fun t x ↦
    DFunLike.congr_fun (PVToeplitz.ext_of_generators π α
      (φ := IdealDouble.sndHom.comp (H_t t)) (ψ := μ₀)
      (fun a ↦ by
        change IdealDouble.snd (H_t t (ι_A a)) = μ₀ (ι_A a)
        dsimp only [H_t, μ₀, cuntzMu0, ι_A]
        rw [PVToeplitz.lift_baseIncl, PVToeplitz.lift_baseIncl]; rfl)
      (by
        change IdealDouble.snd (H_t t V) = μ₀ V
        dsimp only [H_t, μ₀, cuntzMu0, V]
        rw [PVToeplitz.lift_iso, PVToeplitz.lift_iso]; rfl)) x
  let Φ_t : unitInterval → (T →⋆ₐ[ℂ] M) := fun t ↦ IdealDouble.fstHom.comp (H_t t)
  have hΦ_zero : Φ_t 0 = μ₀ := PVToeplitz.ext_of_generators π α
    (fun a ↦ by
      change IdealDouble.fst (H_t 0 (ι_A a)) = μ₀ (ι_A a)
      dsimp only [H_t, μ₀, cuntzMu0, ι_A]
      rw [PVToeplitz.lift_baseIncl, PVToeplitz.lift_baseIncl]; rfl)
    (by
      change IdealDouble.fst (H_t 0 V) = μ₀ V
      dsimp only [H_t, μ₀, cuntzMu0, V]
      rw [PVToeplitz.lift_iso, PVToeplitz.lift_iso]
      change cuntzW α πT 0 = S_M; dsimp only [cuntzW]
      simp only [Set.Icc.coe_zero, mul_zero, Real.sin_zero, Complex.ofReal_zero, zero_smul,
        Real.cos_zero, Complex.ofReal_one, one_smul, zero_add]
      exact (CompactIdealizer.shift_eq_matUnit_add πT).symm)
  have hκT_orth_μ₀β₁ : ∀ x y : T, i_M (κ_T x) * μ₀ (β₁ y) = 0 := fun x y ↦ by
    have hμβ : μ₀ (β₁ y) = S_M * μ₀ (PVToeplitz.shiftAut hπ α y) * star S_M := by
      change μ₀ (V * PVToeplitz.shiftAut hπ α y * star V) = _
      rw [map_mul, map_mul, map_star]; dsimp only [μ₀, cuntzMu0, V, S_M]; rw [PVToeplitz.lift_iso]
    rw [hμβ]; apply CompactIdealizer.ext; dsimp only [i_M, κ_T, S_M]
    rw [CompactIdealizer.val_mul, CompactIdealizer.val_mul, CompactIdealizer.val_mul,
      CompactIdealizer.val_inclCompact, compactVal_compactTopLeft, CompactIdealizer.val_shift,
      CompactIdealizer.val_star, CompactIdealizer.val_zero]
    have h0 : ((coordIncl K 0).comp ((toNonUnitalRep πT x).comp (coordEval K 0))).comp
        (hilbertShift K) = 0 := by
      rw [ContinuousLinearMap.comp_assoc, ContinuousLinearMap.comp_assoc,
        coordEval_comp_hilbertShift_zero, ContinuousLinearMap.comp_zero,
        ContinuousLinearMap.comp_zero]
    change ((coordIncl K 0).comp ((toNonUnitalRep πT x).comp (coordEval K 0))).comp
        (((hilbertShift K).comp
          (CompactIdealizer.val πT (μ₀ (PVToeplitz.shiftAut hπ α y)))).comp
            (star (hilbertShift K))) = 0
    rw [← ContinuousLinearMap.comp_assoc, ← ContinuousLinearMap.comp_assoc, h0,
      ContinuousLinearMap.zero_comp, ContinuousLinearMap.zero_comp]
  have hμβ1 : μ₀ (β₁ 1) = S_M * star S_M := by
    change μ₀ (V * PVToeplitz.shiftAut hπ α 1 * star V) = S_M * star S_M
    rw [map_mul, map_mul, map_one, map_one, mul_one, map_star]
    dsimp only [μ₀, cuntzMu0, V, S_M]; rw [PVToeplitz.lift_iso]
  have hΦ_one : ∀ x : T, Φ_t 1 x = i_M (κ_T x) + μ₀ (β₁ x) := by
    let Ψ : T →⋆ₐ[ℂ] M :=
      { toFun := fun x ↦ i_M (κ_T x) + μ₀ (β₁ x)
        map_one' := by
          rw [hμβ1, ← CompactIdealizer.matUnit_zero_zero]
          exact cuntzW_matUnit00_add_shift_mul_star α πT
        map_mul' := fun x y ↦ by
          have h2 : μ₀ (β₁ x) * i_M (κ_T y) = 0 := by
            simpa only [star_mul, map_star, star_star, star_zero] using
              congrArg star (hκT_orth_μ₀β₁ (star y) (star x))
          simp only [map_mul, add_mul, mul_add, hκT_orth_μ₀β₁, h2, add_zero, zero_add]
        map_zero' := by simp
        map_add' := fun x y ↦ by simp only [map_add]; abel
        commutes' := fun c ↦ by
          rw [Algebra.algebraMap_eq_smul_one, map_smul, map_smul, map_smul, map_smul, ← smul_add,
            hμβ1, ← CompactIdealizer.matUnit_zero_zero,
            cuntzW_matUnit00_add_shift_mul_star α πT, Algebra.algebraMap_eq_smul_one]
        map_star' := fun x ↦ by simp only [map_star, star_add] }
    have hEq : Φ_t 1 = Ψ := PVToeplitz.ext_of_generators π α
      (fun a ↦ by
        change IdealDouble.fst (H_t 1 (ι_A a)) = i_M (κ_T (ι_A a)) + μ₀ (β₁ (ι_A a))
        dsimp only [H_t, ι_A]; rw [PVToeplitz.lift_baseIncl]
        change ρ_μ a = i_M (κ_T (ι_A a)) + μ₀ (β₁ (ι_A a))
        have hsplit := congrArg μ₀ (PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1 hπ α a)
        rw [map_add] at hsplit
        have hμa : μ₀ (ι_A a) = ρ_μ a := by
          dsimp only [μ₀, cuntzMu0, ι_A, ρ_μ]; rw [PVToeplitz.lift_baseIncl]
        have hμk : μ₀ (i_T (compactTopLeft (toNonUnitalRep π) a)) = i_M (κ_T (ι_A a)) :=
          (DFunLike.congr_fun (cuntzIotaTilde_comm hπ α πT) _).trans
            (congrArg i_M (DFunLike.congr_fun (cuntzIotaTilde_kappa0 hπ α πT) a))
        rw [← hμa, hsplit, hμk])
      (by
        change IdealDouble.fst (H_t 1 V) = i_M (κ_T V) + μ₀ (β₁ V)
        dsimp only [H_t, V]; rw [PVToeplitz.lift_iso]
        change cuntzW α πT 1 = i_M (κ_T V) + μ₀ (β₁ V)
        have hβV : μ₀ (β₁ V) = S_M * S_M * star S_M := by
          change μ₀ (V * PVToeplitz.shiftAut hπ α V * star V) = S_M * S_M * star S_M
          dsimp only [V]; rw [PVToeplitz.shiftAut_iso, map_mul, map_mul, map_star]
          dsimp only [μ₀, cuntzMu0, S_M]; rw [PVToeplitz.lift_iso]
        rw [hβV, ← CompactIdealizer.matUnit_zero_zero]; dsimp only [cuntzW]
        simp only [Set.Icc.coe_one, mul_one, Real.sin_pi_div_two, Complex.ofReal_one, one_smul,
          Real.cos_pi_div_two, Complex.ofReal_zero, zero_smul, add_zero]; rfl)
    exact fun x ↦ DFunLike.congr_fun hEq x
  let F_t : unitInterval → (T →⋆ₙₐ[ℂ] D_M) := fun t ↦
    { toFun := fun x ↦ IdealDouble.mk (Φ_t t x) (μ₀ (β₁ x)) (by
        obtain ⟨k1, hk1⟩ := (H_t t x).property
        have h1 : i_M k1 = Φ_t t x - μ₀ x := by rw [hk1, ← hH_snd t x]; rfl
        obtain ⟨k2, hk2⟩ := (PVToeplitz.exact π α (x - β₁ x)).mp (by
          change PVToeplitz.sym π α (x - β₁ x) = 0
          rw [PVToeplitz.sym_sub, PVToeplitz.sym_beta1, sub_self])
        refine ⟨k1 + ι_tilde k2, ?_⟩
        have hc := DFunLike.congr_fun (cuntzIotaTilde_comm hπ α πT) k2
        change μ₀ (i_T k2) = i_M (ι_tilde k2) at hc
        rw [map_add, h1, ← hc, hk2, map_sub]; abel)
      map_zero' := IdealDouble.ext (map_zero _) (map_zero (μ₀.toNonUnitalStarAlgHom.comp β₁))
      map_add' := fun x y ↦ IdealDouble.ext (map_add _ x y)
        (map_add (μ₀.toNonUnitalStarAlgHom.comp β₁) x y)
      map_smul' := fun c x ↦ IdealDouble.ext (map_smul _ c x)
        (map_smul (μ₀.toNonUnitalStarAlgHom.comp β₁) c x)
      map_mul' := fun x y ↦ IdealDouble.ext (map_mul _ x y)
        (map_mul (μ₀.toNonUnitalStarAlgHom.comp β₁) x y)
      map_star' := fun x ↦ IdealDouble.ext (map_star _ x)
        (map_star (μ₀.toNonUnitalStarAlgHom.comp β₁) x) }
  have hF1_orth : ∀ x y : T,
      (IdealDouble.incl (hclosed := CompactIdealizer.isClosed_range_inclCompact πT)
          (hleft := CompactIdealizer.inclCompact_left_ideal πT)
          (hright := CompactIdealizer.inclCompact_right_ideal πT)).comp κ_T x *
        ((IdealDouble.diagNonUnitalHom (hclosed := CompactIdealizer.isClosed_range_inclCompact πT)
            (hleft := CompactIdealizer.inclCompact_left_ideal πT)
            (hright := CompactIdealizer.inclCompact_right_ideal πT)).comp
          (μ₀.toNonUnitalStarAlgHom.comp β₁)) y = 0 := fun x y ↦
    IdealDouble.ext (hκT_orth_μ₀β₁ x y) (zero_mul _)
  refine ⟨hF1_orth, F_t, fun x ↦ IdealDouble.continuous_mk (fun t ↦ Φ_t t x) (fun _ ↦ μ₀ (β₁ x))
      ((continuous_fst.comp continuous_subtypeVal).comp (hH_cont x)) continuous_const _,
    NonUnitalStarAlgHom.ext fun x ↦ IdealDouble.ext (DFunLike.congr_fun hΦ_zero x) rfl,
    NonUnitalStarAlgHom.ext fun x ↦ IdealDouble.ext (hΦ_one x) (zero_add _).symm⟩

private lemma cuntzPhi0_comp_baseIncl {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] [CStarAlgebra A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    ∃ hΦ₀_orth : ∀ a b : A,
      (IdealDouble.incl (hclosed := pvToeplitz_incl_isClosed_range π α)
          (hleft := pvToeplitz_incl_left_ideal π α)
          (hright := pvToeplitz_incl_right_ideal π α)).comp (compactTopLeft (toNonUnitalRep π)) a *
        ((IdealDouble.diagNonUnitalHom (hclosed := pvToeplitz_incl_isClosed_range π α)
            (hleft := pvToeplitz_incl_left_ideal π α)
            (hright := pvToeplitz_incl_right_ideal π α)).comp
          ((PVToeplitz.beta1 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom)) b = 0,
      (cuntzPhi0 hπ α).comp (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom =
        NK0.orthogonalAddHom hΦ₀_orth :=
  ⟨fun a b ↦ IdealDouble.ext (PVToeplitz.compactTopLeft_mul_beta1 hπ α a
      (PVToeplitz.baseIncl π α b)) (zero_mul _),
    NonUnitalStarAlgHom.ext fun a ↦ IdealDouble.ext
      (PVToeplitz.baseIncl_eq_compactTopLeft_add_beta1 hπ α a) (zero_add _).symm⟩

private lemma nk0_pvToeplitz_baseIncl_bijective_of_rep {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπT : Function.Injective πT) :
    Function.Bijective (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) := by
  let ι_A := (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
  let κ₀ := compactTopLeft (toNonUnitalRep π)
  let κ_T := compactTopLeft (toNonUnitalRep πT)
  let Φ₀ := cuntzPhi0 hπ α
  let ι_tilde := cuntzIotaTilde hπ α πT
  obtain ⟨_, hΦ₀_comp⟩ := cuntzPhi0_comp_baseIncl hπ α
  let ψ₀ := (IdealDouble.projNK0 (PVToeplitz.incl_injective π α)).comp (NK0.map Φ₀)
  have hψ₀_left : ψ₀.comp (NK0.map ι_A) = NK0.map κ₀ := AddMonoidHom.ext fun g ↦ by
    change IdealDouble.projNK0 (PVToeplitz.incl_injective π α)
      (NK0.map Φ₀ (NK0.map ι_A g)) = NK0.map κ₀ g
    rw [← AddMonoidHom.comp_apply (NK0.map Φ₀), ← NK0.map_comp, hΦ₀_comp, NK0.map_orthogonalAddHom,
      AddMonoidHom.add_apply, map_add, NK0.map_comp, AddMonoidHom.comp_apply,
      IdealDouble.projNK0_incl, NK0.map_comp, AddMonoidHom.comp_apply,
      IdealDouble.projNK0_diag, add_zero]
  obtain ⟨_, F_t, hF_cont, hF_zero, hF_one⟩ := cuntz_homotopy_exists hπ α πT
  have hκ₀_bij := nk0_compactTopLeft_bijective (π := toNonUnitalRep π) hπ
  have hκT_bij := nk0_compactTopLeft_bijective (π := toNonUnitalRep πT) hπT
  have hright : (NK0.map ι_tilde).comp ψ₀ = NK0.map κ_T := AddMonoidHom.ext fun g ↦ by
    have h1 := congrArg (IdealDouble.projNK0 (CompactIdealizer.inclCompact_injective πT))
      (DFunLike.congr_fun (NK0.map_eq_of_homotopy hF_cont) g)
    have hL : IdealDouble.projNK0 (CompactIdealizer.inclCompact_injective πT)
        (NK0.map (F_t 0) g) = NK0.map ι_tilde (ψ₀ g) := by
      rw [hF_zero, NK0.map_comp, AddMonoidHom.comp_apply]
      exact IdealDouble.projNK0_mapPair (PVToeplitz.incl_injective π α)
        (CompactIdealizer.inclCompact_injective πT) _ _ _ (NK0.map Φ₀ g)
    have hR : IdealDouble.projNK0 (CompactIdealizer.inclCompact_injective πT)
        (NK0.map (F_t 1) g) = NK0.map κ_T g := by
      rw [hF_one, NK0.map_orthogonalAddHom, AddMonoidHom.add_apply, map_add,
        NK0.map_comp, AddMonoidHom.comp_apply, IdealDouble.projNK0_incl,
        NK0.map_comp, AddMonoidHom.comp_apply, IdealDouble.projNK0_diag, add_zero]
    exact hL.symm.trans (h1.trans hR)
  refine ⟨fun x y hxy ↦ hκ₀_bij.1 ?_, fun y ↦ ?_⟩
  · have h : (ψ₀.comp (NK0.map ι_A)) x = (ψ₀.comp (NK0.map ι_A)) y := congrArg ψ₀ hxy
    rwa [hψ₀_left] at h
  · obtain ⟨a, ha⟩ := hκ₀_bij.2 (ψ₀ y)
    refine ⟨a, hκT_bij.1 ?_⟩
    rw [← AddMonoidHom.comp_apply (NK0.map κ_T), ← NK0.map_comp, ← cuntzIotaTilde_kappa0 hπ α πT,
      NK0.map_comp, AddMonoidHom.comp_apply, ha]
    exact DFunLike.congr_fun hright y

private lemma nk1_pvToeplitz_baseIncl_bijective_of_rep {H K A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A)
    (πT : PVToeplitz π α →⋆ₐ[ℂ] (K →L[ℂ] K)) (hπT : Function.Injective πT) :
    Function.Bijective (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) := by
  let ι_A := (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom
  let κ₀ := compactTopLeft (toNonUnitalRep π)
  let κ_T := compactTopLeft (toNonUnitalRep πT)
  let Φ₀ := cuntzPhi0 hπ α
  let ι_tilde := cuntzIotaTilde hπ α πT
  obtain ⟨_, hΦ₀_comp⟩ := cuntzPhi0_comp_baseIncl hπ α
  let ψ₁ := (IdealDouble.projNK1 (PVToeplitz.incl_injective π α)).comp (NK1.map Φ₀)
  have hψ₁_left : ψ₁.comp (NK1.map ι_A) = NK1.map κ₀ := AddMonoidHom.ext fun g ↦ by
    change IdealDouble.projNK1 (PVToeplitz.incl_injective π α)
      (NK1.map Φ₀ (NK1.map ι_A g)) = NK1.map κ₀ g
    rw [← AddMonoidHom.comp_apply (NK1.map Φ₀), ← NK1.map_comp, hΦ₀_comp, NK1.map_orthogonalAddHom,
      AddMonoidHom.add_apply, map_add, NK1.map_comp, AddMonoidHom.comp_apply,
      IdealDouble.projNK1_incl, NK1.map_comp, AddMonoidHom.comp_apply,
      IdealDouble.projNK1_diag, add_zero]
  obtain ⟨_, F_t, hF_cont, hF_zero, hF_one⟩ := cuntz_homotopy_exists hπ α πT
  have hκ₀_bij := nk1_compactTopLeft_bijective (π := toNonUnitalRep π) hπ
  have hκT_bij := nk1_compactTopLeft_bijective (π := toNonUnitalRep πT) hπT
  have hright : (NK1.map ι_tilde).comp ψ₁ = NK1.map κ_T := AddMonoidHom.ext fun g ↦ by
    have h1 := congrArg (IdealDouble.projNK1 (CompactIdealizer.inclCompact_injective πT))
      (DFunLike.congr_fun (NK1.map_eq_of_homotopy hF_cont) g)
    have hL : IdealDouble.projNK1 (CompactIdealizer.inclCompact_injective πT)
        (NK1.map (F_t 0) g) = NK1.map ι_tilde (ψ₁ g) := by
      rw [hF_zero, NK1.map_comp, AddMonoidHom.comp_apply]
      exact IdealDouble.projNK1_mapPair (PVToeplitz.incl_injective π α)
        (CompactIdealizer.inclCompact_injective πT) _ _ _ (NK1.map Φ₀ g)
    have hR : IdealDouble.projNK1 (CompactIdealizer.inclCompact_injective πT)
        (NK1.map (F_t 1) g) = NK1.map κ_T g := by
      rw [hF_one, NK1.map_orthogonalAddHom, AddMonoidHom.add_apply, map_add,
        NK1.map_comp, AddMonoidHom.comp_apply, IdealDouble.projNK1_incl,
        NK1.map_comp, AddMonoidHom.comp_apply, IdealDouble.projNK1_diag, add_zero]
    exact hL.symm.trans (h1.trans hR)
  refine ⟨fun x y hxy ↦ hκ₀_bij.1 ?_, fun y ↦ ?_⟩
  · have h : (ψ₁.comp (NK1.map ι_A)) x = (ψ₁.comp (NK1.map ι_A)) y := congrArg ψ₁ hxy
    rwa [hψ₁_left] at h
  · obtain ⟨a, ha⟩ := hκ₀_bij.2 (ψ₁ y)
    refine ⟨a, hκT_bij.1 ?_⟩
    rw [← AddMonoidHom.comp_apply (NK1.map κ_T), ← NK1.map_comp, ← cuntzIotaTilde_kappa0 hπ α πT,
      NK1.map_comp, AddMonoidHom.comp_apply, ha]
    exact DFunLike.congr_fun hright y

/-- **Pimsner–Voiculescu Toeplitz $NK_0$-isomorphism**: the canonical embedding
$\iota_A : A \hookrightarrow \mathcal{T}(A, \alpha)$ induces an isomorphism on $NK_0$. -/
theorem nk0_pvToeplitz_baseIncl_bijective {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    Function.Bijective (NK0.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) :=
  nk0_pvToeplitz_baseIncl_bijective_of_rep hπ α
    (spectralGNSRep (PVToeplitz π α)) (isometry_spectralGNSRep (PVToeplitz π α)).injective

/-- **Pimsner–Voiculescu Toeplitz $NK_1$-isomorphism**: the canonical embedding
$\iota_A : A \hookrightarrow \mathcal{T}(A, \alpha)$ induces an isomorphism on $NK_1$. -/
theorem nk1_pvToeplitz_baseIncl_bijective {H A : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {π : A →⋆ₐ[ℂ] (H →L[ℂ] H)} (hπ : Function.Injective π) (α : A ≃⋆ₐ[ℂ] A) :
    Function.Bijective (NK1.map (PVToeplitz.baseIncl π α).toNonUnitalStarAlgHom) :=
  nk1_pvToeplitz_baseIncl_bijective_of_rep hπ α
    (spectralGNSRep (PVToeplitz π α)) (isometry_spectralGNSRep (PVToeplitz π α)).injective

end CuntzHomotopy

end CStarAlgebra
