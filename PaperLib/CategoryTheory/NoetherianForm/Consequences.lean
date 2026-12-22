module

public import PaperLib.CategoryTheory.NoetherianForm.Basic

/-!
# Fundamental Consequences of Noetherian Forms and Subquotients

This module develops the fundamental consequences of the five Goswami--Janelidze Noetherian form
axioms (`CategoryTheory.NoetherianForm`), together with canonical chosen embeddings and
projections, relative normality, and subquotients.

Every embedding is a monomorphism with trivial kernel and exact image, and every projection is an
epimorphism with full image and exact kernel; a morphism is an embedding iff its kernel is `⊥`, a
projection iff its image is `⊤`, and an isomorphism iff it is both an embedding and a projection.
Embeddings and projections induce lattice isomorphisms onto principal intervals `[⊥, S]` and
`[S, ⊤]` (in particular preserving bounded joins and bounded meets), projections preserve normality
under direct images, embeddings preserve conormality under inverse images, and the restricted
modular law holds whenever two of the three subgroups carry compatible normality/conormality
hypotheses. Finally, relative normality `NormalTo B A` (independent of the choice of embedding of
`A`) yields canonical subquotients `F.subquotient hBA` whose subgroup lattice is order-isomorphic
to the interval `[B, A]`.

## Main declarations

- `CategoryTheory.NoetherianForm.IsEmbeddingOf.mono`,
  `CategoryTheory.NoetherianForm.IsEmbedding.mono`,
  `CategoryTheory.NoetherianForm.IsProjectionOf.epi`,
  `CategoryTheory.NoetherianForm.IsProjection.epi`: embeddings are monomorphisms and projections
  are epimorphisms.
- `CategoryTheory.NoetherianForm.IsEmbeddingOf.im_eq`,
  `CategoryTheory.NoetherianForm.IsProjectionOf.ker_eq`,
  `CategoryTheory.NoetherianForm.IsEmbeddingOf.iso_unique`,
  `CategoryTheory.NoetherianForm.IsProjectionOf.iso_unique`,
  `CategoryTheory.NoetherianForm.factorization_iso_unique`: exact image of embeddings, exact kernel
  of projections, and uniqueness of the canonical comparison and factorization isomorphisms.
- `CategoryTheory.NoetherianForm.IsEmbeddingOf.ker_eq_bot`,
  `CategoryTheory.NoetherianForm.IsEmbedding.ker_eq_bot`,
  `CategoryTheory.NoetherianForm.IsProjectionOf.im_eq_top`,
  `CategoryTheory.NoetherianForm.IsProjection.im_eq_top`,
  `CategoryTheory.NoetherianForm.inv_dir_of_isEmbedding`,
  `CategoryTheory.NoetherianForm.dir_inv_of_isProjection`: trivial kernels of embeddings, full
  images of projections, and left/right inverse identities.
- `CategoryTheory.NoetherianForm.isEmbedding_iff_ker_eq_bot`,
  `CategoryTheory.NoetherianForm.isProjection_iff_im_eq_top`,
  `CategoryTheory.NoetherianForm.isEmbeddingOf_im_of_ker_eq_bot`,
  `CategoryTheory.NoetherianForm.isProjectionOf_ker_of_im_eq_top`,
  `CategoryTheory.NoetherianForm.isIso_iff_isEmbedding_and_isProjection`,
  `CategoryTheory.NoetherianForm.isIso_iff_ker_eq_bot_and_im_eq_top`,
  `CategoryTheory.NoetherianForm.IsEmbedding.comp`,
  `CategoryTheory.NoetherianForm.IsProjection.comp`: characterizations of embeddings, projections,
  and isomorphisms, and closure under composition.
- `CategoryTheory.NoetherianForm.embeddingOrderIso`,
  `CategoryTheory.NoetherianForm.projectionOrderIso`,
  `CategoryTheory.NoetherianForm.inv_sup_of_sup_le`,
  `CategoryTheory.NoetherianForm.dir_inf_of_le_inf`: interval order isomorphisms and bounded
  join/meet preservation along embeddings and projections.
- `CategoryTheory.NoetherianForm.isNormal_dir_of_isProjection`,
  `CategoryTheory.NoetherianForm.isConormal_inv_of_isEmbedding`: stability of normal subgroups
  under direct images along projections and of conormal subgroups under inverse images along
  embeddings.
- `CategoryTheory.NoetherianForm.restricted_modular_law_of_normal_conormal`,
  `CategoryTheory.NoetherianForm.restricted_modular_law_of_conormal_normal`: the restricted modular
  law `X ⊔ (Y ⊓ Z) = (X ⊔ Y) ⊓ Z` for `X ≤ Z`.
- `CategoryTheory.NoetherianForm.embObj`, `CategoryTheory.NoetherianForm.emb`,
  `CategoryTheory.NoetherianForm.projObj`, `CategoryTheory.NoetherianForm.proj`: canonical chosen
  embeddings and projections.
- `CategoryTheory.NoetherianForm.NormalTo`,
  `CategoryTheory.NoetherianForm.normalTo_iff_of_isEmbeddingOf`,
  `CategoryTheory.NoetherianForm.subquotient`,
  `CategoryTheory.NoetherianForm.subquotientProj`,
  `CategoryTheory.NoetherianForm.isTrivial_subquotient_iff`,
  `CategoryTheory.NoetherianForm.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb`,
  `CategoryTheory.NoetherianForm.subquotientOrderIso`: relative normality, canonical subquotients,
  triviality criterion, and interval order isomorphism `[B, A] ≃o Sub (A / B)`.

## References

- A. Goswami and Z. Janelidze, *Duality in non-abelian algebra IV. Duality for groups and a
  universal isomorphism theorem*, Adv. Math. 349 (2019), 781--812.
- A. Goswami, *Salamander lemma for non-abelian group-like structures*, J. Algebra Appl. 19 (2)
  (2020), 2050022.
-/

@[expose] public section

namespace CategoryTheory.NoetherianForm

universe w v u

variable {C : Type u} [Category.{v} C]

/-! ### Monicity of embeddings, epicity of projections, and uniqueness -/

/-- Every embedding of a subgroup is a monomorphism. -/
lemma IsEmbeddingOf.mono {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) : Mono ι :=
  ⟨fun u _ h ↦ by
    have him : F.im (u ≫ ι) ≤ S := by
      rw [F.im_comp]
      exact (F.dir_le_im ι (F.im u)).trans hι.im_le
    exact (hι.existsUnique (u ≫ ι) him).unique rfl h.symm⟩

/-- Every embedding is a monomorphism. -/
lemma IsEmbedding.mono {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G}
    (hι : F.IsEmbedding ι) : Mono ι :=
  let ⟨_, _, h⟩ := hι
  IsEmbeddingOf.mono h

/-- Every projection of a subgroup is an epimorphism. -/
lemma IsProjectionOf.epi {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) : Epi π := by
  have hι : F.op.IsEmbeddingOf π.op (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isEmbeddingOf_iff π.op (OrderDual.toDual S)).mpr hπ
  have : Mono π.op := IsEmbeddingOf.mono hι
  exact ⟨fun g₁ g₂ h ↦ by
    have h' : g₁.op ≫ π.op = g₂.op ≫ π.op := by
      rw [← op_comp, ← op_comp, h]
    exact Quiver.Hom.op_inj ((cancel_mono π.op).mp h')⟩

/-- Every projection is an epimorphism. -/
lemma IsProjection.epi {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q}
    (hπ : F.IsProjection π) : Epi π :=
  let ⟨_, _, h⟩ := hπ
  IsProjectionOf.epi h

/-- An embedding of a conormal subgroup `S` has image exactly `S`. -/
lemma IsEmbeddingOf.im_eq {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) (hS : F.IsConormal S) : F.im ι = S := by
  apply le_antisymm hι.im_le
  rcases hS with ⟨U, k, rfl⟩
  obtain ⟨u, hu, _⟩ := hι.existsUnique k le_rfl
  rw [← hu, F.im_comp]
  exact F.dir_le_im ι (F.im u)

/-- A projection of a normal subgroup `S` has kernel exactly `S`. -/
lemma IsProjectionOf.ker_eq {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) (hS : F.IsNormal S) : F.ker π = S := by
  have hι : F.op.IsEmbeddingOf π.op (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isEmbeddingOf_iff π.op (OrderDual.toDual S)).mpr hπ
  have hS' : F.op.IsConormal (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isConormal_iff (OrderDual.toDual S)).mpr hS
  exact congrArg OrderDual.ofDual (IsEmbeddingOf.im_eq hι hS')

/-- The canonical isomorphism between two embeddings of the same subgroup `S` is the unique
isomorphism compatible with the embeddings. -/
lemma IsEmbeddingOf.iso_unique {F : NoetherianForm.{w} C} {E₁ E₂ G : C} {ι₁ : E₁ ⟶ G}
    {ι₂ : E₂ ⟶ G} {S : F.Sub G} (h₁ : F.IsEmbeddingOf ι₁ S) (h₂ : F.IsEmbeddingOf ι₂ S)
    (e : E₁ ≅ E₂) (he : e.hom ≫ ι₂ = ι₁) : e = h₁.iso h₂ := by
  have : Mono ι₂ := IsEmbeddingOf.mono h₂
  ext
  rw [← cancel_mono ι₂, he, h₁.iso_hom_comp h₂]

/-- The canonical isomorphism between two projections of the same subgroup `S` is the unique
isomorphism compatible with the projections. -/
lemma IsProjectionOf.iso_unique {F : NoetherianForm.{w} C} {G Q₁ Q₂ : C} {π₁ : G ⟶ Q₁}
    {π₂ : G ⟶ Q₂} {S : F.Sub G} (h₁ : F.IsProjectionOf π₁ S) (h₂ : F.IsProjectionOf π₂ S)
    (e : Q₁ ≅ Q₂) (he : π₁ ≫ e.hom = π₂) : e = h₁.iso h₂ := by
  have : Epi π₁ := IsProjectionOf.epi h₁
  ext
  rw [← cancel_epi π₁, he, h₁.comp_iso_hom h₂]

/-- The isomorphism in a canonical factorization `π ≫ h.hom ≫ ι = f` through a projection of
`F.ker f` and an embedding of `F.im f` is unique. -/
lemma factorization_iso_unique (F : NoetherianForm.{w} C) {G H E Q : C} {f : G ⟶ H}
    {ι : E ⟶ H} {π : G ⟶ Q} (hι : F.IsEmbeddingOf ι (F.im f))
    (hπ : F.IsProjectionOf π (F.ker f)) {h₁ h₂ : Q ≅ E}
    (hh₁ : π ≫ h₁.hom ≫ ι = f) (hh₂ : π ≫ h₂.hom ≫ ι = f) : h₁ = h₂ := by
  have : Mono ι := IsEmbeddingOf.mono hι
  have : Epi π := IsProjectionOf.epi hπ
  ext
  rw [← cancel_epi π, ← cancel_mono ι, Category.assoc, Category.assoc, hh₁, hh₂]

/-! ### Kernels of embeddings, images of projections, and characterizations -/

/-- Any embedding of a subgroup `S` is also an embedding of its own image `F.im ι`. -/
lemma IsEmbeddingOf.isEmbeddingOf_im {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G}
    {S : F.Sub G} (hι : F.IsEmbeddingOf ι S) : F.IsEmbeddingOf ι (F.im ι) :=
  ⟨le_rfl, fun f hf ↦ hι.existsUnique f (hf.trans hι.im_le)⟩

/-- Any projection of a subgroup `S` is also a projection of its own kernel `F.ker π`. -/
lemma IsProjectionOf.isProjectionOf_ker {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q}
    {S : F.Sub G} (hπ : F.IsProjectionOf π S) : F.IsProjectionOf π (F.ker π) :=
  ⟨le_rfl, fun g hg ↦ hπ.existsUnique g (hπ.le_ker.trans hg)⟩

/-- Every embedding of a subgroup has trivial kernel `⊥`. -/
lemma IsEmbeddingOf.ker_eq_bot {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hι : F.IsEmbeddingOf ι S) : F.ker ι = ⊥ := by
  have : Mono ι := IsEmbeddingOf.mono hι
  obtain ⟨Q, π, hπ⟩ := F.exists_projection (F.isNormal_ker ι)
  obtain ⟨h, hh⟩ := F.exists_factorization ι ι π (IsEmbeddingOf.isEmbeddingOf_im hι) hπ
  have hπh : π ≫ h.hom = 𝟙 E := by
    rw [← cancel_mono ι, Category.assoc, hh, Category.id_comp]
  have hπeq : π = h.inv := by
    calc
      π = π ≫ h.hom ≫ h.inv := by simp
      _ = (π ≫ h.hom) ≫ h.inv := (Category.assoc π h.hom h.inv).symm
      _ = h.inv := by rw [hπh, Category.id_comp]
  have : IsIso π := hπeq ▸ inferInstance
  exact le_bot_iff.mp (hπ.le_ker.trans (F.ker_of_isIso π).le)

/-- Every embedding has trivial kernel `⊥`. -/
lemma IsEmbedding.ker_eq_bot {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G}
    (hι : F.IsEmbedding ι) : F.ker ι = ⊥ :=
  let ⟨_, _, h⟩ := hι
  IsEmbeddingOf.ker_eq_bot h

/-- Every projection of a subgroup has full image `⊤`. -/
lemma IsProjectionOf.im_eq_top {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hπ : F.IsProjectionOf π S) : F.im π = ⊤ := by
  have hι : F.op.IsEmbeddingOf π.op (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isEmbeddingOf_iff π.op (OrderDual.toDual S)).mpr hπ
  exact congrArg OrderDual.ofDual (IsEmbeddingOf.ker_eq_bot hι)

/-- Every projection has full image `⊤`. -/
lemma IsProjection.im_eq_top {F : NoetherianForm.{w} C} {G Q : C} {π : G ⟶ Q}
    (hπ : F.IsProjection π) : F.im π = ⊤ :=
  let ⟨_, _, h⟩ := hπ
  IsProjectionOf.im_eq_top h

/-- Inverse image along an embedding is a left inverse to direct image. -/
lemma inv_dir_of_isEmbedding (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G}
    (hι : F.IsEmbedding ι) (A : F.Sub E) : F.inv ι (F.dir ι A) = A := by
  rw [F.inv_dir ι A, IsEmbedding.ker_eq_bot hι, sup_bot_eq]

/-- Direct image along a projection is a left inverse to inverse image. -/
lemma dir_inv_of_isProjection (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q}
    (hπ : F.IsProjection π) (B : F.Sub Q) : F.dir π (F.inv π B) = B := by
  rw [F.dir_inv π B, IsProjection.im_eq_top hπ, inf_top_eq]

/-- A morphism with trivial kernel `⊥` is an embedding of its image. -/
lemma isEmbeddingOf_im_of_ker_eq_bot (F : NoetherianForm.{w} C) {G H : C} {f : G ⟶ H}
    (hf : F.ker f = ⊥) : F.IsEmbeddingOf f (F.im f) := by
  obtain ⟨E, ι, hι⟩ := F.exists_embedding (F.isConormal_im f)
  have hπ : F.IsProjectionOf (𝟙 G) (F.ker f) := by
    rw [hf]
    exact F.isProjectionOf_of_isIso (𝟙 G)
  obtain ⟨h, hh⟩ := F.exists_factorization f ι (𝟙 G) hι hπ
  rw [Category.id_comp] at hh
  have h' : F.IsEmbeddingOf (h.hom ≫ ι) (F.im f) := hι.comp_iso h
  rwa [hh] at h'

/-- A morphism with full image `⊤` is a projection of its kernel. -/
lemma isProjectionOf_ker_of_im_eq_top (F : NoetherianForm.{w} C) {G H : C} {f : G ⟶ H}
    (hf : F.im f = ⊤) : F.IsProjectionOf f (F.ker f) := by
  have hf' : F.op.ker f.op = ⊥ := congrArg OrderDual.toDual hf
  exact (F.toSubgroupForm.op_isEmbeddingOf_iff f.op (F.op.im f.op)).mp
    (F.op.isEmbeddingOf_im_of_ker_eq_bot hf')

/-- A morphism is an embedding if and only if its kernel is `⊥`. -/
lemma isEmbedding_iff_ker_eq_bot (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H) :
    F.IsEmbedding f ↔ F.ker f = ⊥ :=
  ⟨IsEmbedding.ker_eq_bot,
    fun hf ↦ (F.isEmbeddingOf_im_of_ker_eq_bot hf).isEmbedding (F.isConormal_im f)⟩

/-- A morphism is a projection if and only if its image is `⊤`. -/
lemma isProjection_iff_im_eq_top (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H) :
    F.IsProjection f ↔ F.im f = ⊤ :=
  ⟨IsProjection.im_eq_top,
    fun hf ↦ (F.isProjectionOf_ker_of_im_eq_top hf).isProjection (F.isNormal_ker f)⟩

/-- A morphism is an isomorphism if and only if its kernel is `⊥` and its image is `⊤`. -/
lemma isIso_iff_ker_eq_bot_and_im_eq_top (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H) :
    IsIso f ↔ F.ker f = ⊥ ∧ F.im f = ⊤ := by
  constructor
  · intro _
    exact ⟨F.ker_of_isIso f, F.im_of_isIso f⟩
  · rintro ⟨hker, him⟩
    have hι : F.IsEmbeddingOf (𝟙 H) (F.im f) := by
      rw [him]
      exact F.isEmbeddingOf_of_isIso (𝟙 H)
    have hπ : F.IsProjectionOf (𝟙 G) (F.ker f) := by
      rw [hker]
      exact F.isProjectionOf_of_isIso (𝟙 G)
    obtain ⟨h, hh⟩ := F.exists_factorization f (𝟙 H) (𝟙 G) hι hπ
    rw [Category.id_comp, Category.comp_id] at hh
    rw [← hh]
    infer_instance

/-- A morphism is an isomorphism if and only if it is both an embedding and a projection. -/
lemma isIso_iff_isEmbedding_and_isProjection (F : NoetherianForm.{w} C) {G H : C} (f : G ⟶ H) :
    IsIso f ↔ F.IsEmbedding f ∧ F.IsProjection f := by
  rw [F.isIso_iff_ker_eq_bot_and_im_eq_top, F.isEmbedding_iff_ker_eq_bot,
    F.isProjection_iff_im_eq_top]

/-- Embeddings are closed under composition. -/
lemma IsEmbedding.comp {F : NoetherianForm.{w} C} {G H I : C} {f : G ⟶ H} {g : H ⟶ I}
    (hf : F.IsEmbedding f) (hg : F.IsEmbedding g) : F.IsEmbedding (f ≫ g) := by
  rw [F.isEmbedding_iff_ker_eq_bot] at hf hg ⊢
  rw [F.ker_comp, hg, ← F.ker_def, hf]

/-- Projections are closed under composition. -/
lemma IsProjection.comp {F : NoetherianForm.{w} C} {G H I : C} {f : G ⟶ H} {g : H ⟶ I}
    (hf : F.IsProjection f) (hg : F.IsProjection g) : F.IsProjection (f ≫ g) := by
  rw [F.isProjection_iff_im_eq_top] at hf hg ⊢
  rw [F.im_comp, hf, ← F.im_def, hg]

/-! ### Interval order isomorphisms, bounded join/meet preservation, stability, and modularity -/

/-- An embedding `ι : E ⟶ G` of a conormal subgroup `S` induces an order isomorphism between
`F.Sub E` and the principal interval `Set.Iic S` of subgroups contained in `S`. -/
def embeddingOrderIso (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hS : F.IsConormal S) (hι : F.IsEmbeddingOf ι S) : F.Sub E ≃o Set.Iic S where
  toFun A := ⟨F.dir ι A, Set.mem_Iic.mpr ((F.dir_le_im ι A).trans hι.im_le)⟩
  invFun B := F.inv ι B.val
  left_inv A := F.inv_dir_of_isEmbedding (hι.isEmbedding hS) A
  right_inv B := Subtype.ext <| by
    dsimp only
    rw [F.dir_inv, IsEmbeddingOf.im_eq hι hS, inf_eq_left.mpr B.property]
  map_rel_iff' := by
    intro A₁ A₂
    change F.dir ι A₁ ≤ F.dir ι A₂ ↔ A₁ ≤ A₂
    constructor
    · intro h
      have h' : F.inv ι (F.dir ι A₁) ≤ F.inv ι (F.dir ι A₂) := F.inv_mono ι h
      rwa [F.inv_dir_of_isEmbedding (hι.isEmbedding hS),
        F.inv_dir_of_isEmbedding (hι.isEmbedding hS)] at h'
    · intro h
      exact F.dir_mono ι h

@[simp]
lemma embeddingOrderIso_apply (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hS : F.IsConormal S) (hι : F.IsEmbeddingOf ι S) (A : F.Sub E) :
    (F.embeddingOrderIso hS hι A).val = F.dir ι A :=
  rfl

@[simp]
lemma embeddingOrderIso_symm_apply (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hS : F.IsConormal S) (hι : F.IsEmbeddingOf ι S) (B : Set.Iic S) :
    (F.embeddingOrderIso hS hι).symm B = F.inv ι B.val :=
  rfl

/-- A projection `π : G ⟶ Q` of a normal subgroup `S` induces an order isomorphism between the
principal interval `Set.Ici S` of subgroups containing `S` and `F.Sub Q`. -/
def projectionOrderIso (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hS : F.IsNormal S) (hπ : F.IsProjectionOf π S) : Set.Ici S ≃o F.Sub Q where
  toFun A := F.dir π A.val
  invFun B := ⟨F.inv π B, Set.mem_Ici.mpr (hπ.le_ker.trans (F.ker_le_inv π B))⟩
  left_inv A := Subtype.ext <| by
    dsimp only
    rw [F.inv_dir, IsProjectionOf.ker_eq hπ hS, sup_eq_left.mpr A.property]
  right_inv B := F.dir_inv_of_isProjection (hπ.isProjection hS) B
  map_rel_iff' := by
    intro A₁ A₂
    change F.dir π A₁.val ≤ F.dir π A₂.val ↔ A₁ ≤ A₂
    constructor
    · intro h
      have h' : F.inv π (F.dir π A₁.val) ≤ F.inv π (F.dir π A₂.val) := F.inv_mono π h
      rw [F.inv_dir, F.inv_dir, IsProjectionOf.ker_eq hπ hS,
        sup_eq_left.mpr A₁.property, sup_eq_left.mpr A₂.property] at h'
      exact h'
    · intro h
      exact F.dir_mono π h

@[simp]
lemma projectionOrderIso_apply (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hS : F.IsNormal S) (hπ : F.IsProjectionOf π S) (A : Set.Ici S) :
    F.projectionOrderIso hS hπ A = F.dir π A.val :=
  rfl

@[simp]
lemma projectionOrderIso_symm_apply (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hS : F.IsNormal S) (hπ : F.IsProjectionOf π S) (B : F.Sub Q) :
    ((F.projectionOrderIso hS hπ).symm B).val = F.inv π B :=
  rfl

/-- Inverse image along an embedding `ι` of a conormal subgroup `S` preserves binary joins of
subgroups contained in `S`. -/
lemma inv_sup_of_sup_le (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G} {S : F.Sub G}
    (hS : F.IsConormal S) (hι : F.IsEmbeddingOf ι S) {A B : F.Sub G} (hAB : A ⊔ B ≤ S) :
    F.inv ι (A ⊔ B) = F.inv ι A ⊔ F.inv ι B := by
  have him : F.im ι = S := IsEmbeddingOf.im_eq hι hS
  have hA : F.dir ι (F.inv ι A) = A := by
    rw [F.dir_inv, him, inf_eq_left.mpr (le_sup_left.trans hAB)]
  have hB : F.dir ι (F.inv ι B) = B := by
    rw [F.dir_inv, him, inf_eq_left.mpr (le_sup_right.trans hAB)]
  calc
    F.inv ι (A ⊔ B) = F.inv ι (F.dir ι (F.inv ι A) ⊔ F.dir ι (F.inv ι B)) := by rw [hA, hB]
    _ = F.inv ι (F.dir ι (F.inv ι A ⊔ F.inv ι B)) := by rw [F.dir_sup]
    _ = F.inv ι A ⊔ F.inv ι B := F.inv_dir_of_isEmbedding (hι.isEmbedding hS) _

/-- Direct image along a projection `π` of a normal subgroup `S` preserves binary meets of
subgroups containing `S`. -/
lemma dir_inf_of_le_inf (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q} {S : F.Sub G}
    (hS : F.IsNormal S) (hπ : F.IsProjectionOf π S) {A B : F.Sub G} (hAB : S ≤ A ⊓ B) :
    F.dir π (A ⊓ B) = F.dir π A ⊓ F.dir π B := by
  have hS' : F.op.IsConormal (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isConormal_iff (OrderDual.toDual S)).mpr hS
  have hπ' : F.op.IsEmbeddingOf π.op (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isEmbeddingOf_iff π.op (OrderDual.toDual S)).mpr hπ
  have hAB' : OrderDual.toDual A ⊔ OrderDual.toDual B ≤ OrderDual.toDual S := hAB
  exact congrArg OrderDual.ofDual (F.op.inv_sup_of_sup_le hS' hπ' hAB')

/-- Direct image along a projection preserves normality of subgroups. -/
lemma isNormal_dir_of_isProjection (F : NoetherianForm.{w} C) {G Q : C} {π : G ⟶ Q}
    (hπ : F.IsProjection π) {N : F.Sub G} (hN : F.IsNormal N) : F.IsNormal (F.dir π N) := by
  rcases hπ with ⟨K, hK, hπK⟩
  have hKeq : F.ker π = K := IsProjectionOf.ker_eq hπK hK
  rcases F.isNormal_sup hN hK with ⟨V, g, hNKg⟩
  have hKg : K ≤ F.ker g := by
    rw [← hNKg]
    exact le_sup_right
  obtain ⟨v, hv, _⟩ := hπK.existsUnique g hKg
  refine ⟨V, v, ?_⟩
  calc
    F.dir π N = F.dir π (F.inv π (F.dir π N)) := (F.dir_inv_dir π N).symm
    _ = F.dir π (N ⊔ F.ker π) := by rw [F.inv_dir]
    _ = F.dir π (F.ker g) := by rw [hKeq, hNKg]
    _ = F.dir π (F.ker (π ≫ v)) := by rw [hv]
    _ = F.dir π (F.inv π (F.ker v)) := by rw [F.ker_comp]
    _ = F.ker v := F.dir_inv_of_isProjection (hπK.isProjection hK) (F.ker v)

/-- Inverse image along an embedding preserves conormality of subgroups. -/
lemma isConormal_inv_of_isEmbedding (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G}
    (hι : F.IsEmbedding ι) {S : F.Sub G} (hS : F.IsConormal S) : F.IsConormal (F.inv ι S) := by
  have hι' : F.op.IsProjection ι.op :=
    (F.toSubgroupForm.op_isProjection_iff ι.op).mpr hι
  have hS' : F.op.IsNormal (OrderDual.toDual S) :=
    (F.toSubgroupForm.op_isNormal_iff (OrderDual.toDual S)).mpr hS
  exact (F.toSubgroupForm.op_isNormal_iff (F.op.dir ι.op (OrderDual.toDual S))).mp
    (F.op.isNormal_dir_of_isProjection hι' hS')

/-- Restricted modular law when `Y` is normal and `Z` is conormal with `X ≤ Z`. -/
lemma restricted_modular_law_of_normal_conormal (F : NoetherianForm.{w} C) {G : C}
    {X Y Z : F.Sub G} (hY : F.IsNormal Y) (hZ : F.IsConormal Z) (hXZ : X ≤ Z) :
    X ⊔ (Y ⊓ Z) = (X ⊔ Y) ⊓ Z := by
  obtain ⟨Q, π, hπ⟩ := F.exists_projection hY
  obtain ⟨E, ι, hι⟩ := F.exists_embedding hZ
  have hkerπ : F.ker π = Y := IsProjectionOf.ker_eq hπ hY
  have himι : F.im ι = Z := IsEmbeddingOf.im_eq hι hZ
  have hinvY : F.inv ι Y = F.inv ι (Y ⊓ Z) := by
    calc
      F.inv ι Y = F.inv ι (F.dir ι (F.inv ι Y)) := (F.inv_dir_inv ι Y).symm
      _ = F.inv ι (Y ⊓ Z) := by rw [F.dir_inv, himι]
  have hsup_le : X ⊔ (Y ⊓ Z) ≤ Z := sup_le hXZ inf_le_right
  have h1 : F.inv (ι ≫ π) (F.dir (ι ≫ π) (F.inv ι X)) = F.inv ι (X ⊔ (Y ⊓ Z)) := by
    calc
      F.inv (ι ≫ π) (F.dir (ι ≫ π) (F.inv ι X))
          = F.inv ι X ⊔ F.ker (ι ≫ π) := F.inv_dir (ι ≫ π) (F.inv ι X)
      _ = F.inv ι X ⊔ F.inv ι Y := by rw [F.ker_comp, hkerπ]
      _ = F.inv ι X ⊔ F.inv ι (Y ⊓ Z) := by rw [hinvY]
      _ = F.inv ι (X ⊔ (Y ⊓ Z)) := (F.inv_sup_of_sup_le hZ hι hsup_le).symm
  have h2 : F.inv (ι ≫ π) (F.dir (ι ≫ π) (F.inv ι X)) = F.inv ι (X ⊔ Y) := by
    rw [F.dir_comp, F.inv_comp, F.dir_inv, himι, inf_eq_left.mpr hXZ, F.inv_dir, hkerπ]
  have hinv_eq : F.inv ι (X ⊔ (Y ⊓ Z)) = F.inv ι (X ⊔ Y) := h1.symm.trans h2
  calc
    X ⊔ (Y ⊓ Z) = (X ⊔ (Y ⊓ Z)) ⊓ Z := (inf_eq_left.mpr hsup_le).symm
    _ = F.dir ι (F.inv ι (X ⊔ (Y ⊓ Z))) := by rw [F.dir_inv, himι]
    _ = F.dir ι (F.inv ι (X ⊔ Y)) := by rw [hinv_eq]
    _ = (X ⊔ Y) ⊓ Z := by rw [F.dir_inv, himι]

/-- Restricted modular law when `Y` is conormal and `X` is normal with `X ≤ Z`. -/
lemma restricted_modular_law_of_conormal_normal (F : NoetherianForm.{w} C) {G : C}
    {X Y Z : F.Sub G} (hY : F.IsConormal Y) (hX : F.IsNormal X) (hXZ : X ≤ Z) :
    X ⊔ (Y ⊓ Z) = (X ⊔ Y) ⊓ Z := by
  have hY' : F.op.IsNormal (OrderDual.toDual Y) :=
    (F.toSubgroupForm.op_isNormal_iff (OrderDual.toDual Y)).mpr hY
  have hX' : F.op.IsConormal (OrderDual.toDual X) :=
    (F.toSubgroupForm.op_isConormal_iff (OrderDual.toDual X)).mpr hX
  have h : Z ⊓ (Y ⊔ X) = (Z ⊓ Y) ⊔ X :=
    congrArg OrderDual.ofDual (F.op.restricted_modular_law_of_normal_conormal hY' hX' hXZ)
  rw [sup_comm X, inf_comm Y Z, ← h, inf_comm, sup_comm]

/-! ### Canonical chosen embeddings and projections -/

/-- A chosen domain object for a universal embedding of a conormal subgroup `S`. -/
noncomputable def embObj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : C :=
  (F.exists_embedding hS).choose

/-- A chosen universal embedding `F.embObj hS ⟶ G` of a conormal subgroup `S`. -/
noncomputable def emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : F.embObj hS ⟶ G :=
  (F.exists_embedding hS).choose_spec.choose

/-- The chosen morphism `F.emb hS` is an embedding of `S`. -/
lemma isEmbeddingOf_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : F.IsEmbeddingOf (F.emb hS) S :=
  (F.exists_embedding hS).choose_spec.choose_spec

/-- The chosen morphism `F.emb hS` is an embedding. -/
lemma isEmbedding_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : F.IsEmbedding (F.emb hS) :=
  (F.isEmbeddingOf_emb hS).isEmbedding hS

/-- The chosen embedding `F.emb hS` is a monomorphism. -/
lemma mono_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : Mono (F.emb hS) :=
  IsEmbeddingOf.mono (F.isEmbeddingOf_emb hS)

@[simp]
lemma im_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : F.im (F.emb hS) = S :=
  IsEmbeddingOf.im_eq (F.isEmbeddingOf_emb hS) hS

@[simp]
lemma ker_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) : F.ker (F.emb hS) = ⊥ :=
  IsEmbeddingOf.ker_eq_bot (F.isEmbeddingOf_emb hS)

@[simp]
lemma inv_dir_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) (A : F.Sub (F.embObj hS)) :
    F.inv (F.emb hS) (F.dir (F.emb hS) A) = A :=
  F.inv_dir_of_isEmbedding (F.isEmbedding_emb hS) A

@[simp]
lemma dir_inv_emb (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) (B : F.Sub G) :
    F.dir (F.emb hS) (F.inv (F.emb hS) B) = B ⊓ S := by
  rw [F.dir_inv, F.im_emb hS]

/-- Direct image after inverse image along `F.emb hS` fixes subgroups contained in `S`. -/
lemma dir_inv_emb_of_le (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsConormal S) {B : F.Sub G} (hB : B ≤ S) :
    F.dir (F.emb hS) (F.inv (F.emb hS) B) = B := by
  rw [F.dir_inv_emb, inf_eq_left.mpr hB]

/-- A chosen codomain object for a universal projection of a normal subgroup `S`. -/
noncomputable def projObj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : C :=
  (F.exists_projection hS).choose

/-- A chosen universal projection `G ⟶ F.projObj hS` of a normal subgroup `S`. -/
noncomputable def proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : G ⟶ F.projObj hS :=
  (F.exists_projection hS).choose_spec.choose

/-- The chosen morphism `F.proj hS` is a projection of `S`. -/
lemma isProjectionOf_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : F.IsProjectionOf (F.proj hS) S :=
  (F.exists_projection hS).choose_spec.choose_spec

/-- The chosen morphism `F.proj hS` is a projection. -/
lemma isProjection_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : F.IsProjection (F.proj hS) :=
  (F.isProjectionOf_proj hS).isProjection hS

/-- The chosen projection `F.proj hS` is an epimorphism. -/
lemma epi_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : Epi (F.proj hS) :=
  IsProjectionOf.epi (F.isProjectionOf_proj hS)

@[simp]
lemma ker_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : F.ker (F.proj hS) = S :=
  IsProjectionOf.ker_eq (F.isProjectionOf_proj hS) hS

@[simp]
lemma im_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) : F.im (F.proj hS) = ⊤ :=
  IsProjectionOf.im_eq_top (F.isProjectionOf_proj hS)

@[simp]
lemma dir_inv_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) (B : F.Sub (F.projObj hS)) :
    F.dir (F.proj hS) (F.inv (F.proj hS) B) = B :=
  F.dir_inv_of_isProjection (F.isProjection_proj hS) B

@[simp]
lemma inv_dir_proj (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) (A : F.Sub G) :
    F.inv (F.proj hS) (F.dir (F.proj hS) A) = A ⊔ S := by
  rw [F.inv_dir, F.ker_proj hS]

/-- Inverse image after direct image along `F.proj hS` fixes subgroups containing `S`. -/
lemma inv_dir_proj_of_le (F : NoetherianForm.{w} C) {G : C} {S : F.Sub G}
    (hS : F.IsNormal S) {A : F.Sub G} (hA : S ≤ A) :
    F.inv (F.proj hS) (F.dir (F.proj hS) A) = A := by
  rw [F.inv_dir_proj, sup_eq_left.mpr hA]

/-! ### Relative normality and subquotients -/

/-- A subgroup `B : F.Sub G` is normal to `A : F.Sub G` when `B ≤ A`, `A` is conormal in `G`, and
the inverse image of `B` along an embedding of `A` is normal in the domain of the embedding. -/
def NormalTo (F : NoetherianForm.{w} C) {G : C} (B A : F.Sub G) : Prop :=
  B ≤ A ∧ ∃ hA : F.IsConormal A, F.IsNormal (F.inv (F.emb hA) B)

/-- Definitional characterization of `NoetherianForm.NormalTo`. -/
lemma normalTo_iff (F : NoetherianForm.{w} C) {G : C} (B A : F.Sub G) :
    F.NormalTo B A ↔ B ≤ A ∧ ∃ hA : F.IsConormal A, F.IsNormal (F.inv (F.emb hA) B) :=
  Iff.rfl

/-- Relative normality `F.NormalTo B A` is independent of the choice of embedding of `A`: for any
embedding `ι : E ⟶ G` of a conormal subgroup `A`, `F.NormalTo B A` holds iff `B ≤ A` and
`F.inv ι B` is normal in `E`. -/
lemma normalTo_iff_of_isEmbeddingOf (F : NoetherianForm.{w} C) {E G : C} {ι : E ⟶ G}
    {B A : F.Sub G} (hA : F.IsConormal A) (hι : F.IsEmbeddingOf ι A) :
    F.NormalTo B A ↔ B ≤ A ∧ F.IsNormal (F.inv ι B) := by
  let e : E ≅ F.embObj hA := hι.iso (F.isEmbeddingOf_emb hA)
  constructor
  · rintro ⟨hBA, hA', hN⟩
    refine ⟨hBA, ?_⟩
    have hinv : F.inv ι B = F.inv e.hom (F.inv (F.emb hA) B) := by
      rw [← F.inv_comp, hι.iso_hom_comp (F.isEmbeddingOf_emb hA)]
    rw [hinv]
    exact F.isNormal_inv e.hom hN
  · rintro ⟨hBA, hN⟩
    refine ⟨hBA, hA, ?_⟩
    have hinv : F.inv (F.emb hA) B = F.inv e.inv (F.inv ι B) := by
      rw [← F.inv_comp, hι.iso_inv_comp (F.isEmbeddingOf_emb hA)]
    rw [hinv]
    exact F.isNormal_inv e.inv hN

/-- A subgroup is normal to `⊤` if and only if it is normal. -/
lemma normalTo_top_iff (F : NoetherianForm.{w} C) {G : C} (B : F.Sub G) :
    F.NormalTo B ⊤ ↔ F.IsNormal B := by
  rw [F.normalTo_iff_of_isEmbeddingOf (F.isConormal_top G) (F.isEmbeddingOf_of_isIso (𝟙 G)),
    F.inv_id]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨le_top, h⟩⟩

/-- If `B` is normal to `A`, then `B ≤ A`. -/
lemma NormalTo.le {F : NoetherianForm.{w} C} {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : B ≤ A :=
  hBA.1

/-- If `B` is normal to `A`, then `A` is conormal. -/
lemma NormalTo.isConormal {F : NoetherianForm.{w} C} {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.IsConormal A :=
  let ⟨hA, _⟩ := hBA.2
  hA

/-- If `B` is normal to `A`, then the inverse image of `B` along the chosen embedding `F.emb` of
`A` is normal. -/
lemma NormalTo.isNormal_inv_emb {F : NoetherianForm.{w} C} {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.IsNormal (F.inv (F.emb hBA.isConormal) B) :=
  let ⟨_, hN⟩ := hBA.2
  hN

/-- If `B` is normal to `A`, then the inverse image of `B` along any embedding of `A` is normal. -/
lemma NormalTo.isNormal_inv_of_isEmbeddingOf {F : NoetherianForm.{w} C} {E G : C} {ι : E ⟶ G}
    {B A : F.Sub G} (hBA : F.NormalTo B A) (hι : F.IsEmbeddingOf ι A) :
    F.IsNormal (F.inv ι B) :=
  ((F.normalTo_iff_of_isEmbeddingOf hBA.isConormal hι).mp hBA).2

/-- Every normal subgroup `B` contained in a conormal subgroup `A` is normal to `A`. -/
lemma NormalTo.of_isNormal {F : NoetherianForm.{w} C} {G : C} {B A : F.Sub G}
    (hBA : B ≤ A) (hA : F.IsConormal A) (hB : F.IsNormal B) : F.NormalTo B A :=
  ⟨hBA, hA, F.isNormal_inv (F.emb hA) hB⟩

/-- A subgroup that is both conormal and normal is normal to itself. -/
lemma NormalTo.refl_of_isNormal {F : NoetherianForm.{w} C} {G : C} {A : F.Sub G}
    (hA : F.IsConormal A) (hAnorm : F.IsNormal A) : F.NormalTo A A :=
  NormalTo.of_isNormal le_rfl hA hAnorm

/-- The bottom subgroup `⊥` is normal to every conormal subgroup `A`. -/
lemma NormalTo.bot {F : NoetherianForm.{w} C} {G : C} {A : F.Sub G}
    (hA : F.IsConormal A) : F.NormalTo ⊥ A :=
  NormalTo.of_isNormal bot_le hA (F.isNormal_bot G)

/-- The canonical subquotient `A / B` associated with a relative normality witness
`hBA : F.NormalTo B A`, defined as the codomain of the chosen projection of
`F.inv (F.emb hBA.isConormal) B`. -/
noncomputable def subquotient (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : C :=
  F.projObj hBA.isNormal_inv_emb

/-- The canonical quotient projection `F.embObj hBA.isConormal ⟶ F.subquotient hBA`. -/
noncomputable def subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.embObj hBA.isConormal ⟶ F.subquotient hBA :=
  F.proj hBA.isNormal_inv_emb

/-- The canonical morphism `F.subquotientProj hBA` is a projection of
`F.inv (F.emb hBA.isConormal) B`. -/
lemma isProjectionOf_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) :
    F.IsProjectionOf (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) B) :=
  F.isProjectionOf_proj hBA.isNormal_inv_emb

/-- The canonical morphism `F.subquotientProj hBA` is a projection. -/
lemma isProjection_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.IsProjection (F.subquotientProj hBA) :=
  F.isProjection_proj hBA.isNormal_inv_emb

/-- The canonical morphism `F.subquotientProj hBA` is an epimorphism. -/
lemma epi_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : Epi (F.subquotientProj hBA) :=
  F.epi_proj hBA.isNormal_inv_emb

@[simp]
lemma ker_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) :
    F.ker (F.subquotientProj hBA) = F.inv (F.emb hBA.isConormal) B :=
  F.ker_proj hBA.isNormal_inv_emb

@[simp]
lemma im_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.im (F.subquotientProj hBA) = ⊤ :=
  F.im_proj hBA.isNormal_inv_emb

@[simp]
lemma dir_inv_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (S : F.Sub (F.subquotient hBA)) :
    F.dir (F.subquotientProj hBA) (F.inv (F.subquotientProj hBA) S) = S :=
  F.dir_inv_proj hBA.isNormal_inv_emb S

@[simp]
lemma inv_dir_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (S : F.Sub (F.embObj hBA.isConormal)) :
    F.inv (F.subquotientProj hBA) (F.dir (F.subquotientProj hBA) S) =
      S ⊔ F.inv (F.emb hBA.isConormal) B :=
  F.inv_dir_proj hBA.isNormal_inv_emb S

/-- A subquotient `F.subquotient hBA` is trivial if and only if `B = A`. -/
lemma isTrivial_subquotient_iff (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : F.IsTrivial (F.subquotient hBA) ↔ B = A := by
  constructor
  · intro htriv
    have hker_top : F.ker (F.subquotientProj hBA) = ⊤ := htriv.ker_to (F.subquotientProj hBA)
    rw [F.ker_subquotientProj] at hker_top
    calc
      B = B ⊓ A := (inf_eq_left.mpr hBA.le).symm
      _ = F.dir (F.emb hBA.isConormal) (F.inv (F.emb hBA.isConormal) B) :=
        (F.dir_inv_emb hBA.isConormal B).symm
      _ = F.dir (F.emb hBA.isConormal) ⊤ := by rw [hker_top]
      _ = A := F.im_emb hBA.isConormal
  · rintro rfl
    rw [F.isTrivial_iff]
    calc
      (⊥ : F.Sub (F.subquotient hBA))
          = F.dir (F.subquotientProj hBA) (F.inv (F.subquotientProj hBA) ⊥) :=
        (F.dir_inv_subquotientProj hBA ⊥).symm
      _ = F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) B) := by
        rw [← F.ker_def, F.ker_subquotientProj]
      _ = F.dir (F.subquotientProj hBA)
            (F.inv (F.emb hBA.isConormal) (F.im (F.emb hBA.isConormal))) := by
        rw [F.im_emb]
      _ = F.im (F.subquotientProj hBA) := by rw [F.inv_im_eq_top, F.im_def]
      _ = ⊤ := F.im_subquotientProj hBA

/-- Round-trip identity recovering any intermediate subgroup `T` with `B ≤ T ≤ A` from its image
in the subquotient `F.subquotient hBA`. -/
lemma dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb (F : NoetherianForm.{w} C) {G : C}
    {B A : F.Sub G} (hBA : F.NormalTo B A) {T : F.Sub G} (hBT : B ≤ T) (hTA : T ≤ A) :
    F.dir (F.emb hBA.isConormal)
      (F.inv (F.subquotientProj hBA)
        (F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T))) = T := by
  rw [F.inv_dir_subquotientProj, sup_eq_left.mpr (F.inv_mono _ hBT), F.dir_inv_emb,
    inf_eq_left.mpr hTA]

/-- Round-trip identity recovering any subgroup `S` of the subquotient `F.subquotient hBA` after
lifting to `G` and projecting back. -/
lemma dir_subquotientProj_inv_emb_dir_emb_inv_subquotientProj (F : NoetherianForm.{w} C) {G : C}
    {B A : F.Sub G} (hBA : F.NormalTo B A) (S : F.Sub (F.subquotient hBA)) :
    F.dir (F.subquotientProj hBA)
      (F.inv (F.emb hBA.isConormal)
        (F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S))) = S := by
  rw [F.inv_dir_emb, F.dir_inv_subquotientProj]

/-- Every subgroup lifted from `F.subquotient hBA` to `G` contains `B`. -/
lemma le_dir_emb_inv_subquotientProj (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (S : F.Sub (F.subquotient hBA)) :
    B ≤ F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S) := by
  calc
    B = B ⊓ A := (inf_eq_left.mpr hBA.le).symm
    _ = F.dir (F.emb hBA.isConormal) (F.inv (F.emb hBA.isConormal) B) :=
      (F.dir_inv_emb hBA.isConormal B).symm
    _ = F.dir (F.emb hBA.isConormal) (F.ker (F.subquotientProj hBA)) := by
      rw [F.ker_subquotientProj]
    _ ≤ F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S) :=
      F.dir_mono _ (F.ker_le_inv _ S)

/-- Every subgroup lifted from `F.subquotient hBA` to `G` is contained in `A`. -/
lemma dir_emb_inv_subquotientProj_le (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (S : F.Sub (F.subquotient hBA)) :
    F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S) ≤ A :=
  (F.dir_le_im _ _).trans_eq (F.im_emb hBA.isConormal)

/-- The canonical order isomorphism between the interval `Set.Icc B A` of intermediate subgroups
and the subgroup lattice `F.Sub (F.subquotient hBA)` of the subquotient `A / B`. -/
noncomputable def subquotientOrderIso (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) : Set.Icc B A ≃o F.Sub (F.subquotient hBA) where
  toFun T := F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T.val)
  invFun S :=
    ⟨F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S),
      Set.mem_Icc.mpr ⟨F.le_dir_emb_inv_subquotientProj hBA S,
        F.dir_emb_inv_subquotientProj_le hBA S⟩⟩
  left_inv T := Subtype.ext <| by
    dsimp only
    exact F.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb hBA T.property.1 T.property.2
  right_inv S := F.dir_subquotientProj_inv_emb_dir_emb_inv_subquotientProj hBA S
  map_rel_iff' := by
    intro T₁ T₂
    change F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T₁.val) ≤
      F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T₂.val) ↔ T₁ ≤ T₂
    constructor
    · intro h
      have h' := F.dir_mono (F.emb hBA.isConormal) (F.inv_mono (F.subquotientProj hBA) h)
      rwa [F.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb hBA T₁.property.1
        T₁.property.2,
        F.dir_emb_inv_subquotientProj_dir_subquotientProj_inv_emb hBA T₂.property.1 T₂.property.2]
          at h'
    · intro h
      exact F.dir_mono _ (F.inv_mono _ h)

@[simp]
lemma subquotientOrderIso_apply (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (T : Set.Icc B A) :
    F.subquotientOrderIso hBA T =
      F.dir (F.subquotientProj hBA) (F.inv (F.emb hBA.isConormal) T.val) :=
  rfl

@[simp]
lemma subquotientOrderIso_symm_apply (F : NoetherianForm.{w} C) {G : C} {B A : F.Sub G}
    (hBA : F.NormalTo B A) (S : F.Sub (F.subquotient hBA)) :
    ((F.subquotientOrderIso hBA).symm S).val =
      F.dir (F.emb hBA.isConormal) (F.inv (F.subquotientProj hBA) S) :=
  rfl

end CategoryTheory.NoetherianForm
