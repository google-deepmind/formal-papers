module

public import PaperLib.Algebra.Band.Examples
public import PaperLib.Algebra.Band.Limits

/-!
# Inverse Systems of Bands, Unit Limits, and Directed Idyll Decomposition

Contravariant inverse systems of bands (`BandTower`), concrete limits (`BandTower.Limit`),
categorical cones in `BandCat`, functoriality and reindexing, unit limits (`BandTower.UnitLimit`),
and the directed idyll decomposition
$\varprojlim_\Lambda B_\lambda \cong \{0\} \sqcup \varprojlim_\Lambda B_\lambda^\times$.

## Main declarations

- `BandTower`, `BandTower.Limit`, `BandTower.proj`, `BandTower.lift`, `BandTower.coneEquiv`,
  `BandTower.diagram`, `BandTower.limitBandEquivSections`, `BandTower.cone`, `BandTower.coneIsLimit`
- `BandTower.mapLimit`, `BandTower.mapLimit_injective`, `BandTower.mapLimit_reflectsNull`,
  `BandTower.equivLimit`, `BandTower.reindexCofinalEquiv`, `BandTower.reindexOrderIsoLimitEquiv`,
  `BandTower.natPnatOrderIso`, `BandTower.UnitLimit`, `BandTower.unitsEquiv`,
  `BandTower.instIsIdyllLimit`, `Band.IsIdyll.withZeroUnitsEquiv`,
  `BandTower.idyllLimitMulEquivWithZero`, `BandTower.bijective_lift_iff_bijective_liftUnits`,
  `BandTower.bijective_lift_iff`, `BandTower.const`, `BandTower.exists_directed_idyll_tower_equiv`,
  `BandTower.subsingleton_limit_pempty`, `BandTower.exists_ne_zero_not_isUnit_of_not_isDirected`

## References

* Toshiro Hiranouchi, *Krasner Completions of Filtered Bands*, arXiv:2609.00820 (2026) (source
  licensed under CC BY 4.0).
-/

open CategoryTheory Limits Opposite
open scoped Band

universe u u' v v₁ v₂ w

/-! ### Section 1: Concrete Inverse Systems (`BandTower`) and Inverse Limits -/

/-- Inverse system of bands indexed by a preorder `Λ`, with `map h : obj j →ᵇ obj i` (`i ≤ j`). -/
public structure BandTower (Λ : Type u) [Preorder Λ] : Type (max u (v + 1)) where
  /-- Carrier type at index `i : Λ`. -/
  obj : Λ → Type v
  /-- `Band` structure at index `i : Λ`. -/
  [instBand : ∀ i, Band (obj i)]
  /-- Contravariant transition morphism `obj j →ᵇ obj i` for `i ≤ j`. -/
  map : ∀ ⦃i j : Λ⦄, i ≤ j → (obj j →ᵇ obj i)
  /-- Reflexivity law `map h = BandHom.id (obj i)` for `h : i ≤ i`. -/
  map_refl : ∀ (i : Λ) (h : i ≤ i), map h = BandHom.id (obj i)
  /-- Contravariant composition law `(map hij).comp (map hjk) = map (hij.trans hjk)`. -/
  map_comp : ∀ ⦃i j k : Λ⦄ (hij : i ≤ j) (hjk : j ≤ k),
    (map hij).comp (map hjk) = map (hij.trans hjk)

attribute [instance] BandTower.instBand

namespace BandTower

section Basic
variable {Λ : Type u} [Preorder Λ] (S : BandTower.{u, v} Λ)

@[simp, grind =] public lemma map_refl_apply (i : Λ) (h : i ≤ i) (x : S.obj i) :
    S.map h x = x := by rw [S.map_refl i h, BandHom.id_apply]

@[simp, grind =] public lemma map_comp_apply {i j k : Λ} (hij : i ≤ j) (hjk : j ≤ k)
    (x : S.obj k) : S.map hij (S.map hjk x) = S.map (hij.trans hjk) x :=
  DFunLike.congr_fun (S.map_comp hij hjk) x

/-- Concrete inverse limit `{x : ∀ i : Λ, S.obj i // ∀ h : i ≤ j, S.map h (x j) = x i}`. -/
@[expose] public def Limit : Type (max u v) :=
  {x : ∀ i : Λ, S.obj i // ∀ ⦃i j : Λ⦄ (h : i ≤ j), S.map h (x j) = x i}

/-- Coercion from `S.Limit` to coordinate families `∀ i : Λ, S.obj i`. -/
public instance instCoeFunLimit : CoeFun S.Limit (fun _ ↦ ∀ i : Λ, S.obj i) := ⟨Subtype.val⟩

@[ext] public theorem Limit.ext {S : BandTower.{u, v} Λ} {x y : S.Limit}
    (h : ∀ i : Λ, x i = y i) : x = y := Subtype.ext (funext h)

@[simp, grind =] public lemma Limit.map_eq {S : BandTower.{u, v} Λ} (x : S.Limit) {i j : Λ}
    (h : i ≤ j) : S.map h (x j) = x i := x.property h

public instance instZeroLimit : Zero S.Limit := ⟨⟨0, fun _ _ h ↦ map_zero (S.map h)⟩⟩

public instance instOneLimit : One S.Limit := ⟨⟨1, fun _ _ h ↦ map_one (S.map h)⟩⟩

public instance instMulLimit : Mul S.Limit :=
  ⟨fun x y ↦ ⟨x.val * y.val, fun _ _ h ↦ by rw [Pi.mul_apply, Pi.mul_apply, map_mul, x.property h,
      y.property h]⟩⟩

public instance instPowNatLimit : Pow S.Limit ℕ :=
  ⟨fun x n ↦ ⟨x.val ^ n, fun _ _ h ↦ by rw [Pi.pow_apply, Pi.pow_apply, map_pow, x.property h]⟩⟩

/-- Componentwise `CommMonoidWithZero` structure on `S.Limit`. -/
public noncomputable instance instCommMonoidWithZeroLimit : CommMonoidWithZero S.Limit :=
  (Subtype.coe_injective : Function.Injective (Subtype.val : S.Limit → ∀ i : Λ, S.obj i))
    |>.commMonoidWithZero Subtype.val rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] public lemma Limit.zero_apply (S : BandTower.{u, v} Λ) (i : Λ) : (0 : S.Limit) i = 0 := rfl

@[simp] public lemma Limit.one_apply (S : BandTower.{u, v} Λ) (i : Λ) : (1 : S.Limit) i = 1 := rfl

@[simp, grind =] public lemma Limit.mul_apply {S : BandTower.{u, v} Λ} (x y : S.Limit) (i : Λ) :
    (x * y) i = x i * y i := rfl

@[simp, grind =] public lemma Limit.pow_apply {S : BandTower.{u, v} Λ} (x : S.Limit) (n : ℕ)
    (i : Λ) : (x ^ n) i = (x i) ^ n := rfl

/-- Underlying pointed monoid coordinate projection `S.Limit →*₀ S.obj i`. -/
public noncomputable def projMonoidHom (i : Λ) : S.Limit →*₀ S.obj i :=
  { toFun x := x i, map_zero' := rfl, map_one' := rfl, map_mul' _ _ := rfl }

@[simp, grind =] public lemma projMonoidHom_apply (i : Λ) (x : S.Limit) :
    S.projMonoidHom i x = x i := by rfl

/-- Componentwise `Band` structure on `S.Limit`. -/
public noncomputable instance instBandLimit : Band S.Limit where
  nullSet := {m : Multiset S.Limit | ∀ i : Λ, m.map (S.projMonoidHom i) ∈ Band.nullSet}
  zero_mem_nullSet i := by simp
  zero_cons_mem_nullSet s := forall_congr' fun i ↦ by simp
  add_mem_nullSet s t hs ht i := by
    simpa [Multiset.map_add] using Band.add_mem_nullSet _ _ (hs i) (ht i)
  mul_mem_nullSet a s hs i := by
    have hmap : (s.map (a * ·)).map (S.projMonoidHom i) =
        (s.map (S.projMonoidHom i)).map (a i * ·) := by rw [Multiset.map_map, Multiset.map_map]; rfl
    change (s.map (a * ·)).map (S.projMonoidHom i) ∈ Band.nullSet
    rw [hmap]; exact Band.mul_mem_nullSet (a i) _ (hs i)
  existsUnique_add_mem_nullSet x := by
    let cand : S.Limit :=
      ⟨fun i ↦ Band.addInv (x i), fun _ _ h ↦ by rw [(S.map h).map_addInv, x.property h]⟩
    refine ⟨cand, fun i ↦ ?_, fun y hy ↦ Limit.ext fun i ↦ ?_⟩
    · rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons]; exact Band.add_addInv_mem_nullSet (x i)
    · have hi : ({x, y} : Multiset S.Limit).map (S.projMonoidHom i) ∈ Band.nullSet := hy i
      rw [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        ← Multiset.insert_eq_cons] at hi; exact Band.addInv_unique hi

/-- Canonical coordinate projection `S.Limit →ᵇ S.obj i` as a morphism of bands. -/
public noncomputable def proj (i : Λ) : S.Limit →ᵇ S.obj i :=
  { toMonoidWithZeroHom := S.projMonoidHom i, map_nullSet' _ hs := hs i }

public lemma proj_def (i : Λ) : (S.proj i).toMonoidWithZeroHom = S.projMonoidHom i := by rfl

@[simp, grind =] public lemma proj_apply (i : Λ) (x : S.Limit) : S.proj i x = x i := by rfl

@[simp] public theorem map_comp_proj {S : BandTower.{u, v} Λ} {i j : Λ} (h : i ≤ j) :
    (S.map h).comp (S.proj j) = S.proj i := BandHom.ext fun x ↦ by simp [BandHom.comp_apply]

/-- A multiset in `S.Limit` is null iff its pushforward along every `S.proj i` is null. -/
@[grind =] public theorem mem_nullSet_iff {S : BandTower.{u, v} Λ} {m : Multiset S.Limit} :
    m ∈ Band.nullSet ↔ ∀ i : Λ, m.map (S.proj i) ∈ Band.nullSet := Iff.rfl

/-- A pointed formal sum in `S.Limit` lies in `Band.nullIdeal` iff every pushforward does. -/
@[grind =] public theorem mem_nullIdeal_iff {S : BandTower.{u, v} Λ}
    {s : PointedFormalSum S.Limit} :
    s ∈ Band.nullIdeal S.Limit ↔ ∀ i : Λ,
      PointedFormalSum.map (S.proj i).toMonoidWithZeroHom s ∈ Band.nullIdeal (S.obj i) := by
  classical
  simp only [Band.mem_nullIdeal_iff, PointedFormalSum.toMultiset_map,
    BandHom.coe_toMonoidWithZeroHom, Band.filter_ne_zero_mem_nullSet]; exact mem_nullSet_iff

/-- A finite family in `S.Limit` is null iff every coordinate family is null. -/
public theorem isNullFamily_iff {S : BandTower.{u, v} Λ} {ι : Type*} (s : Finset ι)
    (x : ι → S.Limit) :
    Band.IsNullFamily s x ↔ ∀ i : Λ, Band.IsNullFamily s (fun k ↦ x k i) := by
  rw [Band.isNullFamily_def, mem_nullSet_iff]
  refine forall_congr' fun i ↦ ?_; rw [Band.isNullFamily_def, Multiset.map_map]; rfl

/-- A finite formal sum in `S.Limit` lies in `Band.nullIdeal` iff every coordinate sum does. -/
public theorem sum_of_mem_nullIdeal_iff {S : BandTower.{u, v} Λ} {ι : Type*} (s : Finset ι)
    (x : ι → S.Limit) :
    (∑ k ∈ s, PointedFormalSum.of (x k)) ∈ Band.nullIdeal S.Limit ↔
      ∀ i : Λ, (∑ k ∈ s, PointedFormalSum.of (x k i)) ∈ Band.nullIdeal (S.obj i) := by
  simp only [Band.sum_of_mem_nullIdeal_iff, isNullFamily_iff]

@[simp, grind =] public lemma addInv_apply {S : BandTower.{u, v} Λ} (x : S.Limit) (i : Λ) :
    Band.addInv x i = Band.addInv (x i) := (S.proj i).map_addInv x

@[simp] public lemma eps_apply (S : BandTower.{u, v} Λ) (i : Λ) :
    Band.eps S.Limit i = Band.eps (S.obj i) := (S.proj i).map_eps

/-- Universal lift `C →ᵇ S.Limit` of a compatible family of morphisms `f : ∀ i, C →ᵇ S.obj i`. -/
public noncomputable def lift {C : Type w} [Band C] (f : ∀ i : Λ, C →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) : C →ᵇ S.Limit where
  toFun c := ⟨fun i ↦ f i c, fun {_ _} h ↦
    (BandHom.comp_apply (S.map h) (f _) c).symm.trans (DFunLike.congr_fun (hf h) c)⟩
  map_zero' := Limit.ext fun i ↦ map_zero (f i)
  map_one' := Limit.ext fun i ↦ map_one (f i)
  map_mul' a b := Limit.ext fun i ↦ map_mul (f i) a b
  map_nullSet' m hm i := by
    let g : C → S.Limit := fun c ↦ ⟨fun i ↦ f i c, fun {_ _} h ↦
      (BandHom.comp_apply (S.map h) (f _) c).symm.trans (DFunLike.congr_fun (hf h) c)⟩
    have hmap : (m.map g).map (S.projMonoidHom i) = m.map (f i) := by rw [Multiset.map_map]; rfl
    change (m.map g).map (S.projMonoidHom i) ∈ Band.nullSet
    rw [hmap]; exact (f i).map_nullSet hm

@[simp, grind =] public lemma lift_apply {C : Type w} [Band C] (f : ∀ i : Λ, C →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) (c : C) (i : Λ) :
    S.lift f hf c i = f i c := by rfl

@[simp] public lemma proj_comp_lift {C : Type w} [Band C] (f : ∀ i : Λ, C →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) (i : Λ) :
    (S.proj i).comp (S.lift f hf) = f i := by ext c; simp

/-- Two band morphisms into `S.Limit` are equal if all projections `(S.proj i).comp _` agree. -/
@[ext] public theorem hom_ext {S : BandTower.{u, v} Λ} {C : Type w} [Band C] {g₁ g₂ : C →ᵇ S.Limit}
    (h : ∀ i : Λ, (S.proj i).comp g₁ = (S.proj i).comp g₂) : g₁ = g₂ :=
  BandHom.ext fun c ↦ Limit.ext fun i ↦ by
    simpa [BandHom.comp_apply] using DFunLike.congr_fun (h i) c

/-- Universal property bijection between `C →ᵇ S.Limit` and compatible families `C →ᵇ S.obj i`. -/
public noncomputable def coneEquiv (C : Type w) [Band C] :
    (C →ᵇ S.Limit) ≃
      {f : ∀ i : Λ, C →ᵇ S.obj i // ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i} where
  toFun g := ⟨fun i ↦ (S.proj i).comp g, fun _ _ h ↦ by rw [← BandHom.comp_assoc, S.map_comp_proj]⟩
  invFun f := S.lift f.val f.property
  left_inv g := S.hom_ext fun i ↦ S.proj_comp_lift _ _ i
  right_inv f := Subtype.ext <| funext fun i ↦ S.proj_comp_lift _ _ i

@[simp, grind =] public lemma coneEquiv_apply_coe {C : Type w} [Band C] (g : C →ᵇ S.Limit)
    (i : Λ) : (S.coneEquiv C g).val i = (S.proj i).comp g := by rfl

@[simp, grind =] public lemma coneEquiv_symm_apply {C : Type w} [Band C]
    (f : {f : ∀ i : Λ, C →ᵇ S.obj i // ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i}) :
    (S.coneEquiv C).symm f = S.lift f.val f.property := by rfl

end Basic

/-! ### Section 2: Bridge Between `BandTower` and Categorical Limits in `BandCat` -/

section CategoricalBridge
variable {Λ : Type u} [Preorder Λ]

/-- Contravariant functor `Λᵒᵖ ⥤ BandCat.{v}` associated with `S : BandTower.{u, v} Λ`. -/
@[expose] public noncomputable def diagram (S : BandTower.{u, v} Λ) : Λᵒᵖ ⥤ BandCat.{v} :=
  { obj X := BandCat.of (S.obj X.unop), map f := BandCat.ofHom (S.map (leOfHom f.unop))
    map_id _ := by simp [S.map_refl], map_comp _ _ := by rw [← BandCat.ofHom_comp, S.map_comp] }

@[simp, grind =] public lemma diagram_map (S : BandTower.{u, v} Λ) {X Y : Λᵒᵖ} (f : X ⟶ Y) :
    S.diagram.map f = BandCat.ofHom (S.map (leOfHom f.unop)) := by rfl

private noncomputable def diagramProj (S : BandTower.{u, v} Λ) (X : Λᵒᵖ) :
    S.Limit →ᵇ S.diagram.obj X where
  toFun x := S.proj X.unop x; map_zero' := rfl; map_one' := rfl
  map_mul' _ _ := rfl; map_nullSet' _ hm := hm X.unop

private noncomputable def sectionsProjObj (S : BandTower.{u, v} Λ) (i : Λ) :
    BandCat.Sections S.diagram →ᵇ S.obj i where
  toFun y := BandCat.sectionsProj S.diagram (op i) y
  map_zero' := map_zero _; map_one' := map_one _; map_mul' := map_mul _
  map_nullSet' _ hm := (BandCat.sectionsProj S.diagram (op i)).map_nullSet hm

private lemma diagramProj_compat (S : BandTower.{u, v} Λ) {j k : Λᵒᵖ} (u : j ⟶ k) :
    (S.diagram.map u).hom.comp (diagramProj S j) = diagramProj S k :=
  BandHom.ext fun x ↦ by change S.map (leOfHom u.unop) (x j.unop) = x k.unop; exact x.property _

private lemma sectionsProjObj_compat (S : BandTower.{u, v} Λ) ⦃i j : Λ⦄ (h : i ≤ j) :
    (S.map h).comp (sectionsProjObj S j) = sectionsProjObj S i :=
  BandHom.ext fun y ↦ by
    change S.map h (BandCat.sectionsProj S.diagram (op j) y) = BandCat.sectionsProj _ (op i) y
    rw [BandCat.sectionsProj_apply, BandCat.sectionsProj_apply]; exact y.property (homOfLE h).op

/-- Canonical band equivalence `S.Limit ≃ᵇ BandCat.Sections S.diagram`. -/
public noncomputable def limitBandEquivSections (S : BandTower.{u, v} Λ) :
    S.Limit ≃ᵇ BandCat.Sections S.diagram :=
  BandEquiv.ofBandHom (BandCat.sectionsLift (diagramProj S) (diagramProj_compat S))
    (S.lift (sectionsProjObj S) (sectionsProjObj_compat S))
    (BandHom.ext fun x ↦ Limit.ext fun i ↦ by
      rw [BandHom.comp_apply, BandHom.id_apply, lift_apply]
      change BandCat.sectionsProj S.diagram (op i)
        (BandCat.sectionsLift (diagramProj S) (diagramProj_compat S) x) = x i
      rw [BandCat.sectionsProj_apply, BandCat.sectionsLift_apply]; rfl)
    (BandHom.ext fun y ↦ BandCat.Sections.ext fun X ↦ by
      rw [BandHom.comp_apply, BandHom.id_apply, BandCat.sectionsLift_apply]
      change (S.lift (sectionsProjObj S) (sectionsProjObj_compat S) y) X.unop = y X
      rw [lift_apply]; exact BandCat.sectionsProj_apply S.diagram (op X.unop) y)

@[simp, grind =] public lemma limitBandEquivSections_apply (S : BandTower.{u, v} Λ) (x : S.Limit)
    (X : Λᵒᵖ) : S.limitBandEquivSections x X = x X.unop := by
  rw [limitBandEquivSections, BandEquiv.ofBandHom_apply, BandCat.sectionsLift_apply]; rfl

@[simp, grind =] public lemma limitBandEquivSections_symm_apply (S : BandTower.{u, v} Λ)
    (y : BandCat.Sections S.diagram) (i : Λ) : S.limitBandEquivSections.symm y i = y (op i) := by
  rw [limitBandEquivSections, BandEquiv.ofBandHom_symm_apply, lift_apply]
  exact BandCat.sectionsProj_apply S.diagram (op i) y

/-- Canonical limit cone in `BandCat.{max u v}` for `S : BandTower.{u, max u v} Λ`. -/
@[expose] public noncomputable def cone (S : BandTower.{u, max u v} Λ) : Cone S.diagram where
  pt := BandCat.of S.Limit
  π := { app X := BandCat.ofHom (S.proj X.unop)
         naturality _ _ f := BandCat.hom_ext <| BandHom.ext fun x ↦ by
           change S.proj _ x = S.map (leOfHom f.unop) (S.proj _ x)
           rw [proj_apply, proj_apply]; exact (x.property (leOfHom f.unop)).symm }

@[simp, grind =] public lemma cone_π_app (S : BandTower.{u, max u v} Λ) (X : Λᵒᵖ) :
    S.cone.π.app X = BandCat.ofHom (S.proj X.unop) := by rfl

private noncomputable def coneAppProj {S : BandTower.{u, max u v} Λ} (s : Cone S.diagram)
    (i : Λ) : s.pt →ᵇ S.obj i where
  toFun x := (s.π.app (op i)).hom x; map_zero' := map_zero _; map_one' := map_one _
  map_mul' := map_mul _; map_nullSet' _ hm := (s.π.app (op i)).hom.map_nullSet hm

/-- Universal cone-lift morphism `s.pt ⟶ S.cone.pt` for `S : BandTower.{u, max u v} Λ`. -/
public noncomputable def coneLift (S : BandTower.{u, max u v} Λ) (s : Cone S.diagram) :
    s.pt ⟶ S.cone.pt :=
  BandCat.ofHom <| S.lift (coneAppProj s) fun {_ _} h ↦ BandHom.ext fun x ↦ by
    have hw := ConcreteCategory.congr_hom (s.w (homOfLE h).op) x
    change S.map h ((s.π.app _).hom x) = (s.π.app _).hom x at hw; exact hw

/-- `S.cone` is a limit cone for `S.diagram` in `BandCat.{max u v}` (including `BandCat.{u}`). -/
public noncomputable def coneIsLimit (S : BandTower.{u, max u v} Λ) : IsLimit S.cone :=
  { lift := S.coneLift
    fac s X := BandCat.hom_ext <| BandHom.ext fun x ↦ by
      change (S.proj X.unop) ((S.coneLift s).hom x) = (s.π.app X).hom x; rfl
    uniq s m hm := BandCat.hom_ext <| BandHom.ext fun x ↦ Limit.ext fun i ↦ by
      let y : S.Limit := m.hom x
      have h := DFunLike.congr_fun (congrArg BandCat.Hom.hom (hm (op i))) x
      change (S.proj i) y = (s.π.app (op i)).hom x at h; rw [proj_apply] at h; exact h }

end CategoricalBridge

/-! ### Section 3: Functoriality, Null Reflection, and Reindexing of Inverse Limits -/

section Functoriality
variable {Λ : Type u} [Preorder Λ] {S₁ : BandTower.{u, v₁} Λ} {S₂ : BandTower.{u, v₂} Λ}

/-- Induced morphism `S₁.Limit →ᵇ S₂.Limit` from compatible `φ : ∀ i, S₁.obj i →ᵇ S₂.obj i`. -/
public noncomputable def mapLimit (φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i)
    (hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h)) :
    S₁.Limit →ᵇ S₂.Limit :=
  S₂.lift (fun i ↦ (φ i).comp (S₁.proj i)) fun _ _ h ↦ by
    rw [← BandHom.comp_assoc, hφ h, BandHom.comp_assoc, S₁.map_comp_proj]

@[simp, grind =] public lemma mapLimit_apply (φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i)
    (hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h))
    (x : S₁.Limit) (i : Λ) : mapLimit φ hφ x i = φ i (x i) := by rfl

@[simp] public lemma proj_comp_mapLimit (φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i)
    (hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h)) (i : Λ) :
    (S₂.proj i).comp (mapLimit φ hφ) = (φ i).comp (S₁.proj i) := by ext x; simp

/-- If every component `φ i` is injective, then `BandTower.mapLimit φ hφ` is injective. -/
public theorem mapLimit_injective {φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i}
    {hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h)}
    (hinj : ∀ i : Λ, Function.Injective (φ i)) : Function.Injective (mapLimit φ hφ) :=
  fun _ _ hxy ↦ Limit.ext fun i ↦ hinj i (congrArg (fun z : S₂.Limit ↦ z i) hxy)

/-- If every component `φ i` reflects null relations, then `mapLimit φ hφ` reflects null. -/
public theorem mapLimit_reflectsNull {φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i}
    {hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h)}
    (hrefl : ∀ i : Λ, (φ i).ReflectsNull) : (mapLimit φ hφ).ReflectsNull := by
  rw [BandHom.reflectsNull_def]; intro m hm; rw [mem_nullSet_iff] at hm ⊢; intro i
  refine (BandHom.reflectsNull_def (φ i)).mp (hrefl i) ?_
  have hmap : (m.map (mapLimit φ hφ)).map (S₂.proj i) = (m.map (S₁.proj i)).map (φ i) := by
    rw [Multiset.map_map, Multiset.map_map]; rfl
  exact hmap ▸ hm i

/-- If every `φ i` is injective and reflects null relations, so does `mapLimit φ hφ`. -/
public theorem mapLimit_injective_and_reflectsNull {φ : ∀ i : Λ, S₁.obj i →ᵇ S₂.obj i}
    {hφ : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S₂.map h).comp (φ j) = (φ i).comp (S₁.map h)}
    (hinj : ∀ i : Λ, Function.Injective (φ i)) (hrefl : ∀ i : Λ, (φ i).ReflectsNull) :
    Function.Injective (mapLimit φ hφ) ∧ (mapLimit φ hφ).ReflectsNull :=
  ⟨mapLimit_injective hinj, mapLimit_reflectsNull hrefl⟩

/-- Induced equivalence `S₁.Limit ≃ᵇ S₂.Limit` from compatible `e : ∀ i, S₁.obj i ≃ᵇ S₂.obj i`. -/
public noncomputable def equivLimit (e : ∀ i : Λ, S₁.obj i ≃ᵇ S₂.obj i)
    (he : ∀ ⦃i j : Λ⦄ (h : i ≤ j) (x : S₁.obj j), S₂.map h (e j x) = e i (S₁.map h x)) :
    S₁.Limit ≃ᵇ S₂.Limit :=
  BandEquiv.ofBandHom (mapLimit (fun i ↦ (e i).toBandHom) fun _ _ h ↦ BandHom.ext (he h))
    (mapLimit (fun i ↦ (e i).symm.toBandHom) fun i j h ↦ BandHom.ext fun y ↦
      (e i).injective <| by simpa using (he h ((e j).symm y)).symm)
    (by ext x i; simp) (by ext y i; simp)

@[simp, grind =] public lemma equivLimit_apply (e : ∀ i : Λ, S₁.obj i ≃ᵇ S₂.obj i)
    (he : ∀ ⦃i j : Λ⦄ (h : i ≤ j) (x : S₁.obj j), S₂.map h (e j x) = e i (S₁.map h x))
    (x : S₁.Limit) (i : Λ) : equivLimit e he x i = e i (x i) := by simp [equivLimit]

@[simp, grind =] public lemma equivLimit_symm_apply (e : ∀ i : Λ, S₁.obj i ≃ᵇ S₂.obj i)
    (he : ∀ ⦃i j : Λ⦄ (h : i ≤ j) (x : S₁.obj j), S₂.map h (e j x) = e i (S₁.map h x))
    (y : S₂.Limit) (i : Λ) : (equivLimit e he).symm y i = (e i).symm (y i) := by simp [equivLimit]

end Functoriality

section Reindexing
variable {Λ : Type u} {Λ' : Type u'} [Preorder Λ] [Preorder Λ'] (S : BandTower.{u, v} Λ)

/-- Pull back a `BandTower` along any monotone map `g : Λ' →o Λ`. -/
@[expose] public noncomputable def reindexOrderHom (g : Λ' →o Λ) : BandTower.{u', v} Λ' where
  obj k := S.obj (g k)
  instBand k := S.instBand (g k)
  map {_ _} h := S.map (g.monotone h)
  map_refl k h := S.map_refl (g k) (g.monotone h)
  map_comp {_ _ _} h₁ h₂ := S.map_comp (g.monotone h₁) (g.monotone h₂)

@[simp] public lemma reindexOrderHom_obj (g : Λ' →o Λ) (k : Λ') :
    (S.reindexOrderHom g).obj k = S.obj (g k) := by rfl

@[simp, grind =] public lemma reindexOrderHom_map (g : Λ' →o Λ) {k₁ k₂ : Λ'} (h : k₁ ≤ k₂) :
    (S.reindexOrderHom g).map h = S.map (g.monotone h) := by rfl

public instance instIsIdyllReindexOrderHomObj [∀ i, Band.IsIdyll (S.obj i)] (g : Λ' →o Λ)
    (k : Λ') : Band.IsIdyll ((S.reindexOrderHom g).obj k) :=
  inferInstanceAs (Band.IsIdyll (S.obj (g k)))

/-- Canonical restriction morphism `S.Limit →ᵇ (S.reindexOrderHom g).Limit` along `g : Λ' →o Λ`.
-/
public noncomputable def reindexOrderHomProj (g : Λ' →o Λ) :
    S.Limit →ᵇ (S.reindexOrderHom g).Limit :=
  (S.reindexOrderHom g).lift (fun k ↦ S.proj (g k)) fun _ _ h ↦ S.map_comp_proj (g.monotone h)

@[simp, grind =] public lemma reindexOrderHomProj_apply (g : Λ' →o Λ) (x : S.Limit) (k : Λ') :
    S.reindexOrderHomProj g x k = x (g k) := by rfl

/-- Cofinality equivalence `(S.reindexOrderHom g).Limit ≃ᵇ S.Limit` along a cofinal monotone map
`g : Λ' →o Λ` from a directed preorder `Λ'`. -/
public noncomputable def reindexCofinalEquiv [IsDirected Λ' (· ≤ ·)] (g : Λ' →o Λ)
    (hcof : ∀ i : Λ, ∃ k : Λ', i ≤ g k) : (S.reindexOrderHom g).Limit ≃ᵇ S.Limit :=
  let liftCof : (S.reindexOrderHom g).Limit →ᵇ S.Limit :=
    S.lift (fun i ↦ (S.map (hcof i).choose_spec).comp ((S.reindexOrderHom g).proj (hcof i).choose))
      fun i j hij ↦ BandHom.ext fun x ↦ by
        obtain ⟨m, him, hjm⟩ := exists_ge_ge (hcof i).choose (hcof j).choose
        let xm : S.obj (g m) := x m
        have hx1 : S.map (g.monotone hjm) xm = x _ := x.property hjm
        have hx2 : S.map (g.monotone him) xm = x _ := x.property him
        change S.map hij (S.map _ (x _)) = S.map _ (x _)
        rw [← hx1, ← hx2, S.map_comp_apply, S.map_comp_apply, S.map_comp_apply]
  BandEquiv.ofBandHom liftCof (S.reindexOrderHomProj g)
    (BandHom.ext fun x ↦ Limit.ext fun k ↦ by
      obtain ⟨m, hkm, hcm⟩ := exists_ge_ge k (hcof (g k)).choose
      let xm : S.obj (g m) := x m
      have h1 : S.map (g.monotone hcm) xm = x _ := x.property hcm
      have h2 : S.map (g.monotone hkm) xm = x k := x.property hkm
      change S.map (hcof (g k)).choose_spec (x _) = x k; rw [← h1, ← h2, S.map_comp_apply])
    (BandHom.ext fun y ↦ Limit.ext fun i ↦ Limit.map_eq y (hcof i).choose_spec)

@[simp, grind =] public lemma reindexCofinalEquiv_symm_apply [IsDirected Λ' (· ≤ ·)]
    (g : Λ' →o Λ) (hcof : ∀ i : Λ, ∃ k : Λ', i ≤ g k) (y : S.Limit) (k : Λ') :
    (S.reindexCofinalEquiv g hcof).symm y k = y (g k) := by simp [reindexCofinalEquiv]; rfl

@[simp, grind =] public lemma reindexCofinalEquiv_apply_at [IsDirected Λ' (· ≤ ·)]
    (g : Λ' →o Λ) (hcof : ∀ i : Λ, ∃ k : Λ', i ≤ g k) (x : (S.reindexOrderHom g).Limit)
    (k : Λ') : S.reindexCofinalEquiv g hcof x (g k) = x k :=
  congrArg (fun z : (S.reindexOrderHom g).Limit ↦ z k)
    ((S.reindexCofinalEquiv g hcof).symm_apply_apply x)

/-- Reindex a `BandTower` along an order isomorphism `e : Λ' ≃o Λ`. -/
@[expose] public noncomputable def reindexOrderIso (e : Λ' ≃o Λ) : BandTower.{u', v} Λ' :=
  S.reindexOrderHom ⟨e, e.monotone⟩

@[simp] public lemma reindexOrderIso_obj (e : Λ' ≃o Λ) (k : Λ') :
    (S.reindexOrderIso e).obj k = S.obj (e k) := by rfl

@[simp, grind =] public lemma reindexOrderIso_map (e : Λ' ≃o Λ) {k₁ k₂ : Λ'} (h : k₁ ≤ k₂) :
    (S.reindexOrderIso e).map h = S.map (e.monotone h) := by rfl

public instance instIsIdyllReindexOrderIsoObj [∀ i, Band.IsIdyll (S.obj i)] (e : Λ' ≃o Λ)
    (k : Λ') : Band.IsIdyll ((S.reindexOrderIso e).obj k) :=
  inferInstanceAs (Band.IsIdyll (S.obj (e k)))

/-- Canonical band equivalence `(S.reindexOrderIso e).Limit ≃ᵇ S.Limit` along `e : Λ' ≃o Λ`. -/
public noncomputable def reindexOrderIsoLimitEquiv (e : Λ' ≃o Λ) :
    (S.reindexOrderIso e).Limit ≃ᵇ S.Limit :=
  let fwd : (S.reindexOrderIso e).Limit →ᵇ S.Limit :=
    S.lift (fun i ↦ (S.map (le_of_eq (e.apply_symm_apply i).symm)).comp
        ((S.reindexOrderIso e).proj (e.symm i)))
      fun i j hij ↦ BandHom.ext fun x ↦ by
        let xj : S.obj (e (e.symm j)) := x (e.symm j)
        have hx : S.map (e.monotone (e.symm.monotone hij)) xj = x (e.symm i) :=
          x.property (e.symm.monotone hij)
        change S.map hij (S.map _ xj) = S.map _ (x (e.symm i))
        rw [← hx, S.map_comp_apply, S.map_comp_apply]
  let bwd : S.Limit →ᵇ (S.reindexOrderIso e).Limit :=
    (S.reindexOrderIso e).lift (fun k ↦ S.proj (e k)) fun _ _ h ↦ S.map_comp_proj (e.monotone h)
  BandEquiv.ofBandHom fwd bwd
    (BandHom.ext fun x ↦ Limit.ext fun k ↦ x.property (le_of_eq (e.symm_apply_apply k).symm))
    (BandHom.ext fun y ↦ Limit.ext fun i ↦ y.property (le_of_eq (e.apply_symm_apply i).symm))

public lemma reindexOrderIsoLimitEquiv_apply (e : Λ' ≃o Λ) (x : (S.reindexOrderIso e).Limit)
    (i : Λ) : S.reindexOrderIsoLimitEquiv e x i =
      S.map (le_of_eq (e.apply_symm_apply i).symm) (x (e.symm i)) := by rfl

@[simp, grind =] public lemma reindexOrderIsoLimitEquiv_apply_orderIso (e : Λ' ≃o Λ)
    (x : (S.reindexOrderIso e).Limit) (k : Λ') :
    S.reindexOrderIsoLimitEquiv e x (e k) = x k := by
  rw [reindexOrderIsoLimitEquiv_apply]; exact x.property (le_of_eq (e.symm_apply_apply k).symm)

@[simp, grind =] public lemma reindexOrderIsoLimitEquiv_symm_apply (e : Λ' ≃o Λ) (y : S.Limit)
    (k : Λ') : (S.reindexOrderIsoLimitEquiv e).symm y k = y (e k) := by rfl

end Reindexing

/-- Canonical order isomorphism `{n : ℕ // 1 ≤ n} ≃o ℕ` (`n ↦ n - 1`, `m ↦ ⟨m + 1, ...⟩`). -/
public def natPnatOrderIso : {n : ℕ // 1 ≤ n} ≃o ℕ where
  toFun n := n.val - 1
  invFun m := ⟨m + 1, Nat.le_add_left 1 m⟩
  left_inv := fun ⟨_, hn⟩ ↦ Subtype.ext (Nat.sub_add_cancel hn)
  right_inv m := Nat.add_sub_cancel m 1
  map_rel_iff' {a b} := ⟨fun h ↦ by
    change a.val ≤ b.val; rw [← Nat.sub_add_cancel a.property, ← Nat.sub_add_cancel b.property]
    exact Nat.add_le_add_right h 1, fun h ↦ Nat.sub_le_sub_right h 1⟩

@[simp, grind =] public lemma natPnatOrderIso_apply (n : {n : ℕ // 1 ≤ n}) :
    natPnatOrderIso n = n.val - 1 := by rfl

@[simp, grind =] public lemma natPnatOrderIso_symm_apply (m : ℕ) :
    natPnatOrderIso.symm m = ⟨m + 1, Nat.le_add_left 1 m⟩ := by rfl

/-! ### Section 4: Unit Groups of Inverse Limits and Directed Idyll Decomposition -/

section UnitLimit
variable {Λ : Type u} [Preorder Λ] (S : BandTower.{u, v} Λ)

/-- Inverse limit $\varprojlim_{i \in \Lambda} S_i^\times$ of the levelwise unit groups of `S`. -/
@[expose] public def UnitLimit : Type (max u v) :=
  {u : ∀ i : Λ, (S.obj i)ˣ // ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).unitsMap (u j) = u i}

public instance instCoeFunUnitLimit : CoeFun S.UnitLimit (fun _ ↦ ∀ i : Λ, (S.obj i)ˣ) :=
  ⟨Subtype.val⟩

@[ext] public theorem UnitLimit.ext {S : BandTower.{u, v} Λ} {u₁ u₂ : S.UnitLimit}
    (h : ∀ i : Λ, u₁ i = u₂ i) : u₁ = u₂ := Subtype.ext (funext h)

@[simp, grind =] public lemma UnitLimit.map_eq {S : BandTower.{u, v} Λ} (u : S.UnitLimit)
    {i j : Λ} (h : i ≤ j) : (S.map h).unitsMap (u j) = u i := u.property h

public instance instOneUnitLimit : One S.UnitLimit := ⟨⟨1, fun _ _ _ ↦ map_one _⟩⟩

public instance instMulUnitLimit : Mul S.UnitLimit :=
  ⟨fun u₁ u₂ ↦ ⟨u₁.val * u₂.val, fun _ _ h ↦ by
    rw [Pi.mul_apply, Pi.mul_apply, map_mul, u₁.property h, u₂.property h]⟩⟩

public instance instInvUnitLimit : Inv S.UnitLimit :=
  ⟨fun u ↦ ⟨u.val⁻¹, fun _ _ h ↦ by rw [Pi.inv_apply, Pi.inv_apply, map_inv, u.property h]⟩⟩

public instance instDivUnitLimit : Div S.UnitLimit :=
  ⟨fun u₁ u₂ ↦ ⟨u₁.val / u₂.val, fun _ _ h ↦ by
    rw [Pi.div_apply, Pi.div_apply, map_div, u₁.property h, u₂.property h]⟩⟩

public instance instPowNatUnitLimit : Pow S.UnitLimit ℕ :=
  ⟨fun u n ↦ ⟨u.val ^ n, fun _ _ h ↦ by rw [Pi.pow_apply, Pi.pow_apply, map_pow, u.property h]⟩⟩

public instance instPowIntUnitLimit : Pow S.UnitLimit ℤ :=
  ⟨fun u z ↦ ⟨u.val ^ z, fun _ _ h ↦ by
    change (S.map h).unitsMap (u _ ^ z) = u _ ^ z; rw [map_zpow, u.property h]⟩⟩

/-- Abelian group structure (`CommGroup`, hence `Group`) on `S.UnitLimit`. -/
public noncomputable instance instCommGroupUnitLimit : CommGroup S.UnitLimit :=
  (Subtype.coe_injective : Function.Injective (Subtype.val : S.UnitLimit → ∀ i : Λ, (S.obj i)ˣ))
    |>.commGroup Subtype.val rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

@[simp] public lemma UnitLimit.one_apply (S : BandTower.{u, v} Λ) (i : Λ) :
    (1 : S.UnitLimit) i = 1 := rfl

@[simp, grind =] public lemma UnitLimit.mul_apply {S : BandTower.{u, v} Λ} (u₁ u₂ : S.UnitLimit)
    (i : Λ) : (u₁ * u₂) i = u₁ i * u₂ i := rfl

@[simp, grind =] public lemma UnitLimit.inv_apply {S : BandTower.{u, v} Λ} (u : S.UnitLimit)
    (i : Λ) : u⁻¹ i = (u i)⁻¹ := rfl

@[simp, grind =] public lemma UnitLimit.div_apply {S : BandTower.{u, v} Λ} (u₁ u₂ : S.UnitLimit)
    (i : Λ) : (u₁ / u₂) i = u₁ i / u₂ i := rfl

/-- Canonical multiplicative isomorphism `(S.Limit)ˣ ≃* S.UnitLimit`. -/
public noncomputable def unitsEquiv : (S.Limit)ˣ ≃* S.UnitLimit where
  toFun u := ⟨fun i ↦ (S.proj i).unitsMap u, fun _ _ h ↦ by
    rw [BandHom.unitsMap_comp_apply, S.map_comp_proj]⟩
  invFun u :=
    { val := ⟨fun i ↦ (u i : S.obj i), fun _ _ h ↦ congrArg Units.val (u.property h)⟩
      inv := ⟨fun i ↦ ((u i)⁻¹ : (S.obj i)ˣ), fun _ _ h ↦
        congrArg Units.val ((map_inv (S.map h).unitsMap (u _)).trans (congrArg Inv.inv
            (u.property h)))⟩
      val_inv := Limit.ext fun i ↦ (u i).val_inv, inv_val := Limit.ext fun i ↦ (u i).inv_val }
  left_inv _ := Units.ext <| Limit.ext fun _ ↦ rfl
  right_inv _ := UnitLimit.ext fun _ ↦ Units.ext rfl
  map_mul' _ _ := UnitLimit.ext fun _ ↦ Units.ext rfl

@[simp, grind =] public lemma unitsEquiv_apply (u : (S.Limit)ˣ) (i : Λ) :
    S.unitsEquiv u i = (S.proj i).unitsMap u := by rfl

@[grind =] public lemma val_unitsEquiv_apply (u : (S.Limit)ˣ) (i : Λ) :
    ((S.unitsEquiv u i : (S.obj i)ˣ) : S.obj i) = (u : S.Limit) i := by rfl

@[simp, grind =] public lemma val_unitsEquiv_symm_apply (u : S.UnitLimit) (i : Λ) :
    ((S.unitsEquiv.symm u : (S.Limit)ˣ) : S.Limit) i = (u i : S.obj i) := by rfl

/-- An element `x : S.Limit` is a unit iff every coordinate `x i` is a unit in `S.obj i`. -/
public theorem Limit.isUnit_iff {S : BandTower.{u, v} Λ} {x : S.Limit} :
    IsUnit x ↔ ∀ i : Λ, IsUnit (x i) := by
  refine ⟨fun hx i ↦ hx.map (S.proj i), fun h ↦ ?_⟩
  let u : S.UnitLimit := ⟨fun i ↦ (h i).unit, fun _ _ hij ↦ Units.ext <| by simp⟩
  exact ⟨S.unitsEquiv.symm u, Limit.ext fun i ↦ by rw [val_unitsEquiv_symm_apply, (h i).unit_spec]⟩

/-- Group homomorphism `Bˣ →* S.UnitLimit` induced by a compatible cone `f : ∀ i, B →ᵇ S.obj i`. -/
public noncomputable def liftUnits {B : Type w} [Band B] (f : ∀ i : Λ, B →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) : Bˣ →* S.UnitLimit :=
  { toFun u := ⟨fun i ↦ (f i).unitsMap u, fun _ _ h ↦ by rw [BandHom.unitsMap_comp_apply, hf h]⟩
    map_one' := UnitLimit.ext fun i ↦ map_one (f i).unitsMap
    map_mul' u₁ u₂ := UnitLimit.ext fun i ↦ map_mul (f i).unitsMap u₁ u₂ }

public lemma liftUnits_def {B : Type w} [Band B] (f : ∀ i : Λ, B →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) :
    S.liftUnits f hf = S.unitsEquiv.toMonoidHom.comp (S.lift f hf).unitsMap :=
  MonoidHom.ext fun _ ↦ UnitLimit.ext fun _ ↦ Units.ext rfl

@[simp, grind =] public lemma liftUnits_apply {B : Type w} [Band B] (f : ∀ i : Λ, B →ᵇ S.obj i)
    (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) (u : Bˣ) (i : Λ) :
    S.liftUnits f hf u i = (f i).unitsMap u := by rfl

end UnitLimit

section DirectedIdyll
variable {Λ : Type u} [Preorder Λ] (S : BandTower.{u, v} Λ) [∀ i, Band.IsIdyll (S.obj i)]

/-- For a nonempty tower of idylls, `S.Limit` is nontrivial (`0 ≠ 1`). -/
public theorem nontrivial_limit [Nonempty Λ] : Nontrivial S.Limit :=
  let ⟨i₀⟩ := ‹Nonempty Λ›
  have : Nontrivial (S.obj i₀) := Band.IsIdyll.nontrivial (S.obj i₀)
  ⟨⟨0, 1, fun h01 ↦ zero_ne_one (α := S.obj i₀) (congrArg (fun z : S.Limit ↦ z i₀) h01)⟩⟩

/-- In a directed tower of idylls, any `x : S.Limit` is `0` or nonzero at every coordinate. -/
public theorem eq_zero_or_forall_ne_zero [IsDirected Λ (· ≤ ·)] (x : S.Limit) :
    x = 0 ∨ ∀ i : Λ, x i ≠ 0 := by
  by_cases h0 : ∃ i₀ : Λ, x i₀ = 0
  · obtain ⟨i₀, hi₀⟩ := h0; refine Or.inl (Limit.ext fun j ↦ ?_)
    obtain ⟨k, hik, hjk⟩ := exists_ge_ge i₀ j
    have : Nontrivial (S.obj i₀) := Band.IsIdyll.nontrivial (S.obj i₀)
    have hxk : x k = 0 := (BandHom.map_eq_zero_iff (S.map hik)).mp ((x.property hik).trans hi₀)
    simpa [hxk] using (x.property hjk).symm
  · push Not at h0; exact Or.inr h0

/-- The inverse limit `S.Limit` of a tower of idylls over a nonempty directed preorder is an
idyll. -/
public instance instIsIdyllLimit [IsDirected Λ (· ≤ ·)] [Nonempty Λ] : Band.IsIdyll S.Limit :=
  (Band.isIdyll_iff S.Limit).mpr ⟨S.nontrivial_limit, fun x hx ↦
    Limit.isUnit_iff.mpr fun i ↦
      Band.IsIdyll.isUnit_of_ne_zero (x i) ((S.eq_zero_or_forall_ne_zero x).resolve_left hx i)⟩

end DirectedIdyll

end BandTower

namespace Band.IsIdyll

/-- Direct isomorphism `WithZero Bˣ ≃* B` for any idyll `B`, avoiding `GroupWithZero` diamonds. -/
public noncomputable def withZeroUnitsEquiv (B : Type w) [Band B] [Band.IsIdyll B] :
    WithZero Bˣ ≃* B where
  toFun := WithZero.recZeroCoe 0 Units.val
  invFun a := @dite _ (a = 0) (Classical.propDecidable _)
    (fun _ ↦ 0) (fun ha ↦ WithZero.coe (Band.IsIdyll.isUnit_of_ne_zero a ha).unit)
  left_inv x := by
    induction x using WithZero.recZeroCoe with
    | zero => simp
    | coe u =>
      change @dite _ ((u : B) = 0) (Classical.propDecidable _) (fun _ ↦ (0 : WithZero Bˣ))
        (fun ha ↦ WithZero.coe (Band.IsIdyll.isUnit_of_ne_zero (u : B) ha).unit) =
        WithZero.coe u
      rw [dite_eq_right_of_eq_false (eq_false u.ne_zero)]
      exact congrArg WithZero.coe (Units.ext (IsUnit.unit_spec _))
  right_inv a := by
    classical
    change WithZero.recZeroCoe 0 Units.val
      (@dite _ (a = 0) (Classical.propDecidable _) (fun _ ↦ (0 : WithZero Bˣ))
        (fun ha ↦ WithZero.coe (Band.IsIdyll.isUnit_of_ne_zero a ha).unit)) = a
    by_cases ha : a = 0
    · subst ha; rw [dite_eq_left_of_eq_true (eq_true rfl)]; rfl
    · rw [dite_eq_right_of_eq_false (eq_false ha), WithZero.recZeroCoe_coe, IsUnit.unit_spec]
  map_mul' x y := by
    induction x using WithZero.recZeroCoe <;> induction y using WithZero.recZeroCoe <;>
      simp [← WithZero.coe_mul]

@[simp] public lemma withZeroUnitsEquiv_zero (B : Type w) [Band B] [Band.IsIdyll B] :
    withZeroUnitsEquiv B 0 = 0 := by rfl

@[simp, grind =] public lemma withZeroUnitsEquiv_coe (B : Type w) [Band B] [Band.IsIdyll B]
    (u : Bˣ) : withZeroUnitsEquiv B (WithZero.coe u) = (u : B) := by rfl

@[simp] public lemma withZeroUnitsEquiv_symm_zero (B : Type w) [Band B] [Band.IsIdyll B] :
    (withZeroUnitsEquiv B).symm 0 = 0 := (withZeroUnitsEquiv B).symm_apply_eq.mpr rfl

@[simp] public lemma withZeroUnitsEquiv_symm_of_ne_zero {B : Type w} [Band B] [Band.IsIdyll B]
    {a : B} (ha : a ≠ 0) :
    (withZeroUnitsEquiv B).symm a = WithZero.coe (Band.IsIdyll.isUnit_of_ne_zero a ha).unit :=
  (withZeroUnitsEquiv B).symm_apply_eq.mpr (Band.IsIdyll.isUnit_of_ne_zero a ha).unit_spec.symm

end Band.IsIdyll

namespace BandTower

section DirectedIdyllEquiv
variable {Λ : Type u} [Preorder Λ] (S : BandTower.{u, v} Λ)
  [IsDirected Λ (· ≤ ·)] [Nonempty Λ] [∀ i, Band.IsIdyll (S.obj i)]

/-- Pointed commutative monoid isomorphism `S.Limit ≃* WithZero S.UnitLimit`. -/
public noncomputable def idyllLimitMulEquivWithZero : S.Limit ≃* WithZero S.UnitLimit :=
  (Band.IsIdyll.withZeroUnitsEquiv S.Limit).symm.trans (MulEquiv.withZero S.unitsEquiv)

@[simp] public lemma idyllLimitMulEquivWithZero_zero :
    S.idyllLimitMulEquivWithZero 0 = 0 := by simp [idyllLimitMulEquivWithZero]

@[simp, grind =] public lemma idyllLimitMulEquivWithZero_of_ne_zero {x : S.Limit} (hx : x ≠ 0) :
    S.idyllLimitMulEquivWithZero x =
      WithZero.coe (S.unitsEquiv (Band.IsIdyll.isUnit_of_ne_zero x hx).unit) := by
  simp [idyllLimitMulEquivWithZero, hx]

@[simp, grind =] public lemma idyllLimitMulEquivWithZero_symm_coe (u : S.UnitLimit) :
    S.idyllLimitMulEquivWithZero.symm (WithZero.coe u) =
      ((S.unitsEquiv.symm u : (S.Limit)ˣ) : S.Limit) := by simp [idyllLimitMulEquivWithZero]

/-- For an idyll `B` and cone `f : ∀ i, B →ᵇ S.obj i`, `S.lift f hf` is bijective iff
`S.liftUnits f hf` is bijective. -/
public theorem bijective_lift_iff_bijective_liftUnits {B : Type w} [Band B] [Band.IsIdyll B]
    (f : ∀ i : Λ, B →ᵇ S.obj i) (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) :
    Function.Bijective (S.lift f hf) ↔ Function.Bijective (S.liftUnits f hf) := by
  let eB := Band.IsIdyll.withZeroUnitsEquiv B
  let eL := S.idyllLimitMulEquivWithZero
  have hcomp : (eL ∘ ⇑(S.lift f hf) ∘ eB) = ⇑(WithZero.map' (S.liftUnits f hf)) := by
    funext z; induction z using WithZero.recZeroCoe with
    | zero => simp [eB, eL]
    | coe u =>
      have hlu : S.lift f hf (u : B) = (((S.lift f hf).unitsMap u : (S.Limit)ˣ) : S.Limit) := rfl
      have hne : S.lift f hf (u : B) ≠ 0 := hlu ▸ Units.ne_zero _
      have hmk : (Band.IsIdyll.isUnit_of_ne_zero (S.lift f hf (u : B)) hne).unit =
          (S.lift f hf).unitsMap u := Units.ext hlu.symm
      simp only [Function.comp_apply, eB, Band.IsIdyll.withZeroUnitsEquiv_coe, eL,
        idyllLimitMulEquivWithZero_of_ne_zero S hne, hmk, WithZero.map'_coe, liftUnits_def,
        MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom]
  have hbij : Function.Bijective (eL ∘ ⇑(S.lift f hf) ∘ eB) ↔ Function.Bijective (S.lift f hf) :=
    ⟨fun h ↦ by
      have h1 := eL.symm.bijective.comp (h.comp eB.symm.bijective)
      rwa [show (eL.symm ∘ (eL ∘ ⇑(S.lift f hf) ∘ eB) ∘ eB.symm) = ⇑(S.lift f hf) by
        funext b; simp] at h1, fun h ↦ eL.bijective.comp (h.comp eB.bijective)⟩
  rw [← hbij, hcomp]
  exact ⟨fun h ↦ ⟨WithZero.map'_injective_iff.mp h.1, WithZero.map'_surjective_iff.mp h.2⟩,
    fun h ↦ ⟨WithZero.map'_injective_iff.mpr h.1, WithZero.map'_surjective_iff.mpr h.2⟩⟩

/-- Unbundled form of `BandTower.bijective_lift_iff_bijective_liftUnits`. -/
public theorem bijective_lift_iff {B : Type w} [Band B] [Band.IsIdyll B]
    (f : ∀ i : Λ, B →ᵇ S.obj i) (hf : ∀ ⦃i j : Λ⦄ (h : i ≤ j), (S.map h).comp (f j) = f i) :
    Function.Bijective (S.lift f hf) ↔ Function.Bijective (fun u : Bˣ ↦
      (⟨fun i ↦ (f i).unitsMap u, fun _ _ h ↦ by rw [BandHom.unitsMap_comp_apply, hf h]⟩ :
        S.UnitLimit)) :=
  S.bijective_lift_iff_bijective_liftUnits f hf

end DirectedIdyllEquiv

/-! ### Section 5: Non-Vacuity and Hypothesis-Sharpness Witnesses -/

section Witnesses

/-- Constant `BandTower` of a fixed band `B` over any preordered index set `Λ`. -/
@[expose] public def const (Λ : Type u) [Preorder Λ] (B : Type v) [Band B] : BandTower.{u, v} Λ :=
  { obj _ := B, map {_ _} _ := BandHom.id B, map_refl _ _ := rfl, map_comp {_ _ _} _ _ := rfl }

public instance instIsIdyllConstObj (Λ : Type u) [Preorder Λ] (B : Type v) [Band B]
    [Band.IsIdyll B] (i : Λ) : Band.IsIdyll ((const Λ B).obj i) := ‹Band.IsIdyll B›

@[simp] public lemma const_obj (Λ : Type u) [Preorder Λ] (B : Type v) [Band B] (i : Λ) :
    (const Λ B).obj i = B := rfl

@[simp] public lemma const_map (Λ : Type u) [Preorder Λ] (B : Type v) [Band B] {i j : Λ}
    (h : i ≤ j) : (const Λ B).map h = BandHom.id B := rfl

/-- Non-vacuity witness: the inverse limit of the constant `ℕ`-indexed tower of `KrasnerBand`
is a nontrivial idyll isomorphic to `KrasnerBand` (and reindexes along `natPnatOrderIso`). -/
public theorem exists_directed_idyll_tower_equiv :
    let S := const ℕ KrasnerBand
    Nonempty (Band.IsIdyll S.Limit) ∧
      Nonempty (Band.IsIdyll (S.reindexOrderIso natPnatOrderIso).Limit) ∧
      Nonempty (S.Limit ≃ᵇ KrasnerBand) ∧
      Nonempty ((S.reindexOrderIso natPnatOrderIso).Limit ≃ᵇ KrasnerBand) := by
  let S := const ℕ KrasnerBand
  let diag : KrasnerBand →ᵇ S.Limit := S.lift (fun _ ↦ .id KrasnerBand) fun _ _ _ ↦ rfl
  let proj0 : S.Limit →ᵇ KrasnerBand :=
    { toFun x := x 0, map_zero' := rfl, map_one' := rfl, map_mul' _ _ := rfl,
      map_nullSet' _ hm := hm 0 }
  let e : S.Limit ≃ᵇ KrasnerBand := BandEquiv.ofBandHom proj0 diag
    (BandHom.ext fun x ↦ Limit.ext fun n ↦ (x.property (Nat.zero_le n)).symm)
        (BandHom.ext fun _ ↦ rfl)
  have : Nonempty {n : ℕ // 1 ≤ n} := ⟨⟨1, le_rfl⟩⟩
  exact ⟨⟨inferInstance⟩, ⟨inferInstance⟩, ⟨e⟩,
    ⟨(S.reindexOrderIsoLimitEquiv natPnatOrderIso).trans e⟩⟩

/-- Sharpness of `[Nonempty Λ]`: over `PEmpty`, `(const PEmpty KrasnerBand).Limit` is trivial. -/
public theorem subsingleton_limit_pempty : Subsingleton (const PEmpty KrasnerBand).Limit :=
  ⟨fun _ _ ↦ Limit.ext fun i ↦ i.elim⟩

private inductive DiscretePair : Type | fst | snd deriving DecidableEq

private instance : Preorder DiscretePair :=
  { le a b := a = b, le_refl _ := rfl, le_trans _ _ _ hab hbc := hab.trans hbc }

private instance : Nonempty DiscretePair := ⟨.fst⟩

/-- Sharpness of `[IsDirected Λ (· ≤ ·)]`: over a nonempty non-directed preorder, a tower of
idylls can have a nonzero non-unit element in its inverse limit. -/
public theorem exists_ne_zero_not_isUnit_of_not_isDirected :
    ∃ (Λ : Type) (_ : Preorder Λ) (_ : Nonempty Λ) (S : BandTower.{0, 0} Λ)
      (_ : ∀ i, Band.IsIdyll (S.obj i)), ∃ x : S.Limit, x ≠ 0 ∧ ¬ IsUnit x := by
  let S := const DiscretePair KrasnerBand
  refine ⟨DiscretePair, inferInstance, inferInstance, S, fun _ ↦ inferInstance,
    ⟨fun p ↦ match p with | .fst => 1 | .snd => 0, fun _ _ hab ↦ by subst hab; rfl⟩,
    fun hx0 ↦ one_ne_zero (congrArg (fun z : S.Limit ↦ z .fst) hx0),
    fun hxu ↦ not_isUnit_zero ((Limit.isUnit_iff.mp hxu) .snd)⟩

end Witnesses

end BandTower
