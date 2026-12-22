module

public import PaperLib.RepresentationTheory.BrauerConfiguration.Basic
public import PaperLib.RepresentationTheory.BrauerConfiguration.QuiverRelation
public import TauCeti.RepresentationTheory.Quiver.PathAlgebra.Map

/-!
# The Unpruned Brauer Quiver, Subpath Relations, and Non-Admissibility
This module constructs the unpruned Brauer quiver $\widetilde{Q}_\Gamma$ with arrows
$\widetilde{\alpha}_h : [h] \to [\sigma(h)]$ for all $h \in H$, operator-order orbit paths
$\widetilde{C}(h, m)$, wide subquiver inclusion $Q_\Gamma \hookrightarrow \widetilde{Q}_\Gamma$,
step exponents $m(h, f)$, special paths $\widetilde{C}_{h, f}$, unpruned special cycles
$\widetilde{C}_h = \widetilde{C}(h, \ell(h)) = (\widetilde{C}_{h, h})^{\mathfrak{m}(s(h))}$,
$\widetilde{I}_\Gamma$, and $\widetilde{\Lambda}_\Gamma(k) = k \widetilde{Q}_\Gamma /
\widetilde{I}_\Gamma$, proving polygon degree counts, the length-$2$ subpath characterization,
non-admissibility at mixed polygons, $\widetilde{\alpha}_h \widetilde{C}_h \in
\widetilde{I}_\Gamma$, and $I_\Gamma \le (\widetilde{I}_\Gamma).\mathrm{comap}(\iota_*)$.

## Main declarations
- `BrauerConfiguration.FullQuiverVertex`, `BrauerConfiguration.FullArrow`,
  `BrauerConfiguration.fullArrowOfAngle`, `BrauerConfiguration.fullOutArrowEquiv`,
  `BrauerConfiguration.fullInArrowEquiv`, `BrauerConfiguration.card_fullOutArrow`,
  `BrauerConfiguration.card_fullInArrow`: $\widetilde{Q}_\Gamma$ and polygon degree counts.
- `BrauerConfiguration.fullOrbitPath`, `BrauerConfiguration.fullOrbitTotalPath`,
  `BrauerConfiguration.toFullPrefunctor`, `BrauerConfiguration.toFullPathAlgHom`,
  `BrauerConfiguration.stepExponent`, `BrauerConfiguration.fullSpecialPath`,
  `BrauerConfiguration.fullSpecialCycleTotalPath`, `BrauerConfiguration.fullSpecialCycleElem`:
  unpruned orbit paths, wide subquiver inclusion, special paths, and unpruned special cycles.
- `BrauerConfiguration.IsSubpathOfFullSpecialCycle`,
  `BrauerConfiguration.isSubpathOfFullSpecialCycle_iff`, `BrauerConfiguration.fullBC1Set`,
  `BrauerConfiguration.fullBC2Set`, `BrauerConfiguration.fullBrauerIdeal`,
  `BrauerConfiguration.FullBrauerAlgebra`,
  `BrauerConfiguration.not_isAdmissibleIdeal_fullBrauerIdeal`,
  `BrauerConfiguration.ofArrow_mul_fullSpecialCycleElem_mem_fullBrauerIdeal`,
  `BrauerConfiguration.brauerIdeal_le_comap_toFullPathAlgHom`: length-$2$ subpath characterization,
  unpruned Brauer algebra, non-admissibility, post-cycle annihilation, and ideal inclusion.
-/

@[expose] public section
namespace BrauerConfiguration
open TauCeti TauCeti.PathAlgebra TauCeti.Quiver

section UnprunedBrauerQuiver
variable {H : Type*}

/-- Vertex type $\widetilde{Q}_0 \simeq \Gamma_1 = H / \psi$ of $\widetilde{Q}_\Gamma$. -/
@[ext] structure FullQuiverVertex (Γ : BrauerConfiguration H) where
  /-- The underlying polygon in $\Gamma_1 = H / \psi$. -/
  polygon : Γ.Polygon

namespace FullQuiverVertex
/-- Canonical equivalence between `BrauerConfiguration.FullQuiverVertex` and `Γ.Polygon`. -/
def equivPolygon (Γ : BrauerConfiguration H) : Γ.FullQuiverVertex ≃ Γ.Polygon :=
  ⟨FullQuiverVertex.polygon, FullQuiverVertex.mk, fun u ↦ by cases u; rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `FullQuiverVertex.equivPolygon` extracts the underlying polygon. -/
@[simp, grind =] lemma equivPolygon_apply (Γ : BrauerConfiguration H) (u : Γ.FullQuiverVertex) :
    equivPolygon Γ u = u.polygon := rfl

/-- Inverse evaluation of `FullQuiverVertex.equivPolygon` wraps a polygon via
`FullQuiverVertex.mk`. -/
@[simp, grind =] lemma equivPolygon_symm_apply (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (equivPolygon Γ).symm U = FullQuiverVertex.mk U := rfl

/-- The vertex type of $\widetilde{Q}_\Gamma$ is always non-empty. -/
instance instNonempty (Γ : BrauerConfiguration H) : Nonempty Γ.FullQuiverVertex :=
  let ⟨U⟩ := Γ.polygon_nonempty; ⟨⟨U⟩⟩

/-- Finite vertex instance on `BrauerConfiguration.FullQuiverVertex` when $H$ is finite. -/
instance instFinite [Finite H] (Γ : BrauerConfiguration H) : Finite Γ.FullQuiverVertex :=
  Finite.of_equiv Γ.Polygon (equivPolygon Γ).symm

/-- `Fintype` instance on `BrauerConfiguration.FullQuiverVertex` when $\psi$ is decidable. -/
instance instFintype [Fintype H] (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    Fintype Γ.FullQuiverVertex := Fintype.ofEquiv Γ.Polygon (equivPolygon Γ).symm

/-- Decidable equality on `BrauerConfiguration.FullQuiverVertex` when $\psi$ is decidable. -/
instance instDecidableEq (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    DecidableEq Γ.FullQuiverVertex :=
  fun u v ↦ decidable_of_iff (u.polygon = v.polygon) FullQuiverVertex.ext_iff.symm
end FullQuiverVertex

/-- Canonical quiver-vertex projection $h \mapsto [h]$ in $\widetilde{Q}_\Gamma$. -/
def fullVertex (Γ : BrauerConfiguration H) (h : H) : Γ.FullQuiverVertex := ⟨Γ.polygonOf h⟩

/-- Definitional unfolding of `BrauerConfiguration.fullVertex`. -/
lemma fullVertex_def (Γ : BrauerConfiguration H) (h : H) : Γ.fullVertex h = ⟨Γ.polygonOf h⟩ := rfl

/-- The underlying polygon of `Γ.fullVertex h` is `Γ.polygonOf h`. -/
@[simp, grind =] lemma fullVertex_polygon (Γ : BrauerConfiguration H) (h : H) :
    (Γ.fullVertex h).polygon = Γ.polygonOf h := rfl

/-- Two angles determine the same vertex in $\widetilde{Q}_\Gamma$ iff they are
$\psi$-equivalent. -/
@[simp, grind =] lemma fullVertex_eq_iff (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.fullVertex h₁ = Γ.fullVertex h₂ ↔ Γ.ψ h₁ h₂ := by
  rw [FullQuiverVertex.ext_iff, fullVertex_polygon, fullVertex_polygon, Γ.polygonOf_eq_iff]

/-- Two angles determine the same vertex in $\widetilde{Q}_\Gamma$ iff they lie in the same
polygon. -/
lemma fullVertex_eq_iff_polygonOf_eq (Γ : BrauerConfiguration H) {h₁ h₂ : H} :
    Γ.fullVertex h₁ = Γ.fullVertex h₂ ↔ Γ.polygonOf h₁ = Γ.polygonOf h₂ := FullQuiverVertex.ext_iff

/-- The unpruned quiver-vertex projection `BrauerConfiguration.fullVertex` is surjective. -/
lemma fullVertex_surjective (Γ : BrauerConfiguration H) : Function.Surjective Γ.fullVertex :=
  fun ⟨U⟩ ↦ let ⟨h, hh⟩ := Γ.polygonOf_surjective U; ⟨h, FullQuiverVertex.ext hh⟩

/-- Directed arrows $\widetilde{\alpha}_h : u \to v$ of $\widetilde{Q}_\Gamma$ indexed by all
angles $h \in H$ (without excluding truncated vertices). -/
@[ext] structure FullArrow (Γ : BrauerConfiguration H) (u v : Γ.FullQuiverVertex) where
  /-- The underlying half-edge (angle) $h \in H$ indexing $\widetilde{\alpha}_h$. -/
  angle : H
  /-- Source polygon $[h] = u$. -/
  source_eq : Γ.fullVertex angle = u
  /-- Target polygon $[\sigma(h)] = v$. -/
  target_eq : Γ.fullVertex (Γ.σ angle) = v

namespace FullArrow
/-- Finite arrow-type instance on `BrauerConfiguration.FullArrow` when $H$ is finite. -/
instance instFinite [Finite H] (Γ : BrauerConfiguration H) (u v : Γ.FullQuiverVertex) :
    Finite (Γ.FullArrow u v) :=
  Finite.of_injective (fun α : Γ.FullArrow u v ↦ α.angle) fun _ _ ↦ FullArrow.ext

/-- `Fintype` instance on `BrauerConfiguration.FullArrow` when $H$ carries `Fintype`. -/
noncomputable instance instFintype [Fintype H] (Γ : BrauerConfiguration H)
    (u v : Γ.FullQuiverVertex) : Fintype (Γ.FullArrow u v) := Fintype.ofFinite (Γ.FullArrow u v)

/-- Decidable equality on `BrauerConfiguration.FullArrow` when $H$ has decidable equality. -/
instance instDecidableEq [DecidableEq H] (Γ : BrauerConfiguration H) (u v : Γ.FullQuiverVertex) :
    DecidableEq (Γ.FullArrow u v) :=
  fun α β ↦ decidable_of_iff (α.angle = β.angle) FullArrow.ext_iff.symm
end FullArrow

/-- `Quiver` structure on `BrauerConfiguration.FullQuiverVertex` defining $\widetilde{Q}_\Gamma$. -/
instance instQuiverFullQuiverVertex (Γ : BrauerConfiguration H) : Quiver Γ.FullQuiverVertex :=
  ⟨Γ.FullArrow⟩

/-- Finite hom-set instance on $\widetilde{Q}_\Gamma$ when $H$ is finite. -/
instance instFiniteFullQuiverHom [Finite H] (Γ : BrauerConfiguration H)
    (u v : Γ.FullQuiverVertex) : Finite (u ⟶ v) := FullArrow.instFinite Γ u v

/-- `Fintype` hom-set instance on $\widetilde{Q}_\Gamma$ when $H$ carries `Fintype`. -/
noncomputable instance instFintypeFullQuiverHom [Fintype H] (Γ : BrauerConfiguration H)
    (u v : Γ.FullQuiverVertex) : Fintype (u ⟶ v) := FullArrow.instFintype Γ u v

/-- Decidable equality on hom-sets of $\widetilde{Q}_\Gamma$ when $H$ has decidable equality. -/
instance instDecidableEqFullQuiverHom [DecidableEq H] (Γ : BrauerConfiguration H)
    (u v : Γ.FullQuiverVertex) : DecidableEq (u ⟶ v) := FullArrow.instDecidableEq Γ u v

/-- Canonical arrow $\widetilde{\alpha}_h : [h] \to [\sigma(h)]$ in $\widetilde{Q}_\Gamma$. -/
def fullArrowOfAngle (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullVertex h ⟶ Γ.fullVertex (Γ.σ h) := ⟨h, rfl, rfl⟩

/-- Definitional unfolding of `BrauerConfiguration.fullArrowOfAngle`. -/
lemma fullArrowOfAngle_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullArrowOfAngle h = ⟨h, rfl, rfl⟩ := rfl

/-- The underlying angle of `Γ.fullArrowOfAngle h` is $h$. -/
@[simp, grind =] lemma fullArrowOfAngle_angle (Γ : BrauerConfiguration H) (h : H) :
    (Γ.fullArrowOfAngle h).angle = h := rfl

/-- Bijection between bundled arrows of $\widetilde{Q}_\Gamma$ and all angles $h \in H$. -/
def fullArrowTotalEquiv (Γ : BrauerConfiguration H) : Quiver.Total Γ.FullQuiverVertex ≃ H :=
  ⟨fun τ ↦ τ.hom.angle, fun h ↦ ⟨Γ.fullVertex h, Γ.fullVertex (Γ.σ h), Γ.fullArrowOfAngle h⟩,
    by rintro ⟨u, v, ⟨h, rfl, rfl⟩⟩; rfl, fun _ ↦ rfl⟩

/-- Forward evaluation of `BrauerConfiguration.fullArrowTotalEquiv` extracts `τ.hom.angle`. -/
@[simp, grind =] lemma fullArrowTotalEquiv_apply (Γ : BrauerConfiguration H)
    (τ : Quiver.Total Γ.FullQuiverVertex) : Γ.fullArrowTotalEquiv τ = τ.hom.angle := rfl

/-- Inverse evaluation of `BrauerConfiguration.fullArrowTotalEquiv`. -/
@[simp, grind =] lemma fullArrowTotalEquiv_symm_apply (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullArrowTotalEquiv.symm h =
      ⟨Γ.fullVertex h, Γ.fullVertex (Γ.σ h), Γ.fullArrowOfAngle h⟩ := rfl

private lemma fullTotal_eq_iff_angle_eq (Γ : BrauerConfiguration H)
    {τ₁ τ₂ : Quiver.Total Γ.FullQuiverVertex} : τ₁ = τ₂ ↔ τ₁.hom.angle = τ₂.hom.angle := by
  rw [← Γ.fullArrowTotalEquiv.injective.eq_iff, fullArrowTotalEquiv_apply,
    fullArrowTotalEquiv_apply]

private lemma ofHom_eq_ofHom_fullArrowOfAngle (Γ : BrauerConfiguration H)
    {u v : Γ.FullQuiverVertex} (e : u ⟶ v) :
    TotalPath.ofHom e = TotalPath.ofHom (Γ.fullArrowOfAngle e.angle) := by
  rcases e with ⟨h, rfl, rfl⟩; rfl

/-- Bijection between outgoing arrows from polygon $U$ in $\widetilde{Q}_\Gamma$ and
`BrauerConfiguration.polygonAngles` $U$ via $\widetilde{\alpha}_h \leftrightarrow h$. -/
def fullOutArrowEquiv (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (Σ v : Γ.FullQuiverVertex, (⟨U⟩ : Γ.FullQuiverVertex) ⟶ v) ≃ Γ.polygonAngles U :=
  ⟨fun x ↦ ⟨x.2.angle, (Γ.mem_polygonAngles_iff).mpr
      (congrArg FullQuiverVertex.polygon x.2.source_eq)⟩,
    fun h ↦ ⟨Γ.fullVertex (Γ.σ h.val),
      ⟨h.val, FullQuiverVertex.ext ((Γ.mem_polygonAngles_iff).mp h.property), rfl⟩⟩,
    by rintro ⟨v, ⟨h, hs, rfl⟩⟩; rfl, fun ⟨_, _⟩ ↦ rfl⟩

/-- Coercing `Γ.fullOutArrowEquiv U x` to $H$ yields `x.2.angle`. -/
@[simp, grind =] lemma fullOutArrowEquiv_apply_coe (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (x : Σ v : Γ.FullQuiverVertex, (⟨U⟩ : Γ.FullQuiverVertex) ⟶ v) :
    (Γ.fullOutArrowEquiv U x : H) = x.2.angle := rfl

/-- Target vertex of `(Γ.fullOutArrowEquiv U).symm h`. -/
@[simp, grind =] lemma fullOutArrowEquiv_symm_fst (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (h : Γ.polygonAngles U) : ((Γ.fullOutArrowEquiv U).symm h).1 = Γ.fullVertex (Γ.σ h.val) := rfl

/-- Underlying angle of `(Γ.fullOutArrowEquiv U).symm h`. -/
@[simp, grind =] lemma fullOutArrowEquiv_symm_snd_angle (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (h : Γ.polygonAngles U) : ((Γ.fullOutArrowEquiv U).symm h).2.angle = h.val := rfl

private lemma fullInArrowEquiv_leftInv (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (x : Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) :
    (⟨Γ.fullVertex (Γ.σ.symm (Γ.σ x.2.angle)), ⟨Γ.σ.symm (Γ.σ x.2.angle), rfl, by
        rw [Equiv.apply_symm_apply]
        exact FullQuiverVertex.ext (congrArg FullQuiverVertex.polygon x.2.target_eq)⟩⟩ :
      Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) = x := by
  rcases x with ⟨u, ⟨h, rfl, ht⟩⟩
  have haux : ∀ (y : H) (hy : Γ.fullVertex (Γ.σ y) = ⟨U⟩),
      (⟨Γ.fullVertex y, ⟨y, rfl, hy⟩⟩ : Σ u', u' ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) =
      ⟨Γ.fullVertex h, ⟨h, rfl, ht⟩⟩ ↔ y = h := fun y _ ↦
    ⟨congrArg fun z : Σ u', u' ⟶ (⟨U⟩ : Γ.FullQuiverVertex) ↦ z.2.angle,
      fun hyh ↦ by subst hyh; rfl⟩
  exact (haux (Γ.σ.symm (Γ.σ h)) _).mpr (Equiv.symm_apply_apply Γ.σ h)

/-- Bijection between incoming arrows into polygon $U$ in $\widetilde{Q}_\Gamma$ and
`BrauerConfiguration.polygonAngles` $U$ ($h \leftrightarrow \widetilde{\alpha}_{\sigma^{-1}h}$). -/
def fullInArrowEquiv (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    (Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) ≃ Γ.polygonAngles U :=
  ⟨fun x ↦ ⟨Γ.σ x.2.angle,
      (Γ.mem_polygonAngles_iff).mpr (congrArg FullQuiverVertex.polygon x.2.target_eq)⟩,
    fun h ↦ ⟨Γ.fullVertex (Γ.σ.symm h.val), ⟨Γ.σ.symm h.val, rfl, by
      rw [Equiv.apply_symm_apply]
      exact FullQuiverVertex.ext ((Γ.mem_polygonAngles_iff).mp h.property)⟩⟩,
    by exact fullInArrowEquiv_leftInv Γ U,
    fun ⟨h, _⟩ ↦ Subtype.ext (Equiv.apply_symm_apply Γ.σ h)⟩

/-- Coercing `Γ.fullInArrowEquiv U x` to $H$ yields `Γ.σ x.2.angle`. -/
@[simp, grind =] lemma fullInArrowEquiv_apply_coe (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (x : Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) :
    (Γ.fullInArrowEquiv U x : H) = Γ.σ x.2.angle := rfl

/-- Source vertex of `(Γ.fullInArrowEquiv U).symm h`. -/
@[simp, grind =] lemma fullInArrowEquiv_symm_fst (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (h : Γ.polygonAngles U) : ((Γ.fullInArrowEquiv U).symm h).1 =
        Γ.fullVertex (Γ.σ.symm h.val) := rfl

/-- Underlying angle of `(Γ.fullInArrowEquiv U).symm h`. -/
@[simp, grind =] lemma fullInArrowEquiv_symm_snd_angle (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (h : Γ.polygonAngles U) : ((Γ.fullInArrowEquiv U).symm h).2.angle = Γ.σ.symm h.val := rfl

/-- The single-arrow `TotalPath` of `(Γ.fullInArrowEquiv U).symm h` agrees with
`TotalPath.ofHom (Γ.fullArrowOfAngle (Γ.σ.symm h.1))`. -/
lemma ofHom_fullInArrowEquiv_symm (Γ : BrauerConfiguration H) (U : Γ.Polygon)
    (h : Γ.polygonAngles U) : TotalPath.ofHom ((Γ.fullInArrowEquiv U).symm h).2 =
      TotalPath.ofHom (Γ.fullArrowOfAngle (Γ.σ.symm h.val)) := Γ.ofHom_eq_ofHom_fullArrowOfAngle _

/-- On finite $H$, the out-degree of polygon $U$ in $\widetilde{Q}_\Gamma$ equals `#U`. -/
theorem card_fullOutArrow [Fintype H] (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Nat.card (Σ v : Γ.FullQuiverVertex, (⟨U⟩ : Γ.FullQuiverVertex) ⟶ v) = Γ.polygonSize U := by
  rw [Nat.card_congr (Γ.fullOutArrowEquiv U), ← Γ.coe_polygonFinset U, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Γ.polygonSize_def U]

/-- On finite $H$, the in-degree of polygon $U$ in $\widetilde{Q}_\Gamma$ equals `#U`. -/
theorem card_fullInArrow [Fintype H] (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Nat.card (Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) = Γ.polygonSize U := by
  rw [Nat.card_congr (Γ.fullInArrowEquiv U), ← Γ.coe_polygonFinset U, Nat.card_coe_set_eq,
    Set.ncard_coe_finset, Γ.polygonSize_def U]

/-- `Fintype.card` form of the polygon out-degree identity in $\widetilde{Q}_\Gamma$. -/
lemma fintypeCard_fullOutArrow [Fintype H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] (U : Γ.Polygon) :
    Fintype.card (Σ v : Γ.FullQuiverVertex, (⟨U⟩ : Γ.FullQuiverVertex) ⟶ v) = Γ.polygonSize U := by
  rw [← Nat.card_eq_fintype_card, Γ.card_fullOutArrow U]

/-- `Fintype.card` form of the polygon in-degree identity in $\widetilde{Q}_\Gamma$. -/
lemma fintypeCard_fullInArrow [Fintype H] (Γ : BrauerConfiguration H)
    [DecidableRel Γ.ψ.r] (U : Γ.Polygon) :
    Fintype.card (Σ u : Γ.FullQuiverVertex, u ⟶ (⟨U⟩ : Γ.FullQuiverVertex)) = Γ.polygonSize U := by
  rw [← Nat.card_eq_fintype_card, Γ.card_fullInArrow U]
end UnprunedBrauerQuiver

section UnprunedOrbitPathsAndInclusion
variable {H : Type*}

/-- Directed $m$-step unpruned orbit path $\widetilde{C}(h, m)$ from $[h]$ to $[\sigma^m(h)]$. -/
def fullOrbitPath (Γ : BrauerConfiguration H) (h : H) :
    (m : ℕ) → Quiver.Path (Γ.fullVertex h) (Γ.fullVertex ((Γ.σ ^ m) h))
  | 0 => Quiver.Path.nil
  | m + 1 => (Γ.fullOrbitPath h m).cons ⟨(Γ.σ ^ m) h, rfl,
      congrArg Γ.fullVertex (by rw [pow_succ', Equiv.Perm.mul_apply])⟩

/-- The $0$-step `BrauerConfiguration.fullOrbitPath` is `Quiver.Path.nil`. -/
@[simp, grind =] lemma fullOrbitPath_zero (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullOrbitPath h 0 = Quiver.Path.nil := rfl

/-- The length of `Γ.fullOrbitPath h m` equals $m$. -/
@[simp, grind =] lemma length_fullOrbitPath (Γ : BrauerConfiguration H) (h : H) :
    (m : ℕ) → (Γ.fullOrbitPath h m).length = m
  | 0 => rfl
  | m + 1 => by simp [fullOrbitPath, length_fullOrbitPath Γ h m]

/-- The $m$-step unpruned orbit path $\widetilde{C}(h, m)$ in `TotalPath Γ.FullQuiverVertex`. -/
def fullOrbitTotalPath (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    TotalPath Γ.FullQuiverVertex :=
  ⟨Γ.fullVertex h, Γ.fullVertex ((Γ.σ ^ m) h), Γ.fullOrbitPath h m⟩

/-- Definitional unfolding of `BrauerConfiguration.fullOrbitTotalPath`. -/
lemma fullOrbitTotalPath_def (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    Γ.fullOrbitTotalPath h m =
      ⟨Γ.fullVertex h, Γ.fullVertex ((Γ.σ ^ m) h), Γ.fullOrbitPath h m⟩ := rfl

/-- The source vertex of `Γ.fullOrbitTotalPath h m` is `Γ.fullVertex h`. -/
@[simp, grind =] lemma fullOrbitTotalPath_fst (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    (Γ.fullOrbitTotalPath h m).1 = Γ.fullVertex h := rfl

/-- The target vertex of `Γ.fullOrbitTotalPath h m` is `Γ.fullVertex ((Γ.σ ^ m) h)`. -/
@[simp, grind =] lemma fullOrbitTotalPath_snd_fst (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    (Γ.fullOrbitTotalPath h m).2.1 = Γ.fullVertex ((Γ.σ ^ m) h) := rfl

/-- The length of `Γ.fullOrbitTotalPath h m` equals $m$. -/
@[simp, grind =] lemma length_fullOrbitTotalPath (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    (Γ.fullOrbitTotalPath h m).2.2.length = m := Γ.length_fullOrbitPath h m

/-- The $0$-step unpruned orbit path $\widetilde{C}(h, 0)$ is the stationary path at $[h]$. -/
@[simp, grind =] theorem fullOrbitTotalPath_zero (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullOrbitTotalPath h 0 = TotalPath.nil (Γ.fullVertex h) := by rw [TotalPath.nil_def]; rfl

/-- Operator-order recursion $\widetilde{C}(h, m + 1) = \widetilde{\alpha}_{\sigma^m(h)}
\widetilde{C}(h, m)$ for `TotalPath.mul?`. -/
theorem fullOrbitTotalPath_succ (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    (TotalPath.ofHom (Γ.fullArrowOfAngle ((Γ.σ ^ m) h))).mul? (Γ.fullOrbitTotalPath h m) =
      some (Γ.fullOrbitTotalPath h (m + 1)) := by
  let e : Γ.fullVertex ((Γ.σ ^ m) h) ⟶ Γ.fullVertex ((Γ.σ ^ (m + 1)) h) :=
    ⟨(Γ.σ ^ m) h, rfl, congrArg Γ.fullVertex (by rw [pow_succ', Equiv.Perm.mul_apply])⟩
  rw [← Γ.ofHom_eq_ofHom_fullArrowOfAngle e, TotalPath.ofHom_def, fullOrbitTotalPath_def,
    fullOrbitTotalPath_def, TotalPath.mul?_mk, Quiver.Path.comp_toPath_eq_cons]; rfl

/-- The $1$-step unpruned orbit path $\widetilde{C}(h, 1)$ is $\widetilde{\alpha}_h$. -/
theorem fullOrbitTotalPath_one (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullOrbitTotalPath h 1 = TotalPath.ofHom (Γ.fullArrowOfAngle h) := by
  have hstep := Γ.fullOrbitTotalPath_succ h 0
  have hnil := TotalPath.mul?_nil (TotalPath.ofHom (Γ.fullArrowOfAngle h))
  rw [TotalPath.ofHom_fst] at hnil
  rw [fullOrbitTotalPath_zero, pow_zero, Equiv.Perm.coe_one, id_eq, hnil] at hstep
  exact (Option.some.inj hstep).symm

/-- Operator-order addition law $\widetilde{C}(h, a + b) = \widetilde{C}(\sigma^a(h), b)\,
\widetilde{C}(h, a)$ for `TotalPath.mul?`. -/
theorem fullOrbitTotalPath_add (Γ : BrauerConfiguration H) (h : H) (a b : ℕ) :
    (Γ.fullOrbitTotalPath ((Γ.σ ^ a) h) b).mul? (Γ.fullOrbitTotalPath h a) =
      some (Γ.fullOrbitTotalPath h (a + b)) := by
  induction b with
  | zero =>
    rw [fullOrbitTotalPath_zero, Nat.add_zero]; exact TotalPath.nil_mul? (Γ.fullOrbitTotalPath h a)
  | succ b ih =>
    have hpow : (Γ.σ ^ b) ((Γ.σ ^ a) h) = (Γ.σ ^ (a + b)) h := by
      rw [add_comm a b, pow_add, Equiv.Perm.mul_apply]
    have hstep := Γ.fullOrbitTotalPath_succ ((Γ.σ ^ a) h) b; rw [hpow] at hstep
    have hassoc := TotalPath.mul?_assoc
      (TotalPath.ofHom (Γ.fullArrowOfAngle ((Γ.σ ^ (a + b)) h)))
      (Γ.fullOrbitTotalPath ((Γ.σ ^ a) h) b) (Γ.fullOrbitTotalPath h a)
    rw [hstep, Option.bind_some, ih, Option.bind_some, Γ.fullOrbitTotalPath_succ h (a + b)]
      at hassoc
    rwa [← Nat.add_assoc]

/-- Arrow list decomposition of `Γ.fullOrbitTotalPath h m` as the $m$-element list of arrows
indexed by $\sigma^i(h)$ for $0 \le i < m$. -/
lemma toTotalList_fullOrbitTotalPath (Γ : BrauerConfiguration H) (h : H) :
    (m : ℕ) → (Γ.fullOrbitTotalPath h m).toTotalList =
      List.ofFn fun i : Fin m ↦ Γ.fullArrowTotalEquiv.symm ((Γ.σ ^ (i : ℕ)) h)
  | 0 => by rw [fullOrbitTotalPath_zero, TotalPath.toTotalList_nil, List.ofFn_zero]
  | m + 1 => by
    rw [TotalPath.toTotalList_mul? (Γ.fullOrbitTotalPath_succ h m),
      toTotalList_fullOrbitTotalPath Γ h m, TotalPath.toTotalList_ofHom, List.ofFn_succ',
      List.concat_eq_append]; rfl

/-- A bundled arrow $\tau$ occurs in $\widetilde{C}(h, m)$ iff its angle equals $\sigma^j(h)$ for
some $j < m$. -/
lemma containsArrow_fullOrbitTotalPath_iff (Γ : BrauerConfiguration H) (h : H) (m : ℕ)
    (τ : Quiver.Total Γ.FullQuiverVertex) :
    TotalPath.ContainsArrow τ (Γ.fullOrbitTotalPath h m) ↔ ∃ j < m, τ.hom.angle = (Γ.σ ^ j) h := by
  rw [TotalPath.containsArrow_iff_mem_toTotalList, toTotalList_fullOrbitTotalPath, List.mem_ofFn]
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨i.val, i.isLt, (Γ.fullTotal_eq_iff_angle_eq.mp hi).symm⟩,
    fun ⟨j, hj, ha⟩ ↦ ⟨⟨j, hj⟩, Γ.fullTotal_eq_iff_angle_eq.mpr ha.symm⟩⟩

/-- Uniqueness of positive-length unpruned orbit paths: if $m_1 \ge 1$ and
$\widetilde{C}(h_1, m_1) = \widetilde{C}(h_2, m_2)$, then $h_1 = h_2$ and $m_1 = m_2$. -/
theorem fullOrbitTotalPath_inj_of_pos (Γ : BrauerConfiguration H) {h₁ h₂ : H} {m₁ m₂ : ℕ}
    (hm₁ : 0 < m₁) (heq : Γ.fullOrbitTotalPath h₁ m₁ = Γ.fullOrbitTotalPath h₂ m₂) :
    h₁ = h₂ ∧ m₁ = m₂ := by
  have hm : m₁ = m₂ := by
    simpa only [length_fullOrbitTotalPath] using
      congrArg (fun x : TotalPath Γ.FullQuiverVertex ↦ x.2.2.length) heq
  subst hm; obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm₁.ne'
  have hhead := congrArg
    (fun x : TotalPath Γ.FullQuiverVertex ↦ x.toTotalList[0]?.map (·.hom.angle)) heq
  simp only [toTotalList_fullOrbitTotalPath, List.ofFn_succ, List.getElem?_cons_zero,
    Option.map_some, Fin.val_zero, fullArrowTotalEquiv_symm_apply] at hhead
  exact ⟨Option.some.inj hhead, rfl⟩

/-- Wide subquiver inclusion prefunctor $\iota_\Gamma : Q_\Gamma \hookrightarrow
\widetilde{Q}_\Gamma$ sending each polygon vertex to itself and $\alpha_h \mapsto
\widetilde{\alpha}_h$. -/
def toFullPrefunctor (Γ : BrauerConfiguration H) : Γ.QuiverVertex ⥤q Γ.FullQuiverVertex where
  obj u := ⟨u.polygon⟩
  map α := ⟨α.angle, FullQuiverVertex.ext (congrArg QuiverVertex.polygon α.source_eq),
    FullQuiverVertex.ext (congrArg QuiverVertex.polygon α.target_eq)⟩

/-- Object action of `BrauerConfiguration.toFullPrefunctor`. -/
@[simp, grind =] lemma toFullPrefunctor_obj (Γ : BrauerConfiguration H) (u : Γ.QuiverVertex) :
    Γ.toFullPrefunctor.obj u = ⟨u.polygon⟩ := rfl

/-- `BrauerConfiguration.toFullPrefunctor` maps `Γ.qVertex h` to `Γ.fullVertex h`. -/
@[grind =] lemma toFullPrefunctor_obj_qVertex (Γ : BrauerConfiguration H) (h : H) :
    Γ.toFullPrefunctor.obj (Γ.qVertex h) = Γ.fullVertex h := rfl

/-- `BrauerConfiguration.toFullPrefunctor` preserves the underlying angle of arrows. -/
@[simp, grind =] lemma toFullPrefunctor_map_angle (Γ : BrauerConfiguration H)
    {u v : Γ.QuiverVertex} (α : u ⟶ v) : (Γ.toFullPrefunctor.map α).angle = α.angle := rfl

/-- `BrauerConfiguration.toFullPrefunctor` sends `Γ.arrowOfAngle h ht` to
`Γ.fullArrowOfAngle h`. -/
lemma toFullPrefunctor_map_arrowOfAngle (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullPrefunctor.map (Γ.arrowOfAngle h ht) = Γ.fullArrowOfAngle h := FullArrow.ext rfl

/-- `BrauerConfiguration.toFullPrefunctor` is bijective on vertices. -/
theorem bijective_toFullPrefunctor_obj (Γ : BrauerConfiguration H) :
    Function.Bijective Γ.toFullPrefunctor.obj :=
  ⟨fun _ _ h ↦ QuiverVertex.ext (congrArg FullQuiverVertex.polygon h), fun ⟨U⟩ ↦ ⟨⟨U⟩, rfl⟩⟩

private lemma mapTotalPath_mul?_eq_some {Q R : Type*} [Quiver Q] [Quiver R] (φ : Q ⥤q R)
    {x y z : TotalPath Q} (h : x.mul? y = some z) :
    (φ.mapTotalPath x).mul? (φ.mapTotalPath y) = some (φ.mapTotalPath z) := by
  obtain ⟨hyx, rfl⟩ := TotalPath.mul?_eq_some_iff.mp h
  rcases x, y with ⟨⟨a, b, p⟩, ⟨c, d, q⟩⟩; dsimp only at hyx; subst hyx
  rw [Prefunctor.mapTotalPath_mk, Prefunctor.mapTotalPath_mk, TotalPath.mul?_mk,
    Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_comp]

private lemma mapTotalPath_toFullPrefunctor_ofHom_arrowOfAngle (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullPrefunctor.mapTotalPath (TotalPath.ofHom (Γ.arrowOfAngle h ht)) =
      TotalPath.ofHom (Γ.fullArrowOfAngle h) := by
  rw [TotalPath.ofHom_def, Prefunctor.mapTotalPath_mk, Prefunctor.mapPath_toPath,
    TotalPath.ofHom_def]
  exact congrArg (fun e : Γ.fullVertex h ⟶ Γ.fullVertex (Γ.σ h) ↦
    (⟨Γ.fullVertex h, Γ.fullVertex (Γ.σ h), e.toPath⟩ : TotalPath Γ.FullQuiverVertex))
    (Γ.toFullPrefunctor_map_arrowOfAngle h ht)

/-- Pushing $C(h, m)$ along `BrauerConfiguration.toFullPrefunctor` yields $\widetilde{C}(h, m)$. -/
theorem mapTotalPath_orbitTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    Γ.toFullPrefunctor.mapTotalPath (Γ.orbitTotalPath h ht m) = Γ.fullOrbitTotalPath h m := by
  induction m with
  | zero =>
    rw [orbitTotalPath_zero, TotalPath.nil_def, Prefunctor.mapTotalPath_mk,
      Prefunctor.mapPath_nil, toFullPrefunctor_obj_qVertex, ← TotalPath.nil_def,
      fullOrbitTotalPath_zero]
  | succ m ih =>
    have hmap := mapTotalPath_mul?_eq_some Γ.toFullPrefunctor (Γ.orbitTotalPath_succ h ht m)
    rw [Γ.mapTotalPath_toFullPrefunctor_ofHom_arrowOfAngle, ih] at hmap
    exact Option.some.inj (hmap.symm.trans (Γ.fullOrbitTotalPath_succ h m))
end UnprunedOrbitPathsAndInclusion

section SpecialPathsAndCycles
variable {H : Type*}

/-- Unique positive step exponent $m(h, f) \in \{1, \dots, \mathrm{val}(s(h))\}$ satisfying
$\sigma^{m(h, f)}(h) = f$ when $H$ is finite and $s(h) = s(f)$. -/
noncomputable def stepExponent [Finite H] (Γ : BrauerConfiguration H) (h f : H)
    (hs : Γ.s h = Γ.s f) : ℕ := (Γ.existsUnique_pow_Icc_valency_of_s_eq hs).choose

/-- Definitional unfolding of `BrauerConfiguration.stepExponent`. -/
lemma stepExponent_def [Finite H] (Γ : BrauerConfiguration H) (h f : H) (hs : Γ.s h = Γ.s f) :
    Γ.stepExponent h f hs = (Γ.existsUnique_pow_Icc_valency_of_s_eq hs).choose := rfl

/-- Defining specification of `BrauerConfiguration.stepExponent`:
$1 \le m(h, f) \le \mathrm{val}(s(h))$ and $\sigma^{m(h, f)}(h) = f$. -/
lemma stepExponent_spec [Finite H] (Γ : BrauerConfiguration H) (h f : H) (hs : Γ.s h = Γ.s f) :
    1 ≤ Γ.stepExponent h f hs ∧ Γ.stepExponent h f hs ≤ Γ.valency (Γ.s h) ∧
      (Γ.σ ^ Γ.stepExponent h f hs) h = f :=
  (Γ.existsUnique_pow_Icc_valency_of_s_eq hs).choose_spec.1

/-- Lower bound $1 \le m(h, f)$ for `BrauerConfiguration.stepExponent`. -/
lemma one_le_stepExponent [Finite H] (Γ : BrauerConfiguration H) (h f : H) (hs : Γ.s h = Γ.s f) :
    1 ≤ Γ.stepExponent h f hs := (Γ.stepExponent_spec h f hs).1

/-- Positivity $0 < m(h, f)$ for `BrauerConfiguration.stepExponent`. -/
lemma stepExponent_pos [Finite H] (Γ : BrauerConfiguration H) (h f : H) (hs : Γ.s h = Γ.s f) :
    0 < Γ.stepExponent h f hs := Γ.one_le_stepExponent h f hs

/-- Upper bound $m(h, f) \le \mathrm{val}(s(h))$ for `BrauerConfiguration.stepExponent`. -/
lemma stepExponent_le_valency [Finite H] (Γ : BrauerConfiguration H) (h f : H)
    (hs : Γ.s h = Γ.s f) : Γ.stepExponent h f hs ≤ Γ.valency (Γ.s h) :=
  (Γ.stepExponent_spec h f hs).2.1

/-- Iterating $\sigma$ by $m(h, f)$ carries $h$ to $f$. -/
@[simp, grind =] lemma σ_pow_stepExponent_apply [Finite H] (Γ : BrauerConfiguration H) (h f : H)
    (hs : Γ.s h = Γ.s f) : (Γ.σ ^ Γ.stepExponent h f hs) h = f :=
  (Γ.stepExponent_spec h f hs).2.2

/-- Uniqueness characterization of `BrauerConfiguration.stepExponent h f hs`. -/
lemma stepExponent_eq_iff [Finite H] (Γ : BrauerConfiguration H) {h f : H} (hs : Γ.s h = Γ.s f)
    {m : ℕ} : Γ.stepExponent h f hs = m ↔ 1 ≤ m ∧ m ≤ Γ.valency (Γ.s h) ∧ (Γ.σ ^ m) h = f :=
  ⟨fun hm ↦ hm ▸ Γ.stepExponent_spec h f hs, fun hm ↦
    ((Γ.existsUnique_pow_Icc_valency_of_s_eq hs).choose_spec.2 m hm).symm⟩

/-- The self step exponent $m(h, h)$ equals $\mathrm{val}(s(h))$. -/
@[simp, grind =] lemma stepExponent_self [Finite H] (Γ : BrauerConfiguration H) (h : H) :
    Γ.stepExponent h h rfl = Γ.valency (Γ.s h) :=
  (Γ.stepExponent_eq_iff rfl).mpr ⟨Γ.valency_pos (Γ.s h), le_rfl, Γ.σ_pow_valency_apply h⟩

/-- Special path $\widetilde{C}_{h, f} := \widetilde{C}(h, m(h, f))$ from $[h]$ to $[f]$ when
$s(h) = s(f)$ on finite $H$, with stationary fallback $\widetilde{e}_{[h]}$ otherwise. -/
noncomputable def fullSpecialPath [Finite H] (Γ : BrauerConfiguration H) (h f : H) :
    TotalPath Γ.FullQuiverVertex := by
  classical exact if hs : Γ.s h = Γ.s f then Γ.fullOrbitTotalPath h (Γ.stepExponent h f hs)
    else TotalPath.nil (Γ.fullVertex h)

/-- Evaluation of `BrauerConfiguration.fullSpecialPath h f` when $s(h) = s(f)$. -/
lemma fullSpecialPath_of_s_eq [Finite H] (Γ : BrauerConfiguration H) {h f : H}
    (hs : Γ.s h = Γ.s f) :
    Γ.fullSpecialPath h f = Γ.fullOrbitTotalPath h (Γ.stepExponent h f hs) := by
  classical exact dite_eq_left hs

/-- Fallback evaluation of `BrauerConfiguration.fullSpecialPath h f` when $s(h) \neq s(f)$. -/
lemma fullSpecialPath_of_s_ne [Finite H] (Γ : BrauerConfiguration H) {h f : H}
    (hs : Γ.s h ≠ Γ.s f) : Γ.fullSpecialPath h f = TotalPath.nil (Γ.fullVertex h) := by
  classical exact dite_eq_right hs

/-- The source vertex of `Γ.fullSpecialPath h f` is always `Γ.fullVertex h`. -/
@[simp, grind =] lemma fullSpecialPath_fst [Finite H] (Γ : BrauerConfiguration H) (h f : H) :
    (Γ.fullSpecialPath h f).1 = Γ.fullVertex h := by
  by_cases hs : Γ.s h = Γ.s f
  · rw [Γ.fullSpecialPath_of_s_eq hs, fullOrbitTotalPath_fst]
  · rw [Γ.fullSpecialPath_of_s_ne hs, TotalPath.nil_fst]

/-- The target vertex of `Γ.fullSpecialPath h f` is `Γ.fullVertex f` whenever $s(h) = s(f)$. -/
lemma fullSpecialPath_snd_fst_of_s_eq [Finite H] (Γ : BrauerConfiguration H) {h f : H}
    (hs : Γ.s h = Γ.s f) : (Γ.fullSpecialPath h f).2.1 = Γ.fullVertex f := by
  rw [Γ.fullSpecialPath_of_s_eq hs, fullOrbitTotalPath_snd_fst, Γ.σ_pow_stepExponent_apply]

/-- When $1 \le m \le \mathrm{val}(s(h))$ and $\sigma^m(h) = f$,
`BrauerConfiguration.fullSpecialPath` $h$ $f$ equals $\widetilde{C}(h, m)$. -/
theorem fullSpecialPath_eq_of_step [Finite H] (Γ : BrauerConfiguration H) {h f : H} {m : ℕ}
    (hm₁ : 1 ≤ m) (hm₂ : m ≤ Γ.valency (Γ.s h)) (hf : (Γ.σ ^ m) h = f) :
    Γ.fullSpecialPath h f = Γ.fullOrbitTotalPath h m := by
  have hs : Γ.s h = Γ.s f := by rw [← hf, Γ.s_σ_pow]
  rw [Γ.fullSpecialPath_of_s_eq hs, (Γ.stepExponent_eq_iff hs).mpr ⟨hm₁, hm₂, hf⟩]

/-- At $f = h$, `BrauerConfiguration.fullSpecialPath` $h$ $h$ is $\widetilde{C}(h,
\mathrm{val}(s(h)))$. -/
@[simp, grind =] theorem fullSpecialPath_self [Finite H] (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialPath h h = Γ.fullOrbitTotalPath h (Γ.valency (Γ.s h)) :=
  Γ.fullSpecialPath_eq_of_step (Γ.valency_pos (Γ.s h)) le_rfl (Γ.σ_pow_valency_apply h)

/-- The *unpruned special $h$-cycle* $\widetilde{C}_h := \widetilde{C}(h, \ell(h))$ at $[h]$. -/
noncomputable def fullSpecialCycleTotalPath (Γ : BrauerConfiguration H) (h : H) :
    TotalPath Γ.FullQuiverVertex := Γ.fullOrbitTotalPath h (Γ.specialCycleLength h)

/-- Definitional unfolding of `BrauerConfiguration.fullSpecialCycleTotalPath`. -/
lemma fullSpecialCycleTotalPath_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialCycleTotalPath h = Γ.fullOrbitTotalPath h (Γ.specialCycleLength h) := rfl

/-- The source vertex of `Γ.fullSpecialCycleTotalPath h` is `Γ.fullVertex h`. -/
@[simp, grind =] lemma fullSpecialCycleTotalPath_fst (Γ : BrauerConfiguration H) (h : H) :
    (Γ.fullSpecialCycleTotalPath h).1 = Γ.fullVertex h := rfl

/-- The target vertex of `Γ.fullSpecialCycleTotalPath h` is `Γ.fullVertex h`. -/
@[simp, grind =] lemma fullSpecialCycleTotalPath_snd_fst (Γ : BrauerConfiguration H) (h : H) :
    (Γ.fullSpecialCycleTotalPath h).2.1 = Γ.fullVertex h := by
  rw [fullSpecialCycleTotalPath_def, fullOrbitTotalPath_snd_fst, Γ.σ_pow_specialCycleLength_apply]

/-- The length of `Γ.fullSpecialCycleTotalPath h` equals `Γ.specialCycleLength h`. -/
@[simp, grind =] lemma length_fullSpecialCycleTotalPath (Γ : BrauerConfiguration H) (h : H) :
    (Γ.fullSpecialCycleTotalPath h).2.2.length = Γ.specialCycleLength h :=
  Γ.length_fullOrbitTotalPath h (Γ.specialCycleLength h)

/-- Pushing the pruned special cycle $C_h$ along `toFullPrefunctor` yields $\widetilde{C}_h$. -/
lemma mapTotalPath_specialCycleTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullPrefunctor.mapTotalPath (Γ.specialCycleTotalPath h ht) =
      Γ.fullSpecialCycleTotalPath h := by
  rw [Γ.specialCycleTotalPath_def h ht, Γ.mapTotalPath_orbitTotalPath h ht,
    fullSpecialCycleTotalPath_def]

/-- Whenever $s(h)$ is truncated ($\ell(h) = 1$), $\widetilde{C}_h = \widetilde{\alpha}_h$. -/
theorem fullSpecialCycleTotalPath_of_isTruncated (Γ : BrauerConfiguration H) {h : H}
    (ht : Γ.IsTruncated (Γ.s h)) :
    Γ.fullSpecialCycleTotalPath h = TotalPath.ofHom (Γ.fullArrowOfAngle h) := by
  have hl : Γ.specialCycleLength h = 1 := by
    rw [Γ.specialCycleLength_apply, (Γ.isTruncated_iff _).mp ht]
  rw [fullSpecialCycleTotalPath_def, hl, Γ.fullOrbitTotalPath_one]
end SpecialPathsAndCycles

section UnprunedPathAlgebraAndSubpaths
variable {H : Type*}

/-- A composable length-$2$ path $\widetilde{\alpha}_{h_2}\widetilde{\alpha}_{h_1}$ (`α` first,
`β` second) is a *subpath of an unpruned special cycle* if it divides $\widetilde{C}_h$ for some
$h \in H$. -/
def IsSubpathOfFullSpecialCycle (Γ : BrauerConfiguration H) {u m v : Γ.FullQuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) : Prop :=
  ∃ h : H, TotalPath.IsSubpath ⟨u, v, α.toPath.comp β.toPath⟩ (Γ.fullSpecialCycleTotalPath h)

/-- Definitional unfolding of `BrauerConfiguration.IsSubpathOfFullSpecialCycle`. -/
lemma isSubpathOfFullSpecialCycle_def (Γ : BrauerConfiguration H) {u m v : Γ.FullQuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) : Γ.IsSubpathOfFullSpecialCycle α β = ∃ h : H,
      TotalPath.IsSubpath ⟨u, v, α.toPath.comp β.toPath⟩ (Γ.fullSpecialCycleTotalPath h) := rfl

/-- **Combinatorial characterization of length-$2$ subpaths of unpruned special cycles**: on finite
$H$, $\widetilde{\alpha}_{h_2}\widetilde{\alpha}_{h_1}$ (`α` first, `β` second) is a subpath of an
unpruned special cycle iff $\beta.\mathrm{angle} = \sigma(\alpha.\mathrm{angle})$ and
$s(\alpha.\mathrm{angle})$ is non-truncated. -/
@[simp, grind =] theorem isSubpathOfFullSpecialCycle_iff [Finite H] (Γ : BrauerConfiguration H)
    {u m v : Γ.FullQuiverVertex} (α : u ⟶ m) (β : m ⟶ v) :
    Γ.IsSubpathOfFullSpecialCycle α β ↔
      β.angle = Γ.σ α.angle ∧ ¬ Γ.IsTruncated (Γ.s α.angle) := by
  rw [isSubpathOfFullSpecialCycle_def]; constructor
  · rintro ⟨h, hsub⟩
    obtain ⟨l₁, l₂, hl⟩ := TotalPath.toTotalList_isInfix_of_isSubpath hsub
    simp only [TotalPath.toTotalList_mk, Quiver.Path.toTotalList_comp,
      Quiver.Path.toTotalList_toPath, List.cons_append, List.nil_append, List.append_assoc,
      fullSpecialCycleTotalPath_def, toTotalList_fullOrbitTotalPath] at hl
    have hlen := congrArg List.length hl
    simp only [List.length_append, List.length_cons, List.length_ofFn] at hlen
    let j := l₁.length
    have hj : j < Γ.specialCycleLength h := by omega
    have hj1 : j + 1 < Γ.specialCycleLength h := by omega
    have h₀ := congrArg (fun l : List (Quiver.Total Γ.FullQuiverVertex) ↦ l[j]?) hl
    have h₁ := congrArg (fun l : List (Quiver.Total Γ.FullQuiverVertex) ↦ l[j + 1]?) hl
    rw [List.getElem?_append_right (Nat.le_refl j), Nat.sub_self, List.getElem?_cons_zero,
      List.getElem?_ofFn, dite_eq_left hj] at h₀
    rw [List.getElem?_append_right (by omega : l₁.length ≤ j + 1),
      show j + 1 - l₁.length = 1 by omega, List.getElem?_cons_succ, List.getElem?_cons_zero,
      List.getElem?_ofFn, dite_eq_left hj1] at h₁
    have hα : α.angle = (Γ.σ ^ j) h := Γ.fullTotal_eq_iff_angle_eq.mp (Option.some.inj h₀)
    have hβ : β.angle = (Γ.σ ^ (j + 1)) h := Γ.fullTotal_eq_iff_angle_eq.mp (Option.some.inj h₁)
    refine ⟨by rw [hβ, pow_succ', Equiv.Perm.mul_apply, ← hα], ?_⟩
    rw [← Γ.two_le_specialCycleLength_iff_not_isTruncated α.angle, hα, Γ.specialCycleLength_σ_pow]
    omega
  · rintro ⟨hβ, hnt⟩
    have hlen : 2 ≤ Γ.specialCycleLength α.angle :=
      (Γ.two_le_specialCycleLength_iff_not_isTruncated α.angle).mpr hnt
    have horb2 : (⟨u, v, α.toPath.comp β.toPath⟩ : TotalPath Γ.FullQuiverVertex) =
        Γ.fullOrbitTotalPath α.angle 2 := by
      refine TotalPath.ext_of_length_pos_toTotalList (by simp) ?_
      simp only [TotalPath.toTotalList_mk, Quiver.Path.toTotalList_comp,
        Quiver.Path.toTotalList_toPath, List.cons_append, List.nil_append,
        toTotalList_fullOrbitTotalPath, List.ofFn_succ, List.ofFn_zero, List.cons.injEq, and_true]
      exact ⟨Γ.fullTotal_eq_iff_angle_eq.mpr (by simp),
        Γ.fullTotal_eq_iff_angle_eq.mpr (by simpa using hβ)⟩
    refine ⟨α.angle, ?_⟩; rw [horb2, fullSpecialCycleTotalPath_def]
    refine TotalPath.isSubpath_of_isPrefix (TotalPath.isPrefix_iff.mpr
      ⟨Γ.fullOrbitTotalPath ((Γ.σ ^ 2) α.angle) (Γ.specialCycleLength α.angle - 2), ?_⟩)
    rw [Γ.fullOrbitTotalPath_add α.angle 2 (Γ.specialCycleLength α.angle - 2),
      Nat.add_sub_of_le hlen]

section Semiring
variable (k : Type*) [Semiring k]

/-- In $k \widetilde{Q}_\Gamma$, $\widetilde{C}(h, 0)$ is the vertex idempotent
$\widetilde{e}_{[h]}$. -/
theorem ofPath_fullOrbitTotalPath_zero (Γ : BrauerConfiguration H) (h : H) :
    (ofPath (Γ.fullOrbitTotalPath h 0) : pathAlgebra k Γ.FullQuiverVertex) =
      vertexIdempotent k (Γ.fullVertex h) := by
  rw [fullOrbitTotalPath_zero, TotalPath.nil_def, vertexIdempotent_eq_ofPath]

/-- In $k \widetilde{Q}_\Gamma$, $\widetilde{C}(h, 1)$ is the arrow generator
$\widetilde{\alpha}_h$. -/
lemma ofPath_fullOrbitTotalPath_one (Γ : BrauerConfiguration H) (h : H) :
    (ofPath (Γ.fullOrbitTotalPath h 1) : pathAlgebra k Γ.FullQuiverVertex) =
      ofArrow (Γ.fullArrowOfAngle h) := by
  rw [fullOrbitTotalPath_one, TotalPath.ofHom_def, ofArrow_eq_ofPath]

/-- Operator-order recursion $\widetilde{C}(h, m + 1) = \widetilde{\alpha}_{\sigma^m(h)}
\widetilde{C}(h, m)$ in $k \widetilde{Q}_\Gamma$. -/
theorem ofPath_fullOrbitTotalPath_succ (Γ : BrauerConfiguration H) (h : H) (m : ℕ) :
    (ofPath (Γ.fullOrbitTotalPath h (m + 1)) : pathAlgebra k Γ.FullQuiverVertex) =
      ofArrow (Γ.fullArrowOfAngle ((Γ.σ ^ m) h)) * ofPath (Γ.fullOrbitTotalPath h m) := by
  rw [ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ofPath_mul_ofPath, Γ.fullOrbitTotalPath_succ h m,
    Option.elim_some]

/-- Operator-order addition law $\widetilde{C}(h, a + b) = \widetilde{C}(\sigma^a(h), b)\,
\widetilde{C}(h, a)$ in $k \widetilde{Q}_\Gamma$. -/
theorem ofPath_fullOrbitTotalPath_add (Γ : BrauerConfiguration H) (h : H) (a b : ℕ) :
    (ofPath (Γ.fullOrbitTotalPath h (a + b)) : pathAlgebra k Γ.FullQuiverVertex) =
      ofPath (Γ.fullOrbitTotalPath ((Γ.σ ^ a) h) b) * ofPath (Γ.fullOrbitTotalPath h a) := by
  rw [ofPath_mul_ofPath, Γ.fullOrbitTotalPath_add h a b, Option.elim_some]

/-- Path-algebra element $\widetilde{C}_h = \widetilde{C}(h, \ell(h)) \in k \widetilde{Q}_\Gamma$
representing the unpruned special $h$-cycle. -/
noncomputable def fullSpecialCycleElem (Γ : BrauerConfiguration H) (h : H) :
    pathAlgebra k Γ.FullQuiverVertex := ofPath (Γ.fullSpecialCycleTotalPath h)

/-- Definitional unfolding of `BrauerConfiguration.fullSpecialCycleElem`. -/
lemma fullSpecialCycleElem_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialCycleElem k h = ofPath (Γ.fullSpecialCycleTotalPath h) := rfl

/-- Left multiplication of $\widetilde{C}_h$ by the vertex idempotent $\widetilde{e}_{[h]}$ leaves
$\widetilde{C}_h$ unchanged. -/
@[simp] lemma vertexIdempotent_mul_fullSpecialCycleElem (Γ : BrauerConfiguration H) (h : H) :
    vertexIdempotent k (Γ.fullVertex h) * Γ.fullSpecialCycleElem k h =
      Γ.fullSpecialCycleElem k h := by
  rw [fullSpecialCycleElem_def, ofPath_eq_single, ← Γ.fullSpecialCycleTotalPath_snd_fst h,
    vertexIdempotent_mul_single]

/-- Right multiplication of $\widetilde{C}_h$ by the vertex idempotent $\widetilde{e}_{[h]}$
leaves $\widetilde{C}_h$ unchanged. -/
@[simp] lemma fullSpecialCycleElem_mul_vertexIdempotent (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialCycleElem k h * vertexIdempotent k (Γ.fullVertex h) =
      Γ.fullSpecialCycleElem k h := ofPath_mul_vertexIdempotent _

/-- At a truncated vertex $s(h)$, the unpruned special cycle element $\widetilde{C}_h$ reduces to
the single loop arrow $\widetilde{\alpha}_h$. -/
lemma fullSpecialCycleElem_of_isTruncated (Γ : BrauerConfiguration H) {h : H}
    (ht : Γ.IsTruncated (Γ.s h)) :
    Γ.fullSpecialCycleElem k h = ofArrow (Γ.fullArrowOfAngle h) := by
  rw [fullSpecialCycleElem_def, Γ.fullSpecialCycleTotalPath_of_isTruncated ht, TotalPath.ofHom_def,
    ofArrow_eq_ofPath]

/-- On finite $H$, for any $r \ge 1$, the $r$-th power of the single-turn path
$\widetilde{C}_{h, h}$ in $k \widetilde{Q}_\Gamma$ equals
$\widetilde{C}(h, r\,\mathrm{val}(s(h)))$. -/
lemma ofPath_fullSpecialPath_self_pow [Finite H] (Γ : BrauerConfiguration H) (h : H) {r : ℕ}
    (hr : 1 ≤ r) : (ofPath (Γ.fullSpecialPath h h) : pathAlgebra k Γ.FullQuiverVertex) ^ r =
      ofPath (Γ.fullOrbitTotalPath h (r * Γ.valency (Γ.s h))) := by
  rw [Γ.fullSpecialPath_self h]
  obtain ⟨d, rfl⟩ : ∃ d, r = d + 1 := ⟨r - 1, by omega⟩; clear hr
  induction d with
  | zero => rw [Nat.zero_add, pow_one, one_mul]
  | succ d ih =>
    have hmul : (d + 1 + 1) * Γ.valency (Γ.s h) =
        Γ.valency (Γ.s h) + (d + 1) * Γ.valency (Γ.s h) := by ring
    rw [pow_succ, ih, hmul,
      Γ.ofPath_fullOrbitTotalPath_add k h (Γ.valency (Γ.s h)) ((d + 1) * Γ.valency (Γ.s h)),
      Γ.σ_pow_valency_apply h]

/-- On finite $H$, $\widetilde{C}_h = (\widetilde{C}_{h, h})^{\mathfrak{m}(s(h))}$ in
$k \widetilde{Q}_\Gamma$. -/
theorem fullSpecialCycleElem_eq_pow [Finite H] (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialCycleElem k h =
      (ofPath (Γ.fullSpecialPath h h) : pathAlgebra k Γ.FullQuiverVertex) ^ Γ.m (Γ.s h) := by
  rw [Γ.ofPath_fullSpecialPath_self_pow k h (Γ.one_le_m (Γ.s h)), fullSpecialCycleElem_def,
    fullSpecialCycleTotalPath_def, Γ.specialCycleLength_apply]

/-- Unpruned length-$2$ monomial zero relation set $\widetilde{\rho}_\Gamma^{(2)} \subseteq
k \widetilde{Q}_\Gamma$ of composable length-$2$ paths not dividing any unpruned special cycle. -/
def fullBC2Set (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.FullQuiverVertex) :=
  {r | ∃ (u m v : Γ.FullQuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
    ¬ Γ.IsSubpathOfFullSpecialCycle α β ∧ r = ofPath ⟨u, v, α.toPath.comp β.toPath⟩}

/-- Definitional unfolding of `BrauerConfiguration.fullBC2Set`. -/
lemma fullBC2Set_def (Γ : BrauerConfiguration H) :
    Γ.fullBC2Set k = {r | ∃ (u m v : Γ.FullQuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
      ¬ Γ.IsSubpathOfFullSpecialCycle α β ∧ r = ofPath ⟨u, v, α.toPath.comp β.toPath⟩} := rfl

/-- Membership characterization for `BrauerConfiguration.fullBC2Set`. -/
@[simp, grind =] lemma mem_fullBC2Set_iff (Γ : BrauerConfiguration H)
    {r : pathAlgebra k Γ.FullQuiverVertex} :
    r ∈ Γ.fullBC2Set k ↔ ∃ (u m v : Γ.FullQuiverVertex) (α : u ⟶ m) (β : m ⟶ v),
      ¬ Γ.IsSubpathOfFullSpecialCycle α β ∧ r = ofPath ⟨u, v, α.toPath.comp β.toPath⟩ := Iff.rfl
end Semiring

section CommSemiring
variable (k : Type*) [CommSemiring k] [Finite H]

/-- Unital $k$-algebra homomorphism $\iota_* : k Q_\Gamma \toₐ[k] k \widetilde{Q}_\Gamma$ induced
by `BrauerConfiguration.toFullPrefunctor`. -/
noncomputable def toFullPathAlgHom (Γ : BrauerConfiguration H) :
    pathAlgebra k Γ.QuiverVertex →ₐ[k] pathAlgebra k Γ.FullQuiverVertex :=
  PathAlgebra.mapAlgHom k Γ.toFullPrefunctor Γ.bijective_toFullPrefunctor_obj

/-- Definitional unfolding of `BrauerConfiguration.toFullPathAlgHom`. -/
lemma toFullPathAlgHom_def (Γ : BrauerConfiguration H) : Γ.toFullPathAlgHom k =
    PathAlgebra.mapAlgHom k Γ.toFullPrefunctor Γ.bijective_toFullPrefunctor_obj := rfl

/-- Action of `BrauerConfiguration.toFullPathAlgHom` on path basis elements. -/
@[simp] lemma toFullPathAlgHom_ofPath (Γ : BrauerConfiguration H) (x : TotalPath Γ.QuiverVertex) :
    Γ.toFullPathAlgHom k (ofPath x) = ofPath (Γ.toFullPrefunctor.mapTotalPath x) :=
  PathAlgebra.mapAlgHom_ofPath k Γ.toFullPrefunctor Γ.bijective_toFullPrefunctor_obj x

/-- Action of `BrauerConfiguration.toFullPathAlgHom` on vertex idempotents. -/
@[simp] lemma toFullPathAlgHom_vertexIdempotent (Γ : BrauerConfiguration H) (u : Γ.QuiverVertex) :
    Γ.toFullPathAlgHom k (vertexIdempotent k u) = vertexIdempotent k (Γ.toFullPrefunctor.obj u) :=
  PathAlgebra.mapAlgHom_vertexIdempotent k Γ.toFullPrefunctor Γ.bijective_toFullPrefunctor_obj u

/-- Action of `BrauerConfiguration.toFullPathAlgHom` on arrow generators. -/
lemma toFullPathAlgHom_ofArrow (Γ : BrauerConfiguration H) {u v : Γ.QuiverVertex} (e : u ⟶ v) :
    Γ.toFullPathAlgHom k (ofArrow e) = ofArrow (Γ.toFullPrefunctor.map e) :=
  PathAlgebra.mapAlgHom_ofArrow k Γ.toFullPrefunctor Γ.bijective_toFullPrefunctor_obj e

/-- `BrauerConfiguration.toFullPathAlgHom` sends each pruned arrow generator $\alpha_h$ to the
unpruned arrow generator $\widetilde{\alpha}_h$. -/
lemma toFullPathAlgHom_arrowOfAngle (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullPathAlgHom k (ofArrow (Γ.arrowOfAngle h ht)) = ofArrow (Γ.fullArrowOfAngle h) := by
  rw [Γ.toFullPathAlgHom_ofArrow k, Γ.toFullPrefunctor_map_arrowOfAngle]; rfl

/-- `BrauerConfiguration.toFullPathAlgHom` maps each pruned orbit path element $C(h, m)$ to the
unpruned orbit path element $\widetilde{C}(h, m)$. -/
lemma toFullPathAlgHom_orbitTotalPath (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) (m : ℕ) :
    Γ.toFullPathAlgHom k (ofPath (Γ.orbitTotalPath h ht m)) =
      ofPath (Γ.fullOrbitTotalPath h m) := by
  rw [toFullPathAlgHom_ofPath, Γ.mapTotalPath_orbitTotalPath]

/-- `BrauerConfiguration.toFullPathAlgHom` maps each pruned special cycle element $C_h$ to the
unpruned special cycle element $\widetilde{C}_h$. -/
lemma toFullPathAlgHom_specialCycleElem (Γ : BrauerConfiguration H) (h : H)
    (ht : ¬ Γ.IsTruncated (Γ.s h)) :
    Γ.toFullPathAlgHom k (Γ.specialCycleElem k h ht) = Γ.fullSpecialCycleElem k h := by
  rw [Γ.specialCycleElem_def k h ht, toFullPathAlgHom_ofPath,
    Γ.mapTotalPath_specialCycleTotalPath h ht, fullSpecialCycleElem_def]
end CommSemiring

section Ring
variable (k : Type*) [Ring k]

/-- Unpruned special-cycle equivalence relation set $\widetilde{\rho}_\Gamma^{(1)} \subseteq
k \widetilde{Q}_\Gamma$ of $\widetilde{C}_h - \widetilde{C}_f$ for $[h] = [f]$. -/
def fullBC1Set (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.FullQuiverVertex) :=
  {r | ∃ h f : H, Γ.polygonOf h = Γ.polygonOf f ∧
    r = Γ.fullSpecialCycleElem k h - Γ.fullSpecialCycleElem k f}

/-- Definitional unfolding of `BrauerConfiguration.fullBC1Set`. -/
lemma fullBC1Set_def (Γ : BrauerConfiguration H) :
    Γ.fullBC1Set k = {r | ∃ h f : H, Γ.polygonOf h = Γ.polygonOf f ∧
      r = Γ.fullSpecialCycleElem k h - Γ.fullSpecialCycleElem k f} := rfl

/-- Membership characterization for `BrauerConfiguration.fullBC1Set`. -/
@[simp, grind =] lemma mem_fullBC1Set_iff (Γ : BrauerConfiguration H)
    {r : pathAlgebra k Γ.FullQuiverVertex} :
    r ∈ Γ.fullBC1Set k ↔ ∃ h f : H, Γ.polygonOf h = Γ.polygonOf f ∧
      r = Γ.fullSpecialCycleElem k h - Γ.fullSpecialCycleElem k f := Iff.rfl

/-- Total unpruned Brauer generating relation set $\widetilde{\rho}_\Gamma :=
\widetilde{\rho}_\Gamma^{(1)} \cup \widetilde{\rho}_\Gamma^{(2)}$. -/
def fullBrauerRelationSet (Γ : BrauerConfiguration H) : Set (pathAlgebra k Γ.FullQuiverVertex) :=
  Γ.fullBC1Set k ∪ Γ.fullBC2Set k

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerRelationSet`. -/
lemma fullBrauerRelationSet_def (Γ : BrauerConfiguration H) :
    Γ.fullBrauerRelationSet k = Γ.fullBC1Set k ∪ Γ.fullBC2Set k := rfl

/-- Membership characterization for `BrauerConfiguration.fullBrauerRelationSet`. -/
@[simp, grind =] lemma mem_fullBrauerRelationSet_iff (Γ : BrauerConfiguration H)
    {r : pathAlgebra k Γ.FullQuiverVertex} :
    r ∈ Γ.fullBrauerRelationSet k ↔ r ∈ Γ.fullBC1Set k ∨ r ∈ Γ.fullBC2Set k := Iff.rfl

/-- Two-sided ideal $\langle \widetilde{\rho}_\Gamma \rangle$ generated by
$\widetilde{\rho}_\Gamma$, packaged as a `TwoSidedIdeal`. -/
noncomputable def fullBrauerTwoSidedIdeal (Γ : BrauerConfiguration H) :
    TwoSidedIdeal (pathAlgebra k Γ.FullQuiverVertex) :=
  TwoSidedIdeal.span (Γ.fullBrauerRelationSet k)

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerTwoSidedIdeal`. -/
lemma fullBrauerTwoSidedIdeal_def (Γ : BrauerConfiguration H) :
    Γ.fullBrauerTwoSidedIdeal k = TwoSidedIdeal.span (Γ.fullBrauerRelationSet k) := rfl
end Ring
end UnprunedPathAlgebraAndSubpaths

section FullBrauerIdealAndAlgebra
variable (k : Type*) [CommRing k] {H : Type*} [Finite H]

/-- The unpruned Brauer relation ideal $\widetilde{I}_\Gamma = \langle \widetilde{\rho}_\Gamma
\rangle$ in $k \widetilde{Q}_\Gamma$. -/
noncomputable def fullBrauerIdeal (Γ : BrauerConfiguration H) :
    Ideal (pathAlgebra k Γ.FullQuiverVertex) := (Γ.fullBrauerTwoSidedIdeal k).asIdeal

/-- Definitional unfolding of `BrauerConfiguration.fullBrauerIdeal`. -/
lemma fullBrauerIdeal_def (Γ : BrauerConfiguration H) :
    Γ.fullBrauerIdeal k = (Γ.fullBrauerTwoSidedIdeal k).asIdeal := rfl

/-- Two-sidedness instance on `BrauerConfiguration.fullBrauerIdeal`. -/
instance instIsTwoSidedFullBrauerIdeal (Γ : BrauerConfiguration H) :
    (Γ.fullBrauerIdeal k).IsTwoSided :=
  inferInstanceAs (Γ.fullBrauerTwoSidedIdeal k).asIdeal.IsTwoSided

/-- Every generating relation in $\widetilde{\rho}_\Gamma$ belongs to the unpruned Brauer ideal
$\widetilde{I}_\Gamma$. -/
lemma fullBrauerRelationSet_subset_fullBrauerIdeal (Γ : BrauerConfiguration H) :
    Γ.fullBrauerRelationSet k ⊆ Γ.fullBrauerIdeal k :=
  fun _ hx ↦ TwoSidedIdeal.mem_asIdeal.mpr (TwoSidedIdeal.subset_span hx)

/-- Every unpruned special-cycle difference $\widetilde{C}_h - \widetilde{C}_f$ with $[h] = [f]$
belongs to $\widetilde{I}_\Gamma$. -/
lemma fullBC1_mem_fullBrauerIdeal (Γ : BrauerConfiguration H) {h f : H}
    (hp : Γ.polygonOf h = Γ.polygonOf f) :
    Γ.fullSpecialCycleElem k h - Γ.fullSpecialCycleElem k f ∈ Γ.fullBrauerIdeal k :=
  Γ.fullBrauerRelationSet_subset_fullBrauerIdeal k (Or.inl ⟨h, f, hp, rfl⟩)

/-- Every composable length-$2$ path not dividing any unpruned special cycle belongs to
$\widetilde{I}_\Gamma$. -/
lemma fullBC2_mem_fullBrauerIdeal (Γ : BrauerConfiguration H) {u m v : Γ.FullQuiverVertex}
    (α : u ⟶ m) (β : m ⟶ v) (hnot : ¬ Γ.IsSubpathOfFullSpecialCycle α β) :
    ofPath ⟨u, v, α.toPath.comp β.toPath⟩ ∈ Γ.fullBrauerIdeal k :=
  Γ.fullBrauerRelationSet_subset_fullBrauerIdeal k (Or.inr ⟨u, m, v, α, β, hnot, rfl⟩)

/-- Operator-order arrow product form of `BrauerConfiguration.fullBC2_mem_fullBrauerIdeal`:
$\beta \cdot \alpha \in \widetilde{I}_\Gamma$ whenever $\alpha \to \beta$ is not a subpath of any
unpruned special cycle. -/
lemma ofArrow_mul_ofArrow_mem_fullBrauerIdeal (Γ : BrauerConfiguration H)
    {u m v : Γ.FullQuiverVertex} (α : u ⟶ m) (β : m ⟶ v)
    (hnot : ¬ Γ.IsSubpathOfFullSpecialCycle α β) :
    (ofArrow β : pathAlgebra k Γ.FullQuiverVertex) * ofArrow α ∈ Γ.fullBrauerIdeal k := by
  rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ofPath_mul_ofPath_of_comp]
  exact Γ.fullBC2_mem_fullBrauerIdeal k α β hnot

/-- Universal property of $\widetilde{I}_\Gamma$: it is contained in a two-sided ideal $J$ iff $J$
contains $\widetilde{\rho}_\Gamma$. -/
lemma fullBrauerIdeal_le_iff (Γ : BrauerConfiguration H)
    {J : Ideal (pathAlgebra k Γ.FullQuiverVertex)} [J.IsTwoSided] :
    Γ.fullBrauerIdeal k ≤ J ↔ Γ.fullBrauerRelationSet k ⊆ J := by
  refine ⟨fun h ↦ (Γ.fullBrauerRelationSet_subset_fullBrauerIdeal k).trans h, fun h ↦ ?_⟩
  rw [← Ideal.asIdeal_toTwoSided J]
  exact TwoSidedIdeal.asIdeal.monotone
    (TwoSidedIdeal.span_le.mpr fun x hx ↦ Ideal.mem_toTwoSided.mpr (h hx))

/-- A $k$-algebra homomorphism out of $k \widetilde{Q}_\Gamma$ vanishes on $\widetilde{I}_\Gamma$
iff it vanishes on the generating set $\widetilde{\rho}_\Gamma$. -/
lemma forall_mem_fullBrauerIdeal_apply_eq_zero_iff {A : Type*} [Ring A] [Algebra k A]
    (Γ : BrauerConfiguration H) (ψ : pathAlgebra k Γ.FullQuiverVertex →ₐ[k] A) :
    (∀ x ∈ Γ.fullBrauerIdeal k, ψ x = 0) ↔ ∀ r ∈ Γ.fullBrauerRelationSet k, ψ r = 0 := by
  refine ⟨fun h r hr ↦ h r (Γ.fullBrauerRelationSet_subset_fullBrauerIdeal k hr),
    fun h x hx ↦ (TauCeti.TwoSidedIdeal.coe_span_subset_addSubgroup_iff
      (s := Γ.fullBrauerRelationSet k)
      (H := (RingHom.ker ψ.toRingHom).toAddSubgroup)).mpr
      (fun a r hr b ↦ ?_) (TwoSidedIdeal.mem_asIdeal.mp hx)⟩
  change ψ (a * r * b) = 0; rw [map_mul, map_mul, h r hr, mul_zero, zero_mul]

/-- Unpruned Brauer configuration algebra
$\widetilde{\Lambda}_\Gamma(k) := k \widetilde{Q}_\Gamma / \widetilde{I}_\Gamma$. -/
abbrev FullBrauerAlgebra (Γ : BrauerConfiguration H) : Type _ :=
  pathAlgebra k Γ.FullQuiverVertex ⧸ Γ.fullBrauerIdeal k

/-- Canonical quotient $k$-algebra homomorphism
$\widetilde{\pi}_\Gamma : k \widetilde{Q}_\Gamma \to \widetilde{\Lambda}_\Gamma(k)$. -/
noncomputable def mkQFullBrauerAlgebra (Γ : BrauerConfiguration H) :
    pathAlgebra k Γ.FullQuiverVertex →ₐ[k] Γ.FullBrauerAlgebra k :=
  Ideal.Quotient.mkₐ k (Γ.fullBrauerIdeal k)

/-- Definitional unfolding of `BrauerConfiguration.mkQFullBrauerAlgebra`. -/
lemma mkQFullBrauerAlgebra_def (Γ : BrauerConfiguration H) :
    Γ.mkQFullBrauerAlgebra k = Ideal.Quotient.mkₐ k (Γ.fullBrauerIdeal k) := rfl

/-- Underlying quotient map evaluation of `BrauerConfiguration.mkQFullBrauerAlgebra`. -/
lemma mkQFullBrauerAlgebra_eq_mk (Γ : BrauerConfiguration H)
    (x : pathAlgebra k Γ.FullQuiverVertex) :
    Γ.mkQFullBrauerAlgebra k x = Ideal.Quotient.mk (Γ.fullBrauerIdeal k) x := rfl

/-- The quotient map $\widetilde{\pi}_\Gamma : k \widetilde{Q}_\Gamma \to
\widetilde{\Lambda}_\Gamma(k)$ is surjective. -/
lemma mkQFullBrauerAlgebra_surjective (Γ : BrauerConfiguration H) :
    Function.Surjective (Γ.mkQFullBrauerAlgebra k) := Ideal.Quotient.mk_surjective

/-- Kernel characterization of `BrauerConfiguration.mkQFullBrauerAlgebra`. -/
@[simp] lemma mkQFullBrauerAlgebra_eq_zero_iff (Γ : BrauerConfiguration H)
    {x : pathAlgebra k Γ.FullQuiverVertex} :
    Γ.mkQFullBrauerAlgebra k x = 0 ↔ x ∈ Γ.fullBrauerIdeal k := Ideal.Quotient.eq_zero_iff_mem

/-- Stationary polygon idempotent coset
$\widetilde{e}_U = \widetilde{\pi}_\Gamma(e_U) \in \widetilde{\Lambda}_\Gamma(k)$. -/
noncomputable def fullVertexIdem (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.FullBrauerAlgebra k := Γ.mkQFullBrauerAlgebra k (vertexIdempotent k ⟨U⟩)

/-- Definitional unfolding of `BrauerConfiguration.fullVertexIdem`. -/
lemma fullVertexIdem_def (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.fullVertexIdem k U = Γ.mkQFullBrauerAlgebra k (vertexIdempotent k ⟨U⟩) := rfl

/-- Each polygon vertex coset $\widetilde{e}_U$ is idempotent in $\widetilde{\Lambda}_\Gamma(k)$. -/
@[simp] lemma fullVertexIdem_mul_self (Γ : BrauerConfiguration H) (U : Γ.Polygon) :
    Γ.fullVertexIdem k U * Γ.fullVertexIdem k U = Γ.fullVertexIdem k U := by
  rw [fullVertexIdem_def, ← map_mul, vertexIdempotent_mul_self]

/-- Distinct polygon vertex cosets $\widetilde{e}_U, \widetilde{e}_V$ are orthogonal in
$\widetilde{\Lambda}_\Gamma(k)$. -/
@[simp] lemma fullVertexIdem_mul_of_ne (Γ : BrauerConfiguration H) {U V : Γ.Polygon}
    (h : U ≠ V) : Γ.fullVertexIdem k U * Γ.fullVertexIdem k V = 0 := by
  rw [fullVertexIdem_def, fullVertexIdem_def, ← map_mul,
    vertexIdempotent_mul_vertexIdempotent_of_ne
      (fun huv ↦ h (congrArg FullQuiverVertex.polygon huv)), map_zero]

/-- Arrow coset $\widetilde{\alpha}_h = \widetilde{\pi}_\Gamma(\widetilde{\alpha}_h) \in
\widetilde{\Lambda}_\Gamma(k)$ for any angle $h \in H$. -/
noncomputable def fullArrowElem (Γ : BrauerConfiguration H) (h : H) : Γ.FullBrauerAlgebra k :=
  Γ.mkQFullBrauerAlgebra k (ofArrow (Γ.fullArrowOfAngle h))

/-- Definitional unfolding of `BrauerConfiguration.fullArrowElem`. -/
lemma fullArrowElem_def (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullArrowElem k h = Γ.mkQFullBrauerAlgebra k (ofArrow (Γ.fullArrowOfAngle h)) := rfl

/-- Left multiplication of $\widetilde{\alpha}_h$ by its target polygon idempotent
$\widetilde{e}_{[\sigma(h)]}$ leaves $\widetilde{\alpha}_h$ unchanged. -/
@[simp] lemma fullVertexIdem_mul_fullArrowElem (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullVertexIdem k (Γ.polygonOf (Γ.σ h)) * Γ.fullArrowElem k h = Γ.fullArrowElem k h := by
  rw [fullVertexIdem_def, fullArrowElem_def, ← map_mul, ← fullVertex_def, ofArrow_eq_ofPath,
    vertexIdempotent_mul_ofPath]

/-- Right multiplication of $\widetilde{\alpha}_h$ by its source polygon idempotent
$\widetilde{e}_{[h]}$ leaves $\widetilde{\alpha}_h$ unchanged. -/
@[simp] lemma fullArrowElem_mul_fullVertexIdem (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullArrowElem k h * Γ.fullVertexIdem k (Γ.polygonOf h) = Γ.fullArrowElem k h := by
  rw [fullArrowElem_def, fullVertexIdem_def, ← map_mul, ← fullVertex_def, ofArrow_eq_ofPath,
    ofPath_mul_vertexIdempotent]

/-- Special cycle elements at angles in the same polygon have equal images in
$\widetilde{\Lambda}_\Gamma(k)$. -/
lemma mkQFullBrauerAlgebra_fullSpecialCycleElem_eq (Γ : BrauerConfiguration H) {h f : H}
    (hp : Γ.polygonOf h = Γ.polygonOf f) :
    Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k h) =
      Γ.mkQFullBrauerAlgebra k (Γ.fullSpecialCycleElem k f) :=
  sub_eq_zero.mp <| by
    rw [← map_sub, mkQFullBrauerAlgebra_eq_zero_iff]; exact Γ.fullBC1_mem_fullBrauerIdeal k hp

/-- Over a nontrivial commutative ring $k$, if some polygon contains both an angle at a truncated
vertex and an angle at a non-truncated vertex, then
$\widetilde{I}_\Gamma \not\subseteq \widetilde{\mathfrak{R}}^2$. -/
theorem not_fullBrauerIdeal_le_arrowIdeal_sq [Nontrivial k] (Γ : BrauerConfiguration H)
    (hmix : ∃ h_tr h_nt : H, Γ.polygonOf h_tr = Γ.polygonOf h_nt ∧
      Γ.IsTruncated (Γ.s h_tr) ∧ ¬ Γ.IsTruncated (Γ.s h_nt)) :
    ¬ (Γ.fullBrauerIdeal k ≤ arrowIdeal k Γ.FullQuiverVertex ^ 2) := by
  classical
  obtain ⟨h_tr, h_nt, hp, htr, hnt⟩ := hmix; intro hle
  let x : TotalPath Γ.FullQuiverVertex := TotalPath.ofHom (Γ.fullArrowOfAngle h_tr)
  have hmem := hle (Γ.fullBC1_mem_fullBrauerIdeal k hp)
  rw [mem_arrowIdeal_pow, mem_pathSpan_iff] at hmem
  have hne : (pathAlgebraBasis k Γ.FullQuiverVertex).repr
      (Γ.fullSpecialCycleElem k h_tr - Γ.fullSpecialCycleElem k h_nt) x ≠ 0 := by
    rw [map_sub, fullSpecialCycleElem_def, Γ.fullSpecialCycleTotalPath_of_isTruncated htr,
      fullSpecialCycleElem_def, ofPath_eq_single, ofPath_eq_single, pathAlgebraBasis_repr_single,
      pathAlgebraBasis_repr_single, sub_apply, Finsupp.single_eq_same,
      Finsupp.single_eq_of_ne]
    · rw [sub_zero]; exact one_ne_zero
    · intro heq
      have hlen := congrArg (fun p : TotalPath Γ.FullQuiverVertex ↦ p.2.2.length) heq
      have hge := (Γ.two_le_specialCycleLength_iff_not_isTruncated h_nt).mpr hnt
      simp only [x, TotalPath.length_ofHom, length_fullSpecialCycleTotalPath] at hlen; omega
  have h2 := hmem x hne; simp only [x, TotalPath.length_ofHom] at h2; omega

/-- Over a nontrivial commutative ring $k$, if some polygon contains both an angle at a truncated
vertex and an angle at a non-truncated vertex, $\widetilde{I}_\Gamma$ is not admissible. -/
theorem not_isAdmissibleIdeal_fullBrauerIdeal [Nontrivial k] (Γ : BrauerConfiguration H)
    (hmix : ∃ h_tr h_nt : H, Γ.polygonOf h_tr = Γ.polygonOf h_nt ∧
      Γ.IsTruncated (Γ.s h_tr) ∧ ¬ Γ.IsTruncated (Γ.s h_nt)) :
    ¬ IsAdmissibleIdeal (Γ.fullBrauerIdeal k) :=
  fun hadm ↦ Γ.not_fullBrauerIdeal_le_arrowIdeal_sq k hmix hadm.le_arrowIdeal_sq

/-- **Automatic post-cycle annihilation in $\widetilde{I}_\Gamma$**: for every angle $h \in H$ on
finite $H$, $\widetilde{\alpha}_h \widetilde{C}_h \in \widetilde{I}_\Gamma$. -/
theorem ofArrow_mul_fullSpecialCycleElem_mem_fullBrauerIdeal (Γ : BrauerConfiguration H) (h : H) :
    (ofArrow (Γ.fullArrowOfAngle h) : pathAlgebra k Γ.FullQuiverVertex) *
      Γ.fullSpecialCycleElem k h ∈ Γ.fullBrauerIdeal k := by
  obtain ⟨f, hne, hp⟩ := Γ.exists_ne_polygonOf_eq h
  have hsplit : (ofArrow (Γ.fullArrowOfAngle h) : pathAlgebra k Γ.FullQuiverVertex) *
      Γ.fullSpecialCycleElem k h =
      ofArrow (Γ.fullArrowOfAngle h) * (Γ.fullSpecialCycleElem k h - Γ.fullSpecialCycleElem k f) +
      ofArrow (Γ.fullArrowOfAngle h) * Γ.fullSpecialCycleElem k f := by rw [mul_sub, sub_add_cancel]
  rw [hsplit]
  refine Ideal.add_mem _ ((Γ.fullBrauerIdeal k).mul_mem_left _
    (Γ.fullBC1_mem_fullBrauerIdeal k hp.symm)) ?_
  have hf_pos := Γ.specialCycleLength_pos f
  obtain ⟨d, hd⟩ : ∃ d, Γ.specialCycleLength f = d + 1 := ⟨Γ.specialCycleLength f - 1, by omega⟩
  have hfix : Γ.σ ((Γ.σ ^ d) f) = f := by
    rw [← Equiv.Perm.mul_apply, ← pow_succ', ← hd]; exact Γ.σ_pow_specialCycleLength_apply f
  have htarget : Γ.fullVertex (Γ.σ ((Γ.σ ^ d) f)) = Γ.fullVertex h := by
    rw [hfix, fullVertex_eq_iff_polygonOf_eq]; exact hp
  let α_last : Γ.fullVertex ((Γ.σ ^ d) f) ⟶ Γ.fullVertex h := ⟨(Γ.σ ^ d) f, rfl, htarget⟩
  have hα_last : (ofArrow (Γ.fullArrowOfAngle ((Γ.σ ^ d) f)) : pathAlgebra k Γ.FullQuiverVertex) =
      ofArrow α_last := by
    rw [ofArrow_eq_ofPath, ofArrow_eq_ofPath, ← TotalPath.ofHom_def, ← TotalPath.ofHom_def,
      ← Γ.ofHom_eq_ofHom_fullArrowOfAngle α_last]
  rw [fullSpecialCycleElem_def, fullSpecialCycleTotalPath_def, hd,
    Γ.ofPath_fullOrbitTotalPath_succ k f d, hα_last, ← mul_assoc]
  refine Ideal.IsTwoSided.mul_mem_of_left _
    (Γ.ofArrow_mul_ofArrow_mem_fullBrauerIdeal k α_last (Γ.fullArrowOfAngle h) ?_)
  rw [Γ.isSubpathOfFullSpecialCycle_iff]; rintro ⟨heq, -⟩; exact hne (hfix.symm.trans heq.symm)

/-- Automatic pre-cycle annihilation in $\widetilde{I}_\Gamma$: for every angle $h \in H$ on finite
$H$, $\widetilde{C}_{\sigma(h)} \widetilde{\alpha}_h \in \widetilde{I}_\Gamma$. -/
lemma fullSpecialCycleElem_mul_ofArrow_mem_fullBrauerIdeal (Γ : BrauerConfiguration H) (h : H) :
    Γ.fullSpecialCycleElem k (Γ.σ h) * ofArrow (Γ.fullArrowOfAngle h) ∈ Γ.fullBrauerIdeal k := by
  have heq : Γ.fullSpecialCycleElem k (Γ.σ h) * ofArrow (Γ.fullArrowOfAngle h) =
      (ofArrow (Γ.fullArrowOfAngle h) : pathAlgebra k Γ.FullQuiverVertex) *
        Γ.fullSpecialCycleElem k h := by
    calc Γ.fullSpecialCycleElem k (Γ.σ h) * ofArrow (Γ.fullArrowOfAngle h)
        = ofPath (Γ.fullOrbitTotalPath ((Γ.σ ^ 1) h) (Γ.specialCycleLength h)) *
            ofPath (Γ.fullOrbitTotalPath h 1) := by
          rw [pow_one, Γ.ofPath_fullOrbitTotalPath_one k h, fullSpecialCycleElem_def,
            fullSpecialCycleTotalPath_def, Γ.specialCycleLength_σ h]
      _ = ofArrow (Γ.fullArrowOfAngle h) * Γ.fullSpecialCycleElem k h := by
          rw [← Γ.ofPath_fullOrbitTotalPath_add k h 1 (Γ.specialCycleLength h),
            Nat.add_comm 1 (Γ.specialCycleLength h),
            Γ.ofPath_fullOrbitTotalPath_succ k h (Γ.specialCycleLength h),
            Γ.σ_pow_specialCycleLength_apply h, fullSpecialCycleElem_def,
            fullSpecialCycleTotalPath_def]
  rw [heq]; exact Γ.ofArrow_mul_fullSpecialCycleElem_mem_fullBrauerIdeal k h

/-- The wide subquiver inclusion homomorphism $\iota_* : k Q_\Gamma \toₐ[k] k \widetilde{Q}_\Gamma$
maps $I_\Gamma$ into $\widetilde{I}_\Gamma$:
$I_\Gamma \le (\widetilde{I}_\Gamma).\mathrm{comap}(\iota_*)$. -/
theorem brauerIdeal_le_comap_toFullPathAlgHom (Γ : BrauerConfiguration H) :
    Γ.brauerIdeal k ≤ (Γ.fullBrauerIdeal k).comap (Γ.toFullPathAlgHom k) := by
  let ψ : pathAlgebra k Γ.QuiverVertex →ₐ[k] Γ.FullBrauerAlgebra k :=
    (Γ.mkQFullBrauerAlgebra k).comp (Γ.toFullPathAlgHom k)
  suffices hker : ∀ x ∈ Γ.brauerIdeal k, ψ.toLinearMap x = 0 by
    intro x hx; rw [Ideal.mem_comap, ← mkQFullBrauerAlgebra_eq_zero_iff]; exact hker x hx
  refine (Γ.brauerIdeal_le_ker_iff k ψ.toLinearMap).mpr fun q p r hr ↦ ?_
  change ψ (ofPath q * r * ofPath p) = 0
  suffices hr0 : ψ r = 0 by rw [map_mul, map_mul, hr0, mul_zero, zero_mul]
  change Γ.mkQFullBrauerAlgebra k (Γ.toFullPathAlgHom k r) = 0
  rw [mkQFullBrauerAlgebra_eq_zero_iff]
  rcases (Γ.mem_brauerRelationSet_iff k).mp hr with (hr1 | hr2) | hr3
  · obtain ⟨h, h', ht, ht', hp, rfl⟩ := (Γ.mem_type1RelationSet_iff k).mp hr1
    rw [Γ.type1RelElem_def k h h' ht ht', map_sub, Γ.toFullPathAlgHom_specialCycleElem k h ht,
      Γ.toFullPathAlgHom_specialCycleElem k h' ht']
    exact Γ.fullBC1_mem_fullBrauerIdeal k hp
  · obtain ⟨h, ht, rfl⟩ := (Γ.mem_type2RelationSet_iff k).mp hr2
    rw [Γ.type2RelElem_eq_mul k h ht, map_mul, Γ.toFullPathAlgHom_arrowOfAngle k h ht,
      Γ.toFullPathAlgHom_specialCycleElem k h ht]
    exact Γ.ofArrow_mul_fullSpecialCycleElem_mem_fullBrauerIdeal k h
  · obtain ⟨u, m, v, α, β, hne, rfl⟩ := (Γ.mem_type3RelationSet_iff k).mp hr3
    rw [Γ.type3RelElem_eq_mul k α β, map_mul, Γ.toFullPathAlgHom_ofArrow k β,
      Γ.toFullPathAlgHom_ofArrow k α]
    refine Γ.ofArrow_mul_ofArrow_mem_fullBrauerIdeal k (Γ.toFullPrefunctor.map α)
      (Γ.toFullPrefunctor.map β) ?_
    rw [Γ.isSubpathOfFullSpecialCycle_iff, toFullPrefunctor_map_angle, toFullPrefunctor_map_angle]
    exact fun ⟨heq, _⟩ ↦ hne heq
end FullBrauerIdealAndAlgebra

section SumFullVertexIdem
variable (k : Type*) [CommRing k] {H : Type*} [Fintype H]
/-- The polygon vertex idempotent cosets $\widetilde{e}_U$ sum to $1$ in
$\widetilde{\Lambda}_\Gamma(k)$. -/
lemma sum_fullVertexIdem (Γ : BrauerConfiguration H) [DecidableRel Γ.ψ.r] :
    ∑ U : Γ.Polygon, Γ.fullVertexIdem k U = 1 := by
  rw [← (Γ.mkQFullBrauerAlgebra k).map_one, PathAlgebra.one_def, map_sum]
  exact Equiv.sum_comp (FullQuiverVertex.equivPolygon Γ).symm
    (fun v ↦ Γ.mkQFullBrauerAlgebra k (vertexIdempotent k v))
end SumFullVertexIdem

section Witnesses
/-- Concrete non-vacuity witness on `intervalBrauerGraph`: over any nontrivial commutative ring $k$,
$\widetilde{I}_{\mathrm{intervalBrauerGraph}}$ is not admissible. -/
theorem not_isAdmissibleIdeal_fullBrauerIdeal_intervalBrauerGraph (k : Type*) [CommRing k]
    [Nontrivial k] : ¬ IsAdmissibleIdeal (intervalBrauerGraph.fullBrauerIdeal k) := by
  refine intervalBrauerGraph.not_isAdmissibleIdeal_fullBrauerIdeal k
    ⟨1, 0, ?_, isTruncated_intervalBrauerGraph_one, not_isTruncated_intervalBrauerGraph_zero⟩
  obtain ⟨h', hne, hp⟩ := intervalBrauerGraph.exists_ne_polygonOf_eq 0
  fin_cases h'
  · exact absurd rfl hne
  · exact hp

/-- Positive witness for `BrauerConfiguration.IsSubpathOfFullSpecialCycle` on `loopBrauerGraph`. -/
theorem isSubpathOfFullSpecialCycle_loopBrauerGraph :
    loopBrauerGraph.IsSubpathOfFullSpecialCycle
      (loopBrauerGraph.fullArrowOfAngle 0)
      (loopBrauerGraph.fullArrowOfAngle (loopBrauerGraph.σ 0)) := by
  rw [loopBrauerGraph.isSubpathOfFullSpecialCycle_iff]; exact ⟨rfl, not_isTruncated_loopBrauerGraph⟩

/-- Negative off-orbit witness for `BrauerConfiguration.IsSubpathOfFullSpecialCycle` on
`loopBrauerGraph`. -/
theorem not_isSubpathOfFullSpecialCycle_loopBrauerGraph :
    ¬ loopBrauerGraph.IsSubpathOfFullSpecialCycle
      (loopBrauerGraph.fullArrowOfAngle 0)
      (⟨0, FullQuiverVertex.ext (loopBrauerGraph_polygonOf_eq (loopBrauerGraph.σ 0)).symm, rfl⟩ :
        loopBrauerGraph.fullVertex (loopBrauerGraph.σ 0) ⟶
          loopBrauerGraph.fullVertex (loopBrauerGraph.σ 0)) := by
  rw [loopBrauerGraph.isSubpathOfFullSpecialCycle_iff]
  rintro ⟨heq, -⟩; change (0 : Fin 2) = loopBrauerGraph.σ 0 at heq
  rw [loopBrauerGraph_σ] at heq; exact absurd heq (by decide)

/-- Negative truncated-vertex witness for `BrauerConfiguration.IsSubpathOfFullSpecialCycle` on
`intervalBrauerGraph`: $\widetilde{\alpha}_1 \widetilde{\alpha}_1$ satisfies
$\beta.\mathrm{angle} = \sigma(\alpha.\mathrm{angle})$ yet is not a subpath of any special cycle. -/
theorem not_isSubpathOfFullSpecialCycle_intervalBrauerGraph_one :
    ¬ intervalBrauerGraph.IsSubpathOfFullSpecialCycle
      (intervalBrauerGraph.fullArrowOfAngle 1)
      (⟨1, by rw [intervalBrauerGraph_σ, Equiv.Perm.coe_one, id_eq], rfl⟩ :
        intervalBrauerGraph.fullVertex (intervalBrauerGraph.σ 1) ⟶
          intervalBrauerGraph.fullVertex (intervalBrauerGraph.σ 1)) := by
  rw [intervalBrauerGraph.isSubpathOfFullSpecialCycle_iff]
  exact fun ⟨_, hnt⟩ ↦ hnt isTruncated_intervalBrauerGraph_one
end Witnesses
end BrauerConfiguration
