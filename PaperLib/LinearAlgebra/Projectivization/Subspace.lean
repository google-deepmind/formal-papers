module

public import Mathlib.LinearAlgebra.Projectivization.Collinear
public import TauCeti.LinearAlgebra.Projectivization.Basic

import Mathlib.LinearAlgebra.Dual.Lemmas

/-!
# Projective Subspace Lattice, Veblen–Young Incidence, Linear Projections, and Duality

Coordinate-free subspace geometry of projective spaces `ℙ K V` over division rings and fields on
top of `Mathlib.LinearAlgebra.Projectivization.Subspace`,
`Mathlib.LinearAlgebra.Projectivization.Collinear`, and
`TauCeti.LinearAlgebra.Projectivization.Basic`: projective join lines, semilinear subspace
pullback and pushforward, modularity, Grassmann's dimension and hyperplane-intersection laws,
Veblen–Young incidence, rational linear projections, projective duality over fields, and concrete
separation witnesses over `ℚ`.

## Main declarations

* `Projectivization.joinLine`: projective join `Subspace.span {p, q}` of two points in `ℙ K V`.
* `Projectivization.Subspace.comap`, `Projectivization.Subspace.map`: projective preimage and image
  along injective semilinear maps, satisfying `map_le_iff_le_comap`.
* `Projectivization.Subspace.dualAnnihilator`, `Projectivization.Subspace.dualCoannihilator`:
  projective annihilator in `ℙ K (Module.Dual K V)` and coannihilator in `ℙ K V`.
* `Projectivization.Subspace.instIsModularLattice`: modularity of `Projectivization.Subspace K V`.
* `Projectivization.Subspace.finrank_sup_add_finrank_inf_eq`,
  `Projectivization.Subspace.nonempty_inter_of_finrank_lt_add`,
  `Projectivization.Subspace.nonempty_inter_projectivization_of_finrank_quotient_eq_one`:
  Grassmann dimension formula, codimension intersection, and infinite-dimensional hyperplane
  intersection.
* `Projectivization.veblen_young`: Veblen–Young (Pasch) incidence axiom over division rings.
* `Projectivization.linearProjection_eq_iff_submodule_sup_eq`,
  `Projectivization.linearProjection_eq_iff_span_sup_eq`,
  `Projectivization.image_linearProjection_linearProjectionDomain`,
  `Projectivization.linearProjectionComplEquiv`,
  `Projectivization.linearProjectionComplEquivOfSurjective`: fiber, image, and complementary
  subspace equivalence API for `Projectivization.linearProjection`.
* `Projectivization.Subspace.dualCoannihilator_dualAnnihilator`,
  `Projectivization.Subspace.dualAnnihilatorOrderIso`,
  `Projectivization.Subspace.finrank_submodule_add_finrank_dualAnnihilator`: projective duality
  over fields and finite-dimensional antitone lattice isomorphism.

## References

* Aiden A Bruen, *The Extension of the Desargues Theorem, the Converse, Symmetry and
  Enumeration*, arXiv:2302.03243 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace Projectivization

open scoped LinearAlgebra.Projectivization

section JoinLine

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The projective join `p ∨ q` of two points `p, q : ℙ K V`, defined as `Subspace.span {p, q}`
(a projective line when `p ≠ q`, and a single point when `p = q`). -/
def joinLine (p q : ℙ K V) : Subspace K V := Subspace.span {p, q}

/-- Definitional unfolding of `Projectivization.joinLine` as `Subspace.span {p, q}`. -/
theorem joinLine_def (p q : ℙ K V) : joinLine p q = Subspace.span {p, q} := by rfl

/-- The left endpoint `p` lies in `joinLine p q`. -/
@[simp] theorem mem_joinLine_left (p q : ℙ K V) : p ∈ joinLine p q :=
  Subspace.subset_span _ (Set.mem_insert p {q})

/-- The right endpoint `q` lies in `joinLine p q`. -/
@[simp] theorem mem_joinLine_right (p q : ℙ K V) : q ∈ joinLine p q :=
  Subspace.subset_span _ (Set.mem_insert_of_mem p rfl)

/-- The projective join `joinLine p q` is symmetric in `p` and `q`. -/
theorem joinLine_comm (p q : ℙ K V) : joinLine p q = joinLine q p := by
  rw [joinLine_def, joinLine_def, Set.pair_comm]

/-- The projective join of a point `p` with itself is the singleton span `Subspace.span {p}`. -/
@[simp, grind =] theorem joinLine_self (p : ℙ K V) : joinLine p p = Subspace.span {p} := by
  rw [joinLine_def, Set.pair_eq_singleton]

/-- A projective subspace `L` contains `joinLine p q` if and only if it contains `p` and `q`. -/
@[simp, grind =] theorem joinLine_le_iff {p q : ℙ K V} {L : Subspace K V} :
    joinLine p q ≤ L ↔ p ∈ L ∧ q ∈ L := by
  rw [joinLine_def, Subspace.span_le_subspace_iff, Set.insert_subset_iff, Set.singleton_subset_iff]
  rfl

/-- The projective join of `p` and `q` is the lattice supremum of their singleton spans. -/
theorem joinLine_eq_sup (p q : ℙ K V) :
    joinLine p q = Subspace.span {p} ⊔ Subspace.span {q} := by
  rw [joinLine_def, Set.insert_eq, Subspace.span_union]

end JoinLine

namespace Subspace

section LatticeAndSpan

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The carrier set of the top projective subspace `⊤` is `Set.univ`. -/
@[simp, grind =] theorem coe_top : ((⊤ : Subspace K V) : Set (ℙ K V)) = Set.univ := by
  rw [← span_univ, Set.eq_univ_iff_forall]; exact fun p ↦ subset_span _ (Set.mem_univ p)

/-- The carrier set of the meet `L ⊓ M` is the set-theoretic intersection of `L` and `M`. -/
@[simp, grind =] theorem coe_inf (L M : Subspace K V) :
    ((L ⊓ M : Subspace K V) : Set (ℙ K V)) = (L : Set (ℙ K V)) ∩ M := rfl

/-- Membership in the meet `L ⊓ M` is simultaneous membership in `L` and `M`. -/
@[simp, grind =] theorem mem_inf_iff {L M : Subspace K V} {p : ℙ K V} :
    p ∈ L ⊓ M ↔ p ∈ L ∧ p ∈ M := Iff.rfl

private lemma submodule_sup (L M : Subspace K V) :
    (L ⊔ M).submodule = L.submodule ⊔ M.submodule := submodule.map_sup L M

/-- The underlying `K`-submodule of `L ⊓ M` is the meet `L.submodule ⊓ M.submodule`. -/
@[simp, grind =] theorem submodule_inf (L M : Subspace K V) :
    (L ⊓ M).submodule = L.submodule ⊓ M.submodule := by
  ext x; exact ⟨fun h ↦ ⟨fun hx ↦ (h hx).1, fun hx ↦ (h hx).2⟩, fun h hx ↦ ⟨h.1 hx, h.2 hx⟩⟩

/-- `Subspace.submodule` commutes with arbitrary indexed suprema. -/
theorem submodule_iSup {ι : Sort*} (L : ι → Subspace K V) :
    (⨆ i, L i).submodule = ⨆ i, (L i).submodule := map_iSup submodule L

/-- `Subspace.submodule` commutes with arbitrary indexed infima. -/
theorem submodule_iInf {ι : Sort*} (L : ι → Subspace K V) :
    (⨅ i, L i).submodule = ⨅ i, (L i).submodule := map_iInf submodule L

/-- Two projective subspaces have empty set-theoretic intersection iff their meet is `⊥`. -/
theorem coe_inter_eq_empty_iff {L M : Subspace K V} : (L : Set (ℙ K V)) ∩ M = ∅ ↔ L ⊓ M = ⊥ := by
  rw [← coe_inf, ← bot_coe, SetLike.coe_set_eq]

/-- Two projective subspaces intersect nontrivially as point sets iff `L ⊓ M ≠ ⊥`. -/
theorem nonempty_inter_iff_inf_ne_bot {L M : Subspace K V} :
    ((L : Set (ℙ K V)) ∩ M).Nonempty ↔ L ⊓ M ≠ ⊥ := by
  rw [← Set.ne_empty_iff_nonempty, ne_eq, coe_inter_eq_empty_iff]

/-- Two projective subspaces meet in `⊥` iff their underlying submodules are disjoint. -/
theorem inf_eq_bot_iff_disjoint_submodule {L M : Subspace K V} :
    L ⊓ M = ⊥ ↔ Disjoint L.submodule M.submodule := by
  rw [← submodule.injective.eq_iff, submodule_inf, submodule.map_bot, disjoint_iff]

/-- The complete lattice of projective subspaces of `ℙ K V` is modular. -/
instance instIsModularLattice : IsModularLattice (Subspace K V) where
  sup_inf_le_assoc_of_le {L} M {N} hLN := by
    rw [← submodule.map_rel_iff, submodule.map_inf, submodule_sup, submodule_sup,
      submodule.map_inf]
    exact sup_inf_le_assoc_of_le M.submodule (submodule.monotone hLN)

/-- Dedekind's modular identity `(L ⊔ M) ⊓ N = L ⊔ (M ⊓ N)` for projective subspaces `L ≤ N`. -/
theorem sup_inf_eq_of_le {L N : Subspace K V} (M : Subspace K V) (hLN : L ≤ N) :
    (L ⊔ M) ⊓ N = L ⊔ (M ⊓ N) := by
  apply submodule.injective; rw [submodule_inf, submodule_sup, submodule_sup, submodule_inf]
  exact sup_inf_assoc_of_le M.submodule (submodule.monotone hLN)

/-- The underlying `K`-submodule of `Subspace.span S` equals `⨆ p ∈ S, p.submodule`. -/
theorem submodule_span (S : Set (ℙ K V)) : (span S).submodule = ⨆ p ∈ S, p.submodule := by
  refine le_antisymm ?_ (iSup₂_le fun p hp ↦ ?_)
  · rw [← submodule.le_symm_apply, span_le_subspace_iff]
    exact fun p hp ↦ (Submodule.mem_projectivization_iff_submodule_le _ p).mpr
      (le_iSup₂ (f := fun q (_ : q ∈ S) ↦ q.submodule) p hp)
  · exact (Submodule.mem_projectivization_iff_submodule_le _ p).mp <| by
      rw [Submodule.projectivization, submodule.symm_apply_apply]; exact subset_span S hp

/-- For any representatives `f : ℙ K V → V` spanning `p.submodule` on `p ∈ S`,
`(Subspace.span S).submodule = Submodule.span K (f '' S)`. -/
theorem submodule_span_eq_span_image (S : Set (ℙ K V)) (f : ℙ K V → V)
    (hf : ∀ p ∈ S, (K ∙ f p) = p.submodule) :
    (span S).submodule = Submodule.span K (f '' S) := by
  rw [submodule_span, Submodule.span_eq_iSup_of_singleton_spans, iSup_image]
  exact iSup_congr fun p ↦ iSup_congr fun hp ↦ (hf p hp).symm

/-- The underlying submodule of `Subspace.span S` equals `Submodule.span K (rep '' S)`. -/
theorem submodule_span_eq_span_rep (S : Set (ℙ K V)) :
    (span S).submodule = Submodule.span K (Projectivization.rep '' S) :=
  submodule_span_eq_span_image S Projectivization.rep
    fun p _ ↦ (Projectivization.submodule_eq p).symm

/-- The projective span of a singleton `{p}` has underlying submodule `p.submodule`. -/
@[simp, grind =] theorem submodule_span_singleton (p : ℙ K V) :
    (span {p}).submodule = p.submodule := by rw [submodule_span, iSup_singleton]

end LatticeAndSpan

section SemilinearFunctoriality

variable {K D F V W U : Type*} [DivisionRing K] [DivisionRing D] [DivisionRing F]
variable [AddCommGroup V] [Module K V] [AddCommGroup W] [Module D W] [AddCommGroup U] [Module F U]

/-- The projective preimage `f^*(N)` of `N : Subspace D W` along an injective `f : V →ₛₗ[σ] W`. -/
def comap {σ : K →+* D} (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (N : Subspace D W) : Subspace K V where
  carrier := Projectivization.map f hf ⁻¹' N
  mem_add' v w hv hw hvw hvN hwN := by
    simp only [Set.mem_preimage, SetLike.mem_coe, Projectivization.map_mk] at hvN hwN ⊢
    simpa only [map_add] using N.mem_add (f v) (f w) (map_zero f ▸ hf.ne hv)
      (map_zero f ▸ hf.ne hw) (by rw [← map_add]; exact map_zero f ▸ hf.ne hvw) hvN hwN

/-- A point `p` lies in `Subspace.comap f hf N` iff `Projectivization.map f hf p ∈ N`. -/
@[simp, grind =] theorem mem_comap_iff {σ : K →+* D} (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (N : Subspace D W) {p : ℙ K V} : p ∈ comap f hf N ↔ Projectivization.map f hf p ∈ N := by rfl

/-- The carrier set of `Subspace.comap f hf N` is the set-theoretic preimage of `N` under
`Projectivization.map f hf`. -/
@[simp, grind =] theorem coe_comap {σ : K →+* D} (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (N : Subspace D W) : (comap f hf N : Set (ℙ K V)) = Projectivization.map f hf ⁻¹' N := by rfl

/-- `Subspace.comap f hf N` coincides with `(N.submodule.comap f).projectivization`. -/
theorem comap_def {σ : K →+* D} (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (N : Subspace D W) :
    comap f hf N = (N.submodule.comap f).projectivization := by
  apply SetLike.ext; intro p; induction p using Projectivization.ind with | h v hv =>
  rw [mem_comap_iff, Projectivization.map_mk, Submodule.mk_mem_projectivization_iff,
    Submodule.mem_comap, mem_submodule_iff N (map_zero f ▸ hf.ne hv)]

/-- The underlying `K`-submodule of `Subspace.comap f hf N` is `N.submodule.comap f`. -/
@[simp, grind =] theorem submodule_comap {σ : K →+* D} (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (N : Subspace D W) : (comap f hf N).submodule = N.submodule.comap f := by
  rw [comap_def, submodule.apply_symm_apply]

/-- Pulling back a projective subspace along the identity linear map leaves it unchanged. -/
@[simp] theorem comap_id (hf : Function.Injective (LinearMap.id : V →ₗ[K] V)) (N : Subspace K V) :
    comap (LinearMap.id : V →ₗ[K] V) hf N = N := by apply SetLike.ext; intro p; simp

/-- Contravariant composition law `(g ∘ f)^*(P) = f^*(g^*(P))` for projective subspace pullbacks. -/
theorem comap_comp {σ : K →+* D} {τ : D →+* F} {γ : K →+* F} [RingHomCompTriple σ τ γ]
    (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (g : W →ₛₗ[τ] U) (hg : Function.Injective g)
    (hgf : Function.Injective (g.comp f) := hg.comp hf) (P : Subspace F U) :
    comap (g.comp f) hgf P = comap f hf (comap g hg P) := by
  apply SetLike.ext; intro p; simp [Projectivization.map_comp f hf g hg hgf]

/-- The projective pushforward `f_*(L)` of `L : Subspace K V` along an injective `f : V →ₛₗ[σ] W`
with `RingHomSurjective σ`. -/
def map {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W) (hf : Function.Injective f)
    (L : Subspace K V) : Subspace D W where
  carrier := Projectivization.map f hf '' (L : Set (ℙ K V))
  mem_add' x y hx hy hxy hxL hyL := by
    have hmem : ∀ {z : W} (hz : z ≠ 0),
        Projectivization.mk D z hz ∈ Projectivization.map f hf '' (L : Set (ℙ K V)) →
          z ∈ L.submodule.map f := by
      rintro z hz ⟨p, hpL, hpz⟩; induction p using Projectivization.ind with | h v hv =>
      obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff D _ _ _ hz).mp hpz
      have hz_eq : z = (↑c⁻¹ : D) • f v := by
        calc z = c⁻¹ • c • z := (inv_smul_smul c z).symm
        _ = (↑c⁻¹ : D) • f v := by rw [hc, Units.smul_def]
      exact hz_eq ▸ (L.submodule.map f).smul_mem (↑c⁻¹ : D)
        (Submodule.mem_map_of_mem ((mem_submodule_iff L hv).mpr hpL))
    obtain ⟨v, hvL, hfv⟩ :=
      Submodule.mem_map.mp ((L.submodule.map f).add_mem (hmem hx hxL) (hmem hy hyL))
    have hv : v ≠ 0 := by rintro rfl; exact hxy (hfv.symm.trans (map_zero f))
    exact ⟨Projectivization.mk K v hv, (mem_submodule_iff L hv).mp hvL,
      (Projectivization.mk_eq_mk_iff' D _ _ _ hxy).mpr ⟨1, by rw [one_smul, hfv]⟩⟩

/-- The carrier of `Subspace.map f hf L` equals the set-theoretic image under `map f hf`. -/
@[simp, grind =] theorem coe_map {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (L : Subspace K V) :
    (map f hf L : Set (ℙ D W)) = Projectivization.map f hf '' (L : Set (ℙ K V)) := by rfl

/-- Membership in `Subspace.map f hf L` holds iff the point is in the image of `L`. -/
theorem mem_map_iff {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (L : Subspace K V) {q : ℙ D W} :
    q ∈ map f hf L ↔ ∃ p ∈ L, Projectivization.map f hf p = q := by rfl

/-- `Subspace.map f hf L` coincides with `(L.submodule.map f).projectivization`. -/
theorem map_def {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (L : Subspace K V) :
    map f hf L = (L.submodule.map f).projectivization := by
  apply SetLike.ext; intro q; induction q using Projectivization.ind with | h w hw =>
  rw [mem_map_iff, Submodule.mk_mem_projectivization_iff, Submodule.mem_map]
  refine ⟨?_, fun ⟨v, hvL, hfv⟩ ↦ ?_⟩
  · rintro ⟨p, hpL, hpq⟩; induction p using Projectivization.ind with | h v hv =>
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff D _ _ _ hw).mp hpq
    obtain ⟨a, ha⟩ := RingHomSurjective.is_surjective (σ := σ) (↑c⁻¹ : D)
    exact ⟨a • v, L.submodule.smul_mem a ((mem_submodule_iff L hv).mpr hpL), by
      rw [f.map_smulₛₗ, ha, ← hc, ← Units.smul_def, inv_smul_smul]⟩
  · subst hfv; have hv : v ≠ 0 := by rintro rfl; exact hw (map_zero f)
    exact ⟨Projectivization.mk K v hv, (mem_submodule_iff L hv).mp hvL, rfl⟩

/-- The underlying `D`-submodule of `Subspace.map f hf L` is `L.submodule.map f`. -/
@[simp, grind =] theorem submodule_map {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (L : Subspace K V) :
    (map f hf L).submodule = L.submodule.map f := by rw [map_def, submodule.apply_symm_apply]

/-- Galois connection `f_*(L) ≤ N ↔ L ≤ f^*(N)` between projective subspace pushforward and
pullback along an injective semilinear map over a surjective ring homomorphism. -/
theorem map_le_iff_le_comap {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) {L : Subspace K V} {N : Subspace D W} :
    map f hf L ≤ N ↔ L ≤ comap f hf N := by
  rw [← submodule.map_rel_iff, submodule_map, Submodule.map_le_iff_le_comap, ← submodule_comap,
    submodule.map_rel_iff]

/-- Pushing forward the bottom projective subspace `⊥` yields `⊥`. -/
@[simp, grind =] theorem map_bot {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) : map f hf ⊥ = ⊥ :=
  submodule.injective <| by simp

/-- Pushing forward preserves binary joins of projective subspaces. -/
@[simp, grind =] theorem map_sup {σ : K →+* D} [RingHomSurjective σ] (f : V →ₛₗ[σ] W)
    (hf : Function.Injective f) (L M : Subspace K V) :
    map f hf (L ⊔ M) = map f hf L ⊔ map f hf M :=
  submodule.injective <| by simp [Submodule.map_sup]

/-- Pushing forward a projective subspace along the identity linear map leaves it unchanged. -/
@[simp] theorem map_id (hf : Function.Injective (LinearMap.id : V →ₗ[K] V)) (L : Subspace K V) :
    map (LinearMap.id : V →ₗ[K] V) hf L = L := by
  rw [← SetLike.coe_set_eq, coe_map, Projectivization.map_id, Set.image_id]

/-- Covariant composition law `(g ∘ f)_*(L) = g_*(f_*(L))` for projective subspace pushforwards. -/
theorem map_comp {σ : K →+* D} {τ : D →+* F} {γ : K →+* F}
    [RingHomSurjective σ] [RingHomSurjective τ] [RingHomSurjective γ] [RingHomCompTriple σ τ γ]
    (f : V →ₛₗ[σ] W) (hf : Function.Injective f) (g : W →ₛₗ[τ] U) (hg : Function.Injective g)
    (hgf : Function.Injective (g.comp f) := hg.comp hf) (L : Subspace K V) :
    map (g.comp f) hgf L = map g hg (map f hf L) := by
  rw [← SetLike.coe_set_eq, coe_map, coe_map, coe_map, Set.image_image]
  simp [Projectivization.map_comp f hf g hg hgf]

end SemilinearFunctoriality

section Grassmann

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Grassmann's dimension formula** for projective subspaces with finite-dimensional underlying
submodules: `finrank (L ⊔ M) + finrank (L ⊓ M) = finrank L + finrank M`. -/
theorem finrank_sup_add_finrank_inf_eq (L M : Subspace K V)
    [Module.Finite K L.submodule] [Module.Finite K M.submodule] :
    Module.finrank K (L ⊔ M).submodule + Module.finrank K (L ⊓ M).submodule =
      Module.finrank K L.submodule + Module.finrank K M.submodule := by
  rw [submodule_sup, submodule_inf]; exact Submodule.finrank_sup_add_finrank_inf_eq _ _

/-- **Projective codimension intersection**: in finite-dimensional `V`, any `L, M` satisfying
`finrank K V < finrank K L.submodule + finrank K M.submodule` have nonempty intersection. -/
theorem nonempty_inter_of_finrank_lt_add [FiniteDimensional K V] {L M : Subspace K V}
    (h : Module.finrank K V < Module.finrank K L.submodule + Module.finrank K M.submodule) :
    ((L : Set (ℙ K V)) ∩ M).Nonempty := by
  have hgrass := finrank_sup_add_finrank_inf_eq L M
  have hsup := Submodule.finrank_le (L ⊔ M).submodule
  have hpos : 0 < Module.finrank K (L ⊓ M).submodule := by omega
  obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := (L ⊓ M).submodule) (by intro hb; rw [hb, finrank_bot] at hpos; exact Nat.lt_irrefl 0 hpos)
  exact ⟨Projectivization.mk K v hv0, (mem_submodule_iff (L ⊓ M) hv0).mp hv⟩

end Grassmann

end Subspace

section JoinLineAndCollinear

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The underlying submodule of `joinLine p q` is `p.submodule ⊔ q.submodule`. -/
@[simp, grind =] theorem submodule_joinLine (p q : ℙ K V) :
    (joinLine p q).submodule = p.submodule ⊔ q.submodule := by
  rw [joinLine_eq_sup, Subspace.submodule_sup, Subspace.submodule_span_singleton,
    Subspace.submodule_span_singleton]

/-- The underlying `K`-submodule of any projective join `joinLine p q` is finite-dimensional. -/
instance instModuleFiniteSubmoduleJoinLine (p q : ℙ K V) :
    Module.Finite K (joinLine p q).submodule := by rw [submodule_joinLine]; infer_instance

/-- The underlying `K`-submodule of `joinLine p p` has dimension `1`. -/
theorem finrank_submodule_joinLine_self (p : ℙ K V) :
    Module.finrank K (joinLine p p).submodule = 1 := by
  rw [joinLine_self, Subspace.submodule_span_singleton, finrank_submodule]

/-- The underlying `K`-submodule of `joinLine p q` has dimension `2` if and only if `p ≠ q`. -/
theorem finrank_submodule_joinLine_eq_two_iff {p q : ℙ K V} :
    Module.finrank K (joinLine p q).submodule = 2 ↔ p ≠ q := by
  refine ⟨by rintro h rfl; rw [finrank_submodule_joinLine_self] at h; omega, fun hpq ↦ ?_⟩
  have hlt : p.submodule ⊓ q.submodule < p.submodule :=
    lt_of_le_of_ne inf_le_left fun heq ↦ hpq <| submodule_injective <|
      Submodule.eq_of_le_of_finrank_eq (inf_eq_left.mp heq)
        (p.finrank_submodule.trans q.finrank_submodule.symm)
  have hinf := p.finrank_submodule ▸ Submodule.finrank_lt_finrank_of_lt hlt
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq p.submodule q.submodule
  rw [← submodule_joinLine, p.finrank_submodule, q.finrank_submodule] at hsum; omega

/-- A subset `S ⊆ ℙ K V` is collinear iff `(Subspace.span S).submodule` is finite-dimensional of
`K`-dimension at most `2`. -/
theorem isCollinear_iff_span (S : Set (ℙ K V)) :
    IsCollinear S ↔
      Module.Finite K (Subspace.span S).submodule ∧
        Module.finrank K (Subspace.span S).submodule ≤ 2 := by
  rw [IsCollinear_iff]
  refine ⟨fun ⟨M, hMfin, hM2, hSM⟩ ↦ ?_,
    fun ⟨hfin, hle⟩ ↦ ⟨Subspace.span S, hfin, hle, Subspace.subset_span S⟩⟩
  have hle := Subspace.submodule.monotone (Subspace.span_le_subspace_iff.mpr hSM)
  exact ⟨Module.Finite.of_injective (Submodule.inclusion hle) (Submodule.inclusion_injective hle),
    (Submodule.finrank_mono hle).trans hM2⟩

end JoinLineAndCollinear

namespace Subspace

section HyperplaneInter

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- **Infinite-dimensional-safe hyperplane intersection**: without assuming `V` is
finite-dimensional, if `H : Submodule K V` has `finrank K (V ⧸ H) = 1` and `L : Subspace K V`
contains two distinct points `p ≠ q`, then `H.projectivization` and `L` intersect nontrivially. -/
theorem nonempty_inter_projectivization_of_finrank_quotient_eq_one {H : Submodule K V}
    {L : Subspace K V} {p q : ℙ K V} (hH : Module.finrank K (V ⧸ H) = 1)
    (hp : p ∈ L) (hq : q ∈ L) (hpq : p ≠ q) :
    ((H.projectivization : Set (ℙ K V)) ∩ L).Nonempty := by
  have : FiniteDimensional K (V ⧸ H) := Module.finite_of_finrank_eq_succ hH
  let P : Submodule K V := (joinLine p q).submodule
  have hPL : P ≤ L.submodule := submodule.monotone (joinLine_le_iff.mpr ⟨hp, hq⟩)
  have hP2 : Module.finrank K P = 2 := finrank_submodule_joinLine_eq_two_iff.mpr hpq
  let f : P →ₗ[K] V ⧸ H := H.mkQ.comp P.subtype
  have hrn := LinearMap.finrank_range_add_finrank_ker f
  have hrange : Module.finrank K (LinearMap.range f) ≤ 1 :=
    hH ▸ Submodule.finrank_le (LinearMap.range f)
  have hker_pos : 0 < Module.finrank K (LinearMap.ker f) := by omega
  obtain ⟨x, hxker, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
    (p := LinearMap.ker f) (by intro hb; rw [hb, finrank_bot] at hker_pos; omega)
  have hv0 : (x : V) ≠ 0 := Subtype.coe_injective.ne hx0
  have hvH : (x : V) ∈ H := by
    rwa [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.coe_subtype, ← LinearMap.mem_ker,
      Submodule.ker_mkQ] at hxker
  exact ⟨Projectivization.mk K (x : V) hv0, (Submodule.mk_mem_projectivization_iff H hv0).mpr hvH,
    (mem_submodule_iff L hv0).mp (hPL x.property)⟩

end HyperplaneInter

end Subspace

section VeblenYoung

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

private lemma mem_joinLine_mk_decomp {v w u : V} (hv : v ≠ 0) (hw : w ≠ 0) (hu : u ≠ 0)
    (h : mk K u hu ∈ joinLine (mk K v hv) (mk K w hw)) :
    ∃ α β : K, α • v + β • w = u := by
  obtain ⟨va, hva, wb, hwb, rfl⟩ := Submodule.mem_sup.mp <| by
    simpa only [submodule_joinLine, submodule_mk] using (Subspace.mem_submodule_iff _ hu).mpr h
  obtain ⟨α, rfl⟩ := Submodule.mem_span_singleton.mp hva
  obtain ⟨β, rfl⟩ := Submodule.mem_span_singleton.mp hwb
  exact ⟨α, β, rfl⟩

private lemma mk_sub_mem_joinLine {x y : V} (hx : x ≠ 0) (hy : y ≠ 0) (α γ : K)
    (hw : α • x - γ • y ≠ 0) :
    mk K (α • x - γ • y) hw ∈ joinLine (mk K x hx) (mk K y hy) := by
  rw [← Subspace.mem_submodule_iff _ hw, submodule_joinLine, submodule_mk, submodule_mk]
  exact Submodule.sub_mem _
    (Submodule.mem_sup_left (Submodule.smul_mem _ α (Submodule.mem_span_singleton_self x)))
    (Submodule.mem_sup_right (Submodule.smul_mem _ γ (Submodule.mem_span_singleton_self y)))

/-- **Veblen–Young (Pasch) incidence axiom**: over any division ring `K`, if `a ≠ c` and a point
`p ≠ b` lies on both `joinLine a b` and `joinLine c d`, then `joinLine a c` and `joinLine b d`
intersect (generalizing the classical condition `p ∉ {a, b, c, d}`). -/
theorem veblen_young {a b c d p : ℙ K V} (hac : a ≠ c)
    (hpab : p ∈ joinLine a b) (hpcd : p ∈ joinLine c d) (hpb : p ≠ b) :
    ((joinLine a c : Set (ℙ K V)) ∩ joinLine b d).Nonempty := by
  induction a using ind with | h va hva => induction b using ind with | h vb hvb =>
  induction c using ind with | h vc hvc => induction d using ind with | h vd hvd =>
  induction p using ind with | h vp hvp =>
  obtain ⟨α, β, hαβ⟩ := mem_joinLine_mk_decomp hva hvb hvp hpab
  obtain ⟨γ, δ, hγδ⟩ := mem_joinLine_mk_decomp hvc hvd hvp hpcd
  have hα : α ≠ 0 := by
    rintro rfl; rw [zero_smul, zero_add] at hαβ
    exact hpb ((mk_eq_mk_iff' K vp vb hvp hvb).mpr ⟨β, hαβ⟩)
  have hw_eq : α • va - γ • vc = δ • vd - β • vb := by
    have hsum : α • va + β • vb = δ • vd + γ • vc := by rw [hαβ, ← hγδ, add_comm]
    calc α • va - γ • vc = (α • va + β • vb) - β • vb - γ • vc := by rw [add_sub_cancel_right]
    _ = (δ • vd + γ • vc - γ • vc) - β • vb := by rw [hsum, sub_right_comm]
    _ = δ • vd - β • vb := by rw [add_sub_cancel_right]
  have hw0 : α • va - γ • vc ≠ 0 := fun hwz ↦ hac <| (mk_eq_mk_iff' K va vc hva hvc).mpr
    ⟨α⁻¹ * γ, by rw [mul_smul, ← sub_eq_zero.mp hwz, inv_smul_smul₀ hα]⟩
  have hw0' : δ • vd - β • vb ≠ 0 := hw_eq ▸ hw0
  have hw_bd : mk K (α • va - γ • vc) hw0 ∈ joinLine (mk K vb hvb) (mk K vd hvd) := by
    rw [joinLine_comm, show mk K (α • va - γ • vc) hw0 = mk K (δ • vd - β • vb) hw0' from
      (mk_eq_mk_iff' K _ _ hw0 hw0').mpr ⟨1, by rw [one_smul, hw_eq]⟩]
    exact mk_sub_mem_joinLine hvd hvb δ β hw0'
  exact ⟨mk K (α • va - γ • vc) hw0, mk_sub_mem_joinLine hva hvc α γ hw0, hw_bd⟩

end VeblenYoung

section LinearProjectionGeometry

variable {K V W : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]
variable [AddCommGroup W] [Module K W]

/-- Two points `x, y` in `linearProjectionDomain G` have the same projective linear projection iff
`x.submodule ⊔ LinearMap.ker G = y.submodule ⊔ LinearMap.ker G`. -/
theorem linearProjection_eq_iff_submodule_sup_eq [Nonempty (ℙ K W)] {G : V →ₗ[K] W}
    {x y : ℙ K V} (hx : x ∈ linearProjectionDomain G) (hy : y ∈ linearProjectionDomain G) :
    linearProjection G x = linearProjection G y ↔
      x.submodule ⊔ LinearMap.ker G = y.submodule ⊔ LinearMap.ker G := by
  induction x using ind with | h v hv => induction y using ind with | h w hw =>
  have hvG : G v ≠ 0 := (mk_mem_linearProjectionDomain_iff G hv).mp hx
  have hwG : G w ≠ 0 := (mk_mem_linearProjectionDomain_iff G hw).mp hy
  rw [linearProjection_mk G hv hvG, linearProjection_mk G hw hwG, mk_eq_mk_iff, submodule_mk,
    submodule_mk]
  refine ⟨fun ⟨c, hc⟩ ↦ ?_, fun heq ↦ ?_⟩
  · have hmem : ∀ (u z : V) (a : K), G u = a • G z → u ∈ (K ∙ z) ⊔ LinearMap.ker G :=
      fun u z a hG ↦ by
        rw [← add_sub_cancel (a • z) u]
        exact Submodule.add_mem _
          (Submodule.mem_sup_left (Submodule.smul_mem _ a (Submodule.mem_span_singleton_self z)))
          (Submodule.mem_sup_right (by rw [LinearMap.mem_ker, map_sub, map_smul, hG, sub_self]))
    have hwv : G w = (↑c⁻¹ : K) • G v := by rw [← hc, ← Units.smul_def, inv_smul_smul]
    exact le_antisymm
      (sup_le ((Submodule.span_singleton_le_iff_mem v _).mpr
        (hmem v w (c : K) (by rw [← Units.smul_def, hc]))) le_sup_right)
      (sup_le ((Submodule.span_singleton_le_iff_mem w _).mpr
        (hmem w v (↑c⁻¹ : K) hwv)) le_sup_right)
  · obtain ⟨u₁, hu₁, u₂, hu₂, rfl⟩ := Submodule.mem_sup.mp
      (heq ▸ Submodule.mem_sup_left (Submodule.mem_span_singleton_self v))
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
    have hGc : c • G w = G (c • w + u₂) := by
      rw [map_add, map_smul, LinearMap.mem_ker.mp hu₂, add_zero]
    exact ⟨Units.mk0 c (by rintro rfl; rw [zero_smul] at hGc; exact hvG hGc.symm), hGc⟩

/-- Projective subspace join characterization of the fibers of `linearProjection G` on
`linearProjectionDomain G`. -/
theorem linearProjection_eq_iff_span_sup_eq [Nonempty (ℙ K W)] {G : V →ₗ[K] W}
    {x y : ℙ K V} (hx : x ∈ linearProjectionDomain G) (hy : y ∈ linearProjectionDomain G) :
    linearProjection G x = linearProjection G y ↔
      Subspace.span {x} ⊔ (LinearMap.ker G).projectivization =
        Subspace.span {y} ⊔ (LinearMap.ker G).projectivization := by
  rw [linearProjection_eq_iff_submodule_sup_eq hx hy, ← Subspace.submodule.injective.eq_iff,
    Subspace.submodule_sup, Subspace.submodule_sup, Subspace.submodule_span_singleton,
    Subspace.submodule_span_singleton, Subspace.submodule.apply_symm_apply]

/-- On `linearProjectionDomain G`, the image of `linearProjection G` is
`((LinearMap.range G).projectivization : Set (ℙ K W))`. -/
@[simp] theorem image_linearProjection_linearProjectionDomain [Nonempty (ℙ K W)] (G : V →ₗ[K] W) :
    linearProjection G '' linearProjectionDomain G =
      ((LinearMap.range G).projectivization : Set (ℙ K W)) := by
  ext q; constructor
  · rintro ⟨p, hp, rfl⟩; induction p using ind with | h v hv =>
    have hvG : G v ≠ 0 := (mk_mem_linearProjectionDomain_iff G hv).mp hp
    rw [linearProjection_mk G hv hvG]
    exact (Submodule.mk_mem_projectivization_iff (LinearMap.range G) hvG).mpr ⟨v, rfl⟩
  · intro hq; induction q using ind with | h w hw =>
    obtain ⟨v, rfl⟩ := (Submodule.mk_mem_projectivization_iff (LinearMap.range G) hw).mp hq
    have hv : v ≠ 0 := by rintro rfl; exact hw (map_zero G)
    exact ⟨mk K v hv, (mk_mem_linearProjectionDomain_iff G hv).mpr hw, linearProjection_mk G hv hw⟩

/-- When `G : V →ₗ[K] W` is surjective, `linearProjection G` maps `linearProjectionDomain G` onto
`Set.univ`. -/
theorem image_linearProjection_linearProjectionDomain_of_surjective [Nonempty (ℙ K W)]
    {G : V →ₗ[K] W} (hG : Function.Surjective G) :
    linearProjection G '' linearProjectionDomain G = Set.univ := by
  rw [image_linearProjection_linearProjectionDomain, LinearMap.range_eq_top.mpr hG,
    Submodule.projectivization.map_top, Subspace.coe_top]

/-- For any `K`-submodule `C ≤ V` disjoint from `LinearMap.ker G`, its projectivization lies inside
`linearProjectionDomain G`. -/
theorem projectivization_subset_linearProjectionDomain_of_disjoint {G : V →ₗ[K] W}
    {C : Submodule K V} (hC : Disjoint (LinearMap.ker G) C) :
    (C.projectivization : Set (ℙ K V)) ⊆ linearProjectionDomain G := by
  intro x hx; induction x using ind with | h v hv =>
  exact (mk_mem_linearProjectionDomain_iff G hv).mpr fun hvG ↦
    hv (hC.le_bot ⟨hvG, (Submodule.mk_mem_projectivization_iff C hv).mp hx⟩)

/-- For any `K`-submodule `C ≤ V` complementary to `LinearMap.ker G`, its projectivization lies
inside `linearProjectionDomain G`. -/
theorem projectivization_subset_linearProjectionDomain {G : V →ₗ[K] W}
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) :
    (C.projectivization : Set (ℙ K V)) ⊆ linearProjectionDomain G :=
  projectivization_subset_linearProjectionDomain_of_disjoint hC.disjoint

private noncomputable def complRangeLinearEquiv (G : V →ₗ[K] W) {C : Submodule K V}
    (hC : IsCompl (LinearMap.ker G) C) : C ≃ₗ[K] LinearMap.range G :=
  (Submodule.quotientEquivOfIsCompl (LinearMap.ker G) C hC).symm.trans G.quotKerEquivRange

private lemma rep_mem_of_mem_projectivization {M : Type*} [AddCommGroup M] [Module K M]
    {U : Submodule K M} {p : ℙ K M} (hp : p ∈ U.projectivization) : p.rep ∈ U :=
  (Submodule.mk_mem_projectivization_iff U p.rep_ne_zero).mp (by rwa [p.mk_rep])

private noncomputable def linearProjectionComplInv (G : V →ₗ[K] W) {C : Submodule K V}
    (hC : IsCompl (LinearMap.ker G) C)
    (y : (LinearMap.range G).projectivization) : C.projectivization :=
  let wy : LinearMap.range G := ⟨y.val.rep, rep_mem_of_mem_projectivization y.property⟩
  let c : C := (complRangeLinearEquiv G hC).symm wy
  have hwy : wy ≠ 0 := fun h ↦ y.val.rep_ne_zero (congr_arg Subtype.val h)
  have hc0 : c ≠ 0 := fun hc ↦ hwy <| by
    simpa only [c, LinearEquiv.apply_symm_apply, map_zero] using
      congr_arg (complRangeLinearEquiv G hC) hc
  have hcV : (c : V) ≠ 0 := Subtype.coe_injective.ne hc0
  ⟨mk K (c : V) hcV, (Submodule.mk_mem_projectivization_iff C hcV).mpr c.property⟩

/-- Given `C : Submodule K V` complementary to `LinearMap.ker G`, `linearProjection G` restricts to
an equivalence `C.projectivization ≃ (LinearMap.range G).projectivization`. -/
noncomputable def linearProjectionComplEquiv [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) :
    C.projectivization ≃ (LinearMap.range G).projectivization where
  toFun x :=
    ⟨linearProjection G x.val, SetLike.mem_coe.mp <|
      image_linearProjection_linearProjectionDomain G ▸
        ⟨x.val, projectivization_subset_linearProjectionDomain hC x.property, rfl⟩⟩
  invFun := linearProjectionComplInv G hC
  left_inv x := by
    rcases x with ⟨x, hx⟩; induction x using ind with | h v hv =>
    apply Subtype.ext; dsimp only [linearProjectionComplInv]
    have hvC : v ∈ C := (Submodule.mk_mem_projectivization_iff C hv).mp hx
    have hvG : G v ≠ 0 := (mk_mem_linearProjectionDomain_iff G hv).mp
      (projectivization_subset_linearProjectionDomain hC hx)
    obtain ⟨a, ha⟩ := exists_smul_eq_mk_rep K (G v) hvG
    have hrep : (linearProjection G (mk K v hv)).rep = (a : K) • G v := by
      simpa only [linearProjection_mk G hv hvG, Units.smul_def] using ha.symm
    have hq_mem : linearProjection G (mk K v hv) ∈ (LinearMap.range G).projectivization :=
      SetLike.mem_coe.mp <| image_linearProjection_linearProjectionDomain G ▸
        ⟨mk K v hv, (mk_mem_linearProjectionDomain_iff G hv).mpr hvG, rfl⟩
    have hc_eq :
        (complRangeLinearEquiv G hC).symm
          ⟨(linearProjection G (mk K v hv)).rep, rep_mem_of_mem_projectivization hq_mem⟩ =
          (a : K) • (⟨v, hvC⟩ : C) := by
      rw [show (⟨(linearProjection G (mk K v hv)).rep, rep_mem_of_mem_projectivization hq_mem⟩ :
            LinearMap.range G) = (a : K) • ⟨G v, ⟨v, rfl⟩⟩ from Subtype.ext hrep, map_smul]
      exact congr_arg ((a : K) • ·) ((complRangeLinearEquiv G hC).symm_apply_eq.mpr rfl)
    have hcV :
        (((complRangeLinearEquiv G hC).symm
          ⟨(linearProjection G (mk K v hv)).rep, rep_mem_of_mem_projectivization hq_mem⟩ : C) : V) =
          (a : K) • v := by
      simpa only [SetLike.val_smul] using congr_arg Subtype.val hc_eq
    exact (mk_eq_mk_iff K _ _ _ hv).mpr ⟨a, by rw [Units.smul_def, hcV]⟩
  right_inv y := by
    rcases y with ⟨y, hy⟩; apply Subtype.ext; dsimp only [linearProjectionComplInv]
    set wy : LinearMap.range G := ⟨y.rep, rep_mem_of_mem_projectivization hy⟩
    set c : C := (complRangeLinearEquiv G hC).symm wy
    have hGc : G (c : V) = y.rep :=
      congr_arg Subtype.val ((complRangeLinearEquiv G hC).apply_symm_apply wy)
    have hcG : G (c : V) ≠ 0 := hGc.symm ▸ y.rep_ne_zero
    rw [linearProjection_mk G _ hcG]; conv_rhs => rw [← y.mk_rep]
    exact (mk_eq_mk_iff' K _ _ hcG y.rep_ne_zero).mpr ⟨1, by rw [one_smul, hGc]⟩

/-- Evaluating `linearProjectionComplEquiv G hC` on `x` computes `linearProjection G x`. -/
@[simp] theorem coe_linearProjectionComplEquiv_apply [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) (x : C.projectivization) :
    (linearProjectionComplEquiv G hC x : ℙ K W) = linearProjection G x := by rfl

/-- Applying `linearProjection G` to `(linearProjectionComplEquiv G hC).symm y` recovers `y`. -/
@[simp] theorem linearProjection_linearProjectionComplEquiv_symm [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C)
    (y : (LinearMap.range G).projectivization) :
    linearProjection G ((linearProjectionComplEquiv G hC).symm y) = y :=
  congr_arg Subtype.val ((linearProjectionComplEquiv G hC).apply_symm_apply y)

/-- Evaluating `(linearProjectionComplEquiv G hC).symm` at `[G v]` for `v ∈ C \ {0}` gives `[v]`. -/
theorem linearProjectionComplEquiv_symm_mk [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) {v : V} (hv : v ≠ 0)
    (hvC : v ∈ C) (hvG : G v ≠ 0) :
    (linearProjectionComplEquiv G hC).symm
      ⟨mk K (G v) hvG, (Submodule.mk_mem_projectivization_iff _ hvG).mpr ⟨v, rfl⟩⟩ =
      ⟨mk K v hv, (Submodule.mk_mem_projectivization_iff C hv).mpr hvC⟩ := by
  apply (linearProjectionComplEquiv G hC).injective; rw [Equiv.apply_symm_apply]
  exact Subtype.ext (linearProjection_mk G hv hvG).symm

/-- When `G : V →ₗ[K] W` is surjective and `C ≤ V` is complementary to `LinearMap.ker G`,
`linearProjection G` restricts to `C.projectivization ≃ ℙ K W`. -/
noncomputable def linearProjectionComplEquivOfSurjective [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) (hG : Function.Surjective G) :
    C.projectivization ≃ ℙ K W where
  toFun x := linearProjection G x.val
  invFun y := (linearProjectionComplEquiv G hC).symm ⟨y, SetLike.mem_coe.mp <| by
    have htop : ((LinearMap.range G).projectivization : Set (ℙ K W)) = Set.univ := by
      rw [LinearMap.range_eq_top.mpr hG, Submodule.projectivization.map_top, Subspace.coe_top]
    exact htop ▸ Set.mem_univ y⟩
  left_inv x := (linearProjectionComplEquiv G hC).symm_apply_apply x
  right_inv y := linearProjection_linearProjectionComplEquiv_symm G hC ⟨y, _⟩

/-- Evaluating `linearProjectionComplEquivOfSurjective G hC hG` on `x` computes
`linearProjection G x`. -/
@[simp] theorem linearProjectionComplEquivOfSurjective_apply [Nonempty (ℙ K W)] (G : V →ₗ[K] W)
    {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C) (hG : Function.Surjective G)
    (x : C.projectivization) :
    linearProjectionComplEquivOfSurjective G hC hG x = linearProjection G x := by rfl

/-- Applying `linearProjection G` to `(linearProjectionComplEquivOfSurjective G hC hG).symm y`
recovers `y`. -/
@[simp] theorem linearProjection_linearProjectionComplEquivOfSurjective_symm [Nonempty (ℙ K W)]
    (G : V →ₗ[K] W) {C : Submodule K V} (hC : IsCompl (LinearMap.ker G) C)
    (hG : Function.Surjective G) (y : ℙ K W) :
    linearProjection G ((linearProjectionComplEquivOfSurjective G hC hG).symm y) = y :=
  (linearProjectionComplEquivOfSurjective G hC hG).apply_symm_apply y

end LinearProjectionGeometry

namespace Subspace

section ProjectiveDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- The dual projective annihilator `L^⊥ ⊆ ℙ K (Module.Dual K V)` of `L : Subspace K V`. -/
def dualAnnihilator (L : Subspace K V) : Subspace K (Module.Dual K V) :=
  L.submodule.dualAnnihilator.projectivization

/-- Definitional unfolding of `Projectivization.Subspace.dualAnnihilator`. -/
theorem dualAnnihilator_def (L : Subspace K V) :
    L.dualAnnihilator = L.submodule.dualAnnihilator.projectivization := by rfl

/-- The underlying `K`-submodule of `L.dualAnnihilator` is `L.submodule.dualAnnihilator`. -/
@[simp, grind =] theorem submodule_dualAnnihilator (L : Subspace K V) :
    L.dualAnnihilator.submodule = L.submodule.dualAnnihilator := submodule.apply_symm_apply _

/-- The primal projective coannihilator `^⊥ Λ ⊆ ℙ K V` of `Λ : Subspace K (Module.Dual K V)`. -/
def dualCoannihilator (Λ : Subspace K (Module.Dual K V)) : Subspace K V :=
  Λ.submodule.dualCoannihilator.projectivization

/-- Definitional unfolding of `Projectivization.Subspace.dualCoannihilator`. -/
theorem dualCoannihilator_def (Λ : Subspace K (Module.Dual K V)) :
    Λ.dualCoannihilator = Λ.submodule.dualCoannihilator.projectivization := by rfl

/-- The underlying `K`-submodule of `Λ.dualCoannihilator` is `Λ.submodule.dualCoannihilator`. -/
@[simp, grind =] theorem submodule_dualCoannihilator (Λ : Subspace K (Module.Dual K V)) :
    Λ.dualCoannihilator.submodule = Λ.submodule.dualCoannihilator := submodule.apply_symm_apply _

/-- A point `q ∈ ℙ K (Module.Dual K V)` lies in `L.dualAnnihilator` iff every linear form in
`q.submodule` vanishes on `L.submodule`. -/
@[simp, grind =] theorem mem_dualAnnihilator_iff {L : Subspace K V} {q : ℙ K (Module.Dual K V)} :
    q ∈ L.dualAnnihilator ↔ ∀ φ ∈ q.submodule, ∀ v ∈ L.submodule, φ v = 0 := by
  rw [dualAnnihilator_def, Submodule.mem_projectivization_iff_submodule_le]
  exact ⟨fun h φ hφ ↦ (Submodule.mem_dualAnnihilator φ).mp (h hφ),
    fun h φ hφ ↦ (Submodule.mem_dualAnnihilator φ).mpr (h φ hφ)⟩

/-- Homogeneous-representative criterion for membership in `L.dualAnnihilator`. -/
theorem mk_mem_dualAnnihilator_iff {L : Subspace K V} {φ : Module.Dual K V} (hφ : φ ≠ 0) :
    Projectivization.mk K φ hφ ∈ L.dualAnnihilator ↔ ∀ v ∈ L.submodule, φ v = 0 := by
  rw [dualAnnihilator_def, Submodule.mk_mem_projectivization_iff, Submodule.mem_dualAnnihilator]

/-- A point `p ∈ ℙ K V` lies in `Λ.dualCoannihilator` iff every vector in `p.submodule` is
annihilated by all linear forms in `Λ.submodule`. -/
@[simp, grind =] theorem mem_dualCoannihilator_iff {Λ : Subspace K (Module.Dual K V)} {p : ℙ K V} :
    p ∈ Λ.dualCoannihilator ↔ ∀ v ∈ p.submodule, ∀ φ ∈ Λ.submodule, φ v = 0 := by
  rw [dualCoannihilator_def, Submodule.mem_projectivization_iff_submodule_le]
  exact ⟨fun h v hv ↦ (Submodule.mem_dualCoannihilator v).mp (h hv),
    fun h v hv ↦ (Submodule.mem_dualCoannihilator v).mpr (h v hv)⟩

/-- Homogeneous-representative criterion for membership in `Λ.dualCoannihilator`. -/
theorem mk_mem_dualCoannihilator_iff {Λ : Subspace K (Module.Dual K V)} {v : V} (hv : v ≠ 0) :
    Projectivization.mk K v hv ∈ Λ.dualCoannihilator ↔ ∀ φ ∈ Λ.submodule, φ v = 0 := by
  rw [dualCoannihilator_def, Submodule.mk_mem_projectivization_iff,
    Submodule.mem_dualCoannihilator]

/-- Unconditional double-annihilator recovery `^⊥(L^⊥) = L` over any field `K`. -/
@[simp, grind =] theorem dualCoannihilator_dualAnnihilator (L : Subspace K V) :
    L.dualAnnihilator.dualCoannihilator = L := by
  apply submodule.injective
  rw [submodule_dualCoannihilator, submodule_dualAnnihilator,
    _root_.Subspace.dualAnnihilator_dualCoannihilator_eq]

/-- `Subspace.dualAnnihilator` is injective on `Subspace K V` over any field `K`. -/
theorem dualAnnihilator_injective : Function.Injective (dualAnnihilator (K := K) (V := V)) :=
  Function.LeftInverse.injective dualCoannihilator_dualAnnihilator

/-- Two projective subspaces have the same projective annihilator if and only if they are equal. -/
@[simp, grind =] theorem dualAnnihilator_inj {L M : Subspace K V} :
    L.dualAnnihilator = M.dualAnnihilator ↔ L = M := dualAnnihilator_injective.eq_iff

/-- `Subspace.dualAnnihilator` reverses and reflects inclusion on `Subspace K V`. -/
theorem dualAnnihilator_le_dualAnnihilator_iff {L M : Subspace K V} :
    L.dualAnnihilator ≤ M.dualAnnihilator ↔ M ≤ L := by
  rw [← submodule.map_rel_iff, submodule_dualAnnihilator, submodule_dualAnnihilator,
    _root_.Subspace.dualAnnihilator_le_dualAnnihilator_iff, submodule.map_rel_iff]

/-- `(⨆ i, L i).dualAnnihilator = ⨅ i, (L i).dualAnnihilator` over any field `K`. -/
theorem dualAnnihilator_iSup {ι : Sort*} (L : ι → Subspace K V) :
    (⨆ i, L i).dualAnnihilator = ⨅ i, (L i).dualAnnihilator := by
  apply submodule.injective
  rw [submodule_dualAnnihilator, submodule_iSup, submodule_iInf, Submodule.dualAnnihilator_iSup_eq]
  simp_rw [submodule_dualAnnihilator]

/-- The projective annihilator of a binary join is the meet of the projective annihilators. -/
@[simp, grind =] theorem dualAnnihilator_sup (L M : Subspace K V) :
    (L ⊔ M).dualAnnihilator = L.dualAnnihilator ⊓ M.dualAnnihilator :=
  submodule.injective <| by simp [Submodule.dualAnnihilator_sup_eq]

/-- Over any field `K`, `(L ⊓ M).dualAnnihilator = L.dualAnnihilator ⊔ M.dualAnnihilator`. -/
@[simp, grind =] theorem dualAnnihilator_inf (L M : Subspace K V) :
    (L ⊓ M).dualAnnihilator = L.dualAnnihilator ⊔ M.dualAnnihilator :=
  submodule.injective <| by simp [_root_.Subspace.dualAnnihilator_inf_eq]

/-- The projective annihilator of `⊥` is `⊤`. -/
@[simp, grind =] theorem dualAnnihilator_bot : (⊥ : Subspace K V).dualAnnihilator = ⊤ :=
  submodule.injective <| by simp

/-- The projective annihilator of `⊤` is `⊥`. -/
@[simp, grind =] theorem dualAnnihilator_top : (⊤ : Subspace K V).dualAnnihilator = ⊥ :=
  submodule.injective <| by simp

/-- The projective coannihilator of `⊥` is `⊤`. -/
@[simp, grind =] theorem dualCoannihilator_bot :
    (⊥ : Subspace K (Module.Dual K V)).dualCoannihilator = ⊤ :=
  submodule.injective <| by simp

/-- The projective coannihilator of `⊤` is `⊥`. -/
@[simp, grind =] theorem dualCoannihilator_top :
    (⊤ : Subspace K (Module.Dual K V)).dualCoannihilator = ⊥ :=
  submodule.injective <| by simp

/-- Double annihilation `(^⊥ Λ)^⊥ = Λ` whenever `Λ.submodule` is finite-dimensional. -/
theorem dualAnnihilator_dualCoannihilator_of_finite (Λ : Subspace K (Module.Dual K V))
    [Module.Finite K Λ.submodule] : Λ.dualCoannihilator.dualAnnihilator = Λ :=
  submodule.injective <| by simp [_root_.Subspace.dualCoannihilator_dualAnnihilator_eq]

end ProjectiveDuality

section FiniteDimensionalDuality

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

/-- Double annihilation `(^⊥ Λ)^⊥ = Λ` on `Subspace K (Module.Dual K V)` in finite dimensions. -/
@[simp, grind =] theorem dualAnnihilator_dualCoannihilator (Λ : Subspace K (Module.Dual K V)) :
    Λ.dualCoannihilator.dualAnnihilator = Λ := dualAnnihilator_dualCoannihilator_of_finite Λ

/-- **Projective duality order isomorphism**: for finite-dimensional `V`, `dualAnnihilator` and
`dualCoannihilator` form mutually inverse antitone lattice isomorphisms
`Subspace K V ≃o (Subspace K (Module.Dual K V))ᵒᵈ`. -/
def dualAnnihilatorOrderIso : Subspace K V ≃o (Subspace K (Module.Dual K V))ᵒᵈ where
  toFun := OrderDual.toDual ∘ dualAnnihilator
  invFun := dualCoannihilator ∘ OrderDual.ofDual
  left_inv := dualCoannihilator_dualAnnihilator
  right_inv := fun Λ ↦
    OrderDual.toDual_inj.mpr (dualAnnihilator_dualCoannihilator (OrderDual.ofDual Λ))
  map_rel_iff' := dualAnnihilator_le_dualAnnihilator_iff

/-- Definitional unfolding of the forward map of `dualAnnihilatorOrderIso`. -/
theorem dualAnnihilatorOrderIso_def :
    (dualAnnihilatorOrderIso (K := K) (V := V) :
      Subspace K V → (Subspace K (Module.Dual K V))ᵒᵈ) = OrderDual.toDual ∘ dualAnnihilator := by
  ext L; rfl

/-- Evaluating `dualAnnihilatorOrderIso` sends `L` to `OrderDual.toDual L.dualAnnihilator`. -/
@[simp, grind =] theorem dualAnnihilatorOrderIso_apply (L : Subspace K V) :
    dualAnnihilatorOrderIso L = OrderDual.toDual L.dualAnnihilator := by rfl

/-- Evaluating `dualAnnihilatorOrderIso.symm` sends `Λ` to
`(OrderDual.ofDual Λ).dualCoannihilator`. -/
@[simp, grind =] theorem dualAnnihilatorOrderIso_symm_apply
    (Λ : (Subspace K (Module.Dual K V))ᵒᵈ) :
    dualAnnihilatorOrderIso.symm Λ = (OrderDual.ofDual Λ).dualCoannihilator := by rfl

/-- Complementary dimension identity:
`finrank K L.submodule + finrank K L.dualAnnihilator.submodule = finrank K V`. -/
theorem finrank_submodule_add_finrank_dualAnnihilator (L : Subspace K V) :
    Module.finrank K L.submodule + Module.finrank K L.dualAnnihilator.submodule =
      Module.finrank K V := by
  rw [submodule_dualAnnihilator, _root_.Subspace.finrank_add_finrank_dualAnnihilator_eq]

/-- Dual complementary dimension identity:
`finrank K Λ.submodule + finrank K Λ.dualCoannihilator.submodule = finrank K V`. -/
theorem finrank_submodule_add_finrank_dualCoannihilator (Λ : Subspace K (Module.Dual K V)) :
    Module.finrank K Λ.submodule + Module.finrank K Λ.dualCoannihilator.submodule =
      Module.finrank K V := by
  rw [submodule_dualCoannihilator, _root_.Subspace.finrank_add_finrank_dualCoannihilator_eq]

end FiniteDimensionalDuality

end Subspace

section RationalWitnesses

private lemma stdBasis_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    (Pi.single i (1 : ℚ) : Fin (n + 1) → ℚ) ≠ 0 := by intro h; have hi := congr_fun h i; simp at hi

private def stdBasisPoint {n : ℕ} (i : Fin (n + 1)) : ℙ ℚ (Fin (n + 1) → ℚ) :=
  mk ℚ (Pi.single i 1) (stdBasis_ne_zero i)

private lemma stdBasisPoint_ne_of_ne {n : ℕ} {i j : Fin (n + 1)} (hij : i ≠ j) :
    stdBasisPoint i ≠ stdBasisPoint j := by
  dsimp only [stdBasisPoint]; intro heq
  obtain ⟨c, hc⟩ := (mk_eq_mk_iff' ℚ _ _ _ _).mp heq
  have hi := congr_fun hc i; simp [Pi.single_eq_of_ne hij] at hi

private lemma coordProj_ne_zero {n : ℕ} (i : Fin (n + 1)) :
    (LinearMap.proj i : Module.Dual ℚ (Fin (n + 1) → ℚ)) ≠ 0 := by
  intro h; have hi := LinearMap.congr_fun h (Pi.single i 1); simp at hi

private lemma mk_ne_stdBasisPoint_of_apply_ne_zero {n : ℕ} {v : Fin (n + 1) → ℚ} (hv : v ≠ 0)
    {i j : Fin (n + 1)} (hij : j ≠ i) (hvj : v j ≠ 0) :
    mk ℚ v hv ≠ stdBasisPoint i := by
  dsimp only [stdBasisPoint]; intro heq
  obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℚ _ _ hv (stdBasis_ne_zero i)).mp heq
  have hj := congr_fun ht j; simp [Pi.single_eq_of_ne hij] at hj; exact hvj hj.symm

/-- Positive intersection witness in `ℙ ℚ (Fin 3 → ℚ)`: the distinct coordinate lines `e₀ ∨ e₁`
and `e₁ ∨ e₂` (`finrank = 2`) meet at `[e₁]`. -/
theorem exists_joinLine_inter_nonempty_fin_three_rat :
    ∃ L M : Subspace ℚ (Fin 3 → ℚ),
      Module.finrank ℚ L.submodule = 2 ∧ Module.finrank ℚ M.submodule = 2 ∧
      L ≠ M ∧ ((L : Set (ℙ ℚ (Fin 3 → ℚ))) ∩ M).Nonempty := by
  refine ⟨joinLine (stdBasisPoint 0) (stdBasisPoint 1),
    joinLine (stdBasisPoint 1) (stdBasisPoint 2),
    finrank_submodule_joinLine_eq_two_iff.mpr (stdBasisPoint_ne_of_ne (by decide)),
    finrank_submodule_joinLine_eq_two_iff.mpr (stdBasisPoint_ne_of_ne (by decide)),
    ?_, ⟨stdBasisPoint 1, mem_joinLine_right _ _, mem_joinLine_left _ _⟩⟩
  intro hLM
  have h0M : stdBasisPoint (0 : Fin 3) ∈ joinLine (stdBasisPoint 1) (stdBasisPoint 2) :=
    hLM ▸ mem_joinLine_left _ _
  dsimp only [stdBasisPoint] at h0M
  rw [← Subspace.mem_submodule_iff _ (stdBasis_ne_zero 0), submodule_joinLine, submodule_mk,
    submodule_mk, Submodule.mem_sup] at h0M
  obtain ⟨u, hu, v, hv, huv⟩ := h0M
  obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hu
  obtain ⟨b, rfl⟩ := Submodule.mem_span_singleton.mp hv
  have h0 := congr_fun huv 0; simp at h0

/-- Skew-line separation witness in `ℙ ℚ (Fin 4 → ℚ)`: the coordinate lines `e₀ ∨ e₁` and
`e₂ ∨ e₃` (`finrank = 2`) have empty intersection. -/
theorem exists_joinLine_inter_eq_empty_fin_four_rat :
    ∃ L M : Subspace ℚ (Fin 4 → ℚ),
      Module.finrank ℚ L.submodule = 2 ∧ Module.finrank ℚ M.submodule = 2 ∧
      (L : Set (ℙ ℚ (Fin 4 → ℚ))) ∩ M = ∅ := by
  refine ⟨joinLine (stdBasisPoint 0) (stdBasisPoint 1),
    joinLine (stdBasisPoint 2) (stdBasisPoint 3),
    finrank_submodule_joinLine_eq_two_iff.mpr (stdBasisPoint_ne_of_ne (by decide)),
    finrank_submodule_joinLine_eq_two_iff.mpr (stdBasisPoint_ne_of_ne (by decide)), ?_⟩
  dsimp only [stdBasisPoint]
  rw [Subspace.coe_inter_eq_empty_iff, Subspace.inf_eq_bot_iff_disjoint_submodule,
    submodule_joinLine, submodule_joinLine, submodule_mk, submodule_mk, submodule_mk, submodule_mk,
    disjoint_iff, Submodule.eq_bot_iff]
  rintro x ⟨hx01, hx23⟩
  change x ∈ (ℚ ∙ Pi.single 0 1) ⊔ (ℚ ∙ Pi.single 1 1) at hx01
  change x ∈ (ℚ ∙ Pi.single 2 1) ⊔ (ℚ ∙ Pi.single 3 1) at hx23
  rw [Submodule.mem_sup] at hx01 hx23
  obtain ⟨u₀, hu₀, u₁, hu₁, rfl⟩ := hx01; obtain ⟨u₂, hu₂, u₃, hu₃, hsum⟩ := hx23
  obtain ⟨c₀, rfl⟩ := Submodule.mem_span_singleton.mp hu₀
  obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hu₁
  obtain ⟨c₂, rfl⟩ := Submodule.mem_span_singleton.mp hu₂
  obtain ⟨c₃, rfl⟩ := Submodule.mem_span_singleton.mp hu₃
  have h0 : c₀ = 0 := by simpa using congr_fun hsum.symm 0
  have h1 : c₁ = 0 := by simpa using congr_fun hsum.symm 1
  simp [h0, h1]

/-- Active non-vacuity witness in `ℙ ℚ (Fin 3 → ℚ)` satisfying all hypotheses of the Veblen–Young
incidence axiom with `a ≠ c`, `b ≠ d`, and `p ∉ {a, b, c, d}`. -/
theorem exists_veblen_young_witness_fin_three_rat :
    ∃ a b c d p : ℙ ℚ (Fin 3 → ℚ),
      a ≠ c ∧ b ≠ d ∧ p ∈ joinLine a b ∧ p ∈ joinLine c d ∧
      p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ d := by
  have hvp : (![(1 : ℚ), 1, 0] : Fin 3 → ℚ) ≠ 0 := by
    intro h; have hi := congr_fun h 0; norm_num at hi
  have hvd : (![(1 : ℚ), 1, -1] : Fin 3 → ℚ) ≠ 0 := by
    intro h; have hi := congr_fun h 0; norm_num at hi
  refine ⟨stdBasisPoint 0, stdBasisPoint 1, stdBasisPoint 2, mk ℚ ![1, 1, -1] hvd,
    mk ℚ ![1, 1, 0] hvp, stdBasisPoint_ne_of_ne (by decide),
    (mk_ne_stdBasisPoint_of_apply_ne_zero hvd (j := 0) (by decide) (by norm_num)).symm,
    ?_, ?_,
    mk_ne_stdBasisPoint_of_apply_ne_zero hvp (j := 1) (by decide) (by norm_num),
    mk_ne_stdBasisPoint_of_apply_ne_zero hvp (j := 0) (by decide) (by norm_num),
    mk_ne_stdBasisPoint_of_apply_ne_zero hvp (j := 0) (by decide) (by norm_num), ?_⟩
  · dsimp only [stdBasisPoint]
    rw [← Subspace.mem_submodule_iff _ hvp, submodule_joinLine, submodule_mk, submodule_mk,
      Submodule.mem_sup]
    exact ⟨Pi.single 0 1, Submodule.mem_span_singleton_self _,
      Pi.single 1 1, Submodule.mem_span_singleton_self _, by ext i; fin_cases i <;> simp⟩
  · dsimp only [stdBasisPoint]
    rw [← Subspace.mem_submodule_iff _ hvp, submodule_joinLine, submodule_mk, submodule_mk,
      Submodule.mem_sup]
    exact ⟨Pi.single 2 1, Submodule.mem_span_singleton_self _,
      ![1, 1, -1], Submodule.mem_span_singleton_self _, by ext i; fin_cases i <;> simp⟩
  · intro hpd; obtain ⟨t, ht⟩ := (mk_eq_mk_iff' ℚ _ _ hvp hvd).mp hpd
    have h0 := congr_fun ht 0; have h2 := congr_fun ht 2; simp at h0 h2; linarith

/-- Positive and negative membership witness for `Subspace.dualAnnihilator` on `ℙ ℚ (Fin 3 → ℚ)`. -/
theorem exists_mem_and_notMem_dualAnnihilator_fin_three_rat :
    ∃ (L : Subspace ℚ (Fin 3 → ℚ)) (q₁ q₀ : ℙ ℚ (Module.Dual ℚ (Fin 3 → ℚ))),
      q₁ ∈ L.dualAnnihilator ∧ q₀ ∉ L.dualAnnihilator := by
  refine ⟨Subspace.span {stdBasisPoint 0}, mk ℚ (LinearMap.proj (1 : Fin 3)) (coordProj_ne_zero 1),
    mk ℚ (LinearMap.proj (0 : Fin 3)) (coordProj_ne_zero 0), ?_, ?_⟩
  · rw [Subspace.mk_mem_dualAnnihilator_iff, Subspace.submodule_span_singleton, stdBasisPoint,
      submodule_mk]
    intro v hv; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hv; simp
  · rw [Subspace.mk_mem_dualAnnihilator_iff, Subspace.submodule_span_singleton, stdBasisPoint,
      submodule_mk]
    intro h; have h0 := h (Pi.single 0 1) (Submodule.mem_span_singleton_self _); simp at h0

/-- Positive and negative witness for `Subspace.dualCoannihilator` on `ℙ ℚ (Fin 3 → ℚ)`. -/
theorem exists_mem_and_notMem_dualCoannihilator_fin_three_rat :
    ∃ (Λ : Subspace ℚ (Module.Dual ℚ (Fin 3 → ℚ))) (p₁ p₀ : ℙ ℚ (Fin 3 → ℚ)),
      p₁ ∈ Λ.dualCoannihilator ∧ p₀ ∉ Λ.dualCoannihilator := by
  let φ₀ : ℙ ℚ (Module.Dual ℚ (Fin 3 → ℚ)) :=
    mk ℚ (LinearMap.proj (0 : Fin 3)) (coordProj_ne_zero 0)
  refine ⟨Subspace.span {φ₀}, stdBasisPoint 1, stdBasisPoint 0, ?_, ?_⟩
  · dsimp only [stdBasisPoint]
    rw [Subspace.mk_mem_dualCoannihilator_iff, Subspace.submodule_span_singleton, submodule_mk]
    intro φ hφ; obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hφ; simp
  · dsimp only [stdBasisPoint]
    rw [Subspace.mk_mem_dualCoannihilator_iff, Subspace.submodule_span_singleton, submodule_mk]
    intro h; have h0 := h (LinearMap.proj 0) (Submodule.mem_span_singleton_self _); simp at h0

end RationalWitnesses

end Projectivization
