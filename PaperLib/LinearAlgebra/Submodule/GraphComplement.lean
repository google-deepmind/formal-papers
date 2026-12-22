module

public import Mathlib.Algebra.Ring.Rat
public import Mathlib.LinearAlgebra.Projection

import TauCeti.LinearAlgebra.Submodule.Prod.Basic
import TauCeti.LinearAlgebra.Submodule.Prod.Index

/-!
# Graphs of Linear Maps and Complements in Product Modules

For left modules `M` and `N` over a ring `R`, the graph `f.graph` of any `R`-linear map
`f : M →ₗ[R] N` is complementary to the vertical coordinate submodule `Submodule.snd R M N` inside
`M × N`, and every complement of `Submodule.snd R M N` arises uniquely in this way. Via a block
lower-triangular shear equivalence (`LinearEquiv.skewProd`), relative position (`Disjoint`,
`Codisjoint`, `IsCompl`) of two graphs `f.graph` and `g.graph` reduces to injectivity,
surjectivity, and bijectivity of `g - f`.

## Main declarations

* `LinearMap.graph_injective`, `LinearMap.graph_inj`: a linear map is uniquely determined by its
  graph submodule.
* `LinearMap.graph_zero`, `LinearMap.graph_eq_fst_iff`, `Submodule.fst_eq_graph_iff`: the graph of
  `0` is `Submodule.fst R M N`, and only `0` has this graph.
* `Submodule.map_prodComm_fst`, `Submodule.map_prodComm_snd`: coordinate swap exchanges
  `Submodule.fst` and `Submodule.snd`.
* `LinearMap.isCompl_graph_snd`, `LinearMap.isCompl_snd_graph`: `f.graph` and
  `Submodule.snd R M N` are complementary in `M × N`.
* `LinearMap.isCompl_map_prodComm_graph_fst`, `LinearMap.isCompl_fst_map_prodComm_graph`: the
  swapped graph of `g : N →ₗ[R] M` is complementary to `Submodule.fst R M N`.
* `Submodule.isCompl_snd_iff_bijective_fst`, `Submodule.isCompl_snd_iff_exists_eq_graph`,
  `Submodule.isCompl_snd_iff_existsUnique_eq_graph`, `Submodule.isCompl_snd_tfae`:
  characterizations of complements of `Submodule.snd R M N`.
* `Submodule.linearMapOfIsComplSnd`, `Submodule.linearMapEquivIsComplSnd`: the explicit linear map
  attached to a complement of `Submodule.snd R M N` and the equivalence between `M →ₗ[R] N` and
  `{G : Submodule R (M × N) // IsCompl G (Submodule.snd R M N)}`.
* `LinearMap.projection_graph_snd_apply`, `LinearMap.projection_snd_graph_apply`: explicit formulas
  for the complementary projections associated with `f.graph` and `Submodule.snd R M N`.
* `LinearMap.map_skewProd_refl_graph`, `LinearMap.map_skewProd_refl_neg_self_graph`,
  `LinearMap.map_skewProd_refl_sub_graph`: action of the block shear equivalence on graphs.
* `LinearMap.disjoint_fst_graph_iff`, `LinearMap.codisjoint_fst_graph_iff`,
  `LinearMap.isCompl_fst_graph_iff`, `LinearMap.disjoint_graph_iff`,
  `LinearMap.codisjoint_graph_iff`, `LinearMap.isCompl_graph_iff`: transversality criteria for
  graphs in `M × N`.
-/

public section

section Semiring

variable {R M N : Type*} [Semiring R] [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]

namespace LinearMap

/-- A linear map between modules over a semiring is uniquely determined by its graph submodule. -/
theorem graph_injective :
    Function.Injective (LinearMap.graph : (M →ₗ[R] N) → Submodule R (M × N)) := by
  intro f g hfg
  ext m
  have hm : (m, f m) ∈ g.graph := hfg ▸ (mem_graph_iff f (m, f m)).mpr rfl
  exact (mem_graph_iff g (m, f m)).mp hm

/-- Two linear maps over a semiring have equal graphs if and only if they are equal. -/
@[simp, grind =]
theorem graph_inj {f g : M →ₗ[R] N} : f.graph = g.graph ↔ f = g :=
  graph_injective.eq_iff

/-- The graph of the zero linear map `M →ₗ[R] N` is the horizontal factor `Submodule.fst R M N`. -/
@[simp, grind =]
theorem graph_zero : (0 : M →ₗ[R] N).graph = Submodule.fst R M N := by
  ext ⟨m, n⟩
  simp

/-- The graph of a linear map `f : M →ₗ[R] N` equals `Submodule.fst R M N` if and only if
`f = 0`. -/
@[simp, grind =]
theorem graph_eq_fst_iff {f : M →ₗ[R] N} : f.graph = Submodule.fst R M N ↔ f = 0 := by
  rw [← graph_zero, graph_inj]

end LinearMap

namespace Submodule

/-- The horizontal factor `Submodule.fst R M N` equals `f.graph` if and only if `f = 0`. -/
@[simp, grind =]
theorem fst_eq_graph_iff {f : M →ₗ[R] N} : Submodule.fst R M N = f.graph ↔ f = 0 := by
  rw [eq_comm, LinearMap.graph_eq_fst_iff]

/-- Coordinate swap maps `Submodule.fst R M N` onto `Submodule.snd R N M`. -/
@[simp, grind =]
theorem map_prodComm_fst :
    (Submodule.fst R M N).map (LinearEquiv.prodComm R M N : M × N →ₗ[R] N × M) =
      Submodule.snd R N M := by
  ext ⟨n, m⟩
  rw [Submodule.mem_map_equiv]
  simp

/-- Coordinate swap maps `Submodule.snd R M N` onto `Submodule.fst R N M`. -/
@[simp, grind =]
theorem map_prodComm_snd :
    (Submodule.snd R M N).map (LinearEquiv.prodComm R M N : M × N →ₗ[R] N × M) =
      Submodule.fst R N M := by
  ext ⟨n, m⟩
  rw [Submodule.mem_map_equiv]
  simp

end Submodule

end Semiring

section Ring

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

private lemma map_isCompl_of_linearEquiv {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    [Module R E] [Module R F] (e : E ≃ₗ[R] F) {p q : Submodule R E} :
    IsCompl (p.map (e : E →ₗ[R] F)) (q.map (e : E →ₗ[R] F)) ↔ IsCompl p q :=
  (Submodule.orderIsoMapComap e).isCompl_iff.symm

namespace LinearMap

/-- The graph of a linear map `f : M →ₗ[R] N` and the vertical factor `Submodule.snd R M N` are
complementary submodules of `M × N`. -/
theorem isCompl_graph_snd (f : M →ₗ[R] N) : IsCompl f.graph (Submodule.snd R M N) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]
    rintro ⟨m, n⟩ ⟨hmf, hms⟩
    simp only [SetLike.mem_coe, mem_graph_iff, Submodule.mem_snd_iff] at hmf hms
    subst hms
    simp [hmf]
  · rw [eq_top_iff]
    rintro ⟨m, n⟩ -
    have h1 : (m, f m) ∈ f.graph := (mem_graph_iff f (m, f m)).mpr rfl
    have h2 : (0, n - f m) ∈ Submodule.snd R M N := by simp
    have heq : (m, f m) + (0, n - f m) = (m, n) := by simp
    exact heq ▸ Submodule.add_mem_sup h1 h2

/-- The vertical factor `Submodule.snd R M N` and the graph of `f : M →ₗ[R] N` are complementary
submodules of `M × N`. -/
theorem isCompl_snd_graph (f : M →ₗ[R] N) : IsCompl (Submodule.snd R M N) f.graph :=
  f.isCompl_graph_snd.symm

/-- The coordinate-swapped graph of `g : N →ₗ[R] M` is complementary to the horizontal factor
`Submodule.fst R M N` in `M × N`. -/
theorem isCompl_map_prodComm_graph_fst (g : N →ₗ[R] M) :
    IsCompl (g.graph.map (LinearEquiv.prodComm R N M : N × M →ₗ[R] M × N))
      (Submodule.fst R M N) := by
  rw [← Submodule.map_prodComm_snd, map_isCompl_of_linearEquiv]
  exact g.isCompl_graph_snd

/-- The horizontal factor `Submodule.fst R M N` is complementary to the coordinate-swapped graph
of `g : N →ₗ[R] M` in `M × N`. -/
theorem isCompl_fst_map_prodComm_graph (g : N →ₗ[R] M) :
    IsCompl (Submodule.fst R M N)
      (g.graph.map (LinearEquiv.prodComm R N M : N × M →ₗ[R] M × N)) :=
  (g.isCompl_map_prodComm_graph_fst).symm

end LinearMap

namespace Submodule

/-- A submodule `G` of `M × N` is complementary to `Submodule.snd R M N` if and only if the first
projection restricts to a bijection `G → M`. -/
theorem isCompl_snd_iff_bijective_fst {G : Submodule R (M × N)} :
    IsCompl G (Submodule.snd R M N) ↔ Function.Bijective (LinearMap.fst R M N ∘ₗ G.subtype) := by
  constructor
  · intro hG
    refine ⟨?_, ?_⟩
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      rintro ⟨⟨m, n⟩, hxG⟩ hx0
      simp only [LinearMap.mem_ker, LinearMap.comp_apply, subtype_apply,
        LinearMap.fst_apply] at hx0
      subst hx0
      have hbot : ((0 : M), n) ∈ G ⊓ Submodule.snd R M N := ⟨hxG, by simp⟩
      rw [hG.inf_eq_bot, mem_bot] at hbot
      exact Subtype.ext hbot
    · intro m
      have htop : (m, (0 : N)) ∈ G ⊔ Submodule.snd R M N := by
        rw [hG.sup_eq_top]
        trivial
      rcases mem_sup.mp htop with ⟨⟨m₁, n₁⟩, hu, ⟨m₂, n₂⟩, hv, huv⟩
      simp only [mem_snd_iff] at hv
      subst hv
      have hm : m₁ = m := by simpa using congrArg Prod.fst huv
      exact ⟨⟨(m₁, n₁), hu⟩, hm⟩
  · intro hbij
    rcases exists_eq_graph (G := G) hbij with ⟨f, rfl⟩
    exact f.isCompl_graph_snd

/-- A submodule `G` of `M × N` is complementary to `Submodule.snd R M N` if and only if `G` is the
graph of an `R`-linear map `M →ₗ[R] N`. -/
theorem isCompl_snd_iff_exists_eq_graph {G : Submodule R (M × N)} :
    IsCompl G (Submodule.snd R M N) ↔ ∃ f : M →ₗ[R] N, G = f.graph := by
  rw [isCompl_snd_iff_bijective_fst]
  exact ⟨fun h ↦ exists_eq_graph h, fun ⟨f, hf⟩ ↦ hf ▸ isCompl_snd_iff_bijective_fst.mp
    f.isCompl_graph_snd⟩

/-- A submodule `G` of `M × N` is complementary to `Submodule.snd R M N` if and only if `G` is the
graph of a unique `R`-linear map `M →ₗ[R] N`. -/
theorem isCompl_snd_iff_existsUnique_eq_graph {G : Submodule R (M × N)} :
    IsCompl G (Submodule.snd R M N) ↔ ∃! f : M →ₗ[R] N, G = f.graph := by
  rw [isCompl_snd_iff_exists_eq_graph]
  exact ⟨fun ⟨f, hf⟩ ↦ ⟨f, hf, fun g hg ↦ LinearMap.graph_injective (hg.symm.trans hf)⟩,
    fun ⟨f, hf, _⟩ ↦ ⟨f, hf⟩⟩

/-- Equivalent characterizations of complements of the vertical factor `Submodule.snd R M N` in
`M × N`. -/
theorem isCompl_snd_tfae (G : Submodule R (M × N)) :
    [IsCompl G (Submodule.snd R M N),
      Function.Bijective (LinearMap.fst R M N ∘ₗ G.subtype),
      ∃ f : M →ₗ[R] N, G = f.graph,
      ∃! f : M →ₗ[R] N, G = f.graph].TFAE := by
  refine List.tfae_of_forall (b := IsCompl G (Submodule.snd R M N)) fun p hp ↦ ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl
  · exact Iff.rfl
  · exact isCompl_snd_iff_bijective_fst.symm
  · exact isCompl_snd_iff_exists_eq_graph.symm
  · exact isCompl_snd_iff_existsUnique_eq_graph.symm

/-- The `R`-linear map `M →ₗ[R] N` whose graph is a given complement `G` of `Submodule.snd R M N`,
constructed as `pr₂ ∘ (pr₁|_G)⁻¹`. -/
noncomputable def linearMapOfIsComplSnd {G : Submodule R (M × N)}
    (hG : IsCompl G (Submodule.snd R M N)) : M →ₗ[R] N :=
  LinearMap.snd R M N ∘ₗ G.subtype ∘ₗ
    (LinearEquiv.ofBijective (LinearMap.fst R M N ∘ₗ G.subtype)
      (isCompl_snd_iff_bijective_fst.mp hG)).symm.toLinearMap

/-- Explicit formula for `Submodule.linearMapOfIsComplSnd` as `pr₂ ∘ (pr₁|_G)⁻¹`. -/
theorem linearMapOfIsComplSnd_def {G : Submodule R (M × N)}
    (hG : IsCompl G (Submodule.snd R M N)) :
    G.linearMapOfIsComplSnd hG =
      LinearMap.snd R M N ∘ₗ G.subtype ∘ₗ
        (LinearEquiv.ofBijective (LinearMap.fst R M N ∘ₗ G.subtype)
          (isCompl_snd_iff_bijective_fst.mp hG)).symm.toLinearMap := by
  rfl

/-- For any complement `G` of `Submodule.snd R M N` and `m : M`, the pair
`(m, G.linearMapOfIsComplSnd hG m)` belongs to `G`. -/
theorem mk_linearMapOfIsComplSnd_mem {G : Submodule R (M × N)}
    (hG : IsCompl G (Submodule.snd R M N)) (m : M) :
    (m, G.linearMapOfIsComplSnd hG m) ∈ G := by
  let e := LinearEquiv.ofBijective (LinearMap.fst R M N ∘ₗ G.subtype)
    (isCompl_snd_iff_bijective_fst.mp hG)
  have hm : (e.symm m : M × N).1 = m := by
    change e (e.symm m) = m
    exact e.apply_symm_apply m
  have hn : (e.symm m : M × N).2 = G.linearMapOfIsComplSnd hG m := rfl
  have hpair : ((e.symm m : G) : M × N) = (m, G.linearMapOfIsComplSnd hG m) :=
    Prod.ext hm hn
  exact hpair ▸ (e.symm m).property

/-- Membership in a complement `G` of `Submodule.snd R M N` is equivalent to lying on the graph of
`G.linearMapOfIsComplSnd hG`. -/
theorem mem_iff_eq_linearMapOfIsComplSnd {G : Submodule R (M × N)}
    (hG : IsCompl G (Submodule.snd R M N)) {p : M × N} :
    p ∈ G ↔ p.2 = G.linearMapOfIsComplSnd hG p.1 := by
  rcases p with ⟨m, n⟩
  constructor
  · intro hp
    have hmem : (m, G.linearMapOfIsComplSnd hG m) ∈ G := G.mk_linearMapOfIsComplSnd_mem hG m
    have hsub : ((0 : M), n - G.linearMapOfIsComplSnd hG m) ∈ G ⊓ Submodule.snd R M N := by
      refine ⟨?_, by simp⟩
      simpa using G.sub_mem hp hmem
    rw [hG.inf_eq_bot, mem_bot, Prod.mk_eq_zero] at hsub
    exact sub_eq_zero.mp hsub.2
  · intro hn
    dsimp only at hn
    rw [hn]
    exact G.mk_linearMapOfIsComplSnd_mem hG m

/-- The graph of `G.linearMapOfIsComplSnd hG` recovers the complement `G`. -/
@[simp, grind =]
theorem graph_linearMapOfIsComplSnd {G : Submodule R (M × N)}
    (hG : IsCompl G (Submodule.snd R M N)) :
    (G.linearMapOfIsComplSnd hG).graph = G := by
  ext p
  exact (G.mem_iff_eq_linearMapOfIsComplSnd hG).symm

/-- Applying `Submodule.linearMapOfIsComplSnd` to the graph of `f : M →ₗ[R] N` recovers `f`. -/
@[simp, grind =]
theorem linearMapOfIsComplSnd_graph (f : M →ₗ[R] N)
    (h : IsCompl f.graph (Submodule.snd R M N)) :
    f.graph.linearMapOfIsComplSnd h = f :=
  LinearMap.graph_injective (graph_linearMapOfIsComplSnd h)

end Submodule

end Ring

section Equiv

namespace Submodule

/-- Canonical equivalence between `R`-linear maps `M →ₗ[R] N` and submodules of `M × N`
complementary to the vertical factor `Submodule.snd R M N`. -/
noncomputable def linearMapEquivIsComplSnd (R M N : Type*) [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] :
    (M →ₗ[R] N) ≃ {G : Submodule R (M × N) // IsCompl G (Submodule.snd R M N)} where
  toFun f := ⟨f.graph, f.isCompl_graph_snd⟩
  invFun G := G.val.linearMapOfIsComplSnd G.property
  left_inv f := linearMapOfIsComplSnd_graph f f.isCompl_graph_snd
  right_inv G := Subtype.ext (graph_linearMapOfIsComplSnd G.property)

/-- Explicit evaluation of `Submodule.linearMapEquivIsComplSnd` on a linear map `f`. -/
theorem linearMapEquivIsComplSnd_def {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    linearMapEquivIsComplSnd R M N f = ⟨f.graph, f.isCompl_graph_snd⟩ := by
  rfl

/-- The underlying submodule of `Submodule.linearMapEquivIsComplSnd R M N f` is `f.graph`. -/
@[simp, grind =]
theorem coe_linearMapEquivIsComplSnd_apply {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N] (f : M →ₗ[R] N) :
    ((linearMapEquivIsComplSnd R M N f) : Submodule R (M × N)) = f.graph := by
  rfl

/-- The inverse of `Submodule.linearMapEquivIsComplSnd R M N` sends a complement `G` to
`G.1.linearMapOfIsComplSnd G.2`. -/
@[simp, grind =]
theorem linearMapEquivIsComplSnd_symm_apply {R M N : Type*} [Ring R] [AddCommGroup M]
    [AddCommGroup N] [Module R M] [Module R N]
    (G : {G : Submodule R (M × N) // IsCompl G (Submodule.snd R M N)}) :
    (linearMapEquivIsComplSnd R M N).symm G = G.val.linearMapOfIsComplSnd G.property := by
  rfl

end Submodule

end Equiv

section Transversality

variable {R M N : Type*} [Ring R] [AddCommGroup M] [AddCommGroup N] [Module R M] [Module R N]

namespace LinearMap

/-- The linear projection of `M × N` onto `f.graph` along `Submodule.snd R M N` sends `(m, n)` to
`(m, f m)`. -/
@[simp, grind =]
theorem projection_graph_snd_apply (f : M →ₗ[R] N) (p : M × N) :
    f.graph.projection (Submodule.snd R M N) f.isCompl_graph_snd p = (p.1, f p.1) := by
  have hp : p = (p.1, f p.1) + (0, p.2 - f p.1) := by
    ext <;> simp
  conv_lhs => rw [hp]
  rw [map_add, Submodule.projection_apply_of_mem_left f.isCompl_graph_snd (by simp),
    Submodule.projection_apply_of_mem_right f.isCompl_graph_snd (by simp), add_zero]

/-- The linear projection of `M × N` onto `Submodule.snd R M N` along `f.graph` sends `(m, n)` to
`(0, n - f m)`. -/
@[simp, grind =]
theorem projection_snd_graph_apply (f : M →ₗ[R] N) (p : M × N) :
    (Submodule.snd R M N).projection f.graph f.isCompl_snd_graph p = (0, p.2 - f p.1) := by
  rw [Submodule.projection_eq_self_sub_projection f.isCompl_graph_snd,
    projection_graph_snd_apply]
  ext <;> simp

/-- Under the block lower-triangular shear `(m, n) ↦ (m, n + f m)`, the graph of `g` maps to the
graph of `g + f`. -/
@[simp, grind =]
theorem map_skewProd_refl_graph (f g : M →ₗ[R] N) :
    g.graph.map
        (((LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) f : (M × N) ≃ₗ[R] M × N) :
          M × N →ₗ[R] M × N) =
      (g + f).graph := by
  ext ⟨m, n⟩
  rw [Submodule.mem_map_equiv]
  simp [sub_eq_iff_eq_add]

/-- Under the block lower-triangular shear `(m, n) ↦ (m, n - f m)`, the graph of `f` maps to the
horizontal factor `Submodule.fst R M N`. -/
theorem map_skewProd_refl_neg_self_graph (f : M →ₗ[R] N) :
    f.graph.map
        (((LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) (-f) : (M × N) ≃ₗ[R] M × N) :
          M × N →ₗ[R] M × N) =
      Submodule.fst R M N := by
  simp

/-- Under the block lower-triangular shear `(m, n) ↦ (m, n - f m)`, the graph of `g` maps to the
graph of `g - f`. -/
theorem map_skewProd_refl_sub_graph (f g : M →ₗ[R] N) :
    g.graph.map
        (((LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) (-f) : (M × N) ≃ₗ[R] M × N) :
          M × N →ₗ[R] M × N) =
      (g - f).graph := by
  simp [sub_eq_add_neg]

/-- The horizontal factor `Submodule.fst R M N` and `g.graph` are disjoint if and only if `g` is
injective. -/
@[simp, grind =]
theorem disjoint_fst_graph_iff {g : M →ₗ[R] N} :
    Disjoint (Submodule.fst R M N) g.graph ↔ Function.Injective g := by
  rw [disjoint_iff, ← LinearMap.ker_eq_bot, Submodule.eq_bot_iff, Submodule.eq_bot_iff]
  constructor
  · intro h m hm
    have h0 : (m, (0 : N)) ∈ Submodule.fst R M N ⊓ g.graph :=
      ⟨by simp, by simp [mem_ker.mp hm]⟩
    exact congrArg Prod.fst (h (m, 0) h0)
  · rintro h ⟨m, n⟩ ⟨hmf, hmg⟩
    simp only [SetLike.mem_coe, Submodule.mem_fst_iff, mem_graph_iff] at hmf hmg
    subst hmf
    have hm0 : m = 0 := h m (mem_ker.mpr hmg.symm)
    subst hm0
    rfl

/-- The horizontal factor `Submodule.fst R M N` and `g.graph` span `M × N` if and only if `g` is
surjective. -/
@[simp, grind =]
theorem codisjoint_fst_graph_iff {g : M →ₗ[R] N} :
    Codisjoint (Submodule.fst R M N) g.graph ↔ Function.Surjective g := by
  rw [codisjoint_iff, Submodule.eq_top_iff']
  constructor
  · intro h n
    rcases Submodule.mem_sup.mp (h (0, n)) with ⟨⟨m₁, n₁⟩, h₁, ⟨m₂, n₂⟩, h₂, hsum⟩
    simp only [Submodule.mem_fst_iff, mem_graph_iff] at h₁ h₂
    subst h₁
    subst h₂
    exact ⟨m₂, by simpa using congrArg Prod.snd hsum⟩
  · rintro hg ⟨m, n⟩
    rcases hg n with ⟨m₁, rfl⟩
    have h₁ : (m - m₁, (0 : N)) ∈ Submodule.fst R M N := by simp
    have h₂ : (m₁, g m₁) ∈ g.graph := (mem_graph_iff g (m₁, g m₁)).mpr rfl
    have hsum : (m - m₁, (0 : N)) + (m₁, g m₁) = (m, g m₁) := by simp
    exact hsum ▸ Submodule.add_mem_sup h₁ h₂

/-- The horizontal factor `Submodule.fst R M N` and `g.graph` are complementary in `M × N` if and
only if `g` is bijective. -/
@[simp, grind =]
theorem isCompl_fst_graph_iff {g : M →ₗ[R] N} :
    IsCompl (Submodule.fst R M N) g.graph ↔ Function.Bijective g := by
  rw [isCompl_iff, disjoint_fst_graph_iff, codisjoint_fst_graph_iff, Function.Bijective]

/-- Two graphs `f.graph` and `g.graph` in `M × N` are disjoint if and only if `g - f` is
injective. -/
@[simp, grind =]
theorem disjoint_graph_iff {f g : M →ₗ[R] N} :
    Disjoint f.graph g.graph ↔ Function.Injective (g - f) := by
  let Θ : (M × N) ≃ₗ[R] M × N := (LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) (-f)
  rw [← disjoint_map_orderIso_iff (Submodule.orderIsoMapComap Θ)]
  change Disjoint (f.graph.map (Θ : M × N →ₗ[R] M × N))
    (g.graph.map (Θ : M × N →ₗ[R] M × N)) ↔ Function.Injective (g - f)
  rw [map_skewProd_refl_neg_self_graph, map_skewProd_refl_sub_graph, disjoint_fst_graph_iff]

/-- Two graphs `f.graph` and `g.graph` span `M × N` if and only if `g - f` is surjective. -/
@[simp, grind =]
theorem codisjoint_graph_iff {f g : M →ₗ[R] N} :
    Codisjoint f.graph g.graph ↔ Function.Surjective (g - f) := by
  let Θ : (M × N) ≃ₗ[R] M × N := (LinearEquiv.refl R M).skewProd (LinearEquiv.refl R N) (-f)
  rw [← codisjoint_map_orderIso_iff (Submodule.orderIsoMapComap Θ)]
  change Codisjoint (f.graph.map (Θ : M × N →ₗ[R] M × N))
    (g.graph.map (Θ : M × N →ₗ[R] M × N)) ↔ Function.Surjective (g - f)
  rw [map_skewProd_refl_neg_self_graph, map_skewProd_refl_sub_graph, codisjoint_fst_graph_iff]

/-- Two graphs `f.graph` and `g.graph` are complementary submodules of `M × N` if and only if
`g - f` is bijective. -/
@[simp, grind =]
theorem isCompl_graph_iff {f g : M →ₗ[R] N} :
    IsCompl f.graph g.graph ↔ Function.Bijective (g - f) := by
  rw [isCompl_iff, disjoint_graph_iff, codisjoint_graph_iff, Function.Bijective]

end LinearMap

end Transversality

section Witnesses

namespace LinearMap

/-- Non-vacuity witness on `ℚ`: the graphs of `0` and `id` on `ℚ` are complementary submodules of
the nontrivial product module `ℚ × ℚ`, while the graph of `id` is not complementary to itself. -/
theorem exists_isCompl_and_not_isCompl_graph_rat :
    Nontrivial (ℚ × ℚ) ∧
      (∃ f g : ℚ →ₗ[ℚ] ℚ, IsCompl f.graph g.graph) ∧
      (∃ f g : ℚ →ₗ[ℚ] ℚ, ¬ IsCompl f.graph g.graph) := by
  refine ⟨inferInstance, ⟨0, LinearMap.id, ?_⟩, ⟨LinearMap.id, LinearMap.id, ?_⟩⟩
  · rw [LinearMap.isCompl_graph_iff, sub_zero]
    exact Function.bijective_id
  · rw [LinearMap.isCompl_graph_iff, sub_self]
    intro hbij
    have h01 : (0 : ℚ) = 1 := hbij.1 rfl
    exact zero_ne_one h01

/-- Domain-authentic non-tautology witness on `ℤ`: the graphs of `0` and `2 • id` in `ℤ × ℤ` are
disjoint (`2 • id` is injective) yet not codisjoint (`1` is not even), hence not complementary. -/
theorem exists_disjoint_not_codisjoint_graph_int :
    Nontrivial (ℤ × ℤ) ∧
      ∃ f g : ℤ →ₗ[ℤ] ℤ, Disjoint f.graph g.graph ∧ ¬ Codisjoint f.graph g.graph := by
  refine ⟨inferInstance, 0, (2 : ℤ) • LinearMap.id, ?_, ?_⟩
  · rw [LinearMap.disjoint_graph_iff, sub_zero]
    intro a b hab
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hab
    omega
  · rw [LinearMap.codisjoint_graph_iff, sub_zero]
    intro hsurj
    rcases hsurj 1 with ⟨x, hx⟩
    simp only [LinearMap.smul_apply, LinearMap.id_apply, smul_eq_mul] at hx
    omega

end LinearMap

end Witnesses
