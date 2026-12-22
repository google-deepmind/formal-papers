module

public import PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian
public import PaperLib.GroupTheory.GeometricGroupTheory.CayleyGraph
public import PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic

/-!
# Asynchronous Fellow Travelling and the Falsification by Fellow Traveller Property

This module develops bounded walk distances, geodesic walk extensions, asynchronous fellow
travelling of combinatorial walks, and the Neumann--Shapiro falsification by fellow traveller
property (FFTP) for simple graphs and groups, building on `SimpleGraph.Walk.IsGeodesic` from
`PaperLib.GroupTheory.HyperbolicProjectionHierarchy.TightGeodesic.RipsHyperbolic` and
`SimpleGraph.mulCayleyMulLeftIso` from `PaperLib.Combinatorics.SimpleGraph.CayleyHamiltonian`:

1. **Bounded walk distance (`SimpleGraph.WalkDistLe`)**: totalization-safe bounded walk distance
   witnessing both reachability and distance at most $K \in \mathbb{R}$, reflexivity, symmetry,
   triangle inequality, monotonicity, graph-isomorphism invariance, and exact characterizations via
   `SimpleGraph.Reachable` and `SimpleGraph.Connected`.
2. **Geodesic walk API (`SimpleGraph.Walk.isGeodesic_iff_forall_length_le`)**: length-minimality
   characterization, single-edge geodesic, `take`/`drop` closure, and graph-isomorphism
   equivalence.
3. **Asynchronous fellow travelling (`SimpleGraph.Walk.AsyncFellowTravels`)**: monotone
   reparametrizations keeping walk vertices within bounded walk distance $K$, equivalence-like
   calculus (`refl`, `symm`, `trans`), monotonicity, `Walk.copy` compatibility, graph-isomorphism
   invariance, and concatenation congruence (`append`, `append_left`, `append_right`).
4. **Falsification by fellow traveller property for graphs (`SimpleGraph.HasFFTPWith`,
   `SimpleGraph.HasFFTP`)**: quantitative and existential graph FFTP, natural-number constant
   reduction, isomorphism invariance, iterated shortening to a geodesic within excess length $m$
   at fellow-travelling constant $m K$ (and $2 K$ for excess $2$), finite connected graph FFTP,
   combinatorial tree FFTP with constant $1$, and sharpness of the constant $1$ on $K_2$.
5. **Cayley graph word distance and FFTP for groups (`Group.HasFFTPWith`, `Group.HasFFTP`)**:
   inversion isomorphism onto `SimpleGraph.rightCayley`, connectedness and word-length distance
   formulas from `Subgroup.closure S = ⊤`, `MulEquiv` invariance, finite-group FFTP, and FFTP with
   constant $1$ for `Multiplicative ℤ` over `Group.intSymmetricGenSet`.

## Main declarations

* `SimpleGraph.WalkDistLe`, `SimpleGraph.walkDistLe_def`, `SimpleGraph.walkDistLe_iff`,
  `SimpleGraph.walkDistLe_iff_reachable_and_dist_le`,
  `SimpleGraph.Connected.walkDistLe_iff_dist_le`, `SimpleGraph.Iso.walkDistLe_iff`.
* `SimpleGraph.Walk.isGeodesic_iff_forall_length_le`, `SimpleGraph.Walk.isGeodesic_of_adj`,
  `SimpleGraph.Walk.IsGeodesic.take`, `SimpleGraph.Walk.IsGeodesic.drop`,
  `SimpleGraph.Walk.isGeodesic_map_iso_iff`.
* `SimpleGraph.Walk.AsyncFellowTravels`, `SimpleGraph.Walk.asyncFellowTravels_def`,
  `SimpleGraph.Walk.asyncFellowTravels_iff`, `SimpleGraph.Walk.AsyncFellowTravels.refl`,
  `SimpleGraph.Walk.AsyncFellowTravels.symm`, `SimpleGraph.Walk.AsyncFellowTravels.trans`,
  `SimpleGraph.Walk.AsyncFellowTravels.append`, `SimpleGraph.Walk.AsyncFellowTravels.append_left`,
  `SimpleGraph.Walk.AsyncFellowTravels.append_right`,
  `SimpleGraph.Walk.AsyncFellowTravels.map_iso`.
* `SimpleGraph.HasFFTPWith`, `SimpleGraph.HasFFTP`, `SimpleGraph.hasFFTP_iff_exists_nat`,
  `SimpleGraph.Iso.hasFFTPWith_iff`, `SimpleGraph.Iso.hasFFTP_iff`,
  `SimpleGraph.HasFFTPWith.exists_isGeodesic_of_length_le_dist_add`,
  `SimpleGraph.HasFFTPWith.exists_isGeodesic_of_length_le_dist_add_two`,
  `SimpleGraph.Connected.hasFFTP_of_finite`, `SimpleGraph.IsTree.hasFFTPWith_one`,
  `SimpleGraph.not_hasFFTPWith_zero_completeGraph_fin_two`.
* `SimpleGraph.mulCayleyRightCayleyInvIso`,
  `SimpleGraph.connected_mulCayley_of_closure_eq_top`,
  `SimpleGraph.dist_mulCayley_eq_wordLength`,
  `SimpleGraph.walkDistLe_mulCayley_iff_wordLength_le`,
  `MulEquiv.mulCayleyIso`, `Group.HasFFTPWith`, `Group.HasFFTP`,
  `MulEquiv.hasFFTPWith_iff`, `MulEquiv.hasFFTP_iff`, `Group.hasFFTP_of_finite`,
  `SimpleGraph.isTree_mulCayley_intSymmetricGenSet`, `Group.hasFFTPWith_one_intSymmetricGenSet`,
  `Group.hasFFTP_intSymmetricGenSet`.

## References

* Lucía Asencio-Martín, Paloma López-Larios, *Groups with Finitely Many Shortlex Cones*,
  arXiv:2607.14036 (2026) (source licensed under CC BY 4.0).
-/

@[expose] public section

open scoped Pointwise

namespace SimpleGraph

/-! ### 1. Bounded Walk Distance -/

section WalkDistLe
variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- Bounded walk distance in a simple graph $X$: `X.WalkDistLe K x y` asserts that there exists a
combinatorial walk $r$ in $X$ from $x$ to $y$ of length at most $K \in \mathbb{R}$. Unlike
`(X.dist x y : ℝ) ≤ K`, this predicate requires $x$ and $y$ to lie in the same connected component
of $X$. -/
def WalkDistLe {V : Type*} (X : SimpleGraph V) (K : ℝ) (x y : V) : Prop :=
  ∃ r : X.Walk x y, (r.length : ℝ) ≤ K

/-- Definitional unfolding of `SimpleGraph.WalkDistLe`. -/
lemma walkDistLe_def (X : SimpleGraph V) (K : ℝ) (x y : V) :
    X.WalkDistLe K x y = (∃ r : X.Walk x y, (r.length : ℝ) ≤ K) := rfl

/-- Logical characterization of `SimpleGraph.WalkDistLe`. -/
@[grind =] lemma walkDistLe_iff {K : ℝ} {x y : V} :
    X.WalkDistLe K x y ↔ ∃ r : X.Walk x y, (r.length : ℝ) ≤ K := Iff.rfl

/-- Any bounded walk distance witness implies $0 \le K$. -/
lemma WalkDistLe.nonneg {K : ℝ} {x y : V} (h : X.WalkDistLe K x y) : 0 ≤ K := by
  obtain ⟨r, hr⟩ := h
  exact (Nat.cast_nonneg r.length).trans hr

/-- Bounded walk distance implies reachability in $X$. -/
lemma WalkDistLe.reachable {K : ℝ} {x y : V} (h : X.WalkDistLe K x y) : X.Reachable x y := by
  obtain ⟨r, _⟩ := h
  exact r.reachable

/-- Reflexivity of `SimpleGraph.WalkDistLe` for $0 \le K$. -/
lemma WalkDistLe.refl {K : ℝ} (hK : 0 ≤ K) (x : V) : X.WalkDistLe K x x :=
  ⟨.nil, by simpa using hK⟩

/-- Symmetry of `SimpleGraph.WalkDistLe`. -/
lemma WalkDistLe.symm {K : ℝ} {x y : V} (h : X.WalkDistLe K x y) : X.WalkDistLe K y x := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.reverse, by simpa using hr⟩

/-- Triangle inequality for `SimpleGraph.WalkDistLe`. -/
lemma WalkDistLe.trans {K₁ K₂ : ℝ} {x y z : V}
    (h₁ : X.WalkDistLe K₁ x y) (h₂ : X.WalkDistLe K₂ y z) :
    X.WalkDistLe (K₁ + K₂) x z := by
  obtain ⟨r₁, hr₁⟩ := h₁
  obtain ⟨r₂, hr₂⟩ := h₂
  refine ⟨r₁.append r₂, ?_⟩
  rw [Walk.length_append, Nat.cast_add]
  exact add_le_add hr₁ hr₂

/-- Monotonicity of `SimpleGraph.WalkDistLe` in the bound $K$. -/
lemma WalkDistLe.mono {K₁ K₂ : ℝ} {x y : V} (h : X.WalkDistLe K₁ x y) (hK : K₁ ≤ K₂) :
    X.WalkDistLe K₂ x y := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r, hr.trans hK⟩

/-- Adjacent vertices satisfy `X.WalkDistLe K x y` whenever $1 \le K$. -/
lemma WalkDistLe.of_adj {K : ℝ} (hK : 1 ≤ K) {x y : V} (hadj : X.Adj x y) :
    X.WalkDistLe K x y :=
  ⟨hadj.toWalk, by simpa using hK⟩

/-- Forward transfer of `SimpleGraph.WalkDistLe` along a graph homomorphism. -/
lemma WalkDistLe.map {K : ℝ} {x y : V} (h : X.WalkDistLe K x y) (f : X →g Y) :
    Y.WalkDistLe K (f x) (f y) := by
  obtain ⟨r, hr⟩ := h
  exact ⟨r.map f, by simpa using hr⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.WalkDistLe`. -/
@[simp] theorem Iso.walkDistLe_iff (f : X ≃g Y) {K : ℝ} {x y : V} :
    Y.WalkDistLe K (f x) (f y) ↔ X.WalkDistLe K x y := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map f.toHom⟩
  simpa using h.map f.symm.toHom

/-- `X.WalkDistLe K x y` holds if and only if $x$ and $y$ are mutually reachable in $X$ and
`(X.dist x y : ℝ) ≤ K`. -/
theorem walkDistLe_iff_reachable_and_dist_le {K : ℝ} {x y : V} :
    X.WalkDistLe K x y ↔ X.Reachable x y ∧ (X.dist x y : ℝ) ≤ K := by
  refine ⟨fun ⟨r, hr⟩ ↦ ⟨r.reachable, ?_⟩, fun ⟨hreach, hdist⟩ ↦ ?_⟩
  · exact (Nat.cast_le.mpr (dist_le r)).trans hr
  · obtain ⟨r, hr⟩ := hreach.exists_walk_length_eq_dist
    exact ⟨r, by simpa [hr] using hdist⟩

/-- In a connected simple graph $X$, `X.WalkDistLe K x y` is equivalent to
`(X.dist x y : ℝ) ≤ K`. -/
theorem Connected.walkDistLe_iff_dist_le (hconn : X.Connected) {K : ℝ} {x y : V} :
    X.WalkDistLe K x y ↔ (X.dist x y : ℝ) ≤ K := by
  rw [walkDistLe_iff_reachable_and_dist_le]
  exact and_iff_right (hconn x y)

end WalkDistLe

/-! ### 2. Geodesic Walks -/

namespace Walk

section IsGeodesic
variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- Length-minimality characterization of `SimpleGraph.Walk.IsGeodesic`. -/
theorem isGeodesic_iff_forall_length_le {u v : V} {p : X.Walk u v} :
    p.IsGeodesic ↔ ∀ q : X.Walk u v, p.length ≤ q.length := by
  rw [isGeodesic_iff]
  refine ⟨fun hp q ↦ hp ▸ dist_le q, fun h ↦ le_antisymm ?_ (dist_le p)⟩
  obtain ⟨q, hq⟩ := p.reachable.exists_walk_length_eq_dist
  exact hq ▸ h q

/-- Any single-edge walk between adjacent vertices is geodesic. -/
theorem isGeodesic_of_adj {u v : V} (hadj : X.Adj u v) : hadj.toWalk.IsGeodesic := by
  rw [isGeodesic_iff, length_cons, length_nil, zero_add, dist_eq_one_iff_adj.mpr hadj]

/-- Taking any prefix `p.take n` of a geodesic walk yields a geodesic walk. -/
theorem IsGeodesic.take {u v : V} {p : X.Walk u v} (hp : p.IsGeodesic) (n : ℕ) :
    (p.take n).IsGeodesic :=
  hp.subwalk (p.isSubwalk_take n)

/-- Dropping any prefix `p.drop n` of a geodesic walk yields a geodesic walk. -/
theorem IsGeodesic.drop {u v : V} {p : X.Walk u v} (hp : p.IsGeodesic) (n : ℕ) :
    (p.drop n).IsGeodesic :=
  hp.subwalk (p.isSubwalk_drop n)

/-- Graph isomorphisms preserve and reflect geodesic walks. -/
theorem isGeodesic_map_iso_iff (f : X ≃g Y) {u v : V} {p : X.Walk u v} :
    (p.map f.toHom).IsGeodesic ↔ p.IsGeodesic := by
  rw [isGeodesic_iff, isGeodesic_iff, length_map]
  change p.length = Y.dist (f u) (f v) ↔ p.length = X.dist u v
  rw [f.dist_eq]

end IsGeodesic

/-! ### 3. Asynchronous Fellow Travelling of Walks -/

section AsyncFellowTravels
variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- Two walks $p$ (from $u_1$ to $v_1$) and $q$ (from $u_2$ to $v_2$) in a simple graph $X$
asynchronously $K$-fellow travel if there exist monotone reparametrizations
$f \colon \{0, \dots, |p|\} \to \{0, \dots, |q|\}$ and
$g \colon \{0, \dots, |q|\} \to \{0, \dots, |p|\}$ such that every vertex $p(i)$ has walk distance
at most $K$ from $q(f(i))$ and every vertex $q(j)$ has walk distance at most $K$ from $p(g(j))$. -/
def AsyncFellowTravels {V : Type*} {X : SimpleGraph V} (K : ℝ) {u₁ v₁ u₂ v₂ : V}
    (p : X.Walk u₁ v₁) (q : X.Walk u₂ v₂) : Prop :=
  ∃ (f : Fin (p.length + 1) → Fin (q.length + 1))
    (g : Fin (q.length + 1) → Fin (p.length + 1)),
    Monotone f ∧ Monotone g ∧
      (∀ i : Fin (p.length + 1), X.WalkDistLe K (p.getVert i.val) (q.getVert (f i).val)) ∧
      (∀ j : Fin (q.length + 1), X.WalkDistLe K (q.getVert j.val) (p.getVert (g j).val))

/-- Definitional unfolding of `SimpleGraph.Walk.AsyncFellowTravels`. -/
lemma asyncFellowTravels_def (K : ℝ) {u₁ v₁ u₂ v₂ : V}
    (p : X.Walk u₁ v₁) (q : X.Walk u₂ v₂) :
    p.AsyncFellowTravels K q =
      (∃ (f : Fin (p.length + 1) → Fin (q.length + 1))
        (g : Fin (q.length + 1) → Fin (p.length + 1)),
        Monotone f ∧ Monotone g ∧
          (∀ i : Fin (p.length + 1), X.WalkDistLe K (p.getVert i.val) (q.getVert (f i).val)) ∧
          (∀ j : Fin (q.length + 1), X.WalkDistLe K (q.getVert j.val) (p.getVert (g j).val))) := rfl

/-- Logical characterization of `SimpleGraph.Walk.AsyncFellowTravels`. -/
@[grind =] lemma asyncFellowTravels_iff {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} :
    p.AsyncFellowTravels K q ↔
      ∃ (f : Fin (p.length + 1) → Fin (q.length + 1))
        (g : Fin (q.length + 1) → Fin (p.length + 1)),
        Monotone f ∧ Monotone g ∧
          (∀ i : Fin (p.length + 1), X.WalkDistLe K (p.getVert i.val) (q.getVert (f i).val)) ∧
          (∀ j : Fin (q.length + 1), X.WalkDistLe K (q.getVert j.val) (p.getVert (g j).val)) :=
              Iff.rfl

/-- Asynchronous $K$-fellow travelling forces $0 \le K$. -/
lemma AsyncFellowTravels.nonneg {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} (h : p.AsyncFellowTravels K q) : 0 ≤ K := by
  obtain ⟨_, _, _, _, hf, _⟩ := h
  exact (hf 0).nonneg

/-- Reflexivity of `SimpleGraph.Walk.AsyncFellowTravels` for $0 \le K$. -/
lemma AsyncFellowTravels.refl {K : ℝ} (hK : 0 ≤ K) {u v : V} (p : X.Walk u v) :
    p.AsyncFellowTravels K p :=
  ⟨id, id, monotone_id, monotone_id,
    fun i ↦ WalkDistLe.refl hK (p.getVert i.val),
    fun j ↦ WalkDistLe.refl hK (p.getVert j.val)⟩

/-- Symmetry of `SimpleGraph.Walk.AsyncFellowTravels`. -/
lemma AsyncFellowTravels.symm {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} (h : p.AsyncFellowTravels K q) :
    q.AsyncFellowTravels K p := by
  obtain ⟨f, g, hf, hg, hfg, hgf⟩ := h
  exact ⟨g, f, hg, hf, hgf, hfg⟩

/-- Transitivity of `SimpleGraph.Walk.AsyncFellowTravels` with additive constant $K_1 + K_2$. -/
lemma AsyncFellowTravels.trans {K₁ K₂ : ℝ} {u₁ v₁ u₂ v₂ u₃ v₃ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} {r : X.Walk u₃ v₃}
    (h₁ : p.AsyncFellowTravels K₁ q) (h₂ : q.AsyncFellowTravels K₂ r) :
    p.AsyncFellowTravels (K₁ + K₂) r := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hpq, hqp⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hqr, hrq⟩ := h₂
  refine ⟨f₂ ∘ f₁, g₁ ∘ g₂, hf₂.comp hf₁, hg₁.comp hg₂,
    fun i ↦ (hpq i).trans (hqr (f₁ i)),
    fun k ↦ add_comm K₂ K₁ ▸ (hrq k).trans (hqp (g₂ k))⟩

/-- Monotonicity of `SimpleGraph.Walk.AsyncFellowTravels` in the distance bound $K$. -/
lemma AsyncFellowTravels.mono {K₁ K₂ : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂}
    (h : p.AsyncFellowTravels K₁ q) (hK : K₁ ≤ K₂) :
    p.AsyncFellowTravels K₂ q := by
  obtain ⟨f, g, hf, hg, hpq, hqp⟩ := h
  exact ⟨f, g, hf, hg, fun i ↦ (hpq i).mono hK, fun j ↦ (hqp j).mono hK⟩

/-- Compatibility of `SimpleGraph.Walk.AsyncFellowTravels` with `Walk.copy` on both arguments. -/
lemma AsyncFellowTravels.copy {K : ℝ} {u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂}
    (h : p.AsyncFellowTravels K q)
    (hu₁ : u₁ = u₁') (hv₁ : v₁ = v₁') (hu₂ : u₂ = u₂') (hv₂ : v₂ = v₂') :
    (p.copy hu₁ hv₁).AsyncFellowTravels K (q.copy hu₂ hv₂) := by
  subst hu₁ hv₁ hu₂ hv₂; exact h

/-- Equivalence form of `Walk.copy` invariance for `SimpleGraph.Walk.AsyncFellowTravels`. -/
@[simp] lemma asyncFellowTravels_copy_iff {K : ℝ} {u₁ v₁ u₁' v₁' u₂ v₂ u₂' v₂' : V}
    (p : X.Walk u₁ v₁) (q : X.Walk u₂ v₂)
    (hu₁ : u₁ = u₁') (hv₁ : v₁ = v₁') (hu₂ : u₂ = u₂') (hv₂ : v₂ = v₂') :
    (p.copy hu₁ hv₁).AsyncFellowTravels K (q.copy hu₂ hv₂) ↔ p.AsyncFellowTravels K q := by
  subst hu₁ hv₁ hu₂ hv₂; rfl

/-- Forward transfer of `SimpleGraph.Walk.AsyncFellowTravels` along a graph homomorphism. -/
lemma AsyncFellowTravels.map {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} (h : p.AsyncFellowTravels K q) (φ : X →g Y) :
    (p.map φ).AsyncFellowTravels K (q.map φ) := by
  obtain ⟨f, g, hf, hg, hpq, hqp⟩ := h
  let ep : Fin ((p.map φ).length + 1) ≃o Fin (p.length + 1) :=
    Fin.castOrderIso (by rw [length_map])
  let eq : Fin ((q.map φ).length + 1) ≃o Fin (q.length + 1) :=
    Fin.castOrderIso (by rw [length_map])
  refine ⟨eq.symm ∘ f ∘ ep, ep.symm ∘ g ∘ eq,
    eq.symm.monotone.comp (hf.comp ep.monotone),
    ep.symm.monotone.comp (hg.comp eq.monotone),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simpa [ep, eq, getVert_map] using (hpq (ep i)).map φ
  · simpa [ep, eq, getVert_map] using (hqp (eq j)).map φ

/-- Graph isomorphisms preserve `SimpleGraph.Walk.AsyncFellowTravels`. -/
theorem AsyncFellowTravels.map_iso {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} (h : p.AsyncFellowTravels K q) (f : X ≃g Y) :
    (p.map f.toHom).AsyncFellowTravels K (q.map f.toHom) :=
  h.map f.toHom

/-- Graph isomorphisms preserve and reflect `SimpleGraph.Walk.AsyncFellowTravels`. -/
@[simp] theorem asyncFellowTravels_map_iso_iff (f : X ≃g Y) {K : ℝ} {u₁ v₁ u₂ v₂ : V}
    {p : X.Walk u₁ v₁} {q : X.Walk u₂ v₂} :
    (p.map f.toHom).AsyncFellowTravels K (q.map f.toHom) ↔ p.AsyncFellowTravels K q := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.map_iso f⟩
  obtain ⟨f₀, g₀, hf₀, hg₀, hpq₀, hqp₀⟩ := h
  let ep : Fin (p.length + 1) ≃o Fin ((p.map f.toHom).length + 1) :=
    Fin.castOrderIso (by rw [length_map])
  let eq : Fin (q.length + 1) ≃o Fin ((q.map f.toHom).length + 1) :=
    Fin.castOrderIso (by rw [length_map])
  refine ⟨eq.symm ∘ f₀ ∘ ep, ep.symm ∘ g₀ ∘ eq,
    eq.symm.monotone.comp (hf₀.comp ep.monotone),
    ep.symm.monotone.comp (hg₀.comp eq.monotone),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi := hpq₀ (ep i)
    simp only [ep, eq, getVert_map] at hi ⊢
    exact (f.walkDistLe_iff).mp hi
  · have hj := hqp₀ (eq j)
    simp only [ep, eq, getVert_map] at hj ⊢
    exact (f.walkDistLe_iff).mp hj

private def spliceWalkReparam {a₁ b₁ a₂ b₂ : ℕ}
    (f₁ : Fin (a₁ + 1) → Fin (a₂ + 1)) (f₂ : Fin (b₁ + 1) → Fin (b₂ + 1))
    (i : Fin ((a₁ + b₁) + 1)) : Fin ((a₂ + b₂) + 1) :=
  if h : i.val < a₁ then
    ⟨(f₁ ⟨i.val, Nat.lt_succ_of_lt h⟩).val, by omega⟩
  else
    ⟨a₂ + (f₂ ⟨i.val - a₁, by omega⟩).val, by omega⟩

private lemma spliceWalkReparam_mono {a₁ b₁ a₂ b₂ : ℕ}
    {f₁ : Fin (a₁ + 1) → Fin (a₂ + 1)} {f₂ : Fin (b₁ + 1) → Fin (b₂ + 1)}
    (hf₁ : Monotone f₁) (hf₂ : Monotone f₂) :
    Monotone (spliceWalkReparam f₁ f₂) := by
  intro i j hij
  have hij_val : i.val ≤ j.val := hij
  rw [Fin.le_iff_val_le_val]
  simp only [spliceWalkReparam]
  split_ifs with hi hj
  · exact hf₁ hij_val
  · simp only
    have hlt := (f₁ ⟨i.val, Nat.lt_succ_of_lt hi⟩).isLt
    omega
  · omega
  · simp only
    have hsub : i.val - a₁ ≤ j.val - a₁ := Nat.sub_le_sub_right hij_val a₁
    exact Nat.add_le_add_left (hf₂ hsub) a₂

/-- Concatenation congruence for `SimpleGraph.Walk.AsyncFellowTravels`: if `p₁` asynchronously
$K$-fellow travels with `q₁` and `p₂` asynchronously $K$-fellow travels with `q₂`, then the
concatenated walks `p₁.append p₂` and `q₁.append q₂` asynchronously $K$-fellow travel. -/
theorem AsyncFellowTravels.append {K : ℝ} {u₁ v₁ w₁ u₂ v₂ w₂ : V}
    {p₁ : X.Walk u₁ v₁} {p₂ : X.Walk v₁ w₁}
    {q₁ : X.Walk u₂ v₂} {q₂ : X.Walk v₂ w₂}
    (h₁ : p₁.AsyncFellowTravels K q₁) (h₂ : p₂.AsyncFellowTravels K q₂) :
    (p₁.append p₂).AsyncFellowTravels K (q₁.append q₂) := by
  obtain ⟨f₁, g₁, hf₁, hg₁, hpq₁, hqp₁⟩ := h₁
  obtain ⟨f₂, g₂, hf₂, hg₂, hpq₂, hqp₂⟩ := h₂
  let ep : Fin ((p₁.append p₂).length + 1) ≃o Fin ((p₁.length + p₂.length) + 1) :=
    Fin.castOrderIso (by rw [length_append])
  let eq : Fin ((q₁.append q₂).length + 1) ≃o Fin ((q₁.length + q₂.length) + 1) :=
    Fin.castOrderIso (by rw [length_append])
  let F := spliceWalkReparam f₁ f₂
  let G := spliceWalkReparam g₁ g₂
  have hF_mono : Monotone F := spliceWalkReparam_mono hf₁ hf₂
  have hG_mono : Monotone G := spliceWalkReparam_mono hg₁ hg₂
  refine ⟨eq.symm ∘ F ∘ ep, ep.symm ∘ G ∘ eq,
    eq.symm.monotone.comp (hF_mono.comp ep.monotone),
    ep.symm.monotone.comp (hG_mono.comp eq.monotone),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · have hi_bound : i.val < p₁.length + p₂.length + 1 := (ep i).isLt
    change X.WalkDistLe K ((p₁.append p₂).getVert i.val) ((q₁.append q₂).getVert (F (ep i)).val)
    by_cases hi : i.val < p₁.length
    · have hFi : (F (ep i)).val = (f₁ ⟨i.val, Nat.lt_succ_of_lt hi⟩).val := by
        simp [F, spliceWalkReparam, ep, hi]
      have hle : (f₁ ⟨i.val, Nat.lt_succ_of_lt hi⟩).val ≤ q₁.length :=
        Nat.lt_succ_iff.mp (f₁ ⟨i.val, Nat.lt_succ_of_lt hi⟩).isLt
      rw [getVert_append, hFi, getVert_append']
      simp only [hi, ↓reduceIte, hle]
      exact hpq₁ ⟨i.val, Nat.lt_succ_of_lt hi⟩
    · have hi_sub : i.val - p₁.length < p₂.length + 1 := by omega
      have hFi : (F (ep i)).val = q₁.length + (f₂ ⟨i.val - p₁.length, hi_sub⟩).val := by
        simp [F, spliceWalkReparam, ep, hi]
      rw [getVert_append, hFi, getVert_append]
      simp only [hi, ↓reduceIte]
      split_ifs with hlt
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact hpq₂ ⟨i.val - p₁.length, hi_sub⟩
  · have hj_bound : j.val < q₁.length + q₂.length + 1 := (eq j).isLt
    change X.WalkDistLe K ((q₁.append q₂).getVert j.val) ((p₁.append p₂).getVert (G (eq j)).val)
    by_cases hj : j.val < q₁.length
    · have hGj : (G (eq j)).val = (g₁ ⟨j.val, Nat.lt_succ_of_lt hj⟩).val := by
        simp [G, spliceWalkReparam, eq, hj]
      have hle : (g₁ ⟨j.val, Nat.lt_succ_of_lt hj⟩).val ≤ p₁.length :=
        Nat.lt_succ_iff.mp (g₁ ⟨j.val, Nat.lt_succ_of_lt hj⟩).isLt
      rw [getVert_append, hGj, getVert_append']
      simp only [hj, ↓reduceIte, hle]
      exact hqp₁ ⟨j.val, Nat.lt_succ_of_lt hj⟩
    · have hj_sub : j.val - q₁.length < q₂.length + 1 := by omega
      have hGj : (G (eq j)).val = p₁.length + (g₂ ⟨j.val - q₁.length, hj_sub⟩).val := by
        simp [G, spliceWalkReparam, eq, hj]
      rw [getVert_append, hGj, getVert_append]
      simp only [hj, ↓reduceIte]
      split_ifs with hlt
      · omega
      · rw [Nat.add_sub_cancel_left]
        exact hqp₂ ⟨j.val - q₁.length, hj_sub⟩

/-- Prepending a common prefix walk $r$ preserves asynchronous $K$-fellow travelling. -/
theorem AsyncFellowTravels.append_left {K : ℝ} {u v w₁ w₂ : V}
    (r : X.Walk u v) {p : X.Walk v w₁} {q : X.Walk v w₂}
    (h : p.AsyncFellowTravels K q) :
    (r.append p).AsyncFellowTravels K (r.append q) :=
  (AsyncFellowTravels.refl h.nonneg r).append h

/-- Appending a common suffix walk $r$ preserves asynchronous $K$-fellow travelling. -/
theorem AsyncFellowTravels.append_right {K : ℝ} {u₁ u₂ v w : V}
    {p : X.Walk u₁ v} {q : X.Walk u₂ v} (h : p.AsyncFellowTravels K q) (r : X.Walk v w) :
    (p.append r).AsyncFellowTravels K (q.append r) :=
  h.append (AsyncFellowTravels.refl h.nonneg r)

end AsyncFellowTravels

end Walk

/-! ### 4. Falsification by Fellow Traveller Property for Graphs -/

section GraphFFTP
variable {V W : Type*} {X : SimpleGraph V} {Y : SimpleGraph W}

/-- Quantitative falsification by fellow traveller property (FFTP) for a simple graph $X$ with
constant $K \in \mathbb{R}$: $0 \le K$ and every non-geodesic walk $p$ in $X$ admits a strictly
shorter walk $q$ with the same endpoints that asynchronously $K$-fellow travels with $p$. -/
def HasFFTPWith {V : Type*} (K : ℝ) (X : SimpleGraph V) : Prop :=
  0 ≤ K ∧ ∀ ⦃u v : V⦄ (p : X.Walk u v), ¬ p.IsGeodesic →
    ∃ q : X.Walk u v, q.length < p.length ∧ p.AsyncFellowTravels K q

/-- Definitional unfolding of `SimpleGraph.HasFFTPWith`. -/
lemma hasFFTPWith_def (K : ℝ) (X : SimpleGraph V) :
    X.HasFFTPWith K = (0 ≤ K ∧ ∀ ⦃u v : V⦄ (p : X.Walk u v), ¬ p.IsGeodesic →
      ∃ q : X.Walk u v, q.length < p.length ∧ p.AsyncFellowTravels K q) := rfl

/-- Logical characterization of `SimpleGraph.HasFFTPWith`. -/
@[simp, grind =] lemma hasFFTPWith_iff {K : ℝ} :
    X.HasFFTPWith K ↔ 0 ≤ K ∧ ∀ ⦃u v : V⦄ (p : X.Walk u v), ¬ p.IsGeodesic →
      ∃ q : X.Walk u v, q.length < p.length ∧ p.AsyncFellowTravels K q := Iff.rfl

/-- Existential falsification by fellow traveller property (FFTP) for a simple graph $X$. -/
def HasFFTP {V : Type*} (X : SimpleGraph V) : Prop :=
  ∃ K : ℝ, X.HasFFTPWith K

/-- Definitional unfolding of `SimpleGraph.HasFFTP`. -/
lemma hasFFTP_def (X : SimpleGraph V) :
    X.HasFFTP = (∃ K : ℝ, X.HasFFTPWith K) := rfl

/-- Logical characterization of `SimpleGraph.HasFFTP`. -/
@[simp, grind =] lemma hasFFTP_iff :
    X.HasFFTP ↔ ∃ K : ℝ, X.HasFFTPWith K := Iff.rfl

/-- Nonnegativity of the FFTP constant. -/
lemma HasFFTPWith.nonneg {K : ℝ} (h : X.HasFFTPWith K) : 0 ≤ K := h.1

/-- Any quantitative `HasFFTPWith K` witness yields `HasFFTP`. -/
lemma HasFFTPWith.hasFFTP {K : ℝ} (h : X.HasFFTPWith K) : X.HasFFTP := ⟨K, h⟩

/-- Monotonicity of `SimpleGraph.HasFFTPWith` in the constant $K$. -/
lemma HasFFTPWith.mono {K₁ K₂ : ℝ} (h : X.HasFFTPWith K₁) (hK : K₁ ≤ K₂) :
    X.HasFFTPWith K₂ := by
  refine ⟨h.1.trans hK, fun u v p hp ↦ ?_⟩
  obtain ⟨q, hlen, hft⟩ := h.2 p hp
  exact ⟨q, hlen, hft.mono hK⟩

/-- A simple graph $X$ satisfies `HasFFTP` if and only if it satisfies `HasFFTPWith (K : ℝ)` for
some natural number $K \in \mathbb{N}$. -/
theorem hasFFTP_iff_exists_nat :
    X.HasFFTP ↔ ∃ K : ℕ, X.HasFFTPWith (K : ℝ) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ?_, fun ⟨K, hK⟩ ↦ ⟨K, hK⟩⟩
  obtain ⟨N, hKN⟩ := exists_nat_ge K
  exact ⟨N, hK.mono hKN⟩

/-- Transfer of `SimpleGraph.HasFFTPWith` along a graph isomorphism. -/
lemma HasFFTPWith.of_iso {K : ℝ} (h : X.HasFFTPWith K) (f : X ≃g Y) :
    Y.HasFFTPWith K := by
  refine ⟨h.1, fun u v p hp ↦ ?_⟩
  let p₀ : X.Walk (f.symm u) (f.symm v) := p.map f.symm.toHom
  have hp₀ : ¬ p₀.IsGeodesic := by
    rwa [Walk.isGeodesic_map_iso_iff f.symm]
  obtain ⟨q₀, hlen₀, f₀, g₀, hf₀, hg₀, hpq₀, hqp₀⟩ := h.2 p₀ hp₀
  let q : Y.Walk u v := (q₀.map f.toHom).copy (f.apply_symm_apply u) (f.apply_symm_apply v)
  let ep : Fin (p.length + 1) ≃o Fin (p₀.length + 1) :=
    Fin.castOrderIso (by simp [p₀])
  let eq : Fin (q.length + 1) ≃o Fin (q₀.length + 1) :=
    Fin.castOrderIso (by simp [q])
  refine ⟨q, ?_, eq.symm ∘ f₀ ∘ ep, ep.symm ∘ g₀ ∘ eq,
    eq.symm.monotone.comp (hf₀.comp ep.monotone),
    ep.symm.monotone.comp (hg₀.comp eq.monotone),
    fun i ↦ ?_, fun j ↦ ?_⟩
  · simp only [q, Walk.length_copy, Walk.length_map]
    exact hlen₀.trans_eq (Walk.length_map _ _)
  · have hi := (hpq₀ (ep i)).map f.toHom
    simpa [p₀, q, ep, eq] using hi
  · have hj := (hqp₀ (eq j)).map f.toHom
    simpa [p₀, q, ep, eq] using hj

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasFFTPWith`. -/
theorem Iso.hasFFTPWith_iff (f : X ≃g Y) {K : ℝ} :
    X.HasFFTPWith K ↔ Y.HasFFTPWith K :=
  ⟨fun h ↦ h.of_iso f, fun h ↦ h.of_iso f.symm⟩

/-- Graph isomorphisms preserve and reflect `SimpleGraph.HasFFTP`. -/
theorem Iso.hasFFTP_iff (f : X ≃g Y) :
    X.HasFFTP ↔ Y.HasFFTP :=
  exists_congr fun _ ↦ f.hasFFTPWith_iff

/-- Iterated shortening to a geodesic under `SimpleGraph.HasFFTPWith`: if `X.HasFFTPWith K` and
`p : X.Walk u v` has length at most `X.dist u v + m`, then there exists a geodesic walk
`q : X.Walk u v` (`q.IsGeodesic` and `q.length = X.dist u v`) such that `p` asynchronously
`(m * K)`-fellow travels with `q`. -/
theorem HasFFTPWith.exists_isGeodesic_of_length_le_dist_add {K : ℝ}
    (h : X.HasFFTPWith K) {u v : V} (m : ℕ) (p : X.Walk u v)
    (hlen : p.length ≤ X.dist u v + m) :
    ∃ q : X.Walk u v, q.IsGeodesic ∧ q.length = X.dist u v ∧
      p.AsyncFellowTravels ((m : ℝ) * K) q := by
  induction m generalizing p with
  | zero =>
    have hp_geo : p.IsGeodesic :=
      Walk.isGeodesic_iff.mpr (le_antisymm (by simpa using hlen) (dist_le p))
    refine ⟨p, hp_geo, hp_geo, ?_⟩
    simpa using Walk.AsyncFellowTravels.refl (le_rfl : (0 : ℝ) ≤ 0) p
  | succ m ih =>
    by_cases hp_geo : p.IsGeodesic
    · refine ⟨p, hp_geo, hp_geo, ?_⟩
      exact Walk.AsyncFellowTravels.refl (mul_nonneg (Nat.cast_nonneg _) h.nonneg) p
    · obtain ⟨p₁, hlt, hft₁⟩ := h.2 p hp_geo
      have hlen₁ : p₁.length ≤ X.dist u v + m := by omega
      obtain ⟨q, hq_geo, hq_len, hft₂⟩ := ih p₁ hlen₁
      refine ⟨q, hq_geo, hq_len, ?_⟩
      have hcomb := hft₁.trans hft₂
      have heq : K + (m : ℝ) * K = ((m + 1 : ℕ) : ℝ) * K := by push_cast; ring
      exact heq ▸ hcomb

/-- Two-step geodesic shortening under `SimpleGraph.HasFFTPWith`: if `X.HasFFTPWith K` and
`p.length ≤ X.dist u v + 2`, there exists a geodesic walk `q : X.Walk u v` with
`q.length = X.dist u v` such that `p` asynchronously `(2 * K)`-fellow travels with `q`. -/
theorem HasFFTPWith.exists_isGeodesic_of_length_le_dist_add_two {K : ℝ}
    (h : X.HasFFTPWith K) {u v : V} (p : X.Walk u v)
    (hlen : p.length ≤ X.dist u v + 2) :
    ∃ q : X.Walk u v, q.IsGeodesic ∧ q.length = X.dist u v ∧
      p.AsyncFellowTravels (2 * K) q := by
  simpa using h.exists_isGeodesic_of_length_le_dist_add 2 p hlen

/-! ### 5. Graph FFTP Models (Finite Graphs and Trees) and Sharpness -/

/-- Every connected simple graph on a finite vertex set satisfies `HasFFTPWith (Nat.card V)`. -/
theorem Connected.hasFFTPWith_natCard [Finite V] (hconn : X.Connected) :
    X.HasFFTPWith (Nat.card V : ℝ) := by
  have : Fintype V := Fintype.ofFinite V
  refine ⟨Nat.cast_nonneg _, fun u v p hp ↦ ?_⟩
  obtain ⟨q, hq_path, hq_len⟩ := hconn.exists_path_of_dist u v
  have hlt : q.length < p.length := by
    have hle : q.length ≤ p.length := hq_len ▸ dist_le p
    refine lt_of_le_of_ne hle fun heq ↦ hp ?_
    exact Walk.isGeodesic_iff.mpr (heq.symm.trans hq_len)
  have hbound : ∀ x y : V, X.WalkDistLe (Nat.card V : ℝ) x y := fun x y ↦ by
    obtain ⟨r, hr_path, _⟩ := hconn.exists_path_of_dist x y
    refine ⟨r, ?_⟩
    have hr_lt : r.length < Fintype.card V := hr_path.length_lt
    rw [Nat.card_eq_fintype_card]
    exact_mod_cast hr_lt.le
  refine ⟨q, hlt,
    fun _ ↦ 0, fun _ ↦ 0,
    monotone_const, monotone_const,
    fun i ↦ hbound _ _, fun j ↦ hbound _ _⟩

/-- Every connected simple graph on a finite vertex type satisfies `SimpleGraph.HasFFTP`. -/
theorem Connected.hasFFTP_of_finite [Finite V] (hconn : X.Connected) : X.HasFFTP :=
  hconn.hasFFTPWith_natCard.hasFFTP

private lemma asyncFellowTravels_one_backtrack {u w v : V}
    (hadj₁ : X.Adj u w) (hadj₂ : X.Adj w u) (q : X.Walk u v) :
    (Walk.cons hadj₁ (Walk.cons hadj₂ q)).AsyncFellowTravels 1 q := by
  let p := Walk.cons hadj₁ (Walk.cons hadj₂ q)
  let f : Fin (p.length + 1) → Fin (q.length + 1) := fun i ↦
    ⟨i.val - 2, by
      have hi := i.isLt
      simp only [p, Walk.length_cons] at hi
      omega⟩
  let g : Fin (q.length + 1) → Fin (p.length + 1) := fun j ↦
    ⟨j.val + 2, by
      have hj := j.isLt
      simp only [p, Walk.length_cons]
      omega⟩
  have hf : Monotone f := fun i j hij ↦ Nat.sub_le_sub_right hij 2
  have hg : Monotone g := fun i j hij ↦ Nat.add_le_add_right hij 2
  refine ⟨f, g, hf, hg, fun i ↦ ?_, fun j ↦ ?_⟩
  · rcases i with ⟨_ | _ | k, hk⟩
    · simp only [f, Nat.zero_sub, Walk.getVert_zero]
      exact WalkDistLe.refl zero_le_one u
    · simp only [f, show 1 - 2 = 0 by rfl, Walk.getVert_cons_succ, Walk.getVert_zero]
      exact WalkDistLe.of_adj le_rfl hadj₂
    · simp only [f, Walk.getVert_cons_succ]
      exact WalkDistLe.refl zero_le_one (q.getVert k)
  · rcases j with ⟨k, hk⟩
    simp only [g, Walk.getVert_cons_succ]
    exact WalkDistLe.refl zero_le_one (q.getVert k)

private lemma IsAcyclic.exists_shortening_of_not_isPath (hA : X.IsAcyclic) :
    ∀ {u v : V} (p : X.Walk u v), ¬ p.IsPath →
      ∃ q : X.Walk u v, q.length < p.length ∧ p.AsyncFellowTravels 1 q
  | _, _, .nil, hnp => (hnp Walk.IsPath.nil).elim
  | u, v, .cons (v := w) hadj r, hnp => by
    by_cases hr : r.IsPath
    · have hu_mem : u ∈ r.support := by
        by_contra hu_notMem
        exact hnp ((Walk.cons_isPath_iff hadj r).mpr ⟨hr, hu_notMem⟩)
      have hu_snd : u = r.snd := hA.eq_snd_of_adj_start hr hadj.symm hu_mem
      cases r with
      | nil =>
        simp only [Walk.support_nil, List.mem_singleton] at hu_mem
        exact (hadj.ne hu_mem).elim
      | @cons _ z _ hadj₂ q' =>
        have huz : u = z := by simpa using hu_snd
        subst huz
        exact ⟨q', by simp, asyncFellowTravels_one_backtrack hadj hadj₂ q'⟩
    · obtain ⟨q₀, hlt, hft⟩ := hA.exists_shortening_of_not_isPath r hr
      refine ⟨Walk.cons hadj q₀, Nat.succ_lt_succ hlt, ?_⟩
      simpa using hft.append_left hadj.toWalk

/-- On an acyclic graph, every simple path is geodesic. -/
theorem IsAcyclic.isGeodesic_of_isPath (hA : X.IsAcyclic) {u v : V} {p : X.Walk u v}
    (hp : p.IsPath) : p.IsGeodesic := by
  rw [Walk.isGeodesic_iff]
  obtain ⟨q, hq_path, hq_len⟩ := p.reachable.exists_path_of_dist
  have hpq : p = q := Subtype.ext_iff.mp ((hA.subsingleton_path u v).elim ⟨p, hp⟩ ⟨q, hq_path⟩)
  exact hpq ▸ hq_len

/-- Every combinatorial tree satisfies `SimpleGraph.HasFFTPWith 1`. -/
theorem IsTree.hasFFTPWith_one (hT : X.IsTree) : X.HasFFTPWith 1 := by
  refine ⟨zero_le_one, fun u v p hp ↦ ?_⟩
  have hnp : ¬ p.IsPath := fun hpath ↦ hp (hT.isAcyclic.isGeodesic_of_isPath hpath)
  exact hT.isAcyclic.exists_shortening_of_not_isPath p hnp

/-- Every combinatorial tree satisfies `SimpleGraph.HasFFTP`. -/
theorem IsTree.hasFFTP (hT : X.IsTree) : X.HasFFTP :=
  hT.hasFFTPWith_one.hasFFTP

/-- Sharpness witness for the tree fellow-travelling constant $1$: the complete graph on two
vertices (which is a single-edge tree) does not satisfy `HasFFTPWith 0`. -/
theorem not_hasFFTPWith_zero_completeGraph_fin_two :
    ¬ (completeGraph (Fin 2)).HasFFTPWith 0 := by
  intro h0
  have hadj01 : (completeGraph (Fin 2)).Adj 0 1 := by simp
  have hadj10 : (completeGraph (Fin 2)).Adj 1 0 := by simp
  let p : (completeGraph (Fin 2)).Walk 0 0 := .cons hadj01 (.cons hadj10 .nil)
  have hp_not_geo : ¬ p.IsGeodesic := by
    intro hp
    have hle := Walk.isGeodesic_iff_forall_length_le.mp hp .nil
    simp [p] at hle
  obtain ⟨q, hq_lt, f, _, _, _, hfp, _⟩ := h0.2 p hp_not_geo
  have hplen : p.length = 2 := rfl
  rw [hplen] at hq_lt
  have hq0 : q = .nil := by
    cases q with
    | nil => rfl
    | @cons _ w _ hw r =>
      cases r with
      | nil => exact (hw.ne rfl).elim
      | cons _ _ => simp at hq_lt
  subst hq0
  let i₁ : Fin (p.length + 1) := ⟨1, by simp [p]⟩
  obtain ⟨r, hr⟩ := hfp i₁
  have hr_len0 : r.length = 0 := by
    have hnat : r.length ≤ 0 := by exact_mod_cast hr
    omega
  have heq : p.getVert i₁.val =
      (.nil : (completeGraph (Fin 2)).Walk (0 : Fin 2) 0).getVert (f i₁).val :=
    (Walk.length_eq_zero_iff.mp hr_len0).eq
  have hp1 : p.getVert i₁.val = 1 := rfl
  have hq0_vert : (.nil : (completeGraph (Fin 2)).Walk (0 : Fin 2) 0).getVert (f i₁).val = 0 :=
    by simp
  rw [hp1, hq0_vert] at heq
  exact one_ne_zero heq

end GraphFFTP

/-! ### 6. Inversion Isomorphism and Word-Length Metric for `SimpleGraph.mulCayley` -/

section MulCayley
variable {G : Type*} [Group G]

/-- Group inversion $x \mapsto x^{-1}$ as a graph isomorphism from `SimpleGraph.mulCayley S` onto
`SimpleGraph.rightCayley S` (inverse to `SimpleGraph.rightCayleyInvIso S`). -/
def mulCayleyRightCayleyInvIso (S : Set G) : mulCayley S ≃g rightCayley S :=
  (rightCayleyInvIso S).symm

/-- Definitional unfolding of `SimpleGraph.mulCayleyRightCayleyInvIso`. -/
lemma mulCayleyRightCayleyInvIso_def (S : Set G) :
    mulCayleyRightCayleyInvIso S = (rightCayleyInvIso S).symm := rfl

/-- Evaluation of `SimpleGraph.mulCayleyRightCayleyInvIso` at $x \in G$. -/
@[simp, grind =] lemma mulCayleyRightCayleyInvIso_apply (S : Set G) (x : G) :
    mulCayleyRightCayleyInvIso S x = x⁻¹ := rfl

/-- Inverse evaluation of `SimpleGraph.mulCayleyRightCayleyInvIso` at $x \in G$. -/
@[simp, grind =] lemma mulCayleyRightCayleyInvIso_symm_apply (S : Set G) (x : G) :
    (mulCayleyRightCayleyInvIso S).symm x = x⁻¹ := rfl

/-- Replacing $S$ by its unital symmetrization `Group.symmUnit S` leaves
`SimpleGraph.mulCayley` unchanged. -/
@[simp] theorem mulCayley_symmUnit (S : Set G) :
    mulCayley (Group.symmUnit S) = mulCayley S := by
  ext u v
  simp only [mulCayley_adj, Group.mem_symmUnit_iff, mul_inv_rev, inv_inv]
  refine and_congr_right fun hne ↦ ?_
  have huv : u⁻¹ * v ≠ 1 := mt inv_mul_eq_one.mp hne
  have hvu : v⁻¹ * u ≠ 1 := mt inv_mul_eq_one.mp hne.symm
  simp only [huv, hvu, or_false]
  tauto

/-- When $\langle S \rangle = G$, the Cayley graph `SimpleGraph.mulCayley S` is connected. -/
theorem connected_mulCayley_of_closure_eq_top {S : Set G} (hGen : Subgroup.closure S = ⊤) :
    (mulCayley S).Connected :=
  (rightCayleyInvIso S).connected_iff.mp (connected_rightCayley_of_closure_eq_top hGen)

/-- When $\langle S \rangle = G$, shortest-walk distance in `SimpleGraph.mulCayley S`
satisfies `(mulCayley S).dist u v = Group.wordLength S (u⁻¹ * v)` for all $u, v \in G$. -/
theorem dist_mulCayley_eq_wordLength {S : Set G} (hGen : Subgroup.closure S = ⊤) (u v : G) :
    (mulCayley S).dist u v = Group.wordLength S (u⁻¹ * v) := by
  have hSym : Group.IsSymmetricGeneratingSet (Group.symmUnit S) :=
    ⟨Group.inv_symmUnit S, by simpa using hGen⟩
  have hiso := (mulCayleyRightCayleyInvIso (Group.symmUnit S)).dist_eq u v
  rw [mulCayleyRightCayleyInvIso_apply, mulCayleyRightCayleyInvIso_apply,
    mulCayley_symmUnit] at hiso
  rw [← hiso, dist_rightCayley_eq_wordLength hSym, inv_inv]
  have hsymm_idem : Group.symmUnit (Group.symmUnit S) = Group.symmUnit S := by
    ext x; simp [Group.mem_symmUnit_iff]; tauto
  rw [← Group.wordLength_inv S (u⁻¹ * v), mul_inv_rev, inv_inv]
  simp [Group.wordLength_def, hsymm_idem]

/-- When $\langle S \rangle = G$, bounded walk distance in `SimpleGraph.mulCayley S` is
equivalent to `(Group.wordLength S (u⁻¹ * v) : ℝ) ≤ K`. -/
theorem walkDistLe_mulCayley_iff_wordLength_le {S : Set G}
    (hGen : Subgroup.closure S = ⊤) {K : ℝ} {u v : G} :
    (mulCayley S).WalkDistLe K u v ↔ (Group.wordLength S (u⁻¹ * v) : ℝ) ≤ K := by
  rw [(connected_mulCayley_of_closure_eq_top hGen).walkDistLe_iff_dist_le,
    dist_mulCayley_eq_wordLength hGen]

end MulCayley

end SimpleGraph

namespace MulEquiv

section MulCayleyIso
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Any multiplicative group isomorphism $\varphi \colon G_1 \simeq^* G_2$ induces a graph
isomorphism `SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (φ '' S)`. -/
def mulCayleyIso (φ : G₁ ≃* G₂) (S : Set G₁) :
    SimpleGraph.mulCayley S ≃g SimpleGraph.mulCayley (φ '' S) where
  toEquiv := φ.toEquiv
  map_rel_iff' {u v} := by
    change (SimpleGraph.mulCayley (φ '' S)).Adj (φ u) (φ v) ↔ (SimpleGraph.mulCayley S).Adj u v
    rw [SimpleGraph.mulCayley_adj, SimpleGraph.mulCayley_adj, φ.injective.ne_iff]
    refine and_congr_right' ⟨?_, ?_⟩
    · rintro (⟨s, hs, h⟩ | ⟨s, hs, h⟩)
      · refine Or.inl ?_
        have h' : φ (u⁻¹ * v) = φ s := by rw [map_mul, map_inv, h]
        exact φ.injective h' ▸ hs
      · refine Or.inr ?_
        have h' : φ (v⁻¹ * u) = φ s := by rw [map_mul, map_inv, h]
        exact φ.injective h' ▸ hs
    · rintro (h | h)
      · exact Or.inl ⟨u⁻¹ * v, h, by rw [map_mul, map_inv]⟩
      · exact Or.inr ⟨v⁻¹ * u, h, by rw [map_mul, map_inv]⟩

/-- Forward evaluation of `MulEquiv.mulCayleyIso`. -/
@[simp, grind =] lemma mulCayleyIso_apply (φ : G₁ ≃* G₂) (S : Set G₁) (g : G₁) :
    φ.mulCayleyIso S g = φ g := rfl

/-- Inverse evaluation of `MulEquiv.mulCayleyIso`. -/
@[simp, grind =] lemma mulCayleyIso_symm_apply (φ : G₁ ≃* G₂) (S : Set G₁) (g : G₂) :
    (φ.mulCayleyIso S).symm g = φ.symm g := rfl

end MulCayleyIso

end MulEquiv

namespace SimpleGraph

section IntCayleyTree

private lemma mulCayley_intSymmetricGenSet_adj_iff (a b : Multiplicative ℤ) :
    (mulCayley Group.intSymmetricGenSet).Adj a b ↔
      Multiplicative.toAdd b = Multiplicative.toAdd a + 1 ∨
        Multiplicative.toAdd a = Multiplicative.toAdd b + 1 := by
  rw [mulCayley_adj]
  simp only [ne_eq, ← Multiplicative.toAdd.injective.ne_iff, Group.mem_intSymmetricGenSet,
    ← Multiplicative.toAdd.injective.eq_iff, toAdd_mul, toAdd_inv, toAdd_ofAdd]
  omega

private lemma step_dir_of_isPath_mulCayley_int {a m b : Multiplicative ℤ}
    (hadj : (mulCayley Group.intSymmetricGenSet).Adj a m)
    (q : (mulCayley Group.intSymmetricGenSet).Walk m b)
    (hp : (Walk.cons hadj q).IsPath) :
    (Multiplicative.toAdd m = Multiplicative.toAdd a + 1 →
        Multiplicative.toAdd b = Multiplicative.toAdd a + (q.length + 1 : ℤ)) ∧
      (Multiplicative.toAdd a = Multiplicative.toAdd m + 1 →
        Multiplicative.toAdd a = Multiplicative.toAdd b + (q.length + 1 : ℤ)) := by
  induction q generalizing a with
  | nil => simp only [Walk.length_nil, Nat.cast_zero, zero_add]; exact ⟨id, id⟩
  | @cons m k b hadj₂ r ih =>
    obtain ⟨hp_tail, ha_notMem⟩ := (Walk.cons_isPath_iff hadj (.cons hadj₂ r)).mp hp
    have hak : Multiplicative.toAdd a ≠ Multiplicative.toAdd k := by
      intro heq
      exact ha_notMem (by simp [Multiplicative.toAdd.injective heq])
    have h1 := (mulCayley_intSymmetricGenSet_adj_iff a m).mp hadj
    have h2 := (mulCayley_intSymmetricGenSet_adj_iff m k).mp hadj₂
    obtain ⟨ih₁, ih₂⟩ := ih hadj₂ hp_tail
    simp only [Walk.length_cons, Nat.cast_add, Nat.cast_one]
    exact ⟨fun hm ↦ by have := ih₁ (by omega); omega,
      fun hm ↦ by have := ih₂ (by omega); omega⟩

/-- The Cayley graph `SimpleGraph.mulCayley Group.intSymmetricGenSet` on `Multiplicative ℤ` is a
combinatorial tree. -/
theorem isTree_mulCayley_intSymmetricGenSet :
    (mulCayley Group.intSymmetricGenSet).IsTree where
  connected := connected_mulCayley_of_closure_eq_top
    Group.isSymmetricGeneratingSet_intSymmetricGenSet.closure_eq_top
  isAcyclic v c hc := by
    cases c with
    | nil => exact hc.not_nil Walk.Nil.nil
    | @cons _ m _ hadj q =>
      have hq_path : q.IsPath := by simpa using hc.isPath_tail
      have hlen_ge : 3 ≤ (Walk.cons hadj q).length := hc.three_le_length
      cases q with
      | nil => simp at hlen_ge
      | @cons _ k _ hadj₂ r =>
        obtain ⟨h₁, h₂⟩ := step_dir_of_isPath_mulCayley_int hadj₂ r hq_path
        have hvm := (mulCayley_intSymmetricGenSet_adj_iff v m).mp hadj
        have hmk := (mulCayley_intSymmetricGenSet_adj_iff m k).mp hadj₂
        have : 1 ≤ r.length := by simpa using hlen_ge
        rcases hmk with hmk | hmk
        · have := h₁ hmk; omega
        · have := h₂ hmk; omega

end IntCayleyTree

end SimpleGraph

namespace Group

/-! ### 7. Falsification by Fellow Traveller Property for Groups -/

section GroupFFTP
variable {G : Type*} [Group G]

/-- Quantitative falsification by fellow traveller property (FFTP) for a group $G$ with respect to
a subset $S \subseteq G$ and constant $K \in \mathbb{R}$, defined as
`(SimpleGraph.mulCayley S).HasFFTPWith K`. -/
def HasFFTPWith (K : ℝ) (S : Set G) : Prop :=
  (SimpleGraph.mulCayley S).HasFFTPWith K

/-- Definitional unfolding of `Group.HasFFTPWith`. -/
lemma hasFFTPWith_def (K : ℝ) (S : Set G) :
    HasFFTPWith K S = (SimpleGraph.mulCayley S).HasFFTPWith K := rfl

/-- Logical characterization of `Group.HasFFTPWith`. -/
@[simp, grind =] lemma hasFFTPWith_iff {K : ℝ} {S : Set G} :
    HasFFTPWith K S ↔ (SimpleGraph.mulCayley S).HasFFTPWith K := Iff.rfl

/-- Existential falsification by fellow traveller property (FFTP) for a group $G$ with respect to
a subset $S \subseteq G$, defined as `(SimpleGraph.mulCayley S).HasFFTP`. -/
def HasFFTP (S : Set G) : Prop :=
  (SimpleGraph.mulCayley S).HasFFTP

/-- Definitional unfolding of `Group.HasFFTP`. -/
lemma hasFFTP_def (S : Set G) :
    HasFFTP S = (SimpleGraph.mulCayley S).HasFFTP := rfl

/-- Logical characterization of `Group.HasFFTP`. -/
@[simp, grind =] lemma hasFFTP_iff {S : Set G} :
    HasFFTP S ↔ (SimpleGraph.mulCayley S).HasFFTP := Iff.rfl

/-- `Group.HasFFTP S` holds if and only if `Group.HasFFTPWith K S` holds for some
$K \in \mathbb{R}$. -/
lemma hasFFTP_iff_exists {S : Set G} :
    HasFFTP S ↔ ∃ K : ℝ, HasFFTPWith K S := Iff.rfl

/-- `Group.HasFFTP S` holds if and only if `Group.HasFFTPWith (K : ℝ) S` holds for some
$K \in \mathbb{N}$. -/
theorem hasFFTP_iff_exists_nat {S : Set G} :
    HasFFTP S ↔ ∃ K : ℕ, HasFFTPWith (K : ℝ) S :=
  SimpleGraph.hasFFTP_iff_exists_nat

/-- Any quantitative `Group.HasFFTPWith K S` witness yields `Group.HasFFTP S`. -/
lemma HasFFTPWith.hasFFTP {K : ℝ} {S : Set G} (h : HasFFTPWith K S) : HasFFTP S :=
  SimpleGraph.HasFFTPWith.hasFFTP h

/-- Monotonicity of `Group.HasFFTPWith` in the constant $K$. -/
lemma HasFFTPWith.mono {K₁ K₂ : ℝ} {S : Set G} (h : HasFFTPWith K₁ S) (hK : K₁ ≤ K₂) :
    HasFFTPWith K₂ S :=
  SimpleGraph.HasFFTPWith.mono h hK

/-- Every finite group satisfies `Group.HasFFTPWith (Nat.card G) S` with respect to any generating
subset $S \subseteq G$. -/
theorem hasFFTPWith_natCard_of_finite [Finite G] {S : Set G} (hGen : Subgroup.closure S = ⊤) :
    HasFFTPWith (Nat.card G : ℝ) S :=
  (SimpleGraph.connected_mulCayley_of_closure_eq_top hGen).hasFFTPWith_natCard

/-- Every finite group satisfies `Group.HasFFTP` with respect to any generating subset
$S \subseteq G$. -/
theorem hasFFTP_of_finite [Finite G] {S : Set G} (hGen : Subgroup.closure S = ⊤) :
    HasFFTP S :=
  (SimpleGraph.connected_mulCayley_of_closure_eq_top hGen).hasFFTP_of_finite

end GroupFFTP

section IntGroupFFTP

/-- Infinite-group model: `Multiplicative ℤ` with the standard symmetric generating set
`Group.intSymmetricGenSet` satisfies `Group.HasFFTPWith 1`. -/
theorem hasFFTPWith_one_intSymmetricGenSet :
    HasFFTPWith 1 intSymmetricGenSet :=
  SimpleGraph.isTree_mulCayley_intSymmetricGenSet.hasFFTPWith_one

/-- Infinite-group model: `Multiplicative ℤ` with `Group.intSymmetricGenSet` satisfies
`Group.HasFFTP`. -/
theorem hasFFTP_intSymmetricGenSet :
    HasFFTP intSymmetricGenSet :=
  hasFFTPWith_one_intSymmetricGenSet.hasFFTP

end IntGroupFFTP

end Group

namespace MulEquiv

section GroupFFTPInvariance
variable {G₁ G₂ : Type*} [Group G₁] [Group G₂]

/-- Multiplicative group isomorphisms preserve and reflect `Group.HasFFTPWith`. -/
theorem hasFFTPWith_iff (φ : G₁ ≃* G₂) {K : ℝ} {S : Set G₁} :
    Group.HasFFTPWith K S ↔ Group.HasFFTPWith K (φ '' S) :=
  (φ.mulCayleyIso S).hasFFTPWith_iff

/-- Multiplicative group isomorphisms preserve and reflect `Group.HasFFTP`. -/
theorem hasFFTP_iff (φ : G₁ ≃* G₂) {S : Set G₁} :
    Group.HasFFTP S ↔ Group.HasFFTP (φ '' S) :=
  (φ.mulCayleyIso S).hasFFTP_iff

end GroupFFTPInvariance

end MulEquiv

end
