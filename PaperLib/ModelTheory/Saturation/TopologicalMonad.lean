module

public import PaperLib.ModelTheory.Saturation.AlgebraicStar
public import Mathlib.GroupTheory.QuotientGroup.Basic
public import Mathlib.Topology.Algebra.Group.Basic

/-!
# Topological Monads, Standard Part Homomorphisms, and Robinson Criteria

This module develops topological monads $\mu(g)$, nearstandard elements $\mathrm{NS}(G)$,
infinitesimal proximity $x \approx y$, standard part group homomorphisms, and Abraham Robinson's
nonstandard characterizations of topology and continuity on ultrapowers ^{*}G = G^I / \mathcal{U}$.

## Main declarations

- `Ultrafilter.monadSet`, `Ultrafilter.nearstandard`, `Ultrafilter.InfinitesimallyClose`,
  `Ultrafilter.st`: topological monad $\mu(g)$, nearstandard set $\mathrm{NS}(G)$, infinitesimal
  proximity $x \approx y$, and standard part map $\mathrm{st} : {}^{*}G \to G$.
- `Ultrafilter.disjoint_monadSet`, `Ultrafilter.existsUnique_mem_monadSet`,
  `Ultrafilter.IsSaturatedUltrapower.t2Space_iff_disjoint_monadSet`,
  `Ultrafilter.const_mem_monadSet_pure_iff_specializes`, `Ultrafilter.monadSet_pure_eq_singleton`,
  `Ultrafilter.not_disjoint_monadSet_pure_top`,
  `Ultrafilter.IsSaturatedUltrapower.exists_mem_monadSet_ne_const`,
  `Ultrafilter.exists_ne_infinitesimallyClose_baire`: Hausdorff separation, principal vs. saturated
  monads, and non-trivial infinitesimal witnesses.
- `Ultrafilter.nearstandardMulSubgroup`, `Ultrafilter.nearstandardSubgroup`,
  `Ultrafilter.oneMonadSubgroup`, `Ultrafilter.zeroMonadSubgroup`, `Ultrafilter.stMonoidHom`,
  `Ultrafilter.stAddMonoidHom`, `Ultrafilter.ker_stMonoidHom`, `Ultrafilter.ker_stAddMonoidHom`,
  `Ultrafilter.quotientKerStMulEquiv`, `Ultrafilter.quotientKerStEquiv`: nearstandard and
  infinitesimal subgroups, standard part homomorphism, and $\mathrm{NS}(G) / \mu(1) \simeq G$.
- `Ultrafilter.IsSaturatedUltrapower.isOpen_tfae`,
  `Ultrafilter.IsSaturatedUltrapower.mem_closure_iff_starSet_inter_monadSet_nonempty`,
  `Ultrafilter.IsSaturatedUltrapower.isClosed_tfae`,
  `Ultrafilter.IsSaturatedUltrapower.isCompact_tfae`,
  `Ultrafilter.IsSaturatedUltrapower.exists_notMem_nearstandard_of_noncompactSpace`,
  `Ultrafilter.IsSaturatedUltrapower.continuousAt_iff`: Robinson's nonstandard criteria.
-/

@[expose] public section

section TopologicalMonadsAndStandardPart

open Filter
open scoped Topology

namespace Ultrafilter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [TopologicalSpace G]

/-- The monad $\mu(g) = \bigcap_{g \in u\text{ open}} {}^{*}u \subseteq {}^{*}G$ of $g \in G$. -/
def monadSet (g : G) : Set (Germ (U : Filter I) G) :=
  ⋂ (u : Set G) (_ : IsOpen u) (_ : g ∈ u), U.starSet u

/-- Definitional expansion of `Ultrafilter.monadSet` over open neighborhoods of $g$. -/
theorem monadSet_def (g : G) :
    U.monadSet g = ⋂ (u : Set G) (_ : IsOpen u) (_ : g ∈ u), U.starSet u := rfl

/-- $h \in \mu(g)$ iff $h \in {}^{*}u$ for every open neighborhood $u$ of $g$. -/
@[grind =]
lemma mem_monadSet_iff {g : G} {h : Germ (U : Filter I) G} :
    h ∈ U.monadSet g ↔ ∀ u : Set G, IsOpen u → g ∈ u → h ∈ U.starSet u := by
  simp [monadSet]

/-- $(f : {}^{*}G) \in \mu(g)$ iff for every open $u \ni g$, $f(i) \in u$ eventually along $U$. -/
lemma coe_mem_monadSet_iff {g : G} (f : I → G) :
    (f : Germ (U : Filter I) G) ∈ U.monadSet g ↔
      ∀ u : Set G, IsOpen u → g ∈ u → ∀ᶠ i in U, f i ∈ u := by
  simp [mem_monadSet_iff]

/-- $(f : {}^{*}G) \in \mu(g)$ iff $f$ tends to $\mathcal{N}(g)$ along $\mathcal{U}$. -/
theorem coe_mem_monadSet_iff_tendsto_nhds {g : G} (f : I → G) :
    (f : Germ (U : Filter I) G) ∈ U.monadSet g ↔ Tendsto f U (𝓝 g) := by
  rw [coe_mem_monadSet_iff, (nhds_basis_opens g).tendsto_right_iff]
  exact ⟨fun h u ⟨hgu, hu⟩ ↦ h u hu hgu, fun h u hu hgu ↦ h u ⟨hgu, hu⟩⟩

/-- $h \in \mu(g)$ iff the germ $h$ tends to $\mathcal{N}(g)$. -/
theorem mem_monadSet_iff_tendsto_nhds {g : G} {h : Germ (U : Filter I) G} :
    h ∈ U.monadSet g ↔ h.Tendsto (𝓝 g) :=
  Germ.inductionOn h fun f ↦ U.coe_mem_monadSet_iff_tendsto_nhds f

/-- Every standard element ^{*}g$ belongs to its own monad $\mu(g)$. -/
lemma const_mem_monadSet (g : G) : (g : Germ (U : Filter I) G) ∈ U.monadSet g :=
  (mem_monadSet_iff U).mpr fun _ _ hgu ↦ (const_mem_starSet U).mpr hgu

variable (G) in
/-- The set $\mathrm{NS}(G) = \bigcup_{g \in G} \mu(g)$ of nearstandard elements of ^{*}G$. -/
def nearstandard : Set (Germ (U : Filter I) G) := ⋃ g : G, U.monadSet g

variable (G) in
/-- Definitional expansion of `Ultrafilter.nearstandard` as the union of all monads. -/
theorem nearstandard_def : U.nearstandard G = ⋃ g : G, U.monadSet g := rfl

/-- $h \in \mathrm{NS}(G)$ iff $h \in \mu(g)$ for some $g \in G$. -/
@[grind =]
lemma mem_nearstandard_iff {h : Germ (U : Filter I) G} :
    h ∈ U.nearstandard G ↔ ∃ g : G, h ∈ U.monadSet g := Set.mem_iUnion

/-- Any element belonging to a monad $\mu(g)$ is nearstandard in ^{*}G$. -/
lemma mem_nearstandard_of_mem_monadSet {g : G} {h : Germ (U : Filter I) G}
    (hh : h ∈ U.monadSet g) : h ∈ U.nearstandard G :=
  (mem_nearstandard_iff U).mpr ⟨g, hh⟩

/-- Every monad $\mu(g)$ is contained in $\mathrm{NS}(G)$. -/
lemma monadSet_subset_nearstandard (g : G) : U.monadSet g ⊆ U.nearstandard G :=
  fun _ hh ↦ mem_nearstandard_of_mem_monadSet U hh

/-- Every standard element ^{*}g$ is nearstandard in ^{*}G$. -/
lemma const_mem_nearstandard (g : G) : (g : Germ (U : Filter I) G) ∈ U.nearstandard G :=
  mem_nearstandard_of_mem_monadSet U (const_mem_monadSet U g)

/-- Two elements $x, y \in {}^{*}G$ are infinitesimally close if $x, y \in \mu(g)$ for some $g$. -/
def InfinitesimallyClose (x y : Germ (U : Filter I) G) : Prop :=
  ∃ g : G, x ∈ U.monadSet g ∧ y ∈ U.monadSet g

/-- $x \approx y$ iff there exists $g \in G$ with $x \in \mu(g)$ and $y \in \mu(g)$. -/
@[grind =]
lemma infinitesimallyClose_iff {x y : Germ (U : Filter I) G} :
    U.InfinitesimallyClose x y ↔ ∃ g : G, x ∈ U.monadSet g ∧ y ∈ U.monadSet g := Iff.rfl

/-- Infinitesimal proximity $x \approx y$ is symmetric. -/
lemma infinitesimallyClose_symm {x y : Germ (U : Filter I) G}
    (h : U.InfinitesimallyClose x y) : U.InfinitesimallyClose y x :=
  let ⟨g, hx, hy⟩ := h; ⟨g, hy, hx⟩

/-- Every standard element ^{*}g$ is infinitesimally close to itself. -/
lemma infinitesimallyClose_const (g : G) :
    U.InfinitesimallyClose (g : Germ (U : Filter I) G) (g : Germ (U : Filter I) G) :=
  ⟨g, const_mem_monadSet U g, const_mem_monadSet U g⟩

/-- In a Hausdorff space $G$, distinct points $a \neq b$ have disjoint monads. -/
theorem disjoint_monadSet [T2Space G] {a b : G} (hab : a ≠ b) :
    Disjoint (U.monadSet a) (U.monadSet b) := by
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := t2_separation hab
  refine Set.disjoint_left.mpr fun h ha hb ↦ ?_
  have huv' : h ∈ U.starSet (u ∩ v) := (starSet_inter U u v).symm ▸
    ⟨(mem_monadSet_iff U).mp ha u hu hau, (mem_monadSet_iff U).mp hb v hv hbv⟩
  rwa [Set.disjoint_iff_inter_eq_empty.mp huv, starSet_empty] at huv'

/-- In a Hausdorff space $G$, $\mu(a) \cap \mu(b) = \emptyset$ whenever $a \neq b$. -/
theorem monadSet_inter_monadSet_eq_empty [T2Space G] {a b : G} (hab : a ≠ b) :
    U.monadSet a ∩ U.monadSet b = ∅ := (disjoint_monadSet U hab).eq_bot

/-- In a Hausdorff space $G$, each element lies in the monad of at most one point. -/
theorem eq_of_mem_monadSet [T2Space G] {a b : G} {h : Germ (U : Filter I) G}
    (ha : h ∈ U.monadSet a) (hb : h ∈ U.monadSet b) : a = b := by
  by_contra hab; exact Set.disjoint_left.mp (disjoint_monadSet U hab) ha hb

/-- If ^{*}G$ is saturated and distinct points have disjoint monads, then $G$ is Hausdorff. -/
theorem IsSaturatedUltrapower.t2Space_of_disjoint_monadSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G)
    (hdisj : ∀ a b : G, a ≠ b → Disjoint (U.monadSet a) (U.monadSet b)) : T2Space G := by
  classical
  refine ⟨fun a b hab ↦ ?_⟩
  by_contra h_not_sep; push Not at h_not_sep
  let J := {p : Set G × Set G // IsOpen p.1 ∧ a ∈ p.1 ∧ IsOpen p.2 ∧ b ∈ p.2}
  have hFIP : ∀ s : Finset J, (⋂ p ∈ s, (p.val.1 ∩ p.val.2)).Nonempty := fun s ↦ by
    have hndisj : ¬ Disjoint (⋂ p ∈ s, p.val.1) (⋂ p ∈ s, p.val.2) :=
      h_not_sep _ _ (isOpen_biInter_finset fun p _ ↦ p.property.1)
        (isOpen_biInter_finset fun p _ ↦ p.property.2.2.1)
        (Set.mem_iInter₂.mpr fun p _ ↦ p.property.2.1)
            (Set.mem_iInter₂.mpr fun p _ ↦ p.property.2.2.2)
    obtain ⟨g, hgu, hgv⟩ := Set.not_disjoint_iff.mp hndisj
    exact ⟨g, Set.mem_iInter₂.mpr fun p hp ↦
      ⟨Set.mem_iInter₂.mp hgu p hp, Set.mem_iInter₂.mp hgv p hp⟩⟩
  obtain ⟨h, hh⟩ := hU.iInter_starSet_nonempty (A := fun p : J ↦ p.val.1 ∩ p.val.2) hFIP
  have ha : h ∈ U.monadSet a := (mem_monadSet_iff U).mpr fun u hu hau ↦
    ((starSet_inter U u Set.univ).symm ▸
      Set.mem_iInter.mp hh ⟨(u, Set.univ), hu, hau, isOpen_univ, Set.mem_univ b⟩).1
  have hb : h ∈ U.monadSet b := (mem_monadSet_iff U).mpr fun v hv hbv ↦
    ((starSet_inter U Set.univ v).symm ▸
      Set.mem_iInter.mp hh ⟨(Set.univ, v), isOpen_univ, Set.mem_univ a, hv, hbv⟩).2
  exact Set.disjoint_left.mp (hdisj a b hab) ha hb

/-- For saturated ^{*}G$, $G$ is Hausdorff iff distinct points have disjoint monads. -/
theorem IsSaturatedUltrapower.t2Space_iff_disjoint_monadSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) :
    T2Space G ↔ ∀ a b : G, a ≠ b → Disjoint (U.monadSet a) (U.monadSet b) :=
  ⟨fun _ _ _ hab ↦ disjoint_monadSet U hab, hU.t2Space_of_disjoint_monadSet⟩

/-- Under $\mathrm{pure}(i_0)$, ^{*}b \in \mu(a)$ iff every open $u \ni a$ contains $b$. -/
theorem const_mem_monadSet_pure_iff (i₀ : I) (a b : G) :
    (b : Germ ((pure i₀ : Ultrafilter I) : Filter I) G) ∈ (pure i₀ : Ultrafilter I).monadSet a ↔
      ∀ u : Set G, IsOpen u → a ∈ u → b ∈ u := by
  rw [mem_monadSet_iff]
  simp only [const_mem_starSet]

/-- Under $\mathrm{pure}(i_0)$, ^{*}b \in \mu(a)$ iff $b$ specializes to $a$ ($b \⤳ a$). -/
theorem const_mem_monadSet_pure_iff_specializes (i₀ : I) (a b : G) :
    (b : Germ ((pure i₀ : Ultrafilter I) : Filter I) G) ∈ (pure i₀ : Ultrafilter I).monadSet a ↔
      b ⤳ a := by
  rw [const_mem_monadSet_pure_iff, specializes_iff_forall_open]

/-- In a $T_1$ space $G$, the monad of $a$ under $\mathrm{pure}(i_0)$ is $\{{}^{*}a\}$. -/
theorem monadSet_pure_eq_singleton [T1Space G] (i₀ : I) (a : G) :
    (pure i₀ : Ultrafilter I).monadSet a =
      {(a : Germ ((pure i₀ : Ultrafilter I) : Filter I) G)} := by
  ext x; induction x using Germ.inductionOn with
  | h f =>
    have hf : (f : Germ ((pure i₀ : Ultrafilter I) : Filter I) G) =
        (f i₀ : Germ ((pure i₀ : Ultrafilter I) : Filter I) G) :=
      Germ.coe_eq.mpr (Ultrafilter.mem_pure.mpr rfl)
    rw [hf, const_mem_monadSet_pure_iff_specializes, specializes_iff_eq, Set.mem_singleton_iff,
      Germ.const_inj]

/-- In a $T_1$ space $G$, distinct points have disjoint monads under $\mathrm{pure}(i_0)$. -/
theorem disjoint_monadSet_pure [T1Space G] (i₀ : I) {a b : G} (hab : a ≠ b) :
    Disjoint ((pure i₀ : Ultrafilter I).monadSet a) ((pure i₀ : Ultrafilter I).monadSet b) := by
  rw [monadSet_pure_eq_singleton, monadSet_pure_eq_singleton, Set.disjoint_singleton]
  exact fun h ↦ hab (Germ.const_inj.mp h)

/-- If ^{*}G$ is saturated and $g$ is a cluster point of $G \setminus \{g\}$, there exists
$x \in \mu(g)$ with $x \neq {}^{*}g$ and $x \approx {}^{*}g$. -/
theorem IsSaturatedUltrapower.exists_mem_monadSet_ne_const
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {g : G} (hcl : ClusterPt g (𝓟 ({g}ᶜ))) :
    ∃ (x : Germ (U : Filter I) G) (_ : x ∈ U.monadSet g) (_ : x ≠ (g : Germ (U : Filter I) G)),
      U.InfinitesimallyClose x (g : Germ (U : Filter I) G) := by
  classical
  let J := {u : Set G // IsOpen u ∧ g ∈ u}
  have hFIP : ∀ s : Finset J, (⋂ u ∈ s, (u.val \ {g})).Nonempty := fun s ↦ by
    obtain ⟨y, hyu, hyg⟩ := (clusterPt_principal_iff.mp hcl) (⋂ u ∈ s, u.val)
      ((isOpen_biInter_finset fun u _ ↦ u.property.1).mem_nhds
          (Set.mem_iInter₂.mpr fun u _ ↦ u.property.2))
    exact ⟨y, Set.mem_iInter₂.mpr fun u hu ↦ ⟨Set.mem_iInter₂.mp hyu u hu, hyg⟩⟩
  obtain ⟨x, hx⟩ := hU.iInter_starSet_nonempty (A := fun u : J ↦ u.val \ {g}) hFIP
  have hxg : x ∈ U.monadSet g := (mem_monadSet_iff U).mpr fun u hu hgu ↦
    ((starSet_sdiff U u {g}).symm ▸ Set.mem_iInter.mp hx ⟨u, hu, hgu⟩).1
  have h_univ := Set.mem_iInter.mp hx ⟨Set.univ, isOpen_univ, Set.mem_univ g⟩
  rw [starSet_sdiff, starSet_singleton] at h_univ
  exact ⟨x, hxg, h_univ.2, ⟨g, hxg, const_mem_monadSet U g⟩⟩

/-- Closure-form variant of `IsSaturatedUltrapower.exists_mem_monadSet_ne_const` for
$g \in \overline{G \setminus \{g\}}$. -/
theorem IsSaturatedUltrapower.exists_mem_monadSet_ne_const_of_mem_closure
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {g : G}
    (hcl : g ∈ closure ({g}ᶜ : Set G)) :
    ∃ (x : Germ (U : Filter I) G) (_ : x ∈ U.monadSet g) (_ : x ≠ (g : Germ (U : Filter I) G)),
      U.InfinitesimallyClose x (g : Germ (U : Filter I) G) :=
  hU.exists_mem_monadSet_ne_const (mem_closure_iff_clusterPt.mp hcl)

/-- The standard part map $\mathrm{st} : {}^{*}G \to G$ sending $h \in \mathrm{NS}(G)$ to a witness
$g \in G$ with $h \in \mu(g)$ (and mapping $h \notin \mathrm{NS}(G)$ to an arbitrary point). -/
noncomputable def st (h : Germ (U : Filter I) G) : G := by
  classical
  exact if hh : ∃ g : G, h ∈ U.monadSet g then Classical.choose hh
  else
    have : Nonempty G :=
      Germ.inductionOn h fun f ↦ ⟨f (Classical.choice (Filter.nonempty_of_neBot (U : Filter I)))⟩
    Classical.arbitrary G

/-- For any nearstandard element $h \in \mathrm{NS}(G)$, $h \in \mu(\mathrm{st}(h))$. -/
theorem st_mem_monadSet {h : Germ (U : Filter I) G} (hh : h ∈ U.nearstandard G) :
    h ∈ U.monadSet (U.st h) := by
  have hh' : ∃ g : G, h ∈ U.monadSet g := (mem_nearstandard_iff U).mp hh
  dsimp [st]; rw [dite_eq_left_of_eq_true (eq_true hh')]; exact Classical.choose_spec hh'

/-- In a Hausdorff space $G$, if $h \in \mu(g)$, then $g = \mathrm{st}(h)$. -/
theorem eq_st_of_mem_monadSet [T2Space G] {g : G} {h : Germ (U : Filter I) G}
    (hh : h ∈ U.monadSet g) : g = U.st h :=
  eq_of_mem_monadSet U hh (st_mem_monadSet U (mem_nearstandard_of_mem_monadSet U hh))

/-- In a Hausdorff space $G$, if $h \in \mu(g)$, then $\mathrm{st}(h) = g$. -/
theorem st_of_mem_monadSet [T2Space G] {g : G} {h : Germ (U : Filter I) G}
    (hh : h ∈ U.monadSet g) : U.st h = g := (eq_st_of_mem_monadSet U hh).symm

/-- In a Hausdorff space $G$, each $h \in \mathrm{NS}(G)$ lies in a unique monad $\mu(g)$. -/
theorem existsUnique_mem_monadSet [T2Space G] {h : Germ (U : Filter I) G}
    (hh : h ∈ U.nearstandard G) : ∃! g : G, h ∈ U.monadSet g :=
  ⟨U.st h, st_mem_monadSet U hh, fun _ hg ↦ eq_st_of_mem_monadSet U hg⟩

/-- In a Hausdorff space $G$, $h \in \mu(g) \iff h \in \mathrm{NS}(G) \land \mathrm{st}(h) = g$. -/
theorem mem_monadSet_iff_mem_nearstandard_and_st_eq [T2Space G] {g : G}
    {h : Germ (U : Filter I) G} :
    h ∈ U.monadSet g ↔ h ∈ U.nearstandard G ∧ U.st h = g :=
  ⟨fun hh ↦ ⟨mem_nearstandard_of_mem_monadSet U hh, st_of_mem_monadSet U hh⟩,
    fun ⟨hh, hst⟩ ↦ hst ▸ st_mem_monadSet U hh⟩

/-- In a Hausdorff space $G$, $\mathrm{st}({}^{*}g) = g$. -/
@[simp]
theorem st_const [T2Space G] (g : G) : U.st (g : Germ (U : Filter I) G) = g :=
  st_of_mem_monadSet U (const_mem_monadSet U g)

/-- In a Hausdorff space $G$, for $x, y \in \mathrm{NS}(G)$, $x \approx y$ iff
$\mathrm{st}(x) = \mathrm{st}(y)$. -/
theorem infinitesimallyClose_iff_st_eq [T2Space G] {x y : Germ (U : Filter I) G}
    (hx : x ∈ U.nearstandard G) (hy : y ∈ U.nearstandard G) :
    U.InfinitesimallyClose x y ↔ U.st x = U.st y :=
  ⟨fun ⟨_, hxg, hyg⟩ ↦ (st_of_mem_monadSet U hxg).trans (st_of_mem_monadSet U hyg).symm,
    fun hxy ↦ ⟨U.st x, st_mem_monadSet U hx, hxy ▸ st_mem_monadSet U hy⟩⟩

/-- In a Hausdorff space $G$, $x \approx {}^{*}g$ iff $x \in \mu(g)$. -/
theorem infinitesimallyClose_const_iff_mem_monadSet [T2Space G]
    {x : Germ (U : Filter I) G} {g : G} :
    U.InfinitesimallyClose x (g : Germ (U : Filter I) G) ↔ x ∈ U.monadSet g :=
  ⟨fun ⟨_, hxa, hga⟩ ↦ eq_of_mem_monadSet U hga (const_mem_monadSet U g) ▸ hxa,
    fun hxg ↦ ⟨g, hxg, const_mem_monadSet U g⟩⟩

/-- In a Hausdorff space $G$, ^{*}a \not\approx {}^{*}b$ whenever $a \neq b$. -/
theorem not_infinitesimallyClose_const_of_ne [T2Space G] {a b : G} (hab : a ≠ b) :
    ¬ U.InfinitesimallyClose (a : Germ (U : Filter I) G) (b : Germ (U : Filter I) G) :=
  fun h ↦ hab (eq_of_mem_monadSet U (const_mem_monadSet U a)
    ((infinitesimallyClose_const_iff_mem_monadSet U).mp h))

end Ultrafilter

end TopologicalMonadsAndStandardPart

section IndiscreteAndBaireWitnesses

open Filter

namespace Ultrafilter

universe u v

/-- On an indiscrete space ($t = \top$), $\mu(a)$ and $\mu(b)$ are never disjoint under
$\mathrm{pure}(i_0)$. -/
theorem not_disjoint_monadSet_pure_top {I : Type v} {G : Type u} [t : TopologicalSpace G]
    (ht : t = ⊤) (i₀ : I) (a b : G) :
    ¬ Disjoint ((pure i₀ : Ultrafilter I).monadSet a) ((pure i₀ : Ultrafilter I).monadSet b) := by
  rw [Set.not_disjoint_iff]
  refine ⟨(a : Germ ((pure i₀ : Ultrafilter I) : Filter I) G),
    const_mem_monadSet (pure i₀) a, (const_mem_monadSet_pure_iff i₀ b a).mpr fun u hu hbu ↦ ?_⟩
  rcases (TopologicalSpace.isOpen_top_iff u).mp (ht ▸ hu) with rfl | rfl
  · cases hbu
  · exact Set.mem_univ a

/-- On the Baire space $\mathbb{N}^{\mathbb{N}}$ and any cofinal ultrafilter $\mathcal{V}$ on
$\mathrm{Finset}\,\mathbb{N}$, there exist distinct elements $x \neq y$ with $x \approx y$. -/
theorem exists_ne_infinitesimallyClose_baire {V : Ultrafilter (Finset ℕ)}
    (hV : (V : Filter (Finset ℕ)) ≤ atTop) :
    ∃ x y : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ), x ≠ y ∧ V.InfinitesimallyClose x y := by
  let g₀ : ℕ → ℕ := fun _ ↦ 0
  let f : Finset ℕ → ℕ → ℕ := fun F n ↦ if n ∈ F then 0 else 1
  have hf_mem : (f : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ)) ∈ V.monadSet g₀ := by
    rw [coe_mem_monadSet_iff_tendsto_nhds, tendsto_pi_nhds]
    refine fun k ↦ tendsto_const_nhds.congr' ?_
    have hk : ∀ᶠ F : Finset ℕ in V, k ∈ F :=
      (eventually_atTop.mpr ⟨{k}, fun _ hF ↦ Finset.singleton_subset_iff.mp hF⟩).filter_mono hV
    exact hk.mono fun F hkF ↦ by simp [g₀, f, hkF]
  have hf_ne : (f : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ)) ≠
      (g₀ : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ)) := fun heq ↦ by
    obtain ⟨F, hF⟩ := (Germ.coe_eq.mp heq).exists
    have hnot : F.sup id + 1 ∉ F := fun hmem ↦
      Nat.lt_irrefl _ (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) (Finset.le_sup (f := id) hmem))
    have hval := congrFun hF (F.sup id + 1)
    simp [f, g₀, hnot] at hval
  exact ⟨(f : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ)),
    (g₀ : Germ (V : Filter (Finset ℕ)) (ℕ → ℕ)), hf_ne, ⟨g₀, hf_mem, const_mem_monadSet V g₀⟩⟩

/-- On the Baire space $\mathbb{N}^{\mathbb{N}}$ and any ultrafilter $\mathcal{V}$, there exist
distinct elements $x \neq y$ with $x \not\approx y$. -/
theorem exists_ne_not_infinitesimallyClose_baire {I : Type v} (V : Ultrafilter I) :
    ∃ x y : Germ (V : Filter I) (ℕ → ℕ), x ≠ y ∧ ¬ V.InfinitesimallyClose x y := by
  let g₀ : ℕ → ℕ := fun _ ↦ 0
  let g₁ : ℕ → ℕ := fun _ ↦ 1
  have hg_ne : g₀ ≠ g₁ := fun h ↦ Nat.zero_ne_one (congrFun h 0)
  exact ⟨(g₀ : Germ (V : Filter I) (ℕ → ℕ)), (g₁ : Germ (V : Filter I) (ℕ → ℕ)),
    fun h ↦ hg_ne (Germ.const_injective h), not_infinitesimallyClose_const_of_ne V hg_ne⟩

/-- Positive nontrivial witness for `Ultrafilter.InfinitesimallyClose` on distinct germs. -/
theorem exists_nontrivial_infinitesimallyClose :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (ι : Type) (V : Ultrafilter ι) (x y : Germ (V : Filter ι) X) (_ : x ≠ y),
      V.InfinitesimallyClose x y := by
  obtain ⟨x, y, hne, hcl⟩ := exists_ne_infinitesimallyClose_baire (directedUltrafilter_le_atTop ℕ)
  exact ⟨ℕ → ℕ, inferInstance, inferInstance, inferInstance, Finset ℕ, directedUltrafilter ℕ,
    x, y, hne, hcl⟩

/-- Negative nontrivial witness for `Ultrafilter.InfinitesimallyClose` on distinct germs. -/
theorem exists_nontrivial_not_infinitesimallyClose :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : T2Space X) (_ : Nontrivial X)
      (ι : Type) (V : Ultrafilter ι) (x y : Germ (V : Filter ι) X) (_ : x ≠ y),
      ¬ V.InfinitesimallyClose x y := by
  obtain ⟨x, y, hne, hncl⟩ := exists_ne_not_infinitesimallyClose_baire (directedUltrafilter ℕ)
  exact ⟨ℕ → ℕ, inferInstance, inferInstance, inferInstance, Finset ℕ, directedUltrafilter ℕ,
    x, y, hne, hncl⟩

end Ultrafilter

end IndiscreteAndBaireWitnesses

section TopologicalGroupUltrapowers

open Filter

namespace Ultrafilter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [Group G] [TopologicalSpace G]

/-- In a Hausdorff group $G$, $x \approx 1 \iff x \in \mu(1)$. -/
@[to_additive /-- In a Hausdorff additive group $G$, $x \approx 0 \iff x \in \mu(0)$. -/]
theorem infinitesimallyClose_one_iff_mem_monadSet_one [T2Space G] {x : Germ (U : Filter I) G} :
    U.InfinitesimallyClose x 1 ↔ x ∈ U.monadSet 1 :=
  infinitesimallyClose_const_iff_mem_monadSet U

/-- In a Hausdorff group $G$, $\mathrm{st}(1) = 1$. -/
@[to_additive (attr := simp) /-- In a Hausdorff additive group $G$, $\mathrm{st}(0) = 0$. -/]
theorem st_one [T2Space G] : U.st (1 : Germ (U : Filter I) G) = 1 := st_const U 1

/-- Under continuous multiplication, $x \in \mu(a)$ and $y \in \mu(b)$ imply
$x \cdot y \in \mu(a \cdot b)$. -/
@[to_additive /-- Under continuous addition, $x \in \mu(a)$ and $y \in \mu(b)$ imply
$x + y \in \mu(a + b)$. -/]
theorem mul_mem_monadSet [ContinuousMul G] {a b : G} {x y : Germ (U : Filter I) G}
    (hx : x ∈ U.monadSet a) (hy : y ∈ U.monadSet b) : x * y ∈ U.monadSet (a * b) := by
  refine (mem_monadSet_iff U).mpr fun w hw habw ↦ ?_
  obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ :=
    isOpen_prod_iff.mp (hw.preimage continuous_mul) a b habw
  exact Germ.inductionOn₂ x y (fun fx fy hxu hyv ↦ (Germ.coe_mul fx fy).symm ▸
    (coe_mem_starSet U _).mpr ((((coe_mem_starSet U fx).mp hxu).and
      ((coe_mem_starSet U fy).mp hyv)).mono fun i hi ↦ @huv (fx i, fy i) hi))
    ((mem_monadSet_iff U).mp hx u hu hau) ((mem_monadSet_iff U).mp hy v hv hbv)

/-- Under continuous inversion, $x \in \mu(a)$ implies $x^{-1} \in \mu(a^{-1})$. -/
@[to_additive /-- Under continuous negation, $x \in \mu(a)$ implies $-x \in \mu(-a)$. -/]
theorem inv_mem_monadSet [ContinuousInv G] {a : G} {x : Germ (U : Filter I) G}
    (hx : x ∈ U.monadSet a) : x⁻¹ ∈ U.monadSet a⁻¹ :=
  (mem_monadSet_iff U).mpr fun _ hw haw ↦
    Germ.inductionOn x (fun fx hxu ↦ (Germ.coe_inv fx).symm ▸
      (coe_mem_starSet U _).mpr ((coe_mem_starSet U fx).mp hxu))
      ((mem_monadSet_iff U).mp hx _ (hw.preimage continuous_inv) haw)

variable [IsTopologicalGroup G]

/-- In a topological group $G$, $x \in \mu(a)$ and $y \in \mu(b)$ imply $x / y \in \mu(a / b)$. -/
@[to_additive /-- In a topological additive group $G$, $x \in \mu(a)$ and $y \in \mu(b)$ imply
$x - y \in \mu(a - b)$. -/]
theorem div_mem_monadSet {a b : G} {x y : Germ (U : Filter I) G}
    (hx : x ∈ U.monadSet a) (hy : y ∈ U.monadSet b) : x / y ∈ U.monadSet (a / b) := by
  rw [div_eq_mul_inv, div_eq_mul_inv]; exact mul_mem_monadSet U hx (inv_mem_monadSet U hy)

variable (G) in
/-- The nearstandard subgroup $\mathrm{NS}(G) \le {}^{*}G$ of a topological group $G$. -/
@[to_additive nearstandardSubgroup
/-- The nearstandard additive subgroup $\mathrm{NS}(G) \le {}^{*}G$ of a topological additive group
$G$. -/]
def nearstandardMulSubgroup : Subgroup (Germ (U : Filter I) G) where
  carrier := U.nearstandard G
  one_mem' := const_mem_nearstandard U 1
  mul_mem' hx hy :=
    let ⟨_, ha⟩ := (mem_nearstandard_iff U).mp hx
    let ⟨_, hb⟩ := (mem_nearstandard_iff U).mp hy
    mem_nearstandard_of_mem_monadSet U (mul_mem_monadSet U ha hb)
  inv_mem' hx :=
    let ⟨_, ha⟩ := (mem_nearstandard_iff U).mp hx
    mem_nearstandard_of_mem_monadSet U (inv_mem_monadSet U ha)

variable (G) in
/-- Definitional carrier characterization of `Ultrafilter.nearstandardMulSubgroup`. -/
@[to_additive nearstandardSubgroup_def
/-- Definitional carrier characterization of `Ultrafilter.nearstandardSubgroup`. -/]
theorem nearstandardMulSubgroup_def :
    (U.nearstandardMulSubgroup G).carrier = U.nearstandard G := rfl

/-- The underlying set of `Ultrafilter.nearstandardMulSubgroup` is `Ultrafilter.nearstandard`. -/
@[to_additive (attr := simp) coe_nearstandardSubgroup
/-- The underlying set of `Ultrafilter.nearstandardSubgroup` is `Ultrafilter.nearstandard`. -/]
lemma coe_nearstandardMulSubgroup :
    (U.nearstandardMulSubgroup G : Set (Germ (U : Filter I) G)) = U.nearstandard G := rfl

attribute [grind =] coe_nearstandardMulSubgroup coe_nearstandardSubgroup

/-- Membership in `Ultrafilter.nearstandardMulSubgroup` iff membership in `nearstandard`. -/
@[to_additive (attr := simp) mem_nearstandardSubgroup_iff
/-- Membership in `Ultrafilter.nearstandardSubgroup` iff membership in `nearstandard`. -/]
lemma mem_nearstandardMulSubgroup_iff {x : Germ (U : Filter I) G} :
    x ∈ U.nearstandardMulSubgroup G ↔ x ∈ U.nearstandard G := Iff.rfl

attribute [grind =] mem_nearstandardMulSubgroup_iff mem_nearstandardSubgroup_iff

variable (G) in
/-- The infinitesimal monad subgroup $\mu(1) \le {}^{*}G$ of a topological group $G$. -/
@[to_additive zeroMonadSubgroup
/-- The infinitesimal monad additive subgroup $\mu(0) \le {}^{*}G$ of a topological additive group
$G$. -/]
def oneMonadSubgroup : Subgroup (Germ (U : Filter I) G) where
  carrier := U.monadSet 1
  one_mem' := const_mem_monadSet U 1
  mul_mem' hx hy := by simpa using mul_mem_monadSet U hx hy
  inv_mem' hx := by simpa using inv_mem_monadSet U hx

variable (G) in
/-- Definitional carrier characterization of `Ultrafilter.oneMonadSubgroup`. -/
@[to_additive zeroMonadSubgroup_def
/-- Definitional carrier characterization of `Ultrafilter.zeroMonadSubgroup`. -/]
theorem oneMonadSubgroup_def : (U.oneMonadSubgroup G).carrier = U.monadSet 1 := rfl

/-- The underlying set of `Ultrafilter.oneMonadSubgroup` is `U.monadSet 1`. -/
@[to_additive (attr := simp) coe_zeroMonadSubgroup
/-- The underlying set of `Ultrafilter.zeroMonadSubgroup` is `U.monadSet 0`. -/]
lemma coe_oneMonadSubgroup :
    (U.oneMonadSubgroup G : Set (Germ (U : Filter I) G)) = U.monadSet 1 := rfl

attribute [grind =] coe_oneMonadSubgroup coe_zeroMonadSubgroup

/-- Membership in `Ultrafilter.oneMonadSubgroup` iff membership in `U.monadSet 1`. -/
@[to_additive (attr := simp) mem_zeroMonadSubgroup_iff
/-- Membership in `Ultrafilter.zeroMonadSubgroup` iff membership in `U.monadSet 0`. -/]
lemma mem_oneMonadSubgroup_iff {x : Germ (U : Filter I) G} :
    x ∈ U.oneMonadSubgroup G ↔ x ∈ U.monadSet 1 := Iff.rfl

attribute [grind =] mem_oneMonadSubgroup_iff mem_zeroMonadSubgroup_iff

/-- Any finite list product of nearstandard elements in a topological group is nearstandard. -/
@[to_additive /-- Any finite list sum of nearstandard elements in a topological additive group is
nearstandard. -/]
theorem list_prod_mem_nearstandard {L : List (Germ (U : Filter I) G)}
    (hL : ∀ x ∈ L, x ∈ U.nearstandard G) : L.prod ∈ U.nearstandard G :=
  (U.nearstandardMulSubgroup G).list_prod_mem hL

/-- In a Hausdorff topological group $G$,
$\mathrm{st}(x \cdot y) = \mathrm{st}(x) \cdot \mathrm{st}(y)$ for $x, y \in \mathrm{NS}(G)$. -/
@[to_additive /-- In a Hausdorff topological additive group $G$,
$\mathrm{st}(x + y) = \mathrm{st}(x) + \mathrm{st}(y)$ for $x, y \in \mathrm{NS}(G)$. -/]
theorem st_mul [T2Space G] {x y : Germ (U : Filter I) G}
    (hx : x ∈ U.nearstandard G) (hy : y ∈ U.nearstandard G) :
    U.st (x * y) = U.st x * U.st y :=
  st_of_mem_monadSet U (mul_mem_monadSet U (st_mem_monadSet U hx) (st_mem_monadSet U hy))

/-- In a Hausdorff topological group $G$, $\mathrm{st}(x^{-1}) = \mathrm{st}(x)^{-1}$ for
$x \in \mathrm{NS}(G)$. -/
@[to_additive /-- In a Hausdorff topological additive group $G$, $\mathrm{st}(-x) = -\mathrm{st}(x)$
for $x \in \mathrm{NS}(G)$. -/]
theorem st_inv [T2Space G] {x : Germ (U : Filter I) G} (hx : x ∈ U.nearstandard G) :
    U.st x⁻¹ = (U.st x)⁻¹ :=
  st_of_mem_monadSet U (inv_mem_monadSet U (st_mem_monadSet U hx))

/-- In a Hausdorff topological group $G$, $\mathrm{st}(x / y) = \mathrm{st}(x) / \mathrm{st}(y)$
for $x, y \in \mathrm{NS}(G)$. -/
@[to_additive /-- In a Hausdorff topological additive group $G$,
$\mathrm{st}(x - y) = \mathrm{st}(x) - \mathrm{st}(y)$ for $x, y \in \mathrm{NS}(G)$. -/]
theorem st_div [T2Space G] {x y : Germ (U : Filter I) G}
    (hx : x ∈ U.nearstandard G) (hy : y ∈ U.nearstandard G) :
    U.st (x / y) = U.st x / U.st y :=
  st_of_mem_monadSet U (div_mem_monadSet U (st_mem_monadSet U hx) (st_mem_monadSet U hy))

/-- In a Hausdorff topological group $G$,
$\mathrm{st}(\prod L) = \prod (\mathrm{map}\;\mathrm{st}\;L)$ for nearstandard lists $L$. -/
@[to_additive /-- In a Hausdorff topological additive group $G$,
$\mathrm{st}(\sum L) = \sum (\mathrm{map}\;\mathrm{st}\;L)$ for any list $L$ of nearstandard
elements. -/]
theorem st_list_prod [T2Space G] {L : List (Germ (U : Filter I) G)}
    (hL : ∀ x ∈ L, x ∈ U.nearstandard G) : U.st L.prod = (L.map U.st).prod := by
  induction L with
  | nil => simp
  | cons x L ih =>
    have hx : x ∈ U.nearstandard G := hL x List.mem_cons_self
    have hL' : ∀ y ∈ L, y ∈ U.nearstandard G := fun y hy ↦ hL y (List.mem_cons_of_mem x hy)
    rw [List.prod_cons, List.map_cons, List.prod_cons,
      st_mul U hx (list_prod_mem_nearstandard U hL'), ih hL']

variable (G) in
/-- The standard part group homomorphism $\mathrm{st} : \mathrm{NS}(G) \to G$ on a Hausdorff
topological group $G$. -/
@[to_additive /-- The standard part additive homomorphism $\mathrm{st} : \mathrm{NS}(G) \to+ G$ on
a Hausdorff topological additive group $G$. -/]
noncomputable def stMonoidHom [T2Space G] : U.nearstandardMulSubgroup G →* G where
  toFun x := U.st x.val
  map_one' := st_one U
  map_mul' x y := st_mul U x.property y.property

variable (G) in
/-- Definitional characterization of `Ultrafilter.stMonoidHom` on underlying functions. -/
@[to_additive /-- Definitional characterization of `Ultrafilter.stAddMonoidHom`. -/]
theorem stMonoidHom_def [T2Space G] :
    ⇑(U.stMonoidHom G) = fun x : U.nearstandardMulSubgroup G ↦ U.st x.val := rfl

/-- Applying `Ultrafilter.stMonoidHom` evaluates `Ultrafilter.st` on the underlying germ. -/
@[to_additive (attr := simp) /-- Applying `Ultrafilter.stAddMonoidHom` evaluates `st`. -/]
lemma stMonoidHom_apply [T2Space G] (x : U.nearstandardMulSubgroup G) :
    U.stMonoidHom G x = U.st x.val := rfl

attribute [grind =] stMonoidHom_apply stAddMonoidHom_apply

/-- The diagonal inclusion $g \mapsto {}^{*}g$ into $\mathrm{NS}(G)$ splits `stMonoidHom`. -/
@[to_additive
/-- The diagonal inclusion $g \mapsto {}^{*}g$ into $\mathrm{NS}(G)$ splits `stAddMonoidHom`. -/]
theorem stMonoidHom_const [T2Space G] (g : G) :
    U.stMonoidHom G ⟨(g : Germ (U : Filter I) G), const_mem_nearstandard U g⟩ = g :=
  st_const U g

/-- A nearstandard element $x \in \mathrm{NS}(G)$ lies in $\ker(\mathrm{st})$ iff $x \in \mu(1)$. -/
@[to_additive /-- A nearstandard element $x \in \mathrm{NS}(G)$ lies in $\ker(\mathrm{st})$ iff
$x \in \mu(0)$. -/]
theorem mem_ker_stMonoidHom_iff [T2Space G] (x : U.nearstandardMulSubgroup G) :
    x ∈ (U.stMonoidHom G).ker ↔ x.val ∈ U.monadSet 1 := by
  rw [MonoidHom.mem_ker, stMonoidHom_apply, mem_monadSet_iff_mem_nearstandard_and_st_eq]
  exact ⟨fun h ↦ ⟨x.property, h⟩, fun h ↦ h.2⟩

/-- The kernel of `stMonoidHom` is `oneMonadSubgroup` restricted to `nearstandardMulSubgroup`. -/
@[to_additive (attr := simp) /-- The kernel of `stAddMonoidHom` is `zeroMonadSubgroup` restricted to
`nearstandardSubgroup`. -/]
theorem ker_stMonoidHom [T2Space G] :
    (U.stMonoidHom G).ker = (U.oneMonadSubgroup G).subgroupOf (U.nearstandardMulSubgroup G) :=
  Subgroup.ext (mem_ker_stMonoidHom_iff U)

attribute [grind =] ker_stMonoidHom ker_stAddMonoidHom

/-- The standard part homomorphism $\mathrm{st} : \mathrm{NS}(G) \to G$ is surjective. -/
@[to_additive /-- The standard part additive homomorphism $\mathrm{st} : \mathrm{NS}(G) \to+ G$ is
surjective. -/]
theorem stMonoidHom_surjective [T2Space G] : Function.Surjective (U.stMonoidHom G) :=
  fun g ↦ ⟨⟨(g : Germ (U : Filter I) G), const_mem_nearstandard U g⟩, st_const U g⟩

variable (G) in
/-- Canonical isomorphism $\mathrm{NS}(G) / \ker(\mathrm{st}) \simeq* G$ via `stMonoidHom`. -/
@[to_additive quotientKerStEquiv
/-- Canonical additive isomorphism $\mathrm{NS}(G) / \ker(\mathrm{st}) \simeq+ G$ induced by
`stAddMonoidHom`. -/]
noncomputable def quotientKerStMulEquiv [T2Space G] :
    (U.nearstandardMulSubgroup G) ⧸ (U.stMonoidHom G).ker ≃* G :=
  QuotientGroup.quotientKerEquivOfSurjective (U.stMonoidHom G) U.stMonoidHom_surjective

variable (G) in
/-- Definitional characterization of `Ultrafilter.quotientKerStMulEquiv`. -/
@[to_additive quotientKerStEquiv_def
/-- Definitional characterization of `Ultrafilter.quotientKerStEquiv`. -/]
theorem quotientKerStMulEquiv_def [T2Space G] :
    U.quotientKerStMulEquiv G =
      QuotientGroup.quotientKerEquivOfSurjective (U.stMonoidHom G) U.stMonoidHom_surjective := rfl

/-- Evaluating `quotientKerStMulEquiv` on `QuotientGroup.mk x` returns `U.st x.1`. -/
@[to_additive (attr := simp) quotientKerStEquiv_mk
/-- Evaluating `quotientKerStEquiv` on `QuotientAddGroup.mk x` returns `U.st x.1`. -/]
lemma quotientKerStMulEquiv_mk [T2Space G] (x : U.nearstandardMulSubgroup G) :
    U.quotientKerStMulEquiv G (QuotientGroup.mk x) = U.st x.val := rfl

attribute [grind =] quotientKerStMulEquiv_mk quotientKerStEquiv_mk

/-- Evaluating `(quotientKerStMulEquiv).symm` at $g \in G$ returns the coset of ^{*}g$. -/
@[to_additive (attr := simp) quotientKerStEquiv_symm_apply
/-- Evaluating `(quotientKerStEquiv).symm` at $g \in G$ returns the coset of ^{*}g$. -/]
lemma quotientKerStMulEquiv_symm_apply [T2Space G] (g : G) :
    (U.quotientKerStMulEquiv G).symm g =
      QuotientGroup.mk ⟨(g : Germ (U : Filter I) G), const_mem_nearstandard U g⟩ :=
  (U.quotientKerStMulEquiv G).symm_apply_eq.mpr (st_const U g).symm

attribute [grind =] quotientKerStMulEquiv_symm_apply quotientKerStEquiv_symm_apply

end Ultrafilter

end TopologicalGroupUltrapowers

section RobinsonCharacterizations

open Filter
open scoped Topology

namespace Ultrafilter

universe u v

variable {I : Type v} (U : Ultrafilter I) {G : Type u} [TopologicalSpace G]

/-- In a Hausdorff space $G$, $\{h \in \mathrm{NS}(G) \mid \mathrm{st}(h) \in u\} =
\bigcup_{g \in u} \mu(g)$. -/
theorem setOf_mem_nearstandard_and_st_mem_eq_biUnion_monadSet [T2Space G] (u : Set G) :
    {h : Germ (U : Filter I) G | h ∈ U.nearstandard G ∧ U.st h ∈ u} = ⋃ g ∈ u, U.monadSet g := by
  ext h; simp only [Set.mem_ofPred, Set.mem_iUnion, exists_prop]
  exact ⟨fun ⟨hh, hst⟩ ↦ ⟨U.st h, hst, st_mem_monadSet U hh⟩,
    fun ⟨g, hgu, hhg⟩ ↦ ⟨mem_nearstandard_of_mem_monadSet U hhg,
      (st_of_mem_monadSet U hhg).symm ▸ hgu⟩⟩

/-- If $u \subseteq G$ is open, then $\mu(g) \subseteq {}^{*}u$ for every $g \in u$. -/
theorem _root_.IsOpen.monadSet_subset_starSet {u : Set G} (hu : IsOpen u) {g : G} (hg : g ∈ u) :
    U.monadSet g ⊆ U.starSet u := fun _ hh ↦ (mem_monadSet_iff U).mp hh u hu hg

/-- For saturated ^{*}G$, if $\mu(g) \subseteq {}^{*}u$ for all $g \in u$, then $u$ is open. -/
theorem IsSaturatedUltrapower.isOpen_of_monadSet_subset_starSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {u : Set G}
    (hmon : ∀ g ∈ u, U.monadSet g ⊆ U.starSet u) : IsOpen u := by
  classical
  rw [isOpen_iff_forall_mem_open]; intro g hg
  by_contra h_no_nbhd; push Not at h_no_nbhd
  let J := {w : Set G // IsOpen w ∧ g ∈ w}
  have hFIP : ∀ s : Finset J, (⋂ w ∈ s, (w.val \ u)).Nonempty := fun s ↦ by
    have hnsub : ¬ (⋂ w ∈ s, w.val) ⊆ u := fun hsub ↦
      h_no_nbhd _ hsub (isOpen_biInter_finset fun w _ ↦ w.property.1)
        (Set.mem_iInter₂.mpr fun w _ ↦ w.property.2)
    obtain ⟨x, hxw, hxu⟩ := Set.not_subset.mp hnsub
    exact ⟨x, Set.mem_iInter₂.mpr fun w hw ↦ ⟨Set.mem_iInter₂.mp hxw w hw, hxu⟩⟩
  obtain ⟨h, hh⟩ := hU.iInter_starSet_nonempty (A := fun w : J ↦ w.val \ u) hFIP
  have hmon_g : h ∈ U.monadSet g := (mem_monadSet_iff U).mpr fun w hw hgw ↦
    ((starSet_sdiff U w u).symm ▸ Set.mem_iInter.mp hh ⟨w, hw, hgw⟩).1
  have h_univ := (starSet_sdiff U Set.univ u).symm ▸
    Set.mem_iInter.mp hh ⟨Set.univ, isOpen_univ, Set.mem_univ g⟩
  exact h_univ.2 (hmon g hg hmon_g)

/-- For saturated ^{*}G$, $u \subseteq G$ is open iff $\mu(g) \subseteq {}^{*}u$ for all
$g \in u$. -/
theorem IsSaturatedUltrapower.isOpen_iff_monadSet_subset_starSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {u : Set G} :
    IsOpen u ↔ ∀ g ∈ u, U.monadSet g ⊆ U.starSet u :=
  ⟨fun hu _ hg ↦ hu.monadSet_subset_starSet U hg, hU.isOpen_of_monadSet_subset_starSet⟩

/-- Robinson openness criterion (`TFAE`) in a Hausdorff space $G$ with saturated ^{*}G$. -/
theorem IsSaturatedUltrapower.isOpen_tfae [T2Space G]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) (u : Set G) :
    [IsOpen u,
      {h : Germ (U : Filter I) G | h ∈ U.nearstandard G ∧ U.st h ∈ u} ⊆ U.starSet u,
      ∀ g ∈ u, U.monadSet g ⊆ U.starSet u].TFAE := by
  tfae_have 1 → 3 := fun hu _ hg ↦ hu.monadSet_subset_starSet U hg
  tfae_have 3 → 2 := fun h3 ↦
    (setOf_mem_nearstandard_and_st_mem_eq_biUnion_monadSet U u).symm ▸ Set.iUnion₂_subset h3
  tfae_have 2 → 3 := fun h2 g hg ↦ (Set.subset_iUnion₂ g hg).trans
    (setOf_mem_nearstandard_and_st_mem_eq_biUnion_monadSet U u ▸ h2)
  tfae_have 3 → 1 := hU.isOpen_of_monadSet_subset_starSet
  tfae_finish

/-- If ^{*}E \cap \mu(c)$ is nonempty, then $c \in \overline{E}$. -/
theorem mem_closure_of_starSet_inter_monadSet_nonempty {E : Set G} {c : G}
    (hne : (U.starSet E ∩ U.monadSet c).Nonempty) : c ∈ closure E := by
  obtain ⟨h, hhE, hhc⟩ := hne
  exact mem_closure_iff.mpr fun u hu hcu ↦ (starSet_nonempty_iff U).mp
    ⟨h, (starSet_inter U u E).symm ▸ ⟨(mem_monadSet_iff U).mp hhc u hu hcu, hhE⟩⟩

/-- For saturated ^{*}G$, $c \in \overline{E}$ iff ^{*}E \cap \mu(c)$ is nonempty. -/
theorem IsSaturatedUltrapower.mem_closure_iff_starSet_inter_monadSet_nonempty
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {E : Set G} {c : G} :
    c ∈ closure E ↔ (U.starSet E ∩ U.monadSet c).Nonempty := by
  refine ⟨fun hc ↦ ?_, mem_closure_of_starSet_inter_monadSet_nonempty U⟩
  classical
  let J := {u : Set G // IsOpen u ∧ c ∈ u}
  have hFIP : ∀ s : Finset J, (⋂ u ∈ s, (E ∩ u.val)).Nonempty := fun s ↦ by
    obtain ⟨x, hxu, hxE⟩ := mem_closure_iff.mp hc (⋂ u ∈ s, u.val)
      (isOpen_biInter_finset fun u _ ↦ u.property.1) (Set.mem_iInter₂.mpr fun u _ ↦ u.property.2)
    exact ⟨x, Set.mem_iInter₂.mpr fun u hu ↦ ⟨hxE, Set.mem_iInter₂.mp hxu u hu⟩⟩
  obtain ⟨h, hh⟩ := hU.iInter_starSet_nonempty (A := fun u : J ↦ E ∩ u.val) hFIP
  refine ⟨h, ((starSet_inter U E Set.univ).symm ▸
    Set.mem_iInter.mp hh ⟨Set.univ, isOpen_univ, Set.mem_univ c⟩).1,
    (mem_monadSet_iff U).mpr fun u hu hcu ↦
      ((starSet_inter U E u).symm ▸ Set.mem_iInter.mp hh ⟨u, hu, hcu⟩).2⟩

/-- If $F \subseteq G$ is closed, then ^{*}F \cap \mu(c) \neq \emptyset$ implies $c \in F$. -/
theorem _root_.IsClosed.forall_starSet_inter_monadSet_nonempty {F : Set G} (hF : IsClosed F) :
    ∀ c : G, (U.starSet F ∩ U.monadSet c).Nonempty → c ∈ F :=
  fun _ hne ↦ hF.closure_subset (mem_closure_of_starSet_inter_monadSet_nonempty U hne)

/-- For saturated ^{*}G$, if ^{*}F \cap \mu(c) \neq \emptyset \implies c \in F$, then $F$ is
closed. -/
theorem IsSaturatedUltrapower.isClosed_of_forall_starSet_inter_monadSet_nonempty
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {F : Set G}
    (hclosed : ∀ c : G, (U.starSet F ∩ U.monadSet c).Nonempty → c ∈ F) : IsClosed F :=
  closure_subset_iff_isClosed.mp fun c hc ↦
    hclosed c (hU.mem_closure_iff_starSet_inter_monadSet_nonempty.mp hc)

/-- For saturated ^{*}G$, $F$ is closed iff ^{*}F \cap \mu(c) \neq \emptyset \implies c \in F$
for all $c \in G$. -/
theorem IsSaturatedUltrapower.isClosed_iff_forall_starSet_inter_monadSet_nonempty
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {F : Set G} :
    IsClosed F ↔ ∀ c : G, (U.starSet F ∩ U.monadSet c).Nonempty → c ∈ F :=
  ⟨fun hF ↦ hF.forall_starSet_inter_monadSet_nonempty U,
    hU.isClosed_of_forall_starSet_inter_monadSet_nonempty⟩

/-- Robinson closedness criterion (`TFAE`) in a Hausdorff space $G$ with saturated ^{*}G$. -/
theorem IsSaturatedUltrapower.isClosed_tfae [T2Space G]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) (F : Set G) :
    [IsClosed F,
      ∀ h ∈ U.starSet F, h ∈ U.nearstandard G → U.st h ∈ F,
      ∀ c : G, (U.starSet F ∩ U.monadSet c).Nonempty → c ∈ F].TFAE := by
  tfae_have 1 → 3 := fun hF ↦ hF.forall_starSet_inter_monadSet_nonempty U
  tfae_have 3 → 2 := fun h3 h hhF hhNS ↦ h3 (U.st h) ⟨h, hhF, st_mem_monadSet U hhNS⟩
  tfae_have 2 → 3 := fun h2 _ ⟨h, hhF, hhc⟩ ↦
    st_of_mem_monadSet U hhc ▸ h2 h hhF (mem_nearstandard_of_mem_monadSet U hhc)
  tfae_have 3 → 1 := hU.isClosed_of_forall_starSet_inter_monadSet_nonempty
  tfae_finish

/-- If $K \subseteq G$ is compact, every $h \in {}^{*}K$ lies in $\mu(g)$ for some $g \in K$. -/
theorem _root_.IsCompact.forall_mem_starSet_exists_mem_monadSet {K : Set G} (hK : IsCompact K) :
    ∀ h ∈ U.starSet K, ∃ g ∈ K, h ∈ U.monadSet g := by
  classical
  intro h hhK; by_contra h_none; push Not at h_none
  have h_open_miss : ∀ g : G, ∃ u : Set G, IsOpen u ∧ (g ∈ K → g ∈ u ∧ h ∉ U.starSet u) := by
    intro g
    by_cases hgK : g ∈ K
    · have hnot : ¬ ∀ u : Set G, IsOpen u → g ∈ u → h ∈ U.starSet u :=
        fun hu ↦ h_none g hgK ((mem_monadSet_iff U).mpr hu)
      push Not at hnot
      rcases hnot with ⟨u, hu, hgu, hhu⟩
      exact ⟨u, hu, fun _ ↦ ⟨hgu, hhu⟩⟩
    · exact ⟨Set.univ, isOpen_univ, fun h' ↦ False.elim (hgK h')⟩
  choose u hu_open hu_spec using h_open_miss
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image (fun g _ ↦ hu_open g)
    fun g hg ↦ Set.mem_biUnion hg (hu_spec g hg).1
  have hh_union : h ∈ U.starSet (⋃ g ∈ hs_fin.toFinset, u g) :=
    starSet_mono U (by simpa using hs_cov) hhK
  rw [starSet_biUnion_finset] at hh_union
  obtain ⟨g, hgs, hgu⟩ := Set.mem_iUnion₂.mp hh_union
  exact (hu_spec g (hsK (hs_fin.mem_toFinset.mp hgs))).2 hgu

/-- For saturated ^{*}G$, if every $h \in {}^{*}K$ lies in $\mu(g)$ for some $g \in K$, then
$K$ is compact. -/
theorem IsSaturatedUltrapower.isCompact_of_forall_mem_starSet_exists_mem_monadSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {K : Set G}
    (hrob : ∀ h ∈ U.starSet K, ∃ g ∈ K, h ∈ U.monadSet g) : IsCompact K := by
  classical
  rw [isCompact_iff_finite_subcover]; intro ι c hc hcov
  by_contra h_no_sub; push Not at h_no_sub
  by_cases hι : Nonempty ι
  · obtain ⟨i₀⟩ := hι
    have hFIP : ∀ s : Finset ι, (⋂ i ∈ s, (K \ c i)).Nonempty := fun s ↦ by
      obtain ⟨g, hgK, hgc⟩ := Set.not_subset.mp (h_no_sub s)
      exact ⟨g, Set.mem_iInter₂.mpr fun i hi ↦ ⟨hgK, fun hgi ↦ hgc (Set.mem_biUnion hi hgi)⟩⟩
    obtain ⟨h, hh⟩ := hU.iInter_starSet_nonempty (A := fun i : ι ↦ K \ c i) hFIP
    have hhK : h ∈ U.starSet K :=
      ((starSet_sdiff U K (c i₀)).symm ▸ Set.mem_iInter.mp hh i₀).1
    obtain ⟨g, hgK, hhg⟩ := hrob h hhK
    obtain ⟨i, hgi⟩ := Set.mem_iUnion.mp (hcov hgK)
    exact ((starSet_sdiff U K (c i)).symm ▸ Set.mem_iInter.mp hh i).2
      ((mem_monadSet_iff U).mp hhg (c i) (hc i) hgi)
  · rw [not_nonempty_iff] at hι
    exact h_no_sub ∅ fun g hgK ↦ False.elim (hι.false (Set.mem_iUnion.mp (hcov hgK)).choose)

/-- For saturated ^{*}G$, $K$ is compact iff every $h \in {}^{*}K$ lies in $\mu(g)$ for some
$g \in K$. -/
theorem IsSaturatedUltrapower.isCompact_iff_forall_mem_starSet_exists_mem_monadSet
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {K : Set G} :
    IsCompact K ↔ ∀ h ∈ U.starSet K, ∃ g ∈ K, h ∈ U.monadSet g :=
  ⟨fun hK ↦ hK.forall_mem_starSet_exists_mem_monadSet U,
    hU.isCompact_of_forall_mem_starSet_exists_mem_monadSet⟩

/-- In a non-compact space $G$ with saturated ^{*}G$, there exists $x \notin \mathrm{NS}(G)$. -/
theorem IsSaturatedUltrapower.exists_notMem_nearstandard_of_noncompactSpace [NoncompactSpace G]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) :
    ∃ x : Germ (U : Filter I) G, x ∉ U.nearstandard G := by
  by_contra hall; push Not at hall
  refine noncompact_univ G (hU.isCompact_of_forall_mem_starSet_exists_mem_monadSet fun x _ ↦ ?_)
  obtain ⟨g, hg⟩ := (mem_nearstandard_iff U).mp (hall x); exact ⟨g, Set.mem_univ g, hg⟩

/-- Robinson compactness criterion (`TFAE`) in a Hausdorff space $G$ with saturated ^{*}G$. -/
theorem IsSaturatedUltrapower.isCompact_tfae [T2Space G]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) (K : Set G) :
    [IsCompact K,
      U.starSet K ⊆ {h : Germ (U : Filter I) G | h ∈ U.nearstandard G ∧ U.st h ∈ K},
      ∀ h ∈ U.starSet K, ∃ g ∈ K, h ∈ U.monadSet g].TFAE := by
  tfae_have 1 → 3 := fun hK ↦ hK.forall_mem_starSet_exists_mem_monadSet U
  tfae_have 3 → 2 := fun h3 h hhK ↦
    let ⟨_, hgK, hhg⟩ := h3 h hhK
    ⟨mem_nearstandard_of_mem_monadSet U hhg, (st_of_mem_monadSet U hhg).symm ▸ hgK⟩
  tfae_have 2 → 3 := fun h2 h hhK ↦
    let ⟨hhNS, hst⟩ := h2 hhK; ⟨U.st h, hst, st_mem_monadSet U hhNS⟩
  tfae_have 3 → 1 := hU.isCompact_of_forall_mem_starSet_exists_mem_monadSet
  tfae_finish

/-- If $f : G \to H$ is continuous at $g$, then `Germ.map f` maps $\mu(g)$ into $\mu(f(g))$. -/
theorem _root_.ContinuousAt.map_mem_monadSet {H : Type*} [TopologicalSpace H]
    {f : G → H} {g : G} (hf : ContinuousAt f g) {h : Germ (U : Filter I) G}
    (hh : h ∈ U.monadSet g) : Germ.map f h ∈ U.monadSet (f g) :=
  Germ.inductionOn h (fun φ hh ↦ by
    rw [Germ.map_coe, coe_mem_monadSet_iff_tendsto_nhds]
    exact hf.tendsto.comp ((U.coe_mem_monadSet_iff_tendsto_nhds φ).mp hh)) hh

/-- Robinson continuity criterion: for saturated ^{*}G$, $f : G \to H$ is continuous at $g$ iff
`Germ.map f` maps $\mu(g)$ into $\mu(f(g))$. -/
theorem IsSaturatedUltrapower.continuousAt_iff {H : Type*} [TopologicalSpace H]
    {U : Ultrafilter I} (hU : U.IsSaturatedUltrapower G) {f : G → H} {g : G} :
    ContinuousAt f g ↔ ∀ h ∈ U.monadSet g, Germ.map f h ∈ U.monadSet (f g) := by
  refine ⟨fun hf _ hh ↦ hf.map_mem_monadSet U hh, fun hmon ↦ ?_⟩
  rw [ContinuousAt, (nhds_basis_opens (f g)).tendsto_right_iff]
  rintro v ⟨hfgv, hv⟩; by_contra h_not_nhds
  let J := {u : Set G // IsOpen u ∧ g ∈ u}
  have hFIP : ∀ s : Finset J, (⋂ u ∈ s, (u.val \ (f ⁻¹' v))).Nonempty := by
    classical
    intro s
    have hnhds : (⋂ u ∈ s, u.val) ∈ 𝓝 g :=
      (isOpen_biInter_finset fun u _ ↦ u.property.1).mem_nhds
          (Set.mem_iInter₂.mpr fun u _ ↦ u.property.2)
    obtain ⟨x, hxu, hxv⟩ := Set.not_subset.mp fun hsub ↦
      h_not_nhds (Filter.mem_of_superset hnhds hsub)
    exact ⟨x, Set.mem_iInter₂.mpr fun u hu ↦ ⟨Set.mem_iInter₂.mp hxu u hu, hxv⟩⟩
  obtain ⟨h, hh⟩ := hU.iInter_starSet_nonempty (A := fun u : J ↦ u.val \ (f ⁻¹' v)) hFIP
  have hhg : h ∈ U.monadSet g := (mem_monadSet_iff U).mpr fun u hu hgu ↦
    ((starSet_sdiff U u (f ⁻¹' v)).symm ▸ Set.mem_iInter.mp hh ⟨u, hu, hgu⟩).1
  have hmap : Germ.map f h ∈ U.starSet v := (mem_monadSet_iff U).mp (hmon h hhg) v hv hfgv
  have h_univ := Set.mem_iInter.mp hh ⟨Set.univ, isOpen_univ, Set.mem_univ g⟩
  rw [starSet_sdiff, starSet_preimage] at h_univ
  exact h_univ.2 hmap

end Ultrafilter

end RobinsonCharacterizations
