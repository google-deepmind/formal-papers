module

public import PaperLib.Topology.Proximity.Cech

/-!
# Leader Product Proximities and Compact Hausdorff Identification

This module constructs the Leader binary and arbitrary indexed product Čech proximities on
Cartesian products $X \times Y$ and $\prod_{j \in J} X_j$, establishes proximal continuity of
coordinate projections together with the categorical universal properties of binary and indexed
products, proves product functoriality, coordinate-swap proximal equivalence, and preservation of
separatedness, characterizes proximity of Cartesian rectangles $(W_1 \times W_2)\,(\zeta_X \times
\zeta_Y)\,(K_1 \times K_2)$ via ultrafilters in grills, and identifies proximally continuous maps
and Leader binary products with continuous maps and normal-space Efremovič proximities on compact
Hausdorff spaces.

## Main declarations

- `CechProximity.prod`, `CechProximity.prod_def`, `CechProximity.rel_prod_iff`: the Leader binary
  product Čech proximity $\zeta_X \times \zeta_Y$ on $X \times Y$ defined via finite subset covers.
- `CechProximity.pi`, `CechProximity.pi_def`, `CechProximity.rel_pi_iff`: the Leader indexed
  product Čech proximity $\prod_{j \in J} \zeta_j$ on $\prod_{j \in J} X_j$ defined via finite
  subset covers with nonempty witnessing pieces.
- `CechProximity.isProximalContinuous_fst`, `CechProximity.isProximalContinuous_snd`,
  `CechProximity.IsProximalContinuous.prodMk`, `CechProximity.isProximalContinuous_prodMk_iff`,
  `CechProximity.isProximalContinuous_prod_iff`, `CechProximity.isProximalContinuous_eval`,
  `CechProximity.IsProximalContinuous.piMk`, `CechProximity.isProximalContinuous_pi_iff`:
  proximal continuity of projections and categorical universal properties of binary and indexed
  Leader products.
- `CechProximity.IsProximalContinuous.prodMap`, `CechProximity.IsProximalContinuous.piMap`,
  `ProximalEquiv.prodMap`, `ProximalEquiv.piMap`, `ProximalEquiv.prodComm`,
  `CechProximity.isProximalHomeomorph_swap`, `CechProximity.IsSeparated.prod`,
  `CechProximity.IsSeparated.pi`: product functoriality, coordinate-swap proximal equivalence, and
  preservation of separatedness under products.
- `CechProximity.rel_prod_prod`: exact characterization of Leader product proximity on Cartesian
  rectangles $(W_1 \times W_2)\,(\zeta_X \times \zeta_Y)\,(K_1 \times K_2) \iff
  W_1\,\zeta_X\,K_1 \land W_2\,\zeta_Y\,K_2$.
- `EfremovicProximity.isProximalContinuous_ofNormalSpace_iff_continuous`,
  `EfremovicProximity.prod_toCechProximity_ofNormalSpace`: equivalence of continuity and proximal
  continuity between compact Hausdorff spaces, and agreement of the Leader binary product with the
  normal-space Efremovič proximity on $X \times Y$.

## References

* Maram Almahariq, *Proximal and Descriptive Topological Rings: Structure and Properties*,
  arXiv:2509.01466 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace CechProximity

/-! ### Binary and indexed Leader product proximities -/

section Defs

/-- The **Leader binary product Čech proximity** $\zeta_X \times \zeta_Y$ on $X \times Y$,
declaring $A\,(\zeta_X \times \zeta_Y)\,B$ iff for every pair of finite subset covers
$A \subseteq \bigcup_{u \in s} u$ and $B \subseteq \bigcup_{v \in t} v$ in
$\mathcal{P}(X \times Y)$, there exist $u \in s$ and $v \in t$ with $\pi_1(u)\,\zeta_X\,\pi_1(v)$
and $\pi_2(u)\,\zeta_Y\,\pi_2(v)$. -/
def prod {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    CechProximity (X × Y) where
  Rel A B :=
    ∀ (s : Finset (Set (X × Y))) (t : Finset (Set (X × Y))),
      (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
        ∃ u ∈ s, ∃ v ∈ t, ζX.Rel (Prod.fst '' u) (Prod.fst '' v) ∧
          ζY.Rel (Prod.snd '' u) (Prod.snd '' v)
  symm' A B h s t hB hA := by
    obtain ⟨v, hv, u, hu, h1, h2⟩ := h t s hA hB
    exact ⟨u, hu, v, hv, ζX.symm h1, ζY.symm h2⟩
  union_iff' A B C := by
    refine ⟨fun hABC ↦ ?_, fun h s t hA hBC ↦ ?_⟩
    · by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hAB, hAC⟩ := hnot
      push Not at hAB hAC
      obtain ⟨s₁, t₁, hA₁, hB₁, hn₁⟩ := hAB
      obtain ⟨s₂, t₂, hA₂, hC₂, hn₂⟩ := hAC
      classical
      let s : Finset (Set (X × Y)) := s₁.biUnion fun u₁ ↦ s₂.image fun u₂ ↦ u₁ ∩ u₂
      let t : Finset (Set (X × Y)) := t₁ ∪ t₂
      have hAs : A ⊆ ⋃ w ∈ s, w := by
        intro p hp
        obtain ⟨u₁, hu₁, hpu₁⟩ := mem_iUnion₂.mp (hA₁ hp)
        obtain ⟨u₂, hu₂, hpu₂⟩ := mem_iUnion₂.mp (hA₂ hp)
        refine mem_iUnion₂.mpr ⟨u₁ ∩ u₂, ?_, hpu₁, hpu₂⟩
        exact Finset.mem_biUnion.mpr ⟨u₁, hu₁, Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩⟩
      have hBCt : B ∪ C ⊆ ⋃ v ∈ t, v := by
        refine union_subset (hB₁.trans fun p hp ↦ ?_) (hC₂.trans fun p hp ↦ ?_)
        · obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hp
          exact mem_iUnion₂.mpr ⟨v, Finset.mem_union_left t₂ hv, hpv⟩
        · obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hp
          exact mem_iUnion₂.mpr ⟨v, Finset.mem_union_right t₁ hv, hpv⟩
      obtain ⟨w, hw, v, hv, hX, hY⟩ := hABC s t hAs hBCt
      obtain ⟨u₁, hu₁, hmem⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hmem
      rcases Finset.mem_union.mp hv with hvt₁ | hvt₂
      · exact hn₁ u₁ hu₁ v hvt₁ (hX.mono (image_mono inter_subset_left) Subset.rfl)
          (hY.mono (image_mono inter_subset_left) Subset.rfl)
      · exact hn₂ u₂ hu₂ v hvt₂ (hX.mono (image_mono inter_subset_right) Subset.rfl)
          (hY.mono (image_mono inter_subset_right) Subset.rfl)
    · exact h.elim (fun hAB ↦ hAB s t hA (subset_union_left.trans hBC))
        fun hAC ↦ hAC s t hA (subset_union_right.trans hBC)
  nonempty_of_rel' A B h := by
    rw [← ne_empty_iff_nonempty, ← ne_empty_iff_nonempty]
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨_, hu, _⟩ := h ∅ {B} (by simp) (by simp)
      exact Finset.notMem_empty _ hu
    · rintro rfl
      obtain ⟨_, _, _, hv, _⟩ := h {A} ∅ (by simp) (by simp)
      exact Finset.notMem_empty _ hv
  rel_of_inter_nonempty' A B := fun ⟨p, hpA, hpB⟩ s t hA hB ↦ by
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hA hpA)
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (hB hpB)
    exact ⟨u, hu, v, hv,
      ζX.rel_of_inter_nonempty ⟨p.1, ⟨p, hpu, rfl⟩, ⟨p, hpv, rfl⟩⟩,
      ζY.rel_of_inter_nonempty ⟨p.2, ⟨p, hpu, rfl⟩, ⟨p, hpv, rfl⟩⟩⟩

/-- Definitional unfolding of `(ζX.prod ζY).Rel`. -/
lemma prod_def {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y)
    (A B : Set (X × Y)) :
    (ζX.prod ζY).Rel A B =
      ∀ (s : Finset (Set (X × Y))) (t : Finset (Set (X × Y))),
        (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
          ∃ u ∈ s, ∃ v ∈ t, ζX.Rel (Prod.fst '' u) (Prod.fst '' v) ∧
            ζY.Rel (Prod.snd '' u) (Prod.snd '' v) := rfl

/-- Finite-cover characterization of the Leader binary product proximity `ζX.prod ζY`. -/
@[grind =]
lemma rel_prod_iff {X Y : Type*} {ζX : CechProximity X} {ζY : CechProximity Y}
    {A B : Set (X × Y)} :
    (ζX.prod ζY).Rel A B ↔
      ∀ (s : Finset (Set (X × Y))) (t : Finset (Set (X × Y))),
        (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
          ∃ u ∈ s, ∃ v ∈ t, ζX.Rel (Prod.fst '' u) (Prod.fst '' v) ∧
            ζY.Rel (Prod.snd '' u) (Prod.snd '' v) := Iff.rfl

/-- The **Leader indexed product Čech proximity** $\prod_{j \in J} \zeta_j$ on
$\prod_{j \in J} X_j$, declaring $A\,\bigl(\prod_{j \in J} \zeta_j\bigr)\,B$ iff for every pair of
finite subset covers $A \subseteq \bigcup_{u \in s} u$ and $B \subseteq \bigcup_{v \in t} v$ in
$\mathcal{P}\bigl(\prod_{j \in J} X_j\bigr)$, there exist nonempty $u \in s$ and $v \in t$ such
that $\pi_j(u)\,\zeta_j\,\pi_j(v)$ for every $j \in J$. -/
def pi {J : Type*} {X : J → Type*} (ζ : ∀ j, CechProximity (X j)) :
    CechProximity (∀ j, X j) where
  Rel A B :=
    ∀ (s : Finset (Set (∀ j, X j))) (t : Finset (Set (∀ j, X j))),
      (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
        ∃ u ∈ s, ∃ v ∈ t, u.Nonempty ∧ v.Nonempty ∧
          ∀ j, (ζ j).Rel (Function.eval j '' u) (Function.eval j '' v)
  symm' A B h s t hB hA := by
    obtain ⟨v, hv, u, hu, hvn, hun, hj⟩ := h t s hA hB
    exact ⟨u, hu, v, hv, hun, hvn, fun j ↦ (ζ j).symm (hj j)⟩
  union_iff' A B C := by
    refine ⟨fun hABC ↦ ?_, fun h s t hA hBC ↦ ?_⟩
    · by_contra hnot
      rw [not_or] at hnot
      obtain ⟨hAB, hAC⟩ := hnot
      push Not at hAB hAC
      obtain ⟨s₁, t₁, hA₁, hB₁, hn₁⟩ := hAB
      obtain ⟨s₂, t₂, hA₂, hC₂, hn₂⟩ := hAC
      classical
      let s : Finset (Set (∀ j, X j)) := s₁.biUnion fun u₁ ↦ s₂.image fun u₂ ↦ u₁ ∩ u₂
      let t : Finset (Set (∀ j, X j)) := t₁ ∪ t₂
      have hAs : A ⊆ ⋃ w ∈ s, w := by
        intro p hp
        obtain ⟨u₁, hu₁, hpu₁⟩ := mem_iUnion₂.mp (hA₁ hp)
        obtain ⟨u₂, hu₂, hpu₂⟩ := mem_iUnion₂.mp (hA₂ hp)
        refine mem_iUnion₂.mpr ⟨u₁ ∩ u₂, ?_, hpu₁, hpu₂⟩
        exact Finset.mem_biUnion.mpr ⟨u₁, hu₁, Finset.mem_image.mpr ⟨u₂, hu₂, rfl⟩⟩
      have hBCt : B ∪ C ⊆ ⋃ v ∈ t, v := by
        refine union_subset (hB₁.trans fun p hp ↦ ?_) (hC₂.trans fun p hp ↦ ?_)
        · obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hp
          exact mem_iUnion₂.mpr ⟨v, Finset.mem_union_left t₂ hv, hpv⟩
        · obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp hp
          exact mem_iUnion₂.mpr ⟨v, Finset.mem_union_right t₁ hv, hpv⟩
      obtain ⟨w, hw, v, hv, hwn, hvn, hj⟩ := hABC s t hAs hBCt
      obtain ⟨u₁, hu₁, hmem⟩ := Finset.mem_biUnion.mp hw
      obtain ⟨u₂, hu₂, rfl⟩ := Finset.mem_image.mp hmem
      rcases Finset.mem_union.mp hv with hvt₁ | hvt₂
      · obtain ⟨j, hnj⟩ := hn₁ u₁ hu₁ v hvt₁ (hwn.mono inter_subset_left) hvn
        exact hnj ((hj j).mono (image_mono inter_subset_left) Subset.rfl)
      · obtain ⟨j, hnj⟩ := hn₂ u₂ hu₂ v hvt₂ (hwn.mono inter_subset_right) hvn
        exact hnj ((hj j).mono (image_mono inter_subset_right) Subset.rfl)
    · exact h.elim (fun hAB ↦ hAB s t hA (subset_union_left.trans hBC))
        fun hAC ↦ hAC s t hA (subset_union_right.trans hBC)
  nonempty_of_rel' A B h := by
    rw [← ne_empty_iff_nonempty, ← ne_empty_iff_nonempty]
    refine ⟨?_, ?_⟩
    · rintro rfl
      obtain ⟨_, hu, _⟩ := h ∅ {B} (by simp) (by simp)
      exact Finset.notMem_empty _ hu
    · rintro rfl
      obtain ⟨_, _, _, hv, _⟩ := h {A} ∅ (by simp) (by simp)
      exact Finset.notMem_empty _ hv
  rel_of_inter_nonempty' A B := fun ⟨p, hpA, hpB⟩ s t hA hB ↦ by
    obtain ⟨u, hu, hpu⟩ := mem_iUnion₂.mp (hA hpA)
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.mp (hB hpB)
    exact ⟨u, hu, v, hv, ⟨p, hpu⟩, ⟨p, hpv⟩,
      fun j ↦ (ζ j).rel_of_inter_nonempty ⟨p j, ⟨p, hpu, rfl⟩, ⟨p, hpv, rfl⟩⟩⟩

/-- Definitional unfolding of `(CechProximity.pi ζ).Rel`. -/
lemma pi_def {J : Type*} {X : J → Type*} (ζ : ∀ j, CechProximity (X j))
    (A B : Set (∀ j, X j)) :
    (pi ζ).Rel A B =
      ∀ (s : Finset (Set (∀ j, X j))) (t : Finset (Set (∀ j, X j))),
        (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
          ∃ u ∈ s, ∃ v ∈ t, u.Nonempty ∧ v.Nonempty ∧
            ∀ j, (ζ j).Rel (Function.eval j '' u) (Function.eval j '' v) := rfl

/-- Finite-cover characterization of the Leader indexed product proximity `CechProximity.pi ζ`. -/
@[grind =]
lemma rel_pi_iff {J : Type*} {X : J → Type*} {ζ : ∀ j, CechProximity (X j)}
    {A B : Set (∀ j, X j)} :
    (pi ζ).Rel A B ↔
      ∀ (s : Finset (Set (∀ j, X j))) (t : Finset (Set (∀ j, X j))),
        (A ⊆ ⋃ u ∈ s, u) → (B ⊆ ⋃ v ∈ t, v) →
          ∃ u ∈ s, ∃ v ∈ t, u.Nonempty ∧ v.Nonempty ∧
            ∀ j, (ζ j).Rel (Function.eval j '' u) (Function.eval j '' v) := Iff.rfl

end Defs

/-! ### Projections, categorical universal properties, functoriality, and swap -/

section Universal

/-- The first coordinate projection `Prod.fst : X × Y → X` is proximally continuous from
`ζX.prod ζY` to `ζX`. -/
lemma isProximalContinuous_fst {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    (ζX.prod ζY).IsProximalContinuous ζX Prod.fst := by
  intro A B hAB
  obtain ⟨u, hu, v, hv, hX, _⟩ := hAB {A} {B} (by simp) (by simp)
  rw [Finset.mem_singleton] at hu hv
  rwa [← hu, ← hv]

/-- The second coordinate projection `Prod.snd : X × Y → Y` is proximally continuous from
`ζX.prod ζY` to `ζY`. -/
lemma isProximalContinuous_snd {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    (ζX.prod ζY).IsProximalContinuous ζY Prod.snd := by
  intro A B hAB
  obtain ⟨u, hu, v, hv, _, hY⟩ := hAB {A} {B} (by simp) (by simp)
  rw [Finset.mem_singleton] at hu hv
  rwa [← hu, ← hv]

/-- Pairing two proximally continuous maps $f : Z \to X$ and $g : Z \to Y$ yields a proximally
continuous map $z \mapsto (f(z), g(z))$ into the Leader binary product `ζX.prod ζY`. -/
lemma IsProximalContinuous.prodMk {X Y Z : Type*} {ζX : CechProximity X} {ζY : CechProximity Y}
    {ζZ : CechProximity Z} {f : Z → X} {g : Z → Y}
    (hf : ζZ.IsProximalContinuous ζX f) (hg : ζZ.IsProximalContinuous ζY g) :
    ζZ.IsProximalContinuous (ζX.prod ζY) (fun z ↦ (f z, g z)) := by
  let h : Z → X × Y := fun z ↦ (f z, g z)
  intro W K hWK s t hWs hKt
  have hWeq : (⋃ u ∈ s, W ∩ h ⁻¹' u) = W := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (hWs ⟨z, hz, rfl⟩)
    exact mem_iUnion₂.mpr ⟨u, hu, hz, hzu⟩
  have hKeq : (⋃ v ∈ t, K ∩ h ⁻¹' v) = K := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hKt ⟨z, hz, rfl⟩)
    exact mem_iUnion₂.mpr ⟨v, hv, hz, hzv⟩
  rw [← hWeq, ← hKeq, ζZ.biUnion_finset_left_iff] at hWK
  obtain ⟨u, hu, hWK⟩ := hWK
  rw [ζZ.biUnion_finset_right_iff] at hWK
  obtain ⟨v, hv, hrel⟩ := hWK
  refine ⟨u, hu, v, hv, (hf hrel).mono ?_ ?_, (hg hrel).mono ?_ ?_⟩
  · rintro _ ⟨z, ⟨_, hzu⟩, rfl⟩
    exact ⟨h z, hzu, rfl⟩
  · rintro _ ⟨z, ⟨_, hzv⟩, rfl⟩
    exact ⟨h z, hzv, rfl⟩
  · rintro _ ⟨z, ⟨_, hzu⟩, rfl⟩
    exact ⟨h z, hzu, rfl⟩
  · rintro _ ⟨z, ⟨_, hzv⟩, rfl⟩
    exact ⟨h z, hzv, rfl⟩

/-- Categorical universal property of `CechProximity.prod` for paired maps:
$z \mapsto (f(z), g(z))$ is proximally continuous into `ζX.prod ζY` if and only if both $f$ and $g$
are proximally continuous. -/
@[simp]
theorem isProximalContinuous_prodMk_iff {X Y Z : Type*} {ζX : CechProximity X}
    {ζY : CechProximity Y} {ζZ : CechProximity Z} {f : Z → X} {g : Z → Y} :
    ζZ.IsProximalContinuous (ζX.prod ζY) (fun z ↦ (f z, g z)) ↔
      ζZ.IsProximalContinuous ζX f ∧ ζZ.IsProximalContinuous ζY g :=
  ⟨fun h ↦ ⟨(isProximalContinuous_fst ζX ζY).comp h, (isProximalContinuous_snd ζX ζY).comp h⟩,
    fun ⟨hf, hg⟩ ↦ hf.prodMk hg⟩

/-- Categorical universal property of `CechProximity.prod`: a map $f : Z \to X \times Y$ is
proximally continuous into `ζX.prod ζY` if and only if `Prod.fst ∘ f` and `Prod.snd ∘ f` are
proximally continuous. -/
theorem isProximalContinuous_prod_iff {X Y Z : Type*} {ζX : CechProximity X}
    {ζY : CechProximity Y} {ζZ : CechProximity Z} {f : Z → X × Y} :
    ζZ.IsProximalContinuous (ζX.prod ζY) f ↔
      ζZ.IsProximalContinuous ζX (Prod.fst ∘ f) ∧ ζZ.IsProximalContinuous ζY (Prod.snd ∘ f) :=
  isProximalContinuous_prodMk_iff

/-- Every coordinate evaluation `Function.eval j : (∀ i, X i) → X j` is proximally continuous from
`CechProximity.pi ζ` to `ζ j`. -/
lemma isProximalContinuous_eval {J : Type*} {X : J → Type*} (ζ : ∀ j, CechProximity (X j))
    (j : J) : (pi ζ).IsProximalContinuous (ζ j) (Function.eval j) := by
  intro A B hAB
  obtain ⟨u, hu, v, hv, _, _, hj⟩ := hAB {A} {B} (by simp) (by simp)
  rw [Finset.mem_singleton] at hu hv
  rw [hu, hv] at hj
  exact hj j

/-- Tupling a family of proximally continuous maps $f_j : Z \to X_j$ yields a proximally continuous
map $z \mapsto (f_j(z))_{j \in J}$ into `CechProximity.pi ζ`. -/
lemma IsProximalContinuous.piMk {J Z : Type*} {X : J → Type*} {ζZ : CechProximity Z}
    {ζ : ∀ j, CechProximity (X j)} {f : ∀ j, Z → X j}
    (hf : ∀ j, ζZ.IsProximalContinuous (ζ j) (f j)) :
    ζZ.IsProximalContinuous (pi ζ) (fun z j ↦ f j z) := by
  let h : Z → ∀ j, X j := fun z j ↦ f j z
  intro W K hWK s t hWs hKt
  have hWeq : (⋃ u ∈ s, W ∩ h ⁻¹' u) = W := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨u, hu, hzu⟩ := mem_iUnion₂.mp (hWs ⟨z, hz, rfl⟩)
    exact mem_iUnion₂.mpr ⟨u, hu, hz, hzu⟩
  have hKeq : (⋃ v ∈ t, K ∩ h ⁻¹' v) = K := by
    refine Subset.antisymm (iUnion₂_subset fun _ _ ↦ inter_subset_left) fun z hz ↦ ?_
    obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp (hKt ⟨z, hz, rfl⟩)
    exact mem_iUnion₂.mpr ⟨v, hv, hz, hzv⟩
  rw [← hWeq, ← hKeq, ζZ.biUnion_finset_left_iff] at hWK
  obtain ⟨u, hu, hWK⟩ := hWK
  rw [ζZ.biUnion_finset_right_iff] at hWK
  obtain ⟨v, hv, hrel⟩ := hWK
  obtain ⟨⟨z₁, _, hz₁⟩, ⟨z₂, _, hz₂⟩⟩ := ζZ.nonempty_of_rel hrel
  refine ⟨u, hu, v, hv, ⟨h z₁, hz₁⟩, ⟨h z₂, hz₂⟩, fun j ↦ ((hf j) hrel).mono ?_ ?_⟩
  · rintro _ ⟨z, ⟨_, hzu⟩, rfl⟩
    exact ⟨h z, hzu, rfl⟩
  · rintro _ ⟨z, ⟨_, hzv⟩, rfl⟩
    exact ⟨h z, hzv, rfl⟩

/-- Categorical universal property of `CechProximity.pi`: a map $f : Z \to \prod_{j \in J} X_j$ is
proximally continuous into `CechProximity.pi ζ` if and only if $z \mapsto f(z)(j)$ is proximally
continuous into `ζ j` for every $j \in J$. -/
@[simp]
theorem isProximalContinuous_pi_iff {J Z : Type*} {X : J → Type*} {ζZ : CechProximity Z}
    {ζ : ∀ j, CechProximity (X j)} {f : Z → ∀ j, X j} :
    ζZ.IsProximalContinuous (pi ζ) f ↔ ∀ j, ζZ.IsProximalContinuous (ζ j) (fun z ↦ f z j) :=
  ⟨fun h j ↦ (isProximalContinuous_eval ζ j).comp h, fun hf ↦ IsProximalContinuous.piMk hf⟩

/-- Functoriality of `CechProximity.prod`: the Cartesian product `Prod.map f g` of two proximally
continuous maps is proximally continuous. -/
lemma IsProximalContinuous.prodMap {X₁ Y₁ X₂ Y₂ : Type*} {ζX₁ : CechProximity X₁}
    {ζY₁ : CechProximity Y₁} {ζX₂ : CechProximity X₂} {ζY₂ : CechProximity Y₂}
    {f : X₁ → X₂} {g : Y₁ → Y₂} (hf : ζX₁.IsProximalContinuous ζX₂ f)
    (hg : ζY₁.IsProximalContinuous ζY₂ g) :
    (ζX₁.prod ζY₁).IsProximalContinuous (ζX₂.prod ζY₂) (Prod.map f g) :=
  (hf.comp (isProximalContinuous_fst ζX₁ ζY₁)).prodMk
    (hg.comp (isProximalContinuous_snd ζX₁ ζY₁))

/-- Functoriality of `CechProximity.pi`: the coordinatewise product `Pi.map f` of a family of
proximally continuous maps is proximally continuous. -/
lemma IsProximalContinuous.piMap {J : Type*} {X₁ X₂ : J → Type*}
    {ζ₁ : ∀ j, CechProximity (X₁ j)} {ζ₂ : ∀ j, CechProximity (X₂ j)}
    {f : ∀ j, X₁ j → X₂ j} (hf : ∀ j, (ζ₁ j).IsProximalContinuous (ζ₂ j) (f j)) :
    (pi ζ₁).IsProximalContinuous (pi ζ₂) (Pi.map f) :=
  IsProximalContinuous.piMk fun j ↦ (hf j).comp (isProximalContinuous_eval ζ₁ j)

/-- The Cartesian product `Prod.map f g` of two proximal homeomorphisms is a proximal
homeomorphism between Leader binary products. -/
lemma IsProximalHomeomorph.prodMap {X₁ Y₁ X₂ Y₂ : Type*} {ζX₁ : CechProximity X₁}
    {ζY₁ : CechProximity Y₁} {ζX₂ : CechProximity X₂} {ζY₂ : CechProximity Y₂}
    {f : X₁ → X₂} {g : Y₁ → Y₂} (hf : ζX₁.IsProximalHomeomorph ζX₂ f)
    (hg : ζY₁.IsProximalHomeomorph ζY₂ g) :
    (ζX₁.prod ζY₁).IsProximalHomeomorph (ζX₂.prod ζY₂) (Prod.map f g) := by
  obtain ⟨hfc, f', hfL, hfR, hf'c⟩ := hf
  obtain ⟨hgc, g', hgL, hgR, hg'c⟩ := hg
  exact ⟨hfc.prodMap hgc, Prod.map f' g', fun p ↦ Prod.ext (hfL p.1) (hgL p.2),
    fun q ↦ Prod.ext (hfR q.1) (hgR q.2), hf'c.prodMap hg'c⟩

/-- The coordinate swap `Prod.swap : X × Y → Y × X` is proximally continuous from `ζX.prod ζY` to
`ζY.prod ζX`. -/
lemma isProximalContinuous_swap {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    (ζX.prod ζY).IsProximalContinuous (ζY.prod ζX) Prod.swap :=
  (isProximalContinuous_snd ζX ζY).prodMk (isProximalContinuous_fst ζX ζY)

/-- The coordinate swap `Prod.swap : X × Y → Y × X` is a proximal homeomorphism between
`ζX.prod ζY` and `ζY.prod ζX`. -/
theorem isProximalHomeomorph_swap {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    (ζX.prod ζY).IsProximalHomeomorph (ζY.prod ζX) Prod.swap :=
  ⟨isProximalContinuous_swap ζX ζY, Prod.swap, Prod.swap_swap, Prod.swap_swap,
    isProximalContinuous_swap ζY ζX⟩

/-- The Leader binary product of separated Čech proximities is separated. -/
lemma IsSeparated.prod {X Y : Type*} {ζX : CechProximity X} {ζY : CechProximity Y}
    (hX : ζX.IsSeparated) (hY : ζY.IsSeparated) : (ζX.prod ζY).IsSeparated := by
  intro p q hpq
  refine Prod.ext (hX ?_) (hY ?_)
  · simpa only [image_singleton] using isProximalContinuous_fst ζX ζY hpq
  · simpa only [image_singleton] using isProximalContinuous_snd ζX ζY hpq

/-- The Leader indexed product of separated Čech proximities is separated. -/
lemma IsSeparated.pi {J : Type*} {X : J → Type*} {ζ : ∀ j, CechProximity (X j)}
    (h : ∀ j, (ζ j).IsSeparated) : (pi ζ).IsSeparated := by
  intro p q hpq
  ext j
  exact h j (by simpa only [image_singleton] using isProximalContinuous_eval ζ j hpq)

end Universal

end CechProximity

namespace ProximalEquiv

section Product

/-- Product of two bundled `ProximalEquiv`s on Leader binary product proximities. -/
def prodMap {X₁ Y₁ X₂ Y₂ : Type*} {ζX₁ : CechProximity X₁} {ζY₁ : CechProximity Y₁}
    {ζX₂ : CechProximity X₂} {ζY₂ : CechProximity Y₂}
    (e₁ : ProximalEquiv ζX₁ ζX₂) (e₂ : ProximalEquiv ζY₁ ζY₂) :
    ProximalEquiv (ζX₁.prod ζY₁) (ζX₂.prod ζY₂) where
  toEquiv := Equiv.prodCongr e₁.toEquiv e₂.toEquiv
  proximalContinuous_toFun := e₁.isProximalContinuous.prodMap e₂.isProximalContinuous
  proximalContinuous_invFun := e₁.isProximalContinuous_symm.prodMap e₂.isProximalContinuous_symm

/-- Pointwise evaluation of `ProximalEquiv.prodMap`. -/
@[simp, grind =]
lemma prodMap_apply {X₁ Y₁ X₂ Y₂ : Type*} {ζX₁ : CechProximity X₁} {ζY₁ : CechProximity Y₁}
    {ζX₂ : CechProximity X₂} {ζY₂ : CechProximity Y₂}
    (e₁ : ProximalEquiv ζX₁ ζX₂) (e₂ : ProximalEquiv ζY₁ ζY₂) (p : X₁ × Y₁) :
    e₁.prodMap e₂ p = (e₁ p.1, e₂ p.2) := rfl

/-- Symmetry of `ProximalEquiv.prodMap` acts factorwise. -/
@[simp, grind =]
lemma symm_prodMap {X₁ Y₁ X₂ Y₂ : Type*} {ζX₁ : CechProximity X₁} {ζY₁ : CechProximity Y₁}
    {ζX₂ : CechProximity X₂} {ζY₂ : CechProximity Y₂}
    (e₁ : ProximalEquiv ζX₁ ζX₂) (e₂ : ProximalEquiv ζY₁ ζY₂) :
    (e₁.prodMap e₂).symm = e₁.symm.prodMap e₂.symm := rfl

/-- Indexed product of a family of bundled `ProximalEquiv`s on Leader product proximities. -/
def piMap {J : Type*} {X₁ X₂ : J → Type*} {ζ₁ : ∀ j, CechProximity (X₁ j)}
    {ζ₂ : ∀ j, CechProximity (X₂ j)} (e : ∀ j, ProximalEquiv (ζ₁ j) (ζ₂ j)) :
    ProximalEquiv (CechProximity.pi ζ₁) (CechProximity.pi ζ₂) where
  toEquiv := Equiv.piCongrRight fun j ↦ (e j).toEquiv
  proximalContinuous_toFun := CechProximity.IsProximalContinuous.piMap fun j ↦
    (e j).isProximalContinuous
  proximalContinuous_invFun := CechProximity.IsProximalContinuous.piMap fun j ↦
    (e j).isProximalContinuous_symm

/-- Coordinatewise evaluation of `ProximalEquiv.piMap`. -/
@[simp, grind =]
lemma piMap_apply {J : Type*} {X₁ X₂ : J → Type*} {ζ₁ : ∀ j, CechProximity (X₁ j)}
    {ζ₂ : ∀ j, CechProximity (X₂ j)} (e : ∀ j, ProximalEquiv (ζ₁ j) (ζ₂ j))
    (p : ∀ j, X₁ j) (j : J) :
    ProximalEquiv.piMap e p j = e j (p j) := rfl

/-- Symmetry of `ProximalEquiv.piMap` acts coordinatewise. -/
@[simp, grind =]
lemma symm_piMap {J : Type*} {X₁ X₂ : J → Type*} {ζ₁ : ∀ j, CechProximity (X₁ j)}
    {ζ₂ : ∀ j, CechProximity (X₂ j)} (e : ∀ j, ProximalEquiv (ζ₁ j) (ζ₂ j)) :
    (ProximalEquiv.piMap e).symm = ProximalEquiv.piMap (fun j ↦ (e j).symm) := rfl

/-- Coordinate-swap bundled `ProximalEquiv` between `ζX.prod ζY` and `ζY.prod ζX`, extending
`Equiv.prodComm X Y`. -/
def prodComm {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    ProximalEquiv (ζX.prod ζY) (ζY.prod ζX) where
  toEquiv := Equiv.prodComm X Y
  proximalContinuous_toFun := CechProximity.isProximalContinuous_swap ζX ζY
  proximalContinuous_invFun := CechProximity.isProximalContinuous_swap ζY ζX

/-- Pointwise evaluation of `ProximalEquiv.prodComm`. -/
@[simp, grind =]
lemma prodComm_apply {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) (p : X × Y) :
    ProximalEquiv.prodComm ζX ζY p = p.swap := rfl

/-- The inverse of `ProximalEquiv.prodComm ζX ζY` is `ProximalEquiv.prodComm ζY ζX`. -/
@[simp, grind =]
lemma symm_prodComm {X Y : Type*} (ζX : CechProximity X) (ζY : CechProximity Y) :
    (ProximalEquiv.prodComm ζX ζY).symm = ProximalEquiv.prodComm ζY ζX := rfl

end Product

end ProximalEquiv

/-! ### Cartesian rectangles via ultrafilters in grills -/

namespace CechProximity

section Rectangles

/-- Every grill $\mathcal{G}$ on $\alpha$ (omitting $\emptyset$, upward closed, and splitting
binary unions) containing $C_0$ contains an ultrafilter $\mathcal{U}$ with $C_0 \in \mathcal{U}$. -/
private lemma exists_ultrafilter_subset_of_grill {α : Type*} {G : Set (Set α)} {C₀ : Set α}
    (hG_empty : ∅ ∉ G) (hG_mono : ∀ ⦃A B : Set α⦄, A ∈ G → A ⊆ B → B ∈ G)
    (hG_union : ∀ ⦃A B : Set α⦄, A ∪ B ∈ G → A ∈ G ∨ B ∈ G) (hC₀ : C₀ ∈ G) :
    ∃ U : Ultrafilter α, C₀ ∈ U ∧ ∀ A ∈ U, A ∈ G := by
  let F : Filter α :=
    { sets := {E : Set α | C₀ \ E ∉ G}
      univ_sets := by simpa only [mem_ofPred_eq, sdiff_univ] using hG_empty
      sets_of_superset := fun {E₁ E₂} hE₁ hsub hE₂ ↦
        hE₁ (hG_mono hE₂ (sdiff_subset_sdiff_right hsub))
      inter_sets := fun {E₁ E₂} hE₁ hE₂ hmem ↦ by
        rw [mem_ofPred_eq, sdiff_inter] at hmem
        exact (hG_union hmem).elim hE₁ hE₂ }
  have hF : F.NeBot := by
    refine ⟨fun hbot ↦ ?_⟩
    have hemp : ∅ ∈ F := by rw [hbot]; exact mem_bot
    exact absurd (by simpa only [F, Filter.mem_mk, mem_ofPred_eq, sdiff_empty] using hemp)
      (not_not.mpr hC₀)
  have hC₀F : C₀ ∈ F := by
    change C₀ \ C₀ ∉ G
    simpa only [Set.sdiff_self] using hG_empty
  let U : Ultrafilter α := Ultrafilter.of F
  have hUF : (U : Filter α) ≤ F := Ultrafilter.of_le F
  refine ⟨U, hUF hC₀F, fun A hAU ↦ ?_⟩
  by_contra hAG
  have hcomplF : Aᶜ ∈ F := by
    change C₀ \ Aᶜ ∉ G
    intro hmem
    exact hAG (hG_mono hmem (by rw [Set.sdiff_compl]; exact inter_subset_right))
  exact U.compl_notMem_iff.mpr hAU (hUF hcomplF)

/-- If $W\,\zeta\,K$ in a Čech proximity space, there exist ultrafilters $\mathcal{U} \ni W$ and
$\mathcal{V} \ni K$ such that $A\,\zeta\,B$ for all $A \in \mathcal{U}$ and $B \in \mathcal{V}$. -/
private lemma exists_ultrafilter_pair_of_rel {α : Type*} {ζ : CechProximity α} {W K : Set α}
    (hWK : ζ.Rel W K) :
    ∃ U V : Ultrafilter α, W ∈ U ∧ K ∈ V ∧ ∀ A ∈ U, ∀ B ∈ V, ζ.Rel A B := by
  obtain ⟨U, hWU, hUK⟩ :=
    exists_ultrafilter_subset_of_grill (G := {A : Set α | ζ.Rel A K})
      ζ.empty_left (fun _ _ hA hsub ↦ hA.mono hsub Subset.rfl)
      (fun _ _ hAB ↦ ζ.union_left_iff.mp hAB) hWK
  obtain ⟨V, hKV, hUV⟩ :=
    exists_ultrafilter_subset_of_grill (G := {B : Set α | ∀ A ∈ U, ζ.Rel A B})
      (fun h ↦ ζ.empty_right (h W hWU))
      (fun _ _ hB hsub A hAU ↦ (hB A hAU).mono Subset.rfl hsub)
      (fun B₁ B₂ hB ↦ by
        by_contra hnot
        rw [not_or] at hnot
        obtain ⟨h₁, h₂⟩ := hnot
        simp only [mem_ofPred_eq] at h₁ h₂
        push Not at h₁ h₂
        obtain ⟨A₁, hA₁U, hn₁⟩ := h₁
        obtain ⟨A₂, hA₂U, hn₂⟩ := h₂
        rcases ζ.union_iff.mp (hB (A₁ ∩ A₂) (U.inter_mem hA₁U hA₂U)) with hrel₁ | hrel₂
        · exact hn₁ (hrel₁.mono inter_subset_left Subset.rfl)
        · exact hn₂ (hrel₂.mono inter_subset_right Subset.rfl))
      hUK
  exact ⟨U, V, hWU, hKV, fun A hAU B hBV ↦ hUV B hBV A hAU⟩

/-- If an ultrafilter $\mathcal{W}$ on $X \times Y$ refines $\mathcal{U}_1 \times \mathcal{U}_2$
for ultrafilters $\mathcal{U}_1$ on $X$ and $\mathcal{U}_2$ on $Y$, then every $u \in \mathcal{W}$
projects into $\mathcal{U}_1$ and $\mathcal{U}_2$. -/
private lemma image_fst_snd_mem_of_le_prod {X Y : Type*} {U₁ : Ultrafilter X}
    {U₂ : Ultrafilter Y} {W : Ultrafilter (X × Y)}
    (hW : (W : Filter (X × Y)) ≤ (U₁ : Filter X) ×ˢ (U₂ : Filter Y))
    {u : Set (X × Y)} (hu : u ∈ W) :
    Prod.fst '' u ∈ U₁ ∧ Prod.snd '' u ∈ U₂ := by
  refine ⟨?_, ?_⟩
  · by_contra hnot
    have hc : (Prod.fst '' u)ᶜ ∈ U₁ := U₁.compl_mem_iff_notMem.mpr hnot
    have hrect : (Prod.fst '' u)ᶜ ×ˢ (Set.univ : Set Y) ∈ W :=
      hW (prod_mem_prod hc U₂.univ_mem)
    obtain ⟨p, hpu, hpnot, -⟩ := Filter.nonempty_of_mem (W.inter_mem hu hrect)
    exact hpnot ⟨p, hpu, rfl⟩
  · by_contra hnot
    have hc : (Prod.snd '' u)ᶜ ∈ U₂ := U₂.compl_mem_iff_notMem.mpr hnot
    have hrect : (Set.univ : Set X) ×ˢ (Prod.snd '' u)ᶜ ∈ W :=
      hW (prod_mem_prod U₁.univ_mem hc)
    obtain ⟨p, hpu, -, hpnot⟩ := Filter.nonempty_of_mem (W.inter_mem hu hrect)
    exact hpnot ⟨p, hpu, rfl⟩

/-- Two Cartesian rectangles $W_1 \times W_2$ and $K_1 \times K_2$ are related in the Leader binary
product `ζX.prod ζY` if and only if $W_1\,\zeta_X\,K_1$ and $W_2\,\zeta_Y\,K_2$. -/
@[simp]
theorem rel_prod_prod {X Y : Type*} {ζX : CechProximity X} {ζY : CechProximity Y}
    {W₁ K₁ : Set X} {W₂ K₂ : Set Y} :
    (ζX.prod ζY).Rel (W₁ ×ˢ W₂) (K₁ ×ˢ K₂) ↔ ζX.Rel W₁ K₁ ∧ ζY.Rel W₂ K₂ := by
  refine ⟨fun h ↦ ⟨(isProximalContinuous_fst ζX ζY h).mono (fst_image_prod_subset W₁ W₂)
      (fst_image_prod_subset K₁ K₂),
    (isProximalContinuous_snd ζX ζY h).mono (snd_image_prod_subset W₁ W₂)
      (snd_image_prod_subset K₁ K₂)⟩,
    fun ⟨hX, hY⟩ s t hWs hKt ↦ ?_⟩
  obtain ⟨U₁, V₁, hW₁U₁, hK₁V₁, hUV₁⟩ := exists_ultrafilter_pair_of_rel hX
  obtain ⟨U₂, V₂, hW₂U₂, hK₂V₂, hUV₂⟩ := exists_ultrafilter_pair_of_rel hY
  let W_uf : Ultrafilter (X × Y) := Ultrafilter.of ((U₁ : Filter X) ×ˢ (U₂ : Filter Y))
  let Z_uf : Ultrafilter (X × Y) := Ultrafilter.of ((V₁ : Filter X) ×ˢ (V₂ : Filter Y))
  have hW_le : (W_uf : Filter (X × Y)) ≤ (U₁ : Filter X) ×ˢ (U₂ : Filter Y) :=
    Ultrafilter.of_le _
  have hZ_le : (Z_uf : Filter (X × Y)) ≤ (V₁ : Filter X) ×ˢ (V₂ : Filter Y) :=
    Ultrafilter.of_le _
  have hW_mem : (⋃ u ∈ (s : Set (Set (X × Y))), u) ∈ W_uf :=
    mem_of_superset (hW_le (prod_mem_prod hW₁U₁ hW₂U₂)) hWs
  have hZ_mem : (⋃ v ∈ (t : Set (Set (X × Y))), v) ∈ Z_uf :=
    mem_of_superset (hZ_le (prod_mem_prod hK₁V₁ hK₂V₂)) hKt
  obtain ⟨u, hus, huW⟩ := (W_uf.finite_biUnion_mem_iff s.finite_toSet).mp hW_mem
  obtain ⟨v, hvt, hvZ⟩ := (Z_uf.finite_biUnion_mem_iff t.finite_toSet).mp hZ_mem
  obtain ⟨hu₁, hu₂⟩ := image_fst_snd_mem_of_le_prod hW_le huW
  obtain ⟨hv₁, hv₂⟩ := image_fst_snd_mem_of_le_prod hZ_le hvZ
  exact ⟨u, hus, v, hvt, hUV₁ _ hu₁ _ hv₁, hUV₂ _ hu₂ _ hv₂⟩

end Rectangles

end CechProximity

/-! ### Compact Hausdorff identification -/

/-- Any continuous map between normal topological spaces is proximally continuous with respect to
their normal-space Efremovič proximities. -/
lemma Continuous.isProximalContinuous_ofNormalSpace {X Y : Type*}
    [TopologicalSpace X] [NormalSpace X] [TopologicalSpace Y] [NormalSpace Y] {f : X → Y}
    (hf : Continuous f) :
    (EfremovicProximity.ofNormalSpace X).toCechProximity.IsProximalContinuous
      (EfremovicProximity.ofNormalSpace Y).toCechProximity f := by
  rintro A B ⟨x, hxA, hxB⟩
  exact ⟨f x, image_closure_subset_closure_image hf ⟨x, hxA, rfl⟩,
    image_closure_subset_closure_image hf ⟨x, hxB, rfl⟩⟩

namespace EfremovicProximity

section CompactHausdorff

/-- Between compact Hausdorff spaces $X$ and $Y$, a map $f : X \to Y$ is proximally continuous with
respect to `ofNormalSpace` if and only if $f$ is continuous. -/
theorem isProximalContinuous_ofNormalSpace_iff_continuous {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] {f : X → Y} :
    (ofNormalSpace X).toCechProximity.IsProximalContinuous
      (ofNormalSpace Y).toCechProximity f ↔ Continuous f := by
  refine ⟨fun hf ↦ ?_, fun hf ↦ hf.isProximalContinuous_ofNormalSpace⟩
  have hcont := hf.continuous
  rwa [toTopologicalSpace_toCechProximity, toTopologicalSpace_toCechProximity,
    toTopologicalSpace_ofNormalSpace_of_regularSpace,
    toTopologicalSpace_ofNormalSpace_of_regularSpace] at hcont

/-- On compact Hausdorff spaces $X$ and $Y$, the Leader binary product of their normal-space
Efremovič proximities coincides with the normal-space Efremovič proximity on $X \times Y$. -/
theorem prod_toCechProximity_ofNormalSpace {X Y : Type*}
    [TopologicalSpace X] [CompactSpace X] [T2Space X]
    [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] :
    (ofNormalSpace X).toCechProximity.prod (ofNormalSpace Y).toCechProximity =
      (ofNormalSpace (X × Y)).toCechProximity := by
  ext A B
  refine ⟨fun hAB ↦ ?_, fun hAB ↦ ?_⟩
  · obtain ⟨U, V, hAU, hBV, hUV⟩ := CechProximity.exists_ultrafilter_pair_of_rel hAB
    obtain ⟨p, -, hp⟩ := isCompact_univ.ultrafilter_le_nhds U (by simp)
    obtain ⟨q, -, hq⟩ := isCompact_univ.ultrafilter_le_nhds V (by simp)
    have hpA : p ∈ _root_.closure A :=
      mem_closure_iff_nhds.mpr fun O hO ↦ Filter.nonempty_of_mem (U.inter_mem (hp hO) hAU)
    have hqB : q ∈ _root_.closure B :=
      mem_closure_iff_nhds.mpr fun O hO ↦ Filter.nonempty_of_mem (V.inter_mem (hq hO) hBV)
    suffices hpq : p = q by exact ⟨p, hpA, hpq ▸ hqB⟩
    by_contra hne
    rcases not_and_or.mp (mt Prod.ext_iff.mpr hne) with hne₁ | hne₂
    · obtain ⟨O₁, O₂, hO₁, hO₂, hpO₁, hqO₂, hdisj⟩ := t2_separation hne₁
      obtain ⟨F₁, ⟨hF₁_nhds, hF₁_closed⟩, hF₁O₁⟩ :=
        (closed_nhds_basis p.1).mem_iff.mp (hO₁.mem_nhds hpO₁)
      obtain ⟨F₂, ⟨hF₂_nhds, hF₂_closed⟩, hF₂O₂⟩ :=
        (closed_nhds_basis q.1).mem_iff.mp (hO₂.mem_nhds hqO₂)
      have hrel := CechProximity.isProximalContinuous_fst _ _
        (hUV _ (hp (continuous_fst.continuousAt hF₁_nhds))
          _ (hq (continuous_fst.continuousAt hF₂_nhds)))
      have hFrel : (ofNormalSpace X).toCechProximity.Rel F₁ F₂ :=
        hrel.mono (image_preimage_subset Prod.fst F₁) (image_preimage_subset Prod.fst F₂)
      rw [rel_toCechProximity_iff, rel_ofNormalSpace_iff,
        hF₁_closed.closure_eq, hF₂_closed.closure_eq] at hFrel
      obtain ⟨x, hx₁, hx₂⟩ := hFrel
      exact disjoint_left.mp hdisj (hF₁O₁ hx₁) (hF₂O₂ hx₂)
    · obtain ⟨O₁, O₂, hO₁, hO₂, hpO₁, hqO₂, hdisj⟩ := t2_separation hne₂
      obtain ⟨F₁, ⟨hF₁_nhds, hF₁_closed⟩, hF₁O₁⟩ :=
        (closed_nhds_basis p.2).mem_iff.mp (hO₁.mem_nhds hpO₁)
      obtain ⟨F₂, ⟨hF₂_nhds, hF₂_closed⟩, hF₂O₂⟩ :=
        (closed_nhds_basis q.2).mem_iff.mp (hO₂.mem_nhds hqO₂)
      have hrel := CechProximity.isProximalContinuous_snd _ _
        (hUV _ (hp (continuous_snd.continuousAt hF₁_nhds))
          _ (hq (continuous_snd.continuousAt hF₂_nhds)))
      have hFrel : (ofNormalSpace Y).toCechProximity.Rel F₁ F₂ :=
        hrel.mono (image_preimage_subset Prod.snd F₁) (image_preimage_subset Prod.snd F₂)
      rw [rel_toCechProximity_iff, rel_ofNormalSpace_iff,
        hF₁_closed.closure_eq, hF₂_closed.closure_eq] at hFrel
      obtain ⟨y, hy₁, hy₂⟩ := hFrel
      exact disjoint_left.mp hdisj (hF₁O₁ hy₁) (hF₂O₂ hy₂)
  · have hid : (ofNormalSpace (X × Y)).toCechProximity.IsProximalContinuous
        ((ofNormalSpace X).toCechProximity.prod (ofNormalSpace Y).toCechProximity)
        (fun p ↦ (p.1, p.2)) := by
      rw [CechProximity.isProximalContinuous_prodMk_iff]
      exact ⟨continuous_fst.isProximalContinuous_ofNormalSpace,
        continuous_snd.isProximalContinuous_ofNormalSpace⟩
    simpa only [Prod.mk.eta, image_id'] using hid hAB

end CompactHausdorff

end EfremovicProximity
