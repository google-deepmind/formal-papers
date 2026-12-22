module

public import PaperLib.Topology.InfiniteDimensionalManifolds.AbsoluteRetract
public import PaperLib.Topology.InfiniteDimensionalManifolds.DiscreteCells
public import PaperLib.Topology.InfiniteDimensionalManifolds.DisjointMaps

import PaperLib.Meta.Megatheorem
import PaperLib.Topology.InfiniteDimensionalManifolds.CurtisDobrowolskiMogilski.Models
import PaperLib.Topology.InfiniteDimensionalManifolds.GroupDiscreteCells

/-!
# Toruńczyk's Characterizations of $Q$ and $\ell_2$ and the Dobrowolski–Toruńczyk Theorem

This module unifies Toruńczyk's two canonical published characterization theorems (1980, 1981) for
the Hilbert cube $Q = [0, 1]^{\mathbb{N}}$ and the separable real Hilbert space $\ell_2$ under a
single atomic published megatheorem (`PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`),
deriving both `PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization` and
`PaperLib.TopologicalSpace.torunczyk_ell2_characterization` as `@[megatheorem_corollary]` theorems
via unconditional closed-discrete spectrum and discrete-cell bridge theorems proved under standard
Lean axioms (`propext`, `Classical.choice`, `Quot.sound`), together with unconditional
forward-necessity theorems, nontrivial base-case witnesses, full hypothesis-sharpness
counterexamples, and further `@[megatheorem_corollary]` consequences (including the
Dobrowolski–Toruńczyk theorem for Polish absolute-retract groups, the Kadec–Anderson theorem, and
Anderson's theorems):

0. **Unified Toruńczyk characterization of Polish model ARs (Toruńczyk, 1980, 1981)**:
   closed-discrete embeddings (`PaperLib.TopologicalSpace.HasClosedDiscreteEmbedding`),
   $\iota$-indexed discrete cells (`PaperLib.TopologicalSpace.HasDiscreteCellsFor`), Toruńczyk's
   closed-discrete cells property
   (`PaperLib.TopologicalSpace.HasTorunczykClosedDiscreteCellsProperty`), unconditional closed-
   discrete spectrum and bridge reductions for compact infinite $T_1$ spaces, compact metric ARs
   with the disjoint-maps property, non-compact Polish spaces, and Polish spaces with the
   discrete-cells property, the unified megatheorem
   `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`, base-case witnesses across all
   three regimes (`PUnit`, `Q × [0, 1] ≃ₜ Q`, `ℓ₂ × ℝ ≃ₜ ℓ₂`), and sharpness counterexamples
   dropping `PolishSpace` (`ℓ₂^f`), `IsAbsoluteRetractForMetrizable` (`ℓ₂ × Bool`), matching
   closed-discrete spectra (`Q` vs. `ℓ₂`), and the closed-discrete cells property (`ℝ` vs. `ℓ₂`).
1. **Toruńczyk's characterization of the Hilbert cube (Toruńczyk, 1980)**: unconditional forward
   necessity across arbitrary universes, the `@[megatheorem_corollary]` theorem
   `PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`, base-case witnesses on $Q$
   and $Q \times [0, 1]$, sharpness counterexamples dropping $\mathrm{AR}(\mathcal{M})$
   ($Q \times \{0, 1\}$), compactness ($Q \times \mathbb{R}$), and the disjoint-maps property
   ($[0, 1]$), universe-polymorphic characterization equivalence, and compact absolute-retract and
   compact convex factor stabilization ($X \times Y \simeq_t Q$, $Q \times Y \simeq_t Q$, and
   $Q \times C \simeq_t Q$).
2. **Toruńczyk's characterization of $\ell_2$ (Toruńczyk, 1981) and Dobrowolski–Toruńczyk (1981)**:
   unconditional forward necessity across arbitrary universes, the `@[megatheorem_corollary]`
   theorem `PaperLib.TopologicalSpace.torunczyk_ell2_characterization`, the proved
   `@[megatheorem_corollary]` `PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group` (combining
   `PaperLib.TopologicalSpace.torunczyk_ell2_characterization` with
   `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_topologicalGroup`), base-case witnesses
   on $\ell_2$, $\ell_2 \times \mathbb{R}$, and `Multiplicative ell2Space`, sharpness
   counterexamples dropping non-local-compactness / discrete-cells ($\mathbb{R}$ and $Q$),
   $\mathrm{AR}(\mathcal{M})$ ($\ell_2 \times \{0, 1\}$ and
   `Multiplicative ell2Space × ℤˣ`), complete metrizability ($\ell_2^f$), and separability
   ($\ell^2(\mathbb{R})$), universe-polymorphic characterization equivalence and compact factor
   stabilization ($\ell_2 \times Y \simeq_t \ell_2$ and $\ell_2 \times Q \simeq_t \ell_2$),
   multiplicative and additive Dobrowolski–Toruńczyk theorems, the Kadec–Anderson theorem for
   separable infinite-dimensional Fréchet and Banach spaces, and Anderson's theorems
   $\mathbb{R}^{\mathbb{N}} \simeq_t \ell_2$ and $s \simeq_t \ell_2$.

## Main results

- `PaperLib.TopologicalSpace.HasClosedDiscreteEmbedding`,
  `PaperLib.TopologicalSpace.HasDiscreteCellsFor`,
  `PaperLib.TopologicalSpace.HasTorunczykClosedDiscreteCellsProperty`: closed discrete embeddings
  and Toruńczyk's closed-discrete cells property unifying the disjoint-maps and discrete-cells
  hypotheses.
- `PaperLib.TopologicalSpace.hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite`,
  `PaperLib.TopologicalSpace.hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps`,
  `PaperLib.TopologicalSpace.hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact`,
  `PaperLib.TopologicalSpace.hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells`:
  unconditional closed-discrete spectrum and bridge reductions under standard Lean axioms.
- `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`: unified published megatheorem
  characterizing homeomorphisms between Polish absolute retracts via matching closed-discrete
  embedding spectra and Toruńczyk's closed-discrete cells property.
- `PaperLib.TopologicalSpace.compactSpace_of_nonempty_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.tietzeExtension_of_nonempty_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.compact_and_ar_and_disjointMaps_of_nonempty_homeomorph_hilbertCube`:
  unconditional forward necessity for spaces homeomorphic to `TopologicalSpace.HilbertCube`.
- `PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: `@[megatheorem_corollary]`
  Hilbert-cube characterization theorem deduced from
  `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`.
- `PaperLib.TopologicalSpace.exists_nontrivial_torunczyk_hypotheses`,
  `PaperLib.TopologicalSpace.not_nonempty_hilbertCube_prod_bool_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.not_nonempty_hilbertCube_prod_real_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.not_nonempty_unitInterval_homeomorph_hilbertCube_sharpness`:
  base-case non-vacuity and hypothesis-sharpness counterexamples for $Q$ under standard Lean axioms.
- `PaperLib.TopologicalSpace.nonempty_homeomorph_hilbertCube_of_disjointMaps`,
  `PaperLib.TopologicalSpace.nonempty_subspace_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_hilbertCube_iff`,
  `PaperLib.TopologicalSpace.nonempty_prod_homeomorph_hilbertCube`,
  `PaperLib.TopologicalSpace.nonempty_hilbertCube_prod_homeomorph`,
  `PaperLib.TopologicalSpace.nonempty_hilbertCube_prod_convex_homeomorph`:
  `@[megatheorem_corollary]` consequences for $Q$.
- `PaperLib.TopologicalSpace.polishSpace_of_nonempty_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.polish_and_ar_and_discreteCells_of_nonempty_homeomorph_ell2Space`:
  unconditional forward necessity for spaces homeomorphic to `TopologicalSpace.ell2Space`.
- `PaperLib.TopologicalSpace.torunczyk_ell2_characterization`: `@[megatheorem_corollary]`
  $\ell_2$ characterization theorem deduced from
  `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`.
- `PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group`: proved `@[megatheorem_corollary]`
  characterizing `TopologicalSpace.ell2Space` among non-locally-compact Polish topological groups
  in an arbitrary universe, deduced from
  `PaperLib.TopologicalSpace.torunczyk_ell2_characterization` via
  `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_topologicalGroup`.
- `PaperLib.TopologicalSpace.not_nonempty_real_homeomorph_ell2Space_sharpness`,
  `PaperLib.TopologicalSpace.not_nonempty_hilbertCube_homeomorph_ell2Space_sharpness`,
  `PaperLib.TopologicalSpace.not_nonempty_ell2Space_prod_bool_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.not_nonempty_ell2Space_prod_intUnits_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.not_nonempty_finiteSupportL2_homeomorph_ell2Space_sharpness`,
  `PaperLib.TopologicalSpace.not_nonempty_lp_real_homeomorph_ell2Space_sharpness`:
  hypothesis-sharpness counterexamples for $\ell_2$ under standard Lean axioms.
- `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_discreteCells`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_iff`,
  `PaperLib.TopologicalSpace.nonempty_prod_homeomorph_ell2Space_of_compactSpace`,
  `PaperLib.TopologicalSpace.nonempty_ell2Space_prod_homeomorph_of_compactSpace`,
  `PaperLib.TopologicalSpace.nonempty_ell2Space_prod_hilbertCube_homeomorph`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalGroup`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_topologicalAddGroup`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_locallyConvexSpace`,
  `PaperLib.TopologicalSpace.nonempty_homeomorph_ell2Space_of_banachSpace`,
  `PaperLib.TopologicalSpace.nonempty_pi_nat_real_homeomorph_ell2Space`,
  `PaperLib.TopologicalSpace.nonempty_hilbertCubePseudoInterior_homeomorph_ell2Space`:
  `@[megatheorem_corollary]` consequences for $\ell_2$, including the Kadec–Anderson and Anderson
  theorems.

## References

- H. Toruńczyk (1980), "On CE-images of the Hilbert cube and characterization of $Q$-manifolds",
  *Fundamenta Mathematicae* **106**, no. 1, 31–40 (DOI: `10.4064/fm-106-1-31-40`).
- H. Toruńczyk (1981), "Characterizing Hilbert space topology", *Fundamenta Mathematicae* **111**,
  no. 3, 247–262 (DOI: `10.4064/fm-111-3-247-262`).
- T. Dobrowolski and H. Toruńczyk (1981), "Separable complete ANR's admitting a group structure are
  Hilbert manifolds", *Topology and its Applications* **12**, no. 3, 229–235
  (DOI: `10.1016/0166-8641(81)90001-8`).
- R. D. Anderson (1966), "Hilbert space is homeomorphic to the countable infinite product of
  lines", *Bulletin of the American Mathematical Society* **72**, no. 3, 515–519
  (DOI: `10.1090/S0002-9904-1966-11524-0`).
- M. I. Kadec (1967), "A proof of the topological equivalence of all separable infinite-dimensional
  Banach spaces", *Functional Analysis and Its Applications* **1**, no. 1, 53–62
  (DOI: `10.1007/BF01075865`).
- T. A. Chapman (1976), *Lectures on Hilbert Cube Manifolds*, CBMS Regional Conference Series in
  Mathematics **28**, American Mathematical Society (DOI: `10.1090/cbms/028`).
- C. Bessaga and A. Pełczyński (1975), *Selected Topics in Infinite-Dimensional Topology*,
  Monografie Matematyczne **58**, Polish Scientific Publishers (PWN), Warsaw.
- K. Sakai (2013), *Geometric Aspects of General Topology*, Springer Monographs in Mathematics,
  Springer (DOI: `10.1007/978-4-431-54397-8`).
- K. Sakai (2020), *Topology of Infinite-Dimensional Manifolds*, Springer Monographs in
  Mathematics, Springer (DOI: `10.1007/978-981-15-7575-4`).
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped PiCountable

universe w u v

namespace PaperLib

namespace TopologicalSpace

/-! ### 0. Unified Toruńczyk Characterization of Polish Model ARs (Toruńczyk, 1980, 1981) -/

section UnifiedPolishARCharacterization

/-- An index type `ι` admits a *closed discrete embedding* into a topological space `X` if there
exists a closed topological embedding `e : ι → X` when `ι` is endowed with the discrete topology
`⊥`. -/
@[expose]
def HasClosedDiscreteEmbedding (ι : Type*) (X : Type*) [TopologicalSpace X] : Prop :=
  ∃ e : ι → X, @Topology.IsClosedEmbedding ι X ⊥ _ e

/-- A topological space `X` satisfies the `ι`-indexed *discrete-cells property* if every `ι`-indexed
family of continuous maps `HilbertCube → X` can be approximated inside any open cover of `X` by a
family of continuous maps whose ranges form a discrete family in `X`. -/
@[expose]
def HasDiscreteCellsFor (X : Type*) [TopologicalSpace X] (ι : Type*) : Prop :=
  ∀ 𝒰 : Set (Set X), (∀ U ∈ 𝒰, IsOpen U) → ⋃₀ 𝒰 = Set.univ →
    ∀ f : ι → HilbertCube → X, (∀ i, Continuous (f i)) →
      ∃ g : ι → HilbertCube → X, (∀ i, Continuous (g i)) ∧
        (∀ i z, ∃ U ∈ 𝒰, f i z ∈ U ∧ g i z ∈ U) ∧
        IsDiscreteFamily (fun i ↦ Set.range (g i))

/-- **Toruńczyk's closed-discrete cells property**: every index type `ι : Type` admitting a closed
discrete embedding into `X` satisfies `PaperLib.TopologicalSpace.HasDiscreteCellsFor X ι`. -/
@[expose]
def HasTorunczykClosedDiscreteCellsProperty (X : Type*) [TopologicalSpace X] : Prop :=
  ∀ (ι : Type), HasClosedDiscreteEmbedding ι X → HasDiscreteCellsFor X ι

/-- The empty index type admits a closed discrete embedding into every topological space. -/
@[simp]
theorem hasClosedDiscreteEmbedding_empty (X : Type*) [TopologicalSpace X] :
    HasClosedDiscreteEmbedding Empty X := by
  let _ : TopologicalSpace Empty := ⊥
  have : DiscreteTopology Empty := ⟨rfl⟩
  refine ⟨Empty.elim, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology (fun a ↦ Empty.elim a) fun s _ ↦ ?_⟩
  rw [Set.image_eq_empty.mpr (Set.eq_empty_of_isEmpty s)]
  exact isClosed_empty

/-- Every topological space trivially satisfies the `Empty`-indexed discrete-cells property. -/
@[simp]
theorem hasDiscreteCellsFor_empty (X : Type*) [TopologicalSpace X] :
    HasDiscreteCellsFor X Empty := fun _ _ _ _ _ ↦
  ⟨Empty.elim, fun i ↦ Empty.elim i, fun i ↦ Empty.elim i,
    fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun i _ ↦ Empty.elim i⟩⟩

/-- In any $T_1$ space `X`, `PUnit` admits a closed discrete embedding into `X` if and only if `X`
is nonempty. -/
@[simp]
theorem hasClosedDiscreteEmbedding_punit_iff (X : Type*) [TopologicalSpace X] [T1Space X] :
    HasClosedDiscreteEmbedding PUnit X ↔ Nonempty X := by
  refine ⟨fun ⟨e, _⟩ ↦ ⟨e PUnit.unit⟩, fun ⟨x⟩ ↦ ?_⟩
  let _ : TopologicalSpace PUnit := ⊥
  have : DiscreteTopology PUnit := ⟨rfl⟩
  refine ⟨fun _ ↦ x, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology (fun _ _ _ ↦ Subsingleton.elim _ _)
    fun s _ ↦ (Set.toFinite _).isClosed⟩

private theorem finite_of_hasClosedDiscreteEmbedding_of_compactSpace {ι : Type*} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] (h : HasClosedDiscreteEmbedding ι X) : Finite ι := by
  obtain ⟨e, he⟩ := h
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have hK : IsCompact (Set.univ : Set ι) :=
    he.isInducing.isCompact_iff.mpr (by simpa [Set.image_univ] using he.isClosed_range.isCompact)
  have : CompactSpace ι := ⟨hK⟩
  exact finite_of_compact_of_discrete

private theorem countable_of_hasClosedDiscreteEmbedding_of_secondCountable {ι : Type*} {X : Type*}
    [TopologicalSpace X] [SecondCountableTopology X] (h : HasClosedDiscreteEmbedding ι X) :
    Countable ι := by
  obtain ⟨e, he⟩ := h
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  have : SecondCountableTopology ι := he.isInducing.secondCountableTopology
  obtain ⟨s, hs_cnt, hs_dense⟩ := TopologicalSpace.exists_countable_dense ι
  have hs_univ : s = Set.univ := by
    rw [← hs_dense.closure_eq, (isClosed_discrete s).closure_eq]
  exact Set.countable_univ_iff.mp (hs_univ ▸ hs_cnt)

private theorem infinite_of_connected_t1_nontrivial {X : Type*} [TopologicalSpace X]
    [ConnectedSpace X] [T1Space X] [Nontrivial X] : Infinite X := by
  refine not_finite_iff_infinite.mp fun hfin ↦ ?_
  obtain ⟨x, y, hxy⟩ := exists_pair_ne X
  have hcl : IsClosed ({x} : Set X) := isClosed_singleton
  have hop : IsOpen ({x} : Set X) := by
    rw [← isClosed_compl_iff]
    exact (Set.toFinite _).isClosed
  have huniv : ({x} : Set X) = Set.univ :=
    IsClopen.eq_univ ⟨hcl, hop⟩ (Set.singleton_nonempty x)
  have hy : y ∈ ({x} : Set X) := huniv.symm ▸ Set.mem_univ y
  exact hxy hy.symm

/-- **Compact infinite $T_1$ closed-discrete spectrum**: an index type `ι` admits a closed discrete
embedding into an infinite compact $T_1$ space `X` if and only if `ι` is finite. -/
theorem hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite {ι : Type*} {X : Type*}
    [TopologicalSpace X] [CompactSpace X] [T1Space X] [Infinite X] :
    HasClosedDiscreteEmbedding ι X ↔ Finite ι := by
  refine ⟨finite_of_hasClosedDiscreteEmbedding_of_compactSpace, fun hfin ↦ ?_⟩
  obtain ⟨n, ⟨eqv⟩⟩ := Finite.exists_equiv_fin ι
  let embNat : ℕ ↪ X := Infinite.natEmbedding X
  let e : ι → X := fun i ↦ embNat (eqv i).val
  have he_inj : Function.Injective e :=
    embNat.injective.comp (Fin.val_injective.comp eqv.injective)
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  refine ⟨e, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology he_inj fun s _ ↦ (Set.toFinite (e '' s)).isClosed⟩

private theorem exists_disjoint_fin_approx_hilbertCube {X : Type*} [MetricSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X) (hDisj : HasTorunczykDisjointMapsProperty X) :
    ∀ (n : ℕ) {ε : ℝ}, 0 < ε →
      ∀ f : Fin n → HilbertCube → X, (∀ i, Continuous (f i)) →
        ∃ g : Fin n → HilbertCube → X, (∀ i, Continuous (g i)) ∧
          (∀ i z, dist (f i z) (g i z) < ε) ∧
          Pairwise (fun i j ↦ Disjoint (Set.range (g i)) (Set.range (g j)))
  | 0, _, _, _, _ =>
    ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
  | n + 1, ε, hε, f, hf => by
    obtain ⟨g₀, hg₀_cont, hg₀_dist, hg₀_disj⟩ :=
      exists_disjoint_fin_approx_hilbertCube hAR hDisj n (half_pos hε)
        (fun i ↦ f i.castSucc) (fun i ↦ hf i.castSucc)
    have hsep : ∃ δ₀ : ℝ, 0 < δ₀ ∧
        ∀ i j : Fin n, i ≠ j → ∀ a b : HilbertCube, δ₀ ≤ dist (g₀ i a) (g₀ j b) := by
      have hpair : ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2},
          ∃ r : ℝ, 0 < r ∧ ∀ a b : HilbertCube, r ≤ dist (g₀ p.val.1 a) (g₀ p.val.2 b) := by
        rintro ⟨⟨i, j⟩, hij⟩
        have hcont : Continuous (fun q : HilbertCube × HilbertCube ↦
            dist (g₀ i q.1) (g₀ j q.2)) :=
          ((hg₀_cont i).comp continuous_fst).dist ((hg₀_cont j).comp continuous_snd)
        obtain ⟨q₀, -, hq₀⟩ := isCompact_univ.exists_isMinOn
          ⟨(hilbertCubeZero, hilbertCubeZero), Set.mem_univ _⟩ hcont.continuousOn
        exact ⟨dist (g₀ i q₀.1) (g₀ j q₀.2),
          dist_pos.mpr fun heq ↦
            Set.disjoint_left.mp (hg₀_disj hij) (Set.mem_range_self q₀.1) ⟨q₀.2, heq.symm⟩,
          fun a b ↦ hq₀ (Set.mem_univ (a, b))⟩
      choose r hr_pos hr_le using hpair
      by_cases hne : (Finset.univ : Finset {p : Fin n × Fin n // p.1 ≠ p.2}).Nonempty
      · exact ⟨Finset.univ.inf' hne r, (Finset.lt_inf'_iff hne).mpr fun p _ ↦ hr_pos p,
          fun i j hij a b ↦
            (Finset.inf'_le r (Finset.mem_univ ⟨(i, j), hij⟩)).trans (hr_le ⟨(i, j), hij⟩ a b)⟩
      · exact ⟨1, zero_lt_one, fun i j hij _ _ ↦ absurd ⟨⟨(i, j), hij⟩, Finset.mem_univ _⟩ hne⟩
    obtain ⟨δ₀, hδ₀_pos, hδ₀⟩ := hsep
    set η : ℝ := min (ε / 2) (δ₀ / 3)
    have hη_pos : 0 < η := lt_min (half_pos hε) (div_pos hδ₀_pos (by norm_num))
    have hη_eps : η ≤ ε / 2 := min_le_left _ _
    have hη_sep : η ≤ δ₀ / 3 := min_le_right _ _
    let t : Fin n → Set.Icc (0 : ℝ) 1 := fun i ↦
      ⟨(i.val : ℝ) / ((n : ℝ) + 1), by positivity,
        (div_le_one (by positivity)).mpr
          (by have : (i.val : ℝ) < n := Nat.cast_lt.mpr i.isLt; linarith)⟩
    let emb : Fin n × HilbertCube → HilbertCube := fun p k ↦ Nat.casesOn k (t p.1) p.2
    have hemb_cont : Continuous emb := continuous_pi fun k ↦ by
      cases k with
      | zero => exact (continuous_of_discreteTopology (f := t)).comp continuous_fst
      | succ m => exact (continuous_apply m).comp continuous_snd
    have hemb_inj : Function.Injective emb := by
      rintro ⟨i₁, z₁⟩ ⟨i₂, z₂⟩ heq
      have hval : (i₁.val : ℝ) / ((n : ℝ) + 1) = (i₂.val : ℝ) / ((n : ℝ) + 1) :=
        congr_arg Subtype.val (congr_fun heq 0)
      have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
      exact Prod.ext
        (Fin.ext (Nat.cast_injective ((div_left_inj₀ hpos.ne').mp hval)))
        (funext fun m ↦ congr_fun heq (m + 1))
    have hemb_closed : Topology.IsClosedEmbedding emb :=
      Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
        hemb_cont hemb_inj hemb_cont.isClosedMap
    let eRange : (Fin n × HilbertCube) ≃ₜ Set.range emb := hemb_closed.isEmbedding.toHomeomorph
    have hGsub_cont : Continuous (fun y : Set.range emb ↦ g₀ (eRange.symm y).1 (eRange.symm y).2) :=
      (continuous_prod_of_discrete_left (f := fun p : Fin n × HilbertCube ↦ g₀ p.1 p.2).mpr
        hg₀_cont).comp eRange.symm.continuous
    obtain ⟨G, hG⟩ := hAR.exists_extension hemb_closed.isClosed_range
      ⟨fun y : Set.range emb ↦ g₀ (eRange.symm y).1 (eRange.symm y).2, hGsub_cont⟩
    have hG_eq : ∀ i z, G (emb (i, z)) = g₀ i z := fun i z ↦ by
      simpa [eRange] using congr_fun (congr_arg DFunLike.coe hG) (eRange (i, z))
    obtain ⟨G', h', hG'_cont, hh'_cont, hG'_dist, hh'_dist, hdisj'⟩ :=
      ((hasTorunczykDisjointMapsProperty_iff_forall_dist_lt X).mp hDisj) η hη_pos
        G (f (Fin.last n)) G.continuous (hf (Fin.last n))
    let g : Fin (n + 1) → HilbertCube → X := Fin.lastCases h' (fun i z ↦ G' (emb (i, z)))
    refine ⟨g, fun i ↦ ?_, fun i z ↦ ?_, ?_⟩
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [g, Fin.lastCases_last]
        exact hh'_cont
      · simp only [g, Fin.lastCases_castSucc]
        exact hG'_cont.comp (hemb_cont.comp (continuous_const.prodMk continuous_id))
    · refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · simp only [g, Fin.lastCases_last]
        exact (hh'_dist z).trans_le (hη_eps.trans_lt (half_lt_self hε)).le
      · simp only [g, Fin.lastCases_castSucc]
        have h1 : dist (f j.castSucc z) (g₀ j z) < ε / 2 := hg₀_dist j z
        have h2 : dist (g₀ j z) (G' (emb (j, z))) < η := by
          rw [← hG_eq j z]
          exact hG'_dist (emb (j, z))
        have h3 : dist (f j.castSucc z) (G' (emb (j, z))) ≤
            dist (f j.castSucc z) (g₀ j z) + dist (g₀ j z) (G' (emb (j, z))) :=
          dist_triangle _ _ _
        linarith
    · intro i j hij
      refine Fin.lastCases (fun hij' ↦ ?_) (fun i' hij' ↦ ?_) i hij
      · refine Fin.lastCases (fun hEq ↦ absurd rfl hEq) (fun j' _ ↦ ?_) j hij'
        simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
        exact hdisj'.symm.mono_right (by rintro _ ⟨z, rfl⟩; exact ⟨emb (j', z), rfl⟩)
      · refine Fin.lastCases (fun _ ↦ ?_) (fun j' hij'' ↦ ?_) j hij'
        · simp only [g, Fin.lastCases_last, Fin.lastCases_castSucc]
          exact hdisj'.mono_left (by rintro _ ⟨z, rfl⟩; exact ⟨emb (i', z), rfl⟩)
        · simp only [g, Fin.lastCases_castSucc]
          have hne' : i' ≠ j' := fun h ↦ hij'' (congr_arg Fin.castSucc h)
          refine Set.disjoint_left.mpr ?_
          rintro _ ⟨a, rfl⟩ ⟨b, hab⟩
          have h1 : δ₀ ≤ dist (g₀ i' a) (g₀ j' b) := hδ₀ i' j' hne' a b
          have h2 : dist (g₀ i' a) (g₀ j' b) < η + η := by
            calc dist (g₀ i' a) (g₀ j' b)
                = dist (G (emb (i', a))) (G (emb (j', b))) := by rw [hG_eq, hG_eq]
              _ ≤ dist (G (emb (i', a))) (G' (emb (i', a))) +
                    dist (G' (emb (i', a))) (G (emb (j', b))) := dist_triangle _ _ _
              _ = dist (G (emb (i', a))) (G' (emb (i', a))) +
                    dist (G (emb (j', b))) (G' (emb (j', b))) := by
                  dsimp only at hab
                  rw [← hab, dist_comm (G' (emb (j', b)))]
              _ < η + η := add_lt_add (hG'_dist (emb (i', a))) (hG'_dist (emb (j', b)))
          linarith

/-- **Compact metric AR bridge to closed-discrete cells**: every compact metric space
`X ∈ AR(𝓜)` satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty` satisfies
`PaperLib.TopologicalSpace.HasTorunczykClosedDiscreteCellsProperty`. -/
theorem hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps {X : Type*}
    [MetricSpace X] [CompactSpace X] (hAR : IsAbsoluteRetractForMetrizable X)
    (hDisj : HasTorunczykDisjointMapsProperty X) :
    HasTorunczykClosedDiscreteCellsProperty X := by
  intro ι hEmb 𝒰 h𝒰_open h𝒰_cov f hf
  have : Finite ι := finite_of_hasClosedDiscreteEmbedding_of_compactSpace hEmb
  obtain ⟨n, ⟨eι⟩⟩ := Finite.exists_equiv_fin ι
  obtain ⟨δ, hδ_pos, hδ⟩ := lebesgue_number_lemma_of_metric (c := fun U : 𝒰 ↦ (U : Set X))
    isCompact_univ (fun U ↦ h𝒰_open U.val U.property) fun x _ ↦ by
      have hx : x ∈ ⋃₀ 𝒰 := h𝒰_cov.symm ▸ Set.mem_univ x
      obtain ⟨U, hU, hxU⟩ := Set.mem_sUnion.mp hx
      exact Set.mem_iUnion.mpr ⟨⟨U, hU⟩, hxU⟩
  obtain ⟨g₀, hg₀_cont, hg₀_dist, hg₀_disj⟩ :=
    exists_disjoint_fin_approx_hilbertCube hAR hDisj n hδ_pos
      (fun k ↦ f (eι.symm k)) (fun k ↦ hf (eι.symm k))
  let g : ι → HilbertCube → X := fun i ↦ g₀ (eι i)
  refine ⟨g, fun i ↦ hg₀_cont (eι i), fun i z ↦ ?_, ?_⟩
  · obtain ⟨⟨U, hU⟩, hball⟩ := hδ (f i z) (Set.mem_univ _)
    refine ⟨U, hU, hball (Metric.mem_ball_self hδ_pos), hball ?_⟩
    have hd : dist (f i z) (g i z) < δ := by simpa [g] using hg₀_dist (eι i) z
    simpa [Metric.mem_ball, dist_comm] using hd
  · refine isDiscreteFamily_of_locallyFinite_pairwise_disjoint_isClosed
      (fun _ ↦ ⟨Set.univ, Filter.univ_mem, Set.toFinite _⟩)
      (fun i j hij ↦ hg₀_disj (fun h ↦ hij (eι.injective h)))
      (fun i ↦ by simpa [Set.image_univ] using (isCompact_univ.image (hg₀_cont (eι i))).isClosed)

private theorem exists_strictMono_mem_of_infinite {A : Set ℕ} (hA : A.Infinite) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ m, φ m ∈ A := by
  let φ : ℕ → ℕ := Nat.rec (Classical.choose hA.nonempty) fun _ prev ↦
    Classical.choose (hA.exists_gt prev)
  have hmem : ∀ m, φ m ∈ A := fun m ↦ by
    cases m with
    | zero => exact Classical.choose_spec hA.nonempty
    | succ r => exact (Classical.choose_spec (hA.exists_gt (φ r))).1
  have hlt : ∀ r, φ r < φ (r + 1) := fun r ↦
    (Classical.choose_spec (hA.exists_gt (φ r))).2
  exact ⟨φ, strictMono_nat_of_lt_succ hlt, hmem⟩

private theorem exists_closedEmbedding_nat_of_metrizable_not_compact {X : Type*}
    [TopologicalSpace X] [MetrizableSpace X] (hnc : ¬ CompactSpace X) :
    HasClosedDiscreteEmbedding ℕ X := by
  let _ : MetricSpace X := TopologicalSpace.metrizableSpaceMetric X
  have hnot_seq : ¬ IsSeqCompact (Set.univ : Set X) := fun hsc ↦
    hnc ⟨isCompact_iff_isSeqCompact.mpr hsc⟩
  have hu_ex : ∃ u : ℕ → X,
      ∀ x : X, ∀ φ : ℕ → ℕ, StrictMono φ → ¬ Tendsto (u ∘ φ) atTop (nhds x) := by
    by_contra hall
    push Not at hall
    exact hnot_seq fun u _ ↦ by
      obtain ⟨x, φ, hφ, hlim⟩ := hall u
      exact ⟨x, Set.mem_univ x, φ, hφ, hlim⟩
  obtain ⟨u, hu⟩ := hu_ex
  have hfiber_fin : ∀ x : X, {k : ℕ | u k = x}.Finite := fun x ↦ by
    by_contra hinf
    obtain ⟨φ, hφ_mono, hφ_mem⟩ := exists_strictMono_mem_of_infinite hinf
    refine hu x φ hφ_mono ?_
    have hconst : u ∘ φ = fun _ ↦ x := funext hφ_mem
    rw [hconst]
    exact tendsto_const_nhds
  have hnext : ∀ (F : Set X), F.Finite → ∀ M : ℕ, ∃ k : ℕ, M ≤ k ∧ u k ∉ F := fun F hF M ↦ by
    have hpre_fin : {k : ℕ | u k ∈ F}.Finite := by
      have heq : {k : ℕ | u k ∈ F} = ⋃ x ∈ F, {k : ℕ | u k = x} := by ext k; simp
      rw [heq]
      exact hF.biUnion fun x _ ↦ hfiber_fin x
    obtain ⟨k, hkM, hkF⟩ := ((Set.Ici_infinite M).sdiff hpre_fin).nonempty
    exact ⟨k, hkM, hkF⟩
  let seq : ∀ n : ℕ, {a : Fin n → ℕ // StrictMono a ∧ Function.Injective (u ∘ a)} :=
    Nat.rec ⟨Fin.elim0, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩ fun n ih ↦ by
      have hex := hnext (Set.range (u ∘ ih.val)) (Set.finite_range _) (Finset.univ.sup ih.val + 1)
      let k : ℕ := Classical.choose hex
      have hkM : Finset.univ.sup ih.val + 1 ≤ k := (Classical.choose_spec hex).1
      have hkF : u k ∉ Set.range (u ∘ ih.val) := (Classical.choose_spec hex).2
      have hlt_k : ∀ i : Fin n, ih.val i < k := fun i ↦
        lt_of_le_of_lt (Finset.le_sup (f := ih.val) (Finset.mem_univ i)) (Nat.lt_of_succ_le hkM)
      refine ⟨Fin.snoc ih.val k, ?_, ?_⟩
      · intro i j hij
        refine Fin.lastCases (fun hij' ↦ absurd hij' (not_lt.mpr (Fin.le_last j)))
          (fun i' hij' ↦ Fin.lastCases
            (fun _ ↦ by simpa only [Fin.snoc_castSucc, Fin.snoc_last] using hlt_k i')
            (fun j' hij'' ↦ by
              simpa only [Fin.snoc_castSucc] using ih.property.1
                  (Fin.castSucc_lt_castSucc_iff.mp hij''))
            j hij') i hij
      · intro i j hij
        refine Fin.lastCases
          (fun hij' ↦ Fin.lastCases (fun _ ↦ rfl) (fun j' hij'' ↦ by
            have : u k = u (ih.val j') := by
              simpa only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc] using hij''
            exact absurd ⟨j', this.symm⟩ hkF) j hij')
          (fun i' hij' ↦ Fin.lastCases (fun hij'' ↦ by
            have : u (ih.val i') = u k := by
              simpa only [Function.comp_apply, Fin.snoc_last, Fin.snoc_castSucc] using hij''
            exact absurd ⟨i', this⟩ hkF) (fun j' hij'' ↦ by
              have hEq : u (ih.val i') = u (ih.val j') := by
                simpa only [Function.comp_apply, Fin.snoc_castSucc] using hij''
              exact congr_arg Fin.castSucc (ih.property.2 hEq)) j hij') i hij
  have hseq_ext : ∀ (n : ℕ) (i : Fin n), (seq (n + 1)).val i.castSucc = (seq n).val i :=
      fun n i ↦ by
    dsimp only [seq]
    exact Fin.snoc_castSucc _ _ i
  have hseq_agree : ∀ (m n : ℕ) (h : m ≤ n),
      (seq (n + 1)).val ⟨m, Nat.lt_succ_of_le h⟩ = (seq (m + 1)).val (Fin.last m) := by
    intro m n h
    refine Nat.le_induction rfl (fun k hk ih ↦ ?_) n h
    have h1 : (⟨m, Nat.lt_succ_of_le (Nat.le_succ_of_le hk)⟩ : Fin (k + 1 + 1)) =
        Fin.castSucc (⟨m, Nat.lt_succ_of_le hk⟩ : Fin (k + 1)) := rfl
    rw [h1, hseq_ext (k + 1), ih]
  let β : ℕ → ℕ := fun m ↦ (seq (m + 1)).val (Fin.last m)
  have hβ_mono : StrictMono β := fun m n hmn ↦ by
    rw [show β m =
        (seq (n + 1)).val ⟨m, Nat.lt_succ_of_le hmn.le⟩ from (hseq_agree m n hmn.le).symm]
    exact (seq (n + 1)).property.1
      (show (⟨m, Nat.lt_succ_of_le hmn.le⟩ : Fin (n + 1)) < Fin.last n from hmn)
  let e₀ : ℕ → X := u ∘ β
  have he₀_lt_ne : ∀ m n : ℕ, m < n → e₀ m ≠ e₀ n := fun m n hmn heq ↦ by
    have hm_eq : (seq (n + 1)).val ⟨m, Nat.lt_succ_of_le hmn.le⟩ = β m := hseq_agree m n hmn.le
    have hcomp : (u ∘ (seq (n + 1)).val) ⟨m, Nat.lt_succ_of_le hmn.le⟩ =
        (u ∘ (seq (n + 1)).val) (Fin.last n) := by
      simpa only [Function.comp_apply, e₀, β, hm_eq] using heq
    exact (Nat.ne_of_lt hmn) (congr_arg Fin.val ((seq (n + 1)).property.2 hcomp))
  have he₀_inj : Function.Injective e₀ := fun m n heq ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hmn | hnm
    · exact he₀_lt_ne m n hmn heq
    · exact he₀_lt_ne n m hnm heq.symm
  let _ : TopologicalSpace ℕ := ⊥
  have : DiscreteTopology ℕ := ⟨rfl⟩
  refine ⟨e₀, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology he₀_inj fun S _ ↦ ?_⟩
  rw [← isSeqClosed_iff_isClosed]
  intro y x hy hlim
  choose m hmS hmy using hy
  by_cases hbdd : ∃ B : ℕ, ∀ k : ℕ, m k ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    obtain ⟨n₀, hn₀_inf⟩ := Finite.exists_infinite_fiber (fun k ↦ (⟨m k, hB k⟩ : Set.Iic B))
    have hset_inf : {k : ℕ | m k = n₀.val}.Infinite := by
      simpa [Set.preimage, Subtype.ext_iff] using Set.infinite_coe_iff.mp hn₀_inf
    obtain ⟨k₀, hk₀⟩ := hset_inf.nonempty
    obtain ⟨ψ, hψ_mono, hψ_mem⟩ := exists_strictMono_mem_of_infinite hset_inf
    have hconst : y ∘ ψ = fun _ ↦ e₀ n₀.val := funext fun r ↦ by
      have hr : m (ψ r) = n₀.val := hψ_mem r
      simp only [Function.comp_apply, ← hmy (ψ r), hr]
    have hx_eq : x = e₀ n₀.val := tendsto_nhds_unique (hlim.comp hψ_mono.tendsto_atTop)
      (by rw [hconst]; exact tendsto_const_nhds)
    exact ⟨n₀.val, hk₀ ▸ hmS k₀, hx_eq.symm⟩
  · push Not at hbdd
    have hstep : ∀ K B : ℕ, ∃ k : ℕ, K < k ∧ B < m k := fun K B ↦ by
      let B' : ℕ := max B ((Finset.range (K + 1)).sup m)
      obtain ⟨k, hk⟩ := hbdd B'
      refine ⟨k, ?_, (le_max_left _ _).trans_lt hk⟩
      by_contra hle
      exact (not_lt_of_ge ((Finset.le_sup (f := m) (Finset.mem_range.mpr (by omega))).trans
        (le_max_right _ _))) hk
    let ψ : ℕ → ℕ := Nat.rec 0 fun _ prev ↦ Classical.choose (hstep prev (m prev))
    have hψ_step : ∀ r : ℕ, ψ r < ψ (r + 1) ∧ m (ψ r) < m (ψ (r + 1)) := fun r ↦
      Classical.choose_spec (hstep (ψ r) (m (ψ r)))
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun r ↦ (hψ_step r).1
    have hmψ_mono : StrictMono (m ∘ ψ) := strictMono_nat_of_lt_succ fun r ↦ (hψ_step r).2
    have hcomp_eq : u ∘ (β ∘ m ∘ ψ) = y ∘ ψ := funext fun r ↦ by
      simpa only [Function.comp_apply, e₀] using hmy (ψ r)
    exact absurd (by rw [hcomp_eq]; exact hlim.comp hψ_mono.tendsto_atTop)
      (hu x (β ∘ m ∘ ψ) (hβ_mono.comp hmψ_mono))

private theorem hasClosedDiscreteEmbedding_iff_countable_of_metrizable_secondCountable_not_compact
    {ι : Type*} {X : Type*} [TopologicalSpace X] [MetrizableSpace X] [SecondCountableTopology X]
    (hnc : ¬ CompactSpace X) : HasClosedDiscreteEmbedding ι X ↔ Countable ι := by
  refine ⟨countable_of_hasClosedDiscreteEmbedding_of_secondCountable, fun _ ↦ ?_⟩
  obtain ⟨e₀, he₀⟩ := exists_closedEmbedding_nat_of_metrizable_not_compact hnc
  obtain ⟨j, hj⟩ := exists_injective_nat ι
  let _ : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let _ : TopologicalSpace ℕ := ⊥
  have : DiscreteTopology ℕ := ⟨rfl⟩
  refine ⟨e₀ ∘ j, Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap
    continuous_of_discreteTopology (he₀.injective.comp hj) fun s _ ↦ ?_⟩
  rw [Set.image_comp]
  exact he₀.isClosedMap (j '' s) (isClosed_discrete _)

/-- **Non-compact Polish closed-discrete spectrum**: an index type `ι` admits a closed discrete
embedding into a non-compact Polish space `X` if and only if `ι` is countable. -/
theorem hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact {ι : Type*} {X : Type*}
    [TopologicalSpace X] [PolishSpace X] (hnc : ¬ CompactSpace X) :
    HasClosedDiscreteEmbedding ι X ↔ Countable ι :=
  hasClosedDiscreteEmbedding_iff_countable_of_metrizable_secondCountable_not_compact hnc

private theorem hasTorunczykClosedDiscreteCellsProperty_of_secondCountable_discreteCells
    {X : Type*} [TopologicalSpace X] [SecondCountableTopology X]
    (hDisc : HasTorunczykDiscreteCellsProperty X) :
    HasTorunczykClosedDiscreteCellsProperty X := by
  intro ι hEmb 𝒰 h𝒰_open h𝒰_cov f hf
  have : Countable ι := countable_of_hasClosedDiscreteEmbedding_of_secondCountable hEmb
  by_cases hempty : IsEmpty ι
  · exact ⟨IsEmpty.elim hempty, fun i ↦ IsEmpty.elim hempty i, fun i ↦ IsEmpty.elim hempty i,
      fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x, fun i _ ↦ IsEmpty.elim hempty i⟩⟩
  · have : Nonempty ι := not_isEmpty_iff.mp hempty
    obtain ⟨j, hj⟩ := exists_injective_nat ι
    let F : ℕ → HilbertCube → X := fun n ↦ f (Function.invFun j n)
    obtain ⟨G, hG_cont, hG_close, hG_disc⟩ :=
      hDisc 𝒰 h𝒰_open h𝒰_cov F fun n ↦ hf (Function.invFun j n)
    let g : ι → HilbertCube → X := fun i ↦ G (j i)
    refine ⟨g, fun i ↦ hG_cont (j i), fun i z ↦ ?_, fun x ↦ ?_⟩
    · have hinv : F (j i) = f i := by simp [F, Function.leftInverse_invFun hj i]
      simpa only [g, hinv] using hG_close (j i) z
    · obtain ⟨V, hV, hxV, hsub⟩ := hG_disc x
      exact ⟨V, hV, hxV, fun i₁ hi₁ i₂ hi₂ ↦ hj (hsub hi₁ hi₂)⟩

/-- **Polish discrete-cells bridge to closed-discrete cells**: every Polish space satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` satisfies
`PaperLib.TopologicalSpace.HasTorunczykClosedDiscreteCellsProperty`. -/
theorem hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells {X : Type*}
    [TopologicalSpace X] [PolishSpace X] (hDisc : HasTorunczykDiscreteCellsProperty X) :
    HasTorunczykClosedDiscreteCellsProperty X :=
  hasTorunczykClosedDiscreteCellsProperty_of_secondCountable_discreteCells hDisc

/-- **Toruńczyk's unified characterization of Polish model absolute retracts** (H. Toruńczyk,
1980, "On CE-images of the Hilbert cube and characterization of $Q$-manifolds", *Fundamenta
Mathematicae* **106**, no. 1, 31–40, Theorem 1, DOI: `10.4064/fm-106-1-31-40`; H. Toruńczyk,
1981, "Characterizing Hilbert space topology", *Fundamenta Mathematicae* **111**, no. 3,
247–262, Theorem 3.1, DOI: `10.4064/fm-111-3-247-262`; K. Sakai, 2020, *Topology of
Infinite-Dimensional Manifolds*, Springer Monographs in Mathematics,
DOI: `10.1007/978-981-15-7575-4`): any two Polish spaces $X$ (`Type u`) and $Y$ (`Type v`)
belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable` that admit closed discrete
embeddings of the same index types `ι : Type` and both satisfy
`PaperLib.TopologicalSpace.HasTorunczykClosedDiscreteCellsProperty` are homeomorphic.

Every Polish $X \in \mathrm{AR}(\mathcal{M})$ is nonempty and falls into one of three regimes
determined solely by its closed-discrete embedding spectrum: singletons (ruled by `Bool`),
nontrivial compact spaces (where `HasDiscreteCellsFor X Bool` gives Toruńczyk's disjoint-maps
property and hence $X \simeq_t Q \simeq_t Y$ by Toruńczyk 1980), and non-compact spaces (where
`HasDiscreteCellsFor X ℕ` is Toruńczyk's discrete-cells property and hence
$X \simeq_t \ell_2 \simeq_t Y$ by Toruńczyk 1981). -/
megatheorem torunczyk_polish_ar_homeomorph
    (X : Type u) (Y : Type v) [TopologicalSpace X] [TopologicalSpace Y]
    [PolishSpace X] [PolishSpace Y]
    (hARX : IsAbsoluteRetractForMetrizable X)
    (hARY : IsAbsoluteRetractForMetrizable Y)
    (hDisc : ∀ (ι : Type), HasClosedDiscreteEmbedding ι X ↔ HasClosedDiscreteEmbedding ι Y)
    (hCellsX : HasTorunczykClosedDiscreteCellsProperty X)
    (hCellsY : HasTorunczykClosedDiscreteCellsProperty Y) :
    Nonempty (X ≃ₜ Y)

/-- Base-case witnesses (proved under standard Lean axioms) for
`PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph` covering all three closed-discrete-
spectrum regimes: singleton (`PUnit.{1}`), compact infinite (`Q × [0, 1] ≃ₜ Q`), and non-compact
(`ℓ₂ × ℝ ≃ₜ ℓ₂`). -/
private theorem torunczyk_polish_ar_base_witnesses :
    (PolishSpace PUnit.{1} ∧ IsAbsoluteRetractForMetrizable PUnit.{1} ∧
        HasTorunczykClosedDiscreteCellsProperty PUnit.{1} ∧
        Nonempty (PUnit.{1} ≃ₜ PUnit.{1})) ∧
      (HasTorunczykClosedDiscreteCellsProperty (HilbertCube × Set.Icc (0 : ℝ) 1) ∧
        HasTorunczykClosedDiscreteCellsProperty HilbertCube ∧
        (∀ ι : Type, HasClosedDiscreteEmbedding ι (HilbertCube × Set.Icc (0 : ℝ) 1) ↔
          HasClosedDiscreteEmbedding ι HilbertCube) ∧
        Nonempty ((HilbertCube × Set.Icc (0 : ℝ) 1) ≃ₜ HilbertCube)) ∧
      (HasTorunczykClosedDiscreteCellsProperty (ell2Space × ℝ) ∧
        HasTorunczykClosedDiscreteCellsProperty ell2Space ∧
        (∀ ι : Type, HasClosedDiscreteEmbedding ι (ell2Space × ℝ) ↔
          HasClosedDiscreteEmbedding ι ell2Space) ∧
        Nonempty ((ell2Space × ℝ) ≃ₜ ell2Space)) := by
  have hARUnit : IsAbsoluteRetractForMetrizable PUnit.{1} :=
    isAbsoluteRetractForMetrizable_hilbertCube.of_retract
      ⟨ContinuousMap.const PUnit.{1} hilbertCubeZero,
        ContinuousMap.const HilbertCube PUnit.unit, ContinuousMap.ext fun _ ↦ rfl⟩
  have hCellsUnit : HasTorunczykClosedDiscreteCellsProperty PUnit.{1} := by
    intro ι ⟨e, he⟩ 𝒰 _ h𝒰_cov f hf
    let _ : TopologicalSpace ι := ⊥
    refine ⟨f, hf, fun i z ↦ ?_, fun x ↦ ⟨Set.univ, isOpen_univ, Set.mem_univ x,
      fun _ _ _ _ ↦ he.injective (Subsingleton.elim _ _)⟩⟩
    obtain ⟨U, hU, hmem⟩ := Set.mem_sUnion.mp (h𝒰_cov.symm ▸ Set.mem_univ (f i z))
    exact ⟨U, hU, hmem, hmem⟩
  let _ : MetricSpace HilbertCube := PiCountable.metricSpace
  have : Nontrivial HilbertCube := nontrivial_hilbertCube
  have : Infinite HilbertCube := infinite_of_connected_t1_nontrivial
  have : Infinite (HilbertCube × Set.Icc (0 : ℝ) 1) := inferInstance
  have hARProd : IsAbsoluteRetractForMetrizable (HilbertCube × Set.Icc (0 : ℝ) 1) :=
    isAbsoluteRetractForMetrizable_hilbertCube.prod isAbsoluteRetractForMetrizable_unitInterval
  have hncE : ¬ CompactSpace ell2Space := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_ell2Space
  have hncER : ¬ CompactSpace (ell2Space × ℝ) := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_ell2Space_prod_real
  exact ⟨⟨inferInstance, hARUnit, hCellsUnit, ⟨Homeomorph.refl PUnit.{1}⟩⟩,
    ⟨hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps hARProd
        hasTorunczykDisjointMapsProperty_hilbertCube.prod_left,
      hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps
        isAbsoluteRetractForMetrizable_hilbertCube hasTorunczykDisjointMapsProperty_hilbertCube,
      fun _ ↦ hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite.trans
        hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite.symm,
      ⟨hilbertCubeProdUnitIntervalHomeomorph⟩⟩,
    ⟨hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells
        hasTorunczykDiscreteCellsProperty_ell2Space_prod_real,
      hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells
        hasTorunczykDiscreteCellsProperty_ell2Space,
      fun _ ↦ (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncER).trans
        (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).symm,
      ⟨ell2SpaceProdRealHomeomorph⟩⟩⟩

/-- Hypothesis sharpness (proved under standard Lean axioms) for
`PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph`: dropping `PolishSpace`
(`(ℓ₂^f, ℓ₂)`), dropping `IsAbsoluteRetractForMetrizable` (`(ℓ₂ × Bool, ℓ₂)`), dropping matching
closed-discrete spectra (`(Q, ℓ₂)`), and dropping `HasTorunczykClosedDiscreteCellsProperty`
(`(ℝ, ℓ₂)`). -/
private theorem torunczyk_polish_ar_sharpness :
    (¬ PolishSpace ↥(TauCeti.finiteSupportL2 ℝ) ∧
        IsAbsoluteRetractForMetrizable ↥(TauCeti.finiteSupportL2 ℝ) ∧
        (∀ ι : Type, HasClosedDiscreteEmbedding ι ↥(TauCeti.finiteSupportL2 ℝ) ↔
          HasClosedDiscreteEmbedding ι ell2Space) ∧
        HasTorunczykClosedDiscreteCellsProperty ↥(TauCeti.finiteSupportL2 ℝ) ∧
        ¬ Nonempty (↥(TauCeti.finiteSupportL2 ℝ) ≃ₜ ell2Space)) ∧
      (PolishSpace (ell2Space × Bool) ∧
        ¬ IsAbsoluteRetractForMetrizable (ell2Space × Bool) ∧
        (∀ ι : Type, HasClosedDiscreteEmbedding ι (ell2Space × Bool) ↔
          HasClosedDiscreteEmbedding ι ell2Space) ∧
        HasTorunczykClosedDiscreteCellsProperty (ell2Space × Bool) ∧
        ¬ Nonempty ((ell2Space × Bool) ≃ₜ ell2Space)) ∧
      (HasTorunczykClosedDiscreteCellsProperty HilbertCube ∧
        ¬ HasClosedDiscreteEmbedding ℕ HilbertCube ∧ HasClosedDiscreteEmbedding ℕ ell2Space ∧
        ¬ Nonempty (HilbertCube ≃ₜ ell2Space)) ∧
      (IsAbsoluteRetractForMetrizable ℝ ∧
        (∀ ι : Type, HasClosedDiscreteEmbedding ι ℝ ↔ HasClosedDiscreteEmbedding ι ell2Space) ∧
        ¬ HasTorunczykClosedDiscreteCellsProperty ℝ ∧ ¬ Nonempty (ℝ ≃ₜ ell2Space)) := by
  let _ : MetricSpace HilbertCube := PiCountable.metricSpace
  have hncE : ¬ CompactSpace ell2Space := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_ell2Space
  have hncF : ¬ CompactSpace ↥(TauCeti.finiteSupportL2 ℝ) := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_finiteSupportL2
  have hnotPolF : ¬ PolishSpace ↥(TauCeti.finiteSupportL2 ℝ) := fun _ ↦
    not_isCompletelyMetrizableSpace_finiteSupportL2 inferInstance
  have hnotAR : ¬ IsAbsoluteRetractForMetrizable (ell2Space × Bool) := fun hAR ↦
    not_isAbsoluteRetractForMetrizable_bool (hAR.of_retract (isRetract_iff.mpr
      ⟨(ContinuousMap.const Bool (0 : ell2Space)).prodMk (ContinuousMap.id Bool),
        ContinuousMap.snd, rfl⟩))
  have hDiscEB : HasTorunczykDiscreteCellsProperty (ell2Space × Bool) :=
    hasTorunczykDiscreteCellsProperty_ell2Space.prod_left_of_compactSpace
  have hncEB : ¬ CompactSpace (ell2Space × Bool) := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace hDiscEB
  have hncR : ¬ CompactSpace ℝ := not_compactSpace_iff.mpr inferInstance
  have hNatR : HasClosedDiscreteEmbedding ℕ ℝ :=
    (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncR).mpr inferInstance
  exact ⟨⟨hnotPolF, isAbsoluteRetractForMetrizable_of_normedSpace ↥(TauCeti.finiteSupportL2 ℝ),
      fun _ ↦
        (hasClosedDiscreteEmbedding_iff_countable_of_metrizable_secondCountable_not_compact
          hncF).trans
        (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).symm,
      hasTorunczykClosedDiscreteCellsProperty_of_secondCountable_discreteCells
        hasTorunczykDiscreteCellsProperty_finiteSupportL2,
      fun ⟨e⟩ ↦ hnotPolF e.isClosedEmbedding.polishSpace⟩,
    ⟨inferInstance, hnotAR,
      fun _ ↦ (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncEB).trans
        (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).symm,
      hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells hDiscEB,
      fun ⟨e⟩ ↦ hnotAR (isAbsoluteRetractForMetrizable_ell2Space.of_homeomorph e.symm)⟩,
    ⟨hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps
        isAbsoluteRetractForMetrizable_hilbertCube hasTorunczykDisjointMapsProperty_hilbertCube,
      fun h ↦ Infinite.not_finite (finite_of_hasClosedDiscreteEmbedding_of_compactSpace h),
      (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).mpr inferInstance,
      fun ⟨e⟩ ↦ hncE e.compactSpace⟩,
    ⟨isAbsoluteRetractForMetrizable_of_normedSpace ℝ,
      fun _ ↦ (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncR).trans
        (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).symm,
      fun hCells ↦ not_hasTorunczykDiscreteCellsProperty_real (hCells ℕ hNatR),
      not_nonempty_real_homeomorph_ell2Space⟩⟩

end UnifiedPolishARCharacterization

/-! ### 1. Toruńczyk's Characterization of the Hilbert Cube (Toruńczyk, 1980) -/

section HilbertCubeCharacterization

/-- Every topological space in an arbitrary universe homeomorphic to
`TopologicalSpace.HilbertCube` is compact. -/
theorem compactSpace_of_nonempty_homeomorph_hilbertCube {X : Type u} [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ HilbertCube)) : CompactSpace X :=
  let ⟨e⟩ := h
  e.symm.compactSpace

/-- Every topological space in an arbitrary universe `u` homeomorphic to
`TopologicalSpace.HilbertCube` satisfies `TietzeExtension.{w, u}` for every universe `w`. -/
theorem tietzeExtension_of_nonempty_homeomorph_hilbertCube {X : Type u} [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ HilbertCube)) : TietzeExtension.{w, u} X := by
  obtain ⟨e⟩ := h
  have : TietzeExtension.{w, 0} HilbertCube := tietzeExtension_hilbertCube
  exact TietzeExtension.of_homeo e

/-- Every topological space in an arbitrary universe homeomorphic to
`TopologicalSpace.HilbertCube` is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube {X : Type u}
    [TopologicalSpace X] (h : Nonempty (X ≃ₜ HilbertCube)) :
    IsAbsoluteRetractForMetrizable X :=
  let ⟨e⟩ := h
  isAbsoluteRetractForMetrizable_hilbertCube.of_homeomorph e.symm

/-- Every metric space in an arbitrary universe `u` homeomorphic to
`TopologicalSpace.HilbertCube` is compact, satisfies `TietzeExtension.{w, u}` for every universe
`w`, belongs to `TopologicalSpace.IsAbsoluteRetractForMetrizable`, and satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
theorem compact_and_ar_and_disjointMaps_of_nonempty_homeomorph_hilbertCube {X : Type u}
    [MetricSpace X] (h : Nonempty (X ≃ₜ HilbertCube)) :
    CompactSpace X ∧ TietzeExtension.{w, u} X ∧ IsAbsoluteRetractForMetrizable X ∧
      HasTorunczykDisjointMapsProperty X :=
  ⟨compactSpace_of_nonempty_homeomorph_hilbertCube h,
   tietzeExtension_of_nonempty_homeomorph_hilbertCube h,
   isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube h,
   hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube h⟩

/-- **Toruńczyk's characterization of the Hilbert cube** (H. Toruńczyk, 1980, "On CE-images of
the Hilbert cube and characterization of $Q$-manifolds", *Fundamenta Mathematicae* **106**, no. 1,
31–40, Theorem 1 specialized to compact absolute retracts; DOI: `10.4064/fm-106-1-31-40`): every
compact metric space $X$ (`Type u`) belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable`
and satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty` is homeomorphic to the Hilbert
cube `TopologicalSpace.HilbertCube` ($Q = [0, 1]^{\mathbb{N}}$).

Proved as a corollary of `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph` via
`PaperLib.TopologicalSpace.hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite` and
`PaperLib.TopologicalSpace.hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps`. -/
@[megatheorem_corollary]
theorem torunczyk_hilbertCube_characterization
    (X : Type u) [MetricSpace X] [CompactSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X)
    (hDisj : HasTorunczykDisjointMapsProperty X) :
    Nonempty (X ≃ₜ HilbertCube) := by
  let _ : MetricSpace HilbertCube := PiCountable.metricSpace
  obtain ⟨x₀⟩ := hAR.nonempty
  have : Nontrivial X := by
    obtain ⟨g₁, g₂, -, -, -, -, hdisj⟩ :=
      ((hasTorunczykDisjointMapsProperty_iff_forall_dist_lt X).mp hDisj) 1 zero_lt_one
        (fun _ ↦ x₀) (fun _ ↦ x₀) continuous_const continuous_const
    exact ⟨⟨g₁ hilbertCubeZero, g₂ hilbertCubeZero, fun heq ↦
      Set.disjoint_left.mp hdisj (Set.mem_range_self hilbertCubeZero)
        ⟨hilbertCubeZero, heq.symm⟩⟩⟩
  have : ConnectedSpace X :=
    ((isAbsoluteRetractForMetrizable_iff_isRetract_hilbertCube X).mp hAR).connectedSpace
  have : Infinite X := infinite_of_connected_t1_nontrivial
  have : Nontrivial HilbertCube := nontrivial_hilbertCube
  have : Infinite HilbertCube := infinite_of_connected_t1_nontrivial
  have hspec : ∀ (ι : Type),
      HasClosedDiscreteEmbedding ι X ↔ HasClosedDiscreteEmbedding ι HilbertCube := fun _ ↦
    hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite.trans
      hasClosedDiscreteEmbedding_iff_finite_of_compact_infinite.symm
  exact torunczyk_polish_ar_homeomorph X HilbertCube hAR
    isAbsoluteRetractForMetrizable_hilbertCube hspec
    (hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps hAR hDisj)
    (hasTorunczykClosedDiscreteCellsProperty_of_compact_ar_disjointMaps
      isAbsoluteRetractForMetrizable_hilbertCube hasTorunczykDisjointMapsProperty_hilbertCube)

/-- Joint nontrivial positive base-case witness for
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`:
`TopologicalSpace.HilbertCube` equipped with `PiCountable.metricSpace` is a nontrivial compact
metric absolute retract satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty` and
homeomorphic to itself. -/
theorem exists_nontrivial_torunczyk_hypotheses :
    ∃ (X : Type) (mX : MetricSpace X),
      Nontrivial X ∧
        @CompactSpace X mX.toUniformSpace.toTopologicalSpace ∧
        @IsAbsoluteRetractForMetrizable X mX.toUniformSpace.toTopologicalSpace ∧
        @HasTorunczykDisjointMapsProperty X mX.toPseudoMetricSpace ∧
        Nonempty (@Homeomorph X HilbertCube mX.toUniformSpace.toTopologicalSpace inferInstance) :=
  ⟨HilbertCube, PiCountable.metricSpace, nontrivial_hilbertCube, inferInstance,
    isAbsoluteRetractForMetrizable_hilbertCube, hasTorunczykDisjointMapsProperty_hilbertCube,
    ⟨Homeomorph.refl HilbertCube⟩⟩

/-- Second base-case witness (proved under standard Lean axioms) for
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`:
`HilbertCube × Set.Icc (0 : ℝ) 1` (with the scoped `PiCountable.pseudoMetricSpace` instance on
`HilbertCube`) is a nontrivial compact absolute retract satisfying
`TopologicalSpace.HasTorunczykDisjointMapsProperty` and unconditionally homeomorphic to
`TopologicalSpace.HilbertCube` via `TopologicalSpace.hilbertCubeProdUnitIntervalHomeomorph`. -/
private theorem hilbertCube_prod_unitInterval_torunczyk_witness :
    Nontrivial (HilbertCube × Set.Icc (0 : ℝ) 1) ∧
      CompactSpace (HilbertCube × Set.Icc (0 : ℝ) 1) ∧
      IsAbsoluteRetractForMetrizable (HilbertCube × Set.Icc (0 : ℝ) 1) ∧
      HasTorunczykDisjointMapsProperty (HilbertCube × Set.Icc (0 : ℝ) 1) ∧
      Nonempty ((HilbertCube × Set.Icc (0 : ℝ) 1) ≃ₜ HilbertCube) := by
  have : Nontrivial HilbertCube := nontrivial_hilbertCube
  exact ⟨inferInstance, inferInstance,
    isAbsoluteRetractForMetrizable_hilbertCube.prod isAbsoluteRetractForMetrizable_unitInterval,
    hasTorunczykDisjointMapsProperty_hilbertCube.prod_left,
    ⟨hilbertCubeProdUnitIntervalHomeomorph⟩⟩

/-- Sharpness of the absolute-retract hypothesis in
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: equipping `Bool` with
`TopologicalSpace.metrizableSpaceMetric` (and `HilbertCube` with the scoped
`PiCountable.pseudoMetricSpace` instance), the two-sheeted product `HilbertCube × Bool` is compact,
fails `TopologicalSpace.IsAbsoluteRetractForMetrizable`, satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, and is not homeomorphic to
`TopologicalSpace.HilbertCube`. -/
theorem not_nonempty_hilbertCube_prod_bool_homeomorph_hilbertCube :
    let : MetricSpace Bool := metrizableSpaceMetric Bool
    CompactSpace (HilbertCube × Bool) ∧
      ¬ IsAbsoluteRetractForMetrizable (HilbertCube × Bool) ∧
      HasTorunczykDisjointMapsProperty (HilbertCube × Bool) ∧
      ¬ Nonempty ((HilbertCube × Bool) ≃ₜ HilbertCube) := by
  intro
  have hnotAR : ¬ IsAbsoluteRetractForMetrizable (HilbertCube × Bool) := by
    intro hAR
    have hret : IsRetract Bool (HilbertCube × Bool) :=
      isRetract_iff.mpr
        ⟨(ContinuousMap.const Bool hilbertCubeZero).prodMk (ContinuousMap.id Bool),
         ContinuousMap.snd, rfl⟩
    exact not_isAbsoluteRetractForMetrizable_bool (hAR.of_retract hret)
  exact ⟨inferInstance, hnotAR, hasTorunczykDisjointMapsProperty_hilbertCube.prod_left,
    fun h ↦ hnotAR (isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube h)⟩

/-- Sharpness of the compactness hypothesis in
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: with the scoped
`PiCountable.pseudoMetricSpace` instance on `HilbertCube`, the product `HilbertCube × ℝ` is not
compact, belongs to `TopologicalSpace.IsAbsoluteRetractForMetrizable`, satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, and is not homeomorphic to
`TopologicalSpace.HilbertCube`. -/
theorem not_nonempty_hilbertCube_prod_real_homeomorph_hilbertCube :
    ¬ CompactSpace (HilbertCube × ℝ) ∧
      IsAbsoluteRetractForMetrizable (HilbertCube × ℝ) ∧
      HasTorunczykDisjointMapsProperty (HilbertCube × ℝ) ∧
      ¬ Nonempty ((HilbertCube × ℝ) ≃ₜ HilbertCube) := by
  have hnotCp : ¬ CompactSpace (HilbertCube × ℝ) := by
    intro hcp
    have hsurj : Function.Surjective (Prod.snd : HilbertCube × ℝ → ℝ) :=
      fun y ↦ ⟨(hilbertCubeZero, y), rfl⟩
    have : CompactSpace ℝ := hsurj.compactSpace continuous_snd
    obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set ℝ)).bddAbove
    exact lt_irrefl (M + 1) ((hM (Set.mem_univ (M + 1))).trans_lt (lt_add_one M))
  have hAR : IsAbsoluteRetractForMetrizable (HilbertCube × ℝ) :=
    isAbsoluteRetractForMetrizable_hilbertCube.prod
      (isAbsoluteRetractForMetrizable_of_normedSpace ℝ)
  exact ⟨hnotCp, hAR, hasTorunczykDisjointMapsProperty_hilbertCube.prod_left,
    fun h ↦ hnotCp (compactSpace_of_nonempty_homeomorph_hilbertCube h)⟩

/-- Sharpness of the disjoint-maps hypothesis in
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: the closed unit interval
$[0, 1]$ is compact and belongs to `TopologicalSpace.IsAbsoluteRetractForMetrizable`, yet fails
`TopologicalSpace.HasTorunczykDisjointMapsProperty` and is not homeomorphic to
`TopologicalSpace.HilbertCube`. -/
theorem not_nonempty_unitInterval_homeomorph_hilbertCube_sharpness :
    CompactSpace (Set.Icc (0 : ℝ) 1) ∧
      IsAbsoluteRetractForMetrizable (Set.Icc (0 : ℝ) 1) ∧
      ¬ HasTorunczykDisjointMapsProperty (Set.Icc (0 : ℝ) 1) ∧
      ¬ Nonempty (Set.Icc (0 : ℝ) 1 ≃ₜ HilbertCube) :=
  ⟨inferInstance, isAbsoluteRetractForMetrizable_unitInterval,
    not_hasTorunczykDisjointMapsProperty_unitInterval,
    not_nonempty_unitInterval_homeomorph_hilbertCube⟩

/-- Cross-universe sufficiency of
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: every compact metric space $X$
in an arbitrary universe belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable` and
satisfying `TopologicalSpace.HasTorunczykDisjointMapsProperty` is homeomorphic to
`TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_hilbertCube_of_disjointMaps
    (X : Type u) [MetricSpace X] [CompactSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X)
    (hDisj : HasTorunczykDisjointMapsProperty X) :
    Nonempty (X ≃ₜ HilbertCube) :=
  torunczyk_hilbertCube_characterization X hAR hDisj

/-- Compact-subspace specialization of
`PaperLib.TopologicalSpace.torunczyk_hilbertCube_characterization`: if $K$ is a compact subset of a
metric space $E$ in an arbitrary universe whose subspace belongs to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`, then $K$ is homeomorphic to
`TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_subspace_homeomorph_hilbertCube
    {E : Type u} [MetricSpace E] {K : Set E}
    (hK : IsCompact K) (hAR : IsAbsoluteRetractForMetrizable ↥K)
    (hDisj : HasTorunczykDisjointMapsProperty ↥K) :
    Nonempty (↥K ≃ₜ HilbertCube) := by
  have : CompactSpace ↥K := isCompact_iff_compactSpace.mp hK
  exact nonempty_homeomorph_hilbertCube_of_disjointMaps ↥K hAR hDisj

/-- Bidirectional Hilbert-cube characterization in an arbitrary universe: a metric space $X$ is
homeomorphic to `TopologicalSpace.HilbertCube` if and only if $X$ is compact, belongs to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, and satisfies
`TopologicalSpace.HasTorunczykDisjointMapsProperty`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_hilbertCube_iff (X : Type u) [MetricSpace X] :
    Nonempty (X ≃ₜ HilbertCube) ↔
      CompactSpace X ∧ IsAbsoluteRetractForMetrizable X ∧
        HasTorunczykDisjointMapsProperty X :=
  ⟨fun h ↦ ⟨compactSpace_of_nonempty_homeomorph_hilbertCube h,
      isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube h,
      hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube h⟩,
   fun ⟨hcp, hAR, hDisj⟩ ↦ by
     have : CompactSpace X := hcp
     exact nonempty_homeomorph_hilbertCube_of_disjointMaps X hAR hDisj⟩

/-- **Compact absolute-retract factor stabilization**: if $X$ and $Y$ are metric spaces in
arbitrary universes such that $X$ is homeomorphic to `TopologicalSpace.HilbertCube` and $Y$ is a
compact absolute retract for metrizable spaces, then $X \times Y$ is homeomorphic to
`TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_hilbertCube
    {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y]
    (hX : Nonempty (X ≃ₜ HilbertCube)) [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((X × Y) ≃ₜ HilbertCube) := by
  have : CompactSpace X := compactSpace_of_nonempty_homeomorph_hilbertCube hX
  have hARX : IsAbsoluteRetractForMetrizable X :=
    isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_hilbertCube hX
  have hDisjX : HasTorunczykDisjointMapsProperty X :=
    hasTorunczykDisjointMapsProperty_of_nonempty_homeomorph_hilbertCube hX
  exact nonempty_homeomorph_hilbertCube_of_disjointMaps (X × Y)
    (hARX.prod hARY) hDisjX.prod_left

/-- For every compact metric space $Y$ in an arbitrary universe belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, the product `HilbertCube × Y` is homeomorphic to
`TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_hilbertCube_prod_homeomorph
    (Y : Type u) [MetricSpace Y] [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((HilbertCube × Y) ≃ₜ HilbertCube) := by
  let : MetricSpace HilbertCube := PiCountable.metricSpace
  exact nonempty_prod_homeomorph_hilbertCube ⟨Homeomorph.refl HilbertCube⟩ hARY

/-- **Compact convex factor stabilization**: for every nonempty compact metrizable convex subset
$C$ of a locally convex real topological vector space $E$ in an arbitrary universe, the product
`HilbertCube × ↥C` is homeomorphic to `TopologicalSpace.HilbertCube`. -/
@[megatheorem_corollary]
theorem nonempty_hilbertCube_prod_convex_homeomorph
    {E : Type u} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    {C : Set E} [MetrizableSpace ↥C]
    (hC_ne : C.Nonempty) (hC_comp : IsCompact C) (hC_conv : Convex ℝ C) :
    Nonempty ((HilbertCube × ↥C) ≃ₜ HilbertCube) := by
  let : MetricSpace ↥C := metrizableSpaceMetric ↥C
  have : CompactSpace ↥C := isCompact_iff_compactSpace.mp hC_comp
  exact nonempty_hilbertCube_prod_homeomorph ↥C
    (isAbsoluteRetractForMetrizable_of_convex hC_ne hC_conv)

end HilbertCubeCharacterization

/-! ### 2. Toruńczyk's Characterization of $\ell_2$ and Dobrowolski–Toruńczyk (1981) -/

section Ell2Characterization

private def multiplicativeHomeomorph (E : Type*) [TopologicalSpace E] :
    Multiplicative E ≃ₜ E where
  toFun := Multiplicative.toAdd
  invFun := Multiplicative.ofAdd
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_id
  continuous_invFun := continuous_id

/-- Every topological space in an arbitrary universe homeomorphic to `TopologicalSpace.ell2Space`
is Polish. -/
theorem polishSpace_of_nonempty_homeomorph_ell2Space {X : Type u} [TopologicalSpace X]
    (h : Nonempty (X ≃ₜ ell2Space)) : PolishSpace X := by
  obtain ⟨e⟩ := h
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  exact e.isClosedEmbedding.polishSpace

/-- Every topological space in an arbitrary universe homeomorphic to `TopologicalSpace.ell2Space`
is an absolute retract for metrizable spaces. -/
theorem isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space {X : Type u}
    [TopologicalSpace X] (h : Nonempty (X ≃ₜ ell2Space)) :
    IsAbsoluteRetractForMetrizable X :=
  let ⟨e⟩ := h
  isAbsoluteRetractForMetrizable_ell2Space.of_homeomorph e.symm

/-- No topological space in an arbitrary universe homeomorphic to `TopologicalSpace.ell2Space` is
locally compact. -/
theorem not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space {X : Type u}
    [TopologicalSpace X] (h : Nonempty (X ≃ₜ ell2Space)) :
    ¬ LocallyCompactSpace X := by
  intro hlc
  obtain ⟨e⟩ := h
  have : LocallyCompactSpace ell2Space := e.locallyCompactSpace_iff.mp hlc
  exact not_nonempty_homeomorph_ell2Space_of_weaklyLocallyCompactSpace
    ⟨Homeomorph.refl ell2Space⟩

/-- Every topological space in an arbitrary universe homeomorphic to `TopologicalSpace.ell2Space`
is Polish, belongs to `TopologicalSpace.IsAbsoluteRetractForMetrizable`, is not locally compact,
and satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
theorem polish_and_ar_and_discreteCells_of_nonempty_homeomorph_ell2Space {X : Type u}
    [TopologicalSpace X] (h : Nonempty (X ≃ₜ ell2Space)) :
    PolishSpace X ∧ IsAbsoluteRetractForMetrizable X ∧
      ¬ LocallyCompactSpace X ∧ HasTorunczykDiscreteCellsProperty X :=
  ⟨polishSpace_of_nonempty_homeomorph_ell2Space h,
   isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h,
   not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space h,
   hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space h⟩

/-- **Toruńczyk's characterization of $\ell_2$** (H. Toruńczyk, 1981, "Characterizing Hilbert space
topology", *Fundamenta Mathematicae* **111**, no. 3, 247–262, Theorem 3.1 specialized to Polish
absolute retracts; DOI: `10.4064/fm-111-3-247-262`): every Polish space $X$ (`Type u`) belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` is homeomorphic to the separable real Hilbert
space `TopologicalSpace.ell2Space` ($\ell_2$).

Proved as a corollary of `PaperLib.TopologicalSpace.torunczyk_polish_ar_homeomorph` via
`PaperLib.TopologicalSpace.hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact` and
`PaperLib.TopologicalSpace.hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells`. -/
@[megatheorem_corollary]
theorem torunczyk_ell2_characterization
    (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X)
    (hDisc : HasTorunczykDiscreteCellsProperty X) :
    Nonempty (X ≃ₜ ell2Space) := by
  have : Nonempty X := hAR.nonempty
  have hncX : ¬ CompactSpace X := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace hDisc
  have hncE : ¬ CompactSpace ell2Space := fun _ ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_ell2Space
  have hspec : ∀ (ι : Type),
      HasClosedDiscreteEmbedding ι X ↔ HasClosedDiscreteEmbedding ι ell2Space := fun ι ↦
    (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncX).trans
      (hasClosedDiscreteEmbedding_iff_countable_of_polish_not_compact hncE).symm
  exact torunczyk_polish_ar_homeomorph X ell2Space hAR
    isAbsoluteRetractForMetrizable_ell2Space hspec
    (hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells hDisc)
    (hasTorunczykClosedDiscreteCellsProperty_of_polish_discreteCells
      hasTorunczykDiscreteCellsProperty_ell2Space)

/-- **The Dobrowolski–Toruńczyk theorem** (T. Dobrowolski and H. Toruńczyk, 1981, "Separable
complete ANR's admitting a group structure are Hilbert manifolds", *Topology and its Applications*
**12**, no. 3, 229–235; DOI: `10.1016/0166-8641(81)90001-8`): every non-locally-compact Polish
topological group $G$ (`Type u`) belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable` is
homeomorphic to the separable real Hilbert space `TopologicalSpace.ell2Space` ($\ell_2$).

Proved from `PaperLib.TopologicalSpace.torunczyk_ell2_characterization` via the discrete-cells
theorem `TopologicalSpace.hasTorunczykDiscreteCellsProperty_of_topologicalGroup` (proved under
standard Lean axioms). -/
@[megatheorem_corollary]
theorem dobrowolski_torunczyk_ar_group
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hAR : IsAbsoluteRetractForMetrizable G)
    (hnotLC : ¬ LocallyCompactSpace G) :
    Nonempty (G ≃ₜ ell2Space) :=
  torunczyk_ell2_characterization G hAR
    (hasTorunczykDiscreteCellsProperty_of_topologicalGroup G hAR hnotLC)

/-- Base-case witness (proved under standard Lean axioms) on `TopologicalSpace.ell2Space`:
$\ell_2$ is nontrivial, Polish, belongs to `TopologicalSpace.IsAbsoluteRetractForMetrizable`, is
not locally compact, satisfies `TopologicalSpace.HasTorunczykDiscreteCellsProperty`, and is
homeomorphic to itself. -/
private theorem ell2Space_torunczyk_ell2_witness :
    Nontrivial ell2Space ∧ PolishSpace ell2Space ∧
      IsAbsoluteRetractForMetrizable ell2Space ∧ ¬ LocallyCompactSpace ell2Space ∧
      HasTorunczykDiscreteCellsProperty ell2Space ∧ Nonempty (ell2Space ≃ₜ ell2Space) :=
  let h : Nonempty (ell2Space ≃ₜ ell2Space) := ⟨Homeomorph.refl ell2Space⟩
  ⟨nontrivial_ell2Space, polishSpace_of_nonempty_homeomorph_ell2Space h,
    isAbsoluteRetractForMetrizable_ell2Space,
    not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space h,
    hasTorunczykDiscreteCellsProperty_ell2Space, h⟩

/-- Second base-case witness (proved under standard Lean axioms) on `ell2Space × ℝ`: the product
$\ell_2 \times \mathbb{R}$ is nontrivial, Polish, belongs to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, is not locally compact, satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`, and is unconditionally homeomorphic to
`TopologicalSpace.ell2Space` via `TopologicalSpace.ell2SpaceProdRealHomeomorph`. -/
private theorem ell2Space_prod_real_torunczyk_ell2_witness :
    Nontrivial (ell2Space × ℝ) ∧ PolishSpace (ell2Space × ℝ) ∧
      IsAbsoluteRetractForMetrizable (ell2Space × ℝ) ∧
      ¬ LocallyCompactSpace (ell2Space × ℝ) ∧
      HasTorunczykDiscreteCellsProperty (ell2Space × ℝ) ∧
      Nonempty ((ell2Space × ℝ) ≃ₜ ell2Space) := by
  have : Nontrivial ell2Space := nontrivial_ell2Space
  let h : Nonempty ((ell2Space × ℝ) ≃ₜ ell2Space) := ⟨ell2SpaceProdRealHomeomorph⟩
  exact ⟨inferInstance, polishSpace_of_nonempty_homeomorph_ell2Space h,
    isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h,
    not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space h,
    hasTorunczykDiscreteCellsProperty_ell2Space_prod_real, h⟩

/-- Base-case witness (proved under standard Lean axioms) for
`PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group`: `Multiplicative ell2Space` is a
nontrivial non-locally-compact Polish topological group belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and unconditionally homeomorphic to
`TopologicalSpace.ell2Space`. -/
private theorem exists_nontrivial_dobrowolski_torunczyk_witness :
    ∃ (G : Type) (instG : Group G) (tG : TopologicalSpace G),
      @IsTopologicalGroup G tG instG ∧ @PolishSpace G tG ∧ Nontrivial G ∧
        @IsAbsoluteRetractForMetrizable G tG ∧ ¬ @LocallyCompactSpace G tG ∧
        Nonempty (@Homeomorph G ell2Space tG inferInstance) := by
  let e : Multiplicative ell2Space ≃ₜ ell2Space := multiplicativeHomeomorph ell2Space
  have h : Nonempty (Multiplicative ell2Space ≃ₜ ell2Space) := ⟨e⟩
  have hnt : Nontrivial (Multiplicative ell2Space) :=
    let ⟨x, y, hxy⟩ := nontrivial_ell2Space
    ⟨⟨Multiplicative.ofAdd x, Multiplicative.ofAdd y, fun heq ↦ hxy heq⟩⟩
  exact ⟨Multiplicative ell2Space, inferInstance, inferInstance, inferInstance,
    polishSpace_of_nonempty_homeomorph_ell2Space h, hnt,
    isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h,
    not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space h, h⟩

/-- Second base-case witness (proved under standard Lean axioms) for
`PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group`: `Multiplicative (ell2Space × ℝ)` is a
nontrivial non-locally-compact Polish topological group belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and unconditionally homeomorphic to
`TopologicalSpace.ell2Space` via `TopologicalSpace.ell2SpaceProdRealHomeomorph`. -/
private theorem exists_nontrivial_dobrowolski_torunczyk_prod_real_witness :
    ∃ (G : Type) (instG : Group G) (tG : TopologicalSpace G),
      @IsTopologicalGroup G tG instG ∧ @PolishSpace G tG ∧ Nontrivial G ∧
        @IsAbsoluteRetractForMetrizable G tG ∧ ¬ @LocallyCompactSpace G tG ∧
        Nonempty (@Homeomorph G ell2Space tG inferInstance) := by
  let e : Multiplicative (ell2Space × ℝ) ≃ₜ ell2Space :=
    (multiplicativeHomeomorph (ell2Space × ℝ)).trans ell2SpaceProdRealHomeomorph
  have h : Nonempty (Multiplicative (ell2Space × ℝ) ≃ₜ ell2Space) := ⟨e⟩
  have hnt : Nontrivial (Multiplicative (ell2Space × ℝ)) :=
    ⟨⟨Multiplicative.ofAdd (0, 0), Multiplicative.ofAdd (0, 1),
      fun heq ↦ zero_ne_one (congrArg Prod.snd heq)⟩⟩
  exact ⟨Multiplicative (ell2Space × ℝ), inferInstance, inferInstance, inferInstance,
    polishSpace_of_nonempty_homeomorph_ell2Space h, hnt,
    isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h,
    not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space h, h⟩

/-- Sharpness of the discrete-cells and non-local-compactness hypotheses on $\mathbb{R}$: the real
line is a locally compact Polish absolute retract that fails
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` and is not homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_real_homeomorph_ell2Space_sharpness :
    PolishSpace ℝ ∧ IsAbsoluteRetractForMetrizable ℝ ∧ LocallyCompactSpace ℝ ∧
      ¬ HasTorunczykDiscreteCellsProperty ℝ ∧ ¬ Nonempty (ℝ ≃ₜ ell2Space) :=
  ⟨inferInstance, isAbsoluteRetractForMetrizable_of_normedSpace ℝ, inferInstance,
    not_hasTorunczykDiscreteCellsProperty_real, not_nonempty_real_homeomorph_ell2Space⟩

/-- Sharpness of the discrete-cells and non-local-compactness hypotheses on the Hilbert cube:
`TopologicalSpace.HilbertCube` is a locally compact Polish absolute retract that fails
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` and is not homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_hilbertCube_homeomorph_ell2Space_sharpness :
    PolishSpace HilbertCube ∧ IsAbsoluteRetractForMetrizable HilbertCube ∧
      LocallyCompactSpace HilbertCube ∧ ¬ HasTorunczykDiscreteCellsProperty HilbertCube ∧
      ¬ Nonempty (HilbertCube ≃ₜ ell2Space) := by
  let : MetricSpace HilbertCube := PiCountable.metricSpace
  exact ⟨inferInstance, isAbsoluteRetractForMetrizable_hilbertCube, inferInstance,
    not_hasTorunczykDiscreteCellsProperty_hilbertCube,
    not_nonempty_hilbertCube_homeomorph_ell2Space⟩

/-- Sharpness of the absolute-retract hypothesis in
`PaperLib.TopologicalSpace.torunczyk_ell2_characterization`: `ell2Space × Bool` is a
non-locally-compact Polish space satisfying `TopologicalSpace.HasTorunczykDiscreteCellsProperty`,
yet fails `TopologicalSpace.IsAbsoluteRetractForMetrizable` and is not homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_ell2Space_prod_bool_homeomorph_ell2Space :
    PolishSpace (ell2Space × Bool) ∧
      ¬ IsAbsoluteRetractForMetrizable (ell2Space × Bool) ∧
      ¬ LocallyCompactSpace (ell2Space × Bool) ∧
      HasTorunczykDiscreteCellsProperty (ell2Space × Bool) ∧
      ¬ Nonempty ((ell2Space × Bool) ≃ₜ ell2Space) := by
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  have hnotAR : ¬ IsAbsoluteRetractForMetrizable (ell2Space × Bool) := by
    intro hAR
    have hret : IsRetract Bool (ell2Space × Bool) :=
      isRetract_iff.mpr
        ⟨(ContinuousMap.const Bool (0 : ell2Space)).prodMk (ContinuousMap.id Bool),
         ContinuousMap.snd, rfl⟩
    exact not_isAbsoluteRetractForMetrizable_bool (hAR.of_retract hret)
  have hnotLC : ¬ LocallyCompactSpace (ell2Space × Bool) := by
    intro hlc
    let i : C(ell2Space, ell2Space × Bool) :=
      (ContinuousMap.id ell2Space).prodMk (ContinuousMap.const ell2Space false)
    have hclosed : Topology.IsClosedEmbedding i :=
      isClosedEmbedding_of_comp_eq_id (r := ContinuousMap.fst) rfl
    exact not_locallyCompactSpace_of_nonempty_homeomorph_ell2Space
      ⟨Homeomorph.refl ell2Space⟩ hclosed.locallyCompactSpace
  exact ⟨inferInstance, hnotAR, hnotLC,
    hasTorunczykDiscreteCellsProperty_ell2Space.prod_left_of_compactSpace,
    fun h ↦ hnotAR (isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h)⟩

private def intUnitsHomeomorphBool : ℤˣ ≃ₜ Bool where
  toFun u := decide (u = 1)
  invFun b := if b then 1 else -1
  left_inv u := by rcases Int.units_eq_one_or u with rfl | rfl <;> decide
  right_inv b := by cases b <;> decide
  continuous_toFun := continuous_of_discreteTopology
  continuous_invFun := continuous_of_discreteTopology

/-- Sharpness of the absolute-retract hypothesis in
`PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group` (and
`PaperLib.TopologicalSpace.torunczyk_ell2_characterization`): equipping $\ell_2 \times \{\pm 1\}$
with its canonical product topological-group structure `Multiplicative ell2Space × ℤˣ` yields a
non-locally-compact Polish topological group satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` that fails
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and is not homeomorphic to
`TopologicalSpace.ell2Space`. -/
theorem not_nonempty_ell2Space_prod_intUnits_homeomorph_ell2Space :
    IsTopologicalGroup (Multiplicative ell2Space × ℤˣ) ∧
      PolishSpace (Multiplicative ell2Space × ℤˣ) ∧
      ¬ IsAbsoluteRetractForMetrizable (Multiplicative ell2Space × ℤˣ) ∧
      ¬ LocallyCompactSpace (Multiplicative ell2Space × ℤˣ) ∧
      HasTorunczykDiscreteCellsProperty (Multiplicative ell2Space × ℤˣ) ∧
      ¬ Nonempty ((Multiplicative ell2Space × ℤˣ) ≃ₜ ell2Space) := by
  let e : (Multiplicative ell2Space × ℤˣ) ≃ₜ (ell2Space × Bool) :=
    (multiplicativeHomeomorph ell2Space).prodCongr intUnitsHomeomorphBool
  obtain ⟨hPol, hnotAR, hnotLC, hDisc, hnotHomeo⟩ :=
    not_nonempty_ell2Space_prod_bool_homeomorph_ell2Space
  refine ⟨inferInstance, e.isClosedEmbedding.polishSpace, fun hAR ↦ hnotAR (hAR.of_homeomorph e),
    fun hLC ↦ hnotLC (e.locallyCompactSpace_iff.mp hLC),
    hDisc.of_homeomorph e.symm, fun ⟨h⟩ ↦ hnotHomeo ⟨e.symm.trans h⟩⟩

/-- Sharpness of the complete-metrizability hypothesis in
`PaperLib.TopologicalSpace.torunczyk_ell2_characterization` and
`PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group`: the finitely supported subspace
`TauCeti.finiteSupportL2 ℝ` ($\ell_2^f$) is a separable, non-locally-compact absolute retract
satisfying `TopologicalSpace.HasTorunczykDiscreteCellsProperty`, yet is not completely metrizable
and is not homeomorphic to `TopologicalSpace.ell2Space`. -/
theorem not_nonempty_finiteSupportL2_homeomorph_ell2Space_sharpness :
    SeparableSpace ↥(TauCeti.finiteSupportL2 ℝ) ∧
      ¬ IsCompletelyMetrizableSpace ↥(TauCeti.finiteSupportL2 ℝ) ∧
      IsAbsoluteRetractForMetrizable ↥(TauCeti.finiteSupportL2 ℝ) ∧
      ¬ LocallyCompactSpace ↥(TauCeti.finiteSupportL2 ℝ) ∧
      HasTorunczykDiscreteCellsProperty ↥(TauCeti.finiteSupportL2 ℝ) ∧
      ¬ Nonempty (↥(TauCeti.finiteSupportL2 ℝ) ≃ₜ ell2Space) := by
  have : SeparableSpace ell2Space := separableSpace_ell2Space
  have hnotLC : ¬ LocallyCompactSpace ↥(TauCeti.finiteSupportL2 ℝ) := fun hlc ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_finiteSupportL2
  exact ⟨inferInstance, not_isCompletelyMetrizableSpace_finiteSupportL2,
    isAbsoluteRetractForMetrizable_of_normedSpace ↥(TauCeti.finiteSupportL2 ℝ), hnotLC,
    hasTorunczykDiscreteCellsProperty_finiteSupportL2,
    fun h ↦ not_isCompletelyMetrizableSpace_finiteSupportL2
      (polishSpace_of_nonempty_homeomorph_ell2Space h).toIsCompletelyMetrizableSpace⟩

/-- Sharpness of the separability hypothesis in
`PaperLib.TopologicalSpace.torunczyk_ell2_characterization` and
`PaperLib.TopologicalSpace.dobrowolski_torunczyk_ar_group`: the real Hilbert space
$\ell^2(\mathbb{R})$ is a completely metrizable, non-locally-compact absolute retract satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`, yet is not separable and is not homeomorphic
to `TopologicalSpace.ell2Space`. -/
theorem not_nonempty_lp_real_homeomorph_ell2Space_sharpness :
    IsCompletelyMetrizableSpace (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      ¬ SeparableSpace (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      IsAbsoluteRetractForMetrizable (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      ¬ LocallyCompactSpace (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      HasTorunczykDiscreteCellsProperty (lp (fun _ : ℝ ↦ ℝ) 2) ∧
      ¬ Nonempty (lp (fun _ : ℝ ↦ ℝ) 2 ≃ₜ ell2Space) := by
  have hnotLC : ¬ LocallyCompactSpace (lp (fun _ : ℝ ↦ ℝ) 2) := fun hlc ↦
    not_hasTorunczykDiscreteCellsProperty_of_weaklyLocallyCompactSpace
      hasTorunczykDiscreteCellsProperty_lp_real
  exact ⟨inferInstance, not_separableSpace_lp_real,
    isAbsoluteRetractForMetrizable_of_normedSpace (lp (fun _ : ℝ ↦ ℝ) 2), hnotLC,
    hasTorunczykDiscreteCellsProperty_lp_real, fun h ↦ by
      have : PolishSpace (lp (fun _ : ℝ ↦ ℝ) 2) :=
        polishSpace_of_nonempty_homeomorph_ell2Space h
      exact not_separableSpace_lp_real inferInstance⟩

/-- Cross-universe sufficiency of `PaperLib.TopologicalSpace.torunczyk_ell2_characterization`:
every Polish space $X$ in an arbitrary universe belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` and satisfying
`TopologicalSpace.HasTorunczykDiscreteCellsProperty` is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_of_discreteCells
    (X : Type u) [TopologicalSpace X] [PolishSpace X]
    (hAR : IsAbsoluteRetractForMetrizable X)
    (hDisc : HasTorunczykDiscreteCellsProperty X) :
    Nonempty (X ≃ₜ ell2Space) :=
  torunczyk_ell2_characterization X hAR hDisc

/-- Bidirectional $\ell_2$-characterization in an arbitrary universe: a topological space $X$ is
homeomorphic to `TopologicalSpace.ell2Space` if and only if $X$ is Polish, belongs to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, and satisfies
`TopologicalSpace.HasTorunczykDiscreteCellsProperty`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_iff (X : Type u) [TopologicalSpace X] :
    Nonempty (X ≃ₜ ell2Space) ↔
      PolishSpace X ∧ IsAbsoluteRetractForMetrizable X ∧
        HasTorunczykDiscreteCellsProperty X :=
  ⟨fun h ↦ ⟨polishSpace_of_nonempty_homeomorph_ell2Space h,
      isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space h,
      hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space h⟩,
   fun ⟨hpol, hAR, hDisc⟩ ↦ by
     have : PolishSpace X := hpol
     exact nonempty_homeomorph_ell2Space_of_discreteCells X hAR hDisc⟩

/-- **Compact absolute-retract factor stabilization for $\ell_2$**: if $X$ is homeomorphic to
`TopologicalSpace.ell2Space` and $Y$ is a compact absolute retract for metrizable spaces (in
arbitrary universes), then $X \times Y$ is homeomorphic to `TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_prod_homeomorph_ell2Space_of_compactSpace
    {X : Type u} {Y : Type v} [TopologicalSpace X] [TopologicalSpace Y]
    (hX : Nonempty (X ≃ₜ ell2Space)) [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((X × Y) ≃ₜ ell2Space) := by
  have : PolishSpace X := polishSpace_of_nonempty_homeomorph_ell2Space hX
  have : MetrizableSpace Y := hARY.metrizableSpace
  let : MetricSpace Y := metrizableSpaceMetric Y
  have : PolishSpace Y := inferInstance
  have hARX : IsAbsoluteRetractForMetrizable X :=
    isAbsoluteRetractForMetrizable_of_nonempty_homeomorph_ell2Space hX
  have hDiscX : HasTorunczykDiscreteCellsProperty X :=
    hasTorunczykDiscreteCellsProperty_of_nonempty_homeomorph_ell2Space hX
  exact nonempty_homeomorph_ell2Space_of_discreteCells (X × Y)
    (hARX.prod hARY) hDiscX.prod_left_of_compactSpace

/-- For every compact space $Y$ in an arbitrary universe belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable`, the product `ell2Space × Y` is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_ell2Space_prod_homeomorph_of_compactSpace
    (Y : Type u) [TopologicalSpace Y] [CompactSpace Y]
    (hARY : IsAbsoluteRetractForMetrizable Y) :
    Nonempty ((ell2Space × Y) ≃ₜ ell2Space) :=
  nonempty_prod_homeomorph_ell2Space_of_compactSpace ⟨Homeomorph.refl ell2Space⟩ hARY

/-- The product `ell2Space × HilbertCube` ($\ell_2 \times Q$) is homeomorphic to
`TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_ell2Space_prod_hilbertCube_homeomorph :
    Nonempty ((ell2Space × HilbertCube) ≃ₜ ell2Space) :=
  nonempty_ell2Space_prod_homeomorph_of_compactSpace HilbertCube
    isAbsoluteRetractForMetrizable_hilbertCube

/-- **Cross-universe Dobrowolski–Toruńczyk theorem**: every non-locally-compact Polish topological
group $G$ in an arbitrary universe belonging to `TopologicalSpace.IsAbsoluteRetractForMetrizable`
is homeomorphic to `TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_of_topologicalGroup
    (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [PolishSpace G]
    (hAR : IsAbsoluteRetractForMetrizable G)
    (hnotLC : ¬ LocallyCompactSpace G) :
    Nonempty (G ≃ₜ ell2Space) :=
  nonempty_homeomorph_ell2Space_of_discreteCells G hAR
    (hasTorunczykDiscreteCellsProperty_of_topologicalGroup G hAR hnotLC)

/-- **Cross-universe additive Dobrowolski–Toruńczyk theorem**: every non-locally-compact Polish
additive topological group $E$ in an arbitrary universe belonging to
`TopologicalSpace.IsAbsoluteRetractForMetrizable` is homeomorphic to
`TopologicalSpace.ell2Space`. -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_of_topologicalAddGroup
    (E : Type u) [AddGroup E] [TopologicalSpace E] [IsTopologicalAddGroup E] [PolishSpace E]
    (hAR : IsAbsoluteRetractForMetrizable E)
    (hnotLC : ¬ LocallyCompactSpace E) :
    Nonempty (E ≃ₜ ell2Space) := by
  let eM : Multiplicative E ≃ₜ E := multiplicativeHomeomorph E
  have : PolishSpace (Multiplicative E) := eM.isClosedEmbedding.polishSpace
  have hnotLC' : ¬ LocallyCompactSpace (Multiplicative E) :=
    fun hlc ↦ hnotLC (eM.locallyCompactSpace_iff.mp hlc)
  obtain ⟨e₀⟩ := nonempty_homeomorph_ell2Space_of_topologicalGroup (Multiplicative E)
    (hAR.of_homeomorph eM.symm) hnotLC'
  exact ⟨eM.symm.trans e₀⟩

/-- **The Kadec–Anderson theorem for Fréchet spaces** (M. I. Kadec, 1967, *Funct. Anal. Appl.*
**1**, no. 1, 53–62, DOI: `10.1007/BF01075865`; R. D. Anderson, 1966, *Bull. Amer. Math. Soc.*
**72**, no. 3, 515–519, DOI: `10.1090/S0002-9904-1966-11524-0`): every infinite-dimensional
separable completely metrizable locally convex real topological vector space $E$ in an arbitrary
universe is homeomorphic to `TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_of_locallyConvexSpace
    (E : Type u) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [PolishSpace E]
    (hInf : ¬ FiniteDimensional ℝ E) :
    Nonempty (E ≃ₜ ell2Space) :=
  nonempty_homeomorph_ell2Space_of_topologicalAddGroup E
    (isAbsoluteRetractForMetrizable_of_locallyConvexSpace E)
    (fun _ ↦ hInf (FiniteDimensional.of_locallyCompactSpace ℝ))

/-- **The Kadec–Anderson theorem for Banach spaces** (M. I. Kadec, 1967, DOI:
`10.1007/BF01075865`; R. D. Anderson, 1966, DOI: `10.1090/S0002-9904-1966-11524-0`): every
infinite-dimensional separable real Banach space $E$ in an arbitrary universe is homeomorphic to
`TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_homeomorph_ell2Space_of_banachSpace
    (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E] [SeparableSpace E]
    (hInf : ¬ FiniteDimensional ℝ E) :
    Nonempty (E ≃ₜ ell2Space) :=
  nonempty_homeomorph_ell2Space_of_locallyConvexSpace E hInf

/-- **Anderson's theorem** (R. D. Anderson, 1966, "Hilbert space is homeomorphic to the countable
infinite product of lines", *Bulletin of the American Mathematical Society* **72**, no. 3,
515–519; DOI: `10.1090/S0002-9904-1966-11524-0`): the countable product $\mathbb{R}^{\mathbb{N}}$
is homeomorphic to the separable real Hilbert space `TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_pi_nat_real_homeomorph_ell2Space :
    Nonempty ((ℕ → ℝ) ≃ₜ ell2Space) :=
  nonempty_homeomorph_ell2Space_of_topologicalAddGroup (ℕ → ℝ)
    isAbsoluteRetractForMetrizable_pi_nat_real not_locallyCompactSpace_pi_nat_real

/-- **Anderson's pseudo-interior theorem** (R. D. Anderson, 1966, DOI:
`10.1090/S0002-9904-1966-11524-0`): the pseudo-interior
`TopologicalSpace.hilbertCubePseudoInterior` ($s = (0, 1)^{\mathbb{N}}$) of the Hilbert cube is
homeomorphic to `TopologicalSpace.ell2Space` ($\ell_2$). -/
@[megatheorem_corollary]
theorem nonempty_hilbertCubePseudoInterior_homeomorph_ell2Space :
    Nonempty (↥hilbertCubePseudoInterior ≃ₜ ell2Space) :=
  let ⟨e⟩ := nonempty_pi_nat_real_homeomorph_ell2Space
  ⟨hilbertCubePseudoInteriorHomeomorphPiNatReal.trans e⟩

end Ell2Characterization

end TopologicalSpace

end PaperLib
