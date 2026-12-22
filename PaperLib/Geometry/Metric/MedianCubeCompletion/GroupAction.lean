module

public import PaperLib.Analysis.KasparovAssembly.ClassifyingSpace
public import PaperLib.Combinatorics.SimpleGraph.SquareComplex.Median
public import PaperLib.Geometry.Metric.MedianCubeCompletion.CubeCompletion

/-!
# Median Cube Completion: Isometry Rigidity, Group Actions, and Square-Complex Bridge

This module develops the automorphism rigidity and geometric group-action theory for piecewise-
Euclidean median cube realizations `PaperLib.CubicalComplex.MedianCubeSpace V` (proved under
standard Lean axioms), and bridges simply connected locally $\mathrm{CAT}(0)$ square complexes
(`PaperLib.SquareComplex`) directly into `TauCeti.IsCATZeroGroup`:

- **Hamming-isometry rigidity**
  (`PaperLib.CubicalComplex.MedianCubeSpace.exists_signedPerm_of_hammingIso`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso`): every Hamming-distance-preserving
  bijection `f : V ≃ V` of a median cube set acts by a signed permutation `(σ, ε)` on
  `activeCoords V`, extending canonically and functorially (`cubeIsoOfVertexIso_refl`,
  `cubeIsoOfVertexIso_trans`) to a global isometry `MedianCubeSpace V ≃ᵢ MedianCubeSpace V`.
- **Countability and $\mathrm{CAT}(0)$ group theorem**
  (`PaperLib.CubicalComplex.countable_of_isLocallyFiniteCubeSet`,
  `PaperLib.CubicalComplex.isCATZeroGroup_of_medianCubeAction`): any locally finite nonempty median
  cube set has countable vertex and active-hyperplane sets (allowing a universe-lowering transport
  to `Type 0`), and any Hamming-isometric group action with finite vertex stabilizers and finitely
  many vertex orbits makes `G` a $\mathrm{CAT}(0)$ group (`TauCeti.IsCATZeroGroup G`).
- **Square-complex bridge** (`PaperLib.SquareComplex.isMedianCubeSet_range_hyperplaneEmbed`,
  `PaperLib.SquareComplex.isLocallyFiniteCubeSet_range_hyperplaneEmbed`,
  `PaperLib.SquareComplex.isCATZeroGroup_of_cayley`): the hyperplane embedding of any
  `PaperLib.SquareComplex.IsCATZero` complex lands in an `IsMedianCubeSet` (locally finite
  whenever the $1$-skeleton is locally finite), and any group admitting a finite-generating
  `PaperLib.SquareComplex.cayley` satisfying `IsCATZero` is a $\mathrm{CAT}(0)$ group.

## Main declarations

- `PaperLib.CubicalComplex.MedianCubeSpace.exists_signedPerm_of_hammingIso`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso_vertex`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso_rounding`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso_refl`,
  `PaperLib.CubicalComplex.MedianCubeSpace.cubeIsoOfVertexIso_trans`.
- `PaperLib.CubicalComplex.countable_of_isLocallyFiniteCubeSet`,
  `PaperLib.CubicalComplex.countable_activeCoords_of_isLocallyFiniteCubeSet`,
  `PaperLib.CubicalComplex.isCATZeroGroup_of_medianCubeAction`.
- `PaperLib.SquareComplex.isMedianCubeSet_range_hyperplaneEmbed`,
  `PaperLib.SquareComplex.isLocallyFiniteCubeSet_range_hyperplaneEmbed`,
  `PaperLib.SquareComplex.isCATZeroGroup_of_cayley`.
- Witnesses: `PaperLib.CubicalComplex.isCATZeroGroup_multiplicative_int`,
  `PaperLib.CubicalComplex.cubeIsoOfVertexIso_swap_fin_two`,
  `PaperLib.CubicalComplex.not_finite_stabilizer_trivial_action`.

## References

- M. Sageev, *Ends of Group Pairs and Non-Positively Curved Cube Complexes*, Proc. London Math.
  Soc. (3) 71 (1995), 585–617.
- G. A. Niblo and L. D. Reeves, *The geometry of cube complexes and the complexity of their
  fundamental groups*, Topology 37 (1998), 621–633.
- F. Haglund and D. T. Wise, *Special Cube Complexes*, Geom. Funct. Anal. 17 (2007), 1551–1620.
- V. Chepoi, *Graphs of Some CAT(0) Complexes*, Adv. Appl. Math. 24 (2000), 125–179.
- M. R. Bridson and A. Haefliger, *Metric Spaces of Non-Positive Curvature*, Springer, 1999.
- D. Burago, Y. Burago, and S. Ivanov, *A Course in Metric Geometry*, AMS, 2001.
-/

public section

open Filter Set Topology

/-! ### 1. Hamming-Isometry Rigidity and `cubeIsoOfVertexIso` -/

namespace PaperLib.CubicalComplex
namespace MedianCubeSpace

section Rigidity
universe u
variable {H : Type u} {V : Set (H → Bool)}

private lemma eq_flipCoord_of_ncard_diffSet_eq_one {u v : H → Bool}
    (h1 : (diffSet u v).ncard = 1) : ∃ h : H, v = flipCoord u h := by
  obtain ⟨h, hdiff⟩ := Set.ncard_eq_one.1 h1
  refine ⟨h, funext fun k ↦ ?_⟩
  by_cases hk : k = h
  · subst hk
    have hmem : k ∈ diffSet u v := hdiff ▸ mem_singleton k
    rw [flipCoord_self]
    cases hu : u k <;> cases hv : v k <;> simp [mem_diffSet_iff, hu, hv] at hmem ⊢
  · rw [flipCoord_ne _ hk]
    by_contra hne
    have hmem : k ∈ diffSet u v := fun heq ↦ hne heq.symm
    rw [hdiff] at hmem; exact hk hmem

private lemma diffSet_flipCoord_flipCoord {u : H → Bool} {h h' : H} (hne : h ≠ h') :
    diffSet u (flipCoord (flipCoord u h) h') = {h, h'} := by
  ext k; simp only [mem_diffSet_iff, mem_insert_iff, mem_singleton_iff]
  by_cases hk' : k = h'
  · subst hk'; simp [hne.symm]
  · by_cases hk : k = h
    · subst hk; simp [hk']
    · simp [hk, hk']

private lemma diffSet_flipCoord_symm_pair {u : H → Bool} {h h' : H} (hne : h ≠ h') :
    diffSet (flipCoord u h) (flipCoord u h') = {h, h'} := by
  ext k; simp only [mem_diffSet_iff, mem_insert_iff, mem_singleton_iff]
  by_cases hk : k = h
  · subst hk; simp [flipCoord_ne _ hne]
  · by_cases hk' : k = h'
    · subst hk'; simp [flipCoord_ne _ (Ne.symm hne)]
    · simp [hk, hk']

private lemma flipCoord_comm (u : H → Bool) (h h' : H) :
    flipCoord (flipCoord u h) h' = flipCoord (flipCoord u h') h := by
  ext k; by_cases hk : k = h <;> by_cases hk' : k = h'
  · subst hk; subst hk'; simp
  · subst hk; simp [hk']
  · subst hk'; simp [hk]
  · simp [hk, hk']

private lemma flip_square_coord_eq {a b c d : H → Bool} {k₁ k₂ k₁' k₂' : H}
    (hb : b = flipCoord a k₁) (hc : c = flipCoord a k₂)
    (hdb : d = flipCoord b k₂') (hdc : d = flipCoord c k₁')
    (hbc : (diffSet b c).ncard = 2) (had : (diffSet a d).ncard = 2) :
    k₁' = k₁ ∧ k₂' = k₂ := by
  have hbc_sub : diffSet b c ⊆ {k₁, k₂} := fun k hk ↦ by
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hk (by rw [hb, hc, flipCoord_ne _ hnot.1, flipCoord_ne _ hnot.2])
  have hk12 : k₁ ≠ k₂ := by
    intro heq; subst heq
    have hle := Set.ncard_le_ncard hbc_sub (Set.toFinite _)
    simp [Set.ncard_singleton] at hle; omega
  have had_sub1 : diffSet a d ⊆ {k₁, k₂'} := fun k hk ↦ by
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hk (by rw [hdb, hb, flipCoord_ne _ hnot.2, flipCoord_ne _ hnot.1])
  have had_sub2 : diffSet a d ⊆ {k₂, k₁'} := fun k hk ↦ by
    by_contra hnot
    simp only [mem_insert_iff, mem_singleton_iff, not_or] at hnot
    exact hk (by rw [hdc, hc, flipCoord_ne _ hnot.2, flipCoord_ne _ hnot.1])
  have hne1 : k₁ ≠ k₂' := by
    intro heq; subst heq
    have hle := Set.ncard_le_ncard had_sub1 (Set.toFinite _)
    simp [Set.ncard_singleton] at hle; omega
  have hne2 : k₂ ≠ k₁' := by
    intro heq; subst heq
    have hle := Set.ncard_le_ncard had_sub2 (Set.toFinite _)
    simp [Set.ncard_singleton] at hle; omega
  have heq1 : diffSet a d = {k₁, k₂'} :=
    Set.eq_of_subset_of_ncard_le had_sub1 (by rw [had, Set.ncard_pair hne1]) (Set.toFinite _)
  have heq2 : diffSet a d = {k₂, k₁'} :=
    Set.eq_of_subset_of_ncard_le had_sub2 (by rw [had, Set.ncard_pair hne2]) (Set.toFinite _)
  have hpair : ({k₁, k₂'} : Set H) = {k₂, k₁'} := heq1.symm.trans heq2
  have hk1_mem : k₁ ∈ ({k₂, k₁'} : Set H) := hpair ▸ mem_insert k₁ _
  have hk2_mem : k₂ ∈ ({k₁, k₂'} : Set H) := hpair.symm ▸ mem_insert k₂ _
  simp only [mem_insert_iff, mem_singleton_iff] at hk1_mem hk2_mem
  exact ⟨(hk1_mem.resolve_left hk12).symm, (hk2_mem.resolve_left hk12.symm).symm⟩

private lemma carrier_edge_const [IsMedianCubeSet V] (g : V ≃ V)
    (hg : ∀ u v : V, (diffSet (g u).val (g v).val).ncard = (diffSet u.val v.val).ncard)
    (h : H) : ∀ n : ℕ, ∀ {u v : H → Bool} (hu : u ∈ carrier V h) (hv : v ∈ carrier V h),
    (diffSet u v).ncard = n →
    ∃ k : H, (g ⟨flipCoord u h, hu.2.2⟩).val = flipCoord (g ⟨u, hu.1⟩).val k ∧
      (g ⟨flipCoord v h, hv.2.2⟩).val = flipCoord (g ⟨v, hv.1⟩).val k ∧
      (g ⟨u, hu.1⟩).val k = (g ⟨v, hv.1⟩).val k := by
  intro n; induction n using Nat.strongRecOn with
  | ind n ih =>
    intro u v hu hv hcard
    by_cases huv : u = v
    · subst huv
      have h1 : (diffSet (g ⟨u, hu.1⟩).val (g ⟨flipCoord u h, hu.2.2⟩).val).ncard = 1 := by
        rw [hg, diffSet_flipCoord_self, Set.ncard_singleton]
      obtain ⟨k, hk⟩ := eq_flipCoord_of_ncard_diffSet_eq_one h1
      exact ⟨k, hk, hk, rfl⟩
    · have hcar_med : IsMedianCubeSet (carrier V h) := IsMedianCubeSet.carrier h
      obtain ⟨h', hh'ne, hu'⟩ := hcar_med.exists_flip_mem hu hv huv
      have hh'h : h' ≠ h := fun heq ↦ hh'ne (heq ▸ hu.2.1.trans hv.2.1.symm)
      have hpos : 0 < (diffSet u v).ncard :=
        (Set.ncard_pos (IsMedianCubeSet.finite_diffSet hu.1 hv.1)).2 ⟨h', hh'ne⟩
      have hlt : (diffSet (flipCoord u h') v).ncard < n := by
        rw [← hcard, diffSet_flipCoord_of_mem hh'ne, Set.ncard_sdiff_singleton_of_mem hh'ne]
        omega
      obtain ⟨k, hku', hkv, hbit'⟩ := ih _ hlt hu' hv rfl
      have h1_u : (diffSet (g ⟨u, hu.1⟩).val (g ⟨flipCoord u h, hu.2.2⟩).val).ncard = 1 := by
        rw [hg, diffSet_flipCoord_self, Set.ncard_singleton]
      have h1_uu' : (diffSet (g ⟨u, hu.1⟩).val (g ⟨flipCoord u h', hu'.1⟩).val).ncard = 1 := by
        rw [hg, diffSet_flipCoord_self, Set.ncard_singleton]
      have hcomm : flipCoord (flipCoord u h) h' = flipCoord (flipCoord u h') h :=
        flipCoord_comm u h h'
      have h1_uh : (diffSet (g ⟨flipCoord u h, hu.2.2⟩).val
          (g ⟨flipCoord (flipCoord u h') h, hu'.2.2⟩).val).ncard = 1 := by
        rw [hg]; dsimp only; rw [← hcomm, diffSet_flipCoord_self, Set.ncard_singleton]
      obtain ⟨k₁, hk₁⟩ := eq_flipCoord_of_ncard_diffSet_eq_one h1_u
      obtain ⟨k₂, hk₂⟩ := eq_flipCoord_of_ncard_diffSet_eq_one h1_uu'
      obtain ⟨k₂', hk₂'⟩ := eq_flipCoord_of_ncard_diffSet_eq_one h1_uh
      have hbc2 : (diffSet (g ⟨flipCoord u h, hu.2.2⟩).val
          (g ⟨flipCoord u h', hu'.1⟩).val).ncard = 2 := by
        rw [hg]; dsimp only
        rw [diffSet_flipCoord_symm_pair hh'h.symm, Set.ncard_pair hh'h.symm]
      have had2 : (diffSet (g ⟨u, hu.1⟩).val
          (g ⟨flipCoord (flipCoord u h') h, hu'.2.2⟩).val).ncard = 2 := by
        rw [hg]; dsimp only
        rw [diffSet_flipCoord_flipCoord hh'h, Set.ncard_pair hh'h]
      obtain ⟨hk_eq, _⟩ := flip_square_coord_eq hk₁ hk₂ hk₂' hku' hbc2 had2
      have hk12 : k₁ ≠ k₂ := by
        intro heq; subst heq
        have heqb : (g ⟨flipCoord u h, hu.2.2⟩).val = (g ⟨flipCoord u h', hu'.1⟩).val :=
          hk₁.trans hk₂.symm
        rw [heqb, diffSet_self, Set.ncard_empty] at hbc2; omega
      have hbit_u : (g ⟨u, hu.1⟩).val k = (g ⟨flipCoord u h', hu'.1⟩).val k := by
        rw [hk₂, flipCoord_ne _ (hk_eq.trans_ne hk12)]
      exact ⟨k, hk_eq ▸ hk₁, hkv, hbit_u.trans hbit'⟩

/-- **Hamming-isometry rigidity**: every Hamming-distance-preserving bijection `f : V ≃ V` of a
median cube set `V ⊆ {false, true} ^ H` acts on `activeCoords V` by a signed permutation
`(σ, ε)`, i.e., `(f v) (σ h) = xor (v h) (ε h)` for all `v ∈ V` and `h ∈ activeCoords V`. -/
theorem exists_signedPerm_of_hammingIso [IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard) :
    ∃ (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool),
      ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
        (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h) := by
  have hf_symm : ∀ u v : V,
      (diffSet (f.symm u).val (f.symm v).val).ncard = (diffSet u.val v.val).ncard := fun u v ↦ by
    have h := hf (f.symm u) (f.symm v); simpa only [Equiv.apply_symm_apply] using h.symm
  have hex_dir : ∀ (g : V ≃ V),
      (∀ u v : V, (diffSet (g u).val (g v).val).ncard = (diffSet u.val v.val).ncard) →
      ∀ h : activeCoords V, ∃ (k : activeCoords V) (b : Bool),
        ∀ {u : H → Bool} (hu : u ∈ carrier V h.val),
          (g ⟨flipCoord u h.val, hu.2.2⟩).val = flipCoord (g ⟨u, hu.1⟩).val k.val ∧
          (g ⟨u, hu.1⟩).val k.val = b := by
    intro g hg h
    obtain ⟨u₀, hu₀⟩ := nonempty_carrier_of_mem_activeCoords h.property
    obtain ⟨k, hk0, _, _⟩ := carrier_edge_const g hg h.val _ hu₀ hu₀ rfl
    have hk_act : k ∈ activeCoords V :=
      ⟨(g ⟨u₀, hu₀.1⟩).val, (g ⟨u₀, hu₀.1⟩).property,
        (g ⟨flipCoord u₀ h.val, hu₀.2.2⟩).val,
        (g ⟨flipCoord u₀ h.val, hu₀.2.2⟩).property, by rw [hk0, flipCoord_self]; simp⟩
    refine ⟨⟨k, hk_act⟩, (g ⟨u₀, hu₀.1⟩).val k, fun {u} hu ↦ ?_⟩
    obtain ⟨k', hk'0, hk'u, hbit⟩ := carrier_edge_const g hg h.val _ hu₀ hu rfl
    have hkk' : k' = k := by
      have hne : flipCoord (g ⟨u₀, hu₀.1⟩).val k' = flipCoord (g ⟨u₀, hu₀.1⟩).val k :=
        hk'0.symm.trans hk0
      by_contra hne'
      have := congrFun hne k'; simp [flipCoord_ne _ hne'] at this
    subst hkk'; exact ⟨hk'u, hbit.symm⟩
  let σ_fun : activeCoords V → activeCoords V := fun h ↦ (hex_dir f hf h).choose
  let ε : activeCoords V → Bool := fun h ↦ (hex_dir f hf h).choose_spec.choose
  have hσ_spec : ∀ (h : activeCoords V) {u : H → Bool} (hu : u ∈ carrier V h.val),
      (f ⟨flipCoord u h.val, hu.2.2⟩).val = flipCoord (f ⟨u, hu.1⟩).val (σ_fun h).val ∧
      (f ⟨u, hu.1⟩).val (σ_fun h).val = ε h :=
    fun h _ hu ↦ (hex_dir f hf h).choose_spec.choose_spec hu
  let τ_fun : activeCoords V → activeCoords V := fun h ↦ (hex_dir f.symm hf_symm h).choose
  have hτ_spec : ∀ (h : activeCoords V) {u : H → Bool} (hu : u ∈ carrier V h.val),
      (f.symm ⟨flipCoord u h.val, hu.2.2⟩).val = flipCoord (f.symm ⟨u, hu.1⟩).val (τ_fun h).val :=
    fun h _ hu ↦ ((hex_dir f.symm hf_symm h).choose_spec.choose_spec hu).1
  have h_inv_pair : ∀ (g g' : V ≃ V) (hg : ∀ x, g' (g x) = x)
      (φ ψ : activeCoords V → activeCoords V)
      (hφ : ∀ (h : activeCoords V) {u : H → Bool} (hu : u ∈ carrier V h.val),
        (g ⟨flipCoord u h.val, hu.2.2⟩).val = flipCoord (g ⟨u, hu.1⟩).val (φ h).val)
      (hψ : ∀ (h : activeCoords V) {u : H → Bool} (hu : u ∈ carrier V h.val),
        (g' ⟨flipCoord u h.val, hu.2.2⟩).val = flipCoord (g' ⟨u, hu.1⟩).val (ψ h).val),
      ∀ h : activeCoords V, ψ (φ h) = h := by
    intro g g' hg φ ψ hφ hψ h
    obtain ⟨u, hu⟩ := nonempty_carrier_of_mem_activeCoords h.property
    let a := g ⟨u, hu.1⟩; let b := g ⟨flipCoord u h.val, hu.2.2⟩
    have hba : b.val = flipCoord a.val (φ h).val := hφ h hu
    have hga : (g' a).val = u := congrArg Subtype.val (hg ⟨u, hu.1⟩)
    have hgb : (g' b).val = flipCoord u h.val :=
        congrArg Subtype.val (hg ⟨flipCoord u h.val, hu.2.2⟩)
    apply Subtype.ext
    cases ha : a.val (φ h).val
    · have ha_car : a.val ∈ carrier V (φ h).val := ⟨a.property, ha, hba ▸ b.property⟩
      have heq1 := hψ (φ h) ha_car
      have hb_sub : (⟨flipCoord a.val (φ h).val, ha_car.2.2⟩ : V) = b := Subtype.ext hba.symm
      rw [hb_sub, hgb, hga] at heq1
      by_contra hne
      have := congrFun heq1 h.val; simp [flipCoord_ne _ (Ne.symm hne)] at this
    · have hab : a.val = flipCoord b.val (φ h).val := by rw [hba, flipCoord_flipCoord]
      have hb_car : b.val ∈ carrier V (φ h).val :=
        ⟨b.property, by rw [hba, flipCoord_self, ha]; rfl, hab ▸ a.property⟩
      have heq1 := hψ (φ h) hb_car
      have ha_sub : (⟨flipCoord b.val (φ h).val, hb_car.2.2⟩ : V) = a := Subtype.ext hab.symm
      rw [ha_sub, hga, hgb] at heq1
      have heq2 : flipCoord u h.val = flipCoord u (ψ (φ h)).val := by
        rw [← flipCoord_flipCoord (flipCoord u h.val) (ψ (φ h)).val, ← heq1]
      by_contra hne
      have := congrFun heq2 h.val; simp [flipCoord_ne _ (Ne.symm hne)] at this
  let σ : activeCoords V ≃ activeCoords V :=
    ⟨σ_fun, τ_fun,
      h_inv_pair f f.symm f.symm_apply_apply σ_fun τ_fun
        (fun h _ hu ↦ (hσ_spec h hu).1) hτ_spec,
      h_inv_pair f.symm f f.apply_symm_apply τ_fun σ_fun
        hτ_spec (fun h _ hu ↦ (hσ_spec h hu).1)⟩
  refine ⟨σ, ε, fun v hv h ↦ ?_⟩
  obtain ⟨u₀, hu₀⟩ := nonempty_carrier_of_mem_activeCoords h.property
  have hstep : ∀ n : ℕ, ∀ (w : H → Bool) (hw : w ∈ V), (diffSet u₀ w).ncard = n →
      (f ⟨w, hw⟩).val (σ h).val = xor (w h.val) (ε h) := by
    intro n; induction n using Nat.strongRecOn with
    | ind n ih =>
      intro w hw hcard
      by_cases hwu : w = u₀
      · subst hwu; rw [hu₀.2.1, Bool.false_xor]; exact (hσ_spec h hu₀).2
      · obtain ⟨k, hkne, hw'⟩ := IsMedianCubeSet.exists_flip_mem hw hu₀.1 hwu
        have hpos : 0 < (diffSet w u₀).ncard :=
          (Set.ncard_pos (IsMedianCubeSet.finite_diffSet hw hu₀.1)).2 ⟨k, hkne⟩
        have hlt : (diffSet u₀ (flipCoord w k)).ncard < n := by
          rw [← hcard, diffSet_comm u₀, diffSet_flipCoord_of_mem hkne,
            Set.ncard_sdiff_singleton_of_mem hkne, diffSet_comm u₀]
          omega
        have hih := ih _ hlt (flipCoord w k) hw' rfl
        have hk_act : k ∈ activeCoords V :=
          ⟨w, hw, flipCoord w k, hw', by rw [flipCoord_self]; simp⟩
        have hσeq : (σ ⟨k, hk_act⟩).val = (σ_fun ⟨k, hk_act⟩).val := rfl
        have hflip_f : (f ⟨w, hw⟩).val =
            flipCoord (f ⟨flipCoord w k, hw'⟩).val (σ ⟨k, hk_act⟩).val := by
          rw [hσeq]
          cases hwk : w k
          · have hwc : w ∈ carrier V k := ⟨hw, hwk, hw'⟩
            have h1 := (hσ_spec ⟨k, hk_act⟩ hwc).1
            rw [h1, flipCoord_flipCoord]
          · have hw'c : flipCoord w k ∈ carrier V k :=
              ⟨hw', by rw [flipCoord_self, hwk]; rfl, by rwa [flipCoord_flipCoord]⟩
            have h1 := (hσ_spec ⟨k, hk_act⟩ hw'c).1
            simpa only [flipCoord_flipCoord] using h1
        rw [hflip_f]
        by_cases hkh : k = h.val
        · have hsub : (⟨k, hk_act⟩ : activeCoords V) = h := Subtype.ext hkh
          rw [hsub, flipCoord_self, hih]
          subst hkh; rw [flipCoord_self]; cases w h.val <;> cases ε h <;> rfl
        · have hne_σ : (σ h).val ≠ (σ ⟨k, hk_act⟩).val := fun heq ↦
            hkh (congrArg Subtype.val (σ.injective (Subtype.ext heq))).symm
          rw [flipCoord_ne _ hne_σ, hih, flipCoord_ne _ (Ne.symm hkh)]
  exact hstep _ v hv rfl

private lemma coord_eq_const_of_not_active {v₀ : H → Bool} (hv₀ : v₀ ∈ V)
    {k : H} (hk : k ∉ activeCoords V) (x : MedianCubeSpace V) :
    x.coord k = if v₀ k then 1 else 0 := by
  have hconst : ∀ v ∈ V, v k = v₀ k :=
    fun v hv ↦ by_contra fun hne ↦ hk ⟨v, hv, v₀, hv₀, hne⟩
  cases hv : v₀ k
  · exact ceil_eq_false_iff.1 ((hconst x.ceil x.ceil_mem).trans hv)
  · exact floor_eq_true_iff.1 ((hconst x.floor x.floor_mem).trans hv)

private noncomputable def ofSignedPerm
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    (x : MedianCubeSpace V) : MedianCubeSpace V where
  coord k := @dite _ (k ∈ activeCoords V) (Classical.propDecidable _)
    (fun hk ↦ let h := σ.symm ⟨k, hk⟩; if ε h then 1 - x.coord h.val else x.coord h.val)
    (fun _ ↦ x.coord k)
  coord_mem_Icc k := by
    by_cases hk : k ∈ activeCoords V
    · rw [dite_eq_left hk]; dsimp only
      split_ifs
      · have := x.coord_mem_Icc (σ.symm ⟨k, hk⟩).val
        exact ⟨by linarith [this.2], by linarith [this.1]⟩
      · exact x.coord_mem_Icc _
    · rw [dite_eq_right hk]; exact x.coord_mem_Icc k
  finite_fracSupp := by
    let g : H → H := fun h ↦ @dite _ (h ∈ activeCoords V) (Classical.propDecidable _)
      (fun hh ↦ (σ ⟨h, hh⟩).val) (fun _ ↦ h)
    refine (x.finite_fracSupp.image g).subset fun k hk ↦ ?_
    rw [mem_ofPred_eq] at hk
    by_cases hka : k ∈ activeCoords V
    · rw [dite_eq_left hka] at hk; dsimp only at hk
      refine ⟨(σ.symm ⟨k, hka⟩).val, ?_, ?_⟩
      · rw [mem_ofPred_eq]; split_ifs at hk
        · exact ⟨by linarith [hk.2], by linarith [hk.1]⟩
        · exact hk
      · dsimp only [g]; rw [dite_eq_left (σ.symm ⟨k, hka⟩).property]; simp
    · rw [dite_eq_right hka] at hk
      exact ⟨k, hk, by dsimp only [g]; rw [dite_eq_right hka]⟩
  rounding_mem r h0 h1 := by
    let r' : H → Bool := fun j ↦ @dite _ (j ∈ activeCoords V) (Classical.propDecidable _)
      (fun hj ↦ xor (r (σ ⟨j, hj⟩).val) (ε ⟨j, hj⟩)) (fun _ ↦ r j)
    have hr' : r' ∈ V := by
      refine x.rounding_mem r' (fun j hj0 ↦ ?_) (fun j hj1 ↦ ?_)
      · by_cases hja : j ∈ activeCoords V
        · dsimp only [r']; rw [dite_eq_left hja]
          have hsym : σ.symm ⟨(σ ⟨j, hja⟩).val, (σ ⟨j, hja⟩).property⟩ = ⟨j, hja⟩ := by
            simp
          cases hε : ε ⟨j, hja⟩
          · have hrk : r (σ ⟨j, hja⟩).val = false := h0 _ (by
              rw [dite_eq_left (σ ⟨j, hja⟩).property]; dsimp only; rw [hsym, hε]; simpa using hj0)
            rw [hrk]; rfl
          · have hrk : r (σ ⟨j, hja⟩).val = true := h1 _ (by
              rw [dite_eq_left (σ ⟨j, hja⟩).property]; dsimp only; rw [hsym, hε]; simp [hj0])
            rw [hrk]; rfl
        · dsimp only [r']; rw [dite_eq_right hja]
          exact h0 j (by rw [dite_eq_right hja]; exact hj0)
      · by_cases hja : j ∈ activeCoords V
        · dsimp only [r']; rw [dite_eq_left hja]
          have hsym : σ.symm ⟨(σ ⟨j, hja⟩).val, (σ ⟨j, hja⟩).property⟩ = ⟨j, hja⟩ := by
            simp
          cases hε : ε ⟨j, hja⟩
          · have hrk : r (σ ⟨j, hja⟩).val = true := h1 _ (by
              rw [dite_eq_left (σ ⟨j, hja⟩).property]; dsimp only; rw [hsym, hε]; simpa using hj1)
            rw [hrk]; rfl
          · have hrk : r (σ ⟨j, hja⟩).val = false := h0 _ (by
              rw [dite_eq_left (σ ⟨j, hja⟩).property]; dsimp only; rw [hsym, hε]; simp [hj1])
            rw [hrk]; rfl
        · dsimp only [r']; rw [dite_eq_right hja]
          exact h1 j (by rw [dite_eq_right hja]; exact hj1)
    have hreq : r = (f ⟨r', hr'⟩).val := funext fun k ↦ by
      by_cases hka : k ∈ activeCoords V
      · let h := σ.symm ⟨k, hka⟩
        have hσh : (σ h).val = k := congrArg Subtype.val (σ.apply_symm_apply ⟨k, hka⟩)
        have hf_eq := hspec r' hr' h
        rw [hσh] at hf_eq; rw [hf_eq]; dsimp only [r']; rw [dite_eq_left h.property, hσh]
        cases r k <;> cases ε h <;> rfl
      · have hconst : (f ⟨r', hr'⟩).val k = x.floor k := by
          by_contra hne; exact hka ⟨_, (f ⟨r', hr'⟩).property, x.floor, x.floor_mem, hne⟩
        rw [hconst]
        have hxk := coord_eq_const_of_not_active x.floor_mem hka x
        cases hfl : x.floor k
        · rw [hfl] at hxk; exact h0 k (by rw [dite_eq_right hka]; exact hxk)
        · rw [hfl] at hxk; exact h1 k (by rw [dite_eq_right hka]; exact hxk)
    exact hreq ▸ (f ⟨r', hr'⟩).property

private lemma ofSignedPerm_coord_of_mem
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    (x : MedianCubeSpace V) {k : H} (hk : k ∈ activeCoords V) :
    (ofSignedPerm f σ ε hspec x).coord k =
      if ε (σ.symm ⟨k, hk⟩) then 1 - x.coord (σ.symm ⟨k, hk⟩).val
      else x.coord (σ.symm ⟨k, hk⟩).val :=
  dite_eq_left hk

private lemma ofSignedPerm_coord_of_not_mem
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    (x : MedianCubeSpace V) {k : H} (hk : k ∉ activeCoords V) :
    (ofSignedPerm f σ ε hspec x).coord k = x.coord k :=
  dite_eq_right hk

private lemma ofSignedPerm_inSameCube
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    {x y : MedianCubeSpace V} (hxy : InSameCube x y) :
    InSameCube (ofSignedPerm f σ ε hspec x) (ofSignedPerm f σ ε hspec y) := by
  intro r h0 h1
  let r' : H → Bool := fun j ↦ @dite _ (j ∈ activeCoords V) (Classical.propDecidable _)
    (fun hj ↦ xor (r (σ ⟨j, hj⟩).val) (ε ⟨j, hj⟩)) (fun _ ↦ r j)
  have hr' : r' ∈ V := by
    refine hxy r' (fun j hj0x hj0y ↦ ?_) (fun j hj1x hj1y ↦ ?_)
    · by_cases hja : j ∈ activeCoords V
      · dsimp only [r']; rw [dite_eq_left hja]
        have hsym : σ.symm ⟨(σ ⟨j, hja⟩).val, (σ ⟨j, hja⟩).property⟩ = ⟨j, hja⟩ := by simp
        cases hε : ε ⟨j, hja⟩
        · have hrk : r (σ ⟨j, hja⟩).val = false := h0 _
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simpa using hj0x)
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simpa using hj0y)
          rw [hrk]; rfl
        · have hrk : r (σ ⟨j, hja⟩).val = true := h1 _
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simp [hj0x])
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simp [hj0y])
          rw [hrk]; rfl
      · dsimp only [r']; rw [dite_eq_right hja]
        exact h0 j (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hja]; exact hj0x)
          (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hja]; exact hj0y)
    · by_cases hja : j ∈ activeCoords V
      · dsimp only [r']; rw [dite_eq_left hja]
        have hsym : σ.symm ⟨(σ ⟨j, hja⟩).val, (σ ⟨j, hja⟩).property⟩ = ⟨j, hja⟩ := by simp
        cases hε : ε ⟨j, hja⟩
        · have hrk : r (σ ⟨j, hja⟩).val = true := h1 _
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simpa using hj1x)
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simpa using hj1y)
          rw [hrk]; rfl
        · have hrk : r (σ ⟨j, hja⟩).val = false := h0 _
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simp [hj1x])
            (by rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨j, hja⟩).property, hsym, hε]
                simp [hj1y])
          rw [hrk]; rfl
      · dsimp only [r']; rw [dite_eq_right hja]
        exact h1 j (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hja]; exact hj1x)
          (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hja]; exact hj1y)
  have hreq : r = (f ⟨r', hr'⟩).val := funext fun k ↦ by
    by_cases hka : k ∈ activeCoords V
    · let h := σ.symm ⟨k, hka⟩
      have hσh : (σ h).val = k := congrArg Subtype.val (σ.apply_symm_apply ⟨k, hka⟩)
      have hf_eq := hspec r' hr' h
      rw [hσh] at hf_eq; rw [hf_eq]; dsimp only [r']; rw [dite_eq_left h.property, hσh]
      cases r k <;> cases ε h <;> rfl
    · have hconst : (f ⟨r', hr'⟩).val k = x.floor k := by
        by_contra hne; exact hka ⟨_, (f ⟨r', hr'⟩).property, x.floor, x.floor_mem, hne⟩
      rw [hconst]
      have hxk := coord_eq_const_of_not_active x.floor_mem hka x
      have hyk := coord_eq_const_of_not_active x.floor_mem hka y
      cases hfl : x.floor k
      · rw [hfl] at hxk hyk
        exact h0 k (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka]; exact hxk)
          (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka]; exact hyk)
      · rw [hfl] at hxk hyk
        exact h1 k (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka]; exact hxk)
          (by rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka]; exact hyk)
  exact hreq ▸ (f ⟨r', hr'⟩).property

private lemma ofSignedPerm_l2Dist
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    (x y : MedianCubeSpace V) :
    l2Dist (ofSignedPerm f σ ε hspec x) (ofSignedPerm f σ ε hspec y) = l2Dist x y := by
  let e : H ≃ H :=
    { toFun := fun h ↦ @dite _ (h ∈ activeCoords V) (Classical.propDecidable _)
        (fun hh ↦ (σ ⟨h, hh⟩).val) (fun _ ↦ h)
      invFun := fun k ↦ @dite _ (k ∈ activeCoords V) (Classical.propDecidable _)
        (fun hk ↦ (σ.symm ⟨k, hk⟩).val) (fun _ ↦ k)
      left_inv := fun h ↦ by
        dsimp only; by_cases hh : h ∈ activeCoords V
        · rw [dite_eq_left hh, dite_eq_left (σ ⟨h, hh⟩).property]; simp
        · rw [dite_eq_right hh, dite_eq_right hh]
      right_inv := fun k ↦ by
        dsimp only; by_cases hk : k ∈ activeCoords V
        · rw [dite_eq_left hk, dite_eq_left (σ.symm ⟨k, hk⟩).property]; simp
        · rw [dite_eq_right hk, dite_eq_right hk] }
  refine congrArg Real.sqrt ?_
  rw [← finsum_comp_equiv e]
  refine finsum_congr fun h ↦ ?_
  by_cases hh : h ∈ activeCoords V
  · have heh : e h = (σ ⟨h, hh⟩).val := dite_eq_left hh
    rw [heh, ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨h, hh⟩).property,
      ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨h, hh⟩).property]
    have hsym : σ.symm ⟨(σ ⟨h, hh⟩).val, (σ ⟨h, hh⟩).property⟩ = ⟨h, hh⟩ := by simp
    rw [hsym]; cases ε ⟨h, hh⟩ <;> simp; ring
  · have heh : e h = h := dite_eq_right hh
    rw [heh, ofSignedPerm_coord_of_not_mem _ _ _ _ _ hh,
      ofSignedPerm_coord_of_not_mem _ _ _ _ _ hh]

private lemma ofSignedPerm_dist_le [IsMedianCubeSet V]
    (f : V ≃ V) (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h))
    (x y : MedianCubeSpace V) :
    dist (ofSignedPerm f σ ε hspec x) (ofSignedPerm f σ ε hspec y) ≤ dist x y := by
  let F := ofSignedPerm f σ ε hspec
  refine le_dist_of_forall_chainLength fun l hl ↦ ?_
  have hmap : ∀ {a b : MedianCubeSpace V} {zs}, IsCubeChain a b zs →
      IsCubeChain (F a) (F b) (zs.map F) ∧
        chainLength (F a) (F b) (zs.map F) = chainLength a b zs := by
    intro a b zs; induction zs generalizing a with
    | nil => exact fun hab ↦ ⟨ofSignedPerm_inSameCube f σ ε hspec hab,
        ofSignedPerm_l2Dist f σ ε hspec a b⟩
    | cons _ _ ih =>
      rintro ⟨h1, h2⟩; obtain ⟨hc, hcl⟩ := ih h2
      exact ⟨⟨ofSignedPerm_inSameCube f σ ε hspec h1, hc⟩, by
        simp only [List.map_cons, chainLength_cons, hcl]; rw [ofSignedPerm_l2Dist]⟩
  obtain ⟨hc, hcl⟩ := hmap hl; exact (dist_le_chainLength hc).trans_eq hcl

/-- Uniqueness of the signed permutation `(σ, ε)` realizing a Hamming isometry `f : V ≃ V`. -/
theorem signedPerm_unique [IsMedianCubeSet V]
    (f : V ≃ V) (σ₁ σ₂ : activeCoords V ≃ activeCoords V)
    (ε₁ ε₂ : activeCoords V → Bool)
    (h₁ : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ₁ h).val = xor (v h.val) (ε₁ h))
    (h₂ : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ₂ h).val = xor (v h.val) (ε₂ h)) :
    σ₁ = σ₂ ∧ ε₁ = ε₂ := by
  have hσ : σ₁ = σ₂ := by
    ext h; by_contra hne
    obtain ⟨u, hu⟩ := nonempty_carrier_of_mem_activeCoords h.property
    have hdiff1 :
        (f ⟨flipCoord u h.val, hu.2.2⟩).val (σ₁ h).val ≠ (f ⟨u, hu.1⟩).val (σ₁ h).val := by
      rw [h₁ _ hu.2.2 h, h₁ _ hu.1 h, flipCoord_self, hu.2.1]; cases ε₁ h <;> decide
    let h' := σ₂.symm (σ₁ h)
    have hh'ne : h' ≠ h := fun heq ↦ hne (congrArg Subtype.val
      (by simpa [h'] using congrArg σ₂ heq))
    have hσ2h' : (σ₂ h').val = (σ₁ h).val :=
      congrArg Subtype.val (σ₂.apply_symm_apply (σ₁ h))
    have hsame :
        (f ⟨flipCoord u h.val, hu.2.2⟩).val (σ₁ h).val = (f ⟨u, hu.1⟩).val (σ₁ h).val := by
      rw [← hσ2h', h₂ _ hu.2.2 h', h₂ _ hu.1 h',
        flipCoord_ne _ (fun heq ↦ hh'ne (Subtype.ext heq))]
    exact hdiff1 hsame
  refine ⟨hσ, funext fun h ↦ ?_⟩
  subst hσ
  obtain ⟨u, hu⟩ := nonempty_carrier_of_mem_activeCoords h.property
  have h12 : xor (u h.val) (ε₁ h) = xor (u h.val) (ε₂ h) :=
    (h₁ u hu.1 h).symm.trans (h₂ u hu.1 h)
  rw [hu.2.1] at h12; simpa using h12

/-- The canonical global isometry `MedianCubeSpace V ≃ᵢ MedianCubeSpace V` extending a
Hamming-distance-preserving vertex bijection `f : V ≃ V`. -/
noncomputable def cubeIsoOfVertexIso [IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard) :
    MedianCubeSpace V ≃ᵢ MedianCubeSpace V := by
  let σ := (exists_signedPerm_of_hammingIso f hf).choose
  let ε := (exists_signedPerm_of_hammingIso f hf).choose_spec.choose
  have hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h) :=
    (exists_signedPerm_of_hammingIso f hf).choose_spec.choose_spec
  let σ' := σ.symm
  let ε' : activeCoords V → Bool := fun k ↦ ε (σ.symm k)
  have hspec' : ∀ (v : H → Bool) (hv : v ∈ V) (k : activeCoords V),
      (f.symm ⟨v, hv⟩).val (σ' k).val = xor (v k.val) (ε' k) := by
    intro v hv k
    have heq := hspec (f.symm ⟨v, hv⟩).val (f.symm ⟨v, hv⟩).property (σ.symm k)
    have hfv : f ⟨(f.symm ⟨v, hv⟩).val, (f.symm ⟨v, hv⟩).property⟩ = ⟨v, hv⟩ :=
      f.apply_symm_apply ⟨v, hv⟩
    rw [hfv, σ.apply_symm_apply] at heq
    change (f.symm ⟨v, hv⟩).val (σ.symm k).val = xor (v k.val) (ε (σ.symm k))
    have hvk : v k.val = xor ((f.symm ⟨v, hv⟩).val (σ.symm k).val) (ε (σ.symm k)) := heq
    rw [hvk]; cases (f.symm ⟨v, hv⟩).val (σ.symm k).val <;> cases ε (σ.symm k) <;> rfl
  have hleft (x : MedianCubeSpace V) :
      ofSignedPerm f.symm σ' ε' hspec' (ofSignedPerm f σ ε hspec x) = x := by
    ext k; by_cases hk : k ∈ activeCoords V
    · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk]
      dsimp only [σ', ε']; simp only [Equiv.symm_symm]
      rw [ofSignedPerm_coord_of_mem _ _ _ _ _ (σ ⟨k, hk⟩).property]
      have hsym : σ.symm ⟨(σ ⟨k, hk⟩).val, (σ ⟨k, hk⟩).property⟩ = ⟨k, hk⟩ := by simp
      rw [hsym]; cases ε ⟨k, hk⟩ <;> simp
    · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk,
        ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]
  have hright (x : MedianCubeSpace V) :
      ofSignedPerm f σ ε hspec (ofSignedPerm f.symm σ' ε' hspec' x) = x := by
    ext k; by_cases hk : k ∈ activeCoords V
    · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk,
        ofSignedPerm_coord_of_mem _ _ _ _ _ (σ.symm ⟨k, hk⟩).property]
      dsimp only [σ', ε']; simp only [Equiv.symm_symm]
      have hsym : σ ⟨(σ.symm ⟨k, hk⟩).val, (σ.symm ⟨k, hk⟩).property⟩ = ⟨k, hk⟩ := by simp
      rw [hsym]; cases ε (σ.symm ⟨k, hk⟩) <;> simp
    · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk,
        ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]
  refine ⟨⟨ofSignedPerm f σ ε hspec, ofSignedPerm f.symm σ' ε' hspec', hleft, hright⟩,
    Isometry.of_dist_eq fun x y ↦ le_antisymm (ofSignedPerm_dist_le f σ ε hspec x y) ?_⟩
  have hrev := ofSignedPerm_dist_le f.symm σ' ε' hspec'
    (ofSignedPerm f σ ε hspec x) (ofSignedPerm f σ ε hspec y)
  rwa [hleft x, hleft y] at hrev

private lemma cubeIsoOfVertexIso_eq_ofSignedPerm [IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard)
    (σ : activeCoords V ≃ activeCoords V) (ε : activeCoords V → Bool)
    (hspec : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      (f ⟨v, hv⟩).val (σ h).val = xor (v h.val) (ε h)) (x : MedianCubeSpace V) :
    cubeIsoOfVertexIso f hf x = ofSignedPerm f σ ε hspec x := by
  have ⟨hσ, hε⟩ := signedPerm_unique f
    (exists_signedPerm_of_hammingIso f hf).choose σ
    (exists_signedPerm_of_hammingIso f hf).choose_spec.choose ε
    (exists_signedPerm_of_hammingIso f hf).choose_spec.choose_spec hspec
  ext k
  change (ofSignedPerm f (exists_signedPerm_of_hammingIso f hf).choose
    (exists_signedPerm_of_hammingIso f hf).choose_spec.choose
    (exists_signedPerm_of_hammingIso f hf).choose_spec.choose_spec x).coord k =
    (ofSignedPerm f σ ε hspec x).coord k
  by_cases hk : k ∈ activeCoords V
  · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk, ofSignedPerm_coord_of_mem _ _ _ _ _ hk]
    have h1 :
        (exists_signedPerm_of_hammingIso f hf).choose.symm ⟨k, hk⟩ = σ.symm ⟨k, hk⟩ :=
      congrArg (fun e : activeCoords V ≃ activeCoords V ↦ e.symm ⟨k, hk⟩) hσ
    have h2 : (exists_signedPerm_of_hammingIso f hf).choose_spec.choose
        ((exists_signedPerm_of_hammingIso f hf).choose.symm ⟨k, hk⟩) =
        ε (σ.symm ⟨k, hk⟩) := by
      rw [h1, hε]
    rw [h2, h1]
  · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk, ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]

/-- `cubeIsoOfVertexIso f hf` restricts on vertices to `f`. -/
@[simp] theorem cubeIsoOfVertexIso_vertex [IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard)
    {v : H → Bool} (hv : v ∈ V) :
    cubeIsoOfVertexIso f hf (vertex hv) = vertex (f ⟨v, hv⟩).property := by
  obtain ⟨σ, ε, hspec⟩ := exists_signedPerm_of_hammingIso f hf
  rw [cubeIsoOfVertexIso_eq_ofSignedPerm f hf σ ε hspec]
  ext k; by_cases hk : k ∈ activeCoords V
  · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk]; simp only [vertex_coord]
    let h := σ.symm ⟨k, hk⟩
    have hσh : (σ h).val = k := congrArg Subtype.val (σ.apply_symm_apply ⟨k, hk⟩)
    have hf_eq := hspec v hv h; rw [hσh] at hf_eq
    rw [hf_eq]; cases v h.val <;> cases ε h <;> norm_num
  · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]; simp only [vertex_coord]
    have hconst : (f ⟨v, hv⟩).val k = v k := by
      by_contra hne; exact hk ⟨_, (f ⟨v, hv⟩).property, v, hv, hne⟩
    rw [hconst]

/-- `cubeIsoOfVertexIso f hf` carries every vertex rounding of `x` to a vertex rounding of
`cubeIsoOfVertexIso f hf x`. -/
theorem cubeIsoOfVertexIso_rounding [IsMedianCubeSet V] (f : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard)
    {x : MedianCubeSpace V} {v : H → Bool} (hv : v ∈ V)
    (h0 : ∀ h, x.coord h = 0 → v h = false) (h1 : ∀ h, x.coord h = 1 → v h = true) :
    (∀ k, (cubeIsoOfVertexIso f hf x).coord k = 0 → (f ⟨v, hv⟩).val k = false) ∧
    (∀ k, (cubeIsoOfVertexIso f hf x).coord k = 1 → (f ⟨v, hv⟩).val k = true) := by
  obtain ⟨σ, ε, hspec⟩ := exists_signedPerm_of_hammingIso f hf
  rw [cubeIsoOfVertexIso_eq_ofSignedPerm f hf σ ε hspec]
  constructor <;> intro k hk
  · by_cases hka : k ∈ activeCoords V
    · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hka] at hk
      let h := σ.symm ⟨k, hka⟩
      have hσh : (σ h).val = k := congrArg Subtype.val (σ.apply_symm_apply ⟨k, hka⟩)
      have hf_eq := hspec v hv h; rw [hσh] at hf_eq; rw [hf_eq]
      cases hε : ε h
      · rw [hε] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
        rw [h0 h.val hk]; rfl
      · rw [hε] at hk; simp only [↓reduceIte] at hk
        rw [h1 h.val (by linarith)]; rfl
    · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka] at hk
      have hconst : (f ⟨v, hv⟩).val k = v k := by
        by_contra hne; exact hka ⟨_, (f ⟨v, hv⟩).property, v, hv, hne⟩
      rw [hconst]; exact h0 k hk
  · by_cases hka : k ∈ activeCoords V
    · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hka] at hk
      let h := σ.symm ⟨k, hka⟩
      have hσh : (σ h).val = k := congrArg Subtype.val (σ.apply_symm_apply ⟨k, hka⟩)
      have hf_eq := hspec v hv h; rw [hσh] at hf_eq; rw [hf_eq]
      cases hε : ε h
      · rw [hε] at hk; simp only [Bool.false_eq_true, ↓reduceIte] at hk
        rw [h1 h.val hk]; rfl
      · rw [hε] at hk; simp only [↓reduceIte] at hk
        rw [h0 h.val (by linarith)]; rfl
    · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hka] at hk
      have hconst : (f ⟨v, hv⟩).val k = v k := by
        by_contra hne; exact hka ⟨_, (f ⟨v, hv⟩).property, v, hv, hne⟩
      rw [hconst]; exact h1 k hk

/-- Functoriality on the identity bijection. -/
@[simp] theorem cubeIsoOfVertexIso_refl [IsMedianCubeSet V] :
    cubeIsoOfVertexIso (Equiv.refl V) (fun _ _ ↦ rfl) =
      IsometryEquiv.refl (MedianCubeSpace V) := by
  ext x k
  have hrefl : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      ((Equiv.refl V) ⟨v, hv⟩).val ((Equiv.refl (activeCoords V)) h).val = xor (v h.val) false :=
    fun v _ h ↦ (Bool.xor_false (v h.val)).symm
  rw [cubeIsoOfVertexIso_eq_ofSignedPerm (Equiv.refl V) (fun _ _ ↦ rfl)
    (Equiv.refl _) (fun _ ↦ false) hrefl]
  by_cases hk : k ∈ activeCoords V
  · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk]; simp; rfl
  · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]; rfl

/-- Functoriality on composition of Hamming-preserving vertex bijections. -/
theorem cubeIsoOfVertexIso_trans [IsMedianCubeSet V] (f g : V ≃ V)
    (hf : ∀ u v : V, (diffSet (f u).val (f v).val).ncard = (diffSet u.val v.val).ncard)
    (hg : ∀ u v : V, (diffSet (g u).val (g v).val).ncard = (diffSet u.val v.val).ncard) :
    cubeIsoOfVertexIso (f.trans g) (fun u v ↦ (hg (f u) (f v)).trans (hf u v)) =
      (cubeIsoOfVertexIso f hf).trans (cubeIsoOfVertexIso g hg) := by
  obtain ⟨σ₁, ε₁, h₁⟩ := exists_signedPerm_of_hammingIso f hf
  obtain ⟨σ₂, ε₂, h₂⟩ := exists_signedPerm_of_hammingIso g hg
  have h12 : ∀ (v : H → Bool) (hv : v ∈ V) (h : activeCoords V),
      ((f.trans g) ⟨v, hv⟩).val ((σ₁.trans σ₂) h).val =
        xor (v h.val) (xor (ε₁ h) (ε₂ (σ₁ h))) := by
    intro v hv h
    have h2 := h₂ (f ⟨v, hv⟩).val (f ⟨v, hv⟩).property (σ₁ h)
    rw [h₁ v hv h] at h2
    change (g (f ⟨v, hv⟩)).val (σ₂ (σ₁ h)).val = _
    simpa only [Bool.xor_assoc] using h2
  ext x k
  change (cubeIsoOfVertexIso (f.trans g)
    (fun u v ↦ (hg (f u) (f v)).trans (hf u v)) x).coord k =
    (cubeIsoOfVertexIso g hg (cubeIsoOfVertexIso f hf x)).coord k
  rw [cubeIsoOfVertexIso_eq_ofSignedPerm (f.trans g)
      (fun u v ↦ (hg (f u) (f v)).trans (hf u v)) (σ₁.trans σ₂)
      (fun h ↦ xor (ε₁ h) (ε₂ (σ₁ h))) h12,
    cubeIsoOfVertexIso_eq_ofSignedPerm g hg σ₂ ε₂ h₂,
    cubeIsoOfVertexIso_eq_ofSignedPerm f hf σ₁ ε₁ h₁]
  by_cases hk : k ∈ activeCoords V
  · rw [ofSignedPerm_coord_of_mem _ _ _ _ _ hk, ofSignedPerm_coord_of_mem _ _ _ _ _ hk,
      ofSignedPerm_coord_of_mem _ _ _ _ _ (σ₂.symm ⟨k, hk⟩).property]
    change (if xor (ε₁ (σ₁.symm (σ₂.symm ⟨k, hk⟩)))
        (ε₂ (σ₁ (σ₁.symm (σ₂.symm ⟨k, hk⟩))))
      then _ else _) = _
    rw [Equiv.apply_symm_apply]
    cases ε₁ (σ₁.symm (σ₂.symm ⟨k, hk⟩)) <;>
      cases ε₂ (σ₂.symm ⟨k, hk⟩) <;> simp
  · rw [ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk, ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk,
      ofSignedPerm_coord_of_not_mem _ _ _ _ _ hk]

end Rigidity
end MedianCubeSpace

/-! ### 2. Countability and $\mathrm{CAT}(0)$ Group Action Theorem -/

section GroupAction
universe u
variable {H : Type u} {V : Set (H → Bool)}

/-- Every nonempty locally finite median cube set is countable (as a countable union of finite
Hamming balls around any basepoint). -/
theorem countable_of_isLocallyFiniteCubeSet [IsMedianCubeSet V] [IsLocallyFiniteCubeSet V]
    (hV : V.Nonempty) : V.Countable := by
  obtain ⟨v₀, hv₀⟩ := hV
  let B : ℕ → Set (H → Bool) := fun n ↦ {v ∈ V | (diffSet v₀ v).ncard ≤ n}
  have hB_fin : ∀ n, (B n).Finite := by
    intro n; induction n with
    | zero =>
      refine (Set.finite_singleton v₀).subset fun v hv ↦ ?_
      have h0 : (diffSet v₀ v).ncard = 0 := Nat.le_zero.1 hv.2
      exact (diffSet_eq_empty_iff.1
        ((Set.ncard_eq_zero (IsMedianCubeSet.finite_diffSet hv₀ hv.1)).1 h0)).symm
    | succ k ih =>
      have hsub :
          B (k + 1) ⊆ B k ∪ ⋃ u ∈ B k, {v ∈ V | ∃ h : H, v = flipCoord u h} := by
        intro v hv
        by_cases hle : (diffSet v₀ v).ncard ≤ k
        · exact Or.inl ⟨hv.1, hle⟩
        · have hne : v ≠ v₀ :=
            fun heq ↦ hle (by rw [heq, diffSet_self, Set.ncard_empty]; omega)
          obtain ⟨h, hh, hfl⟩ := IsMedianCubeSet.exists_flip_mem hv.1 hv₀ hne
          have hcard : (diffSet v₀ (flipCoord v h)).ncard = (diffSet v₀ v).ncard - 1 := by
            rw [diffSet_comm v₀, diffSet_flipCoord_of_mem hh,
              Set.ncard_sdiff_singleton_of_mem hh, diffSet_comm]
          have hmem : flipCoord v h ∈ B k := ⟨hfl, by have := hv.2; omega⟩
          exact Or.inr (mem_biUnion hmem ⟨hv.1, h, (flipCoord_flipCoord v h).symm⟩)
      refine (ih.union (ih.biUnion fun u hu ↦ ?_)).subset hsub
      refine ((IsLocallyFiniteCubeSet.finite_flip_mem hu.1).image (flipCoord u)).subset ?_
      rintro v ⟨hvV, h, rfl⟩; exact ⟨h, hvV, rfl⟩
  have hcov : V ⊆ ⋃ n : ℕ, B n :=
    fun v hv ↦ mem_iUnion.2 ⟨(diffSet v₀ v).ncard, hv, le_rfl⟩
  exact (Set.countable_iUnion fun n ↦ (hB_fin n).countable).mono hcov

/-- The set of active hyperplanes of a locally finite median cube set is countable. -/
theorem countable_activeCoords_of_isLocallyFiniteCubeSet [IsMedianCubeSet V]
    [IsLocallyFiniteCubeSet V] : (activeCoords V).Countable := by
  rcases V.eq_empty_or_nonempty with rfl | hne
  · simp [activeCoords_def]
  · have hsub : activeCoords V ⊆ ⋃ u ∈ V, {h : H | flipCoord u h ∈ V} := fun h hh ↦ by
      obtain ⟨u, hu⟩ := nonempty_carrier_of_mem_activeCoords hh
      exact mem_biUnion hu.1 hu.2.2
    exact ((countable_of_isLocallyFiniteCubeSet hne).biUnion fun _ hu ↦
      (IsLocallyFiniteCubeSet.finite_flip_mem hu).countable).mono hsub

private lemma isCATZeroGroup_of_medianCubeAction_type0 {G : Type*} [Group G] {H₀ : Type}
    {V₀ : Set (H₀ → Bool)} [IsMedianCubeSet V₀] [IsLocallyFiniteCubeSet V₀]
    (hV₀ : V₀.Nonempty) [MulAction G V₀]
    (hiso : ∀ (g : G) (u v : V₀),
      (diffSet (g • u).val (g • v).val).ncard = (diffSet u.val v.val).ncard)
    (hstab : ∀ v : V₀, {g : G | g • v = v}.Finite)
    (hcocmp : ∃ F : Set V₀, F.Finite ∧ ∀ v : V₀, ∃ g : G, g • v ∈ F) :
    TauCeti.IsCATZeroGroup G := by
  obtain ⟨v₀, hv₀⟩ := hV₀
  let X := MedianCubeSpace V₀
  have hneX : Nonempty X := ⟨MedianCubeSpace.vertex hv₀⟩
  let act (g : G) : X ≃ᵢ X := MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm g) (hiso g)
  let mulAct : MulAction G X :=
    { smul := fun g x ↦ act g x
      one_smul := fun x ↦ by
        have hperm : (MulAction.toPerm (1 : G) : Equiv.Perm V₀) = Equiv.refl V₀ :=
          Equiv.ext fun v ↦ one_smul G v
        change MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm (1 : G)) (hiso 1) x = x
        have h1 : MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm (1 : G)) (hiso 1) =
            MedianCubeSpace.cubeIsoOfVertexIso (Equiv.refl V₀) (fun _ _ ↦ rfl) := by
          congr 1
        rw [h1, MedianCubeSpace.cubeIsoOfVertexIso_refl]; rfl
      mul_smul := fun g₁ g₂ x ↦ by
        have hperm : (MulAction.toPerm (g₁ * g₂) : Equiv.Perm V₀) =
            (MulAction.toPerm g₂).trans (MulAction.toPerm g₁) :=
          Equiv.ext fun v ↦ mul_smul g₁ g₂ v
        change MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm (g₁ * g₂)) _ x =
          MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm g₁) (hiso g₁)
            (MedianCubeSpace.cubeIsoOfVertexIso (MulAction.toPerm g₂) (hiso g₂) x)
        have h1 : MedianCubeSpace.cubeIsoOfVertexIso
              (MulAction.toPerm (g₁ * g₂)) (hiso (g₁ * g₂)) =
            MedianCubeSpace.cubeIsoOfVertexIso
              ((MulAction.toPerm g₂).trans (MulAction.toPerm g₁))
              (fun u v ↦ (hiso g₁ _ _).trans (hiso g₂ u v)) := by congr 1
        rw [h1, MedianCubeSpace.cubeIsoOfVertexIso_trans _ _ (hiso g₂) (hiso g₁)]; rfl }
  have hisoAct : IsIsometricSMul G X := ⟨fun g ↦ (act g).isometry⟩
  have hpropAct : ProperlyDiscontinuousSMul G X := by
    refine ⟨fun {K₁ K₂} hK₁ hK₂ ↦ ?_⟩
    obtain ⟨R₁, hR₁⟩ := hK₁.isBounded.subset_closedBall (MedianCubeSpace.vertex hv₀)
    obtain ⟨R₂, hR₂⟩ := hK₂.isBounded.subset_closedBall (MedianCubeSpace.vertex hv₀)
    obtain ⟨F₁, hF₁V, hF₁_fin, _, hcov₁⟩ :=
      MedianCubeSpace.exists_finite_hull_covering_closedBall (MedianCubeSpace.vertex hv₀) R₁
    obtain ⟨F₂, hF₂V, hF₂_fin, _, hcov₂⟩ :=
      MedianCubeSpace.exists_finite_hull_covering_closedBall (MedianCubeSpace.vertex hv₀) R₂
    let C₁ : Set V₀ := {v : V₀ | v.val ∈ hull V₀ F₁}
    let C₂ : Set V₀ := {v : V₀ | v.val ∈ hull V₀ F₂}
    have hC₁_fin : C₁.Finite :=
      (finite_hull hF₁V hF₁_fin).preimage (Subtype.val_injective.injOn)
    have hC₂_fin : C₂.Finite :=
      (finite_hull hF₂V hF₂_fin).preimage (Subtype.val_injective.injOn)
    have hfin_pair : ∀ (u w : V₀), {g : G | g • u = w}.Finite := by
      intro u w
      rcases ({g : G | g • u = w}).eq_empty_or_nonempty with hemp | ⟨g₀, hg₀⟩
      · rw [hemp]; exact Set.finite_empty
      · refine ((hstab u).image (fun h ↦ g₀ * h)).subset fun g hg ↦ ?_
        refine ⟨g₀⁻¹ * g, ?_, mul_inv_cancel_left g₀ g⟩
        rw [mem_ofPred_eq, mul_smul, hg, ← hg₀, inv_smul_smul]
    have hsub : {g : G | ((fun x : X ↦ g • x) '' K₁ ∩ K₂).Nonempty} ⊆
        ⋃ u ∈ C₁, ⋃ w ∈ C₂, {g : G | g • u = w} := by
      intro g hg
      obtain ⟨y, ⟨x, hx₁, rfl⟩, hx₂⟩ := hg
      obtain ⟨x₁, hx₁eq⟩ := hcov₁ (hR₁ hx₁)
      obtain ⟨y₂, hy₂eq⟩ := hcov₂ (hR₂ hx₂)
      dsimp only at hy₂eq
      have hx_round_mem : x.round ∈ hull V₀ F₁ := by
        rw [← hx₁eq]; exact x₁.round_mem
      let u : V₀ := ⟨x.round, x.round_mem⟩
      have hgu_round := MedianCubeSpace.cubeIsoOfVertexIso_rounding
        (MulAction.toPerm g) (hiso g) u.property
        (fun _ h0 ↦ MedianCubeSpace.round_eq_false_iff.2 (by rw [h0]; norm_num))
        (fun _ h1 ↦ MedianCubeSpace.round_eq_true_iff.2 (by rw [h1]; norm_num))
      have hgu_mem : (g • u).val ∈ hull V₀ F₂ := by
        refine y₂.rounding_mem (g • u).val (fun h h0 ↦ hgu_round.1 h ?_)
          (fun h h1 ↦ hgu_round.2 h ?_)
        · change (g • x).coord h = 0; rw [← hy₂eq]; exact h0
        · change (g • x).coord h = 1; rw [← hy₂eq]; exact h1
      exact mem_biUnion hx_round_mem (mem_biUnion hgu_mem rfl)
    exact (hC₁_fin.biUnion fun u _ ↦ hC₂_fin.biUnion fun w _ ↦ hfin_pair u w).subset hsub
  obtain ⟨F, hF_fin, hF_cov⟩ := hcocmp
  let S : Set (H₀ → Bool) := ⋃ v ∈ F, MedianCubeSpace.starVerts V₀ v.val
  have hS_sub : S ⊆ V₀ := iUnion₂_subset fun v _ ↦ MedianCubeSpace.starVerts_subset V₀ v.val
  have hS_fin : S.Finite := hF_fin.biUnion fun v _ ↦ MedianCubeSpace.finite_starVerts v.property
  obtain ⟨g₀, hg₀⟩ := hF_cov ⟨v₀, hv₀⟩
  have hS_ne : S.Nonempty :=
    ⟨(g₀ • (⟨v₀, hv₀⟩ : V₀)).val,
      mem_biUnion hg₀
        (MedianCubeSpace.self_mem_starVerts (g₀ • (⟨v₀, hv₀⟩ : V₀)).property)⟩
  have hC_med : IsMedianCubeSet (hull V₀ S) := IsMedianCubeSet.hull S
  have hC_fin : (hull V₀ S).Finite := finite_hull hS_sub hS_fin
  have hC_ne : (hull V₀ S).Nonempty := hS_ne.mono (subset_hull hS_sub)
  have hcompC : CompactSpace (MedianCubeSpace (hull V₀ S)) :=
    MedianCubeSpace.compactSpace_of_finite hC_fin
  have hisoC : Isometry (MedianCubeSpace.incl (hull_subset V₀ S)) :=
    MedianCubeSpace.isometry_incl (hull_subset V₀ S) hC_fin hC_ne (isConvexIn_hull V₀ S)
  refine ⟨X, hneX, inferInstance, inferInstance, inferInstance, mulAct, hisoAct, hpropAct,
    Set.range (MedianCubeSpace.incl (hull_subset V₀ S)), isCompact_range hisoC.continuous, ?_⟩
  intro x
  obtain ⟨g, hg⟩ := hF_cov ⟨x.round, x.round_mem⟩
  refine ⟨g, MedianCubeSpace.ofRoundingsMem (act g x) (fun r hr0 hr1 ↦ ?_), rfl⟩
  have hgu := MedianCubeSpace.cubeIsoOfVertexIso_rounding (MulAction.toPerm g) (hiso g) x.round_mem
    (fun _ h0 ↦ MedianCubeSpace.round_eq_false_iff.2 (by rw [h0]; norm_num))
    (fun _ h1 ↦ MedianCubeSpace.round_eq_true_iff.2 (by rw [h1]; norm_num))
  exact subset_hull hS_sub (mem_biUnion hg
    (MedianCubeSpace.rounding_mem_starVerts_of_rounding (x := act g x) hgu.1 hgu.2 hr0 hr1))

/-- **$\mathrm{CAT}(0)$ group theorem from a median-cube action.** If a group `G` acts by
Hamming isometries with finite vertex stabilizers and finitely many vertex orbits on a nonempty
locally finite median cube set `V ⊆ {false, true} ^ H` (in any universe), then `G` is a
$\mathrm{CAT}(0)$ group (`TauCeti.IsCATZeroGroup G`). -/
theorem isCATZeroGroup_of_medianCubeAction {G : Type*} [Group G] {H : Type u}
    {V : Set (H → Bool)} [IsMedianCubeSet V] [IsLocallyFiniteCubeSet V]
    (hV : V.Nonempty) [MulAction G V]
    (hiso : ∀ (g : G) (u v : V),
      (diffSet (g • u).val (g • v).val).ncard = (diffSet u.val v.val).ncard)
    (hstab : ∀ v : V, {g : G | g • v = v}.Finite)
    (hcocmp : ∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ F) :
    TauCeti.IsCATZeroGroup G := by
  have : Countable (activeCoords V) :=
    (countable_activeCoords_of_isLocallyFiniteCubeSet (V := V)).to_subtype
  let H₀ : Type := Shrink.{0} (activeCoords V)
  let e : H₀ ≃ activeCoords V := (equivShrink.{0} (activeCoords V)).symm
  let π : (H → Bool) → (H₀ → Bool) := fun v k ↦ v (e k).val
  let V₀ : Set (H₀ → Bool) := π '' V
  have hπ_ncard : ∀ {u v : H → Bool}, u ∈ V → v ∈ V →
      (diffSet (π u) (π v)).ncard = (diffSet u v).ncard := by
    intro u v hu hv
    have hsub : diffSet u v ⊆ activeCoords V := fun h hh ↦ ⟨u, hu, v, hv, hh⟩
    have himg : (fun k : H₀ ↦ (e k).val) '' diffSet (π u) (π v) = diffSet u v := by
      ext h; constructor
      · rintro ⟨k, hk, rfl⟩; exact hk
      · intro hh
        exact ⟨e.symm ⟨h, hsub hh⟩, by simpa [π, mem_diffSet_iff] using hh, by simp⟩
    rw [← himg]
    exact (Set.ncard_image_of_injective _ (Subtype.val_injective.comp e.injective)).symm
  have hπ_inj : Set.InjOn π V := fun u hu v hv heq ↦ by
    have h0 : (diffSet u v).ncard = 0 := by
      rw [← hπ_ncard hu hv, heq, diffSet_self, Set.ncard_empty]
    exact diffSet_eq_empty_iff.1 ((Set.ncard_eq_zero (IsMedianCubeSet.finite_diffSet hu hv)).1 h0)
  have hπ_flip : ∀ (u : H → Bool) (k : H₀),
      π (flipCoord u (e k).val) = flipCoord (π u) k := by
    intro u k; ext j
    by_cases hjk : j = k
    · subst hjk; simp [π]
    · have hne : (e j).val ≠ (e k).val := fun heq ↦ hjk (e.injective (Subtype.ext heq))
      simp [π, flipCoord_ne _ hne, flipCoord_ne _ hjk]
  have hV₀_med : IsMedianCubeSet V₀ :=
    { isMedianClosed := by
        rintro _ _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩ ⟨c, hc, rfl⟩
        exact ⟨Subcube.median a b c, IsMedianCubeSet.isMedianClosed ha hb hc, rfl⟩
      finite_diffSet := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩
        exact (IsMedianCubeSet.finite_diffSet hu hv).preimage
          (Subtype.val_injective.comp e.injective).injOn
      exists_flip_mem := by
        rintro _ _ ⟨u, hu, rfl⟩ ⟨v, hv, rfl⟩ hne
        have huv : u ≠ v := fun heq ↦ hne (congrArg π heq)
        obtain ⟨h, hh, hfl⟩ := IsMedianCubeSet.exists_flip_mem hu hv huv
        have hha : h ∈ activeCoords V := ⟨u, hu, v, hv, hh⟩
        refine ⟨e.symm ⟨h, hha⟩, by simpa [π] using hh, flipCoord u h, hfl, ?_⟩
        simpa using hπ_flip u (e.symm ⟨h, hha⟩) }
  have hV₀_loc : IsLocallyFiniteCubeSet V₀ :=
    ⟨by
      rintro _ ⟨u, hu, rfl⟩
      refine ((IsLocallyFiniteCubeSet.finite_flip_mem hu).preimage
        (Subtype.val_injective.comp e.injective).injOn).subset fun k hk ↦ ?_
      rcases hk with ⟨w, hw, hweq⟩
      have hw_eq : w = flipCoord u (e k).val := by
        have hdiff1 : (diffSet u w).ncard = 1 := by
          rw [← hπ_ncard hu hw, hweq, diffSet_flipCoord_self, Set.ncard_singleton]
        obtain ⟨h, rfl⟩ := MedianCubeSpace.eq_flipCoord_of_ncard_diffSet_eq_one hdiff1
        have hha : h ∈ activeCoords V := ⟨u, hu, flipCoord u h, hw, by simp⟩
        have hmem : e.symm ⟨h, hha⟩ ∈ diffSet (π u) (π (flipCoord u h)) := by
          simp [π, mem_diffSet_iff]
        rw [hweq, diffSet_flipCoord_self, mem_singleton_iff] at hmem
        have hsub_eq : (⟨h, hha⟩ : activeCoords V) = e k := by
          rw [← hmem, e.apply_symm_apply]
        have : h = (e k).val := congrArg Subtype.val hsub_eq
        rw [this]
      change flipCoord u (e k).val ∈ V
      exact hw_eq ▸ hw⟩
  let eV : V ≃ V₀ :=
    Equiv.ofBijective (fun u : V ↦ ⟨π u.val, u.val, u.property, rfl⟩)
      ⟨fun u v heq ↦ Subtype.ext (hπ_inj u.property v.property (congrArg Subtype.val heq)),
       fun ⟨_, u, hu, hEq⟩ ↦ ⟨⟨u, hu⟩, Subtype.ext hEq⟩⟩
  let mulV₀ : MulAction G V₀ :=
    { smul := fun g v ↦ eV (g • eV.symm v)
      one_smul := fun v ↦ by
        change eV ((1 : G) • eV.symm v) = v
        rw [one_smul, eV.apply_symm_apply]
      mul_smul := fun g₁ g₂ v ↦ by
        change eV ((g₁ * g₂) • eV.symm v) = eV (g₁ • eV.symm (eV (g₂ • eV.symm v)))
        rw [eV.symm_apply_apply, mul_smul] }
  have hiso₀ : ∀ (g : G) (u v : V₀),
      (diffSet (g • u).val (g • v).val).ncard = (diffSet u.val v.val).ncard := by
    intro g u v
    have hgu : (g • u).val = π (g • eV.symm u).val := rfl
    have hgv : (g • v).val = π (g • eV.symm v).val := rfl
    have hu_eq : u.val = π (eV.symm u).val := congrArg Subtype.val (eV.apply_symm_apply u).symm
    have hv_eq : v.val = π (eV.symm v).val := congrArg Subtype.val (eV.apply_symm_apply v).symm
    rw [hgu, hgv, hπ_ncard (g • eV.symm u).property (g • eV.symm v).property, hiso,
      ← hπ_ncard (eV.symm u).property (eV.symm v).property, ← hu_eq, ← hv_eq]
  have hstab₀ : ∀ v : V₀, {g : G | g • v = v}.Finite := fun v ↦ by
    have : {g : G | g • v = v} = {g : G | g • eV.symm v = eV.symm v} := by
      ext g; simp only [mem_ofPred_eq]; constructor
      · intro h; exact eV.injective (h.trans (eV.apply_symm_apply v).symm)
      · intro h; change eV (g • eV.symm v) = v; rw [h, eV.apply_symm_apply]
    rw [this]; exact hstab (eV.symm v)
  obtain ⟨F, hF_fin, hF_cov⟩ := hcocmp
  have hcocmp₀ : ∃ F₀ : Set V₀, F₀.Finite ∧ ∀ v : V₀, ∃ g : G, g • v ∈ F₀ :=
    ⟨eV '' F, hF_fin.image eV, fun v ↦
      let ⟨g, hg⟩ := hF_cov (eV.symm v); ⟨g, ⟨g • eV.symm v, hg, rfl⟩⟩⟩
  exact isCATZeroGroup_of_medianCubeAction_type0 (hV.image π) hiso₀ hstab₀ hcocmp₀

end GroupAction
end PaperLib.CubicalComplex

/-! ### 3. Bridge from `PaperLib.SquareComplex` to `IsMedianCubeSet` and `TauCeti.IsCATZeroGroup` -/

namespace PaperLib.SquareComplex

section CubeBridge
variable {V E : Type*} {X : SquareComplex V E}

private lemma hyperplaneEmbed_edge_flip (hSC : X.IsSimplyConnected) (v₀ : V) (e : E) :
    X.hyperplaneEmbed v₀ (X.tgt e) =
      PaperLib.CubicalComplex.flipCoord (X.hyperplaneEmbed v₀ (X.src e)) (X.hyperplaneOf e) := by
  ext H
  have hpe : X.IsPath (X.src e) [e] (X.tgt e) := X.isPath_singleton.2 ⟨rfl, rfl⟩
  have hxor := X.hyperplaneEmbed_xor hSC v₀ hpe H
  by_cases hH : H = X.hyperplaneOf e
  · subst hH
    rw [PaperLib.CubicalComplex.flipCoord_self]
    simp only [crossingParity_cons, crossingParity_nil, ↓reduceIte] at hxor
    cases h1 : X.hyperplaneEmbed v₀ (X.src e) (X.hyperplaneOf e) <;>
      cases h2 : X.hyperplaneEmbed v₀ (X.tgt e) (X.hyperplaneOf e) <;>
      simp [h1, h2] at hxor ⊢
  · rw [PaperLib.CubicalComplex.flipCoord_ne _ hH]
    simp only [crossingParity_cons, crossingParity_nil, Ne.symm hH, ↓reduceIte] at hxor
    cases h1 : X.hyperplaneEmbed v₀ (X.src e) H <;>
      cases h2 : X.hyperplaneEmbed v₀ (X.tgt e) H <;>
      simp [h1, h2] at hxor ⊢

/-- Under the four Chepoi–Roller–Genevois conditions (`IsSimplyConnected`, `IsEmbeddedSquares`,
`NoSharedConsecutiveEdges`, `ThreeSquareCyclesSpanCube`), the image of the hyperplane parity
embedding `X.hyperplaneEmbed v₀` is a median cube set (`PaperLib.CubicalComplex.IsMedianCubeSet`).
-/
theorem isMedianCubeSet_range_hyperplaneEmbed (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube) (v₀ : V) :
    PaperLib.CubicalComplex.IsMedianCubeSet (Set.range (X.hyperplaneEmbed v₀)) where
  isMedianClosed := X.isMedianClosed_range_hyperplaneEmbed hSC hEmb hNoSh hCube v₀
  finite_diffSet := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact X.finite_hyperplaneDiff hSC hEmb hNoSh hCube v₀ a b
  exists_flip_mem := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ hne
    have hab : a ≠ b := fun heq ↦ hne (congrArg _ heq)
    obtain ⟨g, hpg, hgeo⟩ := X.exists_isPath_length_eq_dist (hSC.1 a b)
    cases g with
    | nil => exact absurd (X.isPath_nil.1 hpg) hab
    | cons e t =>
      obtain ⟨he_src, _⟩ := X.isPath_cons.1 hpg
      have hH_mem : X.hyperplaneOf e ∈ X.hyperplaneDiff v₀ a b := by
        rw [X.hyperplaneDiff_eq_setOf_mem_geodesic hSC hEmb hNoSh hCube v₀ hpg hgeo]
        simp
      refine ⟨X.hyperplaneOf e, hH_mem, X.tgt e, ?_⟩
      rw [hyperplaneEmbed_edge_flip hSC v₀ e, he_src]

/-- If `X` satisfies the four Chepoi–Roller–Genevois conditions and its $1$-skeleton is locally
finite, then `Set.range (X.hyperplaneEmbed v₀)` is a locally finite median cube set. -/
theorem isLocallyFiniteCubeSet_range_hyperplaneEmbed (hSC : X.IsSimplyConnected)
    (hEmb : X.IsEmbeddedSquares) (hNoSh : X.NoSharedConsecutiveEdges)
    (hCube : X.ThreeSquareCyclesSpanCube)
    (hloc : ∀ v : V, {w : V | X.oneSkeleton.Adj v w}.Finite) (v₀ : V) :
    PaperLib.CubicalComplex.IsLocallyFiniteCubeSet (Set.range (X.hyperplaneEmbed v₀)) where
  finite_flip_mem := by
    rintro _ ⟨a, rfl⟩
    let f : {w : V | X.oneSkeleton.Adj a w} → X.Hyperplane :=
      fun w ↦ X.hyperplaneOf (X.edgeOfAdj w.property)
    have : Finite {w : V | X.oneSkeleton.Adj a w} := (hloc a).to_subtype
    refine (Set.finite_range f).subset fun H hH ↦ ?_
    obtain ⟨w, hw⟩ := hH
    have hdist1 : X.oneSkeleton.dist a w = 1 := by
      rw [X.dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube v₀ a w]
      change (PaperLib.CubicalComplex.diffSet
        (X.hyperplaneEmbed v₀ a) (X.hyperplaneEmbed v₀ w)).ncard = 1
      rw [hw, PaperLib.CubicalComplex.diffSet_flipCoord_self, Set.ncard_singleton]
    have hadj : X.oneSkeleton.Adj a w := X.oneSkeleton.dist_eq_one_iff_adj.1 hdist1
    refine ⟨⟨w, hadj⟩, ?_⟩
    have he := hyperplaneEmbed_edge_flip hSC v₀ (X.edgeOfAdj hadj)
    rw [X.src_edgeOfAdj, X.tgt_edgeOfAdj, hw] at he
    by_contra hne
    have hne' : H ≠ X.hyperplaneOf (X.edgeOfAdj hadj) := Ne.symm hne
    have := congrFun he H
    rw [PaperLib.CubicalComplex.flipCoord_self,
      PaperLib.CubicalComplex.flipCoord_ne _ hne'] at this
    exact Bool.not_ne_self _ this

/-- **$\mathrm{CAT}(0)$ group theorem for Cayley square complexes.** If a group `G` admits a finite
symmetric generating set `S` (`1 ∉ S`) and a dihedral-invariant $4$-relator family `R` whose
Cayley square complex `PaperLib.SquareComplex.cayley` satisfies `PaperLib.SquareComplex.IsCATZero`
(`IsSimplyConnected`, `IsEmbeddedSquares`, `NoSharedConsecutiveEdges`, `ThreeSquareCyclesSpanCube`),
then `G` is a $\mathrm{CAT}(0)$ group (`TauCeti.IsCATZeroGroup G`). -/
theorem isCATZeroGroup_of_cayley {G : Type*} [Group G] {S : Set G}
    (hS_fin : S.Finite) (hS_symm : ∀ s ∈ S, s⁻¹ ∈ S) (hS_one : (1 : G) ∉ S)
    {R : G → G → G → G → Prop}
    (hR_mul : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → s₁ * s₂ * s₃ * s₄ = 1)
    (hR_rot : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ → R s₂ s₃ s₄ s₁)
    (hR_rev : ∀ {s₁ s₂ s₃ s₄}, R s₁ s₂ s₃ s₄ →
      R s₄⁻¹ s₃⁻¹ s₂⁻¹ s₁⁻¹)
    (hcat : (cayley hS_symm hS_one R hR_mul hR_rot hR_rev).IsCATZero) :
    TauCeti.IsCATZeroGroup G := by
  let X := cayley hS_symm hS_one R hR_mul hR_rot hR_rev
  obtain ⟨hSC, hEmb, hNoSh, hCube⟩ := (X.isCATZero_iff).1 hcat
  have hloc : ∀ v : G, {w : G | X.oneSkeleton.Adj v w}.Finite := fun v ↦ by
    refine (hS_fin.image (fun s ↦ v * s)).subset fun w hw ↦ ?_
    rw [mem_ofPred_eq, oneSkeleton_cayley, _root_.SimpleGraph.mulCayley_adj] at hw
    rcases hw.2 with h1 | h2
    · exact ⟨v⁻¹ * w, h1, mul_inv_cancel_left v w⟩
    · exact ⟨v⁻¹ * w, by simpa [mul_inv_rev] using hS_symm (w⁻¹ * v) h2,
        mul_inv_cancel_left v w⟩
  let V := Set.range (X.hyperplaneEmbed 1)
  have : PaperLib.CubicalComplex.IsMedianCubeSet V :=
    isMedianCubeSet_range_hyperplaneEmbed hSC hEmb hNoSh hCube 1
  have : PaperLib.CubicalComplex.IsLocallyFiniteCubeSet V :=
    isLocallyFiniteCubeSet_range_hyperplaneEmbed hSC hEmb hNoSh hCube hloc 1
  have hinj := X.hyperplaneEmbed_injective hSC hEmb hNoSh hCube 1
  let eG : G ≃ V := Equiv.ofBijective (fun g : G ↦ ⟨X.hyperplaneEmbed 1 g, g, rfl⟩)
    ⟨fun _ _ heq ↦ hinj (congrArg Subtype.val heq),
      fun ⟨_, g, hg⟩ ↦ ⟨g, Subtype.ext hg⟩⟩
  let mulV : MulAction G V :=
    { smul := fun g v ↦ eG (g * eG.symm v)
      one_smul := fun v ↦ by
        change eG ((1 : G) * eG.symm v) = v; rw [one_mul, eG.apply_symm_apply]
      mul_smul := fun g₁ g₂ v ↦ by
        change eG ((g₁ * g₂) * eG.symm v) = eG (g₁ * eG.symm (eG (g₂ * eG.symm v)))
        rw [eG.symm_apply_apply, mul_assoc] }
  have hdist_mul : ∀ (g u v : G),
      X.oneSkeleton.dist (g * u) (g * v) = X.oneSkeleton.dist u v := by
    intro g u v
    let iso : X.oneSkeleton ≃g X.oneSkeleton :=
      { toFun := fun x ↦ g * x
        invFun := fun x ↦ g⁻¹ * x
        left_inv := fun x ↦ inv_mul_cancel_left g x
        right_inv := fun x ↦ mul_inv_cancel_left g x
        map_rel_iff' := fun {a b} ↦ by
          simp only [Equiv.coe_fn_mk, X, oneSkeleton_cayley,
            _root_.SimpleGraph.mulCayley_adj_mul_iff_right] }
    have hle : ∀ (φ : X.oneSkeleton ≃g X.oneSkeleton) (a b : G),
        X.oneSkeleton.dist (φ a) (φ b) ≤ X.oneSkeleton.dist a b := by
      intro φ a b
      obtain ⟨p, hp⟩ := (hSC.1 a b).exists_walk_length_eq_dist
      rw [← hp]
      exact (X.oneSkeleton.dist_le (p.map φ.toHom)).trans_eq
        (_root_.SimpleGraph.Walk.length_map _ _)
    exact le_antisymm (hle iso u v) (by simpa [iso] using hle iso.symm (g * u) (g * v))
  have hiso : ∀ (g : G) (u v : V),
      (PaperLib.CubicalComplex.diffSet (g • u).val (g • v).val).ncard =
        (PaperLib.CubicalComplex.diffSet u.val v.val).ncard := by
    intro g u v
    have hgu : (g • u).val = X.hyperplaneEmbed 1 (g * eG.symm u) := rfl
    have hgv : (g • v).val = X.hyperplaneEmbed 1 (g * eG.symm v) := rfl
    have hu : u.val = X.hyperplaneEmbed 1 (eG.symm u) :=
      congrArg Subtype.val (eG.apply_symm_apply u).symm
    have hv : v.val = X.hyperplaneEmbed 1 (eG.symm v) :=
      congrArg Subtype.val (eG.apply_symm_apply v).symm
    rw [hgu, hgv, hu, hv]
    change (X.hyperplaneDiff 1 (g * eG.symm u) (g * eG.symm v)).ncard =
      (X.hyperplaneDiff 1 (eG.symm u) (eG.symm v)).ncard
    rw [← X.dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube 1,
      ← X.dist_eq_ncard_hyperplaneDiff hSC hEmb hNoSh hCube 1, hdist_mul]
  have hstab : ∀ v : V, {g : G | g • v = v}.Finite := fun v ↦
    (Set.finite_singleton (1 : G)).subset fun g hg ↦ by
      have h1 : g * eG.symm v = eG.symm v :=
        eG.injective (hg.trans (eG.apply_symm_apply v).symm)
      exact mul_right_cancel (h1.trans (one_mul _).symm)
  have hcocmp : ∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : G, g • v ∈ F :=
    ⟨{eG 1}, Set.finite_singleton _, fun v ↦ ⟨(eG.symm v)⁻¹, by
      change eG ((eG.symm v)⁻¹ * eG.symm v) ∈ {eG 1}; simp⟩⟩
  exact PaperLib.CubicalComplex.isCATZeroGroup_of_medianCubeAction (V := V)
    ⟨X.hyperplaneEmbed 1 1, 1, rfl⟩ hiso hstab hcocmp

end CubeBridge
end PaperLib.SquareComplex

/-! ### 4. Positive and Negative Witnesses -/

namespace PaperLib.CubicalComplex

/-- Positive witness: `Multiplicative ℤ` is a $\mathrm{CAT}(0)$ group, witnessed via its free,
vertex-transitive translation action on the bi-infinite integer median line in `ℤ → Bool`. -/
theorem isCATZeroGroup_multiplicative_int : TauCeti.IsCATZeroGroup (Multiplicative ℤ) := by
  let ray : ℤ → (ℤ → Bool) := fun n k ↦ decide (k < n)
  let V : Set (ℤ → Bool) := Set.range ray
  have hray_inj : Function.Injective ray := fun m n hmn ↦ by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := congrFun hmn m; simp [ray, hlt] at this
    · have := congrFun hmn n; simp [ray, hgt] at this
  have hdiff_ray : ∀ m n : ℤ, diffSet (ray m) (ray n) = Set.Ico (min m n) (max m n) := by
    intro m n; ext k
    simp only [mem_diffSet_iff, mem_Ico, ray, ne_eq, decide_eq_decide]
    omega
  have hflip_succ (n : ℤ) : flipCoord (ray n) n = ray (n + 1) := by
    ext k; by_cases hk : k = n
    · subst hk; simp [ray]
    · rw [flipCoord_ne _ hk]; simp only [ray, decide_eq_decide]; omega
  have hflip_pred (n : ℤ) : flipCoord (ray n) (n - 1) = ray (n - 1) := by
    ext k; by_cases hk : k = n - 1
    · subst hk; simp [ray]
    · rw [flipCoord_ne _ hk]; simp only [ray, decide_eq_decide]; omega
  have hmed : IsMedianCubeSet V :=
    { isMedianClosed := by
        rintro _ _ _ ⟨a, rfl⟩ ⟨b, rfl⟩ ⟨c, rfl⟩
        refine ⟨min (max a b) (max (min a b) c), funext fun k ↦ ?_⟩
        rw [Subcube.median_apply]; dsimp only [ray]
        by_cases ha : k < a <;> by_cases hb : k < b <;> by_cases hc : k < c <;>
          simp [ha, hb, hc]
      finite_diffSet := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩
        rw [hdiff_ray]; exact Set.finite_Ico _ _
      exists_flip_mem := by
        rintro _ _ ⟨m, rfl⟩ ⟨n, rfl⟩ hne
        have hmn : m ≠ n := fun h ↦ hne (congrArg ray h)
        rcases lt_or_gt_of_ne hmn with hlt | hgt
        · exact ⟨m, by simp [ray, hlt], m + 1, (hflip_succ m).symm⟩
        · exact ⟨m - 1, by simp [ray]; omega, m - 1, (hflip_pred m).symm⟩ }
  have hloc : IsLocallyFiniteCubeSet V :=
    ⟨by
      rintro _ ⟨n, rfl⟩
      refine (Set.toFinite ({n, n - 1} : Set ℤ)).subset fun k hk ↦ ?_
      rcases hk with ⟨m, hm⟩
      have h1 : (diffSet (ray n) (ray m)).ncard = 1 := by
        rw [hm, diffSet_flipCoord_self, Set.ncard_singleton]
      rw [hdiff_ray] at h1
      obtain ⟨j, hj⟩ := Set.ncard_eq_one.1 h1
      have hmin_mem : min n m ∈ Set.Ico (min n m) (max n m) := by
        have hne : (Set.Ico (min n m) (max n m)).Nonempty := by rw [hj]; exact ⟨j, rfl⟩
        obtain ⟨x, hx⟩ := hne
        exact ⟨le_rfl, lt_of_le_of_lt hx.1 hx.2⟩
      have hmin_eq : min n m = j := by rw [hj] at hmin_mem; exact hmin_mem
      have hlen : max n m = min n m + 1 := by
        by_contra hne
        have hlt : min n m + 1 < max n m := by
          have : min n m < max n m := hmin_mem.2; omega
        have hmem2 : min n m + 1 ∈ Set.Ico (min n m) (max n m) := ⟨by omega, hlt⟩
        rw [hj] at hmem2
        have : min n m + 1 = j := hmem2
        omega
      have hk_eq : k = j := by
        have hmem : k ∈ diffSet (ray n) (ray m) := by rw [hm, diffSet_flipCoord_self]; rfl
        rw [hdiff_ray, hj] at hmem; exact hmem
      simp only [mem_insert_iff, mem_singleton_iff]; omega⟩
  let eZ : ℤ ≃ V := Equiv.ofBijective (fun n : ℤ ↦ ⟨ray n, n, rfl⟩)
    ⟨fun _ _ h ↦ hray_inj (congrArg Subtype.val h),
      fun ⟨_, n, hn⟩ ↦ ⟨n, Subtype.ext hn⟩⟩
  let mulV : MulAction (Multiplicative ℤ) V :=
    { smul := fun g v ↦ eZ (Multiplicative.toAdd g + eZ.symm v)
      one_smul := fun v ↦ by
        change eZ (Multiplicative.toAdd (1 : Multiplicative ℤ) + eZ.symm v) = v
        simp
      mul_smul := fun g₁ g₂ v ↦ by
        change eZ (Multiplicative.toAdd (g₁ * g₂) + eZ.symm v) =
          eZ (Multiplicative.toAdd g₁ + eZ.symm (eZ (Multiplicative.toAdd g₂ + eZ.symm v)))
        simp [add_assoc] }
  refine isCATZeroGroup_of_medianCubeAction (V := V) ⟨ray 0, 0, rfl⟩ ?_ ?_ ?_
  · intro g u v
    have hgu : (g • u).val = ray (Multiplicative.toAdd g + eZ.symm u) := rfl
    have hgv : (g • v).val = ray (Multiplicative.toAdd g + eZ.symm v) := rfl
    have hu : u.val = ray (eZ.symm u) := congrArg Subtype.val (eZ.apply_symm_apply u).symm
    have hv : v.val = ray (eZ.symm v) := congrArg Subtype.val (eZ.apply_symm_apply v).symm
    rw [hgu, hgv, hu, hv, hdiff_ray, hdiff_ray]
    have himg : (fun k : ℤ ↦ Multiplicative.toAdd g + k) ''
        Set.Ico (min (eZ.symm u) (eZ.symm v)) (max (eZ.symm u) (eZ.symm v)) =
        Set.Ico (min (Multiplicative.toAdd g + eZ.symm u) (Multiplicative.toAdd g + eZ.symm v))
          (max (Multiplicative.toAdd g + eZ.symm u) (Multiplicative.toAdd g + eZ.symm v)) := by
      ext k; simp only [mem_image, mem_Ico]; constructor
      · rintro ⟨j, hj, rfl⟩; omega
      · intro hk; exact ⟨k - Multiplicative.toAdd g, by omega, by omega⟩
    rw [← himg]
    exact Set.ncard_image_of_injective _ (add_right_injective _)
  · intro v
    refine (Set.finite_singleton (1 : Multiplicative ℤ)).subset fun g hg ↦ ?_
    have h1 : Multiplicative.toAdd g + eZ.symm v = eZ.symm v :=
      eZ.injective (hg.trans (eZ.apply_symm_apply v).symm)
    have h0 : Multiplicative.toAdd g = 0 := by omega
    exact Multiplicative.toAdd.injective (h0.trans toAdd_one.symm)
  · refine ⟨{eZ 0}, Set.finite_singleton _,
      fun v ↦ ⟨Multiplicative.ofAdd (-(eZ.symm v)), ?_⟩⟩
    change eZ (Multiplicative.toAdd (Multiplicative.ofAdd (-(eZ.symm v))) + eZ.symm v) ∈ {eZ 0}
    simp

/-- Positive witness: swapping the two coordinates of `{false, true} ^ Fin 2` induces a nontrivial
order-$2$ isometry of `MedianCubeSpace Set.univ`. -/
theorem cubeIsoOfVertexIso_swap_fin_two :
    let _ : IsMedianCubeSet (Set.univ : Set (Fin 2 → Bool)) := isMedianCubeSet_univ_fin_two.1
    ∃ (e : MedianCubeSpace (Set.univ : Set (Fin 2 → Bool)) ≃ᵢ
        MedianCubeSpace (Set.univ : Set (Fin 2 → Bool))),
      e ≠ IsometryEquiv.refl _ ∧ e.trans e = IsometryEquiv.refl _ := by
  let V : Set (Fin 2 → Bool) := Set.univ
  have : IsMedianCubeSet V := isMedianCubeSet_univ_fin_two.1
  let swap : V ≃ V :=
    { toFun := fun v ↦ ⟨fun i ↦ v.val (if i = 0 then 1 else 0), mem_univ _⟩
      invFun := fun v ↦ ⟨fun i ↦ v.val (if i = 0 then 1 else 0), mem_univ _⟩
      left_inv := fun v ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl)
      right_inv := fun v ↦ Subtype.ext (funext fun i ↦ by fin_cases i <;> rfl) }
  have hswap : ∀ u v : V, (diffSet (swap u).val (swap v).val).ncard =
      (diffSet u.val v.val).ncard := by
    intro u v
    let τ : Fin 2 ≃ Fin 2 :=
      ⟨fun i ↦ if i = 0 then 1 else 0, fun i ↦ if i = 0 then 1 else 0,
        fun i ↦ by fin_cases i <;> rfl, fun i ↦ by fin_cases i <;> rfl⟩
    have himg : τ '' diffSet (swap u).val (swap v).val = diffSet u.val v.val := by
      ext i; simp only [mem_image, mem_diffSet_iff, swap, τ]; constructor
      · rintro ⟨j, hj, rfl⟩; fin_cases j <;> exact hj
      · intro hi; exact ⟨if i = 0 then 1 else 0, by fin_cases i <;> exact hi,
          by fin_cases i <;> rfl⟩
    rw [← himg]
    exact (Set.ncard_image_of_injective _ τ.injective).symm
  refine ⟨MedianCubeSpace.cubeIsoOfVertexIso swap hswap, fun heq ↦ ?_, ?_⟩
  · let v : Fin 2 → Bool := fun i ↦ decide (i = 0)
    have hv := congrArg (fun φ ↦ (φ (MedianCubeSpace.vertex (V := V) (mem_univ v))).coord 0) heq
    rw [MedianCubeSpace.cubeIsoOfVertexIso_vertex] at hv
    change (MedianCubeSpace.vertex (V := V) (swap ⟨v, mem_univ v⟩).property).coord 0 =
      (MedianCubeSpace.vertex (V := V) (mem_univ v)).coord 0 at hv
    simp [swap, v] at hv
  · rw [← MedianCubeSpace.cubeIsoOfVertexIso_trans swap swap hswap hswap]
    have htr : swap.trans swap = Equiv.refl V := by
      ext v i; simp only [Equiv.trans_apply, Equiv.refl_apply, swap]; fin_cases i <;> rfl
    have : MedianCubeSpace.cubeIsoOfVertexIso (swap.trans swap)
        (fun u v ↦ (hswap (swap u) (swap v)).trans (hswap u v)) =
        MedianCubeSpace.cubeIsoOfVertexIso (Equiv.refl V) (fun _ _ ↦ rfl) := by congr 1
    rw [this, MedianCubeSpace.cubeIsoOfVertexIso_refl]

/-- Negative witness: the trivial action of `Multiplicative ℤ` on a single-vertex median cube set
is Hamming-isometric and cocompact, yet violates the finite-stabilizer hypothesis. -/
theorem not_finite_stabilizer_trivial_action :
    let V : Set (Fin 1 → Bool) := {fun _ ↦ false}
    let _ : MulAction (Multiplicative ℤ) V :=
      { smul := fun _ v ↦ v, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
    (∀ (g : Multiplicative ℤ) (u v : V),
      (diffSet (g • u).val (g • v).val).ncard = (diffSet u.val v.val).ncard) ∧
    (∃ F : Set V, F.Finite ∧ ∀ v : V, ∃ g : Multiplicative ℤ, g • v ∈ F) ∧
    ¬ ∀ v : V, {g : Multiplicative ℤ | g • v = v}.Finite := by
  intro V
  let _ : MulAction (Multiplicative ℤ) V :=
    { smul := fun _ v ↦ v, one_smul := fun _ ↦ rfl, mul_smul := fun _ _ _ ↦ rfl }
  refine ⟨fun _ _ _ ↦ rfl,
    ⟨Set.univ, Set.toFinite _, fun v ↦ ⟨1, mem_univ _⟩⟩, fun hfin ↦ ?_⟩
  have h := hfin ⟨fun _ ↦ false, mem_singleton _⟩
  have huniv : {g : Multiplicative ℤ | g • (⟨fun _ ↦ false, mem_singleton _⟩ : V) =
      ⟨fun _ ↦ false, mem_singleton _⟩} = Set.univ := by
    ext g; simp only [mem_ofPred_eq, mem_univ, iff_true]; rfl
  rw [huniv] at h
  exact Set.infinite_univ h

end PaperLib.CubicalComplex
