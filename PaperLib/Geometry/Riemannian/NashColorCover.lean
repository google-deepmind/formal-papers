module

public import Mathlib.Geometry.Manifold.IsManifold.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.Compactness.Paracompact
import TauCeti.Geometry.Manifold.ContMDiffMap.Extension
import TauCeti.Geometry.Manifold.Sard.Basic

/-!
# Colorable Open Refinements of Smooth Manifolds

Every open cover of a second-countable Hausdorff boundaryless smooth `n`-manifold admits a
locally finite open refinement into `n + 1` colors of pairwise disjoint precompact open sets.
This is the classical covering-dimension / Ostrand–Nash coloring lemma proved smoothly via Sard's
theorem (`finrank ℝ E < n + 1`), the Baire category theorem on `[1/4, 3/4]^ℕ`, inductive
thickening, and barycentric open stars of a partition of unity.

## Main declarations
- `TauCeti.exists_colorable_open_refinement`: any open cover of a second-countable Hausdorff
  boundaryless smooth `n`-manifold has a locally finite precompact refinement partitioned into
  `n + 1` pairwise disjoint open families indexed by `ℕ`.
-/

public section

open Filter Function Manifold Set Topology
open scoped ContDiff Manifold Topology
noncomputable section

namespace TauCeti

section Helpers

variable {M : Type*} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]

/-- Locally compact, second-countable Hausdorff spaces admit a countable locally finite precompact
open refinement `V` together with a shrunken open cover `W'` satisfying `closure (W' k) ⊆ V k`. -/
private theorem exists_locallyFinite_double_cover [LocallyCompactSpace M]
    {ι : Type*} {W : ι → Set M} (hWopen : ∀ i, IsOpen (W i)) (hWcov : ⋃ i, W i = Set.univ) :
    ∃ (W' V : ℕ → Set M),
      (∀ k, IsOpen (W' k)) ∧
      (∀ k, IsOpen (V k)) ∧
      (∀ k, closure (W' k) ⊆ V k) ∧
      (∀ k, IsCompact (closure (V k))) ∧
      (∀ k, (V k).Nonempty → ∃ i, closure (V k) ⊆ W i) ∧
      (⋃ k, W' k) = Set.univ ∧
      LocallyFinite V := by
  classical
  let : SigmaCompactSpace M := inferInstance
  let K' : CompactExhaustion M := CompactExhaustion.choice M
  let K : CompactExhaustion M := K'.shiftr.shiftr
  let Kdiff : ℕ → Set M := fun m ↦ K (m + 1) \ interior (K m)
  have hKcov : ∀ x : M, x ∈ Kdiff (K'.find x + 1) := fun x ↦ by
    simpa only [Kdiff, K, K'.find_shiftr] using
      sdiff_subset_sdiff_right interior_subset (K'.shiftr.mem_sdiff_shiftr_find x)
  have hKdiff_compact : ∀ m, IsCompact (Kdiff m) :=
    fun m ↦ (K.isCompact _).diff isOpen_interior
  -- For each shell `m + 1` and each `x ∈ Kdiff (m + 1)`, pick nested precompact open neighborhoods
  -- `W'_x ⊆ closure W'_x ⊆ V_x ⊆ closure V_x ⊆ W i_x \ K m`.
  have hnbhd : ∀ (m : ℕ) (x : Kdiff (m + 1)),
      ∃ (w v : Set M) (i : ι), IsOpen w ∧ IsOpen v ∧ x.val ∈ w ∧
        closure w ⊆ v ∧ IsCompact (closure v) ∧ closure v ⊆ W i ∧ Disjoint v (K m) := by
    intro m x
    have hxW : ∃ i, x.val ∈ W i := mem_iUnion.mp (hWcov.symm ▸ mem_univ x.val)
    obtain ⟨i, hxi⟩ := hxW
    have hxKm : x.val ∈ (K m)ᶜ := fun hx' ↦ x.property.2 (K.subset_interior_succ m hx')
    have hUopen : IsOpen (W i ∩ (K m)ᶜ) := (hWopen i).inter (K.isClosed m).isOpen_compl
    have hxU : x.val ∈ W i ∩ (K m)ᶜ := ⟨hxi, hxKm⟩
    obtain ⟨v, hvopen, hxv_sub, hvsub, hvcomp⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hUopen
        (singleton_subset_iff.mpr hxU)
    have hxv' : x.val ∈ v := hxv_sub rfl
    obtain ⟨w, hwopen, hxw_sub, hwsub, -⟩ :=
      exists_open_between_and_isCompact_closure isCompact_singleton hvopen
        (singleton_subset_iff.mpr hxv')
    refine ⟨w, v, i, hwopen, hvopen, hxw_sub rfl, hwsub, hvcomp,
      hvsub.trans inter_subset_left, ?_⟩
    rw [disjoint_iff_inter_eq_empty]
    ext y
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hyv hyKm
    exact (hvsub (subset_closure hyv)).2 hyKm
  choose w v idx hwopen hvopen hxw hwsub hvcomp hvW hvdisj using hnbhd
  -- Cover each compact shell `Kdiff (m + 1)` by finitely many `w m x`.
  have hfin : ∀ m : ℕ, ∃ T : Finset (Kdiff (m + 1)),
      Kdiff (m + 1) ⊆ ⋃ x ∈ T, w m x := by
    intro m
    have hcov : Kdiff (m + 1) ⊆ ⋃ x : Kdiff (m + 1), w m x := fun y hy ↦
      mem_iUnion.mpr ⟨⟨y, hy⟩, hxw m ⟨y, hy⟩⟩
    exact (hKdiff_compact (m + 1)).elim_finite_subcover (w m) (hwopen m) hcov
  choose T hT using hfin
  -- Index the countable family `Σ m, T m` into `ℕ` via an injection.
  let α := Σ m : ℕ, { x : Kdiff (m + 1) // x ∈ T m }
  have hcount : Countable α := inferInstance
  obtain ⟨enc, henc⟩ := exists_injective_nat α
  let pick : ℕ → Option α := fun k ↦
    if h : ∃ a : α, enc a = k then some h.choose else none
  have hpick_enc : ∀ a : α, pick (enc a) = some a := by
    intro a
    have hex : ∃ b : α, enc b = enc a := ⟨a, rfl⟩
    simp only [pick, hex, ↓reduceDIte, Option.some.injEq]
    exact henc hex.choose_spec
  have hpick_some : ∀ {k : ℕ} {a : α}, pick k = some a → enc a = k := by
    intro k a hp
    simp only [pick] at hp
    split_ifs at hp with hex
    cases hp
    exact hex.choose_spec
  let W' : ℕ → Set M := fun k ↦
    match pick k with
    | some a => w a.1 a.2.val
    | none => ∅
  let V : ℕ → Set M := fun k ↦
    match pick k with
    | some a => v a.1 a.2.val
    | none => ∅
  refine ⟨W', V, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    simp only [W']
    cases pick k with
    | none => exact isOpen_empty
    | some a => exact hwopen a.1 a.2.val
  · intro k
    simp only [V]
    cases pick k with
    | none => exact isOpen_empty
    | some a => exact hvopen a.1 a.2.val
  · intro k
    simp only [W', V]
    cases pick k with
    | none => simp
    | some a => exact hwsub a.1 a.2.val
  · intro k
    simp only [V]
    cases pick k with
    | none => simp
    | some a => exact hvcomp a.1 a.2.val
  · intro k hk
    simp only [V] at hk ⊢
    cases hp : pick k with
    | none => simp [hp] at hk
    | some a => exact ⟨idx a.1 a.2.val, hvW a.1 a.2.val⟩
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    have hx := hT (K'.find x) (hKcov x)
    rw [mem_iUnion₂] at hx
    obtain ⟨y, hyT, hxy⟩ := hx
    refine ⟨enc ⟨K'.find x, ⟨y, hyT⟩⟩, ?_⟩
    simp only [W', hpick_enc]
    exact hxy
  · intro x
    let N : Set M := interior (K (K'.find x + 3))
    have hN : N ∈ 𝓝 x :=
      isOpen_interior.mem_nhds (K.subset_interior_succ _ (hKcov x).1)
    refine ⟨N, hN, ?_⟩
    let S : Set α := ⋃ m ≤ K'.find x + 2, range (Sigma.mk m)
    have hSfin : S.Finite := (finite_le_nat _).biUnion fun m _ ↦ finite_range _
    refine (hSfin.image enc).subset ?_
    intro k hk
    rcases hk with ⟨y, hyV, hyN⟩
    simp only [V] at hyV
    cases hp : pick k with
    | none => simp [hp] at hyV
    | some a =>
      simp only [hp] at hyV
      refine ⟨a, ?_, hpick_some hp⟩
      refine mem_iUnion₂.mpr ⟨a.1, ?_, a.2, rfl⟩
      by_contra hlt
      have hgt : K'.find x + 2 < a.1 := not_le.mp hlt
      have hyKm : y ∈ K a.1 := K.subset (by omega) (interior_subset hyN)
      exact (hvdisj a.1 a.2.val).le_bot ⟨hyV, hyKm⟩

/-- A nonempty open subset of `Icc (1/4 : ℝ) (3/4)` contains a nonempty open interval `(a, b)`
contained in `[1/4, 3/4]`. -/
private lemma exists_Ioo_subset_of_isOpen_Icc {U : Set (Icc (1 / 4 : ℝ) (3 / 4))}
    (hUo : IsOpen U) (hUne : U.Nonempty) :
    ∃ a b : ℝ, a < b ∧ Ioo a b ⊆ Subtype.val '' U := by
  obtain ⟨x, hxU⟩ := hUne
  rw [isOpen_induced_iff] at hUo
  obtain ⟨V, hVo, rfl⟩ := hUo
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hVo x.val hxU
  let l : ℝ := max (1 / 4) (x.val - ε / 2)
  let r : ℝ := min (3 / 4) (x.val + ε / 2)
  have hlr : l < r := by
    have hx1 : (1 / 4 : ℝ) ≤ x.val := x.property.1
    have hx2 : x.val ≤ 3 / 4 := x.property.2
    simp only [l, r, max_lt_iff, lt_min_iff]
    exact ⟨⟨by norm_num, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  refine ⟨l, r, hlr, fun y hy ↦ ?_⟩
  have hyIcc : y ∈ Icc (1 / 4 : ℝ) (3 / 4) :=
    ⟨le_trans (le_max_left _ _) hy.1.le, le_trans hy.2.le (min_le_left _ _)⟩
  have hydist : dist y x.val < ε := by
    rw [Real.dist_eq, abs_lt]
    have h1 : x.val - ε / 2 < y := lt_of_le_of_lt (le_max_right _ _) hy.1
    have h2 : y < x.val + ε / 2 := lt_of_lt_of_le hy.2 (min_le_right _ _)
    constructor <;> linarith
  exact ⟨⟨y, hyIcc⟩, hball hydist, rfl⟩

omit [T2Space M] in
/-- **Sard + Baire level-set transversality**: given a sequence of smooth real functions `ψ k` on
an `n`-manifold `M`, there exist thresholds `t k ∈ [1/4, 3/4]` such that no `n + 1` level sets
`{x | ψ k x = t k}` have a common point. -/
private theorem exists_baire_level_thresholds
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    [ChartedSpace H M] [IsManifold I ∞ M]
    (ψ : ℕ → M → ℝ) (hψ : ∀ k, ContMDiff I 𝓘(ℝ) ∞ (ψ k)) :
    ∃ t : ℕ → ℝ, (∀ k, t k ∈ Icc (1 / 4 : ℝ) (3 / 4)) ∧
      ∀ F : Finset ℕ, F.card = Module.finrank ℝ E + 1 →
        (⋂ k ∈ F, {x : M | ψ k x = t k}) = ∅ := by
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : SigmaCompactSpace M := inferInstance
  let n : ℕ := Module.finrank ℝ E
  let J := Icc (1 / 4 : ℝ) (3 / 4)
  let T := ℕ → J
  let : CompactSpace J := isCompact_iff_compactSpace.mp isCompact_Icc
  let : CompactSpace T := Pi.compactSpace
  let : T2Space T := inferInstance
  let : LocallyCompactSpace T := WeaklyLocallyCompactSpace.locallyCompactSpace
  let : BaireSpace T := BaireSpace.of_t2Space_locallyCompactSpace
  let K : CompactExhaustion M := CompactExhaustion.choice M
  let idxType := {F : Finset ℕ // F.card = n + 1} × ℕ
  have hcount : Countable idxType := inferInstance
  let eF : ∀ F : {F : Finset ℕ // F.card = n + 1}, Fin (n + 1) ≃ F.val :=
    fun F ↦ (Fintype.equivFinOfCardEq (by simpa using F.property)).symm
  let Φ : {F : Finset ℕ // F.card = n + 1} → M → (Fin (n + 1) → ℝ) :=
    fun F x j ↦ ψ (eF F j).val x
  let π : {F : Finset ℕ // F.card = n + 1} → T → (Fin (n + 1) → ℝ) :=
    fun F t j ↦ (t (eF F j).val).val
  let G : idxType → Set T := fun p ↦ (π p.1) ⁻¹' (Φ p.1 '' K p.2)ᶜ
  have hGopen : ∀ p : idxType, IsOpen (G p) := by
    intro ⟨F, m⟩
    have hΦcont : Continuous (Φ F) :=
      continuous_pi fun j ↦ (hψ (eF F j).val).continuous
    have hπcont : Continuous (π F) :=
      continuous_pi fun j ↦ continuous_subtypeVal.comp (continuous_apply (eF F j).val)
    exact ((K.isCompact m).image hΦcont).isClosed.isOpen_compl.preimage hπcont
  have hGdense : ∀ p : idxType, Dense (G p) := by
    intro ⟨F, m⟩
    -- First show `(Φ F '' K m)ᶜ` is dense in `Fin (n + 1) → ℝ` by Sard's theorem (`n < n + 1`).
    have hΦdiff : MDifferentiable I 𝓘(ℝ, Fin (n + 1) → ℝ) (Φ F) := by
      have hsm : ContMDiff I 𝓘(ℝ, Fin (n + 1) → ℝ) ∞ (Φ F) :=
        contMDiff_pi_module_iff.mpr fun j ↦ hψ (eF F j).val
      exact hsm.mdifferentiable (by simp)
    have hdim : Module.finrank ℝ E < Module.finrank ℝ (Fin (n + 1) → ℝ) := by
      rw [Module.finrank_pi, Fintype.card_fin]
      omega
    have hnull : IsNullSet 𝓘(ℝ, Fin (n + 1) → ℝ) (range (Φ F)) :=
      hΦdiff.isNullSet_range_of_finrank_lt_finrank hdim
    have hcompl_dense : Dense (Φ F '' K m)ᶜ :=
      hnull.dense_compl.mono (compl_subset_compl.mpr (image_subset_range _ _))
    -- Pull density back along the coordinate projection `π F : T → (Fin (n + 1) → ℝ)`.
    rw [dense_iff_inter_open]
    intro U hUo hUne
    obtain ⟨t₀, ht₀⟩ := hUne
    rw [isOpen_pi_iff] at hUo
    obtain ⟨Iset, V, hV, hsub⟩ := hUo t₀ ht₀
    -- On each coordinate `eF F j`, find a nonempty open interval `(a j, b j) ⊆ Val '' (V _)`.
    have hIoo : ∀ j : Fin (n + 1), ∃ a b : ℝ, a < b ∧
        Ioo a b ⊆ Subtype.val '' (if (eF F j).val ∈ Iset then V (eF F j).val else univ) := by
      intro j
      by_cases hj : (eF F j).val ∈ Iset
      · simp only [hj, ↓reduceIte]
        exact exists_Ioo_subset_of_isOpen_Icc (hV _ hj).1 ⟨t₀ _, (hV _ hj).2⟩
      · simp only [hj, ↓reduceIte]
        refine ⟨1 / 4, 3 / 4, by norm_num, fun y hy ↦ ⟨⟨y, ⟨hy.1.le, hy.2.le⟩⟩, mem_univ _, rfl⟩⟩
    choose a b hab hIoo_sub using hIoo
    let box : Set (Fin (n + 1) → ℝ) := univ.pi fun j ↦ Ioo (a j) (b j)
    have hbox_open : IsOpen box := isOpen_set_pi finite_univ fun j _ ↦ isOpen_Ioo
    have hbox_ne : box.Nonempty := ⟨fun j ↦ (a j + b j) / 2, fun j _ ↦ by
      constructor <;> linarith [hab j]⟩
    obtain ⟨y, hybox, hycompl⟩ := dense_iff_inter_open.mp hcompl_dense box hbox_open hbox_ne
    have hyJ : ∀ j : Fin (n + 1), ∃ z : J,
        z ∈ (if (eF F j).val ∈ Iset then V (eF F j).val else univ) ∧ z.val = y j :=
      fun j ↦ hIoo_sub j (hybox j (mem_univ j))
    choose z hzV hzy using hyJ
    -- Construct `t ∈ U ∩ G (F, m)` by updating `t₀` on coordinates in `F.1`.
    let t : T := fun k ↦
      if hk : k ∈ F.val then z ((eF F).symm ⟨k, hk⟩) else t₀ k
    refine ⟨t, hsub fun k hkI ↦ ?_, ?_⟩
    · simp only [t]
      split_ifs with hkF
      · have hmem := hzV ((eF F).symm ⟨k, hkF⟩)
        have heq : (eF F ((eF F).symm ⟨k, hkF⟩)).val = k := by simp
        have hkI' : k ∈ Iset := Finset.mem_coe.mp hkI
        simpa [heq, hkI'] using hmem
      · exact (hV k hkI).2
    · change π F t ∈ (Φ F '' K m)ᶜ
      have hπt : π F t = y := by
        ext j
        simp only [π, t, (eF F j).property, ↓reduceDIte]
        have heq : (eF F).symm ⟨(eF F j).val, (eF F j).property⟩ = j := by
          exact (eF F).symm_apply_apply j
        rw [heq]
        exact hzy j
      rw [hπt]
      exact hycompl
  have hinter_dense : Dense (⋂ p : idxType, G p) := dense_iInter_of_isOpen hGopen hGdense
  have hTne : Nonempty T := ⟨fun _ ↦ ⟨1 / 2, by norm_num, by norm_num⟩⟩
  obtain ⟨t, ht⟩ := hinter_dense.nonempty
  refine ⟨fun k ↦ (t k).val, fun k ↦ (t k).property, fun F hF ↦ ?_⟩
  ext x
  simp only [mem_iInter, mem_ofPred_eq, mem_empty_iff_false, iff_false]
  intro hall
  obtain ⟨m, hxm⟩ := mem_iUnion.mp (K.iUnion_eq.symm ▸ mem_univ x)
  have htm : t ∈ G (⟨F, hF⟩, m) := mem_iInter.mp ht (⟨F, hF⟩, m)
  apply htm
  refine ⟨x, hxm, ?_⟩
  ext j
  exact hall (eF ⟨F, hF⟩ j).val (eF ⟨F, hF⟩ j).property

/-- Inductive thickening of a closed cover `K` of order `≤ n + 1` inside a locally finite
precompact open cover `V` into an open cover `U'` of order `≤ n + 1` with `closure (U' k) ⊆ V k`. -/
private theorem exists_order_le_open_cover_of_closed [LocallyCompactSpace M] {n : ℕ}
    {K V : ℕ → Set M}
    (hKclosed : ∀ k, IsClosed (K k))
    (hKV : ∀ k, K k ⊆ V k)
    (hVopen : ∀ k, IsOpen (V k))
    (hVcomp : ∀ k, IsCompact (closure (V k)))
    (hVlf : LocallyFinite V)
    (hKcov : ⋃ k, K k = Set.univ)
    (hKord : ∀ F : Finset ℕ, F.card = n + 2 → (⋂ k ∈ F, K k) = ∅) :
    ∃ U' : ℕ → Set M,
      (∀ k, IsOpen (U' k)) ∧
      (∀ k, K k ⊆ U' k) ∧
      (∀ k, closure (U' k) ⊆ V k) ∧
      (⋃ k, U' k) = Set.univ ∧
      (∀ F : Finset ℕ, F.card = n + 2 → (⋂ k ∈ F, closure (U' k)) = ∅) := by
  let : SigmaCompactSpace M := inferInstance
  let : NormalSpace M := inferInstance
  let Step (m : ℕ) := { g : ℕ → Set M //
    (∀ k < m, IsOpen (g k) ∧ K k ⊆ g k ∧ closure (g k) ⊆ V k) ∧
    (∀ k ≥ m, g k = K k) ∧
    (∀ F : Finset ℕ, F.card = n + 2 → (⋂ k ∈ F, closure (g k)) = ∅) }
  have hstep : ∀ (m : ℕ) (s : Step m), ∃ s' : Step (m + 1), ∀ k < m, s'.val k = s.val k := by
    intro m ⟨g, hlt, hge, hord⟩
    -- Find all indices `j` whose `V j` intersects the compact set `closure (V m)`.
    have hfin_hits : {j : ℕ | (V j ∩ closure (V m)).Nonempty}.Finite := by
      choose N hN hNfin using hVlf
      obtain ⟨T, hT⟩ := (hVcomp m).elim_nhds_subcover N (fun x _ ↦ hN x)
      refine (T.finite_toSet.biUnion fun x _ ↦ hNfin x).subset ?_
      rintro j ⟨y, hyVj, hycl⟩
      obtain ⟨x, hxT, hyNx⟩ := mem_iUnion₂.mp (hT.2 hycl)
      exact mem_iUnion₂.mpr ⟨x, hxT, y, hyVj, hyNx⟩
    let S : Finset ℕ := hfin_hits.toFinset
    let badFinsets : Finset (Finset ℕ) := (S.erase m).powersetCard (n + 1)
    let C : Set M := ⋃ A ∈ badFinsets, ⋂ j ∈ A, closure (g j)
    have hCclosed : IsClosed C :=
      isClosed_biUnion_finset fun A _ ↦ isClosed_biInter fun j _ ↦ isClosed_closure
    have hKmC : Disjoint (K m) C := by
      rw [disjoint_iff_inter_eq_empty]
      ext x
      simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, C, mem_iUnion]
      intro hxm ⟨A, hAbad, hxA⟩
      have hmA : m ∉ A :=
        fun hm ↦ (Finset.mem_erase.mp ((Finset.mem_powersetCard.mp hAbad).1 hm)).1 rfl
      have hcard : (insert m A).card = n + 2 := by
        rw [Finset.card_insert_of_notMem hmA, (Finset.mem_powersetCard.mp hAbad).2]
      have hempty := hord (insert m A) hcard
      have hxin : x ∈ ⋂ k ∈ insert m A, closure (g k) := by
        refine mem_iInter₂.mpr fun k hk ↦ ?_
        rcases Finset.mem_insert.mp hk with hkm | hkA
        · rw [hkm, hge m le_rfl, (hKclosed m).closure_eq]
          exact hxm
        · exact mem_iInter₂.mp hxA k hkA
      rw [hempty] at hxin
      exact hxin
    have hsub : K m ⊆ V m ∩ Cᶜ := subset_inter (hKV m) hKmC.subset_compl_right
    obtain ⟨U_m, hUm_open, hKm_Um, hcl_Um⟩ :=
      normal_exists_closure_subset (hKclosed m) ((hVopen m).inter hCclosed.isOpen_compl) hsub
    refine ⟨⟨Function.update g m U_m, ?_, ?_, ?_⟩, fun k hk ↦ Function.update_of_ne hk.ne _ _⟩
    · intro k hk
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hkm | rfl
      · simpa [Function.update_of_ne hkm.ne] using hlt k hkm
      · simp only [Function.update_self]
        exact ⟨hUm_open, hKm_Um, hcl_Um.trans inter_subset_left⟩
    · intro k hk
      rw [Function.update_of_ne (by omega)]
      exact hge k (by omega)
    · intro F hF
      by_cases hmF : m ∈ F
      · ext x
        simp only [mem_iInter, mem_empty_iff_false, iff_false]
        intro hx
        have hxm : x ∈ closure U_m := by
          simpa [Function.update_self] using hx m hmF
        have hxmVm : x ∈ V m := (hcl_Um hxm).1
        have hxmC : x ∉ C := (hcl_Um hxm).2
        let A := F.erase m
        have hAsub : A ⊆ S.erase m := by
          intro j hj
          have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
          have hjF : j ∈ F := (Finset.mem_erase.mp hj).2
          have hxj : x ∈ closure (g j) := by
            simpa [Function.update_of_ne hjm] using hx j hjF
          have hxjVj : x ∈ V j := by
            by_cases hjm' : j < m
            · exact (hlt j hjm').2.2 hxj
            · rw [hge j (by omega), (hKclosed j).closure_eq] at hxj
              exact hKV j hxj
          refine Finset.mem_erase.mpr
            ⟨hjm, hfin_hits.mem_toFinset.mpr ⟨x, hxjVj, subset_closure hxmVm⟩⟩
        have hAbad : A ∈ badFinsets :=
          Finset.mem_powersetCard.mpr ⟨hAsub, by rw [Finset.card_erase_of_mem hmF, hF]; omega⟩
        apply hxmC
        refine mem_iUnion₂.mpr ⟨A, hAbad, mem_iInter₂.mpr fun j hj ↦ ?_⟩
        have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
        simpa [Function.update_of_ne hjm] using hx j (Finset.mem_erase.mp hj).2
      · have heq : (⋂ k ∈ F, closure (Function.update g m U_m k)) = ⋂ k ∈ F, closure (g k) :=
          Set.iInter₂_congr fun k hk ↦ by
            rw [Function.update_of_ne (by rintro rfl; exact hmF hk)]
        rw [heq]
        exact hord F hF
  have hKord_cl : ∀ F : Finset ℕ, F.card = n + 2 → (⋂ k ∈ F, closure (K k)) = ∅ := by
    intro F hF
    simpa only [(hKclosed _).closure_eq] using hKord F hF
  let s0 : Step 0 := ⟨K, fun k hk ↦ (Nat.not_lt_zero k hk).elim, fun _ _ ↦ rfl, hKord_cl⟩
  let seq : ∀ m : ℕ, Step m := Nat.rec s0 (fun m s ↦ (hstep m s).choose)
  have hseq_agree : ∀ {m₁ m₂ k : ℕ}, k < m₁ → m₁ ≤ m₂ → (seq m₂).val k = (seq m₁).val k := by
    intro m₁ m₂ k hk hle
    induction hle with
    | refl => rfl
    | @step m' hm' ih =>
      exact ((hstep m' (seq m')).choose_spec k (lt_of_lt_of_le hk hm')).trans ih
  let U' : ℕ → Set M := fun k ↦ (seq (k + 1)).val k
  refine ⟨U', ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    exact ((seq (k + 1)).property.1 k (Nat.lt_succ_self k)).1
  · intro k
    exact ((seq (k + 1)).property.1 k (Nat.lt_succ_self k)).2.1
  · intro k
    exact ((seq (k + 1)).property.1 k (Nat.lt_succ_self k)).2.2
  · rw [eq_univ_iff_forall]
    intro x
    obtain ⟨k, hxk⟩ := mem_iUnion.mp (hKcov.symm ▸ mem_univ x)
    exact mem_iUnion.mpr ⟨k, ((seq (k + 1)).property.1 k (Nat.lt_succ_self k)).2.1 hxk⟩
  · intro F hF
    let M₀ : ℕ := F.sup id + 1
    have heq : (⋂ k ∈ F, closure (U' k)) = ⋂ k ∈ F, closure ((seq M₀).val k) := by
      refine Set.iInter₂_congr fun k hk ↦ ?_
      have hkm : k + 1 ≤ M₀ := Nat.succ_le_succ (Finset.le_sup (f := id) hk)
      rw [hseq_agree (Nat.lt_succ_self k) hkm]
    rw [heq]
    exact (seq M₀).property.2.2 F hF

end Helpers

/-- **Colorable open refinement of an `n`-manifold**: every open cover `{W i}` of a
second-countable Hausdorff smooth `n`-manifold `M` admits a locally finite precompact open
refinement partitioned into `n + 1` colors `c : Fin (n + 1)` of pairwise disjoint open sets
`U c k` (`k : ℕ`). -/
theorem exists_colorable_open_refinement
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
    {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [T2Space M] [SecondCountableTopology M]
    [IsManifold I ∞ M]
    {ι : Type*} {W : ι → Set M} (hWopen : ∀ i, IsOpen (W i)) (hWcov : ⋃ i, W i = Set.univ) :
    ∃ U : Fin (Module.finrank ℝ E + 1) → ℕ → Set M,
      (∀ c k, IsOpen (U c k)) ∧
      (∀ c k, IsCompact (closure (U c k))) ∧
      (∀ c k, (U c k).Nonempty → ∃ i, closure (U c k) ⊆ W i) ∧
      (∀ c, Pairwise fun k₁ k₂ ↦ Disjoint (U c k₁) (U c k₂)) ∧
      (∀ c, LocallyFinite fun k ↦ U c k) ∧
      (⋃ c, ⋃ k, U c k) = Set.univ := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace H M
  let : SigmaCompactSpace M := inferInstance
  let n : ℕ := Module.finrank ℝ E
  -- Step 1: Locally finite precompact open cover `V` with shrunken cover `W'`.
  obtain ⟨W', V, hW'open, hVopen, hW'V, hVcomp, hVW, hW'cov, hVlf⟩ :=
    exists_locallyFinite_double_cover hWopen hWcov
  -- Step 2: Smooth cutoffs `ψ k` equal to `0` on `closure (W' k)` with `closure {ψ k < 1} ⊆ V k`.
  have hcut : ∀ k : ℕ, ∃ ψ : M → ℝ, ContMDiff I 𝓘(ℝ) ∞ ψ ∧
      (∀ x, ψ x ∈ Icc 0 1) ∧
      (∀ x ∈ closure (W' k), ψ x = 0) ∧
      closure {x | ψ x < 1} ⊆ V k := by
    intro k
    obtain ⟨f, hf_sm, hf_range, hf_tsupp, hf_one⟩ :=
      isClosed_closure.exists_contMDiff_tsupport_subset_eq_one_iff (I := I) (hVopen k) (hW'V k)
    refine ⟨fun x ↦ 1 - f x, contMDiff_const.sub hf_sm, fun x ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · constructor <;> linarith [(hf_range x).1, (hf_range x).2]
    · dsimp only
      rw [(hf_one x).mp hx, sub_self]
    · refine (closure_mono (s := {x | (1 - f x) < 1}) (t := support f) fun x hx ↦ ?_).trans hf_tsupp
      change f x ≠ 0
      have hx' : 1 - f x < 1 := hx
      linarith
  choose ψ hψsm hψrange hψzero hψsupp using hcut
  -- Step 3: Baire + Sard thresholds `t k ∈ [1/4, 3/4]` with empty `(n + 1)`-fold intersections.
  obtain ⟨t, htIcc, htord⟩ := exists_baire_level_thresholds (I := I) ψ hψsm
  -- Step 4: Compact cover `K k := closure (O k) \ ⋃ j < k, O j` of order `≤ n + 1`.
  let O : ℕ → Set M := fun k ↦ {x | ψ k x < t k}
  have hOopen : ∀ k, IsOpen (O k) := fun k ↦ isOpen_lt (hψsm k).continuous continuous_const
  have hW'O : ∀ k, W' k ⊆ O k := fun k x hx ↦ by
    change ψ k x < t k
    rw [hψzero k x (subset_closure hx)]
    linarith [(htIcc k).1]
  have hOcl_sub : ∀ k, closure (O k) ⊆ V k := fun k ↦
    (closure_mono (s := O k) (t := {x | ψ k x < 1}) fun x hx ↦
      lt_of_lt_of_le (show ψ k x < t k from hx) (by linarith [(htIcc k).2])).trans (hψsupp k)
  let K : ℕ → Set M := fun k ↦ closure (O k) \ ⋃ j < k, O j
  have hKclosed : ∀ k, IsClosed (K k) := fun k ↦
    isClosed_closure.sdiff (isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ hOopen j)
  have hKV : ∀ k, K k ⊆ V k := fun k ↦ sdiff_subset.trans (hOcl_sub k)
  have hKcov : ⋃ k, K k = Set.univ := by
    rw [eq_univ_iff_forall]
    intro x
    have hex : ∃ k, x ∈ closure (O k) := by
      obtain ⟨k, hxk⟩ := mem_iUnion.mp (hW'cov.symm ▸ mem_univ x)
      exact ⟨k, subset_closure (hW'O k hxk)⟩
    let k₀ := Nat.find hex
    refine mem_iUnion.mpr ⟨k₀, Nat.find_spec hex, ?_⟩
    simp only [mem_iUnion, not_exists]
    intro j hj hxj
    exact Nat.find_min hex hj (subset_closure hxj)
  have hKord : ∀ F : Finset ℕ, F.card = n + 2 → (⋂ k ∈ F, K k) = ∅ := by
    intro F hF
    have hFne : F.Nonempty := Finset.card_pos.mp (by omega)
    let m : ℕ := F.max' hFne
    let F' : Finset ℕ := F.erase m
    have hmF : m ∈ F := Finset.max'_mem F hFne
    have hF'card : F'.card = n + 1 := by
      rw [Finset.card_erase_of_mem hmF, hF]
      omega
    ext x
    simp only [mem_iInter, mem_empty_iff_false, iff_false]
    intro hx
    have hxm : x ∈ K m := hx m hmF
    have hlvl : x ∈ ⋂ j ∈ F', {y : M | ψ j y = t j} := by
      refine mem_iInter₂.mpr fun j hj ↦ ?_
      have hjm : j ≠ m := (Finset.mem_erase.mp hj).1
      have hjF : j ∈ F := (Finset.mem_erase.mp hj).2
      have hjlt : j < m := lt_of_le_of_ne (Finset.le_max' F j hjF) hjm
      have hxnotOj : x ∉ O j := fun hOj ↦ hxm.2 (mem_iUnion₂.mpr ⟨j, hjlt, hOj⟩)
      have hxle : ψ j x ≤ t j := by
        have hsub : closure (O j) ⊆ {y : M | ψ j y ≤ t j} :=
          closure_minimal (fun y (hy : ψ j y < t j) ↦ hy.le)
            (isClosed_le (hψsm j).continuous continuous_const)
        exact hsub (hx j hjF).1
      have hxge : t j ≤ ψ j x := not_lt.mp hxnotOj
      exact le_antisymm hxle hxge
    rw [htord F' hF'card] at hlvl
    exact hlvl
  -- Step 5: Inductively thicken `K` to open `U'` of order `≤ n + 1` with `closure (U' k) ⊆ V k`.
  obtain ⟨U', hU'open, -, hU'V, hU'cov, hU'ord⟩ :=
    exists_order_le_open_cover_of_closed hKclosed hKV hVopen hVcomp hVlf hKcov hKord
  -- Step 6: Partition of unity subordinate to `U'`, and barycentric open stars `B A`.
  obtain ⟨ρ, hρsub⟩ :=
    SmoothPartitionOfUnity.exists_isSubordinate I isClosed_univ U' hU'open (by rw [hU'cov])
  let B : Finset ℕ → Set M := fun A ↦
    {x : M | (∀ i ∈ A, 0 < ρ i x) ∧ (∀ i ∈ A, ∀ j ∉ A, ρ j x < ρ i x)}
  have hBopen : ∀ A : Finset ℕ, IsOpen (B A) := by
    intro A
    rw [isOpen_iff_mem_nhds]
    intro x hx
    obtain ⟨N, hN, hNfin⟩ := ρ.locallyFinite x
    let S : Finset ℕ := hNfin.toFinset
    let Wx : Set M := (⋂ i ∈ A, {y | 0 < ρ i y}) ∩
      (⋂ i ∈ A, ⋂ j ∈ S \ A, {y | ρ j y < ρ i y})
    have hWx_open : IsOpen Wx :=
      (isOpen_biInter_finset fun i _ ↦ isOpen_lt continuous_const (ρ i).contMDiff.continuous).inter
        (isOpen_biInter_finset fun i _ ↦ isOpen_biInter_finset fun j _ ↦
          isOpen_lt (ρ j).contMDiff.continuous (ρ i).contMDiff.continuous)
    have hxWx : x ∈ Wx := ⟨mem_iInter₂.mpr hx.1, mem_iInter₂.mpr fun i hi ↦
      mem_iInter₂.mpr fun j hj ↦ hx.2 i hi j (Finset.mem_sdiff.mp hj).2⟩
    refine Filter.mem_of_superset (Filter.inter_mem hN (hWx_open.mem_nhds hxWx)) ?_
    rintro y ⟨hyN, hy1, hy2⟩
    refine ⟨fun i hi ↦ mem_iInter₂.mp hy1 i hi, fun i hi j hjA ↦ ?_⟩
    by_cases hjS : j ∈ S
    · exact mem_iInter₂.mp (mem_iInter₂.mp hy2 i hi) j (Finset.mem_sdiff.mpr ⟨hjS, hjA⟩)
    · have hzero : ρ j y = 0 := by
        by_contra hne
        exact hjS (hNfin.mem_toFinset.mpr ⟨y, hne, hyN⟩)
      rw [hzero]
      exact mem_iInter₂.mp hy1 i hi
  have hBsub : ∀ {A : Finset ℕ} {i : ℕ}, i ∈ A → closure (B A) ⊆ V i := by
    intro A i hi
    have h1 : B A ⊆ support (ρ i) := fun x hx ↦ (hx.1 i hi).ne'
    exact (closure_mono h1).trans ((hρsub i).trans (subset_closure.trans (hU'V i)))
  have hBdisj : ∀ {A₁ A₂ : Finset ℕ}, A₁.card = A₂.card → A₁ ≠ A₂ → Disjoint (B A₁) (B A₂) := by
    intro A₁ A₂ hcard hne
    rw [disjoint_iff_inter_eq_empty]
    ext x
    simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and]
    intro hx1 hx2
    have hnot1 : ¬ A₁ ⊆ A₂ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard.ge)
    have hnot2 : ¬ A₂ ⊆ A₁ := fun hsub ↦ hne (Finset.eq_of_subset_of_card_le hsub hcard.le).symm
    obtain ⟨i, hi1, hi2⟩ := Finset.not_subset.mp hnot1
    obtain ⟨j, hj2, hj1⟩ := Finset.not_subset.mp hnot2
    linarith [hx1.2 i hi1 j hj1, hx2.2 j hj2 i hi2]
  -- Step 7: Enumerate `Finset ℕ` into `ℕ` and group by color `c = A.card - 1`.
  obtain ⟨enc, henc⟩ := exists_injective_nat (Finset ℕ)
  let pick : ℕ → Option (Finset ℕ) := fun k ↦
    if h : ∃ A : Finset ℕ, enc A = k then some h.choose else none
  have hpick_enc : ∀ A : Finset ℕ, pick (enc A) = some A := by
    intro A
    have hex : ∃ B : Finset ℕ, enc B = enc A := ⟨A, rfl⟩
    simp only [pick, hex, ↓reduceDIte, Option.some.injEq]
    exact henc hex.choose_spec
  have hpick_some : ∀ {k : ℕ} {A : Finset ℕ}, pick k = some A → enc A = k := by
    intro k A hp
    simp only [pick] at hp
    split_ifs at hp with hex
    cases hp
    exact hex.choose_spec
  let U : Fin (n + 1) → ℕ → Set M := fun c k ↦
    match pick k with
    | some A => if A.card = c.val + 1 then B A else ∅
    | none => ∅
  refine ⟨U, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro c k
    simp only [U]
    cases pick k with
    | none => exact isOpen_empty
    | some A =>
      dsimp only
      split_ifs <;> [exact hBopen A; exact isOpen_empty]
  · intro c k
    simp only [U]
    cases pick k with
    | none => simp
    | some A =>
      dsimp only
      split_ifs with hcard
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        exact (hVcomp i).of_isClosed_subset isClosed_closure ((hBsub hi).trans subset_closure)
      · simp
  · intro c k hk
    simp only [U] at hk ⊢
    cases hp : pick k with
    | none => simp [hp] at hk
    | some A =>
      simp only [hp] at hk ⊢
      split_ifs at hk ⊢ with hcard
      · obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < A.card)
        have hVi_ne : (V i).Nonempty := hk.mono (subset_closure.trans (hBsub hi))
        obtain ⟨j, hj⟩ := hVW i hVi_ne
        exact ⟨j, (hBsub hi).trans (subset_closure.trans hj)⟩
      · exact (Set.not_nonempty_empty hk).elim
  · intro c k₁ k₂ hne
    simp only [U]
    cases hp1 : pick k₁ with
    | none => exact empty_disjoint _
    | some A₁ =>
      cases hp2 : pick k₂ with
      | none => exact disjoint_empty _
      | some A₂ =>
        dsimp only
        split_ifs with hc1 hc2
        · have hAneq : A₁ ≠ A₂ := fun heq ↦ hne ((hpick_some hp1).symm.trans (heq ▸ hpick_some hp2))
          exact hBdisj (hc1.trans hc2.symm) hAneq
        · exact disjoint_empty _
        · exact empty_disjoint _
        · exact empty_disjoint _
  · intro c x
    obtain ⟨N, hN, hNfin⟩ := hVlf x
    let S : Finset ℕ := hNfin.toFinset
    refine ⟨N, hN, ((S.powerset.image enc : Finset ℕ).finite_toSet).subset ?_⟩
    intro k hk
    rcases hk with ⟨y, hyU, hyN⟩
    simp only [U] at hyU
    cases hp : pick k with
    | none => simp [hp] at hyU
    | some A =>
      simp only [hp] at hyU
      split_ifs at hyU with hcard
      · refine Finset.mem_coe.mpr
          (Finset.mem_image.mpr ⟨A, Finset.mem_powerset.mpr ?_, hpick_some hp⟩)
        intro i hi
        exact hNfin.mem_toFinset.mpr ⟨y, hBsub hi (subset_closure hyU), hyN⟩
      · exact hyU.elim
  · rw [eq_univ_iff_forall]
    intro x
    have hsupp_fin : {i : ℕ | 0 < ρ i x}.Finite :=
      (ρ.locallyFinite.point_finite x).subset fun i (hi : 0 < ρ i x) ↦ hi.ne'
    let A : Finset ℕ := hsupp_fin.toFinset
    have hAne : A.Nonempty := by
      by_contra hAempty
      rw [Finset.not_nonempty_iff_eq_empty] at hAempty
      have hall0 : ∀ i, ρ i x = 0 := by
        intro i
        have hle : ρ i x ≤ 0 := by
          by_contra hpos
          have hiA : i ∈ A := hsupp_fin.mem_toFinset.mpr (lt_of_not_ge hpos)
          rw [hAempty] at hiA
          exact Finset.notMem_empty i hiA
        exact le_antisymm hle (ρ.nonneg i x)
      have hsum : ∑ᶠ i, ρ i x = 0 := by simp [hall0]
      linarith [ρ.sum_eq_one (mem_univ x)]
    have hAcard_le : A.card ≤ n + 1 := by
      by_contra hgt
      have hge : n + 2 ≤ A.card := by omega
      obtain ⟨F, hFA, hFcard⟩ := Finset.exists_subset_card_eq hge
      have hxF : x ∈ ⋂ i ∈ F, closure (U' i) := by
        refine mem_iInter₂.mpr fun i hi ↦ ?_
        have hpos : 0 < ρ i x := hsupp_fin.mem_toFinset.mp (hFA hi)
        exact subset_closure (hρsub i (subset_closure hpos.ne'))
      rw [hU'ord F hFcard] at hxF
      exact hxF
    have hApos : 0 < A.card := Finset.card_pos.mpr hAne
    let c : Fin (n + 1) := ⟨A.card - 1, by omega⟩
    refine mem_iUnion.mpr ⟨c, mem_iUnion.mpr ⟨enc A, ?_⟩⟩
    have hc_eq : A.card = c.val + 1 := by simp [c]; omega
    simp only [U, hpick_enc, hc_eq, ↓reduceIte]
    refine ⟨fun i hi ↦ hsupp_fin.mem_toFinset.mp hi, fun i hi j hj ↦ ?_⟩
    have hzero : ρ j x = 0 := by
      have hnotpos : ¬ 0 < ρ j x := fun hpos ↦ hj (hsupp_fin.mem_toFinset.mpr hpos)
      exact le_antisymm (not_lt.mp hnotpos) (ρ.nonneg j x)
    rw [hzero]
    exact hsupp_fin.mem_toFinset.mp hi

end TauCeti
