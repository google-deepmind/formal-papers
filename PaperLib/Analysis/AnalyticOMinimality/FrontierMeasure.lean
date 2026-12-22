module

public import PaperLib.Analysis.AnalyticOMinimality.RankStratification

/-!
# Frontier Measure-Zero Theorem for Compact Hausdorff Limits (`ℋ_n(D)`)

This module proves the uniform parametric frontier witness and the frontier measure-zero theorem
for compact Hausdorff limits `ℋ_n(D)`.

## Main Results
- `Real.exists_uniform_box_components_proj`: uniform connected-component bound for intersections
  of projected Pfaffian fibers with arbitrary closed boxes.
- `Real.exists_uniform_frontier_witness`: uniform `D`-definable frontier witness `S'` for any
  Pfaffian family `F(w)`.
- `Real.IsCompactLimit.exists_frontier_subset_zero_volume`: for every `A ∈ ℋ_n(D)`, there exists
  `Z ∈ ℋ_n(D)` with `frontier A ⊆ Z` and `volume Z = 0`.
-/

open Set Filter Topology MeasureTheory
open scoped Matrix

@[expose] public section

namespace Real

/-! ### 4. Uniform Box Component Bound & Uniform Frontier Witness -/

/-- For any `D`-definable Pfaffian family `S ⊆ Fin (p + (n + r)) → ℝ`, the intersections of the
projected fibers `F w` with arbitrary closed coordinate boxes `∏ [lo i, hi i]` have uniformly
bounded numbers of connected components. -/
theorem exists_uniform_box_components_proj {D : OMinimalStructure} {p n r k : ℕ}
    {S : Set (Fin (p + (n + r)) → ℝ)} (hS : D.IsDefinable S)
    {U : Fin k → Set (Fin (n + r) → ℝ)} {a : Fin k → (Fin (n + r) → ℝ) → Fin (n + r) → ℝ}
    {L : Fin k → Set (Fin (n + r) → ℝ)}
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) :
    ∃ N : ℕ, ∀ (w : Fin p → ℝ) (lo hi : Fin n → ℝ),
      HasBoundedComponents N
        (((OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
            {y : Fin (n + r) → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}) ∩
          Set.pi Set.univ fun i ↦ Icc (lo i) (hi i)) := by
  let S_box : Set (Fin ((p + (n + n)) + (n + r)) → ℝ) :=
    {z |
      let w := OMinimalStructure.splitLeft (p := p) (n := n + n)
        (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z)
      let lo := OMinimalStructure.splitLeft (p := n) (n := n)
        (OMinimalStructure.splitRight (p := p) (n := n + n)
          (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z))
      let hi := OMinimalStructure.splitRight (p := n) (n := n)
        (OMinimalStructure.splitRight (p := p) (n := n + n)
          (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z))
      let y := OMinimalStructure.splitRight (p := p + (n + n)) (n := n + r) z
      Fin.append w y ∈ S ∧
        ∀ i : Fin n, lo i ≤ OMinimalStructure.squash (y (Fin.castAdd r i)) ∧
          OMinimalStructure.squash (y (Fin.castAdd r i)) ≤ hi i}
  have hS_box_def : D.IsDefinable S_box := by
    let M := (p + (n + n)) + (n + r)
    have huniv : D.IsDefinable (Set.univ : Set (Fin M → ℝ)) :=
      OMinimalStructure.IsDefinable.univ D M
    let fS : (Fin M → ℝ) → Fin (p + (n + r)) → ℝ := fun z ↦
      Fin.append
        (OMinimalStructure.splitLeft (p := p) (n := n + n)
          (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z))
        (OMinimalStructure.splitRight (p := p + (n + n)) (n := n + r) z)
    have hfS_def : D.IsDefinableMap Set.univ fS := by
      refine ⟨huniv, fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx⟩
      · exact (OMinimalStructure.IsDefinableFun.proj huniv
          (Fin.castAdd (n + r) (Fin.castAdd (n + n) a))).congr fun z _ ↦ by
            simp only [fS, Fin.append_left]; rfl
      · exact (OMinimalStructure.IsDefinableFun.proj huniv
          (Fin.natAdd (p + (n + n)) b)).congr fun z _ ↦ by
            simp only [fS, Fin.append_right]; rfl
    have h1 : D.IsDefinable {z : Fin M → ℝ | fS z ∈ S} :=
      (OMinimalStructure.IsDefinable.preimage_map hfS_def hS).of_eq (by ext z; simp)
    have hsq : ∀ i : Fin n, D.IsDefinableFun Set.univ
        (fun z : Fin M → ℝ ↦ OMinimalStructure.squash
          (OMinimalStructure.splitRight (p := p + (n + n)) (n := n + r) z (Fin.castAdd r i))) :=
      fun i ↦ (OMinimalStructure.IsDefinableFun.comp_map
        (OMinimalStructure.IsDefinableFun.squash_unary D)
        ⟨huniv, fun _ : Fin 1 ↦ OMinimalStructure.IsDefinableFun.proj huniv
          (Fin.natAdd (p + (n + n)) (Fin.castAdd r i))⟩
        (fun _ _ ↦ Set.mem_univ _)).congr fun _ _ ↦ rfl
    have hlo : ∀ i : Fin n, D.IsDefinableFun Set.univ (fun z : Fin M → ℝ ↦
        OMinimalStructure.splitLeft (p := n) (n := n)
          (OMinimalStructure.splitRight (p := p) (n := n + n)
            (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z)) i) := fun i ↦
      (OMinimalStructure.IsDefinableFun.proj huniv
        (Fin.castAdd (n + r) (Fin.natAdd p (Fin.castAdd n i)))).congr fun z _ ↦ by
          rfl
    have hhi : ∀ i : Fin n, D.IsDefinableFun Set.univ (fun z : Fin M → ℝ ↦
        OMinimalStructure.splitRight (p := n) (n := n)
          (OMinimalStructure.splitRight (p := p) (n := n + n)
            (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z)) i) := fun i ↦
      (OMinimalStructure.IsDefinableFun.proj huniv
        (Fin.castAdd (n + r) (Fin.natAdd p (Fin.natAdd n i)))).congr fun z _ ↦ by
          rfl
    have h2 : D.IsDefinable (⋂ i : Fin n,
        {z : Fin M → ℝ |
          OMinimalStructure.splitLeft (p := n) (n := n)
            (OMinimalStructure.splitRight (p := p) (n := n + n)
              (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z)) i ≤
            OMinimalStructure.squash
              (OMinimalStructure.splitRight (p := p + (n + n)) (n := n + r) z (Fin.castAdd r i))} ∩
        {z : Fin M → ℝ |
          OMinimalStructure.squash
            (OMinimalStructure.splitRight (p := p + (n + n)) (n := n + r) z (Fin.castAdd r i)) ≤
          OMinimalStructure.splitRight (p := n) (n := n)
            (OMinimalStructure.splitRight (p := p) (n := n + n)
              (OMinimalStructure.splitLeft (p := p + (n + n)) (n := n + r) z)) i}) :=
      OMinimalStructure.IsDefinable.iInter_fin fun i ↦
        ((OMinimalStructure.IsDefinable.le_fun (hlo i) (hsq i)).of_eq (by ext z; simp)).inter
          ((OMinimalStructure.IsDefinable.le_fun (hsq i) (hhi i)).of_eq (by ext z; simp))
    exact (h1.inter h2).of_eq (by
      ext z; simp only [S_box, fS, Set.mem_inter_iff, Set.mem_iInter, Set.mem_ofPred_eq]; rfl)
  obtain ⟨N, hN⟩ := khovanskii_rolle_uniform_fibers hS_box_def
    hU_def hU_open ha_def ha_cd ha_nz hL
  refine ⟨N, fun w lo hi ↦ ?_⟩
  let w' : Fin (p + (n + n)) → ℝ := Fin.append w (Fin.append lo hi)
  have hπ_cont : Continuous
      (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) :=
    (continuous_pi fun i ↦ continuous_apply (Fin.castAdd r i)).comp
      (OMinimalStructure.contDiff_squashPi (n + r)).continuous
  have hImg := (hN w').image hπ_cont.continuousOn
  have hEq : (OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
      {y : Fin (n + r) → ℝ | Fin.append w' y ∈ S_box ∧ ∀ j : Fin k, y ∈ L j} =
      ((OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi) ''
          {y : Fin (n + r) → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}) ∩
        Set.pi Set.univ fun i ↦ Icc (lo i) (hi i) := by
    ext x
    simp only [Set.mem_image, Set.mem_inter_iff, Set.mem_pi, Set.mem_univ, forall_const,
      Set.mem_Icc, S_box, w', OMinimalStructure.splitLeft_append,
      OMinimalStructure.splitRight_append, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨y, ⟨⟨hSy, hbox⟩, hyL⟩, rfl⟩
      exact ⟨⟨y, ⟨hSy, hyL⟩, rfl⟩, fun i ↦ hbox i⟩
    · rintro ⟨⟨y, ⟨hSy, hyL⟩, rfl⟩, hbox⟩
      exact ⟨y, ⟨⟨hSy, fun i ↦ hbox i⟩, hyL⟩, rfl⟩
  rwa [hEq] at hImg

private lemma frontier_iUnion_fin_closed {n : ℕ} {ι : Type*} [Finite ι]
    {A : ι → Set (Fin n → ℝ)} (hcl : ∀ α, IsClosed (A α)) :
    frontier (⋃ α, A α) ⊆ ⋃ α, frontier (A α) := by
  intro x hx
  have hcl_U : IsClosed (⋃ α, A α) := isClosed_iUnion_of_finite hcl
  have hxU : x ∈ ⋃ α, A α := hcl_U.closure_eq ▸ hx.1
  obtain ⟨α, hxα⟩ := Set.mem_iUnion.mp hxU
  refine Set.mem_iUnion.mpr ⟨α, subset_closure hxα, fun hint ↦ hx.2 ?_⟩
  exact interior_mono (Set.subset_iUnion A α) hint

/-- **Uniform Parametric Frontier Witness**: given any `D`-definable family
`S ⊆ Fin (p + (n + r)) → ℝ` and Rolle leaves `(U, a, L)` on `Fin (n + r) → ℝ`, there exists a
`D`-definable set `S' ⊆ Fin ((p + 1) + (n + r)) → ℝ` such that:
1. Every projected critical fiber `K w R` has Lebesgue measure zero;
2. For every parameter `w`, there exists a sequence of compact subsets `A_seq m ⊆ F w` and
   cutoffs `R_seq m` such that `HausdorffLimit A_seq (closure (F w))` and
   `frontier (A_seq m) ⊆ K w (R_seq m)` for all `m`. -/
theorem exists_uniform_frontier_witness {D : OMinimalStructure} {p n r k : ℕ}
    {S : Set (Fin (p + (n + r)) → ℝ)} (hS : D.IsDefinable S)
    {U : Fin k → Set (Fin (n + r) → ℝ)} {a : Fin k → (Fin (n + r) → ℝ) → Fin (n + r) → ℝ}
    {L : Fin k → Set (Fin (n + r) → ℝ)}
    (hU_def : ∀ j, D.IsDefinable (U j)) (hU_open : ∀ j, IsOpen (U j))
    (ha_def : ∀ j, D.IsDefinableMap (U j) (a j)) (ha_cd : ∀ j, ContDiffOn ℝ 1 (a j) (U j))
    (ha_nz : ∀ j, ∀ y ∈ U j, a j y ≠ 0) (hL : ∀ j, IsRolleLeaf (U j) (a j) (L j)) :
    let pr := OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi
    ∃ S' : Set (Fin ((p + 1) + (n + r)) → ℝ),
      D.IsDefinable S' ∧
      (∀ (w : Fin p → ℝ) (R : ℝ), volume (pr ''
        {y : Fin (n + r) → ℝ | Fin.append (Fin.snoc w R) y ∈ S' ∧ ∀ j : Fin k, y ∈ L j}) = 0) ∧
      (∀ w : Fin p → ℝ,
        ∃ (R_seq : ℕ → ℝ) (A_seq : ℕ → Set (Fin n → ℝ)),
          (∀ m, A_seq m ⊆ pr '' {y | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}) ∧
          (∀ m, IsCompact (A_seq m)) ∧
          HausdorffLimit A_seq
            (closure (pr '' {y | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j})) ∧
          (∀ m, frontier (A_seq m) ⊆ pr ''
            {y : Fin (n + r) → ℝ |
              Fin.append (Fin.snoc w (R_seq m)) y ∈ S' ∧ ∀ j : Fin k, y ∈ L j})) := by
  intro pr
  by_cases hn0 : n = 0
  · subst hn0
    refine ⟨∅, OMinimalStructure.IsDefinable.empty D _, fun w R ↦ by simp, fun w ↦ ?_⟩
    let Fw := pr '' {y : Fin (0 + r) → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}
    have hFw_cl : IsClosed Fw := by
      by_cases hne : Fw.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have : Fw = Set.univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
        rw [this]; exact isClosed_univ
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact isClosed_empty
    have hFw_op : IsOpen Fw := by
      by_cases hne : Fw.Nonempty
      · obtain ⟨x, hx⟩ := hne
        have : Fw = Set.univ := Set.eq_univ_of_forall fun y ↦ (Subsingleton.elim x y) ▸ hx
        rw [this]; exact isOpen_univ
      · rw [Set.not_nonempty_iff_eq_empty] at hne; rw [hne]; exact isOpen_empty
    have hFw_sub : Fw ⊆ closedCube 0 := by
      rintro _ ⟨y, _, rfl⟩; exact squashPi_mem_closedCube _
    refine ⟨fun _ ↦ 0, fun _ ↦ Fw, fun _ ↦ Subset.rfl,
      fun _ ↦ (isCompact_closedCube 0).of_isClosed_subset hFw_cl hFw_sub, ?_, fun _ ↦ ?_⟩
    · rw [hFw_cl.closure_eq]
      exact HausdorffLimit.const Fw
    · rw [frontier, hFw_cl.closure_eq, hFw_op.interior_eq, Set.sdiff_self]
      exact empty_subset _
  · -- Main case `n ≥ 1`. Restrict `S` to `S₀ := S ∩ ⋂ j, splitRight ⁻¹' U j`.
    let S₀ : Set (Fin (p + (n + r)) → ℝ) :=
      S ∩ ⋂ j : Fin k, {z | OMinimalStructure.splitRight (p := p) (n := n + r) z ∈ U j}
    have hS₀_def : D.IsDefinable S₀ :=
      hS.inter (OMinimalStructure.IsDefinable.iInter_fin fun j ↦ (hU_def j).preimage_splitRight)
    have hmapsS₀ : ∀ z ∈ S₀, ∀ j : Fin k,
        OMinimalStructure.splitRight (p := p) (n := n + r) z ∈ U j :=
      fun _ hz j ↦ Set.mem_iInter.mp hz.2 j
    obtain ⟨cells, hcells_cov⟩ := exists_rank_stratified_cells hS₀_def hmapsS₀ ha_def
    have hπ_cd : ContDiff ℝ 2 pr :=
      (contDiff_pi.mpr fun i ↦ contDiff_apply ℝ (fun _ : Fin (n + r) ↦ ℝ) (Fin.castAdd r i)).comp
        ((OMinimalStructure.contDiff_squashPi (n + r)).of_le (by simp))
    have hπ_def : D.IsDefinableMap Set.univ pr := by
      refine ⟨OMinimalStructure.IsDefinable.univ D (n + r), fun i ↦ ?_⟩
      exact ((OMinimalStructure.IsDefinableMap.squashPi D (n + r)).2 (Fin.castAdd r i)).congr
        fun y _ ↦ rfl
    -- Build per-cell definable sets `S₁(c)` and `S₂(c)` inside `Fin ((p + 1) + (n + r)) → ℝ`.
    let cellS : RankStratifiedCell D S₀ U a → Set (Fin ((p + 1) + (n + r)) → ℝ) := fun c ↦
      let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
      let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
      let f : (Fin (p + m) → ℝ) → Fin n → ℝ := fun z ↦ pr (c.Ψ z)
      let b : Fin k → (Fin (p + m) → ℝ) → Fin m → ℝ := fun j z ↦
        pullbackForm (fun u ↦ c.Ψ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
          (a j) (OMinimalStructure.splitRight (p := p) (n := m) z)
      let dρ : (Fin (p + m) → ℝ) → Fin m → ℝ := fun z t ↦
        fderiv ℝ (fun u ↦ c.ρ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
          (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single t 1)
      let df : Fin n → (Fin (p + m) → ℝ) → Fin m → ℝ := fun i z t ↦
        fderiv ℝ (fun u ↦ f (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u) i)
          (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single t 1)
      let Crit₁ : Set (Fin (p + m) → ℝ) :=
        {z ∈ c.Vfam | gramDet (Fin.append (fun r : Fin c.I.card ↦ b (eI r).val z)
          (fun i : Fin n ↦ df i z)) = 0}
      let Crit₂ : Set (Fin (p + m) → ℝ) :=
        {z ∈ c.Vfam | gramDet (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z)) ≠ 0 ∧
          gramDet (Fin.append
            (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z))
            (fun i : Fin n ↦ df i z)) = 0}
      {x : Fin ((p + 1) + (n + r)) → ℝ |
        let w := Fin.init (OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x)
        let R := OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x (Fin.last p)
        let y := OMinimalStructure.splitRight (p := p + 1) (n := n + r) x
        let z := Fin.append w ((c.τ.rightSuffix (p := p) (n := n + r)).openProj y)
        Fin.append w y ∈ c.C ∧ (z ∈ Crit₁ ∨ (z ∈ Crit₂ ∧ c.ρ z = R))}
    -- Definability of `cellS c` for every cell `c`.
    have hcellS_def : ∀ c : RankStratifiedCell D S₀ U a, D.IsDefinable (cellS c) := by
      intro c
      let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
      let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
      let f : (Fin (p + m) → ℝ) → Fin n → ℝ := fun z ↦ pr (c.Ψ z)
      have hΨ_maps : ∀ z ∈ c.Vfam, ∀ j : Fin k, c.Ψ z ∈ U j := by
        intro z hz j
        have hz' : Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z)
            (OMinimalStructure.splitRight (p := p) (n := m) z) ∈ c.Vfam := by
          simpa [OMinimalStructure.append_splitLeft_splitRight] using hz
        have hUmem := hmapsS₀ _ (c.hC_sub (c.hΨ_in _ _ hz').1) j
        simpa [OMinimalStructure.splitRight_append,
          OMinimalStructure.append_splitLeft_splitRight] using hUmem
      have hf_def : D.IsDefinableMap c.Vfam f :=
        ⟨c.hVfam_def, fun i ↦ (hπ_def.2 i).comp_map c.hΨ_def fun _ _ ↦ trivial⟩
      have hf_cd : ∀ w : Fin p → ℝ, ContDiffOn ℝ 2 (fun u ↦ f (Fin.append w u))
          {u | Fin.append w u ∈ c.Vfam} :=
        fun w ↦ hπ_cd.comp_contDiffOn (c.hΨ_cd w)
      let b : Fin k → (Fin (p + m) → ℝ) → Fin m → ℝ := fun j z ↦
        pullbackForm (fun u ↦ c.Ψ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
          (a j) (OMinimalStructure.splitRight (p := p) (n := m) z)
      let dρ : (Fin (p + m) → ℝ) → Fin m → ℝ := fun z t ↦
        fderiv ℝ (fun u ↦ c.ρ (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u))
          (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single t 1)
      let df : Fin n → (Fin (p + m) → ℝ) → Fin m → ℝ := fun i z t ↦
        fderiv ℝ (fun u ↦ f (Fin.append (OMinimalStructure.splitLeft (p := p) (n := m) z) u) i)
          (OMinimalStructure.splitRight (p := p) (n := m) z) (Pi.single t 1)
      have hb_def : ∀ j t, D.IsDefinableFun c.Vfam (fun z ↦ b j z t) := fun j t ↦
        isDefinableFun_pullbackForm c.hVfam_open c.hΨ_def c.hΨ_cd (ha_def j)
          (fun z hz ↦ hΨ_maps z hz j) t
      have hdρ_def : ∀ t, D.IsDefinableFun c.Vfam (fun z ↦ dρ z t) := fun t ↦
        isDefinableFun_fderiv_single_right c.hVfam_open c.hρ_def
          (fun w ↦ (c.hρ_cd w).of_le (by norm_num)) t
      have hdf_def : ∀ i t, D.IsDefinableFun c.Vfam (fun z ↦ df i z t) := fun i t ↦
        isDefinableFun_fderiv_single_right c.hVfam_open (hf_def.2 i)
          (fun w ↦ contDiffOn_pi.mp ((hf_cd w).of_le (by norm_num)) i) t
      have hCrit₁_def : D.IsDefinable {z ∈ c.Vfam |
          gramDet (Fin.append (fun r : Fin c.I.card ↦ b (eI r).val z)
            (fun i : Fin n ↦ df i z)) = 0} := by
        have hg := isDefinableFun_gramDet c.hVfam_def
          (v := fun idx z ↦ Fin.append (fun r : Fin c.I.card ↦ b (eI r).val z)
            (fun i : Fin n ↦ df i z) idx)
          (fun idx t ↦ Fin.addCases
            (fun r ↦ (hb_def (eI r).val t).congr fun z _ ↦ by simp)
            (fun i ↦ (hdf_def i t).congr fun z _ ↦ by simp) idx)
        exact OMinimalStructure.IsDefinable.eq_fun hg
          (OMinimalStructure.IsDefinableFun.const c.hVfam_def 0)
      have hCrit₂_def : D.IsDefinable {z ∈ c.Vfam |
          gramDet (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z)) ≠ 0 ∧
          gramDet (Fin.append
            (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z))
            (fun i : Fin n ↦ df i z)) = 0} := by
        have hga := isDefinableFun_gramDet c.hVfam_def
          (v := fun idx z ↦ Fin.snoc (α := fun _ ↦ Fin m → ℝ)
            (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z) idx)
          (fun idx t ↦ Fin.lastCases
            ((hdρ_def t).congr fun z _ ↦ by simp)
            (fun r ↦ (hb_def (eI r).val t).congr fun z _ ↦ by simp) idx)
        have h1 : D.IsDefinable {z ∈ c.Vfam |
            gramDet (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z)) ≠ 0} := by
          have heq := OMinimalStructure.IsDefinable.eq_fun hga
            (OMinimalStructure.IsDefinableFun.const c.hVfam_def 0)
          exact (c.hVfam_def.sdiff heq).of_eq (by ext z; simp)
        have hgb := isDefinableFun_gramDet c.hVfam_def
          (v := fun idx z ↦ Fin.append
            (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z))
            (fun i : Fin n ↦ df i z) idx)
          (fun idx t ↦ Fin.addCases
            (fun idx' ↦ Fin.lastCases
              ((hdρ_def t).congr fun z _ ↦ by simp)
              (fun r ↦ (hb_def (eI r).val t).congr fun z _ ↦ by simp) idx')
            (fun i ↦ (hdf_def i t).congr fun z _ ↦ by simp) idx)
        have h2 : D.IsDefinable {z ∈ c.Vfam |
            gramDet (Fin.append
              (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z))
              (fun i : Fin n ↦ df i z)) = 0} :=
          OMinimalStructure.IsDefinable.eq_fun hgb
            (OMinimalStructure.IsDefinableFun.const c.hVfam_def 0)
        exact (h1.inter h2).of_eq (by
          ext z; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
      -- Pull back along linear coordinate maps on `Fin ((p + 1) + (n + r)) → ℝ`.
      let M := (p + 1) + (n + r)
      have huniv : D.IsDefinable (Set.univ : Set (Fin M → ℝ)) :=
        OMinimalStructure.IsDefinable.univ D M
      let wyMap : (Fin M → ℝ) → Fin (p + (n + r)) → ℝ := fun x ↦
        Fin.append (Fin.init (OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x))
          (OMinimalStructure.splitRight (p := p + 1) (n := n + r) x)
      have hwy_def : D.IsDefinableMap Set.univ wyMap := by
        refine ⟨huniv, fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) idx⟩
        · exact (OMinimalStructure.IsDefinableFun.proj huniv
            (Fin.castAdd (n + r) a.castSucc)).congr fun x _ ↦ by
              simp only [wyMap, Fin.append_left]; rfl
        · exact (OMinimalStructure.IsDefinableFun.proj huniv
            (Fin.natAdd (p + 1) b)).congr fun x _ ↦ by
              simp only [wyMap, Fin.append_right]; rfl
      let C_pull : Set (Fin M → ℝ) := {x : Fin M → ℝ | wyMap x ∈ c.C}
      have hC_pull_def : D.IsDefinable C_pull :=
        (OMinimalStructure.IsDefinable.preimage_map hwy_def c.hC.isDefinable).of_eq
          (by ext x; simp [C_pull])
      let zMap : (Fin M → ℝ) → Fin (p + m) → ℝ := fun x ↦
        Fin.append (Fin.init (OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x))
          ((c.τ.rightSuffix (p := p) (n := n + r)).openProj
            (OMinimalStructure.splitRight (p := p + 1) (n := n + r) x))
      have hzMap_def : D.IsDefinableMap C_pull zMap := by
        refine ⟨hC_pull_def, fun idx ↦ Fin.addCases (fun a ↦ ?_) (fun t ↦ ?_) idx⟩
        · exact (OMinimalStructure.IsDefinableFun.proj hC_pull_def
            (Fin.castAdd (n + r) a.castSucc)).congr fun x _ ↦ by
              simp only [zMap, Fin.append_left]; rfl
        · let i0 := (c.τ.rightSuffix (p := p) (n := n + r)).coordIdx t
          exact (OMinimalStructure.IsDefinableFun.proj hC_pull_def
            (Fin.natAdd (p + 1) i0)).congr fun x _ ↦ by
              simp only [zMap, Fin.append_right]; rfl
      have hzMap_V : ∀ x ∈ C_pull, zMap x ∈ c.Vfam := fun x hx ↦ by
        have hmem : (c.τ.rightSuffix (p := p) (n := n + r)).openProj
            (OMinimalStructure.splitRight (p := p + 1) (n := n + r) x) ∈
            {u | Fin.append (Fin.init (OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x))
              u ∈ c.Vfam} := by
          rw [c.hVfam_eq]
          exact ⟨OMinimalStructure.splitRight (p := p + 1) (n := n + r) x, hx, rfl⟩
        exact hmem
      have hPart1 : D.IsDefinable {x ∈ C_pull | zMap x ∈ {z ∈ c.Vfam |
          gramDet (Fin.append (fun r : Fin c.I.card ↦ b (eI r).val z)
            (fun i : Fin n ↦ df i z)) = 0}} :=
        OMinimalStructure.IsDefinable.preimage_map hzMap_def hCrit₁_def
      have hPart2a : D.IsDefinable {x ∈ C_pull | zMap x ∈ {z ∈ c.Vfam |
          gramDet (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z)) ≠ 0 ∧
          gramDet (Fin.append
            (Fin.snoc (fun r : Fin c.I.card ↦ b (eI r).val z) (dρ z))
            (fun i : Fin n ↦ df i z)) = 0}} :=
        OMinimalStructure.IsDefinable.preimage_map hzMap_def hCrit₂_def
      have hR_def : D.IsDefinableFun C_pull (fun x : Fin M → ℝ ↦
          OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x (Fin.last p)) :=
        (OMinimalStructure.IsDefinableFun.proj hC_pull_def
          (Fin.castAdd (n + r) (Fin.last p))).congr fun x _ ↦ by
            rfl
      have hPart2b : D.IsDefinable {x ∈ C_pull | c.ρ (zMap x) =
          OMinimalStructure.splitLeft (p := p + 1) (n := n + r) x (Fin.last p)} :=
        OMinimalStructure.IsDefinable.eq_fun (c.hρ_def.comp_map hzMap_def hzMap_V) hR_def
      exact (hPart1.union (hPart2a.inter hPart2b)).of_eq (by
        ext x
        constructor
        · rintro (⟨hC, h1⟩ | ⟨⟨hC, h2a⟩, ⟨_, h2b⟩⟩)
          · exact ⟨hC, Or.inl h1⟩
          · exact ⟨hC, Or.inr ⟨h2a, h2b⟩⟩
        · rintro ⟨hC, h1 | ⟨h2a, h2b⟩⟩
          · exact Or.inl ⟨hC, h1⟩
          · exact Or.inr ⟨⟨hC, h2a⟩, ⟨hC, h2b⟩⟩)
    let S' : Set (Fin ((p + 1) + (n + r)) → ℝ) := ⋃ c ∈ cells, cellS c
    have hS'_def : D.IsDefinable S' := by
      have hlist : ∀ L : List (RankStratifiedCell D S₀ U a),
          D.IsDefinable (⋃ c ∈ L, cellS c) := by
        intro L
        induction L with
        | nil => exact (OMinimalStructure.IsDefinable.empty D _).of_eq (by ext x; simp)
        | cons c rest ih =>
          exact ((hcellS_def c).union ih).of_eq (by ext x; simp)
      exact hlist cells
    refine ⟨S', hS'_def, ?_, ?_⟩
    · -- Property 1: `volume (K w R) = 0` for EVERY `w` and EVERY `R`.
      intro w R
      have hcov : pr '' {y | Fin.append (Fin.snoc w R) y ∈ S' ∧ ∀ j : Fin k, y ∈ L j} ⊆
          ⋃ c ∈ ({c | c ∈ cells} : Set (RankStratifiedCell D S₀ U a)),
            pr '' {y | Fin.append (Fin.snoc w R) y ∈ cellS c ∧ ∀ j : Fin k, y ∈ L j} := by
        rintro _ ⟨y, ⟨hyS', hyL⟩, rfl⟩
        obtain ⟨c, hc, hyc⟩ := Set.mem_iUnion₂.mp hyS'
        exact Set.mem_iUnion₂.mpr ⟨c, hc, y, ⟨hyc, hyL⟩, rfl⟩
      refine measure_mono_null hcov
        ((measure_biUnion_null_iff cells.finite_toSet.countable).mpr fun c _ ↦ ?_)
      let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
      let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
      let Vw : Set (Fin m → ℝ) := {u | Fin.append w u ∈ c.Vfam}
      have hVw_def : D.IsDefinable Vw := c.hVfam_def.fiber_left w
      have hVw_open : IsOpen Vw := c.hVfam_open w
      let appW : (Fin m → ℝ) → Fin (p + m) → ℝ := fun u ↦ Fin.append w u
      have happW_def : D.IsDefinableMap Vw appW :=
        ⟨hVw_def, fun idx ↦ Fin.addCases
          (fun a ↦ (OMinimalStructure.IsDefinableFun.const hVw_def (w a)).congr fun _ _ ↦ by
            simp [appW])
          (fun b ↦ (OMinimalStructure.IsDefinableFun.proj hVw_def b).congr fun _ _ ↦ by
            simp [appW]) idx⟩
      let Ψw : (Fin m → ℝ) → Fin (n + r) → ℝ := fun u ↦ c.Ψ (Fin.append w u)
      let ρw : (Fin m → ℝ) → ℝ := fun u ↦ c.ρ (Fin.append w u)
      let fw : (Fin m → ℝ) → Fin n → ℝ := fun u ↦ pr (Ψw u)
      have hΨw_def : D.IsDefinableMap Vw Ψw :=
        ⟨hVw_def, fun i ↦ (c.hΨ_def.2 i).comp_map happW_def (fun _ hu ↦ hu)⟩
      have hΨw_cd : ContDiffOn ℝ 2 Ψw Vw := c.hΨ_cd w
      have hΨw_maps : ∀ j, MapsTo Ψw Vw (U j) := fun j u hu ↦ by
        have hUmem := hmapsS₀ _ (c.hC_sub (c.hΨ_in w u hu).1) j
        simpa [OMinimalStructure.splitRight_append] using hUmem
      have hρw_def : D.IsDefinableFun Vw ρw := c.hρ_def.comp_map happW_def (fun _ hu ↦ hu)
      have hρw_cd : ContDiffOn ℝ 2 ρw Vw := c.hρ_cd w
      have hfw_def : D.IsDefinableMap Vw fw :=
        ⟨hVw_def, fun i ↦ (hπ_def.2 i).comp_map hΨw_def fun _ _ ↦ trivial⟩
      have hfw_cd : ContDiffOn ℝ 2 fw Vw := hπ_cd.comp_contDiffOn hΨw_cd
      let bw : Fin k → (Fin m → ℝ) → Fin m → ℝ := fun j u ↦ pullbackForm Ψw (a j) u
      let dρw : (Fin m → ℝ) → Fin m → ℝ := fun u t ↦ fderiv ℝ ρw u (Pi.single t 1)
      let dfw : Fin n → (Fin m → ℝ) → Fin m → ℝ :=
        fun i u t ↦ fderiv ℝ (fun x ↦ fw x i) u (Pi.single t 1)
      have hbw_def : ∀ j t, D.IsDefinableFun Vw (fun u ↦ bw j u t) := fun j t ↦
        isDefinableFun_pullbackForm_on hVw_def hVw_open hΨw_def
          (hΨw_cd.of_le (by norm_num)) (ha_def j) (fun u hu ↦ hΨw_maps j hu) t
      have hdρw_def : ∀ t, D.IsDefinableFun Vw (fun u ↦ dρw u t) := fun t ↦
        isDefinableFun_fderiv_single hVw_def hVw_open hρw_def (hρw_cd.of_le (by norm_num)) t
      have hdfw_def : ∀ i t, D.IsDefinableFun Vw (fun u ↦ dfw i u t) := fun i t ↦
        isDefinableFun_fderiv_single hVw_def hVw_open (hfw_def.2 i)
          (contDiffOn_pi.mp (hfw_cd.of_le (by norm_num)) i) t
      let E₁ : Set (Fin m → ℝ) := {u ∈ Vw |
        gramDet (Fin.append (fun r : Fin c.I.card ↦ bw (eI r).val u) (fun i ↦ dfw i u)) = 0}
      let E₂ : Set (Fin m → ℝ) := {u ∈ Vw |
        gramDet (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u)) ≠ 0 ∧
        gramDet (Fin.append (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u))
          (fun i ↦ dfw i u)) = 0 ∧ ρw u = R}
      have hsub_u : pr '' {y | Fin.append (Fin.snoc w R) y ∈ cellS c ∧ ∀ j : Fin k, y ∈ L j} ⊆
          fw '' {u ∈ E₁ | ∀ j : Fin k, Ψw u ∈ L j} ∪
          fw '' {u ∈ E₂ | ∀ j : Fin k, Ψw u ∈ L j} := by
        rintro _ ⟨y, ⟨hyc, hyL⟩, rfl⟩
        simp only [cellS, OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
          Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq] at hyc
        let u := (c.τ.rightSuffix (p := p) (n := n + r)).openProj y
        have hΨu : Ψw u = y := c.hΨ_inv w y hyc.1
        have huL : ∀ j : Fin k, Ψw u ∈ L j := fun j ↦ hΨu.symm ▸ hyL j
        have hfu : fw u = pr y := congrArg pr hΨu
        rcases hyc.2 with h1 | ⟨h2, hR⟩
        · refine Or.inl ⟨u, ⟨⟨h1.1, ?_⟩, huL⟩, hfu⟩
          simpa [bw, dfw, Ψw, fw, OMinimalStructure.splitLeft_append,
            OMinimalStructure.splitRight_append] using h1.2
        · refine Or.inr ⟨u, ⟨⟨h2.1, ?_, ?_, hR⟩, huL⟩, hfu⟩
          · simpa [bw, dρw, Ψw, ρw, OMinimalStructure.splitLeft_append,
              OMinimalStructure.splitRight_append] using h2.2.1
          · simpa [bw, dρw, dfw, Ψw, ρw, fw, OMinimalStructure.splitLeft_append,
              OMinimalStructure.splitRight_append] using h2.2.2
      have hE₁_def : D.IsDefinable E₁ := by
        have hg := isDefinableFun_gramDet hVw_def
          (v := fun idx u ↦ Fin.append (fun r : Fin c.I.card ↦ bw (eI r).val u)
            (fun i : Fin n ↦ dfw i u) idx)
          (fun idx t ↦ Fin.addCases
            (fun r ↦ (hbw_def (eI r).val t).congr fun u _ ↦ by simp)
            (fun i ↦ (hdfw_def i t).congr fun u _ ↦ by simp) idx)
        exact OMinimalStructure.IsDefinable.eq_fun hg
          (OMinimalStructure.IsDefinableFun.const hVw_def 0)
      have hE₂_def : D.IsDefinable E₂ := by
        have hga := isDefinableFun_gramDet hVw_def
          (v := fun idx u ↦ Fin.snoc (α := fun _ ↦ Fin m → ℝ)
            (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u) idx)
          (fun idx t ↦ Fin.lastCases
            ((hdρw_def t).congr fun u _ ↦ by simp)
            (fun r ↦ (hbw_def (eI r).val t).congr fun u _ ↦ by simp) idx)
        have h1 : D.IsDefinable {u ∈ Vw |
            gramDet (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u)) ≠ 0} := by
          have heq := OMinimalStructure.IsDefinable.eq_fun hga
            (OMinimalStructure.IsDefinableFun.const hVw_def 0)
          exact (hVw_def.sdiff heq).of_eq (by ext u; simp)
        have hgb := isDefinableFun_gramDet hVw_def
          (v := fun idx u ↦ Fin.append
            (Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u))
            (fun i : Fin n ↦ dfw i u) idx)
          (fun idx t ↦ Fin.addCases
            (fun idx' ↦ Fin.lastCases
              ((hdρw_def t).congr fun u _ ↦ by simp)
              (fun r ↦ (hbw_def (eI r).val t).congr fun u _ ↦ by simp) idx')
            (fun i ↦ (hdfw_def i t).congr fun u _ ↦ by simp) idx)
        have h2 : D.IsDefinable {u ∈ Vw |
            gramDet (Fin.append (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u))
              (fun i ↦ dfw i u)) = 0} :=
          OMinimalStructure.IsDefinable.eq_fun hgb
            (OMinimalStructure.IsDefinableFun.const hVw_def 0)
        have h3 : D.IsDefinable {u ∈ Vw | ρw u = R} :=
          OMinimalStructure.IsDefinable.eq_fun hρw_def
            (OMinimalStructure.IsDefinableFun.const hVw_def R)
        exact ((h1.inter h2).inter h3).of_eq (by
          ext u; simp only [E₂, Set.mem_inter_iff, Set.mem_ofPred_eq]; tauto)
      have hvol₁ : volume (fw '' {u ∈ E₁ | ∀ j : Fin k, Ψw u ∈ L j}) = 0 := by
        refine volume_image_sub_const_crit_eq_zero (ρ := fun _ ↦ (0 : ℝ)) (c₀ := 0)
          hVw_open hE₁_def (fun _ hu ↦ hu.1) hΨw_def hΨw_cd hΨw_maps hfw_def hfw_cd
          contDiffOn_const hU_def hU_open ha_def ha_cd ha_nz hL (fun _ _ ↦ rfl) fun u hu ↦ ?_
        have hnotli : ¬ LinearIndependent ℝ
            (Fin.append (fun r : Fin c.I.card ↦ bw (eI r).val u) (fun i ↦ dfw i u)) :=
          fun hli ↦ (linearIndependent_iff_gramDet_ne_zero _).mp hli hu.2
        rw [Fintype.linearIndependent_iff] at hnotli
        push Not at hnotli
        obtain ⟨coeff, hsum, idx₀, hidx₀⟩ := hnotli
        let α : Fin c.I.card → ℝ := fun r ↦ coeff (Fin.castAdd n r)
        let cv : Fin n → ℝ := fun i ↦ coeff (Fin.natAdd c.I.card i)
        have hsplit : ∑ r : Fin c.I.card, α r • bw (eI r).val u +
            ∑ i : Fin n, cv i • dfw i u = 0 := by
          simpa [Fin.sum_univ_add, α, cv] using hsum
        have hcv_ne : cv ≠ 0 := by
          intro h0
          have hα0 : ∑ r : Fin c.I.card, α r • bw (eI r).val u = 0 := by
            simpa [h0] using hsplit
          have hliI : LinearIndependent ℝ (fun r : Fin c.I.card ↦ bw (eI r).val u) :=
            (c.hI_li w u hu.1).comp eI eI.injective
          have hα_z := Fintype.linearIndependent_iff.mp hliI α hα0
          refine hidx₀ ?_
          refine Fin.addCases (fun r ↦ hα_z r) (fun i ↦ congrFun h0 i) idx₀
        refine ⟨0, cv, hcv_ne, ?_⟩
        have hrew : ∑ i : Fin n, cv i • dfw i u =
            ∑ r : Fin c.I.card, (-α r) • bw (eI r).val u := by
          have := eq_neg_of_add_eq_zero_right hsplit
          simpa [Finset.sum_neg_distrib, neg_smul] using this
        rw [zero_smul, zero_add]
        change ∑ i : Fin n, cv i • dfw i u ∈ _
        rw [hrew]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eI r).val, rfl⟩)
      have hvol₂ : volume (fw '' {u ∈ E₂ | ∀ j : Fin k, Ψw u ∈ L j}) = 0 := by
        refine volume_image_sub_const_crit_eq_zero (ρ := ρw) (c₀ := R)
          hVw_open hE₂_def (fun _ hu ↦ hu.1) hΨw_def hΨw_cd hΨw_maps hfw_def hfw_cd
          hρw_cd hU_def hU_open ha_def ha_cd ha_nz hL (fun _ hu ↦ hu.2.2.2) fun u hu ↦ ?_
        have hnotli : ¬ LinearIndependent ℝ
            (Fin.append (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u))
              (fun i ↦ dfw i u)) :=
          fun hli ↦ (linearIndependent_iff_gramDet_ne_zero _).mp hli hu.2.2.1
        rw [Fintype.linearIndependent_iff] at hnotli
        push Not at hnotli
        obtain ⟨coeff, hsum, idx₀, hidx₀⟩ := hnotli
        let αβ : Fin (c.I.card + 1) → ℝ := fun r ↦ coeff (Fin.castAdd n r)
        let cv : Fin n → ℝ := fun i ↦ coeff (Fin.natAdd (c.I.card + 1) i)
        have hsplit : ∑ r : Fin (c.I.card + 1), αβ r •
            Fin.snoc (α := fun _ ↦ Fin m → ℝ) (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u) r +
            ∑ i : Fin n, cv i • dfw i u = 0 := by
          simpa [Fin.sum_univ_add, αβ, cv] using hsum
        have hcv_ne : cv ≠ 0 := by
          intro h0
          have hαβ0 : ∑ r : Fin (c.I.card + 1), αβ r •
              Fin.snoc (α := fun _ ↦ Fin m → ℝ)
                (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u) r = 0 := by
            simpa [h0] using hsplit
          have hli_bρ := (linearIndependent_iff_gramDet_ne_zero _).mpr hu.2.1
          have hαβ_z := Fintype.linearIndependent_iff.mp hli_bρ αβ hαβ0
          exact hidx₀ (Fin.addCases (fun r ↦ hαβ_z r) (fun i ↦ congrFun h0 i) idx₀)
        rw [Fin.sum_univ_castSucc] at hsplit
        simp only [Fin.snoc_castSucc, Fin.snoc_last] at hsplit
        refine ⟨αβ (Fin.last c.I.card), cv, hcv_ne, ?_⟩
        have hrew : αβ (Fin.last c.I.card) • dρw u + ∑ i : Fin n, cv i • dfw i u =
            ∑ r : Fin c.I.card, (-αβ r.castSucc) • bw (eI r).val u := by
          have hsum' : (∑ r : Fin c.I.card, αβ r.castSucc • bw (eI r).val u) +
              (αβ (Fin.last c.I.card) • dρw u + ∑ i : Fin n, cv i • dfw i u) = 0 := by
            rw [← hsplit]; abel
          have := eq_neg_of_add_eq_zero_right hsum'
          simpa [Finset.sum_neg_distrib, neg_smul] using this
        change αβ (Fin.last c.I.card) • dρw u + ∑ i : Fin n, cv i • dfw i u ∈ _
        rw [hrew]
        exact Submodule.sum_mem _ fun r _ ↦
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨(eI r).val, rfl⟩)
      exact measure_mono_null hsub_u (measure_union_null hvol₁ hvol₂)
    · -- Property 2: For fixed `w`, avoid the measure-zero critical values `Bad_R` of `ρ`!
      intro w
      let BadCell : RankStratifiedCell D S₀ U a → Set ℝ := fun c ↦
        let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
        let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
        let Vw : Set (Fin m → ℝ) := {u | Fin.append w u ∈ c.Vfam}
        let Ψw : (Fin m → ℝ) → Fin (n + r) → ℝ := fun u ↦ c.Ψ (Fin.append w u)
        let ρw : (Fin m → ℝ) → ℝ := fun u ↦ c.ρ (Fin.append w u)
        let bw : Fin k → (Fin m → ℝ) → Fin m → ℝ := fun j u ↦ pullbackForm Ψw (a j) u
        let dρw : (Fin m → ℝ) → Fin m → ℝ := fun u t ↦ fderiv ℝ ρw u (Pi.single t 1)
        ρw '' {u ∈ {u ∈ Vw |
          gramDet (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u)) = 0} |
            ∀ j : Fin k, Ψw u ∈ L j}
      have hBad_null : volume (⋃ c ∈ ({c | c ∈ cells} : Set (RankStratifiedCell D S₀ U a)),
          BadCell c) = 0 := by
        refine (measure_biUnion_null_iff cells.finite_toSet.countable).mpr fun c _ ↦ ?_
        let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
        let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
        let Vw : Set (Fin m → ℝ) := {u | Fin.append w u ∈ c.Vfam}
        have hVw_def : D.IsDefinable Vw := c.hVfam_def.fiber_left w
        have hVw_open : IsOpen Vw := c.hVfam_open w
        let appW : (Fin m → ℝ) → Fin (p + m) → ℝ := fun u ↦ Fin.append w u
        have happW_def : D.IsDefinableMap Vw appW :=
          ⟨hVw_def, fun idx ↦ Fin.addCases
            (fun a ↦ (OMinimalStructure.IsDefinableFun.const hVw_def (w a)).congr fun _ _ ↦ by
              simp [appW])
            (fun b ↦ (OMinimalStructure.IsDefinableFun.proj hVw_def b).congr fun _ _ ↦ by
              simp [appW]) idx⟩
        let Ψw : (Fin m → ℝ) → Fin (n + r) → ℝ := fun u ↦ c.Ψ (Fin.append w u)
        let ρw : (Fin m → ℝ) → ℝ := fun u ↦ c.ρ (Fin.append w u)
        have hΨw_def : D.IsDefinableMap Vw Ψw :=
          ⟨hVw_def, fun i ↦ (c.hΨ_def.2 i).comp_map happW_def (fun _ hu ↦ hu)⟩
        have hΨw_cd : ContDiffOn ℝ 2 Ψw Vw := c.hΨ_cd w
        have hΨw_maps : ∀ j, MapsTo Ψw Vw (U j) := fun j u hu ↦ by
          have hUmem := hmapsS₀ _ (c.hC_sub (c.hΨ_in w u hu).1) j
          simpa [OMinimalStructure.splitRight_append] using hUmem
        have hρw_def : D.IsDefinableFun Vw ρw := c.hρ_def.comp_map happW_def (fun _ hu ↦ hu)
        have hρw_cd : ContDiffOn ℝ 2 ρw Vw := c.hρ_cd w
        let bw : Fin k → (Fin m → ℝ) → Fin m → ℝ := fun j u ↦ pullbackForm Ψw (a j) u
        let dρw : (Fin m → ℝ) → Fin m → ℝ := fun u t ↦ fderiv ℝ ρw u (Pi.single t 1)
        have hbw_def : ∀ j t, D.IsDefinableFun Vw (fun u ↦ bw j u t) := fun j t ↦
          isDefinableFun_pullbackForm_on hVw_def hVw_open hΨw_def
            (hΨw_cd.of_le (by norm_num)) (ha_def j) (fun u hu ↦ hΨw_maps j hu) t
        have hdρw_def : ∀ t, D.IsDefinableFun Vw (fun u ↦ dρw u t) := fun t ↦
          isDefinableFun_fderiv_single hVw_def hVw_open hρw_def (hρw_cd.of_le (by norm_num)) t
        have hE_def : D.IsDefinable {u ∈ Vw |
            gramDet (Fin.snoc (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u)) = 0} := by
          have hg := isDefinableFun_gramDet hVw_def
            (v := fun idx u ↦ Fin.snoc (α := fun _ ↦ Fin m → ℝ)
              (fun r : Fin c.I.card ↦ bw (eI r).val u) (dρw u) idx)
            (fun idx t ↦ Fin.lastCases
              ((hdρw_def t).congr fun u _ ↦ by simp)
              (fun r ↦ (hbw_def (eI r).val t).congr fun u _ ↦ by simp) idx)
          exact OMinimalStructure.IsDefinable.eq_fun hg
            (OMinimalStructure.IsDefinableFun.const hVw_def 0)
        refine volume_crit_rho_values_eq_zero hVw_open hE_def (fun _ hu ↦ hu.1)
          hΨw_def hΨw_cd hΨw_maps hρw_def hρw_cd hU_def hU_open ha_def ha_cd ha_nz hL
          fun u hu ↦ ?_
        have hliI : LinearIndependent ℝ (fun r : Fin c.I.card ↦ bw (eI r).val u) :=
          (c.hI_li w u hu.1).comp eI eI.injective
        have hmem := (mem_span_iff_gramDet_snoc_eq_zero hliI _).mpr hu.2
        refine Submodule.span_mono ?_ hmem
        rintro _ ⟨r, rfl⟩; exact ⟨(eI r).val, rfl⟩
      -- Choose `R_seq m ∈ Ioo (m : ℝ) (m + 1 : ℝ)` outside the null set `Bad`.
      have hex_R : ∀ m : ℕ, ∃ R ∈ Ioo (m : ℝ) (m + 1 : ℝ),
          R ∉ ⋃ c ∈ ({c | c ∈ cells} : Set (RankStratifiedCell D S₀ U a)), BadCell c := by
        intro m
        by_contra hno
        push Not at hno
        have hsub : Ioo (m : ℝ) ((m : ℝ) + 1) ⊆
            ⋃ c ∈ ({c | c ∈ cells} : Set (RankStratifiedCell D S₀ U a)), BadCell c := hno
        have h0 : volume (Ioo (m : ℝ) ((m : ℝ) + 1)) = 0 := measure_mono_null hsub hBad_null
        rw [Real.volume_Ioo] at h0
        simp at h0
      choose R_seq hR_Ioo hR_good using hex_R
      let A_cell : RankStratifiedCell D S₀ U a → ℝ → Set (Fin n → ℝ) := fun c R ↦
        (fun u ↦ pr (c.Ψ (Fin.append w u))) ''
          {u | Fin.append w u ∈ c.Vfam ∧ c.ρ (Fin.append w u) ≤ R ∧
            ∀ j : Fin k, c.Ψ (Fin.append w u) ∈ L j}
      let A_seq : ℕ → Set (Fin n → ℝ) :=
        fun m ↦ ⋃ i : Fin cells.length, A_cell (cells.get i) (R_seq m)
      have hA_cell_comp : ∀ c : RankStratifiedCell D S₀ U a, ∀ R : ℝ, IsCompact (A_cell c R) := by
        intro c R
        let m := (c.τ.rightSuffix (p := p) (n := n + r)).dim
        let Ksub : Set (Fin m → ℝ) := {u | Fin.append w u ∈ c.Vfam ∧ c.ρ (Fin.append w u) ≤ R}
        have hKsub_comp : IsCompact Ksub := by
          simpa [Ksub] using c.hρ_proper w (0 : Fin m → ℝ) R
        have hKsub_V : Ksub ⊆ {u | Fin.append w u ∈ c.Vfam} := fun _ hu ↦ hu.1
        have hΨw_cont : ContinuousOn (fun u ↦ c.Ψ (Fin.append w u)) Ksub :=
          (c.hΨ_cd w).continuousOn.mono hKsub_V
        have hsub_cl : IsClosed {u : Ksub | ∀ j : Fin k, c.Ψ (Fin.append w u.val) ∈ L j} := by
          have hEq : {u : Ksub | ∀ j : Fin k, c.Ψ (Fin.append w u.val) ∈ L j} =
              ⋂ j : Fin k, {u : Ksub | c.Ψ (Fin.append w u.val) ∈ L j} := by
            ext u; simp
          rw [hEq]
          refine isClosed_iInter fun j ↦ ?_
          let φj : Ksub → U j := fun u ↦ ⟨c.Ψ (Fin.append w u.val), by
            have hUmem := hmapsS₀ _ (c.hC_sub (c.hΨ_in w u.val u.property.1).1) j
            simpa [OMinimalStructure.splitRight_append] using hUmem⟩
          have hφj_cont : Continuous φj :=
            (hΨw_cont.comp_continuous continuous_subtypeVal fun u ↦ u.property).subtype_mk _
          exact (hL j).2.2.1.preimage hφj_cont
        have hdom_comp : IsCompact {u | Fin.append w u ∈ c.Vfam ∧ c.ρ (Fin.append w u) ≤ R ∧
            ∀ j : Fin k, c.Ψ (Fin.append w u) ∈ L j} := by
          obtain ⟨F, hF_cl, hF_eq⟩ := isClosed_induced_iff.mp hsub_cl
          have hEq : {u | Fin.append w u ∈ c.Vfam ∧ c.ρ (Fin.append w u) ≤ R ∧
              ∀ j : Fin k, c.Ψ (Fin.append w u) ∈ L j} = Ksub ∩ F := by
            ext u
            simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Ksub]
            constructor
            · rintro ⟨h1, h2, h3⟩
              refine ⟨⟨h1, h2⟩, ?_⟩
              have huF : (⟨u, ⟨h1, h2⟩⟩ : Ksub) ∈ Subtype.val ⁻¹' F := by
                rw [hF_eq]; exact h3
              exact huF
            · rintro ⟨⟨h1, h2⟩, huF⟩
              have h3 : (⟨u, ⟨h1, h2⟩⟩ : Ksub) ∈
                  {v : Ksub | ∀ j : Fin k, c.Ψ (Fin.append w v.val) ∈ L j} := by
                rw [← hF_eq]; exact huF
              exact ⟨h1, h2, h3⟩
          rw [hEq]
          exact hKsub_comp.inter_right hF_cl
        exact hdom_comp.image_of_continuousOn
          (hπ_cd.continuous.comp_continuousOn ((c.hΨ_cd w).continuousOn.mono fun _ hu ↦ hu.1))
      have hA_sub : ∀ m, A_seq m ⊆ pr '' {y | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j} := by
        intro m x hx
        obtain ⟨i, u, ⟨huV, _, huL⟩, rfl⟩ := Set.mem_iUnion.mp hx
        exact ⟨(cells.get i).Ψ (Fin.append w u),
          ⟨((cells.get i).hC_sub ((cells.get i).hΨ_in w u huV).1).1, huL⟩, rfl⟩
      have hA_comp : ∀ m, IsCompact (A_seq m) :=
        fun m ↦ isCompact_iUnion fun i ↦ hA_cell_comp (cells.get i) (R_seq m)
      have hA_mono : Monotone A_seq := by
        intro m₁ m₂ hm x hx
        obtain ⟨i, u, ⟨huV, huR, huL⟩, rfl⟩ := Set.mem_iUnion.mp hx
        have hRle : R_seq m₁ ≤ R_seq m₂ := by
          rcases eq_or_lt_of_le hm with rfl | hlt
          · exact le_rfl
          · have h1 : (m₁ : ℝ) + 1 ≤ (m₂ : ℝ) := by exact_mod_cast hlt
            linarith [(hR_Ioo m₁).2, (hR_Ioo m₂).1]
        exact Set.mem_iUnion.mpr ⟨i, u, ⟨huV, huR.trans hRle, huL⟩, rfl⟩
      have hA_iUnion : ⋃ m, A_seq m =
          pr '' {y | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j} := by
        refine Subset.antisymm (Set.iUnion_subset hA_sub) ?_
        rintro _ ⟨y, ⟨hyS, hyL⟩, rfl⟩
        have hyS₀ : Fin.append w y ∈ S₀ :=
          ⟨hyS, Set.mem_iInter.mpr fun j ↦ by
            simpa [OMinimalStructure.splitRight_append] using (hL j).1 (hyL j)⟩
        obtain ⟨c, hc_mem, hyC⟩ := Set.mem_iUnion₂.mp (hcells_cov hyS₀)
        obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hc_mem
        let c := cells.get i
        let u := (c.τ.rightSuffix (p := p) (n := n + r)).openProj y
        have huV : Fin.append w u ∈ c.Vfam := by
          change u ∈ {u' | Fin.append w u' ∈ c.Vfam}
          rw [c.hVfam_eq]
          exact ⟨y, hyC, rfl⟩
        have hΨu : c.Ψ (Fin.append w u) = y := c.hΨ_inv w y hyC
        obtain ⟨m, hm⟩ := exists_nat_ge (c.ρ (Fin.append w u))
        have huR : c.ρ (Fin.append w u) ≤ R_seq m := hm.trans (le_of_lt (hR_Ioo m).1)
        refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion.mpr ⟨i, u, ⟨huV, huR, ?_⟩, congrArg pr hΨu⟩⟩
        intro j; rw [hΨu]; exact hyL j
      have hA_lim : HausdorffLimit A_seq
          (closure (pr '' {y | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j})) := by
        rw [← hA_iUnion]
        refine HausdorffLimit.of_monotone_iUnion (fun m x hx ↦ ?_) hA_mono
        obtain ⟨y, _, rfl⟩ := hA_sub m hx
        exact squashPi_mem_closedCube _
      refine ⟨R_seq, A_seq, hA_sub, hA_comp, hA_lim, fun m ↦ ?_⟩
      refine (frontier_iUnion_fin_closed fun i ↦
        (hA_cell_comp (cells.get i) (R_seq m)).isClosed).trans
        (Set.iUnion_subset fun i x hx ↦ ?_)
      let c := cells.get i
      have hc_mem : c ∈ cells := List.get_mem cells i
      have hxA : x ∈ A_cell c (R_seq m) := (hA_cell_comp c (R_seq m)).isClosed.closure_eq ▸ hx.1
      have hx_not_int : x ∉ interior (A_cell c (R_seq m)) := hx.2
      obtain ⟨u, ⟨huV, huR, huL⟩, rfl⟩ := hxA
      let d := (c.τ.rightSuffix (p := p) (n := n + r)).dim
      let eI : Fin c.I.card ≃ c.I := finsetEquivFin c.I
      let Vw : Set (Fin d → ℝ) := {v | Fin.append w v ∈ c.Vfam}
      let Ψw : (Fin d → ℝ) → Fin (n + r) → ℝ := fun v ↦ c.Ψ (Fin.append w v)
      let ρw : (Fin d → ℝ) → ℝ := fun v ↦ c.ρ (Fin.append w v)
      let fw : (Fin d → ℝ) → Fin n → ℝ := fun v ↦ pr (Ψw v)
      have hΨw_cd : ContDiffOn ℝ 1 Ψw Vw := (c.hΨ_cd w).of_le (by norm_num)
      have hfw_cd : ContDiffOn ℝ 1 fw Vw := (hπ_cd.comp_contDiffOn (c.hΨ_cd w)).of_le (by norm_num)
      have hρw_cd : ContDiffOn ℝ 1 ρw Vw := (c.hρ_cd w).of_le (by norm_num)
      have hΨw_maps : ∀ j, MapsTo Ψw Vw (U j) := fun j v hv ↦ by
        have hUmem := hmapsS₀ _ (c.hC_sub (c.hΨ_in w v hv).1) j
        simpa [OMinimalStructure.splitRight_append] using hUmem
      have hI_li_w : ∀ v ∈ Vw,
          LinearIndependent ℝ (fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) v) :=
        fun v hv ↦ (c.hI_li w v hv).comp eI eI.injective
      have hI_span_w : ∀ v ∈ Vw, ∀ j : Fin k, pullbackForm Ψw (a j) v ∈
          Submodule.span ℝ (Set.range fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) v) := by
        intro v hv j
        have hsp := c.hI_span w v hv j
        have hrg : Set.range (fun r : c.I ↦ pullbackForm Ψw (a r.val) v) =
            Set.range (fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) v) := by
          ext ξ; simp only [Set.mem_range]
          exact ⟨fun ⟨r, hr⟩ ↦ ⟨eI.symm r, by simpa using hr⟩, fun ⟨r, hr⟩ ↦ ⟨eI r, hr⟩⟩
        rwa [← hrg]
      refine ⟨Ψw u, ⟨Set.mem_iUnion₂.mpr ⟨c, hc_mem, ?_⟩, huL⟩, rfl⟩
      simp only [cellS, OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append,
        Fin.init_snoc, Fin.snoc_last, Set.mem_ofPred_eq]
      have hCu : Fin.append w (Ψw u) ∈ c.C := (c.hΨ_in w u huV).1
      have hop : (c.τ.rightSuffix (p := p) (n := n + r)).openProj (Ψw u) = u :=
        (c.hΨ_in w u huV).2
      refine ⟨hCu, ?_⟩
      rw [hop]
      rcases lt_or_eq_of_le huR with hlt | heq
      · -- Case A: `ρw u < R_seq m` ⇒ `(b_I, df)` is linearly dependent, so `u ∈ Crit₁`.
        refine Or.inl ⟨huV, ?_⟩
        by_contra hgd
        have hli := (linearIndependent_iff_gramDet_ne_zero _).mpr hgd
        let Vsub : Set (Fin d → ℝ) := {v ∈ Vw | ρw v < R_seq m}
        have hVsub_open : IsOpen Vsub := by
          rw [isOpen_iff_mem_nhds]
          intro v hv
          have hc_ρ := (c.hρ_cd w).continuousOn.continuousAt ((c.hVfam_open w).mem_nhds hv.1)
          exact Filter.inter_mem ((c.hVfam_open w).mem_nhds hv.1)
            (hc_ρ (isOpen_Iio.mem_nhds hv.2))
        let eZero : Fin (c.I.card + (0 + n)) ≃ Fin (c.I.card + n) := finCongr (by omega)
        have hli_sub : LinearIndependent ℝ (Fin.append
            (fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) u)
            (Fin.append
              (fun s : Fin 0 ↦ fun t ↦ fderiv ℝ (fun _ ↦ Fin.elim0 s) u (Pi.single t 1))
              (fun i : Fin n ↦ fun t ↦ fderiv ℝ (fun x ↦ fw x i) u (Pi.single t 1)))) := by
          have hcomp := hli.comp eZero eZero.injective
          convert hcomp using 1
          funext idx
          refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
          · have h1 : eZero (Fin.castAdd (0 + n) r) = Fin.castAdd n r := by
              ext; simp [eZero]
            simp only [Function.comp_apply, h1, Fin.append_left]
            rfl
          · refine Fin.addCases (fun s ↦ Fin.elim0 s) (fun i ↦ ?_) idx'
            have h1 : eZero (Fin.natAdd c.I.card (Fin.natAdd 0 i)) =
                Fin.natAdd c.I.card i := by
              ext; simp [eZero]
            simp only [Function.comp_apply, h1, Fin.append_right]
            rfl
        have hint := mem_interior_image_of_li_submersion (q := 0) (g := fun _ ↦ Fin.elim0)
          eI hVsub_open (hΨw_cd.mono fun _ hv ↦ hv.1) hU_open
          (fun j v hv ↦ hΨw_maps j hv.1) ha_cd ha_nz hL
          contDiffOn_const (hfw_cd.mono fun _ hv ↦ hv.1)
          (fun v hv ↦ hI_li_w v hv.1) (fun v hv j ↦ hI_span_w v hv.1 j)
          ⟨huV, hlt⟩ huL (funext fun s ↦ Fin.elim0 s) hli_sub
        have hsubA : fw '' {v ∈ Vsub | (∀ j : Fin k, Ψw v ∈ L j) ∧
            (fun _ : Fin d → ℝ ↦ Fin.elim0) v = (0 : Fin 0 → ℝ)} ⊆ A_cell c (R_seq m) := by
          rintro _ ⟨v, ⟨⟨hvV, hvlt⟩, hvL, _⟩, rfl⟩
          exact ⟨v, ⟨hvV, le_of_lt hvlt, hvL⟩, rfl⟩
        exact hx_not_int (interior_mono hsubA hint)
      · -- Case B: `ρw u = R_seq m` ⇒ not in `BadCell`, and `(b_I, dρ, df)` is dependent!
        have hgd_bρ : gramDet (Fin.snoc (fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) u)
            (fun t ↦ fderiv ℝ ρw u (Pi.single t 1))) ≠ 0 := by
          intro h0
          apply hR_good m
          exact Set.mem_iUnion₂.mpr ⟨c, hc_mem, u, ⟨⟨huV, h0⟩, huL⟩, heq⟩
        refine Or.inr ⟨⟨huV, ?_, ?_⟩, heq⟩
        · simpa [OMinimalStructure.splitLeft_append, OMinimalStructure.splitRight_append]
            using hgd_bρ
        by_contra hgd
        have hli := (linearIndependent_iff_gramDet_ne_zero _).mpr hgd
        let g1 : (Fin d → ℝ) → Fin 1 → ℝ := fun v _ ↦ ρw v - R_seq m
        have hg1_cd : ContDiffOn ℝ 1 g1 Vw :=
          contDiffOn_pi.mpr fun _ ↦ hρw_cd.sub contDiffOn_const
        have hdg1 : ∀ t : Fin d, fderiv ℝ (fun x ↦ g1 x 0) u (Pi.single t 1) =
            fderiv ℝ ρw u (Pi.single t 1) := fun t ↦ by
          have hd : DifferentiableAt ℝ ρw u :=
            (hρw_cd.contDiffAt ((c.hVfam_open w).mem_nhds huV)).differentiableAt one_ne_zero
          have hsub_fd := (hd.hasFDerivAt.sub_const (R_seq m)).fderiv
          change fderiv ℝ (fun x ↦ ρw x - R_seq m) u (Pi.single t 1) = _
          rw [hsub_fd]
        -- Re-index `Fin.append (Fin.snoc b_I dρ) df` to `Fin.append b_I (Fin.append dρ df)`.
        let eAssoc : Fin (c.I.card + (1 + n)) ≃ Fin ((c.I.card + 1) + n) :=
          finCongr (by omega)
        have hli_sub : LinearIndependent ℝ (Fin.append
            (fun r : Fin c.I.card ↦ pullbackForm Ψw (a (eI r).val) u)
            (Fin.append
              (fun s : Fin 1 ↦ fun t ↦ fderiv ℝ (fun x ↦ g1 x s) u (Pi.single t 1))
              (fun i : Fin n ↦ fun t ↦ fderiv ℝ (fun x ↦ fw x i) u (Pi.single t 1)))) := by
          have hcomp := hli.comp eAssoc eAssoc.injective
          convert hcomp using 1
          funext idx
          refine Fin.addCases (fun r ↦ ?_) (fun idx' ↦ ?_) idx
          · have h1 : eAssoc (Fin.castAdd (1 + n) r) = Fin.castAdd n r.castSucc := by
              ext; simp [eAssoc]
            simp only [Function.comp_apply, h1, Fin.append_left, Fin.snoc_castSucc, Ψw]
            rfl
          · refine Fin.addCases (fun s ↦ ?_) (fun i ↦ ?_) idx'
            · have hs0 : s = 0 := Subsingleton.elim s 0
              subst hs0
              have h1 : eAssoc (Fin.natAdd c.I.card (Fin.castAdd n (0 : Fin 1))) =
                  Fin.castAdd n (Fin.last c.I.card) := by
                ext; simp [eAssoc]
              simp only [Function.comp_apply, Fin.append_right, Fin.append_left]
              rw [h1, Fin.append_left, Fin.snoc_last]
              funext t
              exact hdg1 t
            · have h1 : eAssoc (Fin.natAdd c.I.card (Fin.natAdd 1 i)) =
                  Fin.natAdd (c.I.card + 1) i := by
                ext; simp [eAssoc]; omega
              simp only [Function.comp_apply, h1, Fin.append_right, fw, Ψw]
              rfl
        have hint := mem_interior_image_of_li_submersion (q := 1) (g := g1)
          eI (c.hVfam_open w) hΨw_cd hU_open hΨw_maps ha_cd ha_nz hL hg1_cd hfw_cd
          hI_li_w hI_span_w huV huL (funext fun _ ↦ sub_eq_zero.mpr heq) hli_sub
        have hsubA : fw '' {v ∈ Vw | (∀ j : Fin k, Ψw v ∈ L j) ∧ g1 v = 0} ⊆
            A_cell c (R_seq m) := by
          rintro _ ⟨v, ⟨hvV, hvL, hgv⟩, rfl⟩
          have hvR : ρw v = R_seq m := sub_eq_zero.mp (congrFun hgv 0)
          exact ⟨v, ⟨hvV, le_of_eq hvR, hvL⟩, rfl⟩
        exact hx_not_int (interior_mono hsubA hint)

/-! ### 5. Frontier Measure-Zero Theorem for `ℋ_n(D)` -/

/-- **Frontier Measure-Zero Theorem for `ℋ_n(D)`**: every compact Hausdorff limit `A ∈ ℋ_n(D)`
has its topological frontier contained in a zero-volume compact Hausdorff limit `Z ∈ ℋ_n(D)`. -/
theorem IsCompactLimit.exists_frontier_subset_zero_volume {D : OMinimalStructure} {n : ℕ}
    {A : Set (Fin n → ℝ)} (hA : IsCompactLimit D A) :
    ∃ Z : Set (Fin n → ℝ), IsCompactLimit D Z ∧ frontier A ⊆ Z ∧ volume Z = 0 := by
  obtain ⟨_, hA_cl, p, r, k, S, U, a, L, w_seq, hS, hU_def, hU_open, ha_def, ha_cd, ha_nz, hL,
    hlim⟩ := hA
  let pr := OMinimalStructure.splitLeft (p := n) (n := r) ∘ OMinimalStructure.squashPi
  let F : (Fin p → ℝ) → Set (Fin n → ℝ) := fun w ↦
    pr '' {y : Fin (n + r) → ℝ | Fin.append w y ∈ S ∧ ∀ j : Fin k, y ∈ L j}
  obtain ⟨S', hS'_def, hK_vol, hF_approx⟩ :=
    exists_uniform_frontier_witness hS hU_def hU_open ha_def ha_cd ha_nz hL
  let K : (Fin p → ℝ) → ℝ → Set (Fin n → ℝ) := fun w R ↦
    pr '' {y : Fin (n + r) → ℝ | Fin.append (Fin.snoc w R) y ∈ S' ∧ ∀ j : Fin k, y ∈ L j}
  -- Diagonal selection: for each `l`, pick `B l` within `1/(l+1)` of `closure (F (w_seq l))`.
  have hdiag : ∀ l : ℕ, ∃ (R_l : ℝ) (B_l : Set (Fin n → ℝ)),
      (∀ x ∈ B_l, ∃ y ∈ closure (F (w_seq l)), dist x y < 1 / ((l : ℝ) + 1)) ∧
      (∀ y ∈ closure (F (w_seq l)), ∃ x ∈ B_l, dist x y < 1 / ((l : ℝ) + 1)) ∧
      frontier B_l ⊆ K (w_seq l) R_l := by
    intro l
    obtain ⟨R_seq, A_seq, _, _, hAlim, hAfr⟩ := hF_approx (w_seq l)
    obtain ⟨M, hM⟩ := hAlim (1 / ((l : ℝ) + 1)) (by positivity)
    exact ⟨R_seq M, A_seq M, (hM M le_rfl).1, (hM M le_rfl).2, hAfr M⟩
  choose R_diag B_diag hB_fwd hB_bwd hB_fr using hdiag
  -- Show `HausdorffLimit B_diag A`.
  have hB_lim : HausdorffLimit B_diag A := by
    intro ε hε
    obtain ⟨N₁, hN₁⟩ := hlim (ε / 3) (by linarith)
    obtain ⟨N₂, hN₂⟩ := exists_nat_gt (3 / ε)
    refine ⟨max N₁ N₂, fun l hl ↦ ?_⟩
    have hl1 : N₁ ≤ l := le_of_max_le_left hl
    have hl2 : (N₂ : ℝ) ≤ (l : ℝ) := by exact_mod_cast le_of_max_le_right hl
    have hinv : 1 / ((l : ℝ) + 1) < ε / 3 := by
      have hpos : (0 : ℝ) < (l : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h3 : 3 / ε < (l : ℝ) + 1 := by linarith
      have h4 := (div_lt_iff₀ hε).mp h3
      linarith
    constructor
    · intro x hxB
      obtain ⟨y, hy_cl, hxy⟩ := hB_fwd l x hxB
      obtain ⟨y', hy'F, hyy'⟩ := Metric.mem_closure_iff.mp hy_cl (ε / 3) (by linarith)
      obtain ⟨z, hzA, hy'z⟩ := (hN₁ l hl1).1 y' hy'F
      exact ⟨z, hzA, by
        calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
          _ ≤ dist x y + (dist y y' + dist y' z) := by linarith [dist_triangle y y' z]
          _ < ε / 3 + (ε / 3 + ε / 3) := by linarith
          _ = ε := by ring⟩
    · intro z hzA
      obtain ⟨y, hyF, hyz⟩ := (hN₁ l hl1).2 z hzA
      obtain ⟨x, hxB, hxy⟩ := hB_bwd l y (subset_closure hyF)
      exact ⟨x, hxB, by
        calc dist x z ≤ dist x y + dist y z := dist_triangle x y z
          _ < ε / 3 + ε / 3 := by linarith
          _ < ε := by linarith⟩
  -- Extract a Blaschke convergent subsequence of `K (w_seq l) (R_diag l)` inside `ℋ_n(D)`.
  let w' : ℕ → Fin (p + 1) → ℝ := fun l ↦ Fin.snoc (w_seq l) (R_diag l)
  obtain ⟨φ, Z, hφ, hZ_lim_def, hZ_hl⟩ :=
    exists_subseq_isCompactLimit hS'_def hU_def hU_open ha_def ha_cd ha_nz hL w'
  have hfr_sub : frontier A ⊆ Z :=
    HausdorffLimit.frontier_subset_of_frontier_subset hA_cl (hB_lim.comp_strictMono hφ)
      hZ_lim_def.isClosed hZ_hl (fun l ↦ hB_fr (φ l))
  obtain ⟨N_box, hN_box⟩ := exists_uniform_box_components_proj hS'_def
    hU_def hU_open ha_def ha_cd ha_nz hL
  have hZ_int : interior Z = ∅ :=
    interior_eq_empty_of_zero_volume_hausdorffLimit
      (F := fun l ↦ K (w_seq (φ l)) (R_diag (φ l)))
      (fun l _ hx ↦ by obtain ⟨y, _, rfl⟩ := hx; exact squashPi_mem_closedCube _)
      hZ_lim_def.isClosed hZ_hl
      (fun l ↦ hK_vol (w_seq (φ l)) (R_diag (φ l)))
      (fun l lo hi ↦ hN_box (w' (φ l)) lo hi)
  exact ⟨Z, hZ_lim_def, hfr_sub, hZ_lim_def.interior_eq_empty_iff_volume_eq_zero.mp hZ_int⟩

end Real
