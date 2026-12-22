module

public import PaperLib.Combinatorics.StructuralDecomposition.PlanarMapChord
public import PaperLib.Combinatorics.StructuralDecomposition.ThomassenContractible
public import PaperLib.GroupTheory.GeometricGroupTheory.GraphMinor

/-!
# Combinatorial Planar Maps for 3-Connected Wagner-Planar Graphs

Proves that every finite `3`-vertex-connected Wagner-planar simple graph admits a combinatorial
planar map (`SimpleGraph.PlanarMap`), by strong induction on vertex count using Tutte's
contractible edge lemma (`exists_contractEdge_isVertexConnected_three`), cyclic neighbor
separation (`cyclic_separate_or_obstruction`), and planar map leaf/chord insertion.

## Main declarations

* `SimpleGraph.PlanarMap.exists_faceCycle_enum`: every face of a `2`-connected planar map is a
  simple cycle of length at least `3`.
* `SimpleGraph.IsWagnerPlanar.exists_planarMap_of_isVertexConnected_three`: every finite
  `3`-vertex-connected Wagner-planar graph admits a combinatorial `PlanarMap`.
-/

@[expose] public section

namespace SimpleGraph

open Equiv

/-! ### 1. Iterated Chord Insertion Along a Face Arc -/

section AddChordsAlongArc

variable {V : Type*}

private lemma addChordsAlongArc [Finite V] :
    ∀ (k : ℕ) {G : SimpleGraph V} (M : PlanarMap G) (d_root : G.Dart) (L : ℕ),
      1 ≤ L →
      (M.facePerm ^ (L + 2)) d_root = d_root →
      (∀ i j : ℕ, i < L + 2 → j < L + 2 →
        (M.facePerm ^ i) d_root = (M.facePerm ^ j) d_root → i = j) →
      (∀ i : ℕ, i ≤ L → ((M.facePerm ^ (i + 1)) d_root).fst ≠ d_root.fst) →
      ∀ (S : Finset ℕ), S.card = k →
      (∀ j ∈ S, 0 < j ∧ j < L) →
      (∀ j ∈ S, ¬ G.Adj d_root.fst ((M.facePerm ^ (j + 1)) d_root).fst) →
      (∀ i ∈ S, ∀ j ∈ S, i ≠ j →
        ((M.facePerm ^ (i + 1)) d_root).fst ≠ ((M.facePerm ^ (j + 1)) d_root).fst) →
      let s_max := if hS : S.Nonempty then S.max' hS else 0
      ∃ (G' : SimpleGraph V) (M' : PlanarMap G') (d' : G'.Dart),
        (∀ a b : V, G'.Adj a b ↔ G.Adj a b ∨
          (a = d_root.fst ∧ ∃ j ∈ S, b = ((M.facePerm ^ (j + 1)) d_root).fst) ∨
          (b = d_root.fst ∧ ∃ j ∈ S, a = ((M.facePerm ^ (j + 1)) d_root).fst)) ∧
        d'.fst = d_root.fst ∧
        (M'.facePerm ^ (L - s_max + 2)) d' = d' ∧
        (∀ i j : ℕ, i < L - s_max + 2 → j < L - s_max + 2 →
          (M'.facePerm ^ i) d' = (M'.facePerm ^ j) d' → i = j) ∧
        (∀ t : ℕ, t ≤ L - s_max →
          ((M'.facePerm ^ (t + 1)) d').fst = ((M.facePerm ^ (s_max + t + 1)) d_root).fst) := by
  intro k
  induction k with
  | zero =>
    intro G M d_root L _ hper hinj _ S hScard _ _ _
    have hSempty : S = ∅ := Finset.card_eq_zero.mp hScard
    have hnotne : ¬ S.Nonempty := by simp [hSempty]
    simp only [hnotne, ↓reduceDIte, Nat.sub_zero, zero_add]
    refine ⟨G, M, d_root, ?_, rfl, hper, hinj, fun t _ ↦ rfl⟩
    intro a b; simp [hSempty]
  | succ k ih =>
    intro G M d_root L hL hper hinj hroot_ne S hScard hS_range hS_nadj hS_inj
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    let m₀ := S.min' hSne
    have hm₀_mem : m₀ ∈ S := Finset.min'_mem S hSne
    have hm₀_range := hS_range m₀ hm₀_mem
    let d₂ := (M.facePerm ^ (m₀ + 1)) d_root
    have hface : M.SameFace d_root d₂ :=
      ⟨((m₀ + 1 : ℕ) : ℤ), by rw [zpow_natCast]⟩
    have hne : d_root.fst ≠ d₂.fst := (hroot_ne m₀ (by omega)).symm
    have hnadj : ¬ G.Adj d_root.fst d₂.fst := hS_nadj m₀ hm₀_mem
    let G₁ := addEdgeGraph G d_root.fst d₂.fst
    let M₁ := M.addChord hface hne hnadj
    let e := dartEquivAddEdge G hne hnadj
    let d₁ : G₁.Dart := e (Sum.inr false)
    have hd₁_fst : d₁.fst = d_root.fst := by
      dsimp only [d₁, e]; rw [dartEquivAddEdge_false]
    have hpow_add : ∀ a b : ℕ, (M.facePerm ^ a) ((M.facePerm ^ b) d_root) =
        (M.facePerm ^ (a + b)) d_root := fun a b ↦ by
      rw [← Perm.mul_apply, ← pow_add]
    have havoid : ∀ i : ℕ, 0 < i → i ≤ L - m₀ →
        (M.facePerm ^ i) d₂ ≠ d_root ∧ (M.facePerm ^ i) d₂ ≠ d₂ := by
      intro i hi0 hile
      dsimp only [d₂]
      rw [hpow_add]
      constructor
      · intro heq
        have h0 := hinj (i + (m₀ + 1)) 0 (by omega) (by omega) (by simpa using heq)
        omega
      · intro heq
        have h0 := hinj (i + (m₀ + 1)) (m₀ + 1) (by omega) (by omega) heq
        omega
    have harc : ∀ t : ℕ, t ≤ L - m₀ →
        (M₁.facePerm ^ (t + 1)) d₁ = e (Sum.inl ((M.facePerm ^ (t + (m₀ + 1))) d_root)) := by
      intro t ht
      have h := M.addChord_pow_facePerm_false_arc hface hne hnadj havoid t ht
      simpa [d₁, M₁, e, d₂, hpow_add] using h
    have harc_fst : ∀ t : ℕ, t ≤ L - m₀ →
        ((M₁.facePerm ^ (t + 1)) d₁).fst = ((M.facePerm ^ (m₀ + t + 1)) d_root).fst := by
      intro t ht
      rw [harc t ht]
      dsimp only [e]; rw [dartEquivAddEdge_inl]
      rw [show t + (m₀ + 1) = m₀ + t + 1 by omega]
    have hper₁ : (M₁.facePerm ^ (L - m₀ + 2)) d₁ = d₁ := by
      rw [show L - m₀ + 2 = (L - m₀ + 1) + 1 from rfl, pow_succ', Perm.mul_apply,
        harc (L - m₀) le_rfl]
      have hprev : M.facePerm ((M.facePerm ^ (L - m₀ + (m₀ + 1))) d_root) = d_root := by
        rw [← Perm.mul_apply, ← pow_succ']
        have heq : L - m₀ + (m₀ + 1) + 1 = L + 2 := by omega
        rw [heq]; exact hper
      exact M.addChord_facePerm_prev_eq_false hface hne hnadj hprev
    have hinj₁ : ∀ i j : ℕ, i < L - m₀ + 2 → j < L - m₀ + 2 →
        (M₁.facePerm ^ i) d₁ = (M₁.facePerm ^ j) d₁ → i = j := by
      intro i j hi hj heq
      cases i with
      | zero =>
        cases j with
        | zero => rfl
        | succ j' =>
          simp only [pow_zero, Perm.one_apply] at heq
          rw [harc j' (by omega)] at heq
          exact (Sum.inr_ne_inl (e.injective heq)).elim
      | succ i' =>
        cases j with
        | zero =>
          simp only [pow_zero, Perm.one_apply] at heq
          rw [harc i' (by omega)] at heq
          exact (Sum.inl_ne_inr (e.injective heq)).elim
        | succ j' =>
          rw [harc i' (by omega), harc j' (by omega)] at heq
          have h0 := Sum.inl.inj (e.injective heq)
          have h1 := hinj (i' + (m₀ + 1)) (j' + (m₀ + 1)) (by omega) (by omega) h0
          omega
    have hroot_ne₁ : ∀ i : ℕ, i ≤ L - m₀ →
        ((M₁.facePerm ^ (i + 1)) d₁).fst ≠ d₁.fst := by
      intro i hi
      rw [harc_fst i hi, hd₁_fst]
      exact hroot_ne (m₀ + i) (by omega)
    let S₁ : Finset ℕ := (S.erase m₀).image (fun j ↦ j - m₀)
    have hS₁_card : S₁.card = k := by
      have hinjS : Set.InjOn (fun j ↦ j - m₀) (S.erase m₀ : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have haS : a ∈ S := Finset.mem_of_mem_erase ha
        have hbS : b ∈ S := Finset.mem_of_mem_erase hb
        have hma : m₀ ≤ a := Finset.min'_le S a haS
        have hmb : m₀ ≤ b := Finset.min'_le S b hbS
        omega
      rw [Finset.card_image_of_injOn hinjS, Finset.card_erase_of_mem hm₀_mem, hScard]
      omega
    have hS₁_mem : ∀ r : ℕ, r ∈ S₁ ↔ ∃ j ∈ S, j ≠ m₀ ∧ j - m₀ = r := fun r ↦ by
      simp only [S₁, Finset.mem_image, Finset.mem_erase]
      exact ⟨fun ⟨j, ⟨hne, hjS⟩, hsub⟩ ↦ ⟨j, hjS, hne, hsub⟩,
        fun ⟨j, hjS, hne, hsub⟩ ↦ ⟨j, ⟨hne, hjS⟩, hsub⟩⟩
    have hS₁_range : ∀ r ∈ S₁, 0 < r ∧ r < L - m₀ := by
      intro r hr
      obtain ⟨j, hjS, hjne, rfl⟩ := (hS₁_mem r).mp hr
      have hmj : m₀ ≤ j := Finset.min'_le S j hjS
      have hjr := hS_range j hjS
      omega
    have hS₁_nadj : ∀ r ∈ S₁,
        ¬ G₁.Adj d₁.fst ((M₁.facePerm ^ (r + 1)) d₁).fst := by
      intro r hr
      obtain ⟨j, hjS, hjne, rfl⟩ := (hS₁_mem r).mp hr
      have hmj : m₀ ≤ j := Finset.min'_le S j hjS
      have hjr := hS_range j hjS
      rw [hd₁_fst, harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
      rw [addEdgeGraph_adj]
      rintro (hG | ⟨_, ⟨_, heq2⟩ | ⟨heq1, _⟩⟩)
      · exact hS_nadj j hjS hG
      · exact hS_inj j hjS m₀ hm₀_mem hjne heq2
      · exact hne heq1
    have hS₁_inj : ∀ r₁ ∈ S₁, ∀ r₂ ∈ S₁, r₁ ≠ r₂ →
        ((M₁.facePerm ^ (r₁ + 1)) d₁).fst ≠ ((M₁.facePerm ^ (r₂ + 1)) d₁).fst := by
      intro r₁ hr₁ r₂ hr₂ hne_r
      obtain ⟨j₁, hj₁S, _, rfl⟩ := (hS₁_mem r₁).mp hr₁
      obtain ⟨j₂, hj₂S, _, rfl⟩ := (hS₁_mem r₂).mp hr₂
      have hm1 : m₀ ≤ j₁ := Finset.min'_le S j₁ hj₁S
      have hm2 : m₀ ≤ j₂ := Finset.min'_le S j₂ hj₂S
      have hr1 := hS_range j₁ hj₁S
      have hr2 := hS_range j₂ hj₂S
      rw [harc_fst (j₁ - m₀) (by omega), harc_fst (j₂ - m₀) (by omega),
        show m₀ + (j₁ - m₀) + 1 = j₁ + 1 by omega,
        show m₀ + (j₂ - m₀) + 1 = j₂ + 1 by omega]
      exact hS_inj j₁ hj₁S j₂ hj₂S (fun h ↦ hne_r (by omega))
    obtain ⟨G', M', d', hadj', hd'_fst, hper', hinj', harc'⟩ :=
      ih M₁ d₁ (L - m₀) (by omega) hper₁ hinj₁ hroot_ne₁ S₁ hS₁_card
        hS₁_range hS₁_nadj hS₁_inj
    -- Relate S.max' hSne to m₀ + s_max₁
    have hmax_eq : m₀ + (if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0) = S.max' hSne := by
      by_cases hS₁ne : S₁.Nonempty
      · simp only [hS₁ne, ↓reduceDIte]
        have hmem_m := Finset.max'_mem S₁ hS₁ne
        obtain ⟨j₁, hj₁S, _, hj₁eq⟩ := (hS₁_mem _).mp hmem_m
        have hmj₁ : m₀ ≤ j₁ := Finset.min'_le S j₁ hj₁S
        have hle1 : m₀ + S₁.max' hS₁ne ≤ S.max' hSne := by
          have := Finset.le_max' S j₁ hj₁S; omega
        have hle2 : S.max' hSne ≤ m₀ + S₁.max' hS₁ne := by
          by_cases hmx : S.max' hSne = m₀
          · omega
          · have hmem_r : S.max' hSne - m₀ ∈ S₁ :=
              (hS₁_mem _).mpr ⟨S.max' hSne, Finset.max'_mem S hSne, hmx, rfl⟩
            have hle_r := Finset.le_max' S₁ _ hmem_r
            have hle_m := Finset.min'_le S (S.max' hSne) (Finset.max'_mem S hSne)
            omega
        omega
      · simp only [hS₁ne, ↓reduceDIte, add_zero]
        have hS₁emp : S₁ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hS₁ne
        have hle : S.max' hSne ≤ m₀ := by
          by_contra hgt
          have hmem : S.max' hSne - m₀ ∈ S₁ :=
            (hS₁_mem _).mpr ⟨S.max' hSne, Finset.max'_mem S hSne, by omega, rfl⟩
          simp [hS₁emp] at hmem
        have hge : m₀ ≤ S.max' hSne := Finset.min'_le S _ (Finset.max'_mem S hSne)
        omega
    simp only [hSne, ↓reduceDIte]
    have hsub_eq : L - S.max' hSne =
        L - m₀ - (if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0) := by omega
    refine ⟨G', M', d', ?_, hd'_fst.trans hd₁_fst, hsub_eq ▸ hper', hsub_eq ▸ hinj', ?_⟩
    · intro a b
      rw [hadj' a b, addEdgeGraph_adj, hd₁_fst]
      constructor
      · rintro ((hG | ⟨_, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩) |
            ⟨rfl, r, hr, rfl⟩ | ⟨rfl, r, hr, rfl⟩)
        · exact Or.inl hG
        · exact Or.inr (Or.inl ⟨rfl, m₀, hm₀_mem, rfl⟩)
        · exact Or.inr (Or.inr ⟨rfl, m₀, hm₀_mem, rfl⟩)
        · obtain ⟨j, hjS, _, rfl⟩ := (hS₁_mem r).mp hr
          have hmj := Finset.min'_le S j hjS
          have hjr := hS_range j hjS
          rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
          exact Or.inr (Or.inl ⟨rfl, j, hjS, rfl⟩)
        · obtain ⟨j, hjS, _, rfl⟩ := (hS₁_mem r).mp hr
          have hmj := Finset.min'_le S j hjS
          have hjr := hS_range j hjS
          rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
          exact Or.inr (Or.inr ⟨rfl, j, hjS, rfl⟩)
      · rintro (hG | ⟨rfl, j, hjS, rfl⟩ | ⟨rfl, j, hjS, rfl⟩)
        · exact Or.inl (Or.inl hG)
        · by_cases hjm : j = m₀
          · subst hjm; exact Or.inl (Or.inr ⟨hne, Or.inl ⟨rfl, rfl⟩⟩)
          · right; left
            refine ⟨rfl, j - m₀, (hS₁_mem _).mpr ⟨j, hjS, hjm, rfl⟩, ?_⟩
            have hmj := Finset.min'_le S j hjS
            have hjr := hS_range j hjS
            rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
        · by_cases hjm : j = m₀
          · subst hjm; exact Or.inl (Or.inr ⟨hne.symm, Or.inr ⟨rfl, rfl⟩⟩)
          · right; right
            refine ⟨rfl, j - m₀, (hS₁_mem _).mpr ⟨j, hjS, hjm, rfl⟩, ?_⟩
            have hmj := Finset.min'_le S j hjS
            have hjr := hS_range j hjS
            rw [harc_fst (j - m₀) (by omega), show m₀ + (j - m₀) + 1 = j + 1 by omega]
    · intro t ht
      have h1 := harc' t (by omega)
      rw [h1]
      set s₁ := if hS₁ : S₁.Nonempty then S₁.max' hS₁ else 0
      change m₀ + s₁ = S.max' hSne at hmax_eq
      have hs_lt : S.max' hSne < L := (hS_range _ (Finset.max'_mem S hSne)).2
      have h2 := harc_fst (s₁ + t) (by omega)
      rw [show s₁ + t + 1 = (s₁ + t) + 1 from rfl, h2,
        show m₀ + (s₁ + t) + 1 = S.max' hSne + t + 1 by omega]

end AddChordsAlongArc

/-! ### 2. Simple-Cycle Enumeration of Faces in `2`-Connected Planar Maps -/

section FaceCycleEnum

variable {V : Type*}

/-- Every face of a `2`-vertex-connected finite combinatorial planar map is a simple cycle of
length `m ≥ 3`. -/
theorem PlanarMap.exists_faceCycle_enum [Finite V] {G : SimpleGraph V}
    (h2 : G.IsVertexConnected 2) (M : PlanarMap G) (d₀ : G.Dart) :
    ∃ (m : ℕ), 3 ≤ m ∧ (M.facePerm ^ m) d₀ = d₀ ∧
      (∀ i j : ℕ, i < m → j < m →
        (M.facePerm ^ i) d₀ = (M.facePerm ^ j) d₀ → i = j) ∧
      Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.val) d₀).fst) ∧
      (∀ i : Fin m, G.Adj ((M.facePerm ^ i.val) d₀).fst
        ((M.facePerm ^ ((i.val + 1) % m)) d₀).fst) ∧
      (∀ d : G.Dart, M.SameFace d₀ d ↔ ∃ i : Fin m, (M.facePerm ^ i.val) d₀ = d) := by
  let _ : Finite G.Dart := M.finite_dart
  let _ := Fintype.ofFinite V
  let m := Function.minimalPeriod M.facePerm d₀
  have hper_pt : d₀ ∈ Function.periodicPts M.facePerm :=
    M.facePerm.injective.mem_periodicPts d₀
  have hm_pos : 0 < m := Function.minimalPeriod_pos_of_mem_periodicPts hper_pt
  have hper : (M.facePerm ^ m) d₀ = d₀ := by
    rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  have hinj_dart : ∀ i j : ℕ, i < m → j < m →
      (M.facePerm ^ i) d₀ = (M.facePerm ^ j) d₀ → i = j := by
    intro i j hi hj heq
    have hmem : ∀ a b : ℕ, a < b → b < m →
        (M.facePerm ^ a) d₀ = (M.facePerm ^ b) d₀ → False := by
      intro a b hab hbm hEq
      have hba : (M.facePerm ^ (b - a)) d₀ = d₀ := by
        apply (M.facePerm ^ a).injective
        rw [← Perm.mul_apply, ← pow_add, show a + (b - a) = b by omega]
        exact hEq.symm
      have hper_ba : Function.IsPeriodicPt M.facePerm (b - a) d₀ := by
        rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Perm.coe_pow]; exact hba
      have hle : m ≤ b - a := hper_ba.minimalPeriod_le (by omega)
      omega
    rcases lt_trichotomy i j with hlt | rfl | hgt
    · exact (hmem i j hlt hj heq).elim
    · rfl
    · exact (hmem j i hgt hi heq.symm).elim
  have hne1 : m ≠ 1 := by
    intro hm1
    have h1 : M.facePerm d₀ = d₀ := by simpa [hm1] using hper
    have hfst : d₀.snd = d₀.fst := by
      rw [← M.facePerm_fst d₀, h1]
    exact d₀.adj.ne' hfst
  have hne2 : m ≠ 2 := by
    intro hm2
    have h2per : M.facePerm (M.facePerm d₀) = d₀ := by
      simpa [hm2, pow_two, Perm.mul_apply] using hper
    have hsymm : M.facePerm d₀ = d₀.symm := by
      apply Dart.ext; apply Prod.ext
      · exact M.facePerm_fst d₀
      · change (M.facePerm d₀).snd = d₀.fst
        rw [← M.facePerm_fst (M.facePerm d₀), h2per]
    have hrot_fix : M.rot d₀.symm = d₀.symm := by
      have hf : M.facePerm d₀ = M.rot d₀.symm := by
        rw [PlanarMap.facePerm_def, Perm.mul_apply]; rfl
      rw [← hf, hsymm]
    classical
    have hdeg := h2.two_le_degree_of_two d₀.snd
    have hcard_pos : 0 < ((G.neighborFinset d₀.snd).erase d₀.fst).card := by
      have hmem : d₀.fst ∈ G.neighborFinset d₀.snd :=
        (G.mem_neighborFinset d₀.snd d₀.fst).mpr d₀.adj.symm
      rw [Finset.card_erase_of_mem hmem, G.card_neighborFinset_eq_degree]
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp hcard_pos
    rw [Finset.mem_erase, G.mem_neighborFinset] at hw
    let e : G.Dart := ⟨(d₀.snd, w), hw.2⟩
    have hsc : M.rot.SameCycle d₀.symm e := M.sameCycle_of_fst_eq d₀.symm e rfl
    obtain ⟨k, hk⟩ := hsc.exists_nat_pow_eq
    have hfix_pow : ∀ n : ℕ, (M.rot ^ n) d₀.symm = d₀.symm := fun n ↦ by
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', Perm.mul_apply, ih, hrot_fix]
    rw [hfix_pow k] at hk
    exact hw.1 (congrArg (fun d : G.Dart ↦ d.snd) hk).symm
  have hm3 : 3 ≤ m := by omega
  have hc_inj : Function.Injective (fun i : Fin m ↦ ((M.facePerm ^ i.val) d₀).fst) := by
    intro i j hfst
    have hsc : M.SameFace ((M.facePerm ^ i.val) d₀) ((M.facePerm ^ j.val) d₀) :=
      (M.sameFace_symm ⟨(i.val : ℤ), by rw [zpow_natCast]⟩).trans
        ⟨(j.val : ℤ), by rw [zpow_natCast]⟩
    have hEq := M.eq_of_sameFace_of_fst_eq h2 hsc hfst
    exact Fin.ext (hinj_dart i.val j.val i.isLt j.isLt hEq)
  have hc_adj : ∀ i : Fin m,
      G.Adj ((M.facePerm ^ i.val) d₀).fst ((M.facePerm ^ ((i.val + 1) % m)) d₀).fst := by
    intro i
    have hstep : ((M.facePerm ^ i.val) d₀).snd = ((M.facePerm ^ (i.val + 1)) d₀).fst := by
      rw [pow_succ', Perm.mul_apply, M.facePerm_fst]
    by_cases hlt : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt hlt, ← hstep]
      exact ((M.facePerm ^ i.val) d₀).adj
    · have hm_eq : i.val + 1 = m := by omega
      have h0 : ((M.facePerm ^ ((i.val + 1) % m)) d₀).fst =
          ((M.facePerm ^ (i.val + 1)) d₀).fst := by
        rw [hm_eq, Nat.mod_self, pow_zero, Perm.one_apply, hper]
      rw [h0, ← hstep]
      exact ((M.facePerm ^ i.val) d₀).adj
  have hsame : ∀ d : G.Dart,
      M.SameFace d₀ d ↔ ∃ i : Fin m, (M.facePerm ^ i.val) d₀ = d := by
    intro d
    constructor
    · intro hsc
      obtain ⟨n, rfl⟩ := hsc.exists_nat_pow_eq
      refine ⟨⟨n % m, Nat.mod_lt n hm_pos⟩, ?_⟩
      have hmod : ∀ q r : ℕ, (M.facePerm ^ (m * q + r)) d₀ = (M.facePerm ^ r) d₀ := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show m * (q + 1) + r = m + (m * q + r) by ring, pow_add, Perm.mul_apply, ih]
          rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper]
      have hdiv := hmod (n / m) (n % m)
      rw [Nat.div_add_mod] at hdiv
      exact hdiv.symm
    · rintro ⟨i, rfl⟩
      exact ⟨(i.val : ℤ), by rw [zpow_natCast]⟩
  exact ⟨m, hm3, hper, hinj_dart, hc_inj, hc_adj, hsame⟩

end FaceCycleEnum

/-! ### 3. Planar Maps for `3`-Connected Wagner-Planar Graphs -/

section WagnerThreeConnected

variable {V W : Type*}

private lemma iso_isVertexConnected_two [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (hG : G.IsVertexConnected 2) : H.IsVertexConnected 2 := by
  let _ := Fintype.ofFinite V
  let _ := Fintype.ofFinite W
  rw [isVertexConnected_two_iff_card] at hG ⊢
  refine ⟨by rw [← Fintype.card_congr e.toEquiv]; exact hG.1, fun w ↦ ?_⟩
  have hconn := hG.2 (e.symm w)
  have himg : ∀ u : ({e.symm w}ᶜ : Set V), e u.val ∈ ({w}ᶜ : Set W) := fun ⟨u, hu⟩ h ↦
    hu (by simp only [Set.mem_singleton_iff]; exact (e.symm_apply_eq.mpr h.symm).symm)
  let f : ({e.symm w}ᶜ : Set V) → ({w}ᶜ : Set W) := fun u ↦ ⟨e u.val, himg u⟩
  rw [connected_iff]
  refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_, ⟨f hconn.nonempty.some⟩⟩
  have ha' : e.symm a ∈ ({e.symm w}ᶜ : Set V) := fun h ↦
    ha (by simp only [Set.mem_singleton_iff] at h ⊢; exact e.symm.injective h)
  have hb' : e.symm b ∈ ({e.symm w}ᶜ : Set V) := fun h ↦
    hb (by simp only [Set.mem_singleton_iff] at h ⊢; exact e.symm.injective h)
  obtain ⟨p⟩ := hconn.preconnected ⟨e.symm a, ha'⟩ ⟨e.symm b, hb'⟩
  have hmap : ∀ {x y : ({e.symm w}ᶜ : Set V)},
      (G.induce ({e.symm w}ᶜ : Set V)).Walk x y →
      (H.induce ({w}ᶜ : Set W)).Reachable (f x) (f y) := by
    intro x y q
    induction q with
    | nil => exact .refl _
    | @cons x₁ x₂ _ h12 _ ih =>
      have hadj : (H.induce ({w}ᶜ : Set W)).Adj (f x₁) (f x₂) := e.map_rel_iff.mpr h12
      exact hadj.reachable.trans ih
  have hr := hmap p
  convert hr using 1 <;> (apply Subtype.ext; exact (e.apply_symm_apply _).symm)

private lemma exists_three_sorted {α : Type*} [LinearOrder α] {S : Finset α}
    (hcard : 3 ≤ S.card) :
    ∃ a b c : α, a < b ∧ b < c ∧ a ∈ S ∧ b ∈ S ∧ c ∈ S := by
  have hne0 : S.Nonempty := Finset.card_pos.mp (by omega)
  let a := S.min' hne0
  have ha : a ∈ S := Finset.min'_mem S hne0
  let S₁ := S.erase a
  have hne1 : S₁.Nonempty := by
    have : 2 ≤ S₁.card := by rw [Finset.card_erase_of_mem ha]; omega
    exact Finset.card_pos.mp (by omega)
  let b := S₁.min' hne1
  have hb1 : b ∈ S₁ := Finset.min'_mem S₁ hne1
  have hb : b ∈ S := Finset.mem_of_mem_erase hb1
  have hab_ne : a ≠ b := (Finset.ne_of_mem_erase hb1).symm
  have hab : a < b := lt_of_le_of_ne (Finset.min'_le S b hb) hab_ne
  let S₂ := S₁.erase b
  have hne2 : S₂.Nonempty := by
    have : 1 ≤ S₂.card := by
      rw [Finset.card_erase_of_mem hb1, Finset.card_erase_of_mem ha]; omega
    exact Finset.card_pos.mp (by omega)
  let c := S₂.min' hne2
  have hc2 : c ∈ S₂ := Finset.min'_mem S₂ hne2
  have hc1 : c ∈ S₁ := Finset.mem_of_mem_erase hc2
  have hc : c ∈ S := Finset.mem_of_mem_erase hc1
  have hbc_ne : b ≠ c := (Finset.ne_of_mem_erase hc2).symm
  have hbc : b < c := lt_of_le_of_ne (Finset.min'_le S₁ c hc1) hbc_ne
  exact ⟨a, b, c, hab, hbc, ha, hb, hc⟩

/-- Uncontracting an edge `G.Adj x y` whose contraction preserves `3`-connectivity lifts a
`PlanarMap` on `G.contractEdge s(x, y)` back to a `PlanarMap` on `G`, using Wagner planarity
to rule out `K₅` and `K_{3,3}` obstructions. -/
private lemma exists_planarMap_of_contractEdge [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h3 : G.IsVertexConnected 3) {x y : V} (hxy : G.Adj x y)
    (h3' : (G.contractEdge s(x, y)).IsVertexConnected 3)
    (M' : PlanarMap (G.contractEdge s(x, y))) :
    Nonempty (PlanarMap G) := by
  classical
  let _ := Fintype.ofFinite V
  let Q := Quotient (edgeSetoid s(x, y))
  let _ : Finite Q := inferInstance
  let _ := Fintype.ofFinite Q
  let Gc := G.contractEdge s(x, y)
  let v_xy : Q := contractProj s(x, y) x
  have hproj_y : contractProj s(x, y) y = v_xy :=
    contractProj_eq_iff.mpr (Or.inr Sym2.eq_swap)
  have hproj_eq_vxy : ∀ v : V, contractProj s(x, y) v = v_xy ↔ v = x ∨ v = y := fun v ↦ by
    rw [contractProj_eq_iff, Sym2.eq_iff]
    constructor
    · rintro (h | ⟨h1, _⟩ | ⟨h1, _⟩)
      · exact Or.inl h
      · exact Or.inl h1
      · exact Or.inr h1
    · rintro (rfl | rfl)
      · exact Or.inl rfl
      · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
  -- Canonical isomorphism G - {x, y} ≃g Gc - {v_xy}
  have hf_mem : ∀ w : ({x, y}ᶜ : Set V), contractProj s(x, y) w.val ∈ ({v_xy}ᶜ : Set Q) := by
    intro ⟨w, hw⟩ h
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hw
    simp only [Set.mem_singleton_iff] at h
    rcases (hproj_eq_vxy w).mp h with rfl | rfl
    · exact hw.1 rfl
    · exact hw.2 rfl
  let f : ({x, y}ᶜ : Set V) → ({v_xy}ᶜ : Set Q) :=
    fun w ↦ ⟨contractProj s(x, y) w.val, hf_mem w⟩
  have hf_bij : Function.Bijective f := by
    constructor
    · intro ⟨a, ha⟩ ⟨b, hb⟩ hab
      have heq : contractProj s(x, y) a = contractProj s(x, y) b := congrArg Subtype.val hab
      rcases contractProj_eq_iff.mp heq with rfl | hpair
      · rfl
      · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
        rcases Sym2.eq_iff.mp hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
        · exact (ha.1 rfl).elim
        · exact (ha.2 rfl).elim
    · rintro ⟨q, hq⟩
      obtain ⟨w, rfl⟩ := Quotient.exists_rep q
      have hw : w ∈ ({x, y}ᶜ : Set V) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at hq
        have hnot := (hproj_eq_vxy w).not.mp hq
        tauto
      exact ⟨⟨w, hw⟩, rfl⟩
  let eCompl : G.induce ({x, y}ᶜ : Set V) ≃g Gc.induce ({v_xy}ᶜ : Set Q) :=
    { toEquiv := Equiv.ofBijective f hf_bij
      map_rel_iff' := by
        intro ⟨a, ha⟩ ⟨b, hb⟩
        change Gc.Adj (contractProj s(x, y) a) (contractProj s(x, y) b) ↔ G.Adj a b
        rw [contractEdge_adj_iff]
        constructor
        · rintro ⟨_, a', b', hadj, ha', hb'⟩
          have ha_eq : a' = a := by
            rcases contractProj_eq_iff.mp ha' with rfl | hpair
            · rfl
            · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                not_or] at ha
              rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact (ha.2 rfl).elim
              · exact (ha.1 rfl).elim
          have hb_eq : b' = b := by
            rcases contractProj_eq_iff.mp hb' with rfl | hpair
            · rfl
            · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff,
                not_or] at hb
              rcases Sym2.eq_iff.mp hpair with ⟨_, rfl⟩ | ⟨_, rfl⟩
              · exact (hb.2 rfl).elim
              · exact (hb.1 rfl).elim
          rw [← ha_eq, ← hb_eq]; exact hadj
        · intro hadj
          refine ⟨fun heq ↦ ?_, a, b, hadj, rfl, rfl⟩
          have hsub : (⟨a, ha⟩ : ({x, y}ᶜ : Set V)) = ⟨b, hb⟩ :=
            hf_bij.1 (Subtype.ext heq)
          exact hadj.ne (congrArg Subtype.val hsub) }
  -- Delete v_xy from M' and transport to G₀ := G.induce ({x, y}ᶜ)
  let G₀ := G.induce ({x, y}ᶜ : Set V)
  have h2' : Gc.IsVertexConnected 2 := h3'.anti (by norm_num)
  let M_del : PlanarMap (Gc.induce ({v_xy}ᶜ : Set Q)) := M'.deleteVertex h2' v_xy
  let M₀ : PlanarMap G₀ := M_del.ofIso eCompl.symm
  have h2_del : (Gc.induce ({v_xy}ᶜ : Set Q)).IsVertexConnected 2 :=
    h3'.induce_compl_singleton_of_three v_xy
  have h2₀ : G₀.IsVertexConnected 2 := iso_isVertexConnected_two eCompl.symm h2_del
  -- Anchor dart on the merged face of M_del
  have hdeg_vxy := h2'.two_le_degree_of_two v_xy
  have hpos_vxy : 0 < (Gc.neighborFinset v_xy).card := by
    rw [Gc.card_neighborFinset_eq_degree]; omega
  obtain ⟨w_q, hw_q⟩ := Finset.card_pos.mp hpos_vxy
  let e_xy : Gc.Dart := ⟨(v_xy, w_q), (Gc.mem_neighborFinset v_xy w_q).mp hw_q⟩
  have hdisj_xy := M'.facePerm_disjoint_of_fst_eq h2' (e := e_xy) rfl
  let d_anc_del : (Gc.induce ({v_xy}ᶜ : Set Q)).Dart :=
    dartLiftCompl v_xy (M'.facePerm e_xy) hdisj_xy.1 hdisj_xy.2
  let d_anc : G₀.Dart := PlanarMap.dartEquivOfIso eCompl.symm d_anc_del
  obtain ⟨m, hm3, hper₀, hinj₀, hc_inj, hc_adj, hsame₀⟩ :=
    M₀.exists_faceCycle_enum h2₀ d_anc
  let c : Fin m → ({x, y}ᶜ : Set V) := fun i ↦ ((M₀.facePerm ^ i.val) d_anc).fst
  -- Every neighbor of x or y in {x, y}ᶜ lies on the cycle c
  have hnbr_on_cycle : ∀ w : ({x, y}ᶜ : Set V),
      (G.Adj x w.val ∨ G.Adj y w.val) → ∃ i : Fin m, c i = w := by
    intro w hxyw
    have hq_adj : Gc.Adj v_xy (eCompl w).val := by
      rw [contractEdge_adj_iff]
      have hne : v_xy ≠ (eCompl w).val := fun h ↦ (eCompl w).property (by simpa using h.symm)
      rcases hxyw with hxw | hyw
      · exact ⟨hne, x, w.val, hxw, rfl, rfl⟩
      · exact ⟨hne, y, w.val, hyw, hproj_y, rfl⟩
    let e_w : Gc.Dart := ⟨(v_xy, (eCompl w).val), hq_adj⟩
    have hdisj_w := M'.facePerm_disjoint_of_fst_eq h2' (e := e_w) rfl
    let d_w_del : (Gc.induce ({v_xy}ᶜ : Set Q)).Dart :=
      dartLiftCompl v_xy (M'.facePerm e_w) hdisj_w.1 hdisj_w.2
    have hsc_del : M_del.SameFace d_anc_del d_w_del := by
      refine (M'.deleteVertex_mem_merged_iff h2' (e := e_xy) rfl d_w_del).mpr ⟨e_w, rfl, ?_⟩
      change M'.SameFace (M'.facePerm e_w) e_w
      exact M'.sameFace_symm ⟨1, by simp⟩
    let d_w : G₀.Dart := PlanarMap.dartEquivOfIso eCompl.symm d_w_del
    have hsc₀ : M₀.SameFace d_anc d_w :=
      (M_del.ofIso_sameFace_iff eCompl.symm d_anc_del d_w_del).mpr hsc_del
    obtain ⟨i, hi⟩ := (hsame₀ d_w).mp hsc₀
    refine ⟨i, ?_⟩
    change ((M₀.facePerm ^ i.val) d_anc).fst = w
    rw [hi]
    change eCompl.symm d_w_del.fst = w
    have hdw_fst : d_w_del.fst = eCompl w := by
      apply Subtype.ext
      change (M'.facePerm e_w).fst = (eCompl w).val
      rw [M'.facePerm_fst]
    rw [hdw_fst, eCompl.symm_apply_apply]
  -- Define neighbor sets A (for x) and B (for y) on Fin m
  let A : Finset (Fin m) := Finset.univ.filter (fun i ↦ G.Adj x (c i).val)
  let B : Finset (Fin m) := Finset.univ.filter (fun i ↦ G.Adj y (c i).val)
  have hcard_ge_two : ∀ (u v : V) (huv : G.Adj u v)
      (S : Finset (Fin m)),
      (∀ i, i ∈ S ↔ G.Adj u (c i).val) →
      (∀ w : ({x, y}ᶜ : Set V), G.Adj u w.val → ∃ i : Fin m, c i = w) →
      (u = x ∨ u = y) → (v = x ∨ v = y) →
      2 ≤ S.card := by
    intro u v huv S hmemS hcov hu hv
    have h2v : (G.induce ({v}ᶜ : Set V)).IsVertexConnected 2 :=
      h3.induce_compl_singleton_of_three v
    have hu_mem : u ∈ ({v}ᶜ : Set V) := by
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]; exact huv.ne
    have hdeg := h2v.two_le_degree_of_two ⟨u, hu_mem⟩
    rw [← (G.induce ({v}ᶜ : Set V)).card_neighborFinset_eq_degree] at hdeg
    have hsub : (G.induce ({v}ᶜ : Set V)).neighborFinset ⟨u, hu_mem⟩ ⊆
        S.image (fun i ↦ (⟨(c i).val, by
          have hc := (c i).property
          simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc ⊢
          rcases hv with rfl | rfl
          · exact hc.1
          · exact hc.2⟩ : ({v}ᶜ : Set V))) := by
      intro ⟨z, hz⟩ hzn
      rw [SimpleGraph.mem_neighborFinset] at hzn
      have hz_adj : G.Adj u z := hzn
      have hz_mem : z ∈ ({x, y}ᶜ : Set V) := by
        simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz ⊢
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
        · exact (huv.ne rfl).elim
        · exact ⟨hz_adj.ne', hz⟩
        · exact ⟨hz, hz_adj.ne'⟩
        · exact (huv.ne rfl).elim
      obtain ⟨i, hi⟩ := hcov ⟨z, hz_mem⟩ hz_adj
      refine Finset.mem_image.mpr ⟨i, (hmemS i).mpr ?_, Subtype.ext ?_⟩
      · rw [hi]; exact hz_adj
      · dsimp only; rw [hi]
    exact hdeg.trans ((Finset.card_le_card hsub).trans Finset.card_image_le)
  have hA2 : 2 ≤ A.card :=
    hcard_ge_two x y hxy A (fun i ↦ by simp [A]) (fun w hw ↦ hnbr_on_cycle w (Or.inl hw))
      (Or.inl rfl) (Or.inr rfl)
  have hB2 : 2 ≤ B.card :=
    hcard_ge_two y x hxy.symm B (fun i ↦ by simp [B]) (fun w hw ↦ hnbr_on_cycle w (Or.inr hw))
      (Or.inr rfl) (Or.inl rfl)
  -- Helper cycle facts in G
  let cv : Fin m → V := fun i ↦ (c i).val
  have hcv_inj : Function.Injective cv := fun i j h ↦ hc_inj (Subtype.ext h)
  have hcv_x : ∀ i, cv i ≠ x := fun i ↦ by
    have hc := (c i).property
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    exact hc.1
  have hcv_y : ∀ i, cv i ≠ y := fun i ↦ by
    have hc := (c i).property
    simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hc
    exact hc.2
  have hcv_adj : ∀ i : Fin m, G.Adj (cv i) (cv ⟨(i.val + 1) % m, Nat.mod_lt _ (by omega)⟩) :=
    fun i ↦ hc_adj i
  -- Apply Cyclic Separation Lemma
  rcases cyclic_separate_or_obstruction hm3 hA2 hB2 with hcommon | halt | hsep
  · -- Case 1: 3 common neighbors -> K₅ minor
    obtain ⟨i₀, i₁, i₂, h01, h12, h0, h1, h2⟩ := exists_three_sorted hcommon
    simp only [Finset.mem_inter, A, B, Finset.mem_filter, Finset.mem_univ, true_and] at h0 h1 h2
    exact (hW.not_isMinor_completeGraph_fin5 (isMinor_completeGraph_fin5_of_cycle_common
      hxy hm3 hcv_inj hcv_x hcv_y hcv_adj h01 h12 h0.1 h1.1 h2.1 h0.2 h1.2 h2.2)).elim
  · -- Case 2: alternating 4-tuple -> K_{3,3} minor
    obtain ⟨i₁, j₁, i₂, j₂, h1, h2, h3_, hor⟩ := halt
    rcases hor with ⟨ha1, ha2, hb1, hb2⟩ | ⟨hb1, hb2, ha1, ha2⟩
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2 hb1 hb2
      exact (hW.not_isMinor_completeBipartiteGraph_fin3
        (isMinor_completeBipartiteGraph_fin3_of_cycle_alt
          hxy hm3 hcv_inj hcv_x hcv_y hcv_adj h1 h2 h3_ ha1 ha2 hb1 hb2)).elim
    · simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2 hb1 hb2
      exact (hW.not_isMinor_completeBipartiteGraph_fin3
        (isMinor_completeBipartiteGraph_fin3_of_cycle_alt
          hxy.symm hm3 hcv_inj hcv_y hcv_x hcv_adj h1 h2 h3_ hb1 hb2 ha1 ha2)).elim
  · -- Case 3: separated cyclic arcs -> attach x then y via addLeaf + addChordsAlongArc
    obtain ⟨p, s, hs0, hsm, hpA, hqA, hA_le, hB_out⟩ := hsep
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hpA hqA
    let d_st : G₀.Dart := (M₀.facePerm ^ p.val) d_anc
    have hpow_st : ∀ k : ℕ,
        (M₀.facePerm ^ k) d_st = (M₀.facePerm ^ ((p.val + k) % m)) d_anc := by
      intro k
      dsimp only [d_st]
      rw [← Perm.mul_apply, ← pow_add, add_comm k p.val]
      have hmod : ∀ q r : ℕ,
          (M₀.facePerm ^ (m * q + r)) d_anc = (M₀.facePerm ^ r) d_anc := by
        intro q r
        induction q with
        | zero => simp
        | succ q ih =>
          rw [show m * (q + 1) + r = m + (m * q + r) by ring, pow_add, Perm.mul_apply, ih]
          rw [← Perm.mul_apply, ← pow_add, add_comm, pow_add, Perm.mul_apply, hper₀]
      have hdiv := hmod ((p.val + k) / m) ((p.val + k) % m)
      rwa [Nat.div_add_mod] at hdiv
    have hper_st : (M₀.facePerm ^ m) d_st = d_st := by
      rw [hpow_st m, Nat.add_mod_right, Nat.mod_eq_of_lt p.isLt]
    have hinj_st : ∀ i j : ℕ, i < m → j < m →
        (M₀.facePerm ^ i) d_st = (M₀.facePerm ^ j) d_st → i = j := by
      intro i j hi hj heq
      rw [hpow_st i, hpow_st j] at heq
      have hmod := hinj₀ ((p.val + i) % m) ((p.val + j) % m)
        (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega)) heq
      have hd1 := cycDist_shift p hi
      have hd2 := cycDist_shift p hj
      rw [← hd1, ← hd2]
      congr 1; exact Fin.ext hmod
    -- Step A: attach x as a leaf at d_st.fst (= c p)
    let M₁ := M₀.addLeaf d_st
    let G₁ := addLeafGraph G₀ d_st.fst
    let e₁ := dartEquivAddLeaf G₀ d_st.fst
    let d_x0 : G₁.Dart := e₁ (Sum.inr true)
    have hd_x0_fst : d_x0.fst = none := by dsimp only [d_x0, e₁]; rw [dartEquivAddLeaf_true]
    have havoid₁ : ∀ i : ℕ, 0 < i → i ≤ m - 1 → (M₀.facePerm ^ i) d_st ≠ d_st := by
      intro i hi0 hile heq
      have h0 := hinj_st i 0 (by omega) (by omega) (by simpa using heq)
      omega
    have harc₁ : ∀ j : ℕ, j ≤ m - 1 →
        (M₁.facePerm ^ (j + 1)) d_x0 = e₁ (Sum.inl ((M₀.facePerm ^ j) d_st)) :=
      fun j hj ↦ M₀.addLeaf_pow_facePerm_arc havoid₁ j hj
    have hstep_m1 : (M₁.facePerm ^ (m + 1)) d_x0 = e₁ (Sum.inr false) := by
      rw [show m + 1 = ((m - 1) + 1) + 1 by omega, pow_succ', Perm.mul_apply,
        harc₁ (m - 1) le_rfl]
      have hprev : M₀.facePerm ((M₀.facePerm ^ (m - 1)) d_st) = d_st := by
        rw [← Perm.mul_apply, ← pow_succ', show m - 1 + 1 = m by omega]; exact hper_st
      exact M₀.addLeaf_facePerm_prev_eq_false hprev
    have hper₁ : (M₁.facePerm ^ (m + 2)) d_x0 = d_x0 := by
      rw [show m + 2 = (m + 1) + 1 from rfl, pow_succ', Perm.mul_apply, hstep_m1]
      exact M₀.addLeaf_facePerm_false d_st
    have hinj₁ : ∀ i j : ℕ, i < m + 2 → j < m + 2 →
        (M₁.facePerm ^ i) d_x0 = (M₁.facePerm ^ j) d_x0 → i = j := by
      intro i j hi hj heq
      have hclass : ∀ k : ℕ, k < m + 2 →
          (k = 0 ∧ (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inr true)) ∨
          (1 ≤ k ∧ k ≤ m ∧
            (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inl ((M₀.facePerm ^ (k - 1)) d_st))) ∨
          (k = m + 1 ∧ (M₁.facePerm ^ k) d_x0 = e₁ (Sum.inr false)) := by
        intro k hk
        by_cases hk0 : k = 0
        · left; subst hk0; exact ⟨rfl, rfl⟩
        · by_cases hkm : k ≤ m
          · right; left
            refine ⟨by omega, hkm, ?_⟩
            simpa [show k - 1 + 1 = k by omega] using harc₁ (k - 1) (by omega)
          · right; right
            have hkeq : k = m + 1 := by omega
            subst hkeq; exact ⟨rfl, hstep_m1⟩
      rcases hclass i hi with ⟨rfl, hi_eq⟩ | ⟨hi1, hi2, hi_eq⟩ | ⟨rfl, hi_eq⟩ <;>
        rcases hclass j hj with ⟨rfl, hj_eq⟩ | ⟨hj1, hj2, hj_eq⟩ | ⟨rfl, hj_eq⟩
      · rfl
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₁.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₁.injective heq); simp at this
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₁.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq
        have h0 := Sum.inl.inj (e₁.injective heq)
        have h1 := hinj_st (i - 1) (j - 1) (by omega) (by omega) h0
        omega
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₁.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₁.injective heq); simp at this
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₁.injective heq)).elim
      · rfl
    have hfst₁_lt : ∀ j : ℕ, j < m →
        ((M₁.facePerm ^ (j + 1)) d_x0).fst =
          some (c ⟨(p.val + j) % m, Nat.mod_lt _ (by omega)⟩) := by
      intro j hj
      rw [harc₁ j (by omega)]
      dsimp only [e₁]; rw [dartEquivAddLeaf_inl]
      change some (((M₀.facePerm ^ j) d_st).fst) = _
      rw [hpow_st j]
    have hfst₁_m : ((M₁.facePerm ^ (m + 1)) d_x0).fst = some (c p) := by
      rw [hstep_m1]; dsimp only [e₁]; rw [dartEquivAddLeaf_false]
    have hroot_ne₁ : ∀ i : ℕ, i ≤ m →
        ((M₁.facePerm ^ (i + 1)) d_x0).fst ≠ d_x0.fst := by
      intro i hi
      rw [hd_x0_fst]
      by_cases hilt : i < m
      · rw [hfst₁_lt i hilt]; simp
      · have him : i = m := by omega
        subst him; rw [hfst₁_m]; simp
    -- Step B: add remaining chords from x along [1, s]
    let S_x : Finset ℕ := (Finset.Ioo 0 m).filter fun j ↦
      G.Adj x (c ⟨(p.val + j) % m, Nat.mod_lt _ (by omega)⟩).val
    have hS_x_range : ∀ j ∈ S_x, 0 < j ∧ j < m := fun j hj ↦ by
      simp only [S_x, Finset.mem_filter, Finset.mem_Ioo] at hj; exact hj.1
    have hS_x_nadj : ∀ j ∈ S_x, ¬ G₁.Adj d_x0.fst ((M₁.facePerm ^ (j + 1)) d_x0).fst := by
      intro j hj
      have hjr := hS_x_range j hj
      rw [hd_x0_fst, hfst₁_lt j hjr.2]
      intro hadj
      change c ⟨(p.val + j) % m, Nat.mod_lt _ (by omega)⟩ = d_st.fst at hadj
      have hEq : (⟨(p.val + j) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = p := hc_inj hadj
      have h0 := cycDist_shift p hjr.2
      rw [hEq, cycDist_self] at h0; omega
    have hS_x_inj : ∀ i ∈ S_x, ∀ j ∈ S_x, i ≠ j →
        ((M₁.facePerm ^ (i + 1)) d_x0).fst ≠ ((M₁.facePerm ^ (j + 1)) d_x0).fst := by
      intro i hi j hj hij
      have hir := hS_x_range i hi
      have hjr := hS_x_range j hj
      rw [hfst₁_lt i hir.2, hfst₁_lt j hjr.2]
      intro heq
      have hEq := hc_inj (Option.some.inj heq)
      have hi_d := cycDist_shift p hir.2
      have hj_d := cycDist_shift p hjr.2
      rw [hEq] at hi_d; omega
    have hs_mem_Sx : s ∈ S_x := by
      simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
      exact ⟨⟨hs0, hsm⟩, hqA⟩
    have hSx_ne : S_x.Nonempty := ⟨s, hs_mem_Sx⟩
    have hSx_max : S_x.max' hSx_ne = s := by
      apply le_antisymm
      · apply Finset.max'_le
        intro j hj
        simp only [S_x, Finset.mem_filter, Finset.mem_Ioo] at hj
        let idx : Fin m := ⟨(p.val + j) % m, Nat.mod_lt _ (by omega)⟩
        have hidxA : idx ∈ A := by simp [A, idx, hj.2]
        have hle := hA_le idx hidxA
        have hd : cycDist p idx = j := cycDist_shift p hj.1.2
        omega
      · exact Finset.le_max' S_x s hs_mem_Sx
    obtain ⟨G_x, M_x, d_x, hGx_adj, hdx_fst, hper_x, hinj_x, harc_x⟩ :=
      addChordsAlongArc S_x.card M₁ d_x0 m (by omega) hper₁ hinj₁ hroot_ne₁
        S_x rfl hS_x_range hS_x_nadj hS_x_inj
    simp only [hSx_ne, ↓reduceDIte, hSx_max] at hper_x hinj_x harc_x
    rw [hd_x0_fst] at hdx_fst
    -- Step C: attach y as a leaf at d_x.fst (= none, representing x)
    let M₂ := M_x.addLeaf d_x
    let G₂ := addLeafGraph G_x d_x.fst
    let e₂ := dartEquivAddLeaf G_x d_x.fst
    let d_y0 : G₂.Dart := e₂ (Sum.inr true)
    have hd_y0_fst : d_y0.fst = none := by dsimp only [d_y0, e₂]; rw [dartEquivAddLeaf_true]
    let Ly := m - s + 2
    have havoid₂ : ∀ i : ℕ, 0 < i → i ≤ Ly - 1 → (M_x.facePerm ^ i) d_x ≠ d_x := by
      intro i hi0 hile heq
      have h0 := hinj_x i 0 (by omega) (by omega) (by simpa using heq)
      omega
    have harc₂ : ∀ j : ℕ, j ≤ Ly - 1 →
        (M₂.facePerm ^ (j + 1)) d_y0 = e₂ (Sum.inl ((M_x.facePerm ^ j) d_x)) :=
      fun j hj ↦ M_x.addLeaf_pow_facePerm_arc havoid₂ j hj
    have hstep_m2 : (M₂.facePerm ^ (Ly + 1)) d_y0 = e₂ (Sum.inr false) := by
      rw [show Ly + 1 = ((Ly - 1) + 1) + 1 by omega, pow_succ', Perm.mul_apply,
        harc₂ (Ly - 1) le_rfl]
      have hprev : M_x.facePerm ((M_x.facePerm ^ (Ly - 1)) d_x) = d_x := by
        rw [← Perm.mul_apply, ← pow_succ', show Ly - 1 + 1 = m - s + 2 by omega]
        exact hper_x
      exact M_x.addLeaf_facePerm_prev_eq_false hprev
    have hper₂ : (M₂.facePerm ^ (Ly + 2)) d_y0 = d_y0 := by
      rw [show Ly + 2 = (Ly + 1) + 1 from rfl, pow_succ', Perm.mul_apply, hstep_m2]
      exact M_x.addLeaf_facePerm_false d_x
    have hinj₂ : ∀ i j : ℕ, i < Ly + 2 → j < Ly + 2 →
        (M₂.facePerm ^ i) d_y0 = (M₂.facePerm ^ j) d_y0 → i = j := by
      intro i j hi hj heq
      have hclass : ∀ k : ℕ, k < Ly + 2 →
          (k = 0 ∧ (M₂.facePerm ^ k) d_y0 = e₂ (Sum.inr true)) ∨
          (1 ≤ k ∧ k ≤ Ly ∧
            (M₂.facePerm ^ k) d_y0 = e₂ (Sum.inl ((M_x.facePerm ^ (k - 1)) d_x))) ∨
          (k = Ly + 1 ∧ (M₂.facePerm ^ k) d_y0 = e₂ (Sum.inr false)) := by
        intro k hk
        by_cases hk0 : k = 0
        · left; subst hk0; exact ⟨rfl, rfl⟩
        · by_cases hkm : k ≤ Ly
          · right; left
            refine ⟨by omega, hkm, ?_⟩
            simpa [show k - 1 + 1 = k by omega] using harc₂ (k - 1) (by omega)
          · right; right
            have hkeq : k = Ly + 1 := by omega
            subst hkeq; exact ⟨rfl, hstep_m2⟩
      rcases hclass i hi with ⟨rfl, hi_eq⟩ | ⟨hi1, hi2, hi_eq⟩ | ⟨rfl, hi_eq⟩ <;>
        rcases hclass j hj with ⟨rfl, hj_eq⟩ | ⟨hj1, hj2, hj_eq⟩ | ⟨rfl, hj_eq⟩
      · rfl
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₂.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₂.injective heq); simp at this
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₂.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq
        have h0 := Sum.inl.inj (e₂.injective heq)
        have h1 := hinj_x (i - 1) (j - 1) (by omega) (by omega) h0
        omega
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inl_ne_inr (e₂.injective heq)).elim
      · rw [hi_eq, hj_eq] at heq; have := Sum.inr.inj (e₂.injective heq); simp at this
      · rw [hi_eq, hj_eq] at heq; exact (Sum.inr_ne_inl (e₂.injective heq)).elim
      · rfl
    have hfst₂_mid : ∀ k : ℕ, 1 ≤ k → k ≤ m - s + 1 →
        ((M₂.facePerm ^ (k + 1)) d_y0).fst =
          some (some (c ⟨(p.val + (if k ≤ m - s then s + (k - 1) else 0)) % m,
            Nat.mod_lt _ (by omega)⟩)) := by
      intro k hk1 hk2
      rw [harc₂ k (by omega)]
      dsimp only [e₂]; rw [dartEquivAddLeaf_inl]
      change some (((M_x.facePerm ^ k) d_x).fst) = _
      have hlhs : ((M_x.facePerm ^ k) d_x).fst = ((M₁.facePerm ^ (s + (k - 1) + 1)) d_x0).fst := by
        rw [show k = (k - 1) + 1 by omega]
        exact harc_x (k - 1) (by omega)
      rw [hlhs]
      split_ifs with hkle
      · rw [hfst₁_lt (s + (k - 1)) (by omega)]
      · have hkeq : s + (k - 1) + 1 = m + 1 := by omega
        rw [hkeq, hfst₁_m]
        congr 2; apply congrArg c; apply Fin.ext; simp [Nat.mod_eq_of_lt p.isLt]
    have hroot_ne₂ : ∀ i : ℕ, i ≤ Ly →
        ((M₂.facePerm ^ (i + 1)) d_y0).fst ≠ d_y0.fst := by
      intro i hi
      rw [hd_y0_fst]
      by_cases hilt : i < Ly
      · rw [harc₂ i (by omega)]; dsimp only [e₂]; rw [dartEquivAddLeaf_inl]; simp
      · have hieq : i = Ly := by omega
        subst hieq; rw [hstep_m2]; dsimp only [e₂]; rw [dartEquivAddLeaf_false]; simp
    -- Step D: add chords from y to its neighbors on [s, m) ∪ {0}
    let yIdx : ℕ → Fin m := fun k ↦
      ⟨(p.val + (if k ≤ m - s then s + (k - 1) else 0)) % m, Nat.mod_lt _ (by omega)⟩
    let S_y : Finset ℕ := (Finset.Icc 1 (m - s + 1)).filter fun k ↦ G.Adj y (c (yIdx k)).val
    have hS_y_range : ∀ k ∈ S_y, 0 < k ∧ k < Ly := fun k hk ↦ by
      simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hk; omega
    have hS_y_nadj : ∀ k ∈ S_y, ¬ G₂.Adj d_y0.fst ((M₂.facePerm ^ (k + 1)) d_y0).fst := by
      intro k hk
      simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hk
      rw [hd_y0_fst, hfst₂_mid k hk.1.1 hk.1.2]
      intro hadj
      change some (c (yIdx k)) = d_x.fst at hadj
      rw [hdx_fst] at hadj
      simp at hadj
    have hS_y_inj : ∀ i ∈ S_y, ∀ j ∈ S_y, i ≠ j →
        ((M₂.facePerm ^ (i + 1)) d_y0).fst ≠ ((M₂.facePerm ^ (j + 1)) d_y0).fst := by
      intro i hi j hj hij
      simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hi hj
      rw [hfst₂_mid i hi.1.1 hi.1.2, hfst₂_mid j hj.1.1 hj.1.2]
      intro heq
      have hEq : yIdx i = yIdx j := hc_inj (Option.some.inj (Option.some.inj heq))
      have hd_i := cycDist_shift p
        (k := if i ≤ m - s then s + (i - 1) else 0) (by split_ifs <;> omega)
      have hd_j := cycDist_shift p
        (k := if j ≤ m - s then s + (j - 1) else 0) (by split_ifs <;> omega)
      change cycDist p (yIdx i) = _ at hd_i
      change cycDist p (yIdx j) = _ at hd_j
      rw [hEq] at hd_i
      have heq_if : (if i ≤ m - s then s + (i - 1) else 0) =
          (if j ≤ m - s then s + (j - 1) else 0) := hd_i.symm.trans hd_j
      split_ifs at heq_if <;> omega
    obtain ⟨G_xy, M_xy, _, hGxy_adj, _, _, _, _⟩ :=
      addChordsAlongArc S_y.card M₂ d_y0 Ly (by omega) hper₂ hinj₂ hroot_ne₂
        S_y rfl hS_y_range hS_y_nadj hS_y_inj
    -- Step E: isomorphism G_xy ≃g G
    let g : Option (Option ({x, y}ᶜ : Set V)) → V
      | none => y
      | some none => x
      | some (some w) => w.val
    have hg_bij : Function.Bijective g := by
      constructor
      · intro a b hab
        rcases a with _ | (_ | ⟨a, ha⟩) <;> rcases b with _ | (_ | ⟨b, hb⟩)
        · rfl
        · exact (hxy.ne hab.symm).elim
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
          exact (hb.2 hab.symm).elim
        · exact (hxy.ne hab).elim
        · rfl
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hb
          exact (hb.1 hab.symm).elim
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
          exact (ha.2 hab).elim
        · simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at ha
          exact (ha.1 hab).elim
        · exact congrArg (some ∘ some) (Subtype.ext hab)
      · intro v
        by_cases hvy : v = y
        · exact ⟨none, hvy.symm⟩
        · by_cases hvx : v = x
          · exact ⟨some none, hvx.symm⟩
          · exact ⟨some (some ⟨v, by simp [hvx, hvy]⟩), rfl⟩
    have hGx_char : ∀ u v : Option ({x, y}ᶜ : Set V),
        G_x.Adj u v ↔
          match u, v with
          | none, none => False
          | none, some w => G.Adj x w.val
          | some w, none => G.Adj w.val x
          | some w₁, some w₂ => G.Adj w₁.val w₂.val := by
      intro u v
      rw [hGx_adj u v, hd_x0_fst]
      rcases u with _ | w₁ <;> rcases v with _ | w₂
      · constructor
        · rintro (h | ⟨_, j, hj, heq⟩ | ⟨_, j, hj, heq⟩)
          · exact h
          · rw [hfst₁_lt j (hS_x_range j hj).2] at heq; simp at heq
          · rw [hfst₁_lt j (hS_x_range j hj).2] at heq; simp at heq
        · exact False.elim
      · constructor
        · rintro (h | ⟨_, j, hj, heq⟩ | ⟨hcon, _⟩)
          · change w₂ = d_st.fst at h; rw [h]; exact hpA
          · rw [hfst₁_lt j (hS_x_range j hj).2] at heq
            have hw₂ := Option.some.inj heq
            simp only [S_x, Finset.mem_filter, Finset.mem_Ioo] at hj
            rw [hw₂]; exact hj.2
          · simp at hcon
        · intro hadj
          obtain ⟨i, hi⟩ := hnbr_on_cycle w₂ (Or.inl hadj)
          have hiA : i ∈ A := by
            simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hi]
          by_cases hip : i = p
          · left; subst hip; exact hi.symm
          · right; left
            refine ⟨rfl, cycDist p i, ?_, ?_⟩
            · have hpos : 0 < cycDist p i := by
                by_contra h0; exact hip ((cycDist_eq_zero_iff p i).mp (by omega))
              have hlt : cycDist p i < m := cycDist_lt p i
              have hsh : (⟨(p.val + cycDist p i) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
                Fin.ext (shift_cycDist_val p i)
              simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
              refine ⟨⟨hpos, hlt⟩, ?_⟩
              rw [hsh, hi]; exact hadj
            · have hlt : cycDist p i < m := cycDist_lt p i
              rw [hfst₁_lt (cycDist p i) hlt, ← hi]
              congr 2; exact Fin.ext (shift_cycDist_val p i).symm
      · constructor
        · rintro (h | ⟨hcon, _⟩ | ⟨_, j, hj, heq⟩)
          · change w₁ = d_st.fst at h; rw [h]; exact hpA.symm
          · simp at hcon
          · rw [hfst₁_lt j (hS_x_range j hj).2] at heq
            have hw₁ := Option.some.inj heq
            simp only [S_x, Finset.mem_filter, Finset.mem_Ioo] at hj
            rw [hw₁]; exact hj.2.symm
        · intro hadj
          obtain ⟨i, hi⟩ := hnbr_on_cycle w₁ (Or.inl hadj.symm)
          by_cases hip : i = p
          · left; subst hip; exact hi.symm
          · right; right
            have hpos : 0 < cycDist p i := by
              by_contra h0; exact hip ((cycDist_eq_zero_iff p i).mp (by omega))
            have hlt : cycDist p i < m := cycDist_lt p i
            have hsh : (⟨(p.val + cycDist p i) % m, Nat.mod_lt _ (by omega)⟩ : Fin m) = i :=
              Fin.ext (shift_cycDist_val p i)
            refine ⟨rfl, cycDist p i, ?_, ?_⟩
            · simp only [S_x, Finset.mem_filter, Finset.mem_Ioo]
              refine ⟨⟨hpos, hlt⟩, ?_⟩
              rw [hsh, hi]; exact hadj.symm
            · rw [hfst₁_lt (cycDist p i) hlt, hsh, hi]
      · constructor
        · rintro (h | ⟨hcon, _⟩ | ⟨hcon, _⟩)
          · exact h
          · simp at hcon
          · simp at hcon
        · intro hadj; exact Or.inl hadj
    have hy_adj_iff : ∀ w : ({x, y}ᶜ : Set V),
        (∃ k ∈ S_y, (some (some w) : Option (Option ({x, y}ᶜ : Set V))) =
          ((M₂.facePerm ^ (k + 1)) d_y0).fst) ↔ G.Adj y w.val := by
      intro w
      constructor
      · rintro ⟨k, hk, heq⟩
        have hk' := hk
        simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hk'
        rw [hfst₂_mid k hk'.1.1 hk'.1.2] at heq
        have hw := Option.some.inj (Option.some.inj heq)
        rw [hw]; exact hk'.2
      · intro hadj
        obtain ⟨i, hi⟩ := hnbr_on_cycle w (Or.inr hadj)
        have hiB : i ∈ B := by
          simp only [B, Finset.mem_filter, Finset.mem_univ, true_and]; rwa [hi]
        rcases hB_out i hiB with h0 | hge
        · have hip : i = p := (cycDist_eq_zero_iff p i).mp h0
          refine ⟨m - s + 1, ?_, ?_⟩
          · simp only [S_y, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, le_rfl⟩, ?_⟩
            have hyi : yIdx (m - s + 1) = p := by
              apply Fin.ext; dsimp only [yIdx]
              have hnot : ¬ (m - s + 1 ≤ m - s) := by omega
              simp only [hnot, ↓reduceIte, add_zero, Nat.mod_eq_of_lt p.isLt]
            rw [hyi, ← hip, hi]; exact hadj
          · rw [hfst₂_mid (m - s + 1) (by omega) le_rfl]
            congr 2; rw [← hi, hip]
            apply congrArg c; apply Fin.ext; dsimp only
            have hnot : ¬ (m - s + 1 ≤ m - s) := by omega
            simp only [hnot, ↓reduceIte, add_zero, Nat.mod_eq_of_lt p.isLt]
        · have hlt : cycDist p i < m := cycDist_lt p i
          let k := cycDist p i - s + 1
          have hk_le : k ≤ m - s := by omega
          have hyi : yIdx k = i := by
            apply Fin.ext; dsimp only [yIdx]
            simp only [hk_le, ↓reduceIte, show s + (k - 1) = cycDist p i by omega]
            exact shift_cycDist_val p i
          refine ⟨k, ?_, ?_⟩
          · simp only [S_y, Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨by omega, by omega⟩, ?_⟩
            rw [hyi, hi]; exact hadj
          · rw [hfst₂_mid k (by omega) (by omega)]
            congr 2; rw [← hi]
            exact (congrArg c hyi).symm
    let isoG : G_xy ≃g G :=
      { toEquiv := Equiv.ofBijective g hg_bij
        map_rel_iff' := by
          intro a b
          change G.Adj (g a) (g b) ↔ G_xy.Adj a b
          rw [hGxy_adj a b, hd_y0_fst]
          rcases a with _ | (_ | w₁) <;> rcases b with _ | (_ | w₂)
          · simp only [g]
            constructor
            · exact fun h ↦ (G.loopless.irrefl _ h).elim
            · rintro (h | ⟨_, k, hk, heq⟩ | ⟨_, k, hk, heq⟩)
              · exact (h : False).elim
              · simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hk
                rw [hfst₂_mid k hk.1.1 hk.1.2] at heq; simp at heq
              · simp only [S_y, Finset.mem_filter, Finset.mem_Icc] at hk
                rw [hfst₂_mid k hk.1.1 hk.1.2] at heq; simp at heq
          · simp only [g]
            exact ⟨fun _ ↦ Or.inl hdx_fst.symm, fun _ ↦ hxy.symm⟩
          · simp only [g]
            rw [← hy_adj_iff w₂]
            constructor
            · intro h; exact Or.inr (Or.inl ⟨trivial, h⟩)
            · rintro (h | ⟨_, h⟩ | ⟨hcon, _⟩)
              · change some w₂ = d_x.fst at h; rw [hdx_fst] at h; simp at h
              · exact h
              · simp at hcon
          · simp only [g]
            exact ⟨fun _ ↦ Or.inl hdx_fst.symm, fun _ ↦ hxy⟩
          · simp only [g]
            constructor
            · exact fun h ↦ (G.loopless.irrefl _ h).elim
            · rintro (h | ⟨hcon, _⟩ | ⟨hcon, _⟩)
              · exact ((hGx_char none none).mp h).elim
              · simp at hcon
              · simp at hcon
          · simp only [g]
            constructor
            · intro h; exact Or.inl ((hGx_char none (some w₂)).mpr h)
            · rintro (h | ⟨hcon, _⟩ | ⟨hcon, _⟩)
              · exact (hGx_char none (some w₂)).mp h
              · simp at hcon
              · simp at hcon
          · simp only [g]
            rw [G.adj_comm, ← hy_adj_iff w₁]
            constructor
            · intro h; exact Or.inr (Or.inr ⟨trivial, h⟩)
            · rintro (h | ⟨hcon, _⟩ | ⟨_, h⟩)
              · change some w₁ = d_x.fst at h; rw [hdx_fst] at h; simp at h
              · simp at hcon
              · exact h
          · simp only [g]
            constructor
            · intro h; exact Or.inl ((hGx_char (some w₁) none).mpr h)
            · rintro (h | ⟨hcon, _⟩ | ⟨hcon, _⟩)
              · exact (hGx_char (some w₁) none).mp h
              · simp at hcon
              · simp at hcon
          · simp only [g]
            constructor
            · intro h; exact Or.inl ((hGx_char (some w₁) (some w₂)).mpr h)
            · rintro (h | ⟨hcon, _⟩ | ⟨hcon, _⟩)
              · exact (hGx_char (some w₁) (some w₂)).mp h
              · simp at hcon
              · simp at hcon }
    exact ⟨M_xy.ofIso isoG⟩

/-- Every `3`-vertex-connected simple graph on `4` vertices is complete
(`≃g completeGraph (Fin 4)`). -/
private lemma exists_iso_completeGraph_fin4_of_card_four [Finite V] {G : SimpleGraph V}
    (h3 : G.IsVertexConnected 3) (hcard : Nat.card V = 4) :
    Nonempty (completeGraph (Fin 4) ≃g G) := by
  classical
  let _ := Fintype.ofFinite V
  have hfc : Fintype.card V = 4 := by rwa [← Nat.card_eq_fintype_card]
  have hall_adj : ∀ u v : V, u ≠ v → G.Adj u v := by
    intro u v huv
    let S : Finset V := Finset.univ \ {u, v}
    have hScard : S.card = 2 := by
      have hpair : ({u, v} : Finset V).card = 2 := Finset.card_pair huv
      rw [Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, hfc, hpair]
    obtain ⟨a, b, hab, hSeq⟩ := Finset.card_eq_two.mp hScard
    have hconn := ((isVertexConnected_three_iff_pair G).mp h3).2 a b
    have hmem_iff : ∀ w : V, w ∈ ({a, b}ᶜ : Set V) ↔ w = u ∨ w = v := by
      intro w
      have h1 : w ∈ S ↔ w = a ∨ w = b := by rw [hSeq]; simp
      have h2 : w ∈ S ↔ w ≠ u ∧ w ≠ v := by simp [S]
      simp only [Set.mem_compl_iff, Set.mem_insert_iff, Set.mem_singleton_iff]
      tauto
    have hu_mem : u ∈ ({a, b}ᶜ : Set V) := (hmem_iff u).mpr (Or.inl rfl)
    have hv_mem : v ∈ ({a, b}ᶜ : Set V) := (hmem_iff v).mpr (Or.inr rfl)
    obtain ⟨p⟩ := hconn.preconnected ⟨u, hu_mem⟩ ⟨v, hv_mem⟩
    have hwalk : ∀ {x y : ({a, b}ᶜ : Set V)},
        (G.induce ({a, b}ᶜ : Set V)).Walk x y → x.val = u → y.val = v → G.Adj u v := by
      intro x y q hx hy
      cases q with
      | nil => exact (huv (hx.symm.trans hy)).elim
      | @cons _ z _ hxz _ =>
        rcases (hmem_iff z.val).mp z.property with hzu | hzv
        · exact (hxz.ne (Subtype.ext (hx.trans hzu.symm))).elim
        · rw [← hx, ← hzv]; exact hxz
    exact hwalk p rfl rfl
  let e : Fin 4 ≃ V := (Fintype.equivFinOfCardEq hfc).symm
  exact ⟨{ toEquiv := e
           map_rel_iff' := fun {i j} ↦ by
             change G.Adj (e i) (e j) ↔ i ≠ j
             constructor
             · intro h hij; exact h.ne (congrArg e hij)
             · intro hij; exact hall_adj (e i) (e j) (fun h ↦ hij (e.injective h)) }⟩

/-- **Planar Map Existence for `3`-Connected Wagner-Planar Graphs**: every finite
`3`-vertex-connected Wagner-planar simple graph admits a combinatorial `PlanarMap`. -/
theorem IsWagnerPlanar.exists_planarMap_of_isVertexConnected_three [Finite V] {G : SimpleGraph V}
    (hW : G.IsWagnerPlanar) (h3 : G.IsVertexConnected 3) : Nonempty (PlanarMap G) := by
  suffices h : ∀ (n : ℕ) (W : Type _) [Finite W] (H : SimpleGraph W),
      Nat.card W = n → H.IsWagnerPlanar → H.IsVertexConnected 3 → Nonempty (PlanarMap H) from
    h (Nat.card V) V G rfl hW h3
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ H hcard hWH h3H
    let _ := Fintype.ofFinite W
    have hge4 : 4 ≤ n := by
      have h4 := ((isVertexConnected_three_iff_pair H).mp h3H).1
      rw [← Nat.card_eq_fintype_card, hcard] at h4; exact h4
    by_cases hn4 : n = 4
    · obtain ⟨e4⟩ := exists_iso_completeGraph_fin4_of_card_four h3H (hcard.trans hn4)
      obtain ⟨M4⟩ := exists_planarMap_completeGraph_fin4
      exact ⟨M4.ofIso e4⟩
    · have h5 : 5 ≤ Nat.card W := by omega
      obtain ⟨x, y, hxy, h3'⟩ := exists_contractEdge_isVertexConnected_three h3H h5
      have hcardQ : Nat.card (Quotient (edgeSetoid s(x, y))) + 1 = Nat.card W :=
        hxy.natCard_quotient_edgeSetoid_add_one
      have hW' : (H.contractEdge s(x, y)).IsWagnerPlanar :=
        hWH.of_isMinor hxy.isMinor_contractEdge
      obtain ⟨M'⟩ := ih (Nat.card (Quotient (edgeSetoid s(x, y)))) (by omega)
        (Quotient (edgeSetoid s(x, y))) (H.contractEdge s(x, y)) rfl hW' h3'
      exact exists_planarMap_of_contractEdge hWH h3H hxy h3' M'

end WagnerThreeConnected

end SimpleGraph
