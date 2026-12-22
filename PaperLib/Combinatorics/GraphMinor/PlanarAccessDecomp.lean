module

public import PaperLib.Combinatorics.GraphMinor.PlanarAccessTorso

/-!
# Tutte Torso 3-Connectivity and 2-Connected to 3-Connected Reduction

This module completes the Tutte 2-separation reduction for locally finite quasi-transitive graphs:

1. Every infinite Tutte torso `B` of a locally finite 2-vertex-connected graph `G` has a
   3-vertex-connected torso graph `G.torsoGraph B`.
2. Every vertex `u` belongs to only finitely many Tutte torsos, so every torso graph inherits
   quasi-transitivity from `G`.
3. A locally finite 2-vertex-connected quasi-transitive graph `G` is vertex-accessible whenever
   every 3-vertex-connected torso graph `G.torsoGraph B` is vertex-accessible.

## Main declarations

* `SimpleGraph.IsTorso.finite_or_threeConnected`: every torso is finite or 3-vertex-connected.
* `SimpleGraph.finite_isTorso_mem`: only finitely many torsos contain a given vertex.
* `SimpleGraph.IsTorso.isQuasiTransitive_torsoGraph`: torso graphs inherit quasi-transitivity.
* `SimpleGraph.isVertexAccessible_of_forall_torso_threeConnected`: 2-connected to 3-connected
  reduction for vertex-accessibility.
-/

@[expose] public section

namespace SimpleGraph

universe u

section TorsoDecomp

variable {V : Type u}

/-! ### Path ordering helpers -/

private lemma walk_exists_adj_mem_notMem {G : SimpleGraph V} {A : Set V} {a b : V}
    (p : G.Walk a b) (ha : a ∈ A) (hb : b ∉ A) :
    ∃ u ∈ p.support, ∃ w ∈ p.support, u ∈ A ∧ w ∉ A ∧ G.Adj u w := by
  induction p with
  | nil => exact (hb ha).elim
  | @cons x y z hxy q ih =>
    by_cases hy : y ∈ A
    · obtain ⟨u, hu, w, hw, huA, hwA, hadj⟩ := ih hy hb
      exact ⟨u, List.mem_cons_of_mem x hu, w, List.mem_cons_of_mem x hw, huA, hwA, hadj⟩
    · exact ⟨x, List.mem_cons_self, y, List.mem_cons_of_mem x q.start_mem_support, ha, hy, hxy⟩

private lemma walk_support_append_dropLast {G : SimpleGraph V} {a b c : V}
    (p : G.Walk a b) (q : G.Walk b c) :
    (p.append q).support = p.support.dropLast ++ q.support := by
  induction p with
  | nil => simp
  | cons h p' ih =>
    simp [Walk.support_cons, List.dropLast_cons_of_ne_nil (Walk.support_ne_nil p'), ih]

private lemma walk_idxOf_start {G : SimpleGraph V} [DecidableEq V] {a b : V} (p : G.Walk a b) :
    p.support.idxOf a = 0 := by
  cases p <;> simp

private lemma walk_idxOf_end {G : SimpleGraph V} [DecidableEq V] {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) :
    p.support.idxOf b = p.support.length - 1 := by
  induction p with
  | nil => simp
  | @cons x y d hxy q ih =>
    have hnd := hp.support_nodup
    rw [Walk.support_cons, List.nodup_cons] at hnd
    have hdx : d ≠ x := fun h ↦ hnd.1 (h ▸ q.end_mem_support)
    rw [Walk.support_cons, List.idxOf_cons_ne _ (Ne.symm hdx), ih hp.of_cons, List.length_cons]
    have hpos : 0 < q.support.length := List.length_pos_of_mem q.end_mem_support
    omega

private lemma walk_idxOf_injective {G : SimpleGraph V} [DecidableEq V] {a b u v : V}
    (p : G.Walk a b) (hu : u ∈ p.support) (hv : v ∈ p.support)
    (h : p.support.idxOf u = p.support.idxOf v) : u = v := by
  have hu' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hu)
  have hv' := List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hv)
  rw [← hu', ← hv']
  congr 1

private lemma walk_idxOf_takeUntil_eq {G : SimpleGraph V} [DecidableEq V] {a b c z : V}
    (p : G.Walk a b) (hc : c ∈ p.support) (hz : z ∈ (p.takeUntil c hc).support) :
    p.support.idxOf z = (p.takeUntil c hc).support.idxOf z := by
  have hApp : p.support = (p.takeUntil c hc).support ++ (p.dropUntil c hc).support.tail := by
    conv_lhs => rw [← p.take_spec hc]
    exact Walk.support_append _ _
  rw [hApp, List.idxOf_append_of_mem hz]

private lemma walk_idxOf_le_of_mem_takeUntil {G : SimpleGraph V} [DecidableEq V]
    {a b c z : V} (p : G.Walk a b) (hp : p.IsPath) (hc : c ∈ p.support)
    (hz : z ∈ (p.takeUntil c hc).support) :
    p.support.idxOf z ≤ p.support.idxOf c := by
  rw [walk_idxOf_takeUntil_eq p hc hz,
    walk_idxOf_takeUntil_eq p hc (p.takeUntil c hc).end_mem_support,
    walk_idxOf_end _ (hp.takeUntil hc)]
  have := List.idxOf_lt_length_iff.mpr hz
  omega

private lemma walk_idxOf_dropUntil_shift {G : SimpleGraph V} [DecidableEq V] {a b c z : V}
    (p : G.Walk a b) (hp : p.IsPath) (hc : c ∈ p.support) (hz : z ∈ (p.dropUntil c hc).support) :
    p.support.idxOf z = (p.takeUntil c hc).support.dropLast.length +
      (p.dropUntil c hc).support.idxOf z := by
  have hApp : p.support = (p.takeUntil c hc).support.dropLast ++ (p.dropUntil c hc).support := by
    conv_lhs => rw [← p.take_spec hc]
    exact walk_support_append_dropLast _ _
  have hnd := hp.support_nodup
  rw [hApp, List.nodup_append] at hnd
  rw [hApp, List.idxOf_append_of_notMem (fun h ↦ hnd.2.2 z h z hz rfl)]

private lemma walk_le_idxOf_of_mem_dropUntil {G : SimpleGraph V} [DecidableEq V]
    {a b c z : V} (p : G.Walk a b) (hp : p.IsPath) (hc : c ∈ p.support)
    (hz : z ∈ (p.dropUntil c hc).support) :
    p.support.idxOf c ≤ p.support.idxOf z := by
  rw [walk_idxOf_dropUntil_shift p hp hc (p.dropUntil c hc).start_mem_support,
    walk_idxOf_dropUntil_shift p hp hc hz, walk_idxOf_start]
  omega

private lemma mem_support_map_induce {G : SimpleGraph V} {S : Set V} {a b : S}
    (p : (G.induce S).Walk a b) {z : V}
    (hz : z ∈ (p.map (Embedding.induce (G := G) S).toHom).support) : z ∈ S := by
  induction p with
  | @nil u =>
    simp only [Walk.map_nil, Walk.support_nil, List.mem_singleton] at hz
    exact hz ▸ u.property
  | @cons u v w _ q ih =>
    simp only [Walk.map_cons, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz'
    · exact u.property
    · exact ih hz'

private lemma walk_mem_sepComp_of_avoid {G : SimpleGraph V} {S : Set V} {u a b : V}
    (huS : u ∉ S) (p : G.Walk a b) (ha : a ∈ G.sepComp S u huS) (hp : ∀ z ∈ p.support, z ∉ S) :
    ∀ z ∈ p.support, z ∈ G.sepComp S u huS := by
  induction p with
  | nil => intro z hz; exact (List.mem_singleton.mp hz) ▸ ha
  | @cons x y d hxy q ih =>
    intro z hz
    rw [Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hzq
    · exact ha
    · have hyS : y ∉ S := hp y (List.mem_cons_of_mem x q.start_mem_support)
      exact ih ((sepComp_adj_mem_or_mem ha hxy).resolve_right hyS)
        (fun w hw ↦ hp w (List.mem_cons_of_mem x hw)) z hzq

private lemma walk_path_in_sepComp {G : SimpleGraph V} {x y u : V} (huS : u ∉ ({x, y} : Set V))
    {s : V} (r : G.Walk s y) (hrp : r.IsPath) (hxr : x ∉ r.support)
    (hs : s ∈ G.sepComp ({x, y} : Set V) u huS) :
    ∀ z ∈ r.support, z = y ∨ z ∈ G.sepComp ({x, y} : Set V) u huS := by
  classical
  intro z hz
  by_cases hzy : z = y
  · exact Or.inl hzy
  · right
    let p := r.takeUntil z hz
    have hp_avoid : ∀ w ∈ p.support, w ∉ ({x, y} : Set V) := by
      intro w hw
      have hwr : w ∈ r.support := r.support_takeUntil_subset_support hz hw
      rintro (rfl | rfl)
      · exact hxr hwr
      · have hle := walk_idxOf_le_of_mem_takeUntil r hrp hz hw
        have hy := walk_idxOf_end r hrp
        have hlt := List.idxOf_lt_length_iff.mpr hz
        exact hzy (walk_idxOf_injective r hz r.end_mem_support (by omega))
    exact walk_mem_sepComp_of_avoid huS p hs hp_avoid z p.end_mem_support

private lemma exists_path_through_sepComp {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {x y z : V} (_hxy : x ≠ y) (hS : G.IsTwoSep ({x, y} : Set V))
    (hz : z ∉ ({x, y} : Set V)) :
    ∃ P : G.Walk x y, P.IsPath ∧
      ∀ w ∈ P.support, w = x ∨ w = y ∨ w ∈ G.sepComp ({x, y} : Set V) z hz := by
  classical
  let S : Set V := {x, y}
  let C : Set V := G.sepComp S z hz
  obtain ⟨x', hx'C, hxx'⟩ := sepComp_exists_adj_of_isTwoSep hG hS hz (Set.mem_insert x {y})
  obtain ⟨y', hy'C, hyy'⟩ := sepComp_exists_adj_of_isTwoSep hG hS hz
    (Set.mem_insert_of_mem x (Set.mem_singleton y))
  obtain ⟨q⟩ := (sepComp_connected (G := G) hz).preconnected ⟨x', hx'C⟩ ⟨y', hy'C⟩
  let qG : G.Walk x' y' := q.map (Embedding.induce (G := G) C).toHom
  let w : G.Walk x y := Walk.cons hxx' (qG.concat hyy'.symm)
  refine ⟨w.toPath, w.toPath.property, fun u hu ↦ ?_⟩
  have huw : u ∈ w.support := Walk.support_toPath_subset_support w hu
  simp only [w, Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
    List.not_mem_nil, or_false] at huw
  rcases huw with rfl | (huq | rfl)
  · exact Or.inl rfl
  · exact Or.inr (Or.inr (mem_support_map_induce q huq))
  · exact Or.inr (Or.inl rfl)

private lemma torso_inter_sepComp_finite {G : SimpleGraph V} (hG : G.IsVertexConnected 2)
    {B : Set V} (hB : G.IsTorso B) {x y a b : V} (hxy : x ≠ y)
    (hS : G.IsTwoSep ({x, y} : Set V)) (_haB : a ∈ B) (hbB : b ∈ B)
    (haS : a ∉ ({x, y} : Set V)) (hbS : b ∉ ({x, y} : Set V))
    (hdisj : Disjoint (G.sepComp ({x, y} : Set V) a haS) (G.sepComp ({x, y} : Set V) b hbS))
    (hcover : ({x, y} : Set V)ᶜ ⊆
      G.sepComp ({x, y} : Set V) a haS ∪ G.sepComp ({x, y} : Set V) b hbS)
    {t_b : V} (htb : t_b ∈ G.sepComp ({x, y} : Set V) b hbS)
    {t_a : V} (hta : t_a ∈ G.sepComp ({x, y} : Set V) a haS)
    (hTsep : G.Separates ({t_a, t_b} : Set V) x y) :
    (B ∩ G.sepComp ({x, y} : Set V) a haS).Finite := by
  classical
  let S : Set V := {x, y}
  let Ca : Set V := G.sepComp S a haS
  let Cb : Set V := G.sepComp S b hbS
  obtain ⟨P, hP, hPsub⟩ := exists_path_through_sepComp hG hxy hS haS
  obtain ⟨Pb, hPb, hPbsub⟩ := exists_path_through_sepComp hG hxy hS hbS
  have htb_notP : t_b ∉ P.support := by
    intro hmem
    rcases hPsub t_b hmem with h | h | htbCa
    · exact htb.1 (by simp [h])
    · exact htb.1 (by simp [h])
    · exact Set.disjoint_left.mp hdisj htbCa htb
  let Cut : Set V := {u : V | u ∈ Ca ∧ G.Separates ({u, t_b} : Set V) x y} ∪ S
  have hsep_of_cut : ∀ {c : V}, c ∈ Cut → c ≠ x → c ≠ y → G.Separates ({c, t_b} : Set V) x y := by
    intro c hc hcx hcy
    rcases hc with ⟨_, hsep⟩ | hS'
    · exact hsep
    · rcases hS' with h | h
      · exact (hcx h).elim
      · exact (hcy h).elim
  have hCut_sub_P : ∀ u ∈ Cut, u ∈ P.support := by
    intro u hu
    rcases hu with ⟨_, husep⟩ | huS
    · obtain ⟨w, hwP, hw⟩ := husep.exists_mem_support P
      rcases hw with rfl | hwtb
      · exact hwP
      · exact (htb_notP (hwtb ▸ hwP)).elim
    · rcases huS with rfl | rfl
      · exact P.start_mem_support
      · exact P.end_mem_support
  have hCut_fin : Cut.Finite := P.support.finite_toSet.subset hCut_sub_P
  suffices hsub : B ∩ Ca ⊆ Cut from hCut_fin.subset hsub
  intro v ⟨hvB, hvCa⟩
  by_contra hvCut
  let D : Set V := G.sepComp Cut v hvCut
  have hD_sub_Ca : D ⊆ Ca := by
    have hEq : G.sepComp S v hvCa.1 = Ca := sepComp_eq_of_mem hvCa
    rw [← hEq]
    exact sepComp_subset_of_connected hvCa.1 (sepComp_connected hvCut)
      ((disjoint_compl_left (a := Cut)).mono (sepComp_subset_compl hvCut) Set.subset_union_right)
      (sepComp_mem_self hvCut)
  let ND : Set V := {c : V | c ∈ Cut ∧ ∃ w ∈ D, G.Adj w c}
  have hND_sub_Cut : ND ⊆ Cut := fun _ h ↦ h.1
  have hND_fin : ND.Finite := hCut_fin.subset hND_sub_Cut
  have hND_sep : ∀ z : V, z ∉ D → z ∉ ND → G.Separates ND v z := by
    intro z hzD hzND
    refine ⟨fun h ↦ hvCut h.1, hzND, fun ⟨p⟩ ↦ ?_⟩
    let pG : G.Walk v z := p.map (Embedding.induce (G := G) NDᶜ).toHom
    obtain ⟨u, _, w, hw, huD, hwD, huw⟩ :=
      walk_exists_adj_mem_notMem pG (sepComp_mem_self hvCut) hzD
    exact mem_support_map_induce p hw
      ⟨(sepComp_adj_mem_or_mem huD huw).resolve_left hwD, u, huD, huw⟩
  have htb_notD : t_b ∉ D := fun h ↦ Set.disjoint_left.mp hdisj (hD_sub_Ca h) htb
  have htb_notCut : t_b ∉ Cut := by
    rintro (⟨h1, _⟩ | h2)
    · exact Set.disjoint_left.mp hdisj h1 htb
    · exact htb.1 h2
  have hND_ge2 : 2 ≤ ND.ncard := by
    by_contra hlt
    exact not_separates_of_isVertexConnected hG hND_fin (Nat.lt_of_not_ge hlt)
      (hND_sep t_b htb_notD (fun h ↦ htb_notCut h.1))
  have hND_ne : ND.Nonempty := Set.nonempty_of_ncard_ne_zero (by omega)
  let idx : V → ℕ := fun c ↦ P.support.idxOf c
  let F : Finset V := hND_fin.toFinset
  have hF_ne : F.Nonempty := hND_fin.toFinset_nonempty.mpr hND_ne
  obtain ⟨c_lo, hc_loF, hc_lo_min⟩ := Finset.exists_min_image F idx hF_ne
  obtain ⟨c_hi, hc_hiF, hc_hi_max⟩ := Finset.exists_max_image F idx hF_ne
  have hc_lo : c_lo ∈ ND := (hND_fin.mem_toFinset).mp hc_loF
  have hc_hi : c_hi ∈ ND := (hND_fin.mem_toFinset).mp hc_hiF
  have hc_lo_P : c_lo ∈ P.support := hCut_sub_P c_lo hc_lo.1
  have hc_hi_P : c_hi ∈ P.support := hCut_sub_P c_hi hc_hi.1
  have hlo_ne_hi : c_lo ≠ c_hi := by
    intro hEq
    have hsub1 : ND ⊆ {c_lo} := by
      intro c hc
      have hcF : c ∈ F := (hND_fin.mem_toFinset).mpr hc
      have h1 : idx c_lo ≤ idx c := hc_lo_min c hcF
      have h2 : idx c ≤ idx c_hi := hc_hi_max c hcF
      rw [← hEq] at h2
      exact walk_idxOf_injective P (hCut_sub_P c hc.1) hc_lo_P (le_antisymm h2 h1)
    have hle1 : ND.ncard ≤ 1 := by
      calc ND.ncard ≤ ({c_lo} : Set V).ncard := Set.ncard_le_ncard hsub1 (Set.finite_singleton c_lo)
        _ = 1 := Set.ncard_singleton c_lo
    omega
  have hidx_lt : idx c_lo < idx c_hi :=
    lt_of_le_of_ne (hc_lo_min c_hi hc_hiF) fun hEq ↦
      hlo_ne_hi (walk_idxOf_injective P hc_lo_P hc_hi_P hEq)
  obtain ⟨w_lo, hw_loD, hclo_wlo⟩ := hc_lo.2
  obtain ⟨w_hi, hw_hiD, hchi_whi⟩ := hc_hi.2
  obtain ⟨qD⟩ := (sepComp_connected (G := G) hvCut).preconnected ⟨w_lo, hw_loD⟩ ⟨w_hi, hw_hiD⟩
  let qDG : G.Walk w_lo w_hi := qD.map (Embedding.induce (G := G) D).toHom
  have hqDG_D : ∀ u ∈ qDG.support, u ∈ D := fun _ hu ↦ mem_support_map_induce qD hu
  let P1 : G.Walk x c_lo := P.takeUntil c_lo hc_lo_P
  let P2 : G.Walk c_hi y := P.dropUntil c_hi hc_hi_P
  have hno_mid : ∀ c ∈ Cut, ¬ (idx c_lo < idx c ∧ idx c < idx c_hi) := by
    intro c hc ⟨hlt1, hlt2⟩
    have hc_ne_x : c ≠ x := by
      intro h; have h0 : idx x = 0 := walk_idxOf_start P; rw [h] at hlt1; omega
    have hc_ne_y : c ≠ y := by
      intro h
      have hlen : idx c_hi < P.support.length := List.idxOf_lt_length_iff.mpr hc_hi_P
      have hy : idx y = P.support.length - 1 := walk_idxOf_end P hP
      rw [h] at hlt2; omega
    let Q : G.Walk x y := P1.append (Walk.cons hclo_wlo.symm ((qDG.concat hchi_whi).append P2))
    obtain ⟨u, huQ, hu⟩ := (hsep_of_cut hc hc_ne_x hc_ne_y).exists_mem_support Q
    simp only [Q, Walk.mem_support_append_iff, Walk.support_cons, List.mem_cons,
      Walk.support_concat, List.mem_append, List.not_mem_nil, or_false] at huQ
    rcases hu with huc | hutb
    · rw [huc] at huQ
      rcases huQ with h1 | (h2 | ((h3 | h4) | h5))
      · exact absurd (walk_idxOf_le_of_mem_takeUntil P hP hc_lo_P h1) (not_le_of_gt hlt1)
      · exact hlt1.ne' (congrArg idx h2)
      · exact (hqDG_D c h3).1 hc
      · exact hlt2.ne (congrArg idx h4)
      · exact absurd (walk_le_idxOf_of_mem_dropUntil P hP hc_hi_P h5) (not_le_of_gt hlt2)
    · rw [hutb] at huQ
      rcases huQ with h1 | (h2 | ((h3 | h4) | h5))
      · exact htb_notP (P.support_takeUntil_subset_support hc_lo_P h1)
      · exact htb_notCut (h2 ▸ hc_lo.1)
      · exact htb_notD (hqDG_D t_b h3)
      · exact htb_notCut (h4 ▸ hc_hi.1)
      · exact htb_notP (P.support_dropUntil_subset_support hc_hi_P h5)
  have hND_eq : ND = {c_lo, c_hi} := by
    ext c
    constructor
    · intro hc
      have hcF : c ∈ F := (hND_fin.mem_toFinset).mpr hc
      have h1 : idx c_lo ≤ idx c := hc_lo_min c hcF
      have h2 : idx c ≤ idx c_hi := hc_hi_max c hcF
      by_cases hlo : c = c_lo
      · exact Or.inl hlo
      · by_cases hhi : c = c_hi
        · exact Or.inr hhi
        · exfalso
          exact hno_mid c hc.1
            ⟨lt_of_le_of_ne h1 fun hEq ↦
               hlo (walk_idxOf_injective P (hCut_sub_P c hc.1) hc_lo_P hEq.symm),
             lt_of_le_of_ne h2 fun hEq ↦
               hhi (walk_idxOf_injective P (hCut_sub_P c hc.1) hc_hi_P hEq)⟩
    · rintro (rfl | rfl)
      · exact hc_lo
      · exact hc_hi
  have hP1_disj_D : ∀ u ∈ P1.support, u ∉ D := by
    intro u huP1 huD
    have hux : x ∉ D := fun h ↦ h.1 (Or.inr (Set.mem_insert x {y}))
    have hu_ne_lo : u ≠ c_lo := fun h ↦ huD.1 (h ▸ hc_lo.1)
    have hidx_u : idx u < idx c_lo := lt_of_le_of_ne
      (walk_idxOf_le_of_mem_takeUntil P hP hc_lo_P huP1) fun hEq ↦
        hu_ne_lo (walk_idxOf_injective P (P.support_takeUntil_subset_support hc_lo_P huP1)
          hc_lo_P hEq)
    let P1' := (P1.takeUntil u huP1).reverse
    obtain ⟨w, _, t, htP1', hwD, htD, hwt⟩ := walk_exists_adj_mem_notMem P1' huD hux
    have htND : t ∈ ND := ⟨(sepComp_adj_mem_or_mem hwD hwt).resolve_left htD, w, hwD, hwt⟩
    have ht_in_P1 : t ∈ (P1.takeUntil u huP1).support := by
      simpa [P1', Walk.support_reverse] using htP1'
    have ht_P1 : t ∈ P1.support := P1.support_takeUntil_subset_support huP1 ht_in_P1
    have h1 := walk_idxOf_le_of_mem_takeUntil P1 (hP.takeUntil hc_lo_P) huP1 ht_in_P1
    have ht_le : idx t ≤ idx u := by
      simpa only [idx, walk_idxOf_takeUntil_eq P hc_lo_P ht_P1,
        walk_idxOf_takeUntil_eq P hc_lo_P huP1] using h1
    have hmin := hc_lo_min t ((hND_fin.mem_toFinset).mpr htND)
    omega
  have hP2_disj_D : ∀ u ∈ P2.support, u ∉ D := by
    intro u huP2 huD
    have huy : y ∉ D := fun h ↦ h.1 (Or.inr (Set.mem_insert_of_mem x (Set.mem_singleton y)))
    have hu_ne_hi : u ≠ c_hi := fun h ↦ huD.1 (h ▸ hc_hi.1)
    have hidx_u : idx c_hi < idx u := lt_of_le_of_ne
      (walk_le_idxOf_of_mem_dropUntil P hP hc_hi_P huP2) fun hEq ↦
        hu_ne_hi (walk_idxOf_injective P hc_hi_P
          (P.support_dropUntil_subset_support hc_hi_P huP2) hEq).symm
    let P2' := P2.dropUntil u huP2
    obtain ⟨w, _, t, htP2', hwD, htD, hwt⟩ := walk_exists_adj_mem_notMem P2' huD huy
    have htND : t ∈ ND := ⟨(sepComp_adj_mem_or_mem hwD hwt).resolve_left htD, w, hwD, hwt⟩
    have ht_P2 : t ∈ P2.support := P2.support_dropUntil_subset_support huP2 htP2'
    have h1 := walk_le_idxOf_of_mem_dropUntil P2 (hP.dropUntil hc_hi_P) huP2 htP2'
    have hiu := walk_idxOf_dropUntil_shift P hP hc_hi_P huP2
    have hit := walk_idxOf_dropUntil_shift P hP hc_hi_P ht_P2
    have hmax := hc_hi_max t ((hND_fin.mem_toFinset).mpr htND)
    dsimp only [idx, P2] at h1 hidx_u hmax
    omega
  -- Claim C: ND = {c_lo, c_hi} is a 2-separator separating v from b
  have hb_notD : b ∉ D := fun h ↦ Set.disjoint_left.mp hdisj (hD_sub_Ca h) (sepComp_mem_self hbS)
  have hb_notND : b ∉ ND := by
    intro h
    rcases h.1 with ⟨h1, _⟩ | h2
    · exact Set.disjoint_left.mp hdisj h1 (sepComp_mem_self hbS)
    · exact hbS h2
  have hND_sep_vb : G.Separates ND v b := hND_sep b hb_notD hb_notND
  have hND_twoSep : G.IsTwoSep ND := by
    refine ⟨by rw [hND_eq, Set.ncard_pair hlo_ne_hi], fun hconn ↦ ?_⟩
    exact hND_sep_vb.2.2 (hconn.preconnected ⟨v, hND_sep_vb.1⟩ ⟨b, hND_sep_vb.2.1⟩)
  -- Claim D: ND = {c_lo, c_hi} is a Tutte pair!
  have hND_tutte : G.IsTuttePair ND := by
    refine ⟨hND_twoSep, fun R hR u hu w hw hsepR ↦ ?_⟩
    have huw_ne : u ≠ w := hsepR.ne
    have hRsep_lohi : G.Separates R c_lo c_hi := by
      rw [hND_eq] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact (huw_ne rfl).elim
      · exact hsepR
      · exact hsepR.symm
      · exact (huw_ne rfl).elim
    -- Path inside D from c_lo to c_hi gives r2 ∈ R ∩ D
    let QD : G.Walk c_lo c_hi := Walk.cons hclo_wlo.symm (qDG.concat hchi_whi)
    obtain ⟨r2, hr2Q, hr2R⟩ := hRsep_lohi.exists_mem_support QD
    have hr2D : r2 ∈ D := by
      simp only [QD, Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append,
        List.not_mem_nil, or_false] at hr2Q
      rcases hr2Q with h1 | (h2 | h3)
      · exact (hRsep_lohi.1 (h1 ▸ hr2R)).elim
      · exact hqDG_D r2 h2
      · exact (hRsep_lohi.2.1 (h3 ▸ hr2R)).elim
    -- Path outside D from c_lo to c_hi via P1.reverse ++ Pb ++ P2.reverse gives r1 ∈ R \ D
    let Qout : G.Walk c_lo c_hi := P1.reverse.append (Pb.append P2.reverse)
    obtain ⟨r1, hr1Q, hr1R⟩ := hRsep_lohi.exists_mem_support Qout
    have hr1_notD : r1 ∉ D := by
      simp only [Qout, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hr1Q
      rcases hr1Q with h1 | (h2 | h3)
      · exact hP1_disj_D r1 h1
      · rcases hPbsub r1 h2 with h | h | hr1Cb
        · exact fun hm ↦ hm.1 (Or.inr (h ▸ Set.mem_insert x {y}))
        · exact fun hm ↦ hm.1 (Or.inr (h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y)))
        · exact fun hm ↦ Set.disjoint_left.mp hdisj (hD_sub_Ca hm) hr1Cb
      · exact hP2_disj_D r1 h3
    have hr1_ne_r2 : r1 ≠ r2 := fun h ↦ hr1_notD (h ▸ hr2D)
    have hR_eq : R = {r1, r2} :=
      (Set.eq_of_subset_of_ncard_le (Set.pair_subset hr1R hr2R)
        (by rw [Set.ncard_pair hr1_ne_r2, hR.1]) hR.finite).symm
    -- Since r2 ∈ D ⊆ Ca \ Cut, {r2, t_b} does NOT separate x from y!
    have hr2_Ca : r2 ∈ Ca := hD_sub_Ca hr2D
    have hr2_notCut : r2 ∉ Cut := hr2D.1
    have hnot_sep : ¬ G.Separates ({r2, t_b} : Set V) x y := fun hsep ↦
      hr2_notCut (Or.inl ⟨hr2_Ca, hsep⟩)
    have hx_not : x ∉ ({r2, t_b} : Set V) := by
      rintro (h | h)
      · exact hr2_Ca.1 (h ▸ Set.mem_insert x {y})
      · exact htb.1 (h ▸ Set.mem_insert x {y})
    have hy_not : y ∉ ({r2, t_b} : Set V) := by
      rintro (h | h)
      · exact hr2_Ca.1 (h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y))
      · exact htb.1 (h ▸ Set.mem_insert_of_mem x (Set.mem_singleton y))
    have hreach_xy : (G.induce ({r2, t_b} : Set V)ᶜ).Reachable ⟨x, hx_not⟩ ⟨y, hy_not⟩ := by
      by_contra hnr
      exact hnot_sep ⟨hx_not, hy_not, hnr⟩
    obtain ⟨w0⟩ := hreach_xy
    let w0G : G.Walk x y := w0.map (Embedding.induce (G := G) ({r2, t_b} : Set V)ᶜ).toHom
    let W0 : G.Walk x y := w0G.toPath.val
    have hW0_path : W0.IsPath := w0G.toPath.property
    have hW0_avoid : ∀ z ∈ W0.support, z ≠ r2 ∧ z ≠ t_b := by
      intro z hz
      have hnot := mem_support_map_induce w0 (Walk.support_toPath_subset_support w0G hz)
      exact ⟨fun h ↦ hnot (Or.inl h), fun h ↦ hnot (Or.inr h)⟩
    have hW0_in_Ca : ∀ z ∈ W0.support, z = x ∨ z = y ∨ z ∈ Ca := by
      have hW0_cons : ∃ (u : V) (hxu : G.Adj x u) (q : G.Walk u y), W0 = Walk.cons hxu q := by
        cases hEq : W0 with
        | nil => exact (hxy rfl).elim
        | cons hxu q => exact ⟨_, hxu, q, rfl⟩
      obtain ⟨u, hxu, q, hW0_eq⟩ := hW0_cons
      have hW0p' : (Walk.cons hxu q).IsPath := hW0_eq ▸ hW0_path
      have hnd := hW0p'.support_nodup
      rw [Walk.support_cons, List.nodup_cons] at hnd
      have hx_not_q : x ∉ q.support := hnd.1
      have hq_path : q.IsPath := hW0p'.of_cons
      by_cases huy : u = y
      · intro z hz
        rw [hW0_eq, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact Or.inl rfl
        · subst huy
          cases q with
          | nil => exact Or.inr (Or.inl (List.mem_singleton.mp hzq))
          | cons _ q' =>
            have hnd' := hq_path.support_nodup
            rw [Walk.support_cons, List.nodup_cons] at hnd'
            exact (hnd'.1 q'.end_mem_support).elim
      · have huS : u ∉ S := fun h ↦ h.elim (fun h ↦ hxu.ne h.symm) huy
        have hq_comp := walk_path_in_sepComp huS q hq_path hx_not_q (sepComp_mem_self huS)
        have hu_Ca : u ∈ Ca := by
          rcases hcover huS with huCa | huCb
          · exact huCa
          · exfalso
            have hEqCb : G.sepComp S u huS = Cb := sepComp_eq_of_mem huCb
            obtain ⟨z, hzW, hzT⟩ := hTsep.exists_mem_support W0
            rcases hzT with hta_eq | htb_eq
            · rw [hta_eq, hW0_eq, Walk.support_cons, List.mem_cons] at hzW
              rcases hzW with hta_x | hta_q
              · exact hta.1 (by simp [hta_x])
              · rcases hq_comp t_a hta_q with hta_y | hta_Cb
                · exact hta.1 (by simp [hta_y])
                · rw [hEqCb] at hta_Cb
                  exact Set.disjoint_left.mp hdisj hta hta_Cb
            · exact (hW0_avoid t_b (htb_eq ▸ hzW)).2 rfl
        have hEqCa : G.sepComp S u huS = Ca := sepComp_eq_of_mem hu_Ca
        intro z hz
        rw [hW0_eq, Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hzq
        · exact Or.inl rfl
        · rcases hq_comp z hzq with rfl | hzC
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (hEqCa ▸ hzC))
    have hCut_on_W0 : ∀ c ∈ Cut, c ∈ W0.support := by
      intro c hc
      rcases hc with ⟨_, hcsep⟩ | hcS
      · obtain ⟨z, hzW, hz⟩ := hcsep.exists_mem_support W0
        rcases hz with hzc | hztb
        · exact hzc ▸ hzW
        · exact ((hW0_avoid t_b (hztb ▸ hzW)).2 rfl).elim
      · rcases hcS with rfl | rfl
        · exact W0.start_mem_support
        · exact W0.end_mem_support
    have hclo_W0 : c_lo ∈ W0.support := hCut_on_W0 c_lo hc_lo.1
    have hchi_W0 : c_hi ∈ W0.support := hCut_on_W0 c_hi hc_hi.1
    have hidxW_lt : W0.support.idxOf c_lo < W0.support.idxOf c_hi := by
      by_contra hge
      have hlt : W0.support.idxOf c_hi < W0.support.idxOf c_lo :=
        lt_of_le_of_ne (Nat.le_of_not_lt hge) fun hEq ↦
          hlo_ne_hi (walk_idxOf_injective W0 hchi_W0 hclo_W0 hEq).symm
      have hclo_ne_x : c_lo ≠ x := by
        intro h; have h0 := walk_idxOf_start W0; rw [h] at hlt; omega
      have hclo_ne_y : c_lo ≠ y := by
        intro h
        have h1 : idx c_hi < P.support.length := List.idxOf_lt_length_iff.mpr hc_hi_P
        have h2 : idx y = P.support.length - 1 := walk_idxOf_end P hP
        rw [h] at hidx_lt; omega
      let Wshort : G.Walk x y := (W0.takeUntil c_hi hchi_W0).append P2
      obtain ⟨z, hzW, hz⟩ := (hsep_of_cut hc_lo.1 hclo_ne_x hclo_ne_y).exists_mem_support Wshort
      rw [Walk.mem_support_append_iff] at hzW
      rcases hz with hzlo | hztb
      · rw [hzlo] at hzW
        rcases hzW with h1 | h2
        · have := walk_idxOf_le_of_mem_takeUntil W0 hW0_path hchi_W0 h1; omega
        · have hge' : idx c_hi ≤ idx c_lo := walk_le_idxOf_of_mem_dropUntil P hP hc_hi_P h2; omega
      · rw [hztb] at hzW
        rcases hzW with h1 | h2
        · exact (hW0_avoid t_b (W0.support_takeUntil_subset_support hchi_W0 h1)).2 rfl
        · exact htb_notP (P.support_dropUntil_subset_support hc_hi_P h2)
    have hchi_drop : c_hi ∈ (W0.dropUntil c_lo hclo_W0).support := by
      have h1 :
          c_hi ∈ ((W0.takeUntil c_lo hclo_W0).append (W0.dropUntil c_lo hclo_W0)).support := by
        rw [W0.take_spec hclo_W0]; exact hchi_W0
      rw [Walk.mem_support_append_iff] at h1
      rcases h1 with htake | hdrop
      · have := walk_idxOf_le_of_mem_takeUntil W0 hW0_path hclo_W0 htake; omega
      · exact hdrop
    let Wmid : G.Walk c_lo c_hi := (W0.dropUntil c_lo hclo_W0).takeUntil c_hi hchi_drop
    have hWmid_sub : ∀ z ∈ Wmid.support, z ∈ W0.support ∧
        W0.support.idxOf c_lo ≤ W0.support.idxOf z ∧
        W0.support.idxOf z ≤ W0.support.idxOf c_hi := by
      intro z hz
      have hz_drop := (W0.dropUntil c_lo hclo_W0).support_takeUntil_subset_support hchi_drop hz
      have h1 := walk_idxOf_le_of_mem_takeUntil _ (hW0_path.dropUntil hclo_W0) hchi_drop hz
      have hsz := walk_idxOf_dropUntil_shift W0 hW0_path hclo_W0 hz_drop
      have hsh := walk_idxOf_dropUntil_shift W0 hW0_path hclo_W0 hchi_drop
      exact ⟨W0.support_dropUntil_subset_support hclo_W0 hz_drop,
        walk_le_idxOf_of_mem_dropUntil W0 hW0_path hclo_W0 hz_drop, by omega⟩
    obtain ⟨z, hzM, hzR⟩ := hRsep_lohi.exists_mem_support Wmid
    rw [hR_eq] at hzR
    have ⟨hzW0, hz_ge, hz_le⟩ := hWmid_sub z hzM
    rcases hzR with hzr1 | hzr2
    · rw [hzr1] at hzW0 hz_ge hz_le
      have hr1_ne_lo : r1 ≠ c_lo := fun h ↦ hRsep_lohi.1 (h ▸ hr1R)
      have hr1_ne_hi : r1 ≠ c_hi := fun h ↦ hRsep_lohi.2.1 (h ▸ hr1R)
      have hr1_gt_lo : W0.support.idxOf c_lo < W0.support.idxOf r1 :=
        lt_of_le_of_ne hz_ge fun hEq ↦ hr1_ne_lo (walk_idxOf_injective W0 hclo_W0 hzW0 hEq).symm
      have hr1_lt_hi : W0.support.idxOf r1 < W0.support.idxOf c_hi :=
        lt_of_le_of_ne hz_le fun hEq ↦ hr1_ne_hi (walk_idxOf_injective W0 hzW0 hchi_W0 hEq)
      simp only [Qout, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hr1Q
      rcases hr1Q with hr1_P1 | (hr1_Pb | hr1_P2)
      · have hclo_ne_x : c_lo ≠ x := by
          intro h
          have h0 : P.support.idxOf r1 ≤ P.support.idxOf c_lo :=
            walk_idxOf_le_of_mem_takeUntil P hP hc_lo_P hr1_P1
          have hx0 := walk_idxOf_start P
          have hr1_P := P.support_takeUntil_subset_support hc_lo_P hr1_P1
          rw [h] at h0
          exact hr1_ne_lo (h.symm ▸ walk_idxOf_injective P hr1_P P.start_mem_support (by omega))
        have hclo_ne_y : c_lo ≠ y := by
          intro h
          have h1 : idx c_hi < P.support.length := List.idxOf_lt_length_iff.mpr hc_hi_P
          have h2 : idx y = P.support.length - 1 := walk_idxOf_end P hP
          rw [h] at hidx_lt; omega
        let Wshort : G.Walk x y := (P1.takeUntil r1 hr1_P1).append (W0.dropUntil r1 hzW0)
        obtain ⟨u, huW, hu⟩ := (hsep_of_cut hc_lo.1 hclo_ne_x hclo_ne_y).exists_mem_support Wshort
        rw [Walk.mem_support_append_iff] at huW
        rcases hu with hulo | hutb
        · rw [hulo] at huW
          rcases huW with h1 | h2
          · have hP1_path : P1.IsPath := hP.takeUntil hc_lo_P
            have hc_le := walk_idxOf_le_of_mem_takeUntil P1 hP1_path hr1_P1 h1
            have hc_end := walk_idxOf_end P1 hP1_path
            have hr_lt := List.idxOf_lt_length_iff.mpr hr1_P1
            exact hr1_ne_lo (walk_idxOf_injective P1 hr1_P1 P1.end_mem_support (by omega))
          · have := walk_le_idxOf_of_mem_dropUntil W0 hW0_path hzW0 h2; omega
        · rw [hutb] at huW
          rcases huW with h1 | h2
          · exact htb_notP (P.support_takeUntil_subset_support hc_lo_P
              (P1.support_takeUntil_subset_support hr1_P1 h1))
          · exact (hW0_avoid t_b (W0.support_dropUntil_subset_support hzW0 h2)).2 rfl
      · rcases hPbsub r1 hr1_Pb with hr1x | hr1y | hr1_Cb
        · have h0 := walk_idxOf_start W0; rw [hr1x] at hr1_gt_lo; omega
        · have h1 := List.idxOf_lt_length_iff.mpr hchi_W0
          have h2 := walk_idxOf_end W0 hW0_path
          rw [hr1y] at hr1_lt_hi; omega
        · rcases hW0_in_Ca r1 hzW0 with h | h | hr1_Ca
          · exact hr1_Cb.1 (by simp [h])
          · exact hr1_Cb.1 (by simp [h])
          · exact Set.disjoint_left.mp hdisj hr1_Ca hr1_Cb
      · have hchi_ne_y : c_hi ≠ y := by
          intro h
          have h0 : P.support.idxOf c_hi ≤ P.support.idxOf r1 :=
            walk_le_idxOf_of_mem_dropUntil P hP hc_hi_P hr1_P2
          have hy := walk_idxOf_end P hP
          have hr1_P := P.support_dropUntil_subset_support hc_hi_P hr1_P2
          have hr1_lt := List.idxOf_lt_length_iff.mpr hr1_P
          rw [h] at h0
          exact hr1_ne_hi (h.symm ▸ walk_idxOf_injective P hr1_P P.end_mem_support (by omega))
        have hchi_ne_x : c_hi ≠ x := by
          intro h; have h0 : idx x = 0 := walk_idxOf_start P; rw [h] at hidx_lt; omega
        let Wshort : G.Walk x y := (W0.takeUntil r1 hzW0).append (P2.dropUntil r1 hr1_P2)
        obtain ⟨u, huW, hu⟩ := (hsep_of_cut hc_hi.1 hchi_ne_x hchi_ne_y).exists_mem_support Wshort
        rw [Walk.mem_support_append_iff] at huW
        rcases hu with huhi | hutb
        · rw [huhi] at huW
          rcases huW with h1 | h2
          · have := walk_idxOf_le_of_mem_takeUntil W0 hW0_path hzW0 h1; omega
          · have hP2_path : P2.IsPath := hP.dropUntil hc_hi_P
            have hc_ge := walk_le_idxOf_of_mem_dropUntil P2 hP2_path hr1_P2 h2
            have hc_start := walk_idxOf_start P2
            exact hr1_ne_hi (walk_idxOf_injective P2 hr1_P2 P2.start_mem_support (by omega))
        · rw [hutb] at huW
          rcases huW with h1 | h2
          · exact (hW0_avoid t_b (W0.support_takeUntil_subset_support hzW0 h1)).2 rfl
          · exact htb_notP (P.support_dropUntil_subset_support hc_hi_P
              (P2.support_dropUntil_subset_support hr1_P2 h2))
    · exact (hW0_avoid r2 (hzr2 ▸ hzW0)).1 rfl
  exact hB.1 ND hND_tutte v hvB b hbB hND_sep_vb

/-- Every Tutte torso of a locally finite 2-vertex-connected graph is either finite or has a
3-vertex-connected torso graph. -/
theorem IsTorso.finite_or_threeConnected {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) {B : Set V} (hB : G.IsTorso B) :
    B.Finite ∨ (G.torsoGraph B).IsVertexConnected 3 := by
  classical
  by_cases hfin : B.Finite
  · exact Or.inl hfin
  · right
    rw [isVertexConnected_iff]
    have hinfB_type : Infinite B := Set.infinite_coe_iff.mpr hfin
    have hcard_top : ENat.card B = ⊤ := @ENat.card_eq_top_of_infinite B hinfB_type
    refine ⟨by rw [hcard_top]; exact le_top, fun U hU ↦ ?_⟩
    have hU_fin : U.Finite := Set.encard_lt_top_iff.mp (lt_trans hU (WithTop.coe_lt_top 3))
    have hU_ncard : U.ncard ≤ 2 := by
      have h1 : (U.ncard : ENat) < 3 := by rwa [Set.Finite.cast_ncard_eq hU_fin]
      have h2 : U.ncard < 3 := Nat.cast_lt.mp h1
      omega
    intro a b
    by_contra hnr
    let S : Set V := Subtype.val '' U
    have hS_fin : S.Finite := hU_fin.image Subtype.val
    have hS_ncard : S.ncard = U.ncard := Set.ncard_image_of_injective U Subtype.val_injective
    have haS : a.val.val ∉ S := fun ⟨_, hxU, hxa⟩ ↦ a.property (Subtype.ext hxa ▸ hxU)
    have hbS : b.val.val ∉ S := fun ⟨_, hxU, hxb⟩ ↦ b.property (Subtype.ext hxb ▸ hxU)
    have hnrG : ¬ (G.induce Sᶜ).Reachable ⟨a.val.val, haS⟩ ⟨b.val.val, hbS⟩ := fun hr ↦
      hnr ((torsoGraph_reachable_iff hG hB U a.property b.property).mpr hr)
    have hsepS : G.Separates S a.val.val b.val.val := ⟨haS, hbS, hnrG⟩
    have hS_ge2 : 2 ≤ S.ncard := by
      by_contra hlt
      exact not_separates_of_isVertexConnected hG hS_fin (Nat.lt_of_not_ge hlt) hsepS
    have hS_card2 : S.ncard = 2 := by omega
    have hS_twoSep : G.IsTwoSep S := ⟨hS_card2, fun hconn ↦
      hnrG (hconn.preconnected ⟨a.val.val, haS⟩ ⟨b.val.val, hbS⟩)⟩
    have hnot_tutte : ¬ G.IsTuttePair S := fun htut ↦
      hB.1 S htut a.val.val a.val.property b.val.val b.val.property hsepS
    obtain ⟨x, y, hxy, hS_eq⟩ := Set.ncard_eq_two.mp hS_card2
    have hS_twoSep' : G.IsTwoSep ({x, y} : Set V) := hS_eq ▸ hS_twoSep
    have haS' : a.val.val ∉ ({x, y} : Set V) := hS_eq ▸ haS
    have hbS' : b.val.val ∉ ({x, y} : Set V) := hS_eq ▸ hbS
    have hT_ex : ∃ T : Set V, G.IsTwoSep T ∧ G.Separates T x y := by
      by_contra hno
      push Not at hno
      apply hnot_tutte
      refine ⟨hS_twoSep, fun T hT u hu w hw hsepT ↦ ?_⟩
      rw [hS_eq] at hu hw
      rcases hu with rfl | rfl <;> rcases hw with rfl | rfl
      · exact hsepT.ne rfl
      · exact hno T hT hsepT
      · exact hno T hT hsepT.symm
      · exact hsepT.ne rfl
    obtain ⟨T, hT, hTsep⟩ := hT_ex
    have hcomp_hits_T : ∀ z : V, (hz : z ∉ ({x, y} : Set V)) →
        ∃ t ∈ T, t ∈ G.sepComp ({x, y} : Set V) z hz := by
      intro z hz
      obtain ⟨P, _, hPsub⟩ := exists_path_through_sepComp hG hxy hS_twoSep' hz
      obtain ⟨t, htP, htT⟩ := hTsep.exists_mem_support P
      rcases hPsub t htP with h | h | htC
      · exact (hTsep.1 (h ▸ htT)).elim
      · exact (hTsep.2.1 (h ▸ htT)).elim
      · exact ⟨t, htT, htC⟩
    have hdisj : Disjoint (G.sepComp ({x, y} : Set V) a.val.val haS')
        (G.sepComp ({x, y} : Set V) b.val.val hbS') := by
      refine sepComp_disjoint_of_notMem fun hbCa ↦ hnrG ?_
      have htr : ∀ (T : Set V) (_ : T = {x, y}) (haT : a.val.val ∉ T) (hbT : b.val.val ∉ T),
          (G.induce Tᶜ).Reachable ⟨a.val.val, haT⟩ ⟨b.val.val, hbT⟩ := by
        rintro _ rfl _ _; exact hbCa.2
      exact htr S hS_eq haS hbS
    obtain ⟨t_a, htaT, htaCa⟩ := hcomp_hits_T a.val.val haS'
    obtain ⟨t_b, htbT, htbCb⟩ := hcomp_hits_T b.val.val hbS'
    have hta_ne_tb : t_a ≠ t_b := fun h ↦ Set.disjoint_left.mp hdisj htaCa (h ▸ htbCb)
    have hT_eq : T = {t_a, t_b} :=
      (Set.eq_of_subset_of_ncard_le (Set.pair_subset htaT htbT)
        (by rw [Set.ncard_pair hta_ne_tb, hT.1]) hT.finite).symm
    have hTsep' : G.Separates ({t_a, t_b} : Set V) x y := hT_eq ▸ hTsep
    have hcover : ({x, y} : Set V)ᶜ ⊆
        G.sepComp ({x, y} : Set V) a.val.val haS' ∪ G.sepComp ({x, y} : Set V) b.val.val hbS' := by
      intro z hz
      obtain ⟨t, htT, htCz⟩ := hcomp_hits_T z hz
      rw [hT_eq] at htT
      rcases htT with rfl | h
      · left
        rw [← sepComp_eq_of_mem htaCa, sepComp_eq_of_mem htCz]
        exact sepComp_mem_self hz
      · right
        rw [Set.mem_singleton_iff] at h; subst h
        rw [← sepComp_eq_of_mem htbCb, sepComp_eq_of_mem htCz]
        exact sepComp_mem_self hz
    have hfin_a := torso_inter_sepComp_finite hG hB hxy hS_twoSep' a.val.property b.val.property
        haS' hbS'
      hdisj hcover htbCb htaCa hTsep'
    have hfin_b := torso_inter_sepComp_finite hG hB hxy hS_twoSep' b.val.property a.val.property
        hbS' haS'
      hdisj.symm (by rw [Set.union_comm]; exact hcover) htaCa htbCb (Set.pair_comm t_a t_b ▸ hTsep')
    have hB_fin : B.Finite := by
      refine (((Set.finite_singleton y).insert x).union (hfin_a.union hfin_b)).subset
        fun v hvB ↦ ?_
      by_cases hvS : v ∈ ({x, y} : Set V)
      · exact Or.inl hvS
      · rcases hcover hvS with hva | hvb
        · exact Or.inr (Or.inl ⟨hvB, hva⟩)
        · exact Or.inr (Or.inr ⟨hvB, hvb⟩)
    exact hfin hB_fin

/-! ### Finiteness of torsos containing a vertex and quasi-transitivity of torso graphs -/

/-- In a locally finite 2-vertex-connected graph, every vertex belongs to only finitely many
Tutte torsos. -/
theorem finite_isTorso_mem {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) (u : V) :
    {B : Set V | G.IsTorso B ∧ u ∈ B}.Finite := by
  classical
  let Idx := {S : Set V // G.IsTuttePair S ∧ u ∈ S}
  have _ : Finite Idx := (finite_isTuttePair_mem hG u).to_subtype
  have hcomp_fin : ∀ S : Idx, Finite (G.induce S.valᶜ).ConnectedComponent := by
    intro S
    let pick : (G.induce S.valᶜ).ConnectedComponent → G.neighborFinset u := fun c ↦
      let h := IsTwoSep.exists_adj_in_component hG S.property.1.1 S.property.2 c
      ⟨h.choose.val, (G.mem_neighborFinset u h.choose.val).mpr h.choose_spec.2⟩
    refine Finite.of_injective pick fun c₁ c₂ hEq ↦ ?_
    have h1 := IsTwoSep.exists_adj_in_component hG S.property.1.1 S.property.2 c₁
    have h2 := IsTwoSep.exists_adj_in_component hG S.property.1.1 S.property.2 c₂
    have hval : (pick c₁).val = (pick c₂).val := congrArg Subtype.val hEq
    change h1.choose.val = h2.choose.val at hval
    exact h1.choose_spec.1.symm.trans
      ((congrArg (G.induce S.valᶜ).connectedComponentMk (Subtype.ext hval)).trans h2.choose_spec.1)
  have _ : Finite (∀ S : Idx, (G.induce S.valᶜ).ConnectedComponent) := Pi.finite
  have hex_diff : ∀ (B : {B : Set V // G.IsTorso B ∧ u ∈ B}) (S : Idx),
      ∃ w ∈ B.val, w ∉ S.val := by
    intro B S
    obtain ⟨a, haB, b, hbB, c, hcB, hab, hbc, hac⟩ := B.property.1.exists_three hG
    by_contra hno
    push Not at hno
    have hsub : ({a, b, c} : Set V) ⊆ S.val := by
      rintro z (hz | hz | hz)
      · exact hz ▸ hno a haB
      · exact hz ▸ hno b hbB
      · exact hz ▸ hno c hcB
    have hle := Set.ncard_le_ncard hsub S.property.1.1.finite
    rw [Set.ncard_insert_of_notMem
        (by simp [hab, hac]), Set.ncard_pair hbc, S.property.1.1.1] at hle
    omega
  let φ : {B : Set V // G.IsTorso B ∧ u ∈ B} →
      (∀ S : Idx, (G.induce S.valᶜ).ConnectedComponent) := fun B S ↦
    let h := hex_diff B S
    (G.induce S.valᶜ).connectedComponentMk ⟨h.choose, h.choose_spec.2⟩
  have hφ_eq : ∀ (B : {B : Set V // G.IsTorso B ∧ u ∈ B}) (S : Idx) {w : V}
      (hwB : w ∈ B.val) (hwS : w ∉ S.val),
      φ B S = (G.induce S.valᶜ).connectedComponentMk ⟨w, hwS⟩ := by
    intro B S w hwB hwS
    have h := hex_diff B S
    change (G.induce S.valᶜ).connectedComponentMk ⟨h.choose, h.choose_spec.2⟩ = _
    by_contra hne
    exact B.property.1.1 S.val S.property.1 h.choose h.choose_spec.1 w hwB
      ⟨h.choose_spec.2, hwS, fun hr ↦ hne (ConnectedComponent.sound hr)⟩
  have hinj : Function.Injective φ := by
    intro B₁ B₂ hEq
    apply Subtype.ext
    by_contra hne
    have hnot_unsep : ¬ G.IsUnseparated (B₁.val ∪ B₂.val) := fun hun ↦
      hne (Set.Subset.antisymm (Set.subset_union_left.trans
          (B₂.property.1.2 hun Set.subset_union_right))
        (Set.subset_union_right.trans (B₁.property.1.2 hun Set.subset_union_left)))
    have hnot_unsep' : ∃ S, G.IsTuttePair S ∧ ∃ a ∈ B₁.val ∪ B₂.val,
        ∃ b ∈ B₁.val ∪ B₂.val, G.Separates S a b := by
      by_contra h
      push Not at h
      exact hnot_unsep h
    obtain ⟨S, hS, a, ha, b, hb, hsep⟩ := hnot_unsep'
    have huS : u ∈ S := by
      by_contra huS
      have hreach_of : ∀ {C : Set V}, G.IsUnseparated C → u ∈ C →
          ∀ {z : V}, z ∈ C → (hz : z ∉ S) → (G.induce Sᶜ).Reachable ⟨u, huS⟩ ⟨z, hz⟩ := by
        intro C hC huC z hzC hzS
        by_contra hnr
        exact hC S hS u huC z hzC ⟨huS, hzS, hnr⟩
      have hra := ha.elim (fun h ↦ hreach_of B₁.property.1.1 B₁.property.2 h hsep.1)
        (fun h ↦ hreach_of B₂.property.1.1 B₂.property.2 h hsep.1)
      have hrb := hb.elim (fun h ↦ hreach_of B₁.property.1.1 B₁.property.2 h hsep.2.1)
        (fun h ↦ hreach_of B₂.property.1.1 B₂.property.2 h hsep.2.1)
      exact hsep.2.2 (hra.symm.trans hrb)
    let Si : Idx := ⟨S, hS, huS⟩
    have hEqS : φ B₁ Si = φ B₂ Si := congrFun hEq Si
    rcases ha with ha1 | ha2 <;> rcases hb with hb1 | hb2
    · exact B₁.property.1.1 S hS a ha1 b hb1 hsep
    · rw [hφ_eq B₁ Si ha1 hsep.1, hφ_eq B₂ Si hb2 hsep.2.1] at hEqS
      exact hsep.2.2 (ConnectedComponent.exact hEqS)
    · rw [hφ_eq B₁ Si hb1 hsep.2.1, hφ_eq B₂ Si ha2 hsep.1] at hEqS
      exact hsep.2.2 (ConnectedComponent.exact hEqS).symm
    · exact B₂.property.1.1 S hS a ha2 b hb2 hsep
  have _ : Finite {B : Set V // G.IsTorso B ∧ u ∈ B} := Finite.of_injective φ hinj
  exact Set.toFinite _

/-- Every torso graph of a locally finite 2-vertex-connected quasi-transitive graph is
quasi-transitive. -/
theorem IsTorso.isQuasiTransitive_torsoGraph {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsVertexConnected 2) (hqt : G.IsQuasiTransitive) {B : Set V} (hB : G.IsTorso B) :
    (G.torsoGraph B).IsQuasiTransitive := by
  classical
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let Pair : Type u := Σ q : Q, {C : Set V // G.IsTorso C ∧ q.out ∈ C}
  have _ : ∀ q : Q, Finite {C : Set V // G.IsTorso C ∧ q.out ∈ C} := fun q ↦
    (finite_isTorso_mem hG q.out).to_subtype
  have _ : Finite Pair := Finite.instSigma
  let chooseIso (v : V) : G ≃g G :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v))).choose
  have hchooseIso (v : V) :
      chooseIso v v = (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v).out :=
    (Quotient.exact (Quotient.out_eq (Quotient.mk (MulAction.orbitRel (G ≃g G) V) v))).choose_spec
  let mapPair (v : B) : Pair :=
    ⟨Quotient.mk _ v.val, ⟨chooseIso v.val '' B, (chooseIso v.val).isTorso_iff.mpr hB,
      ⟨v.val, v.property, hchooseIso v.val⟩⟩⟩
  let ι : MulAction.orbitRel.Quotient (G.torsoGraph B ≃g G.torsoGraph B) B → Pair :=
    fun o ↦ mapPair o.out
  refine Finite.of_injective ι ?_
  intro o₁ o₂ hEq
  have hq : Quotient.mk (MulAction.orbitRel (G ≃g G) V) o₁.out.val =
      Quotient.mk (MulAction.orbitRel (G ≃g G) V) o₂.out.val := congrArg Sigma.fst hEq
  have hC : chooseIso o₁.out.val '' B = chooseIso o₂.out.val '' B :=
    congrArg (fun p : Pair ↦ p.2.val) hEq
  let g : G ≃g G := (chooseIso o₂.out.val).trans (chooseIso o₁.out.val).symm
  have hgB : g '' B = B := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hzy⟩ :=
          (hC ▸ ⟨y, hy, rfl⟩ : chooseIso o₂.out.val y ∈ chooseIso o₁.out.val '' B)
      have : g y = z := by
        change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val y) = z
        rw [← hzy, RelIso.symm_apply_apply]
      exact this ▸ hz
    · intro hx
      obtain ⟨y, hy, hyx⟩ :=
        (hC.symm ▸ ⟨x, hx, rfl⟩ : chooseIso o₁.out.val x ∈ chooseIso o₂.out.val '' B)
      refine ⟨y, hy, ?_⟩
      change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val y) = x
      rw [hyx, RelIso.symm_apply_apply]
  have hgv : g o₂.out.val = o₁.out.val := by
    change (chooseIso o₁.out.val).symm (chooseIso o₂.out.val o₂.out.val) = o₁.out.val
    rw [hchooseIso o₂.out.val, ← hq, ← hchooseIso o₁.out.val, RelIso.symm_apply_apply]
  let e : G.torsoGraph B ≃g G.torsoGraph B :=
    { toFun := fun x ↦ ⟨g x.val, by have h := Set.mem_image_of_mem g x.property; rwa [hgB] at h⟩
      invFun := fun y ↦ ⟨g.symm y.val, by
        obtain ⟨z, hz, hzy⟩ : y.val ∈ g '' B := by rw [hgB]; exact y.property
        rw [← hzy, g.symm_apply_apply]; exact hz⟩
      left_inv := fun x ↦ Subtype.ext (g.symm_apply_apply x.val)
      right_inv := fun y ↦ Subtype.ext (g.apply_symm_apply y.val)
      map_rel_iff' := by
        intro a b
        have hpair : ({g a.val, g b.val} : Set V) = g '' ({a.val, b.val} : Set V) := by ext z; simp
        change (⟨g a.val, _⟩ : B) ≠ ⟨g b.val, _⟩ ∧
            (G.Adj (g a.val) (g b.val) ∨ G.IsTuttePair ({g a.val, g b.val} : Set V)) ↔
          a ≠ b ∧ (G.Adj a.val b.val ∨ G.IsTuttePair ({a.val, b.val} : Set V))
        rw [hpair, g.isTuttePair_iff, g.map_rel_iff]
        simp [Subtype.ext_iff, g.injective.eq_iff] }
  have hout : Quotient.mk (MulAction.orbitRel (G.torsoGraph B ≃g G.torsoGraph B) B) o₁.out =
      Quotient.mk (MulAction.orbitRel (G.torsoGraph B ≃g G.torsoGraph B) B) o₂.out :=
    Quotient.sound ⟨e, Subtype.ext hgv⟩
  rw [← Quotient.out_eq o₁, ← Quotient.out_eq o₂]
  exact hout

/-! ### 2-Connected to 3-Connected Reduction for Vertex-Accessibility -/

/-- A 2-vertex-connected locally finite quasi-transitive graph is vertex-accessible whenever every
3-vertex-connected Tutte torso graph is vertex-accessible. -/
theorem isVertexAccessible_of_forall_torso_threeConnected {G : SimpleGraph V}
    [G.LocallyFinite] (hG : G.IsVertexConnected 2) (hqt : G.IsQuasiTransitive)
    (htorso : ∀ B : Set V, G.IsTorso B → (G.torsoGraph B).IsVertexConnected 3 →
      (G.torsoGraph B).IsVertexAccessible) : G.IsVertexAccessible := by
  classical
  have htorso_all : ∀ B : Set V, G.IsTorso B → (G.torsoGraph B).IsVertexAccessible := by
    intro B hB
    rcases hB.finite_or_threeConnected hG with hfin | h3
    · have _ : Finite B := hfin.to_subtype
      have _ : IsEmpty (G.torsoGraph B).GraphEnd := isEmpty_graphEnd_of_finite (G.torsoGraph B)
      exact ⟨0, fun ω₁ _ _ ↦ (IsEmpty.false ω₁).elim⟩
    · exact htorso B hB h3
  have _ : Finite (MulAction.orbitRel.Quotient (G ≃g G) V) := hqt
  let Q := MulAction.orbitRel.Quotient (G ≃g G) V
  let Pair : Type u := Σ q : Q, {C : Set V // G.IsTorso C ∧ q.out ∈ C}
  have _ : ∀ q : Q, Finite {C : Set V // G.IsTorso C ∧ q.out ∈ C} := fun q ↦
    (finite_isTorso_mem hG q.out).to_subtype
  let finP : Fintype Pair := Fintype.ofFinite Pair
  let kOf : Pair → ℕ := fun p ↦ (htorso_all p.2.val p.2.property.1).choose
  let Kmax : ℕ := max 2 (finP.elems.sup kOf)
  have hKmax_torso : ∀ B : Set V, G.IsTorso B →
      ∃ k ≤ Kmax, ∀ {ω₁ ω₂ : (G.torsoGraph B).GraphEnd}, ω₁ ≠ ω₂ →
        ∃ (K : Set B) (hK : K.Finite), K.ncard ≤ k ∧
          ω₁.endComponent hK ≠ ω₂.endComponent hK := by
    intro B hB
    obtain ⟨v₀, hv₀, _, _, _, _, _, _, _⟩ := hB.exists_three hG
    let q : Q := Quotient.mk _ v₀
    obtain ⟨f, hf⟩ := Quotient.exact (Quotient.out_eq q)
    change f v₀ = q.out at hf
    let B₀ : Set V := f '' B
    have hB₀ : G.IsTorso B₀ := (f.isTorso_iff (B := B)).mpr hB
    let p : Pair := ⟨q, ⟨B₀, hB₀, ⟨v₀, hv₀, hf⟩⟩⟩
    have hle : kOf p ≤ Kmax :=
      le_trans (Finset.le_sup (f := kOf) (finP.complete p)) (le_max_right 2 _)
    have hacc₀ := (htorso_all B₀ hB₀).choose_spec
    refine ⟨kOf p, hle, fun {ω₁ ω₂} hne ↦ ?_⟩
    let e : G.torsoGraph B ≃g G.torsoGraph B₀ := f.torsoGraph B
    have hne' : e.paMapE ω₁ ≠ e.paMapE ω₂ := fun h ↦ hne (e.mapEnd_injective h)
    obtain ⟨K₀, hK₀, hcard₀, hsep₀⟩ := hacc₀ hne'
    refine ⟨e.symm '' K₀, hK₀.image e.symm, (Set.ncard_image_le hK₀).trans hcard₀,
      fun heq ↦ hsep₀ ?_⟩
    induction ω₁ using GraphEnd.ind with
    | h r₁ =>
      induction ω₂ using GraphEnd.ind with
      | h r₂ =>
        obtain ⟨N₁, hN₁⟩ := (e.mapRay r₁).eventually_mem_endComponent hK₀
        obtain ⟨N₂, hN₂⟩ := (e.mapRay r₂).eventually_mem_endComponent hK₀
        obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent (hK₀.image e.symm)
        obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent (hK₀.image e.symm)
        let n := max (max N₁ N₂) (max M₁ M₂)
        obtain ⟨ha₁, hc₁⟩ := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
        obtain ⟨ha₂, hc₂⟩ := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
        obtain ⟨hb₁, hd₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
        obtain ⟨hb₂, hd₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
        obtain ⟨w⟩ := ConnectedComponent.exact (hd₁.trans (heq.trans hd₂.symm))
        let φ : (G.torsoGraph B).induce (e.symm '' K₀)ᶜ →g (G.torsoGraph B₀).induce K₀ᶜ :=
          { toFun := fun x ↦ ⟨e x.val, fun hmem ↦ x.property ⟨e x.val, hmem, e.symm_apply_apply
              x.val⟩⟩
            map_rel' := fun hab ↦ e.map_rel_iff.mpr hab }
        have hw : ((G.torsoGraph B₀).induce K₀ᶜ).Reachable
            ⟨(e.mapRay r₁).val n, ha₁⟩ ⟨(e.mapRay r₂).val n, ha₂⟩ := ⟨(w.map φ).copy rfl rfl⟩
        exact hc₁.symm.trans ((ConnectedComponent.sound hw).trans hc₂)
  refine ⟨Kmax, fun {ω₁ ω₂} hne ↦ ?_⟩
  by_cases hsep_tutte : ∃ (S : Set V) (hS : G.IsTuttePair S),
      ω₁.endComponent hS.1.finite ≠ ω₂.endComponent hS.1.finite
  · obtain ⟨S, hS, hneS⟩ := hsep_tutte
    exact ⟨S, hS.1.finite, by rw [hS.1.1]; exact le_max_left 2 _, hneS⟩
  push Not at hsep_tutte
  obtain ⟨r₁, rfl⟩ := Quotient.exists_rep ω₁
  obtain ⟨r₂, rfl⟩ := Quotient.exists_rep ω₂
  have hX_ex : ∃ (X : Set V) (hX : X.Finite),
      r₁.toEnd.endComponent hX ≠ r₂.toEnd.endComponent hX := by
    by_contra hno
    push Not at hno
    exact hne (Ray.toEnd_eq_iff.mpr fun X hX ↦ hno X hX)
  obtain ⟨X, hX, hX_sep⟩ := hX_ex
  let eComp (S : Set V) (hS : G.IsTuttePair S) : Set V :=
    {v : V | ∃ hv : v ∉ S,
      (G.induce Sᶜ).connectedComponentMk ⟨v, hv⟩ = r₁.toEnd.endComponent hS.1.finite}
  have heComp_r1 : ∀ {S : Set V} (hS : G.IsTuttePair S),
      ∃ N, ∀ n ≥ N, r₁.val n ∈ eComp S hS := by
    intro S hS
    obtain ⟨N, hN⟩ := r₁.eventually_mem_endComponent hS.1.finite
    exact ⟨N, fun n hn ↦ ⟨(hN n hn).1, (hN n hn).2⟩⟩
  have heComp_r2 : ∀ {S : Set V} (hS : G.IsTuttePair S),
      ∃ N, ∀ n ≥ N, r₂.val n ∈ eComp S hS := by
    intro S hS
    obtain ⟨N, hN⟩ := r₂.eventually_mem_endComponent hS.1.finite
    exact ⟨N, fun n hn ↦ ⟨(hN n hn).1, (hN n hn).2.trans (hsep_tutte S hS).symm⟩⟩
  have heComp_eq_sepComp : ∀ {S : Set V} (hS : G.IsTuttePair S) {z : V}
      (hz : z ∈ eComp S hS), G.sepComp S z hz.1 = eComp S hS := by
    intro S hS z ⟨hzS, hzc⟩
    ext v
    constructor
    · rintro ⟨hvS, hr⟩; exact ⟨hvS, (ConnectedComponent.sound hr.symm).trans hzc⟩
    · rintro ⟨hvS, hvc⟩; exact ⟨hvS, ConnectedComponent.exact (hzc.trans hvc.symm)⟩
  have heComp_conn : ∀ {S : Set V} (hS : G.IsTuttePair S), (G.induce (eComp S hS)).Connected := by
    intro S hS
    obtain ⟨N, hN⟩ := heComp_r1 hS
    rw [← heComp_eq_sepComp hS (hN N le_rfl)]
    exact sepComp_connected _
  have heComp_adj : ∀ {S : Set V} (hS : G.IsTuttePair S) {s : V}, s ∈ S →
      ∃ z ∈ eComp S hS, G.Adj s z := by
    intro S hS s hs
    obtain ⟨N, hN⟩ := heComp_r1 hS
    rw [← heComp_eq_sepComp hS (hN N le_rfl)]
    exact sepComp_exists_adj_of_isTwoSep hG hS.1 _ hs
  have heComp_hits_X : ∀ {S : Set V} (hS : G.IsTuttePair S), (eComp S hS ∩ X).Nonempty := by
    intro S hS
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    have hdisj : Disjoint (eComp S hS) X := Set.disjoint_iff_inter_eq_empty.mpr hemp
    obtain ⟨N₁, hN₁⟩ := heComp_r1 hS
    obtain ⟨N₂, hN₂⟩ := heComp_r2 hS
    obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hX
    obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hX
    let n := max (max N₁ N₂) (max M₁ M₂)
    have hr1E : r₁.val n ∈ eComp S hS := hN₁ n (le_trans (le_max_left _ _) (le_max_left _ _))
    have hr2E : r₂.val n ∈ eComp S hS := hN₂ n (le_trans (le_max_right _ _) (le_max_left _ _))
    obtain ⟨_, hc₁⟩ := hM₁ n (le_trans (le_max_left _ _) (le_max_right _ _))
    obtain ⟨_, hc₂⟩ := hM₂ n (le_trans (le_max_right _ _) (le_max_right _ _))
    obtain ⟨p⟩ := (heComp_conn hS).preconnected ⟨r₁.val n, hr1E⟩ ⟨r₂.val n, hr2E⟩
    let φ : G.induce (eComp S hS) →g G.induce Xᶜ :=
      { toFun := fun x ↦ ⟨x.val, Set.disjoint_left.mp hdisj x.property⟩
        map_rel' := id }
    have hp : (G.induce Xᶜ).Reachable ⟨r₁.val n, _⟩ ⟨r₂.val n, _⟩ := ⟨(p.map φ).copy rfl rfl⟩
    exact hX_sep (hc₁.symm.trans ((ConnectedComponent.sound hp).trans hc₂))
  have heComp_sub_of_disj : ∀ {S T : Set V} (hS : G.IsTuttePair S) (hT : G.IsTuttePair T),
      S ≠ T → Disjoint (eComp S hS) T →
      eComp S hS ⊂ eComp T hT ∧ S ⊆ eComp T hT ∪ T := by
    intro S T hS hT hne hdisj
    obtain ⟨N₁, hN₁⟩ := heComp_r1 hS
    obtain ⟨N₂, hN₂⟩ := heComp_r1 hT
    let n := max N₁ N₂
    have hnS : r₁.val n ∈ eComp S hS := hN₁ n (le_max_left _ _)
    have hnT : r₁.val n ∈ eComp T hT := hN₂ n (le_max_right _ _)
    have hsub : eComp S hS ⊆ eComp T hT := by
      rw [← heComp_eq_sepComp hT hnT]
      exact sepComp_subset_of_connected hnT.1 (heComp_conn hS) hdisj hnS
    have hS_sub : S ⊆ eComp T hT ∪ T := by
      intro s hs
      by_cases hsT : s ∈ T
      · exact Or.inr hsT
      · obtain ⟨z, hzS, hsz⟩ := heComp_adj hS hs
        have hzT : z ∈ eComp T hT := hsub hzS
        rw [← heComp_eq_sepComp hT hzT]
        exact Or.inl ((sepComp_adj_mem_or_mem (sepComp_mem_self hzT.1) hsz.symm).resolve_right hsT)
    have hstrict : eComp S hS ⊂ eComp T hT := by
      refine Set.ssubset_iff_subset_ne.mpr ⟨hsub, fun hEq ↦ ?_⟩
      have hS_not_sub : ¬ S ⊆ T := fun h ↦ hne
        (Set.eq_of_subset_of_ncard_le h (by rw [hS.1.1, hT.1.1]) hT.1.finite)
      obtain ⟨s, hsS, hsT⟩ := Set.not_subset.mp hS_not_sub
      have hsE : s ∈ eComp T hT := (hS_sub hsS).resolve_right hsT
      exact (hEq ▸ hsE).1 hsS
    exact ⟨hstrict, hS_sub⟩
  have hdichotomy : ∀ {S T : Set V} (hS : G.IsTuttePair S) (hT : G.IsTuttePair T), S ≠ T →
      eComp T hT ⊂ eComp S hS ∨ eComp S hS ⊂ eComp T hT ∨
        (S ⊆ eComp T hT ∪ T ∧ T ⊆ eComp S hS ∪ S) := by
    intro S T hS hT hne
    by_cases h1 : Disjoint (eComp T hT) S
    · exact Or.inl (heComp_sub_of_disj hT hS hne.symm h1).1
    · by_cases h2 : Disjoint (eComp S hS) T
      · exact Or.inr (Or.inl (heComp_sub_of_disj hS hT hne h2).1)
      · right; right
        rw [Set.not_disjoint_iff] at h1 h2
        obtain ⟨s₀, hs₀E, hs₀S⟩ := h1
        obtain ⟨t₀, ht₀E, ht₀T⟩ := h2
        refine ⟨fun s hsS ↦ ?_, fun t htT ↦ ?_⟩
        · by_cases hsT : s ∈ T
          · exact Or.inr hsT
          · left
            rw [← heComp_eq_sepComp hT hs₀E]
            refine ⟨hsT, ?_⟩
            by_contra hnr
            exact hS.isUnseparated T hT s₀ hs₀S s hsS ⟨hs₀E.1, hsT, hnr⟩
        · by_cases htS : t ∈ S
          · exact Or.inr htS
          · left
            rw [← heComp_eq_sepComp hS ht₀E]
            refine ⟨htS, ?_⟩
            by_contra hnr
            exact hT.isUnseparated S hS t₀ ht₀T t htT ⟨ht₀E.1, htS, hnr⟩
  have hbelow_fin : ∀ (T : Set V) (hT : G.IsTuttePair T),
      {S : Set V | ∃ hS : G.IsTuttePair S, eComp S hS ⊆ eComp T hT}.Finite := by
    intro T hT
    obtain ⟨v_out, hv_outT, hv_notE⟩ : ∃ v_out, v_out ∉ T ∧ v_out ∉ eComp T hT := by
      obtain ⟨N, hN⟩ := heComp_r1 hT
      by_contra hno
      push Not at hno
      apply hT.1.2
      refine { preconnected := fun a b ↦ ?_, nonempty := ⟨⟨r₁.val N, (hN N le_rfl).1⟩⟩ }
      exact ConnectedComponent.exact ((hno a.val a.property).2.trans (hno b.val b.property).2.symm)
    have hfin1 : {S : Set V | G.IsTuttePair S ∧ v_out ∈ S}.Finite :=
      finite_isTuttePair_mem hG v_out
    have hfin2 : (⋃ x ∈ X, {S : Set V | S.ncard = 2 ∧ G.Separates S v_out x}).Finite :=
      hX.biUnion fun x _ ↦ finite_twoSep_separating hG v_out x
    refine (hfin1.union hfin2).subset ?_
    rintro S ⟨hS, hsub⟩
    by_cases hvS : v_out ∈ S
    · exact Or.inl ⟨hS, hvS⟩
    · right
      obtain ⟨x, hxE, hxX⟩ := heComp_hits_X hS
      refine Set.mem_biUnion hxX ⟨hS.1.1, hvS, hxE.1, fun hr ↦ ?_⟩
      exact hv_notE (hsub ⟨hvS, (ConnectedComponent.sound hr).trans hxE.2⟩)
  let B : Set V := ⋂ (S : {S : Set V // G.IsTuttePair S}), (eComp S.val S.property ∪ S.val)
  have hmem_B : ∀ {v : V}, v ∈ B ↔ ∀ (S : Set V) (hS : G.IsTuttePair S),
      v ∈ eComp S hS ∪ S := by
    intro v; simp only [B, Set.mem_iInter, Subtype.forall]
  have hB_unsep : G.IsUnseparated B := by
    intro S hS a haB b hbB hsep
    have haE : a ∈ eComp S hS := ((hmem_B.mp haB) S hS).resolve_right hsep.1
    have hbE : b ∈ eComp S hS := ((hmem_B.mp hbB) S hS).resolve_right hsep.2.1
    exact hsep.2.2 (ConnectedComponent.exact (haE.2.trans hbE.2.symm))
  have hB_torso : G.IsTorso B := by
    refine ⟨hB_unsep, fun C hC hBC w hwC ↦ ?_⟩
    by_contra hwB
    rw [hmem_B] at hwB
    push Not at hwB
    obtain ⟨T₀, hT₀, hwT₀⟩ := hwB
    let Below : Set (Set V) := {S : Set V | ∃ hS : G.IsTuttePair S, eComp S hS ⊆ eComp T₀ hT₀}
    let ltB : Set V → Set V → Prop := fun S₁ S₂ ↦
      ∃ (h₁ : G.IsTuttePair S₁) (h₂ : G.IsTuttePair S₂), eComp S₂ h₂ ⊂ eComp S₁ h₁
    obtain ⟨T, ⟨hT, hT_sub⟩, hT_max⟩ := exists_maximal_of_strictOrder (hbelow_fin T₀ hT₀)
      ⟨T₀, hT₀, Set.Subset.rfl⟩ ltB (fun _ _ ⟨_, _, hss⟩ ↦ hss.ne rfl)
      (fun _ _ _ _ _ _ ⟨h₁, _, h12⟩ ⟨_, h₃, h23⟩ ↦ ⟨h₁, h₃, lt_trans h23 h12⟩)
    have hT_min : ∀ (S : Set V) (hS : G.IsTuttePair S), ¬ (eComp S hS ⊂ eComp T hT) :=
      fun S hS hss ↦ hT_max S ⟨hS, hss.subset.trans hT_sub⟩ ⟨hT, hS, hss⟩
    have hwT : w ∉ eComp T hT ∪ T := by
      rintro (hwE | hwT')
      · exact hwT₀ (Or.inl (hT_sub hwE))
      · by_cases hEq : T = T₀
        · exact hwT₀ (Or.inr (hEq ▸ hwT'))
        · obtain ⟨z, hzE, hwz⟩ := heComp_adj hT hwT'
          have hzE₀ : z ∈ eComp T₀ hT₀ := hT_sub hzE
          have hwT₀' : w ∉ T₀ := fun h ↦ hwT₀ (Or.inr h)
          have hwE₀ : w ∈ eComp T₀ hT₀ := by
            rw [← heComp_eq_sepComp hT₀ hzE₀]
            exact (sepComp_adj_mem_or_mem (sepComp_mem_self hzE₀.1) hwz.symm).resolve_right hwT₀'
          exact hwT₀ (Or.inl hwE₀)
    have hB_disj_T : ∀ z ∈ B, z ∉ eComp T hT := by
      intro z hzB hzE
      exact hC T hT w hwC z (hBC hzB) ⟨fun h ↦ hwT (Or.inr h), hzE.1, fun hr ↦
        hwT (Or.inl ⟨fun h ↦ hwT (Or.inr h), (ConnectedComponent.sound hr).trans hzE.2⟩)⟩
    obtain ⟨u, v, huv, hT_eq⟩ := Set.ncard_eq_two.mp hT.1.1
    have huT : u ∈ T := hT_eq.symm ▸ Set.mem_insert u {v}
    let W : Set V := {s : V | s ∈ eComp T hT ∧ G.IsTuttePair ({u, s} : Set V)}
    have hW_fin : W.Finite :=
      ((finite_isTuttePair_mem hG u).biUnion fun S hS ↦ hS.1.1.finite).subset fun s ⟨_, hSus⟩ ↦
        Set.mem_biUnion ⟨hSus, Set.mem_insert u {s}⟩ (Set.mem_insert_of_mem u (Set.mem_singleton s))
    have hS_pair_of_u : ∀ {S : Set V} (hS : G.IsTuttePair S), S ≠ T → S ⊆ eComp T hT ∪ T →
        u ∈ S → ∃ s' ∈ eComp T hT, S = {u, s'} := by
      intro S hS hSne hSsub huS
      obtain ⟨a, b, hab, hS_eq⟩ := Set.ncard_eq_two.mp hS.1.1
      have hu_ab : u = a ∨ u = b := by rw [hS_eq] at huS; exact huS
      obtain ⟨s', hS_us'⟩ : ∃ s', S = {u, s'} := by
        rcases hu_ab with rfl | rfl
        · exact ⟨b, hS_eq⟩
        · exact ⟨a, by rw [hS_eq, Set.pair_comm]⟩
      have hs'T : s' ∉ T := fun hmem ↦ hSne
        (Set.eq_of_subset_of_ncard_le (hS_us'.symm ▸ Set.pair_subset huT hmem)
          (by rw [hS.1.1, hT.1.1]) hT.1.finite)
      have hs'S : s' ∈ S := hS_us'.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton s')
      exact ⟨s', (hSsub hs'S).resolve_right hs'T, hS_us'⟩
    have hex_z : ∃ z ∈ eComp T hT, z ∈ B := by
      by_cases hWne : W.Nonempty
      · let ltW : V → V → Prop := fun s₁ s₂ ↦
          ∃ (h₁ : G.IsTuttePair ({u, s₁} : Set V)) (h₂ : G.IsTuttePair ({u, s₂} : Set V)),
            eComp ({u, s₂} : Set V) h₂ ⊂ eComp ({u, s₁} : Set V) h₁
        obtain ⟨s, hsW, hs_max⟩ := exists_maximal_of_strictOrder hW_fin hWne ltW
          (fun _ _ ⟨_, _, hss⟩ ↦ hss.ne rfl)
          (fun _ _ _ _ _ _ ⟨h₁, _, h12⟩ ⟨_, h₃, h23⟩ ↦ ⟨h₁, h₃, lt_trans h23 h12⟩)
        refine ⟨s, hsW.1, hmem_B.mpr fun S hS ↦ ?_⟩
        by_contra hs_out
        have hS_ne_us : S ≠ {u, s} := fun hEq ↦
          hs_out (Or.inr (hEq.symm ▸ Set.mem_insert_of_mem u (Set.mem_singleton s)))
        have hS_ss_us : eComp S hS ⊂ eComp ({u, s} : Set V) hsW.2 := by
          rcases hdichotomy hS hsW.2 hS_ne_us with h1 | h2 | ⟨_, h3⟩
          · exfalso
            have hsub' := (heComp_sub_of_disj hsW.2 hS hS_ne_us.symm
              (Set.disjoint_left.mpr fun z hz1 hz2 ↦ (h1.subset hz1).1 hz2)).2
            exact hs_out (hsub' (Set.mem_insert_of_mem u (Set.mem_singleton s)))
          · exact h2
          · exact (hs_out (h3 (Set.mem_insert_of_mem u (Set.mem_singleton s)))).elim
        have hS_ne_T : S ≠ T := fun hEq ↦ hs_out (Or.inl (hEq.symm ▸ hsW.1))
        have hST_both : S ⊆ eComp T hT ∪ T ∧ T ⊆ eComp S hS ∪ S := by
          rcases hdichotomy hS hT hS_ne_T with h1 | h2 | h3
          · exact (hs_out (Or.inl (h1.subset hsW.1))).elim
          · exact (hT_min S hS h2).elim
          · exact h3
        have huS : u ∈ S := (hST_both.2 huT).resolve_left fun h ↦
          (hS_ss_us.subset h).1 (Set.mem_insert u {s})
        obtain ⟨s', hs'E, hS_us'⟩ := hS_pair_of_u hS hS_ne_T hST_both.1 huS
        subst hS_us'
        exact hs_max s' ⟨hs'E, hS⟩ ⟨hsW.2, hS, hS_ss_us⟩
      · rw [Set.not_nonempty_iff_eq_empty] at hWne
        obtain ⟨z, hzE, huz⟩ := heComp_adj hT huT
        refine ⟨z, hzE, hmem_B.mpr fun S hS ↦ ?_⟩
        by_contra hz_out
        have hS_ne_T : S ≠ T := fun hEq ↦ hz_out (Or.inl (hEq.symm ▸ hzE))
        have hST_both : S ⊆ eComp T hT ∪ T ∧ T ⊆ eComp S hS ∪ S := by
          rcases hdichotomy hS hT hS_ne_T with h1 | h2 | h3
          · exact (hz_out (Or.inl (h1.subset hzE))).elim
          · exact (hT_min S hS h2).elim
          · exact h3
        have huS : u ∈ S := by
          by_contra huS
          have huE : u ∈ eComp S hS := (hST_both.2 huT).resolve_right huS
          have hzE' : z ∈ eComp S hS := by
            rw [← heComp_eq_sepComp hS huE]
            exact (sepComp_adj_mem_or_mem (sepComp_mem_self huE.1) huz).resolve_right
              (fun h ↦ hz_out (Or.inr h))
          exact hz_out (Or.inl hzE')
        obtain ⟨s', hs'E, hS_us'⟩ := hS_pair_of_u hS hS_ne_T hST_both.1 huS
        have : s' ∈ W := ⟨hs'E, hS_us' ▸ hS⟩
        rw [hWne] at this
        exact this
    obtain ⟨z, hzE, hzB⟩ := hex_z
    exact hB_disj_T z hzB hzE
  have hvisits : ∀ (r : G.Ray),
      (∀ (S : Set V) (hS : G.IsTuttePair S), ∃ N, ∀ n ≥ N, r.val n ∈ eComp S hS) →
      ∀ N, ∃ n ≥ N, r.val n ∈ B := by
    intro r hrE
    by_contra hnot
    push Not at hnot
    obtain ⟨N, hN⟩ := hnot
    have hN_notB : r.val N ∉ B := hN N le_rfl
    have hall_K : ∀ n ≥ N, r.val n ∈ G.sepComp B (r.val N) hN_notB := by
      intro n hn
      obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hn
      induction d with
      | zero => exact sepComp_mem_self hN_notB
      | succ d ih =>
        exact (sepComp_adj_mem_or_mem (ih (Nat.le_add_right N d)) (r.adj (N + d))).resolve_right
          (hN (N + d + 1) (by omega))
    obtain ⟨S, hS, hSB, hNS, hcompEq⟩ := hB_torso.exists_tuttePair_of_notMem hG hN_notB
    obtain ⟨M, hM⟩ := hrE S hS
    let m := max N M
    have hmK : r.val m ∈ G.sepComp S (r.val N) hNS := hcompEq ▸ hall_K m (le_max_left _ _)
    have hmE : r.val m ∈ eComp S hS := hM m (le_max_right _ _)
    have hEq_E : eComp S hS = G.sepComp B (r.val N) hN_notB := by
      rw [← heComp_eq_sepComp hS hmE, sepComp_eq_of_mem hmK, ← hcompEq]
    have hB_sub_S : B ⊆ S := fun z hzB ↦
      (hmem_B.mp hzB S hS).resolve_left fun hzE ↦ (hEq_E ▸ hzE).1 hzB
    obtain ⟨a, haB, b, hbB, c, hcB, hab, hbc, hac⟩ := hB_torso.exists_three hG
    have hle : ({a, b, c} : Set V).ncard ≤ S.ncard := Set.ncard_le_ncard
      (by
        rintro z (hz | hz | hz)
        · exact hz ▸ hB_sub_S haB
        · exact hz ▸ hB_sub_S hbB
        · exact hz ▸ hB_sub_S hcB)
      hS.1.finite
    rw [Set.ncard_insert_of_notMem (by simp [hab, hac]), Set.ncard_pair hbc, hS.1.1] at hle
    omega
  let restrictRay (r : G.Ray) (hinf : ∀ N, ∃ n ≥ N, r.val n ∈ B) :
      Σ (idx : ℕ → ℕ), { rB : (G.torsoGraph B).Ray //
        StrictMono idx ∧ ∀ k, (rB.val k).val = r.val (idx k) } := by
    let idx : ℕ → ℕ := Nat.rec (Nat.find (hinf 0)) (fun _ prev ↦ Nat.find (hinf (prev + 1)))
    have hidx_mem : ∀ k, r.val (idx k) ∈ B := by
      intro k; cases k with
      | zero => exact (Nat.find_spec (hinf 0)).2
      | succ k => exact (Nat.find_spec (hinf (idx k + 1))).2
    have hidx_step : ∀ k, idx k < idx (k + 1) := by
      intro k
      have hge : idx k + 1 ≤ idx (k + 1) := (Nat.find_spec (hinf (idx k + 1))).1
      omega
    have hidx_mono : StrictMono idx := strictMono_nat_of_lt_succ hidx_step
    have hidx_gap : ∀ k m, idx k < m → m < idx (k + 1) → r.val m ∉ B := fun k m h1 h2 hmB ↦
      Nat.find_min (hinf (idx k + 1)) h2 ⟨by omega, hmB⟩
    let rB : (G.torsoGraph B).Ray :=
      ⟨fun k ↦ ⟨r.val (idx k), hidx_mem k⟩,
        fun a b hEq ↦ hidx_mono.injective (r.injective (congrArg Subtype.val hEq)),
        fun k ↦ by
          have hne : (⟨r.val (idx k), hidx_mem k⟩ : B) ≠ ⟨r.val (idx (k + 1)), hidx_mem (k + 1)⟩ :=
            fun hEq ↦ (hidx_step k).ne (r.injective (congrArg Subtype.val hEq))
          refine ⟨hne, ?_⟩
          by_cases h1 : idx (k + 1) = idx k + 1
          · left; dsimp only; rw [h1]; exact r.adj (idx k)
          · right
            have hlt : idx k + 1 < idx (k + 1) := by have := hidx_step k; omega
            have hwB : r.val (idx k + 1) ∉ B := hidx_gap k (idx k + 1) (by omega) hlt
            have hgap_K : ∀ m, idx k + 1 ≤ m → m < idx (k + 1) →
                r.val m ∈ G.sepComp B (r.val (idx k + 1)) hwB := by
              intro m hm1 hm2
              obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hm1
              induction d with
              | zero => exact sepComp_mem_self hwB
              | succ d ih =>
                exact (sepComp_adj_mem_or_mem (ih (by omega) (by omega))
                  (r.adj (idx k + 1 + d))).resolve_right
                  (hidx_gap k (idx k + 1 + d + 1) (by omega) hm2)
            obtain ⟨S, hS, hSB, hwS, hcompEq⟩ := hB_torso.exists_tuttePair_of_notMem hG hwB
            have haS : r.val (idx k) ∈ S := by
              rcases sepComp_adj_mem_or_mem (sepComp_mem_self hwS) (r.adj (idx k)).symm with hK | h
              · exact absurd (hidx_mem k) (hcompEq.symm ▸ hK).1
              · exact h
            have hbS : r.val (idx (k + 1)) ∈ S := by
              have hlast : r.val (idx (k + 1) - 1) ∈ G.sepComp S (r.val (idx k + 1)) hwS :=
                hcompEq ▸ hgap_K (idx (k + 1) - 1) (by omega) (by omega)
              have hadj : G.Adj (r.val (idx (k + 1) - 1)) (r.val (idx (k + 1))) := by
                have hEq : idx (k + 1) - 1 + 1 = idx (k + 1) := by omega
                have := r.adj (idx (k + 1) - 1)
                rwa [hEq] at this
              rcases sepComp_adj_mem_or_mem hlast hadj with hK | h
              · exact absurd (hidx_mem (k + 1)) (hcompEq.symm ▸ hK).1
              · exact h
            have hneV : r.val (idx k) ≠ r.val (idx (k + 1)) := fun h ↦ hne (Subtype.ext h)
            have hSeq : ({r.val (idx k), r.val (idx (k + 1))} : Set V) = S :=
              Set.eq_of_subset_of_ncard_le (Set.pair_subset haS hbS)
                (by rw [Set.ncard_pair hneV, hS.1.1]) hS.1.finite
            exact hSeq.symm ▸ hS⟩
    exact ⟨idx, rB, hidx_mono, fun _ ↦ rfl⟩
  obtain ⟨idx₁, r₁B, hmono₁, hr₁B⟩ := restrictRay r₁ (hvisits r₁ fun S hS ↦ heComp_r1 hS)
  obtain ⟨idx₂, r₂B, hmono₂, hr₂B⟩ := restrictRay r₂ (hvisits r₂ fun S hS ↦ heComp_r2 hS)
  have hneB : r₁B.toEnd ≠ r₂B.toEnd := by
    let Y_of (x : V) : Set V :=
      if hx : x ∈ B then {x}
      else (hB_torso.exists_tuttePair_of_notMem hG hx).choose
    have hY_of_sub : ∀ x, Y_of x ⊆ B := fun x ↦ by
      by_cases hx : x ∈ B
      · simp [Y_of, hx]
      · simp only [Y_of, hx, ↓reduceDIte]
        exact (hB_torso.exists_tuttePair_of_notMem hG hx).choose_spec.2.1
    have hY_of_fin : ∀ x, (Y_of x).Finite := fun x ↦ by
      by_cases hx : x ∈ B
      · simp [Y_of, hx]
      · simp only [Y_of, hx, ↓reduceDIte]
        exact (hB_torso.exists_tuttePair_of_notMem hG hx).choose_spec.1.1.finite
    let Yv : Set V := ⋃ x ∈ X, Y_of x
    have hYv_fin : Yv.Finite := hX.biUnion fun x _ ↦ hY_of_fin x
    let Y : Set B := Subtype.val ⁻¹' Yv
    have hY_fin : Y.Finite := hYv_fin.preimage Subtype.val_injective.injOn
    have hvalY : Subtype.val '' Y = Yv := by
      ext v
      constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hv
        obtain ⟨x, _, hvx⟩ := Set.mem_iUnion₂.mp hv
        exact ⟨⟨v, hY_of_sub x hvx⟩, hv, rfl⟩
    intro heqB
    have heqY := (Ray.toEnd_eq_iff.mp heqB) hY_fin
    obtain ⟨A₁, hA₁⟩ := r₁B.eventually_mem_endComponent hY_fin
    obtain ⟨A₂, hA₂⟩ := r₂B.eventually_mem_endComponent hY_fin
    obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent hX
    obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent hX
    let k := max (max A₁ A₂) (max M₁ M₂)
    obtain ⟨ha₁, hc₁⟩ := hA₁ k (le_trans (le_max_left _ _) (le_max_left _ _))
    obtain ⟨ha₂, hc₂⟩ := hA₂ k (le_trans (le_max_right _ _) (le_max_left _ _))
    have hk1 : M₁ ≤ idx₁ k :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hmono₁.id_le k)
    have hk2 : M₂ ≤ idx₂ k :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hmono₂.id_le k)
    obtain ⟨hb₁, hd₁⟩ := hM₁ (idx₁ k) hk1
    obtain ⟨hb₂, hd₂⟩ := hM₂ (idx₂ k) hk2
    have hreachB : ((G.torsoGraph B).induce Yᶜ).Reachable ⟨r₁B.val k, ha₁⟩ ⟨r₂B.val k, ha₂⟩ :=
      ConnectedComponent.exact (hc₁.trans (heqY.trans hc₂.symm))
    obtain ⟨p⟩ := (torsoGraph_reachable_iff hG hB_torso Y ha₁ ha₂).mp hreachB
    let pG : G.Walk (r₁B.val k).val (r₂B.val k).val :=
      p.map (Embedding.induce (G := G) (Subtype.val '' Y)ᶜ).toHom
    have hpG_avoid_Y : ∀ z ∈ pG.support, z ∉ Yv := fun z hz ↦ by
      have ht := mem_support_map_induce p hz
      rwa [hvalY] at ht
    have hpG_avoid_X : ∀ z ∈ pG.support, z ∉ X := by
      intro x hxP hxX
      by_cases hxB : x ∈ B
      · exact hpG_avoid_Y x hxP (Set.mem_biUnion hxX (by simp [Y_of, hxB]))
      · let h := hB_torso.exists_tuttePair_of_notMem hG hxB
        let Sx : Set V := h.choose
        have hcompEq : G.sepComp B x hxB = G.sepComp Sx x h.choose_spec.2.2.1 :=
          h.choose_spec.2.2.2
        let pTo : G.Walk x (r₁B.val k).val := (pG.takeUntil x hxP).reverse
        obtain ⟨u, _, w, hw, huK, hwK, huw⟩ := walk_exists_adj_mem_notMem pTo
          (sepComp_mem_self hxB) (fun hm ↦ hm.1 (r₁B.val k).property)
        have hwB : w ∈ B := (sepComp_adj_mem_or_mem huK huw).resolve_left hwK
        have hwSx : w ∈ Sx := by
          have huK' : u ∈ G.sepComp Sx x h.choose_spec.2.2.1 := hcompEq ▸ huK
          rcases sepComp_adj_mem_or_mem huK' huw with h1 | h2
          · exact absurd hwB (hcompEq.symm ▸ h1).1
          · exact h2
        have hwP : w ∈ pG.support := pG.support_takeUntil_subset_support hxP
          (by simpa [pTo, Walk.support_reverse] using hw)
        have hwYv : w ∈ Yv :=
          Set.mem_biUnion hxX (by simp only [Y_of, hxB, ↓reduceDIte]; exact hwSx)
        exact hpG_avoid_Y w hwP hwYv
    have hreachX : (G.induce Xᶜ).Reachable ⟨r₁.val (idx₁ k), hb₁⟩ ⟨r₂.val (idx₂ k), hb₂⟩ :=
      ⟨((pG.induce Xᶜ hpG_avoid_X).copy (Subtype.ext (hr₁B k)) (Subtype.ext (hr₂B k)))⟩
    exact hX_sep (hd₁.symm.trans ((ConnectedComponent.sound hreachX).trans hd₂))
  -- Separate r₁B and r₂B in G.torsoGraph B by a finite F ⊆ B of size ≤ Kmax
  obtain ⟨k, hk, haccB⟩ := hKmax_torso B hB_torso
  obtain ⟨F, hF, hFcard, hFsep⟩ := haccB hneB
  refine ⟨Subtype.val '' F, hF.image Subtype.val,
    ((Set.ncard_image_le hF).trans hFcard).trans hk, fun heqG ↦ hFsep ?_⟩
  obtain ⟨A₁, hA₁⟩ := r₁B.eventually_mem_endComponent hF
  obtain ⟨A₂, hA₂⟩ := r₂B.eventually_mem_endComponent hF
  obtain ⟨M₁, hM₁⟩ := r₁.eventually_mem_endComponent (hF.image Subtype.val)
  obtain ⟨M₂, hM₂⟩ := r₂.eventually_mem_endComponent (hF.image Subtype.val)
  let m := max (max A₁ A₂) (max M₁ M₂)
  obtain ⟨ha₁, hc₁⟩ := hA₁ m (le_trans (le_max_left _ _) (le_max_left _ _))
  obtain ⟨ha₂, hc₂⟩ := hA₂ m (le_trans (le_max_right _ _) (le_max_left _ _))
  have hm1 : M₁ ≤ idx₁ m :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (hmono₁.id_le m)
  have hm2 : M₂ ≤ idx₂ m :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (hmono₂.id_le m)
  obtain ⟨hb₁, hd₁⟩ := hM₁ (idx₁ m) hm1
  obtain ⟨hb₂, hd₂⟩ := hM₂ (idx₂ m) hm2
  have hreachG : (G.induce (Subtype.val '' F)ᶜ).Reachable
      ⟨(r₁B.val m).val, fun ⟨_, hxF, hEq⟩ ↦ ha₁ (Subtype.ext hEq ▸ hxF)⟩
      ⟨(r₂B.val m).val, fun ⟨_, hxF, hEq⟩ ↦ ha₂ (Subtype.ext hEq ▸ hxF)⟩ := by
    have hraw := ConnectedComponent.exact (hd₁.trans (heqG.trans hd₂.symm))
    have h1 : (⟨(r₁B.val m).val, fun ⟨_, hxF, hEq⟩ ↦ ha₁ (Subtype.ext hEq ▸ hxF)⟩ :
        ((Subtype.val '' F)ᶜ : Set V)) = ⟨r₁.val (idx₁ m), hb₁⟩ := Subtype.ext (hr₁B m)
    have h2 : (⟨(r₂B.val m).val, fun ⟨_, hxF, hEq⟩ ↦ ha₂ (Subtype.ext hEq ▸ hxF)⟩ :
        ((Subtype.val '' F)ᶜ : Set V)) = ⟨r₂.val (idx₂ m), hb₂⟩ := Subtype.ext (hr₂B m)
    rw [h1, h2]
    exact hraw
  have hreachB := (torsoGraph_reachable_iff hG hB_torso F ha₁ ha₂).mpr hreachG
  exact hc₁.symm.trans ((ConnectedComponent.sound hreachB).trans hc₂)

end TorsoDecomp

end SimpleGraph
