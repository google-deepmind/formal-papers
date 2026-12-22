module

public import PaperLib.Combinatorics.Ramsey.TriangleQuadrupleSmall

/-!
# Lorimer–Mullins Ramsey Formula for Disjoint Triangles versus Disjoint Quadruples

This module establishes the full Lorimer–Mullins (1977) two-color Ramsey theorem for vertex-disjoint
triangles $m K_3$ versus vertex-disjoint $4$-cliques $n K_4$:
$$R(m K_3, n K_4) = \max\{3n + 3m + 1,\, 4n + 2m + 1\} \quad \text{for } m \ge 1,\; n \ge 2,$$
together with its branch-folded successor specialization at $n = k + 1$ ($k \ge 1$), building on
`PaperLib.Combinatorics.Ramsey.CliqueUnion` and
`PaperLib.Combinatorics.Ramsey.TriangleQuadrupleSmall`.

## Main declarations

- **Explicit lower-bound constructions (`1 ≤ m`, `1 ≤ n`)**:
  - `SimpleGraph.three_mul_add_three_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion`:
    lower bound $3n + 3m + 1 \le R(m K_3, n K_4)$ via $K_{3m - 1} \sqcup K_{3n - 1, 2}$.
  - `SimpleGraph.four_mul_add_two_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion`:
    lower bound $4n + 2m + 1 \le R(m K_3, n K_4)$ via
    $(K_{2m - 1} \sqcup \overline{K}_2) \vee \overline{K}_{4n - 1}$.
  - `SimpleGraph.max_le_edgeRamseyNumber₂_cliqueUnion_three_four`:
    combined lower bound $\max(3n + 3m + 1, 4n + 2m + 1) \le R(m K_3, n K_4)$.
- **Structural lemmas and upper bounds**:
  - `SimpleGraph.exists_isNClique_five_all_triangles_subset_of_not_cliqueUnion`:
    any $2 K_3$-free graph without a $2$-vertex triangle transversal admits a $5$-clique $K_5$
    containing all triangles of $G$.
  - `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_two_four_two_le`:
    upper bound $R(2 K_3, 2 K_4) \le 13$.
  - `SimpleGraph.exists_intersecting_triangle_compl_quadruple`:
    any graph containing both a triangle and a complement $4$-clique admits a pair $(T', Q')$
    with $|T' \cup Q'| \le 6$.
  - `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_four_diag_le`,
    `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_four_le`:
    diagonal upper bound $R(n K_3, n K_4) \le 6n + 1$ ($n \ge 2$) and general upper bound
    $R(m K_3, n K_4) \le \max(3n + 3m + 1, 4n + 2m + 1)$ ($m \ge 1, n \ge 2$).
- **Main Lorimer–Mullins theorems and `[Nontrivial]` witness**:
  - `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four`,
    `SimpleGraph.edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ`,
    `SimpleGraph.exists_nontrivial_triangleQuadruple_witness`.

## References

* Krit Kanopthamakun, Panupong Vichitkunakorn, *Ramsey numbers of connected 4-clique matchings*,
  arXiv:2306.08412 (2023) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Explicit Lower-Bound Constructions (`1 ≤ m`, `1 ≤ n`) -/

section LowerBounds

private lemma card_fin_le_of_pairwise_disjoint_subset {V : Type*} [DecidableEq V]
    {m k : ℕ} {A : Finset V} {S : Fin m → Finset V}
    (hdisj : Pairwise (fun i j ↦ Disjoint (S i) (S j)))
    (hcard : ∀ i, k ≤ (S i ∩ A).card) :
    m * k ≤ A.card := by
  have hbi : (Finset.univ.biUnion (fun i ↦ S i ∩ A)).card = ∑ i : Fin m, (S i ∩ A).card :=
    Finset.card_biUnion fun _ _ _ _ hij ↦
      (hdisj hij).mono Finset.inter_subset_left Finset.inter_subset_left
  have hsub : Finset.univ.biUnion (fun i ↦ S i ∩ A) ⊆ A :=
    Finset.biUnion_subset.mpr fun _ _ ↦ Finset.inter_subset_right
  calc m * k = ∑ _i : Fin m, k := by simp
    _ ≤ ∑ i : Fin m, (S i ∩ A).card := Finset.sum_le_sum fun i _ ↦ hcard i
    _ = (Finset.univ.biUnion (fun i ↦ S i ∩ A)).card := hbi.symm
    _ ≤ A.card := Finset.card_le_card hsub

/-- First Lorimer–Mullins lower bound (`3n + 3m + 1 ≤ R(m K_3, n K_4)` for `1 ≤ m`, `1 ≤ n`),
witnessed by $K_{3m - 1} \sqcup K_{3n - 1, 2}$. -/
theorem three_mul_add_three_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    3 * n + 3 * m + 1 ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) := by
  classical
  let G : SimpleGraph (Fin (3 * m - 1) ⊕ (Fin (3 * n - 1) ⊕ Fin 2)) :=
    (⊤ : SimpleGraph (Fin (3 * m - 1))) ⊕g completeBipartiteGraph (Fin (3 * n - 1)) (Fin 2)
  have hno_G : ¬ cliqueUnion (fun _ : Fin m ↦ 3) ⊑ G := by
    intro h
    obtain ⟨S, hcl, hdisj⟩ := cliqueUnion_const_isContained_iff.mp h
    let A : Finset (Fin (3 * m - 1) ⊕ (Fin (3 * n - 1) ⊕ Fin 2)) :=
      Finset.univ.map ⟨Sum.inl, Sum.inl_injective⟩
    have hsub_A : ∀ i : Fin m, S i ⊆ A := fun i v hv ↦ by
      rcases v with a | b
      · exact Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩
      · exfalso
        have hS_inr : ∀ w ∈ S i, ∃ b' : Fin (3 * n - 1) ⊕ Fin 2, w = Sum.inr b' := fun w hw ↦ by
          by_cases hvw : Sum.inr b = w
          · exact ⟨b, hvw.symm⟩
          · have hadj := (hcl i).isClique hv hw hvw
            cases w with | inl _ => simp [G] at hadj | inr b' => exact ⟨b', rfl⟩
        let fcol : S i → Fin 2 := fun w ↦
          match (hS_inr w.val w.property).choose with | Sum.inl _ => 0 | Sum.inr _ => 1
        have hlt2 : Fintype.card (Fin 2) < Fintype.card (S i) := by simp [(hcl i).card_eq]
        obtain ⟨u, v', huv, hcol⟩ := Fintype.exists_ne_map_eq_of_card_lt fcol hlt2
        have hadj : G.Adj u.val v'.val :=
            (hcl i).isClique u.property v'.property (fun heq ↦ huv (Subtype.ext heq))
        rw [(hS_inr u.val u.property).choose_spec, (hS_inr v'.val v'.property).choose_spec] at hadj
        cases hu' : (hS_inr u.val u.property).choose <;> cases hv' :
            (hS_inr v'.val v'.property).choose <;>
          simp [fcol, hu', hv'] at hcol <;> simp [G, hu', hv'] at hadj
    have hle := card_fin_le_of_pairwise_disjoint_subset hdisj (A := A) fun i ↦ by
      rw [Finset.inter_eq_left.mpr (hsub_A i), (hcl i).card_eq]
    have hA : A.card = 3 * m - 1 := by simp [A]
    omega
  have hno_Gc : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
    intro h
    obtain ⟨S, hcl, hdisj⟩ := cliqueUnion_const_isContained_iff.mp h
    let B : Finset (Fin (3 * m - 1) ⊕ (Fin (3 * n - 1) ⊕ Fin 2)) :=
      Finset.univ.map ⟨fun b ↦ Sum.inr (Sum.inl b), fun _ _ h ↦ by simpa using h⟩
    have hcard_B : ∀ i : Fin n, 3 ≤ (S i ∩ B).card := fun i ↦ by
      have hno_inr_inr : ∀ c : Fin 2, Sum.inr (Sum.inr c) ∉ S i := fun c hc ↦ by
        have hsub : S i ⊆ {Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)} ∪
            (S i).filter (fun v ↦ v.isLeft = true) := fun v hv ↦ by
          rcases v with a | (b | d)
          · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hv, rfl⟩)
          · exfalso; have hadj := (hcl i).isClique hc hv (by simp); simp [G] at hadj
          · fin_cases d <;> simp
        have hleft_le : ((S i).filter (fun v ↦ v.isLeft = true)).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
          rcases Finset.mem_filter.mp hx with ⟨hxs, hxL⟩
          rcases Finset.mem_filter.mp hy with ⟨hys, hyL⟩
          cases x with
          | inr _ => simp at hxL
          | inl a => cases y with
            | inr _ => simp at hyL
            | inl b => by_contra hne; have hadj := (hcl i).isClique hxs hys hne; simp [G] at hadj
        have hc1 := Finset.card_le_card hsub
        have hpair_le : ({Sum.inr (Sum.inr 0), Sum.inr (Sum.inr 1)} :
            Finset (Fin (3 * m - 1) ⊕ (Fin (3 * n - 1) ⊕ Fin 2))).card ≤ 2 := Finset.card_le_two
        have hc2 := (Finset.card_union_le _ _).trans (Nat.add_le_add hpair_le hleft_le)
        have hSc : (S i).card = 4 := (hcl i).card_eq
        omega
      have hleft_le : (S i \ B).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        rcases Finset.mem_sdiff.mp hx with ⟨hxs, hxB⟩
        rcases Finset.mem_sdiff.mp hy with ⟨hys, hyB⟩
        cases x with
        | inr b => cases b with
          | inl b' => exact absurd (Finset.mem_map.mpr ⟨b', Finset.mem_univ b', rfl⟩) hxB
          | inr c => exact absurd hxs (hno_inr_inr c)
        | inl a => cases y with
          | inr b => cases b with
            | inl b' => exact absurd (Finset.mem_map.mpr ⟨b', Finset.mem_univ b', rfl⟩) hyB
            | inr c => exact absurd hys (hno_inr_inr c)
          | inl b => by_contra hne; have hadj := (hcl i).isClique hxs hys hne; simp [G] at hadj
      have hpart := Finset.card_sdiff_add_card_inter (S i) B
      have hSc : (S i).card = 4 := (hcl i).card_eq
      omega
    have hle := card_fin_le_of_pairwise_disjoint_subset hdisj hcard_B
    have hB : B.card = 3 * n - 1 := by simp [B]
    omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid hno_G hno_Gc
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hlt
  omega

/-- Second Lorimer–Mullins lower bound (`4n + 2m + 1 ≤ R(m K_3, n K_4)` for `1 ≤ m`, `1 ≤ n`),
witnessed by $(K_{2m - 1} \sqcup \overline{K}_2) \vee \overline{K}_{4n - 1}$. -/
theorem four_mul_add_two_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    4 * n + 2 * m + 1 ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) := by
  classical
  let G : SimpleGraph ((Fin (2 * m - 1) ⊕ Fin 2) ⊕ Fin (4 * n - 1)) :=
    ((⊤ : SimpleGraph (Fin (2 * m - 1))) ⊕g (⊥ : SimpleGraph (Fin 2))).join
      (⊥ : SimpleGraph (Fin (4 * n - 1)))
  have hno_G : ¬ cliqueUnion (fun _ : Fin m ↦ 3) ⊑ G := by
    intro h
    obtain ⟨S, hcl, hdisj⟩ := cliqueUnion_const_isContained_iff.mp h
    let A : Finset ((Fin (2 * m - 1) ⊕ Fin 2) ⊕ Fin (4 * n - 1)) :=
      Finset.univ.map ⟨fun a ↦ Sum.inl (Sum.inl a), fun _ _ h ↦ by simpa using h⟩
    have hcard_A : ∀ i : Fin m, 2 ≤ (S i ∩ A).card := fun i ↦ by
      have hno_c : ∀ c : Fin 2, Sum.inl (Sum.inr c) ∉ S i := fun c hc ↦ by
        have hsub : (S i).erase (Sum.inl (Sum.inr c)) ⊆
            Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩ := fun w hw ↦ by
          rcases Finset.mem_erase.mp hw with ⟨hne, hws⟩
          have hadj := (hcl i).isClique hc hws hne.symm
          cases w with
          | inr b => exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
          | inl x => cases x <;> simp [G] at hadj
        have hcard_er : ((S i).erase (Sum.inl (Sum.inr c))).card = 2 := by
          rw [Finset.card_erase_of_mem hc, (hcl i).card_eq]
        obtain ⟨u, v, huv, her⟩ := Finset.card_eq_two.mp hcard_er
        have hu_mem : u ∈ (S i).erase (Sum.inl (Sum.inr c)) := her ▸ Finset.mem_insert_self _ _
        have hv_mem : v ∈ (S i).erase (Sum.inl (Sum.inr c)) :=
          her ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
        have hadj_uv := (hcl i).isClique (Finset.mem_of_mem_erase hu_mem)
          (Finset.mem_of_mem_erase hv_mem) huv
        obtain ⟨u', -, rfl⟩ := Finset.mem_map.mp (hsub hu_mem)
        obtain ⟨v', -, rfl⟩ := Finset.mem_map.mp (hsub hv_mem)
        simp [G] at hadj_uv
      have hsdiff_le : (S i \ A).card ≤ 1 := by
        refine Finset.card_le_one.mpr fun x hx y hy ↦ ?_
        rcases Finset.mem_sdiff.mp hx with ⟨hxs, hxA⟩
        rcases Finset.mem_sdiff.mp hy with ⟨hys, hyA⟩
        cases x with
        | inl ax => cases ax with
          | inl a => exact absurd (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩) hxA
          | inr c => exact absurd hxs (hno_c c)
        | inr bx => cases y with
          | inl ay => cases ay with
            | inl a => exact absurd (Finset.mem_map.mpr ⟨a, Finset.mem_univ a, rfl⟩) hyA
            | inr c => exact absurd hys (hno_c c)
          | inr by' => by_contra hne; have hadj := (hcl i).isClique hxs hys hne; simp [G] at hadj
      have hpart := Finset.card_sdiff_add_card_inter (S i) A
      have hSc : (S i).card = 3 := (hcl i).card_eq
      omega
    have hle := card_fin_le_of_pairwise_disjoint_subset hdisj hcard_A
    have hA : A.card = 2 * m - 1 := by simp [A]
    omega
  have hno_Gc : ¬ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
    intro h
    obtain ⟨S, hcl, hdisj⟩ := cliqueUnion_const_isContained_iff.mp h
    let B : Finset ((Fin (2 * m - 1) ⊕ Fin 2) ⊕ Fin (4 * n - 1)) :=
      Finset.univ.map ⟨Sum.inr, Sum.inr_injective⟩
    have hsub_B : ∀ i : Fin n, S i ⊆ B := fun i v hv ↦ by
      rcases v with x | b
      · exfalso
        have hS_inl : ∀ w ∈ S i, ∃ y : Fin (2 * m - 1) ⊕ Fin 2, w = Sum.inl y := fun w hw ↦ by
          by_cases hvw : Sum.inl x = w
          · exact ⟨x, hvw.symm⟩
          · have hadj := (hcl i).isClique hv hw hvw
            cases w with | inl y => exact ⟨y, rfl⟩ | inr _ => simp [G] at hadj
        have hsub_all : S i ⊆ {Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)} ∪
            (S i).filter (fun w ↦ ∃ a, w = Sum.inl (Sum.inl a)) := fun w hw ↦ by
          obtain ⟨y, rfl⟩ := hS_inl w hw
          cases y with
          | inl a => exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hw, ⟨a, rfl⟩⟩)
          | inr c => fin_cases c <;> simp
        have hleft_le : ((S i).filter (fun w ↦ ∃ a, w = Sum.inl (Sum.inl a))).card ≤ 1 := by
          refine Finset.card_le_one.mpr fun u hu w hw ↦ ?_
          rcases Finset.mem_filter.mp hu with ⟨huS, a, rfl⟩
          rcases Finset.mem_filter.mp hw with ⟨hwS, b, rfl⟩
          by_contra hne; have hadj := (hcl i).isClique huS hwS hne; simp [G] at hadj
        have hc1 := Finset.card_le_card hsub_all
        have hpair_le : ({Sum.inl (Sum.inr 0), Sum.inl (Sum.inr 1)} :
            Finset ((Fin (2 * m - 1) ⊕ Fin 2) ⊕ Fin (4 * n - 1))).card ≤ 2 := Finset.card_le_two
        have hc2 := (Finset.card_union_le _ _).trans (Nat.add_le_add hpair_le hleft_le)
        have hSc : (S i).card = 4 := (hcl i).card_eq
        omega
      · exact Finset.mem_map.mpr ⟨b, Finset.mem_univ b, rfl⟩
    have hle := card_fin_le_of_pairwise_disjoint_subset hdisj (A := B) fun i ↦ by
      rw [Finset.inter_eq_left.mpr (hsub_B i), (hcl i).card_eq]
    have hB : B.card = 4 * n - 1 := by simp [B]
    omega
  have hlt := lt_edgeRamseyNumber₂_of_avoid hno_G hno_Gc
  rw [Nat.card_sum, Nat.card_sum, Nat.card_fin, Nat.card_fin, Nat.card_fin] at hlt
  omega

/-- Combined Lorimer–Mullins lower bound: for `1 ≤ m` and `1 ≤ n`,
`max (3 * n + 3 * m + 1) (4 * n + 2 * m + 1) ≤ R(m K_3, n K_4)`. -/
theorem max_le_edgeRamseyNumber₂_cliqueUnion_three_four {m n : ℕ}
    (hm : 1 ≤ m) (hn : 1 ≤ n) :
    max (3 * n + 3 * m + 1) (4 * n + 2 * m + 1) ≤
      edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) :=
  max_le (three_mul_add_three_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion hm hn)
    (four_mul_add_two_mul_add_one_le_edgeRamseyNumber₂_cliqueUnion hm hn)

end LowerBounds

/-! ### 2. Structural Upper Bounds (`K_5` Lemma, `R(2 K_3, 2 K_4) ≤ 13`, and Bounds) -/

section UpperBounds

/-- **Lorimer–Mullins $K_5$ transversal lemma**: if a graph `G` avoids `2 K_3` and admits no
`2`-vertex transversal meeting all triangles of `G`, then `G` contains a `5`-clique `S` containing
every triangle of `G`. -/
theorem exists_isNClique_five_all_triangles_subset_of_not_cliqueUnion {V : Type*}
    {G : SimpleGraph V} (hno : ¬ cliqueUnion (fun _ : Fin 2 ↦ 3) ⊑ G)
    (htrans : ∀ D : Finset V, D.card ≤ 2 → ∃ T : Finset V, G.IsNClique 3 T ∧ Disjoint T D) :
    ∃ S : Finset V, S.card = 5 ∧ G.IsClique (S : Set V) ∧
      ∀ T : Finset V, G.IsNClique 3 T → T ⊆ S := by
  classical
  have hinter : ∀ T₁ T₂ : Finset V, G.IsNClique 3 T₁ → G.IsNClique 3 T₂ →
      (T₁ ∩ T₂).Nonempty := fun T₁ T₂ h₁ h₂ ↦ by
    by_contra! h
    exact hno (cliqueUnion_const_two_of_disjoint_isNClique h₁ h₂
      (Finset.disjoint_iff_inter_eq_empty.mpr h))
  have hadj_of_mem : ∀ {T : Finset V} {u v : V}, G.IsNClique 3 T → u ∈ T → v ∈ T → u ≠ v →
      G.Adj u v := fun hT hu hv huv ↦ hT.isClique hu hv huv
  have hQ_exists : ∃ Q : Finset V, G.IsNClique 4 Q := by
    obtain ⟨T₀, hT₀, _⟩ := htrans ∅ (by simp)
    obtain ⟨a, b, c, hab, hac, hbc, hT₀_eq⟩ := G.is3Clique_iff.mp hT₀
    have ha0 : a ∈ T₀ := hT₀_eq ▸ by simp
    have hb0 : b ∈ T₀ := hT₀_eq ▸ by simp
    have hc0 : c ∈ T₀ := hT₀_eq ▸ by simp
    obtain ⟨T₁, hT₁, hdisj₁⟩ := htrans {a, b} Finset.card_le_two
    have hc1 : c ∈ T₁ := by
      obtain ⟨z, hz⟩ := hinter T₀ T₁ hT₀ hT₁
      rcases Finset.mem_inter.mp hz with ⟨hz0, hz1⟩
      rw [hT₀_eq] at hz0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with rfl | rfl | rfl
      · exact absurd (Finset.mem_insert_self z {b}) (Finset.disjoint_left.mp hdisj₁ hz1)
      · exact absurd (Finset.mem_insert_of_mem (Finset.mem_singleton_self z))
          (Finset.disjoint_left.mp hdisj₁ hz1)
      · exact hz1
    have hT₁_er : (T₁.erase c).card = 2 := by rw [Finset.card_erase_of_mem hc1, hT₁.card_eq]
    obtain ⟨d, e, hde, hT₁_eq⟩ := Finset.card_eq_two.mp hT₁_er
    have hd1 : d ∈ T₁ := Finset.mem_of_mem_erase (hT₁_eq ▸ Finset.mem_insert_self _ _)
    have he1 : e ∈ T₁ :=
      Finset.mem_of_mem_erase (hT₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    have hT₁_mem : ∀ z ∈ T₁, z = c ∨ z = d ∨ z = e := fun z hz ↦ by
      by_cases hzc : z = c
      · exact Or.inl hzc
      · have : z ∈ ({d, e} : Finset V) := hT₁_eq ▸ Finset.mem_erase.mpr ⟨hzc, hz⟩
        exact Or.inr (by simpa using Finset.mem_insert.mp this)
    have hda : d ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj₁ hd1 (h ▸ by simp)
    have hdb : d ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj₁ hd1 (h ▸ by simp)
    have hdc : d ≠ c := Finset.ne_of_mem_erase (hT₁_eq ▸ Finset.mem_insert_self _ _)
    have hea : e ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj₁ he1 (h ▸ by simp)
    have heb : e ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj₁ he1 (h ▸ by simp)
    have hec : e ≠ c :=
      Finset.ne_of_mem_erase (hT₁_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
    obtain ⟨T₂, hT₂, hdisj₂⟩ := htrans {a, c} Finset.card_le_two
    have hb2 : b ∈ T₂ := by
      obtain ⟨z, hz⟩ := hinter T₀ T₂ hT₀ hT₂
      rcases Finset.mem_inter.mp hz with ⟨hz0, hz2⟩
      rw [hT₀_eq] at hz0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with rfl | rfl | rfl
      · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₂ hz2)
      · exact hz2
      · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₂ hz2)
    have hde2 : d ∈ T₂ ∨ e ∈ T₂ := by
      obtain ⟨z, hz⟩ := hinter T₁ T₂ hT₁ hT₂
      rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
      rcases hT₁_mem z hz1 with rfl | rfl | rfl
      · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₂ hz2)
      · exact Or.inl hz2
      · exact Or.inr hz2
    obtain ⟨d', e', hd'e', hd'1, he'1, hd'a, hd'b, hd'c, he'a, he'b, he'c, hd'2, hT₁_mem'⟩ :
        ∃ d' e' : V, d' ≠ e' ∧ d' ∈ T₁ ∧ e' ∈ T₁ ∧ d' ≠ a ∧ d' ≠ b ∧ d' ≠ c ∧
          e' ≠ a ∧ e' ≠ b ∧ e' ≠ c ∧ d' ∈ T₂ ∧ (∀ z ∈ T₁, z = c ∨ z = d' ∨ z = e') := by
      rcases hde2 with hd2 | he2
      · exact ⟨d, e, hde, hd1, he1, hda, hdb, hdc, hea, heb, hec, hd2, hT₁_mem⟩
      · exact ⟨e, d, hde.symm, he1, hd1, hea, heb, hec, hda, hdb, hdc, he2,
          fun z hz ↦ by rcases hT₁_mem z hz with h | h | h <;> tauto⟩
    have hT₂_er : ((T₂.erase b).erase d').card = 1 := by
      have hd'_er : d' ∈ T₂.erase b := Finset.mem_erase.mpr ⟨hd'b, hd'2⟩
      rw [Finset.card_erase_of_mem hd'_er, Finset.card_erase_of_mem hb2, hT₂.card_eq]
    obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp hT₂_er
    have hx_mem : x ∈ (T₂.erase b).erase d' := hx_eq ▸ Finset.mem_singleton_self _
    have hx2 : x ∈ T₂ := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hx_mem)
    have hxd' : x ≠ d' := Finset.ne_of_mem_erase hx_mem
    have hxb : x ≠ b := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hx_mem)
    have hxa : x ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj₂ hx2 (h ▸ by simp)
    have hxc : x ≠ c := fun h ↦ Finset.disjoint_left.mp hdisj₂ hx2 (h ▸ by simp)
    have hT₂_mem : ∀ z ∈ T₂, z = b ∨ z = d' ∨ z = x := fun z hz ↦ by
      by_cases hzb : z = b
      · exact Or.inl hzb
      · by_cases hzd : z = d'
        · exact Or.inr (Or.inl hzd)
        · have : z ∈ ({x} : Finset V) :=
            hx_eq ▸ Finset.mem_erase.mpr ⟨hzd, Finset.mem_erase.mpr ⟨hzb, hz⟩⟩
          exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
    have hK4_of : ∀ v : V, v ≠ a → v ≠ b → v ≠ c → G.Adj a v → G.Adj b v → G.Adj c v →
        ∃ Q : Finset V, G.IsNClique 4 Q := fun v hva hvb hvc hav hbv hcv ↦ by
      refine ⟨{a, b, c, v}, ?_, ?_⟩
      · intro u hu w hw huw
        simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hw
        rcases hu with rfl | rfl | rfl | rfl <;> rcases hw with rfl | rfl | rfl | rfl <;>
          first | exact absurd rfl huw | exact hab | exact hac | exact hav | exact hab.symm
                | exact hbc | exact hbv | exact hac.symm | exact hbc.symm | exact hcv
                | exact hav.symm | exact hbv.symm | exact hcv.symm
      · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [hvc.symm]
        · simp [hbc.ne, hvb.symm]
        · simp [hab.ne, hac.ne, hva.symm]
    obtain ⟨T₃, hT₃, hdisj₃⟩ := htrans {b, c} Finset.card_le_two
    have ha3 : a ∈ T₃ := by
      obtain ⟨z, hz⟩ := hinter T₀ T₃ hT₀ hT₃
      rcases Finset.mem_inter.mp hz with ⟨hz0, hz3⟩
      rw [hT₀_eq] at hz0
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz0
      rcases hz0 with rfl | rfl | rfl
      · exact hz3
      · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₃ hz3)
      · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₃ hz3)
    by_cases hd'3 : d' ∈ T₃
    · exact hK4_of d' hd'a hd'b hd'c (hadj_of_mem hT₃ ha3 hd'3 hd'a.symm)
        (hadj_of_mem hT₂ hb2 hd'2 hd'b.symm) (hadj_of_mem hT₁ hc1 hd'1 hd'c.symm)
    · have he'3 : e' ∈ T₃ := by
        obtain ⟨z, hz⟩ := hinter T₁ T₃ hT₁ hT₃
        rcases Finset.mem_inter.mp hz with ⟨hz1, hz3⟩
        rcases hT₁_mem' z hz1 with rfl | rfl | rfl
        · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₃ hz3)
        · exact absurd hz3 hd'3
        · exact hz3
      have hx3 : x ∈ T₃ := by
        obtain ⟨z, hz⟩ := hinter T₂ T₃ hT₂ hT₃
        rcases Finset.mem_inter.mp hz with ⟨hz2, hz3⟩
        rcases hT₂_mem z hz2 with rfl | rfl | rfl
        · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₃ hz3)
        · exact absurd hz3 hd'3
        · exact hz3
      by_cases hxe' : x = e'
      · exact hK4_of e' he'a he'b he'c (hadj_of_mem hT₃ ha3 he'3 he'a.symm)
          (hadj_of_mem hT₂ hb2 (hxe' ▸ hx2) he'b.symm) (hadj_of_mem hT₁ hc1 he'1 he'c.symm)
      · have hT₃_mem : ∀ z ∈ T₃, z = a ∨ z = e' ∨ z = x := fun z hz ↦ by
          have hsub : T₃ = {a, e', x} := (Finset.eq_of_subset_of_card_le (by
              intro w hw
              rcases Finset.mem_insert.mp hw with rfl | hw'
              · exact ha3
              · rcases Finset.mem_insert.mp hw' with rfl | hw''
                · exact he'3
                · rw [Finset.mem_singleton.mp hw'']; exact hx3) (by
              rw [hT₃.card_eq, Finset.card_insert_of_notMem, Finset.card_pair (Ne.symm hxe')]
              simp [he'a.symm, hxa.symm])).symm
          rw [hsub] at hz
          simpa using hz
        obtain ⟨T₄, hT₄, hdisj₄⟩ := htrans {c, x} Finset.card_le_two
        have hit0 : a ∈ T₄ ∨ b ∈ T₄ := by
          obtain ⟨z, hz⟩ := hinter T₀ T₄ hT₀ hT₄
          rcases Finset.mem_inter.mp hz with ⟨hz0, hz4⟩
          rw [hT₀_eq] at hz0
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz0
          rcases hz0 with rfl | rfl | rfl
          · exact Or.inl hz4
          · exact Or.inr hz4
          · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₄ hz4)
        have hit1 : d' ∈ T₄ ∨ e' ∈ T₄ := by
          obtain ⟨z, hz⟩ := hinter T₁ T₄ hT₁ hT₄
          rcases Finset.mem_inter.mp hz with ⟨hz1, hz4⟩
          rcases hT₁_mem' z hz1 with rfl | rfl | rfl
          · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₄ hz4)
          · exact Or.inl hz4
          · exact Or.inr hz4
        have hit2 : b ∈ T₄ ∨ d' ∈ T₄ := by
          obtain ⟨z, hz⟩ := hinter T₂ T₄ hT₂ hT₄
          rcases Finset.mem_inter.mp hz with ⟨hz2, hz4⟩
          rcases hT₂_mem z hz2 with rfl | rfl | rfl
          · exact Or.inl hz4
          · exact Or.inr hz4
          · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₄ hz4)
        have hit3 : a ∈ T₄ ∨ e' ∈ T₄ := by
          obtain ⟨z, hz⟩ := hinter T₃ T₄ hT₃ hT₄
          rcases Finset.mem_inter.mp hz with ⟨hz3, hz4⟩
          rcases hT₃_mem z hz3 with rfl | rfl | rfl
          · exact Or.inl hz4
          · exact Or.inr hz4
          · exact absurd (by simp) (Finset.disjoint_left.mp hdisj₄ hz4)
        by_cases had4 : a ∈ T₄ ∧ d' ∈ T₄
        · exact hK4_of d' hd'a hd'b hd'c (hadj_of_mem hT₄ had4.1 had4.2 hd'a.symm)
            (hadj_of_mem hT₂ hb2 hd'2 hd'b.symm) (hadj_of_mem hT₁ hc1 hd'1 hd'c.symm)
        · have hbe : G.Adj b e' := by
            by_cases ha4 : a ∈ T₄
            · have hd'4 : d' ∉ T₄ := fun h ↦ had4 ⟨ha4, h⟩
              exact hadj_of_mem hT₄ (hit2.resolve_right hd'4) (hit1.resolve_left hd'4) he'b.symm
            · exact hadj_of_mem hT₄ (hit0.resolve_left ha4) (hit3.resolve_left ha4) he'b.symm
          exact hK4_of e' he'a he'b he'c (hadj_of_mem hT₃ ha3 he'3 he'a.symm) hbe
            (hadj_of_mem hT₁ hc1 he'1 he'c.symm)
  obtain ⟨Q, hQ⟩ := hQ_exists
  let eQ : Fin 4 ≃ Q := (Fintype.equivFinOfCardEq (by simp [hQ.card_eq])).symm
  let a := (eQ 0).val; let b := (eQ 1).val; let c := (eQ 2).val; let d := (eQ 3).val
  have hq_inj : ∀ i j : Fin 4, i ≠ j → (eQ i).val ≠ (eQ j).val := fun i j hij h ↦
    hij (eQ.injective (Subtype.ext h))
  have hq_adj : ∀ i j : Fin 4, i ≠ j → G.Adj (eQ i).val (eQ j).val := fun i j hij ↦
    hQ.isClique (eQ i).property (eQ j).property (hq_inj i j hij)
  have hQ_sub3 : ∀ i : Fin 4, G.IsNClique 3 (Q.erase (eQ i).val) := fun i ↦
    ⟨hQ.isClique.subset (Finset.coe_subset.mpr (Finset.erase_subset _ _)),
      by rw [Finset.card_erase_of_mem (eQ i).property, hQ.card_eq]⟩
  obtain ⟨Tab, hTab, hdisj_ab⟩ := htrans {a, b} Finset.card_le_two
  have hc_ab : c ∈ Tab := by
    obtain ⟨z, hz⟩ := hinter (Q.erase d) Tab (hQ_sub3 3) hTab
    rcases Finset.mem_inter.mp hz with ⟨hzQ, hzT⟩
    obtain ⟨k, hk⟩ := eQ.surjective ⟨z, Finset.mem_of_mem_erase hzQ⟩
    have hz_eq : z = (eQ k).val := (congrArg Subtype.val hk).symm
    fin_cases k <;> dsimp only at hz_eq <;> rw [hz_eq] at hzT
    · exact absurd (by simp [a, b] : (eQ 0).val ∈ ({a, b} : Finset V))
        (Finset.disjoint_left.mp hdisj_ab hzT)
    · exact absurd (by simp [a, b] : (eQ 1).val ∈ ({a, b} : Finset V))
        (Finset.disjoint_left.mp hdisj_ab hzT)
    · exact hzT
    · exact absurd hz_eq.symm (Finset.ne_of_mem_erase hzQ).symm
  have hd_ab : d ∈ Tab := by
    obtain ⟨z, hz⟩ := hinter (Q.erase c) Tab (hQ_sub3 2) hTab
    rcases Finset.mem_inter.mp hz with ⟨hzQ, hzT⟩
    obtain ⟨k, hk⟩ := eQ.surjective ⟨z, Finset.mem_of_mem_erase hzQ⟩
    have hz_eq : z = (eQ k).val := (congrArg Subtype.val hk).symm
    fin_cases k <;> dsimp only at hz_eq <;> rw [hz_eq] at hzT
    · exact absurd (by simp [a, b] : (eQ 0).val ∈ ({a, b} : Finset V))
        (Finset.disjoint_left.mp hdisj_ab hzT)
    · exact absurd (by simp [a, b] : (eQ 1).val ∈ ({a, b} : Finset V))
        (Finset.disjoint_left.mp hdisj_ab hzT)
    · exact absurd hz_eq.symm (Finset.ne_of_mem_erase hzQ).symm
    · exact hzT
  have hTab_er : ((Tab.erase c).erase d).card = 1 := by
    have hd_er : d ∈ Tab.erase c := Finset.mem_erase.mpr ⟨(hq_inj 2 3 (by decide)).symm, hd_ab⟩
    rw [Finset.card_erase_of_mem hd_er, Finset.card_erase_of_mem hc_ab, hTab.card_eq]
  obtain ⟨e, he_eq⟩ := Finset.card_eq_one.mp hTab_er
  have he_mem : e ∈ (Tab.erase c).erase d := he_eq ▸ Finset.mem_singleton_self _
  have he_ab : e ∈ Tab := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase he_mem)
  have hed : e ≠ d := Finset.ne_of_mem_erase he_mem
  have hec : e ≠ c := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase he_mem)
  have hea : e ≠ a := fun h ↦ Finset.disjoint_left.mp hdisj_ab he_ab (h ▸ by simp)
  have heb : e ≠ b := fun h ↦ Finset.disjoint_left.mp hdisj_ab he_ab (h ▸ by simp)
  have he_notQ : e ∉ Q := fun hQmem ↦ by
    obtain ⟨k, hk⟩ := eQ.surjective ⟨e, hQmem⟩
    have he_eq' : e = (eQ k).val := (congrArg Subtype.val hk).symm
    fin_cases k <;> dsimp only at he_eq'
    · exact hea he_eq'
    · exact heb he_eq'
    · exact hec he_eq'
    · exact hed he_eq'
  have hTab_mem : ∀ z ∈ Tab, z = c ∨ z = d ∨ z = e := fun z hz ↦ by
    by_cases hzc : z = c
    · exact Or.inl hzc
    · by_cases hzd : z = d
      · exact Or.inr (Or.inl hzd)
      · have : z ∈ ({e} : Finset V) :=
          he_eq ▸ Finset.mem_erase.mpr ⟨hzd, Finset.mem_erase.mpr ⟨hzc, hz⟩⟩
        exact Or.inr (Or.inr (Finset.mem_singleton.mp this))
  obtain ⟨Tcd, hTcd, hdisj_cd⟩ := htrans {c, d} Finset.card_le_two
  have ha_cd : a ∈ Tcd := by
    obtain ⟨z, hz⟩ := hinter (Q.erase b) Tcd (hQ_sub3 1) hTcd
    rcases Finset.mem_inter.mp hz with ⟨hzQ, hzT⟩
    obtain ⟨k, hk⟩ := eQ.surjective ⟨z, Finset.mem_of_mem_erase hzQ⟩
    have hz_eq : z = (eQ k).val := (congrArg Subtype.val hk).symm
    fin_cases k <;> dsimp only at hz_eq <;> rw [hz_eq] at hzT
    · exact hzT
    · exact absurd hz_eq.symm (Finset.ne_of_mem_erase hzQ).symm
    · exact absurd (by simp [c, d] : (eQ 2).val ∈ ({c, d} : Finset V))
        (Finset.disjoint_left.mp hdisj_cd hzT)
    · exact absurd (by simp [c, d] : (eQ 3).val ∈ ({c, d} : Finset V))
        (Finset.disjoint_left.mp hdisj_cd hzT)
  have hb_cd : b ∈ Tcd := by
    obtain ⟨z, hz⟩ := hinter (Q.erase a) Tcd (hQ_sub3 0) hTcd
    rcases Finset.mem_inter.mp hz with ⟨hzQ, hzT⟩
    obtain ⟨k, hk⟩ := eQ.surjective ⟨z, Finset.mem_of_mem_erase hzQ⟩
    have hz_eq : z = (eQ k).val := (congrArg Subtype.val hk).symm
    fin_cases k <;> dsimp only at hz_eq <;> rw [hz_eq] at hzT
    · exact absurd hz_eq.symm (Finset.ne_of_mem_erase hzQ).symm
    · exact hzT
    · exact absurd (by simp [c, d] : (eQ 2).val ∈ ({c, d} : Finset V))
        (Finset.disjoint_left.mp hdisj_cd hzT)
    · exact absurd (by simp [c, d] : (eQ 3).val ∈ ({c, d} : Finset V))
        (Finset.disjoint_left.mp hdisj_cd hzT)
  have he_cd : e ∈ Tcd := by
    obtain ⟨z, hz⟩ := hinter Tab Tcd hTab hTcd
    rcases Finset.mem_inter.mp hz with ⟨hz1, hz2⟩
    rcases hTab_mem z hz1 with rfl | rfl | rfl
    · exact absurd (by simp) (Finset.disjoint_left.mp hdisj_cd hz2)
    · exact absurd (by simp) (Finset.disjoint_left.mp hdisj_cd hz2)
    · exact hz2
  let S := insert e Q
  have hS_card : S.card = 5 := by rw [Finset.card_insert_of_notMem he_notQ, hQ.card_eq]
  have hS_cl : G.IsClique (S : Set V) := by
    have hQe : ∀ q ∈ Q, q ≠ e → G.Adj e q := fun q hq hqe ↦ by
      obtain ⟨k, hk⟩ := eQ.surjective ⟨q, hq⟩
      have hq_eq : q = (eQ k).val := (congrArg Subtype.val hk).symm
      rw [hq_eq]
      fin_cases k
      · exact hTcd.isClique he_cd ha_cd hea
      · exact hTcd.isClique he_cd hb_cd heb
      · exact hTab.isClique he_ab hc_ab hec
      · exact hTab.isClique he_ab hd_ab hed
    rw [Finset.coe_insert]
    exact hQ.isClique.insert fun q hq hqe ↦ hQe q hq hqe.symm
  refine ⟨S, hS_card, hS_cl, fun T hT ↦ ?_⟩
  by_contra hnot
  have hle2 : (T ∩ S).card ≤ 2 := by
    by_contra! hgt
    have hT_sub : T ⊆ S :=
      (Finset.eq_of_subset_of_card_le (s := T ∩ S) (t := T) Finset.inter_subset_left
        (by rw [hT.card_eq]; omega)).symm ▸ Finset.inter_subset_right
    exact hnot hT_sub
  have hsdiff3 : 3 ≤ (S \ T).card := by
    have hpart := Finset.card_sdiff_add_card_inter S T
    rw [Finset.inter_comm, hS_card] at hpart
    omega
  obtain ⟨T', hT'S, hT'card⟩ := Finset.exists_subset_card_eq hsdiff3
  have hT'_cl : G.IsNClique 3 T' :=
    ⟨hS_cl.subset (Finset.coe_subset.mpr (hT'S.trans Finset.sdiff_subset)), hT'card⟩
  obtain ⟨z, hz⟩ := hinter T T' hT hT'_cl
  rcases Finset.mem_inter.mp hz with ⟨hzT, hzT'⟩
  exact (Finset.mem_sdiff.mp (hT'S hzT')).2 hzT

/-- Two-color Ramsey upper bound `R(2 K_3, 2 K_4) ≤ 13`. -/
theorem edgeRamseyNumber₂_cliqueUnion_three_two_four_two_le :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ 13 := by
  classical
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_contra hno
  rw [not_or] at hno
  rcases hno with ⟨hno_G, hno_Gc⟩
  by_cases htrans : ∃ D : Finset (Fin 13), D.card ≤ 2 ∧
      ∀ T : Finset (Fin 13), G.IsNClique 3 T → ¬ Disjoint T D
  · obtain ⟨D, hDc, hD⟩ := htrans
    have hrem_card : 11 ≤ Nat.card ↑((D : Set (Fin 13))ᶜ) := by
      rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl, Finset.card_compl,
        Finset.toFinset_coe, Fintype.card_fin]
      omega
    have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤
        Nat.card ↑((D : Set (Fin 13))ᶜ) :=
      edgeRamseyNumber₂_top_three_cliqueUnion_four_two_le.trans hrem_card
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G.induce ((D : Set (Fin 13))ᶜ)) hR
        with h3 | h4
    · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h3
      push Not at h3
      obtain ⟨T, hT⟩ := h3
      rw [isNClique_induce_iff] at hT
      refine hD _ hT (Finset.disjoint_left.mpr fun x hx _ ↦ ?_)
      obtain ⟨⟨x', hxD⟩, -, rfl⟩ := Finset.mem_map.mp hx
      exact hxD ‹_›
    · have hcompl : (G.induce ((D : Set (Fin 13))ᶜ))ᶜ = Gᶜ.induce ((D : Set (Fin 13))ᶜ) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
      rw [hcompl] at h4
      exact hno_Gc (h4.trans (Copy.induce Gᶜ _).isContained)
  · push Not at htrans
    obtain ⟨S, hSc, hScl, hS_all⟩ :=
      exists_isNClique_five_all_triangles_subset_of_not_cliqueUnion hno_G htrans
    let W := Finset.univ \ S
    have hW_card : W.card = 8 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
        hSc]
    have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin 2 ↦ 3)) ≤
        Nat.card (W : Set (Fin 13)) := by
      simpa [hW_card] using edgeRamseyNumber₂_top_three_cliqueUnion_three_two_le
    rcases isContained_or_compl_of_edgeRamseyNumber₂_le (G := G.induce (W : Set (Fin 13))) hR with
      h3 | h3c
    · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h3
      push Not at h3
      obtain ⟨T, hT⟩ := h3
      rw [isNClique_induce_iff] at hT
      have hTS : T.map (.subtype _) ⊆ S := hS_all _ hT
      have hT3 : T.card = 3 := by simpa using hT.card_eq
      obtain ⟨x, hxT⟩ := Finset.card_pos.mp (by rw [hT3]; decide : 0 < T.card)
      have hx_mem : (x : Fin 13) ∈ T.map (.subtype _) := Finset.mem_map.mpr ⟨x, hxT, rfl⟩
      exact (Finset.mem_sdiff.mp x.property).2 (hTS hx_mem)
    · have hcompl : (G.induce (W : Set (Fin 13)))ᶜ = Gᶜ.induce (W : Set (Fin 13)) := by
        ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
      rw [hcompl, cliqueUnion_const_isContained_iff] at h3c
      obtain ⟨U, hUcl, hUdisj⟩ := h3c
      let T₁ := (U 0).map (.subtype _)
      let T₂ := (U 1).map (.subtype _)
      have hT₁ : Gᶜ.IsNClique 3 T₁ := (isNClique_induce_iff _ _ _).mp (hUcl 0)
      have hT₂ : Gᶜ.IsNClique 3 T₂ := (isNClique_induce_iff _ _ _).mp (hUcl 1)
      have hT₁W : T₁ ⊆ W := fun z hz ↦ by
        obtain ⟨⟨z', hzW⟩, -, rfl⟩ := Finset.mem_map.mp hz; exact hzW
      have hT₂W : T₂ ⊆ W := fun z hz ↦ by
        obtain ⟨⟨z', hzW⟩, -, rfl⟩ := Finset.mem_map.mp hz; exact hzW
      have hT₁₂ : Disjoint T₁ T₂ := Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        obtain ⟨⟨z1, h1⟩, hz1', rfl⟩ := Finset.mem_map.mp hz1
        obtain ⟨⟨z2, h2⟩, hz2', hEq⟩ := Finset.mem_map.mp hz2
        have hEq' : (⟨z1, h1⟩ : (W : Set (Fin 13))) = ⟨z2, h2⟩ := Subtype.ext hEq.symm
        exact Finset.disjoint_left.mp (hUdisj (by decide : (0 : Fin 2) ≠ 1)) hz1' (hEq' ▸ hz2')
      have hw_degS : ∀ w ∈ W, (S.filter (G.Adj w)).card ≤ 1 := fun w hw ↦ by
        by_contra! hgt
        obtain ⟨P, hPS, hPc⟩ := Finset.exists_subset_card_eq hgt
        obtain ⟨s₁, s₂, hs₁₂, hP_eq⟩ := Finset.card_eq_two.mp hPc
        have hs₁ : s₁ ∈ S.filter (G.Adj w) := hPS (hP_eq ▸ Finset.mem_insert_self _ _)
        have hs₂ : s₂ ∈ S.filter (G.Adj w) :=
          hPS (hP_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        have hw_notS : w ∉ S := (Finset.mem_sdiff.mp hw).2
        have htri : G.IsNClique 3 {w, s₁, s₂} := is3Clique_triple_iff.mpr
          ⟨(Finset.mem_filter.mp hs₁).2, (Finset.mem_filter.mp hs₂).2,
           hScl (Finset.mem_filter.mp hs₁).1 (Finset.mem_filter.mp hs₂).1 hs₁₂⟩
        exact hw_notS (hS_all _ htri (Finset.mem_insert_self _ _))
      have hbad_le3 : ∀ T : Finset (Fin 13), T ⊆ W → T.card = 3 →
          (T.biUnion (fun w ↦ S.filter (G.Adj w))).card ≤ 3 := fun T hTW hTc ↦
        (Finset.card_biUnion_le).trans <|
          (Finset.sum_le_sum fun w hw ↦ hw_degS w (hTW hw)).trans_eq (by simp [hTc])
      have hex_s1 : ∃ s₁ ∈ S, ∀ w ∈ T₁, ¬ G.Adj s₁ w := by
        have hpos : (S \ T₁.biUnion (fun w ↦ S.filter (G.Adj w))).Nonempty := by
          rw [← Finset.card_pos]
          have hsub : T₁.biUnion (fun w ↦ S.filter (G.Adj w)) ⊆ S :=
            Finset.biUnion_subset.mpr fun _ _ ↦ Finset.filter_subset _ _
          rw [Finset.card_sdiff_of_subset hsub, hSc]
          have := hbad_le3 T₁ hT₁W hT₁.card_eq; omega
        obtain ⟨s₁, hs₁⟩ := hpos
        rcases Finset.mem_sdiff.mp hs₁ with ⟨hs₁S, hs₁_not⟩
        refine ⟨s₁, hs₁S, fun w hwT hadj ↦ hs₁_not (Finset.mem_biUnion.mpr
          ⟨w, hwT, Finset.mem_filter.mpr ⟨hs₁S, hadj.symm⟩⟩)⟩
      obtain ⟨s₁, hs₁S, hs₁_nadj⟩ := hex_s1
      have hex_s2 : ∃ s₂ ∈ S.erase s₁, ∀ w ∈ T₂, ¬ G.Adj s₂ w := by
        have hpos : ((S.erase s₁) \ T₂.biUnion (fun w ↦ S.filter (G.Adj w))).Nonempty := by
          rw [← Finset.card_pos]
          have hc_le : (T₂.biUnion (fun w ↦ S.filter (G.Adj w)) ∩ S.erase s₁).card ≤ 3 :=
            (Finset.card_le_card Finset.inter_subset_left).trans (hbad_le3 T₂ hT₂W hT₂.card_eq)
          have hpart := Finset.card_sdiff_add_card_inter (S.erase s₁)
            (T₂.biUnion (fun w ↦ S.filter (G.Adj w)))
          rw [Finset.inter_comm, Finset.card_erase_of_mem hs₁S, hSc] at hpart
          omega
        obtain ⟨s₂, hs₂⟩ := hpos
        rcases Finset.mem_sdiff.mp hs₂ with ⟨hs₂S, hs₂_not⟩
        refine ⟨s₂, hs₂S, fun w hwT hadj ↦ hs₂_not (Finset.mem_biUnion.mpr
          ⟨w, hwT, Finset.mem_filter.mpr ⟨Finset.mem_of_mem_erase hs₂S, hadj.symm⟩⟩)⟩
      obtain ⟨s₂, hs₂S, hs₂_nadj⟩ := hex_s2
      have hQ1 : Gᶜ.IsNClique 4 (insert s₁ T₁) := hT₁.insert fun w hw ↦
        (G.compl_adj s₁ w).mpr ⟨fun h ↦ (Finset.mem_sdiff.mp (hT₁W (h ▸ hw))).2 hs₁S, hs₁_nadj w hw⟩
      have hQ2 : Gᶜ.IsNClique 4 (insert s₂ T₂) := hT₂.insert fun w hw ↦
        (G.compl_adj s₂ w).mpr ⟨fun h ↦ (Finset.mem_sdiff.mp (hT₂W (h ▸ hw))).2
          (Finset.mem_of_mem_erase hs₂S), hs₂_nadj w hw⟩
      refine hno_Gc (cliqueUnion_const_two_of_disjoint_isNClique hQ1 hQ2 ?_)
      rw [Finset.disjoint_left]
      intro z hz1 hz2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1' <;>
        rcases Finset.mem_insert.mp hz2 with h2 | hz2'
      · exact Finset.ne_of_mem_erase hs₂S h2.symm
      · exact (Finset.mem_sdiff.mp (hT₂W hz2')).2 hs₁S
      · exact (Finset.mem_sdiff.mp (hT₁W hz1')).2 (Finset.mem_of_mem_erase (h2 ▸ hs₂S))
      · exact Finset.disjoint_left.mp hT₁₂ hz1' hz2'

/-- **Intersecting `(T, Q)` lemma**: if a graph `G` contains a triangle `T` and `Gᶜ` contains a
`4`-clique `Q`, then `G` contains a triangle `T'` and `Gᶜ` contains a `4`-clique `Q'` with
`(T' ∩ Q').Nonempty` (so `(T' ∪ Q').card ≤ 6`). -/
theorem exists_intersecting_triangle_compl_quadruple {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {T Q : Finset V} (hT : G.IsNClique 3 T) (hQ : Gᶜ.IsNClique 4 Q) :
    ∃ T' Q' : Finset V, G.IsNClique 3 T' ∧ Gᶜ.IsNClique 4 Q' ∧
      (T' ∩ Q').Nonempty ∧ (T' ∪ Q').card ≤ 6 := by
  classical
  have hcard_le6 : ∀ {A B : Finset V}, A.card = 3 → B.card = 4 → (A ∩ B).Nonempty →
      (A ∪ B).card ≤ 6 := fun {A B} hA hB hinter ↦ by
    have huc := Finset.card_union_add_card_inter A B
    have hpos : 1 ≤ (A ∩ B).card := Finset.card_pos.mpr hinter
    omega
  by_cases hinter0 : (T ∩ Q).Nonempty
  · exact ⟨T, Q, hT, hQ, hinter0, hcard_le6 hT.card_eq hQ.card_eq hinter0⟩
  · have hdisj : Disjoint T Q := Finset.disjoint_iff_inter_eq_empty.mpr
      (Finset.not_nonempty_iff_eq_empty.mp hinter0)
    by_cases ht_case : ∃ t ∈ T, 3 ≤ (Q.filter (fun q ↦ ¬ G.Adj t q)).card
    · obtain ⟨t, htT, htc⟩ := ht_case
      obtain ⟨U, hUQ, hUc⟩ := Finset.exists_subset_card_eq htc
      have hUQ' : U ⊆ Q := hUQ.trans (Finset.filter_subset _ _)
      have ht_notQ : t ∉ Q := Finset.disjoint_left.mp hdisj htT
      have hQ' : Gᶜ.IsNClique 4 (insert t U) :=
        IsNClique.insert ⟨hQ.isClique.subset (Finset.coe_subset.mpr hUQ'), hUc⟩ fun q hq ↦
          (G.compl_adj t q).mpr ⟨fun h ↦ ht_notQ (h ▸ hUQ' hq), (Finset.mem_filter.mp (hUQ hq)).2⟩
      have hinter' : (T ∩ insert t U).Nonempty :=
        ⟨t, Finset.mem_inter.mpr ⟨htT, Finset.mem_insert_self _ _⟩⟩
      exact ⟨T, insert t U, hT, hQ', hinter', hcard_le6 hT.card_eq hQ'.card_eq hinter'⟩
    · by_cases hq_case : ∃ q ∈ Q, 2 ≤ (T.filter (G.Adj q)).card
      · obtain ⟨q, hqQ, hqc⟩ := hq_case
        obtain ⟨U, hUT, hUc⟩ := Finset.exists_subset_card_eq hqc
        have hUT' : U ⊆ T := hUT.trans (Finset.filter_subset _ _)
        have hq_notT : q ∉ T := Finset.disjoint_right.mp hdisj hqQ
        have hT' : G.IsNClique 3 (insert q U) :=
          IsNClique.insert ⟨hT.isClique.subset (Finset.coe_subset.mpr hUT'), hUc⟩ fun t ht ↦
            (Finset.mem_filter.mp (hUT ht)).2
        have hinter' : (insert q U ∩ Q).Nonempty :=
          ⟨q, Finset.mem_inter.mpr ⟨Finset.mem_insert_self _ _, hqQ⟩⟩
        exact ⟨insert q U, Q, hT', hQ, hinter', hcard_le6 hT'.card_eq hQ.card_eq hinter'⟩
      · push Not at ht_case hq_case
        have hT_ge6 : 6 ≤ ∑ t ∈ T, (Q.filter (G.Adj t)).card := by
          have hge2 : ∀ t ∈ T, 2 ≤ (Q.filter (G.Adj t)).card := fun t ht ↦ by
            have h1 := ht_case t ht
            have hsum := Finset.card_filter_add_card_filter_not (s := Q) (p := G.Adj t)
            change (Q.filter (G.Adj t)).card +
              (Q.filter (fun q ↦ ¬ G.Adj t q)).card = Q.card at hsum
            rw [hQ.card_eq] at hsum
            omega
          calc 6 = ∑ _t ∈ T, 2 := by simp [hT.card_eq]
            _ ≤ ∑ t ∈ T, (Q.filter (G.Adj t)).card := Finset.sum_le_sum hge2
        have hQ_le4 : ∑ q ∈ Q, (T.filter (G.Adj q)).card ≤ 4 := by
          have hle1 : ∀ q ∈ Q, (T.filter (G.Adj q)).card ≤ 1 := fun q hq ↦
            Nat.lt_succ_iff.mp (hq_case q hq)
          calc ∑ q ∈ Q, (T.filter (G.Adj q)).card ≤ ∑ _q ∈ Q, 1 := Finset.sum_le_sum hle1
            _ = 4 := by simp [hQ.card_eq]
        have hsum_eq : ∑ t ∈ T, (Q.filter (G.Adj t)).card =
            ∑ q ∈ Q, (T.filter (G.Adj q)).card := by
          simp only [Finset.card_filter]; rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun q _ ↦ Finset.sum_congr rfl fun t _ ↦ ?_
          simp [G.adj_comm]
        omega

/-- Diagonal Ramsey upper bound `R(n K_3, n K_4) ≤ 6 * n + 1` for `2 ≤ n` (in induced form). -/
theorem cliqueUnion_three_or_four_diag_of_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {n : ℕ} (hn : 2 ≤ n) (hcard : 6 * n + 1 ≤ Nat.card V) :
    cliqueUnion (fun _ : Fin n ↦ 3) ⊑ G ∨ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
  induction n, hn using Nat.le_induction generalizing V with
  | base =>
    have hR : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 3))
        (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤ Nat.card V :=
      edgeRamseyNumber₂_cliqueUnion_three_two_four_two_le.trans (by omega)
    exact isContained_or_compl_of_edgeRamseyNumber₂_le hR
  | succ n hn ih =>
    by_cases hno_G : cliqueUnion (fun _ : Fin (n + 1) ↦ 3) ⊑ G
    · exact Or.inl hno_G
    · by_cases hno_Gc : cliqueUnion (fun _ : Fin (n + 1) ↦ 4) ⊑ Gᶜ
      · exact Or.inr hno_Gc
      · have hT_ex : ∃ T : Finset V, G.IsNClique 3 T := by
          have h4 : 4 * (n + 1) + 3 ≤ Nat.card V := by omega
          rcases cliqueUnion_four_compl_or_top_three_of_card_ge G (by omega) h4 with h3 | h4c
          · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h3
            push Not at h3; exact h3
          · exact absurd h4c hno_Gc
        have hQ_ex : ∃ Q : Finset V, Gᶜ.IsNClique 4 Q := by
          have h3 : 3 * (n + 1) + 6 ≤ Nat.card V := by omega
          rcases cliqueUnion_three_or_top_four_of_card_ge G (by omega) h3 with h3c | h4
          · exact absurd h3c hno_G
          · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h4
            push Not at h4; exact h4
        classical
        cases nonempty_fintype V
        obtain ⟨T, hT⟩ := hT_ex
        obtain ⟨Q, hQ⟩ := hQ_ex
        obtain ⟨T', Q', hT', hQ', _, hS_card⟩ :=
          exists_intersecting_triangle_compl_quadruple hT hQ
        have hrem_card : 6 * n + 1 ≤ Nat.card ↑(((T' ∪ Q' : Finset V) : Set V)ᶜ) := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
            Finset.card_compl, Finset.toFinset_coe]
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        rcases ih (G.induce (((T' ∪ Q' : Finset V) : Set V)ᶜ)) hrem_card with hG_rem | hGc_rem
        · exact absurd (cliqueUnion_const_isContained_of_sdiff_induce (by omega)
            Finset.subset_union_left hT' (by simpa using hG_rem)) hno_G
        · have hcompl : (G.induce (((T' ∪ Q' : Finset V) : Set V)ᶜ))ᶜ =
              Gᶜ.induce (((T' ∪ Q' : Finset V) : Set V)ᶜ) := by
            ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
          rw [hcompl] at hGc_rem
          exact absurd (cliqueUnion_const_isContained_of_sdiff_induce (by omega)
            Finset.subset_union_right hQ' (by simpa using hGc_rem)) hno_Gc

/-- Diagonal Ramsey upper bound `R(n K_3, n K_4) ≤ 6 * n + 1` for `2 ≤ n`. -/
theorem edgeRamseyNumber₂_cliqueUnion_three_four_diag_le {n : ℕ} (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin n ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) ≤
      6 * n + 1 := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  exact cliqueUnion_three_or_four_diag_of_card_ge G hn (by simp)

private lemma cliqueUnion_three_or_four_of_le_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) (hmn : m ≤ n)
    (hcard : 4 * n + 2 * m + 1 ≤ Nat.card V) :
    cliqueUnion (fun _ : Fin m ↦ 3) ⊑ G ∨ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
  induction n, hn using Nat.le_induction generalizing V with
  | base =>
    have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · have hR : edgeRamseyNumber₂ (⊤ : SimpleGraph (Fin 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) ≤
          Nat.card V := edgeRamseyNumber₂_top_three_cliqueUnion_four_two_le.trans (by omega)
      rcases isContained_or_compl_of_edgeRamseyNumber₂_le hR with h3 | h4
      · exact Or.inl (cliqueUnion_const_isContained_one_iff.mpr h3)
      · exact Or.inr h4
    · exact cliqueUnion_three_or_four_diag_of_card_ge G le_rfl (by omega)
  | succ n hn ih =>
    by_cases hmeq : m = n + 1
    · subst hmeq
      exact cliqueUnion_three_or_four_diag_of_card_ge G (by omega) (by omega)
    · have hmn' : m ≤ n := by omega
      have h3m : 3 * m + 6 ≤ Nat.card V := by omega
      rcases cliqueUnion_three_or_top_four_of_card_ge G hm h3m with hm_G | h4_Gc
      · exact Or.inl hm_G
      · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h4_Gc
        push Not at h4_Gc
        obtain ⟨Q, hQ⟩ := h4_Gc
        classical
        cases nonempty_fintype V
        have hrem_card : 4 * n + 2 * m + 1 ≤ Nat.card ↑((Q : Set V)ᶜ) := by
          rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
            Finset.card_compl, Finset.toFinset_coe, hQ.card_eq]
          rw [Nat.card_eq_fintype_card] at hcard
          omega
        rcases ih (G.induce ((Q : Set V)ᶜ)) hmn' hrem_card with hm_rem | hn_rem
        · exact Or.inl (hm_rem.trans (Copy.induce G _).isContained)
        · have hcompl : (G.induce ((Q : Set V)ᶜ))ᶜ = Gᶜ.induce ((Q : Set V)ᶜ) := by
            ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
          rw [hcompl] at hn_rem
          exact Or.inr (cliqueUnion_const_isContained_of_isNClique_induce hQ hn_rem)

private lemma cliqueUnion_three_or_four_of_ge_card_ge {V : Type*} [Finite V]
    (G : SimpleGraph V) {m n : ℕ} (hn : 2 ≤ n) (hnm : n ≤ m)
    (hcard : 3 * n + 3 * m + 1 ≤ Nat.card V) :
    cliqueUnion (fun _ : Fin m ↦ 3) ⊑ G ∨ cliqueUnion (fun _ : Fin n ↦ 4) ⊑ Gᶜ := by
  induction m, hnm using Nat.le_induction generalizing V with
  | base => exact cliqueUnion_three_or_four_diag_of_card_ge G hn (by omega)
  | succ m hnm ih =>
    have h4n : 4 * n + 3 ≤ Nat.card V := by omega
    rcases cliqueUnion_four_compl_or_top_three_of_card_ge G hn h4n with h3_G | hn_Gc
    · rw [← not_cliqueFree_iff_top_isContained, CliqueFree] at h3_G
      push Not at h3_G
      obtain ⟨T, hT⟩ := h3_G
      classical
      cases nonempty_fintype V
      have hrem_card : 3 * n + 3 * m + 1 ≤ Nat.card ↑((T : Set V)ᶜ) := by
        rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, Set.toFinset_compl,
          Finset.card_compl, Finset.toFinset_coe, hT.card_eq]
        rw [Nat.card_eq_fintype_card] at hcard
        omega
      rcases ih (G.induce ((T : Set V)ᶜ)) hrem_card with hm_rem | hn_rem
      · exact Or.inl (cliqueUnion_const_isContained_of_isNClique_induce hT hm_rem)
      · have hcompl : (G.induce ((T : Set V)ᶜ))ᶜ = Gᶜ.induce ((T : Set V)ᶜ) := by
          ext ⟨x, hx⟩ ⟨y, hy⟩; simp [compl_adj]
        rw [hcompl] at hn_rem
        exact Or.inr (hn_rem.trans (Copy.induce Gᶜ _).isContained)
    · exact Or.inr hn_Gc

/-- General Lorimer–Mullins upper bound: for `1 ≤ m` and `2 ≤ n`,
`R(m K_3, n K_4) ≤ max (3 * n + 3 * m + 1) (4 * n + 2 * m + 1)`. -/
theorem edgeRamseyNumber₂_cliqueUnion_three_four_le {m n : ℕ} (hm : 1 ≤ m) (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) ≤
      max (3 * n + 3 * m + 1) (4 * n + 2 * m + 1) := by
  rw [edgeRamseyNumber₂_le_iff_forall_isContained_or_compl]
  intro G
  by_cases hmn : m ≤ n
  · exact cliqueUnion_three_or_four_of_le_card_ge G hm hn hmn (by simp)
  · exact cliqueUnion_three_or_four_of_ge_card_ge G hn (by omega) (by simp)

end UpperBounds

/-! ### 3. Main Lorimer–Mullins Theorem and `[Nontrivial]` Separation Witness -/

section MainTheorem

/-- **Lorimer–Mullins theorem (1977)**: for all `1 ≤ m` and `2 ≤ n`,
$$R(m K_3, n K_4) = \max\{3n + 3m + 1,\, 4n + 2m + 1\}.$$ -/
theorem edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four {m n : ℕ}
    (hm : 1 ≤ m) (hn : 2 ≤ n) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3)) (cliqueUnion (fun _ : Fin n ↦ 4)) =
      max (3 * n + 3 * m + 1) (4 * n + 2 * m + 1) :=
  le_antisymm (edgeRamseyNumber₂_cliqueUnion_three_four_le hm hn)
    (max_le_edgeRamseyNumber₂_cliqueUnion_three_four hm (by omega))

/-- Branch-folded successor specialization of the Lorimer–Mullins formula (`n = k + 1`, `1 ≤ k`):
for `1 ≤ m` and `1 ≤ k`,
`R(m K_3, (k + 1) K_4) = if k < m - 1 then 3 * k + 3 * m + 4 else 4 * k + 2 * m + 5`. -/
theorem edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ {m k : ℕ}
    (hm : 1 ≤ m) (hk : 1 ≤ k) :
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin m ↦ 3))
        (cliqueUnion (fun _ : Fin (k + 1) ↦ 4)) =
      if k < m - 1 then 3 * k + 3 * m + 4 else 4 * k + 2 * m + 5 := by
  rw [edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four hm (by omega)]
  split_ifs with hlt <;> omega

/-- Concrete `[Nontrivial]` witness separating the two Lorimer–Mullins regimes (`m = 1, n = 2`
giving `R(K_3, 2 K_4) = 11`, `m = 2, n = 2` giving `R(2 K_3, 2 K_4) = 13`, and `m = 3, n = 2`
giving `R(3 K_3, 2 K_4) = 16`) together with `IsEdgeRamsey₂` attainment and non-arrowing on
nontrivial finite vertex types. -/
theorem exists_nontrivial_triangleQuadruple_witness :
    Nontrivial (Fin 11) ∧ Nontrivial (Fin 13) ∧ Nontrivial (Fin 16) ∧
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 11 ∧
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 13 ∧
    edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 3)) (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 16 ∧
    (⊤ : SimpleGraph (Fin 11)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 1 ↦ 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) ∧
    ¬ (⊤ : SimpleGraph (Fin 10)).IsEdgeRamsey₂ (cliqueUnion (fun _ : Fin 1 ↦ 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) := by
  have h11 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 1 ↦ 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 11 := by
    rw [edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ le_rfl le_rfl]; decide
  have h13 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 2 ↦ 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 13 := by
    rw [edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ (by decide) le_rfl]; decide
  have h16 : edgeRamseyNumber₂ (cliqueUnion (fun _ : Fin 3 ↦ 3))
      (cliqueUnion (fun _ : Fin 2 ↦ 4)) = 16 := by
    rw [edgeRamseyNumber₂_cliqueUnion_three_cliqueUnion_four_succ (by decide) le_rfl]; decide
  refine ⟨inferInstance, inferInstance, inferInstance, h11, h13, h16, ?_, ?_⟩
  · exact edgeRamseyNumber₂_le_iff.mp (le_of_eq h11)
  · intro h
    have hle := edgeRamseyNumber₂_le_iff.mpr h
    omega

end MainTheorem

end SimpleGraph
