module

public import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.CycleCut

import PaperLib.AlgebraicTopology.SimplicialComplex.SurfaceTriangulation.Shrinkability

/-!
# Steinitz–Barnette Uniqueness on $S^2$ and Closed-Triangulation Rigidity

Combinatorial irreducibility of the canonical model triangulations $S^2_4$, $P_1$, and $P_2$,
Steinitz–Barnette uniqueness of the combinatorially irreducible $2$-sphere triangulation $S^2_4$,
non-separation of nonfacial $3$-cycles in irreducible $\chi = 1$ triangulations, and simplicial
rigidity of injective facet-preserving maps out of closed model triangulations.

## Main declarations

- `AbstractSimplicialComplex.isCombinatoriallyIrreducible_sphereTetrahedron`,
  `AbstractSimplicialComplex.isCombinatoriallyIrreducible_projectivePlaneP1`,
  `AbstractSimplicialComplex.isCombinatoriallyIrreducible_projectivePlaneP2`.
- Inside `AbstractSimplicialComplex.IsClosedSurfaceTriangulation`:
  - `exists_cable_avoiding_triangle_of_eulerChar_eq_two`: facial-avoiding cable existence on
    sphere triangulations with at least five vertices.
  - `exists_equiv_sphereTetrahedron_of_irreducible`: Steinitz–Barnette
    uniqueness of the irreducible $2$-sphere triangulation $S^2_4$.
  - `cutDualGraph_connected_of_eulerChar_eq_one`: in any combinatorially irreducible closed surface
    triangulation with $\chi(K) = 1$, cutting along a nonfacial triangle leaves `cutDualGraph`
    connected.
  - `nonempty_simplicialEquiv_ofTriangles_of_injective`,
    `nonempty_equiv_projectivePlaneP1_of_injective`,
    `nonempty_equiv_projectivePlaneP2_of_injective`: facet-preserving injective vertex
    maps from closed model triangulations into closed surface triangulations induce simplicial
    equivalences.
-/

public section

namespace AbstractSimplicialComplex

/-! ### 1. Combinatorial irreducibility of $S^2_4$, $P_1$, and $P_2$ -/

section ModelIrreducibility

private def triHasFin {n : ℕ} (t : Fin n × Fin n × Fin n) (x : Fin n) : Bool :=
  x == t.1 || x == t.2.1 || x == t.2.2

private def listHasEdge {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (u v : Fin n) : Bool :=
  L.any fun t ↦ triHasFin t u && triHasFin t v

private def listHasTri {n : ℕ} (L : List (Fin n × Fin n × Fin n)) (u v w : Fin n) : Bool :=
  L.any fun t ↦ triHasFin t u && triHasFin t v && triHasFin t w

private def listCheckIrred {n : ℕ} (L : List (Fin n × Fin n × Fin n)) : Bool :=
  (List.finRange n).all fun u ↦ (List.finRange n).all fun v ↦
    (u == v || !listHasEdge L u v) ||
      (List.finRange n).any fun w ↦
        u != w && v != w && listHasEdge L u w && listHasEdge L v w && !listHasTri L u v w

private lemma isCombinatoriallyIrreducible_of_triList {n : ℕ}
    {K : AbstractSimplicialComplex (Fin n)} (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar ≤ 1) (L : List (Fin n × Fin n × Fin n))
    (hmem : ∀ σ : Finset (Fin n), σ ∈ K ↔ σ.Nonempty ∧
      ∃ t ∈ L, σ ⊆ ({t.1, t.2.1, t.2.2} : Finset (Fin n)))
    (hchk : listCheckIrred L = true) :
    K.IsCombinatoriallyIrreducible := by
  have hhas : ∀ (t : Fin n × Fin n × Fin n) (x : Fin n),
      triHasFin t x = true ↔ x ∈ ({t.1, t.2.1, t.2.2} : Finset (Fin n)) := fun t x ↦ by
    simp [triHasFin, or_assoc]
  have hedge : ∀ u v, listHasEdge L u v = true ↔
      ∃ t ∈ L, ({u, v} : Finset (Fin n)) ⊆ {t.1, t.2.1, t.2.2} := fun u v ↦ by
    simp [listHasEdge, Finset.insert_subset_iff, hhas]
  have htri : ∀ u v w, listHasTri L u v w = true ↔
      ∃ t ∈ L, ({u, v, w} : Finset (Fin n)) ⊆ {t.1, t.2.1, t.2.2} := fun u v w ↦ by
    simp [listHasTri, Finset.insert_subset_iff, hhas, and_assoc]
  refine isCombinatoriallyIrreducible_iff.mpr fun u v hc ↦ ?_
  obtain ⟨hadj, hnrod⟩ := isCombinatorialCable_iff.mp hc
  obtain ⟨huv, huv_mem⟩ := oneSkeleton_adj.mp hadj
  have h1 := List.all_eq_true.mp (List.all_eq_true.mp hchk u (List.mem_finRange u)) v
    (List.mem_finRange v)
  simp only [Bool.or_eq_true, beq_iff_eq, Bool.not_eq_true'] at h1
  have huv_e : listHasEdge L u v = true := (hedge u v).mpr ((hmem _).mp huv_mem).2
  have hex : ∃ w ∈ List.finRange n, (u != w && v != w && listHasEdge L u w &&
      listHasEdge L v w && !listHasTri L u v w) = true := List.any_eq_true.mp (h1.resolve_left
    (fun h ↦ h.elim huv (fun hf ↦ by rw [huv_e] at hf; cases hf)))
  obtain ⟨w, -, hw⟩ := hex
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hw
  obtain ⟨⟨⟨⟨huw, hvw⟩, huw_e⟩, hvw_e⟩, hnt⟩ := hw
  refine hnrod ((hK.isCombinatorialRod_iff_of_eulerChar_le_one hchi).mpr ?_)
  refine inNonfacialTriangle_iff.mpr ⟨w, isNonfacialTriangle_iff_not_mem.mpr
    ⟨huv, hvw, huw, hadj,
      oneSkeleton_adj.mpr ⟨hvw, (hmem _).mpr ⟨Finset.insert_nonempty _ _, (hedge v w).mp hvw_e⟩⟩,
      oneSkeleton_adj.mpr ⟨huw, (hmem _).mpr ⟨Finset.insert_nonempty _ _, (hedge u w).mp huw_e⟩⟩,
      fun hm ↦ by
        have ht : listHasTri L u v w = true := (htri u v w).mpr ((hmem _).mp hm).2
        rw [ht] at hnt; cases hnt⟩⟩

/-- The tetrahedral sphere triangulation $S^2_4$ is combinatorially irreducible. -/
theorem isCombinatoriallyIrreducible_sphereTetrahedron :
    sphereTetrahedron.IsCombinatoriallyIrreducible := by
  have hcl := (isSphereTriangulation_iff.mp isSphereTriangulation_sphereTetrahedron).1
  refine isCombinatoriallyIrreducible_iff.mpr fun u v hc ↦ (isCombinatorialCable_iff.mp hc).2 ?_
  exact isCombinatorialRod_iff.mpr ⟨(isCombinatorialCable_iff.mp hc).1,
    Or.inr (Or.inr (Or.inr ⟨hcl, by simp⟩))⟩

/-- The six-vertex real projective plane triangulation $P_1$ is combinatorially irreducible. -/
theorem isCombinatoriallyIrreducible_projectivePlaneP1 :
    projectivePlaneP1.IsCombinatoriallyIrreducible := by
  have hp1 := isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP1
  refine isCombinatoriallyIrreducible_of_triList hp1.1 (by omega)
    [(0, 1, 3), (0, 1, 4), (0, 2, 3), (0, 2, 5), (0, 4, 5),
     (1, 2, 4), (1, 2, 5), (1, 3, 5), (2, 3, 4), (3, 4, 5)]
    (fun σ ↦ by
      change σ ∈ projectivePlaneP1.faces ↔ _
      rw [projectivePlaneP1_def]; simp)
    (by decide)

/-- The seven-vertex real projective plane triangulation $P_2$ is combinatorially irreducible. -/
theorem isCombinatoriallyIrreducible_projectivePlaneP2 :
    projectivePlaneP2.IsCombinatoriallyIrreducible := by
  have hp2 := isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP2
  refine isCombinatoriallyIrreducible_of_triList hp2.1 (by omega)
    [(0, 1, 3), (0, 1, 5), (0, 2, 3), (0, 2, 6), (0, 4, 5), (0, 4, 6),
     (1, 2, 5), (1, 2, 6), (1, 3, 4), (1, 4, 6), (2, 3, 4), (2, 4, 5)]
    (fun σ ↦ by
      change σ ∈ projectivePlaneP2.faces ↔ _
      rw [projectivePlaneP2_def]; simp)
    (by decide)

end ModelIrreducibility

/-! ### 2. Steinitz–Barnette uniqueness on the $2$-sphere -/

section SteinitzSphere

private lemma card_triple {ι : Type*} [DecidableEq ι] {a b c : ι}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : ({a, b, c} : Finset ι).card = 3 := by
  rw [Finset.card_insert_of_notMem (by simp [hab, hac]),
    Finset.card_insert_of_notMem (by simp [hbc]), Finset.card_singleton]

private lemma exists_cable_of_separating_sphere_half {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hcard5 : 5 ≤ Nat.card ι) {a b c : ι} (hnf : K.IsNonfacialTriangle a b c)
    {VA VB : Set ι} {KA : AbstractSimplicialComplex VA}
    (hKA : KA.IsClosedSurfaceTriangulation)
    (haA : a ∈ VA) (hbA : b ∈ VA) (hcA : c ∈ VA)
    (hVinter : VA ∩ VB = {a, b, c})
    (htri_side : ∀ t : Finset ι, t ∈ K → t.card = 3 → (∀ v ∈ t, v ∈ VA) ∨ (∀ v ∈ t, v ∈ VB))
    (hmemA : ∀ σ : Finset VA, σ ∈ KA ↔ σ.Nonempty ∧
      (σ.image Subtype.val ⊆ {a, b, c} ∨
        ∃ t : Finset ι, t ∈ K ∧ t.card = 3 ∧ σ.image Subtype.val ⊆ t ∧ ∀ v ∈ t, v ∈ VA))
    (hinh : ∀ (x y : VA), x.val ∉ ({a, b, c} : Finset ι) → KA.oneSkeleton.Adj x y →
      ¬ KA.InNonfacialTriangle x y →
        K.oneSkeleton.Adj x.val y.val ∧ ¬ K.InNonfacialTriangle x.val y.val)
    (hstep : 5 ≤ Nat.card VA → ∀ (t : Finset VA), t ∈ KA → t.card = 3 →
      ∃ x y : VA, x ∉ t ∧ KA.oneSkeleton.Adj x y ∧ ¬ KA.InNonfacialTriangle x y) :
    ∃ x y : ι, x ∈ VA ∧ x ∉ ({a, b, c} : Finset ι) ∧
      K.oneSkeleton.Adj x y ∧ ¬ K.InNonfacialTriangle x y := by
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have _ : Finite VA := inferInstance; let _ := Fintype.ofFinite VA
  obtain ⟨hab, hbc, hac, -, -, -, -⟩ := isNonfacialTriangle_iff_not_mem.mp hnf
  have h4 := hKA.four_le_natCard
  by_cases h5 : 5 ≤ Nat.card VA
  · let tC : Finset VA := {⟨a, haA⟩, ⟨b, hbA⟩, ⟨c, hcA⟩}
    have htC_mem : tC ∈ KA := (hmemA tC).mpr ⟨Finset.insert_nonempty _ _, Or.inl (by
      intro z hz; obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
      simp only [tC, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with rfl | rfl | rfl <;> simp)⟩
    have htC_card : tC.card = 3 := card_triple
      (fun h ↦ hab (congrArg Subtype.val h)) (fun h ↦ hac (congrArg Subtype.val h))
      (fun h ↦ hbc (congrArg Subtype.val h))
    obtain ⟨x, y, hxnot, hadjA, hnnfA⟩ := hstep h5 tC htC_mem htC_card
    have hx_abc : x.val ∉ ({a, b, c} : Finset ι) := fun hm ↦ hxnot (by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with h | h | h
      · exact (Subtype.ext h : x = ⟨a, haA⟩) ▸ Finset.mem_insert_self _ _
      · exact (Subtype.ext h : x = ⟨b, hbA⟩) ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
      · exact (Subtype.ext h : x = ⟨c, hcA⟩) ▸
          Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
    obtain ⟨hadjK, hnnfK⟩ := hinh x y hx_abc hadjA hnnfA
    exact ⟨x.val, y.val, x.property, hx_abc, hadjK, hnnfK⟩
  · have hVA4 : Nat.card VA = 4 := by omega
    have hdiff : (VA \ ({a, b, c} : Set ι)).ncard = 1 := by
      have hsub : ({a, b, c} : Set ι) ⊆ VA := fun z hz ↦ by
        rcases hz with rfl | rfl | rfl <;> assumption
      have hu := Set.ncard_sdiff_add_ncard_of_subset hsub (Set.toFinite VA)
      have hc3 : ({a, b, c} : Set ι).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
      rw [← Nat.card_coe_set_eq VA, hVA4, hc3] at hu; omega
    obtain ⟨x, hxVA, hxnotS⟩ :=
      Set.nonempty_of_ncard_ne_zero (by omega : (VA \ ({a, b, c} : Set ι)).ncard ≠ 0)
    have hxnot : x ∉ ({a, b, c} : Finset ι) := by simpa using hxnotS
    have hnb_sub : {w : ι | K.oneSkeleton.Adj x w} ⊆ ({a, b, c} : Set ι) := fun w hxw ↦ by
      have hxw' : K.oneSkeleton.Adj x w := hxw
      obtain ⟨t, htK, hsub, htc⟩ :=
        hK.isSurfaceTriangulation.isPure_two.exists_coface (oneSkeleton_adj.mp hxw').2
      have hxVA' : ∀ u ∈ t, u ∈ VA := (htri_side t htK htc).resolve_right fun hB ↦
        hxnotS (hVinter ▸ Set.mem_inter hxVA (hB x (hsub (by simp))))
      by_contra hwnot
      obtain ⟨z, hz⟩ := Set.ncard_eq_one.mp hdiff
      have hx_eq : x = z := Set.mem_singleton_iff.mp
        (hz ▸ (⟨hxVA, hxnotS⟩ : x ∈ VA \ ({a, b, c} : Set ι)))
      have hw_eq : w = z := Set.mem_singleton_iff.mp
        (hz ▸ (⟨hxVA' w (hsub (by simp)), hwnot⟩ : w ∈ VA \ ({a, b, c} : Set ι)))
      exact hxw'.ne (hx_eq.trans hw_eq.symm)
    have hge3 : 3 ≤ ({w : ι | K.oneSkeleton.Adj x w}).ncard := by
      rw [← show (K.vertexLink x).vertices = {w : ι | K.oneSkeleton.Adj x w} from
        Set.ext fun _ ↦ mem_vertices_vertexLink_iff]
      exact (isInteriorVertex_iff.mp (hK.isInteriorVertex x)).three_le_ncard_vertices
    have hle3 : ({w : ι | K.oneSkeleton.Adj x w}).ncard ≤ 3 := by
      have hc3 : ({a, b, c} : Set ι).ncard = 3 := by
        rw [Set.ncard_insert_of_notMem (by simp [hab, hac]) (Set.toFinite _), Set.ncard_pair hbc]
      exact (Set.ncard_le_ncard hnb_sub (Set.toFinite _)).trans hc3.le
    obtain ⟨y, hxy⟩ := Set.nonempty_of_ncard_ne_zero
      (by omega : ({w : ι | K.oneSkeleton.Adj x w}).ncard ≠ 0)
    have hcab := hK.isCombinatorialCable_of_degree_three hcard5 (by omega) hxy
    exact ⟨x, y, hxVA, hxnot, hxy, fun hnf' ↦ (isCombinatorialCable_iff.mp hcab).2
      ((hK.isCombinatorialRod_iff_inNonfacialTriangle hcard5).mpr hnf')⟩

private lemma exists_cable_avoiding_triangle_aux.{u} :
    ∀ n : ℕ, ∀ {α : Type u} {L : AbstractSimplicialComplex α},
      L.IsClosedSurfaceTriangulation → L.eulerChar = 2 → 5 ≤ Nat.card α → Nat.card α = n →
      ∀ {s : Finset α}, s ∈ L → s.card = 3 →
        ∃ x y : α, x ∉ s ∧ L.oneSkeleton.Adj x y ∧ ¬ L.InNonfacialTriangle x y := by
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro α L hL hLchi hL5 hLn s hsL hsc
    classical
    have _ : Finite α := hL.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite α
    have hex_out : ∃ x₀ : α, x₀ ∉ s := by
      by_contra hall; push Not at hall
      have hu : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
      have hc : s.card = Nat.card α := by rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨x₀, hx₀⟩ := hex_out
    obtain ⟨y₀, hxy₀⟩ := Set.nonempty_of_ncard_ne_zero (by
      have h3 := (isInteriorVertex_iff.mp (hL.isInteriorVertex x₀)).three_le_ncard_vertices
      rw [show (L.vertexLink x₀).vertices = {w : α | L.oneSkeleton.Adj x₀ w} from
        Set.ext fun _ ↦ mem_vertices_vertexLink_iff] at h3; omega :
      ({w : α | L.oneSkeleton.Adj x₀ w}).ncard ≠ 0)
    by_cases hnf0 : L.InNonfacialTriangle x₀ y₀
    · obtain ⟨z₀, hnf⟩ := inNonfacialTriangle_iff.mp hnf0
      have hdisc : ¬ (cutDualGraph L x₀ y₀ z₀).Connected := fun hconn ↦ by
        rcases hL.exists_cap2_or_pinch_of_connected hnf hconn with hle0 | ⟨S, -, hS, hSchi, -⟩
        · omega
        · have := hS.eulerChar_le_two; omega
      obtain ⟨VA, VB, KA, KB, hKA, hKB, haA, hbA, hcA, haB, hbB, hcB, -, hVinter,
        hcardA, hcardB, hchi_sum, htri_side, hmemA, hmemB, hinhA, hinhB⟩ :=
        hL.exists_separating_decomp hnf hdisc
      have hleA := hKA.eulerChar_le_two; have hleB := hKB.eulerChar_le_two
      have hchiA : KA.eulerChar = 2 := by omega
      have hchiB : KB.eulerChar = 2 := by omega
      have hnot_mem_other : ∀ {V₁ V₂ : Set α}, V₁ ∩ V₂ = {x₀, y₀, z₀} →
          (∀ v ∈ s, v ∈ V₂) → ∀ x ∈ V₁, x ∉ ({x₀, y₀, z₀} : Finset α) → x ∉ s :=
        fun hinter hsV₂ x hxV₁ hxnot hxs ↦ by
          have hm : x ∈ ({x₀, y₀, z₀} : Set α) := hinter ▸ Set.mem_inter hxV₁ (hsV₂ x hxs)
          exact hxnot (by simpa using hm)
      rcases htri_side s hsL hsc with hsA | hsB
      · obtain ⟨x, y, hxB, hxnot, hadj, hnnf⟩ := exists_cable_of_separating_sphere_half hL hL5
          hnf hKB haB hbB hcB (Set.inter_comm VB VA ▸ hVinter)
          (fun t htK htc ↦ (htri_side t htK htc).symm) hmemB hinhB
          (fun h5B t' ht' ht'c ↦ ih (Nat.card VB) (by omega) hKB hchiB h5B rfl ht' ht'c)
        exact ⟨x, y, hnot_mem_other (Set.inter_comm VB VA ▸ hVinter) hsA x hxB hxnot, hadj, hnnf⟩
      · obtain ⟨x, y, hxA, hxnot, hadj, hnnf⟩ := exists_cable_of_separating_sphere_half hL hL5
          hnf hKA haA hbA hcA hVinter htri_side hmemA hinhA
          (fun h5A t' ht' ht'c ↦ ih (Nat.card VA) (by omega) hKA hchiA h5A rfl ht' ht'c)
        exact ⟨x, y, hnot_mem_other hVinter hsB x hxA hxnot, hadj, hnnf⟩
    · exact ⟨x₀, y₀, hx₀, hxy₀, hnf0⟩

namespace IsClosedSurfaceTriangulation

/-- Facial-avoiding cable lemma on $S^2$: in any closed surface triangulation `K` with
$\chi(K) = 2$ and at least five vertices, for every $2$-simplex `t` of `K` there exists an edge
`{x, y}` with `x ∉ t` lying in no nonfacial triangle of `K` (hence a combinatorial cable). -/
theorem exists_cable_avoiding_triangle_of_eulerChar_eq_two
    {ι : Type*} {K : AbstractSimplicialComplex ι}
    (hK : K.IsClosedSurfaceTriangulation) (hchi : K.eulerChar = 2) (hcard : 5 ≤ Nat.card ι)
    {t : Finset ι} (htK : t ∈ K) (htc : t.card = 3) :
    ∃ x y : ι, x ∉ t ∧ K.oneSkeleton.Adj x y ∧ ¬ K.InNonfacialTriangle x y :=
  exists_cable_avoiding_triangle_aux (Nat.card ι) hK hchi hcard rfl htK htc

/-- Steinitz–Barnette uniqueness on $S^2$: every combinatorially irreducible closed surface
triangulation with $\chi(K) = 2$ is simplicially equivalent to the tetrahedral sphere $S^2_4$. -/
theorem exists_equiv_sphereTetrahedron_of_irreducible
    {ι : Type*} {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 2) (hirr : K.IsCombinatoriallyIrreducible) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      sphereTetrahedron.toPreAbstractSimplicialComplex) := by
  classical
  have _ : Finite ι := hK.isSurfaceTriangulation.finite; let _ := Fintype.ofFinite ι
  have h4 : Nat.card ι = 4 := by
    have hge := hK.four_le_natCard
    by_contra hne
    have h5 : 5 ≤ Nat.card ι := by omega
    obtain ⟨v₀⟩ := hK.isSurfaceTriangulation.nonempty
    obtain ⟨t, htK, -, htc⟩ :=
      hK.isSurfaceTriangulation.isPure_two.exists_coface (K.singleton_mem v₀)
    obtain ⟨x, y, -, hxy, hnnf⟩ :=
      hK.exists_cable_avoiding_triangle_of_eulerChar_eq_two hchi h5 htK htc
    exact isCombinatoriallyIrreducible_iff.mp hirr x y (isCombinatorialCable_iff.mpr
      ⟨hxy, fun hrod ↦ hnnf ((hK.isCombinatorialRod_iff_inNonfacialTriangle h5).mp hrod)⟩)
  have hf2 : K.faceCount 2 = 4 := by
    have := hK.faceCount_two_eq; rw [faceCount_zero_eq_natCard K, h4, hchi] at this; omega
  have htri_all : ∀ s : Finset ι, s.card = 3 → s ∈ K := by
    have hsub : {s : Finset ι | s ∈ K.toPreAbstractSimplicialComplex ∧ s.card = 3} ⊆
        ↑((Finset.univ : Finset ι).powersetCard 3) := fun s hs ↦
      Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hs.2⟩)
    have heq := Set.eq_of_subset_of_ncard_le hsub (by
      rw [Set.ncard_coe_finset, Finset.card_powersetCard, Finset.card_univ,
        ← Nat.card_eq_fintype_card, h4, ← PreAbstractSimplicialComplex.faceCount_def,
        toPreAbstractSimplicialComplex_faceCount, hf2]; decide) (Set.toFinite _)
    intro s hsc
    exact (heq.symm ▸ Finset.mem_coe.mpr (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, hsc⟩) :
      s ∈ {t : Finset ι | t ∈ K.toPreAbstractSimplicialComplex ∧ t.card = 3}).1
  have hmem_iff : ∀ σ : Finset ι, σ ∈ K ↔ σ.Nonempty ∧ σ ⊂ Finset.univ := fun σ ↦ by
    refine ⟨fun hσ ↦ ⟨(K.isRelLowerSet_faces hσ).1, Finset.ssubset_univ_iff.mpr fun hu ↦ ?_⟩,
      fun ⟨hne, hss⟩ ↦ ?_⟩
    · have hle := hK.isSurfaceTriangulation.isPure_two.card_le hσ
      rw [hu, Finset.card_univ, ← Nat.card_eq_fintype_card, h4] at hle; omega
    · obtain ⟨v, hv⟩ : ∃ v : ι, v ∉ σ := by
        by_contra hall; push Not at hall
        exact (Finset.ssubset_univ_iff.mp hss) (Finset.eq_univ_iff_forall.mpr hall)
      have hcard3 : (Finset.univ.erase v).card = 3 := by
        rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ,
          ← Nat.card_eq_fintype_card, h4]
      exact (K.isRelLowerSet_faces (htri_all _ hcard3)).2
        (fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ hv (h ▸ hx), Finset.mem_univ x⟩) hne
  obtain ⟨e⟩ := (Fintype.card_eq.mp (by rw [← Nat.card_eq_fintype_card, h4, Fintype.card_fin] :
    Fintype.card ι = Fintype.card (Fin 4)))
  refine ⟨⟨e, fun σ ↦ ?_⟩⟩
  rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
    sphereTetrahedron_def, mem_standardSuccSimplexBoundary_iff, hmem_iff, Finset.map_nonempty,
    Finset.ssubset_univ_iff, Finset.ssubset_univ_iff]
  refine and_congr_right fun _ ↦ not_congr ⟨fun h ↦ Finset.eq_univ_iff_forall.mpr fun x ↦ ?_,
    fun h ↦ Finset.eq_univ_iff_forall.mpr fun y ↦ ?_⟩
  · have hm : e x ∈ σ.map e.toEmbedding := h ▸ Finset.mem_univ (e x)
    obtain ⟨z, hz, hzx⟩ := Finset.mem_map.mp hm; exact e.injective hzx ▸ hz
  · exact Finset.mem_map.mpr ⟨e.symm y, h ▸ Finset.mem_univ _, e.apply_symm_apply y⟩

/-! ### 3. Non-separation at $\chi = 1$ and closed-triangulation rigidity -/

/-- In any combinatorially irreducible closed surface triangulation `K` with $\chi(K) = 1$,
cutting along a nonfacial triangle `{a, b, c}` leaves `cutDualGraph K a b c` connected. -/
theorem cutDualGraph_connected_of_eulerChar_eq_one {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (hchi : K.eulerChar = 1) (hirr : K.IsCombinatoriallyIrreducible) {a b c : ι}
    (hnf : K.IsNonfacialTriangle a b c) : (cutDualGraph K a b c).Connected := by
  by_contra hdisc
  have h5 : 5 ≤ Nat.card ι := le_trans (by omega) (hK.six_le_natCard_of_eulerChar_le_one (by omega))
  obtain ⟨VA, VB, KA, KB, hKA, hKB, haA, hbA, hcA, haB, hbB, hcB, -, hVinter,
    -, -, hchi_sum, htri_side, hmemA, hmemB, hinhA, hinhB⟩ :=
    hK.exists_separating_decomp hnf hdisc
  have hleA := hKA.eulerChar_le_two; have hleB := hKB.eulerChar_le_two
  have h2_or : KA.eulerChar = 2 ∨ KB.eulerChar = 2 := by omega
  rcases h2_or with hA2 | hB2
  · obtain ⟨x, y, -, -, hadj, hnnf⟩ := exists_cable_of_separating_sphere_half hK h5 hnf hKA
      haA hbA hcA hVinter htri_side hmemA hinhA
      (fun h5A t' ht' ht'c ↦
        hKA.exists_cable_avoiding_triangle_of_eulerChar_eq_two hA2 h5A ht' ht'c)
    exact isCombinatoriallyIrreducible_iff.mp hirr x y (isCombinatorialCable_iff.mpr
      ⟨hadj, fun hrod ↦ hnnf ((hK.isCombinatorialRod_iff_inNonfacialTriangle h5).mp hrod)⟩)
  · obtain ⟨x, y, -, -, hadj, hnnf⟩ := exists_cable_of_separating_sphere_half hK h5 hnf hKB
      haB hbB hcB (Set.inter_comm VB VA ▸ hVinter)
      (fun t htK htc ↦ (htri_side t htK htc).symm) hmemB hinhB
      (fun h5B t' ht' ht'c ↦
        hKB.exists_cable_avoiding_triangle_of_eulerChar_eq_two hB2 h5B ht' ht'c)
    exact isCombinatoriallyIrreducible_iff.mp hirr x y (isCombinatorialCable_iff.mpr
      ⟨hadj, fun hrod ↦ hnnf ((hK.isCombinatorialRod_iff_inNonfacialTriangle h5).mp hrod)⟩)

/-- Closed-embedding rigidity: an injective vertex map from a closed triangulation
`ofTriangles F hcov` into a closed surface triangulation `K` sending every facet of `F` into `K`
induces a simplicial equivalence. -/
theorem nonempty_simplicialEquiv_ofTriangles_of_injective {n : ℕ} {ι : Type*} [DecidableEq ι]
    {F : Finset (Finset (Fin n))} (hcov : ∀ v : Fin n, ∃ s ∈ F, v ∈ s)
    (hL : (ofTriangles F hcov).IsClosedSurfaceTriangulation) (h3 : ∀ s ∈ F, s.card = 3)
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (g : Fin n → ι) (hg : Function.Injective g) (hmem : ∀ s ∈ F, s.image g ∈ K) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      (ofTriangles F hcov).toPreAbstractSimplicialComplex) := by
  let L := ofTriangles F hcov
  let Img : Set {τ : Finset ι // τ ∈ K.toPreAbstractSimplicialComplex ∧ τ.card = 3} :=
    {τ | ∃ s ∈ F, τ.val = s.image g}
  obtain ⟨v₀⟩ := hL.isSurfaceTriangulation.nonempty
  obtain ⟨s₀, hs₀F, -⟩ := hcov v₀
  have hs₀_card : (s₀.image g).card = 3 := by rw [Finset.card_image_of_injective _ hg, h3 s₀ hs₀F]
  let τ₀ : {τ : Finset ι // τ ∈ K.toPreAbstractSimplicialComplex ∧ τ.card = 3} :=
    ⟨s₀.image g, hmem s₀ hs₀F, hs₀_card⟩
  have hτ₀ : τ₀ ∈ Img := ⟨s₀, hs₀F, rfl⟩
  have hstep : ∀ {τ₁ τ₂ : {τ : Finset ι // τ ∈ K.toPreAbstractSimplicialComplex ∧ τ.card = 3}},
      τ₁ ∈ Img → PreAbstractSimplicialComplex.RidgeAdjacent 2 τ₁.val τ₂.val → τ₂ ∈ Img := by
    rintro τ₁ τ₂ ⟨s₁, hs₁F, hτ₁⟩ hadj
    obtain ⟨hne12, hcard2⟩ := PreAbstractSimplicialComplex.ridgeAdjacent_iff_card_inter.mp hadj
    let eL := s₁.filter fun x ↦ g x ∈ τ₁.val ∩ τ₂.val
    have heL_img : eL.image g = τ₁.val ∩ τ₂.val := by
      ext y; simp only [eL, Finset.mem_image, Finset.mem_filter, Finset.mem_inter]
      refine ⟨?_, fun ⟨hy1, hy2⟩ ↦ ?_⟩
      · rintro ⟨x, ⟨_, hx12⟩, rfl⟩; exact hx12
      · obtain ⟨x, hx1, rfl⟩ := Finset.mem_image.mp (hτ₁ ▸ hy1)
        exact ⟨x, ⟨hx1, hy1, hy2⟩, rfl⟩
    obtain ⟨p, q, hpq, hpq_eq⟩ := Finset.card_eq_two.mp
      (by rw [← Finset.card_image_of_injective _ hg, heL_img, hcard2] : eL.card = 2)
    have hpq_s₁ : ({p, q} : Finset (Fin n)) ⊆ s₁ := hpq_eq ▸ Finset.filter_subset _ s₁
    have hpq_adj : L.oneSkeleton.Adj p q := oneSkeleton_adj.mpr ⟨hpq,
      mem_ofTriangles_iff.mpr ⟨Finset.insert_nonempty p {q}, s₁, hs₁F, hpq_s₁⟩⟩
    obtain ⟨w₁, w₂, hw12, hw1p, hw1q, hw2p, hw2q, hm1, hm2, -⟩ :=
      hL.exists_two_triangles_of_edge hpq_adj
    obtain ⟨_, r₁, hr₁F, hsub1⟩ := mem_ofTriangles_iff.mp hm1
    obtain ⟨_, r₂, hr₂F, hsub2⟩ := mem_ofTriangles_iff.mp hm2
    have hr₁_eq : ({p, q, w₁} : Finset _) = r₁ := Finset.eq_of_subset_of_card_le hsub1
      (by rw [h3 r₁ hr₁F, card_triple hpq hw1p.symm hw1q.symm])
    have hr₂_eq : ({p, q, w₂} : Finset _) = r₂ := Finset.eq_of_subset_of_card_le hsub2
      (by rw [h3 r₂ hr₂F, card_triple hpq hw2p.symm hw2q.symm])
    have hr12_ne : r₁ ≠ r₂ := fun h ↦ by
      have hm : w₁ ∈ ({p, q, w₂} : Finset _) := hr₂_eq.symm ▸ h ▸ hr₁_eq ▸ by simp
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl <;> [exact hw1p rfl; exact hw1q rfl; exact hw12 rfl]
    obtain ⟨s₂, hs₂F, hs₂_ne, hpq_s₂⟩ : ∃ s₂ ∈ F, s₂ ≠ s₁ ∧ ({p, q} : Finset _) ⊆ s₂ :=
      if h1 : r₁ = s₁ then
        ⟨r₂, hr₂F, h1 ▸ hr12_ne.symm, hr₂_eq ▸ by simp [Finset.insert_subset_iff]⟩
      else ⟨r₁, hr₁F, h1, hr₁_eq ▸ by simp [Finset.insert_subset_iff]⟩
    have hg_pq : ({g p, g q} : Finset ι) = τ₁.val ∩ τ₂.val := by
      rw [← heL_img, hpq_eq, Finset.image_insert, Finset.image_singleton]
    have hg_adj : K.oneSkeleton.Adj (g p) (g q) := oneSkeleton_adj.mpr ⟨hg.ne hpq,
      (K.isRelLowerSet_faces τ₁.property.1).2 (hg_pq.trans_subset Finset.inter_subset_left)
        (Finset.insert_nonempty _ _)⟩
    obtain ⟨u₁, u₂, -, -, -, -, -, -, -, hall_K⟩ := hK.exists_two_triangles_of_edge hg_adj
    have hsub_s₂ : ({g p, g q} : Finset ι) ⊆ s₂.image g := by
      simpa [Finset.image_insert] using Finset.image_subset_image (f := g) hpq_s₂
    have hs₂_card : (s₂.image g).card = 3 := by rw [Finset.card_image_of_injective _ hg, h3 s₂ hs₂F]
    have hs₂_ne_τ₁ : s₂.image g ≠ τ₁.val := fun h ↦
      hs₂_ne (Finset.image_injective hg (h.trans hτ₁))
    have h1 := hall_K τ₁.val τ₁.property.1 τ₁.property.2
      (hg_pq.trans_subset Finset.inter_subset_left)
    have h2 := hall_K τ₂.val τ₂.property.1 τ₂.property.2
      (hg_pq.trans_subset Finset.inter_subset_right)
    have h3' := hall_K (s₂.image g) (hmem s₂ hs₂F) hs₂_card hsub_s₂
    refine ⟨s₂, hs₂F, ?_⟩
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3' with h3' | h3' <;> first
      | exact (hne12 (h1.trans h2.symm)).elim
      | exact (hs₂_ne_τ₁ (h3'.trans h1.symm)).elim
      | exact h2.trans h3'.symm
  have hall_Img : ∀ τ : {τ : Finset ι // τ ∈ K.toPreAbstractSimplicialComplex ∧ τ.card = 3},
      τ ∈ Img := fun τ ↦
    ((PreAbstractSimplicialComplex.isPseudomanifold_iff.mp
      (isPseudomanifold_iff.mp hK.isSurfaceTriangulation.isPseudomanifold_two)).2 τ₀ τ).rec
      hτ₀ fun _ h ih ↦ hstep ih h
  have hsurj : Function.Surjective g := fun y ↦ by
    obtain ⟨t, htK, hyt, htc⟩ :=
      hK.isSurfaceTriangulation.isPure_two.exists_coface (K.singleton_mem y)
    obtain ⟨s, -, hts⟩ := hall_Img ⟨t, htK, htc⟩
    have hy_img : y ∈ s.image g := by
      rw [← hts]; exact hyt (Finset.mem_singleton_self y)
    obtain ⟨x, -, hxy⟩ := Finset.mem_image.mp hy_img
    exact ⟨x, hxy⟩
  let e : Fin n ≃ ι := Equiv.ofBijective g ⟨hg, hsurj⟩
  refine ⟨⟨e.symm, fun σ ↦ ?_⟩⟩
  rw [mem_toPreAbstractSimplicialComplex, mem_toPreAbstractSimplicialComplex,
    mem_ofTriangles_iff, Finset.map_nonempty]
  constructor
  · rintro ⟨hne, s, hsF, hsub⟩
    refine (K.isRelLowerSet_faces (hmem s hsF)).2 (fun y hy ↦ ?_) hne
    exact Finset.mem_image.mpr
      ⟨e.symm y, hsub (Finset.mem_map_of_mem e.symm.toEmbedding hy), e.apply_symm_apply y⟩
  · intro hσ
    refine ⟨(K.isRelLowerSet_faces hσ).1, ?_⟩
    obtain ⟨t, htK, hσt, htc⟩ := hK.isSurfaceTriangulation.isPure_two.exists_coface hσ
    obtain ⟨s, hsF, hts⟩ := hall_Img ⟨t, htK, htc⟩
    refine ⟨s, hsF, fun x hx ↦ ?_⟩
    obtain ⟨y, hyσ, rfl⟩ := Finset.mem_map.mp hx
    have hy_img : y ∈ s.image g := by rw [← hts]; exact hσt hyσ
    obtain ⟨z, hzs, hzy⟩ := Finset.mem_image.mp hy_img
    have hze : z = e.symm y := e.injective ((show e z = g z from rfl).trans
      (hzy.trans (e.apply_symm_apply y).symm))
    exact hze ▸ hzs

/-- Recognition criterion for $P_1$: an injective map `g : Fin 6 → ι` sending the ten facets of
`projectivePlaneP1` into a closed surface triangulation `K` induces a simplicial equivalence
`K ≃ P_1`. -/
theorem nonempty_equiv_projectivePlaneP1_of_injective {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (g : Fin 6 → ι) (hg : Function.Injective g)
    (h013 : ({g 0, g 1, g 3} : Finset ι) ∈ K) (h014 : ({g 0, g 1, g 4} : Finset ι) ∈ K)
    (h023 : ({g 0, g 2, g 3} : Finset ι) ∈ K) (h025 : ({g 0, g 2, g 5} : Finset ι) ∈ K)
    (h045 : ({g 0, g 4, g 5} : Finset ι) ∈ K) (h124 : ({g 1, g 2, g 4} : Finset ι) ∈ K)
    (h125 : ({g 1, g 2, g 5} : Finset ι) ∈ K) (h135 : ({g 1, g 3, g 5} : Finset ι) ∈ K)
    (h234 : ({g 2, g 3, g 4} : Finset ι) ∈ K) (h345 : ({g 3, g 4, g 5} : Finset ι) ∈ K) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP1.toPreAbstractSimplicialComplex) := by
  let F1 : Finset (Finset (Fin 6)) :=
    {{0, 1, 3}, {0, 1, 4}, {0, 2, 3}, {0, 2, 5}, {0, 4, 5},
     {1, 2, 4}, {1, 2, 5}, {1, 3, 5}, {2, 3, 4}, {3, 4, 5}}
  have hcov1 : ∀ v : Fin 6, ∃ s ∈ F1, v ∈ s := fun v ↦ by fin_cases v <;> simp [F1]
  have heq : ofTriangles F1 hcov1 = projectivePlaneP1 := by
    ext σ; rw [ofTriangles_def, projectivePlaneP1_def]
  have hp1 :=
    (isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP1).1
  have h3 : ∀ s ∈ F1, s.card = 3 := fun s hs ↦ by
    dsimp only [F1] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact card_triple (by decide) (by decide) (by decide)
  rw [← heq]
  refine nonempty_simplicialEquiv_ofTriangles_of_injective hcov1 (heq.symm ▸ hp1) h3 hK g hg
    fun s hs ↦ ?_
  dsimp only [F1] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.image_insert, Finset.image_singleton]
  exacts [h013, h014, h023, h025, h045, h124, h125, h135, h234, h345]

/-- Recognition criterion for $P_2$: an injective map `g : Fin 7 → ι` sending the twelve facets of
`projectivePlaneP2` into a closed surface triangulation `K` induces a simplicial equivalence
`K ≃ P_2`. -/
theorem nonempty_equiv_projectivePlaneP2_of_injective {ι : Type*} [DecidableEq ι]
    {K : AbstractSimplicialComplex ι} (hK : K.IsClosedSurfaceTriangulation)
    (g : Fin 7 → ι) (hg : Function.Injective g)
    (h013 : ({g 0, g 1, g 3} : Finset ι) ∈ K) (h015 : ({g 0, g 1, g 5} : Finset ι) ∈ K)
    (h023 : ({g 0, g 2, g 3} : Finset ι) ∈ K) (h026 : ({g 0, g 2, g 6} : Finset ι) ∈ K)
    (h045 : ({g 0, g 4, g 5} : Finset ι) ∈ K) (h046 : ({g 0, g 4, g 6} : Finset ι) ∈ K)
    (h125 : ({g 1, g 2, g 5} : Finset ι) ∈ K) (h126 : ({g 1, g 2, g 6} : Finset ι) ∈ K)
    (h134 : ({g 1, g 3, g 4} : Finset ι) ∈ K) (h146 : ({g 1, g 4, g 6} : Finset ι) ∈ K)
    (h234 : ({g 2, g 3, g 4} : Finset ι) ∈ K) (h245 : ({g 2, g 4, g 5} : Finset ι) ∈ K) :
    Nonempty (K.toPreAbstractSimplicialComplex.SimplicialEquiv
      projectivePlaneP2.toPreAbstractSimplicialComplex) := by
  let F2 : Finset (Finset (Fin 7)) :=
    {{0, 1, 3}, {0, 1, 5}, {0, 2, 3}, {0, 2, 6}, {0, 4, 5}, {0, 4, 6},
     {1, 2, 5}, {1, 2, 6}, {1, 3, 4}, {1, 4, 6}, {2, 3, 4}, {2, 4, 5}}
  have hcov2 : ∀ v : Fin 7, ∃ s ∈ F2, v ∈ s := fun v ↦ by fin_cases v <;> simp [F2]
  have heq : ofTriangles F2 hcov2 = projectivePlaneP2 := by
    ext σ; rw [ofTriangles_def, projectivePlaneP2_def]
  have hp2 :=
    (isProjectivePlaneTriangulation_iff.mp isProjectivePlaneTriangulation_projectivePlaneP2).1
  have h3 : ∀ s ∈ F2, s.card = 3 := fun s hs ↦ by
    dsimp only [F2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact card_triple (by decide) (by decide) (by decide)
  rw [← heq]
  refine nonempty_simplicialEquiv_ofTriangles_of_injective hcov2 (heq.symm ▸ hp2) h3 hK g hg
    fun s hs ↦ ?_
  dsimp only [F2] at hs; simp only [Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [Finset.image_insert, Finset.image_singleton]
  exacts [h013, h015, h023, h026, h045, h046, h125, h126, h134, h146, h234, h245]

end IsClosedSurfaceTriangulation

end SteinitzSphere

end AbstractSimplicialComplex
