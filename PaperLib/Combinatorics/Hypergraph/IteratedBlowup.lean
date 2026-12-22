module

public import PaperLib.Combinatorics.Hypergraph.CodegreeSquared
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Iterated Blow-Ups, Vertex Links, and Non-Monochromatic `co2` Lower Bounds

This module develops iterated blow-ups, vertex link obstructions, and non-monochromatic `k`-partite
codegree-squared density lower bounds for `3`-uniform hypergraphs on `TauCeti.UniformHypergraph`:

1. **Iterated blow-ups**: `iterBlowup`, exact edge-count and `co2` recursions
   (`card_edges_iterBlowup_succ`, `co2_iterBlowup_succ`), and closed-form asymptotic densities
   (`tendsto_edgeDensity_iterBlowup`, `tendsto_co2Density_iterBlowup`).
2. **Vertex link graphs**: `vertexLink`, link clique-freeness preservation under iterated blow-up
   (`cliqueFree_vertexLink_iterBlowup`), and the link-clique obstruction to embeddings
   (`not_embeds_of_vertexLink_cliqueFree`).
3. **Non-monochromatic `k`-partite `co2` lower bounds**: exact `co2` formula
   (`co2_nonMonoPartite_mul`), asymptotic `co2` density (`tendsto_co2Density_nonMonoPartite`), and
   the `K_s^{(3)}` codegree-squared Turán density lower bound
   (`one_sub_le_singleCo2TuranDensity_complete`).
4. **Non-vacuity and separation witnesses**: concrete vertex-link witnesses on `Fin 4` and the
   `5 / 8 ≤ σ(K_5^{(3)})` separation witness
   (`five_eighths_le_singleCo2TuranDensity_complete_three_five`).

## Main declarations

- `TauCeti.UniformHypergraph.iterBlowup`, `iterBlowup_zero`, `card_edges_iterBlowup_succ`,
  `co2_iterBlowup_succ`, `tendsto_edgeDensity_iterBlowup`, `tendsto_co2Density_iterBlowup`
- `TauCeti.UniformHypergraph.vertexLink`, `cliqueFree_vertexLink_iterBlowup`,
  `not_embeds_of_vertexLink_cliqueFree`
- `TauCeti.UniformHypergraph.co2_nonMonoPartite_mul`, `tendsto_co2Density_nonMonoPartite`,
  `one_sub_le_singleCo2TuranDensity_complete`,
  `five_eighths_le_singleCo2TuranDensity_complete_three_five`
- `TauCeti.UniformHypergraph.exists_vertexLink_isNClique_complete_fin4`,
  `cliqueFree_vertexLink_empty_fin4`
-/

public section

open Finset Filter

namespace TauCeti.UniformHypergraph

/-! ### Iterated blow-ups -/

section IteratedBlowup

private def consHead {m k : ℕ} (a : Fin m) (t : Fin k → Fin m) : Fin (k + 1) → Fin m :=
  Fin.cons (α := fun _ ↦ Fin m) a t

private lemma consHead_zero {m k : ℕ} (a : Fin m) (t : Fin k → Fin m) : consHead a t 0 = a := rfl

private lemma consHead_eta {m k : ℕ} (x : Fin (k + 1) → Fin m) :
    consHead (x 0) (fun j ↦ x j.succ) = x := by
  funext l; cases l using Fin.cases <;> rfl

private lemma consHead_inj {m k : ℕ} {a₁ a₂ : Fin m} {t₁ t₂ : Fin k → Fin m}
    (h : consHead a₁ t₁ = consHead a₂ t₂) : a₁ = a₂ ∧ t₁ = t₂ :=
  ⟨congrFun h 0, funext fun j ↦ congrFun h j.succ⟩

private lemma image_consHead_tail {m k : ℕ} (a : Fin m) (s : Finset (Fin k → Fin m)) :
    (s.image (consHead a)).image (fun x j ↦ x j.succ) = s := by
  ext u; simp only [image_image, mem_image]
  exact ⟨fun ⟨v, hv, hvu⟩ ↦ (funext fun j ↦ congrFun hvu j) ▸ hv,
    fun hu ↦ ⟨u, hu, rfl⟩⟩

private lemma image_consHead_eq_iff {m k : ℕ} {a₁ a₂ : Fin m} {s₁ s₂ : Finset (Fin k → Fin m)}
    (hs₁ : s₁.Nonempty) (hEq : s₁.image (consHead a₁) = s₂.image (consHead a₂)) :
    a₁ = a₂ ∧ s₁ = s₂ := by
  rcases hs₁ with ⟨u₀, hu₀⟩
  rcases mem_image.mp (hEq ▸ mem_image_of_mem _ hu₀) with ⟨v₀, _, hv₀⟩
  have ha : a₁ = a₂ := (consHead_inj hv₀).1.symm
  subst ha
  have hs : s₁ = s₂ := by
    rw [← image_consHead_tail a₁ s₁, ← image_consHead_tail a₁ s₂, hEq]
  exact ⟨rfl, hs⟩

/-- The **`k`-th iterated blow-up** of a `3`-uniform hypergraph `B` on `Fin m`: vertices are
`k`-tuples `Fin k → Fin m`, and a `3`-subset `e` is an edge iff there is a coordinate `i : Fin k`
such that all elements of `e` agree on every `j < i` and `e.image (· i) ∈ B.edges`. -/
def iterBlowup {m : ℕ} (B : UniformHypergraph 3 (Fin m)) (k : ℕ) :
    UniformHypergraph 3 (Fin k → Fin m) where
  edges := (univ : Finset (Fin k → Fin m)).powersetCard 3 |>.filter fun e ↦
    ∃ i : Fin k, (∀ j : Fin k, j < i → ∀ x ∈ e, ∀ y ∈ e, x j = y j) ∧ e.image (· i) ∈ B.edges
  edge_card _ he := (mem_powersetCard.mp (mem_filter.mp he).1).2

/-- Definitional unfolding of `iterBlowup B k`. -/
lemma iterBlowup_def {m : ℕ} (B : UniformHypergraph 3 (Fin m)) (k : ℕ) :
    iterBlowup B k = ⟨(univ : Finset (Fin k → Fin m)).powersetCard 3 |>.filter fun e ↦
      ∃ i : Fin k, (∀ j : Fin k, j < i → ∀ x ∈ e, ∀ y ∈ e, x j = y j) ∧ e.image (· i) ∈ B.edges,
      fun _ he ↦ (mem_powersetCard.mp (mem_filter.mp he).1).2⟩ := by rfl

/-- Membership characterization for edges of `iterBlowup B k`. -/
@[simp, grind =] lemma mem_edges_iterBlowup_iff {m k : ℕ} {B : UniformHypergraph 3 (Fin m)}
    {e : Finset (Fin k → Fin m)} :
    e ∈ (iterBlowup B k).edges ↔ #e = 3 ∧
      ∃ i : Fin k, (∀ j : Fin k, j < i → ∀ x ∈ e, ∀ y ∈ e, x j = y j) ∧
        e.image (· i) ∈ B.edges := by
  rw [iterBlowup_def]; simp [mem_powersetCard]

/-- The `0`-th iterated blow-up of any `3`-uniform hypergraph is empty. -/
@[simp, grind =] theorem iterBlowup_zero {m : ℕ} (B : UniformHypergraph 3 (Fin m)) :
    iterBlowup B 0 = empty 3 (Fin 0 → Fin m) := by
  ext e; simp only [mem_edges_iterBlowup_iff, edges_empty, notMem_empty, iff_false, not_and]
  rintro _ ⟨i, _⟩; exact Fin.elim0 i

private lemma mem_edges_iterBlowup_succ_iff {m k : ℕ} {B : UniformHypergraph 3 (Fin m)}
    {e : Finset (Fin (k + 1) → Fin m)} :
    e ∈ (iterBlowup B (k + 1)).edges ↔
      (#e = 3 ∧ e.image (· 0) ∈ B.edges) ∨
      ((∀ x ∈ e, ∀ y ∈ e, x 0 = y 0) ∧
        e.image (fun x j ↦ x j.succ) ∈ (iterBlowup B k).edges) := by
  rw [mem_edges_iterBlowup_iff, mem_edges_iterBlowup_iff]
  constructor
  · rintro ⟨he3, i, hagree, himg⟩
    cases i using Fin.cases with
    | zero => exact Or.inl ⟨he3, himg⟩
    | succ j =>
      have h0 : ∀ x ∈ e, ∀ y ∈ e, x 0 = y 0 := hagree 0 (Fin.succ_pos j)
      have hinj : Set.InjOn (fun (x : Fin (k + 1) → Fin m) (l : Fin k) ↦ x l.succ) e :=
        fun x hx y hy hEq ↦ by
          funext l; cases l using Fin.cases with
          | zero => exact h0 x hx y hy
          | succ l' => exact congrFun hEq l'
      refine Or.inr ⟨h0, by rw [card_image_of_injOn hinj, he3], j, ?_, by rwa [image_image]⟩
      intro r hr u hu v hv
      rcases mem_image.mp hu with ⟨x, hx, rfl⟩; rcases mem_image.mp hv with ⟨y, hy, rfl⟩
      exact hagree r.succ (Fin.succ_lt_succ_iff.mpr hr) x hx y hy
  · rintro (⟨he3, himg0⟩ | ⟨h0, hcard, j, hagree, himg⟩)
    · exact ⟨he3, 0, fun j hj ↦ absurd hj (Fin.not_lt_zero j), himg0⟩
    · have hinj : Set.InjOn (fun (x : Fin (k + 1) → Fin m) (l : Fin k) ↦ x l.succ) e :=
        fun x hx y hy hEq ↦ by
          funext l; cases l using Fin.cases with
          | zero => exact h0 x hx y hy
          | succ l' => exact congrFun hEq l'
      have he3 : #e = 3 := by rwa [card_image_of_injOn hinj] at hcard
      refine ⟨he3, j.succ, fun r hr x hx y hy ↦ ?_, by rw [image_image] at himg; exact himg⟩
      cases r using Fin.cases with
      | zero => exact h0 x hx y hy
      | succ r' =>
          exact hagree r' (Fin.succ_lt_succ_iff.mp hr) _ (mem_image_of_mem _ hx) _
            (mem_image_of_mem _ hy)

private lemma iterBlowup_succ_crossing_disjoint_internal {m k : ℕ}
    (B : UniformHypergraph 3 (Fin m)) :
    Disjoint
      ((iterBlowup B (k + 1)).edges.filter fun e ↦ e.image (· 0) ∈ B.edges)
      ((iterBlowup B (k + 1)).edges.filter fun e ↦ ∀ x ∈ e, ∀ y ∈ e, x 0 = y 0) := by
  rw [disjoint_left]; intro e he1 he2
  have hcard3 : #(e.image (· 0)) = 3 := B.edge_card _ (mem_filter.mp he1).2
  have he3 : #e = 3 := (iterBlowup B (k + 1)).edge_card e (mem_filter.mp he1).1
  rcases Finset.card_pos.mp (by omega : 0 < #e) with ⟨x₀, hx₀⟩
  have hle1 : #(e.image (· 0)) ≤ 1 :=
    (card_le_card (t := {x₀ 0}) fun a ha ↦ by
      rcases mem_image.mp ha with ⟨x, hx, rfl⟩
      exact mem_singleton.mpr ((mem_filter.mp he2).2 x hx x₀ hx₀)).trans (by simp)
  omega

/-- Exact edge-count recursion for the iterated blow-up:
`#(iterBlowup B (k + 1)).edges = #B.edges * (m ^ k) ^ 3 + m * #(iterBlowup B k).edges`. -/
theorem card_edges_iterBlowup_succ {m : ℕ} (B : UniformHypergraph 3 (Fin m)) (k : ℕ) :
    #(iterBlowup B (k + 1)).edges = #B.edges * (m ^ k) ^ 3 + m * #(iterBlowup B k).edges := by
  let Ecross := (iterBlowup B (k + 1)).edges.filter fun e ↦ e.image (· 0) ∈ B.edges
  let Eint := (iterBlowup B (k + 1)).edges.filter fun e ↦ ∀ x ∈ e, ∀ y ∈ e, x 0 = y 0
  have hunion : (iterBlowup B (k + 1)).edges = Ecross ∪ Eint := by
    ext e; simp only [Ecross, Eint, mem_union, mem_filter]
    exact ⟨fun he ↦ (mem_edges_iterBlowup_succ_iff.mp he).elim
        (fun h ↦ Or.inl ⟨he, h.2⟩) (fun h ↦ Or.inr ⟨he, h.1⟩),
      fun h ↦ h.elim And.left And.left⟩
  have hcross : #Ecross = #B.edges * (m ^ k) ^ 3 := by
    rw [card_eq_sum_card_fiberwise (s := Ecross) (f := fun e ↦ e.image (· 0))
      (t := B.edges) (fun e he ↦ (mem_filter.mp he).2)]
    have hfib : ∀ f ∈ B.edges, #{e ∈ Ecross | e.image (· 0) = f} = (m ^ k) ^ 3 := fun f hf ↦ by
      have hf3 : #f = 3 := B.edge_card f hf
      have hbij : Fintype.card (↥f → (Fin k → Fin m)) = #{e ∈ Ecross | e.image (· 0) = f} := by
        rw [← card_univ]
        refine card_bij (fun (g : ↥f → (Fin k → Fin m)) _ ↦
            f.attach.image fun a ↦ consHead a.val (g a)) ?_ ?_ ?_
        · intro g _
          have hinj : Function.Injective (fun a : ↥f ↦ consHead a.val (g a)) :=
            fun _ _ hEq ↦ Subtype.ext (consHead_inj hEq).1
          have himg : (f.attach.image fun a ↦ consHead a.val (g a)).image (· 0) = f := by
            ext a; simp only [mem_image, mem_attach, true_and, Subtype.exists]
            exact ⟨fun ⟨_, ⟨b, hb, rfl⟩, hba⟩ ↦ hba ▸ hb,
              fun ha ↦ ⟨consHead a (g ⟨a, ha⟩), ⟨a, ha, rfl⟩, rfl⟩⟩
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_edges_iterBlowup_succ_iff.mpr
            (Or.inl ⟨by rw [card_image_of_injective _ hinj, card_attach, hf3], himg.symm ▸ hf⟩),
            himg.symm ▸ hf⟩, himg⟩
        · intro g₁ _ g₂ _ hEq; funext a j
          rcases mem_image.mp (hEq ▸ mem_image_of_mem _ (mem_attach f a)) with ⟨b, _, hba⟩
          have hab : b = a := Subtype.ext (consHead_inj hba).1
          subst hab; exact (congrFun (consHead_inj hba).2 j).symm
        · intro e he
          have heE := (mem_filter.mp (mem_filter.mp he).1).1
          have himg := (mem_filter.mp he).2
          have hinj : Set.InjOn (fun x : Fin (k + 1) → Fin m ↦ x 0) e :=
            Finset.injOn_of_card_image_eq
              (by rw [himg, hf3, (iterBlowup B (k + 1)).edge_card e heE])
          have hex : ∀ a : ↥f, ∃ x ∈ e, x 0 = a.val := fun a ↦ mem_image.mp (himg.symm ▸ a.property)
          let g : ↥f → (Fin k → Fin m) := fun a j ↦ (hex a).choose j.succ
          refine ⟨g, mem_univ g, ?_⟩
          ext x; simp only [mem_image, mem_attach, true_and]
          have hce : ∀ a : ↥f, consHead a.val (g a) = (hex a).choose := fun a ↦ by
            funext l; cases l using Fin.cases with
            | zero => exact (hex a).choose_spec.2.symm
            | succ j => rfl
          refine ⟨fun ⟨a, hax⟩ ↦ hax ▸ (hce a) ▸ (hex a).choose_spec.1, fun hx ↦ ?_⟩
          let a : ↥f := ⟨x 0, himg ▸ mem_image_of_mem _ hx⟩
          have hax : (hex a).choose = x := hinj (hex a).choose_spec.1 hx (hex a).choose_spec.2
          have hga : g a = fun j ↦ x j.succ := funext fun j ↦ congrFun hax j.succ
          exact ⟨a, by rw [hga]; exact consHead_eta x⟩
      rw [← hbij, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, hf3]
    rw [sum_congr rfl hfib, sum_const, smul_eq_mul]
  have hint : #Eint = m * #(iterBlowup B k).edges := by
    have hbij : #(univ ×ˢ (iterBlowup B k).edges : Finset (Fin m × Finset (Fin k → Fin m))) =
        #Eint := by
      refine card_bij (fun p _ ↦ p.2.image (consHead p.1)) ?_ ?_ ?_
      · intro p hp
        have h0 : ∀ x ∈ p.2.image (consHead p.1), ∀ y ∈ p.2.image (consHead p.1), x 0 = y 0 :=
          fun x hx y hy ↦ by
            rcases mem_image.mp hx with ⟨_, _, rfl⟩; rcases mem_image.mp hy with ⟨_, _, rfl⟩; rfl
        exact mem_filter.mpr ⟨mem_edges_iterBlowup_succ_iff.mpr
          (Or.inr ⟨h0, by rw [image_consHead_tail]; exact (mem_product.mp hp).2⟩), h0⟩
      · intro p₁ hp₁ p₂ _ hEq
        have hc1 : #p₁.2 = 3 := (iterBlowup B k).edge_card _ (mem_product.mp hp₁).2
        rcases image_consHead_eq_iff (Finset.card_pos.mp (by omega)) hEq with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      · intro e he
        rcases mem_filter.mp he with ⟨heE, h0⟩
        rcases mem_edges_iterBlowup_succ_iff.mp heE with ⟨_, himg0⟩ | ⟨_, htail⟩
        · exact absurd he (disjoint_left.mp (iterBlowup_succ_crossing_disjoint_internal B)
            (mem_filter.mpr ⟨heE, himg0⟩))
        · have he3 : #e = 3 := (iterBlowup B (k + 1)).edge_card e heE
          rcases Finset.card_pos.mp (by omega : 0 < #e) with ⟨x₀, hx₀⟩
          refine ⟨(x₀ 0, e.image (fun x j ↦ x j.succ)), mem_product.mpr ⟨mem_univ _, htail⟩, ?_⟩
          ext x; simp only [image_image, mem_image]
          exact ⟨fun ⟨y, hy, hyx⟩ ↦ hyx ▸ ((h0 x₀ hx₀ y hy).symm ▸ consHead_eta y) ▸ hy,
            fun hx ↦ ⟨x, hx, by rw [h0 x₀ hx₀ x hx]; exact consHead_eta x⟩⟩
    rw [← hbij, card_product, card_univ, Fintype.card_fin]
  rw [hunion, card_union_of_disjoint (iterBlowup_succ_crossing_disjoint_internal B), hcross, hint]

private lemma codegree_iterBlowup_succ_ne {m k : ℕ} (B : UniformHypergraph 3 (Fin m))
    {x y : Fin (k + 1) → Fin m} (hxy0 : x 0 ≠ y 0) :
    (iterBlowup B (k + 1)).codegree {x, y} = B.codegree {x 0, y 0} * m ^ k := by
  have hxy : x ≠ y := fun h ↦ hxy0 (congrFun h 0)
  rw [codegree_def, codegree_def]
  let C : Finset (Fin m) :=
    univ.filter fun c ↦ c ≠ x 0 ∧ c ≠ y 0 ∧ ({x 0, y 0, c} : Finset _) ∈ B.edges
  have hC : #C = #(B.edges.filter ({x 0, y 0} ⊆ ·)) := by
    refine card_bij (fun c _ ↦ ({x 0, y 0, c} : Finset (Fin m)))
      (fun c hc ↦ mem_filter.mpr ⟨(mem_filter.mp hc).2.2.2, by
        intro a ha; simp only [mem_insert, mem_singleton] at ha ⊢; tauto⟩)
      (fun c₁ hc₁ c₂ _ hEq ↦ by
        have h1 := (mem_filter.mp hc₁).2
        have hmem : c₁ ∈ ({x 0, y 0, c₂} : Finset (Fin m)) := hEq ▸ (by simp)
        simp only [mem_insert, mem_singleton] at hmem; tauto)
      (fun f hf ↦ by
        rcases mem_filter.mp hf with ⟨hfB, hsub⟩
        rcases card_eq_one.mp (by rw [card_sdiff_of_subset hsub, B.edge_card f hfB, card_pair hxy0])
          with ⟨c, hc⟩
        have hcnot := (Finset.mem_sdiff.mp (hc ▸ mem_singleton_self c)).2
        have hfeq : ({x 0, y 0, c} : Finset (Fin m)) = f := by
          rw [← sdiff_union_of_subset hsub, hc]; ext a; simp [or_comm]
        exact ⟨c, mem_filter.mpr ⟨mem_univ c, fun h ↦ hcnot (by simp [h]),
          fun h ↦ hcnot (by simp [h]), hfeq.symm ▸ hfB⟩, hfeq⟩)
  have hbij : #(C ×ˢ (univ : Finset (Fin k → Fin m))) =
      #((iterBlowup B (k + 1)).edges.filter ({x, y} ⊆ ·)) := by
    refine card_bij (fun p _ ↦ ({x, y, consHead p.1 p.2} : Finset (Fin (k + 1) → Fin m))) ?_ ?_ ?_
    · intro p hp
      rcases (mem_filter.mp (mem_product.mp hp).1).2 with ⟨hcx, hcy, hfB⟩
      have hzx : consHead p.1 p.2 ≠ x := fun h ↦ hcx (congrFun h 0)
      have hzy : consHead p.1 p.2 ≠ y := fun h ↦ hcy (congrFun h 0)
      have he3 : #({x, y, consHead p.1 p.2} : Finset (Fin (k + 1) → Fin m)) = 3 := by
        rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
      have himg : ({x, y, consHead p.1 p.2} : Finset (Fin (k + 1) → Fin m)).image (· 0) =
          {x 0, y 0, p.1} := by simp [consHead_zero]
      exact mem_filter.mpr ⟨mem_edges_iterBlowup_succ_iff.mpr (Or.inl ⟨he3, himg.symm ▸ hfB⟩),
        fun z hz ↦ by simp only [mem_insert, mem_singleton] at hz ⊢; tauto⟩
    · intro p₁ hp₁ p₂ _ hEq
      rcases (mem_filter.mp (mem_product.mp hp₁).1).2 with ⟨hcx, hcy, _⟩
      have hmem : consHead p₁.1 p₁.2 ∈ ({x, y, consHead p₂.1 p₂.2} : Finset _) := hEq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hmem
      rcases hmem with h | h | h
      · exact absurd (congrFun h 0) hcx
      · exact absurd (congrFun h 0) hcy
      · exact Prod.ext (consHead_inj h).1 (consHead_inj h).2
    · intro e he
      rcases mem_filter.mp he with ⟨heE, hsub⟩
      rcases card_eq_one.mp
        (by rw [card_sdiff_of_subset hsub, (iterBlowup B (k + 1)).edge_card e heE, card_pair hxy])
        with ⟨z, hz⟩
      have heeq : ({x, y, z} : Finset (Fin (k + 1) → Fin m)) = e := by
        rw [← sdiff_union_of_subset hsub, hz]; ext w; simp [or_comm]
      rcases mem_edges_iterBlowup_succ_iff.mp heE with ⟨_, himg⟩ | ⟨h0, _⟩
      · have himg' : ({x 0, y 0, z 0} : Finset (Fin m)) ∈ B.edges := by simpa [← heeq] using himg
        have hcard3 : #({x 0, y 0, z 0} : Finset (Fin m)) = 3 := B.edge_card _ himg'
        have hzx0 : z 0 ≠ x 0 := fun h ↦ by
          have : #({x 0, y 0, z 0} : Finset (Fin m)) ≤ 2 := by
            rw [h, insert_comm (x 0) (y 0)]; simpa using card_le_two (a := y 0) (b := x 0)
          omega
        have hzy0 : z 0 ≠ y 0 := fun h ↦ by
          have : #({x 0, y 0, z 0} : Finset (Fin m)) ≤ 2 := by
            rw [h]; simpa using card_le_two (a := x 0) (b := y 0)
          omega
        exact ⟨(z 0, fun j ↦ z j.succ),
          mem_product.mpr ⟨mem_filter.mpr ⟨mem_univ _, hzx0, hzy0, himg'⟩, mem_univ _⟩,
          by rw [consHead_eta, heeq]⟩
      · exact absurd (h0 x (hsub (mem_insert_self _ _)) y (hsub (by simp))) hxy0
  rw [← hbij, card_product, hC, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin]

private lemma codegree_iterBlowup_succ_eq {m k : ℕ} (B : UniformHypergraph 3 (Fin m))
    {x y : Fin (k + 1) → Fin m} (hxy : x ≠ y) (hxy0 : x 0 = y 0) :
    (iterBlowup B (k + 1)).codegree {x, y} =
      (iterBlowup B k).codegree {fun j ↦ x j.succ, fun j ↦ y j.succ} := by
  rw [codegree_def, codegree_def]
  symm
  refine card_bij (fun f _ ↦ f.image (consHead (x 0))) ?_ ?_ ?_
  · intro f hf
    rcases mem_filter.mp hf with ⟨hfE, hsub⟩
    have h0 : ∀ u ∈ f.image (consHead (x 0)), ∀ v ∈ f.image (consHead (x 0)), u 0 = v 0 :=
      fun u hu v hv ↦ by
        rcases mem_image.mp hu with ⟨_, _, rfl⟩; rcases mem_image.mp hv with ⟨_, _, rfl⟩; rfl
    refine mem_filter.mpr ⟨mem_edges_iterBlowup_succ_iff.mpr
      (Or.inr ⟨h0, by rw [image_consHead_tail]; exact hfE⟩), fun z hz ↦ ?_⟩
    rcases mem_insert.mp hz with hzx | hz'
    · exact mem_image.mpr ⟨fun j ↦ x j.succ, hsub (mem_insert_self _ _), hzx ▸ consHead_eta x⟩
    · rw [mem_singleton.mp hz']
      exact mem_image.mpr ⟨fun j ↦ y j.succ, hsub (by simp), hxy0.symm ▸ consHead_eta y⟩
  · intro f₁ hf₁ f₂ _ hEq
    have hc1 : #f₁ = 3 := (iterBlowup B k).edge_card _ (mem_filter.mp hf₁).1
    exact (image_consHead_eq_iff (Finset.card_pos.mp (by omega)) hEq).2
  · intro e he
    rcases mem_filter.mp he with ⟨heE, hsub⟩
    rcases mem_edges_iterBlowup_succ_iff.mp heE with ⟨he3, himg⟩ | ⟨h0, htail⟩
    · have hinj : Set.InjOn (fun z : Fin (k + 1) → Fin m ↦ z 0) e :=
        Finset.injOn_of_card_image_eq (by rw [B.edge_card _ himg, he3])
      exact absurd (hinj (hsub (mem_insert_self _ _)) (hsub (by simp)) hxy0) hxy
    · refine ⟨e.image (fun z j ↦ z j.succ), mem_filter.mpr ⟨htail, fun u hu ↦ ?_⟩, ?_⟩
      · rcases mem_insert.mp hu with rfl | hu'
        · exact mem_image_of_mem _ (hsub (mem_insert_self _ _))
        · rw [mem_singleton.mp hu']; exact mem_image_of_mem _ (hsub (by simp))
      · ext z; simp only [image_image, mem_image]
        exact ⟨fun ⟨w, hw, hwz⟩ ↦
            hwz ▸ ((h0 x (hsub (mem_insert_self _ _)) w hw).symm ▸ consHead_eta w) ▸ hw,
          fun hz ↦ ⟨z, hz, by rw [h0 x (hsub (mem_insert_self _ _)) z hz]; exact consHead_eta z⟩⟩

/-- Exact `co2` recursion for the iterated blow-up:
`(iterBlowup B (k + 1)).co2 = B.co2 * (m ^ k) ^ 4 + m * (iterBlowup B k).co2`. -/
theorem co2_iterBlowup_succ {m : ℕ} (B : UniformHypergraph 3 (Fin m)) (k : ℕ) :
    (iterBlowup B (k + 1)).co2 = B.co2 * (m ^ k) ^ 4 + m * (iterBlowup B k).co2 := by
  rw [co2_def]
  let P2 := (univ : Finset (Fin (k + 1) → Fin m)).powersetCard 2
  let Pcross := P2.filter fun X ↦ #(X.image (· 0)) = 2
  let Pint := P2.filter fun X ↦ #(X.image (· 0)) = 1
  have hdisj : Disjoint Pcross Pint := disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have hunion : P2 = Pcross ∪ Pint := by
    ext X; simp only [Pcross, Pint, mem_union, mem_filter]
    refine ⟨fun hX ↦ ?_, fun h ↦ h.elim And.left And.left⟩
    rcases card_eq_two.mp (mem_powersetCard.mp hX).2 with ⟨x, y, _, rfl⟩
    by_cases h0 : x 0 = y 0
    · exact Or.inr ⟨hX, by simp [h0]⟩
    · exact Or.inl ⟨hX, by simp [card_pair h0]⟩
  have hcross : ∑ X ∈ Pcross, ((iterBlowup B (k + 1)).codegree X) ^ 2 =
      B.co2 * (m ^ k) ^ 4 := by
    rw [← sum_fiberwise_of_maps_to (t := (univ : Finset (Fin m)).powersetCard 2)
      (g := fun X : Finset (Fin (k + 1) → Fin m) ↦ X.image (· 0))
      (fun X hX ↦ mem_powersetCard.mpr ⟨subset_univ _, (mem_filter.mp hX).2⟩), co2_def, sum_mul]
    refine sum_congr rfl fun Q hQ ↦ ?_
    have hval : ∀ X ∈ Pcross.filter (fun X ↦ X.image (· 0) = Q),
        ((iterBlowup B (k + 1)).codegree X) ^ 2 = (B.codegree Q) ^ 2 * (m ^ k) ^ 2 := by
      intro X hX; rcases mem_filter.mp hX with ⟨hXc, hXQ⟩
      rcases card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hXc).1).2 with ⟨x, y, _, rfl⟩
      have hxy0 : x 0 ≠ y 0 := fun h0 ↦ by
        have h1 : #(({x, y} : Finset _).image (· 0)) = 1 := by simp [h0]
        have := (mem_filter.mp hXc).2; omega
      have hQeq : Q = {x 0, y 0} := by rw [← hXQ]; simp
      rw [codegree_iterBlowup_succ_ne B hxy0, hQeq, mul_pow]
    rw [sum_congr rfl hval, sum_const, smul_eq_mul]
    have hcard : #(Pcross.filter (fun X ↦ X.image (· 0) = Q)) = (m ^ k) ^ 2 := by
      rcases card_eq_two.mp (mem_powersetCard.mp hQ).2 with ⟨a, b, hab, rfl⟩
      have hbij : #((univ : Finset (Fin k → Fin m)) ×ˢ (univ : Finset (Fin k → Fin m))) =
          #(Pcross.filter (fun X ↦ X.image (· 0) = {a, b})) := by
        refine card_bij (fun p _ ↦ ({consHead a p.1, consHead b p.2} : Finset _)) ?_ ?_ ?_
        · intro p _
          have hne : consHead a p.1 ≠ consHead b p.2 := fun h ↦ hab (consHead_inj h).1
          have himg : ({consHead a p.1, consHead b p.2} : Finset _).image (· 0) = {a, b} := by
            simp [consHead_zero]
          exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, card_pair hne⟩,
            by rw [himg, card_pair hab]⟩, himg⟩
        · intro p₁ _ p₂ _ hEq
          have ha : consHead a p₁.1 ∈ ({consHead a p₂.1, consHead b p₂.2} : Finset _) :=
            hEq ▸ mem_insert_self _ _
          have hb : consHead b p₁.2 ∈ ({consHead a p₂.1, consHead b p₂.2} : Finset _) :=
            hEq ▸ by simp
          simp only [mem_insert, mem_singleton] at ha hb
          exact Prod.ext
            (ha.elim (fun h ↦ (consHead_inj h).2) (fun h ↦ absurd (consHead_inj h).1 hab))
            (hb.elim (fun h ↦ absurd (consHead_inj h).1 hab.symm) (fun h ↦ (consHead_inj h).2))
        · intro X hX; rcases mem_filter.mp hX with ⟨hXc, hXimg⟩
          rcases card_eq_two.mp (mem_powersetCard.mp (mem_filter.mp hXc).1).2 with ⟨x, y, _, rfl⟩
          have hxy0 : x 0 ≠ y 0 := fun h0 ↦ by
            have : #(({x, y} : Finset _).image (· 0)) = 1 := by simp [h0]
            have := (mem_filter.mp hXc).2; omega
          have hxab : x 0 = a ∨ x 0 = b := by
            simpa only [mem_insert, mem_singleton] using
              (hXimg ▸ (by simp) : x 0 ∈ ({a, b} : Finset _))
          have hyab : y 0 = a ∨ y 0 = b := by
            simpa only [mem_insert, mem_singleton] using
              (hXimg ▸ (by simp) : y 0 ∈ ({a, b} : Finset _))
          rcases hxab with hxa | hxb
          · have hyb : y 0 = b := hyab.resolve_left (by omega)
            have hx' : consHead a (fun j ↦ x j.succ) = x := hxa ▸ consHead_eta x
            have hy' : consHead b (fun j ↦ y j.succ) = y := hyb ▸ consHead_eta y
            exact ⟨(fun j ↦ x j.succ, fun j ↦ y j.succ), mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              by rw [hx', hy']⟩
          · have hya : y 0 = a := hyab.resolve_right (by omega)
            have hy' : consHead a (fun j ↦ y j.succ) = y := hya ▸ consHead_eta y
            have hx' : consHead b (fun j ↦ x j.succ) = x := hxb ▸ consHead_eta x
            exact ⟨(fun j ↦ y j.succ, fun j ↦ x j.succ), mem_product.mpr ⟨mem_univ _, mem_univ _⟩,
              by rw [hy', hx', Finset.pair_comm]⟩
      rw [← hbij, card_product, card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, sq]
    rw [hcard]; ring
  have hint : ∑ X ∈ Pint, ((iterBlowup B (k + 1)).codegree X) ^ 2 =
      m * (iterBlowup B k).co2 := by
    rw [co2_def]
    have hbij : ∑ p ∈ (univ : Finset (Fin m)) ×ˢ ((univ : Finset (Fin k → Fin m)).powersetCard 2),
        ((iterBlowup B k).codegree p.2) ^ 2 =
        ∑ X ∈ Pint, ((iterBlowup B (k + 1)).codegree X) ^ 2 := by
      refine sum_nbij (fun p ↦ p.2.image (consHead p.1)) ?_ ?_ ?_ ?_
      · intro p hp
        rcases card_eq_two.mp (mem_powersetCard.mp (mem_product.mp hp).2).2 with
          ⟨u, v, huv, hp2⟩
        have hne : consHead p.1 u ≠ consHead p.1 v := fun h ↦ huv (consHead_inj h).2
        rw [hp2]
        exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨subset_univ _, by simp [card_pair hne]⟩,
          by simp [consHead_zero]⟩
      · intro p₁ hp₁ p₂ _ hEq
        have hc1 : #p₁.2 = 2 := (mem_powersetCard.mp (mem_product.mp hp₁).2).2
        rcases image_consHead_eq_iff (Finset.card_pos.mp (by omega)) hEq with ⟨h1, h2⟩
        exact Prod.ext h1 h2
      · intro X hX; rcases mem_filter.mp hX with ⟨hX2, hX1⟩
        rcases card_eq_two.mp (mem_powersetCard.mp hX2).2 with ⟨x, y, hxy, rfl⟩
        have hxy0 : x 0 = y 0 := by
          by_contra hne; have : #(({x, y} : Finset _).image (· 0)) = 2 := by simp [card_pair hne]
          omega
        have hne' : (fun j : Fin k ↦ x j.succ) ≠ (fun j : Fin k ↦ y j.succ) := fun h ↦
          hxy (by rw [← consHead_eta x, ← consHead_eta y, hxy0, h])
        have hx' : consHead (x 0) (fun j ↦ x j.succ) = x := consHead_eta x
        have hy' : consHead (x 0) (fun j ↦ y j.succ) = y := hxy0 ▸ consHead_eta y
        exact ⟨(x 0, {fun j ↦ x j.succ, fun j ↦ y j.succ}),
          mem_product.mpr ⟨mem_univ _, mem_powersetCard.mpr ⟨subset_univ _, card_pair hne'⟩⟩,
          by simp only [image_insert, image_singleton, hx', hy']⟩
      · intro p hp
        rcases card_eq_two.mp (mem_powersetCard.mp (mem_product.mp hp).2).2 with ⟨u, v, huv, hEq⟩
        have hne : consHead p.1 u ≠ consHead p.1 v := fun h ↦ huv (consHead_inj h).2
        rw [hEq, image_insert, image_singleton, codegree_iterBlowup_succ_eq B hne rfl]; rfl
    rw [← hbij, sum_product]
    dsimp only
    rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  rw [show (univ : Finset (Fin (k + 1) → Fin m)).powersetCard 2 = P2 from rfl,
    hunion, sum_union hdisj, hcross, hint]

private lemma tendsto_iterBlowup_rec {m d : ℕ} (hm : 2 ≤ m) (hd : 2 ≤ d) (C : ℕ)
    (a : ℕ → ℕ) (h0 : a 0 = 0) (hstep : ∀ k, a (k + 1) = C * (m ^ k) ^ d + m * a k) :
    Tendsto (fun k : ℕ ↦ (a k : ℝ) / ((m ^ k : ℕ) : ℝ) ^ d)
      atTop (nhds ((C : ℝ) / ((m : ℝ) ^ d - (m : ℝ)))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hm_gt1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  have hmd_gt : (m : ℝ) < (m : ℝ) ^ d := by
    simpa using pow_lt_pow_right₀ hm_gt1 (by omega : 1 < d)
  have hden0 : (m : ℝ) ^ d - (m : ℝ) ≠ 0 := sub_ne_zero.mpr hmd_gt.ne'
  let r : ℝ := 1 / (m : ℝ) ^ (d - 1)
  have hformula : ∀ k : ℕ,
      (a k : ℝ) / ((m ^ k : ℕ) : ℝ) ^ d =
        ((C : ℝ) / ((m : ℝ) ^ d - (m : ℝ))) * (1 - r ^ k) := by
    intro k
    induction k with
    | zero => simp [h0]
    | succ k ih =>
        have hmk0 : ((m : ℝ) ^ k) ^ d ≠ 0 := by positivity
        have hm1 : (m : ℝ) ^ (d - 1) ≠ 0 := by positivity
        have hmd_split : (m : ℝ) ^ d = (m : ℝ) * (m : ℝ) ^ (d - 1) := by
          conv_lhs => rw [show d = (d - 1) + 1 by omega, pow_succ, mul_comm]
        have hcast : (a (k + 1) : ℝ) = (C : ℝ) * ((m : ℝ) ^ k) ^ d + (m : ℝ) * (a k : ℝ) := by
          exact_mod_cast hstep k
        have hpow_succ : (((m ^ (k + 1) : ℕ) : ℝ) ^ d) = (m : ℝ) ^ d * ((m : ℝ) ^ k) ^ d := by
          push_cast; rw [pow_succ, mul_pow, mul_comm]
        have hrec : (a (k + 1) : ℝ) / (((m ^ (k + 1) : ℕ) : ℝ) ^ d) =
            (C : ℝ) / (m : ℝ) ^ d + r * ((a k : ℝ) / ((m ^ k : ℕ) : ℝ) ^ d) := by
          rw [hcast, hpow_succ, add_div, mul_div_mul_right _ _ hmk0]
          congr 1; push_cast; rw [hmd_split]; dsimp only [r]; field_simp [hm_pos.ne', hm1, hmk0]
        have h1sub : (C : ℝ) / (m : ℝ) ^ d =
            ((C : ℝ) / ((m : ℝ) ^ d - (m : ℝ))) * (1 - r) := by
          dsimp only [r]; rw [hmd_split]
          have hden0' : (m : ℝ) * (m : ℝ) ^ (d - 1) - (m : ℝ) ≠ 0 := hmd_split ▸ hden0
          have hm1_sub : (m : ℝ) ^ (d - 1) - 1 ≠ 0 :=
            sub_ne_zero.mpr (one_lt_pow₀ hm_gt1 (by omega)).ne'
          field_simp [hm_pos.ne', hm1, hden0', hm1_sub]
        rw [hrec, ih, h1sub, pow_succ']; ring
  simp_rw [hformula]
  have hr_lt1 : r < 1 := by
    dsimp only [r]; rw [div_lt_one (by positivity)]; exact one_lt_pow₀ hm_gt1 (by omega)
  simpa only [sub_zero, mul_one] using
    (tendsto_const_nhds (x := (1 : ℝ)).sub
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hr_lt1)).const_mul
        ((C : ℝ) / ((m : ℝ) ^ d - (m : ℝ)))

/-- **Closed-form asymptotic edge density of iterated blow-ups**: for `2 ≤ m`,
`6 * #(iterBlowup B k).edges / (m ^ k) ^ 3 → 6 * #B.edges / (m ^ 3 - m)` as `k → ∞`. -/
theorem tendsto_edgeDensity_iterBlowup {m : ℕ} (hm : 2 ≤ m)
    (B : UniformHypergraph 3 (Fin m)) :
    Tendsto (fun k : ℕ ↦ 6 * (#(iterBlowup B k).edges : ℝ) / ((m ^ k : ℕ) : ℝ) ^ 3)
      atTop (nhds (6 * (#B.edges : ℝ) / ((m : ℝ) ^ 3 - (m : ℝ)))) := by
  simpa only [mul_div_assoc'] using (tendsto_iterBlowup_rec hm (d := 3) (by omega) (#B.edges)
    (fun k ↦ #(iterBlowup B k).edges) (by simp) (card_edges_iterBlowup_succ B)).const_mul 6

/-- **Closed-form asymptotic codegree-squared density of iterated blow-ups**: for `2 ≤ m`,
`2 * (iterBlowup B k).co2 / (m ^ k) ^ 4 → 2 * B.co2 / (m ^ 4 - m)` as `k → ∞`. -/
theorem tendsto_co2Density_iterBlowup {m : ℕ} (hm : 2 ≤ m)
    (B : UniformHypergraph 3 (Fin m)) :
    Tendsto (fun k : ℕ ↦ 2 * ((iterBlowup B k).co2 : ℝ) / ((m ^ k : ℕ) : ℝ) ^ 4)
      atTop (nhds (2 * (B.co2 : ℝ) / ((m : ℝ) ^ 4 - (m : ℝ)))) := by
  simpa only [mul_div_assoc'] using (tendsto_iterBlowup_rec hm (d := 4) (by omega) B.co2
    (fun k ↦ (iterBlowup B k).co2) (by simp) (co2_iterBlowup_succ B)).const_mul 2

end IteratedBlowup

/-! ### Vertex link graphs and clique-freeness obstructions -/

section VertexLink

/-- The **vertex link graph** `H.vertexLink v` of a `3`-uniform hypergraph `H` at vertex `v`:
distinct vertices `x, y` (both distinct from `v`) are adjacent iff `{v, x, y} ∈ H.edges`. -/
def vertexLink {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (v : V) :
    SimpleGraph V where
  Adj x y := x ≠ y ∧ v ≠ x ∧ v ≠ y ∧ ({v, x, y} : Finset V) ∈ H.edges
  symm := ⟨fun x y ⟨hxy, hvx, hvy, he⟩ ↦ ⟨hxy.symm, hvy, hvx, by
    have hset : ({v, y, x} : Finset V) = {v, x, y} := by ext a; simp [or_comm]
    rwa [hset]⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `(H.vertexLink v).Adj x y`. -/
lemma vertexLink_def {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V) (v x y : V) :
    (H.vertexLink v).Adj x y = (x ≠ y ∧ v ≠ x ∧ v ≠ y ∧ ({v, x, y} : Finset V) ∈ H.edges) := by
  rfl

/-- Adjacency characterization for `H.vertexLink v`. -/
@[simp, grind =] lemma vertexLink_adj {V : Type*} [DecidableEq V] {H : UniformHypergraph 3 V}
    {v x y : V} : (H.vertexLink v).Adj x y ↔
      x ≠ y ∧ v ≠ x ∧ v ≠ y ∧ ({v, x, y} : Finset V) ∈ H.edges := Iff.rfl

/-- Vertex `v` is isolated on the left in `H.vertexLink v`. -/
lemma not_vertexLink_adj_left {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (v y : V) : ¬ (H.vertexLink v).Adj v y := fun h ↦ h.2.1 rfl

/-- Vertex `v` is isolated on the right in `H.vertexLink v`. -/
lemma not_vertexLink_adj_right {V : Type*} [DecidableEq V] (H : UniformHypergraph 3 V)
    (v x : V) : ¬ (H.vertexLink v).Adj x v := fun h ↦ h.2.2.1 rfl

/-- **Preservation of clique-free vertex links under iterated blow-up**: if `2 ≤ s` and every
vertex link of `B` is `s`-clique-free, then every vertex link of `iterBlowup B k` is
`s`-clique-free for every `k : ℕ`. -/
theorem cliqueFree_vertexLink_iterBlowup {m s : ℕ} {B : UniformHypergraph 3 (Fin m)}
    (hB : ∀ a : Fin m, (B.vertexLink a).CliqueFree s) (hs : 2 ≤ s) :
    ∀ (k : ℕ) (v : Fin k → Fin m), ((iterBlowup B k).vertexLink v).CliqueFree s := by
  intro k
  induction k with
  | zero =>
      intro v t ht
      rcases Finset.one_lt_card.mp (by rw [ht.card_eq]; omega : 1 < #t) with ⟨x, hx, y, hy, hxy⟩
      have hadj := ht.isClique hx hy hxy
      rw [iterBlowup_zero, vertexLink_adj, edges_empty] at hadj
      exact notMem_empty _ hadj.2.2.2
  | succ k ih =>
      intro v t ht
      by_cases hex : ∃ x ∈ t, x 0 = v 0
      · rcases hex with ⟨x₀, hx₀, hx₀0⟩
        have hall : ∀ y ∈ t, y 0 = v 0 := fun y hy ↦ by
          by_contra hne
          have hadj := (vertexLink_adj.mp (ht.isClique hx₀ hy (fun h ↦ hne (h ▸ hx₀0)))).2.2.2
          rcases mem_edges_iterBlowup_succ_iff.mp hadj with ⟨_, himg⟩ | ⟨h0, _⟩
          · have hcard3 : #(({v, x₀, y} : Finset _).image (· 0)) = 3 := B.edge_card _ himg
            have hle2 : #(({v, x₀, y} : Finset _).image (· 0)) ≤ 2 := by
              simp only [image_insert, image_singleton, hx₀0, insert_idem]; exact card_le_two
            omega
          · exact hne (h0 y (by simp) v (by simp))
        have hinj : Set.InjOn (fun (x : Fin (k + 1) → Fin m) (j : Fin k) ↦ x j.succ) t :=
          fun x hx y hy hEq ↦ by
            change (fun j : Fin k ↦ x j.succ) = (fun j : Fin k ↦ y j.succ) at hEq
            rw [← consHead_eta x, ← consHead_eta y, hall x hx, hall y hy, hEq]
        refine ih (fun j ↦ v j.succ) (t.image fun x j ↦ x j.succ) ⟨?_, by
          rw [card_image_of_injOn hinj, ht.card_eq]⟩
        intro u hu w hw huw
        rcases mem_image.mp hu with ⟨x, hx, rfl⟩; rcases mem_image.mp hw with ⟨y, hy, rfl⟩
        rcases vertexLink_adj.mp (ht.isClique hx hy (fun h ↦ huw (by rw [h])))
          with ⟨_, hvx, hvy, hedge⟩
        rcases mem_edges_iterBlowup_succ_iff.mp hedge with ⟨_, himg⟩ | ⟨_, htail⟩
        · have hcard3 : #(({v, x, y} : Finset _).image (· 0)) = 3 := B.edge_card _ himg
          have h1 : #(({v, x, y} : Finset _).image (· 0)) = 1 := by simp [hall x hx, hall y hy]
          omega
        · refine vertexLink_adj.mpr ⟨huw,
            fun h ↦ hvx (by rw [← consHead_eta v, ← consHead_eta x, hall x hx, h]),
            fun h ↦ hvy (by rw [← consHead_eta v, ← consHead_eta y, hall y hy, h]),
            by simpa only [image_insert, image_singleton] using htail⟩
      · push Not at hex
        have hcross : ∀ x ∈ t, ∀ y ∈ t, x ≠ y → (B.vertexLink (v 0)).Adj (x 0) (y 0) := by
          intro x hx y hy hxy
          rcases mem_edges_iterBlowup_succ_iff.mp
            (vertexLink_adj.mp (ht.isClique hx hy hxy)).2.2.2 with ⟨_, himg⟩ | ⟨h0, _⟩
          · have himg' : ({v 0, x 0, y 0} : Finset (Fin m)) ∈ B.edges := by simpa using himg
            have hcard3 : #({v 0, x 0, y 0} : Finset (Fin m)) = 3 := B.edge_card _ himg'
            have hxy0 : x 0 ≠ y 0 := fun h ↦ by
              have : #({v 0, x 0, y 0} : Finset (Fin m)) ≤ 2 := by
                rw [h]; simpa using card_le_two (a := v 0) (b := y 0)
              omega
            exact vertexLink_adj.mpr ⟨hxy0, (hex x hx).symm, (hex y hy).symm, himg'⟩
          · exact absurd (h0 x (by simp) v (by simp)) (hex x hx)
        have hinj : Set.InjOn (fun x : Fin (k + 1) → Fin m ↦ x 0) t := fun x hx y hy h0 ↦ by
          by_contra hxy; exact (hcross x hx y hy hxy).ne h0
        refine hB (v 0) (t.image (· 0)) ⟨?_, by rw [card_image_of_injOn hinj, ht.card_eq]⟩
        intro a ha b hb hab
        rcases mem_image.mp ha with ⟨x, hx, rfl⟩; rcases mem_image.mp hb with ⟨y, hy, rfl⟩
        exact hcross x hx y hy (fun h ↦ hab (h ▸ rfl))

/-- **Link-clique obstruction to embeddings**: if `F` has a vertex `u` whose link graph
`F.vertexLink u` contains an `s`-clique, and every vertex link of `H` is `s`-clique-free, then `F`
does not embed into `H`. -/
theorem not_embeds_of_vertexLink_cliqueFree {U V : Type*} [DecidableEq U] [DecidableEq V]
    {F : UniformHypergraph 3 U} {H : UniformHypergraph 3 V} {s : ℕ}
    {u : U} {t : Finset U} (ht : (F.vertexLink u).IsNClique s t)
    (hH : ∀ v : V, (H.vertexLink v).CliqueFree s) : ¬ F.Embeds H := by
  intro hemb
  rcases embeds_iff.mp hemb with ⟨f, hf⟩; rcases isEmbed_iff.mp hf with ⟨hfinj, hfhom⟩
  refine hH (f u) (t.image f) ⟨?_, by rw [card_image_of_injective _ hfinj, ht.card_eq]⟩
  intro x' hx' y' hy' hxy'
  rcases mem_image.mp hx' with ⟨x, hx, rfl⟩; rcases mem_image.mp hy' with ⟨y, hy, rfl⟩
  rcases vertexLink_adj.mp (ht.isClique hx hy (fun h ↦ hxy' (h ▸ rfl))) with ⟨_, hux, huy, hedge⟩
  have himg := (isHom_iff.mp hfhom) _ hedge
  simp only [image_insert, image_singleton] at himg
  exact vertexLink_adj.mpr ⟨hxy', fun h ↦ hux (hfinj h), fun h ↦ huy (hfinj h), himg⟩

end VertexLink

/-! ### Non-monochromatic `k`-partite codegree-squared lower bounds -/

section NonMonoPartiteCo2

private lemma two_mul_choose_two (n : ℕ) : 2 * n.choose 2 = n * (n - 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
      rw [Nat.choose_succ_succ, Nat.choose_one_right, mul_add, ih]
      cases m with
      | zero => simp
      | succ m' => simp; ring

private lemma choose_two_mul_eq {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (k * t).choose 2 = k.choose 2 * t ^ 2 + k * t.choose 2 := by
  refine Nat.eq_of_mul_eq_mul_left (show 0 < 2 by omega) ?_
  rw [mul_add, ← mul_assoc, mul_left_comm 2 k (t.choose 2),
    two_mul_choose_two, two_mul_choose_two, two_mul_choose_two]
  cases t with
  | zero => simp
  | succ t' =>
      obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
      have hsub1 : (k' + 1) * (t' + 1) - 1 = (k' + 1) * t' + k' := by
        rw [mul_add, mul_one]; omega
      rw [hsub1]; simp only [Nat.add_sub_cancel]; ring

private lemma card_modClass_eq {k : ℕ} (hk : 1 ≤ k) (t : ℕ) (j : Fin k) :
    #(univ.filter fun x : Fin (k * t) ↦ x.val % k = j.val) = t := by
  simpa using (card_bij (s := univ.filter fun x : Fin (k * t) ↦ x.val % k = j.val)
    (t := (univ : Finset (Fin t)))
    (fun x _ ↦ ⟨x.val / k, Nat.div_lt_of_lt_mul x.isLt⟩) (fun _ _ ↦ mem_univ _)
    (fun x₁ hx₁ x₂ hx₂ hEq ↦ by
      have hq : x₁.val / k = x₂.val / k := congrArg Fin.val hEq
      exact Fin.ext (by rw [← Nat.div_add_mod x₁.val k, ← Nat.div_add_mod x₂.val k, hq,
        (mem_filter.mp hx₁).2, (mem_filter.mp hx₂).2]))
    (fun q _ ↦ by
      have hlt : q.val * k + j.val < k * t :=
        lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left j.isLt _)
          ((Nat.mul_le_mul_right k q.isLt).trans_eq (mul_comm t k))
      refine ⟨⟨q.val * k + j.val, hlt⟩, mem_filter.mpr ⟨mem_univ _,
        by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt j.isLt]⟩, Fin.ext ?_⟩
      change (q.val * k + j.val) / k = q.val
      rw [mul_comm q.val k, Nat.mul_add_div (by omega), Nat.div_eq_of_lt j.isLt, add_zero]))

private lemma codegree_nonMonoPartite_ne {k t : ℕ} {x y : Fin (k * t)}
    (hxy : x ≠ y) (hmod : x.val % k ≠ y.val % k) :
    (nonMonoPartite 3 k (k * t)).codegree {x, y} = k * t - 2 := by
  rw [codegree_def]
  have hbij : #(univ \ ({x, y} : Finset (Fin (k * t)))) =
      #((nonMonoPartite 3 k (k * t)).edges.filter ({x, y} ⊆ ·)) := by
    refine card_bij (fun z _ ↦ ({x, y, z} : Finset (Fin (k * t)))) ?_ ?_ ?_
    · intro z hz
      have hzx : z ≠ x := fun h ↦ (mem_sdiff.mp hz).2 (by simp [h])
      have hzy : z ≠ y := fun h ↦ (mem_sdiff.mp hz).2 (by simp [h])
      have he3 : #({x, y, z} : Finset (Fin (k * t))) = 3 := by
        rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
      exact mem_filter.mpr ⟨mem_edges_nonMonoPartite_iff.mpr
        ⟨he3, x, by simp, y, by simp, hmod⟩,
        fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw ⊢; tauto⟩
    · intro z₁ hz₁ z₂ _ hEq
      have hmem : z₁ ∈ ({x, y, z₂} : Finset (Fin (k * t))) := hEq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hmem
      have hzx : z₁ ≠ x := fun h ↦ (mem_sdiff.mp hz₁).2 (by simp [h])
      have hzy : z₁ ≠ y := fun h ↦ (mem_sdiff.mp hz₁).2 (by simp [h])
      tauto
    · intro e he
      rcases mem_filter.mp he with ⟨heG, hsub⟩
      rcases card_eq_one.mp (by
        rw [card_sdiff_of_subset hsub, (nonMonoPartite 3 k (k * t)).edge_card e heG, card_pair hxy])
        with ⟨z, hz⟩
      have hznot := (mem_sdiff.mp (hz ▸ mem_singleton_self z)).2
      have heeq : ({x, y, z} : Finset (Fin (k * t))) = e := by
        rw [← sdiff_union_of_subset hsub, hz]; ext w; simp [or_comm]
      exact ⟨z, mem_sdiff.mpr ⟨mem_univ z, hznot⟩, heeq⟩
  rw [← hbij, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin, card_pair hxy]

private lemma codegree_nonMonoPartite_eq {k t : ℕ} (hk : 1 ≤ k) {x y : Fin (k * t)}
    (hxy : x ≠ y) (hmod : x.val % k = y.val % k) :
    (nonMonoPartite 3 k (k * t)).codegree {x, y} = (k - 1) * t := by
  let j : Fin k := ⟨x.val % k, Nat.mod_lt _ (by omega)⟩
  let C : Finset (Fin (k * t)) := univ.filter fun z ↦ z.val % k = j.val
  have hxC : x ∈ C := mem_filter.mpr ⟨mem_univ x, rfl⟩
  have hyC : y ∈ C := mem_filter.mpr ⟨mem_univ y, hmod.symm⟩
  rw [codegree_def]
  have hbij : #(univ \ C) = #((nonMonoPartite 3 k (k * t)).edges.filter ({x, y} ⊆ ·)) := by
    refine card_bij (fun z _ ↦ ({x, y, z} : Finset (Fin (k * t)))) ?_ ?_ ?_
    · intro z hz
      have hznot : z ∉ C := (mem_sdiff.mp hz).2
      have hzx : z ≠ x := fun h ↦ hznot (h ▸ hxC)
      have hzy : z ≠ y := fun h ↦ hznot (h ▸ hyC)
      have hzmod : z.val % k ≠ x.val % k := fun h ↦ hznot (mem_filter.mpr ⟨mem_univ z, h⟩)
      have he3 : #({x, y, z} : Finset (Fin (k * t))) = 3 := by
        rw [card_insert_of_notMem (by simp [hxy, hzx.symm]), card_pair hzy.symm]
      exact mem_filter.mpr ⟨mem_edges_nonMonoPartite_iff.mpr
        ⟨he3, z, by simp, x, by simp, hzmod⟩,
        fun w hw ↦ by simp only [mem_insert, mem_singleton] at hw ⊢; tauto⟩
    · intro z₁ hz₁ z₂ _ hEq
      have hmem : z₁ ∈ ({x, y, z₂} : Finset (Fin (k * t))) := hEq ▸ (by simp)
      simp only [mem_insert, mem_singleton] at hmem
      have hz₁not : z₁ ∉ C := (mem_sdiff.mp hz₁).2
      have hzx : z₁ ≠ x := fun h ↦ hz₁not (h ▸ hxC)
      have hzy : z₁ ≠ y := fun h ↦ hz₁not (h ▸ hyC)
      tauto
    · intro e he
      rcases mem_filter.mp he with ⟨heG, hsub⟩
      rcases card_eq_one.mp (by
        rw [card_sdiff_of_subset hsub, (nonMonoPartite 3 k (k * t)).edge_card e heG, card_pair hxy])
        with ⟨z, hz⟩
      have heeq : ({x, y, z} : Finset (Fin (k * t))) = e := by
        rw [← sdiff_union_of_subset hsub, hz]; ext w; simp [or_comm]
      have hznot : z ∉ C := fun hzC ↦ by
        rcases (mem_edges_nonMonoPartite_iff.mp heG).2 with ⟨a, ha, b, hb, hne⟩
        have hmemC : ∀ w ∈ e, w ∈ C := fun w hw ↦ by
          rw [← heeq] at hw; simp only [mem_insert, mem_singleton] at hw
          rcases hw with rfl | rfl | rfl <;> assumption
        exact hne ((mem_filter.mp (hmemC a ha)).2.trans (mem_filter.mp (hmemC b hb)).2.symm)
      exact ⟨z, mem_sdiff.mpr ⟨mem_univ z, hznot⟩, heeq⟩
  rw [← hbij, card_sdiff_of_subset (subset_univ C), card_univ, Fintype.card_fin,
    card_modClass_eq hk t j, Nat.sub_one_mul]

/-- Exact `co2` count for the `3`-uniform non-monochromatic `k`-partite hypergraph on `k * t`
vertices (`1 ≤ k`):
`(nonMonoPartite 3 k (k * t)).co2 =
  k.choose 2 * t ^ 2 * (k * t - 2) ^ 2 + k * t.choose 2 * ((k - 1) * t) ^ 2`. -/
theorem co2_nonMonoPartite_mul {k : ℕ} (hk : 1 ≤ k) (t : ℕ) :
    (nonMonoPartite 3 k (k * t)).co2 =
      k.choose 2 * t ^ 2 * (k * t - 2) ^ 2 + k * t.choose 2 * ((k - 1) * t) ^ 2 := by
  rw [co2_def]
  let C : Fin k → Finset (Fin (k * t)) := fun j ↦ univ.filter fun x ↦ x.val % k = j.val
  let P2 : Finset (Finset (Fin (k * t))) := (univ : Finset (Fin (k * t))).powersetCard 2
  let Psame : Finset (Finset (Fin (k * t))) :=
    (univ : Finset (Fin k)).biUnion fun j ↦ (C j).powersetCard 2
  let Pdiff : Finset (Finset (Fin (k * t))) := P2 \ Psame
  have hPsame_sub : Psame ⊆ P2 := by
    intro X hX; rcases mem_biUnion.mp hX with ⟨j, _, hXj⟩
    rcases mem_powersetCard.mp hXj with ⟨_, hX2⟩
    exact mem_powersetCard.mpr ⟨subset_univ _, hX2⟩
  have hdisj_sets : Set.PairwiseDisjoint ((univ : Finset (Fin k)) : Set (Fin k))
      fun j ↦ (C j).powersetCard 2 := by
    intro j₁ _ j₂ _ hne; change Disjoint _ _; rw [disjoint_left]
    intro X hX₁ hX₂
    rcases mem_powersetCard.mp hX₁ with ⟨hsub₁, hXcard⟩
    rcases mem_powersetCard.mp hX₂ with ⟨hsub₂, _⟩
    rcases Finset.card_pos.mp (by omega : 0 < #X) with ⟨x, hx⟩
    exact hne (Fin.ext ((mem_filter.mp (hsub₁ hx)).2.symm.trans (mem_filter.mp (hsub₂ hx)).2))
  have hPsame_card : #Psame = k * t.choose 2 := by
    rw [card_biUnion hdisj_sets]
    calc ∑ j : Fin k, #((C j).powersetCard 2)
        = ∑ _j : Fin k, t.choose 2 :=
            sum_congr rfl fun j _ ↦ by rw [card_powersetCard, card_modClass_eq hk t j]
      _ = k * t.choose 2 := by rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul]
  have hPdiff_card : #Pdiff = k.choose 2 * t ^ 2 := by
    have hcard := card_sdiff_of_subset hPsame_sub
    rw [show #P2 = (k * t).choose 2 by rw [card_powersetCard, card_univ, Fintype.card_fin],
      hPsame_card, choose_two_mul_eq hk t, Nat.add_sub_cancel] at hcard
    dsimp only [Pdiff]; exact hcard
  have hsum_same :
      ∑ X ∈ Psame, ((nonMonoPartite 3 k (k * t)).codegree X) ^ 2 =
        k * t.choose 2 * ((k - 1) * t) ^ 2 := by
    have hval : ∀ X ∈ Psame, ((nonMonoPartite 3 k (k * t)).codegree X) ^ 2 = ((k - 1) * t) ^ 2 := by
      intro X hX; rcases mem_biUnion.mp hX with ⟨j, _, hXj⟩
      rcases mem_powersetCard.mp hXj with ⟨hXC, hX2⟩
      rcases card_eq_two.mp hX2 with ⟨x, y, hxy, rfl⟩
      have hmod : x.val % k = y.val % k :=
        (mem_filter.mp (hXC (mem_insert_self _ _))).2.trans
          (mem_filter.mp (hXC (by simp))).2.symm
      rw [codegree_nonMonoPartite_eq hk hxy hmod]
    rw [sum_congr rfl hval, sum_const, hPsame_card, smul_eq_mul]
  have hsum_diff :
      ∑ X ∈ Pdiff, ((nonMonoPartite 3 k (k * t)).codegree X) ^ 2 =
        k.choose 2 * t ^ 2 * (k * t - 2) ^ 2 := by
    have hval : ∀ X ∈ Pdiff, ((nonMonoPartite 3 k (k * t)).codegree X) ^ 2 = (k * t - 2) ^ 2 := by
      intro X hX; rcases mem_sdiff.mp hX with ⟨hXP2, hXnot⟩
      rcases card_eq_two.mp (mem_powersetCard.mp hXP2).2 with ⟨x, y, hxy, rfl⟩
      have hmod : x.val % k ≠ y.val % k := fun hmod ↦ by
        let j : Fin k := ⟨x.val % k, Nat.mod_lt _ (by omega)⟩
        refine hXnot (mem_biUnion.mpr ⟨j, mem_univ j, mem_powersetCard.mpr ⟨fun z hz ↦ ?_,
          card_pair hxy⟩⟩)
        simp only [mem_insert, mem_singleton] at hz
        rcases hz with rfl | rfl
        · exact mem_filter.mpr ⟨mem_univ _, rfl⟩
        · exact mem_filter.mpr ⟨mem_univ _, hmod.symm⟩
      rw [codegree_nonMonoPartite_ne hxy hmod]
    rw [sum_congr rfl hval, sum_const, hPdiff_card, smul_eq_mul]
  rw [show (univ : Finset (Fin (k * t))).powersetCard 2 = P2 from rfl,
    ← sdiff_union_of_subset hPsame_sub, sum_union disjoint_sdiff_self_left,
    hsum_diff, hsum_same]

/-- **Asymptotic codegree-squared density of non-monochromatic `k`-partite `3`-uniform
hypergraphs**: for `1 ≤ k`,
`2 * (nonMonoPartite 3 k (k * t)).co2 / (k * t) ^ 4 → 1 - (2 * k - 1) / k ^ 3` as `t → ∞`. -/
theorem tendsto_co2Density_nonMonoPartite {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun t : ℕ ↦ 2 * ((nonMonoPartite 3 k (k * t)).co2 : ℝ) / ((k * t : ℕ) : ℝ) ^ 4)
      atTop (nhds (1 - (2 * (k : ℝ) - 1) / (k : ℝ) ^ 3)) := by
  have hk0 : (k : ℝ) ≠ 0 := by positivity
  have h1 : Tendsto (fun t : ℕ ↦ ((k * t - 2 : ℕ) : ℝ) / (t : ℝ)) atTop (nhds (k : ℝ)) := by
    have h := (tendsto_const_nhds (x := (k : ℝ))).sub
      ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hkt : 2 ≤ k * t := le_trans ht (Nat.le_mul_of_pos_left t (by omega))
    rw [Nat.cast_sub hkt, Nat.cast_mul, Nat.cast_ofNat, sub_div, mul_div_cancel_right₀ _ ht0]
  have h2 : Tendsto (fun t : ℕ ↦ ((t - 1 : ℕ) : ℝ) / (t : ℝ)) atTop (nhds 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub
      ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_natCast_atTop_atTop)
    rw [sub_zero] at h
    refine h.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with t ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    rw [Nat.cast_sub ht, Nat.cast_one, sub_div, div_self ht0]
  let c₁ : ℝ := (k : ℝ) * ((k : ℝ) - 1) / (k : ℝ) ^ 4
  let c₂ : ℝ := (k : ℝ) * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 4
  have hlim : Tendsto (fun t : ℕ ↦
      c₁ * (((k * t - 2 : ℕ) : ℝ) / (t : ℝ)) ^ 2 + c₂ * (((t - 1 : ℕ) : ℝ) / (t : ℝ)))
      atTop (nhds (c₁ * (k : ℝ) ^ 2 + c₂ * 1)) :=
    ((h1.pow 2).const_mul c₁).add (h2.const_mul c₂)
  have hlim_eq : c₁ * (k : ℝ) ^ 2 + c₂ * 1 = 1 - (2 * (k : ℝ) - 1) / (k : ℝ) ^ 3 := by
    dsimp only [c₁, c₂]; field_simp [hk0]; ring
  rw [hlim_eq] at hlim
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with t ht
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hk2 : (2 : ℝ) * (k.choose 2 : ℝ) = (k : ℝ) * ((k : ℝ) - 1) := by
    have hnat : (2 : ℝ) * (k.choose 2 : ℝ) = ((k * (k - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two k
    rw [hnat, Nat.cast_mul, Nat.cast_sub hk, Nat.cast_one]
  have ht2 : (2 : ℝ) * (t.choose 2 : ℝ) = (t : ℝ) * ((t : ℝ) - 1) := by
    have hnat : (2 : ℝ) * (t.choose 2 : ℝ) = ((t * (t - 1) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_choose_two t
    rw [hnat, Nat.cast_mul, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  have hco2 : ((nonMonoPartite 3 k (k * t)).co2 : ℝ) =
      (k.choose 2 : ℝ) * (t : ℝ) ^ 2 * ((k * t - 2 : ℕ) : ℝ) ^ 2 +
        (k : ℝ) * (t.choose 2 : ℝ) * (((k : ℝ) - 1) * (t : ℝ)) ^ 2 := by
    have hnat := co2_nonMonoPartite_mul hk t
    have hcast : ((nonMonoPartite 3 k (k * t)).co2 : ℝ) =
        (k.choose 2 : ℝ) * (t : ℝ) ^ 2 * ((k * t - 2 : ℕ) : ℝ) ^ 2 +
          (k : ℝ) * (t.choose 2 : ℝ) * (((k - 1 : ℕ) : ℝ) * (t : ℝ)) ^ 2 := by
      exact_mod_cast hnat
    rwa [Nat.cast_sub hk, Nat.cast_one] at hcast
  rw [hco2, mul_add]
  dsimp only [c₁, c₂]
  have hkt0 : ((k * t : ℕ) : ℝ) ^ 4 = (k : ℝ) ^ 4 * (t : ℝ) ^ 4 := by push_cast; ring
  rw [hkt0, Nat.cast_sub (by omega : 1 ≤ t), Nat.cast_one]
  calc (k : ℝ) * ((k : ℝ) - 1) / (k : ℝ) ^ 4 * (((k * t - 2 : ℕ) : ℝ) / (t : ℝ)) ^ 2 +
        (k : ℝ) * ((k : ℝ) - 1) ^ 2 / (k : ℝ) ^ 4 * (((t : ℝ) - 1) / (t : ℝ))
      = (2 * (k.choose 2 : ℝ) * (t : ℝ) ^ 2 * ((k * t - 2 : ℕ) : ℝ) ^ 2 +
          2 * ((k : ℝ) * (t.choose 2 : ℝ) * (((k : ℝ) - 1) * (t : ℝ)) ^ 2)) /
          ((k : ℝ) ^ 4 * (t : ℝ) ^ 4) := by
          rw [show (2 : ℝ) * ((k : ℝ) * (t.choose 2 : ℝ) * (((k : ℝ) - 1) * (t : ℝ)) ^ 2) =
              (k : ℝ) * (2 * (t.choose 2 : ℝ)) * (((k : ℝ) - 1) * (t : ℝ)) ^ 2 by ring,
            hk2, ht2]
          field_simp [hk0, ht0]
    _ = (2 * ((k.choose 2 : ℝ) * (t : ℝ) ^ 2 * ((k * t - 2 : ℕ) : ℝ) ^ 2) +
          2 * ((k : ℝ) * (t.choose 2 : ℝ) * (((k : ℝ) - 1) * (t : ℝ)) ^ 2)) /
          ((k : ℝ) ^ 4 * (t : ℝ) ^ 4) := by ring

/-- **Non-monochromatic `k`-partite codegree-squared Turán density lower bound**: for `1 ≤ k`
and `2 * k < s`, `1 - (2 * k - 1) / k ^ 3 ≤ singleCo2TuranDensity (complete 3 (Fin s))`. -/
theorem one_sub_le_singleCo2TuranDensity_complete {k s : ℕ} (hk : 1 ≤ k) (hs : 2 * k < s) :
    1 - (2 * (k : ℝ) - 1) / (k : ℝ) ^ 3 ≤ singleCo2TuranDensity (complete 3 (Fin s)) := by
  refine le_singleCo2TuranDensity_of_seq (fun t ↦ nonMonoPartite 3 k (k * t))
    (fun t ↦ not_embeds_complete_nonMonoPartite hk (by omega) (by omega)) ?_
    (by simpa [Fintype.card_fin] using tendsto_co2Density_nonMonoPartite hk)
  simpa [Fintype.card_fin] using tendsto_atTop_atTop.mpr
    fun b ↦ ⟨b, fun t ht ↦ le_trans ht (Nat.le_mul_of_pos_left t (by omega))⟩

end NonMonoPartiteCo2

/-! ### Non-vacuity and separation witnesses -/

section Witnesses

/-- Positive witness: the vertex link of `0` in `complete 3 (Fin 4)` contains a `3`-clique
`{1, 2, 3}`. -/
theorem exists_vertexLink_isNClique_complete_fin4 :
    ∃ t : Finset (Fin 4), ((complete 3 (Fin 4)).vertexLink 0).IsNClique 3 t := by
  refine ⟨{1, 2, 3}, ?_, by decide⟩
  intro x hx y hy hxy
  simp only [mem_coe, mem_insert, mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first | exact absurd rfl hxy | (rw [vertexLink_adj, mem_edges_complete]; decide)

/-- Negative witness: the vertex link of `0` in `empty 3 (Fin 4)` is `3`-clique-free. -/
theorem cliqueFree_vertexLink_empty_fin4 :
    ((empty 3 (Fin 4)).vertexLink 0).CliqueFree 3 := by
  intro t ht
  rcases Finset.one_lt_card.mp (by rw [ht.card_eq]; omega : 1 < #t) with ⟨x, hx, y, hy, hxy⟩
  have hadj := vertexLink_adj.mp (ht.isClique hx hy hxy)
  rw [edges_empty] at hadj; exact notMem_empty _ hadj.2.2.2

/-- Separation witness: `5 / 8 ≤ singleCo2TuranDensity (complete 3 (Fin 5))`. -/
theorem five_eighths_le_singleCo2TuranDensity_complete_three_five :
    (5 : ℝ) / 8 ≤ singleCo2TuranDensity (complete 3 (Fin 5)) := by
  have h := one_sub_le_singleCo2TuranDensity_complete (k := 2) (s := 5) (by omega) (by omega)
  norm_num at h; exact h

end Witnesses

end TauCeti.UniformHypergraph
