module

public import PaperLib.Combinatorics.ErdosHajnal.Basic
public import PaperLib.Combinatorics.StructuralDecomposition.PathNumber

import PaperLib.Combinatorics.Ramsey.DiagonalBounds
import PaperLib.Combinatorics.Ramsey.HypergraphRamsey

/-!
# The Galvin–Rival–Sands Theorem on Bounded Path Numbers

This module proves the Galvin–Rival–Sands theorem (1982) on finite simple graphs under standard
Lean axioms: forbidding an induced path `pathGraph r`, a clique of size `k`, and an induced
balanced complete bipartite graph `completeBipartiteGraph (Fin t) (Fin t)` uniformly bounds the
path number `G.pathNumber`, and hence every finite `(P_s, K_{t,t})`-free graph has `G.pathNumber`
bounded by a function of its clique number `G.cliqueNum`. Sharpness witnesses show that omitting
any one of the three forbidden configurations destroys the existence of a uniform path-number
bound.

## Main declarations

* `SimpleGraph.exists_pathNumber_le_of_pathGraph_completeGraph_biclique_free`: uniform upper bound
  on `G.pathNumber` for finite induced-`P_r`-free, `K_k`-free, induced-`K_{t,t}`-free graphs via
  `4`-uniform hypergraph Ramsey theory and two-color graph Ramsey theory.
* `SimpleGraph.galvin_rival_sands`: for every `s, t ≥ 1`, there exists `f : ℕ → ℕ` such that every
  finite induced-`P_s`-free and induced-`K_{t,t}`-free graph `G` satisfies
  `G.pathNumber ≤ f G.cliqueNum`.
* `SimpleGraph.not_exists_pathNumber_bound_without_pathGraph`,
  `SimpleGraph.not_exists_pathNumber_bound_without_clique`,
  `SimpleGraph.not_exists_pathNumber_bound_without_biclique`: sharpness witnesses via
  `pathGraph n`, `completeGraph (Fin n)`, and `completeBipartiteGraph (Fin n) (Fin n)`.

## References

* Maria Chudnovsky, Julien Codsi, Matjaž Krnc, Martin Milanič, *Excluding paths and bicliques*,
  arXiv:2607.13995 (2026) (source licensed under CC BY 4.0).
-/

public section

namespace SimpleGraph

section ProofHelpers

private def pathGraphCastLEEmb {m n : ℕ} (hmn : m ≤ n) : pathGraph m ↪g pathGraph n where
  toFun := Fin.castLE hmn
  inj' := Fin.castLE_injective hmn
  map_rel_iff' := by simp [pathGraph_adj]

private def minWalkPathGraphEmb {W : Type*} {H : SimpleGraph W} {u v : W}
    {p : H.Walk u v} (hp : p.length = H.dist u v) :
    pathGraph (p.length + 1) ↪g H where
  toFun i := p.getVert i.val
  inj' i j hij := Fin.ext <| (p.isPath_of_length_eq_dist hp).getVert_injOn
    (by simp [Nat.le_of_lt_succ i.isLt]) (by simp [Nat.le_of_lt_succ j.isLt]) hij
  map_rel_iff' {i j} := by
    change H.Adj (p.getVert i.val) (p.getVert j.val) ↔ (pathGraph (p.length + 1)).Adj i j
    rw [pathGraph_adj]
    refine ⟨fun hadj ↦ ?_, fun h ↦ ?_⟩
    · have step {a b : ℕ} (hab : a ≤ b) (ha : a ≤ p.length) (hb : b ≤ p.length)
          (h' : H.Adj (p.getVert a) (p.getVert b)) : a + 1 = b := by
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact (h'.ne rfl).elim
        · by_contra hne
          let q : H.Walk u v := (p.take a).append (Walk.cons h' (p.drop b))
          have hqlen : q.length < p.length := by
            simp only [q, Walk.length_append, Walk.length_cons, Walk.take_length,
              Walk.drop_length]
            omega
          have hdist : H.dist u v ≤ q.length := dist_le q
          omega
      rcases le_total i.val j.val with hij | hji
      · exact .inl (step hij (Nat.le_of_lt_succ i.isLt) (Nat.le_of_lt_succ j.isLt) hadj)
      · exact .inr (step hji (Nat.le_of_lt_succ j.isLt) (Nat.le_of_lt_succ i.isLt) hadj.symm)
    · rcases h with hij | hji
      · rw [← hij]; exact p.adj_getVert_succ (by omega)
      · rw [← hji]; exact (p.adj_getVert_succ (by omega)).symm

private lemma walk_mem_support_exists_getVert {W : Type*} {H : SimpleGraph W} :
    ∀ {u v w : W} (p : H.Walk u v), w ∈ p.support → ∃ k ≤ p.length, p.getVert k = w
  | _, _, _, .nil, hw => ⟨0, le_rfl, (List.mem_singleton.mp hw).symm⟩
  | _, _, _, .cons _ q, hw => by
    rcases List.mem_cons.mp hw with rfl | hmem
    · exact ⟨0, Nat.zero_le _, rfl⟩
    · obtain ⟨k, hk, hget⟩ := walk_mem_support_exists_getVert q hmem
      exact ⟨k + 1, Nat.succ_le_succ hk, hget⟩

private lemma reachable_induce_icc {V : Type*} {G : SimpleGraph V} {R : ℕ}
    (vp : Copy (pathGraph R) G) :
    ∀ {a b x y : Fin R} (hax : a ≤ x) (hxy : x ≤ y) (hyb : y ≤ b),
      (G.induce (vp '' Set.Icc a b)).Reachable
        ⟨vp x, x, ⟨hax, hxy.trans hyb⟩, rfl⟩
        ⟨vp y, y, ⟨hax.trans hxy, hyb⟩, rfl⟩ := by
  intro a b x y hax hxy hyb
  obtain ⟨d, hd⟩ : ∃ d, y.val - x.val = d := ⟨_, rfl⟩
  induction d generalizing x with
  | zero =>
    have hxeq : x = y := Fin.ext (by have := Fin.le_def.mp hxy; omega)
    subst hxeq; exact Reachable.rfl
  | succ d ih =>
    have hlt : x.val < y.val := by omega
    let x' : Fin R := ⟨x.val + 1, by have := y.isLt; omega⟩
    have hx'le : x' ≤ y := Fin.le_def.mpr (by dsimp [x']; omega)
    have hxx' : x ≤ x' := Fin.le_def.mpr (by dsimp [x']; omega)
    have hadj : (G.induce (vp '' Set.Icc a b)).Adj
        ⟨vp x, x, ⟨hax, hxy.trans hyb⟩, rfl⟩
        ⟨vp x', x', ⟨hax.trans hxx', hx'le.trans hyb⟩, rfl⟩ :=
      vp.toHom.map_rel' (pathGraph_adj.mpr (.inl rfl))
    exact hadj.reachable.trans (ih (hax.trans hxx') hx'le (by dsimp [x']; omega))

private def fourTupleOrderEmb {α : Type*} [LinearOrder α] {x₀ x₁ x₂ x₃ : α}
    (h01 : x₀ < x₁) (h12 : x₁ < x₂) (h23 : x₂ < x₃) : Fin 4 ↪o α :=
  OrderEmbedding.ofStrictMono
    (fun i : Fin 4 ↦ match i.val with | 0 => x₀ | 1 => x₁ | 2 => x₂ | _ => x₃)
    (fun ⟨i, hi⟩ ⟨j, hj⟩ hij ↦ by
      change i < j at hij
      match i, j, hi, hj, hij with
      | 0, 1, _, _, _ => exact h01
      | 0, 2, _, _, _ => exact h01.trans h12
      | 0, 3, _, _, _ => exact (h01.trans h12).trans h23
      | 1, 2, _, _, _ => exact h12
      | 1, 3, _, _, _ => exact h12.trans h23
      | 2, 3, _, _, _ => exact h23
      | 0, 0, _, _, hij | 1, 0, _, _, hij | 1, 1, _, _, hij | 2, 0, _, _, hij
      | 2, 1, _, _, hij | 2, 2, _, _, hij | 3, 0, _, _, hij | 3, 1, _, _, hij
      | 3, 2, _, _, hij | 3, 3, _, _, hij => omega
      | _ + 4, _, hi, _, _ => omega
      | _, _ + 4, _, hj, _ => omega)

private lemma mono_four_of_lt {α κ : Type*} [LinearOrder α]
    {c : {e : Finset α // e.card = 4} → κ} {A : κ} {S : Finset α} {M : ℕ}
    (hScard : S.card = M) (hmono : Finset.IsUniformMono 4 c A S)
    {i₀ i₁ i₂ i₃ : Fin M} (h01 : i₀ < i₁) (h12 : i₁ < i₂) (h23 : i₂ < i₃) :
    let z := S.orderEmbOfFin hScard
    ∃ (e : Finset α) (he : e.card = 4),
      c ⟨e, he⟩ = A ∧
      e.orderEmbOfFin he 0 = z i₀ ∧ e.orderEmbOfFin he 1 = z i₁ ∧
      e.orderEmbOfFin he 2 = z i₂ ∧ e.orderEmbOfFin he 3 = z i₃ := by
  intro z
  let g := fourTupleOrderEmb (z.strictMono h01) (z.strictMono h12) (z.strictMono h23)
  let e : Finset α := Finset.univ.map g.toEmbedding
  have he : e.card = 4 := by simp [e]
  have heS : e ⊆ S := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_map.mp hx
    fin_cases j <;> exact Finset.orderEmbOfFin_mem S hScard _
  let q := e.orderEmbOfFin he
  have hmem : ∀ k : Fin 4, ∃ j : Fin 4, g j = q k := fun k ↦ by
    obtain ⟨j, -, hj⟩ := Finset.mem_map.mp (Finset.orderEmbOfFin_mem e he k)
    exact ⟨j, hj⟩
  obtain ⟨j₀, hj₀⟩ := hmem 0
  obtain ⟨j₁, hj₁⟩ := hmem 1
  obtain ⟨j₂, hj₂⟩ := hmem 2
  obtain ⟨j₃, hj₃⟩ := hmem 3
  have hlt01 : j₀ < j₁ := g.lt_iff_lt.mp (by rw [hj₀, hj₁]; exact q.strictMono (by decide))
  have hlt12 : j₁ < j₂ := g.lt_iff_lt.mp (by rw [hj₁, hj₂]; exact q.strictMono (by decide))
  have hlt23 : j₂ < j₃ := g.lt_iff_lt.mp (by rw [hj₂, hj₃]; exact q.strictMono (by decide))
  have hj_vals : j₀ = 0 ∧ j₁ = 1 ∧ j₂ = 2 ∧ j₃ = 3 := by
    have := Fin.lt_def.mp hlt01; have := Fin.lt_def.mp hlt12; have := Fin.lt_def.mp hlt23
    have := j₃.isLt
    exact ⟨Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega), Fin.ext (by omega)⟩
  rcases hj_vals with ⟨rfl, rfl, rfl, rfl⟩
  exact ⟨e, he, Finset.isUniformMono_iff.mp hmono e he heS,
    hj₀.symm, hj₁.symm, hj₂.symm, hj₃.symm⟩

private lemma exists_indep_emb_of_cliqueFree {V : Type*} {G : SimpleGraph V} {k t K : ℕ}
    (hK : cliqueRamsey k t ≤ K) (hcf : G.CliqueFree k) (f : Fin K ↪ V) :
    ∃ g : Fin t ↪ Fin K, ∀ i j : Fin t, ¬ G.Adj (f (g i)) (f (g j)) := by
  classical
  have hK' : cliqueRamsey t k ≤ K := cliqueRamsey_comm k t ▸ hK
  have hR : (⊤ : SimpleGraph (Fin K)).IsEdgeRamsey₂
      (⊤ : SimpleGraph (Fin t)) (⊤ : SimpleGraph (Fin k)) := by
    have hemb : (⊤ : SimpleGraph (Fin (cliqueRamsey t k))) ⊑ (⊤ : SimpleGraph (Fin K)) :=
      ⟨{ toHom := { toFun := Fin.castLE hK', map_rel' := fun h ↦ (Fin.castLE_injective hK').ne h }
         injective' := Fin.castLE_injective hK' }⟩
    exact hemb.isEdgeRamsey₂ (isEdgeRamsey₂_top_cliqueRamsey t k)
  let H : SimpleGraph (Fin K) := G.comap f
  rcases isEdgeRamsey₂_iff.mp hR H.toTopEdgeLabeling with h0 | h1
  · rw [H.toTopEdgeLabeling_labelGraph_compl] at h0
    obtain ⟨g⟩ := h0
    refine ⟨g.toEmbedding, fun i j hadj ↦ ?_⟩
    have hij : i ≠ j := fun heq ↦ (G.ne_of_adj hadj) (congrArg (f ∘ g) heq)
    exact (g.toHom.map_rel' hij).2 hadj
  · rw [H.toTopEdgeLabeling_labelGraph] at h1
    obtain ⟨g⟩ := h1
    have htop : (⊤ : SimpleGraph (Fin k)) ⊑ G :=
      ⟨{ toHom := { toFun := fun i ↦ f (g i), map_rel' := fun h ↦ g.toHom.map_rel' h }
         injective' := f.injective.comp g.injective }⟩
    exact ((not_cliqueFree_iff_top_isContained k).mpr htop hcf).elim

private lemma pathNumber_eq_zero_of_pathGraph_one_free {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (pathGraph 1)) : G.pathNumber = 0 := by
  have hempty : IsEmpty V := by
    by_contra hne
    obtain ⟨v₀⟩ := not_isEmpty_iff.mp hne
    let emb : pathGraph 1 ↪g G :=
      { toFun := fun _ ↦ v₀
        inj' := fun i j _ ↦ Subsingleton.elim i j
        map_rel_iff' := fun {i j} ↦ by simp [Subsingleton.elim i j] }
    exact ((isInducedSubgraphFree_iff G (pathGraph 1)).mp hG).false emb
  exact G.pathNumber_of_isEmpty

private lemma pathNumber_le_one_of_pathGraph_two_free {V : Type*} [Finite V] {G : SimpleGraph V}
    (hG : G.IsInducedSubgraphFree (pathGraph 2)) : G.pathNumber ≤ 1 := by
  rw [pathNumber_le_one_iff_eq_bot]
  by_contra hne
  have hex : ∃ u v : V, G.Adj u v := by
    by_contra! h; apply hne; ext u v; simp [h u v]
  obtain ⟨u, v, hadj⟩ := hex
  let emb : pathGraph 2 ↪g G :=
    { toFun := fun i ↦ if i = 0 then u else v
      inj' := fun i j hij ↦ by
        fin_cases i <;> fin_cases j <;> simp_all [hadj.ne, hadj.ne.symm]
      map_rel_iff' := fun {i j} ↦ by
        change G.Adj (if i = 0 then u else v) (if j = 0 then u else v) ↔ _
        fin_cases i <;> fin_cases j
        · simp
        · simp [pathGraph_adj, hadj]
        · simp [pathGraph_adj, hadj.symm]
        · simp }
  exact ((isInducedSubgraphFree_iff G (pathGraph 2)).mp hG).false emb

private noncomputable def grsBound (r k t : ℕ) : ℕ :=
  if r = 1 then 0
  else if r = 2 then 1
  else
    let K := cliqueRamsey k t
    let M := max (4 * K) (r + 1)
    Finset.hypergraphRamsey 4 (fun _ : Fin (r - 1) → Fin (r - 1) → Bool ↦ M) - 1

private lemma pathNumber_le_grsBound_of_three_le {r k t : ℕ} (hr : 3 ≤ r)
    (hk : 1 ≤ k) (ht : 1 ≤ t) {V : Type*} [Finite V] (G : SimpleGraph V)
    (hPr : G.IsInducedSubgraphFree (pathGraph r))
    (hCk : G.CliqueFree k)
    (hB : G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t))) :
    G.pathNumber ≤
      Finset.hypergraphRamsey 4
        (fun _ : Fin (r - 1) → Fin (r - 1) → Bool ↦ max (4 * cliqueRamsey k t) (r + 1)) -
        1 := by
  classical
  let K := cliqueRamsey k t
  let M := max (4 * K) (r + 1)
  let κ := Fin (r - 1) → Fin (r - 1) → Bool
  let R := Finset.hypergraphRamsey 4 (fun _ : κ ↦ M)
  change G.pathNumber ≤ R - 1
  have hK1 : 1 ≤ K := (cliqueRamsey_one_left le_rfl).symm.trans_le (cliqueRamsey_mono hk ht)
  have hKram : cliqueRamsey k t ≤ K := le_rfl
  have hM4K : 4 * K ≤ M := le_max_left _ _
  have hMr1 : r + 1 ≤ M := le_max_right _ _
  have hne_κ : Nonempty κ := ⟨fun _ _ ↦ false⟩
  have hRam := Finset.isHypergraphRamsey_hypergraphRamsey 4 (fun _ : κ ↦ M)
  have hMR : M ≤ R := by
    obtain ⟨_, hle⟩ := Finset.exists_le_of_isHypergraphRamsey hRam
    exact hle
  have hR1 : 1 ≤ R := by omega
  by_contra! hgt
  have hRpn : R ≤ G.pathNumber := by omega
  obtain ⟨vp⟩ := (le_pathNumber_iff_pathGraph_isContained hR1).mp hRpn
  let v : Fin R ↪ V := vp.toEmbedding
  -- Minimum-length induced walk `W x y` inside `G.induce (v '' Set.Icc x y)` for `x ≤ y`.
  let W_ex : ∀ {x y : Fin R} (hxy : x ≤ y),
      ∃ p : (G.induce (v '' Set.Icc x y)).Walk
        ⟨v x, x, ⟨le_rfl, hxy⟩, rfl⟩ ⟨v y, y, ⟨hxy, le_rfl⟩, rfl⟩,
        p.length = (G.induce (v '' Set.Icc x y)).dist
          ⟨v x, x, ⟨le_rfl, hxy⟩, rfl⟩ ⟨v y, y, ⟨hxy, le_rfl⟩, rfl⟩ :=
    fun hxy ↦ (reachable_induce_icc vp le_rfl hxy le_rfl).exists_walk_length_eq_dist
  let W : ∀ {x y : Fin R} (hxy : x ≤ y),
      (G.induce (v '' Set.Icc x y)).Walk
        ⟨v x, x, ⟨le_rfl, hxy⟩, rfl⟩ ⟨v y, y, ⟨hxy, le_rfl⟩, rfl⟩ :=
    fun hxy ↦ (W_ex hxy).choose
  have hW_dist : ∀ {x y : Fin R} (hxy : x ≤ y),
      (W hxy).length = (G.induce (v '' Set.Icc x y)).dist
        ⟨v x, x, ⟨le_rfl, hxy⟩, rfl⟩ ⟨v y, y, ⟨hxy, le_rfl⟩, rfl⟩ :=
    fun hxy ↦ (W_ex hxy).choose_spec
  have hW_lt : ∀ {x y : Fin R} (hxy : x ≤ y), (W hxy).length + 1 ≤ r - 1 := by
    intro x y hxy
    by_contra! hge
    have hr_le : r ≤ (W hxy).length + 1 := by omega
    let emb : pathGraph r ↪g G :=
      ((pathGraphCastLEEmb hr_le).trans (minWalkPathGraphEmb (hW_dist hxy))).trans
        (Embedding.induce _)
    exact ((isInducedSubgraphFree_iff G (pathGraph r)).mp hPr).false emb
  -- Padded vertex map `u x y a : V` of length `r - 1`.
  let u : Fin R → Fin R → Fin (r - 1) → V := fun x y a ↦
    if hxy : x ≤ y then
      if a.val ≤ (W hxy).length then ((W hxy).getVert a.val).val else v y
    else v y
  have hu_mem : ∀ {x y : Fin R} (hxy : x ≤ y) (a : Fin (r - 1)),
      u x y a ∈ v '' Set.Icc x y := by
    intro x y hxy a
    dsimp only [u]
    split_ifs
    · exact ((W hxy).getVert a.val).property
    · exact ⟨y, ⟨hxy, le_rfl⟩, rfl⟩
  have hu_surj : ∀ {x y : Fin R} (hxy : x ≤ y) {w : ↑(v '' Set.Icc x y)},
      w ∈ (W hxy).support → ∃ a : Fin (r - 1), u x y a = w.val := by
    intro x y hxy w hw
    obtain ⟨k, hk, hget⟩ := walk_mem_support_exists_getVert (W hxy) hw
    have hlt := hW_lt hxy
    refine ⟨⟨k, by omega⟩, ?_⟩
    simp only [u, hxy, ↓reduceDIte, hk, ↓reduceIte, hget]
  -- Color 4-element subsets of `Fin R` by the `(r - 1) × (r - 1)` adjacency matrix.
  let c : {e : Finset (Fin R) // e.card = 4} → κ := fun e a b ↦
    let q := e.val.orderEmbOfFin e.property
    decide (G.Adj (u (q 0) (q 1) a) (u (q 2) (q 3) b))
  obtain ⟨A, S, hScard, hmono⟩ := Finset.isHypergraphRamsey_iff.mp hRam c
  let z : Fin M ↪o Fin R := S.orderEmbOfFin hScard
  have hmono4 : ∀ {i₀ i₁ i₂ i₃ : Fin M}, i₀ < i₁ → i₁ < i₂ → i₂ < i₃ →
      ∀ a b : Fin (r - 1),
        decide (G.Adj (u (z i₀) (z i₁) a) (u (z i₂) (z i₃) b)) = A a b := by
    intro i₀ i₁ i₂ i₃ h01 h12 h23 a b
    obtain ⟨e, he, hce, hq0, hq1, hq2, hq3⟩ := mono_four_of_lt hScard hmono h01 h12 h23
    have h := congrFun (congrFun hce a) b
    dsimp only [c] at h
    rwa [hq0, hq1, hq2, hq3] at h
  by_cases hcase : ∃ a b : Fin (r - 1), A a b = true
  · -- Case 1: Some entry `(a, b)` of `A` is `true`; extract `K_{t, t}`.
    obtain ⟨a, b, hab⟩ := hcase
    let pairPt (m : ℕ) (hm : 2 * m + 1 < M) (q : Fin (r - 1)) : V :=
      u (z ⟨2 * m, by omega⟩) (z ⟨2 * m + 1, hm⟩) q
    have hpairPt_ne : ∀ {m₁ m₂ : ℕ} (hm₁ : 2 * m₁ + 1 < M) (hm₂ : 2 * m₂ + 1 < M)
        (q₁ q₂ : Fin (r - 1)), m₁ ≠ m₂ → pairPt m₁ hm₁ q₁ ≠ pairPt m₂ hm₂ q₂ := by
      intro m₁ m₂ hm₁ hm₂ q₁ q₂ hne heq
      obtain ⟨p₁, hp₁, hxp₁⟩ :=
        hu_mem (z.monotone (Fin.mk_le_mk.mpr (by omega)) :
          z ⟨2 * m₁, by omega⟩ ≤ z ⟨2 * m₁ + 1, hm₁⟩) q₁
      obtain ⟨p₂, hp₂, hxp₂⟩ :=
        hu_mem (z.monotone (Fin.mk_le_mk.mpr (by omega)) :
          z ⟨2 * m₂, by omega⟩ ≤ z ⟨2 * m₂ + 1, hm₂⟩) q₂
      have hp_eq : p₁ = p₂ := v.injective ((hxp₁.trans heq).trans hxp₂.symm)
      subst hp_eq
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hzlt : z ⟨2 * m₁ + 1, hm₁⟩ < z ⟨2 * m₂, by omega⟩ :=
          z.strictMono (Fin.mk_lt_mk.mpr (by omega))
        exact not_le_of_gt (lt_of_le_of_lt hp₁.2 hzlt) hp₂.1
      · have hzlt : z ⟨2 * m₂ + 1, hm₂⟩ < z ⟨2 * m₁, by omega⟩ :=
          z.strictMono (Fin.mk_lt_mk.mpr (by omega))
        exact not_le_of_gt (lt_of_le_of_lt hp₂.2 hzlt) hp₁.1
    let xL : Fin K ↪ V :=
      { toFun := fun i ↦ pairPt i.val (by omega) a
        inj' := fun i₁ i₂ heq ↦ by
          by_contra hne
          exact hpairPt_ne (by omega) (by omega) a a (Fin.val_ne_of_ne hne) heq }
    let yR : Fin K ↪ V :=
      { toFun := fun j ↦ pairPt (K + j.val) (by omega) b
        inj' := fun j₁ j₂ heq ↦ by
          by_contra hne
          have hne_val : K + j₁.val ≠ K + j₂.val := by
            have := Fin.val_ne_of_ne hne; omega
          exact hpairPt_ne (by omega) (by omega) b b hne_val heq }
    have hxLyR_ne : ∀ (i j : Fin K), xL i ≠ yR j := fun i j ↦
      hpairPt_ne (by omega) (by omega) a b (by omega)
    have hxLyR_adj : ∀ (i j : Fin K), G.Adj (xL i) (yR j) := by
      intro i j
      have hdec := hmono4
        (i₀ := ⟨2 * i.val, by omega⟩) (i₁ := ⟨2 * i.val + 1, by omega⟩)
        (i₂ := ⟨2 * (K + j.val), by omega⟩) (i₃ := ⟨2 * (K + j.val) + 1, by omega⟩)
        (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) a b
      exact of_decide_eq_true (hdec.trans hab)
    obtain ⟨IL, hIL⟩ := exists_indep_emb_of_cliqueFree hKram hCk xL
    obtain ⟨IR, hIR⟩ := exists_indep_emb_of_cliqueFree hKram hCk yR
    let bicliqueEmb : completeBipartiteGraph (Fin t) (Fin t) ↪g G :=
      { toFun := Sum.elim (fun i ↦ xL (IL i)) (fun j ↦ yR (IR j))
        inj' := Sum.elim_injective.mpr ⟨xL.injective.comp IL.injective,
          yR.injective.comp IR.injective, fun i j ↦ hxLyR_ne (IL i) (IR j)⟩
        map_rel_iff' := fun {p q} ↦ by
          rcases p with i | j <;> rcases q with i' | j'
          · simp [completeBipartiteGraph, hIL i i']
          · simp [completeBipartiteGraph, hxLyR_adj (IL i) (IR j')]
          · simp [completeBipartiteGraph, (hxLyR_adj (IL i') (IR j)).symm]
          · simp [completeBipartiteGraph, hIR j j'] }
    exact ((isInducedSubgraphFree_iff G _).mp hB).false bicliqueEmb
  · -- Case 2: Every entry of `A` is `false`; extract an induced `pathGraph r` inside `U`.
    push Not at hcase
    have hA_false : ∀ p q : Fin (r - 1), A p q = false := fun p q ↦
      Bool.eq_false_iff.mpr (hcase p q)
    let zm (m : ℕ) (hm : m ≤ r) : Fin R := z ⟨m, by omega⟩
    have hzm_le (a : ℕ) (ha : a < r) : zm a (by omega) ≤ zm (a + 1) (by omega) :=
      z.monotone (Fin.mk_le_mk.mpr (by omega))
    let pSeg (a : Fin r) := W (hzm_le a.val a.isLt)
    let U : Set V := {x : V | ∃ a : Fin r, x ∈ (pSeg a).support.map Subtype.val}
    have hzm_mem_U : ∀ (m : ℕ) (hm : m ≤ r), v (zm m hm) ∈ U := by
      intro m hm
      rcases eq_or_lt_of_le hm with hmr | hlt
      · subst m
        refine ⟨⟨r - 1, by omega⟩, List.mem_map.mpr ?_⟩
        have heq : zm ((r - 1) + 1) (by omega) = zm r hm := by
          dsimp only [zm]; congr 1; exact Fin.ext (by dsimp; omega)
        refine ⟨⟨v (zm ((r - 1) + 1) (by omega)), _, ⟨hzm_le (r - 1) (by omega), le_rfl⟩, rfl⟩,
          Walk.end_mem_support _, by simp [heq]⟩
      · exact ⟨⟨m, hlt⟩, List.mem_map.mpr ⟨_, Walk.start_mem_support _, rfl⟩⟩
    have hseg_reach : ∀ (a : ℕ) (ha : a < r),
        (G.induce U).Reachable
          ⟨v (zm a (by omega)), hzm_mem_U a (by omega)⟩
          ⟨v (zm (a + 1) (by omega)), hzm_mem_U (a + 1) (by omega)⟩ := by
      intro a ha
      let fInd :=
        (Embedding.induce (G := G) (v '' Set.Icc (zm a (by omega)) (zm (a + 1) (by omega)))).toHom
      have hwG_supp : ∀ x ∈ ((pSeg ⟨a, ha⟩).map fInd).support, x ∈ U := fun x hx ↦
        ⟨⟨a, ha⟩, Walk.support_map fInd (pSeg ⟨a, ha⟩) ▸ hx⟩
      exact ⟨((pSeg ⟨a, ha⟩).map fInd).induce U hwG_supp⟩
    have hreach_0_m : ∀ (m : ℕ) (hm : m ≤ r),
        (G.induce U).Reachable
          ⟨v (zm 0 (by omega)), hzm_mem_U 0 (by omega)⟩
          ⟨v (zm m hm), hzm_mem_U m hm⟩ := by
      intro m
      induction m with
      | zero => intro _; exact Reachable.rfl
      | succ m ih =>
        intro hm
        exact (ih (by omega)).trans (hseg_reach m (by omega))
    set u₀ : U := ⟨v (zm 0 (by omega)), hzm_mem_U 0 (by omega)⟩
    set u_r : U := ⟨v (zm r le_rfl), hzm_mem_U r le_rfl⟩
    obtain ⟨Q, hQdist⟩ := (hreach_0_m r le_rfl).exists_walk_length_eq_dist
    have hex_seg : ∀ w : U,
        ∃ a : ℕ, ∃ ha : a < r, w.val ∈ (pSeg ⟨a, ha⟩).support.map Subtype.val := by
      intro w
      obtain ⟨a, ha⟩ := w.property
      exact ⟨a.val, a.isLt, ha⟩
    let φ : U → ℕ := fun w ↦ Nat.find (hex_seg w)
    have hφ_spec : ∀ w : U,
        ∃ ha : φ w < r, w.val ∈ (pSeg ⟨φ w, ha⟩).support.map Subtype.val :=
      fun w ↦ Nat.find_spec (hex_seg w)
    have hφ_u0 : φ u₀ = 0 := by
      have h0 : ∃ ha : 0 < r, u₀.val ∈ (pSeg ⟨0, ha⟩).support.map Subtype.val :=
        ⟨by omega, List.mem_map.mpr ⟨_, Walk.start_mem_support _, rfl⟩⟩
      exact Nat.eq_zero_of_le_zero (Nat.find_le h0)
    have hφ_ur : φ u_r = r - 1 := by
      obtain ⟨ha, hmem⟩ := hφ_spec u_r
      obtain ⟨y, -, hyval⟩ := List.mem_map.mp hmem
      obtain ⟨p, hp, hpv⟩ := y.property
      have hp_eq : p = zm r le_rfl := v.injective (hpv.trans hyval)
      subst hp_eq
      have hz_le : z ⟨r, by omega⟩ ≤ z ⟨φ u_r + 1, by omega⟩ := hp.2
      have hr_le : r ≤ φ u_r + 1 := Fin.le_def.mp (z.map_rel_iff.mp hz_le)
      omega
    have hφ_step : ∀ {w₁ w₂ : U}, (G.induce U).Adj w₁ w₂ → φ w₂ ≤ φ w₁ + 1 := by
      intro w₁ w₂ hadj
      by_contra! hgt2
      obtain ⟨ha, hmem₁⟩ := hφ_spec w₁
      obtain ⟨hc, hmem₂⟩ := hφ_spec w₂
      obtain ⟨y₁, hy₁, hy₁val⟩ := List.mem_map.mp hmem₁
      obtain ⟨y₂, hy₂, hy₂val⟩ := List.mem_map.mp hmem₂
      obtain ⟨q₁, hq₁⟩ := hu_surj (hzm_le (φ w₁) ha) hy₁
      obtain ⟨q₂, hq₂⟩ := hu_surj (hzm_le (φ w₂) hc) hy₂
      have hdec := hmono4
        (i₀ := ⟨φ w₁, by omega⟩) (i₁ := ⟨φ w₁ + 1, by omega⟩)
        (i₂ := ⟨φ w₂, by omega⟩) (i₃ := ⟨φ w₂ + 1, by omega⟩)
        (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega))
        (Fin.mk_lt_mk.mpr (by omega)) q₁ q₂
      change decide (G.Adj (u (zm (φ w₁) (by omega)) (zm (φ w₁ + 1) (by omega)) q₁)
        (u (zm (φ w₂) (by omega)) (zm (φ w₂ + 1) (by omega)) q₂)) = A q₁ q₂ at hdec
      rw [hq₁, hy₁val, hq₂, hy₂val, hA_false] at hdec
      exact of_decide_eq_false hdec hadj
    have hφ_walk : ∀ {x y : U} (q : (G.induce U).Walk x y), φ y ≤ φ x + q.length := by
      intro x y q
      induction q with
      | nil => simp
      | cons hadj rest ih =>
        have hstep := hφ_step hadj
        simp only [Walk.length_cons]
        omega
    have hr_le_Q : r ≤ Q.length + 1 := by
      have hQ : φ u_r ≤ φ u₀ + Q.length := hφ_walk Q
      rw [hφ_ur, hφ_u0] at hQ
      omega
    let embQ : pathGraph r ↪g G :=
      ((pathGraphCastLEEmb hr_le_Q).trans (minWalkPathGraphEmb hQdist)).trans
        (Embedding.induce U)
    exact ((isInducedSubgraphFree_iff G (pathGraph r)).mp hPr).false embQ

end ProofHelpers

section MainTheorems

/-- Uniform path-number bound for finite graphs forbidding an induced path `pathGraph r`, a clique
of order `k`, and an induced balanced biclique `completeBipartiteGraph (Fin t) (Fin t)`. -/
theorem exists_pathNumber_le_of_pathGraph_completeGraph_biclique_free {r k t : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (ht : 1 ≤ t) :
    ∃ N : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (pathGraph r) → G.CliqueFree k →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) → G.pathNumber ≤ N := by
  refine ⟨grsBound r k t, fun G hPr hCk hB ↦ ?_⟩
  dsimp only [grsBound]
  split_ifs with hr1 hr2
  · subst hr1
    exact (pathNumber_eq_zero_of_pathGraph_one_free hPr).le
  · subst hr2
    exact pathNumber_le_one_of_pathGraph_two_free hPr
  · exact pathNumber_le_grsBound_of_three_le (by omega) hk ht G hPr hCk hB

/-- **Galvin–Rival–Sands theorem** (1982): for every `s ≥ 1` and `t ≥ 1`, there exists a function
`f : ℕ → ℕ` such that every finite graph `G` forbidding `pathGraph s` and
`completeBipartiteGraph (Fin t) (Fin t)` as induced subgraphs satisfies
`G.pathNumber ≤ f G.cliqueNum`. -/
theorem galvin_rival_sands {s t : ℕ} (hs : 1 ≤ s) (ht : 1 ≤ t) :
    ∃ f : ℕ → ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (pathGraph s) →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin t) (Fin t)) →
      G.pathNumber ≤ f G.cliqueNum := by
  choose f hf using fun ω : ℕ ↦
    exists_pathNumber_le_of_pathGraph_completeGraph_biclique_free hs (Nat.succ_pos ω) ht
  refine ⟨f, fun G hPs hB ↦ hf G.cliqueNum G hPs (fun S hS ↦ ?_) hB⟩
  have hle := hS.isClique.card_le_cliqueNum
  have hcard := hS.card_eq
  omega

end MainTheorems

section SharpnessWitnesses

private lemma cliqueFree_three_pathGraph (n : ℕ) : (pathGraph n).CliqueFree 3 := by
  rw [← not_not (a := (pathGraph n).CliqueFree 3), not_cliqueFree_iff_top_isContained]
  rintro ⟨f⟩
  have h01 := pathGraph_adj.mp (f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1))
  have h12 := pathGraph_adj.mp (f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2))
  have h02 := pathGraph_adj.mp (f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2))
  omega

private lemma isInducedSubgraphFree_pathGraph_biclique_two (n : ℕ) :
    (pathGraph n).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  let a₀ := f (.inl 0)
  let a₁ := f (.inl 1)
  let b₀ := f (.inr 0)
  let b₁ := f (.inr 1)
  have ha_ne : a₀.val ≠ a₁.val := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have hb_ne : b₀.val ≠ b₁.val := Fin.val_ne_of_ne (f.injective.ne (by decide))
  have ha0b0 := pathGraph_adj.mp (f.map_rel_iff.mpr (by simp [completeBipartiteGraph] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr 0)))
  have ha1b0 := pathGraph_adj.mp (f.map_rel_iff.mpr (by simp [completeBipartiteGraph] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 1) (.inr 0)))
  have ha0b1 := pathGraph_adj.mp (f.map_rel_iff.mpr (by simp [completeBipartiteGraph] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inr 1)))
  have ha1b1 := pathGraph_adj.mp (f.map_rel_iff.mpr (by simp [completeBipartiteGraph] :
    (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 1) (.inr 1)))
  change a₀.val + 1 = b₀.val ∨ b₀.val + 1 = a₀.val at ha0b0
  change a₁.val + 1 = b₀.val ∨ b₀.val + 1 = a₁.val at ha1b0
  change a₀.val + 1 = b₁.val ∨ b₁.val + 1 = a₀.val at ha0b1
  change a₁.val + 1 = b₁.val ∨ b₁.val + 1 = a₁.val at ha1b1
  omega

private lemma isInducedSubgraphFree_completeGraph_pathGraph_three (n : ℕ) :
    (completeGraph (Fin n)).IsInducedSubgraphFree (pathGraph 3) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hadj : (completeGraph (Fin n)).Adj (f 0) (f 2) := f.injective.ne (by decide)
  have hp : (pathGraph 3).Adj 0 2 := f.map_rel_iff.mp hadj
  simp [pathGraph_adj] at hp

private lemma isInducedSubgraphFree_completeGraph_biclique_two (n : ℕ) :
    (completeGraph (Fin n)).IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have hadj : (completeGraph (Fin n)).Adj (f (.inl 0)) (f (.inl 1)) :=
    f.injective.ne (by decide)
  have hb : (completeBipartiteGraph (Fin 2) (Fin 2)).Adj (.inl 0) (.inl 1) :=
    f.map_rel_iff.mp hadj
  simp [completeBipartiteGraph] at hb

private lemma isInducedSubgraphFree_biclique_pathGraph_four (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).IsInducedSubgraphFree (pathGraph 4) := by
  rw [isInducedSubgraphFree_iff]
  refine ⟨fun f ↦ ?_⟩
  have h01 := f.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 0 1)
  have h12 := f.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 1 2)
  have h23 := f.map_rel_iff.mpr (by decide : (pathGraph 4).Adj 2 3)
  have h03 : ¬ (completeBipartiteGraph (Fin n) (Fin n)).Adj (f 0) (f 3) := by
    rw [f.map_rel_iff]; simp [pathGraph_adj]
  rcases h0 : f 0 with a₀ | b₀ <;> rcases h1 : f 1 with a₁ | b₁ <;>
    rcases h2 : f 2 with a₂ | b₂ <;> rcases h3 : f 3 with a₃ | b₃ <;>
    simp_all [completeBipartiteGraph]

private lemma cliqueFree_three_biclique (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).CliqueFree 3 := by
  rw [← not_not (a := (completeBipartiteGraph (Fin n) (Fin n)).CliqueFree 3),
    not_cliqueFree_iff_top_isContained]
  rintro ⟨f⟩
  have h01 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (f 0) (f 1) :=
    f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 1)
  have h12 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (f 1) (f 2) :=
    f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 1 2)
  have h02 : (completeBipartiteGraph (Fin n) (Fin n)).Adj (f 0) (f 2) :=
    f.toHom.map_rel' (by decide : (⊤ : SimpleGraph (Fin 3)).Adj 0 2)
  rcases h0 : f 0 with a₀ | b₀ <;> rcases h1 : f 1 with a₁ | b₁ <;>
    rcases h2 : f 2 with a₂ | b₂ <;> simp_all [completeBipartiteGraph]

/-- Sharpness of forbidding an induced path: there is no uniform upper bound on `G.pathNumber`
across finite triangle-free (`CliqueFree 3`), induced-`K_{2,2}`-free graphs, witnessed by the path
graphs `pathGraph n`. -/
theorem not_exists_pathNumber_bound_without_pathGraph :
    ¬ ∃ N : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.CliqueFree 3 →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) → G.pathNumber ≤ N := by
  rintro ⟨N, hN⟩
  let G₀ := pathGraph (N + 1)
  let iso : G₀.comap Equiv.ulift ≃g G₀ := Iso.comap Equiv.ulift G₀
  have hcf : (G₀.comap Equiv.ulift).CliqueFree 3 :=
    (cliqueFree_three_pathGraph (N + 1)).comap iso.isContained
  have hbic : (G₀.comap Equiv.ulift).IsInducedSubgraphFree
      (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    (iso.isInducedSubgraphFree_iff_left _).mpr (isInducedSubgraphFree_pathGraph_biclique_two _)
  have hle := hN (G₀.comap Equiv.ulift) hcf hbic
  rw [iso.pathNumber_eq, pathNumber_pathGraph] at hle
  omega

/-- Sharpness of bounding the clique number: there is no uniform upper bound on `G.pathNumber`
across finite induced-`P_3`-free, induced-`K_{2,2}`-free graphs, witnessed by the complete graphs
`completeGraph (Fin n)`. -/
theorem not_exists_pathNumber_bound_without_clique :
    ¬ ∃ N : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (pathGraph 3) →
      G.IsInducedSubgraphFree (completeBipartiteGraph (Fin 2) (Fin 2)) → G.pathNumber ≤ N := by
  rintro ⟨N, hN⟩
  let G₀ := completeGraph (Fin (N + 1))
  let iso : G₀.comap Equiv.ulift ≃g G₀ := Iso.comap Equiv.ulift G₀
  have hp3 : (G₀.comap Equiv.ulift).IsInducedSubgraphFree (pathGraph 3) :=
    (iso.isInducedSubgraphFree_iff_left _).mpr
      (isInducedSubgraphFree_completeGraph_pathGraph_three _)
  have hbic : (G₀.comap Equiv.ulift).IsInducedSubgraphFree
      (completeBipartiteGraph (Fin 2) (Fin 2)) :=
    (iso.isInducedSubgraphFree_iff_left _).mpr
      (isInducedSubgraphFree_completeGraph_biclique_two _)
  have hle := hN (G₀.comap Equiv.ulift) hp3 hbic
  rw [iso.pathNumber_eq, show G₀ = (⊤ : SimpleGraph (Fin (N + 1))) from rfl,
    pathNumber_top, Nat.card_fin] at hle
  omega

/-- Sharpness of forbidding an induced balanced biclique: there is no uniform upper bound on
`G.pathNumber` across finite induced-`P_4`-free, triangle-free (`CliqueFree 3`) graphs, witnessed
by the balanced complete bipartite graphs `completeBipartiteGraph (Fin n) (Fin n)`. -/
theorem not_exists_pathNumber_bound_without_biclique :
    ¬ ∃ N : ℕ, ∀ {V : Type*} [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (pathGraph 4) → G.CliqueFree 3 → G.pathNumber ≤ N := by
  rintro ⟨N, hN⟩
  let G₀ := completeBipartiteGraph (Fin (N + 1)) (Fin (N + 1))
  let iso : G₀.comap Equiv.ulift ≃g G₀ := Iso.comap Equiv.ulift G₀
  have hp4 : (G₀.comap Equiv.ulift).IsInducedSubgraphFree (pathGraph 4) :=
    (iso.isInducedSubgraphFree_iff_left _).mpr (isInducedSubgraphFree_biclique_pathGraph_four _)
  have hcf : (G₀.comap Equiv.ulift).CliqueFree 3 :=
    (cliqueFree_three_biclique (N + 1)).comap iso.isContained
  have hle := hN (G₀.comap Equiv.ulift) hp4 hcf
  rw [iso.pathNumber_eq, pathNumber_completeBipartiteGraph_self] at hle
  omega

end SharpnessWitnesses

end SimpleGraph
