module

public import PaperLib.AlgebraicTopology.SimplicialComplex.CliqueComplex
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisContractibility
public import PaperLib.GroupTheory.Geometric.RightAngledArtin.DavisCubes
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Ends.Defs

import TauCeti.GroupTheory.Coxeter.Matsumoto
import TauCeti.GroupTheory.Coxeter.Parabolic.Basic
import TauCeti.GroupTheory.Coxeter.Parabolic.Product
import TauCeti.GroupTheory.Coxeter.StrongExchange

/-!
# The Davis Complex: Vertex Links, Isolated Corners, and Ends

For a simple graph `Γ : SimpleGraph V`, this module re-exports `DavisCubes` and
`DavisContractibility`, identifies vertex links in `D_Γ` with the clique complex
`Γ.cliqueComplex`, and proves the no-isolated-corners, no-disconnecting-cubes, and
one-endedness properties (`Nonempty (Unique Γ.davisOneSkeleton.end)`) of `D_Γ`. Torsion-free
finite-index normal quotients `D_Γ / Λ` live in `DavisQuotient`.

## Main declarations

- **Vertex links and isolated corners**: `SimpleGraph.davisVertexLinkOrderIso`,
  `SimpleGraph.no_isolated_corners_davisCubes`.
- **Disconnecting cubes and ends**: `SimpleGraph.connected_davisOneSkeleton`,
  `SimpleGraph.exists_walk_avoiding_cube_dist_le_two`,
  `SimpleGraph.no_disconnecting_cubes_davisCubes`,
  `SimpleGraph.exists_walk_length_gt_of_length_gt`, `SimpleGraph.one_ended_davisCubes`,
  `SimpleGraph.nonempty_unique_end_davisOneSkeleton`.
-/

public section

noncomputable section

open TauCeti

namespace SimpleGraph

/-! ### Vertex links, isolated corners, disconnecting cubes, and ends -/

section VertexLinksAndEnds

variable {V : Type*} (Γ : SimpleGraph V)

/-- The link poset of proper Davis cubes containing a vertex `{w}` is order-isomorphic to the face
poset of the clique complex `Γ.cliqueComplex`. -/
def davisVertexLinkOrderIso (w : Γ.RightAngledCoxeterGroup) :
    {σ : Finset Γ.RightAngledCoxeterGroup // σ ∈ Γ.davisCubes ∧ {w} ⊂ σ} ≃o
      {S : Finset V // S ∈ Γ.cliqueComplex} where
  toFun σ :=
    let S := (Γ.exists_davisCube_eq σ.property.1 (σ.property.2.subset
        (Finset.mem_singleton_self w))).choose
    have hspec := (Γ.exists_davisCube_eq σ.property.1
      (σ.property.2.subset (Finset.mem_singleton_self w))).choose_spec
    ⟨S, SimpleGraph.mem_cliqueComplex_iff.mpr ⟨by
      by_contra hem
      rw [Finset.not_nonempty_iff_eq_empty] at hem
      have hchoose : (Γ.exists_davisCube_eq σ.property.1
          (σ.property.2.subset (Finset.mem_singleton_self w))).choose = ∅ := hem
      apply σ.property.2.ne
      rw [hspec.2]
      ext x
      rw [Finset.mem_singleton, Γ.mem_davisCube_iff hspec.1, hchoose, Finset.coe_empty,
        CoxeterSystem.parabolic_empty, Subgroup.mem_bot, inv_mul_eq_one, eq_comm], hspec.1⟩⟩
  invFun S :=
    have hS := SimpleGraph.mem_cliqueComplex_iff.mp S.property
    ⟨Γ.davisCube w S.val hS.2, Γ.davisCube_mem_davisCubes w S.val hS.2, by
      refine Finset.ssubset_iff_subset_ne.mpr
        ⟨Finset.singleton_subset_iff.mpr (Γ.self_mem_davisCube w S.val hS.2), fun h ↦ ?_⟩
      obtain ⟨s, hs⟩ := hS.1
      have hmem : w * Γ.racgSimple s ∈ Γ.davisCube w S.val hS.2 := by
        rw [Γ.mem_davisCube_iff, inv_mul_cancel_left, Γ.racgSimple_def]
        exact Γ.rightAngledCoxeterSystem.simple_mem_parabolic hs
      rw [← h, Finset.mem_singleton] at hmem
      have h1 : Γ.racgSimple s = 1 := mul_left_cancel (hmem.trans (mul_one w).symm)
      have hlen := Γ.rightAngledCoxeterSystem.length_simple s
      rw [← Γ.racgSimple_def, h1, Γ.rightAngledCoxeterSystem.length_one] at hlen
      omega⟩
  left_inv σ := by
    ext x
    have hspec := (Γ.exists_davisCube_eq σ.property.1
      (σ.property.2.subset (Finset.mem_singleton_self w))).choose_spec
    dsimp only
    rw [← hspec.2]
  right_inv S := by
    ext x
    have hS := SimpleGraph.mem_cliqueComplex_iff.mp S.property
    let σ' := Γ.davisCube w S.val hS.2
    have hσ' : σ' ∈ Γ.davisCubes := Γ.davisCube_mem_davisCubes w S.val hS.2
    have hwσ' : w ∈ σ' := Γ.self_mem_davisCube w S.val hS.2
    have hspec := (Γ.exists_davisCube_eq hσ' hwσ').choose_spec
    have heq := Γ.davisCube_inj_clique hspec.1 hS.2 hspec.2.symm
    simp only [heq]
  map_rel_iff' {σ₁ σ₂} := by
    have h1 := (Γ.exists_davisCube_eq σ₁.property.1
      (σ₁.property.2.subset (Finset.mem_singleton_self w))).choose_spec
    have h2 := (Γ.exists_davisCube_eq σ₂.property.1
      (σ₂.property.2.subset (Finset.mem_singleton_self w))).choose_spec
    change (Γ.exists_davisCube_eq σ₁.property.1
      (σ₁.property.2.subset (Finset.mem_singleton_self w))).choose ⊆
        (Γ.exists_davisCube_eq σ₂.property.1
          (σ₂.property.2.subset (Finset.mem_singleton_self w))).choose ↔
      (σ₁ : Finset Γ.RightAngledCoxeterGroup) ⊆ σ₂
    rw [← Γ.davisCube_subset_davisCube_iff h1.1 h2.1 (w := w), ← h1.2, ← h2.2]

private lemma racgSimple_notMem_davisCube {u : Γ.RightAngledCoxeterGroup} {S : Finset V}
    (hS : Γ.IsClique (S : Set V)) {v : Γ.RightAngledCoxeterGroup}
    (hv : v ∈ Γ.davisCube u S hS) {t : V} (ht : t ∉ S) :
    v * Γ.racgSimple t ∉ Γ.davisCube u S hS := by
  classical
  intro hmem
  have hv_par := (Γ.mem_davisCube_iff hS).mp hv
  have hvt_par := (Γ.mem_davisCube_iff hS).mp hmem
  have hst : Γ.racgSimple t ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
    have : Γ.racgSimple t = (u⁻¹ * v)⁻¹ * (u⁻¹ * (v * Γ.racgSimple t)) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hv_par) hvt_par
  obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hst
  rw [← Γ.racgProd_singleton t] at hTeq
  have htT : {t} = T := Γ.racgProd_inj (by simp) hT hTeq
  exact ht (by simpa [← htT] using hTS)

private lemma adj_racgSimple (v : Γ.RightAngledCoxeterGroup) (t : V) :
    Γ.davisOneSkeleton.Adj v (v * Γ.racgSimple t) :=
  (Γ.davisOneSkeleton_adj_def v (v * Γ.racgSimple t)).mpr ⟨t, rfl⟩

/-- **No isolated corners in `D_Γ`**: if `Γ` is not a complete graph, then for every Davis cube `σ`
and vertex `v ∈ σ`, there exists a vertex `w` adjacent to `v` in the `1`-skeleton with `w ∉ σ`. -/
theorem no_isolated_corners_davisCubes (hnc : ¬ Γ.IsClique (Set.univ : Set V))
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {v : Γ.RightAngledCoxeterGroup} (hv : v ∈ σ) :
    ∃ w : Γ.RightAngledCoxeterGroup, Γ.davisOneSkeleton.Adj v w ∧ w ∉ σ := by
  obtain ⟨S, hS, rfl⟩ := Γ.exists_davisCube_eq hσ hv
  have ht : ∃ t : V, t ∉ S := by
    by_contra hall
    push Not at hall
    exact hnc (fun x _ y _ hxy ↦ hS (hall x) (hall y) hxy)
  obtain ⟨t, htS⟩ := ht
  exact ⟨v * Γ.racgSimple t, Γ.adj_racgSimple v t,
    Γ.racgSimple_notMem_davisCube hS (Γ.self_mem_davisCube v S hS) htS⟩

/-- Every vertex in `D_Γ` can be joined to `1` by a walk along a reduced expression, so
`Γ.davisOneSkeleton` is connected. -/
theorem connected_davisOneSkeleton : Γ.davisOneSkeleton.Connected := by
  refine ⟨fun u v ↦ ?_⟩
  suffices h1 : ∀ w : Γ.RightAngledCoxeterGroup, Γ.davisOneSkeleton.Reachable 1 w by
    exact (h1 u).symm.trans (h1 v)
  intro w
  obtain ⟨ω, -, hw⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced w
  rw [hw]
  clear hw w
  induction ω using List.reverseRecOn with
  | nil => simp [CoxeterSystem.wordProd_nil]
  | append_singleton l a ih =>
    rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← Γ.racgSimple_def]
    exact ih.trans (Γ.adj_racgSimple _ a).reachable

private lemma exists_walk_racgSimple_of_adj_complement {u w₀ : Γ.RightAngledCoxeterGroup}
    {S : Finset V} (hS : Γ.IsClique (S : Set V)) {σ : Finset Γ.RightAngledCoxeterGroup}
    (hσeq : σ = Γ.davisCube w₀ S hS) (huσ : u ∈ σ)
    {c d : V} (hc : c ∉ S) (hd : d ∉ S)
    (hwalk : (Γ.induce (S : Set V)ᶜ).Walk ⟨c, hc⟩ ⟨d, hd⟩) :
    ∃ γ : Γ.davisOneSkeleton.Walk (u * Γ.racgSimple c) (u * Γ.racgSimple d),
      ∀ z ∈ γ.support, z ∉ σ ∧
        Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 := by
  classical
  have hz_out : ∀ (e : V), e ∉ S → u * Γ.racgSimple e ∉ σ := by
    intro e he
    rw [hσeq]
    exact Γ.racgSimple_notMem_davisCube hS (hσeq ▸ huσ) he
  have hlen_u : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * u) ≤ S.card := by
    rw [hσeq] at huσ
    obtain ⟨T, hTS, hT, hTeq⟩ :=
      exists_finset_prod_of_mem_parabolic Γ hS ((Γ.mem_davisCube_iff hS).mp huσ)
    rw [hTeq, Γ.length_racgProd]
    exact Finset.card_le_card (by simpa using hTS)
  have hz_len1 : ∀ e : V, Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * (u * Γ.racgSimple e)) ≤
      S.card + 1 := fun e ↦ by
    rw [← mul_assoc, Γ.racgSimple_def]
    rcases Γ.rightAngledCoxeterSystem.length_mul_simple (w₀⁻¹ * u) e with h | h <;> omega
  suffices hgen : ∀ (vc vd : ↥(S : Set V)ᶜ)
      (p : (Γ.induce (S : Set V)ᶜ).Walk vc vd),
      ∃ γ : Γ.davisOneSkeleton.Walk (u * Γ.racgSimple vc.val) (u * Γ.racgSimple vd.val),
        ∀ z ∈ γ.support, z ∉ σ ∧
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 from
    hgen ⟨c, hc⟩ ⟨d, hd⟩ hwalk
  intro vc vd p
  induction p with
  | @nil vc' =>
    exact ⟨.nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact ⟨hz_out _ vc'.property, (hz_len1 _).trans (by omega)⟩⟩
  | @cons a b x hab p' ih =>
    have hstep : ∃ q : Γ.davisOneSkeleton.Walk (u * Γ.racgSimple a.val) (u * Γ.racgSimple b.val),
        ∀ z ∈ q.support, z ∉ σ ∧
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 := by
      have hadj : Γ.Adj a.val b.val := hab
      have hne : a.val ≠ b.val := Γ.ne_of_adj hadj
      have hcomm : Γ.racgSimple a.val * Γ.racgSimple b.val =
          Γ.racgSimple b.val * Γ.racgSimple a.val :=
        (Γ.commute_racgSimple_of_adj hadj).eq
      have hmid_out : u * Γ.racgSimple a.val * Γ.racgSimple b.val ∉ σ := by
        intro hm
        rw [hσeq, Γ.mem_davisCube_iff] at hm
        have hu_par := (Γ.mem_davisCube_iff hS).mp (hσeq ▸ huσ)
        have hprod_par : Γ.racgSimple a.val * Γ.racgSimple b.val ∈
            Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
          have : Γ.racgSimple a.val * Γ.racgSimple b.val =
              (w₀⁻¹ * u)⁻¹ * (w₀⁻¹ * (u * Γ.racgSimple a.val * Γ.racgSimple b.val)) := by group
          rw [this]
          exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu_par) hm
        obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS hprod_par
        have h1 := congrArg (fun z ↦ Multiplicative.toAdd (Γ.racgAbelianization z) a.val) hTeq
        have hne' : (a.val : V) ≠ b.val := hne
        simp only [map_mul, toAdd_mul, Pi.add_apply, Γ.racgAbelianization_racgSimple, ↓reduceIte,
          ite_eq_right_iff.mpr (fun h ↦ absurd h hne'), Γ.racgAbelianization_racgProd hT,
          add_zero] at h1
        have haT : a.val ∈ T := by
          by_contra haT
          rw [ite_eq_right_iff.mpr (fun h ↦ absurd h haT)] at h1
          exact absurd h1 (by decide)
        exact a.property (hTS haT)
      have hmid_len :
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * (u * Γ.racgSimple a.val * Γ.racgSimple b.val)) ≤
            S.card + 2 := by
        have h1 := hz_len1 a.val
        rw [Γ.racgSimple_def] at h1
        rw [← mul_assoc, Γ.racgSimple_def, Γ.racgSimple_def]
        rcases Γ.rightAngledCoxeterSystem.length_mul_simple
          (w₀⁻¹ * (u * Γ.rightAngledCoxeterSystem.simple a.val)) b.val with h | h <;> omega
      have hback : u * Γ.racgSimple a.val * Γ.racgSimple b.val * Γ.racgSimple a.val =
          u * Γ.racgSimple b.val := by
        calc u * Γ.racgSimple a.val * Γ.racgSimple b.val * Γ.racgSimple a.val
            = u * (Γ.racgSimple a.val * Γ.racgSimple b.val) * Γ.racgSimple a.val := by group
          _ = u * (Γ.racgSimple b.val * Γ.racgSimple a.val) * Γ.racgSimple a.val := by rw [hcomm]
          _ = u * Γ.racgSimple b.val * (Γ.racgSimple a.val * Γ.racgSimple a.val) := by group
          _ = u * Γ.racgSimple b.val := by rw [Γ.racgSimple_mul_self, mul_one]
      refine ⟨.cons (Γ.adj_racgSimple _ b.val)
        (.cons (hback ▸ Γ.adj_racgSimple _ a.val) .nil), fun z hz ↦ ?_⟩
      simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons] at hz
      rcases hz with rfl | rfl | rfl | hz
      · exact ⟨hz_out _ a.property, (hz_len1 _).trans (by omega)⟩
      · exact ⟨hmid_out, hmid_len⟩
      · exact ⟨hz_out _ b.property, (hz_len1 _).trans (by omega)⟩
      · simp at hz
    obtain ⟨q, hq⟩ := hstep
    obtain ⟨r, hr⟩ := ih
    refine ⟨q.append r, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff q r).mp hz with h | h
    · exact hq z h
    · exact hr z h

/-- **Local bypass lemma around a cube**: if every clique complement `Γ \ S` is connected, then for
any Davis cube `σ = w₀ • W_S`, any `u, v ∈ σ`, and any generators `c, d ∉ S`, there is a walk in
`Γ.davisOneSkeleton` from `u * s_c` to `v * s_d` avoiding `σ` and staying inside the cubical
`(|S| + 2)`-ball around `w₀`. -/
theorem exists_walk_avoiding_cube_dist_le_two
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    {w₀ : Γ.RightAngledCoxeterGroup} {S : Finset V} (hS : Γ.IsClique (S : Set V))
    {u v : Γ.RightAngledCoxeterGroup} (hu : u ∈ Γ.davisCube w₀ S hS)
    (hv : v ∈ Γ.davisCube w₀ S hS) {c d : V} (hc : c ∉ S) (hd : d ∉ S) :
    ∃ γ : Γ.davisOneSkeleton.Walk (u * Γ.racgSimple c) (v * Γ.racgSimple d),
      ∀ z ∈ γ.support, z ∉ Γ.davisCube w₀ S hS ∧
        Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 := by
  classical
  have hstep_t : ∀ (x : Γ.RightAngledCoxeterGroup) (t : V),
      x ∈ Γ.davisCube w₀ S hS → t ∈ S →
      ∃ e : V, ∃ he : e ∉ S, ∃ q : Γ.davisOneSkeleton.Walk
        (x * Γ.racgSimple e) ((x * Γ.racgSimple t) * Γ.racgSimple e),
        ∀ z ∈ q.support, z ∉ Γ.davisCube w₀ S hS ∧
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 := by
    intro x t hx ht
    have hSer : Γ.IsClique ((S.erase t : Finset V) : Set V) :=
      Γ.isClique_subset hS (Finset.erase_subset _ _)
    obtain ⟨a, ha⟩ := (hconn S hS).nonempty
    have ht_mem : t ∈ ((S.erase t : Finset V) : Set V)ᶜ := by simp
    have ha_mem : a ∈ ((S.erase t : Finset V) : Set V)ᶜ :=
      fun h ↦ ha (Finset.erase_subset _ _ h)
    obtain ⟨w⟩ := (hconn (S.erase t) hSer).preconnected ⟨t, ht_mem⟩ ⟨a, ha_mem⟩
    have hex_adj : ∃ e : V, e ∉ S ∧ Γ.Adj t e := by
      cases w with
      | nil => exact absurd ht ha
      | @cons _ q _ htp _ =>
        exact ⟨q.val, fun hqS ↦ q.property (Finset.mem_coe.mpr
          (Finset.mem_erase.mpr ⟨(Γ.ne_of_adj htp).symm, hqS⟩)), htp⟩
    obtain ⟨e, heS, hte⟩ := hex_adj
    have hcomm : x * Γ.racgSimple e * Γ.racgSimple t = x * Γ.racgSimple t * Γ.racgSimple e := by
      rw [mul_assoc, mul_assoc, (Γ.commute_racgSimple_of_adj hte).eq]
    have hxt : x * Γ.racgSimple t ∈ Γ.davisCube w₀ S hS := by
      rw [Γ.mem_davisCube_iff]
      have h1 : w₀⁻¹ * (x * Γ.racgSimple t) = (w₀⁻¹ * x) * Γ.racgSimple t := by group
      rw [h1, Γ.racgSimple_def]
      exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hx)
        (Γ.rightAngledCoxeterSystem.simple_mem_parabolic ht)
    have hlen_xe : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * (x * Γ.racgSimple e)) ≤
        S.card + 1 := by
      obtain ⟨T, hTS, hT, hTeq⟩ :=
        exists_finset_prod_of_mem_parabolic Γ hS ((Γ.mem_davisCube_iff hS).mp hx)
      have hlen_x : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * x) ≤ S.card := by
        rw [hTeq, Γ.length_racgProd]
        exact Finset.card_le_card (by simpa using hTS)
      rw [← mul_assoc, Γ.racgSimple_def]
      rcases Γ.rightAngledCoxeterSystem.length_mul_simple (w₀⁻¹ * x) e with h | h <;> omega
    have hlen_xte : Γ.rightAngledCoxeterSystem.length
        (w₀⁻¹ * (x * Γ.racgSimple t * Γ.racgSimple e)) ≤ S.card + 1 := by
      obtain ⟨T, hTS, hT, hTeq⟩ :=
        exists_finset_prod_of_mem_parabolic Γ hS ((Γ.mem_davisCube_iff hS).mp hxt)
      have hxt_len : Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * (x * Γ.racgSimple t)) ≤ S.card := by
        rw [hTeq, Γ.length_racgProd]
        exact Finset.card_le_card (by simpa using hTS)
      rw [Γ.racgSimple_def] at hxt_len
      rw [← mul_assoc, Γ.racgSimple_def, Γ.racgSimple_def]
      rcases Γ.rightAngledCoxeterSystem.length_mul_simple
        (w₀⁻¹ * (x * Γ.rightAngledCoxeterSystem.simple t)) e with h | h <;> omega
    refine ⟨e, heS, .cons (hcomm ▸ Γ.adj_racgSimple (x * Γ.racgSimple e) t) .nil, fun z hz ↦ ?_⟩
    simp only [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
      List.mem_cons] at hz
    rcases hz with rfl | rfl | hz
    · exact ⟨Γ.racgSimple_notMem_davisCube hS hx heS, hlen_xe.trans (by omega)⟩
    · exact ⟨Γ.racgSimple_notMem_davisCube hS hxt heS, hlen_xte.trans (by omega)⟩
    · simp at hz
  have h_connect_same : ∀ (x : Γ.RightAngledCoxeterGroup) (e₁ e₂ : V) (he₁ : e₁ ∉ S)
      (he₂ : e₂ ∉ S), x ∈ Γ.davisCube w₀ S hS →
      ∃ γ : Γ.davisOneSkeleton.Walk (x * Γ.racgSimple e₁) (x * Γ.racgSimple e₂),
        ∀ z ∈ γ.support, z ∉ Γ.davisCube w₀ S hS ∧
          Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 := by
    intro x e₁ e₂ he₁ he₂ hx
    obtain ⟨w⟩ := (hconn S hS).preconnected ⟨e₁, he₁⟩ ⟨e₂, he₂⟩
    exact Γ.exists_walk_racgSimple_of_adj_complement hS rfl hx he₁ he₂ w
  have huv_par : u⁻¹ * v ∈ Γ.rightAngledCoxeterSystem.parabolic (S : Set V) := by
    have hu' := (Γ.mem_davisCube_iff hS).mp hu
    have hv' := (Γ.mem_davisCube_iff hS).mp hv
    have : u⁻¹ * v = (w₀⁻¹ * u)⁻¹ * (w₀⁻¹ * v) := by group
    rw [this]
    exact Subgroup.mul_mem _ (Subgroup.inv_mem _ hu') hv'
  obtain ⟨T, hTS, hT, hTeq⟩ := exists_finset_prod_of_mem_parabolic Γ hS huv_par
  have hv_eq : v = u * Γ.racgProd T hT := by rw [← hTeq, mul_inv_cancel_left]
  suffices hmain : ∀ (T : Finset V), (T : Set V) ⊆ S → ∀ (hT : Γ.IsClique (T : Set V))
      (u v : Γ.RightAngledCoxeterGroup), u ∈ Γ.davisCube w₀ S hS → v = u * Γ.racgProd T hT →
      ∀ (c d : V), c ∉ S → d ∉ S →
        ∃ γ : Γ.davisOneSkeleton.Walk (u * Γ.racgSimple c) (v * Γ.racgSimple d),
          ∀ z ∈ γ.support, z ∉ Γ.davisCube w₀ S hS ∧
            Γ.rightAngledCoxeterSystem.length (w₀⁻¹ * z) ≤ S.card + 2 from
    hmain T hTS hT u v hu hv_eq c d hc hd
  intro T
  induction T using Finset.induction_on with
  | empty =>
    intro _ _ u v hu hv_eq c d hc hd
    rw [racgProd_empty, mul_one] at hv_eq
    rw [hv_eq]
    exact h_connect_same u c d hc hd hu
  | @insert t T' htT' ih =>
    intro hTS' hT' u v hu hv_eq c d hc hd
    have hT'sub : (T' : Set V) ⊆ S := Set.Subset.trans (by simp) hTS'
    have hT'cl : Γ.IsClique (T' : Set V) := Γ.isClique_subset hT' (by simp)
    have htS : t ∈ S := by simpa using hTS' (Finset.mem_insert_self t T')
    obtain ⟨e, heS, q₂, hq₂⟩ := hstep_t u t hu htS
    obtain ⟨q₁, hq₁⟩ := h_connect_same u c e hc heS hu
    have hut : u * Γ.racgSimple t ∈ Γ.davisCube w₀ S hS := by
      rw [Γ.mem_davisCube_iff]
      have : w₀⁻¹ * (u * Γ.racgSimple t) = (w₀⁻¹ * u) * Γ.racgSimple t := by group
      rw [this, Γ.racgSimple_def]
      exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hu)
        (Γ.rightAngledCoxeterSystem.simple_mem_parabolic htS)
    have hv_eq' : v = (u * Γ.racgSimple t) * Γ.racgProd T' hT'cl := by
      have hcomm : Γ.racgSimple t * Γ.racgProd T' hT'cl = Γ.racgProd (insert t T') hT' := by
        have ht_cl : Γ.IsClique (({t} : Finset V) : Set V) := by simp
        have htT_cl : Γ.IsClique ((({t} : Finset V) ∪ T' : Finset V) : Set V) := by
          rw [Finset.coe_union, Finset.coe_singleton, Set.singleton_union, ← Finset.coe_insert]
          exact hT'
        have hmul := Γ.racgProd_mul_racgProd ht_cl hT'cl htT_cl
        rw [Γ.racgProd_singleton] at hmul
        rw [hmul]
        refine Γ.racgProd_congr ?_ _ hT'
        ext z; simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
        exact ⟨fun h ↦ h.elim (fun h ↦ Or.inl h.1) (fun h ↦ Or.inr h.1),
          fun h ↦ h.elim (fun h ↦ Or.inl ⟨h, fun h' ↦ htT' (h ▸ h')⟩)
            (fun h ↦ Or.inr ⟨h, fun h' ↦ htT' (h' ▸ h)⟩)⟩
      rw [hv_eq, mul_assoc, hcomm]
    obtain ⟨q₃, hq₃⟩ := ih hT'sub hT'cl (u * Γ.racgSimple t) v hut hv_eq' e d heS hd
    refine ⟨(q₁.append q₂).append q₃, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff (q₁.append q₂) q₃).mp hz with hz12 | hz3
    · rcases (SimpleGraph.Walk.mem_support_append_iff q₁ q₂).mp hz12 with hz1 | hz2
      · exact hq₁ z hz1
      · exact hq₂ z hz2
    · exact hq₃ z hz3

/-- **No disconnecting cubes in `D_Γ`**: if every clique complement `Γ \ S` is connected, then no
Davis cube `σ` disconnects `Γ.davisOneSkeleton`. -/
theorem no_disconnecting_cubes_davisCubes
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    {σ : Finset Γ.RightAngledCoxeterGroup} (hσ : σ ∈ Γ.davisCubes)
    {a b : Γ.RightAngledCoxeterGroup} (ha : a ∉ σ) (hb : b ∉ σ) :
    ∃ γ : Γ.davisOneSkeleton.Walk a b, ∀ z ∈ γ.support, z ∉ σ := by
  classical
  obtain ⟨γ₀⟩ := Γ.connected_davisOneSkeleton a b
  obtain ⟨w₀, S, hS, hσeq⟩ := hσ
  have hσ_cube : σ = Γ.davisCube w₀ S hS := by
    ext x
    rw [← SetLike.mem_coe, hσeq]
    simp only [Set.mem_image, SetLike.mem_coe, Γ.mem_davisCube_iff hS]
    exact ⟨fun ⟨y, hy, hx⟩ ↦ by subst hx; simpa using hy,
      fun hx ↦ ⟨w₀⁻¹ * x, hx, mul_inv_cancel_left w₀ x⟩⟩
  subst hσ_cube
  suffices hgen : ∀ (n : ℕ) {x : Γ.RightAngledCoxeterGroup} (p : Γ.davisOneSkeleton.Walk x b),
      p.length ≤ n → x ∉ Γ.davisCube w₀ S hS →
      ∃ γ : Γ.davisOneSkeleton.Walk x b, ∀ z ∈ γ.support, z ∉ Γ.davisCube w₀ S hS from
    hgen γ₀.length γ₀ le_rfl ha
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x p hpn hx
    cases p with
    | nil => exact ⟨.nil, fun z hz ↦ by
        simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
        subst hz; exact hx⟩
    | @cons _ y _ hxy p' =>
      by_cases hy : y ∈ Γ.davisCube w₀ S hS
      · have hexit : ∀ (k : ℕ) {z : Γ.RightAngledCoxeterGroup}
            (q : Γ.davisOneSkeleton.Walk z b), q.length = k →
            z ∈ Γ.davisCube w₀ S hS → q.length < n →
            ∃ (v : Γ.RightAngledCoxeterGroup) (d : V)
              (q_suf : Γ.davisOneSkeleton.Walk (v * Γ.racgSimple d) b),
              v ∈ Γ.davisCube w₀ S hS ∧ d ∉ S ∧ q_suf.length < n := by
          intro k
          induction k with
          | zero =>
            intro z q hqk hz _
            cases q with
            | nil => exact absurd hz hb
            | cons _ _ => simp at hqk
          | succ k ihk =>
            intro z q hqk hz hqlen
            cases q with
            | nil => exact absurd hz hb
            | @cons _ z' _ hzz' q' =>
              have hq'k : q'.length = k := by
                simp only [SimpleGraph.Walk.length_cons] at hqk; omega
              by_cases hz' : z' ∈ Γ.davisCube w₀ S hS
              · exact ihk q' hq'k hz' (by simp only [SimpleGraph.Walk.length_cons] at hqlen; omega)
              · obtain ⟨d, rfl⟩ := (Γ.davisOneSkeleton_adj_def z z').mp hzz'
                have hd : d ∉ S := fun hdS ↦ hz' (by
                  rw [Γ.mem_davisCube_iff]
                  have : w₀⁻¹ * (z * Γ.racgSimple d) = (w₀⁻¹ * z) * Γ.racgSimple d := by group
                  rw [this, Γ.racgSimple_def]
                  exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hz)
                    (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hdS))
                exact ⟨z, d, q', hz, hd, by
                  simp only [SimpleGraph.Walk.length_cons] at hqlen; omega⟩
        obtain ⟨v, d, q_suf, hv, hd, hq_len⟩ := hexit p'.length p' rfl hy
          (by simp only [SimpleGraph.Walk.length_cons] at hpn; omega)
        have hvd_out : v * Γ.racgSimple d ∉ Γ.davisCube w₀ S hS :=
          Γ.racgSimple_notMem_davisCube hS hv hd
        obtain ⟨γ_suf, hγ_suf⟩ := ih q_suf.length hq_len q_suf le_rfl hvd_out
        obtain ⟨c, rfl⟩ := (Γ.davisOneSkeleton_adj_def y x).mp hxy.symm
        have hc : c ∉ S := fun hcS ↦ hx (by
          rw [Γ.mem_davisCube_iff]
          have : w₀⁻¹ * (y * Γ.racgSimple c) = (w₀⁻¹ * y) * Γ.racgSimple c := by group
          rw [this, Γ.racgSimple_def]
          exact Subgroup.mul_mem _ ((Γ.mem_davisCube_iff hS).mp hy)
            (Γ.rightAngledCoxeterSystem.simple_mem_parabolic hcS))
        obtain ⟨q_mid, hq_mid⟩ := Γ.exists_walk_avoiding_cube_dist_le_two hconn hS hy hv hc hd
        refine ⟨q_mid.append γ_suf, fun z hz ↦ ?_⟩
        rcases (SimpleGraph.Walk.mem_support_append_iff q_mid γ_suf).mp hz with h | h
        · exact (hq_mid z h).1
        · exact hγ_suf z h
      · obtain ⟨γ', hγ'⟩ := ih p'.length
          (by simp only [SimpleGraph.Walk.length_cons] at hpn; omega) p' le_rfl hy
        refine ⟨.cons hxy γ', fun z hz ↦ ?_⟩
        rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | h
        · exact hx
        · exact hγ' z h

private lemma not_isRightDescent_mul_racgSimple_of_adj
    {w : Γ.RightAngledCoxeterGroup} {c d : V} (hadj : Γ.Adj c d)
    (hc : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w c)
    (hd : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w d) :
    ¬ Γ.rightAngledCoxeterSystem.IsRightDescent (w * Γ.racgSimple c) d := by
  intro hdesc
  obtain ⟨α, hα, hw⟩ := Γ.rightAngledCoxeterSystem.exists_isReduced w
  have hred : Γ.rightAngledCoxeterSystem.IsReduced (α ++ [c]) := by
    have hc' := Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hc
    rw [← Γ.racgSimple_def] at hc'
    rw [CoxeterSystem.IsReduced, CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton,
      ← hw, ← Γ.racgSimple_def, hc', hw, hα.eq, List.length_append, List.length_singleton]
  have hdesc' : Γ.rightAngledCoxeterSystem.IsRightDescent
      (Γ.rightAngledCoxeterSystem.wordProd (α ++ [c])) d := by
    rwa [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← hw,
      ← Γ.racgSimple_def]
  obtain ⟨k, hk, hprod, _⟩ := Γ.rightAngledCoxeterSystem.exchangeCondition_right hred hdesc'
  rw [CoxeterSystem.wordProd_append, CoxeterSystem.wordProd_singleton, ← hw,
    ← Γ.racgSimple_def] at hprod
  rw [List.length_append, List.length_singleton] at hk
  rcases Nat.lt_succ_iff_lt_or_eq.mp hk with hlt | heq
  · rw [List.eraseIdx_append_of_lt_length hlt, CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton, ← Γ.racgSimple_def, ← Γ.racgSimple_def] at hprod
    have hcomm : Γ.racgSimple c * Γ.racgSimple d = Γ.racgSimple d * Γ.racgSimple c :=
      (Γ.commute_racgSimple_of_adj hadj).eq
    have hwd : w * Γ.racgSimple d = Γ.rightAngledCoxeterSystem.wordProd (α.eraseIdx k) := by
      apply mul_right_cancel (b := Γ.racgSimple c)
      rw [mul_assoc, ← hcomm, ← mul_assoc, hprod]
    have hle := Γ.rightAngledCoxeterSystem.length_wordProd_le (α.eraseIdx k)
    rw [← hwd, List.length_eraseIdx_of_lt hlt, ← hα.eq, ← hw, Γ.racgSimple_def,
      Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hd] at hle
    have := Nat.pos_of_ne_zero (Nat.ne_zero_of_lt hlt)
    omega
  · subst heq
    rw [List.eraseIdx_append_of_length_le le_rfl, Nat.sub_self, List.eraseIdx_zero,
      List.tail_cons, List.append_nil, ← hw] at hprod
    rw [← Γ.racgSimple_def] at hprod
    have hcd : Γ.racgSimple c * Γ.racgSimple d = 1 :=
      mul_left_cancel (a := w) (by simpa [mul_assoc] using hprod)
    have hceq : Γ.racgSimple c = Γ.racgSimple d := by
      calc Γ.racgSimple c = Γ.racgSimple c * (Γ.racgSimple d * Γ.racgSimple d) := by
            rw [Γ.racgSimple_mul_self, mul_one]
        _ = (Γ.racgSimple c * Γ.racgSimple d) * Γ.racgSimple d := by group
        _ = Γ.racgSimple d := by rw [hcd, one_mul]
    rw [Γ.racgSimple_def, Γ.racgSimple_def] at hceq
    exact Γ.ne_of_adj hadj (Γ.rightAngledCoxeterSystem.simple_injective hceq)

private lemma exists_walk_length_gt_around_min [Fintype V]
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    (w : Γ.RightAngledCoxeterGroup) {a b : V}
    (ha : a ∉ Γ.rightDescentFinset w) (hb : b ∉ Γ.rightDescentFinset w) :
    ∃ q : Γ.davisOneSkeleton.Walk (w * Γ.racgSimple a) (w * Γ.racgSimple b),
      ∀ z ∈ q.support,
        Γ.rightAngledCoxeterSystem.length w < Γ.rightAngledCoxeterSystem.length z := by
  classical
  set S := Γ.rightDescentFinset w
  have hS : Γ.IsClique (S : Set V) := Γ.isClique_rightDescentFinset w
  obtain ⟨p⟩ := (hconn S hS).preconnected ⟨a, ha⟩ ⟨b, hb⟩
  have hlen1 : ∀ c : V, c ∉ S →
      Γ.rightAngledCoxeterSystem.length w <
        Γ.rightAngledCoxeterSystem.length (w * Γ.racgSimple c) := by
    intro c hc
    have hc' := Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp
      (fun h ↦ hc (Γ.mem_rightDescentFinset_iff.mpr h))
    rw [Γ.racgSimple_def, hc']
    exact Nat.lt_succ_self _
  suffices hgen : ∀ (vc vd : ↥(S : Set V)ᶜ)
      (q₀ : (Γ.induce (S : Set V)ᶜ).Walk vc vd),
      ∃ q : Γ.davisOneSkeleton.Walk (w * Γ.racgSimple vc.val) (w * Γ.racgSimple vd.val),
        ∀ z ∈ q.support,
          Γ.rightAngledCoxeterSystem.length w < Γ.rightAngledCoxeterSystem.length z from
    hgen ⟨a, ha⟩ ⟨b, hb⟩ p
  intro vc vd q₀
  induction q₀ with
  | @nil vc' =>
    exact ⟨.nil, fun z hz ↦ by
      rw [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      subst hz; exact hlen1 _ vc'.property⟩
  | @cons c d _ hcd p' ih =>
    have hc_nd : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w c.val :=
      fun h ↦ c.property (Γ.mem_rightDescentFinset_iff.mpr h)
    have hd_nd : ¬ Γ.rightAngledCoxeterSystem.IsRightDescent w d.val :=
      fun h ↦ d.property (Γ.mem_rightDescentFinset_iff.mpr h)
    have hlen2 : Γ.rightAngledCoxeterSystem.length w <
        Γ.rightAngledCoxeterSystem.length (w * Γ.racgSimple c.val * Γ.racgSimple d.val) := by
      have hcd_nd := Γ.not_isRightDescent_mul_racgSimple_of_adj (c := c.val) (d := d.val)
        hcd hc_nd hd_nd
      have hlen_cd := Γ.rightAngledCoxeterSystem.not_isRightDescent_iff.mp hcd_nd
      rw [Γ.racgSimple_def] at hlen_cd
      have h1 := hlen1 _ c.property
      rw [Γ.racgSimple_def] at h1
      rw [Γ.racgSimple_def, Γ.racgSimple_def, hlen_cd]
      exact h1.trans (Nat.lt_succ_self _)
    have hcomm : Γ.racgSimple c.val * Γ.racgSimple d.val =
        Γ.racgSimple d.val * Γ.racgSimple c.val :=
      (Γ.commute_racgSimple_of_adj hcd).eq
    have hback : w * Γ.racgSimple c.val * Γ.racgSimple d.val * Γ.racgSimple c.val =
        w * Γ.racgSimple d.val := by
      calc w * Γ.racgSimple c.val * Γ.racgSimple d.val * Γ.racgSimple c.val
          = w * (Γ.racgSimple c.val * Γ.racgSimple d.val) * Γ.racgSimple c.val := by group
        _ = w * (Γ.racgSimple d.val * Γ.racgSimple c.val) * Γ.racgSimple c.val := by rw [hcomm]
        _ = w * Γ.racgSimple d.val * (Γ.racgSimple c.val * Γ.racgSimple c.val) := by group
        _ = w * Γ.racgSimple d.val := by rw [Γ.racgSimple_mul_self, mul_one]
    let qstep : Γ.davisOneSkeleton.Walk (w * Γ.racgSimple c.val) (w * Γ.racgSimple d.val) :=
      .cons (Γ.adj_racgSimple _ d.val) (.cons (hback ▸ Γ.adj_racgSimple _ c.val) .nil)
    obtain ⟨qrest, hqrest⟩ := ih
    refine ⟨qstep.append qrest, fun z hz ↦ ?_⟩
    rcases (SimpleGraph.Walk.mem_support_append_iff qstep qrest).mp hz with h | h
    · simp only [qstep, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.mem_cons] at h
      rcases h with rfl | rfl | rfl | h
      · exact hlen1 _ c.property
      · exact hlen2
      · exact hlen1 _ d.property
      · simp at h
    · exact hqrest z h

private lemma bypass_minLength_walk [Finite V]
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    (m : ℕ) {u v : Γ.RightAngledCoxeterGroup} (γ : Γ.davisOneSkeleton.Walk u v)
    (hu : m < Γ.rightAngledCoxeterSystem.length u)
    (hv : m < Γ.rightAngledCoxeterSystem.length v)
    (hge : ∀ z ∈ γ.support, m ≤ Γ.rightAngledCoxeterSystem.length z)
    (hpos : 0 < γ.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m))) :
    ∃ γ' : Γ.davisOneSkeleton.Walk u v,
      (∀ z ∈ γ'.support, m ≤ Γ.rightAngledCoxeterSystem.length z) ∧
      γ'.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) <
        γ.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) := by
  classical
  let : Fintype V := Fintype.ofFinite V
  induction γ with
  | nil =>
    simp only [SimpleGraph.Walk.support_nil, List.countP_cons, List.countP_nil,
      decide_eq_true_eq, Nat.zero_add] at hpos
    split_ifs at hpos with h <;> omega
  | @cons u x v hux γ₁ ih =>
    by_cases hx : Γ.rightAngledCoxeterSystem.length x = m
    · cases γ₁ with
      | nil => exact absurd hx (Nat.ne_of_gt hv)
      | @cons _ y _ hxy γ₂ =>
        obtain ⟨a, rfl⟩ := (Γ.davisOneSkeleton_adj_def x u).mp hux.symm
        obtain ⟨b, rfl⟩ := (Γ.davisOneSkeleton_adj_def x y).mp hxy
        have ha : a ∉ Γ.rightDescentFinset x := by
          rw [Γ.mem_rightDescentFinset_iff, CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
          omega
        have hb : b ∉ Γ.rightDescentFinset x := by
          rw [Γ.mem_rightDescentFinset_iff, CoxeterSystem.isRightDescent_iff, ← Γ.racgSimple_def]
          have hy := hge (x * Γ.racgSimple b) (by simp)
          omega
        obtain ⟨q, hq⟩ := Γ.exists_walk_length_gt_around_min hconn x ha hb
        have hq_ge : ∀ z ∈ q.support, m ≤ Γ.rightAngledCoxeterSystem.length z := fun z hz ↦
          le_of_lt (hx ▸ hq z hz)
        have hq_zero :
            q.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) = 0 := by
          rw [List.countP_eq_zero]
          intro z hz
          simp only [decide_eq_true_eq]
          exact Nat.ne_of_gt (hx ▸ hq z hz)
        refine ⟨q.append γ₂, fun z hz ↦ ?_, ?_⟩
        · rcases (SimpleGraph.Walk.mem_support_append_iff q γ₂).mp hz with h | h
          · exact hq_ge z h
          · exact hge z (by simp [h])
        · rw [SimpleGraph.Walk.support_append, List.countP_append, hq_zero, Nat.zero_add]
          have htail : γ₂.support.tail.countP
              (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) ≤
              γ₂.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) := by
            cases γ₂ with
            | nil => simp
            | cons _ p =>
              simp only [SimpleGraph.Walk.support_cons, List.tail_cons, List.countP_cons]
              omega
          have hsup : (SimpleGraph.Walk.cons hux (SimpleGraph.Walk.cons hxy γ₂)).support.countP
              (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) =
              1 + γ₂.support.countP
                (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) := by
            simp only [SimpleGraph.Walk.support_cons, List.countP_cons, decide_eq_true_eq,
              Nat.ne_of_gt hu, ↓reduceIte, hx, Nat.add_zero]
            omega
          omega
    · have hxgt : m < Γ.rightAngledCoxeterSystem.length x := by
        have := hge x (by simp)
        omega
      have hpos₁ : 0 < γ₁.support.countP
          (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) := by
        simp only [SimpleGraph.Walk.support_cons, List.countP_cons, decide_eq_true_eq,
          Nat.ne_of_gt hu, ↓reduceIte, Nat.add_zero] at hpos
        exact hpos
      obtain ⟨γ₁', hγ₁'_ge, hγ₁'_lt⟩ :=
        ih hxgt hv (fun z hz ↦ hge z (by simp [hz])) hpos₁
      refine ⟨.cons hux γ₁', fun z hz ↦ ?_, ?_⟩
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hz
        rcases hz with rfl | hz
        · exact le_of_lt hu
        · exact hγ₁'_ge z hz
      · simp only [SimpleGraph.Walk.support_cons, List.countP_cons, decide_eq_true_eq,
          Nat.ne_of_gt hu, ↓reduceIte, Nat.add_zero] at hγ₁'_lt ⊢
        exact hγ₁'_lt

/-- **Exterior connectivity of Davis balls**: if every clique complement `Γ \ S` is connected,
then for every radius `r : ℕ`, any two vertices of length `> r` are joined by a walk whose
vertices all have length `> r`. -/
theorem exists_walk_length_gt_of_length_gt [Finite V]
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    (r : ℕ) {u v : Γ.RightAngledCoxeterGroup}
    (hu : r < Γ.rightAngledCoxeterSystem.length u)
    (hv : r < Γ.rightAngledCoxeterSystem.length v) :
    ∃ γ : Γ.davisOneSkeleton.Walk u v,
      ∀ z ∈ γ.support, r < Γ.rightAngledCoxeterSystem.length z := by
  obtain ⟨γ₀⟩ := Γ.connected_davisOneSkeleton u v
  suffices h : ∀ (k : ℕ) (m : ℕ), m + k = r + 1 →
      (∃ γ : Γ.davisOneSkeleton.Walk u v,
        ∀ z ∈ γ.support, m ≤ Γ.rightAngledCoxeterSystem.length z) →
      ∃ γ : Γ.davisOneSkeleton.Walk u v,
        ∀ z ∈ γ.support, r < Γ.rightAngledCoxeterSystem.length z by
    exact h (r + 1) 0 (by omega) ⟨γ₀, fun _ _ ↦ Nat.zero_le _⟩
  intro k
  induction k with
  | zero =>
    intro m hm ⟨γ, hγ⟩
    exact ⟨γ, fun z hz ↦ by have := hγ z hz; omega⟩
  | succ k ih =>
    intro m hm ⟨γ, hγ⟩
    have hm_le : m ≤ r := by omega
    suffices hbump : ∀ (c : ℕ) (γ₁ : Γ.davisOneSkeleton.Walk u v),
        γ₁.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) ≤ c →
        (∀ z ∈ γ₁.support, m ≤ Γ.rightAngledCoxeterSystem.length z) →
        ∃ γ₂ : Γ.davisOneSkeleton.Walk u v,
          ∀ z ∈ γ₂.support, m + 1 ≤ Γ.rightAngledCoxeterSystem.length z by
      exact ih (m + 1) (by omega) (hbump _ γ le_rfl hγ)
    intro c
    induction c with
    | zero =>
      intro γ₁ hc hγ₁
      refine ⟨γ₁, fun z hz ↦ ?_⟩
      have h0 : γ₁.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) = 0 :=
        Nat.eq_zero_of_le_zero hc
      rw [List.countP_eq_zero] at h0
      have hne : Γ.rightAngledCoxeterSystem.length z ≠ m := by
        simpa using h0 z hz
      have := hγ₁ z hz
      omega
    | succ c ihc =>
      intro γ₁ hc hγ₁
      by_cases h0 :
          γ₁.support.countP (fun z ↦ decide (Γ.rightAngledCoxeterSystem.length z = m)) = 0
      · exact ihc γ₁ (by omega) hγ₁
      · obtain ⟨γ₂, hγ₂, hlt⟩ := Γ.bypass_minLength_walk hconn m γ₁
          (lt_of_le_of_lt hm_le hu) (lt_of_le_of_lt hm_le hv) hγ₁ (Nat.pos_of_ne_zero h0)
        exact ihc γ₂ (by omega) hγ₂

/-- **One-endedness of `D_Γ`**: if every clique complement `Γ \ S` is connected, then for every
finite set `K` of vertices of `D_Γ`, there exists a finite set `L ⊇ K` (with `Lᶜ` nonempty) such
that any two vertices outside `L` are joined by a walk in `Γ.davisOneSkeleton` disjoint from `K`.
-/
theorem one_ended_davisCubes [Finite V]
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected)
    (K : Finset Γ.RightAngledCoxeterGroup) :
    ∃ L : Finset Γ.RightAngledCoxeterGroup, K ⊆ L ∧ (∃ w, w ∉ L) ∧
      ∀ ⦃u v : Γ.RightAngledCoxeterGroup⦄, u ∉ L → v ∉ L →
        ∃ γ : Γ.davisOneSkeleton.Walk u v, ∀ z ∈ γ.support, z ∉ K := by
  classical
  let : Fintype V := Fintype.ofFinite V
  let r : ℕ := K.sup Γ.rightAngledCoxeterSystem.length
  let L : Finset Γ.RightAngledCoxeterGroup :=
    (Γ.finite_davisCubicalBall 1 r).toFinset.biUnion id
  have hKL : K ⊆ L := by
    intro w hwK
    refine Finset.mem_biUnion.mpr ⟨{w}, ?_, Finset.mem_singleton_self w⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨Γ.singleton_mem_davisCubes w, fun z hz ↦ ?_⟩
    rw [Finset.mem_singleton.mp hz, inv_one, one_mul]
    exact Finset.le_sup hwK
  have hL_len : ∀ w : Γ.RightAngledCoxeterGroup, w ∉ L →
      r < Γ.rightAngledCoxeterSystem.length w := by
    intro w hwL
    by_contra hle
    push Not at hle
    apply hwL
    refine Finset.mem_biUnion.mpr ⟨{w}, ?_, Finset.mem_singleton_self w⟩
    rw [Set.Finite.mem_toFinset]
    refine ⟨Γ.singleton_mem_davisCubes w, fun z hz ↦ ?_⟩
    rwa [Finset.mem_singleton.mp hz, inv_one, one_mul]
  have hnonadj : ∃ a b : V, a ≠ b ∧ ¬ Γ.Adj a b := by
    by_contra hall
    push Not at hall
    obtain ⟨c, hc⟩ := (hconn Finset.univ (fun x _ y _ hxy ↦ hall x y hxy)).nonempty
    simp at hc
  obtain ⟨a, b, hab, hnadj⟩ := hnonadj
  have hM : Γ.rightAngledCoxeterMatrix a b = 0 :=
    Γ.rightAngledCoxeterMatrix_apply_of_not_adj hab hnadj
  let w_far : Γ.RightAngledCoxeterGroup :=
    Γ.rightAngledCoxeterSystem.wordProd (CoxeterSystem.alternatingWord a b (r + 1))
  have hw_far_len : Γ.rightAngledCoxeterSystem.length w_far = r + 1 := by
    have hred := Γ.rightAngledCoxeterSystem.isReduced_alternatingWord (i := a) (i' := b)
      (m := r + 1) (.inr hM)
    rw [hred.eq, CoxeterSystem.length_alternatingWord]
  have hw_far_not : w_far ∉ L := by
    intro hwL
    obtain ⟨σ, hσ, hwσ⟩ := Finset.mem_biUnion.mp hwL
    rw [Set.Finite.mem_toFinset] at hσ
    have := hσ.2 w_far hwσ
    rw [inv_one, one_mul, hw_far_len] at this
    omega
  refine ⟨L, hKL, ⟨w_far, hw_far_not⟩, fun u v hu hv ↦ ?_⟩
  obtain ⟨γ, hγ⟩ := Γ.exists_walk_length_gt_of_length_gt hconn r (hL_len u hu) (hL_len v hv)
  exact ⟨γ, fun z hz hzK ↦ absurd (Finset.le_sup (f := Γ.rightAngledCoxeterSystem.length) hzK)
    (not_le_of_gt (hγ z hz))⟩

/-- **Canonical one-endedness of `D_Γ^{(1)}`**: if every clique complement `Γ \ S` is connected,
then `Γ.davisOneSkeleton.end` has a unique element (`Nonempty (Unique Γ.davisOneSkeleton.end)`). -/
theorem nonempty_unique_end_davisOneSkeleton [Finite V]
    (hconn : ∀ S : Finset V, Γ.IsClique (S : Set V) → (Γ.induce (S : Set V)ᶜ).Connected) :
    Nonempty (Unique Γ.davisOneSkeleton.end) := by
  classical
  have hwalk_eq : ∀ {K : Finset Γ.RightAngledCoxeterGroup} {a b : Γ.RightAngledCoxeterGroup}
      (p : Γ.davisOneSkeleton.Walk a b),
      (∀ z ∈ p.support, z ∉ K) → ∀ (ha : a ∉ (K : Set Γ.RightAngledCoxeterGroup))
        (hb : b ∉ (K : Set Γ.RightAngledCoxeterGroup)),
        Γ.davisOneSkeleton.componentComplMk ha = Γ.davisOneSkeleton.componentComplMk hb := by
    intro K a b p hp ha hb
    induction p with
    | nil => rfl
    | @cons a c b hac p ih =>
      have hc : c ∉ (K : Set Γ.RightAngledCoxeterGroup) := hp c (by simp)
      exact (SimpleGraph.componentComplMk_eq_of_adj _ ha hc hac).trans
        (ih (fun z hz ↦ hp z (by simp [hz])) hc hb)
  let tailData (K : Finset Γ.RightAngledCoxeterGroup) :=
    Γ.one_ended_davisCubes hconn K
  let tailComp (K : (Finset Γ.RightAngledCoxeterGroup)ᵒᵖ) :
      Γ.davisOneSkeleton.ComponentCompl K.unop :=
    let L := (tailData K.unop).choose
    let hKL : K.unop ⊆ L := (tailData K.unop).choose_spec.1
    let w := (tailData K.unop).choose_spec.2.1.choose
    let hwL : w ∉ L := (tailData K.unop).choose_spec.2.1.choose_spec
    Γ.davisOneSkeleton.componentComplMk (Set.notMem_subset hKL hwL)
  have hsec : tailComp ∈ Γ.davisOneSkeleton.end := by
    intro K_op L_op f
    have hLK : (L_op.unop : Set Γ.RightAngledCoxeterGroup) ⊆ K_op.unop :=
      CategoryTheory.le_of_op_hom f
    let M₁ := (tailData K_op.unop).choose
    let hKM₁ : K_op.unop ⊆ M₁ := (tailData K_op.unop).choose_spec.1
    let w₁ := (tailData K_op.unop).choose_spec.2.1.choose
    let hw₁ : w₁ ∉ M₁ := (tailData K_op.unop).choose_spec.2.1.choose_spec
    have hwalk₁ := (tailData K_op.unop).choose_spec.2.2
    let M₂ := (tailData L_op.unop).choose
    let hLM₂ : L_op.unop ⊆ M₂ := (tailData L_op.unop).choose_spec.1
    let w₂ := (tailData L_op.unop).choose_spec.2.1.choose
    let hw₂ : w₂ ∉ M₂ := (tailData L_op.unop).choose_spec.2.1.choose_spec
    have hwalk₂ := (tailData L_op.unop).choose_spec.2.2
    obtain ⟨M, hsubM, ⟨z, hzM⟩, _⟩ := Γ.one_ended_davisCubes hconn (M₁ ∪ M₂)
    have hz₁ : z ∉ M₁ := fun h ↦ hzM (hsubM (Finset.mem_union_left _ h))
    have hz₂ : z ∉ M₂ := fun h ↦ hzM (hsubM (Finset.mem_union_right _ h))
    obtain ⟨p₁, hp₁⟩ := hwalk₁ hw₁ hz₁
    obtain ⟨p₂, hp₂⟩ := hwalk₂ hw₂ hz₂
    change (tailComp K_op).hom hLK = tailComp L_op
    rw [show tailComp K_op = Γ.davisOneSkeleton.componentComplMk (Set.notMem_subset hKM₁ hw₁)
        from rfl,
      show tailComp L_op = Γ.davisOneSkeleton.componentComplMk (Set.notMem_subset hLM₂ hw₂)
        from rfl,
      SimpleGraph.ComponentCompl.hom_mk]
    have hzL : z ∉ (L_op.unop : Set Γ.RightAngledCoxeterGroup) := Set.notMem_subset hLM₂ hz₂
    exact (hwalk_eq p₁ (fun u hu ↦ Set.notMem_subset hLK (hp₁ u hu)) _ hzL).trans
      (hwalk_eq p₂ hp₂ _ hzL).symm
  have hsub : Subsingleton Γ.davisOneSkeleton.end := by
    refine ⟨fun s₁ s₂ ↦ Subtype.ext (funext fun K_op ↦ ?_)⟩
    let M := (tailData K_op.unop).choose
    let hKM : K_op.unop ⊆ M := (tailData K_op.unop).choose_spec.1
    have hwalk := (tailData K_op.unop).choose_spec.2.2
    let f : Opposite.op M ⟶ K_op := CategoryTheory.opHomOfLE hKM
    obtain ⟨u₁, hu₁M, hs₁⟩ := (s₁.val (Opposite.op M)).exists_eq_mk
    obtain ⟨u₂, hu₂M, hs₂⟩ := (s₂.val (Opposite.op M)).exists_eq_mk
    obtain ⟨p, hp⟩ := hwalk hu₁M hu₂M
    rw [Γ.davisOneSkeleton.end_hom_mk_of_mk s₁.property f hu₁M hs₁.symm,
      Γ.davisOneSkeleton.end_hom_mk_of_mk s₂.property f hu₂M hs₂.symm]
    exact hwalk_eq p hp _ _
  exact ⟨Unique.mk ⟨⟨tailComp, hsec⟩⟩ fun y ↦ hsub.elim y ⟨tailComp, hsec⟩⟩

end VertexLinksAndEnds

end SimpleGraph
