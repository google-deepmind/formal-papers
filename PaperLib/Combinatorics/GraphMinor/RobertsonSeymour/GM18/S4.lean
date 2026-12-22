/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S4Part1
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM10.TangleLemmas
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S3
public import PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.Thomas.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.Field.Rat

/-!
Part 2 of the 2 files that make up the module
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S4`,
which is split to keep each file short. It continues
`PaperLib.Combinatorics.GraphMinor.RobertsonSeymour.GM18.S4Part1`.
-/

public section
namespace PaperLib.GraphMinor.GM18
open Hypergraph SimpleGraph
universe u v w
variable {α : Type u} {β : Type v} {ι : Type*}

/-- **Graph Minors XVIII, (4.3)** (page 87):
"4.3. *Let $\lambda$ be a tie-breaker in a hypergraph $G$, let $\theta \ge 2$, and let
$\mathcal{T}_1, \dots, \mathcal{T}_n$ be distinct tangles in $G$, each of order $\theta$, where
$n \ge 1$. For $1 \le i \le n$ let $\mathcal{L}_i \subseteq \mathcal{T}_i$ be a location of order
$\le \frac{3}{4}\theta$ which $\theta$-isolates $\mathcal{T}_i$; and suppose that for every tangle
$\mathcal{T}$ in $G$ of order $\theta$, there is a unique $i$ with $1 \le i \le n$ such that
$\mathcal{L}_i \subseteq \mathcal{T}$. Let $(T, \tau)$ be a standard tree-decomposition of $G$
relative to $\mathcal{T}_1, \dots, \mathcal{T}_n$, where $V(T) = \{t_1, \dots, t_n\}$ and $t_i$
represents $\mathcal{T}_i$ for $1 \le i \le n$. Then for $1 \le i \le n$, the location of $t_i$ in
$(T, \tau)$ is an enlargement of $\mathcal{L}_i$ by tree-width $\le \frac{9}{4}\theta$.*" -/
theorem theorem_4_3_proof {Λ : Type w} [LinearOrder Λ] {n : ℕ}
    {G : Hypergraph α β} {lam : Hypergraph α β × Hypergraph α β → Λ}
    {θ : ℕ} (hθ : 2 ≤ θ)
    {𝒯 L : Fin n → Set (Hypergraph α β × Hypergraph α β)}
    {T : SimpleGraph (Fin n)} {τ : Fin n → Hypergraph α β}
    (hlam : GM10.IsTieBreaker G lam)
    (h𝒯 : ∀ i : Fin n, GM10.IsTangle G θ (𝒯 i))
    (hiso : ∀ i : Fin n, Isolates G lam θ (𝒯 i) (L i))
    (hord_L : ∀ i : Fin n, 4 * locationOrder (L i) ≤ 3 * θ)
    (huniq : ∀ 𝒯' : Set (Hypergraph α β × Hypergraph α β),
      GM10.IsTangle G θ 𝒯' → ∃! i : Fin n, L i ⊆ 𝒯')
    (hstd : IsStandardDecomposition G lam 𝒯 T τ)
    (i : Fin n) :
    IsLocationEnlargementByTreeWidth G (L i) (vertexLocation T τ i) ((9 / 4 : ℚ) * θ) := by
  classical
  have hD := hstd.isTreeDecomposition
  have hloc_star : GM10.IsLocation G (vertexLocation T τ i) := theorem_2_4_proof hD i
  -- Use Claim (1) to assign each `q ∈ vertexLocation T τ i` to a unique `p ∈ L i`.
  have hex_p : ∀ q, ∃ p, q ∈ vertexLocation T τ i → p ∈ L i ∧ q.1 ≤ p.1 ∧ p.2 ≤ q.2 := by
    intro q
    by_cases hq : q ∈ vertexLocation T τ i
    · obtain ⟨p, hp, h1, h2⟩ := (lemma_4_3_claim_1 hlam h𝒯 hiso hord_L huniq hstd i hq).2
      exact ⟨p, fun _ ↦ ⟨hp, h1, h2⟩⟩
    · exact ⟨(G, G), fun h ↦ (hq h).elim⟩
  let pick : Hypergraph α β × Hypergraph α β → Hypergraph α β × Hypergraph α β :=
    fun q ↦ (hex_p q).choose
  let part : Hypergraph α β × Hypergraph α β → Set (Hypergraph α β × Hypergraph α β) :=
    fun p ↦ {q ∈ vertexLocation T τ i | pick q = p}
  have henl : IsLocationEnlargementVia G (L i) (vertexLocation T τ i) part := by
    refine ⟨(hiso i).isLocation, hloc_star, fun p _ q hq ↦ hq.1,
      fun p₁ _ p₂ _ hne ↦ Set.disjoint_left.2 fun q hq₁ hq₂ ↦ hne (hq₁.2.symm.trans hq₂.2),
      ?_, fun p _ q ⟨hq_loc, hq_pick⟩ ↦ ?_⟩
    · ext q
      simp only [Set.mem_iUnion, part, Set.mem_sep_iff]
      exact ⟨fun ⟨_, _, hq, _⟩ ↦ hq, fun hq ↦ ⟨pick q, ((hex_p q).choose_spec hq).1, hq, rfl⟩⟩
    · subst hq_pick
      exact ((hex_p q).choose_spec hq_loc).2
  have hnonneg : (0 : ℚ) ≤ (9 / 4 : ℚ) * θ := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : ℚ) < 4), zero_mul]
    exact_mod_cast Nat.zero_le (9 * θ)
  refine ⟨hnonneg, part, henl, fun p hp ↦ ?_⟩
  let ℒ' := (fun q ↦ (q.1, q.2 ∩ p.1)) '' part p
  have ⟨hloc', hinter_eq, hord'_le⟩ := isLocation_inter_part henl hp
  have hord_star_lt : locationOrder (vertexLocation T τ i) < θ := by
    rw [locationOrder_lt_iff hloc_star (by omega)]
    intro q hq
    have h4 := (lemma_4_3_claim_1 hlam h𝒯 hiso hord_L huniq hstd i hq).1
    omega
  have hord'_lt : locationOrder ℒ' < θ := hord'_le.trans_lt hord_star_lt
  have htitanic' : ∀ ⦃r⦄, r ∈ ℒ' → GM10.IsTitanic p.1 r.1 r.2 := by
    rintro _ ⟨q, hq_part, rfl⟩
    have hq_tit : GM10.IsTitanic G q.1 q.2 :=
      lemma_4_3_claim_2 hlam h𝒯 hiso hord_L huniq hstd i (henl.part_subset hp hq_part)
    have hsep' : p.1.IsSeparation q.1 (q.2 ∩ p.1) :=
      hloc'.isSeparation (p := (q.1, q.2 ∩ p.1)) ⟨q, hq_part, rfl⟩
    exact (theorem_3_1_proof hq_tit.1 hsep' (hinter_eq hq_part).symm).1 hq_tit
  have h34 := theorem_3_4_proof hloc' htitanic' hθ hord'_lt
  rcases h34 with ⟨𝒯', h𝒯', hsub'⟩ | htw'_bound
  · exact (lemma_4_3_claim_4 h𝒯 hiso huniq hstd i henl hp h𝒯' hsub').elim
  · have htw_le := locationTreeWidth_part_union_swap_le henl hp
    have hp_ord_le : 4 * separationOrder p.1 p.2 ≤ 3 * θ := by
      have h1 := separationOrder_le_locationOrder (hiso i).isLocation hp
      have h2 := hord_L i
      omega
    have htw_int : locationTreeWidth G (part p ∪ {(p.2, p.1)}) * 4 ≤ 9 * (θ : ℤ) := by
      omega
    have htw_rat : (locationTreeWidth G (part p ∪ {(p.2, p.1)}) : ℚ) * 4 ≤ 9 * (θ : ℚ) := by
      exact_mod_cast htw_int
    rw [div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : ℚ) < 4)]
    exact htw_rat

/-! ## (4.4): Main Structure Theorem of Section 4 -/

private theorem tangles_finite (G : Hypergraph α β) (θ : ℕ) :
    {𝒯 : Set (Hypergraph α β × Hypergraph α β) | GM10.IsTangle G θ 𝒯}.Finite := by
  refine ((separations_finite G).powerset).subset fun 𝒯 h𝒯 p hp ↦ h𝒯.isSeparation hp

private theorem isTangle_truncate {G : Hypergraph α β} {θ θ' : ℕ}
    {𝒯 : Set (Hypergraph α β × Hypergraph α β)}
    (h𝒯 : GM10.IsTangle G θ 𝒯) (hθ' : 1 ≤ θ') (hle : θ' ≤ θ) :
    GM10.IsTangle G θ' {p ∈ 𝒯 | separationOrder p.1 p.2 < θ'} where
  one_le := hθ'
  isSeparation _ _ h := h𝒯.isSeparation h.1
  order_lt _ _ h := h.2
  axiom1 A B hsep hord := by
    rcases h𝒯.axiom1 hsep (hord.trans_le hle) with h1 | h2
    · exact Or.inl ⟨h1, hord⟩
    · exact Or.inr ⟨h2, by rwa [GM10.separationOrder_comm]⟩
  axiom2 _ _ _ _ _ _ h1 h2 h3 := h𝒯.axiom2 h1.1 h2.1 h3.1
  axiom3 _ _ h := h𝒯.axiom3 h.1

private theorem isolates_mono {Λ : Type*} [LE Λ] {G : Hypergraph α β}
    {lam : Hypergraph α β × Hypergraph α β → Λ} {θ θ' : ℕ}
    {𝒯 ℒ : Set (Hypergraph α β × Hypergraph α β)}
    (hiso : Isolates G lam θ 𝒯 ℒ) (hle : θ ≤ θ') :
    Isolates G lam θ' 𝒯 ℒ where
  isLocation := hiso.isLocation
  subset := hiso.subset
  locationOrder_lt := hiso.locationOrder_lt.trans_le hle
  order_lt _ _ h := (hiso.order_lt h).trans_le hle
  distinction_le _ _ hCD _ _ h𝒯' hle' hDC _ _ hdist :=
    hiso.distinction_le hCD h𝒯' (hle.trans hle') hDC hdist

/-- **Graph Minors XVIII, (4.4)** (page 88):
"4.4. *Let $\lambda$ be a tie-breaker in a hypergraph $G$, and let $\theta \ge 1$ be an integer.
For each tangle $\mathcal{T}$ in $G$ of order $\ge \theta$ let
$\mathcal{L}(\mathcal{T}) \subseteq \mathcal{T}$ be a location which $\theta$-isolates
$\mathcal{T}$, and let $G$ have a tangle of order $\ge \frac{4}{3}\theta$. Then there is a
tree-decomposition $(T, \tau)$ of $G$ with the following properties:*
- *(T, \tau) is proper and rotund,*
- *for each $e \in E(T)$, the separations made by $e$ under $(T, \tau)$ are robust,*
- *for each $t \in V(T)$, let $\mathcal{L}$ be the location of $t$ in $(T, \tau)$; then there is a
  tangle $\mathcal{T}$ in $G$ of order $\ge \frac{4}{3}\theta$ with
  $\mathcal{L} \subseteq \mathcal{T}$, such that $\mathcal{L}$ is an enlargement of
  $\mathcal{L}(\mathcal{T})$ by tree-width $\le 3\theta + 1$.*" -/
theorem theorem_4_4_proof {Λ : Type w} [LinearOrder Λ]
    (G : Hypergraph α β) (lam : Hypergraph α β × Hypergraph α β → Λ)
    (hlam : GM10.IsTieBreaker G lam)
    (θ : ℕ) (hθ : 1 ≤ θ)
    (L : Set (Hypergraph α β × Hypergraph α β) → Set (Hypergraph α β × Hypergraph α β))
    (hiso : ∀ ⦃θ' : ℕ⦄ ⦃𝒯 : Set (Hypergraph α β × Hypergraph α β)⦄,
      θ ≤ θ' → GM10.IsTangle G θ' 𝒯 → Isolates G lam θ 𝒯 (L 𝒯))
    (hex_tangle : ∃ (θ₀ : ℕ) (𝒯₀ : Set (Hypergraph α β × Hypergraph α β)),
      4 * θ ≤ 3 * θ₀ ∧ GM10.IsTangle G θ₀ 𝒯₀) :
    ∃ (n : ℕ) (T : SimpleGraph (Fin n)) (τ : Fin n → Hypergraph α β),
      1 ≤ n ∧
      GM10.IsTreeDecomposition G T τ ∧
      IsProper G T τ ∧
      IsRotund G T τ ∧
      (∀ ⦃e : Sym2 (Fin n)⦄, e ∈ T.edgeSet → ∀ ⦃A B : Hypergraph α β⦄,
        GM10.MakesSeparation T τ e A B → GM10.IsRobust G A B) ∧
      (∀ i : Fin n, ∃ (θ' : ℕ) (𝒯 : Set (Hypergraph α β × Hypergraph α β)),
        4 * θ ≤ 3 * θ' ∧
        GM10.IsTangle G θ' 𝒯 ∧
        vertexLocation T τ i ⊆ 𝒯 ∧
        IsLocationEnlargementByTreeWidth G (L 𝒯) (vertexLocation T τ i) (3 * θ + 1)) := by
  classical
  -- Let `θ'` be the least integer with `3 * θ' ≥ 4 * θ`, namely `(4 * θ + 2) / 3`.
  let θ' : ℕ := (4 * θ + 2) / 3
  have hθ'_ge : 4 * θ ≤ 3 * θ' := by omega
  have hθ'_le : 3 * θ' ≤ 4 * θ + 2 := by omega
  have hθ'_two : 2 ≤ θ' := by omega
  have hθ_le_θ' : θ ≤ θ' := by omega
  -- Construct a tangle of order `θ'` in `G` by truncating `𝒯₀`.
  obtain ⟨θ₀, 𝒯₀, hθ₀_ge, h𝒯₀⟩ := hex_tangle
  have hθ'_le_θ₀ : θ' ≤ θ₀ := by omega
  let 𝒯₁ := {p ∈ 𝒯₀ | separationOrder p.1 p.2 < θ'}
  have h𝒯₁ : GM10.IsTangle G θ' 𝒯₁ := isTangle_truncate h𝒯₀ (by omega) hθ'_le_θ₀
  -- Enumerate all tangles of order `θ'` in `G`.
  let S := {𝒯 : Set (Hypergraph α β × Hypergraph α β) | GM10.IsTangle G θ' 𝒯}
  have hS_fin : S.Finite := tangles_finite G θ'
  let S_fin := hS_fin.toFinset
  let m := Fintype.card S_fin
  have hm_pos : 1 ≤ m := Fintype.card_pos_iff.2 ⟨⟨𝒯₁, hS_fin.mem_toFinset.2 h𝒯₁⟩⟩
  let eS : Fin m ≃ S_fin := (Fintype.equivFin S_fin).symm
  let 𝒯_all : Fin m → Set (Hypergraph α β × Hypergraph α β) := fun j ↦ (eS j).val
  have h𝒯_all : ∀ j : Fin m, GM10.IsTangle G θ' (𝒯_all j) :=
    fun j ↦ (hS_fin.mem_toFinset.1 (eS j).property)
  have hinj_all : Function.Injective 𝒯_all :=
    fun j₁ j₂ heq ↦ eS.injective (Subtype.ext heq)
  have hiso_all : ∀ j : Fin m, Isolates G lam θ' (𝒯_all j) (L (𝒯_all j)) :=
    fun j ↦ isolates_mono (hiso hθ_le_θ' (h𝒯_all j)) hθ_le_θ'
  -- Apply (4.2) to obtain `I ⊆ Fin m`.
  obtain ⟨I, hI_uniq⟩ := theorem_4_2_proof hlam h𝒯_all hinj_all hiso_all
  let I_fin := I.toFinset
  let n := Fintype.card I_fin
  have hn_pos : 1 ≤ n := by
    obtain ⟨j₀, _⟩ := eS.surjective ⟨𝒯₁, hS_fin.mem_toFinset.2 h𝒯₁⟩
    obtain ⟨i₀, ⟨hi₀_I, _⟩, _⟩ := hI_uniq j₀
    exact Fintype.card_pos_iff.2 ⟨⟨i₀, Set.mem_toFinset.2 hi₀_I⟩⟩
  let eI : Fin n ≃ I_fin := (Fintype.equivFin I_fin).symm
  let 𝒯_sub : Fin n → Set (Hypergraph α β × Hypergraph α β) := fun i ↦ 𝒯_all (eI i).val
  have h𝒯_sub : ∀ i : Fin n, GM10.IsTangle G θ' (𝒯_sub i) := fun i ↦ h𝒯_all (eI i).val
  have hinj_sub : Function.Injective 𝒯_sub :=
    fun i₁ i₂ heq ↦ eI.injective (Subtype.ext (hinj_all heq))
  have hiso_sub : ∀ i : Fin n, Isolates G lam θ' (𝒯_sub i) (L (𝒯_sub i)) :=
    fun i ↦ hiso_all (eI i).val
  have hord_L_sub : ∀ i : Fin n, 4 * locationOrder (L (𝒯_sub i)) ≤ 3 * θ' := by
    intro i
    have hlt : locationOrder (L (𝒯_sub i)) < θ :=
      (hiso hθ_le_θ' (h𝒯_sub i)).locationOrder_lt
    omega
  have huniq_sub : ∀ 𝒯' : Set (Hypergraph α β × Hypergraph α β),
      GM10.IsTangle G θ' 𝒯' → ∃! i : Fin n, L (𝒯_sub i) ⊆ 𝒯' := by
    intro 𝒯' h𝒯'
    obtain ⟨j, hj⟩ := eS.surjective ⟨𝒯', hS_fin.mem_toFinset.2 h𝒯'⟩
    have hj_eq : 𝒯_all j = 𝒯' := congrArg Subtype.val hj
    rw [← hj_eq]
    obtain ⟨i_m, ⟨hi_I, hi_sub⟩, hi_uniq⟩ := hI_uniq j
    obtain ⟨i, hi_eq⟩ := eI.surjective ⟨i_m, Set.mem_toFinset.2 hi_I⟩
    have hi_val : (eI i).val = i_m := congrArg Subtype.val hi_eq
    refine ⟨i, ?_, fun i' hi'_sub ↦ ?_⟩
    · dsimp only [𝒯_sub]
      rwa [hi_val]
    · have hi'_I : (eI i').val ∈ I := Set.mem_toFinset.1 (eI i').property
      have heq_m : (eI i').val = i_m := hi_uniq (eI i').val ⟨hi'_I, hi'_sub⟩
      exact eI.injective (Subtype.ext (heq_m.trans hi_val.symm))
  -- Apply (2.6) and (2.7) to get a standard decomposition `(T, τ)` relative to `𝒯_sub`.
  obtain ⟨T, τ, hstd⟩ := theorem_2_6_proof G lam θ' 𝒯_sub hn_pos hlam h𝒯_sub hinj_sub
  have ⟨hproper, hrotund, hrobust⟩ := theorem_2_7_proof hlam h𝒯_sub hstd
  refine ⟨n, T, τ, hn_pos, hstd.isTreeDecomposition, hproper, hrotund, hrobust, fun i ↦ ?_⟩
  have henl_i := theorem_4_3_proof hθ'_two hlam h𝒯_sub hiso_sub hord_L_sub huniq_sub hstd i
  rcases henl_i with ⟨_, part, henl, htw_part⟩
  refine ⟨θ', 𝒯_sub i, hθ'_ge, h𝒯_sub i, ?_, ?_⟩
  · rintro _ ⟨j, hadj, rfl⟩
    rw [Sym2.eq_swap]
    exact (isDistinction_treeDecompSide_of_adj h𝒯_sub hstd hadj).1.1
  · have hnonneg : (0 : ℚ) ≤ 3 * (θ : ℚ) + 1 := by
      exact_mod_cast Nat.zero_le (3 * θ + 1)
    refine ⟨hnonneg, part, henl, fun p hp ↦ ?_⟩
    have h_rat := htw_part hp
    -- Convert `(locationTreeWidth ... : ℚ) ≤ (9 / 4 : ℚ) * θ'` to integer arithmetic.
    have h_mul : (locationTreeWidth G (part p ∪ {(p.2, p.1)}) : ℚ) * 4 ≤
        9 * (θ' : ℚ) := by
      rwa [div_mul_eq_mul_div, le_div_iff₀ (by decide : (0 : ℚ) < 4)] at h_rat
    have h_int : locationTreeWidth G (part p ∪ {(p.2, p.1)}) * 4 ≤ 9 * (θ' : ℤ) := by
      exact_mod_cast h_mul
    have h_le : locationTreeWidth G (part p ∪ {(p.2, p.1)}) ≤ 3 * (θ : ℤ) + 1 := by omega
    exact_mod_cast h_le

end PaperLib.GraphMinor.GM18
