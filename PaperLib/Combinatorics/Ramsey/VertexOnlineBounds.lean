module

public import PaperLib.Combinatorics.Ramsey.VertexOnline
public import Mathlib.Analysis.Asymptotics.Defs

/-!
# Quantitative Bounds for the Vertex Online Ramsey Game

Quantitative upper and lower bounds, strategy constructions, and asymptotic open problems for the
multicolor `k`-uniform vertex online Ramsey numbers `Finset.vertexOnlineRamsey` and
`Finset.vertexOnlineRamsey₂`, proved under standard Lean axioms:

1. **Complete-clique strategy, attainment, monotonicity, and binomial bounds**:
   `Finset.completeVertexOnlineStrategy` queries every `(k - 1)`-subset of `Finset.range r` in
   each round `r ≥ k - 1`, proving `Finset.builderWinsWithin_hypergraphRamsey`, attainment
   `Finset.exists_builderWinsWithin_vertexOnlineRamsey`, the offline binomial upper bounds
   `Finset.vertexOnlineRamsey_le_choose_hypergraphRamsey` and
   `Finset.vertexOnlineRamsey₂_le_choose_hypergraphRamsey₂`, target monotonicity
   `Finset.vertexOnlineRamsey_mono` and `Finset.vertexOnlineRamsey₂_mono`, and the
   constant-Painter lower bounds `Finset.choose_le_vertexOnlineRamsey`,
   `Finset.max_choose_le_vertexOnlineRamsey₂`, and `Finset.le_vertexOnlineRamsey_of_lt`.
2. **Conlon–Fox–Sudakov 2-uniform prefix-tree upper bound**:
   `Finset.cfsGraphStrategy` implements the binary-word prefix-tree Builder strategy of Conlon,
   Fox, and Sudakov (*J. Amer. Math. Soc.* **23** (2010), 247–266), establishing
   `Finset.builderWinsWithin_cfsGraphStrategy`, `Finset.exists_builderWinsWithin_cfs`, and
   `Finset.vertexOnlineRamsey₂_two_le_cfs` (bound
   `(s + t - 4) * (s + t - 2).choose (s - 1)` for `2 ≤ s`, `2 ≤ t`, `5 ≤ s + t`), together with
   the exact boundary value `Finset.vertexOnlineRamsey₂_two_two_two` (`1`) witnessing sharpness of
   `5 ≤ s + t`.
3. **Sub-binomial vertex online Ramsey conjecture**:
   `Finset.VertexOnlineSubbinomialConjecture` formalizes the open problem asking whether the
   diagonal `k`-uniform vertex online Ramsey number is `o((hypergraphRamsey₂ k t t).choose k)` as
   `t → ∞` for every `k ≥ 2`, alongside `Finset.not_isLittleO_vertexOnlineRamsey₂_one` showing
   that the hypothesis `2 ≤ k` cannot be weakened to `1 ≤ k`.

## Main declarations

- `Finset.completeVertexOnlineStrategy`,
  `Finset.isLegalVertexOnlineStrategy_completeVertexOnlineStrategy`,
  `Finset.builderWinsWithin_hypergraphRamsey`,
  `Finset.exists_builderWinsWithin_vertexOnlineRamsey`,
  `Finset.exists_builderWinsWithin_vertexOnlineRamsey₂`: complete-clique Builder strategy and
  extremal budget attainment.
- `Finset.vertexOnlineRamsey_le_choose_hypergraphRamsey`,
  `Finset.vertexOnlineRamsey₂_le_choose_hypergraphRamsey₂`,
  `Finset.vertexOnlineRamsey_mono`, `Finset.vertexOnlineRamsey₂_mono`,
  `Finset.choose_le_vertexOnlineRamsey`, `Finset.max_choose_le_vertexOnlineRamsey₂`,
  `Finset.le_vertexOnlineRamsey_of_lt`, `Finset.le_vertexOnlineRamsey₂_of_lt`,
  `Finset.sub_one_le_vertexOnlineRamsey_two`, `Finset.vertexOnlineRamsey₂_self`: binomial upper
  and lower bounds, target monotonicity, and diagonal base evaluation.
- `Finset.cfsGraphStrategy`, `Finset.isLegalVertexOnlineStrategy_cfsGraphStrategy`,
  `Finset.builderWinsWithin_cfsGraphStrategy`, `Finset.exists_builderWinsWithin_cfs`,
  `Finset.vertexOnlineRamsey₂_two_le_cfs`, `Finset.vertexOnlineRamsey₂_two_le_of_gt`,
  `Finset.vertexOnlineRamsey₂_two_two_two`: Conlon–Fox–Sudakov binary-word strategy and
  quantitative graph vertex online Ramsey bound.
- `Finset.VertexOnlineSubbinomialConjecture`, `Finset.vertexOnlineSubbinomialConjecture_def`,
  `Finset.vertexOnlineSubbinomialConjecture_iff`,
  `Finset.isLittleO_vertexOnlineRamsey₂_of_vertexOnlineSubbinomialConjecture`,
  `Finset.not_isLittleO_vertexOnlineRamsey₂_one`: canonical open conjecture and `k = 1` sharpness.

## References

* Dániel Dobák, Eion Mulrenin, *Recursive upper bounds for the vertex online Ramsey game with
  applications to hypergraph Ramsey numbers*, arXiv:2605.16607 (2026) (source licensed under CC
  BY 4.0).
-/

public section

namespace Finset

/-! ### 1. Complete-Clique Strategy, Attainment, Monotonicity, and Binomial Bounds -/

section BinomialBounds

private def roundOfList (r k : ℕ) (κ : Type*) :
    ∀ (bs : List (Finset ℕ)) (seen : Finset (Finset ℕ)),
      (∀ b ∈ bs, b ⊆ range r ∧ b.card = k - 1) →
      bs.Nodup → (∀ b ∈ bs, b ∉ seen) → VertexOnlineRound r k κ seen
  | [], _, _, _, _ => .stop
  | b :: bs, seen, hbs, hnodup, hdisj =>
    have hb := hbs b (by simp)
    have hnd := List.nodup_cons.mp hnodup
    .ask b hb.1 hb.2 (hdisj b (by simp)) fun _ ↦
      roundOfList r k κ bs (insert b seen)
        (fun x hx ↦ hbs x (List.mem_cons_of_mem b hx))
        hnd.2
        (fun x hx hmem ↦ by
          rcases mem_insert.mp hmem with rfl | hxs
          · exact hnd.1 hx
          · exact hdisj x (List.mem_cons_of_mem b hx) hxs)

private lemma roundOfList_ne_stop_of_ne_nil {r k : ℕ} {κ : Type*} {bs : List (Finset ℕ)}
    {seen : Finset (Finset ℕ)} (hne : bs ≠ [])
    (hbs : ∀ b ∈ bs, b ⊆ range r ∧ b.card = k - 1)
    (hnodup : bs.Nodup) (hdisj : ∀ b ∈ bs, b ∉ seen) :
    roundOfList r k κ bs seen hbs hnodup hdisj ≠ .stop := by
  cases bs with
  | nil => exact absurd rfl hne
  | cons b bs => simp [roundOfList]

private lemma playVertexOnlineRound_roundOfList_mem {r k : ℕ} {κ : Type*} {t : κ → ℕ}
    {P : OnlinePainter κ} :
    ∀ (bs : List (Finset ℕ)) (seen : Finset (Finset ℕ))
      (hbs : ∀ b ∈ bs, b ⊆ range r ∧ b.card = k - 1)
      (hnodup : bs.Nodup) (hdisj : ∀ b ∈ bs, b ∉ seen)
      (edges cur : List (Finset ℕ × κ)),
      (playVertexOnlineRound k t P r
        (roundOfList r k κ bs seen hbs hnodup hdisj) edges cur).2.2 = false →
      ∀ b ∈ bs, ∃ c : κ,
        (insert r b, c) ∈
          (playVertexOnlineRound k t P r
            (roundOfList r k κ bs seen hbs hnodup hdisj) edges cur).1
  | [], _, _, _, _, _, _, _, b, hb => by simp at hb
  | b₀ :: bs, seen, hbs, hnodup, hdisj, edges, cur, hnwon, b, hb => by
    simp only [roundOfList, playVertexOnlineRound_ask] at hnwon ⊢
    split_ifs at hnwon ⊢ with hmono
    rcases List.mem_cons.mp hb with rfl | hbs_mem
    · refine ⟨P edges (insert r b), ?_⟩
      have hsub' : ∀ x ∈ bs, x ⊆ range r ∧ x.card = k - 1 :=
        fun x hx ↦ hbs x (List.mem_cons_of_mem b hx)
      have hnd' := (List.nodup_cons.mp hnodup).2
      have hdisj' : ∀ x ∈ bs, x ∉ insert b seen := fun x hx hmem ↦ by
        rcases mem_insert.mp hmem with rfl | hxs
        · exact (List.nodup_cons.mp hnodup).1 hx
        · exact hdisj x (List.mem_cons_of_mem b hx) hxs
      have hpref := (playVertexOnlineRound_prefix k r t P
        (roundOfList r k κ bs (insert b seen) hsub' hnd' hdisj')
        (edges ++ [(insert r b, P edges (insert r b))])
        (cur ++ [(b, P edges (insert r b))])).1
      exact hpref.subset (by simp)
    · exact playVertexOnlineRound_roundOfList_mem bs (insert b₀ seen) _ _ _ _ _ hnwon b hbs_mem

/-- The exhaustive `k`-uniform `κ`-color Builder strategy that, for `1 ≤ k` and each round `r`,
sequentially queries `insert r base` for every `(k - 1)`-element subset `base` of `Finset.range r`
regardless of Painter's responses, and stops immediately when `k = 0` or `r < k - 1`. -/
noncomputable def completeVertexOnlineStrategy (k : ℕ) (κ : Type*) :
    VertexOnlineStrategy k κ := fun past ↦
  if 1 ≤ k then
    let s := (range past.length).powersetCard (k - 1)
    roundOfList past.length k κ s.toList ∅
      (fun b hb ↦ mem_powersetCard.mp (mem_toList.mp hb))
      s.nodup_toList
      (fun _ _ ↦ by simp)
  else .stop

/-- `completeVertexOnlineStrategy 0 κ` stops immediately in every round. -/
@[simp]
theorem completeVertexOnlineStrategy_of_zero (κ : Type*) (past : List (List (Finset ℕ × κ))) :
    completeVertexOnlineStrategy 0 κ past = .stop := by
  simp [completeVertexOnlineStrategy]

/-- `completeVertexOnlineStrategy k κ` stops in any round with fewer than `k - 1` prior
vertices. -/
@[simp]
theorem completeVertexOnlineStrategy_of_lt {k : ℕ} (κ : Type*)
    {past : List (List (Finset ℕ × κ))} (h : past.length < k - 1) :
    completeVertexOnlineStrategy k κ past = .stop :=
  VertexOnlineRound.eq_stop_of_lt h _

/-- For `1 ≤ k`, `Finset.completeVertexOnlineStrategy k κ` is a legal `k`-uniform Builder strategy
for every color type `κ` (including empty `κ`). -/
theorem isLegalVertexOnlineStrategy_completeVertexOnlineStrategy {k : ℕ} (hk : 1 ≤ k)
    (κ : Type*) : IsLegalVertexOnlineStrategy k (completeVertexOnlineStrategy k κ) := by
  rw [isLegalVertexOnlineStrategy_iff]
  intro past hp
  simp only [completeVertexOnlineStrategy, hk, ↓reduceIte]
  apply roundOfList_ne_stop_of_ne_nil
  intro hnil
  have hne : ((range past.length).powersetCard (k - 1)).Nonempty := by
    rw [powersetCard_nonempty, card_range]
    omega
  rcases hne with ⟨b, hb⟩
  have hmem : b ∈ ((range past.length).powersetCard (k - 1)).toList := mem_toList.mpr hb
  rw [hnil] at hmem
  simp at hmem

private lemma playVertexOnlineAux_complete_mem {k : ℕ} (hk : 1 ≤ k) {κ : Type*} {t : κ → ℕ}
    {P : OnlinePainter κ} :
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × κ))) (edges : List (Finset ℕ × κ)),
      (playVertexOnlineAux k t (completeVertexOnlineStrategy k κ) P rem past edges).won = false →
      ∀ r, past.length ≤ r → r < past.length + rem →
        ∀ b : Finset ℕ, b ⊆ range r → b.card = k - 1 →
          ∃ c : κ, (insert r b, c) ∈
            (playVertexOnlineAux k t (completeVertexOnlineStrategy k κ) P rem past edges).edges
  | 0, _, _, _, _, hlo, hhi, _, _, _ => by omega
  | rem + 1, past, edges, hnwon, r, hlo, hhi, b, hb_sub, hb_card => by
    rw [playVertexOnlineAux_succ] at hnwon ⊢
    dsimp only at hnwon ⊢
    split_ifs at hnwon ⊢ with hstart hres
    rcases eq_or_lt_of_le hlo with rfl | hgt
    · have hrw : completeVertexOnlineStrategy k κ past =
          roundOfList past.length k κ
            ((range past.length).powersetCard (k - 1)).toList ∅
            (fun x hx ↦ mem_powersetCard.mp (mem_toList.mp hx))
            ((range past.length).powersetCard (k - 1)).nodup_toList
            (fun _ _ ↦ by simp) := by
        simp [completeVertexOnlineStrategy, hk]
      have hres_f : (playVertexOnlineRound k t P past.length
          (completeVertexOnlineStrategy k κ past) edges []).2.2 = false :=
        Bool.eq_false_iff.mpr hres
      rw [hrw] at hres_f
      have hb_mem : b ∈ ((range past.length).powersetCard (k - 1)).toList :=
        mem_toList.mpr (mem_powersetCard.mpr ⟨hb_sub, hb_card⟩)
      obtain ⟨c, hc⟩ :=
        playVertexOnlineRound_roundOfList_mem _ ∅ _ _ _ edges [] hres_f b hb_mem
      rw [← hrw] at hc
      have hpref := (playVertexOnlineAux_edges_prefix k t (completeVertexOnlineStrategy k κ) P rem
        (past ++ [(playVertexOnlineRound k t P past.length
          (completeVertexOnlineStrategy k κ past) edges []).2.1])
        (playVertexOnlineRound k t P past.length
          (completeVertexOnlineStrategy k κ past) edges []).1).1
      exact ⟨c, hpref.subset hc⟩
    · refine playVertexOnlineAux_complete_mem hk rem _ _ hnwon r ?_ ?_ b hb_sub hb_card <;>
        (rw [List.length_append, List.length_singleton]; omega)

/-- For `1 ≤ k` and any finite color type `κ`, `Finset.completeVertexOnlineStrategy k κ` wins the
`k`-uniform `t`-target vertex online Ramsey game within `N = hypergraphRamsey k t` vertices and
`N.choose k` edges against every adaptive Painter. -/
theorem builderWinsWithin_hypergraphRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ]
    (t : κ → ℕ) :
    BuilderWinsWithin k t (completeVertexOnlineStrategy k κ)
      (hypergraphRamsey k t) ((hypergraphRamsey k t).choose k) := by
  refine ⟨isLegalVertexOnlineStrategy_completeVertexOnlineStrategy hk κ, fun P ↦ ?_⟩
  set V := hypergraphRamsey k t
  set B := completeVertexOnlineStrategy k κ
  refine ⟨?_, playVertexOnlineGame_le_verts k t B P V,
    playVertexOnlineGame_edges_length_le_choose hk⟩
  by_contra hnotwon
  have hnwon : (playVertexOnlineGame k t B P V).won = false := Bool.eq_false_iff.mpr hnotwon
  have hnomono := (playVertexOnlineGame_not_won_not_hasMonoClique hnwon).2
  have haux_eq : playVertexOnlineGame k t B P V = playVertexOnlineAux k t B P V [] [] := by
    rw [playVertexOnlineGame_def]
    split_ifs with h0
    · exfalso
      have hnwon0 := hnwon
      rw [playVertexOnlineGame_def] at hnwon0
      simp only [h0, ↓reduceIte] at hnwon0
      simp at hnwon0
    · rfl
  have hnwon_aux : (playVertexOnlineAux k t B P V [] []).won = false := haux_eq ▸ hnwon
  have hall : ∀ e' : {e : Finset (Fin V) // e.card = k},
      ∃ c : κ, (e'.val.map ⟨Fin.val, Fin.val_injective⟩, c) ∈
        (playVertexOnlineGame k t B P V).edges := by
    rintro ⟨e', he'k⟩
    let e : Finset ℕ := e'.map ⟨Fin.val, Fin.val_injective⟩
    have he_card : e.card = k := (card_map _).trans he'k
    have he_ne : e.Nonempty := card_pos.mp (by omega)
    have he_sub : e ⊆ range V := fun x hx ↦ by
      rcases mem_map.mp hx with ⟨y, _, rfl⟩
      exact mem_range.mpr y.isLt
    let r := e.max' he_ne
    have hr_mem : r ∈ e := max'_mem e he_ne
    have hr_lt : r < V := mem_range.mp (he_sub hr_mem)
    have hb_sub : e.erase r ⊆ range r := fun x hx ↦ by
      rcases mem_erase.mp hx with ⟨hne, hxe⟩
      exact mem_range.mpr (lt_of_le_of_ne (le_max' e x hxe) hne)
    have hb_card : (e.erase r).card = k - 1 := by
      rw [card_erase_of_mem hr_mem, he_card]
    obtain ⟨c, hc⟩ := playVertexOnlineAux_complete_mem hk V [] [] hnwon_aux r
      (by simp) (by simpa using hr_lt) (e.erase r) hb_sub hb_card
    rw [insert_erase hr_mem, ← haux_eq] at hc
    exact ⟨c, hc⟩
  let col : {e : Finset (Fin V) // e.card = k} → κ := fun e' ↦ (hall e').choose
  obtain ⟨i, S', hS'card, hS'mono⟩ :=
    isHypergraphRamsey_iff.mp (isHypergraphRamsey_hypergraphRamsey k t) col
  let S : Finset ℕ := S'.map ⟨Fin.val, Fin.val_injective⟩
  have hSsub : S ⊆ range V := fun x hx ↦ by
    rcases mem_map.mp hx with ⟨y, _, rfl⟩
    exact mem_range.mpr y.isLt
  refine hnomono (hasMonoClique_iff.mpr ⟨i, S, hSsub, (card_map _).trans hS'card, ?_⟩)
  intro e hek heS
  let f : Subtype (· ∈ e) ↪ Fin V :=
    ⟨fun x ↦ ⟨x.val, mem_range.mp (hSsub (heS x.property))⟩, fun _ _ h ↦ Subtype.ext (Fin.mk.inj h)⟩
  let e' : Finset (Fin V) := e.attach.map f
  have he'k : e'.card = k := (card_map _).trans (card_attach.trans hek)
  have he'S : e' ⊆ S' := fun y hy ↦ by
    rcases mem_map.mp hy with ⟨⟨x, hx⟩, _, rfl⟩
    rcases mem_map.mp (heS hx) with ⟨z, hz, hzx⟩
    exact (Fin.ext hzx : z = f ⟨x, hx⟩) ▸ hz
  have hmap_eq : e'.map ⟨Fin.val, Fin.val_injective⟩ = e := by
    ext x
    rw [mem_map]
    exact ⟨fun ⟨y, hy, hyx⟩ ↦ by
      rcases mem_map.mp hy with ⟨⟨a, ha⟩, _, rfl⟩
      exact hyx ▸ ha,
      fun hx ↦ ⟨f ⟨x, hx⟩, mem_map.mpr ⟨⟨x, hx⟩, mem_attach _ _, rfl⟩, rfl⟩⟩
  have hcol_i : col ⟨e', he'k⟩ = i := isUniformMono_iff.mp hS'mono e' he'k he'S
  have hmem := (hall ⟨e', he'k⟩).choose_spec
  change (e'.map ⟨Fin.val, Fin.val_injective⟩, col ⟨e', he'k⟩) ∈
    (playVertexOnlineGame k t B P V).edges at hmem
  rwa [hmap_eq, hcol_i] at hmem

/-- Attainment of `Finset.vertexOnlineRamsey`: for `1 ≤ k` and `[Finite κ]`, there exist a legal
Builder strategy `B` and a vertex horizon `V` winning within `vertexOnlineRamsey k t` edges. -/
theorem exists_builderWinsWithin_vertexOnlineRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ]
    (t : κ → ℕ) : ∃ B V, BuilderWinsWithin k t B V (vertexOnlineRamsey k t) := by
  rw [vertexOnlineRamsey_def]
  exact Nat.sInf_mem (show {E : ℕ | ∃ B V, BuilderWinsWithin k t B V E}.Nonempty from
    ⟨(hypergraphRamsey k t).choose k, completeVertexOnlineStrategy k κ, hypergraphRamsey k t,
      builderWinsWithin_hypergraphRamsey hk t⟩)

/-- Attainment of the two-color `Finset.vertexOnlineRamsey₂` for `1 ≤ k`. -/
theorem exists_builderWinsWithin_vertexOnlineRamsey₂ {k : ℕ} (hk : 1 ≤ k) (s t : ℕ) :
    ∃ B V,
      BuilderWinsWithin k (Fin.cases s (fun _ : Fin 1 ↦ t)) B V (vertexOnlineRamsey₂ k s t) := by
  rw [vertexOnlineRamsey₂_def]
  exact exists_builderWinsWithin_vertexOnlineRamsey hk _

/-- Trivial offline-clique upper bound: `vertexOnlineRamsey k t ≤ (hypergraphRamsey k t).choose k`
for `1 ≤ k` and `[Finite κ]`. -/
theorem vertexOnlineRamsey_le_choose_hypergraphRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ]
    (t : κ → ℕ) : vertexOnlineRamsey k t ≤ (hypergraphRamsey k t).choose k :=
  vertexOnlineRamsey_le_of_builderWinsWithin (builderWinsWithin_hypergraphRamsey hk t)

/-- Two-color offline-clique upper bound:
`vertexOnlineRamsey₂ k s t ≤ (hypergraphRamsey₂ k s t).choose k` for `1 ≤ k`. -/
theorem vertexOnlineRamsey₂_le_choose_hypergraphRamsey₂ {k : ℕ} (hk : 1 ≤ k) (s t : ℕ) :
    vertexOnlineRamsey₂ k s t ≤ (hypergraphRamsey₂ k s t).choose k := by
  rw [vertexOnlineRamsey₂_def, ← hypergraphRamsey_fin_two]
  exact vertexOnlineRamsey_le_choose_hypergraphRamsey hk _

/-- Monotonicity of `Finset.vertexOnlineRamsey` in the target-size tuple `t` for `1 ≤ k`. -/
theorem vertexOnlineRamsey_mono {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ] {t₁ t₂ : κ → ℕ}
    (hle : ∀ c, t₁ c ≤ t₂ c) : vertexOnlineRamsey k t₁ ≤ vertexOnlineRamsey k t₂ := by
  obtain ⟨B, V, hwin⟩ := exists_builderWinsWithin_vertexOnlineRamsey hk t₂
  exact vertexOnlineRamsey_le_of_builderWinsWithin (hwin.mono_target hle)

/-- Monotonicity of `Finset.vertexOnlineRamsey₂` in both target clique orders for `1 ≤ k`. -/
theorem vertexOnlineRamsey₂_mono {k s₁ s₂ t₁ t₂ : ℕ} (hk : 1 ≤ k) (hs : s₁ ≤ s₂) (ht : t₁ ≤ t₂) :
    vertexOnlineRamsey₂ k s₁ t₁ ≤ vertexOnlineRamsey₂ k s₂ t₂ := by
  rw [vertexOnlineRamsey₂_def, vertexOnlineRamsey₂_def]
  exact vertexOnlineRamsey_mono hk fun ⟨i, hi⟩ ↦ match i, hi with
    | 0, _ => hs
    | 1, _ => ht

/-- Constant-Painter binomial lower bound: when `1 ≤ k` and `k ≤ t c'` for every color `c'`,
Builder must construct at least `(t c).choose k` edges in the worst case. -/
theorem choose_le_vertexOnlineRamsey {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ] {t : κ → ℕ}
    (ht : ∀ c', k ≤ t c') (c : κ) : (t c).choose k ≤ vertexOnlineRamsey k t := by
  obtain ⟨B, V, hwin⟩ := exists_builderWinsWithin_vertexOnlineRamsey hk t
  let P : OnlinePainter κ := fun _ _ ↦ c
  have hP := hwin.2 P
  obtain ⟨i, S, _, hScard, hSedges⟩ :=
    hasMonoClique_iff.mp (playVertexOnlineGame_won_hasMonoClique hP.1)
  obtain ⟨e₀, he₀S, he₀k⟩ := exists_subset_card_eq ((ht i).trans_eq hScard.symm)
  obtain ⟨_, _, hi_eq⟩ := playVertexOnlineGame_edges_mem_color (hSedges e₀ he₀k he₀S)
  have hic : i = c := hi_eq
  subst hic
  have hsub : S.powersetCard k ⊆
      ((playVertexOnlineGame k t B P V).edges.map Prod.fst).toFinset := fun e he ↦ by
    rcases mem_powersetCard.mp he with ⟨heS, hek⟩
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨(e, i), hSedges e hek heS, rfl⟩)
  calc (t i).choose k
      = (S.powersetCard k).card := by rw [card_powersetCard, hScard]
    _ ≤ ((playVertexOnlineGame k t B P V).edges.map Prod.fst).toFinset.card := card_le_card hsub
    _ = (playVertexOnlineGame k t B P V).edges.length := by
        rw [List.toFinset_card_of_nodup (playVertexOnlineGame_edges_nodup k t B P V),
          List.length_map]
    _ ≤ vertexOnlineRamsey k t := hP.2.2

/-- Two-color constant-Painter binomial lower bound:
`max (s.choose k) (t.choose k) ≤ vertexOnlineRamsey₂ k s t` when `1 ≤ k`, `k ≤ s`, and `k ≤ t`. -/
theorem max_choose_le_vertexOnlineRamsey₂ {k s t : ℕ} (hk : 1 ≤ k) (hs : k ≤ s) (ht : k ≤ t) :
    max (s.choose k) (t.choose k) ≤ vertexOnlineRamsey₂ k s t := by
  rw [vertexOnlineRamsey₂_def]
  have htf : ∀ c' : Fin 2, k ≤ Fin.cases s (fun _ : Fin 1 ↦ t) c' := fun ⟨i, hi⟩ ↦
    match i, hi with
    | 0, _ => hs
    | 1, _ => ht
  exact max_le (choose_le_vertexOnlineRamsey hk htf 0) (choose_le_vertexOnlineRamsey hk htf 1)

private lemma self_le_choose_of_lt {n k : ℕ} (hk : 1 ≤ k) (hkn : k < n) : n ≤ n.choose k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  have hkm : k ≤ m := by omega
  clear hkn
  induction m generalizing k with
  | zero => omega
  | succ m ih =>
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · rcases eq_or_lt_of_le hkm with rfl | hkm'
      · simp
      · obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
        rw [Nat.choose_succ_succ]
        have h1 : 1 ≤ (m + 1).choose j := Nat.choose_pos (by omega)
        have h2 : m + 1 ≤ (m + 1).choose j.succ := ih (by omega) (by omega)
        omega

/-- Linear target lower bound: when `1 ≤ k` and `k < t c'` for every color `c'`,
`t c ≤ vertexOnlineRamsey k t` for every `c : κ`. -/
theorem le_vertexOnlineRamsey_of_lt {k : ℕ} (hk : 1 ≤ k) {κ : Type*} [Finite κ] {t : κ → ℕ}
    (ht : ∀ c', k < t c') (c : κ) : t c ≤ vertexOnlineRamsey k t :=
  (self_le_choose_of_lt hk (ht c)).trans
    (choose_le_vertexOnlineRamsey hk (fun c' ↦ (ht c').le) c)

/-- Two-color linear target lower bound: when `1 ≤ k`, `k < s`, and `k < t`,
`max s t ≤ vertexOnlineRamsey₂ k s t`. -/
theorem le_vertexOnlineRamsey₂_of_lt {k s t : ℕ} (hk : 1 ≤ k) (hs : k < s) (ht : k < t) :
    max s t ≤ vertexOnlineRamsey₂ k s t :=
  (max_le_max (self_le_choose_of_lt hk hs) (self_le_choose_of_lt hk ht)).trans
    (max_choose_le_vertexOnlineRamsey₂ hk hs.le ht.le)

/-- For 2-uniform graphs (`k = 2`), when `2 ≤ t c'` for every color `c'`, every color `c`
satisfies `t c - 1 ≤ vertexOnlineRamsey 2 t`. -/
theorem sub_one_le_vertexOnlineRamsey_two {κ : Type*} [Finite κ] {t : κ → ℕ}
    (ht : ∀ c', 2 ≤ t c') (c : κ) : t c - 1 ≤ vertexOnlineRamsey 2 t := by
  have hchoose := choose_le_vertexOnlineRamsey (by omega : 1 ≤ 2) ht c
  rcases eq_or_lt_of_le (ht c) with heq | hlt
  · rw [← heq] at hchoose ⊢; simpa using hchoose
  · exact (Nat.sub_le (t c) 1).trans ((self_le_choose_of_lt (by omega) hlt).trans hchoose)

/-- Diagonal base evaluation: for every `1 ≤ k`, `vertexOnlineRamsey₂ k k k = 1`. -/
theorem vertexOnlineRamsey₂_self {k : ℕ} (hk : 1 ≤ k) : vertexOnlineRamsey₂ k k k = 1 := by
  apply le_antisymm
  · calc vertexOnlineRamsey₂ k k k
        ≤ (hypergraphRamsey₂ k k k).choose k :=
          vertexOnlineRamsey₂_le_choose_hypergraphRamsey₂ hk k k
      _ = 1 := by rw [hypergraphRamsey₂_self_left, Nat.choose_self]
  · simpa using max_choose_le_vertexOnlineRamsey₂ hk le_rfl le_rfl

end BinomialBounds

/-! ### 2. Conlon–Fox–Sudakov 2-Uniform Prefix-Tree Upper Bound -/

section ConlonFoxSudakov

private def cfsWordOf (past : List (List (Finset ℕ × Fin 2))) (i : ℕ) : List (Fin 2) :=
  if i = 0 then [] else (past[i]?.getD []).map Prod.snd

private lemma cfsWordOf_append_lt {past : List (List (Finset ℕ × Fin 2))}
    {cur : List (Finset ℕ × Fin 2)} {i : ℕ} (hi : i < past.length) :
    cfsWordOf (past ++ [cur]) i = cfsWordOf past i := by
  simp only [cfsWordOf, List.getElem?_append_left hi]

private lemma cfsWordOf_append_self {past : List (List (Finset ℕ × Fin 2))}
    {cur : List (Finset ℕ × Fin 2)} (h0 : past.length = 0 → cur = []) :
    cfsWordOf (past ++ [cur]) past.length = cur.map Prod.snd := by
  by_cases hp : past.length = 0
  · simp [cfsWordOf, hp, h0 hp]
  · simp [cfsWordOf, hp]

private lemma length_eq_count_zero_add_count_one (w : List (Fin 2)) :
    w.length = w.count 0 + w.count 1 := by
  induction w with
  | nil => rfl
  | cons c tl ih =>
    rcases c with ⟨_ | _ | n, hn⟩
    · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      have h01 : (0 : Fin 2) ≠ 1 := by decide
      rw [h0, List.length_cons, List.count_cons_self, List.count_cons_of_ne h01, ih]
      omega
    · have h1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      rw [h1, List.length_cons, List.count_cons_self, List.count_cons_of_ne h10, ih]
      omega
    · omega

private def consColorEmb (c : Fin 2) : List (Fin 2) ↪ List (Fin 2) :=
  ⟨fun w ↦ c :: w, fun _ _ h ↦ (List.cons.inj h).2⟩

private def cfsInternalFinset : ℕ → ℕ → Finset (List (Fin 2))
  | 0, _ => ∅
  | _ + 1, 0 => ∅
  | a + 1, b + 1 =>
    insert []
      ((cfsInternalFinset a (b + 1)).map (consColorEmb 0) ∪
        (cfsInternalFinset (a + 1) b).map (consColorEmb 1))

private lemma mem_cfsInternalFinset {a b : ℕ} {w : List (Fin 2)} :
    w ∈ cfsInternalFinset a b ↔ w.count 0 < a ∧ w.count 1 < b := by
  induction a generalizing b w with
  | zero => simp [cfsInternalFinset]
  | succ a iha =>
    induction b generalizing w with
    | zero => simp [cfsInternalFinset]
    | succ b ihb =>
      rw [cfsInternalFinset]
      cases w with
      | nil => simp [consColorEmb]
      | cons c tl =>
        rcases c with ⟨_ | _ | n, hn⟩
        · have h0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
          have h01 : (0 : Fin 2) ≠ 1 := by decide
          rw [h0]
          simp only [mem_insert, mem_union, mem_map, consColorEmb, iha,
            List.count_cons_self, List.count_cons_of_ne h01, Nat.add_lt_add_iff_right]
          constructor
          · rintro (h | ⟨_, hw', h⟩ | ⟨_, _, h⟩)
            · cases h
            · cases h; exact hw'
            · cases h
          · exact fun h ↦ Or.inr (Or.inl ⟨tl, h, rfl⟩)
        · have h1 : (⟨1, hn⟩ : Fin 2) = 1 := rfl
          have h10 : (1 : Fin 2) ≠ 0 := by decide
          rw [h1]
          simp only [mem_insert, mem_union, mem_map, consColorEmb, ihb,
            List.count_cons_self, List.count_cons_of_ne h10, Nat.add_lt_add_iff_right]
          constructor
          · rintro (h | ⟨_, _, h⟩ | ⟨_, hw', h⟩)
            · cases h
            · cases h
            · cases h; exact hw'
          · exact fun h ↦ Or.inr (Or.inr ⟨tl, h, rfl⟩)
        · omega

private lemma card_cfsInternalFinset (a b : ℕ) :
    (cfsInternalFinset a b).card = (a + b).choose a - 1 := by
  induction a generalizing b with
  | zero => simp [cfsInternalFinset]
  | succ a iha =>
    induction b with
    | zero => simp [cfsInternalFinset]
    | succ b ihb =>
      rw [cfsInternalFinset]
      have hdisj : Disjoint
          ((cfsInternalFinset a (b + 1)).map (consColorEmb 0))
          ((cfsInternalFinset (a + 1) b).map (consColorEmb 1)) := by
        rw [disjoint_left]
        rintro _ hx hy
        rcases mem_map.mp hx with ⟨_, _, rfl⟩
        rcases mem_map.mp hy with ⟨_, _, h⟩
        cases h
      have hnil : ([] : List (Fin 2)) ∉
          (cfsInternalFinset a (b + 1)).map (consColorEmb 0) ∪
            (cfsInternalFinset (a + 1) b).map (consColorEmb 1) := by
        simp [consColorEmb]
      rw [card_insert_of_notMem hnil, card_union_of_disjoint hdisj, card_map, card_map,
        iha (b + 1), ihb]
      have hpos1 : 1 ≤ (a + (b + 1)).choose a := Nat.choose_pos (by omega)
      have hpos2 : 1 ≤ (a + 1 + b).choose (a + 1) := Nat.choose_pos (by omega)
      have hchoose : (a + 1 + (b + 1)).choose (a + 1) =
          (a + (b + 1)).choose a + (a + 1 + b).choose (a + 1) := by
        have heq : a + 1 + (b + 1) = (a + b + 1) + 1 := by omega
        have heq1 : a + (b + 1) = a + b + 1 := by omega
        have heq2 : a + 1 + b = a + b + 1 := by omega
        rw [heq, heq1, heq2, Nat.choose_succ_succ]
      omega

private lemma isPrefix_append_singleton {α : Type*} {l₁ l₂ : List α} {a : α}
    (h : l₁ <+: l₂ ++ [a]) : l₁ = l₂ ++ [a] ∨ l₁ <+: l₂ := by
  rcases h with ⟨t, ht⟩
  induction t using List.reverseRecOn with
  | nil =>
    rw [List.append_nil] at ht
    exact Or.inl ht
  | append_singleton t' b _ =>
    rw [← List.append_assoc] at ht
    exact Or.inr ⟨t', by simpa using congrArg List.dropLast ht⟩

private def cfsRoundAux (s t r : ℕ) (past : List (List (Finset ℕ × Fin 2))) :
    ℕ → List (Fin 2) → (seen : Finset (Finset ℕ)) → VertexOnlineRound r 2 (Fin 2) seen
  | 0, _, _ => .stop
  | fuel + 1, w, seen =>
    if w.count 0 < s - 1 ∧ w.count 1 < t - 1 then
      match (List.range r).find? (fun i ↦ decide (cfsWordOf past i = w ∧ {i} ∉ seen)) with
      | none => .stop
      | some i =>
        if hi : i < r ∧ {i} ∉ seen then
          .ask {i}
            (singleton_subset_iff.mpr (mem_range.mpr hi.1))
            (card_singleton i)
            hi.2
            (fun c ↦ cfsRoundAux s t r past fuel (w ++ [c]) (insert {i} seen))
        else .stop
    else .stop

/-- The Conlon–Fox–Sudakov binary-word prefix-tree Builder strategy in the 2-uniform two-color
vertex online Ramsey game for clique targets `(s, t)`. In round `r ≥ 1`, Builder walks down the
prefix tree of `(Fin 2)`-words `w` with `w.count 0 < s - 1` and `w.count 1 < t - 1`, repeatedly
querying `{i, r}` for the earliest unqueried vertex `i < r` whose prior round word equals `w` and
appending Painter's color to `w`. -/
def cfsGraphStrategy (s t : ℕ) : VertexOnlineStrategy 2 (Fin 2) := fun past ↦
  cfsRoundAux s t past.length past (s + t - 3) [] ∅

/-- `cfsGraphStrategy s t` stops immediately in round `0` (`past = []`). -/
@[simp]
theorem cfsGraphStrategy_nil (s t : ℕ) : cfsGraphStrategy s t [] = .stop := by
  unfold cfsGraphStrategy
  cases s + t - 3 <;> simp [cfsRoundAux]

/-- For `2 ≤ s` and `2 ≤ t`, `Finset.cfsGraphStrategy s t` is a legal 2-uniform Builder
strategy. -/
theorem isLegalVertexOnlineStrategy_cfsGraphStrategy {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) :
    IsLegalVertexOnlineStrategy 2 (cfsGraphStrategy s t) := by
  rw [isLegalVertexOnlineStrategy_iff]
  intro past hp
  unfold cfsGraphStrategy
  obtain ⟨fuel, hfuel⟩ : ∃ fuel, s + t - 3 = fuel + 1 := ⟨s + t - 4, by omega⟩
  rw [hfuel]
  simp only [cfsRoundAux]
  have hcond : ([] : List (Fin 2)).count 0 < s - 1 ∧ ([] : List (Fin 2)).count 1 < t - 1 := by
    simp; omega
  rw [ite_eq_left_iff.mpr (fun h ↦ absurd hcond h)]
  have h0_mem : 0 ∈ List.range past.length := List.mem_range.mpr (by omega)
  have h0_pred :
      decide (cfsWordOf past 0 = [] ∧ ({0} : Finset ℕ) ∉ (∅ : Finset (Finset ℕ))) = true := by
    simp [cfsWordOf]
  cases hfind : (List.range past.length).find?
      (fun i ↦ decide (cfsWordOf past i = [] ∧ {i} ∉ (∅ : Finset (Finset ℕ)))) with
  | none =>
    have hnone := List.find?_eq_none.mp hfind 0 h0_mem
    rw [h0_pred] at hnone
    simp at hnone
  | some i =>
    have hi_lt : i < past.length := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
    have hi_not : ({i} : Finset ℕ) ∉ (∅ : Finset (Finset ℕ)) := notMem_empty _
    simp [hi_lt, hi_not]

private lemma playVertexOnlineRound_cfsRoundAux_length_le (s t r : ℕ)
    (past : List (List (Finset ℕ × Fin 2))) (target : Fin 2 → ℕ) (P : OnlinePainter (Fin 2)) :
    ∀ (fuel : ℕ) (w : List (Fin 2)) (seen : Finset (Finset ℕ))
      (edges cur : List (Finset ℕ × Fin 2)),
      (playVertexOnlineRound 2 target P r
        (cfsRoundAux s t r past fuel w seen) edges cur).1.length ≤ edges.length + fuel
  | 0, _, _, edges, cur => by simp [cfsRoundAux]
  | fuel + 1, w, seen, edges, cur => by
    simp only [cfsRoundAux]
    split_ifs with hcond
    · cases hfind :
        (List.range r).find? (fun i ↦ decide (cfsWordOf past i = w ∧ {i} ∉ seen)) with
      | none => simp
      | some i =>
        dsimp only
        split_ifs with hi
        · rw [playVertexOnlineRound_ask]; dsimp only
          split_ifs
          · simp
          · have hih := playVertexOnlineRound_cfsRoundAux_length_le s t r past target P fuel
              (w ++ [P edges (insert r {i})]) (insert {i} seen)
              (edges ++ [(insert r {i}, P edges (insert r {i}))])
              (cur ++ [({i}, P edges (insert r {i}))])
            simp only [List.length_append, List.length_singleton] at hih
            omega
        · simp
    · simp

private structure CFSStateInv (s t : ℕ) (past : List (List (Finset ℕ × Fin 2)))
    (edges : List (Finset ℕ × Fin 2)) : Prop where
  internal : ∀ i < past.length, (cfsWordOf past i).count 0 < s - 1 ∧
    (cfsWordOf past i).count 1 < t - 1
  inj : ∀ i < past.length, ∀ j < past.length, cfsWordOf past i = cfsWordOf past j → i = j
  pref : ∀ i < past.length, ∀ w', w' <+: cfsWordOf past i → ∃ u ≤ i, cfsWordOf past u = w'
  anc : ∀ u < past.length, ∀ v < past.length, ∀ c : Fin 2,
    cfsWordOf past u ++ [c] <+: cfsWordOf past v → ({u, v}, c) ∈ edges
  edges_le : edges.length ≤ (past.length - 1) * (s + t - 4)

private lemma cfsStateInv_card_le {s t : ℕ} {past : List (List (Finset ℕ × Fin 2))}
    {edges : List (Finset ℕ × Fin 2)} (hinv : CFSStateInv s t past edges) :
    past.length ≤ (s + t - 2).choose (s - 1) - 1 := by
  rcases lt_or_ge s 2 with hs2 | hs2
  · cases h0 : past.length with
    | zero => simp
    | succ n => have hi := hinv.internal 0 (by omega); omega
  rcases lt_or_ge t 2 with ht2 | ht2
  · cases h0 : past.length with
    | zero => simp
    | succ n => have hi := hinv.internal 0 (by omega); omega
  have hinj : Set.InjOn (cfsWordOf past) ↑(range past.length) := fun i hi j hj hij ↦
    hinv.inj i (mem_range.mp hi) j (mem_range.mp hj) hij
  have hmaps :
      (range past.length).image (cfsWordOf past) ⊆ cfsInternalFinset (s - 1) (t - 1) := by
    intro w hw
    rcases mem_image.mp hw with ⟨i, hi, rfl⟩
    exact mem_cfsInternalFinset.mpr (hinv.internal i (mem_range.mp hi))
  have hcard := (card_image_of_injOn hinj).symm.trans_le (card_le_card hmaps)
  rw [card_range, card_cfsInternalFinset, show s - 1 + (t - 1) = s + t - 2 by omega] at hcard
  exact hcard

private lemma cfsRoundAux_step_A {s t : ℕ} {past : List (List (Finset ℕ × Fin 2))}
    {edges₀ edges : List (Finset ℕ × Fin 2)} (hinv : CFSStateInv s t past edges₀)
    (hpref₀ : edges₀ <+: edges) {w : List (Fin 2)} {A : Fin 2 → Finset ℕ}
    (hA : ∀ c : Fin 2, (A c).card = w.count c ∧
      (∀ u, u ∈ A c ↔ u < past.length ∧ cfsWordOf past u ++ [c] <+: w) ∧
      (∀ e : Finset ℕ, e.card = 2 → e ⊆ insert past.length (A c) → (e, c) ∈ edges))
    {i : ℕ} (hi_lt : i < past.length) (hi_word : cfsWordOf past i = w) (c₀ : Fin 2) :
    let r := past.length
    let edges' := edges ++ [(insert r {i}, c₀)]
    let A' : Fin 2 → Finset ℕ := fun c ↦ if c = c₀ then insert i (A c) else A c
    ∀ c : Fin 2, (A' c).card = (w ++ [c₀]).count c ∧
      (∀ u, u ∈ A' c ↔ u < r ∧ cfsWordOf past u ++ [c] <+: w ++ [c₀]) ∧
      (∀ e : Finset ℕ, e.card = 2 → e ⊆ insert r (A' c) → (e, c) ∈ edges') := by
  intro r edges' A' c
  have hi_not_A : i ∉ A c₀ := fun hiA ↦ by
    have hpr := (((hA c₀).2.1 i).mp hiA).2.length_le
    rw [List.length_append, List.length_singleton, hi_word] at hpr; omega
  by_cases hc : c = c₀
  · rw [hc]
    refine ⟨?_, ?_, ?_⟩
    · simp only [A', ↓reduceIte, card_insert_of_notMem hi_not_A, (hA c₀).1,
        List.count_append, List.count_singleton_self]
    · intro u
      simp only [A', ↓reduceIte, mem_insert]
      constructor
      · rintro (rfl | huA)
        · exact ⟨hi_lt, by rw [hi_word]⟩
        · rcases ((hA c₀).2.1 u).mp huA with ⟨hu, hp⟩
          exact ⟨hu, hp.trans (List.prefix_append _ _)⟩
      · rintro ⟨hu, hp⟩
        rcases isPrefix_append_singleton hp with heq | hp'
        · have hwu : cfsWordOf past u = w := by simpa using congrArg List.dropLast heq
          exact Or.inl (hinv.inj u hu i hi_lt (hwu.trans hi_word.symm))
        · exact Or.inr (((hA c₀).2.1 u).mpr ⟨hu, hp'⟩)
    · intro e he2 he_sub
      simp only [A', ↓reduceIte] at he_sub
      by_cases hie : i ∈ e
      · rcases card_eq_two.mp he2 with ⟨x, y, hxy, rfl⟩
        have hor : i = x ∨ i = y := by simpa using hie
        suffices hpair : ∀ z, z ≠ i → z ∈ insert r (insert i (A c₀)) →
            ({i, z}, c₀) ∈ edges' by
          rcases hor with rfl | rfl
          · exact hpair y hxy.symm (he_sub (by simp))
          · rw [pair_comm]; exact hpair x hxy (he_sub (by simp))
        intro z hzi hz_mem
        rcases mem_insert.mp hz_mem with rfl | hz_mem'
        · rw [pair_comm]; exact List.mem_append_right _ (List.mem_singleton_self _)
        · rcases mem_insert.mp hz_mem' with rfl | hzA
          · exact absurd rfl hzi
          · rcases ((hA c₀).2.1 z).mp hzA with ⟨hz_lt, hz_pr⟩
            rw [← hi_word] at hz_pr
            rw [pair_comm]
            exact List.mem_append_left _ (hpref₀.subset (hinv.anc z hz_lt i hi_lt c₀ hz_pr))
      · refine List.mem_append_left _ ((hA c₀).2.2 e he2 fun x hx ↦ ?_)
        rcases mem_insert.mp (he_sub hx) with rfl | hx'
        · exact mem_insert_self r (A c₀)
        · rcases mem_insert.mp hx' with rfl | hxA
          · exact absurd hx hie
          · exact mem_insert_of_mem hxA
  · refine ⟨?_, ?_, ?_⟩
    · simp only [A', hc, ↓reduceIte, (hA c).1, List.count_append,
        List.count_cons_of_ne (Ne.symm hc), List.count_nil, Nat.add_zero]
    · intro u
      simp only [A', hc, ↓reduceIte]
      constructor
      · intro huA
        rcases ((hA c).2.1 u).mp huA with ⟨hu, hp⟩
        exact ⟨hu, hp.trans (List.prefix_append _ _)⟩
      · rintro ⟨hu, hp⟩
        rcases isPrefix_append_singleton hp with heq | hp'
        · have hlast : some c = some c₀ := by simpa using congrArg List.getLast? heq
          exact absurd (Option.some.inj hlast) hc
        · exact ((hA c).2.1 u).mpr ⟨hu, hp'⟩
    · intro e he2 he_sub
      simp only [A', hc, ↓reduceIte] at he_sub
      exact List.mem_append_left _ ((hA c).2.2 e he2 he_sub)

private lemma cfsRoundAux_not_won {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    {past : List (List (Finset ℕ × Fin 2))} {edges₀ : List (Finset ℕ × Fin 2)}
    (hinv : CFSStateInv s t past edges₀) (P : OnlinePainter (Fin 2)) :
    let target : Fin 2 → ℕ := Fin.cases s (fun _ : Fin 1 ↦ t)
    let r := past.length
    ∀ (fuel : ℕ) (w : List (Fin 2)) (seen : Finset (Finset ℕ))
      (edges cur : List (Finset ℕ × Fin 2)) (A : Fin 2 → Finset ℕ),
      w.length + fuel = s + t - 3 →
      (w.count 0 < s - 1 ∧ w.count 1 < t - 1) →
      cur.map Prod.snd = w →
      edges.length = edges₀.length + w.length →
      edges₀ <+: edges →
      (∀ b ∈ seen, ∃ u < r, b = {u} ∧ (cfsWordOf past u).length < w.length) →
      (∀ w', w' <+: w → w' ≠ w → ∃ u < r, cfsWordOf past u = w') →
      (∀ c : Fin 2, (A c).card = w.count c ∧
        (∀ u, u ∈ A c ↔ u < r ∧ cfsWordOf past u ++ [c] <+: w) ∧
        (∀ e : Finset ℕ, e.card = 2 → e ⊆ insert r (A c) → (e, c) ∈ edges)) →
      (playVertexOnlineRound 2 target P r (cfsRoundAux s t r past fuel w seen) edges cur).2.2 =
        false →
      let res := playVertexOnlineRound 2 target P r (cfsRoundAux s t r past fuel w seen) edges cur
      ∃ w_final : List (Fin 2),
        (w_final.count 0 < s - 1 ∧ w_final.count 1 < t - 1) ∧
        res.2.1.map Prod.snd = w_final ∧
        res.1.length = edges₀.length + w_final.length ∧
        (∀ u < r, cfsWordOf past u ≠ w_final) ∧
        (∀ w', w' <+: w_final → w' ≠ w_final → ∃ u < r, cfsWordOf past u = w') ∧
        (∀ u < r, ∀ c : Fin 2, cfsWordOf past u ++ [c] <+: w_final → ({u, r}, c) ∈ res.1) := by
  intro target r fuel
  induction fuel with
  | zero =>
    intro w _ _ _ _ _ hfuel hw
    have hlen := length_eq_count_zero_add_count_one w
    omega
  | succ fuel ih =>
    intro w seen edges cur A hfuel hw hcur hedges hpref₀ hseen hwpref hA hnwon
    simp only [cfsRoundAux, hw, and_self, ↓reduceIte] at hnwon ⊢
    cases hfind : (List.range r).find? (fun i ↦ decide (cfsWordOf past i = w ∧ {i} ∉ seen)) with
    | none =>
      simp only [hfind, playVertexOnlineRound_stop] at hnwon ⊢
      refine ⟨w, hw, hcur, hedges, ?_, hwpref, ?_⟩
      · intro u hu hwu
        have hnot_seen : ({u} : Finset ℕ) ∉ seen := fun hmem ↦ by
          rcases hseen {u} hmem with ⟨u', _, heq, hlt⟩
          have huu' : u = u' := singleton_inj.mp heq
          subst huu'; rw [hwu] at hlt; exact Nat.lt_irrefl _ hlt
        have hdec : decide (cfsWordOf past u = w ∧ ({u} : Finset ℕ) ∉ seen) = true :=
          decide_eq_true ⟨hwu, hnot_seen⟩
        have hnone := List.find?_eq_none.mp hfind u (List.mem_range.mpr hu)
        rw [hdec] at hnone; simp at hnone
      · intro u hu c hupref
        have huA : u ∈ A c := ((hA c).2.1 u).mpr ⟨hu, hupref⟩
        have hsub2 : ({u, r} : Finset ℕ) ⊆ insert r (A c) := fun x hx ↦ by
          rcases mem_insert.mp hx with rfl | hxr
          · exact mem_insert_of_mem huA
          · rw [mem_singleton.mp hxr]; exact mem_insert_self r (A c)
        exact (hA c).2.2 {u, r} (card_pair (Nat.ne_of_lt hu)) hsub2
    | some i =>
      have hi_lt : i < r := List.mem_range.mp (List.mem_of_find?_eq_some hfind)
      have hi_pred : cfsWordOf past i = w ∧ ({i} : Finset ℕ) ∉ seen :=
        of_decide_eq_true (List.find?_some hfind (a := i))
      have hi_cond : i < r ∧ ({i} : Finset ℕ) ∉ seen := ⟨hi_lt, hi_pred.2⟩
      simp only [hfind] at hnwon ⊢
      split_ifs at hnwon ⊢
      rw [playVertexOnlineRound_ask] at hnwon ⊢
      dsimp only at hnwon ⊢
      split_ifs at hnwon ⊢ with hmono
      set c₀ := P edges (insert r {i})
      set edges' := edges ++ [(insert r {i}, c₀)]
      set cur' := cur ++ [({i}, c₀)]
      let A' : Fin 2 → Finset ℕ := fun c ↦ if c = c₀ then insert i (A c) else A c
      have hA' := cfsRoundAux_step_A hinv hpref₀ hA hi_lt hi_pred.1 c₀
      have hw' : (w ++ [c₀]).count 0 < s - 1 ∧ (w ++ [c₀]).count 1 < t - 1 := by
        have hnot_eq : ∀ c : Fin 2, (w ++ [c₀]).count c ≠ target c - 1 := by
          intro c hceq
          have ht_ge : 2 ≤ target c := by
            rcases c with ⟨_ | _ | n, hn⟩ <;> [exact hs; exact ht; omega]
          have hr_not_A' : r ∉ A' c := fun hrA ↦ Nat.lt_irrefl r (((hA' c).2.1 r).mp hrA).1
          have hS_sub : insert r (A' c) ⊆ range (r + 1) := fun x hx ↦ by
            rcases mem_insert.mp hx with rfl | hxA
            · exact mem_range.mpr (Nat.lt_succ_self r)
            · exact mem_range.mpr (Nat.lt_succ_of_lt (((hA' c).2.1 x).mp hxA).1)
          have hS_card : (insert r (A' c)).card = target c := by
            rw [card_insert_of_notMem hr_not_A', (hA' c).1, hceq]; omega
          exact hmono (hasMonoClique_iff.mpr ⟨c, insert r (A' c), hS_sub, hS_card, (hA' c).2.2⟩)
        have h0_le : (w ++ [c₀]).count 0 ≤ w.count 0 + 1 := by
          rw [List.count_append]
          have := @List.count_le_length _ _ (0 : Fin 2) [c₀]; simpa using this
        have h1_le : (w ++ [c₀]).count 1 ≤ w.count 1 + 1 := by
          rw [List.count_append]
          have := @List.count_le_length _ _ (1 : Fin 2) [c₀]; simpa using this
        have h0_ne : (w ++ [c₀]).count 0 ≠ s - 1 := hnot_eq 0
        have h1_ne : (w ++ [c₀]).count 1 ≠ t - 1 := hnot_eq 1
        omega
      refine ih (w ++ [c₀]) (insert {i} seen) edges' cur' A'
        (by rw [List.length_append, List.length_singleton]; omega) hw'
        (by simp [cur', hcur])
        (by simp [edges', hedges]; omega)
        (hpref₀.trans (List.prefix_append _ _))
        ?_ ?_ hA' hnwon
      · intro b hb
        rcases mem_insert.mp hb with rfl | hbs
        · exact ⟨i, hi_lt, rfl,
            by rw [hi_pred.1, List.length_append, List.length_singleton]; omega⟩
        · rcases hseen b hbs with ⟨u, hu, rfl, hlen⟩
          exact ⟨u, hu, rfl, by rw [List.length_append, List.length_singleton]; omega⟩
      · intro w' hw'p hw'ne
        rcases isPrefix_append_singleton hw'p with rfl | hw'w
        · exact absurd rfl hw'ne
        · by_cases heq : w' = w
          · exact ⟨i, hi_lt, hi_pred.1.trans heq.symm⟩
          · exact hwpref w' hw'w heq

private lemma playVertexOnlineAux_cfs_step {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    {past : List (List (Finset ℕ × Fin 2))} {edges : List (Finset ℕ × Fin 2)}
    (hinv : CFSStateInv s t past edges) (P : OnlinePainter (Fin 2))
    (hnwon : (playVertexOnlineRound 2 (Fin.cases s (fun _ : Fin 1 ↦ t)) P past.length
      (cfsGraphStrategy s t past) edges []).2.2 = false) :
    let res := playVertexOnlineRound 2 (Fin.cases s (fun _ : Fin 1 ↦ t)) P past.length
      (cfsGraphStrategy s t past) edges []
    CFSStateInv s t (past ++ [res.2.1]) res.1 := by
  intro res
  have hw0 : ([] : List (Fin 2)).count 0 < s - 1 ∧ ([] : List (Fin 2)).count 1 < t - 1 := by
    simp; omega
  obtain ⟨w_f, hwf_int, hwf_cur, hwf_len, hwf_fresh, hwf_pref, hwf_anc⟩ :=
    cfsRoundAux_not_won hs ht hinv P (s + t - 3) [] ∅ edges [] (fun _ ↦ ∅)
      (by simp) hw0 (by simp) (by simp) List.prefix_rfl
      (fun _ hb ↦ by simp at hb)
      (fun w' hp hne ↦ absurd (List.prefix_nil.mp hp) hne)
      (fun c ↦ ⟨by simp, fun u ↦ by simp, fun e he2 he_sub ↦ by
        have hcard := card_le_card he_sub; simp at hcard; omega⟩)
      hnwon
  have hwf_cur' : res.2.1.map Prod.snd = w_f := hwf_cur
  have hwf_len' : res.1.length = edges.length + w_f.length := hwf_len
  have h0_cur : past.length = 0 → res.2.1 = [] := by
    intro hp0
    have hmap : res.2.1.map Prod.snd = [] := by
      have hrw : cfsGraphStrategy s t past = .stop := by
        cases past with
        | nil => exact cfsGraphStrategy_nil s t
        | cons _ _ => simp at hp0
      have hres_eq : res = (edges, [], false) := by
        dsimp only [res]; rw [hrw, playVertexOnlineRound_stop]
      simp [hres_eq]
    exact List.map_eq_nil_iff.mp hmap
  have hword_lt : ∀ i < past.length, cfsWordOf (past ++ [res.2.1]) i = cfsWordOf past i :=
    fun i hi ↦ cfsWordOf_append_lt hi
  have hword_self : cfsWordOf (past ++ [res.2.1]) past.length = w_f :=
    (cfsWordOf_append_self h0_cur).trans hwf_cur'
  have hlen_past' : (past ++ [res.2.1]).length = past.length + 1 := by simp
  have hpref_edges : edges <+: res.1 :=
    (playVertexOnlineRound_prefix 2 past.length _ P _ edges []).1
  refine ⟨fun i hi ↦ ?_, fun i hi j hj hij ↦ ?_, fun i hi w' hw' ↦ ?_,
    fun u hu v hv c huv ↦ ?_, ?_⟩
  · rw [hlen_past'] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · rw [hword_lt i hlt]; exact hinv.internal i hlt
    · rw [hword_self]; exact hwf_int
  · rw [hlen_past'] at hi hj
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hj_lt | rfl
    · rw [hword_lt i hi_lt, hword_lt j hj_lt] at hij; exact hinv.inj i hi_lt j hj_lt hij
    · rw [hword_lt i hi_lt, hword_self] at hij; exact absurd hij (hwf_fresh i hi_lt)
    · rw [hword_self, hword_lt j hj_lt] at hij; exact absurd hij.symm (hwf_fresh j hj_lt)
    · rfl
  · rw [hlen_past'] at hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi_lt | rfl
    · rw [hword_lt i hi_lt] at hw'
      rcases hinv.pref i hi_lt w' hw' with ⟨u, hui, hwu⟩
      exact ⟨u, hui, by rw [hword_lt u (Nat.lt_of_le_of_lt hui hi_lt)]; exact hwu⟩
    · rw [hword_self] at hw'
      by_cases heq : w' = w_f
      · exact ⟨past.length, le_rfl, hword_self.trans heq.symm⟩
      · rcases hwf_pref w' hw' heq with ⟨u, hu_lt, hwu⟩
        exact ⟨u, hu_lt.le, (hword_lt u hu_lt).trans hwu⟩
  · rw [hlen_past'] at hu hv
    rcases Nat.lt_succ_iff_lt_or_eq.mp hu with hu_lt | rfl <;>
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv_lt | rfl
    · rw [hword_lt u hu_lt, hword_lt v hv_lt] at huv
      exact hpref_edges.subset (hinv.anc u hu_lt v hv_lt c huv)
    · rw [hword_lt u hu_lt, hword_self] at huv; exact hwf_anc u hu_lt c huv
    · rw [hword_self, hword_lt v hv_lt] at huv
      rcases hinv.pref v hv_lt w_f ((List.prefix_append w_f [c]).trans huv) with ⟨u', hu'v, hwu'⟩
      exact absurd hwu' (hwf_fresh u' (Nat.lt_of_le_of_lt hu'v hv_lt))
    · rw [hword_self] at huv
      have hlen_pr := huv.length_le
      rw [List.length_append, List.length_singleton] at hlen_pr; omega
  · rw [hlen_past', Nat.add_sub_cancel]
    by_cases hp0 : past.length = 0
    · have hwf_nil : w_f = [] := by rw [← hwf_cur', h0_cur hp0]; rfl
      have hedges0 := hinv.edges_le
      rw [hp0] at hedges0 ⊢; rw [hwf_len', hwf_nil]; omega
    · have hwf_le : w_f.length ≤ s + t - 4 := by
        have := length_eq_count_zero_add_count_one w_f
        have := hwf_int.1; have := hwf_int.2; omega
      have hedges_prev := hinv.edges_le
      have hmul : past.length * (s + t - 4) =
          (past.length - 1) * (s + t - 4) + (s + t - 4) := by
        conv_lhs => rw [show past.length = (past.length - 1) + 1 by omega]
        rw [Nat.succ_mul]
      omega

private lemma playVertexOnlineAux_cfs_bounds {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t)
    (hst : 5 ≤ s + t) (P : OnlinePainter (Fin 2)) :
    let target : Fin 2 → ℕ := Fin.cases s (fun _ : Fin 1 ↦ t)
    let C := (s + t - 2).choose (s - 1)
    ∀ (rem : ℕ) (past : List (List (Finset ℕ × Fin 2))) (edges : List (Finset ℕ × Fin 2)),
      CFSStateInv s t past edges →
      past.length + rem = C →
      let out := playVertexOnlineAux 2 target (cfsGraphStrategy s t) P rem past edges
      out.won = true ∧ out.verts ≤ C ∧ out.edges.length ≤ (s + t - 4) * C := by
  intro target C rem
  have hC_ge : 3 ≤ C := by
    have hlt : s - 1 < s + t - 2 := by omega
    have hle := self_le_choose_of_lt (by omega : 1 ≤ s - 1) hlt
    dsimp only [C]
    omega
  induction rem with
  | zero =>
    intro past edges hinv hsum
    have hcard := cfsStateInv_card_le hinv
    omega
  | succ rem ih =>
    intro past edges hinv hsum
    rw [playVertexOnlineAux_succ]
    dsimp only
    have hcard := cfsStateInv_card_le hinv
    have hp1 : past.length + 1 ≤ C := by omega
    split_ifs with hstart hres
    · refine ⟨rfl, hp1, ?_⟩
      have h1 : edges.length ≤ (C - 2) * (s + t - 4) :=
        hinv.edges_le.trans (Nat.mul_le_mul_right _ (by omega))
      have h2 : (C - 2) * (s + t - 4) ≤ C * (s + t - 4) :=
        Nat.mul_le_mul_right _ (by omega)
      rw [Nat.mul_comm]
      exact h1.trans h2
    · refine ⟨rfl, hp1, ?_⟩
      have hp_pos : 1 ≤ past.length := by
        by_contra hp0
        have hp_nil : past = [] := List.eq_nil_iff_length_eq_zero.mpr (by omega)
        subst hp_nil
        simp [cfsGraphStrategy_nil] at hres
      have hrnd_len := playVertexOnlineRound_cfsRoundAux_length_le s t past.length past target P
        (s + t - 3) [] ∅ edges []
      have hedges_prev : edges.length ≤ (C - 2) * (s + t - 4) :=
        hinv.edges_le.trans (Nat.mul_le_mul_right _ (by omega))
      change (playVertexOnlineRound 2 target P past.length
        (cfsRoundAux s t past.length past (s + t - 3) [] ∅) edges []).1.length ≤
          (s + t - 4) * C
      have hD_le : (s + t - 3) ≤ (s + t - 4) + 1 := by omega
      have harith : (C - 2) * (s + t - 4) + (s + t - 3) ≤ (s + t - 4) * C := by
        set D := s + t - 4
        have hD : 1 ≤ D := by omega
        have hmul : D * C = (C - 2) * D + D + D := by
          rw [Nat.mul_comm]
          conv_lhs => rw [show C = (C - 2) + 1 + 1 by omega]
          rw [Nat.succ_mul, Nat.succ_mul]
        omega
      omega
    · have hres_f : (playVertexOnlineRound 2 target P past.length
          (cfsGraphStrategy s t past) edges []).2.2 = false := Bool.eq_false_iff.mpr hres
      have hinv' := playVertexOnlineAux_cfs_step hs ht hinv P hres_f
      exact ih _ _ hinv' (by rw [List.length_append, List.length_singleton]; omega)

/-- Conlon–Fox–Sudakov 2-uniform prefix-tree theorem (explicit strategy form): for `2 ≤ s`,
`2 ≤ t`, and `5 ≤ s + t`, `Finset.cfsGraphStrategy s t` wins the 2-uniform `(s, t)` vertex online
Ramsey game within `(s + t - 2).choose (s - 1)` vertices and
`(s + t - 4) * (s + t - 2).choose (s - 1)` edges. -/
theorem builderWinsWithin_cfsGraphStrategy {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : 5 ≤ s + t) :
    BuilderWinsWithin 2 (Fin.cases s (fun _ : Fin 1 ↦ t)) (cfsGraphStrategy s t)
      ((s + t - 2).choose (s - 1)) ((s + t - 4) * (s + t - 2).choose (s - 1)) := by
  refine ⟨isLegalVertexOnlineStrategy_cfsGraphStrategy hs ht, fun P ↦ ?_⟩
  rw [playVertexOnlineGame_def]
  have hno0 :
      ¬ HasMonoClique 2 (Fin.cases s (fun _ : Fin 1 ↦ t)) 0 ([] : List (Finset ℕ × Fin 2)) := by
    rintro ⟨c, S, hS0, hScard, _⟩
    have hSe : S = ∅ := subset_empty.mp (by simpa using hS0)
    rw [hSe, card_empty] at hScard
    rcases c with ⟨_ | _ | n, hn⟩
    · have hc0 : (⟨0, hn⟩ : Fin 2) = 0 := rfl
      rw [hc0] at hScard; simp only [Fin.cases_zero] at hScard; omega
    · have hc1 : (⟨1, hn⟩ : Fin 2) = Fin.succ 0 := rfl
      rw [hc1] at hScard; simp only [Fin.cases_succ] at hScard; omega
    · omega
  split_ifs with h0
  · exact absurd h0 hno0
  have hinit : CFSStateInv s t [] [] :=
    ⟨fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
      fun _ h ↦ by simp at h, by simp⟩
  exact playVertexOnlineAux_cfs_bounds hs ht hst P ((s + t - 2).choose (s - 1)) [] [] hinit
    (by simp)

/-- Existential winning-strategy form of the Conlon–Fox–Sudakov 2-uniform vertex online Ramsey
upper bound for `2 ≤ s`, `2 ≤ t`, and `5 ≤ s + t`. -/
theorem exists_builderWinsWithin_cfs {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : 5 ≤ s + t) :
    ∃ B : VertexOnlineStrategy 2 (Fin 2),
      BuilderWinsWithin 2 (Fin.cases s (fun _ : Fin 1 ↦ t)) B
        ((s + t - 2).choose (s - 1)) ((s + t - 4) * (s + t - 2).choose (s - 1)) :=
  ⟨cfsGraphStrategy s t, builderWinsWithin_cfsGraphStrategy hs ht hst⟩

/-- Conlon–Fox–Sudakov 2-uniform vertex online Ramsey upper bound: for `2 ≤ s`, `2 ≤ t`, and
`5 ≤ s + t`,
`vertexOnlineRamsey₂ 2 s t ≤ (s + t - 4) * (s + t - 2).choose (s - 1)`. -/
theorem vertexOnlineRamsey₂_two_le_cfs {s t : ℕ} (hs : 2 ≤ s) (ht : 2 ≤ t) (hst : 5 ≤ s + t) :
    vertexOnlineRamsey₂ 2 s t ≤ (s + t - 4) * (s + t - 2).choose (s - 1) :=
  vertexOnlineRamsey₂_le_of_builderWinsWithin (builderWinsWithin_cfsGraphStrategy hs ht hst)

/-- Specialization of `Finset.vertexOnlineRamsey₂_two_le_cfs` when `2 < s` and `2 < t`. -/
theorem vertexOnlineRamsey₂_two_le_of_gt {s t : ℕ} (hs : 2 < s) (ht : 2 < t) :
    vertexOnlineRamsey₂ 2 s t ≤ (s + t - 4) * (s + t - 2).choose (s - 1) :=
  vertexOnlineRamsey₂_two_le_cfs (by omega) (by omega) (by omega)

/-- Exact boundary value `vertexOnlineRamsey₂ 2 2 2 = 1`, witnessing that the hypothesis
`5 ≤ s + t` in `Finset.vertexOnlineRamsey₂_two_le_cfs` is sharp since
`(2 + 2 - 4) * (2 + 2 - 2).choose (2 - 1) = 0 < 1`. -/
theorem vertexOnlineRamsey₂_two_two_two : vertexOnlineRamsey₂ 2 2 2 = 1 :=
  vertexOnlineRamsey₂_self (by omega)

end ConlonFoxSudakov

/-! ### 3. Canonical Open Conjecture on Sub-Binomial Vertex Online Growth -/

section SubbinomialConjecture

/-- **Sub-Binomial Vertex Online Ramsey Conjecture**: for every uniformity `k ≥ 2`, the diagonal
two-color `k`-uniform vertex online Ramsey number `vertexOnlineRamsey₂ k t t` is asymptotically
`o((hypergraphRamsey₂ k t t).choose k)` as `t → ∞` (the vertex-online hypergraph counterpart of
the unrestricted graph online Ramsey bound of Conlon, *SIAM J. Discrete Math.* **23** (2009),
1954–1963). -/
def VertexOnlineSubbinomialConjecture : Prop :=
  ∀ k : ℕ, 2 ≤ k →
    Asymptotics.IsLittleO Filter.atTop
      (fun t : ℕ ↦ (vertexOnlineRamsey₂ k t t : ℝ))
      (fun t : ℕ ↦ (((hypergraphRamsey₂ k t t).choose k : ℕ) : ℝ))

/-- Definitional unfolding of `Finset.VertexOnlineSubbinomialConjecture`. -/
lemma vertexOnlineSubbinomialConjecture_def :
    VertexOnlineSubbinomialConjecture =
      (∀ k : ℕ, 2 ≤ k →
        Asymptotics.IsLittleO Filter.atTop
          (fun t : ℕ ↦ (vertexOnlineRamsey₂ k t t : ℝ))
          (fun t : ℕ ↦ (((hypergraphRamsey₂ k t t).choose k : ℕ) : ℝ))) := by rfl

/-- Characterization of `Finset.VertexOnlineSubbinomialConjecture`. -/
@[simp, grind =]
lemma vertexOnlineSubbinomialConjecture_iff :
    VertexOnlineSubbinomialConjecture ↔
      ∀ k : ℕ, 2 ≤ k →
        Asymptotics.IsLittleO Filter.atTop
          (fun t : ℕ ↦ (vertexOnlineRamsey₂ k t t : ℝ))
          (fun t : ℕ ↦ (((hypergraphRamsey₂ k t t).choose k : ℕ) : ℝ)) := Iff.rfl

/-- Conditional specialization of `Finset.VertexOnlineSubbinomialConjecture` to any fixed
uniformity `k ≥ 2`. -/
theorem isLittleO_vertexOnlineRamsey₂_of_vertexOnlineSubbinomialConjecture
    (h : VertexOnlineSubbinomialConjecture) {k : ℕ} (hk : 2 ≤ k) :
    Asymptotics.IsLittleO Filter.atTop
      (fun t : ℕ ↦ (vertexOnlineRamsey₂ k t t : ℝ))
      (fun t : ℕ ↦ (((hypergraphRamsey₂ k t t).choose k : ℕ) : ℝ)) :=
  h k hk

/-- Sharpness of the hypothesis `2 ≤ k` in `Finset.VertexOnlineSubbinomialConjecture`: for
`k = 1`, `vertexOnlineRamsey₂ 1 t t ≥ t` whereas `(hypergraphRamsey₂ 1 t t).choose 1 = 2 * t - 1`,
so `vertexOnlineRamsey₂ 1 t t` is not `o((hypergraphRamsey₂ 1 t t).choose 1)` as `t → ∞`. -/
theorem not_isLittleO_vertexOnlineRamsey₂_one :
    ¬ Asymptotics.IsLittleO Filter.atTop
        (fun t : ℕ ↦ (vertexOnlineRamsey₂ 1 t t : ℝ))
        (fun t : ℕ ↦ (((hypergraphRamsey₂ 1 t t).choose 1 : ℕ) : ℝ)) := by
  intro h
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (h.def (show (0 : ℝ) < 1 / 3 by norm_num))
  let m : ℕ := max N 1
  have hm1 : 1 ≤ m := le_max_right N 1
  have hbound := hN m (le_max_left N 1)
  rw [Real.norm_natCast, Real.norm_natCast] at hbound
  have hlo : (m : ℝ) ≤ (vertexOnlineRamsey₂ 1 m m : ℝ) := by
    exact_mod_cast (by
      simpa using max_choose_le_vertexOnlineRamsey₂ (le_rfl : 1 ≤ 1) hm1 hm1 :
        m ≤ vertexOnlineRamsey₂ 1 m m)
  have hhi : (((hypergraphRamsey₂ 1 m m).choose 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
    exact_mod_cast (show (hypergraphRamsey₂ 1 m m).choose 1 ≤ 2 * m by
      rw [Nat.choose_one_right, hypergraphRamsey₂_one hm1 hm1]; omega)
  have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
  have hcomb : (m : ℝ) ≤ 1 / 3 * (2 * (m : ℝ)) :=
    hlo.trans (hbound.trans (mul_le_mul_of_nonneg_left hhi (by norm_num)))
  linarith

end SubbinomialConjecture

end Finset
