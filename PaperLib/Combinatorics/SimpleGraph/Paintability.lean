module

public import PaperLib.Combinatorics.SimpleGraph.DPColoring

import Mathlib.Combinatorics.SimpleGraph.Maps

/-!
# Variable-Size List Choosability, Paintability, and Online DP-Paintability

Develops variable-size list choosability (Erdős--Rubin--Taylor 1979), online list-coloring
(paintability, Schauz 2009; Zhu 2009), and the embedding into online DP-paintability
(Kim--Kostochka--Li--Zhu 2020) on canonical `SimpleGraph` carriers under standard Lean axioms:

1. **Variable-size list choosability (`SimpleGraph.IsFuncChoosable`)**: monotonicity, subgraph and
   induced-subgraph preservation, pullback along embeddings and copies, equivalence with uniform
   choosability for constant functions, and derivation from DP-colorability.
2. **Online list-coloring (`SimpleGraph.paintNextTokens`, `SimpleGraph.IsPaintable`,
   `SimpleGraph.paintNumber`)**: token updates, inductive round formulation and existential round
   characterization (`SimpleGraph.IsPaintable.step`), structural monotonicity and pullback API,
   flat active-set Lister move lemmas, embeddings `IsDPPaintable.isPaintable` and
   `IsPaintable.isFuncChoosable`, and the unit-maximal DP-cover characterization
   (`SimpleGraph.DPCover.unitMaximal`, `SimpleGraph.isPaintable_iff_unitMaximalDP`).
3. **Finite hierarchy, Lister reachability, and the four-cycle witness**: establishes
   $\mathrm{ch}(G) \le \chi_{\mathrm{P}}(G) \le \chi_{\mathrm{DPP}}(G)$ and $\chi_{\mathrm{P}}(G)
   \le |V(G)|$ on finite graphs, characterizes `¬ G.IsPaintable f` via finite-game reachability of
   a non-choosable induced subgraph (`SimpleGraph.ListerCanForceNonChoosable`), and verifies
   $\chi_{\mathrm{P}}(C_4) = 2$ on `cycleGraph 4`, witnessing $\mathrm{ch}(C_4) =
   \chi_{\mathrm{P}}(C_4) = 2 < 3 = \chi_{\mathrm{DP}}(C_4) = \chi_{\mathrm{DPP}}(C_4)$.

## Main declarations

* `SimpleGraph.IsFuncChoosable`, `SimpleGraph.isFuncChoosable_iff_card_eq`,
  `SimpleGraph.isFuncChoosable_const_iff`, `SimpleGraph.IsDPColorable.isFuncChoosable`.
* `SimpleGraph.paintNextTokens`, `SimpleGraph.IsPaintable`, `SimpleGraph.IsPaintable.step`,
  `SimpleGraph.isPaintable_iff_step`, `SimpleGraph.paintNumber`.
* `SimpleGraph.IsPaintable.isFuncChoosable`, `SimpleGraph.IsDPPaintable.isPaintable`,
  `SimpleGraph.DPCover.unitMaximal`, `SimpleGraph.isPaintable_iff_unitMaximalDP`.
* `SimpleGraph.listChromaticNumber_le_paintNumber`, `SimpleGraph.paintNumber_le_dpPaintNumber`,
  `SimpleGraph.ListerCanForceNonChoosable`,
  `SimpleGraph.not_isPaintable_iff_listerCanForceNonChoosable`,
  `SimpleGraph.isPaintable_two_cycleGraph_four`, `SimpleGraph.paintNumber_cycleGraph_four`.

## References

* Peter Bradshaw, *Separating the online and offline DP-chromatic numbers*, arXiv:2205.07157
  (2022) (source licensed under CC0 1.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Variable-Size List Choosability -/

section FuncChoosable

variable {V W : Type*}

/-- A simple graph `G` is *`f`-choosable* if every list assignment `L : V → Finset ℕ` satisfying
`f v ≤ (L v).card` for all `v` admits a proper `L`-list coloring of `G`. -/
def IsFuncChoosable (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  ∀ L : V → Finset ℕ, (∀ v : V, f v ≤ (L v).card) → G.IsListColorable L

/-- Definitional expansion of `SimpleGraph.IsFuncChoosable`. -/
theorem isFuncChoosable_def (G : SimpleGraph V) (f : V → ℕ) :
    G.IsFuncChoosable f =
      ∀ L : V → Finset ℕ, (∀ v : V, f v ≤ (L v).card) → G.IsListColorable L := by
  rfl

@[simp, grind =]
theorem isFuncChoosable_iff {G : SimpleGraph V} {f : V → ℕ} :
    G.IsFuncChoosable f ↔
      ∀ L : V → Finset ℕ, (∀ v : V, f v ≤ (L v).card) → G.IsListColorable L := Iff.rfl

/-- Variable-size `f`-choosability is equivalent to `L`-list-colorability for all list
assignments of exact sizes `(L v).card = f v`. -/
theorem isFuncChoosable_iff_card_eq {G : SimpleGraph V} {f : V → ℕ} :
    G.IsFuncChoosable f ↔
      ∀ L : V → Finset ℕ, (∀ v : V, (L v).card = f v) → G.IsListColorable L := by
  constructor
  · intro h L hL; exact h L fun v ↦ (hL v).ge
  · intro h L hL
    have hex : ∀ v : V, ∃ S ⊆ L v, S.card = f v := fun v ↦ Finset.exists_subset_card_eq (hL v)
    obtain ⟨c, hcL, hcadj⟩ := h (fun v ↦ (hex v).choose) fun v ↦ (hex v).choose_spec.2
    exact ⟨c, fun v ↦ (hex v).choose_spec.1 (hcL v), hcadj⟩

/-- Constant-function `k`-choosability coincides with `SimpleGraph.IsChoosable k`. -/
theorem isFuncChoosable_const_iff {G : SimpleGraph V} {k : ℕ} :
    G.IsFuncChoosable (fun _ ↦ k) ↔ G.IsChoosable k := Iff.rfl

/-- If `G` is `f`-choosable, then `1 ≤ f v` at every vertex `v : V`. -/
theorem IsFuncChoosable.one_le {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsFuncChoosable f) (v : V) : 1 ≤ f v := by
  obtain ⟨c, hcL, _⟩ := h (fun w ↦ Finset.range (f w)) fun w ↦ by simp
  have hv : c v < f v := Finset.mem_range.mp (hcL v)
  omega

/-- Budget monotonicity of `f`-choosability (`f₁ ≤ f₂`). -/
theorem IsFuncChoosable.mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ}
    (hle : ∀ v : V, f₁ v ≤ f₂ v) (h : G.IsFuncChoosable f₁) : G.IsFuncChoosable f₂ :=
  fun L hL ↦ h L fun v ↦ (hle v).trans (hL v)

/-- Subgraph antimonotonicity of `f`-choosability (`H ≤ G`). -/
theorem IsFuncChoosable.anti_graph {G H : SimpleGraph V} {f : V → ℕ}
    (hle : H ≤ G) (h : G.IsFuncChoosable f) : H.IsFuncChoosable f := by
  intro L hL
  obtain ⟨c, hcL, hcA⟩ := h L hL
  exact ⟨c, hcL, fun _ _ huv ↦ hcA (hle huv)⟩

/-- Restriction of `f`-choosability to any induced subgraph `G.induce S`. -/
theorem IsFuncChoosable.induce {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsFuncChoosable f) (S : Set V) : (G.induce S).IsFuncChoosable (fun v : S ↦ f v.val) := by
  classical
  intro L hL
  let L' : V → Finset ℕ := fun x ↦ if hx : x ∈ S then L ⟨x, hx⟩ else Finset.range (f x)
  obtain ⟨c, hcL, hcA⟩ := h L' fun x ↦ by
    dsimp only [L']; split_ifs with hx
    · exact hL ⟨x, hx⟩
    · simp
  refine ⟨fun v ↦ c v.val, fun v ↦ ?_, fun _ _ huv ↦ hcA huv⟩
  have hmem := hcL v.val
  simpa only [L', v.property, ↓reduceDIte] using hmem

/-- Graph isomorphisms preserve and reflect `f`-choosability along vertex pullback. -/
theorem Iso.isFuncChoosable_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsFuncChoosable (f ∘ e) ↔ H.IsFuncChoosable f := by
  constructor
  · intro hG L hL
    obtain ⟨c, hcL, hcA⟩ := hG (fun v ↦ L (e v)) fun v ↦ hL (e v)
    refine ⟨fun w ↦ c (e.symm w), fun w ↦ ?_, fun u v huv ↦ ?_⟩
    · simpa [e.apply_symm_apply] using hcL (e.symm w)
    · exact hcA (e.symm.map_adj_iff.mpr huv)
  · intro hH L hL
    obtain ⟨c, hcL, hcA⟩ := hH (fun w ↦ L (e.symm w)) fun w ↦ by
      simpa [e.apply_symm_apply] using hL (e.symm w)
    refine ⟨fun v ↦ c (e v), fun v ↦ ?_, fun u v huv ↦ ?_⟩
    · simpa [e.symm_apply_apply] using hcL (e v)
    · exact hcA (e.map_adj_iff.mpr huv)

/-- Induced graph embeddings pull back `f`-choosability. -/
theorem Embedding.isFuncChoosable_comp {H : SimpleGraph W} {G : SimpleGraph V} (e : H ↪g G)
    {f : V → ℕ} (h : G.IsFuncChoosable f) : H.IsFuncChoosable (f ∘ e) :=
  (e.isoInduceRange.isFuncChoosable_comp_iff).mpr (h.induce (Set.range e))

/-- Graph copies pull back `f`-choosability. -/
theorem Copy.isFuncChoosable_comp {H : SimpleGraph W} {G : SimpleGraph V} (e : Copy H G)
    {f : V → ℕ} (h : G.IsFuncChoosable f) : H.IsFuncChoosable (f ∘ e) := by
  classical
  have hind := h.induce (Set.range e)
  let emb : W ↪ Set.range e := ⟨fun w ↦ ⟨e w, w, rfl⟩, fun _ _ heq ↦
    e.injective (congrArg Subtype.val heq)⟩
  have hle : H ≤ (G.induce (Set.range e)).comap emb := fun _ _ huv ↦ e.toHom.map_adj huv
  have hcomap := ((Embedding.comap emb (G.induce (Set.range e))).isFuncChoosable_comp hind)
  exact hcomap.anti_graph hle

/-- Every `f`-DP-colorable graph is `f`-choosable. -/
theorem IsDPColorable.isFuncChoosable {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsDPColorable f) : G.IsFuncChoosable f :=
  fun _ hL ↦ h.isListColorable hL

end FuncChoosable

/-! ### 2. Online List-Coloring (`IsPaintable`) and Paint Number -/

section Paintable

/-- Token update rule for one round of the online list-coloring game on token budget `f` when
Lister reveals color on the vertex subset `U : Set V`: vertices in `U` lose `1` token. -/
noncomputable def paintNextTokens {V : Type*} (U : Set V) (f : V → ℕ) (v : V) : ℕ := by
  classical exact if v ∈ U then f v - 1 else f v

/-- Definitional expansion of `SimpleGraph.paintNextTokens`. -/
theorem paintNextTokens_def {V : Type*} (U : Set V) (f : V → ℕ) (v : V) :
    paintNextTokens U f v = @ite ℕ (v ∈ U) (Classical.propDecidable _) (f v - 1) (f v) := by
  rfl

@[simp, grind =]
theorem paintNextTokens_of_mem {V : Type*} {U : Set V} {f : V → ℕ} {v : V} (hv : v ∈ U) :
    paintNextTokens U f v = f v - 1 := by
  classical exact ite_eq_left hv

@[simp, grind =]
theorem paintNextTokens_of_not_mem {V : Type*} {U : Set V} {f : V → ℕ} {v : V} (hv : v ∉ U) :
    paintNextTokens U f v = f v := by
  classical exact ite_eq_right hv

/-- Applying `paintNextTokens U f` never increases the token budget at any vertex. -/
theorem paintNextTokens_le {V : Type*} (U : Set V) (f : V → ℕ) (v : V) :
    paintNextTokens U f v ≤ f v := by
  by_cases hv : v ∈ U
  · rw [paintNextTokens_of_mem hv]; exact Nat.sub_le _ _
  · rw [paintNextTokens_of_not_mem hv]

/-- Online *`f`-paintability* of a simple graph `G` with token assignment `f : V → ℕ`
(Schauz 2009; Zhu 2009), defined inductively over rounds in which Lister presents a nonempty set
`U : Set V` of vertices receiving a fresh color and Painter chooses an independent subset
`sel U ⊆ U` to color, leaving `(G.induce (sel U)ᶜ, paintNextTokens U f)` paintable. See
`SimpleGraph.IsPaintable.step` for the existential round constructor. -/
inductive IsPaintable.{u} : ∀ {V : Type u}, SimpleGraph V → (V → ℕ) → Prop
  | empty {V : Type u} [IsEmpty V] (G : SimpleGraph V) (f : V → ℕ) : IsPaintable G f
  | step' {V : Type u} [Nonempty V] {G : SimpleGraph V} {f : V → ℕ}
      (hpos : ∀ v : V, 1 ≤ f v)
      (sel : Set V → Set V)
      (hsub : ∀ U : Set V, U.Nonempty → sel U ⊆ U)
      (hindep : ∀ U : Set V, U.Nonempty → G.IsIndepSet (sel U))
      (hnext : ∀ U : Set V, U.Nonempty →
        IsPaintable (G.induce (sel U)ᶜ)
          (fun v : ((sel U)ᶜ : Set V) ↦ paintNextTokens U f v.val)) :
      IsPaintable G f

/-- Existential round constructor for `SimpleGraph.IsPaintable`. -/
theorem IsPaintable.step.{u} {V : Type u} [Nonempty V] {G : SimpleGraph V} {f : V → ℕ}
    (hpos : ∀ v : V, 1 ≤ f v)
    (hplay : ∀ U : Set V, U.Nonempty → ∃ I : Set V, I ⊆ U ∧ G.IsIndepSet I ∧
      IsPaintable (G.induce Iᶜ) (fun v : (Iᶜ : Set V) ↦ paintNextTokens U f v.val)) :
    IsPaintable G f := by
  classical
  let sel (U : Set V) : Set V := if h : U.Nonempty then (hplay U h).choose else ∅
  refine .step' hpos sel (fun U hU ↦ ?_) (fun U hU ↦ ?_) (fun U hU ↦ ?_)
  · have hd : sel U = (hplay U hU).choose := dite_eq_left hU
    exact hd ▸ (hplay U hU).choose_spec.1
  · have hd : sel U = (hplay U hU).choose := dite_eq_left hU
    exact hd ▸ (hplay U hU).choose_spec.2.1
  · have hd : sel U = (hplay U hU).choose := dite_eq_left hU
    exact hd ▸ (hplay U hU).choose_spec.2.2

/-- Existential round characterization of `SimpleGraph.IsPaintable` on nonempty vertex types. -/
theorem isPaintable_iff_step {V : Type*} [Nonempty V] {G : SimpleGraph V} {f : V → ℕ} :
    G.IsPaintable f ↔ (∀ v : V, 1 ≤ f v) ∧ ∀ U : Set V, U.Nonempty →
      ∃ I : Set V, I ⊆ U ∧ G.IsIndepSet I ∧
        (G.induce Iᶜ).IsPaintable (fun v : (Iᶜ : Set V) ↦ paintNextTokens U f v.val) := by
  constructor
  · intro h
    cases h with
    | empty => exact False.elim (not_isEmpty_of_nonempty V ‹_›)
    | step' hpos sel hsub hindep hnext =>
      exact ⟨hpos, fun U hU ↦ ⟨sel U, hsub U hU, hindep U hU, hnext U hU⟩⟩
  · rintro ⟨hpos, hplay⟩
    exact IsPaintable.step hpos hplay

section PaintBasic

variable {V W : Type*}

/-- The *paint number* (online list chromatic number) $\chi_{\mathrm{P}}(G) \in \mathbb{N}$ of
`G`. -/
noncomputable def paintNumber (G : SimpleGraph V) : ℕ :=
  sInf {k : ℕ | G.IsPaintable (fun _ ↦ k)}

/-- Definitional expansion of `SimpleGraph.paintNumber`. -/
theorem paintNumber_def (G : SimpleGraph V) :
    G.paintNumber = sInf {k : ℕ | G.IsPaintable (fun _ ↦ k)} := by
  rfl

/-- If `G` is `f`-paintable, then `1 ≤ f v` at every vertex `v : V`. -/
theorem IsPaintable.one_le {G : SimpleGraph V} {f : V → ℕ} (h : G.IsPaintable f) (v : V) :
    1 ≤ f v := by
  cases h with
  | empty => exact isEmptyElim v
  | step' hpos _ _ _ _ => exact hpos v

/-- On a nonempty vertex type, `(fun _ ↦ k)`-paintability implies `0 < k`. -/
theorem IsPaintable.pos_of_nonempty [Nonempty V] {G : SimpleGraph V} {k : ℕ}
    (h : G.IsPaintable (fun _ ↦ k)) : 0 < k :=
  let ⟨v⟩ := ‹Nonempty V›; h.one_le v

/-- Token monotonicity of `f`-paintability (`f₁ ≤ f₂`). -/
theorem IsPaintable.mono {G : SimpleGraph V} {f₁ f₂ : V → ℕ}
    (hle : ∀ v : V, f₁ v ≤ f₂ v) (h : G.IsPaintable f₁) : G.IsPaintable f₂ := by
  induction h with
  | empty G _ => exact .empty G f₂
  | @step' U _ G' f₁' hpos sel hsub hindep _ ih =>
    refine .step (fun v ↦ (hpos v).trans (hle v)) fun A hA ↦
      ⟨sel A, hsub A hA, hindep A hA, ih A hA fun v ↦ ?_⟩
    change paintNextTokens A f₁' v.val ≤ paintNextTokens A f₂ v.val
    by_cases hvA : v.val ∈ A
    · rw [paintNextTokens_of_mem hvA, paintNextTokens_of_mem hvA]
      exact Nat.sub_le_sub_right (hle v.val) 1
    · rw [paintNextTokens_of_not_mem hvA, paintNextTokens_of_not_mem hvA]
      exact hle v.val

/-- Subgraph antimonotonicity of `f`-paintability (`H ≤ G`). -/
theorem IsPaintable.anti_graph {G H : SimpleGraph V} {f : V → ℕ}
    (hle : H ≤ G) (h : G.IsPaintable f) : H.IsPaintable f := by
  induction h with
  | empty G' f' => exact .empty H f'
  | @step' U _ G' f' hpos sel hsub hindep _ ih =>
    refine .step hpos fun A hA ↦ ⟨sel A, hsub A hA, ?_, ?_⟩
    · intro x hx y hy hne hadj
      exact hindep A hA hx hy hne (hle hadj)
    · exact ih A hA fun x y hxy ↦ hle hxy

private lemma Iso.isPaintable_imp {H : SimpleGraph W} {f : W → ℕ} (hH : H.IsPaintable f) :
    ∀ {V : Type*} {G : SimpleGraph V} (e : G ≃g H), G.IsPaintable (f ∘ e) := by
  induction hH with
  | empty _ f' =>
    intro V G e; have : IsEmpty V := e.toEquiv.isEmpty; exact .empty G (f' ∘ e)
  | @step' U instU H' f' hpos sel hsub hindep _ ih =>
    intro V G e; let ⟨u₀⟩ := instU; have : Nonempty V := ⟨e.symm u₀⟩
    refine .step (fun v ↦ hpos (e v)) fun A hA ↦ ?_
    let A' : Set U := e '' A
    have hA' : A'.Nonempty := hA.image e
    let I' : Set U := sel A'
    let I : Set V := e ⁻¹' I'
    have hIU : I ⊆ A := fun v hv ↦ by
      rcases hsub A' hA' hv with ⟨w, hwA, hwe⟩
      rwa [← e.injective hwe]
    have hI_indep : G.IsIndepSet I := fun x hx y hy hne hadj ↦
      hindep A' hA' hx hy (e.injective.ne hne) (e.map_adj_iff.mpr hadj)
    let e_compl : G.induce Iᶜ ≃g H'.induce I'ᶜ :=
      { toFun := fun v ↦ ⟨e v.val, v.property⟩
        invFun := fun w ↦ ⟨e.symm w.val, fun hm ↦ by
          change e (e.symm w.val) ∈ I' at hm; rw [e.apply_symm_apply] at hm; exact w.property hm⟩
        left_inv := fun v ↦ Subtype.ext (e.symm_apply_apply v.val)
        right_inv := fun w ↦ Subtype.ext (e.apply_symm_apply w.val)
        map_rel_iff' := e.map_adj_iff }
    refine ⟨I, hIU, hI_indep, (ih A' hA' e_compl).mono fun v ↦ ?_⟩
    change paintNextTokens A' f' (e v.val) ≤ paintNextTokens A (fun x ↦ f' (e x)) v.val
    by_cases hv : v.val ∈ A
    · have hv' : e v.val ∈ A' := ⟨v.val, hv, rfl⟩
      rw [paintNextTokens_of_mem hv, paintNextTokens_of_mem hv']
    · have hv' : e v.val ∉ A' := fun ⟨w, hwA, hwe⟩ ↦ hv (e.injective hwe ▸ hwA)
      rw [paintNextTokens_of_not_mem hv, paintNextTokens_of_not_mem hv']

/-- Graph isomorphisms preserve and reflect `f`-paintability along vertex pullback. -/
theorem Iso.isPaintable_comp_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    {f : W → ℕ} : G.IsPaintable (f ∘ e) ↔ H.IsPaintable f :=
  ⟨fun hG ↦ (Iso.isPaintable_imp hG e.symm).mono
      fun w ↦ le_of_eq (congrArg f (e.apply_symm_apply w)), fun hH ↦ Iso.isPaintable_imp hH e⟩

/-- Graph isomorphisms preserve and reflect uniform `k`-paintability. -/
theorem Iso.isPaintable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {k : ℕ} :
    G.IsPaintable (fun _ ↦ k) ↔ H.IsPaintable (fun _ ↦ k) :=
  e.isPaintable_comp_iff (f := fun _ ↦ k)

/-- Restriction of `f`-paintability to any induced subgraph `G.induce W`. -/
theorem IsPaintable.induce {G : SimpleGraph V} {f : V → ℕ} (h : G.IsPaintable f)
    (W : Set V) : (G.induce W).IsPaintable (fun v : W ↦ f v.val) := by
  induction h with
  | empty G' _ => exact .empty (G'.induce W) _
  | @step' U _ G' f' hpos sel hsub hindep _ ih =>
    by_cases hW : IsEmpty W
    · exact .empty (G'.induce W) _
    · have : Nonempty W := not_isEmpty_iff.mp hW
      refine .step (fun w ↦ hpos w.val) fun A hA ↦ ?_
      let A_U : Set U := Subtype.val '' A
      have hA_U : A_U.Nonempty := hA.image Subtype.val
      let I_U : Set U := sel A_U
      let I : Set W := Subtype.val ⁻¹' I_U
      have hIA : I ⊆ A := fun w hw ↦ by
        rcases hsub A_U hA_U hw with ⟨w', hw'A, hw'eq⟩
        rwa [← Subtype.ext hw'eq]
      have hI_indep : (G'.induce W).IsIndepSet I := fun x hx y hy hne hadj ↦
        hindep A_U hA_U hx hy (Subtype.coe_ne_coe.mpr hne) hadj
      let e_rem : (G'.induce W).induce Iᶜ ≃g (G'.induce I_Uᶜ).induce
          ({v : (I_Uᶜ : Set U) | v.val ∈ W}) :=
        { toFun := fun x ↦ ⟨⟨x.val.val, x.property⟩, x.val.property⟩
          invFun := fun y ↦ ⟨⟨y.val.val, y.property⟩, y.val.property⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      refine ⟨I, hIA, hI_indep,
        (e_rem.isPaintable_comp_iff.mpr (ih A_U hA_U {v : (I_Uᶜ : Set U) | v.val ∈ W})).mono
          fun x ↦ ?_⟩
      change paintNextTokens A_U f' x.val.val ≤ paintNextTokens A (fun w : W ↦ f' w.val) x.val
      by_cases hxA : x.val ∈ A
      · have hxAU : x.val.val ∈ A_U := ⟨x.val, hxA, rfl⟩
        rw [paintNextTokens_of_mem hxA, paintNextTokens_of_mem hxAU]
      · have hxAU : x.val.val ∉ A_U := fun ⟨w, hwA, hweq⟩ ↦ hxA (Subtype.ext hweq ▸ hwA)
        rw [paintNextTokens_of_not_mem hxA, paintNextTokens_of_not_mem hxAU]

/-- Induced graph embeddings pull back `f`-paintability. -/
theorem Embedding.isPaintable_comp {H : SimpleGraph W} {G : SimpleGraph V} (e : H ↪g G)
    {f : V → ℕ} (h : G.IsPaintable f) : H.IsPaintable (f ∘ e) :=
  (e.isoInduceRange.isPaintable_comp_iff).mpr (h.induce (Set.range e))

/-- Graph copies pull back `f`-paintability. -/
theorem Copy.isPaintable_comp {H : SimpleGraph W} {G : SimpleGraph V} (e : Copy H G)
    {f : V → ℕ} (h : G.IsPaintable f) : H.IsPaintable (f ∘ e) := by
  have hind := h.induce (Set.range e)
  let emb : W ↪ Set.range e := ⟨fun w ↦ ⟨e w, w, rfl⟩, fun _ _ heq ↦
    e.injective (congrArg Subtype.val heq)⟩
  have hle : H ≤ (G.induce (Set.range e)).comap emb := fun _ _ huv ↦ e.toHom.map_adj huv
  have hcomap := ((Embedding.comap emb (G.induce (Set.range e))).isPaintable_comp hind)
  exact hcomap.anti_graph hle

/-- Induced paintability on `Set.univ` is equivalent to paintability on `G`. -/
theorem isPaintable_induce_univ_iff {G : SimpleGraph V} {f : V → ℕ} :
    (G.induce Set.univ).IsPaintable (fun v : (Set.univ : Set V) ↦ f v.val) ↔ G.IsPaintable f :=
  (G.induceUnivIso.isPaintable_comp_iff (f := f))

/-- One-step Lister refutation on `G`: if Lister can play a nonempty set `U : Set V` such that
no independent subset `I ⊆ U` leaves `G.induce Iᶜ` paintable for the updated tokens, then `G` is
not `f`-paintable. -/
theorem not_isPaintable_of_exists_move [Nonempty V] {G : SimpleGraph V} {f : V → ℕ}
    (U : Set V) (hU : U.Nonempty)
    (hwin : ∀ I : Set V, I ⊆ U → G.IsIndepSet I →
      ¬ (G.induce Iᶜ).IsPaintable (fun v : (Iᶜ : Set V) ↦ paintNextTokens U f v.val)) :
    ¬ G.IsPaintable f := by
  intro hp
  obtain ⟨_, hplay⟩ := isPaintable_iff_step.mp hp
  obtain ⟨I, hIU, hI, hrem⟩ := hplay U hU
  exact hwin I hIU hI hrem

/-- Flat active-set Lister refutation on an induced subgraph `G.induce W`: if `U ⊆ W` is
nonempty and every independent subset `I ⊆ U` leaves `G.induce (W \ I)` non-paintable for the
updated tokens, then `G.induce W` is not `(fun v : W ↦ f v.1)`-paintable. -/
theorem not_isPaintable_induce_of_exists_move {G : SimpleGraph V} {W : Set V} {f : V → ℕ}
    (U : Set V) (hUW : U ⊆ W) (hU : U.Nonempty)
    (hwin : ∀ I : Set V, I ⊆ U → G.IsIndepSet I →
      ¬ (G.induce (W \ I)).IsPaintable (fun v : (W \ I : Set V) ↦ paintNextTokens U f v.val)) :
    ¬ (G.induce W).IsPaintable (fun v : W ↦ f v.val) := by
  intro hp
  obtain ⟨u₀, hu₀⟩ := hU
  have : Nonempty W := ⟨⟨u₀, hUW hu₀⟩⟩
  obtain ⟨_, hplay⟩ := isPaintable_iff_step.mp hp
  let U' : Set W := {w : W | w.val ∈ U}
  obtain ⟨I', hI'U, hI'_indep, hrem'⟩ := hplay U' ⟨⟨u₀, hUW hu₀⟩, hu₀⟩
  let I : Set V := Subtype.val '' I'
  have hIU : I ⊆ U := by
    rintro v ⟨w, hwI, rfl⟩; exact hI'U hwI
  have hI_indep : G.IsIndepSet I := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne hadj
    exact hI'_indep hx hy (Subtype.coe_ne_coe.mp hne) hadj
  let e : ((G.induce W).induce I'ᶜ) ≃g G.induce (W \ I) :=
    { toFun := fun x ↦ ⟨x.val.val, x.val.property, fun ⟨w, hwI', hweq⟩ ↦ x.property
        (Subtype.ext hweq ▸ hwI')⟩
      invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, fun hyI' ↦ y.property.2 ⟨⟨y.val, y.property.1⟩,
          hyI', rfl⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hrem_flat : (G.induce (W \ I)).IsPaintable
      (fun v : (W \ I : Set V) ↦ paintNextTokens U f v.val) := by
    have heq : (fun x : (I'ᶜ : Set W) ↦ paintNextTokens U' (fun w : W ↦ f w.val) x.val) =
        ((fun v : (W \ I : Set V) ↦ paintNextTokens U f v.val) ∘ e) := by
      ext x
      change paintNextTokens U' (fun w : W ↦ f w.val) x.val = paintNextTokens U f x.val.val
      by_cases hx : x.val.val ∈ U
      · have hx' : x.val ∈ U' := hx
        rw [paintNextTokens_of_mem hx, paintNextTokens_of_mem hx']
      · have hx' : x.val ∉ U' := hx
        rw [paintNextTokens_of_not_mem hx, paintNextTokens_of_not_mem hx']
    rw [heq] at hrem'
    exact e.isPaintable_comp_iff.mp hrem'
  exact hwin I hIU hI_indep hrem_flat

end PaintBasic

end Paintable

/-! ### 3. Bridges to Choosability and Online DP-Paintability -/

section Bridges

variable {V W : Type*}

private lemma isListColorable_of_isPaintable {G : SimpleGraph V} {f : V → ℕ}
    (hp : G.IsPaintable f) :
    ∀ L : V → Finset ℕ, (∀ v : V, f v ≤ (L v).card) → G.IsListColorable L := by
  induction hp with
  | empty _ _ =>
    intro L _
    exact ⟨isEmptyElim, isListColoring_iff.mpr ⟨fun v ↦ isEmptyElim v, fun u _ _ ↦ isEmptyElim u⟩⟩
  | @step' U _ G' f' hpos sel hsub hindep _ ih =>
    intro L hL
    have hex_color : ∃ c₀ : ℕ, ∃ u₀ : U, c₀ ∈ L u₀ := by
      let u₀ := Classical.arbitrary U
      have hcard : 0 < (L u₀).card := lt_of_lt_of_le (hpos u₀) (hL u₀)
      obtain ⟨c₀, hc₀⟩ := Finset.card_pos.mp hcard
      exact ⟨c₀, u₀, hc₀⟩
    obtain ⟨c₀, u₀, hu₀⟩ := hex_color
    let A : Set U := {v : U | c₀ ∈ L v}
    have hA : A.Nonempty := ⟨u₀, hu₀⟩
    let I : Set U := sel A
    let L' : (Iᶜ : Set U) → Finset ℕ := fun v ↦ (L v.val).erase c₀
    have hL' : ∀ v : (Iᶜ : Set U), paintNextTokens A f' v.val ≤ (L' v).card := by
      intro v
      by_cases hvA : v.val ∈ A
      · rw [paintNextTokens_of_mem hvA]
        have hc₀ : c₀ ∈ L v.val := hvA
        have heq := Finset.card_erase_of_mem hc₀
        dsimp only [L']; rw [heq]; exact Nat.sub_le_sub_right (hL v.val) 1
      · rw [paintNextTokens_of_not_mem hvA]
        have hc₀ : c₀ ∉ L v.val := hvA
        have heq := Finset.erase_eq_of_notMem hc₀
        dsimp only [L']; rw [heq]; exact hL v.val
    obtain ⟨c', hc'L, hc'A⟩ := ih A hA L' hL'
    classical
    let c : U → ℕ := fun v ↦ if hv : v ∈ I then c₀ else c' ⟨v, hv⟩
    refine ⟨c, fun v ↦ ?_, fun u v huv hceq ↦ ?_⟩
    · dsimp only [c]; split_ifs with hv
      · exact hsub A hA hv
      · exact Finset.mem_of_mem_erase (hc'L ⟨v, hv⟩)
    · by_cases hu : u ∈ I <;> by_cases hv : v ∈ I
      · exact hindep A hA hu hv huv.ne huv
      · have hcu : c u = c₀ := dite_eq_left hu
        have hcv : c v = c' ⟨v, hv⟩ := dite_eq_right hv
        have hmem : c' ⟨v, hv⟩ ∈ (L v).erase c₀ := hc'L ⟨v, hv⟩
        exact (Finset.mem_erase.mp hmem).1 (by rw [← hcv, ← hceq, hcu])
      · have hcu : c u = c' ⟨u, hu⟩ := dite_eq_right hu
        have hcv : c v = c₀ := dite_eq_left hv
        have hmem : c' ⟨u, hu⟩ ∈ (L u).erase c₀ := hc'L ⟨u, hu⟩
        exact (Finset.mem_erase.mp hmem).1 (by rw [← hcu, hceq, hcv])
      · have hcu : c u = c' ⟨u, hu⟩ := dite_eq_right hu
        have hcv : c v = c' ⟨v, hv⟩ := dite_eq_right hv
        exact hc'A (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv (by rw [← hcu, ← hcv, hceq])

/-- Every `f`-paintable graph is `f`-choosable. -/
theorem IsPaintable.isFuncChoosable {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsPaintable f) : G.IsFuncChoosable f :=
  isListColorable_of_isPaintable h

/-- Every uniformly `k`-paintable graph is `k`-choosable. -/
theorem IsPaintable.isChoosable {G : SimpleGraph V} {k : ℕ}
    (h : G.IsPaintable (fun _ ↦ k)) : G.IsChoosable k :=
  isFuncChoosable_const_iff.mp h.isFuncChoosable

/-- The maximal `0/1` DP-cover on `G` associated with a vertex subset `U : Set V`, assigning fiber
size `1` on `U` and `0` outside `U` with cover edges linking every `G`-edge between vertices of
`U`. -/
noncomputable def DPCover.unitMaximal (G : SimpleGraph V) (U : Set V) :
    G.DPCover (fun v ↦ by classical exact if v ∈ U then 1 else 0) where
  graph :=
    { Adj p q := G.Adj p.1 q.1
      symm := ⟨fun _ _ h ↦ h.symm⟩
      loopless := ⟨fun p h ↦ G.loopless.irrefl p.1 h⟩ }
  not_adj_same_fiber v _ _ h := G.loopless.irrefl v h
  not_adj_of_not_adj _ _ hnot h := hnot h
  adj_unique_right {u v} _ _ j₁ j₂ _ _ := by
    apply Fin.ext
    by_cases hv : v ∈ U
    · have h1 : (@ite ℕ (v ∈ U) (Classical.propDecidable _) 1 0) = 1 := by
        classical exact ite_eq_left hv
      have hlt₁ := j₁.isLt; have hlt₂ := j₂.isLt
      omega
    · have h0 : (@ite ℕ (v ∈ U) (Classical.propDecidable _) 1 0) = 0 := by
        classical exact ite_eq_right hv
      have hlt₁ := j₁.isLt
      omega

/-- Partial transversals of `DPCover.unitMaximal G U` are precisely independent subsets of `U`. -/
theorem DPCover.unitMaximal_hasPartialTransversal_iff {G : SimpleGraph V} (U S : Set V) :
    (DPCover.unitMaximal G U).HasPartialTransversal S ↔ S ⊆ U ∧ G.IsIndepSet S := by
  constructor
  · rintro ⟨c, hc⟩
    refine ⟨fun v hvS ↦ ?_, fun u hu v hv hne huv ↦ ?_⟩
    · by_contra hvU
      have hlt := (c ⟨v, hvS⟩).isLt
      have h0 : (@ite ℕ (v ∈ U) (Classical.propDecidable _) 1 0) = 0 := by
        classical exact ite_eq_right hvU
      change (c ⟨v, hvS⟩).val < @ite ℕ (v ∈ U) (Classical.propDecidable _) 1 0 at hlt
      omega
    · exact hc (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) huv huv
  · rintro ⟨hSU, hInd⟩
    refine ⟨fun v ↦ ⟨0, ?_⟩, fun u v huv _ ↦ hInd u.property v.property huv.ne huv⟩
    change 0 < @ite ℕ (v.val ∈ U) (Classical.propDecidable _) 1 0
    have h1 : (@ite ℕ (v.val ∈ U) (Classical.propDecidable _) 1 0) = 1 := by
      classical exact ite_eq_left (hSU v.property)
    omega

/-- Every `f`-DP-paintable graph is `f`-paintable. -/
theorem IsDPPaintable.isPaintable {G : SimpleGraph V} {f : V → ℕ}
    (h : G.IsDPPaintable f) : G.IsPaintable f := by
  induction h with
  | empty _ _ => exact .empty _ _
  | @step' U _ G' t' hpos sel htrans _ ih =>
    refine .step hpos fun A hA ↦ ?_
    classical
    let g : U → ℕ := fun v ↦ if v ∈ A then 1 else 0
    have hg_le : ∀ v, g v ≤ t' v := fun v ↦ by
      dsimp only [g]; split_ifs; exacts [hpos v, Nat.zero_le _]
    obtain ⟨a₀, ha₀⟩ := hA
    have hg_pos : ∃ v, 0 < g v := ⟨a₀, by simp [g, ha₀]⟩
    let C := DPCover.unitMaximal G' A
    have hpt : C.HasPartialTransversal (sel g C) := htrans g hg_le hg_pos C
    obtain ⟨hSA, hInd⟩ := (DPCover.unitMaximal_hasPartialTransversal_iff A (sel g C)).mp hpt
    refine ⟨sel g C, hSA, hInd, (ih g hg_le hg_pos C).mono fun v ↦ ?_⟩
    change t' v.val - @ite ℕ (v.val ∈ A) (Classical.propDecidable _) 1 0 ≤
        paintNextTokens A t' v.val
    by_cases hv : v.val ∈ A
    · have h1 : (@ite ℕ (v.val ∈ A) (Classical.propDecidable _) 1 0) = 1 := ite_eq_left hv
      rw [paintNextTokens_of_mem hv, h1]
    · have h0 : (@ite ℕ (v.val ∈ A) (Classical.propDecidable _) 1 0) = 0 := ite_eq_right hv
      rw [paintNextTokens_of_not_mem hv, h0, Nat.sub_zero]

/-- Characterization of `G.IsPaintable f` via the one-token maximal-edge DP-cover game:
`G` is `f`-paintable iff `1 ≤ f v` for all `v` and for every nonempty `U : Set V`, the
unit-maximal cover `DPCover.unitMaximal G U` admits a partial transversal `S` whose complement
remains paintable with updated tokens `paintNextTokens U f`. -/
theorem isPaintable_iff_unitMaximalDP [Nonempty V] {G : SimpleGraph V} {f : V → ℕ} :
    G.IsPaintable f ↔ (∀ v : V, 1 ≤ f v) ∧ ∀ U : Set V, U.Nonempty →
      ∃ S : Set V, (DPCover.unitMaximal G U).HasPartialTransversal S ∧
        (G.induce Sᶜ).IsPaintable (fun v : (Sᶜ : Set V) ↦ paintNextTokens U f v.val) := by
  rw [isPaintable_iff_step]
  simp_rw [DPCover.unitMaximal_hasPartialTransversal_iff, and_assoc]

end Bridges

/-! ### 4. Paint Number and Finite Coloring Hierarchy -/

section Hierarchy

variable {V W : Type*}

/-- Graph isomorphisms preserve the paint number. -/
theorem Iso.paintNumber_eq {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) :
    G.paintNumber = H.paintNumber := by
  simp only [paintNumber]; congr 1; ext k; exact e.isPaintable_iff

/-- Every finite simple graph `G` on `V` is `(fun _ ↦ Nat.card V)`-paintable. -/
theorem isPaintable_nat_card [Finite V] (G : SimpleGraph V) :
    G.IsPaintable (fun _ ↦ Nat.card V) :=
  G.isDPPaintable_nat_card.isPaintable

/-- Every finite simple graph `G` attains its paint number. -/
theorem isPaintable_paintNumber [Finite V] (G : SimpleGraph V) :
    G.IsPaintable (fun _ ↦ G.paintNumber) :=
  Nat.sInf_mem (s := {k : ℕ | G.IsPaintable (fun _ ↦ k)}) ⟨Nat.card V, G.isPaintable_nat_card⟩

/-- On a finite graph `G`, `G.paintNumber ≤ k` iff `G` is `(fun _ ↦ k)`-paintable. -/
theorem paintNumber_le_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    G.paintNumber ≤ k ↔ G.IsPaintable (fun _ ↦ k) :=
  ⟨fun h ↦ G.isPaintable_paintNumber.mono fun _ ↦ h, fun h ↦ Nat.sInf_le h⟩

/-- On a finite graph `G`, `k < G.paintNumber` iff `G` is not `(fun _ ↦ k)`-paintable. -/
theorem lt_paintNumber_iff [Finite V] (G : SimpleGraph V) (k : ℕ) :
    k < G.paintNumber ↔ ¬ G.IsPaintable (fun _ ↦ k) := by
  rw [← not_le, G.paintNumber_le_iff k]

/-- On any finite simple graph `G`, $\mathrm{ch}(G) \le \chi_{\mathrm{P}}(G)$. -/
theorem listChromaticNumber_le_paintNumber [Finite V] (G : SimpleGraph V) :
    G.listChromaticNumber ≤ G.paintNumber :=
  (G.listChromaticNumber_le_iff _).mpr G.isPaintable_paintNumber.isChoosable

/-- On any finite simple graph `G`, $\chi_{\mathrm{P}}(G) \le \chi_{\mathrm{DPP}}(G)$. -/
theorem paintNumber_le_dpPaintNumber [Finite V] (G : SimpleGraph V) :
    G.paintNumber ≤ G.dpPaintNumber :=
  (G.paintNumber_le_iff _).mpr G.isDPPaintable_dpPaintNumber.isPaintable

end Hierarchy

/-! ### 5. Non-Paintability Reachability and Four-Cycle Witness -/

section ListerReachability

variable {V : Type*}

/-- Reachability game characterization of failure of `f`-paintability on an active vertex subset
`W : Set V`: Lister can force a non-choosable induced position starting from `(W, f)` either
immediately (`now`) or by playing a nonempty `U ⊆ W` so every independent response `I ⊆ U` lands
in a winning position `(W \ I, paintNextTokens U f)` (`step`). -/
inductive ListerCanForceNonChoosable {V : Type*} (G : SimpleGraph V) :
    Set V → (V → ℕ) → Prop
  | now {W : Set V} {f : V → ℕ}
      (hnot : ¬ (G.induce W).IsFuncChoosable (fun v : W ↦ f v.val)) :
      ListerCanForceNonChoosable G W f
  | step {W : Set V} {f : V → ℕ} (U : Set V) (hUW : U ⊆ W) (hU : U.Nonempty)
      (hnext : ∀ I : Set V, I ⊆ U → G.IsIndepSet I →
        ListerCanForceNonChoosable G (W \ I) (paintNextTokens U f)) :
      ListerCanForceNonChoosable G W f

/-- Soundness of `SimpleGraph.ListerCanForceNonChoosable`: if Lister can force a non-choosable
position from `(W, f)`, then `G.induce W` is not `(fun v : W ↦ f v.1)`-paintable. -/
theorem ListerCanForceNonChoosable.not_isPaintable_induce {G : SimpleGraph V} {W : Set V}
    {f : V → ℕ} (h : G.ListerCanForceNonChoosable W f) :
    ¬ (G.induce W).IsPaintable (fun v : W ↦ f v.val) := by
  induction h with
  | now hnot => exact fun hp ↦ hnot hp.isFuncChoosable
  | step U hUW hU _ ih => exact not_isPaintable_induce_of_exists_move U hUW hU ih

private noncomputable def activeTokenSum [Fintype V] (W : Set V) (f : V → ℕ) : ℕ := by
  classical exact ∑ v : V, if v ∈ W then f v else 0

private lemma listerCanForce_of_not_isPaintable_aux [Fintype V] {G : SimpleGraph V} :
    ∀ (m : ℕ) (W : Set V) (f : V → ℕ),
      activeTokenSum W f ≤ m →
      ¬ (G.induce W).IsPaintable (fun v : W ↦ f v.val) →
      G.ListerCanForceNonChoosable W f := by
  classical
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    intro W f hsum hnot
    by_cases hpos : ∀ w : W, 1 ≤ f w.val
    · have hW_ne : Nonempty W := by
        by_contra hW_emp
        have : IsEmpty W := not_nonempty_iff.mp hW_emp
        exact hnot (.empty _ _)
      have hmove : ∃ U' : Set W, U'.Nonempty ∧ ∀ I' : Set W, I' ⊆ U' →
          (G.induce W).IsIndepSet I' →
          ¬ ((G.induce W).induce I'ᶜ).IsPaintable
            (fun v : (I'ᶜ : Set W) ↦ paintNextTokens U' (fun w : W ↦ f w.val) v.val) := by
        by_contra! hall
        exact hnot (IsPaintable.step hpos fun U' hU' ↦
          let ⟨I', hI'U, hI'ind, hrem⟩ := hall U' hU'
          ⟨I', hI'U, hI'ind, hrem⟩)
      obtain ⟨U', ⟨u₀, hu₀⟩, hwin'⟩ := hmove
      let U : Set V := Subtype.val '' U'
      have hUW : U ⊆ W := by rintro _ ⟨w, _, rfl⟩; exact w.property
      have hU : U.Nonempty := ⟨u₀.val, u₀, hu₀, rfl⟩
      refine .step U hUW hU fun I hIU hI_indep ↦ ?_
      let I' : Set W := {w : W | w.val ∈ I}
      have hI'U : I' ⊆ U' := fun w hw ↦ by
        rcases hIU hw with ⟨w', hw'U, hw'eq⟩
        exact Subtype.ext hw'eq ▸ hw'U
      have hI'_indep : (G.induce W).IsIndepSet I' := fun x hx y hy hne hadj ↦
        hI_indep hx hy (Subtype.coe_ne_coe.mpr hne) hadj
      let e : ((G.induce W).induce I'ᶜ) ≃g G.induce (W \ I) :=
        { toFun := fun x ↦ ⟨x.val.val, x.val.property, fun hmem ↦ x.property hmem⟩
          invFun := fun y ↦ ⟨⟨y.val, y.property.1⟩, y.property.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl
          map_rel_iff' := Iff.rfl }
      have hnot_rem : ¬ (G.induce (W \ I)).IsPaintable
          (fun v : (W \ I : Set V) ↦ paintNextTokens U f v.val) := by
        intro hp
        have hcomp : ((G.induce W).induce I'ᶜ).IsPaintable
            (fun x : (I'ᶜ : Set W) ↦ paintNextTokens U' (fun w : W ↦ f w.val) x.val) := by
          have heq : (fun x : (I'ᶜ : Set W) ↦ paintNextTokens U' (fun w : W ↦ f w.val) x.val) =
              ((fun v : (W \ I : Set V) ↦ paintNextTokens U f v.val) ∘ e) := by
            ext x
            change paintNextTokens U' (fun w : W ↦ f w.val) x.val = paintNextTokens U f x.val.val
            by_cases hx : x.val.val ∈ U
            · have hx' : x.val ∈ U' := by
                rcases hx with ⟨w, hwU, hweq⟩; exact Subtype.ext hweq ▸ hwU
              rw [paintNextTokens_of_mem hx, paintNextTokens_of_mem hx']
            · have hx' : x.val ∉ U' := fun hw ↦ hx ⟨x.val, hw, rfl⟩
              rw [paintNextTokens_of_not_mem hx, paintNextTokens_of_not_mem hx']
          rw [heq]
          exact e.isPaintable_comp_iff.mpr hp
        exact hwin' I' hI'U hI'_indep hcomp
      have hlt_sum : activeTokenSum (W \ I) (paintNextTokens U f) < activeTokenSum W f := by
        change (∑ v : V,
            @ite ℕ (v ∈ W \ I) (Classical.propDecidable _) (paintNextTokens U f v) 0) <
          ∑ v : V, @ite ℕ (v ∈ W) (Classical.propDecidable _) (f v) 0
        refine Finset.sum_lt_sum (fun v _ ↦ ?_) ⟨u₀.val, Finset.mem_univ _, ?_⟩
        · by_cases hvW : v ∈ W <;> by_cases hvI : v ∈ I
          · simp [hvW, hvI]
          · simp only [Set.mem_sdiff, hvW, hvI, not_false_eq_true, and_self, ↓reduceIte]
            exact paintNextTokens_le U f v
          · simp [hvW, hvI]
          · simp [hvW, hvI]
        · have hu₀_mem : u₀.val ∈ U := ⟨u₀, hu₀, rfl⟩
          have hu₀_pos : 1 ≤ f u₀.val := hpos u₀
          by_cases hu₀I : u₀.val ∈ I
          · simp only [Set.mem_sdiff, hu₀I, not_true_eq_false, and_false, ↓reduceIte, u₀.property]
            omega
          · simp only [Set.mem_sdiff, u₀.property, hu₀I, not_false_eq_true, and_self, ↓reduceIte,
              paintNextTokens_of_mem hu₀_mem]
            omega
      exact ih _ (lt_of_lt_of_le hlt_sum hsum) (W \ I) (paintNextTokens U f)
        le_rfl hnot_rem
    · push Not at hpos
      obtain ⟨w, hw⟩ := hpos
      refine .now fun hfc ↦ ?_
      have h1 := hfc.one_le w
      omega

/-- Completeness and soundness of the Lister reachability game on finite simple graphs:
`G` fails to be `f`-paintable iff Lister can force a non-choosable induced position from
`(Set.univ, f)`. -/
theorem not_isPaintable_iff_listerCanForceNonChoosable [Finite V] {G : SimpleGraph V}
    {f : V → ℕ} : ¬ G.IsPaintable f ↔ G.ListerCanForceNonChoosable Set.univ f := by
  constructor
  · intro hnot
    obtain ⟨_⟩ := nonempty_fintype V
    exact listerCanForce_of_not_isPaintable_aux _ Set.univ f le_rfl
      (fun hp ↦ hnot (isPaintable_induce_univ_iff.mp hp))
  · intro hforce hp
    exact hforce.not_isPaintable_induce (isPaintable_induce_univ_iff.mpr hp)

end ListerReachability

/-! ### 6. Four-Cycle Benchmark ($C_4$) -/

section CycleFour

private lemma isPaintable_of_indep_finite :
    ∀ (n : ℕ) {V : Type*} [Fintype V] (G : SimpleGraph V) (f : V → ℕ),
      Fintype.card V ≤ n → G.IsIndepSet Set.univ → (∀ v : V, 1 ≤ f v) → G.IsPaintable f := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro V _ G f hcard hind hpos
    by_cases hemp : IsEmpty V
    · exact .empty G f
    · have : Nonempty V := not_isEmpty_iff.mp hemp
      refine .step hpos fun U ⟨u₀, hu₀⟩ ↦
        ⟨U, le_rfl, fun x _ y _ hne hadj ↦ hind (Set.mem_univ x) (Set.mem_univ y) hne hadj, ?_⟩
      have hcard_lt : Fintype.card (Uᶜ : Set V) < Fintype.card V := by
        have hsub : Finset.univ.filter (· ∈ (Uᶜ : Set V)) ⊂ Finset.univ := by
          rw [Finset.ssubset_iff_of_subset (Finset.subset_univ _)]
          refine ⟨u₀, Finset.mem_univ u₀, ?_⟩
          simp [hu₀]
        simpa [Fintype.card_subtype] using Finset.card_lt_card hsub
      refine ih (Fintype.card (Uᶜ : Set V)) (lt_of_lt_of_le hcard_lt hcard) _ _ le_rfl
        (fun x _ y _ hne hadj ↦ hind (Set.mem_univ x.val) (Set.mem_univ y.val)
          (Subtype.coe_ne_coe.mpr hne) hadj) fun v ↦ ?_
      rw [paintNextTokens_of_not_mem v.property]
      exact hpos v.val

private lemma isPaintable_fin4_subset (S : Set (Fin 4)) (f : Fin 4 → ℕ)
    (hpos : ∀ v ∈ S, 1 ≤ f v)
    (hind : S.Pairwise fun u v ↦ ¬ (cycleGraph 4).Adj u v) :
    ((cycleGraph 4).induce S).IsPaintable (fun v : S ↦ f v.val) := by
  classical
  refine isPaintable_of_indep_finite (Fintype.card S) _ _ le_rfl ?_ fun v ↦ hpos v.val v.property
  intro x _ y _ hne hadj
  exact hind x.property y.property (Subtype.coe_ne_coe.mpr hne) hadj

private lemma isPaintable_pair_fin4 (a b : Fin 4) (f : Fin 4 → ℕ)
    (hfa : 1 ≤ f a) (hfb : 1 ≤ f b) (hmax : 2 ≤ f a ∨ 2 ≤ f b) :
    ((cycleGraph 4).induce ({a, b} : Set (Fin 4))).IsPaintable (fun v ↦ f v.val) := by
  classical
  have : Nonempty ({a, b} : Set (Fin 4)) := ⟨⟨a, Or.inl rfl⟩⟩
  have hpos : ∀ v : ({a, b} : Set (Fin 4)), 1 ≤ f v.val := fun v ↦ by
    rcases v.property with h | h
    · rw [h]; exact hfa
    · rw [h]; exact hfb
  refine .step hpos fun U ⟨u₀, hu₀⟩ ↦ ?_
  let va : ({a, b} : Set (Fin 4)) := ⟨a, Or.inl rfl⟩
  let vb : ({a, b} : Set (Fin 4)) := ⟨b, Or.inr rfl⟩
  have hpair : ∀ v : ({a, b} : Set (Fin 4)), v = va ∨ v = vb := fun v ↦
    v.property.elim (fun h ↦ Or.inl (Subtype.ext h)) (fun h ↦ Or.inr (Subtype.ext h))
  have finish_sing : ∀ (x y : ({a, b} : Set (Fin 4))), x ∈ U →
      (∀ z : ({a, b} : Set (Fin 4)), z ≠ x → z = y) →
      1 ≤ paintNextTokens U (fun v ↦ f v.val) y →
      ∃ I ⊆ U, ((cycleGraph 4).induce ({a, b} : Set (Fin 4))).IsIndepSet I ∧
        (((cycleGraph 4).induce ({a, b} : Set (Fin 4))).induce Iᶜ).IsPaintable
          (fun v ↦ paintNextTokens U (fun w ↦ f w.val) v.val) := by
    intro x y hx hother hy_pos
    refine ⟨{x}, Set.singleton_subset_iff.mpr hx, Set.pairwise_singleton _ _, ?_⟩
    refine isPaintable_of_indep_finite (Fintype.card ({x}ᶜ : Set ({a, b} : Set (Fin 4))))
      _ _ le_rfl (fun p _ q _ hne _ ↦ ?_) fun v ↦ ?_
    · exact hne (Subtype.ext ((hother p.val p.property).trans (hother q.val q.property).symm))
    · rw [hother v.val v.property]; exact hy_pos
  by_cases hUa : va ∈ U <;> by_cases hUb : vb ∈ U
  · by_cases hab : va = vb
    · refine finish_sing va va hUa
        (fun z hz ↦ False.elim (hz ((hpair z).elim id (·.trans hab.symm))))
        (by
          rw [paintNextTokens_of_mem hUa]
          have hfab_eq : a = b := congrArg Subtype.val hab
          change 1 ≤ f a - 1
          rcases hmax with h2a | h2b
          · omega
          · rw [hfab_eq]; omega)
    · rcases hmax with h2a | h2b
      · exact finish_sing vb va hUb (fun z hz ↦ (hpair z).resolve_right hz)
          (by rw [paintNextTokens_of_mem hUa]; change 1 ≤ f a - 1; omega)
      · exact finish_sing va vb hUa (fun z hz ↦ (hpair z).resolve_left hz)
          (by rw [paintNextTokens_of_mem hUb]; change 1 ≤ f b - 1; omega)
  · exact finish_sing va vb hUa (fun z hz ↦ (hpair z).resolve_left hz)
      (by rw [paintNextTokens_of_not_mem hUb]; exact hfb)
  · exact finish_sing vb va hUb (fun z hz ↦ (hpair z).resolve_right hz)
      (by rw [paintNextTokens_of_not_mem hUa]; exact hfa)
  · exfalso; rcases hpair u₀ with rfl | rfl <;> contradiction

private lemma isPaintable_path3_fin4 (a b c : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h_no_ac : ¬ (cycleGraph 4).Adj a c) (f : Fin 4 → ℕ)
    (hfa : 1 ≤ f a) (hfb : 2 ≤ f b) (hfc : 1 ≤ f c) (hne_one : ¬ (f a = 1 ∧ f c = 1)) :
    ((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).IsPaintable (fun v ↦ f v.val) := by
  classical
  have : Nonempty ({a, b, c} : Set (Fin 4)) := ⟨⟨a, Or.inl rfl⟩⟩
  let va : ({a, b, c} : Set (Fin 4)) := ⟨a, Or.inl rfl⟩
  let vb : ({a, b, c} : Set (Fin 4)) := ⟨b, Or.inr (Or.inl rfl)⟩
  let vc : ({a, b, c} : Set (Fin 4)) := ⟨c, Or.inr (Or.inr rfl)⟩
  have htri : ∀ v : ({a, b, c} : Set (Fin 4)), v = va ∨ v = vb ∨ v = vc := fun v ↦
    v.property.elim (fun h ↦ Or.inl (Subtype.ext h))
      (·.elim (fun h ↦ Or.inr (Or.inl (Subtype.ext h))) (fun h ↦ Or.inr (Or.inr (Subtype.ext h))))
  have hpos : ∀ v : ({a, b, c} : Set (Fin 4)), 1 ≤ f v.val := fun v ↦ by
    rcases htri v with rfl | rfl | rfl
    · exact hfa
    · exact Nat.le_trans (by decide) hfb
    · exact hfc
  refine .step hpos fun U ⟨u₀, hu₀⟩ ↦ ?_
  have step_del_one : ∀ (x y z : Fin 4) (vx : ({a, b, c} : Set (Fin 4)))
      (hx : vx.val = x) (hset : ({a, b, c} : Set (Fin 4)) = {x, y, z}) (hxy : x ≠ y) (hxz : x ≠ z),
      vx ∈ U →
      1 ≤ paintNextTokens U (fun v ↦ f v.val)
        ⟨y, by have h : y ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inl rfl); rwa [← hset] at h⟩ →
      1 ≤ paintNextTokens U (fun v ↦ f v.val)
        ⟨z, by have h : z ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inr rfl); rwa [← hset] at h⟩ →
      (2 ≤ paintNextTokens U (fun v ↦ f v.val)
        ⟨y, by have h : y ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inl rfl); rwa [← hset] at h⟩ ∨
        2 ≤ paintNextTokens U (fun v ↦ f v.val)
          ⟨z, by have h : z ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inr rfl)
                 rwa [← hset] at h⟩) →
      ∃ I ⊆ U, ((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).IsIndepSet I ∧
        (((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).induce Iᶜ).IsPaintable
          (fun v ↦ paintNextTokens U (fun w ↦ f w.val) v.val) := by
    intro x y z vx hx hset hxy hxz hvx hy_pos hz_pos hyz_max
    refine ⟨{vx}, Set.singleton_subset_iff.mpr hvx, Set.pairwise_singleton _ _, ?_⟩
    let vy' : ({a, b, c} : Set (Fin 4)) := ⟨y, by
      have h : y ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inl rfl); rwa [← hset] at h⟩
    let vz' : ({a, b, c} : Set (Fin 4)) := ⟨z, by
      have h : z ∈ ({x, y, z} : Set (Fin 4)) := Or.inr (Or.inr rfl); rwa [← hset] at h⟩
    let f' : Fin 4 → ℕ := fun u ↦
      if u = y then paintNextTokens U (fun w ↦ f w.val) vy'
      else paintNextTokens U (fun w ↦ f w.val) vz'
    have hfy' : 1 ≤ f' y := by simp only [f', ↓reduceIte]; exact hy_pos
    have hfz' : 1 ≤ f' z := by
      simp only [f']
      split_ifs with hzy
      · have heqv : vy' = vz' := Subtype.ext hzy.symm; rw [heqv]; exact hz_pos
      · exact hz_pos
    have hmax' : 2 ≤ f' y ∨ 2 ≤ f' z := by
      rcases hyz_max with h2y | h2z
      · left; simp only [f', ↓reduceIte]; exact h2y
      · right; simp only [f']
        split_ifs with hzy
        · have heqv : vy' = vz' := Subtype.ext hzy.symm; rw [heqv]; exact h2z
        · exact h2z
    let e : (((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).induce ({vx}ᶜ)) ≃g
        ((cycleGraph 4).induce ({y, z} : Set (Fin 4))) :=
      { toFun := fun w ↦ ⟨w.val.val, by
          have hw : w.val.val ∈ ({x, y, z} : Set (Fin 4)) := by rw [← hset]; exact w.val.property
          rcases hw with hwx | hwyz
          · exact False.elim (w.property (Subtype.ext (hwx.trans hx.symm)))
          · exact hwyz⟩
        invFun := fun u ↦ ⟨⟨u.val, by
          have hu : u.val ∈ ({x, y, z} : Set (Fin 4)) := Or.inr u.property
          rwa [← hset] at hu⟩, fun h ↦ by
          have hval : u.val = x := (congrArg Subtype.val h).trans hx
          rcases u.property with huy | huz
          · exact hxy (hval.symm.trans huy)
          · exact hxz (hval.symm.trans huz)⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl
        map_rel_iff' := Iff.rfl }
    refine (e.isPaintable_comp_iff.mpr (isPaintable_pair_fin4 y z f' hfy' hfz' hmax')).mono
      fun w ↦ ?_
    change f' w.val.val ≤ paintNextTokens U (fun v ↦ f v.val) w.val
    have hw : w.val.val ∈ ({x, y, z} : Set (Fin 4)) := by rw [← hset]; exact w.val.property
    rcases hw with hwx | hwy | hwz
    · exact False.elim (w.property (Subtype.ext (hwx.trans hx.symm)))
    · have hweq : w.val = vy' := Subtype.ext hwy
      have heq_f : f' w.val.val = paintNextTokens U (fun v ↦ f v.val) vy' := ite_eq_left hwy
      rw [heq_f, hweq]
    · have hweq : w.val = vz' := Subtype.ext hwz
      simp only [f']
      split_ifs with hwy
      · have heq : vy' = w.val := Subtype.ext hwy.symm; rw [heq]
      · rw [hweq]
  have step_ac : va ∈ U → vc ∈ U →
      ∃ I ⊆ U, ((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).IsIndepSet I ∧
        (((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).induce Iᶜ).IsPaintable
          (fun v ↦ paintNextTokens U (fun w ↦ f w.val) v.val) := fun hUa hUc ↦ by
    refine ⟨{va, vc}, fun x hx ↦ hx.elim (fun h ↦ h ▸ hUa) (fun h ↦ h ▸ hUc), ?_, ?_⟩
    · intro x hx y hy hne hadj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
      · exact hne rfl
      · exact h_no_ac hadj
      · exact h_no_ac hadj.symm
      · exact hne rfl
    · refine isPaintable_of_indep_finite
        (Fintype.card ({va, vc}ᶜ : Set ({a, b, c} : Set (Fin 4))))
        _ _ le_rfl (fun x _ y _ hne _ ↦ ?_) fun v ↦ ?_
      · have hx : x.val = vb := by
          rcases htri x.val with h | h | h
          · exact False.elim (x.property (by rw [h]; exact Or.inl rfl))
          · exact h
          · exact False.elim (x.property (by rw [h]; exact Or.inr rfl))
        have hy : y.val = vb := by
          rcases htri y.val with h | h | h
          · exact False.elim (y.property (by rw [h]; exact Or.inl rfl))
          · exact h
          · exact False.elim (y.property (by rw [h]; exact Or.inr rfl))
        exact hne (Subtype.ext (hx.trans hy.symm))
      · have hv : v.val = vb := by
          rcases htri v.val with h | h | h
          · exact False.elim (v.property (by rw [h]; exact Or.inl rfl))
          · exact h
          · exact False.elim (v.property (by rw [h]; exact Or.inr rfl))
        change 1 ≤ paintNextTokens U (fun w ↦ f w.val) v.val
        rw [hv]
        by_cases hUb : vb ∈ U
        · rw [paintNextTokens_of_mem hUb]; change 1 ≤ f b - 1; omega
        · rw [paintNextTokens_of_not_mem hUb]; change 1 ≤ f b; omega
  have step_mid : vb ∈ U → 1 ≤ paintNextTokens U (fun v ↦ f v.val) va →
      1 ≤ paintNextTokens U (fun v ↦ f v.val) vc →
      ∃ I ⊆ U, ((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).IsIndepSet I ∧
        (((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))).induce Iᶜ).IsPaintable
          (fun v ↦ paintNextTokens U (fun w ↦ f w.val) v.val) := fun hUb ha' hc' ↦ by
    refine ⟨{vb}, Set.singleton_subset_iff.mpr hUb, Set.pairwise_singleton _ _, ?_⟩
    refine isPaintable_of_indep_finite
      (Fintype.card ({vb}ᶜ : Set ({a, b, c} : Set (Fin 4))))
      _ _ le_rfl (fun x _ y _ hne hadj ↦ ?_) fun v ↦ ?_
    · rcases htri x.val with hx | hx | hx <;> rcases htri y.val with hy | hy | hy
      · exact hne (Subtype.ext (hx.trans hy.symm))
      · exact False.elim (y.property hy)
      · exact h_no_ac (by
          have hx' : x.val.val = a := congrArg Subtype.val hx
          have hy' : y.val.val = c := congrArg Subtype.val hy
          change (cycleGraph 4).Adj x.val.val y.val.val at hadj
          rwa [hx', hy'] at hadj)
      · exact False.elim (x.property hx)
      · exact False.elim (x.property hx)
      · exact False.elim (x.property hx)
      · exact h_no_ac (by
          have hx' : x.val.val = c := congrArg Subtype.val hx
          have hy' : y.val.val = a := congrArg Subtype.val hy
          change (cycleGraph 4).Adj x.val.val y.val.val at hadj
          rw [hx', hy'] at hadj; exact hadj.symm)
      · exact False.elim (y.property hy)
      · exact hne (Subtype.ext (hx.trans hy.symm))
    · rcases htri v.val with hv | hv | hv
      · rw [hv]; exact ha'
      · exact False.elim (v.property hv)
      · rw [hv]; exact hc'
  have hset_bc : ({a, b, c} : Set (Fin 4)) = {a, b, c} := rfl
  have hset_ab : ({a, b, c} : Set (Fin 4)) = {c, a, b} := by
    ext x; simp [or_comm, or_left_comm]
  by_cases hUa : va ∈ U <;> by_cases hUb : vb ∈ U <;> by_cases hUc : vc ∈ U
  · exact step_ac hUa hUc
  · by_cases ha2 : 2 ≤ f a
    · exact step_mid hUb (by rw [paintNextTokens_of_mem hUa]; change 1 ≤ f a - 1; omega)
        (by rw [paintNextTokens_of_not_mem hUc]; exact hfc)
    · have hc2 : 2 ≤ f c := by omega
      exact step_del_one a b c va rfl hset_bc hab hac hUa
        (by rw [paintNextTokens_of_mem hUb]; change 1 ≤ f b - 1; omega)
        (by rw [paintNextTokens_of_not_mem hUc]; exact hfc)
        (Or.inr (by rw [paintNextTokens_of_not_mem hUc]; exact hc2))
  · exact step_ac hUa hUc
  · exact step_del_one a b c va rfl hset_bc hab hac hUa
      (by rw [paintNextTokens_of_not_mem hUb]; exact Nat.le_trans (by decide) hfb)
      (by rw [paintNextTokens_of_not_mem hUc]; exact hfc)
      (Or.inl (by rw [paintNextTokens_of_not_mem hUb]; exact hfb))
  · by_cases hc2 : 2 ≤ f c
    · exact step_mid hUb (by rw [paintNextTokens_of_not_mem hUa]; exact hfa)
        (by rw [paintNextTokens_of_mem hUc]; change 1 ≤ f c - 1; omega)
    · have ha2 : 2 ≤ f a := by omega
      exact step_del_one c a b vc rfl hset_ab hac.symm hbc.symm hUc
        (by rw [paintNextTokens_of_not_mem hUa]; exact hfa)
        (by rw [paintNextTokens_of_mem hUb]; change 1 ≤ f b - 1; omega)
        (Or.inl (by rw [paintNextTokens_of_not_mem hUa]; exact ha2))
  · exact step_mid hUb (by rw [paintNextTokens_of_not_mem hUa]; exact hfa)
      (by rw [paintNextTokens_of_not_mem hUc]; exact hfc)
  · exact step_del_one c a b vc rfl hset_ab hac.symm hbc.symm hUc
      (by rw [paintNextTokens_of_not_mem hUa]; exact hfa)
      (by rw [paintNextTokens_of_not_mem hUb]; exact Nat.le_trans (by decide) hfb)
      (Or.inr (by rw [paintNextTokens_of_not_mem hUb]; exact hfb))
  · exfalso; rcases htri u₀ with rfl | rfl | rfl <;> contradiction

private lemma isPaintable_cycleFour_after_delete {U : Set (Fin 4)}
    (a b c u₀ : Fin 4) (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (h_no_ac : ¬ (cycleGraph 4).Adj a c)
    (hcompl : ∀ v : Fin 4, v ≠ u₀ ↔ v = a ∨ v = b ∨ v = c)
    (hb : b ∉ U) (hna : ¬ (a ∈ U ∧ c ∈ U)) :
    ((cycleGraph 4).induce ({u₀}ᶜ : Set (Fin 4))).IsPaintable
      (fun v ↦ paintNextTokens U (fun _ ↦ 2) v.val) := by
  let e : ((cycleGraph 4).induce ({u₀}ᶜ : Set (Fin 4))) ≃g
      ((cycleGraph 4).induce ({a, b, c} : Set (Fin 4))) :=
    { toFun := fun x ↦ ⟨x.val, (hcompl x.val).mp x.property⟩
      invFun := fun y ↦ ⟨y.val, (hcompl y.val).mpr y.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  have hfa : 1 ≤ paintNextTokens U (fun _ ↦ 2) a := by
    by_cases ha : a ∈ U
    · rw [paintNextTokens_of_mem ha]
    · rw [paintNextTokens_of_not_mem ha]; decide
  have hfb : 2 ≤ paintNextTokens U (fun _ ↦ 2) b := by
    rw [paintNextTokens_of_not_mem hb]
  have hfc : 1 ≤ paintNextTokens U (fun _ ↦ 2) c := by
    by_cases hc : c ∈ U
    · rw [paintNextTokens_of_mem hc]
    · rw [paintNextTokens_of_not_mem hc]; decide
  have hne_one : ¬ (paintNextTokens U (fun _ ↦ 2) a = 1 ∧
      paintNextTokens U (fun _ ↦ 2) c = 1) := by
    rintro ⟨ha1, hc1⟩
    apply hna
    constructor
    · by_contra ha; rw [paintNextTokens_of_not_mem ha] at ha1; omega
    · by_contra hc; rw [paintNextTokens_of_not_mem hc] at hc1; omega
  exact e.isPaintable_comp_iff.mpr
    (isPaintable_path3_fin4 a b c hab hbc hac h_no_ac _ hfa hfb hfc hne_one)

/-- The four-cycle `cycleGraph 4` ($C_4$) is `(fun _ ↦ 2)`-paintable. -/
theorem isPaintable_two_cycleGraph_four : (cycleGraph 4).IsPaintable (fun _ ↦ 2) := by
  classical
  refine .step (fun _ ↦ by decide) fun U hU ↦ ?_
  by_cases h02 : (0 : Fin 4) ∈ U ∧ (2 : Fin 4) ∈ U
  · refine ⟨{0, 2}, fun x hx ↦ hx.elim (fun h ↦ h ▸ h02.1) (fun h ↦ h ▸ h02.2), ?_, ?_⟩
    · intro x hx y hy _ hadj
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd hadj (by decide)
    · refine isPaintable_fin4_subset _ _ (fun v _ ↦ ?_) fun x hx y hy hne hadj ↦ ?_
      · by_cases hv : v ∈ U
        · rw [paintNextTokens_of_mem hv]
        · rw [paintNextTokens_of_not_mem hv]; decide
      · fin_cases x <;> fin_cases y <;> revert hx hy hne hadj <;> decide
  · by_cases h13 : (1 : Fin 4) ∈ U ∧ (3 : Fin 4) ∈ U
    · refine ⟨{1, 3}, fun x hx ↦ hx.elim (fun h ↦ h ▸ h13.1) (fun h ↦ h ▸ h13.2), ?_, ?_⟩
      · intro x hx y hy _ hadj
        rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> exact absurd hadj (by decide)
      · refine isPaintable_fin4_subset _ _ (fun v _ ↦ ?_) fun x hx y hy hne hadj ↦ ?_
        · by_cases hv : v ∈ U
          · rw [paintNextTokens_of_mem hv]
          · rw [paintNextTokens_of_not_mem hv]; decide
        · fin_cases x <;> fin_cases y <;> revert hx hy hne hadj <;> decide
    · by_cases h0 : (0 : Fin 4) ∈ U
      · refine ⟨{0}, Set.singleton_subset_iff.mpr h0, Set.pairwise_singleton _ _, ?_⟩
        exact isPaintable_cycleFour_after_delete 1 2 3 0 (by decide) (by decide) (by decide)
          (by decide) (fun v ↦ by fin_cases v <;> decide) (fun h2 ↦ h02 ⟨h0, h2⟩) h13
      · by_cases h1 : (1 : Fin 4) ∈ U
        · refine ⟨{1}, Set.singleton_subset_iff.mpr h1, Set.pairwise_singleton _ _, ?_⟩
          exact isPaintable_cycleFour_after_delete 2 3 0 1 (by decide) (by decide) (by decide)
            (by decide) (fun v ↦ by fin_cases v <;> decide) (fun h3 ↦ h13 ⟨h1, h3⟩)
            (fun h ↦ h02 ⟨h.2, h.1⟩)
        · by_cases h2 : (2 : Fin 4) ∈ U
          · refine ⟨{2}, Set.singleton_subset_iff.mpr h2, Set.pairwise_singleton _ _, ?_⟩
            exact isPaintable_cycleFour_after_delete 3 0 1 2 (by decide) (by decide) (by decide)
              (by decide) (fun v ↦ by fin_cases v <;> decide) h0 (fun h ↦ h13 ⟨h.2, h.1⟩)
          · have h3 : (3 : Fin 4) ∈ U := by
              obtain ⟨u₀, hu₀⟩ := hU
              fin_cases u₀
              · exact absurd hu₀ h0
              · exact absurd hu₀ h1
              · exact absurd hu₀ h2
              · exact hu₀
            refine ⟨{3}, Set.singleton_subset_iff.mpr h3, Set.pairwise_singleton _ _, ?_⟩
            exact isPaintable_cycleFour_after_delete 0 1 2 3 (by decide) (by decide) (by decide)
              (by decide) (fun v ↦ by fin_cases v <;> decide) h1 h02

/-- The paint number of the four-cycle `cycleGraph 4` equals `2`, witnessing
$\mathrm{ch}(C_4) = \chi_{\mathrm{P}}(C_4) = 2 < 3 = \chi_{\mathrm{DP}}(C_4) =
\chi_{\mathrm{DPP}}(C_4)$. -/
theorem paintNumber_cycleGraph_four : (cycleGraph 4).paintNumber = 2 := by
  refine le_antisymm
    (((cycleGraph 4).paintNumber_le_iff 2).mpr isPaintable_two_cycleGraph_four) ?_
  calc
    2 = (cycleGraph 4).listChromaticNumber := listChromaticNumber_cycleGraph_four.symm
    _ ≤ (cycleGraph 4).paintNumber := (cycleGraph 4).listChromaticNumber_le_paintNumber

end CycleFour

end SimpleGraph
