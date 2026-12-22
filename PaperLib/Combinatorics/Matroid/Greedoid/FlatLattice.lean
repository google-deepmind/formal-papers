module

public import PaperLib.Combinatorics.Matroid.Greedoid.Language
public import PaperLib.Order.Lattice.SemimodularLattice.Basic

/-!
# Flat Lattices of Interval Greedoids and Cover-Preserving Embeddings

This module develops the flat poset `PaperLib.Greedoid.LanguageGreedoid.Flat` of a language
greedoid and proves the fundamental lattice-theoretic theorems for interval greedoids following
Korte–Lovász–Schrader (1991), together with Wild's (1993) join-preservation lemma for
cover-preserving order-embeddings out of finite upper semimodular lattices.

## Main declarations

- `PaperLib.Greedoid.LanguageGreedoid.Flat`, `PaperLib.Greedoid.LanguageGreedoid.toFlat`,
  `PaperLib.Greedoid.LanguageGreedoid.flatRank`,
  `PaperLib.Greedoid.LanguageGreedoid.flatCont`,
  `PaperLib.Greedoid.LanguageGreedoid.flatKappa`,
  `PaperLib.Greedoid.LanguageGreedoid.flatMinor`,
  `PaperLib.Greedoid.LanguageGreedoid.flatQuot`: quotient flats, rank, continuations, flat
  supports, contraction minors, and principal-filter quotients.
- `PaperLib.Greedoid.LanguageGreedoid.instPartialOrderFlat`,
  `PaperLib.Greedoid.LanguageGreedoid.instBoundedOrderFlat`,
  `PaperLib.Greedoid.LanguageGreedoid.instFiniteDimensionalOrderFlat`: canonical
  partial-order, bounded-order, and finite-dimensional instances on `G.Flat`.
- `PaperLib.Greedoid.LanguageGreedoid.IsInterval.flatEquiv_iff_cont_eq`: cospanning
  characterization of flat equivalence in interval greedoids.
- `PaperLib.Greedoid.LanguageGreedoid.IsInterval.flatLattice`,
  `PaperLib.Greedoid.LanguageGreedoid.IsInterval.isUpperModularLattice_flat`: the finite upper
  semimodular lattice of flats of an interval greedoid, graded by `flatRank`.
- `PaperLib.Greedoid.LanguageGreedoid.IsInterval.flatKappaOrderIso`,
  `PaperLib.Greedoid.LanguageGreedoid.IsInterval.kappaInv`: order-isomorphism between `G.Flat`
  and the poset of flat supports, and the inverse kernel closure `κ⁻¹`.
- `PaperLib.Greedoid.LanguageGreedoid.IsInterval.basisRank_flatKappa`: `b(κ(F)) = r(F)` for
  every flat `F` of an interval greedoid.
- `PaperLib.Greedoid.coverPreserving_orderEmbedding_map_sup`: Wild (1993), Lemma 1 — every
  cover-preserving order-embedding from a finite upper semimodular lattice into a lattice
  preserves binary joins.

## References

* Robert P. Streit, Vijay K. Garg, *The Polymatroid Representation of a Greedoid, and Associated
  Galois Connections*, arXiv:2411.15363 (2024) (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace Greedoid

namespace LanguageGreedoid

variable {α : Type*} [DecidableEq α]

/-! ### Support Equivalence and Basic Flat Quotient -/

/-- Two feasible words with the same support are flat-equivalent in any language greedoid. -/
theorem flatEquiv_of_toFinset_eq (G : LanguageGreedoid α) {u v : List α}
    (hu : u ∈ G.words) (hv : v ∈ G.words) (heq : u.toFinset = v.toFinset) :
    G.FlatEquiv u v := by
  rw [G.flatEquiv_def]
  intro s
  induction s using List.reverseRecOn with
  | nil => simpa using ⟨fun _ ↦ hv, fun _ ↦ hu⟩
  | append_singleton s₀ x ih =>
    have h1 : ∀ w : List α, w ++ (s₀ ++ [x]) = (w ++ s₀) ++ [x] := fun w ↦ by
      simp [List.append_assoc]
    rw [h1 u, h1 v]
    constructor
    · intro hux
      have hus : u ++ s₀ ∈ G.words := G.prefix_closed hux
      have hvs : v ++ s₀ ∈ G.words := ih.mp hus
      have hx_not_u : x ∉ u ++ s₀ := G.notMem_of_append_singleton_mem hux
      have hsupp : (u ++ s₀).toFinset = (v ++ s₀).toFinset := by
        rw [List.toFinset_append, List.toFinset_append, heq]
      have hx_not_v : x ∉ v ++ s₀ := by
        rw [← List.mem_toFinset, ← hsupp, List.mem_toFinset]; exact hx_not_u
      rw [G.append_singleton_mem_iff_insert_mem_feasibleSupports hvs hx_not_v, ← hsupp,
        ← G.append_singleton_mem_iff_insert_mem_feasibleSupports hus hx_not_u]
      exact hux
    · intro hvx
      have hvs : v ++ s₀ ∈ G.words := G.prefix_closed hvx
      have hus : u ++ s₀ ∈ G.words := ih.mpr hvs
      have hx_not_v : x ∉ v ++ s₀ := G.notMem_of_append_singleton_mem hvx
      have hsupp : (u ++ s₀).toFinset = (v ++ s₀).toFinset := by
        rw [List.toFinset_append, List.toFinset_append, heq]
      have hx_not_u : x ∉ u ++ s₀ := by
        rw [← List.mem_toFinset, hsupp, List.mem_toFinset]; exact hx_not_v
      rw [G.append_singleton_mem_iff_insert_mem_feasibleSupports hus hx_not_u, hsupp,
        ← G.append_singleton_mem_iff_insert_mem_feasibleSupports hvs hx_not_v]
      exact hvx

/-- Appending the same suffix preserves flat equivalence. -/
theorem FlatEquiv.append_right {G : LanguageGreedoid α} {u v : List α}
    (h : G.FlatEquiv u v) (s : List α) : G.FlatEquiv (u ++ s) (v ++ s) := by
  rw [G.flatEquiv_def] at h ⊢
  intro t
  simpa [List.append_assoc] using h (s ++ t)

/-- The setoid of flat equivalence on feasible words of `G`. -/
def flatSetoid (G : LanguageGreedoid α) : Setoid {w : List α // w ∈ G.words} where
  r u v := G.FlatEquiv u.val v.val
  iseqv := ⟨fun u ↦ FlatEquiv.refl G u.val, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

/-- The type of flats `Λ / ~` of a language greedoid `G`. -/
@[expose]
def Flat (G : LanguageGreedoid α) : Type _ :=
  Quotient G.flatSetoid

/-- The flat `[u]` spanned by a feasible word `u ∈ G.words`. -/
def toFlat (G : LanguageGreedoid α) (u : List α) (hu : u ∈ G.words) : G.Flat :=
  Quotient.mk G.flatSetoid ⟨u, hu⟩

theorem toFlat_eq_iff (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ G.words) : G.toFlat u hu = G.toFlat v hv ↔ G.FlatEquiv u v :=
  Quotient.eq (r := G.flatSetoid)

theorem exists_rep_toFlat (G : LanguageGreedoid α) (F : G.Flat) :
    ∃ (u : List α) (hu : u ∈ G.words), G.toFlat u hu = F := by
  induction F using Quotient.ind with
  | _ x => exact ⟨x.val, x.property, rfl⟩

/-- Canonical `PartialOrder` on the flats of a finite-alphabet language greedoid. -/
instance instPartialOrderFlat [Finite α] (G : LanguageGreedoid α) : PartialOrder G.Flat where
  le := Quotient.lift₂ (s₁ := G.flatSetoid) (s₂ := G.flatSetoid)
    (fun (u v : {w : List α // w ∈ G.words}) ↦
      ∃ s : List α, u.val ++ s ∈ G.words ∧ G.FlatEquiv (u.val ++ s) v.val)
    (by
      intro u₁ v₁ u₂ v₂ hu hv
      apply propext
      constructor
      · rintro ⟨s, hus, hfe⟩
        exact ⟨s, ((G.flatEquiv_def _ _).mp hu s).mp hus,
          (hu.append_right s).symm.trans (hfe.trans hv)⟩
      · rintro ⟨s, hus, hfe⟩
        exact ⟨s, ((G.flatEquiv_def _ _).mp hu s).mpr hus,
          (hu.append_right s).trans (hfe.trans hv.symm)⟩)
  le_refl F := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
    exact ⟨[], by simpa using hu, by simpa using FlatEquiv.refl G u⟩
  le_trans F₁ F₂ F₃ h12 h23 := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
    obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
    obtain ⟨w, hw, rfl⟩ := G.exists_rep_toFlat F₃
    obtain ⟨s₁, _, hfe₁⟩ := h12
    obtain ⟨s₂, hvs₂, hfe₂⟩ := h23
    refine ⟨s₁ ++ s₂, ?_, ?_⟩
    · rw [← List.append_assoc]; exact ((G.flatEquiv_def _ _).mp hfe₁ s₂).mpr hvs₂
    · rw [← List.append_assoc]; exact (hfe₁.append_right s₂).trans hfe₂
  le_antisymm F₁ F₂ h12 h21 := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
    obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
    obtain ⟨s₁, hus₁, hfe₁⟩ := h12
    obtain ⟨s₂, hvs₂, hfe₂⟩ := h21
    have hlen1 := hfe₁.length_eq hus₁ hv
    have hlen2 := hfe₂.length_eq hvs₂ hu
    simp only [List.length_append] at hlen1 hlen2
    have hs₁ : s₁ = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs₁
    exact (G.toFlat_eq_iff hu hv).mpr (by simpa using hfe₁)

theorem toFlat_le_iff [Finite α] (G : LanguageGreedoid α) {u v : List α} (hu : u ∈ G.words)
    (hv : v ∈ G.words) :
    G.toFlat u hu ≤ G.toFlat v hv ↔ ∃ s : List α, u ++ s ∈ G.words ∧ G.FlatEquiv (u ++ s) v := by
  rfl

theorem toFlat_le_append [Finite α] (G : LanguageGreedoid α) {u s : List α}
    (hus : u ++ s ∈ G.words) : G.toFlat u (G.prefix_closed hus) ≤ G.toFlat (u ++ s) hus :=
  (G.toFlat_le_iff _ _).mpr ⟨s, hus, FlatEquiv.refl G _⟩

/-- Every two basic words are flat-equivalent (their contraction minors contain only `[]`). -/
theorem flatEquiv_of_isBasic (G : LanguageGreedoid α) {u v : List α}
    (hu : G.IsBasic u) (hv : G.IsBasic v) : G.FlatEquiv u v := by
  rw [G.flatEquiv_def]
  intro s
  cases s with
  | nil => simpa using ⟨fun _ ↦ hv.mem, fun _ ↦ hu.mem⟩
  | cons a t =>
    constructor
    · intro h
      have hle := ((G.isBasic_iff).mp hu).2 (u ++ a :: t) h
      simp at hle
    · intro h
      have hle := ((G.isBasic_iff).mp hv).2 (v ++ a :: t) h
      simp at hle

/-- Canonical `BoundedOrder` on `G.Flat`: bottom is `[[]]`, top is the flat of basic words. -/
noncomputable instance instBoundedOrderFlat [Finite α] (G : LanguageGreedoid α) :
    BoundedOrder G.Flat where
  bot := G.toFlat [] G.nil_mem
  bot_le F := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
    exact (G.toFlat_le_iff _ _).mpr ⟨u, by simpa using hu, by simpa using FlatEquiv.refl G u⟩
  top :=
    let w := G.exists_basic.choose
    G.toFlat w G.exists_basic.choose_spec.mem
  le_top F := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
    obtain ⟨s, hbs⟩ := G.exists_extend_basic hu
    exact (G.toFlat_le_iff _ _).mpr
      ⟨s, hbs.mem, G.flatEquiv_of_isBasic hbs G.exists_basic.choose_spec⟩

@[simp]
theorem bot_eq_toFlat_nil [Finite α] (G : LanguageGreedoid α) :
    (⊥ : G.Flat) = G.toFlat [] G.nil_mem := by rfl

theorem top_eq_toFlat_of_isBasic [Finite α] (G : LanguageGreedoid α) {w : List α}
    (hw : G.IsBasic w) : (⊤ : G.Flat) = G.toFlat w hw.mem :=
  (G.toFlat_eq_iff G.exists_basic.choose_spec.mem hw.mem).mpr
    (G.flatEquiv_of_isBasic G.exists_basic.choose_spec hw)

/-- The rank `r(F)` of a flat `F`: the common length of words spanning `F`. -/
def flatRank [Finite α] (G : LanguageGreedoid α) : G.Flat → ℕ :=
  Quotient.lift (fun u ↦ u.val.length) (fun u v h ↦ h.length_eq u.property v.property)

@[simp]
theorem flatRank_toFlat [Finite α] (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words) :
    G.flatRank (G.toFlat u hu) = u.length := by rfl

theorem flatRank_bot [Finite α] (G : LanguageGreedoid α) : G.flatRank ⊥ = 0 := by rfl

theorem flatRank_top [Fintype α] (G : LanguageGreedoid α) : G.flatRank ⊤ = G.greedoidRank := by
  obtain ⟨w, hw⟩ := G.exists_basic
  rw [G.top_eq_toFlat_of_isBasic hw, flatRank_toFlat, hw.length_eq_greedoidRank]

theorem flatRank_mono [Finite α] (G : LanguageGreedoid α) : Monotone G.flatRank := by
  intro F₁ F₂ hle
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
  obtain ⟨s, hus, hfe⟩ := (G.toFlat_le_iff hu hv).mp hle
  have hlen := hfe.length_eq hus hv
  simp only [flatRank_toFlat, ← hlen, List.length_append]
  omega

theorem flatRank_strictMono [Finite α] (G : LanguageGreedoid α) : StrictMono G.flatRank := by
  intro F₁ F₂ hlt
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
  obtain ⟨s, hus, hfe⟩ := (G.toFlat_le_iff hu hv).mp hlt.le
  have hlen := hfe.length_eq hus hv
  simp only [flatRank_toFlat, ← hlen, List.length_append]
  cases s with
  | nil =>
    exfalso
    exact hlt.ne ((G.toFlat_eq_iff hu hv).mpr (by simpa using hfe))
  | cons _ _ => simp

/-- Every finite-alphabet language greedoid has a finite-dimensional flat poset. -/
instance instFiniteDimensionalOrderFlat [Finite α] (G : LanguageGreedoid α) :
    FiniteDimensionalOrder G.Flat := by
  have : Fintype α := Fintype.ofFinite α
  have hbound : ∀ p : LTSeries G.Flat, p.length ≤ Fintype.card α := by
    intro p
    have hstep : ∀ k (hk : k ≤ p.length), k ≤ G.flatRank (p ⟨k, Nat.lt_succ_of_le hk⟩) := by
      intro k
      induction k with
      | zero => intro _; exact Nat.zero_le _
      | succ k ih =>
        intro hk
        have hlt : p ⟨k, by omega⟩ < p ⟨k + 1, by omega⟩ := p.step ⟨k, by omega⟩
        have hr := G.flatRank_strictMono hlt
        have hprev := ih (by omega)
        omega
    have h1 := hstep p.length le_rfl
    obtain ⟨u, hu, hFu⟩ := G.exists_rep_toFlat (p ⟨p.length, Nat.lt_succ_self _⟩)
    rw [← hFu, flatRank_toFlat] at h1
    exact h1.trans (G.length_le_card hu)
  classical
  let m := Nat.findGreatest (fun n ↦ ∃ p : LTSeries G.Flat, p.length = n) (Fintype.card α)
  have hm : ∃ p : LTSeries G.Flat, p.length = m :=
    Nat.findGreatest_spec (P := fun n ↦ ∃ p : LTSeries G.Flat, p.length = n) (m := 0)
      (Nat.zero_le _) ⟨RelSeries.singleton _ ⊥, rfl⟩
  obtain ⟨p₀, hp₀⟩ := hm
  exact ⟨⟨p₀, fun p ↦ hp₀.symm ▸
    Nat.le_findGreatest (P := fun n ↦ ∃ q : LTSeries G.Flat, q.length = n)
      (hbound p) ⟨p, rfl⟩⟩⟩

theorem covBy_iff_le_and_flatRank_eq [Finite α] (G : LanguageGreedoid α) {F₁ F₂ : G.Flat} :
    F₁ ⋖ F₂ ↔ F₁ ≤ F₂ ∧ G.flatRank F₂ = G.flatRank F₁ + 1 := by
  constructor
  · intro hcov
    refine ⟨hcov.le, ?_⟩
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
    obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
    obtain ⟨s, hus, hfe⟩ := (G.toFlat_le_iff hu hv).mp hcov.le
    cases s with
    | nil =>
      exact absurd ((G.toFlat_eq_iff hu hv).mpr (by simpa using hfe)) hcov.ne
    | cons x t =>
      have hux : u ++ [x] ∈ G.words := G.mem_of_prefix ⟨t, by simp⟩ hus
      have hlt1 : G.toFlat u hu < G.toFlat (u ++ [x]) hux := by
        refine lt_of_le_of_ne (G.toFlat_le_append hux) ?_
        intro heq
        have hlen := ((G.toFlat_eq_iff hu hux).mp heq).length_eq hu hux
        simp at hlen
      have hle2 : G.toFlat (u ++ [x]) hux ≤ G.toFlat v hv :=
        (G.toFlat_le_iff hux hv).mpr
          ⟨t, by simpa [List.append_assoc] using hus, by simpa [List.append_assoc] using hfe⟩
      have heq2 : G.toFlat (u ++ [x]) hux = G.toFlat v hv :=
        eq_of_le_of_not_lt hle2 (fun hlt2 ↦ hcov.2 hlt1 hlt2)
      have hlen := ((G.toFlat_eq_iff hux hv).mp heq2).length_eq hux hv
      simpa [flatRank_toFlat] using hlen.symm
  · rintro ⟨hle, hr⟩
    refine ⟨lt_of_le_of_ne hle (fun heq ↦ by rw [heq] at hr; omega), fun F₃ h13 h32 ↦ ?_⟩
    have h1 := G.flatRank_strictMono h13
    have h2 := G.flatRank_strictMono h32
    omega

/-- The set of continuations `Γ(F)` of a flat `F`. -/
noncomputable def flatCont [Fintype α] (G : LanguageGreedoid α) : G.Flat → Finset α :=
  Quotient.lift (fun u ↦ G.cont u.val) (fun _ _ h ↦ h.cont_eq)

@[simp]
theorem flatCont_toFlat [Fintype α] (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words) :
    G.flatCont (G.toFlat u hu) = G.cont u := by rfl

/-- The flat support `κ(F) = ⋃ {w.toFinset | [w] = F}` of a flat `F`. -/
noncomputable def flatKappa [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) : Finset α :=
  @Finset.filter α (fun x ↦ ∃ (w : List α) (hw : w ∈ G.words), G.toFlat w hw = F ∧ x ∈ w)
    (Classical.decPred _) Finset.univ

theorem mem_flatKappa_iff [Fintype α] (G : LanguageGreedoid α) {F : G.Flat} {x : α} :
    x ∈ G.flatKappa F ↔ ∃ (w : List α) (hw : w ∈ G.words), G.toFlat w hw = F ∧ x ∈ w := by
  simp [flatKappa]

theorem toFinset_subset_flatKappa [Fintype α] (G : LanguageGreedoid α) {u : List α}
    (hu : u ∈ G.words) : u.toFinset ⊆ G.flatKappa (G.toFlat u hu) := by
  intro x hx
  exact (G.mem_flatKappa_iff).mpr ⟨u, hu, rfl, List.mem_toFinset.mp hx⟩

theorem isPartialAlphabet_flatKappa [Fintype α] (G : LanguageGreedoid α) (F : G.Flat) :
    G.IsPartialAlphabet (G.flatKappa F) := by
  rw [G.isPartialAlphabet_def]
  intro x hx
  obtain ⟨w, hw, hF, hxw⟩ := (G.mem_flatKappa_iff).mp hx
  exact ⟨w, hw, hF ▸ G.toFinset_subset_flatKappa hw, hxw⟩

theorem flatKappa_bot [Fintype α] (G : LanguageGreedoid α) : G.flatKappa ⊥ = ∅ := by
  ext x
  simp only [mem_flatKappa_iff, Finset.notMem_empty, iff_false]
  rintro ⟨w, hw, hF, hxw⟩
  have hlen := ((G.toFlat_eq_iff hw G.nil_mem).mp hF).length_eq hw G.nil_mem
  have hw0 : w = [] := List.eq_nil_of_length_eq_zero hlen
  subst hw0
  exact List.not_mem_nil hxw

theorem flatKappa_top_eq_univ [Fintype α] (G : LanguageGreedoid α) (hN : G.IsNormal) :
    G.flatKappa ⊤ = Finset.univ := by
  ext x
  simp only [mem_flatKappa_iff, Finset.mem_univ, iff_true]
  obtain ⟨w, hw, hxw⟩ := (G.isNormal_iff).mp hN x
  obtain ⟨s, hbs⟩ := G.exists_extend_basic hw
  exact ⟨w ++ s, hbs.mem, (G.top_eq_toFlat_of_isBasic hbs).symm, List.mem_append_left _ hxw⟩

/-- The contraction minor `G / F` associated with a flat `F` (independent of representative). -/
noncomputable def flatMinor (G : LanguageGreedoid α) (F : G.Flat) : LanguageGreedoid α :=
  let rep := (G.exists_rep_toFlat F).choose
  let hrep := (G.exists_rep_toFlat F).choose_spec.choose
  G.contract rep hrep

theorem mem_flatMinor_iff (G : LanguageGreedoid α) {u : List α} (hu : u ∈ G.words) {s : List α} :
    s ∈ (G.flatMinor (G.toFlat u hu)).words ↔ u ++ s ∈ G.words := by
  let rep := (G.exists_rep_toFlat (G.toFlat u hu)).choose
  let hrep := (G.exists_rep_toFlat (G.toFlat u hu)).choose_spec.choose
  have heq : G.toFlat rep hrep = G.toFlat u hu :=
    (G.exists_rep_toFlat (G.toFlat u hu)).choose_spec.choose_spec
  rw [flatMinor, G.mem_contract_iff]
  exact (G.flatEquiv_def _ _).mp ((G.toFlat_eq_iff hrep hu).mp heq) s

/-- The principal-filter quotient `F / F' = {s ∈ G/F' | ∀ u ∈ F', u ++ s ∈ F}`. -/
def flatQuot (G : LanguageGreedoid α) (F F' : G.Flat) : Set (List α) :=
  {s : List α | ∃ (u : List α) (hu : u ∈ G.words), G.toFlat u hu = F' ∧
    ∃ hus : u ++ s ∈ G.words, G.toFlat (u ++ s) hus = F}

theorem mem_flatQuot_iff (G : LanguageGreedoid α) {F F' : G.Flat} {s : List α} :
    s ∈ G.flatQuot F F' ↔
      ∃ (u : List α) (hu : u ∈ G.words), G.toFlat u hu = F' ∧
        ∃ hus : u ++ s ∈ G.words, G.toFlat (u ++ s) hus = F := by rfl

theorem mem_flatQuot_iff_forall (G : LanguageGreedoid α) {F F' : G.Flat} {s : List α} :
    s ∈ G.flatQuot F F' ↔
      ∀ (u : List α) (hu : u ∈ G.words), G.toFlat u hu = F' →
        ∃ hus : u ++ s ∈ G.words, G.toFlat (u ++ s) hus = F := by
  constructor
  · rintro ⟨u₀, hu₀, hF₀, hu₀s, hF⟩ u hu hFu
    have hfe : G.FlatEquiv u₀ u := (G.toFlat_eq_iff hu₀ hu).mp (hF₀.trans hFu.symm)
    have hus : u ++ s ∈ G.words := ((G.flatEquiv_def _ _).mp hfe s).mp hu₀s
    refine ⟨hus, ?_⟩
    rw [← hF]
    exact (G.toFlat_eq_iff hus hu₀s).mpr (hfe.symm.append_right s)
  · intro hall
    obtain ⟨u, hu, hFu⟩ := G.exists_rep_toFlat F'
    obtain ⟨hus, hF⟩ := hall u hu hFu
    exact ⟨u, hu, hFu, hus, hF⟩

theorem flatQuot_subset_flatMinor (G : LanguageGreedoid α) {F F' : G.Flat} {s : List α}
    (hs : s ∈ G.flatQuot F F') : s ∈ (G.flatMinor F').words := by
  obtain ⟨u, hu, rfl, hus, -⟩ := hs
  exact (G.mem_flatMinor_iff hu).mpr hus

theorem flatQuot_length_eq [Finite α] (G : LanguageGreedoid α) {F F' : G.Flat} {s : List α}
    (hs : s ∈ G.flatQuot F F') : s.length + G.flatRank F' = G.flatRank F := by
  obtain ⟨u, hu, rfl, hus, rfl⟩ := hs
  simp [flatRank_toFlat, List.length_append, add_comm]

/-! ### Interval Greedoid Cospanning Theorem and Flat Lattice -/

namespace IsInterval

/-- In an interval greedoid, words with the same continuations have the same length. -/
private theorem length_eq_of_cont_eq [Fintype α] {G : LanguageGreedoid α}
    {u v : List α} (hu : u ∈ G.words) (hv : v ∈ G.words) (hcont : G.cont u = G.cont v) :
    u.length = v.length := by
  apply le_antisymm
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hxu, -, hvx⟩ := G.exchange_notMem hu hv hlt
    have hx : x ∈ G.cont u := hcont ▸ (G.mem_cont_iff).mpr hvx
    exact G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hx) hxu
  · by_contra hlt
    push Not at hlt
    obtain ⟨x, hxv, -, hux⟩ := G.exchange_notMem hv hu hlt
    have hx : x ∈ G.cont v := hcont.symm ▸ (G.mem_cont_iff).mpr hux
    exact G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hx) hxv

private theorem cont_append_singleton_eq [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {u v : List α} (hu : u ∈ G.words) (hv : v ∈ G.words)
    (hcont : G.cont u = G.cont v) {x : α} (hux : u ++ [x] ∈ G.words) :
    G.cont (u ++ [x]) = G.cont (v ++ [x]) := by
  have hvx : v ++ [x] ∈ G.words := (G.mem_cont_iff).mp (hcont ▸ (G.mem_cont_iff).mpr hux)
  have hlen : u.length = v.length := length_eq_of_cont_eq hu hv hcont
  have hsub : ∀ {a b : List α}, a ∈ G.words → b ∈ G.words → G.cont a = G.cont b →
      a.length = b.length → a ++ [x] ∈ G.words → b ++ [x] ∈ G.words →
      G.cont (a ++ [x]) ⊆ G.cont (b ++ [x]) := by
    intro a b _ha hb hcab _hlab _hax _hbx y hy
    rw [G.mem_cont_iff] at hy ⊢
    have haxy : a ++ [x, y] ∈ G.words := by simpa [List.append_assoc] using hy
    have hlt : b.length < (a ++ [x, y]).length := by simp; omega
    obtain ⟨w', hw'sub, hw'len, hbw'⟩ := (G.isInterval_def).mp hI hb haxy hlt
    have hw'_len2 : 2 ≤ w'.length := by simp at hw'len; omega
    cases hw' : w' with
    | nil => simp [hw'] at hw'_len2
    | cons c cs =>
      subst hw'
      have hbc : b ++ [c] ∈ G.words := G.mem_of_prefix ⟨cs, by simp⟩ hbw'
      have hac : a ++ [c] ∈ G.words := (G.mem_cont_iff).mp (hcab.symm ▸ (G.mem_cont_iff).mpr hbc)
      have hc_not_a : c ∉ a := G.notMem_of_append_singleton_mem hac
      have h_sub_xy : ∀ l : List α, c ∉ l → (c :: cs).Sublist (l ++ [x, y]) →
          (c :: cs).Sublist [x, y] := by
        intro l
        induction l with
        | nil => intro _ h; simpa using h
        | cons d ds ih =>
          intro hnot h
          rw [List.cons_append] at h
          cases h with
          | cons _ h' => exact ih (fun hm ↦ hnot (List.mem_cons_of_mem d hm)) h'
          | cons_cons _ _ => exact absurd List.mem_cons_self hnot
      have hsubxy := h_sub_xy a hc_not_a hw'sub
      have hlen_le := hsubxy.length_le
      have heq_xy : c :: cs = [x, y] := List.Sublist.eq_of_length hsubxy
        (by simp at hw'_len2 hlen_le ⊢; omega)
      rw [heq_xy] at hbw'
      simpa [List.append_assoc] using hbw'
  exact Finset.Subset.antisymm (hsub hu hv hcont hlen hux hvx)
    (hsub hv hu hcont.symm hlen.symm hvx hux)

/-- **Cospanning Theorem**: In an interval greedoid, two feasible words are flat-equivalent if
and only if they have the same set of continuations. -/
theorem flatEquiv_iff_cont_eq [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {u v : List α} (hu : u ∈ G.words) (hv : v ∈ G.words) :
    G.FlatEquiv u v ↔ G.cont u = G.cont v := by
  refine ⟨FlatEquiv.cont_eq, fun hcont ↦ (G.flatEquiv_def _ _).mpr fun s ↦ ?_⟩
  induction s generalizing u v with
  | nil => simpa using ⟨fun _ ↦ hv, fun _ ↦ hu⟩
  | cons x t ih =>
    have h1 : ∀ w : List α, w ++ (x :: t) = (w ++ [x]) ++ t := fun w ↦ by simp
    rw [h1 u, h1 v]
    constructor
    · intro huxt
      have hux : u ++ [x] ∈ G.words := G.prefix_closed huxt
      have hvx : v ++ [x] ∈ G.words := (G.mem_cont_iff).mp (hcont ▸ (G.mem_cont_iff).mpr hux)
      exact (ih hux hvx (hI.cont_append_singleton_eq hu hv hcont hux)).mp huxt
    · intro hvxt
      have hvx : v ++ [x] ∈ G.words := G.prefix_closed hvxt
      have hux : u ++ [x] ∈ G.words := (G.mem_cont_iff).mp (hcont.symm ▸ (G.mem_cont_iff).mpr hvx)
      exact (ih hux hvx (hI.cont_append_singleton_eq hu hv hcont hux)).mpr hvxt

/-- In an interval greedoid, `G.Flat` is finite (since `flatCont` is injective on `G.Flat`). -/
@[instance_reducible]
noncomputable def fintypeFlat [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Fintype G.Flat := by
  have hinj : Function.Injective G.flatCont := by
    intro F₁ F₂ heq
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
    obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
    exact (G.toFlat_eq_iff hu hv).mpr ((hI.flatEquiv_iff_cont_eq hu hv).mpr heq)
  exact Fintype.ofInjective G.flatCont hinj

/-- Core characterization of the flat partial order in an interval greedoid: if `w` is feasible
and disjoint from `G.cont u`, then `[w] ≤ [u]`. -/
theorem toFlat_le_of_disjoint_cont [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {u w : List α} (hu : u ∈ G.words) (hw : w ∈ G.words) (hdisj : Disjoint w.toFinset (G.cont u)) :
    G.toFlat w hw ≤ G.toFlat u hu := by
  have hle : w.length ≤ u.length := by
    by_contra hlt
    push Not at hlt
    obtain ⟨x, hxw, -, hux⟩ := G.exchange_notMem hw hu hlt
    exact Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr hxw) ((G.mem_cont_iff).mpr hux)
  obtain ⟨s, hs, hws, hlen⟩ := G.exists_append_of_length_le hu hw hle
  refine (G.toFlat_le_iff hw hu).mpr ⟨s, hws, (hI.flatEquiv_iff_cont_eq hws hu).mpr ?_⟩
  have hsub1 : G.cont (w ++ s) ⊆ G.cont u := by
    intro z hz
    have hwsz : (w ++ s) ++ [z] ∈ G.words := (G.mem_cont_iff).mp hz
    have hlt : u.length < ((w ++ s) ++ [z]).length := by
      rw [List.length_append, hlen]; simp
    obtain ⟨a, ha, hau, hua⟩ := G.exchange_notMem hwsz hu hlt
    simp only [List.mem_append, List.mem_singleton] at ha
    rcases ha with (haw | has) | rfl
    · exact absurd ((G.mem_cont_iff).mpr hua)
        (Finset.disjoint_left.mp hdisj (List.mem_toFinset.mpr haw))
    · exact absurd
        (List.mem_toFinset.mp (Finset.mem_sdiff.mp (hs (List.mem_toFinset.mpr has))).1) hau
    · exact (G.mem_cont_iff).mpr hua
  apply Finset.Subset.antisymm hsub1
  intro z hz
  have huz : u ++ [z] ∈ G.words := (G.mem_cont_iff).mp hz
  have hlt : (w ++ s).length < (u ++ [z]).length := by rw [hlen]; simp
  obtain ⟨a, ha, -, hwsa⟩ := G.exchange_notMem huz hws hlt
  simp only [List.mem_append, List.mem_singleton] at ha
  rcases ha with hau | rfl
  · have ha_cont_u : a ∈ G.cont u := hsub1 ((G.mem_cont_iff).mpr hwsa)
    exact absurd hau (G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp ha_cont_u))
  · exact (G.mem_cont_iff).mpr hwsa

/-- Conversely, if `[w] ≤ [u]` then `w.toFinset` is disjoint from `G.cont u`. -/
theorem disjoint_cont_of_toFlat_le [Fintype α] {G : LanguageGreedoid α}
    {u w : List α} (hu : u ∈ G.words) (hw : w ∈ G.words) (hle : G.toFlat w hw ≤ G.toFlat u hu) :
    Disjoint w.toFinset (G.cont u) := by
  obtain ⟨s, _, hfe⟩ := (G.toFlat_le_iff hw hu).mp hle
  rw [Finset.disjoint_left]
  intro x hxw hxu
  have hxws : x ∈ G.cont (w ++ s) := hfe.cont_eq.symm ▸ hxu
  exact G.notMem_of_append_singleton_mem ((G.mem_cont_iff).mp hxws)
    (List.mem_append_left s (List.mem_toFinset.mp hxw))

/-- In an interval greedoid, `G.flatKappa [u] = G.kernelClosure u.toFinset`. -/
theorem flatKappa_toFlat_eq_kernelClosure [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {u : List α} (hu : u ∈ G.words) : G.flatKappa (G.toFlat u hu) = G.kernelClosure u.toFinset := by
  ext x
  rw [G.mem_flatKappa_iff, G.mem_kernelClosure_iff]
  constructor
  · rintro ⟨w, hw, hF, hxw⟩
    refine ⟨w, hw, fun y hy ↦ (G.mem_rankClosure_toFinset_iff hu y).mpr ?_, hxw⟩
    have hle : G.toFlat w hw ≤ G.toFlat u hu := hF.le
    exact Finset.disjoint_left.mp (disjoint_cont_of_toFlat_le hu hw hle) hy
  · rintro ⟨w, hw, hsub, hxw⟩
    have hdisj : Disjoint w.toFinset (G.cont u) := by
      rw [Finset.disjoint_left]
      intro y hy
      exact (G.mem_rankClosure_toFinset_iff hu y).mp (hsub hy)
    obtain ⟨s, hws, hfe⟩ := (G.toFlat_le_iff hw hu).mp (hI.toFlat_le_of_disjoint_cont hu hw hdisj)
    exact ⟨w ++ s, hws, (G.toFlat_eq_iff hws hu).mpr hfe, List.mem_append_left s hxw⟩

theorem flatKappa_disjoint_flatCont [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F : G.Flat) : Disjoint (G.flatKappa F) (G.flatCont F) := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  rw [hI.flatKappa_toFlat_eq_kernelClosure hu, flatCont_toFlat, Finset.disjoint_left]
  intro x hx
  exact (G.mem_rankClosure_toFinset_iff hu x).mp (G.kernelClosure_subset_rankClosure u.toFinset hx)

/-- Order-embedding property of `flatKappa`: `F₁ ≤ F₂ ↔ κ(F₁) ⊆ κ(F₂)`. -/
theorem flat_le_iff_flatKappa_subset [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {F₁ F₂ : G.Flat} : F₁ ≤ F₂ ↔ G.flatKappa F₁ ⊆ G.flatKappa F₂ := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
  constructor
  · intro hle x hx
    obtain ⟨w, hw, hFw, hxw⟩ := (G.mem_flatKappa_iff).mp hx
    obtain ⟨s, hws, hfe⟩ := (G.toFlat_le_iff hw hv).mp (hFw.le.trans hle)
    exact (G.mem_flatKappa_iff).mpr ⟨w ++ s, hws, (G.toFlat_eq_iff hws hv).mpr hfe,
      List.mem_append_left s hxw⟩
  · intro hsub
    have hdisj : Disjoint u.toFinset (G.cont v) :=
      Finset.disjoint_of_subset_left ((G.toFinset_subset_flatKappa hu).trans hsub)
        (hI.flatKappa_disjoint_flatCont (G.toFlat v hv))
    exact hI.toFlat_le_of_disjoint_cont hv hu hdisj

theorem flatKappa_injective [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Function.Injective G.flatKappa := by
  intro F₁ F₂ heq
  exact le_antisymm ((hI.flat_le_iff_flatKappa_subset).mpr heq.le)
    ((hI.flat_le_iff_flatKappa_subset).mpr heq.ge)

theorem toFlat_le_of_support_subset_flatKappa [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) {w : List α} (hw : w ∈ G.words) {F : G.Flat}
    (hsub : w.toFinset ⊆ G.flatKappa F) : G.toFlat w hw ≤ F := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  exact hI.toFlat_le_of_disjoint_cont hu hw
    (Finset.disjoint_of_subset_left hsub (hI.flatKappa_disjoint_flatCont (G.toFlat u hu)))

theorem rank_flatKappa [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) (F : G.Flat) :
    G.rank (G.flatKappa F) = G.flatRank F := by
  obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
  apply le_antisymm
  · rw [G.rank_le_iff]
    intro w hw hsub
    have hle := hI.toFlat_le_of_support_subset_flatKappa hw hsub
    exact G.flatRank_mono hle
  · exact G.length_le_rank hu (G.toFinset_subset_flatKappa hu)

/-- The inverse kernel closure `κ⁻¹(X)`: the unique flat spanned by a maximum-length feasible
word supported in `X`. -/
noncomputable def kappaInv [Fintype α] {G : LanguageGreedoid α} (_hI : G.IsInterval)
    (X : Finset α) : G.Flat :=
  let w := (G.exists_word_length_eq_rank X).choose
  let hw := (G.exists_word_length_eq_rank X).choose_spec.1
  G.toFlat w hw

theorem toFlat_le_kappaInv [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {X : Finset α} {w : List α} (hw : w ∈ G.words) (hsub : w.toFinset ⊆ X) :
    G.toFlat w hw ≤ hI.kappaInv X := by
  let w₀ := (G.exists_word_length_eq_rank X).choose
  have hw₀ : w₀ ∈ G.words := (G.exists_word_length_eq_rank X).choose_spec.1
  have hsub₀ : w₀.toFinset ⊆ X := (G.exists_word_length_eq_rank X).choose_spec.2.1
  have hlen₀ : w₀.length = G.rank X := (G.exists_word_length_eq_rank X).choose_spec.2.2
  have hdisj : Disjoint w.toFinset (G.cont w₀) := by
    rw [Finset.disjoint_left]
    intro x hxw hxc
    have hw₀x : w₀ ++ [x] ∈ G.words := (G.mem_cont_iff).mp hxc
    have hsubx : (w₀ ++ [x]).toFinset ⊆ X := by
      intro z hz
      simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
        Finset.mem_insert, Finset.notMem_empty, or_false] at hz
      rcases hz with hz₀ | rfl
      · exact hsub₀ hz₀
      · exact hsub hxw
    have hle := G.length_le_rank hw₀x hsubx
    simp only [List.length_append, List.length_singleton] at hle
    omega
  exact hI.toFlat_le_of_disjoint_cont hw₀ hw hdisj

theorem kappaInv_le_iff [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    {X : Finset α} {F : G.Flat} :
    hI.kappaInv X ≤ F ↔ ∀ (w : List α) (hw : w ∈ G.words), w.toFinset ⊆ X → G.toFlat w hw ≤ F := by
  constructor
  · intro hle w hw hsub
    exact (hI.toFlat_le_kappaInv hw hsub).trans hle
  · intro hall
    let w₀ := (G.exists_word_length_eq_rank X).choose
    exact hall w₀ (G.exists_word_length_eq_rank X).choose_spec.1
      (G.exists_word_length_eq_rank X).choose_spec.2.1

theorem kappaInv_mono [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Monotone hI.kappaInv := by
  intro X Y hXY
  rw [hI.kappaInv_le_iff]
  intro w hw hsub
  exact hI.toFlat_le_kappaInv hw (hsub.trans hXY)

@[simp]
theorem kappaInv_flatKappa [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) (F : G.Flat) :
    hI.kappaInv (G.flatKappa F) = F := by
  apply le_antisymm
  · rw [hI.kappaInv_le_iff]
    intro w hw hsub
    exact hI.toFlat_le_of_support_subset_flatKappa hw hsub
  · obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
    exact hI.toFlat_le_kappaInv hu (G.toFinset_subset_flatKappa hu)

theorem flatRank_kappaInv [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) (X : Finset α) :
    G.flatRank (hI.kappaInv X) = G.rank X :=
  (G.exists_word_length_eq_rank X).choose_spec.2.2

theorem flatKappa_kappaInv_eq_kernelClosure [Fintype α] {G : LanguageGreedoid α}
    (hI : G.IsInterval) (X : Finset α) :
    G.flatKappa (hI.kappaInv X) = G.kernelClosure X := by
  let w₀ := (G.exists_word_length_eq_rank X).choose
  have hw₀ : w₀ ∈ G.words := (G.exists_word_length_eq_rank X).choose_spec.1
  have hsub₀ : w₀.toFinset ⊆ X := (G.exists_word_length_eq_rank X).choose_spec.2.1
  have hlen₀ : w₀.length = G.rank X := (G.exists_word_length_eq_rank X).choose_spec.2.2
  have hrc : G.rankClosure w₀.toFinset = G.rankClosure X := by
    ext y
    rw [G.mem_rankClosure_iff, G.mem_rankClosure_iff, G.rank_toFinset hw₀, hlen₀]
    constructor
    · intro h
      apply le_antisymm _ (G.rank_mono (Finset.subset_insert y X))
      rw [G.rank_le_iff]
      intro v hv hsubv
      by_contra hlt
      push Not at hlt
      have hlt' : w₀.length < v.length := hlen₀.symm ▸ hlt
      obtain ⟨z, hzv, -, hw₀z⟩ := G.exchange_notMem hv hw₀ hlt'
      have hz := hsubv (List.mem_toFinset.mpr hzv)
      rw [Finset.mem_insert] at hz
      rcases hz with rfl | hzX
      · have hle := G.length_le_rank (X := insert z w₀.toFinset) hw₀z (by
          intro a ha
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
            Finset.mem_insert, Finset.notMem_empty, or_false] at ha
          rcases ha with ha₀ | rfl
          · exact Finset.mem_insert_of_mem ha₀
          · exact Finset.mem_insert_self _ _)
        simp only [List.length_append, List.length_singleton] at hle
        omega
      · have hle := G.length_le_rank (X := X) hw₀z (by
          intro a ha
          simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
            Finset.mem_insert, Finset.notMem_empty, or_false] at ha
          rcases ha with ha₀ | rfl
          · exact hsub₀ ha₀
          · exact hzX)
        simp only [List.length_append, List.length_singleton] at hle
        omega
    · intro h
      have hge : G.rank X ≤ G.rank (insert y w₀.toFinset) := by
        rw [← hlen₀, ← G.rank_toFinset hw₀]
        exact G.rank_mono (Finset.subset_insert y w₀.toFinset)
      apply le_antisymm _ hge
      rw [← h]
      exact G.rank_mono (Finset.insert_subset_insert y hsub₀)
  change G.flatKappa (G.toFlat w₀ hw₀) = G.kernelClosure X
  rw [hI.flatKappa_toFlat_eq_kernelClosure hw₀]
  ext z
  rw [G.mem_kernelClosure_iff, G.mem_kernelClosure_iff, hrc]

theorem kernelClosure_mono [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Monotone G.kernelClosure := by
  intro X Y hXY
  rw [← hI.flatKappa_kappaInv_eq_kernelClosure X, ← hI.flatKappa_kappaInv_eq_kernelClosure Y]
  exact (hI.flat_le_iff_flatKappa_subset).mp (hI.kappaInv_mono hXY)

/-- Binary join in the flat lattice of an interval greedoid. -/
noncomputable def flatSup [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : G.Flat :=
  hI.kappaInv (G.flatKappa F₁ ∪ G.flatKappa F₂)

/-- Binary meet in the flat lattice of an interval greedoid. -/
noncomputable def flatInf [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) : G.Flat :=
  hI.kappaInv (G.flatKappa F₁ ∩ G.flatKappa F₂)

/-- The canonical `Lattice` structure on `G.Flat` for an interval greedoid. -/
@[instance_reducible]
noncomputable def flatLattice [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    Lattice G.Flat where
  sup := hI.flatSup
  le_sup_left F₁ F₂ := by
    have h := hI.kappaInv_mono
      (Finset.subset_union_left (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
    rwa [hI.kappaInv_flatKappa] at h
  le_sup_right F₁ F₂ := by
    have h := hI.kappaInv_mono
      (Finset.subset_union_right (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
    rwa [hI.kappaInv_flatKappa] at h
  sup_le F₁ F₂ F₃ h13 h23 := by
    rw [flatSup, hI.kappaInv_le_iff]
    intro w hw hsub
    exact hI.toFlat_le_of_support_subset_flatKappa hw
      (hsub.trans (Finset.union_subset ((hI.flat_le_iff_flatKappa_subset).mp h13)
        ((hI.flat_le_iff_flatKappa_subset).mp h23)))
  inf := hI.flatInf
  inf_le_left F₁ F₂ := by
    have h := hI.kappaInv_mono
      (Finset.inter_subset_left (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
    rwa [hI.kappaInv_flatKappa] at h
  inf_le_right F₁ F₂ := by
    have h := hI.kappaInv_mono
      (Finset.inter_subset_right (s₁ := G.flatKappa F₁) (s₂ := G.flatKappa F₂))
    rwa [hI.kappaInv_flatKappa] at h
  le_inf F₁ F₂ F₃ h12 h13 := by
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F₁
    exact hI.toFlat_le_kappaInv hu (Finset.subset_inter
      ((G.toFinset_subset_flatKappa hu).trans ((hI.flat_le_iff_flatKappa_subset).mp h12))
      ((G.toFinset_subset_flatKappa hu).trans ((hI.flat_le_iff_flatKappa_subset).mp h13)))

theorem flatKappa_flatSup [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) :
    G.flatKappa (hI.flatSup F₁ F₂) = G.kernelClosure (G.flatKappa F₁ ∪ G.flatKappa F₂) :=
  hI.flatKappa_kappaInv_eq_kernelClosure _

theorem flatKappa_flatInf [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) :
    G.flatKappa (hI.flatInf F₁ F₂) = G.kernelClosure (G.flatKappa F₁ ∩ G.flatKappa F₂) :=
  hI.flatKappa_kappaInv_eq_kernelClosure _

/-- The flat lattice of an interval greedoid is upper semimodular (`IsUpperModularLattice`). -/
theorem isUpperModularLattice_flat [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    @IsUpperModularLattice G.Flat hI.flatLattice := by
  let : Lattice G.Flat := hI.flatLattice
  refine ⟨fun {F₁ F₂} hcov ↦ ?_⟩
  rw [G.covBy_iff_le_and_flatRank_eq] at hcov ⊢
  obtain ⟨u, hu, hFu⟩ := G.exists_rep_toFlat (F₁ ⊓ F₂)
  obtain ⟨v₁, hv₁, hFv₁⟩ := G.exists_rep_toFlat F₁
  have hle1 : G.toFlat u hu ≤ G.toFlat v₁ hv₁ := by rw [hFu, hFv₁]; exact hcov.1
  obtain ⟨s₁, hus₁, hfe₁⟩ := (G.toFlat_le_iff hu hv₁).mp hle1
  have hs₁_len : s₁.length = 1 := by
    have hlen := hfe₁.length_eq hus₁ hv₁
    have hr := hcov.2
    rw [← hFu, ← hFv₁, flatRank_toFlat, flatRank_toFlat] at hr
    simp only [List.length_append] at hlen
    omega
  obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs₁_len
  have hF₁_eq : F₁ = G.toFlat (u ++ [x]) hus₁ := by
    rw [← hFv₁]; exact ((G.toFlat_eq_iff hus₁ hv₁).mpr hfe₁).symm
  have hle_sup : F₂ ≤ F₁ ⊔ F₂ := le_sup_right
  have hlt_sup : F₂ < F₁ ⊔ F₂ := by
    refine lt_of_le_of_ne hle_sup (fun heq ↦ ?_)
    have h12 : F₁ ≤ F₂ := le_sup_left.trans heq.symm.le
    have h1inf : F₁ ≤ F₁ ⊓ F₂ := le_inf le_rfl h12
    have := G.flatRank_mono h1inf
    omega
  have hsup_eq : F₁ ⊔ F₂ = hI.kappaInv (insert x (G.flatKappa F₂)) := by
    apply le_antisymm
    · refine sup_le ?_ ?_
      · rw [hF₁_eq]
        refine hI.toFlat_le_kappaInv hus₁ ?_
        intro z hz
        simp only [List.toFinset_append, List.toFinset_cons, List.toFinset_nil, Finset.mem_union,
          Finset.mem_insert, Finset.notMem_empty, or_false] at hz
        rcases hz with hzu | rfl
        · exact Finset.mem_insert_of_mem
            (((hI.flat_le_iff_flatKappa_subset).mp (hFu.symm ▸ inf_le_right))
              (G.toFinset_subset_flatKappa hu hzu))
        · exact Finset.mem_insert_self _ _
      · have h := hI.kappaInv_mono (Finset.subset_insert x (G.flatKappa F₂))
        rwa [hI.kappaInv_flatKappa] at h
    · rw [hI.kappaInv_le_iff]
      intro w hw hsub
      apply hI.toFlat_le_of_support_subset_flatKappa hw
      refine hsub.trans
        (Finset.insert_subset ?_ ((hI.flat_le_iff_flatKappa_subset).mp le_sup_right))
      exact ((hI.flat_le_iff_flatKappa_subset).mp le_sup_left)
        (hF₁_eq ▸ G.toFinset_subset_flatKappa hus₁ (by simp))
  refine ⟨hle_sup, le_antisymm ?_ (G.flatRank_strictMono hlt_sup)⟩
  rw [hsup_eq, hI.flatRank_kappaInv, G.rank_le_iff]
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F₂
  intro w hw hsub
  by_contra hgt
  push Not at hgt
  have hlt1 : v.length < w.length := by rw [flatRank_toFlat] at hgt; omega
  obtain ⟨a₁, ha₁w, -, hva₁⟩ := G.exchange_notMem hw hv hlt1
  have ha₁_not_k : a₁ ∉ G.flatKappa (G.toFlat v hv) :=
    Finset.disjoint_right.mp (hI.flatKappa_disjoint_flatCont (G.toFlat v hv))
      ((G.mem_cont_iff).mpr hva₁)
  have ha₁_eq : a₁ = x := by
    have hmem := hsub (List.mem_toFinset.mpr ha₁w)
    rw [Finset.mem_insert] at hmem
    exact hmem.resolve_right ha₁_not_k
  rw [ha₁_eq] at hva₁
  have hlt2 : (v ++ [x]).length < w.length := by rw [flatRank_toFlat] at hgt; simp; omega
  obtain ⟨a₂, ha₂w, ha₂_not, hva₂⟩ := G.exchange_notMem hw hva₁ hlt2
  have ha₂_in : a₂ ∈ G.flatKappa (G.toFlat v hv) := by
    have hmem := hsub (List.mem_toFinset.mpr ha₂w)
    rw [Finset.mem_insert] at hmem
    exact hmem.resolve_left (fun h ↦ ha₂_not (by simp [h]))
  have ha₂_in' : a₂ ∈ G.flatKappa (G.toFlat (v ++ [x]) hva₁) :=
    (hI.flat_le_iff_flatKappa_subset).mp (G.toFlat_le_append hva₁) ha₂_in
  exact Finset.disjoint_left.mp (hI.flatKappa_disjoint_flatCont (G.toFlat (v ++ [x]) hva₁))
    ha₂_in' ((G.mem_cont_iff).mpr hva₂)

/-- The flat rank grades `G.Flat` and agrees with `PaperLib.Order.rank`. -/
theorem flatRank_eq_orderRank [Finite α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F : G.Flat) : G.flatRank F = PaperLib.Order.rank F := by
  have : Fintype α := Fintype.ofFinite α
  let : Lattice G.Flat := hI.flatLattice
  let : IsUpperModularLattice G.Flat := hI.isUpperModularLattice_flat
  induction hn : G.flatRank F generalizing F with
  | zero =>
    have hbot : F = ⊥ := by
      by_contra hne
      have hgt : 0 < G.flatRank F := G.flatRank_strictMono (bot_lt_iff_ne_bot.mpr hne)
      omega
    subst hbot
    exact PaperLib.Order.rank_bot.symm
  | succ k ih =>
    obtain ⟨u, hu, rfl⟩ := G.exists_rep_toFlat F
    have hne : u ≠ [] := fun h ↦ by simp [h] at hn
    cases u using List.reverseRecOn with
    | nil => exact absurd rfl hne
    | append_singleton u₀ x =>
      have hu₀ : u₀ ∈ G.words := G.prefix_closed hu
      have hcov : G.toFlat u₀ hu₀ ⋖ G.toFlat (u₀ ++ [x]) hu := by
        rw [G.covBy_iff_le_and_flatRank_eq]
        exact ⟨G.toFlat_le_append hu, by simp⟩
      have hstep := (PaperLib.Order.covBy_iff_le_and_rank_eq_add_one.mp hcov).2
      have hk : G.flatRank (G.toFlat u₀ hu₀) = k := by simp at hn ⊢; omega
      have hprev : k = PaperLib.Order.rank (G.toFlat u₀ hu₀) := ih (G.toFlat u₀ hu₀) hk
      omega

/-- Submodularity of `flatRank` on the flat lattice of an interval greedoid. -/
theorem flatRank_submodular [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval)
    (F₁ F₂ : G.Flat) :
    G.flatRank (hI.flatSup F₁ F₂) + G.flatRank (hI.flatInf F₁ F₂) ≤
      G.flatRank F₁ + G.flatRank F₂ := by
  let : Lattice G.Flat := hI.flatLattice
  let : IsUpperModularLattice G.Flat := hI.isUpperModularLattice_flat
  simp only [hI.flatRank_eq_orderRank]
  exact PaperLib.Order.rank_sup_add_rank_inf_le F₁ F₂

/-- Order-isomorphism between `G.Flat` and the subtype of flat supports `{S | ∃ F, κ(F) = S}`. -/
noncomputable def flatKappaOrderIso [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) :
    G.Flat ≃o {S : Finset α // ∃ F : G.Flat, G.flatKappa F = S} where
  toFun F := ⟨G.flatKappa F, ⟨F, rfl⟩⟩
  invFun S := hI.kappaInv S.val
  left_inv F := hI.kappaInv_flatKappa F
  right_inv S := by
    obtain ⟨S, F, rfl⟩ := S
    exact Subtype.ext (congrArg G.flatKappa (hI.kappaInv_flatKappa F))
  map_rel_iff' := hI.flat_le_iff_flatKappa_subset.symm

/-- For every flat `F` of an interval greedoid, the basis rank of `κ(F)` equals `r(F)`. -/
theorem basisRank_flatKappa [Fintype α] {G : LanguageGreedoid α} (hI : G.IsInterval) (F : G.Flat) :
    G.basisRank (G.flatKappa F) = G.flatRank F := by
  apply le_antisymm _ (by rw [← hI.rank_flatKappa F]; exact G.rank_le_basisRank _)
  obtain ⟨w, hw, hcard⟩ := G.exists_basic_card_inter_eq_basisRank (G.flatKappa F)
  rw [← hcard]
  obtain ⟨v, hv, rfl⟩ := G.exists_rep_toFlat F
  rw [flatRank_toFlat]
  by_contra hgt
  push Not at hgt
  have hlt : v.length < w.length := by
    have := Finset.card_le_card (Finset.inter_subset_left (s₁ := w.toFinset)
      (s₂ := G.flatKappa (G.toFlat v hv)))
    rw [← G.length_eq_card_toFinset hw.mem] at this
    omega
  obtain ⟨w', hw'sub, hw'len, hvw'⟩ := (G.isInterval_def).mp hI hv hw.mem hlt
  have hdisj : Disjoint w'.toFinset (G.flatKappa (G.toFlat v hv)) := by
    rw [Finset.disjoint_left]
    intro x hxw' hxk
    obtain ⟨w₁, w₂, rfl⟩ := List.append_of_mem (List.mem_toFinset.mp hxw')
    have hvw₁ : v ++ w₁ ∈ G.words := G.prefix_closed (by simpa [List.append_assoc] using hvw')
    have hvw₁x : (v ++ w₁) ++ [x] ∈ G.words :=
      G.mem_of_prefix ⟨w₂, by simp [List.append_assoc]⟩ hvw'
    have hxk' : x ∈ G.flatKappa (G.toFlat (v ++ w₁) hvw₁) :=
      (hI.flat_le_iff_flatKappa_subset).mp (G.toFlat_le_append hvw₁) hxk
    exact Finset.disjoint_left.mp (hI.flatKappa_disjoint_flatCont (G.toFlat (v ++ w₁) hvw₁))
      hxk' ((G.mem_cont_iff).mpr hvw₁x)
  have hsub_sdiff : w'.toFinset ⊆ w.toFinset \ G.flatKappa (G.toFlat v hv) := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr (hw'sub.subset (List.mem_toFinset.mp hx)),
      Finset.disjoint_left.mp hdisj hx⟩
  have hw'_nd : w'.Nodup := (List.nodup_append.mp (G.nodup hvw')).2.1
  have h1 : w'.length ≤ (w.toFinset \ G.flatKappa (G.toFlat v hv)).card := by
    rw [← List.toFinset_card_of_nodup hw'_nd]
    exact Finset.card_le_card hsub_sdiff
  have h2 : (w.toFinset \ G.flatKappa (G.toFlat v hv)).card +
      (w.toFinset ∩ G.flatKappa (G.toFlat v hv)).card = w.length := by
    rw [Finset.card_sdiff_add_card_inter, ← G.length_eq_card_toFinset hw.mem]
  omega

end IsInterval

end LanguageGreedoid

/-! ### Wild (1993) Lemma 1: Cover-Preserving Order-Embeddings Preserve Joins -/

/-- **Wild (1993), Lemma 1**: Every cover-preserving order-embedding from a finite upper
semimodular lattice `L₁` into a lattice `L₂` preserves binary joins. -/
theorem coverPreserving_orderEmbedding_map_sup {L₁ L₂ : Type*}
    [Lattice L₁] [IsUpperModularLattice L₁] [FiniteDimensionalOrder L₁]
    [Lattice L₂] (f : L₁ ↪o L₂) (hcov : ∀ ⦃x y : L₁⦄, x ⋖ y → f x ⋖ f y)
    (a b : L₁) : f (a ⊔ b) = f a ⊔ f b := by
  have hmain : ∀ n : ℕ, ∀ x y : L₁,
      PaperLib.Order.rank (x ⊔ y) - PaperLib.Order.rank (x ⊓ y) ≤ n →
      f (x ⊔ y) = f x ⊔ f y := by
    intro n
    induction n with
    | zero =>
      intro x y h0
      have hle_rank : PaperLib.Order.rank (x ⊔ y) ≤ PaperLib.Order.rank (x ⊓ y) :=
        Nat.sub_eq_zero_iff_le.mp (Nat.eq_zero_of_le_zero h0)
      have heq : x ⊓ y = x ⊔ y := by
        by_contra hne
        have hlt :=
          PaperLib.Order.rank_strictMono (lt_of_le_of_ne (inf_le_left.trans le_sup_left) hne)
        omega
      have hxy : x = y := le_antisymm
        (le_sup_left.trans (heq.symm ▸ inf_le_right))
        (le_sup_right.trans (heq.symm ▸ inf_le_left))
      subst hxy; simp
    | succ n ih =>
      intro x y hle
      by_cases hxy : x ≤ y
      · rw [sup_eq_right.mpr hxy, sup_eq_right.mpr (f.monotone hxy)]
      by_cases hyx : y ≤ x
      · rw [sup_eq_left.mpr hyx, sup_eq_left.mpr (f.monotone hyx)]
      have hinf_lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left (fun h ↦ hxy (h ▸ inf_le_right))
      obtain ⟨s, hhead, hlast⟩ :=
        PaperLib.IsUpperModularLattice.exists_covBy_series hinf_lt.le
      have hslen : 0 < s.length := by
        by_contra h0
        have hs0 : s.length = 0 := Nat.eq_zero_of_not_pos h0
        have h1 : s.head = s.last := by
          simp only [RelSeries.head, RelSeries.last]
          congr 1; exact Fin.ext (by simp [hs0])
        rw [hhead, hlast] at h1
        exact hinf_lt.ne h1
      let a₁ : L₁ := s ⟨1, Nat.succ_lt_succ hslen⟩
      have hcov_a₁ : x ⊓ y ⋖ a₁ := by
        have h0 : s ⟨0, Nat.zero_lt_succ s.length⟩ = x ⊓ y := hhead
        have hs0 := s.step ⟨0, hslen⟩
        change s ⟨0, Nat.zero_lt_succ s.length⟩ ⋖ a₁ at hs0
        rwa [h0] at hs0
      have ha₁_le_x : a₁ ≤ x := by
        rw [← hlast]
        have hmono : ∀ (k : ℕ) (i j : Fin (s.length + 1)), i.val + k = j.val → s i ≤ s j := by
          intro k
          induction k with
          | zero => intro i j h; exact (Fin.ext (by omega) : i = j) ▸ le_rfl
          | succ k ihk =>
            intro i j h
            let m : Fin (s.length + 1) := ⟨i.val + k, by omega⟩
            have hm : s i ≤ s m := ihk i m rfl
            have hstep : s m ≤ s j := by
              have hs := (s.step ⟨i.val + k, by omega⟩).le
              have hj : (⟨i.val + k + 1, by omega⟩ : Fin (s.length + 1)) = j := Fin.ext (by omega)
              simpa [m, hj] using hs
            exact hm.trans hstep
        exact hmono (s.length - 1) ⟨1, Nat.succ_lt_succ hslen⟩ (Fin.last s.length) (by simp; omega)
      have hinf_eq : a₁ ⊓ y = x ⊓ y :=
        le_antisymm (inf_le_inf_right y ha₁_le_x) (le_inf hcov_a₁.le inf_le_right)
      have hcov_y : y ⋖ a₁ ⊔ y :=
        IsUpperModularLattice.covBy_sup_of_inf_covBy (hinf_eq.symm ▸ hcov_a₁)
      have hcov_fy : f y ⋖ f (a₁ ⊔ y) := hcov hcov_y
      have hfa₁_not_le : ¬ f a₁ ≤ f y := by
        intro hle_f
        have ha₁y : a₁ ≤ y := f.le_iff_le.mp hle_f
        exact hcov_a₁.ne (le_antisymm hcov_a₁.le (le_inf ha₁_le_x ha₁y))
      have hlt_sup_f : f y < f a₁ ⊔ f y :=
        lt_of_le_of_ne le_sup_right (fun h ↦ hfa₁_not_le (le_sup_left.trans h.symm.le))
      have hle_sup_f : f a₁ ⊔ f y ≤ f (a₁ ⊔ y) :=
        sup_le (f.monotone le_sup_left) (f.monotone le_sup_right)
      have hf_a₁y : f (a₁ ⊔ y) = f a₁ ⊔ f y :=
        (eq_of_le_of_not_lt hle_sup_f (fun hlt ↦ hcov_fy.2 hlt_sup_f hlt)).symm
      have hsup_eq : x ⊔ (a₁ ⊔ y) = x ⊔ y := by
        rw [← sup_assoc, sup_eq_left.mpr ha₁_le_x]
      have hinf_ge : a₁ ≤ x ⊓ (a₁ ⊔ y) := le_inf ha₁_le_x le_sup_left
      have hrank_lt : PaperLib.Order.rank (x ⊓ y) < PaperLib.Order.rank (x ⊓ (a₁ ⊔ y)) :=
        lt_of_lt_of_le (PaperLib.Order.rank_strictMono hcov_a₁.lt)
          (PaperLib.Order.rank_mono hinf_ge)
      have hih := ih x (a₁ ⊔ y) (by rw [hsup_eq]; omega)
      rw [hsup_eq, hf_a₁y, ← sup_assoc, sup_eq_left.mpr (f.monotone ha₁_le_x)] at hih
      exact hih
  exact hmain _ a b le_rfl

end Greedoid

end PaperLib
