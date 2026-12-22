module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GraphicalPres
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LogGirthGraph

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring

/-!
# $\mathbb{Z}/2\mathbb{Z}$-Homology Covers of Logarithmic-Girth Bipartite Graphs

Given a finite connected simple bipartite properly `5`-edge-colored graph `Z` of girth `> g`
(`Group.LogGirthBipartiteGraph g`), constructs its universal $\mathbb{Z}/2\mathbb{Z}$-homology
cover `Y = Group.CoverVert Z` as the connected component of `(v₀, 0)` in `Z.V × (E(Z) → Bool)`
where crossing an edge `e ∈ E(Z)` flips coordinate `e`.

## Main declarations

* `Group.BipartiteEdge`: canonical undirected edges of `Z` oriented `false → true`.
* `Group.CoverVert`, `Group.coverAdj`, `Group.coverProj`, `Group.coverDeck`, `Group.coverAct`:
  vertices, adjacency, covering projection, elementary abelian `2`-group of deck transformations,
  and transitive fiberwise deck action.
* `Group.cover_hasNoShortSimpleCycle`: `Y` has girth `> 2 * g`.
* `Group.cover_cut_dist_ge`: distinct edges of `Y` projecting to the same edge `e ∈ E(Z)` have
  endpoint-to-endpoint graph distance at least `g` in `Y`.
* `Group.cover_forest_sep`: **Forest-Separation Lemma** — if the set of cuts separating `a, b ∈ Y`
  is acyclic in `Z`, then there is a walk from `a` to `b` in `Y` of length equal to the number of
  separating cuts.
-/

@[expose] public section

namespace Group

section BipartiteEdgesAndParity

variable {g : ℕ} (Z : LogGirthBipartiteGraph g)

/-- Canonical undirected edges of a bipartite graph `Z`, oriented from `side = false` to
`side = true`. -/
def BipartiteEdge : Type :=
  {p : Z.V × Z.V // Z.side p.1 = false ∧ Z.side p.2 = true ∧ Z.adj p.1 p.2}

instance : Fintype (BipartiteEdge Z) := by
  unfold BipartiteEdge; infer_instance

instance : DecidableEq (BipartiteEdge Z) := by
  unfold BipartiteEdge; infer_instance

/-- The undirected edge of `Z` corresponding to an adjacent pair `(u, v)`. -/
def LogGirthBipartiteGraph.edgeOf {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (u v : Z.V) (h : Z.adj u v) : BipartiteEdge Z :=
  if hu : Z.side u = false then
    ⟨(u, v), hu, by
      have hne := Z.bipartite u v h
      cases hv : Z.side v
      · exact absurd (hu.trans hv.symm) hne
      · rfl, h⟩
  else
    ⟨(v, u), by
      have hne := Z.bipartite u v h
      have hu' : Z.side u = true := Bool.eq_true_of_not_eq_false hu
      cases hv : Z.side v
      · rfl
      · exact absurd (hu'.trans hv.symm) hne,
      Bool.eq_true_of_not_eq_false hu,
      Z.symm u v h⟩

/-- `edgeOf` is symmetric in its two endpoints. -/
theorem LogGirthBipartiteGraph.edgeOf_symm {g : ℕ} (Z : LogGirthBipartiteGraph g)
    {u v : Z.V} (h : Z.adj u v) :
    Z.edgeOf v u (Z.symm u v h) = Z.edgeOf u v h := by
  apply Subtype.ext
  unfold LogGirthBipartiteGraph.edgeOf
  have hne := Z.bipartite u v h
  by_cases h1 : Z.side v = false <;> by_cases h2 : Z.side u = false
  · exact absurd (h2.trans h1.symm) hne
  · simp [h1, h2]
  · simp [h1, h2]
  · have h1' : Z.side v = true := Bool.eq_true_of_not_eq_false h1
    have h2' : Z.side u = true := Bool.eq_true_of_not_eq_false h2
    exact absurd (h2'.trans h1'.symm) hne

/-- The endpoints of `edgeOf u v h` are `{u, v}`. -/
theorem LogGirthBipartiteGraph.edgeOf_val {g : ℕ} (Z : LogGirthBipartiteGraph g)
    {u v : Z.V} (h : Z.adj u v) :
    (Z.edgeOf u v h).val = (u, v) ∨ (Z.edgeOf u v h).val = (v, u) := by
  unfold LogGirthBipartiteGraph.edgeOf
  by_cases hu : Z.side u = false <;> simp [hu]

/-- If two edges have the same `edgeOf` value, their endpoint sets coincide. -/
theorem LogGirthBipartiteGraph.edgeOf_eq_iff {g : ℕ} (Z : LogGirthBipartiteGraph g)
    {u₁ v₁ u₂ v₂ : Z.V} (h₁ : Z.adj u₁ v₁) (h₂ : Z.adj u₂ v₂) :
    Z.edgeOf u₁ v₁ h₁ = Z.edgeOf u₂ v₂ h₂ ↔ (u₁ = u₂ ∧ v₁ = v₂) ∨ (u₁ = v₂ ∧ v₁ = u₂) := by
  constructor
  · intro heq
    have hval := congrArg Subtype.val heq
    rcases Z.edgeOf_val h₁ with h1 | h1 <;> rcases Z.edgeOf_val h₂ with h2 | h2
    · rw [h1, h2] at hval; simp only [Prod.mk.injEq] at hval; exact Or.inl hval
    · rw [h1, h2] at hval; simp only [Prod.mk.injEq] at hval; exact Or.inr hval
    · rw [h1, h2] at hval; simp only [Prod.mk.injEq] at hval; exact Or.inr ⟨hval.2, hval.1⟩
    · rw [h1, h2] at hval; simp only [Prod.mk.injEq] at hval; exact Or.inl ⟨hval.2, hval.1⟩
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · rfl
    · exact (Z.edgeOf_symm h₁).symm

/-- Pointwise XOR of two `Bool`-valued edge indicator vectors. -/
def xorVec (f₁ f₂ : BipartiteEdge Z → Bool) : BipartiteEdge Z → Bool :=
  fun e ↦ xor (f₁ e) (f₂ e)

/-- Unit indicator vector for a single undirected edge `e`. -/
def edgeVec (e : BipartiteEdge Z) : BipartiteEdge Z → Bool :=
  fun e' ↦ decide (e' = e)

/-- `xorVec` is commutative. -/
theorem xorVec_comm (f₁ f₂ : BipartiteEdge Z → Bool) :
    xorVec Z f₁ f₂ = xorVec Z f₂ f₁ := by
  funext e; exact Bool.xor_comm (f₁ e) (f₂ e)

/-- `xorVec` is associative. -/
theorem xorVec_assoc (f₁ f₂ f₃ : BipartiteEdge Z → Bool) :
    xorVec Z (xorVec Z f₁ f₂) f₃ = xorVec Z f₁ (xorVec Z f₂ f₃) := by
  funext e; exact Bool.xor_assoc (f₁ e) (f₂ e) (f₃ e)

/-- `xorVec` with itself cancels to `0`. -/
@[simp] theorem xorVec_self (f : BipartiteEdge Z → Bool) :
    xorVec Z f f = fun _ ↦ false := by
  funext e; exact Bool.xor_self (f e)

/-- Zero is a left identity for `xorVec`. -/
@[simp] theorem xorVec_zero_left (f : BipartiteEdge Z → Bool) :
    xorVec Z (fun _ ↦ false) f = f := by
  funext e; exact Bool.false_xor (f e)

/-- Zero is a right identity for `xorVec`. -/
@[simp] theorem xorVec_zero_right (f : BipartiteEdge Z → Bool) :
    xorVec Z f (fun _ ↦ false) = f := by
  funext e; exact Bool.xor_false (f e)

/-- Mod-2 edge-traversal indicator of a walk `p : Fin (L + 1) → Z.V`. -/
def walkParity : ∀ {L : ℕ} (p : Fin (L + 1) → Z.V), IsGraphWalk Z.adj p →
    BipartiteEdge Z → Bool
  | 0, _, _ => fun _ ↦ false
  | L + 1, p, hp =>
    let p' : Fin (L + 1) → Z.V := fun i ↦ p i.castSucc
    let hp' : IsGraphWalk Z.adj p' := fun i ↦ hp i.castSucc
    let hstep : Z.adj (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) := by
      have h := hp (Fin.last L)
      simpa [Fin.succ_last] using h
    xorVec Z (walkParity p' hp')
      (edgeVec Z (Z.edgeOf (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) hstep))

/-- Restricted adjacency using only edges from a subset `E_sub : Finset (BipartiteEdge Z)`. -/
def subAdj (E_sub : Finset (BipartiteEdge Z)) (u v : Z.V) : Prop :=
  ∃ h : Z.adj u v, Z.edgeOf u v h ∈ E_sub

instance (E_sub : Finset (BipartiteEdge Z)) : DecidableRel (subAdj Z E_sub) :=
  fun u v ↦
    if h : Z.adj u v then
      if he : Z.edgeOf u v h ∈ E_sub then isTrue ⟨h, he⟩
      else isFalse fun ⟨_, h'⟩ ↦ he h'
    else isFalse fun ⟨h', _⟩ ↦ h h'

/-- `subAdj` is symmetric. -/
theorem subAdj_symm (E_sub : Finset (BipartiteEdge Z)) {u v : Z.V}
    (h : subAdj Z E_sub u v) : subAdj Z E_sub v u := by
  rcases h with ⟨hadj, hmem⟩
  exact ⟨Z.symm u v hadj, by rwa [Z.edgeOf_symm hadj]⟩

/-- `subAdj` is irreflexive. -/
theorem subAdj_irrefl (E_sub : Finset (BipartiteEdge Z)) (u : Z.V) :
    ¬ subAdj Z E_sub u u := fun ⟨h, _⟩ ↦ Z.irrefl u h

/-- Every simple cycle in a subgraph `E_sub` uses at most `E_sub.card` edges. -/
theorem simpleCycle_len_le_card (E_sub : Finset (BipartiteEdge Z))
    {k : ℕ} (c : Fin k → Z.V) (hk : 3 ≤ k) (hinj : Function.Injective c)
    (hadj : ∀ i : Fin k, subAdj Z E_sub (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) :
    k ≤ E_sub.card := by
  let f : Fin k → BipartiteEdge Z := fun i ↦
    Z.edgeOf (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) (hadj i).1
  have hmem : ∀ i : Fin k, f i ∈ E_sub := fun i ↦ (hadj i).2
  have hfinj : Function.Injective f := by
    intro i j hij
    rcases (Z.edgeOf_eq_iff _ _).mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
    · exact hinj h1
    · have hi1 : i.val = (j.val + 1) % k := congrArg Fin.val (hinj h1)
      have hj1 : j.val = (i.val + 1) % k := (congrArg Fin.val (hinj h2)).symm
      have hi := i.isLt; have hj := j.isLt
      by_cases hi' : i.val + 1 < k <;> by_cases hj' : j.val + 1 < k
      · rw [Nat.mod_eq_of_lt hi'] at hj1; rw [Nat.mod_eq_of_lt hj'] at hi1; omega
      · have : j.val + 1 = k := by omega
        rw [this, Nat.mod_self] at hi1; rw [Nat.mod_eq_of_lt hi'] at hj1; omega
      · have : i.val + 1 = k := by omega
        rw [this, Nat.mod_self] at hj1; rw [Nat.mod_eq_of_lt hj'] at hi1; omega
      · omega
  have hsub : Finset.univ.image f ⊆ E_sub := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
    exact hmem i
  calc k = (Finset.univ : Finset (Fin k)).card := by simp
    _ = (Finset.univ.image f).card := (Finset.card_image_of_injective _ hfinj).symm
    _ ≤ E_sub.card := Finset.card_le_card hsub

/-- If `E_sub` is nonempty and every vertex incident to `E_sub` has `subAdj E_sub`-degree at least
`2`, then `subAdj E_sub` contains a simple cycle of length `k` with `3 ≤ k ≤ E_sub.card`. -/
theorem exists_simpleCycle_of_deg_ge_two (E_sub : Finset (BipartiteEdge Z))
    (hne : E_sub.Nonempty)
    (hdeg : ∀ u : Z.V, (∃ v, subAdj Z E_sub u v) →
      2 ≤ (Finset.univ.filter (fun v ↦ subAdj Z E_sub u v)).card) :
    ∃ (k : ℕ) (c : Fin k → Z.V) (hk3 : 3 ≤ k), k ≤ E_sub.card ∧ Function.Injective c ∧
      ∀ i : Fin k,
        subAdj Z E_sub (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩) := by
  let T : Finset Z.V := Finset.univ.filter (fun u ↦ ∃ v, subAdj Z E_sub u v)
  have hTne : T.Nonempty := by
    obtain ⟨e, he⟩ := hne
    refine ⟨e.val.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, e.val.2, e.property.2.2, ?_⟩⟩
    have hval : Z.edgeOf e.val.1 e.val.2 e.property.2.2 = e := by
      apply Subtype.ext; unfold LogGirthBipartiteGraph.edgeOf; simp [e.property.1]
    rwa [hval]
  have hpick : ∀ u : Z.V, u ∈ T → ∀ prev : Z.V,
      ∃ w ∈ T, subAdj Z E_sub u w ∧ w ≠ prev := by
    intro u hu prev
    have hu_ex : ∃ v, subAdj Z E_sub u v := (Finset.mem_filter.mp hu).2
    have h2 := hdeg u hu_ex
    have herase : 0 < ((Finset.univ.filter (fun v ↦ subAdj Z E_sub u v)).erase prev).card := by
      have hle := Finset.pred_card_le_card_erase
        (s := Finset.univ.filter (fun v ↦ subAdj Z E_sub u v)) (a := prev)
      omega
    obtain ⟨w, hw⟩ := Finset.card_pos.mp herase
    rcases Finset.mem_erase.mp hw with ⟨hne_w, hmem_w⟩
    have hadj_uw : subAdj Z E_sub u w := (Finset.mem_filter.mp hmem_w).2
    have hwT : w ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, u, subAdj_symm Z E_sub hadj_uw⟩
    exact ⟨w, hwT, hadj_uw, hne_w⟩
  let u₀ : {x : Z.V // x ∈ T} := ⟨hTne.choose, hTne.choose_spec⟩
  have hu₀_ex : ∃ v, subAdj Z E_sub u₀.val v := (Finset.mem_filter.mp u₀.property).2
  let v₁ : {x : Z.V // x ∈ T} :=
    ⟨hu₀_ex.choose, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, u₀.val, subAdj_symm Z E_sub hu₀_ex.choose_spec⟩⟩
  let step : {x : Z.V // x ∈ T} × {x : Z.V // x ∈ T} →
      {x : Z.V // x ∈ T} × {x : Z.V // x ∈ T} :=
    fun p ↦
      let h := hpick p.2.val p.2.property p.1.val
      (p.2, ⟨h.choose, h.choose_spec.1⟩)
  let seq : ℕ → {x : Z.V // x ∈ T} × {x : Z.V // x ∈ T} :=
    fun n ↦ Nat.rec (u₀, v₁) (fun _ p ↦ step p) n
  let w : ℕ → {x : Z.V // x ∈ T} := fun n ↦ (seq n).1
  have hw_adj : ∀ n : ℕ, subAdj Z E_sub (w n).val (w (n + 1)).val := by
    intro n
    cases n with
    | zero => exact hu₀_ex.choose_spec
    | succ m => exact (hpick (seq m).2.val (seq m).2.property (seq m).1.val).choose_spec.2.1
  have hw_noback : ∀ n : ℕ, w (n + 2) ≠ w n := by
    intro n h
    exact (hpick (seq n).2.val (seq n).2.property (seq n).1.val).choose_spec.2.2
        (congrArg Subtype.val h)
  have hrep : ∃ d : ℕ, 0 < d ∧ ∃ i : ℕ, w i = w (i + d) := by
    let f : Fin (T.card + 1) → {x : Z.V // x ∈ T} := fun i ↦ w i.val
    have hlt : (Finset.univ : Finset {x : Z.V // x ∈ T}).card <
        (Finset.univ : Finset (Fin (T.card + 1))).card := by
      simp
    obtain ⟨a, _, b, _, hab, hfeq⟩ :=
      Finset.exists_ne_map_eq_of_card_lt_of_maps_to hlt (fun _ _ ↦ Finset.mem_univ _)
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hab) with hlt' | hgt'
    · refine ⟨b.val - a.val, by omega, a.val, ?_⟩
      simpa [f, Nat.add_sub_cancel' (le_of_lt hlt')] using hfeq
    · refine ⟨a.val - b.val, by omega, b.val, ?_⟩
      simpa [f, Nat.add_sub_cancel' (le_of_lt hgt')] using hfeq.symm
  classical
  let d : ℕ := Nat.find hrep
  obtain ⟨hd_pos, i₀, hwi⟩ : 0 < d ∧ ∃ i : ℕ, w i = w (i + d) := Nat.find_spec hrep
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ i : ℕ, w i = w (i + d')) :=
    fun d' hlt' ↦ Nat.find_min hrep hlt'
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt3
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with h1 | h2
    · rw [h1] at hwi
      have heq_val : (w (i₀ + 1)).val = (w i₀).val := congrArg Subtype.val hwi.symm
      exact subAdj_irrefl Z E_sub (w i₀).val (heq_val ▸ hw_adj i₀)
    · rw [h2] at hwi
      exact hw_noback i₀ hwi.symm
  let c : Fin d → Z.V := fun t ↦ (w (i₀ + t.val)).val
  have hcinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    have hweq : w (i₀ + a.val) = w (i₀ + b.val) := Subtype.ext hab
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt' | hgt'
    · exact hd_min (b.val - a.val) (by omega) ⟨by omega, i₀ + a.val, by
        simpa [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hlt')] using hweq⟩
    · exact hd_min (a.val - b.val) (by omega) ⟨by omega, i₀ + b.val, by
        simpa [Nat.add_assoc, Nat.add_sub_cancel' (le_of_lt hgt')] using hweq.symm⟩
  have hcadj : ∀ t : Fin d,
      subAdj Z E_sub (c t) (c ⟨(t.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    by_cases hlast : t.val + 1 < d
    · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [c, hmod, Nat.add_assoc] using hw_adj (i₀ + t.val)
    · have heq : t.val + 1 = d := by omega
      have hmod : (t.val + 1) % d = 0 := by rw [heq, Nat.mod_self]
      have hstep := hw_adj (i₀ + t.val)
      have hwrap : w (i₀ + t.val + 1) = w (i₀ + 0) := by
        rw [Nat.add_zero, show i₀ + t.val + 1 = i₀ + d by omega]; exact hwi.symm
      simpa [c, hmod, hwrap] using hstep
  exact ⟨d, c, hd_ge3, simpleCycle_len_le_card Z E_sub c hd_ge3 hcinj hcadj, hcinj, hcadj⟩

/-- Toggling a single edge `e = {u, v}` in `E_sub` flips the parity of the `subAdj`-degree at `u`
and `v` and preserves parity at every other vertex. -/
private lemma card_subAdj_xor_edge (E_sub : Finset (BipartiteEdge Z))
    (e : BipartiteEdge Z) (x : Z.V) :
    (Finset.univ.filter (fun y ↦ subAdj Z
        (Finset.univ.filter (fun e' ↦ xor (decide (e' ∈ E_sub)) (decide (e' = e)) = true))
        x y)).card % 2 =
      ((Finset.univ.filter (fun y ↦ subAdj Z E_sub x y)).card +
        if x = e.val.1 ∨ x = e.val.2 then 1 else 0) % 2 := by
  let E' := Finset.univ.filter (fun e' ↦ xor (decide (e' ∈ E_sub)) (decide (e' = e)) = true)
  have he_ne : e.val.1 ≠ e.val.2 := fun h ↦ Z.irrefl e.val.1 (h ▸ e.property.2.2)
  have hE'_iff : ∀ e' : BipartiteEdge Z,
      e' ∈ E' ↔ (e' ∈ E_sub ∧ e' ≠ e) ∨ (e' ∉ E_sub ∧ e' = e) := by
    intro e'
    simp only [E', Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases h1 : e' ∈ E_sub <;> by_cases h2 : e' = e <;> simp [h1, h2]
  let S := Finset.univ.filter (fun y ↦ subAdj Z E_sub x y)
  let S' := Finset.univ.filter (fun y ↦ subAdj Z E' x y)
  change S'.card % 2 = (S.card + if x = e.val.1 ∨ x = e.val.2 then 1 else 0) % 2
  by_cases hx : x = e.val.1 ∨ x = e.val.2
  · simp only [hx, ↓reduceIte]
    let y₀ : Z.V := if x = e.val.1 then e.val.2 else e.val.1
    have hadj_xy₀ : Z.adj x y₀ := by
      rcases hx with rfl | rfl
      · simpa [y₀] using e.property.2.2
      · simp only [y₀, he_ne.symm, ↓reduceIte]; exact Z.symm _ _ e.property.2.2
    have hedge_xy₀ : Z.edgeOf x y₀ hadj_xy₀ = e := by
      apply Subtype.ext
      rcases hx with rfl | rfl
      · simp [y₀, LogGirthBipartiteGraph.edgeOf, e.property.1]
      · simp only [y₀, he_ne.symm, ↓reduceIte, LogGirthBipartiteGraph.edgeOf]
        have hfalse : Z.side e.val.2 ≠ false := by rw [e.property.2.1]; decide
        simp [hfalse]
    have hother : ∀ y : Z.V, y ≠ y₀ → (y ∈ S' ↔ y ∈ S) := by
      intro y hy
      dsimp only [S, S']
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, subAdj]
      constructor <;> rintro ⟨hadj, hmem⟩
      · have hne_e : Z.edgeOf x y hadj ≠ e := by
          intro hEq
          rw [← hedge_xy₀, Z.edgeOf_eq_iff] at hEq
          rcases hEq with ⟨_, rfl⟩ | ⟨hxy0, _⟩
          · exact hy rfl
          · exact Z.irrefl x (hxy0 ▸ hadj_xy₀)
        rcases (hE'_iff _).mp hmem with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨hadj, h1⟩
        · exact absurd h2 hne_e
      · have hne_e : Z.edgeOf x y hadj ≠ e := by
          intro hEq
          rw [← hedge_xy₀, Z.edgeOf_eq_iff] at hEq
          rcases hEq with ⟨_, rfl⟩ | ⟨hxy0, _⟩
          · exact hy rfl
          · exact Z.irrefl x (hxy0 ▸ hadj_xy₀)
        exact ⟨hadj, (hE'_iff _).mpr (Or.inl ⟨hmem, hne_e⟩)⟩
    by_cases heS : e ∈ E_sub
    · have hy₀S : y₀ ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_xy₀, hedge_xy₀.symm ▸ heS⟩
      have hEq : S' = S.erase y₀ := by
        ext y
        by_cases hy : y = y₀
        · subst hy
          simp only [Finset.mem_erase, ne_eq, not_true_eq_false, false_and, iff_false]
          intro hmem
          rcases (Finset.mem_filter.mp hmem).2 with ⟨hadj, hE'⟩
          have hEqe : Z.edgeOf x y₀ hadj = e := hedge_xy₀
          rcases (hE'_iff _).mp hE' with ⟨_, hne⟩ | ⟨hnot, _⟩
          · exact hne hEqe
          · exact hnot (hEqe.symm ▸ heS)
        · simp [Finset.mem_erase, hy, hother y hy]
      rw [hEq, Finset.card_erase_of_mem hy₀S]
      have hpos : 0 < S.card := Finset.card_pos.mpr ⟨y₀, hy₀S⟩
      omega
    · have hy₀S : y₀ ∉ S := by
        intro hmem
        rcases (Finset.mem_filter.mp hmem).2 with ⟨hadj, hE⟩
        have hEqe : Z.edgeOf x y₀ hadj = e := hedge_xy₀
        exact heS (hEqe ▸ hE)
      have hEq : S' = insert y₀ S := by
        ext y
        by_cases hy : y = y₀
        · subst hy
          simp only [Finset.mem_insert, true_or, iff_true]
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj_xy₀,
            (hE'_iff _).mpr (Or.inr ⟨hedge_xy₀.symm ▸ heS, hedge_xy₀⟩)⟩
        · simp [Finset.mem_insert, hy, hother y hy]
      rw [hEq, Finset.card_insert_of_notMem hy₀S]
  · simp only [hx, ↓reduceIte, Nat.add_zero]
    have hEq : S' = S := by
      ext y
      dsimp only [S, S']
      rw [Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and, subAdj]
      constructor <;> rintro ⟨hadj, hmem⟩
      · have hne_e : Z.edgeOf x y hadj ≠ e := by
          intro hEq
          have hval := congrArg Subtype.val hEq
          rcases Z.edgeOf_val hadj with h1 | h1
          · rw [h1] at hval; exact hx (Or.inl (congrArg Prod.fst hval))
          · rw [h1] at hval; exact hx (Or.inr (congrArg Prod.snd hval))
        rcases (hE'_iff _).mp hmem with ⟨h1, _⟩ | ⟨_, h2⟩
        · exact ⟨hadj, h1⟩
        · exact absurd h2 hne_e
      · have hne_e : Z.edgeOf x y hadj ≠ e := by
          intro hEq
          have hval := congrArg Subtype.val hEq
          rcases Z.edgeOf_val hadj with h1 | h1
          · rw [h1] at hval; exact hx (Or.inl (congrArg Prod.fst hval))
          · rw [h1] at hval; exact hx (Or.inr (congrArg Prod.snd hval))
        exact ⟨hadj, (hE'_iff _).mpr (Or.inl ⟨hmem, hne_e⟩)⟩
    rw [hEq]

/-- Degree-parity characterization of the mod-2 support of any walk `p` in `Z`:
a vertex `x` has odd degree in `supp(walkParity p)` iff `p 0 ≠ p (Fin.last L)` and
`x ∈ {p 0, p (Fin.last L)}`. -/
theorem walkParity_deg_mod_two :
    ∀ {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p) (x : Z.V),
      (Finset.univ.filter (fun y ↦
        subAdj Z (Finset.univ.filter (fun e ↦ walkParity Z p hp e = true)) x y)).card % 2 =
        if (p 0 ≠ p (Fin.last L) ∧ (x = p 0 ∨ x = p (Fin.last L))) then 1 else 0 := by
  intro L
  induction L with
  | zero =>
    intro p hp x
    have hS : Finset.univ.filter (fun e ↦ walkParity Z p hp e = true) = ∅ := by
      ext e; simp [walkParity]
    simp [hS, subAdj, Fin.last]
  | succ L ih =>
    intro p hp x
    let p' : Fin (L + 1) → Z.V := fun i ↦ p i.castSucc
    let hp' : IsGraphWalk Z.adj p' := fun i ↦ hp i.castSucc
    have hstep : Z.adj (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) := by
      have h := hp (Fin.last L)
      simpa [Fin.succ_last] using h
    let e := Z.edgeOf (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) hstep
    let S' := Finset.univ.filter (fun e' ↦ walkParity Z p' hp' e' = true)
    let S := Finset.univ.filter (fun e' ↦ walkParity Z p hp e' = true)
    have hS_eq : S = Finset.univ.filter
        (fun e' ↦ xor (decide (e' ∈ S')) (decide (e' = e)) = true) := by
      ext e'
      simp only [S, S', Finset.mem_filter, Finset.mem_univ, true_and, walkParity, xorVec, edgeVec]
      cases walkParity Z p' hp' e' <;> cases decide (e' = e) <;> simp
    have hcard := card_subAdj_xor_edge Z S' e x
    rw [← hS_eq] at hcard
    have hprev := ih p' hp' x
    have h0 : p' 0 = p 0 := rfl
    have hL : p' (Fin.last L) = p (Fin.last L).castSucc := rfl
    have hx_iff : (x = e.val.1 ∨ x = e.val.2) ↔
        (x = p (Fin.last L).castSucc ∨ x = p (Fin.last (L + 1))) := by
      rcases Z.edgeOf_val hstep with hv | hv
      · change x = (Z.edgeOf _ _ hstep).val.1 ∨ x = (Z.edgeOf _ _ hstep).val.2 ↔ _
        rw [hv]
      · change x = (Z.edgeOf _ _ hstep).val.1 ∨ x = (Z.edgeOf _ _ hstep).val.2 ↔ _
        rw [hv]; exact or_comm
    have hne_step : p (Fin.last L).castSucc ≠ p (Fin.last (L + 1)) :=
      fun h ↦ Z.irrefl _ (h ▸ hstep)
    rw [hcard, Nat.add_mod, hprev, h0, hL]
    simp only [hx_iff]
    by_cases ha : x = p 0
    · subst ha
      by_cases h1 : p 0 = p (Fin.last L).castSucc
      · simp [h1, hne_step]
      · by_cases h2 : p 0 = p (Fin.last (L + 1))
        · simp [h2, Ne.symm hne_step]
        · simp [h1, h2]
    · by_cases hb : x = p (Fin.last L).castSucc
      · subst hb; simp [ha, Ne.symm ha, hne_step]
      · by_cases hc : x = p (Fin.last (L + 1))
        · subst hc; simp [ha, Ne.symm ha, hb]
        · simp [ha, hb, hc]

/-- Every edge with `walkParity p e = true` is traversed at least once by `p`, so
`#{e | walkParity p e = true} ≤ L`. -/
theorem card_walkParity_le :
    ∀ {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p),
      (Finset.univ.filter (fun e ↦ walkParity Z p hp e = true)).card ≤ L := by
  intro L
  induction L with
  | zero =>
    intro p hp
    have h0 : Finset.univ.filter (fun e ↦ walkParity Z p hp e = true) = ∅ := by
      ext e; simp [walkParity]
    simp [h0]
  | succ L ih =>
    intro p hp
    let p' : Fin (L + 1) → Z.V := fun i ↦ p i.castSucc
    let hp' : IsGraphWalk Z.adj p' := fun i ↦ hp i.castSucc
    have hstep : Z.adj (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) := by
      have h := hp (Fin.last L)
      simpa [Fin.succ_last] using h
    let e := Z.edgeOf (p (Fin.last L).castSucc) (p (Fin.last (L + 1))) hstep
    have hsub : Finset.univ.filter (fun e' ↦ walkParity Z p hp e' = true) ⊆
        insert e (Finset.univ.filter (fun e' ↦ walkParity Z p' hp' e' = true)) := by
      intro e' he'
      have hval := (Finset.mem_filter.mp he').2
      by_cases hEq : e' = e
      · exact Finset.mem_insert.mpr (Or.inl hEq)
      · refine Finset.mem_insert.mpr (Or.inr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩))
        change xor (walkParity Z p' hp' e') (decide (e' = e)) = true at hval
        rw [decide_eq_false hEq, Bool.xor_false] at hval
        exact hval
    have h1 := Finset.card_le_card hsub
    have h2 := Finset.card_insert_le e
      (Finset.univ.filter (fun e' ↦ walkParity Z p' hp' e' = true))
    have h3 := ih p' hp'
    omega

end BipartiteEdgesAndParity

section HomologyCoverDef

variable {g : ℕ} (Z : LogGirthBipartiteGraph g)

/-- Base vertex of `Z` chosen to anchor the $\mathbb{Z}/2\mathbb{Z}$-homology cover. -/
noncomputable def coverBase : Z.V := Z.nonemptyV.some

/-- Ambient cover adjacency on `Z.V × (BipartiteEdge Z → Bool)`: crossing an edge `e` flips
coordinate `e`. -/
def ambientAdj (a b : Z.V × (BipartiteEdge Z → Bool)) : Prop :=
  ∃ h : Z.adj a.1 b.1, b.2 = xorVec Z a.2 (edgeVec Z (Z.edgeOf a.1 b.1 h))

instance : DecidableRel (ambientAdj Z) := fun a b ↦
  if h : Z.adj a.1 b.1 then
    if hf : b.2 = xorVec Z a.2 (edgeVec Z (Z.edgeOf a.1 b.1 h)) then isTrue ⟨h, hf⟩
    else isFalse fun ⟨_, h'⟩ ↦ hf h'
  else isFalse fun ⟨h', _⟩ ↦ h h'

/-- Ambient adjacency is symmetric. -/
theorem ambientAdj_symm {a b : Z.V × (BipartiteEdge Z → Bool)} (h : ambientAdj Z a b) :
    ambientAdj Z b a := by
  rcases h with ⟨hadj, hf⟩
  refine ⟨Z.symm a.1 b.1 hadj, ?_⟩
  rw [hf, Z.edgeOf_symm hadj, xorVec_assoc, xorVec_self, xorVec_zero_right]

/-- Ambient adjacency is equivariant under XOR translation of the homology coordinate. -/
theorem ambientAdj_xor {a b : Z.V × (BipartiteEdge Z → Bool)} (h : ambientAdj Z a b)
    (k : BipartiteEdge Z → Bool) :
    ambientAdj Z (a.1, xorVec Z a.2 k) (b.1, xorVec Z b.2 k) := by
  rcases h with ⟨hadj, hf⟩
  refine ⟨hadj, ?_⟩
  rw [hf, xorVec_assoc, xorVec_comm Z (edgeVec Z _) k, ← xorVec_assoc]

/-- Reflexive-transitive closure of `ambientAdj` is equivariant under XOR translation. -/
theorem ambientReach_xor {a b : Z.V × (BipartiteEdge Z → Bool)}
    (h : Relation.ReflTransGen (ambientAdj Z) a b) (k : BipartiteEdge Z → Bool) :
    Relation.ReflTransGen (ambientAdj Z) (a.1, xorVec Z a.2 k) (b.1, xorVec Z b.2 k) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.tail ih (ambientAdj_xor Z hcd k)

/-- Reflexive-transitive closure of `ambientAdj` is symmetric. -/
theorem ambientReach_symm {a b : Z.V × (BipartiteEdge Z → Bool)}
    (h : Relation.ReflTransGen (ambientAdj Z) a b) :
    Relation.ReflTransGen (ambientAdj Z) b a := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | @tail c d _ hcd ih => exact Relation.ReflTransGen.head (ambientAdj_symm Z hcd) ih

/-- Every walk in the ambient cover updates the homology coordinate by `walkParity` of its
projection in `Z`. -/
theorem ambientWalk_parity :
    ∀ {L : ℕ} (q : Fin (L + 1) → Z.V × (BipartiteEdge Z → Bool))
      (hq : IsGraphWalk (ambientAdj Z) q),
      (q (Fin.last L)).2 =
        xorVec Z (q 0).2 (walkParity Z (fun i ↦ (q i).1) (fun i ↦ (hq i).1)) := by
  intro L
  induction L with
  | zero =>
    intro q hq
    simp [walkParity, Fin.last]
  | succ L ih =>
    intro q hq
    let q' : Fin (L + 1) → Z.V × (BipartiteEdge Z → Bool) := fun i ↦ q i.castSucc
    let hq' : IsGraphWalk (ambientAdj Z) q' := fun i ↦ hq i.castSucc
    have hprev := ih q' hq'
    have hlast := hq (Fin.last L)
    rcases hlast with ⟨hadj, hf⟩
    have hf' : (q (Fin.last (L + 1))).2 =
        xorVec Z (q' (Fin.last L)).2
          (edgeVec Z (Z.edgeOf (q (Fin.last L).castSucc).1 (q (Fin.last (L + 1))).1
            (by simpa [Fin.succ_last] using hadj))) := by
      simpa [Fin.succ_last, q'] using hf
    rw [hf', hprev, xorVec_assoc]
    rfl

/-- Lift a walk `p : Fin (L + 1) → Z.V` starting from homology coordinate `f₀`. -/
def liftWalk : ∀ {L : ℕ} (p : Fin (L + 1) → Z.V), IsGraphWalk Z.adj p →
    (BipartiteEdge Z → Bool) → Fin (L + 1) → Z.V × (BipartiteEdge Z → Bool)
  | L, p, hp, f₀ => fun i ↦
    let sub : Fin (i.val + 1) → Z.V := fun j ↦ p ⟨j.val, by omega⟩
    let hsub : IsGraphWalk Z.adj sub := fun j ↦ hp ⟨j.val, by omega⟩
    (p i, xorVec Z f₀ (walkParity Z sub hsub))

/-- `liftWalk` is a valid walk in the ambient cover. -/
theorem isGraphWalk_liftWalk {L : ℕ} (p : Fin (L + 1) → Z.V) (hp : IsGraphWalk Z.adj p)
    (f₀ : BipartiteEdge Z → Bool) :
    IsGraphWalk (ambientAdj Z) (liftWalk Z p hp f₀) := by
  intro i
  refine ⟨hp i, ?_⟩
  change xorVec Z f₀ (walkParity Z (fun j : Fin (i.val + 1 + 1) ↦ p ⟨j.val, by omega⟩) _) =
    xorVec Z (xorVec Z f₀ (walkParity Z (fun j : Fin (i.val + 1) ↦ p ⟨j.val, by omega⟩) _))
      (edgeVec Z (Z.edgeOf (p i.castSucc) (p i.succ) (hp i)))
  dsimp only [walkParity]
  rw [← xorVec_assoc]
  rfl

/-- Vertex type of the $\mathbb{Z}/2\mathbb{Z}$-homology cover `Y` of `Z`. -/
def CoverVert : Type :=
  {x : Z.V × (BipartiteEdge Z → Bool) //
    Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false) x}

noncomputable instance : Fintype (CoverVert Z) := by
  classical
  unfold CoverVert
  infer_instance

instance : DecidableEq (CoverVert Z) := by
  unfold CoverVert; infer_instance

/-- Base vertex of `CoverVert Z`. -/
noncomputable def coverBaseVert : CoverVert Z :=
  ⟨(coverBase Z, fun _ ↦ false), Relation.ReflTransGen.refl⟩

/-- `CoverVert Z` is nonempty. -/
theorem coverVert_nonempty : Nonempty (CoverVert Z) := ⟨coverBaseVert Z⟩

/-- Adjacency relation on `CoverVert Z`. -/
def coverAdj (a b : CoverVert Z) : Prop := ambientAdj Z a.val b.val

instance : DecidableRel (coverAdj Z) :=
    fun a b ↦ inferInstanceAs (Decidable (ambientAdj Z a.val b.val))

/-- Covering projection `Y → Z`. -/
def coverProj (a : CoverVert Z) : Z.V := a.val.1

/-- `coverAdj` is symmetric. -/
theorem coverAdj_symm {a b : CoverVert Z} (h : coverAdj Z a b) : coverAdj Z b a :=
  ambientAdj_symm Z h

/-- `coverAdj` is irreflexive. -/
theorem coverAdj_irrefl (a : CoverVert Z) : ¬ coverAdj Z a a :=
  fun ⟨h, _⟩ ↦ Z.irrefl a.val.1 h

/-- `CoverVert Z` is connected. -/
theorem coverAdj_connected (a b : CoverVert Z) : Relation.ReflTransGen (coverAdj Z) a b := by
  have hlift : ∀ x y : Z.V × (BipartiteEdge Z → Bool),
      Relation.ReflTransGen (ambientAdj Z) x y →
      ∀ (hx : Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false) x)
        (hy : Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false) y),
        Relation.ReflTransGen (coverAdj Z) ⟨x, hx⟩ ⟨y, hy⟩ := by
    intro x y hxy
    induction hxy with
    | refl => intro _ _; exact Relation.ReflTransGen.refl
    | @tail c d hxc hcd ih =>
      intro hx hd
      have hc := Relation.ReflTransGen.trans hx hxc
      exact Relation.ReflTransGen.tail (ih hx hc) hcd
  exact hlift a.val b.val (Relation.ReflTransGen.trans
      (ambientReach_symm Z a.property) b.property) a.property b.property

/-- Degree of every vertex in `CoverVert Z` equals the degree of its projection in `Z`. -/
theorem coverAdj_deg (a : CoverVert Z) :
    (Finset.univ.filter (fun b : CoverVert Z ↦ coverAdj Z a b)).card =
      (Finset.univ.filter (fun v : Z.V ↦ Z.adj a.val.1 v)).card := by
  refine Finset.card_bij (fun b _ ↦ b.val.1) ?_ ?_ ?_
  · intro b hb
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hb).2.1⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    rcases (Finset.mem_filter.mp hb₁).2 with ⟨h1, hf1⟩
    rcases (Finset.mem_filter.mp hb₂).2 with ⟨h2, hf2⟩
    apply Subtype.ext; apply Prod.ext heq
    rw [hf1, hf2]
    congr 2
    rw [Z.edgeOf_eq_iff]; exact Or.inl ⟨rfl, heq⟩
  · intro v hv
    have hadj : Z.adj a.val.1 v := (Finset.mem_filter.mp hv).2
    let f' := xorVec Z a.val.2 (edgeVec Z (Z.edgeOf a.val.1 v hadj))
    have hreach : Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false) (v, f') :=
      Relation.ReflTransGen.tail a.property ⟨hadj, rfl⟩
    exact ⟨⟨(v, f'), hreach⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj, rfl⟩, rfl⟩

/-- Minimum degree of `CoverVert Z` is at least `3`. -/
theorem coverAdj_minDeg (a : CoverVert Z) :
    3 ≤ (Finset.univ.filter (fun b : CoverVert Z ↦ coverAdj Z a b)).card := by
  rw [coverAdj_deg Z a]
  exact Z.minDeg a.val.1

/-- Maximum degree of `CoverVert Z` is at most `5`. -/
theorem coverAdj_maxDeg (a : CoverVert Z) :
    (Finset.univ.filter (fun b : CoverVert Z ↦ coverAdj Z a b)).card ≤ 5 := by
  rw [coverAdj_deg Z a]
  let S := Finset.univ.filter (fun v : Z.V ↦ Z.adj a.val.1 v)
  have hinj : Set.InjOn (fun v ↦ Z.color a.val.1 v) (S : Set Z.V) := by
    intro v₁ hv₁ v₂ hv₂ heq
    exact Z.color_proper a.val.1 v₁ v₂ (Finset.mem_filter.mp hv₁).2 (Finset.mem_filter.mp hv₂).2 heq
  calc S.card = (S.image (fun v ↦ Z.color a.val.1 v)).card :=
        (Finset.card_image_of_injOn hinj).symm
    _ ≤ Fintype.card (Fin 5) := Finset.card_le_univ _
    _ = 5 := Fintype.card_fin 5

/-- Deck transformation group of `CoverVert Z → Z`, consisting of mod-2 cycles based at
`coverBase Z`. -/
def CoverDeck : Type :=
  {h : BipartiteEdge Z → Bool //
    Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false) (coverBase Z, h)}

instance : Group (CoverDeck Z) where
  one := ⟨fun _ ↦ false, Relation.ReflTransGen.refl⟩
  mul h₁ h₂ := ⟨xorVec Z h₁.val h₂.val, by
    have h2 := ambientReach_xor Z h₂.property h₁.val
    simp only [xorVec_zero_left] at h2
    rw [xorVec_comm] at h2
    exact Relation.ReflTransGen.trans h₁.property h2⟩
  inv h := h
  mul_assoc a b c := Subtype.ext (xorVec_assoc Z a.val b.val c.val)
  one_mul a := Subtype.ext (xorVec_zero_left Z a.val)
  mul_one a := Subtype.ext (xorVec_zero_right Z a.val)
  inv_mul_cancel a := Subtype.ext (xorVec_self Z a.val)

/-- Action of `CoverDeck Z` on `CoverVert Z`. -/
def coverAct (τ : CoverDeck Z) (a : CoverVert Z) : CoverVert Z :=
  ⟨(a.val.1, xorVec Z a.val.2 τ.val), by
    have ha := ambientReach_xor Z a.property τ.val
    simp only [xorVec_zero_left] at ha
    exact Relation.ReflTransGen.trans τ.property ha⟩

/-- Identity deck transformation acts trivially. -/
theorem coverAct_one (a : CoverVert Z) : coverAct Z 1 a = a :=
  Subtype.ext (Prod.ext rfl (xorVec_zero_right Z a.val.2))

/-- Deck action is multiplicative. -/
theorem coverAct_mul (τ₁ τ₂ : CoverDeck Z) (a : CoverVert Z) :
    coverAct Z (τ₁ * τ₂) a = coverAct Z τ₁ (coverAct Z τ₂ a) := by
  refine Subtype.ext (Prod.ext rfl ?_)
  change xorVec Z a.val.2 (xorVec Z τ₁.val τ₂.val) = xorVec Z (xorVec Z a.val.2 τ₂.val) τ₁.val
  rw [xorVec_comm Z τ₁.val τ₂.val, xorVec_assoc]

/-- Deck transformations preserve projection to `Z`. -/
theorem coverProj_coverAct (τ : CoverDeck Z) (a : CoverVert Z) :
    coverProj Z (coverAct Z τ a) = coverProj Z a := rfl

/-- Deck transformations preserve adjacency. -/
theorem coverAct_adj (τ : CoverDeck Z) {a b : CoverVert Z} (h : coverAdj Z a b) :
    coverAdj Z (coverAct Z τ a) (coverAct Z τ b) :=
  ambientAdj_xor Z h τ.val

/-- `CoverDeck Z` acts transitively on every fiber of `coverProj`. -/
theorem coverDeck_transitive {a b : CoverVert Z} (hproj : coverProj Z a = coverProj Z b) :
    ∃ τ : CoverDeck Z, coverAct Z τ a = b := by
  have hreach_ba : Relation.ReflTransGen (ambientAdj Z) (coverBase Z, fun _ ↦ false)
      (coverBase Z, xorVec Z a.val.2 b.val.2) := by
    have hback := ambientReach_xor Z (ambientReach_symm Z b.property) (xorVec Z a.val.2 b.val.2)
    simp only [xorVec_zero_left] at hback
    have hmid : (b.val.1, xorVec Z b.val.2 (xorVec Z a.val.2 b.val.2)) = a.val :=
      Prod.ext hproj.symm (by
        rw [xorVec_comm Z a.val.2 b.val.2, ← xorVec_assoc, xorVec_self, xorVec_zero_left])
    rw [hmid] at hback
    exact Relation.ReflTransGen.trans a.property hback
  refine ⟨⟨xorVec Z a.val.2 b.val.2, hreach_ba⟩, Subtype.ext (Prod.ext hproj ?_)⟩
  change xorVec Z a.val.2 (xorVec Z a.val.2 b.val.2) = b.val.2
  rw [← xorVec_assoc, xorVec_self, xorVec_zero_left]

end HomologyCoverDef

section CoverGeometry

variable {g : ℕ} (Z : LogGirthBipartiteGraph g)

/-- **Girth Doubling**: the $\mathbb{Z}/2\mathbb{Z}$-homology cover `CoverVert Z` has no simple
cycle of length in `[3, 2 * g]`. -/
theorem cover_hasNoShortSimpleCycle : HasNoShortSimpleCycle (coverAdj Z) (2 * g) := by
  intro L c hL3 hL2g hinj hadj
  let p : Fin (L + 1) → Z.V := fun i ↦
    if h : i.val < L then (c ⟨i.val, h⟩).val.1 else (c ⟨0, by omega⟩).val.1
  let q : Fin (L + 1) → Z.V × (BipartiteEdge Z → Bool) := fun i ↦
    if h : i.val < L then (c ⟨i.val, h⟩).val else (c ⟨0, by omega⟩).val
  have hq_walk : IsGraphWalk (ambientAdj Z) q := by
    intro i
    have hstep : ambientAdj Z (c i).val (c ⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩).val := hadj i
    by_cases hlast : i.val + 1 < L
    · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [q, Fin.castSucc_mk, Fin.succ_mk, i.isLt, hlast, hmod] using hstep
    · have heq : i.val + 1 = L := by omega
      have hmod : (i.val + 1) % L = 0 := by rw [heq, Nat.mod_self]
      have hnot : ¬ (i.val + 1 < L) := by omega
      simpa [q, Fin.castSucc_mk, Fin.succ_mk, i.isLt, hnot, hmod] using hstep
  have hp_eq : (fun i ↦ (q i).1) = p := by funext i; dsimp only [p, q]; split_ifs <;> rfl
  have hp_walk : IsGraphWalk Z.adj p := hp_eq ▸ fun i ↦ (hq_walk i).1
  have hparity0 : walkParity Z p hp_walk = fun _ ↦ false := by
    have h := ambientWalk_parity Z q hq_walk
    have hq0 : q 0 = (c ⟨0, by omega⟩).val := by simp [q, show 0 < L by omega]
    have hqL : q (Fin.last L) = (c ⟨0, by omega⟩).val := by simp [q, Fin.last]
    rw [hq0, hqL] at h
    funext e
    have he := congrFun h e
    have hpar_eq : walkParity Z (fun i ↦ (q i).1) (fun i ↦ (hq_walk i).1) e =
        walkParity Z p hp_walk e := by
      congr 1
    change (c ⟨0, by omega⟩).val.2 e =
      xor ((c ⟨0, by omega⟩).val.2 e) (walkParity Z (fun i ↦ (q i).1) (fun i ↦
          (hq_walk i).1) e) at he
    rw [hpar_eq] at he
    cases ha : (c ⟨0, by omega⟩).val.2 e <;> cases hb : walkParity Z p hp_walk e <;>
      rw [ha, hb] at he <;> simp at he ⊢
  -- Count how many times each edge `e` is traversed by `p`
  let edgeAt (i : Fin L) : BipartiteEdge Z := Z.edgeOf (p i.castSucc) (p i.succ) (hp_walk i)
  let F : Finset (BipartiteEdge Z) := Finset.univ.image edgeAt
  -- Parity of traversal count equals `walkParity Z p hp_walk e = false`
  have hcount_parity : ∀ {m : ℕ} (r : Fin (m + 1) → Z.V) (hr : IsGraphWalk Z.adj r)
      (e : BipartiteEdge Z),
      walkParity Z r hr e =
        decide (((Finset.univ : Finset (Fin m)).filter
          (fun i ↦ Z.edgeOf (r i.castSucc) (r i.succ) (hr i) = e)).card % 2 = 1) := by
    intro m
    induction m with
    | zero =>
      intro r hr e; simp [walkParity]
    | succ m ih =>
      intro r hr e
      let r' : Fin (m + 1) → Z.V := fun i ↦ r i.castSucc
      let hr' : IsGraphWalk Z.adj r' := fun i ↦ hr i.castSucc
      have hprev := ih r' hr' e
      have hsplit : ((Finset.univ : Finset (Fin (m + 1))).filter
          (fun i ↦ Z.edgeOf (r i.castSucc) (r i.succ) (hr i) = e)).card =
          ((Finset.univ : Finset (Fin m)).filter
            (fun i ↦ Z.edgeOf (r' i.castSucc) (r' i.succ) (hr' i) = e)).card +
          if Z.edgeOf (r (Fin.last m).castSucc) (r (Fin.last (m + 1)))
              (by simpa [Fin.succ_last] using hr (Fin.last m)) = e then 1 else 0 := by
        let S1 := (Finset.univ : Finset (Fin (m + 1))).filter
          (fun i ↦ Z.edgeOf (r i.castSucc) (r i.succ) (hr i) = e)
        let S0 := (Finset.univ : Finset (Fin m)).filter
          (fun i ↦ Z.edgeOf (r' i.castSucc) (r' i.succ) (hr' i) = e)
        change S1.card = S0.card +
          if Z.edgeOf (r (Fin.last m).castSucc) (r (Fin.last (m + 1)))
              (by simpa [Fin.succ_last] using hr (Fin.last m)) = e then 1 else 0
        have hbij : (S1.erase (Fin.last m)).card = S0.card := by
          refine Finset.card_bij (fun i hi ↦ ⟨i.val, ?_⟩) ?_ ?_ ?_
          · have hne : i ≠ Fin.last m := (Finset.mem_erase.mp hi).1
            have := i.isLt
            have : i.val ≠ m := fun h ↦ hne (Fin.ext h)
            omega
          · intro i hi
            have hm := (Finset.mem_filter.mp (Finset.mem_erase.mp hi).2).2
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩
          · intro i₁ _ i₂ _ h; exact Fin.ext (by simpa using congrArg Fin.val h)
          · intro j hj
            refine ⟨j.castSucc, Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last j,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩,
              Fin.ext rfl⟩
        by_cases hlast : Z.edgeOf (r (Fin.last m).castSucc) (r (Fin.last (m + 1)))
            (by simpa [Fin.succ_last] using hr (Fin.last m)) = e
        · have hmem : Fin.last m ∈ S1 := by
            refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
            simpa [Fin.succ_last] using hlast
          have hc := Finset.card_erase_add_one hmem
          simp only [hlast, ↓reduceIte]
          omega
        · have hnot : Fin.last m ∉ S1 := by
            intro hmem
            have := (Finset.mem_filter.mp hmem).2
            exact hlast (by simpa [Fin.succ_last] using this)
          rw [Finset.erase_eq_of_notMem hnot] at hbij
          simp only [hlast, ↓reduceIte, Nat.add_zero]
          exact hbij
      rw [walkParity]
      change xor (walkParity Z r' hr' e)
        (decide (e = Z.edgeOf (r (Fin.last m).castSucc) (r (Fin.last (m + 1)))
          (by simpa [Fin.succ_last] using hr (Fin.last m)))) = _
      rw [hprev, hsplit]
      by_cases hlast : Z.edgeOf (r (Fin.last m).castSucc) (r (Fin.last (m + 1)))
          (by simpa [Fin.succ_last] using hr (Fin.last m)) = e
      · rw [decide_eq_true hlast.symm]
        simp only [hlast, ↓reduceIte]
        cases hmod : ((Finset.univ : Finset (Fin m)).filter
            (fun i ↦ Z.edgeOf (r' i.castSucc) (r' i.succ) (hr' i) = e)).card % 2 with
        | zero => simp [Nat.add_mod, hmod]
        | succ k =>
          have hk : k = 0 := by omega
          subst hk; simp [Nat.add_mod, hmod]
      · rw [decide_eq_false (Ne.symm hlast)]
        simp [hlast]
  -- Therefore every edge `e ∈ F` is traversed at least twice, so `2 * F.card ≤ L ≤ 2 * g`
  have hF_card : F.card ≤ g := by
    have h2 : 2 * F.card ≤ L := by
      have hsum : ∑ e ∈ F, ((Finset.univ : Finset (Fin L)).filter (fun i ↦ edgeAt i = e)).card =
          L := by
        rw [← Finset.card_eq_sum_card_fiberwise (f := edgeAt) (s := Finset.univ) (t := F)
          (fun i _ ↦ Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩),
          Finset.card_univ, Fintype.card_fin]
      have hge2 : ∀ e ∈ F,
          2 ≤ ((Finset.univ : Finset (Fin L)).filter (fun i ↦ edgeAt i = e)).card := by
        intro e he
        rcases Finset.mem_image.mp he with ⟨i, _, rfl⟩
        have hpos : 0 < ((Finset.univ : Finset (Fin L)).filter
            (fun j ↦ edgeAt j = edgeAt i)).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
        have hpar := hcount_parity p hp_walk (edgeAt i)
        rw [hparity0] at hpar
        have hmod : ((Finset.univ : Finset (Fin L)).filter
            (fun j ↦ edgeAt j = edgeAt i)).card % 2 ≠ 1 := by
          intro h1
          have : decide (((Finset.univ : Finset (Fin L)).filter
              (fun j ↦ edgeAt j = edgeAt i)).card % 2 = 1) = true := decide_eq_true h1
          rw [this] at hpar
          exact Bool.false_ne_true hpar
        omega
      calc 2 * F.card = ∑ _e ∈ F, 2 := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
        _ ≤ ∑ e ∈ F, ((Finset.univ : Finset (Fin L)).filter (fun i ↦ edgeAt i = e)).card :=
            Finset.sum_le_sum hge2
        _ = L := hsum
    omega
  -- Every vertex incident to `F` has `subAdj F`-degree ≥ 2 (no backtracking in `c`)
  have hF_ne : F.Nonempty := ⟨edgeAt ⟨0, by omega⟩, Finset.mem_image.mpr
    ⟨⟨0, by omega⟩, Finset.mem_univ _, rfl⟩⟩
  have hF_deg : ∀ u : Z.V, (∃ v, subAdj Z F u v) →
      2 ≤ (Finset.univ.filter (fun v ↦ subAdj Z F u v)).card := by
    intro u ⟨v, hadj_uv, heF⟩
    rcases Finset.mem_image.mp heF with ⟨i, _, heq⟩
    have hval := (Z.edgeOf_eq_iff _ _).mp heq
    -- Pick an index `j : Fin L` such that `(c j).1.1 = u`
    have hj_ex : ∃ j : Fin L, (c j).val.1 = u := by
      rcases hval with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact ⟨i, by simpa [p, i.isLt] using h1⟩
      · refine ⟨⟨(i.val + 1) % L, Nat.mod_lt _ (by omega)⟩, ?_⟩
        by_cases hlast : i.val + 1 < L
        · have hmod : (i.val + 1) % L = i.val + 1 := Nat.mod_eq_of_lt hlast
          simpa [p, hlast, hmod] using h2
        · have heqL : i.val + 1 = L := by omega
          have hmod : (i.val + 1) % L = 0 := by rw [heqL, Nat.mod_self]
          have hnot : ¬ (i.val + 1 < L) := by omega
          simpa [p, hnot, hmod] using h2
    obtain ⟨j, hj⟩ := hj_ex
    let j_next : Fin L := ⟨(j.val + 1) % L, Nat.mod_lt _ (by omega)⟩
    let j_prev : Fin L := ⟨(j.val + L - 1) % L, Nat.mod_lt _ (by omega)⟩
    have hprev_succ : (j_prev.val + 1) % L = j.val := by
      dsimp only [j_prev]
      by_cases hj0 : j.val = 0
      · have hm : (0 + L - 1) % L = L - 1 := by
          rw [Nat.zero_add]; exact Nat.mod_eq_of_lt (by omega)
        rw [hj0, hm, show L - 1 + 1 = L by omega, Nat.mod_self]
      · have hm : (j.val + L - 1) % L = j.val - 1 := by
          rw [show j.val + L - 1 = L + (j.val - 1) by omega, Nat.add_mod_left]
          exact Nat.mod_eq_of_lt (by omega)
        rw [hm, show j.val - 1 + 1 = j.val by omega, Nat.mod_eq_of_lt j.isLt]
    have hstep_next := hadj j
    have hstep_prev : coverAdj Z (c j_prev) (c j) := by
      have h := hadj j_prev
      have hidx : (⟨(j_prev.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = j :=
        Fin.ext hprev_succ
      rwa [hidx] at h
    have hne_prev_next : c j_prev ≠ c j_next := by
      intro hEq
      have hidx := congrArg Fin.val (hinj hEq)
      dsimp only [j_prev, j_next] at hidx
      by_cases hj0 : j.val = 0
      · rw [hj0, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hidx
        omega
      · by_cases hjl : j.val + 1 < L
        · have h1 : j.val + L - 1 = L + (j.val - 1) := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega),
            Nat.mod_eq_of_lt hjl] at hidx
          omega
        · have h1 : j.val + L - 1 = L + (j.val - 1) := by omega
          have h2 : j.val + 1 = L := by omega
          rw [h1, Nat.add_mod_left, Nat.mod_eq_of_lt (by omega), h2, Nat.mod_self] at hidx
          omega
    -- Because `c j_prev` and `c j_next` are distinct neighbors of `c j` in `CoverVert Z`,
    -- their projections in `Z` are distinct (each neighbor of `c j` has a unique lift)!
    have hproj_ne : (c j_prev).val.1 ≠ (c j_next).val.1 := by
      intro hEq
      rcases coverAdj_symm Z hstep_prev with ⟨h1, hf1⟩
      rcases hstep_next with ⟨h2, hf2⟩
      apply hne_prev_next
      apply Subtype.ext; apply Prod.ext hEq
      rw [hf1, hf2]
      congr 2
      have : Z.edgeOf (c j).val.1 (c j_prev).val.1 h1 =
          Z.edgeOf (c j).val.1 (c j_next).val.1 h2 := by
        rw [Z.edgeOf_eq_iff]; exact Or.inl ⟨rfl, hEq⟩
      exact this
    have hmem_next : (c j_next).val.1 ∈ Finset.univ.filter (fun w ↦ subAdj Z F u w) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hadj_n : Z.adj u (c j_next).val.1 := hj ▸ hstep_next.1
      refine ⟨hadj_n, Finset.mem_image.mpr ⟨j, Finset.mem_univ j, ?_⟩⟩
      have hpj : p j.castSucc = u := by simpa [p, j.isLt] using hj
      have hpjn : p j.succ = (c j_next).val.1 := by
        dsimp only [p, j_next]
        by_cases hlast : j.val + 1 < L
        · simp [hlast, Nat.mod_eq_of_lt hlast]
        · have heqL : j.val + 1 = L := by omega
          simp [heqL, Nat.mod_self]
      rw [Z.edgeOf_eq_iff]; exact Or.inl ⟨hpj, hpjn⟩
    have hmem_prev : (c j_prev).val.1 ∈ Finset.univ.filter (fun w ↦ subAdj Z F u w) := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
      have hadj_p : Z.adj u (c j_prev).val.1 := hj ▸ (coverAdj_symm Z hstep_prev).1
      refine ⟨hadj_p, Finset.mem_image.mpr ⟨j_prev, Finset.mem_univ j_prev, ?_⟩⟩
      have hpjp : p j_prev.castSucc = (c j_prev).val.1 := by simp [p, j_prev.isLt]
      have hpj : p j_prev.succ = u := by
        dsimp only [p]
        by_cases hlast : j_prev.val + 1 < L
        · have hmod : j_prev.val + 1 = j.val := by rw [← Nat.mod_eq_of_lt hlast, hprev_succ]
          simp [hmod, hj]
        · have heqL : j_prev.val + 1 = L := by omega
          have hj0 : j.val = 0 := by rw [← hprev_succ, heqL, Nat.mod_self]
          have hc0 : c ⟨0, by omega⟩ = c j := congrArg c (Fin.ext hj0.symm)
          simp [hlast, hc0, hj]
      rw [Z.edgeOf_eq_iff]; exact Or.inr ⟨hpjp, hpj⟩
    have hpair : ({(c j_prev).val.1, (c j_next).val.1} : Finset Z.V) ⊆
        Finset.univ.filter (fun w ↦ subAdj Z F u w) := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact hmem_prev
      · rw [Finset.mem_singleton.mp hx']; exact hmem_next
    have hcard_pair : ({(c j_prev).val.1, (c j_next).val.1} : Finset Z.V).card = 2 :=
      Finset.card_pair hproj_ne
    calc 2 = ({(c j_prev).val.1, (c j_next).val.1} : Finset Z.V).card := hcard_pair.symm
      _ ≤ (Finset.univ.filter (fun w ↦ subAdj Z F u w)).card := Finset.card_le_card hpair
  obtain ⟨k, cyc, hk3, hkF, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z F hF_ne hF_deg
  exact Z.girth k cyc hk3 (hkF.trans hF_card) hkinj (fun i ↦ (hkadj i).1)

/-- **Cut-Edge Separation**: any walk in `CoverVert Z` between endpoints of two distinct edges
projecting to the same edge `e ∈ E(Z)` has length at least `g`. -/
theorem cover_cut_dist_ge {a₁ b₁ a₂ b₂ : CoverVert Z}
    (h1 : coverAdj Z a₁ b₁) (h2 : coverAdj Z a₂ b₂)
    (hsame : Z.edgeOf a₁.val.1 b₁.val.1 h1.1 = Z.edgeOf a₂.val.1 b₂.val.1 h2.1)
    (hdiff : a₁ ≠ a₂ ∧ a₁ ≠ b₂)
    {L : ℕ} (q : Fin (L + 1) → CoverVert Z) (hq : IsGraphWalk (coverAdj Z) q)
    (hq0 : q 0 = a₁) (hqL : q (Fin.last L) = a₂) : g ≤ L := by
  let p : Fin (L + 1) → Z.V := fun i ↦ (q i).val.1
  have hp : IsGraphWalk Z.adj p := fun i ↦ (hq i).1
  have hpar := ambientWalk_parity Z (fun i ↦ (q i).val) hq
  rw [hq0, hqL] at hpar
  -- Determine the endpoints of `q` in `Z`
  have hcases := (Z.edgeOf_eq_iff h1.1 h2.1).mp hsame
  rcases hcases with ⟨heq_a, heq_b⟩ | ⟨heq_ab, heq_ba⟩
  · -- Case 1: `a₁.1.1 = a₂.1.1`, so `p` is a closed walk in `Z` with nonzero `walkParity`
    have hne_f : a₁.val.2 ≠ a₂.val.2 := fun hf ↦ hdiff.1 (Subtype.ext (Prod.ext heq_a hf))
    let S := Finset.univ.filter (fun e ↦ walkParity Z p hp e = true)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hne_f
      funext e
      have h0 : walkParity Z p hp e = false := by
        cases hv : walkParity Z p hp e
        · rfl
        · exfalso
          have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [hemp] at this; exact Finset.notMem_empty e this
      have := congrFun hpar e
      change a₂.val.2 e = xor (a₁.val.2 e) (walkParity Z p hp e) at this
      rw [h0, Bool.xor_false] at this
      exact this.symm
    have hSdeg : ∀ u : Z.V, (∃ v, subAdj Z S u v) →
        2 ≤ (Finset.univ.filter (fun v ↦ subAdj Z S u v)).card := by
      intro u ⟨v, huv⟩
      have hpos : 0 < (Finset.univ.filter (fun w ↦ subAdj Z S u w)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      have hmod := walkParity_deg_mod_two Z p hp u
      change (Finset.univ.filter (fun w ↦ subAdj Z S u w)).card % 2 = _ at hmod
      have hclosed : p 0 = p (Fin.last L) := by simp [p, hq0, hqL, heq_a]
      simp only [hclosed, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hmod
      omega
    obtain ⟨k, cyc, hk3, hkS, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z S hSne hSdeg
    have hgt : g < k := by
      by_contra hle; push Not at hle
      exact Z.girth k cyc hk3 hle hkinj (fun i ↦ (hkadj i).1)
    have hSL : S.card ≤ L := card_walkParity_le Z p hp
    omega
  · -- Case 2: `a₁.1.1 = b₂.1.1` and `b₁.1.1 = a₂.1.1`; append edge `(a₂.1.1, a₁.1.1)`
    have hstep_back : Z.adj a₂.val.1 a₁.val.1 := by
      rw [heq_ab]; exact h2.1
    let p' : Fin (L + 1 + 1) → Z.V :=
      fun i ↦ if h : i.val ≤ L then p ⟨i.val, by omega⟩ else a₁.val.1
    have hp' : IsGraphWalk Z.adj p' := by
      intro i
      by_cases hi : i.val < L
      · have h1 : i.val ≤ L := by omega
        have h2 : i.val + 1 ≤ L := by omega
        have ha : p' i.castSucc = p (⟨i.val, hi⟩ : Fin L).castSucc := by simp [p', h1]
        have hb : p' i.succ = p (⟨i.val, hi⟩ : Fin L).succ := by simp [p', h2]
        rw [ha, hb]; exact hp ⟨i.val, hi⟩
      · have heq : i.val = L := by omega
        have h1 : i.val ≤ L := by omega
        have h2 : ¬ (i.val + 1 ≤ L) := by omega
        have ha : p' i.castSucc = a₂.val.1 := by
          have : (⟨i.val, by omega⟩ : Fin (L + 1)) = Fin.last L :=
            Fin.ext (by simp [Fin.last, heq])
          simp [p', h1, this, p, hqL]
        have hb : p' i.succ = a₁.val.1 := by simp [p', h2]
        rw [ha, hb]; exact hstep_back
    have hpar_p' : walkParity Z p' hp' =
        xorVec Z (walkParity Z p hp) (edgeVec Z (Z.edgeOf a₂.val.1 a₁.val.1 hstep_back)) := by
      dsimp only [walkParity]
      congr 1
      · have heq_sub : (fun i : Fin (L + 1) ↦ p' i.castSucc) = p := by
          funext i; simp [p', Nat.le_of_lt_succ i.isLt]
        congr 1
      · congr 1
        have hlast1 : p' (Fin.last L).castSucc = a₂.val.1 := by
          dsimp only [p']
          simp only [Fin.val_castSucc, Fin.val_last, le_refl, ↓reduceDIte]
          exact congrArg (fun x : CoverVert Z ↦ x.val.1) hqL
        have hlast2 : p' (Fin.last (L + 1)) = a₁.val.1 := by simp [p', Fin.last]
        rw [Z.edgeOf_eq_iff]; exact Or.inl ⟨hlast1, hlast2⟩
    -- Check `walkParity Z p' hp' ≠ 0`, otherwise `a₁ = b₂`!
    let S := Finset.univ.filter (fun e ↦ walkParity Z p' hp' e = true)
    have hSne : S.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      apply hdiff.2
      apply Subtype.ext; apply Prod.ext heq_ab
      funext e
      have h0 : walkParity Z p' hp' e = false := by
        cases hv : walkParity Z p' hp' e
        · rfl
        · exfalso
          have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩
          rw [hemp] at this; exact Finset.notMem_empty e this
      have h1e := congrFun hpar e
      change a₂.val.2 e = xor (a₁.val.2 e) (walkParity Z p hp e) at h1e
      have h2e := congrFun hpar_p' e
      rw [h0] at h2e
      have h3e := congrFun h2.2 e
      have hedge_same : Z.edgeOf a₂.val.1 a₁.val.1 hstep_back =
          Z.edgeOf a₂.val.1 b₂.val.1 h2.1 := by
        rw [Z.edgeOf_eq_iff]; exact Or.inl ⟨rfl, heq_ab⟩
      rw [hedge_same] at h2e
      change b₂.val.2 e = xor (a₂.val.2 e) (edgeVec Z (Z.edgeOf a₂.val.1 b₂.val.1 h2.1) e) at h3e
      change false =
          xor (walkParity Z p hp e) (edgeVec Z (Z.edgeOf a₂.val.1 b₂.val.1 h2.1) e) at h2e
      rw [h3e, h1e, Bool.xor_assoc, ← h2e, Bool.xor_false]
    have hSdeg : ∀ u : Z.V, (∃ v, subAdj Z S u v) →
        2 ≤ (Finset.univ.filter (fun v ↦ subAdj Z S u v)).card := by
      intro u ⟨v, huv⟩
      have hpos : 0 < (Finset.univ.filter (fun w ↦ subAdj Z S u w)).card :=
        Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
      have hmod := walkParity_deg_mod_two Z p' hp' u
      change (Finset.univ.filter (fun w ↦ subAdj Z S u w)).card % 2 = _ at hmod
      have hclosed : p' 0 = p' (Fin.last (L + 1)) := by
        simp [p', Fin.last, p, hq0]
      simp only [hclosed, ne_eq, not_true_eq_false, false_and, ↓reduceIte] at hmod
      omega
    obtain ⟨k, cyc, hk3, hkS, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z S hSne hSdeg
    have hgt : g < k := by
      by_contra hle; push Not at hle
      exact Z.girth k cyc hk3 hle hkinj (fun i ↦ (hkadj i).1)
    have hSL : S.card ≤ L + 1 := card_walkParity_le Z p' hp'
    omega

/-- **Forest-Separation Lemma**: if the set `S(a, b) = {e | a.2 e ≠ b.2 e}` of cuts separating
`a, b : CoverVert Z` contains no simple cycle of any length `≥ 3` in `Z`, then there is a walk in
`CoverVert Z` from `a` to `b` of length equal to `S(a, b).card`. -/
theorem cover_forest_sep :
    ∀ (n : ℕ) (a b : CoverVert Z),
      (Finset.univ.filter (fun e : BipartiteEdge Z ↦ a.val.2 e ≠ b.val.2 e)).card = n →
      (∀ (k : ℕ) (_hk3 : 3 ≤ k) (c : Fin k → Z.V), Function.Injective c →
        (∀ i : Fin k, subAdj Z
          (Finset.univ.filter (fun e : BipartiteEdge Z ↦ a.val.2 e ≠ b.val.2 e))
          (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) → False) →
      ∃ (q : Fin (n + 1) → CoverVert Z),
        IsGraphWalk (coverAdj Z) q ∧ q 0 = a ∧ q (Fin.last n) = b := by
  intro n
  induction n with
  | zero =>
    intro a b hcard _
    let S := Finset.univ.filter (fun e : BipartiteEdge Z ↦ a.val.2 e ≠ b.val.2 e)
    have hemp : S = ∅ := Finset.card_eq_zero.mp hcard
    have hf_eq : a.val.2 = b.val.2 := by
      funext e
      by_contra hne
      have : e ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩
      rw [hemp] at this; exact Finset.notMem_empty e this
    -- Prove `a.1.1 = b.1.1` via degree parity of a walk from `a` to `b`
    obtain ⟨L, q, hq, hq0, hqL⟩ := exists_walk_of_reflTransGen (coverAdj_connected Z a b)
    let p : Fin (L + 1) → Z.V := fun i ↦ (q i).val.1
    have hp : IsGraphWalk Z.adj p := fun i ↦ (hq i).1
    have hpar := ambientWalk_parity Z (fun i ↦ (q i).val) hq
    rw [hq0, hqL, hf_eq] at hpar
    have hS_eq : Finset.univ.filter (fun e ↦ walkParity Z p hp e = true) = ∅ := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      have he := congrFun hpar e
      change b.val.2 e = xor (b.val.2 e) (walkParity Z p hp e) at he
      cases hb : b.val.2 e <;> cases hw : walkParity Z p hp e <;> rw [hb, hw] at he <;> simp at he ⊢
    have hdeg0 := walkParity_deg_mod_two Z p hp a.val.1
    rw [hS_eq] at hdeg0
    have huv : a.val.1 = b.val.1 := by
      by_contra hne
      have h0 : p 0 = a.val.1 := by simp [p, hq0]
      have hL : p (Fin.last L) = b.val.1 := by simp [p, hqL]
      rw [h0, hL] at hdeg0
      simp [hne, subAdj] at hdeg0
    have hab : a = b := Subtype.ext (Prod.ext huv hf_eq)
    subst hab
    exact ⟨fun _ ↦ a, fun i ↦ Fin.elim0 i, rfl, rfl⟩
  | succ m ih =>
    intro a b hcard hacyc
    let S := Finset.univ.filter (fun e : BipartiteEdge Z ↦ a.val.2 e ≠ b.val.2 e)
    have hScard : S.card = m + 1 := hcard
    have hSne : S.Nonempty := Finset.card_pos.mp (by omega)
    -- Obtain a walk from `a` to `b` in `CoverVert Z` to determine degree parities in `S`
    obtain ⟨L, q0, hq0_walk, hq0_start, hq0_end⟩ :=
      exists_walk_of_reflTransGen (coverAdj_connected Z a b)
    let p0 : Fin (L + 1) → Z.V := fun i ↦ (q0 i).val.1
    have hp0 : IsGraphWalk Z.adj p0 := fun i ↦ (hq0_walk i).1
    have hpar := ambientWalk_parity Z (fun i ↦ (q0 i).val) hq0_walk
    rw [hq0_start, hq0_end] at hpar
    have hS_par : S = Finset.univ.filter (fun e ↦ walkParity Z p0 hp0 e = true) := by
      ext e
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
      have he := congrFun hpar e
      change b.val.2 e = xor (a.val.2 e) (walkParity Z p0 hp0 e) at he
      cases ha : a.val.2 e <;> cases hb : b.val.2 e <;> cases hw : walkParity Z p0 hp0 e <;>
        rw [ha, hb, hw] at he <;> simp at he ⊢
    -- Since `S` is nonempty and acyclic, some incident vertex `w` has `subAdj S`-degree `1`
    have hleaf : ∃ w : Z.V, (Finset.univ.filter (fun v ↦ subAdj Z S w v)).card = 1 := by
      by_contra hno
      push Not at hno
      have hdeg2 : ∀ u : Z.V, (∃ v, subAdj Z S u v) →
          2 ≤ (Finset.univ.filter (fun v ↦ subAdj Z S u v)).card := by
        intro u ⟨v, huv⟩
        have hpos : 0 < (Finset.univ.filter (fun w ↦ subAdj Z S u w)).card :=
          Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv⟩⟩
        have hne1 := hno u
        omega
      obtain ⟨k, cyc, hk3, _, hkinj, hkadj⟩ := exists_simpleCycle_of_deg_ge_two Z S hSne hdeg2
      exact hacyc k hk3 cyc hkinj hkadj
    obtain ⟨w, hw1⟩ := hleaf
    have hw_mod := walkParity_deg_mod_two Z p0 hp0 w
    rw [← hS_par, hw1] at hw_mod
    have hp0_start : p0 0 = a.val.1 := by simp [p0, hq0_start]
    have hp0_end : p0 (Fin.last L) = b.val.1 := by simp [p0, hq0_end]
    rw [hp0_start, hp0_end] at hw_mod
    have hw_end : a.val.1 ≠ b.val.1 ∧ (w = a.val.1 ∨ w = b.val.1) := by
      by_contra hnot
      simp [hnot] at hw_mod
    -- In fact `a.1.1` itself has odd degree ≥ 1, so there is an edge `e ∈ S` incident to `a.1.1`!
    have ha_odd := walkParity_deg_mod_two Z p0 hp0 a.val.1
    rw [← hS_par, hp0_start, hp0_end] at ha_odd
    simp only [hw_end.1, ne_eq, not_false_eq_true, true_or, and_self, ↓reduceIte] at ha_odd
    have ha_pos : 0 < (Finset.univ.filter (fun v ↦ subAdj Z S a.val.1 v)).card := by omega
    obtain ⟨u, hu⟩ := Finset.card_pos.mp ha_pos
    rcases (Finset.mem_filter.mp hu).2 with ⟨hadj_au, heS⟩
    let e := Z.edgeOf a.val.1 u hadj_au
    let a' : CoverVert Z := ⟨(u, xorVec Z a.val.2 (edgeVec Z e)),
      Relation.ReflTransGen.tail a.property ⟨hadj_au, rfl⟩⟩
    have haa' : coverAdj Z a a' := ⟨hadj_au, rfl⟩
    let S' := Finset.univ.filter (fun e' : BipartiteEdge Z ↦ a'.val.2 e' ≠ b.val.2 e')
    have hS'_eq : S' = S.erase e := by
      ext e'
      simp only [S', S, Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
      change xor (a.val.2 e') (decide (e' = e)) ≠ b.val.2 e' ↔ e' ≠ e ∧ a.val.2 e' ≠ b.val.2 e'
      by_cases hEq : e' = e
      · subst hEq
        have hne_ab : a.val.2 e ≠ b.val.2 e := (Finset.mem_filter.mp heS).2
        cases ha' : a.val.2 e <;> cases hb' : b.val.2 e <;>
          rw [ha', hb'] at hne_ab <;> simp at hne_ab ⊢
      · simp [hEq]
    have hS'_card : S'.card = m := by
      rw [hS'_eq, Finset.card_erase_of_mem heS]; omega
    have hS'_acyc : ∀ (k : ℕ) (_hk3 : 3 ≤ k) (c : Fin k → Z.V), Function.Injective c →
        (∀ i : Fin k, subAdj Z S' (c i) (c ⟨(i.val + 1) % k, Nat.mod_lt _ (by omega)⟩)) →
            False := by
      intro k hk3 c hkinj hkadj
      refine hacyc k hk3 c hkinj fun i ↦ ⟨(hkadj i).1, ?_⟩
      exact Finset.erase_subset e S (hS'_eq ▸ (hkadj i).2)
    obtain ⟨q', hq'_walk, hq'0, hq'm⟩ := ih a' b hS'_card hS'_acyc
    let q : Fin (m + 1 + 1) → CoverVert Z :=
      fun i ↦ if h : i.val = 0 then a else q' ⟨i.val - 1, by omega⟩
    have hq_walk : IsGraphWalk (coverAdj Z) q := by
      intro i
      by_cases hi : i = 0
      · subst hi
        have h0 : q (0 : Fin (m + 1)).castSucc = a := by simp [q]
        have h1 : q (0 : Fin (m + 1)).succ = q' 0 := by simp [q]
        rw [h0, h1, hq'0]; exact haa'
      · have hi0 : i.val ≠ 0 := fun h ↦ hi (Fin.ext h)
        have hne : i.val + 1 ≠ 0 := by omega
        have h0 : q i.castSucc = q' (⟨i.val - 1, by omega⟩ : Fin m).castSucc := by
          simp only [q, Fin.val_castSucc, hi0, ↓reduceDIte]
          rfl
        have h1 : q i.succ = q' (⟨i.val - 1, by omega⟩ : Fin m).succ := by
          simp only [q, Fin.val_succ, hne, ↓reduceDIte]
          congr 1
          exact Fin.ext (by simp; omega)
        rw [h0, h1]; exact hq'_walk ⟨i.val - 1, by omega⟩
    refine ⟨q, hq_walk, by simp [q], ?_⟩
    have hne : m + 1 ≠ 0 := by omega
    have hidx : (⟨m + 1 - 1, by omega⟩ : Fin (m + 1)) = Fin.last m := Fin.ext (by simp [Fin.last])
    simp only [q, Fin.val_last, hne, ↓reduceDIte, hidx]
    exact hq'm

end CoverGeometry

end Group
