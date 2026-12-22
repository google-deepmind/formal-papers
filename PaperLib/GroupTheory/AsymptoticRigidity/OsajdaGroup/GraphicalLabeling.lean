module

public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.CoverGraph
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.GraphicalPres
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LocalLemma
public import PaperLib.GroupTheory.AsymptoticRigidity.OsajdaGroup.LogGirthGraph

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Asymmetric LLL Graphical $C'(1/48)$ Labeling of Homology Covers

Constructs the explicit finite-alphabet graphical small-cancellation presentation
`Group.osajdaPresentation` over `Group.OsajdaAlpha := Fin 5 × Fin (100 ^ 70)` whose `k`-th relator
graph is the universal $\mathbb{Z}/2\mathbb{Z}$-homology cover `Group.CoverVert (osajdaBaseGraph k)`
with girth `> 48 * (k + 2)` and small-cancellation parameter `smallCancFactor = 48`.

## Strategy

1. Each base graph `Z_k := osajdaBaseGraph k` has girth `> g_k = 24 * (k + 2)` and
   `|V(Z_k)| ≤ 2 * 100 ^ (g_k + 1)`.
2. For any edge-labeling `φ : BipartiteEdge Z_k → Fin (100 ^ 70)`, orienting each undirected edge
   `false → true` with letter `((Z_k.color u v, φ e), !(Z_k.side u))` is automatically folded
   and symmetric because `Z_k` is bipartite and properly `5`-edge-colored.
3. Inductively over `k : ℕ`, the Asymmetric Lovász Local Lemma
   (`Finset.exists_forall_not_of_asymmetricLLL`) produces `φ_k` avoiding:
   - **Type A**: two distinct reduced walks of length `L_k = k + 2` in `Z_k` with the same word.
   - **Type B**: a reduced walk of length `L_j = j + 2` in `Z_k` matching the word of some reduced
     walk of length `L_j` in `Z_j` (`j < k`).
4. Pulling `φ_k` back along `coverProj (Z_k) : CoverVert Z_k → Z_k` yields a
   `CoverDeck (Z_k)`-invariant folded graphical `C'(1/48)` presentation.

## Main declarations

* `Group.OsajdaAlpha`: finite alphabet `Fin 5 × Fin (100 ^ 70)`.
* `Group.osajdaBaseGraph`: sequence of logarithmic-girth bipartite base graphs `Z_k`.
* `Group.osajdaColoring`: coherent LLL edge-labelings on `Z_k`.
* `Group.osajdaPresentation`: folded graphical `C'(1/48)` presentation over `OsajdaAlpha`.
-/

@[expose] public section

namespace Group

section ParametersAndDirectedLabels

/-- Fixed finite generating alphabet `Fin 5 × Fin (100 ^ 70)` for the Osajda presentation. -/
abbrev OsajdaAlpha : Type := Fin 5 × Fin (100 ^ 70)

/-- Base girth parameter `g_k = 24 * (k + 2)` of the `k`-th base graph `Z_k`. -/
def osajdaGirthParam (k : ℕ) : ℕ := 24 * (k + 2)

/-- Simplification equation for `osajdaGirthParam`. -/
@[simp] theorem osajdaGirthParam_def (k : ℕ) : osajdaGirthParam k = 24 * (k + 2) := rfl

/-- Small-cancellation piece threshold `L_k = k + 2` for the `k`-th base graph `Z_k`. -/
def osajdaPieceLen (k : ℕ) : ℕ := k + 2

/-- Simplification equation for `osajdaPieceLen`. -/
@[simp] theorem osajdaPieceLen_def (k : ℕ) : osajdaPieceLen k = k + 2 := rfl

/-- Sequence of logarithmic-girth bipartite base graphs `Z_k` with girth `> 24 * (k + 2)`. -/
noncomputable def osajdaBaseGraph (k : ℕ) : LogGirthBipartiteGraph (osajdaGirthParam k) :=
  Classical.choice (exists_logGirthBipartiteGraph (osajdaGirthParam k))

/-- Directed edge label on `Z` induced by an undirected edge coloring `φ`. -/
def dirLbl {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (φ : BipartiteEdge Z → Fin (100 ^ 70)) (u v : Z.V) : OsajdaAlpha × Bool :=
  if h : Z.adj u v then ((Z.color u v, φ (Z.edgeOf u v h)), !(Z.side u)) else ((0, 0), true)

/-- `dirLbl` flips orientation when reversing an edge. -/
theorem dirLbl_symm {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (φ : BipartiteEdge Z → Fin (100 ^ 70)) {u v : Z.V} (h : Z.adj u v) :
    dirLbl Z φ v u = flipLetter (dirLbl Z φ u v) := by
  have hvu : Z.adj v u := Z.symm u v h
  simp only [dirLbl, h, hvu, ↓reduceDIte, flipLetter_def]
  have hcol : Z.color v u = Z.color u v := (Z.color_symm u v h).symm
  have hedge : Z.edgeOf v u hvu = Z.edgeOf u v h := Z.edgeOf_symm h
  have hside : (!(Z.side v)) = !(!(Z.side u)) := by
    have hbip := Z.bipartite u v h
    cases hu : Z.side u <;> cases hv : Z.side v <;> simp_all
  rw [hcol, hedge, hside]

/-- `dirLbl` is automatically folded for every edge coloring `φ`. -/
theorem dirLbl_folded {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (φ : BipartiteEdge Z → Fin (100 ^ 70)) {u v₁ v₂ : Z.V}
    (h1 : Z.adj u v₁) (h2 : Z.adj u v₂)
    (hlbl : dirLbl Z φ u v₁ = dirLbl Z φ u v₂) : v₁ = v₂ := by
  simp only [dirLbl, h1, h2, ↓reduceDIte] at hlbl
  have hcol : Z.color u v₁ = Z.color u v₂ := congrArg (fun x ↦ x.1.1) hlbl
  exact Z.color_proper u v₁ v₂ h1 h2 hcol

/-- Extracting step equality from equality of `walkWord` lists via `walkWord_def`. -/
private lemma walkWord_step_eq {V₁ V₂ S : Type*}
    {lbl₁ : V₁ → V₁ → S × Bool} {lbl₂ : V₂ → V₂ → S × Bool} {L : ℕ}
    {q₁ : Fin (L + 1) → V₁} {q₂ : Fin (L + 1) → V₂}
    (hw : walkWord lbl₁ q₁ = walkWord lbl₂ q₂) (j : Fin L) :
    lbl₁ (q₁ j.castSucc) (q₁ j.succ) = lbl₂ (q₂ j.castSucc) (q₂ j.succ) := by
  have hlen1 : j.val < (walkWord lbl₁ q₁).length := by simp
  have hlen2 : j.val < (walkWord lbl₂ q₂).length := by simp
  have hget : (walkWord lbl₁ q₁)[j.val]'hlen1 = (walkWord lbl₂ q₂)[j.val]'hlen2 := by simp [hw]
  simpa [walkWord_def] using hget

/-- Two walks in `Z` with the same `dirLbl`-word that agree at any single index coincide
everywhere. -/
theorem walk_eq_of_dirLbl_eq_at {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (φ : BipartiteEdge Z → Fin (100 ^ 70)) {L : ℕ}
    {q₁ q₂ : Fin (L + 1) → Z.V}
    (h1 : IsGraphWalk Z.adj q₁) (h2 : IsGraphWalk Z.adj q₂)
    (hw : walkWord (dirLbl Z φ) q₁ = walkWord (dirLbl Z φ) q₂)
    {i₀ : Fin (L + 1)} (hi₀ : q₁ i₀ = q₂ i₀) : q₁ = q₂ := by
  have hstep : ∀ (j : Fin L),
      dirLbl Z φ (q₁ j.castSucc) (q₁ j.succ) = dirLbl Z φ (q₂ j.castSucc) (q₂ j.succ) :=
    fun j ↦ walkWord_step_eq hw j
  have hfwd : ∀ d : ℕ, (hd : i₀.val + d ≤ L) →
      q₁ ⟨i₀.val + d, by omega⟩ = q₂ ⟨i₀.val + d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hi₀
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let j : Fin L := ⟨i₀.val + d, by omega⟩
      have hs := hstep j
      have ha1 : Z.adj (q₂ j.castSucc) (q₁ j.succ) := by
        have := h1 j; simpa [j, hprev] using this
      have ha2 : Z.adj (q₂ j.castSucc) (q₂ j.succ) := h2 j
      have hlbl : dirLbl Z φ (q₂ j.castSucc) (q₁ j.succ) =
          dirLbl Z φ (q₂ j.castSucc) (q₂ j.succ) := by
        simpa [j, hprev] using hs
      exact dirLbl_folded Z φ ha1 ha2 hlbl
  have hbwd : ∀ d : ℕ, (hd : d ≤ i₀.val) →
      q₁ ⟨i₀.val - d, by omega⟩ = q₂ ⟨i₀.val - d, by omega⟩ := by
    intro d
    induction d with
    | zero => intro _; simpa using hi₀
    | succ d ih =>
      intro hd
      have hprev := ih (by omega)
      let j : Fin L := ⟨i₀.val - (d + 1), by omega⟩
      have hjsucc : j.succ = ⟨i₀.val - d, by omega⟩ := Fin.ext (by simp [j]; omega)
      have hs := hstep j
      have hsym1 : dirLbl Z φ (q₁ j.succ) (q₁ j.castSucc) =
          flipLetter (dirLbl Z φ (q₁ j.castSucc) (q₁ j.succ)) := dirLbl_symm Z φ (h1 j)
      have hsym2 : dirLbl Z φ (q₂ j.succ) (q₂ j.castSucc) =
          flipLetter (dirLbl Z φ (q₂ j.castSucc) (q₂ j.succ)) := dirLbl_symm Z φ (h2 j)
      have hlbl_rev : dirLbl Z φ (q₁ j.succ) (q₁ j.castSucc) =
          dirLbl Z φ (q₂ j.succ) (q₂ j.castSucc) := by rw [hsym1, hsym2, hs]
      rw [hjsucc, hprev] at hlbl_rev
      have ha1 : Z.adj (q₂ ⟨i₀.val - d, by omega⟩) (q₁ j.castSucc) := by
        have := Z.symm _ _ (h1 j); rwa [hjsucc, hprev] at this
      have ha2 : Z.adj (q₂ ⟨i₀.val - d, by omega⟩) (q₂ j.castSucc) := by
        have := Z.symm _ _ (h2 j); rwa [hjsucc] at this
      exact dirLbl_folded Z φ ha1 ha2 hlbl_rev
  funext ⟨k, hk⟩
  by_cases hge : i₀.val ≤ k
  · have h := hfwd (k - i₀.val) (by omega)
    simpa [Nat.add_sub_cancel' hge] using h
  · have h := hbwd (i₀.val - k) (by omega)
    have hsub : i₀.val - (i₀.val - k) = k := by omega
    simpa [hsub] using h

/-- If two distinct walks of length `L` in `Z` read the same `dirLbl`-word, then at every step
`i : Fin L` they traverse distinct undirected edges. -/
theorem edgeOf_ne_of_ne_walk_same_word {g : ℕ} (Z : LogGirthBipartiteGraph g)
    (φ : BipartiteEdge Z → Fin (100 ^ 70)) {L : ℕ}
    {q₁ q₂ : Fin (L + 1) → Z.V}
    (h1 : IsGraphWalk Z.adj q₁) (h2 : IsGraphWalk Z.adj q₂)
    (hne : q₁ ≠ q₂) (hw : walkWord (dirLbl Z φ) q₁ = walkWord (dirLbl Z φ) q₂)
    (i : Fin L) :
    Z.edgeOf (q₁ i.castSucc) (q₁ i.succ) (h1 i) ≠
      Z.edgeOf (q₂ i.castSucc) (q₂ i.succ) (h2 i) := by
  intro heq
  have hstep := walkWord_step_eq hw i
  simp only [dirLbl, h1 i, h2 i, ↓reduceDIte] at hstep
  have hside : Z.side (q₁ i.castSucc) = Z.side (q₂ i.castSucc) := by
    have hs := congrArg Prod.snd hstep
    cases ha : Z.side (q₁ i.castSucc) <;> cases hb : Z.side (q₂ i.castSucc) <;> simp_all
  rcases (Z.edgeOf_eq_iff (h1 i) (h2 i)).mp heq with ⟨hstart, _⟩ | ⟨hswap, _⟩
  · exact hne (walk_eq_of_dirLbl_eq_at Z φ h1 h2 hw hstart)
  · have hbip := Z.bipartite _ _ (h2 i)
    rw [← hswap] at hbip
    exact hbip hside.symm

end ParametersAndDirectedLabels

section ShortReducedWalks

variable {g : ℕ} (Z : LogGirthBipartiteGraph g)

/-- Reduced walks of length `L` in `Z`. -/
abbrev RedWalk (L : ℕ) : Type :=
  {q : Fin (L + 1) → Z.V // IsGraphWalk Z.adj q ∧ IsReducedWalk q}

/-- Classical `Fintype` instance on `RedWalk Z L`. -/
noncomputable instance instFintypeRedWalk (L : ℕ) : Fintype (RedWalk Z L) := by
  classical
  exact inferInstance

/-- Every reduced walk of length `L ≤ g` in `Z` visits all vertices distinctly. -/
theorem reducedWalk_injective_of_le_girth {L : ℕ} (hLg : L ≤ g)
    {q : Fin (L + 1) → Z.V} (hq : IsGraphWalk Z.adj q) (hred : IsReducedWalk q) :
    Function.Injective q := by
  by_contra hnot
  have hex : ∃ d : ℕ, 0 < d ∧ ∃ (i : ℕ) (h : i + d ≤ L),
      q ⟨i, by omega⟩ = q ⟨i + d, by omega⟩ := by
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨a, b, hab, hne⟩ := hnot
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine ⟨b.val - a.val, by omega, a.val, by omega, ?_⟩
      have heq : (⟨a.val + (b.val - a.val), by omega⟩ : Fin (L + 1)) = b := Fin.ext (by simp; omega)
      rw [heq]; exact hab
    · refine ⟨a.val - b.val, by omega, b.val, by omega, ?_⟩
      have heq : (⟨b.val + (a.val - b.val), by omega⟩ : Fin (L + 1)) = a := Fin.ext (by simp; omega)
      rw [heq]; exact hab.symm
  classical
  let d : ℕ := Nat.find hex
  obtain ⟨hd_pos, i₀, hi₀L, hqi⟩ : 0 < d ∧ ∃ (i : ℕ) (h : i + d ≤ L),
      q ⟨i, by omega⟩ = q ⟨i + d, by omega⟩ := Nat.find_spec hex
  have hd_min : ∀ d' < d, ¬ (0 < d' ∧ ∃ (i : ℕ) (h : i + d' ≤ L),
      q ⟨i, by omega⟩ = q ⟨i + d', by omega⟩) := fun d' hlt ↦ Nat.find_min hex hlt
  have hd_ge3 : 3 ≤ d := by
    by_contra hlt3
    have hcases : d = 1 ∨ d = 2 := by omega
    rcases hcases with h1 | h2
    · have hstep := hq ⟨i₀, by omega⟩
      have heq : (⟨i₀ + 1, by omega⟩ : Fin (L + 1)) = ⟨i₀ + d, by omega⟩ :=
        Fin.ext (by simp [h1])
      have : q ⟨i₀, by omega⟩ = q ⟨i₀ + 1, by omega⟩ := by rw [heq]; exact hqi
      exact Z.irrefl _ (by simpa [Fin.castSucc_mk, Fin.succ_mk, ← this] using hstep)
    · have hback := hred i₀ (by omega)
      have heq : (⟨i₀ + 2, by omega⟩ : Fin (L + 1)) = ⟨i₀ + d, by omega⟩ :=
        Fin.ext (by simp [h2])
      rw [← heq] at hqi
      exact hback hqi
  let c : Fin d → Z.V := fun t ↦ q ⟨i₀ + t.val, by omega⟩
  have hcinj : Function.Injective c := by
    intro a b hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
    · refine hd_min (b.val - a.val) (by omega) ⟨by omega, i₀ + a.val, by omega, ?_⟩
      have heq :
          (⟨i₀ + a.val + (b.val - a.val), by omega⟩ : Fin (L + 1)) = ⟨i₀ + b.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq]; exact hab
    · refine hd_min (a.val - b.val) (by omega) ⟨by omega, i₀ + b.val, by omega, ?_⟩
      have heq :
          (⟨i₀ + b.val + (a.val - b.val), by omega⟩ : Fin (L + 1)) = ⟨i₀ + a.val, by omega⟩ :=
        Fin.ext (by simp; omega)
      rw [heq]; exact hab.symm
  have hcadj : ∀ t : Fin d, Z.adj (c t) (c ⟨(t.val + 1) % d, Nat.mod_lt _ (by omega)⟩) := by
    intro t
    have hstep := hq ⟨i₀ + t.val, by omega⟩
    by_cases hlast : t.val + 1 < d
    · have hmod : (t.val + 1) % d = t.val + 1 := Nat.mod_eq_of_lt hlast
      simpa [c, hmod, Fin.castSucc_mk, Fin.succ_mk, Nat.add_assoc] using hstep
    · have heq : t.val + 1 = d := by omega
      have hmod : (t.val + 1) % d = 0 := by rw [heq, Nat.mod_self]
      have h1 : (⟨i₀ + t.val + 1, by omega⟩ : Fin (L + 1)) = ⟨i₀ + d, by omega⟩ :=
        Fin.ext (by simp; omega)
      have h2 : (⟨i₀ + 0, by omega⟩ : Fin (L + 1)) = ⟨i₀, by omega⟩ := Fin.ext (by simp)
      simp only [c, hmod, h2, hqi]
      simpa [Fin.castSucc_mk, Fin.succ_mk, h1] using hstep
  exact Z.girth d c hd_ge3 (by omega) hcinj hcadj

/-- Every reduced walk of length `L ≤ g` in `Z` traverses all undirected edges distinctly. -/
theorem reducedWalk_edges_injective {L : ℕ} (hLg : L ≤ g)
    {q : Fin (L + 1) → Z.V} (hq : IsGraphWalk Z.adj q) (hred : IsReducedWalk q) :
    Function.Injective (fun i : Fin L ↦ Z.edgeOf (q i.castSucc) (q i.succ) (hq i)) := by
  have hinj := reducedWalk_injective_of_le_girth Z hLg hq hred
  intro i j hij
  rcases (Z.edgeOf_eq_iff (hq i) (hq j)).mp hij with ⟨h1, _⟩ | ⟨h1, h2⟩
  · exact Fin.ext (by simpa using congrArg Fin.val (hinj h1))
  · have ha := congrArg Fin.val (hinj h1)
    have hb := congrArg Fin.val (hinj h2)
    simp only [Fin.val_castSucc, Fin.val_succ] at ha hb
    omega

/-- Upper bound `|RedWalk Z L| ≤ |Z.V| * 5 ^ L`. -/
theorem card_redWalk_le (L : ℕ) :
    Fintype.card (RedWalk Z L) ≤ Fintype.card Z.V * 5 ^ L := by
  let encode : RedWalk Z L → Z.V × (Fin L → Fin 5) :=
    fun q ↦ (q.val 0, fun i ↦ Z.color (q.val i.castSucc) (q.val i.succ))
  have hinj : Function.Injective encode := by
    intro q₁ q₂ heq
    have h0 : q₁.val 0 = q₂.val 0 := congrArg Prod.fst heq
    have hcol : ∀ i : Fin L,
        Z.color (q₁.val i.castSucc) (q₁.val i.succ) = Z.color (q₂.val i.castSucc) (q₂.val i.succ) :=
      fun i ↦ congrFun (congrArg Prod.snd heq) i
    apply Subtype.ext
    funext ⟨k, hk⟩
    induction k with
    | zero => exact h0
    | succ m ih =>
      have hprev : q₁.val ⟨m, by omega⟩ = q₂.val ⟨m, by omega⟩ := ih (by omega)
      let j : Fin L := ⟨m, by omega⟩
      have hc := hcol j
      have ha1 : Z.adj (q₂.val j.castSucc) (q₁.val j.succ) := by
        have := q₁.property.1 j; simpa [j, hprev] using this
      have ha2 : Z.adj (q₂.val j.castSucc) (q₂.val j.succ) := q₂.property.1 j
      have hc' : Z.color (q₂.val j.castSucc) (q₁.val j.succ) =
          Z.color (q₂.val j.castSucc) (q₂.val j.succ) := by simpa [j, hprev] using hc
      exact Z.color_proper _ _ _ ha1 ha2 hc'
  calc Fintype.card (RedWalk Z L)
      ≤ Fintype.card (Z.V × (Fin L → Fin 5)) := Fintype.card_le_of_injective encode hinj
    _ = Fintype.card Z.V * 5 ^ L := by simp [Fintype.card_prod, Fintype.card_pi]

/-- Set of undirected edges traversed by a walk `q`. -/
def walkEdges {L : ℕ} (q : RedWalk Z L) : Finset (BipartiteEdge Z) :=
  Finset.univ.image (fun i : Fin L ↦ Z.edgeOf (q.val i.castSucc) (q.val i.succ) (q.property.1 i))

/-- Number of reduced walks of length `L ≥ 1` traversing a fixed edge `e` is at most
`L * 2 * 5 ^ L`. -/
theorem card_redWalk_through_edge_le (L : ℕ) (e : BipartiteEdge Z) :
    (Finset.univ.filter (fun q : RedWalk Z L ↦ e ∈ walkEdges Z q)).card ≤ L * 2 * 5 ^ L := by
  classical
  let T := Finset.univ.filter (fun q : RedWalk Z L ↦ e ∈ walkEdges Z q)
  let encode : {q : RedWalk Z L // q ∈ T} → Fin L × Bool × (Fin L → Fin 5) := fun ⟨q, hq⟩ ↦
    let hex : ∃ i : Fin L, Z.edgeOf (q.val i.castSucc) (q.val i.succ) (q.property.1 i) = e :=
      Finset.mem_image.mp (Finset.mem_filter.mp hq).2 |>.imp fun i hi ↦ hi.2
    let t := hex.choose
    (t, Z.side (q.val t.castSucc), fun i ↦ Z.color (q.val i.castSucc) (q.val i.succ))
  have hinj : Function.Injective encode := by
    intro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ heq
    have hex1 : ∃ i : Fin L, Z.edgeOf (q₁.val i.castSucc) (q₁.val i.succ) (q₁.property.1 i) = e :=
      Finset.mem_image.mp (Finset.mem_filter.mp hq₁).2 |>.imp fun i hi ↦ hi.2
    have hex2 : ∃ i : Fin L, Z.edgeOf (q₂.val i.castSucc) (q₂.val i.succ) (q₂.property.1 i) = e :=
      Finset.mem_image.mp (Finset.mem_filter.mp hq₂).2 |>.imp fun i hi ↦ hi.2
    set t₁ := hex1.choose
    set t₂ := hex2.choose
    have ht : t₁ = t₂ := congrArg Prod.fst heq
    have hside : Z.side (q₁.val t₁.castSucc) = Z.side (q₂.val t₂.castSucc) :=
      congrArg (fun x ↦ x.2.1) heq
    have hcol : ∀ i : Fin L,
        Z.color (q₁.val i.castSucc) (q₁.val i.succ) = Z.color (q₂.val i.castSucc) (q₂.val i.succ) :=
      fun i ↦ congrFun (congrArg (fun x ↦ x.2.2) heq) i
    have hedge1 : Z.edgeOf (q₁.val t₁.castSucc) (q₁.val t₁.succ) (q₁.property.1 t₁) = e :=
      hex1.choose_spec
    have hedge2 : Z.edgeOf (q₂.val t₂.castSucc) (q₂.val t₂.succ) (q₂.property.1 t₂) = e :=
      hex2.choose_spec
    have hmatch : q₁.val t₁.castSucc = q₂.val t₁.castSucc := by
      have he12 : Z.edgeOf (q₁.val t₁.castSucc) (q₁.val t₁.succ) (q₁.property.1 t₁) =
          Z.edgeOf (q₂.val t₁.castSucc) (q₂.val t₁.succ) (q₂.property.1 t₁) := by
        rw [hedge1, ← hedge2, ht]
      rcases (Z.edgeOf_eq_iff (q₁.property.1 t₁) (q₂.property.1 t₁)).mp he12 with
          ⟨ha, _⟩ | ⟨hswap, _⟩
      · exact ha
      · exfalso
        have hbip := Z.bipartite _ _ (q₂.property.1 t₁)
        rw [← hswap] at hbip
        rw [← ht] at hside
        exact hbip hside.symm
    have hfwd : ∀ d : ℕ, (hd : t₁.val + d ≤ L) →
        q₁.val ⟨t₁.val + d, by omega⟩ = q₂.val ⟨t₁.val + d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact hmatch
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let j : Fin L := ⟨t₁.val + d, by omega⟩
        have hc := hcol j
        have ha1 : Z.adj (q₂.val j.castSucc) (q₁.val j.succ) := by
          have := q₁.property.1 j; simpa [j, hprev] using this
        have ha2 : Z.adj (q₂.val j.castSucc) (q₂.val j.succ) := q₂.property.1 j
        have hc' : Z.color (q₂.val j.castSucc) (q₁.val j.succ) =
            Z.color (q₂.val j.castSucc) (q₂.val j.succ) := by simpa [j, hprev] using hc
        exact Z.color_proper _ _ _ ha1 ha2 hc'
    have hbwd : ∀ d : ℕ, (hd : d ≤ t₁.val) →
        q₁.val ⟨t₁.val - d, by omega⟩ = q₂.val ⟨t₁.val - d, by omega⟩ := by
      intro d
      induction d with
      | zero => intro _; exact hmatch
      | succ d ih =>
        intro hd
        have hprev := ih (by omega)
        let j : Fin L := ⟨t₁.val - (d + 1), by omega⟩
        have hjsucc : j.succ = ⟨t₁.val - d, by omega⟩ := Fin.ext (by simp [j]; omega)
        have hc := hcol j
        have hc1 := Z.color_symm _ _ (q₁.property.1 j)
        have hc2 := Z.color_symm _ _ (q₂.property.1 j)
        have hc' : Z.color (q₂.val ⟨t₁.val - d, by omega⟩) (q₁.val j.castSucc) =
            Z.color (q₂.val ⟨t₁.val - d, by omega⟩) (q₂.val j.castSucc) := by
          rw [← hjsucc, ← hc2, ← hc, hc1, hjsucc, hprev]
        have ha1 : Z.adj (q₂.val ⟨t₁.val - d, by omega⟩) (q₁.val j.castSucc) := by
          have := Z.symm _ _ (q₁.property.1 j); rwa [hjsucc, hprev] at this
        have ha2 : Z.adj (q₂.val ⟨t₁.val - d, by omega⟩) (q₂.val j.castSucc) := by
          have := Z.symm _ _ (q₂.property.1 j); rwa [hjsucc] at this
        exact Z.color_proper _ _ _ ha1 ha2 hc'
    apply Subtype.ext; apply Subtype.ext
    funext ⟨k, hk⟩
    by_cases hge : t₁.val ≤ k
    · simpa [Nat.add_sub_cancel' hge] using hfwd (k - t₁.val) (by omega)
    · have hsub : t₁.val - (t₁.val - k) = k := by omega
      simpa [hsub] using hbwd (t₁.val - k) (by omega)
  calc T.card = Fintype.card {q : RedWalk Z L // q ∈ T} := (Fintype.card_coe T).symm
    _ ≤ Fintype.card (Fin L × Bool × (Fin L → Fin 5)) := Fintype.card_le_of_injective encode hinj
    _ = L * 2 * 5 ^ L := by simp [Fintype.card_prod, Fintype.card_pi, mul_assoc]

end ShortReducedWalks

section ProbabilityHelpers

/-- Clean formulation of the injective-pairs constraint bound using total functions on `A`
restricted outside `U`. -/
private lemma card_valid_pairs_sub {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ) (hM : 0 < M) {L : ℕ} (e f : Fin L → A)
    (he : Function.Injective e) (hf : Function.Injective f) (hne : ∀ i, e i ≠ f i) :
    ∀ (n : ℕ) (U : Finset A) (S : Finset (Fin L)),
      S.card ≤ n → (∀ i ∈ S, e i ∈ U ∧ f i ∈ U) →
      (Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S, φ (e i) = φ (f i)))).card *
          M ^ ((S.card + 1) / 2) ≤ M ^ U.card := by
  intro n
  induction n with
  | zero =>
    intro U S hSn _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSn)
    subst hS0
    simp only [Finset.card_empty, Nat.zero_add, Nat.reduceDiv, pow_zero, mul_one,
      Finset.notMem_empty, false_implies, implies_true, and_true]
    let valid := Finset.univ.filter (fun φ : A → Fin M ↦ ∀ a, a ∉ U → φ a = ⟨0, hM⟩)
    let res : {φ : A → Fin M // φ ∈ valid} → (U → Fin M) := fun φ x ↦ φ.val x.val
    have hinj : Function.Injective res := by
      intro φ₁ φ₂ heq
      apply Subtype.ext; funext a
      by_cases ha : a ∈ U
      · exact congrFun heq ⟨a, ha⟩
      · exact ((Finset.mem_filter.mp φ₁.property).2 a ha).trans
          ((Finset.mem_filter.mp φ₂.property).2 a ha).symm
    calc valid.card = Fintype.card {φ : A → Fin M // φ ∈ valid} := (Fintype.card_coe valid).symm
      _ ≤ Fintype.card (U → Fin M) := Fintype.card_le_of_injective res hinj
      _ = M ^ U.card := by simp [Fintype.card_pi]
  | succ m ih =>
    intro U S hSn hSU
    by_cases hS0 : S = ∅
    · subst hS0
      exact ih U ∅ (Nat.zero_le m) (by simp)
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS0
      let a₀ := e i₀
      have ha₀U : a₀ ∈ U := (hSU i₀ hi₀).1
      let U' := U.erase a₀
      let S' := S.filter (fun j ↦ e j ≠ a₀ ∧ f j ≠ a₀)
      have hS'_sub : S' ⊆ S := Finset.filter_subset _ _
      have hi₀_not : i₀ ∉ S' := by simp [S', a₀]
      have hS'_lt : S'.card < S.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hS'_sub, fun h ↦ hi₀_not (h ▸ hi₀)⟩)
      have hdrop : S.card ≤ S'.card + 2 := by
        let badE := S.filter (fun j ↦ e j = a₀)
        let badF := S.filter (fun j ↦ f j = a₀)
        have hbadE : badE.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
          exact he ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
        have hbadF : badF.card ≤ 1 := by
          refine Finset.card_le_one.mpr fun j₁ hj₁ j₂ hj₂ ↦ ?_
          exact hf ((Finset.mem_filter.mp hj₁).2.trans (Finset.mem_filter.mp hj₂).2.symm)
        have hcov : S ⊆ S' ∪ (badE ∪ badF) := by
          intro j hj
          by_cases h1 : e j = a₀
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_filter.mpr ⟨hj, h1⟩))
          · by_cases h2 : f j = a₀
            · exact Finset.mem_union_right _ (Finset.mem_union_right _
                (Finset.mem_filter.mpr ⟨hj, h2⟩))
            · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1, h2⟩)
        calc S.card ≤ (S' ∪ (badE ∪ badF)).card := Finset.card_le_card hcov
          _ ≤ S'.card + (badE ∪ badF).card := Finset.card_union_le _ _
          _ ≤ S'.card + (badE.card + badF.card) := Nat.add_le_add_left (Finset.card_union_le _ _) _
          _ ≤ S'.card + 2 := by omega
      have hS'U' : ∀ j ∈ S', e j ∈ U' ∧ f j ∈ U' := by
        intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjS, hne1, hne2⟩
        exact ⟨Finset.mem_erase.mpr ⟨hne1, (hSU j hjS).1⟩,
          Finset.mem_erase.mpr ⟨hne2, (hSU j hjS).2⟩⟩
      let V := Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S, φ (e i) = φ (f i)))
      let V' := Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U' → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S', φ (e i) = φ (f i)))
      have hVV' : V.card ≤ V'.card := by
        let toV' : (A → Fin M) → (A → Fin M) := fun φ a ↦ if a = a₀ then ⟨0, hM⟩ else φ a
        refine Finset.card_le_card_of_injOn toV' ?_ ?_
        · intro φ hφ
          rcases (Finset.mem_filter.mp hφ).2 with ⟨hout, hcons⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro a ha
            by_cases ha0 : a = a₀
            · simp [toV', ha0]
            · have haU : a ∉ U := fun h ↦ ha (Finset.mem_erase.mpr ⟨ha0, h⟩)
              simp [toV', ha0, hout a haU]
          · intro j hj
            rcases Finset.mem_filter.mp hj with ⟨hjS, hne1, hne2⟩
            simp [toV', hne1, hne2, hcons j hjS]
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have h1 := (Finset.mem_filter.mp hφ₁).2.2 i₀ hi₀
          have h2 := (Finset.mem_filter.mp hφ₂).2.2 i₀ hi₀
          funext a
          by_cases ha0 : a = a₀
          · subst ha0
            have hfne : f i₀ ≠ e i₀ := (hne i₀).symm
            have hf_eq : φ₁ (f i₀) = φ₂ (f i₀) := by
              have := congrFun heq (f i₀)
              simpa [toV', a₀, hfne] using this
            exact h1.trans (hf_eq.trans h2.symm)
          · have := congrFun heq a
            simpa [toV', ha0] using this
      have hih := ih U' S' (by omega) hS'U'
      have hexp : (S.card + 1) / 2 ≤ (S'.card + 1) / 2 + 1 := by omega
      have hU'card : U'.card + 1 = U.card := by
        rw [Finset.card_erase_of_mem ha₀U]
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a₀, ha₀U⟩
        omega
      calc V.card * M ^ ((S.card + 1) / 2)
          ≤ V'.card * M ^ ((S'.card + 1) / 2 + 1) :=
            Nat.mul_le_mul hVV' (Nat.pow_le_pow_right hM hexp)
        _ = (V'.card * M ^ ((S'.card + 1) / 2)) * M := by rw [pow_succ]; ring
        _ ≤ M ^ U'.card * M := Nat.mul_le_mul_right M hih
        _ = M ^ (U'.card + 1) := (pow_succ M U'.card).symm
        _ = M ^ U.card := by rw [hU'card]

private lemma uniformProb_eq_div {Ω : Type*} [Fintype Ω] (P : Ω → Prop) [DecidablePred P] :
    Finset.uniformProb P = ((Finset.univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := rfl

private lemma uniformProb_false_eq {Ω : Type*} [Fintype Ω] :
    Finset.uniformProb (fun _ : Ω ↦ False) = 0 := by
  rw [uniformProb_eq_div]; simp

private lemma uniformProb_mono' {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    {instP : DecidablePred P} [DecidablePred Q] (h : ∀ ω, P ω → Q ω) :
    @Finset.uniformProb Ω _ P instP ≤ Finset.uniformProb Q :=
  @Finset.uniformProb_mono Ω _ P Q instP _ h

private lemma uniformProb_congr' {Ω : Type*} [Fintype Ω] {P Q : Ω → Prop}
    {instP : DecidablePred P} [DecidablePred Q] (h : ∀ ω, P ω ↔ Q ω) :
    @Finset.uniformProb Ω _ P instP = Finset.uniformProb Q :=
  @Finset.uniformProb_congr Ω _ P Q instP _ h

/-- Uniform probability bound for injective-pair equalities on `A → Fin M`. -/
private lemma uniformProb_valid_pairs_le {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ) [NeZero M] {L : ℕ} (e f : Fin L → A)
    (he : Function.Injective e) (hf : Function.Injective f) (hne : ∀ i, e i ≠ f i) :
    Finset.uniformProb (fun φ : A → Fin M ↦ ∀ i : Fin L, φ (e i) = φ (f i)) ≤
      ((M : ℝ) ^ ((L + 1) / 2))⁻¹ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hsub := card_valid_pairs_sub M hM e f he hf hne L Finset.univ Finset.univ
    (by simp) (by simp)
  have hfilter : Finset.univ.filter (fun φ : A → Fin M ↦ ∀ i : Fin L, φ (e i) = φ (f i)) =
      Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a : A, a ∉ (Finset.univ : Finset A) → φ a = ⟨0, hM⟩) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin L)), φ (e i) = φ (f i))) := by
    ext φ; simp
  rw [uniformProb_eq_div, hfilter]
  have hcardF : Fintype.card (A → Fin M) = M ^ Fintype.card A := by
    simp [Fintype.card_pi]
  rw [hcardF, Nat.cast_pow]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ ((L + 1) / 2) := pow_pos hMpos _
  have htot_pos : (0 : ℝ) < (M : ℝ) ^ Fintype.card A := pow_pos hMpos _
  rw [div_le_iff₀ htot_pos, inv_mul_eq_div, le_div_iff₀ hpow_pos]
  have hcast : ((Finset.univ.filter (fun φ : A → Fin M ↦
      (∀ a : A, a ∉ (Finset.univ : Finset A) → φ a = ⟨0, hM⟩) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin L)), φ (e i) = φ (f i)))).card : ℝ) *
      (M : ℝ) ^ ((L + 1) / 2) ≤ (M : ℝ) ^ Fintype.card A := by
    have hfin : (Finset.univ : Finset (Fin L)).card = L := Finset.card_fin L
    have hU : (Finset.univ : Finset A).card = Fintype.card A := Finset.card_univ
    rw [hfin, hU] at hsub
    exact_mod_cast hsub
  simpa using hcast

/-- Uniform probability bound for fixing `L` distinct coordinates on `A → Fin M`. -/
private lemma card_valid_fixed_sub {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ) (hM : 0 < M) {L : ℕ} (e : Fin L → A) (he : Function.Injective e)
    (c : Fin L → Fin M) :
    ∀ (n : ℕ) (U : Finset A) (S : Finset (Fin L)),
      S.card ≤ n → (∀ i ∈ S, e i ∈ U) →
      (Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S, φ (e i) = c i))).card *
          M ^ S.card ≤ M ^ U.card := by
  intro n
  induction n with
  | zero =>
    intro U S hSn _
    have hS0 : S = ∅ := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero hSn)
    subst hS0
    simp only [Finset.card_empty, pow_zero, mul_one, Finset.notMem_empty, false_implies,
      implies_true, and_true]
    let valid := Finset.univ.filter (fun φ : A → Fin M ↦ ∀ a, a ∉ U → φ a = ⟨0, hM⟩)
    let res : {φ : A → Fin M // φ ∈ valid} → (U → Fin M) := fun φ x ↦ φ.val x.val
    have hinj : Function.Injective res := by
      intro φ₁ φ₂ heq
      apply Subtype.ext; funext a
      by_cases ha : a ∈ U
      · exact congrFun heq ⟨a, ha⟩
      · exact ((Finset.mem_filter.mp φ₁.property).2 a ha).trans
          ((Finset.mem_filter.mp φ₂.property).2 a ha).symm
    calc valid.card = Fintype.card {φ : A → Fin M // φ ∈ valid} := (Fintype.card_coe valid).symm
      _ ≤ Fintype.card (U → Fin M) := Fintype.card_le_of_injective res hinj
      _ = M ^ U.card := by simp [Fintype.card_pi]
  | succ m ih =>
    intro U S hSn hSU
    by_cases hS0 : S = ∅
    · subst hS0; exact ih U ∅ (Nat.zero_le m) (by simp)
    · obtain ⟨i₀, hi₀⟩ := Finset.ne_empty_iff_nonempty.mp hS0
      let a₀ := e i₀
      have ha₀U : a₀ ∈ U := hSU i₀ hi₀
      let U' := U.erase a₀
      let S' := S.erase i₀
      have hS'U' : ∀ j ∈ S', e j ∈ U' := by
        intro j hj
        rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
        exact Finset.mem_erase.mpr ⟨fun h ↦ hne (he h), hSU j hjS⟩
      let V := Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S, φ (e i) = c i))
      let V' := Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a, a ∉ U' → φ a = ⟨0, hM⟩) ∧ (∀ i ∈ S', φ (e i) = c i))
      have hVV' : V.card ≤ V'.card := by
        let toV' : (A → Fin M) → (A → Fin M) := fun φ a ↦ if a = a₀ then ⟨0, hM⟩ else φ a
        refine Finset.card_le_card_of_injOn toV' ?_ ?_
        · intro φ hφ
          rcases (Finset.mem_filter.mp hφ).2 with ⟨hout, hcons⟩
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
          · intro a ha
            by_cases ha0 : a = a₀
            · simp [toV', ha0]
            · have haU : a ∉ U := fun h ↦ ha (Finset.mem_erase.mpr ⟨ha0, h⟩)
              simp [toV', ha0, hout a haU]
          · intro j hj
            rcases Finset.mem_erase.mp hj with ⟨hne, hjS⟩
            have hene : e j ≠ a₀ := fun h ↦ hne (he h)
            simp [toV', hene, hcons j hjS]
        · intro φ₁ hφ₁ φ₂ hφ₂ heq
          have h1 := (Finset.mem_filter.mp hφ₁).2.2 i₀ hi₀
          have h2 := (Finset.mem_filter.mp hφ₂).2.2 i₀ hi₀
          funext a
          by_cases ha0 : a = a₀
          · subst ha0; exact h1.trans h2.symm
          · have := congrFun heq a; simpa [toV', ha0] using this
      have hS'card : S'.card + 1 = S.card := by
        rw [Finset.card_erase_of_mem hi₀]
        have hpos : 0 < S.card := Finset.card_pos.mpr ⟨i₀, hi₀⟩
        omega
      have hU'card : U'.card + 1 = U.card := by
        rw [Finset.card_erase_of_mem ha₀U]
        have hpos : 0 < U.card := Finset.card_pos.mpr ⟨a₀, ha₀U⟩
        omega
      have hih := ih U' S' (by omega) hS'U'
      calc V.card * M ^ S.card
          ≤ V'.card * M ^ (S'.card + 1) := by rw [hS'card]; exact Nat.mul_le_mul_right _ hVV'
        _ = (V'.card * M ^ S'.card) * M := by rw [pow_succ]; ring
        _ ≤ M ^ U'.card * M := Nat.mul_le_mul_right M hih
        _ = M ^ U.card := by rw [← hU'card, pow_succ]

/-- Uniform probability bound for fixing `L` distinct coordinates. -/
private lemma uniformProb_valid_fixed_le {A : Type*} [Fintype A] [DecidableEq A]
    (M : ℕ) [NeZero M] {L : ℕ} (e : Fin L → A) (he : Function.Injective e)
    (c : Fin L → Fin M) :
    Finset.uniformProb (fun φ : A → Fin M ↦ ∀ i : Fin L, φ (e i) = c i) ≤
      ((M : ℝ) ^ L)⁻¹ := by
  have hM : 0 < M := Nat.pos_of_ne_zero (NeZero.ne M)
  have hsub := card_valid_fixed_sub M hM e he c L Finset.univ Finset.univ (by simp) (by simp)
  have hfilter : Finset.univ.filter (fun φ : A → Fin M ↦ ∀ i : Fin L, φ (e i) = c i) =
      Finset.univ.filter (fun φ : A → Fin M ↦
        (∀ a : A, a ∉ (Finset.univ : Finset A) → φ a = ⟨0, hM⟩) ∧
        (∀ i ∈ (Finset.univ : Finset (Fin L)), φ (e i) = c i)) := by
    ext φ; simp
  rw [uniformProb_eq_div, hfilter]
  have hcardF : Fintype.card (A → Fin M) = M ^ Fintype.card A := by simp [Fintype.card_pi]
  rw [hcardF, Nat.cast_pow]
  have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hpow_pos : (0 : ℝ) < (M : ℝ) ^ L := pow_pos hMpos _
  have htot_pos : (0 : ℝ) < (M : ℝ) ^ Fintype.card A := pow_pos hMpos _
  rw [div_le_iff₀ htot_pos, inv_mul_eq_div, le_div_iff₀ hpow_pos]
  have hcast : ((Finset.univ.filter (fun φ : A → Fin M ↦
      (∀ a : A, a ∉ (Finset.univ : Finset A) → φ a = ⟨0, hM⟩) ∧
      (∀ i ∈ (Finset.univ : Finset (Fin L)), φ (e i) = c i))).card : ℝ) *
      (M : ℝ) ^ L ≤ (M : ℝ) ^ Fintype.card A := by
    have hfin : (Finset.univ : Finset (Fin L)).card = L := Finset.card_fin L
    have hU : (Finset.univ : Finset A).card = Fintype.card A := Finset.card_univ
    rw [hfin, hU] at hsub
    exact_mod_cast hsub
  simpa using hcast

/-- Monotonicity of finite real products with nonnegative factors. -/
private lemma prod_le_prod_nonneg {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∏ x ∈ s, f x ≤ ∏ x ∈ s, g x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t hat ih =>
    rw [Finset.prod_insert hat, Finset.prod_insert hat]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a t))
      (ih (fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
        (fun x hx ↦ hfg x (Finset.mem_insert_of_mem hx)))
      (Finset.prod_nonneg fun x hx ↦ hf0 x (Finset.mem_insert_of_mem hx))
      ((hf0 a (Finset.mem_insert_self a t)).trans (hfg a (Finset.mem_insert_self a t)))

/-- A finite real product of factors in `[0, 1]` is at most `1`. -/
private lemma prod_le_one_nonneg {α : Type*} (s : Finset α) (f : α → ℝ)
    (hf0 : ∀ x ∈ s, 0 ≤ f x) (hf1 : ∀ x ∈ s, f x ≤ 1) : ∏ x ∈ s, f x ≤ 1 := by
  simpa using prod_le_prod_nonneg s f (fun _ ↦ 1) hf0 hf1

/-- Weierstrass product inequality `1 - ∑ a_i ≤ ∏ (1 - a_i)` for `a_i ∈ [0, 1]`. -/
private lemma one_sub_sum_le_prod_one_sub {ι : Type*}
    (s : Finset ι) (a : ι → ℝ) (ha0 : ∀ i ∈ s, 0 ≤ a i) (ha1 : ∀ i ∈ s, a i ≤ 1) :
    1 - ∑ i ∈ s, a i ≤ ∏ i ∈ s, (1 - a i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x t hxt ih =>
    rw [Finset.sum_insert hxt, Finset.prod_insert hxt]
    have hx0 : 0 ≤ a x := ha0 x (Finset.mem_insert_self x t)
    have hx1 : a x ≤ 1 := ha1 x (Finset.mem_insert_self x t)
    have ht0 : ∀ i ∈ t, 0 ≤ a i := fun i hi ↦ ha0 i (Finset.mem_insert_of_mem hi)
    have ht1 : ∀ i ∈ t, a i ≤ 1 := fun i hi ↦ ha1 i (Finset.mem_insert_of_mem hi)
    have hih := ih ht0 ht1
    have hsum_nn : 0 ≤ ∑ i ∈ t, a i := Finset.sum_nonneg ht0
    have h1mx : 0 ≤ 1 - a x := by linarith
    have hprod_le : (1 - a x) * (1 - ∑ i ∈ t, a i) ≤ (1 - a x) * ∏ i ∈ t, (1 - a i) :=
      mul_le_mul_of_nonneg_left hih h1mx
    nlinarith

/-- Product over a `biUnion` is at least the iterated product when all factors lie in `[0, 1]`. -/
private lemma prod_le_prod_biUnion {α β : Type*} [DecidableEq β]
    (T : Finset α) (F : α → Finset β) (f : β → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∏ e ∈ T, ∏ x ∈ F e, f x ≤ ∏ x ∈ T.biUnion F, f x := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | @insert e t het ih =>
    rw [Finset.prod_insert het, Finset.biUnion_insert]
    have hnn1 : 0 ≤ ∏ x ∈ F e, f x := Finset.prod_nonneg (fun x _ ↦ hf0 x)
    have hstep : (∏ x ∈ F e, f x) * ∏ x ∈ t.biUnion F, f x ≤
        ∏ x ∈ F e ∪ t.biUnion F, f x := by
      have hmul := Finset.prod_union_inter (s₁ := F e) (s₂ := t.biUnion F) (f := f)
      have hinter_le : ∏ x ∈ F e ∩ t.biUnion F, f x ≤ 1 :=
        prod_le_one_nonneg _ f (fun x _ ↦ hf0 x) (fun x _ ↦ hf1 x)
      have hunion_nn : 0 ≤ ∏ x ∈ F e ∪ t.biUnion F, f x :=
        Finset.prod_nonneg (fun x _ ↦ hf0 x)
      rw [← hmul]
      calc (∏ x ∈ F e ∪ t.biUnion F, f x) * (∏ x ∈ F e ∩ t.biUnion F, f x)
          ≤ (∏ x ∈ F e ∪ t.biUnion F, f x) * 1 := mul_le_mul_of_nonneg_left hinter_le hunion_nn
        _ = ∏ x ∈ F e ∪ t.biUnion F, f x := mul_one _
    exact (mul_le_mul_of_nonneg_left ih hnn1).trans hstep

/-- Monotonicity of products in `[0, 1]` under inclusion:
smaller index sets have larger products. -/
private lemma prod_le_prod_of_subset_unit {α : Type*}
    {s t : Finset α} (hsub : s ⊆ t) (f : α → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1) :
    ∏ x ∈ t, f x ≤ ∏ x ∈ s, f x := by
  classical
  rw [← Finset.prod_sdiff hsub]
  have hle : ∏ x ∈ t \ s, f x ≤ 1 := prod_le_one_nonneg _ f (fun x _ ↦ hf0 x) (fun x _ ↦ hf1 x)
  have hnn : 0 ≤ ∏ x ∈ s, f x := Finset.prod_nonneg (fun x _ ↦ hf0 x)
  calc (∏ x ∈ t \ s, f x) * (∏ x ∈ s, f x) ≤ 1 * ∏ x ∈ s, f x :=
        mul_le_mul_of_nonneg_right hle hnn
    _ = ∏ x ∈ s, f x := one_mul _

/-- Finite union bound for `Finset.uniformProb`. -/
private lemma uniformProb_exists_le_sum {Ω ι : Type*} [Fintype Ω]
    (s : Finset ι) (P : ι → Ω → Prop) [∀ i, DecidablePred (P i)]
    [DecidablePred (fun ω ↦ ∃ i ∈ s, P i ω)] :
    Finset.uniformProb (fun ω ↦ ∃ i ∈ s, P i ω) ≤ ∑ i ∈ s, Finset.uniformProb (P i) := by
  classical
  simp only [uniformProb_eq_div, div_eq_mul_inv, ← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  norm_cast
  have hsub : Finset.univ.filter (fun ω : Ω ↦ ∃ i ∈ s, P i ω) ⊆
      s.biUnion (fun i ↦ Finset.univ.filter (P i)) := by
    intro ω hω
    rcases (Finset.mem_filter.mp hω).2 with ⟨i, hi, hPi⟩
    exact Finset.mem_biUnion.mpr ⟨i, hi, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hPi⟩⟩
  exact (Finset.card_le_card hsub).trans Finset.card_biUnion_le

end ProbabilityHelpers

section LLLInductiveStep

/-- Numerical inequality `L * 2 * 5 ^ L ≤ 100 ^ L` for all `L : ℕ`. -/
private lemma walk_edge_count_bound (L : ℕ) : L * 2 * 5 ^ L ≤ 100 ^ L := by
  induction L with
  | zero => simp
  | succ m ih =>
    have h1 : 2 * (m + 1) ≤ 20 * 20 ^ m := by
      clear ih
      induction m with
      | zero => omega
      | succ k ihk =>
        calc 2 * (k + 2) = 2 * (k + 1) + 2 := by ring
          _ ≤ 20 * 20 ^ k + 20 * 20 ^ k := by
            have hpos : 1 ≤ 20 ^ k := Nat.one_le_pow k 20 (by omega)
            omega
          _ ≤ 20 * 20 ^ (k + 1) := by rw [pow_succ]; nlinarith
    have hsplit : (100 : ℕ) ^ (m + 1) = 20 ^ (m + 1) * 5 ^ (m + 1) := by
      rw [← mul_pow]; norm_num
    rw [hsplit]
    calc (m + 1) * 2 * 5 ^ (m + 1) = (2 * (m + 1)) * 5 ^ (m + 1) := by ring
      _ ≤ (20 * 20 ^ m) * 5 ^ (m + 1) := Nat.mul_le_mul_right _ h1
      _ = 20 ^ (m + 1) * 5 ^ (m + 1) := by rw [pow_succ' 20 m]

/-- Numerical inequality `2 * 100 ^ (24 * L + 1) * 5 ^ L ≤ 100 ^ (26 * L)` for `L ≥ 2`. -/
private lemma total_walks_bound {L : ℕ} (hL : 2 ≤ L) :
    2 * 100 ^ (24 * L + 1) * 5 ^ L ≤ 100 ^ (26 * L) := by
  have h5 : 5 ^ L ≤ 100 ^ L := Nat.pow_le_pow_left (by omega) L
  have h2 : 2 * 100 ≤ 100 ^ L := by
    calc 2 * 100 ≤ 100 ^ 2 := by norm_num
      _ ≤ 100 ^ L := Nat.pow_le_pow_right (by omega) hL
  calc 2 * 100 ^ (24 * L + 1) * 5 ^ L
      = (2 * 100) * 100 ^ (24 * L) * 5 ^ L := by rw [pow_succ]; ring
    _ ≤ 100 ^ L * 100 ^ (24 * L) * 100 ^ L :=
        Nat.mul_le_mul (Nat.mul_le_mul_right _ h2) h5
    _ = 100 ^ (L + 24 * L + L) := by rw [← pow_add, ← pow_add]
    _ = 100 ^ (26 * L) := by congr 1; omega

/-- Numerical inequality for Type A events touching an edge:
`2 * 100 ^ L * 100 ^ (26 * L) ≤ 100 ^ (28 * L)` for `L ≥ 2`. -/
private lemma typeA_deg_bound {L : ℕ} (hL : 2 ≤ L) :
    2 * (100 ^ L * 100 ^ (26 * L)) ≤ 100 ^ (28 * L) := by
  have h2 : 2 ≤ 100 ^ L := by
    calc 2 ≤ 100 ^ 2 := by norm_num
      _ ≤ 100 ^ L := Nat.pow_le_pow_right (by omega) hL
  calc 2 * (100 ^ L * 100 ^ (26 * L))
      ≤ 100 ^ L * (100 ^ L * 100 ^ (26 * L)) := Nat.mul_le_mul_right _ h2
    _ = 100 ^ (L + (L + 26 * L)) := by rw [← pow_add, ← pow_add]
    _ = 100 ^ (28 * L) := by congr 1; omega

/-- Good prefix of edge-labelings on `osajdaBaseGraph 0, ..., osajdaBaseGraph (n - 1)`. -/
def GoodPrefix (n : ℕ) : Type :=
  {φ : ∀ j : Fin n, BipartiteEdge (osajdaBaseGraph j.val) → Fin (100 ^ 70) //
    (∀ j : Fin n, ∀ q₁ q₂ : RedWalk (osajdaBaseGraph j.val) (osajdaPieceLen j.val),
      q₁ ≠ q₂ →
      walkWord (dirLbl (osajdaBaseGraph j.val) (φ j)) q₁.val ≠
        walkWord (dirLbl (osajdaBaseGraph j.val) (φ j)) q₂.val) ∧
    (∀ j₁ j₂ : Fin n, j₁.val < j₂.val →
      ∀ (q₁ : RedWalk (osajdaBaseGraph j₁.val) (osajdaPieceLen j₁.val))
        (q₂ : RedWalk (osajdaBaseGraph j₂.val) (osajdaPieceLen j₁.val)),
      walkWord (dirLbl (osajdaBaseGraph j₂.val) (φ j₂)) q₂.val ≠
        walkWord (dirLbl (osajdaBaseGraph j₁.val) (φ j₁)) q₁.val)}

/-- Inductive LLL step: given `GoodPrefix k`, construct a valid edge coloring on
`osajdaBaseGraph k`. -/
theorem exists_next_coloring (k : ℕ) (prev : GoodPrefix k) :
    ∃ φk : BipartiteEdge (osajdaBaseGraph k) → Fin (100 ^ 70),
      (∀ q₁ q₂ : RedWalk (osajdaBaseGraph k) (osajdaPieceLen k),
        q₁ ≠ q₂ →
        walkWord (dirLbl (osajdaBaseGraph k) φk) q₁.val ≠
          walkWord (dirLbl (osajdaBaseGraph k) φk) q₂.val) ∧
      (∀ j : Fin k,
        ∀ (q₁ : RedWalk (osajdaBaseGraph j.val) (osajdaPieceLen j.val))
          (q₂ : RedWalk (osajdaBaseGraph k) (osajdaPieceLen j.val)),
        walkWord (dirLbl (osajdaBaseGraph k) φk) q₂.val ≠
          walkWord (dirLbl (osajdaBaseGraph j.val) (prev.val j)) q₁.val) := by
  classical
  let Zk := osajdaBaseGraph k
  let Lk := osajdaPieceLen k
  have hLk2 : 2 ≤ Lk := by dsimp [Lk, osajdaPieceLen]; omega
  have hLk_le_gk : Lk ≤ osajdaGirthParam k := by
    dsimp [Lk, osajdaPieceLen, osajdaGirthParam]; omega
  let TypeA := {p : RedWalk Zk Lk × RedWalk Zk Lk // p.1 ≠ p.2}
  let TypeB := Σ j : Fin k, RedWalk Zk (osajdaPieceLen j.val)
  let I := TypeA ⊕ TypeB
  let supp : I → Finset (BipartiteEdge Zk) := fun idx ↦
    match idx with
    | Sum.inl ⟨⟨q₁, q₂⟩, _⟩ => walkEdges Zk q₁ ∪ walkEdges Zk q₂
    | Sum.inr ⟨_, q⟩ => walkEdges Zk q
  let bad : I → (BipartiteEdge Zk → Fin (100 ^ 70)) → Prop := fun idx φ ↦
    match idx with
    | Sum.inl ⟨⟨q₁, q₂⟩, _⟩ =>
        walkWord (dirLbl Zk φ) q₁.val = walkWord (dirLbl Zk φ) q₂.val
    | Sum.inr ⟨j, q⟩ =>
        ∃ q' : RedWalk (osajdaBaseGraph j.val) (osajdaPieceLen j.val),
          walkWord (dirLbl Zk φ) q.val =
            walkWord (dirLbl (osajdaBaseGraph j.val) (prev.val j)) q'.val
  let lenOf : I → ℕ := fun idx ↦
    match idx with
    | Sum.inl _ => Lk
    | Sum.inr ⟨j, _⟩ => osajdaPieceLen j.val
  let x : I → ℝ := fun idx ↦ ((100 ^ 30 : ℝ) ^ lenOf idx)⁻¹
  let dep : I → Finset I := fun i ↦
    Finset.univ.filter (fun j : I ↦ ¬ Disjoint (supp i) (supp j))
  -- Locality of `walkWord (dirLbl Zk φ) q.1` on `walkEdges Zk q`
  have hwalk_loc : ∀ {L : ℕ} (q : RedWalk Zk L)
      (φ₁ φ₂ : BipartiteEdge Zk → Fin (100 ^ 70)),
      (∀ e ∈ walkEdges Zk q, φ₁ e = φ₂ e) →
      walkWord (dirLbl Zk φ₁) q.val = walkWord (dirLbl Zk φ₂) q.val := by
    intro L q φ₁ φ₂ hagree
    simp only [walkWord_def]
    refine List.map_congr_left fun i _ ↦ ?_
    have hadj := q.property.1 i
    have hmem : Zk.edgeOf (q.val i.castSucc) (q.val i.succ) hadj ∈ walkEdges Zk q :=
      Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩
    simp only [dirLbl, hadj, ↓reduceDIte, hagree _ hmem]
  have hloc : ∀ i φ₁ φ₂, (∀ e ∈ supp i, φ₁ e = φ₂ e) → (bad i φ₁ ↔ bad i φ₂) := by
    intro i φ₁ φ₂ hagree
    cases i with
    | inl p =>
      rcases p with ⟨⟨q₁, q₂⟩, _⟩
      have h1 := hwalk_loc q₁ φ₁ φ₂ (fun e he ↦ hagree e (Finset.mem_union_left _ he))
      have h2 := hwalk_loc q₂ φ₁ φ₂ (fun e he ↦ hagree e (Finset.mem_union_right _ he))
      simp only [bad, h1, h2]
    | inr p =>
      rcases p with ⟨j, q⟩
      have h1 := hwalk_loc q φ₁ φ₂ hagree
      simp only [bad, h1]
  have hdep : ∀ i j, j ≠ i → j ∉ dep i → Disjoint (supp i) (supp j) := by
    intro i j _ hnot
    by_contra hnd
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnd⟩)
  have hx0 : ∀ i, 0 ≤ x i := fun i ↦ by dsimp [x]; positivity
  have hx1 : ∀ i, x i < 1 := by
    intro i
    dsimp [x]
    have hlen2 : 2 ≤ lenOf i := by
      cases i with
      | inl _ => exact hLk2
      | inr p => rcases p with ⟨j, _⟩; dsimp [lenOf, osajdaPieceLen]; omega
    have hgt1 : (1 : ℝ) < (100 ^ 30 : ℝ) ^ lenOf i := by
      calc (1 : ℝ) < (100 ^ 30 : ℝ) ^ 2 := by norm_num
        _ ≤ (100 ^ 30 : ℝ) ^ lenOf i :=
          pow_le_pow_right₀ (by norm_num) hlen2
    exact inv_lt_one_of_one_lt₀ hgt1
  -- Cardinality bound on `Zk.V`
  have hcardZk : Fintype.card Zk.V ≤ 2 * 100 ^ (24 * Lk + 1) := by
    have hc := Zk.card_le
    have hmax : max (osajdaGirthParam k) 2 = 24 * Lk := by
      dsimp [Lk, osajdaPieceLen, osajdaGirthParam]; omega
    rwa [hmax] at hc
  -- Single-edge sum bound: `∑_{j : e ∈ supp j} x j ≤ 1 / 2`
  have hedge_sum : ∀ e : BipartiteEdge Zk,
      ∑ j ∈ Finset.univ.filter (fun idx : I ↦ e ∈ supp idx), x j ≤ (1 / 2 : ℝ) := by
    intro e
    let SA := (Finset.univ : Finset TypeA).filter (fun p ↦ e ∈ supp (Sum.inl p))
    let SB := (Finset.univ : Finset TypeB).filter (fun p ↦ e ∈ supp (Sum.inr p))
    have hsplit : ∑ j ∈ Finset.univ.filter (fun idx : I ↦ e ∈ supp idx), x j =
        (∑ p ∈ SA, x (Sum.inl p)) + ∑ p ∈ SB, x (Sum.inr p) := by
      rw [Finset.sum_filter, Fintype.sum_sum_type]
      congr 1 <;> rw [← Finset.sum_filter]
    rw [hsplit]
    -- Type A sum ≤ 1 / 4
    have hSA_card : SA.card ≤ 100 ^ (28 * Lk) := by
      let W_e := Finset.univ.filter (fun q : RedWalk Zk Lk ↦ e ∈ walkEdges Zk q)
      have hWe_le : W_e.card ≤ 100 ^ Lk :=
        (card_redWalk_through_edge_le Zk Lk e).trans (walk_edge_count_bound Lk)
      have hWall_le : Fintype.card (RedWalk Zk Lk) ≤ 100 ^ (26 * Lk) :=
        (card_redWalk_le Zk Lk).trans
          ((Nat.mul_le_mul_right _ hcardZk).trans (total_walks_bound hLk2))
      let S1 := SA.filter (fun p ↦ e ∈ walkEdges Zk p.val.1)
      let S2 := SA.filter (fun p ↦ e ∈ walkEdges Zk p.val.2)
      have hcov : SA ⊆ S1 ∪ S2 := by
        intro p hp
        rcases Finset.mem_union.mp (Finset.mem_filter.mp hp).2 with h1 | h2
        · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hp, h1⟩)
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hp, h2⟩)
      have hS1 : S1.card ≤ W_e.card * Fintype.card (RedWalk Zk Lk) := by
        let f1 : {p : TypeA // p ∈ S1} → {q : RedWalk Zk Lk // q ∈ W_e} × RedWalk Zk Lk :=
          fun ⟨p, hp⟩ ↦ (⟨p.val.1, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, p.val.2)
        have hinj1 : Function.Injective f1 := by
          intro ⟨p₁, _⟩ ⟨p₂, _⟩ h
          dsimp only [f1] at h
          have h1 : p₁.val.1 = p₂.val.1 := congrArg (fun z ↦ z.1.val) h
          have h2 : p₁.val.2 = p₂.val.2 := congrArg (fun z ↦ z.2) h
          exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
        calc S1.card = Fintype.card {p : TypeA // p ∈ S1} := (Fintype.card_coe S1).symm
          _ ≤ Fintype.card ({q : RedWalk Zk Lk // q ∈ W_e} × RedWalk Zk Lk) :=
              Fintype.card_le_of_injective f1 hinj1
          _ = W_e.card * Fintype.card (RedWalk Zk Lk) := by
              simp [Fintype.card_prod, Fintype.card_coe]
      have hS2 : S2.card ≤ W_e.card * Fintype.card (RedWalk Zk Lk) := by
        let f2 : {p : TypeA // p ∈ S2} → {q : RedWalk Zk Lk // q ∈ W_e} × RedWalk Zk Lk :=
          fun ⟨p, hp⟩ ↦ (⟨p.val.2, Finset.mem_filter.mpr
            ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩⟩, p.val.1)
        have hinj2 : Function.Injective f2 := by
          intro ⟨p₁, _⟩ ⟨p₂, _⟩ h
          dsimp only [f2] at h
          have h1 : p₁.val.1 = p₂.val.1 := congrArg (fun z ↦ z.2) h
          have h2 : p₁.val.2 = p₂.val.2 := congrArg (fun z ↦ z.1.val) h
          exact Subtype.ext (Subtype.ext (Prod.ext h1 h2))
        calc S2.card = Fintype.card {p : TypeA // p ∈ S2} := (Fintype.card_coe S2).symm
          _ ≤ Fintype.card ({q : RedWalk Zk Lk // q ∈ W_e} × RedWalk Zk Lk) :=
              Fintype.card_le_of_injective f2 hinj2
          _ = W_e.card * Fintype.card (RedWalk Zk Lk) := by
              simp [Fintype.card_prod, Fintype.card_coe]
      calc SA.card ≤ (S1 ∪ S2).card := Finset.card_le_card hcov
        _ ≤ S1.card + S2.card := Finset.card_union_le _ _
        _ ≤ 2 * (W_e.card * Fintype.card (RedWalk Zk Lk)) := by omega
        _ ≤ 2 * (100 ^ Lk * 100 ^ (26 * Lk)) :=
            Nat.mul_le_mul_left 2 (Nat.mul_le_mul hWe_le hWall_le)
        _ ≤ 100 ^ (28 * Lk) := typeA_deg_bound hLk2
    have hsumA : ∑ p ∈ SA, x (Sum.inl p) ≤ (1 / 4 : ℝ) := by
      have hconst : ∑ p ∈ SA, x (Sum.inl p) = (SA.card : ℝ) * ((100 ^ 30 : ℝ) ^ Lk)⁻¹ := by
        simp [x, lenOf, nsmul_eq_mul]
      rw [hconst]
      have hden_pos : (0 : ℝ) < (100 ^ 30 : ℝ) ^ Lk := by positivity
      rw [mul_inv_le_iff₀ hden_pos]
      have h1 : (SA.card : ℝ) ≤ (100 : ℝ) ^ (28 * Lk) := by exact_mod_cast hSA_card
      have h2 : (100 : ℝ) ^ (28 * Lk) * 4 ≤ (100 : ℝ) ^ (30 * Lk) := by
        have hpow : (4 : ℝ) ≤ (100 : ℝ) ^ (2 * Lk) := by
          calc (4 : ℝ) ≤ (100 : ℝ) ^ 4 := by norm_num
            _ ≤ (100 : ℝ) ^ (2 * Lk) := pow_le_pow_right₀ (by norm_num) (by omega)
        calc (100 : ℝ) ^ (28 * Lk) * 4
            ≤ (100 : ℝ) ^ (28 * Lk) * (100 : ℝ) ^ (2 * Lk) :=
              mul_le_mul_of_nonneg_left hpow (by positivity)
          _ = (100 : ℝ) ^ (28 * Lk + 2 * Lk) := (pow_add _ _ _).symm
          _ = (100 : ℝ) ^ (30 * Lk) := by congr 1; omega
      have h3 : (100 ^ 30 : ℝ) ^ Lk = (100 : ℝ) ^ (30 * Lk) := by rw [← pow_mul]
      rw [h3]
      linarith
    -- Type B sum ≤ 1 / 4
    have hsumB : ∑ p ∈ SB, x (Sum.inr p) ≤ (1 / 4 : ℝ) := by
      have hfib : ∑ p ∈ SB, x (Sum.inr p) =
          ∑ j : Fin k,
            ((Finset.univ.filter (fun q : RedWalk Zk (osajdaPieceLen j.val) ↦
              e ∈ walkEdges Zk q)).card : ℝ) * ((100 ^ 30 : ℝ) ^ osajdaPieceLen j.val)⁻¹ := by
        rw [Finset.sum_filter, Fintype.sum_sigma]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [← Finset.sum_filter]
        simp [x, lenOf, supp, nsmul_eq_mul]
      rw [hfib]
      have hterm : ∀ j : Fin k,
          ((Finset.univ.filter (fun q : RedWalk Zk (osajdaPieceLen j.val) ↦
            e ∈ walkEdges Zk q)).card : ℝ) * ((100 ^ 30 : ℝ) ^ osajdaPieceLen j.val)⁻¹ ≤
          (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ j.val) := by
        intro j
        set Lj := osajdaPieceLen j.val
        have hLj : Lj = j.val + 2 := rfl
        have hcnt : (Finset.univ.filter (fun q : RedWalk Zk Lj ↦ e ∈ walkEdges Zk q)).card ≤
            100 ^ Lj :=
          (card_redWalk_through_edge_le Zk Lj e).trans (walk_edge_count_bound Lj)
        have hcntR : ((Finset.univ.filter (fun q : RedWalk Zk Lj ↦
            e ∈ walkEdges Zk q)).card : ℝ) ≤ (100 : ℝ) ^ Lj := by exact_mod_cast hcnt
        have hmul_eq : (100 ^ 30 : ℝ) ^ Lj = (100 : ℝ) ^ Lj * ((100 ^ 29 : ℝ) ^ Lj) := by
          rw [← mul_pow]; norm_num
        calc ((Finset.univ.filter (fun q : RedWalk Zk Lj ↦ e ∈ walkEdges Zk q)).card : ℝ) *
              ((100 ^ 30 : ℝ) ^ Lj)⁻¹
            ≤ (100 : ℝ) ^ Lj * ((100 ^ 30 : ℝ) ^ Lj)⁻¹ :=
              mul_le_mul_of_nonneg_right hcntR (by positivity)
          _ = ((100 ^ 29 : ℝ) ^ Lj)⁻¹ := by
              rw [hmul_eq, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul]
          _ ≤ ((2 : ℝ) ^ (j.val + 3))⁻¹ := by
              refine inv_anti₀ (by positivity) ?_
              have hbase : (2 : ℝ) ^ (j.val + 3) ≤ (100 ^ 29 : ℝ) ^ (j.val + 2) := by
                have h2 : (2 : ℝ) ^ (j.val + 3) = 8 * (2 : ℝ) ^ j.val := by
                  rw [pow_add]; norm_num; ring
                have h100 : (100 ^ 29 : ℝ) ^ (j.val + 2) =
                    (100 ^ 29 : ℝ) ^ 2 * (100 ^ 29 : ℝ) ^ j.val := by
                  rw [pow_add]; ring
                rw [h2, h100]
                exact mul_le_mul (by norm_num) (pow_le_pow_left₀ (by positivity) (by norm_num) _)
                  (by positivity) (by positivity)
              simpa [hLj] using hbase
          _ = (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ j.val) := by
              rw [pow_add, mul_inv, ← inv_pow]
              have h2 : (2 : ℝ)⁻¹ = 1 / 2 := by norm_num
              rw [h2]; norm_num; ring
      calc ∑ j : Fin k,
            ((Finset.univ.filter (fun q : RedWalk Zk (osajdaPieceLen j.val) ↦
              e ∈ walkEdges Zk q)).card : ℝ) * ((100 ^ 30 : ℝ) ^ osajdaPieceLen j.val)⁻¹
          ≤ ∑ j : Fin k, (1 / 8 : ℝ) * ((1 / 2 : ℝ) ^ j.val) :=
            Finset.sum_le_sum fun j _ ↦ hterm j
        _ = (1 / 8 : ℝ) * ∑ j : Fin k, ((1 / 2 : ℝ) ^ j.val) := (Finset.mul_sum _ _ _).symm
        _ ≤ (1 / 8 : ℝ) * 2 := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have hgeom : ∑ j : Fin k, ((1 / 2 : ℝ) ^ j.val) =
                ∑ j ∈ Finset.range k, ((1 / 2 : ℝ) ^ j) := Fin.sum_univ_eq_sum_range _ k
            have hgeom_val : ∀ n : ℕ,
                ∑ j ∈ Finset.range n, (1 / 2 : ℝ) ^ j = 2 * (1 - (1 / 2 : ℝ) ^ n) := by
              intro n
              induction n with
              | zero => simp
              | succ m ihm => rw [Finset.sum_range_succ, ihm]; ring
            rw [hgeom, hgeom_val]
            have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ k := by positivity
            linarith
        _ = (1 / 4 : ℝ) := by norm_num
    linarith
  -- Single-edge product bound: `∏_{j : e ∈ supp j} (1 - x j) ≥ 1 / 2`
  have hedge_prod : ∀ e : BipartiteEdge Zk,
      (1 / 2 : ℝ) ≤ ∏ j ∈ Finset.univ.filter (fun idx : I ↦ e ∈ supp idx), (1 - x j) := by
    intro e
    have hw := one_sub_sum_le_prod_one_sub
      (Finset.univ.filter (fun idx : I ↦ e ∈ supp idx)) x
      (fun j _ ↦ hx0 j) (fun j _ ↦ le_of_lt (hx1 j))
    linarith [hedge_sum e]
  -- Support size bound: `(supp i).card ≤ 2 * lenOf i`
  have hsupp_card : ∀ i : I, (supp i).card ≤ 2 * lenOf i := by
    intro i
    cases i with
    | inl p =>
      rcases p with ⟨⟨q₁, q₂⟩, _⟩
      dsimp only [supp, lenOf]
      have h1 : (walkEdges Zk q₁).card ≤ Lk :=
        Finset.card_image_le.trans (by rw [Finset.card_fin])
      have h2 : (walkEdges Zk q₂).card ≤ Lk :=
        Finset.card_image_le.trans (by rw [Finset.card_fin])
      exact (Finset.card_union_le _ _).trans (by omega)
    | inr p =>
      rcases p with ⟨j, q⟩
      dsimp only [supp, lenOf]
      have h1 : (walkEdges Zk q).card ≤ osajdaPieceLen j.val :=
        Finset.card_image_le.trans (by rw [Finset.card_fin])
      omega
  -- Product over `dep i` is at least `(4 : ℝ)⁻¹ ^ lenOf i`
  have hdep_prod : ∀ i : I,
      ((4 : ℝ) ^ lenOf i)⁻¹ ≤ ∏ j ∈ dep i, (1 - x j) := by
    intro i
    let F : BipartiteEdge Zk → Finset I := fun e ↦
      Finset.univ.filter (fun idx : I ↦ e ∈ supp idx)
    have hsub : dep i ⊆ (supp i).biUnion F := by
      intro j hj
      have hnd := (Finset.mem_filter.mp hj).2
      rw [Finset.not_disjoint_iff] at hnd
      obtain ⟨e, he1, he2⟩ := hnd
      exact Finset.mem_biUnion.mpr ⟨e, he1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he2⟩⟩
    have h1 : ∏ e ∈ supp i, ∏ j ∈ F e, (1 - x j) ≤ ∏ j ∈ (supp i).biUnion F, (1 - x j) :=
      prod_le_prod_biUnion (supp i) F (fun j ↦ 1 - x j)
        (fun j ↦ by linarith [hx1 j]) (fun j ↦ by linarith [hx0 j])
    have h2 : ∏ j ∈ (supp i).biUnion F, (1 - x j) ≤ ∏ j ∈ dep i, (1 - x j) :=
      prod_le_prod_of_subset_unit hsub (fun j ↦ 1 - x j)
        (fun j ↦ by linarith [hx1 j]) (fun j ↦ by linarith [hx0 j])
    have h3 : (1 / 2 : ℝ) ^ (supp i).card ≤ ∏ e ∈ supp i, ∏ j ∈ F e, (1 - x j) := by
      rw [← Finset.prod_const]
      exact prod_le_prod_nonneg _ _ _ (fun _ _ ↦ by positivity) (fun e _ ↦ hedge_prod e)
    have h4 : ((4 : ℝ) ^ lenOf i)⁻¹ ≤ (1 / 2 : ℝ) ^ (supp i).card := by
      have hpow : ((4 : ℝ) ^ lenOf i)⁻¹ = (1 / 2 : ℝ) ^ (2 * lenOf i) := by
        rw [pow_mul, ← inv_pow]; norm_num
      rw [hpow]
      exact pow_le_pow_of_le_one (by positivity) (by norm_num) (hsupp_card i)
    exact h4.trans (h3.trans (h1.trans h2))
  -- Verify LLL hypothesis for every `i : I`
  have hlll : ∀ i : I, Finset.uniformProb (bad i) ≤ x i * ∏ j ∈ dep i, (1 - x j) := by
    intro i
    have hrhs : ((100 ^ 35 : ℝ) ^ lenOf i)⁻¹ ≤ x i * ∏ j ∈ dep i, (1 - x j) := by
      have h1 : ((100 ^ 35 : ℝ) ^ lenOf i)⁻¹ ≤
          ((100 ^ 30 : ℝ) ^ lenOf i)⁻¹ * ((4 : ℝ) ^ lenOf i)⁻¹ := by
        rw [← mul_inv, ← mul_pow]
        refine inv_anti₀ (by positivity) ?_
        exact pow_le_pow_left₀ (by positivity) (by norm_num) _
      exact h1.trans (mul_le_mul_of_nonneg_left (hdep_prod i) (hx0 i))
    refine le_trans ?_ hrhs
    cases i with
    | inl p =>
      rcases p with ⟨⟨q₁, q₂⟩, hne⟩
      dsimp only [bad, lenOf]
      let e₁ : Fin Lk → BipartiteEdge Zk :=
        fun t ↦ Zk.edgeOf (q₁.val t.castSucc) (q₁.val t.succ) (q₁.property.1 t)
      let e₂ : Fin Lk → BipartiteEdge Zk :=
        fun t ↦ Zk.edgeOf (q₂.val t.castSucc) (q₂.val t.succ) (q₂.property.1 t)
      by_cases hsame : ∃ t : Fin Lk, e₁ t = e₂ t
      · -- If `e₁ t = e₂ t` at some step, then `bad` is impossible (prob = 0)
        have hfalse : ∀ φ, ¬ (walkWord (dirLbl Zk φ) q₁.val = walkWord (dirLbl Zk φ) q₂.val) := by
          intro φ hw
          obtain ⟨t, ht⟩ := hsame
          exact edgeOf_ne_of_ne_walk_same_word Zk φ q₁.property.1 q₂.property.1
            (fun h ↦ hne (Subtype.ext h)) hw t ht
        refine (uniformProb_congr' (Q := fun _ ↦ False)
          (fun φ ↦ ⟨hfalse φ, False.elim⟩)).trans_le ?_
        rw [uniformProb_false_eq]; positivity
      · push Not at hsame
        refine (uniformProb_mono' (Q := fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
            ∀ t : Fin Lk, φ (e₁ t) = φ (e₂ t)) fun φ hw t ↦ ?_).trans
          ((uniformProb_valid_pairs_le (100 ^ 70) e₁ e₂
            (reducedWalk_edges_injective Zk hLk_le_gk q₁.property.1 q₁.property.2)
            (reducedWalk_edges_injective Zk hLk_le_gk q₂.property.1 q₂.property.2) hsame).trans ?_)
        · have hstep := walkWord_step_eq hw t
          simp only [dirLbl, q₁.property.1 t, q₂.property.1 t, ↓reduceDIte] at hstep
          exact congrArg (fun z ↦ z.1.2) hstep
        · refine inv_anti₀ (by positivity) ?_
          have hexp : Lk ≤ 2 * ((Lk + 1) / 2) := by omega
          calc (100 ^ 35 : ℝ) ^ Lk
              ≤ (100 ^ 35 : ℝ) ^ (2 * ((Lk + 1) / 2)) :=
                pow_le_pow_right₀ (by norm_num) hexp
            _ = ((100 ^ 70 : ℝ)) ^ ((Lk + 1) / 2) := by rw [pow_mul]; norm_num
            _ = (((100 ^ 70 : ℕ) : ℝ)) ^ ((Lk + 1) / 2) := by rw [Nat.cast_pow]; norm_num
    | inr p =>
      rcases p with ⟨j, q⟩
      dsimp only [bad, lenOf]
      let Zj := osajdaBaseGraph j.val
      let Lj := osajdaPieceLen j.val
      have hLj2 : 2 ≤ Lj := by dsimp [Lj, osajdaPieceLen]; omega
      have hLj_le_gk : Lj ≤ osajdaGirthParam k := by
        have hjk : j.val < k := j.isLt
        dsimp [Lj, osajdaPieceLen, osajdaGirthParam]; omega
      have hcardZj : Fintype.card Zj.V ≤ 2 * 100 ^ (24 * Lj + 1) := by
        have hc := Zj.card_le
        have hmax : max (osajdaGirthParam j.val) 2 = 24 * Lj := by
          dsimp [Lj, osajdaPieceLen, osajdaGirthParam]; omega
        rwa [hmax] at hc
      have hWZj : Fintype.card (RedWalk Zj Lj) ≤ 100 ^ (26 * Lj) :=
        (card_redWalk_le Zj Lj).trans
          ((Nat.mul_le_mul_right _ hcardZj).trans (total_walks_bound hLj2))
      refine (uniformProb_congr'
        (Q := fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
          ∃ q' ∈ (Finset.univ : Finset (RedWalk Zj Lj)),
            walkWord (dirLbl Zk φ) q.val = walkWord (dirLbl Zj (prev.val j)) q'.val)
        (fun _ ↦ by simp only [Finset.mem_univ, true_and]; exact Iff.rfl)).trans_le ?_
      have hunion := uniformProb_exists_le_sum (s := (Finset.univ : Finset (RedWalk Zj Lj)))
        (P := fun q' φ ↦ walkWord (dirLbl Zk φ) q.val = walkWord (dirLbl Zj (prev.val j)) q'.val)
      let e : Fin Lj → BipartiteEdge Zk :=
        fun t ↦ Zk.edgeOf (q.val t.castSucc) (q.val t.succ) (q.property.1 t)
      have hinje := reducedWalk_edges_injective Zk hLj_le_gk q.property.1 q.property.2
      have hsingle : ∀ q' : RedWalk Zj Lj,
          Finset.uniformProb (fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
            walkWord (dirLbl Zk φ) q.val = walkWord (dirLbl Zj (prev.val j)) q'.val) ≤
          (((100 ^ 70 : ℕ) : ℝ) ^ Lj)⁻¹ := by
        intro q'
        let c : Fin Lj → Fin (100 ^ 70) :=
          fun t ↦ prev.val j (Zj.edgeOf (q'.val t.castSucc) (q'.val t.succ) (q'.property.1 t))
        refine (uniformProb_mono' (Q := fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
            ∀ t : Fin Lj, φ (e t) = c t) fun φ hw t ↦ ?_).trans
          (uniformProb_valid_fixed_le (100 ^ 70) e hinje c)
        have hstep := walkWord_step_eq hw t
        simp only [dirLbl, q.property.1 t, q'.property.1 t, ↓reduceDIte] at hstep
        exact congrArg (fun z ↦ z.1.2) hstep
      calc Finset.uniformProb (fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
              ∃ q' ∈ (Finset.univ : Finset (RedWalk Zj Lj)),
                walkWord (dirLbl Zk φ) q.val = walkWord (dirLbl Zj (prev.val j)) q'.val)
          ≤ ∑ q' ∈ (Finset.univ : Finset (RedWalk Zj Lj)),
              Finset.uniformProb (fun φ : BipartiteEdge Zk → Fin (100 ^ 70) ↦
                walkWord (dirLbl Zk φ) q.val = walkWord (dirLbl Zj (prev.val j)) q'.val) := hunion
        _ ≤ ∑ _q' ∈ (Finset.univ : Finset (RedWalk Zj Lj)),
              (((100 ^ 70 : ℕ) : ℝ) ^ Lj)⁻¹ := Finset.sum_le_sum fun q' _ ↦ hsingle q'
        _ = (Fintype.card (RedWalk Zj Lj) : ℝ) * (((100 ^ 70 : ℕ) : ℝ) ^ Lj)⁻¹ := by
            simp [nsmul_eq_mul]
        _ ≤ (100 : ℝ) ^ (26 * Lj) * ((100 ^ 70 : ℝ) ^ Lj)⁻¹ := by
            have hcast : (Fintype.card (RedWalk Zj Lj) : ℝ) ≤ (100 : ℝ) ^ (26 * Lj) := by
              exact_mod_cast hWZj
            have h100 : (((100 ^ 70 : ℕ) : ℝ) ^ Lj)⁻¹ = ((100 ^ 70 : ℝ) ^ Lj)⁻¹ := by
              rw [Nat.cast_pow]; norm_num
            rw [h100]
            exact mul_le_mul_of_nonneg_right hcast (by positivity)
        _ ≤ ((100 ^ 35 : ℝ) ^ Lj)⁻¹ := by
            have hpos1 : (0 : ℝ) < (100 ^ 70 : ℝ) ^ Lj := by positivity
            have hpos2 : (0 : ℝ) < (100 ^ 35 : ℝ) ^ Lj := by positivity
            rw [mul_inv_le_iff₀ hpos1, inv_mul_eq_div, le_div_iff₀ hpos2]
            have hpow1 : (100 : ℝ) ^ (26 * Lj) * (100 ^ 35 : ℝ) ^ Lj = (100 : ℝ) ^ (61 * Lj) := by
              rw [← pow_mul, ← pow_add]; congr 1; omega
            have hpow2 : (100 ^ 70 : ℝ) ^ Lj = (100 : ℝ) ^ (70 * Lj) := by rw [← pow_mul]
            rw [hpow1, hpow2]
            exact pow_le_pow_right₀ (by norm_num) (by omega)
  obtain ⟨φk, hgood⟩ :=
    Finset.exists_forall_not_of_asymmetricLLL supp bad dep x hloc hdep hx0 hx1 hlll
  refine ⟨φk, ?_, ?_⟩
  · intro q₁ q₂ hne
    exact hgood (Sum.inl ⟨⟨q₁, q₂⟩, hne⟩)
  · intro j q₁ q₂ hw
    exact hgood (Sum.inr ⟨j, q₂⟩) ⟨q₁, hw⟩

/-- Transport an edge-coloring along an equality of graph indices. -/
def castColoring {m n : ℕ} (h : m = n)
    (φ : BipartiteEdge (osajdaBaseGraph m) → Fin (100 ^ 70)) :
    BipartiteEdge (osajdaBaseGraph n) → Fin (100 ^ 70) := by
  subst h; exact φ

/-- `castColoring` along any self-equality is the identity. -/
@[simp] theorem castColoring_rfl {n : ℕ} (h : n = n)
    (φ : BipartiteEdge (osajdaBaseGraph n) → Fin (100 ^ 70)) :
    castColoring h φ = φ := rfl

/-- Coherent inductive construction of `GoodPrefix n` for all `n : ℕ`. -/
noncomputable def goodPrefixSeq : (n : ℕ) → GoodPrefix n
  | 0 => ⟨fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j, fun j ↦ Fin.elim0 j⟩
  | n + 1 =>
    let prev := goodPrefixSeq n
    let hex := exists_next_coloring n prev
    let φn := hex.choose
    let hspec := hex.choose_spec
    ⟨fun j ↦ if h : j.val < n then prev.val ⟨j.val, h⟩ else
        castColoring (by omega : n = j.val) φn,
      by
        intro j q₁ q₂ hne
        by_cases h : j.val < n
        · simpa [h] using prev.property.1 ⟨j.val, h⟩ q₁ q₂ hne
        · have hj : j = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
          subst hj
          dsimp only
          rw [dite_eq_right (Nat.lt_irrefl n), castColoring_rfl]
          exact hspec.1 q₁ q₂ hne,
      by
        intro j₁ j₂ hlt q₁ q₂
        have h1 : j₁.val < n := by omega
        by_cases h2 : j₂.val < n
        · simpa [h1, h2] using prev.property.2 ⟨j₁.val, h1⟩ ⟨j₂.val, h2⟩ hlt q₁ q₂
        · have hj₂ : j₂ = ⟨n, Nat.lt_succ_self n⟩ := Fin.ext (by simp; omega)
          subst hj₂
          dsimp only
          rw [dite_eq_left h1, dite_eq_right (Nat.lt_irrefl n), castColoring_rfl]
          exact hspec.2 ⟨j₁.val, h1⟩ q₁ q₂⟩

/-- Coherent sequence of LLL edge-labelings on `osajdaBaseGraph k`. -/
noncomputable def osajdaColoring (k : ℕ) :
    BipartiteEdge (osajdaBaseGraph k) → Fin (100 ^ 70) :=
  (goodPrefixSeq (k + 1)).val ⟨k, Nat.lt_succ_self k⟩

/-- Coherence of `goodPrefixSeq` at index `j < n`. -/
theorem goodPrefixSeq_eq (n : ℕ) (j : Fin n) :
    (goodPrefixSeq n).val j = osajdaColoring j.val := by
  induction n with
  | zero => exact Fin.elim0 j
  | succ m ih =>
    by_cases h : j.val < m
    · have hval : (goodPrefixSeq (m + 1)).val j = (goodPrefixSeq m).val ⟨j.val, h⟩ := by
        simp [goodPrefixSeq, h]
      exact hval.trans (ih ⟨j.val, h⟩)
    · have hj : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext (by simp; omega)
      subst hj
      rfl

/-- **Type A Property**: distinct reduced walks of length `osajdaPieceLen k` in `osajdaBaseGraph k`
read distinct words. -/
theorem osajdaColoring_typeA (k : ℕ)
    (q₁ q₂ : RedWalk (osajdaBaseGraph k) (osajdaPieceLen k)) (hne : q₁ ≠ q₂) :
    walkWord (dirLbl (osajdaBaseGraph k) (osajdaColoring k)) q₁.val ≠
      walkWord (dirLbl (osajdaBaseGraph k) (osajdaColoring k)) q₂.val := by
  have h := (goodPrefixSeq (k + 1)).property.1 ⟨k, Nat.lt_succ_self k⟩ q₁ q₂ hne
  rwa [goodPrefixSeq_eq (k + 1) ⟨k, Nat.lt_succ_self k⟩] at h

/-- **Type B Property**: for `j < k`, no reduced walk of length `osajdaPieceLen j` in
`osajdaBaseGraph k` reads the same word as a reduced walk of length `osajdaPieceLen j` in
`osajdaBaseGraph j`. -/
theorem osajdaColoring_typeB {j k : ℕ} (hjk : j < k)
    (q₁ : RedWalk (osajdaBaseGraph j) (osajdaPieceLen j))
    (q₂ : RedWalk (osajdaBaseGraph k) (osajdaPieceLen j)) :
    walkWord (dirLbl (osajdaBaseGraph k) (osajdaColoring k)) q₂.val ≠
      walkWord (dirLbl (osajdaBaseGraph j) (osajdaColoring j)) q₁.val := by
  have h := (goodPrefixSeq (k + 1)).property.2 ⟨j, by omega⟩ ⟨k, Nat.lt_succ_self k⟩ hjk q₁ q₂
  rw [goodPrefixSeq_eq (k + 1) ⟨k, Nat.lt_succ_self k⟩,
    goodPrefixSeq_eq (k + 1) ⟨j, by omega⟩] at h
  exact h

end LLLInductiveStep

section OsajdaPresentation

/-- Pulled-back edge labeling on `CoverVert (osajdaBaseGraph k)`. -/
noncomputable def osajdaCoverLbl (k : ℕ) (a b : CoverVert (osajdaBaseGraph k)) :
    OsajdaAlpha × Bool :=
  dirLbl (osajdaBaseGraph k) (osajdaColoring k)
    (coverProj (osajdaBaseGraph k) a) (coverProj (osajdaBaseGraph k) b)

/-- Two cover neighbors of `a` with the same base-graph projection coincide. -/
theorem coverAdj_unique_of_proj_eq {k : ℕ} {a b c : CoverVert (osajdaBaseGraph k)}
    (hab : coverAdj (osajdaBaseGraph k) a b) (hac : coverAdj (osajdaBaseGraph k) a c)
    (hproj : coverProj (osajdaBaseGraph k) b = coverProj (osajdaBaseGraph k) c) : b = c := by
  rcases hab with ⟨h1, hf1⟩
  rcases hac with ⟨h2, hf2⟩
  apply Subtype.ext; apply Prod.ext hproj
  rw [hf1, hf2]
  have hedge : (osajdaBaseGraph k).edgeOf a.val.1 b.val.1 h1 =
      (osajdaBaseGraph k).edgeOf a.val.1 c.val.1 h2 := by
    rw [(osajdaBaseGraph k).edgeOf_eq_iff]; exact Or.inl ⟨rfl, hproj⟩
  rw [hedge]

/-- The explicit folded graphical `C'(1/48)` presentation over `OsajdaAlpha` whose `k`-th relator
graph is `CoverVert (osajdaBaseGraph k)`. -/
noncomputable def osajdaPresentation : GraphicalPresentation OsajdaAlpha where
  Rel := ℕ
  V := fun k ↦ CoverVert (osajdaBaseGraph k)
  nonemptyV := fun k ↦ coverVert_nonempty (osajdaBaseGraph k)
  adj := fun k ↦ coverAdj (osajdaBaseGraph k)
  symm := fun k _ _ h ↦ coverAdj_symm (osajdaBaseGraph k) h
  irrefl := fun k a ↦ coverAdj_irrefl (osajdaBaseGraph k) a
  connected := fun k a b ↦ coverAdj_connected (osajdaBaseGraph k) a b
  lbl := osajdaCoverLbl
  lbl_symm := fun k a b h ↦ dirLbl_symm (osajdaBaseGraph k) (osajdaColoring k) h.1
  folded := fun k _ _ _ hab hac hlbl ↦
    coverAdj_unique_of_proj_eq hab hac (dirLbl_folded (osajdaBaseGraph k) (osajdaColoring k)
      hab.1 hac.1 hlbl)
  Deck := fun k ↦ CoverDeck (osajdaBaseGraph k)
  act := fun k ↦ coverAct (osajdaBaseGraph k)
  act_one := fun k a ↦ coverAct_one (osajdaBaseGraph k) a
  act_mul := fun k τ₁ τ₂ a ↦ coverAct_mul (osajdaBaseGraph k) τ₁ τ₂ a
  act_adj := fun k τ _ _ h ↦ coverAct_adj (osajdaBaseGraph k) τ h
  act_lbl := fun _ _ _ _ _ ↦ rfl
  girth := fun k ↦ 2 * osajdaGirthParam k + 1
  girth_pos := fun k ↦ by omega
  girth_le := by
    intro k L p hpos hp hred hclosed
    have hlt := girth_lt_of_reduced_closed_walk
      (coverAdj_irrefl (osajdaBaseGraph k)) (cover_hasNoShortSimpleCycle (osajdaBaseGraph k))
      L p hpos hp hred hclosed
    omega
  smallCancFactor := 48
  smallCanc := by
    intro k₁ k₂ L p₁ p₂ hp₁ hp₂ hred₁ hred₂ hw
    by_cases hsmall : 48 * L < min (2 * osajdaGirthParam k₁ + 1) (2 * osajdaGirthParam k₂ + 1)
    · exact Or.inr hsmall
    · left
      have hLmin : min (osajdaPieceLen k₁) (osajdaPieceLen k₂) ≤ L := by
        simp only [osajdaPieceLen_def, osajdaGirthParam_def] at *
        omega
      -- Project walks to base graphs; foldedness guarantees reducedness
      have hproj_red : ∀ (k : ℕ) (p : Fin (L + 1) → CoverVert (osajdaBaseGraph k))
          (hp : IsGraphWalk (coverAdj (osajdaBaseGraph k)) p) (hred : IsReducedWalk p)
          (L₀ : ℕ) (hL₀ : L₀ ≤ L),
          let q : Fin (L₀ + 1) → (osajdaBaseGraph k).V :=
            fun i ↦ coverProj (osajdaBaseGraph k) (p ⟨i.val, by omega⟩)
          IsGraphWalk (osajdaBaseGraph k).adj q ∧ IsReducedWalk q ∧
            walkWord (dirLbl (osajdaBaseGraph k) (osajdaColoring k)) q =
              (walkWord (osajdaCoverLbl k) p).take L₀ := by
        intro k p hp hred L₀ hL₀
        let q : Fin (L₀ + 1) → (osajdaBaseGraph k).V :=
          fun i ↦ coverProj (osajdaBaseGraph k) (p ⟨i.val, by omega⟩)
        have hq : IsGraphWalk (osajdaBaseGraph k).adj q := fun i ↦ (hp ⟨i.val, by omega⟩).1
        have hqred : IsReducedWalk q := by
          intro i hi heq
          have h1 : coverAdj (osajdaBaseGraph k) (p ⟨i + 1, by omega⟩) (p ⟨i, by omega⟩) :=
            coverAdj_symm (osajdaBaseGraph k) (hp ⟨i, by omega⟩)
          have h2 : coverAdj (osajdaBaseGraph k) (p ⟨i + 1, by omega⟩) (p ⟨i + 2, by omega⟩) :=
            hp ⟨i + 1, by omega⟩
          exact hred i (by omega) (coverAdj_unique_of_proj_eq h1 h2 heq)
        have htake : walkWord (dirLbl (osajdaBaseGraph k) (osajdaColoring k)) q =
            (walkWord (osajdaCoverLbl k) p).take L₀ := by
          refine List.ext_getElem ?_ ?_
          · rw [walkWord_length, List.length_take, walkWord_length, Nat.min_eq_left hL₀]
          · intro i hi1 hi2
            rw [List.getElem_take]
            simp only [walkWord_def, List.getElem_map, List.getElem_finRange, Fin.cast_mk,
              Fin.castSucc_mk, Fin.succ_mk, q, osajdaCoverLbl]
        exact ⟨hq, hqred, htake⟩
      by_cases heq : k₁ = k₂
      · subst heq
        set L₀ := osajdaPieceLen k₁
        have hLge : L₀ ≤ L := by simpa [L₀] using hLmin
        obtain ⟨hq₁, hqr₁, hw₁⟩ := hproj_red k₁ p₁ hp₁ hred₁ L₀ hLge
        obtain ⟨hq₂, hqr₂, hw₂⟩ := hproj_red k₁ p₂ hp₂ hred₂ L₀ hLge
        let r₁ : RedWalk (osajdaBaseGraph k₁) L₀ := ⟨_, hq₁, hqr₁⟩
        let r₂ : RedWalk (osajdaBaseGraph k₁) L₀ := ⟨_, hq₂, hqr₂⟩
        have hrw : walkWord (dirLbl (osajdaBaseGraph k₁) (osajdaColoring k₁)) r₁.val =
            walkWord (dirLbl (osajdaBaseGraph k₁) (osajdaColoring k₁)) r₂.val := by
          rw [hw₁, hw₂, hw]
        have hr_eq : r₁ = r₂ := by
          by_contra hne
          exact osajdaColoring_typeA k₁ r₁ r₂ hne hrw
        have hproj0 : coverProj (osajdaBaseGraph k₁) (p₁ 0) =
            coverProj (osajdaBaseGraph k₁) (p₂ 0) :=
          congrFun (congrArg Subtype.val hr_eq) 0
        obtain ⟨τ, hτ⟩ := coverDeck_transitive (osajdaBaseGraph k₁) hproj0
        exact ⟨rfl, τ, hτ.symm⟩
      · exfalso
        rcases lt_or_gt_of_ne heq with hlt | hgt
        · set L₀ := osajdaPieceLen k₁
          have hLge : L₀ ≤ L := by simp only [L₀, osajdaPieceLen_def] at hLmin ⊢; omega
          obtain ⟨hq₁, hqr₁, hw₁⟩ := hproj_red k₁ p₁ hp₁ hred₁ L₀ hLge
          obtain ⟨hq₂, hqr₂, hw₂⟩ := hproj_red k₂ p₂ hp₂ hred₂ L₀ hLge
          have hrw : walkWord (dirLbl (osajdaBaseGraph k₂) (osajdaColoring k₂))
                (fun i : Fin (L₀ + 1) ↦ coverProj (osajdaBaseGraph k₂) (p₂ ⟨i.val, by omega⟩)) =
              walkWord (dirLbl (osajdaBaseGraph k₁) (osajdaColoring k₁))
                (fun i : Fin (L₀ + 1) ↦
                  coverProj (osajdaBaseGraph k₁) (p₁ ⟨i.val, by omega⟩)) := by
            rw [hw₂, hw₁, hw]
          exact osajdaColoring_typeB hlt ⟨_, hq₁, hqr₁⟩ ⟨_, hq₂, hqr₂⟩ hrw
        · set L₀ := osajdaPieceLen k₂
          have hLge : L₀ ≤ L := by simp only [L₀, osajdaPieceLen_def] at hLmin ⊢; omega
          obtain ⟨hq₁, hqr₁, hw₁⟩ := hproj_red k₁ p₁ hp₁ hred₁ L₀ hLge
          obtain ⟨hq₂, hqr₂, hw₂⟩ := hproj_red k₂ p₂ hp₂ hred₂ L₀ hLge
          have hrw : walkWord (dirLbl (osajdaBaseGraph k₁) (osajdaColoring k₁))
                (fun i : Fin (L₀ + 1) ↦ coverProj (osajdaBaseGraph k₁) (p₁ ⟨i.val, by omega⟩)) =
              walkWord (dirLbl (osajdaBaseGraph k₂) (osajdaColoring k₂))
                (fun i : Fin (L₀ + 1) ↦
                  coverProj (osajdaBaseGraph k₂) (p₂ ⟨i.val, by omega⟩)) := by
            rw [hw₁, hw₂, hw]
          exact osajdaColoring_typeB hgt ⟨_, hq₂, hqr₂⟩ ⟨_, hq₁, hqr₁⟩ hrw

end OsajdaPresentation

end Group
