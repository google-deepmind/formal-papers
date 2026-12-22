module

public import PaperLib.Combinatorics.HereditaryGraph.BipartiteBiModule
public import PaperLib.Combinatorics.HereditaryGraph.Speed

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

/-!
# Factorial Speed of Hereditary Bipartite Classes via Bi-Module Decomposition

Paper-independent enumeration engine showing that any hereditary class $\mathcal{X}$ of bipartite
graphs in which every prime (bi-module-free) finite graph on at least $5$ vertices has a vertex of
degree at most $1$ or bipartite co-degree at most $1$ has at most factorial speed of growth
($\log |\mathcal{X}_n| = O(n \log n)$).

## Proof overview

Let $c(n)$ denote the number of bipartitioned labeled graphs $(G, A)$ on $\mathrm{Fin}\, n$ with
$G \in \mathcal{X}$ and $G$ bipartite with parts $(A, A^c)$. Then $|\mathcal{X}_n| \le c(n)$.
For $n \ge 5$, every $(G, A)$ falls into one of three regimes:
1. **Low-degree or low-co-degree vertex**: some vertex $v$ has $\le 1$ neighbor or $\le 1$
   non-neighbor on the opposite side, contributing at most $4 n (n + 1) \, c(n - 1)$ pairs.
2. **Same-side false twins**: a proper nontrivial bi-module $U$ contained in $A$ or in $A^c$
   furnishes two distinct same-side twins $u_1, u_2$, contributing at most $n^2 \, c(n - 1)$ pairs.
3. **Two-sided proper nontrivial bi-module**: a bi-module $U$ meeting both $A$ and $A^c$ with
   $3 \le k = |U| \le n - 1$ uniquely decomposes $(G, A)$ into $G[U]$ (on $k$ vertices) and
   $G[U^c \cup \{a_0, b_0\}]$ (on $n - k + 2$ vertices, where $a_0 = \min(A \cap U)$ and
   $b_0 = \min(A^c \cap U)$), contributing at most
   $\sum_{k=3}^{n-1} \binom{n}{k} c(k) c(n - k + 2)$ pairs.

Strong induction yields $c(m) \le 500^{m - 3} (m!)^5$ for all $m \ge 3$ via the telescoping bound
$\sum_{b=1}^{n-3} \frac{1}{(b + 2)(b + 3)} \le \frac{1}{3}$, whence
$|\mathcal{X}_n| \le (500 n)^{5 n}$ for all $n \ge 1$.

## Main declarations

- `PaperLib.SimpleGraph.hasAtMostFactorialSpeed_of_prime_deg_or_codeg_le_one`

## References

* Bogdan Alecu, Vladimir E. Alekseev, Aistis Atminas, Vadim Lozin, Viktor Zamaraev, *Graph
  parameters, implicit representations and factorial properties*, arXiv:2303.04453 (2023)
  (source licensed under CC BY 4.0).
-/

public section

open scoped Finset

open SimpleGraph

namespace PaperLib.SimpleGraph

private abbrev BipartitionedInClass (X : GraphClass) (n : ℕ) : Type :=
  { p : SimpleGraph (Fin n) × Finset (Fin n) //
      p.1.IsBipartiteWith (p.2 : Set (Fin n)) (p.2 : Set (Fin n))ᶜ ∧ X p.1 }

private lemma finite_bipartitionedInClass (X : GraphClass) (n : ℕ) :
    Finite (BipartitionedInClass X n) := by
  have : Finite (SimpleGraph (Fin n)) :=
    Finite.of_injective (fun G : SimpleGraph (Fin n) ↦ G.Adj) fun _ _ h ↦ SimpleGraph.ext h
  exact Subtype.finite

private noncomputable def bipCount (X : GraphClass) (n : ℕ) : ℕ :=
  Nat.card (BipartitionedInClass X n)

private lemma classSpeed_le_bipCount {X : GraphClass}
    (hbip : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsBipartite) (n : ℕ) :
    classSpeed X n ≤ bipCount X n := by
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  rw [classSpeed_eq_natCard, bipCount]
  have hpart : ∀ G : labeledGraphsInClass X n,
      ∃ A : Finset (Fin n), G.val.IsBipartiteWith (A : Set (Fin n)) (A : Set (Fin n))ᶜ := by
    intro G
    obtain ⟨c⟩ := hbip G.val G.property
    refine ⟨Finset.univ.filter fun v ↦ c v = 0, disjoint_compl_right, fun u v huv ↦ ?_⟩
    have hne : c u ≠ c v := c.valid huv
    by_cases hcu : c u = 0
    · left; exact ⟨by simp [hcu], by simp [show c v ≠ 0 from fun h ↦ hne (hcu.trans h.symm)]⟩
    · have hcv : c v = 0 := by omega
      right; exact ⟨by simp [hcu], by simp [hcv]⟩
  choose fA hfA using hpart
  refine Nat.card_le_card_of_injective
    (fun G : labeledGraphsInClass X n ↦
        (⟨(G.val, fA G), hfA G, G.property⟩ : BipartitionedInClass X n)) ?_
  intro G₁ G₂ hEq
  exact Subtype.ext (congrArg (fun p ↦ p.val.1) hEq)

private lemma bipCount_le_two_pow (X : GraphClass) (n : ℕ) :
    bipCount X n ≤ 2 ^ (n * n + n) := by
  classical
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  let enc : BipartitionedInClass X n → (Fin n × Fin n → Bool) × (Fin n → Bool) :=
    fun p ↦ (fun ij ↦ decide (p.val.1.Adj ij.1 ij.2), fun i ↦ decide (i ∈ p.val.2))
  have henc : Function.Injective enc := by
    intro p₁ p₂ hEq
    have h1 := congrArg Prod.fst hEq
    have h2 := congrArg Prod.snd hEq
    refine Subtype.ext (Prod.ext ?_ ?_)
    · ext u v
      have := congrFun h1 (u, v)
      simpa [enc] using this
    · ext u
      have := congrFun h2 u
      simpa [enc] using this
  calc bipCount X n
      ≤ Nat.card ((Fin n × Fin n → Bool) × (Fin n → Bool)) :=
        Nat.card_le_card_of_injective enc henc
    _ = 2 ^ (n * n + n) := by
        simp [Nat.pow_add]

private lemma induce_isBipartiteWith_compl {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {A : Finset V} (hbip : G.IsBipartiteWith (A : Set V) (A : Set V)ᶜ)
    (S : Finset V) (e : Fin #S ≃ S) :
    ((G.induce (S : Set V)).comap e).IsBipartiteWith
      ((Finset.univ.filter fun i : Fin #S ↦ (e i).val ∈ A) : Set (Fin #S))
      ((Finset.univ.filter fun i : Fin #S ↦ (e i).val ∈ A) : Set (Fin #S))ᶜ := by
  refine ⟨disjoint_compl_right, fun u v huv ↦ ?_⟩
  have h1 : G.Adj (e u).val (e v).val := huv
  rcases hbip.mem_of_adj h1 with ⟨hu, hv⟩ | ⟨hu, hv⟩
  · left; exact ⟨by simpa using hu, by simpa using hv⟩
  · right; exact ⟨by simpa using hu, by simpa using hv⟩

private lemma hereditary_induce_comap {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} {G : SimpleGraph (Fin n)} (hG : X G) (S : Finset (Fin n)) (e : Fin #S ≃ S) :
    X ((G.induce (S : Set (Fin n))).comap e) := by
  have hsub : X (G.induce (S : Set (Fin n))) := hX.induce G (S : Set (Fin n)) hG
  let iso : (G.induce (S : Set (Fin n))) ≃g ((G.induce (S : Set (Fin n))).comap e) :=
    { toEquiv := e.symm
      map_rel_iff' := fun {a b} ↦ by simp [e.apply_symm_apply] }
  exact hX.isGraphClass iso hsub

private noncomputable def restrictBip {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} (p : BipartitionedInClass X n) (S : Finset (Fin n)) :
    BipartitionedInClass X #S :=
  let e : Fin #S ≃ S := (S.orderIsoOfFin rfl).toEquiv
  ⟨((p.val.1.induce (S : Set (Fin n))).comap e,
      Finset.univ.filter fun i : Fin #S ↦ (e i).val ∈ p.val.2),
    induce_isBipartiteWith_compl p.property.1 S e,
    hereditary_induce_comap hX p.property.2 S e⟩

private lemma restrictBip_adj_iff {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} (p : BipartitionedInClass X n) (S : Finset (Fin n)) {u v : Fin n}
    (hu : u ∈ S) (hv : v ∈ S) :
    (restrictBip hX p S).val.1.Adj ((S.orderIsoOfFin rfl).toEquiv.symm ⟨u, hu⟩)
      ((S.orderIsoOfFin rfl).toEquiv.symm ⟨v, hv⟩) ↔ p.val.1.Adj u v := by
  dsimp only [restrictBip]
  simp

private lemma restrictBip_mem_iff {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} (p : BipartitionedInClass X n) (S : Finset (Fin n)) {u : Fin n} (hu : u ∈ S) :
    ((S.orderIsoOfFin rfl).toEquiv.symm ⟨u, hu⟩) ∈ (restrictBip hX p S).val.2 ↔ u ∈ p.val.2 := by
  dsimp only [restrictBip]
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply]

private lemma eq_of_cast_eq {X : GraphClass} {m₁ m₂ : ℕ} (h : m₁ = m₂)
    {x y : BipartitionedInClass X m₁} (hxy : h ▸ x = h ▸ y) : x = y := by
  subst h
  exact hxy

private lemma card_sdiff_singleton_fin {n : ℕ} (v : Fin n) :
    #(Finset.univ.erase v) = n - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]

private noncomputable def cast_restrict_erase {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} (p : BipartitionedInClass X n) (v : Fin n) :
    BipartitionedInClass X (n - 1) :=
  (card_sdiff_singleton_fin v) ▸ restrictBip hX p (Finset.univ.erase v)

private lemma eq_of_cast_restrict_erase_eq {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} {p₁ p₂ : BipartitionedInClass X n} {v : Fin n}
    (h : cast_restrict_erase hX p₁ v = cast_restrict_erase hX p₂ v) :
    (∀ u ≠ v, u ∈ p₁.val.2 ↔ u ∈ p₂.val.2) ∧
      (∀ u ≠ v, ∀ w ≠ v, p₁.val.1.Adj u w ↔ p₂.val.1.Adj u w) := by
  have h' : restrictBip hX p₁ (Finset.univ.erase v) =
      restrictBip hX p₂ (Finset.univ.erase v) :=
    eq_of_cast_eq (card_sdiff_singleton_fin v) h
  refine ⟨fun u hu ↦ ?_, fun u hu w hw ↦ ?_⟩
  · have huS : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
    rw [← restrictBip_mem_iff hX p₁ _ huS, ← restrictBip_mem_iff hX p₂ _ huS, h']
  · have huS : u ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hu, Finset.mem_univ u⟩
    have hwS : w ∈ Finset.univ.erase v := Finset.mem_erase.mpr ⟨hw, Finset.mem_univ w⟩
    rw [← restrictBip_adj_iff hX p₁ _ huS hwS, ← restrictBip_adj_iff hX p₂ _ huS hwS, h']

private lemma hasLowDegOrCodeg_card_le {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} :
    let S₁ : Set (BipartitionedInClass X n) :=
      { p | ∃ v : Fin n, (p.val.1.neighborSet v).ncard ≤ 1 ∨
        ((p.val.1.bipartiteComplOn (p.val.2 : Set (Fin n))
          (p.val.2 : Set (Fin n))ᶜ).neighborSet v).ncard ≤ 1 }
    S₁.ncard ≤ 4 * n * (n + 1) * bipCount X (n - 1) := by
  classical
  intro S₁
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  have : Finite (BipartitionedInClass X (n - 1)) := finite_bipartitionedInClass X (n - 1)
  have hchoice : ∀ p : S₁,
      ∃ (v : Fin n) (isCompl : Bool) (opt : Option (Fin n)),
        ∀ w : Fin n, w ≠ v →
          (isCompl = false → (p.val.val.1.Adj v w ↔ opt = some w)) ∧
          (isCompl = true → ((p.val.val.1.bipartiteComplOn (p.val.val.2 : Set (Fin n))
            (p.val.val.2 : Set (Fin n))ᶜ).Adj v w ↔ opt = some w)) := by
    intro ⟨p, v, hv⟩
    rcases hv with hdeg | hcodeg
    · by_cases hne : (p.val.1.neighborSet v).Nonempty
      · obtain ⟨u, hu⟩ := hne
        refine ⟨v, false, some u, fun w _ ↦ ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩⟩
        refine ⟨fun hw ↦ ?_, fun h ↦ by cases h; exact hu⟩
        have hsub : ({u, w} : Set (Fin n)) ⊆ p.val.1.neighborSet v := by
          intro z hz; rcases hz with rfl | rfl <;> assumption
        by_contra hne_uw
        have h2 : 2 ≤ (p.val.1.neighborSet v).ncard := by
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_pair (fun h ↦ hne_uw (congrArg some h))] at this
        omega
      · refine ⟨v, false, none, fun w _ ↦ ⟨fun _ ↦ ?_, (fun h ↦ by cases h)⟩⟩
        exact ⟨fun hw ↦ False.elim (hne ⟨w, hw⟩), (fun h ↦ by cases h)⟩
    · let H := p.val.1.bipartiteComplOn (p.val.2 : Set (Fin n)) (p.val.2 : Set (Fin n))ᶜ
      by_cases hne : (H.neighborSet v).Nonempty
      · obtain ⟨u, hu⟩ := hne
        refine ⟨v, true, some u, fun w _ ↦ ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩⟩
        refine ⟨fun hw ↦ ?_, fun h ↦ by cases h; exact hu⟩
        have hsub : ({u, w} : Set (Fin n)) ⊆ H.neighborSet v := by
          intro z hz; rcases hz with rfl | rfl <;> assumption
        by_contra hne_uw
        have h2 : 2 ≤ (H.neighborSet v).ncard := by
          have := Set.ncard_le_ncard hsub (Set.toFinite _)
          rwa [Set.ncard_pair (fun h ↦ hne_uw (congrArg some h))] at this
        dsimp only [H] at h2
        omega
      · refine ⟨v, true, none, fun w _ ↦ ⟨(fun h ↦ by cases h), fun _ ↦ ?_⟩⟩
        exact ⟨fun hw ↦ False.elim (hne ⟨w, hw⟩), (fun h ↦ by cases h)⟩
  choose fv fc fopt hf using hchoice
  let enc : S₁ → Fin n × Bool × Bool × Option (Fin n) × BipartitionedInClass X (n - 1) :=
    fun p ↦ (fv p, decide (fv p ∈ p.val.val.2), fc p, fopt p, cast_restrict_erase hX p.val (fv p))
  have henc : Function.Injective enc := by
    intro p₁ p₂ hEq
    have hv : fv p₁ = fv p₂ := congrArg Prod.fst hEq
    have hside : decide (fv p₁ ∈ p₁.val.val.2) = decide (fv p₂ ∈ p₂.val.val.2) :=
      congrArg (fun x ↦ x.2.1) hEq
    have hc : fc p₁ = fc p₂ := congrArg (fun x ↦ x.2.2.1) hEq
    have ho : fopt p₁ = fopt p₂ := congrArg (fun x ↦ x.2.2.2.1) hEq
    have hrest : cast_restrict_erase hX p₁.val (fv p₁) = cast_restrict_erase hX p₂.val (fv p₂) :=
      congrArg (fun x ↦ x.2.2.2.2) hEq
    rw [← hv] at hside hrest
    obtain ⟨hArest, hAdjrest⟩ := eq_of_cast_restrict_erase_eq hX hrest
    have hA : p₁.val.val.2 = p₂.val.val.2 := by
      ext u
      by_cases huv : u = fv p₁
      · subst huv; simpa using hside
      · exact hArest u huv
    have hG : p₁.val.val.1 = p₂.val.val.1 := by
      have hadjv : ∀ w : Fin n, w ≠ fv p₁ → (p₁.val.val.1.Adj (fv p₁) w ↔
          p₂.val.val.1.Adj (fv p₁) w) := by
        intro w hw
        have h1 := hf p₁ w hw
        have h2 := hf p₂ w (hv ▸ hw)
        rw [← hv, ← hc, ← ho] at h2
        cases hfc : fc p₁
        · rw [h1.1 hfc, h2.1 hfc]
        · have hiff := (h1.2 hfc).trans (h2.2 hfc).symm
          simp only [bipartiteComplOn_adj, hA] at hiff
          by_cases hcross : ((fv p₁ ∈ p₂.val.val.2 ∧ w ∉ p₂.val.val.2) ∨
              (fv p₁ ∉ p₂.val.val.2 ∧ w ∈ p₂.val.val.2))
          · have hnot : ¬ p₁.val.val.1.Adj (fv p₁) w ↔ ¬ p₂.val.val.1.Adj (fv p₁) w := by
              simpa [hw.symm, hcross] using hiff
            exact not_iff_not.mp hnot
          · have hno1 : ¬ p₁.val.val.1.Adj (fv p₁) w := fun hadj ↦ by
              rcases p₁.val.property.1.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hcross (Or.inl ⟨hA ▸ ha, hA ▸ hb⟩)
              · exact hcross (Or.inr ⟨hA ▸ ha, hA ▸ hb⟩)
            have hno2 : ¬ p₂.val.val.1.Adj (fv p₁) w := fun hadj ↦ by
              rcases p₂.val.property.1.mem_of_adj hadj with ⟨ha, hb⟩ | ⟨ha, hb⟩
              · exact hcross (Or.inl ⟨ha, hb⟩)
              · exact hcross (Or.inr ⟨ha, hb⟩)
            exact iff_of_false hno1 hno2
      ext u w
      by_cases hu : u = fv p₁
      · subst hu
        by_cases hw : w = fv p₁
        · subst hw; simp
        · exact hadjv w hw
      · by_cases hw : w = fv p₁
        · subst hw
          exact ⟨fun h ↦ (hadjv u hu).mp h.symm |>.symm,
            fun h ↦ (hadjv u hu).mpr h.symm |>.symm⟩
        · exact hAdjrest u hu w hw
    exact Subtype.ext (Subtype.ext (Prod.ext hG hA))
  rw [← Nat.card_coe_set_eq]
  calc Nat.card S₁
      ≤ Nat.card (Fin n × Bool × Bool × Option (Fin n) × BipartitionedInClass X (n - 1)) :=
        Nat.card_le_card_of_injective enc henc
    _ = 4 * n * (n + 1) * bipCount X (n - 1) := by
        simp [bipCount]
        ring

private lemma hasSameSideTwins_card_le {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n : ℕ} :
    let S₂ : Set (BipartitionedInClass X n) :=
      { p | ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ (u₁ ∈ p.val.2 ↔ u₂ ∈ p.val.2) ∧
        ∀ w : Fin n, p.val.1.Adj u₁ w ↔ p.val.1.Adj u₂ w }
    S₂.ncard ≤ n * n * bipCount X (n - 1) := by
  classical
  intro S₂
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  have : Finite (BipartitionedInClass X (n - 1)) := finite_bipartitionedInClass X (n - 1)
  choose fu₁ fu₂ hne hside htw using fun p : S₂ ↦ p.property
  let enc : S₂ → Fin n × Fin n × BipartitionedInClass X (n - 1) :=
    fun p ↦ (fu₁ p, fu₂ p, cast_restrict_erase hX p.val (fu₁ p))
  have henc : Function.Injective enc := by
    intro p₁ p₂ hEq
    have hu1 : fu₁ p₁ = fu₁ p₂ := congrArg Prod.fst hEq
    have hu2 : fu₂ p₁ = fu₂ p₂ := congrArg (fun x ↦ x.2.1) hEq
    have hrest : cast_restrict_erase hX p₁.val (fu₁ p₁) = cast_restrict_erase hX p₂.val (fu₁ p₂) :=
      congrArg (fun x ↦ x.2.2) hEq
    rw [← hu1] at hrest
    obtain ⟨hArest, hAdjrest⟩ := eq_of_cast_restrict_erase_eq hX hrest
    have hne12 : fu₂ p₁ ≠ fu₁ p₁ := (hne p₁).symm
    have hA : p₁.val.val.2 = p₂.val.val.2 := by
      ext u
      by_cases hu : u = fu₁ p₁
      · subst hu
        rw [hside p₁, hArest (fu₂ p₁) hne12, hu2, ← hside p₂, ← hu1]
      · exact hArest u hu
    have hG : p₁.val.val.1 = p₂.val.val.1 := by
      have hadj1 : ∀ w : Fin n, w ≠ fu₁ p₁ →
          (p₁.val.val.1.Adj (fu₁ p₁) w ↔ p₂.val.val.1.Adj (fu₁ p₁) w) := by
        intro w hw
        rw [htw p₁ w, hAdjrest (fu₂ p₁) hne12 w hw, hu2, ← htw p₂ w, ← hu1]
      ext u w
      by_cases hu : u = fu₁ p₁
      · subst hu
        by_cases hw : w = fu₁ p₁
        · subst hw; simp
        · exact hadj1 w hw
      · by_cases hw : w = fu₁ p₁
        · subst hw
          exact ⟨fun h ↦ (hadj1 u hu).mp h.symm |>.symm,
            fun h ↦ (hadj1 u hu).mpr h.symm |>.symm⟩
        · exact hAdjrest u hu w hw
    exact Subtype.ext (Subtype.ext (Prod.ext hG hA))
  rw [← Nat.card_coe_set_eq]
  calc Nat.card S₂
      ≤ Nat.card (Fin n × Fin n × BipartitionedInClass X (n - 1)) :=
        Nat.card_le_card_of_injective enc henc
    _ = n * n * bipCount X (n - 1) := by
        simp [bipCount, mul_assoc]

private lemma twoSidedBiModule_fixed_card_le {X : GraphClass} (hX : IsHereditaryGraphClass X)
    {n k : ℕ} (U : Finset (Fin n)) (hUcard : #U = k) :
    let S_U : Set (BipartitionedInClass X n) :=
      { p | p.val.1.IsBipartiteBiModule (p.val.2 : Set (Fin n)) (p.val.2 : Set (Fin n))ᶜ (U : Set
          (Fin n))
          ∧ (U ∩ p.val.2).Nonempty ∧ (U \ p.val.2).Nonempty }
    S_U.ncard ≤ bipCount X k * bipCount X (n - k + 2) := by
  classical
  intro S_U
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  have : Finite (BipartitionedInClass X k) := finite_bipartitionedInClass X k
  have : Finite (BipartitionedInClass X (n - k + 2)) := finite_bipartitionedInClass X (n - k + 2)
  let a0 : S_U → Fin n := fun p ↦ (U ∩ p.val.val.2).min' p.property.2.1
  let b0 : S_U → Fin n := fun p ↦ (U \ p.val.val.2).min' p.property.2.2
  have ha0_mem : ∀ p : S_U, a0 p ∈ U ∧ a0 p ∈ p.val.val.2 := fun p ↦
    Finset.mem_inter.mp (Finset.min'_mem _ p.property.2.1)
  have hb0_mem : ∀ p : S_U, b0 p ∈ U ∧ b0 p ∉ p.val.val.2 := fun p ↦
    Finset.mem_sdiff.mp (Finset.min'_mem _ p.property.2.2)
  let W : S_U → Finset (Fin n) := fun p ↦ insert (a0 p) (insert (b0 p) Uᶜ)
  have hWcard : ∀ p : S_U, #(W p) = n - k + 2 := fun p ↦ by
    have haU : a0 p ∉ Uᶜ := by simp [(ha0_mem p).1]
    have hbU : b0 p ∉ Uᶜ := by simp [(hb0_mem p).1]
    have hab : a0 p ≠ b0 p := fun h ↦ (hb0_mem p).2 (h ▸ (ha0_mem p).2)
    have hUc : #(Uᶜ : Finset (Fin n)) = n - k := by
      rw [Finset.card_compl, Fintype.card_fin, hUcard]
    simp only [W, Finset.card_insert_of_notMem, Finset.mem_insert, not_or, hab, haU, hbU,
      not_false_eq_true, and_self, hUc]
  let enc : S_U → BipartitionedInClass X k × BipartitionedInClass X (n - k + 2) :=
    fun p ↦ (hUcard ▸ restrictBip hX p.val U, hWcard p ▸ restrictBip hX p.val (W p))
  have henc : Function.Injective enc := by
    intro p₁ p₂ hEq
    have h1 : restrictBip hX p₁.val U = restrictBip hX p₂.val U :=
      eq_of_cast_eq hUcard (congrArg Prod.fst hEq)
    have hAU : ∀ u ∈ U, u ∈ p₁.val.val.2 ↔ u ∈ p₂.val.val.2 := fun u hu ↦ by
      rw [← restrictBip_mem_iff hX p₁.val U hu, ← restrictBip_mem_iff hX p₂.val U hu, h1]
    have hAdjU : ∀ u ∈ U, ∀ v ∈ U, p₁.val.val.1.Adj u v ↔ p₂.val.val.1.Adj u v := fun u hu v hv ↦ by
      rw [← restrictBip_adj_iff hX p₁.val U hu hv, ← restrictBip_adj_iff hX p₂.val U hu hv, h1]
    have hIntEq : U ∩ p₁.val.val.2 = U ∩ p₂.val.val.2 := by
      ext u; simp only [Finset.mem_inter]; exact and_congr_right (hAU u)
    have hSdiffEq : U \ p₁.val.val.2 = U \ p₂.val.val.2 := by
      ext u; simp only [Finset.mem_sdiff]; exact and_congr_right fun hu ↦ not_congr (hAU u hu)
    have ha0Eq : a0 p₁ = a0 p₂ := by simp only [a0, hIntEq]
    have hb0Eq : b0 p₁ = b0 p₂ := by simp only [b0, hSdiffEq]
    have hWEq : W p₁ = W p₂ := by simp only [W, ha0Eq, hb0Eq]
    have h2 : ∀ {W₁ W₂ : Finset (Fin n)} (hW : W₁ = W₂)
        (hc₁ : #W₁ = n - k + 2) (hc₂ : #W₂ = n - k + 2),
        hc₁ ▸ restrictBip hX p₁.val W₁ = hc₂ ▸ restrictBip hX p₂.val W₂ →
        (∀ u ∈ W₁, u ∈ p₁.val.val.2 ↔ u ∈ p₂.val.val.2) ∧
        (∀ u ∈ W₁, ∀ v ∈ W₁, p₁.val.val.1.Adj u v ↔ p₂.val.val.1.Adj u v) := by
      intro W₁ W₂ hW hc₁ hc₂ hcast
      subst hW
      have heq : restrictBip hX p₁.val W₁ = restrictBip hX p₂.val W₁ := eq_of_cast_eq hc₁ hcast
      exact ⟨fun u hu ↦ by
          rw [← restrictBip_mem_iff hX p₁.val W₁ hu, ← restrictBip_mem_iff hX p₂.val W₁ hu, heq],
        fun u hu v hv ↦ by
          rw [← restrictBip_adj_iff hX p₁.val W₁ hu hv, ← restrictBip_adj_iff hX p₂.val W₁ hu hv,
              heq]⟩
    have hsnd : hWcard p₁ ▸ restrictBip hX p₁.val (W p₁) =
        hWcard p₂ ▸ restrictBip hX p₂.val (W p₂) :=
      congrArg Prod.snd hEq
    obtain ⟨hAW, hAdjW⟩ := h2 hWEq (hWcard p₁) (hWcard p₂) hsnd
    have hA : p₁.val.val.2 = p₂.val.val.2 := by
      ext u
      by_cases hu : u ∈ U
      · exact hAU u hu
      · exact hAW u (by simp [W, hu])
    have hcross : ∀ u ∈ U, ∀ v ∉ U, p₁.val.val.1.Adj u v ↔ p₂.val.val.1.Adj u v := by
      intro u hu v hv
      have hvW : v ∈ W p₁ := by simp [W, hv]
      have ha0W : a0 p₁ ∈ W p₁ := by simp [W]
      have hb0W : b0 p₁ ∈ W p₁ := by simp [W]
      by_cases huA : u ∈ p₁.val.val.2
      · by_cases hvA : v ∈ p₁.val.val.2
        · exact iff_of_false
            (p₁.val.property.1.not_adj_of_mem_left huA hvA)
            (p₂.val.property.1.not_adj_of_mem_left (hA ▸ huA) (hA ▸ hvA))
        · have hm1 := (isBipartiteBiModule_def _ _ _ _).mp p₁.property.1
          have hm2 := (isBipartiteBiModule_def _ _ _ _).mp p₂.property.1
          have h1u : p₁.val.val.1.Adj u v ↔ p₁.val.val.1.Adj (a0 p₁) v := by
            rcases hm1.1 v ⟨hvA, hv⟩ with hall | hnone
            · exact iff_of_true (hall u ⟨huA, hu⟩) (hall (a0 p₁) ⟨(ha0_mem p₁).2, (ha0_mem p₁).1⟩)
            · exact iff_of_false (hnone u ⟨huA, hu⟩)
                (hnone (a0 p₁) ⟨(ha0_mem p₁).2, (ha0_mem p₁).1⟩)
          have h2u : p₂.val.val.1.Adj u v ↔ p₂.val.val.1.Adj (a0 p₁) v := by
            rcases hm2.1 v ⟨hA ▸ hvA, hv⟩ with hall | hnone
            · exact iff_of_true (hall u ⟨hA ▸ huA, hu⟩)
                (hall (a0 p₁) ⟨ha0Eq ▸ (ha0_mem p₂).2, ha0Eq ▸ (ha0_mem p₂).1⟩)
            · exact iff_of_false (hnone u ⟨hA ▸ huA, hu⟩)
                (hnone (a0 p₁) ⟨ha0Eq ▸ (ha0_mem p₂).2, ha0Eq ▸ (ha0_mem p₂).1⟩)
          rw [h1u, h2u, hAdjW (a0 p₁) ha0W v hvW]
      · by_cases hvA : v ∈ p₁.val.val.2
        · have hm1 := (isBipartiteBiModule_def _ _ _ _).mp p₁.property.1
          have hm2 := (isBipartiteBiModule_def _ _ _ _).mp p₂.property.1
          have h1u : p₁.val.val.1.Adj u v ↔ p₁.val.val.1.Adj (b0 p₁) v := by
            rcases hm1.2 v ⟨hvA, hv⟩ with hall | hnone
            · exact iff_of_true (hall u ⟨huA, hu⟩).symm
                (hall (b0 p₁) ⟨(hb0_mem p₁).2, (hb0_mem p₁).1⟩).symm
            · exact iff_of_false (fun h ↦ hnone u ⟨huA, hu⟩ h.symm)
                (fun h ↦ hnone (b0 p₁) ⟨(hb0_mem p₁).2, (hb0_mem p₁).1⟩ h.symm)
          have h2u : p₂.val.val.1.Adj u v ↔ p₂.val.val.1.Adj (b0 p₁) v := by
            rcases hm2.2 v ⟨hA ▸ hvA, hv⟩ with hall | hnone
            · exact iff_of_true (hall u ⟨hA ▸ huA, hu⟩).symm
                (hall (b0 p₁) ⟨hb0Eq ▸ (hb0_mem p₂).2, hb0Eq ▸ (hb0_mem p₂).1⟩).symm
            · exact iff_of_false (fun h ↦ hnone u ⟨hA ▸ huA, hu⟩ h.symm)
                (fun h ↦ hnone (b0 p₁) ⟨hb0Eq ▸ (hb0_mem p₂).2, hb0Eq ▸ (hb0_mem p₂).1⟩ h.symm)
          rw [h1u, h2u, hAdjW (b0 p₁) hb0W v hvW]
        · exact iff_of_false
            (p₁.val.property.1.not_adj_of_mem_right huA hvA)
            (p₂.val.property.1.not_adj_of_mem_right (hA ▸ huA) (hA ▸ hvA))
    have hG : p₁.val.val.1 = p₂.val.val.1 := by
      ext u v
      by_cases hu : u ∈ U
      · by_cases hv : v ∈ U
        · exact hAdjU u hu v hv
        · exact hcross u hu v hv
      · by_cases hv : v ∈ U
        · exact ⟨fun h ↦ (hcross v hv u hu).mp h.symm |>.symm,
            fun h ↦ (hcross v hv u hu).mpr h.symm |>.symm⟩
        · exact hAdjW u (by simp [W, hu]) v (by simp [W, hv])
    exact Subtype.ext (Subtype.ext (Prod.ext hG hA))
  rw [← Nat.card_coe_set_eq]
  calc Nat.card S_U
      ≤ Nat.card (BipartitionedInClass X k × BipartitionedInClass X (n - k + 2)) :=
        Nat.card_le_card_of_injective enc henc
    _ = bipCount X k * bipCount X (n - k + 2) := by
        simp [bipCount]

private lemma bipCount_recurrence {X : GraphClass} (hX : IsHereditaryGraphClass X)
    (hprime : ∀ ⦃V : Type⦄ [Finite V] {G : SimpleGraph V} {A B : Set V},
      G.IsBipartiteWith A B → A ∪ B = Set.univ → X G → 5 ≤ Nat.card V →
      (∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
          (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)) ∨
        ∃ v : V, (G.neighborSet v).ncard ≤ 1 ∨
          ((G.bipartiteComplOn A B).neighborSet v).ncard ≤ 1)
    {n : ℕ} (hn : 5 ≤ n) :
    bipCount X n ≤
      (4 * n * (n + 1) + n * n) * bipCount X (n - 1) +
        ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) := by
  classical
  have : Finite (BipartitionedInClass X n) := finite_bipartitionedInClass X n
  let S₁ : Set (BipartitionedInClass X n) :=
    { p | ∃ v : Fin n, (p.val.1.neighborSet v).ncard ≤ 1 ∨
      ((p.val.1.bipartiteComplOn (p.val.2 : Set (Fin n))
        (p.val.2 : Set (Fin n))ᶜ).neighborSet v).ncard ≤ 1 }
  let S₂ : Set (BipartitionedInClass X n) :=
    { p | ∃ u₁ u₂ : Fin n, u₁ ≠ u₂ ∧ (u₁ ∈ p.val.2 ↔ u₂ ∈ p.val.2) ∧
      ∀ w : Fin n, p.val.1.Adj u₁ w ↔ p.val.1.Adj u₂ w }
  let S_U : Finset (Fin n) → Set (BipartitionedInClass X n) := fun U ↦
    { p | p.val.1.IsBipartiteBiModule (p.val.2 : Set (Fin n)) (p.val.2 : Set (Fin n))ᶜ (U : Set
        (Fin n))
        ∧ (U ∩ p.val.2).Nonempty ∧ (U \ p.val.2).Nonempty }
  let S₃ : Set (BipartitionedInClass X n) :=
    ⋃ k ∈ Finset.Ico 3 n, ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, S_U U
  have hcover : (Set.univ : Set (BipartitionedInClass X n)) ⊆ S₁ ∪ S₂ ∪ S₃ := by
    intro p _
    have hcardV : 5 ≤ Nat.card (Fin n) := by simpa using hn
    rcases hprime p.property.1
        (Set.union_compl_self _) p.property.2 hcardV with ⟨U, hUne, hUmod, hUbig⟩ | hlow
    · let Uf : Finset (Fin n) := Finset.univ.filter fun x ↦ x ∈ U
      have hUf_coe : (Uf : Set (Fin n)) = U := by ext x; simp [Uf]
      by_cases hA_emp : (Uf ∩ p.val.2).Nonempty
      · by_cases hB_emp : (Uf \ p.val.2).Nonempty
        · right
          have hk3 : 3 ≤ #Uf := by
            have hdisj : Disjoint (Uf ∩ p.val.2) (Uf \ p.val.2) :=
              Finset.disjoint_left.mpr fun x hx1 hx2 ↦
                (Finset.mem_sdiff.mp hx2).2 (Finset.mem_inter.mp hx1).2
            have hun : (Uf ∩ p.val.2) ∪ (Uf \ p.val.2) = Uf := by
              ext x; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_sdiff]
              tauto
            have hsum : #(Uf ∩ p.val.2) + #(Uf \ p.val.2) = #Uf := by
              rw [← Finset.card_union_of_disjoint hdisj, hun]
            have hA_eq : ((p.val.2 : Set (Fin n)) ∩ U).ncard = #(Uf ∩ p.val.2) := by
              rw [← hUf_coe, ← Finset.coe_inter, Set.ncard_coe_finset, Finset.inter_comm]
            have hB_eq : ((p.val.2 : Set (Fin n))ᶜ ∩ U).ncard = #(Uf \ p.val.2) := by
              have : (p.val.2 : Set (Fin n))ᶜ ∩ (Uf : Set (Fin n)) =
                  ((Uf \ p.val.2 : Finset (Fin n)) : Set (Fin n)) := by
                ext x; simp [and_comm]
              rw [← hUf_coe, this, Set.ncard_coe_finset]
            have hpos1 : 1 ≤ #(Uf ∩ p.val.2) := Finset.Nonempty.card_pos hA_emp
            have hpos2 : 1 ≤ #(Uf \ p.val.2) := Finset.Nonempty.card_pos hB_emp
            omega
          have hkn : #Uf < n := by
            by_contra hge
            have hcard_eq : #Uf = Fintype.card (Fin n) := by
              have hle : #Uf ≤ Fintype.card (Fin n) := Finset.card_le_univ Uf
              rw [Fintype.card_fin] at hle ⊢; omega
            have huniv : Uf = Finset.univ := Finset.eq_univ_of_card Uf hcard_eq
            apply hUne
            rw [← hUf_coe, huniv, Finset.coe_univ]
          refine Set.mem_iUnion₂.mpr ⟨#Uf, Finset.mem_Ico.mpr ⟨hk3, hkn⟩, ?_⟩
          refine Set.mem_iUnion₂.mpr
            ⟨Uf, Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, rfl⟩, ?_⟩
          exact ⟨hUf_coe ▸ hUmod, hA_emp, hB_emp⟩
        · left; right
          have hBzero : ((p.val.2 : Set (Fin n))ᶜ ∩ U).ncard = 0 := by
            have : (p.val.2 : Set (Fin n))ᶜ ∩ U = ∅ := by
              ext x; simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_empty_iff_false,
                iff_false, not_and]
              intro hxA hxU
              exact hB_emp ⟨x, Finset.mem_sdiff.mpr ⟨by simp [Uf, hxU], hxA⟩⟩
            rw [this, Set.ncard_empty]
          have hAbig : 2 ≤ ((p.val.2 : Set (Fin n)) ∩ U).ncard := by omega
          obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
            (Set.one_lt_ncard (Set.toFinite ((p.val.2 : Set (Fin n)) ∩ U))).mp (by omega)
          have hm := (isBipartiteBiModule_def _ _ _ _).mp hUmod
          refine ⟨u₁, u₂, hne, iff_of_true hu₁.1 hu₂.1, fun w ↦ ?_⟩
          by_cases hwA : w ∈ p.val.2
          · exact iff_of_false
              (p.property.1.not_adj_of_mem_left hu₁.1 hwA)
              (p.property.1.not_adj_of_mem_left hu₂.1 hwA)
          · have hwU : w ∉ U := fun hwU' ↦
              hB_emp ⟨w, Finset.mem_sdiff.mpr ⟨by simp [Uf, hwU'], hwA⟩⟩
            rcases hm.1 w ⟨hwA, hwU⟩ with hall | hnone
            · exact iff_of_true (hall u₁ hu₁) (hall u₂ hu₂)
            · exact iff_of_false (hnone u₁ hu₁) (hnone u₂ hu₂)
      · left; right
        have hAzero : ((p.val.2 : Set (Fin n)) ∩ U).ncard = 0 := by
          have : (p.val.2 : Set (Fin n)) ∩ U = ∅ := by
            ext x; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
            intro hxA hxU
            exact hA_emp ⟨x, Finset.mem_inter.mpr ⟨by simp [Uf, hxU], hxA⟩⟩
          rw [this, Set.ncard_empty]
        have hBbig : 2 ≤ ((p.val.2 : Set (Fin n))ᶜ ∩ U).ncard := by omega
        obtain ⟨u₁, hu₁, u₂, hu₂, hne⟩ :=
          (Set.one_lt_ncard (Set.toFinite ((p.val.2 : Set (Fin n))ᶜ ∩ U))).mp (by omega)
        have hm := (isBipartiteBiModule_def _ _ _ _).mp hUmod
        refine ⟨u₁, u₂, hne, iff_of_false hu₁.1 hu₂.1, fun w ↦ ?_⟩
        by_cases hwA : w ∈ p.val.2
        · have hwU : w ∉ U := fun hwU' ↦
            hA_emp ⟨w, Finset.mem_inter.mpr ⟨by simp [Uf, hwU'], hwA⟩⟩
          rcases hm.2 w ⟨hwA, hwU⟩ with hall | hnone
          · exact iff_of_true (hall u₁ hu₁).symm (hall u₂ hu₂).symm
          · exact iff_of_false (fun h ↦ hnone u₁ hu₁ h.symm)
              (fun h ↦ hnone u₂ hu₂ h.symm)
        · exact iff_of_false
            (p.property.1.not_adj_of_mem_right hu₁.1 hwA)
            (p.property.1.not_adj_of_mem_right hu₂.1 hwA)
    · left; left; exact hlow
  have hS3 : S₃.ncard ≤
      ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) := by
    have hbiU : ∀ {α : Type} (s : Finset α) (f : α → Set (BipartitionedInClass X n)),
        (⋃ a ∈ s, f a).ncard ≤ ∑ a ∈ s, (f a).ncard := by
      intro α s f
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a t ha ih =>
        rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
        exact (Set.ncard_union_le _ _).trans (Nat.add_le_add_left ih _)
    refine (hbiU (Finset.Ico 3 n) (fun k : ℕ ↦
      ⋃ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, S_U U)).trans
        (Finset.sum_le_sum fun k _ ↦ ?_)
    refine (hbiU ((Finset.univ : Finset (Fin n)).powersetCard k) S_U).trans ?_
    calc ∑ U ∈ (Finset.univ : Finset (Fin n)).powersetCard k, (S_U U).ncard
        ≤ ∑ _U ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
            (bipCount X k * bipCount X (n - k + 2)) :=
          Finset.sum_le_sum fun U hU ↦
            twoSidedBiModule_fixed_card_le hX U (Finset.mem_powersetCard.mp hU).2
      _ = n.choose k * (bipCount X k * bipCount X (n - k + 2)) := by
          rw [Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
            smul_eq_mul]
  calc bipCount X n
      = (Set.univ : Set (BipartitionedInClass X n)).ncard := by
        rw [Set.ncard_univ, bipCount]
    _ ≤ (S₁ ∪ S₂ ∪ S₃).ncard := Set.ncard_le_ncard hcover (Set.toFinite _)
    _ ≤ (S₁ ∪ S₂).ncard + S₃.ncard := Set.ncard_union_le _ _
    _ ≤ S₁.ncard + S₂.ncard + S₃.ncard := Nat.add_le_add_right (Set.ncard_union_le _ _) _
    _ ≤ 4 * n * (n + 1) * bipCount X (n - 1) + n * n * bipCount X (n - 1) +
          ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) :=
        Nat.add_le_add (Nat.add_le_add (hasLowDegOrCodeg_card_le hX)
          (hasSameSideTwins_card_le hX)) hS3
    _ = (4 * n * (n + 1) + n * n) * bipCount X (n - 1) +
          ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) := by
        rw [← Nat.add_mul]

private lemma choose_term_bound {n k : ℕ} (hk3 : 3 ≤ k) (hkn : k < n) :
    let b := n - k
    (b + 2) * (b + 3) * (n.choose k * (k.factorial) ^ 5 * ((b + 2).factorial) ^ 5) ≤
      1296 * (n.factorial) ^ 5 := by
  intro b
  have hbk : b + k = n := Nat.sub_add_cancel (le_of_lt hkn)
  have hchoose_le : (b + 3).choose 3 ≤ n.choose k := by
    rw [← Nat.choose_symm (le_of_lt hkn)]
    have hle : b + 3 ≤ n := by omega
    calc (b + 3).choose 3
        = (b + 3).choose b := by
          have := Nat.choose_symm (show b ≤ b + 3 by omega)
          simpa [Nat.add_sub_cancel_left] using this
      _ ≤ n.choose b := Nat.choose_le_choose b hle
  have hsix : (b + 3) * (b + 2) * (b + 1) ≤ 6 * n.choose k := by
    have h3 : 6 * (b + 3).choose 3 = (b + 3) * (b + 2) * (b + 1) := by
      have hdesc : (b + 3).descFactorial 3 = (3 : ℕ).factorial * (b + 3).choose 3 :=
        Nat.descFactorial_eq_factorial_mul_choose (b + 3) 3
      have hfact : (3 : ℕ).factorial = 6 := by decide
      have hdesc' : (b + 3).descFactorial 3 = (b + 3) * (b + 2) * (b + 1) := by
        simp [Nat.descFactorial_succ]
        ring
      rw [hfact] at hdesc
      linarith
    have := Nat.mul_le_mul_left 6 hchoose_le
    linarith
  have hpoly : (b + 2) ^ 2 * (b + 1) ≤ (b + 3) ^ 3 := by nlinarith
  have hpow4 : (b + 2) * (b + 3) * ((b + 2) * (b + 1)) ^ 5 ≤ 1296 * (n.choose k) ^ 4 := by
    have h1 : (b + 2) * (b + 3) * ((b + 2) * (b + 1)) ^ 5 ≤
        ((b + 3) * (b + 2) * (b + 1)) ^ 4 := by
      have hl : (b + 2) * (b + 3) * ((b + 2) * (b + 1)) ^ 5 =
          (b + 3) * (b + 2) ^ 4 * (b + 1) ^ 4 * ((b + 2) ^ 2 * (b + 1)) := by ring
      have hr : ((b + 3) * (b + 2) * (b + 1)) ^ 4 =
          (b + 3) * (b + 2) ^ 4 * (b + 1) ^ 4 * (b + 3) ^ 3 := by ring
      rw [hl, hr]
      exact Nat.mul_le_mul_left _ hpoly
    have h2 : ((b + 3) * (b + 2) * (b + 1)) ^ 4 ≤ (6 * n.choose k) ^ 4 :=
      Nat.pow_le_pow_left hsix 4
    have h3 : (6 * n.choose k) ^ 4 = 1296 * (n.choose k) ^ 4 := by ring
    exact h1.trans (h2.trans_eq h3)
  have hnfact : n.choose k * k.factorial * b.factorial = n.factorial := by
    simpa [b] using Nat.choose_mul_factorial_mul_factorial (le_of_lt hkn)
  have hbfact : (b + 2).factorial = (b + 2) * (b + 1) * b.factorial := by
    simp [Nat.factorial_succ, mul_assoc]
  have hLHS :
      (b + 2) * (b + 3) * (n.choose k * (k.factorial) ^ 5 * ((b + 2).factorial) ^ 5) =
      (n.choose k * (k.factorial) ^ 5 * (b.factorial) ^ 5) *
        ((b + 2) * (b + 3) * ((b + 2) * (b + 1)) ^ 5) := by
    rw [hbfact]; ring
  have hRHS : 1296 * (n.factorial) ^ 5 =
      (n.choose k * (k.factorial) ^ 5 * (b.factorial) ^ 5) * (1296 * (n.choose k) ^ 4) := by
    rw [← hnfact]; ring
  rw [hLHS, hRHS]
  exact Nat.mul_le_mul_left _ hpow4

private lemma telescoping_inv_sum_le (m : ℕ) :
    ∑ j ∈ Finset.range m, (1 : ℚ) / (((j + 3 : ℕ) : ℚ) * ((j + 4 : ℕ) : ℚ)) ≤ 1 / 3 := by
  have hterm : ∀ j : ℕ,
      (1 : ℚ) / (((j + 3 : ℕ) : ℚ) * ((j + 4 : ℕ) : ℚ)) =
        (1 : ℚ) / ((j + 3 : ℕ) : ℚ) - (1 : ℚ) / ((j + 4 : ℕ) : ℚ) := fun j ↦ by
    push_cast
    field_simp
    ring
  simp_rw [hterm]
  induction m with
  | zero => norm_num
  | succ r ih =>
    have hsum : ∀ t : ℕ,
        ∑ j ∈ Finset.range t, ((1 : ℚ) / ((j + 3 : ℕ) : ℚ) - (1 : ℚ) / ((j + 4 : ℕ) : ℚ)) =
          1 / 3 - 1 / ((t + 3 : ℕ) : ℚ) := by
      intro t
      induction t with
      | zero => norm_num
      | succ s ihs =>
        rw [Finset.sum_range_succ, ihs]
        ring
    rw [hsum (r + 1)]
    have hpos : (0 : ℚ) ≤ 1 / ((r + 1 + 3 : ℕ) : ℚ) := by positivity
    linarith

private lemma bipCount_le_factorial_pow {X : GraphClass} (hX : IsHereditaryGraphClass X)
    (hprime : ∀ ⦃V : Type⦄ [Finite V] {G : SimpleGraph V} {A B : Set V},
      G.IsBipartiteWith A B → A ∪ B = Set.univ → X G → 5 ≤ Nat.card V →
      (∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
          (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)) ∨
        ∃ v : V, (G.neighborSet v).ncard ≤ 1 ∨
          ((G.bipartiteComplOn A B).neighborSet v).ncard ≤ 1) :
    ∀ n : ℕ, 3 ≤ n → bipCount X n ≤ 500 ^ (n - 3) * (n.factorial) ^ 5 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro hn3
    by_cases hn5 : n < 5
    · interval_cases n
      · exact (bipCount_le_two_pow X 3).trans (by decide)
      · exact (bipCount_le_two_pow X 4).trans (by decide)
    · have hn : 5 ≤ n := by omega
      have hrec := bipCount_recurrence hX hprime hn
      have hterm1 : (4 * n * (n + 1) + n * n) * bipCount X (n - 1) ≤
          500 ^ (n - 4) * (n.factorial) ^ 5 := by
        have hih1 : bipCount X (n - 1) ≤ 500 ^ (n - 4) * ((n - 1).factorial) ^ 5 := by
          have := ih (n - 1) (by omega) (by omega)
          have hsub : n - 1 - 3 = n - 4 := by omega
          rwa [hsub] at this
        have hcoeff : 4 * n * (n + 1) + n * n ≤ n ^ 5 := by
          have h1 : 4 * n * (n + 1) + n * n ≤ 6 * n ^ 2 := by nlinarith
          have h2 : 6 * n ^ 2 ≤ n ^ 5 := by
            have : 6 ≤ n ^ 3 := by nlinarith
            nlinarith
          omega
        have hfact : n.factorial = n * (n - 1).factorial := by
          cases n with
          | zero => omega
          | succ m => simp [Nat.factorial_succ]
        calc (4 * n * (n + 1) + n * n) * bipCount X (n - 1)
            ≤ n ^ 5 * (500 ^ (n - 4) * ((n - 1).factorial) ^ 5) :=
              Nat.mul_le_mul hcoeff hih1
          _ = 500 ^ (n - 4) * (n * (n - 1).factorial) ^ 5 := by ring
          _ = 500 ^ (n - 4) * (n.factorial) ^ 5 := by rw [← hfact]
      have hterm2 :
          ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) ≤
            432 * 500 ^ (n - 4) * (n.factorial) ^ 5 := by
        have hsum_ih :
            ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2)) ≤
              500 ^ (n - 4) * ∑ k ∈ Finset.Ico 3 n,
                n.choose k * (k.factorial) ^ 5 * ((n - k + 2).factorial) ^ 5 := by
          rw [Finset.mul_sum]
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
          have hkn : k < n := (Finset.mem_Ico.mp hk).2
          have h1 := ih k hkn hk3
          have h2 := ih (n - k + 2) (by omega) (by omega)
          have hexp : (k - 3) + (n - k + 2 - 3) = n - 4 := by omega
          calc n.choose k * (bipCount X k * bipCount X (n - k + 2))
              ≤ n.choose k * ((500 ^ (k - 3) * (k.factorial) ^ 5) *
                  (500 ^ (n - k + 2 - 3) * ((n - k + 2).factorial) ^ 5)) :=
                Nat.mul_le_mul_left _ (Nat.mul_le_mul h1 h2)
            _ = 500 ^ ((k - 3) + (n - k + 2 - 3)) *
                  (n.choose k * (k.factorial) ^ 5 * ((n - k + 2).factorial) ^ 5) := by
                rw [Nat.pow_add]; ring
            _ = 500 ^ (n - 4) *
                  (n.choose k * (k.factorial) ^ 5 * ((n - k + 2).factorial) ^ 5) := by
                rw [hexp]
        have hsum_q :
            (∑ k ∈ Finset.Ico 3 n,
              n.choose k * (k.factorial) ^ 5 * ((n - k + 2).factorial) ^ 5) ≤
              432 * (n.factorial) ^ 5 := by
          suffices hq :
              ((∑ k ∈ Finset.Ico 3 n,
                n.choose k * (k.factorial) ^ 5 * ((n - k + 2).factorial) ^ 5 : ℕ) : ℚ) ≤
              ((432 * (n.factorial) ^ 5 : ℕ) : ℚ) by exact_mod_cast hq
          push_cast
          have hle_each : ∀ k ∈ Finset.Ico 3 n,
              ((n.choose k : ℚ) * ((k.factorial : ℚ) ^ 5) * (((n - k + 2).factorial : ℚ) ^ 5)) ≤
                (1296 : ℚ) * ((n.factorial : ℚ) ^ 5) *
                  (1 / ((((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ))) := by
            intro k hk
            have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
            have hkn : k < n := (Finset.mem_Ico.mp hk).2
            have hnat := choose_term_bound hk3 hkn
            have hq : ((((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ)) *
                ((n.choose k : ℚ) * ((k.factorial : ℚ) ^ 5) * (((n - k + 2).factorial : ℚ) ^ 5)) ≤
                (1296 : ℚ) * ((n.factorial : ℚ) ^ 5) := by
              exact_mod_cast hnat
            have hpos : (0 : ℚ) < (((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ) := by
              positivity
            rw [mul_one_div, le_div_iff₀ hpos]
            linarith
          have hsum1 :
              ∑ k ∈ Finset.Ico 3 n,
                ((n.choose k : ℚ) * ((k.factorial : ℚ) ^ 5) * (((n - k + 2).factorial : ℚ) ^ 5)) ≤
              (1296 : ℚ) * ((n.factorial : ℚ) ^ 5) *
                ∑ k ∈ Finset.Ico 3 n,
                  (1 : ℚ) / ((((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ)) := by
            rw [Finset.mul_sum]
            exact Finset.sum_le_sum hle_each
          have hreindex :
              ∑ k ∈ Finset.Ico 3 n,
                (1 : ℚ) / ((((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ)) =
              ∑ j ∈ Finset.range (n - 3),
                (1 : ℚ) / (((j + 3 : ℕ) : ℚ) * ((j + 4 : ℕ) : ℚ)) := by
            refine Finset.sum_bij (fun k _ ↦ n - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk
              have hk3 : 3 ≤ k := (Finset.mem_Ico.mp hk).1
              have hkn : k < n := (Finset.mem_Ico.mp hk).2
              exact Finset.mem_range.mpr (by omega)
            · intro k₁ hk₁ k₂ hk₂ hEq
              have h1 : k₁ < n := (Finset.mem_Ico.mp hk₁).2
              have h2 : k₂ < n := (Finset.mem_Ico.mp hk₂).2
              omega
            · intro j hj
              have hjn : j < n - 3 := Finset.mem_range.mp hj
              refine ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro k hk
              have hkn : k < n := (Finset.mem_Ico.mp hk).2
              have h1 : n - k + 2 = (n - 1 - k) + 3 := by omega
              have h2 : n - k + 3 = (n - 1 - k) + 4 := by omega
              rw [h1, h2]
          have htel :
              ∑ k ∈ Finset.Ico 3 n,
                (1 : ℚ) / ((((n - k) + 2 : ℕ) : ℚ) * (((n - k) + 3 : ℕ) : ℚ)) ≤ 1 / 3 := by
            rw [hreindex]
            exact telescoping_inv_sum_le (n - 3)
          have hnn : (0 : ℚ) ≤ (1296 : ℚ) * ((n.factorial : ℚ) ^ 5) := by positivity
          calc ∑ k ∈ Finset.Ico 3 n,
                ((n.choose k : ℚ) * ((k.factorial : ℚ) ^ 5) * (((n - k + 2).factorial : ℚ) ^ 5))
              ≤ (1296 : ℚ) * ((n.factorial : ℚ) ^ 5) * (1 / 3) :=
                hsum1.trans (mul_le_mul_of_nonneg_left htel hnn)
            _ = (432 : ℚ) * ((n.factorial : ℚ) ^ 5) := by ring
        calc ∑ k ∈ Finset.Ico 3 n, n.choose k * (bipCount X k * bipCount X (n - k + 2))
            ≤ 500 ^ (n - 4) * (432 * (n.factorial) ^ 5) :=
              hsum_ih.trans (Nat.mul_le_mul_left _ hsum_q)
          _ = 432 * 500 ^ (n - 4) * (n.factorial) ^ 5 := by ring
      have hpow : 500 ^ (n - 3) = 500 * 500 ^ (n - 4) := by
        have hsub : n - 3 = (n - 4) + 1 := by omega
        rw [hsub, Nat.pow_succ, Nat.mul_comm]
      calc bipCount X n
          ≤ 500 ^ (n - 4) * (n.factorial) ^ 5 + 432 * 500 ^ (n - 4) * (n.factorial) ^ 5 :=
            hrec.trans (Nat.add_le_add hterm1 hterm2)
        _ = 433 * 500 ^ (n - 4) * (n.factorial) ^ 5 := by ring
        _ ≤ 500 * 500 ^ (n - 4) * (n.factorial) ^ 5 := by nlinarith
        _ = 500 ^ (n - 3) * (n.factorial) ^ 5 := by rw [← hpow]

/-- **Bi-module speed criterion for hereditary bipartite graph classes.**
Let `X` be a hereditary class of bipartite graphs. If every finite graph `(G, A, B)` in `X` on at
least `5` vertices (`A ∪ B = Set.univ`) either admits a proper nontrivial bipartite bi-module or
contains a vertex of degree at most `1` or bipartite co-degree at most `1`, then `X` has at most
factorial speed of growth. -/
theorem hasAtMostFactorialSpeed_of_prime_deg_or_codeg_le_one {X : GraphClass}
    (hX : IsHereditaryGraphClass X)
    (hbip : ∀ ⦃V : Type⦄ (G : SimpleGraph V), X G → G.IsBipartite)
    (hprime : ∀ ⦃V : Type⦄ [Finite V] {G : SimpleGraph V} {A B : Set V},
      G.IsBipartiteWith A B → A ∪ B = Set.univ → X G → 5 ≤ Nat.card V →
      (∃ U : Set V, U ≠ Set.univ ∧ G.IsBipartiteBiModule A B U ∧
          (2 ≤ (A ∩ U).ncard ∨ 2 ≤ (B ∩ U).ncard)) ∨
        ∃ v : V, (G.neighborSet v).ncard ≤ 1 ∨
          ((G.bipartiteComplOn A B).neighborSet v).ncard ≤ 1) :
    HasAtMostFactorialSpeed X := by
  rw [hasAtMostFactorialSpeed_iff_exists_two_nat_pow_bound]
  refine ⟨500, 5, by omega, fun n hn ↦ ?_⟩
  by_cases hn3 : n < 3
  · interval_cases n
    · exact (classSpeed_one_le_one X).trans (by decide)
    · exact (classSpeed_le_bipCount hbip 2).trans
        ((bipCount_le_two_pow X 2).trans (by decide))
  · have h3 : 3 ≤ n := by omega
    calc classSpeed X n
        ≤ bipCount X n := classSpeed_le_bipCount hbip n
      _ ≤ 500 ^ (n - 3) * (n.factorial) ^ 5 := bipCount_le_factorial_pow hX hprime n h3
      _ ≤ 500 ^ (5 * n) * (n ^ n) ^ 5 := by
          refine Nat.mul_le_mul (Nat.pow_le_pow_right (by omega) (by omega))
            (Nat.pow_le_pow_left (Nat.factorial_le_pow n) 5)
      _ = (500 * n) ^ (5 * n) := by
          rw [Nat.mul_pow, ← Nat.pow_mul, Nat.mul_comm n 5]

end PaperLib.SimpleGraph
