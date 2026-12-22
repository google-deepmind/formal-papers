module

public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.HittingSet
public import PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.SeparatorCore

/-!
# Explicit Alon–Seymour–Thomas Balanced Separators in $K_h$-Minor-Free Graphs

This module combines the connected hitting-set / low-expansion dichotomy
(`PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.HittingSet`) with the
Alon–Seymour–Thomas separator modification framework
(`PaperLib.Combinatorics.SimpleGraph.BalancedSeparator.SeparatorCore`) to establish linear-in-$h$
$O(h\sqrt{n})$ balanced vertex separators in $K_h$-minor-free graphs.

## Main declarations

- `SimpleGraph.exists_modification_of_isSeparatorTriple_unconditional`: unconditional form of
  Claim 4.2 removing the auxiliary hitting-set hypothesis
  via `SimpleGraph.exists_low_expansion_or_connected_hitting_set_natCard`.
- `SimpleGraph.exists_isBalancedSeparator_of_not_isMinor_completeGraph`: **Theorem 1.2**
, proving that for every `h ≥ 3` and every finite $K_h$-minor-free graph `G`,
  there exists a balanced separator `S: Set V` with
  `|S| ≤ min (Nat.card V) (21 * h * √(Nat.card V))`.
- `SimpleGraph.exists_isBalancedSeparator_of_not_hasCliqueMinor`: equivalent `[Fintype V]` form of
  Theorem 1.2 phrased with `SimpleGraph.HasCliqueMinor` and `Fintype.card V`.
- `SimpleGraph.exists_finset_isBalancedSeparator_of_not_hasCliqueMinor`: `Finset V` form of
  Theorem 1.2 for finite graphs.
- `SimpleGraph.alonSeymourThomas_conjecture`: unconditional resolution of the Alon–Seymour–Thomas
  conjecture (Conjecture 1.1, ) with explicit constant `C = 21`.
- Concrete non-vacuity and sharpness witnesses on nontrivial graphs:
  `SimpleGraph.not_hasCliqueMinor_pathGraph_three`,
  `SimpleGraph.exists_isBalancedSeparator_pathGraph_three`, and
  `SimpleGraph.card_ge_third_of_isBalancedSeparator_top` (showing $K_n$ requires a balanced
  separator of size at least `n / 3`, so the $K_h$-minor-free hypothesis cannot be dropped for
  linear-in-$n$ vs. $\sqrt{n}$ separation).
-/

@[expose] public section

namespace SimpleGraph

open PaperLib.SimpleGraph

/-! ### 1. Unconditional Availability of a Modification -/

section MainTheorems

variable {V : Type*}

/-- **Unconditional modification availability**: given a separator triple `(U, X, K)` in a finite
$K_h$-minor-free graph `G` with `h ≥ 3`, `ℓ ≥ 1`, and `|V| = h^2 * ℓ^2`, at least one of the three
separator-triple modifications (small connected hitting set, branch-set absorption, or
low-expansion subset) is available. -/
theorem exists_modification_of_isSeparatorTriple_unconditional [Finite V] {G : SimpleGraph V}
    {h : ℕ} {ℓ : ℝ} {U X : Set V} {K : Set (Set V)}
    (hh : 3 ≤ h) (hℓ : 1 ≤ ℓ) (hn : (Nat.card V : ℝ) = (h : ℝ) ^ 2 * ℓ ^ 2)
    (hfree : ¬ IsMinor (completeGraph (Fin h)) G)
    (htrip : IsSeparatorTriple G (13 * (h : ℝ) * ℓ) ℓ U X K) :
    (∃ T : Set V, T.Nonempty ∧ T ⊆ U ∧ (G.induce T).Connected ∧
        (T.ncard : ℝ) ≤ 13 * (h : ℝ) * ℓ ∧
        ∀ C ∈ K, (T ∩ relExternalNeighborSet G U C).Nonempty) ∨
      (∃ C ∈ K, ∃ Z : Set V, Z.Nonempty ∧ Z ⊆ U ∧ (Z.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        (G.induce (C ∪ Z)).Connected ∧
        ((relExternalNeighborSet G U (C ∪ Z)).ncard : ℝ) ≤
          13 * (h : ℝ) * ℓ + ((C.ncard : ℝ) + (Z.ncard : ℝ)) / ℓ) ∨
      (∃ W : Set V, W.Nonempty ∧ W ⊆ U ∧ (W.ncard : ℝ) ≤ (U.ncard : ℝ) / 2 ∧
        ((relExternalNeighborSet G U W).ncard : ℝ) ≤ (W.ncard : ℝ) / ℓ) := by
  have hUconn : (G.induce U).Connected :=
    ((isSeparatorTriple_iff G (13 * (h : ℝ) * ℓ) ℓ U X K).mp htrip).1
  exact exists_modification_of_isSeparatorTriple hh hℓ (by positivity) (by linarith) hn hfree htrip
    (hitting_set_on_induce_to_ambient (G := G) (h := h) (ℓ := ℓ) (U := U) fun A hA ↦
      (G.induce U).exists_low_expansion_or_connected_hitting_set_natCard hUconn hh hℓ A hA)

/-! ### 2. Explicit Balanced Separator Theorem -/

/-- **Explicit balanced separator bound for $K_h$-minor-free graphs**: for every integer `h ≥ 3`
and every finite $K_h$-minor-free graph `G` on `V`, there exists a balanced separator `S ⊆ V` such
that `|S| ≤ min (Nat.card V) (21 * h * √(Nat.card V))`. -/
theorem exists_isBalancedSeparator_of_not_isMinor_completeGraph [Finite V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ IsMinor (completeGraph (Fin h)) G) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Nat.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Nat.card V : ℝ)) := by
  obtain ⟨S, hSbal, hSbd⟩ := exists_isBalancedSeparator_of_hitting (c := 11) (by norm_num) hh hfree
    fun hsmall U hUconn ↦ by
      have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (by omega : 0 < h)
      have hℓ : 1 ≤ Real.sqrt (Nat.card V : ℝ) / (h : ℝ) := by
        rw [one_le_div hhpos, ← Real.sqrt_sq (Nat.cast_nonneg h)]
        exact Real.sqrt_le_sqrt (by exact_mod_cast hsmall.le)
      exact hitting_set_on_induce_to_ambient (G := G) (h := h)
        (ℓ := Real.sqrt (Nat.card V : ℝ) / (h : ℝ)) (U := U) fun A hA ↦
          (G.induce U).exists_low_expansion_or_connected_hitting_set_natCard hUconn hh hℓ A hA
  refine ⟨S, hSbal, hSbd.trans (min_le_min_left _ ?_)⟩
  have hnn : 0 ≤ (h : ℝ) * Real.sqrt (Nat.card V : ℝ) := by positivity
  nlinarith

/-- **`[Fintype V]` / `HasCliqueMinor` balanced separator bound**: every $K_h$-minor-free graph
(`h ≥ 3`) on a finite vertex type `V` admits a balanced separator `S ⊆ V` with
`|S| ≤ min (Fintype.card V) (21 * h * √(Fintype.card V))`. -/
theorem exists_isBalancedSeparator_of_not_hasCliqueMinor [Fintype V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ G.HasCliqueMinor h) :
    ∃ S : Set V, IsBalancedSeparator G S ∧
      (S.ncard : ℝ) ≤ min (Fintype.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)) := by
  have hfree' : ¬ IsMinor (completeGraph (Fin h)) G := by
    rwa [hasCliqueMinor_iff] at hfree
  simpa only [Nat.card_eq_fintype_card] using
    exists_isBalancedSeparator_of_not_isMinor_completeGraph hh hfree'

/-- **`Finset V` balanced separator bound**: every $K_h$-minor-free graph (`h ≥ 3`) on a finite
vertex type `V` admits a balanced separator `S : Finset V` with
`|S| ≤ min (Fintype.card V) (21 * h * √(Fintype.card V))`. -/
theorem exists_finset_isBalancedSeparator_of_not_hasCliqueMinor [Fintype V] {G : SimpleGraph V}
    {h : ℕ} (hh : 3 ≤ h) (hfree : ¬ G.HasCliqueMinor h) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ min (Fintype.card V : ℝ) (21 * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ)) := by
  classical
  obtain ⟨S, hSbal, hScard⟩ := exists_isBalancedSeparator_of_not_hasCliqueMinor hh hfree
  refine ⟨S.toFinset, ?_, ?_⟩
  · simpa only [Set.coe_toFinset] using hSbal
  · simpa only [Set.ncard_eq_toFinset_card'] using hScard

/-! ### 3. Resolution of the Alon–Seymour–Thomas Conjecture -/

/-- **Alon–Seymour–Thomas balanced separator conjecture**: there exists an absolute constant
`C > 0` (explicitly `C = 21`) such that for every integer `h ≥ 3` and every finite
$K_h$-minor-free graph `G`, `G` has a balanced separator `S` of size at most
`C * h * √(Fintype.card V)`. -/
theorem alonSeymourThomas_conjecture.{u} :
    ∃ C : ℝ, 0 < C ∧ ∀ (h : ℕ), 3 ≤ h →
      ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
        ¬ G.HasCliqueMinor h →
        ∃ S : Set V, IsBalancedSeparator G S ∧
          (S.ncard : ℝ) ≤ C * (h : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  refine ⟨21, by norm_num, fun h hh V _ G hfree ↦ ?_⟩
  obtain ⟨S, hSbal, hScard⟩ := exists_isBalancedSeparator_of_not_hasCliqueMinor hh hfree
  exact ⟨S, hSbal, hScard.trans (min_le_right _ _)⟩

/-- **Linear balanced separator theorem for all `t : ℕ`** (Kawarabayashi–Reed / linear
Alon–Seymour–Thomas bound): for every `t : ℕ` and every finite graph `G` on `V` containing no
`K_t`-minor, there is a balanced separator `S : Finset V` with
`#S ≤ 21 * t * √(Fintype.card V)`. -/
theorem exists_finset_isBalancedSeparator_all_t [Fintype V] (G : SimpleGraph V) (t : ℕ)
    (hfree : ¬ IsMinor (completeGraph (Fin t)) G) :
    ∃ S : Finset V, IsBalancedSeparator G (S : Set V) ∧
      (S.card : ℝ) ≤ 21 * (t : ℝ) * Real.sqrt (Fintype.card V : ℝ) := by
  classical
  by_cases ht3 : 3 ≤ t
  · have hfree' : ¬ G.HasCliqueMinor t := by
      rwa [hasCliqueMinor_iff]
    obtain ⟨S, hSbal, hScard⟩ := exists_finset_isBalancedSeparator_of_not_hasCliqueMinor ht3 hfree'
    exact ⟨S, hSbal, hScard.trans (min_le_right _ _)⟩
  · interval_cases t
    · exfalso
      apply hfree
      exact ⟨fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i,
        fun {i} ↦ Fin.elim0 i, fun {i} ↦ Fin.elim0 i⟩
    · by_cases hV : Nonempty V
      · obtain ⟨v₀⟩ := hV
        exfalso
        apply hfree
        refine ⟨fun _ ↦ {v₀}, fun _ ↦ ⟨v₀, rfl⟩, fun _ ↦ ?_,
          fun {i j} hij ↦ absurd (Subsingleton.elim i j) hij,
          fun {i j} hadj ↦ absurd (Subsingleton.elim i j) hadj.ne⟩
        have : Nonempty ({v₀} : Set V) := ⟨⟨v₀, rfl⟩⟩
        exact ⟨fun x y ↦ by
          have hx : x = ⟨v₀, rfl⟩ := Subtype.ext x.property
          have hy : y = ⟨v₀, rfl⟩ := Subtype.ext y.property
          subst hx hy; exact .refl _⟩
      · refine ⟨∅, ?_, by simp⟩
        rw [isBalancedSeparator_iff_fintypeCard]
        intro C
        obtain ⟨x, -⟩ := C.nonempty_supp
        exact False.elim (hV ⟨x.val⟩)
    · by_cases hn2 : 2 ≤ Fintype.card V
      · refine ⟨∅, ?_, by simp⟩
        rw [isBalancedSeparator_iff_fintypeCard]
        intro C
        obtain ⟨x, hx⟩ := C.nonempty_supp
        have hsub : Subtype.val '' C.supp ⊆ ({x.val} : Set V) := by
          rintro y ⟨z, hz, rfl⟩
          rw [Set.mem_singleton_iff]
          have hreach : (G.induce (((∅ : Finset V) : Set V)ᶜ)).Reachable z x :=
            ConnectedComponent.exact
              (((C.mem_supp_iff z).mp hz).trans ((C.mem_supp_iff x).mp hx).symm)
          obtain ⟨p⟩ := hreach
          cases p with
          | nil => rfl
          | cons hadj _ =>
            rename_i b _
            exfalso
            apply hfree
            have hab : G.Adj z.val b.val := hadj
            refine ⟨fun i : Fin 2 ↦ if i = 0 then {z.val} else {b.val}, ?_, ?_, ?_, ?_⟩
            · intro i; fin_cases i <;> simp
            · intro i
              fin_cases i
              · change (G.induce ({z.val} : Set V)).Connected
                have : Nonempty ({z.val} : Set V) := ⟨⟨z.val, rfl⟩⟩
                exact ⟨fun a c ↦ by
                  have heq : a = c := Subtype.ext (a.property.trans c.property.symm)
                  subst heq; exact .refl _⟩
              · change (G.induce ({b.val} : Set V)).Connected
                have : Nonempty ({b.val} : Set V) := ⟨⟨b.val, rfl⟩⟩
                exact ⟨fun a c ↦ by
                  have heq : a = c := Subtype.ext (a.property.trans c.property.symm)
                  subst heq; exact .refl _⟩
            · intro i j hij
              fin_cases i <;> fin_cases j <;> simp_all [hab.ne, hab.ne.symm]
            · intro i j hadj'
              fin_cases i <;> fin_cases j
              · exact absurd rfl hadj'.ne
              · exact ⟨z.val, by simp, b.val, by simp, hab⟩
              · exact ⟨b.val, by simp, z.val, by simp, hab.symm⟩
              · exact absurd rfl hadj'.ne
        have hncard : (Subtype.val '' C.supp).ncard ≤ 1 :=
          (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)
        have h1 : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 1 := by exact_mod_cast hncard
        have hn2' : (2 : ℝ) ≤ (Fintype.card V : ℝ) := by exact_mod_cast hn2
        linarith
      · have hle1 : Fintype.card V ≤ 1 := by omega
        rcases Nat.eq_zero_or_pos (Fintype.card V) with h0 | h1
        · refine ⟨∅, ?_, by simp⟩
          rw [isBalancedSeparator_iff_fintypeCard]
          intro C
          obtain ⟨x, -⟩ := C.nonempty_supp
          have : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x.val⟩
          omega
        · have heq1 : Fintype.card V = 1 := by omega
          refine ⟨Finset.univ, ?_, ?_⟩
          · simpa using isBalancedSeparator_univ G
          · rw [Finset.card_univ, heq1]
            norm_num

end MainTheorems

/-! ### 4. Concrete Non-Vacuity and Sharpness Witnesses -/

section Witnesses

/-- The 3-vertex path graph on `Fin 3` (`0 - 1 - 2`) has no $K_3$ minor (its unique 3-partition
into nonempty sets consists of singletons, and vertices `0` and `2` are non-adjacent). -/
theorem not_hasCliqueMinor_pathGraph_three :
    ¬ (pathGraph 3).HasCliqueMinor 3 := by
  rw [hasCliqueMinor_iff, isMinor_iff]
  rintro ⟨B, hB⟩
  have hne : ∀ i : Fin 3, (B i).Nonempty := fun i ↦ hB.nonempty i
  have hdisj : Pairwise fun i j : Fin 3 ↦ Disjoint (B i) (B j) := fun _ _ hne' ↦ hB.disjoint hne'
  have hcard_ge : ∀ i : Fin 3, 1 ≤ (B i).ncard := fun i ↦
    (Set.ncard_pos (Set.toFinite _)).mpr (hne i)
  have hsum : (B 0).ncard + (B 1).ncard + (B 2).ncard ≤ 3 := by
    have hdisj01 : Disjoint (B 0) (B 1) := hdisj (by decide)
    have hdisj012 : Disjoint (B 0 ∪ B 1) (B 2) :=
      Set.disjoint_union_left.mpr ⟨hdisj (by decide), hdisj (by decide)⟩
    have h1 : (B 0 ∪ B 1 ∪ B 2).ncard = (B 0).ncard + (B 1).ncard + (B 2).ncard := by
      rw [Set.ncard_union_eq hdisj012 (Set.toFinite _) (Set.toFinite _),
        Set.ncard_union_eq hdisj01 (Set.toFinite _) (Set.toFinite _)]
    have h2 : (B 0 ∪ B 1 ∪ B 2).ncard ≤ (Set.univ : Set (Fin 3)).ncard :=
      Set.ncard_le_ncard (Set.subset_univ _) (Set.toFinite _)
    rw [Set.ncard_univ, Nat.card_fin] at h2
    omega
  have hcard_eq : ∀ i : Fin 3, (B i).ncard = 1 := fun i ↦ by
    have h0 := hcard_ge 0
    have h1 := hcard_ge 1
    have h2 := hcard_ge 2
    fin_cases i
    · change (B 0).ncard = 1; omega
    · change (B 1).ncard = 1; omega
    · change (B 2).ncard = 1; omega
  have huniq : ∀ i : Fin 3, ∃ v : Fin 3, B i = {v} := fun i ↦
    Set.ncard_eq_one.mp (hcard_eq i)
  obtain ⟨v0, hv0⟩ := huniq 0
  obtain ⟨v1, hv1⟩ := huniq 1
  obtain ⟨v2, hv2⟩ := huniq 2
  have hadj01 : (pathGraph 3).Adj v0 v1 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (show (completeGraph (Fin 3)).Adj 0 1 by decide)
    rw [hv0, Set.mem_singleton_iff] at hx
    rw [hv1, Set.mem_singleton_iff] at hy
    rwa [← hx, ← hy]
  have hadj02 : (pathGraph 3).Adj v0 v2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (show (completeGraph (Fin 3)).Adj 0 2 by decide)
    rw [hv0, Set.mem_singleton_iff] at hx
    rw [hv2, Set.mem_singleton_iff] at hy
    rwa [← hx, ← hy]
  have hadj12 : (pathGraph 3).Adj v1 v2 := by
    obtain ⟨x, hx, y, hy, hxy⟩ := hB.exists_adj (show (completeGraph (Fin 3)).Adj 1 2 by decide)
    rw [hv1, Set.mem_singleton_iff] at hx
    rw [hv2, Set.mem_singleton_iff] at hy
    rwa [← hx, ← hy]
  fin_cases v0 <;> fin_cases v1 <;> fin_cases v2 <;>
    simp [pathGraph_adj] at hadj01 hadj02 hadj12

/-- Non-vacuity witness for the explicit balanced separator bound on the $K_3$-minor-free graph
`pathGraph 3`. -/
theorem exists_isBalancedSeparator_pathGraph_three :
    ∃ S : Set (Fin 3), IsBalancedSeparator (pathGraph 3) S ∧
      (S.ncard : ℝ) ≤ min (3 : ℝ) (21 * (3 : ℝ) * Real.sqrt 3) := by
  simpa using exists_isBalancedSeparator_of_not_hasCliqueMinor (G := pathGraph 3) (h := 3)
    (le_refl 3) not_hasCliqueMinor_pathGraph_three

/-- Sharpness witness for the $K_h$-minor-free hypothesis: every balanced separator `S` of the
complete graph `K_n` on `Fin n` satisfies `n / 3 ≤ |S|` (linear in `n`, so an $O(\sqrt{n})$ bound
requires forbidding a clique minor). -/
theorem card_ge_third_of_isBalancedSeparator_top (n : ℕ) {S : Set (Fin n)}
    (hbal : IsBalancedSeparator (⊤ : SimpleGraph (Fin n)) S) :
    (n : ℝ) / 3 ≤ (S.ncard : ℝ) := by
  by_cases hcompl : Sᶜ.Nonempty
  · obtain ⟨x, hx⟩ := hcompl
    let C : ((⊤ : SimpleGraph (Fin n)).induce Sᶜ).ConnectedComponent :=
      ((⊤ : SimpleGraph (Fin n)).induce Sᶜ).connectedComponentMk ⟨x, hx⟩
    have hle : ((Subtype.val '' C.supp).ncard : ℝ) ≤ 2 * (n : ℝ) / 3 := by
      simpa only [isBalancedSeparator_iff, Nat.card_fin] using hbal C
    have hEq : Subtype.val '' C.supp = Sᶜ := by
      ext y
      constructor
      · rintro ⟨z, -, rfl⟩
        exact z.property
      · intro hy
        refine ⟨⟨y, hy⟩, ?_, rfl⟩
        rw [C.mem_supp_iff, ConnectedComponent.eq]
        by_cases hxy : y = x
        · subst hxy; exact Reachable.refl _
        · exact Adj.reachable (show ((⊤ : SimpleGraph (Fin n)).induce Sᶜ).Adj ⟨y, hy⟩ ⟨x, hx⟩ by
            exact hxy)
    rw [hEq] at hle
    have hadd : S.ncard + Sᶜ.ncard = n := by
      rw [← Set.ncard_union_eq disjoint_compl_right (Set.toFinite S) (Set.toFinite Sᶜ),
        Set.union_compl_self, Set.ncard_univ, Nat.card_fin]
    have haddR : (S.ncard : ℝ) + (Sᶜ.ncard : ℝ) = (n : ℝ) := by exact_mod_cast hadd
    linarith
  · rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at hcompl
    rw [hcompl, Set.ncard_univ, Nat.card_fin]
    linarith [Nat.cast_nonneg (α := ℝ) n]

end Witnesses

end SimpleGraph
