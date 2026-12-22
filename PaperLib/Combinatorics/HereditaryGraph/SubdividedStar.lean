module

public import PaperLib.Combinatorics.HereditaryGraph.ChiBounded
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.AdjSpectrum
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Basic
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.Counting
public import TauCeti.Combinatorics.SimpleGraph.PathGraph.LapSpectrum

import PaperLib.Combinatorics.GirthRamseyTheory.CycleGirth
import PaperLib.Combinatorics.GirthRamseyTheory.ErdosGirth
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.SubdividedStarBall
import PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.SubdividedStarLeveling
import TauCeti.Combinatorics.SimpleGraph.Acyclic

/-!
# Subdivided Stars, Path $\chi$-Boundedness, and Scott's Subdivided-Star Theorem

This module develops subdivided stars $S(\ell_1, \dots, \ell_d)$, Gyárfás's $\chi$-boundedness
theorem for path graphs $P_k$, Erdős's non-$\chi$-boundedness theorem for non-acyclic graphs and
cycles $C_n$ ($n \ge 3$), and the theorem of Scott (1997) and Chudnovsky–Scott–Seymour (2019) that
every subdivided star defines a $\chi$-bounded hereditary graph class:

1. **Subdivided stars**:
   - `SimpleGraph.subdividedStar`: subdivided star $S(\ell_1, \dots, \ell_d)$ on
     `Option (Σ i : Fin d, Fin (legs i))` with center `none` and `d` path legs, together with
     `SimpleGraph.uniformSubdividedStar` ($S_{d, \ell}$) and decidable adjacency.
   - `SimpleGraph.connected_subdividedStar`, `SimpleGraph.isAcyclic_subdividedStar`,
     `SimpleGraph.isTree_subdividedStar`, `SimpleGraph.subdividedStar_isIndContained_of_le`,
     `SimpleGraph.uniformSubdividedStar_isIndContained_of_le`,
     `SimpleGraph.subdividedStarOnesIsoOptionStarGraph`,
     `SimpleGraph.subdividedStarOneIsoPathGraph`: tree structure, monotonicity under leg count and
     leg lengths, and canonical isomorphisms to `optionStarGraph d` and `pathGraph (l + 1)`.
2. **Gyárfás's path $\chi$-boundedness theorem**:
   - `SimpleGraph.pathGraphChiBound`, `SimpleGraph.pathGraphChiBound_mono`,
     `SimpleGraph.colorable_of_pathGraph_free_of_cliqueFree`,
     `SimpleGraph.isChiBoundedForWith_pathGraph`, `SimpleGraph.isChiBoundedFor_pathGraph`:
     $\chi$-boundedness of `pathGraph k` for every `k : ℕ` via connected root-path induction.
3. **Erdős's non-$\chi$-boundedness obstruction**:
   - `SimpleGraph.not_isChiBoundedFor_of_not_isAcyclic`,
     `SimpleGraph.not_isChiBoundedFor_cycleGraph`: every non-acyclic graph (and in particular every
     `cycleGraph n` with `3 ≤ n`) fails to be $\chi$-bounded.
4. **Subdivided-star $\chi$-boundedness**:
   - `SimpleGraph.isChiBoundedFor_subdividedStar`, proved via the radius-$r$ ball chromatic bound
     (`PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.SubdividedStarBall`) and the
     nested-leveling Ramsey theorem
     (`PaperLib.Combinatorics.SimpleGraph.HereditaryGraph.SubdividedStarLeveling`), together with
     `SimpleGraph.isChiBoundedFor_uniformSubdividedStar`,
     `SimpleGraph.isChiBoundedFor_of_isIndContained_subdividedStar`,
     `SimpleGraph.isChiBoundedFor_of_isIndContained_uniformSubdividedStar`, and
     `SimpleGraph.exists_colorable_of_subdividedStar_free_of_cliqueFree`.
5. **Examples and specializations**:
   - `SimpleGraph.isTree_uniformSubdividedStar_three_two`,
     `SimpleGraph.isChiBoundedForWith_pathGraph_three_id`,
     `SimpleGraph.not_isChiBoundedFor_cycleGraph_three`,
     `SimpleGraph.not_isContained_cycleGraph_three_uniformSubdividedStar`.

## Main definitions

- `SimpleGraph.subdividedStar`, `SimpleGraph.uniformSubdividedStar`,
  `SimpleGraph.instDecidableRelAdjSubdividedStar`,
  `SimpleGraph.subdividedStarOnesIsoOptionStarGraph`, `SimpleGraph.subdividedStarOneIsoPathGraph`
- `SimpleGraph.pathGraphChiBound`

## Main results

- `SimpleGraph.connected_subdividedStar`, `SimpleGraph.isAcyclic_subdividedStar`,
  `SimpleGraph.isTree_subdividedStar`, `SimpleGraph.subdividedStar_isIndContained_of_le`,
  `SimpleGraph.uniformSubdividedStar_isIndContained_of_le`,
  `SimpleGraph.subdividedStar_isIndContained_uniform`
- `SimpleGraph.pathGraphChiBound_mono`,
  `SimpleGraph.colorable_of_pathGraph_free_of_cliqueFree`,
  `SimpleGraph.isChiBoundedForWith_pathGraph`, `SimpleGraph.isChiBoundedFor_pathGraph`
- `SimpleGraph.not_isChiBoundedFor_of_not_isAcyclic`, `SimpleGraph.not_isChiBoundedFor_cycleGraph`
- `SimpleGraph.isChiBoundedFor_subdividedStar`,
  `SimpleGraph.isChiBoundedFor_uniformSubdividedStar`,
  `SimpleGraph.isChiBoundedFor_of_isIndContained_subdividedStar`,
  `SimpleGraph.isChiBoundedFor_of_isIndContained_uniformSubdividedStar`,
  `SimpleGraph.exists_colorable_of_subdividedStar_free_of_cliqueFree`

## References

- A. Gyárfás, *Problems from the world surrounding perfect graphs*, Applicationes Mathematicae
  **19** (1987), 413–441.
- A. D. Scott, *Induced trees in graphs of large chromatic number*, J. Graph Theory **24** (1997),
  297–311.
- M. Chudnovsky, A. Scott, and P. Seymour, *Induced subgraphs of graphs with large chromatic
  number. XII. Distant stars*, J. Graph Theory **92** (2019), 237–254.
- A. Scott and P. Seymour, *A survey of $\chi$-boundedness*, J. Graph Theory **95** (2020),
  473–504.
* Shuya Chiba, Michitaka Furuya, *Ramsey-type problems on induced covers and induced partitions
  toward the Gy\'{a}rf\'{a}s-Sumner conjecture*, arXiv:2205.14466 (2022) (source licensed under
  CC BY 4.0).
-/

public section

namespace SimpleGraph

/-! ### 1. Subdivided Stars and Basic Structural Properties -/

section SubdividedStars

/-- The subdivided star $S(\ell_1, \dots, \ell_d)$ with center `none` and `d` disjoint path legs,
where leg `i : Fin d` has `legs i` vertices `some ⟨i, 0⟩, ..., some ⟨i, legs i - 1⟩` attached at
`some ⟨i, 0⟩` to `none`. -/
@[expose] def subdividedStar (d : ℕ) (legs : Fin d → ℕ) :
    SimpleGraph (Option (Σ i : Fin d, Fin (legs i))) where
  Adj u v :=
    match u, v with
    | none, some ⟨_, j⟩ => j.val = 0
    | some ⟨_, j⟩, none => j.val = 0
    | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
      i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
    | none, none => False
  symm := ⟨by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h
    · exact h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨by
    rintro (_ | ⟨i, j⟩) h
    · exact h
    · omega⟩

/-- The uniform subdivided star $S_{d, \ell} = S(\ell, \dots, \ell)$ with `d` legs of length
`l`. -/
abbrev uniformSubdividedStar (d l : ℕ) : SimpleGraph (Option (Σ _ : Fin d, Fin l)) :=
  subdividedStar d (fun _ ↦ l)

/-- Definitional expansion of `SimpleGraph.uniformSubdividedStar`. -/
lemma uniformSubdividedStar_def (d l : ℕ) :
    uniformSubdividedStar d l = subdividedStar d (fun _ ↦ l) := rfl

/-- Decidability of adjacency in `subdividedStar d legs`. -/
instance instDecidableRelAdjSubdividedStar (d : ℕ) (legs : Fin d → ℕ) :
    DecidableRel (subdividedStar d legs).Adj := fun u v ↦ by
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩ <;>
    dsimp [subdividedStar] <;> infer_instance

/-- Definitional characterization of adjacency in `SimpleGraph.subdividedStar`. -/
lemma subdividedStar_adj (d : ℕ) (legs : Fin d → ℕ)
    (u v : Option (Σ i : Fin d, Fin (legs i))) :
    (subdividedStar d legs).Adj u v ↔
      match u, v with
      | none, some ⟨_, j⟩ => j.val = 0
      | some ⟨_, j⟩, none => j.val = 0
      | some ⟨i₁, j₁⟩, some ⟨i₂, j₂⟩ =>
        i₁ = i₂ ∧ (j₁.val + 1 = j₂.val ∨ j₂.val + 1 = j₁.val)
      | none, none => False := Iff.rfl

lemma not_subdividedStar_adj_none_none (d : ℕ) (legs : Fin d → ℕ) :
    ¬ (subdividedStar d legs).Adj none none := id

@[simp] lemma subdividedStar_adj_none_some (d : ℕ) (legs : Fin d → ℕ)
    (p : Σ i : Fin d, Fin (legs i)) :
    (subdividedStar d legs).Adj none (some p) ↔ p.2.val = 0 := Iff.rfl

@[simp] lemma subdividedStar_adj_some_none (d : ℕ) (legs : Fin d → ℕ)
    (p : Σ i : Fin d, Fin (legs i)) :
    (subdividedStar d legs).Adj (some p) none ↔ p.2.val = 0 := Iff.rfl

@[simp] lemma subdividedStar_adj_some_some (d : ℕ) (legs : Fin d → ℕ)
    (p₁ p₂ : Σ i : Fin d, Fin (legs i)) :
    (subdividedStar d legs).Adj (some p₁) (some p₂) ↔
      p₁.1 = p₂.1 ∧ (p₁.2.val + 1 = p₂.2.val ∨ p₂.2.val + 1 = p₁.2.val) := Iff.rfl

private lemma reachable_none_subdividedStar (d : ℕ) (legs : Fin d → ℕ)
    (i : Fin d) : ∀ (k : ℕ) (hk : k < legs i),
      (subdividedStar d legs).Reachable none (some ⟨i, ⟨k, hk⟩⟩)
  | 0, hk => Adj.reachable ((subdividedStar_adj_none_some d legs ⟨i, ⟨0, hk⟩⟩).mpr rfl)
  | k + 1, hk =>
    have ih := reachable_none_subdividedStar d legs i k (by omega)
    have hadj : (subdividedStar d legs).Adj
        (some ⟨i, ⟨k, by omega⟩⟩) (some ⟨i, ⟨k + 1, hk⟩⟩) :=
      (subdividedStar_adj_some_some d legs _ _).mpr ⟨rfl, Or.inl rfl⟩
    ih.trans hadj.reachable

/-- Every subdivided star `subdividedStar d legs` is connected. -/
theorem connected_subdividedStar (d : ℕ) (legs : Fin d → ℕ) :
    (subdividedStar d legs).Connected where
  preconnected u v := by
    have hreach : ∀ x, (subdividedStar d legs).Reachable none x := by
      rintro (_ | ⟨i, ⟨k, hk⟩⟩)
      · exact Reachable.refl _
      · exact reachable_none_subdividedStar d legs i k hk
    exact (hreach u).symm.trans (hreach v)
  nonempty := ⟨none⟩

private def subdivDepth {d : ℕ} {legs : Fin d → ℕ} :
    Option (Σ i : Fin d, Fin (legs i)) → ℕ
  | none => 0
  | some ⟨_, j⟩ => j.val + 1

private lemma eq_parent_of_adj_subdivDepth_le {d : ℕ} {legs : Fin d → ℕ}
    {v u : Option (Σ i : Fin d, Fin (legs i))}
    (hvu : (subdividedStar d legs).Adj v u) (hle : subdivDepth u ≤ subdivDepth v) :
    match v with
    | none => False
    | some ⟨i, j⟩ =>
      (j.val = 0 ∧ u = none) ∨
        ∃ (k : ℕ) (hk : k < legs i), j.val = k + 1 ∧ u = some ⟨i, ⟨k, hk⟩⟩ := by
  rcases v with _ | ⟨i, ⟨jv, hjv⟩⟩
  · rcases u with _ | ⟨iu, ju⟩
    · exact (not_subdividedStar_adj_none_none d legs hvu).elim
    · change ju.val + 1 ≤ 0 at hle
      omega
  · cases jv with
    | zero =>
      rcases u with _ | ⟨iu, ⟨ju, hju⟩⟩
      · exact Or.inl ⟨rfl, rfl⟩
      · rw [subdividedStar_adj_some_some] at hvu
        change ju + 1 ≤ 0 + 1 at hle
        dsimp only at hvu
        omega
    | succ k =>
      rcases u with _ | ⟨iu, ⟨ju, hju⟩⟩
      · rw [subdividedStar_adj_some_none] at hvu
        dsimp only at hvu
        omega
      · rw [subdividedStar_adj_some_some] at hvu
        change ju + 1 ≤ (k + 1) + 1 at hle
        dsimp only at hvu
        rcases hvu with ⟨rfl, hstep⟩
        have hjuk : ju = k := by omega
        subst hjuk
        exact Or.inr ⟨ju, hju, rfl, rfl⟩

/-- Every subdivided star `subdividedStar d legs` is acyclic. -/
theorem isAcyclic_subdividedStar (d : ℕ) (legs : Fin d → ℕ) :
    (subdividedStar d legs).IsAcyclic := by
  refine isAcyclic_of_forall_adj_le_eq (subdivDepth (d := d) (legs := legs)) ?_
  intro v u w hvu hvw hleu hlew
  have hu := eq_parent_of_adj_subdivDepth_le hvu hleu
  have hw := eq_parent_of_adj_subdivDepth_le hvw hlew
  rcases v with _ | ⟨i, j⟩
  · exact hu.elim
  · rcases hu with ⟨hj0, rfl⟩ | ⟨k₁, hk₁, hj₁, rfl⟩ <;>
      rcases hw with ⟨hj0', rfl⟩ | ⟨k₂, hk₂, hj₂, rfl⟩
    · rfl
    · omega
    · omega
    · have hk : k₁ = k₂ := by omega
      subst hk
      rfl

/-- Every subdivided star `subdividedStar d legs` is a tree. -/
theorem isTree_subdividedStar (d : ℕ) (legs : Fin d → ℕ) : (subdividedStar d legs).IsTree :=
  ⟨connected_subdividedStar d legs, isAcyclic_subdividedStar d legs⟩

/-- Subdivided stars are monotone in both leg count and leg lengths under induced subgraph
containment. -/
theorem subdividedStar_isIndContained_of_le {d₁ d₂ : ℕ} {legs₁ : Fin d₁ → ℕ}
    {legs₂ : Fin d₂ → ℕ} (hd : d₁ ≤ d₂)
    (hlegs : ∀ i : Fin d₁, legs₁ i ≤ legs₂ (Fin.castLE hd i)) :
    subdividedStar d₁ legs₁ ⊴ subdividedStar d₂ legs₂ := by
  let f : Option (Σ i : Fin d₁, Fin (legs₁ i)) → Option (Σ i : Fin d₂, Fin (legs₂ i))
    | none => none
    | some ⟨i, j⟩ => some ⟨Fin.castLE hd i, Fin.castLE (hlegs i) j⟩
  have hf_inj : Function.Injective f := by
    rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h
    · rfl
    · simp [f] at h
    · simp [f] at h
    · simp only [f, Option.some.injEq] at h
      have hi : i₁ = i₂ := Fin.castLE_injective hd (congrArg Sigma.fst h)
      subst hi
      have hj : j₁ = j₂ := Fin.castLE_injective (hlegs i₁) <| Fin.ext <| by
        simpa using congrArg (fun p : Σ i : Fin d₂, Fin (legs₂ i) ↦ p.2.val) h
      rw [hj]
  refine ⟨⟨⟨f, hf_inj⟩, fun {u v} ↦ ?_⟩⟩
  change (subdividedStar d₂ legs₂).Adj (f u) (f v) ↔ (subdividedStar d₁ legs₁).Adj u v
  rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩ <;> simp [f, Fin.ext_iff]

/-- Uniform subdivided stars `uniformSubdividedStar d l` are monotone in both `d` and `l` under
induced subgraph containment. -/
theorem uniformSubdividedStar_isIndContained_of_le {d₁ d₂ l₁ l₂ : ℕ} (hd : d₁ ≤ d₂)
    (hl : l₁ ≤ l₂) : uniformSubdividedStar d₁ l₁ ⊴ uniformSubdividedStar d₂ l₂ :=
  subdividedStar_isIndContained_of_le hd (fun _ ↦ hl)

/-- Every subdivided star embeds as an induced subgraph into a uniform subdivided star with the
same leg count and uniform length at least every leg length. -/
theorem subdividedStar_isIndContained_uniform {d : ℕ} {legs : Fin d → ℕ} {l : ℕ}
    (hl : ∀ i : Fin d, legs i ≤ l) : subdividedStar d legs ⊴ uniformSubdividedStar d l :=
  subdividedStar_isIndContained_of_le le_rfl hl

/-- Canonical graph isomorphism between the all-ones subdivided star `uniformSubdividedStar d 1`
and the star graph `optionStarGraph d` ($K_{1, d}$). -/
@[expose] def subdividedStarOnesIsoOptionStarGraph (d : ℕ) :
    uniformSubdividedStar d 1 ≃g optionStarGraph d where
  toFun
    | none => none
    | some ⟨i, _⟩ => some i
  invFun
    | none => none
    | some i => some ⟨i, 0⟩
  left_inv
    | none => rfl
    | some ⟨i, j⟩ => congrArg some (Sigma.ext rfl (heq_of_eq (Fin.eq_zero j).symm))
  right_inv
    | none => rfl
    | some _ => rfl
  map_rel_iff' {u v} := by
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · simp
    · simp [Fin.eq_zero j₂]
    · simp [Fin.eq_zero j₁]
    · simp [Fin.eq_zero j₁, Fin.eq_zero j₂]

@[simp] lemma subdividedStarOnesIsoOptionStarGraph_none (d : ℕ) :
    subdividedStarOnesIsoOptionStarGraph d none = none := rfl

@[simp] lemma subdividedStarOnesIsoOptionStarGraph_some (d : ℕ) (p : Σ _ : Fin d, Fin 1) :
    subdividedStarOnesIsoOptionStarGraph d (some p) = some p.1 := rfl

@[simp] lemma subdividedStarOnesIsoOptionStarGraph_symm_none (d : ℕ) :
    (subdividedStarOnesIsoOptionStarGraph d).symm none = none := rfl

@[simp] lemma subdividedStarOnesIsoOptionStarGraph_symm_some (d : ℕ) (i : Fin d) :
    (subdividedStarOnesIsoOptionStarGraph d).symm (some i) = some ⟨i, 0⟩ := rfl

/-- Canonical graph isomorphism between the single-leg subdivided star `uniformSubdividedStar 1 l`
and the path graph `pathGraph (l + 1)`. -/
@[expose] def subdividedStarOneIsoPathGraph (l : ℕ) :
    uniformSubdividedStar 1 l ≃g pathGraph (l + 1) where
  toFun
    | none => 0
    | some ⟨_, j⟩ => ⟨j.val + 1, by omega⟩
  invFun x :=
    match x with
    | ⟨0, _⟩ => none
    | ⟨k + 1, hk⟩ => some ⟨0, ⟨k, by omega⟩⟩
  left_inv
    | none => rfl
    | some ⟨i, j⟩ => by
      have hi : i = 0 := Subsingleton.elim i 0
      subst hi
      rfl
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨_ + 1, _⟩ => rfl
  map_rel_iff' {u v} := by
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · simp
    · change (pathGraph (l + 1)).Adj 0 ⟨j₂.val + 1, by omega⟩ ↔
          (subdividedStar 1 (fun _ ↦ l)).Adj none (some ⟨i₂, j₂⟩)
      simp [pathGraph_adj]
    · change (pathGraph (l + 1)).Adj ⟨j₁.val + 1, by omega⟩ 0 ↔
          (subdividedStar 1 (fun _ ↦ l)).Adj (some ⟨i₁, j₁⟩) none
      simp [pathGraph_adj]
    · have h1 : i₁ = 0 := Subsingleton.elim i₁ 0
      have h2 : i₂ = 0 := Subsingleton.elim i₂ 0
      subst h1 h2
      simp [pathGraph_adj]

@[simp] lemma subdividedStarOneIsoPathGraph_none (l : ℕ) :
    subdividedStarOneIsoPathGraph l none = 0 := rfl

@[simp] lemma subdividedStarOneIsoPathGraph_some (l : ℕ) (p : Σ _ : Fin 1, Fin l) :
    subdividedStarOneIsoPathGraph l (some p) = ⟨p.2.val + 1, by omega⟩ := rfl

@[simp] lemma subdividedStarOneIsoPathGraph_symm_zero (l : ℕ) :
    (subdividedStarOneIsoPathGraph l).symm 0 = none := rfl

@[simp] lemma subdividedStarOneIsoPathGraph_symm_succ (l k : ℕ) (hk : k + 1 < l + 1) :
    (subdividedStarOneIsoPathGraph l).symm ⟨k + 1, hk⟩ = some ⟨0, ⟨k, by omega⟩⟩ := rfl

end SubdividedStars

/-! ### 2. $\chi$-Boundedness of Paths (Gyárfás's Theorem) -/

section PathChiBounded

/-- Explicit recursive $\chi$-binding function for the path graph $P_k$:
`0` for `k ≤ 1` or `ω = 0`, and `1 + (k - 2) * pathGraphChiBound k ω` at `ω + 1` for
`k ≥ 2`. -/
@[expose] def pathGraphChiBound : ℕ → ℕ → ℕ
  | 0, _ => 0
  | 1, _ => 0
  | _ + 2, 0 => 0
  | k + 2, ω + 1 => 1 + k * pathGraphChiBound (k + 2) ω

@[simp] lemma pathGraphChiBound_zero_left (ω : ℕ) : pathGraphChiBound 0 ω = 0 := by
  cases ω <;> rfl

@[simp] lemma pathGraphChiBound_one_left (ω : ℕ) : pathGraphChiBound 1 ω = 0 := by
  cases ω <;> rfl

@[simp] lemma pathGraphChiBound_add_two_zero (k : ℕ) :
    pathGraphChiBound (k + 2) 0 = 0 := rfl

lemma pathGraphChiBound_add_two_succ (k ω : ℕ) :
    pathGraphChiBound (k + 2) (ω + 1) = 1 + k * pathGraphChiBound (k + 2) ω := rfl

/-- The $\chi$-binding function `pathGraphChiBound k` is monotone in the clique bound. -/
lemma pathGraphChiBound_mono (k : ℕ) : Monotone (pathGraphChiBound k) := by
  rcases k with _ | _ | k
  · intro a b _; simp
  · intro a b _; simp
  · refine monotone_nat_of_le_succ fun ω ↦ ?_
    induction ω with
    | zero =>
      rw [pathGraphChiBound_add_two_zero]
      exact Nat.zero_le _
    | succ ω ih =>
      rw [pathGraphChiBound_add_two_succ, pathGraphChiBound_add_two_succ]
      exact Nat.add_le_add_left (Nat.mul_le_mul_left k ih) 1

private def extendPathGraphEmbedding {V : Type*} {G : SimpleGraph V} {m : ℕ} (hm : 1 ≤ m)
    (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) :
    pathGraph (m + 1) ↪g G :=
  let f : Fin (m + 1) → V := fun j ↦
    if hj : j.val < m then p ⟨j.val, hj⟩ else w
  have hf_inj : Function.Injective f := by
    intro a b hab
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact Fin.ext (Fin.val_eq_of_eq (by simpa [Fin.ext_iff] using p.injective hab))
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hw_not ⟨a.val, ha⟩ hab).elim
    · simp only [f, ha, hb, ↓reduceDIte] at hab
      exact (hw_not ⟨b.val, hb⟩ hab.symm).elim
    · exact Fin.ext (by omega)
  have hf_rel : ∀ {a b : Fin (m + 1)}, G.Adj (f a) (f b) ↔ (pathGraph (m + 1)).Adj a b := by
    intro a b
    by_cases ha : a.val < m <;> by_cases hb : b.val < m
    · simp only [f, ha, hb, ↓reduceDIte, p.map_adj_iff, pathGraph_adj]
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hlt : a.val + 1 < m := by omega
        exact hw_nonadj ⟨a.val, ha⟩ hlt hadj
      · rintro (h | h)
        · have ha_eq : (⟨a.val, ha⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [ha_eq]
          exact hw_adj
        · omega
    · simp only [f, ha, hb, ↓reduceDIte, pathGraph_adj]
      constructor
      · intro hadj
        by_contra hne
        have hlt : b.val + 1 < m := by omega
        exact hw_nonadj ⟨b.val, hb⟩ hlt hadj.symm
      · rintro (h | h)
        · omega
        · have hb_eq : (⟨b.val, hb⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hb_eq]
          exact hw_adj.symm
    · have ham : a.val = m := by omega
      have hbm : b.val = m := by omega
      have hfa : f a = w := by simp only [f, ha, ↓reduceDIte]
      have hfb : f b = w := by simp only [f, hb, ↓reduceDIte]
      rw [hfa, hfb, pathGraph_adj, ham, hbm]
      exact ⟨fun hadj ↦ (G.loopless.irrefl w hadj).elim, fun h ↦ by omega⟩
  ⟨⟨f, hf_inj⟩, hf_rel⟩

private lemma extendPathGraphEmbedding_apply_lt {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) {j : Fin (m + 1)} (hj : j.val < m) :
    extendPathGraphEmbedding hm p hw_not hw_nonadj hw_adj j = p ⟨j.val, hj⟩ := by
  change (if hj' : j.val < m then p ⟨j.val, hj'⟩ else w) = p ⟨j.val, hj⟩
  simp only [hj, ↓reduceDIte]

private lemma extendPathGraphEmbedding_apply_last {V : Type*} {G : SimpleGraph V} {m : ℕ}
    (hm : 1 ≤ m) (p : pathGraph m ↪g G) {w : V} (hw_not : ∀ j : Fin m, p j ≠ w)
    (hw_nonadj : ∀ j : Fin m, j.val + 1 < m → ¬ G.Adj (p j) w)
    (hw_adj : G.Adj (p ⟨m - 1, by omega⟩) w) :
    extendPathGraphEmbedding hm p hw_not hw_nonadj hw_adj ⟨m, Nat.lt_succ_self m⟩ = w := by
  change (if hj' : (⟨m, Nat.lt_succ_self m⟩ : Fin (m + 1)).val < m then p ⟨_, hj'⟩ else w) = w
  simp only [Nat.lt_irrefl, ↓reduceDIte]

private noncomputable def connectedComponentIsoInduceSupp {V : Type*} {G : SimpleGraph V}
    {B : Set V} (D : (G.induce B).ConnectedComponent) :
    D.toSimpleGraph ≃g G.induce (Subtype.val '' D.supp) where
  toFun x := ⟨x.val.val, ⟨x.val, x.property, rfl⟩⟩
  invFun y := ⟨y.property.choose, y.property.choose_spec.1⟩
  left_inv x := by
    ext1
    exact Subtype.ext (Classical.choose_spec
        (⟨x.val, x.property, rfl⟩ : x.val.val ∈ Subtype.val '' D.supp)).2
  right_inv y := by
    ext1
    exact (Classical.choose_spec y.property).2
  map_rel_iff' {x₁ x₂} := Iff.rfl

private lemma colorable_induce_of_root_path {V : Type*} {G : SimpleGraph V}
    {k c : ℕ} (hP : G.IsInducedSubgraphFree (pathGraph k))
    (hc_nbr : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c) :
    ∀ (r m : ℕ) (hm : 1 ≤ m), m + r + 1 = k → ∀ (C : Set V),
      (G.induce C).Connected → ∀ (p : pathGraph m ↪g G),
      (∀ j : Fin m, p j ∉ C) →
      (∀ j : Fin m, j.val + 1 < m → ∀ x ∈ C, ¬ G.Adj (p j) x) →
      (∃ w ∈ C, G.Adj (p ⟨m - 1, by omega⟩) w) →
      (G.induce C).Colorable (r * c) := by
  intro r
  induction r with
  | zero =>
    intro m hm hrm C _ p hp_out hp_nonadj ⟨w, hwC, hwu⟩
    exfalso
    have hp' := extendPathGraphEmbedding hm p (fun j hj ↦ hp_out j (hj ▸ hwC))
      (fun j hj ↦ hp_nonadj j hj w hwC) hwu
    have hpk : pathGraph k ↪g G := hrm ▸ hp'
    exact hP ⟨hpk⟩
  | succ r ih =>
    intro m hm hrm C hC p hp_out hp_nonadj ⟨w₀, hw₀C, hw₀u⟩
    let u := p ⟨m - 1, by omega⟩
    let A' : Set V := C ∩ G.neighborSet u
    let B' : Set V := C \ A'
    have hcolA : (G.induce A').Colorable c :=
      (hc_nbr u).of_hom (G.induceHomOfLE Set.inter_subset_right).toHom
    have hcolB : (G.induce B').Colorable (r * c) := by
      rw [colorable_iff_forall_connectedComponent]
      intro D
      let D_set : Set V := Subtype.val '' D.supp
      let isoD : D.toSimpleGraph ≃g G.induce D_set := connectedComponentIsoInduceSupp D
      have hD_conn : (G.induce D_set).Connected :=
        isoD.connected_iff.mp D.connected_toSimpleGraph
      have hDB : D_set ⊆ B' := by
        rintro _ ⟨⟨y, hyB⟩, -, rfl⟩
        exact hyB
      have hDC : D_set ⊆ C := fun y hy ↦ (hDB hy).1
      obtain ⟨⟨z₀, hz₀B⟩, hz₀D⟩ := D.nonempty_supp
      have hz₀_set : z₀ ∈ D_set := ⟨⟨z₀, hz₀B⟩, hz₀D, rfl⟩
      obtain ⟨q⟩ := hC.preconnected ⟨z₀, hz₀B.1⟩ ⟨w₀, hw₀C⟩
      let S : Set C := {y : C | y.val ∈ D_set}
      have hw₀_notS : (⟨w₀, hw₀C⟩ : C) ∉ S := fun hwS ↦ (hDB hwS).2 ⟨hw₀C, hw₀u⟩
      obtain ⟨d, -, hd_fst, hd_snd⟩ := q.exists_boundary_dart S hz₀_set hw₀_notS
      have hd_snd_notB : d.snd.val ∉ B' := by
        intro hB
        obtain ⟨⟨x, hxB⟩, hxD, hx_eq⟩ := hd_fst
        have hadjB : (G.induce B').Adj ⟨x, hxB⟩ ⟨d.snd.val, hB⟩ := by
          change G.Adj x d.snd.val
          change x = d.fst.val at hx_eq
          rw [hx_eq]
          exact d.adj
        have hcomp : (G.induce B').connectedComponentMk ⟨d.snd.val, hB⟩ = D :=
          (ConnectedComponent.sound hadjB.reachable).symm.trans hxD
        exact hd_snd ⟨⟨d.snd.val, hB⟩, hcomp, rfl⟩
      have hd_snd_A : d.snd.val ∈ A' := by
        refine ⟨d.snd.property, ?_⟩
        by_contra hnadj
        exact hd_snd_notB ⟨d.snd.property, fun hA ↦ hnadj hA.2⟩
      let v_new := d.snd.val
      let hp' := extendPathGraphEmbedding hm p
        (fun j hj ↦ hp_out j (hj ▸ d.snd.property))
        (fun j hj ↦ hp_nonadj j hj v_new d.snd.property)
        hd_snd_A.2
      have hp'_out : ∀ j : Fin (m + 1), hp' j ∉ D_set := by
        intro j hmem
        by_cases hj : j.val < m
        · rw [show hp' j = p ⟨j.val, hj⟩ from
            extendPathGraphEmbedding_apply_lt hm p _ _ _ hj] at hmem
          exact hp_out ⟨j.val, hj⟩ (hDC hmem)
        · have hj_lt : j.val < m + 1 := j.isLt
          have hj_eq : j.val = m := Nat.le_antisymm (Nat.lt_succ_iff.mp hj_lt) (Nat.not_lt.mp hj)
          have hj_last : j = ⟨m, Nat.lt_succ_self m⟩ := Fin.ext hj_eq
          rw [hj_last, show hp' ⟨m, Nat.lt_succ_self m⟩ = v_new from
            extendPathGraphEmbedding_apply_last hm p _ _ _] at hmem
          exact (hDB hmem).2 hd_snd_A
      have hp'_nonadj : ∀ j : Fin (m + 1), j.val + 1 < m + 1 →
          ∀ x ∈ D_set, ¬ G.Adj (hp' j) x := by
        intro j hj x hx
        by_cases hj' : j.val + 1 < m
        · have hj_lt : j.val < m := by omega
          rw [show hp' j = p ⟨j.val, hj_lt⟩ from
            extendPathGraphEmbedding_apply_lt hm p _ _ _ hj_lt]
          exact hp_nonadj ⟨j.val, hj_lt⟩ hj' x (hDC hx)
        · have hj_lt : j.val < m := by omega
          rw [show hp' j = p ⟨j.val, hj_lt⟩ from
            extendPathGraphEmbedding_apply_lt hm p _ _ _ hj_lt]
          have hjeq : (⟨j.val, hj_lt⟩ : Fin m) = ⟨m - 1, by omega⟩ := Fin.ext (by simp; omega)
          rw [hjeq]
          intro hadj
          exact (hDB hx).2 ⟨hDC hx, hadj⟩
      have hw_ex : ∃ w ∈ D_set, G.Adj (hp' ⟨m, by omega⟩) w := by
        refine ⟨d.fst.val, hd_fst, ?_⟩
        rw [show (⟨m, by omega⟩ : Fin (m + 1)) = ⟨m, Nat.lt_succ_self m⟩ from rfl,
          show hp' ⟨m, Nat.lt_succ_self m⟩ = v_new from
            extendPathGraphEmbedding_apply_last hm p _ _ _]
        exact d.adj.symm
      have hcolD := ih (m + 1) (by omega) (by omega) D_set hD_conn hp' hp'_out hp'_nonadj hw_ex
      exact hcolD.of_hom isoD.toHom
    have hcolC : (G.induce C).Colorable (c + r * c) :=
      (colorable_induce_of_subset_union (s := C) (t₁ := A') (t₂ := B')
        (fun x hxC ↦ by by_cases hxA : x ∈ A' <;> [exact Or.inl hxA; exact Or.inr ⟨hxC, hxA⟩])
        hcolA hcolB)
    simpa [Nat.succ_mul, Nat.add_comm] using hcolC

private lemma colorable_connected_of_pathGraph_add_three_free.{u} {V : Type u} [Finite V]
    {G : SimpleGraph V} {k ω : ℕ} (hconn : G.Connected)
    (hP : G.IsInducedSubgraphFree (pathGraph (k + 3)))
    (hC : G.CliqueFree (ω + 2))
    (ih : ∀ {W : Type u} [Finite W] {H : SimpleGraph W},
      H.IsInducedSubgraphFree (pathGraph (k + 3)) → H.CliqueFree (ω + 1) →
      H.Colorable (pathGraphChiBound (k + 3) ω)) :
    G.Colorable (pathGraphChiBound (k + 3) (ω + 1)) := by
  rw [pathGraphChiBound_add_two_succ]
  set c := pathGraphChiBound (k + 3) ω
  obtain ⟨v₀⟩ := hconn.nonempty
  let A₀ : Set V := G.neighborSet v₀
  let B₀ : Set V := (insert v₀ A₀)ᶜ
  have hc_nbr : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c := fun u ↦
    ih (hP.induce (G.neighborSet u)) (hC.induce_neighborSet u)
  have hcol0 : (G.induce ({v₀} : Set V)).Colorable 1 :=
    colorable_induce_of_natCard_le (by simp)
  have hcolA : (G.induce A₀).Colorable c := hc_nbr v₀
  have hcol0A : (G.induce (insert v₀ A₀)).Colorable (1 + c) :=
    colorable_induce_of_subset_union (by simp) hcol0 hcolA
  have hcolB : (G.induce B₀).Colorable (k * c) := by
    rw [colorable_iff_forall_connectedComponent]
    intro D
    let D_set : Set V := Subtype.val '' D.supp
    let isoD : D.toSimpleGraph ≃g G.induce D_set := connectedComponentIsoInduceSupp D
    have hD_conn : (G.induce D_set).Connected :=
      isoD.connected_iff.mp D.connected_toSimpleGraph
    have hDB : D_set ⊆ B₀ := by
      rintro _ ⟨⟨y, hyB⟩, -, rfl⟩
      exact hyB
    obtain ⟨⟨z₀, hz₀B⟩, hz₀D⟩ := D.nonempty_supp
    have hz₀_set : z₀ ∈ D_set := ⟨⟨z₀, hz₀B⟩, hz₀D, rfl⟩
    obtain ⟨q⟩ := hconn.preconnected z₀ v₀
    have hv₀_not : v₀ ∉ D_set := fun hv ↦ (hDB hv) (Set.mem_insert v₀ A₀)
    obtain ⟨d, -, hd_fst, hd_snd⟩ := q.exists_boundary_dart D_set hz₀_set hv₀_not
    have hd_snd_notB : d.snd ∉ B₀ := by
      intro hB
      obtain ⟨⟨x, hxB⟩, hxD, hx_eq⟩ := hd_fst
      have hadjB : (G.induce B₀).Adj ⟨x, hxB⟩ ⟨d.snd, hB⟩ := by
        change G.Adj x d.snd
        change x = d.fst at hx_eq
        rw [hx_eq]
        exact d.adj
      have hcomp : (G.induce B₀).connectedComponentMk ⟨d.snd, hB⟩ = D :=
        (ConnectedComponent.sound hadjB.reachable).symm.trans hxD
      exact hd_snd ⟨⟨d.snd, hB⟩, hcomp, rfl⟩
    have hd_snd_ne : d.snd ≠ v₀ := fun h ↦ by
      have hadj : G.Adj d.fst v₀ := h ▸ d.adj
      exact (hDB hd_fst) (Set.mem_insert_of_mem v₀ hadj.symm)
    have hd_snd_A : d.snd ∈ A₀ := by
      have hmem : d.snd ∈ insert v₀ A₀ := by
        by_contra hnot
        exact hd_snd_notB hnot
      exact (Set.mem_insert_iff.mp hmem).resolve_left hd_snd_ne
    let f2 : Fin 2 → V := ![v₀, d.snd]
    let p : pathGraph 2 ↪g G :=
      { toFun := f2
        inj' := by
          intro a b hab
          fin_cases a <;> fin_cases b
          · rfl
          · exact False.elim (hd_snd_ne hab.symm)
          · exact False.elim (hd_snd_ne hab)
          · rfl
        map_rel_iff' := by
          intro a b
          have hadj01 : G.Adj v₀ d.snd := hd_snd_A
          fin_cases a <;> fin_cases b
          · simp [f2]
          · exact iff_of_true (by change G.Adj (f2 0) (f2 1); simpa [f2] using hadj01)
              (by simp [pathGraph_adj])
          · exact iff_of_true (by change G.Adj (f2 1) (f2 0); simpa [f2] using hadj01.symm)
              (by simp [pathGraph_adj])
          · simp [f2] }
    have hp_out : ∀ j : Fin 2, p j ∉ D_set := by
      intro j hj
      fin_cases j
      · exact hv₀_not hj
      · exact (hDB hj) (Set.mem_insert_of_mem v₀ hd_snd_A)
    have hp_nonadj : ∀ j : Fin 2, j.val + 1 < 2 → ∀ x ∈ D_set, ¬ G.Adj (p j) x := by
      intro j hj x hx hax
      have hj0 : j = 0 := Fin.ext (by omega)
      subst hj0
      exact (hDB hx) (Set.mem_insert_of_mem v₀ hax)
    have hw_ex : ∃ w ∈ D_set, G.Adj (p ⟨1, by omega⟩) w :=
      ⟨d.fst, hd_fst, d.adj.symm⟩
    have hcolD := colorable_induce_of_root_path hP hc_nbr k 2 (by omega) (by omega)
      D_set hD_conn p hp_out hp_nonadj hw_ex
    exact hcolD.of_hom isoD.toHom
  have hcol : G.Colorable ((1 + c) + k * c) :=
    colorable_of_union_induce (fun v ↦ by
      by_cases hv : v ∈ insert v₀ A₀ <;> [exact Or.inl hv; exact Or.inr hv]) hcol0A hcolB
  simpa [Nat.succ_mul, Nat.add_assoc, Nat.add_comm] using hcol

/-- **Gyárfás's path $\chi$-boundedness theorem (colorability form)**: every finite
induced-`P_k`-free and `K_{ω + 1}`-free graph is `pathGraphChiBound k ω`-colorable. -/
theorem colorable_of_pathGraph_free_of_cliqueFree {V : Type*} [Finite V] {G : SimpleGraph V}
    {k ω : ℕ} (hP : G.IsInducedSubgraphFree (pathGraph k)) (hC : G.CliqueFree (ω + 1)) :
    G.Colorable (pathGraphChiBound k ω) := by
  induction ω generalizing V G with
  | zero =>
    have : IsEmpty V := cliqueFree_one.mp hC
    exact Colorable.of_isEmpty _
  | succ ω ih =>
    rcases k with _ | _ | _ | k
    · exfalso
      exact hP ⟨⟨⟨Fin.elim0, fun a ↦ a.elim0⟩, fun {a} ↦ a.elim0⟩⟩
    · have : IsEmpty V := ⟨fun v ↦ hP ⟨⟨⟨fun _ ↦ v, fun a b _ ↦ Fin.ext (by omega)⟩,
        fun {a b} ↦ by
          have ha : a = 0 := Fin.ext (by omega)
          have hb : b = 0 := Fin.ext (by omega)
          subst ha hb
          simp [pathGraph]⟩⟩⟩
      exact Colorable.of_isEmpty _
    · have hbot : G = ⊥ := eq_bot_iff_forall_not_adj.mpr fun u v hadj ↦ by
        let φ : Fin 2 → V := ![u, v]
        have hφ_inj : Function.Injective φ := fun a b h ↦ by
          fin_cases a <;> fin_cases b
          · rfl
          · exact (hadj.ne h).elim
          · exact (hadj.ne h.symm).elim
          · rfl
        have hφ_rel : ∀ {a b : Fin 2}, G.Adj (φ a) (φ b) ↔ (pathGraph 2).Adj a b := fun {a b} ↦ by
          fin_cases a <;> fin_cases b <;> simp [φ, hadj, hadj.symm, pathGraph_adj]
        exact hP ⟨⟨⟨φ, hφ_inj⟩, hφ_rel⟩⟩
      subst hbot
      rw [pathGraphChiBound_add_two_succ, Nat.zero_mul, Nat.add_zero]
      exact ⟨Coloring.mk (fun _ ↦ 0) fun hadj ↦ by simp at hadj⟩
    · rw [colorable_iff_forall_connectedComponent]
      intro C
      let H : SimpleGraph C := C.toSimpleGraph
      have hH_conn : H.Connected := C.connected_toSimpleGraph
      have hH_P : H.IsInducedSubgraphFree (pathGraph (k + 3)) :=
        fun ⟨e⟩ ↦ hP ⟨(Embedding.induce C.supp).comp e⟩
      have hH_C : H.CliqueFree (ω + 2) :=
        (G.cliqueFree_induce_iff C.supp (ω + 2)).mpr hC.cliqueFreeOn
      refine colorable_connected_of_pathGraph_add_three_free hH_conn hH_P hH_C ?_
      intro W _ H' hP' hC'
      exact ih hP' hC'

/-- **Gyárfás's path $\chi$-boundedness theorem (explicit binding function)**: for every `k : ℕ`,
`pathGraph k` is $\chi$-bounded with recursive binding function `pathGraphChiBound k`. -/
theorem isChiBoundedForWith_pathGraph (k : ℕ) :
    (pathGraph k).IsChiBoundedForWith (pathGraphChiBound k) :=
  IsChiBoundedForWith.of_forall_cliqueFree_colorable fun _ _ _ _ hP hC ↦
    colorable_of_pathGraph_free_of_cliqueFree hP hC

/-- **Gyárfás's path $\chi$-boundedness theorem**: every path graph `pathGraph k` defines a
$\chi$-bounded hereditary graph class. -/
theorem isChiBoundedFor_pathGraph (k : ℕ) : (pathGraph k).IsChiBoundedFor :=
  ⟨pathGraphChiBound k, isChiBoundedForWith_pathGraph k⟩

end PathChiBounded

/-! ### 3. Non-Acyclic Graphs Are Not $\chi$-Bounded (Erdős 1959) -/

section NonAcyclicObstruction

private lemma cliqueNum_le_two_of_cliqueFree_three {V : Type*} {G : SimpleGraph V}
    (hcf : G.CliqueFree 3) : G.cliqueNum ≤ 2 := by
  by_contra! hgt
  obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
  have h3s : 3 ≤ s.card := by
    have := hs.card_eq
    omega
  obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq h3s
  exact hcf t ⟨hs.isClique.subset hts, ht⟩

/-- **Erdős's non-acyclic $\chi$-boundedness obstruction**: no non-acyclic graph `H` defines a
$\chi$-bounded hereditary class. -/
theorem not_isChiBoundedFor_of_not_isAcyclic {W : Type*} {H : SimpleGraph W}
    (hH : ¬ H.IsAcyclic) : ¬ H.IsChiBoundedFor := by
  intro ⟨f, hf⟩
  obtain ⟨a, w, hw⟩ := not_isAcyclic_iff_exists_isCycle.mp hH
  let g : ℕ := max (w.length + 1) 4
  let M : ℕ := max (f 0) (max (f 1) (f 2)) + 1
  obtain ⟨n, G, hg, hχ⟩ := exists_egirth_ge_and_chromaticNumber_ge g M
  have hfree : G.IsInducedSubgraphFree H := by
    rintro ⟨φ⟩
    have hle : G.egirth ≤ H.egirth := φ.isContained.egirth_le
    have hwl : H.egirth ≤ w.length := hw.egirth_le_length
    have hlt : (w.length : ℕ∞) < (g : ℕ∞) := Nat.cast_lt.mpr (by omega)
    exact hlt.not_ge (hg.trans (hle.trans hwl))
  have h34 : ((3 : ℕ) : ℕ∞) < (g : ℕ∞) := Nat.cast_lt.mpr (by omega)
  have hcf : G.CliqueFree 3 := cliqueFree_of_lt_egirth le_rfl (h34.trans_le hg)
  have hω : G.cliqueNum ≤ 2 := cliqueNum_le_two_of_cliqueFree_three hcf
  have hf_le : f G.cliqueNum ≤ M - 1 := by
    have h012 : G.cliqueNum = 0 ∨ G.cliqueNum = 1 ∨ G.cliqueNum = 2 := by omega
    rcases h012 with h | h | h <;> rw [h] <;> omega
  have hbound : G.chromaticNumber ≤ (f G.cliqueNum : ℕ∞) := hf.chromaticNumber_le hfree
  have hlt : ((f G.cliqueNum : ℕ) : ℕ∞) < (M : ℕ∞) := Nat.cast_lt.mpr (by omega)
  exact hlt.not_ge (hχ.trans hbound)

/-- No cycle graph `cycleGraph n` with `3 ≤ n` defines a $\chi$-bounded hereditary class. -/
theorem not_isChiBoundedFor_cycleGraph {n : ℕ} (hn : 3 ≤ n) : ¬ (cycleGraph n).IsChiBoundedFor :=
  not_isChiBoundedFor_of_not_isAcyclic (not_isAcyclic_cycleGraph hn)

end NonAcyclicObstruction

/-! ### 4. Subdivided-Star $\chi$-Boundedness -/

section SubdividedStarChiBounded

private lemma hasInducedSubdividedStar_iff_isIndContained_uniformSubdividedStar {V : Type*}
    {G : SimpleGraph V} {d l : ℕ} :
    PaperLib.SimpleGraph.HasInducedSubdividedStar G d l ↔ uniformSubdividedStar d l ⊴ G := by
  constructor
  · rintro ⟨r, L, hr_ne, hr_adj, hanti⟩
    let f : Option (Σ _ : Fin d, Fin l) → V
      | none => r
      | some ⟨i, j⟩ => L i j
    have hf_inj : Function.Injective f := by
      rintro (_ | ⟨i₁, j₁⟩) (_ | ⟨i₂, j₂⟩) h
      · rfl
      · exact False.elim (hr_ne i₂ j₂ h.symm)
      · exact False.elim (hr_ne i₁ j₁ h)
      · dsimp [f] at h
        by_cases hi : i₁ = i₂
        · subst hi
          have hj : j₁ = j₂ := (L i₁).injective h
          rw [hj]
        · exact False.elim ((hanti i₁ i₂ hi j₁ j₂).1 h)
    refine ⟨⟨⟨f, hf_inj⟩, fun {u v} ↦ ?_⟩⟩
    change G.Adj (f u) (f v) ↔ (uniformSubdividedStar d l).Adj u v
    rcases u with _ | ⟨i₁, j₁⟩ <;> rcases v with _ | ⟨i₂, j₂⟩
    · exact iff_of_false (G.loopless.irrefl r) (not_subdividedStar_adj_none_none d (fun _ ↦ l))
    · simpa [f] using hr_adj i₂ j₂
    · rw [G.adj_comm]
      simpa [f] using hr_adj i₁ j₁
    · by_cases hi : i₁ = i₂
      · subst hi
        simp only [f, (L i₁).map_rel_iff, pathGraph_adj, subdividedStar_adj_some_some, true_and]
      · simp only [f, subdividedStar_adj_some_some, hi, false_and, iff_false]
        exact (hanti i₁ i₂ hi j₁ j₂).2
  · rintro ⟨e⟩
    let L : Fin d → pathGraph l ↪g G := fun i ↦
      { toFun := fun j ↦ e (some ⟨i, j⟩)
        inj' := fun j₁ j₂ h ↦ by
          have h' := Option.some.inj (e.injective h)
          exact eq_of_heq (Sigma.mk.inj h').2
        map_rel_iff' := fun {j₁ j₂} ↦ by
          change G.Adj (e (some ⟨i, j₁⟩)) (e (some ⟨i, j₂⟩)) ↔ (pathGraph l).Adj j₁ j₂
          rw [e.map_rel_iff, subdividedStar_adj_some_some, pathGraph_adj]
          simp }
    refine ⟨e none, L, ?_, ?_, ?_⟩
    · intro i j h
      exact Option.some_ne_none _ (e.injective h)
    · intro i j
      change G.Adj (e none) (e (some ⟨i, j⟩)) ↔ j.val = 0
      rw [e.map_rel_iff, subdividedStar_adj_none_some]
    · intro i₁ i₂ hne j₁ j₂
      refine ⟨fun h ↦ hne (Sigma.mk.inj (Option.some.inj (e.injective h))).1, fun hadj ↦ ?_⟩
      have h' := e.map_rel_iff.mp hadj
      rw [subdividedStar_adj_some_some] at h'
      exact hne h'.1

private def uniformSubdividedStarChiBound (d l : ℕ) : ℕ → ℕ
  | 0 => 0
  | ω + 1 =>
    let c := uniformSubdividedStarChiBound d l ω
    PaperLib.SimpleGraph.subdividedStarLevelBound d c
      (PaperLib.SimpleGraph.subdividedStarBallBound d l c (l + 1))

private theorem colorable_of_uniformSubdividedStar_free_of_cliqueFree {V : Type*} [Finite V]
    {G : SimpleGraph V} {d l ω : ℕ} (hd : 1 ≤ d) (hl : 2 ≤ l)
    (hfree : G.IsInducedSubgraphFree (uniformSubdividedStar d l)) (hC : G.CliqueFree (ω + 1)) :
    G.Colorable (uniformSubdividedStarChiBound d l ω) := by
  induction ω generalizing V G with
  | zero =>
    have : IsEmpty V := cliqueFree_one.mp hC
    exact Colorable.of_isEmpty _
  | succ ω ih =>
    let c := uniformSubdividedStarChiBound d l ω
    have hc : ∀ u : V, (G.induce (G.neighborSet u)).Colorable c := fun u ↦
      ih (hfree.induce (G.neighborSet u)) (hC.induce_neighborSet u)
    have hnot : ¬ PaperLib.SimpleGraph.HasInducedSubdividedStar G d l := fun h ↦
      hfree (hasInducedSubdividedStar_iff_isIndContained_uniformSubdividedStar.mp h)
    have hball : ∀ v : V,
        (G.induce {x : V | G.edist v x ≤ l + 1}).Colorable
          (PaperLib.SimpleGraph.subdividedStarBallBound d l c (l + 1)) := fun v ↦
      PaperLib.SimpleGraph.colorable_ball_of_not_hasInducedSubdividedStar hl hnot hc v (l + 1)
    by_contra hcol
    exact hnot (PaperLib.SimpleGraph.hasInducedSubdividedStar_of_not_colorable_of_ball_colorable
      hd hl hc hball hcol)

private theorem isChiBoundedFor_uniformSubdividedStar_uncond (d l : ℕ) :
    (uniformSubdividedStar d l).IsChiBoundedFor := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · refine ⟨fun _ ↦ 0, IsChiBoundedForWith.of_forall_cliqueFree_colorable fun V _ G _ hfree _ ↦ ?_⟩
    have : IsEmpty V := ⟨fun v ↦ hfree ⟨⟨⟨fun _ ↦ v, by
      rintro (_ | ⟨i, _⟩) (_ | ⟨j, _⟩) _
      · rfl
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0⟩, by
      rintro (_ | ⟨i, _⟩) (_ | ⟨j, _⟩)
      · simp
      · exact j.elim0
      · exact i.elim0
      · exact i.elim0⟩⟩⟩
    exact Colorable.of_isEmpty 0
  · rcases l with _ | _ | l
    · refine ⟨fun _ ↦ 0, IsChiBoundedForWith.of_forall_cliqueFree_colorable
        fun V _ G _ hfree _ ↦ ?_⟩
      have : IsEmpty V := ⟨fun v ↦ hfree ⟨⟨⟨fun _ ↦ v, by
        rintro (_ | ⟨_, j⟩) (_ | ⟨_, j'⟩) _
        · rfl
        · exact j'.elim0
        · exact j.elim0
        · exact j.elim0⟩, by
        rintro (_ | ⟨_, j⟩) (_ | ⟨_, j'⟩)
        · simp
        · exact j'.elim0
        · exact j.elim0
        · exact j.elim0⟩⟩⟩
      exact Colorable.of_isEmpty 0
    · exact (IsChiBoundedFor.congr_left (subdividedStarOnesIsoOptionStarGraph d)).mpr
        (isChiBoundedFor_optionStarGraph d)
    · exact ⟨uniformSubdividedStarChiBound d (l + 2),
        IsChiBoundedForWith.of_forall_cliqueFree_colorable fun _ _ _ _ hfree hC ↦
          colorable_of_uniformSubdividedStar_free_of_cliqueFree hd (by omega) hfree hC⟩

/-- **Subdivided-star $\chi$-boundedness theorem** (Scott 1997, *Induced trees in graphs of large
chromatic number*, J. Graph Theory **24**, 297–311; Chudnovsky–Scott–Seymour 2019, *Induced
subgraphs of graphs with large chromatic number. XII. Distant stars*, J. Graph Theory **92**,
237–254, Theorem 1.4): for every `d : ℕ` and every leg-length function `legs : Fin d → ℕ`, the
hereditary class of induced-`subdividedStar d legs`-free graphs is $\chi$-bounded. -/
theorem isChiBoundedFor_subdividedStar (d : ℕ) (legs : Fin d → ℕ) :
    (subdividedStar d legs).IsChiBoundedFor := by
  let l : ℕ := Finset.univ.sup legs
  have hl : ∀ i : Fin d, legs i ≤ l := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  exact (isChiBoundedFor_uniformSubdividedStar_uncond d l).mono_left
    (subdividedStar_isIndContained_uniform hl)

/-- Every uniform subdivided star `uniformSubdividedStar d l` ($S_{d, \ell}$) defines a
$\chi$-bounded hereditary graph class. -/
theorem isChiBoundedFor_uniformSubdividedStar (d l : ℕ) :
    (uniformSubdividedStar d l).IsChiBoundedFor :=
  isChiBoundedFor_subdividedStar d (fun _ ↦ l)

/-- Every induced subgraph of a subdivided star defines a $\chi$-bounded hereditary graph class. -/
theorem isChiBoundedFor_of_isIndContained_subdividedStar {W : Type*} {H : SimpleGraph W}
    {d : ℕ} {legs : Fin d → ℕ} (hH : H ⊴ subdividedStar d legs) : H.IsChiBoundedFor :=
  (isChiBoundedFor_subdividedStar d legs).mono_left hH

/-- Every induced subgraph of a uniform subdivided star defines a $\chi$-bounded hereditary graph
class. -/
theorem isChiBoundedFor_of_isIndContained_uniformSubdividedStar {W : Type*} {H : SimpleGraph W}
    {d l : ℕ} (hH : H ⊴ uniformSubdividedStar d l) : H.IsChiBoundedFor :=
  (isChiBoundedFor_uniformSubdividedStar d l).mono_left hH

/-- Uniform colorability bound for finite `subdividedStar d legs`-free and `K_{ω + 1}`-free
graphs. -/
theorem exists_colorable_of_subdividedStar_free_of_cliqueFree (d : ℕ) (legs : Fin d → ℕ)
    (ω : ℕ) :
    ∃ c : ℕ, ∀ (V : Type*) [Finite V] (G : SimpleGraph V),
      G.IsInducedSubgraphFree (subdividedStar d legs) → G.CliqueFree (ω + 1) → G.Colorable c := by
  obtain ⟨f, hf_mono, hf⟩ := (isChiBoundedFor_subdividedStar d legs).exists_monotone_chiBound
  refine ⟨f ω, fun V _ G hfree hcf ↦ ?_⟩
  have hω : G.cliqueNum ≤ ω := by
    by_contra! hgt
    obtain ⟨s, hs⟩ := G.exists_isNClique_cliqueNum
    have hcard : ω + 1 ≤ s.card := by
      have := hs.card_eq
      omega
    obtain ⟨t, hts, ht⟩ := Finset.exists_subset_card_eq hcard
    exact hcf t ⟨hs.isClique.subset hts, ht⟩
  exact (hf.colorable hfree).mono (hf_mono hω)

end SubdividedStarChiBounded

/-! ### 5. Examples and Specializations -/

section Examples

/-- The 7-vertex subdivided claw $S_{3, 2}$ is a tree. -/
theorem isTree_uniformSubdividedStar_three_two : (uniformSubdividedStar 3 2).IsTree :=
  isTree_subdividedStar 3 (fun _ ↦ 2)

/-- For `P_3`, `pathGraphChiBound 3 = id`, so `P_3`-free graphs satisfy `χ(G) ≤ ω(G)`. -/
theorem isChiBoundedForWith_pathGraph_three_id :
    (pathGraph 3).IsChiBoundedForWith id := by
  refine (isChiBoundedForWith_pathGraph 3).mono_right fun ω ↦ ?_
  induction ω with
  | zero => simp
  | succ ω ih =>
    change pathGraphChiBound 3 (ω + 1) ≤ ω + 1
    rw [show (3 : ℕ) = 1 + 2 from rfl, pathGraphChiBound_add_two_succ, Nat.one_mul]
    have ih' : pathGraphChiBound (1 + 2) ω ≤ ω := ih
    omega

/-- The triangle `cycleGraph 3` ($K_3$) is not $\chi$-bounded. -/
theorem not_isChiBoundedFor_cycleGraph_three : ¬ (cycleGraph 3).IsChiBoundedFor :=
  not_isChiBoundedFor_cycleGraph (by decide)

/-- The subdivided claw `uniformSubdividedStar 3 2` contains no triangle `cycleGraph 3`. -/
theorem not_isContained_cycleGraph_three_uniformSubdividedStar :
    ¬ (cycleGraph 3 ⊑ uniformSubdividedStar 3 2) := by
  have hacyc := isAcyclic_subdividedStar 3 (fun _ ↦ 2)
  rw [isAcyclic_iff_free_cycleGraph] at hacyc
  exact hacyc 3 (by decide)

end Examples

end SimpleGraph
