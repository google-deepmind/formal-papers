module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.Contiguity
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.Logic.Relation
public import Mathlib.Topology.Category.TopCat.Sphere
public import Mathlib.Topology.Homotopy.Contractible
public import Mathlib.Topology.Homotopy.Equiv
public import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.Cone

import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
import PaperLib.AlgebraicTopology.DiscreteMorse.SphereWedge
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Find
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FinCases
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Cone
import TauCeti.AlgebraicTopology.SimplicialComplex.Collapse.Sequence
import TauCeti.AlgebraicTopology.SimplicialComplex.Realization.Subcomplex

/-!
# Lexicographic Discrete Morse Matchings and Simplicial Homotopy Helpers

Constructs the sequential vertex-by-vertex (lexicographic) discrete Morse matching on any
simplicial precomplex `K : PreAbstractSimplicialComplex (Fin n)`, establishes its acyclicity and
critical-simplex characterization, and packages reusable simplicial homotopy tools for geometric
realizations (`CollapsesTo`, `Collapsible`, `IsCone`, connected `1`-dimensional complexes,
vertex-disjoint unions, and one-sphere bouquets), all strictly under standard Lean axioms.

## Main declarations

- `PreAbstractSimplicialComplex.DiscreteVectorField.lexUnmatched`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.lexStagePairs`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.lexMatching`: the vertex-by-vertex greedy
  matching on `PreAbstractSimplicialComplex (Fin n)`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.lexMatching_isGradient`,
  `PreAbstractSimplicialComplex.DiscreteVectorField.lexMatching_isCritical_iff`: acyclicity and
  exact identification of critical simplices as the faces surviving all `n` stages.
- `PreAbstractSimplicialComplex.CollapsesTo.nonempty_homotopyEquiv`,
  `PreAbstractSimplicialComplex.Collapsible.contractibleSpace_realization_pre`,
  `PreAbstractSimplicialComplex.IsCone.contractibleSpace_realization`: homotopy invariance under
  simplicial collapses and contractibility of collapsible precomplexes and finite cones.
- `PreAbstractSimplicialComplex.exists_homotopyEquiv_sphereBouquet_of_oneDim_connected`: every
  finite connected `1`-dimensional precomplex is homotopy equivalent to a bouquet of
  `|E| + 1 - |V|` circles.
- `PreAbstractSimplicialComplex.realizationISupHomeomorphSigma`,
  `PreAbstractSimplicialComplex.realizationSupHomeomorphSum`: homeomorphism between the
  geometric realization of a vertex-disjoint union of precomplexes and the topological disjoint
  union of their realizations.
- `PreAbstractSimplicialComplex.nonempty_homeomorph_sphere_of_sphereBouquet_one`,
  `PreAbstractSimplicialComplex.nonempty_homotopyEquiv_sphere_of_sphereBouquet_one`: identification
  of `TopCat.sphereBouquet 1 d` with `TopCat.sphere d`.
- Concrete witnesses on `triangleBoundary` and `diamondGraph`.

## References

* Henri Riihimäki, Jason P. Smith, *Avalanche homology of digraphs via sandpile dynamics*,
  arXiv:2606.26786 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped ContinuousMap

universe u v

namespace PreAbstractSimplicialComplex

/-! ### 1. Sequential vertex-by-vertex (lexicographic) discrete Morse matching -/

namespace DiscreteVectorField

section LexicographicMatching

variable {n : ℕ}

/-- The set of faces of `K : PreAbstractSimplicialComplex (Fin n)` that remain unmatched after
processing vertices `0, 1, ..., v - 1` sequentially. At stage `v < n`, every pair
`(α, insert ⟨v, hv⟩ α)` with `⟨v, hv⟩ ∉ α` whose endpoints are both still unmatched is matched and
removed. -/
def lexUnmatched (K : PreAbstractSimplicialComplex (Fin n)) : ℕ → Set (Finset (Fin n))
  | 0 => K.faces
  | v + 1 =>
    if hv : v < n then
      let u : Fin n := ⟨v, hv⟩
      { σ | σ ∈ lexUnmatched K v ∧
        if u ∈ σ then σ.erase u ∉ lexUnmatched K v else insert u σ ∉ lexUnmatched K v }
    else
      lexUnmatched K v

/-- At stage `0`, the unmatched faces are all faces of `K`. -/
theorem lexUnmatched_zero (K : PreAbstractSimplicialComplex (Fin n)) :
    lexUnmatched K 0 = K.faces := by
  rfl

/-- Membership in `lexUnmatched K 0` is face membership in `K`. -/
@[simp, grind =]
theorem mem_lexUnmatched_zero (K : PreAbstractSimplicialComplex (Fin n)) {σ : Finset (Fin n)} :
    σ ∈ lexUnmatched K 0 ↔ σ ∈ K := Iff.rfl

/-- Membership characterization at stage `v + 1` when `v < n`. -/
@[simp]
theorem mem_lexUnmatched_succ (K : PreAbstractSimplicialComplex (Fin n)) {v : ℕ} (hv : v < n)
    {σ : Finset (Fin n)} :
    σ ∈ lexUnmatched K (v + 1) ↔
      σ ∈ lexUnmatched K v ∧
        if (⟨v, hv⟩ : Fin n) ∈ σ then σ.erase ⟨v, hv⟩ ∉ lexUnmatched K v
        else insert ⟨v, hv⟩ σ ∉ lexUnmatched K v := by
  change σ ∈ (if hv : v < n then _ else _) ↔ _
  rw [dite_eq_left hv]
  rfl

/-- Beyond stage `n`, `lexUnmatched K` stabilizes. -/
theorem lexUnmatched_succ_of_not_lt (K : PreAbstractSimplicialComplex (Fin n)) {v : ℕ}
    (hv : ¬ v < n) : lexUnmatched K (v + 1) = lexUnmatched K v := by
  change (if hv : v < n then _ else _) = _
  rw [dite_eq_right hv]

/-- The unmatched face sets decrease monotonically with the stage index. -/
theorem lexUnmatched_antitone (K : PreAbstractSimplicialComplex (Fin n)) {v w : ℕ}
    (hvw : v ≤ w) : lexUnmatched K w ⊆ lexUnmatched K v := by
  induction hvw with
  | refl => exact Set.Subset.rfl
  | @step m _ ih =>
    intro σ hσ
    apply ih
    by_cases hm : m < n
    · exact ((mem_lexUnmatched_succ K hm).mp hσ).1
    · rwa [lexUnmatched_succ_of_not_lt K hm] at hσ

/-- Every face in `lexUnmatched K v` is a face of `K`. -/
theorem lexUnmatched_subset_faces (K : PreAbstractSimplicialComplex (Fin n)) (v : ℕ) :
    lexUnmatched K v ⊆ K.faces :=
  lexUnmatched_antitone K (Nat.zero_le v)

/-- The directed pairs `(α, insert v α)` formed at stage `v : Fin n` of the lexicographic
matching. -/
def lexStagePairs (K : PreAbstractSimplicialComplex (Fin n)) (v : Fin n) :
    Set (Finset (Fin n) × Finset (Fin n)) :=
  { p | v ∉ p.1 ∧ p.2 = insert v p.1 ∧ p.1 ∈ lexUnmatched K v.val ∧ p.2 ∈ lexUnmatched K v.val }

/-- Definitional equation for `lexStagePairs`. -/
theorem lexStagePairs_def (K : PreAbstractSimplicialComplex (Fin n)) (v : Fin n) :
    lexStagePairs K v =
      { p | v ∉ p.1 ∧ p.2 = insert v p.1 ∧ p.1 ∈ lexUnmatched K v.val ∧
        p.2 ∈ lexUnmatched K v.val } := by
  rfl

/-- Membership characterization for `lexStagePairs`. -/
@[simp, grind =]
theorem mem_lexStagePairs_iff (K : PreAbstractSimplicialComplex (Fin n)) (v : Fin n)
    {α β : Finset (Fin n)} :
    (α, β) ∈ lexStagePairs K v ↔
      v ∉ α ∧ β = insert v α ∧ α ∈ lexUnmatched K v.val ∧ β ∈ lexUnmatched K v.val := Iff.rfl

private theorem fst_notMem_lexUnmatched_succ {K : PreAbstractSimplicialComplex (Fin n)}
    {v : Fin n} {α β : Finset (Fin n)} (h : (α, β) ∈ lexStagePairs K v) :
    α ∉ lexUnmatched K (v.val + 1) := by
  obtain ⟨hvα, rfl, _, hβ⟩ := (mem_lexStagePairs_iff K v).mp h
  intro hα'
  have hcond := ((mem_lexUnmatched_succ K v.isLt).mp hα').2
  simp only [hvα, ↓reduceIte] at hcond
  exact hcond hβ

private theorem snd_notMem_lexUnmatched_succ {K : PreAbstractSimplicialComplex (Fin n)}
    {v : Fin n} {α β : Finset (Fin n)} (h : (α, β) ∈ lexStagePairs K v) :
    β ∉ lexUnmatched K (v.val + 1) := by
  obtain ⟨hvα, rfl, hα, _⟩ := (mem_lexStagePairs_iff K v).mp h
  intro hβ'
  have hcond := ((mem_lexUnmatched_succ K v.isLt).mp hβ').2
  have hvβ : (⟨v.val, v.isLt⟩ : Fin n) ∈ insert v α := Finset.mem_insert_self v α
  simp only [hvβ, ↓reduceIte] at hcond
  have herase : (insert v α).erase ⟨v.val, v.isLt⟩ = α := Finset.erase_insert hvα
  rw [herase] at hcond
  exact hcond hα

/-- The sequential vertex-by-vertex (lexicographic) discrete vector field on
`K : PreAbstractSimplicialComplex (Fin n)`, taking the union of `lexStagePairs K v` over all
vertices `v : Fin n`. -/
def lexMatching (K : PreAbstractSimplicialComplex (Fin n)) : DiscreteVectorField K where
  pairs := ⋃ v : Fin n, lexStagePairs K v
  fst_memAug := by
    rintro α β h
    rw [Set.mem_iUnion] at h
    obtain ⟨v, hv⟩ := h
    exact memAug_of_mem (lexUnmatched_subset_faces K v.val
        ((mem_lexStagePairs_iff K v).mp hv).2.2.1)
  snd_memAug := by
    rintro α β h
    rw [Set.mem_iUnion] at h
    obtain ⟨v, hv⟩ := h
    exact memAug_of_mem (lexUnmatched_subset_faces K v.val
        ((mem_lexStagePairs_iff K v).mp hv).2.2.2)
  ssubset_of_mem := by
    rintro α β h
    rw [Set.mem_iUnion] at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨hvα, rfl, _, _⟩ := (mem_lexStagePairs_iff K v).mp hv
    exact Finset.ssubset_insert hvα
  card_eq_succ := by
    rintro α β h
    rw [Set.mem_iUnion] at h
    obtain ⟨v, hv⟩ := h
    obtain ⟨hvα, rfl, _, _⟩ := (mem_lexStagePairs_iff K v).mp hv
    exact Finset.card_insert_of_notMem hvα
  unique_mem := by
    rintro α₁ β₁ α₂ β₂ h₁ h₂ hshare
    rw [Set.mem_iUnion] at h₁ h₂
    obtain ⟨v₁, hv₁⟩ := h₁
    obtain ⟨v₂, hv₂⟩ := h₂
    have hv_eq : v₁ = v₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have hα₂ : α₂ ∈ lexUnmatched K (v₁.val + 1) :=
          lexUnmatched_antitone K hlt ((mem_lexStagePairs_iff K v₂).mp hv₂).2.2.1
        have hβ₂ : β₂ ∈ lexUnmatched K (v₁.val + 1) :=
          lexUnmatched_antitone K hlt ((mem_lexStagePairs_iff K v₂).mp hv₂).2.2.2
        rcases hshare with rfl | rfl | rfl | rfl
        · exact fst_notMem_lexUnmatched_succ hv₁ hα₂
        · exact fst_notMem_lexUnmatched_succ hv₁ hβ₂
        · exact snd_notMem_lexUnmatched_succ hv₁ hα₂
        · exact snd_notMem_lexUnmatched_succ hv₁ hβ₂
      · have hα₁ : α₁ ∈ lexUnmatched K (v₂.val + 1) :=
          lexUnmatched_antitone K hlt ((mem_lexStagePairs_iff K v₁).mp hv₁).2.2.1
        have hβ₁ : β₁ ∈ lexUnmatched K (v₂.val + 1) :=
          lexUnmatched_antitone K hlt ((mem_lexStagePairs_iff K v₁).mp hv₁).2.2.2
        rcases hshare with rfl | rfl | rfl | rfl
        · exact fst_notMem_lexUnmatched_succ hv₂ hα₁
        · exact snd_notMem_lexUnmatched_succ hv₂ hα₁
        · exact fst_notMem_lexUnmatched_succ hv₂ hβ₁
        · exact snd_notMem_lexUnmatched_succ hv₂ hβ₁
    subst hv_eq
    obtain ⟨hvα₁, rfl, _, _⟩ := (mem_lexStagePairs_iff K v₁).mp hv₁
    obtain ⟨hvα₂, rfl, _, _⟩ := (mem_lexStagePairs_iff K v₁).mp hv₂
    rcases hshare with h | h | h | h
    · exact ⟨h, by rw [h]⟩
    · exact absurd (h ▸ Finset.mem_insert_self v₁ α₂) hvα₁
    · exact absurd (h.symm ▸ Finset.mem_insert_self v₁ α₁) hvα₂
    · have hα : α₁ = α₂ := by
        calc α₁ = (insert v₁ α₁).erase v₁ := (Finset.erase_insert hvα₁).symm
          _ = (insert v₁ α₂).erase v₁ := by rw [h]
          _ = α₂ := Finset.erase_insert hvα₂
      exact ⟨hα, h⟩

/-- Membership characterization of pairs in `lexMatching K`. -/
@[simp, grind =]
theorem mem_lexMatching_iff (K : PreAbstractSimplicialComplex (Fin n)) {α β : Finset (Fin n)} :
    (α, β) ∈ lexMatching K ↔
      ∃ v : Fin n, v ∉ α ∧ β = insert v α ∧ α ∈ lexUnmatched K v.val ∧
          β ∈ lexUnmatched K v.val := by
  change (α, β) ∈ ⋃ v : Fin n, lexStagePairs K v ↔ _
  simp only [Set.mem_iUnion, mem_lexStagePairs_iff]

/-- The lexicographic discrete vector field `lexMatching K` is always a gradient vector field
(acyclic). -/
theorem lexMatching_isGradient (K : PreAbstractSimplicialComplex (Fin n)) :
    (lexMatching K).IsGradient := by
  rw [isGradient_def]
  intro k γ hclosed
  have hstage : ∀ i : Fin (k + 1), ∃ v : Fin n,
      v ∉ γ.alpha i.castSucc ∧ γ.beta i = insert v (γ.alpha i.castSucc) ∧
      γ.alpha i.castSucc ∈ lexUnmatched K v.val ∧ γ.beta i ∈ lexUnmatched K v.val :=
    fun i ↦ (mem_lexMatching_iff K).mp (γ.paired i)
  choose v hv_not hv_ins hv_α hv_β using hstage
  obtain ⟨i₀, -, hi₀_min⟩ :=
    Finset.exists_min_image (Finset.univ : Finset (Fin (k + 1))) (fun i ↦ (v i).val)
      Finset.univ_nonempty
  set u : Fin n := v i₀
  have hu_succ : u ∈ γ.alpha i₀.succ := by
    by_contra hu_not
    have hsub : γ.alpha i₀.succ ⊆ γ.alpha i₀.castSucc := by
      intro x hx
      have hxβ : x ∈ insert u (γ.alpha i₀.castSucc) := hv_ins i₀ ▸ (γ.next_ssubset i₀).1 hx
      rcases Finset.mem_insert.mp hxβ with rfl | hxα
      · exact absurd hx hu_not
      · exact hxα
    exact γ.next_ne i₀ (Finset.eq_of_subset_of_card_le hsub (le_of_eq (γ.next_card i₀).symm))
  have hex_exit : ∃ j : Fin (k + 1), u ∈ γ.alpha j.castSucc ∧ u ∉ γ.alpha j.succ := by
    by_contra hno
    push Not at hno
    have hmono : ∀ (a b : Fin (k + 2)), a ≤ b → u ∈ γ.alpha a → u ∈ γ.alpha b := by
      intro a b hab ha
      induction hb : b.val generalizing b with
      | zero =>
        have ha0 : a = b := Fin.ext (by omega)
        exact ha0 ▸ ha
      | succ m ih =>
        by_cases hlt : a.val < m + 1
        · have hm_lt : m < k + 1 := by omega
          let j : Fin (k + 1) := ⟨m, hm_lt⟩
          have hj_prev : u ∈ γ.alpha j.castSucc := ih j.castSucc (by
            change a.val ≤ m; omega) rfl
          have hbeq : b = j.succ := Fin.ext (by simp [j, hb])
          exact hbeq ▸ hno j hj_prev
        · have hab_eq : a = b := Fin.ext (by
            have : a.val ≤ b.val := hab
            omega)
          exact hab_eq ▸ ha
    have hlast : u ∈ γ.alpha (Fin.last (k + 1)) :=
      hmono i₀.succ (Fin.last (k + 1)) (Fin.le_last _) hu_succ
    have hzero : u ∈ γ.alpha 0 := (VPath.isClosed_iff γ).mp hclosed ▸ hlast
    have hi₀_in : u ∈ γ.alpha i₀.castSucc := hmono 0 i₀.castSucc (Fin.zero_le _) hzero
    exact hv_not i₀ hi₀_in
  obtain ⟨j, hj_in, hj_out⟩ := hex_exit
  have hβj_eq : γ.beta j = insert u (γ.alpha j.succ) := by
    have huβ : u ∈ γ.beta j := (γ.paired j |> (lexMatching K).ssubset_of_mem).1 hj_in
    have hsub : insert u (γ.alpha j.succ) ⊆ γ.beta j :=
      Finset.insert_subset huβ (γ.next_ssubset j).1
    have hcard : (γ.beta j).card ≤ (insert u (γ.alpha j.succ)).card := by
      rw [Finset.card_insert_of_notMem hj_out, γ.card_beta_eq j, γ.card_alpha_eq j.succ]
    exact (Finset.eq_of_subset_of_card_le hsub hcard).symm
  have hvj_ne : v j ≠ u := fun h ↦ hv_not j (h ▸ hj_in)
  have hu_lt : u.val < (v j).val :=
    lt_of_le_of_ne (hi₀_min j (Finset.mem_univ j)) (Fin.val_ne_of_ne hvj_ne).symm
  have hβj_u : γ.beta j ∈ lexUnmatched K u.val :=
    lexUnmatched_antitone K (le_of_lt hu_lt) (hv_β j)
  have hαj'_u : γ.alpha j.succ ∈ lexUnmatched K u.val := by
    by_cases hj_last : j.val + 1 < k + 1
    · let j' : Fin (k + 1) := ⟨j.val + 1, hj_last⟩
      have heq : γ.alpha j.succ = γ.alpha j'.castSucc := by
        congr 1
      rw [heq]
      exact lexUnmatched_antitone K (hi₀_min j' (Finset.mem_univ j')) (hv_α j')
    · have heq : j.succ = Fin.last (k + 1) := Fin.ext (by simp; omega)
      rw [heq, (VPath.isClosed_iff γ).mp hclosed]
      exact lexUnmatched_antitone K (hi₀_min 0 (Finset.mem_univ 0)) (hv_α 0)
  have hstage_u : (γ.alpha j.succ, γ.beta j) ∈ lexStagePairs K u :=
    (mem_lexStagePairs_iff K u).mpr ⟨hj_out, hβj_eq, hαj'_u, hβj_u⟩
  have hnot : γ.beta j ∉ lexUnmatched K (u.val + 1) := snd_notMem_lexUnmatched_succ hstage_u
  exact hnot (lexUnmatched_antitone K hu_lt (hv_β j))

private theorem mem_lexUnmatched_iff_not_paired_before (K : PreAbstractSimplicialComplex (Fin n))
    {m : ℕ} (hm : m ≤ n) {σ : Finset (Fin n)} :
    σ ∈ lexUnmatched K m ↔
      σ ∈ K ∧ ∀ v : Fin n, v.val < m →
        (∀ β, (σ, β) ∉ lexStagePairs K v) ∧ (∀ α, (α, σ) ∉ lexStagePairs K v) := by
  induction m with
  | zero =>
    simp
  | succ m ih =>
    have hm_lt : m < n := Nat.lt_of_succ_le hm
    let u : Fin n := ⟨m, hm_lt⟩
    rw [mem_lexUnmatched_succ K hm_lt, ih (Nat.le_of_lt hm_lt)]
    constructor
    · rintro ⟨⟨hσK, hprev⟩, hcond⟩
      refine ⟨hσK, fun v hv ↦ ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hlt | heq
      · exact hprev v hlt
      · have hvu : v = u := Fin.ext heq
        subst hvu
        by_cases hu : (⟨m, hm_lt⟩ : Fin n) ∈ σ
        · simp only [hu, ↓reduceIte] at hcond
          refine ⟨fun β h ↦ ((mem_lexStagePairs_iff K u).mp h).1 hu, fun α h ↦ ?_⟩
          obtain ⟨huα, hσeq, hαu, _⟩ := (mem_lexStagePairs_iff K u).mp h
          have herase : σ.erase u = α := by rw [hσeq, Finset.erase_insert huα]
          exact hcond (herase ▸ hαu)
        · simp only [hu, ↓reduceIte] at hcond
          refine ⟨fun β h ↦ ?_, fun α h ↦ ?_⟩
          · obtain ⟨_, rfl, _, hβu⟩ := (mem_lexStagePairs_iff K u).mp h
            exact hcond hβu
          · obtain ⟨_, hσeq, _, _⟩ := (mem_lexStagePairs_iff K u).mp h
            exact hu (hσeq ▸ Finset.mem_insert_self u α)
    · rintro ⟨hσK, hall⟩
      have hprev : ∀ v : Fin n, v.val < m →
          (∀ β, (σ, β) ∉ lexStagePairs K v) ∧ (∀ α, (α, σ) ∉ lexStagePairs K v) :=
        fun v hv ↦ hall v (Nat.lt_succ_of_lt hv)
      have hσm : σ ∈ lexUnmatched K m := (ih (Nat.le_of_lt hm_lt)).mpr ⟨hσK, hprev⟩
      refine ⟨⟨hσK, hprev⟩, ?_⟩
      obtain ⟨hnot_tail, hnot_head⟩ := hall u (Nat.lt_succ_self m)
      by_cases hu : (⟨m, hm_lt⟩ : Fin n) ∈ σ
      · simp only [hu, ↓reduceIte]
        intro herase
        exact hnot_head (σ.erase u) ((mem_lexStagePairs_iff K u).mpr
          ⟨Finset.notMem_erase u σ, (Finset.insert_erase hu).symm, herase, hσm⟩)
      · simp only [hu, ↓reduceIte]
        intro hins
        exact hnot_tail (insert u σ) ((mem_lexStagePairs_iff K u).mpr ⟨hu, rfl, hσm, hins⟩)

/-- A face `σ` is critical for `lexMatching K` if and only if it survives all `n` stages of the
lexicographic matching, i.e., `σ ∈ lexUnmatched K n`. -/
theorem lexMatching_isCritical_iff (K : PreAbstractSimplicialComplex (Fin n))
    {σ : Finset (Fin n)} :
    (lexMatching K).IsCritical σ ↔ σ ∈ lexUnmatched K n := by
  rw [mem_lexUnmatched_iff_not_paired_before K le_rfl, isCritical_def]
  have hno_empty : (∅, σ) ∉ lexMatching K := by
    intro h
    obtain ⟨v, _, _, h0, _⟩ := (mem_lexMatching_iff K).mp h
    exact Finset.not_nonempty_empty ((K.isRelLowerSet_faces
        (lexUnmatched_subset_faces K v.val h0)).1)
  simp only [hno_empty, and_false, or_false, isPaired_def, isTail_def, isHead_def, not_or,
    not_exists]
  constructor
  · rintro ⟨hσK, hnt, hnh⟩
    refine ⟨hσK, fun v _ ↦ ⟨fun β h ↦ ?_, fun α h ↦ ?_⟩⟩
    · exact hnt β ((mem_lexMatching_iff K).mpr ⟨v, (mem_lexStagePairs_iff K v).mp h⟩)
    · exact hnh α ((mem_lexMatching_iff K).mpr ⟨v, (mem_lexStagePairs_iff K v).mp h⟩)
  · rintro ⟨hσK, hall⟩
    refine ⟨hσK, fun β h ↦ ?_, fun α h ↦ ?_⟩
    · obtain ⟨v, hv⟩ := (mem_lexMatching_iff K).mp h
      exact (hall v v.isLt).1 β ((mem_lexStagePairs_iff K v).mpr hv)
    · obtain ⟨v, hv⟩ := (mem_lexMatching_iff K).mp h
      exact (hall v v.isLt).2 α ((mem_lexStagePairs_iff K v).mpr hv)

end LexicographicMatching

end DiscreteVectorField

/-! ### 2. General simplicial homotopy helpers -/

section SimplicialHomotopyHelpers

/-- A finite simplicial collapse `K ↘ L` induces a homotopy equivalence between the geometric
realizations `K.Realization` and `L.Realization`. -/
theorem CollapsesTo.nonempty_homotopyEquiv {ι : Type u} {K L : PreAbstractSimplicialComplex ι}
    (h : CollapsesTo K L) : Nonempty (K.Realization ≃ₕ L.Realization) := by
  have hK : K ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
    exact _root_.le_top
  obtain ⟨r, hr, hH⟩ := h.exists_strong_deformation_retraction hK
  refine ⟨⟨r, inclusion h.le, hH.homotopic.symm, ?_⟩⟩
  have hcomp : r.comp (inclusion h.le) = ContinuousMap.id L.Realization :=
    ContinuousMap.ext fun x ↦ hr x
  rw [hcomp]

/-- The geometric realization of a collapsible simplicial precomplex is contractible. -/
theorem Collapsible.contractibleSpace_realization_pre {ι : Type u}
    {K : PreAbstractSimplicialComplex ι} (h : Collapsible K) :
    ContractibleSpace K.Realization := by
  have hK : K ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex := by
    rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
    exact _root_.le_top
  exact h.contractibleSpace hK

/-- The geometric realization of a finite simplicial cone is contractible. -/
theorem IsCone.contractibleSpace_realization {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {v : ι} (h : IsCone K v) (hfin : K.faces.Finite) :
    ContractibleSpace K.Realization :=
  (h.collapsible hfin).contractibleSpace_realization_pre

section OneDimConnected

private def ReachableIn {ι : Type u} [DecidableEq ι] (K : PreAbstractSimplicialComplex ι)
    (r : ι) : ℕ → ι → Prop
  | 0, v => v = r
  | d + 1, v => ∃ u, ReachableIn K r d u ∧ ({u, v} : Finset ι) ∈ K

private theorem exists_reachableIn_of_reflTransGen {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {r v : ι}
    (h : Relation.ReflTransGen (fun x y ↦ ({x, y} : Finset ι) ∈ K) r v) :
    ∃ d : ℕ, ReachableIn K r d v := by
  induction h with
  | refl => exact ⟨0, rfl⟩
  | @tail a b _ hab ih =>
    obtain ⟨d, hd⟩ := ih
    exact ⟨d + 1, a, hd, hab⟩

/-- Every finite connected `1`-dimensional simplicial precomplex `K` is homotopy equivalent to a
bouquet of `|E| + 1 - |V|` circles, where `E` is the set of `1`-simplices (`2`-element faces) and
`V = K.vertices` is the set of vertices of `K`. -/
theorem exists_homotopyEquiv_sphereBouquet_of_oneDim_connected {ι : Type u} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    (hdim : ∀ σ ∈ K, σ.card ≤ 2) (hne : K.vertices.Nonempty)
    (hconn : ∀ u ∈ K.vertices, ∀ v ∈ K.vertices,
      Relation.ReflTransGen (fun x y ↦ ({x, y} : Finset ι) ∈ K) u v) :
    Nonempty (K.Realization ≃ₕ
      TopCat.sphereBouquet
        (Nat.card {e : Finset ι // e ∈ K ∧ e.card = 2} + 1 - Nat.card K.vertices) 1) := by
  classical
  obtain ⟨r, hr⟩ := hne
  have hreach : ∀ v ∈ K.vertices, ∃ d : ℕ, ReachableIn K r d v :=
    fun v hv ↦ exists_reachableIn_of_reflTransGen (hconn r hr v hv)
  let dist : ι → ℕ := fun v ↦
    if hv : v ∈ K.vertices then Nat.find (hreach v hv) else 0
  have hdist_spec : ∀ {v : ι}, v ∈ K.vertices → ReachableIn K r (dist v) v := by
    intro v hv
    simp only [dist, dite_eq_left hv]
    exact Nat.find_spec (hreach v hv)
  have hdist_min : ∀ {v : ι}, v ∈ K.vertices → ∀ d, ReachableIn K r d v → dist v ≤ d := by
    intro v hv d hd
    simp only [dist, dite_eq_left hv]
    exact Nat.find_min' (hreach v hv) hd
  have hdist_zero_iff : ∀ {v : ι}, v ∈ K.vertices → (dist v = 0 ↔ v = r) := by
    intro v hv
    constructor
    · intro h0
      have hspec := hdist_spec hv
      rw [h0] at hspec
      exact hspec
    · rintro rfl
      exact Nat.eq_zero_of_le_zero (hdist_min hr 0 rfl)
  have hex_parent : ∀ v : ι, v ∈ K.vertices → v ≠ r →
      ∃ u : ι, u ∈ K.vertices ∧ ({u, v} : Finset ι) ∈ K ∧ dist u + 1 = dist v := by
    intro v hv hvr
    have hpos : 0 < dist v := Nat.pos_of_ne_zero (fun h0 ↦ hvr ((hdist_zero_iff hv).mp h0))
    obtain ⟨d, hd⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
    have hspec := hdist_spec hv
    rw [hd] at hspec
    obtain ⟨u, hu_reach, huv⟩ := hspec
    have hu : u ∈ K.vertices := mem_vertices_of_mem huv (by simp)
    have hle : dist u ≤ d := hdist_min hu d hu_reach
    have hge : d ≤ dist u := by
      have hreach_v : ReachableIn K r (dist u + 1) v := ⟨u, hdist_spec hu, huv⟩
      have := hdist_min hv (dist u + 1) hreach_v
      omega
    exact ⟨u, hu, huv, by omega⟩
  let parent : ∀ (v : ι), v ∈ K.vertices → v ≠ r → ι :=
    fun v hv hvr ↦ Classical.choose (hex_parent v hv hvr)
  have hparent_mem : ∀ {v : ι} (hv : v ∈ K.vertices) (hvr : v ≠ r),
      parent v hv hvr ∈ K.vertices :=
    fun hv hvr ↦ (Classical.choose_spec (hex_parent _ hv hvr)).1
  have hparent_edge : ∀ {v : ι} (hv : v ∈ K.vertices) (hvr : v ≠ r),
      ({parent v hv hvr, v} : Finset ι) ∈ K :=
    fun hv hvr ↦ (Classical.choose_spec (hex_parent _ hv hvr)).2.1
  have hparent_dist : ∀ {v : ι} (hv : v ∈ K.vertices) (hvr : v ≠ r),
      dist (parent v hv hvr) + 1 = dist v :=
    fun hv hvr ↦ (Classical.choose_spec (hex_parent _ hv hvr)).2.2
  have hparent_ne : ∀ {v : ι} (hv : v ∈ K.vertices) (hvr : v ≠ r),
      parent v hv hvr ≠ v := by
    intro v hv hvr heq
    have := hparent_dist hv hvr
    rw [heq] at this
    omega
  have hpair_inj : ∀ {v₁ v₂ : ι} (hv₁ : v₁ ∈ K.vertices) (hvr₁ : v₁ ≠ r)
      (hv₂ : v₂ ∈ K.vertices) (hvr₂ : v₂ ≠ r),
      ({parent v₁ hv₁ hvr₁, v₁} : Finset ι) = {parent v₂ hv₂ hvr₂, v₂} → v₁ = v₂ := by
    intro v₁ v₂ hv₁ hvr₁ hv₂ hvr₂ heq
    have hv₁_in : v₁ ∈ ({parent v₂ hv₂ hvr₂, v₂} : Finset ι) := by rw [← heq]; simp
    have hv₂_in : v₂ ∈ ({parent v₁ hv₁ hvr₁, v₁} : Finset ι) := by rw [heq]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv₁_in hv₂_in
    rcases hv₁_in with h1 | h1
    · rcases hv₂_in with h2 | h2
      · have d1 := hparent_dist hv₁ hvr₁
        have d2 := hparent_dist hv₂ hvr₂
        rw [← h1] at d2
        rw [← h2] at d1
        omega
      · exact h2.symm
    · exact h1
  let V : DiscreteVectorField K :=
    { pairs := { p | ∃ (v : ι) (hv : v ∈ K.vertices) (hvr : v ≠ r),
        p = ({v}, {parent v hv hvr, v}) }
      fst_memAug := by
        rintro α β ⟨v, hv, _, h⟩
        cases h
        exact memAug_of_mem (mem_vertices.mp hv)
      snd_memAug := by
        rintro α β ⟨v, hv, hvr, h⟩
        cases h
        exact memAug_of_mem (hparent_edge hv hvr)
      ssubset_of_mem := by
        rintro α β ⟨v, hv, hvr, h⟩
        cases h
        exact Finset.ssubset_insert (Finset.notMem_singleton.mpr (hparent_ne hv hvr))
      card_eq_succ := by
        rintro α β ⟨v, hv, hvr, h⟩
        cases h
        rw [Finset.card_pair (hparent_ne hv hvr), Finset.card_singleton]
      unique_mem := by
        rintro α₁ β₁ α₂ β₂ ⟨v₁, hv₁, hvr₁, h₁⟩ ⟨v₂, hv₂, hvr₂, h₂⟩ hshare
        cases h₁; cases h₂
        have hc1 : ({v₁} : Finset ι).card = 1 := Finset.card_singleton v₁
        have hc2 : ({v₂} : Finset ι).card = 1 := Finset.card_singleton v₂
        have he1 : ({parent v₁ hv₁ hvr₁, v₁} : Finset ι).card = 2 :=
          Finset.card_pair (hparent_ne hv₁ hvr₁)
        have he2 : ({parent v₂ hv₂ hvr₂, v₂} : Finset ι).card = 2 :=
          Finset.card_pair (hparent_ne hv₂ hvr₂)
        rcases hshare with h | h | h | h
        · obtain rfl : v₁ = v₂ := Finset.singleton_injective h
          exact ⟨rfl, rfl⟩
        · exact absurd (congrArg Finset.card h) (by omega)
        · exact absurd (congrArg Finset.card h) (by omega)
        · obtain rfl : v₁ = v₂ := hpair_inj hv₁ hvr₁ hv₂ hvr₂ h
          exact ⟨rfl, rfl⟩ }
  have hgrad : V.IsGradient := by
    rw [DiscreteVectorField.isGradient_def]
    intro k γ hclosed
    have hstep : ∀ i : Fin (k + 1), ∃ (v : ι) (hv : v ∈ K.vertices) (hvr : v ≠ r),
        γ.alpha i.castSucc = {v} ∧ γ.alpha i.succ = {parent v hv hvr} := by
      intro i
      obtain ⟨v, hv, hvr, hpair⟩ := γ.paired i
      have hα : γ.alpha i.castSucc = {v} := congrArg Prod.fst hpair
      have hβ : γ.beta i = {parent v hv hvr, v} := congrArg Prod.snd hpair
      have hcard1 : (γ.alpha i.succ).card = 1 := by
        rw [γ.next_card i, hα, Finset.card_singleton]
      obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hcard1
      have hw_in : w ∈ ({parent v hv hvr, v} : Finset ι) := by
        rw [← hβ]
        exact (γ.next_ssubset i).1 (hw ▸ Finset.mem_singleton_self w)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw_in
      rcases hw_in with rfl | rfl
      · exact ⟨v, hv, hvr, hα, hw⟩
      · exact absurd (hw.trans hα.symm) (γ.next_ne i)
    have halpha_sing : ∀ m : Fin (k + 2), ∃ w : ι, γ.alpha m = {w} := by
      intro m
      obtain ⟨v, _, _, hα0, _⟩ := hstep 0
      rw [Fin.castSucc_zero] at hα0
      have hcard : (γ.alpha m).card = 1 := by
        rw [γ.card_alpha_eq m, hα0, Finset.card_singleton]
      exact Finset.card_eq_one.mp hcard
    choose w hw using halpha_sing
    have hdec : ∀ i : Fin (k + 1), dist (w i.succ) < dist (w i.castSucc) := by
      intro i
      obtain ⟨v, hv, hvr, hα, hα'⟩ := hstep i
      have hw1 : w i.castSucc = v := Finset.singleton_injective ((hw i.castSucc).symm.trans hα)
      have hw2 : w i.succ = parent v hv hvr :=
        Finset.singleton_injective ((hw i.succ).symm.trans hα')
      rw [hw1, hw2]
      have := hparent_dist hv hvr
      omega
    have hlt_all : ∀ (m : ℕ) (hm : m < k + 2), 0 < m → dist (w ⟨m, hm⟩) < dist (w 0) := by
      intro m
      induction m with
      | zero => intro _ h; omega
      | succ m ih =>
        intro hm _
        let j : Fin (k + 1) := ⟨m, by omega⟩
        have h1 : dist (w j.succ) < dist (w j.castSucc) := hdec j
        by_cases hm0 : m = 0
        · subst hm0
          exact h1
        · exact lt_trans h1 (ih (by omega) (Nat.pos_of_ne_zero hm0))
    have hlast_lt : dist (w (Fin.last (k + 1))) < dist (w 0) :=
      hlt_all (k + 1) (Nat.lt_succ_self (k + 1)) (Nat.succ_pos k)
    have hweq : w (Fin.last (k + 1)) = w 0 :=
      Finset.singleton_injective
        ((hw (Fin.last (k + 1))).symm.trans
          (((DiscreteVectorField.VPath.isClosed_iff γ).mp hclosed).trans (hw 0)))
    rw [hweq] at hlast_lt
    exact lt_irrefl _ hlast_lt
  have hno_empty : ∀ σ, (∅, σ) ∉ V := by
    rintro σ ⟨v, _, _, h⟩
    exact (Finset.singleton_nonempty v).ne_empty (congrArg Prod.fst h).symm
  have hfinV : K.vertices.Finite := by
    have hinj : Set.InjOn (fun v : ι ↦ ({v} : Finset ι)) K.vertices :=
      fun _ _ _ _ h ↦ Finset.singleton_injective h
    exact Set.Finite.of_finite_image
      (hfin.subset (fun _ ⟨v, hv, h⟩ ↦ h ▸ mem_vertices.mp hv)) hinj
  have hfinE : {e : Finset ι | e ∈ K ∧ e.card = 2}.Finite :=
    hfin.subset fun _ h ↦ h.1
  let Vset : Finset ι := hfinV.toFinset
  let Eset : Finset (Finset ι) := hfinE.toFinset
  let Tset : Finset (Finset ι) :=
    (Vset.erase r).attach.image fun (x : {a : ι // a ∈ Vset.erase r}) ↦
      have hxV : x.val ∈ K.vertices := hfinV.mem_toFinset.mp (Finset.mem_of_mem_erase x.property)
      have hxr : x.val ≠ r := Finset.ne_of_mem_erase x.property
      ({parent x.val hxV hxr, x.val} : Finset ι)
  have hT_sub_E : Tset ⊆ Eset := by
    intro e he
    rw [Finset.mem_image] at he
    obtain ⟨x, _, rfl⟩ := he
    have hxV : x.val ∈ K.vertices := hfinV.mem_toFinset.mp (Finset.mem_of_mem_erase x.property)
    have hxr : x.val ≠ r := Finset.ne_of_mem_erase x.property
    rw [Set.Finite.mem_toFinset]
    exact ⟨hparent_edge hxV hxr, Finset.card_pair (hparent_ne hxV hxr)⟩
  have hT_card : Tset.card = Vset.card - 1 := by
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, Finset.card_erase_of_mem (hfinV.mem_toFinset.mpr hr)]
    · intro x y hxy
      have hxV : x.val ∈ K.vertices := hfinV.mem_toFinset.mp (Finset.mem_of_mem_erase x.property)
      have hxr : x.val ≠ r := Finset.ne_of_mem_erase x.property
      have hyV : y.val ∈ K.vertices := hfinV.mem_toFinset.mp (Finset.mem_of_mem_erase y.property)
      have hyr : y.val ≠ r := Finset.ne_of_mem_erase y.property
      exact Subtype.ext (hpair_inj hxV hxr hyV hyr hxy)
  have hr_card : 1 ≤ Vset.card := Finset.one_le_card.mpr ⟨r, hfinV.mem_toFinset.mpr hr⟩
  have hV_le_E : Vset.card - 1 ≤ Eset.card := hT_card ▸ Finset.card_le_card hT_sub_E
  have hV_nat : Nat.card K.vertices = Vset.card := by
    rw [Nat.card_coe_set_eq, ← hfinV.coe_toFinset, Set.ncard_coe_finset]
  have hE_nat : Nat.card {e : Finset ι // e ∈ K ∧ e.card = 2} = Eset.card := by
    have hE_iff : ∀ e : Finset ι, (e ∈ K ∧ e.card = 2) ↔ e ∈ Eset := fun e ↦
      (hfinE.mem_toFinset).symm
    rw [Nat.card_congr (Equiv.subtypeEquivRight hE_iff),
      Nat.card_eq_fintype_card, Fintype.card_coe]
  refine DiscreteVectorField.exists_homotopyEquiv_sphereBouquet hfin hgrad
    (Nat.card {e : Finset ι // e ∈ K ∧ e.card = 2} + 1 - Nat.card K.vertices) 1 ?_
  intro p
  rcases p with _ | _ | p
  · have hcrit0 : ∀ σ : Finset ι, (V.IsCritical σ ∧ σ.card = 1) ↔ σ = {r} := by
      intro σ
      simp only [DiscreteVectorField.isCritical_def, hno_empty, and_false, or_false,
        DiscreteVectorField.isPaired_def, DiscreteVectorField.isTail_def,
        DiscreteVectorField.isHead_def, not_or, not_exists]
      constructor
      · rintro ⟨⟨hσK, hnt, _⟩, hcard⟩
        obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
        have hv : v ∈ K.vertices := mem_vertices.mpr hσK
        by_contra hvr
        have hne_r : v ≠ r := fun h ↦ hvr (by rw [h])
        exact hnt {parent v hv hne_r, v} ⟨v, hv, hne_r, rfl⟩
      · rintro rfl
        refine ⟨⟨mem_vertices.mp hr, ?_, ?_⟩, Finset.card_singleton r⟩
        · rintro β ⟨v, _, hvr, h⟩
          exact hvr (Finset.singleton_injective (congrArg Prod.fst h).symm)
        · rintro α ⟨v, hv, hvr, h⟩
          have hc := congrArg Finset.card (congrArg Prod.snd h)
          rw [Finset.card_singleton, Finset.card_pair (hparent_ne hv hvr)] at hc
          omega
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcrit0)]
    simp
  · have hcrit1 : ∀ σ : Finset ι, (V.IsCritical σ ∧ σ.card = 2) ↔ σ ∈ Eset \ Tset := by
      intro σ
      simp only [Finset.mem_sdiff, Eset, Set.Finite.mem_toFinset,
        DiscreteVectorField.isCritical_def, hno_empty, and_false, or_false,
        DiscreteVectorField.isPaired_def, DiscreteVectorField.isTail_def,
        DiscreteVectorField.isHead_def, not_or, not_exists]
      constructor
      · rintro ⟨⟨hσK, _, hnh⟩, hcard⟩
        refine ⟨⟨hσK, hcard⟩, fun hT ↦ ?_⟩
        rw [Finset.mem_image] at hT
        obtain ⟨x, _, rfl⟩ := hT
        have hxV : x.val ∈ K.vertices := hfinV.mem_toFinset.mp (Finset.mem_of_mem_erase x.property)
        have hxr : x.val ≠ r := Finset.ne_of_mem_erase x.property
        exact hnh {x.val} ⟨x.val, hxV, hxr, rfl⟩
      · rintro ⟨⟨hσK, hcard⟩, hnotT⟩
        refine ⟨⟨hσK, ?_, ?_⟩, hcard⟩
        · rintro β ⟨v, _, _, h⟩
          have hc := congrArg Finset.card (congrArg Prod.fst h)
          rw [hcard, Finset.card_singleton] at hc
          omega
        · rintro α ⟨v, hv, hvr, h⟩
          apply hnotT
          rw [Finset.mem_image]
          refine ⟨⟨v, Finset.mem_erase.mpr ⟨hvr, hfinV.mem_toFinset.mpr hv⟩⟩,
            Finset.mem_attach _ _, (congrArg Prod.snd h).symm⟩
    rw [Nat.card_congr (Equiv.subtypeEquivRight hcrit1), Nat.card_eq_fintype_card,
      Fintype.card_coe, Finset.card_sdiff_of_subset hT_sub_E, hT_card, hE_nat, hV_nat]
    simp only [Nat.succ_ne_zero, ↓reduceIte, zero_add]
    omega
  · have : IsEmpty {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 3} :=
      ⟨fun ⟨σ, hcrit, hcard⟩ ↦ by
        have := hdim σ (DiscreteVectorField.mem_of_isCritical hcrit)
        omega⟩
    simp

end OneDimConnected

section DisjointUnion

private theorem mem_iSup_iff {ι : Type u} {κ : Type v}
    (K : κ → PreAbstractSimplicialComplex ι) {σ : Finset ι} :
    σ ∈ (⨆ i, K i) ↔ ∃ i, σ ∈ K i := by
  change σ ∈ ⋃ s ∈ Set.range K, s.faces ↔ _
  simp only [Set.mem_iUnion, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨i, rfl⟩, h⟩
    exact ⟨i, h⟩
  · rintro ⟨i, h⟩
    exact ⟨K i, ⟨i, rfl⟩, h⟩

private theorem eq_of_mem_of_disjoint_vertices {ι : Type u} {κ : Type v}
    {K : κ → PreAbstractSimplicialComplex ι}
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i).vertices (K j).vertices)
    {i j : κ} {σ : Finset ι} (hi : σ ∈ K i) (hj : σ ∈ K j) : i = j := by
  by_contra hne
  obtain ⟨v, hv⟩ := ((K i).isRelLowerSet_faces hi).1
  exact Set.disjoint_left.mp (hdisj i j hne) (mem_vertices_of_mem hi hv)
    (mem_vertices_of_mem hj hv)

private theorem sigma_realization_ext {ι : Type u} {κ : Type v}
    {K : κ → PreAbstractSimplicialComplex ι} {i j : κ}
    {x : (K i).Realization} {y : (K j).Realization}
    (hij : i = j) (hxy : x.val = y.val) :
    (⟨i, x⟩ : Σ k : κ, (K k).Realization) = ⟨j, y⟩ := by
  subst hij
  exact congrArg (Sigma.mk i) (Subtype.ext hxy)

/-- The geometric realization of a union of vertex-disjoint simplicial precomplexes is homeomorphic
to the topological disjoint union (sigma type) of their geometric realizations. -/
noncomputable def realizationISupHomeomorphSigma {ι : Type u} {κ : Type v}
    (K : κ → PreAbstractSimplicialComplex ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i).vertices (K j).vertices) :
    (⨆ i, K i).Realization ≃ₜ Σ i : κ, (K i).Realization where
  toFun x :=
    let i := Classical.choose ((mem_iSup_iff K).mp x.property)
    ⟨i, ⟨x.val, Classical.choose_spec ((mem_iSup_iff K).mp x.property)⟩⟩
  invFun p := ⟨p.2.val, (mem_iSup_iff K).mpr ⟨p.1, p.2.property⟩⟩
  left_inv x := Subtype.ext rfl
  right_inv p := by
    obtain ⟨i, x⟩ := p
    dsimp only
    have hj := Classical.choose_spec ((mem_iSup_iff K).mp ((mem_iSup_iff K).mpr ⟨i, x.property⟩))
    exact sigma_realization_ext (eq_of_mem_of_disjoint_vertices hdisj hj x.property) rfl
  continuous_toFun := by
    have htop : (⨆ i, K i) ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex := by
      rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
      exact _root_.le_top
    rw [AbstractSimplicialComplex.continuous_subtype_iff_faceInclusion htop]
    intro σ hσ
    obtain ⟨i, hσi⟩ := (mem_iSup_iff K).mp hσ
    have htopi : K i ≤ (⊤ : AbstractSimplicialComplex ι).toPreAbstractSimplicialComplex := by
      rw [AbstractSimplicialComplex.top_toPreAbstractSimplicialComplex]
      exact _root_.le_top
    have hcont : Continuous (fun y : AbstractSimplicialComplex.StandardSimplex σ ↦
        (⟨i, ⟨AbstractSimplicialComplex.faceInclusion ⊤ ⟨σ, htop hσ⟩ y,
          AbstractSimplicialComplex.support_faceInclusion_mem htopi hσi y⟩⟩ :
          Σ j : κ, (K j).Realization)) :=
      continuous_sigmaMk.comp
        ((AbstractSimplicialComplex.continuous_faceInclusion ⊤ ⟨σ, htop hσ⟩).subtype_mk _)
    refine hcont.congr fun y ↦ ?_
    dsimp only [Function.comp_apply]
    have hy_i := AbstractSimplicialComplex.support_faceInclusion_mem htopi hσi y
    have hy_j := Classical.choose_spec
      ((mem_iSup_iff K).mp (AbstractSimplicialComplex.support_faceInclusion_mem htop hσ y))
    exact sigma_realization_ext (eq_of_mem_of_disjoint_vertices hdisj hy_i hy_j) rfl
  continuous_invFun :=
    continuous_sigma_iff.mpr fun i ↦ continuous_subtypeVal.subtype_mk _

/-- Evaluation of the inverse of `realizationISupHomeomorphSigma`. -/
@[simp]
theorem realizationISupHomeomorphSigma_symm_apply {ι : Type u} {κ : Type v}
    (K : κ → PreAbstractSimplicialComplex ι)
    (hdisj : ∀ i j, i ≠ j → Disjoint (K i).vertices (K j).vertices)
    (i : κ) (x : (K i).Realization) :
    ((realizationISupHomeomorphSigma K hdisj).symm ⟨i, x⟩).val = x.val := by
  rfl

/-- The geometric realization of the union `K₁ ⊔ K₂` of two vertex-disjoint simplicial
precomplexes is homeomorphic to the disjoint sum `K₁.Realization ⊕ K₂.Realization`. -/
noncomputable def realizationSupHomeomorphSum {ι : Type u}
    {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hdisj : Disjoint K₁.vertices K₂.vertices) :
    (K₁ ⊔ K₂).Realization ≃ₜ K₁.Realization ⊕ K₂.Realization := by
  let f : Bool → PreAbstractSimplicialComplex ι := fun b ↦ if b then K₁ else K₂
  have hsup : K₁ ⊔ K₂ = ⨆ b : Bool, f b := by
    ext σ
    change σ ∈ K₁ ⊔ K₂ ↔ σ ∈ ⨆ b : Bool, f b
    rw [mem_iSup_iff]
    change σ ∈ K₁.faces ∪ K₂.faces ↔ _
    simp only [Set.mem_union, Bool.exists_bool, Bool.false_eq_true, ↓reduceIte, f]
    exact or_comm
  have hdisj' : ∀ b₁ b₂ : Bool, b₁ ≠ b₂ → Disjoint (f b₁).vertices (f b₂).vertices := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact absurd rfl hne
    · exact hdisj.symm
    · exact hdisj
    · exact absurd rfl hne
  let e₀ : (K₁ ⊔ K₂).Realization ≃ₜ (⨆ b : Bool, f b).Realization :=
    Homeomorph.setCongr (congrArg (fun P : PreAbstractSimplicialComplex ι ↦
      { x : AbstractSimplicialComplex.Realization (⊤ : AbstractSimplicialComplex ι) |
        x.val.support ∈ P }) hsup)
  let e₁ : (Σ b : Bool, (f b).Realization) ≃ₜ K₁.Realization ⊕ K₂.Realization :=
    { toFun := fun ⟨b, x⟩ ↦ match b, x with
        | true, x => Sum.inl x
        | false, x => Sum.inr x
      invFun := fun s ↦ match s with
        | Sum.inl x => ⟨true, x⟩
        | Sum.inr x => ⟨false, x⟩
      left_inv := fun ⟨b, x⟩ ↦ by cases b <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl
      continuous_toFun := continuous_sigma_iff.mpr fun b ↦ by
        cases b
        · exact continuous_inr
        · exact continuous_inl
      continuous_invFun := continuous_sum_dom.mpr
        ⟨continuous_sigmaMk (σ := fun b ↦ (f b).Realization) (i := true),
          continuous_sigmaMk (σ := fun b ↦ (f b).Realization) (i := false)⟩ }
  exact (e₀.trans (realizationISupHomeomorphSigma f hdisj')).trans e₁

/-- Evaluation of the inverse of `realizationSupHomeomorphSum` on the left summand. -/
@[simp]
theorem realizationSupHomeomorphSum_symm_inl {ι : Type u}
    {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hdisj : Disjoint K₁.vertices K₂.vertices) (x : K₁.Realization) :
    ((realizationSupHomeomorphSum hdisj).symm (Sum.inl x)).val = x.val := by
  rfl

/-- Evaluation of the inverse of `realizationSupHomeomorphSum` on the right summand. -/
@[simp]
theorem realizationSupHomeomorphSum_symm_inr {ι : Type u}
    {K₁ K₂ : PreAbstractSimplicialComplex ι}
    (hdisj : Disjoint K₁.vertices K₂.vertices) (x : K₂.Realization) :
    ((realizationSupHomeomorphSum hdisj).symm (Sum.inr x)).val = x.val := by
  rfl

end DisjointUnion

section SphereBouquetOne

/-- For every `d : ℕ`, the single-sphere bouquet `TopCat.sphereBouquet 1 d` is homeomorphic to
`TopCat.sphere.{u} d`. -/
theorem nonempty_homeomorph_sphere_of_sphereBouquet_one (d : ℕ) :
    Nonempty (TopCat.sphereBouquet 1 d ≃ₜ TopCat.sphere.{u} d) := by
  obtain ⟨e⟩ := Topology.CWComplex.nonempty_sphere_homeomorph_sphereBouquet_one d
  exact ⟨e.symm.trans Homeomorph.ulift.symm⟩

/-- For every `d : ℕ`, the single-sphere bouquet `TopCat.sphereBouquet 1 d` is homotopy equivalent
to `TopCat.sphere.{u} d`. -/
theorem nonempty_homotopyEquiv_sphere_of_sphereBouquet_one (d : ℕ) :
    Nonempty (TopCat.sphereBouquet 1 d ≃ₕ TopCat.sphere.{u} d) := by
  obtain ⟨e⟩ := nonempty_homeomorph_sphere_of_sphereBouquet_one.{u} d
  exact ⟨e.toHomotopyEquiv⟩

end SphereBouquetOne

end SimplicialHomotopyHelpers

/-! ### 3. Concrete non-degenerate witnesses -/

section Witnesses

/-- Concrete witness: the lexicographic discrete Morse matching on `triangleBoundary` has
critical simplices precisely `{0}` (dimension `0`) and `{1, 2}` (dimension `1`). -/
theorem DiscreteVectorField.lexMatching_triangleBoundary_isCritical_iff {σ : Finset (Fin 3)} :
    (DiscreteVectorField.lexMatching triangleBoundary).IsCritical σ ↔
      σ = {0} ∨ σ = {1, 2} := by
  rw [DiscreteVectorField.lexMatching_isCritical_iff]
  have h1 : ∀ τ : Finset (Fin 3), τ ∈ DiscreteVectorField.lexUnmatched triangleBoundary 1 ↔
      τ = {0} ∨ τ = {1, 2} := by
    intro τ
    rw [DiscreteVectorField.mem_lexUnmatched_succ triangleBoundary (by omega : 0 < 3)]
    simp only [DiscreteVectorField.mem_lexUnmatched_zero, mem_triangleBoundary_iff]
    revert τ
    decide
  have h2 : ∀ τ : Finset (Fin 3), τ ∈ DiscreteVectorField.lexUnmatched triangleBoundary 2 ↔
      τ = {0} ∨ τ = {1, 2} := by
    intro τ
    rw [DiscreteVectorField.mem_lexUnmatched_succ triangleBoundary (by omega : 1 < 3)]
    simp only [h1]
    revert τ
    decide
  rw [DiscreteVectorField.mem_lexUnmatched_succ triangleBoundary (by omega : 2 < 3)]
  simp only [h2]
  revert σ
  decide

/-- Concrete witness: combining `lexMatching_isGradient`, `exists_homotopyEquiv_sphereBouquet`,
and `nonempty_homotopyEquiv_sphere_of_sphereBouquet_one` proves
`triangleBoundary.Realization ≃ₕ TopCat.sphere 1`. -/
theorem DiscreteVectorField.lexMatching_triangleBoundary_homotopyEquiv_sphere :
    Nonempty (triangleBoundary.Realization ≃ₕ TopCat.sphere.{0} 1) := by
  classical
  have hbouq : Nonempty (triangleBoundary.Realization ≃ₕ TopCat.sphereBouquet 1 1) := by
    refine DiscreteVectorField.exists_homotopyEquiv_sphereBouquet (Set.toFinite _)
      (DiscreteVectorField.lexMatching_isGradient triangleBoundary) 1 1 ?_
    intro p
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have heq : Finset.univ.filter (fun σ : Finset (Fin 3) ↦
        (DiscreteVectorField.lexMatching triangleBoundary).IsCritical σ ∧ σ.card = p + 1) =
        if p = 0 then {{0}} else if p = 1 then {{1, 2}} else ∅ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        DiscreteVectorField.lexMatching_triangleBoundary_isCritical_iff]
      by_cases hp0 : p = 0
      · subst hp0
        simp only [zero_add, ↓reduceIte, Finset.mem_singleton]
        revert σ; decide
      · by_cases hp1 : p = 1
        · subst hp1
          simp only [Nat.reduceAdd, one_ne_zero, ↓reduceIte, Finset.mem_singleton]
          revert σ; decide
        · simp only [hp0, hp1, ↓reduceIte, Finset.notMem_empty, iff_false, not_and]
          rintro (rfl | rfl) <;> simp <;> omega
    rw [heq]
    by_cases hp0 : p = 0
    · subst hp0; simp
    · by_cases hp1 : p = 1
      · subst hp1; simp
      · simp [hp0, hp1]
  obtain ⟨e₁⟩ := hbouq
  obtain ⟨e₂⟩ := nonempty_homotopyEquiv_sphere_of_sphereBouquet_one.{0} 1
  exact ⟨e₁.trans e₂⟩

/-- A `4`-cycle with one diagonal (`K₄` minus the edge `{1, 3}`), viewed as a `1`-dimensional
simplicial precomplex on `Fin 4`. -/
def diamondGraph : PreAbstractSimplicialComplex (Fin 4) where
  faces := { σ | σ.Nonempty ∧ σ.card ≤ 2 ∧ σ ≠ {1, 3} }
  isRelLowerSet_faces := by
    rintro σ ⟨_, hcard, hne⟩
    refine ⟨‹_›, fun τ hτσ hτne ↦ ⟨hτne, (Finset.card_le_card hτσ).trans hcard, fun h13 ↦ ?_⟩⟩
    have hsub : ({1, 3} : Finset (Fin 4)) ⊆ σ := h13 ▸ hτσ
    have heq : ({1, 3} : Finset (Fin 4)) = σ :=
      Finset.eq_of_subset_of_card_le hsub (by simpa using hcard)
    exact hne heq.symm

/-- Membership characterization of faces of `diamondGraph`. -/
@[simp, grind =]
theorem mem_diamondGraph_iff {σ : Finset (Fin 4)} :
    σ ∈ diamondGraph ↔ σ.Nonempty ∧ σ.card ≤ 2 ∧ σ ≠ {1, 3} := Iff.rfl

/-- Concrete witness: `diamondGraph.Realization` is homotopy equivalent to the bouquet of two
circles `TopCat.sphereBouquet 2 1`. -/
theorem diamondGraph_homotopyEquiv_sphereBouquet :
    Nonempty (diamondGraph.Realization ≃ₕ TopCat.sphereBouquet 2 1) := by
  have hfin : diamondGraph.faces.Finite := Set.toFinite _
  have hdim : ∀ σ ∈ diamondGraph, σ.card ≤ 2 := fun _ h ↦ h.2.1
  have hne : diamondGraph.vertices.Nonempty := by
    refine ⟨0, ?_⟩
    rw [mem_vertices, mem_diamondGraph_iff]
    decide
  have h0 : ∀ x : Fin 4,
      Relation.ReflTransGen (fun a b ↦ ({a, b} : Finset (Fin 4)) ∈ diamondGraph) 0 x := by
    intro x
    fin_cases x
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.single (mem_diamondGraph_iff.mpr (by decide))
    · exact Relation.ReflTransGen.single (mem_diamondGraph_iff.mpr (by decide))
    · exact Relation.ReflTransGen.single (mem_diamondGraph_iff.mpr (by decide))
  have hsymm : ∀ a b : Fin 4, ({a, b} : Finset (Fin 4)) ∈ diamondGraph →
      ({b, a} : Finset (Fin 4)) ∈ diamondGraph := fun a b h ↦ by rwa [Finset.pair_comm]
  have h0_rev : ∀ u : Fin 4,
      Relation.ReflTransGen (fun a b ↦ ({a, b} : Finset (Fin 4)) ∈ diamondGraph) u 0 := by
    intro u
    have h := h0 u
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | @tail a b _ hab ih => exact Relation.ReflTransGen.head (hsymm a b hab) ih
  have hconn : ∀ u ∈ diamondGraph.vertices, ∀ v ∈ diamondGraph.vertices,
      Relation.ReflTransGen (fun x y ↦ ({x, y} : Finset (Fin 4)) ∈ diamondGraph) u v :=
    fun u _ v _ ↦ (h0_rev u).trans (h0 v)
  obtain ⟨e⟩ := exists_homotopyEquiv_sphereBouquet_of_oneDim_connected hfin hdim hne hconn
  have hV : Nat.card diamondGraph.vertices = 4 := by
    have huniv : diamondGraph.vertices = Set.univ := by
      ext v
      simp only [mem_vertices, mem_diamondGraph_iff, Set.mem_univ, iff_true]
      refine ⟨Finset.singleton_nonempty v, by simp, ?_⟩
      intro h
      have := congrArg Finset.card h
      simp at this
    rw [huniv, Nat.card_eq_fintype_card]
    simp
  have hE : Nat.card {e : Finset (Fin 4) // e ∈ diamondGraph ∧ e.card = 2} = 5 := by
    classical
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
    have hfilt : Finset.univ.filter (fun σ : Finset (Fin 4) ↦ σ ∈ diamondGraph ∧ σ.card = 2) =
        {{0, 1}, {0, 2}, {0, 3}, {1, 2}, {2, 3}} := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mem_diamondGraph_iff]
      revert σ
      decide
    rw [hfilt]
    decide
  rw [hE, hV] at e
  exact ⟨e⟩

end Witnesses

end PreAbstractSimplicialComplex
