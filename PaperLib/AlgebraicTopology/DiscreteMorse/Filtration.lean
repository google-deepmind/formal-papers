module

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import TauCeti.AlgebraicTopology.SimplicialComplex.ElementaryCollapse

import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Logic.Relation
import Mathlib.Tactic.FinCases

/-!
# Discrete Morse Filtrations and Elementary Collapses

Every gradient discrete vector field `V` on a finite abstract simplicial precomplex `K` partitions
the nonempty faces of `K` into singleton critical blocks `{σ}` and paired blocks `{α, β}` of the
unaugmented restriction `V.restrictNonempty`. Acyclicity of `V` guarantees that the strict face
inclusion relation between distinct blocks is acyclic and hence admits a topological ordering,
producing a finite subcomplex filtration `⊥ = K_0 ≤ K_1 ≤ ⋯ ≤ K_m = K` in which every step
either adjoins one critical simplex on top of all of its proper nonempty faces or extends by a
free pair `(α, β)` via an elementary collapse `K_{r+1} ↘ K_r`.

## Main declarations

- `PreAbstractSimplicialComplex.DiscreteVectorField.DiscreteMorseStep`: single step of a discrete
  Morse filtration (adjoining a critical simplex or performing a free-pair extension).
- `PreAbstractSimplicialComplex.DiscreteVectorField.DiscreteMorseStep.le`: monotonicity `K₀ ≤ K₁`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.not_isCritical_of_mem_restrictNonempty`:
  neither member of an unaugmented pair `(α, β) ∈ V.restrictNonempty` is critical in `V`.
- `PreAbstractSimplicialComplex.DiscreteVectorField.exists_filtration`: existence of a finite
  discrete Morse filtration from `⊥` to `K` for any gradient vector field on a finite precomplex.
- `DiscreteVectorField.not_exists_filtration_step_empty_triangleCyclic`: sharpness witness showing
  `triangleCyclic` admits no acyclic block ordering starting collapse at every pair.

## References

* Anupam Mondal, Pritam Chandra Pramanik, *A note on an application of discrete Morse theoretic
  techniques on the complex of disconnected graphs*, arXiv:2305.08086 (2023) (source licensed
  under CC BY 4.0).
-/

public section

namespace PreAbstractSimplicialComplex.DiscreteVectorField

open Finset

section Step

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- A single step in a discrete Morse filtration for `V` on `K`:
- `critical σ`: `Knext` adjoins a critical simplex `σ` of `V` whose every proper nonempty face
  already belongs to `Kprev`;
- `collapse α β`: `Knext` adjoins an unaugmented pair `(α, β) ∈ V.restrictNonempty` such that
  `Knext` elementarily collapses onto `Kprev`. -/
inductive DiscreteMorseStep (V : DiscreteVectorField K)
    (Kprev Knext : PreAbstractSimplicialComplex ι) : Prop
  | critical (σ : Finset ι) :
      V.IsCritical σ → σ ∉ Kprev →
      (∀ τ : Finset ι, τ.Nonempty → τ ⊂ σ → τ ∈ Kprev) →
      (∀ τ : Finset ι, τ ∈ Knext ↔ τ ∈ Kprev ∨ τ = σ) →
      DiscreteMorseStep V Kprev Knext
  | collapse (α β : Finset ι) :
      (α, β) ∈ V.restrictNonempty → ElementaryCollapsesTo Knext Kprev →
      (∀ τ : Finset ι, τ ∈ Knext ↔ τ ∈ Kprev ∨ τ = α ∨ τ = β) →
      DiscreteMorseStep V Kprev Knext

/-- Every discrete Morse filtration step is an inclusion `Kprev ≤ Knext`. -/
theorem DiscreteMorseStep.le {V : DiscreteVectorField K}
    {Kprev Knext : PreAbstractSimplicialComplex ι}
    (h : DiscreteMorseStep V Kprev Knext) : Kprev ≤ Knext := by
  rcases h with ⟨_, _, _, _, hmem⟩ | ⟨_, _, _, hcoll, _⟩
  · intro τ hτ
    exact (hmem τ).mpr (Or.inl hτ)
  · exact hcoll.le

/-- Neither simplex of an unaugmented pair `(α, β) ∈ V.restrictNonempty` is critical in `V`. -/
theorem not_isCritical_of_mem_restrictNonempty {V : DiscreteVectorField K} {α β : Finset ι}
    (h : (α, β) ∈ V.restrictNonempty) : ¬ V.IsCritical α ∧ ¬ V.IsCritical β := by
  obtain ⟨hmem, hαne⟩ := mem_restrictNonempty_iff.mp h
  have hβcard : 2 ≤ β.card := by
    have hpos : 0 < α.card := Finset.card_pos.mpr hαne
    rw [V.card_eq_succ hmem]
    omega
  refine ⟨?_, ?_⟩
  · intro hc
    rcases (isCritical_def.mp hc).2 with hnot | ⟨_, h0⟩
    · exact hnot (isPaired_def.mpr (Or.inl (isTail_def.mpr ⟨β, hmem⟩)))
    · exact fst_ne_snd_of_mem hmem h0 rfl
  · intro hc
    rcases (isCritical_def.mp hc).2 with hnot | ⟨hcard1, _⟩
    · exact hnot (isPaired_def.mpr (Or.inr (isHead_def.mpr ⟨α, hmem⟩)))
    · omega

end Step

/-! ### 1. Block partition and acyclicity of face dependencies -/

section FiltrationProof

variable {ι : Type*} {K : PreAbstractSimplicialComplex ι}

/-- Representative simplices of the block partition of `K` under `V`: nonempty faces of `K` that
are not heads of `V.restrictNonempty`. -/
private abbrev Block (V : DiscreteVectorField K) :=
  {b : Finset ι // b ∈ K ∧ ¬ V.restrictNonempty.IsHead b}

/-- The set of faces in the block represented by `b`: `{b}` if `b` is unpaired in
`V.restrictNonempty`, or `{b, β}` if `(b, β) ∈ V.restrictNonempty`. -/
private def blockSet (V : DiscreteVectorField K) (b : Finset ι) : Set (Finset ι) :=
  {τ | τ = b ∨ (b, τ) ∈ V.restrictNonempty}

private lemma mem_blockSet_self (V : DiscreteVectorField K) (b : Finset ι) :
    b ∈ blockSet V b :=
  Or.inl rfl

private lemma mem_of_mem_blockSet {V : DiscreteVectorField K} {b : Block V} {τ : Finset ι}
    (hτ : τ ∈ blockSet V b.val) : τ ∈ K := by
  rcases hτ with rfl | hpair
  · exact b.property.1
  · exact snd_mem (mem_restrictNonempty_iff.mp hpair).1

private lemma blockSet_disjoint {V : DiscreteVectorField K} {b₁ b₂ : Block V}
    (hne : b₁ ≠ b₂) {τ : Finset ι} (h₁ : τ ∈ blockSet V b₁.val) (h₂ : τ ∈ blockSet V b₂.val) :
    False := by
  rcases h₁ with rfl | hp₁
  · rcases h₂ with h₂ | hp₂
    · exact hne (Subtype.ext h₂)
    · exact b₁.property.2 (isHead_def.mpr ⟨b₂.val, hp₂⟩)
  · rcases h₂ with rfl | hp₂
    · exact b₂.property.2 (isHead_def.mpr ⟨b₁.val, hp₁⟩)
    · exact hne (Subtype.ext (fst_unique
        (mem_restrictNonempty_iff.mp hp₁).1 (mem_restrictNonempty_iff.mp hp₂).1))

private noncomputable def blockRep (V : DiscreteVectorField K) (τ : Finset ι)
    (hτ : τ ∈ K) : Block V := by
  classical
  exact if h : ∃ α, (α, τ) ∈ V.restrictNonempty then
    ⟨h.choose, fst_mem_of_mem_restrictNonempty h.choose_spec,
      fun hh ↦ not_isHead_of_isTail (isTail_def.mpr ⟨τ, h.choose_spec⟩) hh⟩
  else
    ⟨τ, hτ, fun hh ↦ h (isHead_def.mp hh)⟩

private lemma mem_blockSet_blockRep (V : DiscreteVectorField K) (τ : Finset ι) (hτ : τ ∈ K) :
    τ ∈ blockSet V (blockRep V τ hτ).val := by
  classical
  dsimp only [blockRep]
  split_ifs with h
  · exact Or.inr h.choose_spec
  · exact Or.inl rfl

private lemma blockRep_eq_of_mem {V : DiscreteVectorField K} {b : Block V} {τ : Finset ι}
    (hτ : τ ∈ K) (hb : τ ∈ blockSet V b.val) : blockRep V τ hτ = b := by
  by_contra hne
  exact blockSet_disjoint hne (mem_blockSet_blockRep V τ hτ) hb

/-- Strict dependency relation between distinct blocks: `b₁ ≺ b₂` when some simplex of `b₁` is a
proper face of some simplex of `b₂`. -/
private def blockRel (V : DiscreteVectorField K) (b₁ b₂ : Block V) : Prop :=
  b₁ ≠ b₂ ∧ ∃ τ₁ ∈ blockSet V b₁.val, ∃ τ₂ ∈ blockSet V b₂.val, τ₁ ⊂ τ₂

private lemma blockSet_card_diff_le_one {V : DiscreteVectorField K} {b : Block V}
    {ω τ : Finset ι} (hω : ω ∈ blockSet V b.val) (hτ : τ ∈ blockSet V b.val) :
    (ω.card : ℤ) - (τ.card : ℤ) ≤ 1 := by
  rcases hω with rfl | hpω <;> rcases hτ with rfl | hpτ
  · omega
  · have hcard := V.card_eq_succ (mem_restrictNonempty_iff.mp hpτ).1
    omega
  · have hcard := V.card_eq_succ (mem_restrictNonempty_iff.mp hpω).1
    omega
  · have hcard₁ := V.card_eq_succ (mem_restrictNonempty_iff.mp hpω).1
    have hcard₂ := V.card_eq_succ (mem_restrictNonempty_iff.mp hpτ).1
    omega

private lemma blockSet_card_diff_eq_one_imp {V : DiscreteVectorField K} {b : Block V}
    {ω τ : Finset ι} (hω : ω ∈ blockSet V b.val) (hτ : τ ∈ blockSet V b.val)
    (heq : (ω.card : ℤ) - (τ.card : ℤ) = 1) :
    τ = b.val ∧ (b.val, ω) ∈ V.restrictNonempty := by
  rcases hω with rfl | hpω <;> rcases hτ with rfl | hpτ
  · omega
  · have hcard := V.card_eq_succ (mem_restrictNonempty_iff.mp hpτ).1
    omega
  · exact ⟨rfl, hpω⟩
  · have hcard₁ := V.card_eq_succ (mem_restrictNonempty_iff.mp hpω).1
    have hcard₂ := V.card_eq_succ (mem_restrictNonempty_iff.mp hpτ).1
    omega

private lemma transGen_exists_fin_chain {α : Type*} {r : α → α → Prop} {a b : α}
    (h : Relation.TransGen r a b) :
    ∃ (n : ℕ) (f : Fin (n + 1) → α), 1 ≤ n ∧ f 0 = a ∧ f (Fin.last n) = b ∧
      ∀ i : Fin n, r (f i.castSucc) (f i.succ) := by
  induction h with
  | @single c hab =>
    refine ⟨1, fun i ↦ if i.val = 0 then a else c, le_rfl, rfl, by simp, fun i ↦ ?_⟩
    have hi0 : i = 0 := Fin.ext (by omega)
    subst hi0
    exact hab
  | @tail c b _ hcb ih =>
    obtain ⟨n, f, hn, rfl, rfl, hstep⟩ := ih
    refine ⟨n + 1, fun i ↦ if hlt : i.val < n + 1 then f ⟨i.val, hlt⟩ else b, by omega,
      by simp, by simp, fun i ↦ ?_⟩
    dsimp only
    by_cases hi : i.val < n
    · have h1 : i.castSucc.val < n + 1 := by simp; omega
      have h2 : i.succ.val < n + 1 := by simp; omega
      simp only [h1, ↓reduceDIte, h2]
      exact hstep ⟨i.val, hi⟩
    · have hieq : i.val = n := by omega
      have h1 : i.castSucc.val < n + 1 := by simp; omega
      have h2 : ¬ i.succ.val < n + 1 := by simp; omega
      simp only [h1, ↓reduceDIte, h2]
      have hlast : (⟨i.castSucc.val, h1⟩ : Fin (n + 1)) = Fin.last n :=
        Fin.ext (by simp [hieq])
      rw [hlast]
      exact hcb

private lemma irrefl_transGen_blockRel {V : DiscreteVectorField K} (hgrad : V.IsGradient) :
    Std.Irrefl (Relation.TransGen (blockRel V)) := by
  refine ⟨fun b₀ hcycle ↦ ?_⟩
  obtain ⟨n, f, hn, hf0, hfn, hstep⟩ := transGen_exists_fin_chain hcycle
  have hωτ : ∀ i : Fin n, ∃ τ ω : Finset ι,
      τ ∈ blockSet V (f i.castSucc).val ∧ ω ∈ blockSet V (f i.succ).val ∧ τ ⊂ ω := fun i ↦
    let ⟨τ, hτ, ω, hω, hss⟩ := (hstep i).2
    ⟨τ, ω, hτ, hω, hss⟩
  let τ : Fin n → Finset ι := fun i ↦ (hωτ i).choose
  let ω' : Fin n → Finset ι := fun i ↦ (hωτ i).choose_spec.choose
  have hτ_mem (i : Fin n) : τ i ∈ blockSet V (f i.castSucc).val :=
    (hωτ i).choose_spec.choose_spec.1
  have hω'_mem (i : Fin n) : ω' i ∈ blockSet V (f i.succ).val :=
    (hωτ i).choose_spec.choose_spec.2.1
  have hss_step (i : Fin n) : τ i ⊂ ω' i :=
    (hωτ i).choose_spec.choose_spec.2.2
  have h2 : 2 ≤ n := by
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    have h01 := (hstep 0).1
    have heq : f (0 : Fin 1).castSucc = f (0 : Fin 1).succ := hf0.trans hfn.symm
    exact h01 heq
  let prevIdx (i : Fin n) : Fin n := ⟨(i.val + n - 1) % n, Nat.mod_lt _ (by omega)⟩
  let nextIdx (j : Fin n) : Fin n := ⟨(j.val + 1) % n, Nat.mod_lt _ (by omega)⟩
  have hnext_prev (i : Fin n) : nextIdx (prevIdx i) = i := by
    ext
    simp only [nextIdx, prevIdx]
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hn1 : n - 1 < n := by omega
      have hsum : n - 1 + 1 = n := by omega
      rw [hi0, zero_add, Nat.mod_eq_of_lt hn1, hsum, Nat.mod_self]
    · have hm : (i.val + n - 1) % n = i.val - 1 := by
        have hsum : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hm]
      have hsum : i.val - 1 + 1 = i.val := by omega
      rw [hsum, Nat.mod_eq_of_lt i.isLt]
  have hprev_next (j : Fin n) : prevIdx (nextIdx j) = j := by
    ext
    simp only [prevIdx, nextIdx]
    by_cases hlast : j.val + 1 = n
    · rw [hlast, Nat.mod_self, zero_add, Nat.mod_eq_of_lt (by omega)]
      omega
    · have hm : (j.val + 1) % n = j.val + 1 := Nat.mod_eq_of_lt (by omega)
      rw [hm]
      have hsum : j.val + 1 + n - 1 = j.val + n := by omega
      rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt j.isLt]
  have hf_prev (i : Fin n) : f (prevIdx i).succ = f i.castSucc := by
    rcases Nat.eq_zero_or_pos i.val with hi0 | hipos
    · have hplast : (prevIdx i).succ = Fin.last n := by
        ext
        simp only [Fin.val_succ, Fin.val_last, prevIdx, hi0, zero_add]
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      have hicast : i.castSucc = 0 := by ext; simp [hi0]
      rw [hplast, hicast, hfn, hf0]
    · have hpsucc : (prevIdx i).succ = i.castSucc := by
        ext
        simp only [Fin.val_succ, Fin.val_castSucc, prevIdx]
        have hsum : i.val + n - 1 = (i.val - 1) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hpsucc]
  let ω (i : Fin n) : Finset ι := ω' (prevIdx i)
  have hω_mem (i : Fin n) : ω i ∈ blockSet V (f i.castSucc).val := by
    have hmem := hω'_mem (prevIdx i)
    rwa [hf_prev i] at hmem
  have hterm_ge (i : Fin n) :
      0 ≤ ((ω' i).card : ℤ) - (τ i).card + ((τ i).card - (ω i).card) := by
    have h1 : 1 ≤ ((ω' i).card : ℤ) - (τ i).card := by
      have := Finset.card_lt_card (hss_step i)
      omega
    have hle : ((ω i).card : ℤ) - (τ i).card ≤ 1 :=
      blockSet_card_diff_le_one (hω_mem i) (hτ_mem i)
    omega
  have hsum_eq_zero :
      ∑ i : Fin n, (((ω' i).card : ℤ) - (τ i).card + ((τ i).card - (ω i).card)) = 0 := by
    have hrew : ∀ i : Fin n,
        ((ω' i).card : ℤ) - (τ i).card + ((τ i).card - (ω i).card) =
          ((ω' i).card : ℤ) - ((ω' (prevIdx i)).card : ℤ) := fun i ↦ by
      dsimp only [ω]
      omega
    simp_rw [hrew, Finset.sum_sub_distrib]
    have hbij : ∑ i : Fin n, ((ω' (prevIdx i)).card : ℤ) = ∑ i : Fin n, ((ω' i).card : ℤ) :=
      Finset.sum_bij (fun i _ ↦ prevIdx i) (fun _ _ ↦ Finset.mem_univ _)
        (fun a _ b _ hab ↦ by simpa [hnext_prev] using congrArg nextIdx hab)
        (fun b _ ↦ ⟨nextIdx b, Finset.mem_univ _, hprev_next b⟩) (fun _ _ ↦ rfl)
    rw [hbij, sub_self]
  have hsum_ind : ∀ s : Finset (Fin n), ∀ g : Fin n → ℤ, (∀ j ∈ s, 0 ≤ g j) →
      0 ≤ ∑ j ∈ s, g j ∧ (∑ j ∈ s, g j = 0 → ∀ j ∈ s, g j = 0) := by
    intro s g hg
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s has ih =>
      obtain ⟨hs0, ih0⟩ := ih (fun x hx ↦ hg x (Finset.mem_insert_of_mem hx))
      have ha : 0 ≤ g a := hg a (Finset.mem_insert_self a s)
      rw [Finset.sum_insert has]
      refine ⟨by omega, fun hsum j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hjs
      · omega
      · exact ih0 (by omega) j hjs
  have hterm_zero : ∀ i : Fin n,
      ((ω' i).card : ℤ) - (τ i).card + ((τ i).card - (ω i).card) = 0 := fun i ↦
    (hsum_ind Finset.univ _ (fun j _ ↦ hterm_ge j)).2 hsum_eq_zero i (Finset.mem_univ i)
  have hpair_all : ∀ i : Fin n,
      τ i = (f i.castSucc).val ∧ ((f i.castSucc).val, ω i) ∈ V.restrictNonempty ∧
        (ω' i).card = (τ i).card + 1 := by
    intro i
    have hz := hterm_zero i
    have h1 : 1 ≤ ((ω' i).card : ℤ) - (τ i).card := by
      have := Finset.card_lt_card (hss_step i)
      omega
    have hle : ((ω i).card : ℤ) - (τ i).card ≤ 1 :=
      blockSet_card_diff_le_one (hω_mem i) (hτ_mem i)
    have hdiff1 : ((ω i).card : ℤ) - (τ i).card = 1 := by omega
    have hdiff2 : ((ω' i).card : ℤ) - (τ i).card = 1 := by omega
    obtain ⟨hτeq, hpair⟩ := blockSet_card_diff_eq_one_imp (hω_mem i) (hτ_mem i) hdiff1
    refine ⟨hτeq, hpair, by omega⟩
  let revIdx (j : ℕ) : Fin n := ⟨(n - (j % n)) % n, Nat.mod_lt _ (by omega)⟩
  have hrevIdx_succ (j : Fin ((n - 1) + 1)) :
      prevIdx (revIdx j.val) = revIdx (j.val + 1) := by
    ext
    simp only [prevIdx, revIdx]
    have hj : j.val < n := by omega
    rw [Nat.mod_eq_of_lt hj]
    rcases Nat.eq_zero_or_pos j.val with hj0 | hjpos
    · have h1mod : 1 % n = 1 := Nat.mod_eq_of_lt (by omega)
      have hn1 : n - 1 < n := by omega
      rw [hj0, Nat.sub_zero, Nat.mod_self, zero_add, zero_add, h1mod, Nat.mod_eq_of_lt hn1]
    · have hj1 : j.val + 1 ≤ n := by omega
      rcases eq_or_lt_of_le hj1 with hjn | hjlt
      · rw [hjn, Nat.mod_self, Nat.sub_zero, Nat.mod_self]
        have h1 : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
        rw [h1]
        have h2 : n - j.val + n - 1 = n := by omega
        rw [h2, Nat.mod_self]
      · rw [Nat.mod_eq_of_lt hjlt]
        have h1 : (n - j.val) % n = n - j.val := Nat.mod_eq_of_lt (by omega)
        have h2 : (n - (j.val + 1)) % n = n - (j.val + 1) := Nat.mod_eq_of_lt (by omega)
        rw [h1, h2]
        have hsum : n - j.val + n - 1 = (n - (j.val + 1)) + n := by omega
        rw [hsum, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
  let α : Fin ((n - 1) + 2) → Finset ι := fun j ↦ (f (revIdx j.val).castSucc).val
  let β : Fin ((n - 1) + 1) → Finset ι := fun j ↦ ω (revIdx j.val)
  have hα_eq (j : Fin ((n - 1) + 2)) : α j = τ (revIdx j.val) :=
    (hpair_all (revIdx j.val)).1.symm
  have hβ_eq (j : Fin ((n - 1) + 1)) : β j = ω' (revIdx j.succ.val) := by
    dsimp only [β, ω]
    rw [Fin.val_succ, hrevIdx_succ j]
  have hγ_paired (j : Fin ((n - 1) + 1)) : (α j.castSucc, β j) ∈ V.restrictNonempty :=
    (hpair_all (revIdx j.val)).2.1
  have hγ_ssubset (j : Fin ((n - 1) + 1)) : α j.succ ⊂ β j := by
    rw [hα_eq j.succ, hβ_eq j]
    exact hss_step (revIdx j.succ.val)
  have hγ_card (j : Fin ((n - 1) + 1)) : (α j.succ).card = (α j.castSucc).card := by
    have h1 : (ω (revIdx j.val)).card = (α j.castSucc).card + 1 :=
      V.card_eq_succ (mem_restrictNonempty_iff.mp (hγ_paired j)).1
    have h2 : (β j).card = (α j.succ).card + 1 := by
      rw [hβ_eq j, hα_eq j.succ]
      exact (hpair_all (revIdx j.succ.val)).2.2
    dsimp only [β] at h2
    omega
  have hγ_ne (j : Fin ((n - 1) + 1)) : α j.succ ≠ α j.castSucc := by
    intro heq
    have hne := (hstep (revIdx j.succ.val)).1
    have h1 : f (revIdx j.succ.val).castSucc = f (revIdx j.val).castSucc := Subtype.ext heq
    have h2 : f (revIdx j.succ.val).succ = f (revIdx j.val).castSucc := by
      rw [Fin.val_succ, ← hrevIdx_succ j, hf_prev]
    exact hne (h1.trans h2.symm)
  let γ : V.restrictNonempty.VPath (n - 1) :=
    { alpha := α
      beta := β
      paired := hγ_paired
      next_ssubset := hγ_ssubset
      next_card := hγ_card
      next_ne := hγ_ne }
  have hclosed : γ.IsClosed := by
    rw [VPath.isClosed_iff]
    dsimp only [γ, α]
    have hlast : (Fin.last ((n - 1) + 1)).val = n := by simp; omega
    have hrev_last : revIdx (Fin.last ((n - 1) + 1)).val = revIdx (0 : Fin ((n - 1) + 2)).val := by
      ext
      simp only [revIdx, hlast, Fin.val_zero, Nat.zero_mod, Nat.sub_zero, Nat.mod_self]
    rw [hrev_last]
  exact (isGradient_def V.restrictNonempty).mp (isGradient_restrictNonempty_iff.mpr hgrad)
    (n - 1) γ hclosed

private lemma exists_topological_order {B : Type*} [Finite B] (r : B → B → Prop)
    (hirr : Std.Irrefl (Relation.TransGen r)) :
    ∃ (m : ℕ) (g : Fin m ≃ B), ∀ i j : Fin m, r (g i) (g j) → i < j := by
  classical
  let _ : Fintype B := Fintype.ofFinite B
  have haux : ∀ s : ℕ, ∀ S : Finset B, S.card = s →
      ∃ g : Fin s ≃ S, ∀ i j : Fin s, Relation.TransGen r (g i).val (g j).val → i < j := by
    intro s
    induction s with
    | zero =>
      intro S hS
      have hSe : S = ∅ := Finset.card_eq_zero.mp hS
      subst hSe
      exact ⟨Equiv.equivOfIsEmpty (Fin 0) ↥(∅ : Finset B), fun i ↦ Fin.elim0 i⟩
    | succ k ih =>
      intro S hS
      have hSne : (S : Set B).Nonempty := Finset.card_pos.mp (by omega)
      have hwf : WellFounded (fun a b : B ↦ Relation.TransGen r b a) :=
        Finite.wellFounded_of_trans_of_irrefl _
      obtain ⟨u, huS, humax⟩ := hwf.has_min (S : Set B) hSne
      have hcard_er : (S.erase u).card = k := by
        rw [Finset.card_erase_of_mem huS, hS]
        omega
      obtain ⟨g', hg'⟩ := ih (S.erase u) hcard_er
      let toFun : Fin (k + 1) → S := fun i ↦
        i.lastCases ⟨u, huS⟩ (fun j ↦ ⟨(g' j).val, Finset.erase_subset u S (g' j).property⟩)
      have hinj : Function.Injective toFun := by
        intro a b hab
        rcases eq_or_ne a (Fin.last k) with rfl | ha
        · rcases eq_or_ne b (Fin.last k) with rfl | hb
          · rfl
          · have hltb : b.val < k := by
              have hle := b.isLt
              have hne : b.val ≠ k := fun h ↦ hb (Fin.ext h)
              omega
            let b' : Fin k := ⟨b.val, hltb⟩
            have hbe : b = b'.castSucc := Fin.ext rfl
            rw [hbe] at hab
            simp only [toFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have heq : u = (g' b').val := congrArg (fun x : S ↦ x.val) hab
            exact absurd heq.symm (Finset.mem_erase.mp (g' b').property).1
        · have hlta : a.val < k := by
            have hle := a.isLt
            have hne : a.val ≠ k := fun h ↦ ha (Fin.ext h)
            omega
          let a' : Fin k := ⟨a.val, hlta⟩
          have hae : a = a'.castSucc := Fin.ext rfl
          rcases eq_or_ne b (Fin.last k) with rfl | hb
          · rw [hae] at hab
            simp only [toFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hab
            have heq : (g' a').val = u := congrArg (fun x : S ↦ x.val) hab
            exact absurd heq (Finset.mem_erase.mp (g' a').property).1
          · have hltb : b.val < k := by
              have hle := b.isLt
              have hne : b.val ≠ k := fun h ↦ hb (Fin.ext h)
              omega
            let b' : Fin k := ⟨b.val, hltb⟩
            have hbe : b = b'.castSucc := Fin.ext rfl
            rw [hae, hbe] at hab ⊢
            simp only [toFun, Fin.lastCases_castSucc] at hab
            have hsub : g' a' = g' b' := Subtype.ext (congrArg (fun x : S ↦ x.val) hab)
            rw [g'.injective hsub]
      have hbij : Function.Bijective toFun :=
        (Fintype.bijective_iff_injective_and_card toFun).mpr
          ⟨hinj, by rw [Fintype.card_fin, Fintype.card_coe, hS]⟩
      refine ⟨Equiv.ofBijective toFun hbij, fun i j hij ↦ ?_⟩
      simp only [Equiv.ofBijective_apply] at hij
      rcases eq_or_ne i (Fin.last k) with rfl | hi
      · rcases eq_or_ne j (Fin.last k) with rfl | hj
        · simp only [toFun, Fin.lastCases_last] at hij
          exact absurd hij (hirr.irrefl u)
        · have hltj : j.val < k := by
            have hle := j.isLt
            have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            omega
          let j' : Fin k := ⟨j.val, hltj⟩
          have hje : j = j'.castSucc := Fin.ext rfl
          rw [hje] at hij
          simp only [toFun, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact absurd hij (humax (g' j').val (Finset.erase_subset u S (g' j').property))
      · have hlti : i.val < k := by
          have hle := i.isLt
          have hne : i.val ≠ k := fun h ↦ hi (Fin.ext h)
          omega
        let i' : Fin k := ⟨i.val, hlti⟩
        have hie : i = i'.castSucc := Fin.ext rfl
        rcases eq_or_ne j (Fin.last k) with rfl | hj
        · rw [hie]
          exact Fin.castSucc_lt_last i'
        · have hltj : j.val < k := by
            have hle := j.isLt
            have hne : j.val ≠ k := fun h ↦ hj (Fin.ext h)
            omega
          let j' : Fin k := ⟨j.val, hltj⟩
          have hje : j = j'.castSucc := Fin.ext rfl
          rw [hie, hje] at hij ⊢
          simp only [toFun, Fin.lastCases_castSucc] at hij
          exact Fin.castSucc_lt_castSucc_iff.mpr (hg' i' j' hij)
  obtain ⟨g, hg⟩ := haux (Fintype.card B) Finset.univ Finset.card_univ
  exact ⟨Fintype.card B, g.trans (Equiv.subtypeUnivEquiv Finset.mem_univ),
    fun i j hij ↦ hg i j (.single hij)⟩

/-- **Discrete Morse filtration theorem**: for any gradient discrete vector field `V` on a finite
simplicial precomplex `K`, there exists a finite filtration `⊥ = F 0 ≤ F 1 ≤ ⋯ ≤ F m = K` by
subcomplexes such that each step `F i.castSucc ≤ F i.succ` is a `DiscreteMorseStep V` (either
adjoining one critical simplex on top of all its proper nonempty faces, or extending by a free pair
of `V.restrictNonempty`). -/
theorem exists_filtration {V : DiscreteVectorField K} (hfin : K.faces.Finite)
    (hgrad : V.IsGradient) :
    ∃ (m : ℕ) (F : Fin (m + 1) → PreAbstractSimplicialComplex ι),
      F 0 = ⊥ ∧ F (Fin.last m) = K ∧
      (∀ i : Fin m, DiscreteMorseStep V (F i.castSucc) (F i.succ)) := by
  classical
  have : Finite K.faces := hfin.to_subtype
  have : Finite (Block V) :=
    Finite.of_injective (fun b : Block V ↦ (⟨b.val, b.property.1⟩ : K.faces))
      fun (b₁ b₂ : Block V) h ↦ Subtype.ext (congrArg (fun x : K.faces ↦ x.val) h)
  obtain ⟨m, g, hg⟩ := exists_topological_order (blockRel V) (irrefl_transGen_blockRel hgrad)
  let F : Fin (m + 1) → PreAbstractSimplicialComplex ι := fun t ↦
    { faces := {τ : Finset ι | ∃ hτ : τ ∈ K, ∃ j : Fin m,
        j.val < t.val ∧ τ ∈ blockSet V (g j).val}
      isRelLowerSet_faces := by
        rintro τ ⟨hτK, j, hj, hτb⟩
        refine ⟨(K.isRelLowerSet_faces hτK).1, fun σ hστ hσne ↦ ?_⟩
        have hσK : σ ∈ K := (K.isRelLowerSet_faces hτK).2 hστ hσne
        let bσ := blockRep V σ hσK
        let jσ := g.symm bσ
        have hbσ : σ ∈ blockSet V (g jσ).val := by
          simpa [jσ] using mem_blockSet_blockRep V σ hσK
        refine ⟨hσK, jσ, ?_, hbσ⟩
        by_cases heq : jσ = j
        · rwa [heq]
        · have hne : g jσ ≠ g j := fun h ↦ heq (g.injective h)
          have hss : σ ⊂ τ := by
            refine Finset.ssubset_iff_subset_ne.mpr ⟨hστ, fun hst ↦ ?_⟩
            subst hst
            exact blockSet_disjoint hne hbσ hτb
          have hrel : blockRel V (g jσ) (g j) := ⟨hne, σ, hbσ, τ, hτb, hss⟩
          exact lt_trans (hg jσ j hrel) hj }
  refine ⟨m, F, ?_, ?_, fun i ↦ ?_⟩
  · ext τ
    change (∃ hτ : τ ∈ K, ∃ j : Fin m, j.val < 0 ∧ τ ∈ blockSet V (g j).val) ↔ False
    simp
  · ext τ
    change (∃ hτ : τ ∈ K, ∃ j : Fin m, j.val < m ∧ τ ∈ blockSet V (g j).val) ↔ τ ∈ K
    constructor
    · rintro ⟨hτK, -⟩
      exact hτK
    · intro hτK
      refine ⟨hτK, g.symm (blockRep V τ hτK), (g.symm _).isLt, ?_⟩
      simpa using mem_blockSet_blockRep V τ hτK
  · have hmem_succ (τ : Finset ι) :
        τ ∈ F i.succ ↔ τ ∈ F i.castSucc ∨ τ ∈ blockSet V (g i).val := by
      change (∃ hτ : τ ∈ K, ∃ j : Fin m, j.val < i.val + 1 ∧ τ ∈ blockSet V (g j).val) ↔
        (∃ hτ : τ ∈ K, ∃ j : Fin m, j.val < i.val ∧ τ ∈ blockSet V (g j).val) ∨
          τ ∈ blockSet V (g i).val
      constructor
      · rintro ⟨hτK, j, hjlt, hτb⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hjlt with hj | hjeq
        · exact Or.inl ⟨hτK, j, hj, hτb⟩
        · have hji : j = i := Fin.ext hjeq
          subst hji
          exact Or.inr hτb
      · rintro (⟨hτK, j, hj, hτb⟩ | hτb)
        · exact ⟨hτK, j, by omega, hτb⟩
        · exact ⟨mem_of_mem_blockSet hτb, i, Nat.lt_succ_self i.val, hτb⟩
    by_cases htail : V.restrictNonempty.IsTail (g i).val
    · obtain ⟨β, hβ⟩ := isTail_def.mp htail
      obtain ⟨hβmem, hαne⟩ := mem_restrictNonempty_iff.mp hβ
      have hnot_mem_prev (τ : Finset ι) (hτb : τ ∈ blockSet V (g i).val) :
          τ ∉ F i.castSucc := by
        rintro ⟨_, j, hjlt, hτj⟩
        have hij : i ≠ j := fun h ↦ by subst h; exact (lt_irrefl _ hjlt)
        exact blockSet_disjoint (fun h ↦ hij (g.injective h)) hτb hτj
      have hmem_iff (τ : Finset ι) :
          τ ∈ F i.succ ↔ τ ∈ F i.castSucc ∨ τ = (g i).val ∨ τ = β := by
        rw [hmem_succ]
        refine or_congr_right ⟨fun h ↦ ?_, fun h ↦ ?_⟩
        · rcases h with rfl | hp
          · exact Or.inl rfl
          · exact Or.inr (snd_unique (mem_restrictNonempty_iff.mp hp).1 hβmem)
        · rcases h with rfl | rfl
          · exact Or.inl rfl
          · exact Or.inr hβ
      have hfree : IsFreePair (F i.succ) (g i).val β :=
        { lower_mem := (hmem_iff (g i).val).mpr (Or.inr (Or.inl rfl))
          upper_mem := (hmem_iff β).mpr (Or.inr (Or.inr rfl))
          lower_ssubset_upper := V.ssubset_of_mem hβmem
          eq_lower_or_eq_upper := by
            intro ω hω hsub
            rcases (hmem_succ ω).mp hω with ⟨hωK, j, hjlt, hωj⟩ | hωi
            · exfalso
              have hne : g i ≠ g j := fun h ↦ by
                have := g.injective h
                subst this
                exact lt_irrefl _ hjlt
              by_cases heq : (g i).val = ω
              · rw [← heq] at hωj
                exact blockSet_disjoint hne (mem_blockSet_self V (g i).val) hωj
              · have hsub' : (g i).val ⊂ ω := Finset.ssubset_iff_subset_ne.mpr ⟨hsub, heq⟩
                have hrel : blockRel V (g i) (g j) :=
                  ⟨hne, (g i).val, mem_blockSet_self V (g i).val, ω, hωj, hsub'⟩
                exact absurd (lt_trans (hg i j hrel) hjlt) (lt_irrefl _)
            · rcases hωi with rfl | hp
              · exact Or.inl rfl
              · exact Or.inr (snd_unique (mem_restrictNonempty_iff.mp hp).1 hβmem) }
      have hdel : F i.castSucc = deletion (F i.succ) (g i).val := by
        ext ω
        change ω ∈ F i.castSucc ↔ ω ∈ deletion (F i.succ) (g i).val
        rw [mem_deletion, mem_deletion_of_isFreePair _ hfree, hmem_iff]
        constructor
        · intro hω
          refine ⟨Or.inl hω, ?_, ?_⟩
          · rintro rfl
            exact hnot_mem_prev _ (Or.inl rfl) hω
          · rintro rfl
            exact hnot_mem_prev _ (Or.inr hβ) hω
        · rintro ⟨hω | rfl | rfl, h1, h2⟩
          · exact hω
          · exact absurd rfl h1
          · exact absurd rfl h2
      exact DiscreteMorseStep.collapse (g i).val β hβ
        (ElementaryCollapsesTo.of_isFreePair hfree hdel) hmem_iff
    · have hblock_eq : ∀ τ : Finset ι, τ ∈ blockSet V (g i).val ↔ τ = (g i).val := by
        intro τ
        constructor
        · rintro (rfl | hp)
          · rfl
          · exact absurd (isTail_def.mpr ⟨τ, hp⟩) htail
        · rintro rfl
          exact Or.inl rfl
      have hcrit : V.IsCritical (g i).val := by
        rw [← isCritical_restrictNonempty_iff]
        refine isCritical_of_not_isPaired (g i).property.1 ?_
        rw [isPaired_def]
        rintro (ht | hh)
        · exact htail ht
        · exact (g i).property.2 hh
      have hnotmem : (g i).val ∉ F i.castSucc := by
        rintro ⟨_, j, hjlt, hmem⟩
        have hne : g i ≠ g j := fun h ↦ by
          have := g.injective h
          subst this
          exact lt_irrefl _ hjlt
        exact blockSet_disjoint hne (mem_blockSet_self V (g i).val) hmem
      have hfaces : ∀ τ : Finset ι, τ.Nonempty → τ ⊂ (g i).val → τ ∈ F i.castSucc := by
        intro τ hτne hτss
        have hτK : τ ∈ K := (K.isRelLowerSet_faces (g i).property.1).2 hτss.subset hτne
        let bτ := blockRep V τ hτK
        let jτ := g.symm bτ
        have hbτ : τ ∈ blockSet V (g jτ).val := by
          simpa [jτ] using mem_blockSet_blockRep V τ hτK
        have hne : g jτ ≠ g i := by
          intro h
          have hmem' : τ ∈ blockSet V (g i).val := h ▸ hbτ
          rw [hblock_eq] at hmem'
          exact hτss.ne hmem'
        have hrel : blockRel V (g jτ) (g i) :=
          ⟨hne, τ, hbτ, (g i).val, mem_blockSet_self V (g i).val, hτss⟩
        exact ⟨hτK, jτ, hg jτ i hrel, hbτ⟩
      have hmem_iff (τ : Finset ι) : τ ∈ F i.succ ↔ τ ∈ F i.castSucc ∨ τ = (g i).val := by
        rw [hmem_succ, hblock_eq]
      exact DiscreteMorseStep.critical (g i).val hcrit hnotmem hfaces hmem_iff

end FiltrationProof

/-! ### 2. Sharpness witness for non-gradient fields -/

section Sharpness

/-- **Sharpness witness**: the cyclic vector field `triangleCyclic` on `triangleBoundary` admits no
discrete Morse filtration (in fact, no subcomplex of `triangleBoundary` can terminate with a
`DiscreteMorseStep` reaching `triangleBoundary` from below). -/
theorem not_exists_filtration_step_empty_triangleCyclic :
    ¬ ∃ (m : ℕ) (F : Fin (m + 1) → PreAbstractSimplicialComplex (Fin 3)),
      F 0 = ⊥ ∧ F (Fin.last m) = triangleBoundary ∧
      (∀ i : Fin m, DiscreteMorseStep DiscreteVectorField.triangleCyclic
        (F i.castSucc) (F i.succ)) := by
  rintro ⟨m, F, h0, hm, hstep⟩
  rcases Nat.eq_zero_or_pos m with rfl | hmpos
  · have hmem : ({0} : Finset (Fin 3)) ∈ triangleBoundary :=
      mem_triangleBoundary_iff.mpr (by decide)
    rw [← hm, show (Fin.last 0 : Fin 1) = 0 from rfl, h0] at hmem
    exact hmem
  · let ilast : Fin m := ⟨m - 1, by omega⟩
    have hilast_succ : ilast.succ = Fin.last m := by
      ext
      simp only [Fin.val_succ, Fin.val_last, ilast]
      omega
    have hlast := hstep ilast
    rw [hilast_succ, hm] at hlast
    rcases hlast with ⟨σ, hcrit, hnot, hfaces, hmem⟩ | ⟨α, β, hpair, hcoll, hmem⟩
    · have hnotpaired : ¬ DiscreteVectorField.triangleCyclic.IsPaired σ := by
        rcases (DiscreteVectorField.isCritical_def.mp hcrit).2 with hnotp | ⟨_, h0p⟩
        · exact hnotp
        · simp only [DiscreteVectorField.mem_triangleCyclic_iff, Prod.mk.injEq] at h0p
          rcases h0p with ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩ <;> exact absurd h (by decide)
      have hmemσ : σ ∈ triangleBoundary := mem_of_isCritical hcrit
      obtain ⟨hne, hss⟩ := mem_triangleBoundary_iff.mp hmemσ
      rw [DiscreteVectorField.isPaired_def, DiscreteVectorField.isTail_def,
        DiscreteVectorField.isHead_def] at hnotpaired
      simp only [DiscreteVectorField.mem_triangleCyclic_iff, Prod.mk.injEq] at hnotpaired
      by_cases h0s : (0 : Fin 3) ∈ σ <;> by_cases h1s : (1 : Fin 3) ∈ σ <;>
        by_cases h2s : (2 : Fin 3) ∈ σ
      · exact hss.ne (by ext x; fin_cases x <;> simp [h0s, h1s, h2s])
      · have hσ : σ = {0, 1} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inr ⟨{0}, Or.inl ⟨rfl, hσ⟩⟩)
      · have hσ : σ = {0, 2} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inr ⟨{2}, Or.inr (Or.inr ⟨rfl, hσ⟩)⟩)
      · have hσ : σ = {0} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inl ⟨{0, 1}, Or.inl ⟨hσ, rfl⟩⟩)
      · have hσ : σ = {1, 2} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inr ⟨{1}, Or.inr (Or.inl ⟨rfl, hσ⟩)⟩)
      · have hσ : σ = {1} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inl ⟨{1, 2}, Or.inr (Or.inl ⟨hσ, rfl⟩)⟩)
      · have hσ : σ = {2} := by ext x; fin_cases x <;> simp [h0s, h1s, h2s]
        exact hnotpaired (Or.inl ⟨{0, 2}, Or.inr (Or.inr ⟨hσ, rfl⟩)⟩)
      · exact hne.ne_empty (by ext x; fin_cases x <;> simp [h0s, h1s, h2s])
    · obtain ⟨σ, τ, hfree, _, _⟩ := hcoll.exists_pair
      have hcard_lt : σ.card < τ.card := Finset.card_lt_card hfree.lower_ssubset_upper
      have hτ_le : τ.card ≤ 2 := by
        have hlt := Finset.card_lt_card (mem_triangleBoundary_iff.mp hfree.upper_mem).2
        simp only [Finset.card_univ, Fintype.card_fin] at hlt
        omega
      have hσ_pos : 0 < σ.card :=
        Finset.card_pos.mpr (mem_triangleBoundary_iff.mp hfree.lower_mem).1
      have hσ_card : σ.card = 1 := by omega
      obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hσ_card
      fin_cases v
      · have h01 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 1})
        have h02 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({0} : Finset (Fin 3)) ⊆ {0, 2})
        rcases h01 with h | h <;> rcases h02 with h' | h'
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h' (by decide)
        · exact absurd (h.trans h'.symm) (by decide)
      · have h01 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({1} : Finset (Fin 3)) ⊆ {0, 1})
        have h12 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({1} : Finset (Fin 3)) ⊆ {1, 2})
        rcases h01 with h | h <;> rcases h12 with h' | h'
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h' (by decide)
        · exact absurd (h.trans h'.symm) (by decide)
      · have h02 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({2} : Finset (Fin 3)) ⊆ {0, 2})
        have h12 := hfree.eq_lower_or_eq_upper (mem_triangleBoundary_iff.mpr (by decide))
          (by decide : ({2} : Finset (Fin 3)) ⊆ {1, 2})
        rcases h02 with h | h <;> rcases h12 with h' | h'
        · exact absurd h (by decide)
        · exact absurd h (by decide)
        · exact absurd h' (by decide)
        · exact absurd (h.trans h'.symm) (by decide)

end Sharpness

end PreAbstractSimplicialComplex.DiscreteVectorField
