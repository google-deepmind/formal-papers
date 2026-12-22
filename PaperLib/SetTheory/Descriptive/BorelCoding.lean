module

public import PaperLib.SetTheory.Descriptive.UniversalProjective

/-!
# Well-Founded Borel Code Trees and Universal $\boldsymbol{\Pi}^1_1$ Borel Coding

This module formalizes well-founded Borel code trees in Baire space $\mathcal{N} = (\mathbb{N} \to
\mathbb{N})$ and the universal $\boldsymbol{\Pi}^1_1$ coding of Borel subsets in second-countable
spaces:
1. Well-founded Borel code trees (`Descriptive.BorelCodeChild`, `Descriptive.borelCodeSet`) on
   `List ℕ`, their characterization via absence of infinite internal paths
   (`Descriptive.borelCodePathFrom`), and the $\boldsymbol{\Pi}^1_1$ complexity of the Borel code
   set $D$.
2. Recursive evaluation of Borel codes (`Descriptive.borelCodeEval`,
   `Descriptive.borelCodeSection`), code combination (`Descriptive.combineBorelCode`), and
   surjectivity of $d \mapsto W_d$ onto the Borel $\sigma$-algebra of any second-countable Borel
   space $X$.
3. Local truth-table witnesses (`Descriptive.IsBorelCodeWitness`,
   `Descriptive.canonicalBorelCodeWitness`), the $\boldsymbol{\Sigma}^1_1$ and
   $\boldsymbol{\Pi}^1_1$ decoding relations $W^+, W^- \subseteq (\mathbb{N} \to \mathbb{N}) \times
   X$ (`Descriptive.borelCodeSigma11`, `Descriptive.borelCodePi11`), their agreement on $D \times
   X$, and bundled universal $\boldsymbol{\Pi}^1_1$ Borel codings (`Descriptive.BorelCoding`,
   `Descriptive.canonicalBorelCoding`).

## Main declarations

- `Descriptive.BorelCodeChild`, `Descriptive.borelCodeSet`, `Descriptive.borelCodePathFrom`,
  `Descriptive.mem_borelCodeSet_iff_forall_not_exists_path`,
  `Descriptive.isProjectivePi_one_borelCodeSet`: well-founded Borel code trees and
  $\boldsymbol{\Pi}^1_1$ complexity of $D$.
- `Descriptive.combineBorelCode`, `Descriptive.borelCodeEval`, `Descriptive.borelCodeSection`,
  `Descriptive.measurableSet_borelCodeSection`,
  `Descriptive.exists_borelCodeSet_borelCodeSection_eq`,
  `Descriptive.range_borelCodeSection_eq_measurableSet`: recursive Borel code evaluation and
  surjectivity onto the Borel $\sigma$-algebra.
- `Descriptive.IsBorelCodeWitness`, `Descriptive.canonicalBorelCodeWitness`,
  `Descriptive.borelCodeSigma11`, `Descriptive.borelCodePi11`,
  `Descriptive.isProjectiveSigma_one_borelCodeSigma11`,
  `Descriptive.isProjectivePi_one_borelCodePi11`, `Descriptive.BorelCoding`,
  `Descriptive.canonicalBorelCoding`, `Descriptive.nonempty_borelCoding`: universal
  $\boldsymbol{\Pi}^1_1$ coding of Borel sets.
-/

@[expose] public section

namespace Descriptive

section BorelCodeTrees

open Set

/-- Continuity of the evaluation map $(d, k) \mapsto d(k)$ on
$(\mathbb{N} \to \mathbb{N}) \times \mathbb{N} \to \mathbb{N}$. -/
lemma continuous_eval_nat : Continuous (fun p : (ℕ → ℕ) × ℕ ↦ p.1 p.2) := by
  rw [continuous_def]
  intro S _
  have heq : (fun p : (ℕ → ℕ) × ℕ ↦ p.1 p.2) ⁻¹' S =
      ⋃ k : ℕ, ({d : ℕ → ℕ | d k ∈ S} ×ˢ ({k} : Set ℕ)) := by
    ext ⟨d, k⟩
    simp
  rw [heq]
  refine isOpen_iUnion fun k ↦ IsOpen.prod ?_ (isOpen_discrete ({k} : Set ℕ))
  exact (isOpen_discrete S).preimage (continuous_apply k : Continuous fun d : ℕ → ℕ ↦ d k)

/-- The child relation $v \prec_d u$ on finite sequences $u, v \in \mathrm{List}\;\mathbb{N}$
associated with a code $d : \mathbb{N} \to \mathbb{N}$: $v$ is a child of $u$ if and only if
$d(\mathrm{encode}(u)) = 0$ and $v = u \mathbin{+\!+} [i]$ for some $i \in \mathbb{N}$. -/
def BorelCodeChild (d : ℕ → ℕ) (v u : List ℕ) : Prop :=
  d (Encodable.encode u) = 0 ∧ ∃ i : ℕ, v = u ++ [i]

/-- Definitional equality unfolding `BorelCodeChild`. -/
lemma borelCodeChild_def (d : ℕ → ℕ) (v u : List ℕ) :
    BorelCodeChild d v u = (d (Encodable.encode u) = 0 ∧ ∃ i : ℕ, v = u ++ [i]) := rfl

/-- Unfolding equivalence for `BorelCodeChild`. -/
@[simp, grind =]
lemma borelCodeChild_iff {d : ℕ → ℕ} {v u : List ℕ} :
    BorelCodeChild d v u ↔ d (Encodable.encode u) = 0 ∧ ∃ i : ℕ, v = u ++ [i] :=
  Iff.rfl

/-- The set $D \subseteq \mathbb{N} \to \mathbb{N}$ of Borel codes (`borelCodeSet`), consisting of
all sequences $d : \mathbb{N} \to \mathbb{N}$ whose child relation `BorelCodeChild d` is
well-founded on $\mathrm{List}\;\mathbb{N}$. -/
def borelCodeSet : Set (ℕ → ℕ) :=
  {d : ℕ → ℕ | WellFounded (BorelCodeChild d)}

/-- Definitional equality unfolding `borelCodeSet`. -/
lemma borelCodeSet_def :
    borelCodeSet = {d : ℕ → ℕ | WellFounded (BorelCodeChild d)} := rfl

/-- Membership in `borelCodeSet` is well-foundedness of `BorelCodeChild d`. -/
@[simp, grind =]
lemma mem_borelCodeSet_iff {d : ℕ → ℕ} :
    d ∈ borelCodeSet ↔ WellFounded (BorelCodeChild d) :=
  Iff.rfl

/-- The path in $\mathrm{List}\;\mathbb{N}$ starting at $u$ and following the branching sequence
$\alpha : \mathbb{N} \to \mathbb{N}$ at each step. -/
def borelCodePathFrom (u : List ℕ) (α : ℕ → ℕ) : ℕ → List ℕ
  | 0 => u
  | n + 1 => borelCodePathFrom u α n ++ [α n]

/-- At depth $0$, `borelCodePathFrom u α 0` is the starting node `u`. -/
@[simp, grind =]
lemma borelCodePathFrom_zero (u : List ℕ) (α : ℕ → ℕ) : borelCodePathFrom u α 0 = u := rfl

/-- At depth $n + 1$, `borelCodePathFrom u α (n + 1)` appends `α n` to `borelCodePathFrom u α n`. -/
@[simp, grind =]
lemma borelCodePathFrom_succ (u : List ℕ) (α : ℕ → ℕ) (n : ℕ) :
    borelCodePathFrom u α (n + 1) = borelCodePathFrom u α n ++ [α n] := rfl

/-- For every fixed starting node $u \in \mathrm{List}\;\mathbb{N}$ and depth $n \in \mathbb{N}$,
the map $\alpha \mapsto \mathrm{encode}(\mathrm{borelCodePathFrom}\;u\;\alpha\;n)$ is continuous on
$\mathbb{N} \to \mathbb{N}$. -/
lemma continuous_encode_borelCodePathFrom (u : List ℕ) (n : ℕ) :
    Continuous (fun α : ℕ → ℕ ↦ Encodable.encode (borelCodePathFrom u α n)) := by
  induction n with
  | zero =>
    dsimp only [borelCodePathFrom_zero]
    exact continuous_const
  | succ m ih =>
    let G : ℕ × ℕ → ℕ := fun p ↦
      match Encodable.decode (α := List ℕ) p.1 with
      | some v => Encodable.encode (v ++ [p.2])
      | none => 0
    have hG_cont : Continuous G := continuous_of_discreteTopology
    have hcoord : Continuous
        (fun α : ℕ → ℕ ↦ (Encodable.encode (borelCodePathFrom u α m), α m)) :=
      ih.prodMk (continuous_apply m)
    have h_eq : (fun α : ℕ → ℕ ↦ Encodable.encode (borelCodePathFrom u α (m + 1))) =
        fun α ↦ G (Encodable.encode (borelCodePathFrom u α m), α m) := by
      ext α
      simp [G]
    rw [h_eq]
    exact hG_cont.comp hcoord

/-- Shifting the starting node of `borelCodePathFrom` by one step along $\alpha(0)$. -/
lemma borelCodePathFrom_succ_eq (u : List ℕ) (α : ℕ → ℕ) (n : ℕ) :
    borelCodePathFrom u α (n + 1) =
      borelCodePathFrom (u ++ [α 0]) (fun k ↦ α (k + 1)) n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [borelCodePathFrom_succ, ih, borelCodePathFrom_succ]

/-- Characterization of `borelCodeSet` by absence of infinite internal paths from any starting node
$u \in \mathrm{List}\;\mathbb{N}$. -/
lemma mem_borelCodeSet_iff_forall_not_exists_path {d : ℕ → ℕ} :
    d ∈ borelCodeSet ↔
      ∀ u : List ℕ, ¬ ∃ α : ℕ → ℕ, ∀ n : ℕ,
        d (Encodable.encode (borelCodePathFrom u α n)) = 0 := by
  rw [mem_borelCodeSet_iff]
  constructor
  · intro hwf u
    induction u using hwf.induction with
    | h u ih =>
      rintro ⟨α, hα⟩
      have h0 : d (Encodable.encode u) = 0 := hα 0
      exact ih (u ++ [α 0]) ⟨h0, α 0, rfl⟩
        ⟨fun k ↦ α (k + 1), fun n ↦ by rw [← borelCodePathFrom_succ_eq]; exact hα (n + 1)⟩
  · intro h
    refine ⟨fun u ↦ ?_⟩
    by_contra hnotAcc
    classical
    have hstep : ∀ v : List ℕ, ¬ Acc (BorelCodeChild d) v →
        d (Encodable.encode v) = 0 ∧ ∃ i : ℕ, ¬ Acc (BorelCodeChild d) (v ++ [i]) := by
      intro v hv
      by_contra h_all
      apply hv
      refine Acc.intro v fun w hw ↦ ?_
      rcases hw with ⟨h0, i, rfl⟩
      by_contra hw'
      exact h_all ⟨h0, i, hw'⟩
    let nextIdx (v : List ℕ) : ℕ :=
      if hex : ∃ i : ℕ, ¬ Acc (BorelCodeChild d) (v ++ [i]) then hex.choose else 0
    let α : ℕ → ℕ := fun n ↦ nextIdx (Nat.rec u (fun _ v ↦ v ++ [nextIdx v]) n)
    have hseq_eq : ∀ n : ℕ,
        (Nat.rec u (fun _ v ↦ v ++ [nextIdx v]) n : List ℕ) = borelCodePathFrom u α n := by
      intro n
      induction n with
      | zero => rfl
      | succ m ih => exact congr_arg (· ++ [α m]) ih
    have hseq_notAcc : ∀ n : ℕ, ¬ Acc (BorelCodeChild d) (borelCodePathFrom u α n) := by
      intro n
      induction n with
      | zero => exact hnotAcc
      | succ m ih =>
        obtain ⟨_, hex⟩ := hstep (borelCodePathFrom u α m) ih
        have hchoose : α m = hex.choose := by
          dsimp only [α]
          rw [hseq_eq m]
          simp [nextIdx, hex]
        rw [borelCodePathFrom_succ, hchoose]
        exact hex.choose_spec
    exact h u ⟨α, fun n ↦ (hstep (borelCodePathFrom u α n) (hseq_notAcc n)).1⟩

/-- The set $D$ of Borel codes (`borelCodeSet`) belongs to
$\boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$. -/
theorem isProjectivePi_one_borelCodeSet : IsProjectivePi 1 borelCodeSet := by
  have heq : borelCodeSet =
      ⋂ u : List ℕ,
        (Prod.fst '' (⋂ n : ℕ,
          {p : (ℕ → ℕ) × (ℕ → ℕ) |
            p.1 (Encodable.encode (borelCodePathFrom u p.2 n)) = 0}))ᶜ := by
    ext d
    rw [mem_borelCodeSet_iff_forall_not_exists_path]
    simp
  rw [heq]
  refine IsProjectivePi.iInter fun u ↦ ?_
  rw [isProjectivePi_compl_iff, isProjectiveSigma_one_iff]
  refine ⟨⋂ n : ℕ,
    {p : (ℕ → ℕ) × (ℕ → ℕ) | p.1 (Encodable.encode (borelCodePathFrom u p.2 n)) = 0}, ?_, rfl⟩
  refine isClosed_iInter fun n ↦ ?_
  have hcont : Continuous (fun p : (ℕ → ℕ) × (ℕ → ℕ) ↦
      p.1 (Encodable.encode (borelCodePathFrom u p.2 n))) :=
    continuous_eval_nat.comp
      (continuous_fst.prodMk
        ((continuous_encode_borelCodePathFrom u n).comp continuous_snd))
  exact (isClosed_discrete ({0} : Set ℕ)).preimage hcont

/-- Combining a sequence $f : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ of Borel codes into a
single Borel code whose root has label $0$ and whose $i$-th subtree is $f(i)$. -/
def combineBorelCode (f : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  match Encodable.decode (α := List ℕ) n with
  | some [] => 0
  | some (i :: v) => f i (Encodable.encode v)
  | none => 1

/-- Definitional equality unfolding `combineBorelCode`. -/
lemma combineBorelCode_def (f : ℕ → ℕ → ℕ) (n : ℕ) :
    combineBorelCode f n =
      match Encodable.decode (α := List ℕ) n with
      | some [] => 0
      | some (i :: v) => f i (Encodable.encode v)
      | none => 1 := rfl

/-- Evaluating `combineBorelCode` at index $0$ returns $0$. -/
@[simp, grind =]
lemma combineBorelCode_zero (f : ℕ → ℕ → ℕ) :
    combineBorelCode f 0 = 0 := by
  have h : (0 : ℕ) = Encodable.encode ([] : List ℕ) := by simp
  rw [h]
  simp [combineBorelCode]

/-- Evaluating `combineBorelCode` at the code of the empty node `[]` returns $0$. -/
@[grind =]
lemma combineBorelCode_encode_nil (f : ℕ → ℕ → ℕ) :
    combineBorelCode f (Encodable.encode ([] : List ℕ)) = 0 := by simp [combineBorelCode]

/-- Evaluating `combineBorelCode` at `Nat.pair i m + 1` when `m` decodes to `v` returns
`f i (Encodable.encode v)`. -/
@[simp, grind =]
lemma combineBorelCode_pair_succ (f : ℕ → ℕ → ℕ) (i : ℕ) (v : List ℕ) :
    combineBorelCode f (Nat.pair i (Encodable.encode v) + 1) = f i (Encodable.encode v) := by
  have h : Nat.pair i (Encodable.encode v) + 1 = Encodable.encode (i :: v) := by simp
  rw [h]
  simp [combineBorelCode]

/-- Evaluating `combineBorelCode` at the code of a child node `i :: v` delegates to `f i` at `v`. -/
@[grind =]
lemma combineBorelCode_encode_cons (f : ℕ → ℕ → ℕ) (i : ℕ) (v : List ℕ) :
    combineBorelCode f (Encodable.encode (i :: v)) = f i (Encodable.encode v) := by
  simp [combineBorelCode]

/-- If $f(i) \in \mathrm{borelCodeSet}$ for every $i \in \mathbb{N}$, then
$\mathrm{combineBorelCode}\;f \in \mathrm{borelCodeSet}$. -/
lemma combineBorelCode_mem_borelCodeSet {f : ℕ → ℕ → ℕ} (hf : ∀ i, f i ∈ borelCodeSet) :
    combineBorelCode f ∈ borelCodeSet := by
  have hacc_cons : ∀ (i : ℕ) (v : List ℕ), Acc (BorelCodeChild (combineBorelCode f)) (i :: v) := by
    intro i v
    have hwf : WellFounded (BorelCodeChild (f i)) := hf i
    induction v using hwf.induction with
    | h v ih =>
      refine Acc.intro (i :: v) fun w hw ↦ ?_
      rcases hw with ⟨h0, j, rfl⟩
      rw [combineBorelCode_encode_cons] at h0
      exact ih (v ++ [j]) ⟨h0, j, rfl⟩
  rw [mem_borelCodeSet_iff]
  refine ⟨fun u ↦ ?_⟩
  cases u with
  | nil =>
    refine Acc.intro [] fun w hw ↦ ?_
    rcases hw with ⟨_, i, rfl⟩
    exact hacc_cons i []
  | cons i v => exact hacc_cons i v

end BorelCodeTrees

section BorelCodeEvaluationDefs

open Set

/- Borel coding on $X$ takes place in universe `u` so that projections along
$\mathbb{N} \to \mathbb{N}$ remain in the same universe. -/
universe u

/-- Recursive evaluation of a Borel code $d : \mathbb{N} \to \mathbb{N}$ at a tree node
$u \in \mathrm{List}\;\mathbb{N}$. When `BorelCodeChild d` is well-founded, internal nodes
($d(\mathrm{encode}(u)) = 0$) evaluate to $\bigcup_{i \in \mathbb{N}} W_{d, u \mathbin{+\!+} [i]}^c$
and terminal nodes ($d(\mathrm{encode}(u)) = k + 1$) evaluate to the $k$-th basic open set
`countableBasisEnum X k`. -/
noncomputable def borelCodeEval (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) (u : List ℕ) : Set X := by
  classical
  exact if hd : WellFounded (BorelCodeChild d) then
    hd.fix
      (fun v ih ↦
        if h0 : d (Encodable.encode v) = 0 then
          ⋃ i : ℕ, (ih (v ++ [i]) ⟨h0, i, rfl⟩)ᶜ
        else
          countableBasisEnum X (d (Encodable.encode v) - 1))
      u
  else ∅

/-- Definitional equality unfolding `borelCodeEval`. -/
lemma borelCodeEval_def (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) (u : List ℕ) :
    borelCodeEval X d u = by
      classical
      exact if hd : WellFounded (BorelCodeChild d) then
        hd.fix
          (fun v ih ↦
            if h0 : d (Encodable.encode v) = 0 then
              ⋃ i : ℕ, (ih (v ++ [i]) ⟨h0, i, rfl⟩)ᶜ
            else
              countableBasisEnum X (d (Encodable.encode v) - 1))
          u
      else ∅ := rfl

/-- The Borel subset $W_d \subseteq X$ coded by $d : \mathbb{N} \to \mathbb{N}$, defined by
evaluating `borelCodeEval X d` at the root node `[]`. -/
noncomputable def borelCodeSection (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) : Set X :=
  borelCodeEval X d []

/-- Definitional equality unfolding `borelCodeSection`. -/
lemma borelCodeSection_def (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) : borelCodeSection X d = borelCodeEval X d [] := rfl

/-- Local evaluation consistency predicate for a truth-table witness $w : \mathbb{N} \to \mathbb{N}$
of a Borel code $d : \mathbb{N} \to \mathbb{N}$ at a point $x \in X$. -/
def IsBorelCodeWitness (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) (x : X) (w : ℕ → ℕ) : Prop :=
  ∀ u : List ℕ,
    (d (Encodable.encode u) = 0 →
      (w (Encodable.encode u) ≠ 0 ↔ ∃ i : ℕ, w (Encodable.encode (u ++ [i])) = 0)) ∧
    (d (Encodable.encode u) ≠ 0 →
      (w (Encodable.encode u) ≠ 0 ↔ x ∈ countableBasisEnum X (d (Encodable.encode u) - 1)))

/-- Definitional equality unfolding `IsBorelCodeWitness`. -/
lemma isBorelCodeWitness_def (X : Type u) [TopologicalSpace X] [SecondCountableTopology X]
    (d : ℕ → ℕ) (x : X) (w : ℕ → ℕ) :
    IsBorelCodeWitness X d x w =
      ∀ u : List ℕ,
        (d (Encodable.encode u) = 0 →
          (w (Encodable.encode u) ≠ 0 ↔ ∃ i : ℕ, w (Encodable.encode (u ++ [i])) = 0)) ∧
        (d (Encodable.encode u) ≠ 0 →
          (w (Encodable.encode u) ≠ 0 ↔
            x ∈ countableBasisEnum X (d (Encodable.encode u) - 1))) := rfl

/-- Canonical truth-table witness for a Borel code $d$ at $x \in X$. -/
noncomputable def canonicalBorelCodeWitness (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] (d : ℕ → ℕ) (x : X) (n : ℕ) : ℕ := by
  classical
  exact match Encodable.decode (α := List ℕ) n with
  | some u => if x ∈ borelCodeEval X d u then 1 else 0
  | none => 0

/-- Definitional equality unfolding `canonicalBorelCodeWitness`. -/
lemma canonicalBorelCodeWitness_def (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] (d : ℕ → ℕ) (x : X) (n : ℕ) :
    canonicalBorelCodeWitness X d x n = by
      classical
      exact match Encodable.decode (α := List ℕ) n with
      | some u => if x ∈ borelCodeEval X d u then 1 else 0
      | none => 0 := rfl

/-- The $\boldsymbol{\Sigma}^1_1$ evaluation relation $W^+ \subseteq (\mathbb{N} \to \mathbb{N})
\times X$ for Borel codes. -/
def borelCodeSigma11 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    Set ((ℕ → ℕ) × X) :=
  {p : (ℕ → ℕ) × X |
    ∃ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w ∧ w (Encodable.encode ([] : List ℕ)) ≠ 0}

/-- Definitional equality unfolding `borelCodeSigma11`. -/
lemma borelCodeSigma11_def (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    borelCodeSigma11 X =
      {p : (ℕ → ℕ) × X |
        ∃ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w ∧ w (Encodable.encode ([] : List ℕ)) ≠ 0} :=
  rfl

/-- The $\boldsymbol{\Pi}^1_1$ evaluation relation $W^- \subseteq (\mathbb{N} \to \mathbb{N})
\times X$ for Borel codes. -/
def borelCodePi11 (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    Set ((ℕ → ℕ) × X) :=
  {p : (ℕ → ℕ) × X |
    ∀ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w → w (Encodable.encode ([] : List ℕ)) ≠ 0}

/-- Definitional equality unfolding `borelCodePi11`. -/
lemma borelCodePi11_def (X : Type u) [TopologicalSpace X] [SecondCountableTopology X] :
    borelCodePi11 X =
      {p : (ℕ → ℕ) × X |
        ∀ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w → w (Encodable.encode ([] : List ℕ)) ≠ 0} :=
  rfl

end BorelCodeEvaluationDefs

section UniversalBorelCoding

open Set

/- Borel coding on $X$ takes place in universe `u` so that projections along
$\mathbb{N} \to \mathbb{N}$ remain in the same universe. -/
universe u

variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]

/-- Unfolding `borelCodeEval` at an internal node $u$ ($d(\mathrm{encode}(u)) = 0$) for a valid
Borel code $d \in \mathrm{borelCodeSet}$. -/
lemma borelCodeEval_eq_of_zero {d : ℕ → ℕ} (hd : d ∈ borelCodeSet) {u : List ℕ}
    (h0 : d (Encodable.encode u) = 0) :
    borelCodeEval X d u = ⋃ i : ℕ, (borelCodeEval X d (u ++ [i]))ᶜ := by
  have hwf : WellFounded (BorelCodeChild d) := hd
  simp only [borelCodeEval, hwf, ↓reduceDIte]
  rw [hwf.fix_eq]
  simp only [h0, ↓reduceDIte]

/-- Unfolding `borelCodeEval` at a terminal node $u$ ($d(\mathrm{encode}(u)) \ne 0$) for a valid
Borel code $d \in \mathrm{borelCodeSet}$. -/
lemma borelCodeEval_eq_of_ne_zero {d : ℕ → ℕ} (hd : d ∈ borelCodeSet) {u : List ℕ}
    (hne : d (Encodable.encode u) ≠ 0) :
    borelCodeEval X d u = countableBasisEnum X (d (Encodable.encode u) - 1) := by
  have hwf : WellFounded (BorelCodeChild d) := hd
  simp only [borelCodeEval, hwf, ↓reduceDIte]
  rw [hwf.fix_eq]
  simp only [hne, ↓reduceDIte]

/-- Outside `borelCodeSet`, `borelCodeEval X d u` evaluates to `∅`. -/
lemma borelCodeEval_eq_empty_of_notMem {d : ℕ → ℕ} (hd : d ∉ borelCodeSet) (u : List ℕ) :
    borelCodeEval X d u = ∅ := by
  have hwf : ¬ WellFounded (BorelCodeChild d) := hd
  simp [borelCodeEval, hwf]

/-- For every valid Borel code $d \in \mathrm{borelCodeSet}$ and every node
$u \in \mathrm{List}\;\mathbb{N}$, `borelCodeEval X d u` is Borel measurable. -/
lemma measurableSet_borelCodeEval [MeasurableSpace X] [BorelSpace X] {d : ℕ → ℕ}
    (hd : d ∈ borelCodeSet) (u : List ℕ) :
    MeasurableSet (borelCodeEval X d u) := by
  have hwf : WellFounded (BorelCodeChild d) := hd
  induction u using hwf.induction with
  | h u ih =>
    by_cases h0 : d (Encodable.encode u) = 0
    · rw [borelCodeEval_eq_of_zero hd h0]
      exact MeasurableSet.iUnion fun i ↦ (ih (u ++ [i]) ⟨h0, i, rfl⟩).compl
    · rw [borelCodeEval_eq_of_ne_zero hd h0]
      exact (isOpen_countableBasisEnum _).measurableSet

/-- For every Borel code $d \in \mathrm{borelCodeSet}$, the decoded section
$W_d = \mathrm{borelCodeSection}\;X\;d$ is a Borel subset of $X$. -/
theorem measurableSet_borelCodeSection [MeasurableSpace X] [BorelSpace X] {d : ℕ → ℕ}
    (hd : d ∈ borelCodeSet) :
    MeasurableSet (borelCodeSection X d) :=
  measurableSet_borelCodeEval hd []

/-- Evaluating `combineBorelCode f` at a non-root node `i :: v` agrees with evaluating `f i` at
`v`. -/
lemma borelCodeEval_combineBorelCode_cons {f : ℕ → ℕ → ℕ} (hf : ∀ i, f i ∈ borelCodeSet)
    (i : ℕ) (v : List ℕ) :
    borelCodeEval X (combineBorelCode f) (i :: v) = borelCodeEval X (f i) v := by
  have hcomb : combineBorelCode f ∈ borelCodeSet := combineBorelCode_mem_borelCodeSet hf
  have hwf : WellFounded (BorelCodeChild (f i)) := hf i
  induction v using hwf.induction with
  | h v ih =>
    by_cases h0 : f i (Encodable.encode v) = 0
    · have h0' : combineBorelCode f (Encodable.encode (i :: v)) = 0 := by
        rw [combineBorelCode_encode_cons]
        exact h0
      rw [borelCodeEval_eq_of_zero hcomb h0', borelCodeEval_eq_of_zero (hf i) h0]
      exact iUnion_congr fun j ↦ congr_arg compl (ih (v ++ [j]) ⟨h0, j, rfl⟩)
    · have h0' : combineBorelCode f (Encodable.encode (i :: v)) ≠ 0 := by
        rw [combineBorelCode_encode_cons]
        exact h0
      rw [borelCodeEval_eq_of_ne_zero hcomb h0', borelCodeEval_eq_of_ne_zero (hf i) h0,
        combineBorelCode_encode_cons]

/-- The decoded section of `combineBorelCode f` is the countable union of the complements of the
decoded sections of $f(i)$. -/
lemma borelCodeSection_combineBorelCode {f : ℕ → ℕ → ℕ} (hf : ∀ i, f i ∈ borelCodeSet) :
    borelCodeSection X (combineBorelCode f) = ⋃ i : ℕ, (borelCodeSection X (f i))ᶜ := by
  have hcomb : combineBorelCode f ∈ borelCodeSet := combineBorelCode_mem_borelCodeSet hf
  dsimp [borelCodeSection]
  rw [borelCodeEval_eq_of_zero hcomb (combineBorelCode_encode_nil f)]
  exact iUnion_congr fun i ↦ congr_arg compl (borelCodeEval_combineBorelCode_cons hf i [])

/-- Every basic open set `countableBasisEnum X k` is coded by the constant sequence
`fun _ ↦ k + 1` in `borelCodeSet`. -/
lemma exists_borelCodeSet_borelCodeSection_eq_countableBasisEnum (k : ℕ) :
    ∃ d ∈ borelCodeSet, borelCodeSection X d = countableBasisEnum X k := by
  let d : ℕ → ℕ := fun _ ↦ k + 1
  have hd : d ∈ borelCodeSet := by
    rw [mem_borelCodeSet_iff]
    refine ⟨fun u ↦ Acc.intro u fun v hv ↦ ?_⟩
    exact absurd hv.1 (Nat.succ_ne_zero k)
  refine ⟨d, hd, ?_⟩
  dsimp [borelCodeSection]
  rw [borelCodeEval_eq_of_ne_zero hd (Nat.succ_ne_zero k)]
  simp [d]

/-- Every Borel subset $B \subseteq X$ of a second-countable space $X$ is coded by some
$d \in \mathrm{borelCodeSet}$. -/
theorem exists_borelCodeSet_borelCodeSection_eq [MeasurableSpace X] [BorelSpace X]
    {B : Set X} (hB : MeasurableSet B) :
    ∃ d ∈ borelCodeSet, borelCodeSection X d = B := by
  rw [BorelSpace.measurable_eq (α := X)] at hB
  let m : MeasurableSpace X :=
    { MeasurableSet' := fun A ↦ ∃ d ∈ borelCodeSet, borelCodeSection X d = A
      measurableSet_empty := by
        simpa using exists_borelCodeSet_borelCodeSection_eq_countableBasisEnum (X := X) 0
      measurableSet_compl := by
        rintro A ⟨d, hd, rfl⟩
        refine ⟨combineBorelCode (fun _ ↦ d), combineBorelCode_mem_borelCodeSet (fun _ ↦ hd), ?_⟩
        rw [borelCodeSection_combineBorelCode (fun _ ↦ hd), iUnion_const]
      measurableSet_iUnion := by
        intro A hA
        have hcompl : ∀ i : ℕ, ∃ d ∈ borelCodeSet, borelCodeSection X d = (A i)ᶜ := by
          intro i
          obtain ⟨d, hd, hdA⟩ := hA i
          refine ⟨combineBorelCode (fun _ ↦ d), combineBorelCode_mem_borelCodeSet (fun _ ↦ hd), ?_⟩
          rw [borelCodeSection_combineBorelCode (fun _ ↦ hd), iUnion_const, hdA]
        choose f hf_mem hf_eq using hcompl
        refine ⟨combineBorelCode f, combineBorelCode_mem_borelCodeSet hf_mem, ?_⟩
        rw [borelCodeSection_combineBorelCode hf_mem]
        refine iUnion_congr fun i ↦ ?_
        rw [hf_eq i, compl_compl] }
  have hle : borel X ≤ m := by
    refine MeasurableSpace.generateFrom_le fun U hU ↦ ?_
    obtain ⟨α, rfl⟩ := exists_iUnion_countableBasisEnum_eq_of_isOpen hU
    exact m.measurableSet_iUnion _ fun i ↦
      exists_borelCodeSet_borelCodeSection_eq_countableBasisEnum (α i)
  exact hle B hB

/-- The family of Borel-coded sections $\{W_d \mid d \in \mathrm{borelCodeSet}\}$ coincides with the
set of all Borel measurable subsets of $X$. -/
theorem range_borelCodeSection_eq_measurableSet [MeasurableSpace X] [BorelSpace X] :
    borelCodeSection X '' borelCodeSet = {B : Set X | MeasurableSet B} := by
  ext B
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨d, hd, hB⟩ ↦ hB ▸ measurableSet_borelCodeSection hd,
    exists_borelCodeSet_borelCodeSection_eq⟩

/-- Unfolding characterization of `IsBorelCodeWitness`. -/
@[simp, grind =]
lemma isBorelCodeWitness_iff {d : ℕ → ℕ} {x : X} {w : ℕ → ℕ} :
    IsBorelCodeWitness X d x w ↔
      ∀ u : List ℕ,
        (d (Encodable.encode u) = 0 →
          (w (Encodable.encode u) ≠ 0 ↔ ∃ i : ℕ, w (Encodable.encode (u ++ [i])) = 0)) ∧
        (d (Encodable.encode u) ≠ 0 →
          (w (Encodable.encode u) ≠ 0 ↔
            x ∈ countableBasisEnum X (d (Encodable.encode u) - 1))) :=
  Iff.rfl

/-- `canonicalBorelCodeWitness X d x` is nonzero at the code of `u` if and only if
`x ∈ borelCodeEval X d u`. -/
lemma canonicalBorelCodeWitness_encode_ne_zero_iff (d : ℕ → ℕ) (x : X) (u : List ℕ) :
    canonicalBorelCodeWitness X d x (Encodable.encode u) ≠ 0 ↔ x ∈ borelCodeEval X d u := by
  classical
  simp [canonicalBorelCodeWitness]

/-- `canonicalBorelCodeWitness X d x` is zero at the code of `u` if and only if
`x ∉ borelCodeEval X d u`. -/
lemma canonicalBorelCodeWitness_encode_eq_zero_iff (d : ℕ → ℕ) (x : X) (u : List ℕ) :
    canonicalBorelCodeWitness X d x (Encodable.encode u) = 0 ↔ x ∉ borelCodeEval X d u := by
  classical
  simp [canonicalBorelCodeWitness]

/-- For every valid Borel code $d \in \mathrm{borelCodeSet}$ and $x \in X$, the canonical witness
`canonicalBorelCodeWitness X d x` satisfies `IsBorelCodeWitness X d x`. -/
lemma isBorelCodeWitness_canonicalBorelCodeWitness {d : ℕ → ℕ} (hd : d ∈ borelCodeSet) (x : X) :
    IsBorelCodeWitness X d x (canonicalBorelCodeWitness X d x) := by
  intro u
  constructor
  · intro h0
    rw [canonicalBorelCodeWitness_encode_ne_zero_iff, borelCodeEval_eq_of_zero hd h0, mem_iUnion]
    exact exists_congr fun i ↦ (canonicalBorelCodeWitness_encode_eq_zero_iff d x (u ++ [i])).symm
  · intro hne
    rw [canonicalBorelCodeWitness_encode_ne_zero_iff, borelCodeEval_eq_of_ne_zero hd hne]

/-- Uniqueness of evaluation along well-founded Borel code trees: for any
$d \in \mathrm{borelCodeSet}$, $x \in X$, and any witness $w$ satisfying
`IsBorelCodeWitness X d x w`, $w(\mathrm{encode}(u)) \ne 0$ if and only if
$x \in \mathrm{borelCodeEval}\;X\;d\;u$. -/
lemma IsBorelCodeWitness.ne_zero_iff_mem_borelCodeEval {d : ℕ → ℕ} (hd : d ∈ borelCodeSet)
    {x : X} {w : ℕ → ℕ} (hw : IsBorelCodeWitness X d x w) (u : List ℕ) :
    w (Encodable.encode u) ≠ 0 ↔ x ∈ borelCodeEval X d u := by
  have hwf : WellFounded (BorelCodeChild d) := hd
  induction u using hwf.induction with
  | h u ih =>
    by_cases h0 : d (Encodable.encode u) = 0
    · rw [(hw u).1 h0, borelCodeEval_eq_of_zero hd h0, mem_iUnion]
      refine exists_congr fun i ↦ ?_
      have hchild := ih (u ++ [i]) ⟨h0, i, rfl⟩
      rw [mem_compl_iff]
      exact (not_iff_comm.mp hchild).symm
    · rw [(hw u).2 h0, borelCodeEval_eq_of_ne_zero hd h0]

/-- Membership in the $\boldsymbol{\Sigma}^1_1$ evaluation relation `borelCodeSigma11 X`. -/
@[simp, grind =]
lemma mem_borelCodeSigma11 {p : (ℕ → ℕ) × X} :
    p ∈ borelCodeSigma11 X ↔
      ∃ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w ∧ w (Encodable.encode ([] : List ℕ)) ≠ 0 :=
  Iff.rfl

/-- Membership in the $\boldsymbol{\Pi}^1_1$ evaluation relation `borelCodePi11 X`. -/
@[simp, grind =]
lemma mem_borelCodePi11 {p : (ℕ → ℕ) × X} :
    p ∈ borelCodePi11 X ↔
      ∀ w : ℕ → ℕ, IsBorelCodeWitness X p.1 p.2 w → w (Encodable.encode ([] : List ℕ)) ≠ 0 :=
  Iff.rfl

/-- For every valid Borel code $d \in \mathrm{borelCodeSet}$ and $x \in X$,
$(d, x) \in W^+ \iff x \in W_d$. -/
theorem mem_borelCodeSigma11_iff_mem_borelCodeSection {d : ℕ → ℕ} (hd : d ∈ borelCodeSet)
    {x : X} :
    (d, x) ∈ borelCodeSigma11 X ↔ x ∈ borelCodeSection X d := by
  simp only [borelCodeSigma11, borelCodeSection, mem_ofPred_eq]
  exact ⟨fun ⟨w, hw, h0⟩ ↦ (hw.ne_zero_iff_mem_borelCodeEval hd []).mp h0,
    fun hx ↦ ⟨canonicalBorelCodeWitness X d x,
      isBorelCodeWitness_canonicalBorelCodeWitness hd x,
      (canonicalBorelCodeWitness_encode_ne_zero_iff d x []).mpr hx⟩⟩

/-- For every valid Borel code $d \in \mathrm{borelCodeSet}$ and $x \in X$,
$(d, x) \in W^- \iff x \in W_d$. -/
theorem mem_borelCodePi11_iff_mem_borelCodeSection {d : ℕ → ℕ} (hd : d ∈ borelCodeSet)
    {x : X} :
    (d, x) ∈ borelCodePi11 X ↔ x ∈ borelCodeSection X d := by
  simp only [borelCodePi11, borelCodeSection, mem_ofPred_eq]
  exact ⟨fun h ↦ (canonicalBorelCodeWitness_encode_ne_zero_iff d x []).mp
      (h (canonicalBorelCodeWitness X d x) (isBorelCodeWitness_canonicalBorelCodeWitness hd x)),
    fun hx w hw ↦ (hw.ne_zero_iff_mem_borelCodeEval hd []).mpr hx⟩

/-- Agreement of $W^+$ and $W^-$ on $\mathrm{borelCodeSet} \times X$: for every
$d \in \mathrm{borelCodeSet}$ and $x \in X$, $(d, x) \in W^+ \iff (d, x) \in W^-$. -/
theorem mem_borelCodeSigma11_iff_mem_borelCodePi11 {d : ℕ → ℕ} (hd : d ∈ borelCodeSet) {x : X} :
    (d, x) ∈ borelCodeSigma11 X ↔ (d, x) ∈ borelCodePi11 X :=
  (mem_borelCodeSigma11_iff_mem_borelCodeSection hd).trans
    (mem_borelCodePi11_iff_mem_borelCodeSection hd).symm

/-- In a perfectly normal second-countable space $X$, the set of triples $((d, x), w)$ satisfying
`IsBorelCodeWitness X d x w` belongs to
$\boldsymbol{\Delta}^1_1(((\mathbb{N} \to \mathbb{N}) \times X) \times
(\mathbb{N} \to \mathbb{N}))$. -/
lemma isProjectiveDelta_one_setOf_isBorelCodeWitness [PerfectlyNormalSpace X] :
    IsProjectiveDelta 1
      {q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | IsBorelCodeWitness X q.1.1 q.1.2 q.2} := by
  let S₀ (u : List ℕ) : Set (((ℕ → ℕ) × X) × (ℕ → ℕ)) :=
    {q | q.1.1 (Encodable.encode u) = 0}
  let Wne (u : List ℕ) : Set (((ℕ → ℕ) × X) × (ℕ → ℕ)) :=
    {q | q.2 (Encodable.encode u) ≠ 0}
  let Weq (u : List ℕ) : Set (((ℕ → ℕ) × X) × (ℕ → ℕ)) :=
    {q | q.2 (Encodable.encode u) = 0}
  let C (u : List ℕ) : Set (((ℕ → ℕ) × X) × (ℕ → ℕ)) :=
    ⋃ i : ℕ, Weq (u ++ [i])
  let B (u : List ℕ) : Set (((ℕ → ℕ) × X) × (ℕ → ℕ)) :=
    ⋃ k : ℕ,
      {q | q.1.1 (Encodable.encode u) = k + 1} ∩
        ((Prod.snd.comp Prod.fst) ⁻¹' countableBasisEnum X k)
  have hS₀ (u : List ℕ) : IsProjectiveDelta 1 (S₀ u) :=
    ((isClopen_discrete ({0} : Set ℕ)).preimage
      ((continuous_apply (Encodable.encode u)).comp (continuous_fst.comp continuous_fst))
      ).isProjectiveDelta 1
  have hWeq (u : List ℕ) : IsProjectiveDelta 1 (Weq u) :=
    ((isClopen_discrete ({0} : Set ℕ)).preimage
      ((continuous_apply (Encodable.encode u)).comp continuous_snd)).isProjectiveDelta 1
  have hWne (u : List ℕ) : IsProjectiveDelta 1 (Wne u) := (hWeq u).compl
  have hC (u : List ℕ) : IsProjectiveDelta 1 (C u) :=
    IsProjectiveDelta.iUnion_nat fun i ↦ hWeq (u ++ [i])
  have hB (u : List ℕ) : IsProjectiveDelta 1 (B u) := by
    refine IsProjectiveDelta.iUnion_nat fun k ↦ IsProjectiveDelta.inter ?_ ?_
    · exact ((isClopen_discrete ({k + 1} : Set ℕ)).preimage
        ((continuous_apply (Encodable.encode u)).comp (continuous_fst.comp continuous_fst))
        ).isProjectiveDelta 1
    · exact (isOpen_countableBasisEnum k).isProjectiveDelta_one.preimage
        (continuous_snd.comp continuous_fst)
  have heq : {q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | IsBorelCodeWitness X q.1.1 q.1.2 q.2} =
      ⋂ u : List ℕ,
        ((S₀ u)ᶜ ∪ (((Wne u)ᶜ ∪ C u) ∩ (Wne u ∪ (C u)ᶜ))) ∩
        (S₀ u ∪ (((Wne u)ᶜ ∪ B u) ∩ (Wne u ∪ (B u)ᶜ))) := by
    ext ⟨⟨d, x⟩, w⟩
    simp only [IsBorelCodeWitness, S₀, Wne, Weq, C, B, mem_ofPred_eq, mem_iInter, mem_inter_iff,
      mem_union, mem_compl_iff, mem_iUnion, mem_preimage, Function.comp_apply, not_not]
    refine forall_congr' fun u ↦ ?_
    have hB_iff : (∃ k : ℕ, d (Encodable.encode u) = k + 1 ∧ x ∈ countableBasisEnum X k) ↔
        d (Encodable.encode u) ≠ 0 ∧
          x ∈ countableBasisEnum X (d (Encodable.encode u) - 1) := by
      constructor
      · rintro ⟨k, hk, hx⟩
        rw [hk]
        exact ⟨Nat.succ_ne_zero k, hx⟩
      · rintro ⟨hne, hx⟩
        exact ⟨d (Encodable.encode u) - 1, (Nat.succ_pred_eq_of_ne_zero hne).symm, hx⟩
    rw [hB_iff]
    by_cases h0 : d (Encodable.encode u) = 0 <;> tauto
  rw [heq]
  refine IsProjectiveDelta.iInter fun u ↦ ?_
  exact (((hS₀ u).compl.union (((hWne u).compl.union (hC u)).inter
      ((hWne u).union (hC u).compl))).inter
    ((hS₀ u).union (((hWne u).compl.union (hB u)).inter
      ((hWne u).union (hB u).compl))))

/-- In a perfectly normal second-countable space $X$, the relation
$W^+ = \mathrm{borelCodeSigma11}\;X$ belongs to
$\boldsymbol{\Sigma}^1_1((\mathbb{N} \to \mathbb{N}) \times X)$. -/
theorem isProjectiveSigma_one_borelCodeSigma11 [PerfectlyNormalSpace X] :
    IsProjectiveSigma 1 (borelCodeSigma11 X) := by
  have heq : borelCodeSigma11 X =
      Prod.fst ''
        ({q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | IsBorelCodeWitness X q.1.1 q.1.2 q.2} ∩
          {q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | q.2 (Encodable.encode ([] : List ℕ)) ≠ 0}) := by
    ext ⟨d, x⟩
    simp [borelCodeSigma11]
  rw [heq]
  refine IsProjectiveSigma.fst_image (IsProjectiveSigma.inter ?_ ?_)
  · exact isProjectiveDelta_one_setOf_isBorelCodeWitness.1
  · exact (((isClopen_discrete ({0} : Set ℕ)).preimage
      ((continuous_apply (Encodable.encode ([] : List ℕ))).comp continuous_snd)
      ).isProjectiveDelta 1).compl.1

/-- In a perfectly normal second-countable space $X$, the relation
$W^- = \mathrm{borelCodePi11}\;X$ belongs to
$\boldsymbol{\Pi}^1_1((\mathbb{N} \to \mathbb{N}) \times X)$. -/
theorem isProjectivePi_one_borelCodePi11 [PerfectlyNormalSpace X] :
    IsProjectivePi 1 (borelCodePi11 X) := by
  have heq : borelCodePi11 X =
      {p : (ℕ → ℕ) × X | ∀ w : ℕ → ℕ,
        (p, w) ∈ {q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | IsBorelCodeWitness X q.1.1 q.1.2 q.2}ᶜ ∪
          {q : ((ℕ → ℕ) × X) × (ℕ → ℕ) | q.2 (Encodable.encode ([] : List ℕ)) ≠ 0}} := by
    ext ⟨d, x⟩
    simp only [borelCodePi11, mem_ofPred_eq, mem_union, mem_compl_iff]
    exact forall_congr' fun w ↦ imp_iff_not_or
  rw [heq]
  refine IsProjectivePi.setOf_forall (IsProjectivePi.union ?_ ?_)
  · exact isProjectiveDelta_one_setOf_isBorelCodeWitness.compl.2
  · exact (((isClopen_discrete ({0} : Set ℕ)).preimage
      ((continuous_apply (Encodable.encode ([] : List ℕ))).comp continuous_snd)
      ).isProjectiveDelta 1).compl.2

/-- On the subspace $\mathrm{borelCodeSet} \times X$, the restriction of `borelCodeSigma11 X`
(which coincides with the restriction of `borelCodePi11 X`) belongs to
$\boldsymbol{\Delta}^1_1(\mathrm{borelCodeSet} \times X)$. -/
theorem isProjectiveDelta_one_borelCode_restrict [PerfectlyNormalSpace X] :
    IsProjectiveDelta 1
      ((fun p : borelCodeSet × X ↦ (p.1.val, p.2)) ⁻¹' borelCodeSigma11 X) := by
  have hcont : Continuous (fun p : borelCodeSet × X ↦ (p.1.val, p.2)) :=
    (continuous_subtypeVal.comp continuous_fst).prodMk continuous_snd
  have heq : (fun p : borelCodeSet × X ↦ (p.1.val, p.2)) ⁻¹' borelCodeSigma11 X =
      (fun p : borelCodeSet × X ↦ (p.1.val, p.2)) ⁻¹' borelCodePi11 X := by
    ext ⟨⟨d, hd⟩, x⟩
    exact mem_borelCodeSigma11_iff_mem_borelCodePi11 hd
  rw [isProjectiveDelta_iff]
  refine ⟨isProjectiveSigma_one_borelCodeSigma11.preimage hcont, ?_⟩
  rw [heq]
  exact isProjectivePi_one_borelCodePi11.preimage hcont

/-- Outside `borelCodeSet`, `borelCodeSection X d` evaluates to the empty set. -/
lemma borelCodeSection_eq_empty_of_notMem {d : ℕ → ℕ} (hd : d ∉ borelCodeSet) :
    borelCodeSection X d = ∅ :=
  borelCodeEval_eq_empty_of_notMem hd []

/-- For every sequence $d : \mathbb{N} \to \mathbb{N}$ (both inside and outside `borelCodeSet`),
`borelCodeSection X d` is a Borel subset of $X$. -/
theorem measurableSet_borelCodeSection_all [MeasurableSpace X] [BorelSpace X] (d : ℕ → ℕ) :
    MeasurableSet (borelCodeSection X d) := by
  by_cases hd : d ∈ borelCodeSet
  · exact measurableSet_borelCodeSection hd
  · rw [borelCodeSection_eq_empty_of_notMem hd]
    exact MeasurableSet.empty

end UniversalBorelCoding

section BorelCodingStructure

open Set

/- Bundled Borel coding structures on $X$ in universe `u`. -/
universe u

/-- A bundled universal $\boldsymbol{\Pi}^1_1$ coding of the measurable subsets of a topological
measurable space $X$, consisting of a $\boldsymbol{\Pi}^1_1$ code set
$D \subseteq \mathbb{N} \to \mathbb{N}$, a section map $d \mapsto W_d \subseteq X$ normalized to
$\emptyset$ outside $D$ whose values on $D$ are precisely the measurable subsets of $X$, and
$\boldsymbol{\Sigma}^1_1$ and $\boldsymbol{\Pi}^1_1$ evaluation relations
$W^+, W^- \subseteq (\mathbb{N} \to \mathbb{N}) \times X$ agreeing with $x \in W_d$ on $D \times X$.
-/
@[ext]
structure BorelCoding (X : Type u) [TopologicalSpace X] [MeasurableSpace X] where
  /-- The set $D \subseteq \mathbb{N} \to \mathbb{N}$ of Borel codes. -/
  codeSet : Set (ℕ → ℕ)
  /-- The decoded subset $W_d \subseteq X$ for each sequence $d \in \mathbb{N} \to \mathbb{N}$. -/
  sectionSet : (ℕ → ℕ) → Set X
  /-- The $\boldsymbol{\Sigma}^1_1$ evaluation relation
  $W^+ \subseteq (\mathbb{N} \to \mathbb{N}) \times X$. -/
  sigma11Rel : Set ((ℕ → ℕ) × X)
  /-- The $\boldsymbol{\Pi}^1_1$ evaluation relation
  $W^- \subseteq (\mathbb{N} \to \mathbb{N}) \times X$. -/
  pi11Rel : Set ((ℕ → ℕ) × X)
  /-- The code set $D$ belongs to $\boldsymbol{\Pi}^1_1(\mathbb{N} \to \mathbb{N})$. -/
  isProjectivePi_codeSet : IsProjectivePi 1 codeSet
  /-- The decoding relation $W^+$ belongs to
  $\boldsymbol{\Sigma}^1_1((\mathbb{N} \to \mathbb{N}) \times X)$. -/
  isProjectiveSigma_sigma11Rel : IsProjectiveSigma 1 sigma11Rel
  /-- The decoding relation $W^-$ belongs to
  $\boldsymbol{\Pi}^1_1((\mathbb{N} \to \mathbb{N}) \times X)$. -/
  isProjectivePi_pi11Rel : IsProjectivePi 1 pi11Rel
  /-- On `codeSet`, membership in `sectionSet d` agrees with `sigma11Rel`. -/
  mem_sectionSet_iff_mem_sigma11Rel :
    ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, x ∈ sectionSet d ↔ (d, x) ∈ sigma11Rel
  /-- On `codeSet`, `sigma11Rel` and `pi11Rel` coincide. -/
  mem_sigma11Rel_iff_mem_pi11Rel :
    ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, (d, x) ∈ sigma11Rel ↔ (d, x) ∈ pi11Rel
  /-- Outside `codeSet`, `sectionSet d` is normalized to the empty set. -/
  sectionSet_eq_empty_of_notMem : ∀ {d : ℕ → ℕ}, d ∉ codeSet → sectionSet d = ∅
  /-- Every section decoded by $d \in \mathrm{codeSet}$ is measurable in $X$. -/
  measurableSet_sectionSet : ∀ {d : ℕ → ℕ}, d ∈ codeSet → MeasurableSet (sectionSet d)
  /-- Every measurable subset of $X$ is the decoded section of some $d \in \mathrm{codeSet}$. -/
  exists_codeSet_sectionSet_eq :
    ∀ {B : Set X}, MeasurableSet B → ∃ d ∈ codeSet, sectionSet d = B

@[simp]
lemma BorelCoding.mk_codeSet {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (codeSet : Set (ℕ → ℕ)) (sectionSet : (ℕ → ℕ) → Set X)
    (sigma11Rel pi11Rel : Set ((ℕ → ℕ) × X))
    (hcode : IsProjectivePi 1 codeSet) (hsigma : IsProjectiveSigma 1 sigma11Rel)
    (hpi : IsProjectivePi 1 pi11Rel)
    (hsec : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, x ∈ sectionSet d ↔ (d, x) ∈ sigma11Rel)
    (hrel : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, (d, x) ∈ sigma11Rel ↔ (d, x) ∈ pi11Rel)
    (hemp : ∀ {d : ℕ → ℕ}, d ∉ codeSet → sectionSet d = ∅)
    (hmeas : ∀ {d : ℕ → ℕ}, d ∈ codeSet → MeasurableSet (sectionSet d))
    (hsurj : ∀ {B : Set X}, MeasurableSet B → ∃ d ∈ codeSet, sectionSet d = B) :
    (BorelCoding.mk codeSet sectionSet sigma11Rel pi11Rel hcode hsigma hpi hsec hrel hemp
      hmeas hsurj).codeSet = codeSet :=
  rfl

@[simp]
lemma BorelCoding.mk_sectionSet {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (codeSet : Set (ℕ → ℕ)) (sectionSet : (ℕ → ℕ) → Set X)
    (sigma11Rel pi11Rel : Set ((ℕ → ℕ) × X))
    (hcode : IsProjectivePi 1 codeSet) (hsigma : IsProjectiveSigma 1 sigma11Rel)
    (hpi : IsProjectivePi 1 pi11Rel)
    (hsec : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, x ∈ sectionSet d ↔ (d, x) ∈ sigma11Rel)
    (hrel : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, (d, x) ∈ sigma11Rel ↔ (d, x) ∈ pi11Rel)
    (hemp : ∀ {d : ℕ → ℕ}, d ∉ codeSet → sectionSet d = ∅)
    (hmeas : ∀ {d : ℕ → ℕ}, d ∈ codeSet → MeasurableSet (sectionSet d))
    (hsurj : ∀ {B : Set X}, MeasurableSet B → ∃ d ∈ codeSet, sectionSet d = B) :
    (BorelCoding.mk codeSet sectionSet sigma11Rel pi11Rel hcode hsigma hpi hsec hrel hemp
      hmeas hsurj).sectionSet = sectionSet :=
  rfl

@[simp]
lemma BorelCoding.mk_sigma11Rel {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (codeSet : Set (ℕ → ℕ)) (sectionSet : (ℕ → ℕ) → Set X)
    (sigma11Rel pi11Rel : Set ((ℕ → ℕ) × X))
    (hcode : IsProjectivePi 1 codeSet) (hsigma : IsProjectiveSigma 1 sigma11Rel)
    (hpi : IsProjectivePi 1 pi11Rel)
    (hsec : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, x ∈ sectionSet d ↔ (d, x) ∈ sigma11Rel)
    (hrel : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, (d, x) ∈ sigma11Rel ↔ (d, x) ∈ pi11Rel)
    (hemp : ∀ {d : ℕ → ℕ}, d ∉ codeSet → sectionSet d = ∅)
    (hmeas : ∀ {d : ℕ → ℕ}, d ∈ codeSet → MeasurableSet (sectionSet d))
    (hsurj : ∀ {B : Set X}, MeasurableSet B → ∃ d ∈ codeSet, sectionSet d = B) :
    (BorelCoding.mk codeSet sectionSet sigma11Rel pi11Rel hcode hsigma hpi hsec hrel hemp
      hmeas hsurj).sigma11Rel = sigma11Rel :=
  rfl

@[simp]
lemma BorelCoding.mk_pi11Rel {X : Type u} [TopologicalSpace X] [MeasurableSpace X]
    (codeSet : Set (ℕ → ℕ)) (sectionSet : (ℕ → ℕ) → Set X)
    (sigma11Rel pi11Rel : Set ((ℕ → ℕ) × X))
    (hcode : IsProjectivePi 1 codeSet) (hsigma : IsProjectiveSigma 1 sigma11Rel)
    (hpi : IsProjectivePi 1 pi11Rel)
    (hsec : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, x ∈ sectionSet d ↔ (d, x) ∈ sigma11Rel)
    (hrel : ∀ {d : ℕ → ℕ}, d ∈ codeSet → ∀ x : X, (d, x) ∈ sigma11Rel ↔ (d, x) ∈ pi11Rel)
    (hemp : ∀ {d : ℕ → ℕ}, d ∉ codeSet → sectionSet d = ∅)
    (hmeas : ∀ {d : ℕ → ℕ}, d ∈ codeSet → MeasurableSet (sectionSet d))
    (hsurj : ∀ {B : Set X}, MeasurableSet B → ∃ d ∈ codeSet, sectionSet d = B) :
    (BorelCoding.mk codeSet sectionSet sigma11Rel pi11Rel hcode hsigma hpi hsec hrel hemp
      hmeas hsurj).pi11Rel = pi11Rel :=
  rfl

variable {X : Type u} [TopologicalSpace X] [MeasurableSpace X]

/-- For a `BorelCoding X` and $d \in C.\mathrm{codeSet}$, membership in $C.\mathrm{sectionSet}\;d$
is equivalent to membership in $C.\mathrm{pi11Rel}$. -/
lemma BorelCoding.mem_sectionSet_iff_mem_pi11Rel (C : BorelCoding X) {d : ℕ → ℕ}
    (hd : d ∈ C.codeSet) (x : X) :
    x ∈ C.sectionSet d ↔ (d, x) ∈ C.pi11Rel :=
  (C.mem_sectionSet_iff_mem_sigma11Rel hd x).trans (C.mem_sigma11Rel_iff_mem_pi11Rel hd x)

/-- Every section $C.\mathrm{sectionSet}\;d$ ($d : \mathbb{N} \to \mathbb{N}$) of a `BorelCoding X`
is measurable. -/
theorem BorelCoding.measurableSet_sectionSet_all (C : BorelCoding X) (d : ℕ → ℕ) :
    MeasurableSet (C.sectionSet d) := by
  by_cases hd : d ∈ C.codeSet
  · exact C.measurableSet_sectionSet hd
  · rw [C.sectionSet_eq_empty_of_notMem hd]
    exact MeasurableSet.empty

/-- For any `BorelCoding X`, the image `C.sectionSet '' C.codeSet` equals `{B | MeasurableSet B}`.
-/
theorem BorelCoding.range_sectionSet_eq_measurableSet (C : BorelCoding X) :
    C.sectionSet '' C.codeSet = {B : Set X | MeasurableSet B} := by
  ext B
  simp only [mem_image, mem_ofPred_eq]
  exact ⟨fun ⟨d, hd, hB⟩ ↦ hB ▸ C.measurableSet_sectionSet hd, C.exists_codeSet_sectionSet_eq⟩

end BorelCodingStructure

section CanonicalBorelCoding

/- Canonical Borel coding on $X$ in universe `u`. -/
universe u

/-- The canonical universal $\boldsymbol{\Pi}^1_1$ Borel coding on any perfectly normal
second-countable Borel space $X$. -/
noncomputable def canonicalBorelCoding (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X] :
    BorelCoding X where
  codeSet := borelCodeSet
  sectionSet := borelCodeSection X
  sigma11Rel := borelCodeSigma11 X
  pi11Rel := borelCodePi11 X
  isProjectivePi_codeSet := isProjectivePi_one_borelCodeSet
  isProjectiveSigma_sigma11Rel := isProjectiveSigma_one_borelCodeSigma11
  isProjectivePi_pi11Rel := isProjectivePi_one_borelCodePi11
  mem_sectionSet_iff_mem_sigma11Rel hd _ :=
    (mem_borelCodeSigma11_iff_mem_borelCodeSection hd).symm
  mem_sigma11Rel_iff_mem_pi11Rel hd _ :=
    mem_borelCodeSigma11_iff_mem_borelCodePi11 hd
  sectionSet_eq_empty_of_notMem hd := borelCodeSection_eq_empty_of_notMem hd
  measurableSet_sectionSet hd := measurableSet_borelCodeSection hd
  exists_codeSet_sectionSet_eq hB := exists_borelCodeSet_borelCodeSection_eq hB

/-- Definitional equality unfolding `canonicalBorelCoding`. -/
lemma canonicalBorelCoding_def (X : Type u) [TopologicalSpace X]
    [SecondCountableTopology X] [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X] :
    canonicalBorelCoding X =
      { codeSet := borelCodeSet
        sectionSet := borelCodeSection X
        sigma11Rel := borelCodeSigma11 X
        pi11Rel := borelCodePi11 X
        isProjectivePi_codeSet := isProjectivePi_one_borelCodeSet
        isProjectiveSigma_sigma11Rel := isProjectiveSigma_one_borelCodeSigma11
        isProjectivePi_pi11Rel := isProjectivePi_one_borelCodePi11
        mem_sectionSet_iff_mem_sigma11Rel := fun hd _ ↦
          (mem_borelCodeSigma11_iff_mem_borelCodeSection hd).symm
        mem_sigma11Rel_iff_mem_pi11Rel := fun hd _ ↦
          mem_borelCodeSigma11_iff_mem_borelCodePi11 hd
        sectionSet_eq_empty_of_notMem := fun hd ↦ borelCodeSection_eq_empty_of_notMem hd
        measurableSet_sectionSet := fun hd ↦ measurableSet_borelCodeSection hd
        exists_codeSet_sectionSet_eq := fun hB ↦ exists_borelCodeSet_borelCodeSection_eq hB } :=
  rfl

variable {X : Type u} [TopologicalSpace X] [SecondCountableTopology X]
  [PerfectlyNormalSpace X] [MeasurableSpace X] [BorelSpace X]

/-- The code set of `canonicalBorelCoding X` is `borelCodeSet`. -/
@[simp, grind =]
lemma canonicalBorelCoding_codeSet :
    (canonicalBorelCoding X).codeSet = borelCodeSet :=
  rfl

/-- The section map of `canonicalBorelCoding X` is `borelCodeSection X`. -/
@[simp, grind =]
lemma canonicalBorelCoding_sectionSet :
    (canonicalBorelCoding X).sectionSet = borelCodeSection X :=
  rfl

/-- The $\boldsymbol{\Sigma}^1_1$ relation of `canonicalBorelCoding X` is `borelCodeSigma11 X`. -/
@[simp, grind =]
lemma canonicalBorelCoding_sigma11Rel :
    (canonicalBorelCoding X).sigma11Rel = borelCodeSigma11 X :=
  rfl

/-- The $\boldsymbol{\Pi}^1_1$ relation of `canonicalBorelCoding X` is `borelCodePi11 X`. -/
@[simp, grind =]
lemma canonicalBorelCoding_pi11Rel :
    (canonicalBorelCoding X).pi11Rel = borelCodePi11 X :=
  rfl

/-- Universal $\boldsymbol{\Pi}^1_1$ coding of Borel sets: every perfectly normal
second-countable Borel space $X$ (in particular, every Polish space) admits a `BorelCoding X`. -/
theorem nonempty_borelCoding : Nonempty (BorelCoding X) :=
  ⟨canonicalBorelCoding X⟩

end CanonicalBorelCoding

section BorelCodingWitnesses

open Set

private lemma isOpen_nonpos_intLowerRay :
    @IsOpen ℤ intLowerRayTopology {z : ℤ | z ≤ 0} :=
  TopologicalSpace.isOpen_generateFrom_of_mem ⟨0, rfl⟩

private lemma not_isProjectiveSigma_one_intLowerRay_nonpos :
    ¬ @IsProjectiveSigma 1 ℤ intLowerRayTopology {z : ℤ | z ≤ 0} := by
  let _ : TopologicalSpace ℤ := intLowerRayTopology
  intro h
  obtain ⟨F, hF, hEq⟩ := isProjectiveSigma_one_iff.mp h
  have h0_mem : (0 : ℤ) ∈ Prod.fst '' F := by
    rw [← hEq]
    exact (le_rfl : (0 : ℤ) ≤ 0)
  obtain ⟨⟨z₀, α⟩, hz₀α, hz₀⟩ := (mem_image _ _ _).mp h0_mem
  dsimp at hz₀
  subst hz₀
  have hspec : Specializes (0 : ℤ) 1 := by
    rw [specializes_iff_forall_open]
    intro U hU h1U
    induction hU with
    | basic _ hV =>
      rcases hV with ⟨k, rfl⟩
      exact (by decide : (0 : ℤ) ≤ 1).trans h1U
    | univ => trivial
    | inter _ _ _ _ ihV ihW => exact ⟨ihV h1U.1, ihW h1U.2⟩
    | sUnion S _ ihS =>
      rcases mem_sUnion.mp h1U with ⟨V, hVS, h1V⟩
      exact mem_sUnion.mpr ⟨V, hVS, ihS V hVS h1V⟩
  have h1_mem : (1 : ℤ) ∈ {z : ℤ | z ≤ 0} := by
    rw [hEq]
    exact ⟨(1, α), (hspec.prod specializes_rfl).mem_closed hF hz₀α, rfl⟩
  simp at h1_mem

/-- Concrete satisfiability witness for `BorelCodeChild` with distinct nodes `[0] ≠ []`. -/
lemma borelCodeChild_zero_singleton_nil : BorelCodeChild (fun _ ↦ 0) [0] [] := ⟨rfl, 0, rfl⟩

/-- Concrete non-tautology witness for `BorelCodeChild`. -/
lemma not_borelCodeChild_one_singleton_nil : ¬ BorelCodeChild (fun _ ↦ 1) [0] [] := by simp

/-- Concrete satisfiability witness for `IsBorelCodeWitness` on $\mathbb{N}$. -/
lemma isBorelCodeWitness_const_one_const_zero_nat :
    IsBorelCodeWitness ℕ (fun _ ↦ 1) 0 (fun _ ↦ 0) := by
  intro u
  exact ⟨fun h0 ↦ absurd h0 Nat.one_ne_zero, fun _ ↦ by simp⟩

/-- Concrete non-tautology witness for `IsBorelCodeWitness` on $\mathbb{N}$. -/
lemma not_isBorelCodeWitness_const_one_nat :
    ¬ IsBorelCodeWitness ℕ (fun _ ↦ 1) 0 (fun _ ↦ 1) := by
  intro h
  have hne : (1 : ℕ) ≠ 0 := Nat.one_ne_zero
  have hmem := ((h []).2 hne).mp hne
  simp at hmem

/-- Concrete inhabitation witness for `BorelCoding` on the nontrivial discrete space $\mathbb{N}$.
-/
lemma nonempty_borelCoding_nat : Nonempty (BorelCoding ℕ) :=
  ⟨canonicalBorelCoding ℕ⟩

/-- Concrete non-triviality witness for `BorelCoding`: on $\mathbb{Z}$ equipped with the non-$T_1$
lower-ray topology `intLowerRayTopology` and its Borel $\sigma$-algebra, no `BorelCoding ℤ` exists
because `{z : ℤ | z ≤ 0}` is open (hence Borel measurable) yet does not belong to
$\boldsymbol{\Sigma}^1_1(\mathbb{Z})$. -/
lemma isEmpty_borelCoding_intLowerRayTopology :
    @IsEmpty (@BorelCoding ℤ intLowerRayTopology (@borel ℤ intLowerRayTopology)) := by
  let _ : TopologicalSpace ℤ := intLowerRayTopology
  let _ : MeasurableSpace ℤ := borel ℤ
  have _ : BorelSpace ℤ := ⟨rfl⟩
  refine ⟨fun C ↦ ?_⟩
  obtain ⟨d, hd, hsec⟩ := C.exists_codeSet_sectionSet_eq isOpen_nonpos_intLowerRay.measurableSet
  have hsigma : IsProjectiveSigma 1 ((fun x : ℤ ↦ (d, x)) ⁻¹' C.sigma11Rel) :=
    C.isProjectiveSigma_sigma11Rel.preimage (continuous_const.prodMk continuous_id)
  have heq : (fun x : ℤ ↦ (d, x)) ⁻¹' C.sigma11Rel = {z : ℤ | z ≤ 0} := by
    rw [← hsec]
    ext x
    exact (C.mem_sectionSet_iff_mem_sigma11Rel hd x).symm
  rw [heq] at hsigma
  exact not_isProjectiveSigma_one_intLowerRay_nonpos hsigma

/-- Non-vacuity witness for `BorelCoding` on a `[Nontrivial]` space. -/
lemma exists_nontrivial_borelCoding :
    ∃ (X : Type) (_ : TopologicalSpace X) (_ : MeasurableSpace X) (_ : Nontrivial X),
      Nonempty (BorelCoding X) :=
  ⟨ℕ, inferInstance, inferInstance, inferInstance, nonempty_borelCoding_nat⟩

/-- Non-tautology witness for `BorelCoding` on a `[Nontrivial]` Borel space. -/
lemma exists_nontrivial_isEmpty_borelCoding :
    ∃ (X : Type) (t : TopologicalSpace X) (m : MeasurableSpace X) (_ : @BorelSpace X t m)
      (_ : Nontrivial X), @IsEmpty (@BorelCoding X t m) :=
  ⟨ℤ, intLowerRayTopology, @borel ℤ intLowerRayTopology,
    @BorelSpace.mk ℤ intLowerRayTopology (@borel ℤ intLowerRayTopology) rfl, inferInstance,
    isEmpty_borelCoding_intLowerRayTopology⟩

end BorelCodingWitnesses

end Descriptive
