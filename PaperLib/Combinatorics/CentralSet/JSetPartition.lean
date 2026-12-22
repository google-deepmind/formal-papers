module

public import PaperLib.Combinatorics.CentralSet.CombinatorialWord

import Mathlib.Combinatorics.HalesJewett
import Mathlib.Data.Set.Finite.Range

/-!
# Partition Regularity of Combinatorial J Sets via Hales--Jewett

This module establishes the finite partition regularity of combinatorial $J$ sets
(`Semigroup.IsJSet`) in arbitrary semigroups via the Hales--Jewett combinatorial-line theorem
(`Combinatorics.Line.exists_mono_in_high_dimension`), building on
`PaperLib.Combinatorics.CentralSet.CombinatorialWord`:

1. **Binary partition regularity (`Semigroup.IsJSet.mem_or_mem_of_union`,
   `Semigroup.isJSet_union_iff`)**: if $A_1 \cup A_2$ is a $J$ set in any semigroup $S$, then either
   $A_1$ is a $J$ set or $A_2$ is a $J$ set.
2. **Finite union and coloring corollaries (`Semigroup.IsJSet.biUnion_finset`,
   `Semigroup.IsJSet.sUnion_finite`,
   `Semigroup.IsJSet.exists_isJSet_inter_of_finite_partition`)**: in any nonempty semigroup $S$,
   every finite union that forms a $J$ set contains a $J$-set piece, and every finite coloring of
   a $J$ set admits a monochromatic $J$-set color class.
3. **Concrete `[Nontrivial]` witnesses on `(ℕ, *)`**: `Semigroup.isJSet_even_nat_mul` and
   `Semigroup.not_isJSet_odd_nat_mul` witnessing the parity split of `Set.univ : Set ℕ`.

## Main declarations

- `Semigroup.IsJSet.mem_or_mem_of_union`, `Semigroup.isJSet_union_iff`,
  `Semigroup.IsJSet.biUnion_finset`, `Semigroup.IsJSet.sUnion_finite`,
  `Semigroup.IsJSet.exists_isJSet_inter_of_finite_partition`: Hales--Jewett partition regularity
  of combinatorial $J$ sets.
- `Semigroup.isJSet_even_nat_mul`, `Semigroup.not_isJSet_odd_nat_mul`: concrete `[Nontrivial]`
  parity witnesses on `(ℕ, *)`.

## References

* John H. Johnson, *A dynamical characterization of C sets*, arXiv:1112.0715 (2011) (source
  licensed under CC BY 3.0).
-/

public section

namespace Semigroup

/-! ### 1. Partition Regularity of Combinatorial J Sets -/

section PartitionRegular

private def lineBlockProd {S α : Type*} [Semigroup S] (embed : α → ℕ+ → S) (s₀ : S)
    (n : ℕ+) (c : Fin (n : ℕ) → Option α) (idx : Fin (n : ℕ) → ℕ+) (v : α) : S :=
  (finProd n fun j ↦ s₀ * embed ((c j).getD v) (idx j)) * s₀

private lemma lineBlockProd_eval {S α : Type*} [Semigroup S] (embed : α → ℕ+ → S) (s₀ : S)
    (n : ℕ+) (c : Fin (n : ℕ) → Option α) (idx : Fin (n : ℕ) → ℕ+) (hidx : StrictMono idx) :
    ((∀ j, c j ≠ none) → ∃ s : S, ∀ v : α, lineBlockProd embed s₀ n c idx v = s) ∧
    ((∃ j, c j = none) →
      ∃ (q : ℕ+) (b : Fin ((q : ℕ) + 1) → S) (u : IncreasingTuple q),
        idx ⟨0, n.pos⟩ ≤ u.first ∧
        u.last ≤ idx ⟨(n : ℕ) - 1, Nat.sub_lt n.pos Nat.one_pos⟩ ∧
        ∀ v : α, lineBlockProd embed s₀ n c idx v = combinatorialWord q b u (embed v)) := by
  induction n using PNat.recOn with
  | one =>
    let j₀ : Fin ((1 : ℕ+) : ℕ) := ⟨0, (1 : ℕ+).pos⟩
    have hline : ∀ v : α,
        lineBlockProd embed s₀ 1 c idx v = (s₀ * embed ((c j₀).getD v) (idx j₀)) * s₀ := by
      intro v; dsimp only [lineBlockProd]; rw [finProd_one]
    cases hc₀ : c j₀ with
    | some w =>
      refine ⟨fun _ ↦ ⟨(s₀ * embed w (idx j₀)) * s₀, fun v ↦ by rw [hline, hc₀]; rfl⟩,
        fun ⟨j, hj⟩ ↦ ?_⟩
      have hjeq : j = j₀ := Fin.ext (by
        have hjlt : (j : ℕ) < 1 := j.isLt.trans_eq PNat.one_coe
        change (j : ℕ) = 0; omega)
      subst hjeq; rw [hc₀] at hj; cases hj
    | none =>
      refine ⟨fun hno ↦ (hno j₀ hc₀).elim, fun _ ↦ ?_⟩
      refine ⟨1, fun _ ↦ s₀, IncreasingTuple.singleton (idx j₀), le_rfl, ?_, fun v ↦ ?_⟩
      · have hlast : (⟨((1 : ℕ+) : ℕ) - 1, Nat.sub_lt (1 : ℕ+).pos Nat.one_pos⟩ :
            Fin ((1 : ℕ+) : ℕ)) = j₀ := Fin.ext rfl
        rw [hlast, IncreasingTuple.last_singleton]
      · rw [hline, hc₀, combinatorialWord_one]; rfl
  | succ n ih =>
    have hlen : ((n + 1 : ℕ+) : ℕ) = (n : ℕ) + 1 := PNat.add_coe n 1
    let cInit : Fin (n : ℕ) → Option α := fun j ↦ c (j.castSucc.cast hlen.symm)
    let idxInit : Fin (n : ℕ) → ℕ+ := fun j ↦ idx (j.castSucc.cast hlen.symm)
    let cLast : Option α := c ((Fin.last (n : ℕ)).cast hlen.symm)
    let idxLast : ℕ+ := idx ((Fin.last (n : ℕ)).cast hlen.symm)
    have hidxInit : StrictMono idxInit := fun i j hij ↦
      hidx (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))
    have hstep : ∀ v : α, lineBlockProd embed s₀ (n + 1) c idx v =
        lineBlockProd embed s₀ n cInit idxInit v * (embed (cLast.getD v) idxLast * s₀) := by
      intro v; dsimp only [lineBlockProd]; rw [finProd_castSucc]
      simp only [mul_assoc, cInit, idxInit, cLast, idxLast]
    obtain ⟨ihConst, ihWild⟩ := ih cInit idxInit hidxInit
    have h0eq : (⟨0, (n + 1).pos⟩ : Fin ((n + 1 : ℕ+) : ℕ)) =
        (⟨0, n.pos⟩ : Fin (n : ℕ)).castSucc.cast hlen.symm := Fin.ext rfl
    have hL_eq : (⟨((n + 1 : ℕ+) : ℕ) - 1, Nat.sub_lt (n + 1).pos Nat.one_pos⟩ :
        Fin ((n + 1 : ℕ+) : ℕ)) = (Fin.last (n : ℕ)).cast hlen.symm := Fin.ext (by simp [hlen])
    cases hlast : cLast with
    | some w₀ =>
      refine ⟨fun hno ↦ ?_, fun ⟨j, hj⟩ ↦ ?_⟩
      · obtain ⟨s, hs⟩ := ihConst fun i ↦ hno _
        exact ⟨s * (embed w₀ idxLast * s₀), fun v ↦ by rw [hstep, hs, hlast]; rfl⟩
      · have hjlt : (j : ℕ) < (n : ℕ) := by
          by_contra hge
          have hjlast : j = (Fin.last (n : ℕ)).cast hlen.symm :=
            Fin.ext (by have := j.isLt.trans_eq hlen; simp; omega)
          subst hjlast
          change cLast = none at hj
          rw [hlast] at hj; cases hj
        have hinit : ∃ i, cInit i = none :=
          ⟨⟨j, hjlt⟩, by dsimp only [cInit]; convert hj using 2; exact Fin.ext rfl⟩
        obtain ⟨q, b, u, hfirst, hlastU, hu⟩ := ihWild hinit
        refine ⟨q, Function.update b (Fin.last (q : ℕ))
          (b (Fin.last (q : ℕ)) * (embed w₀ idxLast * s₀)), u, ?_, ?_, fun v ↦ ?_⟩
        · simpa only [h0eq, idxInit] using hfirst
        · refine hlastU.trans (hidx.monotone ?_)
          rw [Fin.le_def]; simp [hlen]
        · rw [hstep, hu, hlast, ← combinatorialWord_mul]; rfl
    | none =>
      refine ⟨fun hno ↦ (hno _ hlast).elim, fun _ ↦ ?_⟩
      by_cases hinit : ∃ i, cInit i = none
      · obtain ⟨q, b, u, hfirst, hlastU, hu⟩ := ihWild hinit
        have hlt : u.last < (IncreasingTuple.singleton idxLast).first := by
          rw [IncreasingTuple.first_singleton]
          refine hlastU.trans_lt (hidx (Fin.lt_def.mpr ?_))
          simp [Nat.sub_lt n.pos Nat.one_pos]
        have hqlen : ((q + 1 : ℕ+) : ℕ) = (q : ℕ) + 1 := PNat.add_coe q 1
        let b' : Fin (((q + 1 : ℕ+) : ℕ) + 1) → S := fun k ↦
          if hk : (k : ℕ) < (q : ℕ) + 1 then b ⟨k, hk⟩ else s₀
        refine ⟨q + 1, b', u.append (IncreasingTuple.singleton idxLast) hlt, ?_, ?_, fun v ↦ ?_⟩
        · rw [IncreasingTuple.first_append]; simpa only [h0eq, idxInit] using hfirst
        · rw [IncreasingTuple.last_append, IncreasingTuple.last_singleton, hL_eq]
        · rw [hstep, hu, hlast, Option.getD_none, combinatorialWord_def, combinatorialWord_def,
            finProd_castSucc]
          have hlast_b' : b' (Fin.last ((q + 1 : ℕ+) : ℕ)) = s₀ := by simp [b']
          have hb_last :
              b' ((Fin.last (q : ℕ)).cast hqlen.symm).castSucc = b (Fin.last (q : ℕ)) := by
            simp only [b', Fin.val_castSucc, Fin.val_cast, Fin.val_last, Nat.lt_add_one,
              ↓reduceDIte]
            rfl
          have hu_last : (u.append (IncreasingTuple.singleton idxLast) hlt)
              ((Fin.last (q : ℕ)).cast hqlen.symm) = idxLast := by
            have hna : ((Fin.last (q : ℕ)).cast hqlen.symm : Fin ((q + 1 : ℕ+) : ℕ)) =
                (Fin.natAdd (q : ℕ) ⟨0, (1 : ℕ+).pos⟩).cast (PNat.add_coe q 1).symm :=
              Fin.ext (by simp)
            rw [hna, IncreasingTuple.append_natAdd]; rfl
          have hpref : (fun i : Fin (q : ℕ) ↦ b' (i.castSucc.cast hqlen.symm).castSucc *
                embed v ((u.append (IncreasingTuple.singleton idxLast) hlt)
                  (i.castSucc.cast hqlen.symm))) =
              (fun i : Fin (q : ℕ) ↦ b i.castSucc * embed v (u i)) := funext fun i ↦ by
            have hca : (i.castSucc.cast hqlen.symm : Fin ((q + 1 : ℕ+) : ℕ)) =
                (Fin.castAdd ((1 : ℕ+) : ℕ) i).cast (PNat.add_coe q 1).symm := Fin.ext rfl
            rw [hca, IncreasingTuple.append_castAdd]
            have hlt' : (((Fin.castAdd ((1 : ℕ+) : ℕ) i).cast
                (PNat.add_coe q 1).symm).castSucc : ℕ) < (q : ℕ) + 1 := by
              simp [i.isLt.trans (Nat.lt_succ_self _)]
            simp only [b', dite_eq_left hlt']
            exact congrArg (· * embed v (u i)) (congrArg b (Fin.ext rfl))
          rw [hlast_b', hb_last, hu_last, hpref]
          simp only [mul_assoc]
      · obtain ⟨s, hs⟩ := ihConst fun i hi ↦ hinit ⟨i, hi⟩
        let b : Fin (((1 : ℕ+) : ℕ) + 1) → S := fun k ↦ if (k : ℕ) = 0 then s else s₀
        refine ⟨1, b, IncreasingTuple.singleton idxLast, ?_, ?_, fun v ↦ ?_⟩
        · rw [IncreasingTuple.first_singleton]
          exact hidx.monotone (Fin.le_def.mpr (by simp))
        · rw [IncreasingTuple.last_singleton, hL_eq]
        · rw [hstep, hs, hlast, Option.getD_none, combinatorialWord_one]
          have hb0 : b ⟨0, Nat.succ_pos ((1 : ℕ+) : ℕ)⟩ = s := rfl
          have hbl : b (Fin.last ((1 : ℕ+) : ℕ)) = s₀ := by simp [b]
          rw [hb0, hbl, mul_assoc]; rfl

private noncomputable def seqOfWord {S α ι : Type*} [Semigroup S] (embed : α → ℕ+ → S) (s₀ : S)
    (L : ℕ+) (e : ι ≃ Fin (L : ℕ)) (w : ι → α) (k : ℕ+) : S :=
  (finProd L fun j ↦ s₀ * embed (w (e.symm j))
    ⟨(L : ℕ) * ((k : ℕ) - 1) + (j : ℕ) + 1, Nat.succ_pos _⟩) * s₀

private lemma seqOfWord_line_eval {S α ι : Type*} [Semigroup S] (embed : α → ℕ+ → S) (s₀ : S)
    (L : ℕ+) (e : ι ≃ Fin (L : ℕ)) (ℓ : Combinatorics.Line α ι) (k : ℕ+) :
    ∃ (q : ℕ+) (b : Fin ((q : ℕ) + 1) → S) (u : IncreasingTuple q),
      (L : ℕ) * ((k : ℕ) - 1) + 1 ≤ (u.first : ℕ) ∧
      (u.last : ℕ) ≤ (L : ℕ) * (k : ℕ) ∧
      ∀ v : α, seqOfWord embed s₀ L e (ℓ v) k = combinatorialWord q b u (embed v) := by
  let idx : Fin (L : ℕ) → ℕ+ :=
    fun j ↦ ⟨(L : ℕ) * ((k : ℕ) - 1) + (j : ℕ) + 1, Nat.succ_pos _⟩
  have hidx : StrictMono idx := fun i j hij ↦ by
    change (L : ℕ) * ((k : ℕ) - 1) + (i : ℕ) + 1 < (L : ℕ) * ((k : ℕ) - 1) + (j : ℕ) + 1
    have : (i : ℕ) < (j : ℕ) := hij
    omega
  have hwild : ∃ j : Fin (L : ℕ), ℓ.idxFun (e.symm j) = none := by
    obtain ⟨i₀, hi₀⟩ := ℓ.proper
    exact ⟨e i₀, by simpa using hi₀⟩
  obtain ⟨q, b, u, hfirst, hlast, hu⟩ :=
    (lineBlockProd_eval embed s₀ L (fun j ↦ ℓ.idxFun (e.symm j)) idx hidx).2 hwild
  refine ⟨q, b, u, hfirst, ?_, fun v ↦ hu v⟩
  refine Nat.le_trans hlast (Nat.le_of_eq ?_)
  change (L : ℕ) * ((k : ℕ) - 1) + ((L : ℕ) - 1) + 1 = (L : ℕ) * (k : ℕ)
  have hL : 1 ≤ (L : ℕ) := L.pos
  have hk : 1 ≤ (k : ℕ) := k.pos
  calc (L : ℕ) * ((k : ℕ) - 1) + ((L : ℕ) - 1) + 1
      = (L : ℕ) * ((k : ℕ) - 1) + (L : ℕ) := by omega
    _ = (L : ℕ) * ((k : ℕ) - 1 + 1) := by rw [Nat.mul_add, mul_one]
    _ = (L : ℕ) * (k : ℕ) := by congr 1; omega

private lemma combinatorialWord_seqOfWord_line {S α ι : Type*} [Semigroup S]
    (embed : α → ℕ+ → S) (s₀ : S) (L : ℕ+) (e : ι ≃ Fin (L : ℕ))
    (ℓ : Combinatorics.Line α ι) :
    ∀ (m : ℕ+) (a : Fin ((m : ℕ) + 1) → S) (t : IncreasingTuple m),
      ∃ (m' : ℕ+) (a' : Fin ((m' : ℕ) + 1) → S) (t' : IncreasingTuple m'),
        (t'.last : ℕ) ≤ (L : ℕ) * (t.last : ℕ) ∧
        ∀ v : α, combinatorialWord m a t (seqOfWord embed s₀ L e (ℓ v)) =
          combinatorialWord m' a' t' (embed v) := by
  intro m
  induction m using PNat.recOn with
  | one =>
    intro a t
    obtain ⟨q, b, u, _, hlast, hu⟩ := seqOfWord_line_eval embed s₀ L e ℓ (t ⟨0, (1 : ℕ+).pos⟩)
    let b₁ : Fin ((q : ℕ) + 1) → S :=
      Function.update b 0 (a ⟨0, Nat.succ_pos ((1 : ℕ+) : ℕ)⟩ * b 0)
    let b₂ : Fin ((q : ℕ) + 1) → S := Function.update b₁ (Fin.last (q : ℕ))
      (b₁ (Fin.last (q : ℕ)) * a (Fin.last ((1 : ℕ+) : ℕ)))
    refine ⟨q, b₂, u, ?_, fun v ↦ ?_⟩
    · have hteq : t ⟨0, (1 : ℕ+).pos⟩ = t.last := by
        rw [IncreasingTuple.last_def]; exact congrArg t (Fin.ext rfl)
      rwa [← hteq]
    · rw [combinatorialWord_one, hu, mul_combinatorialWord, combinatorialWord_mul]
  | succ m ih =>
    intro a t
    have hlen : ((m + 1 : ℕ+) : ℕ) = (m : ℕ) + 1 := PNat.add_coe m 1
    let aInit : Fin ((m : ℕ) + 1) → S := fun i ↦ a (i.castSucc.cast (congrArg (· + 1) hlen).symm)
    let tInit : IncreasingTuple m := ⟨fun i ↦ t (i.castSucc.cast hlen.symm),
      fun _ _ hij ↦ t.strictMono (Fin.lt_def.mpr (by simpa using Fin.lt_def.mp hij))⟩
    obtain ⟨m₁, a₁, u₁, hlast₁, hu₁⟩ := ih aInit tInit
    let kLast : ℕ+ := t ((Fin.last (m : ℕ)).cast hlen.symm)
    obtain ⟨m₂, a₂, u₂, hfirst₂, hlast₂, hu₂⟩ := seqOfWord_line_eval embed s₀ L e ℓ kLast
    have ht_lt : (tInit.last : ℕ) < (kLast : ℕ) := by
      change (t ((⟨(m : ℕ) - 1, Nat.sub_lt m.pos Nat.one_pos⟩ : Fin (m : ℕ)).castSucc.cast
          hlen.symm) : ℕ) < (t ((Fin.last (m : ℕ)).cast hlen.symm) : ℕ)
      exact t.strictMono (Fin.lt_def.mpr (by simp [Nat.sub_lt m.pos Nat.one_pos]))
    have hlink : u₁.last < u₂.first := by
      have hmul_le : (L : ℕ) * (tInit.last : ℕ) ≤ (L : ℕ) * ((kLast : ℕ) - 1) :=
        Nat.mul_le_mul_left (L : ℕ) (by omega)
      change (u₁.last : ℕ) < (u₂.first : ℕ)
      omega
    let a₂' : Fin ((m₂ : ℕ) + 1) → S :=
      Function.update a₂ (Fin.last (m₂ : ℕ))
        (a₂ (Fin.last (m₂ : ℕ)) * a (Fin.last ((m + 1 : ℕ+) : ℕ)))
    refine ⟨m₁ + m₂, spliceCoeffs a₁ a₂', u₁.append u₂ hlink, ?_, fun v ↦ ?_⟩
    · rw [IncreasingTuple.last_append]
      have hteq : t.last = kLast := by
        rw [IncreasingTuple.last_def]; exact congrArg t (Fin.ext (by simp [hlen]))
      rwa [hteq]
    · have hdecomp : combinatorialWord (m + 1) a t (seqOfWord embed s₀ L e (ℓ v)) =
          combinatorialWord m aInit tInit (seqOfWord embed s₀ L e (ℓ v)) *
            (seqOfWord embed s₀ L e (ℓ v) kLast * a (Fin.last ((m + 1 : ℕ+) : ℕ))) := by
        rw [combinatorialWord_def, combinatorialWord_def, finProd_castSucc]
        have halast : aInit (Fin.last (m : ℕ)) =
            a ((Fin.last (m : ℕ)).cast hlen.symm).castSucc := rfl
        have hpref : (fun i : Fin (m : ℕ) ↦
            aInit i.castSucc * seqOfWord embed s₀ L e (ℓ v) (tInit i)) =
            (fun i : Fin (m : ℕ) ↦
              a (i.castSucc.cast hlen.symm).castSucc *
                seqOfWord embed s₀ L e (ℓ v) (t (i.castSucc.cast hlen.symm))) := rfl
        rw [halast, hpref]; simp only [mul_assoc, kLast]
      have hR : combinatorialWord m₂ a₂ u₂ (embed v) * a (Fin.last ((m + 1 : ℕ+) : ℕ)) =
          combinatorialWord m₂ a₂' u₂ (embed v) := combinatorialWord_mul _ _ _ _ _
      rw [hdecomp, hu₁, hu₂, hR, combinatorialWord_mul_combinatorialWord]

/-- **Finite partition regularity of combinatorial $J$ sets**: if $A_1 \cup A_2$ is a $J$ set in
a semigroup $S$, then either $A_1$ is a $J$ set or $A_2$ is a $J$ set. -/
theorem IsJSet.mem_or_mem_of_union {S : Type*} [Semigroup S] {A₁ A₂ : Set S}
    (h : IsJSet (A₁ ∪ A₂)) : IsJSet A₁ ∨ IsJSet A₂ := by
  classical
  by_contra hnot
  rw [not_or] at hnot
  obtain ⟨h₁, h₂⟩ := hnot
  rw [isJSet_iff] at h₁ h₂
  push Not at h₁ h₂
  obtain ⟨F₁, hF₁⟩ := h₁
  obtain ⟨F₂, hF₂⟩ := h₂
  obtain ⟨f₀, hf₀⟩ := F₁.nonempty
  let s₀ : S := f₀ 1
  let F : NonemptyFinset (ℕ+ → S) := F₁ ∪ F₂
  let α : Type _ := { f : ℕ+ → S // f ∈ (F : Finset (ℕ+ → S)) }
  have hα_ne : Nonempty α := ⟨⟨f₀, NonemptyFinset.mem_coe.mpr (NonemptyFinset.mem_union.mpr
    (Or.inl hf₀))⟩⟩
  obtain ⟨ι, hιfin, hι⟩ := Combinatorics.Line.exists_mono_in_high_dimension α (Fin 2)
  have hι_ne : Nonempty ι := by
    obtain ⟨ℓ, _⟩ := hι (fun _ ↦ (0 : Fin 2))
    exact ⟨ℓ.proper.choose⟩
  have hL_pos : 0 < Fintype.card ι := Fintype.card_pos
  let L : ℕ+ := ⟨Fintype.card ι, hL_pos⟩
  let e : ι ≃ Fin (L : ℕ) := Fintype.equivFin ι
  let G : NonemptyFinset (ℕ+ → S) :=
    ⟨Finset.univ.image (seqOfWord (Subtype.val : α → ℕ+ → S) s₀ L e),
      Finset.univ_nonempty.image (seqOfWord (Subtype.val : α → ℕ+ → S) s₀ L e)⟩
  obtain ⟨m, a, t, hG⟩ := isJSet_iff.mp h G
  have hmem : ∀ w : ι → α,
      combinatorialWord m a t (seqOfWord (Subtype.val : α → ℕ+ → S) s₀ L e w) ∈ A₁ ∪ A₂ :=
    fun w ↦ hG _ (Finset.mem_image_of_mem _ (Finset.mem_univ w))
  let C : (ι → α) → Fin 2 := fun w ↦
    if combinatorialWord m a t (seqOfWord (Subtype.val : α → ℕ+ → S) s₀ L e w) ∈ A₁ then 0 else 1
  obtain ⟨ℓ, c, hc⟩ := hι C
  obtain ⟨m', a', t', _, hline⟩ :=
    combinatorialWord_seqOfWord_line (Subtype.val : α → ℕ+ → S) s₀ L e ℓ m a t
  by_cases hc0 : c = 0
  · subst hc0
    obtain ⟨f, hf, hnotA₁⟩ := hF₁ m' a' t'
    let v : α := ⟨f, NonemptyFinset.mem_coe.mpr (NonemptyFinset.mem_union.mpr (Or.inl hf))⟩
    have hCv := hc v
    dsimp only [C] at hCv
    split_ifs at hCv with hA₁
    · exact hnotA₁ (hline v ▸ hA₁)
    · exact Nat.one_ne_zero (congrArg Fin.val hCv)
  · have hc1 : c = 1 := Fin.ext (by
      have hc_lt : (c : ℕ) < 2 := c.isLt
      have hc_ne : (c : ℕ) ≠ 0 := fun h ↦ hc0 (Fin.ext h)
      omega)
    subst hc1
    obtain ⟨f, hf, hnotA₂⟩ := hF₂ m' a' t'
    let v : α := ⟨f, NonemptyFinset.mem_coe.mpr (NonemptyFinset.mem_union.mpr (Or.inr hf))⟩
    have hCv := hc v
    dsimp only [C] at hCv
    split_ifs at hCv with hA₁
    · exact Nat.zero_ne_one (congrArg Fin.val hCv)
    · have hA₂ : combinatorialWord m a t (seqOfWord (Subtype.val : α → ℕ+ → S) s₀ L e (ℓ v)) ∈ A₂ :=
        (hmem (ℓ v)).resolve_left hA₁
      exact hnotA₂ (hline v ▸ hA₂)

/-- A binary union $A_1 \cup A_2$ is a $J$ set if and only if $A_1$ is a $J$ set or $A_2$ is a
$J$ set. -/
theorem isJSet_union_iff {S : Type*} [Semigroup S] {A₁ A₂ : Set S} :
    IsJSet (A₁ ∪ A₂) ↔ IsJSet A₁ ∨ IsJSet A₂ :=
  ⟨IsJSet.mem_or_mem_of_union,
    fun h ↦ h.elim (fun h₁ ↦ h₁.mono Set.subset_union_left)
      (fun h₂ ↦ h₂.mono Set.subset_union_right)⟩

/-- In a nonempty semigroup $S$, if a finite indexed union $\bigcup_{i \in s} A_i$ is a $J$ set,
then some $A_i$ ($i \in s$) is a $J$ set. -/
theorem IsJSet.biUnion_finset {S : Type*} [Semigroup S] [Nonempty S] {ι : Type*}
    (s : Finset ι) (A : ι → Set S) (hU : IsJSet (⋃ i ∈ s, A i)) :
    ∃ i ∈ s, IsJSet (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty] at hU
    exact absurd hU not_isJSet_empty
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert] at hU
    rcases hU.mem_or_mem_of_union with hA | hS
    · exact ⟨a, Finset.mem_insert_self a s, hA⟩
    · obtain ⟨i, his, hi⟩ := ih hS
      exact ⟨i, Finset.mem_insert_of_mem his, hi⟩

/-- In a nonempty semigroup $S$, if the union of a finite family $\mathcal{A}$ of subsets is a
$J$ set, then some $A \in \mathcal{A}$ is a $J$ set. -/
theorem IsJSet.sUnion_finite {S : Type*} [Semigroup S] [Nonempty S] {𝒜 : Set (Set S)}
    (h𝒜 : 𝒜.Finite) (hU : IsJSet (⋃₀ 𝒜)) : ∃ A ∈ 𝒜, IsJSet A := by
  induction 𝒜, h𝒜 using Set.Finite.induction_on with
  | empty =>
    rw [Set.sUnion_empty] at hU
    exact absurd hU not_isJSet_empty
  | @insert A 𝒜 _ _ ih =>
    rw [Set.sUnion_insert] at hU
    rcases hU.mem_or_mem_of_union with hA | h𝒜'
    · exact ⟨A, Set.mem_insert A 𝒜, hA⟩
    · obtain ⟨B, hB, hBJ⟩ := ih h𝒜'
      exact ⟨B, Set.mem_insert_of_mem A hB, hBJ⟩

/-- Partition regularity of $J$ sets under finite colorings of a nonempty semigroup $S$: for every
$J$ set $A \subseteq S$ and finite coloring $f : S \to \iota$, some color class
$A \cap f^{-1}(\{i\})$ is a $J$ set. -/
theorem IsJSet.exists_isJSet_inter_of_finite_partition {S : Type*} [Semigroup S] [Nonempty S]
    {A : Set S} (hA : IsJSet A) {ι : Type*} [Finite ι] (f : S → ι) :
    ∃ i : ι, IsJSet (A ∩ { x : S | f x = i }) := by
  have hcov : A ⊆ ⋃₀ Set.range fun i : ι ↦ A ∩ { x : S | f x = i } :=
    fun x hx ↦ ⟨A ∩ { y : S | f y = f x }, ⟨f x, rfl⟩, hx, rfl⟩
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := IsJSet.sUnion_finite (Set.finite_range _) (hA.mono hcov)
  exact ⟨i, hi⟩

end PartitionRegular

/-! ### 2. Concrete `[Nontrivial]` Parity Witnesses on `(ℕ, *)` -/

section Witnesses

/-- In `(ℕ, *)`, the even natural numbers form a combinatorial $J$ set. -/
theorem isJSet_even_nat_mul : IsJSet { n : ℕ | Even n } :=
  isJSet_iff.mpr fun _ ↦ ⟨1, fun _ ↦ 0, IncreasingTuple.singleton 1, fun _ _ ↦ by
    rw [combinatorialWord_one]; simp⟩

/-- In `(ℕ, *)`, the odd natural numbers do not form a combinatorial $J$ set. -/
theorem not_isJSet_odd_nat_mul : ¬ IsJSet { n : ℕ | Odd n } := by
  intro hJ
  obtain ⟨m, a, t, h⟩ := isJSet_iff.mp hJ
    (NonemptyFinset.singleton (fun _ : ℕ+ ↦ (0 : ℕ)))
  have hmem : combinatorialWord m a t (fun _ ↦ (0 : ℕ)) ∈ ({ n : ℕ | Odd n } : Set ℕ) :=
    h _ (Finset.mem_singleton_self _)
  have hzero : combinatorialWord m a t (fun _ ↦ (0 : ℕ)) = 0 := by
    rw [combinatorialWord_def]
    cases m using PNat.recOn with
    | one => simp only [finProd_one, mul_zero, zero_mul]
    | succ n => rw [finProd_succ]; simp
  rw [hzero] at hmem
  exact Nat.not_odd_zero hmem

end Witnesses

end Semigroup

end
