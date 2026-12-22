module

public import PaperLib.ModelTheory.Stability.MutualAlgebraicity.QuantifierElimination
import Mathlib.Data.Set.Finite.Lattice

/-!
# Pairwise Disjoint Families and Positive-Conjunction Criterion

Laskowski's disjoint-tuples lemma (`lemma:ma2`, Laskowski 2009 Lemma 3.1) and the
Laskowski--Terry positive-conjunction mutual algebraicity lemma (`lemma:ma1`, Laskowski--Terry 2020
Lemma A.1), together with the elementary dichotomy between `N` pairwise-disjoint tuples and a
finite coordinate-hitting cover for arbitrary sets of `n`-tuples.

## Main declarations

- `PaperLib.FirstOrder.Language.Formula.exists_pairwiseDisjoint_or_finite_cover`: any
  `S : Set (Fin n → M)` either contains `N` pairwise-disjoint tuples or intersects some finite
  `F : Finset M` at every element of `S`.
- `PaperLib.FirstOrder.Language.Formula.exists_pairwiseDisjoint_of_infinite`: every mutually
  algebraic formula with an infinite solution set admits an infinite pairwise-disjoint sequence of
  solutions.
- `PaperLib.FirstOrder.Language.Formula.isMutuallyAlgebraic_posConj_of_pairwiseDisjoint`: if a
  conjunction `⋀ pos ∧ ⋀ ¬ neg` of mutually algebraic literals is mutually algebraic and admits an
  infinite pairwise-disjoint sequence of solutions, then its positive part `⋀ pos` is already
  mutually algebraic.
- `PaperLib.FirstOrder.Language.Formula.isMutuallyAlgebraic_posConj_of_infinite`: variant assuming
  only that the full literal conjunction has an infinite solution set.

## References

* Patrick Lutz, James Walsh, *A theory satisfying a strong version of Tennenbaum's theorem*,
  arXiv:2309.11598 (2023) (source licensed under CC BY 4.0).
-/

public section

universe u v w

open FirstOrder FirstOrder.Language

namespace PaperLib.FirstOrder.Language

namespace Formula

section DisjointTuples

variable {L : Language.{u, v}} {M : Type w}

/-- Every subset `S : Set (Fin n → M)` either contains `N` pairwise-disjoint tuples or is covered
by the coordinate-hitting sets of some finite `F : Finset M`. -/
theorem exists_pairwiseDisjoint_or_finite_cover {n : ℕ} (S : Set (Fin n → M)) (N : ℕ) :
    (∃ f : Fin N → (Fin n → M),
      (∀ r : Fin N, f r ∈ S) ∧
      ∀ r₁ r₂ : Fin N, r₁ ≠ r₂ → ∀ i₁ i₂ : Fin n, f r₁ i₁ ≠ f r₂ i₂) ∨
    (∃ F : Finset M, ∀ a ∈ S, ∃ i : Fin n, a i ∈ F) := by
  classical
  induction N with
  | zero =>
    left; exact ⟨Fin.elim0, fun r ↦ r.elim0, fun r₁ _ _ ↦ r₁.elim0⟩
  | succ N ih =>
    rcases ih with ⟨f, hfS, hdisj⟩ | ⟨F, hF⟩
    · let F : Finset M := Finset.univ.biUnion fun r : Fin N ↦ Finset.univ.image (f r)
      by_cases hhit : ∀ a ∈ S, ∃ i : Fin n, a i ∈ F
      · right; exact ⟨F, hhit⟩
      · push Not at hhit
        obtain ⟨a, haS, haF⟩ := hhit
        left
        refine ⟨Fin.snoc f a, fun r ↦ ?_, fun r₁ r₂ hne i₁ i₂ hEq ↦ ?_⟩
        · rcases Fin.eq_castSucc_or_eq_last r with ⟨r', rfl⟩ | rfl
          · simpa [Fin.snoc_castSucc] using hfS r'
          · simpa [Fin.snoc_last] using haS
        · rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨r₁', rfl⟩ | rfl <;>
            rcases Fin.eq_castSucc_or_eq_last r₂ with ⟨r₂', rfl⟩ | rfl
          · simp only [Fin.snoc_castSucc] at hEq
            exact hdisj r₁' r₂' (fun h ↦ hne (congrArg Fin.castSucc h)) i₁ i₂ hEq
          · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hEq
            exact haF i₂ (Finset.mem_biUnion.mpr ⟨r₁', Finset.mem_univ _,
              Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hEq⟩⟩)
          · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
            exact haF i₁ (Finset.mem_biUnion.mpr ⟨r₂', Finset.mem_univ _,
              Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, hEq.symm⟩⟩)
          · exact False.elim (hne rfl)
    · right; exact ⟨F, hF⟩

private lemma finite_realize_coord_eq [L.Structure M] {n : ℕ} {φ : L[[M]].Formula (Fin n)}
    (hφ : IsMutuallyAlgebraic M φ) (i₀ : Fin n) (c : M) :
    ({a : Fin n → M | φ.Realize a ∧ a i₀ = c}).Finite := by
  classical
  match n with
  | 0 => exact i₀.elim0
  | 1 =>
    refine Set.Subsingleton.finite fun a ha b hb ↦ ?_
    ext i; rw [Fin.eq_zero i, Fin.eq_zero i₀] at *; exact ha.2.trans hb.2.symm
  | m' + 2 =>
    obtain ⟨k, hk⟩ := hφ
    let S : Set (Fin (m' + 2)) := {i₀}
    have hS : S.Nonempty := ⟨i₀, rfl⟩
    let j₀ : Fin (m' + 2) := if i₀ = ⟨0, by omega⟩ then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hj₀ : j₀ ∉ S := by
      intro heq; change j₀ = i₀ at heq; dsimp only [j₀] at heq; split_ifs at heq with h
      · rw [h] at heq; exact absurd (Fin.mk.inj heq) (by decide)
      · exact h heq.symm
    have hSc : (Sᶜ : Set (Fin (m' + 2))).Nonempty := ⟨j₀, hj₀⟩
    let a₀ : ↥S → M := fun _ ↦ c
    let proj (a : Fin (m' + 2) → M) : ↥(Sᶜ : Set (Fin (m' + 2))) → M := fun ⟨i, _⟩ ↦ a i
    have hinj : Set.InjOn proj {a : Fin (m' + 2) → M | φ.Realize a ∧ a i₀ = c} := by
      rintro a ⟨_, ha⟩ b ⟨_, hb⟩ hEq
      ext i; by_cases hi : i ∈ S
      · obtain rfl : i = i₀ := hi; exact ha.trans hb.symm
      · exact congrFun hEq ⟨i, hi⟩
    have hfinImg : (proj '' {a : Fin (m' + 2) → M | φ.Realize a ∧ a i₀ = c}).Finite := by
      refine Set.finite_of_encard_le_coe ((Set.encard_mono ?_).trans (hk S hS hSc a₀))
      rintro _ ⟨a, ⟨haφ, haeq⟩, rfl⟩
      have hEq : a = patchTuple S a₀ (proj a) := by
        ext i; by_cases hi : i ∈ S
        · obtain rfl : i = i₀ := hi
          simp [patchTuple_of_mem _ _ (show i ∈ S from rfl), a₀, haeq]
        · simp [patchTuple_of_notMem _ _ hi, proj]
      change φ.Realize (patchTuple S a₀ (proj a)); rwa [← hEq]
    exact hfinImg.of_finite_image hinj

private noncomputable def disjointSeqStep [L.Structure M] [DecidableEq M] {n : ℕ}
    {φ : L[[M]].Formula (Fin n)}
    (hex : ∀ F : Finset M, ∃ a : Fin n → M, φ.Realize a ∧ ∀ i : Fin n, a i ∉ F) :
    (k : ℕ) → Σ' (g : Fin k → (Fin n → M)),
      (∀ r : Fin k, φ.Realize (g r)) ∧
      ∀ r₁ r₂ : Fin k, r₁ ≠ r₂ → ∀ i₁ i₂ : Fin n, g r₁ i₁ ≠ g r₂ i₂
  | 0 => ⟨Fin.elim0, fun r ↦ r.elim0, fun r₁ _ _ ↦ r₁.elim0⟩
  | k + 1 =>
    let prev := disjointSeqStep hex k
    let F : Finset M := Finset.univ.biUnion fun r : Fin k ↦ Finset.univ.image (prev.1 r)
    let a := Classical.choose (hex F)
    have ha := Classical.choose_spec (hex F)
    ⟨Fin.snoc prev.1 a,
      fun r ↦ Fin.lastCases (by simpa [Fin.snoc_last] using ha.1)
        (fun r' ↦ by simpa [Fin.snoc_castSucc] using prev.2.1 r') r,
      fun r₁ r₂ hne i₁ i₂ hEq ↦ by
        rcases Fin.eq_castSucc_or_eq_last r₁ with ⟨r₁', rfl⟩ | rfl <;>
          rcases Fin.eq_castSucc_or_eq_last r₂ with ⟨r₂', rfl⟩ | rfl
        · simp only [Fin.snoc_castSucc] at hEq
          exact prev.2.2 r₁' r₂' (fun h ↦ hne (congrArg Fin.castSucc h)) i₁ i₂ hEq
        · simp only [Fin.snoc_castSucc, Fin.snoc_last] at hEq
          exact ha.2 i₂ (Finset.mem_biUnion.mpr ⟨r₁', Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i₁, Finset.mem_univ _, hEq⟩⟩)
        · simp only [Fin.snoc_last, Fin.snoc_castSucc] at hEq
          exact ha.2 i₁ (Finset.mem_biUnion.mpr ⟨r₂', Finset.mem_univ _,
            Finset.mem_image.mpr ⟨i₂, Finset.mem_univ _, hEq.symm⟩⟩)
        · exact False.elim (hne rfl)⟩

/-- **Laskowski's disjoint-tuples lemma (Laskowski 2009, Lemma 3.1)**: if `φ : L[[M]].Formula
(Fin n)` is mutually algebraic over `M` and has infinitely many realizations in `M^n`, then it has
an infinite sequence of pairwise-disjoint realizations. -/
theorem exists_pairwiseDisjoint_of_infinite [L.Structure M] {n : ℕ} {φ : L[[M]].Formula (Fin n)}
    (hφ : IsMutuallyAlgebraic M φ) (hinf : {a : Fin n → M | φ.Realize a}.Infinite) :
    ∃ f : ℕ → (Fin n → M),
      (∀ t : ℕ, φ.Realize (f t)) ∧
      ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ∀ i₁ i₂ : Fin n, f t₁ i₁ ≠ f t₂ i₂ := by
  classical
  have hex_avoid : ∀ (F : Finset M),
      ∃ a : Fin n → M, φ.Realize a ∧ ∀ i : Fin n, a i ∉ F := fun F ↦ by
    have hcov : (⋃ p ∈ (Finset.univ : Finset (Fin n)).product F,
        {a : Fin n → M | φ.Realize a ∧ a p.1 = p.2}).Finite :=
      Set.Finite.biUnion (Finset.finite_toSet _) fun p _ ↦ finite_realize_coord_eq hφ p.1 p.2
    obtain ⟨a, haφ, haBad⟩ := (hinf.sdiff hcov).nonempty
    refine ⟨a, haφ, fun i hiF ↦ haBad (Set.mem_iUnion₂.mpr ⟨(i, a i), ?_, haφ, rfl⟩)⟩
    exact Finset.mem_product.mpr ⟨Finset.mem_univ i, hiF⟩
  let step := disjointSeqStep hex_avoid
  let f : ℕ → (Fin n → M) := fun t ↦ (step (t + 1)).1 (Fin.last t)
  have hprefix : ∀ (k : ℕ) (t : ℕ) (ht : t < k), (step k).1 ⟨t, ht⟩ = f t := by
    intro k; induction k with
    | zero => intro _ ht; exact absurd ht (Nat.not_lt_zero _)
    | succ k ih =>
      intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.mp ht with ht' | rfl
      · have hcast : (⟨t, ht⟩ : Fin (k + 1)) = (⟨t, ht'⟩ : Fin k).castSucc := rfl
        rw [hcast]
        dsimp only [step, disjointSeqStep]
        rw [Fin.snoc_castSucc]; exact ih t ht'
      · rfl
  refine ⟨f, fun t ↦ (step (t + 1)).2.1 (Fin.last t), fun t₁ t₂ hne i₁ i₂ hEq ↦ ?_⟩
  let N := max t₁ t₂ + 1
  have h₁ : t₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
  have h₂ : t₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
  rw [← hprefix N t₁ h₁, ← hprefix N t₂ h₂] at hEq
  exact (step N).2.2 ⟨t₁, h₁⟩ ⟨t₂, h₂⟩ (fun h ↦ hne (Fin.mk.inj h)) i₁ i₂ hEq

/-- **Laskowski--Terry Lemma A.1**: if a conjunction `posConj ⊓ negConj` of mutually algebraic
literals is itself mutually algebraic over `M` and its solution set contains an infinite
pairwise-disjoint sequence of tuples, then its positive part `posConj` is already mutually
algebraic over `M`. -/
theorem isMutuallyAlgebraic_posConj_of_pairwiseDisjoint [L.Structure M] {n : ℕ}
    (pos neg : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n)))
    (hposMA : ∀ e ∈ pos, IsMutuallyAlgebraic M e.2.1)
    (hnegMA : ∀ e ∈ neg, IsMutuallyAlgebraic M e.2.1)
    (hfullMA : Formula.IsMutuallyAlgebraic M
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
        BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2))))
    (f : ℕ → (Fin n → M))
    (hfSat : ∀ t : ℕ, Formula.Realize
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
        BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2))) (f t))
    (hfDisj : ∀ t₁ t₂ : ℕ, t₁ ≠ t₂ → ∀ i₁ i₂ : Fin n, f t₁ i₁ ≠ f t₂ i₂) :
    Formula.IsMutuallyAlgebraic M
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2)) := by
  classical
  match n with
  | 0 => exact isMutuallyAlgebraic_of_subsingleton _
  | 1 => exact isMutuallyAlgebraic_of_subsingleton _
  | m' + 2 =>
    refine isMutuallyAlgebraic_of_connected_hypergraph pos hposMA ?_
    intro A hAne hAc
    by_contra hnocross
    push Not at hnocross
    let S : Set (Fin (m' + 2)) := (A : Set (Fin (m' + 2)))
    have hS : S.Nonempty := hAne
    obtain ⟨j₀, hj₀⟩ := hAc
    have hSc : (Sᶜ : Set (Fin (m' + 2))).Nonempty := ⟨j₀, (Finset.mem_sdiff.mp hj₀).2⟩
    let p : ℕ → Fin (m' + 2) → M :=
      patchTuple S (fun ⟨v, _⟩ ↦ f 0 v) ∘ fun t ⟨v, _⟩ ↦ f t v
    have hpos_p : ∀ t : ℕ, ∀ e ∈ pos, e.2.1.Realize (p t ∘ ⇑e.2.2) := fun t e he ↦ by
      have hnot : (∀ i : Fin e.1, e.2.2 i ∈ A) ∨ (∀ i : Fin e.1, e.2.2 i ∉ A) := by
        by_cases hin : ∃ i : Fin e.1, e.2.2 i ∈ A
        · left; exact hnocross e he hin
        · right; push Not at hin; exact hin
      have hsat_t := BoundedFormula.realize_inf.mp (hfSat t)
      have hsat_0 := BoundedFormula.realize_inf.mp (hfSat 0)
      rcases hnot with hin | hout
      · have hEq : p t ∘ ⇑e.2.2 = f 0 ∘ ⇑e.2.2 := by
          ext i; dsimp only [p, Function.comp_apply]
          rw [patchTuple_of_mem _ _ (show e.2.2 i ∈ S from hin i)]
        rw [hEq]
        have h1 : (e.2.1.relabel ⇑e.2.2).Realize (f 0) := by
          have := hsat_0.1; simp only [BoundedFormula.realize_listInf, List.mem_map] at this
          exact this _ ⟨e, he, rfl⟩
        rwa [Formula.realize_relabel] at h1
      · have hEq : p t ∘ ⇑e.2.2 = f t ∘ ⇑e.2.2 := by
          ext i; dsimp only [p, Function.comp_apply]
          rw [patchTuple_of_notMem _ _ (show e.2.2 i ∉ S from hout i)]
        rw [hEq]
        have h1 : (e.2.1.relabel ⇑e.2.2).Realize (f t) := by
          have := hsat_t.1; simp only [BoundedFormula.realize_listInf, List.mem_map] at this
          exact this _ ⟨e, he, rfl⟩
        rwa [Formula.realize_relabel] at h1
    have hneg_fin : ∀ e ∈ neg, ({t : ℕ | e.2.1.Realize (p t ∘ ⇑e.2.2)}).Finite := by
      intro e he
      by_cases hin : ∀ i : Fin e.1, e.2.2 i ∈ A
      · have hEq : ∀ t : ℕ, p t ∘ ⇑e.2.2 = f 0 ∘ ⇑e.2.2 := fun t ↦ by
          ext i; dsimp only [p, Function.comp_apply]
          rw [patchTuple_of_mem _ _ (show e.2.2 i ∈ S from hin i)]
        have hfalse : ¬ e.2.1.Realize (f 0 ∘ ⇑e.2.2) := by
          have h0 := (BoundedFormula.realize_inf.mp (hfSat 0)).2
          simp only [BoundedFormula.realize_listInf, List.mem_map] at h0
          have h1 := h0 _ ⟨e, he, rfl⟩
          change ¬ (e.2.1.relabel ⇑e.2.2).Realize (f 0) at h1
          rwa [Formula.realize_relabel] at h1
        have hemp : {t : ℕ | e.2.1.Realize (p t ∘ ⇑e.2.2)} = ∅ :=
          Set.eq_empty_of_forall_notMem fun t ht ↦ hfalse (by rwa [← hEq t])
        rw [hemp]; exact Set.finite_empty
      · by_cases hout : ∀ i : Fin e.1, e.2.2 i ∉ A
        · have hEq : ∀ t : ℕ, p t ∘ ⇑e.2.2 = f t ∘ ⇑e.2.2 := fun t ↦ by
            ext i; dsimp only [p, Function.comp_apply]
            rw [patchTuple_of_notMem _ _ (show e.2.2 i ∉ S from hout i)]
          have hfalse : ∀ t : ℕ, ¬ e.2.1.Realize (f t ∘ ⇑e.2.2) := fun t ↦ by
            have ht := (BoundedFormula.realize_inf.mp (hfSat t)).2
            simp only [BoundedFormula.realize_listInf, List.mem_map] at ht
            have h1 := ht _ ⟨e, he, rfl⟩
            change ¬ (e.2.1.relabel ⇑e.2.2).Realize (f t) at h1
            rwa [Formula.realize_relabel] at h1
          have hemp : {t : ℕ | e.2.1.Realize (p t ∘ ⇑e.2.2)} = ∅ :=
            Set.eq_empty_of_forall_notMem fun t ht ↦ hfalse t (by rwa [← hEq t])
          rw [hemp]; exact Set.finite_empty
        · push Not at hin hout
          obtain ⟨i₀, hi₀⟩ := hout
          obtain ⟨j₁, hj₁⟩ := hin
          obtain ⟨k, hk⟩ := hnegMA e he
          let S_e : Set (Fin e.1) := {i : Fin e.1 | e.2.2 i ∈ S}
          have hSe : S_e.Nonempty := ⟨i₀, hi₀⟩
          have hSec : (S_eᶜ : Set (Fin e.1)).Nonempty := ⟨j₁, hj₁⟩
          let a₀_e : ↥S_e → M := fun ⟨i, _⟩ ↦ f 0 (e.2.2 i)
          let lift_e (t : ℕ) : ↥(S_eᶜ : Set (Fin e.1)) → M := fun ⟨i, _⟩ ↦ f t (e.2.2 i)
          have hinj_e : Function.Injective lift_e := fun t₁ t₂ hEq ↦ by
            by_contra hne
            exact hfDisj t₁ t₂ hne (e.2.2 j₁) (e.2.2 j₁) (congrFun hEq ⟨j₁, hj₁⟩)
          have hle_e : (lift_e '' {t : ℕ | e.2.1.Realize (p t ∘ ⇑e.2.2)}).encard ≤ k := by
            refine (Set.encard_mono ?_).trans (hk S_e hSe hSec a₀_e)
            rintro _ ⟨t, ht, rfl⟩
            have hEq : p t ∘ ⇑e.2.2 = patchTuple S_e a₀_e (lift_e t) := by
              ext i; dsimp only [p, Function.comp_apply]
              by_cases hi : i ∈ S_e
              · simp [patchTuple_of_mem _ _ (show e.2.2 i ∈ S from hi),
                  patchTuple_of_mem _ _ hi, a₀_e]
              · simp [patchTuple_of_notMem _ _ (show e.2.2 i ∉ S from hi),
                  patchTuple_of_notMem _ _ hi, lift_e]
            change e.2.1.Realize (patchTuple S_e a₀_e (lift_e t)); rwa [← hEq]
          exact (Set.finite_of_encard_le_coe hle_e).of_finite_image hinj_e.injOn
    have hbadFin : (⋃ e ∈ neg, {t : ℕ | e.2.1.Realize (p t ∘ ⇑e.2.2)}).Finite :=
      Set.Finite.biUnion neg.finite_toSet hneg_fin
    have hgoodInf : ({t : ℕ | Formula.Realize
        (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
          BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2)))
        (p t)}).Infinite := by
      refine (Set.infinite_univ.sdiff hbadFin).mono fun t ht ↦ ?_
      change BoundedFormula.Realize
        (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
          BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2)))
        (p t) default
      rw [BoundedFormula.realize_inf]
      constructor
      · simp only [BoundedFormula.realize_listInf, List.mem_map]
        rintro _ ⟨e, he, rfl⟩
        change (e.2.1.relabel ⇑e.2.2).Realize (p t)
        rw [Formula.realize_relabel]; exact hpos_p t e he
      · simp only [BoundedFormula.realize_listInf, List.mem_map]
        rintro _ ⟨e, he, rfl⟩
        change ¬ (e.2.1.relabel ⇑e.2.2).Realize (p t)
        rw [Formula.realize_relabel]
        exact fun hsat ↦ ht.2 (Set.mem_iUnion₂.mpr ⟨e, he, hsat⟩)
    obtain ⟨K, hK⟩ := hfullMA
    let a₀_S : ↥S → M := fun ⟨v, _⟩ ↦ f 0 v
    let lift_S (t : ℕ) : ↥(Sᶜ : Set (Fin (m' + 2))) → M := fun ⟨v, _⟩ ↦ f t v
    have hinj_S : Function.Injective lift_S := fun t₁ t₂ hEq ↦ by
      by_contra hne
      exact hfDisj t₁ t₂ hne j₀ j₀ (congrFun hEq ⟨j₀, (Finset.mem_sdiff.mp hj₀).2⟩)
    have hfinImg : (lift_S '' {t : ℕ | Formula.Realize
        (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
          BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2)))
        (p t)}).Finite := by
      refine Set.finite_of_encard_le_coe ((Set.encard_mono ?_).trans (hK S hS hSc a₀_S))
      rintro _ ⟨t, ht, rfl⟩; exact ht
    exact hgoodInf (hfinImg.of_finite_image hinj_S.injOn)

/-- Variant of `isMutuallyAlgebraic_posConj_of_pairwiseDisjoint` requiring only that the full
literal conjunction has infinitely many realizations in `M^n`. -/
theorem isMutuallyAlgebraic_posConj_of_infinite [L.Structure M] {n : ℕ}
    (pos neg : List (Σ m : ℕ, L[[M]].Formula (Fin m) × (Fin m ↪ Fin n)))
    (hposMA : ∀ e ∈ pos, IsMutuallyAlgebraic M e.2.1)
    (hnegMA : ∀ e ∈ neg, IsMutuallyAlgebraic M e.2.1)
    (hfullMA : Formula.IsMutuallyAlgebraic M
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
        BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2))))
    (hinf : {a : Fin n → M | Formula.Realize
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2) ⊓
        BoundedFormula.listInf (neg.map fun e ↦ ∼(e.2.1.relabel ⇑e.2.2))) a}.Infinite) :
    Formula.IsMutuallyAlgebraic M
      (BoundedFormula.listInf (pos.map fun e ↦ e.2.1.relabel ⇑e.2.2)) := by
  obtain ⟨f, hfSat, hfDisj⟩ := exists_pairwiseDisjoint_of_infinite hfullMA hinf
  exact isMutuallyAlgebraic_posConj_of_pairwiseDisjoint pos neg hposMA hnegMA hfullMA f hfSat hfDisj

end DisjointTuples

end Formula

end PaperLib.FirstOrder.Language
