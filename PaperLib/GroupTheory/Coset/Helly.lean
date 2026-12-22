module

public import PaperLib.GroupTheory.Coset.Affine
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Algebra.Group.ClosedSubgroup

import Mathlib.Topology.Instances.AddCircle.DenseSubgroup
import TauCeti.Analysis.Complex.RootsOfUnity.Circle

/-!
# Helly-Type Theorems for Cosets of Integers and the Circle Group

This module establishes Helly-type intersection theorems for cosets in $\mathbb{Z}$ and closed
cosets in the unit circle group $S^1$, together with sharpness witnesses demonstrating that
finiteness in $\mathbb{Z}$ and topological closedness in $S^1$ cannot be omitted:

1. **Integer cosets**: any pairwise intersecting finite family of additive cosets in $\mathbb{Z}$
   has nonempty total intersection, proved via a three-coset Bézout intersection lemma and size
   reduction. Finiteness is essential, as shown by an antitone sequence of cosets
   of $4^n \mathbb{Z}$ with empty countable intersection.
2. **Closed subgroups and cosets of `Circle`**: every closed subgroup of `Circle` is either `⊤` or
   a finite cyclic subgroup `Subgroup.zpowers α` (`orderOf α ≠ 0`), and hence every closed coset of
   `Circle` is either `Set.univ` or finite.
3. **Circle Helly theorem**: any pairwise intersecting (possibly infinite) family of closed cosets
   in `Circle` has nonempty total intersection, proved by reducing three-coset intersections to
   $\mathbb{Z}$ via roots of unity and passing from finite subfamilies to arbitrary families via
   compactness of `Circle`. Closedness is essential, as witnessed by three pairwise intersecting
   (non-closed) cosets in `Circle` with empty triple intersection.

## Main declarations

- `AddSubgroup.zmultiples_inter_vadd_zmultiples_nonempty`,
  `AddSubgroup.inter_inter_nonempty_of_isAddCoset`,
  `AddSubgroup.sInter_nonempty_of_finite_isAddCoset`,
  `AddSubgroup.iInter_nonempty_of_finite_isAddCoset`: Helly-type intersection theorems for finite
  families of additive cosets of `ℤ`.
- `AddSubgroup.hellySharpnessIntOffset`, `AddSubgroup.hellySharpnessIntCoset`,
  `AddSubgroup.isAddCoset_hellySharpnessIntCoset`, `AddSubgroup.antitone_hellySharpnessIntCoset`,
  `AddSubgroup.pairwise_nonempty_inter_hellySharpnessIntCoset`,
  `AddSubgroup.iInter_hellySharpnessIntCoset_eq_empty`,
  `AddSubgroup.exists_countable_isAddCoset_pairwise_inter_iInter_empty`: countable sharpness
  witness in `ℤ`.
- `Circle.eq_top_or_exists_zpowers_finite_of_isClosed`, `Circle.eq_top_or_finite_of_isClosed`,
  `Circle.isClosed_leftCoset_iff`, `Circle.eq_univ_or_finite_of_isClosed_isMulCoset`,
  `ClosedSubgroup.eq_top_or_exists_zpowers_circle`, `ClosedSubgroup.eq_top_or_finite_circle`:
  classification of closed subgroups and closed cosets of `Circle`.
- `Circle.inter_inter_nonempty_of_isClosed_isMulCoset`,
  `Circle.sInter_nonempty_of_isClosed_isMulCoset`,
  `Circle.iInter_nonempty_of_isClosed_isMulCoset`,
  `ClosedSubgroup.iInter_leftCoset_nonempty_circle`: Helly-type intersection theorems for arbitrary
  families of closed cosets of `Circle`.
- `Circle.hellySharpnessCircleTriple`, `Circle.isMulCoset_hellySharpnessCircleTriple`,
  `Circle.pairwise_nonempty_inter_hellySharpnessCircleTriple`,
  `Circle.not_isClosed_hellySharpnessCircleTriple_fst`,
  `Circle.inter_inter_hellySharpnessCircleTriple_eq_empty`,
  `Circle.exists_three_isMulCoset_pairwise_inter_inter_empty_circle`: three-coset non-closed
  sharpness witness on `Circle`.

## References

* Jorge Luis Arocha, Javier Bracho, Luis Montejano, *Complex homothetic sections and projections
  through a Helly type Theorem for cosets of $\S^1$*, arXiv:2310.06206 (2023) (source licensed
  under CC0 1.0).
-/

@[expose] public section

open scoped Pointwise

/-! ### Generic finite Helly induction -/

private lemma finset_biInter_nonempty_of_helly {α : Type*} [Nonempty α] {P : Set α → Prop}
    (hne : ∀ S, P S → S.Nonempty)
    (hinter : ∀ S T, P S → P T → (S ∩ T).Nonempty → P (S ∩ T))
    (hthree : ∀ A B C, P A → P B → P C → (A ∩ B).Nonempty → (A ∩ C).Nonempty →
      (B ∩ C).Nonempty → (A ∩ B ∩ C).Nonempty) :
    ∀ (n : ℕ) (s : Finset (Set α)), s.card = n → (∀ S ∈ s, P S) →
      (s : Set (Set α)).Pairwise (fun S T ↦ (S ∩ T).Nonempty) → (⋂ S ∈ s, S).Nonempty := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro s hcard hP hpair
    by_cases h0 : s.card = 0
    · rw [Finset.card_eq_zero.mp h0]
      simp
    · by_cases h1 : s.card = 1
      · obtain ⟨A, rfl⟩ := Finset.card_eq_one.mp h1
        simpa using hne A (hP A (by simp))
      · have hge2 : 2 ≤ s.card := by omega
        have hs_pos : 0 < s.card := by omega
        obtain ⟨A, hAs⟩ := Finset.card_pos.mp hs_pos
        have herase_pos : 0 < (s.erase A).card := by
          rw [Finset.card_erase_of_mem hAs]
          omega
        obtain ⟨B, hB_erase⟩ := Finset.card_pos.mp herase_pos
        have hBA : B ≠ A := (Finset.mem_erase.mp hB_erase).1
        have hBs : B ∈ s := (Finset.mem_erase.mp hB_erase).2
        let t : Finset (Set α) := (s.erase A).erase B
        let s' : Finset (Set α) := insert (A ∩ B) t
        have ht_card : t.card = s.card - 2 := by
          dsimp [t]
          rw [Finset.card_erase_of_mem hB_erase, Finset.card_erase_of_mem hAs]
          omega
        have hs'_lt : s'.card < n := by
          calc s'.card ≤ t.card + 1 := Finset.card_insert_le (A ∩ B) t
            _ < s.card := by omega
            _ = n := hcard
        have hAB : (A ∩ B).Nonempty := hpair hAs hBs hBA.symm
        have ht_sub : ∀ C ∈ t, C ∈ s ∧ C ≠ B ∧ C ≠ A := fun C hC ↦ by
          have hC1 := Finset.mem_erase.mp hC
          have hC2 := Finset.mem_erase.mp hC1.2
          exact ⟨hC2.2, hC1.1, hC2.1⟩
        have hP' : ∀ S ∈ s', P S := fun S hS ↦ by
          rcases Finset.mem_insert.mp hS with rfl | hSt
          · exact hinter A B (hP A hAs) (hP B hBs) hAB
          · exact hP S (ht_sub S hSt).1
        have hpair' : (s' : Set (Set α)).Pairwise (fun S T ↦ (S ∩ T).Nonempty) := by
          intro S hS T hT hST
          rcases Finset.mem_insert.mp hS with rfl | hSt <;>
            rcases Finset.mem_insert.mp hT with rfl | hTt
          · exact (hST rfl).elim
          · obtain ⟨hTs, hTB, hTA⟩ := ht_sub T hTt
            exact hthree A B T (hP A hAs) (hP B hBs) (hP T hTs) hAB
              (hpair hAs hTs hTA.symm) (hpair hBs hTs hTB.symm)
          · obtain ⟨hSs, hSB, hSA⟩ := ht_sub S hSt
            rw [Set.inter_comm]
            exact hthree A B S (hP A hAs) (hP B hBs) (hP S hSs) hAB
              (hpair hAs hSs hSA.symm) (hpair hBs hSs hSB.symm)
          · exact hpair (ht_sub S hSt).1 (ht_sub T hTt).1 hST
        obtain ⟨x, hx⟩ := ih s'.card hs'_lt s' rfl hP' hpair'
        have hxAB : x ∈ A ∩ B := Set.mem_iInter₂.mp hx (A ∩ B) (Finset.mem_insert_self _ _)
        refine ⟨x, Set.mem_iInter₂.mpr fun C hCs ↦ ?_⟩
        by_cases hCA : C = A
        · exact hCA ▸ hxAB.1
        · by_cases hCB : C = B
          · exact hCB ▸ hxAB.2
          · exact Set.mem_iInter₂.mp hx C
              (Finset.mem_insert_of_mem
                (Finset.mem_erase.mpr ⟨hCB, Finset.mem_erase.mpr ⟨hCA, hCs⟩⟩))

private lemma finite_sInter_nonempty_of_helly {α : Type*} [Nonempty α] {P : Set α → Prop}
    (hne : ∀ S, P S → S.Nonempty)
    (hinter : ∀ S T, P S → P T → (S ∩ T).Nonempty → P (S ∩ T))
    (hthree : ∀ A B C, P A → P B → P C → (A ∩ B).Nonempty → (A ∩ C).Nonempty →
      (B ∩ C).Nonempty → (A ∩ B ∩ C).Nonempty)
    {ℱ : Set (Set α)} (hfin : ℱ.Finite) (hP : ∀ S ∈ ℱ, P S)
    (hpair : ℱ.Pairwise fun S T ↦ (S ∩ T).Nonempty) : (⋂₀ ℱ).Nonempty := by
  let s : Finset (Set α) := hfin.toFinset
  have hs_coe : (s : Set (Set α)) = ℱ := hfin.coe_toFinset
  have hs_mem : ∀ S, S ∈ s ↔ S ∈ ℱ := fun S ↦ hfin.mem_toFinset
  obtain ⟨x, hx⟩ := finset_biInter_nonempty_of_helly hne hinter hthree s.card s rfl
    (fun S hS ↦ hP S ((hs_mem S).mp hS)) (by rwa [hs_coe])
  exact ⟨x, Set.mem_sInter.mpr fun S hS ↦ Set.mem_iInter₂.mp hx S ((hs_mem S).mpr hS)⟩

/-! ### Helly-type theorems for cosets of `ℤ` -/

namespace AddSubgroup

/-- Three-coset Bézout intersection lemma in `ℤ`: for any `a b : ℤ`, the intersection
`aℤ ∩ bℤ ∩ (a +ᵥ (b - a)ℤ)` is nonempty. -/
theorem zmultiples_inter_vadd_zmultiples_nonempty (a b : ℤ) :
    ((zmultiples a : Set ℤ) ∩ (zmultiples b : Set ℤ) ∩
      (a +ᵥ (zmultiples (b - a) : Set ℤ))).Nonempty := by
  by_cases hg : Int.gcd a b = 0
  · obtain ⟨rfl, rfl⟩ := Int.gcd_eq_zero_iff.mp hg
    refine ⟨0, ⟨⟨zero_mem _, zero_mem _⟩, ?_⟩⟩
    simp
  · have hg_pos : 0 < Int.gcd a b := Nat.pos_of_ne_zero hg
    obtain ⟨a', b', hgcd1, ha', hb'⟩ := Int.exists_gcd_one hg_pos
    set d : ℤ := (Int.gcd a b : ℤ)
    set x : ℤ := Int.gcdA a' b'
    set y : ℤ := Int.gcdB a' b'
    have hbezout : a' * x + b' * y = 1 := by
      simpa [x, y, hgcd1] using (Int.gcd_eq_gcd_ab a' b').symm
    let c : ℤ := (x + y) * d * a' * b'
    refine ⟨c, ⟨⟨?_, ?_⟩, ?_⟩⟩
    · rw [SetLike.mem_coe, mem_zmultiples_iff]
      refine ⟨(x + y) * b', ?_⟩
      rw [Int.zsmul_eq_mul, ha']
      dsimp only [c]
      ring
    · rw [SetLike.mem_coe, mem_zmultiples_iff]
      refine ⟨(x + y) * a', ?_⟩
      rw [Int.zsmul_eq_mul, hb']
      dsimp only [c]
      ring
    · rw [mem_leftAddCoset_iff, SetLike.mem_coe, mem_zmultiples_iff]
      refine ⟨x * a', ?_⟩
      rw [Int.zsmul_eq_mul, neg_add_eq_sub, ha', hb']
      dsimp only [c]
      have h1 : 1 - x * a' = b' * y := by linarith
      calc (x * a') * (b' * d - a' * d)
          = d * a' * (x * b' - x * a') := by ring
        _ = d * a' * (x * b' + (1 - x * a') - 1) := by ring
        _ = d * a' * (x * b' + (b' * y) - 1) := by rw [h1]
        _ = (x + y) * d * a' * b' - a' * d := by ring

/-- Three-coset Helly property for additive cosets of `ℤ`: if three additive cosets `A, B, C ⊆ ℤ`
intersect pairwise, then `A ∩ B ∩ C` is nonempty. -/
theorem inter_inter_nonempty_of_isAddCoset {A B C : Set ℤ}
    (hA : IsAddCoset A) (hB : IsAddCoset B) (hC : IsAddCoset C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨x, hxA, hxC⟩ := hAC
  obtain ⟨y, hyB, hyC⟩ := hBC
  obtain ⟨H_A, rfl⟩ := (isAddCoset_iff_nonempty_and_forall_leftCoset.mp hA).2 z hzA
  obtain ⟨H_B, rfl⟩ := (isAddCoset_iff_nonempty_and_forall_leftCoset.mp hB).2 z hzB
  obtain ⟨H_C, rfl⟩ := (isAddCoset_iff_nonempty_and_forall_leftCoset.mp hC).2 x hxC
  rw [mem_leftAddCoset_iff, SetLike.mem_coe, neg_add_eq_sub] at hxA hyB hyC
  let u : ℤ := x - z
  let v : ℤ := y - z
  have huA : zmultiples u ≤ H_A := zmultiples_le.mpr hxA
  have hvB : zmultiples v ≤ H_B := zmultiples_le.mpr hyB
  have hvuC : zmultiples (v - u) ≤ H_C := by
    refine zmultiples_le.mpr ?_
    have hdiff : v - u = y - x := by dsimp [u, v]; ring
    rwa [hdiff]
  obtain ⟨w, ⟨hwA, hwB⟩, hwC⟩ := zmultiples_inter_vadd_zmultiples_nonempty u v
  rw [mem_leftAddCoset_iff, SetLike.mem_coe, neg_add_eq_sub] at hwC
  refine ⟨z + w, ⟨⟨?_, ?_⟩, ?_⟩⟩
  · rw [mem_leftAddCoset_iff, SetLike.mem_coe, neg_add_cancel_left]
    exact huA hwA
  · rw [mem_leftAddCoset_iff, SetLike.mem_coe, neg_add_cancel_left]
    exact hvB hwB
  · rw [mem_leftAddCoset_iff, SetLike.mem_coe, neg_add_eq_sub]
    have hshift : z + w - x = w - u := by dsimp [u]; ring
    rw [hshift]
    exact hvuC hwC

/-- **Finite Helly theorem for additive cosets of `ℤ`**: any finite family `ℱ` of pairwise
intersecting additive cosets of `ℤ` has nonempty total intersection `⋂₀ ℱ`. -/
theorem sInter_nonempty_of_finite_isAddCoset {ℱ : Set (Set ℤ)} (hfin : ℱ.Finite)
    (hℱ : ∀ S ∈ ℱ, IsAddCoset S) (hpair : ℱ.Pairwise fun S T ↦ (S ∩ T).Nonempty) :
    (⋂₀ ℱ).Nonempty := by
  refine finite_sInter_nonempty_of_helly (fun _ h ↦ h.nonempty) (fun _ _ hS hT hST ↦ ?_)
    (fun _ _ _ ↦ inter_inter_nonempty_of_isAddCoset) hfin hℱ hpair
  exact isAddCoset_iff_nonempty_and_isAddTernaryClosed.mpr
    ⟨hST, hS.isAddTernaryClosed.inter hT.isAddTernaryClosed⟩

/-- Indexed form of `AddSubgroup.sInter_nonempty_of_finite_isAddCoset`: any finite indexed family
of pairwise intersecting additive cosets of `ℤ` has nonempty total intersection. -/
theorem iInter_nonempty_of_finite_isAddCoset {ι : Type*} [Finite ι] {C : ι → Set ℤ}
    (hC : ∀ i, IsAddCoset (C i)) (hpair : Pairwise fun i j ↦ (C i ∩ C j).Nonempty) :
    (⋂ i, C i).Nonempty := by
  rw [← Set.sInter_range]
  refine sInter_nonempty_of_finite_isAddCoset (Set.finite_range C) ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hC i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hpair fun hij ↦ hne (congrArg C hij)

/-! ### Sharpness witness in `ℤ`: finiteness cannot be omitted -/

/-- Offset sequence `a 0 = 0`, `a (n + 1) = a n + 4 ^ n` (`= (4 ^ n - 1) / 3`) witnessing the
sharpness of finiteness in `AddSubgroup.sInter_nonempty_of_finite_isAddCoset`. -/
def hellySharpnessIntOffset : ℕ → ℤ
  | 0 => 0
  | n + 1 => hellySharpnessIntOffset n + 4 ^ n

@[simp, grind =] lemma hellySharpnessIntOffset_zero : hellySharpnessIntOffset 0 = 0 := rfl

@[simp, grind =] lemma hellySharpnessIntOffset_succ (n : ℕ) :
    hellySharpnessIntOffset (n + 1) = hellySharpnessIntOffset n + 4 ^ n := rfl

/-- Fundamental identity `3 * hellySharpnessIntOffset n + 1 = 4 ^ n`. -/
theorem three_mul_hellySharpnessIntOffset_add_one (n : ℕ) :
    3 * hellySharpnessIntOffset n + 1 = 4 ^ n := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [hellySharpnessIntOffset_succ, pow_succ]
    linarith

/-- The `n`-th sharpness coset `hellySharpnessIntOffset n +ᵥ 4 ^ n ℤ` in `ℤ`. -/
def hellySharpnessIntCoset (n : ℕ) : Set ℤ :=
  hellySharpnessIntOffset n +ᵥ (zmultiples (4 ^ n : ℤ) : Set ℤ)

lemma hellySharpnessIntCoset_def (n : ℕ) :
    hellySharpnessIntCoset n = hellySharpnessIntOffset n +ᵥ (zmultiples (4 ^ n : ℤ) : Set ℤ) :=
  rfl

@[simp, grind =] theorem mem_hellySharpnessIntCoset_iff {n : ℕ} {x : ℤ} :
    x ∈ hellySharpnessIntCoset n ↔ ∃ k : ℤ, hellySharpnessIntOffset n + k * 4 ^ n = x := by
  rw [hellySharpnessIntCoset, mem_leftAddCoset_iff, SetLike.mem_coe, mem_zmultiples_iff]
  exact exists_congr fun k ↦ by rw [Int.zsmul_eq_mul]; omega

@[simp] theorem hellySharpnessIntCoset_zero : hellySharpnessIntCoset 0 = Set.univ := by
  ext x
  simp only [mem_hellySharpnessIntCoset_iff, hellySharpnessIntOffset_zero, pow_zero, mul_one,
    zero_add, exists_eq, Set.mem_univ]

/-- Every member of `AddSubgroup.hellySharpnessIntCoset` is an additive coset of `ℤ`. -/
theorem isAddCoset_hellySharpnessIntCoset (n : ℕ) : IsAddCoset (hellySharpnessIntCoset n) :=
  isAddCoset_leftCoset _ _

/-- The sequence `AddSubgroup.hellySharpnessIntCoset` is antitone under `⊆`. -/
theorem antitone_hellySharpnessIntCoset : Antitone hellySharpnessIntCoset := by
  refine antitone_nat_of_succ_le fun n x hx ↦ ?_
  rw [mem_hellySharpnessIntCoset_iff] at hx ⊢
  obtain ⟨k, rfl⟩ := hx
  refine ⟨1 + 4 * k, ?_⟩
  rw [hellySharpnessIntOffset_succ, pow_succ']
  ring

/-- Any two members of `AddSubgroup.hellySharpnessIntCoset` intersect nontrivially. -/
theorem pairwise_nonempty_inter_hellySharpnessIntCoset :
    Pairwise fun m n ↦ (hellySharpnessIntCoset m ∩ hellySharpnessIntCoset n).Nonempty := by
  intro m n _
  rcases le_total m n with hmn | hnm
  · rw [Set.inter_eq_right.mpr (antitone_hellySharpnessIntCoset hmn)]
    exact (isAddCoset_hellySharpnessIntCoset n).nonempty
  · rw [Set.inter_eq_left.mpr (antitone_hellySharpnessIntCoset hnm)]
    exact (isAddCoset_hellySharpnessIntCoset m).nonempty

/-- The countable intersection `⋂ n, AddSubgroup.hellySharpnessIntCoset n` is empty. -/
theorem iInter_hellySharpnessIntCoset_eq_empty : (⋂ n, hellySharpnessIntCoset n) = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun x hx ↦ ?_
  have hdvd : ∀ n : ℕ, (4 ^ n : ℤ) ∣ 3 * x + 1 := fun n ↦ by
    obtain ⟨k, hk⟩ := mem_hellySharpnessIntCoset_iff.mp (Set.mem_iInter.mp hx n)
    refine ⟨1 + 3 * k, ?_⟩
    calc 3 * x + 1 = 3 * (hellySharpnessIntOffset n + k * 4 ^ n) + 1 := by rw [hk]
      _ = (3 * hellySharpnessIntOffset n + 1) + 3 * k * 4 ^ n := by ring
      _ = 4 ^ n * (1 + 3 * k) := by rw [three_mul_hellySharpnessIntOffset_add_one]; ring
  have hne : 3 * x + 1 ≠ 0 := by omega
  set m : ℕ := (3 * x + 1).natAbs
  have hm_pos : 0 < m := Int.natAbs_pos.mpr hne
  have hm_dvd : 4 ^ m ∣ m := by
    have h4 := Int.natAbs_dvd_natAbs.mpr (hdvd m)
    simpa [Int.natAbs_pow] using h4
  have hle : 4 ^ m ≤ m := Nat.le_of_dvd hm_pos hm_dvd
  have hlt : m < 4 ^ m := Nat.lt_pow_self (by decide : 1 < 4)
  omega

/-- Existence of a countable family of pairwise intersecting additive cosets of `ℤ` with empty
total intersection, showing finiteness cannot be omitted from
`AddSubgroup.iInter_nonempty_of_finite_isAddCoset`. -/
theorem exists_countable_isAddCoset_pairwise_inter_iInter_empty :
    ∃ C : ℕ → Set ℤ, (∀ n, IsAddCoset (C n)) ∧
      Pairwise (fun m n ↦ (C m ∩ C n).Nonempty) ∧ (⋂ n, C n) = ∅ :=
  ⟨hellySharpnessIntCoset, isAddCoset_hellySharpnessIntCoset,
    pairwise_nonempty_inter_hellySharpnessIntCoset, iInter_hellySharpnessIntCoset_eq_empty⟩

end AddSubgroup

/-! ### Closed subgroups and closed cosets of `Circle` -/

namespace Circle

/-- Every closed subgroup of `Circle` is either `⊤` or a finite cyclic subgroup
`Subgroup.zpowers α` (`orderOf α ≠ 0`). -/
theorem eq_top_or_exists_zpowers_finite_of_isClosed {H : Subgroup Circle}
    (hH : IsClosed (H : Set Circle)) :
    H = ⊤ ∨ ∃ α : Circle, orderOf α ≠ 0 ∧ H = Subgroup.zpowers α := by
  let K : AddSubgroup UnitAddCircle :=
    { carrier := AddCircle.toCircle ⁻¹' (H : Set Circle)
      zero_mem' := by simp [AddCircle.toCircle_zero]
      add_mem' := fun hx hy ↦ by simpa [AddCircle.toCircle_add] using H.mul_mem hx hy
      neg_mem' := fun hx ↦ by simpa [AddCircle.toCircle_neg] using H.inv_mem hx }
  have hK_closed : IsClosed (K : Set UnitAddCircle) := hH.preimage AddCircle.continuous_toCircle
  have htoCircle_surj : Function.Surjective (AddCircle.toCircle : UnitAddCircle → Circle) := by
    intro z
    obtain ⟨x, hx⟩ := (AddCircle.homeomorphCircle (T := (1 : ℝ)) one_ne_zero).surjective z
    exact ⟨x, by simpa [AddCircle.homeomorphCircle_apply] using hx⟩
  by_cases hdense : Dense (K : Set UnitAddCircle)
  · refine Or.inl (eq_top_iff.mpr fun z _ ↦ ?_)
    obtain ⟨x, rfl⟩ := htoCircle_surj z
    have hx_univ : (K : Set UnitAddCircle) = Set.univ := by
      rw [← hK_closed.closure_eq, hdense.closure_eq]
    have hxK : x ∈ K := by
      change x ∈ (K : Set UnitAddCircle)
      rw [hx_univ]
      trivial
    exact hxK
  · rw [AddCircle.dense_addSubgroup_iff_ne_zmultiples] at hdense
    push Not at hdense
    obtain ⟨a, ha_ord, hK_eq⟩ := hdense
    refine Or.inr ⟨AddCircle.toCircle a, ?_, ?_⟩
    · have ha_fin : IsOfFinAddOrder a := addOrderOf_ne_zero_iff.mp ha_ord
      rw [orderOf_ne_zero_iff, isOfFinOrder_iff_pow_eq_one]
      obtain ⟨n, hn_pos, hn⟩ := ha_fin.exists_nsmul_eq_zero
      refine ⟨n, hn_pos, ?_⟩
      rw [← AddCircle.toCircle_nsmul, hn, AddCircle.toCircle_zero]
    · ext z
      obtain ⟨x, rfl⟩ := htoCircle_surj z
      have hmem : AddCircle.toCircle x ∈ H ↔ x ∈ K := Iff.rfl
      rw [hmem, hK_eq, AddSubgroup.mem_zmultiples_iff, Subgroup.mem_zpowers_iff]
      constructor
      · rintro ⟨k, rfl⟩
        exact ⟨k, (AddCircle.toCircle_zsmul a k).symm⟩
      · rintro ⟨k, hk⟩
        refine ⟨k, AddCircle.injective_toCircle one_ne_zero ?_⟩
        rw [AddCircle.toCircle_zsmul, hk]

/-- Every closed subgroup of `Circle` is either `⊤` or finite. -/
theorem eq_top_or_finite_of_isClosed {H : Subgroup Circle} (hH : IsClosed (H : Set Circle)) :
    H = ⊤ ∨ Finite H := by
  rcases eq_top_or_exists_zpowers_finite_of_isClosed hH with rfl | ⟨α, hord, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr (Finite.of_equiv (Fin (orderOf α)) (finEquivZPowers (orderOf_ne_zero_iff.mp hord)))

/-- Left translation preserves and reflects closedness of subgroup cosets in `Circle`. -/
theorem isClosed_leftCoset_iff (z : Circle) (H : Subgroup Circle) :
    IsClosed (z • (H : Set Circle)) ↔ IsClosed (H : Set Circle) :=
  ⟨fun h ↦ by simpa only [inv_smul_smul] using h.smul z⁻¹, fun h ↦ h.smul z⟩

/-- Every closed coset subset of `Circle` is either `Set.univ` or finite. -/
theorem eq_univ_or_finite_of_isClosed_isMulCoset {S : Set Circle}
    (hS : Subgroup.IsMulCoset S) (hSc : IsClosed S) : S = Set.univ ∨ S.Finite := by
  obtain ⟨g, H, rfl⟩ := Subgroup.isMulCoset_iff.mp hS
  have hHc : IsClosed (H : Set Circle) := (isClosed_leftCoset_iff g H).mp hSc
  rcases eq_top_or_finite_of_isClosed hHc with rfl | hfin
  · exact Or.inl (by simp)
  · exact Or.inr ((Set.finite_coe_iff.mp hfin).smul_set)

end Circle

namespace ClosedSubgroup

/-- Every `ClosedSubgroup Circle` is either `⊤` or a finite cyclic subgroup
`Subgroup.zpowers α` (`orderOf α ≠ 0`). -/
theorem eq_top_or_exists_zpowers_circle (H : ClosedSubgroup Circle) :
    (H : Subgroup Circle) = ⊤ ∨
      ∃ α : Circle, orderOf α ≠ 0 ∧ (H : Subgroup Circle) = Subgroup.zpowers α :=
  Circle.eq_top_or_exists_zpowers_finite_of_isClosed H.isClosed'

/-- Every `ClosedSubgroup Circle` is either `⊤` or finite. -/
theorem eq_top_or_finite_circle (H : ClosedSubgroup Circle) :
    (H : Subgroup Circle) = ⊤ ∨ Finite H :=
  Circle.eq_top_or_finite_of_isClosed H.isClosed'

end ClosedSubgroup

/-! ### Helly-type theorem for closed cosets of `Circle` -/

namespace Circle

/-- Three-coset Helly lemma for cosets of `Circle`: if `A, B, C ⊆ Circle` are pairwise
intersecting cosets with `A` and `B` closed, then `A ∩ B ∩ C` is nonempty. -/
theorem inter_inter_nonempty_of_isClosed_isMulCoset {A B C : Set Circle}
    (hA : Subgroup.IsMulCoset A) (hAc : IsClosed A)
    (hB : Subgroup.IsMulCoset B) (hBc : IsClosed B)
    (hC : Subgroup.IsMulCoset C)
    (hAB : (A ∩ B).Nonempty) (hAC : (A ∩ C).Nonempty) (hBC : (B ∩ C).Nonempty) :
    (A ∩ B ∩ C).Nonempty := by
  obtain ⟨z, hzA, hzB⟩ := hAB
  obtain ⟨x, hxA, hxC⟩ := hAC
  obtain ⟨y, hyB, hyC⟩ := hBC
  obtain ⟨H_A, rfl⟩ := (Subgroup.isMulCoset_iff_nonempty_and_forall_leftCoset.mp hA).2 z hzA
  obtain ⟨H_B, rfl⟩ := (Subgroup.isMulCoset_iff_nonempty_and_forall_leftCoset.mp hB).2 z hzB
  obtain ⟨H_C, rfl⟩ := (Subgroup.isMulCoset_iff_nonempty_and_forall_leftCoset.mp hC).2 x hxC
  have hHAc : IsClosed (H_A : Set Circle) := (isClosed_leftCoset_iff z H_A).mp hAc
  have hHBc : IsClosed (H_B : Set Circle) := (isClosed_leftCoset_iff z H_B).mp hBc
  rcases eq_top_or_exists_zpowers_finite_of_isClosed hHAc with rfl | ⟨α₀, hα₀, hHA_eq⟩
  · exact ⟨y, ⟨⟨by simp, hyB⟩, hyC⟩⟩
  · rcases eq_top_or_exists_zpowers_finite_of_isClosed hHBc with rfl | ⟨β₀, hβ₀, hHB_eq⟩
    · exact ⟨x, ⟨⟨hxA, by simp⟩, hxC⟩⟩
    · rw [mem_leftCoset_iff, SetLike.mem_coe] at hxA hyB hyC
      let α : Circle := z⁻¹ * x
      let β : Circle := z⁻¹ * y
      have hα_mem : α ∈ H_A := hxA
      have hβ_mem : β ∈ H_B := hyB
      have hα_ord : orderOf α ≠ 0 := by
        rw [orderOf_ne_zero_iff]
        refine (orderOf_ne_zero_iff.mp hα₀).of_mem_zpowers ?_
        rwa [← hHA_eq]
      have hβ_ord : orderOf β ≠ 0 := by
        rw [orderOf_ne_zero_iff]
        refine (orderOf_ne_zero_iff.mp hβ₀).of_mem_zpowers ?_
        rwa [← hHB_eq]
      let m : ℕ := Nat.lcm (orderOf α) (orderOf β)
      have hm_ne : m ≠ 0 := Nat.lcm_ne_zero hα_ord hβ_ord
      have hm_inst : NeZero m := ⟨hm_ne⟩
      have hα_pow : α ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_left _ _)
      have hβ_pow : β ^ m = 1 := orderOf_dvd_iff_pow_eq_one.mp (Nat.dvd_lcm_right _ _)
      obtain ⟨j₁, hj₁⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one hα_pow
      obtain ⟨j₂, hj₂⟩ := ZMod.exists_toCircle_eq_of_pow_eq_one hβ_pow
      let a : ℤ := (j₁.val : ℤ)
      let b : ℤ := (j₂.val : ℤ)
      let φ : ℤ → Circle := fun n ↦ ZMod.toCircle (n : ZMod m)
      have hφa : φ a = α := by
        simpa [φ, a, ZMod.natCast_zmod_val] using hj₁
      have hφb : φ b = β := by
        simpa [φ, b, ZMod.natCast_zmod_val] using hj₂
      have hφ_add : ∀ u v : ℤ, φ (u + v) = φ u * φ v := fun u v ↦ by
        simp [φ, Int.cast_add, AddChar.map_add_eq_mul]
      have hφ_neg : ∀ u : ℤ, φ (-u) = (φ u)⁻¹ := fun u ↦ by
        simp [φ, Int.cast_neg, AddChar.map_neg_eq_inv]
      have hφ_zsmul : ∀ (k : ℤ) (u : ℤ), φ (k • u) = (φ u) ^ k := fun k u ↦ by
        simp [φ, zsmul_eq_mul, Int.cast_mul, ← AddChar.map_zsmul_eq_zpow]
      obtain ⟨c, ⟨hcA, hcB⟩, hcC⟩ := AddSubgroup.zmultiples_inter_vadd_zmultiples_nonempty a b
      rw [SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hcA hcB
      rw [mem_leftAddCoset_iff, SetLike.mem_coe, AddSubgroup.mem_zmultiples_iff] at hcC
      obtain ⟨k₁, rfl⟩ := hcA
      obtain ⟨k₂, hk₂⟩ := hcB
      obtain ⟨k₃, hk₃⟩ := hcC
      refine ⟨z * φ (k₁ • a), ⟨⟨?_, ?_⟩, ?_⟩⟩
      · rw [mem_leftCoset_iff, SetLike.mem_coe, inv_mul_cancel_left, hφ_zsmul, hφa]
        exact Subgroup.zpowers_le.mpr hα_mem (Subgroup.zpow_mem_zpowers α k₁)
      · rw [mem_leftCoset_iff, SetLike.mem_coe, inv_mul_cancel_left, ← hk₂, hφ_zsmul, hφb]
        exact Subgroup.zpowers_le.mpr hβ_mem (Subgroup.zpow_mem_zpowers β k₂)
      · rw [mem_leftCoset_iff, SetLike.mem_coe]
        have hc_eq : k₁ • a = a + k₃ • (b - a) := by linarith
        have hstep : x⁻¹ * (z * φ (k₁ • a)) = (β * α⁻¹) ^ k₃ := by
          rw [hc_eq, hφ_add, hφa, hφ_zsmul, sub_eq_add_neg, hφ_add, hφb, hφ_neg, hφa]
          have hzx : x⁻¹ * (z * α) = 1 := by
            dsimp [α]
            rw [mul_inv_cancel_left, inv_mul_cancel]
          rw [← mul_assoc z α, ← mul_assoc x⁻¹ (z * α), hzx, one_mul]
        rw [hstep]
        have hβα : β * α⁻¹ ∈ H_C := by
          have heq : β * α⁻¹ = x⁻¹ * y := by
            dsimp [α, β]
            rw [mul_inv, inv_inv, mul_comm z⁻¹ y, mul_assoc y, inv_mul_cancel_left,
              mul_comm y x⁻¹]
          rwa [heq]
        exact Subgroup.zpowers_le.mpr hβα (Subgroup.zpow_mem_zpowers (β * α⁻¹) k₃)

/-- **Helly theorem for closed cosets of `Circle`**: any (possibly infinite) family `ℱ` of
pairwise intersecting closed cosets of `Circle` has nonempty total intersection `⋂₀ ℱ`. -/
theorem sInter_nonempty_of_isClosed_isMulCoset {ℱ : Set (Set Circle)}
    (hℱ : ∀ S ∈ ℱ, Subgroup.IsMulCoset S ∧ IsClosed S)
    (hpair : ℱ.Pairwise fun S T ↦ (S ∩ T).Nonempty) : (⋂₀ ℱ).Nonempty := by
  refine CompactSpace.nonempty_sInter (fun S hS ↦ (hℱ S hS).2) fun 𝒯 h𝒯_sub h𝒯_fin ↦ ?_
  refine finite_sInter_nonempty_of_helly (fun _ h ↦ h.1.nonempty)
    (fun S T hS hT hST ↦ ?_) (fun _ _ _ hA hB hC ↦
      inter_inter_nonempty_of_isClosed_isMulCoset hA.1 hA.2 hB.1 hB.2 hC.1)
    h𝒯_fin (fun S hS ↦ hℱ S (h𝒯_sub hS)) (hpair.mono h𝒯_sub)
  exact ⟨Subgroup.isMulCoset_iff_nonempty_and_isMulTernaryClosed.mpr
    ⟨hST, hS.1.isMulTernaryClosed.inter hT.1.isMulTernaryClosed⟩, hS.2.inter hT.2⟩

/-- Indexed form of `Circle.sInter_nonempty_of_isClosed_isMulCoset`: any indexed family (with no
finiteness assumption on `ι`) of pairwise intersecting closed cosets of `Circle` has nonempty total
intersection. -/
theorem iInter_nonempty_of_isClosed_isMulCoset {ι : Type*} {C : ι → Set Circle}
    (hC : ∀ i, Subgroup.IsMulCoset (C i) ∧ IsClosed (C i))
    (hpair : Pairwise fun i j ↦ (C i ∩ C j).Nonempty) : (⋂ i, C i).Nonempty := by
  rw [← Set.sInter_range]
  refine sInter_nonempty_of_isClosed_isMulCoset ?_ ?_
  · rintro _ ⟨i, rfl⟩
    exact hC i
  · rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ hne
    exact hpair fun hij ↦ hne (congrArg C hij)

end Circle

namespace ClosedSubgroup

/-- Indexed Helly theorem for cosets of `ClosedSubgroup Circle`: any pairwise intersecting
indexed family of left cosets `g i • (H i : Set Circle)` has nonempty total intersection. -/
theorem iInter_leftCoset_nonempty_circle {ι : Type*} {g : ι → Circle}
    {H : ι → ClosedSubgroup Circle}
    (hpair : Pairwise fun i j ↦
      (g i • (H i : Set Circle) ∩ g j • (H j : Set Circle)).Nonempty) :
    (⋂ i, g i • (H i : Set Circle)).Nonempty :=
  Circle.iInter_nonempty_of_isClosed_isMulCoset
    (fun i ↦ ⟨Subgroup.isMulCoset_leftCoset (g i) (H i : Subgroup Circle),
      (H i).isClosed'.smul (g i)⟩) hpair

end ClosedSubgroup

/-! ### Sharpness witness on `Circle`: closedness cannot be dropped -/

namespace Circle

/-- Three pairwise intersecting cosets `(A, B, C)` in `Circle` (`A = ⟨e^{2πi√2}⟩`,
`B = ⟨e^{πi}⟩`, `C = e^{2πi√2} · ⟨e^{2πi(1/2 - √2)}⟩`) with `A ∩ B ∩ C = ∅` and `¬ IsClosed A`,
showing closedness cannot be omitted from `Circle.inter_inter_nonempty_of_isClosed_isMulCoset`. -/
noncomputable def hellySharpnessCircleTriple : Set Circle × Set Circle × Set Circle :=
  ((Subgroup.zpowers (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle)) : Set Circle),
    (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle)) : Set Circle),
    AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle) •
      (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) *
        (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle))⁻¹) : Set Circle))

lemma hellySharpnessCircleTriple_def :
    hellySharpnessCircleTriple =
      ((Subgroup.zpowers (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle)) : Set Circle),
        (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle)) : Set Circle),
        AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle) •
          (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) *
            (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle))⁻¹) : Set Circle)) :=
  rfl

@[simp, grind =] lemma hellySharpnessCircleTriple_fst :
    hellySharpnessCircleTriple.1 =
      (Subgroup.zpowers (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle)) : Set Circle) :=
  rfl

@[simp, grind =] lemma hellySharpnessCircleTriple_snd_fst :
    hellySharpnessCircleTriple.2.1 =
      (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle)) : Set Circle) :=
  rfl

@[simp, grind =] lemma hellySharpnessCircleTriple_snd_snd :
    hellySharpnessCircleTriple.2.2 =
      AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle) •
        (Subgroup.zpowers (AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle) *
          (AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle))⁻¹) : Set Circle) :=
  rfl

/-- Every component of `Circle.hellySharpnessCircleTriple` is a coset subset of `Circle`. -/
theorem isMulCoset_hellySharpnessCircleTriple :
    Subgroup.IsMulCoset hellySharpnessCircleTriple.1 ∧
      Subgroup.IsMulCoset hellySharpnessCircleTriple.2.1 ∧
      Subgroup.IsMulCoset hellySharpnessCircleTriple.2.2 :=
  ⟨Subgroup.isMulCoset_coe _, Subgroup.isMulCoset_coe _, Subgroup.isMulCoset_leftCoset _ _⟩

/-- The three cosets of `Circle.hellySharpnessCircleTriple` intersect pairwise. -/
theorem pairwise_nonempty_inter_hellySharpnessCircleTriple :
    (hellySharpnessCircleTriple.1 ∩ hellySharpnessCircleTriple.2.1).Nonempty ∧
      (hellySharpnessCircleTriple.1 ∩ hellySharpnessCircleTriple.2.2).Nonempty ∧
      (hellySharpnessCircleTriple.2.1 ∩ hellySharpnessCircleTriple.2.2).Nonempty := by
  let α : Circle := AddCircle.toCircle ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let β : Circle := AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle)
  refine ⟨⟨1, one_mem _, one_mem _⟩, ⟨α, Subgroup.mem_zpowers α, ?_⟩,
    ⟨β, Subgroup.mem_zpowers β, ?_⟩⟩
  · exact ⟨1, one_mem _, mul_one α⟩
  · refine ⟨β * α⁻¹, Subgroup.mem_zpowers _, ?_⟩
    simp [smul_eq_mul, mul_left_comm, α, β]

/-- The triple intersection of `Circle.hellySharpnessCircleTriple` is empty. -/
theorem inter_inter_hellySharpnessCircleTriple_eq_empty :
    hellySharpnessCircleTriple.1 ∩ hellySharpnessCircleTriple.2.1 ∩
      hellySharpnessCircleTriple.2.2 = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨⟨hzA, hzB⟩, hzC⟩ ↦ ?_
  let a₀ : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let b₀ : UnitAddCircle := ((1 / 2 : ℝ) : UnitAddCircle)
  let α : Circle := AddCircle.toCircle a₀
  let β : Circle := AddCircle.toCircle b₀
  have hzA' : z ∈ Subgroup.zpowers α := hzA
  have hzB' : z ∈ Subgroup.zpowers β := hzB
  have hzC' : z ∈ α • (Subgroup.zpowers (β * α⁻¹) : Set Circle) := hzC
  rw [Subgroup.mem_zpowers_iff] at hzA' hzB'
  rw [mem_leftCoset_iff, SetLike.mem_coe, Subgroup.mem_zpowers_iff] at hzC'
  obtain ⟨k, hk⟩ := hzA'
  obtain ⟨l, hl⟩ := hzB'
  obtain ⟨m, hm⟩ := hzC'
  have hk_add : k • a₀ = l • b₀ := by
    refine AddCircle.injective_toCircle one_ne_zero ?_
    rw [AddCircle.toCircle_zsmul, AddCircle.toCircle_zsmul]
    exact hk.trans hl.symm
  have hsub_zero : (((k : ℝ) * Real.sqrt 2 - (l : ℝ) * (1 / 2) : ℝ) : UnitAddCircle) = 0 := by
    rw [AddCircle.coe_sub, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_zsmul, hk_add, sub_self]
  obtain ⟨p, hp⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hsub_zero
  rw [zsmul_eq_mul, mul_one] at hp
  have hk0 : k = 0 := by
    by_contra hk_ne
    have hirr : Irrational ((k : ℝ) * Real.sqrt 2) := irrational_sqrt_two.intCast_mul hk_ne
    have hrat : (k : ℝ) * Real.sqrt 2 = ((p + (l : ℚ) / 2 : ℚ) : ℝ) := by
      push_cast
      linarith
    exact hirr ⟨p + (l : ℚ) / 2, hrat.symm⟩
  have hm_add : m • (b₀ - a₀) = -a₀ := by
    refine AddCircle.injective_toCircle one_ne_zero ?_
    rw [AddCircle.toCircle_zsmul, sub_eq_add_neg, AddCircle.toCircle_add,
      AddCircle.toCircle_neg]
    calc (β * α⁻¹) ^ m = α⁻¹ * z := hm
      _ = α⁻¹ * α ^ k := by rw [← hk]
      _ = α⁻¹ := by simp [hk0]
  have hm_zero :
      ((((1 - m : ℤ) : ℝ) * Real.sqrt 2 + (m : ℝ) * (1 / 2) : ℝ) : UnitAddCircle) = 0 := by
    have hsum : a₀ + m • (b₀ - a₀) = 0 := by rw [hm_add, add_neg_cancel]
    have hrew : (1 - m) • a₀ + m • b₀ = 0 := by
      rw [sub_zsmul, one_zsmul]
      calc a₀ - m • a₀ + m • b₀ = a₀ + m • (b₀ - a₀) := by rw [smul_sub]; abel
        _ = 0 := hsum
    rw [AddCircle.coe_add, ← zsmul_eq_mul, ← zsmul_eq_mul, AddCircle.coe_zsmul,
      AddCircle.coe_zsmul]
    exact hrew
  obtain ⟨q, hq⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).mp hm_zero
  rw [zsmul_eq_mul, mul_one] at hq
  have hm1 : 1 - m = 0 := by
    by_contra hm_ne
    have hirr : Irrational (((1 - m : ℤ) : ℝ) * Real.sqrt 2) :=
      irrational_sqrt_two.intCast_mul hm_ne
    have hcast : ((q - (m : ℚ) / 2 : ℚ) : ℝ) = (q : ℝ) - (m : ℝ) * (1 / 2) := by
      push_cast; ring
    have hrat : ((1 - m : ℤ) : ℝ) * Real.sqrt 2 = ((q - (m : ℚ) / 2 : ℚ) : ℝ) := by
      linarith [hq, hcast]
    exact hirr ⟨q - (m : ℚ) / 2, hrat.symm⟩
  have hm_eq : m = 1 := by omega
  rw [hm1, hm_eq] at hq
  have h2q : (2 * q : ℤ) = 1 := by
    have hhalf : (1 / 2 : ℝ) = (q : ℝ) := by simpa using hq.symm
    have h2 : (2 * q : ℝ) = 1 := by linarith
    exact_mod_cast h2
  omega

/-- The first coset of `Circle.hellySharpnessCircleTriple` is dense and not closed in `Circle`. -/
theorem not_isClosed_hellySharpnessCircleTriple_fst :
    ¬ IsClosed hellySharpnessCircleTriple.1 := by
  intro hclosed
  let a₀ : UnitAddCircle := ((Real.sqrt 2 : ℝ) : UnitAddCircle)
  let β : Circle := AddCircle.toCircle ((1 / 2 : ℝ) : UnitAddCircle)
  have hdense_add : Dense (Set.range fun k : ℤ ↦ k • a₀) := by
    change DenseRange (fun k : ℤ ↦ k • a₀)
    rw [AddCircle.denseRange_zsmul_coe_iff, div_one]
    exact irrational_sqrt_two
  let e : UnitAddCircle ≃ₜ Circle := AddCircle.homeomorphCircle one_ne_zero
  have hdense_img : Dense (e '' Set.range fun k : ℤ ↦ k • a₀) :=
    e.surjective.denseRange.dense_image e.continuous hdense_add
  have himg_eq : e '' Set.range (fun k : ℤ ↦ k • a₀) = hellySharpnessCircleTriple.1 := by
    ext z
    simp only [Set.mem_image, Set.mem_range, hellySharpnessCircleTriple_fst, SetLike.mem_coe,
      Subgroup.mem_zpowers_iff, e, AddCircle.homeomorphCircle_apply]
    constructor
    · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
      exact ⟨k, (AddCircle.toCircle_zsmul a₀ k).symm⟩
    · rintro ⟨k, rfl⟩
      exact ⟨k • a₀, ⟨k, rfl⟩, AddCircle.toCircle_zsmul a₀ k⟩
  have hdense_fst : Dense hellySharpnessCircleTriple.1 := himg_eq ▸ hdense_img
  have huniv : hellySharpnessCircleTriple.1 = Set.univ := by
    rw [← hclosed.closure_eq, hdense_fst.closure_eq]
  have hβBC : β ∈ hellySharpnessCircleTriple.2.1 ∩ hellySharpnessCircleTriple.2.2 := by
    refine ⟨Subgroup.mem_zpowers β, ⟨β * (AddCircle.toCircle a₀)⁻¹, Subgroup.mem_zpowers _, ?_⟩⟩
    simp [smul_eq_mul, mul_left_comm, β, a₀]
  have hβ_mem : β ∈ hellySharpnessCircleTriple.1 ∩ hellySharpnessCircleTriple.2.1 ∩
      hellySharpnessCircleTriple.2.2 :=
    ⟨⟨huniv.symm ▸ Set.mem_univ β, hβBC.1⟩, hβBC.2⟩
  rw [inter_inter_hellySharpnessCircleTriple_eq_empty] at hβ_mem
  exact hβ_mem

/-- Existence of three pairwise intersecting coset subsets of `Circle` with empty triple
intersection, demonstrating that closedness cannot be omitted from
`Circle.inter_inter_nonempty_of_isClosed_isMulCoset`. -/
theorem exists_three_isMulCoset_pairwise_inter_inter_empty_circle :
    ∃ A B C : Set Circle,
      Subgroup.IsMulCoset A ∧ Subgroup.IsMulCoset B ∧ Subgroup.IsMulCoset C ∧
        (A ∩ B).Nonempty ∧ (A ∩ C).Nonempty ∧ (B ∩ C).Nonempty ∧
        A ∩ B ∩ C = ∅ :=
  ⟨hellySharpnessCircleTriple.1, hellySharpnessCircleTriple.2.1, hellySharpnessCircleTriple.2.2,
    isMulCoset_hellySharpnessCircleTriple.1, isMulCoset_hellySharpnessCircleTriple.2.1,
    isMulCoset_hellySharpnessCircleTriple.2.2,
    pairwise_nonempty_inter_hellySharpnessCircleTriple.1,
    pairwise_nonempty_inter_hellySharpnessCircleTriple.2.1,
    pairwise_nonempty_inter_hellySharpnessCircleTriple.2.2,
    inter_inter_hellySharpnessCircleTriple_eq_empty⟩

end Circle
