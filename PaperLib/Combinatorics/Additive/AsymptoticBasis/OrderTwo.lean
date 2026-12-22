module

public import PaperLib.Combinatorics.Additive.AsymptoticBasis.Basic

import Mathlib.Data.Nat.Pairing

/-!
# Erdős–Nathanson Partition Theorem of Order Two

This module proves the Erdős–Nathanson (1976) partition theorem for asymptotic bases of order `2`:
the nonnegative integers `ℕ` can be partitioned into two disjoint subsets `A` and `B` such that
`A` is a minimal asymptotic basis of order `2` and `B` is a maximal asymptotic nonbasis of order
`2`.

## Main declarations

* `Set.exists_partition_isMinAsymptoticBasisOfOrder_two`: existence of `A, B : Set ℕ` with
  `A ∪ B = Set.univ`, `Disjoint A B`, `A.IsMinAsymptoticBasisOfOrder 2`, and
  `B.IsMaxAsymptoticNonbasisOfOrder 2`.
* `Set.exists_compl_isMinAsymptoticBasisOfOrder_two`: complement formulation
  `∃ A : Set ℕ, A.IsMinAsymptoticBasisOfOrder 2 ∧ Aᶜ.IsMaxAsymptoticNonbasisOfOrder 2`.

## References

* Shi-Qiang Chen, *On a problem of Nathanson related to minimal asymptotic bases and maximal
  asymptotic nonbases*, arXiv:2609.07361 (2026) (source licensed under CC BY 4.0).
-/

public section

open scoped Pointwise

namespace Set

private structure OrderTwoBlock where
  T : ℕ
  U : ℕ
  A : Set ℕ
  B : Set ℕ
  hU : 30 ≤ U
  hT : T = 2 * U
  hpart : A ∪ B = Set.Icc 0 T
  hdisj : Disjoint A B
  h0 : 0 ∈ B
  h1 : 1 ∈ A
  h2 : 2 ∈ A
  h20 : Set.Icc 20 24 ⊆ B
  hUT : ∀ x, U ≤ x → x ≤ T → x ≠ U + 2 → x ∈ B
  hsucc : T + 1 ∈ 2 • A

private structure OrderTwoStep (k : ℕ) (blk : OrderTwoBlock) where
  Q : ℕ
  F : Set ℕ
  S : ℕ
  C' : Set ℕ
  W : ℕ
  E' : Set ℕ
  c : ℕ
  next : OrderTwoBlock
  hTQ : blk.T < Q
  hQS : Q < S
  hSW : S < W
  hWT : W < next.T
  hcoverA : Set.Icc (blk.T + 1) next.T ⊆ 2 • next.A
  hcoverB : Set.Icc (blk.T + 1) next.T \ {Q} ⊆ 2 • next.B
  hQ_not : Q ∉ 2 • F
  hQ_ins : ∀ a ∈ blk.A, Q ∈ 2 • insert a F
  hW_not : W ∉ 2 • (E' \ {c})
  hc_mem : c ∈ C'
  hc_rank : ∀ a ∈ C', ∀ (Fc : Finset ℕ), (∀ x, x ∈ Fc ↔ x ∈ C') →
    (Fc.filter (· < a)).card = (Nat.unpair k).1 → c = a
  hC_fin : ∀ x ∈ C', x ≤ S
  hF_sub : F ⊆ next.B
  hC_sub : C' ⊆ next.A
  hE'_sub : E' ⊆ next.A
  hF_inter : next.B ∩ Set.Iic Q = F
  hC_inter : next.A ∩ Set.Iic S = C'
  hE'_inter : next.A ∩ Set.Iic W = E'
  hA_inter : next.A ∩ Set.Iic blk.T = blk.A
  hB_inter : next.B ∩ Set.Iic blk.T = blk.B

private lemma two_mul_mem_of_Icc_sub {S : Set ℕ} {a b : ℕ} (h : Set.Icc a b ⊆ S) (hab : a ≤ b) :
    Set.Icc (2 * a) (2 * b) ⊆ 2 • S := by
  have hsub : 2 • Set.Icc a b ⊆ 2 • S := Set.nsmul_subset_nsmul_left h
  rwa [Set.nsmul_Icc_nat hab 2] at hsub

private lemma add_mem_two_nsmul {S : Set ℕ} {a b c d : ℕ} (h1 : Set.Icc a b ⊆ S)
    (h2 : Set.Icc c d ⊆ S) (hab : a ≤ b) (hcd : c ≤ d) :
    Set.Icc (a + c) (b + d) ⊆ 2 • S := by
  have hsub : Set.Icc a b + Set.Icc c d ⊆ S + S := Set.add_subset_add h1 h2
  rwa [Set.Icc_add_Icc_nat hab hcd, ← two_nsmul] at hsub

private lemma singleton_add_Icc_two_nsmul {S : Set ℕ} {p a b : ℕ} (hp : p ∈ S)
    (h : Set.Icc a b ⊆ S) (hab : a ≤ b) :
    Set.Icc (p + a) (p + b) ⊆ 2 • S :=
  add_mem_two_nsmul (by simpa using Set.singleton_subset_iff.mpr hp) h le_rfl hab

private lemma baseOrderTwoBlock_hpart :
    ({1, 2, 32} ∪ Set.Icc 3 19 ∪ Set.Icc 25 29) ∪
      ({0} ∪ Set.Icc 20 24 ∪ (Set.Icc 30 60 \ {32})) = Set.Icc 0 60 := by
  ext x
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc,
    Set.mem_sdiff, Nat.zero_le, true_and]
  omega

private lemma baseOrderTwoBlock_hdisj :
    Disjoint ({1, 2, 32} ∪ Set.Icc 3 19 ∪ Set.Icc 25 29 : Set ℕ)
      ({0} ∪ Set.Icc 20 24 ∪ (Set.Icc 30 60 \ {32})) := by
  rw [Set.disjoint_left]
  intro x hxA hxB
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff, Set.mem_Icc,
    Set.mem_sdiff] at hxA hxB
  omega

private def baseOrderTwoBlock : OrderTwoBlock where
  T := 60
  U := 30
  A := {1, 2, 32} ∪ Set.Icc 3 19 ∪ Set.Icc 25 29
  B := {0} ∪ Set.Icc 20 24 ∪ (Set.Icc 30 60 \ {32})
  hU := le_rfl
  hT := rfl
  hpart := baseOrderTwoBlock_hpart
  hdisj := baseOrderTwoBlock_hdisj
  h0 := by simp
  h1 := by simp
  h2 := by simp
  h20 := fun _ hx ↦ Or.inl (Or.inr hx)
  hUT := fun _ hx1 hx2 hne ↦ Or.inr ⟨⟨hx1, hx2⟩, hne⟩
  hsucc := by
    rw [two_nsmul, Set.mem_add]
    exact ⟨29, Or.inr ⟨by omega, by omega⟩, 32, Or.inl (Or.inl (by simp)), by omega⟩

private lemma OrderTwoBlock.mem_Icc {blk : OrderTwoBlock} {x : ℕ}
    (hx : x ∈ blk.A ∪ blk.B) : x ≤ blk.T := by
  rw [blk.hpart] at hx
  exact (Set.mem_Icc.mp hx).2

private lemma OrderTwoBlock.A_sub_Icc (blk : OrderTwoBlock) : blk.A ⊆ Set.Icc 1 blk.T := by
  intro c hc
  have hle := blk.mem_Icc (Or.inl hc)
  refine ⟨?_, hle⟩
  by_contra hc0
  have hcz : c = 0 := by omega
  subst hcz
  exact Set.disjoint_left.mp blk.hdisj hc blk.h0

private lemma OrderTwoBlock.B_sub_Icc (blk : OrderTwoBlock) : blk.B ⊆ Set.Icc 0 blk.T :=
  fun _ hd ↦ blk.hpart ▸ Or.inr hd

private lemma stepOne_B_tail {U : ℕ} (hU : 30 ≤ U) {D : Set ℕ}
    (hUT : ∀ x, U ≤ x → x ≤ 2 * U → x ≠ U + 2 → x ∈ D) :
    Set.Icc (2 * U + 1) (4 * U) ⊆ 2 • D := by
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  rw [two_nsmul, Set.mem_add]
  by_cases h1 : z = 2 * U + 1
  · exact ⟨U, hUT U le_rfl (by omega) (by omega), U + 1,
      hUT (U + 1) (by omega) (by omega) (by omega), by omega⟩
  · by_cases h2 : z = 2 * U + 2
    · exact ⟨U + 1, hUT (U + 1) (by omega) (by omega) (by omega), U + 1,
        hUT (U + 1) (by omega) (by omega) (by omega), by omega⟩
    · by_cases h3 : z = 2 * U + 3
      · exact ⟨U, hUT U le_rfl (by omega) (by omega), U + 3,
          hUT (U + 3) (by omega) (by omega) (by omega), by omega⟩
      · by_cases h4 : z = 2 * U + 4
        · exact ⟨U + 1, hUT (U + 1) (by omega) (by omega) (by omega), U + 3,
            hUT (U + 3) (by omega) (by omega) (by omega), by omega⟩
        · by_cases h3U : z ≤ 3 * U
          · exact ⟨U, hUT U le_rfl (by omega) (by omega), z - U,
              hUT (z - U) (by omega) (by omega) (by omega), by omega⟩
          · by_cases h3U2 : z = 3 * U + 2
            · exact ⟨2 * U - 1, hUT (2 * U - 1) (by omega) (by omega) (by omega), U + 3,
                hUT (U + 3) (by omega) (by omega) (by omega), by omega⟩
            · exact ⟨2 * U, hUT (2 * U) (by omega) (by omega) (by omega), z - 2 * U,
                hUT (z - 2 * U) (by omega) (by omega) (by omega), by omega⟩

private def stepOneG (T : ℕ) (C : Set ℕ) : Set ℕ :=
  Set.Icc (2 * T + 1) (3 * T - 1) ∪ {4 * T, 4 * T + 1} ∪
    (Set.Icc (5 * T + 1) (7 * T) \ {6 * T, 6 * T + 1}) ∪
    Set.Icc (8 * T + 1) (9 * T) ∪ {x | ∃ c ∈ C, x = (10 * T + 1) - c}

private def stepOneE (T : ℕ) (C : Set ℕ) : Set ℕ :=
  C ∪ (Set.Icc (T + 1) (10 * T + 1) \ stepOneG T C)

private def stepOneF (T : ℕ) (C D : Set ℕ) : Set ℕ := D ∪ stepOneG T C

private def stepOneC' (T : ℕ) (C : Set ℕ) : Set ℕ :=
  stepOneE T C ∪ Set.Icc (15 * T + 1) (30 * T)

private def stepOneD' (T : ℕ) (C D : Set ℕ) : Set ℕ :=
  stepOneF T C D ∪ Set.Icc (10 * T + 2) (15 * T)

private def stepTwoH (S y : ℕ) : Set ℕ :=
  {2 * S} ∪ Set.Icc (2 * S + 2) (4 * S) ∪ {y, 8 * S + 1}

private def stepTwoE' (S y : ℕ) (C' : Set ℕ) : Set ℕ := C' ∪ stepTwoH S y

private def stepTwoF' (S y : ℕ) (D' : Set ℕ) : Set ℕ :=
  D' ∪ (Set.Icc (S + 1) (8 * S + 1) \ stepTwoH S y)

private lemma stepOneG_sub {T : ℕ} (hT : 60 ≤ T) {C : Set ℕ} (hC : C ⊆ Set.Icc 1 T) :
    stepOneG T C ⊆ Set.Icc (2 * T + 1) (10 * T) := by
  intro x hx
  simp only [stepOneG, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq] at hx
  rcases hx with ((((⟨_, _⟩ | (_ | _)) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) | ⟨c, hc, _⟩)
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · exact ⟨by omega, by omega⟩
  · have := Set.mem_Icc.mp (hC hc)
    exact ⟨by omega, by omega⟩

private lemma stepOne_notMem_G {T : ℕ} (hT : 60 ≤ T) {C : Set ℕ} (hC : C ⊆ Set.Icc 1 T)
    {x : ℕ} (hx : (T + 1 ≤ x ∧ x ≤ 2 * T) ∨ (3 * T ≤ x ∧ x ≤ 4 * T - 1) ∨
      (4 * T + 2 ≤ x ∧ x ≤ 5 * T) ∨ x = 6 * T ∨ x = 6 * T + 1 ∨
      (7 * T + 1 ≤ x ∧ x ≤ 8 * T) ∨ x = 10 * T + 1) :
    x ∉ stepOneG T C := by
  intro hxG
  simp only [stepOneG, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
    Set.mem_sdiff, Set.mem_ofPred_eq] at hxG
  rcases hxG with ((((⟨_, _⟩ | h4) | ⟨⟨_, _⟩, hne⟩) | ⟨_, _⟩) | ⟨c, hc, _⟩)
  · rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ <;> omega
  · rcases h4 with _ | _ <;>
      rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ <;> omega
  · rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | h6 | h61 | ⟨_, _⟩ | _
    · omega
    · omega
    · omega
    · exact hne (Or.inl h6)
    · exact hne (Or.inr h61)
    · omega
    · omega
  · rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ <;> omega
  · have := Set.mem_Icc.mp (hC hc)
    rcases hx with ⟨_, _⟩ | ⟨_, _⟩ | ⟨_, _⟩ | _ | _ | ⟨_, _⟩ | _ <;> omega

private lemma stepOne_E_blocks {T : ℕ} (hT : 60 ≤ T) {C : Set ℕ} (hC : C ⊆ Set.Icc 1 T) :
    Set.Icc (T + 1) (2 * T) ⊆ stepOneE T C ∧
      Set.Icc (3 * T) (4 * T - 1) ⊆ stepOneE T C ∧
      Set.Icc (4 * T + 2) (5 * T) ⊆ stepOneE T C ∧
      Set.Icc (6 * T) (6 * T + 1) ⊆ stepOneE T C ∧
      Set.Icc (7 * T + 1) (8 * T) ⊆ stepOneE T C ∧
      (10 * T + 1) ∈ stepOneE T C := by
  refine ⟨fun x hx ↦ Or.inr ⟨⟨hx.1, by have := hx.2; omega⟩,
      stepOne_notMem_G hT hC (Or.inl ⟨hx.1, hx.2⟩)⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩,
      stepOne_notMem_G hT hC (Or.inr (Or.inl ⟨hx.1, hx.2⟩))⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩,
      stepOne_notMem_G hT hC (Or.inr (Or.inr (Or.inl ⟨hx.1, hx.2⟩)))⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩,
      stepOne_notMem_G hT hC (by
        have h1 := hx.1; have h2 := hx.2
        rcases eq_or_lt_of_le h1 with rfl | _
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega))))))⟩,
    fun x hx ↦ Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩,
      stepOne_notMem_G hT hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hx.1, hx.2⟩))))))⟩,
    Or.inr ⟨⟨by omega, le_rfl⟩,
      stepOne_notMem_G hT hC (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))))⟩⟩

private lemma stepOne_E_cover (blk : OrderTwoBlock) :
    Set.Icc (blk.T + 1) (10 * blk.T + 1) ⊆ 2 • stepOneE blk.T blk.A := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hbl := stepOne_E_blocks hT_ge blk.A_sub_Icc
  have hsuccE : blk.T + 1 ∈ 2 • stepOneE blk.T blk.A :=
    Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl hx) blk.hsucc
  have h1E : 1 ∈ stepOneE blk.T blk.A := Or.inl blk.h1
  have hI1 := singleton_add_Icc_two_nsmul h1E hbl.1 (by omega)
  have hI2 := two_mul_mem_of_Icc_sub hbl.1 (by omega)
  have hI3 := add_mem_two_nsmul hbl.1 hbl.2.1 (by omega) (by omega)
  have hI4 := two_mul_mem_of_Icc_sub hbl.2.1 (by omega)
  have hI5 := add_mem_two_nsmul hbl.2.1 hbl.2.2.1 (by omega) (by omega)
  have hI6 := two_mul_mem_of_Icc_sub hbl.2.2.1 (by omega)
  have hQ_mem : 10 * blk.T + 1 ∈ 2 • stepOneE blk.T blk.A := by
    rw [two_nsmul, Set.mem_add]
    exact ⟨3 * blk.T, hbl.2.1 ⟨le_rfl, by omega⟩,
      7 * blk.T + 1, hbl.2.2.2.2.1 ⟨le_rfl, by omega⟩, by omega⟩
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z = blk.T + 1
  · exact h1 ▸ hsuccE
  · by_cases h2 : z ≤ 2 * blk.T + 1
    · exact hI1 ⟨by omega, by omega⟩
    · by_cases h3 : z ≤ 4 * blk.T
      · exact hI2 ⟨by omega, by omega⟩
      · by_cases h4 : z ≤ 6 * blk.T - 1
        · exact hI3 ⟨by omega, by omega⟩
        · by_cases h5 : z ≤ 8 * blk.T - 2
          · exact hI4 ⟨by omega, by omega⟩
          · by_cases h6 : z ≤ 9 * blk.T - 1
            · exact hI5 ⟨by omega, by omega⟩
            · by_cases h7 : z ≤ 10 * blk.T
              · exact hI6 ⟨by omega, by omega⟩
              · have hzQ : z = 10 * blk.T + 1 := by omega
                exact hzQ ▸ hQ_mem

private lemma stepOne_F_cover_pieces (blk : OrderTwoBlock) :
    let T := blk.T
    let F := stepOneF T blk.A blk.B
    Set.Icc (2 * T + 1) (3 * T - 1) ⊆ F ∧
      Set.Icc (5 * T + 1) (6 * T - 1) ⊆ F ∧
      Set.Icc (6 * T + 2) (7 * T) ⊆ F ∧
      Set.Icc (8 * T + 1) (9 * T) ⊆ F := by
  intro T F
  have hT_ge : 60 ≤ T := by have := blk.hU; have := blk.hT; omega
  have hG3 : Set.Icc (5 * T + 1) (7 * T) \ {6 * T, 6 * T + 1} ⊆ F := fun _ hx ↦
    Or.inr (Or.inl (Or.inl (Or.inr hx)))
  refine ⟨fun _ hx ↦ Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hx)))),
    fun x hx ↦ hG3 ⟨⟨hx.1, by have := hx.2; omega⟩, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := hx.2; omega⟩,
    fun x hx ↦ hG3 ⟨⟨by have := hx.1; omega, hx.2⟩, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; have := hx.1; omega⟩,
    fun _ hx ↦ Or.inr (Or.inl (Or.inr hx))⟩

private lemma stepOne_F_cover (blk : OrderTwoBlock) :
    Set.Icc (blk.T + 1) (10 * blk.T) ⊆ 2 • stepOneF blk.T blk.A blk.B := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hD_sub : blk.B ⊆ stepOneF blk.T blk.A blk.B := fun _ hx ↦ Or.inl hx
  have h0F : 0 ∈ stepOneF blk.T blk.A blk.B := hD_sub blk.h0
  have hI0 : Set.Icc (blk.T + 1) (2 * blk.T) ⊆ 2 • stepOneF blk.T blk.A blk.B := by
    have hsub := stepOne_B_tail blk.hU (fun x h1 h2 hne ↦ blk.hUT x h1 (blk.hT ▸ h2) hne)
    exact fun _ ⟨hz1, hz2⟩ ↦ Set.nsmul_subset_nsmul_left hD_sub
      (hsub (by have := blk.hT; exact ⟨by omega, by omega⟩))
  obtain ⟨hG1, hG3a, hG3b, hG4⟩ := stepOne_F_cover_pieces blk
  have h4T : 4 * blk.T ∈ stepOneF blk.T blk.A blk.B :=
    Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inl rfl)))))
  have h4T1 : 4 * blk.T + 1 ∈ stepOneF blk.T blk.A blk.B :=
    Or.inr (Or.inl (Or.inl (Or.inl (Or.inr (Or.inr rfl)))))
  have hT_mem : blk.T ∈ stepOneF blk.T blk.A blk.B :=
    hD_sub (blk.hUT blk.T (by have := blk.hT; omega) le_rfl (by have := blk.hT; omega))
  have hT1_mem : blk.T - 1 ∈ stepOneF blk.T blk.A blk.B :=
    hD_sub (blk.hUT (blk.T - 1) (by have := blk.hT; omega) (by omega) (by have := blk.hT; omega))
  have hT2_mem : blk.T - 2 ∈ stepOneF blk.T blk.A blk.B :=
    hD_sub (blk.hUT (blk.T - 2) (by have := blk.hT; omega) (by omega) (by have := blk.hT; omega))
  have h20F : 20 ∈ stepOneF blk.T blk.A blk.B := hD_sub (blk.h20 ⟨by omega, by omega⟩)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 2 * blk.T
  · exact hI0 ⟨hz1, h1⟩
  · by_cases h2 : z ≤ 3 * blk.T - 1
    · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0F, z, hG1 ⟨by omega, h2⟩, zero_add z⟩
    · by_cases h3 : z = 3 * blk.T
      · rw [two_nsmul, Set.mem_add]
        exact ⟨2 * blk.T + 1, hG1 ⟨le_rfl, by omega⟩, blk.T - 1, hT1_mem, by omega⟩
      · by_cases h4 : z ≤ 4 * blk.T - 1
        · rw [two_nsmul, Set.mem_add]
          exact ⟨z - blk.T, hG1 ⟨by omega, by omega⟩, blk.T, hT_mem, by omega⟩
        · by_cases h5 : z = 4 * blk.T
          · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0F, 4 * blk.T, h4T, by omega⟩
          · by_cases h6 : z = 4 * blk.T + 1
            · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0F, 4 * blk.T + 1, h4T1, by omega⟩
            · by_cases h7 : z ≤ 5 * blk.T
              · exact (two_mul_mem_of_Icc_sub hG1 (by omega)) ⟨by omega, by omega⟩
              · by_cases h8 : z ≤ 6 * blk.T - 1
                · rw [two_nsmul, Set.mem_add]
                  exact ⟨0, h0F, z, hG3a ⟨by omega, h8⟩, zero_add z⟩
                · by_cases h9 : z = 6 * blk.T
                  · rw [two_nsmul, Set.mem_add]
                    exact ⟨6 * blk.T - 20, hG3a ⟨by omega, by omega⟩, 20, h20F, by omega⟩
                  · by_cases h10 : z = 6 * blk.T + 1
                    · rw [two_nsmul, Set.mem_add]
                      exact ⟨6 * blk.T - 19, hG3a ⟨by omega, by omega⟩, 20, h20F, by omega⟩
                    · by_cases h11 : z ≤ 7 * blk.T
                      · rw [two_nsmul, Set.mem_add]
                        exact ⟨0, h0F, z, hG3b ⟨by omega, h11⟩, zero_add z⟩
                      · by_cases h12 : z = 7 * blk.T + 1
                        · rw [two_nsmul, Set.mem_add]
                          exact ⟨6 * blk.T + 3, hG3b ⟨by omega, by omega⟩, blk.T - 2, hT2_mem,
                            by omega⟩
                        · by_cases h13 : z ≤ 8 * blk.T
                          · rw [two_nsmul, Set.mem_add]
                            exact ⟨z - blk.T, hG3b ⟨by omega, by omega⟩, blk.T, hT_mem, by omega⟩
                          · by_cases h14 : z ≤ 9 * blk.T
                            · rw [two_nsmul, Set.mem_add]
                              exact ⟨0, h0F, z, hG4 ⟨by omega, h14⟩, zero_add z⟩
                            · rw [two_nsmul, Set.mem_add]
                              exact ⟨z - blk.T, hG4 ⟨by omega, by omega⟩, blk.T, hT_mem, by omega⟩

private lemma stepOne_Q_notMem (blk : OrderTwoBlock) :
    10 * blk.T + 1 ∉ 2 • stepOneF blk.T blk.A blk.B := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hC_sub := blk.A_sub_Icc
  have hD_sub := blk.B_sub_Icc
  have hG_sub := stepOneG_sub hT_ge hC_sub
  rw [two_nsmul, Set.mem_add]
  rintro ⟨b₁, hb₁, b₂, hb₂, hsum⟩
  wlog hle : b₁ ≤ b₂ generalizing b₁ b₂
  · exact this b₂ hb₂ b₁ hb₁ (by omega) (by omega)
  rcases hb₂ with hb₂D | hb₂G
  · have := Set.mem_Icc.mp (hD_sub hb₂D); omega
  · simp only [stepOneG, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff, Set.mem_singleton_iff,
      Set.mem_sdiff, Set.mem_ofPred_eq] at hb₂G
    rcases hb₂G with ((((⟨_, _⟩ | (hb₂4 | hb₂41)) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) | ⟨c, hcC, hxc⟩)
    · omega
    · rcases hb₁ with hb₁D | hb₁G
      · have := Set.mem_Icc.mp (hD_sub hb₁D); omega
      · have := Set.mem_Icc.mp (hG_sub hb₁G); omega
    · rcases hb₁ with hb₁D | hb₁G
      · have := Set.mem_Icc.mp (hD_sub hb₁D); omega
      · have := Set.mem_Icc.mp (hG_sub hb₁G); omega
    · rcases hb₁ with hb₁D | hb₁G
      · have := Set.mem_Icc.mp (hD_sub hb₁D); omega
      · simp only [stepOneG, Set.mem_union, Set.mem_Icc, Set.mem_insert_iff,
          Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_ofPred_eq] at hb₁G
        rcases hb₁G with ((((⟨_, _⟩ | (_ | _)) | ⟨⟨_, _⟩, _⟩) | ⟨_, _⟩) | ⟨d, hdC, _⟩)
        · omega
        · omega
        · omega
        · omega
        · omega
        · have := Set.mem_Icc.mp (hC_sub hdC); omega
    · rcases hb₁ with hb₁D | hb₁G
      · have := Set.mem_Icc.mp (hD_sub hb₁D); omega
      · have := Set.mem_Icc.mp (hG_sub hb₁G); omega
    · have hcI := Set.mem_Icc.mp (hC_sub hcC)
      have hb₁c : b₁ = c := by omega
      subst hb₁c
      rcases hb₁ with hb₁D | hb₁G
      · exact Set.disjoint_left.mp blk.hdisj hcC hb₁D
      · have := Set.mem_Icc.mp (hG_sub hb₁G); omega

private lemma stepOne_C'_cover (blk : OrderTwoBlock) :
    Set.Icc (10 * blk.T + 2) (30 * blk.T) ⊆ 2 • stepOneC' blk.T blk.A := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hbl := stepOne_E_blocks hT_ge blk.A_sub_Icc
  have hE_sub : stepOneE blk.T blk.A ⊆ stepOneC' blk.T blk.A := fun _ hx ↦ Or.inl hx
  have hIcc_C' : Set.Icc (15 * blk.T + 1) (30 * blk.T) ⊆ stepOneC' blk.T blk.A :=
    fun _ hx ↦ Or.inr hx
  have h3T := hbl.2.1.trans hE_sub
  have h4T2 := hbl.2.2.1.trans hE_sub
  have h6_pair := hbl.2.2.2.1.trans hE_sub
  have h7T1 := hbl.2.2.2.2.1.trans hE_sub
  have h1_C' : 1 ∈ stepOneC' blk.T blk.A := hE_sub (Or.inl blk.h1)
  have hI1 := add_mem_two_nsmul h3T h7T1 (by omega) (by omega)
  have hI2 := add_mem_two_nsmul h4T2 h7T1 (by omega) (by omega)
  have hI3 := add_mem_two_nsmul h6_pair h7T1 (by omega) (by omega)
  have hI4 := two_mul_mem_of_Icc_sub h7T1 (by omega)
  have hI5 := singleton_add_Icc_two_nsmul h1_C' hIcc_C' (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 12 * blk.T - 1
  · exact hI1 ⟨by omega, by omega⟩
  · by_cases h2 : z ≤ 13 * blk.T
    · exact hI2 ⟨by omega, by omega⟩
    · by_cases h3 : z ≤ 14 * blk.T + 1
      · exact hI3 ⟨by omega, by omega⟩
      · by_cases h4 : z ≤ 16 * blk.T
        · exact hI4 ⟨by omega, by omega⟩
        · exact hI5 ⟨by omega, by omega⟩

private lemma stepOne_D'_cover (blk : OrderTwoBlock) :
    Set.Icc (10 * blk.T + 2) (30 * blk.T) ⊆ 2 • stepOneD' blk.T blk.A blk.B := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hF_sub : stepOneF blk.T blk.A blk.B ⊆ stepOneD' blk.T blk.A blk.B := fun _ hx ↦ Or.inl hx
  obtain ⟨_, hG3a0, hG3b0, hG40⟩ := stepOne_F_cover_pieces blk
  have hG3a : Set.Icc (5 * blk.T + 1) (6 * blk.T - 1) ⊆ stepOneD' blk.T blk.A blk.B :=
    hG3a0.trans hF_sub
  have hG3b : Set.Icc (6 * blk.T + 2) (7 * blk.T) ⊆ stepOneD' blk.T blk.A blk.B :=
    hG3b0.trans hF_sub
  have hG4 : Set.Icc (8 * blk.T + 1) (9 * blk.T) ⊆ stepOneD' blk.T blk.A blk.B :=
    hG40.trans hF_sub
  have h0_D' : 0 ∈ stepOneD' blk.T blk.A blk.B := hF_sub (Or.inl blk.h0)
  have hIcc_D' : Set.Icc (10 * blk.T + 2) (15 * blk.T) ⊆ stepOneD' blk.T blk.A blk.B :=
    fun _ hx ↦ Or.inr hx
  have hI1 := add_mem_two_nsmul hG3b hG4 (by omega) (by omega)
  have hI2 := add_mem_two_nsmul hG3a hIcc_D' (by omega) (by omega)
  have hI3 := two_mul_mem_of_Icc_sub hIcc_D' (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 15 * blk.T
  · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0_D', z, hIcc_D' ⟨hz1, h1⟩, zero_add z⟩
  · by_cases h2 : z ≤ 16 * blk.T
    · exact hI1 ⟨by omega, by omega⟩
    · by_cases h3 : z ≤ 21 * blk.T - 1
      · exact hI2 ⟨by omega, by omega⟩
      · exact hI3 ⟨by omega, by omega⟩

private lemma stepTwoH_sub {S y : ℕ} (hS : 1800 ≤ S) (hy1 : S + 1 ≤ y) (hy2 : y ≤ 8 * S) :
    stepTwoH S y ⊆ Set.Icc (S + 1) (8 * S + 1) := by
  intro x hx
  simp only [stepTwoH, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc,
    Set.mem_insert_iff] at hx
  rcases hx with ((_ | ⟨_, _⟩) | (_ | _)) <;> exact ⟨by omega, by omega⟩

private lemma stepTwo_W_notMem {S c : ℕ} (hS : 1800 ≤ S) {C' : Set ℕ}
    (hC'_sub : C' ⊆ Set.Icc 1 S) (hc1 : 1 ≤ c) (hcS : c ≤ S) :
    8 * S + 1 ∉ 2 • (stepTwoE' S (8 * S + 1 - c) C' \ {c}) := by
  have hH_sub := stepTwoH_sub hS (y := 8 * S + 1 - c) (by omega) (by omega)
  have hge1 : ∀ e ∈ stepTwoE' S (8 * S + 1 - c) C', 1 ≤ e := fun e he ↦ by
    rcases he with heC' | heH
    · exact (Set.mem_Icc.mp (hC'_sub heC')).1
    · have := (Set.mem_Icc.mp (hH_sub heH)).1; omega
  have hordered : ∀ a b, a ∈ stepTwoE' S (8 * S + 1 - c) C' → a ∉ ({c} : Set ℕ) →
      b ∈ stepTwoE' S (8 * S + 1 - c) C' → a + b = 8 * S + 1 → a ≤ b → False := by
    intro a b haE hac hbE hsum hle
    have ha1 := hge1 a haE
    rcases hbE with hbC' | hbH
    · have := Set.mem_Icc.mp (hC'_sub hbC'); omega
    · simp only [stepTwoH, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc,
        Set.mem_insert_iff] at hbH
      rcases hbH with ((_ | ⟨_, _⟩) | (hy | _))
      · omega
      · omega
      · exact hac (Set.mem_singleton_iff.mpr (by omega))
      · omega
  rw [two_nsmul, Set.mem_add]
  rintro ⟨e₁, ⟨he₁E, he₁c⟩, e₂, ⟨he₂E, he₂c⟩, hsum⟩
  rcases le_or_gt e₁ e₂ with hle | hlt
  · exact hordered e₁ e₂ he₁E he₁c he₂E hsum hle
  · exact hordered e₂ e₁ he₂E he₂c he₁E (by omega) hlt.le

private lemma stepTwo_E'_cover {S c : ℕ} (hS : 1800 ≤ S) (hSev : Even S) {C' : Set ℕ}
    (h1C' : 1 ∈ C') (h2C' : 2 ∈ C') (hIC' : Set.Icc (S / 2 + 1) S ⊆ C') (hcC' : c ∈ C')
    (hcS : c ≤ S) :
    Set.Icc (S + 1) (8 * S + 1) ⊆ 2 • stepTwoE' S (8 * S + 1 - c) C' := by
  obtain ⟨kS, hkS⟩ := hSev
  have hS_half : S = 2 * kS := by omega
  have hhalf_eq : S / 2 = kS := by omega
  have hC'_sub : C' ⊆ stepTwoE' S (8 * S + 1 - c) C' := fun _ hx ↦ Or.inl hx
  have h1E' : 1 ∈ stepTwoE' S (8 * S + 1 - c) C' := hC'_sub h1C'
  have h2E' : 2 ∈ stepTwoE' S (8 * S + 1 - c) C' := hC'_sub h2C'
  have h2SE' : 2 * S ∈ stepTwoE' S (8 * S + 1 - c) C' := Or.inr (Or.inl (Or.inl rfl))
  have hIcc_mid : Set.Icc (2 * S + 2) (4 * S) ⊆ stepTwoE' S (8 * S + 1 - c) C' :=
    fun _ hx ↦ Or.inr (Or.inl (Or.inr hx))
  have hI_low : Set.Icc (S + 1) (2 * S) ⊆ 2 • stepTwoE' S (8 * S + 1 - c) C' := by
    have hcov := Set.Icc_add_mul_subset_nsmul (S := C') (p := 1) (u := S / 2 + 1) (v := S) (m := 2)
      (by omega) h1C' hIC' (by omega) le_rfl
    intro z hz
    rcases hz with ⟨hz1, hz2⟩
    exact Set.nsmul_subset_nsmul_left hC'_sub (hcov ⟨by omega, hz2⟩)
  have hI_step1 := singleton_add_Icc_two_nsmul h1E' hIcc_mid (by omega)
  have hI_step2 := singleton_add_Icc_two_nsmul h2SE' hIcc_mid (by omega)
  have hI_step3 := two_mul_mem_of_Icc_sub hIcc_mid (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 2 * S
  · exact hI_low ⟨hz1, h1⟩
  · by_cases h2 : z = 2 * S + 1
    · rw [two_nsmul, Set.mem_add]; exact ⟨1, h1E', 2 * S, h2SE', by omega⟩
    · by_cases h3 : z = 2 * S + 2
      · rw [two_nsmul, Set.mem_add]; exact ⟨2, h2E', 2 * S, h2SE', by omega⟩
      · by_cases h4 : z ≤ 4 * S + 1
        · exact hI_step1 ⟨by omega, by omega⟩
        · by_cases h5 : z ≤ 6 * S
          · exact hI_step2 ⟨by omega, by omega⟩
          · by_cases h6 : z ≤ 8 * S
            · exact hI_step3 ⟨by omega, by omega⟩
            · have hzW : z = 8 * S + 1 := by omega
              rw [hzW, two_nsmul, Set.mem_add]
              exact ⟨c, hC'_sub hcC', 8 * S + 1 - c, Or.inr (Or.inr (Or.inl rfl)), by omega⟩

private lemma stepTwo_F'_tail_sub {S y : ℕ} (hy1 : y ≤ 8 * S) {D' : Set ℕ}
    {x : ℕ} (hx : x ∈ Set.Icc (4 * S + 1) (8 * S)) (hne : x ≠ y) :
    x ∈ stepTwoF' S y D' := by
  refine Or.inr ⟨⟨by have := hx.1; omega, by have := hx.2; omega⟩, fun hxH ↦ ?_⟩
  simp only [stepTwoH, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc,
    Set.mem_insert_iff] at hxH
  rcases hxH with ((rfl | ⟨_, _⟩) | (rfl | rfl))
  · have := hx.1; omega
  · have := hx.1; omega
  · exact hne rfl
  · have := hx.2; omega

private lemma stepTwo_F'_cover {S c : ℕ} (hS : 1800 ≤ S) {D' : Set ℕ}
    (h0D' : 0 ∈ D') (h20D' : Set.Icc 20 24 ⊆ D') (hc1 : 1 ≤ c) (hcS : c ≤ S) :
    Set.Icc (S + 1) (8 * S + 1) ⊆ 2 • stepTwoF' S (8 * S + 1 - c) D' := by
  have hy_hi : 8 * S + 1 - c ≤ 8 * S := by omega
  have hD'_sub : D' ⊆ stepTwoF' S (8 * S + 1 - c) D' := fun _ hx ↦ Or.inl hx
  have h0F' : 0 ∈ stepTwoF' S (8 * S + 1 - c) D' := hD'_sub h0D'
  have h20F' : 20 ∈ stepTwoF' S (8 * S + 1 - c) D' := hD'_sub (h20D' ⟨by omega, by omega⟩)
  have h21F' : 21 ∈ stepTwoF' S (8 * S + 1 - c) D' := hD'_sub (h20D' ⟨by omega, by omega⟩)
  have hF1 : Set.Icc (S + 1) (2 * S - 1) ⊆ stepTwoF' S (8 * S + 1 - c) D' := fun x hx ↦
    Or.inr ⟨⟨hx.1, by have := hx.2; omega⟩, fun hxH ↦ by
      simp only [stepTwoH, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc,
        Set.mem_insert_iff] at hxH
      rcases hxH with ((_ | ⟨_, _⟩) | (_ | _)) <;> have := hx.2 <;> omega⟩
  have h2S1_F' : 2 * S + 1 ∈ stepTwoF' S (8 * S + 1 - c) D' :=
    Or.inr ⟨⟨by omega, by omega⟩, fun hxH ↦ by
      simp only [stepTwoH, Set.mem_union, Set.mem_singleton_iff, Set.mem_Icc,
        Set.mem_insert_iff] at hxH
      rcases hxH with ((_ | ⟨_, _⟩) | (_ | _)) <;> omega⟩
  have hI_mid1 := two_mul_mem_of_Icc_sub hF1 (by omega)
  have hI_mid2 := singleton_add_Icc_two_nsmul h2S1_F' hF1 (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 2 * S - 1
  · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0F', z, hF1 ⟨hz1, h1⟩, zero_add z⟩
  · by_cases h2 : z = 2 * S
    · rw [two_nsmul, Set.mem_add]
      exact ⟨2 * S - 20, hF1 ⟨by omega, by omega⟩, 20, h20F', by omega⟩
    · by_cases h3 : z = 2 * S + 1
      · rw [two_nsmul, Set.mem_add]; exact ⟨0, h0F', 2 * S + 1, h2S1_F', by omega⟩
      · by_cases h4 : z ≤ 4 * S - 2
        · exact hI_mid1 ⟨by omega, by omega⟩
        · by_cases h5 : z ≤ 4 * S
          · exact hI_mid2 ⟨by omega, by omega⟩
          · by_cases h6 : z ≤ 8 * S
            · by_cases hzy : z = 8 * S + 1 - c
              · rw [two_nsmul, Set.mem_add]
                exact ⟨(8 * S + 1 - c) - 20, stepTwo_F'_tail_sub hy_hi ⟨by omega, by omega⟩
                  (by omega), 20, h20F', by omega⟩
              · rw [two_nsmul, Set.mem_add]
                exact ⟨0, h0F', z, stepTwo_F'_tail_sub hy_hi ⟨by omega, h6⟩ hzy, zero_add z⟩
            · have hzW : z = 8 * S + 1 := by omega
              rw [hzW, two_nsmul, Set.mem_add]
              by_cases hy20 : 8 * S + 1 - 20 = 8 * S + 1 - c
              · exact ⟨8 * S + 1 - 21, stepTwo_F'_tail_sub hy_hi ⟨by omega, by omega⟩ (by omega),
                  21, h21F', by omega⟩
              · exact ⟨8 * S + 1 - 20, stepTwo_F'_tail_sub hy_hi ⟨by omega, by omega⟩ hy20,
                  20, h20F', by omega⟩

private lemma stepTwo_A''_cover {S : ℕ} (hS : 1800 ≤ S) (E' : Set ℕ)
    (h1E' : 1 ∈ E') (hWE' : 8 * S + 1 ∈ E') (hmidE' : Set.Icc (2 * S + 2) (4 * S) ⊆ E') :
    Set.Icc (8 * S + 2) (26 * S + 3) ⊆ 2 • (E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3}) := by
  have hE'_sub : E' ⊆ E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} :=
    fun _ hx ↦ Or.inl (Or.inl hx)
  have h1A'' : 1 ∈ E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} := hE'_sub h1E'
  have hWA'' : 8 * S + 1 ∈ E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} := hE'_sub hWE'
  have hIcc_WR' : Set.Icc (8 * S + 2) (13 * S) ⊆
      E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} := fun _ hx ↦ Or.inl (Or.inr hx)
  have hmid_A'' : Set.Icc (2 * S + 2) (4 * S) ⊆
      E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} := hmidE'.trans hE'_sub
  have hs_A'' : 13 * S + 3 ∈ E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3} := Or.inr rfl
  have hI1 := singleton_add_Icc_two_nsmul h1A'' hIcc_WR' (by omega)
  have hI2 := add_mem_two_nsmul hmid_A'' hIcc_WR' (by omega) (by omega)
  have hI3 := two_mul_mem_of_Icc_sub hIcc_WR' (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z = 8 * S + 2
  · rw [two_nsmul, Set.mem_add]; exact ⟨1, h1A'', 8 * S + 1, hWA'', by omega⟩
  · by_cases h2 : z ≤ 13 * S + 1
    · exact hI1 ⟨by omega, by omega⟩
    · by_cases h3 : z ≤ 17 * S
      · exact hI2 ⟨by omega, by omega⟩
      · by_cases h4 : z ≤ 26 * S
        · exact hI3 ⟨by omega, by omega⟩
        · by_cases h5 : z = 26 * S + 1
          · rw [two_nsmul, Set.mem_add]
            exact ⟨13 * S - 2, hIcc_WR' ⟨by omega, by omega⟩, 13 * S + 3, hs_A'', by omega⟩
          · by_cases h6 : z = 26 * S + 2
            · rw [two_nsmul, Set.mem_add]
              exact ⟨13 * S - 1, hIcc_WR' ⟨by omega, by omega⟩, 13 * S + 3, hs_A'', by omega⟩
            · rw [two_nsmul, Set.mem_add]
              exact ⟨13 * S, hIcc_WR' ⟨by omega, le_rfl⟩, 13 * S + 3, hs_A'', by omega⟩

private lemma stepTwo_B''_cover {S c : ℕ} (hS : 1800 ≤ S) (hc1 : 1 ≤ c) (hcS : c ≤ S)
    {D' : Set ℕ} (h0D' : 0 ∈ D') :
    Set.Icc (8 * S + 2) (26 * S + 2) ⊆
      2 • (stepTwoF' S (8 * S + 1 - c) D' ∪
        (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3})) := by
  have hy_hi : 8 * S + 1 - c ≤ 8 * S := by omega
  have hF'_sub : stepTwoF' S (8 * S + 1 - c) D' ⊆
      stepTwoF' S (8 * S + 1 - c) D' ∪ (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3}) :=
    fun _ hx ↦ Or.inl hx
  have h0B'' : 0 ∈
      stepTwoF' S (8 * S + 1 - c) D' ∪ (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3}) :=
    hF'_sub (Or.inl h0D')
  have h4S7S : Set.Icc (4 * S + 1) (7 * S) ⊆
      stepTwoF' S (8 * S + 1 - c) D' ∪ (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3}) :=
    fun x hx ↦ hF'_sub (stepTwo_F'_tail_sub hy_hi ⟨hx.1, by have := hx.2; omega⟩ (by
      have := hx.2; omega))
  have hI1 := two_mul_mem_of_Icc_sub h4S7S (by omega)
  intro z hz
  rcases hz with ⟨hz1, hz2⟩
  by_cases h1 : z ≤ 14 * S
  · exact hI1 ⟨by omega, by omega⟩
  · rw [two_nsmul, Set.mem_add]
    exact ⟨0, h0B'', z, Or.inr ⟨⟨by omega, hz2⟩, Set.mem_singleton_iff.not.mpr (by omega)⟩,
      zero_add z⟩

private lemma stepOne_EF_part_disj (blk : OrderTwoBlock) :
    stepOneE blk.T blk.A ⊆ Set.Icc 1 (10 * blk.T + 1) ∧
      stepOneF blk.T blk.A blk.B ⊆ Set.Icc 0 (10 * blk.T) ∧
      stepOneE blk.T blk.A ∪ stepOneF blk.T blk.A blk.B = Set.Icc 0 (10 * blk.T + 1) ∧
      Disjoint (stepOneE blk.T blk.A) (stepOneF blk.T blk.A blk.B) := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hG_sub := stepOneG_sub hT_ge blk.A_sub_Icc
  have hE_sub : stepOneE blk.T blk.A ⊆ Set.Icc 1 (10 * blk.T + 1) := fun x hx ↦ by
    rcases hx with hxC | ⟨⟨hx1, hx2⟩, _⟩
    · have := Set.mem_Icc.mp (blk.A_sub_Icc hxC); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hx2⟩
  have hF_sub : stepOneF blk.T blk.A blk.B ⊆ Set.Icc 0 (10 * blk.T) := fun x hx ↦ by
    rcases hx with hxD | hxG
    · have := Set.mem_Icc.mp (blk.B_sub_Icc hxD); exact ⟨by omega, by omega⟩
    · have := Set.mem_Icc.mp (hG_sub hxG); exact ⟨by omega, by omega⟩
  refine ⟨hE_sub, hF_sub, ?_, ?_⟩
  · ext x
    simp only [stepOneE, stepOneF, Set.mem_union, Set.mem_sdiff, Set.mem_Icc]
    constructor
    · rintro ((hxC | ⟨⟨_, _⟩, _⟩) | (hxD | hxG))
      · have := Set.mem_Icc.mp (blk.A_sub_Icc hxC); omega
      · omega
      · have := Set.mem_Icc.mp (blk.B_sub_Icc hxD); omega
      · have := Set.mem_Icc.mp (hG_sub hxG); omega
    · rintro ⟨_, hxQ⟩
      by_cases hxT : x ≤ blk.T
      · have hxCD : x ∈ blk.A ∪ blk.B := by rw [blk.hpart]; exact ⟨by omega, hxT⟩
        rcases hxCD with hxC | hxD
        · exact Or.inl (Or.inl hxC)
        · exact Or.inr (Or.inl hxD)
      · by_cases hxG : x ∈ stepOneG blk.T blk.A
        · exact Or.inr (Or.inr hxG)
        · exact Or.inl (Or.inr ⟨⟨by omega, hxQ⟩, hxG⟩)
  · rw [Set.disjoint_left]
    rintro x (hxC | ⟨⟨hx1, _⟩, hxnG⟩) (hxD | hxG)
    · exact Set.disjoint_left.mp blk.hdisj hxC hxD
    · have := Set.mem_Icc.mp (blk.A_sub_Icc hxC); have := Set.mem_Icc.mp (hG_sub hxG); omega
    · have := Set.mem_Icc.mp (blk.B_sub_Icc hxD); omega
    · exact hxnG hxG

private lemma stepOne_CD'_part_disj (blk : OrderTwoBlock) :
    stepOneC' blk.T blk.A ⊆ Set.Icc 1 (30 * blk.T) ∧
      stepOneD' blk.T blk.A blk.B ⊆ Set.Icc 0 (30 * blk.T) ∧
      stepOneC' blk.T blk.A ∪ stepOneD' blk.T blk.A blk.B = Set.Icc 0 (30 * blk.T) ∧
      Disjoint (stepOneC' blk.T blk.A) (stepOneD' blk.T blk.A blk.B) := by
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  obtain ⟨hE_sub, hF_sub, hEF_part, hEF_disj⟩ := stepOne_EF_part_disj blk
  have hC'_sub : stepOneC' blk.T blk.A ⊆ Set.Icc 1 (30 * blk.T) := fun x hx ↦ by
    rcases hx with hxE | ⟨hx1, hx2⟩
    · have := Set.mem_Icc.mp (hE_sub hxE); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hx2⟩
  have hD'_sub : stepOneD' blk.T blk.A blk.B ⊆ Set.Icc 0 (30 * blk.T) := fun x hx ↦ by
    rcases hx with hxF | ⟨hx1, hx2⟩
    · have := Set.mem_Icc.mp (hF_sub hxF); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, by omega⟩
  refine ⟨hC'_sub, hD'_sub, ?_, ?_⟩
  · ext x
    simp only [stepOneC', stepOneD', Set.mem_union, Set.mem_Icc]
    constructor
    · rintro ((hxE | ⟨_, _⟩) | (hxF | ⟨_, _⟩))
      · have := Set.mem_Icc.mp (hE_sub hxE); omega
      · omega
      · have := Set.mem_Icc.mp (hF_sub hxF); omega
      · omega
    · rintro ⟨_, hxS⟩
      by_cases hxQ : x ≤ 10 * blk.T + 1
      · have hxEF : x ∈ stepOneE blk.T blk.A ∪ stepOneF blk.T blk.A blk.B := by
          rw [hEF_part]; exact ⟨by omega, hxQ⟩
        rcases hxEF with hxE | hxF
        · exact Or.inl (Or.inl hxE)
        · exact Or.inr (Or.inl hxF)
      · by_cases hxR : x ≤ 15 * blk.T
        · exact Or.inr (Or.inr ⟨by omega, hxR⟩)
        · exact Or.inl (Or.inr ⟨by omega, hxS⟩)
  · rw [Set.disjoint_left]
    rintro x (hxE | ⟨hx1, hx2⟩) (hxF | ⟨hy1, hy2⟩)
    · exact Set.disjoint_left.mp hEF_disj hxE hxF
    · have := Set.mem_Icc.mp (hE_sub hxE); omega
    · have := Set.mem_Icc.mp (hF_sub hxF); omega
    · omega

private lemma stepTwo_E'F'_part_disj {S c : ℕ} (hS : 1800 ≤ S) (hc1 : 1 ≤ c) (hcS : c ≤ S)
    {C' D' : Set ℕ} (hC'_sub : C' ⊆ Set.Icc 1 S) (hD'_sub : D' ⊆ Set.Icc 0 S)
    (hCD'_part : C' ∪ D' = Set.Icc 0 S) (hCD'_disj : Disjoint C' D') :
    stepTwoE' S (8 * S + 1 - c) C' ⊆ Set.Icc 1 (8 * S + 1) ∧
      stepTwoF' S (8 * S + 1 - c) D' ⊆ Set.Icc 0 (8 * S + 1) ∧
      stepTwoE' S (8 * S + 1 - c) C' ∪ stepTwoF' S (8 * S + 1 - c) D' =
        Set.Icc 0 (8 * S + 1) ∧
      Disjoint (stepTwoE' S (8 * S + 1 - c) C') (stepTwoF' S (8 * S + 1 - c) D') := by
  have hH_sub := stepTwoH_sub hS (y := 8 * S + 1 - c) (by omega) (by omega)
  have hE'_sub : stepTwoE' S (8 * S + 1 - c) C' ⊆ Set.Icc 1 (8 * S + 1) := fun x hx ↦ by
    rcases hx with hxC' | hxH
    · have := Set.mem_Icc.mp (hC'_sub hxC'); exact ⟨by omega, by omega⟩
    · have := Set.mem_Icc.mp (hH_sub hxH); exact ⟨by omega, by omega⟩
  have hF'_sub : stepTwoF' S (8 * S + 1 - c) D' ⊆ Set.Icc 0 (8 * S + 1) := fun x hx ↦ by
    rcases hx with hxD' | ⟨⟨hx1, hx2⟩, _⟩
    · have := Set.mem_Icc.mp (hD'_sub hxD'); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hx2⟩
  refine ⟨hE'_sub, hF'_sub, ?_, ?_⟩
  · ext x
    simp only [stepTwoE', stepTwoF', Set.mem_union, Set.mem_sdiff, Set.mem_Icc]
    constructor
    · rintro ((hxC' | hxH) | (hxD' | ⟨⟨_, _⟩, _⟩))
      · have := Set.mem_Icc.mp (hC'_sub hxC'); omega
      · have := Set.mem_Icc.mp (hH_sub hxH); omega
      · have := Set.mem_Icc.mp (hD'_sub hxD'); omega
      · omega
    · rintro ⟨_, hxW⟩
      by_cases hxS : x ≤ S
      · have hxCD : x ∈ C' ∪ D' := by rw [hCD'_part]; exact ⟨by omega, hxS⟩
        rcases hxCD with hxC' | hxD'
        · exact Or.inl (Or.inl hxC')
        · exact Or.inr (Or.inl hxD')
      · by_cases hxH : x ∈ stepTwoH S (8 * S + 1 - c)
        · exact Or.inl (Or.inr hxH)
        · exact Or.inr (Or.inr ⟨⟨by omega, hxW⟩, hxH⟩)
  · rw [Set.disjoint_left]
    rintro x (hxC' | hxH) (hxD' | ⟨⟨hx1, _⟩, hxnH⟩)
    · exact Set.disjoint_left.mp hCD'_disj hxC' hxD'
    · have := Set.mem_Icc.mp (hC'_sub hxC'); omega
    · have := Set.mem_Icc.mp (hD'_sub hxD'); have := Set.mem_Icc.mp (hH_sub hxH); omega
    · exact hxnH hxH

private lemma stepTwo_A''B''_part_disj {S : ℕ} (hS : 1800 ≤ S) {E' F' : Set ℕ}
    (hE'_sub : E' ⊆ Set.Icc 1 (8 * S + 1)) (hF'_sub : F' ⊆ Set.Icc 0 (8 * S + 1))
    (hE'F'_part : E' ∪ F' = Set.Icc 0 (8 * S + 1)) (hE'F'_disj : Disjoint E' F') :
    let A'' := E' ∪ Set.Icc (8 * S + 2) (13 * S) ∪ {13 * S + 3}
    let B'' := F' ∪ (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3})
    A'' ∪ B'' = Set.Icc 0 (26 * S + 2) ∧ Disjoint A'' B'' := by
  intro A'' B''
  refine ⟨?_, ?_⟩
  · ext x
    simp only [A'', B'', Set.mem_union, Set.mem_singleton_iff, Set.mem_sdiff, Set.mem_Icc]
    constructor
    · rintro (((hxE' | ⟨_, _⟩) | rfl) | (hxF' | ⟨⟨_, _⟩, _⟩))
      · have := Set.mem_Icc.mp (hE'_sub hxE'); omega
      · omega
      · omega
      · have := Set.mem_Icc.mp (hF'_sub hxF'); omega
      · omega
    · rintro ⟨_, hxT''⟩
      by_cases hxW : x ≤ 8 * S + 1
      · have hxEF : x ∈ E' ∪ F' := by rw [hE'F'_part]; exact ⟨by omega, hxW⟩
        rcases hxEF with hxE' | hxF'
        · exact Or.inl (Or.inl (Or.inl hxE'))
        · exact Or.inr (Or.inl hxF')
      · by_cases hxR' : x ≤ 13 * S
        · exact Or.inl (Or.inl (Or.inr ⟨by omega, hxR'⟩))
        · by_cases hxs : x = 13 * S + 3
          · exact Or.inl (Or.inr hxs)
          · exact Or.inr (Or.inr ⟨⟨by omega, hxT''⟩, hxs⟩)
  · rw [Set.disjoint_left]
    rintro x ((hxE' | ⟨hx1, hx2⟩) | rfl) (hxF' | ⟨⟨hy1, _⟩, hne⟩)
    · exact Set.disjoint_left.mp hE'F'_disj hxE' hxF'
    · have := Set.mem_Icc.mp (hE'_sub hxE'); omega
    · have := Set.mem_Icc.mp (hF'_sub hxF'); omega
    · omega
    · have := Set.mem_Icc.mp (hF'_sub hxF'); omega
    · exact hne rfl

private lemma stepOrderTwo_inters {T c : ℕ} (hT : 60 ≤ T) (hc1 : 1 ≤ c) (hcS : c ≤ 30 * T)
    {C D : Set ℕ} (hC : C ⊆ Set.Icc 1 T) (hD : D ⊆ Set.Icc 0 T) :
    let S := 30 * T
    let W := 8 * S + 1
    let F := stepOneF T C D
    let C' := stepOneC' T C
    let E' := stepTwoE' S (W - c) C'
    let A'' := E' ∪ Set.Icc (W + 1) (13 * S) ∪ {13 * S + 3}
    let B'' := stepTwoF' S (W - c) (stepOneD' T C D) ∪
      (Set.Icc (13 * S + 1) (26 * S + 2) \ {13 * S + 3})
    B'' ∩ Set.Iic (10 * T + 1) = F ∧ A'' ∩ Set.Iic S = C' ∧ A'' ∩ Set.Iic W = E' ∧
      A'' ∩ Set.Iic T = C ∧ B'' ∩ Set.Iic T = D := by
  intro S W F C' E' A'' B''
  have hS_eq : S = 30 * T := rfl
  have hW_eq : W = 8 * (30 * T) + 1 := rfl
  have hS_ge : 1800 ≤ 30 * T := by omega
  have hG_sub := stepOneG_sub hT hC
  have hH_sub := stepTwoH_sub hS_ge (y := W - c) (by omega) (by omega)
  have hE_sub : stepOneE T C ⊆ Set.Icc 1 (10 * T + 1) := fun x hx ↦ by
    rcases hx with hxC | ⟨⟨hx1, hx2⟩, _⟩
    · have := Set.mem_Icc.mp (hC hxC); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hx2⟩
  have hC'_sub : C' ⊆ Set.Icc 1 (30 * T) := fun x hx ↦ by
    rcases hx with hxE | ⟨hx1, hx2⟩
    · have := Set.mem_Icc.mp (hE_sub hxE); exact ⟨by omega, by omega⟩
    · exact ⟨by omega, hx2⟩
  have hE'_sub : E' ⊆ Set.Icc 1 W := fun x hx ↦ by
    rcases hx with hxC' | hxH
    · have := Set.mem_Icc.mp (hC'_sub hxC'); exact ⟨by omega, by omega⟩
    · have := Set.mem_Icc.mp (hH_sub hxH); exact ⟨by omega, by omega⟩
  have hF_sub : F ⊆ Set.Icc 0 (10 * T) := fun x hx ↦ by
    rcases hx with hxD | hxG
    · have := Set.mem_Icc.mp (hD hxD); exact ⟨by omega, by omega⟩
    · have := Set.mem_Icc.mp (hG_sub hxG); exact ⟨by omega, by omega⟩
  have hBF : B'' ∩ Set.Iic (10 * T + 1) = F := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨((hxF | ⟨hx1, _⟩) | ⟨⟨hx1, _⟩, _⟩) | ⟨⟨hx1, _⟩, _⟩, hxQ⟩
      · exact hxF
      · omega
      · omega
      · omega
    · intro hxF
      have := Set.mem_Icc.mp (hF_sub hxF)
      exact ⟨Or.inl (Or.inl (Or.inl hxF)), by omega⟩
  have hAC' : A'' ∩ Set.Iic (30 * T) = C' := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨((hxC' | hxH) | ⟨hx1, _⟩) | hxR, hxS⟩
      · exact hxC'
      · have := Set.mem_Icc.mp (hH_sub hxH); omega
      · omega
      · simp only [Set.mem_singleton_iff] at hxR; omega
    · intro hxC'
      exact ⟨Or.inl (Or.inl (Or.inl hxC')), (Set.mem_Icc.mp (hC'_sub hxC')).2⟩
  have hAE' : A'' ∩ Set.Iic W = E' := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨(hxE' | ⟨hx1, _⟩) | hxR, hxW⟩
      · exact hxE'
      · omega
      · simp only [Set.mem_singleton_iff] at hxR; omega
    · intro hxE'
      exact ⟨Or.inl (Or.inl hxE'), (Set.mem_Icc.mp (hE'_sub hxE')).2⟩
  have hAC : A'' ∩ Set.Iic T = C := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨(((((hxC | ⟨⟨hx1, _⟩, _⟩) | ⟨hx1, _⟩) | hxH) | ⟨hx1, _⟩) | hxR), hxT⟩
      · exact hxC
      · omega
      · omega
      · have := Set.mem_Icc.mp (hH_sub hxH); omega
      · omega
      · simp only [Set.mem_singleton_iff] at hxR; omega
    · intro hxC
      have := Set.mem_Icc.mp (hC hxC)
      exact ⟨Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hxC)))), by omega⟩
  have hBD : B'' ∩ Set.Iic T = D := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨(((hxD | hxG) | ⟨hx1, _⟩) | ⟨⟨hx1, _⟩, _⟩) | ⟨⟨hx1, _⟩, _⟩, hxT⟩
      · exact hxD
      · have := Set.mem_Icc.mp (hG_sub hxG); omega
      · omega
      · omega
      · omega
    · intro hxD
      exact ⟨Or.inl (Or.inl (Or.inl (Or.inl hxD))), (Set.mem_Icc.mp (hD hxD)).2⟩
  exact ⟨hBF, hAC', hAE', hAC, hBD⟩

private noncomputable def stepOrderTwo (k : ℕ) (blk : OrderTwoBlock) (hk : k < 15 * blk.T) :
    OrderTwoStep k blk := by
  classical
  have hT_ge : 60 ≤ blk.T := by have := blk.hU; have := blk.hT; omega
  have hS_ge : 1800 ≤ 30 * blk.T := by omega
  have hS_ev : Even (30 * blk.T) := ⟨15 * blk.T, by omega⟩
  obtain ⟨hC'_sub_Icc, hD'_sub_Icc, hCD'_part, hCD'_disj⟩ := stepOne_CD'_part_disj blk
  have h0D' : 0 ∈ stepOneD' blk.T blk.A blk.B := Or.inl (Or.inl blk.h0)
  have h1C' : 1 ∈ stepOneC' blk.T blk.A := Or.inl (Or.inl blk.h1)
  have h2C' : 2 ∈ stepOneC' blk.T blk.A := Or.inl (Or.inl blk.h2)
  have hIcc_C' : Set.Icc ((30 * blk.T) / 2 + 1) (30 * blk.T) ⊆ stepOneC' blk.T blk.A := by
    have hdiv : (30 * blk.T) / 2 = 15 * blk.T := by omega
    rw [hdiv]
    exact fun _ hx ↦ Or.inr hx
  let FC : Finset ℕ := (Finset.Icc 0 (30 * blk.T)).filter (· ∈ stepOneC' blk.T blk.A)
  have hFC_mem : ∀ x, x ∈ FC ↔ x ∈ stepOneC' blk.T blk.A := fun x ↦ by
    simp only [FC, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
    exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(Set.mem_Icc.mp (hC'_sub_Icc hx)).2, hx⟩⟩
  have hFC_card : k < FC.card := by
    have hsub : Finset.Icc (15 * blk.T + 1) (30 * blk.T) ⊆ FC := fun x hx ↦
      (hFC_mem x).mpr (Or.inr (Finset.mem_Icc.mp hx))
    have hle := Finset.card_le_card hsub
    rw [Nat.card_Icc] at hle
    omega
  have hk_unpair : (Nat.unpair k).1 < FC.card := lt_of_le_of_lt (Nat.unpair_left_le k) hFC_card
  let c : ℕ := FC.orderEmbOfFin rfl ⟨(Nat.unpair k).1, hk_unpair⟩
  have hc_mem : c ∈ stepOneC' blk.T blk.A := (hFC_mem c).mp (Finset.orderEmbOfFin_mem FC rfl _)
  have hc_Icc := Set.mem_Icc.mp (hC'_sub_Icc hc_mem)
  obtain ⟨hE'_sub_Icc, hF'_sub_Icc, hE'F'_part, hE'F'_disj⟩ :=
    stepTwo_E'F'_part_disj hS_ge hc_Icc.1 hc_Icc.2 hC'_sub_Icc hD'_sub_Icc hCD'_part hCD'_disj
  obtain ⟨hA''B''_part, hA''B''_disj⟩ :=
    stepTwo_A''B''_part_disj hS_ge hE'_sub_Icc hF'_sub_Icc hE'F'_part hE'F'_disj
  have hA''_cov := stepTwo_A''_cover hS_ge (stepTwoE' (30 * blk.T) (8 * (30 * blk.T) + 1 - c)
    (stepOneC' blk.T blk.A)) (Or.inl h1C') (Or.inr (Or.inr (Or.inr rfl)))
    (fun _ hx ↦ Or.inr (Or.inl (Or.inr hx)))
  have hB''_cov := stepTwo_B''_cover hS_ge hc_Icc.1 hc_Icc.2 h0D'
  have hE_cov := stepOne_E_cover blk
  have hF_cov := stepOne_F_cover blk
  have hC'_cov := stepOne_C'_cover blk
  have hD'_cov := stepOne_D'_cover blk
  have hE'_cov := stepTwo_E'_cover hS_ge hS_ev h1C' h2C' hIcc_C' hc_mem hc_Icc.2
  have hF'_cov := stepTwo_F'_cover hS_ge h0D' (fun _ hx ↦ Or.inl (Or.inl (blk.h20 hx)))
    hc_Icc.1 hc_Icc.2
  obtain ⟨hF_int, hC'_int, hE'_int, hA_int, hB_int⟩ :=
    stepOrderTwo_inters hT_ge hc_Icc.1 hc_Icc.2 blk.A_sub_Icc blk.B_sub_Icc
  let nxt : OrderTwoBlock :=
    { T := 26 * (30 * blk.T) + 2
      U := 13 * (30 * blk.T) + 1
      A := stepTwoE' (30 * blk.T) (8 * (30 * blk.T) + 1 - c) (stepOneC' blk.T blk.A) ∪
        Set.Icc (8 * (30 * blk.T) + 2) (13 * (30 * blk.T)) ∪ {13 * (30 * blk.T) + 3}
      B := stepTwoF' (30 * blk.T) (8 * (30 * blk.T) + 1 - c) (stepOneD' blk.T blk.A blk.B) ∪
        (Set.Icc (13 * (30 * blk.T) + 1) (26 * (30 * blk.T) + 2) \ {13 * (30 * blk.T) + 3})
      hU := by omega
      hT := by omega
      hpart := hA''B''_part
      hdisj := hA''B''_disj
      h0 := Or.inl (Or.inl (Or.inl (Or.inl blk.h0)))
      h1 := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl blk.h1))))
      h2 := Or.inl (Or.inl (Or.inl (Or.inl (Or.inl blk.h2))))
      h20 := fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl (blk.h20 hx))))
      hUT := fun _ hx1 hx2 hne ↦
        Or.inr ⟨⟨hx1, hx2⟩, Set.mem_singleton_iff.not.mpr (by omega)⟩
      hsucc := hA''_cov ⟨by omega, le_rfl⟩ }
  have hnxtT : nxt.T = 26 * (30 * blk.T) + 2 := rfl
  refine
    { Q := 10 * blk.T + 1
      F := stepOneF blk.T blk.A blk.B
      S := 30 * blk.T
      C' := stepOneC' blk.T blk.A
      W := 8 * (30 * blk.T) + 1
      E' := stepTwoE' (30 * blk.T) (8 * (30 * blk.T) + 1 - c) (stepOneC' blk.T blk.A)
      c := c
      next := nxt
      hTQ := by omega
      hQS := by omega
      hSW := by omega
      hWT := by omega
      hcoverA := fun z hz ↦ by
        rcases hz with ⟨hz1, hz2⟩
        by_cases h1 : z ≤ 10 * blk.T + 1
        · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl (Or.inl (Or.inl (Or.inl hx))))
            (hE_cov ⟨hz1, h1⟩)
        · by_cases h2 : z ≤ 30 * blk.T
          · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl (Or.inl (Or.inl hx)))
              (hC'_cov ⟨by omega, h2⟩)
          · by_cases h3 : z ≤ 8 * (30 * blk.T) + 1
            · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl (Or.inl hx))
                (hE'_cov ⟨by omega, h3⟩)
            · exact hA''_cov ⟨by omega, by omega⟩
      hcoverB := fun z hz ↦ by
        rcases hz with ⟨⟨hz1, hz2⟩, hzQ⟩
        simp only [Set.mem_singleton_iff] at hzQ
        by_cases h1 : z ≤ 10 * blk.T
        · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl (Or.inl (Or.inl hx)))
            (hF_cov ⟨hz1, h1⟩)
        · by_cases h2 : z ≤ 30 * blk.T
          · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl (Or.inl hx))
              (hD'_cov ⟨by omega, h2⟩)
          · by_cases h3 : z ≤ 8 * (30 * blk.T) + 1
            · exact Set.nsmul_subset_nsmul_left (fun _ hx ↦ Or.inl hx)
                (hF'_cov ⟨by omega, h3⟩)
            · exact hB''_cov ⟨by omega, by omega⟩
      hQ_not := stepOne_Q_notMem blk
      hQ_ins := fun a ha ↦ by
        rw [two_nsmul, Set.mem_add]
        have haI := Set.mem_Icc.mp (blk.A_sub_Icc ha)
        exact ⟨a, Set.mem_insert a _, 10 * blk.T + 1 - a, Set.mem_insert_of_mem a
          (Or.inr (Or.inr ⟨a, ha, rfl⟩)), by omega⟩
      hW_not := stepTwo_W_notMem hS_ge hC'_sub_Icc hc_Icc.1 hc_Icc.2
      hc_mem := hc_mem
      hc_rank := fun a haC' Fc hFc hcard ↦ by
        have hFeq : FC = Fc := Finset.ext fun x ↦ by rw [hFC_mem, hFc]
        have haFC : a ∈ FC := (hFC_mem a).mpr haC'
        have hcard' : (FC.filter (· < a)).card = (Nat.unpair k).1 := by simpa [hFeq] using hcard
        have hpick := FC.orderEmbOfFin_card_filter_lt haFC
        have hfin : (⟨(Nat.unpair k).1, hk_unpair⟩ : Fin FC.card) =
            ⟨(FC.filter (· < a)).card, Finset.card_filter_lt_lt_card haFC⟩ :=
          Fin.ext hcard'.symm
        change FC.orderEmbOfFin rfl ⟨(Nat.unpair k).1, hk_unpair⟩ = a
        rw [hfin, hpick]
      hC_fin := fun _ hx ↦ (Set.mem_Icc.mp (hC'_sub_Icc hx)).2
      hF_sub := fun _ hx ↦ Or.inl (Or.inl (Or.inl hx))
      hC_sub := fun _ hx ↦ Or.inl (Or.inl (Or.inl hx))
      hE'_sub := fun _ hx ↦ Or.inl (Or.inl hx)
      hF_inter := hF_int
      hC_inter := hC'_int
      hE'_inter := hE'_int
      hA_inter := hA_int
      hB_inter := hB_int }

private noncomputable def blockSeq : (k : ℕ) → { blk : OrderTwoBlock // 60 + k ≤ blk.T }
  | 0 => ⟨baseOrderTwoBlock, le_rfl⟩
  | k + 1 =>
    let prev := blockSeq k
    let out := stepOrderTwo k prev.val (by have := prev.property; omega)
    ⟨out.next, by
      have := out.hTQ; have := out.hQS; have := out.hSW; have := out.hWT; have :=
          prev.property; omega⟩

private lemma blockSeq_T_ge (k : ℕ) : 60 + k ≤ (blockSeq k).val.T := (blockSeq k).property

private noncomputable def stepAt (k : ℕ) : OrderTwoStep k (blockSeq k).val :=
  stepOrderTwo k (blockSeq k).val (by have := blockSeq_T_ge k; omega)

private lemma blockSeq_succ_eq (k : ℕ) : (blockSeq (k + 1)).val = (stepAt k).next := rfl

private lemma stepAt_T_lt (k : ℕ) : (blockSeq k).val.T < (blockSeq (k + 1)).val.T := by
  rw [blockSeq_succ_eq k]
  have := (stepAt k).hTQ; have := (stepAt k).hQS; have := (stepAt k).hSW
  have := (stepAt k).hWT; omega

private lemma blockSeq_A_mono {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq k).val.A ⊆ (blockSeq m).val.A := by
  induction hkm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro x hx
    have hmem := ih hx
    rw [blockSeq_succ_eq m]
    have hx' : x ∈ (stepAt m).next.A ∩ Set.Iic (blockSeq m).val.T := by
      rw [(stepAt m).hA_inter]
      exact hmem
    exact hx'.1

private lemma blockSeq_B_mono {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq k).val.B ⊆ (blockSeq m).val.B := by
  induction hkm with
  | refl => exact Subset.rfl
  | @step m _ ih =>
    intro x hx
    have hmem := ih hx
    rw [blockSeq_succ_eq m]
    have hx' : x ∈ (stepAt m).next.B ∩ Set.Iic (blockSeq m).val.T := by
      rw [(stepAt m).hB_inter]
      exact hmem
    exact hx'.1

private lemma blockSeq_T_mono {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq k).val.T ≤ (blockSeq m).val.T := by
  induction hkm with
  | refl => exact le_rfl
  | @step m _ ih => exact le_trans ih (le_of_lt (stepAt_T_lt m))

private lemma blockSeq_A_inter {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq m).val.A ∩ Set.Iic (blockSeq k).val.T = (blockSeq k).val.A := by
  induction hkm with
  | refl =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (blockSeq k).val.mem_Icc (Or.inl hx)⟩⟩
  | @step m hkm ih =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hxAm1, hxTk⟩
      have hxAm : x ∈ (blockSeq m).val.A := by
        have hxstep : x ∈ (stepAt m).next.A ∩ Set.Iic (blockSeq m).val.T :=
          ⟨hxAm1, hxTk.trans (blockSeq_T_mono hkm)⟩
        rwa [(stepAt m).hA_inter] at hxstep
      exact ih.subset ⟨hxAm, hxTk⟩
    · intro hxAk
      exact ⟨blockSeq_A_mono (Nat.le_succ_of_le hkm) hxAk, (blockSeq k).val.mem_Icc (Or.inl hxAk)⟩

private lemma blockSeq_B_inter {k m : ℕ} (hkm : k ≤ m) :
    (blockSeq m).val.B ∩ Set.Iic (blockSeq k).val.T = (blockSeq k).val.B := by
  induction hkm with
  | refl =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    exact ⟨fun h ↦ h.1, fun hx ↦ ⟨hx, (blockSeq k).val.mem_Icc (Or.inr hx)⟩⟩
  | @step m hkm ih =>
    ext x; simp only [Set.mem_inter_iff, Set.mem_Iic]
    constructor
    · rintro ⟨hxBm1, hxTk⟩
      have hxBm : x ∈ (blockSeq m).val.B := by
        have hxstep : x ∈ (stepAt m).next.B ∩ Set.Iic (blockSeq m).val.T :=
          ⟨hxBm1, hxTk.trans (blockSeq_T_mono hkm)⟩
        rwa [(stepAt m).hB_inter] at hxstep
      exact ih.subset ⟨hxBm, hxTk⟩
    · intro hxBk
      exact ⟨blockSeq_B_mono (Nat.le_succ_of_le hkm) hxBk, (blockSeq k).val.mem_Icc (Or.inr hxBk)⟩

private lemma iUnion_A_inter_step (k : ℕ) :
    (⋃ m : ℕ, (blockSeq m).val.A) ∩ Set.Iic (stepAt k).next.T = (stepAt k).next.A := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
  constructor
  · rintro ⟨⟨m, hm⟩, hxT⟩
    rcases le_or_gt m (k + 1) with hmk | hkm
    · exact blockSeq_A_mono hmk hm
    · exact (blockSeq_A_inter (le_of_lt hkm)).subset ⟨hm, hxT⟩
  · intro hxA
    exact ⟨⟨k + 1, hxA⟩, (stepAt k).next.mem_Icc (Or.inl hxA)⟩

private lemma iUnion_B_inter_step (k : ℕ) :
    (⋃ m : ℕ, (blockSeq m).val.B) ∩ Set.Iic (stepAt k).next.T = (stepAt k).next.B := by
  ext x; simp only [Set.mem_inter_iff, Set.mem_iUnion, Set.mem_Iic]
  constructor
  · rintro ⟨⟨m, hm⟩, hxT⟩
    rcases le_or_gt m (k + 1) with hmk | hkm
    · exact blockSeq_B_mono hmk hm
    · exact (blockSeq_B_inter (le_of_lt hkm)).subset ⟨hm, hxT⟩
  · intro hxB
    exact ⟨⟨k + 1, hxB⟩, (stepAt k).next.mem_Icc (Or.inr hxB)⟩

private lemma inter_Iic_of_inter_le {X Y : Set ℕ} {m n : ℕ} (hmn : m ≤ n)
    (h : X ∩ Set.Iic n = Y) : X ∩ Set.Iic m = Y ∩ Set.Iic m := by
  rw [← h, Set.inter_assoc, Set.inter_eq_self_of_subset_right (Set.Iic_subset_Iic.mpr hmn)]

private lemma find_step_index {n : ℕ} (hn : (blockSeq 0).val.T + 1 ≤ n) :
    ∃ k : ℕ, (blockSeq k).val.T + 1 ≤ n ∧ n ≤ (blockSeq (k + 1)).val.T := by
  have hex : ∃ m : ℕ, n ≤ (blockSeq (m + 1)).val.T :=
    ⟨n, by have := blockSeq_T_ge (n + 1); omega⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  cases hk : Nat.find hex with
  | zero => exact hn
  | succ j =>
    have hnot := Nat.find_min hex (by rw [hk]; exact Nat.lt_succ_self j)
    omega

private lemma stepAt_Q_lt {k m : ℕ} (hkm : k < m) : (stepAt k).Q < (stepAt m).Q := by
  have h1 := (stepAt k).hQS
  have h2 := (stepAt k).hSW
  have h3 := (stepAt k).hWT
  have hT_eq : (stepAt k).next.T = (blockSeq (k + 1)).val.T := rfl
  have hk1 : k + 1 ≤ m := hkm
  have h4 := blockSeq_T_mono hk1
  have h5 := (stepAt m).hTQ
  omega

/-- **Erdős–Nathanson partition theorem of order `2`**: there exists a partition `ℕ = A ⊔ B` such
that `A` is a minimal asymptotic basis of order `2` and `B` is a maximal asymptotic nonbasis of
order `2`. -/
theorem exists_partition_isMinAsymptoticBasisOfOrder_two :
    ∃ A B : Set ℕ, A ∪ B = Set.univ ∧ Disjoint A B ∧
      A.IsMinAsymptoticBasisOfOrder 2 ∧ B.IsMaxAsymptoticNonbasisOfOrder 2 := by
  classical
  let A : Set ℕ := ⋃ k : ℕ, (blockSeq k).val.A
  let B : Set ℕ := ⋃ k : ℕ, (blockSeq k).val.B
  have hAB_part : A ∪ B = Set.univ := by
    ext x; simp only [A, B, Set.mem_union, Set.mem_iUnion, Set.mem_univ, iff_true]
    have hxI : x ∈ (blockSeq x).val.A ∪ (blockSeq x).val.B := by
      rw [(blockSeq x).val.hpart]
      exact ⟨Nat.zero_le x, le_trans (Nat.le_add_left x 60) (blockSeq_T_ge x)⟩
    rcases hxI with hxA | hxB
    · exact Or.inl ⟨x, hxA⟩
    · exact Or.inr ⟨x, hxB⟩
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    obtain ⟨k, hkA⟩ := Set.mem_iUnion.mp hxA
    obtain ⟨m, hmB⟩ := Set.mem_iUnion.mp hxB
    exact Set.disjoint_left.mp (blockSeq (max k m)).val.hdisj
      (blockSeq_A_mono (le_max_left k m) hkA) (blockSeq_B_mono (le_max_right k m) hmB)
  have hA_basis : A.IsAsymptoticBasisOfOrder 2 := by
    rw [isAsymptoticBasisOfOrder_iff]
    refine ⟨(blockSeq 0).val.T + 1, fun n hn ↦ ?_⟩
    obtain ⟨k, hk1, hk2⟩ := find_step_index hn
    exact Set.nsmul_subset_nsmul_left (s := (stepAt k).next.A) (t := A)
      (fun _ hx ↦ Set.mem_iUnion.mpr ⟨k + 1, hx⟩) ((stepAt k).hcoverA ⟨hk1, hk2⟩)
  have hQ_not_B : ∀ k, (stepAt k).Q ∉ 2 • B := by
    intro k hmem
    have hle : (stepAt k).Q ≤ (stepAt k).next.T := by
      have := (stepAt k).hQS; have := (stepAt k).hSW; have := (stepAt k).hWT; omega
    have hmem' := (Set.mem_nsmul_iff_inter_Iic le_rfl B).mp hmem
    have hsub : B ∩ Set.Iic (stepAt k).Q = (stepAt k).F := by
      rw [inter_Iic_of_inter_le hle (iUnion_B_inter_step k), (stepAt k).hF_inter]
    rw [hsub] at hmem'
    exact (stepAt k).hQ_not hmem'
  have hB_nonbasis : B.IsAsymptoticNonbasisOfOrder 2 := by
    rw [isAsymptoticNonbasisOfOrder_iff]
    intro N
    refine ⟨(stepAt N).Q, ?_, hQ_not_B N⟩
    have := blockSeq_T_ge N; have := (stepAt N).hTQ; omega
  have hB_max : B.IsMaxAsymptoticNonbasisOfOrder 2 := by
    refine ⟨hB_nonbasis, fun b hb ↦ ?_⟩
    have hbA : b ∈ A := by
      have hmem : b ∈ A ∪ B := by rw [hAB_part]; exact Set.mem_univ b
      exact hmem.resolve_right hb
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp hbA
    rw [isAsymptoticBasisOfOrder_iff]
    refine ⟨max ((blockSeq 0).val.T + 1) (stepAt k₀).Q, fun n hn ↦ ?_⟩
    by_cases hQ : ∃ k, n = (stepAt k).Q
    · obtain ⟨k, rfl⟩ := hQ
      have hk_ge : k₀ ≤ k := by
        by_contra hlt
        exact absurd (stepAt_Q_lt (Nat.lt_of_not_le hlt))
          (not_lt_of_ge (le_trans (le_max_right _ _) hn))
      have hsub : insert b (stepAt k).F ⊆ insert b B :=
        Set.insert_subset_insert fun _ hx ↦ Set.mem_iUnion.mpr ⟨k + 1, (stepAt k).hF_sub hx⟩
      exact Set.nsmul_subset_nsmul_left hsub ((stepAt k).hQ_ins b (blockSeq_A_mono hk_ge hk₀))
    · push Not at hQ
      obtain ⟨k, hk1, hk2⟩ := find_step_index (le_trans (le_max_left _ _) hn)
      exact Set.nsmul_subset_nsmul_left (s := (stepAt k).next.B) (t := insert b B)
        (fun _ hx ↦ Set.mem_insert_of_mem b (Set.mem_iUnion.mpr ⟨k + 1, hx⟩))
        ((stepAt k).hcoverB ⟨⟨hk1, hk2⟩, hQ k⟩)
  have hA_min : A.IsMinAsymptoticBasisOfOrder 2 := by
    refine ⟨hA_basis, fun a ha ↦ ?_⟩
    obtain ⟨k₀, hk₀⟩ := Set.mem_iUnion.mp ha
    have hA_inter_S : ∀ k, A ∩ Set.Iic (stepAt k).S = (stepAt k).C' := fun k ↦ by
      have hST : (stepAt k).S ≤ (stepAt k).next.T := by
        have := (stepAt k).hSW; have := (stepAt k).hWT; omega
      rw [inter_Iic_of_inter_le hST (iUnion_A_inter_step k), (stepAt k).hC_inter]
    have hA_inter_W : ∀ k, A ∩ Set.Iic (stepAt k).W = (stepAt k).E' := fun k ↦ by
      rw [inter_Iic_of_inter_le (stepAt k).hWT.le (iUnion_A_inter_step k), (stepAt k).hE'_inter]
    have ha_C0 : a ∈ (stepAt k₀).C' := by
      have ha_le : a ≤ (stepAt k₀).S := by
        have := (blockSeq k₀).val.mem_Icc (Or.inl hk₀)
        have := (stepAt k₀).hTQ; have := (stepAt k₀).hQS; omega
      exact (hA_inter_S k₀).subset ⟨ha, ha_le⟩
    let F₀ : Finset ℕ := (Finset.Icc 0 (stepAt k₀).S).filter (· ∈ (stepAt k₀).C')
    let i := (F₀.filter (· < a)).card
    rw [isAsymptoticNonbasisOfOrder_iff]
    intro N
    let k := Nat.pair i (max N k₀)
    have hk_ge_N : N ≤ k := le_trans (le_max_left N k₀) (Nat.right_le_pair i (max N k₀))
    have hk_ge_k₀ : k₀ ≤ k := le_trans (le_max_right N k₀) (Nat.right_le_pair i (max N k₀))
    have hW_ge : N ≤ (stepAt k).W := by
      have := blockSeq_T_ge k; have := (stepAt k).hTQ
      have := (stepAt k).hQS; have := (stepAt k).hSW; omega
    refine ⟨(stepAt k).W, hW_ge, fun hmem ↦ ?_⟩
    rw [Set.mem_nsmul_iff_inter_Iic le_rfl (A \ {a})] at hmem
    have hdiff_inter : (A \ {a}) ∩ Set.Iic (stepAt k).W = (stepAt k).E' \ {a} := by
      rw [← Set.inter_sdiff_right_comm, hA_inter_W k]
    rw [hdiff_inter] at hmem
    let Fk : Finset ℕ := (Finset.Icc 0 (stepAt k).S).filter (· ∈ (stepAt k).C')
    have hFk_mem : ∀ x, x ∈ Fk ↔ x ∈ (stepAt k).C' := fun x ↦ by
      simp only [Fk, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(stepAt k).hC_fin x hx, hx⟩⟩
    have hF₀_mem : ∀ x, x ∈ F₀ ↔ x ∈ (stepAt k₀).C' := fun x ↦ by
      simp only [F₀, Finset.mem_filter, Finset.mem_Icc, Nat.zero_le, true_and]
      exact ⟨fun h ↦ h.2, fun hx ↦ ⟨(stepAt k₀).hC_fin x hx, hx⟩⟩
    have hS_le : (stepAt k₀).S ≤ (stepAt k).S := by
      rcases eq_or_lt_of_le hk_ge_k₀ with heq | hlt
      · exact le_of_eq (congrArg (fun m ↦ (stepAt m).S) heq)
      · have hk₀1 : k₀ + 1 ≤ k := hlt
        have := (stepAt k₀).hSW; have := (stepAt k₀).hWT; have := blockSeq_T_mono hk₀1
        have := (stepAt k).hTQ; have := (stepAt k).hQS
        have heq : (stepAt k₀).next.T = (blockSeq (k₀ + 1)).val.T := rfl
        omega
    have ha_Ck : a ∈ (stepAt k).C' :=
      (hA_inter_S k).subset ⟨ha, le_trans ((stepAt k₀).hC_fin a ha_C0) hS_le⟩
    have hfilt_eq : Fk.filter (· < a) = F₀.filter (· < a) := by
      ext x
      simp only [Finset.mem_filter, hFk_mem, hF₀_mem]
      constructor
      · rintro ⟨hxCk, hxa⟩
        rw [← hA_inter_S k] at hxCk; rw [← hA_inter_S k₀]
        exact ⟨⟨hxCk.1, (le_of_lt hxa).trans ((stepAt k₀).hC_fin a ha_C0)⟩, hxa⟩
      · rintro ⟨hxC0, hxa⟩
        rw [← hA_inter_S k₀] at hxC0; rw [← hA_inter_S k]
        exact ⟨⟨hxC0.1, hxC0.2.trans hS_le⟩, hxa⟩
    have hi_eq : (Fk.filter (· < a)).card = (Nat.unpair k).1 := by
      rw [hfilt_eq]; simp only [k, Nat.unpair_pair, i]
    have hc_eq_a : (stepAt k).c = a := (stepAt k).hc_rank a ha_Ck Fk hFk_mem hi_eq
    rw [← hc_eq_a] at hmem
    exact (stepAt k).hW_not hmem
  exact ⟨A, B, hAB_part, hAB_disj, hA_min, hB_max⟩

/-- Complement formulation of the Erdős–Nathanson partition theorem of order `2`: there exists
`A : Set ℕ` such that `A` is a minimal asymptotic basis of order `2` and `Aᶜ` is a maximal
asymptotic nonbasis of order `2`. -/
theorem exists_compl_isMinAsymptoticBasisOfOrder_two :
    ∃ A : Set ℕ, A.IsMinAsymptoticBasisOfOrder 2 ∧ Aᶜ.IsMaxAsymptoticNonbasisOfOrder 2 := by
  obtain ⟨A, B, hpart, hdisj, hAmin, hBmax⟩ := exists_partition_isMinAsymptoticBasisOfOrder_two
  have hBeq : B = Aᶜ := by
    ext x
    constructor
    · intro hxB hxA
      exact Set.disjoint_left.mp hdisj hxA hxB
    · intro hxnotA
      have hmem : x ∈ A ∪ B := by rw [hpart]; exact Set.mem_univ x
      exact hmem.resolve_left hxnotA
  exact ⟨A, hAmin, hBeq ▸ hBmax⟩

end Set
