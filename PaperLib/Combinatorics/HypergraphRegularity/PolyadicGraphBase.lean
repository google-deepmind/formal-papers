module

public import PaperLib.Combinatorics.HypergraphRegularity.PolyadicEnergy

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.FinRange
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Equitable Atom Refinement and Seeded Graph Regularity Base Case

Equitable atom-refining vertex partitions (`TauCeti.exists_equipartition_refining_atoms`,
`TauCeti.exists_equipartition_refining_atoms_good`, `TauCeti.exists_equipartition_of_card`)
and the seeded `k = 2` colored polyadic regularity base case (`TauCeti.regularity_two_seeded`).
-/

open Finset

namespace TauCeti

/-! ### Equitable Atom-Refining Vertex Partitions -/

section EquipartitionRefinement

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Refines a seed equipartition `P_seed` into `#P_seed.parts * M` equitable parts while keeping
at most `#P_seed.parts * (D - 1)` parts non-monochromatic for a vertex coloring `c : V → Fin D`. -/
public theorem exists_equipartition_refining_atoms {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (P_seed : Finpartition (univ : Finset V)) (hP_eq : P_seed.IsEquipartition)
    (ht : 1 ≤ #P_seed.parts) (hn : #P_seed.parts * M ≤ Fintype.card V) (c : V → Fin D) :
    ∃ P₁ : Finpartition (univ : Finset V),
      P₁.IsEquipartition ∧
      P₁ ≤ P_seed ∧
      #P₁.parts = #P_seed.parts * M ∧
      #(P₁.parts.filter fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) ≤
        #P_seed.parts * (D - 1) := by
  classical
  set t := #P_seed.parts
  set n := Fintype.card V
  set q₀ := n / (t * M)
  have hq₀ : 1 ≤ q₀ := Nat.div_pos hn (Nat.mul_pos ht hM)
  have hdiv_eq : n / t / M = q₀ := Nat.div_div_eq_div_mul n t M
  have hnt_eq : n / t = M * q₀ + (n / t) % M := by
    rw [← hdiv_eq]; exact (Nat.div_add_mod (n / t) M).symm
  have hmod_lt : (n / t) % M < M := Nat.mod_lt _ hM
  -- Per seed part `B`: order vertices by color `c`, then slice into `M` equitable pieces.
  let m₁ (B : Finset V) : ℕ := #B - M * q₀
  have hB_bounds : ∀ B ∈ P_seed.parts, M * q₀ ≤ #B ∧ m₁ B ≤ M ∧
      m₁ B * (q₀ + 1) + (M - m₁ B) * q₀ = #B := fun B hB ↦ by
    have hsz := hP_eq.card_parts_eq_average hB
    rw [card_univ] at hsz
    change #B = n / t ∨ #B = n / t + 1 at hsz
    have hlo : M * q₀ ≤ #B := by rcases hsz with h | h <;> omega
    have hhi : m₁ B ≤ M := by rcases hsz with h | h <;> simp only [m₁] <;> omega
    refine ⟨hlo, hhi, ?_⟩
    have h1 : m₁ B * (q₀ + 1) + (M - m₁ B) * q₀ = m₁ B + M * q₀ := by
      have : m₁ B * q₀ + (M - m₁ B) * q₀ = M * q₀ := by
        rw [← Nat.add_mul, Nat.add_sub_of_le hhi]
      linarith
    have h2 : m₁ B + M * q₀ = #B := Nat.sub_add_cancel hlo
    linarith
  let ordL (B : Finset V) : List V :=
    (List.finRange D).flatMap fun d ↦ (B.filter fun v ↦ c v = d).toList
  have hL_nodup : ∀ B, (ordL B).Nodup := fun B ↦ by
    refine List.nodup_flatMap.mpr ⟨fun d _ ↦ nodup_toList _, ?_⟩
    refine List.Pairwise.imp (fun hne v hv₁ hv₂ ↦ ?_) (List.nodup_finRange D)
    rw [mem_toList, mem_filter] at hv₁ hv₂
    exact hne (hv₁.2.symm.trans hv₂.2)
  have hL_mem : ∀ B v, v ∈ ordL B ↔ v ∈ B := fun B v ↦ by
    simp only [ordL, List.mem_flatMap, List.mem_finRange, true_and, mem_toList, mem_filter]
    exact ⟨fun ⟨_, hv, _⟩ ↦ hv, fun hv ↦ ⟨c v, hv, rfl⟩⟩
  have hL_len : ∀ B, (ordL B).length = #B := fun B ↦ by
    have htf : (ordL B).toFinset = B := by
      ext v; rw [List.mem_toFinset, hL_mem]
    rw [← List.toFinset_card_of_nodup (hL_nodup B), htf]
  have hL_mono : ∀ B {i j : ℕ} (hi : i < (ordL B).length) (hj : j < (ordL B).length),
      i ≤ j → (c ((ordL B)[i])).val ≤ (c ((ordL B)[j])).val := fun B {i j} hi hj hij ↦ by
    have hpwise : (ordL B).Pairwise fun u v ↦ (c u).val ≤ (c v).val := by
      refine List.pairwise_flatMap.mpr ⟨fun d _ ↦ ?_, ?_⟩
      · refine List.Pairwise.imp_of_mem (R := fun _ _ ↦ True) (fun {u v} hu hv _ ↦ ?_)
          (List.pairwise_iff_getElem.mpr fun _ _ _ _ _ ↦ trivial)
        rw [mem_toList, mem_filter] at hu hv
        rw [hu.2, hv.2]
      · refine List.Pairwise.imp (fun hlt u hu v hv ↦ ?_) (List.pairwise_lt_finRange D)
        rw [mem_toList, mem_filter] at hu hv
        rw [hu.2, hv.2]; exact le_of_lt hlt
    rcases eq_or_lt_of_le hij with rfl | hlt
    · exact le_rfl
    · exact List.pairwise_iff_getElem.mp hpwise i j hi hj hlt
  let off (B : Finset V) (i : ℕ) : ℕ := ∑ k ∈ range i, if k < m₁ B then q₀ + 1 else q₀
  have hoff_step : ∀ B i, off B (i + 1) = off B i + (if i < m₁ B then q₀ + 1 else q₀) :=
    fun B i ↦ sum_range_succ _ i
  have hoff_mono : ∀ B {i j}, i ≤ j → off B i ≤ off B j := fun B {i j} hij ↦
    sum_le_sum_of_subset (range_mono hij)
  have hoff_M : ∀ B ∈ P_seed.parts, off B M = #B := fun B hB ↦ by
    have hmle := (hB_bounds B hB).2.1
    have hsplit : range M = range (m₁ B) ∪ Ico (m₁ B) M := by
      ext k; simp only [mem_range, mem_union, mem_Ico]; omega
    have hdisj : Disjoint (range (m₁ B)) (Ico (m₁ B) M) :=
      Finset.disjoint_left.mpr fun k h1 h2 ↦ by
        have := mem_range.mp h1; have := (mem_Ico.mp h2).1; omega
    have hEq : off B M = m₁ B * (q₀ + 1) + (M - m₁ B) * q₀ := by
      simp only [off, hsplit, sum_union hdisj]
      have hs1 : (∑ k ∈ range (m₁ B), if k < m₁ B then q₀ + 1 else q₀) = m₁ B * (q₀ + 1) := by
        rw [sum_congr rfl fun k hk ↦ show (if k < m₁ B then q₀ + 1 else q₀) = q₀ + 1 by
            simp only [mem_range.mp hk, ite_true],
          sum_const, card_range, smul_eq_mul]
      have hs2 : (∑ k ∈ Ico (m₁ B) M, if k < m₁ B then q₀ + 1 else q₀) = (M - m₁ B) * q₀ := by
        rw [sum_congr rfl fun k hk ↦ show (if k < m₁ B then q₀ + 1 else q₀) = q₀ by
            simp only [show ¬k < m₁ B by have := (mem_Ico.mp hk).1; omega, ite_false],
          sum_const, Nat.card_Ico, smul_eq_mul]
      rw [hs1, hs2]
    rw [hEq, (hB_bounds B hB).2.2]
  let slice' (B : Finset V) (i : Fin M) : Finset V :=
    ((Ico (off B i.val) (off B (i.val + 1))).filter (· < (ordL B).length)).attach.image
      fun k ↦ (ordL B)[k.val]'(mem_filter.mp k.property).2
  have hslice_filter : ∀ B ∈ P_seed.parts, ∀ i : Fin M,
      (Ico (off B i.val) (off B (i.val + 1))).filter (· < (ordL B).length) =
        Ico (off B i.val) (off B (i.val + 1)) := fun B hB i ↦ by
    refine filter_true_of_mem fun k hk ↦ ?_
    rw [hL_len B, ← hoff_M B hB]
    exact lt_of_lt_of_le (mem_Ico.mp hk).2 (hoff_mono B (Nat.succ_le_of_lt i.isLt))
  have hslice_card : ∀ B ∈ P_seed.parts, ∀ i : Fin M,
      #(slice' B i) = if i.val < m₁ B then q₀ + 1 else q₀ := fun B hB i ↦ by
    unfold slice'
    rw [card_image_of_injective _ (fun a b hEq ↦ Subtype.ext <|
        ((List.Nodup.getElem_inj_iff (hL_nodup B)).mp hEq)),
      card_attach, hslice_filter B hB i, Nat.card_Ico, hoff_step, Nat.add_sub_cancel_left]
  have hslice_sub : ∀ B (i : Fin M), slice' B i ⊆ B := fun B i v hv ↦ by
    rcases mem_image.mp hv with ⟨k, _, rfl⟩
    exact (hL_mem B _).mp (List.getElem_mem _)
  have hslice_disj : ∀ B (i j : Fin M), i ≠ j → Disjoint (slice' B i) (slice' B j) :=
    fun B i j hne ↦ Finset.disjoint_left.mpr fun v hv₁ hv₂ ↦ by
      rcases mem_image.mp hv₁ with ⟨k₁, _, rfl⟩
      rcases mem_image.mp hv₂ with ⟨k₂, _, hEq⟩
      have hkEq : k₁.val = k₂.val := (List.Nodup.getElem_inj_iff (hL_nodup B)).mp hEq.symm
      have h1 := mem_Ico.mp (mem_filter.mp k₁.property).1
      have h2 := mem_Ico.mp (mem_filter.mp k₂.property).1
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
      · have hle := hoff_mono B (show i.val + 1 ≤ j.val by omega)
        have := h1.2; have := h2.1; omega
      · have hle := hoff_mono B (show j.val + 1 ≤ i.val by omega)
        have := h2.2; have := h1.1; omega
  have hslice_cov : ∀ B ∈ P_seed.parts, (univ : Finset (Fin M)).biUnion (slice' B) = B :=
    fun B hB ↦ by
      refine Subset.antisymm (biUnion_subset.mpr fun i _ ↦ hslice_sub B i) fun v hv ↦ ?_
      obtain ⟨k, hk, hvk⟩ := List.getElem_of_mem ((hL_mem B v).mpr hv)
      have hkM : k < off B M := by rwa [hoff_M B hB, ← hL_len B]
      have hex : ∃ i : Fin M, off B i.val ≤ k ∧ k < off B (i.val + 1) := by
        -- Largest `i` with `off B i ≤ k`.
        have hne : ((range M).filter fun i ↦ off B i ≤ k).Nonempty :=
          ⟨0, mem_filter.mpr ⟨mem_range.mpr hM, by simp [off]⟩⟩
        let i₀ := ((range M).filter fun i ↦ off B i ≤ k).max' hne
        have hi₀_mem := mem_filter.mp (max'_mem _ hne)
        have hi₀_lt : i₀ < M := mem_range.mp hi₀_mem.1
        refine ⟨⟨i₀, hi₀_lt⟩, hi₀_mem.2, ?_⟩
        by_contra hge; push Not at hge
        by_cases hsucc : i₀ + 1 < M
        · have hle := le_max' ((range M).filter fun i ↦ off B i ≤ k) (i₀ + 1)
            (mem_filter.mpr ⟨mem_range.mpr hsucc, hge⟩)
          omega
        · have hEq : i₀ + 1 = M := by omega
          rw [hEq] at hge; omega
      obtain ⟨i, hlo, hhi⟩ := hex
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_image.mpr ⟨⟨k, mem_filter.mpr
        ⟨mem_Ico.mpr ⟨hlo, hhi⟩, hk⟩⟩, mem_attach _ _, hvk⟩⟩
  have hslice_ne : ∀ B ∈ P_seed.parts, ∀ i : Fin M, (slice' B i).Nonempty := fun B hB i ↦ by
    rw [← card_pos, hslice_card B hB i]; split_ifs <;> omega
  -- Assemble the `Finpartition`.
  let parts : Finset (Finset V) :=
    P_seed.parts.biUnion fun B ↦ (univ : Finset (Fin M)).image (slice' B)
  have hparts_disj : (parts : Set (Finset V)).PairwiseDisjoint id := by
    intro A₁ hA₁ A₂ hA₂ hne
    rcases mem_biUnion.mp hA₁ with ⟨B₁, hB₁, hA₁'⟩
    rcases mem_biUnion.mp hA₂ with ⟨B₂, hB₂, hA₂'⟩
    rcases mem_image.mp hA₁' with ⟨i₁, _, rfl⟩
    rcases mem_image.mp hA₂' with ⟨i₂, _, rfl⟩
    by_cases hB : B₁ = B₂
    · subst hB
      exact hslice_disj B₁ i₁ i₂ fun h ↦ hne (congrArg (slice' B₁) h)
    · exact (P_seed.supIndep.pairwiseDisjoint hB₁ hB₂ hB).mono
        (hslice_sub B₁ i₁) (hslice_sub B₂ i₂)
  let P₁ : Finpartition (univ : Finset V) :=
    { parts := parts
      supIndep := Finset.supIndep_iff_pairwiseDisjoint.mpr hparts_disj
      sup_parts := by
        ext v
        simp only [Finset.mem_sup, id_eq, mem_univ, iff_true]
        obtain ⟨B, ⟨hB, hvB⟩, _⟩ := exists_unique_part_mem P_seed v
        rw [← hslice_cov B hB] at hvB
        rcases mem_biUnion.mp hvB with ⟨i, _, hvi⟩
        exact ⟨slice' B i, mem_biUnion.mpr ⟨B, hB, mem_image_of_mem _ (mem_univ i)⟩, hvi⟩
      bot_notMem := fun hbot ↦ by
        rcases mem_biUnion.mp hbot with ⟨B, hB, hA⟩
        rcases mem_image.mp hA with ⟨i, _, hEq⟩
        exact (hslice_ne B hB i).ne_empty hEq }
  have hcard_P₁ : #P₁.parts = t * M := by
    change #parts = t * M
    rw [card_biUnion]
    · have hinner : ∀ B ∈ P_seed.parts, #((univ : Finset (Fin M)).image (slice' B)) = M :=
        fun B hB ↦ by
          rw [card_image_of_injective _ (fun i₁ i₂ hEq ↦ by
            by_contra hne
            have hdisj := hslice_disj B i₁ i₂ hne
            rw [hEq, disjoint_self] at hdisj
            exact (hslice_ne B hB i₂).ne_empty hdisj), card_univ, Fintype.card_fin]
      rw [sum_congr rfl hinner, sum_const, smul_eq_mul]
    · intro B₁ hB₁ B₂ hB₂ hne
      refine Finset.disjoint_left.mpr fun A h₁ h₂ ↦ ?_
      rcases mem_image.mp h₁ with ⟨i₁, _, rfl⟩
      rcases mem_image.mp h₂ with ⟨i₂, _, hEq⟩
      obtain ⟨v, hv⟩ := hslice_ne B₁ hB₁ i₁
      exact Finset.disjoint_left.mp (P_seed.supIndep.pairwiseDisjoint hB₁ hB₂ hne)
        (hslice_sub B₁ i₁ hv) (hslice_sub B₂ i₂ (hEq ▸ hv))
  have hEq_P₁ : P₁.IsEquipartition := by
    rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
    intro A hA
    rcases mem_biUnion.mp hA with ⟨B, hB, hA'⟩
    rcases mem_image.mp hA' with ⟨i, _, rfl⟩
    rw [card_univ, hcard_P₁, hslice_card B hB i]
    split_ifs <;> [exact Or.inr rfl; exact Or.inl rfl]
  have hle_P₁ : P₁ ≤ P_seed := fun A hA ↦ by
    rcases mem_biUnion.mp hA with ⟨B, hB, hA'⟩
    rcases mem_image.mp hA' with ⟨i, _, rfl⟩
    exact ⟨B, hB, hslice_sub B i⟩
  -- Bound mixed parts per seed block `B` by telescoping color values (`≤ D - 1`).
  have hmix_B : ∀ B ∈ P_seed.parts,
      #(((univ : Finset (Fin M)).image (slice' B)).filter
        fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) ≤ D - 1 := fun B hB ↦ by
    have hcard_le : #(((univ : Finset (Fin M)).image (slice' B)).filter
        fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) ≤
        #((univ : Finset (Fin M)).filter fun i ↦ ¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d) := by
      have hsub : ((univ : Finset (Fin M)).image (slice' B)).filter
          (fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) ⊆
          ((univ : Finset (Fin M)).filter
            fun i ↦ ¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d).image (slice' B) := by
        intro A hA
        rcases mem_filter.mp hA with ⟨hAimg, hnot⟩
        rcases mem_image.mp hAimg with ⟨i, _, rfl⟩
        exact mem_image.mpr ⟨i, mem_filter.mpr ⟨mem_univ i, hnot⟩, rfl⟩
      exact (card_le_card hsub).trans card_image_le
    have hoff_lt : ∀ i : Fin M, off B i.val < off B (i.val + 1) ∧
        off B (i.val + 1) ≤ (ordL B).length := fun i ↦ by
      refine ⟨by rw [hoff_step]; split_ifs <;> omega, ?_⟩
      rw [hL_len B, ← hoff_M B hB]; exact hoff_mono B (Nat.succ_le_of_lt i.isLt)
    let fLo (i : ℕ) : ℕ :=
      if hi : i < M then (c ((ordL B)[off B i]'(lt_of_lt_of_le (hoff_lt ⟨i, hi⟩).1
        (hoff_lt ⟨i, hi⟩).2))).val else D - 1
    let fHi (i : ℕ) : ℕ :=
      if hi : i < M then (c ((ordL B)[off B (i + 1) - 1]'(by
        have h := hoff_lt ⟨i, hi⟩; simp only at h; omega))).val else D - 1
    have hstep_le : ∀ i : Fin M, fLo i.val ≤ fHi i.val := fun i ↦ by
      simp only [fLo, fHi, i.isLt, dite_true]
      exact hL_mono B _ _ (by have := (hoff_lt i).1; omega)
    have hnext_le : ∀ i : ℕ, i + 1 < M → fHi i ≤ fLo (i + 1) := fun i hi ↦ by
      have hi' : i < M := by omega
      simp only [fLo, fHi, hi, hi', dite_true]
      exact hL_mono B _ _ (by have h := (hoff_lt ⟨i, hi'⟩).1; simp only at h; omega)
    have hmix_strict : ∀ i : Fin M, (¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d) →
        1 ≤ fHi i.val - fLo i.val := fun i hmix ↦ by
      have hne : fLo i.val ≠ fHi i.val := fun hEq ↦ hmix ⟨c ((ordL B)[off B i.val]'(lt_of_lt_of_le
          (hoff_lt i).1 (hoff_lt i).2)), fun v hv ↦ by
        rcases mem_image.mp hv with ⟨k, _, rfl⟩
        have hkI := mem_Ico.mp (mem_filter.mp k.property).1
        have hklen : k.val < (ordL B).length := (mem_filter.mp k.property).2
        have h1 : fLo i.val ≤ (c ((ordL B)[k.val]'hklen)).val := by
          simp only [fLo, i.isLt, dite_true]; exact hL_mono B _ _ hkI.1
        have h2 : (c ((ordL B)[k.val]'hklen)).val ≤ fHi i.val := by
          simp only [fHi, i.isLt, dite_true]; exact hL_mono B _ _ (by omega)
        apply Fin.ext
        have hlo_eq : fLo i.val = (c ((ordL B)[off B i.val]'(lt_of_lt_of_le
            (hoff_lt i).1 (hoff_lt i).2))).val := by simp only [fLo, i.isLt, dite_true]
        omega⟩
      have := hstep_le i; omega
    have htelescope : ∀ m ≤ M, m ≥ 1 → (∑ i ∈ range m, (fHi i - fLo i)) ≤ fHi (m - 1) := by
      intro m hmM hm1
      induction m with
      | zero => omega
      | succ p ih =>
        rw [sum_range_succ]
        by_cases hp : p = 0
        · subst hp; simp
        · have hp1 : 1 ≤ p := by omega
          have hih := ih (by omega) hp1
          have hbridge := hnext_le (p - 1) (by omega)
          have hsub_eq : p - 1 + 1 = p := by omega
          rw [hsub_eq] at hbridge
          have hle_p : fLo p ≤ fHi p := hstep_le ⟨p, by omega⟩
          have : p + 1 - 1 = p := by omega
          rw [this]; omega
    have hsum_bd : #((univ : Finset (Fin M)).filter
        fun i ↦ ¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d) ≤
        ∑ i ∈ range M, (fHi i - fLo i) := by
      rw [card_eq_sum_ones]
      calc (∑ i ∈ univ.filter (fun i : Fin M ↦ ¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d), 1)
          ≤ ∑ i ∈ univ.filter (fun i : Fin M ↦ ¬∃ d : Fin D, ∀ v ∈ slice' B i, c v = d),
              (fHi i.val - fLo i.val) :=
            sum_le_sum fun i hi ↦ hmix_strict i (mem_filter.mp hi).2
        _ ≤ ∑ i : Fin M, (fHi i.val - fLo i.val) := sum_le_sum_of_subset (filter_subset _ _)
        _ = ∑ i ∈ range M, (fHi i - fLo i) := Fin.sum_univ_eq_sum_range (fun i ↦ fHi i - fLo i) M
    have hHi_le : fHi (M - 1) ≤ D - 1 := by
      simp only [fHi, show M - 1 < M by omega, dite_true]
      have hbd : off B (M - 1 + 1) - 1 < (ordL B).length := by
        have h := hoff_lt ⟨M - 1, by omega⟩; simp only at h; omega
      have hlt := (c ((ordL B)[off B (M - 1 + 1) - 1]'hbd)).isLt
      omega
    exact hcard_le.trans (hsum_bd.trans ((htelescope M le_rfl hM).trans hHi_le))
  refine ⟨P₁, hEq_P₁, hle_P₁, hcard_P₁, ?_⟩
  change #(parts.filter fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) ≤ t * (D - 1)
  rw [filter_biUnion]
  calc #(P_seed.parts.biUnion fun B ↦
          ((univ : Finset (Fin M)).image (slice' B)).filter
            fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d)
      ≤ ∑ B ∈ P_seed.parts, #(((univ : Finset (Fin M)).image (slice' B)).filter
          fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d) := card_biUnion_le
    _ ≤ ∑ _B ∈ P_seed.parts, (D - 1) := sum_le_sum hmix_B
    _ = t * (D - 1) := by rw [sum_const, smul_eq_mul]

/-- Corollary of `exists_equipartition_refining_atoms` producing the union `V_good` of monochromatic
parts, with `#(univ \ V_good) ≤ (2 * D / M) * |V|`. -/
public theorem exists_equipartition_refining_atoms_good {D M : ℕ} (hD : 1 ≤ D) (hM : 1 ≤ M)
    (P_seed : Finpartition (univ : Finset V)) (hP_eq : P_seed.IsEquipartition)
    (ht : 1 ≤ #P_seed.parts) (hn : #P_seed.parts * M ≤ Fintype.card V) (c : V → Fin D) :
    ∃ (P₁ : Finpartition (univ : Finset V)) (V_good : Finset V),
      P₁.IsEquipartition ∧
      P₁ ≤ P_seed ∧
      #P₁.parts = #P_seed.parts * M ∧
      (#((univ : Finset V) \ V_good) : ℝ) ≤ (2 * (D : ℝ) / (M : ℝ)) * (Fintype.card V : ℝ) ∧
      (∀ A ∈ P₁.parts, (A ∩ V_good).Nonempty → A ⊆ V_good ∧ ∃ d : Fin D, ∀ v ∈ A, c v = d) := by
  classical
  obtain ⟨P₁, hEq, hle, hcard, hmix⟩ :=
    exists_equipartition_refining_atoms hD hM P_seed hP_eq ht hn c
  let monoParts := P₁.parts.filter fun A ↦ ∃ d : Fin D, ∀ v ∈ A, c v = d
  let mixParts := P₁.parts.filter fun A ↦ ¬∃ d : Fin D, ∀ v ∈ A, c v = d
  let V_good := monoParts.biUnion id
  refine ⟨P₁, V_good, hEq, hle, hcard, ?_, ?_⟩
  · have hsdiff : (univ : Finset V) \ V_good ⊆ mixParts.biUnion id := fun v hv ↦ by
      obtain ⟨A, ⟨hA, hvA⟩, _⟩ := exists_unique_part_mem P₁ v
      refine mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, fun hmono ↦ (mem_sdiff.mp hv).2 ?_⟩, hvA⟩
      exact mem_biUnion.mpr ⟨A, mem_filter.mpr ⟨hA, hmono⟩, hvA⟩
    have hcard_part : ∀ A ∈ mixParts, #A ≤ Fintype.card V / (#P_seed.parts * M) + 1 :=
      fun A hA ↦ by
        have h := hEq.card_part_le_average_add_one (mem_filter.mp hA).1
        rwa [card_univ, hcard] at h
    have hnat : #((univ : Finset V) \ V_good) ≤
        #P_seed.parts * (D - 1) * (Fintype.card V / (#P_seed.parts * M) + 1) := by
      calc #((univ : Finset V) \ V_good)
          ≤ #(mixParts.biUnion id) := card_le_card hsdiff
        _ ≤ ∑ A ∈ mixParts, #A := card_biUnion_le
        _ ≤ ∑ _A ∈ mixParts, (Fintype.card V / (#P_seed.parts * M) + 1) := sum_le_sum hcard_part
        _ = #mixParts * (Fintype.card V / (#P_seed.parts * M) + 1) := by rw [sum_const, smul_eq_mul]
        _ ≤ #P_seed.parts * (D - 1) * (Fintype.card V / (#P_seed.parts * M) + 1) :=
            Nat.mul_le_mul_right _ hmix
    have htMpos : (0 : ℝ) < (#P_seed.parts : ℝ) * (M : ℝ) := by
      have : (0 : ℝ) < (#P_seed.parts : ℝ) := Nat.cast_pos.mpr ht
      have : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
      positivity
    have hdiv_le : ((Fintype.card V / (#P_seed.parts * M) + 1 : ℕ) : ℝ) ≤
        2 * (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) := by
      have hmul_c : ((#P_seed.parts * M : ℕ) : ℝ) = (#P_seed.parts : ℝ) * (M : ℝ) :=
        Nat.cast_mul _ _
      have h1 : ((Fintype.card V / (#P_seed.parts * M) : ℕ) : ℝ) ≤
          (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) := by
        rw [le_div_iff₀ htMpos, ← hmul_c]
        exact_mod_cast Nat.div_mul_le_self (Fintype.card V) (#P_seed.parts * M)
      have h2 : (1 : ℝ) ≤ (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) := by
        rw [one_le_div htMpos, ← hmul_c]; exact_mod_cast hn
      have h2x : 2 * (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) =
          (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) +
          (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ)) := by ring
      rw [Nat.cast_add, Nat.cast_one, h2x]; linarith
    have hDle : ((D - 1 : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast Nat.sub_le D 1
    have htpos : (0 : ℝ) < (#P_seed.parts : ℝ) := Nat.cast_pos.mpr ht
    have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
    calc (#((univ : Finset V) \ V_good) : ℝ)
        ≤ (#P_seed.parts : ℝ) * ((D - 1 : ℕ) : ℝ) *
            ((Fintype.card V / (#P_seed.parts * M) + 1 : ℕ) : ℝ) := by exact_mod_cast hnat
      _ ≤ (#P_seed.parts : ℝ) * (D : ℝ) *
            (2 * (Fintype.card V : ℝ) / ((#P_seed.parts : ℝ) * (M : ℝ))) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hDle htpos.le) hdiv_le
            (Nat.cast_nonneg _) (by positivity)
      _ = (2 * (D : ℝ) / (M : ℝ)) * (Fintype.card V : ℝ) := by
          field_simp [htpos.ne', hMpos.ne']
  · intro A hA hne
    obtain ⟨v, hv⟩ := hne
    rcases mem_biUnion.mp (mem_inter.mp hv).2 with ⟨B, hB, hvB⟩
    have hEqAB : A = B :=
      P₁.eq_of_mem_parts hA (mem_filter.mp hB).1 (mem_inter.mp hv).1 hvB
    subst hEqAB
    exact ⟨subset_biUnion_of_mem id hB, (mem_filter.mp hB).2⟩

/-- Existence of an equipartition of `univ : Finset V` into `t` parts whenever `1 ≤ t ≤ |V|`. -/
public theorem exists_equipartition_of_card {t : ℕ} (ht : 1 ≤ t) (hn : t ≤ Fintype.card V) :
    ∃ P₁ : Finpartition (univ : Finset V), P₁.IsEquipartition ∧ #P₁.parts = t := by
  have hne : (univ : Finset V).Nonempty := by
    rw [← card_pos, card_univ]; omega
  let P₀ : Finpartition (univ : Finset V) := Finpartition.indiscrete hne.ne_empty
  have hP₀_card : #P₀.parts = 1 := by simp [P₀]
  have hP₀_eq : P₀.IsEquipartition := by
    rw [Finpartition.isEquipartition_iff_card_parts_eq_average]
    intro A hA
    have hEq : A = univ := by simpa [P₀] using hA
    rw [hEq]; simp [P₀]
  obtain ⟨P₁, hEq, _, hcard, _⟩ := exists_equipartition_refining_atoms
    (D := 1) (M := t) le_rfl ht P₀ hP₀_eq (by omega) (by rw [hP₀_card, one_mul]; exact hn)
    (fun _ ↦ ⟨0, Nat.one_pos⟩)
  rw [hP₀_card, one_mul] at hcard
  exact ⟨P₁, hEq, hcard⟩

end EquipartitionRefinement

/-! ### Seeded `k = 2` Colored Regularity Base Case -/

section RegularityTwoBaseCase

/-- Canonical block collection of crossing pairs associated with a vertex partition `P₁`. -/
@[expose] public def pairBlocks {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) : Finset (Finset (Finset V)) :=
  (P₁.parts.powersetCard 2).image fun I ↦ partCrossEdges I 2

/-- Distinct blocks in `pairBlocks P₁` are pairwise disjoint. -/
public lemma pairBlocks_pairwiseDisjoint {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) :
    (pairBlocks P₁ : Set (Finset (Finset V))).PairwiseDisjoint id := by
  intro B₁ hB₁ B₂ hB₂ hne
  rcases mem_image.mp hB₁ with ⟨I₁, hI₁, rfl⟩
  rcases mem_image.mp hB₂ with ⟨I₂, hI₂, rfl⟩
  exact partCrossEdges_disjoint (mem_powersetCard.mp hI₁).1 (mem_powersetCard.mp hI₂).1
    (fun h ↦ hne (congrArg (fun I ↦ partCrossEdges I 2) h)) 2

/-- The union of all blocks in `pairBlocks P₁` is `crossEdges P₁ 2`. -/
public lemma pairBlocks_biUnion {V : Type*} [Fintype V] [DecidableEq V]
    (P₁ : Finpartition (univ : Finset V)) :
    (pairBlocks P₁).biUnion id = crossEdges P₁ 2 := by
  ext e
  rw [← biUnion_partCrossEdges_eq_crossEdges P₁ 2]
  simp [pairBlocks]

/-- One energy-increment step for the seeded `k = 2` colored regularity lemma. -/
private lemma regularity_two_step {V : Type*} [Fintype V] [DecidableEq V]
    {q₁ q₂ R M : ℕ} (hq₁ : 1 ≤ q₁) (hM : 1 ≤ M)
    {δ₂ η₁ : ℝ} (hδ₂ : 0 < δ₂)
    (P₁ : Finpartition (univ : Finset V)) (hEq : P₁.IsEquipartition)
    (ht : 1 ≤ #P₁.parts) (hP₁_large : (8 : ℝ) / (#P₁.parts : ℝ) ≤ δ₂ ^ 4 / 8)
    (r : (ℕ → ℕ) → ℕ)
    (hr_le : r (fun i ↦ if i = 1 then #P₁.parts else 1) ≤ R)
    (χ₁ : Finset V → Fin q₁) (χ₂ : Finset V → Fin q₂)
    (hirreg : δ₂ * ((Fintype.card V).choose 2 : ℝ) <
      (#(irregularColoredCliques P₁ (fun _ _ _ ↦ ∅) (fun i ↦ if i = 1 then #P₁.parts else 1)
        2 δ₂ (r (fun i ↦ if i = 1 then #P₁.parts else 1)) χ₂) : ℝ))
    (hM_eta : 2 * ((q₁ * 2 ^ (#P₁.parts ^ 2 * R) : ℕ) : ℝ) / (M : ℝ) ≤ η₁)
    (hM_delta : 4 * ((q₁ * 2 ^ (#P₁.parts ^ 2 * R) : ℕ) : ℝ) / (M : ℝ) ≤ δ₂ ^ 4 / 8)
    (hn_parts : #P₁.parts * M ≤ Fintype.card V) (hn4 : 4 ≤ Fintype.card V) :
    ∃ (P₁' : Finpartition (univ : Finset V)) (π₁' : Finset V → Fin q₁),
      P₁'.IsEquipartition ∧
      P₁' ≤ P₁ ∧
      #P₁'.parts = #P₁.parts * M ∧
      (#(badVerts P₁' π₁' χ₁) : ℝ) ≤ η₁ * (Fintype.card V : ℝ) ∧
      colorEnergy ((univ : Finset V).powersetCard 2) χ₂ (pairBlocks P₁) + δ₂ ^ 4 / 2 ≤
        colorEnergy ((univ : Finset V).powersetCard 2) χ₂ (pairBlocks P₁') := by
  classical
  set a : ℕ → ℕ := fun i ↦ if i = 1 then #P₁.parts else 1
  set cell : ℕ → Finset (Finset V) → ℕ → Finset (Finset V) := fun _ _ _ ↦ ∅
  set t := #P₁.parts
  set n := Fintype.card V
  set Ω := (univ : Finset V).powersetCard 2
  have hΩ_card : #Ω = n.choose 2 := by rw [card_powersetCard, card_univ]
  have hΩ_pos : (0 : ℝ) < (#Ω : ℝ) := by
    rw [hΩ_card]; exact Nat.cast_pos.mpr (Nat.choose_pos (by omega))
  -- Collect irregular `1`-polyads and their witness subpolyads.
  let irPolyads : Finset (Finset (Finset V)) :=
    (polyads P₁ cell a 1).filter fun Phat ↦
      ¬∀ b : Fin q₂, IsPolyadSelfRegular P₁ 2 δ₂ (r a)
        ((polyadSupportedCliques P₁ 2 Phat).filter fun e ↦ χ₂ e = b) Phat
  have hir_card : #irPolyads ≤ t ^ 2 := by
    calc #irPolyads ≤ #(polyads P₁ cell a 1) := card_le_card (filter_subset _ _)
      _ ≤ #(P₁.parts.powersetCard 2) := by rw [polyads_one]; exact card_image_le
      _ = t.choose 2 := card_powersetCard 2 P₁.parts
      _ ≤ t ^ 2 := nat_choose_le_pow t 2
  have hprod_le : #irPolyads * r a ≤ t ^ 2 * R := Nat.mul_le_mul hir_card hr_le
  -- Extract witness `(b₀, Q)` for each `Phat ∈ irPolyads`.
  have hwit_ex : ∀ Phat ∈ irPolyads, ∃ (b₀ : Fin q₂) (Q : Fin (r a) → Finset (Finset V)),
      (∀ i, Q i ⊆ Phat) ∧
      let B := polyadSupportedCliques P₁ 2 Phat
      let U := (univ : Finset (Fin (r a))).biUnion fun i ↦ polyadSupportedCliques P₁ 2 (Q i)
      U ⊆ B ∧ δ₂ * (#B : ℝ) ≤ (#U : ℝ) ∧
        δ₂ ≤ |colorDensity χ₂ U b₀ - colorDensity χ₂ B b₀| := fun Phat hP ↦
    exists_witness_of_not_selfRegular (mem_filter.mp hP).2
  let witQ (Phat : Finset (Finset V)) (hP : Phat ∈ irPolyads) :
      Fin (r a) → Finset (Finset V) := (hwit_ex Phat hP).choose_spec.choose
  -- Index all witness pairs `(Phat, i)` into `Fin (t ^ 2 * R)`.
  let witIdx := (irPolyads ×ˢ (univ : Finset (Fin (r a))))
  have hwit_card : #witIdx ≤ t ^ 2 * R := by
    rw [card_product, card_univ, Fintype.card_fin]; exact hprod_le
  let eW : witIdx ≃ Fin #witIdx := Fintype.equivFinOfCardEq (Fintype.card_coe witIdx)
  let bits (v : V) : Fin (t ^ 2 * R) → Bool := fun idx ↦
    if h : idx.val < #witIdx then
      let p := (eW.symm ⟨idx.val, h⟩).val
      have hp : p.1 ∈ irPolyads := (mem_product.mp (eW.symm ⟨idx.val, h⟩).property).1
      decide ({v} ∈ witQ p.1 hp p.2)
    else false
  let D := q₁ * 2 ^ (t ^ 2 * R)
  have hD_pos : 1 ≤ D := Nat.mul_pos hq₁ (Nat.one_le_two_pow)
  have hcard_code : Fintype.card (Fin q₁ × (Fin (t ^ 2 * R) → Bool)) = D := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Fintype.card_fin]
  let eCode : (Fin q₁ × (Fin (t ^ 2 * R) → Bool)) ≃ Fin D := Fintype.equivFinOfCardEq hcard_code
  let c : V → Fin D := fun v ↦ eCode (χ₁ {v}, bits v)
  obtain ⟨P₁', V_good, hEq', hle', hcard', hbadV, hmonoV⟩ :=
    exists_equipartition_refining_atoms_good hD_pos hM P₁ hEq ht hn_parts c
  -- Define `π₁'` by picking the monochromatic color on good parts and `0` on mixed parts.
  let π₁' : Finset V → Fin q₁ := fun A ↦
    if h : ∃ d : Fin D, ∀ v ∈ A, c v = d then (eCode.symm h.choose).1 else ⟨0, hq₁⟩
  have hbad_sub_V : badVerts P₁' π₁' χ₁ ⊆ (univ : Finset V) \ V_good := fun v hv ↦ by
    rcases mem_biUnion.mp hv with ⟨A, hA, hvA⟩
    rcases mem_filter.mp hvA with ⟨hvA', hne⟩
    refine mem_sdiff.mpr ⟨mem_univ v, fun hvG ↦ ?_⟩
    have hmono := (hmonoV A hA ⟨v, mem_inter.mpr ⟨hvA', hvG⟩⟩).2
    have hπ : π₁' A = (eCode.symm hmono.choose).1 := by simp [π₁', hmono]
    have hcv : c v = hmono.choose := hmono.choose_spec v hvA'
    have hEq1 : (eCode.symm hmono.choose).1 = χ₁ {v} := by
      rw [← hcv]; simp [c]
    exact hne (hπ.trans hEq1)
  have hbadV_eta : (#(badVerts P₁' π₁' χ₁) : ℝ) ≤ η₁ * (n : ℝ) := by
    calc (#(badVerts P₁' π₁' χ₁) : ℝ)
        ≤ (#((univ : Finset V) \ V_good) : ℝ) := by exact_mod_cast card_le_card hbad_sub_V
      _ ≤ (2 * (D : ℝ) / (M : ℝ)) * (n : ℝ) := hbadV
      _ ≤ η₁ * (n : ℝ) := mul_le_mul_of_nonneg_right hM_eta (Nat.cast_nonneg _)
  -- Define `Ω_good` = crossing pairs of `P₁` with both endpoints in `V_good`.
  let Ω_good : Finset (Finset V) := (crossEdges P₁ 2).filter fun e ↦ e ⊆ V_good
  have hΩg_sub : Ω_good ⊆ Ω := (filter_subset _ _).trans fun _ he ↦ (mem_crossEdges.mp he).1
  have hΩg_cov₂ : Ω_good ⊆ (pairBlocks P₁').biUnion id := by
    rw [pairBlocks_biUnion]
    exact (filter_subset _ _).trans (crossEdges_mono_refines hle' 2)
  have hΩ_bad_bd : (#(Ω \ Ω_good) : ℝ) ≤ (δ₂ ^ 4 / 4) * (#Ω : ℝ) := by
    let E1 := ((univ : Finset V) \ V_good).image fun v ↦ ({v} : Finset V)
    have hE1_sub : E1 ⊆ (univ : Finset V).powersetCard 1 := fun f hf ↦ by
      rcases mem_image.mp hf with ⟨v, _, rfl⟩
      exact mem_powersetCard.mpr ⟨subset_univ _, card_singleton v⟩
    have hE1_card : (#E1 : ℝ) ≤ (2 * (D : ℝ) / (M : ℝ)) * ((n.choose 1 : ℕ) : ℝ) := by
      rw [Nat.choose_one_right, card_image_of_injective _ singleton_injective]
      exact hbadV
    have htouch := card_extensions_le_choose_mul (j := 1) (k := 2) (by omega) hE1_sub
      (by positivity) hE1_card
    have hsub_bad : Ω \ Ω_good ⊆ (Ω \ crossEdges P₁ 2) ∪
        (Ω.filter fun e ↦ ∃ f ∈ E1, f ⊆ e) := fun e he ↦ by
      rcases mem_sdiff.mp he with ⟨heΩ, hnot⟩
      by_cases heC : e ∈ crossEdges P₁ 2
      · refine mem_union_right _ (mem_filter.mpr ⟨heΩ, ?_⟩)
        have hnotG : ¬(e ⊆ V_good) := fun h ↦ hnot (mem_filter.mpr ⟨heC, h⟩)
        rw [Finset.not_subset] at hnotG
        obtain ⟨v, hve, hvnotG⟩ := hnotG
        exact ⟨{v}, mem_image.mpr ⟨v, mem_sdiff.mpr ⟨mem_univ v, hvnotG⟩, rfl⟩,
          singleton_subset_iff.mpr hve⟩
      · exact mem_union_left _ (mem_sdiff.mpr ⟨heΩ, heC⟩)
    have hnoncross := card_powersetCard_sdiff_crossEdges_le_choose hEq ht (j := 2) le_rfl
      (by omega)
    have h2fact : (2 : ℝ) ^ 2 * ((Nat.factorial 2 : ℕ) : ℝ) = 8 := by norm_num [Nat.factorial]
    rw [h2fact] at hnoncross
    have hchoose21 : ((Nat.choose 2 1 : ℕ) : ℝ) = 2 := by norm_num [Nat.choose]
    rw [hchoose21] at htouch
    calc (#(Ω \ Ω_good) : ℝ)
        ≤ (#(Ω \ crossEdges P₁ 2) : ℝ) + (#(Ω.filter fun e ↦ ∃ f ∈ E1, f ⊆ e) : ℝ) := by
          exact_mod_cast (card_le_card hsub_bad).trans (card_union_le _ _)
      _ ≤ (8 / (t : ℝ)) * (n.choose 2 : ℝ) + (2 * (D : ℝ) / (M : ℝ)) * 2 * (n.choose 2 : ℝ) :=
          add_le_add hnoncross htouch
      _ ≤ (δ₂ ^ 4 / 8) * (n.choose 2 : ℝ) + (δ₂ ^ 4 / 8) * (n.choose 2 : ℝ) := by
          have h1 := mul_le_mul_of_nonneg_right hP₁_large (Nat.cast_nonneg (α := ℝ) (n.choose 2))
          have h2 : (2 * (D : ℝ) / (M : ℝ)) * 2 ≤ δ₂ ^ 4 / 8 := by
            rw [show (2 * (D : ℝ) / (M : ℝ)) * 2 = 4 * (D : ℝ) / (M : ℝ) by ring]
            exact hM_delta
          have h2' := mul_le_mul_of_nonneg_right h2 (Nat.cast_nonneg (α := ℝ) (n.choose 2))
          linarith
      _ = (δ₂ ^ 4 / 4) * (#Ω : ℝ) := by rw [hΩ_card]; ring
  -- Partial refinement: every `C ∈ pairBlocks P₁'` with `(C ∩ Ω_good).Nonempty` satisfies
  -- `C ∩ Ω_good = C ⊆ B` for a unique `B ∈ pairBlocks P₁`, and refines `U` for irregular `B`.
  have href : ∀ C ∈ pairBlocks P₁', (C ∩ Ω_good).Nonempty →
      ∃ B ∈ pairBlocks P₁, C ∩ Ω_good ⊆ B := fun C hC hne ↦ by
    rcases mem_image.mp hC with ⟨I', hI', rfl⟩
    obtain ⟨e₀, he₀⟩ := hne
    have he₀C : e₀ ∈ crossEdges P₁ 2 := (mem_filter.mp (mem_inter.mp he₀).2).1
    have hparts := mem_partCrossEdges_partsOfEdge he₀C
    refine ⟨partCrossEdges (partsOfEdge P₁ e₀) 2, mem_image.mpr ⟨_, hparts.1, rfl⟩, fun e he ↦ ?_⟩
    have he_I' := (mem_inter.mp he).1
    have he₀_I' := (mem_inter.mp he₀).1
    have hEqParts : partsOfEdge P₁ e = partsOfEdge P₁ e₀ := by
      ext A
      simp only [mem_partsOfEdge]
      have hiff : ∀ x ∈ partCrossEdges I' 2,
          (A ∈ P₁.parts ∧ (x ∩ A).Nonempty) ↔ A ∈ P₁.parts ∧ ∃ A' ∈ I', A' ⊆ A := fun x hx ↦ by
        refine ⟨fun ⟨hAP, ⟨v, hv⟩⟩ ↦ ⟨hAP, ?_⟩, fun ⟨hAP, A', hA'I', hA'A⟩ ↦ ⟨hAP, ?_⟩⟩
        · rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp hx).1).1
            (mem_inter.mp hv).1) with ⟨A', hA'I', hvA'⟩
          obtain ⟨B, hBP, hA'B⟩ := hle' ((mem_powersetCard.mp hI').1 hA'I')
          have hEqB : B = A := P₁.eq_of_mem_parts hBP hAP (hA'B hvA') (mem_inter.mp hv).2
          exact ⟨A', hA'I', hEqB ▸ hA'B⟩
        · obtain ⟨v, hv⟩ := card_eq_one.mp ((mem_partCrossEdges.mp hx).2 A' hA'I')
          have hve : v ∈ x ∩ A' := hv ▸ mem_singleton_self v
          exact ⟨v, mem_inter.mpr ⟨(mem_inter.mp hve).1, hA'A (mem_inter.mp hve).2⟩⟩
      rw [hiff e he_I', hiff e₀ he₀_I']
    rw [← hEqParts]
    exact (mem_partCrossEdges_partsOfEdge (mem_filter.mp (mem_inter.mp he).2).1).2
  -- Map `irPolyads` to `P_bad ⊆ pairBlocks P₁`.
  let P_bad : Finset (Finset (Finset V)) :=
    irPolyads.image fun Phat ↦ polyadSupportedCliques P₁ 2 Phat
  have hbad_sub_P : P_bad ⊆ pairBlocks P₁ := fun B hB ↦ by
    rcases mem_image.mp hB with ⟨Phat, hPhat, rfl⟩
    have hP1 : Phat ∈ polyads P₁ cell a 1 := (mem_filter.mp hPhat).1
    rw [polyads_one] at hP1
    rcases mem_image.mp hP1 with ⟨I, hI, rfl⟩
    rw [polyadSupportedCliques_two_eq_partCrossEdges hI]
    exact mem_image.mpr ⟨I, hI, rfl⟩
  have hwit_block : ∀ B ∈ P_bad, ∃ U ⊆ B, ∃ b₀ : Fin q₂,
      δ₂ * (#B : ℝ) ≤ (#U : ℝ) ∧
      δ₂ ≤ |colorDensity χ₂ U b₀ - colorDensity χ₂ B b₀| ∧
      ∀ C ∈ pairBlocks P₁', (C ∩ Ω_good).Nonempty → C ∩ Ω_good ⊆ B →
        (C ∩ Ω_good ⊆ U ∨ Disjoint (C ∩ Ω_good) U) := fun B hB ↦ by
    rcases mem_image.mp hB with ⟨Phat, hPhat, rfl⟩
    have hspec := (hwit_ex Phat hPhat).choose_spec
    let b₀ := (hwit_ex Phat hPhat).choose
    let Q := witQ Phat hPhat
    let U := (univ : Finset (Fin (r a))).biUnion fun i ↦ polyadSupportedCliques P₁ 2 (Q i)
    refine ⟨U, hspec.choose_spec.2.1, b₀, hspec.choose_spec.2.2.1, hspec.choose_spec.2.2.2, ?_⟩
    intro C hC hne hCB
    rcases mem_image.mp hC with ⟨I', hI', rfl⟩
    obtain ⟨e₀, he₀⟩ := hne
    -- Every `A' ∈ I'` intersects `V_good`, hence is monochromatic for `c`, hence for `bits`!
    have hA'_bits : ∀ A' ∈ I', ∀ u ∈ A', ∀ v ∈ A', bits u = bits v := fun A' hA' u hu v hv ↦ by
      obtain ⟨w, hw⟩ := card_eq_one.mp ((mem_partCrossEdges.mp (mem_inter.mp he₀).1).2 A' hA')
      have hwI : w ∈ e₀ ∩ A' := hw ▸ mem_singleton_self w
      have hwG : w ∈ V_good :=
        (mem_filter.mp (mem_inter.mp he₀).2).2 (mem_inter.mp hwI).1
      obtain ⟨d, hd⟩ := (hmonoV A' ((mem_powersetCard.mp hI').1 hA')
        ⟨w, mem_inter.mpr ⟨(mem_inter.mp hwI).2, hwG⟩⟩).2
      have hEqc : c u = c v := (hd u hu).trans (hd v hv).symm
      exact congrArg Prod.snd (eCode.injective hEqc)
    have hQ_const : ∀ (i : Fin (r a)) (e₁ e₂ : Finset V),
        e₁ ∈ partCrossEdges I' 2 → e₂ ∈ partCrossEdges I' 2 →
        (∀ v ∈ e₁, {v} ∈ Q i) → (∀ v ∈ e₂, {v} ∈ Q i) := fun i e₁ e₂ he₁ he₂ h1 v hv₂ ↦ by
      rcases mem_biUnion.mp ((mem_powersetCard.mp (mem_partCrossEdges.mp he₂).1).1 hv₂)
        with ⟨A', hA'I', hvA'⟩
      obtain ⟨u, hu⟩ := card_eq_one.mp ((mem_partCrossEdges.mp he₁).2 A' hA'I')
      have huI : u ∈ e₁ ∩ A' := hu ▸ mem_singleton_self u
      have hbu := h1 u (mem_inter.mp huI).1
      have hidx : (eW ⟨(Phat, i), mem_product.mpr ⟨hPhat, mem_univ i⟩⟩).val < t ^ 2 * R :=
        lt_of_lt_of_le (eW _).isLt hwit_card
      let idx : Fin (t ^ 2 * R) := ⟨(eW ⟨(Phat, i), mem_product.mpr ⟨hPhat, mem_univ i⟩⟩).val, hidx⟩
      have hlt : idx.val < #witIdx := (eW _).isLt
      have hbits_val : ∀ w : V, bits w idx = decide ({w} ∈ Q i) := fun w ↦ by
        simp only [bits, hlt, dite_true, idx]
        have hsymm : eW.symm ⟨(eW ⟨(Phat, i), mem_product.mpr ⟨hPhat, mem_univ i⟩⟩).val, hlt⟩ =
            ⟨(Phat, i), mem_product.mpr ⟨hPhat, mem_univ i⟩⟩ := eW.symm_apply_apply _
        simp only [hsymm, Q]
      have hbitEq := congrFun (hA'_bits A' hA'I' u (mem_inter.mp huI).2 v hvA') idx
      rw [hbits_val u, hbits_val v] at hbitEq
      exact of_decide_eq_true (hbitEq.symm.trans (decide_eq_true hbu))
    by_cases he₀U : e₀ ∈ U
    · left
      intro e he
      rcases mem_biUnion.mp he₀U with ⟨i, _, he₀Qi⟩
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_polyadSupportedCliques.mpr
        ⟨mem_supportedCliques.mpr ⟨(mem_powersetCard.mp (mem_partCrossEdges.mp
          (mem_inter.mp he).1).1).2 ▸ mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, fun f hf ↦ ?_⟩,
        (mem_filter.mp (mem_inter.mp he).2).1⟩⟩
      obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hf).2
      have hve : v ∈ e := singleton_subset_iff.mp (mem_powersetCard.mp hf).1
      refine hQ_const i e₀ e (mem_inter.mp he₀).1 (mem_inter.mp he).1 (fun u hu ↦ ?_) v hve
      exact (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp he₀Qi).1).2
        (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hu, card_singleton u⟩)
    · right
      refine Finset.disjoint_left.mpr fun e he heU ↦ he₀U ?_
      rcases mem_biUnion.mp heU with ⟨i, _, heQi⟩
      refine mem_biUnion.mpr ⟨i, mem_univ i, mem_polyadSupportedCliques.mpr
        ⟨mem_supportedCliques.mpr ⟨(mem_powersetCard.mp (mem_partCrossEdges.mp
          (mem_inter.mp he₀).1).1).2 ▸ mem_powersetCard.mpr ⟨subset_univ _, rfl⟩, fun f hf ↦ ?_⟩,
        (mem_filter.mp (mem_inter.mp he₀).2).1⟩⟩
      obtain ⟨v, rfl⟩ := card_eq_one.mp (mem_powersetCard.mp hf).2
      have hve₀ : v ∈ e₀ := singleton_subset_iff.mp (mem_powersetCard.mp hf).1
      refine hQ_const i e e₀ (mem_inter.mp he).1 (mem_inter.mp he₀).1 (fun u hu ↦ ?_) v hve₀
      exact (mem_supportedCliques.mp (mem_polyadSupportedCliques.mp heQi).1).2
        (mem_powersetCard.mpr ⟨singleton_subset_iff.mpr hu, card_singleton u⟩)
  -- Apply `rawEnergy_boost_of_partial_refines_irregular`.
  have hboost := rawEnergy_boost_of_partial_refines_irregular (Ω := Ω) (Ω_good := Ω_good) χ₂
    (pairBlocks_pairwiseDisjoint P₁) (pairBlocks_pairwiseDisjoint P₁')
    (by rw [pairBlocks_biUnion]; exact fun _ he ↦ (mem_crossEdges.mp he).1)
    (by rw [pairBlocks_biUnion]; exact fun _ he ↦ (mem_crossEdges.mp he).1)
    hΩg_cov₂ hbad_sub_P href hδ₂.le hwit_block
  have hsum_bad_ge : (#(irregularColoredCliques P₁ cell a 2 δ₂ (r a) χ₂) : ℝ) ≤
      ∑ B ∈ P_bad, (#B : ℝ) := by
    have hsub_ir : irregularColoredCliques P₁ cell a 2 δ₂ (r a) χ₂ ⊆ P_bad.biUnion id := by
      intro e he
      rcases mem_irregularColoredCliques.mp he with ⟨Phat, hPhat, hall, he'⟩
      exact mem_biUnion.mpr ⟨polyadSupportedCliques P₁ 2 Phat,
        mem_image.mpr ⟨Phat, mem_filter.mpr ⟨hPhat, hall⟩, rfl⟩, he'⟩
    have hdisj_bad := (pairBlocks_pairwiseDisjoint P₁).subset hbad_sub_P
    have hcard_u : (∑ B ∈ P_bad, #B) = #(P_bad.biUnion id) := (card_biUnion hdisj_bad).symm
    rw [← Nat.cast_sum, hcard_u]
    exact_mod_cast card_le_card hsub_ir
  have hirreg' : δ₂ * (#Ω : ℝ) ≤ ∑ B ∈ P_bad, (#B : ℝ) := by
    rw [hΩ_card]; exact hirreg.le.trans hsum_bad_ge
  have hraw_inc : rawEnergy χ₂ (pairBlocks P₁) + (δ₂ ^ 4 / 2) * (#Ω : ℝ) ≤
      rawEnergy χ₂ (pairBlocks P₁') := by
    have h1 : δ₂ ^ 4 * (#Ω : ℝ) ≤ δ₂ ^ 3 * ∑ B ∈ P_bad, (#B : ℝ) := by
      calc δ₂ ^ 4 * (#Ω : ℝ) = δ₂ ^ 3 * (δ₂ * (#Ω : ℝ)) := by ring
        _ ≤ δ₂ ^ 3 * ∑ B ∈ P_bad, (#B : ℝ) := mul_le_mul_of_nonneg_left hirreg' (by positivity)
    linarith
  refine ⟨P₁', π₁', hEq', hle', hcard', hbadV_eta, ?_⟩
  rw [colorEnergy_def, colorEnergy_def]
  rw [← mul_div_cancel_right₀ (δ₂ ^ 4 / 2) hΩ_pos.ne', ← add_div,
    div_le_div_iff_of_pos_right hΩ_pos]
  exact hraw_inc

/-- Seeded `k = 2` colored polyadic regularity lemma (base case for induction on `k`). -/
public theorem regularity_two_seeded.{u} : PolyadicColoredRegularity.{u} 2 := by
  intro t_seed ht_seed q hq δ₂ hδ₂ η hη _ _ r _
  have hq₁ : 1 ≤ q 1 := hq 1
  have hη₁ : 0 < η 1 := hη 1 (mem_Icc.mpr ⟨le_rfl, le_rfl⟩)
  -- Step 0: choose `M₀` so initial `t_0 = t_seed * M₀` has small non-crossing pairs & `η 1` error.
  let M₀ : ℕ := max 1 (max (Nat.ceil (64 / δ₂ ^ 4) + 1) (Nat.ceil (2 * (q 1 : ℝ) / η 1) + 1))
  have hM₀_pos : 1 ≤ M₀ := le_max_left _ _
  -- Build tower `(t_seq s, M_seq s)` of part counts and refinement multipliers for `s` steps.
  let stepMul (t : ℕ) : ℕ :=
    let R := (exists_max_canonVec (k := 2) (T := t) r).choose
    let D := q 1 * 2 ^ (t ^ 2 * R)
    max 1 (max (Nat.ceil (2 * (D : ℝ) / η 1) + 1) (Nat.ceil (32 * (D : ℝ) / δ₂ ^ 4) + 1))
  have hstep_pos : ∀ t, 1 ≤ stepMul t := fun _ ↦ le_max_left 1 _
  let tSeq : ℕ → ℕ := Nat.rec (t_seed * M₀) fun _ t ↦ t * stepMul t
  have htSeq_pos : ∀ s, 1 ≤ tSeq s := by
    intro s; induction s with
    | zero => exact Nat.mul_pos ht_seed hM₀_pos
    | succ s ih =>
      change 1 ≤ tSeq s * stepMul (tSeq s)
      exact Nat.mul_pos ih (hstep_pos (tSeq s))
  have htSeq_mono : ∀ s, t_seed ≤ tSeq s := by
    intro s; induction s with
    | zero => exact Nat.le_mul_of_pos_right t_seed hM₀_pos
    | succ s ih =>
      exact ih.trans (Nat.le_mul_of_pos_right _ (hstep_pos _))
  have htSeq_ge0 : ∀ s, t_seed * M₀ ≤ tSeq s := by
    intro s; induction s with
    | zero => exact le_rfl
    | succ s ih =>
      exact ih.trans (Nat.le_mul_of_pos_right _ (hstep_pos _))
  have htSeq_le : ∀ {m₁ m₂}, m₁ ≤ m₂ → tSeq m₁ ≤ tSeq m₂ := by
    intro m₁ m₂ h
    induction h with
    | refl => exact le_rfl
    | @step p _ ih => exact ih.trans (Nat.le_mul_of_pos_right _ (hstep_pos _))
  let S : ℕ := Nat.floor (2 / δ₂ ^ 4) + 1
  refine ⟨tSeq S, max 4 (tSeq S), htSeq_mono S, le_trans (by omega) (le_max_left _ _), ?_⟩
  intro V _ _ P_seed hP_eq hP_card hN χ
  let mkCanon (t : ℕ) : ℕ → ℕ := fun i ↦ if i = 1 then t else 1
  -- Inductive step invariant over `m ≤ S`.
  have hloop : ∀ m ≤ S,
      (∃ (P₁ : Finpartition (univ : Finset V)) (π₁ : Finset V → Fin (q 1)),
        P₁.IsEquipartition ∧ P₁ ≤ P_seed ∧ t_seed ≤ #P₁.parts ∧ #P₁.parts ≤ tSeq S ∧
        (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
        (#(irregularColoredCliques P₁ (fun _ _ _ ↦ ∅) (mkCanon #P₁.parts)
          2 δ₂ (r (mkCanon #P₁.parts)) (χ 2)) : ℝ) ≤
          δ₂ * ((Fintype.card V).choose 2 : ℝ)) ∨
      (∃ (P₁ : Finpartition (univ : Finset V)) (π₁ : Finset V → Fin (q 1)),
        P₁.IsEquipartition ∧ P₁ ≤ P_seed ∧ #P₁.parts = tSeq m ∧
        (#(badVerts P₁ π₁ (χ 1)) : ℝ) ≤ η 1 * (Fintype.card V : ℝ) ∧
        (m : ℝ) * (δ₂ ^ 4 / 2) ≤
          colorEnergy ((univ : Finset V).powersetCard 2) (χ 2) (pairBlocks P₁)) := by
    intro m hm
    induction m with
    | zero =>
      right
      have hn0 : #P_seed.parts * M₀ ≤ Fintype.card V := by
        rw [hP_card]; exact (htSeq_le (Nat.zero_le S)).trans (le_trans (le_max_right 4 _) hN)
      obtain ⟨P₁, V_good, hEq, hle, hcard, hbadV, hmonoV⟩ :=
        exists_equipartition_refining_atoms_good hq₁ hM₀_pos P_seed hP_eq (by omega) hn0
          (fun v ↦ χ 1 {v})
      classical
      let π₁ : Finset V → Fin (q 1) := fun A ↦
        if h : ∃ d : Fin (q 1), ∀ v ∈ A, χ 1 {v} = d then h.choose else ⟨0, hq₁⟩
      have hbad_sub : badVerts P₁ π₁ (χ 1) ⊆ (univ : Finset V) \ V_good := fun v hv ↦ by
        rcases mem_biUnion.mp hv with ⟨A, hA, hvA⟩
        rcases mem_filter.mp hvA with ⟨hvA', hne⟩
        refine mem_sdiff.mpr ⟨mem_univ v, fun hvG ↦ ?_⟩
        have hmono := (hmonoV A hA ⟨v, mem_inter.mpr ⟨hvA', hvG⟩⟩).2
        have hπ : π₁ A = hmono.choose := by simp [π₁, hmono]
        exact hne (hπ.trans (hmono.choose_spec v hvA').symm)
      have hM₀_eta : 2 * (q 1 : ℝ) / (M₀ : ℝ) ≤ η 1 := by
        have hM₀_ge : 2 * (q 1 : ℝ) / η 1 ≤ (M₀ : ℝ) := by
          have h1 : (Nat.ceil (2 * (q 1 : ℝ) / η 1) : ℝ) ≤ (M₀ : ℝ) :=
            Nat.cast_le.mpr (le_trans (Nat.le_succ _)
              (le_trans (le_max_right _ _) (le_max_right _ _)))
          exact (Nat.le_ceil _).trans h1
        rw [div_le_iff₀ (Nat.cast_pos.mpr hM₀_pos)]
        exact (div_le_iff₀ hη₁).mp hM₀_ge |>.trans (by rw [mul_comm])
      refine ⟨P₁, π₁, hEq, hle, by rw [hcard, hP_card]; rfl, ?_, ?_⟩
      · calc (#(badVerts P₁ π₁ (χ 1)) : ℝ)
            ≤ (#((univ : Finset V) \ V_good) : ℝ) := by exact_mod_cast card_le_card hbad_sub
          _ ≤ (2 * (q 1 : ℝ) / (M₀ : ℝ)) * (Fintype.card V : ℝ) := hbadV
          _ ≤ η 1 * (Fintype.card V : ℝ) := mul_le_mul_of_nonneg_right hM₀_eta (Nat.cast_nonneg _)
      · simp only [Nat.cast_zero, zero_mul]
        exact colorEnergy_nonneg _ _ _
    | succ m ih =>
      rcases ih (Nat.le_of_succ_le hm) with hdone | ⟨P₁, π₁, hEq, hle, hcard, hbad, henergy⟩
      · exact Or.inl hdone
      · by_cases hreg :
            (#(irregularColoredCliques P₁ (fun _ _ _ ↦ ∅) (mkCanon #P₁.parts)
              2 δ₂ (r (mkCanon #P₁.parts)) (χ 2)) : ℝ) ≤
              δ₂ * ((Fintype.card V).choose 2 : ℝ)
        · left
          exact ⟨P₁, π₁, hEq, hle, hcard ▸ htSeq_mono m, hcard ▸ htSeq_le (Nat.le_of_succ_le hm),
            hbad, hreg⟩
        · right
          push Not at hreg
          have htm_pos : 1 ≤ tSeq m := htSeq_pos m
          set R := (exists_max_canonVec (k := 2) (T := tSeq m) r).choose
          have hR_spec := (exists_max_canonVec (k := 2) (T := tSeq m) r).choose_spec
          set M := stepMul (tSeq m)
          have hM_def : M = max 1 (max (Nat.ceil (2 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) /
              η 1) + 1) (Nat.ceil (32 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) /
              δ₂ ^ 4) + 1)) := rfl
          have hM_pos : 1 ≤ M := by rw [hM_def]; exact le_max_left _ _
          have hP₁_large : (8 : ℝ) / (#P₁.parts : ℝ) ≤ δ₂ ^ 4 / 8 := by
            rw [hcard]
            have hge : 64 / δ₂ ^ 4 ≤ (Nat.cast (R := ℝ) (tSeq m)) := by
              have hM₀_ge : 64 / δ₂ ^ 4 ≤ (M₀ : ℝ) := by
                have h1 : (Nat.ceil (64 / δ₂ ^ 4) : ℝ) ≤ (M₀ : ℝ) :=
                  Nat.cast_le.mpr (le_trans (Nat.le_succ _)
                    (le_trans (le_max_left _ _) (le_max_right _ _)))
                exact (Nat.le_ceil _).trans h1
              have hle_m : (M₀ : ℝ) ≤ (Nat.cast (R := ℝ) (tSeq m)) :=
                Nat.cast_le.mpr ((Nat.le_mul_of_pos_left M₀ ht_seed).trans (htSeq_ge0 m))
              exact hM₀_ge.trans hle_m
            have htpos : (0 : ℝ) < (Nat.cast (R := ℝ) (tSeq m)) := Nat.cast_pos.mpr htm_pos
            have hd4 : 0 < δ₂ ^ 4 := by positivity
            rw [div_le_iff₀ htpos]
            have hmul := (div_le_iff₀ hd4).mp hge
            linarith
          have hcanon_m : IsCanonVec 2 (tSeq m) (mkCanon (tSeq m)) := by
            refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
            · have hi1 : i = 1 := by rcases mem_Icc.mp hi with ⟨h1, h2⟩; omega
              subst hi1; simp only [mkCanon, ite_true]; exact ⟨htm_pos, le_rfl⟩
            · have hi1 : i ≠ 1 := fun h ↦ hi (by rw [h]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩)
              simp only [mkCanon, hi1, ite_false]
          have hr_le : r (fun i ↦ if i = 1 then #P₁.parts else 1) ≤ R := by
            rw [hcard]; exact hR_spec.2 _ hcanon_m
          have hM_eta : 2 * ((q 1 * 2 ^ (#P₁.parts ^ 2 * R) : ℕ) : ℝ) / (M : ℝ) ≤ η 1 := by
            rw [hcard]
            have hge : 2 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) / η 1 ≤ (M : ℝ) := by
              have h1 : (Nat.ceil (2 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) / η 1) : ℝ) ≤
                  (M : ℝ) := by
                rw [hM_def]
                exact Nat.cast_le.mpr (le_trans (Nat.le_succ _)
                  (le_trans (le_max_left _ _) (le_max_right _ _)))
              exact (Nat.le_ceil _).trans h1
            rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
            exact ((div_le_iff₀ hη₁).mp hge).trans (by rw [mul_comm])
          have hM_delta : 4 * ((q 1 * 2 ^ (#P₁.parts ^ 2 * R) : ℕ) : ℝ) / (M : ℝ) ≤
              δ₂ ^ 4 / 8 := by
            rw [hcard]
            have hge : 32 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) / δ₂ ^ 4 ≤ (M : ℝ) := by
              have h1 : (Nat.ceil (32 * ((q 1 * 2 ^ (tSeq m ^ 2 * R) : ℕ) : ℝ) / δ₂ ^ 4) : ℝ) ≤
                  (M : ℝ) := by
                rw [hM_def]
                exact Nat.cast_le.mpr (le_trans (Nat.le_succ _)
                  (le_trans (le_max_right _ _) (le_max_right _ _)))
              exact (Nat.le_ceil _).trans h1
            have hd4 : 0 < δ₂ ^ 4 := by positivity
            have hMpos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM_pos
            rw [div_le_iff₀ hMpos]
            have hmul := (div_le_iff₀ hd4).mp hge
            linarith
          have hn_parts : #P₁.parts * M ≤ Fintype.card V := by
            rw [hcard]
            exact (htSeq_le hm).trans (le_trans (le_max_right 4 _) hN)
          obtain ⟨P₁', π₁', hEq', hle', hcard', hbad', henergy'⟩ :=
            regularity_two_step hq₁ hM_pos hδ₂ P₁ hEq (hcard ▸ htm_pos)
              hP₁_large r hr_le (χ 1) (χ 2) hreg hM_eta hM_delta hn_parts
              (le_trans (le_max_left 4 _) hN)
          refine ⟨P₁', π₁', hEq', hle'.trans hle, by rw [hcard', hcard], hbad', ?_⟩
          rw [Nat.cast_add, Nat.cast_one]; linarith
  rcases hloop S le_rfl with
    ⟨P₁, π₁, hEq, hle, hge, hleT, hbad, hreg⟩ | ⟨P₁, _, _, _, _, _, henergy⟩
  · refine ⟨mkCanon #P₁.parts, P₁, fun _ _ _ ↦ ∅, π₁, fun j _ _ ↦ ⟨0, hq j⟩, ?_, ?_, ?_, hle,
      ?_, hbad, ?_, hreg⟩
    · refine isPolyadicPartitionFamily_iff.mpr ⟨le_rfl, fun j hj ↦ ?_, hEq, rfl, fun j hj ↦ ?_⟩
      · have hj1 : j = 1 := by rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega
        subst hj1; simp only [mkCanon, ite_true]; omega
      · rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega
    · refine ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩
      · have hi1 : i = 1 := by rcases mem_Icc.mp hi with ⟨h1, h2⟩; omega
        subst hi1; simp only [mkCanon, ite_true]; exact ⟨by omega, hleT⟩
      · have hi1 : i ≠ 1 := fun h ↦ hi (by rw [h]; exact mem_Icc.mpr ⟨le_rfl, by omega⟩)
        simp only [mkCanon, hi1, ite_false]
    · simp only [mkCanon, ite_true]; exact hge
    · intro j hj; rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega
    · intro j hj; rcases mem_Icc.mp hj with ⟨h1, h2⟩; omega
  · exfalso
    have hle1 : colorEnergy ((univ : Finset V).powersetCard 2) (χ 2) (pairBlocks P₁) ≤ 1 :=
      colorEnergy_le_one (χ 2) (pairBlocks_pairwiseDisjoint P₁)
        (by rw [pairBlocks_biUnion]; exact fun _ he ↦ (mem_crossEdges.mp he).1)
    have hgt1 : 1 < (S : ℝ) * (δ₂ ^ 4 / 2) := by
      have hS : 2 / δ₂ ^ 4 < (S : ℝ) := by
        simp only [S, Nat.cast_add, Nat.cast_one]
        exact Nat.lt_floor_add_one (2 / δ₂ ^ 4)
      have hd4 : 0 < δ₂ ^ 4 := by positivity
      have := (div_lt_iff₀ hd4).mp hS
      linarith
    linarith

end RegularityTwoBaseCase

end TauCeti
