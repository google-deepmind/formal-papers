module

public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Basic
public import PaperLib.Probability.ConditionallyFreeProbability.Boolean.Cumulant

import Mathlib.Algebra.BigOperators.Fin
import TauCeti.Probability.FreeProbability.Cumulant.Multilinear

/-!
# Mixed-Cumulant Characterization of Boolean Independence and Multiplicative Free Cumulants

This module establishes multilinearity of Boolean cumulants, characterizes Boolean independence via
the vanishing of mixed Boolean cumulants (without normalization `φ 1 = 1`), deduces additivity of
Boolean cumulants on Boolean independent subalgebras and elements, and proves the vanishing of
higher Voiculescu free cumulants for normalized multiplicative functionals.

## Main declarations

- `ProbabilityTheory.booleanCumulant_update_add`,
  `ProbabilityTheory.booleanCumulant_eq_zero_of_apply_eq_zero`, and
  `ProbabilityTheory.booleanCumulant_update_smul`: multilinearity of Boolean cumulants.
- `ProbabilityTheory.IsBooleanIndependent.booleanCumulant_eq_zero`,
  `ProbabilityTheory.isBooleanIndependent_of_booleanCumulant_eq_zero`, and
  `ProbabilityTheory.isBooleanIndependent_iff_booleanCumulant_eq_zero`: characterization of
  Boolean independence via vanishing of mixed Boolean cumulants.
- `ProbabilityTheory.IsBooleanIndependent.booleanCumulant_sum`,
  `ProbabilityTheory.IsBooleanIndependent.booleanCumulant_add`,
  `ProbabilityTheory.IsBooleanIndependentElements.booleanCumulant_sum`, and
  `ProbabilityTheory.IsBooleanIndependentElements.booleanCumulant_add`: additivity of Boolean
  cumulants on Boolean independent families.
- `ProbabilityTheory.freeCumulant_eq_zero_of_map_mul` and
  `ProbabilityTheory.freeCumulant_eq_zero_of_map_mul_of_apply_eq_zero`: vanishing of free
  cumulants of order at least two (and all orders on centered elements) for multiplicative
  normalized functionals.
-/

public section

namespace ProbabilityTheory

open Finset Function TauCeti

section MultilinearAndVanishing

variable {R A ι α : Type*} [CommRing R] [LinearOrder α] {s : Finset α}

section Additive

variable [Semiring A] {F : Type*} [FunLike F A R] [AddHomClass F A R] (φ : F) (a : α → A)

/-- The Boolean cumulant `booleanCumulant φ a s` is additive in each entry `a i` with `i ∈ s`. -/
@[simp]
theorem booleanCumulant_update_add {i : α} (hi : i ∈ s) (x y : A) :
    booleanCumulant φ (update a i (x + y)) s =
      booleanCumulant φ (update a i x) s + booleanCumulant φ (update a i y) s := by
  have hs : s.Nonempty := ⟨i, hi⟩
  simp only [booleanCumulant_def, ite_eq_left hs, partitionMoment_update_add φ a _ hi,
    mul_add, sum_add_distrib]

/-- For an additive map `φ`, a Boolean cumulant vanishes whenever one of its entries in `s` is
zero. -/
theorem booleanCumulant_eq_zero_of_apply_eq_zero {i : α} (hai : a i = 0) (hi : i ∈ s) :
    booleanCumulant φ a s = 0 := by
  classical
  have he : update a i 0 = a := update_eq_self_iff.2 hai.symm
  have h := booleanCumulant_update_add φ a hi 0 0
  exact add_eq_left.mp (by simpa only [add_zero, he] using h.symm)

end Additive

section Algebra

variable [Semiring A] [Algebra R A]

/-- The Boolean cumulant `booleanCumulant φ a s` is homogeneous in each entry `a i` with
`i ∈ s`. -/
@[simp]
theorem booleanCumulant_update_smul (φ : A →ₗ[R] R) (a : α → A) {i : α} (hi : i ∈ s)
    (c : R) (x : A) :
    booleanCumulant φ (update a i (c • x)) s = c * booleanCumulant φ (update a i x) s := by
  have hs : s.Nonempty := ⟨i, hi⟩
  simp only [booleanCumulant_def, ite_eq_left hs, partitionMoment_update_smul φ a _ hi,
    mul_sum, mul_left_comm c]

private def booleanCumulantMultilinear [Fintype α] (φ : A →ₗ[R] R) :
    MultilinearMap (RingHom.id R) (fun _ : α ↦ A) R :=
  MultilinearMap.mk' (fun a ↦ booleanCumulant φ a univ)
    (fun a _ x y ↦ booleanCumulant_update_add φ a (mem_univ _) x y)
    (fun a _ c x ↦ booleanCumulant_update_smul φ a (mem_univ _) c x)

private lemma booleanCumulantMultilinear_apply [Fintype α] (φ : A →ₗ[R] R) (a : α → A) :
    booleanCumulantMultilinear φ a = booleanCumulant φ a univ :=
  rfl

private def mergeRuns [DecidableEq ι] : List (ι × A) → List (ι × A)
  | [] => []
  | [x] => [x]
  | x :: y :: rest =>
    match mergeRuns (y :: rest) with
    | [] => [x]
    | z :: zs => if x.1 = z.1 then (x.1, x.2 * z.2) :: zs else x :: z :: zs

private lemma mergeRuns_spec [DecidableEq ι] {I : ι → NonUnitalSubalgebra R A} :
    ∀ {l : List (ι × A)} (hne : l ≠ []), (∀ x ∈ l, x.2 ∈ I x.1) →
      ∃ z zs, mergeRuns l = z :: zs ∧ z.1 = (l.head hne).1 ∧
        ((z :: zs).map Prod.snd).prod = (l.map Prod.snd).prod ∧
        ((z :: zs).map Prod.fst).IsChain (· ≠ ·) ∧
        ∀ w ∈ z :: zs, w.2 ∈ I w.1
  | [], hne, _ => (hne rfl).elim
  | [x], _, hl => ⟨x, [], rfl, rfl, rfl, by simp, hl⟩
  | x :: y :: rest, _, hl => by
    obtain ⟨z, zs, heq, hz1, hprod, hchain, hmem⟩ :=
      mergeRuns_spec (List.cons_ne_nil y rest) fun w hw ↦ hl w (List.mem_cons_of_mem x hw)
    simp only [mergeRuns, heq, List.head_cons] at hz1 ⊢
    by_cases hxz : x.1 = z.1
    · refine ⟨(x.1, x.2 * z.2), zs, by simp [hxz], rfl, ?_, ?_, ?_⟩
      · simp only [List.map_cons, List.prod_cons] at hprod ⊢
        rw [mul_assoc, hprod]
      · cases zs with
        | nil => simp
        | cons u us =>
          simp only [List.map_cons, List.isChain_cons_cons] at hchain ⊢
          exact ⟨hxz ▸ hchain.1, hchain.2⟩
      · intro w hw
        rcases List.mem_cons.1 hw with rfl | hw
        · exact mul_mem (hl x (by simp)) (hxz ▸ hmem z (by simp))
        · exact hmem w (List.mem_cons_of_mem z hw)
    · refine ⟨x, z :: zs, by simp [hxz], rfl, ?_, ?_, ?_⟩
      · rw [List.map_cons, List.prod_cons, hprod]; rfl
      · simp only [List.map_cons, List.isChain_cons_cons]
        exact ⟨hxz, hchain⟩
      · intro w hw
        rcases List.mem_cons.1 hw with hwx | hw
        · exact hwx ▸ hl x (by simp)
        · exact hmem w hw

private lemma apply_mul_list_prod_of_isBooleanIndependent {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {i₀ : ι} {p : A} (hp : p ∈ I i₀) {l : List (ι × A)} (hne : l ≠ [])
    (hhead : i₀ ≠ (l.head hne).1) (hl : ∀ x ∈ l, x.2 ∈ I x.1) :
    φ (p * (l.map Prod.snd).prod) = φ p * φ (l.map Prod.snd).prod := by
  classical
  obtain ⟨z, zs, -, hz1, hprod, hchain, hmem⟩ := mergeRuns_spec hne hl
  have h1 := (isBooleanIndependent_iff.1 h) ((i₀, p) :: z :: zs) (by simp)
    (by simp only [List.map_cons, List.isChain_cons_cons]; exact ⟨hz1 ▸ hhead, hchain⟩)
    (fun w hw ↦ by
      rcases List.mem_cons.1 hw with rfl | hw
      · exact hp
      · exact hmem w hw)
  have h2 := (isBooleanIndependent_iff.1 h) (z :: zs) (by simp) hchain hmem
  rw [← hprod]
  simp only [List.map_cons, List.prod_cons] at h1 h2 ⊢
  rw [h1, h2]

private lemma apply_mul_prod_sort_of_isBooleanIndependent {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {a : α → A} {ℓ : α → ι} {i₀ : ι} {p : A} (hp : p ∈ I i₀)
    {B : Finset α} (hBne : B.Nonempty) (hhead : i₀ ≠ ℓ (B.min' hBne))
    (haB : ∀ z ∈ B, a z ∈ I (ℓ z)) :
    φ (p * (B.sort.map a).prod) = φ p * φ (B.sort.map a).prod := by
  let l : List (ι × A) := B.sort.map fun z ↦ (ℓ z, a z)
  have hlne : l ≠ [] := by
    obtain ⟨z, hz⟩ := hBne
    exact List.ne_nil_of_mem (List.mem_map_of_mem ((mem_sort _).2 hz))
  have hl_snd : l.map Prod.snd = B.sort.map a := by simp [l, List.map_map]
  have hl_head : (l.head hlne).1 = ℓ (B.min' hBne) := by
    have hsort : B.sort = B.min' hBne :: (B.erase (B.min' hBne)).sort := by
      conv_lhs => rw [← insert_erase (B.min'_mem hBne)]
      exact sort_insert _ (fun b hb ↦ B.min'_le b (erase_subset _ B hb)) (notMem_erase _ B)
    have hmap : l = (ℓ (B.min' hBne), a (B.min' hBne)) ::
        (B.erase (B.min' hBne)).sort.map (fun z ↦ (ℓ z, a z)) := by
      simp [l, hsort]
    simp [hmap]
  rw [← hl_snd]
  exact apply_mul_list_prod_of_isBooleanIndependent h hp hlne (hl_head ▸ hhead) fun w hw ↦ by
    obtain ⟨z, hz, rfl⟩ := List.mem_map.1 hw
    exact haB z ((mem_sort _).1 hz)

/-- *Vanishing of mixed Boolean cumulants*: if `I : ι → NonUnitalSubalgebra R A` is Boolean
independent with respect to `φ : A →ₗ[R] R`, then for any word `a : α → A` with `a z ∈ I (ℓ z)` on
`s` and two positions `x, y ∈ s` with `ℓ x ≠ ℓ y`, `booleanCumulant φ a s = 0`. -/
theorem IsBooleanIndependent.booleanCumulant_eq_zero {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {a : α → A} {ℓ : α → ι} (ha : ∀ z ∈ s, a z ∈ I (ℓ z))
    {x y : α} (hx : x ∈ s) (hy : y ∈ s) (hxy : ℓ x ≠ ℓ y) :
    booleanCumulant φ a s = 0 := by
  induction hn : #s using Nat.strong_induction_on generalizing s a x y with | _ n ih =>
  have hs1 : 1 < #s := one_lt_card.2 ⟨x, hx, y, hy, ne_of_apply_ne ℓ hxy⟩
  have hs : s.Nonempty := card_pos.1 (zero_lt_one.trans hs1)
  set m := s.min' hs
  have hm : m ∈ s := s.min'_mem hs
  have hs' : (s.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hm]; omega)
  set m' := (s.erase m).min' hs'
  have hm' : m' ∈ s.erase m := (s.erase m).min'_mem hs'
  have hmin' : ∀ z ∈ s.erase m, m' ≤ z := fun z hz ↦ (s.erase m).min'_le z hz
  have hcard_erase : #(s.erase m) < n := by rw [card_erase_of_mem hm, hn]; omega
  rw [booleanCumulant_eq_sub φ a hs1 hs hs']
  change booleanCumulant φ (update a m' (a m * a m')) (s.erase m) -
      φ (a m) * booleanCumulant φ a (s.erase m) = 0
  by_cases hℓeq : ℓ m = ℓ m'
  · obtain ⟨u, hu, v, hv, huv⟩ : ∃ u ∈ s.erase m, ∃ v ∈ s.erase m, ℓ u ≠ ℓ v := by
      obtain ⟨z, hzs, hzm⟩ : ∃ z ∈ s, ℓ z ≠ ℓ m := by
        by_contra! hall
        exact hxy ((hall x hx).trans (hall y hy).symm)
      have hze : z ∈ s.erase m := mem_erase.2 ⟨fun h ↦ hzm (h ▸ rfl), hzs⟩
      exact ⟨m', hm', z, hze, fun hm'z ↦ hzm (hm'z.symm.trans hℓeq.symm)⟩
    have hupd_mem : ∀ z ∈ s.erase m, update a m' (a m * a m') z ∈ I (ℓ z) := by
      intro z hz
      by_cases hzm' : z = m'
      · subst hzm'
        rw [update_self]
        exact mul_mem (hℓeq ▸ ha m hm) (ha m' (erase_subset m s hz))
      · rw [update_of_ne hzm']
        exact ha z (erase_subset m s hz)
    have h1 := ih #(s.erase m) hcard_erase hupd_mem hu hv huv rfl
    have h2 := ih #(s.erase m) hcard_erase (fun z hz ↦ ha z (erase_subset m s hz)) hu hv huv rfl
    rw [h1, h2, mul_zero, sub_zero]
  · rw [booleanCumulant_def, ite_eq_left hs', booleanCumulant_def, ite_eq_left hs',
      mul_sum, sub_eq_zero]
    refine sum_congr rfl fun τ _ ↦ ?_
    have hmom : partitionMoment φ (update a m' (a m * a m')) τ =
        φ (a m) * partitionMoment φ a τ := by
      rw [partitionMoment_def, partitionMoment_def,
        τ.prod_parts_eq_mul_prod_filter_notMem hm',
        τ.prod_parts_eq_mul_prod_filter_notMem hm', ← mul_assoc]
      congr 1
      · set B₀ := τ.part m'
        have hm'B₀ : m' ∈ B₀ := τ.mem_part hm'
        have hB₀_sub : B₀ ⊆ s.erase m := τ.part_subset m'
        have hmin_B₀ : B₀.min' ⟨m', hm'B₀⟩ = m' :=
          le_antisymm (min'_le _ _ hm'B₀) (le_min' _ _ _ fun z hz ↦ hmin' z (hB₀_sub hz))
        have hsort_B₀ : B₀.sort = m' :: (B₀.erase m').sort := by
          conv_lhs => rw [← insert_erase hm'B₀]
          exact sort_insert _ (fun b hb ↦ hmin' b (hB₀_sub (erase_subset m' B₀ hb)))
            (notMem_erase m' B₀)
        have hmap_rest :
            ((B₀.erase m').sort.map (update a m' (a m * a m'))) =
              (B₀.erase m').sort.map a :=
          List.map_congr_left fun z hz ↦
            update_of_ne (mem_erase.1 ((mem_sort _).1 hz)).1 _ _
        have hprod_B₀ :
            (B₀.sort.map (update a m' (a m * a m'))).prod =
              a m * (B₀.sort.map a).prod := by
          rw [hsort_B₀]
          simp only [List.map_cons, List.prod_cons, update_self, hmap_rest, mul_assoc]
        rw [hprod_B₀]
        exact apply_mul_prod_sort_of_isBooleanIndependent h (ha m hm) ⟨m', hm'B₀⟩
          (by rwa [hmin_B₀]) (fun z hz ↦ ha z (erase_subset m s (hB₀_sub hz)))
      · refine prod_congr rfl fun C hC ↦ ?_
        congr 1
        exact congrArg List.prod (List.map_congr_left fun z hz ↦
          update_of_ne (fun hzm' : z = m' ↦ (mem_filter.1 hC).2 (hzm' ▸ (mem_sort _).1 hz)) _ _)
    rw [hmom]
    ring

/-- *Converse mixed-cumulant test for Boolean independence*: if every mixed Boolean cumulant
`booleanCumulant φ a univ` with `a k ∈ I (ℓ k)` and two distinct labels `ℓ k ≠ ℓ k'` vanishes,
then `I` is Boolean independent with respect to `φ`. -/
theorem isBooleanIndependent_of_booleanCumulant_eq_zero {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A}
    (h : ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ I (ℓ k)) →
      ∀ k k', ℓ k ≠ ℓ k' → booleanCumulant φ a univ = 0) :
    IsBooleanIndependent φ I := by
  rw [isBooleanIndependent_iff]
  intro w hne halt hw
  set a : Fin w.length → A := fun k ↦ w[(k : ℕ)].2
  set ℓ : Fin w.length → ι := fun k ↦ w[(k : ℕ)].1
  have hlen : w.length ≠ 0 := by simpa using hne
  have halt' : ((univ : Finset (Fin w.length)).sort.map ℓ).IsChain (· ≠ ·) := by
    rwa [Fin.sort_univ, ← List.ofFn_eq_map, List.ofFn_getElem_eq_map]
  have hsnd : w.map Prod.snd = List.ofFn a := (List.ofFn_getElem_eq_map w Prod.snd).symm
  have hrhs : (w.map fun x ↦ φ x.2).prod = ∏ k : Fin w.length, φ (a k) := by
    rw [← List.ofFn_getElem_eq_map w (fun x ↦ φ x.2), List.prod_ofFn]
  rw [hsnd, hrhs, apply_prod_ofFn_eq_sum_prod_booleanCumulant φ hlen]
  have hbot_mem : (⊥ : Finpartition (univ : Finset (Fin w.length))) ∈
      ({π : Finpartition (univ : Finset (Fin w.length)) | π.IsIntervalPartition} :
        Finset (Finpartition (univ : Finset (Fin w.length)))) :=
    mem_filter.2 ⟨mem_univ _, Finpartition.isIntervalPartition_bot _⟩
  refine (sum_eq_single_of_mem ⊥ hbot_mem fun π hπ hπbot ↦ ?_).trans ?_
  · have hπint : π.IsIntervalPartition := (mem_filter.1 hπ).2
    have hnot_all_one : ¬ ∀ B ∈ π.parts, #B = 1 :=
      mt Finpartition.eq_bot_iff_forall_card_eq_one.2 hπbot
    push Not at hnot_all_one
    obtain ⟨B, hB, hBne1⟩ := hnot_all_one
    have hBne : B.Nonempty := π.nonempty_of_mem_parts hB
    have hBcard : 1 < #B := by
      have := card_pos.2 hBne
      omega
    set m := B.min' hBne
    have hmB : m ∈ B := B.min'_mem hBne
    have hBerase : (B.erase m).Nonempty := card_pos.1 (by rw [card_erase_of_mem hmB]; omega)
    set m' := (B.erase m).min' hBerase
    have hm'erase : m' ∈ B.erase m := (B.erase m).min'_mem hBerase
    have hm'B : m' ∈ B := erase_subset m B hm'erase
    have hmm' : m < m' := lt_of_le_of_ne (B.min'_le m' hm'B) (mem_erase.1 hm'erase).1.symm
    have hadj : ∀ z ∈ (univ : Finset (Fin w.length)), z ≤ m ∨ m' ≤ z := by
      intro z hz
      by_contra! hbet
      have hzB : z ∈ B := (Finpartition.isIntervalPartition_iff π).1 hπint B hB
        m (mem_univ m) z hz m' (mem_univ m') hbet.1.le hbet.2.le hmB hm'B
      exact hbet.2.not_ge ((B.erase m).min'_le z (mem_erase.2 ⟨hbet.1.ne', hzB⟩))
    have hℓ_ne : ℓ m ≠ ℓ m' :=
      isChain_map_sort_iff.1 halt' m (mem_univ m) m' (mem_univ m') hmm' hadj
    refine prod_eq_zero hB ?_
    set e := B.orderEmbOfFin rfl
    obtain ⟨k, hk⟩ : m ∈ Set.range e := by rwa [range_orderEmbOfFin]
    obtain ⟨k', hk'⟩ : m' ∈ Set.range e := by rwa [range_orderEmbOfFin]
    rw [booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin φ a B]
    refine h #B (a ∘ e) (ℓ ∘ e) (fun q ↦ hw _ (List.getElem_mem _)) k k' ?_
    simp only [comp_apply, hk, hk']
    exact hℓ_ne
  · rw [← partitionBooleanCumulant_def, partitionBooleanCumulant_bot]

/-- *Boolean cumulants characterize Boolean independence*: a family `I` of non-unital subalgebras
is Boolean independent with respect to `φ : A →ₗ[R] R` if and only if every mixed Boolean cumulant
vanishes. No normalization `φ 1 = 1` is required. -/
theorem isBooleanIndependent_iff_booleanCumulant_eq_zero {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} :
    IsBooleanIndependent φ I ↔
      ∀ (n : ℕ) (a : Fin n → A) (ℓ : Fin n → ι), (∀ k, a k ∈ I (ℓ k)) →
        ∀ k k', ℓ k ≠ ℓ k' → booleanCumulant φ a univ = 0 :=
  ⟨fun h _ _ _ ha k k' hk ↦
    h.booleanCumulant_eq_zero (fun z _ ↦ ha z) (mem_univ k) (mem_univ k') hk,
    isBooleanIndependent_of_booleanCumulant_eq_zero⟩

/-- *Additivity of Boolean cumulants on Boolean independent families*: if `I` is Boolean
independent with respect to `φ : A →ₗ[R] R` and `a k x ∈ I k` for `k ∈ T` and `x ∈ s`, then
`booleanCumulant φ (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, booleanCumulant φ (a k) s` for nonempty
`s`. -/
theorem IsBooleanIndependent.booleanCumulant_sum {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {T : Finset ι} {a : ι → α → A} (ha : ∀ k ∈ T, ∀ x ∈ s, a k x ∈ I k) (hs : s.Nonempty) :
    booleanCumulant φ (fun x ↦ ∑ k ∈ T, a k x) s = ∑ k ∈ T, booleanCumulant φ (a k) s := by
  classical
  have : Nonempty (Fin #s) := ⟨⟨0, card_pos.2 hs⟩⟩
  simp_rw [booleanCumulant_eq_booleanCumulant_comp_orderEmbOfFin φ _ s,
    ← booleanCumulantMultilinear_apply, comp_def, MultilinearMap.map_sum_finset,
    booleanCumulantMultilinear_apply]
  refine (sum_subset (s₁ := T.image (const (Fin #s))) (fun r hr ↦ ?_)
    fun r hr hr' ↦ ?_).symm.trans (sum_image fun _ _ _ _ hkl ↦ const_injective hkl)
  · obtain ⟨k, hk, rfl⟩ := mem_image.1 hr
    exact Fintype.mem_piFinset.2 fun _ ↦ hk
  · have hr_mem := Fintype.mem_piFinset.1 hr
    obtain ⟨x, y, hxy⟩ : ∃ x y, r x ≠ r y := by
      by_contra! hc
      exact hr' (mem_image.2 ⟨r ⟨0, card_pos.2 hs⟩, hr_mem _, funext fun x ↦ hc _ x⟩)
    exact h.booleanCumulant_eq_zero (ℓ := r)
      (fun x _ ↦ ha _ (hr_mem x) _ (orderEmbOfFin_mem s rfl x)) (mem_univ x) (mem_univ y) hxy

/-- *Additivity of Boolean cumulants on two Boolean independent non-unital subalgebras*: for
`i ≠ j`, `a x ∈ I i`, `b x ∈ I j` on nonempty `s`,
`booleanCumulant φ (fun x ↦ a x + b x) s = booleanCumulant φ a s + booleanCumulant φ b s`. -/
theorem IsBooleanIndependent.booleanCumulant_add {φ : A →ₗ[R] R}
    {I : ι → NonUnitalSubalgebra R A} (h : IsBooleanIndependent φ I)
    {i j : ι} (hij : i ≠ j) {a b : α → A} (ha : ∀ x ∈ s, a x ∈ I i) (hb : ∀ x ∈ s, b x ∈ I j)
    (hs : s.Nonempty) :
    booleanCumulant φ (fun x ↦ a x + b x) s =
      booleanCumulant φ a s + booleanCumulant φ b s := by
  classical
  have hsum := h.booleanCumulant_sum (T := {i, j}) (a := fun k ↦ if k = i then a else b)
    (by simpa [hij.symm] using ⟨ha, hb⟩) hs
  simpa [sum_pair hij, hij.symm] using hsum

/-- *Additivity of Boolean cumulants on Boolean independent elements*: for `c : ι → A` Boolean
independent with respect to `φ` and nonempty `s`,
`booleanCumulant φ (fun _ ↦ ∑ k ∈ T, c k) s = ∑ k ∈ T, booleanCumulant φ (fun _ ↦ c k) s`. -/
theorem IsBooleanIndependentElements.booleanCumulant_sum {φ : A →ₗ[R] R} {c : ι → A}
    (h : IsBooleanIndependentElements φ c) (T : Finset ι) (hs : s.Nonempty) :
    booleanCumulant φ (fun _ ↦ ∑ k ∈ T, c k) s =
      ∑ k ∈ T, booleanCumulant φ (fun _ ↦ c k) s :=
  (isBooleanIndependentElements_iff.1 h).booleanCumulant_sum
    (fun k _ _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c k)) hs

/-- *Additivity of Boolean cumulants on two Boolean independent elements*: for `i ≠ j` and
nonempty `s`,
`booleanCumulant φ (fun _ ↦ c i + c j) s =
  booleanCumulant φ (fun _ ↦ c i) s + booleanCumulant φ (fun _ ↦ c j) s`. -/
theorem IsBooleanIndependentElements.booleanCumulant_add {φ : A →ₗ[R] R} {c : ι → A}
    (h : IsBooleanIndependentElements φ c) {i j : ι} (hij : i ≠ j) (hs : s.Nonempty) :
    booleanCumulant φ (fun _ ↦ c i + c j) s =
      booleanCumulant φ (fun _ ↦ c i) s + booleanCumulant φ (fun _ ↦ c j) s :=
  (isBooleanIndependentElements_iff.1 h).booleanCumulant_add hij
    (fun _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c i))
    (fun _ _ ↦ NonUnitalAlgebra.self_mem_adjoin_singleton R (c j)) hs

end Algebra

end MultilinearAndVanishing

section MultiplicativeFreeCumulant

variable {R A α : Type*} [CommRing R] [Monoid A] [LinearOrder α]

private lemma map_prod_list_of_map_mul {ψ : A → R} (hψ1 : ψ 1 = 1)
    (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) :
    ∀ l : List A, ψ l.prod = (l.map ψ).prod
  | [] => by simp [hψ1]
  | x :: xs => by
    rw [List.prod_cons, hψmul, map_prod_list_of_map_mul hψ1 hψmul xs, List.map_cons,
      List.prod_cons]

/-- *Free cumulant vanishing for multiplicative functionals*: if `ψ : A → R` satisfies `ψ 1 = 1`
and `ψ (x * y) = ψ x * ψ y` for all `x, y : A`, then every free cumulant `freeCumulant ψ a s` of
order `1 < #s` vanishes. -/
theorem freeCumulant_eq_zero_of_map_mul {ψ : A → R} (hψ1 : ψ 1 = 1)
    (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) (a : α → A) {s : Finset α} (hs : 1 < #s) :
    freeCumulant ψ a s = 0 := by
  let c : Finset α → R := fun B ↦ if #B = 1 then ∏ x ∈ B, ψ (a x) else if B = ∅ then 1 else 0
  have hs_ne : s.Nonempty := card_pos.1 (zero_lt_one.trans hs)
  have heq : freeCumulant ψ a s = c s := by
    refine freeCumulant_eq_of_forall_apply_prod_eq_sum_prod ψ a c (fun X _ _ ↦ ?_) hs_ne
    have hbot_term :
        (∑ π : NoncrossingPartition X, ∏ C ∈ π.val.parts, c C) =
          ∏ C ∈ (⊥ : NoncrossingPartition X).val.parts, c C := by
      refine sum_eq_single_of_mem ⊥ (mem_univ _) fun π _ hπbot ↦ ?_
      have hnot : ¬ ∀ C ∈ π.val.parts, #C = 1 :=
        mt (fun h ↦ Subtype.ext (Finpartition.eq_bot_iff_forall_card_eq_one.2 h)) hπbot
      push Not at hnot
      obtain ⟨C, hC, hC1⟩ := hnot
      have hC_ne : C ≠ ∅ := π.val.ne_empty hC
      exact prod_eq_zero hC (by simp [c, hC1, hC_ne])
    have hprod_sort : (X.sort.map (ψ ∘ a)).prod = ∏ x ∈ X, ψ (a x) := by
      rw [← Multiset.prod_coe, ← Multiset.map_coe, sort_eq]
      rfl
    rw [hbot_term, NoncrossingPartition.coe_bot, Finpartition.parts_bot, prod_map,
      map_prod_list_of_map_mul hψ1 hψmul, List.map_map, hprod_sort]
    exact prod_congr rfl fun x _ ↦ by simp [c]
  have hs_ne1 : #s ≠ 1 := hs.ne'
  simpa [c, hs_ne1, hs_ne.ne_empty] using heq

/-- If `ψ : A → R` is multiplicative with `ψ 1 = 1` and every element `a x` (`x ∈ s`) is centered
under `ψ`, then `freeCumulant ψ a B = 0` for every nonempty subset `B ⊆ s`. -/
theorem freeCumulant_eq_zero_of_map_mul_of_apply_eq_zero {ψ : A → R} (hψ1 : ψ 1 = 1)
    (hψmul : ∀ x y, ψ (x * y) = ψ x * ψ y) {a : α → A} {s : Finset α}
    (h0 : ∀ x ∈ s, ψ (a x) = 0) {B : Finset α} (hBs : B ⊆ s) (hB : B.Nonempty) :
    freeCumulant ψ a B = 0 := by
  rcases le_or_gt #B 1 with hle | hgt
  · obtain ⟨x, rfl⟩ := card_eq_one.1 (le_antisymm hle (card_pos.2 hB))
    rw [freeCumulant_singleton]
    exact h0 x (hBs (mem_singleton_self x))
  · exact freeCumulant_eq_zero_of_map_mul hψ1 hψmul a hgt

end MultiplicativeFreeCumulant

end ProbabilityTheory
