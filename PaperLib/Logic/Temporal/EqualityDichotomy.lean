module

public import PaperLib.Logic.Temporal.Operations
public import PaperLib.Logic.Temporal.EndomorphismClassification
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Equality-Language Dichotomy for Permutation-Invariant Temporal Structures

This module proves the equality-language dichotomy of Bodirsky and Kára (2008) unconditionally
under standard Lean axioms: every permutation-invariant temporal structure on `ℚ` admitting neither
a constant endomorphism nor the binary injection `opLl` primitively positively defines disequality
`≠` together with either a ternary relation `T` (`x = y ∨ y = z`, containing `(0,0,1)` and
`(1,0,0)`) or a `4`-ary relation `T` (`x = y ∨ u = v`, containing `(0,0,1,2)` and `(1,2,0,0)`).

## Main results

* `PaperLib.Temporal.isPPDefinable_relNe_of_perm_not_const`: any permutation-invariant temporal
  structure without a constant endomorphism primitively positively defines `≠`.
* `PaperLib.Temporal.equality_dichotomy_not_opLl`: non-Horn equality-language dichotomy.

## References

* M. Bodirsky and J. Kára, "The complexity of equality constraint languages", *Theory of Computing
  Systems* 43(2):136–158, 2008.
-/

public section

namespace PaperLib.Temporal

open FirstOrder FirstOrder.Language PaperLib.ModelTheory PaperLib.UniversalAlgebra

section PermHelpers

private theorem fin2_fun_eq_vec {α : Type*} (f : Fin 2 → α) : f = ![f 0, f 1] := by
  ext j; fin_cases j <;> rfl

private theorem isPolymorphism_perm_of_isPreservedByAllPermutations {L : Language.{0, 0}}
    [L.Structure ℚ] (hperm : IsPreservedByAllPermutations L ℚ)
    (π : ℚ ≃ ℚ) : IsStructurePolymorphism L (fun a : Fin 1 → ℚ => π (a 0)) := by
  obtain ⟨g, hg⟩ := hperm π
  have h1 := isStructurePolymorphism_of_equiv g
  have heq : (fun a : Fin 1 → ℚ => π (a 0)) = (fun a : Fin 1 → ℚ => g (a 0)) := by
    ext a; exact (hg (a 0)).symm
  exact heq ▸ h1

private theorem mem_of_same_eq_kernel {L : Language.{0, 0}} [L.Structure ℚ]
    (hperm : IsPreservedByAllPermutations L ℚ) {k : ℕ} {R : Set (Fin k → ℚ)}
    (hR : IsPPDefinable L ℚ R) {a b : Fin k → ℚ}
    (hker : ∀ i j : Fin k, a i = a j ↔ b i = b j) (ha : a ∈ R) : b ∈ R := by
  classical
  suffices hπ : ∃ π : ℚ ≃ ℚ, ∀ i : Fin k, π (a i) = b i by
    obtain ⟨π, hπ⟩ := hπ
    have hpol := hR.isPolymorphism (by omega : 1 ≤ 1)
      (isPolymorphism_perm_of_isPreservedByAllPermutations hperm π)
    have hres := hpol (fun _ : Fin 1 => a) (fun _ => ha)
    have heq : (fun i : Fin k => π (a i)) = b := funext hπ
    exact heq ▸ hres
  suffices hind : ∀ S : Finset (Fin k), ∃ π : ℚ ≃ ℚ, ∀ i ∈ S, π (a i) = b i by
    obtain ⟨π, hπ⟩ := hind Finset.univ
    exact ⟨π, fun i => hπ i (Finset.mem_univ i)⟩
  intro S
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl ℚ, fun _ h => False.elim (Finset.notMem_empty _ h)⟩
  | @insert i₀ S hi₀ ih =>
    obtain ⟨π, hπ⟩ := ih
    by_cases hprev : ∃ j ∈ S, a j = a i₀
    · obtain ⟨j, hjS, hj⟩ := hprev
      refine ⟨π, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with heq | hiS
      · rw [heq, ← hj, hπ j hjS, (hker j i₀).mp hj]
      · exact hπ i hiS
    · push Not at hprev
      have hne_b : ∀ j ∈ S, b j ≠ b i₀ := fun j hj heq => hprev j hj ((hker j i₀).mpr heq)
      have hne_π : ∀ j ∈ S, π (a j) ≠ π (a i₀) := fun j hj heq =>
        hprev j hj (π.injective heq)
      let τ : ℚ ≃ ℚ := Equiv.swap (π (a i₀)) (b i₀)
      refine ⟨π.trans τ, fun i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with heq | hiS
      · rw [heq]; simp [τ]
      · have h1 : π (a i) ≠ π (a i₀) := hne_π i hiS
        have h2 : π (a i) ≠ b i₀ := by rw [hπ i hiS]; exact hne_b i hiS
        change Equiv.swap (π (a i₀)) (b i₀) (π (a i)) = b i
        rw [Equiv.swap_apply_of_ne_of_ne h1 h2, hπ i hiS]

private theorem isPPDefinable_rel_fin {L : Language.{0, 0}} [L.Structure ℚ]
    {k : ℕ} (r : L.Relations k) :
    IsPPDefinable L ℚ {x : Fin k → ℚ | Structure.RelMap r x} :=
  IsPPDefinable.rel r (fun i => i)

private theorem isPPDefinable_conj_list {L : Language.{0, 0}} [L.Structure ℚ]
    {V α : Type*} (xs : List α) (P : α → Set (V → ℚ))
    (hP : ∀ x ∈ xs, IsPPDefinable L ℚ (P x)) :
    IsPPDefinable L ℚ {w : V → ℚ | ∀ x ∈ xs, w ∈ P x} := by
  induction xs with
  | nil =>
    have heq : {w : V → ℚ | ∀ x ∈ ([] : List α), w ∈ P x} = Set.univ := by ext; simp
    exact heq ▸ IsPPDefinable.univ
  | cons a xs ih =>
    have h1 := hP a List.mem_cons_self
    have h2 := ih (fun x hx => hP x (List.mem_cons_of_mem a hx))
    have heq : {w : V → ℚ | ∀ x ∈ a :: xs, w ∈ P x} =
        P a ∩ {w : V → ℚ | ∀ x ∈ xs, w ∈ P x} := by
      ext w; simp
    exact heq ▸ h1.inter h2

private theorem isPPDefinable_relabel {L : Language.{0, 0}} [L.Structure ℚ]
    {V W : Type*} {R : Set (V → ℚ)} (hR : IsPPDefinable L ℚ R) (f : V → W) :
    IsPPDefinable L ℚ {w : W → ℚ | w ∘ f ∈ R} :=
  hR.preimage_comp f

private theorem same_eq_001 {x : Fin 3 → ℚ} (h01 : x 0 = x 1) (h12 : x 1 ≠ x 2) :
    ∀ i j : Fin 3, x i = x j ↔ (![(0 : ℚ), 0, 1] : Fin 3 → ℚ) i = ![0, 0, 1] j := by
  have h02 : x 0 ≠ x 2 := h01 ▸ h12
  intro i j; fin_cases i <;> fin_cases j <;>
    first
    | exact iff_of_true rfl rfl | exact iff_of_true h01 rfl | exact iff_of_true h01.symm rfl
    | exact iff_of_false h02 (by norm_num) | exact iff_of_false h02.symm (by norm_num)
    | exact iff_of_false h12 (by norm_num) | exact iff_of_false h12.symm (by norm_num)

private theorem same_eq_100 {x : Fin 3 → ℚ} (h01 : x 0 ≠ x 1) (h12 : x 1 = x 2) :
    ∀ i j : Fin 3, x i = x j ↔ (![(1 : ℚ), 0, 0] : Fin 3 → ℚ) i = ![1, 0, 0] j := by
  have h02 : x 0 ≠ x 2 := h12 ▸ h01
  intro i j; fin_cases i <;> fin_cases j <;>
    first
    | exact iff_of_true rfl rfl | exact iff_of_true h12 rfl | exact iff_of_true h12.symm rfl
    | exact iff_of_false h01 (by norm_num) | exact iff_of_false h01.symm (by norm_num)
    | exact iff_of_false h02 (by norm_num) | exact iff_of_false h02.symm (by norm_num)

private theorem same_eq_0001 {x : Fin 4 → ℚ} (h01 : x 0 = x 1) (h02 : x 0 = x 2)
    (h23 : x 2 ≠ x 3) :
    ∀ i j : Fin 4, x i = x j ↔ (![(0 : ℚ), 0, 0, 1] : Fin 4 → ℚ) i = ![0, 0, 0, 1] j := by
  have h12 : x 1 = x 2 := h01.symm.trans h02
  have h03 : x 0 ≠ x 3 := h02.symm ▸ h23
  have h13 : x 1 ≠ x 3 := h12.symm ▸ h23
  intro i j; fin_cases i <;> fin_cases j <;>
    first
    | exact iff_of_true rfl rfl | exact iff_of_true h01 rfl | exact iff_of_true h01.symm rfl
    | exact iff_of_true h02 rfl | exact iff_of_true h02.symm rfl | exact iff_of_true h12 rfl
    | exact iff_of_true h12.symm rfl | exact iff_of_false h03 (by norm_num)
    | exact iff_of_false h03.symm (by norm_num) | exact iff_of_false h13 (by norm_num)
    | exact iff_of_false h13.symm (by norm_num) | exact iff_of_false h23 (by norm_num)
    | exact iff_of_false h23.symm (by norm_num)

private theorem same_eq_1200 {x : Fin 4 → ℚ} (h01 : x 0 ≠ x 1) (h23 : x 2 = x 3)
    (h20 : x 2 ≠ x 0) (h21 : x 2 ≠ x 1) :
    ∀ i j : Fin 4, x i = x j ↔ (![(1 : ℚ), 2, 0, 0] : Fin 4 → ℚ) i = ![1, 2, 0, 0] j := by
  have h30 : x 3 ≠ x 0 := h23 ▸ h20
  have h31 : x 3 ≠ x 1 := h23 ▸ h21
  intro i j; fin_cases i <;> fin_cases j <;>
    first
    | exact iff_of_true rfl rfl | exact iff_of_true h23 rfl | exact iff_of_true h23.symm rfl
    | exact iff_of_false h01 (by norm_num) | exact iff_of_false h01.symm (by norm_num)
    | exact iff_of_false h20 (by norm_num) | exact iff_of_false h20.symm (by norm_num)
    | exact iff_of_false h21 (by norm_num) | exact iff_of_false h21.symm (by norm_num)
    | exact iff_of_false h30 (by norm_num) | exact iff_of_false h30.symm (by norm_num)
    | exact iff_of_false h31 (by norm_num) | exact iff_of_false h31.symm (by norm_num)

private theorem same_eq_0012 {x : Fin 4 → ℚ} (h01 : x 0 = x 1) (h23 : x 2 ≠ x 3)
    (h02 : x 0 ≠ x 2) (h03 : x 0 ≠ x 3) :
    ∀ i j : Fin 4, x i = x j ↔ (![(0 : ℚ), 0, 1, 2] : Fin 4 → ℚ) i = ![0, 0, 1, 2] j := by
  have h12 : x 1 ≠ x 2 := h01 ▸ h02
  have h13 : x 1 ≠ x 3 := h01 ▸ h03
  intro i j; fin_cases i <;> fin_cases j <;>
    first
    | exact iff_of_true rfl rfl | exact iff_of_true h01 rfl | exact iff_of_true h01.symm rfl
    | exact iff_of_false h23 (by norm_num) | exact iff_of_false h23.symm (by norm_num)
    | exact iff_of_false h02 (by norm_num) | exact iff_of_false h02.symm (by norm_num)
    | exact iff_of_false h03 (by norm_num) | exact iff_of_false h03.symm (by norm_num)
    | exact iff_of_false h12 (by norm_num) | exact iff_of_false h12.symm (by norm_num)
    | exact iff_of_false h13 (by norm_num) | exact iff_of_false h13.symm (by norm_num)

end PermHelpers

section EqualityDichotomy

/-- Any permutation-invariant temporal structure without a constant endomorphism primitively
positively defines disequality `≠`. -/
theorem isPPDefinable_relNe_of_perm_not_const {L : Language.{0, 0}}
    [L.IsRelational] [L.Structure ℚ]
    (hperm : IsPreservedByAllPermutations L ℚ)
    (hconst : ¬HasConstantEndomorphism L ℚ) :
    IsPPDefinable L ℚ relNe := by
  classical
  have hnot0 : ¬IsStructurePolymorphism L (fun _ : Fin 1 → ℚ => (0 : ℚ)) :=
    fun h => hconst ⟨0, h⟩
  simp only [isStructurePolymorphism_iff_forall_rel, IsPolymorphism] at hnot0
  push Not at hnot0
  obtain ⟨k, r, rows, hrows, hnot_const⟩ := hnot0
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hR_pp : IsPPDefinable L ℚ R := isPPDefinable_rel_fin r
  have ht0_mem : rows 0 ∈ R := hrows 0
  have hR_ne : ∃ n : ℕ, ∃ t ∈ R, (Finset.univ.image t).card = n :=
    ⟨(Finset.univ.image (rows 0)).card, rows 0, ht0_mem, rfl⟩
  let m := Nat.find hR_ne
  obtain ⟨t, htR, htm⟩ := Nat.find_spec hR_ne
  have hm_min : ∀ z ∈ R, m ≤ (Finset.univ.image z).card := fun z hz =>
    Nat.find_min' hR_ne ⟨z, hz, rfl⟩
  have hm_ge2 : 2 ≤ m := by
    by_contra hlt
    have hle1 : (Finset.univ.image t).card ≤ 1 := by omega
    have hconst_t : ∀ i j : Fin k, t i = t j := fun i j =>
      Finset.card_le_one.mp hle1 (t i) (Finset.mem_image_of_mem t (Finset.mem_univ i))
        (t j) (Finset.mem_image_of_mem t (Finset.mem_univ j))
    have hzero : (fun _ : Fin k => (0 : ℚ)) ∈ R :=
      mem_of_same_eq_kernel hperm hR_pp
        (fun i j => iff_of_true (hconst_t i j) rfl) htR
    exact hnot_const hzero
  have hex_ne : ∃ i₀ j₀ : Fin k, t i₀ ≠ t j₀ := by
    by_contra hall; push Not at hall
    have hle1 : (Finset.univ.image t).card ≤ 1 :=
      Finset.card_le_one.mpr fun a ha b hb => by
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp ha
        obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hb
        exact hall i j
    omega
  obtain ⟨i₀, j₀, hij₀⟩ := hex_ne
  let eqPairs : List (Fin k × Fin k) :=
    (Finset.univ.filter fun p : Fin k × Fin k => t p.1 = t p.2).toList
  let Body : Set (Fin 2 ⊕ Fin k → ℚ) :=
    {w | w ∘ Sum.inr ∈ R ∧ w (Sum.inr i₀) = w (Sum.inl 0) ∧ w (Sum.inr j₀) = w (Sum.inl 1) ∧
      ∀ p ∈ eqPairs, w (Sum.inr p.1) = w (Sum.inr p.2)}
  have hBody_pp : IsPPDefinable L ℚ Body := by
    have h1 : IsPPDefinable L ℚ {w : Fin 2 ⊕ Fin k → ℚ | w ∘ Sum.inr ∈ R} :=
      isPPDefinable_relabel hR_pp Sum.inr
    have h2 : IsPPDefinable L ℚ {w : Fin 2 ⊕ Fin k → ℚ | w (Sum.inr i₀) = w (Sum.inl 0)} :=
      IsPPDefinable.varEq (Sum.inr i₀) (Sum.inl 0)
    have h3 : IsPPDefinable L ℚ {w : Fin 2 ⊕ Fin k → ℚ | w (Sum.inr j₀) = w (Sum.inl 1)} :=
      IsPPDefinable.varEq (Sum.inr j₀) (Sum.inl 1)
    have h4 : IsPPDefinable L ℚ
        {w : Fin 2 ⊕ Fin k → ℚ | ∀ p ∈ eqPairs, w (Sum.inr p.1) = w (Sum.inr p.2)} :=
      isPPDefinable_conj_list eqPairs _ fun p _ =>
        IsPPDefinable.varEq (Sum.inr p.1) (Sum.inr p.2)
    exact h1.inter (h2.inter (h3.inter h4))
  let Q : Set (Fin 2 → ℚ) := {u | ∃ z : Fin k → ℚ, Sum.elim u z ∈ Body}
  have hQ_pp : IsPPDefinable L ℚ Q := IsPPDefinable.exists_fin hBody_pp
  have hQ_eq : Q = relNe := by
    ext u
    constructor
    · rintro ⟨z, hzR, hz0, hz1, hzeq⟩
      change u 0 ≠ u 1
      intro hu01
      have hzij : z i₀ = z j₀ := by
        have h0 : z i₀ = u 0 := hz0
        have h1 : z j₀ = u 1 := hz1
        exact h0.trans (hu01.trans h1.symm)
      -- Define a map `g : Finset.univ.image t → Finset.univ.image z` that is surjective and
      -- merges `t i₀ ≠ t j₀`, contradicting minimality of `m`.
      have hsub_ker : ∀ p q : Fin k, t p = t q → z p = z q := fun p q hpq =>
        hzeq (p, q) (Finset.mem_toList.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩))
      let S_lt : Finset ℚ := (Finset.univ.image t).erase (t j₀)
      have hcard_lt : S_lt.card < (Finset.univ.image t).card :=
        Finset.card_erase_lt_of_mem (Finset.mem_image_of_mem t (Finset.mem_univ j₀))
      have hcard_le : (Finset.univ.image z).card ≤ S_lt.card := by
        let f : ℚ → ℚ := fun q =>
          if h : ∃ p : Fin k, t p = q then z (Classical.choose h) else 0
        have hsub : Finset.univ.image z ⊆ S_lt.image f := by
          intro y hy
          obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hy
          by_cases hpj : t p = t j₀
          · refine Finset.mem_image.mpr ⟨t i₀, Finset.mem_erase.mpr
              ⟨hij₀, Finset.mem_image_of_mem t (Finset.mem_univ i₀)⟩, ?_⟩
            have hex : ∃ q : Fin k, t q = t i₀ := ⟨i₀, rfl⟩
            simp only [f, hex, ↓reduceDIte]
            have hch := Classical.choose_spec hex
            rw [hsub_ker _ i₀ hch, hzij, hsub_ker j₀ p hpj.symm]
          · refine Finset.mem_image.mpr ⟨t p, Finset.mem_erase.mpr
              ⟨hpj, Finset.mem_image_of_mem t (Finset.mem_univ p)⟩, ?_⟩
            have hex : ∃ q : Fin k, t q = t p := ⟨p, rfl⟩
            simp only [f, hex, ↓reduceDIte]
            exact hsub_ker _ p (Classical.choose_spec hex)
        exact (Finset.card_le_card hsub).trans Finset.card_image_le
      have hmin := hm_min z hzR
      omega
    · intro hu
      have ht_in : ![t i₀, t j₀] ∈ Q := by
        refine ⟨t, htR, rfl, rfl, fun p hp => ?_⟩
        exact (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2
      exact mem_of_same_eq_kernel hperm hQ_pp (fun a b => by
        fin_cases a <;> fin_cases b
        · exact iff_of_true rfl rfl
        · exact iff_of_false hij₀ hu
        · exact iff_of_false hij₀.symm hu.symm
        · exact iff_of_true rfl rfl) ht_in
  exact hQ_eq ▸ hQ_pp

private theorem perm_t3_or_t4_of_p4 {L : Language.{0, 0}} [L.Structure ℚ]
    (hperm : IsPreservedByAllPermutations L ℚ)
    (hne_pp : IsPPDefinable L ℚ relNe)
    {P : Set (Fin 4 → ℚ)} (hP_pp : IsPPDefinable L ℚ P)
    (hP_imp : ∀ w ∈ P, w 0 = w 1 ∨ w 2 = w 3)
    {α β : Fin 4 → ℚ} (hα : α ∈ P) (hβ : β ∈ P)
    (hα01 : α 0 = α 1) (hα23 : α 2 ≠ α 3)
    (hβ01 : β 0 ≠ β 1) (hβ23 : β 2 = β 3) :
    (∃ T : Set (Fin 3 → ℚ), IsPPDefinable L ℚ T ∧
        ![(0 : ℚ), 0, 1] ∈ T ∧ ![(1 : ℚ), 0, 0] ∈ T ∧
        ∀ x ∈ T, x 0 = x 1 ∨ x 1 = x 2) ∨
      (∃ T : Set (Fin 4 → ℚ), IsPPDefinable L ℚ T ∧
        ![(0 : ℚ), 0, 1, 2] ∈ T ∧ ![(1 : ℚ), 2, 0, 0] ∈ T ∧
        ∀ x ∈ T, x 0 = x 1 ∨ x 2 = x 3) := by
  -- Helper: from a pair (i ∈ {0,1}, j ∈ {2,3}) shared equal by both α and β, project to T₃.
  have mk_t3 : ∀ (f : Fin 4 → Fin 3),
      (∀ w : Fin 3 → ℚ, (w ∘ f) 0 = (w ∘ f) 1 → w 0 = w 1) →
      (∀ w : Fin 3 → ℚ, (w ∘ f) 2 = (w ∘ f) 3 → w 1 = w 2) →
      (∃ a3 : Fin 3 → ℚ, a3 ∘ f = α ∧ a3 0 = a3 1 ∧ a3 1 ≠ a3 2) →
      (∃ b3 : Fin 3 → ℚ, b3 ∘ f = β ∧ b3 0 ≠ b3 1 ∧ b3 1 = b3 2) →
      ∃ T : Set (Fin 3 → ℚ), IsPPDefinable L ℚ T ∧
        ![(0 : ℚ), 0, 1] ∈ T ∧ ![(1 : ℚ), 0, 0] ∈ T ∧
        ∀ x ∈ T, x 0 = x 1 ∨ x 1 = x 2 := by
    intro f hf01 hf23 ⟨a3, ha3, ha3_01, ha3_12⟩ ⟨b3, hb3, hb3_01, hb3_12⟩
    let T : Set (Fin 3 → ℚ) := {w | w ∘ f ∈ P}
    have hT_pp : IsPPDefinable L ℚ T := isPPDefinable_relabel hP_pp f
    have ha3_mem : a3 ∈ T := by change a3 ∘ f ∈ P; rw [ha3]; exact hα
    have hb3_mem : b3 ∈ T := by change b3 ∘ f ∈ P; rw [hb3]; exact hβ
    have h001 : ![(0 : ℚ), 0, 1] ∈ T :=
      mem_of_same_eq_kernel hperm hT_pp (same_eq_001 ha3_01 ha3_12) ha3_mem
    have h100 : ![(1 : ℚ), 0, 0] ∈ T :=
      mem_of_same_eq_kernel hperm hT_pp (same_eq_100 hb3_01 hb3_12) hb3_mem
    exact ⟨T, hT_pp, h001, h100, fun x hx =>
      (hP_imp (x ∘ f) hx).imp (hf01 x) (hf23 x)⟩
  -- Helper: from `Q ⊆ (x=y ∨ u=v)` containing `(0,0,0,1)` and `(1,2,0,0)`, normalize to T₄.
  have mk_t4_from_asym : ∀ (Q : Set (Fin 4 → ℚ)), IsPPDefinable L ℚ Q →
      (∀ w ∈ Q, w 0 = w 1 ∨ w 2 = w 3) →
      ![(0 : ℚ), 0, 0, 1] ∈ Q → ![(1 : ℚ), 2, 0, 0] ∈ Q →
      ∃ T : Set (Fin 4 → ℚ), IsPPDefinable L ℚ T ∧
        ![(0 : ℚ), 0, 1, 2] ∈ T ∧ ![(1 : ℚ), 2, 0, 0] ∈ T ∧
        ∀ x ∈ T, x 0 = x 1 ∨ x 2 = x 3 := by
    intro Q hQ_pp hQ_imp hQ_a hQ_b
    let Body : Set (Fin 4 ⊕ Fin 3 → ℚ) :=
      {w | ![w (Sum.inl 0), w (Sum.inl 1), w (Sum.inr 0), w (Sum.inr 1)] ∈ Q ∧
        ![w (Sum.inr 1), w (Sum.inr 2), w (Sum.inl 2), w (Sum.inl 3)] ∈ Q ∧
        ![w (Sum.inr 0), w (Sum.inr 2)] ∈ relNe}
    have hBody_pp : IsPPDefinable L ℚ Body := by
      have h1 : IsPPDefinable L ℚ {w : Fin 4 ⊕ Fin 3 → ℚ |
          w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] ∈ Q} :=
        isPPDefinable_relabel hQ_pp ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]
      have h2 : IsPPDefinable L ℚ {w : Fin 4 ⊕ Fin 3 → ℚ |
          w ∘ ![Sum.inr 1, Sum.inr 2, Sum.inl 2, Sum.inl 3] ∈ Q} :=
        isPPDefinable_relabel hQ_pp ![Sum.inr 1, Sum.inr 2, Sum.inl 2, Sum.inl 3]
      have h3 : IsPPDefinable L ℚ {w : Fin 4 ⊕ Fin 3 → ℚ |
          w ∘ ![Sum.inr 0, Sum.inr 2] ∈ relNe} :=
        isPPDefinable_relabel hne_pp ![Sum.inr 0, Sum.inr 2]
      have heq : Body = {w | w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1] ∈ Q} ∩
          ({w | w ∘ ![Sum.inr 1, Sum.inr 2, Sum.inl 2, Sum.inl 3] ∈ Q} ∩
           {w | w ∘ ![Sum.inr 0, Sum.inr 2] ∈ relNe}) := by
        ext w
        have hf1 : (w ∘ ![Sum.inl 0, Sum.inl 1, Sum.inr 0, Sum.inr 1]) =
            ![w (Sum.inl 0), w (Sum.inl 1), w (Sum.inr 0), w (Sum.inr 1)] := by
          ext i; fin_cases i <;> rfl
        have hf2 : (w ∘ ![Sum.inr 1, Sum.inr 2, Sum.inl 2, Sum.inl 3]) =
            ![w (Sum.inr 1), w (Sum.inr 2), w (Sum.inl 2), w (Sum.inl 3)] := by
          ext i; fin_cases i <;> rfl
        have hf3 : (w ∘ ![Sum.inr 0, Sum.inr 2]) = ![w (Sum.inr 0), w (Sum.inr 2)] := by
          ext i; fin_cases i <;> rfl
        simp [Body, hf1, hf2, hf3]
      exact heq ▸ h1.inter (h2.inter h3)
    let T : Set (Fin 4 → ℚ) := {u | ∃ z : Fin 3 → ℚ, Sum.elim u z ∈ Body}
    have hT_pp : IsPPDefinable L ℚ T := IsPPDefinable.exists_fin hBody_pp
    refine ⟨T, hT_pp, ?_, ?_, ?_⟩
    · refine ⟨![(0 : ℚ), 1, 1], hQ_a, ?_, by change (0 : ℚ) ≠ 1; norm_num⟩
      exact mem_of_same_eq_kernel hperm hQ_pp (fun i j => by
        fin_cases i <;> fin_cases j <;> norm_num) hQ_a
    · refine ⟨![(3 : ℚ), 3, 4], ?_, ?_, by change (3 : ℚ) ≠ 4; norm_num⟩
      · exact mem_of_same_eq_kernel hperm hQ_pp (fun i j => by
          fin_cases i <;> fin_cases j <;> norm_num) hQ_b
      · exact mem_of_same_eq_kernel hperm hQ_pp (fun i j => by
          fin_cases i <;> fin_cases j <;> norm_num) hQ_b
    · rintro u ⟨z, hq1, hq2, hne02⟩
      by_contra hnot
      push Not at hnot
      have h01 := (hQ_imp _ hq1).resolve_left hnot.1
      have h12 := (hQ_imp _ hq2).resolve_right hnot.2
      exact hne02 (h01.trans h12)
  -- Check whether `α` has an overlap `{0,1} ∩ {2,3}` and whether `β` does.
  by_cases ha_ov : α 0 = α 2 ∨ α 0 = α 3
  · by_cases hb_ov : β 2 = β 0 ∨ β 2 = β 1
    · left
      rcases ha_ov with ha02 | ha03 <;> rcases hb_ov with hb20 | hb21
      · exact mk_t3 ![1, 0, 1, 2] (fun _ h => h.symm) (fun _ h => h)
          ⟨![α 1, α 0, α 3], by
            ext i; fin_cases i <;> first | exact ha02 | rfl,
            hα01.symm, ha02 ▸ hα23⟩
          ⟨![β 1, β 0, β 3], by
            ext i; fin_cases i <;> first | exact hb20.symm | rfl,
            hβ01.symm, hb20.symm.trans hβ23⟩
      · exact mk_t3 ![0, 1, 1, 2] (fun _ h => h) (fun _ h => h)
          ⟨![α 0, α 1, α 3], by
            ext i; fin_cases i <;> first | exact hα01.symm.trans ha02 | rfl,
            hα01, (hα01.symm.trans ha02) ▸ hα23⟩
          ⟨![β 0, β 1, β 3], by
            ext i; fin_cases i <;> first | exact hb21.symm | rfl,
            hβ01, hb21.symm.trans hβ23⟩
      · exact mk_t3 ![1, 0, 2, 1] (fun _ h => h.symm) (fun _ h => h.symm)
          ⟨![α 1, α 0, α 2], by
            ext i; fin_cases i <;> first | exact ha03 | rfl,
            hα01.symm, (ha03 ▸ hα23).symm⟩
          ⟨![β 1, β 0, β 2], by
            ext i; fin_cases i <;> first | exact hb20.symm.trans hβ23 | rfl,
            hβ01.symm, hb20.symm⟩
      · exact mk_t3 ![0, 1, 2, 1] (fun _ h => h) (fun _ h => h.symm)
          ⟨![α 0, α 1, α 2], by
            ext i; fin_cases i <;> first | exact hα01.symm.trans ha03 | rfl,
            hα01, ((hα01.symm.trans ha03) ▸ hα23).symm⟩
          ⟨![β 0, β 1, β 2], by
            ext i; fin_cases i <;> first | exact hb21.symm.trans hβ23 | rfl,
            hβ01, hb21.symm⟩
    · right
      push Not at hb_ov
      rcases ha_ov with ha02 | ha03
      · refine mk_t4_from_asym P hP_pp hP_imp
          (mem_of_same_eq_kernel hperm hP_pp (same_eq_0001 hα01 ha02 hα23) hα)
          (mem_of_same_eq_kernel hperm hP_pp (same_eq_1200 hβ01 hβ23 hb_ov.1 hb_ov.2) hβ)
      · let Q : Set (Fin 4 → ℚ) := {w | w ∘ ![0, 1, 3, 2] ∈ P}
        have hQ_pp : IsPPDefinable L ℚ Q := isPPDefinable_relabel hP_pp ![0, 1, 3, 2]
        have hQ_imp : ∀ w ∈ Q, w 0 = w 1 ∨ w 2 = w 3 := fun w hw =>
          (hP_imp _ hw).imp id Eq.symm
        have haQ : ![α 0, α 1, α 3, α 2] ∈ Q := by
          change (![α 0, α 1, α 3, α 2] ∘ ![0, 1, 3, 2]) ∈ P
          have : (![α 0, α 1, α 3, α 2] ∘ ![0, 1, 3, 2]) = α := by ext i; fin_cases i <;> rfl
          rw [this]; exact hα
        have hbQ : ![β 0, β 1, β 3, β 2] ∈ Q := by
          change (![β 0, β 1, β 3, β 2] ∘ ![0, 1, 3, 2]) ∈ P
          have : (![β 0, β 1, β 3, β 2] ∘ ![0, 1, 3, 2]) = β := by ext i; fin_cases i <;> rfl
          rw [this]; exact hβ
        refine mk_t4_from_asym Q hQ_pp hQ_imp
          (mem_of_same_eq_kernel hperm hQ_pp
            (same_eq_0001 (x := ![α 0, α 1, α 3, α 2]) hα01 ha03 hα23.symm) haQ)
          (mem_of_same_eq_kernel hperm hQ_pp
            (same_eq_1200 (x := ![β 0, β 1, β 3, β 2]) hβ01 hβ23.symm
              (hβ23 ▸ hb_ov.1) (hβ23 ▸ hb_ov.2)) hbQ)
  · push Not at ha_ov
    by_cases hb_ov : β 2 = β 0 ∨ β 2 = β 1
    · right
      let Q1 : Set (Fin 4 → ℚ) := {w | w ∘ ![2, 3, 0, 1] ∈ P}
      have hQ1_pp : IsPPDefinable L ℚ Q1 := isPPDefinable_relabel hP_pp ![2, 3, 0, 1]
      have hQ1_imp : ∀ w ∈ Q1, w 0 = w 1 ∨ w 2 = w 3 := fun w hw => (hP_imp _ hw).symm
      have haQ1 : ![α 2, α 3, α 0, α 1] ∈ Q1 := by
        change (![α 2, α 3, α 0, α 1] ∘ ![2, 3, 0, 1]) ∈ P
        have : (![α 2, α 3, α 0, α 1] ∘ ![2, 3, 0, 1]) = α := by ext i; fin_cases i <;> rfl
        rw [this]; exact hα
      have hbQ1 : ![β 2, β 3, β 0, β 1] ∈ Q1 := by
        change (![β 2, β 3, β 0, β 1] ∘ ![2, 3, 0, 1]) ∈ P
        have : (![β 2, β 3, β 0, β 1] ∘ ![2, 3, 0, 1]) = β := by ext i; fin_cases i <;> rfl
        rw [this]; exact hβ
      rcases hb_ov with hb20 | hb21
      · refine mk_t4_from_asym Q1 hQ1_pp hQ1_imp
          (mem_of_same_eq_kernel hperm hQ1_pp
            (same_eq_0001 (x := ![β 2, β 3, β 0, β 1]) hβ23 hb20 hβ01) hbQ1)
          (mem_of_same_eq_kernel hperm hQ1_pp
            (same_eq_1200 (x := ![α 2, α 3, α 0, α 1]) hα23 hα01 ha_ov.1 ha_ov.2) haQ1)
      · let Q2 : Set (Fin 4 → ℚ) := {w | w ∘ ![0, 1, 3, 2] ∈ Q1}
        have hQ2_pp : IsPPDefinable L ℚ Q2 := isPPDefinable_relabel hQ1_pp ![0, 1, 3, 2]
        have hQ2_imp : ∀ w ∈ Q2, w 0 = w 1 ∨ w 2 = w 3 := fun w hw => (hQ1_imp _ hw).imp id Eq.symm
        have haQ2 : ![α 2, α 3, α 1, α 0] ∈ Q2 := by
          change (![α 2, α 3, α 1, α 0] ∘ ![0, 1, 3, 2]) ∈ Q1
          have : (![α 2, α 3, α 1, α 0] ∘ ![0, 1, 3, 2]) = ![α 2, α 3, α 0, α 1] := by
            ext i; fin_cases i <;> rfl
          rw [this]; exact haQ1
        have hbQ2 : ![β 2, β 3, β 1, β 0] ∈ Q2 := by
          change (![β 2, β 3, β 1, β 0] ∘ ![0, 1, 3, 2]) ∈ Q1
          have : (![β 2, β 3, β 1, β 0] ∘ ![0, 1, 3, 2]) = ![β 2, β 3, β 0, β 1] := by
            ext i; fin_cases i <;> rfl
          rw [this]; exact hbQ1
        refine mk_t4_from_asym Q2 hQ2_pp hQ2_imp
          (mem_of_same_eq_kernel hperm hQ2_pp
            (same_eq_0001 (x := ![β 2, β 3, β 1, β 0]) hβ23 hb21 hβ01.symm) hbQ2)
          (mem_of_same_eq_kernel hperm hQ2_pp
            (same_eq_1200 (x := ![α 2, α 3, α 1, α 0]) hα23 hα01.symm
              (hα01 ▸ ha_ov.1) (hα01 ▸ ha_ov.2)) haQ2)
    · right
      push Not at hb_ov
      exact ⟨P, hP_pp,
        mem_of_same_eq_kernel hperm hP_pp (same_eq_0012 hα01 hα23 ha_ov.1 ha_ov.2) hα,
        mem_of_same_eq_kernel hperm hP_pp (same_eq_1200 hβ01 hβ23 hb_ov.1 hb_ov.2) hβ,
        hP_imp⟩

/-- **Equality-language dichotomy (Bodirsky–Kára 2008).** Every permutation-invariant temporal
structure without a constant endomorphism and without `opLl` primitively positively defines `≠`
together with either a ternary $T_3^{\mathrm{eq}}$ (`x = y ∨ y = z`) or a $4$-ary
$T_4^{\mathrm{eq}}$ (`x = y ∨ u = v`) witnessing non-Horn behavior. -/
theorem equality_dichotomy_not_opLl {L : Language.{0, 0}} [L.IsRelational] [L.Structure ℚ]
    (hperm : IsPreservedByAllPermutations L ℚ)
    (hconst : ¬HasConstantEndomorphism L ℚ)
    (hll : ¬IsStructurePolymorphism L opLl) :
    IsPPDefinable L ℚ relNe ∧
      ((∃ T : Set (Fin 3 → ℚ), IsPPDefinable L ℚ T ∧
          ![(0 : ℚ), 0, 1] ∈ T ∧ ![(1 : ℚ), 0, 0] ∈ T ∧
          ∀ x ∈ T, x 0 = x 1 ∨ x 1 = x 2) ∨
       (∃ T : Set (Fin 4 → ℚ), IsPPDefinable L ℚ T ∧
          ![(0 : ℚ), 0, 1, 2] ∈ T ∧ ![(1 : ℚ), 2, 0, 0] ∈ T ∧
          ∀ x ∈ T, x 0 = x 1 ∨ x 2 = x 3)) := by
  classical
  have hne_pp := isPPDefinable_relNe_of_perm_not_const hperm hconst
  refine ⟨hne_pp, ?_⟩
  simp only [isStructurePolymorphism_iff_forall_rel, IsPolymorphism] at hll
  push Not at hll
  obtain ⟨k, r, rows, hrows, hnot_ll⟩ := hll
  let R : Set (Fin k → ℚ) := {x | Structure.RelMap r x}
  have hR_pp : IsPPDefinable L ℚ R := isPPDefinable_rel_fin r
  let a : Fin k → ℚ := rows 0
  let b : Fin k → ℚ := rows 1
  have haR : a ∈ R := hrows 0
  have hbR : b ∈ R := hrows 1
  let c : Fin k → ℚ := fun i => opLl (fun j => rows j i)
  have hc_not : c ∉ R := hnot_ll
  have hker_c : ∀ p q : Fin k, c p = c q ↔ a p = a q ∧ b p = b q := fun p q => by
    constructor
    · intro h
      have hinj := injective_opLl h
      exact ⟨congrFun hinj 0, congrFun hinj 1⟩
    · rintro ⟨h1, h2⟩
      exact congrArg opLl (funext fun j => by fin_cases j <;> assumption)
  let eqBoth : List (Fin k × Fin k) :=
    (Finset.univ.filter fun p : Fin k × Fin k => a p.1 = a p.2 ∧ b p.1 = b p.2).toList
  let neBoth : List (Fin k × Fin k) :=
    (Finset.univ.filter fun p : Fin k × Fin k => a p.1 ≠ a p.2 ∧ b p.1 ≠ b p.2).toList
  let R0 : Set (Fin k → ℚ) :=
    {z | z ∈ R ∧ (∀ p ∈ eqBoth, z p.1 = z p.2) ∧ (∀ p ∈ neBoth, ![z p.1, z p.2] ∈ relNe)}
  have hR0_pp : IsPPDefinable L ℚ R0 := by
    have h1 : IsPPDefinable L ℚ {z : Fin k → ℚ | ∀ p ∈ eqBoth, z p.1 = z p.2} :=
      isPPDefinable_conj_list eqBoth _ fun p _ => IsPPDefinable.varEq p.1 p.2
    have h2 : IsPPDefinable L ℚ {z : Fin k → ℚ | ∀ p ∈ neBoth, ![z p.1, z p.2] ∈ relNe} :=
      isPPDefinable_conj_list neBoth _ fun p _ => by
        have hrel := isPPDefinable_relabel hne_pp ![p.1, p.2]
        have heq : {z : Fin k → ℚ | z ∘ ![p.1, p.2] ∈ relNe} =
            {z : Fin k → ℚ | ![z p.1, z p.2] ∈ relNe} := by
          ext z; have : (z ∘ ![p.1, p.2]) = ![z p.1, z p.2] := by ext i; fin_cases i <;> rfl
          simp [this]
        exact heq ▸ hrel
    exact hR_pp.inter (h1.inter h2)
  have ha0 : a ∈ R0 := ⟨haR, fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.1,
    fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.1⟩
  have hb0 : b ∈ R0 := ⟨hbR, fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.2,
    fun p hp => (Finset.mem_filter.mp (Finset.mem_toList.mp hp)).2.2⟩
  let S_all : Finset (Fin k × Fin k) :=
    Finset.univ.filter fun p => (a p.1 = a p.2 ∧ b p.1 ≠ b p.2) ∨ (a p.1 ≠ a p.2 ∧ b p.1 = b p.2)
  have hS_cov : ∀ z ∈ R0, ∃ e ∈ S_all, z e.1 = z e.2 := by
    intro z ⟨hzR, hzeq, hzne⟩
    by_contra hall; push Not at hall
    apply hc_not
    refine mem_of_same_eq_kernel hperm hR_pp (fun p q => ?_) hzR
    rw [hker_c p q]
    constructor
    · intro hpq
      by_cases ha_eq : a p = a q <;> by_cases hb_eq : b p = b q
      · exact ⟨ha_eq, hb_eq⟩
      · exact absurd hpq (hall (p, q) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inl ⟨ha_eq, hb_eq⟩⟩))
      · exact absurd hpq (hall (p, q) (Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, Or.inr ⟨ha_eq, hb_eq⟩⟩))
      · exact absurd hpq (hzne (p, q) (Finset.mem_toList.mpr
          (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq, hb_eq⟩)))
    · rintro ⟨ha_eq, hb_eq⟩
      exact hzeq (p, q) (Finset.mem_toList.mpr
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha_eq, hb_eq⟩))
  have hex_P : ∃ n : ℕ, ∃ P : Finset (Fin k × Fin k),
      P ⊆ S_all ∧ P.card = n ∧ ∀ z ∈ R0, ∃ e ∈ P, z e.1 = z e.2 :=
    ⟨S_all.card, S_all, Finset.Subset.rfl, rfl, hS_cov⟩
  let mP := Nat.find hex_P
  obtain ⟨P, hPsub, hPcard, hPcov⟩ := Nat.find_spec hex_P
  have hP_ge2 : 2 ≤ P.card := by
    by_contra hlt
    have hle1 : P.card ≤ 1 := by omega
    rcases Finset.card_le_one.mp hle1 |> fun h => P.eq_empty_or_nonempty with rfl | ⟨e, he⟩
    · obtain ⟨e, he, _⟩ := hPcov a ha0; exact Finset.notMem_empty e he
    · have hPe : P = {e} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨he, fun x hx => Finset.card_le_one.mp hle1 x hx e he⟩
      have heS := (Finset.mem_filter.mp (hPsub he)).2
      rcases heS with ⟨_, hbne⟩ | ⟨hane, _⟩
      · obtain ⟨e', he', heq⟩ := hPcov b hb0
        rw [hPe, Finset.mem_singleton] at he'; subst he'; exact hbne heq
      · obtain ⟨e', he', heq⟩ := hPcov a ha0
        rw [hPe, Finset.mem_singleton] at he'; subst he'; exact hane heq
  obtain ⟨e₁, he₁, e₂, he₂, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < P.card)
  have hex_t2 : ∃ t₂ ∈ R0, ∀ e ∈ P.erase e₁, t₂ e.1 ≠ t₂ e.2 := by
    by_contra hall; push Not at hall
    have hlt : (P.erase e₁).card < mP := by
      dsimp only [mP]; rw [← hPcard]; exact Finset.card_erase_lt_of_mem he₁
    exact Nat.find_min hex_P hlt ⟨P.erase e₁, (Finset.erase_subset e₁ P).trans hPsub, rfl, hall⟩
  have hex_t1 : ∃ t₁ ∈ R0, ∀ e ∈ P.erase e₂, t₁ e.1 ≠ t₁ e.2 := by
    by_contra hall; push Not at hall
    have hlt : (P.erase e₂).card < mP := by
      dsimp only [mP]; rw [← hPcard]; exact Finset.card_erase_lt_of_mem he₂
    exact Nat.find_min hex_P hlt ⟨P.erase e₂, (Finset.erase_subset e₂ P).trans hPsub, rfl, hall⟩
  obtain ⟨t₂, ht₂0, ht₂_ne⟩ := hex_t2
  obtain ⟨t₁, ht₁0, ht₁_ne⟩ := hex_t1
  have ht₂_e1 : t₂ e₁.1 = t₂ e₁.2 := by
    obtain ⟨e, heP, heq⟩ := hPcov t₂ ht₂0
    by_cases hee : e = e₁
    · exact hee ▸ heq
    · exact absurd heq (ht₂_ne e (Finset.mem_erase.mpr ⟨hee, heP⟩))
  have ht₂_e2 : t₂ e₂.1 ≠ t₂ e₂.2 := ht₂_ne e₂ (Finset.mem_erase.mpr ⟨hne12.symm, he₂⟩)
  have ht₁_e2 : t₁ e₂.1 = t₁ e₂.2 := by
    obtain ⟨e, heP, heq⟩ := hPcov t₁ ht₁0
    by_cases hee : e = e₂
    · exact hee ▸ heq
    · exact absurd heq (ht₁_ne e (Finset.mem_erase.mpr ⟨hee, heP⟩))
  have ht₁_e1 : t₁ e₁.1 ≠ t₁ e₁.2 := ht₁_ne e₁ (Finset.mem_erase.mpr ⟨hne12, he₁⟩)
  let rest : List (Fin k × Fin k) := ((P.erase e₁).erase e₂).toList
  let R1 : Set (Fin k → ℚ) := {z | z ∈ R0 ∧ ∀ e ∈ rest, ![z e.1, z e.2] ∈ relNe}
  have hR1_pp : IsPPDefinable L ℚ R1 := by
    have h2 : IsPPDefinable L ℚ {z : Fin k → ℚ | ∀ e ∈ rest, ![z e.1, z e.2] ∈ relNe} :=
      isPPDefinable_conj_list rest _ fun e _ => by
        have hrel := isPPDefinable_relabel hne_pp ![e.1, e.2]
        have heq : {z : Fin k → ℚ | z ∘ ![e.1, e.2] ∈ relNe} =
            {z : Fin k → ℚ | ![z e.1, z e.2] ∈ relNe} := by
          ext z; have : (z ∘ ![e.1, e.2]) = ![z e.1, z e.2] := by ext i; fin_cases i <;> rfl
          simp [this]
        exact heq ▸ hrel
    exact hR0_pp.inter h2
  let Body4 : Set (Fin 4 ⊕ Fin k → ℚ) :=
    {w | w ∘ Sum.inr ∈ R1 ∧ w (Sum.inr e₁.1) = w (Sum.inl 0) ∧ w (Sum.inr e₁.2) = w (Sum.inl 1) ∧
      w (Sum.inr e₂.1) = w (Sum.inl 2) ∧ w (Sum.inr e₂.2) = w (Sum.inl 3)}
  have hBody4_pp : IsPPDefinable L ℚ Body4 :=
    (isPPDefinable_relabel hR1_pp Sum.inr).inter
      ((IsPPDefinable.varEq (Sum.inr e₁.1) (Sum.inl 0)).inter
        ((IsPPDefinable.varEq (Sum.inr e₁.2) (Sum.inl 1)).inter
          ((IsPPDefinable.varEq (Sum.inr e₂.1) (Sum.inl 2)).inter
            (IsPPDefinable.varEq (Sum.inr e₂.2) (Sum.inl 3)))))
  let P4 : Set (Fin 4 → ℚ) := {u | ∃ z : Fin k → ℚ, Sum.elim u z ∈ Body4}
  have hP4_pp : IsPPDefinable L ℚ P4 := IsPPDefinable.exists_fin hBody4_pp
  have hP4_imp : ∀ u ∈ P4, u 0 = u 1 ∨ u 2 = u 3 := by
    rintro u ⟨z, ⟨hz0, hzrest⟩, h0, h1, h2, h3⟩
    obtain ⟨e, heP, heq⟩ := hPcov z hz0
    by_cases h1' : e = e₁
    · left; subst h1'; exact h0.symm.trans (heq.trans h1)
    · by_cases h2' : e = e₂
      · right; subst h2'; exact h2.symm.trans (heq.trans h3)
      · exact absurd heq (hzrest e (Finset.mem_toList.mpr
          (Finset.mem_erase.mpr ⟨h2', Finset.mem_erase.mpr ⟨h1', heP⟩⟩)))
  have hα4 : ![t₂ e₁.1, t₂ e₁.2, t₂ e₂.1, t₂ e₂.2] ∈ P4 :=
    ⟨t₂, ⟨ht₂0, fun e he => ht₂_ne e (Finset.mem_of_mem_erase (Finset.mem_toList.mp he))⟩,
      rfl, rfl, rfl, rfl⟩
  have hβ4 : ![t₁ e₁.1, t₁ e₁.2, t₁ e₂.1, t₁ e₂.2] ∈ P4 :=
    ⟨t₁, ⟨ht₁0, fun e he =>
      let ⟨hne2, hmem1⟩ := Finset.mem_erase.mp (Finset.mem_toList.mp he)
      ht₁_ne e (Finset.mem_erase.mpr ⟨hne2, Finset.mem_of_mem_erase hmem1⟩)⟩,
      rfl, rfl, rfl, rfl⟩
  exact perm_t3_or_t4_of_p4 hperm hne_pp hP4_pp hP4_imp hα4 hβ4 ht₂_e1 ht₂_e2 ht₁_e1 ht₁_e2

end EqualityDichotomy

end PaperLib.Temporal
