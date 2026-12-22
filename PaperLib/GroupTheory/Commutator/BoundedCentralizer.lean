module

public import Mathlib.GroupTheory.SpecificGroups.Dihedral

import Mathlib.GroupTheory.IndexNormal
import PaperLib.GroupTheory.Commutator.CommutingProbability
import PaperLib.GroupTheory.QuotientGroup.CentralQuotient
import TauCeti.GroupTheory.Perm.FinThree.Basic

/-!
# Quantitative Schur Central-Index Theorem and B. H. Neumann's Bounded-Centralizer Theorem

For a group $G$ whose center $Z(G)$ has finite index $[G : Z(G)] = m$, Issai Schur proved that the
derived subgroup $[G, G]$ is finite and that its exponent divides $m$ via the center transfer
homomorphism $g \mapsto g^{[G : Z(G)]}$. More generally, Bernhard H. Neumann (1954) proved that a
group $G$ has finite derived subgroup $[G, G]$ if and only if the conjugacy classes of $G$ have
uniformly bounded finite cardinality (equivalently, every centralizer $C_G(x)$ has finite index at
most $n$), with $|[G, G]|$ bounded explicitly in terms of $n$ (sharpened quantitatively by James
Wiegold in 1957).

## Main declarations

- **Conjugation-invariant word-length bound**:
  `Subgroup.finite_and_natCard_closure_le_of_conjInvariant_pow_eq_one`.
- **Quantitative Schur central-index theorem**:
  `Group.schurCommutatorBound`, `Group.schurCommutatorBound_def`,
  `Group.schurCommutatorBound_zero`, `Group.schurCommutatorBound_one`,
  `Group.schurCommutatorBound_mono`,
  `Group.finite_commutator_of_finiteIndex_center`,
  `Group.natCard_commutator_le_of_index_center_le`.
- **B. H. Neumann's bounded-centralizer-index theorem (1954)**:
  `Group.bNeumannBound`, `Group.bNeumannBound_def`,
  `Group.bNeumannBound_zero`, `Group.bNeumannBound_one`, `Group.bNeumannBound_mono`,
  `Group.finite_and_natCard_commutator_le_of_forall_index_centralizer_le`,
  `Group.natCard_commutator_le_of_forall_index_centralizer_le`,
  `Group.exists_commutator_bound_of_forall_index_centralizer_le`,
  `Group.forall_finiteIndex_and_index_centralizer_le_of_finite_commutator`,
  `Group.finite_commutator_iff_exists_forall_index_centralizer_le`.
- **Infinite and finite non-abelian witnesses**:
  `Group.infinite_mulInt_prod_dihedral_four`,
  `Group.not_isMulCommutative_mulInt_prod_dihedral_four`,
  `Group.finiteIndex_and_index_centralizer_le_two_mulInt_prod_dihedral_four`,
  `Group.natCard_commutator_mulInt_prod_dihedral_four`,
  `Equiv.Perm.forall_index_centralizer_le_three_fin_three`,
  `Equiv.Perm.natCard_commutator_fin_three`.

## References

* Pavel Shumyatsky, Matteo Vannacci, *Commuting and product-zero probability in finite rings*,
  arXiv:2307.12633 (2023) (source licensed under CC BY 4.0).
-/

public section

open scoped commutatorElement IsMulCommutative Nat

/-! ### 1. Conjugation-Invariant Word Bounds -/

namespace Subgroup

section ListCountHelper

private lemma length_eq_sum_count_of_forall_mem {α : Type*} [DecidableEq α] {F : Finset α} :
    ∀ {l : List α}, (∀ x ∈ l, x ∈ F) → l.length = ∑ u ∈ F, l.count u
  | [], _ => by simp
  | x :: xs, hF => by
    have hxF : x ∈ F := hF x List.mem_cons_self
    have hxsF : ∀ y ∈ xs, y ∈ F := fun y hy ↦ hF y (List.mem_cons_of_mem _ hy)
    rw [List.length_cons, length_eq_sum_count_of_forall_mem hxsF,
      ← Finset.sum_erase_add _ _ hxF, ← Finset.sum_erase_add _ _ hxF]
    have hsum : ∑ u ∈ F.erase x, (x :: xs).count u = ∑ u ∈ F.erase x, xs.count u :=
      Finset.sum_congr rfl fun u hu ↦ List.count_cons_of_ne (Ne.symm (Finset.ne_of_mem_erase hu))
    rw [hsum, List.count_cons_self, add_assoc]

end ListCountHelper

section CenterTransferAndConjClosure

variable {G : Type*} [Group G]

private lemma exists_bubble_front_one [DecidableEq G] {S : Set G}
    (hconj : ∀ g : G, ∀ v ∈ S, g * v * g⁻¹ ∈ S) (u : G) :
    ∀ {l : List G}, (∀ x ∈ l, x ∈ S) → u ∈ l →
      ∃ l' : List G, (∀ x ∈ l', x ∈ S) ∧ u * l'.prod = l.prod ∧
        l'.length + 1 = l.length ∧ l'.count u + 1 = l.count u
  | [], _, hmem => nomatch hmem
  | x :: xs, hS, hmem => by
    by_cases hxu : x = u
    · subst hxu
      exact ⟨xs, fun y hy ↦ hS y (List.mem_cons_of_mem _ hy), List.prod_cons.symm, rfl, by simp⟩
    · have hu_xs : u ∈ xs := (List.mem_cons.mp hmem).resolve_left (Ne.symm hxu)
      have hxS : x ∈ S := hS x List.mem_cons_self
      have hxsS : ∀ y ∈ xs, y ∈ S := fun y hy ↦ hS y (List.mem_cons_of_mem _ hy)
      obtain ⟨l', hl'S, hl'prod, hl'len, hl'cnt⟩ :=
        exists_bubble_front_one hconj u hxsS hu_xs
      let x' : G := u⁻¹ * x * u
      have hx'S : x' ∈ S := by simpa [x'] using hconj u⁻¹ x hxS
      have hx'ne : x' ≠ u := by
        intro heq
        apply hxu
        calc
          x = u * x' * u⁻¹ := by dsimp [x']; group
          _ = u := by rw [heq]; group
      refine ⟨x' :: l', ?_, ?_, ?_, ?_⟩
      · intro y hy
        rcases List.mem_cons.mp hy with rfl | hy'
        · exact hx'S
        · exact hl'S y hy'
      · calc
          u * (x' :: l').prod = u * (x' * l'.prod) := by rw [List.prod_cons]
          _ = (u * x') * l'.prod := (mul_assoc u x' l'.prod).symm
          _ = (x * u) * l'.prod := by dsimp [x']; group
          _ = x * (u * l'.prod) := mul_assoc x u l'.prod
          _ = x * xs.prod := by rw [hl'prod]
          _ = (x :: xs).prod := List.prod_cons.symm
      · simp [hl'len]
      · rw [List.count_cons_of_ne hx'ne, List.count_cons_of_ne hxu, hl'cnt]

private lemma exists_bubble_front_pow [DecidableEq G] {S : Set G}
    (hconj : ∀ g : G, ∀ v ∈ S, g * v * g⁻¹ ∈ S) (u : G) :
    ∀ (k : ℕ) {l : List G}, (∀ x ∈ l, x ∈ S) → k ≤ l.count u →
      ∃ l' : List G, (∀ x ∈ l', x ∈ S) ∧ u ^ k * l'.prod = l.prod ∧
        l'.length + k = l.length
  | 0, l, hS, _ => ⟨l, hS, by simp, by simp⟩
  | k + 1, l, hS, hcnt => by
    have hpos : 0 < l.count u := by omega
    have hu_mem : u ∈ l := List.count_pos_iff.mp hpos
    obtain ⟨l₁, hl₁S, hl₁prod, hl₁len, hl₁cnt⟩ := exists_bubble_front_one hconj u hS hu_mem
    have hcnt₁ : k ≤ l₁.count u := by omega
    obtain ⟨l', hl'S, hl'prod, hl'len⟩ := exists_bubble_front_pow hconj u k hl₁S hcnt₁
    refine ⟨l', hl'S, ?_, by omega⟩
    calc
      u ^ (k + 1) * l'.prod = u * (u ^ k * l'.prod) := by rw [pow_succ', mul_assoc]
      _ = u * l₁.prod := by rw [hl'prod]
      _ = l.prod := hl₁prod

private lemma reverse_map_inv_prod : ∀ l : List G, (l.map Inv.inv).reverse.prod = l.prod⁻¹
  | [] => by simp
  | x :: xs => by
    rw [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton,
      reverse_map_inv_prod xs, List.prod_cons, mul_inv_rev]

private lemma exists_list_mem_closure_of_inv {S : Set G}
    (hinv : ∀ u ∈ S, u⁻¹ ∈ S) {w : G} (hw : w ∈ closure S) :
    ∃ n : ℕ, ∃ l : List G, l.length = n ∧ (∀ x ∈ l, x ∈ S) ∧ l.prod = w := by
  induction hw using closure_induction with
  | mem x hx =>
    exact ⟨1, [x], rfl, fun y hy ↦ by rcases List.mem_singleton.mp hy with rfl; exact hx,
      List.prod_singleton⟩
  | one =>
    exact ⟨0, [], rfl, by simp, rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨_, l₁, rfl, hl₁S, hl₁p⟩ := hx
    obtain ⟨_, l₂, rfl, hl₂S, hl₂p⟩ := hy
    refine ⟨l₁.length + l₂.length, l₁ ++ l₂, List.length_append, ?_, by simp [hl₁p, hl₂p]⟩
    intro z hz
    rcases List.mem_append.mp hz with hz₁ | hz₂
    · exact hl₁S z hz₁
    · exact hl₂S z hz₂
  | inv x _ hx =>
    obtain ⟨_, l, rfl, hlS, hlp⟩ := hx
    let l' := (l.map Inv.inv).reverse
    refine ⟨l'.length, l', rfl, ?_, ?_⟩
    · intro z hz
      rw [List.mem_reverse, List.mem_map] at hz
      obtain ⟨y, hy, rfl⟩ := hz
      exact hinv y (hlS y hy)
    · rw [reverse_map_inv_prod, hlp]

private lemma exists_padded_list {S : Set G} (h1 : (1 : G) ∈ S) :
    ∀ (k : ℕ) {l : List G}, (∀ x ∈ l, x ∈ S) → l.length ≤ k →
      ∃ l' : List G, (∀ x ∈ l', x ∈ S) ∧ l'.prod = l.prod ∧ l'.length = k := by
  intro k l hlS hlen
  refine ⟨List.replicate (k - l.length) (1 : G) ++ l, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx₁ | hx₂
    · rw [List.mem_replicate] at hx₁
      exact hx₁.2 ▸ h1
    · exact hlS x hx₂
  · simp
  · simp; omega

/-- If `S : Set G` is finite, contains `1`, is closed under inversion and conjugation in `G`, and
every `u ∈ S` satisfies `u ^ e = 1` for `1 ≤ e`, then `Subgroup.closure S` is finite of
cardinality at most `(Nat.card S) ^ (e * Nat.card S)`. -/
theorem finite_and_natCard_closure_le_of_conjInvariant_pow_eq_one {S : Set G}
    (hfin : S.Finite) (h1 : (1 : G) ∈ S) (hinv : ∀ u ∈ S, u⁻¹ ∈ S)
    (hconj : ∀ g : G, ∀ u ∈ S, g * u * g⁻¹ ∈ S) {e : ℕ} (he : 1 ≤ e)
    (hpow : ∀ u ∈ S, u ^ e = 1) :
    Finite ↥(closure S) ∧ Nat.card ↥(closure S) ≤ (Nat.card S) ^ (e * Nat.card S) := by
  classical
  let _ : Fintype S := hfin.fintype
  let N := e * Nat.card S
  have hshort : ∀ w ∈ closure S, ∃ l : List G,
      (∀ x ∈ l, x ∈ S) ∧ l.prod = w ∧ l.length = N := by
    intro w hw
    have hex := exists_list_mem_closure_of_inv hinv hw
    let m := Nat.find hex
    obtain ⟨l, hlen, hlS, hprod⟩ := Nat.find_spec hex
    have hcnt_lt : ∀ u ∈ hfin.toFinset, l.count u ≤ e - 1 := by
      intro u _
      by_contra! hge
      have hge' : e ≤ l.count u := by omega
      obtain ⟨l', hl'S, hl'prod, hl'len⟩ := exists_bubble_front_pow hconj u e hlS hge'
      have huS : u ∈ S := hlS u (List.count_pos_iff.mp (by omega))
      rw [hpow u huS, one_mul] at hl'prod
      have hmin : m ≤ l'.length := Nat.find_min' hex ⟨l', rfl, hl'S, hl'prod.trans hprod⟩
      omega
    have hlF : ∀ x ∈ l, x ∈ hfin.toFinset := fun x hx ↦ hfin.mem_toFinset.mpr (hlS x hx)
    have hcardF : hfin.toFinset.card = Nat.card S := by
      rw [← Set.ncard_coe_finset, hfin.coe_toFinset, Nat.card_coe_set_eq]
    have hlen_le : l.length ≤ N := by
      calc
        l.length = ∑ u ∈ hfin.toFinset, l.count u := length_eq_sum_count_of_forall_mem hlF
        _ ≤ ∑ _ ∈ hfin.toFinset, (e - 1) := Finset.sum_le_sum hcnt_lt
        _ = hfin.toFinset.card * (e - 1) := Finset.sum_const_nat fun _ _ ↦ rfl
        _ = (e - 1) * Nat.card S := by rw [hcardF, mul_comm]
        _ ≤ e * Nat.card S := Nat.mul_le_mul_right _ (Nat.sub_le e 1)
    obtain ⟨l', hl'S, hl'prod, hl'len⟩ := exists_padded_list h1 N hlS hlen_le
    exact ⟨l', hl'S, hl'prod.trans hprod, hl'len⟩
  let psi : (Fin N → S) → ↥(closure S) := fun f ↦
    ⟨(List.ofFn (fun i ↦ (f i : G))).prod,
      list_prod_mem fun x hx ↦ by
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
        exact subset_closure (f i).property⟩
  have hsurj : Function.Surjective psi := by
    rintro ⟨w, hw⟩
    obtain ⟨l, hlS, hprod, hlen⟩ := hshort w hw
    let f : Fin N → S := fun i ↦
      ⟨l[i.val]'(by omega), hlS _ (List.getElem_mem _)⟩
    refine ⟨f, Subtype.ext ?_⟩
    dsimp [psi, f]
    have hofFn : List.ofFn (fun i : Fin N ↦ l[i.val]'(by omega)) = l := by
      apply List.ext_getElem
      · simp [hlen]
      · intro i hi₁ hi₂
        simp
    rw [hofFn, hprod]
  have hfin_cl : Finite ↥(closure S) := Finite.of_surjective psi hsurj
  refine ⟨hfin_cl, ?_⟩
  calc
    Nat.card ↥(closure S) ≤ Nat.card (Fin N → S) := Nat.card_le_card_of_surjective psi hsurj
    _ = (Nat.card S) ^ N := by simp

end CenterTransferAndConjClosure

end Subgroup

/-! ### 2. Quantitative Schur Central-Index Theorem -/

namespace Group

section SchurBound

/-- Explicit quantitative Schur upper bound `(k ^ 2) ^ (k ^ 3)` on the order of the derived
subgroup `_root_.commutator G` when `[G : Z(G)] ≤ k` (with `Z(G)` of finite index). -/
def schurCommutatorBound (k : ℕ) : ℕ :=
  (k ^ 2) ^ (k ^ 3)

/-- Definitional unfolding of `Group.schurCommutatorBound`. -/
theorem schurCommutatorBound_def (k : ℕ) :
    schurCommutatorBound k = (k ^ 2) ^ (k ^ 3) := by
  rw [schurCommutatorBound]

/-- Value of `Group.schurCommutatorBound` at `0`. -/
@[simp, grind =]
theorem schurCommutatorBound_zero : schurCommutatorBound 0 = 1 := by
  rw [schurCommutatorBound_def]; norm_num

/-- Value of `Group.schurCommutatorBound` at `1`. -/
@[simp, grind =]
theorem schurCommutatorBound_one : schurCommutatorBound 1 = 1 := by
  rw [schurCommutatorBound_def]; norm_num

/-- `Group.schurCommutatorBound` is monotone on `ℕ`. -/
theorem schurCommutatorBound_mono : Monotone schurCommutatorBound := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [schurCommutatorBound_zero]
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [schurCommutatorBound_zero]
    · rw [schurCommutatorBound_def]
      exact Nat.one_le_pow _ _ (pow_pos (Nat.pos_of_ne_zero hb0) 2)
  · have hb0 : 0 < b := lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) hab
    rw [schurCommutatorBound_def, schurCommutatorBound_def]
    exact (Nat.pow_le_pow_left (Nat.pow_le_pow_left hab 2) _).trans
      (Nat.pow_le_pow_right (pow_pos hb0 2) (Nat.pow_le_pow_left hab 3))

end SchurBound

section QuantitativeSchur

variable {G : Type*} [Group G]

private lemma finite_and_natCard_commutatorSet_le [(Subgroup.center G).FiniteIndex] :
    (commutatorSet G).Finite ∧ Nat.card (commutatorSet G) ≤ (Subgroup.center G).index ^ 2 := by
  let Z := Subgroup.center G
  let _ : Fintype (G ⧸ Z) := Z.fintypeQuotientOfFiniteIndex
  let pairMap : (G ⧸ Z) × (G ⧸ Z) → G := fun p ↦
    Quotient.liftOn₂' p.1 p.2 (fun x y ↦ ⁅x, y⁆) fun x₁ y₁ x₂ y₂ hx hy ↦ by
      have hx' : x₂ = x₁ * (x₁⁻¹ * x₂) := (mul_inv_cancel_left x₁ x₂).symm
      have hy' : y₂ = y₁ * (y₁⁻¹ * y₂) := (mul_inv_cancel_left y₁ y₂).symm
      rw [hx', hy']
      exact (TauCeti.commutatorElement_mul_mul_of_mem_center
        (QuotientGroup.leftRel_apply.mp hx) (QuotientGroup.leftRel_apply.mp hy)).symm
  have hrange : Set.range pairMap = commutatorSet G := by
    ext z
    simp only [Set.mem_range, Prod.exists, mem_commutatorSet_iff]
    constructor
    · rintro ⟨u, v, rfl⟩
      obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective u
      obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective v
      exact ⟨x, y, rfl⟩
    · rintro ⟨x, y, rfl⟩
      exact ⟨(x : G ⧸ Z), (y : G ⧸ Z), rfl⟩
  have hfin : (commutatorSet G).Finite := hrange ▸ Set.finite_range pairMap
  refine ⟨hfin, ?_⟩
  let psi : (G ⧸ Z) × (G ⧸ Z) → commutatorSet G := fun p ↦ ⟨pairMap p, hrange ▸ ⟨p, rfl⟩⟩
  have hsurj : Function.Surjective psi := by
    rintro ⟨z, hz⟩
    rw [← hrange] at hz
    obtain ⟨p, rfl⟩ := hz
    exact ⟨p, rfl⟩
  calc
    Nat.card (commutatorSet G) ≤ Nat.card ((G ⧸ Z) × (G ⧸ Z)) :=
      Nat.card_le_card_of_surjective psi hsurj
    _ = Nat.card (G ⧸ Z) * Nat.card (G ⧸ Z) := Nat.card_prod _ _
    _ = Z.index ^ 2 := by rw [← Subgroup.index_eq_card, sq]

private lemma finite_and_natCard_commutator_le_schur [(Subgroup.center G).FiniteIndex] :
    Finite ↥(_root_.commutator G) ∧
      Nat.card ↥(_root_.commutator G) ≤ schurCommutatorBound (Subgroup.center G).index := by
  let m := (Subgroup.center G).index
  have hm_pos : 1 ≤ m := (Subgroup.center G).index_pos
  obtain ⟨hSfin, hScard⟩ := finite_and_natCard_commutatorSet_le (G := G)
  have h1S : (1 : G) ∈ commutatorSet G := one_mem_commutatorSet G
  have hinvS : ∀ u ∈ commutatorSet G, u⁻¹ ∈ commutatorSet G := by
    rintro _ ⟨x, y, rfl⟩
    exact ⟨y, x, (commutatorElement_inv x y).symm⟩
  have hconjS : ∀ g : G, ∀ u ∈ commutatorSet G, g * u * g⁻¹ ∈ commutatorSet G := by
    rintro g _ ⟨x, y, rfl⟩
    refine ⟨g * x * g⁻¹, g * y * g⁻¹, ?_⟩
    simp only [commutatorElement_def]
    group
  have hpowS : ∀ u ∈ commutatorSet G, u ^ m = 1 := by
    intro u hu
    apply Subgroup.pow_index_center_eq_one_of_mem_commutator
    rw [commutator_eq_closure]
    exact Subgroup.subset_closure hu
  obtain ⟨hfin, hcard⟩ := Subgroup.finite_and_natCard_closure_le_of_conjInvariant_pow_eq_one
    hSfin h1S hinvS hconjS hm_pos hpowS
  rw [← commutator_eq_closure] at hfin hcard
  refine ⟨hfin, hcard.trans ?_⟩
  rw [schurCommutatorBound_def]
  have hm_sq_pos : 0 < m ^ 2 := pow_pos hm_pos 2
  have hexp : m * Nat.card (commutatorSet G) ≤ m ^ 3 := by
    calc
      m * Nat.card (commutatorSet G) ≤ m * m ^ 2 := Nat.mul_le_mul_left m hScard
      _ = m ^ 3 := by ring
  exact (Nat.pow_le_pow_left hScard _).trans (Nat.pow_le_pow_right hm_sq_pos hexp)

/-- **Schur's Central-Index Theorem**: if the center `Subgroup.center G` has finite index in `G`,
then the derived subgroup `_root_.commutator G` is finite. -/
theorem finite_commutator_of_finiteIndex_center [hZ : (Subgroup.center G).FiniteIndex] :
    Finite ↥(_root_.commutator G) :=
  finite_and_natCard_commutator_le_schur.1

/-- **Quantitative Schur Theorem**: if `Subgroup.center G` has finite index at most `k`, then
`Nat.card ↥(_root_.commutator G) ≤ Group.schurCommutatorBound k`. -/
theorem natCard_commutator_le_of_index_center_le [(Subgroup.center G).FiniteIndex] {k : ℕ}
    (hk : (Subgroup.center G).index ≤ k) :
    Nat.card ↥(_root_.commutator G) ≤ schurCommutatorBound k :=
  finite_and_natCard_commutator_le_schur.2.trans (schurCommutatorBound_mono hk)

end QuantitativeSchur

/-! ### 3. B. H. Neumann's Bounded-Centralizer-Index Theorem (1954) -/

section BNeumannBound

/-- Explicit closed-form upper bound on `Nat.card ↥(_root_.commutator G)` for any group `G` in
which every centralizer `Subgroup.centralizer {x}` has finite index at most `n`. -/
def bNeumannBound (n : ℕ) : ℕ :=
  (n ^ 2) ^ ((n ^ 2)! * n ^ 2) * schurCommutatorBound ((n ^ n)!)

/-- Definitional unfolding of `Group.bNeumannBound`. -/
theorem bNeumannBound_def (n : ℕ) :
    bNeumannBound n = (n ^ 2) ^ ((n ^ 2)! * n ^ 2) * schurCommutatorBound ((n ^ n)!) := by
  rw [bNeumannBound]

/-- Value of `Group.bNeumannBound` at `0`. -/
@[simp, grind =]
theorem bNeumannBound_zero : bNeumannBound 0 = 1 := by
  rw [bNeumannBound_def]; norm_num

/-- Value of `Group.bNeumannBound` at `1`. -/
@[simp, grind =]
theorem bNeumannBound_one : bNeumannBound 1 = 1 := by
  rw [bNeumannBound_def]; norm_num

/-- `Group.bNeumannBound` is monotone on `ℕ`. -/
theorem bNeumannBound_mono : Monotone bNeumannBound := by
  intro a b hab
  rcases eq_or_ne a 0 with rfl | ha0
  · rw [bNeumannBound_zero]
    rcases eq_or_ne b 0 with rfl | hb0
    · rw [bNeumannBound_zero]
    · rw [bNeumannBound_def]
      refine Nat.one_le_iff_ne_zero.mpr (mul_ne_zero ?_ ?_)
      · exact pow_ne_zero _ (pow_ne_zero 2 hb0)
      · have hfac : 1 ≤ (b ^ b)! := Nat.factorial_pos _
        exact Nat.one_le_iff_ne_zero.mp (schurCommutatorBound_one.symm.trans_le
          (schurCommutatorBound_mono hfac))
  · have hb_pos : 0 < b := lt_of_lt_of_le (Nat.pos_of_ne_zero ha0) hab
    rw [bNeumannBound_def, bNeumannBound_def]
    refine Nat.mul_le_mul ?_ ?_
    · have hsq : a ^ 2 ≤ b ^ 2 := Nat.pow_le_pow_left hab 2
      have hexp : (a ^ 2)! * a ^ 2 ≤ (b ^ 2)! * b ^ 2 :=
        Nat.mul_le_mul (Nat.factorial_le hsq) hsq
      exact (Nat.pow_le_pow_left hsq _).trans (Nat.pow_le_pow_right (pow_pos hb_pos 2) hexp)
    · apply schurCommutatorBound_mono
      apply Nat.factorial_le
      exact (Nat.pow_le_pow_left hab a).trans (Nat.pow_le_pow_right hb_pos hab)

end BNeumannBound

section BNeumannTheorem

variable {G : Type*} [Group G]

private lemma finiteIndex_and_index_iInf_centralizer_le {n k : ℕ}
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ n)
    (b : Fin k → G) :
    (⨅ i : Fin k, Subgroup.centralizer ({b i} : Set G)).FiniteIndex ∧
      (⨅ i : Fin k, Subgroup.centralizer ({b i} : Set G)).index ≤ n ^ k := by
  have hfi : ∀ i : Fin k, (Subgroup.centralizer ({b i} : Set G)).FiniteIndex :=
    fun i ↦ (h (b i)).1
  refine ⟨Subgroup.finiteIndex_iInf hfi, ?_⟩
  calc
    (⨅ i : Fin k, Subgroup.centralizer ({b i} : Set G)).index
      ≤ ∏ i : Fin k, (Subgroup.centralizer ({b i} : Set G)).index := Subgroup.index_iInf_le _
    _ ≤ ∏ _ : Fin k, n := Finset.prod_le_prod fun i _ ↦ (h (b i)).2
    _ = n ^ k := by simp

private lemma commutatorElement_pow_factorial_sq_eq_one {n : ℕ}
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ n)
    (g c : G) :
    ⁅g, c⁆ ^ ((n ^ 2)!) = 1 := by
  let H : Subgroup G := Subgroup.closure ({g, c} : Set G)
  let M : Subgroup G := Subgroup.centralizer ({g} : Set G) ⊓ Subgroup.centralizer ({c} : Set G)
  have hCg : (Subgroup.centralizer ({g} : Set G)).FiniteIndex := (h g).1
  have hCc : (Subgroup.centralizer ({c} : Set G)).FiniteIndex := (h c).1
  have hM_fi : M.FiniteIndex := inferInstance
  have hM_idx : M.index ≤ n ^ 2 := by
    calc
      M.index ≤ (Subgroup.centralizer ({g} : Set G)).index *
          (Subgroup.centralizer ({c} : Set G)).index := Subgroup.index_inf_le
      _ ≤ n * n := Nat.mul_le_mul (h g).2 (h c).2
      _ = n ^ 2 := (sq n).symm
  let MH : Subgroup H := M.subgroupOf H
  have hMH_fi : MH.FiniteIndex := inferInstance
  have hMH_le_Z : MH ≤ Subgroup.center H := by
    intro u hu
    rw [Subgroup.mem_center_iff]
    intro v
    have hsub : H ≤ Subgroup.centralizer ({u.val} : Set G) := by
      rw [Subgroup.closure_le]
      intro y hy
      rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
      rcases hy with rfl | rfl
      · exact (Subgroup.mem_centralizer_singleton_iff.mp hu.1).symm
      · exact (Subgroup.mem_centralizer_singleton_iff.mp hu.2).symm
    exact Subtype.ext (Subgroup.mem_centralizer_singleton_iff.mp (hsub v.property))
  have hZH_fi : (Subgroup.center H).FiniteIndex := Subgroup.finiteIndex_of_le hMH_le_Z
  have hM_rel_top : M.relIndex ⊤ ≠ 0 := by
    rw [Subgroup.relIndex_top_right]
    exact M.index_ne_zero
  have hZH_idx : (Subgroup.center H).index ≤ n ^ 2 := by
    calc
      (Subgroup.center H).index ≤ MH.index := Subgroup.index_antitone hMH_le_Z
      _ = M.relIndex H := rfl
      _ ≤ M.relIndex ⊤ := Subgroup.relIndex_le_of_le_right le_top hM_rel_top
      _ = M.index := Subgroup.relIndex_top_right M
      _ ≤ n ^ 2 := hM_idx
  have hZH_pos : 0 < (Subgroup.center H).index := (Subgroup.center H).index_pos
  have hdvd : (Subgroup.center H).index ∣ (n ^ 2)! :=
    Nat.dvd_factorial hZH_pos hZH_idx
  let gH : H := ⟨g, Subgroup.subset_closure (by simp)⟩
  let cH : H := ⟨c, Subgroup.subset_closure (by simp)⟩
  have hmem : ⁅gH, cH⁆ ∈ _root_.commutator H :=
    Subgroup.commutator_mem_commutator (Subgroup.mem_top gH) (Subgroup.mem_top cH)
  have hpow1 : ⁅gH, cH⁆ ^ (Subgroup.center H).index = 1 :=
    Subgroup.pow_index_center_eq_one_of_mem_commutator hmem
  have hpow1_G : ⁅g, c⁆ ^ (Subgroup.center H).index = 1 :=
    congrArg Subtype.val hpow1
  obtain ⟨q, hq⟩ := hdvd
  rw [hq, pow_mul, hpow1_G, one_pow]

private lemma exists_max_centralizer_index {n : ℕ}
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ n) :
    ∃ a : G, 1 ≤ (Subgroup.centralizer ({a} : Set G)).index ∧
      (Subgroup.centralizer ({a} : Set G)).index ≤ n ∧
      ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤
        (Subgroup.centralizer ({a} : Set G)).index := by
  let S : Set ℕ := Set.range fun x : G ↦ (Subgroup.centralizer ({x} : Set G)).index
  have hne : S.Nonempty := ⟨(Subgroup.centralizer ({(1 : G)} : Set G)).index, 1, rfl⟩
  have hbdd : BddAbove S := ⟨n, by rintro _ ⟨x, rfl⟩; exact (h x).2⟩
  have hmem : sSup S ∈ S := Nat.sSup_mem hne hbdd
  obtain ⟨a, ha⟩ := hmem
  have hfi_a : (Subgroup.centralizer ({a} : Set G)).FiniteIndex := (h a).1
  refine ⟨a, (Subgroup.centralizer ({a} : Set G)).index_pos, (h a).2, fun x ↦ ?_⟩
  change (Subgroup.centralizer ({x} : Set G)).index ≤
    (fun y : G ↦ (Subgroup.centralizer ({y} : Set G)).index) a
  rw [ha]
  exact le_csSup hbdd ⟨x, rfl⟩

private noncomputable def conjQuotientEquiv (x : G) :
    G ⧸ Subgroup.centralizer ({x} : Set G) ≃ {z : G | ∃ g : G, g * x * g⁻¹ = z} := by
  let fwd : G ⧸ Subgroup.centralizer ({x} : Set G) → {z : G | ∃ g : G, g * x * g⁻¹ = z} :=
    fun q ↦ Quotient.liftOn' q (fun g ↦ ⟨g * x * g⁻¹, g, rfl⟩) fun g₁ g₂ hrel ↦ by
      apply Subtype.ext
      dsimp only
      have hc : (g₁⁻¹ * g₂) * x = x * (g₁⁻¹ * g₂) :=
        Subgroup.mem_centralizer_singleton_iff.mp (QuotientGroup.leftRel_apply.mp hrel)
      calc
        g₁ * x * g₁⁻¹ = g₁ * (x * (g₁⁻¹ * g₂)) * g₂⁻¹ := by group
        _ = g₁ * ((g₁⁻¹ * g₂) * x) * g₂⁻¹ := by rw [hc]
        _ = g₂ * x * g₂⁻¹ := by group
  refine Equiv.ofBijective fwd ⟨?_, ?_⟩
  · intro q₁ q₂ heq
    obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    have hval : g₁ * x * g₁⁻¹ = g₂ * x * g₂⁻¹ := congrArg Subtype.val heq
    apply Quotient.sound'
    rw [QuotientGroup.leftRel_apply, Subgroup.mem_centralizer_singleton_iff]
    calc
      g₁⁻¹ * g₂ * x = g₁⁻¹ * (g₂ * x * g₂⁻¹) * g₂ := by group
      _ = g₁⁻¹ * (g₁ * x * g₁⁻¹) * g₂ := by rw [hval]
      _ = x * (g₁⁻¹ * g₂) := by group
  · rintro ⟨z, g, rfl⟩
    exact ⟨(g : G ⧸ Subgroup.centralizer ({x} : Set G)), rfl⟩

private lemma exists_conj_reps (a : G) [(Subgroup.centralizer ({a} : Set G)).FiniteIndex] :
    ∃ b : Fin (Subgroup.centralizer ({a} : Set G)).index → G,
      Function.Injective (fun i ↦ b i * a * (b i)⁻¹) ∧
      Set.range (fun i ↦ b i * a * (b i)⁻¹) = {z : G | ∃ g : G, g * a * g⁻¹ = z} := by
  classical
  let K : Set G := {z : G | ∃ g : G, g * a * g⁻¹ = z}
  let m := (Subgroup.centralizer ({a} : Set G)).index
  let _ : Fintype (G ⧸ Subgroup.centralizer ({a} : Set G)) :=
    (Subgroup.centralizer ({a} : Set G)).fintypeQuotientOfFiniteIndex
  have hfinQ : Finite K := Finite.of_equiv _ (conjQuotientEquiv a)
  let _ : Fintype K := Fintype.ofFinite K
  have hcardK : Fintype.card K = m := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (conjQuotientEquiv a),
      ← Subgroup.index_eq_card]
  let e : Fin m ≃ K := (Fintype.equivFinOfCardEq hcardK).symm
  let b : Fin m → G := fun i ↦ (e i).property.choose
  have hb_eq : ∀ i : Fin m, b i * a * (b i)⁻¹ = (e i : G) :=
    fun i ↦ (e i).property.choose_spec
  refine ⟨b, ?_, ?_⟩
  · intro i j hij
    dsimp only at hij
    apply e.injective
    apply Subtype.ext
    rw [← hb_eq i, ← hb_eq j, hij]
  · ext z
    simp only [Set.mem_range, hb_eq]
    exact ⟨fun ⟨i, hi⟩ ↦ hi ▸ (e i).property, fun hz ↦ ⟨e.symm ⟨z, hz⟩, by simp⟩⟩

private lemma maximal_conj_commutator_factorization {a : G}
    (hmax : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ (Subgroup.centralizer ({a} : Set G)).index)
    {b : Fin (Subgroup.centralizer ({a} : Set G)).index → G}
    (hbinj : Function.Injective (fun i ↦ b i * a * (b i)⁻¹))
    {c : G} (hc : ∀ i, c ∈ Subgroup.centralizer ({b i} : Set G)) (g : G) :
    ∃ i : Fin (Subgroup.centralizer ({a} : Set G)).index,
      ⁅g, c⁆ = (g * a * g⁻¹)⁻¹ * (b i * a * (b i)⁻¹) := by
  classical
  let m := (Subgroup.centralizer ({a} : Set G)).index
  let Kac : Set G := {z : G | ∃ x : G, x * (a * c) * x⁻¹ = z}
  have hfi_ac : (Subgroup.centralizer ({a * c} : Set G)).FiniteIndex := (hmax (a * c)).1
  let _ : Fintype (G ⧸ Subgroup.centralizer ({a * c} : Set G)) :=
    (Subgroup.centralizer ({a * c} : Set G)).fintypeQuotientOfFiniteIndex
  have hfin_ac : Finite Kac := Finite.of_equiv _ (conjQuotientEquiv (a * c))
  let _ : Fintype Kac := Fintype.ofFinite Kac
  have hcard_le : Fintype.card Kac ≤ m := by
    rw [← Nat.card_eq_fintype_card, ← Nat.card_congr (conjQuotientEquiv (a * c)),
      ← Subgroup.index_eq_card]
    exact (hmax (a * c)).2
  have hmem_ac : ∀ i : Fin m, (b i * a * (b i)⁻¹) * c ∈ Kac := by
    intro i
    refine ⟨b i, ?_⟩
    have hcomm : c * b i = b i * c := Subgroup.mem_centralizer_singleton_iff.mp (hc i)
    calc
      b i * (a * c) * (b i)⁻¹ = (b i * a * (b i)⁻¹) * ((b i * c) * (b i)⁻¹) := by group
      _ = (b i * a * (b i)⁻¹) * ((c * b i) * (b i)⁻¹) := by rw [hcomm]
      _ = (b i * a * (b i)⁻¹) * c := by group
  let emb : Fin m → Kac := fun i ↦ ⟨(b i * a * (b i)⁻¹) * c, hmem_ac i⟩
  have hemb_inj : Function.Injective emb := by
    intro i j hij
    have hval : (b i * a * (b i)⁻¹) * c = (b j * a * (b j)⁻¹) * c := congrArg Subtype.val hij
    exact hbinj (mul_right_cancel hval)
  have hcard_eq : Fintype.card (Fin m) = Fintype.card Kac :=
    le_antisymm (Fintype.card_le_of_injective emb hemb_inj) (by simpa using hcard_le)
  have hemb_surj : Function.Surjective emb :=
    ((Fintype.bijective_iff_injective_and_card emb).mpr ⟨hemb_inj, hcard_eq⟩).2
  obtain ⟨i, hi⟩ := hemb_surj ⟨g * (a * c) * g⁻¹, g, rfl⟩
  have hgi : g * (a * c) * g⁻¹ = (b i * a * (b i)⁻¹) * c := (congrArg Subtype.val hi).symm
  refine ⟨i, ?_⟩
  have hsplit : g * (a * c) * g⁻¹ = (g * a * g⁻¹) * (g * c * g⁻¹) := by group
  rw [hsplit] at hgi
  have hgc : g * c * g⁻¹ = (g * a * g⁻¹)⁻¹ * ((b i * a * (b i)⁻¹) * c) := by
    calc
      g * c * g⁻¹ = (g * a * g⁻¹)⁻¹ * ((g * a * g⁻¹) * (g * c * g⁻¹)) := by group
      _ = (g * a * g⁻¹)⁻¹ * ((b i * a * (b i)⁻¹) * c) := by rw [hgi]
  calc
    ⁅g, c⁆ = (g * c * g⁻¹) * c⁻¹ := by simp only [commutatorElement_def, mul_assoc]
    _ = ((g * a * g⁻¹)⁻¹ * ((b i * a * (b i)⁻¹) * c)) * c⁻¹ := by rw [hgc]
    _ = (g * a * g⁻¹)⁻¹ * (b i * a * (b i)⁻¹) := by group

private lemma normal_closure_commutator_normalCore (C₀ : Subgroup G) [hC₀ : C₀.Normal] :
    (Subgroup.closure {z : G | ∃ g : G, ∃ c ∈ C₀, ⁅g, c⁆ = z}).Normal := by
  refine ⟨fun w hw x ↦ ?_⟩
  induction hw using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨g, c, hc, rfl⟩ := hz
    apply Subgroup.subset_closure
    refine ⟨x * g * x⁻¹, x * c * x⁻¹, hC₀.conj_mem c hc x, ?_⟩
    simp only [commutatorElement_def]
    group
  | one => simp
  | mul u v _ _ hu hv =>
    have heq : x * (u * v) * x⁻¹ = (x * u * x⁻¹) * (x * v * x⁻¹) := by group
    rw [heq]
    exact Subgroup.mul_mem _ hu hv
  | inv u _ hu =>
    have heq : x * u⁻¹ * x⁻¹ = (x * u * x⁻¹)⁻¹ := by group
    rw [heq]
    exact Subgroup.inv_mem _ hu

private lemma finite_and_natCard_closure_commutator_normalCore {n : ℕ} (hn_pos : 1 ≤ n)
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ n)
    {a : G}
    (hm_le_n : (Subgroup.centralizer ({a} : Set G)).index ≤ n)
    (hmax_idx : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤
      (Subgroup.centralizer ({a} : Set G)).index)
    {b : Fin (Subgroup.centralizer ({a} : Set G)).index → G}
    (hbinj : Function.Injective (fun i ↦ b i * a * (b i)⁻¹))
    (hbrange : Set.range (fun i ↦ b i * a * (b i)⁻¹) = {z : G | ∃ g : G, g * a * g⁻¹ = z}) :
    let C : Subgroup G := ⨅ i, Subgroup.centralizer ({b i} : Set G)
    let S₀ : Set G := {z : G | ∃ g : G, ∃ c ∈ C.normalCore, ⁅g, c⁆ = z}
    Finite ↥(Subgroup.closure S₀) ∧
      Nat.card ↥(Subgroup.closure S₀) ≤ (n ^ 2) ^ ((n ^ 2)! * n ^ 2) := by
  classical
  let m := (Subgroup.centralizer ({a} : Set G)).index
  let C : Subgroup G := ⨅ i : Fin m, Subgroup.centralizer ({b i} : Set G)
  let C₀ : Subgroup G := C.normalCore
  have hC₀_norm : C₀.Normal := C.normalCore_normal
  let S₀ : Set G := {z : G | ∃ g : G, ∃ c ∈ C₀, ⁅g, c⁆ = z}
  let pairConj : Fin m × Fin m → G := fun p ↦
    (b p.1 * a * (b p.1)⁻¹)⁻¹ * (b p.2 * a * (b p.2)⁻¹)
  have hS₀_sub : S₀ ⊆ Set.range pairConj := by
    rintro z ⟨g, c, hc₀, rfl⟩
    have hcC : c ∈ C := C.normalCore_le hc₀
    have hc_b : ∀ i : Fin m, c ∈ Subgroup.centralizer ({b i} : Set G) :=
      fun i ↦ Subgroup.mem_iInf.mp hcC i
    have hmax' : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
        (Subgroup.centralizer ({x} : Set G)).index ≤ m :=
      fun x ↦ ⟨(h x).1, hmax_idx x⟩
    obtain ⟨j, hj⟩ := maximal_conj_commutator_factorization hmax' hbinj hc_b g
    have hga : g * a * g⁻¹ ∈ Set.range (fun i ↦ b i * a * (b i)⁻¹) := by
      rw [hbrange]
      exact ⟨g, rfl⟩
    obtain ⟨i, hi⟩ := hga
    dsimp only at hi
    refine ⟨(i, j), ?_⟩
    dsimp [pairConj]
    rw [hi, hj]
  have hS₀_fin : S₀.Finite := (Set.finite_range pairConj).subset hS₀_sub
  have hS₀_card : Nat.card S₀ ≤ n ^ 2 := by
    calc
      Nat.card S₀ ≤ Nat.card (Set.range pairConj) :=
        Nat.card_mono (Set.finite_range pairConj) hS₀_sub
      _ ≤ Nat.card (Fin m × Fin m) :=
        Nat.card_le_card_of_surjective (Set.rangeFactorization pairConj)
          Set.rangeFactorization_surjective
      _ = m ^ 2 := by simp [sq]
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hm_le_n 2
  have h1S₀ : (1 : G) ∈ S₀ := ⟨1, 1, C₀.one_mem, commutatorElement_one_left 1⟩
  have hinvS₀ : ∀ u ∈ S₀, u⁻¹ ∈ S₀ := by
    rintro _ ⟨g, c, hc, rfl⟩
    refine ⟨c * g * c⁻¹, c⁻¹, C₀.inv_mem hc, ?_⟩
    simp only [commutatorElement_def]
    group
  have hconjS₀ : ∀ x : G, ∀ u ∈ S₀, x * u * x⁻¹ ∈ S₀ := by
    rintro x _ ⟨g, c, hc, rfl⟩
    refine ⟨x * g * x⁻¹, x * c * x⁻¹, hC₀_norm.conj_mem c hc x, ?_⟩
    simp only [commutatorElement_def]
    group
  have he_pos : 1 ≤ (n ^ 2)! := Nat.factorial_pos _
  have hpowS₀ : ∀ u ∈ S₀, u ^ ((n ^ 2)!) = 1 := by
    rintro _ ⟨g, c, _, rfl⟩
    exact commutatorElement_pow_factorial_sq_eq_one h g c
  obtain ⟨hN_fin, hN_card_raw⟩ :=
    Subgroup.finite_and_natCard_closure_le_of_conjInvariant_pow_eq_one
      hS₀_fin h1S₀ hinvS₀ hconjS₀ he_pos hpowS₀
  refine ⟨hN_fin, ?_⟩
  have hnsq_pos : 0 < n ^ 2 := pow_pos hn_pos 2
  have hexp : (n ^ 2)! * Nat.card S₀ ≤ (n ^ 2)! * n ^ 2 :=
    Nat.mul_le_mul_left _ hS₀_card
  exact hN_card_raw.trans ((Nat.pow_le_pow_left hS₀_card _).trans
    (Nat.pow_le_pow_right hnsq_pos hexp))

/-- **B. H. Neumann's Bounded-Centralizer-Index Theorem (1954)**: if every centralizer
`Subgroup.centralizer {x}` in a (not necessarily finite) group `G` has finite index at most `n`,
then the derived subgroup `_root_.commutator G` is finite and has cardinality at most
`Group.bNeumannBound n`. -/
theorem finite_and_natCard_commutator_le_of_forall_index_centralizer_le {n : ℕ}
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ n) :
    Finite ↥(_root_.commutator G) ∧ Nat.card ↥(_root_.commutator G) ≤ bNeumannBound n := by
  classical
  obtain ⟨a, hm_pos, hm_le_n, hmax_idx⟩ := exists_max_centralizer_index h
  have hn_pos : 1 ≤ n := hm_pos.trans hm_le_n
  have hfi_a : (Subgroup.centralizer ({a} : Set G)).FiniteIndex := (h a).1
  let m := (Subgroup.centralizer ({a} : Set G)).index
  obtain ⟨b, hbinj, hbrange⟩ := exists_conj_reps a
  let C : Subgroup G := ⨅ i : Fin m, Subgroup.centralizer ({b i} : Set G)
  obtain ⟨hC_fi, hC_idx⟩ := finiteIndex_and_index_iInf_centralizer_le h b
  have hC_le_pow : C.index ≤ n ^ n :=
    hC_idx.trans (Nat.pow_le_pow_right hn_pos hm_le_n)
  let C₀ : Subgroup G := C.normalCore
  have hC₀_norm : C₀.Normal := C.normalCore_normal
  have hC₀_fi : C₀.FiniteIndex := inferInstance
  have hC₀_idx : C₀.index ≤ (n ^ n)! :=
    C.index_normalCore_le_factorial_index.trans (Nat.factorial_le hC_le_pow)
  obtain ⟨hN_fin, hN_card⟩ :=
    finite_and_natCard_closure_commutator_normalCore hn_pos h hm_le_n hmax_idx hbinj hbrange
  let N : Subgroup G := Subgroup.closure {z : G | ∃ g : G, ∃ c ∈ C₀, ⁅g, c⁆ = z}
  have hN_norm : N.Normal := normal_closure_commutator_normalCore C₀
  let proj : G →* G ⧸ N := QuotientGroup.mk' N
  have hsurj : Function.Surjective proj := QuotientGroup.mk'_surjective N
  have hC₀_map_le_Z : C₀.map proj ≤ Subgroup.center (G ⧸ N) := by
    rintro _ ⟨c, hc, rfl⟩
    rw [Subgroup.mem_center_iff]
    intro q
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    have hcomm_mem : ⁅g, c⁆ ∈ N := Subgroup.subset_closure ⟨g, c, hc, rfl⟩
    exact (QuotientGroup.commute_mk_iff.mpr hcomm_mem).eq
  have hmap_fi : (C₀.map proj).FiniteIndex := Subgroup.FiniteIndex.map_of_surjective C₀ hsurj
  have hZQ_fi : (Subgroup.center (G ⧸ N)).FiniteIndex := Subgroup.finiteIndex_of_le hC₀_map_le_Z
  have hZQ_idx : (Subgroup.center (G ⧸ N)).index ≤ (n ^ n)! :=
    (Subgroup.index_antitone hC₀_map_le_Z).trans
      (Nat.le_of_dvd C₀.index_pos (C₀.index_map_dvd hsurj) |>.trans hC₀_idx)
  have hcommQ_fin : Finite ↥(_root_.commutator (G ⧸ N)) :=
    finite_commutator_of_finiteIndex_center
  have hcommQ_card : Nat.card ↥(_root_.commutator (G ⧸ N)) ≤ schurCommutatorBound ((n ^ n)!) :=
    natCard_commutator_le_of_index_center_le hZQ_idx
  let res : ↥(_root_.commutator G) →* G ⧸ N := proj.comp (_root_.commutator G).subtype
  have hrange_res : res.range = _root_.commutator (G ⧸ N) := by
    rw [MonoidHom.range_comp, Subgroup.range_subtype, map_commutator_of_surjective hsurj]
  have hfin_range : Finite ↥res.range := hrange_res ▸ hcommQ_fin
  have hker_le : ∀ u : ↥res.ker, u.val.val ∈ N := by
    intro u
    have hu := u.property
    rw [MonoidHom.mem_ker, MonoidHom.comp_apply, Subgroup.coe_subtype,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff] at hu
    exact hu
  let embKer : ↥res.ker → ↥N := fun u ↦ ⟨u.val.val, hker_le u⟩
  have hembKer_inj : Function.Injective embKer := by
    intro u v huv
    have hval : u.val.val = v.val.val := congrArg (Subtype.val : ↥N → G) huv
    exact Subtype.ext (Subtype.ext hval)
  have hker_fin : Finite ↥res.ker := Finite.of_injective embKer hembKer_inj
  have hker_card : Nat.card ↥res.ker ≤ Nat.card ↥N :=
    Nat.card_le_card_of_injective embKer hembKer_inj
  have hcommG_fin : Finite ↥(_root_.commutator G) :=
    (MonoidHom.finite_iff_finite_ker_range res).mpr ⟨hker_fin, hfin_range⟩
  refine ⟨hcommG_fin, ?_⟩
  have hprod : Nat.card ↥res.ker * res.ker.index = Nat.card ↥(_root_.commutator G) :=
    Subgroup.card_mul_index res.ker
  have hidx_range : res.ker.index = Nat.card ↥(_root_.commutator (G ⧸ N)) := by
    rw [Subgroup.index_ker, hrange_res]
  rw [← hprod, hidx_range, bNeumannBound_def]
  exact Nat.mul_le_mul (hker_card.trans hN_card) hcommQ_card

/-- Finite-group specialization of B. H. Neumann's theorem: if `G` is finite and every centralizer
has index at most `n`, then `Nat.card ↥(_root_.commutator G) ≤ Group.bNeumannBound n`. -/
theorem natCard_commutator_le_of_forall_index_centralizer_le [Finite G] {n : ℕ}
    (h : ∀ x : G, (Subgroup.centralizer ({x} : Set G)).index ≤ n) :
    Nat.card ↥(_root_.commutator G) ≤ bNeumannBound n :=
  (finite_and_natCard_commutator_le_of_forall_index_centralizer_le
    fun x ↦ ⟨inferInstance, h x⟩).2

/-- Universal-function formulation of B. H. Neumann's theorem: for every `n : ℕ` there exists a
bound `B : ℕ` (witnessed explicitly by `Group.bNeumannBound n`) such that every group `G` whose
centralizers have finite index at most `n` has finite derived subgroup of order at most `B`. -/
theorem exists_commutator_bound_of_forall_index_centralizer_le (n : ℕ) :
    ∃ B : ℕ, ∀ (G : Type*) [Group G],
      (∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
        (Subgroup.centralizer ({x} : Set G)).index ≤ n) →
      Finite ↥(_root_.commutator G) ∧ Nat.card ↥(_root_.commutator G) ≤ B :=
  ⟨bNeumannBound n, fun _ _ h ↦ finite_and_natCard_commutator_le_of_forall_index_centralizer_le h⟩

/-- Converse direction of B. H. Neumann's theorem: if the derived subgroup `_root_.commutator G`
is finite, then every centralizer `Subgroup.centralizer {x}` has finite index at most
`Nat.card ↥(_root_.commutator G)` (since `g * x * g⁻¹ = ⁅g, x⁆ * x`). -/
theorem forall_finiteIndex_and_index_centralizer_le_of_finite_commutator
    [Finite ↥(_root_.commutator G)] (x : G) :
    (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set G)).index ≤ Nat.card ↥(_root_.commutator G) := by
  let toComm : {z : G | ∃ g : G, g * x * g⁻¹ = z} → ↥(_root_.commutator G) := fun z ↦
    ⟨z.val * x⁻¹, by
      obtain ⟨g, hg⟩ := z.property
      have heq : z.val * x⁻¹ = ⁅g, x⁆ := by
        rw [← hg, commutatorElement_def]
      rw [heq]
      exact Subgroup.commutator_mem_commutator (Subgroup.mem_top g) (Subgroup.mem_top x)⟩
  have hinj : Function.Injective toComm := by
    intro u v huv
    have hval : u.val * x⁻¹ = v.val * x⁻¹ := congrArg Subtype.val huv
    exact Subtype.ext (mul_right_cancel hval)
  let embQ : G ⧸ Subgroup.centralizer ({x} : Set G) → ↥(_root_.commutator G) :=
    toComm ∘ conjQuotientEquiv x
  have hembQ_inj : Function.Injective embQ := hinj.comp (conjQuotientEquiv x).injective
  have hfinQ : Finite (G ⧸ Subgroup.centralizer ({x} : Set G)) := Finite.of_injective embQ hembQ_inj
  refine ⟨Subgroup.finiteIndex_of_finite_quotient, ?_⟩
  rw [Subgroup.index_eq_card]
  exact Nat.card_le_card_of_injective embQ hembQ_inj

/-- **B. H. Neumann's Equivalence**: the derived subgroup `_root_.commutator G` of a group `G` is
finite if and only if the centralizers in `G` have uniformly bounded finite index. -/
theorem finite_commutator_iff_exists_forall_index_centralizer_le :
    Finite ↥(_root_.commutator G) ↔
      ∃ n : ℕ, ∀ x : G, (Subgroup.centralizer ({x} : Set G)).FiniteIndex ∧
        (Subgroup.centralizer ({x} : Set G)).index ≤ n :=
  ⟨fun _ ↦ ⟨Nat.card ↥(_root_.commutator G),
      forall_finiteIndex_and_index_centralizer_le_of_finite_commutator⟩,
    fun ⟨_, hn⟩ ↦ (finite_and_natCard_commutator_le_of_forall_index_centralizer_le hn).1⟩

end BNeumannTheorem

end Group

/-! ### 4. Domain-Authentic Infinite and Finite Non-Abelian Witnesses -/

namespace Group

section InfiniteDihedralProductWitness

/-- The direct product `Multiplicative ℤ × DihedralGroup 4` is infinite. -/
theorem infinite_mulInt_prod_dihedral_four :
    Infinite (Multiplicative ℤ × DihedralGroup 4) :=
  inferInstance

/-- The direct product `Multiplicative ℤ × DihedralGroup 4` is non-commutative. -/
theorem not_isMulCommutative_mulInt_prod_dihedral_four :
    ¬ IsMulCommutative (Multiplicative ℤ × DihedralGroup 4) := by
  intro hcomm
  have h1 : ((1 : Multiplicative ℤ), DihedralGroup.r (1 : ZMod 4)) *
      ((1 : Multiplicative ℤ), DihedralGroup.sr (0 : ZMod 4)) =
      ((1 : Multiplicative ℤ), DihedralGroup.sr (0 : ZMod 4)) *
      ((1 : Multiplicative ℤ), DihedralGroup.r (1 : ZMod 4)) := mul_comm' _ _
  have h2 : DihedralGroup.r (1 : ZMod 4) * DihedralGroup.sr (0 : ZMod 4) =
      DihedralGroup.sr (0 : ZMod 4) * DihedralGroup.r (1 : ZMod 4) :=
    congrArg Prod.snd h1
  revert h2
  decide

/-- The derived subgroup of `Multiplicative ℤ × DihedralGroup 4` is finite of cardinality `2`. -/
theorem natCard_commutator_mulInt_prod_dihedral_four :
    Nat.card ↥(_root_.commutator (Multiplicative ℤ × DihedralGroup 4)) = 2 := by
  have hprod : _root_.commutator (Multiplicative ℤ × DihedralGroup 4) =
      (_root_.commutator (Multiplicative ℤ)).prod (_root_.commutator (DihedralGroup 4)) := by
    rw [_root_.commutator_def, _root_.commutator_def, _root_.commutator_def,
      ← Subgroup.top_prod_top, Subgroup.commutator_prod_prod]
  have hab : _root_.commutator (Multiplicative ℤ) = ⊥ := commutator_eq_bot (Multiplicative ℤ)
  rw [hprod, hab]
  have hequiv : ↥((⊥ : Subgroup (Multiplicative ℤ)).prod (_root_.commutator (DihedralGroup 4))) ≃
      ↥(⊥ : Subgroup (Multiplicative ℤ)) × ↥(_root_.commutator (DihedralGroup 4)) :=
    (Subgroup.prodEquiv _ _).toEquiv
  rw [Nat.card_congr hequiv, Nat.card_prod, Nat.card_unique, one_mul,
    DihedralGroup.card_commutator_four]

/-- Every centralizer in the infinite non-abelian group `Multiplicative ℤ × DihedralGroup 4` has
finite index at most `2`. -/
theorem finiteIndex_and_index_centralizer_le_two_mulInt_prod_dihedral_four
    (x : Multiplicative ℤ × DihedralGroup 4) :
    (Subgroup.centralizer ({x} : Set (Multiplicative ℤ × DihedralGroup 4))).FiniteIndex ∧
      (Subgroup.centralizer ({x} : Set (Multiplicative ℤ × DihedralGroup 4))).index ≤ 2 := by
  have hfin : Finite ↥(_root_.commutator (Multiplicative ℤ × DihedralGroup 4)) := by
    apply Nat.finite_of_card_ne_zero
    rw [natCard_commutator_mulInt_prod_dihedral_four]
    decide
  obtain ⟨hfi, hle⟩ := forall_finiteIndex_and_index_centralizer_le_of_finite_commutator x
  rw [natCard_commutator_mulInt_prod_dihedral_four] at hle
  exact ⟨hfi, hle⟩

end InfiniteDihedralProductWitness

end Group

namespace Equiv.Perm

/-- In the finite non-abelian group `Equiv.Perm (Fin 3)` (`S₃`), every centralizer has index at
most `3` (attained on transpositions). -/
theorem forall_index_centralizer_le_three_fin_three (x : Equiv.Perm (Fin 3)) :
    (Subgroup.centralizer ({x} : Set (Equiv.Perm (Fin 3)))).index ≤ 3 := by
  have hle := (Group.forall_finiteIndex_and_index_centralizer_le_of_finite_commutator x).2
  rwa [TauCeti.commutator_perm_fin_three_eq_alternatingGroup,
    TauCeti.card_alternatingGroup_fin_three] at hle

/-- The derived subgroup of `Equiv.Perm (Fin 3)` (`S₃`) has cardinality `3`. -/
theorem natCard_commutator_fin_three :
    Nat.card ↥(_root_.commutator (Equiv.Perm (Fin 3))) = 3 := by
  rw [TauCeti.commutator_perm_fin_three_eq_alternatingGroup,
    TauCeti.card_alternatingGroup_fin_three]

end Equiv.Perm
