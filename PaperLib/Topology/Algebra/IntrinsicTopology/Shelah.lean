module

public import PaperLib.Meta.Megatheorem
public import PaperLib.Topology.Algebra.IntrinsicTopology.Polynomial
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.GroupTheory.Subgroup.Centralizer
public import Mathlib.GroupTheory.Subgroup.Simple
public import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas

/-!
# Shelah Groups and the Poór–Rinot ZFC Shelah-Group Existence Theorem

This module defines **`Group.IsShelahGroup`** (a group $G$ is $n$-Shelah if $A^n = G$ for every
subset $A \subseteq G$ of cardinality $\#A = \#G$), establishes unconditional structural properties,
base cases, and hypothesis-sharpness counterexamples under standard Lean axioms, and formalizes the
Poór–Rinot construction (*A Shelah group in ZFC*, *Forum of Mathematics, Pi* 13 (2025),
Theorem 5.1, Corollary 5.7, and Lemma 5.21) as a single megatheorem. Countable-subgroup
conjugate avoidance is deduced from the trivial centre and the Shelah property.

## Main declarations

* `Group.setPow`: $n$-fold pointwise subset product $A^n \subseteq G$ via `n`-step recursion.
* `Group.IsShelahGroup`: predicate asserting $n > 0$ and $A^n = \mathrm{Set.univ}$ for every
  subset $A \subseteq G$ with `Cardinal.mk A = Cardinal.mk G`.
* `Group.isShelahGroup_iff`, `Group.IsShelahGroup.pos`, `Group.IsShelahGroup.setPow_eq_univ`,
  `Group.IsShelahGroup.eq_top_of_card_eq`: characterization and basic API for $n$-Shelah groups.
* `Group.isShelahGroup_of_finite`, `Group.isShelahGroup_perm_fin_one`: unconditional finite
  base cases of `Group.IsShelahGroup`.
* `Group.not_isShelahGroup_multiplicative_int`,
  `Group.not_forall_countable_subgroup_conj_disjoint_of_commGroup`,
  `Group.not_forall_groupPolynomial_nonroot_of_finite`,
  `Group.forall_groupPolynomial_nonroot_multiplicative_int`: unconditional sharpness and
  separation witnesses under standard Lean axioms.
* `Group.exists_poor_rinot_shelah_group`: consequence of `exists_poor_rinot_centerless_group`
  pillar giving, in every universe `u`, a `10120`-Shelah group `G : Type u` of
  cardinality `ℵ₁` in which every countable subgroup `H` has a conjugate `g * H * g⁻¹`
  intersecting `H` trivially and every finite family of group polynomials not vanishing at `1`
  admits a non-identity common non-root.
* `Group.exists_shelahGroup_aleph_one`: `@[megatheorem_corollary]` extracting the pure
  group-theoretic existence of a `10120`-Shelah group of cardinality `ℵ₁`.

## References

* S. Bardyla, L. Elliott, J. D. Mitchell, Y. Péresse, *A note on intrinsic topologies of
  groups*, arXiv:2506.11500 (2025) (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Set

namespace Group

section Shelah

variable {G : Type*} [Group G]

/-- Pointwise $n$-fold product $A^n \subseteq G$ for a subset $A \subseteq G$, defined
recursively without requiring `Pointwise` scoped instances on `Set G`. -/
def setPow (A : Set G) : ℕ → Set G
  | 0 => {1}
  | n + 1 => {z : G | ∃ x ∈ setPow A n, ∃ a ∈ A, z = x * a}

/-- Unfolding lemma for `Group.setPow` at `0`. -/
@[simp, grind =]
theorem setPow_zero (A : Set G) : setPow A 0 = {1} :=
  rfl

/-- Unfolding lemma for `Group.setPow` at `n + 1`. -/
@[simp, grind =]
theorem setPow_succ (A : Set G) (n : ℕ) :
    setPow A (n + 1) = {z : G | ∃ x ∈ setPow A n, ∃ a ∈ A, z = x * a} :=
  rfl

/-- Membership in `setPow A (n + 1)` splits into a prefix product in `setPow A n` and an
element of `A`. -/
theorem mem_setPow_succ_iff {A : Set G} {n : ℕ} {z : G} :
    z ∈ setPow A (n + 1) ↔ ∃ x ∈ setPow A n, ∃ a ∈ A, z = x * a :=
  Iff.rfl

/-- One-fold subset product equals `A` itself. -/
theorem setPow_one (A : Set G) : setPow A 1 = A := by
  ext z
  simp [setPow_succ, setPow_zero]

/-- Monotonicity of `Group.setPow` in the subset `A`. -/
theorem setPow_mono {A B : Set G} (hAB : A ⊆ B) : ∀ n : ℕ, setPow A n ⊆ setPow B n
  | 0 => Subset.rfl
  | n + 1 => by
    rintro z ⟨x, hx, a, ha, rfl⟩
    exact ⟨x, setPow_mono hAB n hx, a, hAB ha, rfl⟩

/-- Pointwise product of `setPow A m` and `setPow A n` lies inside `setPow A (m + n)`. -/
theorem mul_mem_setPow {A : Set G} :
    ∀ m n : ℕ, ∀ {x y : G}, x ∈ setPow A m → y ∈ setPow A n → x * y ∈ setPow A (m + n)
  | m, 0, x, y, hx, hy => by
    rw [setPow_zero, mem_singleton_iff] at hy
    simpa [hy] using hx
  | m, n + 1, x, y, hx, hy => by
    rcases hy with ⟨u, hu, a, ha, rfl⟩
    rw [← mul_assoc]
    exact ⟨x * u, mul_mem_setPow m n hx hu, a, ha, rfl⟩

/-- Any subgroup `H` containing `A` contains `setPow A n` for all `n : ℕ`. -/
theorem setPow_subset_subgroup {A : Set G} (H : Subgroup G) (hA : A ⊆ H) :
    ∀ n : ℕ, setPow A n ⊆ H
  | 0 => fun z hz => by
    rw [setPow_zero, mem_singleton_iff] at hz
    exact hz ▸ H.one_mem
  | n + 1 => by
    rintro z ⟨x, hx, a, ha, rfl⟩
    exact H.mul_mem (setPow_subset_subgroup H hA n hx) (hA ha)

end Shelah

section

/-- A group `G` is **$n$-Shelah** if `n ≥ 1` and for every subset `A ⊆ G` of the same cardinality
as `G` (`#A = #G`), the `n`-fold subset product `setPow A n` equals all of `G`. -/
def IsShelahGroup (G : Type*) [Group G] (n : ℕ) : Prop :=
  0 < n ∧ ∀ A : Set G, #A = #G → setPow A n = Set.univ

/-- Unfolding lemma for `Group.IsShelahGroup`. -/
theorem isShelahGroup_def (G : Type*) [Group G] (n : ℕ) :
    IsShelahGroup G n ↔ 0 < n ∧ ∀ A : Set G, #A = #G → setPow A n = Set.univ :=
  Iff.rfl

/-- Characterization of `Group.IsShelahGroup`. -/
@[simp, grind =]
theorem isShelahGroup_iff (G : Type*) [Group G] (n : ℕ) :
    IsShelahGroup G n ↔ 0 < n ∧ ∀ A : Set G, #A = #G → setPow A n = Set.univ :=
  Iff.rfl

section

variable {G : Type*} [Group G]

/-- Any $n$-Shelah group has positive parameter $n > 0$. -/
theorem IsShelahGroup.pos {n : ℕ} (h : IsShelahGroup G n) : 0 < n :=
  h.1

/-- For any subset $A \subseteq G$ of cardinality $\#G$ in an $n$-Shelah group, $A^n = G$. -/
theorem IsShelahGroup.setPow_eq_univ {n : ℕ} (h : IsShelahGroup G n) {A : Set G}
    (hA : #A = #G) : setPow A n = Set.univ :=
  h.2 A hA

/-- Any $n$-Shelah group admits no proper subgroup of the same cardinality as `G`. -/
theorem IsShelahGroup.eq_top_of_card_eq {n : ℕ} (h : IsShelahGroup G n) {H : Subgroup G}
    (hH : #(H : Set G) = #G) : H = ⊤ := by
  rw [Subgroup.eq_top_iff']
  intro g
  have hpow : setPow (H : Set G) n = Set.univ := h.setPow_eq_univ hH
  have hg : g ∈ setPow (H : Set G) n := hpow ▸ mem_univ g
  exact setPow_subset_subgroup H Subset.rfl n hg

end

/-- The additive integers `(Multiplicative ℤ)` are not $n$-Shelah for any $n \in \mathbb{N}$:
the even subgroup has the same cardinality $\aleph_0$ as `Multiplicative ℤ` yet is proper. -/
theorem not_isShelahGroup_multiplicative_int (n : ℕ) :
    ¬ IsShelahGroup (Multiplicative ℤ) n := by
  intro h
  let E : Subgroup (Multiplicative ℤ) :=
    { carrier := {x | ∃ k : ℤ, Multiplicative.toAdd x = 2 * k}
      one_mem' := ⟨0, by simp⟩
      mul_mem' := by
        rintro x y ⟨k, hk⟩ ⟨l, hl⟩
        refine ⟨k + l, ?_⟩
        simp only [toAdd_mul]
        omega
      inv_mem' := by
        rintro x ⟨k, hk⟩
        refine ⟨-k, ?_⟩
        simp only [toAdd_inv]
        omega }
  have hcard : #(E : Set (Multiplicative ℤ)) = #(Multiplicative ℤ) := by
    apply le_antisymm
    · exact Cardinal.mk_set_le _
    · have hinj : Function.Injective (fun k : ℤ =>
          (⟨Multiplicative.ofAdd (2 * k), ⟨k, by simp⟩⟩ : (E : Set (Multiplicative ℤ)))) := by
        intro a b hab
        have hval := congrArg (fun z => Multiplicative.toAdd z.val) hab
        simp only [toAdd_ofAdd] at hval
        omega
      have hle : #ℤ ≤ #(E : Set (Multiplicative ℤ)) := Cardinal.mk_le_of_injective hinj
      simpa using hle
  have htop := h.eq_top_of_card_eq hcard
  have hmem : Multiplicative.ofAdd (1 : ℤ) ∈ E := by
    rw [htop]
    trivial
  rcases hmem with ⟨k, hk⟩
  simp only [toAdd_ofAdd] at hk
  omega

/-- The trivial group `Equiv.Perm (Fin 1)` is $n$-Shelah for every $n \ge 1$. -/
theorem isShelahGroup_perm_fin_one (n : ℕ) (hn : 0 < n) :
    IsShelahGroup (Equiv.Perm (Fin 1)) n := by
  refine ⟨hn, fun A hA => ?_⟩
  ext x
  simp only [mem_univ, iff_true]
  have hAne : A.Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    subst hemp
    have h0 : #(∅ : Set (Equiv.Perm (Fin 1))) = 0 := by simp
    rw [h0, eq_comm, Cardinal.mk_eq_zero_iff] at hA
    exact isEmpty_iff.mp hA 1
  rcases hAne with ⟨a, ha⟩
  have ha1 : a = 1 := Subsingleton.elim a 1
  have hx1 : x = 1 := Subsingleton.elim x 1
  rw [hx1]
  clear x hx1 hA
  induction n with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simpa [ha1] using ha
    · exact ⟨1, ih hm, a, ha, by simp [ha1]⟩

/-- Every finite group `G` is $n$-Shelah for every $n \ge 1$, since any subset `A ⊆ G` of the same
cardinality as `G` equals `Set.univ`. -/
theorem isShelahGroup_of_finite {G : Type*} [Group G] [Finite G] {n : ℕ} (hn : 0 < n) :
    IsShelahGroup G n := by
  classical
  refine ⟨hn, fun A hA => ?_⟩
  let : Fintype G := Fintype.ofFinite G
  have hAfin : A.Finite := Set.toFinite A
  let S : Finset G := hAfin.toFinset
  have hScard : (S.card : Cardinal) = (Fintype.card G : Cardinal) := by
    calc (S.card : Cardinal) = #(S : Set G) := by simp
      _ = #A := by simp [S]
      _ = #G := hA
      _ = (Fintype.card G : Cardinal) := Cardinal.mk_fintype G
  have hS : S = Finset.univ := Finset.eq_univ_of_card S (Nat.cast_inj.mp hScard)
  have hAuniv : A = Set.univ := by
    rw [← Set.Finite.coe_toFinset hAfin]
    change (S : Set G) = Set.univ
    rw [hS, Finset.coe_univ]
  rw [hAuniv]
  ext z
  simp only [mem_univ, iff_true]
  clear hA hScard hS hAuniv S hAfin A
  induction n generalizing z with
  | zero => exact absurd hn (lt_irrefl 0)
  | succ m ih =>
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact ⟨1, by simp, z, mem_univ z, (one_mul z).symm⟩
    · exact ⟨1, ih hm 1, z, mem_univ z, (one_mul z).symm⟩

private theorem countable_conjugator_fiber {G : Type*} [Group G] {a : G}
    (hc : (Subgroup.centralizer ({a} : Set G) : Set G).Countable) (b : G) :
    {g : G | (MulAut.conj g) a = b}.Countable := by
  rcases ({g : G | (MulAut.conj g) a = b} : Set G).eq_empty_or_nonempty with he | ⟨u, hu⟩
  · rw [he]
    exact countable_empty
  refine Set.MapsTo.countable_of_injOn (f := fun g : G ↦ u⁻¹ * g) ?_
    (fun _ _ _ _ hg ↦ mul_left_cancel hg) hc
  intro g hg
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  change (u⁻¹ * g) * a = a * (u⁻¹ * g)
  have h : g * a * g⁻¹ = u * a * u⁻¹ := hg.trans hu.symm
  simpa [mul_assoc] using congrArg (fun v : G ↦ u⁻¹ * v * g) h

/-- In a centre-free Shelah group of cardinality `ℵ₁`, every countable subgroup has a conjugate
intersecting it trivially. The bad conjugators form a countable union of cosets of proper
centralizers; a proper subgroup of such a Shelah group is countable. -/
theorem IsShelahGroup.exists_disjoint_conjugate_of_countable
    {G : Type*} [Group G] {n : ℕ} (hS : IsShelahGroup G n) (hcard : #G = ℵ₁)
    (hZ : Subgroup.center G = ⊥) (H : Subgroup G) [Countable H] :
    ∃ g : G, H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥ := by
  classical
  let bad (a b : H) : Set G := {g : G | (a : G) ≠ 1 ∧ (MulAut.conj g) (a : G) = (b : G)}
  have hc (a b : H) : (bad a b).Countable := by
    by_cases ha : (a : G) = 1
    · exact countable_empty.mono (fun _ hg ↦ False.elim (hg.1 ha))
    let C := Subgroup.centralizer ({(a : G)} : Set G)
    have hC : C ≠ ⊤ := by
      intro ht
      have hmem := (Subgroup.centralizer_eq_top_iff_subset.mp ht) (mem_singleton (a : G))
      exact ha (Subgroup.mem_bot.mp (hZ ▸ hmem))
    have hlt : #(C : Set G) < #G :=
      lt_of_le_of_ne (Cardinal.mk_set_le _) (fun h ↦ hC (hS.eq_top_of_card_eq h))
    have hcount := Cardinal.le_aleph0_iff_set_countable.mp
      (Cardinal.lt_aleph_one_iff.mp (hcard ▸ hlt))
    exact (countable_conjugator_fiber hcount (b : G)).mono fun _ hg ↦ hg.2
  let B : Set G := ⋃ a : H, ⋃ b : H, bad a b
  have hB : B.Countable := countable_iUnion fun a ↦ countable_iUnion (hc a)
  have hnot : B ≠ Set.univ := by
    intro hall
    have hcG := Cardinal.mk_le_aleph0_iff.mpr (countable_univ_iff.mp (hall ▸ hB))
    exact Cardinal.aleph0_lt_aleph_one.not_ge (hcard ▸ hcG)
  obtain ⟨g, hg⟩ := (Set.ne_univ_iff_exists_notMem B).mp hnot
  refine ⟨g, le_antisymm ?_ bot_le⟩
  rintro x ⟨hx, a, haH, hax⟩
  by_contra hxb
  have ha1 : a ≠ 1 := fun ha ↦ hxb (Subgroup.mem_bot.mpr (by simpa [ha] using hax.symm))
  exact hg (mem_iUnion.mpr ⟨⟨a, haH⟩, mem_iUnion.mpr ⟨⟨x, hx⟩, ha1, hax⟩⟩)


/-- The conjugate-avoidance property forces the centre to be trivial, since each central
element belongs to a countable cyclic subgroup and is fixed by all conjugations. -/
theorem center_eq_bot_of_countable_subgroup_conj_disjoint {G : Type*} [Group G]
    (h : ∀ H : Subgroup G, Countable H →
      ∃ g : G, H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥) : Subgroup.center G = ⊥ := by
  refine le_antisymm ?_ bot_le
  intro a ha
  obtain ⟨g, hg⟩ := h (Subgroup.zpowers a) inferInstance
  have heq : (MulAut.conj g) a = a := by
    rw [MulAut.conj_apply, Subgroup.mem_center_iff.mp ha g, mul_inv_cancel_right]
  have hmem : a ∈ Subgroup.zpowers a ⊓ (Subgroup.zpowers a).map (MulAut.conj g).toMonoidHom :=
    ⟨Subgroup.mem_zpowers a, a, Subgroup.mem_zpowers a, heq⟩
  exact hg ▸ hmem

/-- No nontrivial commutative group `A` satisfies the countable-subgroup conjugate-disjointness
property: for any `a ≠ 1`, the cyclic subgroup `Subgroup.zpowers a` is countable and invariant
under every conjugation. -/
theorem not_forall_countable_subgroup_conj_disjoint_of_commGroup
    {A : Type*} [CommGroup A] [Nontrivial A] :
    ¬ (∀ H : Subgroup A, Countable H →
      ∃ g : A, H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥) := by
  intro h
  have hZ := center_eq_bot_of_countable_subgroup_conj_disjoint h
  obtain ⟨a, ha⟩ := exists_ne (1 : A)
  have hmem := Subgroup.mem_center_iff.mpr (fun g : A ↦ mul_comm g a)
  exact ha (Subgroup.mem_bot.mp (hZ ▸ hmem))

/-- Every finite group `G` fails the finite group-polynomial common non-root property:
enumerating `G \ {1}` gives finitely many degree-`1` polynomials `x * a⁻¹` that all avoid `1` at
`x = 1` yet jointly eliminate every `x ≠ 1` (vacuously with `0` polynomials when `G` is
trivial). -/
theorem not_forall_groupPolynomial_nonroot_of_finite
    {G : Type*} [Group G] [Finite G] :
    ¬ (∀ (n : ℕ) (ps : Fin n → GroupPolynomial G),
      (∀ i : Fin n, (ps i).eval 1 ≠ 1) →
      ∃ x : G, x ≠ 1 ∧ ∀ i : Fin n, (ps i).eval x ≠ 1) := by
  classical
  intro h
  let : Fintype G := Fintype.ofFinite G
  let S : Finset G := Finset.univ.erase 1
  let e : Fin S.card ≃ S := S.equivFin.symm
  let ps : Fin S.card → GroupPolynomial G :=
    fun i => GroupPolynomial.mulRight (GroupPolynomial.id G) (e i).val⁻¹
  have h1 : ∀ i : Fin S.card, (ps i).eval 1 ≠ 1 := by
    intro i heq
    simp only [ps, GroupPolynomial.eval_mulRight, GroupPolynomial.eval_id, one_mul,
      inv_eq_one] at heq
    exact (Finset.mem_erase.mp (e i).property).1 heq
  obtain ⟨x, hx1, hxall⟩ := h S.card ps h1
  have hxS : x ∈ S := Finset.mem_erase.mpr ⟨hx1, Finset.mem_univ x⟩
  let i : Fin S.card := S.equivFin ⟨x, hxS⟩
  have hei : (e i).val = x := congrArg Subtype.val (S.equivFin.symm_apply_apply ⟨x, hxS⟩)
  exact hxall i (by simp [ps, hei])

private def maxNatAbs : ∀ {n : ℕ}, (Fin n → Multiplicative ℤ) → ℕ
  | 0, _ => 0
  | _ + 1, a => max (Multiplicative.toAdd (a 0)).natAbs (maxNatAbs (fun i => a i.succ))

private lemma natAbs_le_maxNatAbs :
    ∀ {n : ℕ} (a : Fin n → Multiplicative ℤ) (i : Fin n),
      (Multiplicative.toAdd (a i)).natAbs ≤ maxNatAbs a
  | 0, _, i => Fin.elim0 i
  | _ + 1, a, i => by
    refine Fin.cases (le_max_left _ _) (fun j => ?_) i
    exact (natAbs_le_maxNatAbs (fun k => a k.succ) j).trans (le_max_right _ _)

/-- Over `Multiplicative ℤ`, every finite family of group polynomials not vanishing at `1`
admits a non-identity common non-root. -/
theorem forall_groupPolynomial_nonroot_multiplicative_int
    (n : ℕ) (ps : Fin n → GroupPolynomial (Multiplicative ℤ))
    (h1 : ∀ i : Fin n, (ps i).eval 1 ≠ 1) :
    ∃ x : Multiplicative ℤ, x ≠ 1 ∧ ∀ i : Fin n, (ps i).eval x ≠ 1 := by
  choose a k _ hform using fun i : Fin n => (ps i).exists_commGroup_normalForm
  let M : ℕ := maxNatAbs a + 1
  let x : Multiplicative ℤ := Multiplicative.ofAdd (M : ℤ)
  refine ⟨x, ?_, fun i heq => ?_⟩
  · intro hx1
    have hM0 : (M : ℤ) = 0 := by simpa [x] using congrArg Multiplicative.toAdd hx1
    omega
  · have hadd : Multiplicative.toAdd (a i) + k i * (M : ℤ) = 0 := by
      have h0 : Multiplicative.toAdd ((ps i).eval x) = 0 := by
        simpa using congrArg Multiplicative.toAdd heq
      rw [hform i x, toAdd_mul, toAdd_zpow, smul_eq_mul] at h0
      simpa [x] using h0
    have ha0 : Multiplicative.toAdd (a i) ≠ 0 := by
      intro ha
      apply h1 i
      rw [hform i 1, one_zpow, mul_one]
      exact Multiplicative.toAdd.injective (by simpa using ha)
    by_cases hk0 : k i = 0
    · simp only [hk0, zero_mul, add_zero] at hadd
      exact ha0 hadd
    · have hle : (Multiplicative.toAdd (a i)).natAbs ≤ maxNatAbs a :=
        natAbs_le_maxNatAbs a i
      have hkm : M ≤ (k i * (M : ℤ)).natAbs := by
        rw [Int.natAbs_mul, Int.natAbs_natCast]
        exact Nat.le_mul_of_pos_left M (Int.natAbs_pos.mpr hk0)
      have heq_neg : Multiplicative.toAdd (a i) = -(k i * (M : ℤ)) :=
        eq_neg_of_add_eq_zero_left hadd
      have heq_abs : (Multiplicative.toAdd (a i)).natAbs = (k i * (M : ℤ)).natAbs := by
        rw [heq_neg, Int.natAbs_neg]
      omega

end

section PoorRinotMegatheorem

universe u

/-- The group constructed by Poór and Rinot, *A Shelah group in ZFC*, Forum Math. Pi 13
(2025), e13, DOI: 10.1017/fmp.2025.5, Theorem 5.1, Corollary 5.7 and Lemma 5.21.
Its malnormal filtration implies that the centre is trivial: a central element in a
filtration term remains fixed by conjugation by an element of the next term outside it.
The polynomial clause records the nonalgebraicity of the complement of the identity. -/
megatheorem exists_poor_rinot_centerless_group :
    ∃ (G : Type u) (_ : Group G),
      #G = Cardinal.aleph 1 ∧
      IsShelahGroup G 10120 ∧
      Subgroup.center G = ⊥ ∧
      (∀ (n : ℕ) (ps : Fin n → GroupPolynomial G),
        (∀ i : Fin n, (ps i).eval 1 ≠ 1) →
        ∃ x : G, x ≠ 1 ∧ ∀ i : Fin n, (ps i).eval x ≠ 1)

/-- The Poór–Rinot group also admits a trivially intersecting conjugate of each countable
subgroup. Unlike the existence of the group and its polynomial property, this clause follows
from the trivial centre, cardinality and Shelah property alone. -/
@[megatheorem_corollary]
theorem exists_poor_rinot_shelah_group :
    ∃ (G : Type u) (_ : Group G),
      #G = Cardinal.aleph 1 ∧
      IsShelahGroup G 10120 ∧
      (∀ H : Subgroup G, Countable H →
        ∃ g : G, H ⊓ Subgroup.map (MulAut.conj g).toMonoidHom H = ⊥) ∧
      (∀ (n : ℕ) (ps : Fin n → GroupPolynomial G),
        (∀ i : Fin n, (ps i).eval 1 ≠ 1) →
        ∃ x : G, x ≠ 1 ∧ ∀ i : Fin n, (ps i).eval x ≠ 1) := by
  obtain ⟨G, hG, hcard, hS, hZ, hp⟩ := exists_poor_rinot_centerless_group.{u}
  exact ⟨G, hG, hcard, hS, fun H _ ↦ hS.exists_disjoint_conjugate_of_countable hcard hZ H, hp⟩

/-- **Poór–Rinot ZFC Shelah-group existence (pure group-theoretic form)** (M. Poór and A. Rinot,
*A Shelah group in ZFC*, Forum Math. Pi 13 (2025), e13): there exists a
`10120`-Shelah group `G : Type u` of cardinality `ℵ₁`. -/
@[megatheorem_corollary]
theorem exists_shelahGroup_aleph_one :
    ∃ (G : Type u) (_ : Group G), #G = Cardinal.aleph 1 ∧ IsShelahGroup G 10120 := by
  obtain ⟨G, hG, hcard, hShelah, _, _⟩ := exists_poor_rinot_shelah_group.{u}
  exact ⟨G, hG, hcard, hShelah⟩

end PoorRinotMegatheorem

end Group
