/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

public import Mathlib.SetTheory.Cardinal.Regular
public import Mathlib.Topology.Bases

import Mathlib.SetTheory.Cardinal.Pigeonhole
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Constructions

/-!
# Shanin's $\Delta$-System Lemma and Efimov's Coordinate Support Theorem

This module proves Shanin's generalized $\Delta$-system lemma for arbitrary regular uncountable
cardinals $\kappa > \aleph_0$ and Efimov's coordinate support theorem (1965): in an arbitrary
product $\prod_{a \in A} F_a$ of second-countable topological spaces, every closed subset $P$
that is locally $\lambda$-supported for an infinite cardinal $\lambda \ge \aleph_0$ (for example,
any closed $G_\lambda$-subset of a product of compact second-countable spaces) admits a global
coordinate support $B \subseteq A$ with $\#B \le \lambda$ satisfying
$\pi_B^{-1}(\pi_B(P)) = P$. We also include the companion finite-support theorem for clopen
subsets of products of compact spaces and a non-degenerate witness on the uncountable Cantor cube
`Set ℕ → Bool`. All results are proved under standard Lean axioms.

## References

- N. A. Shanin, *On the product of topological spaces*, Trudy Mat. Inst. Steklov. 24 (1948),
  1–112.
- B. A. Efimov, *Dyadic bicompacta*, Trudy Moskov. Mat. Obshch. 14 (1965), 211–247.
- R. Engelking, *General Topology*, Heldermann Verlag, Berlin, 1989.
* E. Shchepin, V. Valov, *On homogeneity of Cantor cubes*, arXiv:2109.07214 (2021) (source
  licensed under CC0 1.0).

## Main declarations

- `TopologicalSpace.exists_deltaSystem_of_isRegular`: Shanin's $\Delta$-system lemma for regular
  uncountable cardinals $\kappa > \aleph_0$.
- `TopologicalSpace.exists_card_le_support_of_isClosed_locally_supported`: Efimov's coordinate
  support theorem for closed locally $\lambda$-supported subsets of products of second-countable
  spaces.
- `TopologicalSpace.exists_card_le_preimage_image_domRestrict_eq`: projection-preimage
  characterization $\pi_B^{-1}(\pi_B(P)) = P$ with $\#B \le \lambda$.
- `TopologicalSpace.exists_finite_support_of_isClopen`: finite coordinate support for clopen
  subsets of products of compact spaces.
- `TopologicalSpace.exists_nontrivial_efimov_support_witness`: non-degenerate witness on the
  uncountable Cantor cube `Set ℕ → Bool`.
-/

public section

open Cardinal Ordinal Set

namespace TopologicalSpace

universe u

private lemma mk_Iio_ord_toType_le {κ : Cardinal.{u}} (α : (Order.succ κ).ord.ToType) :
    #(Set.Iio α) ≤ κ := by
  let e := (Ordinal.ToType.mk (o := (Order.succ κ).ord)).symm
  have hinj : Function.Injective (fun p : ULift.{u + 1} (Set.Iio α) ↦
      (⟨(e p.down.val).val, e.strictMono p.down.property⟩ : Set.Iio (e α).val)) := fun _ _ h ↦
    ULift.ext (Subtype.ext (e.injective (Subtype.ext
      (congrArg (fun q : Set.Iio (e α).val ↦ q.val) h))))
  exact Cardinal.lift_le.mp <| (Cardinal.mk_le_of_injective hinj).trans <|
    (Ordinal.cardinalMk_Iio (e α).val).trans_le <|
      Cardinal.lift_le.mpr (Order.lt_succ_iff.mp (Cardinal.lt_ord.mp (e α).property))

private lemma mk_Iic_ord_toType_le {κ : Cardinal.{u}} (hκ : ℵ₀ ≤ κ)
    (α : (Order.succ κ).ord.ToType) : #(Set.Iic α) ≤ κ := by
  have hcov : Set.Iic α ⊆ Set.Iio α ∪ {α} := fun β hβ ↦ by
    rcases lt_or_eq_of_le (Set.mem_Iic.mp hβ) with hlt | rfl
    · exact Or.inl hlt
    · exact Or.inr rfl
  calc #(Set.Iic α)
      ≤ #(Set.Iio α ∪ {α} : Set _) := Cardinal.mk_le_mk_of_subset hcov
    _ ≤ #(Set.Iio α) + #({α} : Set _) := Cardinal.mk_union_le _ _
    _ ≤ κ + 1 := add_le_add (mk_Iio_ord_toType_le α) (by simp)
    _ = κ := Cardinal.add_eq_left hκ (Cardinal.one_le_aleph0.trans hκ)

private lemma mk_iUnion_le_of_card_le {ι α : Type u} {κ : Cardinal.{u}}
    (hκ : ℵ₀ ≤ κ) (hι : #ι ≤ κ) {f : ι → Set α} (hf : ∀ i, #(f i) ≤ κ) :
    #(⋃ i, f i) ≤ κ :=
  Cardinal.mk_iUnion_le_sum_mk.trans <|
    ((Cardinal.sum_le_sum _ _ hf).trans_eq (Cardinal.sum_const' _ _)).trans <|
      (mul_le_mul' hι le_rfl).trans_eq (Cardinal.mul_eq_self hκ)

private lemma exists_pairwise_disjoint_of_card_lt {A : Type*} {I : Type u}
    {κ : Cardinal.{u}} (hreg : κ.IsRegular) {S : Set I} (hS : κ ≤ #S)
    {E : I → Finset A} (hne : ∀ i ∈ S, (E i).Nonempty)
    (hpt : ∀ a : A, #{i ∈ S | a ∈ E i} < κ) :
    ∃ J ⊆ S, κ ≤ #J ∧ J.Pairwise fun i j ↦ Disjoint (E i) (E j) := by
  let P : Set (Set I) := {J : Set I | J ⊆ S ∧ J.Pairwise fun i j ↦ Disjoint (E i) (E j)}
  have hchain : ∀ c ⊆ P, IsChain (· ⊆ ·) c → ∃ ub ∈ P, ∀ s ∈ c, s ⊆ ub := by
    intro c hc hch
    refine ⟨⋃₀ c, ⟨Set.sUnion_subset fun s hs ↦ (hc hs).1, ?_⟩,
      fun s hs ↦ Set.subset_sUnion_of_mem hs⟩
    rintro i ⟨s₁, hs₁, hi⟩ j ⟨s₂, hs₂, hj⟩ hij
    rcases hch.total hs₁ hs₂ with hle | hle
    · exact (hc hs₂).2 (hle hi) hj hij
    · exact (hc hs₁).2 hi (hle hj) hij
  obtain ⟨J, hJmax⟩ := zorn_subset P hchain
  obtain ⟨hJS, hJdisj⟩ := hJmax.prop
  refine ⟨J, hJS, ?_, hJdisj⟩
  by_contra! hJlt
  let T : I → Set I := fun j ↦ {i ∈ S | ¬ Disjoint (E i) (E j)}
  have hT_lt : ∀ j : I, #(T j) < κ := by
    intro j
    have hT_cov : T j ⊆ ⋃ a ∈ (E j : Set A), {i ∈ S | a ∈ E i} := by
      rintro i ⟨hiS, hnd⟩
      obtain ⟨a, hai, haj⟩ := Finset.not_disjoint_iff.mp hnd
      exact Set.mem_biUnion haj ⟨hiS, hai⟩
    have hfin_lt : ∀ F : Finset A, #(⋃ a ∈ (F : Set A), {i ∈ S | a ∈ E i}) < κ := by
      classical
      intro F
      induction F using Finset.induction with
      | empty => simpa using hreg.pos
      | @insert a F ha ih =>
        have heq : (⋃ x ∈ ((insert a F : Finset A) : Set A), {i ∈ S | x ∈ E i}) =
            {i ∈ S | a ∈ E i} ∪ ⋃ x ∈ (F : Set A), {i ∈ S | x ∈ E i} := by
          ext i
          simp
        rw [heq]
        exact (Cardinal.mk_union_le _ _).trans_lt
          (Cardinal.add_lt_of_lt hreg.aleph0_le (hpt a) ih)
    exact (Cardinal.mk_le_mk_of_subset hT_cov).trans_lt (hfin_lt (E j))
  have hScov : S ⊆ ⋃ j : ↥J, T j.val := by
    intro i hiS
    by_cases hiJ : i ∈ J
    · refine Set.mem_iUnion.mpr ⟨⟨i, hiJ⟩, hiS, ?_⟩
      intro hd
      obtain ⟨a, ha⟩ := hne i hiS
      exact (Finset.disjoint_left.mp hd ha) ha
    · have hnotP : insert i J ∉ P := fun hins ↦
        hiJ (hJmax.le_of_ge hins (Set.subset_insert i J) (Set.mem_insert i J))
      have hnot_pw : ¬ (insert i J).Pairwise fun a b ↦ Disjoint (E a) (E b) :=
        fun hpw ↦ hnotP ⟨Set.insert_subset hiS hJS, hpw⟩
      rw [Set.pairwise_insert] at hnot_pw
      push Not at hnot_pw
      obtain ⟨j, hjJ, -, hnd⟩ := hnot_pw hJdisj
      exact Set.mem_iUnion.mpr ⟨⟨j, hjJ⟩, hiS, fun hd ↦ hnd hd hd.symm⟩
  have hUn_lt : #(⋃ j : ↥J, T j.val) < κ :=
    (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg hJlt).mpr fun j ↦ hT_lt j.val
  exact not_lt_of_ge (hS.trans (Cardinal.mk_le_mk_of_subset hScov)) hUn_lt

private lemma exists_deltaSystem_of_card_eq {A : Type*} [DecidableEq A] {I : Type u}
    {κ : Cardinal.{u}} (hreg : κ.IsRegular) :
    ∀ (n : ℕ) {S : Set I} (E : I → Finset A), κ ≤ #S → (∀ i ∈ S, (E i).card = n) →
      ∃ J ⊆ S, ∃ R : Finset A, κ ≤ #J ∧ J.Pairwise fun i j ↦ E i ∩ E j = R
  | 0, S, E, hS, hcard => by
    refine ⟨S, Subset.rfl, ∅, hS, fun i hi j _ _ ↦ ?_⟩
    dsimp only
    rw [Finset.card_eq_zero.mp (hcard i hi), Finset.empty_inter]
  | n + 1, S, E, hS, hcard => by
    by_cases hpt : ∀ a : A, #{i ∈ S | a ∈ E i} < κ
    · have hne : ∀ i ∈ S, (E i).Nonempty := fun i hi ↦
        Finset.card_pos.mp (hcard i hi ▸ Nat.succ_pos n)
      obtain ⟨J, hJS, hJκ, hJdisj⟩ := exists_pairwise_disjoint_of_card_lt hreg hS hne hpt
      exact ⟨J, hJS, ∅, hJκ, fun i hi j hj hij ↦
        Finset.disjoint_iff_inter_eq_empty.mp (hJdisj hi hj hij)⟩
    · push Not at hpt
      obtain ⟨a, ha⟩ := hpt
      let S' : Set I := {i ∈ S | a ∈ E i}
      let E' : I → Finset A := fun i ↦ (E i).erase a
      have hcard' : ∀ i ∈ S', (E' i).card = n := fun i hi ↦ by
        rw [Finset.card_erase_of_mem hi.2, hcard i hi.1, Nat.add_sub_cancel]
      obtain ⟨J, hJS', R', hJκ, hJpw⟩ :=
        exists_deltaSystem_of_card_eq hreg n E' ha hcard'
      refine ⟨J, hJS'.trans fun _ h ↦ h.1, insert a R', hJκ, fun i hi j hj hij ↦ ?_⟩
      dsimp only
      have hai : a ∈ E i := (hJS' hi).2
      have haj : a ∈ E j := (hJS' hj).2
      have hpw : E' i ∩ E' j = R' := hJpw hi hj hij
      rw [← Finset.insert_erase hai, ← Finset.insert_erase haj,
        ← Finset.insert_inter_distrib, hpw]

/-- **Shanin's Generalized $\Delta$-System Lemma**: for any regular uncountable cardinal
`κ > ℵ₀`, index type `I` with `#I = κ`, and family `E : I → Finset A` of finite subsets of `A`,
there exist a subset `J : Set I` with `#J = κ` and a root `R : Finset A` such that
`E i ∩ E j = R` for all distinct `i, j ∈ J`. -/
theorem exists_deltaSystem_of_isRegular {A : Type*} [DecidableEq A] {κ : Cardinal.{u}}
    (hreg : κ.IsRegular) (hunc : ℵ₀ < κ) {I : Type u} (hI : #I = κ) (E : I → Finset A) :
    ∃ (J : Set I) (R : Finset A), #J = κ ∧ J.Pairwise fun i j ↦ E i ∩ E j = R := by
  have hex : ∃ n : ℕ, κ ≤ #{i : I | (E i).card = n} := by
    by_contra! hlt
    have hcov : (Set.univ : Set I) = ⋃ n : ULift.{u, 0} ℕ, {i : I | (E i).card = n.down} := by
      ext i
      simp
    have hlt_univ : #(Set.univ : Set I) < κ := by
      rw [hcov]
      exact (Cardinal.card_iUnion_lt_iff_forall_of_isRegular hreg (by simpa using hunc)).mpr
        fun n ↦ hlt n.down
    rw [Cardinal.mk_univ, hI] at hlt_univ
    exact lt_irrefl κ hlt_univ
  obtain ⟨n, hn⟩ := hex
  obtain ⟨J, -, R, hJge, hJpw⟩ :=
    exists_deltaSystem_of_card_eq hreg n E hn fun _ h ↦ h
  have hJle : #J ≤ κ := hI ▸ Cardinal.mk_set_le J
  exact ⟨J, R, le_antisymm hJle hJge, hJpw⟩

/-- **Efimov's Coordinate Support Theorem (1965)**: in a product `∀ a : A, F a` of
second-countable topological spaces, if a closed subset `P` is locally `lam`-supported for an
infinite cardinal `lam ≥ ℵ₀`, then `P` admits a global coordinate support `B : Set A` with
`#B ≤ lam`. -/
theorem exists_card_le_support_of_isClosed_locally_supported {A : Type u} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, SecondCountableTopology (F a)]
    {P : Set (∀ a : A, F a)} (hP : IsClosed P) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hloc : ∀ x ∈ P, ∃ S : Set A, #S ≤ lam ∧
      ∀ y : ∀ a : A, F a, S.domRestrict y = S.domRestrict x → y ∈ P) :
    ∃ B : Set A, #B ≤ lam ∧
      ∀ x ∈ P, ∀ y : ∀ a : A, F a, B.domRestrict y = B.domRestrict x → y ∈ P := by
  classical
  by_contra! hcontra
  let κ : Cardinal.{u} := Order.succ lam
  have hκ_unc : ℵ₀ < κ := hlam.trans_lt (Order.lt_succ lam)
  have hκ_reg : κ.IsRegular := Cardinal.isRegular_succ hlam
  let I : Type u := κ.ord.ToType
  have hI : #I = κ := Cardinal.mk_ord_toType κ
  let basisOpen_of_notMem : ∀ y : ∀ a, F a, y ∉ P →
      ∃ (E : Finset A) (U : ∀ a : A, Set (F a)),
        (∀ a ∈ E, U a ∈ countableBasis (F a) ∧ y a ∈ U a) ∧
        ∀ z : ∀ a, F a, (∀ a ∈ E, z a ∈ U a) → z ∉ P := by
    intro y hyP
    obtain ⟨E, V, hV, hVP⟩ := isOpen_pi_iff.mp hP.isOpen_compl y hyP
    have hU : ∀ a : A, ∃ W : Set (F a),
        (a ∈ E → W ∈ countableBasis (F a) ∧ y a ∈ W ∧ W ⊆ V a) := by
      intro a
      by_cases ha : a ∈ E
      · obtain ⟨W, hWbas, hyW, hWV⟩ :=
          (isBasis_countableBasis (F a)).isOpen_iff.mp (hV a ha).1 (y a) (hV a ha).2
        exact ⟨W, fun _ ↦ ⟨hWbas, hyW, hWV⟩⟩
      · exact ⟨Set.univ, fun h ↦ absurd h ha⟩
    choose U hU using hU
    refine ⟨E, U, fun a ha ↦ ⟨(hU a ha).1, (hU a ha).2.1⟩, fun z hz hzP ↦ ?_⟩
    exact hVP (fun a ha ↦ (hU a ha).2.2 (hz a ha)) hzP
  let mkBprev_le : ∀ (α : I) (f : Set.Iio α → {p : Set A × Finset A // #p.1 ≤ lam}),
      #(⋃ β : Set.Iio α, ((f β).val.1 ∪ ((f β).val.2 : Set A))) ≤ lam := fun α f ↦ by
    refine mk_iUnion_le_of_card_le hlam (mk_Iio_ord_toType_le α) fun β ↦ ?_
    have hfin : #((f β).val.2 : Set A) ≤ lam :=
      ((f β).val.2.finite_toSet.countable.le_aleph0).trans hlam
    exact (Cardinal.mk_union_le _ _).trans
      ((add_le_add (f β).property hfin).trans_eq (Cardinal.add_eq_self hlam))
  let step : ∀ α : I, (∀ β : I, β < α → {p : Set A × Finset A // #p.1 ≤ lam}) →
      {p : Set A × Finset A // #p.1 ≤ lam} := fun α rec ↦ by
    let Bprev : Set A :=
      ⋃ β : Set.Iio α, ((rec β.val β.property).val.1 ∪ ((rec β.val β.property).val.2 : Set A))
    let hpair := hcontra Bprev (mkBprev_le α fun β ↦ rec β.val β.property)
    let x := hpair.choose
    let hxP : x ∈ P := hpair.choose_spec.1
    let S := (hloc x hxP).choose
    let hyP : hpair.choose_spec.2.choose ∉ P := hpair.choose_spec.2.choose_spec.2
    let E := (basisOpen_of_notMem hpair.choose_spec.2.choose hyP).choose
    exact ⟨(S, E), (hloc x hxP).choose_spec.1⟩
  let seq : I → {p : Set A × Finset A // #p.1 ≤ lam} := wellFounded_lt.fix step
  have hseq_eq : ∀ α : I, seq α = step α (fun β _ ↦ seq β) :=
    fun α ↦ WellFounded.fix_eq wellFounded_lt step α
  let Bprev : I → Set A :=
    fun α ↦ ⋃ β : Set.Iio α, ((seq β.val).val.1 ∪ ((seq β.val).val.2 : Set A))
  have hBprev_card : ∀ α : I, #(Bprev α) ≤ lam := fun α ↦ mkBprev_le α fun β ↦ seq β.val
  let x : I → ∀ a, F a := fun α ↦ (hcontra (Bprev α) (hBprev_card α)).choose
  let hxP : ∀ α : I, x α ∈ P := fun α ↦ (hcontra (Bprev α) (hBprev_card α)).choose_spec.1
  let y : I → ∀ a, F a := fun α ↦ (hcontra (Bprev α) (hBprev_card α)).choose_spec.2.choose
  have hy_eq : ∀ α : I, (Bprev α).domRestrict (y α) = (Bprev α).domRestrict (x α) :=
    fun α ↦ (hcontra (Bprev α) (hBprev_card α)).choose_spec.2.choose_spec.1
  have hyP : ∀ α : I, y α ∉ P :=
    fun α ↦ (hcontra (Bprev α) (hBprev_card α)).choose_spec.2.choose_spec.2
  let S : I → Set A := fun α ↦ (hloc (x α) (hxP α)).choose
  have hS_card : ∀ α : I, #(S α) ≤ lam := fun α ↦ (hloc (x α) (hxP α)).choose_spec.1
  have hS_supp : ∀ α : I, ∀ z : ∀ a, F a,
      (S α).domRestrict z = (S α).domRestrict (x α) → z ∈ P :=
    fun α ↦ (hloc (x α) (hxP α)).choose_spec.2
  let E : I → Finset A := fun α ↦ (basisOpen_of_notMem (y α) (hyP α)).choose
  let U : I → ∀ a : A, Set (F a) :=
    fun α ↦ (basisOpen_of_notMem (y α) (hyP α)).choose_spec.choose
  have hU_mem : ∀ α : I, ∀ a ∈ E α, U α a ∈ countableBasis (F a) ∧ y α a ∈ U α a :=
    fun α ↦ (basisOpen_of_notMem (y α) (hyP α)).choose_spec.choose_spec.1
  have hU_disj : ∀ α : I, ∀ z : ∀ a, F a, (∀ a ∈ E α, z a ∈ U α a) → z ∉ P :=
    fun α ↦ (basisOpen_of_notMem (y α) (hyP α)).choose_spec.choose_spec.2
  have hE_eq : ∀ α : I, E α = (seq α).val.2 := fun α ↦
    (congrArg (fun q : {p : Set A × Finset A // #p.1 ≤ lam} ↦ q.val.2) (hseq_eq α)).symm
  obtain ⟨J, R, hJκ, hJpw⟩ := exists_deltaSystem_of_isRegular hκ_reg hκ_unc hI E
  have hJ_nontriv : J.Nontrivial := by
    by_contra hsub
    rw [Set.not_nontrivial_iff] at hsub
    have hle1 : #J ≤ 1 :=
      Cardinal.le_one_iff_subsingleton.mpr ⟨fun a b ↦ Subtype.ext (hsub a.property b.property)⟩
    rw [hJκ] at hle1
    exact not_lt_of_ge hle1 (Cardinal.one_lt_aleph0.trans hκ_unc)
  have hR_sub : ∀ α ∈ J, R ⊆ E α := by
    intro α hα
    obtain ⟨β, hβ, hβα⟩ := hJ_nontriv.exists_ne α
    rw [← hJpw hα hβ hβα.symm]
    exact Finset.inter_subset_left
  let code : ↥J → (↥(R : Set A) → ℕ) := fun α r ↦
    Encodable.encode (⟨U α.val r.val, (hU_mem α.val r.val (hR_sub α.val α.property r.property)).1⟩ :
      ↥(countableBasis (F r.val)))
  have hcode_lt : #(↥(R : Set A) → ℕ) < κ.ord.cof := by
    rw [hκ_reg.cof_ord, ← Cardinal.mk_univ]
    exact (Cardinal.le_aleph0_iff_set_countable.mpr Set.countable_univ).trans_lt hκ_unc
  obtain ⟨c₀, J', hJ'J, hJ'κ, hJ'eq⟩ :=
    Cardinal.infinite_pigeonhole_set code κ hJκ.ge hκ_unc.le hcode_lt
  have hJ'_cofinal : ∀ γ : I, ∃ α ∈ J', γ < α := by
    intro γ
    by_contra! hle
    have hsub : J' ⊆ Set.Iic γ := fun α hα ↦ hle α hα
    have hleκ : κ ≤ lam :=
      hJ'κ.trans ((Cardinal.mk_le_mk_of_subset hsub).trans (mk_Iic_ord_toType_le hlam γ))
    exact not_lt_of_ge hleκ (Order.lt_succ lam)
  have hJ'_ne : J'.Nonempty := by
    by_contra hEmp
    rw [Set.not_nonempty_iff_eq_empty] at hEmp
    have : κ ≤ 0 := by simpa [hEmp] using hJ'κ
    exact not_lt_of_ge this hκ_unc.pos
  obtain ⟨α₀, hα₀⟩ := hJ'_ne
  obtain ⟨α₁, hα₁, hα₀₁⟩ := hJ'_cofinal α₀
  let bad : Set I := {α ∈ J' | ∃ a ∈ S α₁, a ∈ E α \ R}
  have hbad_le : #bad ≤ lam := by
    have hinj : ∀ a ∈ S α₁, Set.Subsingleton {α ∈ J' | a ∈ E α \ R} := by
      intro a _ α ⟨hα, haα⟩ β ⟨hβ, haβ⟩
      by_contra hne
      have hmem : a ∈ E α ∩ E β := Finset.mem_inter.mpr
        ⟨(Finset.mem_sdiff.mp haα).1, (Finset.mem_sdiff.mp haβ).1⟩
      rw [hJpw (hJ'J hα) (hJ'J hβ) hne] at hmem
      exact (Finset.mem_sdiff.mp haα).2 hmem
    let pick : bad → ↥(S α₁) := fun ⟨α, hα⟩ ↦
      ⟨hα.2.choose, hα.2.choose_spec.1⟩
    have hpick_inj : Function.Injective pick := by
      rintro ⟨α, hα⟩ ⟨β, hβ⟩ heq
      apply Subtype.ext
      let a := (pick ⟨α, hα⟩).val
      have haS : a ∈ S α₁ := (pick ⟨α, hα⟩).property
      have haα : a ∈ E α \ R := hα.2.choose_spec.2
      have haβ : a ∈ E β \ R := by
        have hEqVal : (pick ⟨α, hα⟩).val = (pick ⟨β, hβ⟩).val := congrArg Subtype.val heq
        change (pick ⟨α, hα⟩).val ∈ E β \ R
        rw [hEqVal]
        exact hβ.2.choose_spec.2
      exact hinj a haS ⟨hα.1, haα⟩ ⟨hβ.1, haβ⟩
    exact (Cardinal.mk_le_of_injective hpick_inj).trans (hS_card α₁)
  let avoid : Set I := (J' ∩ Set.Iic α₁) ∪ bad
  have havoid_lt : #avoid < κ := by
    have h1 : #((J' ∩ Set.Iic α₁ : Set I)) ≤ lam :=
      (Cardinal.mk_le_mk_of_subset Set.inter_subset_right).trans
        (mk_Iic_ord_toType_le hlam α₁)
    exact ((Cardinal.mk_union_le _ _).trans
      ((add_le_add h1 hbad_le).trans_eq (Cardinal.add_eq_self hlam))).trans_lt
      (Order.lt_succ lam)
  have hex_α₂ : ∃ α₂ ∈ J', α₂ ∉ avoid := by
    by_contra! hsub
    exact not_lt_of_ge (hJ'κ.trans (Cardinal.mk_le_mk_of_subset hsub)) havoid_lt
  obtain ⟨α₂, hα₂, hα₂_not⟩ := hex_α₂
  have hα₂_disj : ∀ a ∈ E α₂ \ R, a ∉ S α₁ := fun a ha hS1 ↦
    hα₂_not (Set.mem_union_right _ ⟨hα₂, a, hS1, ha⟩)
  let z : ∀ a : A, F a := fun a ↦ if a ∈ S α₁ then x α₁ a else y α₂ a
  have hzP : z ∈ P := by
    refine hS_supp α₁ z ?_
    ext ⟨a, ha⟩
    simp [z, ha]
  have hz_notP : z ∉ P := by
    refine hU_disj α₂ z fun a haE ↦ ?_
    by_cases haR : a ∈ R
    · by_cases haS : a ∈ S α₁
      · have h_eq_xy : y α₁ a = x α₁ a := by
          have haB : a ∈ Bprev α₁ :=
            Set.mem_iUnion.mpr ⟨⟨α₀, hα₀₁⟩, Or.inr (by
              rw [← hE_eq α₀]
              exact Finset.mem_coe.mpr (hR_sub α₀ (hJ'J hα₀) haR))⟩
          exact congr_fun (hy_eq α₁) ⟨a, haB⟩
        have hU_eq : U α₁ a = U α₂ a := by
          have h1 : code ⟨α₁, hJ'J hα₁⟩ ⟨a, haR⟩ = c₀ ⟨a, haR⟩ :=
            congr_fun (hJ'eq hα₁) ⟨a, haR⟩
          have h2 : code ⟨α₂, hJ'J hα₂⟩ ⟨a, haR⟩ = c₀ ⟨a, haR⟩ :=
            congr_fun (hJ'eq hα₂) ⟨a, haR⟩
          have hsub_eq := Encodable.encode_injective (h1.trans h2.symm)
          exact congrArg Subtype.val hsub_eq
        have hmem1 : x α₁ a ∈ U α₁ a := by
          rw [← h_eq_xy]
          exact (hU_mem α₁ a (hR_sub α₁ (hJ'J hα₁) haR)).2
        simp only [z, haS, ↓reduceIte]
        rwa [← hU_eq]
      · simp only [z, haS, ↓reduceIte]
        exact (hU_mem α₂ a haE).2
    · have haS : a ∉ S α₁ := hα₂_disj a (Finset.mem_sdiff.mpr ⟨haE, haR⟩)
      simp only [z, haS, ↓reduceIte]
      exact (hU_mem α₂ a haE).2
  exact hz_notP hzP

/-- Projection-preimage characterization of **Efimov's Coordinate Support Theorem**: in a
product `∀ a : A, F a` of second-countable spaces, every closed locally `lam`-supported subset
`P` (`ℵ₀ ≤ lam`) admits a coordinate set `B : Set A` with `#B ≤ lam` and
`B.domRestrict ⁻¹' (B.domRestrict '' P) = P`. -/
theorem exists_card_le_preimage_image_domRestrict_eq {A : Type u} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, SecondCountableTopology (F a)]
    {P : Set (∀ a : A, F a)} (hP : IsClosed P) {lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hloc : ∀ x ∈ P, ∃ S : Set A, #S ≤ lam ∧
      ∀ y : ∀ a : A, F a, S.domRestrict y = S.domRestrict x → y ∈ P) :
    ∃ B : Set A, #B ≤ lam ∧ B.domRestrict ⁻¹' (B.domRestrict '' P) = P := by
  obtain ⟨B, hBcard, hBsupp⟩ :=
    exists_card_le_support_of_isClosed_locally_supported hP hlam hloc
  refine ⟨B, hBcard, Set.Subset.antisymm ?_ (Set.subset_preimage_image _ _)⟩
  rintro y ⟨x, hxP, hxy⟩
  exact hBsupp x hxP y hxy.symm

/-- **Finite coordinate support for clopen subsets**: every clopen subset `P` of a product
`∀ a : A, F a` of compact topological spaces is determined by finitely many coordinates
`B : Finset A`. -/
theorem exists_finite_support_of_isClopen {A : Type*} {F : A → Type*}
    [∀ a, TopologicalSpace (F a)] [∀ a, CompactSpace (F a)]
    {P : Set (∀ a : A, F a)} (hP : IsClopen P) :
    ∃ B : Finset A, ∀ x ∈ P, ∀ y : ∀ a : A, F a, (∀ a ∈ B, y a = x a) → y ∈ P := by
  classical
  have hcov : ∀ x : P, ∃ (Ix : Finset A) (Ux : ∀ a : A, Set (F a)),
      (∀ a ∈ Ix, IsOpen (Ux a) ∧ x.val a ∈ Ux a) ∧ (Ix : Set A).pi Ux ⊆ P := fun x ↦
    isOpen_pi_iff.mp hP.2 x.val x.property
  choose I U hU hUP using hcov
  let W : P → Set (∀ a : A, F a) := fun x ↦ (I x : Set A).pi (U x)
  have hWo : ∀ x : P, IsOpen (W x) := fun x ↦
    isOpen_set_pi (I x).finite_toSet fun a ha ↦ (hU x a ha).1
  have hWsub : P ⊆ ⋃ x : P, W x := fun x hx ↦
    Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun a ha ↦ (hU ⟨x, hx⟩ a ha).2⟩
  obtain ⟨T, hT⟩ := hP.1.isCompact.elim_finite_subcover W hWo hWsub
  refine ⟨T.biUnion I, fun x hxP y hyx ↦ ?_⟩
  obtain ⟨t, htT, hxt⟩ := Set.mem_iUnion₂.mp (hT hxP)
  refine hUP t fun a haIt ↦ ?_
  have haB : a ∈ T.biUnion I := Finset.mem_biUnion.mpr ⟨t, htT, haIt⟩
  rw [hyx a haB]
  exact hxt a haIt

/-- Non-degenerate witness for Efimov's coordinate support theorem on the uncountable Cantor
cube `Set ℕ → Bool`: there exist a nonempty proper closed subset `P : Set (Set ℕ → Bool)` that
is locally `ℵ₀`-supported and a global coordinate support `B : Set (Set ℕ)` satisfying
`#B = ℵ₀`, `#B < #(Set ℕ)`, and `B.domRestrict ⁻¹' (B.domRestrict '' P) = P`. -/
theorem exists_nontrivial_efimov_support_witness :
    ∃ (P : Set (Set ℕ → Bool)) (B : Set (Set ℕ)),
      IsClosed P ∧ P.Nonempty ∧ P ≠ Set.univ ∧
      #B = ℵ₀ ∧ #B < #(Set ℕ) ∧
      B.domRestrict ⁻¹' (B.domRestrict '' P) = P := by
  classical
  let P : Set (Set ℕ → Bool) := {x | ∀ n : ℕ, x {n} = true}
  have hP : IsClosed P := by
    have heq : P = ⋂ n : ℕ, (fun x : Set ℕ → Bool ↦ x {n}) ⁻¹' ({true} : Set Bool) := by
      ext x
      simp [P]
    rw [heq]
    exact isClosed_iInter fun n ↦
      (isClosed_discrete ({true} : Set Bool)).preimage (continuous_apply ({n} : Set ℕ))
  have hP_ne : P.Nonempty := ⟨fun _ ↦ true, fun _ ↦ rfl⟩
  have hP_ne_univ : P ≠ Set.univ := by
    intro huniv
    have hfalse : (fun _ : Set ℕ ↦ false) ∈ P := huniv.symm ▸ Set.mem_univ _
    exact Bool.noConfusion (hfalse 0)
  let S₀ : Set (Set ℕ) := Set.range fun n : ℕ ↦ ({n} : Set ℕ)
  have hS₀_le : #S₀ ≤ ℵ₀ := Cardinal.le_aleph0_iff_set_countable.mpr (Set.countable_range _)
  have hloc : ∀ x ∈ P, ∃ S : Set (Set ℕ), #S ≤ ℵ₀ ∧
      ∀ y : Set ℕ → Bool, S.domRestrict y = S.domRestrict x → y ∈ P := by
    intro x hxP
    refine ⟨S₀, hS₀_le, fun y hyx n ↦ ?_⟩
    have hyn : y {n} = x {n} := congr_fun hyx ⟨{n}, ⟨n, rfl⟩⟩
    rw [hyn, hxP n]
  obtain ⟨B, hB_le, hB_eq⟩ := exists_card_le_preimage_image_domRestrict_eq hP le_rfl hloc
  have hB_ge : ℵ₀ ≤ #B := by
    by_contra! hB_lt
    have hB_fin : B.Finite := mk_set_lt_aleph0_iff.mp hB_lt
    have hsingleton_inj : Function.Injective (fun n : ℕ ↦ ({n} : Set ℕ)) :=
      fun _ _ h ↦ Set.singleton_eq_singleton_iff.mp h
    have hex_notMem : ∃ n : ℕ, ({n} : Set ℕ) ∉ B := by
      by_contra! hall
      exact Set.infinite_range_of_injective hsingleton_inj
        (hB_fin.subset (by rintro _ ⟨n, rfl⟩; exact hall n))
    obtain ⟨n₀, hn₀⟩ := hex_notMem
    let y : Set ℕ → Bool := fun s ↦ if s = {n₀} then false else true
    have hyB : y ∈ B.domRestrict ⁻¹' (B.domRestrict '' P) := by
      refine ⟨fun _ ↦ true, fun _ ↦ rfl, ?_⟩
      ext ⟨s, hsB⟩
      have hs_ne : s ≠ {n₀} := fun h ↦ hn₀ (h ▸ hsB)
      simp [y, hs_ne]
    rw [hB_eq] at hyB
    have hyn₀ : y {n₀} = true := hyB n₀
    simp [y] at hyn₀
  have hB_card : #B = ℵ₀ := le_antisymm hB_le hB_ge
  have hunc : #B < #(Set ℕ) := by
    rw [hB_card]
    simpa [Cardinal.mk_set, Cardinal.mk_nat] using Cardinal.cantor ℵ₀
  exact ⟨P, B, hP, hP_ne, hP_ne_univ, hB_card, hunc, hB_eq⟩

end TopologicalSpace
