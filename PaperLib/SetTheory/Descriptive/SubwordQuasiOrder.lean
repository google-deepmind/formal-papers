module

public import PaperLib.Order.WellQuasiOrder.Higman
public import PaperLib.SetTheory.Descriptive.MinimalBadArray
import Mathlib.SetTheory.Cardinal.Order

/-!
# Better-Quasi-Order Closure, Pouzet's Theorem, and Nash-Williams's Subword Theorem

This module proves closure theorems for better-binary-relations and better-quasi-orders in pure
$\mathrm{ZFC}$ using Nash-Williams's Minimal Bad Array Lemma
(`Descriptive.exists_minimal_isBadArrayOn`):

1. Countable-range automatic reduction for maps on `Descriptive.InfSubNat` with Cantor-open
   singleton fibers (`Descriptive.countable_range_of_forall_isOpen_preimage_singleton`), binary
   intersection closure (`Descriptive.IsBetterBinaryRelation.and`,
   `Descriptive.IsBetterQuasiOrder.and`), and better-quasi-order structure of well-orders
   (`Descriptive.isBetterQuasiOrder_le_of_wellFoundedLT`).
2. **Pouzet's Theorem** (`Descriptive.IsBetterBinaryRelation.exists_isBetterQuasiOrder`): every
   better-binary-relation $P$ on an arbitrary type $A$ contains a better-quasi-order $Q \subseteq P$
   on $A$.
3. **Nash-Williams's Subword Theorem** (`Descriptive.IsBetterBinaryRelation.dominatedSubword`,
   `Descriptive.IsBetterQuasiOrder.dominatedSubword`): if $(A, r)$ is a better-binary-relation
   (respectively a better-quasi-order), then `Order.DominatedSubword r` is a better-binary-relation
   (respectively a better-quasi-order) on `List A`; in particular, scattered sublist `(· <+ ·)` on
   `List A` is a better-quasi-order for every finite alphabet `A`
   (`Descriptive.isBetterQuasiOrder_sublist`, `Descriptive.isBetterBinaryRelation_sublist`).

## Main declarations

- `Descriptive.countable_range_of_forall_isOpen_preimage_singleton`,
  `Descriptive.IsBetterBinaryRelation.and`, `Descriptive.IsBetterQuasiOrder.and`,
  `Descriptive.isBetterQuasiOrder_le_of_wellFoundedLT`: countable-range reduction, intersection
  closure, and well-ordered better-quasi-orders.
- `Descriptive.IsBetterBinaryRelation.exists_isBetterQuasiOrder`: Pouzet's BQO containment theorem.
- `Descriptive.IsBetterBinaryRelation.dominatedSubword`,
  `Descriptive.IsBetterQuasiOrder.dominatedSubword`,
  `Descriptive.isBetterQuasiOrder_sublist`, `Descriptive.isBetterBinaryRelation_sublist`,
  `Descriptive.not_isBetterBinaryRelation_sublist_nat`:
  Nash-Williams's subword theorem, scattered sublist corollaries, and infinite-alphabet
  sharpness.
-/

@[expose] public section

namespace Descriptive

-- ### 1. Countable-Range Reduction, Intersection Closure, and Well-Orders

section ClosureAndWellOrders

open Set

/-- Every map $\varphi : [\omega]^\infty \to A$ whose singleton fibers $\varphi^{-1}(\{a\})$ are
Cantor-open has countable range. -/
theorem countable_range_of_forall_isOpen_preimage_singleton {A : Type*} {φ : InfSubNat → A}
    (hφ : ∀ a : A, IsOpen (φ ⁻¹' {a})) : (range φ).Countable := by
  refine PairwiseDisjoint.countable_of_isOpen (s := fun a : A ↦ φ ⁻¹' {a}) ?_
    (fun a _ ↦ hφ a) (fun a ⟨X, hX⟩ ↦ ⟨X, hX⟩)
  intro a _ b _ hab
  exact disjoint_left.mpr fun X hXa hXb ↦ hab (hXa.symm.trans hXb)

/-- Binary intersection closure of better-binary-relations: if $P_1$ and $P_2$ are
better-binary-relations on $A$, then `fun a b ↦ P₁ a b ∧ P₂ a b` is a better-binary-relation on
$A$. -/
theorem IsBetterBinaryRelation.and {A : Type*} {P₁ P₂ : A → A → Prop}
    (hP₁ : IsBetterBinaryRelation P₁) (hP₂ : IsBetterBinaryRelation P₂) :
    IsBetterBinaryRelation (fun a b ↦ P₁ a b ∧ P₂ a b) := by
  intro φ hφ
  let U : Set InfSubNat := {X : InfSubNat | P₁ (φ X) (φ (shiftMap X))}
  have hU_open : IsOpen U := by
    have hU_eq :
        U = ⋃ p : {q : A × A // P₁ q.1 q.2},
          (φ ⁻¹' {p.val.1}) ∩ shiftMap ⁻¹' (φ ⁻¹' {p.val.2}) := by
      ext X
      simp only [U, mem_ofPred_eq, mem_iUnion, mem_inter_iff, mem_preimage, mem_singleton_iff,
        Subtype.exists, Prod.exists]
      exact ⟨fun h ↦ ⟨φ X, φ (shiftMap X), h, rfl, rfl⟩,
        fun ⟨_, _, h, h₁, h₂⟩ ↦ h₁.symm ▸ h₂.symm ▸ h⟩
    rw [hU_eq]
    exact isOpen_iUnion fun p ↦ (hφ p.val.1).inter ((hφ p.val.2).preimage continuous_shiftMap)
  obtain ⟨Y, -, hYU⟩ :=
    hU_open.measurableSet.exists_infSubCube_subset_or_subset_compl InfSubNat.univ
  have hφY_open : ∀ a : A, IsOpen ((fun X : InfSubNat ↦ φ (infSubCubeHomeomorph Y X)) ⁻¹' {a}) :=
    fun a ↦ (hφ a).preimage (continuous_subtypeVal.comp (infSubCubeHomeomorph Y).continuous)
  rcases hYU with hsub | hsubc
  · obtain ⟨X, hX₂⟩ := hP₂ (fun W ↦ φ (infSubCubeHomeomorph Y W)) hφY_open
    let Z : InfSubNat := (infSubCubeHomeomorph Y X).val
    exact ⟨Z, hsub (infSubCubeHomeomorph Y X).property,
      by simpa only [Z, shiftMap_coe_infSubCubeHomeomorph] using hX₂⟩
  · obtain ⟨X, hX₁⟩ := hP₁ (fun W ↦ φ (infSubCubeHomeomorph Y W)) hφY_open
    let Z : InfSubNat := (infSubCubeHomeomorph Y X).val
    have hZ₁ : Z ∈ U := by
      change P₁ (φ Z) (φ (shiftMap Z))
      simpa only [Z, shiftMap_coe_infSubCubeHomeomorph] using hX₁
    exact False.elim (hsubc (infSubCubeHomeomorph Y X).property hZ₁)

/-- Binary intersection closure of better-quasi-orders: if $P_1$ and $P_2$ are better-quasi-orders
on $A$, then `fun a b ↦ P₁ a b ∧ P₂ a b` is a better-quasi-order on $A$. -/
theorem IsBetterQuasiOrder.and {A : Type*} {P₁ P₂ : A → A → Prop}
    (hP₁ : IsBetterQuasiOrder P₁) (hP₂ : IsBetterQuasiOrder P₂) :
    IsBetterQuasiOrder (fun a b ↦ P₁ a b ∧ P₂ a b) :=
  ⟨hP₁.1.and hP₂.1, ⟨fun _ _ _ ⟨h₁, h₂⟩ ⟨h₁', h₂'⟩ ↦
    ⟨hP₁.2.trans _ _ _ h₁ h₁', hP₂.2.trans _ _ _ h₂ h₂'⟩⟩⟩

/-- Every well-ordered linear order `(A, ≤)` (`[LinearOrder A] [WellFoundedLT A]`) is a
better-quasi-order. -/
theorem isBetterQuasiOrder_le_of_wellFoundedLT {A : Type*} [LinearOrder A] [WellFoundedLT A] :
    IsBetterQuasiOrder ((· ≤ ·) : A → A → Prop) := by
  refine ⟨fun φ _ ↦ ?_, inferInstance⟩
  by_contra! hbad
  let f : ℕ → A := fun n ↦ φ ((shiftMap^[n]) InfSubNat.univ)
  have hdesc : ∀ n : ℕ, f (n + 1) < f n := fun n ↦ by
    simpa only [f, Function.iterate_succ_apply'] using hbad ((shiftMap^[n]) InfSubNat.univ)
  let wf := wellFounded_lt (α := A)
  obtain ⟨n, hn⟩ := wf.min_mem (range f) ⟨f 0, 0, rfl⟩
  exact wf.not_lt_min (range f) ⟨n + 1, rfl⟩ (hn ▸ hdesc n)

end ClosureAndWellOrders

-- ### 2. Pouzet's Better-Quasi-Order Containment Theorem

section PouzetTheorem

open Set

private def pouzetRel {A : Type*} [LinearOrder A] [WellFoundedLT A]
    (R₁ : A → A → Prop) : A → A → Prop :=
  fun a b ↦
    WellFounded.fix (C := fun _ ↦ A → Prop) (wellFounded_lt (α := A))
      (fun y rec x ↦ x = y ∨ ∃ hxy : x < y, R₁ x y ∧ ∀ z (_ : z < x), rec x hxy z → R₁ z y)
      b a

private lemma pouzetRel_iff {A : Type*} [LinearOrder A] [WellFoundedLT A]
    {R₁ : A → A → Prop} {a b : A} :
    pouzetRel R₁ a b ↔
      a = b ∨ (a < b ∧ R₁ a b ∧ ∀ c : A, c < a → pouzetRel R₁ c a → R₁ c b) := by
  dsimp only [pouzetRel]
  rw [WellFounded.fix_eq (C := fun _ ↦ A → Prop)]
  exact or_congr_right
    ⟨fun ⟨hab, hR, hall⟩ ↦ ⟨hab, hR, fun c hca hQ ↦ hall c hca hQ⟩,
      fun ⟨hab, hR, hall⟩ ↦ ⟨hab, hR, fun c hca hQ ↦ hall c hca hQ⟩⟩

private lemma pouzetRel_refl {A : Type*} [LinearOrder A] [WellFoundedLT A]
    (R₁ : A → A → Prop) (a : A) : pouzetRel R₁ a a :=
  pouzetRel_iff.mpr (Or.inl rfl)

private lemma pouzetRel_imp {A : Type*} [LinearOrder A] [WellFoundedLT A]
    {R₁ : A → A → Prop} (hrefl : ∀ a : A, R₁ a a) {a b : A} (h : pouzetRel R₁ a b) :
    R₁ a b := by
  rcases pouzetRel_iff.mp h with rfl | ⟨-, hR, -⟩
  · exact hrefl a
  · exact hR

private lemma pouzetRel_trans {A : Type*} [LinearOrder A] [WellFoundedLT A]
    {R₁ : A → A → Prop} {a b d : A} (hab : pouzetRel R₁ a b) (hbd : pouzetRel R₁ b d) :
    pouzetRel R₁ a d := by
  induction d using (wellFounded_lt (α := A)).induction generalizing a b with
  | h d ih =>
    rcases pouzetRel_iff.mp hab with rfl | ⟨hab_lt, _, _⟩
    · exact hbd
    · rcases pouzetRel_iff.mp hbd with rfl | ⟨hbd_lt, _, hbd_all⟩
      · exact hab
      · refine pouzetRel_iff.mpr (Or.inr ⟨hab_lt.trans hbd_lt, hbd_all a hab_lt hab, ?_⟩)
        intro c hca hca_Q
        exact hbd_all c (hca.trans hab_lt) (ih b hbd_lt hca_Q hab)

private lemma exists_isBetterQuasiOrder_of_wellFoundedLT {A : Type*} [LinearOrder A]
    [WellFoundedLT A] {P : A → A → Prop} (hP : IsBetterBinaryRelation P) :
    ∃ Q : A → A → Prop, (∀ a b : A, Q a b → P a b) ∧ IsBetterQuasiOrder Q := by
  classical
  let R₁ : A → A → Prop := fun a b ↦ a ≤ b ∧ P a b
  have hR₁_bbr : IsBetterBinaryRelation R₁ := isBetterQuasiOrder_le_of_wellFoundedLT.1.and hP
  let Q : A → A → Prop := pouzetRel R₁
  have hQ_imp_R₁ : ∀ a b : A, Q a b → R₁ a b :=
    fun a b h ↦ pouzetRel_imp (fun x ↦ ⟨le_rfl, hP.refl x⟩) h
  refine ⟨Q, fun a b h ↦ (hQ_imp_R₁ a b h).2, ?_, ⟨fun _ _ _ ↦ pouzetRel_trans⟩⟩
  by_contra hnot_bbr
  rw [isBetterBinaryRelation_iff] at hnot_bbr
  push Not at hnot_bbr
  obtain ⟨φ₀, hφ₀_open, hφ₀_bad⟩ := hnot_bbr
  let skolem (a b : A) : A :=
    if h : ∃ c : A, c < a ∧ Q c a ∧ ¬ R₁ c b then Classical.choose h else a
  let hullStep : ℕ → Set A := fun n ↦
    Nat.recOn n (range φ₀) fun _ S ↦ S ∪ (fun p : A × A ↦ skolem p.1 p.2) '' (S ×ˢ S)
  have hhull_mono : Monotone hullStep := monotone_nat_of_le_succ fun _ ↦ subset_union_left
  have hhull_count : ∀ n : ℕ, (hullStep n).Countable := fun n ↦ by
    induction n with
    | zero => exact countable_range_of_forall_isOpen_preimage_singleton hφ₀_open
    | succ _ ih => exact ih.union ((ih.prod ih).image _)
  let A₀ : Set A := ⋃ n : ℕ, hullStep n
  have : Countable A₀ := (countable_iUnion hhull_count).to_subtype
  have hskolem_mem : ∀ {a b : A}, a ∈ A₀ → b ∈ A₀ → skolem a b ∈ A₀ := fun ha hb ↦ by
    obtain ⟨m, hm⟩ := mem_iUnion.mp ha
    obtain ⟨n, hn⟩ := mem_iUnion.mp hb
    exact mem_iUnion.mpr ⟨max m n + 1, Or.inr
      ⟨(_, _), ⟨hhull_mono (le_max_left m n) hm, hhull_mono (le_max_right m n) hn⟩, rfl⟩⟩
  let φ₀' : InfSubNat → A₀ := fun X ↦ ⟨φ₀ X, mem_iUnion.mpr ⟨0, X, rfl⟩⟩
  have hφ₀'_meas : IsDiscreteMeasurable φ₀' := fun q ↦ by
    have hEq : φ₀' ⁻¹' {q} = φ₀ ⁻¹' {q.val} := by ext X; simp [φ₀', Subtype.ext_iff]
    exact hEq ▸ (hφ₀_open q.val).measurableSet
  let Q' : A₀ → A₀ → Prop := fun x y ↦ Q x.val y.val
  let R₁' : A₀ → A₀ → Prop := fun x y ↦ R₁ x.val y.val
  let prec' : A₀ → A₀ → Prop := fun x y ↦ x.val < y.val ∧ Q x.val y.val
  have hwf_prec' : WellFounded prec' :=
    Subrelation.wf (r := InvImage (· < ·) (Subtype.val : A₀ → A))
      (fun h ↦ h.1) (InvImage.wf Subtype.val (wellFounded_lt (α := A)))
  have : IsTrans A₀ prec' :=
    ⟨fun _ _ _ ⟨h₁, hQ₁⟩ ⟨h₂, hQ₂⟩ ↦ ⟨h₁.trans h₂, pouzetRel_trans hQ₁ hQ₂⟩⟩
  have hbad₀' : IsBadArrayOn Q' InfSubNat.univ φ₀' := ⟨hφ₀'_meas, fun X _ ↦ hφ₀_bad X⟩
  obtain ⟨Z, φ, -, hφ_bad, hφ_min⟩ :=
    exists_minimal_isBadArrayOn (R := Q') (prec := prec') hwf_prec'
      (fun _ _ _ hxy hyz ↦ pouzetRel_trans hxy hyz.2) hbad₀'
  obtain ⟨V, hVZ, hV_good⟩ :=
    (hR₁_bbr.comap (f := (Subtype.val : A₀ → A))).exists_infSubCube_forall_of_isDiscreteMeasurable
      hφ_bad.1 Z
  let ψ : InfSubNat → A₀ := fun X ↦
    ⟨skolem (φ X).val (φ (shiftMap X)).val, hskolem_mem (φ X).property (φ (shiftMap X)).property⟩
  have hψ_meas : IsDiscreteMeasurable ψ :=
    hφ_bad.1.comp₂_shiftMap (Q₂ :=
        A₀) fun x y ↦ ⟨skolem x.val y.val, hskolem_mem x.property y.property⟩
  have hψ_spec : ∀ {X : InfSubNat}, X ∈ infSubCube V →
      prec' (ψ X) (φ X) ∧ ¬ R₁' (ψ X) (φ (shiftMap X)) := by
    intro X hXV
    have hR₁X : R₁ (φ X).val (φ (shiftMap X)).val := hV_good X hXV
    have hnotQX : ¬ Q (φ X).val (φ (shiftMap X)).val := hφ_bad.2 X (infSubCube_mono hVZ hXV)
    have hlt : (φ X).val < (φ (shiftMap X)).val :=
      lt_of_le_of_ne hR₁X.1 fun hEq ↦ hnotQX (hEq ▸ pouzetRel_refl R₁ (φ X).val)
    have hex : ∃ c : A, c < (φ X).val ∧ Q c (φ X).val ∧ ¬ R₁ c (φ (shiftMap X)).val := by
      by_contra! hall
      exact hnotQX (pouzetRel_iff.mpr (Or.inr ⟨hlt, hR₁X, hall⟩))
    have hsk_eq : skolem (φ X).val (φ (shiftMap X)).val = Classical.choose hex := by
      simp only [skolem, hex, ↓reduceDIte]
    obtain ⟨hc_lt, hc_Q, hc_notR⟩ := Classical.choose_spec hex
    exact ⟨⟨by simpa [ψ, hsk_eq] using hc_lt, by simpa [ψ, hsk_eq] using hc_Q⟩,
      by simpa [R₁', ψ, hsk_eq] using hc_notR⟩
  have hψ_bad : IsBadArrayOn Q' V ψ := ⟨hψ_meas, fun X hXV hQψ ↦
    (hψ_spec hXV).2 (hQ_imp_R₁ _ _
      (pouzetRel_trans hQψ (hψ_spec (InfSubNat.isShiftInvariant_infSubCube V hXV)).1.2))⟩
  exact hφ_min ⟨V, ψ, hVZ, hψ_bad, fun _ hXV ↦ (hψ_spec hXV).1⟩

/-- **Pouzet's Theorem** (Pouzet 1972; Pouzet–Sauer 1993; Marcone 1994): every
better-binary-relation $P$ on an arbitrary type $A$ contains a better-quasi-order $Q \subseteq P$ on
$A$. -/
theorem IsBetterBinaryRelation.exists_isBetterQuasiOrder {A : Type*} {P : A → A → Prop}
    (hP : IsBetterBinaryRelation P) :
    ∃ Q : A → A → Prop, (∀ a b : A, Q a b → P a b) ∧ IsBetterQuasiOrder Q := by
  obtain ⟨linA, wfA⟩ := exists_wellFoundedLT A
  exact @exists_isBetterQuasiOrder_of_wellFoundedLT A linA wfA P hP

end PouzetTheorem

-- ### 3. Nash-Williams's Subword Better-Quasi-Order Theorem

section NashWilliamsSubword

open Set
open scoped List

private lemma dominatedSubword_map_iff {α β : Type*} {r : β → β → Prop} (f : α → β) :
    ∀ {u v : List α},
      Order.DominatedSubword r (u.map f) (v.map f) ↔
        Order.DominatedSubword (fun a b ↦ r (f a) (f b)) u v
  | [], [] => by simp
  | [], _ :: _ => by simp [Order.dominatedSubword_nil_left]
  | _ :: _, [] => by simp
  | a :: u, b :: v => by
    refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
    · cases h with
      | cons_right _ h' => exact .cons_right b ((dominatedSubword_map_iff f).mp h')
      | cons₂ hab h' => exact .cons₂ hab ((dominatedSubword_map_iff f).mp h')
    · cases h with
      | cons_right _ h' => exact .cons_right (f b) ((dominatedSubword_map_iff f).mpr h')
      | cons₂ hab h' => exact .cons₂ hab ((dominatedSubword_map_iff f).mpr h')

private def liftList {α : Type*} {S : Set α} : ∀ (w : List α), (∀ a ∈ w, a ∈ S) → List S
  | [], _ => []
  | a :: w, hw => ⟨a, hw a List.mem_cons_self⟩ ::
      liftList w (fun b hb ↦ hw b (List.mem_cons_of_mem a hb))

private lemma map_val_liftList {α : Type*} {S : Set α} :
    ∀ (w : List α) (hw : ∀ a ∈ w, a ∈ S), (liftList w hw).map Subtype.val = w
  | [], _ => rfl
  | a :: w, _ => congrArg (List.cons a) (map_val_liftList w _)

private def strictSuffixRel {A : Type*} : List A → List A → Prop :=
  Relation.TransGen (fun u v : List A ↦ ∃ a : A, v = a :: u)

private lemma wellFounded_strictSuffixRel {A : Type*} : WellFounded (strictSuffixRel (A := A)) := by
  refine Subrelation.wf (r := InvImage (· < ·) List.length) ?_
    (InvImage.wf List.length Nat.lt_wfRel.wf)
  intro u v huv
  induction huv with
  | single h => rcases h with ⟨_, rfl⟩; exact Nat.lt_succ_self u.length
  | tail _ h ih => rcases h with ⟨_, rfl⟩; exact ih.trans (Nat.lt_succ_self _)

private instance instIsTransStrictSuffixRel {A : Type*} : IsTrans (List A) strictSuffixRel :=
  ⟨fun _ _ _ ↦ Relation.TransGen.trans⟩

private lemma dominatedSubword_of_strictSuffixRel {A : Type*} {r : A → A → Prop}
    {w u v : List A} (hwu : Order.DominatedSubword r w u) (huv : strictSuffixRel u v) :
    Order.DominatedSubword r w v := by
  induction huv with
  | single h => rcases h with ⟨a, rfl⟩; exact .cons_right a hwu
  | tail _ h ih => rcases h with ⟨a, rfl⟩; exact .cons_right a ih

/-- **Nash-Williams's Subword Better-Binary-Relation Theorem** (Nash-Williams 1965): if $(A, r)$
is a better-binary-relation, then `Order.DominatedSubword r` is a better-binary-relation on
`List A`. -/
theorem IsBetterBinaryRelation.dominatedSubword {α : Type*} {r : α → α → Prop}
    (hr : IsBetterBinaryRelation r) :
    IsBetterBinaryRelation (Order.DominatedSubword r) := by
  classical
  by_contra hnot
  rw [isBetterBinaryRelation_iff] at hnot
  push Not at hnot
  obtain ⟨φ₀, hφ₀_open, hφ₀_bad⟩ := hnot
  let S : Set α := {a : α | ∃ w ∈ range φ₀, a ∈ w}
  have hS_count : S.Countable := by
    have hS_eq : S = ⋃ w ∈ range φ₀, (w.toFinset : Set α) := by ext a; simp [S]
    rw [hS_eq]
    exact (countable_range_of_forall_isOpen_preimage_singleton hφ₀_open).biUnion
      fun w _ ↦ w.toFinset.finite_toSet.countable
  have : Countable S := hS_count.to_subtype
  let r' : S → S → Prop := fun x y ↦ r x.val y.val
  let φ₀' : InfSubNat → List S := fun X ↦
    liftList (φ₀ X) (fun a ha ↦ ⟨φ₀ X, ⟨X, rfl⟩, ha⟩)
  have hφ₀'_meas : IsDiscreteMeasurable φ₀' := fun u ↦ by
    have hpre : φ₀' ⁻¹' {u} = φ₀ ⁻¹' {u.map Subtype.val} := by
      ext X
      simp only [mem_preimage, mem_singleton_iff]
      exact ⟨fun h ↦ by rw [← h, map_val_liftList], fun h ↦
        List.map_injective_iff.mpr Subtype.val_injective (by rw [map_val_liftList, h])⟩
    exact hpre ▸ (hφ₀_open _).measurableSet
  have hbad₀' : IsBadArrayOn (Order.DominatedSubword r') InfSubNat.univ φ₀' :=
    ⟨hφ₀'_meas, fun X _ hsub ↦ hφ₀_bad X <| by
      have hmap := (dominatedSubword_map_iff (r := r) Subtype.val).mpr hsub
      rwa [map_val_liftList, map_val_liftList] at hmap⟩
  obtain ⟨Z, φ, -, hφ_bad, hφ_min⟩ :=
    exists_minimal_isBadArrayOn (R := Order.DominatedSubword r') (prec := strictSuffixRel (A := S))
      wellFounded_strictSuffixRel
      (fun _ _ _ h₁ h₂ ↦ dominatedSubword_of_strictSuffixRel h₁ h₂) hbad₀'
  have hne_nil : ∀ {X : InfSubNat}, X ∈ infSubCube Z → φ X ≠ [] := fun hXZ hnil ↦
    hφ_bad.2 _ hXZ (hnil ▸ Order.dominatedSubword_nil_left r' _)
  have hne_S : Nonempty S := by
    rcases h : φ Z with _ | ⟨a₀, _⟩
    · exact False.elim (hne_nil (self_mem_infSubCube Z) h)
    · exact ⟨a₀⟩
  let dflt : S := Classical.choice hne_S
  let hdMap : InfSubNat → S := fun X ↦ (φ X).headD dflt
  let tlMap : InfSubNat → List S := fun X ↦ (φ X).tail
  have hcons_eq : ∀ {X : InfSubNat}, X ∈ infSubCube Z → φ X = hdMap X :: tlMap X := by
    intro X hXZ
    rcases h : φ X with _ | ⟨a, u⟩
    · exact False.elim (hne_nil hXZ h)
    · simp [hdMap, tlMap, h]
  obtain ⟨V, hVZ, hV_good⟩ :=
    (hr.comap Subtype.val).exists_infSubCube_forall_of_isDiscreteMeasurable
      (hφ_bad.1.comp fun w ↦ w.headD dflt) Z
  have htl_bad : IsBadArrayOn (Order.DominatedSubword r') V tlMap :=
    ⟨hφ_bad.1.comp List.tail, fun X hXV hsub ↦ by
      have hXZ : X ∈ infSubCube Z := infSubCube_mono hVZ hXV
      have hSXZ : shiftMap X ∈ infSubCube Z := InfSubNat.isShiftInvariant_infSubCube Z hXZ
      refine hφ_bad.2 X hXZ ?_
      rw [hcons_eq hXZ, hcons_eq hSXZ]
      exact .cons₂ (hV_good X hXV) hsub⟩
  exact hφ_min ⟨V, tlMap, hVZ, htl_bad, fun X hXV ↦
    Relation.TransGen.single ⟨hdMap X, hcons_eq (infSubCube_mono hVZ hXV)⟩⟩

/-- **Nash-Williams's Subword Better-Quasi-Order Theorem** (Nash-Williams 1965): if $(A, r)$ is a
better-quasi-order, then `Order.DominatedSubword r` is a better-quasi-order on `List A`. -/
theorem IsBetterQuasiOrder.dominatedSubword {α : Type*} {r : α → α → Prop}
    (hr : IsBetterQuasiOrder r) :
    IsBetterQuasiOrder (Order.DominatedSubword r) := by
  have : IsTrans α r := hr.2
  exact ⟨hr.1.dominatedSubword, inferInstance⟩

/-- Scattered sublist `(· <+ ·)` on `List α` over any finite alphabet `α` is a
better-quasi-order. -/
theorem isBetterQuasiOrder_sublist {α : Type*} [Finite α] :
    IsBetterQuasiOrder ((· <+ ·) : List α → List α → Prop) := by
  have hsub : Order.DominatedSubword ((· = ·) : α → α → Prop) = (· <+ ·) :=
    funext fun _ ↦ funext fun _ ↦ propext Order.dominatedSubword_eq_iff_sublist
  exact hsub ▸ (isBetterQuasiOrder_eq_of_finite (A := α)).dominatedSubword

/-- Scattered sublist `(· <+ ·)` on `List α` over any finite alphabet `α` is a
better-binary-relation. -/
theorem isBetterBinaryRelation_sublist {α : Type*} [Finite α] :
    IsBetterBinaryRelation ((· <+ ·) : List α → List α → Prop) :=
  isBetterQuasiOrder_sublist.1

/-- Sharpness of `[Finite α]`: scattered sublist `(· <+ ·)` on `List ℕ` is not a
better-binary-relation (witnessed by `n ↦ [n]`). -/
theorem not_isBetterBinaryRelation_sublist_nat :
    ¬ IsBetterBinaryRelation ((· <+ ·) : List ℕ → List ℕ → Prop) := by
  intro h
  obtain ⟨i, j, hij, hsub⟩ := h.exists_lt (fun n : ℕ ↦ [n])
  simp only [List.singleton_sublist, List.mem_singleton] at hsub
  exact hij.ne hsub

end NashWilliamsSubword

end Descriptive
