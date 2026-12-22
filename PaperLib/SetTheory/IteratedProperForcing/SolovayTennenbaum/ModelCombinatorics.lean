module

public import PaperLib.SetTheory.IteratedProperForcing.SolovayTennenbaum.ModelCardinal

/-!
# Internal Finite Combinatorics and Weak-Power Cardinal Bounds

Internal finite combinatorics and cardinal bounds (under standard Lean axioms) inside an arbitrary
transitive $\mathrm{ZF}$/$\mathrm{ZFC}$ model class `M`, built on `ModelCardinal`:

1. **Model-finite sets and finite partial functions**:
   `ZFClass.IsModelFinite`, `ZFClass.isDef_isModelFinite`, absoluteness
   `ZFClass.IsZFModel.isModelFinite_iff_card_lt_aleph0`, closure properties, and
   `ZFClass.finPartialFuncsIn`.
2. **Cardinal bounds inside `M`**:
   - `ZFClass.IsZFModel.finPartialFuncsIn_inj`: for any infinite `M`-cardinal $\kappa$, the set
     of finite partial functions from $\kappa$ to $\kappa$ injects in `M` into $\kappa$.
   - `ZFClass.IsZFCModel.funcSpaceIn_inj_of_hasModelWeakPowerEq`: if $\kappa$ is `M`-regular with
     $\omega < \kappa$ and $(2^{<\kappa})^M = \kappa$, then $(\kappa^\mu)^M$ injects in `M` into
     $\kappa$ for every $\mu < \kappa$.
   - `ZFClass.IsZFCModel.countableSubsets_inj_of_hasModelWeakPowerEq`: under the same hypotheses,
     the family of `M`-countable subsets of any `X ∈ M` injecting into $\kappa$ injects in `M`
     into $\kappa$.

## Main declarations

- `ZFClass.IsModelFinite`, `ZFClass.isDef_isModelFinite`,
  `ZFClass.IsZFModel.isModelFinite_iff_card_lt_aleph0`, `ZFClass.finPartialFuncsIn`,
  `ZFClass.IsZFModel.finPartialFuncsIn_mem`.
- `ZFClass.IsZFModel.finPartialFuncsIn_inj`,
  `ZFClass.IsZFCModel.funcSpaceIn_inj_of_hasModelWeakPowerEq`,
  `ZFClass.IsZFCModel.countableSubsets_inj_of_hasModelWeakPowerEq`.

## Source correspondence

- Kunen (1980), *Set Theory*, VII.3–VII.6 (cardinal bounds for nice names and finite-support
  iterations).
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFSet

/-! ### 0. Elementary Cardinality Helpers on `ZFSet` -/

theorem card_le_of_subset {x y : ZFSet.{u}} (h : x ⊆ y) : x.card ≤ y.card := by
  apply Cardinal.lift_le.{u + 1, u}.mp
  rw [← ZFSet.cardinalMk_coe_sort, ← ZFSet.cardinalMk_coe_sort]
  exact Cardinal.mk_le_of_injective (f :=
      fun u : ↥x ↦ (⟨u.val, h u.property⟩ : ↥y)) fun u v huv ↦ by
    injection huv with hval; exact Subtype.ext hval

theorem card_insert_of_notMem {a x : ZFSet.{u}} (h : a ∉ x) :
    (insert a x).card = x.card + 1 := by
  apply Cardinal.lift_injective.{u + 1, u}
  rw [Cardinal.lift_add, Cardinal.lift_one, ← ZFSet.cardinalMk_coe_sort,
    ← ZFSet.cardinalMk_coe_sort]
  have e : ↥(insert a x) ≃ Option ↥x := by
    classical
    refine ⟨fun u ↦ if hu : u.val = a then none else
        some ⟨u.val, (ZFSet.mem_insert_iff.mp u.property).resolve_left hu⟩,
      fun o ↦ match o with
        | none => ⟨a, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
        | some u => ⟨u.val, ZFSet.mem_insert_iff.mpr (.inr u.property)⟩, fun u ↦ ?_, fun o ↦ ?_⟩
    · dsimp only
      split_ifs with hu
      · exact Subtype.ext hu.symm
      · rfl
    · cases o with
      | none => simp
      | some u =>
        have hne : u.val ≠ a := fun heq ↦ h (heq ▸ u.property)
        simp [hne]
  rw [Cardinal.mk_congr e, Cardinal.mk_option]

end ZFSet

namespace ZFClass

variable {M : ZFClass.{u}}

/-! ### 1. Model-Finite Sets and Finite Partial Functions -/

section ModelFinite

/-- `M.IsModelFinite x` asserts that `x ∈ M` is equinumerous inside `M` with some finite ordinal
`m ∈ ω.toZFSet`. -/
def IsModelFinite (M : ZFClass.{u}) (x : ZFSet.{u}) : Prop :=
  x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f

theorem isModelFinite_def (M : ZFClass.{u}) (x : ZFSet.{u}) :
    M.IsModelFinite x =
      (x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f) := rfl

@[simp]
theorem isModelFinite_iff {x : ZFSet.{u}} :
    M.IsModelFinite x ↔
      x ∈ M ∧ ∃ m ∈ Ordinal.omega0.toZFSet, ∃ f ∈ M, ZFSet.IsZFBijection x m f := Iff.rfl

theorem isDef_isModelFinite (hM : M.IsTransitiveClass) (hω : Ordinal.omega0.toZFSet ∈ M) :
    M.StDef 1 (fun xs ↦ M.IsModelFinite (xs 0).val) :=
  StDef.congr (fun xs ↦ by
    simp only [isModelFinite_iff, Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val]
    exact ⟨fun ⟨_, m, hm, f, hfM, hf⟩ ↦ ⟨⟨m, hM.mem_of_mem hω hm⟩, hm, ⟨f, hfM⟩, hf⟩,
      fun ⟨m, hm, f, hf⟩ ↦ ⟨(xs 0).property, m.val, hm, f.val, f.property, hf⟩⟩) <|
  StDef.ex ((StDef.of_mem_const 0 ⟨Ordinal.omega0.toZFSet, hω⟩).and
    (StDef.ex ((isDef_isBij hM).relabel ![2, 1, 0])))

/-- In any transitive `ZF`-model class `M`, any set `x ∈ M` of finite ambient cardinality `n`
admits a bijection `x ≃ n.toZFSet` inside `M`. -/
theorem IsZFModel.exists_bij_nat_of_card_eq (hZF : M.IsZFModel) :
    ∀ (n : ℕ) {x : ZFSet.{u}}, x ∈ M → x.card = (n : Cardinal.{u}) →
      ∃ f ∈ M, ZFSet.IsZFBijection x (n : Ordinal.{u}).toZFSet f := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  intro n
  induction n with
  | zero =>
    intro x _ hx0
    have hxEmp : x = ∅ := ZFSet.ext fun a ↦
      ⟨fun ha ↦ by
        have h1 : (1 : Cardinal.{u}) ≤ x.card := by
          have hs : ({a} : ZFSet.{u}) ⊆ x := fun z hz ↦ ZFSet.mem_singleton.mp hz ▸ ha
          have hc := ZFSet.card_le_of_subset hs
          rwa [show ({a} : ZFSet.{u}) = insert a ∅ from rfl,
            ZFSet.card_insert_of_notMem (ZFSet.notMem_empty a), ZFSet.card_empty, zero_add] at hc
        rw [hx0, Nat.cast_zero] at h1
        exact (not_le_of_gt zero_lt_one h1).elim, fun ha ↦ (ZFSet.notMem_empty a ha).elim⟩
    refine ⟨∅, hrud.empty_mem, ?_⟩
    rw [hxEmp, Nat.cast_zero, Ordinal.toZFSet_zero]
    exact ⟨⟨ZFSet.empty_subset _, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩,
      fun _ h ↦ (ZFSet.notMem_empty _ h).elim, fun _ h ↦ (ZFSet.notMem_empty _ h).elim⟩
  | succ n ih =>
    intro x hxM hxn
    have hne : ∃ a, a ∈ x := by
      by_contra h
      have hxEmp : x = ∅ := ZFSet.ext fun a ↦
        ⟨fun ha ↦ (h ⟨a, ha⟩).elim, fun ha ↦ (ZFSet.notMem_empty a ha).elim⟩
      rw [hxEmp, ZFSet.card_empty] at hxn
      exact Nat.succ_ne_zero n (Nat.cast_injective (R := Cardinal.{u}) hxn.symm)
    obtain ⟨a, ha⟩ := hne
    let y := x \ {a}
    have haM := htr.mem_of_mem hxM ha
    have hyM : y ∈ M := hrud.sdiff_mem hxM (hrud.singleton_mem haM)
    have hay : a ∉ y := fun h ↦ (ZFSet.mem_sdiff.mp h).2 (ZFSet.mem_singleton.mpr rfl)
    have hxy : insert a y = x := ZFSet.ext fun z ↦ by
      simp only [ZFSet.mem_insert_iff, y, ZFSet.mem_sdiff, ZFSet.mem_singleton]
      exact ⟨fun h ↦ h.elim (· ▸ ha) And.left, fun hz ↦ (em (z = a)).imp id (⟨hz, ·⟩)⟩
    have hyc : y.card = (n : Cardinal.{u}) := by
      have h1 : y.card + 1 = ((n + 1 : ℕ) : Cardinal.{u}) := by
        rw [← ZFSet.card_insert_of_notMem hay, hxy, hxn]
      have hylt : y.card < ℵ₀ := (le_self_add.trans_eq h1).trans_lt Cardinal.natCast_lt_aleph0
      obtain ⟨k, hk⟩ := Cardinal.lt_aleph0.mp hylt
      rw [hk, ← Nat.cast_add_one] at h1
      have hkn : k = n := Nat.succ.inj (Nat.cast_injective h1)
      rw [hk, hkn]
    obtain ⟨g, hgM, hg⟩ := ih hyM hyc
    let nZ : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
    let nsZ : ZFSet.{u} := ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
    have hnsEq : nsZ = insert nZ nZ := by
      simp only [nsZ, nZ, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
    have hnNotMem : nZ ∉ nZ := ZFSet.mem_irrefl nZ
    let f := insert (ZFSet.pair a nZ) g
    have hfM : f ∈ M := hrud.insert_mem (hrud.pair_mem haM (hrud.natCast_toZFSet_mem n)) hgM
    refine ⟨f, hfM, ⟨fun p hp ↦ ?_, fun u hu ↦ ?_⟩, fun u₁ hu₁ u₂ hu₂ v h1 h2 ↦ ?_,
      fun v hv ↦ ?_⟩
    · rcases ZFSet.mem_insert_iff.mp hp with rfl | hpg
      · exact ZFSet.pair_mem_prod.mpr ⟨ha, by
          change nZ ∈ nsZ; rw [hnsEq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
      · obtain ⟨u, hu, v, hv, rfl⟩ := ZFSet.mem_prod.mp (hg.1.1 hpg)
        exact ZFSet.pair_mem_prod.mpr ⟨(ZFSet.mem_sdiff.mp hu).1, by
          change v ∈ nsZ; rw [hnsEq]; exact ZFSet.mem_insert_iff.mpr (.inr hv)⟩
    · by_cases hua : u = a
      · refine ⟨nZ, ZFSet.mem_insert_iff.mpr (.inl (by rw [hua])), fun v hv ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hv with hEq | hpg
        · exact (ZFSet.pair_injective hEq).2
        · exact (hay (hua ▸ (ZFSet.pair_mem_prod.mp (hg.1.1 hpg)).1)).elim
      · have huy : u ∈ y := ZFSet.mem_sdiff.mpr ⟨hu, fun h ↦ hua (ZFSet.mem_singleton.mp h)⟩
        obtain ⟨v, huv, huniq⟩ := hg.1.2 u huy
        refine ⟨v, ZFSet.mem_insert_iff.mpr (.inr huv), fun w hw ↦ ?_⟩
        rcases ZFSet.mem_insert_iff.mp hw with hEq | hpg
        · exact (hua (ZFSet.pair_injective hEq).1).elim
        · exact huniq w hpg
    · rcases ZFSet.mem_insert_iff.mp h1 with hEq1 | h1g <;>
      rcases ZFSet.mem_insert_iff.mp h2 with hEq2 | h2g
      · exact (ZFSet.pair_injective hEq1).1.trans (ZFSet.pair_injective hEq2).1.symm
      · have hv := (ZFSet.pair_mem_prod.mp (hg.1.1 h2g)).2
        rw [(ZFSet.pair_injective hEq1).2] at hv; exact (hnNotMem hv).elim
      · have hv := (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).2
        rw [(ZFSet.pair_injective hEq2).2] at hv; exact (hnNotMem hv).elim
      · exact hg.2.1 u₁ (ZFSet.pair_mem_prod.mp (hg.1.1 h1g)).1
          u₂ (ZFSet.pair_mem_prod.mp (hg.1.1 h2g)).1 v h1g h2g
    · have hv' : v ∈ insert nZ nZ := by rw [← hnsEq]; exact hv
      rcases ZFSet.mem_insert_iff.mp hv' with rfl | hvn
      · exact ⟨a, ha, ZFSet.mem_insert_iff.mpr (.inl rfl)⟩
      · obtain ⟨u, huy, huv⟩ := hg.2.2 v hvn
        exact ⟨u, (ZFSet.mem_sdiff.mp huy).1, ZFSet.mem_insert_iff.mpr (.inr huv)⟩

/-- Absoluteness of `IsModelFinite`: inside any transitive `ZF`-model class `M`, `x` is
`M`-finite if and only if `x ∈ M` and `x.card < ℵ₀`. -/
theorem IsZFModel.isModelFinite_iff_card_lt_aleph0 (hZF : M.IsZFModel) {x : ZFSet.{u}} :
    M.IsModelFinite x ↔ x ∈ M ∧ x.card < ℵ₀ := by
  constructor
  · rintro ⟨hxM, m, hmω, f, _, hf⟩
    obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    have hc := ZFSet.card_eq_of_isZFBijection hf
    rw [Ordinal.card_toZFSet, Ordinal.card_nat] at hc
    exact ⟨hxM, hc ▸ Cardinal.natCast_lt_aleph0⟩
  · rintro ⟨hxM, hlt⟩
    obtain ⟨n, hn⟩ := Cardinal.lt_aleph0.mp hlt
    obtain ⟨f, hfM, hf⟩ := hZF.exists_bij_nat_of_card_eq n hxM hn
    exact ⟨hxM, (n : Ordinal.{u}).toZFSet,
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n), f, hfM, hf⟩

theorem IsZFModel.isModelFinite_empty (hZF : M.IsZFModel) : M.IsModelFinite ∅ :=
  hZF.isModelFinite_iff_card_lt_aleph0.mpr
    ⟨hZF.isRudimentaryClosed.empty_mem, ZFSet.card_empty ▸ Cardinal.aleph0_pos⟩

theorem IsZFModel.isModelFinite_mono (hZF : M.IsZFModel) {a b : ZFSet.{u}}
    (haM : a ∈ M) (hab : a ⊆ b) (hb : M.IsModelFinite b) : M.IsModelFinite a :=
  hZF.isModelFinite_iff_card_lt_aleph0.mpr
    ⟨haM, (ZFSet.card_le_of_subset hab).trans_lt
      (hZF.isModelFinite_iff_card_lt_aleph0.mp hb).2⟩

theorem IsZFModel.isModelFinite_insert (hZF : M.IsZFModel) {a x : ZFSet.{u}}
    (haM : a ∈ M) (hx : M.IsModelFinite x) : M.IsModelFinite (insert a x) := by
  have hx' := hZF.isModelFinite_iff_card_lt_aleph0.mp hx
  refine hZF.isModelFinite_iff_card_lt_aleph0.mpr ⟨hZF.isRudimentaryClosed.insert_mem haM hx'.1, ?_⟩
  by_cases hax : a ∈ x
  · have hEq : insert a x = x := ZFSet.ext fun z ↦
      ⟨fun hz ↦ (ZFSet.mem_insert_iff.mp hz).elim (· ▸ hax) id,
        fun hz ↦ ZFSet.mem_insert_iff.mpr (.inr hz)⟩
    rw [hEq]; exact hx'.2
  · rw [ZFSet.card_insert_of_notMem hax]
    exact Cardinal.add_lt_aleph0 hx'.2 Cardinal.one_lt_aleph0

theorem IsZFModel.isModelFinite_union (hZF : M.IsZFModel) {x y : ZFSet.{u}}
    (hx : M.IsModelFinite x) (hy : M.IsModelFinite y) : M.IsModelFinite (x ∪ y) := by
  have hx' := hZF.isModelFinite_iff_card_lt_aleph0.mp hx
  have hy' := hZF.isModelFinite_iff_card_lt_aleph0.mp hy
  exact hZF.isModelFinite_iff_card_lt_aleph0.mpr
    ⟨hZF.isRudimentaryClosed.union_mem hx'.1 hy'.1,
      ZFSet.card_union_le.trans_lt (Cardinal.add_lt_aleph0 hx'.2 hy'.2)⟩

theorem IsZFModel.isModelFinite_isModelCountable (_hZF : M.IsZFModel) {x : ZFSet.{u}}
    (hx : M.IsModelFinite x) : M.IsModelCountable x := by
  obtain ⟨hxM, m, hmω, f, hfM, hf⟩ := hx
  obtain ⟨α, hαω, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hmω
  exact ⟨hxM, f, hfM, hf.isZFInjection.mono_codomain fun u hu ↦
    (ZFSet.isOrdinal_toZFSet Ordinal.omega0).isTransitive.mem_trans hu hmω⟩

/-- The set `(A ⇀_fin B)^M` of `M`-finite partial functions from `A` to `B` inside `M`. -/
noncomputable def finPartialFuncsIn (M : ZFClass.{u}) (A B : ZFSet.{u}) : ZFSet.{u} :=
  (M.powersetIn (A.prod B)).sep fun f ↦ ZFSet.IsPartialFunc f ∧ M.IsModelFinite f.dom

theorem finPartialFuncsIn_def (M : ZFClass.{u}) (A B : ZFSet.{u}) :
    M.finPartialFuncsIn A B =
      (M.powersetIn (A.prod B)).sep fun f ↦ ZFSet.IsPartialFunc f ∧ M.IsModelFinite f.dom := rfl

@[simp]
theorem mem_finPartialFuncsIn_iff {A B f : ZFSet.{u}} :
    f ∈ M.finPartialFuncsIn A B ↔
      f ⊆ A.prod B ∧ f ∈ M ∧ ZFSet.IsPartialFunc f ∧ M.IsModelFinite f.dom := by
  simp only [finPartialFuncsIn, ZFSet.mem_sep, mem_powersetIn_iff, and_assoc]

theorem IsZFModel.finPartialFuncsIn_mem (hZF : M.IsZFModel) {A B : ZFSet.{u}}
    (hAM : A ∈ M) (hBM : B ∈ M) : M.finPartialFuncsIn A B ∈ M := by
  let htr := hZF.isTransitiveClass
  have hP := hZF.powersetIn_mem (hZF.isRudimentaryClosed.prod_mem hAM hBM)
  have hdef : M.StDef 1 (fun xs ↦ ZFSet.IsPartialFunc (xs 0).val ∧
      M.IsModelFinite (xs 0).val.dom) :=
    StDef.congr (fun xs ↦ by
      simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      exact and_congr_right fun _ ↦
        ⟨fun h ↦ ⟨⟨_, hZF.stDmMem (xs 0).property⟩, rfl, h⟩, fun ⟨d, hd, h⟩ ↦ hd ▸ h⟩) <|
    (isDef_isPartialFunc htr).and
      (StDef.ex (((isDef_isDom htr).relabel ![1, 0]).and
        ((isDef_isModelFinite htr hZF.stOmg0_toZFSet_mem).relabel ![0])))
  exact hdef.sep_mem htr hZF.satisfiesComprehension hP

end ModelFinite

/-! ### 2. Cardinality of Finite Partial Functions and Weak-Power Bounds -/

section CardinalBounds

private lemma isDef_pairPairMem_const (hZF : M.IsZFModel) (π : M) :
    M.StDef 3 (fun xs ↦ ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val) (xs 2).val ∈ π.val) :=
  StDef.congr (fun xs ↦ by
    simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exact ⟨fun h ↦ ⟨⟨_, hZF.isRudimentaryClosed.pair_mem (xs 0).property (xs 1).property⟩, rfl, h⟩,
      fun ⟨_, e, h⟩ ↦ e ▸ h⟩) <|
  StDef.ex (((isDef_isPair hZF.isTransitiveClass).relabel ![1, 2, 0]).and
    (stDef_pairMem_const hZF.isTransitiveClass π 0 3))

/-- For any infinite `M`-cardinal `κ`, the set `M.finPartialFuncsIn κ.toZFSet κ.toZFSet` of finite
partial functions `κ ⇀_fin κ` injects inside `M` into `κ.toZFSet`. -/
theorem IsZFModel.finPartialFuncsIn_inj (hZF : M.IsZFModel) {κ : Ordinal.{u}}
    (hω : Ordinal.omega0 ≤ κ) (hκ : M.IsInnerModelCardinal κ) :
    ∃ g ∈ M, ZFSet.IsZFInjection (M.finPartialFuncsIn κ.toZFSet κ.toZFSet) κ.toZFSet g := by
  let htr := hZF.isTransitiveClass; let hrud := hZF.isRudimentaryClosed
  let hcomp := hZF.satisfiesComprehension
  have hκM : κ.toZFSet ∈ M := hκ.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans_le hω)
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hω hκ
  -- Step 1: Recursive family `H(n) : (κ^n)^M ↪ κ` for `n < ω`.
  let Step : M → M → M → Prop := fun α g y ↦
    (α.val = ∅ ∧ y.val = {ZFSet.pair ∅ ∅}) ∨
    (∃ β h : M, α.val = insert β.val β.val ∧ ZFSet.pair β.val h.val ∈ g.val ∧
      ∀ p : M, p.val ∈ y.val ↔ ∃ f f' c d v : M,
        ZFSet.IsFunc α.val κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val β.val ∧
        ZFSet.pair f'.val c.val ∈ h.val ∧ ZFSet.pair β.val d.val ∈ f.val ∧
        ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p.val = ZFSet.pair f.val v.val) ∨
    (α.val ≠ ∅ ∧ (¬ ∃ β h : M, α.val = insert β.val β.val ∧ ZFSet.pair β.val h.val ∈ g.val) ∧
        y.val = ∅)
  have hPair3 := isDef_pairPairMem_const hZF ⟨π, hπM⟩
  have hStepDef : M.StDef 3 (fun xs ↦ Step (xs 0) (xs 1) (xs 2)) := by
    have hbase : M.StDef 3 (fun xs ↦ (xs 0).val = ∅ ∧ (xs 2).val = {ZFSet.pair ∅ ∅}) :=
      StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
        (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).and
          (StDef.of_const_eq 2 ⟨{ZFSet.pair ∅ ∅},
            hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hrud.empty_mem)⟩)
    have hsuccBody : M.StDef 5 (fun xs ↦ ∀ p : M, p.val ∈ (xs 4).val ↔ ∃ f f' c d v : M,
        ZFSet.IsFunc (xs 2).val κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val (xs 0).val ∧
        ZFSet.pair f'.val c.val ∈ (xs 1).val ∧ ZFSet.pair (xs 0).val d.val ∈ f.val ∧
        ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p.val = ZFSet.pair f.val v.val) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.all ((StDef.of_mem 0 5).iff <|
        StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
          ((((isDef_isFunc htr).relabel ![1, 0, 2]).fix ⟨_, hκM⟩).relabel ![8, 4]).and <|
          ((isDef_isFuncRestrict htr).relabel ![4, 6, 3]).and <|
          ((isDef_pairMem htr).relabel ![3, 2, 7]).and <|
          ((isDef_pairMem htr).relabel ![6, 1, 4]).and <|
          (hPair3.relabel ![2, 1, 0]).and <|
          ((isDef_isPair htr).relabel ![4, 0, 5]))))))
    have hsucc : M.StDef 3 (fun xs ↦ ∃ β h : M, (xs 0).val = insert β.val β.val ∧
        ZFSet.pair β.val h.val ∈ (xs 1).val ∧ ∀ p : M, p.val ∈ (xs 2).val ↔ ∃ f f' c d v : M,
          ZFSet.IsFunc (xs 0).val κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val β.val ∧
          ZFSet.pair f'.val c.val ∈ h.val ∧ ZFSet.pair β.val d.val ∈ f.val ∧
          ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p.val = ZFSet.pair f.val v.val) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (((isDef_isInsert htr).relabel ![1, 1, 2]).and <|
        ((isDef_pairMem htr).relabel ![1, 0, 3]).and <| hsuccBody.relabel ![1, 0, 2, 3, 4]))
    have hhasSucc : M.StDef 3 (fun xs ↦ ∃ β h : M, (xs 0).val = insert β.val β.val ∧
        ZFSet.pair β.val h.val ∈ (xs 1).val) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (((isDef_isInsert htr).relabel ![1, 1, 2]).and
        ((isDef_pairMem htr).relabel ![1, 0, 3])))
    have hfallback : M.StDef 3 (fun xs ↦ (xs 0).val ≠ ∅ ∧
        (¬ ∃ β h : M, (xs 0).val = insert β.val β.val ∧ ZFSet.pair β.val h.val ∈ (xs 1).val) ∧
        (xs 2).val = ∅) :=
      StDef.congr (fun xs ↦ by simp [Subtype.ext_iff]) <|
      (StDef.of_const_eq 0 ⟨∅, hrud.empty_mem⟩).not.and <|
        hhasSucc.not.and (StDef.of_const_eq 2 ⟨∅, hrud.empty_mem⟩)
    exact StDef.congr (fun xs ↦ by simp [Step]) (hbase.or (hsucc.or hfallback))
  have hStepTot : ∀ (α : Ordinal.{u}) (hα : α < Ordinal.omega0) (g : M),
      M.IsRecSeq Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hωM⟩ g →
      ∃! y : M, Step ⟨α.toZFSet, hZF.stToZFSet_mm_ofle hα.le hωM⟩ g y := by
    intro α hα g hg
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hα
    cases n with
    | zero =>
      have hα0 : ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by
        rw [Nat.cast_zero, Ordinal.toZFSet_zero]
      have h0M : ({ZFSet.pair ∅ ∅} : ZFSet.{u}) ∈ M :=
        hrud.singleton_mem (hrud.pair_mem hrud.empty_mem hrud.empty_mem)
      refine ⟨⟨_, h0M⟩, .inl ⟨hα0, rfl⟩, fun y hy ↦ ?_⟩
      rcases hy with ⟨_, hyEq⟩ | ⟨β, _, hβ, _, _⟩ | ⟨hne, _, _⟩
      · exact Subtype.ext hyEq
      · dsimp only at hβ
        have hβMem : β.val ∈ ((0 : ℕ) : Ordinal.{u}).toZFSet := by
          rw [hβ]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        rw [hα0] at hβMem
        exact (ZFSet.notMem_empty β.val hβMem).elim
      · exact (hne hα0).elim
    | succ n =>
      let nZ : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
      let nsZ : ZFSet.{u} := ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
      have hnsEq : nsZ = insert nZ nZ := by
        simp only [nsZ, nZ, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      have hnM : nZ ∈ M := hrud.natCast_toZFSet_mem n
      have hnsM : nsZ ∈ M := hrud.natCast_toZFSet_mem (n + 1)
      have hnMem : nZ ∈ nsZ := hnsEq ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
      have hnDom : nZ ∈ g.val.dom := by rw [hg.2.2.1]; exact hnMem
      obtain ⟨h0, hnh0⟩ := ZFSet.mem_dom_iff.mp hnDom
      have hh0M : h0 ∈ M := pair_right_mem htr (htr.mem_of_mem g.property hnh0)
      let Fns := M.funcSpaceIn nsZ κ.toZFSet
      have hFnsM : Fns ∈ M := hZF.funcSpaceIn_mem hnsM hκM
      let y0 := (Fns.prod κ.toZFSet).sep fun p ↦ ∃ f f' c d v : M,
        ZFSet.IsFunc nsZ κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val nZ ∧
        ZFSet.pair f'.val c.val ∈ h0 ∧ ZFSet.pair nZ d.val ∈ f.val ∧
        ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p = ZFSet.pair f.val v.val
      have hy0M : y0 ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val]) <|
          StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
            ((((isDef_isFunc htr).fix ⟨nsZ, hnsM⟩).fix ⟨_, hκM⟩).relabel ![4]).and <|
            ((((isDef_isFuncRestrict htr).relabel ![1, 0, 2]).fix
              ⟨nZ, hnM⟩).relabel ![4, 3]).and <|
            (stDef_pairMem_const htr ⟨h0, hh0M⟩ 3 2).and <|
            (((isDef_pairMem htr).fix ⟨nZ, hnM⟩).relabel ![1, 4]).and <|
            (hPair3.relabel ![2, 1, 0]).and <|
            ((isDef_isPair htr).relabel ![4, 0, 5])))))).sep_mem htr hcomp (hrud.prod_mem hFnsM hκM)
      have huniqIns : ∀ β : M, nsZ = insert β.val β.val → β.val = nZ := fun β hβ ↦ by
        have h1 : β.val ∈ insert nZ nZ := by
          rw [← hnsEq, hβ]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        have h2 : nZ ∈ insert β.val β.val := by
          rw [← hβ, hnsEq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
        rcases ZFSet.mem_insert_iff.mp h1 with hEq | hβn
        · exact hEq
        · rcases ZFSet.mem_insert_iff.mp h2 with hEq | hnβ
          · exact hEq.symm
          · exact (ZFSet.mem_asymm hβn hnβ).elim
      have hmemY0 : ∀ p : M, p.val ∈ y0 ↔ ∃ f f' c d v : M,
          ZFSet.IsFunc nsZ κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val nZ ∧
          ZFSet.pair f'.val c.val ∈ h0 ∧ ZFSet.pair nZ d.val ∈ f.val ∧
          ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p.val = ZFSet.pair f.val v.val :=
              fun p ↦ by
        simp only [y0, ZFSet.mem_sep]
        refine ⟨And.right, fun h ↦ ⟨?_, h⟩⟩
        obtain ⟨f, _, c, d, v, hf, _, _, _, hpπ, hpEq⟩ := h
        exact hpEq ▸ ZFSet.pair_mem_prod.mpr
          ⟨mem_funcSpaceIn_iff.mpr ⟨f.property, hf⟩, (ZFSet.pair_mem_prod.mp (hπ.1.1 hpπ)).2⟩
      refine ⟨⟨y0, hy0M⟩, .inr (.inl ⟨⟨nZ, hnM⟩, ⟨h0, hh0M⟩, hnsEq, hnh0, hmemY0⟩), fun y hy ↦ ?_⟩
      rcases hy with ⟨h0Eq, _⟩ | ⟨β, h, hβEq, hβh, hmem⟩ | ⟨_, hno, _⟩
      · exact (ZFSet.notMem_empty nZ (h0Eq ▸ hnMem)).elim
      · have hβn : β.val = nZ := huniqIns β hβEq
        have hhEq : h.val = h0 := hg.2.1.2 nZ h.val h0 (hβn ▸ hβh) hnh0
        apply Subtype.ext; apply ZFSet.ext; intro p
        refine ⟨fun hp ↦ (hmemY0 ⟨p, htr.mem_of_mem y.property hp⟩).mpr
            (by rw [← hβn, ← hhEq]; exact (hmem ⟨p, htr.mem_of_mem y.property hp⟩).mp hp),
          fun hp ↦ (hmem ⟨p, htr.mem_of_mem hy0M hp⟩).mpr
            (by rw [hβn, hhEq]; exact (hmemY0 ⟨p, htr.mem_of_mem hy0M hp⟩).mp hp)⟩
      · exact (hno ⟨⟨nZ, hnM⟩, ⟨h0, hh0M⟩, hnsEq, hnh0⟩).elim
  obtain ⟨H, hHrec, _⟩ := hZF.transfiniteRecursion hωM hStepDef hStepTot
  -- Step 2: Verify by induction on `n : ℕ` that `H(n)` injects `(κ^n)^M ↪ κ`.
  have hHinj : ∀ n : ℕ, ∃ h ∈ M, ZFSet.pair (n : Ordinal.{u}).toZFSet h ∈ H.val ∧
      ZFSet.IsZFInjection (M.funcSpaceIn (n : Ordinal.{u}).toZFSet κ.toZFSet) κ.toZFSet h := by
    intro n
    induction n with
    | zero =>
      have h0ω : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 0)
      have h0Dom : ((0 : ℕ) : Ordinal.{u}).toZFSet ∈ H.val.dom := by rw [hHrec.2.2.1]; exact h0ω
      obtain ⟨h, h0h⟩ := ZFSet.mem_dom_iff.mp h0Dom
      have hhM := pair_right_mem htr (htr.mem_of_mem H.property h0h)
      have hstep := hHrec.2.2.2 ⟨_, htr.mem_of_mem hωM h0ω⟩ h0ω
        ⟨_, hZF.funcRestrict_mem H.property (hrud.natCast_toZFSet_mem 0)⟩ ⟨h, hhM⟩ rfl h0h
      have h0Eq : ((0 : ℕ) : Ordinal.{u}).toZFSet = ∅ := by rw [Nat.cast_zero, Ordinal.toZFSet_zero]
      have hhEq : h = {ZFSet.pair ∅ ∅} := by
        rcases hstep with ⟨_, heq⟩ | ⟨β, _, hβ, _, _⟩ | ⟨hne, _, _⟩
        · exact heq
        · dsimp only at hβ
          have hβMem : β.val ∈ ((0 : ℕ) : Ordinal.{u}).toZFSet := by
            rw [hβ]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
          rw [h0Eq] at hβMem
          exact (ZFSet.notMem_empty β.val hβMem).elim
        · exact (hne h0Eq).elim
      refine ⟨h, hhM, h0h, ?_⟩
      rw [hhEq, h0Eq]
      have hEmpFunc : ∀ f, f ∈ M.funcSpaceIn ∅ κ.toZFSet ↔ f = ∅ := fun f ↦ by
        rw [mem_funcSpaceIn_iff]
        refine ⟨fun ⟨_, hf⟩ ↦ ZFSet.ext fun p ↦ ⟨fun hp ↦
            let ⟨a, ha, _, _, _⟩ := ZFSet.mem_prod.mp (hf.1 hp); (ZFSet.notMem_empty a ha).elim,
          fun hp ↦ (ZFSet.notMem_empty p hp).elim⟩, fun hEq ↦ hEq.symm ▸ ⟨hrud.empty_mem,
            ⟨ZFSet.empty_subset _, fun _ ha ↦ (ZFSet.notMem_empty _ ha).elim⟩⟩⟩
      refine ⟨⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩, fun f₁ hf₁ f₂ hf₂ _ _ _ ↦
        ((hEmpFunc f₁).mp hf₁).trans ((hEmpFunc f₂).mp hf₂).symm⟩
      · rw [ZFSet.mem_singleton.mp hp]
        exact ZFSet.pair_mem_prod.mpr ⟨(hEmpFunc ∅).mpr rfl, h0κ⟩
      · rw [(hEmpFunc f).mp hf]
        exact ⟨∅, ZFSet.mem_singleton.mpr rfl,
          fun v hv ↦ (ZFSet.pair_injective (ZFSet.mem_singleton.mp hv)).2⟩
    | succ n ih =>
      obtain ⟨hprev, hhprevM, hnp, hhprevInj⟩ := ih
      let nZ : ZFSet.{u} := (n : Ordinal.{u}).toZFSet
      let nsZ : ZFSet.{u} := ((n + 1 : ℕ) : Ordinal.{u}).toZFSet
      have hnsω : nsZ ∈ Ordinal.omega0.toZFSet :=
        Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 (n + 1))
      have hnsEq : nsZ = insert nZ nZ := by
        simp only [nsZ, nZ, Nat.cast_add, Nat.cast_one, Ordinal.toZFSet_add_one]
      have hnMem : nZ ∈ nsZ := hnsEq ▸ ZFSet.mem_insert_iff.mpr (.inl rfl)
      have hnsDom : nsZ ∈ H.val.dom := by rw [hHrec.2.2.1]; exact hnsω
      obtain ⟨h, hnsh⟩ := ZFSet.mem_dom_iff.mp hnsDom
      have hhM := pair_right_mem htr (htr.mem_of_mem H.property hnsh)
      have hstep := hHrec.2.2.2 ⟨nsZ, htr.mem_of_mem hωM hnsω⟩ hnsω
        ⟨_, hZF.funcRestrict_mem H.property (hrud.natCast_toZFSet_mem (n + 1))⟩ ⟨h, hhM⟩ rfl hnsh
      have hnhRest : ZFSet.pair nZ hprev ∈ ZFSet.funcRestrict H.val nsZ :=
        ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hnp, hnMem⟩
      have hmemH : ∀ p : M, p.val ∈ h ↔ ∃ f f' c d v : M,
          ZFSet.IsFunc nsZ κ.toZFSet f.val ∧ f'.val = ZFSet.funcRestrict f.val nZ ∧
          ZFSet.pair f'.val c.val ∈ hprev ∧ ZFSet.pair nZ d.val ∈ f.val ∧
          ZFSet.pair (ZFSet.pair c.val d.val) v.val ∈ π ∧ p.val = ZFSet.pair f.val v.val := by
        rcases hstep with ⟨h0Eq, _⟩ | ⟨β, h', hβEq, hβh', hmem⟩ | ⟨_, hno, _⟩
        · exact (ZFSet.notMem_empty nZ (h0Eq ▸ hnMem)).elim
        · have hβn : β.val = nZ := by
            dsimp only at hβEq
            have h1 : β.val ∈ insert nZ nZ := by
              rw [← hnsEq, hβEq]; exact ZFSet.mem_insert_iff.mpr (.inl rfl)
            have h2 : nZ ∈ insert β.val β.val := by
              rw [← hβEq]; exact hnMem
            rcases ZFSet.mem_insert_iff.mp h1 with hEq | hβn
            · exact hEq
            · rcases ZFSet.mem_insert_iff.mp h2 with hEq | hnβ
              · exact hEq.symm
              · exact (ZFSet.mem_asymm hβn hnβ).elim
          have hh'Eq : h'.val = hprev :=
            hHrec.2.1.restrict.2 nZ h'.val hprev (hβn ▸ hβh') hnhRest
          intro p; rw [hmem p, hβn, hh'Eq]
        · exact (hno ⟨⟨nZ, hrud.natCast_toZFSet_mem n⟩, ⟨hprev, hhprevM⟩, hnsEq, hnhRest⟩).elim
      refine ⟨h, hhM, hnsh, ⟨⟨fun p hp ↦ ?_, fun f hf ↦ ?_⟩, fun f₁ hf₁ f₂ hf₂ v h1 h2 ↦ ?_⟩⟩
      · obtain ⟨f, _, c, d, v, hf, _, _, _, hpπ, hpEq⟩ :=
          (hmemH ⟨p, htr.mem_of_mem hhM hp⟩).mp hp
        dsimp only at hpEq; rw [hpEq]
        exact ZFSet.pair_mem_prod.mpr
          ⟨mem_funcSpaceIn_iff.mpr ⟨f.property, hf⟩, (ZFSet.pair_mem_prod.mp (hπ.1.1 hpπ)).2⟩
      · obtain ⟨hfM, hfFunc⟩ := mem_funcSpaceIn_iff.mp hf
        let f' := ZFSet.funcRestrict f nZ
        have hf'M : f' ∈ M := hZF.funcRestrict_mem hfM (hrud.natCast_toZFSet_mem n)
        have hf'In : f' ∈ M.funcSpaceIn nZ κ.toZFSet :=
          mem_funcSpaceIn_iff.mpr ⟨hf'M, hfFunc.restrict fun z hz ↦ by
            change z ∈ nsZ; rw [hnsEq]; exact ZFSet.mem_insert_iff.mpr (.inr hz)⟩
        obtain ⟨c, hfc, hfcU⟩ := hhprevInj.1.2 f' hf'In
        have hcκ := (ZFSet.pair_mem_prod.mp (hhprevInj.1.1 hfc)).2
        obtain ⟨d, hnd, hndU⟩ := hfFunc.2 nZ hnMem
        have hdκ := (ZFSet.pair_mem_prod.mp (hfFunc.1 hnd)).2
        obtain ⟨v, hcdv, hcdvU⟩ := hπ.1.2 (ZFSet.pair c d) (ZFSet.pair_mem_prod.mpr ⟨hcκ, hdκ⟩)
        have hvM := pair_right_mem htr (htr.mem_of_mem hπM hcdv)
        refine ⟨v, (hmemH ⟨_, hrud.pair_mem hfM hvM⟩).mpr
            ⟨⟨f, hfM⟩, ⟨f', hf'M⟩, ⟨c, htr.mem_of_mem hκM hcκ⟩, ⟨d, htr.mem_of_mem hκM hdκ⟩,
              ⟨v, hvM⟩, hfFunc, rfl, hfc, hnd, hcdv, rfl⟩, fun v' hv' ↦ ?_⟩
        obtain ⟨f₁, f₁', c₁, d₁, v₁, _, hf₁', hf₁'c, hnd₁, hcdv₁, hpEq⟩ :=
          (hmemH ⟨_, htr.mem_of_mem hhM hv'⟩).mp hv'
        obtain ⟨ef, ev⟩ := ZFSet.pair_injective hpEq
        have hf'eq : f₁'.val = f' := by rw [hf₁', ← ef]
        have ec : c₁.val = c := hfcU c₁.val (hf'eq ▸ hf₁'c)
        have ed : d₁.val = d := hndU d₁.val (ef ▸ hnd₁)
        exact ev.trans (hcdvU v₁.val (ec ▸ ed ▸ hcdv₁))
      · obtain ⟨f₁', r₁, c₁, d₁, v₁, hf₁F, hr₁, hr₁c, hnd₁, hcd₁, hp1⟩ :=
          (hmemH ⟨_, htr.mem_of_mem hhM h1⟩).mp h1
        obtain ⟨f₂', r₂, c₂, d₂, v₂, hf₂F, hr₂, hr₂c, hnd₂, hcd₂, hp2⟩ :=
          (hmemH ⟨_, htr.mem_of_mem hhM h2⟩).mp h2
        obtain ⟨ef1, ev1⟩ := ZFSet.pair_injective hp1
        obtain ⟨ef2, ev2⟩ := ZFSet.pair_injective hp2
        have hcdEq := hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hcd₁)).1
          _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hcd₂)).1 v₁.val hcd₁ (ev1.symm.trans ev2 ▸ hcd₂)
        obtain ⟨ec, ed⟩ := ZFSet.pair_injective hcdEq
        have hrEq : r₁.val = r₂.val := hhprevInj.2
          r₁.val (ZFSet.pair_mem_prod.mp (hhprevInj.1.1 hr₁c)).1
          r₂.val (ZFSet.pair_mem_prod.mp (hhprevInj.1.1 hr₂c)).1 c₁.val hr₁c (ec ▸ hr₂c)
        rw [ef1, ef2]
        apply ZFSet.ext; intro q
        have hqiff : ∀ f : M, ZFSet.IsFunc nsZ κ.toZFSet f.val →
            (q ∈ f.val ↔ q ∈ ZFSet.funcRestrict f.val nZ ∨ ∃ b, ZFSet.pair nZ b ∈ f.val ∧
              q = ZFSet.pair nZ b) := fun f hf ↦ by
          refine ⟨fun hq ↦ ?_, fun h ↦ h.elim (fun h1 ↦ (ZFSet.mem_funcRestrict_iff.mp h1).1)
            fun ⟨_, hb, e⟩ ↦ e ▸ hb⟩
          obtain ⟨a, ha, b, _, rfl⟩ := ZFSet.mem_prod.mp (hf.1 hq)
          rcases ZFSet.mem_insert_iff.mp (hnsEq ▸ ha) with rfl | han
          · exact .inr ⟨b, hq, rfl⟩
          · exact .inl (ZFSet.pair_mem_funcRestrict_iff.mpr ⟨hq, han⟩)
        rw [hqiff f₁' hf₁F, hqiff f₂' hf₂F, ← hr₁, ← hr₂, hrEq]
        refine or_congr Iff.rfl ⟨fun ⟨b, hb, e⟩ ↦ ⟨b, ?_, e⟩, fun ⟨b, hb, e⟩ ↦ ⟨b, ?_, e⟩⟩
        · have hbd : b = d₁.val := (hf₁F.2 nZ hnMem).unique hb hnd₁
          exact hbd ▸ ed ▸ hnd₂
        · have hbd : b = d₂.val := (hf₂F.2 nZ hnMem).unique hb hnd₂
          exact hbd ▸ ed.symm ▸ hnd₁
  -- Step 3: Encode each `p ∈ M.finPartialFuncsIn κ κ` via `(n, iso_dom, p ∘ iso_dom)`.
  let U := M.finPartialFuncsIn κ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.finPartialFuncsIn_mem hκM hκM
  let epsK := (κ.toZFSet.prod κ.toZFSet).sep fun q ↦ ∃ a b : M,
    a.val ∈ κ.toZFSet ∧ b.val ∈ κ.toZFSet ∧ a.val ∈ b.val ∧ q = ZFSet.pair a.val b.val
  have hepsKM : epsK ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex ((StDef.of_mem_const 1 ⟨_, hκM⟩).and <|
        (StDef.of_mem_const 0 ⟨_, hκM⟩).and <| (StDef.of_mem 1 0).and
        ((isDef_isPair htr).relabel ![1, 0, 2])))).sep_mem htr hcomp (hrud.prod_mem hκM hκM)
  have hepsKIff : ∀ a b, ZFSet.pair a b ∈ epsK ↔ a ∈ κ.toZFSet ∧ b ∈ κ.toZFSet ∧ a ∈ b := by
    intro a b; simp only [epsK, ZFSet.mem_sep, ZFSet.pair_mem_prod]
    refine ⟨fun ⟨⟨ha, hb⟩, _, _, _, _, hab, hEq⟩ ↦ ?_, fun ⟨ha, hb, hab⟩ ↦
      ⟨⟨ha, hb⟩, ⟨a, htr.mem_of_mem hκM ha⟩, ⟨b, htr.mem_of_mem hκM hb⟩, ha, hb, hab, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := ZFSet.pair_injective hEq; exact ⟨ha, hb, hab⟩
  let enc := (U.prod κ.toZFSet).sep fun q ↦ ∃ p n d iso val h c₁ c₂ c₁₂ w : M,
    p.val ∈ U ∧ n.val ∈ Ordinal.omega0.toZFSet ∧ d.val = p.val.dom ∧
    ZFSet.IsZFOrdRelIso iso.val n.val d.val epsK ∧ ZFSet.IsFunc n.val κ.toZFSet val.val ∧
    (∀ i a b : M, ZFSet.pair i.val a.val ∈ iso.val → ZFSet.pair a.val b.val ∈ p.val →
      ZFSet.pair i.val b.val ∈ val.val) ∧
    ZFSet.pair n.val h.val ∈ H.val ∧ ZFSet.pair iso.val c₁.val ∈ h.val ∧
        ZFSet.pair val.val c₂.val ∈ h.val ∧
    ZFSet.pair (ZFSet.pair c₁.val c₂.val) c₁₂.val ∈ π ∧
        ZFSet.pair (ZFSet.pair n.val c₁₂.val) w.val ∈ π ∧
    q = ZFSet.pair p.val w.val
  have hencM : enc ∈ M := by
    have hcompP : M.StDef 3 (fun xs ↦ ∀ i a b : M, ZFSet.pair i.val a.val ∈ (xs 0).val →
        ZFSet.pair a.val b.val ∈ (xs 1).val → ZFSet.pair i.val b.val ∈ (xs 2).val) :=
      StDef.all (StDef.all (StDef.all (((isDef_pairMem htr).relabel ![2, 1, 3]).imp
        (((isDef_pairMem htr).relabel ![1, 0, 4]).imp ((isDef_pairMem htr).relabel ![2, 0, 5])))))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex
        (StDef.ex <|
          (StDef.of_mem_const 9 ⟨U, hUM⟩).and <|
          (StDef.of_mem_const 8 ⟨_, hωM⟩).and <|
          ((isDef_isDom htr).relabel ![9, 7]).and <|
          ((((isDef_isOrdRelIso htr).relabel ![1, 2, 3, 0]).fix ⟨epsK, hepsKM⟩).relabel
              ![6, 8, 7]).and <|
          ((((isDef_isFunc htr).relabel ![1, 0, 2]).fix ⟨_, hκM⟩).relabel ![8, 5]).and <|
          (hcompP.relabel ![6, 9, 5]).and <|
          (stDef_pairMem_const htr ⟨H.val, H.property⟩ 8 4).and <|
          ((isDef_pairMem htr).relabel ![6, 3, 4]).and <|
          ((isDef_pairMem htr).relabel ![5, 2, 4]).and <|
          (hPair3.relabel ![3, 2, 1]).and <|
          (hPair3.relabel ![8, 1, 0]).and <|
          ((isDef_isPair htr).relabel ![9, 0, 10]))))))))))).sep_mem htr hcomp
      (hrud.prod_mem hUM hκM)
  refine ⟨enc, hencM, ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun p hp ↦ ?_⟩,
    fun p₁ _ p₂ _ w h1 h2 ↦ ?_⟩⟩
  · obtain ⟨hpSub, hpM, hpPF, hpFin⟩ := mem_finPartialFuncsIn_iff.mp hp
    have hdSub : p.dom ⊆ κ.toZFSet := fun a ha ↦
      let ⟨b, hab⟩ := ZFSet.mem_dom_iff.mp ha; (ZFSet.pair_mem_prod.mp (hpSub hab)).1
    have hdM : p.dom ∈ M := hZF.stDmMem hpM
    obtain ⟨α, _, _, iso, hisoM, hiso⟩ := hZF.stExst_ord_relIso_eps hdM hdSub
    have hαFin : α.card < ℵ₀ := by
      have hc := ZFSet.card_eq_of_isZFBijection hiso.isZFBijection
      rw [Ordinal.card_toZFSet] at hc
      exact hc ▸ (hZF.isModelFinite_iff_card_lt_aleph0.mp hpFin).2
    have hαω : α < Ordinal.omega0 := by
      by_contra hge
      exact (not_le_of_gt hαFin) (Ordinal.card_omega0 ▸ Ordinal.card_le_card (not_lt.mp hge))
    obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp hαω
    have hnω : (n : Ordinal.{u}).toZFSet ∈ Ordinal.omega0.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.natCast_lt_omega0 n)
    have hnκ : (n : Ordinal.{u}).toZFSet ∈ κ.toZFSet :=
      Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 n).trans_le hω)
    have hisoEpsK : ZFSet.IsZFOrdRelIso iso (n : Ordinal.{u}).toZFSet p.dom epsK := by
      refine ⟨hiso.1, hiso.2.1, hiso.2.2.1, fun u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2 ↦ ?_⟩
      rw [hepsKIff v₁ v₂, and_iff_right (hdSub hv₁), and_iff_right (hdSub hv₂)]
      have h1d := ZFSet.mem_dom_iff.mp hv₁; have h2d := ZFSet.mem_dom_iff.mp hv₂
      have := hiso.2.2.2 u₁ hu₁ u₂ hu₂ v₁ hv₁ v₂ hv₂ h1 h2
      simpa [ZFSet.mem_sep, ZFSet.pair_mem_prod, h1d, h2d] using this
    let val := ZFSet.funcComp (n : Ordinal.{u}).toZFSet κ.toZFSet iso p
    have hvalM : val ∈ M := hZF.funcComp_mem (hrud.natCast_toZFSet_mem n) hdM hκM hisoM hpM
      hiso.2.1.1
    have hvalFunc : ZFSet.IsFunc (n : Ordinal.{u}).toZFSet κ.toZFSet val := by
      refine ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun i hi ↦ ?_⟩
      obtain ⟨a, hia, haU⟩ := hiso.2.1.2 i hi
      have haD := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 hia)).2
      obtain ⟨b, hab⟩ := ZFSet.mem_dom_iff.mp haD
      have hbκ := (ZFSet.pair_mem_prod.mp (hpSub hab)).2
      refine ⟨b, ZFSet.pair_mem_funcComp_iff.mpr ⟨hi, hbκ, a, hia, hab⟩, fun b' hb' ↦ ?_⟩
      obtain ⟨_, _, a', hia', ha'b'⟩ := ZFSet.pair_mem_funcComp_iff.mp hb'
      exact hpPF.2 a b' b (haU a' hia' ▸ ha'b') hab
    obtain ⟨h, hhM, hnh, hhInj⟩ := hHinj n
    have hisoIn : iso ∈ M.funcSpaceIn (n : Ordinal.{u}).toZFSet κ.toZFSet :=
      mem_funcSpaceIn_iff.mpr ⟨hisoM, hiso.2.1.1.trans fun q hq ↦
        let ⟨i, hi, a, ha, e⟩ := ZFSet.mem_prod.mp hq
        e ▸ ZFSet.pair_mem_prod.mpr ⟨hi, hdSub ha⟩, hiso.2.1.2⟩
    have hvalIn : val ∈ M.funcSpaceIn (n : Ordinal.{u}).toZFSet κ.toZFSet :=
      mem_funcSpaceIn_iff.mpr ⟨hvalM, hvalFunc⟩
    obtain ⟨c₁, hc₁, hc₁U⟩ := hhInj.1.2 iso hisoIn
    obtain ⟨c₂, hc₂, hc₂U⟩ := hhInj.1.2 val hvalIn
    have hc₁κ := (ZFSet.pair_mem_prod.mp (hhInj.1.1 hc₁)).2
    have hc₂κ := (ZFSet.pair_mem_prod.mp (hhInj.1.1 hc₂)).2
    obtain ⟨c₁₂, hc₁₂, hc₁₂U⟩ := hπ.1.2 (ZFSet.pair c₁ c₂) (ZFSet.pair_mem_prod.mpr ⟨hc₁κ, hc₂κ⟩)
    have hc₁₂κ := (ZFSet.pair_mem_prod.mp (hπ.1.1 hc₁₂)).2
    obtain ⟨w, hw, hwU⟩ := hπ.1.2 (ZFSet.pair (n : Ordinal.{u}).toZFSet c₁₂)
      (ZFSet.pair_mem_prod.mpr ⟨hnκ, hc₁₂κ⟩)
    have hwκ := (ZFSet.pair_mem_prod.mp (hπ.1.1 hw)).2
    have hcompRel : ∀ i a b : M, ZFSet.pair i.val a.val ∈ iso → ZFSet.pair a.val b.val ∈ p →
        ZFSet.pair i.val b.val ∈ val := fun i a b hia hab ↦
      ZFSet.pair_mem_funcComp_iff.mpr
        ⟨(ZFSet.pair_mem_prod.mp (hiso.2.1.1 hia)).1,
          (ZFSet.pair_mem_prod.mp (hpSub hab)).2, a.val, hia, hab⟩
    refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hp, hwκ⟩,
        ⟨p, hpM⟩, ⟨_, hrud.natCast_toZFSet_mem n⟩, ⟨_, hdM⟩, ⟨iso, hisoM⟩, ⟨val, hvalM⟩,
        ⟨h, hhM⟩, ⟨c₁, htr.mem_of_mem hκM hc₁κ⟩, ⟨c₂, htr.mem_of_mem hκM hc₂κ⟩,
        ⟨c₁₂, htr.mem_of_mem hκM hc₁₂κ⟩, ⟨w, htr.mem_of_mem hκM hwκ⟩,
        hp, hnω, rfl, hisoEpsK, hvalFunc, hcompRel, hnh, hc₁, hc₂, hc₁₂, hw, rfl⟩,
      fun w' hw' ↦ ?_⟩
    obtain ⟨_, p', n', d', iso', val', h', c₁', c₂', c₁₂', w'', _, _, hd', hiso', hval', hcomp',
      hnh', hc₁', hc₂', hc₁₂', hw'', hpEq⟩ := ZFSet.mem_sep.mp hw'
    obtain ⟨ep, ew⟩ := ZFSet.pair_injective hpEq
    have hdEq : d'.val = p.dom := hd'.trans (by rw [← ep])
    have hIsoEq := hiso'.unique (hdEq.symm ▸ hisoEpsK)
    have hhEq : h'.val = h := hHrec.2.1.2 _ h'.val h (hIsoEq.1 ▸ hnh') hnh
    have hvalEq : val'.val = val := ZFSet.ext fun q ↦ by
      refine ⟨fun hq ↦ ?_, fun hq ↦ ?_⟩
      · obtain ⟨i, hi, b, _, rfl⟩ := ZFSet.mem_prod.mp (hval'.1 hq)
        obtain ⟨a, hia, _⟩ := hiso'.2.1.2 i hi
        have haD : a ∈ p.dom := hdEq ▸ (ZFSet.pair_mem_prod.mp (hiso'.2.1.1 hia)).2
        obtain ⟨b₀, hab₀⟩ := ZFSet.mem_dom_iff.mp haD
        have hbEq : b = b₀ := (hval'.2 i hi).unique hq
          (hcomp' ⟨i, htr.mem_of_mem n'.property hi⟩ ⟨a, htr.mem_of_mem hdM haD⟩
            ⟨b₀, pair_right_mem htr (htr.mem_of_mem hpM hab₀)⟩ hia (ep ▸ hab₀))
        exact hbEq ▸ hcompRel ⟨i, htr.mem_of_mem n'.property hi⟩ ⟨a, htr.mem_of_mem hdM haD⟩
          ⟨b₀, pair_right_mem htr (htr.mem_of_mem hpM hab₀)⟩ (hIsoEq.2 ▸ hia) hab₀
      · obtain ⟨i, hi, b, _, rfl⟩ := ZFSet.mem_prod.mp (hvalFunc.1 hq)
        obtain ⟨_, _, a, hia, hab⟩ := ZFSet.pair_mem_funcComp_iff.mp hq
        exact hcomp' ⟨i, htr.mem_of_mem (hrud.natCast_toZFSet_mem n) hi⟩
          ⟨a, pair_left_mem htr (htr.mem_of_mem hpM hab)⟩
          ⟨b, pair_right_mem htr (htr.mem_of_mem hpM hab)⟩ (hIsoEq.2.symm ▸ hia) (ep ▸ hab)
    have ec₁ : c₁'.val = c₁ := hc₁U c₁'.val (hhEq ▸ hIsoEq.2 ▸ hc₁')
    have ec₂ : c₂'.val = c₂ := hc₂U c₂'.val (hhEq ▸ hvalEq ▸ hc₂')
    have ec₁₂ : c₁₂'.val = c₁₂ := hc₁₂U c₁₂'.val (ec₁ ▸ ec₂ ▸ hc₁₂')
    exact ew.trans (hwU w''.val (hIsoEq.1 ▸ ec₁₂ ▸ hw''))
  · obtain ⟨_, p₁', n₁, d₁, iso₁, val₁, h₁, c₁a, c₂a, c₁₂a, w₁, hp₁U, hn₁ω, hd₁, hiso₁, hval₁,
      hcomp₁, hnh₁, hc₁a, hc₂a, hc₁₂a, hw₁, hp1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, p₂', n₂, d₂, iso₂, val₂, h₂, c₁b, c₂b, c₁₂b, w₂, hp₂U, _, hd₂, hiso₂, hval₂,
      hcomp₂, hnh₂, hc₁b, hc₂b, hc₁₂b, hw₂, hp2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨ep1, ew1⟩ := ZFSet.pair_injective hp1
    obtain ⟨ep2, ew2⟩ := ZFSet.pair_injective hp2
    have hnc := hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₁)).1
      _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₂)).1 w₁.val hw₁ (ew1.symm.trans ew2 ▸ hw₂)
    obtain ⟨en, ec₁₂⟩ := ZFSet.pair_injective hnc
    have hc12 := hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hc₁₂a)).1
      _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hc₁₂b)).1 c₁₂a.val hc₁₂a (ec₁₂ ▸ hc₁₂b)
    obtain ⟨ec₁, ec₂⟩ := ZFSet.pair_injective hc12
    have eh : h₁.val = h₂.val := hHrec.2.1.2 n₁.val h₁.val h₂.val hnh₁ (en ▸ hnh₂)
    obtain ⟨α, hαω, hn₁Eq⟩ := Ordinal.mem_toZFSet_iff.mp hn₁ω
    obtain ⟨k, rfl⟩ := Ordinal.lt_omega0.mp hαω
    obtain ⟨hk, _, hkh, hkInj⟩ := hHinj k
    have ehk : h₁.val = hk := hHrec.2.1.2 _ h₁.val hk (hn₁Eq ▸ hnh₁) hkh
    have eiso : iso₁.val = iso₂.val := hkInj.2
      iso₁.val (ZFSet.pair_mem_prod.mp (hkInj.1.1 (ehk ▸ hc₁a))).1
      iso₂.val (ZFSet.pair_mem_prod.mp (hkInj.1.1 (ehk ▸ eh ▸ hc₁b))).1
      c₁a.val (ehk ▸ hc₁a) (ec₁ ▸ ehk ▸ eh ▸ hc₁b)
    have eval : val₁.val = val₂.val := hkInj.2
      val₁.val (ZFSet.pair_mem_prod.mp (hkInj.1.1 (ehk ▸ hc₂a))).1
      val₂.val (ZFSet.pair_mem_prod.mp (hkInj.1.1 (ehk ▸ eh ▸ hc₂b))).1
      c₂a.val (ehk ▸ hc₂a) (ec₂ ▸ ehk ▸ eh ▸ hc₂b)
    have hp₁PF := (mem_finPartialFuncsIn_iff.mp hp₁U).2.2.1
    have hp₂PF := (mem_finPartialFuncsIn_iff.mp hp₂U).2.2.1
    rw [ep1, ep2]
    apply ZFSet.ext; intro q
    have hmemP : ∀ (p' d' iso' val' n' : M), ZFSet.IsPartialFunc p'.val → d'.val = p'.val.dom →
        ZFSet.IsZFOrdRelIso iso'.val n'.val d'.val epsK → ZFSet.IsFunc n'.val κ.toZFSet val'.val →
        (∀ i a b : M, ZFSet.pair i.val a.val ∈ iso'.val → ZFSet.pair a.val b.val ∈ p'.val →
          ZFSet.pair i.val b.val ∈ val'.val) →
        (q ∈ p'.val ↔ ∃ i a b, ZFSet.pair i a ∈ iso'.val ∧ ZFSet.pair i b ∈ val'.val ∧
          q = ZFSet.pair a b) := fun p' d' iso' val' n' hPF hd hiso hval hcomp ↦ by
      refine ⟨fun hq ↦ ?_, fun ⟨i, a, b, hia, hib, hEq⟩ ↦ ?_⟩
      · obtain ⟨a, b, rfl⟩ := hPF.1 q hq
        have haD : a ∈ d'.val := hd ▸ ZFSet.mem_dom_iff.mpr ⟨b, hq⟩
        obtain ⟨i, hi, hia⟩ := hiso.2.2.1 a haD
        exact ⟨i, a, b, hia, hcomp ⟨i, htr.mem_of_mem n'.property hi⟩ ⟨a, htr.mem_of_mem
            d'.property haD⟩
          ⟨b, pair_right_mem htr (htr.mem_of_mem p'.property hq)⟩ hia hq, rfl⟩
      · have hi := (ZFSet.pair_mem_prod.mp (hiso.2.1.1 hia)).1
        have haD : a ∈ p'.val.dom := hd ▸ (ZFSet.pair_mem_prod.mp (hiso.2.1.1 hia)).2
        obtain ⟨b₀, hab₀⟩ := ZFSet.mem_dom_iff.mp haD
        have hb₀ : ZFSet.pair i b₀ ∈ val'.val := hcomp ⟨i, htr.mem_of_mem n'.property hi⟩
          ⟨a, pair_left_mem htr (htr.mem_of_mem p'.property hab₀)⟩
          ⟨b₀, pair_right_mem htr (htr.mem_of_mem p'.property hab₀)⟩ hia hab₀
        have hbEq : b = b₀ := (hval.2 i hi).unique hib hb₀
        exact hEq ▸ hbEq ▸ hab₀
    rw [hmemP p₁' d₁ iso₁ val₁ n₁ hp₁PF hd₁ hiso₁ hval₁ hcomp₁,
      hmemP p₂' d₂ iso₂ val₂ n₂ hp₂PF hd₂ hiso₂ hval₂ hcomp₂, eiso, eval]

/-- Under `M.IsInnerModelRegularCardinal κ`, `ω < κ`, and `M.HasModelWeakPowerEq κ`, the internal
function space `(κ^μ)^M` injects inside `M` into `κ.toZFSet` for every ordinal `μ < κ`. -/
theorem IsZFCModel.funcSpaceIn_inj_of_hasModelWeakPowerEq (hM : M.IsZFCModel) {κ μ : Ordinal.{u}}
    (hω : Ordinal.omega0 < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) (hμκ : μ < κ) :
    ∃ g ∈ M, ZFSet.IsZFInjection (M.funcSpaceIn μ.toZFSet κ.toZFSet) κ.toZFSet g := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hκC : M.IsInnerModelCardinal κ := hreg.2.1
  have hκM : κ.toZFSet ∈ M := hκC.1
  have hμM : μ.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hμκ.le hκM
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hω.le hκC
  let U := M.funcSpaceIn μ.toZFSet κ.toZFSet
  have hUM : U ∈ M := hZF.funcSpaceIn_mem hμM hκM
  let B := M.powersetIn (U.prod κ.toZFSet)
  have hBM : B ∈ M := hZF.powersetIn_mem (hrud.prod_mem hUM hκM)
  -- Relation choosing an injection `e_γ : (γ^μ)^M ↪ κ` for each `γ < κ`.
  let R := (κ.toZFSet.prod B).sep fun q ↦ ∃ γ e : M,
    γ.val ∈ κ.toZFSet ∧ e.val ∈ B ∧ q = ZFSet.pair γ.val e.val ∧
    ∃ F : M, (∀ f : M, f.val ∈ F.val ↔ ZFSet.IsFunc μ.toZFSet γ.val f.val) ∧
      ZFSet.IsZFInjection F.val κ.toZFSet e.val
  have hRM : R ∈ M := by
    have hdefF : M.StDef 2 (fun xs ↦ ∀ f : M, f.val ∈ (xs 1).val ↔
        ZFSet.IsFunc μ.toZFSet (xs 0).val f.val) :=
      StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.all ((StDef.of_mem 0 2).iff
        (((isDef_isFunc htr).fix ⟨_, hμM⟩).relabel ![1, 0]))
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hκM⟩).and <|
        (StDef.of_mem_const 0 ⟨B, hBM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        StDef.ex ((hdefF.relabel ![2, 0]).and
          ((((isDef_isInj htr).relabel ![1, 0, 2]).fix ⟨_, hκM⟩).relabel ![0, 1])))).sep_mem
      htr hcomp (hrud.prod_mem hκM hBM)
  have hRtot : ∀ γ ∈ κ.toZFSet, ∃ e ∈ B, ZFSet.pair γ e ∈ R := fun γ hγκ ↦ by
    obtain ⟨γo, hγo, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hγκ
    have hγM : γo.toZFSet ∈ M := htr.mem_of_mem hκM hγκ
    let Fγ := M.funcSpaceIn μ.toZFSet γo.toZFSet
    have hFγM : Fγ ∈ M := hZF.funcSpaceIn_mem hμM hγM
    let lam : Ordinal.{u} := max Ordinal.omega0 (max μ γo)
    have hlamκ : lam < κ := max_lt hω (max_lt hμκ hγo)
    have hlamM : lam.toZFSet ∈ M := hZF.stToZFSet_mm_ofle hlamκ.le hκM
    obtain ⟨θ, hθle, hθC, bijθ, hbijθM, hbijθ⟩ := hZF.exists_isInnerModelCardinal_bij_ord hlamM
    have hθκ : θ < κ := hθle.trans_lt hlamκ
    have hωθ : Ordinal.omega0 ≤ θ := by
      by_contra hlt
      have hfin : θ.card < ℵ₀ := by
        obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (lt_of_not_ge hlt)
        rw [Ordinal.card_nat]; exact Cardinal.natCast_lt_aleph0
      have hc := ZFSet.card_eq_of_isZFBijection hbijθ
      rw [Ordinal.card_toZFSet, Ordinal.card_toZFSet] at hc
      exact (not_le_of_gt hfin) (hc ▸ Ordinal.card_omega0 ▸ Ordinal.card_le_card (le_max_left _ _))
    obtain ⟨πθ, hπθM, hπθ⟩ := hZF.stExst_isZFInjection_prod_self hωθ hθC
    let bijθInv := ZFSet.funcInv lam.toZFSet θ.toZFSet bijθ
    have hbijθInvM : bijθInv ∈ M := hZF.funcInv_mem hθC.1 hlamM hbijθM
    have hbijθInv : ZFSet.IsZFBijection lam.toZFSet θ.toZFSet bijθInv :=
      ZFSet.isZFBijection_funcInv hbijθ
    let iμ : ZFSet.{u} := ZFSet.funcRestrict bijθInv μ.toZFSet
    let iγ : ZFSet.{u} := ZFSet.funcRestrict bijθInv γo.toZFSet
    have hμlam : μ.toZFSet ⊆ lam.toZFSet := fun u hu ↦
      let ⟨α, hα, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
      e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (hα.trans_le ((le_max_left μ γo).trans (le_max_right _ _)))
    have hγlam : γo.toZFSet ⊆ lam.toZFSet := fun u hu ↦
      let ⟨α, hα, e⟩ := Ordinal.mem_toZFSet_iff.mp hu
      e ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr
        (hα.trans_le ((le_max_right μ γo).trans (le_max_right _ _)))
    have hiμM : iμ ∈ M := hZF.funcRestrict_mem hbijθInvM hμM
    have hiγM : iγ ∈ M := hZF.funcRestrict_mem hbijθInvM hγM
    have hiμInj : ZFSet.IsZFInjection μ.toZFSet θ.toZFSet iμ :=
      hbijθInv.isZFInjection.restrict hμlam
    have hiγInj : ZFSet.IsZFInjection γo.toZFSet θ.toZFSet iγ :=
      hbijθInv.isZFInjection.restrict hγlam
    -- Inject `μ × γo ↪ θ × θ ↪ θ`.
    let prodInj := ((μ.toZFSet.prod γo.toZFSet).prod (θ.toZFSet.prod θ.toZFSet)).sep fun q ↦
      ∃ a b u v : M, ZFSet.pair a.val u.val ∈ iμ ∧ ZFSet.pair b.val v.val ∈ iγ ∧
        q = ZFSet.pair (ZFSet.pair a.val b.val) (ZFSet.pair u.val v.val)
    have hprodInjM : prodInj ∈ M := by
      have hp4 : M.StDef 5 (fun xs ↦ (xs 4).val = ZFSet.pair (ZFSet.pair (xs 0).val (xs 1).val)
          (ZFSet.pair (xs 2).val (xs 3).val)) :=
        StDef.congr (fun xs ↦ by
          simp only [Function.comp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
            Matrix.cons_val]
          exact ⟨fun e ↦ ⟨⟨_, hrud.pair_mem (xs 0).property (xs 1).property⟩,
            ⟨_, hrud.pair_mem (xs 2).property (xs 3).property⟩, rfl, rfl, e⟩,
            fun ⟨_, _, e1, e2, e⟩ ↦ e1 ▸ e2 ▸ e⟩) <|
        StDef.ex (StDef.ex (((isDef_isPair htr).relabel ![2, 3, 1]).and <|
          ((isDef_isPair htr).relabel ![4, 5, 0]).and ((isDef_isPair htr).relabel ![1, 0, 6])))
      exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
          (stDef_pairMem_const htr ⟨iμ, hiμM⟩ 3 1).and <|
          (stDef_pairMem_const htr ⟨iγ, hiγM⟩ 2 0).and <|
          (hp4.relabel ![3, 2, 1, 0, 4]))))).sep_mem htr hcomp
        (hrud.prod_mem (hrud.prod_mem hμM hγM) (hrud.prod_mem hθC.1 hθC.1))
    have hprodInj : ZFSet.IsZFInjection (μ.toZFSet.prod γo.toZFSet)
        (θ.toZFSet.prod θ.toZFSet) prodInj := by
      refine ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun p hp ↦ ?_⟩,
        fun p₁ _ p₂ _ r h1 h2 ↦ ?_⟩
      · obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hp
        obtain ⟨u, hau, huU⟩ := hiμInj.1.2 a ha
        obtain ⟨v, hbv, hvU⟩ := hiγInj.1.2 b hb
        have huθ := (ZFSet.pair_mem_prod.mp (hiμInj.1.1 hau)).2
        have hvθ := (ZFSet.pair_mem_prod.mp (hiγInj.1.1 hbv)).2
        refine ⟨ZFSet.pair u v, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
            ⟨hp, ZFSet.pair_mem_prod.mpr ⟨huθ, hvθ⟩⟩,
            ⟨a, htr.mem_of_mem hμM ha⟩, ⟨b, htr.mem_of_mem hγM hb⟩,
            ⟨u, htr.mem_of_mem hθC.1 huθ⟩, ⟨v, htr.mem_of_mem hθC.1 hvθ⟩, hau, hbv, rfl⟩,
          fun r hr ↦ ?_⟩
        obtain ⟨_, a', b', u', v', hau', hbv', hpEq⟩ := ZFSet.mem_sep.mp hr
        obtain ⟨ep, er⟩ := ZFSet.pair_injective hpEq
        obtain ⟨ea, eb⟩ := ZFSet.pair_injective ep
        rw [er, huU u'.val (ea ▸ hau'), hvU v'.val (eb ▸ hbv')]
      · obtain ⟨_, a₁, b₁, u₁, v₁, hau₁, hbv₁, hp1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, a₂, b₂, u₂, v₂, hau₂, hbv₂, hp2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨ep1, er1⟩ := ZFSet.pair_injective hp1
        obtain ⟨ep2, er2⟩ := ZFSet.pair_injective hp2
        obtain ⟨eu, ev⟩ := ZFSet.pair_injective (er1.symm.trans er2)
        have ea := hiμInj.2 a₁.val (ZFSet.pair_mem_prod.mp (hiμInj.1.1 hau₁)).1
          a₂.val (ZFSet.pair_mem_prod.mp (hiμInj.1.1 hau₂)).1 u₁.val hau₁ (eu ▸ hau₂)
        have eb := hiγInj.2 b₁.val (ZFSet.pair_mem_prod.mp (hiγInj.1.1 hbv₁)).1
          b₂.val (ZFSet.pair_mem_prod.mp (hiγInj.1.1 hbv₂)).1 v₁.val hbv₁ (ev ▸ hbv₂)
        rw [ep1, ep2, ea, eb]
    let j := ZFSet.funcComp (μ.toZFSet.prod γo.toZFSet) θ.toZFSet prodInj πθ
    have hjM : j ∈ M := hZF.funcComp_mem (hrud.prod_mem hμM hγM) (hrud.prod_mem hθC.1 hθC.1)
      hθC.1 hprodInjM hπθM hprodInj.1.1
    have hjInj : ZFSet.IsZFInjection (μ.toZFSet.prod γo.toZFSet) θ.toZFSet j :=
      ZFSet.isZFInjection_funcComp hprodInj hπθ
    obtain ⟨Pθ, hPθM, hPθIff, eθ, heθM, heθInj⟩ := hwp.2 θ hθκ hθC
    -- Map `f ∈ Fγ` to its image `j '' f ∈ Pθ`.
    let imgMap := (Fγ.prod Pθ).sep fun q ↦ ∃ f s : M,
      f.val ∈ Fγ ∧ s.val ∈ Pθ ∧ q = ZFSet.pair f.val s.val ∧
      ∀ y : M, y.val ∈ s.val ↔ ∃ x : M, x.val ∈ f.val ∧ ZFSet.pair x.val y.val ∈ j
    have himgMapM : imgMap ∈ M :=
      (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
          Matrix.cons_val_one, Matrix.cons_val]) <|
        StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨Fγ, hFγM⟩).and <|
          (StDef.of_mem_const 0 ⟨Pθ, hPθM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
          StDef.all ((StDef.of_mem 0 1).iff (StDef.ex ((StDef.of_mem 0 3).and
            (stDef_pairMem_const htr ⟨j, hjM⟩ 0 1)))))).sep_mem htr hcomp
        (hrud.prod_mem hFγM hPθM)
    have himgMapInj : ZFSet.IsZFInjection Fγ Pθ imgMap := by
      refine ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun f hf ↦ ?_⟩,
        fun f₁ _ f₂ _ s h1 h2 ↦ ?_⟩
      · have hfM := htr.mem_of_mem hFγM hf
        let s := θ.toZFSet.sep fun y ↦ ∃ x : M, x.val ∈ f ∧ ZFSet.pair x.val y ∈ j
        have hsM : s ∈ M := (StDef.ex ((StDef.of_mem_const 0 ⟨f, hfM⟩).and
          (stDef_pairMem_const htr ⟨j, hjM⟩ 0 1))).sep_mem htr hcomp hθC.1
        have hsPθ : s ∈ Pθ := (hPθIff s).mpr ⟨hsM, ZFSet.sep_subset⟩
        have hsChar : ∀ y : M, y.val ∈ s ↔ ∃ x : M, x.val ∈ f ∧ ZFSet.pair x.val y ∈ j := fun y ↦ by
          simp only [s, ZFSet.mem_sep]
          exact ⟨And.right, fun ⟨x, hxf, hxy⟩ ↦
            ⟨(ZFSet.pair_mem_prod.mp (hjInj.1.1 hxy)).2, x, hxf, hxy⟩⟩
        refine ⟨s, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hf, hsPθ⟩,
            ⟨f, hfM⟩, ⟨s, hsM⟩, hf, hsPθ, rfl, hsChar⟩, fun s' hs' ↦ ?_⟩
        obtain ⟨_, f', s'', _, _, hpEq, hch⟩ := ZFSet.mem_sep.mp hs'
        obtain ⟨ef, es⟩ := ZFSet.pair_injective hpEq
        rw [es]
        apply ZFSet.ext; intro y
        refine ⟨fun hy ↦ (hsChar ⟨y, htr.mem_of_mem s''.property hy⟩).mpr
            (ef ▸ (hch ⟨y, htr.mem_of_mem s''.property hy⟩).mp hy),
          fun hy ↦ (hch ⟨y, htr.mem_of_mem hsM hy⟩).mpr
            (ef.symm ▸ (hsChar ⟨y, htr.mem_of_mem hsM hy⟩).mp hy)⟩
      · obtain ⟨_, f₁', s₁, hf₁, _, hp1, hch1⟩ := ZFSet.mem_sep.mp h1
        obtain ⟨_, f₂', s₂, hf₂, _, hp2, hch2⟩ := ZFSet.mem_sep.mp h2
        obtain ⟨ef1, es1⟩ := ZFSet.pair_injective hp1
        obtain ⟨ef2, es2⟩ := ZFSet.pair_injective hp2
        have hf₁Sub := (mem_funcSpaceIn_iff.mp hf₁).2.1
        have hf₂Sub := (mem_funcSpaceIn_iff.mp hf₂).2.1
        rw [ef1, ef2]
        apply ZFSet.ext; intro x
        refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
        · obtain ⟨y, hxy, _⟩ := hjInj.1.2 x (hf₁Sub hx)
          have hyM := pair_right_mem htr (htr.mem_of_mem hjM hxy)
          have hys1 : y ∈ s₁.val :=
              (hch1 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem f₁'.property hx⟩, hx, hxy⟩
          obtain ⟨x₂, hx₂, hx₂y⟩ := (hch2 ⟨y, hyM⟩).mp (es1.symm.trans es2 ▸ hys1)
          have hxEq := hjInj.2 x (hf₁Sub hx) x₂.val (hf₂Sub hx₂) y hxy hx₂y
          exact hxEq ▸ hx₂
        · obtain ⟨y, hxy, _⟩ := hjInj.1.2 x (hf₂Sub hx)
          have hyM := pair_right_mem htr (htr.mem_of_mem hjM hxy)
          have hys2 : y ∈ s₂.val :=
              (hch2 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem f₂'.property hx⟩, hx, hxy⟩
          obtain ⟨x₁, hx₁, hx₁y⟩ := (hch1 ⟨y, hyM⟩).mp (es2.symm.trans es1 ▸ hys2)
          have hxEq := hjInj.2 x (hf₂Sub hx) x₁.val (hf₁Sub hx₁) y hxy hx₁y
          exact hxEq ▸ hx₁
    let e := ZFSet.funcComp Fγ κ.toZFSet imgMap eθ
    have heM : e ∈ M := hZF.funcComp_mem hFγM hPθM hκM himgMapM heθM himgMapInj.1.1
    have heInj : ZFSet.IsZFInjection Fγ κ.toZFSet e :=
      ZFSet.isZFInjection_funcComp himgMapInj heθInj
    have hFγSubU : Fγ ⊆ U := fun f hf ↦ by
      obtain ⟨hfM, hfFunc⟩ := mem_funcSpaceIn_iff.mp hf
      refine mem_funcSpaceIn_iff.mpr ⟨hfM, hfFunc.1.trans fun q hq ↦ ?_, hfFunc.2⟩
      obtain ⟨a, ha, b, hb, rfl⟩ := ZFSet.mem_prod.mp hq
      exact ZFSet.pair_mem_prod.mpr ⟨ha, (ZFSet.isOrdinal_toZFSet κ).isTransitive.mem_trans hb hγκ⟩
    have heB : e ∈ B := mem_powersetIn_iff.mpr ⟨heInj.1.1.trans fun q hq ↦
      let ⟨f, hf, v, hv, hEq⟩ := ZFSet.mem_prod.mp hq
      hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hFγSubU hf, hv⟩, heM⟩
    exact ⟨e, heB, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hγκ, heB⟩,
      ⟨γo.toZFSet, hγM⟩, ⟨e, heM⟩, hγκ, heB, rfl, ⟨Fγ, hFγM⟩,
      fun f ↦ by simp [Fγ, mem_funcSpaceIn_iff, f.property], heInj⟩⟩
  obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hκM hBM hRM hRtot
  -- Map each `f ∈ U` to `π(γ_f, (sel γ_f)(f))` where `γ_f < κ` is least with `f.ran ⊆ γ_f`.
  let Phi := (U.prod κ.toZFSet).sep fun q ↦ ∃ f γ e c w : M,
    f.val ∈ U ∧ γ.val ∈ κ.toZFSet ∧ ZFSet.IsFunc μ.toZFSet γ.val f.val ∧
    (∀ γ' : M, γ'.val ∈ γ.val → ¬ ZFSet.IsFunc μ.toZFSet γ'.val f.val) ∧
    ZFSet.pair γ.val e.val ∈ sel ∧ ZFSet.pair f.val c.val ∈ e.val ∧
    ZFSet.pair (ZFSet.pair γ.val c.val) w.val ∈ π ∧ q = ZFSet.pair f.val w.val
  have hPhiM : Phi ∈ M := by
    have hPair3 := isDef_pairPairMem_const hZF ⟨π, hπM⟩
    have hIsFμ : M.StDef 2 (fun xs ↦ ZFSet.IsFunc μ.toZFSet (xs 0).val (xs 1).val) :=
      StDef.congr (fun xs ↦ by simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val]) ((isDef_isFunc htr).fix ⟨_, hμM⟩)
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 4 ⟨U, hUM⟩).and <|
        (StDef.of_mem_const 3 ⟨_, hκM⟩).and <|
        (hIsFμ.relabel ![3, 4]).and <|
        (StDef.all ((StDef.of_mem 0 4).imp (hIsFμ.relabel ![0, 5]).not)).and <|
        (stDef_pairMem_const htr ⟨sel, hselM⟩ 3 2).and <|
        ((isDef_pairMem htr).relabel ![4, 1, 2]).and <|
        (hPair3.relabel ![3, 1, 0]).and <|
        ((isDef_isPair htr).relabel ![4, 0, 5])))))).sep_mem htr hcomp (hrud.prod_mem hUM hκM)
  refine ⟨Phi, hPhiM, ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun f hf ↦ ?_⟩,
    fun f₁ _ f₂ _ w h1 h2 ↦ ?_⟩⟩
  · obtain ⟨hfM, hfFunc⟩ := mem_funcSpaceIn_iff.mp hf
    obtain ⟨δ₀, hδ₀κ, hδ₀Bnd⟩ :=
      hZF.bdd_of_isInnerModelRegularCardinal hreg hμκ hfM hfFunc
    let S : Set Ordinal.{u} := {γ : Ordinal.{u} | γ < κ ∧ ZFSet.IsFunc μ.toZFSet γ.toZFSet f}
    have hSne : S.Nonempty := ⟨δ₀, hδ₀κ, fun q hq ↦
      let ⟨a, ha, b, _, hEq⟩ := ZFSet.mem_prod.mp (hfFunc.1 hq)
      hEq ▸ ZFSet.pair_mem_prod.mpr ⟨ha, hδ₀Bnd a ha b (hEq ▸ hq)⟩, hfFunc.2⟩
    let γ := WellFounded.min (wellFounded_lt (α := Ordinal.{u})) S hSne
    obtain ⟨hγκ, hfγ⟩ := WellFounded.min_mem (wellFounded_lt (α := Ordinal.{u})) S hSne
    have hγMem := Ordinal.toZFSet_mem_toZFSet_iff.mpr hγκ
    have hmin : ∀ γ' : M, γ'.val ∈ γ.toZFSet → ¬ ZFSet.IsFunc μ.toZFSet γ'.val f :=
        fun γ' hlt hf' ↦ by
      obtain ⟨ζ, hζγ, hEq⟩ := Ordinal.mem_toZFSet_iff.mp hlt
      exact WellFounded.not_lt_min (wellFounded_lt (α := Ordinal.{u})) S
        ⟨hζγ.trans hγκ, hEq ▸ hf'⟩ hζγ
    obtain ⟨e, hγe, hγeU⟩ := hselF.2 γ.toZFSet hγMem
    obtain ⟨_, γ₀, e₀, _, _, hpEq, F, hFiff, heInj⟩ := ZFSet.mem_sep.mp (hselR _ _ hγe)
    obtain ⟨eγ0, ee0⟩ := ZFSet.pair_injective hpEq
    have hfF : f ∈ F.val := (hFiff ⟨f, hfM⟩).mpr (eγ0 ▸ hfγ)
    obtain ⟨c, hfc, hfcU⟩ := heInj.1.2 f hfF
    have hfc' : ZFSet.pair f c ∈ e := ee0 ▸ hfc
    have hcκ := (ZFSet.pair_mem_prod.mp (heInj.1.1 hfc)).2
    obtain ⟨w, hw, hwU⟩ := hπ.1.2 (ZFSet.pair γ.toZFSet c) (ZFSet.pair_mem_prod.mpr ⟨hγMem, hcκ⟩)
    have hwκ := (ZFSet.pair_mem_prod.mp (hπ.1.1 hw)).2
    refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hf, hwκ⟩,
        ⟨f, hfM⟩, ⟨_, htr.mem_of_mem hκM hγMem⟩, ⟨e, pair_right_mem htr (htr.mem_of_mem hselM hγe)⟩,
        ⟨c, htr.mem_of_mem hκM hcκ⟩, ⟨w, htr.mem_of_mem hκM hwκ⟩,
        hf, hγMem, hfγ, hmin, hγe, hfc', hw, rfl⟩, fun w' hw' ↦ ?_⟩
    obtain ⟨_, f', γ', e', c', w'', _, hγ'κ, hf'γ', hmin', hγ'e', hf'c', hw'', hpEq'⟩ :=
      ZFSet.mem_sep.mp hw'
    obtain ⟨ef, ew⟩ := ZFSet.pair_injective hpEq'
    obtain ⟨ζ, _, hγ'Eq⟩ := Ordinal.mem_toZFSet_iff.mp hγ'κ
    have hζγ : ζ = γ := by
      rcases lt_trichotomy ζ γ with hlt | rfl | hgt
      · exact (hmin γ' (hγ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hlt) (ef ▸ hf'γ')).elim
      · rfl
      · exact (hmin' ⟨_, htr.mem_of_mem hκM hγMem⟩
          (hγ'Eq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr hgt) (ef.symm ▸ hfγ)).elim
    have eγ : γ'.val = γ.toZFSet := hγ'Eq.symm.trans (by rw [hζγ])
    have ee : e'.val = e := hγeU e'.val (eγ ▸ hγ'e')
    have hf'c'' : ZFSet.pair f c'.val ∈ e₀.val := by rw [← ee0, ← ee, ef]; exact hf'c'
    have ec : c'.val = c := hfcU c'.val hf'c''
    exact ew.trans (hwU w''.val (eγ ▸ ec ▸ hw''))
  · obtain ⟨_, f₁', γ₁, e₁, c₁, w₁, _, _, hf₁γ, _, hγ₁e₁, hf₁c₁, hw₁, hp1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, f₂', γ₂, e₂, c₂, w₂, _, _, hf₂γ, _, hγ₂e₂, hf₂c₂, hw₂, hp2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨ef1, ew1⟩ := ZFSet.pair_injective hp1
    obtain ⟨ef2, ew2⟩ := ZFSet.pair_injective hp2
    have hγc := hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₁)).1
      _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₂)).1 w₁.val hw₁ (ew1.symm.trans ew2 ▸ hw₂)
    obtain ⟨eγ, ec⟩ := ZFSet.pair_injective hγc
    have ee : e₁.val = e₂.val := (hselF.2 γ₁.val (ZFSet.pair_mem_prod.mp (hselF.1 hγ₁e₁)).1).unique
      hγ₁e₁ (eγ ▸ hγ₂e₂)
    obtain ⟨_, γ₀, e₀, _, _, hpEq, F, hFiff, heInj⟩ := ZFSet.mem_sep.mp (hselR _ _ hγ₁e₁)
    obtain ⟨eγ0, ee0⟩ := ZFSet.pair_injective hpEq
    have hf₁F : f₁'.val ∈ F.val := (hFiff f₁').mpr (eγ0 ▸ hf₁γ)
    have hf₂F : f₂'.val ∈ F.val := (hFiff f₂').mpr (eγ0 ▸ eγ ▸ hf₂γ)
    rw [ef1, ef2]
    exact heInj.2 f₁'.val hf₁F f₂'.val hf₂F c₁.val (ee0 ▸ hf₁c₁) (ec ▸ ee0 ▸ ee ▸ hf₂c₂)

/-- Under `M.IsInnerModelRegularCardinal κ`, `ω < κ`, and `M.HasModelWeakPowerEq κ`, if `X ∈ M`
injects into `κ.toZFSet` in `M`, then the family of `M`-countable subsets of `X` injects inside `M`
into `κ.toZFSet`. -/
theorem IsZFCModel.countableSubsets_inj_of_hasModelWeakPowerEq (hM : M.IsZFCModel)
    {κ : Ordinal.{u}} (hω : Ordinal.omega0 < κ) (hreg : M.IsInnerModelRegularCardinal κ)
    (hwp : M.HasModelWeakPowerEq κ) {X ι : ZFSet.{u}} (hXM : X ∈ M) (hιM : ι ∈ M)
    (hι : ZFSet.IsZFInjection X κ.toZFSet ι) :
    let C := (M.powersetIn X).sep M.IsModelCountable
    C ∈ M ∧ ∃ g ∈ M, ZFSet.IsZFInjection C κ.toZFSet g := by
  let hZF := hM.isZFModel; let htr := hZF.isTransitiveClass
  let hrud := hZF.isRudimentaryClosed; let hcomp := hZF.satisfiesComprehension
  have hκM : κ.toZFSet ∈ M := hreg.2.1.1
  have hωM : Ordinal.omega0.toZFSet ∈ M := hZF.stOmg0_toZFSet_mem
  have hPX : M.powersetIn X ∈ M := hZF.powersetIn_mem hXM
  let C := (M.powersetIn X).sep M.IsModelCountable
  have hCM : C ∈ M := (isDef_isModelCountable htr hωM).sep_mem htr hcomp hPX
  refine ⟨hCM, ?_⟩
  obtain ⟨encF, hencFM, hencF⟩ := hM.funcSpaceIn_inj_of_hasModelWeakPowerEq hω hreg hwp hω
  obtain ⟨π, hπM, hπ⟩ := hZF.stExst_isZFInjection_prod_self hω.le hreg.2.1
  let Fω := M.funcSpaceIn Ordinal.omega0.toZFSet κ.toZFSet
  have hFωM : Fω ∈ M := hZF.funcSpaceIn_mem hωM hκM
  -- Pair each nonempty `A ∈ C` with a surjection `f : ω → ι''A`, and `∅` with `0`-const.
  let R := (C.prod Fω).sep fun q ↦ ∃ A f : M,
    A.val ∈ C ∧ f.val ∈ Fω ∧ q = ZFSet.pair A.val f.val ∧
    ((A.val = ∅ ∧ ∀ n : M, n.val ∈ Ordinal.omega0.toZFSet → ZFSet.pair n.val ∅ ∈ f.val) ∨
      (A.val ≠ ∅ ∧ ∀ y : M, (∃ n : M, ZFSet.pair n.val y.val ∈ f.val) ↔
        ∃ x : M, x.val ∈ A.val ∧ ZFSet.pair x.val y.val ∈ ι))
  have hRM : R ∈ M :=
    (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨C, hCM⟩).and <|
        (StDef.of_mem_const 0 ⟨Fω, hFωM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
        (((StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).and
            (StDef.all ((StDef.of_mem_const 0 ⟨_, hωM⟩).imp
              (((isDef_pairMem htr).relabel ![1, 0, 2]).fix ⟨∅, hrud.empty_mem⟩
                |>.relabel ![0, 1])))).or
          (((StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩).not).and
            (StDef.all ((StDef.ex ((isDef_pairMem htr).relabel ![0, 1, 2])).iff
              (StDef.ex ((StDef.of_mem 0 3).and
                (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1))))))))).sep_mem
      htr hcomp (hrud.prod_mem hCM hFωM)
  have h0κ : (∅ : ZFSet.{u}) ∈ κ.toZFSet := by
    rw [← Ordinal.toZFSet_zero]
    exact Ordinal.toZFSet_mem_toZFSet_iff.mpr (Ordinal.omega0_pos.trans hω)
  have hRtot : ∀ A ∈ C, ∃ f ∈ Fω, ZFSet.pair A f ∈ R := fun A hAC ↦ by
    obtain ⟨hAP, hAcnt⟩ := ZFSet.mem_sep.mp hAC
    obtain ⟨hAX, hAM⟩ := mem_powersetIn_iff.mp hAP
    by_cases hAE : A = ∅
    · let f0 := Ordinal.omega0.toZFSet.prod {∅}
      have hf0M : f0 ∈ M := hrud.prod_mem hωM (hrud.singleton_mem hrud.empty_mem)
      have hf0 : f0 ∈ Fω := mem_funcSpaceIn_iff.mpr ⟨hf0M,
        fun q hq ↦ let ⟨n, hn, b, hb, hEq⟩ := ZFSet.mem_prod.mp hq
          hEq ▸ ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mp hb ▸ h0κ⟩,
        fun n hn ↦ ⟨∅, ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩,
          fun b hb ↦ ZFSet.mem_singleton.mp (ZFSet.pair_mem_prod.mp hb).2⟩⟩
      exact ⟨f0, hf0, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hAC, hf0⟩,
        ⟨A, hAM⟩, ⟨f0, hf0M⟩, hAC, hf0, rfl, .inl ⟨hAE, fun n hn ↦
          ZFSet.pair_mem_prod.mpr ⟨hn, ZFSet.mem_singleton.mpr rfl⟩⟩⟩⟩
    · have hne : ∃ a₀, a₀ ∈ A := by
        by_contra h; exact hAE (ZFSet.ext fun z ↦
          ⟨fun hz ↦ (h ⟨z, hz⟩).elim, fun hz ↦ (ZFSet.notMem_empty z hz).elim⟩)
      obtain ⟨a₀, ha₀A⟩ := hne
      obtain ⟨_, h, hhM, hh⟩ := hAcnt
      obtain ⟨y₀, ha₀y₀, _⟩ := hι.1.2 a₀ (hAX ha₀A)
      have hy₀κ := (ZFSet.pair_mem_prod.mp (hι.1.1 ha₀y₀)).2
      let f := (Ordinal.omega0.toZFSet.prod κ.toZFSet).sep fun q ↦ ∃ n y : M,
        n.val ∈ Ordinal.omega0.toZFSet ∧ y.val ∈ κ.toZFSet ∧ q = ZFSet.pair n.val y.val ∧
        ((∃ x : M, x.val ∈ A ∧ ZFSet.pair x.val n.val ∈ h ∧ ZFSet.pair x.val y.val ∈ ι) ∨
          ((¬ ∃ x : M, x.val ∈ A ∧ ZFSet.pair x.val n.val ∈ h) ∧ y.val = y₀))
      have hfM : f ∈ M :=
        (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
          StDef.ex (StDef.ex <| (StDef.of_mem_const 1 ⟨_, hωM⟩).and <|
            (StDef.of_mem_const 0 ⟨_, hκM⟩).and <| ((isDef_isPair htr).relabel ![1, 0, 2]).and <|
            ((StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and <|
              (stDef_pairMem_const htr ⟨h, hhM⟩ 0 2).and <|
              (stDef_pairMem_const htr ⟨ι, hιM⟩ 0 1))).or
              (((StDef.ex ((StDef.of_mem_const 0 ⟨A, hAM⟩).and
                (stDef_pairMem_const htr ⟨h, hhM⟩ 0 2))).not).and
                (StDef.of_const_eq 0 ⟨y₀, htr.mem_of_mem hκM hy₀κ⟩))))).sep_mem htr hcomp
          (hrud.prod_mem hωM hκM)
      have hfFunc : ZFSet.IsFunc Ordinal.omega0.toZFSet κ.toZFSet f := by
        refine ⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun n hn ↦ ?_⟩
        by_cases hex : ∃ x ∈ A, ZFSet.pair x n ∈ h
        · obtain ⟨x, hxA, hxn⟩ := hex
          obtain ⟨y, hxy, hxyU⟩ := hι.1.2 x (hAX hxA)
          have hyκ := (ZFSet.pair_mem_prod.mp (hι.1.1 hxy)).2
          refine ⟨y, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hyκ⟩,
              ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y, htr.mem_of_mem hκM hyκ⟩, hn, hyκ, rfl,
              .inl ⟨⟨x, htr.mem_of_mem hAM hxA⟩, hxA, hxn, hxy⟩⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, n', y'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
          obtain ⟨en, ey⟩ := ZFSet.pair_injective hpEq
          rcases hdisj with ⟨x', hx'A, hx'n, hx'y'⟩ | ⟨hno, _⟩
          · have ex := hh.2 x'.val hx'A x hxA n (en ▸ hx'n) hxn
            exact ey.trans (hxyU y''.val (ex ▸ hx'y'))
          · exact (hno ⟨⟨x, htr.mem_of_mem hAM hxA⟩, hxA, en.symm ▸ hxn⟩).elim
        · refine ⟨y₀, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hn, hy₀κ⟩,
              ⟨n, htr.mem_of_mem hωM hn⟩, ⟨y₀, htr.mem_of_mem hκM hy₀κ⟩, hn, hy₀κ, rfl,
              .inr ⟨fun ⟨x, hxA, hxn⟩ ↦ hex ⟨x.val, hxA, hxn⟩, rfl⟩⟩, fun y' hy' ↦ ?_⟩
          obtain ⟨_, n', y'', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hy'
          obtain ⟨en, ey⟩ := ZFSet.pair_injective hpEq
          rcases hdisj with ⟨x', hx'A, hx'n, _⟩ | ⟨_, hyEq⟩
          · exact (hex ⟨x'.val, hx'A, en ▸ hx'n⟩).elim
          · exact ey.trans hyEq
      have hfIn : f ∈ Fω := mem_funcSpaceIn_iff.mpr ⟨hfM, hfFunc⟩
      refine ⟨f, hfIn, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hAC, hfIn⟩,
        ⟨A, hAM⟩, ⟨f, hfM⟩, hAC, hfIn, rfl, .inr ⟨hAE, fun y ↦ ?_⟩⟩⟩
      constructor
      · rintro ⟨n, hny⟩
        dsimp only at hny
        obtain ⟨_, n', y', _, _, hpEq, hdisj⟩ := ZFSet.mem_sep.mp hny
        obtain ⟨_, ey⟩ := ZFSet.pair_injective hpEq
        rcases hdisj with ⟨x, hxA, _, hxy⟩ | ⟨_, hyEq⟩
        · exact ⟨x, hxA, ey.symm ▸ hxy⟩
        · exact ⟨⟨a₀, htr.mem_of_mem hAM ha₀A⟩, ha₀A, ey.symm ▸ hyEq ▸ ha₀y₀⟩
      · rintro ⟨x, hxA, hxy⟩
        obtain ⟨n, hxn, _⟩ := hh.1.2 x.val hxA
        have hnω := (ZFSet.pair_mem_prod.mp (hh.1.1 hxn)).2
        have hyκ := (ZFSet.pair_mem_prod.mp (hι.1.1 hxy)).2
        refine ⟨⟨n, htr.mem_of_mem hωM hnω⟩, ?_⟩
        change ZFSet.pair n y.val ∈ f
        exact ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hnω, hyκ⟩,
          ⟨n, htr.mem_of_mem hωM hnω⟩, y, hnω, hyκ, rfl, .inl ⟨x, hxA, hxn, hxy⟩⟩
  obtain ⟨sel, hselM, hselF, hselR⟩ := hM.exists_choice_func hCM hFωM hRM hRtot
  -- Tag `∅` with `0` and nonempty `A` with `1`, then pair with `encF (sel A)`.
  let one : ZFSet.{u} := insert ∅ ∅
  have h1M : one ∈ M := hrud.insert_mem hrud.empty_mem hrud.empty_mem
  have h1κ : one ∈ κ.toZFSet := by
    have hEq : one = ((1 : ℕ) : Ordinal.{u}).toZFSet := by
      rw [Nat.cast_one, show (1 : Ordinal.{u}) = 0 + 1 from (zero_add 1).symm,
        Ordinal.toZFSet_add_one, Ordinal.toZFSet_zero]
    exact hEq ▸ Ordinal.toZFSet_mem_toZFSet_iff.mpr ((Ordinal.natCast_lt_omega0 1).trans hω)
  have h01 : (∅ : ZFSet.{u}) ≠ one := fun h ↦ by
    have h1 : (∅ : ZFSet.{u}) ∈ one := ZFSet.mem_insert_iff.mpr (.inl rfl)
    rw [← h] at h1
    exact ZFSet.notMem_empty ∅ h1
  let g := (C.prod κ.toZFSet).sep fun q ↦ ∃ A f c t w : M,
    A.val ∈ C ∧ ZFSet.pair A.val f.val ∈ sel ∧ ZFSet.pair f.val c.val ∈ encF ∧
    ((A.val = ∅ ∧ t.val = ∅) ∨ (A.val ≠ ∅ ∧ t.val = one)) ∧
    ZFSet.pair (ZFSet.pair t.val c.val) w.val ∈ π ∧ q = ZFSet.pair A.val w.val
  have hgM : g ∈ M := by
    have hPair3 := isDef_pairPairMem_const hZF ⟨π, hπM⟩
    exact (StDef.congr (fun xs ↦ by simp only [Function.comp_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val, Subtype.ext_iff]) <|
      StDef.ex (StDef.ex (StDef.ex (StDef.ex (StDef.ex <|
        (StDef.of_mem_const 4 ⟨C, hCM⟩).and <|
        (stDef_pairMem_const htr ⟨sel, hselM⟩ 4 3).and <|
        (stDef_pairMem_const htr ⟨encF, hencFM⟩ 3 2).and <|
        (((StDef.of_const_eq 4 ⟨∅, hrud.empty_mem⟩).and
          (StDef.of_const_eq 1 ⟨∅, hrud.empty_mem⟩)).or
          (((StDef.of_const_eq 4 ⟨∅, hrud.empty_mem⟩).not).and
            (StDef.of_const_eq 1 ⟨one, h1M⟩))).and <|
        (hPair3.relabel ![1, 2, 0]).and <|
        ((isDef_isPair htr).relabel ![4, 0, 5])))))).sep_mem htr hcomp (hrud.prod_mem hCM hκM)
  refine ⟨g, hgM, ⟨⟨fun q hq ↦ (ZFSet.mem_sep.mp hq).1, fun A hA ↦ ?_⟩,
    fun A₁ _ A₂ _ w h1 h2 ↦ ?_⟩⟩
  · classical
    obtain ⟨f, hAf, hAfU⟩ := hselF.2 A hA
    have hfFω := (ZFSet.pair_mem_prod.mp (hselF.1 hAf)).2
    obtain ⟨c, hfc, hfcU⟩ := hencF.1.2 f hfFω
    have hcκ := (ZFSet.pair_mem_prod.mp (hencF.1.1 hfc)).2
    let t : ZFSet.{u} := if A = ∅ then ∅ else one
    have htκ : t ∈ κ.toZFSet := by dsimp [t]; split_ifs <;> assumption
    have htSpec : (A = ∅ ∧ t = ∅) ∨ (A ≠ ∅ ∧ t = one) := by
      dsimp [t]; by_cases h : A = ∅ <;> simp [h]
    obtain ⟨w, hw, hwU⟩ := hπ.1.2 (ZFSet.pair t c) (ZFSet.pair_mem_prod.mpr ⟨htκ, hcκ⟩)
    have hwκ := (ZFSet.pair_mem_prod.mp (hπ.1.1 hw)).2
    refine ⟨w, ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr ⟨hA, hwκ⟩,
        ⟨A, htr.mem_of_mem hCM hA⟩, ⟨f, htr.mem_of_mem hFωM hfFω⟩,
        ⟨c, htr.mem_of_mem hκM hcκ⟩, ⟨t, htr.mem_of_mem hκM htκ⟩, ⟨w, htr.mem_of_mem hκM hwκ⟩,
        hA, hAf, hfc, htSpec, hw, rfl⟩, fun w' hw' ↦ ?_⟩
    obtain ⟨_, A', f', c', t', w'', _, hAf', hf'c', ht', hw'', hpEq⟩ := ZFSet.mem_sep.mp hw'
    obtain ⟨eA, ew⟩ := ZFSet.pair_injective hpEq
    have ef : f'.val = f := hAfU f'.val (eA ▸ hAf')
    have ec : c'.val = c := hfcU c'.val (ef ▸ hf'c')
    have et : t'.val = t := by
      rcases htSpec with ⟨h0, htE⟩ | ⟨hne, htO⟩
      · rcases ht' with ⟨_, ht'E⟩ | ⟨hne', _⟩
        · exact ht'E.trans htE.symm
        · exact (hne' (eA.symm.trans h0)).elim
      · rcases ht' with ⟨h0', _⟩ | ⟨_, ht'O⟩
        · exact (hne (eA.trans h0')).elim
        · exact ht'O.trans htO.symm
    exact ew.trans (hwU w''.val (et ▸ ec ▸ hw''))
  · obtain ⟨_, A₁', f₁, c₁, t₁, w₁, hA₁C, hA₁f₁, hf₁c₁, ht₁, hw₁, hp1⟩ := ZFSet.mem_sep.mp h1
    obtain ⟨_, A₂', f₂, c₂, t₂, w₂, hA₂C, hA₂f₂, hf₂c₂, ht₂, hw₂, hp2⟩ := ZFSet.mem_sep.mp h2
    obtain ⟨eA1, ew1⟩ := ZFSet.pair_injective hp1
    obtain ⟨eA2, ew2⟩ := ZFSet.pair_injective hp2
    have htc := hπ.2 _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₁)).1
      _ (ZFSet.pair_mem_prod.mp (hπ.1.1 hw₂)).1 w₁.val hw₁ (ew1.symm.trans ew2 ▸ hw₂)
    obtain ⟨et, ec⟩ := ZFSet.pair_injective htc
    rw [eA1, eA2]
    rcases ht₁ with ⟨h1E, ht1E⟩ | ⟨h1NE, ht1O⟩ <;> rcases ht₂ with ⟨h2E, ht2E⟩ | ⟨h2NE, ht2O⟩
    · exact h1E.trans h2E.symm
    · exact (h01 (ht1E.symm.trans (et.trans ht2O))).elim
    · exact (h01 (ht2E.symm.trans (et.symm.trans ht1O))).elim
    · have ef : f₁.val = f₂.val := hencF.2 f₁.val (ZFSet.pair_mem_prod.mp (hselF.1 hA₁f₁)).2
        f₂.val (ZFSet.pair_mem_prod.mp (hselF.1 hA₂f₂)).2 c₁.val hf₁c₁ (ec ▸ hf₂c₂)
      obtain ⟨_, A₁'', f₁'', _, _, hpR1, hR1⟩ := ZFSet.mem_sep.mp (hselR _ _ hA₁f₁)
      obtain ⟨_, A₂'', f₂'', _, _, hpR2, hR2⟩ := ZFSet.mem_sep.mp (hselR _ _ hA₂f₂)
      obtain ⟨e1A, e1f⟩ := ZFSet.pair_injective hpR1
      obtain ⟨e2A, e2f⟩ := ZFSet.pair_injective hpR2
      have hch1 := hR1.resolve_left fun h ↦ h1NE (e1A.trans h.1)
      have hch2 := hR2.resolve_left fun h ↦ h2NE (e2A.trans h.1)
      have hA₁X := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hA₁C).1).1
      have hA₂X := (mem_powersetIn_iff.mp (ZFSet.mem_sep.mp hA₂C).1).1
      apply ZFSet.ext; intro x
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · obtain ⟨y, hxy, _⟩ := hι.1.2 x (hA₁X hx)
        have hyM := pair_right_mem htr (htr.mem_of_mem hιM hxy)
        have hny := (hch1.2 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem A₁'.property hx⟩, e1A ▸ hx, hxy⟩
        have hny' : ∃ n : M, ZFSet.pair n.val y ∈ f₂''.val := by
          obtain ⟨n, hn⟩ := hny; exact ⟨n, by rw [← e2f, ← ef, e1f]; exact hn⟩
        obtain ⟨x₂, hx₂, hx₂y⟩ := (hch2.2 ⟨y, hyM⟩).mp hny'
        have ex := hι.2 x (hA₁X hx) x₂.val (hA₂X (e2A.symm ▸ hx₂)) y hxy hx₂y
        exact ex ▸ e2A.symm ▸ hx₂
      · obtain ⟨y, hxy, _⟩ := hι.1.2 x (hA₂X hx)
        have hyM := pair_right_mem htr (htr.mem_of_mem hιM hxy)
        have hny := (hch2.2 ⟨y, hyM⟩).mpr ⟨⟨x, htr.mem_of_mem A₂'.property hx⟩, e2A ▸ hx, hxy⟩
        have hny' : ∃ n : M, ZFSet.pair n.val y ∈ f₁''.val := by
          obtain ⟨n, hn⟩ := hny; exact ⟨n, by rw [← e1f, ef, e2f]; exact hn⟩
        obtain ⟨x₁, hx₁, hx₁y⟩ := (hch1.2 ⟨y, hyM⟩).mp hny'
        have ex := hι.2 x (hA₂X hx) x₁.val (hA₁X (e1A.symm ▸ hx₁)) y hxy hx₁y
        exact ex ▸ e1A.symm ▸ hx₁

end CardinalBounds


end ZFClass
