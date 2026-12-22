module

public import PaperLib.SetTheory.IteratedProperForcing.WeakReflection

/-!
# Stationary-Preserving Implies Semiproper under `SPFA`

This module completes the Foreman–Magidor–Shelah / Shelah theorem showing that under the Semiproper
Forcing Axiom (`Forcing.SemiproperForcingAxiom`), every stationary-$\omega_1$-preserving forcing
preorder (`Forcing.PreservesStationaryOmegaOne`) is semiproper (`Forcing.IsSemiproper`), yielding
`SPFA → MM`.

## Proof outline

1. **Countable-family bounding (`isDense_exists_bound_nat`)**: under
   `Forcing.PreservesStationaryOmegaOne P`, any countable family of forcing $\omega_1$-ordinal names
   is densely bounded below a single ground ordinal `< ω₁` (proved by disjointifying each name via a
   maximal antichain and building a successor-valued club name if bounding fails).
2. **Closure club name (`isForcingClubName_closure`)**: for any $\omega_1$-indexed family of ordinal
   names on a stationary-preserving preorder, the closure points form a forcing $\omega_1$-club
   name.
3. **Semiproperness via `WRP`
   (`SemiproperForcingAxiom.isSemiproper_of_preservesStationaryOmegaOne`)**:
   applying `Forcing.SemiproperForcingAxiom.weakReflection` to the stationary set of counterexamples
   (after pressing down via Jech's pressing-down theorem) reflects it to a set $W$ of size
   $\le \aleph_1$, where a continuous $\omega_1$-filtration turns the reflected family into a
   stationary subset of $\omega_1$ meeting the closure club name.

## Main declarations

- `Forcing.SemiproperForcingAxiom.isSemiproper_of_preservesStationaryOmegaOne`: under `SPFA`,
  every forcing preorder satisfying `Forcing.PreservesStationaryOmegaOne` satisfies
  `Forcing.IsSemiproper`.
- `Forcing.SemiproperForcingAxiom.martinsMaximum`: Foreman–Magidor–Shelah / Shelah theorem
  `SPFA → MM`.
-/

@[expose] public section

open scoped Cardinal Ordinal

universe u

namespace Forcing

section StationarySemiproperHelpers

private abbrev Ω₁ : Type u := (Cardinal.aleph 1 : Cardinal.{u}).ord.ToType

private abbrev O₁ : Type (u + 1) := Set.Iio (Ordinal.omega 1 : Ordinal.{u})

private lemma isSuccLimit_omega_one : Order.IsSuccLimit (Ordinal.omega 1 : Ordinal.{u}) :=
  (Cardinal.ord_aleph 1) ▸ Cardinal.isSuccLimit_ord (Cardinal.aleph0_le_aleph 1)

private lemma zero_lt_omega_one : (0 : Ordinal.{u}) < Ordinal.omega 1 :=
  isSuccLimit_omega_one.bot_lt

private noncomputable def omegaOneEquiv : Ω₁.{u} ≃o O₁.{u} where
  toFun a :=
    ⟨((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).val,
      (Cardinal.ord_aleph 1) ▸
        ((Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm a).property⟩
  invFun x := Ordinal.ToType.mk ⟨x.val, (Cardinal.ord_aleph 1).symm ▸ x.property⟩
  left_inv a := by simp
  right_inv x := by ext; simp
  map_rel_iff' :=
    (Ordinal.ToType.mk (o := (Cardinal.aleph 1 : Cardinal.{u}).ord)).symm.le_iff_le

private noncomputable def zeroO₁ : O₁.{u} := ⟨0, zero_lt_omega_one⟩

private noncomputable def succO₁ (α : O₁.{u}) : O₁.{u} :=
  ⟨Order.succ α.val, isSuccLimit_omega_one.succ_lt α.property⟩

private lemma lt_succO₁ (α : O₁.{u}) : α < succO₁ α :=
  Subtype.mk_lt_mk.mpr (Order.lt_succ α.val)

private lemma succO₁_le_iff {α β : O₁.{u}} : succO₁ α ≤ β ↔ α < β := by
  rw [← Subtype.coe_le_coe, ← Subtype.coe_lt_coe]
  exact Order.succ_le_iff

private lemma not_isSuccLimit_succO₁ (α : O₁.{u}) : ¬ Order.IsSuccLimit (succO₁ α).val :=
  Order.not_isSuccLimit_succ α.val

private lemma succO₁_lt_of_isSuccLimit {α lam : O₁.{u}} (hlim : Order.IsSuccLimit lam.val)
    (hα : α < lam) : succO₁ α < lam :=
  Subtype.mk_lt_mk.mpr (hlim.succ_lt (Subtype.coe_lt_coe.mpr hα))

private lemma zeroO₁_lt_of_isSuccLimit {lam : O₁.{u}} (hlim : Order.IsSuccLimit lam.val) :
    zeroO₁ < lam :=
  Subtype.mk_lt_mk.mpr hlim.bot_lt

private noncomputable def iSupO₁ (f : ℕ → O₁.{u}) : O₁.{u} :=
  ⟨⨆ n : ℕ, (f n).val, Ordinal.iSup_lt_omega_one fun n ↦ (f n).property⟩

private lemma le_iSupO₁ (f : ℕ → O₁.{u}) (n : ℕ) : f n ≤ iSupO₁ f :=
  Subtype.mk_le_mk.mpr (Ordinal.le_iSup (fun k ↦ (f k).val) n)

private lemma iSupO₁_le {f : ℕ → O₁.{u}} {γ : O₁.{u}} (h : ∀ n, f n ≤ γ) : iSupO₁ f ≤ γ :=
  Subtype.mk_le_mk.mpr (Ordinal.iSup_le fun n ↦ Subtype.coe_le_coe.mpr (h n))

private lemma isLUB_range_iSupO₁ (f : ℕ → O₁.{u}) : IsLUB (Set.range f) (iSupO₁ f) :=
  ⟨by rintro _ ⟨n, rfl⟩; exact le_iSupO₁ f n,
   fun _ hu ↦ iSupO₁_le fun n ↦ hu (Set.mem_range_self n)⟩

private lemma exists_lt_of_lt_iSupO₁ {f : ℕ → O₁.{u}} {α : O₁.{u}} (h : α < iSupO₁ f) :
    ∃ n : ℕ, α < f n := by
  by_contra! hall
  exact h.not_ge (iSupO₁_le hall)

private lemma countable_IioO₁ (α : O₁.{u}) : (Set.Iio α : Set O₁.{u}).Countable :=
  (Cardinal.countable_Iio_of_lt_omega_one α.property).preimage fun _ _ h ↦ Subtype.ext h

private lemma countable_IicO₁ (α : O₁.{u}) : (Set.Iic α : Set O₁.{u}).Countable :=
  (show (Set.Iic α : Set O₁.{u}) = insert α (Set.Iio α) by
    ext; simp [le_iff_eq_or_lt]) ▸ (countable_IioO₁ α).insert α

private lemma exists_upperBound_countableO₁ {A : Set O₁.{u}} (hA : A.Countable) :
    ∃ γ : O₁.{u}, ∀ α ∈ A, α < γ := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · exact ⟨zeroO₁, fun _ h ↦ False.elim h⟩
  · obtain ⟨e, he⟩ := hA.exists_eq_range hne
    refine ⟨succO₁ (iSupO₁ e), fun α hα ↦ ?_⟩
    obtain ⟨n, rfl⟩ : α ∈ Set.range e := he ▸ hα
    exact (le_iSupO₁ e n).trans_lt (lt_succO₁ _)

private lemma isSuccLimit_of_isLUB_notMem {t : Set O₁.{u}} {δ : O₁.{u}}
    (htne : t.Nonempty) (hδ : IsLUB t δ) (hδt : δ ∉ t) : Order.IsSuccLimit δ.val := by
  obtain ⟨x₀, hx₀⟩ := htne
  have hx₀lt : x₀ < δ := lt_of_le_of_ne (hδ.1 hx₀) fun h ↦ hδt (h ▸ hx₀)
  refine ⟨not_isMin_of_lt (Subtype.coe_lt_coe.mpr hx₀lt),
    Order.isSuccPrelimit_iff_succ_lt.mpr fun γ hγ ↦ ?_⟩
  have hnot_ub : ¬ (⟨γ, hγ.trans δ.property⟩ : O₁.{u}) ∈ upperBounds t :=
    fun hub ↦ (Subtype.mk_lt_mk.mpr hγ).not_ge (hδ.2 hub)
  rw [mem_upperBounds] at hnot_ub
  push Not at hnot_ub
  obtain ⟨x, hxt, hγx⟩ := hnot_ub
  have hxlt : x < δ := lt_of_le_of_ne (hδ.1 hxt) fun h ↦ hδt (h ▸ hxt)
  exact (Order.succ_le_of_lt (Subtype.coe_lt_coe.mpr hγx)).trans_lt (Subtype.coe_lt_coe.mpr hxlt)

private lemma isSuccLimit_iSupO₁_of_strictMono {f : ℕ → O₁.{u}} (hf : StrictMono f) :
    Order.IsSuccLimit (iSupO₁ f).val := by
  refine isSuccLimit_of_isLUB_notMem (Set.range_nonempty f) (isLUB_range_iSupO₁ f) ?_
  rintro ⟨n, hn⟩
  exact (hf (Nat.lt_succ_self n)).not_ge (hn.symm ▸ le_iSupO₁ f (n + 1))

private lemma isClub_isSuccLimit_O₁ : IsClub {δ : O₁.{u} | Order.IsSuccLimit δ.val} := by
  refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α ↦ ?_⟩
  · by_cases hδt : δ ∈ t
    · exact ht hδt
    · exact isSuccLimit_of_isLUB_notMem htne hδ hδt
  · let seq : ℕ → O₁.{u} := Nat.rec α fun _ cur ↦ succO₁ cur
    have hstrict : StrictMono seq := strictMono_nat_of_lt_succ fun _ ↦ lt_succO₁ _
    exact ⟨iSupO₁ seq, isSuccLimit_iSupO₁_of_strictMono hstrict, le_iSupO₁ seq 0⟩

private lemma cof_O₁_ne_aleph0 : Order.cof O₁.{u} ≠ ℵ₀ := by
  intro hcof
  obtain ⟨s, hs_cof, hs_mk⟩ := Order.exists_cof_eq O₁.{u}
  obtain ⟨γ, hγ⟩ := exists_upperBound_countableO₁
    (Cardinal.le_aleph0_iff_set_countable.mp (hs_mk.trans hcof).le)
  obtain ⟨x, hxs, hx_ge⟩ := hs_cof γ
  exact (hγ x hxs).not_ge hx_ge

private lemma exists_maxAntichain_subset_of_isDense {P : Type u} [Preorder P] {D : Set P}
    (hD : IsDense D) : ∃ U ⊆ D, IsAntichain Compat U ∧ IsPredense U := by
  let S : Set (Set P) := {B | B ⊆ D ∧ IsAntichain Compat B}
  obtain ⟨U, -, hmax⟩ := zorn_subset_nonempty S (fun c hcS hchain _ ↦
    ⟨⋃₀ c, ⟨Set.sUnion_subset fun B hB ↦ (hcS hB).1, fun x ⟨Bx, hBx, hx⟩ y ⟨By, hBy, hy⟩ hxy ↦
      (eq_or_ne Bx By).elim (fun h ↦ (hcS hBx).2 hx (h ▸ hy) hxy) fun hne ↦
        (hchain hBx hBy hne).elim (fun h ↦ (hcS hBy).2 (h hx) hy hxy)
          (fun h ↦ (hcS hBx).2 hx (h hy) hxy)⟩, fun _ ↦ Set.subset_sUnion_of_mem⟩)
    ∅ ⟨Set.empty_subset D, IsAntichain.empty⟩
  refine ⟨U, hmax.prop.1, hmax.prop.2, isPredense_iff.mpr fun p ↦ ?_⟩
  obtain ⟨q, hqp, hqD⟩ := isDense_iff.mp hD p
  classical
  by_cases hqU : q ∈ U
  · exact ⟨q, hqU, compat_of_le_left hqp⟩
  · by_contra! hnc
    have hins : insert q U ∈ S := ⟨Set.insert_subset hqD hmax.prop.1,
      hmax.prop.2.insert_of_symm fun a ha _ hqa ↦ hnc a ha (hqa.of_le_left hqp)⟩
    exact hqU ((Set.Subset.antisymm (Set.subset_insert q U)
      (hmax.le_of_ge hins (Set.subset_insert q U))).symm ▸ Set.mem_insert q U)

private lemma exists_disjoint_isOrdinalName {P : Type u} [Preorder P]
    {B : Ω₁.{u} → Set P} (hB : IsOrdinalName B) :
    ∃ B' : Ω₁.{u} → Set P, IsOrdinalName B' ∧ (∀ α, B' α ⊆ B α) ∧
      ∀ α β, ∀ p ∈ B' α, ∀ q ∈ B' β, Compat p q → α = β := by
  classical
  obtain ⟨U, hU_sub, hU_anti, hU_pre⟩ := exists_maxAntichain_subset_of_isDense hB.2
  choose αOf hαOf using fun u : U ↦ Set.mem_iUnion.mp (hU_sub u.property)
  let B' : Ω₁.{u} → Set P := fun α ↦ {p : P | ∃ u : U, αOf u = α ∧ p ≤ u.val}
  have hB'_sub : ∀ α, B' α ⊆ B α := fun α p ⟨u, hu, hpu⟩ ↦
    hB.1 α hpu (hu ▸ hαOf u)
  have hB'_lower : ∀ α, IsLowerSet (B' α) := fun α p q hqp ⟨u, hu, hpu⟩ ↦
    ⟨u, hu, hqp.trans hpu⟩
  have hB'_dense : IsDense (⋃ α, B' α) := isDense_iff.mpr fun p ↦ by
    obtain ⟨u, huU, hcomp⟩ := isPredense_iff.mp hU_pre p
    obtain ⟨q, hqp, hqu⟩ := compat_iff.mp hcomp
    exact ⟨q, hqp, Set.mem_iUnion.mpr ⟨αOf ⟨u, huU⟩, ⟨⟨u, huU⟩, rfl, hqu⟩⟩⟩
  have hB'_disj : ∀ α β, ∀ p ∈ B' α, ∀ q ∈ B' β, Compat p q → α = β := by
    rintro α β p ⟨u₁, rfl, hpu₁⟩ q ⟨u₂, rfl, hqu₂⟩ hcomp
    obtain ⟨r, hrp, hrq⟩ := compat_iff.mp hcomp
    have hcu : Compat u₁.val u₂.val := compat_iff.mpr ⟨r, hrp.trans hpu₁, hrq.trans hqu₂⟩
    have hEq : u₁.val = u₂.val := hU_anti.eq u₁.property u₂.property hcu
    exact congrArg αOf (Subtype.ext hEq)
  exact ⟨B', ⟨hB'_lower, hB'_dense⟩, hB'_sub, hB'_disj⟩

private lemma exists_decide_fin_ordinalNames {P : Type u} [Preorder P]
    (B : ℕ → Ω₁.{u} → Set P) (hB : ∀ n, IsOrdinalName (B n)) :
    ∀ (m : ℕ) (p : P), ∃ q ≤ p, ∃ β : Fin m → O₁.{u},
      ∀ k : Fin m, q ∈ B k.val (omegaOneEquiv.symm (β k))
  | 0, p => ⟨p, le_rfl, Fin.elim0, fun k ↦ Fin.elim0 k⟩
  | m + 1, p => by
    obtain ⟨q₁, hq₁p, β₁, hβ₁⟩ := exists_decide_fin_ordinalNames B hB m p
    obtain ⟨q₂, hq₂q₁, hq₂U⟩ := isDense_iff.mp (hB m).2 q₁
    obtain ⟨ξ, hξ⟩ := Set.mem_iUnion.mp hq₂U
    refine ⟨q₂, hq₂q₁.trans hq₁p, Fin.snoc β₁ (omegaOneEquiv ξ), fun k ↦ ?_⟩
    refine Fin.lastCases ?_ (fun j ↦ ?_) k
    · simpa [Fin.snoc_last] using hξ
    · simpa [Fin.snoc_castSucc] using (hB j.val).1 _ hq₂q₁ (hβ₁ j)

/-! ### Step 1: Bounding countable families of ordinal names under stationary preservation -/

private lemma isDense_exists_bound_nat {P : Type u} [Preorder P]
    [hP : PreservesStationaryOmegaOne P]
    (B : ℕ → Ω₁.{u} → Set P) (hB : ∀ n, IsOrdinalName (B n)) :
    IsDense {q : P | ∃ γ : Ω₁.{u}, ∀ n : ℕ,
      IsPredenseBelow q (⋃ (ξ : Ω₁.{u}) (_ : ξ < γ), B n ξ)} := by
  classical
  choose B' hB'_ord hB'_sub hB'_disj using fun n ↦ exists_disjoint_isOrdinalName (hB n)
  suffices h' : IsDense {q : P | ∃ γ : Ω₁.{u}, ∀ n : ℕ,
      IsPredenseBelow q (⋃ (ξ : Ω₁.{u}) (_ : ξ < γ), B' n ξ)} by
    refine h'.mono fun q ⟨γ, hγ⟩ ↦ ⟨γ, fun n ↦ (hγ n).mono ?_⟩
    exact Set.iUnion₂_mono fun ξ _ ↦ hB'_sub n ξ
  by_contra hnot
  rw [isDense_iff] at hnot
  push Not at hnot
  obtain ⟨p₀, hp₀_bad⟩ := hnot
  have hbad : ∀ q ≤ p₀, ∀ γ : Ω₁.{u}, ∃ n : ℕ, ∃ s ≤ q,
      ∀ ξ < γ, ∀ v ∈ B' n ξ, ¬ Compat s v := fun q hqp₀ γ ↦ by
    have hq := hp₀_bad q hqp₀
    change ¬ (∃ γ' : Ω₁.{u}, ∀ n : ℕ,
      IsPredenseBelow q (⋃ (ξ : Ω₁.{u}) (_ : ξ < γ'), B' n ξ)) at hq
    push Not at hq
    obtain ⟨n, hn⟩ := hq γ
    rw [isPredenseBelow_iff] at hn
    push Not at hn
    obtain ⟨s, hsq, hs⟩ := hn
    exact ⟨n, s, hsq, fun ξ hξ v hv ↦ hs v (Set.mem_iUnion₂.mpr ⟨ξ, hξ, hv⟩)⟩
  let C : O₁.{u} → Set P := fun γ ↦
    {q : P | ¬ Compat q p₀} ∪
    {q : P | ∃ (n : ℕ) (β : Fin (n + 1) → O₁.{u}),
      (∀ k : Fin (n + 1), q ∈ B' k.val (omegaOneEquiv.symm (β k))) ∧
      γ = succO₁ (Finset.univ.sup' Finset.univ_nonempty β)}
  have hC : IsForcingClubName C := by
    refine isForcingClubName_iff.mpr ⟨fun γ p q hqp hp ↦ ?_, fun α ↦ ?_,
      fun lam hlam_lim q hdense ↦ ?_⟩
    · rcases hp with hnc | ⟨n, β, hβ, hEq⟩
      · exact Or.inl fun hcomp ↦ hnc (hcomp.of_le_left hqp)
      · exact Or.inr ⟨n, β, fun k ↦ (hB'_ord k.val).1 _ hqp (hβ k), hEq⟩
    · refine isDense_iff.mpr fun p ↦ ?_
      by_cases hcomp : Compat p p₀
      · obtain ⟨r, hrp, hrp₀⟩ := compat_iff.mp hcomp
        obtain ⟨n, s, hsr, hs_inc⟩ := hbad r hrp₀ (omegaOneEquiv.symm α)
        obtain ⟨t, hts, β, hβ⟩ := exists_decide_fin_ordinalNames B' hB'_ord (n + 1) s
        let klast : Fin (n + 1) := ⟨n, Nat.lt_succ_self n⟩
        have hα_le : α ≤ β klast := by
          by_contra hlt
          have hlt' : omegaOneEquiv.symm (β klast) < omegaOneEquiv.symm α :=
            omegaOneEquiv.symm.lt_iff_lt.mpr (lt_of_not_ge hlt)
          exact hs_inc _ hlt' t (hβ klast) (compat_of_le_left hts)
        let γ : O₁.{u} := succO₁ (Finset.univ.sup' Finset.univ_nonempty β)
        have hαγ : α ≤ γ :=
          hα_le.trans ((Finset.le_sup' β (Finset.mem_univ klast)).trans (lt_succO₁ _).le)
        exact ⟨t, hts.trans (hsr.trans hrp),
          Set.mem_iUnion₂.mpr ⟨γ, hαγ, Or.inr ⟨n, β, hβ, rfl⟩⟩⟩
      · exact ⟨p, le_rfl, Set.mem_iUnion₂.mpr ⟨α, le_rfl, Or.inl hcomp⟩⟩
    · suffices hnc : ¬ Compat q p₀ by
        exact isDenseBelow_iff.mpr fun r hrq ↦
          ⟨r, le_rfl, Or.inl fun hcomp ↦ hnc (hcomp.of_le_left hrq)⟩
      intro hcomp
      obtain ⟨r, hrq, hrp₀⟩ := compat_iff.mp hcomp
      obtain ⟨n₀, s, hsr, hs_inc⟩ := hbad r hrp₀ (omegaOneEquiv.symm lam)
      obtain ⟨t, hts, β, hβ⟩ := exists_decide_fin_ordinalNames B' hB'_ord n₀ s
      let S_lt : Finset (Fin n₀) := Finset.univ.filter fun k ↦ β k < lam
      let αstar : O₁.{u} :=
        if hne : S_lt.Nonempty then succO₁ (succO₁ (S_lt.sup' hne β)) else zeroO₁
      have hαstar_lt : αstar < lam := by
        dsimp only [αstar]
        split_ifs with hne
        · have hsup_lt : S_lt.sup' hne β < lam := by
            rw [Finset.sup'_lt_iff]
            intro k hk
            exact (Finset.mem_filter.mp hk).2
          exact succO₁_lt_of_isSuccLimit hlam_lim (succO₁_lt_of_isSuccLimit hlam_lim hsup_lt)
        · exact zeroO₁_lt_of_isSuccLimit hlam_lim
      obtain ⟨u, hut, huU⟩ := isDenseBelow_iff.mp (hdense αstar hαstar_lt) t
        (hts.trans (hsr.trans hrq))
      obtain ⟨γ, ⟨hαγ, hγlam⟩, huC⟩ := Set.mem_iUnion₂.mp huU
      have hup₀ : Compat u p₀ := compat_of_le_right (hut.trans (hts.trans (hsr.trans hrp₀)))
      rcases huC with hnc_u | ⟨n, β', hβ', hγ_eq⟩
      · exact hnc_u hup₀
      · by_cases hn₀n : n₀ ≤ n
        · let k₀ : Fin (n + 1) := ⟨n₀, Nat.lt_succ_of_le hn₀n⟩
          have hβ'k₀_lt : β' k₀ < lam :=
            ((Finset.le_sup' β' (Finset.mem_univ k₀)).trans_lt (lt_succO₁ _)).trans
              (hγ_eq ▸ hγlam)
          have hlt' : omegaOneEquiv.symm (β' k₀) < omegaOneEquiv.symm lam :=
            omegaOneEquiv.symm.lt_iff_lt.mpr hβ'k₀_lt
          exact hs_inc _ hlt' u (hβ' k₀) (compat_of_le_left (hut.trans hts))
        · have hn_lt : n < n₀ := lt_of_not_ge hn₀n
          have hβ'_eq : ∀ k : Fin (n + 1), β' k = β ⟨k.val, lt_of_lt_of_le k.isLt hn_lt⟩ :=
              fun k ↦ by
            have heq := hB'_disj k.val _ _ u (hβ' k) t
              (hβ ⟨k.val, lt_of_lt_of_le k.isLt hn_lt⟩) (compat_of_le_right hut)
            exact omegaOneEquiv.symm.injective heq
          have hmem_S : ∀ k : Fin (n + 1), (⟨k.val, lt_of_lt_of_le k.isLt hn_lt⟩ : Fin n₀) ∈ S_lt :=
            fun k ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
              rw [← hβ'_eq k]
              exact ((Finset.le_sup' β' (Finset.mem_univ k)).trans_lt (lt_succO₁ _)).trans
                (hγ_eq ▸ hγlam)⟩
          have hS_ne : S_lt.Nonempty :=
            ⟨⟨0, Nat.zero_lt_of_lt hn_lt⟩, hmem_S ⟨0, Nat.zero_lt_succ n⟩⟩
          have hsup_le : Finset.univ.sup' Finset.univ_nonempty β' ≤ S_lt.sup' hS_ne β := by
            rw [Finset.sup'_le_iff]
            intro k _
            rw [hβ'_eq k]
            exact Finset.le_sup' β (hmem_S k)
          have hγ_le : γ ≤ succO₁ (S_lt.sup' hS_ne β) := by
            rw [hγ_eq]
            exact Subtype.mk_le_mk.mpr (Order.succ_le_succ (Subtype.coe_le_coe.mpr hsup_le))
          have hγ_lt_α : γ < αstar := by
            dsimp only [αstar]
            simp only [hS_ne, ↓reduceDIte]
            exact hγ_le.trans_lt (lt_succO₁ _)
          exact hγ_lt_α.not_ge hαγ
  have hO₁_ne : Nonempty O₁.{u} := ⟨zeroO₁⟩
  obtain ⟨q, hqp₀, lam, hlam_lim, hqC⟩ :=
    hP.preserves_stationary {δ : O₁.{u} | Order.IsSuccLimit δ.val}
      (isClub_isSuccLimit_O₁.isStationary cof_O₁_ne_aleph0) C hC p₀
  rcases hqC with hnc | ⟨_, _, _, hlam_eq⟩
  · exact hnc (compat_of_le_right hqp₀)
  · exact not_isSuccLimit_succO₁ _ (hlam_eq ▸ hlam_lim)

/-! ### Step 2: Closure club name for an `ω₁`-indexed family of ordinal names -/

private lemma exists_next_ordinalName {P : Type u} [Preorder P]
    [hP : PreservesStationaryOmegaOne P]
    (A : Ω₁.{u} → Ω₁.{u} → Set P) (hA : ∀ β, IsOrdinalName (A β))
    (η : Ω₁.{u} → Set P) (hη : IsOrdinalName η) :
    ∃ η' : Ω₁.{u} → Set P, IsOrdinalName η' ∧
      ∀ γ : Ω₁.{u}, ∀ u ∈ η' γ,
        ∃ ξ < γ, u ∈ η ξ ∧ ∀ β ≤ ξ, IsPredenseBelow u (⋃ (ζ : Ω₁.{u}) (_ : ζ < γ), A β ζ) := by
  classical
  let η' : Ω₁.{u} → Set P := fun γ ↦
    {u : P | ∃ ξ < γ, u ∈ η ξ ∧ ∀ β ≤ ξ, IsPredenseBelow u (⋃ (ζ : Ω₁.{u}) (_ : ζ < γ), A β ζ)}
  have hlower : ∀ γ, IsLowerSet (η' γ) := fun γ u v hvu ⟨ξ, hξγ, huη, hpre⟩ ↦
    ⟨ξ, hξγ, hη.1 ξ hvu huη, fun β hβξ ↦ (hpre β hβξ).mono_cond hvu⟩
  have hdense : IsDense (⋃ γ, η' γ) := isDense_iff.mpr fun p ↦ by
    obtain ⟨q, hqp, hqU⟩ := isDense_iff.mp hη.2 p
    obtain ⟨ξ, hqη⟩ := Set.mem_iUnion.mp hqU
    have hIic_cnt : (Set.Iic ξ : Set Ω₁.{u}).Countable := by
      have hcnt : (Set.Iic (omegaOneEquiv ξ) : Set O₁.{u}).Countable :=
        countable_IicO₁ (omegaOneEquiv ξ)
      exact hcnt.preimage omegaOneEquiv.injective
    obtain ⟨e, he⟩ := hIic_cnt.exists_eq_range ⟨ξ, Set.mem_Iic.mpr le_rfl⟩
    obtain ⟨u, huq, γ₀, hγ₀⟩ := isDense_iff.mp
      (isDense_exists_bound_nat (fun n ↦ A (e n)) fun n ↦ hA (e n)) q
    let γ : Ω₁.{u} := max (omegaOneEquiv.symm (succO₁ (omegaOneEquiv ξ))) γ₀
    have hξγ : ξ < γ :=
      (omegaOneEquiv.lt_iff_lt.mp (by simpa using lt_succO₁ (omegaOneEquiv ξ))).trans_le
        (le_max_left _ _)
    refine ⟨u, huq.trans hqp, Set.mem_iUnion.mpr ⟨γ, ξ, hξγ, hη.1 ξ huq hqη, fun β hβξ ↦ ?_⟩⟩
    obtain ⟨n, rfl⟩ : β ∈ Set.range e := he ▸ hβξ
    exact (hγ₀ n).mono (Set.iUnion₂_mono' fun ζ hζ ↦
      ⟨ζ, hζ.trans_le (le_max_right _ _), Set.Subset.rfl⟩)
  exact ⟨η', ⟨hlower, hdense⟩, fun _ _ hu ↦ hu⟩

private lemma isForcingClubName_closure {P : Type u} [Preorder P]
    [hP : PreservesStationaryOmegaOne P]
    (A : Ω₁.{u} → Ω₁.{u} → Set P) (hA : ∀ β, IsOrdinalName (A β)) :
    IsForcingClubName (P := P) fun δ : O₁.{u} ↦
      {q : P | ∀ β : O₁.{u}, β < δ →
        IsPredenseBelow q
          (⋃ (ξ : Ω₁.{u}) (_ : omegaOneEquiv ξ < δ), A (omegaOneEquiv.symm β) ξ)} := by
  classical
  let C : O₁.{u} → Set P := fun δ ↦
    {q : P | ∀ β : O₁.{u}, β < δ →
      IsPredenseBelow q
        (⋃ (ξ : Ω₁.{u}) (_ : omegaOneEquiv ξ < δ), A (omegaOneEquiv.symm β) ξ)}
  refine isForcingClubName_iff.mpr ⟨fun δ p q hqp hp β hβδ ↦ (hp β hβδ).mono_cond hqp,
    fun α₀ ↦ isDense_iff.mpr fun p ↦ ?_,
    fun lam hlam_lim p hdense ↦ ?_⟩
  · let η₀ : Ω₁.{u} → Set P := fun γ ↦ if γ = omegaOneEquiv.symm α₀ then Set.univ else ∅
    have hη₀ : IsOrdinalName η₀ :=
      ⟨fun γ ↦ by dsimp only [η₀]; split_ifs <;> [exact isLowerSet_univ; exact isLowerSet_empty],
       isDense_iff.mpr fun r ↦
         ⟨r, le_rfl, Set.mem_iUnion.mpr ⟨omegaOneEquiv.symm α₀, by simp [η₀]⟩⟩⟩
    let step : {η : Ω₁.{u} → Set P // IsOrdinalName η} →
        {η : Ω₁.{u} → Set P // IsOrdinalName η} := fun s ↦
      ⟨Classical.choose (exists_next_ordinalName A hA s.val s.property),
       (Classical.choose_spec (exists_next_ordinalName A hA s.val s.property)).1⟩
    let ηRec : ℕ → {η : Ω₁.{u} → Set P // IsOrdinalName η} := Nat.rec ⟨η₀, hη₀⟩ fun _ cur ↦ step cur
    let η : ℕ → Ω₁.{u} → Set P := fun k ↦ (ηRec k).val
    have hη_ord : ∀ k, IsOrdinalName (η k) := fun k ↦ (ηRec k).property
    have hη_step : ∀ k γ u, u ∈ η (k + 1) γ →
        ∃ ξ < γ, u ∈ η k ξ ∧ ∀ β ≤ ξ, IsPredenseBelow u (⋃ (ζ : Ω₁.{u}) (_ : ζ < γ), A β ζ) :=
      fun k ↦ (Classical.choose_spec (exists_next_ordinalName A hA (η k) (hη_ord k))).2
    obtain ⟨q₀, hq₀p, γ₀, hγ₀⟩ := isDense_iff.mp (isDense_exists_bound_nat η hη_ord) p
    let S_bnd : Set Ω₁.{u} :=
      {δ : Ω₁.{u} | ∃ q ≤ p, ∀ k : ℕ, IsPredenseBelow q (⋃ (ξ : Ω₁.{u}) (_ : ξ < δ), η k ξ)}
    have hS_ne : S_bnd.Nonempty := ⟨γ₀, q₀, hq₀p, hγ₀⟩
    let δ : Ω₁.{u} := WellFounded.min wellFounded_lt S_bnd hS_ne
    obtain ⟨q, hqp, hq_pre⟩ := WellFounded.min_mem wellFounded_lt S_bnd hS_ne
    have hα₀_le : α₀ ≤ omegaOneEquiv δ := by
      obtain ⟨u, huU, _⟩ := isPredenseBelow_iff.mp (hq_pre 0) q le_rfl
      obtain ⟨ξ, hξδ, hu₀⟩ := Set.mem_iUnion₂.mp huU
      have hξ_eq : ξ = omegaOneEquiv.symm α₀ := by
        by_contra hne
        simp [η, ηRec, η₀, hne] at hu₀
      have hlt : omegaOneEquiv.symm α₀ < δ := hξ_eq ▸ hξδ
      have hlt' := omegaOneEquiv.lt_iff_lt.mpr hlt
      simpa using hlt'.le
    refine ⟨q, hqp, Set.mem_iUnion₂.mpr ⟨omegaOneEquiv δ, hα₀_le, fun β hβδ ↦ ?_⟩⟩
    refine isPredenseBelow_iff.mpr fun r hrq ↦ ?_
    have hβ_lt : omegaOneEquiv.symm β < δ := by
      have h := omegaOneEquiv.symm.lt_iff_lt.mpr hβδ
      simpa using h
    have hβ_not : omegaOneEquiv.symm β ∉ S_bnd :=
      fun hmem ↦ WellFounded.not_lt_min wellFounded_lt S_bnd hmem hβ_lt
    have hr_not : ¬ ∀ k : ℕ,
        IsPredenseBelow r (⋃ (ξ : Ω₁.{u}) (_ : ξ < omegaOneEquiv.symm β), η k ξ) :=
      fun hall ↦ hβ_not ⟨r, hrq.trans hqp, hall⟩
    push Not at hr_not
    obtain ⟨k, hk⟩ := hr_not
    rw [isPredenseBelow_iff] at hk
    push Not at hk
    obtain ⟨s, hsr, hs_inc⟩ := hk
    obtain ⟨u, huU, hsu⟩ := isPredenseBelow_iff.mp (hq_pre (k + 1)) s (hsr.trans hrq)
    obtain ⟨γ, hγδ, hu_succ⟩ := Set.mem_iUnion₂.mp huU
    obtain ⟨ξ, _, hu_k, hu_pre⟩ := hη_step k γ u hu_succ
    have hβ_le_ξ : omegaOneEquiv.symm β ≤ ξ := by
      by_contra hlt
      exact hs_inc u (Set.mem_iUnion₂.mpr ⟨ξ, lt_of_not_ge hlt, hu_k⟩) hsu
    obtain ⟨w, hws, hwu⟩ := compat_iff.mp hsu
    obtain ⟨t, htU, hwt⟩ := isPredenseBelow_iff.mp (hu_pre (omegaOneEquiv.symm β) hβ_le_ξ) w hwu
    obtain ⟨ζ, hζγ, htA⟩ := Set.mem_iUnion₂.mp htU
    exact ⟨t, Set.mem_iUnion₂.mpr ⟨ζ, omegaOneEquiv.lt_iff_lt.mpr (hζγ.trans hγδ), htA⟩,
      hwt.of_le_left (hws.trans hsr)⟩
  · suffices hpC : p ∈ C lam by
      exact isDenseBelow_iff.mpr fun r hrp ↦
        ⟨r, le_rfl, fun β hβ ↦ (hpC β hβ).mono_cond hrp⟩
    intro β hβlam
    refine isPredenseBelow_iff.mpr fun r hrp ↦ ?_
    obtain ⟨s, hsr, hsU⟩ := isDenseBelow_iff.mp
      (hdense (succO₁ β) (succO₁_lt_of_isSuccLimit hlam_lim hβlam)) r hrp
    obtain ⟨γ, ⟨hβγ, hγlam⟩, hsC⟩ := Set.mem_iUnion₂.mp hsU
    have hβltγ : β < γ := (lt_succO₁ β).trans_le hβγ
    obtain ⟨t, htU, hst⟩ := isPredenseBelow_iff.mp (hsC β hβltγ) s le_rfl
    obtain ⟨ξ, hξγ, htA⟩ := Set.mem_iUnion₂.mp htU
    exact ⟨t, Set.mem_iUnion₂.mpr ⟨ξ, hξγ.trans hγlam, htA⟩, hst.of_le_left hsr⟩

private lemma exists_surjection_from_aleph_one {α : Type u} [Nonempty α]
    (hcard : #α ≤ Cardinal.aleph 1) : ∃ f : Ω₁.{u} → α, Function.Surjective f := by
  classical
  have hle : #α ≤ #Ω₁.{u} := hcard.trans_eq (Cardinal.mk_ord_toType _).symm
  obtain ⟨g⟩ := (Cardinal.le_def α Ω₁.{u}).mp hle
  exact ⟨Function.invFun g, (Function.leftInverse_invFun g.injective).surjective⟩

end StationarySemiproperHelpers

/-! ### Main theorems: `SPFA → (PreservesStationaryOmegaOne P → IsSemiproper P)` and `SPFA → MM` -/

/-- Under the Semiproper Forcing Axiom `SPFA`, every forcing preorder `P` preserving stationary
subsets of `ω₁` is semiproper (Foreman–Magidor–Shelah 1988; Shelah 1987). -/
theorem SemiproperForcingAxiom.isSemiproper_of_preservesStationaryOmegaOne
    (hspfa : SemiproperForcingAxiom.{u}) {P : Type u} [Preorder P]
    [hP : PreservesStationaryOmegaOne P] : IsSemiproper P := by
  classical
  refine isSemiproper_iff P |>.mpr fun I A hA ↦ ?_
  let X : Type u := I ⊕ P ⊕ Ω₁.{u}
  let inI : I → X := Sum.inl
  let inP : P → X := fun p ↦ Sum.inr (Sum.inl p)
  let inΩ : Ω₁.{u} → X := fun α ↦ Sum.inr (Sum.inr α)
  have hinI_inj : Function.Injective inI := Sum.inl_injective
  have hinΩ_inj : Function.Injective inΩ := Sum.inr_injective.comp Sum.inr_injective
  let Bad : Set (Set.CountableSubset X) :=
    {Z | ∃ p : P, inP p ∈ Z ∧ ¬ ∃ q ≤ p, ∀ i : I, inI i ∈ Z →
      IsPredenseBelow q (⋃ (α : Ω₁.{u}) (_ : inΩ α ∈ Z), A i α)}
  by_cases hBad : Set.CountableSubset.IsStationary Bad
  · exfalso
    let reg : Set.CountableSubset X → X := fun Z ↦
      if h : Z ∈ Bad then inP (Classical.choose h) else inΩ (omegaOneEquiv.symm zeroO₁)
    have hreg : Set.CountableSubset.IsChoiceRegressiveOn reg Bad := fun Z hZ ↦ by
      simp only [reg, hZ, ↓reduceDIte]
      exact (Classical.choose_spec hZ).1
    obtain ⟨x₀, hS_bad⟩ :=
      Set.CountableSubset.exists_isStationary_fiber_of_isChoiceRegressiveOn hBad hreg
    obtain ⟨Z₀, hZ₀_bad, hZ₀_eq⟩ := hS_bad.nonempty
    let p₀ : P := Classical.choose hZ₀_bad
    have hx₀_eq : x₀ = inP p₀ := by
      rw [← hZ₀_eq]
      simp [reg, hZ₀_bad, p₀]
    have hS_prop : ∀ Z ∈ {Z ∈ Bad | reg Z = x₀},
        inP p₀ ∈ Z ∧ ¬ ∃ q ≤ p₀, ∀ i : I, inI i ∈ Z →
          IsPredenseBelow q (⋃ (α : Ω₁.{u}) (_ : inΩ α ∈ Z), A i α) := by
      rintro Z ⟨hZbad, hZeq⟩
      have hp_eq : Classical.choose hZbad = p₀ := by
        have h : inP (Classical.choose hZbad) = inP p₀ := by
          rw [← hx₀_eq, ← hZeq]
          simp [reg, hZbad]
        exact Sum.inl.inj (Sum.inr.inj h)
      have hspec := Classical.choose_spec hZbad
      rwa [hp_eq] at hspec
    obtain ⟨W, hW_card, hW_emb, hS_W⟩ := hspfa.weakReflection inΩ hinΩ_inj hS_bad
    let I_W : Set I := {i : I | inI i ∈ W}
    by_cases hIW_empty : I_W = ∅
    · obtain ⟨Z, hZW⟩ := hS_W.nonempty
      have hbadZ := (hS_prop _ hZW).2
      refine hbadZ ⟨p₀, le_rfl, fun i hiZ ↦ ?_⟩
      obtain ⟨w, _, hw⟩ := Set.CountableSubset.mem_map_iff.mp hiZ
      have hiW : i ∈ I_W := by change inI i ∈ W; rw [← hw]; exact w.property
      rw [hIW_empty] at hiW
      exact False.elim hiW
    · have hIW_ne : Nonempty I_W := (Set.ne_empty_iff_nonempty.mp hIW_empty).to_subtype
      have hW_ne : Nonempty W := ⟨⟨inΩ (omegaOneEquiv.symm zeroO₁), hW_emb _⟩⟩
      have hp₀W : inP p₀ ∈ W := by
        obtain ⟨Z, hZW⟩ := hS_W.nonempty
        obtain ⟨w, _, hw⟩ := Set.CountableSubset.mem_map_iff.mp (hS_prop _ hZW).1
        exact hw ▸ w.property
      have hIW_card : #I_W ≤ Cardinal.aleph 1 := by
        have hinj : Function.Injective (fun i : I_W ↦ (⟨inI i.val, i.property⟩ : W)) :=
          fun _ _ h ↦ Subtype.ext (hinI_inj (congrArg Subtype.val h))
        exact (Cardinal.mk_le_of_injective hinj).trans hW_card
      obtain ⟨enumI, henumI_surj⟩ := exists_surjection_from_aleph_one hIW_card
      obtain ⟨enumW, henumW_surj⟩ := exists_surjection_from_aleph_one hW_card
      let Wfilt : O₁.{u} → Set.CountableSubset W := fun δ ↦
        Set.CountableSubset.singleton ⟨inP p₀, hp₀W⟩ ⊔
          ⟨enumW '' {β : Ω₁.{u} | omegaOneEquiv β < δ},
            ((countable_IioO₁ δ).preimage omegaOneEquiv.injective).image enumW⟩
      have hWfilt_mono : Monotone Wfilt := fun δ₁ δ₂ hle w hw ↦ by
        rcases Set.CountableSubset.mem_sup_iff.mp hw with hL | ⟨β, hβ, rfl⟩
        · exact Set.CountableSubset.mem_sup_iff.mpr (Or.inl hL)
        · exact Set.CountableSubset.mem_sup_iff.mpr (Or.inr ⟨β, lt_of_lt_of_le hβ hle, rfl⟩)
      have hWfilt_lim : ∀ (δ : O₁.{u}), Order.IsSuccLimit δ.val → ∀ w : W,
          w ∈ Wfilt δ ↔ ∃ α < δ, w ∈ Wfilt α := fun δ hlim w ↦ by
        constructor
        · intro hw
          rcases Set.CountableSubset.mem_sup_iff.mp hw with hL | ⟨β, hβ, rfl⟩
          · exact ⟨zeroO₁, zeroO₁_lt_of_isSuccLimit hlim,
              Set.CountableSubset.mem_sup_iff.mpr (Or.inl hL)⟩
          · exact ⟨succO₁ (omegaOneEquiv β), succO₁_lt_of_isSuccLimit hlim hβ,
              Set.CountableSubset.mem_sup_iff.mpr (Or.inr ⟨β, lt_succO₁ _, rfl⟩)⟩
        · rintro ⟨α, hαδ, hw⟩
          exact hWfilt_mono hαδ.le hw
      let C_sync : Set O₁.{u} :=
        {δ : O₁.{u} | Order.IsSuccLimit δ.val ∧
          (∀ α : Ω₁.{u}, inΩ α ∈ (Wfilt δ).map Subtype.val ↔ omegaOneEquiv α < δ) ∧
          (∀ i : I, inI i ∈ (Wfilt δ).map Subtype.val ↔
            ∃ β : O₁.{u}, β < δ ∧ (enumI (omegaOneEquiv.symm β)).val = i)}
      have hC_sync_club : IsClub C_sync := by
        refine ⟨dirSupClosed_iff_of_linearOrder.mpr fun t ht htne δ hδ ↦ ?_, fun α₀ ↦ ?_⟩
        · by_cases hδt : δ ∈ t
          · exact ht hδt
          · have hlim : Order.IsSuccLimit δ.val := isSuccLimit_of_isLUB_notMem htne hδ hδt
            refine ⟨hlim, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩,
              fun i ↦ ⟨fun hi ↦ ?_, fun ⟨β, hβδ, hβi⟩ ↦ ?_⟩⟩
            · obtain ⟨w, hwδ, hEq⟩ := Set.CountableSubset.mem_map_iff.mp hα
              obtain ⟨η, hηδ, hwη⟩ := (hWfilt_lim δ hlim w).mp hwδ
              have hnot_ub : ¬ η ∈ upperBounds t := fun hub ↦ hηδ.not_ge (hδ.2 hub)
              rw [mem_upperBounds] at hnot_ub
              push Not at hnot_ub
              obtain ⟨x, hxt, hηx⟩ := hnot_ub
              have hx_mem : inΩ α ∈ (Wfilt x).map Subtype.val :=
                Set.CountableSubset.mem_map_iff.mpr ⟨w, hWfilt_mono hηx.le hwη, hEq⟩
              exact ((ht hxt).2.1 α).mp hx_mem |>.trans_le (hδ.1 hxt)
            · have hnot_ub : ¬ omegaOneEquiv α ∈ upperBounds t := fun hub ↦ hα.not_ge (hδ.2 hub)
              rw [mem_upperBounds] at hnot_ub
              push Not at hnot_ub
              obtain ⟨x, hxt, hαx⟩ := hnot_ub
              exact Set.CountableSubset.map_mono Subtype.val (hWfilt_mono (hδ.1 hxt))
                (((ht hxt).2.1 α).mpr hαx)
            · obtain ⟨w, hwδ, hEq⟩ := Set.CountableSubset.mem_map_iff.mp hi
              obtain ⟨η, hηδ, hwη⟩ := (hWfilt_lim δ hlim w).mp hwδ
              have hnot_ub : ¬ η ∈ upperBounds t := fun hub ↦ hηδ.not_ge (hδ.2 hub)
              rw [mem_upperBounds] at hnot_ub
              push Not at hnot_ub
              obtain ⟨x, hxt, hηx⟩ := hnot_ub
              have hx_mem : inI i ∈ (Wfilt x).map Subtype.val :=
                Set.CountableSubset.mem_map_iff.mpr ⟨w, hWfilt_mono hηx.le hwη, hEq⟩
              obtain ⟨β, hβx, hβi⟩ := ((ht hxt).2.2 i).mp hx_mem
              exact ⟨β, hβx.trans_le (hδ.1 hxt), hβi⟩
            · have hnot_ub : ¬ β ∈ upperBounds t := fun hub ↦ hβδ.not_ge (hδ.2 hub)
              rw [mem_upperBounds] at hnot_ub
              push Not at hnot_ub
              obtain ⟨x, hxt, hβx⟩ := hnot_ub
              exact Set.CountableSubset.map_mono Subtype.val (hWfilt_mono (hδ.1 hxt))
                (((ht hxt).2.2 i).mpr ⟨β, hβx, hβi⟩)
        · choose idxW hidxW using fun w : W ↦ henumW_surj w
          choose idxI hidxI using fun i : I_W ↦ henumI_surj i
          have hstep : ∀ γ : O₁.{u}, ∃ γ' : O₁.{u}, γ < γ' ∧
              (∀ α : Ω₁.{u}, inΩ α ∈ (Wfilt γ).map Subtype.val → omegaOneEquiv α < γ') ∧
              (∀ α : Ω₁.{u}, omegaOneEquiv α ≤ γ → inΩ α ∈ (Wfilt γ').map Subtype.val) ∧
              (∀ i : I, inI i ∈ (Wfilt γ).map Subtype.val →
                ∃ β : O₁.{u}, β < γ' ∧ (enumI (omegaOneEquiv.symm β)).val = i) ∧
              (∀ β : O₁.{u}, β ≤ γ →
                inI (enumI (omegaOneEquiv.symm β)).val ∈ (Wfilt γ').map Subtype.val) := fun γ ↦ by
            have h1_cnt : {α : O₁.{u} | inΩ (omegaOneEquiv.symm α) ∈
                (Wfilt γ).map Subtype.val}.Countable :=
              ((Wfilt γ).map Subtype.val).countable'.preimage
                (hinΩ_inj.comp omegaOneEquiv.symm.injective)
            obtain ⟨b₁, hb₁⟩ := exists_upperBound_countableO₁ h1_cnt
            let f₂ : O₁.{u} → O₁.{u} := fun α ↦
              omegaOneEquiv (idxW ⟨inΩ (omegaOneEquiv.symm α), hW_emb _⟩)
            obtain ⟨b₂, hb₂⟩ := exists_upperBound_countableO₁ ((countable_IicO₁ γ).image f₂)
            let Iγ : Set I_W := {i : I_W | inI i.val ∈ (Wfilt γ).map Subtype.val}
            have hIγ_cnt : Iγ.Countable :=
              ((Wfilt γ).map Subtype.val).countable'.preimage fun _ _ h ↦ Subtype.ext (hinI_inj h)
            obtain ⟨b₃, hb₃⟩ := exists_upperBound_countableO₁
              (hIγ_cnt.image fun i : I_W ↦ omegaOneEquiv (idxI i))
            let f₄ : O₁.{u} → O₁.{u} := fun β ↦
              omegaOneEquiv (idxW ⟨inI (enumI (omegaOneEquiv.symm β)).val,
                (enumI (omegaOneEquiv.symm β)).property⟩)
            obtain ⟨b₄, hb₄⟩ := exists_upperBound_countableO₁ ((countable_IicO₁ γ).image f₄)
            let γ' : O₁.{u} := max (succO₁ γ) (max (max b₁ b₂) (max b₃ b₄))
            refine ⟨γ', (lt_succO₁ γ).trans_le (le_max_left _ _),
              fun α hα ↦ ?_, fun α hα ↦ ?_, fun i hi ↦ ?_, fun β hβ ↦ ?_⟩
            · have hα' : omegaOneEquiv α ∈
                  {a : O₁.{u} | inΩ (omegaOneEquiv.symm a) ∈ (Wfilt γ).map Subtype.val} := by
                simpa using hα
              exact (hb₁ _ hα').trans_le
                (((le_max_left _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
            · let w : W := ⟨inΩ α, hW_emb α⟩
              have hlt : omegaOneEquiv (idxW w) < γ' := by
                have hmem : omegaOneEquiv (idxW w) ∈ f₂ '' Set.Iic γ :=
                  ⟨omegaOneEquiv α, hα, by simp [f₂, w]⟩
                exact (hb₂ _ hmem).trans_le
                  (((le_max_right _ _).trans (le_max_left _ _)).trans (le_max_right _ _))
              exact Set.CountableSubset.mem_map_iff.mpr
                ⟨w, Set.CountableSubset.mem_sup_iff.mpr (Or.inr ⟨idxW w, hlt, hidxW w⟩), rfl⟩
            · obtain ⟨w, _, hw⟩ := Set.CountableSubset.mem_map_iff.mp hi
              have hiW : i ∈ I_W := by change inI i ∈ W; rw [← hw]; exact w.property
              let iw : I_W := ⟨i, hiW⟩
              have hlt : omegaOneEquiv (idxI iw) < γ' :=
                (hb₃ _ ⟨iw, hi, rfl⟩).trans_le
                  (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              refine ⟨omegaOneEquiv (idxI iw), hlt, ?_⟩
              simp only [omegaOneEquiv.symm_apply_apply]
              exact congrArg Subtype.val (hidxI iw)
            · let w : W := ⟨inI (enumI (omegaOneEquiv.symm β)).val,
                (enumI (omegaOneEquiv.symm β)).property⟩
              have hlt : omegaOneEquiv (idxW w) < γ' :=
                (hb₄ _ ⟨β, hβ, rfl⟩).trans_le
                  (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
              exact Set.CountableSubset.mem_map_iff.mpr
                ⟨w, Set.CountableSubset.mem_sup_iff.mpr (Or.inr ⟨idxW w, hlt, hidxW w⟩), rfl⟩
          choose stepFn hstep_lt hstep₁ hstep₂ hstep₃ hstep₄ using hstep
          let seq : ℕ → O₁.{u} := Nat.rec α₀ fun _ cur ↦ stepFn cur
          have hseq_strict : StrictMono seq := strictMono_nat_of_lt_succ fun n ↦ hstep_lt (seq n)
          let δ : O₁.{u} := iSupO₁ seq
          have hδ_lim : Order.IsSuccLimit δ.val := isSuccLimit_iSupO₁_of_strictMono hseq_strict
          refine ⟨δ, ⟨hδ_lim, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ ?_⟩,
            fun i ↦ ⟨fun hi ↦ ?_, fun ⟨β, hβδ, hβi⟩ ↦ ?_⟩⟩, le_iSupO₁ seq 0⟩
          · obtain ⟨w, hwδ, hEq⟩ := Set.CountableSubset.mem_map_iff.mp hα
            obtain ⟨η, hηδ, hwη⟩ := (hWfilt_lim δ hδ_lim w).mp hwδ
            obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupO₁ hηδ
            have hmem_n : inΩ α ∈ (Wfilt (seq n)).map Subtype.val :=
              Set.CountableSubset.mem_map_iff.mpr ⟨w, hWfilt_mono hn.le hwη, hEq⟩
            exact (hstep₁ (seq n) α hmem_n).trans_le (le_iSupO₁ seq (n + 1))
          · obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupO₁ hα
            exact Set.CountableSubset.map_mono Subtype.val (hWfilt_mono (le_iSupO₁ seq (n + 1)))
              (hstep₂ (seq n) α hn.le)
          · obtain ⟨w, hwδ, hEq⟩ := Set.CountableSubset.mem_map_iff.mp hi
            obtain ⟨η, hηδ, hwη⟩ := (hWfilt_lim δ hδ_lim w).mp hwδ
            obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupO₁ hηδ
            have hmem_n : inI i ∈ (Wfilt (seq n)).map Subtype.val :=
              Set.CountableSubset.mem_map_iff.mpr ⟨w, hWfilt_mono hn.le hwη, hEq⟩
            obtain ⟨β, hβn, hβi⟩ := hstep₃ (seq n) i hmem_n
            exact ⟨β, hβn.trans_le (le_iSupO₁ seq (n + 1)), hβi⟩
          · obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupO₁ hβδ
            exact hβi ▸ Set.CountableSubset.map_mono Subtype.val
              (hWfilt_mono (le_iSupO₁ seq (n + 1))) (hstep₄ (seq n) β hn.le)
      let T : Set O₁.{u} := {δ ∈ C_sync | (Wfilt δ).map Subtype.val ∈ {Z ∈ Bad | reg Z = x₀}}
      have hT_stat : IsStationary T := by
        intro D hD_club
        obtain ⟨D', hD'_sub, hD'_club⟩ := Order.mem_clubFilter_iff.mp
          (Filter.inter_mem (hC_sync_club.mem_clubFilter (hα := cof_O₁_ne_aleph0))
            (hD_club.mem_clubFilter (hα := cof_O₁_ne_aleph0)))
        let 𝒞_D : Set (Set.CountableSubset W) := {Z | ∃ δ ∈ D', Z = Wfilt δ}
        have h𝒞_D_club : Set.CountableSubset.IsClub 𝒞_D := by
          refine ⟨fun f hf_mono hf_mem ↦ ?_, fun Z₀ ↦ ?_⟩
          · choose δseq hδ_mem hδ_eq using hf_mem
            have hδ_mono : Monotone δseq := fun m n hmn ↦ by
              by_contra hlt
              have hlt' : δseq n < δseq m := lt_of_not_ge hlt
              have hm_sync : δseq m ∈ C_sync := (hD'_sub (hδ_mem m)).1
              have hn_sync : δseq n ∈ C_sync := (hD'_sub (hδ_mem n)).1
              have hmem_m : inΩ (omegaOneEquiv.symm (δseq n)) ∈
                  (Wfilt (δseq m)).map Subtype.val := by
                rw [hm_sync.2.1]; simpa using hlt'
              have hmem_n : inΩ (omegaOneEquiv.symm (δseq n)) ∈
                  (Wfilt (δseq n)).map Subtype.val := by
                have hle : Wfilt (δseq m) ≤ Wfilt (δseq n) := by
                  rw [← hδ_eq m, ← hδ_eq n]; exact hf_mono hmn
                exact Set.CountableSubset.map_mono Subtype.val hle hmem_m
              have h := (hn_sync.2.1 (omegaOneEquiv.symm (δseq n))).mp hmem_n
              simp at h
            let δsup : O₁.{u} := iSupO₁ δseq
            have hδsup_mem : δsup ∈ D' :=
              (dirSupClosed_iff_of_linearOrder.mp hD'_club.dirSupClosed)
                (by rintro _ ⟨n, rfl⟩; exact hδ_mem n)
                (Set.range_nonempty δseq) (isLUB_range_iSupO₁ δseq)
            refine ⟨δsup, hδsup_mem, ?_⟩
            ext w
            rw [Set.CountableSubset.mem_omegaSup_iff]
            constructor
            · rintro ⟨n, hwn⟩
              rw [hδ_eq n] at hwn
              exact hWfilt_mono (le_iSupO₁ δseq n) hwn
            · intro hw
              by_cases hreach : ∃ n, δseq n = δsup
              · obtain ⟨n, hn⟩ := hreach
                exact ⟨n, by rw [hδ_eq n, hn]; exact hw⟩
              · have hlim_sup : Order.IsSuccLimit δsup.val := (hD'_sub hδsup_mem).1.1
                obtain ⟨α, hαsup, hwα⟩ := (hWfilt_lim δsup hlim_sup w).mp hw
                obtain ⟨n, hn⟩ := exists_lt_of_lt_iSupO₁ hαsup
                exact ⟨n, by rw [hδ_eq n]; exact hWfilt_mono hn.le hwα⟩
          · choose idxW hidxW using fun w : W ↦ henumW_surj w
            have hcnt : ((fun w : W ↦ omegaOneEquiv (idxW w)) '' (Z₀ : Set W)).Countable :=
              Z₀.countable'.image _
            obtain ⟨γ, hγ⟩ := exists_upperBound_countableO₁ hcnt
            obtain ⟨δ, hδD', hγδ⟩ := hD'_club.isCofinal γ
            refine ⟨Wfilt δ, ⟨δ, hδD', rfl⟩, fun w hw ↦ ?_⟩
            have hlt : omegaOneEquiv (idxW w) < δ := (hγ _ ⟨w, hw, rfl⟩).trans_le hγδ
            exact Set.CountableSubset.mem_sup_iff.mpr (Or.inr ⟨idxW w, hlt, hidxW w⟩)
        obtain ⟨Z, hZS, δ, hδD', rfl⟩ := hS_W 𝒞_D h𝒞_D_club
        exact ⟨δ, ⟨(hD'_sub hδD').1, hZS⟩, (hD'_sub hδD').2⟩
      let A_W : Ω₁.{u} → Ω₁.{u} → Set P := fun β ↦ A (enumI β).val
      have hC_club := isForcingClubName_closure A_W fun β ↦ hA (enumI β).val
      obtain ⟨q, hqp₀, δ, ⟨hδ_sync, hδ_bad⟩, hqC⟩ :=
        hP.preserves_stationary T hT_stat _ hC_club p₀
      refine (hS_prop _ hδ_bad).2 ⟨q, hqp₀, fun i hiZ ↦ ?_⟩
      obtain ⟨β, hβδ, hβi⟩ := (hδ_sync.2.2 i).mp hiZ
      have hpre := hqC β hβδ
      have hEq : (⋃ (ξ : Ω₁.{u}) (_ : omegaOneEquiv ξ < δ),
            A_W (omegaOneEquiv.symm β) ξ) =
          (⋃ (α : Ω₁.{u}) (_ : inΩ α ∈ (Wfilt δ).map Subtype.val), A i α) := by
        ext r
        simp only [Set.mem_iUnion, exists_prop, A_W, hβi, hδ_sync.2.1]
      exact hEq ▸ hpre
  · obtain ⟨𝒞, h𝒞_club, h𝒞_disj⟩ := Set.CountableSubset.not_isStationary_iff.mp hBad
    refine ⟨𝒞, h𝒞_club, fun Z hZ𝒞 p hpZ ↦ ?_⟩
    by_contra hno
    exact Set.disjoint_left.mp h𝒞_disj ⟨p, hpZ, hno⟩ hZ𝒞

/-- **Foreman–Magidor–Shelah / Shelah Equivalence `SPFA → MM`**
(Foreman–Magidor–Shelah 1988; Shelah 1987): in ZFC, the Semiproper Forcing Axiom `SPFA` implies
Martin's Maximum `MM`. -/
theorem SemiproperForcingAxiom.martinsMaximum (hspfa : SemiproperForcingAxiom.{u}) :
    MartinsMaximum.{u} :=
  martinsMaximum_iff.mpr fun P _ _ _ 𝒟 hdense hcard ↦ by
    have hsemi : IsSemiproper P := hspfa.isSemiproper_of_preservesStationaryOmegaOne
    exact semiproperForcingAxiom_iff.mp hspfa P 𝒟 hdense hcard

end Forcing
