module

public import PaperLib.SetTheory.IteratedProperForcing.Supercompact

/-!
# Relativized Supercompact Cardinals Inside a Transitive Class

Relativized supercompactness predicate `ZFClass.IsModelSupercompact` (under standard Lean axioms)
inside a
transitive class `M`, together with its sharpness refutation at $\omega$
(`ZFClass.not_isModelSupercompact_omega0`) and exact ambient-universe equivalence
`ZFClass.isModelSupercompact_univ_iff` with `Cardinal.IsSupercompact` from
`PaperLib.SetTheory.IteratedProperForcing.Supercompact`.

## Main declarations

- `ZFClass.IsModelSupercompact`, `ZFClass.isModelSupercompact_def`,
  `ZFClass.isModelSupercompact_iff`.
- `ZFClass.not_isModelSupercompact_omega0`: sharpness refutation at $\omega$ (in Lean with standard
  axioms).
- `ZFClass.isModelSupercompact_univ_iff`: exact ambient-universe equivalence
  `IsModelSupercompact Set.univ κ.ord ↔ κ.IsSupercompact`.
-/

@[expose] public section

universe u

open scoped Cardinal Ordinal
open Cardinal Ordinal

namespace ZFClass

/-! ### Relativized Supercompactness and Ambient-Universe Bridge -/

section ModelSupercompact

/-- Relativized supercompactness inside a transitive class `M`: $\omega < \kappa$, $\kappa$ is an
$M$-cardinal, and for every $M$-cardinal $\lambda \ge \kappa$, `M` contains a set `Psub` encoding
$\mathcal{P}_\kappa(\lambda)^M$ together with a $\kappa$-complete fine normal ultrafilter
`U ∈ M` on `Psub` (with `< κ`-completeness and normality quantified over `M`-functions into `U`). -/
def IsModelSupercompact (M : ZFClass.{u}) (κ : Ordinal.{u}) : Prop :=
  Ordinal.omega0 < κ ∧ M.IsInnerModelCardinal κ ∧
  ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
    ∃ Psub ∈ M,
      (∀ x, x ∈ Psub ↔
        x ∈ M ∧ x ⊆ lam.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f) ∧
      ∃ U ∈ M,
        (∀ A ∈ U, A ⊆ Psub) ∧
        Psub ∈ U ∧
        (∅ : ZFSet.{u}) ∉ U ∧
        (∀ A ∈ M, A ⊆ Psub → A ∈ U ∨ (Psub \ A) ∈ U) ∧
        (∀ A ∈ U, ∀ B ∈ M, A ⊆ B → B ⊆ Psub → B ∈ U) ∧
        (∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
          Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U) ∧
        (∀ β < lam, Psub.sep (fun x ↦ β.toZFSet ∈ x) ∈ U) ∧
        (∀ F ∈ M, ZFSet.IsFunc lam.toZFSet U F →
          Psub.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
            ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) ∈ U)

theorem isModelSupercompact_def (M : ZFClass.{u}) (κ : Ordinal.{u}) :
    M.IsModelSupercompact κ =
      (Ordinal.omega0 < κ ∧ M.IsInnerModelCardinal κ ∧
        ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
          ∃ Psub ∈ M,
            (∀ x, x ∈ Psub ↔
              x ∈ M ∧ x ⊆ lam.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f) ∧
            ∃ U ∈ M,
              (∀ A ∈ U, A ⊆ Psub) ∧
              Psub ∈ U ∧
              (∅ : ZFSet.{u}) ∉ U ∧
              (∀ A ∈ M, A ⊆ Psub → A ∈ U ∨ (Psub \ A) ∈ U) ∧
              (∀ A ∈ U, ∀ B ∈ M, A ⊆ B → B ⊆ Psub → B ∈ U) ∧
              (∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
                Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U) ∧
              (∀ β < lam, Psub.sep (fun x ↦ β.toZFSet ∈ x) ∈ U) ∧
              (∀ F ∈ M, ZFSet.IsFunc lam.toZFSet U F →
                Psub.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
                  ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) ∈ U)) := rfl

@[grind =]
theorem isModelSupercompact_iff {M : ZFClass.{u}} {κ : Ordinal.{u}} :
    M.IsModelSupercompact κ ↔
      Ordinal.omega0 < κ ∧ M.IsInnerModelCardinal κ ∧
        ∀ lam : Ordinal.{u}, κ ≤ lam → M.IsInnerModelCardinal lam →
          ∃ Psub ∈ M,
            (∀ x, x ∈ Psub ↔
              x ∈ M ∧ x ⊆ lam.toZFSet ∧ ∃ α < κ, ∃ f ∈ M, ZFSet.IsZFInjection x α.toZFSet f) ∧
            ∃ U ∈ M,
              (∀ A ∈ U, A ⊆ Psub) ∧
              Psub ∈ U ∧
              (∅ : ZFSet.{u}) ∉ U ∧
              (∀ A ∈ M, A ⊆ Psub → A ∈ U ∨ (Psub \ A) ∈ U) ∧
              (∀ A ∈ U, ∀ B ∈ M, A ⊆ B → B ⊆ Psub → B ∈ U) ∧
              (∀ α < κ, ∀ F ∈ M, ZFSet.IsFunc α.toZFSet U F →
                Psub.sep (fun x ↦ ∀ ξ < α, ∀ A, ZFSet.pair ξ.toZFSet A ∈ F → x ∈ A) ∈ U) ∧
              (∀ β < lam, Psub.sep (fun x ↦ β.toZFSet ∈ x) ∈ U) ∧
              (∀ F ∈ M, ZFSet.IsFunc lam.toZFSet U F →
                Psub.sep (fun x ↦ ∀ β < lam, β.toZFSet ∈ x →
                  ∀ A, ZFSet.pair β.toZFSet A ∈ F → x ∈ A) ∈ U) := Iff.rfl

/-- Sharpness witness: $\omega$ is never supercompact in any class `M`. -/
theorem not_isModelSupercompact_omega0 (M : ZFClass.{u}) :
    ¬ M.IsModelSupercompact Ordinal.omega0 :=
  fun h ↦ lt_irrefl _ h.1

private noncomputable def toOrd {o : Ordinal.{u}} (x : o.ToType) : Ordinal.{u} :=
  ((Ordinal.ToType.mk (o := o)).symm x).val

private noncomputable abbrev mkOrd {o : Ordinal.{u}} (a : Ordinal.{u}) (ha : a < o) : o.ToType :=
  Ordinal.ToType.mk ⟨a, ha⟩

private lemma toOrd_lt {o : Ordinal.{u}} (x : o.ToType) : toOrd x < o :=
  ((Ordinal.ToType.mk (o := o)).symm x).property

@[simp]
private lemma toOrd_mk {o a : Ordinal.{u}} (ha : a < o) : toOrd (mkOrd a ha) = a := by
  simp [toOrd]

private lemma toOrd_injective {o : Ordinal.{u}} : Function.Injective (toOrd (o := o)) :=
  fun _ _ h ↦ (Ordinal.ToType.mk (o := o)).symm.injective (Subtype.ext h)

private noncomputable def smallSubsetsOfZFSet {κ μ : Cardinal.{u}} {Psub : ZFSet.{u}}
    (hPsub : ∀ x, x ∈ Psub ↔
      x ∈ (Set.univ : ZFClass.{u}) ∧ x ⊆ μ.ord.toZFSet ∧
        ∃ α < κ.ord, ∃ f ∈ (Set.univ : ZFClass.{u}), ZFSet.IsZFInjection x α.toZFSet f)
    (x : ZFSet.{u}) (hx : x ∈ Psub) : Cardinal.SmallSubsets κ μ :=
  ⟨{a : μ.ord.ToType | (toOrd a).toZFSet ∈ x}, by
    obtain ⟨_, _, α, hα, f, _, hf⟩ := (hPsub x).mp hx
    have hcard_le := ZFSet.card_le_of_isZFInjection hf
    rw [Ordinal.card_toZFSet] at hcard_le
    have hαlt : α.card < κ := Cardinal.lt_ord.mp hα
    have hsub_le : #{a : μ.ord.ToType | (toOrd a).toZFSet ∈ x} ≤ x.card := by
      rw [← Cardinal.lift_le.{u + 1}, ← ZFSet.cardinalMk_coe_sort]
      refine Cardinal.mk_le_of_injective
        (f := fun a : ULift.{u + 1} {a : μ.ord.ToType | (toOrd a).toZFSet ∈ x} ↦
          ⟨(toOrd a.down.val).toZFSet, a.down.property⟩) fun a b hab ↦ ?_
      have hord : toOrd a.down.val = toOrd b.down.val :=
        Ordinal.toZFSet_injective (congrArg Subtype.val hab)
      exact ULift.ext (Subtype.ext (toOrd_injective hord))
    exact (hsub_le.trans hcard_le).trans_lt hαlt⟩

private lemma ofOrdinalSub_mem_Psub {κ μ : Cardinal.{u}} {Psub : ZFSet.{u}}
    (hPsub : ∀ x, x ∈ Psub ↔
      x ∈ (Set.univ : ZFClass.{u}) ∧ x ⊆ μ.ord.toZFSet ∧
        ∃ α < κ.ord, ∃ f ∈ (Set.univ : ZFClass.{u}), ZFSet.IsZFInjection x α.toZFSet f)
    (s : Cardinal.SmallSubsets κ μ) :
    ZFSet.ofOrdinalSub μ.ord s.val ∈ Psub := by
  classical
  refine (hPsub _).mpr ⟨trivial, ZFSet.ofOrdinalSub_subset μ.ord s.val,
    (#s.val).ord, Cardinal.ord_lt_ord.mpr s.property, ?_⟩
  have hmk : Cardinal.mk (ZFSet.ofOrdinalSub μ.ord s.val) ≤
      Cardinal.mk (ULift.{u + 1} (#s.val).ord.ToType) := by
    rw [Cardinal.mk_uLift, Cardinal.mk_toType, Cardinal.card_ord]
    have hle1 : Cardinal.mk (ZFSet.ofOrdinalSub μ.ord s.val) ≤
        Cardinal.mk (ULift.{u + 1} s.val) := by
      refine Cardinal.mk_le_of_injective
        (f := fun z : ZFSet.ofOrdinalSub μ.ord s.val ↦
          let hex := ZFSet.mem_ofOrdinalSub_iff.mp z.property
          ULift.up ⟨Classical.choose hex, (Classical.choose_spec hex).1⟩) fun a b hab ↦ ?_
      have ha := Classical.choose_spec (ZFSet.mem_ofOrdinalSub_iff.mp a.property)
      have hb := Classical.choose_spec (ZFSet.mem_ofOrdinalSub_iff.mp b.property)
      have hch : Classical.choose (ZFSet.mem_ofOrdinalSub_iff.mp a.property) =
          Classical.choose (ZFSet.mem_ofOrdinalSub_iff.mp b.property) :=
        congrArg (fun w ↦ w.down.val) hab
      exact Subtype.ext (ha.2.trans (hch ▸ hb.2.symm))
    simpa [Cardinal.mk_uLift] using hle1
  obtain ⟨g⟩ := (Cardinal.le_def _ _).mp hmk
  let f : ZFSet.{u} :=
    ((ZFSet.ofOrdinalSub μ.ord s.val).prod (#s.val).ord.toZFSet).sep fun p ↦
      ∃ a : ZFSet.ofOrdinalSub μ.ord s.val,
        p = ZFSet.pair a.val (toOrd (g a).down).toZFSet
  refine ⟨f, trivial, ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩, ?_⟩
  · refine ⟨(toOrd (g ⟨a, ha⟩).down).toZFSet, ZFSet.mem_sep.mpr ⟨?_, ⟨a, ha⟩, rfl⟩,
      fun b hb ↦ ?_⟩
    · exact ZFSet.pair_mem_prod.mpr ⟨ha, Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _)⟩
    · obtain ⟨_, a', ha'⟩ := ZFSet.mem_sep.mp hb
      obtain ⟨rfl, rfl⟩ := ZFSet.pair_inj.mp ha'
      rfl
  · intro a₁ _ a₂ _ b h₁ h₂
    obtain ⟨_, a₁', ha₁'⟩ := ZFSet.mem_sep.mp h₁
    obtain ⟨_, a₂', ha₂'⟩ := ZFSet.mem_sep.mp h₂
    obtain ⟨rfl, hb₁⟩ := ZFSet.pair_inj.mp ha₁'
    obtain ⟨rfl, hb₂⟩ := ZFSet.pair_inj.mp ha₂'
    have hEq := toOrd_injective (Ordinal.toZFSet_injective (hb₁.symm.trans hb₂))
    exact congrArg Subtype.val (g.injective (ULift.ext hEq))

private lemma ofOrdinalSub_injective_small {κ μ : Cardinal.{u}}
    {s t : Cardinal.SmallSubsets κ μ}
    (hEq : ZFSet.ofOrdinalSub μ.ord s.val = ZFSet.ofOrdinalSub μ.ord t.val) : s = t :=
  Subtype.ext <| Set.ext fun a ↦ by
    have hiff := congrArg (fun z ↦ (toOrd a).toZFSet ∈ z) hEq
    constructor
    · intro ha
      have hmem : (toOrd a).toZFSet ∈ ZFSet.ofOrdinalSub μ.ord t.val :=
        hiff.mp (ZFSet.mem_ofOrdinalSub_iff.mpr ⟨a, ha, rfl⟩)
      obtain ⟨a', ha't, hord⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hmem
      exact (toOrd_injective (Ordinal.toZFSet_injective hord)) ▸ ha't
    · intro ha
      have hmem : (toOrd a).toZFSet ∈ ZFSet.ofOrdinalSub μ.ord s.val :=
        hiff.mpr (ZFSet.mem_ofOrdinalSub_iff.mpr ⟨a, ha, rfl⟩)
      obtain ⟨a', ha's, hord⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hmem
      exact (toOrd_injective (Ordinal.toZFSet_injective hord)) ▸ ha's

private lemma isSupercompact_of_isModelSupercompact_univ {κ : Cardinal.{u}}
    (h : IsModelSupercompact (Set.univ : ZFClass.{u}) κ.ord) : κ.IsSupercompact := by
  classical
  obtain ⟨hω, _, hsc⟩ := h
  have hωκ : ℵ₀ < κ := Cardinal.ord_lt_ord.mp (Cardinal.ord_aleph0.symm ▸ hω)
  refine ⟨hωκ, fun μ hκμ ↦ ?_⟩
  obtain ⟨Psub, _, hPsub, U, _, hUsub, hPsubU, hempU, hUultra, hUup, hUcomp, hUfine, hUnorm⟩ :=
    hsc μ.ord (Cardinal.ord_le_ord.mpr hκμ) (isInnerModelCardinal_ord μ trivial)
  let toSet (S : Set (Cardinal.SmallSubsets κ μ)) : ZFSet.{u} :=
    Psub.sep fun x ↦ ∃ s ∈ S, ZFSet.ofOrdinalSub μ.ord s.val = x
  have htoSet_mem : ∀ S (s : Cardinal.SmallSubsets κ μ),
      ZFSet.ofOrdinalSub μ.ord s.val ∈ toSet S ↔ s ∈ S := fun S s ↦
    ⟨fun hm ↦ let ⟨_, s', hs'S, hEq⟩ := ZFSet.mem_sep.mp hm
      (ofOrdinalSub_injective_small hEq) ▸ hs'S,
     fun hs ↦ ZFSet.mem_sep.mpr ⟨ofOrdinalSub_mem_Psub hPsub s, s, hs, rfl⟩⟩
  have hUinter : ∀ A ∈ U, ∀ B ∈ U, A ∩ B ∈ U := by
    intro A hA B hB
    have h2κ : (2 : Ordinal.{u}) < κ.ord :=
      (show ((2 : ℕ) : Ordinal.{u}) < Ordinal.omega0 from Ordinal.natCast_lt_omega0 2).trans hω
    let F : ZFSet.{u} :=
      insert (ZFSet.pair (0 : Ordinal.{u}).toZFSet A) {ZFSet.pair (1 : Ordinal.{u}).toZFSet B}
    have hF : ZFSet.IsFunc (2 : Ordinal.{u}).toZFSet U F := by
      refine ⟨fun p hp ↦ ?_, fun a ha ↦ ?_⟩
      · simp only [F, ZFSet.mem_insert_iff, ZFSet.mem_singleton] at hp
        rcases hp with rfl | rfl
        · exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hA⟩
        · exact ZFSet.pair_mem_prod.mpr ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (by norm_num), hB⟩
      · obtain ⟨ξ, hξ2, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
        have hξ01 : ξ = 0 ∨ ξ = 1 := by
          have hlt : ξ < ((2 : ℕ) : Ordinal.{u}) := by simpa using hξ2
          obtain ⟨n, rfl⟩ := Ordinal.lt_omega0.mp (hlt.trans (Ordinal.natCast_lt_omega0 2))
          have hn : n < 2 := Nat.cast_lt.mp hlt
          have h01n : n = 0 ∨ n = 1 := by omega
          rcases h01n with rfl | rfl <;> simp
        rcases hξ01 with rfl | rfl
        · refine ⟨A, ZFSet.mem_insert_iff.mpr (.inl rfl), fun y hy ↦ ?_⟩
          simp only [F, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at hy
          rcases hy with ⟨_, rfl⟩ | ⟨h01, _⟩
          · rfl
          · exact (zero_ne_one (Ordinal.toZFSet_injective h01)).elim
        · refine ⟨B, ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)), fun y hy ↦ ?_⟩
          simp only [F, ZFSet.mem_insert_iff, ZFSet.mem_singleton, ZFSet.pair_inj] at hy
          rcases hy with ⟨h10, _⟩ | ⟨_, rfl⟩
          · exact (one_ne_zero (Ordinal.toZFSet_injective h10)).elim
          · rfl
    refine hUup _ (hUcomp 2 h2κ F trivial hF) (A ∩ B) trivial (fun x hx ↦ ?_)
      (fun x hx ↦ hUsub A hA (ZFSet.mem_inter.mp hx).1)
    obtain ⟨_, hall⟩ := ZFSet.mem_sep.mp hx
    exact ZFSet.mem_inter.mpr
      ⟨hall 0 (by norm_num) A (ZFSet.mem_insert_iff.mpr (.inl rfl)),
       hall 1 (by norm_num) B (ZFSet.mem_insert_iff.mpr (.inr (ZFSet.mem_singleton.mpr rfl)))⟩
  have htoSet_univ : toSet Set.univ = Psub := by
    ext x
    refine ⟨fun h ↦ ZFSet.sep_subset h, fun hx ↦ ZFSet.mem_sep.mpr
      ⟨hx, smallSubsetsOfZFSet hPsub x hx, trivial, ?_⟩⟩
    ext z
    rw [ZFSet.mem_ofOrdinalSub_iff]
    refine ⟨fun ⟨_, ha, hEq⟩ ↦ hEq ▸ ha, fun hz ↦ ?_⟩
    obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp (((hPsub x).mp hx).2.1 hz)
    exact ⟨mkOrd β hβ, by simpa [smallSubsetsOfZFSet] using hz, by simp⟩
  have htoSet_inter : ∀ S T, toSet (S ∩ T) = toSet S ∩ toSet T := by
    intro S T; ext x; simp only [ZFSet.mem_inter, toSet, ZFSet.mem_sep]
    constructor
    · rintro ⟨hx, s, ⟨hsS, hsT⟩, rfl⟩
      exact ⟨⟨hx, s, hsS, rfl⟩, ⟨hx, s, hsT, rfl⟩⟩
    · rintro ⟨⟨hx, s, hsS, rfl⟩, ⟨_, t, htT, hEq⟩⟩
      exact ⟨hx, s, ⟨hsS, (ofOrdinalSub_injective_small hEq) ▸ htT⟩, rfl⟩
  let filt : Filter (Cardinal.SmallSubsets κ μ) :=
    { sets := {S | toSet S ∈ U}
      univ_sets := by change toSet Set.univ ∈ U; rwa [htoSet_univ]
      sets_of_superset := fun {S T} hS hST ↦ hUup _ hS (toSet T) trivial
        (fun x hx ↦ by
          obtain ⟨hxP, s, hsS, rfl⟩ := ZFSet.mem_sep.mp hx
          exact ZFSet.mem_sep.mpr ⟨hxP, s, hST hsS, rfl⟩) ZFSet.sep_subset
      inter_sets := fun {S T} hS hT ↦ by
        change toSet (S ∩ T) ∈ U; rw [htoSet_inter]; exact hUinter _ hS _ hT }
  let ult : Ultrafilter (Cardinal.SmallSubsets κ μ) :=
    Ultrafilter.ofComplNotMemIff filt fun S ↦ by
      change toSet Sᶜ ∉ U ↔ toSet S ∈ U
      have hcompl : Psub \ toSet S = toSet Sᶜ := by
        ext x; simp only [ZFSet.mem_sdiff, toSet, ZFSet.mem_sep]
        constructor
        · rintro ⟨hxP, hnot⟩
          obtain ⟨_, s, _, rfl⟩ := ZFSet.mem_sep.mp (htoSet_univ.symm ▸ hxP)
          exact ⟨hxP, s, fun hsS ↦ hnot ⟨hxP, s, hsS, rfl⟩, rfl⟩
        · rintro ⟨hxP, s, hsSc, rfl⟩
          exact ⟨hxP, fun hm ↦ hsSc ((htoSet_mem S s).mp (ZFSet.mem_sep.mpr hm))⟩
      exact ⟨fun hnot ↦ (hUultra (toSet S) trivial ZFSet.sep_subset).resolve_right
          fun h2 ↦ hnot (hcompl ▸ h2),
        fun hS hSc ↦ hempU ((show toSet S ∩ toSet Sᶜ = ∅ by
          rw [← htoSet_inter, Set.inter_compl_self]; ext x; simp [toSet, ZFSet.mem_sep]) ▸
            hUinter _ hS _ hSc)⟩
  refine ⟨hωκ, hκμ, ult, fun {ι} hι f hf ↦ ?_, fun a ↦ ?_, fun A hA ↦ ?_⟩
  · obtain ⟨eι⟩ : Nonempty (ι ≃ (#ι).ord.ToType) :=
      Cardinal.eq.mp (by rw [Cardinal.mk_toType, Cardinal.card_ord])
    let F : ZFSet.{u} :=
      ((#ι).ord.toZFSet.prod U).sep fun p ↦
        ∃ ξ : (#ι).ord.ToType, p = ZFSet.pair (toOrd ξ).toZFSet (toSet (f (eι.symm ξ)))
    have hF : ZFSet.IsFunc (#ι).ord.toZFSet U F := by
      refine ⟨ZFSet.sep_subset, fun a ha ↦ ?_⟩
      obtain ⟨α, hα, rfl⟩ := Ordinal.mem_toZFSet_iff.mp ha
      refine ⟨toSet (f (eι.symm (mkOrd α hα))), ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hα, hf _⟩, mkOrd α hα, by simp⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, ξ', hEq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨h1, rfl⟩ := ZFSet.pair_inj.mp hEq
      have hξEq : ξ' = mkOrd α hα :=
        toOrd_injective (by simpa using (Ordinal.toZFSet_injective h1).symm)
      rw [hξEq]
    refine hUup _ (hUcomp (#ι).ord (Cardinal.ord_lt_ord.mpr hι) F trivial hF)
      (toSet (⋂ i, f i)) trivial (fun x hx ↦ ?_) ZFSet.sep_subset
    obtain ⟨hxP, hall⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨_, s, _, rfl⟩ := ZFSet.mem_sep.mp (htoSet_univ.symm ▸ hxP)
    refine (htoSet_mem _ s).mpr (Set.mem_iInter.mpr fun i ↦ ?_)
    have hpair : ZFSet.pair (toOrd (eι i)).toZFSet (toSet (f i)) ∈ F :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _), hf i⟩, eι i, by simp⟩
    exact (htoSet_mem (f i) s).mp (hall _ (toOrd_lt _) _ hpair)
  · refine hUup _ (hUfine _ (toOrd_lt a)) (toSet {x : Cardinal.SmallSubsets κ μ | a ∈ x.val})
      trivial (fun x hx ↦ ?_) ZFSet.sep_subset
    obtain ⟨hxP, ham⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨_, s, _, rfl⟩ := ZFSet.mem_sep.mp (htoSet_univ.symm ▸ hxP)
    obtain ⟨a', ha's, hEq⟩ := ZFSet.mem_ofOrdinalSub_iff.mp ham
    exact (htoSet_mem _ s).mpr ((toOrd_injective (Ordinal.toZFSet_injective hEq)) ▸ ha's)
  · let F : ZFSet.{u} :=
      (μ.ord.toZFSet.prod U).sep fun p ↦
        ∃ a : μ.ord.ToType, p = ZFSet.pair (toOrd a).toZFSet (toSet (A a))
    have hF : ZFSet.IsFunc μ.ord.toZFSet U F := by
      refine ⟨ZFSet.sep_subset, fun z hz ↦ ?_⟩
      obtain ⟨β, hβ, rfl⟩ := Ordinal.mem_toZFSet_iff.mp hz
      refine ⟨toSet (A (mkOrd β hβ)), ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ, hA _⟩, mkOrd β hβ, by simp⟩, fun y hy ↦ ?_⟩
      obtain ⟨_, a', hEq⟩ := ZFSet.mem_sep.mp hy
      obtain ⟨h1, rfl⟩ := ZFSet.pair_inj.mp hEq
      have haEq : a' = mkOrd β hβ :=
        toOrd_injective (by simpa using (Ordinal.toZFSet_injective h1).symm)
      rw [haEq]
    refine hUup _ (hUnorm F trivial hF) (toSet (Cardinal.smallSubsetsDiagInter A)) trivial
      (fun x hx ↦ ?_) ZFSet.sep_subset
    obtain ⟨hxP, hall⟩ := ZFSet.mem_sep.mp hx
    obtain ⟨_, s, _, rfl⟩ := ZFSet.mem_sep.mp (htoSet_univ.symm ▸ hxP)
    refine (htoSet_mem _ s).mpr fun a has ↦ ?_
    have hpair : ZFSet.pair (toOrd a).toZFSet (toSet (A a)) ∈ F :=
      ZFSet.mem_sep.mpr ⟨ZFSet.pair_mem_prod.mpr
        ⟨Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt _), hA a⟩, a, rfl⟩
    exact (htoSet_mem (A a) s).mp
      (hall _ (toOrd_lt a) (ZFSet.mem_ofOrdinalSub_iff.mpr ⟨a, has, rfl⟩) _ hpair)

private lemma isModelSupercompact_univ_of_isSupercompact {κ : Cardinal.{u}}
    (h : κ.IsSupercompact) : IsModelSupercompact (Set.univ : ZFClass.{u}) κ.ord := by
  classical
  obtain ⟨hω, hsc⟩ := h
  refine ⟨Cardinal.ord_aleph0 ▸ Cardinal.ord_lt_ord.mpr hω,
    isInnerModelCardinal_ord κ trivial, fun lam hκlam hlamcard ↦ ?_⟩
  have hlamEq : lam.card.ord = lam := (isInnerModelCardinal_univ_iff.mp hlamcard).symm
  have hκμ : κ ≤ lam.card := Cardinal.ord_le_ord.mp (hlamEq.symm ▸ hκlam)
  obtain ⟨_, _, U, hUcomp, hUfine, hUnorm⟩ := hsc lam.card hκμ
  let μ : Cardinal.{u} := lam.card
  let Psub : ZFSet.{u} :=
    lam.toZFSet.powerset.sep fun x ↦
      ∃ α < κ.ord, ∃ f : ZFSet.{u}, ZFSet.IsZFInjection x α.toZFSet f
  have hPsub : ∀ x, x ∈ Psub ↔
      x ∈ (Set.univ : ZFClass.{u}) ∧ x ⊆ lam.toZFSet ∧
        ∃ α < κ.ord, ∃ f ∈ (Set.univ : ZFClass.{u}), ZFSet.IsZFInjection x α.toZFSet f := by
    intro x; simp [Psub, ZFSet.mem_sep, ZFSet.mem_powerset]
  have hPsubμ : ∀ x, x ∈ Psub ↔
      x ∈ (Set.univ : ZFClass.{u}) ∧ x ⊆ μ.ord.toZFSet ∧
        ∃ α < κ.ord, ∃ f ∈ (Set.univ : ZFClass.{u}), ZFSet.IsZFInjection x α.toZFSet f := by
    simpa [μ, hlamEq] using hPsub
  let uSet : ZFSet.{u} :=
    Psub.powerset.sep fun A ↦ {s : Cardinal.SmallSubsets κ μ | ZFSet.ofOrdinalSub μ.ord s.val ∈ A}
        ∈ U
  have hmem_uSet : ∀ A, A ∈ uSet ↔
      A ⊆ Psub ∧ {s : Cardinal.SmallSubsets κ μ | ZFSet.ofOrdinalSub μ.ord s.val ∈ A} ∈ U := by
    intro A; simp [uSet, ZFSet.mem_sep, ZFSet.mem_powerset]
  refine ⟨Psub, trivial, hPsub, uSet, trivial,
    fun A hA ↦ ((hmem_uSet A).mp hA).1,
    (hmem_uSet Psub).mpr ⟨fun _ hx ↦ hx,
      Filter.mem_of_superset Filter.univ_mem fun s _ ↦ ofOrdinalSub_mem_Psub hPsubμ s⟩,
    fun hemp ↦ U.empty_notMem ((show {s : Cardinal.SmallSubsets κ μ |
        ZFSet.ofOrdinalSub μ.ord s.val ∈ (∅ : ZFSet.{u})} = ∅ by ext; simp) ▸
      ((hmem_uSet ∅).mp hemp).2),
    fun A _ hAsub ↦ ?_,
    fun A hA B _ hAB hBsub ↦ (hmem_uSet B).mpr ⟨hBsub,
      Filter.mem_of_superset ((hmem_uSet A).mp hA).2 fun s hs ↦
        Set.mem_ofPred_eq.mpr (hAB (Set.mem_ofPred_eq.mp hs))⟩,
    fun α hα F _ hF ↦ ?_,
    fun β hβ ↦ ?_,
    fun F _ hF ↦ ?_⟩
  · rcases U.mem_or_compl_mem {s : Cardinal.SmallSubsets κ μ | ZFSet.ofOrdinalSub μ.ord s.val ∈ A}
      with h1 | h2
    · exact .inl ((hmem_uSet A).mpr ⟨hAsub, h1⟩)
    · refine .inr ((hmem_uSet (Psub \ A)).mpr ⟨fun _ hx ↦ (ZFSet.mem_sdiff.mp hx).1,
        Filter.mem_of_superset h2 fun s hs ↦
          ZFSet.mem_sdiff.mpr ⟨ofOrdinalSub_mem_Psub hPsubμ s, hs⟩⟩)
  · have hαcard : #α.ToType < κ := by rw [Cardinal.mk_toType]; exact Cardinal.lt_ord.mp hα
    have hAex : ∀ ξ : α.ToType, ∃ A ∈ uSet, ZFSet.pair (toOrd ξ).toZFSet A ∈ F := fun ξ ↦ by
      obtain ⟨A, hpA, _⟩ :=
        hF.2 (toOrd ξ).toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr (toOrd_lt ξ))
      exact ⟨A, (ZFSet.pair_mem_prod.mp (hF.1 hpA)).2, hpA⟩
    have hinter : (⋂ ξ : α.ToType,
        {s : Cardinal.SmallSubsets κ μ |
          ZFSet.ofOrdinalSub μ.ord s.val ∈ Classical.choose (hAex ξ)}) ∈ U :=
      hUcomp hαcard _ fun ξ ↦ ((hmem_uSet _).mp (Classical.choose_spec (hAex ξ)).1).2
    refine (hmem_uSet _).mpr ⟨ZFSet.sep_subset, Filter.mem_of_superset hinter fun s hs ↦ ?_⟩
    refine Set.mem_ofPred_eq.mpr (ZFSet.mem_sep.mpr
      ⟨ofOrdinalSub_mem_Psub hPsubμ s, fun ξ hξ A hpA ↦ ?_⟩)
    obtain ⟨_, _, huniq⟩ := hF.2 ξ.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hξ)
    have hAEq : A = Classical.choose (hAex (mkOrd ξ hξ)) :=
      (huniq A hpA).trans
        (huniq _ (by simpa using (Classical.choose_spec (hAex (mkOrd ξ hξ))).2)).symm
    rw [hAEq]
    exact Set.mem_iInter.mp hs (mkOrd ξ hξ)
  · have hβμ : β < μ.ord := hlamEq.symm ▸ hβ
    refine (hmem_uSet _).mpr ⟨ZFSet.sep_subset,
      Filter.mem_of_superset (hUfine (mkOrd β hβμ)) fun s hs ↦ ?_⟩
    exact Set.mem_ofPred_eq.mpr (ZFSet.mem_sep.mpr ⟨ofOrdinalSub_mem_Psub hPsubμ s,
      ZFSet.mem_ofOrdinalSub_iff.mpr ⟨mkOrd β hβμ, hs, by simp⟩⟩)
  · have hAex : ∀ a : μ.ord.ToType, ∃ A ∈ uSet, ZFSet.pair (toOrd a).toZFSet A ∈ F := fun a ↦ by
      obtain ⟨A, hpA, _⟩ := hF.2 (toOrd a).toZFSet
        (Ordinal.toZFSet_mem_toZFSet_iff.mpr (hlamEq ▸ toOrd_lt a))
      exact ⟨A, (ZFSet.pair_mem_prod.mp (hF.1 hpA)).2, hpA⟩
    have hdiag : Cardinal.smallSubsetsDiagInter (fun a : μ.ord.ToType ↦
        {s : Cardinal.SmallSubsets κ μ |
          ZFSet.ofOrdinalSub μ.ord s.val ∈ Classical.choose (hAex a)}) ∈ U :=
      hUnorm _ fun a ↦ ((hmem_uSet _).mp (Classical.choose_spec (hAex a)).1).2
    refine (hmem_uSet _).mpr ⟨ZFSet.sep_subset, Filter.mem_of_superset hdiag fun s hs ↦ ?_⟩
    refine Set.mem_ofPred_eq.mpr (ZFSet.mem_sep.mpr
      ⟨ofOrdinalSub_mem_Psub hPsubμ s, fun β hβ hβs A hpA ↦ ?_⟩)
    have hβμ : β < μ.ord := hlamEq.symm ▸ hβ
    have has : mkOrd β hβμ ∈ s.val := by
      obtain ⟨a', ha's, hEq⟩ := ZFSet.mem_ofOrdinalSub_iff.mp hβs
      have haEq : a' = mkOrd β hβμ :=
        toOrd_injective (by simpa [toOrd] using (Ordinal.toZFSet_injective hEq).symm)
      exact haEq ▸ ha's
    obtain ⟨_, _, huniq⟩ := hF.2 β.toZFSet (Ordinal.toZFSet_mem_toZFSet_iff.mpr hβ)
    have hAEq : A = Classical.choose (hAex (mkOrd β hβμ)) :=
      (huniq A hpA).trans
        (huniq _ (by simpa using (Classical.choose_spec (hAex (mkOrd β hβμ))).2)).symm
    rw [hAEq]
    exact hs (mkOrd β hβμ) has

/-- Exact ambient-universe equivalence (under standard Lean axioms): `IsModelSupercompact Set.univ
κ.ord` is
equivalent to `Cardinal.IsSupercompact κ`, certifying non-vacuity and exact fidelity. -/
@[simp]
theorem isModelSupercompact_univ_iff {κ : Cardinal.{u}} :
    IsModelSupercompact (Set.univ : ZFClass.{u}) κ.ord ↔ κ.IsSupercompact :=
  ⟨isSupercompact_of_isModelSupercompact_univ, isModelSupercompact_univ_of_isSupercompact⟩

end ModelSupercompact

end ZFClass
