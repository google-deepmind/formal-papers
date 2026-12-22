module

public import Mathlib.SetTheory.Cardinal.Regular

/-!
# Weak Cardinal Exponentiation, Inaccessibility, and the Singular Cardinals Hypothesis

This module develops weak cardinal exponentiation
$\gamma^{<\delta} = \sup_{\nu < \delta} \gamma^\nu$ (`Cardinal.powerlt`), weakly inaccessible
cardinals (`Cardinal.IsWeaklyInaccessible`), and the local and global Singular Cardinals Hypothesis
(`Cardinal.HasLocalSCH`, `Cardinal.SingularCardinalsHypothesis`):

1. **Definitions and witnesses**: `Cardinal.IsWeaklyInaccessible`, `Cardinal.HasLocalSCH`, and
   `Cardinal.SingularCardinalsHypothesis`, with unconditional positive and negative witnesses
   (`Cardinal.IsWeaklyInaccessible.univ`, `Cardinal.not_isWeaklyInaccessible_aleph0`,
   `Cardinal.hasLocalSCH_aleph0`, `Cardinal.not_hasLocalSCH_two`).
2. **Arithmetic laws, Adámek–Rosický idempotence, and bounded-cardinality power sets**: monotonicity
   and boundary identities for `Cardinal.powerlt`, Adámek–Rosický idempotence
   $(\gamma^{<\delta})^{<\alpha} = \gamma^{<\delta}$ (`Cardinal.powerlt_powerlt_eq`), and
   $\#\{S \subseteq X \mid \#S < \kappa\} \le \#X^{<\kappa}$ (`Cardinal.mk_setOf_card_lt_le`).
3. **Jech's weak-power identities, bounded subsets, inaccessibility, and König's cofinality bound**:
   $\kappa^{<\kappa} = 2^{<\kappa}$ for uncountable regular $\kappa$
   (`Cardinal.IsRegular.powerlt_self_eq_two_powerlt`), $(\mu^+)^{<\mu^+} = 2^\mu$
   (`Cardinal.succ_powerlt_succ`), bounded subsets of regular cardinal orders
   (`Cardinal.mk_bounded_subset_eq_two_powerlt`), weakly versus strongly inaccessible cardinals, and
   König's bound $2^{<\kappa} < 2^\kappa$
   (`Cardinal.IsWeaklyInaccessible.two_powerlt_lt_two_power_of_not_eventuallyConst`).
4. **Continuum cofinality identity and Silver–Bukovský–Hechler exponentiation under
   $\mathrm{SCH}$**: $2^\mu = (2^{<\mu})^{\mathrm{cf}(\mu)}$
   (`Cardinal.two_power_eq_two_powerlt_power_cof_ord`), local $\mathrm{SCH}$ at regular and
   small-continuum singular cardinals (`Cardinal.IsRegular.hasLocalSCH`,
   `Cardinal.IsSingular.hasLocalSCH_of_le_two_power_cof_ord`), the Silver–Bukovský–Hechler formula
   (`Cardinal.SingularCardinalsHypothesis.power_eq`), and $\mathrm{GCH} \Rightarrow \mathrm{SCH}$
   (`Cardinal.singularCardinalsHypothesis_of_gch`).

## Main declarations

- `Cardinal.IsWeaklyInaccessible`, `Cardinal.HasLocalSCH`, `Cardinal.SingularCardinalsHypothesis`
- `Cardinal.powerlt_powerlt_eq`, `Cardinal.mk_setOf_card_lt_le`
- `Cardinal.IsRegular.powerlt_self_eq_two_powerlt`, `Cardinal.succ_powerlt_succ`,
  `Cardinal.mk_bounded_subset_eq_two_powerlt`,
  `Cardinal.isInaccessible_iff_isWeaklyInaccessible_and_isStrongLimit`,
  `Cardinal.IsWeaklyInaccessible.two_powerlt_lt_two_power_of_not_eventuallyConst`
- `Cardinal.two_power_eq_two_powerlt_power_cof_ord`,
  `Cardinal.singularCardinalsHypothesis_iff_forall_two_power_cof_ord_lt`,
  `Cardinal.SingularCardinalsHypothesis.power_eq`, `Cardinal.singularCardinalsHypothesis_of_gch`
-/

@[expose] public section

open Function Set
open scoped Cardinal Ordinal

universe u v

namespace Cardinal

/-! ### Definitions of weak inaccessibility and the Singular Cardinals Hypothesis -/

section Definitions

/-- A cardinal $\kappa$ is *weakly inaccessible* if $\aleph_0 < \kappa$, $\kappa$ is regular
(`Cardinal.IsRegular κ`), and $\kappa$ is a limit cardinal (`Order.IsSuccLimit κ`). -/
def IsWeaklyInaccessible (κ : Cardinal.{u}) : Prop :=
  ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ

@[simp, grind =]
theorem isWeaklyInaccessible_iff {κ : Cardinal.{u}} :
    κ.IsWeaklyInaccessible ↔ ℵ₀ < κ ∧ κ.IsRegular ∧ Order.IsSuccLimit κ :=
  Iff.rfl

/-- Every weakly inaccessible cardinal is uncountable ($\aleph_0 < \kappa$). -/
theorem IsWeaklyInaccessible.aleph0_lt {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    ℵ₀ < κ :=
  hκ.1

/-- Every weakly inaccessible cardinal is infinite ($\aleph_0 \le \kappa$). -/
theorem IsWeaklyInaccessible.aleph0_le {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    ℵ₀ ≤ κ :=
  hκ.1.le

/-- Every weakly inaccessible cardinal is positive. -/
theorem IsWeaklyInaccessible.pos {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    0 < κ :=
  aleph0_pos.trans hκ.aleph0_lt

/-- Every weakly inaccessible cardinal is nonzero. -/
theorem IsWeaklyInaccessible.ne_zero {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    κ ≠ 0 :=
  hκ.pos.ne'

/-- Every weakly inaccessible cardinal is strictly greater than $1$. -/
theorem IsWeaklyInaccessible.one_lt {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    1 < κ :=
  one_lt_aleph0.trans hκ.aleph0_lt

/-- Every weakly inaccessible cardinal is regular. -/
theorem IsWeaklyInaccessible.isRegular {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    κ.IsRegular :=
  hκ.2.1

/-- Every weakly inaccessible cardinal is a limit cardinal. -/
theorem IsWeaklyInaccessible.isSuccLimit {κ : Cardinal.{u}} (hκ : κ.IsWeaklyInaccessible) :
    Order.IsSuccLimit κ :=
  hκ.2.2

/-- A cardinal $\mu$ satisfies the *local Singular Cardinals Hypothesis* ($\mathrm{SCH}(\mu)$) if
$\mu^{\mathrm{cf}(\mu)} = \max(\mu^+, 2^{\mathrm{cf}(\mu)})$, where $\mathrm{cf}(\mu)$ is
`μ.ord.cof`. -/
def HasLocalSCH (μ : Cardinal.{u}) : Prop :=
  μ ^ μ.ord.cof = max (Order.succ μ) ((2 : Cardinal.{u}) ^ μ.ord.cof)

@[simp, grind =]
theorem hasLocalSCH_iff {μ : Cardinal.{u}} :
    μ.HasLocalSCH ↔ μ ^ μ.ord.cof = max (Order.succ μ) ((2 : Cardinal.{u}) ^ μ.ord.cof) :=
  Iff.rfl

/-- The *(global) Singular Cardinals Hypothesis* ($\mathrm{SCH}$) in universe `u` asserts that
every singular cardinal $\mu$ in universe `u` satisfies `Cardinal.HasLocalSCH μ`. -/
def SingularCardinalsHypothesis : Prop :=
  ∀ μ : Cardinal.{u}, μ.IsSingular → μ.HasLocalSCH

@[simp, grind =]
theorem singularCardinalsHypothesis_iff :
    SingularCardinalsHypothesis.{u} ↔ ∀ μ : Cardinal.{u}, μ.IsSingular → μ.HasLocalSCH :=
  Iff.rfl

/-- Under `Cardinal.SingularCardinalsHypothesis`, every singular cardinal satisfies
`Cardinal.HasLocalSCH`. -/
theorem SingularCardinalsHypothesis.hasLocalSCH (hSCH : SingularCardinalsHypothesis.{u})
    {μ : Cardinal.{u}} (hμ : μ.IsSingular) : μ.HasLocalSCH :=
  hSCH μ hμ

end Definitions

/-! ### Monotonicity, Adámek–Rosický idempotence, and bounded-cardinality power sets -/

section ArithmeticLaws

/-- Weak cardinal power $\gamma^{<\delta}$ is monotone in the base $\gamma$. -/
theorem powerlt_le_powerlt_right {α β δ : Cardinal.{u}} (h : α ≤ β) : α ^< δ ≤ β ^< δ :=
  powerlt_le.2 fun _ hν ↦ (power_le_power_right h).trans (le_powerlt β hν)

/-- Whenever $0 < \delta$, we have $1 \le \gamma^{<\delta}$. -/
theorem one_le_powerlt {γ δ : Cardinal.{u}} (hδ : 0 < δ) : 1 ≤ γ ^< δ := by
  simpa only [power_zero] using le_powerlt γ hδ

/-- Whenever $0 < \delta$, we have $1^{<\delta} = 1$. -/
@[simp, grind =]
theorem one_powerlt {δ : Cardinal.{u}} (hδ : 0 < δ) : (1 : Cardinal.{u}) ^< δ = 1 :=
  le_antisymm (powerlt_le.2 fun _ _ ↦ by simp) (one_le_powerlt hδ)

/-- Whenever $1 < \delta$, we have $\gamma \le \gamma^{<\delta}$. -/
theorem self_le_powerlt {γ δ : Cardinal.{u}} (hδ : 1 < δ) : γ ≤ γ ^< δ := by
  simpa only [power_one] using le_powerlt γ hδ

/-- For every cardinal $\alpha$, $2^{<\alpha^+} = 2^\alpha$. -/
@[simp, grind =]
theorem two_powerlt_succ (α : Cardinal.{u}) :
    (2 : Cardinal.{u}) ^< Order.succ α = (2 : Cardinal.{u}) ^ α :=
  powerlt_succ two_ne_zero

/-- For every cardinal $\alpha$, $\alpha \le 2^{<\alpha}$. -/
theorem self_le_two_powerlt (α : Cardinal.{u}) : α ≤ (2 : Cardinal.{u}) ^< α := by
  by_contra! h
  exact (cantor _).not_ge (le_powerlt 2 h)

/-- For every cardinal $\alpha$, $2^{<\alpha} \le 2^\alpha$. -/
theorem two_powerlt_le_two_power (α : Cardinal.{u}) :
    (2 : Cardinal.{u}) ^< α ≤ (2 : Cardinal.{u}) ^ α :=
  powerlt_le.2 fun _ hν ↦ power_le_power_left two_ne_zero hν.le

/- `ULift.{u + 1}` places cardinal representatives `μ.out : Type u` and ordinal initial segments
`Iio o : Type (u + 1)` of `o : Ordinal.{u}` in the common universe `Type (u + 1)`. -/
private lemma mk_ulift_fun_Iio_ord (o : Ordinal.{u}) (μ : Cardinal.{u}) :
    #(ULift.{u + 1} μ.out → Iio o) = Cardinal.lift.{u + 1, u} (o.card ^ μ) := by
  rw [← power_def, Ordinal.cardinalMk_Iio, mk_uLift, mk_out, ← Cardinal.lift_power]

private lemma mk_Iio_cardinal_le (α : Cardinal.{u}) :
    #(Iio α) ≤ Cardinal.lift.{u + 1, u} α := by
  let f : Iio α → Iio α.ord := fun μ ↦ ⟨μ.val.ord, ord_lt_ord.2 μ.property⟩
  have hf : Injective f := fun a b h ↦ Subtype.ext (ord_injective (Subtype.ext_iff.1 h))
  refine (mk_le_of_injective hf).trans_eq ?_
  rw [Ordinal.cardinalMk_Iio, card_ord]

/-- If $\delta$ is a regular infinite cardinal and $\mu < \delta$, then
$(\gamma^{<\delta})^\mu \le \gamma^{<\delta}$. -/
theorem powerlt_power_le {γ δ μ : Cardinal.{u}} (hδ : δ.IsRegular) (hμ : μ < δ) :
    (γ ^< δ) ^ μ ≤ γ ^< δ := by
  by_cases hγ : γ = 0
  · subst hγ
    rw [zero_powerlt hδ.ne_zero, one_power]
  by_cases h_att : ∃ ν < δ, γ ^< δ ≤ γ ^ ν
  · obtain ⟨ν, hν, hle⟩ := h_att
    exact (power_le_power_right hle).trans
      (power_mul.symm.le.trans (le_powerlt γ (mul_lt_of_lt hδ.aleph0_le hν hμ)))
  · push Not at h_att
    have hγ2 : (2 : Cardinal.{u}) ≤ γ := by
      by_contra! hlt
      have hlt' : γ < ((2 : ℕ) : Cardinal.{u}) := hlt
      obtain ⟨n, rfl⟩ := lt_aleph0.1 (hlt'.trans natCast_lt_aleph0)
      have hn : n < 2 := Nat.cast_lt.mp hlt'
      have hle1 : (n : Cardinal.{u}) ≤ 1 := by
        simpa using (Nat.cast_le (α := Cardinal.{u})).mpr (Nat.le_of_lt_succ hn)
      have h0 : (n : Cardinal.{u}) ^< δ ≤ (n : Cardinal.{u}) ^ (0 : Cardinal.{u}) := by
        rw [power_zero]
        exact (powerlt_le_powerlt_right hle1).trans_eq (one_powerlt hδ.pos)
      exact (h_att 0 hδ.pos).not_ge h0
    have hδ_le : δ ≤ γ ^< δ :=
      le_of_forall_lt fun ν hν ↦
        (cantor ν).trans_le ((power_le_power_right hγ2).trans (le_powerlt γ hν))
    have hex : ∀ ξ : Iio (γ ^< δ).ord, ∃ ν : Iio δ, ξ.val < (γ ^ ν.val).ord := by
      intro ⟨ξ, hξ⟩
      have hcard : ξ.card < γ ^< δ := lt_ord.1 hξ
      by_contra! hall
      exact hcard.not_ge
        (powerlt_le.2 fun ν hν ↦ le_of_not_gt (mt lt_ord.2 (not_lt.2 (hall ⟨ν, hν⟩))))
    choose νf hνf using hex
    let F : (ULift.{u + 1} μ.out → Iio (γ ^< δ).ord) →
        Σ ν : Iio δ, (ULift.{u + 1} μ.out → Iio (γ ^ ν.val).ord) := fun f ↦
      let s : Cardinal.{u} := ⨆ i : μ.out, (νf (f ⟨i⟩)).val
      have hs : s < δ := by
        refine iSup_lt_of_lt_cof_ord ?_ fun i ↦ (νf (f ⟨i⟩)).property
        rw [mk_out, hδ.cof_ord]
        exact hμ
      ⟨⟨s, hs⟩, fun i ↦ ⟨(f i).val, (hνf (f i)).trans_le (ord_le_ord.2
        (power_le_power_left hγ (le_ciSup Cardinal.bddAbove_of_small i.down)))⟩⟩
    have hF : Injective F := by
      intro f g hfg
      ext i
      exact congr_arg
        (fun p : Σ ν : Iio δ, (ULift.{u + 1} μ.out → Iio (γ ^ ν.val).ord) ↦ (p.2 i).val) hfg
    rw [← Cardinal.lift_le.{u + 1}, ← card_ord (γ ^< δ), ← mk_ulift_fun_Iio_ord, card_ord]
    refine (mk_le_of_injective hF).trans ?_
    rw [mk_sigma]
    have hsum : (sum fun ν : Iio δ ↦ #(ULift.{u + 1} μ.out → Iio (γ ^ ν.val).ord)) ≤
        sum fun _ : Iio δ ↦ Cardinal.lift.{u + 1, u} (γ ^< δ) := by
      refine sum_le_sum _ _ fun ⟨ν, hν⟩ ↦ ?_
      rw [mk_ulift_fun_Iio_ord, card_ord, Cardinal.lift_le.{u + 1}, ← power_mul]
      exact le_powerlt γ (mul_lt_of_lt hδ.aleph0_le hν hμ)
    refine hsum.trans ?_
    simp only [sum_const, Cardinal.lift_id]
    refine (mul_le_mul' (mk_Iio_cardinal_le δ) le_rfl).trans ?_
    rw [← Cardinal.lift_mul, Cardinal.lift_le.{u + 1}]
    exact mul_le_of_le (hδ.aleph0_le.trans hδ_le) hδ_le le_rfl

/-- If $\delta$ is a regular infinite cardinal and $\alpha \le \delta$, then
$(\gamma^{<\delta})^{<\alpha} \le \gamma^{<\delta}$. -/
theorem powerlt_powerlt_le {γ δ α : Cardinal.{u}} (hδ : δ.IsRegular) (hαδ : α ≤ δ) :
    (γ ^< δ) ^< α ≤ γ ^< δ :=
  powerlt_le.2 fun _ hμ ↦ powerlt_power_le hδ (hμ.trans_le hαδ)

/-- **Adámek–Rosický idempotence**: if $\delta$ is a regular infinite cardinal and
$1 < \alpha \le \delta$, then $(\gamma^{<\delta})^{<\alpha} = \gamma^{<\delta}$. -/
theorem powerlt_powerlt_eq {γ δ α : Cardinal.{u}} (hδ : δ.IsRegular) (hα : 1 < α)
    (hαδ : α ≤ δ) : (γ ^< δ) ^< α = γ ^< δ :=
  le_antisymm (powerlt_powerlt_le hδ hαδ) (self_le_powerlt hα)

private lemma mk_setOf_card_lt_le_mul (X : Type u) (κ : Cardinal.{u}) :
    #{S : Set X | #S < κ} ≤ κ * (#X ^< κ) := by
  rw [← Cardinal.lift_le.{u + 1}, ← mk_uLift]
  let F : ULift.{u + 1} {S : Set X | #S < κ} →
      Σ μ : Iio κ, (ULift.{u + 1} μ.val.out → ULift.{u + 1} X) :=
    fun ⟨⟨S, hS⟩⟩ ↦ ⟨⟨#S, hS⟩,
      fun x ↦ ⟨((Classical.choice (Cardinal.eq.1 (mk_out #S))) x.down).val⟩⟩
  have hr : ∀ (S : Set X) (hS : #S < κ),
      ULift.down '' range (F ⟨⟨S, hS⟩⟩).2 = S := by
    intro S hS
    ext x
    simp only [F, mem_image, mem_range]
    let e : (#S).out ≃ S := Classical.choice (Cardinal.eq.1 (mk_out #S))
    refine ⟨?_, fun hx ↦ ⟨⟨x⟩, ⟨⟨e.symm ⟨x, hx⟩⟩, congr_arg ULift.up (by simp [e])⟩, rfl⟩⟩
    rintro ⟨_, ⟨y, rfl⟩, rfl⟩
    exact (e y.down).property
  have hF : Injective F := by
    rintro ⟨⟨S₁, hS₁⟩⟩ ⟨⟨S₂, hS₂⟩⟩ heq
    have hrange : ULift.down '' range (F ⟨⟨S₁, hS₁⟩⟩).2 =
        ULift.down '' range (F ⟨⟨S₂, hS₂⟩⟩).2 := by rw [heq]
    rw [hr S₁ hS₁, hr S₂ hS₂] at hrange
    exact congr_arg ULift.up (Subtype.ext hrange)
  refine (mk_le_of_injective hF).trans ?_
  rw [mk_sigma]
  have hsum : (sum fun μ : Iio κ ↦ #(ULift.{u + 1} μ.val.out → ULift.{u + 1} X)) ≤
      sum fun _ : Iio κ ↦ Cardinal.lift.{u + 1, u} (#X ^< κ) := by
    refine sum_le_sum _ _ fun ⟨μ, hμ⟩ ↦ ?_
    rw [← power_def, mk_uLift, mk_uLift, mk_out, ← Cardinal.lift_power, Cardinal.lift_le.{u + 1}]
    exact le_powerlt #X hμ
  refine hsum.trans ?_
  simp only [sum_const, Cardinal.lift_id, Cardinal.lift_mul]
  exact mul_le_mul' (mk_Iio_cardinal_le κ) le_rfl

/-- For every infinite type $X$ ($\aleph_0 \le \#X$) and every cardinal $\kappa$, the collection
$\{S \subseteq X \mid \#S < \kappa\}$ has cardinality at most $\#X^{<\kappa}$. -/
theorem mk_setOf_card_lt_le {X : Type u} (hX : ℵ₀ ≤ #X) (κ : Cardinal.{u}) :
    #{S : Set X | #S < κ} ≤ #X ^< κ := by
  rcases le_or_gt κ 1 with hκ1 | h1κ
  · calc #{S : Set X | #S < κ} ≤ κ * (#X ^< κ) := mk_setOf_card_lt_le_mul X κ
      _ ≤ 1 * (#X ^< κ) := mul_le_mul' hκ1 le_rfl
      _ = #X ^< κ := one_mul _
  · rcases le_or_gt κ #X with hκX | hXκ
    · have hX_le : #X ≤ #X ^< κ := self_le_powerlt h1κ
      exact (mk_setOf_card_lt_le_mul X κ).trans
        (mul_le_of_le (hX.trans hX_le) (hκX.trans hX_le) le_rfl)
    · calc #{S : Set X | #S < κ} ≤ #(Set X) := mk_le_of_injective Subtype.val_injective
        _ = (2 : Cardinal.{u}) ^ #X := mk_set
        _ = #X ^ #X := (power_self_eq hX).symm
        _ ≤ #X ^< κ := le_powerlt #X hXκ

end ArithmeticLaws

/-! ### Jech's weak-power identities, bounded subsets, and weakly inaccessible cardinals -/

section JechAndInaccessible

private lemma exists_not_cofinal_bound {μ κ : Cardinal.{u}} (hμ : μ < κ.ord.cof)
    (f : μ.ord.ToType → κ.ord.ToType) : ∃ a : κ.ord.ToType, ∀ b, f b < a := by
  by_contra! h_cof
  have h_iscof : IsCofinal (range f) := fun a ↦
    let ⟨b, hb⟩ := h_cof a
    ⟨f b, mem_range_self b, hb⟩
  have hle := Order.cof_le h_iscof
  rw [Ordinal.cof_toType] at hle
  exact (hle.trans (mk_range_le.trans_eq (mk_ord_toType μ))).not_gt hμ

/-- On any well-founded regular cardinal order $\alpha$, every strict initial segment
`Set.Iio a` has cardinality strictly smaller than $\#\alpha$. -/
theorem mk_Iio_lt_of_isRegularCardinalOrder {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (a : α) : #(Iio a) < #α :=
  Cardinal.mk_Iio_lt a ord_cardinalMk

/-- On an infinite well-founded regular cardinal order $\alpha$ ($\aleph_0 \le \#\alpha$), the
collection $\{S \subseteq \alpha \mid \exists a \in \alpha,\; S \subseteq (-\infty, a)\}$ of
strictly bounded-above subsets has cardinality equal to $2^{<\#\alpha}$. -/
theorem mk_bounded_subset_eq_two_powerlt {α : Type u} [LinearOrder α] [WellFoundedLT α]
    [IsRegularCardinalOrder α] (hα : ℵ₀ ≤ #α) :
    #{S : Set α | ∃ a : α, S ⊆ Iio a} = (2 : Cardinal.{u}) ^< #α := by
  apply le_antisymm
  · let φ : (Σ a : α, Set (Iio a)) → {S : Set α | ∃ a : α, S ⊆ Iio a} :=
      fun p ↦ ⟨Subtype.val '' p.2, p.1, by rintro _ ⟨x, _, rfl⟩; exact x.property⟩
    have hsurj : Surjective φ := by
      rintro ⟨S, a, ha⟩
      refine ⟨⟨a, Subtype.val ⁻¹' S⟩, Subtype.ext ?_⟩
      ext x
      simp only [φ, mem_image, mem_preimage, Subtype.exists, mem_Iio, exists_and_left,
        exists_prop, exists_eq_right_right, and_iff_left_iff_imp]
      exact fun hx ↦ ha hx
    have hpiece : ∀ a : α, #(Set (Iio a)) ≤ (2 : Cardinal.{u}) ^< #α := fun a ↦ by
      rw [mk_set]
      exact le_powerlt 2 (mk_Iio_lt_of_isRegularCardinalOrder a)
    calc #{S : Set α | ∃ a : α, S ⊆ Iio a}
      _ ≤ #(Σ a : α, Set (Iio a)) := mk_le_of_surjective hsurj
      _ = sum (fun a : α ↦ #(Set (Iio a))) := mk_sigma _
      _ ≤ #α * ⨆ a : α, #(Set (Iio a)) := sum_le_mk_mul_iSup _
      _ ≤ ((2 : Cardinal.{u}) ^< #α) * ((2 : Cardinal.{u}) ^< #α) :=
          mul_le_mul' (self_le_two_powerlt #α) (ciSup_le' hpiece)
      _ = (2 : Cardinal.{u}) ^< #α := mul_eq_self (hα.trans (self_le_two_powerlt #α))
  · rw [powerlt_le]
    intro θ hθ
    have hord : θ.ord < Ordinal.type (· < · : α → α → Prop) := by
      calc θ.ord < (#α).ord := ord_lt_ord.mpr hθ
        _ = Ordinal.type (· < · : α → α → Prop) := ord_cardinalMk
    obtain ⟨a, ha⟩ := Ordinal.typein_surj (· < · : α → α → Prop) hord
    have hcard : #(Iio a) = θ := by
      rw [← card_ord θ, ← ha, Ordinal.card_typein]
      rfl
    rw [← hcard, ← mk_set]
    let ψ : Set (Iio a) → {S : Set α | ∃ b : α, S ⊆ Iio b} :=
      fun s ↦ ⟨Subtype.val '' s, a, by rintro _ ⟨x, _, rfl⟩; exact x.property⟩
    have hinj : Injective ψ := fun s t hst ↦
      Subtype.val_injective.image_injective (congr_arg Subtype.val hst)
    exact mk_le_of_injective hinj

/-- For every uncountable regular cardinal $\kappa > \aleph_0$, $\kappa^{<\kappa} = 2^{<\kappa}$. -/
theorem IsRegular.powerlt_self_eq_two_powerlt {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (h0 : ℵ₀ < κ) : κ ^< κ = (2 : Cardinal.{u}) ^< κ := by
  have h2 : (2 : Cardinal.{u}) ≤ κ := (natCast_lt_aleph0.trans h0).le
  refine le_antisymm ?_ (powerlt_le_powerlt_right h2)
  rw [powerlt_le]
  intro θ hθ
  let μ := max ℵ₀ θ
  have hμ_lt : μ < κ := max_lt h0 hθ
  have hμ_inf : ℵ₀ ≤ μ := le_max_left ℵ₀ θ
  choose a ha using fun f : μ.ord.ToType → κ.ord.ToType ↦
    exists_not_cofinal_bound (hκ.cof_ord.symm ▸ hμ_lt) f
  let Φ : (μ.ord.ToType → κ.ord.ToType) → Σ x : κ.ord.ToType, μ.ord.ToType → Iio x :=
    fun f ↦ ⟨a f, fun b ↦ ⟨f b, ha f b⟩⟩
  have hinj : Injective Φ := fun f g hfg ↦
    funext fun b ↦ congr_arg
      (fun p : Σ x : κ.ord.ToType, μ.ord.ToType → Iio x ↦ (p.2 b).val) hfg
  have hpiece : ∀ x : κ.ord.ToType, #(μ.ord.ToType → Iio x) ≤ (2 : Cardinal.{u}) ^< κ := by
    intro x
    rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
    let ν := max μ #(Iio x)
    have hν_inf : ℵ₀ ≤ ν := hμ_inf.trans (le_max_left _ _)
    calc #(Iio x) ^ μ ≤ ν ^ μ := power_le_power_right (le_max_right _ _)
      _ ≤ ν ^ ν := power_le_power_left (aleph0_pos.trans_le hν_inf).ne' (le_max_left _ _)
      _ = (2 : Cardinal.{u}) ^ ν := power_self_eq hν_inf
      _ ≤ (2 : Cardinal.{u}) ^< κ := le_powerlt 2 (max_lt hμ_lt
          ((Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
            (mk_ord_toType κ)))
  calc κ ^ θ ≤ κ ^ μ := power_le_power_left (aleph0_pos.trans h0).ne' (le_max_right ℵ₀ θ)
    _ = #(μ.ord.ToType → κ.ord.ToType) := by
        rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
    _ ≤ #(Σ x : κ.ord.ToType, μ.ord.ToType → Iio x) := mk_le_of_injective hinj
    _ = sum (fun x : κ.ord.ToType ↦ #(μ.ord.ToType → Iio x)) := mk_sigma _
    _ ≤ #κ.ord.ToType * ⨆ x : κ.ord.ToType, #(μ.ord.ToType → Iio x) := sum_le_mk_mul_iSup _
    _ ≤ ((2 : Cardinal.{u}) ^< κ) * ((2 : Cardinal.{u}) ^< κ) := by
        rw [mk_ord_toType]
        exact mul_le_mul' (self_le_two_powerlt κ) (ciSup_le' hpiece)
    _ = (2 : Cardinal.{u}) ^< κ := mul_eq_self (h0.le.trans (self_le_two_powerlt κ))

/-- **Jech's weak-power identity**: if $\kappa$ is regular and $2^\mu \le \kappa$ for every
$\mu < \kappa$, then $\kappa^{<\kappa} = \kappa$. -/
theorem powerlt_self_eq_of_isRegular_of_two_power_le {κ : Cardinal.{u}} (hκ : κ.IsRegular)
    (h2 : ∀ μ < κ, (2 : Cardinal.{u}) ^ μ ≤ κ) : κ ^< κ = κ := by
  rcases eq_or_lt_of_le hκ.aleph0_le with rfl | h0
  · exact powerlt_aleph0 le_rfl
  · rw [hκ.powerlt_self_eq_two_powerlt h0]
    exact le_antisymm (powerlt_le.2 h2) (self_le_two_powerlt κ)

/-- For every infinite cardinal $\mu \ge \aleph_0$, $(\mu^+)^{<\mu^+} = 2^\mu$. -/
theorem succ_powerlt_succ {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    (Order.succ μ) ^< Order.succ μ = (2 : Cardinal.{u}) ^ μ := by
  rw [powerlt_succ (Order.succ_ne_bot μ)]
  apply le_antisymm
  · calc (Order.succ μ) ^ μ ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ :=
          power_le_power_right (Order.succ_le_of_lt (cantor μ))
      _ = (2 : Cardinal.{u}) ^ (μ * μ) := power_mul.symm
      _ = (2 : Cardinal.{u}) ^ μ := by rw [mul_eq_self hμ]
  · rw [← power_self_eq hμ]
    exact power_le_power_right (Order.le_succ μ)

/-- For every infinite cardinal $\mu \ge \aleph_0$, $(\mu^+)^{<\mu^+} = \mu^+$ if and only if
$2^\mu = \mu^+$. -/
theorem succ_powerlt_succ_eq_succ_iff {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    (Order.succ μ) ^< Order.succ μ = Order.succ μ ↔
      (2 : Cardinal.{u}) ^ μ = Order.succ μ := by
  rw [succ_powerlt_succ hμ]

/-- Every weakly inaccessible cardinal $\kappa$ satisfies $\kappa^{<\kappa} = 2^{<\kappa}$. -/
theorem IsWeaklyInaccessible.powerlt_self_eq_two_powerlt {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) : κ ^< κ = (2 : Cardinal.{u}) ^< κ :=
  hκ.isRegular.powerlt_self_eq_two_powerlt hκ.aleph0_lt

/-- For every weakly inaccessible cardinal $\kappa$, $\kappa^{<\kappa} = \kappa$ if and only if
$2^{<\kappa} = \kappa$. -/
theorem IsWeaklyInaccessible.powerlt_self_eq_self_iff_two_powerlt_eq_self {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible) : κ ^< κ = κ ↔ (2 : Cardinal.{u}) ^< κ = κ := by
  rw [hκ.powerlt_self_eq_two_powerlt]

/-- Every strongly inaccessible cardinal (`Cardinal.IsInaccessible`) is weakly inaccessible. -/
theorem IsInaccessible.isWeaklyInaccessible {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    κ.IsWeaklyInaccessible :=
  ⟨hκ.aleph0_lt, hκ.isRegular, hκ.isSuccLimit⟩

/-- Every strongly inaccessible cardinal $\kappa$ satisfies $2^{<\kappa} = \kappa$. -/
theorem IsInaccessible.two_powerlt_eq {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    (2 : Cardinal.{u}) ^< κ = κ :=
  le_antisymm (powerlt_le.2 fun _ hθ ↦ (hκ.isStrongLimit.isStrongPrelimit hθ).le)
    (self_le_two_powerlt κ)

/-- Every strongly inaccessible cardinal $\kappa$ satisfies $\kappa^{<\kappa} = \kappa$. -/
theorem IsInaccessible.powerlt_self_eq {κ : Cardinal.{u}} (hκ : κ.IsInaccessible) :
    κ ^< κ = κ := by
  rw [hκ.isWeaklyInaccessible.powerlt_self_eq_two_powerlt, hκ.two_powerlt_eq]

/-- A cardinal $\kappa$ is strongly inaccessible if and only if it is weakly inaccessible and a
strong limit cardinal. -/
theorem isInaccessible_iff_isWeaklyInaccessible_and_isStrongLimit {κ : Cardinal.{u}} :
    κ.IsInaccessible ↔ κ.IsWeaklyInaccessible ∧ κ.IsStrongLimit := by
  rw [isInaccessible_def, isWeaklyInaccessible_iff]
  exact ⟨fun ⟨h0, hreg, hstr⟩ ↦ ⟨⟨h0, hreg, hstr.isSuccLimit⟩, hstr⟩,
    fun ⟨⟨h0, hreg, _⟩, hstr⟩ ↦ ⟨h0, hreg, hstr⟩⟩

/-- The universe cardinal `Cardinal.univ.{u, v}` (and in particular `Cardinal.univ.{u, u + 1}`) is
weakly inaccessible, providing a positive witness for `Cardinal.IsWeaklyInaccessible`. -/
theorem IsWeaklyInaccessible.univ : IsWeaklyInaccessible Cardinal.univ.{u, v} :=
  IsInaccessible.univ.isWeaklyInaccessible

/-- Zero is not weakly inaccessible. -/
theorem not_isWeaklyInaccessible_zero : ¬ IsWeaklyInaccessible (0 : Cardinal.{u}) :=
  fun h ↦ h.ne_zero rfl

/-- No finite cardinal $n \in \mathbb{N}$ is weakly inaccessible. -/
theorem not_isWeaklyInaccessible_natCast (n : ℕ) : ¬ IsWeaklyInaccessible (n : Cardinal.{u}) :=
  fun h ↦ (natCast_lt_aleph0.trans h.aleph0_lt).false

/-- $\aleph_0$ is not weakly inaccessible. -/
theorem not_isWeaklyInaccessible_aleph0 : ¬ IsWeaklyInaccessible (ℵ₀ : Cardinal.{u}) :=
  fun h ↦ h.aleph0_lt.false

/-- No successor cardinal $\mu^+$ is weakly inaccessible. -/
theorem not_isWeaklyInaccessible_succ (μ : Cardinal.{u}) :
    ¬ IsWeaklyInaccessible (Order.succ μ) :=
  fun h ↦ Order.not_isSuccLimit_succ μ h.isSuccLimit

/-- If $\theta \mapsto 2^\theta$ is not eventually constant below $\kappa$, then
$2^{\theta_0} < 2^{<\kappa}$ for every $\theta_0 < \kappa$. -/
theorem two_power_lt_two_powerlt_of_not_eventuallyConst {κ : Cardinal.{u}}
    (hnot : ∀ θ₀ < κ, ∃ θ < κ, θ₀ ≤ θ ∧ (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^ θ)
    {θ₀ : Cardinal.{u}} (hθ₀ : θ₀ < κ) :
    (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^< κ := by
  obtain ⟨θ, hθ, _, hlt⟩ := hnot θ₀ hθ₀
  exact hlt.trans_le (le_powerlt 2 hθ)

/-- If $\theta \mapsto 2^\theta$ is not eventually constant below $\kappa$, then
$\mathrm{cf}(2^{<\kappa}) \le \kappa$. -/
theorem cof_ord_two_powerlt_le_of_not_eventuallyConst {κ : Cardinal.{u}}
    (hnot : ∀ θ₀ < κ, ∃ θ < κ, θ₀ ≤ θ ∧ (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^ θ) :
    ((2 : Cardinal.{u}) ^< κ).ord.cof ≤ κ := by
  by_contra! hlt
  let e := (equivShrink.{u} (Iio κ)).symm
  have hcard : #(Shrink.{u} (Iio κ)) ≤ κ := by
    have htype : ∀ x : Shrink.{u} (Iio κ),
        (e x).val.ord < Ordinal.type (· < · : κ.ord.ToType → κ.ord.ToType → Prop) := by
      intro x
      rw [Ordinal.type_toType]
      exact ord_lt_ord.mpr (e x).property
    choose g hg using fun x ↦
      Ordinal.typein_surj (· < · : κ.ord.ToType → κ.ord.ToType → Prop) (htype x)
    have hinj : Injective g := by
      intro x y hxy
      have h1 : (e x).val.ord = (e y).val.ord := by rw [← hg x, ← hg y, hxy]
      exact e.injective (Subtype.ext (ord_injective h1))
    calc #(Shrink.{u} (Iio κ)) ≤ #κ.ord.ToType := mk_le_of_injective hinj
      _ = κ := by rw [mk_toType, card_ord]
  have hlt_sup : (⨆ x : Shrink.{u} (Iio κ),
      (2 : Cardinal.{u}) ^ ((e x).val : Cardinal.{u})) < (2 : Cardinal.{u}) ^< κ :=
    iSup_lt_of_lt_cof_ord (hcard.trans_lt hlt)
      fun x ↦ two_power_lt_two_powerlt_of_not_eventuallyConst hnot (e x).property
  have hle_sup : (2 : Cardinal.{u}) ^< κ ≤
      ⨆ x : Shrink.{u} (Iio κ), (2 : Cardinal.{u}) ^ ((e x).val : Cardinal.{u}) := by
    rw [powerlt_le]
    intro θ hθ
    have h1 := le_ciSup
      (f := fun x : Shrink.{u} (Iio κ) ↦ (2 : Cardinal.{u}) ^ ((e x).val : Cardinal.{u}))
      bddAbove_of_small (e.symm ⟨θ, hθ⟩)
    simpa only [Equiv.apply_symm_apply] using h1
  exact hlt_sup.not_ge hle_sup

/-- **König's cofinality bound**: if $\kappa$ is weakly inaccessible and $\theta \mapsto 2^\theta$
is not eventually constant below $\kappa$, then $2^{<\kappa} < 2^\kappa$. -/
theorem IsWeaklyInaccessible.two_powerlt_lt_two_power_of_not_eventuallyConst {κ : Cardinal.{u}}
    (hκ : κ.IsWeaklyInaccessible)
    (hnot : ∀ θ₀ < κ, ∃ θ < κ, θ₀ ≤ θ ∧ (2 : Cardinal.{u}) ^ θ₀ < (2 : Cardinal.{u}) ^ θ) :
    (2 : Cardinal.{u}) ^< κ < (2 : Cardinal.{u}) ^ κ := by
  refine lt_of_le_of_ne (two_powerlt_le_two_power κ) fun heq ↦ ?_
  have hcof1 : ((2 : Cardinal.{u}) ^< κ).ord.cof ≤ κ :=
    cof_ord_two_powerlt_le_of_not_eventuallyConst hnot
  have hcof2 : κ < ((2 : Cardinal.{u}) ^ κ).ord.cof :=
    lt_cof_ord_power hκ.aleph0_le one_lt_two
  rw [heq] at hcof1
  exact hcof1.not_gt hcof2

end JechAndInaccessible

/-! ### Continuum cofinality identity and Silver–Bukovský–Hechler exponentiation under SCH -/

section SingularCardinalsHypothesis

private lemma exists_cofinal_toType_card_eq_cof_ord {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ∃ C : Set μ.ord.ToType, (∀ a : μ.ord.ToType, ∃ x : C, a < x.val) ∧ #C = μ.ord.cof := by
  have : NoMaxOrder μ.ord.ToType := by
    rw [← Ordinal.isSuccPrelimit_type_lt_iff, Ordinal.type_toType]
    exact (isSuccLimit_ord hμ).isSuccPrelimit
  obtain ⟨C, hC, hC_type⟩ := Ordinal.exists_ord_cof_eq μ.ord.ToType
  refine ⟨C, fun a ↦ ?_, ?_⟩
  · obtain ⟨b, hab⟩ := exists_gt a
    obtain ⟨c, hcC, hbc⟩ := hC b
    exact ⟨⟨c, hcC⟩, hab.trans_le hbc⟩
  · rw [← Ordinal.card_type (· < · : C → C → Prop), hC_type, Ordinal.cof_toType, card_ord]

private lemma aleph0_le_cof_ord_of_aleph0_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    ℵ₀ ≤ μ.ord.cof :=
  Ordinal.aleph0_le_cof_iff.mpr (Ordinal.one_lt_cof_iff.mpr (isSuccLimit_ord hμ))

/-- **Continuum cofinality identity**: for every infinite cardinal $\mu \ge \aleph_0$,
$2^\mu = (2^{<\mu})^{\mathrm{cf}(\mu)}$. -/
theorem two_power_eq_two_powerlt_power_cof_ord {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    (2 : Cardinal.{u}) ^ μ = ((2 : Cardinal.{u}) ^< μ) ^ μ.ord.cof := by
  apply le_antisymm
  · obtain ⟨C, hC_gt, hC_mk⟩ := exists_cofinal_toType_card_eq_cof_ord hμ
    let φ : Set μ.ord.ToType → ∀ x : C, Set (Iio x.val) := fun X x ↦ Subtype.val ⁻¹' X
    have hφ : Injective φ := by
      intro X Y hXY
      ext a
      obtain ⟨x, hax⟩ := hC_gt a
      exact Set.ext_iff.mp (congr_fun hXY x) ⟨a, hax⟩
    have hpiece : ∀ x : C, #(Set (Iio x.val)) ≤ (2 : Cardinal.{u}) ^< μ := fun x ↦ by
      rw [mk_set]
      exact le_powerlt 2
        ((Cardinal.mk_Iio_lt x.val (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType μ))
    calc (2 : Cardinal.{u}) ^ μ = #(Set μ.ord.ToType) := by rw [mk_set, mk_ord_toType]
      _ ≤ #(∀ x : C, Set (Iio x.val)) := mk_le_of_injective hφ
      _ = prod (fun x : C ↦ #(Set (Iio x.val))) := mk_pi _
      _ ≤ prod (fun _ : C ↦ (2 : Cardinal.{u}) ^< μ) := prod_le_prod _ _ hpiece
      _ = ((2 : Cardinal.{u}) ^< μ) ^ μ.ord.cof := by
          simp only [prod_const, Cardinal.lift_id, hC_mk]
  · calc ((2 : Cardinal.{u}) ^< μ) ^ μ.ord.cof
      _ ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ.ord.cof :=
          power_le_power_right (two_powerlt_le_two_power μ)
      _ ≤ ((2 : Cardinal.{u}) ^ μ) ^ μ :=
          power_le_power_left (power_ne_zero μ two_ne_zero) (Ordinal.cof_ord_le μ)
      _ = (2 : Cardinal.{u}) ^ (μ * μ) := power_mul.symm
      _ = (2 : Cardinal.{u}) ^ μ := by rw [mul_eq_self hμ]

/-- Every strong limit cardinal $\mu$ satisfies $2^{<\mu} = \mu$. -/
theorem IsStrongLimit.two_powerlt_eq {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit) :
    (2 : Cardinal.{u}) ^< μ = μ :=
  le_antisymm (powerlt_le.2 fun _ hν ↦ (hμ.isStrongPrelimit hν).le) (self_le_two_powerlt μ)

/-- Every strong limit cardinal $\mu$ satisfies $2^\mu = \mu^{\mathrm{cf}(\mu)}$. -/
theorem IsStrongLimit.two_power_eq_power_cof_ord {μ : Cardinal.{u}} (hμ : μ.IsStrongLimit) :
    (2 : Cardinal.{u}) ^ μ = μ ^ μ.ord.cof := by
  rw [two_power_eq_two_powerlt_power_cof_ord hμ.aleph0_le, hμ.two_powerlt_eq]

/-- Every regular infinite cardinal $\mu$ satisfies the local Singular Cardinals Hypothesis
$\mathrm{SCH}(\mu)$ unconditionally in $\mathrm{ZFC}$. -/
theorem IsRegular.hasLocalSCH {μ : Cardinal.{u}} (hμ : μ.IsRegular) : μ.HasLocalSCH := by
  rw [hasLocalSCH_iff, hμ.cof_ord, power_self_eq hμ.aleph0_le,
    max_eq_right (Order.succ_le_of_lt (cantor μ))]

/-- Positive witness for `Cardinal.HasLocalSCH`: $\aleph_0$ satisfies local $\mathrm{SCH}$. -/
theorem hasLocalSCH_aleph0 : HasLocalSCH (ℵ₀ : Cardinal.{u}) :=
  isRegular_aleph0.hasLocalSCH

/-- Negative witness for `Cardinal.HasLocalSCH`: the finite cardinal $2$ does not satisfy local
$\mathrm{SCH}$ because $\mathrm{cf}(2) = 1$, $2^1 = 2$, and $\max(2^+, 2^1) = 3$. -/
theorem not_hasLocalSCH_two : ¬ HasLocalSCH (2 : Cardinal.{u}) := by
  rw [hasLocalSCH_iff]
  have hord : (2 : Cardinal.{u}).ord = (1 : Ordinal.{u}) + 1 := by
    rw [ord_ofNat, one_add_one_eq_two]
  have hcof : (2 : Cardinal.{u}).ord.cof = 1 := by
    rw [hord, Ordinal.cof_add_one]
  rw [hcof, power_one]
  have h2 : (2 : Cardinal.{u}) = ((2 : ℕ) : Cardinal.{u}) := rfl
  rw [h2, Cardinal.succ_natCast, ← Nat.cast_add_one, max_eq_left (Nat.cast_le.mpr (by decide))]
  exact fun h ↦ absurd (Nat.cast_injective h) (by decide)

/-- **König's lower bound**: for every infinite cardinal $\mu \ge \aleph_0$,
$\max(\mu^+, 2^{\mathrm{cf}(\mu)}) \le \mu^{\mathrm{cf}(\mu)}$. -/
theorem max_succ_two_power_cof_ord_le {μ : Cardinal.{u}} (hμ : ℵ₀ ≤ μ) :
    max (Order.succ μ) ((2 : Cardinal.{u}) ^ μ.ord.cof) ≤ μ ^ μ.ord.cof :=
  max_le (Order.succ_le_of_lt (lt_power_cof_ord hμ))
    (power_le_power_right (natCast_lt_aleph0.le.trans hμ))

/-- For every singular cardinal $\mu$, $\max(\mu^+, 2^{\mathrm{cf}(\mu)}) \le
\mu^{\mathrm{cf}(\mu)}$. -/
theorem IsSingular.max_succ_two_power_cof_ord_le {μ : Cardinal.{u}} (hμ : μ.IsSingular) :
    max (Order.succ μ) ((2 : Cardinal.{u}) ^ μ.ord.cof) ≤ μ ^ μ.ord.cof :=
  Cardinal.max_succ_two_power_cof_ord_le hμ.aleph0_le

/-- If $\mu$ is singular and $\mu \le 2^{\mathrm{cf}(\mu)}$, then strict inequality
$\mu < 2^{\mathrm{cf}(\mu)}$ holds unconditionally in $\mathrm{ZFC}$. -/
theorem IsSingular.lt_two_power_cof_ord_of_le {μ : Cardinal.{u}} (hμ : μ.IsSingular)
    (hle : μ ≤ (2 : Cardinal.{u}) ^ μ.ord.cof) :
    μ < (2 : Cardinal.{u}) ^ μ.ord.cof := by
  refine hle.lt_of_ne fun heq ↦ ?_
  have hcof_lt : μ.ord.cof < ((2 : Cardinal.{u}) ^ μ.ord.cof).ord.cof :=
    lt_cof_ord_power (aleph0_le_cof_ord_of_aleph0_le hμ.aleph0_le) one_lt_two
  rw [← heq] at hcof_lt
  exact hcof_lt.false

/-- If $\mu$ is singular and $\mu \le 2^{\mathrm{cf}(\mu)}$, then $\mathrm{SCH}(\mu)$ holds
unconditionally in $\mathrm{ZFC}$. -/
theorem IsSingular.hasLocalSCH_of_le_two_power_cof_ord {μ : Cardinal.{u}} (hμ : μ.IsSingular)
    (hle : μ ≤ (2 : Cardinal.{u}) ^ μ.ord.cof) : μ.HasLocalSCH := by
  rw [hasLocalSCH_iff]
  apply le_antisymm _ hμ.max_succ_two_power_cof_ord_le
  have hlt : μ < (2 : Cardinal.{u}) ^ μ.ord.cof := hμ.lt_two_power_cof_ord_of_le hle
  rw [max_eq_right (Order.succ_le_of_lt hlt)]
  calc μ ^ μ.ord.cof ≤ ((2 : Cardinal.{u}) ^ μ.ord.cof) ^ μ.ord.cof := power_le_power_right hle
    _ = (2 : Cardinal.{u}) ^ (μ.ord.cof * μ.ord.cof) := power_mul.symm
    _ = (2 : Cardinal.{u}) ^ μ.ord.cof := by
        rw [mul_eq_self (aleph0_le_cof_ord_of_aleph0_le hμ.aleph0_le)]

/-- Global $\mathrm{SCH}$ holds if and only if $\kappa^{\mathrm{cf}(\kappa)} = \kappa^+$ for every
singular cardinal $\kappa$ satisfying $2^{\mathrm{cf}(\kappa)} < \kappa$. -/
theorem singularCardinalsHypothesis_iff_forall_two_power_cof_ord_lt :
    SingularCardinalsHypothesis.{u} ↔
      ∀ κ : Cardinal.{u}, κ.IsSingular → (2 : Cardinal.{u}) ^ κ.ord.cof < κ →
        κ ^ κ.ord.cof = Order.succ κ := by
  refine ⟨fun hSCH κ hκ hlt ↦ ?_, fun H μ hμ ↦ ?_⟩
  · have hlocal := hasLocalSCH_iff.mp (hSCH κ hκ)
    rwa [max_eq_left (hlt.le.trans (Order.le_succ κ))] at hlocal
  · rcases le_or_gt μ ((2 : Cardinal.{u}) ^ μ.ord.cof) with hle | hlt
    · exact hμ.hasLocalSCH_of_le_two_power_cof_ord hle
    · rw [hasLocalSCH_iff, max_eq_left (hlt.le.trans (Order.le_succ μ))]
      exact H μ hμ hlt

/-- For infinite cardinals $\kappa, \lambda \ge \aleph_0$ with $\kappa \le 2^\lambda$,
$\kappa^\lambda = 2^\lambda$ unconditionally in $\mathrm{ZFC}$. -/
theorem power_eq_two_power_of_le {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam)
    (hle : κ ≤ (2 : Cardinal.{u}) ^ lam) :
    κ ^ lam = (2 : Cardinal.{u}) ^ lam := by
  have h2 : (2 : Cardinal.{u}) ≤ κ := natCast_lt_aleph0.le.trans hκ
  refine le_antisymm ?_ (power_le_power_right h2)
  calc κ ^ lam ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam := power_le_power_right hle
    _ = (2 : Cardinal.{u}) ^ (lam * lam) := power_mul.symm
    _ = (2 : Cardinal.{u}) ^ lam := by rw [mul_eq_self hlam]

private lemma sbh_aux (hSCH : SingularCardinalsHypothesis.{u}) {lam : Cardinal.{u}}
    (hlam : ℵ₀ ≤ lam) :
    ∀ κ : Cardinal.{u}, (2 : Cardinal.{u}) ^ lam < κ →
      (lam < κ.ord.cof → κ ^ lam = κ) ∧ (κ.ord.cof ≤ lam → κ ^ lam = Order.succ κ) := by
  intro κ
  induction κ using WellFoundedLT.induction with | ind κ IH =>
  intro hlt
  have hκ_inf : ℵ₀ ≤ κ := hlam.trans ((cantor lam).le.trans hlt.le)
  have hκ_ne : κ ≠ 0 := (aleph0_pos.trans_le hκ_inf).ne'
  have hlam_ne : lam ≠ 0 := (aleph0_pos.trans_le hlam).ne'
  have h1_le_lam : (1 : Cardinal.{u}) ≤ lam := one_lt_aleph0.le.trans hlam
  have hsub : ∀ ν < κ, ν ^ lam ≤ κ := by
    intro ν hν
    rcases eq_or_ne ν 0 with rfl | _
    · simp [hlam_ne]
    rcases le_or_gt ν ((2 : Cardinal.{u}) ^ lam) with hν_le | hν_gt
    · calc ν ^ lam ≤ ((2 : Cardinal.{u}) ^ lam) ^ lam := power_le_power_right hν_le
        _ = (2 : Cardinal.{u}) ^ (lam * lam) := power_mul.symm
        _ = (2 : Cardinal.{u}) ^ lam := by rw [mul_eq_self hlam]
        _ ≤ κ := hlt.le
    · obtain ⟨ih1, ih2⟩ := IH ν hν hν_gt
      rcases lt_or_ge lam ν.ord.cof with hc | hc
      · exact (ih1 hc).le.trans hν.le
      · exact (ih2 hc).le.trans (Order.succ_le_of_lt hν)
  refine ⟨fun hcof ↦ ?_, fun hcof ↦ ?_⟩
  · refine le_antisymm ?_ (by simpa only [power_one] using power_le_power_left hκ_ne h1_le_lam)
    choose a ha using fun f : lam.ord.ToType → κ.ord.ToType ↦ exists_not_cofinal_bound hcof f
    let Φ : (lam.ord.ToType → κ.ord.ToType) → Σ x : κ.ord.ToType, lam.ord.ToType → Iio x :=
      fun f ↦ ⟨a f, fun b ↦ ⟨f b, ha f b⟩⟩
    have hinj : Injective Φ := fun f g hfg ↦
      funext fun b ↦ congr_arg
        (fun p : Σ x : κ.ord.ToType, lam.ord.ToType → Iio x ↦ (p.2 b).val) hfg
    have hpiece : ∀ x : κ.ord.ToType, #(lam.ord.ToType → Iio x) ≤ κ := fun x ↦ by
      rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType]
      exact hsub #(Iio x)
        ((Cardinal.mk_Iio_lt x (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
    calc κ ^ lam = #(lam.ord.ToType → κ.ord.ToType) := by
          rw [mk_arrow, Cardinal.lift_id, Cardinal.lift_id, mk_ord_toType, mk_ord_toType]
      _ ≤ #(Σ x : κ.ord.ToType, lam.ord.ToType → Iio x) := mk_le_of_injective hinj
      _ = sum (fun x : κ.ord.ToType ↦ #(lam.ord.ToType → Iio x)) := mk_sigma _
      _ ≤ #κ.ord.ToType * ⨆ x : κ.ord.ToType, #(lam.ord.ToType → Iio x) := sum_le_mk_mul_iSup _
      _ ≤ κ * κ := by rw [mk_ord_toType]; exact mul_le_mul' le_rfl (ciSup_le' hpiece)
      _ = κ := mul_eq_self hκ_inf
  · let θ := κ.ord.cof
    have hθ_lt : θ < κ := hcof.trans_lt ((cantor lam).trans hlt)
    have hκ_sing : κ.IsSingular := ⟨hκ_inf, hθ_lt.ne⟩
    have h2θ_lt : (2 : Cardinal.{u}) ^ θ < κ :=
      (power_le_power_left two_ne_zero hcof).trans_lt hlt
    have hκθ : κ ^ θ = Order.succ κ :=
      singularCardinalsHypothesis_iff_forall_two_power_cof_ord_lt.mp hSCH κ hκ_sing h2θ_lt
    refine le_antisymm ?_ (hκθ ▸ power_le_power_left hκ_ne hcof)
    obtain ⟨C, hC_gt, hC_mk⟩ := exists_cofinal_toType_card_eq_cof_ord hκ_inf
    choose c hc using hC_gt
    let ι : κ.ord.ToType → Σ x : C, Iio x.val := fun a ↦ ⟨c a, ⟨a, hc a⟩⟩
    have hι : Injective ι := fun a b hab ↦
      congr_arg (fun p : Σ x : C, Iio x.val ↦ p.2.val) hab
    let ν : C → Cardinal.{u} := fun x ↦ Order.succ #(Iio x.val)
    have hκ_le_prod : κ ≤ prod ν := by
      have hle_sum : κ ≤ sum (fun x : C ↦ #(Iio x.val)) :=
        (mk_ord_toType κ).symm.trans_le ((mk_le_of_injective hι).trans_eq (mk_sigma _))
      exact hle_sum.trans (sum_lt_prod _ _ fun x ↦ Order.lt_succ _).le
    have hν_lt : ∀ x : C, ν x < κ := fun x ↦
      hκ_sing.isSuccLimit.succ_lt
        ((Cardinal.mk_Iio_lt x.val (by rw [mk_ord_toType, Ordinal.type_toType])).trans_eq
          (mk_ord_toType κ))
    let e : (lam.out → ∀ x : C, (ν x).out) ≃ (∀ x : C, lam.out → (ν x).out) :=
      ⟨fun f x b ↦ f b x, fun g b x ↦ g x b, fun _ ↦ rfl, fun _ ↦ rfl⟩
    have hprod_eq : prod ν = #(∀ x : C, (ν x).out) := by
      rw [mk_pi]
      simp only [mk_out]
    have hprod_pow : (prod ν) ^ lam = prod (fun x : C ↦ (ν x) ^ lam) := by
      calc (prod ν) ^ lam
        _ = #(∀ x : C, (ν x).out) ^ #lam.out := by rw [hprod_eq, mk_out]
        _ = #(lam.out → ∀ x : C, (ν x).out) := (power_def _ _).symm
        _ = #(∀ x : C, lam.out → (ν x).out) := mk_congr e
        _ = prod (fun x : C ↦ #(lam.out → (ν x).out)) := mk_pi _
        _ = prod (fun x : C ↦ (ν x) ^ lam) := by simp_rw [← power_def, mk_out]
    calc κ ^ lam ≤ (prod ν) ^ lam := power_le_power_right hκ_le_prod
      _ = prod (fun x : C ↦ (ν x) ^ lam) := hprod_pow
      _ ≤ prod (fun _ : C ↦ κ) := prod_le_prod _ _ fun x ↦ hsub (ν x) (hν_lt x)
      _ = κ ^ θ := by simp only [prod_const, Cardinal.lift_id, hC_mk]; rfl
      _ = Order.succ κ := hκθ

/-- **Silver–Bukovský–Hechler exponentiation (high-cofinality branch)**: under global
$\mathrm{SCH}$, if $\aleph_0 \le \lambda$, $2^\lambda < \kappa$, and
$\lambda < \mathrm{cf}(\kappa)$, then $\kappa^\lambda = \kappa$. -/
theorem SingularCardinalsHypothesis.power_eq_self_of_lt_cof_ord
    (hSCH : SingularCardinalsHypothesis.{u}) {κ lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hlt : (2 : Cardinal.{u}) ^ lam < κ) (hcof : lam < κ.ord.cof) :
    κ ^ lam = κ :=
  (sbh_aux hSCH hlam κ hlt).1 hcof

/-- **Silver–Bukovský–Hechler exponentiation (low-cofinality branch)**: under global
$\mathrm{SCH}$, if $\aleph_0 \le \lambda$, $2^\lambda < \kappa$, and $\mathrm{cf}(\kappa) \le
\lambda$, then $\kappa^\lambda = \kappa^+$. -/
theorem SingularCardinalsHypothesis.power_eq_succ_of_cof_ord_le
    (hSCH : SingularCardinalsHypothesis.{u}) {κ lam : Cardinal.{u}} (hlam : ℵ₀ ≤ lam)
    (hlt : (2 : Cardinal.{u}) ^ lam < κ) (hcof : κ.ord.cof ≤ lam) :
    κ ^ lam = Order.succ κ :=
  (sbh_aux hSCH hlam κ hlt).2 hcof

/-- **Silver–Bukovský–Hechler cardinal exponentiation formula**: under global $\mathrm{SCH}$, for
all infinite cardinals $\kappa, \lambda \ge \aleph_0$, $\kappa^\lambda$ equals $2^\lambda$ when
$\kappa \le 2^\lambda$, $\kappa$ when $2^\lambda < \kappa$ and $\lambda < \mathrm{cf}(\kappa)$, and
$\kappa^+$ when $2^\lambda < \kappa$ and $\mathrm{cf}(\kappa) \le \lambda$. -/
theorem SingularCardinalsHypothesis.power_eq (hSCH : SingularCardinalsHypothesis.{u})
    {κ lam : Cardinal.{u}} (hκ : ℵ₀ ≤ κ) (hlam : ℵ₀ ≤ lam) :
    κ ^ lam =
      if κ ≤ (2 : Cardinal.{u}) ^ lam then (2 : Cardinal.{u}) ^ lam
      else if lam < κ.ord.cof then κ
      else Order.succ κ := by
  split_ifs with hle hcof
  · exact power_eq_two_power_of_le hκ hlam hle
  · exact hSCH.power_eq_self_of_lt_cof_ord hlam (lt_of_not_ge hle) hcof
  · exact hSCH.power_eq_succ_of_cof_ord_le hlam (lt_of_not_ge hle) (le_of_not_gt hcof)

/-- The Generalized Continuum Hypothesis ($\forall \nu \ge \aleph_0,\; 2^\nu = \nu^+$) implies the
global Singular Cardinals Hypothesis. -/
theorem singularCardinalsHypothesis_of_gch
    (hgch : ∀ ν : Cardinal.{u}, ℵ₀ ≤ ν → (2 : Cardinal.{u}) ^ ν = Order.succ ν) :
    SingularCardinalsHypothesis.{u} := by
  rw [singularCardinalsHypothesis_iff_forall_two_power_cof_ord_lt]
  intro κ hκ _
  apply le_antisymm
  · calc κ ^ κ.ord.cof ≤ κ ^ κ := power_le_power_left hκ.pos.ne' (Ordinal.cof_ord_le κ)
      _ = (2 : Cardinal.{u}) ^ κ := power_self_eq hκ.aleph0_le
      _ = Order.succ κ := hgch κ hκ.aleph0_le
  · exact Order.succ_le_of_lt (lt_power_cof_ord hκ.aleph0_le)

end SingularCardinalsHypothesis

end Cardinal
