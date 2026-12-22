module

public import TauCeti.GroupTheory.Perm.Cycle.Enumeration
public import PaperLib.GroupTheory.Perm.CycleCount.Basic
public import Mathlib.Basic.Denumerable

/-!
# Conjugacy Classification and Canonical Cycle Realization

This module classifies conjugacy in `Equiv.Perm α` by cycle counts on arbitrary, countable, and
uncountable carriers, and constructs canonical realizations of arbitrary cycle-count functions
`C : Option ℕ+ → ℕ∞`:

1. **Conjugacy classification**: `Equiv.Perm.isConj_iff_cardinalCycleCount_eq` (for arbitrary
   carriers `α`), `Equiv.Perm.isConj_iff_cycleEncard_eq` (under `[Countable α]`),
   `Equiv.Perm.exists_equiv_permCongr_eq_of_cardinalCycleCount_eq`, and the uncountable
   counterexample `Equiv.Perm.exists_uncountable_cycleEncard_eq_not_isConj` showing why countability
   cannot be dropped when using `ℕ∞`-valued cycle counts.
2. **Canonical cycle atoms and carriers**: `Equiv.Perm.CycleAtom`, `Equiv.Perm.cycleAtomPerm`,
   `Equiv.Perm.CycleIndex`, `Equiv.Perm.CycleCountCarrier`, `Equiv.Perm.cycleCountCarrierPerm`,
   together with exact cycle-count, cardinality, finiteness, and fixed-point formulas.
3. **Countable and standard-carrier realizations**:
   `Equiv.Perm.exists_countable_perm_cycleEncard_eq`,
   `Equiv.Perm.exists_nonempty_countable_perm_cycleEncard_eq`,
   `Equiv.Perm.exists_fin_perm_cycleEncard_eq`, `Equiv.Perm.exists_pnat_perm_cycleEncard_eq`, and
   `Equiv.Perm.exists_nonempty_fin_or_pnat_perm_cycleEncard_eq`.

## Main declarations

- `Equiv.Perm.isConj_iff_cardinalCycleCount_eq`, `Equiv.Perm.isConj_iff_cycleEncard_eq`,
  `Equiv.Perm.exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq`,
  `Equiv.Perm.exists_equiv_permCongr_eq_of_cardinalCycleCount_eq`,
  `Equiv.Perm.exists_uncountable_cycleEncard_eq_not_isConj`: conjugacy criteria and failure of
  `ℕ∞`-classification on uncountable sets.
- `Equiv.Perm.CycleAtom`, `Equiv.Perm.cycleAtomPerm`, `Equiv.Perm.CycleIndex`,
  `Equiv.Perm.CycleCountCarrier`, `Equiv.Perm.cycleCountCarrierPerm`,
  `Equiv.Perm.finite_cycleCountCarrier_iff`, `Equiv.Perm.infinite_cycleCountCarrier_iff`,
  `Equiv.Perm.card_cycleCountCarrier_of_none_eq_zero`: canonical disjoint-union realization of any
  multiplicity function `C : Option ℕ+ → ℕ∞`.
- `Equiv.Perm.exists_countable_perm_cycleEncard_eq`,
  `Equiv.Perm.exists_nonempty_countable_perm_cycleEncard_eq`,
  `Equiv.Perm.exists_fin_perm_cycleEncard_eq`, `Equiv.Perm.exists_pnat_perm_cycleEncard_eq`,
  `Equiv.Perm.exists_nonempty_fin_or_pnat_perm_cycleEncard_eq`: existence of permutations realizing
  any prescribed `ℕ∞`-valued cycle-count function on countable, finite, or `ℕ+` carriers.

## References

* Melvyn B. Nathanson, *Arithmetic functions and fixed points of powers of permutations*,
  arXiv:2206.04021 (2022) (source licensed under CC BY 4.0).
-/

@[expose] public section

namespace Equiv.Perm

section ConjugacyClassification

private noncomputable def orbitQuotientEquivSigmaOrbitClassSet {α : Type*} (σ : Perm α) :
    OrbitQuotient σ ≃ Σ L : Option ℕ+, σ.orbitClassSet L where
  toFun o := ⟨orbitLength σ o, ⟨o, rfl⟩⟩
  invFun p := p.2.val
  left_inv _ := rfl
  right_inv := fun ⟨_, ⟨_, rfl⟩⟩ ↦ rfl

private lemma minimalPeriod_out_eq {α β : Type*} (σ : Perm α) (τ : Perm β)
    (o : OrbitQuotient σ) (q : OrbitQuotient τ) (hq : orbitLength τ q = orbitLength σ o) :
    Function.minimalPeriod τ (Quotient.out q) = Function.minimalPeriod σ (Quotient.out o) := by
  have ho : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
  have hq' : mkOrbitQuotient τ (Quotient.out q) = q := Quotient.out_eq q
  cases h : orbitLength σ o with
  | none =>
    rw [h] at hq
    rw [← ho, orbitLength_mkOrbitQuotient_eq_none_iff] at h
    rw [← hq', orbitLength_mkOrbitQuotient_eq_none_iff] at hq
    exact hq.trans h.symm
  | some ℓ =>
    rw [h] at hq
    rw [← ho, orbitLength_mkOrbitQuotient_eq_some_iff] at h
    rw [← hq', orbitLength_mkOrbitQuotient_eq_some_iff] at hq
    exact hq.trans h.symm

private lemma minimalPeriod_eq_of_pos {α : Type*} (σ : Perm α) (x : α) {d : ℕ}
    (hd : 0 < d) (hper : (σ ^ d) x = x) (hlt : ∀ m, 0 < m → m < d → (σ ^ m) x ≠ x) :
    Function.minimalPeriod σ x = d := by
  have hp : Function.IsPeriodicPt σ d x := by
    simpa [Function.IsPeriodicPt, Function.IsFixedPt, ← coe_pow] using hper
  have hpos : 0 < Function.minimalPeriod σ x := hp.minimalPeriod_pos hd
  refine le_antisymm (hp.minimalPeriod_le hd) (le_of_not_gt fun hlt' ↦ ?_)
  exact hlt _ hpos hlt' (pow_minimalPeriod σ x)

private lemma finCongr_finRotate {d₁ d₂ : ℕ} (hd : d₁ = d₂) (r : Fin d₁) :
    _root_.finCongr hd (finRotate d₁ r) = finRotate d₂ (_root_.finCongr hd r) := by
  subst hd
  rfl

private noncomputable def orbitAnchorEquiv {α β : Type*} (σ : Perm α) (τ : Perm β)
    {x₀ : α} {y₀ : β} (hd : Function.minimalPeriod τ y₀ = Function.minimalPeriod σ x₀) :
    σ.orbitSet x₀ ≃ τ.orbitSet y₀ := by
  classical
  exact if h0 : Function.minimalPeriod σ x₀ = 0 then
    (orbitSetEquivInt h0).symm.trans (orbitSetEquivInt (hd.trans h0))
  else
    let hpos₁ : 0 < Function.minimalPeriod σ x₀ := Nat.pos_of_ne_zero h0
    let hpos₂ : 0 < Function.minimalPeriod τ y₀ := hd ▸ hpos₁
    (orbitSetEquivFin hpos₁).symm.trans ((_root_.finCongr hd.symm).trans (orbitSetEquivFin hpos₂))

private lemma orbitAnchorEquiv_apply_perm {α β : Type*} (σ : Perm α) (τ : Perm β)
    {x₀ : α} {y₀ : β} (hd : Function.minimalPeriod τ y₀ = Function.minimalPeriod σ x₀)
    {x : α} (hx : x ∈ σ.orbitSet x₀)
    (hσx : σ x ∈ σ.orbitSet x₀ := sameCycle_apply_right.mpr hx) :
    (orbitAnchorEquiv σ τ hd ⟨σ x, hσx⟩ : β) =
      τ (orbitAnchorEquiv σ τ hd ⟨x, hx⟩ : β) := by
  classical
  by_cases h0 : Function.minimalPeriod σ x₀ = 0
  · have heq : orbitAnchorEquiv σ τ hd =
        (orbitSetEquivInt h0).symm.trans (orbitSetEquivInt (hd.trans h0)) := by
      simp [orbitAnchorEquiv, h0]
    rw [heq]
    set z : σ.orbitSet x₀ := ⟨x, hx⟩
    obtain ⟨k, hk⟩ := (orbitSetEquivInt h0).surjective z
    have hzx : x = (orbitSetEquivInt h0 k : α) := congrArg Subtype.val hk.symm
    have hstep : (⟨σ x, hσx⟩ : σ.orbitSet x₀) = orbitSetEquivInt h0 (k + 1) := by
      apply Subtype.ext
      change σ x = (orbitSetEquivInt h0 (k + 1) : α)
      rw [hzx]
      exact apply_orbitSetEquivInt h0 k
    have hsymm : ∀ m : ℤ, (orbitSetEquivInt h0).symm (orbitSetEquivInt h0 m) = m :=
      fun m ↦ (orbitSetEquivInt h0).symm_apply_apply m
    simp only [Equiv.trans_apply, hstep, ← hk, hsymm]
    exact (apply_orbitSetEquivInt (hd.trans h0) k).symm
  · have hpos₁ : 0 < Function.minimalPeriod σ x₀ := Nat.pos_of_ne_zero h0
    have hpos₂ : 0 < Function.minimalPeriod τ y₀ := hd ▸ hpos₁
    have heq : orbitAnchorEquiv σ τ hd =
        (orbitSetEquivFin hpos₁).symm.trans
          ((_root_.finCongr hd.symm).trans (orbitSetEquivFin hpos₂)) := by
      simp [orbitAnchorEquiv, h0]
    rw [heq]
    set z : σ.orbitSet x₀ := ⟨x, hx⟩
    obtain ⟨r, hr⟩ := (orbitSetEquivFin hpos₁).surjective z
    have hzx : x = (orbitSetEquivFin hpos₁ r : α) := congrArg Subtype.val hr.symm
    have hstep : (⟨σ x, hσx⟩ : σ.orbitSet x₀) = orbitSetEquivFin hpos₁ (finRotate _ r) := by
      apply Subtype.ext
      change σ x = (orbitSetEquivFin hpos₁ (finRotate _ r) : α)
      rw [hzx]
      exact apply_orbitSetEquivFin hpos₁ r
    have hsymm : ∀ s : Fin (Function.minimalPeriod σ x₀),
        (orbitSetEquivFin hpos₁).symm (orbitSetEquivFin hpos₁ s) = s :=
      fun s ↦ (orbitSetEquivFin hpos₁).symm_apply_apply s
    simp only [Equiv.trans_apply, hstep, ← hr, hsymm, finCongr_finRotate]
    exact (apply_orbitSetEquivFin hpos₂ (_root_.finCongr hd.symm r)).symm

/-- Given permutations `σ : Perm α` and `τ : Perm β` (possibly across different universes) with
`Cardinal.lift` equality of `cardinalCycleCount`, there exists a bijection `e : α ≃ β` such that
`e.permCongr σ = τ`. -/
theorem exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq.{u, v} {α : Type u} {β : Type v}
    (σ : Perm α) (τ : Perm β)
    (h : ∀ L : Option ℕ+,
      Cardinal.lift.{v, u} (σ.cardinalCycleCount L) =
        Cardinal.lift.{u, v} (τ.cardinalCycleCount L)) :
    ∃ e : α ≃ β, e.permCongr σ = τ := by
  have hL : ∀ L : Option ℕ+, Nonempty (σ.orbitClassSet L ≃ τ.orbitClassSet L) := fun L ↦
    Cardinal.lift_mk_eq'.mp (h L)
  let φ : OrbitQuotient σ ≃ OrbitQuotient τ :=
    (orbitQuotientEquivSigmaOrbitClassSet σ).trans
      ((Equiv.sigmaCongrRight (fun L ↦ Classical.choice (hL L))).trans
        (orbitQuotientEquivSigmaOrbitClassSet τ).symm)
  have hlen : ∀ o : OrbitQuotient σ, orbitLength τ (φ o) = orbitLength σ o := by
    intro o
    exact (Classical.choice (hL (orbitLength σ o)) ⟨o, rfl⟩).property
  let ψ : ∀ o : OrbitQuotient σ,
      σ.orbitSet (Quotient.out o) ≃ τ.orbitSet (Quotient.out (φ o)) := fun o ↦
    orbitAnchorEquiv σ τ (minimalPeriod_out_eq σ τ o (φ o) (hlen o))
  let e : α ≃ β :=
    (equivSigmaCycleCarrier σ).trans
      ((Equiv.sigmaCongr φ ψ).trans (equivSigmaCycleCarrier τ).symm)
  refine ⟨e, ?_⟩
  apply (Equiv.Perm.ext fun y ↦ ?_)
  have hconj : ∀ x : α, e (σ x) = τ (e x) := by
    intro x
    let o := mkOrbitQuotient σ x
    have hout : mkOrbitQuotient σ (Quotient.out o) = o := Quotient.out_eq o
    have hx : x ∈ σ.orbitSet (Quotient.out o) := by
      rw [mem_orbitSet_iff, sameCycle_comm, ← mkOrbitQuotient_eq_iff, hout]
    have hσx : σ x ∈ σ.orbitSet (Quotient.out o) := sameCycle_apply_right.mpr hx
    have he_app : ∀ {y : α} (hy : y ∈ σ.orbitSet (Quotient.out o)),
        e y = (ψ o ⟨y, hy⟩ : β) := by
      intro y hy
      have hσy : equivSigmaCycleCarrier σ y = ⟨o, ⟨y, hy⟩⟩ :=
        (equivSigmaCycleCarrier σ).eq_symm_apply.mp
          (equivSigmaCycleCarrier_symm_apply σ ⟨o, ⟨y, hy⟩⟩).symm
      change (equivSigmaCycleCarrier τ).symm
        ((Equiv.sigmaCongr φ ψ) (equivSigmaCycleCarrier σ y)) = (ψ o ⟨y, hy⟩ : β)
      rw [hσy]
      exact equivSigmaCycleCarrier_symm_apply τ ⟨φ o, ψ o ⟨y, hy⟩⟩
    rw [he_app hσx, he_app hx]
    exact orbitAnchorEquiv_apply_perm σ τ (minimalPeriod_out_eq σ τ o (φ o) (hlen o)) hx hσx
  rw [Equiv.permCongr_apply, hconj, e.apply_symm_apply]

/-- Same-universe specialization: two permutations `σ : Perm α` and `τ : Perm β` are conjugated
by some bijection `e : α ≃ β` if and only if `σ.cardinalCycleCount = τ.cardinalCycleCount`. -/
theorem exists_equiv_permCongr_eq_of_cardinalCycleCount_eq.{u} {α β : Type u}
    (σ : Perm α) (τ : Perm β)
    (h : ∀ L : Option ℕ+, σ.cardinalCycleCount L = τ.cardinalCycleCount L) :
    ∃ e : α ≃ β, e.permCongr σ = τ :=
  exists_equiv_permCongr_eq_of_lift_cardinalCycleCount_eq σ τ fun L ↦ by rw [h L]

/-- Two permutations on an arbitrary type `α` are conjugate in `Perm α` if and only if they have
the same `cardinalCycleCount` at every length `L : Option ℕ+`. -/
theorem isConj_iff_cardinalCycleCount_eq {α : Type*} (σ τ : Perm α) :
    IsConj σ τ ↔ ∀ L : Option ℕ+, σ.cardinalCycleCount L = τ.cardinalCycleCount L := by
  constructor
  · rw [isConj_iff]
    rintro ⟨g, rfl⟩ L
    exact (cardinalCycleCount_conj g σ L).symm
  · intro h
    obtain ⟨g, hg⟩ := exists_equiv_permCongr_eq_of_cardinalCycleCount_eq σ τ h
    rw [isConj_iff]
    refine ⟨g, ?_⟩
    ext x
    simpa [Equiv.permCongr_apply] using congrArg (fun ρ : Perm α ↦ ρ x) hg

/-- On a countable type `α`, two permutations are conjugate in `Perm α` if and only if they have
the same extended-natural cycle counting function `cycleEncard`. -/
theorem isConj_iff_cycleEncard_eq {α : Type*} [Countable α] (σ τ : Perm α) :
    IsConj σ τ ↔ ∀ L : Option ℕ+, σ.cycleEncard L = τ.cycleEncard L := by
  rw [isConj_iff_cardinalCycleCount_eq]
  refine ⟨fun h L ↦ by rw [← toENat_cardinalCycleCount, ← toENat_cardinalCycleCount, h L],
    fun h L ↦ ?_⟩
  rw [cardinalCycleCount_eq_ofENat, cardinalCycleCount_eq_ofENat, h L]

private def natPairSwapPerm : Perm ℕ where
  toFun n := if Even n then n + 1 else n - 1
  invFun n := if Even n then n + 1 else n - 1
  left_inv n := by
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hn
      simp [hn, hodd]
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
      have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      simp [hn]
  right_inv n := by
    by_cases hn : Even n
    · have hodd : ¬ Even (n + 1) := by
        rw [Nat.even_add_one]
        exact not_not.mpr hn
      simp [hn, hodd]
    · obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
      have heven : Even (2 * k + 1 - 1) := ⟨k, by omega⟩
      simp [hn]

private lemma natPairSwapPerm_sq (n : ℕ) : (natPairSwapPerm ^ 2) n = n := by
  rw [pow_two, mul_apply]
  exact natPairSwapPerm.left_inv n

private lemma natPairSwapPerm_apply_ne (n : ℕ) : natPairSwapPerm n ≠ n := by
  change (if Even n then n + 1 else n - 1) ≠ n
  by_cases hn : Even n
  · rw [ite_eq_left hn]
    omega
  · rw [ite_eq_right hn]
    obtain ⟨k, rfl⟩ := Nat.not_even_iff_odd.mp hn
    omega

private lemma cycleEncard_natPairSwapPerm_two :
    natPairSwapPerm.cycleEncard (some (2 : ℕ+)) = ⊤ := by
  rw [cycleEncard_def, _root_.Set.encard_eq_top_iff]
  have hlen (n : ℕ) :
      orbitLength natPairSwapPerm (mkOrbitQuotient natPairSwapPerm n) = some (2 : ℕ+) := by
    rw [orbitLength_mkOrbitQuotient_eq_some_iff]
    refine minimalPeriod_eq_of_pos natPairSwapPerm n Nat.two_pos (natPairSwapPerm_sq n)
      fun m hm0 hm ↦ ?_
    have hm2 : m < 2 := hm
    have hm1 : m = 1 := by omega
    subst hm1
    simpa [coe_pow] using natPairSwapPerm_apply_ne n
  let f : ℕ → natPairSwapPerm.orbitClassSet (some (2 : ℕ+)) := fun k ↦
    ⟨mkOrbitQuotient natPairSwapPerm (2 * k), hlen (2 * k)⟩
  have hf : Function.Injective f := by
    intro a b hab
    have hsc : natPairSwapPerm.SameCycle (2 * a) (2 * b) := by
      simpa [f] using congrArg Subtype.val hab
    obtain ⟨m, hm⟩ := hsc
    have hpow : ∀ z : ℤ, ∀ x : ℕ, (natPairSwapPerm ^ z) x = x ∨
        (natPairSwapPerm ^ z) x = natPairSwapPerm x := by
      intro z x
      have hsq : natPairSwapPerm ^ (2 : ℤ) = 1 := Perm.ext natPairSwapPerm_sq
      rcases Int.emod_two_eq_zero_or_one z with hz | hz
      · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hz
        rw [hq, zpow_mul, hsq, one_zpow, one_apply]
        exact Or.inl rfl
      · have hdecomp : z = 2 * (z / 2) + 1 := by omega
        rw [hdecomp, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
        exact Or.inr rfl
    rcases hpow m (2 * a) with heq | heq <;> rw [heq] at hm
    · omega
    · simp [natPairSwapPerm] at hm
      omega
  exact _root_.Set.infinite_coe_iff.mp (Infinite.of_injective f hf)

private def bitZeroFlipPerm : Perm (ℕ → Bool) where
  toFun f n := if n = 0 then !(f 0) else f n
  invFun f n := if n = 0 then !(f 0) else f n
  left_inv f := funext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]
  right_inv f := funext fun n ↦ by
    by_cases hn : n = 0 <;> simp [hn]

private lemma bitZeroFlipPerm_sq (f : ℕ → Bool) : (bitZeroFlipPerm ^ 2) f = f := by
  rw [pow_two, mul_apply]
  exact bitZeroFlipPerm.left_inv f

private lemma bitZeroFlipPerm_apply_ne (f : ℕ → Bool) : bitZeroFlipPerm f ≠ f := by
  intro h
  have h0 := congrFun h 0
  simp [bitZeroFlipPerm] at h0

private lemma cycleEncard_bitZeroFlipPerm_two :
    bitZeroFlipPerm.cycleEncard (some (2 : ℕ+)) = ⊤ := by
  rw [cycleEncard_def, _root_.Set.encard_eq_top_iff]
  have hlen (f : ℕ → Bool) :
      orbitLength bitZeroFlipPerm (mkOrbitQuotient bitZeroFlipPerm f) = some (2 : ℕ+) := by
    rw [orbitLength_mkOrbitQuotient_eq_some_iff]
    refine minimalPeriod_eq_of_pos bitZeroFlipPerm f Nat.two_pos (bitZeroFlipPerm_sq f)
      fun m hm0 hm ↦ ?_
    have hm2 : m < 2 := hm
    have hm1 : m = 1 := by omega
    subst hm1
    simpa [coe_pow] using bitZeroFlipPerm_apply_ne f
  let g : ℕ → bitZeroFlipPerm.orbitClassSet (some (2 : ℕ+)) := fun k ↦
    ⟨mkOrbitQuotient bitZeroFlipPerm (fun n ↦ decide (n = k + 1)), hlen _⟩
  have hg : Function.Injective g := by
    intro a b hab
    have hsc : bitZeroFlipPerm.SameCycle
        (fun n ↦ decide (n = a + 1)) (fun n ↦ decide (n = b + 1)) := by
      simpa [g] using congrArg Subtype.val hab
    obtain ⟨m, hm⟩ := hsc
    have hpow : ∀ z : ℤ, ∀ f : ℕ → Bool, (bitZeroFlipPerm ^ z) f = f ∨
        (bitZeroFlipPerm ^ z) f = bitZeroFlipPerm f := by
      intro z f
      have hsq : bitZeroFlipPerm ^ (2 : ℤ) = 1 := Perm.ext bitZeroFlipPerm_sq
      rcases Int.emod_two_eq_zero_or_one z with hz | hz
      · obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero hz
        rw [hq, zpow_mul, hsq, one_zpow, one_apply]
        exact Or.inl rfl
      · have hdecomp : z = 2 * (z / 2) + 1 := by omega
        rw [hdecomp, zpow_add, zpow_mul, hsq, one_zpow, one_mul, zpow_one]
        exact Or.inr rfl
    rcases hpow m (fun n ↦ decide (n = a + 1)) with heq | heq <;> rw [heq] at hm
    · have := congrFun hm (a + 1)
      simp at this
      omega
    · have := congrFun hm (a + 1)
      simp [bitZeroFlipPerm] at this
      omega
  exact _root_.Set.infinite_coe_iff.mp (Infinite.of_injective g hg)

/-- On uncountable types, extended-natural cycle counts `cycleEncard` do not determine conjugacy:
there exist `α` and `σ₁, σ₂ : Perm α` with `σ₁.cycleEncard = σ₂.cycleEncard` that are not
conjugate. -/
theorem exists_uncountable_cycleEncard_eq_not_isConj :
    ∃ (α : Type) (σ₁ σ₂ : Perm α),
      (∀ L : Option ℕ+, σ₁.cycleEncard L = σ₂.cycleEncard L) ∧ ¬ IsConj σ₁ σ₂ := by
  let α := ℕ ⊕ (ℕ → Bool)
  let σ₁ : Perm α := Perm.sumCongr natPairSwapPerm (1 : Perm (ℕ → Bool))
  let σ₂ : Perm α := Perm.sumCongr (1 : Perm ℕ) bitZeroFlipPerm
  refine ⟨α, σ₁, σ₂, fun L ↦ ?_, fun hconj ↦ ?_⟩
  · have hnat2 : ∀ o : OrbitQuotient natPairSwapPerm,
        orbitLength natPairSwapPerm o = some (2 : ℕ+) := by
      intro o
      obtain ⟨n, rfl⟩ := mkOrbitQuotient_surjective natPairSwapPerm o
      rw [orbitLength_mkOrbitQuotient_eq_some_iff]
      refine minimalPeriod_eq_of_pos natPairSwapPerm n Nat.two_pos (natPairSwapPerm_sq n)
        fun m hm0 hm ↦ ?_
      have hm2 : m < 2 := hm
      have hm1 : m = 1 := by omega
      subst hm1
      simpa [coe_pow] using natPairSwapPerm_apply_ne n
    have hbit2 : ∀ o : OrbitQuotient bitZeroFlipPerm,
        orbitLength bitZeroFlipPerm o = some (2 : ℕ+) := by
      intro o
      obtain ⟨f, rfl⟩ := mkOrbitQuotient_surjective bitZeroFlipPerm o
      rw [orbitLength_mkOrbitQuotient_eq_some_iff]
      refine minimalPeriod_eq_of_pos bitZeroFlipPerm f Nat.two_pos (bitZeroFlipPerm_sq f)
        fun m hm0 hm ↦ ?_
      have hm2 : m < 2 := hm
      have hm1 : m = 1 := by omega
      subst hm1
      simpa [coe_pow] using bitZeroFlipPerm_apply_ne f
    have hnat_ne : ∀ M : Option ℕ+, M ≠ some (2 : ℕ+) → natPairSwapPerm.cycleEncard M = 0 := by
      intro M hM
      rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
      intro o ho
      exact hM ((mem_orbitClassSet_iff.mp ho).symm.trans (hnat2 o))
    have hbit_ne : ∀ M : Option ℕ+, M ≠ some (2 : ℕ+) → bitZeroFlipPerm.cycleEncard M = 0 := by
      intro M hM
      rw [cycleEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
      intro o ho
      exact hM ((mem_orbitClassSet_iff.mp ho).symm.trans (hbit2 o))
    rw [cycleEncard_sumCongr, cycleEncard_sumCongr]
    by_cases hL1 : L = some 1
    · subst hL1
      rw [hnat_ne (some 1) (by decide), zero_add, cycleEncard_one_some_one,
        cycleEncard_one_some_one, hbit_ne (some 1) (by decide), add_zero]
      simp [ENat.card_eq_top_of_infinite]
    · by_cases hL2 : L = some (2 : ℕ+)
      · subst hL2
        rw [cycleEncard_natPairSwapPerm_two, cycleEncard_one_eq_zero hL1, add_zero,
          cycleEncard_one_eq_zero hL1, zero_add, cycleEncard_bitZeroFlipPerm_two]
      · rw [hnat_ne L hL2, cycleEncard_one_eq_zero hL1, cycleEncard_one_eq_zero hL1,
          hbit_ne L hL2]
  · rw [isConj_iff] at hconj
    obtain ⟨g, hg⟩ := hconj
    have hcard : Cardinal.mk (σ₁.orbitClassSet (some 1)) =
        Cardinal.mk (σ₂.orbitClassSet (some 1)) := by
      have hconjEq : g * σ₁ * g⁻¹ = σ₂ := hg
      rw [← hconjEq, ← cardinalCycleCount_def, ← cardinalCycleCount_def, cardinalCycleCount_conj]
    obtain ⟨e⟩ := Cardinal.eq.mp hcard
    have hnot : ¬ Countable (ℕ → Bool) := by
      intro hc
      obtain ⟨u, hu⟩ := exists_surjective_nat (ℕ → Bool)
      let d : ℕ → Bool := fun n ↦ !(u n n)
      obtain ⟨k, hk⟩ := hu d
      have := congrFun hk k
      simp [d] at this
    have hinj1 : Function.Injective (fun f : ℕ → Bool ↦
        (⟨mkOrbitQuotient σ₁ (Sum.inr f), by
          rw [mem_orbitClassSet_iff, orbitLength_mkOrbitQuotient_eq_some_iff]
          exact Function.minimalPeriod_eq_one_iff_isFixedPt.mpr rfl⟩ :
          σ₁.orbitClassSet (some 1))) := by
      intro f₁ f₂ h
      have hsc : σ₁.SameCycle (Sum.inr f₁) (Sum.inr f₂) := by
        simpa using congrArg Subtype.val h
      obtain ⟨k, hk⟩ := hsc
      have hpow : ∀ z : ℤ, (σ₁ ^ z) (Sum.inr f₁) = Sum.inr f₁ := by
        intro z
        induction z using Int.induction_on with
        | zero => rfl
        | succ n ih =>
          have hstep : σ₁ (Sum.inr f₁) = Sum.inr f₁ := rfl
          rw [zpow_add_one, mul_apply, hstep, ih]
        | pred n ih =>
          have hstep : σ₁⁻¹ (Sum.inr f₁) = Sum.inr f₁ := rfl
          rw [sub_eq_add_neg, zpow_add, zpow_neg_one, mul_apply, hstep, ih]
      rw [hpow k] at hk
      exact Sum.inr.inj hk
    have hEx : ∀ o : σ₂.orbitClassSet (some 1),
        ∃ n : ℕ, mkOrbitQuotient σ₂ (Sum.inl n) = o.val := by
      rintro ⟨o, ho⟩
      obtain ⟨x, hx⟩ := mkOrbitQuotient_surjective σ₂ o
      rcases x with n | g0
      · exact ⟨n, hx⟩
      · exfalso
        rw [mem_orbitClassSet_iff, ← hx, orbitLength_mkOrbitQuotient_eq_some_iff] at ho
        have hfix := pow_minimalPeriod σ₂ (Sum.inr g0)
        rw [ho] at hfix
        change (σ₂ ^ 1) (Sum.inr g0) = Sum.inr g0 at hfix
        rw [pow_one] at hfix
        exact bitZeroFlipPerm_apply_ne g0 (Sum.inr.inj hfix)
    let f : σ₂.orbitClassSet (some 1) → ℕ := fun o ↦ Classical.choose (hEx o)
    let : Countable (σ₂.orbitClassSet (some 1)) := by
      refine Function.Injective.countable (f := f) fun a b hab ↦ ?_
      have ha : mkOrbitQuotient σ₂ (Sum.inl (f a)) = a.val := Classical.choose_spec (hEx a)
      have hb : mkOrbitQuotient σ₂ (Sum.inl (f b)) = b.val := Classical.choose_spec (hEx b)
      rw [hab] at ha
      exact Subtype.ext (ha.symm.trans hb)
    let : Countable (σ₁.orbitClassSet (some 1)) := Function.Injective.countable e.injective
    exact hnot (Function.Injective.countable hinj1)

end ConjugacyClassification

section CycleRealization

open Fin.NatCast

/-- Canonical underlying type of a single cycle of length `L : Option ℕ+`:
`Fin ℓ` for `some ℓ`, and `ℤ` for `none` (two-sided infinite cycle). -/
abbrev CycleAtom (L : Option ℕ+) : Type :=
  match L with
  | none => ℤ
  | some ℓ => Fin (ℓ : ℕ)

/-- Every `CycleAtom L` is countable. -/
instance instCountableCycleAtom (L : Option ℕ+) : Countable (CycleAtom L) :=
  match L with
  | none => inferInstanceAs (Countable ℤ)
  | some ℓ => inferInstanceAs (Countable (Fin (ℓ : ℕ)))

/-- Every `CycleAtom L` is nonempty (`0 : ℤ` or `0 : Fin ℓ`). -/
instance instNonemptyCycleAtom (L : Option ℕ+) : Nonempty (CycleAtom L) :=
  match L with
  | none => ⟨(0 : ℤ)⟩
  | some ℓ => ⟨⟨0, ℓ.pos⟩⟩

/-- Canonical transitive single-cycle permutation on `CycleAtom L`. -/
def cycleAtomPerm (L : Option ℕ+) : Perm (CycleAtom L) :=
  match L with
  | none => Equiv.addRight (1 : ℤ)
  | some ℓ => finRotate (ℓ : ℕ)

private lemma addRight_one_zpow (k : ℤ) (x : ℤ) :
    ((Equiv.addRight (1 : ℤ) ^ k) x : ℤ) = x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    rw [add_comm (n : ℤ) 1, zpow_one_add, mul_apply, ih]
    change (x + n) + 1 = x + (1 + n)
    omega
  | pred n ih =>
    rw [sub_eq_add_neg, add_comm (-(n : ℤ)) (-1), zpow_add, zpow_neg_one, mul_apply, ih]
    have hinv : (Equiv.addRight (1 : ℤ))⁻¹ (x + -(n : ℤ)) = x + -(n : ℤ) - 1 := by
      rw [Equiv.Perm.inv_eq_iff_eq]
      change x + -(n : ℤ) = (x + -(n : ℤ) - 1) + 1
      omega
    rw [hinv]
    omega

private lemma finRotate_pow_apply {ℓ : ℕ+} [NeZero (ℓ : ℕ)] (n : ℕ) (x : Fin (ℓ : ℕ)) :
    ((finRotate (ℓ : ℕ) ^ n) x : Fin (ℓ : ℕ)) = x + ((n : ℕ) : Fin (ℓ : ℕ)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', mul_apply, ih, finRotate_apply, Nat.cast_succ, add_assoc]

private lemma finRotate_zpow_apply {ℓ : ℕ+} [NeZero (ℓ : ℕ)] (k : ℕ) (x : Fin (ℓ : ℕ)) :
    ((finRotate (ℓ : ℕ) ^ (k : ℤ)) x : Fin (ℓ : ℕ)) = x + ((k : ℕ) : Fin (ℓ : ℕ)) := by
  rw [zpow_natCast, finRotate_pow_apply]

/-- Every pair of points in `CycleAtom L` lies in the same `cycleAtomPerm L`-cycle. -/
theorem forall_sameCycle_cycleAtomPerm (L : Option ℕ+) (x y : CycleAtom L) :
    (cycleAtomPerm L).SameCycle x y := by
  cases L with
  | none =>
    refine ⟨y - x, ?_⟩
    rw [cycleAtomPerm, addRight_one_zpow]
    exact add_sub_cancel x y
  | some ℓ =>
    let : NeZero (ℓ : ℕ) := ⟨ℓ.ne_zero⟩
    refine ⟨(((y - x : Fin (ℓ : ℕ)) : ℕ) : ℤ), ?_⟩
    rw [cycleAtomPerm, finRotate_zpow_apply, Fin.cast_val_eq_self]
    abel

/-- Every element of `CycleAtom L` has minimal period `ℓ` when `L = some ℓ` and `0` when
`L = none`. -/
theorem minimalPeriod_cycleAtomPerm (L : Option ℕ+) (x : CycleAtom L) :
    Function.minimalPeriod (cycleAtomPerm L) x = Option.elim L 0 PNat.val := by
  cases L with
  | none =>
    rw [Option.elim_none, orbitMinPeriod_eq_zero_iff]
    intro k hk
    rw [cycleAtomPerm, ← zpow_natCast, addRight_one_zpow] at hk
    exact k.pos.ne' (Int.ofNat_eq_zero.mp (add_eq_left.mp hk))
  | some ℓ =>
    rw [Option.elim_some]
    let : NeZero (ℓ : ℕ) := ⟨ℓ.ne_zero⟩
    refine minimalPeriod_eq_of_pos (cycleAtomPerm (some ℓ)) x ℓ.pos ?_ fun m hm0 hm ↦ ?_
    · rw [cycleAtomPerm, finRotate_pow_apply, Fin.natCast_self, add_zero]
    · intro hmEq
      rw [cycleAtomPerm, finRotate_pow_apply, add_eq_left, Fin.natCast_eq_zero] at hmEq
      exact Nat.not_dvd_of_pos_of_lt hm0 hm hmEq

/-- A single cycle atom of length `L` has exactly one orbit, and its length equals `L`. -/
@[simp]
theorem cycleEncard_cycleAtomPerm (L M : Option ℕ+) [DecidableEq (Option ℕ+)] :
    cycleEncard (cycleAtomPerm L) M = if M = L then 1 else 0 := by
  have hall : ∀ o : OrbitQuotient (cycleAtomPerm L), orbitLength (cycleAtomPerm L) o = L := by
    intro o
    obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (cycleAtomPerm L) o
    cases L with
    | none =>
      rw [orbitLength_mkOrbitQuotient_eq_none_iff]
      exact minimalPeriod_cycleAtomPerm none x
    | some ℓ =>
      rw [orbitLength_mkOrbitQuotient_eq_some_iff]
      exact minimalPeriod_cycleAtomPerm (some ℓ) x
  by_cases hML : M = L
  · subst hML
    rw [ite_eq_left rfl, cycleEncard_eq_card_subtype]
    have : Unique {o : OrbitQuotient (cycleAtomPerm M) // orbitLength (cycleAtomPerm M) o = M} :=
      { default := ⟨mkOrbitQuotient (cycleAtomPerm M) (Classical.arbitrary (CycleAtom M)), hall _⟩
        uniq := fun ⟨o, _⟩ ↦ Subtype.ext (by
          obtain ⟨x, rfl⟩ := mkOrbitQuotient_surjective (cycleAtomPerm M) o
          rw [mkOrbitQuotient_eq_iff]
          exact forall_sameCycle_cycleAtomPerm M _ _) }
    exact ENat.card_eq_one_iff_unique.mpr ⟨this⟩
  · rw [ite_eq_right hML, cycleEncard_def, _root_.Set.encard_eq_zero,
      _root_.Set.eq_empty_iff_forall_notMem]
    intro o ho
    exact hML ((mem_orbitClassSet_iff.mp ho).symm.trans (hall o))

/-- Fixed-point formula for a single finite cycle atom `cycleAtomPerm (some ℓ)`. -/
theorem fixedPointEncard_cycleAtomPerm_some (ℓ k : ℕ+) :
    fixedPointEncard (cycleAtomPerm (some ℓ)) k =
      if (ℓ : ℕ) ∣ (k : ℕ) then (ℓ : ℕ∞) else 0 := by
  let : NeZero (ℓ : ℕ) := ⟨ℓ.ne_zero⟩
  by_cases hdvd : (ℓ : ℕ) ∣ (k : ℕ)
  · rw [ite_eq_left hdvd, fixedPointEncard_def,
      show (cycleAtomPerm (some ℓ)).fixedPointSet k = _root_.Set.univ from ?_]
    · rw [_root_.Set.encard_univ, ENat.card_eq_coe_fintype_card, Fintype.card_fin]
    · refine _root_.Set.eq_univ_iff_forall.mpr fun x ↦ ?_
      rw [mem_fixedPointSet_iff, cycleAtomPerm, finRotate_pow_apply,
        show ((k : ℕ) : Fin (ℓ : ℕ)) = 0 from Fin.natCast_eq_zero.mpr hdvd, add_zero]
  · rw [ite_eq_right hdvd, fixedPointEncard_def, _root_.Set.encard_eq_zero,
      _root_.Set.eq_empty_iff_forall_notMem]
    intro x hx
    rw [mem_fixedPointSet_iff, cycleAtomPerm, finRotate_pow_apply, add_eq_left,
      Fin.natCast_eq_zero] at hx
    exact hdvd hx

/-- Fixed-point count for an infinite cycle atom `cycleAtomPerm none` is identically `0`. -/
theorem fixedPointEncard_cycleAtomPerm_none (k : ℕ+) :
    fixedPointEncard (cycleAtomPerm none) k = 0 := by
  rw [fixedPointEncard_def, _root_.Set.encard_eq_zero, _root_.Set.eq_empty_iff_forall_notMem]
  intro x hx
  rw [mem_fixedPointSet_iff, cycleAtomPerm, ← zpow_natCast, addRight_one_zpow] at hx
  exact k.pos.ne' (Int.ofNat_eq_zero.mp (add_eq_left.mp hx))

/-- Index type `{i : ℕ // (i : ℕ∞) < c}` of cardinality `c : ℕ∞`. -/
def CycleIndex (C : Option ℕ+ → ℕ∞) (L : Option ℕ+) : Type :=
  {i : ℕ // (i : ℕ∞) < C L}

/-- Every `CycleIndex C L` is countable as a subtype of `ℕ`. -/
instance instCountableCycleIndex (C : Option ℕ+ → ℕ∞) (L : Option ℕ+) :
    Countable (CycleIndex C L) :=
  inferInstanceAs (Countable {i : ℕ // (i : ℕ∞) < C L})

/-- `ENat.card (CycleIndex C L) = C L` for every `C` and `L`. -/
@[simp]
theorem card_cycleIndex (C : Option ℕ+ → ℕ∞) (L : Option ℕ+) :
    ENat.card (CycleIndex C L) = C L := by
  cases hC : C L using ENat.recTopCoe with
  | top =>
    have heq : (CycleIndex C L) ≃ ℕ :=
      ⟨Subtype.val, fun n ↦ ⟨n, by rw [hC]; exact ENat.natCast_lt_top n⟩,
        fun ⟨_, _⟩ ↦ rfl, fun _ ↦ rfl⟩
    rw [ENat.card_congr heq, ENat.card_eq_top_of_infinite]
  | coe n =>
    have heq : (CycleIndex C L) ≃ Fin n :=
      ⟨fun ⟨i, hi⟩ ↦ ⟨i, by rw [hC] at hi; exact_mod_cast hi⟩,
       fun ⟨i, hi⟩ ↦ ⟨i, by rw [hC]; exact_mod_cast hi⟩,
       fun ⟨_, _⟩ ↦ rfl, fun ⟨_, _⟩ ↦ rfl⟩
    rw [ENat.card_congr heq, ENat.card_eq_coe_fintype_card, Fintype.card_fin]

/-- Canonical countable carrier realizing a cycle-count function `C : Option ℕ+ → ℕ∞`. -/
def CycleCountCarrier (C : Option ℕ+ → ℕ∞) : Type :=
  Σ p : Σ L : Option ℕ+, CycleIndex C L, CycleAtom p.1

/-- Every `CycleCountCarrier C` is countable. -/
instance instCountableCycleCountCarrier (C : Option ℕ+ → ℕ∞) :
    Countable (CycleCountCarrier C) := by
  dsimp only [CycleCountCarrier]
  infer_instance

/-- Canonical permutation on `CycleCountCarrier C` with cycle counts `C`. -/
def cycleCountCarrierPerm (C : Option ℕ+ → ℕ∞) : Perm (CycleCountCarrier C) :=
  sigmaPerm (fun p : Σ L : Option ℕ+, CycleIndex C L ↦ cycleAtomPerm p.1)

/-- `CycleCountCarrier C` is nonempty if and only if `0 < C L` for some length `L : Option ℕ+`. -/
theorem nonempty_cycleCountCarrier_iff (C : Option ℕ+ → ℕ∞) :
    Nonempty (CycleCountCarrier C) ↔ ∃ L : Option ℕ+, 0 < C L := by
  constructor
  · rintro ⟨⟨⟨L, ⟨i, hi⟩⟩, _⟩⟩
    exact ⟨L, lt_of_le_of_lt (Nat.cast_nonneg _) hi⟩
  · rintro ⟨L, hL⟩
    exact ⟨⟨⟨L, ⟨0, hL⟩⟩, Classical.arbitrary (CycleAtom L)⟩⟩

/-- `cycleCountCarrierPerm C` realizes the prescribed multiplicity function `C` identically. -/
@[simp]
theorem cycleEncard_cycleCountCarrierPerm (C : Option ℕ+ → ℕ∞) (L : Option ℕ+) :
    cycleEncard (cycleCountCarrierPerm C) L = C L := by
  classical
  change cycleEncard (sigmaPerm (fun p : Σ M : Option ℕ+, CycleIndex C M ↦ cycleAtomPerm p.1)) L =
    C L
  rw [cycleEncard_sigmaPerm]
  simp only [cycleEncard_cycleAtomPerm]
  let P := {p : Σ M : Option ℕ+, CycleIndex C M // L = p.1}
  have htsum : (∑' p : Σ M : Option ℕ+, CycleIndex C M, if L = p.1 then (1 : ℕ∞) else 0) =
      ENat.card P := by
    rcases finite_or_infinite P with _ | _
    · let := Fintype.ofFinite P
      let F : Finset (Σ M : Option ℕ+, CycleIndex C M) :=
        (Finset.univ : Finset P).map ⟨Subtype.val, Subtype.val_injective⟩
      have hts : (∑' p : Σ M : Option ℕ+, CycleIndex C M, if L = p.1 then (1 : ℕ∞) else 0) =
          ∑ p ∈ F, if L = p.1 then (1 : ℕ∞) else 0 := by
        refine tsum_eq_sum fun p hp ↦ ?_
        have hp' : L ≠ p.1 := fun hL ↦ hp (Finset.mem_map.mpr ⟨⟨p, hL⟩, Finset.mem_univ _, rfl⟩)
        exact ite_eq_right hp'
      have hsum : ∑ p ∈ F, (if L = p.1 then (1 : ℕ∞) else 0) = ∑ _ ∈ F, (1 : ℕ∞) := by
        refine Finset.sum_congr rfl fun p hp ↦ ?_
        obtain ⟨⟨_, hL⟩, _, rfl⟩ := Finset.mem_map.mp hp
        exact ite_eq_left hL
      rw [hts, hsum, Finset.sum_const, nsmul_eq_mul, mul_one,
        Finset.card_map, Finset.card_univ, ENat.card_eq_coe_fintype_card]
    · rw [ENat.card_eq_top_of_infinite]
      refine ENat.eq_top_iff_forall_gt.mpr fun n ↦ ?_
      obtain ⟨s, hs⟩ := Infinite.exists_subset_card_eq P (n + 1)
      let t : Finset (Σ M : Option ℕ+, CycleIndex C M) := s.image Subtype.val
      have ht_card : t.card = n + 1 := by
        rw [Finset.card_image_of_injective s Subtype.val_injective, hs]
      calc
        (n : ℕ∞) < (n + 1 : ℕ∞) := by exact_mod_cast Nat.lt_succ_self n
        _ = ∑ _ ∈ t, (1 : ℕ∞) := by simp [ht_card]
        _ = ∑ p ∈ t, if L = p.1 then (1 : ℕ∞) else 0 := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          obtain ⟨⟨_, hL⟩, _, rfl⟩ := Finset.mem_image.mp hp
          exact (ite_eq_left hL).symm
        _ ≤ ∑' p : Σ M : Option ℕ+, CycleIndex C M, if L = p.1 then (1 : ℕ∞) else 0 :=
          sum_le_tsum t
  let e : P ≃ CycleIndex C L :=
    { toFun := fun ⟨⟨M, i⟩, hM⟩ ↦ hM ▸ i
      invFun := fun i ↦ ⟨⟨L, i⟩, rfl⟩
      left_inv := fun ⟨⟨M, i⟩, hM⟩ ↦ by
        dsimp only at hM
        subst hM
        rfl
      right_inv := fun _ ↦ rfl }
  rw [htsum, ENat.card_congr e, card_cycleIndex]

/-- Cardinality of `CycleCountCarrier C` when `C none = 0` equals the weighted sum
`∑' ℓ, ℓ * C ℓ`. -/
theorem card_cycleCountCarrier_of_none_eq_zero {C : Option ℕ+ → ℕ∞} (hnone : C none = 0) :
    ENat.card (CycleCountCarrier C) = ∑' ℓ : ℕ+, (ℓ : ℕ∞) * C (some ℓ) := by
  have hnoneEmpty : CycleIndex C none → False := fun i ↦
    not_lt_of_ge (Nat.cast_nonneg _) (lt_of_lt_of_eq i.property hnone)
  let e : CycleCountCarrier C ≃ Σ ℓ : ℕ+, CycleIndex C (some ℓ) × Fin (ℓ : ℕ) :=
    { toFun := fun ⟨⟨M, i⟩, a⟩ ↦ match M, i, a with
        | none, i, _ => False.elim (hnoneEmpty i)
        | some ℓ, i, a => ⟨ℓ, (i, a)⟩
      invFun := fun ⟨ℓ, (i, a)⟩ ↦ ⟨⟨some ℓ, i⟩, a⟩
      left_inv := fun ⟨⟨M, i⟩, a⟩ ↦ match M, i, a with
        | none, i, _ => False.elim (hnoneEmpty i)
        | some _, _, _ => rfl
      right_inv := fun ⟨_, (_, _)⟩ ↦ rfl }
  rw [ENat.card_congr e, ENat.card_sigma]
  refine tsum_congr fun ℓ ↦ ?_
  rw [ENat.card_prod, card_cycleIndex, ENat.card_eq_coe_fintype_card, Fintype.card_fin, mul_comm]

/-- Finiteness characterization of `CycleCountCarrier C`. -/
theorem finite_cycleCountCarrier_iff (C : Option ℕ+ → ℕ∞) :
    Finite (CycleCountCarrier C) ↔
      C none = 0 ∧ (∀ ℓ : ℕ+, C (some ℓ) < ⊤) ∧
        ∃ lStar : ℕ+, ∀ ℓ : ℕ+, lStar < ℓ → C (some ℓ) = 0 := by
  constructor
  · intro _
    have hall := (finite_iff_forall_perm_finiteType_finiteMult_bounded (CycleCountCarrier C)).mp
      inferInstance (cycleCountCarrierPerm C)
    simpa only [isFiniteType_iff, hasFiniteMultiplicity_iff, isCycleBounded_iff,
      cycleEncard_cycleCountCarrierPerm] using hall
  · rintro ⟨hnone, hmult, ⟨lStar, hlStar⟩⟩
    have hnoneEmpty : CycleIndex C none → False := fun i ↦
      not_lt_of_ge (Nat.cast_nonneg _) (lt_of_lt_of_eq i.property hnone)
    let F : Finset ℕ := Finset.Icc 1 (lStar : ℕ)
    have hmem : ∀ {ℓ : ℕ+}, CycleIndex C (some ℓ) → (ℓ : ℕ) ∈ F := by
      intro ℓ i
      refine Finset.mem_Icc.mpr ⟨ℓ.pos, by
        by_contra hlt
        push Not at hlt
        exact not_lt_of_ge (Nat.cast_nonneg _) (lt_of_lt_of_eq i.property (hlStar ℓ hlt))⟩
    let pnatOfMem : F → ℕ+ := fun d ↦ ⟨d.val, (Finset.mem_Icc.mp d.property).1⟩
    let he : CycleCountCarrier C ≃ Σ d : F, CycleIndex C (some (pnatOfMem d)) × Fin d.val :=
      { toFun := fun ⟨⟨M, i⟩, a⟩ ↦ match M, i, a with
          | none, i, _ => False.elim (hnoneEmpty i)
          | some ℓ, i, a => ⟨⟨(ℓ : ℕ), hmem i⟩, (i, a)⟩
        invFun := fun ⟨d, (i, a)⟩ ↦ ⟨⟨some (pnatOfMem d), i⟩, a⟩
        left_inv := fun ⟨⟨M, i⟩, a⟩ ↦ match M, i, a with
          | none, i, _ => False.elim (hnoneEmpty i)
          | some _, _, _ => rfl
        right_inv := fun ⟨⟨_, _⟩, (_, _)⟩ ↦ rfl }
    have hfinIdx : ∀ d : F, Finite (CycleIndex C (some (pnatOfMem d))) := fun d ↦ by
      rw [← ENat.card_lt_top, card_cycleIndex]
      exact hmult (pnatOfMem d)
    have : ∀ d : F, Finite (CycleIndex C (some (pnatOfMem d)) × Fin d.val) := fun d ↦
      @Finite.instProd _ _ (hfinIdx d) inferInstance
    exact Finite.of_equiv _ he.symm

/-- Characterization of when `CycleCountCarrier C` is infinite. -/
theorem infinite_cycleCountCarrier_iff (C : Option ℕ+ → ℕ∞) :
    Infinite (CycleCountCarrier C) ↔
      0 < C none ∨ (∃ ℓ : ℕ+, C (some ℓ) = ⊤) ∨
        ∀ lStar : ℕ+, ∃ ℓ : ℕ+, lStar < ℓ ∧ 0 < C (some ℓ) := by
  rw [← not_finite_iff_infinite, finite_cycleCountCarrier_iff]
  constructor
  · intro h
    by_cases h0 : C none = 0
    · by_cases hmult : ∀ ℓ : ℕ+, C (some ℓ) < ⊤
      · refine Or.inr (Or.inr fun lStar ↦ ?_)
        by_contra hcon
        refine h ⟨h0, hmult, lStar, fun ℓ hlt ↦ ?_⟩
        by_contra hne
        exact hcon ⟨ℓ, hlt, pos_iff_ne_zero.mpr hne⟩
      · obtain ⟨ℓ, hℓ⟩ := not_forall.mp hmult
        exact Or.inr (Or.inl ⟨ℓ, top_le_iff.mp (le_of_not_gt hℓ)⟩)
    · exact Or.inl (pos_iff_ne_zero.mpr h0)
  · rintro (h0 | ⟨ℓ, hℓ⟩ | hl) ⟨hc0, hcmult, ⟨lStar, hclStar⟩⟩
    · exact h0.ne' hc0
    · exact (hℓ ▸ hcmult ℓ).false
    · obtain ⟨ℓ, _, hpos⟩ := hl lStar
      exact hpos.ne' (hclStar ℓ ‹_›)

/-- Every multiplicity function `C : Option ℕ+ → ℕ∞` is realized by a permutation on a countable
type. -/
theorem exists_countable_perm_cycleEncard_eq (C : Option ℕ+ → ℕ∞) :
    ∃ (α : Type) (_ : Countable α) (σ : Perm α), ∀ L : Option ℕ+, σ.cycleEncard L = C L :=
  ⟨CycleCountCarrier C, inferInstance, cycleCountCarrierPerm C,
    cycleEncard_cycleCountCarrierPerm C⟩

/-- Every nonzero multiplicity function `C : Option ℕ+ → ℕ∞` is realized by a permutation on a
nonempty countable type. -/
theorem exists_nonempty_countable_perm_cycleEncard_eq (C : Option ℕ+ → ℕ∞)
    (hpos : ∃ L : Option ℕ+, 0 < C L) :
    ∃ (α : Type) (_ : Countable α) (_ : Nonempty α) (σ : Perm α),
      ∀ L : Option ℕ+, σ.cycleEncard L = C L :=
  ⟨CycleCountCarrier C, inferInstance, (nonempty_cycleCountCarrier_iff C).mpr hpos,
    cycleCountCarrierPerm C, cycleEncard_cycleCountCarrierPerm C⟩

/-- If `CycleCountCarrier C` is finite (`C none = 0`, finite multiplicities, and bounded cycle
lengths), `C` is realized on `Fin n` with `(n : ℕ∞) = ∑' ℓ : ℕ+, (ℓ : ℕ∞) * C (some ℓ)`. -/
theorem exists_fin_perm_cycleEncard_eq (C : Option ℕ+ → ℕ∞)
    (hfin : C none = 0 ∧ (∀ ℓ : ℕ+, C (some ℓ) < ⊤) ∧
      ∃ lStar : ℕ+, ∀ ℓ : ℕ+, lStar < ℓ → C (some ℓ) = 0) :
    ∃ (n : ℕ) (σ : Perm (Fin n)),
      (n : ℕ∞) = (∑' ℓ : ℕ+, (ℓ : ℕ∞) * C (some ℓ)) ∧
        ∀ L : Option ℕ+, σ.cycleEncard L = C L := by
  have : Finite (CycleCountCarrier C) := (finite_cycleCountCarrier_iff C).mpr hfin
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (CycleCountCarrier C)
  refine ⟨n, e.permCongr (cycleCountCarrierPerm C), ?_, fun L ↦ ?_⟩
  · have hcard := card_cycleCountCarrier_of_none_eq_zero hfin.1
    rw [ENat.card_congr e, ENat.card_eq_coe_fintype_card, Fintype.card_fin] at hcard
    exact hcard
  · rw [cycleEncard_permCongr, cycleEncard_cycleCountCarrierPerm]

/-- If `CycleCountCarrier C` is infinite, `C` is realized by a permutation on `ℕ+`. -/
theorem exists_pnat_perm_cycleEncard_eq (C : Option ℕ+ → ℕ∞)
    (hinf : 0 < C none ∨ (∃ ℓ : ℕ+, C (some ℓ) = ⊤) ∨
      ∀ lStar : ℕ+, ∃ ℓ : ℕ+, lStar < ℓ ∧ 0 < C (some ℓ)) :
    ∃ σ : Perm ℕ+, ∀ L : Option ℕ+, σ.cycleEncard L = C L := by
  have : Infinite (CycleCountCarrier C) := (infinite_cycleCountCarrier_iff C).mpr hinf
  obtain ⟨e⟩ := nonempty_equiv_of_countable (α := CycleCountCarrier C) (β := ℕ+)
  exact ⟨e.permCongr (cycleCountCarrierPerm C), fun L ↦ by
    rw [cycleEncard_permCongr, cycleEncard_cycleCountCarrierPerm]⟩

/-- Any nonzero multiplicity function `C : Option ℕ+ → ℕ∞` is realized either on `Fin n` for some
`0 < n` or on `ℕ+`. -/
theorem exists_nonempty_fin_or_pnat_perm_cycleEncard_eq (C : Option ℕ+ → ℕ∞)
    (hpos : ∃ L : Option ℕ+, 0 < C L) :
    (∃ n > 0, ∃ σ : Perm (Fin n), ∀ L : Option ℕ+, σ.cycleEncard L = C L) ∨
      (∃ σ : Perm ℕ+, ∀ L : Option ℕ+, σ.cycleEncard L = C L) := by
  rcases finite_or_infinite (CycleCountCarrier C) with hfin | hinf
  · obtain ⟨n, σ, _, hσ⟩ :=
      exists_fin_perm_cycleEncard_eq C ((finite_cycleCountCarrier_iff C).mp hfin)
    have hnpos : 0 < n := by
      by_contra hn0
      have h0 : n = 0 := Nat.eq_zero_of_not_pos hn0
      subst h0
      have : ∀ L : Option ℕ+, C L = 0 := fun L ↦ by
        rw [← hσ L, cycleEncard_def, _root_.Set.encard_eq_zero,
          _root_.Set.eq_empty_iff_forall_notMem]
        intro o _
        obtain ⟨x, _⟩ := mkOrbitQuotient_surjective σ o
        exact Fin.elim0 x
      rcases hpos with ⟨L, hL⟩
      rw [this L] at hL
      exact lt_irrefl 0 hL
    exact Or.inl ⟨n, hnpos, σ, hσ⟩
  · exact Or.inr (exists_pnat_perm_cycleEncard_eq C ((infinite_cycleCountCarrier_iff C).mp hinf))

end CycleRealization

end Equiv.Perm
