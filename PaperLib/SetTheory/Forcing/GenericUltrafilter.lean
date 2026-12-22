module

public import PaperLib.SetTheory.Forcing.BooleanCompletion
public import PaperLib.SetTheory.Forcing.WeaklyPrecipitousGame

import PaperLib.SetTheory.Ordinal.PosetRank

/-!
# Generic $V$-Ultrafilter Names, Nice Forcing Pairs, and Eisworth's Game Theorem

This module develops Boolean-valued names `Forcing.GenericUltrafilter P Ω` for generic
$V$-ultrafilters on $\mathcal{P}(\Omega)^V$ in `Forcing.RegularOpenAlgebra P`, Foreman's hopeless
ideals $J^t_p$, Shelah's pre-nice and $\kappa$-nice forcing pairs (`IsPreNice`, `IsNiceTo`),
comparison modulo $\dot{D}$ and extension order-types $\mathrm{otp}(\mathrm{ext}(f))$, dense
subposet restriction invariance, and Eisworth's game theorem showing that $\kappa$-niceness for
$\kappa = (2^{2^{|\Omega|}})^+$ yields everywhere weakly precipitous hopeless-ideal families.

## Main declarations

- `Forcing.GenericUltrafilter`, `val`, `ofVal`, `ForcesMem`, `ForcesNotMem`, `hopelessIdeal`,
  `notMem_hopelessIdeal_iff_exists_le_forcesMem`, `restrict_hopelessIdeal_le_iff`
- `idealFamily`, `IsPreNice`, `IsVNormal`, `IsPreNice.isSuitableParam_idealFamily`,
  `isPreNice_iff_isVNormal`, `isPreNice_iff_forall_regressive`
- `ultLeVal`, `ultLtVal`, `ultEqVal`, `IsNiceTo`, `ForcesExtWellOrdered`,
  `isNiceTo_iff_isPreNice_and_forall_forcesExtWellOrdered`,
  `IsPreNice.isNiceTo_of_dense_ordinal_assignment`
- `otpLtVal`, `otpLeVal`, `otpEqVal`, `ForcesExtOrderType`, `lt_of_forcesExtOrderType_of_forcesLt`,
  `IsNiceTo.isDense_forcesExtOrderType`
- `Forcing.DenseSubposet`, `Forcing.denseSubposetOrderTop`, `Forcing.restrictRegularOpen`,
  `restrictDense`, `hopelessIdeal_restrictDense`, `IsPreNice.restrictDense`,
  `IsNiceTo.restrictDense`, `IsNiceTo.exists_denseSubposet_forall_hopelessIdeal`
- `IsNiceTo.isEverywhereWeaklyPrecipitous_idealFamily`,
  `IsNiceTo.isEverywhereWeaklyPrecipitous_idealFamily_aleph_one`, `principal`,
  `isNiceTo_principal_top`, `binarySplit`, `hopelessIdeal_binarySplit_ne`,
  `not_exists_isPreNice_aleph_one_of_subsingleton`

## References

* Todd Eisworth, *Galvin's Conjecture and Weakly Precipitous Ideals*, arXiv:2307.07369 (2023)
  (source licensed under CC BY 4.0).
-/

@[expose] public section

open Cardinal Ordinal Set

namespace Forcing

universe u w

/-- A `P`-name $\dot{D}$ for a generic $V$-ultrafilter on $\mathcal{P}(\Omega)^V$, represented by
its Boolean algebra homomorphism `toHom : BoundedLatticeHom (Set Ω) (RegularOpenAlgebra P)`. -/
@[ext]
structure GenericUltrafilter (P : Type w) [Preorder P] (Ω : Type u) where
  /-- Underlying bounded-lattice homomorphism assigning $\llbracket \check{A} \in \dot{D} \rrbracket
  \in \mathrm{RO}(P)$ to each `A : Set Ω`. -/
  toHom : BoundedLatticeHom (Set Ω) (RegularOpenAlgebra P)

namespace GenericUltrafilter

section Basic

variable {P : Type w} [Preorder P] {Ω : Type u}

/-- Boolean truth value $\llbracket \check{A} \in \dot{D} \rrbracket \in \mathrm{RO}(P)$ of
ground-set membership in `t : GenericUltrafilter P Ω`. -/
def val (t : GenericUltrafilter P Ω) (A : Set Ω) : RegularOpenAlgebra P := t.toHom A

theorem val_def (t : GenericUltrafilter P Ω) (A : Set Ω) : t.val A = t.toHom A := rfl

/-- Constructor building a `GenericUltrafilter P Ω` from `val`, `val_empty`, `val_univ`,
`val_inter`, and `val_compl`. -/
def ofVal (val : Set Ω → RegularOpenAlgebra P) (val_empty : val ∅ = ⊥)
    (val_univ : val Set.univ = ⊤) (val_inter : ∀ A B : Set Ω, val (A ∩ B) = val A ⊓ val B)
    (val_compl : ∀ A : Set Ω, val Aᶜ = (val A)ᶜ) : GenericUltrafilter P Ω where
  toHom :=
    { toFun := val
      map_sup' := fun A B ↦ by
        have heq : A ∪ B = (Aᶜ ∩ Bᶜ)ᶜ := by rw [compl_inter, compl_compl, compl_compl]
        change val (A ∪ B) = val A ⊔ val B
        rw [heq, val_compl, val_inter, val_compl, val_compl, compl_inf, compl_compl, compl_compl]
      map_inf' := val_inter, map_top' := val_univ, map_bot' := val_empty }

@[simp, grind =]
theorem val_ofVal (val : Set Ω → RegularOpenAlgebra P) (h₁ : val ∅ = ⊥) (h₂ : val Set.univ = ⊤)
    (h₃ : ∀ A B : Set Ω, val (A ∩ B) = val A ⊓ val B) (h₄ : ∀ A : Set Ω, val Aᶜ = (val A)ᶜ)
    (A : Set Ω) : (ofVal val h₁ h₂ h₃ h₄).val A = val A := rfl

/-- Extensionality of `GenericUltrafilter` via `val`. -/
theorem ext_val {t₁ t₂ : GenericUltrafilter P Ω} (h : ∀ A : Set Ω, t₁.val A = t₂.val A) :
    t₁ = t₂ := GenericUltrafilter.ext (BoundedLatticeHom.ext h)

@[simp, grind =] theorem val_empty (t : GenericUltrafilter P Ω) : t.val ∅ = ⊥ := map_bot t.toHom

@[simp, grind =] theorem val_univ (t : GenericUltrafilter P Ω) : t.val Set.univ = ⊤ :=
  map_top t.toHom

@[simp, grind =] theorem val_inter (t : GenericUltrafilter P Ω) (A B : Set Ω) :
    t.val (A ∩ B) = t.val A ⊓ t.val B := map_inf t.toHom A B

@[simp, grind =] theorem val_union (t : GenericUltrafilter P Ω) (A B : Set Ω) :
    t.val (A ∪ B) = t.val A ⊔ t.val B := map_sup t.toHom A B

@[simp, grind =] theorem val_compl (t : GenericUltrafilter P Ω) (A : Set Ω) :
    t.val Aᶜ = (t.val A)ᶜ := by
  refine eq_compl_iff_isCompl.mpr ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · change t.val Aᶜ ⊓ t.val A = ⊥; rw [← t.val_inter, compl_inter_self, t.val_empty]
  · change t.val Aᶜ ⊔ t.val A = ⊤; rw [← t.val_union, compl_union_self, t.val_univ]

/-- Monotonicity of `t.val` with respect to set inclusion. -/
@[gcongr] theorem val_mono (t : GenericUltrafilter P Ω) {A B : Set Ω} (h : A ⊆ B) :
    t.val A ≤ t.val B := OrderHomClass.mono t.toHom h

@[simp, grind =] theorem val_sdiff (t : GenericUltrafilter P Ω) (A B : Set Ω) :
    t.val (A \ B) = t.val A \ t.val B := by
  rw [Set.sdiff_eq, t.val_inter, t.val_compl, _root_.sdiff_eq]

/-- Disjoint subsets of `Ω` map to disjoint elements of `RegularOpenAlgebra P`. -/
theorem disjoint_val_of_disjoint (t : GenericUltrafilter P Ω) {A B : Set Ω} (h : Disjoint A B) :
    Disjoint (t.val A) (t.val B) := by
  rw [disjoint_iff, ← t.val_inter, h.eq_bot, bot_eq_empty, t.val_empty]

/-- `val` commutes with finite indexed intersections. -/
theorem val_iInter_of_finite {ι : Type*} [Finite ι] (t : GenericUltrafilter P Ω) (A : ι → Set Ω) :
    t.val (⋂ i, A i) = ⨅ i, t.val (A i) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih =>
    have hset : (⋂ b, A b) = ⋂ a, A (e a) := by
      ext x; simp only [mem_iInter]
      exact ⟨fun h a ↦ h (e a), fun h b ↦ e.apply_symm_apply b ▸ h (e.symm b)⟩
    rw [hset, (e.iInf_congr fun _ ↦ rfl).symm, ih (fun a ↦ A (e a))]
  | h_empty => simp
  | h_option ih => rw [iInter_option, t.val_inter, ih, iInf_option]

/-- A condition `p : P` forces `A ∈ Ḋ` (`p ⊩ Ǎ ∈ Ḋ`) if `toRegularOpen p ≤ t.val A`. -/
def ForcesMem (t : GenericUltrafilter P Ω) (p : P) (A : Set Ω) : Prop := toRegularOpen p ≤ t.val A

theorem forcesMem_def (t : GenericUltrafilter P Ω) (p : P) (A : Set Ω) :
    t.ForcesMem p A = (toRegularOpen p ≤ t.val A) := rfl

@[grind =] theorem forcesMem_iff {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    t.ForcesMem p A ↔ toRegularOpen p ≤ t.val A := Iff.rfl

/-- A condition `p : P` forces `A ∉ Ḋ` (`p ⊩ Ǎ ∉ Ḋ`) if `toRegularOpen p` is disjoint from
`t.val A`. -/
def ForcesNotMem (t : GenericUltrafilter P Ω) (p : P) (A : Set Ω) : Prop :=
  Disjoint (toRegularOpen p) (t.val A)

theorem forcesNotMem_def (t : GenericUltrafilter P Ω) (p : P) (A : Set Ω) :
    t.ForcesNotMem p A = Disjoint (toRegularOpen p) (t.val A) := rfl

@[grind =] theorem forcesNotMem_iff {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    t.ForcesNotMem p A ↔ Disjoint (toRegularOpen p) (t.val A) := Iff.rfl

/-- `p` forces `A ∉ Ḋ` if and only if `p` forces `Aᶜ ∈ Ḋ`. -/
theorem forcesNotMem_iff_forcesMem_compl {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    t.ForcesNotMem p A ↔ t.ForcesMem p Aᶜ := by
  rw [forcesNotMem_iff, forcesMem_iff, t.val_compl, le_compl_iff_disjoint_right]

/-- `p` forces `A ∈ Ḋ` if and only if `p` forces `Aᶜ ∉ Ḋ`. -/
theorem forcesMem_iff_forcesNotMem_compl {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    t.ForcesMem p A ↔ t.ForcesNotMem p Aᶜ := by
  rw [forcesNotMem_iff_forcesMem_compl, compl_compl]

@[simp] theorem forcesMem_univ (t : GenericUltrafilter P Ω) (p : P) : t.ForcesMem p Set.univ := by
  rw [forcesMem_iff, t.val_univ]; exact le_top

@[simp] theorem forcesNotMem_empty (t : GenericUltrafilter P Ω) (p : P) : t.ForcesNotMem p ∅ := by
  rw [forcesNotMem_iff, t.val_empty]; exact disjoint_bot_right

@[simp] theorem not_forcesMem_empty (t : GenericUltrafilter P Ω) (p : P) : ¬ t.ForcesMem p ∅ := by
  rw [forcesMem_iff, t.val_empty, le_bot_iff]; exact toRegularOpen_ne_bot p

/-- Downward persistence of `ForcesMem` under strengthening `q ≤ p`. -/
theorem ForcesMem.mono_cond {t : GenericUltrafilter P Ω} {p q : P} {A : Set Ω} (hq : q ≤ p)
    (h : t.ForcesMem p A) : t.ForcesMem q A := (toRegularOpen.monotone hq).trans h

/-- Downward persistence of `ForcesNotMem` under strengthening `q ≤ p`. -/
theorem ForcesNotMem.mono_cond {t : GenericUltrafilter P Ω} {p q : P} {A : Set Ω} (hq : q ≤ p)
    (h : t.ForcesNotMem p A) : t.ForcesNotMem q A := h.mono_left (toRegularOpen.monotone hq)

/-- Upward set monotonicity of `ForcesMem`. -/
theorem ForcesMem.mono {t : GenericUltrafilter P Ω} {p : P} {A B : Set Ω} (hAB : A ⊆ B)
    (h : t.ForcesMem p A) : t.ForcesMem p B := h.trans (t.val_mono hAB)

/-- Binary intersection closure of `ForcesMem`. -/
theorem ForcesMem.inter {t : GenericUltrafilter P Ω} {p : P} {A B : Set Ω}
    (hA : t.ForcesMem p A) (hB : t.ForcesMem p B) : t.ForcesMem p (A ∩ B) := by
  rw [forcesMem_iff, t.val_inter]; exact le_inf hA hB

/-- Finite indexed intersection closure of `ForcesMem`. -/
theorem ForcesMem.iInter_of_finite {ι : Type*} [Finite ι] {t : GenericUltrafilter P Ω} {p : P}
    {A : ι → Set Ω} (h : ∀ i, t.ForcesMem p (A i)) : t.ForcesMem p (⋂ i, A i) := by
  rw [forcesMem_iff, t.val_iInter_of_finite]; exact le_iInf h

/-- No condition can simultaneously force `A ∈ Ḋ` and `A ∉ Ḋ`. -/
theorem ForcesMem.not_forcesNotMem {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω}
    (h : t.ForcesMem p A) : ¬ t.ForcesNotMem p A :=
  fun hnot ↦ toRegularOpen_ne_bot p (disjoint_self.mp (hnot.mono_right h))

/-- Foreman's hopeless ideal $J^t_p = \{A \subseteq \Omega \mid p \Vdash \check{A} \notin \dot{D}\}$
conditioned on `p : P`. -/
def hopelessIdeal (t : GenericUltrafilter P Ω) (p : P) : Order.Ideal (Set Ω) where
  carrier := {A : Set Ω | t.ForcesNotMem p A}
  lower' {A B} hAB hB := hB.mono_right (t.val_mono hAB)
  nonempty' := ⟨∅, t.forcesNotMem_empty p⟩
  directed' A hA B hB := ⟨A ∪ B, by
    change Disjoint (toRegularOpen p) (t.val (A ∪ B))
    rw [t.val_union]; exact hA.sup_right hB, subset_union_left, subset_union_right⟩

theorem coe_hopelessIdeal (t : GenericUltrafilter P Ω) (p : P) :
    (t.hopelessIdeal p : Set (Set Ω)) = {A : Set Ω | t.ForcesNotMem p A} := rfl

@[simp, grind =]
theorem mem_hopelessIdeal_iff {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    A ∈ t.hopelessIdeal p ↔ t.ForcesNotMem p A := Iff.rfl

theorem mem_dualFilter_hopelessIdeal_iff {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω} :
    A ∈ (t.hopelessIdeal p).dualFilter ↔ t.ForcesMem p A := by
  rw [Order.Ideal.mem_dualFilter_iff, mem_hopelessIdeal_iff, forcesNotMem_iff_forcesMem_compl,
    compl_compl]

/-- `Set.univ` never belongs to `t.hopelessIdeal p`. -/
theorem univ_notMem_hopelessIdeal (t : GenericUltrafilter P Ω) (p : P) :
    (Set.univ : Set Ω) ∉ t.hopelessIdeal p := (t.forcesMem_univ p).not_forcesNotMem

/-- Strengthening a condition enlarges its hopeless ideal: `q ≤ p → t.hopelessIdeal p ≤
t.hopelessIdeal q`. -/
theorem hopelessIdeal_anti (t : GenericUltrafilter P Ω) {p q : P} (hq : q ≤ p) :
    t.hopelessIdeal p ≤ t.hopelessIdeal q := fun _ hA ↦ hA.mono_cond hq

private lemma inf_compl_ne_bot_of_not_le {B : Type*} [BooleanAlgebra B] {a b : B}
    (h : ¬ a ≤ b) : a ⊓ bᶜ ≠ ⊥ :=
  fun hbot ↦ h ((le_compl_iff_disjoint_right.mpr (disjoint_iff.mpr hbot)).trans_eq (compl_compl b))

private lemma exists_le_toRegularOpen_le_of_inf_ne_bot {p : P} {u : RegularOpenAlgebra P}
    (hne : toRegularOpen p ⊓ u ≠ ⊥) : ∃ q ≤ p, toRegularOpen q ≤ u := by
  obtain ⟨r, hr⟩ := exists_toRegularOpen_le hne
  obtain ⟨q, hqr, hqp⟩ := compat_iff.mp (toRegularOpen_le_iff.mp (hr.trans inf_le_left) r le_rfl)
  exact ⟨q, hqp, (toRegularOpen.monotone hqr).trans (hr.trans inf_le_right)⟩

private lemma exists_index_inf_ne_bot {ι : Sort*} {p : P} {F : ι → RegularOpenAlgebra P}
    (hp : toRegularOpen p ≤ ⨆ i, F i) : ∃ i : ι, toRegularOpen p ⊓ F i ≠ ⊥ := by
  have hne : (⨆ i, toRegularOpen p ⊓ F i) ≠ ⊥ := by
    rw [← inf_iSup_eq, inf_of_le_left hp]; exact toRegularOpen_ne_bot p
  by_contra! hall; exact hne (iSup_eq_bot.mpr hall)

/-- Positive-set forcing characterization: `A ∉ t.hopelessIdeal p ↔ ∃ q ≤ p, t.ForcesMem q A`. -/
theorem notMem_hopelessIdeal_iff_exists_le_forcesMem {t : GenericUltrafilter P Ω} {p : P}
    {A : Set Ω} : A ∉ t.hopelessIdeal p ↔ ∃ q ≤ p, t.ForcesMem q A := by
  rw [mem_hopelessIdeal_iff, forcesNotMem_iff, disjoint_iff]
  refine ⟨fun hne ↦ exists_le_toRegularOpen_le_of_inf_ne_bot hne, fun ⟨q, hqp, hqA⟩ hbot ↦ ?_⟩
  exact toRegularOpen_ne_bot q
    (le_bot_iff.mp ((le_inf (toRegularOpen.monotone hqp) hqA).trans_eq hbot))

/-- Characterization of when `t.val A = ⊥` in terms of hopeless ideals across all conditions. -/
theorem val_eq_bot_iff_forall_mem_hopelessIdeal {t : GenericUltrafilter P Ω} {A : Set Ω} :
    t.val A = ⊥ ↔ ∀ p : P, A ∈ t.hopelessIdeal p :=
  ⟨fun h p ↦ by rw [mem_hopelessIdeal_iff, forcesNotMem_iff, h]; exact disjoint_bot_right,
    fun h ↦ by
      by_contra hne
      obtain ⟨p, hp⟩ := exists_toRegularOpen_le hne
      exact (ForcesMem.not_forcesNotMem hp) (h p)⟩

/-- Characterization of when `t.val A = ⊤` in terms of `ForcesMem` across all conditions. -/
theorem val_eq_top_iff_forall_forcesMem {t : GenericUltrafilter P Ω} {A : Set Ω} :
    t.val A = ⊤ ↔ ∀ p : P, t.ForcesMem p A := by
  rw [← compl_eq_bot, ← t.val_compl, val_eq_bot_iff_forall_mem_hopelessIdeal]
  exact forall_congr' fun _ ↦ mem_hopelessIdeal_iff.trans forcesMem_iff_forcesNotMem_compl.symm

/-- Restriction inequality characterization: `(t.hopelessIdeal p).restrict A ≤ t.hopelessIdeal q`
holds if and only if `t.hopelessIdeal p ≤ t.hopelessIdeal q` and `t.ForcesMem q A`. -/
theorem restrict_hopelessIdeal_le_iff {t : GenericUltrafilter P Ω} {p q : P} {A : Set Ω} :
    (t.hopelessIdeal p).restrict A ≤ t.hopelessIdeal q ↔
      t.hopelessIdeal p ≤ t.hopelessIdeal q ∧ t.ForcesMem q A := by
  rw [Order.Ideal.restrict_le_iff, mem_hopelessIdeal_iff, ← forcesMem_iff_forcesNotMem_compl]

/-- If `q ≤ p` and `q` forces `A ∈ Ḋ`, then `t.hopelessIdeal q` extends
`(t.hopelessIdeal p).restrict A`. -/
theorem restrict_hopelessIdeal_le_of_le_of_forcesMem {t : GenericUltrafilter P Ω} {p q : P}
    {A : Set Ω} (hqp : q ≤ p) (hqA : t.ForcesMem q A) :
    (t.hopelessIdeal p).restrict A ≤ t.hopelessIdeal q :=
  restrict_hopelessIdeal_le_iff.mpr ⟨t.hopelessIdeal_anti hqp, hqA⟩

/-- For `A ∉ t.hopelessIdeal p`, some `q ≤ p` extends `(t.hopelessIdeal p).restrict A`. -/
theorem exists_le_restrict_hopelessIdeal_le {t : GenericUltrafilter P Ω} {p : P} {A : Set Ω}
    (hA : A ∉ t.hopelessIdeal p) :
    ∃ q ≤ p, (t.hopelessIdeal p).restrict A ≤ t.hopelessIdeal q :=
  let ⟨q, hqp, hqA⟩ := notMem_hopelessIdeal_iff_exists_le_forcesMem.mp hA
  ⟨q, hqp, restrict_hopelessIdeal_le_of_le_of_forcesMem hqp hqA⟩

/-- The family $\mathbb{J}^t = \{J^t_p \mid p \in P\}$ of hopeless ideals associated to `t`. -/
def idealFamily (t : GenericUltrafilter P Ω) : Set (Order.Ideal (Set Ω)) :=
  Set.range t.hopelessIdeal

theorem idealFamily_def (t : GenericUltrafilter P Ω) :
    t.idealFamily = Set.range t.hopelessIdeal := rfl

@[simp, grind =]
theorem mem_idealFamily_iff {t : GenericUltrafilter P Ω} {J : Order.Ideal (Set Ω)} :
    J ∈ t.idealFamily ↔ ∃ p : P, t.hopelessIdeal p = J := Iff.rfl

end Basic

/-! ### Pre-nice forcing pairs, suitable parameters, and $V$-normality -/

section PreNice

variable {P : Type w} [Preorder P] {Ω : Type u}

/-- A generic ultrafilter name `t` on a preorder `Ω` is *pre-nice* if every `t.hopelessIdeal p` is
fine normal (`Order.Ideal.IsFineNormal`). -/
def IsPreNice [Preorder Ω] (t : GenericUltrafilter P Ω) : Prop :=
  ∀ p : P, (t.hopelessIdeal p).IsFineNormal

theorem isPreNice_def [Preorder Ω] (t : GenericUltrafilter P Ω) :
    t.IsPreNice = ∀ p : P, (t.hopelessIdeal p).IsFineNormal := rfl

@[grind =] theorem isPreNice_iff [Preorder Ω] {t : GenericUltrafilter P Ω} :
    t.IsPreNice ↔ ∀ p : P, (t.hopelessIdeal p).IsFineNormal := Iff.rfl

/-- If `P` is nonempty and `t : GenericUltrafilter P Ω` exists, the carrier `Ω` is nonempty. -/
theorem nonempty_of_nonempty_poset [Nonempty P] (t : GenericUltrafilter P Ω) : Nonempty Ω := by
  obtain ⟨p⟩ := ‹Nonempty P›; by_contra! hemp
  exact t.univ_notMem_hopelessIdeal p
    (Set.eq_empty_of_isEmpty (Set.univ : Set Ω) ▸ (t.hopelessIdeal p).bot_mem)

/-- When `[OrderTop P]`, `t.idealFamily` of any pre-nice `t` is a suitable parameter
(`Order.Ideal.IsSuitableParam`) with minimum `t.hopelessIdeal ⊤`. -/
theorem IsPreNice.isSuitableParam_idealFamily [Preorder Ω] [OrderTop P]
    {t : GenericUltrafilter P Ω} (ht : t.IsPreNice) :
    Order.Ideal.IsSuitableParam t.idealFamily := by
  rw [Order.Ideal.isSuitableParam_iff]
  refine ⟨by rintro _ ⟨p, rfl⟩; exact ht p,
    ⟨t.hopelessIdeal ⊤, ⟨⊤, rfl⟩, by rintro _ ⟨_, rfl⟩; exact t.hopelessIdeal_anti le_top⟩, ?_⟩
  rintro _ ⟨_, rfl⟩ A hA
  exact let ⟨q, _, hq⟩ := exists_le_restrict_hopelessIdeal_le hA; ⟨t.hopelessIdeal q, ⟨q, rfl⟩, hq⟩

/-- The minimum ideal `minIdeal` of `ht.isSuitableParam_idealFamily` is `t.hopelessIdeal ⊤`. -/
theorem IsPreNice.minIdeal_idealFamily [Preorder Ω] [OrderTop P] {t : GenericUltrafilter P Ω}
    (ht : t.IsPreNice) : ht.isSuitableParam_idealFamily.minIdeal = t.hopelessIdeal ⊤ :=
  (ht.isSuitableParam_idealFamily.eq_minIdeal_of_forall_le ⟨⊤, rfl⟩ fun _ ⟨_, hp⟩ ↦
    hp ▸ t.hopelessIdeal_anti le_top).symm

/-- `t` is *forced to be a fine $V$-normal ultrafilter* (`IsVNormal`) if every `Set.Ici a` has
Boolean value `⊤` and every ground regressive map on a forced-positive set is densely forced
constant. -/
def IsVNormal [Preorder Ω] (t : GenericUltrafilter P Ω) : Prop :=
  (∀ a : Ω, t.val (Set.Ici a) = ⊤) ∧
    ∀ (S : Set Ω) (f : Ω → Ω), Set.IsRegressiveOn f S →
      ∀ p : P, t.ForcesMem p S → ∃ q ≤ p, ∃ y : Ω, t.ForcesMem q {x ∈ S | f x = y}

theorem isVNormal_def [Preorder Ω] (t : GenericUltrafilter P Ω) :
    t.IsVNormal = ((∀ a : Ω, t.val (Set.Ici a) = ⊤) ∧ ∀ (S : Set Ω) (f : Ω → Ω),
      Set.IsRegressiveOn f S → ∀ p : P, t.ForcesMem p S →
        ∃ q ≤ p, ∃ y : Ω, t.ForcesMem q {x ∈ S | f x = y}) := rfl

@[grind =] theorem isVNormal_iff [Preorder Ω] {t : GenericUltrafilter P Ω} :
    t.IsVNormal ↔ (∀ a : Ω, t.val (Set.Ici a) = ⊤) ∧ ∀ (S : Set Ω) (f : Ω → Ω),
      Set.IsRegressiveOn f S → ∀ p : P, t.ForcesMem p S →
        ∃ q ≤ p, ∃ y : Ω, t.ForcesMem q {x ∈ S | f x = y} := Iff.rfl

/-- Equivalence between Shelah's pre-niceness and forced $V$-normality: `t.IsPreNice ↔
t.IsVNormal`. -/
theorem isPreNice_iff_isVNormal [Preorder Ω] {t : GenericUltrafilter P Ω} :
    t.IsPreNice ↔ t.IsVNormal := by
  rw [isPreNice_iff, isVNormal_iff]
  refine ⟨fun ht ↦ ⟨fun a ↦ val_eq_top_iff_forall_forcesMem.mpr fun p ↦
    mem_dualFilter_hopelessIdeal_iff.mp ((ht p).Ici_mem_dualFilter a), fun S f hf p hpS ↦ ?_⟩,
    fun ⟨hfine, hfodor⟩ p ↦ ?_⟩
  · obtain ⟨y, hy⟩ := (ht p).isNormal.exists_notMem_fiber_of_isRegressiveOn
      (fun hmem ↦ hpS.not_forcesNotMem hmem) hf
    obtain ⟨q, hqp, hqy⟩ := notMem_hopelessIdeal_iff_exists_le_forcesMem.mp hy
    exact ⟨q, hqp, y, hqy⟩
  · rw [Order.Ideal.isFineNormal_iff, Order.Ideal.isNormal_iff_fodor]
    refine ⟨⟨t.univ_notMem_hopelessIdeal p, fun S hS g hg ↦ ?_⟩, fun a ↦ ?_⟩
    · obtain ⟨p₁, hp₁p, hp₁S⟩ := notMem_hopelessIdeal_iff_exists_le_forcesMem.mp hS
      obtain ⟨q, hqp₁, y, hqy⟩ := hfodor S g hg p₁ hp₁S
      exact ⟨y, notMem_hopelessIdeal_iff_exists_le_forcesMem.mpr ⟨q, hqp₁.trans hp₁p, hqy⟩⟩
    · rw [mem_hopelessIdeal_iff, forcesNotMem_iff_forcesMem_compl, compl_compl, forcesMem_iff,
        hfine a]; exact le_top

/-- On any linear order `Ω` without a maximum element (`[NoMaxOrder Ω]`), `t` is pre-nice iff
`t.val (Set.Iio a) = ⊥` for all `a` and every `f` regressive on `{x | ¬ IsMin x}` is densely forced
constant on a set in `Ḋ`. -/
theorem isPreNice_iff_forall_regressive [LinearOrder Ω] [NoMaxOrder Ω]
    {t : GenericUltrafilter P Ω} :
    t.IsPreNice ↔
      (∀ a : Ω, t.val (Set.Iio a) = ⊥) ∧
        ∀ f : Ω → Ω, Set.IsRegressiveOn f {x : Ω | ¬ IsMin x} →
          ∀ p : P, ∃ q ≤ p, ∃ y : Ω, t.ForcesMem q {x : Ω | f x = y} := by
  rw [isPreNice_iff_isVNormal, isVNormal_iff]
  have hfine_iff : (∀ a : Ω, t.val (Set.Ici a) = ⊤) ↔ ∀ a : Ω, t.val (Set.Iio a) = ⊥ :=
    forall_congr' fun a ↦ by rw [← compl_Ici, t.val_compl, compl_eq_bot]
  rw [hfine_iff]
  refine and_congr_right fun hIio ↦ ⟨fun hfodor f hf p ↦ ?_, fun hglob S g hg p hpS ↦ ?_⟩
  · have hmin_bot : t.val {x : Ω | IsMin x} = ⊥ := by
      by_cases hex : ∃ m : Ω, IsMin m
      · obtain ⟨m, _⟩ := hex; obtain ⟨b, hmb⟩ := exists_gt m
        have hsub : {x : Ω | IsMin x} ⊆ Set.Iio b := fun x hx ↦
          (le_of_not_gt fun hmx ↦ hx.not_lt hmx).trans_lt hmb
        exact le_bot_iff.mp ((t.val_mono hsub).trans_eq (hIio b))
      · push Not at hex
        have hemp : {x : Ω | IsMin x} = ∅ := Set.eq_empty_iff_forall_notMem.mpr hex
        rw [hemp, t.val_empty]
    have hp_nmin : t.ForcesMem p {x : Ω | ¬ IsMin x} := by
      rw [forcesMem_iff]
      have htop : t.val {x : Ω | ¬ IsMin x} = ⊤ := by
        change t.val {x : Ω | IsMin x}ᶜ = ⊤; rw [t.val_compl, hmin_bot, compl_bot]
      rw [htop]; exact le_top
    obtain ⟨q, hqp, y, hqy⟩ := hfodor {x : Ω | ¬ IsMin x} f hf p hp_nmin
    exact ⟨q, hqp, y, hqy.mono (fun _ hx ↦ hx.2 : {x : Ω | ¬ IsMin x ∧ f x = y} ⊆ {x | f x = y})⟩
  · classical
    let pred : Ω → Ω := fun x ↦ if hx : ¬ IsMin x then (not_isMin_iff.mp hx).choose else x
    let f : Ω → Ω := fun x ↦ if x ∈ S then g x else pred x
    have hf : Set.IsRegressiveOn f {x : Ω | ¬ IsMin x} := fun x hx ↦ by
      have hx' : ¬ IsMin x := hx
      by_cases hxS : x ∈ S
      · simpa only [f, hxS, ↓reduceIte] using hg x hxS
      · have hpred : pred x < x := by
          dsimp only [pred]; split_ifs; exact (not_isMin_iff.mp hx').choose_spec
        simpa only [f, hxS, ↓reduceIte] using hpred
    obtain ⟨q, hqp, y, hqy⟩ := hglob f hf p
    have hsub_Sy : S ∩ {x : Ω | f x = y} ⊆ {x ∈ S | g x = y} := fun x hx ↦ by
      rcases hx with ⟨hxS, hfx⟩
      have hfx' : f x = y := hfx
      exact ⟨hxS, by simpa only [f, hxS, ↓reduceIte] using hfx'⟩
    exact ⟨q, hqp, y, ((hpS.mono_cond hqp).inter hqy).mono hsub_Sy⟩

end PreNice

/-! ### Comparing ground ordinal functions, $\kappa$-niceness, and $\mathrm{ext}(f)$ -/

section NiceAndOrderType

variable {P : Type w} [Preorder P] {Ω : Type u}

/-- Boolean truth value $\llbracket f \le_{\dot{D}} g \rrbracket \in \mathrm{RO}(P)$ comparing two
ground functions modulo $\dot{D}$. -/
def ultLeVal {α : Type*} [LE α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    RegularOpenAlgebra P := t.val {x : Ω | f x ≤ g x}

theorem ultLeVal_def {α : Type*} [LE α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultLeVal f g = t.val {x : Ω | f x ≤ g x} := rfl

/-- Boolean truth value $\llbracket f <_{\dot{D}} g \rrbracket \in \mathrm{RO}(P)$. -/
def ultLtVal {α : Type*} [LT α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    RegularOpenAlgebra P := t.val {x : Ω | f x < g x}

theorem ultLtVal_def {α : Type*} [LT α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultLtVal f g = t.val {x : Ω | f x < g x} := rfl

/-- Boolean truth value $\llbracket f =_{\dot{D}} g \rrbracket \in \mathrm{RO}(P)$. -/
def ultEqVal {α : Type*} (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    RegularOpenAlgebra P := t.val {x : Ω | f x = g x}

theorem ultEqVal_def {α : Type*} (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultEqVal f g = t.val {x : Ω | f x = g x} := rfl

@[simp, grind =] theorem ultLeVal_refl {α : Type*} [Preorder α] (t : GenericUltrafilter P Ω)
    (f : Ω → α) : t.ultLeVal f f = ⊤ := by
  have heq : {x : Ω | f x ≤ f x} = Set.univ := Set.eq_univ_of_forall fun _ ↦ le_rfl
  rw [ultLeVal_def, heq, t.val_univ]

@[simp, grind =] theorem ultLtVal_irrefl {α : Type*} [Preorder α] (t : GenericUltrafilter P Ω)
    (f : Ω → α) : t.ultLtVal f f = ⊥ := by
  have heq : {x : Ω | f x < f x} = ∅ := Set.eq_empty_of_forall_notMem fun _ ↦ lt_irrefl _
  rw [ultLtVal_def, heq, t.val_empty]

@[simp, grind =] theorem ultEqVal_refl {α : Type*} (t : GenericUltrafilter P Ω) (f : Ω → α) :
    t.ultEqVal f f = ⊤ := by
  have heq : {x : Ω | f x = f x} = Set.univ := Set.eq_univ_of_forall fun _ ↦ rfl
  rw [ultEqVal_def, heq, t.val_univ]

theorem ultEqVal_comm {α : Type*} (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultEqVal f g = t.ultEqVal g f := by simp only [ultEqVal_def, eq_comm]

@[simp, grind =] theorem compl_ultLeVal {α : Type*} [LinearOrder α] (t : GenericUltrafilter P Ω)
    (f g : Ω → α) : (t.ultLeVal f g)ᶜ = t.ultLtVal g f := by
  rw [ultLeVal_def, ← t.val_compl, ultLtVal_def]; congr 1; ext x; exact not_le

@[simp, grind =] theorem compl_ultLtVal {α : Type*} [LinearOrder α] (t : GenericUltrafilter P Ω)
    (f g : Ω → α) : (t.ultLtVal f g)ᶜ = t.ultLeVal g f := by rw [← compl_ultLeVal, compl_compl]

theorem ultLtVal_le_ultLeVal {α : Type*} [Preorder α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultLtVal f g ≤ t.ultLeVal f g := t.val_mono fun _ hx ↦ le_of_lt hx

theorem ultEqVal_le_ultLeVal {α : Type*} [Preorder α] (t : GenericUltrafilter P Ω) (f g : Ω → α) :
    t.ultEqVal f g ≤ t.ultLeVal f g := t.val_mono fun _ hx ↦ le_of_eq hx

theorem ultLeVal_trans {α : Type*} [Preorder α] (t : GenericUltrafilter P Ω) (f g h : Ω → α) :
    t.ultLeVal f g ⊓ t.ultLeVal g h ≤ t.ultLeVal f h := by
  rw [ultLeVal_def, ultLeVal_def, ← t.val_inter, ultLeVal_def]
  exact t.val_mono fun _ ⟨hfg, hgh⟩ ↦ hfg.trans hgh

theorem ultEqVal_inf_ultLtVal_le_right {α : Type*} [LT α] (t : GenericUltrafilter P Ω)
    (f g₁ g₂ : Ω → α) : t.ultEqVal g₁ g₂ ⊓ t.ultLtVal f g₁ ≤ t.ultLtVal f g₂ := by
  rw [ultEqVal_def, ultLtVal_def, ← t.val_inter, ultLtVal_def]
  refine t.val_mono fun x hx ↦ ?_
  rcases hx with ⟨heq, hlt⟩; change f x < g₂ x; exact heq ▸ hlt

/-- A generic ultrafilter name `t : GenericUltrafilter P Ω` on a preorder `Ω` is *nice to `κ`*
(`κ : Cardinal.{u}`) if `t` is pre-nice and `P` forces $(\kappa^\Omega)^V$ to be pre-wellordered by
$\le_{\dot{D}}$. -/
def IsNiceTo [Preorder Ω] (t : GenericUltrafilter P Ω) (κ : Cardinal.{u}) : Prop :=
  t.IsPreNice ∧ ∀ (S : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord} → RegularOpenAlgebra P) (p : P),
    toRegularOpen p ≤ (⨆ f, S f) → ∃ q ≤ p, ∃ f₀ : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
      toRegularOpen q ≤ S f₀ ∧ ∀ g : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
        toRegularOpen q ⊓ S g ≤ t.ultLeVal f₀.val g.val

theorem isNiceTo_def [Preorder Ω] (t : GenericUltrafilter P Ω) (κ : Cardinal.{u}) :
    t.IsNiceTo κ = (t.IsPreNice ∧
      ∀ (S : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord} → RegularOpenAlgebra P) (p : P),
        toRegularOpen p ≤ (⨆ f, S f) → ∃ q ≤ p, ∃ f₀ : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
          toRegularOpen q ≤ S f₀ ∧ ∀ g : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
            toRegularOpen q ⊓ S g ≤ t.ultLeVal f₀.val g.val) := rfl

@[grind =] theorem isNiceTo_iff [Preorder Ω] {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}} :
    t.IsNiceTo κ ↔ t.IsPreNice ∧
      ∀ (S : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord} → RegularOpenAlgebra P) (p : P),
        toRegularOpen p ≤ (⨆ f, S f) → ∃ q ≤ p, ∃ f₀ : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
          toRegularOpen q ≤ S f₀ ∧ ∀ g : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
            toRegularOpen q ⊓ S g ≤ t.ultLeVal f₀.val g.val := Iff.rfl

/-- Every `κ`-nice generic ultrafilter name is pre-nice. -/
theorem IsNiceTo.isPreNice [Preorder Ω] {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}}
    (ht : t.IsNiceTo κ) : t.IsPreNice := ht.1

/-- `t` forces $\mathrm{ext}(f) = \{g / \dot{D} \mid g <_{\dot{D}} f\}$ to be well-ordered by
$<_{\dot{D}}$. -/
def ForcesExtWellOrdered (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u}) : Prop :=
  ∀ (S : (Ω → Ordinal.{u}) → RegularOpenAlgebra P), (∀ g, S g ≤ t.ultLtVal g f) →
    ∀ p : P, toRegularOpen p ≤ (⨆ g, S g) → ∃ q ≤ p, ∃ g₀ : Ω → Ordinal.{u},
      toRegularOpen q ≤ S g₀ ∧ ∀ g : Ω → Ordinal.{u}, toRegularOpen q ⊓ S g ≤ t.ultLeVal g₀ g

theorem forcesExtWellOrdered_def (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u}) :
    t.ForcesExtWellOrdered f = (∀ (S : (Ω → Ordinal.{u}) → RegularOpenAlgebra P),
      (∀ g, S g ≤ t.ultLtVal g f) → ∀ p : P, toRegularOpen p ≤ (⨆ g, S g) →
        ∃ q ≤ p, ∃ g₀ : Ω → Ordinal.{u}, toRegularOpen q ≤ S g₀ ∧
          ∀ g : Ω → Ordinal.{u}, toRegularOpen q ⊓ S g ≤ t.ultLeVal g₀ g) := rfl

@[grind =] theorem forcesExtWellOrdered_iff {t : GenericUltrafilter P Ω} {f : Ω → Ordinal.{u}} :
    t.ForcesExtWellOrdered f ↔ ∀ (S : (Ω → Ordinal.{u}) → RegularOpenAlgebra P),
      (∀ g, S g ≤ t.ultLtVal g f) → ∀ p : P, toRegularOpen p ≤ (⨆ g, S g) →
        ∃ q ≤ p, ∃ g₀ : Ω → Ordinal.{u}, toRegularOpen q ≤ S g₀ ∧
          ∀ g : Ω → Ordinal.{u}, toRegularOpen q ⊓ S g ≤ t.ultLeVal g₀ g := Iff.rfl

/-- Characterization of `IsNiceTo κ` via forced well-orderedness of `ext(f)`. -/
theorem isNiceTo_iff_isPreNice_and_forall_forcesExtWellOrdered [Preorder Ω]
    {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}} :
    t.IsNiceTo κ ↔
      t.IsPreNice ∧ ∀ f : Ω → Ordinal.{u}, (∀ x, f x < κ.ord) → t.ForcesExtWellOrdered f := by
  rw [isNiceTo_iff]
  refine and_congr_right fun _ ↦ ⟨fun hnice f hf S hSlt p hpS ↦ ?_, fun hext S p hpS ↦ ?_⟩
  · classical
    have : Nonempty P := ⟨p⟩; obtain ⟨x₀⟩ := t.nonempty_of_nonempty_poset
    have hκ_pos : (0 : Ordinal.{u}) < κ.ord := (zero_le (a := f x₀)).trans_lt (hf x₀)
    let trunc : (Ω → Ordinal.{u}) → {h : Ω → Ordinal.{u} // ∀ x, h x < κ.ord} := fun g ↦
      ⟨fun x ↦ if g x < f x then g x else 0, fun x ↦ by
        dsimp only; by_cases hlt : g x < f x
        · simpa only [hlt, ↓reduceIte] using hlt.trans (hf x)
        · simpa only [hlt, ↓reduceIte] using hκ_pos⟩
    have hlt_le_eq : ∀ g : Ω → Ordinal.{u}, t.ultLtVal g f ≤ t.ultEqVal g (trunc g).val :=
      fun g ↦ t.val_mono fun x hx ↦ by
        have hlt : g x < f x := hx
        change g x = if g x < f x then g x else 0; simp only [hlt, ↓reduceIte]
    let S' : {h : Ω → Ordinal.{u} // ∀ x, h x < κ.ord} → RegularOpenAlgebra P :=
      fun h ↦ ⨆ g : Ω → Ordinal.{u}, S g ⊓ t.ultEqVal g h.val
    have hS_le_S' : ∀ g : Ω → Ordinal.{u}, S g ≤ S' (trunc g) := fun g ↦
      (inf_of_le_left ((hSlt g).trans (hlt_le_eq g))).symm.trans_le
        (le_iSup (fun g' : Ω → Ordinal.{u} ↦ S g' ⊓ t.ultEqVal g' (trunc g).val) g)
    obtain ⟨q₁, hq₁p, h₀, hq₁h₀, hmin⟩ :=
      hnice S' p (hpS.trans (iSup_le fun g ↦ (hS_le_S' g).trans (le_iSup S' (trunc g))))
    obtain ⟨g₀, hg₀⟩ := exists_index_inf_ne_bot hq₁h₀
    obtain ⟨q, hqq₁, hq_le⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hg₀
    refine ⟨q, hqq₁.trans hq₁p, g₀, hq_le.trans inf_le_left, fun g ↦ ?_⟩
    have h1 : toRegularOpen q ≤ t.ultLeVal g₀ h₀.val :=
      (hq_le.trans inf_le_right).trans (t.ultEqVal_le_ultLeVal g₀ h₀.val)
    have h2 : toRegularOpen q ⊓ S g ≤ t.ultLeVal h₀.val (trunc g).val :=
      (inf_le_inf (toRegularOpen.monotone hqq₁) (hS_le_S' g)).trans (hmin (trunc g))
    have h3 : S g ≤ t.ultLeVal (trunc g).val g :=
      (hSlt g).trans ((hlt_le_eq g).trans
        (t.ultEqVal_comm g (trunc g).val ▸ t.ultEqVal_le_ultLeVal (trunc g).val g))
    exact (le_inf ((le_inf (inf_le_left.trans h1) h2).trans (t.ultLeVal_trans g₀ h₀.val
        (trunc g).val))
      (inf_le_right.trans h3)).trans (t.ultLeVal_trans g₀ (trunc g).val g)
  · obtain ⟨h₁, hh₁⟩ := exists_index_inf_ne_bot hpS
    obtain ⟨p₁, hp₁p, hp₁S⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hh₁
    by_cases hmin₁ : ∀ g, toRegularOpen p₁ ⊓ S g ≤ t.ultLeVal h₁.val g.val
    · exact ⟨p₁, hp₁p, h₁, hp₁S, hmin₁⟩
    · push Not at hmin₁; obtain ⟨h₂, hh₂⟩ := hmin₁
      have hh₂_ne : toRegularOpen p₁ ⊓ (S h₂ ⊓ t.ultLtVal h₂.val h₁.val) ≠ ⊥ := by
        rw [← inf_assoc, ← t.compl_ultLeVal h₁.val h₂.val]; exact inf_compl_ne_bot_of_not_le hh₂
      obtain ⟨p₂, hp₂p₁, hp₂_le⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hh₂_ne
      let T : (Ω → Ordinal.{u}) → RegularOpenAlgebra P := fun g ↦
        (⨆ (h : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord}) (_ : g = h.val), S h) ⊓
          t.ultLtVal g h₁.val
      have hT_eval : ∀ h : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord},
          T h.val = S h ⊓ t.ultLtVal h.val h₁.val := fun h ↦ by
        have hsup : (⨆ (h' : {f : Ω →
            Ordinal.{u} // ∀ x, f x < κ.ord}) (_ : h.val = h'.val), S h') =
            S h := le_antisymm (iSup₂_le fun h' heq ↦ Subtype.ext heq ▸ le_rfl)
          (le_iSup₂_of_le h rfl le_rfl)
        dsimp only [T]; rw [hsup]
      obtain ⟨q, hqp₂, g₀, hqT, hqmin⟩ :=
        hext h₁.val h₁.property T (fun _ ↦ inf_le_right) p₂
          (hp₂_le.trans ((hT_eval h₂).symm.trans_le (le_iSup T h₂.val)))
      have hex_f₀ : ∃ f₀ : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord}, g₀ = f₀.val := by
        by_contra! hall
        exact toRegularOpen_ne_bot q (le_bot_iff.mp ((hqT.trans inf_le_left).trans_eq
          (iSup₂_eq_bot.mpr fun h heq ↦ False.elim (hall h heq))))
      obtain ⟨f₀, rfl⟩ := hex_f₀; rw [hT_eval f₀] at hqT
      refine ⟨q, hqp₂.trans (hp₂p₁.trans hp₁p), f₀, hqT.trans inf_le_left, fun g ↦ ?_⟩
      have hsplit : toRegularOpen q ⊓ S g =
          (toRegularOpen q ⊓ S g ⊓ t.ultLtVal g.val h₁.val) ⊔
            (toRegularOpen q ⊓ S g ⊓ t.ultLeVal h₁.val g.val) := by
        rw [← inf_sup_left, ← t.compl_ultLtVal g.val h₁.val, sup_compl_eq_top, inf_top_eq]
      rw [hsplit]
      refine sup_le (by rw [inf_assoc, ← hT_eval g]; exact hqmin g.val) ?_
      exact (le_inf ((inf_le_left.trans inf_le_left).trans
        ((hqT.trans inf_le_right).trans (t.ultLtVal_le_ultLeVal f₀.val h₁.val))) inf_le_right).trans
        (t.ultLeVal_trans f₀.val h₁.val g.val)

/-- Monotonicity of `IsNiceTo` in the cardinal bound: `κ₁ ≤ κ₂ → t.IsNiceTo κ₂ → t.IsNiceTo κ₁`. -/
theorem IsNiceTo.mono [Preorder Ω] {t : GenericUltrafilter P Ω} {κ₁ κ₂ : Cardinal.{u}}
    (hκ : κ₁ ≤ κ₂) (ht : t.IsNiceTo κ₂) : t.IsNiceTo κ₁ := by
  rw [isNiceTo_iff_isPreNice_and_forall_forcesExtWellOrdered] at ht ⊢
  exact ⟨ht.1, fun f hf ↦ ht.2 f fun x ↦ (hf x).trans_le (Cardinal.ord_le_ord.mpr hκ)⟩

/-- Magidor's dense ordinal-assignment criterion for `IsNiceTo κ`. -/
theorem IsPreNice.isNiceTo_of_dense_ordinal_assignment.{v} [Preorder Ω]
    {t : GenericUltrafilter P Ω} (ht : t.IsPreNice) {κ : Cardinal.{u}}
    (R : P → {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord} → Ordinal.{v} → Prop)
    (hdense : ∀ (f : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord}) (p : P),
      ∃ q ≤ p, ∃ δ : Ordinal.{v}, R q f δ)
    (hmono : ∀ {p q : P} {f g : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord}}
      {δ₁ δ₂ : Ordinal.{v}},
      R p f δ₁ → R q g δ₂ → q ≤ p → toRegularOpen q ≤ t.ultLtVal g.val f.val → δ₂ < δ₁) :
    t.IsNiceTo κ := by
  refine ⟨ht, fun S p hpS ↦ ?_⟩
  let M : Set Ordinal.{v} :=
    {δ | ∃ (r : P) (f : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord}),
      r ≤ p ∧ toRegularOpen r ≤ S f ∧ R r f δ}
  have hMne : M.Nonempty := by
    obtain ⟨f₁, hf₁⟩ := exists_index_inf_ne_bot hpS
    obtain ⟨p₁, hp₁p, hp₁S⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hf₁
    obtain ⟨r₁, hr₁p₁, δ₁, hR₁⟩ := hdense f₁ p₁
    exact ⟨δ₁, r₁, f₁, hr₁p₁.trans hp₁p, (toRegularOpen.monotone hr₁p₁).trans hp₁S, hR₁⟩
  obtain ⟨q, f₀, hqp, hqS, hRq⟩ := csInf_mem hMne
  refine ⟨q, hqp, f₀, hqS, fun g ↦ ?_⟩
  by_contra hnle
  have hne_g : toRegularOpen q ⊓ (S g ⊓ t.ultLtVal g.val f₀.val) ≠ ⊥ := by
    rw [← inf_assoc, ← t.compl_ultLeVal f₀.val g.val]; exact inf_compl_ne_bot_of_not_le hnle
  obtain ⟨q₁, hq₁q, hq₁_le⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hne_g
  obtain ⟨q₂, hq₂q₁, δ₂, hR₂⟩ := hdense g q₁
  have hq₂q : q₂ ≤ q := hq₂q₁.trans hq₁q
  have hlt : δ₂ < sInf M :=
    hmono hRq hR₂ hq₂q ((toRegularOpen.monotone hq₂q₁).trans (hq₁_le.trans inf_le_right))
  exact hlt.not_ge (csInf_le (OrderBot.bddBelow M)
    ⟨q₂, g, hq₂q.trans hqp, (toRegularOpen.monotone hq₂q₁).trans (hq₁_le.trans inf_le_left), hR₂⟩)

/-- Boolean truth value $\llbracket \mathrm{otp}(\mathrm{ext}(f)) < \delta \rrbracket \in
\mathrm{RO}(P)$, defined by transfinite recursion on $\delta : \mathrm{Ordinal}^{\max u w}$. -/
noncomputable def otpLtVal (t : GenericUltrafilter P Ω) :
    Ordinal.{max u w} → (Ω → Ordinal.{u}) → RegularOpenAlgebra P :=
  WellFounded.fix (C := fun _ ↦ (Ω → Ordinal.{u}) → RegularOpenAlgebra P)
    (wellFounded_lt (α := Ordinal.{max u w})) fun δ ih f ↦
      ⨆ γ : Set.Iio δ, ⨅ g : Ω → Ordinal.{u}, t.ultLtVal g f ⇨ ih γ.val γ.property g

/-- Boolean truth value $\llbracket \mathrm{otp}(\mathrm{ext}(f)) \le \delta \rrbracket \in
\mathrm{RO}(P)$. -/
noncomputable def otpLeVal (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : RegularOpenAlgebra P :=
  ⨅ g : Ω → Ordinal.{u}, t.ultLtVal g f ⇨ t.otpLtVal δ g

theorem otpLeVal_def (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) :
    t.otpLeVal f δ = ⨅ g : Ω → Ordinal.{u}, t.ultLtVal g f ⇨ t.otpLtVal δ g := rfl

/-- Recursive unfolding `t.otpLtVal δ f = ⨆ γ : Set.Iio δ, t.otpLeVal f γ.1`. -/
theorem otpLtVal_eq (t : GenericUltrafilter P Ω) (δ : Ordinal.{max u w})
    (f : Ω → Ordinal.{u}) : t.otpLtVal δ f = ⨆ γ : Set.Iio δ, t.otpLeVal f γ.val :=
  congrFun (WellFounded.fix_eq (C := fun _ ↦ (Ω → Ordinal.{u}) → RegularOpenAlgebra P)
    (wellFounded_lt (α := Ordinal.{max u w}))
    (fun δ' ih f' ↦ ⨆ γ : Set.Iio δ', ⨅ g : Ω →
        Ordinal.{u}, t.ultLtVal g f' ⇨ ih γ.val γ.property g) δ) f

@[simp] theorem otpLtVal_zero (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u}) :
    t.otpLtVal 0 f = ⊥ := by
  rw [t.otpLtVal_eq 0 f]
  exact iSup_eq_bot.mpr fun γ ↦ False.elim (not_lt_of_ge (zero_le (a := γ.val)) γ.property)

/-- Boolean truth value $\llbracket \mathrm{otp}(\mathrm{ext}(f)) = \delta \rrbracket \in
\mathrm{RO}(P)$. -/
noncomputable def otpEqVal (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : RegularOpenAlgebra P := t.otpLeVal f δ ⊓ (t.otpLtVal δ f)ᶜ

theorem otpEqVal_def (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : t.otpEqVal f δ = t.otpLeVal f δ ⊓ (t.otpLtVal δ f)ᶜ := rfl

/-- Monotonicity of `t.otpLtVal` in the ordinal bound `δ`. -/
theorem otpLtVal_mono (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u}) :
    Monotone (fun δ : Ordinal.{max u w} ↦ t.otpLtVal δ f) := fun δ₁ δ₂ hle ↦ by
  change t.otpLtVal δ₁ f ≤ t.otpLtVal δ₂ f; rw [t.otpLtVal_eq δ₁ f, t.otpLtVal_eq δ₂ f]
  exact iSup_le fun γ ↦ le_iSup
      (fun γ' : Set.Iio δ₂ ↦ t.otpLeVal f γ'.val) ⟨γ.val, γ.property.trans_le hle⟩

/-- If `γ < δ`, then `t.otpLeVal f γ ≤ t.otpLtVal δ f`. -/
theorem otpLeVal_le_otpLtVal_of_lt (t : GenericUltrafilter P Ω) (f : Ω → Ordinal.{u})
    {γ δ : Ordinal.{max u w}} (h : γ < δ) : t.otpLeVal f γ ≤ t.otpLtVal δ f := by
  rw [t.otpLtVal_eq δ f]; exact le_iSup (fun γ' : Set.Iio δ ↦ t.otpLeVal f γ'.val) ⟨γ, h⟩

/-- Congruence of `t.otpLeVal` under $=_{\dot{D}}$. -/
theorem ultEqVal_inf_otpLeVal_le (t : GenericUltrafilter P Ω) (f₁ f₂ : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : t.ultEqVal f₁ f₂ ⊓ t.otpLeVal f₁ δ ≤ t.otpLeVal f₂ δ := by
  rw [otpLeVal_def]; refine le_iInf fun g ↦ le_himp_iff.mpr ?_
  have hlt : t.ultEqVal f₁ f₂ ⊓ t.ultLtVal g f₂ ≤ t.ultLtVal g f₁ := by
    rw [t.ultEqVal_comm f₁ f₂]; exact t.ultEqVal_inf_ultLtVal_le_right g f₂ f₁
  have hstep : t.otpLeVal f₁ δ ⊓ t.ultLtVal g f₁ ≤ t.otpLtVal δ g :=
    le_himp_iff.mp (iInf_le (fun g' : Ω → Ordinal.{u} ↦ t.ultLtVal g' f₁ ⇨ t.otpLtVal δ g') g)
  exact (( by ac_rfl : (t.ultEqVal f₁ f₂ ⊓ t.otpLeVal f₁ δ) ⊓ t.ultLtVal g f₂ =
    t.otpLeVal f₁ δ ⊓ (t.ultEqVal f₁ f₂ ⊓ t.ultLtVal g f₂)).trans_le (inf_le_inf_left _ hlt)).trans
    hstep

/-- Congruence of `t.otpLtVal` under $=_{\dot{D}}$. -/
theorem ultEqVal_inf_otpLtVal_le (t : GenericUltrafilter P Ω) (f₁ f₂ : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : t.ultEqVal f₁ f₂ ⊓ t.otpLtVal δ f₁ ≤ t.otpLtVal δ f₂ := by
  rw [t.otpLtVal_eq δ f₁, t.otpLtVal_eq δ f₂, inf_iSup_eq]
  exact iSup_le fun γ ↦ (t.ultEqVal_inf_otpLeVal_le f₁ f₂ γ.val).trans
    (le_iSup (fun γ' : Set.Iio δ ↦ t.otpLeVal f₂ γ'.val) γ)

/-- A condition `p : P` forces $\mathrm{otp}(\mathrm{ext}(f)) = \delta$ if
`toRegularOpen p ≤ t.otpEqVal f δ`. -/
def ForcesExtOrderType (t : GenericUltrafilter P Ω) (p : P) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : Prop := toRegularOpen p ≤ t.otpEqVal f δ

theorem forcesExtOrderType_def (t : GenericUltrafilter P Ω) (p : P) (f : Ω → Ordinal.{u})
    (δ : Ordinal.{max u w}) : t.ForcesExtOrderType p f δ = (toRegularOpen p ≤ t.otpEqVal f δ) :=
  rfl

@[grind =] theorem forcesExtOrderType_iff {t : GenericUltrafilter P Ω} {p : P}
    {f : Ω → Ordinal.{u}} {δ : Ordinal.{max u w}} :
    t.ForcesExtOrderType p f δ ↔ toRegularOpen p ≤ t.otpEqVal f δ := Iff.rfl

/-- Downward persistence of `ForcesExtOrderType` under strengthening `q ≤ p`. -/
theorem ForcesExtOrderType.mono_cond {t : GenericUltrafilter P Ω} {p q : P}
    {f : Ω → Ordinal.{u}} {δ : Ordinal.{max u w}} (hq : q ≤ p)
    (h : t.ForcesExtOrderType p f δ) : t.ForcesExtOrderType q f δ :=
  (toRegularOpen.monotone hq).trans h

/-- Strict monotonicity of forced extension order-types: if `p` forces `otp(ext(f)) = δ₁`,
`q ≤ p` forces `otp(ext(g)) = δ₂`, and `q` forces `g <_{Ḋ} f`, then `δ₂ < δ₁`. -/
theorem lt_of_forcesExtOrderType_of_forcesLt {t : GenericUltrafilter P Ω} {p q : P}
    {f g : Ω → Ordinal.{u}} {δ₁ δ₂ : Ordinal.{max u w}}
    (hp : t.ForcesExtOrderType p f δ₁) (hq : t.ForcesExtOrderType q g δ₂)
    (hqp : q ≤ p) (hlt : toRegularOpen q ≤ t.ultLtVal g f) : δ₂ < δ₁ := by
  by_contra! hle
  have hstep : t.otpLeVal f δ₁ ⊓ t.ultLtVal g f ≤ t.otpLtVal δ₁ g :=
    le_himp_iff.mp (iInf_le (fun g' : Ω → Ordinal.{u} ↦ t.ultLtVal g' f ⇨ t.otpLtVal δ₁ g') g)
  have hq_lt_δ₂ : toRegularOpen q ≤ t.otpLtVal δ₂ g :=
    ((le_inf ((hp.mono_cond hqp).trans inf_le_left) hlt).trans hstep).trans (t.otpLtVal_mono g hle)
  exact toRegularOpen_ne_bot q
    (le_bot_iff.mp ((le_inf hq_lt_δ₂ (hq.trans inf_le_right)).trans_eq inf_compl_eq_bot))

private lemma exists_ordinal_stabilize.{v} {α : Type*} [PartialOrder α] [Small.{v} α]
    (Φ : Ordinal.{v} → α) (hΦ : Monotone Φ) :
    ∃ δ₀ : Ordinal.{v}, ∀ δ : Ordinal.{v}, δ₀ ≤ δ → Φ δ = Φ δ₀ := by
  have : Small.{v} (Set.range Φ) := small_subset (Set.subset_univ _)
  let μ : Set.range Φ → Ordinal.{v} := fun x ↦ sInf {γ : Ordinal.{v} | Φ γ = x.val}
  have hμ_spec : ∀ x : Set.range Φ, Φ (μ x) = x.val := fun x ↦ by
    obtain ⟨γ, hγ⟩ := x.property; exact csInf_mem (s := {γ : Ordinal.{v} | Φ γ = x.val}) ⟨γ, hγ⟩
  have hbdd : BddAbove (Set.range μ) := Ordinal.bddAbove_of_small
  let δ₀ : Ordinal.{v} := ⨆ x : Set.range Φ, μ x
  exact ⟨δ₀, fun δ hδ ↦
    le_antisymm ((hμ_spec ⟨Φ δ, ⟨δ, rfl⟩⟩).symm.trans_le (hΦ (le_ciSup hbdd ⟨Φ δ, ⟨δ, rfl⟩⟩)))
      (hΦ hδ)⟩

private lemma small_subtype_forall_le (h : Ω → Ordinal.{u}) :
    Small.{max u w} {g : Ω → Ordinal.{u} // ∀ x, g x ≤ h x} := by
  have : ∀ x : Ω, Small.{u} (Set.Iio (Order.succ (h x))) :=
    fun x ↦ Ordinal.small_Iio (Order.succ (h x))
  let carrier : Type u := ∀ x : Ω, Shrink.{u} (Set.Iio (Order.succ (h x)))
  exact ⟨ULift.{w, u} carrier, ⟨{
    toFun := fun g ↦ ULift.up fun x ↦
      equivShrink (Set.Iio (Order.succ (h x))) ⟨g.val x, Order.lt_succ_iff.mpr (g.property x)⟩
    invFun := fun c ↦
      ⟨fun x ↦ ((equivShrink (Set.Iio (Order.succ (h x)))).symm (c.down x)).val,
        fun x ↦ Order.lt_succ_iff.mp
          ((equivShrink (Set.Iio (Order.succ (h x)))).symm (c.down x)).property⟩
    left_inv := fun g ↦ by ext x; simp
    right_inv := fun c ↦ by ext x; simp }⟩⟩

/-- Density of conditions deciding `otp(ext(f))`: if `t.IsNiceTo κ` and `∀ x, f x < κ.ord`, then
`{q : P | ∃ δ, t.ForcesExtOrderType q f δ}` is dense in `P`. -/
theorem IsNiceTo.isDense_forcesExtOrderType [Preorder Ω] {t : GenericUltrafilter P Ω}
    {κ : Cardinal.{u}} (ht : t.IsNiceTo κ) {f : Ω → Ordinal.{u}} (hf : ∀ x, f x < κ.ord) :
    IsDense {q : P | ∃ δ : Ordinal.{max u w}, t.ForcesExtOrderType q f δ} := by
  rw [isDense_iff]; intro p
  have : Small.{max u w} (RegularOpenAlgebra P) :=
    ⟨ULift.{u, w} (RegularOpenAlgebra P), ⟨Equiv.ulift.symm⟩⟩
  choose δStab hδStab using fun h : Ω → Ordinal.{u} ↦
    exists_ordinal_stabilize (fun δ ↦ t.otpLtVal δ h) (t.otpLtVal_mono h)
  let decidedVal : (Ω → Ordinal.{u}) → RegularOpenAlgebra P :=
    fun h ↦ ⨆ δ : Set.Iio (Order.succ (δStab h)), t.otpEqVal h δ.val
  have hotpEq_le_decided : ∀ (h : Ω → Ordinal.{u}) (δ : Ordinal.{max u w}),
      t.otpEqVal h δ ≤ decidedVal h := fun h δ ↦ by
    by_cases hlt : δ < Order.succ (δStab h)
    · exact le_iSup (fun δ' : Set.Iio (Order.succ (δStab h)) ↦ t.otpEqVal h δ'.val) ⟨δ, hlt⟩
    · have hge : δStab h ≤ δ := (Order.lt_succ (δStab h)).le.trans (not_lt.mp hlt)
      have hsucc_eq : t.otpLtVal (Order.succ δ) h = t.otpLtVal δ h :=
        (hδStab h (Order.succ δ) (hge.trans (Order.lt_succ δ).le)).trans (hδStab h δ hge).symm
      have hbot : t.otpEqVal h δ = ⊥ := le_bot_iff.mp ((inf_le_inf_right _
        ((t.otpLeVal_le_otpLtVal_of_lt h (Order.lt_succ δ)).trans_eq hsucc_eq)).trans_eq
        inf_compl_eq_bot)
      rw [hbot]; exact bot_le
  have hdecided_le_lt : ∀ h : Ω → Ordinal.{u},
      decidedVal h ≤ t.otpLtVal (Order.succ (δStab h)) h :=
    fun h ↦ iSup_le fun δ ↦ inf_le_left.trans (t.otpLeVal_le_otpLtVal_of_lt h δ.property)
  by_cases hp_dec : toRegularOpen p ≤ decidedVal f
  · obtain ⟨δ, hδ⟩ := exists_index_inf_ne_bot hp_dec
    obtain ⟨q, hqp, hqδ⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot hδ
    exact ⟨q, hqp, δ.val, hqδ⟩
  · exfalso
    obtain ⟨p₀, _, hp₀_compl⟩ :=
      exists_le_toRegularOpen_le_of_inf_ne_bot (inf_compl_ne_bot_of_not_le hp_dec)
    let S : {h : Ω → Ordinal.{u} // ∀ x, h x < κ.ord} → RegularOpenAlgebra P :=
      fun h ↦ (decidedVal h.val)ᶜ
    obtain ⟨q, _, h₀, hqS, hmin⟩ := ht.2 S p₀ (hp₀_compl.trans (le_iSup S ⟨f, hf⟩))
    have : Small.{max u w} {g : Ω → Ordinal.{u} // ∀ x, g x ≤ h₀.val x} :=
      small_subtype_forall_le h₀.val
    let boundFn : {g : Ω → Ordinal.{u} // ∀ x, g x ≤ h₀.val x} → Ordinal.{max u w} :=
      fun g ↦ Order.succ (δStab g.val)
    have hbdd_star : BddAbove (Set.range boundFn) := Ordinal.bddAbove_of_small
    let δStar : Ordinal.{max u w} := ⨆ g : {g : Ω → Ordinal.{u} // ∀ x, g x ≤ h₀.val x}, boundFn g
    have hq_le_star : toRegularOpen q ≤ t.otpLeVal h₀.val δStar := by
      rw [otpLeVal_def]; refine le_iInf fun g ↦ le_himp_iff.mpr ?_
      let g' : {g' : Ω → Ordinal.{u} // ∀ x, g' x ≤ h₀.val x} :=
        ⟨fun x ↦ min (g x) (h₀.val x), fun x ↦ min_le_right _ _⟩
      have hg'_lt_κ : ∀ x, g'.val x < κ.ord := fun x ↦ (g'.property x).trans_lt (h₀.property x)
      have hlt_le : t.ultLtVal g h₀.val ≤ t.ultLtVal g'.val h₀.val ⊓ t.ultEqVal g'.val g := by
        rw [ultLtVal_def, ultLtVal_def, ultEqVal_def, ← t.val_inter]
        refine t.val_mono fun x hx ↦ ?_
        have hx' : g x < h₀.val x := hx; exact ⟨min_lt_iff.mpr (Or.inl hx'), min_eq_left hx'.le⟩
      have hdec_g' : toRegularOpen q ⊓ t.ultLtVal g'.val h₀.val ≤ decidedVal g'.val := by
        have hdisj : Disjoint (toRegularOpen q ⊓ S ⟨g'.val, hg'_lt_κ⟩)
            (t.ultLtVal g'.val h₀.val) := by
          rw [← le_compl_iff_disjoint_right, t.compl_ultLtVal]; exact hmin ⟨g'.val, hg'_lt_κ⟩
        have hdisj' : Disjoint (toRegularOpen q ⊓ t.ultLtVal g'.val h₀.val)
            (decidedVal g'.val)ᶜ := by
          rw [disjoint_iff] at hdisj ⊢
          calc
            (toRegularOpen q ⊓ t.ultLtVal g'.val h₀.val) ⊓ (decidedVal g'.val)ᶜ
              = (toRegularOpen q ⊓ S ⟨g'.val, hg'_lt_κ⟩) ⊓ t.ultLtVal g'.val h₀.val := by
                dsimp only [S]; ac_rfl
            _ = ⊥ := hdisj
        exact (le_compl_iff_disjoint_right.mpr hdisj').trans_eq (compl_compl _)
      have hlt_star_g' : toRegularOpen q ⊓ t.ultLtVal g'.val h₀.val ≤ t.otpLtVal δStar g'.val :=
        hdec_g'.trans ((hdecided_le_lt g'.val).trans (t.otpLtVal_mono g'.val
            (le_ciSup hbdd_star g')))
      calc
        toRegularOpen q ⊓ t.ultLtVal g h₀.val
          ≤ toRegularOpen q ⊓ (t.ultLtVal g'.val h₀.val ⊓ t.ultEqVal g'.val g) :=
            inf_le_inf_left _ hlt_le
        _ = t.ultEqVal g'.val g ⊓ (toRegularOpen q ⊓ t.ultLtVal g'.val h₀.val) := by ac_rfl
        _ ≤ t.ultEqVal g'.val g ⊓ t.otpLtVal δStar g'.val := inf_le_inf_left _ hlt_star_g'
        _ ≤ t.otpLtVal δStar g := t.ultEqVal_inf_otpLtVal_le g'.val g δStar
    let E : Set Ordinal.{max u w} := {η | toRegularOpen q ⊓ t.otpLeVal h₀.val η ≠ ⊥}
    have hEne : E.Nonempty := ⟨δStar, by
      rw [mem_ofPred_eq, inf_of_le_left hq_le_star]; exact toRegularOpen_ne_bot q⟩
    let η₀ : Ordinal.{max u w} := sInf E
    obtain ⟨r, hrq, hr_η₀⟩ := exists_le_toRegularOpen_le_of_inf_ne_bot (csInf_mem hEne)
    have hr_nlt : toRegularOpen r ≤ (t.otpLtVal η₀ h₀.val)ᶜ := by
      rw [le_compl_iff_disjoint_right, disjoint_iff, t.otpLtVal_eq η₀ h₀.val, inf_iSup_eq]
      refine iSup_eq_bot.mpr fun ξ ↦ ?_
      by_contra hξ_ne
      have hq_ξ_ne : toRegularOpen q ⊓ t.otpLeVal h₀.val ξ.val ≠ ⊥ := fun hbot ↦
        hξ_ne (le_bot_iff.mp ((inf_le_inf_right _ (toRegularOpen.monotone hrq)).trans_eq hbot))
      exact ξ.property.not_ge (csInf_le (OrderBot.bddBelow E) hq_ξ_ne)
    have hr_dec : toRegularOpen r ≤ decidedVal h₀.val :=
      (le_inf hr_η₀ hr_nlt).trans (hotpEq_le_decided h₀.val η₀)
    exact toRegularOpen_ne_bot r (le_bot_iff.mp
      ((le_inf hr_dec ((toRegularOpen.monotone hrq).trans hqS)).trans_eq inf_compl_eq_bot))

end NiceAndOrderType

end GenericUltrafilter

/-! ### Dense subposet restriction and invariance of nice forcing pairs -/

section DenseSubposet

variable {P : Type w} [Preorder P]

/-- The subposet `{q : P // q ≤ p₀ ∧ q ∈ D}` of conditions below `p₀` belonging to `D : Set P`. -/
abbrev DenseSubposet (p₀ : P) (D : Set P) : Type w := {q : P // q ≤ p₀ ∧ q ∈ D}

/-- When `p₀ ∈ D`, `DenseSubposet p₀ D` has greatest element `⟨p₀, le_rfl, hp₀⟩`. -/
@[instance_reducible]
def denseSubposetOrderTop {p₀ : P} {D : Set P} (hp₀ : p₀ ∈ D) : OrderTop (DenseSubposet p₀ D) where
  top := ⟨p₀, le_rfl, hp₀⟩
  le_top q := q.property.1

/-- Compatibility in `DenseSubposet p₀ D` coincides with compatibility in `P` when `D` is dense
below `p₀`. -/
theorem compat_denseSubposet_iff {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    {q₁ q₂ : DenseSubposet p₀ D} : Compat q₁ q₂ ↔ Compat q₁.val q₂.val := by
  refine ⟨fun ⟨r, hr₁, hr₂⟩ ↦ ⟨r.val, hr₁, hr₂⟩, fun ⟨r, hr₁, hr₂⟩ ↦ ?_⟩
  obtain ⟨s, hsr, hsD⟩ := hd r (hr₁.trans q₁.property.1)
  exact ⟨⟨s, (hsr.trans hr₁).trans q₁.property.1, hsD⟩, hsr.trans hr₁, hsr.trans hr₂⟩

/-- Restriction of `u : RegularOpenAlgebra P` to `DenseSubposet p₀ D` when `D` is dense below
`p₀`. -/
def restrictRegularOpen {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (u : RegularOpenAlgebra P) : RegularOpenAlgebra (DenseSubposet p₀ D) where
  val := ⟨{q : DenseSubposet p₀ D | q.val ∈ (u : LowerSet P)},
    fun _ _ hle hq ↦ (u : LowerSet P).lower hle hq⟩
  property := by
    rw [LowerSet.isRegular_iff_forall]; intro q hdense; change q.val ∈ (u : LowerSet P)
    refine (LowerSet.isRegular_iff_forall.mp u.property) q.val fun r hrq ↦ ?_
    obtain ⟨s, hsr, hsD⟩ := hd r (hrq.trans q.property.1)
    let s' : DenseSubposet p₀ D := ⟨s, (hsr.trans hrq).trans q.property.1, hsD⟩
    obtain ⟨w, hws, hwu⟩ := hdense s' (Subtype.coe_le_coe.mp (hsr.trans hrq))
    exact ⟨w.val, (Subtype.coe_le_coe.mpr hws).trans hsr, hwu⟩

private lemma restrictRegularOpen_bot {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D) :
    restrictRegularOpen hd ⊥ = ⊥ := Heyting.Regular.coe_injective (SetLike.ext fun _ ↦ Iff.rfl)

private lemma restrictRegularOpen_top {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D) :
    restrictRegularOpen hd ⊤ = ⊤ := Heyting.Regular.coe_injective (SetLike.ext fun _ ↦ Iff.rfl)

private lemma restrictRegularOpen_inf {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (u v : RegularOpenAlgebra P) :
    restrictRegularOpen hd (u ⊓ v) = restrictRegularOpen hd u ⊓ restrictRegularOpen hd v :=
  Heyting.Regular.coe_injective (SetLike.ext fun _ ↦ Iff.rfl)

private lemma restrictRegularOpen_compl {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (u : RegularOpenAlgebra P) : restrictRegularOpen hd uᶜ = (restrictRegularOpen hd u)ᶜ := by
  let U : LowerSet P := (u : LowerSet P)
  let U' : LowerSet (DenseSubposet p₀ D) :=
    (restrictRegularOpen hd u : LowerSet (DenseSubposet p₀ D))
  refine Heyting.Regular.coe_injective (SetLike.ext fun q ↦ ?_)
  change q.val ∈ Uᶜ ↔ q ∈ U'ᶜ
  rw [LowerSet.mem_compl_iff_forall, LowerSet.mem_compl_iff_forall]
  refine ⟨fun h r hrq hru ↦ h hrq hru, fun h r hrq hru ↦ ?_⟩
  obtain ⟨s, hsr, hsD⟩ := hd r (hrq.trans q.property.1)
  let s' : DenseSubposet p₀ D := ⟨s, (hsr.trans hrq).trans q.property.1, hsD⟩
  exact h (Subtype.coe_le_coe.mp (hsr.trans hrq) : s' ≤ q) (U.lower hsr hru : s' ∈ U')

private lemma restrictRegularOpen_sup {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (u v : RegularOpenAlgebra P) :
    restrictRegularOpen hd (u ⊔ v) = restrictRegularOpen hd u ⊔ restrictRegularOpen hd v := by
  have heq : u ⊔ v = (uᶜ ⊓ vᶜ)ᶜ := by rw [compl_inf, compl_compl, compl_compl]
  rw [heq, restrictRegularOpen_compl, restrictRegularOpen_inf, restrictRegularOpen_compl,
    restrictRegularOpen_compl, compl_inf, compl_compl, compl_compl]

private lemma restrictRegularOpen_toRegularOpen {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (q : DenseSubposet p₀ D) : restrictRegularOpen hd (toRegularOpen q.val) = toRegularOpen q := by
  refine Heyting.Regular.coe_injective (SetLike.ext fun x ↦ ?_)
  change x.val ∈ ((toRegularOpen q.val : RegularOpenAlgebra P) : LowerSet P) ↔
    x ∈ ((toRegularOpen q : RegularOpenAlgebra (DenseSubposet p₀ D)) : LowerSet _)
  rw [mem_toRegularOpen_iff, mem_toRegularOpen_iff]
  refine ⟨fun h r hr ↦ (compat_denseSubposet_iff hd).mpr (h r.val hr), fun h r hr ↦ ?_⟩
  obtain ⟨s, hsr, hsD⟩ := hd r (hr.trans x.property.1)
  exact ((compat_denseSubposet_iff hd).mp
    (h ⟨s, (hsr.trans hr).trans x.property.1, hsD⟩ (hsr.trans hr))).of_le_left hsr

private noncomputable def liftRegularOpen {p₀ : P} {D : Set P}
    (u' : RegularOpenAlgebra (DenseSubposet p₀ D)) : RegularOpenAlgebra P :=
  ⨆ q : {w : DenseSubposet p₀ D // w ∈ (u' : LowerSet
      (DenseSubposet p₀ D))}, toRegularOpen q.val.val

private lemma restrictRegularOpen_liftRegularOpen {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    (u' : RegularOpenAlgebra (DenseSubposet p₀ D)) :
    restrictRegularOpen hd (liftRegularOpen u') = u' := by
  let Q := {w : DenseSubposet p₀ D // w ∈ (u' : LowerSet (DenseSubposet p₀ D))}
  refine le_antisymm ?_ ?_
  · rw [eq_biSup_toRegularOpen (restrictRegularOpen hd (liftRegularOpen u'))]
    refine iSup₂_le fun q hq ↦ toRegularOpen_le_iff_mem.mpr <|
      (LowerSet.isRegular_iff_forall.mp u'.property) q fun r hrq ↦ ?_
    obtain ⟨w, hrw⟩ := GenericUltrafilter.exists_index_inf_ne_bot (ι := Q)
      (toRegularOpen_le_iff_mem.mpr ((liftRegularOpen u' : LowerSet P).lower hrq hq))
    obtain ⟨z, hzr, hzw⟩ := compat_iff.mp
      ((compat_denseSubposet_iff hd).mpr (toRegularOpen_inf_ne_bot_iff.mp hrw))
    exact ⟨z, hzr, (u' : LowerSet (DenseSubposet p₀ D)).lower hzw w.property⟩
  · change (u' : LowerSet (DenseSubposet p₀ D)) ≤
      (restrictRegularOpen hd (liftRegularOpen u') : LowerSet (DenseSubposet p₀ D))
    intro q hq; change q.val ∈ (liftRegularOpen u' : LowerSet P)
    exact toRegularOpen_le_iff_mem.mp (le_iSup (fun w : Q ↦ toRegularOpen w.val.val) ⟨q, hq⟩)

private lemma restrictRegularOpen_le_iff_of_le {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D)
    {u v : RegularOpenAlgebra P} (hu : u ≤ toRegularOpen p₀) :
    restrictRegularOpen hd u ≤ restrictRegularOpen hd v ↔ u ≤ v := by
  refine ⟨fun h ↦ ?_, fun h x hx ↦ h hx⟩
  rw [eq_biSup_toRegularOpen u]
  refine iSup₂_le fun r hr ↦ toRegularOpen_le_iff_mem.mpr <|
    (LowerSet.isRegular_iff_forall.mp v.property) r fun x hxr ↦ ?_
  have hxp₀ : toRegularOpen x ≤ toRegularOpen p₀ :=
    (toRegularOpen.monotone hxr).trans ((toRegularOpen_le_iff_mem.mpr hr).trans hu)
  obtain ⟨y, hyx, hyp₀⟩ := compat_iff.mp (toRegularOpen_le_iff.mp hxp₀ x le_rfl)
  obtain ⟨s, hsy, hsD⟩ := hd y hyp₀
  let s' : DenseSubposet p₀ D := ⟨s, hsy.trans hyp₀, hsD⟩
  exact ⟨s, hsy.trans hyx, h ((u : LowerSet P).lower (hsy.trans (hyx.trans hxr)) hr :
    s' ∈ (restrictRegularOpen hd u : LowerSet (DenseSubposet p₀ D)))⟩

end DenseSubposet

namespace GenericUltrafilter

section RestrictDense

variable {P : Type w} [Preorder P] {Ω : Type u}

/-- Restriction of a generic ultrafilter name `t : GenericUltrafilter P Ω` to `DenseSubposet p₀ D`
when `D : Set P` is dense below `p₀`. -/
def restrictDense (t : GenericUltrafilter P Ω) {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D) :
    GenericUltrafilter (DenseSubposet p₀ D) Ω where
  toHom :=
    { toFun := fun A ↦ restrictRegularOpen hd (t.val A)
      map_sup' := fun A B ↦ by rw [t.val_union, restrictRegularOpen_sup]
      map_inf' := fun A B ↦ by rw [t.val_inter, restrictRegularOpen_inf]
      map_top' := by
        change restrictRegularOpen hd (t.val Set.univ) = ⊤; rw [t.val_univ, restrictRegularOpen_top]
      map_bot' := by
        change restrictRegularOpen hd (t.val ∅) = ⊥; rw [t.val_empty, restrictRegularOpen_bot] }

@[simp, grind =] theorem val_restrictDense (t : GenericUltrafilter P Ω) {p₀ : P} {D : Set P}
    (hd : IsDenseBelow p₀ D) (A : Set Ω) :
    (t.restrictDense hd).val A = restrictRegularOpen hd (t.val A) := rfl

@[simp, grind =] theorem forcesMem_restrictDense_iff (t : GenericUltrafilter P Ω) {p₀ : P}
    {D : Set P} (hd : IsDenseBelow p₀ D) (q : DenseSubposet p₀ D) (A : Set Ω) :
    (t.restrictDense hd).ForcesMem q A ↔ t.ForcesMem q.val A := by
  rw [forcesMem_iff, val_restrictDense, forcesMem_iff, ← restrictRegularOpen_toRegularOpen hd q]
  exact restrictRegularOpen_le_iff_of_le hd (toRegularOpen.monotone q.property.1)

@[simp, grind =] theorem forcesNotMem_restrictDense_iff (t : GenericUltrafilter P Ω) {p₀ : P}
    {D : Set P} (hd : IsDenseBelow p₀ D) (q : DenseSubposet p₀ D) (A : Set Ω) :
    (t.restrictDense hd).ForcesNotMem q A ↔ t.ForcesNotMem q.val A := by
  rw [forcesNotMem_iff_forcesMem_compl, forcesNotMem_iff_forcesMem_compl,
    forcesMem_restrictDense_iff]

/-- Hopeless ideals are invariant under passing to a dense subposet below `p₀`. -/
@[simp, grind =] theorem hopelessIdeal_restrictDense (t : GenericUltrafilter P Ω) {p₀ : P}
    {D : Set P} (hd : IsDenseBelow p₀ D) (q : DenseSubposet p₀ D) :
    (t.restrictDense hd).hopelessIdeal q = t.hopelessIdeal q.val := by
  ext A; simp only [SetLike.mem_coe, mem_hopelessIdeal_iff, forcesNotMem_restrictDense_iff]

/-- Pre-niceness is preserved under restriction to any dense subposet below `p₀`. -/
theorem IsPreNice.restrictDense [Preorder Ω] {t : GenericUltrafilter P Ω} (ht : t.IsPreNice)
    {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D) : (t.restrictDense hd).IsPreNice :=
  fun q ↦ (hopelessIdeal_restrictDense t hd q).symm ▸ ht q.val

/-- `κ`-niceness is preserved under restriction to any dense subposet below `p₀`. -/
theorem IsNiceTo.restrictDense [Preorder Ω] {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}}
    (ht : t.IsNiceTo κ) {p₀ : P} {D : Set P} (hd : IsDenseBelow p₀ D) :
    (t.restrictDense hd).IsNiceTo κ := by
  refine ⟨ht.1.restrictDense hd, fun S' q hqS' ↦ ?_⟩
  let S : {f : Ω → Ordinal.{u} // ∀ x, f x < κ.ord} → RegularOpenAlgebra P :=
    fun f ↦ liftRegularOpen (S' f)
  have hqS : toRegularOpen q.val ≤ ⨆ f, S f := by
    rw [← restrictRegularOpen_le_iff_of_le hd (toRegularOpen.monotone q.property.1),
      restrictRegularOpen_toRegularOpen hd q]
    refine hqS'.trans (iSup_le fun f ↦ ?_)
    have hres : restrictRegularOpen hd (S f) ≤ restrictRegularOpen hd (⨆ g, S g) :=
      fun _ hx ↦ le_iSup S f hx
    rwa [restrictRegularOpen_liftRegularOpen hd (S' f)] at hres
  obtain ⟨r, hrq, f₀, hrf₀, hrmin⟩ := ht.2 S q.val hqS
  obtain ⟨s, hsr, hsD⟩ := hd r (hrq.trans q.property.1)
  let s' : DenseSubposet p₀ D := ⟨s, (hsr.trans hrq).trans q.property.1, hsD⟩
  refine ⟨s', hsr.trans hrq, f₀, ?_, fun g ↦ ?_⟩
  · rw [← restrictRegularOpen_liftRegularOpen hd (S' f₀), ← restrictRegularOpen_toRegularOpen hd s']
    exact (restrictRegularOpen_le_iff_of_le hd (toRegularOpen.monotone s'.property.1)).mpr
      ((toRegularOpen.monotone hsr).trans hrf₀)
  · have hres : restrictRegularOpen hd (toRegularOpen s'.val ⊓ liftRegularOpen (S' g)) ≤
        restrictRegularOpen hd (t.ultLeVal f₀.val g.val) :=
      fun _ hx ↦ ((inf_le_inf_right _ (toRegularOpen.monotone hsr)).trans (hrmin g)) hx
    rwa [restrictRegularOpen_inf, restrictRegularOpen_toRegularOpen hd s',
      restrictRegularOpen_liftRegularOpen hd (S' g)] at hres

/-- Dense extraction corollary for properties of hopeless ideals. -/
theorem IsNiceTo.exists_denseSubposet_forall_hopelessIdeal [Preorder Ω]
    {t : GenericUltrafilter P Ω} {κ : Cardinal.{u}} (ht : t.IsNiceTo κ) {p : P}
    {Φ : Order.Ideal (Set Ω) → Prop} (hd : IsDenseBelow p {q : P | Φ (t.hopelessIdeal q)}) :
    ∃ (p₀ : P) (hp₀p : p₀ ≤ p), Φ (t.hopelessIdeal p₀) ∧
      let D := {q : P | Φ (t.hopelessIdeal q)}
      (t.restrictDense (hd.mono_cond hp₀p)).IsNiceTo κ ∧
      ∀ q : DenseSubposet p₀ D,
        Φ ((t.restrictDense (hd.mono_cond hp₀p)).hopelessIdeal q) := by
  obtain ⟨p₀, hp₀p, hp₀⟩ := hd p le_rfl
  exact ⟨p₀, hp₀p, hp₀, ht.restrictDense (hd.mono_cond hp₀p),
    fun q ↦ (hopelessIdeal_restrictDense t (hd.mono_cond hp₀p) q).symm ▸ q.property.2⟩

end RestrictDense

/-! ### Eisworth's game theorem (`gamethm`) -/

section GameTheorem

private structure GameTreeNode {Ω : Type u} (𝕁 : Set (Order.Ideal (Set Ω)))
    (J_start : Order.Ideal (Set Ω)) (σ : Order.Ideal.WeaklyPrecipitousStrategy Ω) (α : Ω) :
    Type u where
  len : ℕ
  hist : Fin len → Order.Ideal (Set Ω)
  legal_and_mem : Order.Ideal.IsLegalPartialPlay 𝕁 J_start σ hist ∧
    ∀ (m : ℕ) (hm : m ≤ len), α ∈ σ.move m (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le hm⟩)

private instance instPartialOrderGameTreeNode {Ω : Type u} (𝕁 : Set (Order.Ideal (Set Ω)))
    (J_start : Order.Ideal (Set Ω)) (σ : Order.Ideal.WeaklyPrecipitousStrategy Ω) (α : Ω) :
    PartialOrder (GameTreeNode 𝕁 J_start σ α) where
  le s₂ s₁ := ∃ h : s₁.len ≤ s₂.len, ∀ j : Fin s₁.len, s₂.hist ⟨j.val, j.isLt.trans_le h⟩ =
      s₁.hist j
  lt s₂ s₁ := ∃ h : s₁.len < s₂.len, ∀ j : Fin s₁.len, s₂.hist ⟨j.val, j.isLt.trans h⟩ = s₁.hist j
  le_refl _ := ⟨le_rfl, fun _ ↦ rfl⟩
  le_trans _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨h₁₂, hp₁₂⟩; rcases h₂ with ⟨h₂₃, hp₂₃⟩
    exact ⟨h₂₃.trans h₁₂, fun j ↦ (hp₁₂ ⟨j.val, j.isLt.trans_le h₂₃⟩).trans (hp₂₃ j)⟩
  lt_iff_le_not_ge s₂ s₁ := by
    refine ⟨fun ⟨hlt, hp⟩ ↦ ⟨⟨hlt.le, hp⟩, fun ⟨hge, _⟩ ↦ hlt.not_ge hge⟩,
      fun ⟨⟨hle, hp⟩, hnge⟩ ↦ ?_⟩
    rcases eq_or_lt_of_le hle with heq | hlt
    · exact False.elim (hnge ⟨heq.ge, fun j ↦ (hp ⟨j.val, j.isLt.trans_eq heq.symm⟩).symm⟩)
    · exact ⟨hlt, hp⟩
  le_antisymm s₂ s₁ h₁ h₂ := by
    rcases h₁ with ⟨hle₁, hp₁⟩; rcases h₂ with ⟨hle₂, _⟩
    cases s₁ with | mk n₁ hist₁ _ =>
    cases s₂ with | mk n₂ hist₂ _ =>
    have hn : n₁ = n₂ := le_antisymm hle₁ hle₂; subst hn
    have hhist : hist₂ = hist₁ := funext hp₁; subst hhist; rfl

private lemma wellFoundedLT_gameTreeNode {Ω : Type u} {𝕁 : Set (Order.Ideal (Set Ω))}
    {J_start : Order.Ideal (Set Ω)} {σ : Order.Ideal.WeaklyPrecipitousStrategy Ω}
    (hwin : σ.IsWinningFrom 𝕁 J_start) (α : Ω) :
    WellFoundedLT (GameTreeNode 𝕁 J_start σ α) := by
  change WellFounded (· < · : GameTreeNode 𝕁 J_start σ α → _ → Prop)
  refine wellFounded_iff_isEmpty_descending_chain.mpr ⟨fun ⟨c, hstep⟩ ↦ ?_⟩
  have hlen_gt : ∀ k : ℕ, k < (c (k + 1)).len := fun k ↦ by
    induction k with
    | zero => obtain ⟨hlt, _⟩ := hstep 0; exact (Nat.zero_le (c 0).len).trans_lt hlt
    | succ m ih => obtain ⟨hlt, _⟩ := hstep (m + 1); exact (Nat.succ_lt_succ ih).trans_le hlt
  have hcohere_le : ∀ {k₁ k₂ : ℕ}, k₁ ≤ k₂ → c k₂ ≤ c k₁ := fun hk ↦ by
    induction hk with
    | refl => exact le_rfl
    | @step m _ ihm => exact (hstep m).le.trans ihm
  let Jseq : ℕ → Order.Ideal (Set Ω) := fun m ↦ (c (m + 1)).hist ⟨m, hlen_gt m⟩
  have hJseq_agree : ∀ (k m : ℕ) (hm : m < (c k).len), (c k).hist ⟨m, hm⟩ = Jseq m := by
    intro k m hm
    rcases le_total k (m + 1) with hk | hk
    · obtain ⟨_, hp⟩ := hcohere_le hk; exact (hp ⟨m, hm⟩).symm
    · obtain ⟨_, hp⟩ := hcohere_le hk; exact hp ⟨m, hlen_gt m⟩
  have hresp : σ.IsLegalResponse 𝕁 J_start Jseq := fun n ↦ by
    have hn : n < (c (n + 1)).len := hlen_gt n
    have hleg := (c (n + 1)).legal_and_mem.1 ⟨n, hn⟩
    have hJseq_n : Jseq n = (c (n + 1)).hist ⟨n, hn⟩ := rfl
    have hpref : (fun j : Fin n ↦ Jseq j.val) =
        (fun j : Fin n ↦ (c (n + 1)).hist ⟨j.val, j.isLt.trans hn⟩) :=
      funext fun j ↦ (hJseq_agree (n + 1) j.val (j.isLt.trans hn)).symm
    rw [hJseq_n, hpref]; refine ⟨hleg.1, ?_⟩
    cases n with
    | zero => exact hleg.2
    | succ m =>
      change (Jseq m).restrict (σ.move (m + 1) fun j ↦ (c (m + 1 +
          1)).hist ⟨j.val, j.isLt.trans hn⟩) ≤
        (c (m + 1 + 1)).hist ⟨m + 1, hn⟩
      rw [(hJseq_agree (m + 1 + 1) m (Nat.lt_of_succ_lt hn)).symm]; exact hleg.2
  have hα_in : α ∈ ⋂ m : ℕ, σ.move m (fun j : Fin m ↦ Jseq j.val) := Set.mem_iInter.mpr fun m ↦ by
    have hm_le : m ≤ (c (m + 1)).len := (hlen_gt m).le
    have hpref : (fun j : Fin m ↦ Jseq j.val) =
        (fun j : Fin m ↦ (c (m + 1)).hist ⟨j.val, j.isLt.trans_le hm_le⟩) :=
      funext fun j ↦ (hJseq_agree (m + 1) j.val (j.isLt.trans_le hm_le)).symm
    rw [hpref]; exact (c (m + 1)).legal_and_mem.2 m hm_le
  rw [hwin.2 Jseq hresp] at hα_in; exact hα_in

private lemma card_gameTreeNode_le {Ω : Type u} [Infinite Ω]
    (𝕁 : Set (Order.Ideal (Set Ω))) (J_start : Order.Ideal (Set Ω))
    (σ : Order.Ideal.WeaklyPrecipitousStrategy Ω) (α : Ω) :
    #(GameTreeNode 𝕁 J_start σ α) ≤ (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Ω) := by
  let μ : Cardinal.{u} := (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Ω)
  have hμ_inf : ℵ₀ ≤ μ := ((Cardinal.aleph0_le_mk Ω).trans (Cardinal.cantor #Ω).le).trans
    (Cardinal.cantor ((2 : Cardinal.{u}) ^ #Ω)).le
  let toRaw : GameTreeNode 𝕁 J_start σ α → Σ n : ULift.{u, 0} ℕ, Fin n.down → Set (Set Ω) :=
    fun s ↦ ⟨ULift.up s.len, fun j ↦ (s.hist j : Set (Set Ω))⟩
  have hinj : Function.Injective toRaw := fun s₁ s₂ h ↦ by
    cases s₁; cases s₂
    have hn : _ = _ := congrArg (ULift.down ∘ Sigma.fst) h; subst hn
    have hhist : _ = _ :=
      funext fun j ↦ SetLike.coe_injective (congrFun (eq_of_heq (Sigma.mk.inj h).2) j)
    subst hhist; rfl
  refine (Cardinal.mk_le_of_injective hinj).trans ?_; rw [Cardinal.mk_sigma]
  have hterm : ∀ n : ULift.{u, 0} ℕ, #(Fin n.down → Set (Set Ω)) ≤ μ := fun n ↦ by
    rw [← Cardinal.mk_congr (Equiv.arrowCongr Equiv.ulift (Equiv.refl (Set (Set Ω)))),
      Cardinal.mk_arrow, Cardinal.mk_set, Cardinal.mk_set, Cardinal.mk_uLift, Cardinal.mk_fin,
      Cardinal.lift_natCast]
    simpa only [Cardinal.lift_id, Cardinal.power_natCast, μ] using
      Cardinal.power_nat_le (n := n.down) hμ_inf
  calc
    (Cardinal.sum fun n : ULift.{u, 0} ℕ ↦ #(Fin n.down → Set (Set Ω)))
      ≤ Cardinal.sum fun _ : ULift.{u, 0} ℕ ↦ μ := Cardinal.sum_le_sum _ _ hterm
    _ = #(ULift.{u, 0} ℕ) * μ := Cardinal.sum_const' _ _
    _ = (ℵ₀ : Cardinal.{u}) * μ := by rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
    _ = μ := Cardinal.mul_eq_right hμ_inf hμ_inf aleph0_ne_zero

private lemma posetRank_lt_succ_ord {A : Type u} [Preorder A] [WellFoundedLT A]
    {μ : Cardinal.{u}} (hcard : #A ≤ μ) : Order.posetRank A < (Order.succ μ).ord := by
  have hsurj : Function.Surjective (fun a : ULift.{u + 1, u} A ↦ Order.rankIio a.down) :=
    Order.surjective_rankIio.comp ULift.down_surjective
  have hle_lift : #(Set.Iio (Order.posetRank A)) ≤ Cardinal.lift.{u + 1, u} #A := by
    simpa only [Cardinal.mk_uLift] using Cardinal.mk_le_of_surjective hsurj
  rw [Ordinal.cardinalMk_Iio, Cardinal.lift_le] at hle_lift
  exact Cardinal.lt_ord.mpr ((hle_lift.trans hcard).trans_lt (Order.lt_succ μ))

private structure EisworthPlayState {P : Type w} [Preorder P] {Ω : Type u}
    (t : GenericUltrafilter P Ω) (J_start : Order.Ideal (Set Ω))
    (σ : Order.Ideal.WeaklyPrecipitousStrategy Ω)
    (ρ : ∀ (k : ℕ) (hist : Fin k → Order.Ideal (Set Ω)),
      Order.Ideal.IsLegalPartialPlay t.idealFamily J_start σ hist → Ω → Ordinal.{u})
    (n : ℕ) where
  hist : Fin n → Order.Ideal (Set Ω)
  cond : P
  ordVal : Ordinal.{max u w}
  state_spec :
    ∃ hleg : Order.Ideal.IsLegalPartialPlay t.idealFamily J_start σ hist,
      (Order.Ideal.prevIdeal J_start hist n le_rfl).restrict (σ.move n hist) ≤
        t.hopelessIdeal cond ∧
      (∀ (m : ℕ) (hm : m ≤ n),
        t.ForcesMem cond (σ.move m (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le hm⟩))) ∧
      t.ForcesExtOrderType cond (ρ n hist hleg) ordVal

/-- **Eisworth's Game Theorem**: if `Ω : Type u` is an infinite preorder, `P : Type w` is a forcing
preorder with greatest element `⊤`, and `t : GenericUltrafilter P Ω` is nice to
`κ = (2 ^ (2 ^ #Ω))⁺`, then `t.idealFamily` is everywhere weakly precipitous. -/
theorem IsNiceTo.isEverywhereWeaklyPrecipitous_idealFamily {Ω : Type u} [Preorder Ω] [Infinite Ω]
    {P : Type w} [Preorder P] [OrderTop P] {t : GenericUltrafilter P Ω}
    (ht : t.IsNiceTo (Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Ω)))) :
    Order.Ideal.IsEverywhereWeaklyPrecipitous t.idealFamily := by
  classical
  let μ : Cardinal.{u} := (2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Ω)
  let κ : Cardinal.{u} := Order.succ μ
  have hκ_pos : (0 : Ordinal.{u}) < κ.ord := Cardinal.lt_ord.mpr
    (by simpa only [Ordinal.card_zero] using (zero_le (a := μ)).trans_lt (Order.lt_succ μ))
  refine ⟨ht.isPreNice.isSuitableParam_idealFamily, ?_⟩
  rintro J ⟨p_start, rfl⟩ ⟨σ, hwin⟩
  let J_start := t.hopelessIdeal p_start
  have hwf : ∀ α : Ω, WellFoundedLT (GameTreeNode t.idealFamily J_start σ α) :=
    fun α ↦ wellFoundedLT_gameTreeNode hwin α
  let alivePred (n : ℕ) (hist : Fin n → Order.Ideal (Set Ω)) (α : Ω) : Prop :=
    ∀ (m : ℕ) (hm : m ≤ n), α ∈ σ.move m (fun j : Fin m ↦ hist ⟨j.val, j.isLt.trans_le hm⟩)
  let ρ (n : ℕ) (hist : Fin n → Order.Ideal (Set Ω))
      (hleg : Order.Ideal.IsLegalPartialPlay t.idealFamily J_start σ hist) (α : Ω) :
      Ordinal.{u} :=
    if halive : alivePred n hist α then
      have : WellFoundedLT (GameTreeNode t.idealFamily J_start σ α) := hwf α
      WellFounded.rank (α := GameTreeNode t.idealFamily J_start σ α) (· < ·) ⟨n, hist, hleg, halive⟩
    else 0
  have hρ_lt_κ : ∀ (n : ℕ) (hist : Fin n → Order.Ideal (Set Ω))
      (hleg : Order.Ideal.IsLegalPartialPlay t.idealFamily J_start σ hist) (α : Ω),
      ρ n hist hleg α < κ.ord := by
    intro n hist hleg α; dsimp only [ρ]; split_ifs with halive
    · have : WellFoundedLT (GameTreeNode t.idealFamily J_start σ α) := hwf α
      exact (Order.rank_lt_posetRank ⟨n, hist, hleg, halive⟩).trans
        (posetRank_lt_succ_ord (card_gameTreeNode_le t.idealFamily J_start σ α))
    · exact hκ_pos
  have hstate0 : Nonempty (EisworthPlayState t J_start σ ρ 0) := by
    let hist₀ : Fin 0 → Order.Ideal (Set Ω) := Fin.elim0
    have hleg₀ := Order.Ideal.isLegalPartialPlay_zero t.idealFamily J_start σ hist₀
    obtain ⟨q₀, hq₀p, hq₀A₀⟩ :=
      notMem_hopelessIdeal_iff_exists_le_forcesMem.mp (hwin.1 0 hist₀ hleg₀)
    obtain ⟨p₀, hp₀q₀, δ₀, hp₀δ₀⟩ := (ht.isDense_forcesExtOrderType (hρ_lt_κ 0 hist₀ hleg₀)) q₀
    have hp₀A₀ : t.ForcesMem p₀ (σ.move 0 hist₀) := hq₀A₀.mono_cond hp₀q₀
    refine ⟨⟨hist₀, p₀, δ₀, ⟨hleg₀,
      restrict_hopelessIdeal_le_of_le_of_forcesMem (hp₀q₀.trans hq₀p) hp₀A₀, ?_, hp₀δ₀⟩⟩⟩
    intro m hm; obtain rfl : m = 0 := Nat.eq_zero_of_le_zero hm
    have heq_h : (fun j : Fin 0 ↦ hist₀ ⟨j.val, j.isLt.trans_le hm⟩) = hist₀ :=
      funext fun j ↦ Fin.elim0 j
    rwa [heq_h]
  have hstep : ∀ (n : ℕ) (st : EisworthPlayState t J_start σ ρ n),
      ∃ st' : EisworthPlayState t J_start σ ρ (n + 1), st'.ordVal < st.ordVal := by
    intro n st
    obtain ⟨hleg, hrest_n, hmem_n, hδ_n⟩ := st.state_spec
    let J_n := t.hopelessIdeal st.cond
    let hist' : Fin (n + 1) → Order.Ideal (Set Ω) := Fin.snoc st.hist J_n
    have hleg' : Order.Ideal.IsLegalPartialPlay t.idealFamily J_start σ hist' :=
      hleg.snoc ⟨st.cond, rfl⟩ hrest_n
    have hprev_eq : Order.Ideal.prevIdeal J_start hist' (n + 1) le_rfl = J_n :=
      Fin.snoc_last (α := fun _ ↦ Order.Ideal (Set Ω)) J_n st.hist
    obtain ⟨q, hq_cond, hqA⟩ :=
      notMem_hopelessIdeal_iff_exists_le_forcesMem.mp (hprev_eq ▸ hwin.1 (n + 1) hist' hleg')
    obtain ⟨p', hp'q, δ', hp'δ'⟩ :=
      (ht.isDense_forcesExtOrderType (hρ_lt_κ (n + 1) hist' hleg')) q
    have hp'_cond : p' ≤ st.cond := hp'q.trans hq_cond
    have hp'A : t.ForcesMem p' (σ.move (n + 1) hist') := hqA.mono_cond hp'q
    have hall_mem : ∀ (m : ℕ) (hm : m ≤ n + 1),
        t.ForcesMem p' (σ.move m (fun j : Fin m ↦ hist' ⟨j.val, j.isLt.trans_le hm⟩)) := by
      intro m hm
      rcases eq_or_lt_of_le hm with rfl | hlt
      · exact hp'A
      · have hm_le : m ≤ n := Nat.lt_succ_iff.mp hlt
        have hpref : (fun j : Fin m ↦ hist' ⟨j.val, j.isLt.trans_le hm⟩) =
            (fun j : Fin m ↦ st.hist ⟨j.val, j.isLt.trans_le hm_le⟩) :=
          funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Order.Ideal (Set Ω)) J_n st.hist
            ⟨j.val, j.isLt.trans_le hm_le⟩
        rw [hpref]; exact (hmem_n m hm_le).mono_cond hp'_cond
    have hp'_alive : t.ForcesMem p' {α : Ω | alivePred (n + 1) hist' α} :=
      (ForcesMem.iInter_of_finite fun m : Fin (n + 2) ↦
        hall_mem m.val (Nat.lt_succ_iff.mp m.isLt)).mono
        fun α hα m hm ↦ Set.mem_iInter.mp hα ⟨m, Nat.lt_succ_of_le hm⟩
    have hp'_lt : toRegularOpen p' ≤ t.ultLtVal (ρ (n + 1) hist' hleg') (ρ n st.hist hleg) := by
      refine hp'_alive.mono fun α hα ↦ ?_
      have halive' : alivePred (n + 1) hist' α := hα
      have halive_n : alivePred n st.hist α := fun m hm ↦ by
        have hm' := halive' m (hm.trans (Nat.le_succ n))
        have hpref : (fun j : Fin m ↦ hist' ⟨j.val, j.isLt.trans_le (hm.trans (Nat.le_succ n))⟩) =
            (fun j : Fin m ↦ st.hist ⟨j.val, j.isLt.trans_le hm⟩) :=
          funext fun j ↦ Fin.snoc_castSucc (α := fun _ ↦ Order.Ideal (Set Ω)) J_n st.hist
            ⟨j.val, j.isLt.trans_le hm⟩
        rwa [hpref] at hm'
      change ρ (n + 1) hist' hleg' α < ρ n st.hist hleg α
      dsimp only [ρ]; split_ifs
      have : WellFoundedLT (GameTreeNode t.idealFamily J_start σ α) := hwf α
      exact WellFounded.rank_lt_of_rel
        (⟨Nat.lt_succ_self n, fun j ↦
          Fin.snoc_castSucc (α := fun _ ↦ Order.Ideal (Set Ω)) J_n st.hist j⟩ :
          (⟨n + 1, hist', hleg', halive'⟩ : GameTreeNode t.idealFamily J_start σ α) <
            ⟨n, st.hist, hleg, halive_n⟩)
    exact ⟨⟨hist', p', δ', ⟨hleg',
      hprev_eq.symm ▸ restrict_hopelessIdeal_le_of_le_of_forcesMem hp'_cond hp'A,
      hall_mem, hp'δ'⟩⟩,
      t.lt_of_forcesExtOrderType_of_forcesLt hδ_n hp'δ' hp'_cond hp'_lt⟩
  choose nextState hnext_lt using hstep
  let seq : ∀ n : ℕ, EisworthPlayState t J_start σ ρ n :=
    Nat.rec hstate0.some fun n st ↦ nextState n st
  exact (wellFounded_iff_isEmpty_descending_chain.mp
    (wellFounded_lt (α := Ordinal.{max u w}))).false
    ⟨fun n ↦ (seq n).ordVal, fun n ↦ hnext_lt n (seq n)⟩

/-- Specialization of Eisworth's Game Theorem to `(ℵ₁ : Cardinal.{u}).ord.ToType` at
`κ = (2 ^ (2 ^ ℵ₁))⁺`. -/
theorem IsNiceTo.isEverywhereWeaklyPrecipitous_idealFamily_aleph_one {P : Type w} [Preorder P]
    [OrderTop P] {t : GenericUltrafilter P (ℵ₁ : Cardinal.{u}).ord.ToType}
    (ht :
      t.IsNiceTo (Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ (ℵ₁ : Cardinal.{u}))))) :
    Order.Ideal.IsEverywhereWeaklyPrecipitous t.idealFamily := by
  let Ω₁ := (ℵ₁ : Cardinal.{u}).ord.ToType
  have hmk : #Ω₁ = (ℵ₁ : Cardinal.{u}) := Cardinal.mk_ord_toType ℵ₁
  have : Infinite Ω₁ := by rw [← Cardinal.aleph0_le_mk_iff, hmk]; exact aleph0_lt_aleph_one.le
  have ht' : t.IsNiceTo (Order.succ ((2 : Cardinal.{u}) ^ ((2 : Cardinal.{u}) ^ #Ω₁))) := by
    rwa [hmk]
  exact ht'.isEverywhereWeaklyPrecipitous_idealFamily

end GameTheorem

/-! ### witnesses under standard Lean axioms and Ulam sharpness on $\omega_1$ -/

section Witnesses

/-- Principal generic ultrafilter name concentrated at `x₀ : Ω`. -/
noncomputable def principal (P : Type w) [Preorder P] {Ω : Type u} (x₀ : Ω) :
    GenericUltrafilter P Ω := by
  classical
  exact ofVal (fun A ↦ if x₀ ∈ A then ⊤ else ⊥) (by simp) (by simp)
    (fun A B ↦ by by_cases hxA : x₀ ∈ A <;> by_cases hxB : x₀ ∈ B <;> simp [hxA, hxB])
    (fun A ↦ by by_cases hxA : x₀ ∈ A <;> simp [hxA])

@[simp]
theorem hopelessIdeal_principal {P : Type w} [Preorder P] {Ω : Type u} (x₀ : Ω) (p : P) :
    (principal P x₀).hopelessIdeal p = Order.Ideal.principal ({x₀}ᶜ : Set Ω) := by
  classical
  ext A
  simp only [SetLike.mem_coe, mem_hopelessIdeal_iff, forcesNotMem_iff, principal, val_ofVal,
    Order.Ideal.mem_principal, subset_compl_singleton_iff]
  by_cases hx : x₀ ∈ A <;> simp [hx, toRegularOpen_ne_bot p]

/-- On any preorder `Ω` with `⊤`, `GenericUltrafilter.principal P (⊤ : Ω)` is nice to every `κ`. -/
theorem isNiceTo_principal_top {P : Type w} [Preorder P] {Ω : Type u} [Preorder Ω]
    [OrderTop Ω] (κ : Cardinal.{u}) : (principal P (⊤ : Ω)).IsNiceTo κ := by
  have hpre : (principal P (⊤ : Ω)).IsPreNice := fun p ↦ by
    rw [hopelessIdeal_principal]; exact Order.Ideal.isFineNormal_principal_compl_singleton_top
  refine hpre.isNiceTo_of_dense_ordinal_assignment (fun _ f δ ↦ δ = f.val ⊤)
    (fun f p ↦ ⟨p, le_rfl, f.val ⊤, rfl⟩) ?_
  classical
  rintro p q f g _ _ rfl rfl _ hlt; by_contra! hle
  have hbot : (principal P (⊤ : Ω)).ultLtVal g.val f.val = ⊥ := by
    rw [ultLtVal_def, principal, val_ofVal]
    have hnot : (⊤ : Ω) ∉ {x : Ω | g.val x < f.val x} := hle.not_gt; simp [hnot]
  exact toRegularOpen_ne_bot q (le_bot_iff.mp (hlt.trans_eq hbot))

/-- Non-principal Boolean-split generic ultrafilter witness on `BinaryTreeCond` and `Bool`. -/
noncomputable def binarySplit : GenericUltrafilter BinaryTreeCond Bool := by
  classical
  let u₀ : RegularOpenAlgebra BinaryTreeCond := toRegularOpen ⟨[false]⟩
  let u₁ : RegularOpenAlgebra BinaryTreeCond := toRegularOpen ⟨[true]⟩
  have hdisj : Disjoint u₀ u₁ := by rw [disjoint_toRegularOpen_iff, compat_binaryTreeCond_iff]; simp
  have hsup : u₀ ⊔ u₁ = ⊤ := sup_toRegularOpen_false_true_binaryTreeCond
  have hc₁ : u₁ᶜ = u₀ := (eq_compl_iff_isCompl.mpr ⟨hdisj, codisjoint_iff.mpr hsup⟩).symm
  have hc₀ : u₀ᶜ = u₁ := by rw [← hc₁, compl_compl]
  exact ofVal (fun A ↦ (if false ∈ A then u₀ else ⊥) ⊔ (if true ∈ A then u₁ else ⊥))
    (by simp) (by simp [hsup])
    (fun A B ↦ by
      by_cases hfA : false ∈ A <;> by_cases htA : true ∈ A <;>
        by_cases hfB : false ∈ B <;> by_cases htB : true ∈ B <;>
        simp [hfA, htA, hfB, htB, hdisj.eq_bot, hdisj.symm.eq_bot])
    (fun A ↦ by
      by_cases hfA : false ∈ A <;> by_cases htA : true ∈ A
      · simp [hfA, htA, hsup]
      · simp [hfA, htA, hc₀]
      · simp [hfA, htA, hc₁]
      · have hemp : A = ∅ := Set.eq_empty_of_forall_notMem fun b hb ↦ by
          cases b <;> [exact hfA hb; exact htA hb]
        subst hemp; simp [hsup])

/-- In `binarySplit`, the hopeless ideals at `⊤ = ⟨[]⟩` and at `⟨[false]⟩` are distinct. -/
theorem hopelessIdeal_binarySplit_ne :
    binarySplit.hopelessIdeal (⊤ : BinaryTreeCond) ≠ binarySplit.hopelessIdeal ⟨[false]⟩ := by
  intro heq
  have hmem : ({true} : Set Bool) ∈ binarySplit.hopelessIdeal ⟨[false]⟩ := by
    rw [mem_hopelessIdeal_iff, forcesNotMem_iff, binarySplit, val_ofVal]
    simp only [mem_singleton_iff, Bool.false_eq_true, ↓reduceIte, bot_sup_eq]
    rw [disjoint_toRegularOpen_iff, compat_binaryTreeCond_iff]; simp
  have hnot : ({true} : Set Bool) ∉ binarySplit.hopelessIdeal (⊤ : BinaryTreeCond) := by
    rw [notMem_hopelessIdeal_iff_exists_le_forcesMem]
    refine ⟨⟨[true]⟩, le_top, ?_⟩; rw [forcesMem_iff, binarySplit, val_ofVal]; simp
  exact hnot (heq ▸ hmem)

/-- Sharpness obstruction on `[Subsingleton P]`: on `(ℵ₁ : Cardinal.{u}).ord.ToType`, no
subsingleton forcing preorder admits a pre-nice `GenericUltrafilter`, by Ulam's matrix theorem. -/
theorem not_exists_isPreNice_aleph_one_of_subsingleton {P : Type w} [Preorder P] [Nonempty P]
    [Subsingleton P] :
    ¬ ∃ t : GenericUltrafilter P (ℵ₁ : Cardinal.{u}).ord.ToType, t.IsPreNice := by
  classical
  rintro ⟨t, ht⟩; obtain ⟨p⟩ := ‹Nonempty P›
  let Ω₁ := (ℵ₁ : Cardinal.{u}).ord.ToType
  let J := t.hopelessIdeal p
  have hJfine : J.IsFineNormal := ht p
  have hJcc := Order.Ideal.isCountablyComplete_of_isFineNormal_aleph_one hJfine
  have hmax : ∀ A : Set Ω₁, A ∈ J ∨ Aᶜ ∈ J := fun A ↦ by
    by_cases hA : A ∈ J
    · exact Or.inl hA
    · obtain ⟨q, _, hqA⟩ := notMem_hopelessIdeal_iff_exists_le_forcesMem.mp hA
      have hqp : q = p := Subsingleton.elim q p; subst hqp
      exact Or.inr (forcesMem_iff_forcesNotMem_compl.mp hqA)
  have hcnt_Iio : ∀ β : Ω₁, Countable (Set.Iio β) := fun β ↦ by
    have h := Cardinal.mk_Iio_lt β (by rw [Cardinal.mk_ord_toType, Ordinal.type_toType])
    rw [Cardinal.mk_ord_toType] at h
    exact (le_aleph0_iff_set_countable.mp (lt_aleph_one_iff.mp h)).to_subtype
  let injPred : ∀ β : Ω₁, Set.Iio β → ℕ := fun β ↦
    @Classical.choose _ _ (exists_injective_nat (Set.Iio β))
  have hinjPred : ∀ β : Ω₁, Function.Injective (injPred β) := fun β ↦
    @Classical.choose_spec _ _ (exists_injective_nat (Set.Iio β))
  have : NoMaxOrder Ω₁ := ⟨fun α ↦ by
    let r : (ℵ₁ : Cardinal.{u}).ord.ToType → _ → Prop := (· < ·)
    have hlim : Order.IsSuccLimit (ℵ₁ : Cardinal.{u}).ord :=
      Cardinal.isSuccLimit_ord aleph0_lt_aleph_one.le
    have htype : Ordinal.type r = (ℵ₁ : Cardinal.{u}).ord := Ordinal.type_toType _
    have hlt_ord : Ordinal.typein r α < (ℵ₁ : Cardinal.{u}).ord :=
      (Ordinal.typein_lt_type r α).trans_eq htype
    have hsucc_lt : Order.succ (Ordinal.typein r α) < Ordinal.type r :=
      (hlim.succ_lt hlt_ord).trans_eq htype.symm
    obtain ⟨β, hβ⟩ := Ordinal.typein_surj r hsucc_lt
    exact ⟨β, (Ordinal.typein_lt_typein r).mp (hβ.symm ▸ Order.lt_succ (Ordinal.typein r α))⟩⟩
  let M : ℕ → Ω₁ → Set Ω₁ := fun n α ↦ {β : Ω₁ | ∃ h : α < β, injPred β ⟨α, h⟩ = n}
  choose f hf using fun α : Ω₁ ↦
    hJcc.exists_notMem_of_iUnion_notMem (f := fun n ↦ M n α) fun hunion ↦
      hJfine.univ_notMem (union_compl_self (⋃ n : ℕ, M n α) ▸ J.sup_mem hunion
        (J.lower (fun β hβ ↦ le_of_not_gt fun hlt ↦
          hβ (Set.mem_iUnion.mpr ⟨injPred β ⟨α, hlt⟩, hlt, rfl⟩)) (hJfine.Iic_mem α)))
  have : Uncountable Ω₁ := by
    rw [← Cardinal.aleph0_lt_mk_iff, Cardinal.mk_ord_toType]; exact aleph0_lt_aleph_one
  have hnot_inj : ¬ Function.Injective f := not_injective_uncountable_countable f
  rw [Function.Injective] at hnot_inj; push Not at hnot_inj
  obtain ⟨α₁, α₂, hf12, hne⟩ := hnot_inj
  have hdisj : M (f α₁) α₁ ∩ M (f α₁) α₂ = ∅ := by
    ext β; simp only [mem_inter_iff, mem_empty_iff_false, iff_false, not_and, M, mem_ofPred_eq]
    exact fun ⟨_, heq₁⟩ ⟨_, heq₂⟩ ↦ hne (congrArg Subtype.val (hinjPred β (heq₁.trans heq₂.symm)))
  have hc₁ : (M (f α₁) α₁)ᶜ ∈ J := (hmax (M (f α₁) α₁)ᶜ).resolve_right fun hcc ↦
    hf α₁ (compl_compl (M (f α₁) α₁) ▸ hcc)
  have hc₂ : (M (f α₁) α₂)ᶜ ∈ J := (hmax (M (f α₁) α₂)ᶜ).resolve_right fun hcc ↦
    hf α₂ (hf12 ▸ compl_compl (M (f α₁) α₂) ▸ hcc)
  have huniv : (Set.univ : Set Ω₁) = (M (f α₁) α₁)ᶜ ∪ (M (f α₁) α₂)ᶜ := by
    rw [← compl_inter, hdisj, compl_empty]
  exact hJfine.univ_notMem (huniv ▸ J.sup_mem hc₁ hc₂)

end Witnesses

end GenericUltrafilter

end Forcing
