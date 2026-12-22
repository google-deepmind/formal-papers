module

public import PaperLib.Dynamics.PeriodicPts.PermOrbit
public import Mathlib.GroupTheory.Perm.Fin
public import TauCeti.GroupTheory.Perm.OrbitCount.Basic

/-!
# Cycle Orbits and Induced First-Return Permutations

This module develops finite cycle-orbit partitions and induced first-return permutations for
permutation groups `Equiv.Perm α`:
1. **Finite cycle-orbit finsets**: `Equiv.Perm.permOrbit` and `Equiv.Perm.orbitsFinset` on finite
   decidable types, with bridges to `Equiv.Perm.orbitSet`, `MulAction.orbit`,
   `Equiv.Perm.cycleOf`, and `TauCeti.orbitCount`.
2. **Induced first-return permutations**: the first-return time `Equiv.Perm.firstReturnTime`
   (bridged to `Equiv.Perm.IsFirstReturnTime`), the induced permutation `Equiv.Perm.firstReturn`,
   cumulative return times `Equiv.Perm.firstReturnTimeSum`, same-cycle preservation, iterated
   tower laws, and conjugation naturality.

## Main declarations

- `Equiv.Perm.permOrbit`, `Equiv.Perm.orbitsFinset`, `Equiv.Perm.coe_permOrbit_eq_orbitSet`,
  `Equiv.Perm.permOrbit_eq_support_cycleOf`, `Equiv.Perm.card_orbitsFinset`: cycle-orbit finset,
  orbit partition finset, and bridges to `Equiv.Perm.orbitSet`, `Equiv.Perm.cycleOf`, and
  `TauCeti.orbitCount`.
- `Equiv.Perm.firstReturnTime`, `Equiv.Perm.isFirstReturnTime_firstReturnTime`,
  `Equiv.Perm.firstReturnTime_eq_iff_isFirstReturnTime`, `Equiv.Perm.firstReturn`,
  `Equiv.Perm.firstReturnTimeSum`, `Equiv.Perm.sameCycle_firstReturn_iff`,
  `Equiv.Perm.firstReturnTime_subtype_exists`, `Equiv.Perm.permCongr_firstReturn_firstReturn`,
  `Equiv.Perm.permCongr_firstReturn_firstReturn_of_le`, `Equiv.Perm.permCongr_firstReturn`:
  induced first-return time and permutation, cumulative return sums, tower laws, and conjugation
  naturality.
- `Equiv.Perm.firstReturnTime_finRotate_four_zero`: concrete first-return witness on `Perm (Fin 4)`.
-/

@[expose] public section

namespace Equiv.Perm

section CycleOrbit

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The cycle orbit $\mathcal{O}_\sigma(x)$ of $x \in \alpha$ under
$\sigma \in \mathrm{Perm}(\alpha)$, defined as the finset of elements in the same cycle of
$\sigma$ as $x$. -/
def permOrbit (σ : Perm α) (x : α) : Finset α :=
  Finset.univ.filter (σ.SameCycle x ·)

/-- Definitional unfolding of `Equiv.Perm.permOrbit`. -/
lemma permOrbit_def (σ : Perm α) (x : α) :
    σ.permOrbit x = Finset.univ.filter (σ.SameCycle x ·) :=
  rfl

/-- Membership in `Equiv.Perm.permOrbit` is equivalent to `Equiv.Perm.SameCycle`. -/
@[simp, grind =]
lemma mem_permOrbit {σ : Perm α} {x y : α} :
    y ∈ σ.permOrbit x ↔ σ.SameCycle x y := by
  simp [permOrbit]

/-- Coercing `Equiv.Perm.permOrbit` to `Set α` yields `Equiv.Perm.orbitSet`. -/
@[simp, grind =]
lemma coe_permOrbit_eq_orbitSet (σ : Perm α) (x : α) :
    (σ.permOrbit x : Set α) = σ.orbitSet x := by
  ext y
  simp [orbitSet_def]

/-- Coercing `Equiv.Perm.permOrbit` to `Set α` yields the `MulAction.orbit` under
`Subgroup.zpowers σ`. -/
lemma coe_permOrbit_eq_orbit_zpowers (σ : Perm α) (x : α) :
    (σ.permOrbit x : Set α) = MulAction.orbit (Subgroup.zpowers σ) x := by
  rw [coe_permOrbit_eq_orbitSet, orbitSet_eq_mulAction_orbit]

/-- Every element belongs to its own cycle orbit under $\sigma$. -/
lemma self_mem_permOrbit (σ : Perm α) (x : α) :
    x ∈ σ.permOrbit x :=
  mem_permOrbit.mpr (SameCycle.refl σ x)

/-- Every cycle orbit `Equiv.Perm.permOrbit` is nonempty. -/
lemma permOrbit_nonempty (σ : Perm α) (x : α) :
    (σ.permOrbit x).Nonempty :=
  ⟨x, self_mem_permOrbit σ x⟩

/-- Every cycle orbit has positive cardinality. -/
lemma card_permOrbit_pos (σ : Perm α) (x : α) :
    0 < (σ.permOrbit x).card :=
  Finset.card_pos.mpr (permOrbit_nonempty σ x)

/-- Two cycle orbits under `Equiv.Perm.permOrbit` at $x$ and $y$ coincide if and only if
`Equiv.Perm.SameCycle` holds for $(\sigma, x, y)$. -/
lemma permOrbit_eq_permOrbit_iff {σ : Perm α} {x y : α} :
    σ.permOrbit x = σ.permOrbit y ↔ σ.SameCycle x y := by
  refine ⟨fun h ↦ mem_permOrbit.mp (h ▸ self_mem_permOrbit σ y), fun h ↦ ?_⟩
  ext z
  simp only [mem_permOrbit]
  exact ⟨h.symm.trans, h.trans⟩

/-- Distinct cycle orbits are disjoint. -/
lemma disjoint_permOrbit_of_ne {σ : Perm α} {x y : α}
    (h : σ.permOrbit x ≠ σ.permOrbit y) :
    _root_.Disjoint (σ.permOrbit x) (σ.permOrbit y) := by
  rw [Finset.disjoint_left]
  intro z hzx hzy
  exact h (permOrbit_eq_permOrbit_iff.mpr
    ((mem_permOrbit.mp hzx).trans (mem_permOrbit.mp hzy).symm))

/-- A cycle orbit `Equiv.Perm.permOrbit` is invariant under $\sigma$. -/
lemma apply_mem_permOrbit_iff (σ : Perm α) (x y : α) :
    σ y ∈ σ.permOrbit x ↔ y ∈ σ.permOrbit x := by
  simp only [mem_permOrbit, sameCycle_apply_right]

/-- A cycle orbit `Equiv.Perm.permOrbit` is invariant under natural powers of $\sigma$. -/
lemma pow_apply_mem_permOrbit (σ : Perm α) {x y : α} (hy : y ∈ σ.permOrbit x) (k : ℕ) :
    (σ ^ k) y ∈ σ.permOrbit x :=
  mem_permOrbit.mpr ((mem_permOrbit.mp hy).trans ⟨(k : ℤ), by simp⟩)

/-- Every permutation acts as a single cycle (`Equiv.Perm.IsCycleOn`) on each of its cycle orbits
`Equiv.Perm.permOrbit`. -/
theorem isCycleOn_permOrbit (σ : Perm α) (x₀ : α) :
    σ.IsCycleOn (σ.permOrbit x₀) :=
  ⟨σ.bijOn fun y ↦ σ.apply_mem_permOrbit_iff x₀ y,
    fun _ hx _ hy ↦ (mem_permOrbit.mp hx).symm.trans (mem_permOrbit.mp hy)⟩

/-- For $x \in \mathrm{supp}(\sigma)$, `Equiv.Perm.permOrbit` at $x$ equals the support of
`Equiv.Perm.cycleOf` at $x$. -/
theorem permOrbit_eq_support_cycleOf {σ : Perm α} {x : α} (hx : x ∈ σ.supportFinset) :
    σ.permOrbit x = (σ.cycleOf x).supportFinset := by
  ext y
  rw [mem_permOrbit, (mem_supportFinset_cycleOf_iff' (mem_supportFinset_iff.mp hx)).symm]

/-- For $x \notin \mathrm{supp}(\sigma)$, `Equiv.Perm.permOrbit` at $x$ is the singleton $\{x\}$. -/
theorem permOrbit_eq_singleton_of_notMem_support {σ : Perm α} {x : α} (hx : x ∉ σ.supportFinset) :
    σ.permOrbit x = {x} := by
  have hfix : Function.IsFixedPt σ x := notMem_supportFinset_iff.mp hx
  ext y
  simp only [mem_permOrbit, Finset.mem_singleton]
  exact ⟨fun ⟨k, hk⟩ ↦ hk.symm.trans (hfix.perm_zpow k), fun h ↦ h ▸ SameCycle.refl σ y⟩

/-- The finset of all cycle orbits of $\sigma \in \mathrm{Perm}(\alpha)$ (including $1$-cycles). -/
def orbitsFinset (σ : Perm α) : Finset (Finset α) :=
  Finset.univ.image σ.permOrbit

/-- Definitional unfolding of `Equiv.Perm.orbitsFinset`. -/
lemma orbitsFinset_def (σ : Perm α) :
    σ.orbitsFinset = Finset.univ.image σ.permOrbit :=
  rfl

/-- Membership characterization for `Equiv.Perm.orbitsFinset`. -/
@[simp, grind =]
lemma mem_orbitsFinset {σ : Perm α} {O : Finset α} :
    O ∈ σ.orbitsFinset ↔ ∃ x : α, σ.permOrbit x = O := by
  simp [orbitsFinset]

/-- Every cycle orbit `Equiv.Perm.permOrbit` belongs to `Equiv.Perm.orbitsFinset`. -/
lemma permOrbit_mem_orbitsFinset (σ : Perm α) (x : α) :
    σ.permOrbit x ∈ σ.orbitsFinset :=
  mem_orbitsFinset.mpr ⟨x, rfl⟩

/-- Distinct orbits in `Equiv.Perm.orbitsFinset` are pairwise disjoint. -/
theorem pairwiseDisjoint_orbitsFinset (σ : Perm α) :
    (σ.orbitsFinset : Set (Finset α)).PairwiseDisjoint id := by
  rintro O₁ hO₁ O₂ hO₂ hne
  rcases mem_orbitsFinset.mp hO₁ with ⟨x, rfl⟩
  rcases mem_orbitsFinset.mp hO₂ with ⟨y, rfl⟩
  exact disjoint_permOrbit_of_ne hne

/-- The disjoint union of all orbits in `Equiv.Perm.orbitsFinset` is `Finset.univ`. -/
theorem biUnion_orbitsFinset (σ : Perm α) :
    σ.orbitsFinset.biUnion id = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
  exact ⟨σ.permOrbit x, permOrbit_mem_orbitsFinset σ x, self_mem_permOrbit σ x⟩

/-- The cardinality of `Equiv.Perm.orbitsFinset` equals `TauCeti.orbitCount`. -/
@[simp, grind =]
theorem card_orbitsFinset (σ : Perm α) :
    σ.orbitsFinset.card = TauCeti.orbitCount σ := by
  classical
  rw [TauCeti.orbitCount_def, Nat.card_eq_fintype_card, ← Fintype.card_coe]
  refine Fintype.card_of_bijective (f := fun (O : σ.orbitsFinset) ↦
    Quotient.mk (SameCycle.setoid σ) (mem_orbitsFinset.mp O.property).choose) ⟨?_, ?_⟩
  · rintro ⟨O₁, hO₁⟩ ⟨O₂, hO₂⟩ hEq
    have h₁ := (mem_orbitsFinset.mp hO₁).choose_spec
    have h₂ := (mem_orbitsFinset.mp hO₂).choose_spec
    exact Subtype.ext (h₁.symm.trans
      ((permOrbit_eq_permOrbit_iff.mpr (Quotient.eq.mp hEq)).trans h₂))
  · intro q
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    refine ⟨⟨σ.permOrbit x, permOrbit_mem_orbitsFinset σ x⟩, ?_⟩
    exact Quotient.sound (permOrbit_eq_permOrbit_iff.mp
      (mem_orbitsFinset.mp (permOrbit_mem_orbitsFinset σ x)).choose_spec)

end CycleOrbit

section FirstReturnPerm

variable {α : Type*} [Finite α]

/-- On a finite type $\alpha$, every element $x$ satisfying a predicate $p$ returns to $p$ under
some strictly positive power of any permutation $\sigma \in \mathrm{Perm}(\alpha)$. -/
lemma exists_pos_pow_apply_prop (σ : Perm α) (p : α → Prop) (x : {a : α // p a}) :
    ∃ n : ℕ, 0 < n ∧ p ((σ ^ n) x.val) := by
  obtain ⟨n, hn, _, hpow⟩ := (SameCycle.refl σ x.val).exists_pow_eq''
  exact ⟨n, hn, hpow.symm ▸ x.property⟩

/-- The first-return time $r_{\sigma, p}(x) \ge 1$ of $x \in \{a : \alpha \mid p(a)\}$ to the
predicate $p$ under positive iterates of $\sigma \in \mathrm{Perm}(\alpha)$, defined as the least
integer $n > 0$ such that $p(\sigma^n(x))$. -/
def firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p] (x : {a : α // p a}) : ℕ :=
  Nat.find (σ.exists_pos_pow_apply_prop p x)

/-- Definitional unfolding of `Equiv.Perm.firstReturnTime`. -/
lemma firstReturnTime_def (σ : Perm α) (p : α → Prop) [DecidablePred p] (x : {a : α // p a}) :
    σ.firstReturnTime p x = Nat.find (σ.exists_pos_pow_apply_prop p x) :=
  rfl

/-- The first-return time `Equiv.Perm.firstReturnTime` is strictly positive. -/
lemma firstReturnTime_pos (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : 0 < σ.firstReturnTime p x :=
  (Nat.find_spec (σ.exists_pos_pow_apply_prop p x)).1

/-- Every `Equiv.Perm.firstReturnTime` is at least $1$. -/
lemma one_le_firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : 1 ≤ σ.firstReturnTime p x :=
  σ.firstReturnTime_pos p x

/-- Iterating $\sigma$ by `Equiv.Perm.firstReturnTime` lands back in $p$. -/
lemma pow_firstReturnTime_apply_prop (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : p ((σ ^ σ.firstReturnTime p x) x.val) :=
  (Nat.find_spec (σ.exists_pos_pow_apply_prop p x)).2

/-- No intermediate positive iterate $0 < k < r_{\sigma, p}(x)$ satisfies $p$. -/
lemma not_prop_pow_apply_of_lt_firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) {k : ℕ} (hk₀ : 0 < k) (hk : k < σ.firstReturnTime p x) :
    ¬ p ((σ ^ k) x.val) := by
  intro hp
  exact Nat.find_min (σ.exists_pos_pow_apply_prop p x) hk ⟨hk₀, hp⟩

/-- Any positive exponent $n > 0$ returning $x$ to $p$ is bounded below by
`Equiv.Perm.firstReturnTime`. -/
lemma firstReturnTime_le_of_pow_apply_prop (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) {n : ℕ} (hn₀ : 0 < n) (hn : p ((σ ^ n) x.val)) :
    σ.firstReturnTime p x ≤ n :=
  Nat.find_min' (σ.exists_pos_pow_apply_prop p x) ⟨hn₀, hn⟩

/-- Bridge from `Equiv.Perm.firstReturnTime` to `Equiv.Perm.IsFirstReturnTime` on `{a | p a}`. -/
theorem isFirstReturnTime_firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    σ.IsFirstReturnTime {a : α | p a} x.val (σ.firstReturnTime p x) :=
  ⟨σ.firstReturnTime_pos p x, σ.pow_firstReturnTime_apply_prop p x,
    fun _ hm₀ hm ↦ σ.not_prop_pow_apply_of_lt_firstReturnTime p x hm₀ hm⟩

/-- Equivalence between `σ.firstReturnTime p x = n` and `σ.IsFirstReturnTime {a | p a} x.1 n`. -/
theorem firstReturnTime_eq_iff_isFirstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) {n : ℕ} :
    σ.firstReturnTime p x = n ↔ σ.IsFirstReturnTime {a : α | p a} x.val n :=
  ⟨fun h ↦ h ▸ σ.isFirstReturnTime_firstReturnTime p x,
    fun h ↦ (σ.isFirstReturnTime_firstReturnTime p x).unique h⟩

/-- Minimality characterization of `Equiv.Perm.firstReturnTime`. -/
lemma firstReturnTime_eq_iff (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) {n : ℕ} :
    σ.firstReturnTime p x = n ↔
      0 < n ∧ p ((σ ^ n) x.val) ∧ ∀ k, 0 < k → k < n → ¬ p ((σ ^ k) x.val) := by
  rw [firstReturnTime_eq_iff_isFirstReturnTime, isFirstReturnTime_iff]
  rfl

/-- For $x, y \in \{a : \alpha \mid p(a)\}$ and $j < k < r_{\sigma, p}(y)$, the iterates
$\sigma^j(x)$ and $\sigma^k(y)$ cannot coincide. -/
lemma not_pow_eq_pow_of_lt_firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x y : {a : α // p a}} {j k : ℕ} (hjk : j < k) (hk : k < σ.firstReturnTime p y)
    (hEq : (σ ^ j) x.val = (σ ^ k) y.val) : False := by
  have hsub : (σ ^ (k - j)) y.val = x.val :=
    (σ ^ j).injective (by rw [← mul_apply, pow_mul_pow_sub σ hjk.le, hEq])
  exact σ.not_prop_pow_apply_of_lt_firstReturnTime p y (Nat.sub_pos_of_lt hjk)
    (lt_of_le_of_lt (Nat.sub_le k j) hk) (hsub.symm ▸ x.property)

/-- Underlying forward map of `Equiv.Perm.firstReturn`, sending $x \in \{a : \alpha \mid p(a)\}$
to $\sigma^{r_{\sigma, p}(x)}(x)$. -/
def firstReturnFun (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : {a : α // p a} :=
  ⟨(σ ^ σ.firstReturnTime p x) x.val, σ.pow_firstReturnTime_apply_prop p x⟩

/-- Definitional unfolding of `Equiv.Perm.firstReturnFun`. -/
lemma firstReturnFun_def (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    σ.firstReturnFun p x =
      ⟨(σ ^ σ.firstReturnTime p x) x.val, σ.pow_firstReturnTime_apply_prop p x⟩ :=
  rfl

/-- Underlying value of `Equiv.Perm.firstReturnFun` as $\sigma^{r_{\sigma, p}(x)}(x)$. -/
@[simp, grind =]
lemma coe_firstReturnFun_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    ((σ.firstReturnFun p x : {a : α // p a}) : α) = (σ ^ σ.firstReturnTime p x) x.val :=
  rfl

private lemma firstReturnTime_symm_firstReturnFun (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    firstReturnTime σ.symm p (σ.firstReturnFun p x) = σ.firstReturnTime p x := by
  rw [firstReturnTime_eq_iff]
  refine ⟨σ.firstReturnTime_pos p x, ?_, fun k hk₀ hk ↦ ?_⟩
  · rw [coe_firstReturnFun_apply, ← Perm.inv_def, ← mul_apply, inv_pow, inv_mul_cancel, one_apply]
    exact x.property
  · rw [coe_firstReturnFun_apply, ← Perm.inv_def, ← mul_apply, ← pow_mul_pow_sub σ hk.le, inv_pow,
      inv_mul_cancel_left]
    exact σ.not_prop_pow_apply_of_lt_firstReturnTime p x (Nat.sub_pos_of_lt hk)
      (Nat.sub_lt (σ.firstReturnTime_pos p x) hk₀)

/-- Applying `Equiv.Perm.firstReturnFun` for $\sigma^{-1}$ after `Equiv.Perm.firstReturnFun`
for $\sigma$ recovers the starting element. -/
lemma firstReturnFun_symm_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    firstReturnFun σ.symm p (σ.firstReturnFun p x) = x := by
  apply Subtype.ext
  rw [coe_firstReturnFun_apply, σ.firstReturnTime_symm_firstReturnFun p x,
    coe_firstReturnFun_apply, ← Perm.inv_def, ← mul_apply, inv_pow, inv_mul_cancel, one_apply]

/-- The induced first-return permutation on $\{a : \alpha \mid p(a)\}$, sending $x$ to
$\sigma^{r_{\sigma, p}(x)}(x)$ with explicit inverse given by the first-return map of
$\sigma^{-1}$. -/
def firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p] : Perm {a : α // p a} where
  toFun := σ.firstReturnFun p
  invFun := firstReturnFun σ.symm p
  left_inv := σ.firstReturnFun_symm_apply p
  right_inv := firstReturnFun_symm_apply σ.symm p

/-- Definitional unfolding of `Equiv.Perm.firstReturn`. -/
lemma firstReturn_def (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    σ.firstReturn p =
      ⟨σ.firstReturnFun p, firstReturnFun σ.symm p,
        σ.firstReturnFun_symm_apply p, firstReturnFun_symm_apply σ.symm p⟩ :=
  rfl

/-- Underlying value of `Equiv.Perm.firstReturn` as $\sigma^{r_{\sigma, p}(x)}(x)$. -/
@[simp, grind =]
lemma coe_firstReturn_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    ((σ.firstReturn p x : {a : α // p a}) : α) = (σ ^ σ.firstReturnTime p x) x.val :=
  rfl

/-- Subtype unfolding of `Equiv.Perm.firstReturn` at $x$. -/
lemma firstReturn_apply (σ : Perm α) (p : α → Prop) [DecidablePred p] (x : {a : α // p a}) :
    σ.firstReturn p x =
      ⟨(σ ^ σ.firstReturnTime p x) x.val, σ.pow_firstReturnTime_apply_prop p x⟩ :=
  rfl

/-- The inverse equivalence of `Equiv.Perm.firstReturn` for $\sigma$ is the first-return
permutation of $\sigma^{-1}$. -/
@[simp, grind =]
lemma symm_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    (σ.firstReturn p).symm = firstReturn σ.symm p :=
  rfl

/-- Group inverse of `Equiv.Perm.firstReturn` equals the first-return permutation of
$\sigma^{-1}$. -/
@[simp, grind =]
lemma inv_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    (σ.firstReturn p)⁻¹ = σ⁻¹.firstReturn p :=
  rfl

/-- The first-return time of $\sigma^{-1}$ at $\sigma_p(x)$ equals `Equiv.Perm.firstReturnTime` of
$\sigma$ at $x$. -/
lemma firstReturnTime_symm_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    firstReturnTime σ.symm p (σ.firstReturn p x) = σ.firstReturnTime p x :=
  σ.firstReturnTime_symm_firstReturnFun p x

/-- The first-return time of the identity permutation is $1$. -/
@[simp, grind =]
lemma firstReturnTime_one (p : α → Prop) [DecidablePred p] (x : {a : α // p a}) :
    (1 : Perm α).firstReturnTime p x = 1 := by
  rw [firstReturnTime_eq_iff]
  refine ⟨Nat.zero_lt_one, by simp [x.property], fun k hk₀ hk ↦ by omega⟩

/-- The first-return permutation of the identity permutation is the identity. -/
@[simp, grind =]
lemma firstReturn_one (p : α → Prop) [DecidablePred p] :
    (1 : Perm α).firstReturn p = 1 := by
  ext x
  simp

/-- The first-return time $r_{\sigma, p}(x)$ equals $1$ if and only if $p(\sigma(x))$ holds. -/
lemma firstReturnTime_eq_one_iff (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    σ.firstReturnTime p x = 1 ↔ p (σ x.val) := by
  rw [firstReturnTime_eq_iff]
  exact ⟨fun ⟨_, hp, _⟩ ↦ by simpa using hp,
    fun hp ↦ ⟨Nat.zero_lt_one, by simpa using hp, fun k hk₀ hk ↦ by omega⟩⟩

/-- If $p(\sigma(x))$ holds, then `Equiv.Perm.firstReturnTime` at $x$ equals $1$. -/
lemma firstReturnTime_eq_one_of_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x : {a : α // p a}} (hx : p (σ x.val)) :
    σ.firstReturnTime p x = 1 :=
  (σ.firstReturnTime_eq_one_iff p x).mpr hx

/-- When $\sigma(x)$ already satisfies $p$, `Equiv.Perm.firstReturn` acts directly as $\sigma$
at $x$. -/
lemma firstReturn_apply_of_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x : {a : α // p a}} (hx : p (σ x.val)) :
    σ.firstReturn p x = ⟨σ x.val, hx⟩ :=
  Subtype.ext (by simp [σ.firstReturnTime_eq_one_of_apply p hx])

/-- The orbit evaluation $k \mapsto \sigma^k(x)$ is injective on
`Finset.range` of `Equiv.Perm.firstReturnTime`. -/
lemma injOn_pow_range_firstReturnTime (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) :
    _root_.Set.InjOn (fun k : ℕ ↦ (σ ^ k) x.val) (Finset.range (σ.firstReturnTime p x)) := by
  intro j hj k hk hjk
  dsimp only at hjk
  simp only [Finset.coe_range, _root_.Set.mem_Iio] at hj hk
  rcases lt_trichotomy j k with hlt | rfl | hgt
  · exact (σ.not_pow_eq_pow_of_lt_firstReturnTime p hlt hk hjk).elim
  · rfl
  · exact (σ.not_pow_eq_pow_of_lt_firstReturnTime p hgt hj hjk.symm).elim

/-- Cumulative return time $\sum_{j=0}^{m-1} r_{\sigma, p}((\sigma_p)^j(x))$ after $m$ steps of
the induced first-return permutation $\sigma_p$. -/
def firstReturnTimeSum (σ : Perm α) (p : α → Prop) [DecidablePred p] :
    {a : α // p a} → ℕ → ℕ
  | _, 0 => 0
  | x, m + 1 => σ.firstReturnTime p x + firstReturnTimeSum σ p (σ.firstReturn p x) m

/-- The cumulative return time after `0` steps of `Equiv.Perm.firstReturn` is `0`. -/
@[simp, grind =]
lemma firstReturnTimeSum_zero (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : σ.firstReturnTimeSum p x 0 = 0 :=
  rfl

/-- Recurrence equation for `Equiv.Perm.firstReturnTimeSum` at `m + 1` steps. -/
@[simp, grind =]
lemma firstReturnTimeSum_succ (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) (m : ℕ) :
    σ.firstReturnTimeSum p x (m + 1) =
      σ.firstReturnTime p x + σ.firstReturnTimeSum p (σ.firstReturn p x) m :=
  rfl

/-- Iterates of `Equiv.Perm.firstReturn` evaluate via `Equiv.Perm.firstReturnTimeSum`. -/
lemma coe_pow_firstReturn_apply (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) (m : ℕ) :
    (((σ.firstReturn p ^ m) x : {a : α // p a}) : α) =
      (σ ^ σ.firstReturnTimeSum p x m) x.val := by
  induction m generalizing x with
  | zero => simp
  | succ m ih =>
    have hstep : (σ.firstReturn p ^ (m + 1)) x = (σ.firstReturn p ^ m) (σ.firstReturn p x) := by
      rw [pow_succ, mul_apply]
    rw [hstep, ih (σ.firstReturn p x), firstReturnTimeSum_succ, add_comm, pow_add, mul_apply,
      coe_firstReturn_apply]

/-- Cumulative return times `Equiv.Perm.firstReturnTimeSum` are strictly increasing in the step
count. -/
lemma firstReturnTimeSum_strictMono (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) : StrictMono (σ.firstReturnTimeSum p x) := by
  refine strictMono_nat_of_lt_succ fun m ↦ ?_
  induction m generalizing x with
  | zero =>
    simp only [firstReturnTimeSum_zero, Nat.zero_add, firstReturnTimeSum_succ]
    exact σ.firstReturnTime_pos p x
  | succ m ih =>
    simp only [firstReturnTimeSum_succ]
    exact Nat.add_lt_add_left (ih (σ.firstReturn p x)) _

/-- Positive step counts produce strictly positive `Equiv.Perm.firstReturnTimeSum`. -/
lemma firstReturnTimeSum_pos (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (x : {a : α // p a}) {m : ℕ} (hm : 0 < m) :
    0 < σ.firstReturnTimeSum p x m := by
  simpa using σ.firstReturnTimeSum_strictMono p x hm

/-- Every non-negative iterate returning $x$ to $p$ arises as `Equiv.Perm.firstReturnTimeSum` at
some step $m \in \mathbb{N}$. -/
lemma exists_firstReturnTimeSum_eq_of_pow_apply_prop (σ : Perm α) (p : α → Prop)
    [DecidablePred p] (x : {a : α // p a}) {n : ℕ} (hn : p ((σ ^ n) x.val)) :
    ∃ m : ℕ, σ.firstReturnTimeSum p x m = n := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    rcases eq_or_lt_of_le (Nat.zero_le n) with rfl | hn₀
    · exact ⟨0, rfl⟩
    · set r := σ.firstReturnTime p x
      have hr_pos : 0 < r := σ.firstReturnTime_pos p x
      have hr_le : r ≤ n := σ.firstReturnTime_le_of_pow_apply_prop p x hn₀ hn
      have hshift : (σ ^ (n - r)) (σ.firstReturn p x).val = (σ ^ n) x.val := by
        rw [coe_firstReturn_apply, ← mul_apply, ← pow_add, Nat.sub_add_cancel hr_le]
      obtain ⟨m, hm⟩ := ih (n - r) (Nat.sub_lt hn₀ hr_pos) (σ.firstReturn p x) (hshift ▸ hn)
      exact ⟨m + 1, by rw [firstReturnTimeSum_succ, hm, Nat.add_sub_of_le hr_le]⟩

/-- Two elements of $\{a : \alpha \mid p(a)\}$ lie in the same cycle of the induced first-return
permutation $\sigma_p$ if and only if their underlying elements lie in the same cycle of
$\sigma$. -/
theorem sameCycle_firstReturn_iff (σ : Perm α) (p : α → Prop) [DecidablePred p]
    {x y : {a : α // p a}} :
    (σ.firstReturn p).SameCycle x y ↔ σ.SameCycle x.val y.val := by
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hxy.exists_nat_pow_eq
    exact ⟨σ.firstReturnTimeSum p x m, by rw [zpow_natCast, ← coe_pow_firstReturn_apply, hm]⟩
  · obtain ⟨n, hn⟩ := hxy.exists_nat_pow_eq
    obtain ⟨m, hm⟩ := σ.exists_firstReturnTimeSum_eq_of_pow_apply_prop p x (hn.symm ▸ y.property)
    exact ⟨m, Subtype.ext (by rw [zpow_natCast, coe_pow_firstReturn_apply, hm, hn])⟩

/-- Tower identity for iterated first-return times: the first-return time of $z$ to a secondary
predicate $q$ on $\{a : \alpha \mid p(a)\}$ equals the cumulative $\sigma$-return time after
$r_{\sigma_p, q}(z)$ steps of $\sigma_p$. -/
theorem firstReturnTime_subtype_exists (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (q : {a : α // p a} → Prop) [DecidablePred q] (z : {x : {a : α // p a} // q x}) :
    σ.firstReturnTime (fun a ↦ ∃ h : p a, q ⟨a, h⟩)
        (Equiv.subtypeSubtypeEquivSubtypeExists p q z) =
      σ.firstReturnTimeSum p z.val ((σ.firstReturn p).firstReturnTime q z) := by
  rw [firstReturnTime_eq_iff]
  set k := (σ.firstReturn p).firstReturnTime q z
  have hk_pos : 0 < k := (σ.firstReturn p).firstReturnTime_pos q z
  refine ⟨σ.firstReturnTimeSum_pos p z.val hk_pos, ?_, fun n hn₀ hn ↦ ?_⟩
  · rw [Equiv.subtypeSubtypeEquivSubtypeExists_apply_coe, ← σ.coe_pow_firstReturn_apply p z.val k]
    exact ⟨((σ.firstReturn p ^ k) z.val).property,
      (σ.firstReturn p).pow_firstReturnTime_apply_prop q z⟩
  · rw [Equiv.subtypeSubtypeEquivSubtypeExists_apply_coe]
    rintro ⟨hp, hq⟩
    obtain ⟨m, rfl⟩ := σ.exists_firstReturnTimeSum_eq_of_pow_apply_prop p z.val hp
    have hm_pos : 0 < m := Nat.pos_of_ne_zero fun hm0 ↦ hn₀.ne' (by simp [hm0])
    have hm_lt : m < k := (σ.firstReturnTimeSum_strictMono p z.val).lt_iff_lt.mp hn
    have hcoe : (⟨(σ ^ σ.firstReturnTimeSum p z.val m) z.val.val, hp⟩ : {a : α // p a}) =
        (σ.firstReturn p ^ m) z.val := Subtype.ext (σ.coe_pow_firstReturn_apply p z.val m).symm
    rw [hcoe] at hq
    exact (σ.firstReturn p).not_prop_pow_apply_of_lt_firstReturnTime q z hm_pos hm_lt hq

/-- Tower law (transitivity) for induced first-return permutations along
`Equiv.subtypeSubtypeEquivSubtypeExists`. -/
theorem permCongr_firstReturn_firstReturn (σ : Perm α) (p : α → Prop) [DecidablePred p]
    (q : {a : α // p a} → Prop) [DecidablePred q] :
    (Equiv.subtypeSubtypeEquivSubtypeExists p q).permCongr
        ((σ.firstReturn p).firstReturn q) =
      σ.firstReturn (fun a ↦ ∃ h : p a, q ⟨a, h⟩) := by
  ext a
  obtain ⟨z, rfl⟩ := (Equiv.subtypeSubtypeEquivSubtypeExists p q).surjective a
  simp only [Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.subtypeSubtypeEquivSubtypeExists_apply_coe, coe_firstReturn_apply,
    σ.firstReturnTime_subtype_exists p q z, σ.coe_pow_firstReturn_apply p z.val]

/-- Iterated tower law for nested predicates `q ≤ p`: transporting
`(σ.firstReturn p).firstReturn (fun x ↦ q x.1)` along `Equiv.subtypeSubtypeEquivSubtype` yields
`σ.firstReturn q`. -/
theorem permCongr_firstReturn_firstReturn_of_le (σ : Perm α) {p q : α → Prop}
    [DecidablePred p] [DecidablePred q] (hqp : q ≤ p) :
    (Equiv.subtypeSubtypeEquivSubtype (p := p) (q := q) (fun {a} ha ↦ hqp a ha)).permCongr
        ((σ.firstReturn p).firstReturn (fun x ↦ q x.val)) =
      σ.firstReturn q := by
  let e := Equiv.subtypeSubtypeEquivSubtype (p := p) (q := q) (fun {a} ha ↦ hqp a ha)
  ext a
  obtain ⟨z, rfl⟩ := e.surjective a
  simp only [e, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.subtypeSubtypeEquivSubtype_apply_coe, coe_firstReturn_apply]
  have htime := σ.firstReturnTime_subtype_exists p (fun x ↦ q x.val) z
  have htime2 : σ.firstReturnTime (fun b ↦ ∃ _ : p b, q b)
      (Equiv.subtypeSubtypeEquivSubtypeExists p (fun x ↦ q x.val) z) =
      σ.firstReturnTime q (e z) := by
    rw [firstReturnTime_eq_iff]
    refine ⟨σ.firstReturnTime_pos q (e z), ?_, fun k hk₀ hk ↦ ?_⟩
    · exact ⟨hqp _ (σ.pow_firstReturnTime_apply_prop q (e z)),
        σ.pow_firstReturnTime_apply_prop q (e z)⟩
    · rintro ⟨_, hqk⟩
      exact σ.not_prop_pow_apply_of_lt_firstReturnTime q (e z) hk₀ hk hqk
  rw [← htime2, htime, σ.coe_pow_firstReturn_apply p z.val]

private lemma permCongr_pow_apply {γ δ : Type*} (φ : γ ≃ δ) (τ : Perm γ) (k : ℕ) (c : γ) :
    ((φ.permCongr τ) ^ k) (φ c) = φ ((τ ^ k) c) := by
  rw [← Equiv.permCongrHom_coe, ← map_pow, Equiv.permCongrHom_coe, Equiv.permCongr_apply,
    Equiv.symm_apply_apply]

/-- Conjugation naturality of `Equiv.Perm.firstReturnTime` along an equivalence $\varphi : \alpha
\simeq \beta$ intertwining predicates $p$ and $q$. -/
theorem firstReturnTime_permCongr {β : Type*} [Finite β] (φ : α ≃ β) (σ : Perm α)
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (hpq : ∀ a, p a ↔ q (φ a)) (x : {a : α // p a}) :
    (φ.permCongr σ).firstReturnTime q (φ.subtypeEquiv hpq x) = σ.firstReturnTime p x := by
  rw [firstReturnTime_eq_iff]
  refine ⟨σ.firstReturnTime_pos p x, ?_, fun k hk₀ hk ↦ ?_⟩
  · simp only [Equiv.subtypeEquiv_apply, permCongr_pow_apply, ← hpq]
    exact σ.pow_firstReturnTime_apply_prop p x
  · simp only [Equiv.subtypeEquiv_apply, permCongr_pow_apply, ← hpq]
    exact σ.not_prop_pow_apply_of_lt_firstReturnTime p x hk₀ hk

/-- Conjugation naturality of `Equiv.Perm.firstReturn` along an equivalence $\varphi : \alpha
\simeq \beta$ intertwining predicates $p$ and $q$. -/
theorem permCongr_firstReturn {β : Type*} [Finite β] (φ : α ≃ β) (σ : Perm α)
    (p : α → Prop) [DecidablePred p] (q : β → Prop) [DecidablePred q]
    (hpq : ∀ a, p a ↔ q (φ a)) :
    (φ.subtypeEquiv hpq).permCongr (σ.firstReturn p) = (φ.permCongr σ).firstReturn q := by
  ext y
  obtain ⟨x, rfl⟩ := (φ.subtypeEquiv hpq).surjective y
  rw [Equiv.permCongr_apply, Equiv.symm_apply_apply, coe_firstReturn_apply,
    firstReturnTime_permCongr φ σ p q hpq x]
  simp only [Equiv.subtypeEquiv_apply, coe_firstReturn_apply, permCongr_pow_apply]

end FirstReturnPerm

section FinFourWitness

/-- Concrete first-return witness on `Perm (Fin 4)`: under `finRotate 4`, the first-return time of
`0` to `{0, 2}` is `2`. -/
theorem firstReturnTime_finRotate_four_zero :
    (finRotate 4).firstReturnTime (fun i : Fin 4 ↦ i = 0 ∨ i = 2) ⟨0, Or.inl rfl⟩ = 2 := by
  rw [firstReturnTime_eq_iff]
  refine ⟨by omega, by decide, fun k hk₀ hk ↦ ?_⟩
  obtain rfl : k = 1 := by omega
  decide

end FinFourWitness

end Equiv.Perm
