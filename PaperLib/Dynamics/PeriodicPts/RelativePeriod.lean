module

public import Mathlib.Algebra.Ring.Periodic

import Mathlib.GroupTheory.GroupAction.Period
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-!
# Symmetry-Resolved Relative Periods in Equivariant Discrete Systems

This module develops symmetry-resolved relative period theory for equivariant discrete-time
dynamical systems $F: X \to X$ commuting with a group action of $\Gamma$ on $X$:

1. **Periodic-orbit integer indexing (`Dynamics.orbitPoint`)**: integer-indexed evaluation along
   a periodic orbit via `Int.natMod`, supporting positive and negative shifts and group-action
   equivariance.
2. **Relative periods & period subgroups (`Dynamics.subgroupRelPeriod`,
   `Dynamics.relPeriodSubgroup`,
   `Dynamics.quotientMap`)**: minimal positive return time $T_H(x)$ of $F^{[k]}(x)$ into the
   $H$-orbit $H \cdot x$, the period subgroup $\{k \in \mathbb{Z} \mid \exists h \in H,\,
   \mathrm{orbitPoint}_F(x, k) = h \cdot x\} = T_H(x)\mathbb{Z}$, divisibility into
   `Function.minimalPeriod`, subgroup monotonicity, orbit-point invariance, and identification of
   $T_\Gamma(x)$ with `Function.minimalPeriod` on the orbit quotient
   `MulAction.orbitRel.Quotient`.
3. **Relative periodic orbit factorization**: given $F^{[T_H(x)]}(x) = h \cdot x$ with $h \in H$,
   iterate power formula $F^{[k T_H(x)]}(x) = h^k \cdot x$, factorization
   $\mathrm{minimalPeriod}_F(x) = T_H(x) \cdot \mathrm{period}_h(x)$ via `MulAction.period`,
   divisibility into `orderOf`, equality when `Subgroup.zpowers` is disjoint from
   `MulAction.stabilizer`, and the prime-order subgroup dichotomy.
4. **Sequence periods & coordinate LCM (`Dynamics.seqPeriod`)**: least positive period of
   sequences `ℕ → Y`, divisibility for $H$-invariant and finite-exponent $H$-equivariant
   observables, finite-product coordinate LCM factorization, drift-permutation invariance, and
   cyclic-shift time-average balance over `ZMod d`.
5. **Concrete `[Nontrivial]` witnesses**: separation examples on `ZMod 6` with cyclic subgroup
   actions illustrating $1 < T_H(x) < \mathrm{minimalPeriod}_F(x)$, full `orderOf` realization
   under trivial stabilizer, and strict `MulAction.period < orderOf` under nontrivial stabilizer.

## Main declarations

- `Dynamics.orbitPoint`, `Dynamics.orbitPoint_zero`, `Dynamics.orbitPoint_natCast`,
  `Dynamics.orbitPoint_add`, `Dynamics.orbitPoint_smul`: periodic-orbit integer indexing.
- `Dynamics.subgroupRelPeriod`, `Dynamics.relPeriodSubgroup`, `Dynamics.quotientMap`,
  `Dynamics.relPeriod_dvd_minimalPeriod`, `Dynamics.relPeriod_dvd_of_le`,
  `Dynamics.relPeriod_iterate`, `Dynamics.relPeriod_top_eq_minimalPeriod_quotient`: relative
  periods, integer period subgroups, and orbit-quotient minimal periods.
- `Dynamics.iterate_mul_relPeriod`, `Dynamics.minimalPeriod_eq_relPeriod_mul_period`,
  `Dynamics.mulAction_period_dvd_orderOf`,
  `Dynamics.mulAction_period_eq_orderOf_of_disjoint_stabilizer`,
  `Dynamics.minimalPeriod_dvd_card_mul_relPeriod`: relative orbit factorization and prime-order
  dichotomy.
- `Dynamics.seqPeriod`, `Dynamics.seqPeriod_invariant_observable_dvd_relPeriod`,
  `Dynamics.seqPeriod_equivariant_observable_dvd`, `Dynamics.finset_lcm_seqPeriod_eq_minimalPeriod`,
  `Dynamics.seqPeriod_coord_perm_invariant`, `Dynamics.sum_range_cyclic_shift_eq_const`,
  `Dynamics.sum_range_cyclic_shift_eq_mul`: sequence periods, observable/coordinate divisibility,
  and cyclic-shift time-average balance.

## Source correspondence

- Section: `Dynamics.orbitPoint`, `Dynamics.subgroupRelPeriod`,
  `Dynamics.relPeriodSubgroup`, `Dynamics.quotientMap`, `Dynamics.seqPeriod`
- Definition: `Dynamics.orbitPoint`,
  `Dynamics.orbitPoint_def`, `Dynamics.subgroupRelPeriod`, `Dynamics.relPeriod_def`,
  `Dynamics.relPeriodSubgroup`, `Dynamics.relPeriodSubgroup_def`,
  `Dynamics.mem_relPeriodSubgroup_iff`, `Dynamics.quotientMap`, `Dynamics.quotientMap_def`,
  `Dynamics.quotientMap_mk`, `Dynamics.seqPeriod`, `Dynamics.seqPeriod_def`
- Proposition: `Dynamics.orbitPoint_zero`,
  `Dynamics.orbitPoint_natCast`, `Dynamics.orbitPoint_add_one`, `Dynamics.orbitPoint_add`,
  `Dynamics.orbitPoint_smul`
- Theorem: `Dynamics.relPeriod_pos_of_mem_periodicPts`,
  `Dynamics.exists_mem_iterate_relPeriod_eq_smul`, `Dynamics.relPeriod_le_of_iterate_eq_smul`,
  `Dynamics.relPeriod_bot`, `Dynamics.relPeriod_le_minimalPeriod`,
  `Dynamics.minimalPeriod_mem_relPeriodSubgroup`, `Dynamics.relPeriodSubgroup_eq_zmultiples`,
  `Dynamics.relPeriod_dvd_minimalPeriod`, `Dynamics.relPeriod_dvd_of_le`,
  `Dynamics.relPeriod_iterate`, `Dynamics.relPeriod_top_eq_minimalPeriod_quotient`
- Theorem: `Dynamics.iterate_mul_relPeriod`,
  `Dynamics.minimalPeriod_eq_relPeriod_mul_period`, `Dynamics.mulAction_period_dvd_orderOf`,
  `Dynamics.mulAction_period_eq_orderOf_of_disjoint_stabilizer`,
  `Dynamics.mulAction_period_eq_orderOf_of_stabilizer_eq_bot`,
  `Dynamics.minimalPeriod_dvd_card_mul_relPeriod`,
  `Dynamics.minimalPeriod_div_relPeriod_eq_one_or_prime`
- Theorem: `Dynamics.periodic_seqPeriod`,
  `Dynamics.seqPeriod_dvd_of_periodic`, `Dynamics.seqPeriod_comp_injective`,
  `Dynamics.seqPeriod_invariant_observable_dvd_relPeriod`,
  `Dynamics.seqPeriod_equivariant_observable_dvd`,
  `Dynamics.finset_lcm_seqPeriod_eq_minimalPeriod`, `Dynamics.seqPeriod_coord_perm_invariant`
- Proposition:
  `Dynamics.sum_range_cyclic_shift_eq_const`, `Dynamics.sum_range_cyclic_shift_eq_mul`
- Proposition: `Dynamics.relPeriod_zmod6_witness`,
  `Dynamics.mulAction_period_eq_orderOf_zmod6_witness`,
  `Dynamics.mulAction_period_lt_orderOf_zmod6_witness`
-/

@[expose] public section

namespace Dynamics

section OrbitPoint

variable {X : Type*}

/-- Integer-indexed evaluation along the forward orbit of $x$ under $F : X \to X$, reducing
$k \in \mathbb{Z}$ modulo `Function.minimalPeriod F x` via `Int.natMod`. For periodic points $x$,
this extends `(F^[n] x)` consistently to all $k \in \mathbb{Z}$. -/
noncomputable def orbitPoint (F : X → X) (x : X) (k : ℤ) : X :=
  F^[k.natMod (Function.minimalPeriod F x)] x

/-- Definitional unfolding of `Dynamics.orbitPoint`. -/
lemma orbitPoint_def (F : X → X) (x : X) (k : ℤ) :
    orbitPoint F x k = F^[k.natMod (Function.minimalPeriod F x)] x :=
  rfl

/-- Evaluating `Dynamics.orbitPoint` at $0$ returns the basepoint $x$. -/
@[simp, grind =]
lemma orbitPoint_zero (F : X → X) (x : X) : orbitPoint F x 0 = x := by
  simp [orbitPoint_def, Int.natMod]

/-- For any $x : X$ and natural number $n : \mathbb{N}$, `Dynamics.orbitPoint F x n` agrees with
the forward iterate `F^[n] x`. -/
lemma orbitPoint_natCast (F : X → X) (x : X) (n : ℕ) :
    orbitPoint F x n = F^[n] x := by
  have hmod : ((n : ℤ).natMod (Function.minimalPeriod F x)) = n % Function.minimalPeriod F x := by
    rw [Int.natMod, ← Int.natCast_emod]
    exact Int.toNat_natCast (n % Function.minimalPeriod F x)
  rw [orbitPoint_def, hmod, Function.iterate_mod_minimalPeriod_eq]

private lemma orbitPoint_add_nat {F : X → X} {x : X} (hx : x ∈ Function.periodicPts F)
    (k : ℤ) (n : ℕ) : orbitPoint F x (k + n) = F^[n] (orbitPoint F x k) := by
  have hp : 0 < Function.minimalPeriod F x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hpz : (Function.minimalPeriod F x : ℤ) ≠ 0 := by omega
  have hnat_k : (k.natMod (Function.minimalPeriod F x) : ℤ) =
      k % (Function.minimalPeriod F x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg k hpz)
  have hnat_kn : ((k + n).natMod (Function.minimalPeriod F x) : ℤ) =
      (k + n) % (Function.minimalPeriod F x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg (k + n) hpz)
  have hmod : ((k + n).natMod (Function.minimalPeriod F x)) ≡
      k.natMod (Function.minimalPeriod F x) + n [MOD Function.minimalPeriod F x] := by
    rw [Nat.ModEq, ← Int.natCast_inj]
    push_cast
    rw [hnat_k, hnat_kn]
    simp [Int.emod_emod_of_dvd _ (dvd_refl _), Int.add_emod]
  rw [orbitPoint_def, orbitPoint_def, ← Function.iterate_add_apply, add_comm n]
  rw [← Function.iterate_mod_minimalPeriod_eq (n := (k + n).natMod (Function.minimalPeriod F x)),
    ← Function.iterate_mod_minimalPeriod_eq (n := k.natMod (Function.minimalPeriod F x) + n),
    hmod]

/-- Advancing the integer index of `Dynamics.orbitPoint` by $1$ applies $F$. -/
lemma orbitPoint_add_one {F : X → X} {x : X} (hx : x ∈ Function.periodicPts F) (k : ℤ) :
    orbitPoint F x (k + 1) = F (orbitPoint F x k) := by
  simpa using orbitPoint_add_nat hx k 1

/-- Additive shift law for `Dynamics.orbitPoint`: for every $k_1, k_2 \in \mathbb{Z}$,
`orbitPoint F x (k₁ + k₂) = orbitPoint F (orbitPoint F x k₁) k₂`. -/
lemma orbitPoint_add {F : X → X} {x : X} (hx : x ∈ Function.periodicPts F) (k₁ k₂ : ℤ) :
    orbitPoint F x (k₁ + k₂) = orbitPoint F (orbitPoint F x k₁) k₂ := by
  have hp : 0 < Function.minimalPeriod F x := Function.minimalPeriod_pos_of_mem_periodicPts hx
  have hpz : (Function.minimalPeriod F x : ℤ) ≠ 0 := by omega
  have hper_k1 : Function.minimalPeriod F (orbitPoint F x k₁) = Function.minimalPeriod F x := by
    rw [orbitPoint_def]
    exact Function.minimalPeriod_apply_iterate hx _
  have hnat_k1 : (k₁.natMod (Function.minimalPeriod F x) : ℤ) =
      k₁ % (Function.minimalPeriod F x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpz)
  have hnat_k2 : (k₂.natMod (Function.minimalPeriod F x) : ℤ) =
      k₂ % (Function.minimalPeriod F x : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hpz)
  have hmod_eq : ((k₁ + k₂).natMod (Function.minimalPeriod F x) : ℤ) =
      ((k₁.natMod (Function.minimalPeriod F x) + k₂.natMod (Function.minimalPeriod F x) : ℕ) : ℤ) %
        (Function.minimalPeriod F x : ℤ) := by
    rw [Int.natMod, Int.toNat_of_nonneg (Int.emod_nonneg _ hpz)]
    push_cast
    rw [hnat_k1, hnat_k2, Int.emod_add_emod, Int.add_emod_emod]
  have hnat_eq : (k₁ + k₂).natMod (Function.minimalPeriod F x) =
      (k₁.natMod (Function.minimalPeriod F x) + k₂.natMod (Function.minimalPeriod F x)) %
        Function.minimalPeriod F x := by
    rw [← Int.natCast_inj, hmod_eq, ← Int.natCast_emod]
  rw [orbitPoint_def, hnat_eq, Function.iterate_mod_minimalPeriod_eq, add_comm,
    Function.iterate_add_apply]
  conv_rhs => rw [orbitPoint_def, hper_k1, orbitPoint_def]

/-- Equivariance of `Dynamics.orbitPoint` under a group action commuting with $F$. -/
lemma orbitPoint_smul {Γ : Type*} [Group Γ] [MulAction Γ X] {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) (g : Γ) (x : X) (k : ℤ) :
    orbitPoint F (g • x) k = g • orbitPoint F x k := by
  have hcomm : ∀ (n : ℕ) (y : X), F^[n] (g • y) = g • F^[n] y := fun n y ↦ by
    induction n with
    | zero => rfl
    | succ n ih => simp only [Function.iterate_succ_apply', ih, hF]
  have hper : Function.minimalPeriod F (g • x) = Function.minimalPeriod F x := by
    rw [Function.minimalPeriod_eq_minimalPeriod_iff]
    intro n
    simp only [Function.IsPeriodicPt, Function.IsFixedPt, hcomm]
    exact (MulAction.bijective g).1.eq_iff
  rw [orbitPoint_def, orbitPoint_def, hper, hcomm]

end OrbitPoint

section RelativePeriod

variable {X : Type*}

/-- The relative period of $x \in X$ under $F : X \to X$ modulo a subgroup $H \le \Gamma$, defined
as the least positive integer $k > 0$ such that $F^{[k]}(x) \in H \cdot x$ (or $0$ if no such $k$
exists). -/
noncomputable def subgroupRelPeriod (Γ : Type*) [Group Γ] [MulAction Γ X]
    (F : X → X) (H : Subgroup Γ) (x : X) : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ h ∈ H, F^[k] x = h • x}

/-- Definitional unfolding of `Dynamics.subgroupRelPeriod`. -/
lemma relPeriod_def (Γ : Type*) [Group Γ] [MulAction Γ X]
    (F : X → X) (H : Subgroup Γ) (x : X) :
    subgroupRelPeriod Γ F H x = sInf {k : ℕ | 0 < k ∧ ∃ h ∈ H, F^[k] x = h • x} :=
  rfl

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

private lemma iterate_smul_comm {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (n : ℕ) (g : Γ) (y : X) : F^[n] (g • y) = g • F^[n] y := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Function.iterate_succ_apply', ih, hF]

/-- For a periodic point $x \in \mathrm{periodicPts}\, F$, the relative period
`Dynamics.subgroupRelPeriod`
modulo any subgroup $H \le \Gamma$ is strictly positive. -/
lemma relPeriod_pos_of_mem_periodicPts {F : X → X} (H : Subgroup Γ) {x : X}
    (hx : x ∈ Function.periodicPts F) : 0 < subgroupRelPeriod Γ F H x := by
  have hne : {k : ℕ | 0 < k ∧ ∃ h ∈ H, F^[k] x = h • x}.Nonempty := by
    refine ⟨Function.minimalPeriod F x, Function.minimalPeriod_pos_of_mem_periodicPts hx,
      1, H.one_mem, ?_⟩
    rw [Function.iterate_minimalPeriod, one_smul]
  have hmem := Nat.sInf_mem hne
  exact hmem.1

/-- Whenever `0 < subgroupRelPeriod Γ F H x`, there exists $h \in H$ such that
$F^{[\mathrm{subgroupRelPeriod}\,\Gamma\,F\,H\,x]}(x) = h \cdot x$. -/
lemma exists_mem_iterate_relPeriod_eq_smul {F : X → X} {H : Subgroup Γ} {x : X}
    (hpos : 0 < subgroupRelPeriod Γ F H x) :
    ∃ h ∈ H, F^[subgroupRelPeriod Γ F H x] x = h • x := by
  have hne : {k : ℕ | 0 < k ∧ ∃ h ∈ H, F^[k] x = h • x}.Nonempty :=
    Nat.nonempty_of_pos_sInf hpos
  exact (Nat.sInf_mem hne).2

/-- If $0 < k$ and $F^{[k]}(x) = h \cdot x$ for some $h \in H$, then
`subgroupRelPeriod Γ F H x ≤ k`. -/
lemma relPeriod_le_of_iterate_eq_smul {F : X → X} {H : Subgroup Γ} {x : X}
    {k : ℕ} (hk : 0 < k) {h : Γ} (hh : h ∈ H) (heq : F^[k] x = h • x) :
    subgroupRelPeriod Γ F H x ≤ k :=
  Nat.sInf_le ⟨hk, h, hh, heq⟩

/-- Modulo the trivial subgroup $\bot \le \Gamma$, the relative period `Dynamics.subgroupRelPeriod`
coincides with `Function.minimalPeriod`. -/
@[simp, grind =]
lemma relPeriod_bot (F : X → X) (x : X) :
    subgroupRelPeriod Γ F ⊥ x = Function.minimalPeriod F x := by
  rw [relPeriod_def, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Subgroup.mem_bot, exists_eq_left, one_smul,
    Function.IsPeriodicPt, Function.IsFixedPt]

/-- For a periodic point $x$, `subgroupRelPeriod Γ F H x ≤ Function.minimalPeriod F x`. -/
lemma relPeriod_le_minimalPeriod {F : X → X} (H : Subgroup Γ) {x : X}
    (hx : x ∈ Function.periodicPts F) :
    subgroupRelPeriod Γ F H x ≤ Function.minimalPeriod F x :=
  relPeriod_le_of_iterate_eq_smul (Function.minimalPeriod_pos_of_mem_periodicPts hx)
    H.one_mem (by rw [Function.iterate_minimalPeriod, one_smul])

/-- The relative period subgroup of $x \in \mathrm{periodicPts}\, F$ modulo $H \le \Gamma$ for a
$\Gamma$-equivariant map $F : X \to X$, consisting of all $k \in \mathbb{Z}$ such that
`orbitPoint F x k ∈ H • x`. -/
noncomputable def relPeriodSubgroup {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) : AddSubgroup ℤ where
  carrier := {k : ℤ | ∃ h ∈ H, orbitPoint F x k = h • x}
  add_mem' := by
    rintro k₁ k₂ ⟨h₁, hh₁, hk₁⟩ ⟨h₂, hh₂, hk₂⟩
    refine ⟨h₁ * h₂, H.mul_mem hh₁ hh₂, ?_⟩
    rw [orbitPoint_add hx k₁ k₂, hk₁, orbitPoint_smul hF h₁ x k₂, hk₂, mul_smul]
  zero_mem' := ⟨1, H.one_mem, by rw [orbitPoint_zero, one_smul]⟩
  neg_mem' := by
    rintro k ⟨h, hh, hk⟩
    refine ⟨h⁻¹, H.inv_mem hh, ?_⟩
    have h0 := orbitPoint_add hx k (-k)
    rw [add_neg_cancel, orbitPoint_zero, hk, orbitPoint_smul hF h x (-k)] at h0
    exact (inv_smul_eq_iff.mpr h0).symm

/-- Definitional unfolding of `Dynamics.relPeriodSubgroup`. -/
lemma relPeriodSubgroup_def {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) :
    (relPeriodSubgroup hF H hx : Set ℤ) = {k : ℤ | ∃ h ∈ H, orbitPoint F x k = h • x} :=
  rfl

/-- Characterization of membership in `Dynamics.relPeriodSubgroup`. -/
@[simp, grind =]
lemma mem_relPeriodSubgroup_iff {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) (k : ℤ) :
    k ∈ relPeriodSubgroup hF H hx ↔ ∃ h ∈ H, orbitPoint F x k = h • x :=
  Iff.rfl

/-- The minimal period of $x$ belongs to `Dynamics.relPeriodSubgroup`. -/
lemma minimalPeriod_mem_relPeriodSubgroup {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) :
    (Function.minimalPeriod F x : ℤ) ∈ relPeriodSubgroup hF H hx := by
  refine ⟨1, H.one_mem, ?_⟩
  rw [orbitPoint_natCast F x, Function.iterate_minimalPeriod, one_smul]

/-- The relative period subgroup `Dynamics.relPeriodSubgroup` is generated by the relative period:
`relPeriodSubgroup hF H hx = AddSubgroup.zmultiples (subgroupRelPeriod Γ F H x : ℤ)`. -/
theorem relPeriodSubgroup_eq_zmultiples {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) :
    relPeriodSubgroup hF H hx = AddSubgroup.zmultiples (subgroupRelPeriod Γ F H x : ℤ) := by
  set d := subgroupRelPeriod Γ F H x
  have hd_pos : 0 < d := relPeriod_pos_of_mem_periodicPts H hx
  have hd_mem : (d : ℤ) ∈ relPeriodSubgroup hF H hx := by
    obtain ⟨h, hh, heq⟩ := exists_mem_iterate_relPeriod_eq_smul hd_pos
    exact ⟨h, hh, by rw [orbitPoint_natCast F x, heq]⟩
  apply le_antisymm
  · intro k hk
    rw [Int.mem_zmultiples_iff]
    set r : ℤ := k % (d : ℤ)
    have hr_nonneg : 0 ≤ r := Int.emod_nonneg k (by omega)
    have hr_lt : r < (d : ℤ) := Int.emod_lt_of_pos k (by omega)
    have hr_mem : r ∈ relPeriodSubgroup hF H hx := by
      have hdiv : r = k - (k / (d : ℤ)) * (d : ℤ) := by
        have h := Int.emod_add_mul_ediv k (d : ℤ)
        rw [mul_comm (d : ℤ)] at h
        exact eq_sub_of_add_eq h
      rw [hdiv]
      exact (relPeriodSubgroup hF H hx).sub_mem hk
        (by simpa [zsmul_eq_mul] using (relPeriodSubgroup hF H hx).zsmul_mem hd_mem (k / (d : ℤ)))
    lift r to ℕ using hr_nonneg with r₀ hr₀
    have hr₀_eq : r₀ = 0 := by
      by_contra hne
      have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero hne
      obtain ⟨h, hh, heq⟩ := hr_mem
      rw [orbitPoint_natCast F x] at heq
      have hle : d ≤ r₀ := relPeriod_le_of_iterate_eq_smul hr₀_pos hh heq
      omega
    have hmod_zero : k % (d : ℤ) = 0 := by
      change r = 0
      rw [← hr₀, hr₀_eq, Nat.cast_zero]
    exact ⟨k / (d : ℤ), (Int.mul_ediv_cancel_of_emod_eq_zero hmod_zero).symm⟩
  · rw [AddSubgroup.zmultiples_le]
    exact hd_mem

/-- For any periodic point $x$ and $\Gamma$-equivariant map $F$, the relative period divides
`Function.minimalPeriod F x`. -/
theorem relPeriod_dvd_minimalPeriod {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) :
    subgroupRelPeriod Γ F H x ∣ Function.minimalPeriod F x := by
  have hmem : (Function.minimalPeriod F x : ℤ) ∈ relPeriodSubgroup hF H hx :=
    minimalPeriod_mem_relPeriodSubgroup hF H hx
  rw [relPeriodSubgroup_eq_zmultiples hF H hx, Int.mem_zmultiples_iff] at hmem
  exact Int.natCast_dvd_natCast.mp hmem

/-- Monotonicity of `Dynamics.subgroupRelPeriod` under subgroup inclusion: if $H_1 \le H_2$, then
`subgroupRelPeriod Γ F H₂ x ∣ subgroupRelPeriod Γ F H₁ x`. -/
theorem relPeriod_dvd_of_le {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    {H₁ H₂ : Subgroup Γ} (hle : H₁ ≤ H₂) {x : X} (hx : x ∈ Function.periodicPts F) :
    subgroupRelPeriod Γ F H₂ x ∣ subgroupRelPeriod Γ F H₁ x := by
  have hsub : relPeriodSubgroup hF H₁ hx ≤ relPeriodSubgroup hF H₂ hx := by
    rintro k ⟨h, hh, heq⟩
    exact ⟨h, hle hh, heq⟩
  rw [relPeriodSubgroup_eq_zmultiples hF H₁ hx, relPeriodSubgroup_eq_zmultiples hF H₂ hx] at hsub
  have hmem : (subgroupRelPeriod Γ F H₁ x : ℤ) ∈
      AddSubgroup.zmultiples (subgroupRelPeriod Γ F H₂ x : ℤ) :=
    hsub (AddSubgroup.mem_zmultiples _)
  exact Int.natCast_dvd_natCast.mp (Int.mem_zmultiples_iff.mp hmem)

private lemma iterate_cancel_of_mem_periodicPts {F : X → X} {t : ℕ} {u v : X}
    (hu : u ∈ Function.periodicPts F) (hv : v ∈ Function.periodicPts F)
    (huv : F^[t] u = F^[t] v) : u = v := by
  induction t generalizing u v with
  | zero => exact huv
  | succ n ih =>
    obtain ⟨r₁, hr₁, hpu⟩ := hu
    obtain ⟨r₂, hr₂, hpv⟩ := hv
    have h1 : F^[n] (F u) = F^[n] (F v) := by
      simpa only [Function.iterate_succ_apply] using huv
    have hfu_fv : F u = F v := ih ⟨r₁, hr₁, hpu.apply⟩ ⟨r₂, hr₂, hpv.apply⟩ h1
    exact hpu.eq_of_apply_eq hpv hr₁ hr₂ hfu_fv

/-- Orbit-point invariance of `Dynamics.subgroupRelPeriod`: for $x \in \mathrm{periodicPts}\, F$ and
$\Gamma$-equivariant $F$, `subgroupRelPeriod Γ F H (F^[t] x) = subgroupRelPeriod Γ F H x` for every
$t : \mathbb{N}$. -/
theorem relPeriod_iterate {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F) (t : ℕ) :
    subgroupRelPeriod Γ F H (F^[t] x) = subgroupRelPeriod Γ F H x := by
  have heq_sub : ∀ k : ℕ, (∃ h ∈ H, F^[k] (F^[t] x) = h • F^[t] x) ↔
      ∃ h ∈ H, F^[k] x = h • x := by
    intro k
    constructor
    · rintro ⟨h, hh, hk⟩
      refine ⟨h, hh, ?_⟩
      have hcomm : F^[t] (F^[k] x) = F^[t] (h • x) := by
        rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hk,
          iterate_smul_comm hF]
      have hper_k : F^[k] x ∈ Function.periodicPts F := by
        obtain ⟨m, hm, hper⟩ := hx
        exact ⟨m, hm, hper.apply_iterate k⟩
      have hper_h : h • x ∈ Function.periodicPts F := by
        obtain ⟨m, hm, hper⟩ := hx
        refine ⟨m, hm, ?_⟩
        rw [Function.IsPeriodicPt, Function.IsFixedPt, iterate_smul_comm hF, hper.eq]
      exact iterate_cancel_of_mem_periodicPts hper_k hper_h hcomm
    · rintro ⟨h, hh, hk⟩
      refine ⟨h, hh, ?_⟩
      rw [← Function.iterate_add_apply, add_comm, Function.iterate_add_apply, hk,
        iterate_smul_comm hF]
  rw [relPeriod_def, relPeriod_def]
  congr 1
  ext k
  exact and_congr_right fun _ ↦ heq_sub k

end RelativePeriod

section QuotientMap

variable {X : Type*}

/-- The induced map on the $\Gamma$-orbit quotient `MulAction.orbitRel.Quotient Γ X` induced by a
$\Gamma$-equivariant self-map $F : X \to X$. -/
def quotientMap (Γ : Type*) [Group Γ] [MulAction Γ X] {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) :
    MulAction.orbitRel.Quotient Γ X → MulAction.orbitRel.Quotient Γ X :=
  Quotient.map' (s₁ := MulAction.orbitRel Γ X) (s₂ := MulAction.orbitRel Γ X) F
    fun _ _ h ↦ by
      obtain ⟨g, hg⟩ := h
      exact ⟨g, by rw [← hg, hF]⟩

variable {Γ : Type*} [Group Γ] [MulAction Γ X]

/-- Definitional unfolding of `Dynamics.quotientMap`. -/
lemma quotientMap_def {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) :
    quotientMap Γ hF =
      Quotient.map' (s₁ := MulAction.orbitRel Γ X) (s₂ := MulAction.orbitRel Γ X) F
        fun _ _ h ↦ by
          obtain ⟨g, hg⟩ := h
          exact ⟨g, by rw [← hg, hF]⟩ :=
  rfl

/-- Evaluation of `Dynamics.quotientMap` on a quotient class `⟦x⟧`. -/
@[simp, grind =]
lemma quotientMap_mk {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) (x : X) :
    quotientMap Γ hF (Quotient.mk'' x) = Quotient.mk'' (F x) :=
  rfl

private lemma quotientMap_iterate_mk {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) (k : ℕ) (x : X) :
    (quotientMap Γ hF)^[k] (Quotient.mk'' x) = Quotient.mk'' (F^[k] x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, quotientMap_mk, Function.iterate_succ_apply']

/-- The full-group relative period `subgroupRelPeriod Γ F ⊤ x` coincides with
`Function.minimalPeriod` of
the induced quotient map `Dynamics.quotientMap` at `⟦x⟧`. -/
theorem relPeriod_top_eq_minimalPeriod_quotient {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y) (x : X) :
    subgroupRelPeriod Γ F ⊤ x =
      Function.minimalPeriod (quotientMap Γ hF) (⟦x⟧ : MulAction.orbitRel.Quotient Γ X) := by
  rw [relPeriod_def, Function.minimalPeriod_eq_sInf_n_pos_IsPeriodicPt]
  congr 1
  ext k
  simp only [Set.mem_ofPred_eq, Subgroup.mem_top, true_and, Function.IsPeriodicPt,
    Function.IsFixedPt]
  change (0 < k ∧ ∃ h : Γ, F^[k] x = h • x) ↔
    0 < k ∧ (quotientMap Γ hF)^[k] (Quotient.mk'' x) = Quotient.mk'' x
  refine and_congr_right fun _ ↦ ?_
  rw [quotientMap_iterate_mk, Quotient.eq'']
  exact ⟨fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩, fun ⟨h, hh⟩ ↦ ⟨h, hh.symm⟩⟩

end QuotientMap

section Factorization

variable {Γ : Type*} [Group Γ] {X : Type*} [MulAction Γ X]

/-- Power-iterate identity for relative periods: if $F$ is $\Gamma$-equivariant and
$F^{[T_H(x)]}(x) = h \cdot x$, then $F^{[k \cdot T_H(x)]}(x) = h^k \cdot x$ for
$k : \mathbb{N}$. -/
theorem iterate_mul_relPeriod {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) (x : X) {h : Γ} (hh : F^[subgroupRelPeriod Γ F H x] x = h • x) (k : ℕ) :
    F^[k * subgroupRelPeriod Γ F H x] x = h ^ k • x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_mul, Function.iterate_add_apply, hh, iterate_smul_comm hF, ih, pow_succ',
      mul_smul]

/-- Relative periodic orbit factorization: for a periodic point $x$ under a $\Gamma$-equivariant map
$F$ and any $h \in \Gamma$ witnessing $F^{[T_H(x)]}(x) = h \cdot x$,
`Function.minimalPeriod F x = subgroupRelPeriod Γ F H x * MulAction.period h x`. -/
theorem minimalPeriod_eq_relPeriod_mul_period {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {x : X} (hx : x ∈ Function.periodicPts F)
    {h : Γ} (heq : F^[subgroupRelPeriod Γ F H x] x = h • x) :
    Function.minimalPeriod F x = subgroupRelPeriod Γ F H x * MulAction.period h x := by
  have hdvd : subgroupRelPeriod Γ F H x ∣ Function.minimalPeriod F x :=
    relPeriod_dvd_minimalPeriod hF H hx
  obtain ⟨m, hm⟩ := hdvd
  have hper_m : h ^ m • x = x := by
    rw [← iterate_mul_relPeriod hF H x heq m, mul_comm, ← hm, Function.iterate_minimalPeriod]
  have hm_pos : 0 < m := by
    have hp : 0 < Function.minimalPeriod F x := Function.minimalPeriod_pos_of_mem_periodicPts hx
    rcases m with _ | m
    · simp at hm; omega
    · exact Nat.succ_pos m
  have hper_dvd_m : MulAction.period h x ∣ m := MulAction.pow_smul_eq_iff_period_dvd.mp hper_m
  have hp_dvd : Function.minimalPeriod F x ∣ subgroupRelPeriod Γ F H x * MulAction.period h x := by
    rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt,
      mul_comm, iterate_mul_relPeriod hF H x heq, MulAction.pow_period_smul]
  have hm_eq : m = MulAction.period h x := by
    apply Nat.dvd_antisymm _ hper_dvd_m
    have hmul_dvd :
        subgroupRelPeriod Γ F H x * m ∣ subgroupRelPeriod Γ F H x * MulAction.period h x := by
      rwa [← hm]
    exact Nat.dvd_of_mul_dvd_mul_left (relPeriod_pos_of_mem_periodicPts H hx) hmul_dvd
  rw [hm, hm_eq]

/-- The action period `MulAction.period h x` divides `orderOf h`. -/
lemma mulAction_period_dvd_orderOf (h : Γ) (x : X) :
    MulAction.period h x ∣ orderOf h :=
  MulAction.period_dvd_orderOf h x

/-- When the cyclic subgroup generated by $h$ is disjoint from the stabilizer of $x$, the action
period `MulAction.period h x` equals `orderOf h`. -/
theorem mulAction_period_eq_orderOf_of_disjoint_stabilizer {h : Γ} {x : X}
    (hdisj : Disjoint (Subgroup.zpowers h) (MulAction.stabilizer Γ x)) :
    MulAction.period h x = orderOf h := by
  apply Nat.dvd_antisymm (MulAction.period_dvd_orderOf h x)
  rw [orderOf_dvd_iff_pow_eq_one]
  have hmem : h ^ MulAction.period h x ∈ Subgroup.zpowers h ⊓ MulAction.stabilizer Γ x :=
    ⟨(Subgroup.zpowers h).pow_mem (Subgroup.mem_zpowers h) (MulAction.period h x),
      MulAction.pow_period_smul h x⟩
  rw [hdisj.eq_bot, Subgroup.mem_bot] at hmem
  exact hmem

/-- When the stabilizer of $x$ is trivial (`MulAction.stabilizer Γ x = ⊥`), `MulAction.period h x`
equals `orderOf h`. -/
theorem mulAction_period_eq_orderOf_of_stabilizer_eq_bot (h : Γ) {x : X}
    (hstab : MulAction.stabilizer Γ x = ⊥) :
    MulAction.period h x = orderOf h :=
  mulAction_period_eq_orderOf_of_disjoint_stabilizer (by rw [hstab]; exact disjoint_bot_right)

/-- Finite-subgroup divisibility: if $H \le \Gamma$ has cardinality $p$, then for any periodic point
$x$ under a $\Gamma$-equivariant map $F$,
`Function.minimalPeriod F x ∣ p * subgroupRelPeriod Γ F H x`. -/
theorem minimalPeriod_dvd_card_mul_relPeriod {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {p : ℕ} (hcard : Nat.card H = p)
    {x : X} (hx : x ∈ Function.periodicPts F) :
    Function.minimalPeriod F x ∣ p * subgroupRelPeriod Γ F H x := by
  obtain ⟨h, hh, heq⟩ := exists_mem_iterate_relPeriod_eq_smul
    (relPeriod_pos_of_mem_periodicPts H hx)
  rw [minimalPeriod_eq_relPeriod_mul_period hF H hx heq, mul_comm p]
  refine mul_dvd_mul_left _ ?_
  have hord : orderOf h ∣ Nat.card H := H.orderOf_dvd_natCard hh
  rw [hcard] at hord
  exact (MulAction.period_dvd_orderOf h x).trans hord

/-- Prime-order subgroup dichotomy: if $H \le \Gamma$ has prime cardinality $p$, then for any
periodic point $x$ under a $\Gamma$-equivariant map $F$, the multiplicity
`Function.minimalPeriod F x / subgroupRelPeriod Γ F H x` is either $1$ or $p$. -/
theorem minimalPeriod_div_relPeriod_eq_one_or_prime {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) {p : ℕ} [hp : Fact p.Prime] (hcard : Nat.card H = p)
    {x : X} (hx : x ∈ Function.periodicPts F) :
    Function.minimalPeriod F x / subgroupRelPeriod Γ F H x = 1 ∨
      Function.minimalPeriod F x / subgroupRelPeriod Γ F H x = p := by
  have hdvd_min : subgroupRelPeriod Γ F H x ∣ Function.minimalPeriod F x :=
    relPeriod_dvd_minimalPeriod hF H hx
  have hdvd_p : Function.minimalPeriod F x ∣ p * subgroupRelPeriod Γ F H x :=
    minimalPeriod_dvd_card_mul_relPeriod hF H hcard hx
  have hrel_pos : 0 < subgroupRelPeriod Γ F H x := relPeriod_pos_of_mem_periodicPts H hx
  have hm_dvd_p : Function.minimalPeriod F x / subgroupRelPeriod Γ F H x ∣ p := by
    apply Nat.dvd_of_mul_dvd_mul_right hrel_pos
    rwa [Nat.div_mul_cancel hdvd_min]
  exact (Nat.dvd_prime hp.out).mp hm_dvd_p

end Factorization

section SequencePeriod

/-- The minimal positive period of a sequence $f : \mathbb{N} \to Y$, defined as
`sInf {p : ℕ | 0 < p ∧ Function.Periodic f p}` (and $0$ when $f$ admits no positive period). -/
noncomputable def seqPeriod {Y : Type*} (f : ℕ → Y) : ℕ :=
  sInf {p : ℕ | 0 < p ∧ Function.Periodic f p}

/-- Definitional unfolding of `Dynamics.seqPeriod`. -/
lemma seqPeriod_def {Y : Type*} (f : ℕ → Y) :
    seqPeriod f = sInf {p : ℕ | 0 < p ∧ Function.Periodic f p} :=
  rfl

/-- Every sequence $f : \mathbb{N} \to Y$ is periodic with period `Dynamics.seqPeriod f`
(vacuously at $0$ when aperiodic). -/
lemma periodic_seqPeriod {Y : Type*} (f : ℕ → Y) :
    Function.Periodic f (seqPeriod f) := by
  by_cases hne : {p : ℕ | 0 < p ∧ Function.Periodic f p}.Nonempty
  · exact (Nat.sInf_mem hne).2
  · rw [seqPeriod_def, Set.not_nonempty_iff_eq_empty.mp hne, Nat.sInf_empty]
    exact Function.periodic_with_period_zero f

/-- If $f : \mathbb{N} \to Y$ is periodic with period $n : \mathbb{N}$, then
`seqPeriod f ∣ n`. -/
lemma seqPeriod_dvd_of_periodic {Y : Type*} {f : ℕ → Y} {n : ℕ}
    (hper : Function.Periodic f n) : seqPeriod f ∣ n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact dvd_zero _
  · have hne : {p : ℕ | 0 < p ∧ Function.Periodic f p}.Nonempty := ⟨n, hn, hper⟩
    have hpos : 0 < seqPeriod f := (Nat.sInf_mem hne).1
    refine Nat.dvd_of_mod_eq_zero ?_
    by_contra hmod
    have hmod_pos : 0 < n % seqPeriod f := Nat.pos_of_ne_zero hmod
    have hmod_per : Function.Periodic f (n % seqPeriod f) := fun k ↦ by
      have hmul := (periodic_seqPeriod f).nat_mul (n / seqPeriod f) (k + n % seqPeriod f)
      simp only [Nat.cast_id] at hmul
      have hadd : k + n % seqPeriod f + n / seqPeriod f * seqPeriod f = k + n := by
        calc k + n % seqPeriod f + n / seqPeriod f * seqPeriod f
            = k + (seqPeriod f * (n / seqPeriod f) + n % seqPeriod f) := by ring
          _ = k + n := by rw [Nat.div_add_mod]
      rw [hadd, hper k] at hmul
      exact hmul.symm
    have hle : seqPeriod f ≤ n % seqPeriod f := Nat.sInf_le ⟨hmod_pos, hmod_per⟩
    exact hle.not_gt (Nat.mod_lt n hpos)

/-- Post-composing a sequence $f : \mathbb{N} \to Y$ with an injective map $g : Y \to Z$ preserves
`Dynamics.seqPeriod`. -/
@[simp]
lemma seqPeriod_comp_injective {Y Z : Type*} (f : ℕ → Y) {g : Y → Z}
    (hg : Function.Injective g) : seqPeriod (g ∘ f) = seqPeriod f := by
  rw [seqPeriod_def, seqPeriod_def]
  congr 1
  ext p
  refine and_congr_right fun _ ↦ ?_
  simp only [Function.Periodic, Function.comp_apply, hg.eq_iff]

/-- If $\psi : X \to Y$ is $H$-invariant (`∀ h ∈ H, ∀ y, ψ (h • y) = ψ y`) and $F : X \to X$ is
$\Gamma$-equivariant, then for any $x \in \mathrm{periodicPts}\, F$, the observable sequence
$t \mapsto \psi(F^{[t]}(x))$ has period dividing `subgroupRelPeriod Γ F H x`. -/
theorem seqPeriod_invariant_observable_dvd_relPeriod {Γ : Type*} [Group Γ] {X Y : Type*}
    [MulAction Γ X] {F : X → X} (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) (ψ : X → Y) (hψ : ∀ h ∈ H, ∀ y : X, ψ (h • y) = ψ y)
    {x : X} (hx : x ∈ Function.periodicPts F) :
    seqPeriod (fun t ↦ ψ (F^[t] x)) ∣ subgroupRelPeriod Γ F H x := by
  obtain ⟨h, hh, heq⟩ := exists_mem_iterate_relPeriod_eq_smul
    (relPeriod_pos_of_mem_periodicPts H hx)
  refine seqPeriod_dvd_of_periodic fun t ↦ ?_
  rw [Function.iterate_add_apply, heq, iterate_smul_comm hF]
  exact hψ h hh (F^[t] x)

/-- If $\psi : X \to Y$ is $H$-equivariant into a space $Y$ equipped with an $H$-action of finite
exponent $d$ (`∀ (h : H) (y : Y), h ^ d • y = y`), and $F$ is $\Gamma$-equivariant, then for
any $x \in \mathrm{periodicPts}\, F$,
`seqPeriod (fun t ↦ ψ (F^[t] x)) ∣ d * subgroupRelPeriod Γ F H x`. -/
theorem seqPeriod_equivariant_observable_dvd {Γ : Type*} [Group Γ] {X Y : Type*}
    [MulAction Γ X] {F : X → X}
    (hF : ∀ (g : Γ) (y : X), F (g • y) = g • F y)
    (H : Subgroup Γ) [MulAction H Y] (ψ : X → Y)
    (hψ : ∀ (h : H) (y : X), ψ ((h : Γ) • y) = h • ψ y)
    {d : ℕ} (hd : ∀ (h : H) (y : Y), h ^ d • y = y)
    {x : X} (hx : x ∈ Function.periodicPts F) :
    seqPeriod (fun t ↦ ψ (F^[t] x)) ∣ d * subgroupRelPeriod Γ F H x := by
  obtain ⟨h, hh, heq⟩ := exists_mem_iterate_relPeriod_eq_smul
    (relPeriod_pos_of_mem_periodicPts H hx)
  refine seqPeriod_dvd_of_periodic fun t ↦ ?_
  rw [Function.iterate_add_apply, iterate_mul_relPeriod hF H x heq d, iterate_smul_comm hF]
  let h₀ : H := ⟨h, hh⟩
  change ψ ((h₀ ^ d : H).val • F^[t] x) = ψ (F^[t] x)
  rw [hψ (h₀ ^ d) (F^[t] x), hd h₀]

/-- For a configuration $x : I \to S$ under $F : (I \to S) \to (I \to S)$ over a finite
index type $I$, the least common multiple of the coordinate sequence periods
`seqPeriod (fun t ↦ (F^[t] x) i)` equals `Function.minimalPeriod F x`. -/
theorem finset_lcm_seqPeriod_eq_minimalPeriod {I S : Type*} [Fintype I]
    (F : (I → S) → (I → S)) (x : I → S) :
    Finset.univ.lcm (fun i ↦ seqPeriod (fun t ↦ (F^[t] x) i)) = Function.minimalPeriod F x := by
  apply Nat.dvd_antisymm
  · refine Finset.lcm_dvd fun i _ ↦ ?_
    refine seqPeriod_dvd_of_periodic fun t ↦ ?_
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
  · rw [← Function.isPeriodicPt_iff_minimalPeriod_dvd, Function.IsPeriodicPt, Function.IsFixedPt]
    ext i
    set L := Finset.univ.lcm (fun j ↦ seqPeriod (fun t ↦ (F^[t] x) j))
    have hdvd : seqPeriod (fun t ↦ (F^[t] x) i) ∣ L := Finset.dvd_lcm (Finset.mem_univ i)
    obtain ⟨k, hk⟩ := hdvd
    have hper : Function.Periodic (fun t ↦ (F^[t] x) i) L := by
      rw [hk, mul_comm]
      have h0 := (periodic_seqPeriod (fun t ↦ (F^[t] x) i)).nat_mul k
      simpa only [Nat.cast_id] using h0
    simpa only [zero_add, Function.iterate_zero_apply] using hper 0

/-- Drift-permutation invariance of coordinate periods: if
`(F^[t + T₀] x) i = σ ((F^[t] x) (π⁻¹ i))` for all $t : \mathbb{N}$ and $i : I$ with
$\sigma : \mathrm{Perm}\, S$ and $\pi : \mathrm{Perm}\, I$, and $x \in \mathrm{periodicPts}\, F$,
then the coordinate sequence period at $\pi^{-1}(i)$ equals that at $i$. -/
theorem seqPeriod_coord_perm_invariant {I S : Type*}
    {F : (I → S) → (I → S)} {x : I → S} (hx : x ∈ Function.periodicPts F)
    (T₀ : ℕ) (σ : Equiv.Perm S) (π : Equiv.Perm I)
    (hdrift : ∀ (t : ℕ) (i : I), (F^[t + T₀] x) i = σ ((F^[t] x) (π⁻¹ i))) (i : I) :
    seqPeriod (fun t ↦ (F^[t] x) (π⁻¹ i)) = seqPeriod (fun t ↦ (F^[t] x) i) := by
  have hcoord_per : ∀ j : I,
      Function.Periodic (fun t ↦ (F^[t] x) j) (Function.minimalPeriod F x) := by
    intro j t
    dsimp only
    rw [Function.iterate_add_apply, Function.iterate_minimalPeriod]
  apply Nat.dvd_antisymm
  · rw [← seqPeriod_comp_injective _ σ.injective]
    refine seqPeriod_dvd_of_periodic fun t ↦ ?_
    simp only [Function.comp_apply]
    rw [← hdrift t i, ← hdrift (t + seqPeriod (fun s ↦ (F^[s] x) i)) i]
    have hper_i := periodic_seqPeriod (fun s ↦ (F^[s] x) i) (t + T₀)
    have heq_idx : t + seqPeriod (fun s ↦ (F^[s] x) i) + T₀ =
        t + T₀ + seqPeriod (fun s ↦ (F^[s] x) i) := by omega
    rw [heq_idx]
    exact hper_i
  · refine seqPeriod_dvd_of_periodic fun t ↦ ?_
    have hper_sub : Function.Periodic (fun s ↦ (F^[s] x) (π⁻¹ i))
        (seqPeriod (fun s ↦ (F^[s] x) (π⁻¹ i))) :=
      periodic_seqPeriod _
    have hmin_pos : 0 < Function.minimalPeriod F x :=
      Function.minimalPeriod_pos_of_mem_periodicPts hx
    have hk_le : T₀ ≤ T₀ * Function.minimalPeriod F x := Nat.le_mul_of_pos_right T₀ hmin_pos
    set m : ℕ := T₀ * Function.minimalPeriod F x - T₀
    have hm_add : m + T₀ = T₀ * Function.minimalPeriod F x := Nat.sub_add_cancel hk_le
    have hshift : ∀ s : ℕ, (F^[s] x) i = σ ((F^[s + m] x) (π⁻¹ i)) := fun s ↦ by
      have hmul : Function.Periodic (fun u ↦ (F^[u] x) i) (T₀ * Function.minimalPeriod F x) := by
        simpa [mul_comm, Nat.cast_id] using (hcoord_per i).nat_mul T₀
      have hs0 := hmul s
      dsimp only at hs0
      rw [← hs0, ← hm_add, ← add_assoc, hdrift (s + m) i]
    rw [hshift (t + seqPeriod (fun s ↦ (F^[s] x) (π⁻¹ i))), hshift t]
    congr 1
    have heq_idx : t + seqPeriod (fun s ↦ (F^[s] x) (π⁻¹ i)) + m =
        t + m + seqPeriod (fun s ↦ (F^[s] x) (π⁻¹ i)) := by omega
    rw [heq_idx]
    exact hper_sub (t + m)

end SequencePeriod

section CyclicShiftAverage

/-- Cyclic-shift time-average constancy: if $n : \mathrm{ZMod}\,d \to \mathbb{N} \to \mathbb{N}$
with $[NeZero\,d]$ satisfies the cyclic shift law $n(c + 1, t + T_0) = n(c, t)$ and each component
$n(c, \cdot)$ is $(d \cdot T_0)$-periodic, then $\sum_{t < d T_0} n(c, t)$ is independent of $c$.
-/
theorem sum_range_cyclic_shift_eq_const {d : ℕ} [NeZero d] {T₀ : ℕ}
    (n : ZMod d → ℕ → ℕ)
    (hshift : ∀ (c : ZMod d) (t : ℕ), n (c + 1) (t + T₀) = n c t)
    (hper : ∀ c : ZMod d, Function.Periodic (n c) (d * T₀)) (c : ZMod d) :
    ∑ t ∈ Finset.range (d * T₀), n c t = ∑ t ∈ Finset.range (d * T₀), n 0 t := by
  have hstep : ∀ c' : ZMod d,
      ∑ t ∈ Finset.range (d * T₀), n (c' + 1) t = ∑ t ∈ Finset.range (d * T₀), n c' t := by
    intro c'
    have hshift_sum : ∑ t ∈ Finset.range (d * T₀), n (c' + 1) (t + T₀) =
        ∑ t ∈ Finset.range (d * T₀), n (c' + 1) t := by
      have hsplit : ∑ t ∈ Finset.range (T₀ + d * T₀), n (c' + 1) t =
          ∑ t ∈ Finset.range T₀, n (c' + 1) t +
            ∑ t ∈ Finset.range (d * T₀), n (c' + 1) (T₀ + t) := by
        simpa [add_comm] using Finset.sum_range_add (fun t ↦ n (c' + 1) t) T₀ (d * T₀)
      have hsplit2 : ∑ t ∈ Finset.range (d * T₀ + T₀), n (c' + 1) t =
          ∑ t ∈ Finset.range (d * T₀), n (c' + 1) t +
            ∑ t ∈ Finset.range T₀, n (c' + 1) (d * T₀ + t) :=
        Finset.sum_range_add (fun t ↦ n (c' + 1) t) (d * T₀) T₀
      have hper_eq : ∑ t ∈ Finset.range T₀, n (c' + 1) (d * T₀ + t) =
          ∑ t ∈ Finset.range T₀, n (c' + 1) t := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        have hp := hper (c' + 1) t
        rw [add_comm t (d * T₀)] at hp
        exact hp
      rw [hper_eq, add_comm (d * T₀) T₀, hsplit] at hsplit2
      have hcomm : ∑ t ∈ Finset.range (d * T₀), n (c' + 1) (T₀ + t) =
          ∑ t ∈ Finset.range (d * T₀), n (c' + 1) (t + T₀) := by
        refine Finset.sum_congr rfl fun t _ ↦ ?_
        rw [add_comm T₀ t]
      rw [← hcomm]
      omega
    calc ∑ t ∈ Finset.range (d * T₀), n (c' + 1) t
        = ∑ t ∈ Finset.range (d * T₀), n (c' + 1) (t + T₀) := hshift_sum.symm
      _ = ∑ t ∈ Finset.range (d * T₀), n c' t := by
          refine Finset.sum_congr rfl fun t _ ↦ hshift c' t
  have hnat : ∀ k : ℕ, ∑ t ∈ Finset.range (d * T₀), n (k : ZMod d) t =
      ∑ t ∈ Finset.range (d * T₀), n 0 t := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.cast_succ, hstep (k : ZMod d), ih]
  rw [← ZMod.natCast_zmod_val c]
  exact hnat c.val

/-- Cyclic-shift time-average balance: if $n : \mathrm{ZMod}\,d \to \mathbb{N} \to \mathbb{N}$
with $[NeZero\,d]$ satisfies $n(c + 1, t + T_0) = n(c, t)$, $(d \cdot T_0)$-periodicity in time,
and constant cross-sectional total $\sum_c n(c, t) = N$, then for every $c : \mathrm{ZMod}\,d$,
$\sum_{t < d T_0} n(c, t) = T_0 \cdot N$. -/
theorem sum_range_cyclic_shift_eq_mul {d : ℕ} [NeZero d] {T₀ N : ℕ}
    (n : ZMod d → ℕ → ℕ)
    (hshift : ∀ (c : ZMod d) (t : ℕ), n (c + 1) (t + T₀) = n c t)
    (hper : ∀ c : ZMod d, Function.Periodic (n c) (d * T₀))
    (htot : ∀ t : ℕ, ∑ c : ZMod d, n c t = N) (c : ZMod d) :
    ∑ t ∈ Finset.range (d * T₀), n c t = T₀ * N := by
  have hsum : d * (∑ t ∈ Finset.range (d * T₀), n c t) = d * (T₀ * N) := by
    calc d * (∑ t ∈ Finset.range (d * T₀), n c t)
        = ∑ _c' : ZMod d, (∑ t ∈ Finset.range (d * T₀), n c t) := by
            rw [Finset.sum_const, Finset.card_univ, ZMod.card, smul_eq_mul]
      _ = ∑ c' : ZMod d, (∑ t ∈ Finset.range (d * T₀), n c' t) := by
            refine Finset.sum_congr rfl fun c' _ ↦ ?_
            rw [sum_range_cyclic_shift_eq_const n hshift hper c,
              sum_range_cyclic_shift_eq_const n hshift hper c']
      _ = ∑ t ∈ Finset.range (d * T₀), (∑ c' : ZMod d, n c' t) := Finset.sum_comm
      _ = ∑ _t ∈ Finset.range (d * T₀), N := by
            refine Finset.sum_congr rfl fun t _ ↦ htot t
      _ = d * (T₀ * N) := by
            rw [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_assoc]
  exact Nat.eq_of_mul_eq_mul_left (NeZero.pos d) hsum

end CyclicShiftAverage

section Witnesses

/-- Concrete `[Nontrivial]` witness on `ZMod 6` showing `1 < subgroupRelPeriod < minimalPeriod`:
under
unit translation $x \mapsto x + 1$ on `ZMod 6` modulo the order-3 subgroup generated by $+2$,
`subgroupRelPeriod = 2` while `Function.minimalPeriod = 6`. -/
theorem relPeriod_zmod6_witness :
    ∃ (Γ : Type) (_ : Group Γ) (X : Type) (_ : Nontrivial X) (_ : MulAction Γ X)
      (F : X → X) (H : Subgroup Γ) (x : X),
      (∀ (g : Γ) (y : X), F (g • y) = g • F y) ∧
        1 < subgroupRelPeriod Γ F H x ∧ subgroupRelPeriod Γ F H x < Function.minimalPeriod F x := by
  have : Fact (1 < 6) := ⟨by omega⟩
  refine ⟨Multiplicative (ZMod 6), inferInstance, ZMod 6, inferInstance, inferInstance,
    (· + (1 : ZMod 6)), Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)), (0 : ZMod 6),
    fun g y ↦ add_assoc g.toAdd y 1, ?_, ?_⟩
  · have hmem : ∀ k : ℕ, 0 < k →
        (∃ h ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)),
          ((· + (1 : ZMod 6))^[k] (0 : ZMod 6)) = h • (0 : ZMod 6)) → 2 ≤ k := by
      rintro k hk ⟨h, hh, heq⟩
      have hk1 : k = 1 ∨ 2 ≤ k := by omega
      rcases hk1 with rfl | h2
      · exfalso
        rw [Function.iterate_one, zero_add] at heq
        rcases hh with ⟨m, rfl⟩
        have hsmul : ((Multiplicative.ofAdd (2 : ZMod 6)) ^ m) • (0 : ZMod 6) =
            (m : ZMod 6) * (2 : ZMod 6) := by
          change (m • (2 : ZMod 6)) + (0 : ZMod 6) = (m : ZMod 6) * 2
          rw [add_zero, zsmul_eq_mul]
        rw [hsmul] at heq
        have hne : ∀ z : ZMod 6, z * 2 ≠ 1 := by decide
        exact hne (m : ZMod 6) heq.symm
      · exact h2
    have h2_mem : 2 ∈ {k : ℕ | 0 < k ∧ ∃ h ∈ Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6)),
        ((· + (1 : ZMod 6))^[k] (0 : ZMod 6)) = h • (0 : ZMod 6)} := by
      refine ⟨by omega, Multiplicative.ofAdd (2 : ZMod 6), Subgroup.mem_zpowers _, ?_⟩
      decide
    have hle : 2 ≤ subgroupRelPeriod (Multiplicative (ZMod 6)) (· + (1 : ZMod 6))
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))) (0 : ZMod 6) := by
      rw [relPeriod_def]
      exact le_csInf ⟨2, h2_mem⟩ fun k ⟨hk, hex⟩ ↦ hmem k hk hex
    omega
  · have hper6 : Function.minimalPeriod (· + (1 : ZMod 6)) (0 : ZMod 6) = 6 := by
      apply le_antisymm
      · refine Function.IsPeriodicPt.minimalPeriod_le (by omega) ?_
        decide
      · by_contra! hlt
        have hpt6 : Function.IsPeriodicPt (· + (1 : ZMod 6)) 6 (0 : ZMod 6) := by decide
        have hpos : 0 < Function.minimalPeriod (· + (1 : ZMod 6)) (0 : ZMod 6) :=
          hpt6.minimalPeriod_pos (by decide)
        have hfix : ((· + (1 : ZMod 6))^[Function.minimalPeriod (· + (1 : ZMod 6)) (0 : ZMod 6)]
            (0 : ZMod 6)) = 0 := Function.iterate_minimalPeriod
        have hnot : ∀ m ∈ Finset.Ioo 0 6, ((· + (1 : ZMod 6))^[m] (0 : ZMod 6)) ≠ 0 := by
          decide
        exact hnot _ (Finset.mem_Ioo.mpr ⟨hpos, hlt⟩) hfix
    have hle2 : subgroupRelPeriod (Multiplicative (ZMod 6)) (· + (1 : ZMod 6))
        (Subgroup.zpowers (Multiplicative.ofAdd (2 : ZMod 6))) (0 : ZMod 6) ≤ 2 := by
      refine relPeriod_le_of_iterate_eq_smul (by omega)
        (Subgroup.mem_zpowers (Multiplicative.ofAdd (2 : ZMod 6))) ?_
      decide
    rw [hper6]
    omega

/-- Concrete `[Nontrivial]` witness realizing full `orderOf`: on `ZMod 6` acting on itself by
addition, `MulAction.stabilizer = ⊥` and `MulAction.period h 0 = orderOf h = 3` for
`h = Multiplicative.ofAdd (2 : ZMod 6)`. -/
theorem mulAction_period_eq_orderOf_zmod6_witness :
    ∃ (Γ : Type) (_ : Group Γ) (X : Type) (_ : Nontrivial X) (_ : MulAction Γ X)
      (h : Γ) (x : X),
      MulAction.stabilizer Γ x = ⊥ ∧ MulAction.period h x = orderOf h ∧ 1 < orderOf h := by
  have : Fact (1 < 6) := ⟨by omega⟩
  refine ⟨Multiplicative (ZMod 6), inferInstance, ZMod 6, inferInstance, inferInstance,
    Multiplicative.ofAdd (2 : ZMod 6), (0 : ZMod 6), ?_, ?_, ?_⟩
  · ext g
    simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
    constructor
    · intro hg
      change g.toAdd + (0 : ZMod 6) = 0 at hg
      rw [add_zero] at hg
      exact Multiplicative.toAdd.injective hg
    · rintro rfl
      rw [one_smul]
  · exact mulAction_period_eq_orderOf_of_stabilizer_eq_bot _ (by
      ext g
      simp only [MulAction.mem_stabilizer_iff, Subgroup.mem_bot]
      constructor
      · intro hg
        change g.toAdd + (0 : ZMod 6) = 0 at hg
        rw [add_zero] at hg
        exact Multiplicative.toAdd.injective hg
      · rintro rfl
        rw [one_smul])
  · have hord : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
      rw [orderOf_eq_iff (by omega)]
      refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
      interval_cases m <;> decide
    omega

/-- Concrete `[Nontrivial]` negative witness showing strict inequality `MulAction.period < orderOf`
when the stabilizer is nontrivial: on `ZMod 6` acting on `ZMod 2` via reduction mod $2$,
`h = Multiplicative.ofAdd (2 : ZMod 6)` has `orderOf h = 3` while `MulAction.period h 0 = 1`. -/
theorem mulAction_period_lt_orderOf_zmod6_witness :
    ∃ (Γ : Type) (_ : Group Γ) (X : Type) (_ : Nontrivial X) (_ : MulAction Γ X)
      (h : Γ) (x : X),
      MulAction.period h x < orderOf h := by
  let inst : MulAction (Multiplicative (ZMod 6)) (ZMod 2) :=
    { smul := fun g y ↦ (ZMod.cast g.toAdd : ZMod 2) + y
      one_smul := fun y ↦ by
        change (ZMod.cast (0 : ZMod 6) : ZMod 2) + y = y
        simp
      mul_smul := fun g₁ g₂ y ↦ by
        change (ZMod.cast (g₁.toAdd + g₂.toAdd) : ZMod 2) + y =
          (ZMod.cast g₁.toAdd : ZMod 2) + ((ZMod.cast g₂.toAdd : ZMod 2) + y)
        rw [ZMod.cast_add (by decide : 2 ∣ 6), add_assoc] }
  have : Fact (1 < 2) := ⟨by omega⟩
  refine ⟨Multiplicative (ZMod 6), inferInstance, ZMod 2, inferInstance, inst,
    Multiplicative.ofAdd (2 : ZMod 6), (0 : ZMod 2), ?_⟩
  have hper1 : @MulAction.period (ZMod 2) (Multiplicative (ZMod 6)) _ inst
      (Multiplicative.ofAdd (2 : ZMod 6)) (0 : ZMod 2) = 1 := by
    rw [@MulAction.period_eq_one_iff (ZMod 2) (Multiplicative (ZMod 6)) _ inst]
    change (ZMod.cast (2 : ZMod 6) : ZMod 2) + (0 : ZMod 2) = 0
    decide
  have hord3 : orderOf (Multiplicative.ofAdd (2 : ZMod 6)) = 3 := by
    rw [orderOf_eq_iff (by omega)]
    refine ⟨by decide, fun m hm hm0 ↦ ?_⟩
    interval_cases m <;> decide
  omega

end Witnesses

end Dynamics
