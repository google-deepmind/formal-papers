module

public import Mathlib.Algebra.Group.Action.Pi
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.Perm.Basic

import Mathlib.GroupTheory.Perm.Fin

/-!
# Permutation Bases, Regular Orbits, and Section Automorphisms

Foundational theory of bases and regular orbits for permutation actions of groups, the faithful
transitive coset action of `G ⧸ H.normalCore` on `G ⧸ H`, and the section normalizer and induced
automorphism group of a group section `A / B`.

## Main declarations

- `PaperLib.MulAction.IsRegularPoint`, `PaperLib.MulAction.IsRegularTuple`,
  `PaperLib.MulAction.regularOrbits`, `PaperLib.MulAction.regularOrbitCount`,
  `PaperLib.MulAction.baseSize`: regular points/tuples, `Reg(G, m)`, `b(G)`.
- `PaperLib.Subgroup.normalCoreToPermHom`, `PaperLib.Subgroup.instMulActionQuotientNormalCore`,
  `PaperLib.Subgroup.instFaithfulSMulQuotientNormalCore`,
  `PaperLib.Subgroup.instIsPretransitiveQuotientNormalCore`,
  `PaperLib.Subgroup.baseSize`, `PaperLib.Subgroup.regularOrbitCount`:
  coset action `b_H(G)` and `Reg_H(G, m)`.
- `PaperLib.Subgroup.sectionNormalizer`, `PaperLib.Subgroup.sectionAutHom`,
  `PaperLib.Subgroup.inducedSectionAut`: `N_G(A/B)` and `Aut_G(A/B)`.

## References

* Nick Gill, Bianca Lodá, *Statistics for $S_n$ acting on $k$-sets*, arXiv:2101.08644 (2021)
  (source licensed under CC BY 4.0).
-/

public section

namespace PaperLib

namespace MulAction

section
variable (G : Type*) {Ω : Type*} [Group G] [MulAction G Ω]

/-- An element `x : Ω` is a `G`-regular point if its stabilizer in `G` is trivial. -/
def IsRegularPoint (x : Ω) : Prop := MulAction.stabilizer G x = ⊥

theorem isRegularPoint_def (x : Ω) : IsRegularPoint G x ↔ MulAction.stabilizer G x = ⊥ := Iff.rfl

@[simp, grind =]
theorem isRegularPoint_iff_smul_eq_self (x : Ω) :
    IsRegularPoint G x ↔ ∀ g : G, g • x = x → g = 1 := by
  rw [isRegularPoint_def, Subgroup.eq_bot_iff_forall]; rfl

/-- An `m`-tuple `f : Fin m → Ω` is a `G`-regular tuple (a base of size `m`) if its pointwise
stabilizer in `G` is trivial. -/
def IsRegularTuple {m : ℕ} (f : Fin m → Ω) : Prop := MulAction.stabilizer G f = ⊥

theorem isRegularTuple_def {m : ℕ} (f : Fin m → Ω) :
    IsRegularTuple G f ↔ MulAction.stabilizer G f = ⊥ := Iff.rfl

@[simp, grind =]
theorem isRegularTuple_iff_forall_smul_eq {m : ℕ} (f : Fin m → Ω) :
    IsRegularTuple G f ↔ ∀ g : G, (∀ i : Fin m, g • f i = f i) → g = 1 := by
  rw [isRegularTuple_def, Subgroup.eq_bot_iff_forall]
  simp only [MulAction.mem_stabilizer_iff, funext_iff, Pi.smul_apply]

/-- An `m`-tuple `f` is `G`-regular iff the intersection of its coordinate stabilizers is `⊥`. -/
theorem isRegularTuple_iff_iInf_stabilizer_eq_bot {m : ℕ} (f : Fin m → Ω) :
    IsRegularTuple G f ↔ ⨅ i : Fin m, MulAction.stabilizer G (f i) = ⊥ := by
  rw [isRegularTuple_iff_forall_smul_eq, Subgroup.eq_bot_iff_forall]
  simp only [Subgroup.mem_iInf, MulAction.mem_stabilizer_iff]
end

section RegularPointTuple
variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- Translating a `G`-regular point by any group element yields a `G`-regular point. -/
theorem IsRegularPoint.smul {x : Ω} (hx : IsRegularPoint G x) (g : G) :
    IsRegularPoint G (g • x) := by
  rw [isRegularPoint_iff_smul_eq_self] at hx ⊢
  intro h hh
  have h1 := hx (g⁻¹ * h * g) (by rw [mul_smul, mul_smul, hh, inv_smul_smul])
  calc h = g * (g⁻¹ * h * g) * g⁻¹ := by group
    _ = 1 := by rw [h1]; group

/-- For finite `G`, `x : Ω` is `G`-regular iff its orbit has cardinality `Nat.card G`. -/
theorem isRegularPoint_iff_natCard_orbit_eq [Finite G] (x : Ω) :
    IsRegularPoint G x ↔ Nat.card (MulAction.orbit G x) = Nat.card G := by
  have horb : Nat.card (MulAction.orbit G x) * Nat.card (MulAction.stabilizer G x) =
      Nat.card G := by
    rw [Nat.card_congr (MulAction.orbitEquivQuotientStabilizer G x),
      ← Subgroup.index_eq_card, mul_comm, Subgroup.card_mul_index]
  refine ⟨fun hx ↦ ?_, fun hcard ↦ ?_⟩
  · have hstab : Nat.card (MulAction.stabilizer G x) = 1 := by
      rw [isRegularPoint_def] at hx; rw [hx]; exact Nat.card_unique
    rw [hstab, mul_one] at horb; exact horb
  · rw [hcard] at horb
    have hstab : Nat.card (MulAction.stabilizer G x) = 1 :=
      Nat.eq_of_mul_eq_mul_left Nat.card_pos (by rw [mul_one]; exact horb)
    have : Subsingleton (MulAction.stabilizer G x) :=
      Finite.card_le_one_iff_subsingleton.mp hstab.le
    exact (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      congrArg Subtype.val (Subsingleton.elim (⟨g, hg⟩ : MulAction.stabilizer G x) 1)

/-- Translating a `G`-regular tuple by any group element yields a `G`-regular tuple. -/
theorem IsRegularTuple.smul {m : ℕ} {f : Fin m → Ω} (hf : IsRegularTuple G f) (g : G) :
    IsRegularTuple G (g • f) := IsRegularPoint.smul hf g

/-- Any tuple whose range contains the range of a `G`-regular tuple is itself `G`-regular. -/
theorem IsRegularTuple.of_range_subset {m n : ℕ} {f : Fin m → Ω} {f' : Fin n → Ω}
    (hf : IsRegularTuple G f) (hsub : Set.range f ⊆ Set.range f') : IsRegularTuple G f' :=
  (isRegularTuple_iff_forall_smul_eq G f').mpr fun g hg ↦
    (isRegularTuple_iff_forall_smul_eq G f).mp hf g fun i ↦ by
      obtain ⟨j, hj⟩ := hsub ⟨i, rfl⟩; rw [← hj]; exact hg j

end RegularPointTuple

section RegularOrbitCount
section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The set of `G`-orbits in `MulAction.orbitRel.Quotient G (Fin m → Ω)` of `G`-regular tuples. -/
def regularOrbits (m : ℕ) : Set (MulAction.orbitRel.Quotient G (Fin m → Ω)) :=
  {q | ∃ f : Fin m → Ω, Quotient.mk'' f = q ∧ IsRegularTuple G f}

theorem regularOrbits_def (m : ℕ) :
    regularOrbits G Ω m = {q | ∃ f : Fin m → Ω, Quotient.mk'' f = q ∧ IsRegularTuple G f} := by
  rfl

/-- The number `Reg(G, m)` of `G`-regular orbits on `Fin m → Ω`. -/
noncomputable def regularOrbitCount (m : ℕ) : ℕ := Nat.card (regularOrbits G Ω m)

theorem regularOrbitCount_def (m : ℕ) :
    regularOrbitCount G Ω m = Nat.card (regularOrbits G Ω m) := by rfl
end

variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

@[simp, grind =]
theorem mk_mem_regularOrbits_iff {m : ℕ} (f : Fin m → Ω) :
    (Quotient.mk'' f : MulAction.orbitRel.Quotient G (Fin m → Ω)) ∈ regularOrbits G Ω m ↔
      IsRegularTuple G f := by
  refine ⟨fun ⟨f', hq, hf'⟩ ↦ ?_, fun hf ↦ ⟨f, rfl, hf⟩⟩
  obtain ⟨g, rfl⟩ := Quotient.exact' hq
  simpa [inv_smul_smul] using hf'.smul g⁻¹

/-- The number of `G`-regular `m`-tuples equals `regularOrbitCount G Ω m * Nat.card G`. -/
theorem natCard_regularTuples_eq (m : ℕ) :
    Nat.card {f : Fin m → Ω | IsRegularTuple G f} = regularOrbitCount G Ω m * Nat.card G := by
  classical
  let R := {f : Fin m → Ω | IsRegularTuple G f}
  let _instR : MulAction G R :=
    { smul := fun g f ↦ ⟨g • f.val, f.property.smul g⟩, one_smul :=
      fun f ↦ Subtype.ext (one_smul G f.val)
      mul_smul := fun g₁ g₂ f ↦ Subtype.ext (mul_smul g₁ g₂ f.val) }
  have hfree : ∀ f : R, MulAction.stabilizer G f = ⊥ := fun f ↦
    (Subgroup.eq_bot_iff_forall _).mpr fun g hg ↦
      (isRegularPoint_iff_smul_eq_self G f.val).mp f.property g (congrArg Subtype.val hg)
  have heq2 : MulAction.orbitRel.Quotient G R ≃ regularOrbits G Ω m :=
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun f : R ↦ (⟨Quotient.mk'' f.val, (mk_mem_regularOrbits_iff f.val).mpr f.property⟩ :
          regularOrbits G Ω m))
        (fun _ _ ⟨g, hg⟩ ↦ Subtype.ext (Quotient.sound' ⟨g, congrArg Subtype.val hg⟩))
      invFun := fun q ↦ Quotient.mk'' ⟨q.property.choose, q.property.choose_spec.2⟩
      left_inv := fun q ↦ Quotient.inductionOn q fun f ↦
        let ⟨g, hg⟩ :=
          Quotient.exact' ((mk_mem_regularOrbits_iff f.val).mpr f.property).choose_spec.1
        Quotient.sound' ⟨g, Subtype.ext hg⟩
      right_inv := fun q ↦ Subtype.ext q.property.choose_spec.1 }
  calc Nat.card R = Nat.card (MulAction.orbitRel.Quotient G R × G) :=
        Nat.card_congr (MulAction.selfEquivOrbitsQuotientProd hfree)
    _ = Nat.card (MulAction.orbitRel.Quotient G R) * Nat.card G := Nat.card_prod _ _
    _ = regularOrbitCount G Ω m * Nat.card G := by rw [regularOrbitCount_def, Nat.card_congr heq2]

/-- On finite `Ω`, `0 < regularOrbitCount G Ω m` iff a `G`-regular `m`-tuple exists. -/
theorem regularOrbitCount_pos_iff [Finite Ω] (m : ℕ) :
    0 < regularOrbitCount G Ω m ↔ ∃ f : Fin m → Ω, IsRegularTuple G f := by
  rw [regularOrbitCount_def, Nat.card_pos_iff]
  exact ⟨fun ⟨⟨_, f, _, hf⟩, _⟩ ↦ ⟨f, hf⟩,
    fun ⟨f, hf⟩ ↦ ⟨⟨⟨Quotient.mk'' f, f, rfl, hf⟩⟩, inferInstance⟩⟩

/-- If `f : Fin k → Fin m → Ω` consists of `k` `G`-regular `m`-tuples in pairwise distinct
`G`-orbits, then `k ≤ regularOrbitCount G Ω m`. -/
theorem le_regularOrbitCount_of_pairwise_orbit_disjoint [Finite Ω] {k m : ℕ}
    (f : Fin k → Fin m → Ω) (hreg : ∀ r : Fin k, IsRegularTuple G (f r))
    (hdisj : ∀ r s : Fin k, r ≠ s → ∀ g : G, g • f r ≠ f s) :
    k ≤ regularOrbitCount G Ω m := by
  let ι : Fin k → regularOrbits G Ω m := fun r ↦
    ⟨Quotient.mk'' (f r), (mk_mem_regularOrbits_iff (f r)).mpr (hreg r)⟩
  have hinj : Function.Injective ι := fun r s hrs ↦ by
    by_contra hne
    obtain ⟨g, hg⟩ := Quotient.exact' (congrArg Subtype.val hrs)
    exact hdisj s r (Ne.symm hne) g hg
  simpa [regularOrbitCount_def] using Nat.card_le_card_of_injective ι hinj

end RegularOrbitCount

section BaseSize

section
variable (G Ω : Type*) [Group G] [MulAction G Ω]

/-- The base size `b(G)` of the action of `G` on `Ω`: the least `m : ℕ` for which `Fin m → Ω`
contains a `G`-regular tuple (defaulting to `0` if no finite base exists). -/
noncomputable def baseSize : ℕ := sInf {m : ℕ | ∃ f : Fin m → Ω, IsRegularTuple G f}

theorem baseSize_def : baseSize G Ω = sInf {m : ℕ | ∃ f : Fin m → Ω, IsRegularTuple G f} := by
  rfl
end

variable {G : Type*} {Ω : Type*} [Group G] [MulAction G Ω]

/-- Exhibiting any `G`-regular `m`-tuple yields `baseSize G Ω ≤ m`. -/
theorem baseSize_le_of_isRegularTuple {m : ℕ} {f : Fin m → Ω} (hf : IsRegularTuple G f) :
    baseSize G Ω ≤ m := Nat.sInf_le ⟨f, hf⟩

/-- Any faithful action on a finite set `Ω` admits a `G`-regular tuple of size `Nat.card Ω`. -/
theorem exists_isRegularTuple_natCard [Finite Ω] [FaithfulSMul G Ω] :
    ∃ f : Fin (Nat.card Ω) → Ω, IsRegularTuple G f := by
  let e : Ω ≃ Fin (Nat.card Ω) := Finite.equivFin Ω
  exact ⟨e.symm, (isRegularTuple_iff_forall_smul_eq G e.symm).mpr fun g hg ↦
    eq_of_smul_eq_smul (α := Ω) fun x ↦ by simpa using hg (e x)⟩

/-- For a faithful action on a finite set `Ω`, `baseSize G Ω ≤ Nat.card Ω`. -/
theorem baseSize_le_natCard [Finite Ω] [FaithfulSMul G Ω] : baseSize G Ω ≤ Nat.card Ω := by
  obtain ⟨_, hf⟩ := exists_isRegularTuple_natCard (G := G) (Ω := Ω)
  exact baseSize_le_of_isRegularTuple hf

/-- If `G` acts faithfully on a finite nonempty set `Ω` and `baseSize G Ω ≤ m`, then there exists
a `G`-regular `m`-tuple. -/
theorem exists_isRegularTuple_of_baseSize_le [Finite Ω] [Nonempty Ω] [FaithfulSMul G Ω] {m : ℕ}
    (hm : baseSize G Ω ≤ m) : ∃ f : Fin m → Ω, IsRegularTuple G f := by
  obtain ⟨f, hf⟩ := Nat.sInf_mem (⟨Nat.card Ω, exists_isRegularTuple_natCard⟩ :
    {k : ℕ | ∃ f : Fin k → Ω, IsRegularTuple G f}.Nonempty)
  let f' : Fin m → Ω := fun i ↦ if h : i.val < baseSize G Ω then f ⟨i.val, h⟩ else
    Classical.arbitrary Ω
  refine ⟨f', hf.of_range_subset fun _ ⟨i, hi⟩ ↦ ⟨⟨i.val, lt_of_lt_of_le i.isLt hm⟩, ?_⟩⟩
  have hlt : i.val < baseSize G Ω := i.isLt
  simp [f', hlt, hi]

/-- For a faithful action on a finite nonempty set `Ω`, `baseSize G Ω ≤ m` iff a `G`-regular
`m`-tuple exists. -/
theorem baseSize_le_iff [Finite Ω] [Nonempty Ω] [FaithfulSMul G Ω] (m : ℕ) :
    baseSize G Ω ≤ m ↔ ∃ f : Fin m → Ω, IsRegularTuple G f :=
  ⟨exists_isRegularTuple_of_baseSize_le, fun ⟨_, hf⟩ ↦ baseSize_le_of_isRegularTuple hf⟩

/-- Whenever `m < baseSize G Ω`, there are no `G`-regular orbits on `Fin m → Ω`. -/
theorem regularOrbitCount_eq_zero_of_lt_baseSize {m : ℕ} (hm : m < baseSize G Ω) :
    regularOrbitCount G Ω m = 0 := by
  have hempty : regularOrbits G Ω m = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun _ ⟨_, _, hf⟩ ↦
    not_le_of_gt hm (baseSize_le_of_isRegularTuple hf)
  rw [regularOrbitCount_def, hempty]; simp

/-- A subsingleton group has base size `0`. -/
theorem baseSize_eq_zero_of_subsingleton [Subsingleton G] : baseSize G Ω = 0 :=
  Nat.eq_zero_of_le_zero <| baseSize_le_of_isRegularTuple (f := Fin.elim0) <|
    (isRegularTuple_iff_forall_smul_eq G Fin.elim0).mpr fun g _ ↦ Subsingleton.elim g 1

/-- For a faithful action on a finite set `Ω`, `baseSize G Ω = 0 ↔ Subsingleton G`. -/
theorem baseSize_eq_zero_iff [Finite Ω] [FaithfulSMul G Ω] :
    baseSize G Ω = 0 ↔ Subsingleton G := by
  refine ⟨fun h0 ↦ ?_, fun _ ↦ baseSize_eq_zero_of_subsingleton⟩
  have hmem := Nat.sInf_mem (⟨Nat.card Ω, exists_isRegularTuple_natCard⟩ :
    {k : ℕ | ∃ f : Fin k → Ω, IsRegularTuple G f}.Nonempty)
  rw [← baseSize_def, h0] at hmem
  obtain ⟨_, hf⟩ := hmem
  rw [isRegularTuple_iff_forall_smul_eq] at hf
  exact ⟨fun a b ↦ (hf a fun i ↦ Fin.elim0 i).trans (hf b fun i ↦ Fin.elim0 i).symm⟩

/-- If `G` acts faithfully on finite `Ω` and `baseSize G Ω ≤ c`, then
`Nat.card Ω ≤ regularOrbitCount G Ω (c + 1)`. -/
theorem natCard_le_regularOrbitCount_succ_of_baseSize_le [Finite Ω] [FaithfulSMul G Ω]
    {c : ℕ} (hc : baseSize G Ω ≤ c) :
    Nat.card Ω ≤ regularOrbitCount G Ω (c + 1) := by
  by_cases hΩ : Nonempty Ω
  · obtain ⟨f, hf⟩ := exists_isRegularTuple_of_baseSize_le hc
    let extT (y : Ω) : Fin (c + 1) → Ω := fun i ↦ if h : i.val < c then f ⟨i.val, h⟩ else y
    let ι : Ω → regularOrbits G Ω (c + 1) := fun y ↦
      ⟨Quotient.mk'' (extT y), (mk_mem_regularOrbits_iff (extT y)).mpr <|
        hf.of_range_subset fun _ ⟨i, hi⟩ ↦ ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, by
          simp [extT, i.isLt, hi]⟩⟩
    have hinj : Function.Injective ι := fun y₁ y₂ hy ↦ by
      obtain ⟨g, hg⟩ := Quotient.exact' (congrArg Subtype.val hy)
      have hg1 : g = 1 := (isRegularTuple_iff_forall_smul_eq G f).mp hf g fun i ↦ by
        simpa [extT, i.isLt, Pi.smul_apply] using congrFun hg ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      simpa [extT, hg1, Pi.smul_apply] using (congrFun hg (Fin.last c)).symm
    exact Nat.card_le_card_of_injective ι hinj
  · have : IsEmpty Ω := not_nonempty_iff.mp hΩ
    simp

end BaseSize

section RegularEquiv

variable {G₁ G₂ Ω₁ Ω₂ : Type*} [Group G₁] [Group G₂] [MulAction G₁ Ω₁] [MulAction G₂ Ω₂]

/-- An equivariant bijection preserves `IsRegularTuple`. -/
theorem isRegularTuple_iff_of_equivariant (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) {m : ℕ} (f : Fin m → Ω₁) :
    IsRegularTuple G₂ (eΩ ∘ f) ↔ IsRegularTuple G₁ f := by
  rw [isRegularTuple_iff_forall_smul_eq, isRegularTuple_iff_forall_smul_eq]
  refine ⟨fun h g hg ↦ eG.injective (by
    rw [map_one]; exact h (eG g) fun i ↦ by simp only [Function.comp_apply, ← heq, hg i]),
    fun h g₂ hg₂ ↦ ?_⟩
  obtain ⟨g₁, rfl⟩ := eG.surjective g₂
  simpa using congrArg eG (h g₁ fun i ↦ eΩ.injective (by simpa [heq] using hg₂ i))

/-- Equivariant bijections preserve `regularOrbitCount`. -/
theorem regularOrbitCount_congr (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) (m : ℕ) :
    regularOrbitCount G₁ Ω₁ m = regularOrbitCount G₂ Ω₂ m := by
  have heq' : ∀ (g : G₂) (y : Ω₂), eΩ.symm (g • y) = eG.symm g • eΩ.symm y := fun g y ↦
    eΩ.injective (by simp [heq])
  let mapO (q : MulAction.orbitRel.Quotient G₁ (Fin m → Ω₁)) :
      MulAction.orbitRel.Quotient G₂ (Fin m → Ω₂) :=
    Quotient.liftOn' q (fun f ↦ Quotient.mk'' (eΩ ∘ f)) fun _ _ ⟨g, hg⟩ ↦
      Quotient.sound' ⟨eG g, funext fun i ↦ by rw [← hg]; simp [heq]⟩
  let invO (q : MulAction.orbitRel.Quotient G₂ (Fin m → Ω₂)) :
      MulAction.orbitRel.Quotient G₁ (Fin m → Ω₁) :=
    Quotient.liftOn' q (fun f ↦ Quotient.mk'' (eΩ.symm ∘ f)) fun _ _ ⟨g, hg⟩ ↦
      Quotient.sound' ⟨eG.symm g, funext fun i ↦ by rw [← hg]; simp [heq']⟩
  have eOrb : regularOrbits G₁ Ω₁ m ≃ regularOrbits G₂ Ω₂ m :=
    { toFun := fun q ↦ ⟨mapO q.val, by
        obtain ⟨f, hq, hf⟩ := q.property; rw [← hq]
        exact ⟨eΩ ∘ f, rfl, (isRegularTuple_iff_of_equivariant eG eΩ heq f).mpr hf⟩⟩
      invFun := fun q ↦ ⟨invO q.val, by
        obtain ⟨f, hq, hf⟩ := q.property; rw [← hq]
        exact ⟨eΩ.symm ∘ f, rfl,
          (isRegularTuple_iff_of_equivariant eG.symm eΩ.symm heq' f).mpr hf⟩⟩
      left_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| show invO (mapO q) = q from
        Quotient.inductionOn q fun f ↦
          congrArg Quotient.mk'' (funext fun i ↦ eΩ.symm_apply_apply (f i))
      right_inv := fun ⟨q, _⟩ ↦ Subtype.ext <| show mapO (invO q) = q from
        Quotient.inductionOn q fun f ↦
          congrArg Quotient.mk'' (funext fun i ↦ eΩ.apply_symm_apply (f i)) }
  rw [regularOrbitCount_def, regularOrbitCount_def, Nat.card_congr eOrb]

/-- Equivariant bijections preserve `baseSize`. -/
theorem baseSize_congr (eG : G₁ ≃* G₂) (eΩ : Ω₁ ≃ Ω₂)
    (heq : ∀ (g : G₁) (x : Ω₁), eΩ (g • x) = eG g • eΩ x) :
    baseSize G₁ Ω₁ = baseSize G₂ Ω₂ := by
  have hset : {m : ℕ | ∃ f : Fin m → Ω₁, IsRegularTuple G₁ f} =
      {m : ℕ | ∃ f : Fin m → Ω₂, IsRegularTuple G₂ f} := Set.ext fun _ ↦
    ⟨fun ⟨f, hf⟩ ↦ ⟨eΩ ∘ f, (isRegularTuple_iff_of_equivariant eG eΩ heq f).mpr hf⟩,
      fun ⟨f, hf⟩ ↦ ⟨eΩ.symm ∘ f, (isRegularTuple_iff_of_equivariant eG eΩ heq (eΩ.symm ∘ f)).mp <|
        by rwa [show eΩ ∘ (eΩ.symm ∘ f) = f from funext fun i ↦ eΩ.apply_symm_apply (f i)]⟩⟩
  rw [baseSize_def, baseSize_def, hset]

end RegularEquiv

end MulAction

namespace Subgroup

section CosetAction

variable {G : Type*} [Group G]

/-- The faithful permutation representation `G ⧸ H.normalCore →* Equiv.Perm (G ⧸ H)` induced by
left multiplication on the left coset space `G ⧸ H`. -/
@[expose]
def normalCoreToPermHom (H : Subgroup G) : G ⧸ H.normalCore →* Equiv.Perm (G ⧸ H) :=
  QuotientGroup.lift H.normalCore (MulAction.toPermHom G (G ⧸ H))
    (fun _ hg ↦ Subgroup.normalCore_eq_ker H ▸ hg)

@[simp, grind =]
theorem normalCoreToPermHom_mk (H : Subgroup G) (g : G) :
    normalCoreToPermHom H (QuotientGroup.mk g) = MulAction.toPermHom G (G ⧸ H) g := by rfl

/-- Canonical faithful transitive action of `G ⧸ H.normalCore` on `G ⧸ H`. -/
scoped instance instMulActionQuotientNormalCore (H : Subgroup G) :
    MulAction (G ⧸ H.normalCore) (G ⧸ H) :=
  MulAction.compHom (G ⧸ H) (normalCoreToPermHom H)

@[simp, grind =]
theorem quotientNormalCore_mk_smul (H : Subgroup G) (g : G) (x : G ⧸ H) :
    (QuotientGroup.mk (s := H.normalCore) g) • x = g • x := by rfl

scoped instance instFaithfulSMulQuotientNormalCore (H : Subgroup G) :
    FaithfulSMul (G ⧸ H.normalCore) (G ⧸ H) where
  eq_of_smul_eq_smul {q₁ q₂} h := by
    induction q₁ using QuotientGroup.induction_on with
    | H g₁ =>
      induction q₂ using QuotientGroup.induction_on with
      | H g₂ =>
        rw [QuotientGroup.eq, Subgroup.normalCore_eq_ker H, MonoidHom.mem_ker]
        ext x
        have hx : g₁ • x = g₂ • x := h x
        change (g₁⁻¹ * g₂) • x = x
        rw [mul_smul, ← hx, inv_smul_smul]

scoped instance instIsPretransitiveQuotientNormalCore (H : Subgroup G) :
    MulAction.IsPretransitive (G ⧸ H.normalCore) (G ⧸ H) where
  exists_smul_eq x y := by
    obtain ⟨g, rfl⟩ := MulAction.exists_smul_eq G x y
    exact ⟨QuotientGroup.mk g, rfl⟩

/-- The base size `b_H(G)` of the action of `G ⧸ H.normalCore` on `G ⧸ H`. -/
noncomputable def baseSize (H : Subgroup G) : ℕ :=
  MulAction.baseSize (G ⧸ H.normalCore) (G ⧸ H)

theorem baseSize_def (H : Subgroup G) :
    baseSize H = MulAction.baseSize (G ⧸ H.normalCore) (G ⧸ H) := by rfl

/-- The number `Reg_H(G, m)` of regular orbits of `G ⧸ H.normalCore` on `Fin m → G ⧸ H`. -/
noncomputable def regularOrbitCount (H : Subgroup G) (m : ℕ) : ℕ :=
  MulAction.regularOrbitCount (G ⧸ H.normalCore) (G ⧸ H) m

theorem regularOrbitCount_def (H : Subgroup G) (m : ℕ) :
    regularOrbitCount H m = MulAction.regularOrbitCount (G ⧸ H.normalCore) (G ⧸ H) m := by rfl

/-- Pointwise conjugation characterization of regular tuples in `G ⧸ H`. -/
theorem isRegularTuple_quotient_iff_forall_conj_mem (H : Subgroup G) {m : ℕ} (g : Fin m → G) :
    MulAction.IsRegularTuple (G ⧸ H.normalCore) (fun i ↦ (QuotientGroup.mk (s := H) (g i))) ↔
      ∀ k : G, (∀ i : Fin m, (g i)⁻¹ * k * g i ∈ H) → k ∈ H.normalCore := by
  rw [MulAction.isRegularTuple_iff_forall_smul_eq]
  constructor
  · intro hreg k hk
    exact (QuotientGroup.eq_one_iff k).mp <| hreg (QuotientGroup.mk k) fun i ↦ by
      change QuotientGroup.mk (k * g i) = QuotientGroup.mk (g i)
      rw [QuotientGroup.eq]; simpa [mul_assoc] using H.inv_mem (hk i)
  · intro hconj q hq
    induction q using QuotientGroup.induction_on with
    | H k =>
      rw [QuotientGroup.eq_one_iff]
      refine hconj k fun i ↦ ?_
      have hi : QuotientGroup.mk (s := H) (k * g i) = QuotientGroup.mk (s := H) (g i) := hq i
      rw [QuotientGroup.eq] at hi; simpa [mul_assoc] using H.inv_mem hi

/-- An `m`-tuple of cosets `i ↦ g i • H` is `(G ⧸ H.normalCore)`-regular iff
`⨅ i, H.map (MulAut.conj (g i)).toMonoidHom = H.normalCore`. -/
theorem isRegularTuple_quotient_iff_iInf_conj_eq_normalCore (H : Subgroup G) {m : ℕ}
    (g : Fin m → G) :
    MulAction.IsRegularTuple (G ⧸ H.normalCore) (fun i ↦ (QuotientGroup.mk (s := H) (g i))) ↔
      ⨅ i : Fin m, H.map (MulAut.conj (g i)).toMonoidHom = H.normalCore := by
  rw [isRegularTuple_quotient_iff_forall_conj_mem]
  have hle : H.normalCore ≤ ⨅ i : Fin m, H.map (MulAut.conj (g i)).toMonoidHom := by
    rw [Subgroup.normalCore_eq_iInf_map_conj]; exact le_iInf fun i ↦ iInf_le _ (g i)
  refine ⟨fun h ↦ le_antisymm (fun k hk ↦ h k fun i ↦ ?_) hle, fun heq k hk ↦ ?_⟩
  · obtain ⟨x, hxH, hxk⟩ := Subgroup.mem_map.mp ((Subgroup.mem_iInf.mp hk) i)
    have : (g i)⁻¹ * k * g i = x := by rw [← hxk]; simp [MulAut.conj_apply, mul_assoc]
    rwa [this]
  · rw [← heq, Subgroup.mem_iInf]
    exact fun i ↦ Subgroup.mem_map.mpr
      ⟨(g i)⁻¹ * k * g i, hk i, by simp [MulAut.conj_apply, mul_assoc]⟩

/-- If the intersection of `m` conjugates of `H` equals `H.normalCore`, then `baseSize H ≤ m`. -/
theorem baseSize_le_of_iInf_conj_eq_normalCore (H : Subgroup G) {m : ℕ} (g : Fin m → G)
    (h : ⨅ i : Fin m, H.map (MulAut.conj (g i)).toMonoidHom = H.normalCore) :
    baseSize H ≤ m :=
  MulAction.baseSize_le_of_isRegularTuple
    ((isRegularTuple_quotient_iff_iInf_conj_eq_normalCore H g).mpr h)

/-- If the intersection of `m` conjugates of `H` lies in `H.normalCore`, then `baseSize H ≤ m`. -/
theorem baseSize_le_of_iInf_conj_le_normalCore (H : Subgroup G) {m : ℕ} (g : Fin m → G)
    (h : ⨅ i : Fin m, H.map (MulAut.conj (g i)).toMonoidHom ≤ H.normalCore) :
    baseSize H ≤ m :=
  baseSize_le_of_iInf_conj_eq_normalCore H g <|
    le_antisymm h (by rw [Subgroup.normalCore_eq_iInf_map_conj]; exact le_iInf fun _ ↦ iInf_le _ _)

/-- For finite `G`, `baseSize H ≤ m` iff `m` conjugates of `H` intersect in `H.normalCore`. -/
theorem baseSize_le_iff_exists_iInf_conj_eq_normalCore [Finite G] (H : Subgroup G) (m : ℕ) :
    baseSize H ≤ m ↔
      ∃ g : Fin m → G, ⨅ i : Fin m, H.map (MulAut.conj (g i)).toMonoidHom = H.normalCore := by
  rw [baseSize_def, MulAction.baseSize_le_iff]
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨fun i ↦ QuotientGroup.mk (s := H) (g i),
    (isRegularTuple_quotient_iff_iInf_conj_eq_normalCore H g).mpr hg⟩⟩
  let g : Fin m → G := fun i ↦ Quotient.out (f i)
  have hfg : (fun i ↦ (QuotientGroup.mk (s := H) (g i))) = f :=
    funext fun i ↦ Quotient.out_eq (f i)
  exact ⟨g, (isRegularTuple_quotient_iff_iInf_conj_eq_normalCore H g).mp (hfg.symm ▸ hf)⟩

/-- If `f : Fin k → Fin m → G ⧸ H` consists of `k` `(G ⧸ H.normalCore)`-regular `m`-tuples in
pairwise distinct `G`-orbits, then `k ≤ regularOrbitCount H m`. -/
theorem le_regularOrbitCount_of_pairwise_orbit_disjoint [Finite G] (H : Subgroup G) {k m : ℕ}
    (f : Fin k → Fin m → G ⧸ H)
    (hreg : ∀ r : Fin k, MulAction.IsRegularTuple (G ⧸ H.normalCore) (f r))
    (hdisj : ∀ r s : Fin k, r ≠ s → ∀ b : G, (fun i ↦ b • f r i) ≠ f s) :
    k ≤ regularOrbitCount H m := by
  rw [regularOrbitCount_def]
  refine MulAction.le_regularOrbitCount_of_pairwise_orbit_disjoint f hreg fun r s hrs q ↦ ?_
  induction q using QuotientGroup.induction_on with
  | H b => exact hdisj r s hrs b

@[simp]
theorem baseSize_top : baseSize (⊤ : Subgroup G) = 0 := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G).normalCore) := by
    rw [Subgroup.normalCore_eq_self]; exact QuotientGroup.subsingleton_quotient_top
  exact MulAction.baseSize_eq_zero_of_subsingleton

@[simp]
theorem regularOrbitCount_top (m : ℕ) : regularOrbitCount (⊤ : Subgroup G) m = 1 := by
  have : Subsingleton (G ⧸ (⊤ : Subgroup G).normalCore) := by
    rw [Subgroup.normalCore_eq_self]; exact QuotientGroup.subsingleton_quotient_top
  have : Subsingleton (G ⧸ (⊤ : Subgroup G)) := QuotientGroup.subsingleton_quotient_top
  have : Unique (MulAction.regularOrbits (G ⧸ (⊤ : Subgroup G).normalCore)
      (G ⧸ (⊤ : Subgroup G)) m) :=
    { default := ⟨Quotient.mk'' (fun _ ↦ (1 : G ⧸ (⊤ : Subgroup G))),
        (MulAction.mk_mem_regularOrbits_iff _).mpr <|
          (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mpr fun q _ ↦ Subsingleton.elim q 1⟩
      uniq := fun _ ↦ Subtype.ext (Subsingleton.elim _ _) }
  rw [regularOrbitCount_def, MulAction.regularOrbitCount_def]; exact Nat.card_unique

/-- For a finite group `G`, `baseSize H = 0` if and only if `H = ⊤`. -/
theorem baseSize_eq_zero_iff [Finite G] (H : Subgroup G) : baseSize H = 0 ↔ H = ⊤ := by
  rw [baseSize_def, MulAction.baseSize_eq_zero_iff]
  refine ⟨fun _ ↦ eq_top_iff.mpr fun g _ ↦ H.normalCore_le
      ((QuotientGroup.eq_one_iff g).mp (Subsingleton.elim (QuotientGroup.mk g) 1)), ?_⟩
  rintro rfl; rw [Subgroup.normalCore_eq_self]; exact QuotientGroup.subsingleton_quotient_top

/-- Any proper normal subgroup `H ◁ G` has base size `1`. -/
theorem baseSize_of_normal (H : Subgroup G) [H.Normal] (hH : H ≠ ⊤) : baseSize H = 1 := by
  have h1 : ⨅ _ : Fin 1, H.map (MulAut.conj (1 : G)).toMonoidHom = H.normalCore := by
    simp [Subgroup.normalCore_eq_self, MulAut.one_def, Subgroup.map_id]
  have hle : baseSize H ≤ 1 := baseSize_le_of_iInf_conj_eq_normalCore H (fun _ ↦ 1) h1
  have hne0 : baseSize H ≠ 0 := fun h0 ↦ by
    have hmem := Nat.sInf_mem (⟨1, fun _ ↦ QuotientGroup.mk (1 : G),
      (isRegularTuple_quotient_iff_iInf_conj_eq_normalCore H (fun _ ↦ 1)).mpr h1⟩ :
        {k : ℕ | ∃ f : Fin k → G ⧸ H,
          MulAction.IsRegularTuple (G ⧸ H.normalCore) f}.Nonempty)
    rw [← MulAction.baseSize_def, ← baseSize_def, h0] at hmem
    obtain ⟨_, hf⟩ := hmem
    rw [MulAction.isRegularTuple_iff_forall_smul_eq] at hf
    exact hH <| eq_top_iff.mpr fun g _ ↦ H.normalCore_le
      ((QuotientGroup.eq_one_iff g).mp (hf (QuotientGroup.mk g) fun i ↦ Fin.elim0 i))
  omega

private lemma normalCore_map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G) :
    (H.map e.toMonoidHom).normalCore = H.normalCore.map e.toMonoidHom := by
  ext y; obtain ⟨x, rfl⟩ := e.surjective y
  simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, e.injective.eq_iff, exists_eq_right]
  refine ⟨fun hx g ↦ ?_, fun hx g' ↦ ?_⟩
  · obtain ⟨a, haH, hae⟩ := hx (e g)
    rwa [show g * x * g⁻¹ = a from e.injective (by simpa [map_mul, map_inv] using hae.symm)]
  · obtain ⟨g, rfl⟩ := e.surjective g'
    exact ⟨g * x * g⁻¹, hx g, by simp [map_mul, map_inv]⟩

private def cosetEquivMap {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G) :
    (G ⧸ H.normalCore ≃* G' ⧸ (H.map e.toMonoidHom).normalCore) ×
      (G ⧸ H ≃ G' ⧸ H.map e.toMonoidHom) :=
  (QuotientGroup.congr H.normalCore (H.map e.toMonoidHom).normalCore e
      (normalCore_map_mulEquiv e H).symm,
    { toFun := fun q ↦ Quotient.liftOn' q
        (fun g ↦ QuotientGroup.mk (s := H.map e.toMonoidHom) (e g))
        fun a b hab ↦ QuotientGroup.eq.mpr
          ⟨a⁻¹ * b, QuotientGroup.leftRel_apply.mp hab, by simp [map_mul, map_inv]⟩
      invFun := fun q ↦ Quotient.liftOn' q (fun g' ↦ QuotientGroup.mk (s := H) (e.symm g'))
        fun a b hab ↦ by
          obtain ⟨x, hxH, hxe⟩ := QuotientGroup.leftRel_apply.mp hab
          exact QuotientGroup.eq.mpr <| by
            rwa [show (e.symm a)⁻¹ * e.symm b = x from
              e.injective (by simpa [map_mul, map_inv] using hxe.symm)]
      left_inv := fun q ↦ QuotientGroup.induction_on q fun g ↦ by
        change QuotientGroup.mk (e.symm (e g)) = QuotientGroup.mk g; simp
      right_inv := fun q ↦ QuotientGroup.induction_on q fun g' ↦ by
        change QuotientGroup.mk (e (e.symm g')) = QuotientGroup.mk g'; simp })

private lemma cosetEquivMap_equivariant {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G)
    (q : G ⧸ H.normalCore) (x : G ⧸ H) :
    (cosetEquivMap e H).2 (q • x) = (cosetEquivMap e H).1 q • (cosetEquivMap e H).2 x :=
  QuotientGroup.induction_on q fun g ↦ QuotientGroup.induction_on x fun a ↦ by
    change QuotientGroup.mk (e (g * a)) = QuotientGroup.mk (e g * e a); rw [map_mul]

/-- Group isomorphisms preserve subgroup base size. -/
theorem baseSize_map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G) :
    baseSize (H.map e.toMonoidHom) = baseSize H :=
  (MulAction.baseSize_congr (cosetEquivMap e H).1 (cosetEquivMap e H).2
    (cosetEquivMap_equivariant e H)).symm

/-- Group isomorphisms preserve subgroup regular orbit counts. -/
theorem regularOrbitCount_map_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G)
    (m : ℕ) : regularOrbitCount (H.map e.toMonoidHom) m = regularOrbitCount H m :=
  (MulAction.regularOrbitCount_congr (cosetEquivMap e H).1 (cosetEquivMap e H).2
    (cosetEquivMap_equivariant e H) m).symm

/-- Pulling back a subgroup along a group isomorphism preserves base size. -/
theorem baseSize_comap_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G') :
    baseSize (H.comap e.toMonoidHom) = baseSize H := by
  rw [← baseSize_map_mulEquiv e,
    Subgroup.map_comap_eq_self fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩]

/-- Pulling back a subgroup along a group isomorphism preserves regular orbit counts. -/
theorem regularOrbitCount_comap_mulEquiv {G' : Type*} [Group G'] (e : G ≃* G') (H : Subgroup G')
    (m : ℕ) : regularOrbitCount (H.comap e.toMonoidHom) m = regularOrbitCount H m := by
  rw [← regularOrbitCount_map_mulEquiv e,
    Subgroup.map_comap_eq_self fun y _ ↦ ⟨e.symm y, e.apply_symm_apply y⟩]

/-- Conjugating a subgroup preserves its base size. -/
theorem baseSize_map_conj (H : Subgroup G) (g : G) :
    baseSize (H.map (MulAut.conj g).toMonoidHom) = baseSize H :=
  baseSize_map_mulEquiv (MulAut.conj g) H

/-- Conjugating a subgroup preserves its regular orbit counts. -/
theorem regularOrbitCount_map_conj (H : Subgroup G) (g : G) (m : ℕ) :
    regularOrbitCount (H.map (MulAut.conj g).toMonoidHom) m = regularOrbitCount H m :=
  regularOrbitCount_map_mulEquiv (MulAut.conj g) H m

/-- For finite `G`, `baseSize H ≤ c → Nat.card (G ⧸ H) ≤ regularOrbitCount H (c + 1)`. -/
theorem card_quotient_le_regularOrbitCount_succ_of_baseSize_le [Finite G] (H : Subgroup G)
    {c : ℕ} (hc : baseSize H ≤ c) :
    Nat.card (G ⧸ H) ≤ regularOrbitCount H (c + 1) :=
  MulAction.natCard_le_regularOrbitCount_succ_of_baseSize_le hc

private def cosetProj {H M : Subgroup G} (hHM : H ≤ M) (x : G ⧸ H) : G ⧸ M :=
  Quotient.liftOn' x (fun g ↦ QuotientGroup.mk (s := M) g) fun _ _ hab ↦
    QuotientGroup.eq.mpr (hHM (QuotientGroup.leftRel_apply.mp hab))

private lemma cosetProj_smul {H M : Subgroup G} (hHM : H ≤ M) (g : G) (x : G ⧸ H) :
    cosetProj hHM (g • x) = g • cosetProj hHM x :=
  QuotientGroup.induction_on x fun _ ↦ rfl

private noncomputable def cosetProjFiberEquiv {H M : Subgroup G} (hHM : H ≤ M) (y : G ⧸ M) :
    {x : G ⧸ H // cosetProj hHM x = y} ≃ M ⧸ H.subgroupOf M :=
  let g₀ : G := Quotient.out y
  have hg₀ : QuotientGroup.mk (s := M) g₀ = y := Quotient.out_eq' y
  { toFun := fun x ↦
      have hx_proj : QuotientGroup.mk (s := M) (Quotient.out x.val) = y := by
        change cosetProj hHM (QuotientGroup.mk (s := H) (Quotient.out x.val)) = y
        rw [show QuotientGroup.mk (s :=
          H) (Quotient.out x.val) = x.val from Quotient.out_eq' x.val, x.property]
      QuotientGroup.mk (s := H.subgroupOf M)
        ⟨g₀⁻¹ * Quotient.out x.val, QuotientGroup.eq.mp (hg₀.trans hx_proj.symm)⟩
    invFun := fun q ↦ Quotient.liftOn' q (fun m : M ↦
        ⟨QuotientGroup.mk (s := H) (g₀ * m.val), by
          change QuotientGroup.mk (s := M) (g₀ * m.val) = y
          rw [← hg₀, QuotientGroup.eq]; simp [mul_assoc]⟩)
      fun _ _ hm ↦ Subtype.ext <| QuotientGroup.eq.mpr <| by
        simpa [mul_assoc] using Subgroup.mem_subgroupOf.mp (QuotientGroup.leftRel_apply.mp hm)
    left_inv := fun x ↦ Subtype.ext <| by
      change QuotientGroup.mk (s := H) (g₀ * (g₀⁻¹ * Quotient.out x.val)) = x.val
      rw [mul_inv_cancel_left]; exact Quotient.out_eq' x.val
    right_inv := fun q ↦ QuotientGroup.induction_on q fun m ↦ by
      change QuotientGroup.mk (s := H.subgroupOf M) ⟨g₀⁻¹ * Quotient.out _, _⟩ =
        QuotientGroup.mk (s := H.subgroupOf M) m
      rw [QuotientGroup.eq, Subgroup.mem_subgroupOf]
      simpa [mul_assoc] using QuotientGroup.eq.mp
        (Quotient.out_eq' (QuotientGroup.mk (s := H) (g₀ * m.val))) }

/-- If `H ≤ M` have the same normal core in a finite group `G`, then
`H.relIndex M ^ m * regularOrbitCount M m ≤ regularOrbitCount H m`. -/
theorem relIndex_pow_mul_regularOrbitCount_le_of_le_of_normalCore_eq [Finite G]
    {H M : Subgroup G} (hHM : H ≤ M) (hcore : H.normalCore = M.normalCore) (m : ℕ) :
    H.relIndex M ^ m * regularOrbitCount M m ≤ regularOrbitCount H m := by
  classical
  let projT : (Fin m → G ⧸ H) → (Fin m → G ⧸ M) := fun f i ↦ cosetProj hHM (f i)
  have hproj_smul : ∀ (g : G) (f : Fin m → G ⧸ H), projT (g • f) = g • projT f := fun g f ↦
    funext fun i ↦ cosetProj_smul hHM g (f i)
  have hreg_lift : ∀ (f : Fin m → G ⧸ H),
      MulAction.IsRegularTuple (G ⧸ M.normalCore) (projT f) →
      MulAction.IsRegularTuple (G ⧸ H.normalCore) f := fun f hM ↦
    (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mpr fun q ↦
      QuotientGroup.induction_on q fun g hq ↦ by
        have hgM := (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mp hM
          (QuotientGroup.mk g) fun i ↦ by
            simpa [projT, cosetProj_smul] using congrArg (cosetProj hHM) (hq i)
        rw [QuotientGroup.eq_one_iff] at hgM ⊢; rwa [hcore]
  let rep (q : MulAction.regularOrbits (G ⧸ M.normalCore) (G ⧸ M) m) : Fin m → G ⧸ M :=
    q.property.choose
  let Fib (q : MulAction.regularOrbits (G ⧸ M.normalCore) (G ⧸ M) m) :=
    {f : Fin m → G ⧸ H // projT f = rep q}
  let ι : (Σ q, Fib q) → MulAction.regularOrbits (G ⧸ H.normalCore) (G ⧸ H) m :=
    fun ⟨q, f⟩ ↦ ⟨Quotient.mk'' f.val, (MulAction.mk_mem_regularOrbits_iff f.val).mpr
      (hreg_lift f.val (f.property.symm ▸ q.property.choose_spec.2))⟩
  have hinj : Function.Injective ι := fun ⟨q₁, f₁⟩ ⟨q₂, f₂⟩ hEq ↦ by
    obtain ⟨g', hg'⟩ := Quotient.exact' (congrArg Subtype.val hEq)
    induction g' using QuotientGroup.induction_on with
    | H g =>
      have hgf : g • f₂.val = f₁.val := hg'
      have hgproj : g • rep q₂ = rep q₁ := by
        calc g • rep q₂ = g • projT f₂.val := by rw [f₂.property]
          _ = projT (g • f₂.val) := (hproj_smul g f₂.val).symm
          _ = rep q₁ := by rw [hgf, f₁.property]
      have hqEq : q₁ = q₂ := Subtype.ext <| by
        rw [← q₁.property.choose_spec.1, ← q₂.property.choose_spec.1]
        exact Quotient.sound' ⟨QuotientGroup.mk g, hgproj⟩
      subst hqEq
      have hgM := (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mp q₁.property.choose_spec.2
        (QuotientGroup.mk g) fun i ↦ congrFun hgproj i
      have hgH : (QuotientGroup.mk (s := H.normalCore) g : G ⧸ H.normalCore) = 1 := by
        rw [QuotientGroup.eq_one_iff] at hgM ⊢; rwa [hcore]
      exact Sigma.ext rfl <| heq_of_eq <| Subtype.ext <| by
        calc f₁.val = (QuotientGroup.mk (s := H.normalCore) g) • f₂.val := hg'.symm
          _ = f₂.val := by rw [hgH, one_smul]
  have hcard_fib : ∀ q, Nat.card (Fib q) = H.relIndex M ^ m := fun q ↦ by
    have eFib : Fib q ≃ ((i : Fin m) → {x : G ⧸ H // cosetProj hHM x = rep q i}) :=
      { toFun := fun f i ↦ ⟨f.val i, congrFun f.property i⟩
        invFun := fun g ↦ ⟨fun i ↦ (g i).val, funext fun i ↦ (g i).property⟩
        left_inv := fun _ ↦ Subtype.ext rfl, right_inv := fun _ ↦ rfl }
    rw [Nat.card_congr (eFib.trans (Equiv.piCongrRight fun i ↦ cosetProjFiberEquiv hHM (rep q i))),
      Nat.card_fun, Nat.card_fin, ← Subgroup.index_eq_card, Subgroup.relIndex]
  have hcard_sigma : Nat.card (Σ q, Fib q) = H.relIndex M ^ m * regularOrbitCount M m := by
    have : Fintype (MulAction.regularOrbits (G ⧸ M.normalCore) (G ⧸ M) m) := Fintype.ofFinite _
    have : ∀ q, Fintype (Fib q) := fun _ ↦ Fintype.ofFinite _
    rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    simp_rw [← Nat.card_eq_fintype_card, hcard_fib]
    rw [Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card, smul_eq_mul, mul_comm,
      regularOrbitCount_def, MulAction.regularOrbitCount_def]
  rw [← hcard_sigma, regularOrbitCount_def, MulAction.regularOrbitCount_def]
  exact Nat.card_le_card_of_injective ι hinj

/-- If `H ≤ M` have the same normal core in finite `G`, then
`regularOrbitCount M m ≤ regularOrbitCount H m`. -/
theorem regularOrbitCount_le_of_le_of_normalCore_eq [Finite G] {H M : Subgroup G}
    (hHM : H ≤ M) (hcore : H.normalCore = M.normalCore) (m : ℕ) :
    regularOrbitCount M m ≤ regularOrbitCount H m := by
  have hpos : 0 < H.relIndex M := by
    rw [Subgroup.relIndex, Subgroup.index_eq_card]; exact Nat.card_pos
  calc regularOrbitCount M m = 1 * regularOrbitCount M m := (one_mul _).symm
    _ ≤ H.relIndex M ^ m * regularOrbitCount M m :=
      Nat.mul_le_mul_right _ (Nat.one_le_pow m _ hpos)
    _ ≤ regularOrbitCount H m :=
      relIndex_pow_mul_regularOrbitCount_le_of_le_of_normalCore_eq hHM hcore m

/-- If `H ≤ M` have the same normal core in finite `G`, then `baseSize H ≤ baseSize M`. -/
theorem baseSize_le_of_le_of_normalCore_eq [Finite G] {H M : Subgroup G}
    (hHM : H ≤ M) (hcore : H.normalCore = M.normalCore) : baseSize H ≤ baseSize M := by
  rw [baseSize_le_iff_exists_iInf_conj_eq_normalCore]
  obtain ⟨g, hg⟩ := (baseSize_le_iff_exists_iInf_conj_eq_normalCore M (baseSize M)).mp le_rfl
  refine ⟨g, le_antisymm ?_
    (by rw [Subgroup.normalCore_eq_iInf_map_conj]; exact le_iInf fun i ↦ iInf_le _ (g i))⟩
  calc ⨅ i : Fin (baseSize M), H.map (MulAut.conj (g i)).toMonoidHom
      ≤ ⨅ i : Fin (baseSize M), M.map (MulAut.conj (g i)).toMonoidHom :=
        iInf_mono fun _ ↦ Subgroup.map_mono hHM
    _ = H.normalCore := hg.trans hcore.symm

end CosetAction

section SectionAut

variable {G : Type*} [Group G]

/-- The normalizer `N_G(A/B) = N_G(A) ∩ N_G(B)` of a section `A / B` in `G`. -/
@[expose]
def sectionNormalizer (A B : Subgroup G) : Subgroup G :=
  Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (B : Set G)

theorem sectionNormalizer_def (A B : Subgroup G) :
    sectionNormalizer A B = Subgroup.normalizer (A : Set G) ⊓ Subgroup.normalizer (B : Set G) := by
  rfl

@[simp, grind =]
theorem mem_sectionNormalizer {A B : Subgroup G} {g : G} :
    g ∈ sectionNormalizer A B ↔
      g ∈ Subgroup.normalizer (A : Set G) ∧ g ∈ Subgroup.normalizer (B : Set G) := Iff.rfl

/-- If `B ≤ A` and `B` is normal in `A`, then `A ≤ sectionNormalizer A B`. -/
theorem le_sectionNormalizer_of_le {A B : Subgroup G} (hBA : B ≤ A)
    [hnorm : (B.subgroupOf A).Normal] : A ≤ sectionNormalizer A B := fun a ha ↦
  ⟨Subgroup.le_normalizer ha, Subgroup.mem_normalizer_iff.mpr fun b ↦
    ⟨fun hb ↦ hnorm.conj_mem ⟨b, hBA hb⟩ hb ⟨a, ha⟩, fun hconj ↦ by
      simpa [Subgroup.mem_subgroupOf, mul_assoc] using
        hnorm.conj_mem ⟨a * b * a⁻¹, hBA hconj⟩ hconj ⟨a⁻¹, A.inv_mem ha⟩⟩⟩

/-- The canonical homomorphism `N_G(A/B) →* MulAut (A ⧸ B.subgroupOf A)` given by conjugation
`x ↦ (a B ↦ (x * a * x⁻¹) B)`. -/
def sectionAutHom (A B : Subgroup G) [(B.subgroupOf A).Normal] :
    sectionNormalizer A B →* MulAut (A ⧸ B.subgroupOf A) where
  toFun x :=
    let φ : A ≃* A :=
      { toFun := fun a ↦ ⟨x.val * a.val * x.val⁻¹,
        (Subgroup.mem_normalizer_iff.mp x.property.1 a.val).mp a.property⟩
        invFun := fun a ↦
          ⟨x.val⁻¹ * a.val * x.val,
            (Subgroup.mem_normalizer_iff''.mp x.property.1 a.val).mp a.property⟩
        left_inv := fun _ ↦ Subtype.ext (by group)
        right_inv := fun _ ↦ Subtype.ext (by group)
        map_mul' := fun _ _ ↦ Subtype.ext (by simp only [Subgroup.coe_mul]; group) }
    have hmap : (B.subgroupOf A).map φ.toMonoidHom = B.subgroupOf A := by
      ext a; simp only [Subgroup.mem_map, MulEquiv.coe_toMonoidHom, Subgroup.mem_subgroupOf]
      refine ⟨fun ⟨b, hbB, hba⟩ ↦ ?_, fun haB ↦ ⟨⟨x.val⁻¹ * a.val * x.val,
        (Subgroup.mem_normalizer_iff''.mp x.property.1 a.val).mp a.property⟩,
        (Subgroup.mem_normalizer_iff''.mp x.property.2 a.val).mp haB,
          Subtype.ext (by simp [φ]; group)⟩⟩
      rw [← congrArg Subtype.val hba]; exact
        (Subgroup.mem_normalizer_iff.mp x.property.2 b.val).mp hbB
    QuotientGroup.congr (B.subgroupOf A) (B.subgroupOf A) φ hmap
  map_one' := MulEquiv.ext fun q ↦ QuotientGroup.induction_on q fun a ↦ by
    change QuotientGroup.mk (s := B.subgroupOf A) ⟨1 * a.val * 1⁻¹, _⟩ =
      QuotientGroup.mk (s := B.subgroupOf A) a
    congr 1; ext; simp
  map_mul' x y := MulEquiv.ext fun q ↦ QuotientGroup.induction_on q fun a ↦ by
    change QuotientGroup.mk (s := B.subgroupOf A) ⟨(x.val * y.val) * a.val * (x.val * y.val)⁻¹, _⟩ =
      QuotientGroup.mk (s := B.subgroupOf A) ⟨x.val * (y.val * a.val * y.val⁻¹) * x.val⁻¹, _⟩
    congr 1; ext; group

@[simp, grind =]
theorem sectionAutHom_apply_mk (A B : Subgroup G) [(B.subgroupOf A).Normal]
    (x : sectionNormalizer A B) (a : A) :
    sectionAutHom A B x (QuotientGroup.mk a) =
      QuotientGroup.mk ⟨x.val * a.val * x.val⁻¹,
        (Subgroup.mem_normalizer_iff.mp x.property.1 a.val).mp a.property⟩ := by
  rfl

@[simp, grind =]
theorem sectionAutHom_symm_apply_mk (A B : Subgroup G) [(B.subgroupOf A).Normal]
    (x : sectionNormalizer A B) (a : A) :
    (sectionAutHom A B x).symm (QuotientGroup.mk a) =
      QuotientGroup.mk
        ⟨x.val⁻¹ * a.val * x.val,
          (Subgroup.mem_normalizer_iff''.mp x.property.1 a.val).mp a.property⟩ := by
  rfl

/-- The group `Aut_G(A/B)` of `G`-induced automorphisms of the section `A / B`. -/
def inducedSectionAut (A B : Subgroup G) [(B.subgroupOf A).Normal] :
    Subgroup (MulAut (A ⧸ B.subgroupOf A)) := (sectionAutHom A B).range

theorem inducedSectionAut_def (A B : Subgroup G) [(B.subgroupOf A).Normal] :
    inducedSectionAut A B = (sectionAutHom A B).range := by rfl

@[simp, grind =]
theorem mem_inducedSectionAut {A B : Subgroup G} [(B.subgroupOf A).Normal]
    {φ : MulAut (A ⧸ B.subgroupOf A)} :
    φ ∈ inducedSectionAut A B ↔ ∃ x : sectionNormalizer A B, sectionAutHom A B x = φ := by
  rfl

end SectionAut

end Subgroup

section Witnesses

private theorem perm_fin_three_baseSize_witness :
    ¬ MulAction.IsRegularPoint (Equiv.Perm (Fin 3)) (0 : Fin 3) ∧
      MulAction.IsRegularTuple (Equiv.Perm (Fin 3))
        (fun i : Fin 2 ↦ if i = 0 then (0 : Fin 3) else 1) ∧
      MulAction.baseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2 ∧
      MulAction.regularOrbitCount (Equiv.Perm (Fin 3)) (Fin 3) 1 = 0 ∧
      MulAction.regularOrbitCount (Equiv.Perm (Fin 3)) (Fin 3) 2 = 1 := by
  let p01 : Fin 2 → Fin 3 := fun i ↦ if i = 0 then 0 else 1
  have hnot0 : ¬ MulAction.IsRegularPoint (Equiv.Perm (Fin 3)) (0 : Fin 3) := by
    rw [MulAction.isRegularPoint_iff_smul_eq_self]; decide
  have hfix : ∀ x : Fin 3, ∃ σ : Equiv.Perm (Fin 3), σ ≠ 1 ∧ σ x = x := by decide
  have hreg2 : MulAction.IsRegularTuple (Equiv.Perm (Fin 3)) p01 :=
    (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mpr <| by decide
  have hgt1 : 1 < MulAction.baseSize (Equiv.Perm (Fin 3)) (Fin 3) := by
    by_contra h; push Not at h
    obtain ⟨f, hf⟩ := MulAction.exists_isRegularTuple_of_baseSize_le h
    obtain ⟨σ, hσne, hσfix⟩ := hfix (f 0)
    exact hσne ((MulAction.isRegularTuple_iff_forall_smul_eq _ _).mp hf σ
      fun i ↦ by fin_cases i; exact hσfix)
  have hb : MulAction.baseSize (Equiv.Perm (Fin 3)) (Fin 3) = 2 :=
    le_antisymm (MulAction.baseSize_le_of_isRegularTuple hreg2) hgt1
  have hreg2_one : MulAction.regularOrbitCount (Equiv.Perm (Fin 3)) (Fin 3) 2 = 1 := by
    have hpos := (MulAction.regularOrbitCount_pos_iff (G := Equiv.Perm (Fin 3)) (Ω := Fin 3) 2).mpr
      ⟨p01, hreg2⟩
    have hcard := MulAction.natCard_regularTuples_eq (G := Equiv.Perm (Fin 3)) (Ω := Fin 3) 2
    have hperm : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    have hle : {f : Fin 2 → Fin 3 | MulAction.IsRegularTuple (Equiv.Perm (Fin 3)) f} ⊆
        {f : Fin 2 → Fin 3 | f 0 ≠ f 1} := fun f hf heq ↦ by
      obtain ⟨σ, hσne, hσfix⟩ := hfix (f 0)
      exact hσne ((MulAction.isRegularTuple_iff_forall_smul_eq _ _).mp hf σ fun i ↦ by
        fin_cases i; · exact hσfix
        · change σ (f 1) = f 1; rwa [← heq])
    have hsub : Nat.card {f : Fin 2 → Fin 3 |
        MulAction.IsRegularTuple (Equiv.Perm (Fin 3)) f} ≤ 6 :=
      (Nat.card_le_card_of_injective (Set.inclusion hle) (Set.inclusion_injective hle)).trans_eq
        (by rw [Nat.card_eq_fintype_card]; decide)
    rw [hperm] at hcard; omega
  exact ⟨hnot0, hreg2, hb, MulAction.regularOrbitCount_eq_zero_of_lt_baseSize (by omega), hreg2_one⟩

private theorem multiplicative_zmod_two_witness :
    MulAction.IsRegularPoint (Multiplicative (ZMod 2)) (1 : Multiplicative (ZMod 2)) ∧
      MulAction.baseSize (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) = 1 ∧
      Subgroup.baseSize (⊥ : Subgroup (Multiplicative (ZMod 2))) = 1 := by
  have hreg : MulAction.IsRegularPoint (Multiplicative (ZMod 2)) (1 : Multiplicative (ZMod 2)) :=
    (MulAction.isRegularPoint_iff_smul_eq_self _ _).mpr fun _ hg ↦ by simpa using hg
  have hle : MulAction.baseSize (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ≤ 1 :=
    MulAction.baseSize_le_of_isRegularTuple (f := fun _ : Fin 1 ↦ (1 : Multiplicative (ZMod 2))) <|
      (MulAction.isRegularTuple_iff_forall_smul_eq _ _).mpr fun _ hg ↦ by simpa using hg 0
  have hne : (Multiplicative.ofAdd (1 : ZMod 2)) ≠ 1 := fun h ↦
    (by decide : (1 : ZMod 2) ≠ 0) (Multiplicative.ofAdd.injective h)
  have hne0 : MulAction.baseSize (Multiplicative (ZMod 2)) (Multiplicative (ZMod 2)) ≠ 0 :=
    fun h0 ↦ hne ((MulAction.baseSize_eq_zero_iff.mp h0).elim _ _)
  exact ⟨hreg, by omega, Subgroup.baseSize_of_normal ⊥ fun htop ↦
    hne (Subgroup.mem_bot.mp (htop.symm ▸ Subgroup.mem_top (Multiplicative.ofAdd (1 : ZMod 2))))⟩

private theorem perm_fin_three_sectionAut_witness :
    Subgroup.sectionNormalizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥ = ⊤ ∧
      ∃ φ ∈ Subgroup.inducedSectionAut (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥, φ ≠ 1 := by
  have hsn : Subgroup.sectionNormalizer (⊤ : Subgroup (Equiv.Perm (Fin 3))) ⊥ = ⊤ :=
    (Subgroup.eq_top_iff' _).mpr fun _ ↦ ⟨Subgroup.mem_normalizer_iff.mpr fun _ ↦ Iff.rfl,
      Subgroup.mem_normalizer_iff.mpr fun _ ↦ by simp⟩
  refine ⟨hsn, Subgroup.sectionAutHom ⊤ ⊥ ⟨Equiv.swap 0 1, by simp [hsn]⟩, ⟨_, rfl⟩, fun h1 ↦ ?_⟩
  have happ := DFunLike.congr_fun h1
    (QuotientGroup.mk (s := (⊥ : Subgroup (Equiv.Perm (Fin 3))).subgroupOf ⊤)
      ⟨Equiv.swap 0 2, trivial⟩)
  rw [Subgroup.sectionAutHom_apply_mk, MulAut.one_apply, QuotientGroup.eq,
    Subgroup.mem_subgroupOf, Subgroup.mem_bot] at happ
  exact absurd (show (Equiv.swap (0 : Fin 3) 1 * Equiv.swap 0 2 * (Equiv.swap 0 1)⁻¹)⁻¹ *
      Equiv.swap 0 2 = 1 by simpa only [Subgroup.coe_mul, Subgroup.coe_inv] using happ) (by decide)

end Witnesses

end PaperLib
