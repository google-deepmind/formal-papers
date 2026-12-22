module

public import TauCeti.Geometry.Hodge.Dual.Basic
public import TauCeti.Geometry.Hodge.Dual.Polarization
public import TauCeti.Geometry.Hodge.Prod
public import TauCeti.Geometry.Hodge.Substructure
public import TauCeti.Geometry.Hodge.Tate.Twist
public import TauCeti.Geometry.Hodge.TensorProduct.Basic

/-!
# Associated Hodge Filtration Gradeds, Hodge Support, and Hodge Level

This module develops associated Hodge filtration gradeds, finite Hodge support, Deligne's Hodge
level, and low-level rigidity for pure Hodge structures (`TauCeti.Hodge.HodgeStructureOn` and
`TauCeti.Hodge.HodgeStructure`).

1. **Associated graded isomorphism**: for any `hs : HodgeStructureOn W ω n` and `p : ℤ` (without
   finite-dimensionality), `hs.pieceGradedEquiv p` identifies $H^{p, n-p}$ $\mathbb{C}$-linearly
   with $\mathrm{gr}_F^p W = F^p / F^{p+1}$, with inverse induced by `hs.proj p`, naturality under
   `HodgeStructureOn.IsMorphism`, and dimension identities on `[FiniteDimensional ℂ W]`.
2. **Hodge support and Hodge level**: extending `hs.hodgeSupport : Finset ℤ` from
   `TauCeti.Geometry.Hodge.Decomposition` with emptiness iff `Subsingleton W`, effectivity in
   `[0, n]`, and filtration dimension sums, Deligne's Hodge level `hs.hodgeLevel : ℕ` is
   `sup_{p ∈ hodgeSupport} |2p - n|`, agreeing with `HodgeType.level` on `[FiniteDimensional ℂ W]`.
3. **Functorial and monoidal calculus**: parity congruence modulo `2` on `[Nontrivial W]` (with
   sharpness on subsingleton odd-weight carriers), invariance under `comap`, Tate twists, and
   duality, exact maximum laws on direct sums and sub-Hodge extensions, monotonicity under
   injective/surjective morphisms, and tensor-product subadditivity and `[Nontrivial]` additivity.
4. **Low-level rigidity**: classification of nontrivial level-`0` structures, triviality of
   `weilOperator` at level `0` with a nontrivial weight-`0` counterexample (`levelFourTrivialWeil`)
   on `ℂ × ℂ` having `weilOperator = LinearMap.id` and `hodgeLevel = 4`, odd-weight `n = 2 * m + 1`
   level-`1` classification via `{m, m + 1}` and `(hs.tateTwist m).IsEffective`, and a nontrivial
   effective weight-`1` level-`1` witness (`levelOneWitness`).

## Main declarations

- `TauCeti.Hodge.HodgeStructureOn.pieceGradedEquiv`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel`, `TauCeti.Hodge.HodgeType.support`,
  `TauCeti.Hodge.HodgeType.level`, `TauCeti.Hodge.HodgeStructureOn.hodgeType_level`.
- `TauCeti.Hodge.HodgeStructureOn.IsMorphism.pieceMap`,
  `TauCeti.Hodge.HodgeStructureOn.IsMorphism.gradedMap`,
  `TauCeti.Hodge.HodgeStructureOn.IsMorphism.gradedMap_comp_pieceGradedEquiv`,
  `TauCeti.Hodge.HodgeStructureOn.finrank_F_quotient_eq_hodgeNumber`,
  `TauCeti.Hodge.HodgeStructureOn.finrank_F_eq_finrank_F_succ_add_hodgeNumber`,
  `TauCeti.Hodge.HodgeStructureOn.finrank_F_eq_sum_hodgeSupport`.
- `TauCeti.Hodge.HodgeStructureOn.even_hodgeLevel_iff`,
  `TauCeti.Hodge.HodgeStructureOn.odd_hodgeLevel_iff`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_comap`, `TauCeti.Hodge.hodgeLevel_tate`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_tateTwist`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_prod`,
  `TauCeti.Hodge.HodgeStructureOn.IsSubstructure.hodgeLevel_eq_max`,
  `TauCeti.Hodge.HodgeStructureOn.IsMorphism.hodgeLevel_le_of_injective`,
  `TauCeti.Hodge.HodgeStructureOn.IsMorphism.hodgeLevel_le_of_surjective`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_dual`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_tensorProduct_le`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_tensorProduct`.
- `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_eq_zero_iff_exists_piece_eq_top`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_eq_zero_iff_exists_F_eq_ite`,
  `TauCeti.Hodge.HodgeStructureOn.weilOperator_eq_id_of_hodgeLevel_eq_zero`,
  `TauCeti.Hodge.swapConj`, `TauCeti.Hodge.swapBidegree`, `TauCeti.Hodge.levelFourTrivialWeil`,
  `TauCeti.Hodge.levelOneWitness`, `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_le_one_iff_of_odd`,
  `TauCeti.Hodge.HodgeStructureOn.hodgeLevel_le_one_iff_isEffective_tateTwist`.
-/

public section

open scoped TensorProduct

namespace TauCeti.Hodge

universe u v w

private theorem map_semilinear_eq_bot_iff {R S : Type*} [Semiring R] [Semiring S] {σ : R →+* S}
    {M M' : Type*} [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module S M']
    [RingHomSurjective σ] {f : M →ₛₗ[σ] M'} (hf : Function.Injective f) (U : Submodule R M) :
    U.map f = ⊥ ↔ U = ⊥ := by
  refine ⟨fun h ↦ (Submodule.eq_bot_iff _).mpr fun x hx ↦ hf ?_, fun h ↦ by simp [h]⟩
  have hm : f x ∈ U.map f := Submodule.mem_map_of_mem hx
  rw [h, Submodule.mem_bot] at hm; rwa [map_zero]

namespace HodgeType

/-- Finite support `{p : ℤ | t.h p ≠ 0}` of a numerical `HodgeType`. -/
noncomputable def support (t : HodgeType) : Finset ℤ := t.finite_support.toFinset

theorem support_def (t : HodgeType) : t.support = t.finite_support.toFinset := by rfl

@[simp, grind =]
theorem mem_support_iff (t : HodgeType) {p : ℤ} : p ∈ t.support ↔ t.h p ≠ 0 := by simp [support_def]

/-- **Deligne's Hodge level** of a numerical `HodgeType`. -/
noncomputable def level (t : HodgeType) : ℕ := t.support.sup fun p ↦ (2 * p - t.weight).natAbs

theorem level_def (t : HodgeType) :
    t.level = t.support.sup fun p ↦ (2 * p - t.weight).natAbs := by rfl

@[simp, grind =]
theorem level_le_iff (t : HodgeType) {k : ℕ} :
    t.level ≤ k ↔ ∀ p, t.h p ≠ 0 → (2 * p - t.weight).natAbs ≤ k := by simp [level_def]

end HodgeType

namespace HodgeStructureOn

section SingleCarrier

variable {W : Type u} [AddCommGroup W] [Module ℂ W] {ω : Conjugation W} {n : ℤ}

/-- Subtracting the `p`-th Hodge projection from any vector in `F^p` lands in `F^{p+1}`. -/
theorem sub_proj_mem_F_succ (hs : HodgeStructureOn W ω n) {p : ℤ} {y : W} (hy : y ∈ hs.F p) :
    y - hs.proj p y ∈ hs.F (p + 1) := by
  rw [hs.F_eq_piece_sup_succ p] at hy
  obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hy
  have hproj : hs.proj p (a + b) = a := by
    rw [map_add, hs.proj_apply_of_mem ha, hs.proj_eq_zero_of_mem_F_of_lt hb (by omega), add_zero]
  simpa only [hproj, add_sub_cancel_left] using hb

/-- Canonical `ℂ`-linear isomorphism $H^{p, n-p} \xrightarrow{\sim} \mathrm{gr}_F^p W$ from the
`p`-th Hodge component onto `F^p / F^{p+1}`, with inverse induced by `hs.proj p`. -/
noncomputable def pieceGradedEquiv (hs : HodgeStructureOn W ω n) (p : ℤ) :
    hs.piece p ≃ₗ[ℂ] (hs.F p ⧸ (hs.F (p + 1)).submoduleOf (hs.F p)) where
  toLinearMap := ((hs.F (p + 1)).submoduleOf (hs.F p)).mkQ ∘ₗ Submodule.inclusion (hs.piece_le_F p)
  invFun := ((hs.F (p + 1)).submoduleOf (hs.F p)).liftQ
    ((hs.proj p).codRestrict (hs.piece p) (hs.proj_mem p) ∘ₗ (hs.F p).subtype)
    fun y hy ↦ LinearMap.mem_ker.mpr (Subtype.ext (hs.proj_eq_zero_of_mem_F_of_lt hy (by omega)))
  left_inv x := Subtype.ext (hs.proj_apply_of_mem x.property)
  right_inv z := Submodule.Quotient.induction_on _ z fun y ↦ by
    change Submodule.Quotient.mk ⟨hs.proj p y.val, hs.piece_le_F p (hs.proj_mem p y.val)⟩ =
      Submodule.Quotient.mk y
    rw [Submodule.Quotient.eq]; change hs.proj p y.val - y.val ∈ hs.F (p + 1)
    simpa only [neg_sub] using (hs.F (p + 1)).neg_mem (hs.sub_proj_mem_F_succ y.property)

theorem pieceGradedEquiv_def (hs : HodgeStructureOn W ω n) (p : ℤ) :
    (hs.pieceGradedEquiv p).toLinearMap =
      ((hs.F (p + 1)).submoduleOf (hs.F p)).mkQ ∘ₗ Submodule.inclusion (hs.piece_le_F p) := by rfl

/-- Evaluation of `pieceGradedEquiv` sends `x : hs.piece p` to its coset in `F^p / F^{p+1}`. -/
@[simp, grind =]
theorem pieceGradedEquiv_apply (hs : HodgeStructureOn W ω n) (p : ℤ) (x : hs.piece p) :
    hs.pieceGradedEquiv p x = Submodule.Quotient.mk ⟨x.val, hs.piece_le_F p x.property⟩ := by rfl

/-- The inverse of `pieceGradedEquiv` maps a coset in `F^p / F^{p+1}` to its `p`-th Hodge
projection. -/
theorem pieceGradedEquiv_symm_mk (hs : HodgeStructureOn W ω n) (p : ℤ) (y : hs.F p) :
    (hs.pieceGradedEquiv p).symm (Submodule.Quotient.mk y) =
      ⟨hs.proj p y.val, hs.proj_mem p y.val⟩ := by rfl

/-- Coercing `(hs.pieceGradedEquiv p).symm (Submodule.Quotient.mk y)` to `W` gives `hs.proj p y`. -/
@[simp, grind =]
theorem coe_pieceGradedEquiv_symm_mk (hs : HodgeStructureOn W ω n) (p : ℤ) (y : hs.F p) :
    ((hs.pieceGradedEquiv p).symm (Submodule.Quotient.mk y) : W) = hs.proj p y.val := by rfl

/-- The `finrank` of `F^p / F^{p+1}` equals the `p`-th Hodge number. -/
theorem finrank_F_quotient_eq_hodgeNumber (hs : HodgeStructureOn W ω n) (p : ℤ) :
    Module.finrank ℂ (hs.F p ⧸ (hs.F (p + 1)).submoduleOf (hs.F p)) = hs.hodgeNumber p := by
  rw [hs.hodgeNumber_def]; exact (hs.pieceGradedEquiv p).symm.finrank_eq

/-- On a finite-dimensional carrier, adjacent steps of `F` differ in dimension by `h^{p, n-p}`. -/
theorem finrank_F_eq_finrank_F_succ_add_hodgeNumber [FiniteDimensional ℂ W]
    (hs : HodgeStructureOn W ω n) (p : ℤ) :
    Module.finrank ℂ (hs.F p) = Module.finrank ℂ (hs.F (p + 1)) + hs.hodgeNumber p := by
  have hquot := Submodule.finrank_quotient_add_finrank ((hs.F (p + 1)).submoduleOf (hs.F p))
  have hsub := (Submodule.submoduleOfEquivOfLe (hs.F_antitone (by omega : p ≤ p + 1))).finrank_eq
  rw [hs.finrank_F_quotient_eq_hodgeNumber p, hsub, add_comm] at hquot; exact hquot.symm

theorem notMem_hodgeSupport_iff (hs : HodgeStructureOn W ω n) {p : ℤ} :
    p ∉ hs.hodgeSupport ↔ hs.piece p = ⊥ := by rw [mem_hodgeSupport, not_ne_iff]

/-- **Conjugation symmetry of Hodge support**: `n - p ∈ hs.hodgeSupport ↔ p ∈ hs.hodgeSupport`. -/
theorem sub_mem_hodgeSupport_iff (hs : HodgeStructureOn W ω n) {p : ℤ} :
    n - p ∈ hs.hodgeSupport ↔ p ∈ hs.hodgeSupport :=
  ⟨fun h ↦ by simpa only [sub_sub_cancel] using hs.sub_mem_hodgeSupport h, hs.sub_mem_hodgeSupport⟩

/-- The Hodge support is empty if and only if the ambient vector space is subsingleton. -/
@[simp, grind =]
theorem hodgeSupport_eq_empty_iff (hs : HodgeStructureOn W ω n) :
    hs.hodgeSupport = ∅ ↔ Subsingleton W := by
  rw [Finset.eq_empty_iff_forall_notMem]
  refine ⟨fun h ↦ ⟨fun x y ↦ ?_⟩, fun _ _ ↦ hs.notMem_hodgeSupport_iff.mpr (Subsingleton.elim _ _)⟩
  have hzero : ∀ z : W, z = 0 := fun z ↦ hs.eq_zero_of_proj_eq_zero fun p ↦ by
    have hp := hs.proj_mem p z; rwa [hs.notMem_hodgeSupport_iff.mp (h p), Submodule.mem_bot] at hp
  exact (hzero x).trans (hzero y).symm

/-- Every pure Hodge structure on a nontrivial carrier has nonempty Hodge support. -/
theorem hodgeSupport_nonempty [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeSupport.Nonempty := by
  rw [← Finset.ne_empty_iff_nonempty, ne_eq, hodgeSupport_eq_empty_iff]; exact not_subsingleton W

/-- **Effectivity via Hodge support**: `hs.IsEffective ↔ ∀ p ∈ hs.hodgeSupport, 0 ≤ p ∧ p ≤ n`. -/
theorem isEffective_iff_hodgeSupport (hs : HodgeStructureOn W ω n) :
    hs.IsEffective ↔ ∀ p ∈ hs.hodgeSupport, 0 ≤ p ∧ p ≤ n := by
  simp only [hs.isEffective_iff_piece_ne_bot, mem_hodgeSupport, Set.mem_Icc]

/-- On `[FiniteDimensional ℂ W]`, `finrank ℂ (hs.F p)` sums `h^{q, n-q}` over `q ≥ p` in
`hs.hodgeSupport`. -/
theorem finrank_F_eq_sum_hodgeSupport [FiniteDimensional ℂ W]
    (hs : HodgeStructureOn W ω n) (p : ℤ) :
    Module.finrank ℂ (hs.F p) = ∑ q ∈ hs.hodgeSupport with p ≤ q, hs.hodgeNumber q := by
  obtain ⟨b, hb⟩ := hs.F_bot
  have hc : hs.F (max p b) = ⊥ := hs.F_eq_bot_of_le hb (le_max_right _ _)
  refine Int.leInductionDown (m := max p b)
    (motive := fun r _ ↦
      Module.finrank ℂ (hs.F r) = ∑ q ∈ hs.hodgeSupport with r ≤ q, hs.hodgeNumber q)
    ?_ (fun r _ hr ↦ ?_) p (le_max_left _ _)
  · have hempty : ({q ∈ hs.hodgeSupport | max p b ≤ q} : Finset ℤ) = ∅ :=
      Finset.eq_empty_iff_forall_notMem.mpr fun q hq ↦ by
        rw [Finset.mem_filter, mem_hodgeSupport] at hq
        exact hq.1 (hs.piece_eq_bot_of_F_eq_bot hc hq.2)
    rw [hc, finrank_bot, hempty, Finset.sum_empty]
  · have hstep := hs.finrank_F_eq_finrank_F_succ_add_hodgeNumber (r - 1)
    rw [sub_add_cancel] at hstep; rw [hstep, hr]
    by_cases hmem : r - 1 ∈ hs.hodgeSupport
    · have hins : ({q ∈ hs.hodgeSupport | r - 1 ≤ q} : Finset ℤ) =
          insert (r - 1) ({q ∈ hs.hodgeSupport | r ≤ q} : Finset ℤ) := by
        ext q; simp only [Finset.mem_filter, Finset.mem_insert]
        exact ⟨fun ⟨hq, hle⟩ ↦ (eq_or_lt_of_le hle).elim (Or.inl ·.symm)
            fun _ ↦ Or.inr ⟨hq, by omega⟩,
          fun hq ↦ hq.elim (fun h ↦ ⟨h ▸ hmem, by omega⟩) fun ⟨hq, _⟩ ↦ ⟨hq, by omega⟩⟩
      have hnotMem : r - 1 ∉ ({q ∈ hs.hodgeSupport | r ≤ q} : Finset ℤ) := by
        simp only [Finset.mem_filter, not_and]; omega
      rw [hins, Finset.sum_insert hnotMem, add_comm]
    · have hzero := (hs.hodgeNumber_eq_zero_iff (r - 1)).mpr (hs.notMem_hodgeSupport_iff.mp hmem)
      have hfilt : ({q ∈ hs.hodgeSupport | r - 1 ≤ q} : Finset ℤ) =
          ({q ∈ hs.hodgeSupport | r ≤ q} : Finset ℤ) := by
        ext q; simp only [Finset.mem_filter]
        exact ⟨fun ⟨hq, hle⟩ ↦ ⟨hq, (eq_or_lt_of_le hle).elim (fun h ↦ absurd (h ▸ hq) hmem)
          fun _ ↦ by omega⟩, fun ⟨hq, _⟩ ↦ ⟨hq, by omega⟩⟩
      rw [hzero, add_zero, hfilt]

/-- **Deligne's Hodge level**: `sup_{p ∈ hs.hodgeSupport} (2 * p - n).natAbs`. -/
noncomputable def hodgeLevel (hs : HodgeStructureOn W ω n) : ℕ :=
  hs.hodgeSupport.sup fun p ↦ (2 * p - n).natAbs

theorem hodgeLevel_def (hs : HodgeStructureOn W ω n) :
    hs.hodgeLevel = hs.hodgeSupport.sup fun p ↦ (2 * p - n).natAbs := by rfl

/-- Every nonzero piece `hs.piece p ≠ ⊥` satisfies `(2 * p - n).natAbs ≤ hs.hodgeLevel`. -/
theorem natAbs_two_mul_sub_le_hodgeLevel (hs : HodgeStructureOn W ω n) {p : ℤ}
    (hp : hs.piece p ≠ ⊥) : (2 * p - n).natAbs ≤ hs.hodgeLevel :=
  Finset.le_sup (f := fun q : ℤ ↦ (2 * q - n).natAbs) (hs.mem_hodgeSupport.mpr hp)

/-- Upper-bound characterization of `hs.hodgeLevel`: `hs.hodgeLevel ≤ k` iff every nonzero Hodge
component `hs.piece p ≠ ⊥` satisfies `(2 * p - n).natAbs ≤ k`. -/
@[simp, grind =]
theorem hodgeLevel_le_iff (hs : HodgeStructureOn W ω n) {k : ℕ} :
    hs.hodgeLevel ≤ k ↔ ∀ p, hs.piece p ≠ ⊥ → (2 * p - n).natAbs ≤ k := by simp [hodgeLevel_def]

@[simp]
theorem hodgeLevel_eq_zero_of_subsingleton [Subsingleton W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeLevel = 0 := by
  rw [hodgeLevel_def, hs.hodgeSupport_eq_empty_iff.mpr inferInstance, Finset.sup_empty]; rfl

/-- On `[Nontrivial W]`, `hs.hodgeLevel` is attained by `(2 * p - n).natAbs` on `hodgeSupport`. -/
theorem exists_mem_hodgeSupport_natAbs_eq_hodgeLevel [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    ∃ p ∈ hs.hodgeSupport, (2 * p - n).natAbs = hs.hodgeLevel := by
  obtain ⟨p, hp, heq⟩ :=
    Finset.exists_mem_eq_sup hs.hodgeSupport hs.hodgeSupport_nonempty fun q ↦ (2 * q - n).natAbs
  exact ⟨p, hp, heq.symm⟩

/-- **Symmetric attainment**: on `[Nontrivial W]`, some `p ∈ hs.hodgeSupport` satisfies
`2 * p - n = (hs.hodgeLevel : ℤ)`. -/
theorem exists_mem_hodgeSupport_two_mul_sub_eq_hodgeLevel [Nontrivial W]
    (hs : HodgeStructureOn W ω n) :
    ∃ p ∈ hs.hodgeSupport, 2 * p - n = (hs.hodgeLevel : ℤ) := by
  obtain ⟨p, hp, _⟩ := hs.exists_mem_hodgeSupport_natAbs_eq_hodgeLevel
  rcases le_or_gt 0 (2 * p - n) with _ | _
  · exact ⟨p, hp, by omega⟩
  · exact ⟨n - p, hs.sub_mem_hodgeSupport_iff.mpr hp, by omega⟩

@[simp]
theorem hodgeType_support [FiniteDimensional ℂ W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeType.support = hs.hodgeSupport := by ext p; simp [hs.hodgeNumber_eq_zero_iff]

/-- On a finite-dimensional carrier, `hs.hodgeType.level = hs.hodgeLevel`. -/
@[simp]
theorem hodgeType_level [FiniteDimensional ℂ W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeType.level = hs.hodgeLevel := by
  rw [HodgeType.level_def, hs.hodgeType_support, hs.hodgeType_weight, hs.hodgeLevel_def]

/-- **Parity congruence**: on `[Nontrivial W]`, `Even (hs.hodgeLevel : ℤ) ↔ Even n`. -/
theorem even_hodgeLevel_iff [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    Even (hs.hodgeLevel : ℤ) ↔ Even n := by
  obtain ⟨p, _, hp⟩ := hs.exists_mem_hodgeSupport_two_mul_sub_eq_hodgeLevel; rw [← hp]
  exact ⟨fun ⟨k, _⟩ ↦ ⟨p - k, by omega⟩, fun ⟨k, _⟩ ↦ ⟨p - k, by omega⟩⟩

/-- **Odd parity congruence**: on `[Nontrivial W]`, `Odd (hs.hodgeLevel : ℤ) ↔ Odd n`. -/
theorem odd_hodgeLevel_iff [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    Odd (hs.hodgeLevel : ℤ) ↔ Odd n := by
  rw [← Int.not_even_iff_odd, ← Int.not_even_iff_odd, hs.even_hodgeLevel_iff]

/-- Sharpness of `[Nontrivial W]` in `even_hodgeLevel_iff` on subsingleton carriers in odd
weight. -/
theorem not_even_hodgeLevel_iff_of_subsingleton_of_odd [Subsingleton W]
    (hs : HodgeStructureOn W ω n) (hn : Odd n) : ¬ (Even (hs.hodgeLevel : ℤ) ↔ Even n) := by
  rw [hs.hodgeLevel_eq_zero_of_subsingleton]
  exact fun h ↦ (Int.not_even_iff_odd.mpr hn) (h.mp ⟨0, rfl⟩)

theorem mem_hodgeSupport_tateTwist_iff (hs : HodgeStructureOn W ω n) (m : ℤ) {p : ℤ} :
    p ∈ (hs.tateTwist m).hodgeSupport ↔ p + m ∈ hs.hodgeSupport := by
  simp only [mem_hodgeSupport, tateTwist_piece]

/-- **Tate-twist invariance of Hodge level**: `(hs.tateTwist m).hodgeLevel = hs.hodgeLevel`. -/
@[simp]
theorem hodgeLevel_tateTwist (hs : HodgeStructureOn W ω n) (m : ℤ) :
    (hs.tateTwist m).hodgeLevel = hs.hodgeLevel := by
  refine le_antisymm ((hs.tateTwist m).hodgeLevel_le_iff.mpr fun p hp ↦ ?_)
    (hs.hodgeLevel_le_iff.mpr fun q hq ↦ ?_)
  · rw [tateTwist_piece] at hp; rw [show 2 * p - (n - 2 * m) = 2 * (p + m) - n by ring]
    exact hs.natAbs_two_mul_sub_le_hodgeLevel hp
  · have hq' : (hs.tateTwist m).piece (q - m) ≠ ⊥ := by
      simpa only [tateTwist_piece, sub_add_cancel] using hq
    rw [show 2 * q - n = 2 * (q - m) - (n - 2 * m) by ring]
    exact (hs.tateTwist m).natAbs_two_mul_sub_le_hodgeLevel hq'

/-- `hs.dual.piece p` vanishes iff `hs.piece (-p)` vanishes (without finite-dimensionality). -/
theorem dual_piece_eq_bot_iff (hs : HodgeStructureOn W ω n) (p : ℤ) :
    hs.dual.piece p = ⊥ ↔ hs.piece (-p) = ⊥ := by
  rw [hs.dual_piece p, Submodule.dualAnnihilator_eq_bot_iff]
  have hcompl := hs.isCompl_piece_conjF_sup_F (-p)
  rw [show n + 1 - -p = n + 1 + p by omega, show -p + 1 = 1 - p by omega, sup_comm] at hcompl
  exact ⟨fun htop ↦ eq_bot_of_isCompl_top (htop ▸ hcompl),
    fun hbot ↦ eq_top_of_bot_isCompl (hbot ▸ hcompl)⟩

/-- **Dual invariance of Hodge level** (unconditional, without finite-dimensionality). -/
@[simp]
theorem hodgeLevel_dual (hs : HodgeStructureOn W ω n) : hs.dual.hodgeLevel = hs.hodgeLevel := by
  refine le_antisymm (hs.dual.hodgeLevel_le_iff.mpr fun p hp ↦ ?_)
    (hs.hodgeLevel_le_iff.mpr fun q hq ↦ ?_)
  · have hp' : hs.piece (-p) ≠ ⊥ := by rwa [ne_eq, ← hs.dual_piece_eq_bot_iff]
    rw [← Int.natAbs_neg, show -(2 * p - -n) = 2 * -p - n by ring]
    exact hs.natAbs_two_mul_sub_le_hodgeLevel hp'
  · have hq' : hs.dual.piece (-q) ≠ ⊥ := by rwa [ne_eq, hs.dual_piece_eq_bot_iff, neg_neg]
    rw [← Int.natAbs_neg, show -(2 * q - n) = 2 * -q - -n by ring]
    exact hs.dual.natAbs_two_mul_sub_le_hodgeLevel hq'

/-- Unconditional level-`0` criterion: `hs.hodgeLevel = 0 ↔ ∀ p ∈ hs.hodgeSupport, 2 * p = n`. -/
theorem hodgeLevel_eq_zero_iff (hs : HodgeStructureOn W ω n) :
    hs.hodgeLevel = 0 ↔ ∀ p ∈ hs.hodgeSupport, 2 * p = n := by
  rw [← Nat.le_zero, hodgeLevel_le_iff]
  exact ⟨fun h p hp ↦ by have := h p (hs.mem_hodgeSupport.mp hp); omega,
    fun h p hp ↦ by have := h p (hs.mem_hodgeSupport.mpr hp); omega⟩

/-- **Level-`0` classification (component form)**: on `[Nontrivial W]`, `hs.hodgeLevel = 0` iff
`n = 2 * m` and `hs.piece m = ⊤`. -/
theorem hodgeLevel_eq_zero_iff_exists_piece_eq_top [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeLevel = 0 ↔ ∃ m : ℤ, n = 2 * m ∧ hs.piece m = ⊤ := by
  rw [hs.hodgeLevel_eq_zero_iff]
  refine ⟨fun h ↦ ?_, fun ⟨m, hn, htop⟩ p hp ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hs.hodgeSupport_nonempty
    refine ⟨m, (h m hm).symm, top_unique fun x _ ↦ ?_⟩
    have hsupp : hs.hodgeSupport = {m} := by
      ext p; simp only [Finset.mem_singleton]
      exact ⟨fun hp ↦ by have := h p hp; have := h m hm; omega, fun hp ↦ hp ▸ hm⟩
    rw [← hs.sum_proj_hodgeSupport x, hsupp, Finset.sum_singleton]; exact hs.proj_mem m x
  · by_contra hpm
    have hp_ne : p ≠ m := fun heq ↦ hpm (by omega)
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hs.mem_hodgeSupport.mp hp)
    exact hx0 ((hs.proj_apply_of_mem (htop ▸ Submodule.mem_top : x ∈ hs.piece m)).symm.trans
      (hs.proj_apply_eq_zero_of_mem_of_ne hx hp_ne))

/-- **Level-`0` classification (filtration form)**: on `[Nontrivial W]`, `hs.hodgeLevel = 0` iff
`n = 2 * m` and `hs.F p = if p ≤ m then ⊤ else ⊥`. -/
theorem hodgeLevel_eq_zero_iff_exists_F_eq_ite [Nontrivial W] (hs : HodgeStructureOn W ω n) :
    hs.hodgeLevel = 0 ↔ ∃ m : ℤ, n = 2 * m ∧ ∀ p, hs.F p = if p ≤ m then ⊤ else ⊥ := by
  rw [hs.hodgeLevel_eq_zero_iff_exists_piece_eq_top]
  refine ⟨fun ⟨m, hn, htop⟩ ↦ ⟨m, hn, fun p ↦ ?_⟩, fun ⟨m, hn, hF⟩ ↦ ⟨m, hn, ?_⟩⟩
  · have hother : ∀ q ≠ m, hs.piece q = ⊥ := fun q hqm ↦
      (Submodule.eq_bot_iff _).mpr fun x hx ↦ by
        rw [← hs.proj_apply_of_mem (htop ▸ Submodule.mem_top : x ∈ hs.piece m),
          hs.proj_apply_eq_zero_of_mem_of_ne hx hqm]
    rw [hs.F_eq_iSup_piece p]; split_ifs with hpm
    · exact top_unique (htop ▸ le_iSup₂_of_le m hpm le_rfl)
    · exact bot_unique (iSup₂_le fun q _ ↦ by rw [hother q (by omega)])
  · have hFm : hs.F m = ⊤ := by simp [hF]
    have hFsucc : hs.F (m + 1) = ⊥ := by
      rw [hF]; exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
    have h := hs.F_eq_piece_sup_succ m; rwa [hFm, hFsucc, sup_bot_eq, eq_comm] at h

private theorem I_zpow_eq_one_iff (k : ℤ) : Complex.I ^ k = 1 ↔ 4 ∣ k := by
  rw [Complex.I_zpow_eq_zpow_mod, Int.dvd_iff_emod_eq_zero]
  obtain h | h | h | h : k % 4 = 0 ∨ k % 4 = 1 ∨ k % 4 = 2 ∨ k % 4 = 3 := by omega
  all_goals norm_num [h, Complex.ext_iff]

/-- Triviality of the Weil operator: `4 ∣ (2 * p - n)` for every `p ∈ hs.hodgeSupport`. -/
theorem weilOperator_eq_id_iff (hs : HodgeStructureOn W ω n) :
    hs.weilOperator = LinearMap.id ↔ ∀ p ∈ hs.hodgeSupport, 4 ∣ 2 * p - n := by
  refine ⟨fun h p hp ↦ ?_, fun h ↦ (hs.weilOperator_unique LinearMap.id fun p x hx ↦ ?_).symm⟩
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hs.mem_hodgeSupport.mp hp)
    have hx' : hs.weilOperator x = x := by rw [h]; rfl
    rw [hs.weilOperator_apply_of_mem hx] at hx'
    have hsmul : (Complex.I ^ (2 * p - n) - 1) • x = 0 := by rw [sub_smul, hx', one_smul, sub_self]
    exact (I_zpow_eq_one_iff _).mp (sub_eq_zero.mp ((smul_eq_zero.mp hsmul).resolve_right hx0))
  · rcases eq_or_ne x 0 with rfl | hx0
    · simp
    · have hp := hs.mem_hodgeSupport.mpr ((Submodule.ne_bot_iff _).mpr ⟨x, hx, hx0⟩)
      rw [(I_zpow_eq_one_iff _).mpr (h p hp), one_smul, LinearMap.id_apply]

/-- Every pure Hodge structure of Hodge level `0` has trivial Weil operator. -/
theorem weilOperator_eq_id_of_hodgeLevel_eq_zero (hs : HodgeStructureOn W ω n)
    (h : hs.hodgeLevel = 0) : hs.weilOperator = LinearMap.id :=
  hs.weilOperator_eq_id_iff.mpr fun p hp ↦
    ⟨0, by have := hs.hodgeLevel_eq_zero_iff.mp h p hp; omega⟩

/-- **Level-`1` classification in odd weight `n = 2 * m + 1`**: `hs.hodgeLevel ≤ 1` iff every
`p ∈ hs.hodgeSupport` equals `m` or `m + 1`. -/
theorem hodgeLevel_le_one_iff_of_odd (hs : HodgeStructureOn W ω n) {m : ℤ} (hn : n = 2 * m + 1) :
    hs.hodgeLevel ≤ 1 ↔ ∀ p ∈ hs.hodgeSupport, p = m ∨ p = m + 1 := by
  rw [hodgeLevel_le_iff]
  exact ⟨fun h p hp ↦ by have := h p (hs.mem_hodgeSupport.mp hp); omega,
    fun h p hp ↦ by have := h p (hs.mem_hodgeSupport.mpr hp); omega⟩

/-- **Level-`1` classification via Tate twist**: for `n = 2 * m + 1`, `hs.hodgeLevel ≤ 1` iff
`(hs.tateTwist m).IsEffective`. -/
theorem hodgeLevel_le_one_iff_isEffective_tateTwist (hs : HodgeStructureOn W ω n) {m : ℤ}
    (hn : n = 2 * m + 1) : hs.hodgeLevel ≤ 1 ↔ (hs.tateTwist m).IsEffective := by
  rw [hs.hodgeLevel_le_one_iff_of_odd hn, (hs.tateTwist m).isEffective_iff_hodgeSupport]
  refine ⟨fun h q hq ↦ ?_, fun h p hp ↦ ?_⟩
  · have := h (q + m) ((hs.mem_hodgeSupport_tateTwist_iff m).mp hq); omega
  · have hpm := (hs.mem_hodgeSupport_tateTwist_iff m (p := p - m)).mpr
      (by simpa only [sub_add_cancel] using hp)
    have := h (p - m) hpm; omega

/-- On `[Nontrivial W]` with `n = 2 * m + 1`, `hs.hodgeLevel = 1` iff every `p ∈ hs.hodgeSupport`
equals `m` or `m + 1`. -/
theorem hodgeLevel_eq_one_iff_of_odd [Nontrivial W] (hs : HodgeStructureOn W ω n) {m : ℤ}
    (hn : n = 2 * m + 1) : hs.hodgeLevel = 1 ↔ ∀ p ∈ hs.hodgeSupport, p = m ∨ p = m + 1 := by
  have hle : hs.hodgeLevel = 1 ↔ hs.hodgeLevel ≤ 1 := by
    obtain ⟨_, _⟩ := hs.odd_hodgeLevel_iff.mpr ⟨m, hn⟩; omega
  exact hle.trans (hs.hodgeLevel_le_one_iff_of_odd hn)

/-- On `[Nontrivial W]` with `n = 2 * m + 1`, `hs.hodgeLevel = 1 ↔ (hs.tateTwist m).IsEffective`. -/
theorem hodgeLevel_eq_one_iff_isEffective_tateTwist [Nontrivial W]
    (hs : HodgeStructureOn W ω n) {m : ℤ} (hn : n = 2 * m + 1) :
    hs.hodgeLevel = 1 ↔ (hs.tateTwist m).IsEffective := by
  rw [hs.hodgeLevel_eq_one_iff_of_odd hn, ← hs.hodgeLevel_le_one_iff_of_odd hn,
    hs.hodgeLevel_le_one_iff_isEffective_tateTwist hn]

/-- Weight-`1` specialization on `[Nontrivial W]`: `hs.hodgeLevel = 1 ↔ hs.IsEffective`. -/
theorem hodgeLevel_eq_one_iff_isEffective [Nontrivial W] (hs : HodgeStructureOn W ω 1) :
    hs.hodgeLevel = 1 ↔ hs.IsEffective := by
  rw [hs.hodgeLevel_eq_one_iff_isEffective_tateTwist (m := 0) (by ring),
    hs.isEffective_tateTwist_iff, hs.isEffective_iff]

end SingleCarrier

section MultiCarrier

variable {W₁ : Type u} {W₂ : Type v} {W₃ : Type w}
variable [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
variable [AddCommGroup W₃] [Module ℂ W₃]
variable {ω₁ : Conjugation W₁} {ω₂ : Conjugation W₂} {ω₃ : Conjugation W₃}
variable {Ω : Conjugation (W₁ × W₂)} {n n₁ n₂ : ℤ}
variable {hs₁ : HodgeStructureOn W₁ ω₁ n} {hs₂ : HodgeStructureOn W₂ ω₂ n}
variable {hs₃ : HodgeStructureOn W₃ ω₃ n} {U : Submodule ℂ W₁} {g : W₁ →ₗ[ℂ] W₂}

namespace IsMorphism

/-- Linear map induced on `H^{p, n-p}` by a morphism of pure Hodge structures. -/
noncomputable def pieceMap (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) : hs₁.piece p →ₗ[ℂ] hs₂.piece p :=
  g.restrict fun x hx ↦ hg.map_piece_le p ⟨x, hx, rfl⟩

theorem pieceMap_def (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    hg.pieceMap p = g.restrict fun x hx ↦ hg.map_piece_le p ⟨x, hx, rfl⟩ := by rfl

@[simp, grind =]
theorem coe_pieceMap_apply (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) (x : hs₁.piece p) :
    (hg.pieceMap p x : W₂) = g x.val := by rfl

@[simp]
theorem pieceMap_id (hs : HodgeStructureOn W₁ ω₁ n) (p : ℤ) :
    (IsMorphism.id hs).pieceMap p = LinearMap.id := by ext x; rfl

/-- Functoriality of `pieceMap` under composition of Hodge morphisms. -/
theorem pieceMap_comp {g' : W₂ →ₗ[ℂ] W₃} (hg' : IsMorphism hs₂ hs₃ g')
    (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    (hg'.comp hg).pieceMap p = hg'.pieceMap p ∘ₗ hg.pieceMap p := by ext x; rfl

/-- Linear map induced on `F^p / F^{p+1}` by a morphism of pure Hodge structures. -/
noncomputable def gradedMap (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    (hs₁.F p ⧸ (hs₁.F (p + 1)).submoduleOf (hs₁.F p)) →ₗ[ℂ]
      (hs₂.F p ⧸ (hs₂.F (p + 1)).submoduleOf (hs₂.F p)) :=
  Submodule.mapQ ((hs₁.F (p + 1)).submoduleOf (hs₁.F p)) ((hs₂.F (p + 1)).submoduleOf (hs₂.F p))
    (g.restrict fun x hx ↦ hg.map_F_le p ⟨x, hx, rfl⟩)
    fun x hx ↦ hg.map_F_le (p + 1) ⟨x.val, hx, rfl⟩

theorem gradedMap_def (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    hg.gradedMap p = Submodule.mapQ ((hs₁.F (p + 1)).submoduleOf (hs₁.F p))
      ((hs₂.F (p + 1)).submoduleOf (hs₂.F p)) (g.restrict fun x hx ↦ hg.map_F_le p ⟨x, hx, rfl⟩)
      fun x hx ↦ hg.map_F_le (p + 1) ⟨x.val, hx, rfl⟩ := by rfl

@[simp, grind =]
theorem gradedMap_mk (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) (x : hs₁.F p) :
    hg.gradedMap p (Submodule.Quotient.mk x) =
      Submodule.Quotient.mk ⟨g x.val, hg.map_F_le p ⟨x.val, x.property, rfl⟩⟩ := by rfl

@[simp]
theorem gradedMap_id (hs : HodgeStructureOn W₁ ω₁ n) (p : ℤ) :
    (IsMorphism.id hs).gradedMap p = LinearMap.id := by ext ⟨_, _⟩; rfl

/-- Functoriality of `gradedMap` under composition of Hodge morphisms. -/
theorem gradedMap_comp {g' : W₂ →ₗ[ℂ] W₃} (hg' : IsMorphism hs₂ hs₃ g')
    (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    (hg'.comp hg).gradedMap p = hg'.gradedMap p ∘ₗ hg.gradedMap p := by ext ⟨_, _⟩; rfl

/-- Bundled naturality of `pieceGradedEquiv` with respect to morphisms of pure Hodge structures. -/
theorem gradedMap_comp_pieceGradedEquiv (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    hg.gradedMap p ∘ₗ (hs₁.pieceGradedEquiv p).toLinearMap =
      (hs₂.pieceGradedEquiv p).toLinearMap ∘ₗ hg.pieceMap p := by ext x; rfl

/-- Naturality of `(pieceGradedEquiv p).symm` with respect to morphisms of pure Hodge structures. -/
theorem pieceGradedEquiv_symm_comp_gradedMap (hg : IsMorphism hs₁ hs₂ g) (p : ℤ) :
    (hs₂.pieceGradedEquiv p).symm.toLinearMap ∘ₗ hg.gradedMap p =
      hg.pieceMap p ∘ₗ (hs₁.pieceGradedEquiv p).symm.toLinearMap := by
  refine LinearMap.ext fun z ↦ Submodule.Quotient.induction_on _ z fun x ↦ Subtype.ext ?_
  simpa only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, gradedMap_mk,
    coe_pieceGradedEquiv_symm_mk,
    coe_pieceMap_apply] using hg.proj_apply p x.val

/-- An injective morphism of pure Hodge structures does not increase Hodge level. -/
theorem hodgeLevel_le_of_injective (hg : IsMorphism hs₁ hs₂ g) (hgi : Function.Injective g) :
    hs₁.hodgeLevel ≤ hs₂.hodgeLevel := by
  refine Finset.sup_mono fun p hp ↦ ?_
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hs₁.mem_hodgeSupport.mp hp)
  exact hs₂.mem_hodgeSupport.mpr ((Submodule.ne_bot_iff _).mpr
    ⟨g x, hg.map_piece_le p ⟨x, hx, rfl⟩, fun h0 ↦ hx0 (hgi (by simpa using h0))⟩)

/-- A surjective morphism of pure Hodge structures does not increase Hodge level. -/
theorem hodgeLevel_le_of_surjective (hg : IsMorphism hs₁ hs₂ g) (hgs : Function.Surjective g) :
    hs₂.hodgeLevel ≤ hs₁.hodgeLevel := by
  refine Finset.sup_mono fun p hp ↦ ?_
  have hpiece : hs₂.piece p = (hs₁.piece p).map g := by
    simpa only [LinearMap.range_eq_top.mpr hgs, top_inf_eq] using hg.range_inf_piece p
  rw [mem_hodgeSupport] at hp ⊢; exact fun hbot ↦ hp (by rw [hpiece, hbot, Submodule.map_bot])

/-- A bijective morphism of pure Hodge structures preserves Hodge level. -/
theorem hodgeLevel_eq_of_bijective (hg : IsMorphism hs₁ hs₂ g) (hgb : Function.Bijective g) :
    hs₁.hodgeLevel = hs₂.hodgeLevel :=
  le_antisymm (hg.hodgeLevel_le_of_injective hgb.1) (hg.hodgeLevel_le_of_surjective hgb.2)

end IsMorphism

namespace IsSubstructure

/-- **Short-exact-sequence union formula**: `hs₁.hodgeSupport` is the union of the Hodge supports
of `U` and `W₁ ⧸ U`. -/
theorem hodgeSupport_eq_union (hU : hs₁.IsSubstructure U) :
    hs₁.hodgeSupport = hU.hodgeStructure.hodgeSupport ∪ hU.quotient.hodgeSupport := by
  refine le_antisymm (fun p hp ↦ ?_) (Finset.union_subset (fun p hp ↦ ?_) fun p hp ↦ ?_)
  · rw [Finset.mem_union, mem_hodgeSupport, mem_hodgeSupport, hU.hodgeStructure_piece,
      hU.quotient_piece]
    obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hs₁.mem_hodgeSupport.mp hp)
    by_cases hxU : x ∈ U
    · exact Or.inl ((Submodule.ne_bot_iff _).mpr ⟨⟨x, hxU⟩, hx, Subtype.coe_ne_coe.mp hx0⟩)
    · refine Or.inr ((Submodule.ne_bot_iff _).mpr ⟨U.mkQ x, Submodule.mem_map_of_mem hx, ?_⟩)
      rwa [Submodule.mkQ_apply, ne_eq, Submodule.Quotient.mk_eq_zero]
  · rw [mem_hodgeSupport, hU.hodgeStructure_piece] at hp
    exact hs₁.mem_hodgeSupport.mpr fun h ↦ hp (by rw [h, Submodule.comap_bot, U.ker_subtype])
  · rw [mem_hodgeSupport, hU.quotient_piece] at hp
    exact hs₁.mem_hodgeSupport.mpr fun h ↦ hp (by rw [h, Submodule.map_bot])

/-- **Short-exact-sequence maximum formula**: `hs₁.hodgeLevel` is the maximum of the levels of `U`
and `W₁ ⧸ U`. -/
theorem hodgeLevel_eq_max (hU : hs₁.IsSubstructure U) :
    hs₁.hodgeLevel = max hU.hodgeStructure.hodgeLevel hU.quotient.hodgeLevel := by
  rw [hodgeLevel_def, hU.hodgeSupport_eq_union, Finset.sup_union, ← hodgeLevel_def,
    ← hodgeLevel_def]

/-- A sub-Hodge structure has Hodge level at most that of the ambient structure. -/
theorem hodgeLevel_hodgeStructure_le (hU : hs₁.IsSubstructure U) :
    hU.hodgeStructure.hodgeLevel ≤ hs₁.hodgeLevel := by
  rw [hU.hodgeLevel_eq_max]; exact le_max_left _ _

/-- A quotient by a sub-Hodge structure has Hodge level at most that of the ambient structure. -/
theorem hodgeLevel_quotient_le (hU : hs₁.IsSubstructure U) :
    hU.quotient.hodgeLevel ≤ hs₁.hodgeLevel := by
  rw [hU.hodgeLevel_eq_max]; exact le_max_right _ _

end IsSubstructure

@[simp]
theorem hodgeSupport_comap (e : W₁ ≃ₗ[ℂ] W₂)
    (he : ∀ x, e (ω₁.toEquiv x) = ω₂.toEquiv (e x)) (hs : HodgeStructureOn W₂ ω₂ n) :
    (hs.comap e he).hodgeSupport = hs.hodgeSupport := by
  ext p; simp only [mem_hodgeSupport, comap_piece, ne_eq, Submodule.comap_equiv_eq_map_symm,
    map_semilinear_eq_bot_iff e.symm.injective]

/-- Pullback along a conjugation-equivariant linear equivalence preserves Hodge level. -/
@[simp]
theorem hodgeLevel_comap (e : W₁ ≃ₗ[ℂ] W₂)
    (he : ∀ x, e (ω₁.toEquiv x) = ω₂.toEquiv (e x)) (hs : HodgeStructureOn W₂ ω₂ n) :
    (hs.comap e he).hodgeLevel = hs.hodgeLevel := by
  rw [hodgeLevel_def, hodgeSupport_comap, hodgeLevel_def]

private theorem prod_eq_bot_iff {A : Submodule ℂ W₁} {B : Submodule ℂ W₂} :
    A.prod B = ⊥ ↔ A = ⊥ ∧ B = ⊥ := by
  refine ⟨fun h ↦ ⟨(Submodule.eq_bot_iff _).mpr fun a ha ↦ ?_,
      (Submodule.eq_bot_iff _).mpr fun b hb ↦ ?_⟩,
    fun ⟨hA, hB⟩ ↦ by rw [hA, hB]; ext ⟨_, _⟩; simp⟩
  · have hm : ((a, (0 : W₂)) : W₁ × W₂) ∈ A.prod B := ⟨ha, B.zero_mem⟩
    rw [h, Submodule.mem_bot] at hm; exact congrArg Prod.fst hm
  · have hm : (((0 : W₁), b) : W₁ × W₂) ∈ A.prod B := ⟨A.zero_mem, hb⟩
    rw [h, Submodule.mem_bot] at hm; exact congrArg Prod.snd hm

@[simp]
theorem hodgeSupport_prod (hs : HodgeStructureOn W₁ ω₁ n) (hs' : HodgeStructureOn W₂ ω₂ n)
    (hΩ : ∀ x : W₁ × W₂, Ω.toEquiv x = (ω₁.toEquiv x.1, ω₂.toEquiv x.2)) :
    (hs.prod hs' hΩ).hodgeSupport = hs.hodgeSupport ∪ hs'.hodgeSupport := by
  ext p; simp only [mem_hodgeSupport, prod_piece, ne_eq, prod_eq_bot_iff, not_and_or,
    Finset.mem_union]

/-- The Hodge level of a direct-sum pure Hodge structure is the maximum of the two levels. -/
@[simp]
theorem hodgeLevel_prod (hs : HodgeStructureOn W₁ ω₁ n) (hs' : HodgeStructureOn W₂ ω₂ n)
    (hΩ : ∀ x : W₁ × W₂, Ω.toEquiv x = (ω₁.toEquiv x.1, ω₂.toEquiv x.2)) :
    (hs.prod hs' hΩ).hodgeLevel = max hs.hodgeLevel hs'.hodgeLevel := by
  rw [hodgeLevel_def, hodgeSupport_prod, Finset.sup_union, ← hodgeLevel_def, ← hodgeLevel_def]

private theorem tmul_ne_zero_of_ne_zero {x : W₁} {y : W₂} (hx : x ≠ 0) (hy : y ≠ 0) :
    x ⊗ₜ[ℂ] y ≠ 0 := by
  obtain ⟨φ, hφ⟩ := Module.Projective.exists_dual_eq_one ℂ hx
  obtain ⟨ψ, hψ⟩ := Module.Projective.exists_dual_eq_one ℂ hy
  intro h0
  have h1 : TensorProduct.lid ℂ ℂ (TensorProduct.map φ ψ (x ⊗ₜ[ℂ] y)) = 1 := by simp [hφ, hψ]
  rw [h0, map_zero, map_zero] at h1; exact zero_ne_one h1

/-- `p` lies in `(hs₁.tensorProduct hs₂).hodgeSupport` iff `p = r + s` for some
`r ∈ hs₁.hodgeSupport` and `s ∈ hs₂.hodgeSupport` (without finite-dimensionality). -/
theorem mem_hodgeSupport_tensorProduct_iff (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) {p : ℤ} :
    p ∈ (hs₁.tensorProduct hs₂).hodgeSupport ↔
      ∃ r ∈ hs₁.hodgeSupport, p - r ∈ hs₂.hodgeSupport := by
  rw [mem_hodgeSupport]
  refine ⟨fun hp ↦ ?_, fun ⟨r, hr, hs⟩ ↦ ?_⟩
  · by_contra! hbot; refine hp (bot_unique ?_)
    rw [tensorProduct_piece_eq_iSup]; refine iSup_le fun r ↦ ?_
    by_cases hr : hs₁.piece r = ⊥
    · rw [hr, Submodule.map₂_bot_left]
    · rw [hs₂.notMem_hodgeSupport_iff.mp (hbot r (hs₁.mem_hodgeSupport.mpr hr)),
        Submodule.map₂_bot_right]
  · obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp (hs₁.mem_hodgeSupport.mp hr)
    obtain ⟨y, hy, hy0⟩ := (Submodule.ne_bot_iff _).mp (hs₂.mem_hodgeSupport.mp hs)
    refine (Submodule.ne_bot_iff _).mpr ⟨x ⊗ₜ[ℂ] y, ?_, tmul_ne_zero_of_ne_zero hx0 hy0⟩
    simpa only [add_sub_cancel] using hs₁.tmul_mem_tensorProduct hs₂ hx hy

/-- **Subadditivity of Hodge level under tensor product** (unconditional). -/
theorem hodgeLevel_tensorProduct_le (hs₁ : HodgeStructureOn W₁ ω₁ n₁)
    (hs₂ : HodgeStructureOn W₂ ω₂ n₂) :
    (hs₁.tensorProduct hs₂).hodgeLevel ≤ hs₁.hodgeLevel + hs₂.hodgeLevel := by
  rw [hodgeLevel_le_iff]; intro p hp
  obtain ⟨r, hr, hs⟩ := (hs₁.mem_hodgeSupport_tensorProduct_iff hs₂).mp
    ((hs₁.tensorProduct hs₂).mem_hodgeSupport.mpr hp)
  rw [show 2 * p - (n₁ + n₂) = (2 * r - n₁) + (2 * (p - r) - n₂) by ring]
  exact (Int.natAbs_add_le _ _).trans
    (Nat.add_le_add (hs₁.natAbs_two_mul_sub_le_hodgeLevel (hs₁.mem_hodgeSupport.mp hr))
      (hs₂.natAbs_two_mul_sub_le_hodgeLevel (hs₂.mem_hodgeSupport.mp hs)))

/-- **Exact additivity of Hodge level under tensor product** on nontrivial carriers (without
finite-dimensionality). -/
@[simp]
theorem hodgeLevel_tensorProduct [Nontrivial W₁] [Nontrivial W₂]
    (hs₁ : HodgeStructureOn W₁ ω₁ n₁) (hs₂ : HodgeStructureOn W₂ ω₂ n₂) :
    (hs₁.tensorProduct hs₂).hodgeLevel = hs₁.hodgeLevel + hs₂.hodgeLevel := by
  refine le_antisymm (hs₁.hodgeLevel_tensorProduct_le hs₂) ?_
  obtain ⟨p₁, hp₁, h₁⟩ := hs₁.exists_mem_hodgeSupport_two_mul_sub_eq_hodgeLevel
  obtain ⟨p₂, hp₂, h₂⟩ := hs₂.exists_mem_hodgeSupport_two_mul_sub_eq_hodgeLevel
  have hmem : p₁ + p₂ ∈ (hs₁.tensorProduct hs₂).hodgeSupport :=
    (hs₁.mem_hodgeSupport_tensorProduct_iff hs₂).mpr ⟨p₁, hp₁, by simpa only [add_sub_cancel_left]⟩
  have hle := (hs₁.tensorProduct hs₂).natAbs_two_mul_sub_le_hodgeLevel
    ((hs₁.tensorProduct hs₂).mem_hodgeSupport.mp hmem)
  have hexp : 2 * (p₁ + p₂) - (n₁ + n₂) = (hs₁.hodgeLevel : ℤ) + (hs₂.hodgeLevel : ℤ) := by
    calc 2 * (p₁ + p₂) - (n₁ + n₂) = (2 * p₁ - n₁) + (2 * p₂ - n₂) := by ring
      _ = (hs₁.hodgeLevel : ℤ) + (hs₂.hodgeLevel : ℤ) := by rw [h₁, h₂]
  omega

end MultiCarrier

end HodgeStructureOn

/-- Concrete sharpness witness in weight `n = 1` on `Fin 0 → ℂ`: a subsingleton carrier has Hodge
level `0`, violating parity congruence in odd weight. -/
theorem exists_subsingleton_weight_one_hodgeLevel_zero :
    ∃ (ω : Conjugation (Fin 0 → ℂ)) (hs : HodgeStructureOn (Fin 0 → ℂ) ω 1),
      Subsingleton (Fin 0 → ℂ) ∧ hs.hodgeLevel = 0 ∧
        ¬ (Even (hs.hodgeLevel : ℤ) ↔ Even (1 : ℤ)) := by
  let ω : Conjugation (Fin 0 → ℂ) :=
    { toEquiv :=
        { toFun := id, invFun := id, map_add' := fun _ _ ↦ Subsingleton.elim _ _
          map_smul' := fun _ _ ↦ Subsingleton.elim _ _
          left_inv := fun _ ↦ Subsingleton.elim _ _, right_inv := fun _ ↦ Subsingleton.elim _ _ }
      involutive := fun _ ↦ Subsingleton.elim _ _ }
  let hs : HodgeStructureOn (Fin 0 → ℂ) ω 1 :=
    { F := fun _ ↦ ⊥, F_antitone := fun _ _ _ ↦ le_rfl, F_top := ⟨0, Subsingleton.elim _ _⟩
      opposed := fun _ ↦ ⟨by simp, by rw [codisjoint_iff]; exact Subsingleton.elim _ _⟩ }
  exact ⟨ω, hs, inferInstance, hs.hodgeLevel_eq_zero_of_subsingleton,
    hs.not_even_hodgeLevel_iff_of_subsingleton_of_odd odd_one⟩

@[simp]
theorem hodgeSupport_tate (m : ℤ) : (tate m).hodgeSupport = {-m} := by ext p; simp [tate_piece]

/-- Every Tate Hodge structure `tate m` ($\mathbb{Z}(m)$) has Hodge level `0`. -/
@[simp]
theorem hodgeLevel_tate (m : ℤ) : (tate m).hodgeLevel = 0 := by
  rw [HodgeStructureOn.hodgeLevel_def, hodgeSupport_tate, Finset.sup_singleton]; omega

@[simp]
theorem tateHodgeType_level (m : ℤ) : (tateHodgeType m).level = 0 := by
  rw [← tate_hodgeType, HodgeStructureOn.hodgeType_level, hodgeLevel_tate]

namespace HodgeStructure

variable {V V' Vℂ V'ℂ : Type*} [AddCommGroup V] [AddCommGroup V']
variable [AddCommGroup Vℂ] [Module ℂ Vℂ] [AddCommGroup V'ℂ] [Module ℂ V'ℂ]
variable {ιℂ : V →ₗ[ℤ] Vℂ} {ι'ℂ : V' →ₗ[ℤ] V'ℂ}
variable {hℂ : IsBaseChange ℂ ιℂ} {h'ℂ : IsBaseChange ℂ ι'ℂ} {n n' : ℤ}

/-- Dualizing an integral pure Hodge structure on a finite free lattice preserves Hodge level. -/
@[simp]
theorem hodgeLevel_dual [Module.Free ℤ V] [Module.Finite ℤ V] (hs : HodgeStructure hℂ n) :
    hs.dual.hodgeLevel = hs.hodgeLevel := by
  have hEq : hs.dual.hodgeSupport = (HodgeStructureOn.dual hs).hodgeSupport := by ext p; simp
  rw [HodgeStructureOn.hodgeLevel_def, hEq, ← HodgeStructureOn.hodgeLevel_def,
    HodgeStructureOn.hodgeLevel_dual]

/-- Tensoring two integral pure Hodge structures on nontrivial complex carriers adds their Hodge
levels. -/
@[simp]
theorem hodgeLevel_tensorProduct [Nontrivial Vℂ] [Nontrivial V'ℂ]
    (hs : HodgeStructure hℂ n) (hs' : HodgeStructure h'ℂ n') :
    (hs.tensorProduct hs').hodgeLevel = hs.hodgeLevel + hs'.hodgeLevel := by
  have hEq : (hs.tensorProduct hs').hodgeSupport =
      (HodgeStructureOn.tensorProduct hs hs').hodgeSupport := by ext p; simp
  rw [HodgeStructureOn.hodgeLevel_def, hEq, ← HodgeStructureOn.hodgeLevel_def,
    HodgeStructureOn.hodgeLevel_tensorProduct]

end HodgeStructure

/-- Factor-swapping conjugate-linear involution `(z, w) ↦ (conj w, conj z)` on `ℂ × ℂ`. -/
def swapConj : Conjugation (ℂ × ℂ) where
  toEquiv :=
    { toFun := fun x ↦ (starRingEnd ℂ x.2, starRingEnd ℂ x.1)
      invFun := fun x ↦ (starRingEnd ℂ x.2, starRingEnd ℂ x.1)
      map_add' := fun _ _ ↦ by simp, map_smul' := fun _ _ ↦ by ext <;> simp
      left_inv := fun _ ↦ by ext <;> simp, right_inv := fun _ ↦ by ext <;> simp }
  involutive _ := by ext <;> simp

@[simp]
theorem swapConj_toEquiv_apply (x : ℂ × ℂ) :
    swapConj.toEquiv x = (starRingEnd ℂ x.2, starRingEnd ℂ x.1) := by rfl

private theorem map_swapConj_top_prod_bot :
    ((⊤ : Submodule ℂ ℂ).prod (⊥ : Submodule ℂ ℂ)).map swapConj.toEquiv.toLinearMap =
      (⊥ : Submodule ℂ ℂ).prod ⊤ := by
  refine le_antisymm ?_ fun x hx ↦ ⟨(starRingEnd ℂ x.2, 0), ⟨Submodule.mem_top, rfl⟩, ?_⟩
  · rintro _ ⟨y, ⟨_, hy2⟩, rfl⟩; exact ⟨by simp [show y.2 = 0 from hy2], Submodule.mem_top⟩
  · ext <;> simp [show x.1 = 0 from hx.1]

private def swapPiece (p q r : ℤ) : Submodule ℂ (ℂ × ℂ) :=
  if r = p then (⊤ : Submodule ℂ ℂ).prod ⊥ else if r = q then (⊥ : Submodule ℂ ℂ).prod ⊤ else ⊥

private theorem isHodgeDecomposition_swapPiece {p q n : ℤ} (hpq : p ≠ q) (hn : p + q = n) :
    IsHodgeDecomposition swapConj n (swapPiece p q) where
  isInternal := by
    classical
    have hAB := (isCompl_top_bot : IsCompl (⊤ : Submodule ℂ ℂ) ⊥).prod
      (isCompl_bot_top : IsCompl (⊥ : Submodule ℂ ℂ) ⊤)
    refine DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top (fun r ↦ ?_) ?_
    · by_cases hrp : r = p
      · subst hrp; simpa only [swapPiece, ↓reduceIte] using
          hAB.disjoint.mono_right (iSup₂_le fun s hsr ↦ by
            by_cases hsq : s = q
            · simp [hsq, hpq.symm]
            · simp [hsr, hsq])
      · by_cases hrq : r = q
        · subst hrq; simpa only [swapPiece, hpq.symm, ↓reduceIte] using
            hAB.symm.disjoint.mono_right (iSup₂_le fun s hsr ↦ by
              by_cases hsp : s = p
              · simp [hsp]
              · simp [hsp, hsr])
        · simp [swapPiece, hrp, hrq]
    · refine top_unique (hAB.sup_eq_top ▸ sup_le ?_ ?_)
      · simpa only [swapPiece, ↓reduceIte] using le_iSup (swapPiece p q) p
      · simpa only [swapPiece, hpq.symm, ↓reduceIte] using le_iSup (swapPiece p q) q
  map_conj r := by
    by_cases hrp : r = p
    · subst hrp; simpa only [show n - r = q by omega, swapPiece, ↓reduceIte, hpq.symm] using
        map_swapConj_top_prod_bot
    · by_cases hrq : r = q
      · subst hrq
        have hrev : ((⊥ : Submodule ℂ ℂ).prod (⊤ : Submodule ℂ ℂ)).map
            swapConj.toEquiv.toLinearMap = (⊤ : Submodule ℂ ℂ).prod ⊥ := by
          rw [← map_swapConj_top_prod_bot, swapConj.map_map_eq_self]
        simpa only [show n - r = p by omega, swapPiece, hpq.symm, ↓reduceIte] using hrev
      · simp [swapPiece, hrp, hrq, show n - r ≠ p by omega, show n - r ≠ q by omega]
  exists_forall_lt_eq_bot := ⟨min p q, fun r _ ↦ by
    simp [swapPiece, show r ≠ p by omega, show r ≠ q by omega]⟩

/-- Pure Hodge structure of weight `n = p + q` (`p ≠ q`) on `(ℂ × ℂ, swapConj)` with
`H^{p, q} = ℂ × 0` and `H^{q, p} = 0 × ℂ`. -/
noncomputable def swapBidegree (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    HodgeStructureOn (ℂ × ℂ) swapConj n :=
  HodgeStructureOn.ofDecomposition (isHodgeDecomposition_swapPiece hpq hn)

theorem swapBidegree_def (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    (swapBidegree p q n hpq hn).piece = fun r ↦
      if r = p then (⊤ : Submodule ℂ ℂ).prod ⊥
      else if r = q then (⊥ : Submodule ℂ ℂ).prod ⊤ else ⊥ := by
  ext r x; simp [swapBidegree, swapPiece]

@[simp]
theorem swapBidegree_piece_fst (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    (swapBidegree p q n hpq hn).piece p = (⊤ : Submodule ℂ ℂ).prod ⊥ := by
  simp [swapBidegree, swapPiece]

@[simp]
theorem swapBidegree_piece_snd (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    (swapBidegree p q n hpq hn).piece q = (⊥ : Submodule ℂ ℂ).prod ⊤ := by
  simp [swapBidegree, swapPiece, hpq.symm]

@[simp]
theorem swapBidegree_hodgeSupport (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    (swapBidegree p q n hpq hn).hodgeSupport = {p, q} := by
  ext r
  simp only [HodgeStructureOn.mem_hodgeSupport, Finset.mem_insert, Finset.mem_singleton]
  by_cases hrp : r = p
  · subst hrp; simp only [swapBidegree_piece_fst, true_or, iff_true]
    exact (Submodule.ne_bot_iff _).mpr ⟨(1, 0), by simp, by simp⟩
  · by_cases hrq : r = q
    · subst hrq; simp only [swapBidegree_piece_snd, hrp, or_true, iff_true]
      exact (Submodule.ne_bot_iff _).mpr ⟨(0, 1), by simp, by simp⟩
    · simp [swapBidegree, swapPiece, hrp, hrq]

@[simp]
theorem swapBidegree_hodgeLevel (p q n : ℤ) (hpq : p ≠ q) (hn : p + q = n) :
    (swapBidegree p q n hpq hn).hodgeLevel = (p - q).natAbs := by
  rw [HodgeStructureOn.hodgeLevel_def, swapBidegree_hodgeSupport, Finset.sup_insert,
    Finset.sup_singleton, show (2 * p - n).natAbs = (p - q).natAbs by congr 1; omega,
    show (2 * q - n).natAbs = (p - q).natAbs by rw [← Int.natAbs_neg]; congr 1; omega, sup_idem]

/-- Weight-`0` pure Hodge structure on `ℂ × ℂ` (`H^{2,-2} = ℂ × 0`, `H^{-2,2} = 0 × ℂ`) showing
that `weilOperator = LinearMap.id` does not imply `hodgeLevel = 0`. -/
noncomputable def levelFourTrivialWeil : HodgeStructureOn (ℂ × ℂ) swapConj 0 :=
  swapBidegree 2 (-2) 0 (by decide) (by decide)

theorem levelFourTrivialWeil_def :
    levelFourTrivialWeil = swapBidegree 2 (-2) 0 (by decide) (by decide) := by rfl

@[simp]
theorem levelFourTrivialWeil_piece_two :
    levelFourTrivialWeil.piece 2 = (⊤ : Submodule ℂ ℂ).prod ⊥ :=
  swapBidegree_piece_fst 2 (-2) 0 (by decide) (by decide)

@[simp]
theorem levelFourTrivialWeil_piece_neg_two :
    levelFourTrivialWeil.piece (-2) = (⊥ : Submodule ℂ ℂ).prod ⊤ :=
  swapBidegree_piece_snd 2 (-2) 0 (by decide) (by decide)

/-- `levelFourTrivialWeil` has Hodge level `4`. -/
@[simp]
theorem levelFourTrivialWeil_hodgeLevel : levelFourTrivialWeil.hodgeLevel = 4 := by
  rw [levelFourTrivialWeil_def, swapBidegree_hodgeLevel]; decide

/-- `levelFourTrivialWeil` has trivial Weil operator (`LinearMap.id`). -/
@[simp]
theorem levelFourTrivialWeil_weilOperator :
    levelFourTrivialWeil.weilOperator = LinearMap.id := by
  rw [HodgeStructureOn.weilOperator_eq_id_iff, levelFourTrivialWeil_def, swapBidegree_hodgeSupport]
  intro p hp; rcases Finset.mem_insert.mp hp with rfl | hp'
  · exact ⟨1, by decide⟩
  · rw [Finset.mem_singleton.mp hp']; exact ⟨-1, by decide⟩

/-- Packaged non-vacuity and sharpness witness for `weilOperator_eq_id_of_hodgeLevel_eq_zero`. -/
theorem exists_nontrivial_weilOperator_eq_id_and_hodgeLevel_ne_zero :
    ∃ hs : HodgeStructureOn (ℂ × ℂ) swapConj 0,
      hs.piece 2 = (⊤ : Submodule ℂ ℂ).prod ⊥ ∧ hs.piece (-2) = (⊥ : Submodule ℂ ℂ).prod ⊤ ∧
        hs.weilOperator = LinearMap.id ∧ hs.hodgeLevel = 4 ∧ hs.hodgeLevel ≠ 0 :=
  ⟨levelFourTrivialWeil, levelFourTrivialWeil_piece_two, levelFourTrivialWeil_piece_neg_two,
    levelFourTrivialWeil_weilOperator, levelFourTrivialWeil_hodgeLevel,
    by rw [levelFourTrivialWeil_hodgeLevel]; decide⟩

/-- Concrete nontrivial effective weight-`1` pure Hodge structure on `ℂ × ℂ` (`H^{1,0} = ℂ × 0`,
`H^{0,1} = 0 × ℂ`) of Hodge level `1`. -/
noncomputable def levelOneWitness : HodgeStructureOn (ℂ × ℂ) swapConj 1 :=
  swapBidegree 1 0 1 (by decide) (by decide)

theorem levelOneWitness_def :
    levelOneWitness = swapBidegree 1 0 1 (by decide) (by decide) := by rfl

@[simp]
theorem levelOneWitness_piece_one :
    levelOneWitness.piece 1 = (⊤ : Submodule ℂ ℂ).prod ⊥ :=
  swapBidegree_piece_fst 1 0 1 (by decide) (by decide)

@[simp]
theorem levelOneWitness_piece_zero :
    levelOneWitness.piece 0 = (⊥ : Submodule ℂ ℂ).prod ⊤ :=
  swapBidegree_piece_snd 1 0 1 (by decide) (by decide)

/-- `levelOneWitness` has Hodge level `1`. -/
@[simp]
theorem levelOneWitness_hodgeLevel : levelOneWitness.hodgeLevel = 1 := by
  rw [levelOneWitness_def, swapBidegree_hodgeLevel]; decide

/-- `levelOneWitness` is an effective weight-`1` pure Hodge structure. -/
theorem levelOneWitness_isEffective : levelOneWitness.IsEffective :=
  levelOneWitness.hodgeLevel_eq_one_iff_isEffective.mp levelOneWitness_hodgeLevel

end TauCeti.Hodge
