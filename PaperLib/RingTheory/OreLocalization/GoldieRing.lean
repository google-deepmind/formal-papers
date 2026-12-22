module

public import PaperLib.RingTheory.OreLocalization.LeftOreDomain
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Annihilator
public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular

/-!
# Goldie Rings, Injective Endomorphisms, and Goldie's Regular Element Theorem

This module develops left, right, and two-sided Goldie rings (`IsLeftGoldieRing`,
`IsRightGoldieRing`, `IsGoldieRing`), opposite-ring and `RingEquiv` invariance, Noetherian and left
Ore domain specializations, `[Nontrivial]` positive and negative witnesses on $\mathbb{Z}$ and
$\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$, essentiality of the range of any injective endomorphism of
a module of finite Goldie dimension, two-sided regularity of left-regular elements in left
nonsingular rings of finite Goldie dimension, and Goldie's Regular Element Theorem characterizing
essential left ideals of semiprime left Goldie rings as those containing regular elements.

## Main declarations

- `IsLeftGoldieRing`, `IsRightGoldieRing`, `IsGoldieRing`: left, right, and two-sided Goldie ring
  predicates (`_def`, `@[grind =] _iff`, projections), opposite duality, and `RingEquiv`
  invariance (`isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite`, `isGoldieRing_mulOpposite_iff`).
- `isLeftGoldieRing_of_isNoetherianRing`, `isRightGoldieRing_of_isNoetherian_mulOpposite`,
  `isRightGoldieRing_of_isNoetherianRing_mulOpposite`, `isLeftGoldieRing_of_isLeftOreDomain`,
  `isGoldieRing_int`, `not_isGoldieRing_pi_nat_zmod_two`: Noetherian/Ore examples and witnesses.
- `Module.HasFiniteGoldieDim.isEssential_range_of_injective`,
  `isEssential_span_singleton_of_torsionOf_eq_bot`, `mem_nonZeroDivisors_of_torsionOf_eq_bot`:
  essential range of injective endomorphisms and promotion of left non-zero-divisors to two-sided
  regular elements ($c \in R^0$).
- `IsSemiprimeRing.exists_ne_zero_torsionOf_eq_sq`,
  `IsSemiprimeRing.isEssential_iff_exists_mem_nonZeroDivisors`: Goldie's Regular Element Theorem
  proving `TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰` over any semiprime left Goldie ring $R$.
-/

@[expose] public section

open scoped BigOperators nonZeroDivisors

section Definitions

variable (R : Type*) [Ring R]

/-- A ring $R$ is a **left Goldie ring** (`IsLeftGoldieRing`) if ${}_R R$ has finite Goldie
dimension (`Module.HasFiniteGoldieDim R R`) and $R$ satisfies `HasLeftAnnihilatorACC`. -/
def IsLeftGoldieRing : Prop := Module.HasFiniteGoldieDim R R ∧ HasLeftAnnihilatorACC R

/-- Definitional unfolding of `IsLeftGoldieRing`. -/
lemma isLeftGoldieRing_def :
    IsLeftGoldieRing R = (Module.HasFiniteGoldieDim R R ∧ HasLeftAnnihilatorACC R) := rfl

/-- Characterization of `IsLeftGoldieRing` via finite Goldie dimension and left annihilator ACC. -/
@[grind =] theorem isLeftGoldieRing_iff :
    IsLeftGoldieRing R ↔ Module.HasFiniteGoldieDim R R ∧ HasLeftAnnihilatorACC R := Iff.rfl

/-- A ring $R$ is a **right Goldie ring** (`IsRightGoldieRing`) if $R_R$ has finite Goldie
dimension (`Module.HasFiniteGoldieDim Rᵐᵒᵖ R`) and $R$ satisfies `HasRightAnnihilatorACC`. -/
def IsRightGoldieRing : Prop := Module.HasFiniteGoldieDim Rᵐᵒᵖ R ∧ HasRightAnnihilatorACC R

/-- Definitional unfolding of `IsRightGoldieRing`. -/
lemma isRightGoldieRing_def :
    IsRightGoldieRing R = (Module.HasFiniteGoldieDim Rᵐᵒᵖ R ∧ HasRightAnnihilatorACC R) := rfl

/-- Characterization of `IsRightGoldieRing` via finite right Goldie dimension and right ACC. -/
@[grind =] theorem isRightGoldieRing_iff :
    IsRightGoldieRing R ↔ Module.HasFiniteGoldieDim Rᵐᵒᵖ R ∧ HasRightAnnihilatorACC R := Iff.rfl

/-- A ring $R$ is a **Goldie ring** (`IsGoldieRing`) if it is both left Goldie and right Goldie. -/
def IsGoldieRing : Prop := IsLeftGoldieRing R ∧ IsRightGoldieRing R

/-- Definitional unfolding of `IsGoldieRing`. -/
lemma isGoldieRing_def : IsGoldieRing R = (IsLeftGoldieRing R ∧ IsRightGoldieRing R) := rfl

/-- Characterization of `IsGoldieRing` as conjunction of left and right Goldie conditions. -/
@[grind =] theorem isGoldieRing_iff :
    IsGoldieRing R ↔ IsLeftGoldieRing R ∧ IsRightGoldieRing R := Iff.rfl

variable {R}

/-- Projection from `IsLeftGoldieRing` to `Module.HasFiniteGoldieDim R R`. -/
lemma IsLeftGoldieRing.hasFiniteGoldieDim (h : IsLeftGoldieRing R) :
    Module.HasFiniteGoldieDim R R := h.1

/-- Projection from `IsLeftGoldieRing` to `HasLeftAnnihilatorACC R`. -/
lemma IsLeftGoldieRing.hasLeftAnnihilatorACC (h : IsLeftGoldieRing R) :
    HasLeftAnnihilatorACC R := h.2

/-- Projection from `IsRightGoldieRing` to `Module.HasFiniteGoldieDim Rᵐᵒᵖ R`. -/
lemma IsRightGoldieRing.hasFiniteGoldieDim (h : IsRightGoldieRing R) :
    Module.HasFiniteGoldieDim Rᵐᵒᵖ R := h.1

/-- Projection from `IsRightGoldieRing` to `HasRightAnnihilatorACC R`. -/
lemma IsRightGoldieRing.hasRightAnnihilatorACC (h : IsRightGoldieRing R) :
    HasRightAnnihilatorACC R := h.2

/-- Projection from `IsGoldieRing` to `IsLeftGoldieRing`. -/
theorem IsGoldieRing.isLeftGoldieRing (h : IsGoldieRing R) : IsLeftGoldieRing R := h.1

/-- Projection from `IsGoldieRing` to `IsRightGoldieRing`. -/
theorem IsGoldieRing.isRightGoldieRing (h : IsGoldieRing R) : IsRightGoldieRing R := h.2

end Definitions

section SymmetryAndExamples

variable {R S : Type*} [Ring R] [Ring S]

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `Module.HasFiniteGoldieDim` on the
left regular module. -/
theorem RingEquiv.hasFiniteGoldieDim_self_iff (e : R ≃+* S) :
    Module.HasFiniteGoldieDim R R ↔ Module.HasFiniteGoldieDim S S := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  let sl : R →ₛₗ[e.toRingHom] S := { toAddHom := e.toAddEquiv.toAddHom, map_smul' := e.map_mul }
  let o := Submodule.orderIsoMapComapOfBijective sl e.bijective
  simp only [Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot]
  exact not_congr ⟨fun ⟨f, hne, hd⟩ ↦ ⟨fun n ↦ o (f n),
      fun n h0 ↦ hne n (o.injective (by simpa using h0)),
      fun n ↦ o.symm.injective (by simp [map_inf, map_iSup, hd n])⟩,
    fun ⟨f, hne, hd⟩ ↦ ⟨fun n ↦ o.symm (f n),
      fun n h0 ↦ hne n (o.symm.injective (by simpa using h0)),
      fun n ↦ o.injective (by simp [map_inf, map_iSup, hd n])⟩⟩

private lemma map_isLeftAnnihilatorIdeal_of_ringEquiv {A B : Type*} [Ring A] [Ring B]
    (f : A ≃+* B) [RingHomSurjective f.toRingHom] (lf : A →ₛₗ[f.toRingHom] B)
    (hlf : ∀ a, lf a = f a) {I : Submodule A A} (hI : IsLeftAnnihilatorIdeal A I) :
    IsLeftAnnihilatorIdeal B (I.map lf) := by
  rcases isLeftAnnihilatorIdeal_iff.mp hI with ⟨T, rfl⟩
  refine isLeftAnnihilatorIdeal_iff.mpr ⟨f '' T, ?_⟩
  ext b; simp only [Submodule.mem_map, Ring.mem_leftAnnihilator, hlf, Set.mem_image,
    forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
  refine ⟨fun ⟨a, ha, hab⟩ x hx ↦ ?_, fun hb ↦ ⟨f.symm b, fun x hx ↦ ?_, f.apply_symm_apply b⟩⟩
  · rw [← hab, ← map_mul, ha x hx, map_zero]
  · exact f.injective (by rw [map_mul, f.apply_symm_apply, hb x hx, map_zero])

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `HasLeftAnnihilatorACC`. -/
theorem RingEquiv.hasLeftAnnihilatorACC_iff (e : R ≃+* S) :
    HasLeftAnnihilatorACC R ↔ HasLeftAnnihilatorACC S := by
  have : RingHomSurjective e.toRingHom := ⟨e.surjective⟩
  have : RingHomSurjective e.symm.toRingHom := ⟨e.symm.surjective⟩
  let sl : R →ₛₗ[e.toRingHom] S := { toAddHom := e.toAddEquiv.toAddHom, map_smul' := e.map_mul }
  let sl_inv : S →ₛₗ[e.symm.toRingHom] R :=
    { toAddHom := e.symm.toAddEquiv.toAddHom, map_smul' := e.symm.map_mul }
  have hsl : ∀ x, sl x = e x := fun _ ↦ rfl
  have hsl_inv : ∀ y, sl_inv y = e.symm y := fun _ ↦ rfl
  let iso : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} ≃o
      {J : Submodule S S // IsLeftAnnihilatorIdeal S J} :=
    { toFun := fun I ↦ ⟨I.val.map sl, map_isLeftAnnihilatorIdeal_of_ringEquiv e sl hsl I.property⟩
      invFun := fun J ↦
        ⟨J.val.map sl_inv, map_isLeftAnnihilatorIdeal_of_ringEquiv e.symm sl_inv hsl_inv J.property⟩
      left_inv := fun I ↦ Subtype.ext <| by
        ext x; simp only [Submodule.mem_map, hsl, hsl_inv]
        exact ⟨fun ⟨y, ⟨z, hz, hyz⟩, hyx⟩ ↦ by rwa [← hyx, ← hyz, e.symm_apply_apply],
          fun hx ↦ ⟨e x, ⟨x, hx, rfl⟩, e.symm_apply_apply x⟩⟩
      right_inv := fun J ↦ Subtype.ext <| by
        ext y; simp only [Submodule.mem_map, hsl, hsl_inv]
        exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ ↦ by rwa [← hxy, ← hzx, e.apply_symm_apply],
          fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩
      map_rel_iff' := fun {I₁ I₂} ↦ ⟨fun h x hx ↦ by
        rcases h ⟨x, hx, rfl⟩ with ⟨x', hx', hxx'⟩
        exact e.injective hxx' ▸ hx', fun h ↦ Submodule.map_mono h⟩ }
  rw [_root_.hasLeftAnnihilatorACC_iff, _root_.hasLeftAnnihilatorACC_iff]
  exact ⟨fun _ ↦ iso.symm.dual.toOrderEmbedding.wellFoundedLT,
    fun _ ↦ iso.dual.toOrderEmbedding.wellFoundedLT⟩

/-- A ring $R$ is right Goldie if and only if $R^{\mathrm{op}}$ is left Goldie. -/
theorem isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite :
    IsRightGoldieRing R ↔ IsLeftGoldieRing Rᵐᵒᵖ := by
  rw [isRightGoldieRing_iff, isLeftGoldieRing_iff,
    (MulOpposite.opLinearEquiv Rᵐᵒᵖ).hasFiniteGoldieDim_iff,
    hasRightAnnihilatorACC_iff_hasLeftAnnihilatorACC_mulOpposite]

/-- Transport of `IsLeftGoldieRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isLeftGoldieRing (e : R ≃+* S) (h : IsLeftGoldieRing R) : IsLeftGoldieRing S :=
  ⟨e.hasFiniteGoldieDim_self_iff.mp h.1, e.hasLeftAnnihilatorACC_iff.mp h.2⟩

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `IsLeftGoldieRing`. -/
theorem RingEquiv.isLeftGoldieRing_iff (e : R ≃+* S) : IsLeftGoldieRing R ↔ IsLeftGoldieRing S :=
  ⟨e.isLeftGoldieRing, e.symm.isLeftGoldieRing⟩

/-- Transport of `IsRightGoldieRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isRightGoldieRing (e : R ≃+* S) (h : IsRightGoldieRing R) : IsRightGoldieRing S :=
  isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr
    (e.op.isLeftGoldieRing (isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mp h))

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `IsRightGoldieRing`. -/
theorem RingEquiv.isRightGoldieRing_iff (e : R ≃+* S) : IsRightGoldieRing R ↔ IsRightGoldieRing S :=
  ⟨e.isRightGoldieRing, e.symm.isRightGoldieRing⟩

/-- Transport of `IsGoldieRing` along a ring equivalence $R \simeq+* S$. -/
theorem RingEquiv.isGoldieRing (e : R ≃+* S) (h : IsGoldieRing R) : IsGoldieRing S :=
  ⟨e.isLeftGoldieRing h.1, e.isRightGoldieRing h.2⟩

/-- A ring equivalence $R \simeq+* S$ preserves and reflects `IsGoldieRing`. -/
theorem RingEquiv.isGoldieRing_iff (e : R ≃+* S) : IsGoldieRing R ↔ IsGoldieRing S :=
  ⟨e.isGoldieRing, e.symm.isGoldieRing⟩

/-- The opposite ring $R^{\mathrm{op}}$ is a two-sided Goldie ring iff $R$ is. -/
@[simp]
theorem isGoldieRing_mulOpposite_iff : IsGoldieRing Rᵐᵒᵖ ↔ IsGoldieRing R := by
  rw [isGoldieRing_iff, isGoldieRing_iff,
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite (R := Rᵐᵒᵖ),
    isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite (R := R),
    (RingEquiv.opOp R).symm.isLeftGoldieRing_iff, and_comm]

/-- Every left Noetherian ring (`IsNoetherianRing R`) is left Goldie. -/
theorem isLeftGoldieRing_of_isNoetherianRing [IsNoetherianRing R] : IsLeftGoldieRing R :=
  ⟨Module.hasFiniteGoldieDim_of_isNoetherian, hasLeftAnnihilatorACC_of_isNoetherianRing⟩

/-- Every right Noetherian ring (`IsNoetherian Rᵐᵒᵖ R`) is right Goldie. -/
theorem isRightGoldieRing_of_isNoetherian_mulOpposite [hR : IsNoetherian Rᵐᵒᵖ R] :
    IsRightGoldieRing R := by
  rw [isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite]
  have : IsNoetherianRing Rᵐᵒᵖ := isNoetherianRing_mulOpposite_iff.mpr hR
  exact isLeftGoldieRing_of_isNoetherianRing

/-- Every ring whose opposite ring is left Noetherian (`IsNoetherianRing Rᵐᵒᵖ`) is right Goldie. -/
theorem isRightGoldieRing_of_isNoetherianRing_mulOpposite [IsNoetherianRing Rᵐᵒᵖ] :
    IsRightGoldieRing R :=
  isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr isLeftGoldieRing_of_isNoetherianRing

/-- Every left Ore domain (`IsLeftOreDomain R`) is left Goldie. -/
theorem isLeftGoldieRing_of_isLeftOreDomain (hore : IsLeftOreDomain R) : IsLeftGoldieRing R := by
  have : IsDomain R := hore.isDomain
  exact ⟨hore.hasFiniteGoldieDim, hasLeftAnnihilatorACC_of_isDomain⟩

/-- The ring of integers $\mathbb{Z}$ is left Goldie. -/
theorem isLeftGoldieRing_int : IsLeftGoldieRing ℤ :=
  isLeftGoldieRing_of_isLeftOreDomain IsLeftOreDomain.of_commSemiring

/-- The ring of integers $\mathbb{Z}$ is right Goldie. -/
theorem isRightGoldieRing_int : IsRightGoldieRing ℤ :=
  isRightGoldieRing_iff_isLeftGoldieRing_mulOpposite.mpr
    (isLeftGoldieRing_of_isLeftOreDomain IsLeftOreDomain.of_commSemiring)

/-- The ring of integers $\mathbb{Z}$ is a two-sided Goldie ring. -/
theorem isGoldieRing_int : IsGoldieRing ℤ := ⟨isLeftGoldieRing_int, isRightGoldieRing_int⟩

/-- The infinite product ring $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ is not left Goldie. -/
theorem not_isLeftGoldieRing_pi_nat_zmod_two : ¬ IsLeftGoldieRing (ℕ → ZMod 2) :=
  fun h ↦ not_hasLeftAnnihilatorACC_pi_nat_zmod_two h.hasLeftAnnihilatorACC

/-- The infinite product ring $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ is not right Goldie. -/
theorem not_isRightGoldieRing_pi_nat_zmod_two : ¬ IsRightGoldieRing (ℕ → ZMod 2) :=
  fun h ↦ not_hasRightAnnihilatorACC_pi_nat_zmod_two h.hasRightAnnihilatorACC

/-- The infinite product ring $\mathbb{N} \to \mathbb{Z}/2\mathbb{Z}$ is not a Goldie ring. -/
theorem not_isGoldieRing_pi_nat_zmod_two : ¬ IsGoldieRing (ℕ → ZMod 2) :=
  fun h ↦ not_isLeftGoldieRing_pi_nat_zmod_two h.isLeftGoldieRing

/-- Positive non-vacuity witness for `IsLeftGoldieRing` on a nontrivial ring (`ℤ`). -/
theorem exists_isLeftGoldieRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsLeftGoldieRing R :=
  ⟨ℤ, inferInstance, inferInstance, isLeftGoldieRing_int⟩

/-- Negative non-tautology witness for `IsLeftGoldieRing` on a nontrivial ring (`ℕ → ZMod 2`). -/
theorem exists_not_isLeftGoldieRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsLeftGoldieRing R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_isLeftGoldieRing_pi_nat_zmod_two⟩

/-- Positive non-vacuity witness for `IsRightGoldieRing` on a nontrivial ring (`ℤ`). -/
theorem exists_isRightGoldieRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsRightGoldieRing R :=
  ⟨ℤ, inferInstance, inferInstance, isRightGoldieRing_int⟩

/-- Negative non-tautology witness for `IsRightGoldieRing` on a nontrivial ring (`ℕ → ZMod 2`). -/
theorem exists_not_isRightGoldieRing :
    ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsRightGoldieRing R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_isRightGoldieRing_pi_nat_zmod_two⟩

/-- Positive non-vacuity witness for `IsGoldieRing` on a nontrivial ring (`ℤ`). -/
theorem exists_isGoldieRing : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), IsGoldieRing R :=
  ⟨ℤ, inferInstance, inferInstance, isGoldieRing_int⟩

/-- Negative non-tautology witness for `IsGoldieRing` on a nontrivial ring (`ℕ → ZMod 2`). -/
theorem exists_not_isGoldieRing : ∃ (R : Type) (_ : Ring R) (_ : Nontrivial R), ¬ IsGoldieRing R :=
  ⟨ℕ → ZMod 2, inferInstance, inferInstance, not_isGoldieRing_pi_nat_zmod_two⟩

end SymmetryAndExamples

section InjectiveEndomorphismsAndRegularElements

variable {R : Type*} [Ring R]

/-- Every element in a finite prefix supremum $\bigsqcup_{k < n} U_k$ of submodules decomposes as a
finite sum $\sum_{k \in \mathrm{range}\; n} x_k$ with $x_k \in U_k$ for all $k < n$. -/
theorem Submodule.exists_sum_range_of_mem_biSup_lt {M : Type*} [AddCommMonoid M] [Module R M]
    (U : ℕ → Submodule R M) :
    ∀ {n : ℕ} {z : M}, z ∈ (⨆ k < n, U k) →
      ∃ x : ℕ → M, (∀ k < n, x k ∈ U k) ∧ z = ∑ k ∈ Finset.range n, x k
  | 0, z, hz => by
    simp only [Nat.not_lt_zero, iSup_false, iSup_bot, Submodule.mem_bot] at hz
    exact ⟨0, fun _ hk ↦ by omega, by simp [hz]⟩
  | n + 1, z, hz => by
    have hsup : (⨆ k < n + 1, U k) = U n ⊔ (⨆ k < n, U k) := le_antisymm
      (iSup₂_le fun k hk ↦ by
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hkn
        · exact le_sup_left
        · exact (le_iSup₂ (f := fun k (_ : k < n) ↦ U k) k hkn).trans le_sup_right)
      (sup_le (le_iSup₂_of_le n (Nat.lt_succ_self n) le_rfl)
        (iSup₂_mono' fun k hk ↦ ⟨k, Nat.lt_succ_of_lt hk, le_rfl⟩))
    rw [hsup, Submodule.mem_sup] at hz; rcases hz with ⟨u, hu, v, hv, rfl⟩
    rcases Submodule.exists_sum_range_of_mem_biSup_lt U hv with ⟨x, hxU, rfl⟩
    refine ⟨fun k ↦ if k = n then u else x k, fun k hk ↦ ?_, ?_⟩
    · by_cases hkn : k = n
      · subst hkn; simpa using hu
      · simp [hkn, hxU k (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hk) hkn)]
    · rw [Finset.sum_range_succ, ite_eq_left rfl, add_comm u]
      exact congrArg (· + u)
        (Finset.sum_congr rfl fun k hk ↦ (ite_eq_right (Finset.mem_range.mp hk).ne).symm)

/-- If $M$ is a left $R$-module with finite Goldie dimension and $f : M \to_R M$ is an injective
$R$-linear endomorphism, then `LinearMap.range f` is essential (`TauCeti.IsEssential`) in $M$. -/
theorem Module.HasFiniteGoldieDim.isEssential_range_of_injective {M : Type*} [AddCommGroup M]
    [Module R M] (hM : Module.HasFiniteGoldieDim R M) {f : M →ₗ[R] M}
    (hf : Function.Injective f) : TauCeti.IsEssential (LinearMap.range f) := by
  rw [TauCeti.isEssential_iff]; intro L hL; by_contra hLne
  let g : ℕ → M →ₗ[R] M := fun n ↦ (f ^ n : Module.End R M)
  have hg_inj : ∀ n, Function.Injective (g n) := fun n ↦ by
    induction n with
    | zero => exact Function.injective_id
    | succ n ih =>
      have hg_succ : g (n + 1) = f.comp (g n) := pow_succ' f n
      rw [hg_succ]; exact hf.comp ih
  let U : ℕ → Submodule R M := fun n ↦ L.map (g n)
  have hU_ne : ∀ n, U n ≠ ⊥ := fun n h0 ↦ by
    obtain ⟨x, hxL, hx0⟩ := (Submodule.ne_bot_iff L).mp hLne
    have hgx : g n x ∈ (⊥ : Submodule R M) := h0 ▸ Submodule.mem_map_of_mem hxL
    exact hx0 (hg_inj n (by rw [(Submodule.mem_bot R).mp hgx, map_zero]))
  have hsum_zero : ∀ (m k : ℕ) (x : ℕ → M),
      (∀ i < m, x i ∈ U (k + i)) → ∑ i ∈ Finset.range m, x i = 0 → ∀ i < m, x i = 0 := by
    intro m
    induction m with
    | zero => intro _ _ _ _ _ hi; omega
    | succ m ih =>
      intro k x hx hsum; rw [Finset.sum_range_succ'] at hsum
      have hx0_neg : x 0 = -∑ j ∈ Finset.range m, x (j + 1) := eq_neg_of_add_eq_zero_right hsum
      have htail : ∑ j ∈ Finset.range m, x (j + 1) ∈ (LinearMap.range f).map (g k) := by
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        rcases hx (j + 1) (Nat.succ_lt_succ (Finset.mem_range.mp hj)) with ⟨y, -, hyx⟩
        have hgk : g (k + (j + 1)) y = g k (f (g j y)) := by
          simp only [g, Nat.add_comm j 1, pow_add, pow_one, mul_apply_eq_comp]
        exact ⟨f (g j y), ⟨g j y, rfl⟩, by rw [← hyx, hgk]⟩
      have hx0_mem : x 0 ∈ L.map (g k) ⊓ (LinearMap.range f).map (g k) := by
        refine ⟨?_, hx0_neg ▸ Submodule.neg_mem _ htail⟩
        have h0 := hx 0 (Nat.zero_lt_succ m); rwa [Nat.add_zero] at h0
      rcases hx0_mem with ⟨⟨y₁, hy₁L, hy₁⟩, ⟨y₂, hy₂R, hy₂⟩⟩
      have hy12 : y₁ = y₂ := hg_inj k (hy₁.trans hy₂.symm); subst hy12
      have hy₁0 : y₁ = 0 := (Submodule.mem_bot R).mp (hL ▸ ⟨hy₂R, hy₁L⟩)
      have hx0 : x 0 = 0 := by rw [← hy₁, hy₁0, map_zero]
      rw [hx0, add_zero] at hsum
      have hrest := ih (k + 1) (fun j ↦ x (j + 1))
        (fun j hj ↦ by
          simpa [Nat.add_assoc, Nat.add_comm 1 j] using hx (j + 1) (Nat.succ_lt_succ hj)) hsum
      rintro (_ | j) hi
      · exact hx0
      · exact hrest j (Nat.lt_of_succ_lt_succ hi)
  refine (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hM) ⟨U, hU_ne, fun n ↦ ?_⟩
  rw [eq_bot_iff]; intro z ⟨hzU, hzSup⟩
  rcases Submodule.exists_sum_range_of_mem_biSup_lt U hzSup with ⟨x, hxU, hzx⟩
  let y : ℕ → M := fun k ↦ if k = n then -z else x k
  have hy0 := hsum_zero (n + 1) 0 y
    (fun i hi ↦ by
      simp only [Nat.zero_add, y]
      by_cases hin : i = n
      · subst hin; simp [Submodule.neg_mem _ hzU]
      · simp [hin, hxU i (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hi) hin)])
    (by
      rw [Finset.sum_range_succ]
      have hsum_eq : ∑ i ∈ Finset.range n, y i = ∑ i ∈ Finset.range n, x i :=
        Finset.sum_congr rfl fun i hi ↦ by simp [y, (Finset.mem_range.mp hi).ne]
      rw [hsum_eq, ← hzx]; simp [y]) n (Nat.lt_succ_self n)
  simp only [y, ↓reduceIte, neg_eq_zero] at hy0
  exact (Submodule.mem_bot R).mpr hy0

/-- If ${}_R R$ has finite Goldie dimension and $c \in R$ has trivial left annihilator
(`Ideal.torsionOf R R c = ⊥`), then the principal left ideal $R c$ is essential in ${}_R R$. -/
theorem isEssential_span_singleton_of_torsionOf_eq_bot
    (hdim : Module.HasFiniteGoldieDim R R) {c : R} (hc : Ideal.torsionOf R R c = ⊥) :
    TauCeti.IsEssential (Submodule.span R {c}) := by
  have hrange : LinearMap.range (LinearMap.mulRight R c) = Submodule.span R {c} := by
    ext x; simp [Submodule.mem_span_singleton, smul_eq_mul]
  have hker : LinearMap.ker (LinearMap.mulRight R c) = ⊥ := by
    rw [← hc]; ext x; simp [Ideal.mem_torsionOf_iff]
  rw [← hrange]
  exact hdim.isEssential_range_of_injective (LinearMap.ker_eq_bot.mp hker)

/-- If ${}_R R$ has finite Goldie dimension and $R$ is left nonsingular, then every $c \in R$ with
trivial left annihilator (`Ideal.torsionOf R R c = ⊥`) is two-sided regular ($c \in R^0$). -/
theorem mem_nonZeroDivisors_of_torsionOf_eq_bot
    (hdim : Module.HasFiniteGoldieDim R R) (hns : Ring.IsLeftNonsingular R) {c : R}
    (hc : Ideal.torsionOf R R c = ⊥) : c ∈ R⁰ := by
  have hns' := Module.isNonsingular_iff_forall_ne_zero.mp ((Ring.isLeftNonsingular_iff R).mp hns)
  rw [mem_nonZeroDivisors_iff]; refine ⟨fun x hcx ↦ ?_, fun x hxc ↦ ?_⟩
  · have hle : Submodule.span R {c} ≤ Ideal.torsionOf R R x :=
      (Submodule.span_singleton_le_iff_mem _ _).mpr (by rwa [Ideal.mem_torsionOf_iff, smul_eq_mul])
    exact hns' x ((isEssential_span_singleton_of_torsionOf_eq_bot hdim hc).mono hle)
  · have hx : x ∈ Ideal.torsionOf R R c := by rwa [Ideal.mem_torsionOf_iff, smul_eq_mul]
    rwa [hc, Submodule.mem_bot] at hx

/-- In a semiprime ring satisfying `HasLeftAnnihilatorACC`, every nonzero left ideal $K \ne \bot$
contains a nonzero element $a \in K$ satisfying $\ell_R(a) = \ell_R(a^2)$. -/
theorem IsSemiprimeRing.exists_ne_zero_torsionOf_eq_sq (hsp : IsSemiprimeRing R)
    (hacc : HasLeftAnnihilatorACC R) {K : Submodule R R} (hK : K ≠ ⊥) :
    ∃ a ∈ K, a ≠ 0 ∧ Ideal.torsionOf R R a = Ideal.torsionOf R R (a ^ 2) := by
  have hwf : WellFoundedGT {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
    (hasLeftAnnihilatorACC_iff R).mp hacc
  have hnonnil : ∃ x ∈ K, ¬ IsNilpotent x := by
    by_contra hnil
    have hall : ∀ x ∈ K, IsNilpotent x := fun x hx ↦ by by_contra hnx; exact hnil ⟨x, hx, hnx⟩
    obtain ⟨b₀, hb₀K, hb₀0⟩ := (Submodule.ne_bot_iff K).mp hK
    let S : Set {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
      {I | ∃ b ∈ K, b ≠ 0 ∧ I.val = Ideal.torsionOf R R b}
    obtain ⟨I₀, ⟨b, hbK, hb0, hI₀⟩, hmax⟩ :=
      WellFounded.has_min hwf S ⟨⟨Ideal.torsionOf R R b₀, Ring.isLeftAnnihilatorIdeal_torsionOf b₀⟩,
        b₀, hb₀K, hb₀0, rfl⟩
    refine hb0 (hsp.eq_zero_of_forall_mul_self fun r ↦ ?_); by_contra hbrb
    obtain ⟨m, hm⟩ := hall (r * b) (K.smul_mem r hbK)
    have hshift : ∀ k, (b * r) ^ k * b = b * (r * b) ^ k := fun k ↦ by
      induction k with
      | zero => simp
      | succ k ih =>
        calc (b * r) ^ (k + 1) * b = ((b * r) ^ k * b) * (r * b) := by
              rw [pow_succ]; simp only [mul_assoc]
          _ = b * (r * b) ^ (k + 1) := by rw [ih, mul_assoc, ← pow_succ]
    have hex : ∃ k : ℕ, (b * r) ^ (k + 1) * b = 0 := by
      rcases m with _ | m'
      · rw [pow_zero] at hm
        have : Subsingleton R := subsingleton_of_zero_eq_one hm.symm
        exact ⟨0, Subsingleton.elim _ _⟩
      · exact ⟨m', by rw [hshift, hm, mul_zero]⟩
    classical
    obtain ⟨k, hk_eq⟩ : ∃ k, Nat.find hex = k := ⟨Nat.find hex, rfl⟩
    have hk_spec : (b * r) ^ (k + 1) * b = 0 := hk_eq ▸ Nat.find_spec hex
    rcases k with _ | k'
    · rw [zero_add, pow_one] at hk_spec; exact hbrb hk_spec
    · have hk_min : (b * r) ^ (k' + 1) * b ≠ 0 :=
        Nat.find_min hex (hk_eq.symm ▸ Nat.lt_succ_self k')
      let u := (b * r) ^ (k' + 1) * b
      let I₁ : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
        ⟨Ideal.torsionOf R R u, Ring.isLeftAnnihilatorIdeal_torsionOf u⟩
      have hlt : I₀ < I₁ := Subtype.coe_lt_coe.mp <| by
        rw [hI₀]
        refine lt_of_le_not_ge (fun t ht ↦ ?_) fun hge ↦ hbrb ?_
        · rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at ht ⊢
          have hu_eq : u = b * (r * b) ^ (k' + 1) := hshift (k' + 1)
          rw [hu_eq, ← mul_assoc, ht, zero_mul]
        · have hbru : b * r ∈ Ideal.torsionOf R R u := by
            rw [Ideal.mem_torsionOf_iff, smul_eq_mul, ← mul_assoc, ← pow_succ']
            exact hk_spec
          have hbr_b := hge hbru
          rwa [Ideal.mem_torsionOf_iff, smul_eq_mul] at hbr_b
      exact hmax I₁ ⟨u, K.smul_mem _ hbK, hk_min, rfl⟩ hlt
  obtain ⟨x, hxK, hnx⟩ := hnonnil
  let T : Set {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
    {I | ∃ m ≥ 1, I.val = Ideal.torsionOf R R (x ^ m)}
  obtain ⟨J₀, ⟨m, hm1, hJ₀⟩, hJmax⟩ :=
    WellFounded.has_min hwf T ⟨⟨Ideal.torsionOf R R (x ^ 1),
      Ring.isLeftAnnihilatorIdeal_torsionOf _⟩, 1, le_rfl, rfl⟩
  have hxmK : x ^ m ∈ K := by
    rcases Nat.exists_eq_succ_of_ne_zero (by omega : m ≠ 0) with ⟨m', rfl⟩
    rw [pow_succ]; exact K.smul_mem (x ^ m') hxK
  refine ⟨x ^ m, hxmK, fun h0 ↦ hnx ⟨m, h0⟩, le_antisymm (fun t ht ↦ ?_) fun t ht ↦ ?_⟩
  · rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at ht ⊢; rw [sq, ← mul_assoc, ht, zero_mul]
  · by_contra hnt
    let J₁ : {I : Submodule R R // IsLeftAnnihilatorIdeal R I} :=
      ⟨Ideal.torsionOf R R (x ^ (2 * m)), Ring.isLeftAnnihilatorIdeal_torsionOf _⟩
    have hpow : x ^ (2 * m) = (x ^ m) ^ 2 := by rw [two_mul, pow_add, sq]
    have hlt : J₀ < J₁ := Subtype.coe_lt_coe.mp <| by
      rw [hJ₀]
      refine lt_of_le_not_ge (fun u hu ↦ ?_) fun hge ↦ hnt (hge (by simpa [J₁, hpow] using ht))
      rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hu ⊢; rw [hpow, sq, ← mul_assoc, hu, zero_mul]
    exact hJmax J₁ ⟨2 * m, by omega, rfl⟩ hlt

/-- Triangular elimination: if $\ell_R(a_k) = \ell_R(a_k^2)$ for $k < n$, $a_j a_k = 0$ for
$k < j < n$, and $\sum_{k=0}^{n-1} s_k a_k = 0$, then $s_k a_k = 0$ for all $k < n$. -/
theorem eq_zero_of_sum_mul_eq_zero_of_triangular {a s : ℕ → R} {n : ℕ}
    (hsq : ∀ k < n, Ideal.torsionOf R R (a k) = Ideal.torsionOf R R (a k ^ 2))
    (horth : ∀ k j, k < j → j < n → a j * a k = 0)
    (hsum : ∑ k ∈ Finset.range n, s k * a k = 0) : ∀ k < n, s k * a k = 0 := by
  intro k hk
  induction k using Nat.strong_induction_on with | ind k ih =>
  have hsplit : ∑ i ∈ Finset.range n, s i * a i * a k = 0 := by
    rw [← Finset.sum_mul, hsum, zero_mul]
  have hterm : ∀ i ∈ Finset.range n, s i * a i * a k =
      if i = k then s k * a k ^ 2 else 0 := fun i hi ↦ by
    have hin := Finset.mem_range.mp hi
    rcases lt_trichotomy i k with hik | rfl | hki
    · simp [hik.ne, ih i hik hin]
    · simp [mul_assoc, sq]
    · simp [hki.ne', mul_assoc, horth k i hki hin]
  have hkn := Finset.mem_range.mpr hk
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range n) k] at hsplit
  simp only [hkn, ↓reduceIte] at hsplit
  have hmem : s k ∈ Ideal.torsionOf R R (a k ^ 2) := by rwa [Ideal.mem_torsionOf_iff, smul_eq_mul]
  rw [← hsq k hk, Ideal.mem_torsionOf_iff, smul_eq_mul] at hmem; exact hmem

/-- **Goldie's Regular Element Theorem.** In a semiprime left Goldie ring $R$, a left ideal
$I \le {}_R R$ is essential (`TauCeti.IsEssential`) if and only if $I$ contains a regular element
$c \in R^0$. -/
theorem IsSemiprimeRing.isEssential_iff_exists_mem_nonZeroDivisors
    (hsp : IsSemiprimeRing R) (hG : IsLeftGoldieRing R) {I : Submodule R R} :
    TauCeti.IsEssential I ↔ ∃ c ∈ I, c ∈ R⁰ := by
  have hacc := hG.hasLeftAnnihilatorACC
  have hns := hsp.isLeftNonsingular_of_hasLeftAnnihilatorACC hacc
  refine ⟨fun hI ↦ ?_, fun ⟨c, hcI, hc0⟩ ↦ ?_⟩
  · by_cases htriv : Subsingleton R
    · exact ⟨1, Subsingleton.elim (1 : R) (0 : R) ▸ I.zero_mem, Submonoid.one_mem R⁰⟩
    · rw [not_subsingleton_iff_nontrivial] at htriv
      suffices hex : ∃ c ∈ I, Ideal.torsionOf R R c = ⊥ by
        rcases hex with ⟨c, hcI, hc⟩
        exact ⟨c, hcI, mem_nonZeroDivisors_of_torsionOf_eq_bot hG.hasFiniteGoldieDim hns hc⟩
      by_contra hno
      have hall : ∀ c ∈ I, Ideal.torsionOf R R c ≠ ⊥ := fun c hc hbot ↦ hno ⟨c, hc, hbot⟩
      classical
      let step : ∀ n : ℕ, (∀ k < n, R) → R := fun n prev ↦
        let J : Submodule R R := I ⊓ ⨅ (k : ℕ) (hk : k < n), Ideal.torsionOf R R (prev k hk)
        if hJ : J ≠ ⊥ then (hsp.exists_ne_zero_torsionOf_eq_sq hacc hJ).choose else 0
      let a : ℕ → R := Nat.strongRec step
      have ha_eq : ∀ n, a n = step n (fun k _ ↦ a k) := fun n ↦ by
        simp only [a]; rw [Nat.strongRec_eq]
      have ha_prop : ∀ n,
          (I ⊓ ⨅ (k : ℕ) (_ : k < n), Ideal.torsionOf R R (a k)) ≠ ⊥ ∧
          a n ∈ I ∧ a n ≠ 0 ∧
          Ideal.torsionOf R R (a n) = Ideal.torsionOf R R (a n ^ 2) ∧
          ∀ k < n, a n * a k = 0 := by
        intro n
        induction n using Nat.strong_induction_on with | ind n ih =>
        let J : Submodule R R := I ⊓ ⨅ (k : ℕ) (_ : k < n), Ideal.torsionOf R R (a k)
        have hJ_ne : J ≠ ⊥ := fun hJ0 ↦ by
          have hann0 : (⨅ (k : ℕ) (_ : k < n), Ideal.torsionOf R R (a k)) = ⊥ :=
            (TauCeti.isEssential_iff.mp hI) _ hJ0
          rcases n with _ | m
          · simp only [Nat.not_lt_zero, iInf_false, iInf_top] at hann0; exact top_ne_bot hann0
          · let c := ∑ k ∈ Finset.range (m + 1), a k
            have hcI : c ∈ I := Submodule.sum_mem I fun k hk ↦ (ih k (Finset.mem_range.mp hk)).2.1
            have hle : Ideal.torsionOf R R c ≤
                ⨅ (k : ℕ) (_ : k < m + 1), Ideal.torsionOf R R (a k) := fun r hr ↦
              (Submodule.mem_iInf _).mpr fun k ↦ (Submodule.mem_iInf _).mpr fun hk ↦ by
                rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hr ⊢
                exact eq_zero_of_sum_mul_eq_zero_of_triangular (s := fun _ ↦ r)
                  (fun i hi ↦ (ih i hi).2.2.2.1) (fun i j hij hjn ↦ (ih j hjn).2.2.2.2 i hij)
                  (by rw [← Finset.mul_sum]; exact hr) k hk
            exact hall c hcI (le_bot_iff.mp (hle.trans_eq hann0))
        have han : a n = (hsp.exists_ne_zero_torsionOf_eq_sq hacc hJ_ne).choose := by
          rw [ha_eq n]; dsimp only [step]; split_ifs with h
          · rfl
          · exact absurd hJ_ne h
        have hspec := (hsp.exists_ne_zero_torsionOf_eq_sq hacc hJ_ne).choose_spec
        rw [← han] at hspec; rcases hspec with ⟨⟨hanI, han_inf⟩, han0, han_sq⟩
        refine ⟨hJ_ne, hanI, han0, han_sq, fun k hk ↦ ?_⟩
        have hmem := (Submodule.mem_iInf _).mp ((Submodule.mem_iInf _).mp han_inf k) hk
        rwa [Ideal.mem_torsionOf_iff, smul_eq_mul] at hmem
      refine (Module.hasFiniteGoldieDim_iff_not_exists_inf_biSup_lt_eq_bot.mp hG.hasFiniteGoldieDim)
        ⟨fun n ↦ Submodule.span R {a n}, fun n h0 ↦ (ha_prop n).2.2.1
          ((Submodule.mem_bot R).mp (h0 ▸ Submodule.mem_span_singleton_self (a n))), fun n ↦ ?_⟩
      rw [eq_bot_iff]; intro z ⟨hz_an, hz_sup⟩
      rcases Submodule.mem_span_singleton.mp hz_an with ⟨r_n, rfl⟩
      rcases Submodule.exists_sum_range_of_mem_biSup_lt
        (fun k ↦ Submodule.span R {a k}) hz_sup with ⟨x, hxU, hzx⟩
      choose s hs using fun k (hk : k < n) ↦ Submodule.mem_span_singleton.mp (hxU k hk)
      let s' : ℕ → R := fun k ↦ if hkn : k < n then s k hkn else -r_n
      have hsum0 : ∑ k ∈ Finset.range (n + 1), s' k * a k = 0 := by
        rw [Finset.sum_range_succ]
        have hpre : ∑ k ∈ Finset.range n, s' k * a k = ∑ k ∈ Finset.range n, x k :=
          Finset.sum_congr rfl fun k hk ↦ by
            have hkn := Finset.mem_range.mp hk
            simp only [s', hkn, ↓reduceDIte]; rw [← smul_eq_mul, hs k hkn]
        rw [hpre, ← hzx]; simp [s', smul_eq_mul]
      have hn0 := eq_zero_of_sum_mul_eq_zero_of_triangular (s := s')
        (fun k hk ↦ (ha_prop k).2.2.2.1) (fun k j hkj hjn ↦ (ha_prop j).2.2.2.2 k hkj)
        hsum0 n (Nat.lt_succ_self n)
      simp only [s', lt_irrefl, ↓reduceDIte, neg_mul, neg_eq_zero] at hn0
      exact (Submodule.mem_bot R).mpr hn0
  · have hc_ann : Ideal.torsionOf R R c = ⊥ := by
      rw [eq_bot_iff]; intro r hr; rw [Ideal.mem_torsionOf_iff, smul_eq_mul] at hr
      exact (Submodule.mem_bot R).mpr ((mem_nonZeroDivisors_iff.mp hc0).2 r hr)
    exact (isEssential_span_singleton_of_torsionOf_eq_bot hG.hasFiniteGoldieDim hc_ann).mono
      ((Submodule.span_singleton_le_iff_mem c I).mpr hcI)

end InjectiveEndomorphismsAndRegularElements
