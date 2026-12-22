module

public import PaperLib.Algebra.Module.BaerInjective

/-!
# Relative Injectivity, Ojective Modules, and Ejective Modules

This module develops pairwise relative injectivity (Azumaya), ojective and relatively ojective
modules (Mohamed–Müller), and ejective modules (Akalan–Birkenmeier–Tercan):

1. **Pairwise relative injectivity (`Module.IsRelativelyInjective`)**: universe-polymorphic
   `M`-injectivity of `E`, equivalence with `LinearMap.IsRelativelyInjective` and
   `Module.IsQuasiInjective`, permanence properties, and **Azumaya's finite direct-sum laws**
   (`Module.isRelativelyInjective_prod_right_iff`,
   `Module.isRelativelyInjective_dfinsupp_right_iff`,
   `Module.isRelativelyInjective_isInternal_right_iff`).
2. **Ojective and relatively ojective modules (`Module.IsRelOjective`,
   `Module.IsRelativelyOjective`)**: relative-complement characterization of closed submodules
   (`Submodule.IsClosedSubmodule.maximal_disjoint_of_isEssential_sup`), **Mohamed–Müller
   Proposition 8, Lemma 6, and Theorem 7** (`Module.IsRelOjective.of_isCompl_right`,
   `Module.IsRelOjective.of_isCompl_left`, `Module.IsRelativelyOjective.isExtending_of_isCompl`,
   `Module.IsRelativelyOjective.isExtending_prod`),
   and `Module.IsRelativelyInjective.isRelOjective`.
3. **Ejective modules (`Module.IsRelEjective`)**: direct-summand inheritance, implications from
   relative injectivity and semisimplicity, **Akalan–Birkenmeier–Tercan Proposition 2.6**
   (`Module.IsRelEjective.prod_right`, `Module.IsRelEjective.dfinsupp_right`,
   `Module.IsRelEjective.isInternal_right`), and concrete `[Nontrivial]` witnesses over `ℤ`.

## Main declarations

- `Module.IsRelativelyInjective`, `Module.isRelativelyInjective_iff_forall_subtype`,
  `Module.isQuasiInjective_iff_isRelativelyInjective_self`,
  `Module.IsRelativelyInjective.of_injective`,
  `LinearEquiv.isRelativelyInjective_congr`, `Module.isRelativelyInjective_prod_right_iff`,
  `Module.isRelativelyInjective_prod_left_iff`,
  `Module.isRelativelyInjective_of_isCompl_right_iff`,
  `Module.isRelativelyInjective_of_isCompl_left_iff`,
  `Module.isRelativelyInjective_dfinsupp_right_iff`,
  `Module.isRelativelyInjective_isInternal_right_iff`.
- `Module.IsRelOjective`, `LinearEquiv.isRelOjective_congr`, `Module.isRelOjective_iff_of_isCompl`,
  `Module.IsRelativelyOjective`, `Module.IsRelativelyOjective.symm`,
  `Submodule.IsClosedSubmodule.maximal_disjoint_of_isEssential_sup`,
  `Module.IsRelOjective.of_isCompl_right`, `Module.IsRelOjective.of_isCompl_left`,
  `Module.IsRelativelyOjective.of_isCompl`, `Module.IsRelativelyInjective.isRelOjective`,
  `Module.IsRelOjective.exists_isCompl_of_isClosedSubmodule`,
  `Module.IsRelativelyOjective.isExtending_of_isCompl`,
  `Module.IsRelativelyOjective.isExtending_prod`.
- `Module.IsRelEjective`, `LinearEquiv.isRelEjective_congr`, `Module.isRelEjective_iff_of_isCompl`,
  `Module.IsRelEjective.of_isCompl_left`, `Module.IsRelEjective.of_isCompl_right`,
  `Module.IsRelEjective.of_isCompl`, `Module.IsRelativelyInjective.isRelEjective`,
  `IsSemisimpleModule.isRelEjective`, `Module.IsRelEjective.prod_right`,
  `Module.IsRelEjective.of_isCompl_sum_right`, `Module.IsRelEjective.dfinsupp_right`,
  `Module.IsRelEjective.isInternal_right`, `Module.isRelativelyInjective_int_rat_zmod`,
  `Module.isRelOjective_int_rat_zmod`, `Module.isRelEjective_int_rat_zmod`,
  `Module.isRelOjective_int_zmod_two_zmod_four`,
  `Module.not_isRelEjective_int_zmod_two_zmod_four`,
  `Module.not_isRelativelyInjective_int_zmod_two_zmod_four`,
  `Module.not_isRelOjective_int_zmod_two_int`.

## References

* Yongduo Wang, Dejun Wu, *When an $\mathscr{S}$-closed submodule is a direct summand*,
  arXiv:1005.0132 (2010) (source licensed under CC BY 3.0).
-/

@[expose] public section
open scoped DirectSum

/-! ### 1. Pairwise relative injectivity and Azumaya's finite direct-sum laws -/

section RelInjectiveSemiring
variable {R E E' M M' : Type*} [Semiring R]
  [AddCommMonoid E] [Module R E] [AddCommMonoid E'] [Module R E']
  [AddCommMonoid M] [Module R M] [AddCommMonoid M'] [Module R M']

variable (R E M) in
/-- A left `R`-module `E` is **`M`-injective** (Azumaya; Mohamed–Müller) if every `R`-linear map
`g : K →ₗ[R] E` from `K : Submodule R M` extends along `K.subtype` to `M →ₗ[R] E`. -/
def Module.IsRelativelyInjective : Prop :=
  ∀ K : Submodule R M, ∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h ∘ₗ K.subtype = g

variable (R E M) in
/-- Definitional expansion of `Module.IsRelativelyInjective`. -/
theorem Module.isRelativelyInjective_def :
    Module.IsRelativelyInjective R E M =
      (∀ K : Submodule R M, ∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h ∘ₗ K.subtype = g) := rfl

/-- Characterization of `Module.IsRelativelyInjective` via extension along submodule inclusions. -/
@[grind =]
theorem Module.isRelativelyInjective_iff :
    Module.IsRelativelyInjective R E M ↔
      ∀ K : Submodule R M, ∀ g : K →ₗ[R] E, ∃ h : M →ₗ[R] E, h ∘ₗ K.subtype = g := Iff.rfl

/-- A subsingleton target module is `M`-injective for every `M`. -/
theorem Module.isRelativelyInjective_subsingleton_left [Subsingleton E] :
    Module.IsRelativelyInjective R E M :=
  fun _ g ↦ ⟨0, LinearMap.ext fun k ↦ Subsingleton.elim _ (g k)⟩

/-- Every module `E` is `M`-injective when `M` is a subsingleton. -/
theorem Module.isRelativelyInjective_subsingleton_right [Subsingleton M] :
    Module.IsRelativelyInjective R E M :=
  fun _ _ ↦ ⟨0, LinearMap.ext fun k ↦ by obtain rfl : k = 0 := Subsingleton.elim k 0; simp⟩

/-- Retract inheritance in the target argument of `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.of_retract_left (hEM : Module.IsRelativelyInjective R E M)
    (s : E' →ₗ[R] E) (r : E →ₗ[R] E') (hrs : ∀ y : E', r (s y) = y) :
    Module.IsRelativelyInjective R E' M := fun K g ↦ by
  obtain ⟨h, hh⟩ := hEM K (s ∘ₗ g)
  exact ⟨r ∘ₗ h, LinearMap.ext fun k ↦ by simpa [hrs] using congrArg r (LinearMap.congr_fun hh k)⟩

/-- Monomorphism inheritance in the domain argument of `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.of_injective_right (hEM : Module.IsRelativelyInjective R E M)
    {j : M' →ₗ[R] M} (hj : Function.Injective j) :
    Module.IsRelativelyInjective R E M' := fun K g ↦ by
  let eK : K ≃ₗ[R] K.map j := K.equivMapOfInjective j hj
  obtain ⟨h, hh⟩ := hEM (K.map j) (g ∘ₗ eK.symm.toLinearMap)
  exact ⟨h ∘ₗ j, LinearMap.ext fun k ↦ by simpa [eK] using LinearMap.congr_fun hh (eK k)⟩

/-- Submodule inheritance on the right for `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.submodule_right (hEM : Module.IsRelativelyInjective R E M)
    (N : Submodule R M) : Module.IsRelativelyInjective R E N :=
  hEM.of_injective_right N.injective_subtype

/-- Retract inheritance on the right for `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.of_retract_right (hEM : Module.IsRelativelyInjective R E M)
    (s : M' →ₗ[R] M) (r : M →ₗ[R] M') (hrs : ∀ x : M', r (s x) = x) :
    Module.IsRelativelyInjective R E M' :=
  hEM.of_injective_right (Function.LeftInverse.injective hrs)

/-- Linear equivalence in the first argument preserves and reflects
`Module.IsRelativelyInjective`. -/
theorem LinearEquiv.isRelativelyInjective_left_iff (e : E ≃ₗ[R] E') :
    Module.IsRelativelyInjective R E M ↔ Module.IsRelativelyInjective R E' M :=
  ⟨fun h ↦ h.of_retract_left e.symm.toLinearMap e.toLinearMap e.apply_symm_apply,
   fun h ↦ h.of_retract_left e.toLinearMap e.symm.toLinearMap e.symm_apply_apply⟩

/-- Linear equivalence in the second argument preserves and reflects
`Module.IsRelativelyInjective`. -/
theorem LinearEquiv.isRelativelyInjective_right_iff (e : M ≃ₗ[R] M') :
    Module.IsRelativelyInjective R E M ↔ Module.IsRelativelyInjective R E M' :=
  ⟨fun h ↦ h.of_injective_right e.symm.injective, fun h ↦ h.of_injective_right e.injective⟩

/-- Simultaneous `R`-linear equivalences preserve and reflect `Module.IsRelativelyInjective`. -/
theorem LinearEquiv.isRelativelyInjective_congr (e₁ : E ≃ₗ[R] E') (e₂ : M ≃ₗ[R] M') :
    Module.IsRelativelyInjective R E M ↔ Module.IsRelativelyInjective R E' M' :=
  e₁.isRelativelyInjective_left_iff.trans e₂.isRelativelyInjective_right_iff

end RelInjectiveSemiring

section RelInjectiveSameUniverse
universe u
variable {R E M : Type u} [Ring R] [AddCommGroup E] [Module R E] [AddCommGroup M] [Module R M]

/-- Equivalence of `Module.IsRelativelyInjective R E M` with `∀ K, K.subtype.IsRelInjective E`. -/
theorem Module.isRelativelyInjective_iff_forall_subtype :
    Module.IsRelativelyInjective R E M ↔ ∀ K : Submodule R M, K.subtype.IsRelInjective E :=
  forall_congr' fun K ↦ (LinearMap.isRelInjective_iff K.subtype E).symm

/-- A left `R`-module `M` is quasi-injective if and only if `M` is `M`-injective. -/
theorem Module.isQuasiInjective_iff_isRelativelyInjective_self :
    Module.IsQuasiInjective R M ↔ Module.IsRelativelyInjective R M M :=
  Module.isQuasiInjective_iff.trans Module.isRelativelyInjective_iff_forall_subtype.symm
end RelInjectiveSameUniverse

section RelInjectiveInjective
universe u v w

/-- An injective left `R`-module `E : Type w` with `[Small.{w} R]` is `M`-injective for every
left `R`-module `M : Type v` in any universe. -/
theorem Module.IsRelativelyInjective.of_injective_of_small {R : Type u} [Ring R]
    {E : Type w} [AddCommGroup E] [Module R E] [Small.{w} R] [Module.Injective R E]
    (M : Type v) [AddCommGroup M] [Module R M] :
    Module.IsRelativelyInjective R E M :=
  fun K g ↦ Module.Injective.extension_property R E K M K.subtype K.injective_subtype g

/-- Every injective left `R`-module `E : Type v` is `M`-injective for every left `R`-module
`M : Type v` in the same universe. -/
theorem Module.IsRelativelyInjective.of_injective {R : Type u} [Ring R]
    {E M : Type v} [AddCommGroup E] [Module R E] [Module.Injective R E]
    [AddCommGroup M] [Module R M] :
    Module.IsRelativelyInjective R E M := fun K g ↦ by
  obtain ⟨h, hh⟩ := Module.Injective.out K.subtype K.injective_subtype g
  exact ⟨h, LinearMap.ext hh⟩
end RelInjectiveInjective

section AzumayaDirectSums
variable {R E E₁ E₂ M A B : Type*} [Ring R]
  [AddCommGroup E] [Module R E]
  [AddCommGroup E₁] [Module R E₁] [AddCommGroup E₂] [Module R E₂]
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B]

/-- Direct-summand inheritance in the target argument of `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.of_isCompl_left (hEM : Module.IsRelativelyInjective R E M)
    {D C : Submodule R E} (hDC : IsCompl D C) : Module.IsRelativelyInjective R D M :=
  hEM.of_retract_left D.subtype (D.projectionOnto C hDC) (Submodule.projectionOnto_apply_left hDC)

/-- Direct-summand inheritance in the domain argument of `Module.IsRelativelyInjective`. -/
theorem Module.IsRelativelyInjective.of_isCompl_right (hEM : Module.IsRelativelyInjective R E M)
    {D C : Submodule R M} (hDC : IsCompl D C) : Module.IsRelativelyInjective R E D :=
  hEM.of_retract_right D.subtype (D.projectionOnto C hDC) (Submodule.projectionOnto_apply_left hDC)

/-- Binary product law in the target argument: `E₁ × E₂` is `M`-injective if and only if both `E₁`
and `E₂` are `M`-injective. -/
@[simp]
theorem Module.isRelativelyInjective_prod_left_iff :
    Module.IsRelativelyInjective R (E₁ × E₂) M ↔
      Module.IsRelativelyInjective R E₁ M ∧ Module.IsRelativelyInjective R E₂ M := by
  refine ⟨fun h ↦ ⟨h.of_retract_left (.inl R E₁ E₂) (.fst R E₁ E₂) fun _ ↦ rfl,
    h.of_retract_left (.inr R E₁ E₂) (.snd R E₁ E₂) fun _ ↦ rfl⟩,
    fun ⟨h₁, h₂⟩ K g ↦ ?_⟩
  obtain ⟨φ₁, hφ₁⟩ := h₁ K (.fst R E₁ E₂ ∘ₗ g)
  obtain ⟨φ₂, hφ₂⟩ := h₂ K (.snd R E₁ E₂ ∘ₗ g)
  exact ⟨φ₁.prod φ₂, LinearMap.ext fun k ↦
    Prod.ext (LinearMap.congr_fun hφ₁ k) (LinearMap.congr_fun hφ₂ k)⟩

/-- **Azumaya's theorem**: a left `R`-module `E` is `(A × B)`-injective if and only if `E` is both
`A`-injective and `B`-injective. -/
@[simp]
theorem Module.isRelativelyInjective_prod_right_iff :
    Module.IsRelativelyInjective R E (A × B) ↔
      Module.IsRelativelyInjective R E A ∧ Module.IsRelativelyInjective R E B := by
  refine ⟨fun h ↦ ⟨h.of_injective_right (LinearMap.inl_injective (R := R) (M := A) (M₂ := B)),
    h.of_injective_right (LinearMap.inr_injective (R := R) (M := A) (M₂ := B))⟩,
    fun ⟨hA, hB⟩ K f ↦ ?_⟩
  let K₁ : Submodule R A := K.comap (.inl R A B)
  let j₁ : K₁ →ₗ[R] K := ((LinearMap.inl R A B) ∘ₗ K₁.subtype).codRestrict K fun x ↦ x.property
  obtain ⟨g₁, hg₁⟩ := hA K₁ (f ∘ₗ j₁)
  let f' : K →ₗ[R] E := f - g₁ ∘ₗ (.fst R A B) ∘ₗ K.subtype
  let K₂ : Submodule R B := K.map (.snd R A B)
  let π : K →ₗ[R] K₂ :=
    ((LinearMap.snd R A B) ∘ₗ K.subtype).codRestrict K₂ fun x ↦ ⟨x.val, x.property, rfl⟩
  have hπ_surj : Function.Surjective π := fun ⟨_, ⟨p, hpK, rfl⟩⟩ ↦ ⟨⟨p, hpK⟩, rfl⟩
  have hker : LinearMap.ker π ≤ LinearMap.ker f' := fun x hx ↦ by
    have hx2 : x.val.2 = 0 := congrArg Subtype.val hx
    have hx1_mem : x.val.1 ∈ K₁ :=
      (Prod.ext rfl hx2.symm : (x.val.1, (0 : B)) = x.val) ▸ x.property
    have hj₁ : j₁ ⟨x.val.1, hx1_mem⟩ = x := Subtype.ext (Prod.ext rfl hx2.symm)
    have hg₁_eq : g₁ x.val.1 = f x :=
      (LinearMap.congr_fun hg₁ ⟨x.val.1, hx1_mem⟩).trans (congrArg f hj₁)
    exact LinearMap.mem_ker.mpr (sub_eq_zero.mpr hg₁_eq.symm)
  let eπ : (K ⧸ LinearMap.ker π) ≃ₗ[R] K₂ := π.quotKerEquivOfSurjective hπ_surj
  obtain ⟨g₂, hg₂⟩ := hB K₂ (((LinearMap.ker π).liftQ f' hker) ∘ₗ eπ.symm.toLinearMap)
  refine ⟨g₁.coprod g₂, LinearMap.ext fun x ↦ ?_⟩
  have hπ_symm : eπ.symm (π x) = Submodule.Quotient.mk x := eπ.injective (by simp [eπ])
  have hg₂_eq : g₂ x.val.2 = f' x := (LinearMap.congr_fun hg₂ (π x)).trans
    (by rw [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, hπ_symm, Submodule.liftQ_apply])
  change g₁ x.val.1 + g₂ x.val.2 = f x; rw [hg₂_eq]; exact add_sub_cancel (g₁ x.val.1) (f x)

/-- Internal direct-sum decomposition in the target argument of `Module.IsRelativelyInjective`. -/
theorem Module.isRelativelyInjective_of_isCompl_left_iff {D₁ D₂ : Submodule R E}
    (hD : IsCompl D₁ D₂) :
    Module.IsRelativelyInjective R E M ↔
      Module.IsRelativelyInjective R D₁ M ∧ Module.IsRelativelyInjective R D₂ M :=
  (D₁.prodEquivOfIsCompl D₂ hD).symm.isRelativelyInjective_left_iff.trans
    Module.isRelativelyInjective_prod_left_iff

/-- Internal direct-sum Azumaya law in the domain argument of `Module.IsRelativelyInjective`. -/
theorem Module.isRelativelyInjective_of_isCompl_right_iff {A₁ A₂ : Submodule R M}
    (hA : IsCompl A₁ A₂) :
    Module.IsRelativelyInjective R E M ↔
      Module.IsRelativelyInjective R E A₁ ∧ Module.IsRelativelyInjective R E A₂ :=
  (A₁.prodEquivOfIsCompl A₂ hA).symm.isRelativelyInjective_right_iff.trans
    Module.isRelativelyInjective_prod_right_iff

private noncomputable def dfinsuppFinSuccEquiv {n : ℕ}
    (N : Fin (n + 1) → Type*) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    (⨁ i : Fin (n + 1), N i) ≃ₗ[R] N 0 × (⨁ i : Fin n, N i.succ) := by
  classical
  let e₀ := DFinsupp.linearEquivFunOnFintype (R := R) (M := N)
  let e₁ := DFinsupp.linearEquivFunOnFintype (R := R) (M := fun i : Fin n ↦ N i.succ)
  exact
    { toFun f := (e₀ f 0, e₁.symm fun i ↦ e₀ f i.succ)
      invFun p := e₀.symm (Fin.cases p.1 fun i ↦ e₁ p.2 i)
      left_inv f := e₀.injective (funext fun i ↦ Fin.cases (by simp) (fun j ↦ by simp) i)
      right_inv := fun ⟨x, g⟩ ↦ Prod.ext (by simp) (e₁.injective (funext fun i ↦ by simp))
      map_add' f g := Prod.ext rfl (e₁.injective (funext fun i ↦ by simp))
      map_smul' r f := Prod.ext rfl (e₁.injective (funext fun i ↦ by simp)) }

/-- Finite external direct-sum Azumaya law on the right for `Module.IsRelativelyInjective`. -/
theorem Module.isRelativelyInjective_dfinsupp_right_iff {n : ℕ}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] :
    Module.IsRelativelyInjective R E (⨁ i : Fin n, N i) ↔
      ∀ i : Fin n, Module.IsRelativelyInjective R E (N i) := by
  induction n with
  | zero => exact ⟨fun _ i ↦ Fin.elim0 i, fun _ ↦ Module.isRelativelyInjective_subsingleton_right⟩
  | succ n ih =>
    rw [(dfinsuppFinSuccEquiv (R := R) N).isRelativelyInjective_right_iff,
      Module.isRelativelyInjective_prod_right_iff, ih, Fin.forall_fin_succ]

/-- Finite internal direct-sum Azumaya law on the right for `Module.IsRelativelyInjective`. -/
theorem Module.isRelativelyInjective_isInternal_right_iff {n : ℕ} {S : Fin n → Submodule R M}
    (hS : DirectSum.IsInternal S) :
    Module.IsRelativelyInjective R E M ↔ ∀ i : Fin n, Module.IsRelativelyInjective R E (S i) :=
  (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS).symm.isRelativelyInjective_right_iff.trans
    Module.isRelativelyInjective_dfinsupp_right_iff

end AzumayaDirectSums

/-! ### 2. Ojective and relatively ojective modules (Mohamed–Müller) -/

section RelOjectiveDef
variable (R B A : Type*) [Ring R] [AddCommGroup B] [Module R B] [AddCommGroup A] [Module R A]

/-- A left `R`-module `B` is **`A`-ojective** (Mohamed–Müller, 2002) if every relative complement
`C` of `LinearMap.range (LinearMap.inr R A B)` in `A × B` admits `A' ≤ range inl` and
`B' ≤ range inr` with `IsCompl C (A' ⊔ B')` and `Disjoint A' B'`. -/
def Module.IsRelOjective : Prop :=
  ∀ C : Submodule R (A × B), Maximal (Disjoint (LinearMap.range (LinearMap.inr R A B))) C →
    ∃ A' ≤ LinearMap.range (LinearMap.inl R A B),
      ∃ B' ≤ LinearMap.range (LinearMap.inr R A B), IsCompl C (A' ⊔ B') ∧ Disjoint A' B'

/-- Definitional expansion of `Module.IsRelOjective`. -/
theorem Module.isRelOjective_def :
    Module.IsRelOjective R B A =
      (∀ C : Submodule R (A × B), Maximal (Disjoint (LinearMap.range (LinearMap.inr R A B))) C →
        ∃ A' ≤ LinearMap.range (LinearMap.inl R A B),
          ∃ B' ≤ LinearMap.range (LinearMap.inr R A B),
            IsCompl C (A' ⊔ B') ∧ Disjoint A' B') := rfl

end RelOjectiveDef

section OjectiveModules
variable {R A A' B B' M : Type*} [Ring R]
  [AddCommGroup A] [Module R A] [AddCommGroup A'] [Module R A']
  [AddCommGroup B] [Module R B] [AddCommGroup B'] [Module R B']
  [AddCommGroup M] [Module R M]

/-- Characterization of `Module.IsRelOjective` via complement decompositions in `A × B`. -/
@[grind =]
theorem Module.isRelOjective_iff :
    Module.IsRelOjective R B A ↔
      ∀ C : Submodule R (A × B), Maximal (Disjoint (LinearMap.range (LinearMap.inr R A B))) C →
        ∃ A' ≤ LinearMap.range (LinearMap.inl R A B),
          ∃ B' ≤ LinearMap.range (LinearMap.inr R A B),
            IsCompl C (A' ⊔ B') ∧ Disjoint A' B' := Iff.rfl

private lemma orderIso_disjoint_iff {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : Submodule R N₁ ≃o Submodule R N₂)
    {P Q : Submodule R N₁} : Disjoint (e P) (e Q) ↔ Disjoint P Q := by
  rw [disjoint_iff, disjoint_iff, ← map_inf, ← map_bot e, e.injective.eq_iff]

private lemma orderIso_maximal_disjoint_iff {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : Submodule R N₁ ≃o Submodule R N₂)
    {P C : Submodule R N₁} : Maximal (Disjoint (e P)) (e C) ↔ Maximal (Disjoint P) C := by
  refine ⟨fun h ↦ ⟨(orderIso_disjoint_iff e).mp h.prop, fun D hPD hCD ↦ e.le_iff_le.mp
    (h.le_of_ge ((orderIso_disjoint_iff e).mpr hPD) (e.le_iff_le.mpr hCD))⟩,
    fun h ↦ ⟨(orderIso_disjoint_iff e).mpr h.prop, fun D₂ hPD₂ hCD₂ ↦ ?_⟩⟩
  rw [← e.apply_symm_apply D₂] at hPD₂ hCD₂ ⊢
  exact e.le_iff_le.mpr (h.le_of_ge ((orderIso_disjoint_iff e).mp hPD₂) (e.le_iff_le.mp hCD₂))

private lemma orderIso_prodEquiv_inl {A B : Submodule R M} (hAB : IsCompl A B) :
    Submodule.orderIsoMapComap (A.prodEquivOfIsCompl B hAB)
        (LinearMap.range (LinearMap.inl R A B)) = A := by
  ext x; simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨?_, fun hx ↦ ⟨(⟨x, hx⟩, 0), ⟨⟨x, hx⟩, rfl⟩, add_zero x⟩⟩
  rintro ⟨_, ⟨a, rfl⟩, hx⟩; rw [← hx]; simp

private lemma orderIso_prodEquiv_inr {A B : Submodule R M} (hAB : IsCompl A B) :
    Submodule.orderIsoMapComap (A.prodEquivOfIsCompl B hAB)
        (LinearMap.range (LinearMap.inr R A B)) = B := by
  ext x; simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap, Submodule.coe_prodEquivOfIsCompl']
  refine ⟨?_, fun hx ↦ ⟨(0, ⟨x, hx⟩), ⟨⟨x, hx⟩, rfl⟩, zero_add x⟩⟩
  rintro ⟨_, ⟨b, rfl⟩, hx⟩; rw [← hx]; simp

private lemma orderIso_prodCongr_inl {N₁ N₁' N₂ N₂' : Type*}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₁'] [Module R N₁']
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₂'] [Module R N₂']
    (e₁ : N₁ ≃ₗ[R] N₁') (e₂ : N₂ ≃ₗ[R] N₂') :
    Submodule.orderIsoMapComap (e₁.prodCongr e₂) (LinearMap.range (LinearMap.inl R N₁ N₂)) =
      LinearMap.range (LinearMap.inl R N₁' N₂') := by
  ext ⟨a', b'⟩; simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, LinearMap.inl_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨a, rfl⟩, ha, hb⟩ ↦ ⟨e₁ a, ha, (map_zero e₂).symm.trans hb⟩,
    fun ⟨_, _, hb⟩ ↦ ⟨(e₁.symm a', 0), ⟨e₁.symm a', rfl⟩, e₁.apply_symm_apply a',
      (map_zero e₂).trans hb⟩⟩

private lemma orderIso_prodCongr_inr {N₁ N₁' N₂ N₂' : Type*}
    [AddCommGroup N₁] [Module R N₁] [AddCommGroup N₁'] [Module R N₁']
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup N₂'] [Module R N₂']
    (e₁ : N₁ ≃ₗ[R] N₁') (e₂ : N₂ ≃ₗ[R] N₂') :
    Submodule.orderIsoMapComap (e₁.prodCongr e₂) (LinearMap.range (LinearMap.inr R N₁ N₂)) =
      LinearMap.range (LinearMap.inr R N₁' N₂') := by
  ext ⟨a', b'⟩; simp only [Submodule.orderIsoMapComap_apply, Submodule.mem_map, LinearMap.mem_range,
    LinearEquiv.coe_toLinearMap, LinearEquiv.prodCongr_apply, LinearMap.inr_apply, Prod.mk.injEq]
  exact ⟨fun ⟨_, ⟨b, rfl⟩, ha, hb⟩ ↦ ⟨e₂ b, (map_zero e₁).symm.trans ha, hb⟩,
    fun ⟨_, ha, _⟩ ↦ ⟨(0, e₂.symm b'), ⟨e₂.symm b', rfl⟩, (map_zero e₁).trans ha,
      e₂.apply_symm_apply b'⟩⟩

private lemma ojective_congr_of_orderIso {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (e : Submodule R N₁ ≃o Submodule R N₂)
    {IA₁ IB₁ : Submodule R N₁} {IA₂ IB₂ : Submodule R N₂} (heA : e IA₁ = IA₂) (heB : e IB₁ = IB₂) :
    (∀ C : Submodule R N₁, Maximal (Disjoint IB₁) C →
      ∃ A' ≤ IA₁, ∃ B' ≤ IB₁, IsCompl C (A' ⊔ B') ∧ Disjoint A' B') ↔
    (∀ C : Submodule R N₂, Maximal (Disjoint IB₂) C →
      ∃ A' ≤ IA₂, ∃ B' ≤ IB₂, IsCompl C (A' ⊔ B') ∧ Disjoint A' B') := by
  refine ⟨fun h C₂ hC₂ ↦ ?_, fun h C₁ hC₁ ↦ ?_⟩
  · have hC₁ : Maximal (Disjoint IB₁) (e.symm C₂) := by
      rw [← orderIso_maximal_disjoint_iff e, e.apply_symm_apply, heB]; exact hC₂
    obtain ⟨A₀, hA₀, B₀, hB₀, hc₀, hd₀⟩ := h (e.symm C₂) hC₁
    have hc := e.isCompl_iff.mp hc₀; rw [e.apply_symm_apply, map_sup] at hc
    exact ⟨e A₀, heA ▸ e.monotone hA₀, e B₀, heB ▸ e.monotone hB₀, hc,
      (orderIso_disjoint_iff e).mpr hd₀⟩
  · have hC₂ : Maximal (Disjoint IB₂) (e C₁) := by
      rw [← heB, orderIso_maximal_disjoint_iff e]; exact hC₁
    obtain ⟨A₀, hA₀, B₀, hB₀, hc₀, hd₀⟩ := h (e C₁) hC₂
    have hc := e.symm.isCompl_iff.mp hc₀; rw [e.symm_apply_apply, map_sup] at hc
    exact ⟨e.symm A₀, by rw [← e.le_iff_le, e.apply_symm_apply, heA]; exact hA₀,
      e.symm B₀, by rw [← e.le_iff_le, e.apply_symm_apply, heB]; exact hB₀, hc,
      (orderIso_disjoint_iff e.symm).mpr hd₀⟩

/-- Internal direct-sum characterization of `Module.IsRelOjective`. -/
theorem Module.isRelOjective_iff_of_isCompl {A B : Submodule R M} (hAB : IsCompl A B) :
    Module.IsRelOjective R B A ↔
      ∀ C : Submodule R M, Maximal (Disjoint B) C →
        ∃ A' ≤ A, ∃ B' ≤ B, IsCompl C (A' ⊔ B') ∧ Disjoint A' B' :=
  ojective_congr_of_orderIso (Submodule.orderIsoMapComap (A.prodEquivOfIsCompl B hAB))
    (orderIso_prodEquiv_inl hAB) (orderIso_prodEquiv_inr hAB)

/-- Simultaneous `R`-linear equivalences preserve and reflect `Module.IsRelOjective`. -/
theorem LinearEquiv.isRelOjective_congr (eB : B ≃ₗ[R] B') (eA : A ≃ₗ[R] A') :
    Module.IsRelOjective R B A ↔ Module.IsRelOjective R B' A' :=
  ojective_congr_of_orderIso (Submodule.orderIsoMapComap (eA.prodCongr eB))
    (orderIso_prodCongr_inl eA eB) (orderIso_prodCongr_inr eA eB)

variable (R A B) in
/-- Left `R`-modules `A` and `B` are **relatively ojective** if `A` is `B`-ojective and `B` is
`A`-ojective. -/
def Module.IsRelativelyOjective : Prop :=
  Module.IsRelOjective R A B ∧ Module.IsRelOjective R B A

variable (R A B) in
/-- Definitional expansion of `Module.IsRelativelyOjective`. -/
theorem Module.isRelativelyOjective_def :
    Module.IsRelativelyOjective R A B =
      (Module.IsRelOjective R A B ∧ Module.IsRelOjective R B A) := rfl

/-- Characterization of `Module.IsRelativelyOjective` as mutual ojectivity. -/
@[simp, grind =]
theorem Module.isRelativelyOjective_iff :
    Module.IsRelativelyOjective R A B ↔
      Module.IsRelOjective R A B ∧ Module.IsRelOjective R B A := Iff.rfl

/-- Symmetry of `Module.IsRelativelyOjective`. -/
theorem Module.IsRelativelyOjective.symm (h : Module.IsRelativelyOjective R A B) :
    Module.IsRelativelyOjective R B A := ⟨h.2, h.1⟩

/-- Simultaneous `R`-linear equivalences preserve and reflect `Module.IsRelativelyOjective`. -/
theorem LinearEquiv.isRelativelyOjective_congr (eA : A ≃ₗ[R] A') (eB : B ≃ₗ[R] B') :
    Module.IsRelativelyOjective R A B ↔ Module.IsRelativelyOjective R A' B' :=
  and_congr (eA.isRelOjective_congr eB) (eB.isRelOjective_congr eA)

/-- If `X` is closed in `M`, `Disjoint X B`, and `X ⊔ B` is essential in `M`, then
`Maximal (Disjoint B) X`. -/
theorem Submodule.IsClosedSubmodule.maximal_disjoint_of_isEssential_sup {X B : Submodule R M}
    (hX : X.IsClosedSubmodule) (hdisj : Disjoint X B) (hess : TauCeti.IsEssential (X ⊔ B)) :
    Maximal (Disjoint B) X := by
  refine ⟨hdisj.symm, fun L hBL hXL ↦ ?_⟩
  suffices hX_ess : TauCeti.IsEssential (X.comap L.subtype) from (hX L hXL hX_ess).ge
  rw [TauCeti.isEssential_iff]; intro W hW
  have hmap_inf : (X ⊔ B) ⊓ W.map L.subtype = ⊥ := by
    rw [Submodule.eq_bot_iff]; rintro z ⟨hzXB, ⟨w, hwW, rfl⟩⟩
    obtain ⟨x, hxX, b, hbB, hxb⟩ := Submodule.mem_sup.mp hzXB
    have hb0 : b = 0 := Submodule.disjoint_def.mp hBL b hbB
      ((eq_sub_of_add_eq' hxb) ▸ sub_mem w.property (hXL hxX))
    rw [hb0, add_zero] at hxb
    have hw_mem : w ∈ X.comap L.subtype ⊓ W := ⟨Submodule.mem_comap.mpr (hxb ▸ hxX), hwW⟩
    rw [hW, Submodule.mem_bot] at hw_mem; simp [hw_mem]
  have hmap_bot : W.map L.subtype = ⊥ := TauCeti.isEssential_iff.mp hess _ hmap_inf
  refine (Submodule.eq_bot_iff W).mpr fun w hwW ↦ L.injective_subtype ?_
  have hw0 : L.subtype w ∈ W.map L.subtype := Submodule.mem_map_of_mem hwW
  rwa [hmap_bot, Submodule.mem_bot] at hw0

private lemma isClosedSubmodule_prod_top {C : Submodule R A} (hC : C.IsClosedSubmodule) :
    (C.prod (⊤ : Submodule R B)).IsClosedSubmodule := by
  intro L hCL hess; refine le_antisymm hCL ?_; rintro ⟨a, b⟩ hab
  have ha0 : (a, (0 : B)) ∈ L := by
    have hsub := sub_mem hab (hCL (⟨C.zero_mem, Submodule.mem_top⟩ : ((0 : A), b) ∈ C.prod ⊤))
    rwa [show (a, b) - ((0 : A), b) = (a, 0) by ext <;> simp] at hsub
  let L₁ : Submodule R A := L.comap (LinearMap.inl R A B)
  have hess₁ : TauCeti.IsEssential (C.comap L₁.subtype) := by
    rw [TauCeti.isEssential_comap_subtype_iff]; intro x hxL₁ hx0
    obtain ⟨r, ⟨hrC, -⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess (x, 0) hxL₁
      (fun h ↦ hx0 (Prod.mk.inj h).1)
    exact ⟨r, hrC, fun h ↦ hr0 (by ext <;> simp [h])⟩
  have hCL₁ : C = L₁ := hC L₁ (fun c hc ↦ hCL ⟨hc, Submodule.mem_top⟩) hess₁
  exact ⟨hCL₁ ▸ (ha0 : a ∈ L₁), Submodule.mem_top⟩

private lemma isClosedSubmodule_prod_bot {C : Submodule R A} (hC : C.IsClosedSubmodule) :
    (C.prod (⊥ : Submodule R B)).IsClosedSubmodule := by
  let ftop : A ≃ₗ[R] (⊤ : Submodule R A).prod (⊥ : Submodule R B) :=
    { toFun a := ⟨(a, 0), ⟨Submodule.mem_top, rfl⟩⟩, invFun x := x.val.1
      left_inv _ := rfl, right_inv := fun ⟨⟨_, b⟩, _, hb⟩ ↦ Subtype.ext (Prod.ext rfl hb.symm)
      map_add' _ _ := Subtype.ext (Prod.ext rfl (add_zero 0).symm)
      map_smul' _ _ := Subtype.ext (Prod.ext rfl (smul_zero _).symm) }
  have hcompl : IsCompl ((⊤ : Submodule R A).prod (⊥ : Submodule R B))
      ((⊥ : Submodule R A).prod (⊤ : Submodule R B)) :=
    ⟨Submodule.disjoint_def.mpr fun ⟨a, b⟩ ⟨_, hb⟩ ⟨ha, _⟩ ↦ Prod.ext ha hb,
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦
        Submodule.mem_sup.mpr ⟨(a, 0), ⟨Submodule.mem_top, rfl⟩, (0, b),
          ⟨rfl, Submodule.mem_top⟩, by ext <;> simp⟩)⟩
  refine Submodule.IsClosedSubmodule.trans (N := (⊤ : Submodule R A).prod (⊥ : Submodule R B))
    (fun _ hx ↦ ⟨Submodule.mem_top, hx.2⟩) ?_ (Submodule.IsClosedSubmodule.of_isCompl hcompl)
  rw [← Submodule.isClosedSubmodule_map_equiv_iff ftop.symm]; convert hC using 1; ext a; simp [ftop]

private lemma isEssential_prod {E₁ : Submodule R A} {E₂ : Submodule R B}
    (h₁ : TauCeti.IsEssential E₁) (h₂ : TauCeti.IsEssential E₂) :
    TauCeti.IsEssential (E₁.prod E₂) := by
  have heq : E₁.prod E₂ = E₁.comap (LinearMap.fst R A B) ⊓ E₂.comap (LinearMap.snd R A B) := by
    ext ⟨_, _⟩; rfl
  exact heq ▸ (h₁.comap _).inf (h₂.comap _)

private def prodAssocSwapEquiv (N₁ N₂ P : Type*) [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] [AddCommGroup P] [Module R P] :
    ((N₁ × N₂) × P) ≃ₗ[R] ((N₁ × P) × N₂) where
  toFun x := ((x.1.1, x.2), x.1.2); invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- **Mohamed–Müller Proposition 8 (right summand)**: if `B` is `A`-ojective and `IsCompl A₁ A₂` in
`A`, then `B` is `A₁`-ojective. -/
theorem Module.IsRelOjective.of_isCompl_right (hBA : Module.IsRelOjective R B A)
    {A₁ A₂ : Submodule R A} (hA : IsCompl A₁ A₂) : Module.IsRelOjective R B A₁ := by
  have hBA' : Module.IsRelOjective R B (A₁ × A₂) :=
    ((LinearEquiv.refl R B).isRelOjective_congr (A₁.prodEquivOfIsCompl A₂ hA).symm).mp hBA
  let ψ : ((A₁ × A₂) × B) ≃ₗ[R] ((A₁ × B) × A₂) := prodAssocSwapEquiv (R := R) A₁ A₂ B
  let e : Submodule R ((A₁ × A₂) × B) ≃o Submodule R ((A₁ × B) × A₂) :=
    Submodule.orderIsoMapComap ψ
  intro C hC; let C₁ : Submodule R ((A₁ × B) × A₂) := C.prod ⊤
  have hC₀_closed : (e.symm C₁).IsClosedSubmodule := by
    have hc := (Submodule.isClosedSubmodule_map_equiv_iff ψ.symm).mpr
      (isClosedSubmodule_prod_top (B := A₂) (Submodule.IsClosedSubmodule.of_maximal_disjoint hC))
    rwa [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm] at hc
  let IB₀ : Submodule R ((A₁ × A₂) × B) := LinearMap.range (LinearMap.inr R (A₁ × A₂) B)
  have hdisj₀ : Disjoint (e.symm C₁) IB₀ := Submodule.disjoint_def.mpr fun _ hxC ⟨b, hb⟩ ↦ by
    subst hb; rw [(Prod.mk.inj (Submodule.disjoint_def.mp hC.prop ((0 : A₁), b) ⟨b, rfl⟩ hxC.1)).2,
      map_zero]
  have hess_C_IB : TauCeti.IsEssential (C ⊔ LinearMap.range (LinearMap.inr R A₁ B)) :=
    sup_comm C _ ▸ Submodule.isEssential_sup_of_maximal_disjoint hC
  have hess₁ : TauCeti.IsEssential (e (e.symm C₁ ⊔ IB₀)) := by
    refine (isEssential_prod hess_C_IB TauCeti.isEssential_top).mono ?_
    rintro ⟨⟨a₁, b⟩, a₂⟩ ⟨hab, -⟩
    obtain ⟨⟨a₁', b'⟩, hc, _, ⟨b₀, rfl⟩, hab_eq⟩ := Submodule.mem_sup.mp hab
    rw [map_sup, e.apply_symm_apply]
    exact Submodule.mem_sup.mpr ⟨((a₁', b'), a₂), ⟨hc, Submodule.mem_top⟩, ((0, b₀), 0),
      ⟨((0, 0), b₀), ⟨b₀, rfl⟩, rfl⟩,
      Prod.ext (Prod.ext (Prod.mk.inj hab_eq).1 (Prod.mk.inj hab_eq).2) (add_zero a₂)⟩
  obtain ⟨A', hA', B', hB', hcompl₀, _⟩ := hBA' (e.symm C₁)
    (hC₀_closed.maximal_disjoint_of_isEssential_sup hdisj₀
      ((TauCeti.isEssential_map_equiv_iff ψ).mp hess₁))
  let p₁ : ((A₁ × A₂) × B) →ₗ[R] (A₁ × B) :=
    (LinearMap.inl R A₁ B) ∘ₗ (LinearMap.fst R A₁ A₂) ∘ₗ (LinearMap.fst R (A₁ × A₂) B) +
      (LinearMap.inr R A₁ B) ∘ₗ (LinearMap.snd R (A₁ × A₂) B)
  let j₁ : (A₁ × B) →ₗ[R] ((A₁ × A₂) × B) :=
    ((LinearMap.inl R A₁ A₂) ∘ₗ (LinearMap.fst R A₁ B)).prod (LinearMap.snd R A₁ B)
  have hpj : ∀ z : A₁ × B, p₁ (j₁ z) = z := fun ⟨_, _⟩ ↦ by ext <;> simp [p₁, j₁]
  refine ⟨A'.map p₁, ?_, B'.map p₁, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hxA', rfl⟩; obtain ⟨⟨a₁, _⟩, rfl⟩ := hA' hxA'; exact ⟨a₁, by ext <;> simp [p₁]⟩
  · rintro _ ⟨x, hxB', rfl⟩; obtain ⟨b, rfl⟩ := hB' hxB'; exact ⟨b, by ext <;> simp [p₁]⟩
  · refine ⟨Submodule.disjoint_def.mpr fun z hzC hzAB ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · rw [← Submodule.map_sup] at hzAB; obtain ⟨w, hwAB, rfl⟩ := hzAB
      have hp₁w : p₁ w = (w.1.1, w.2) := by ext <;> simp [p₁]
      have hsub_mem : w - ((0, w.1.2), 0) ∈ e.symm C₁ := ⟨by
        change (w.1.1 - 0, w.2 - 0) ∈ C; rw [sub_zero, sub_zero, ← hp₁w]; exact hzC,
        Submodule.mem_top⟩
      have h0_mem : (((0 : A₁), w.1.2), (0 : B)) ∈ e.symm C₁ := ⟨C.zero_mem, Submodule.mem_top⟩
      have hwC₁ : w ∈ e.symm C₁ := sub_add_cancel w ((0, w.1.2), 0) ▸ add_mem hsub_mem h0_mem
      simp [Submodule.disjoint_def.mp hcompl₀.disjoint w hwC₁ hwAB]
    · obtain ⟨u, huC₁, v, hvAB, huv⟩ :=
        Submodule.mem_sup.mp (hcompl₀.sup_eq_top ▸ Submodule.mem_top : j₁ z ∈ _)
      have hp_eq := (map_add p₁ u v).symm.trans ((congrArg p₁ huv).trans (hpj z))
      have hp₁u : p₁ u = (u.1.1, u.2) := by ext <;> simp [p₁]
      rw [← hp_eq, ← Submodule.map_sup]
      exact Submodule.add_mem_sup (hp₁u.symm ▸ (huC₁.1 : (u.1.1, u.2) ∈ C)) ⟨v, hvAB, rfl⟩
  · refine Submodule.disjoint_def.mpr fun z ⟨u, huA', hpu⟩ ⟨v, hvB', hpv⟩ ↦ ?_
    obtain ⟨⟨a₁, _⟩, rfl⟩ := hA' huA'; obtain ⟨b, rfl⟩ := hB' hvB'
    have h_eq : ((a₁, (0 : B)) : A₁ × B) = (0, b) := by simpa [p₁] using hpu.trans hpv.symm
    rw [← hpv, (Prod.mk.inj h_eq).2.symm]; simp [p₁]

private def prodAssocRightEquiv (N P₁ P₂ : Type*) [AddCommGroup N] [Module R N]
    [AddCommGroup P₁] [Module R P₁] [AddCommGroup P₂] [Module R P₂] :
    ((N × P₁) × P₂) ≃ₗ[R] (N × (P₁ × P₂)) where
  toFun x := (x.1.1, (x.1.2, x.2)); invFun y := ((y.1, y.2.1), y.2.2)
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

/-- **Mohamed–Müller Proposition 8 (left summand)**: if `B` is `A`-ojective and `IsCompl B₁ B₂` in
`B`, then `B₁` is `A`-ojective. -/
theorem Module.IsRelOjective.of_isCompl_left (hBA : Module.IsRelOjective R B A)
    {B₁ B₂ : Submodule R B} (hB : IsCompl B₁ B₂) : Module.IsRelOjective R B₁ A := by
  have hBA' : Module.IsRelOjective R (B₁ × B₂) A :=
    ((B₁.prodEquivOfIsCompl B₂ hB).symm.isRelOjective_congr (LinearEquiv.refl R A)).mp hBA
  let ψ : ((A × B₁) × B₂) ≃ₗ[R] (A × (B₁ × B₂)) := prodAssocRightEquiv (R := R) A B₁ B₂
  let e : Submodule R ((A × B₁) × B₂) ≃o Submodule R (A × (B₁ × B₂)) :=
    Submodule.orderIsoMapComap ψ
  intro C hC; let C₁ : Submodule R ((A × B₁) × B₂) := C.prod ⊥
  let IB₀ : Submodule R (A × (B₁ × B₂)) := LinearMap.range (LinearMap.inr R A (B₁ × B₂))
  have hdisj : Disjoint (e C₁) IB₀ :=
    Submodule.disjoint_def.mpr fun _ ⟨x, hxC₁, hψx⟩ ⟨⟨b₁, b₂⟩, hb⟩ ↦ by
      have heq : ψ x = (0, (b₁, b₂)) := hψx.trans hb.symm
      have ha0 : x.1.1 = 0 := (Prod.mk.inj heq).1
      have hb₁_eq : x.1.2 = b₁ := (Prod.mk.inj (Prod.mk.inj heq).2).1
      have hb₂_eq : (0 : B₂) = b₂ := hxC₁.2 ▸ (Prod.mk.inj (Prod.mk.inj heq).2).2
      have hb₁0 := Submodule.disjoint_def.mp hC.prop ((0 : A), b₁) ⟨b₁, rfl⟩ (ha0 ▸ hb₁_eq ▸ hxC₁.1)
      rw [← hb, ← hb₂_eq, (Prod.mk.inj hb₁0).2]; rfl
  have hC₀_closed : (e C₁).IsClosedSubmodule := (Submodule.isClosedSubmodule_map_equiv_iff ψ).mpr
    (isClosedSubmodule_prod_bot (B := B₂) (Submodule.IsClosedSubmodule.of_maximal_disjoint hC))
  have hess_C_IB : TauCeti.IsEssential (C ⊔ LinearMap.range (LinearMap.inr R A B₁)) :=
    sup_comm C _ ▸ Submodule.isEssential_sup_of_maximal_disjoint hC
  have hess₀ : TauCeti.IsEssential (e C₁ ⊔ IB₀) := by
    rw [← TauCeti.isEssential_map_equiv_iff ψ.symm]
    refine (isEssential_prod hess_C_IB TauCeti.isEssential_top).mono ?_
    rintro ⟨⟨a, b₁⟩, b₂⟩ ⟨hab, -⟩
    obtain ⟨⟨a', b₁'⟩, hc, _, ⟨b₁₀, rfl⟩, hab_eq⟩ := Submodule.mem_sup.mp hab
    exact ⟨(a, (b₁, b₂)), Submodule.mem_sup.mpr
      ⟨(a', (b₁', 0)), ⟨((a', b₁'), 0), ⟨hc, rfl⟩, rfl⟩, (0, (b₁₀, b₂)), ⟨(b₁₀, b₂), rfl⟩,
        Prod.ext (Prod.mk.inj hab_eq).1 (Prod.ext (Prod.mk.inj hab_eq).2 (zero_add b₂))⟩, rfl⟩
  obtain ⟨A', hA', B', hB', hcompl₀, _⟩ :=
    hBA' (e C₁) (hC₀_closed.maximal_disjoint_of_isEssential_sup hdisj hess₀)
  let L : Submodule R (A × (B₁ × B₂)) :=
    (⊤ : Submodule R A).prod ((⊤ : Submodule R B₁).prod (⊥ : Submodule R B₂))
  let π₁ : (A × (B₁ × B₂)) →ₗ[R] (A × B₁) :=
    (LinearMap.fst R A (B₁ × B₂)).prod ((LinearMap.fst R B₁ B₂) ∘ₗ (LinearMap.snd R A (B₁ × B₂)))
  let j₁ : (A × B₁) →ₗ[R] (A × (B₁ × B₂)) :=
    (LinearMap.fst R A B₁).prod ((LinearMap.inl R B₁ B₂) ∘ₗ (LinearMap.snd R A B₁))
  have hA'_le_L : A' ≤ L := fun x hx ↦ by
    obtain ⟨_, rfl⟩ := hA' hx; exact ⟨Submodule.mem_top, Submodule.mem_top, rfl⟩
  have hC₁_le_L : e C₁ ≤ L := fun _ ⟨⟨⟨_, _⟩, _⟩, ⟨_, hb₂⟩, rfl⟩ ↦
    ⟨Submodule.mem_top, Submodule.mem_top, hb₂⟩
  refine ⟨A'.map π₁, ?_, (B' ⊓ L).map π₁, ?_, ?_, ?_⟩
  · rintro _ ⟨x, hxA', rfl⟩; obtain ⟨a, rfl⟩ := hA' hxA'; exact ⟨a, rfl⟩
  · rintro _ ⟨x, ⟨hxB', _⟩, rfl⟩; obtain ⟨⟨b₁, _⟩, rfl⟩ := hB' hxB'; exact ⟨b₁, rfl⟩
  · refine ⟨Submodule.disjoint_def.mpr fun z hzC hzAB ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩
    · rw [← Submodule.map_sup] at hzAB; obtain ⟨w, hwAB, rfl⟩ := hzAB
      have hwL : w ∈ L := (sup_le hA'_le_L inf_le_right) hwAB
      have hw_eq : j₁ (π₁ w) = w := by
        rcases w with ⟨a, b₁, b₂⟩; have hb₂ : b₂ = 0 := hwL.2.2; subst hb₂; rfl
      simp [Submodule.disjoint_def.mp hcompl₀.disjoint w ⟨(π₁ w, 0), ⟨hzC, rfl⟩, hw_eq⟩
        ((sup_le_sup_left inf_le_left A') hwAB)]
    · obtain ⟨u, huC₁, v, hvAB, huv⟩ :=
        Submodule.mem_sup.mp (hcompl₀.sup_eq_top ▸ Submodule.mem_top : j₁ z ∈ _)
      obtain ⟨va, hva, vb, hvb, rfl⟩ := Submodule.mem_sup.mp hvAB
      have hvbL : vb ∈ L := by
        have hmem := sub_mem (⟨Submodule.mem_top, Submodule.mem_top, rfl⟩ : j₁ z ∈ L)
          (add_mem (hC₁_le_L huC₁) (hA'_le_L hva))
        rwa [← huv, show u + (va + vb) - (u + va) = vb by abel] at hmem
      obtain ⟨⟨uc, ub₂⟩, ⟨huc, hub₂⟩, rfl⟩ := huC₁
      have hub₂0 : ub₂ = 0 := hub₂; subst hub₂0
      have hp_eq : π₁ (ψ (uc, 0)) + π₁ (va + vb) = z := by rw [← map_add]; exact congrArg π₁ huv
      rw [← hp_eq, ← Submodule.map_sup]
      exact Submodule.add_mem_sup huc ⟨va + vb, Submodule.add_mem_sup hva ⟨hvb, hvbL⟩, rfl⟩
  · refine Submodule.disjoint_def.mpr fun z ⟨u, huA', hpu⟩ ⟨v, ⟨hvB', _⟩, hpv⟩ ↦ ?_
    obtain ⟨a, rfl⟩ := hA' huA'; obtain ⟨⟨b₁, _⟩, rfl⟩ := hB' hvB'
    have ha0 : a = 0 := (Prod.mk.inj (hpu.trans hpv.symm)).1
    rw [← hpu, ha0, map_zero, map_zero]

/-- Direct-summand inheritance of `Module.IsRelativelyOjective` in both arguments. -/
theorem Module.IsRelativelyOjective.of_isCompl (h : Module.IsRelativelyOjective R A B)
    {A₁ A₂ : Submodule R A} (hA : IsCompl A₁ A₂) {B₁ B₂ : Submodule R B} (hB : IsCompl B₁ B₂) :
    Module.IsRelativelyOjective R A₁ B₁ :=
  ⟨(h.1.of_isCompl_left hA).of_isCompl_right hB, (h.2.of_isCompl_left hB).of_isCompl_right hA⟩

/-- **Relative injectivity implies ojectivity** (Mohamed–Müller): if `B` is `A`-injective, then `B`
is `A`-ojective. -/
theorem Module.IsRelativelyInjective.isRelOjective (hBA : Module.IsRelativelyInjective R B A) :
    Module.IsRelOjective R B A := by
  intro C hC; let πA : C →ₗ[R] A := (LinearMap.fst R A B) ∘ₗ C.subtype
  have hπA_inj : Function.Injective πA := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨⟨a, b⟩, habC⟩ hx
    exact Subtype.ext (Submodule.disjoint_def.mp hC.prop (a, b)
      ⟨b, Prod.ext (LinearMap.mem_ker.mp hx : a = 0).symm rfl⟩ habC)
  let K : Submodule R A := LinearMap.range πA
  let eK : C ≃ₗ[R] K := LinearEquiv.ofInjective πA hπA_inj
  obtain ⟨g, hg⟩ := hBA K ((LinearMap.snd R A B) ∘ₗ C.subtype ∘ₗ eK.symm.toLinearMap)
  let G : Submodule R (A × B) := LinearMap.range (LinearMap.id.prod g)
  have hG_compl : IsCompl G (LinearMap.range (LinearMap.inr R A B)) :=
    ⟨Submodule.disjoint_def.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have ha0 : a = 0 := (Prod.mk.inj (ha.trans hb.symm)).1
      rw [← ha, ha0, map_zero],
     codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦
      Submodule.mem_sup.mpr ⟨(a, g a), ⟨a, rfl⟩, (0, b - g a), ⟨b - g a, rfl⟩, by ext <;> simp⟩)⟩
  have hCG : C ≤ G := fun ⟨a, b⟩ habC ↦ ⟨a, Prod.ext rfl (by
    have hval : (K.subtype (eK ⟨(a, b), habC⟩) : A) = a := rfl
    have hgb := LinearMap.congr_fun hg (eK ⟨(a, b), habC⟩)
    simpa [LinearMap.comp_apply, hval] using hgb)⟩
  refine ⟨⊥, bot_le, LinearMap.range (LinearMap.inr R A B), le_rfl, ?_, disjoint_bot_left⟩
  rw [bot_sup_eq, hC.eq_of_le hG_compl.symm.disjoint hCG]; exact hG_compl

private lemma isClosedSubmodule_comap_subtype {K N : Submodule R M}
    (hK : K.IsClosedSubmodule) (hKN : K ≤ N) : (K.comap N.subtype).IsClosedSubmodule := by
  intro L hKL hess
  have hess_map : TauCeti.IsEssential (K.comap (L.map N.subtype).subtype) := by
    rw [TauCeti.isEssential_comap_subtype_iff]; rintro _ ⟨y, hyL, rfl⟩ hy0
    obtain ⟨r, hrK, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess y hyL
      (fun h ↦ hy0 (congrArg Subtype.val h))
    exact ⟨r, hrK, fun h ↦ hr0 (Subtype.ext h)⟩
  have heq := hK (L.map N.subtype) (fun x hxK ↦ ⟨⟨x, hKN hxK⟩, hKL hxK, rfl⟩) hess_map
  exact le_antisymm hKL fun y hyL ↦ heq ▸ Submodule.mem_map_of_mem hyL

private lemma isCompl_comap_of_isCompl_of_le {P Q S : Submodule R M}
    (hPQ : IsCompl P Q) (hPS : P ≤ S) :
    IsCompl (P.comap S.subtype) ((S ⊓ Q).comap S.subtype) := by
  refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ hxP ⟨_, hxQ⟩ ↦
      Subtype.ext (Submodule.disjoint_def.mp hPQ.disjoint x hxP hxQ),
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hxS⟩ _ ↦ ?_)⟩
  obtain ⟨p, hpP, q, hqQ, rfl⟩ :=
    Submodule.mem_sup.mp (hPQ.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
  have hqS : q ∈ S := by simpa using sub_mem hxS (hPS hpP)
  exact Submodule.mem_sup.mpr ⟨⟨p, hPS hpP⟩, hpP, ⟨q, hqS⟩, ⟨hqS, hqQ⟩, rfl⟩

/-- **Mohamed–Müller Lemma 6**: if `IsCompl A B` in `M`, `A` is extending, and `B` is `A`-ojective,
then every closed submodule `Y` of `M` disjoint from `B` admits `A' ≤ A` and `B' ≤ B` with
`IsCompl Y (A' ⊔ B')` and `Disjoint A' B'`. -/
theorem Module.IsRelOjective.exists_isCompl_of_isClosedSubmodule {A B Y : Submodule R M}
    (hAB : IsCompl A B) [Module.IsExtending R A] (hBA : Module.IsRelOjective R B A)
    (hY : Y.IsClosedSubmodule) (hYB : Disjoint Y B) :
    ∃ A' ≤ A, ∃ B' ≤ B, IsCompl Y (A' ⊔ B') ∧ Disjoint A' B' := by
  let K : Submodule R A := ((Y ⊔ B) ⊓ A).comap A.subtype
  have hK_map : K.map A.subtype = (Y ⊔ B) ⊓ A := by
    rw [Submodule.map_comap_eq, Submodule.range_subtype, inf_eq_right]; exact inf_le_right
  have hKB_eq : (Y ⊔ B) ⊓ A ⊔ B = Y ⊔ B :=
    le_antisymm (sup_le inf_le_left le_sup_right) fun z hz ↦ by
      obtain ⟨a, haA, b, hbB, rfl⟩ :=
        Submodule.mem_sup.mp (hAB.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
      exact Submodule.add_mem_sup ⟨by simpa using sub_mem hz (Submodule.mem_sup_right hbB), haA⟩ hbB
  obtain ⟨D₁, D₂, hD, hKD₁, hessK⟩ := Module.IsExtending.exists_isCompl_and_isEssential (R := R) K
  let A₁ : Submodule R M := D₁.map A.subtype; let A₂ : Submodule R M := D₂.map A.subtype
  have hA₁_le : A₁ ≤ A := Submodule.map_subtype_le A D₁
  have hA₂_le : A₂ ≤ A := Submodule.map_subtype_le A D₂
  have hA₁A₂_disj : Disjoint A₁ A₂ :=
    Submodule.disjoint_def.mpr fun _ ⟨x, hx₁, hx_eq⟩ ⟨y, hy₂, hy_eq⟩ ↦ by
      have hxy : x = y := A.injective_subtype (hx_eq.trans hy_eq.symm)
      rw [← hx_eq, Submodule.disjoint_def.mp hD.disjoint x hx₁ (hxy ▸ hy₂), map_zero]
  have hA₁A₂_sup : A₁ ⊔ A₂ = A := by rw [← Submodule.map_sup, hD.sup_eq_top]; ext x; simp
  let N : Submodule R M := A₁ ⊔ B
  have hNA₂_compl : IsCompl N A₂ := by
    refine ⟨Submodule.disjoint_def.mpr fun _ hxN hxA₂ ↦ ?_, codisjoint_iff.mpr ?_⟩
    · obtain ⟨a₁, ha₁, b, hb, rfl⟩ := Submodule.mem_sup.mp hxN
      have hb0 : b = 0 := Submodule.disjoint_def.mp hAB.symm.disjoint b hb
        (by simpa using sub_mem (hA₂_le hxA₂) (hA₁_le ha₁))
      rw [hb0, add_zero] at hxA₂ ⊢; exact Submodule.disjoint_def.mp hA₁A₂_disj a₁ ha₁ hxA₂
    · rw [eq_top_iff, ← hAB.sup_eq_top, ← hA₁A₂_sup]
      exact sup_le (sup_le (le_sup_left.trans le_sup_left) le_sup_right)
        (le_sup_right.trans le_sup_left)
  have hY_le_N : Y ≤ N := le_sup_left.trans <| hKB_eq.symm.le.trans <|
    sup_le_sup_right (hK_map ▸ Submodule.map_mono hKD₁) B
  have hA₁B_compl_N : IsCompl (A₁.comap N.subtype) (B.comap N.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ hxA₁ hxB ↦
      Subtype.ext (Submodule.disjoint_def.mp hAB.disjoint x (hA₁_le hxA₁) hxB),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hxN⟩ _ ↦ ?_)⟩
    obtain ⟨a₁, ha₁, b, hb, rfl⟩ := Submodule.mem_sup.mp hxN
    exact Submodule.mem_sup.mpr ⟨⟨a₁, Submodule.mem_sup_left ha₁⟩, ha₁,
      ⟨b, Submodule.mem_sup_right hb⟩, hb, rfl⟩
  let e₁ : D₁ ≃ₗ[R] A₁.comap N.subtype :=
    Submodule.equivMapOfInjective A.subtype A.injective_subtype D₁ ≪≫ₗ
      (Submodule.comapSubtypeEquivOfLe (le_sup_left : A₁ ≤ N)).symm
  let e₂ : B ≃ₗ[R] B.comap N.subtype :=
    (Submodule.comapSubtypeEquivOfLe (le_sup_right : B ≤ N)).symm
  have hess_YB_N : TauCeti.IsEssential ((Y ⊔ B).comap N.subtype) := by
    let φ : (D₁ × B) ≃ₗ[R] N := (e₁.prodCongr e₂) ≪≫ₗ
      (A₁.comap N.subtype).prodEquivOfIsCompl (B.comap N.subtype) hA₁B_compl_N
    rw [← TauCeti.isEssential_map_equiv_iff φ.symm]
    refine (isEssential_prod (E₁ := K.comap D₁.subtype) hessK
      (TauCeti.isEssential_top (α := Submodule R B))).mono ?_
    rintro ⟨d₁, b⟩ ⟨hd₁K, -⟩; refine ⟨φ (d₁, b), ?_, φ.symm_apply_apply (d₁, b)⟩
    have hd₁_mem : ((d₁ : A) : M) ∈ K.map A.subtype := Submodule.mem_map_of_mem hd₁K
    rw [hK_map] at hd₁_mem; change ((d₁ : A) : M) + (b : M) ∈ Y ⊔ B
    exact add_mem hd₁_mem.1 (Submodule.mem_sup_right b.property)
  have hY_max_N : Maximal (Disjoint (B.comap N.subtype)) (Y.comap N.subtype) := by
    have hsup_N : Y.comap N.subtype ⊔ B.comap N.subtype = (Y ⊔ B).comap N.subtype :=
      le_antisymm (sup_le (Submodule.comap_mono le_sup_left) (Submodule.comap_mono le_sup_right))
        fun ⟨x, _⟩ hxYB ↦ by
          obtain ⟨y, hy, b, hb, rfl⟩ := Submodule.mem_sup.mp hxYB
          exact Submodule.mem_sup.mpr
            ⟨⟨y, hY_le_N hy⟩, hy, ⟨b, Submodule.mem_sup_right hb⟩, hb, rfl⟩
    refine (isClosedSubmodule_comap_subtype hY hY_le_N).maximal_disjoint_of_isEssential_sup ?_
      (hsup_N.symm ▸ hess_YB_N)
    exact Submodule.disjoint_def.mpr fun ⟨x, _⟩ hxY hxB ↦
      Subtype.ext (Submodule.disjoint_def.mp hYB x hxY hxB)
  have hBA₁' : Module.IsRelOjective R (B.comap N.subtype) (A₁.comap N.subtype) :=
    (e₂.isRelOjective_congr e₁).mp (hBA.of_isCompl_right hD)
  obtain ⟨A₁₀, hA₁₀, B₀, hB₀, hcompl_N, _⟩ :=
    (Module.isRelOjective_iff_of_isCompl hA₁B_compl_N).mp hBA₁' (Y.comap N.subtype) hY_max_N
  let A₁' : Submodule R M := A₁₀.map N.subtype; let B' : Submodule R M := B₀.map N.subtype
  have hA₁'_le : A₁' ≤ A₁ := fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hA₁₀ hx
  have hB'_le : B' ≤ B := fun _ ⟨x, hx, hx_eq⟩ ↦ hx_eq ▸ hB₀ hx
  refine ⟨A₁' ⊔ A₂, sup_le (hA₁'_le.trans hA₁_le) hA₂_le, B', hB'_le,
    ⟨Submodule.disjoint_def.mpr fun z hzY hzAB ↦ ?_,
      codisjoint_iff.mpr (eq_top_iff.mpr fun z _ ↦ ?_)⟩,
    hAB.disjoint.mono (sup_le (hA₁'_le.trans hA₁_le) hA₂_le) hB'_le⟩
  · rw [sup_right_comm] at hzAB; obtain ⟨u, huA₁B, a₂, ha₂, rfl⟩ := Submodule.mem_sup.mp hzAB
    have huN : u ∈ N := (sup_le (hA₁'_le.trans le_sup_left) (hB'_le.trans le_sup_right)) huA₁B
    have ha₂0 : a₂ = 0 := Submodule.disjoint_def.mp hNA₂_compl.symm.disjoint a₂ ha₂
      (by simpa using sub_mem (hY_le_N hzY) huN)
    rw [ha₂0, add_zero] at hzY ⊢
    obtain ⟨_, ⟨x₁, hx₁, rfl⟩, _, ⟨x₂, hx₂, rfl⟩, rfl⟩ := Submodule.mem_sup.mp huA₁B
    exact congrArg Subtype.val
      (Submodule.disjoint_def.mp hcompl_N.disjoint (x₁ + x₂) hzY (Submodule.add_mem_sup hx₁ hx₂))
  · obtain ⟨n, hnN, a₂, ha₂, rfl⟩ :=
      Submodule.mem_sup.mp (hNA₂_compl.sup_eq_top ▸ Submodule.mem_top : z ∈ _)
    obtain ⟨y, hyY, w, hwAB, hnw⟩ :=
      Submodule.mem_sup.mp (hcompl_N.sup_eq_top ▸ Submodule.mem_top : (⟨n, hnN⟩ : N) ∈ _)
    obtain ⟨x₁, hx₁, x₂, hx₂, rfl⟩ := Submodule.mem_sup.mp hwAB
    have hn_eq : (y : M) + ((x₁ : M) + (x₂ : M)) = n := congrArg Subtype.val hnw
    rw [← hn_eq, show (y : M) + ((x₁ : M) + (x₂ : M)) + a₂ =
      (y : M) + (((x₁ : M) + a₂) + (x₂ : M)) by abel]
    exact Submodule.add_mem_sup hyY (Submodule.add_mem_sup
      (Submodule.add_mem_sup ⟨x₁, hx₁, rfl⟩ ha₂) ⟨x₂, hx₂, rfl⟩)

private lemma isCompl_swap_sup {Y M₁' M₂' : Submodule R M}
    (hYW : IsCompl Y (M₁' ⊔ M₂')) (hd : Disjoint M₁' M₂') : IsCompl M₁' (Y ⊔ M₂') := by
  refine ⟨Submodule.disjoint_def.mpr fun _ hx₁ hxYM₂ ↦ ?_, codisjoint_iff.mpr ?_⟩
  · obtain ⟨y, hyY, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hxYM₂
    have hyW : y ∈ M₁' ⊔ M₂' := add_sub_cancel_right y m₂ ▸
      sub_mem (Submodule.mem_sup_left hx₁) (Submodule.mem_sup_right hm₂)
    rw [Submodule.disjoint_def.mp hYW.disjoint y hyY hyW, zero_add] at hx₁ ⊢
    exact Submodule.disjoint_def.mp hd m₂ hx₁ hm₂
  · rw [eq_top_iff, ← hYW.sup_eq_top]
    exact sup_le (le_sup_left.trans le_sup_right)
      (sup_le le_sup_left (le_sup_right.trans le_sup_right))

/-- **Mohamed–Müller Theorem 7 (internal direct sum)**: if `IsCompl M₁ M₂` in `M`, both `M₁` and
`M₂` are extending, and `M₁` and `M₂` are relatively ojective, then `M` is extending. -/
theorem Module.IsRelativelyOjective.isExtending_of_isCompl {M₁ M₂ : Submodule R M}
    (hM : IsCompl M₁ M₂) [Module.IsExtending R M₁] [Module.IsExtending R M₂]
    (hrel : Module.IsRelativelyOjective R M₁ M₂) : Module.IsExtending R M := by
  rw [Module.isExtending_iff_forall_isClosedSubmodule_exists_isCompl]; intro X hX
  have hdisj_X : Disjoint ((X ⊓ M₂).comap X.subtype) ((X ⊓ M₁).comap X.subtype) :=
    Submodule.disjoint_def.mpr fun ⟨x, _⟩ ⟨_, hx₂⟩ ⟨_, hx₁⟩ ↦
      Subtype.ext (Submodule.disjoint_def.mp hM.symm.disjoint x hx₂ hx₁)
  obtain ⟨Y₀, hXM₁_le, hY₀_max⟩ := Submodule.exists_le_maximal_disjoint hdisj_X
  let Y : Submodule R M := Y₀.map X.subtype; have hYX : Y ≤ X := Submodule.map_subtype_le X Y₀
  have hXM₁_Y : X ⊓ M₁ ≤ Y := fun x hx ↦ ⟨⟨x, hx.1⟩, hXM₁_le hx, rfl⟩
  have hYM₂_disj : Disjoint Y M₂ :=
    Submodule.disjoint_def.mpr fun _ ⟨⟨x, hxX⟩, hxY₀, hx_eq⟩ hxM₂ ↦ by
      subst hx_eq
      exact congrArg Subtype.val (Submodule.disjoint_def.mp hY₀_max.prop ⟨x, hxX⟩ ⟨hxX, hxM₂⟩ hxY₀)
  have hY_closed : Y.IsClosedSubmodule := Submodule.IsClosedSubmodule.trans hYX
    ((Submodule.comap_map_eq_of_injective X.injective_subtype Y₀).symm ▸
      Submodule.IsClosedSubmodule.of_maximal_disjoint hY₀_max) hX
  obtain ⟨M₁', hM₁', M₂', hM₂', hYW_compl, hM₁'M₂'_disj⟩ :=
    hrel.2.exists_isCompl_of_isClosedSubmodule hM hY_closed hYM₂_disj
  let W : Submodule R M := M₁' ⊔ M₂'; let Z : Submodule R M := X ⊓ W
  have hYZ_compl_X : IsCompl (Y.comap X.subtype) (Z.comap X.subtype) :=
    isCompl_comap_of_isCompl_of_le hYW_compl hYX
  have hX_eq_YZ : X = Y ⊔ Z := le_antisymm (fun x hxX ↦ by
      obtain ⟨⟨y, _⟩, hyY, ⟨z, _⟩, hzZ, heq⟩ :=
        Submodule.mem_sup.mp (hYZ_compl_X.sup_eq_top ▸ Submodule.mem_top : (⟨x, hxX⟩ : X) ∈ _)
      have hyz : y + z = x := congrArg Subtype.val heq
      rw [← hyz]; exact Submodule.add_mem_sup hyY hzZ)
    (sup_le hYX inf_le_left)
  have hZ_closed_M : Z.IsClosedSubmodule := Submodule.IsClosedSubmodule.trans inf_le_left
    (Submodule.IsClosedSubmodule.of_isCompl hYZ_compl_X.symm) hX
  let c₁ := isCompl_comap_of_isCompl_of_le (isCompl_swap_sup hYW_compl hM₁'M₂'_disj) hM₁'
  let c₂ := isCompl_comap_of_isCompl_of_le
    (isCompl_swap_sup (sup_comm M₁' M₂' ▸ hYW_compl) hM₁'M₂'_disj.symm) hM₂'
  let e₁ : M₁'.comap M₁.subtype ≃ₗ[R] M₁'.comap W.subtype :=
    (Submodule.comapSubtypeEquivOfLe hM₁').trans
      (Submodule.comapSubtypeEquivOfLe (le_sup_left : M₁' ≤ W)).symm
  let e₂ : M₂'.comap M₂.subtype ≃ₗ[R] M₂'.comap W.subtype :=
    (Submodule.comapSubtypeEquivOfLe hM₂').trans
      (Submodule.comapSubtypeEquivOfLe (le_sup_right : M₂' ≤ W)).symm
  have : Module.IsExtending R (M₂'.comap M₂.subtype) := Module.IsExtending.of_isCompl c₂
  have : Module.IsExtending R (M₂'.comap W.subtype) := Module.IsExtending.of_linearEquiv e₂
  have hrel' : Module.IsRelOjective R (M₁'.comap W.subtype) (M₂'.comap W.subtype) :=
    (e₁.isRelOjective_congr e₂).mp (hrel.of_isCompl c₁ c₂).1
  have hW_compl : IsCompl (M₂'.comap W.subtype) (M₁'.comap W.subtype) := by
    refine ⟨Submodule.disjoint_def.mpr fun ⟨x, _⟩ hx₂ hx₁ ↦
      Subtype.ext (Submodule.disjoint_def.mp hM₁'M₂'_disj.symm x hx₂ hx₁),
      codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, hxW⟩ _ ↦ ?_)⟩
    obtain ⟨m₁, hm₁, m₂, hm₂, rfl⟩ := Submodule.mem_sup.mp hxW
    exact Submodule.mem_sup.mpr ⟨⟨m₂, Submodule.mem_sup_right hm₂⟩, hm₂,
      ⟨m₁, Submodule.mem_sup_left hm₁⟩, hm₁, Subtype.ext (add_comm m₂ m₁)⟩
  have hZM₁'_disj : Disjoint (Z.comap W.subtype) (M₁'.comap W.subtype) :=
    Submodule.disjoint_def.mpr fun ⟨z, hzW⟩ ⟨hzX, _⟩ hzM₁' ↦ Subtype.ext <|
      Submodule.disjoint_def.mp hYW_compl.disjoint z (hXM₁_Y ⟨hzX, hM₁' hzM₁'⟩) hzW
  obtain ⟨U₂, _, U₁, _, hZW'_compl, _⟩ :=
    hrel'.exists_isCompl_of_isClosedSubmodule hW_compl
      (isClosedSubmodule_comap_subtype hZ_closed_M inf_le_right) hZM₁'_disj
  refine ⟨(U₂ ⊔ U₁).map W.subtype, Submodule.disjoint_def.mpr fun _ hxX ⟨⟨w, hwW⟩, hwU, hwx⟩ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun x _ ↦ ?_)⟩
  · subst hwx
    exact congrArg Subtype.val
      (Submodule.disjoint_def.mp hZW'_compl.disjoint ⟨w, hwW⟩ ⟨hxX, hwW⟩ hwU)
  · obtain ⟨y, hyY, w, hwW, rfl⟩ :=
      Submodule.mem_sup.mp (hYW_compl.sup_eq_top ▸ Submodule.mem_top : x ∈ _)
    obtain ⟨⟨z, _⟩, hzZ, u, huU, hzu⟩ :=
      Submodule.mem_sup.mp (hZW'_compl.sup_eq_top ▸ Submodule.mem_top : (⟨w, hwW⟩ : W) ∈ _)
    have hw_eq : z + (u : M) = w := congrArg Subtype.val hzu
    rw [← hw_eq, ← add_assoc, hX_eq_YZ]
    exact Submodule.add_mem_sup (Submodule.add_mem_sup hyY hzZ) ⟨u, huU, rfl⟩

/-- **Mohamed–Müller Theorem 7 (external direct sum)**: if `A` and `B` are extending left
`R`-modules that are relatively ojective, then `A × B` is extending. -/
theorem Module.IsRelativelyOjective.isExtending_prod [Module.IsExtending R A]
    [Module.IsExtending R B] (hrel : Module.IsRelativelyOjective R A B) :
    Module.IsExtending R (A × B) := by
  let IA : Submodule R (A × B) := LinearMap.range (LinearMap.inl R A B)
  let IB : Submodule R (A × B) := LinearMap.range (LinearMap.inr R A B)
  have hIA_IB : IsCompl IA IB :=
    ⟨Submodule.disjoint_def.mpr fun _ ⟨a, ha⟩ ⟨b, hb⟩ ↦ by
      have ha0 : a = 0 := (Prod.mk.inj (ha.trans hb.symm)).1; rw [← ha, ha0, map_zero],
     codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦
      Submodule.mem_sup.mpr ⟨(a, 0), ⟨a, rfl⟩, (0, b), ⟨b, rfl⟩, by ext <;> simp⟩)⟩
  let eA : A ≃ₗ[R] IA := LinearEquiv.ofInjective (LinearMap.inl R A B) LinearMap.inl_injective
  let eB : B ≃ₗ[R] IB := LinearEquiv.ofInjective (LinearMap.inr R A B) LinearMap.inr_injective
  have : Module.IsExtending R IA := Module.IsExtending.of_linearEquiv eA
  have : Module.IsExtending R IB := Module.IsExtending.of_linearEquiv eB
  exact ((eA.isRelativelyOjective_congr eB).mp hrel).isExtending_of_isCompl hIA_IB

end OjectiveModules

/-! ### 3. Ejective modules (Akalan–Birkenmeier–Tercan) and witnesses over `ℤ` -/

section EjectiveModules
variable {R M₁ M₁' M₂ M₂' M A B C : Type*} [Ring R]
  [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₁'] [Module R M₁']
  [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₂'] [Module R M₂']
  [AddCommGroup M] [Module R M]
  [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]

variable (R M₁ M₂) in
/-- A left `R`-module `M₁` is **`M₂`-ejective** (Akalan–Birkenmeier–Tercan, 2009) if every
`K : Submodule R (M₁ × M₂)` disjoint from `range inl` admits a complement `M₃` of `range inl` such
that `K ⊓ M₃` is essential in `K`. -/
def Module.IsRelEjective : Prop :=
  ∀ K : Submodule R (M₁ × M₂), Disjoint K (LinearMap.range (LinearMap.inl R M₁ M₂)) →
    ∃ M₃ : Submodule R (M₁ × M₂),
      IsCompl (LinearMap.range (LinearMap.inl R M₁ M₂)) M₃ ∧
        TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype)

variable (R M₁ M₂) in
/-- Definitional expansion of `Module.IsRelEjective`. -/
theorem Module.isRelEjective_def :
    Module.IsRelEjective R M₁ M₂ =
      (∀ K : Submodule R (M₁ × M₂), Disjoint K (LinearMap.range (LinearMap.inl R M₁ M₂)) →
        ∃ M₃ : Submodule R (M₁ × M₂),
          IsCompl (LinearMap.range (LinearMap.inl R M₁ M₂)) M₃ ∧
            TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype)) := rfl

/-- Characterization of `Module.IsRelEjective` via complements with essential trace on `K`. -/
@[grind =]
theorem Module.isRelEjective_iff :
    Module.IsRelEjective R M₁ M₂ ↔
      ∀ K : Submodule R (M₁ × M₂), Disjoint K (LinearMap.range (LinearMap.inl R M₁ M₂)) →
        ∃ M₃ : Submodule R (M₁ × M₂),
          IsCompl (LinearMap.range (LinearMap.inl R M₁ M₂)) M₃ ∧
            TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype) := Iff.rfl

private lemma isEssential_inf_comap_equiv_iff {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ ≃ₗ[R] N₂) (K P : Submodule R N₁) :
    TauCeti.IsEssential (((K.map φ.toLinearMap) ⊓ (P.map φ.toLinearMap)).comap
      (K.map φ.toLinearMap).subtype) ↔ TauCeti.IsEssential ((K ⊓ P).comap K.subtype) := by
  let eK : K ≃ₗ[R] K.map φ.toLinearMap := K.equivMapOfInjective φ.toLinearMap φ.injective
  rw [← TauCeti.isEssential_map_equiv_iff eK]
  suffices h : ((K ⊓ P).comap K.subtype).map eK.toLinearMap =
      ((K.map φ.toLinearMap) ⊓ (P.map φ.toLinearMap)).comap (K.map φ.toLinearMap).subtype by rw [h]
  ext ⟨_, x, hxK, rfl⟩; simp only [Submodule.mem_map, Submodule.mem_comap, Submodule.mem_inf,
    Submodule.coe_subtype, LinearEquiv.coe_toLinearMap, eK]
  exact ⟨fun ⟨⟨x', _⟩, ⟨_, hx'P⟩, hxx'⟩ ↦ ⟨⟨x, hxK, rfl⟩, ⟨x', hx'P, congrArg Subtype.val hxx'⟩⟩,
    fun ⟨_, x', hx'P, hxx'⟩ ↦ ⟨⟨x, hxK⟩, ⟨hxK, (φ.injective hxx'.symm) ▸ hx'P⟩, rfl⟩⟩

private lemma ejective_congr_of_linearEquiv {N₁ N₂ : Type*} [AddCommGroup N₁] [Module R N₁]
    [AddCommGroup N₂] [Module R N₂] (φ : N₁ ≃ₗ[R] N₂) {I₁ : Submodule R N₁} {I₂ : Submodule R N₂}
    (he₁ : Submodule.orderIsoMapComap φ I₁ = I₂) :
    (∀ K : Submodule R N₁, Disjoint K I₁ →
      ∃ M₃ : Submodule R N₁, IsCompl I₁ M₃ ∧ TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype)) ↔
    (∀ K : Submodule R N₂, Disjoint K I₂ →
      ∃ M₃ : Submodule R N₂, IsCompl I₂ M₃ ∧ TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype)) := by
  let e : Submodule R N₁ ≃o Submodule R N₂ := Submodule.orderIsoMapComap φ
  refine ⟨fun h K₂ hK₂ ↦ ?_, fun h K₁ hK₁ ↦ ?_⟩
  · have hK₁ : Disjoint (e.symm K₂) I₁ := by
      rw [← orderIso_disjoint_iff e, e.apply_symm_apply, he₁]; exact hK₂
    obtain ⟨M₃₀, hcompl₀, hess₀⟩ := h (e.symm K₂) hK₁
    refine ⟨e M₃₀, he₁ ▸ e.isCompl_iff.mp hcompl₀, ?_⟩
    have hess := (isEssential_inf_comap_equiv_iff φ (e.symm K₂) M₃₀).mpr hess₀
    change TauCeti.IsEssential (((e (e.symm K₂)) ⊓ (e M₃₀)).comap (e (e.symm K₂)).subtype) at hess
    rwa [e.apply_symm_apply] at hess
  · have hK₂ : Disjoint (e K₁) I₂ := by rw [← he₁, orderIso_disjoint_iff e]; exact hK₁
    obtain ⟨M₃, hcompl, hess⟩ := h (e K₁) hK₂
    have hc := e.symm.isCompl_iff.mp hcompl; rw [← he₁, e.symm_apply_apply] at hc
    refine ⟨e.symm M₃, hc, ?_⟩
    have hess' := (isEssential_inf_comap_equiv_iff φ.symm (e K₁) M₃).mpr hess
    have hK₁_eq : (e K₁).map φ.symm.toLinearMap = K₁ := by
      rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]; exact e.symm_apply_apply K₁
    have hM₃_eq : M₃.map φ.symm.toLinearMap = e.symm M₃ := by
      rw [Submodule.map_equiv_eq_comap_symm, LinearEquiv.symm_symm]; rfl
    rwa [hK₁_eq, hM₃_eq] at hess'

/-- Internal direct-sum characterization of `Module.IsRelEjective`. -/
theorem Module.isRelEjective_iff_of_isCompl {M₁ M₂ : Submodule R M} (hM : IsCompl M₁ M₂) :
    Module.IsRelEjective R M₁ M₂ ↔
      ∀ K : Submodule R M, Disjoint K M₁ →
        ∃ M₃ : Submodule R M, IsCompl M₁ M₃ ∧ TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype) :=
  ejective_congr_of_linearEquiv (M₁.prodEquivOfIsCompl M₂ hM) (orderIso_prodEquiv_inl hM)

/-- Simultaneous `R`-linear equivalences preserve and reflect `Module.IsRelEjective`. -/
theorem LinearEquiv.isRelEjective_congr (e₁ : M₁ ≃ₗ[R] M₁') (e₂ : M₂ ≃ₗ[R] M₂') :
    Module.IsRelEjective R M₁ M₂ ↔ Module.IsRelEjective R M₁' M₂' :=
  ejective_congr_of_linearEquiv (e₁.prodCongr e₂) (orderIso_prodCongr_inl e₁ e₂)

/-- Every module `A` is `B`-ejective when `B` is a subsingleton. -/
theorem Module.isRelEjective_subsingleton_right [Subsingleton B] : Module.IsRelEjective R A B := by
  intro K hK
  have hK_bot : K = ⊥ := (Submodule.eq_bot_iff K).mpr fun ⟨a, b⟩ hab ↦
    Submodule.disjoint_def.mp hK (a, b) hab ⟨a, Prod.ext rfl (Subsingleton.elim 0 b)⟩
  refine ⟨⊥, ⟨disjoint_bot_right, codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b⟩ _ ↦ ?_)⟩, ?_⟩
  · rw [sup_bot_eq]; exact ⟨a, Prod.ext rfl (Subsingleton.elim 0 b)⟩
  · subst hK_bot; rw [bot_inf_eq, Submodule.comap_subtype_self]; exact TauCeti.isEssential_top

/-- Direct-summand inheritance of `Module.IsRelEjective` in the first argument. -/
theorem Module.IsRelEjective.of_isCompl_left (hAB : Module.IsRelEjective R A B)
    {A₁ A₂ : Submodule R A} (hA : IsCompl A₁ A₂) : Module.IsRelEjective R A₁ B := by
  have hAB' : Module.IsRelEjective R (A₁ × A₂) B :=
    ((A₁.prodEquivOfIsCompl A₂ hA).symm.isRelEjective_congr (LinearEquiv.refl R B)).mp hAB
  intro X hX
  let j : (A₁ × B) →ₗ[R] ((A₁ × A₂) × B) :=
    ((LinearMap.inl R A₁ A₂) ∘ₗ (LinearMap.fst R A₁ B)).prod (LinearMap.snd R A₁ B)
  have hj_inj : Function.Injective j := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (LinearMap.inl_injective (Prod.mk.inj h).1) (Prod.mk.inj h).2
  have hX_disj : Disjoint (X.map j) (LinearMap.range (LinearMap.inl R (A₁ × A₂) B)) :=
    Submodule.disjoint_def.mpr fun _ ⟨⟨a₁, b⟩, hxX, hxj⟩ ⟨⟨_, _⟩, ha⟩ ↦ by
      have hb0 : b = 0 := (Prod.mk.inj (hxj.trans ha.symm)).2
      rw [← hxj, Submodule.disjoint_def.mp hX (a₁, b) hxX ⟨a₁, Prod.ext rfl hb0.symm⟩, map_zero]
  obtain ⟨D, hD_compl, hessD⟩ := hAB' (X.map j) hX_disj
  let I₂ : Submodule R ((A₁ × A₂) × B) :=
    LinearMap.range (((LinearMap.inr R A₁ A₂) ∘ₗ LinearMap.id).prod 0)
  refine ⟨(I₂ ⊔ D).comap j, ⟨Submodule.disjoint_def.mpr fun _ ⟨a₁, ha₁⟩ hx₃ ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a₁, b⟩ _ ↦ ?_)⟩, ?_⟩
  · subst ha₁; obtain ⟨_, ⟨a₂, rfl⟩, ⟨⟨da₁, da₂⟩, db⟩, hdD, hud⟩ := Submodule.mem_sup.mp hx₃
    have h1 : (0, a₂) + (da₁, da₂) = (a₁, 0) := (Prod.mk.inj hud).1
    have hd_eq : ((da₁, da₂), db) = ((a₁, -a₂), 0) :=
      Prod.ext (Prod.ext (by simpa using (Prod.mk.inj h1).1)
        (eq_neg_of_add_eq_zero_right (Prod.mk.inj h1).2)) (by simpa using (Prod.mk.inj hud).2)
    have hd0 : ((da₁, da₂), db) = 0 :=
      Submodule.disjoint_def.mp hD_compl.disjoint _ ⟨(a₁, -a₂), hd_eq.symm⟩ hdD
    have hda₁0 : da₁ = 0 := (Prod.mk.inj (Prod.mk.inj hd0).1).1
    have ha₁0 : a₁ = 0 := by simpa [hda₁0] using (Prod.mk.inj h1).1.symm
    rw [ha₁0, map_zero]
  · obtain ⟨_, ⟨⟨a₁', a₂'⟩, rfl⟩, ⟨⟨da₁, da₂⟩, db⟩, hdD, hud⟩ := Submodule.mem_sup.mp
      (hD_compl.sup_eq_top ▸ Submodule.mem_top : j (a₁, b) ∈ _)
    refine Submodule.mem_sup.mpr ⟨(a₁', 0), ⟨a₁', rfl⟩, (a₁ - a₁', b), ?_, by ext <;> simp⟩
    refine Submodule.mem_sup.mpr ⟨((0, a₂'), 0), ⟨a₂', rfl⟩, ((da₁, da₂), db), hdD, ?_⟩
    have h1 : (a₁', a₂') + (da₁, da₂) = (a₁, 0) := (Prod.mk.inj hud).1
    refine Prod.ext (Prod.ext ?_ (Prod.mk.inj h1).2) ((Prod.mk.inj hud).2 : 0 + db = b)
    change 0 + da₁ = a₁ - a₁'; rw [zero_add]; exact eq_sub_of_add_eq' (Prod.mk.inj h1).1
  · rw [← TauCeti.isEssential_map_equiv_iff (X.equivMapOfInjective j hj_inj)]
    exact hessD.mono fun ⟨_, x, hxX, rfl⟩ ⟨_, hxD⟩ ↦
      ⟨⟨x, hxX⟩, ⟨hxX, Submodule.mem_sup_right hxD⟩, rfl⟩

/-- Direct-summand inheritance of `Module.IsRelEjective` in the second argument. -/
theorem Module.IsRelEjective.of_isCompl_right (hAB : Module.IsRelEjective R A B)
    {B₁ B₂ : Submodule R B} (hB : IsCompl B₁ B₂) : Module.IsRelEjective R A B₁ := by
  have hAB' : Module.IsRelEjective R A (B₁ × B₂) :=
    ((LinearEquiv.refl R A).isRelEjective_congr (B₁.prodEquivOfIsCompl B₂ hB).symm).mp hAB
  intro Y hY
  let j : (A × B₁) →ₗ[R] (A × (B₁ × B₂)) :=
    (LinearMap.fst R A B₁).prod ((LinearMap.inl R B₁ B₂) ∘ₗ (LinearMap.snd R A B₁))
  have hj_inj : Function.Injective j := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.mk.inj h).1 (LinearMap.inl_injective (Prod.mk.inj h).2)
  have hY_disj : Disjoint (Y.map j) (LinearMap.range (LinearMap.inl R A (B₁ × B₂))) :=
    Submodule.disjoint_def.mpr fun _ ⟨⟨a, b₁⟩, hyY, hyj⟩ ⟨_, ha⟩ ↦ by
      have hb₁0 : b₁ = 0 := (Prod.mk.inj (Prod.mk.inj (hyj.trans ha.symm)).2).1
      rw [← hyj, Submodule.disjoint_def.mp hY (a, b₁) hyY ⟨a, Prod.ext rfl hb₁0.symm⟩, map_zero]
  obtain ⟨D, hD_compl, hessD⟩ := hAB' (Y.map j) hY_disj
  refine ⟨D.comap j, ⟨Submodule.disjoint_def.mpr fun _ ⟨a, ha⟩ hxD ↦ by
      subst ha; exact hj_inj (Submodule.disjoint_def.mp hD_compl.disjoint _ ⟨a, rfl⟩ hxD),
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b₁⟩ _ ↦ ?_)⟩, ?_⟩
  · obtain ⟨_, ⟨a', rfl⟩, ⟨da, db₁, db₂⟩, hdD, hud⟩ := Submodule.mem_sup.mp
      (hD_compl.sup_eq_top ▸ Submodule.mem_top : j (a, b₁) ∈ _)
    have h2 : ((0 : B₁), (0 : B₂)) + (db₁, db₂) = (b₁, 0) := (Prod.mk.inj hud).2
    have hdb₁ : b₁ = db₁ := by simpa using (Prod.mk.inj h2).1.symm
    have hdb₂ : (0 : B₂) = db₂ := by simpa using (Prod.mk.inj h2).2.symm
    have hd_eq : j (a - a', b₁) = (da, (db₁, db₂)) :=
      Prod.ext (eq_sub_of_add_eq' (Prod.mk.inj hud).1).symm (Prod.ext hdb₁ hdb₂)
    exact Submodule.mem_sup.mpr ⟨(a', 0), ⟨a', rfl⟩, (a - a', b₁),
      Submodule.mem_comap.mpr (hd_eq.symm ▸ hdD), by ext <;> simp⟩
  · rw [← TauCeti.isEssential_map_equiv_iff (Y.equivMapOfInjective j hj_inj)]
    exact hessD.mono fun ⟨_, y, hyY, rfl⟩ ⟨_, hyD⟩ ↦ ⟨⟨y, hyY⟩, ⟨hyY, hyD⟩, rfl⟩

/-- Direct-summand inheritance of `Module.IsRelEjective` in both arguments. -/
theorem Module.IsRelEjective.of_isCompl (hAB : Module.IsRelEjective R A B)
    {A₁ A₂ : Submodule R A} (hA : IsCompl A₁ A₂) {B₁ B₂ : Submodule R B} (hB : IsCompl B₁ B₂) :
    Module.IsRelEjective R A₁ B₁ := (hAB.of_isCompl_left hA).of_isCompl_right hB

private lemma snd_subtype_injective_of_disjoint {K : Submodule R (M₁ × M₂)}
    (hK : Disjoint K (LinearMap.range (LinearMap.inl R M₁ M₂))) :
    Function.Injective ((LinearMap.snd R M₁ M₂) ∘ₗ K.subtype) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]; intro ⟨⟨m₁, m₂⟩, hmK⟩ hx
  exact Subtype.ext (Submodule.disjoint_def.mp hK (m₁, m₂) hmK
    ⟨m₁, Prod.ext rfl (LinearMap.mem_ker.mp hx : m₂ = 0).symm⟩)

private lemma isRelEjective_of_graph_extension (K : Submodule R (M₁ × M₂))
    (g : M₂ →ₗ[R] M₁) (hg : ∀ x : K, g x.val.2 = x.val.1) :
    ∃ M₃ : Submodule R (M₁ × M₂), IsCompl (LinearMap.range (LinearMap.inl R M₁ M₂)) M₃ ∧
      TauCeti.IsEssential ((K ⊓ M₃).comap K.subtype) := by
  let M₃ : Submodule R (M₁ × M₂) := LinearMap.range (g.prod LinearMap.id)
  refine ⟨M₃, ⟨Submodule.disjoint_def.mpr fun _ ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ ↦ by
      have hm₂0 : m₂ = 0 := (Prod.mk.inj (hm₁.trans hm₂.symm)).2.symm; rw [← hm₂, hm₂0, map_zero],
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨m₁, m₂⟩ _ ↦ Submodule.mem_sup.mpr
      ⟨(m₁ - g m₂, 0), ⟨m₁ - g m₂, rfl⟩, (g m₂, m₂), ⟨m₂, rfl⟩, by ext <;> simp⟩)⟩, ?_⟩
  rw [inf_eq_left.mpr (fun ⟨m₁, m₂⟩ hmK ↦ ⟨m₂, Prod.ext (hg ⟨(m₁, m₂), hmK⟩) rfl⟩),
    Submodule.comap_subtype_self]
  exact TauCeti.isEssential_top

/-- **Relative injectivity implies ejectivity**: if `M₁` is `M₂`-injective, then `M₁` is
`M₂`-ejective. -/
theorem Module.IsRelativelyInjective.isRelEjective (h : Module.IsRelativelyInjective R M₁ M₂) :
    Module.IsRelEjective R M₁ M₂ := fun K hK ↦ by
  let π₂ : K →ₗ[R] M₂ := (LinearMap.snd R M₁ M₂) ∘ₗ K.subtype
  let eN : K ≃ₗ[R] LinearMap.range π₂ :=
    LinearEquiv.ofInjective π₂ (snd_subtype_injective_of_disjoint hK)
  obtain ⟨g, hg⟩ := h (LinearMap.range π₂)
    ((LinearMap.fst R M₁ M₂) ∘ₗ K.subtype ∘ₗ eN.symm.toLinearMap)
  exact isRelEjective_of_graph_extension K g fun x ↦ by
    have hval : ((LinearMap.range π₂).subtype (eN x) : M₂) = x.val.2 := rfl
    simpa [LinearMap.comp_apply, hval] using LinearMap.congr_fun hg (eN x)

/-- **Semisimple target implies ejectivity**: if `M₂` is semisimple (`[IsSemisimpleModule R M₂]`),
then every left `R`-module `M₁` is `M₂`-ejective. -/
theorem IsSemisimpleModule.isRelEjective [IsSemisimpleModule R M₂] :
    Module.IsRelEjective R M₁ M₂ := fun K hK ↦ by
  obtain ⟨g, hg⟩ := IsSemisimpleModule.extension_property _
    (snd_subtype_injective_of_disjoint hK) ((LinearMap.fst R M₁ M₂) ∘ₗ K.subtype)
  exact isRelEjective_of_graph_extension K g fun x ↦ LinearMap.congr_fun hg x

private lemma isCompl_sup_map_ejective {B' : Submodule R (A × B)}
    (hB' : IsCompl (LinearMap.range (LinearMap.inl R A B)) B')
    {C' : Submodule R (A × C)} (hC' : IsCompl (LinearMap.range (LinearMap.inl R A C)) C') :
    let jAB : (A × B) →ₗ[R] (A × (B × C)) :=
      (LinearMap.fst R A B).prod ((LinearMap.inl R B C) ∘ₗ (LinearMap.snd R A B))
    let jAC : (A × C) →ₗ[R] (A × (B × C)) :=
      (LinearMap.fst R A C).prod ((LinearMap.inr R B C) ∘ₗ (LinearMap.snd R A C))
    IsCompl (LinearMap.range (LinearMap.inl R A (B × C))) (B'.map jAB ⊔ C'.map jAC) ∧
      Disjoint (B'.map jAB) (C'.map jAC) := by
  intro jAB jAC
  have hdisj_BC : Disjoint (B'.map jAB) (C'.map jAC) :=
    Submodule.disjoint_def.mpr fun _ ⟨⟨a₁, b⟩, hb', eq₁⟩ ⟨⟨_, _⟩, _, eq₂⟩ ↦ by
      have hb0 : b = 0 := (Prod.mk.inj (Prod.mk.inj (eq₁.trans eq₂.symm)).2).1
      rw [← eq₁, Submodule.disjoint_def.mp hB'.disjoint (a₁, b) ⟨a₁, Prod.ext rfl hb0.symm⟩ hb',
        map_zero]
  refine ⟨⟨Submodule.disjoint_def.mpr fun _ ⟨a, ha⟩ hmem ↦ ?_,
    codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨a, b, c⟩ _ ↦ ?_)⟩, hdisj_BC⟩
  · obtain ⟨_, ⟨⟨a₁, b⟩, hb', rfl⟩, _, ⟨⟨a₂, c⟩, hc', rfl⟩, huv⟩ := Submodule.mem_sup.mp hmem
    have heq := huv.trans ha.symm
    have hb0 : b = 0 := by simpa [jAB, jAC] using (Prod.mk.inj (Prod.mk.inj heq).2).1
    have hc0 : c = 0 := by simpa [jAB, jAC] using (Prod.mk.inj (Prod.mk.inj heq).2).2
    have ha_sum : a₁ + a₂ = a := by simpa [jAB, jAC] using (Prod.mk.inj heq).1
    have hab0 := Submodule.disjoint_def.mp hB'.disjoint (a₁, b) ⟨a₁, Prod.ext rfl hb0.symm⟩ hb'
    have hac0 := Submodule.disjoint_def.mp hC'.disjoint (a₂, c) ⟨a₂, Prod.ext rfl hc0.symm⟩ hc'
    rw [← ha, ← ha_sum, (Prod.mk.inj hab0).1, (Prod.mk.inj hac0).1, add_zero, map_zero]
  · obtain ⟨⟨_, b₁⟩, ⟨_, ha₁'⟩, ⟨a₂, b₂⟩, hb₂, eqB⟩ := Submodule.mem_sup.mp
      (hB'.sup_eq_top ▸ Submodule.mem_top : ((0 : A), b) ∈ _)
    obtain ⟨⟨_, c₁⟩, ⟨_, ha₃'⟩, ⟨a₄, c₂⟩, hc₂, eqC⟩ := Submodule.mem_sup.mp
      (hC'.sup_eq_top ▸ Submodule.mem_top : ((0 : A), c) ∈ _)
    have hb₂_eq : b₂ = b := by simpa [(Prod.mk.inj ha₁').2.symm] using (Prod.mk.inj eqB).2
    have hc₂_eq : c₂ = c := by simpa [(Prod.mk.inj ha₃').2.symm] using (Prod.mk.inj eqC).2
    refine Submodule.mem_sup.mpr ⟨(a - a₂ - a₄, (0, 0)), ⟨a - a₂ - a₄, rfl⟩,
      (a₂ + a₄, (b, c)), Submodule.mem_sup.mpr ⟨jAB (a₂, b₂), ⟨(a₂, b₂), hb₂, rfl⟩,
        jAC (a₄, c₂), ⟨(a₄, c₂), hc₂, rfl⟩, by ext <;> simp [jAB, jAC, hb₂_eq, hc₂_eq]⟩, ?_⟩
    exact Prod.ext (by change (a - a₂ - a₄) + (a₂ + a₄) = a; abel)
      (Prod.ext (zero_add b) (zero_add c))

/-- **Akalan–Birkenmeier–Tercan Proposition 2.6 (binary product on the right)**: if `A` is
`B`-ejective and `A` is `C`-ejective, then `A` is `(B × C)`-ejective. -/
theorem Module.IsRelEjective.prod_right (hAB : Module.IsRelEjective R A B)
    (hAC : Module.IsRelEjective R A C) : Module.IsRelEjective R A (B × C) := by
  intro K hK
  let jAB : (A × B) →ₗ[R] (A × (B × C)) :=
    (LinearMap.fst R A B).prod ((LinearMap.inl R B C) ∘ₗ (LinearMap.snd R A B))
  let jAC : (A × C) →ₗ[R] (A × (B × C)) :=
    (LinearMap.fst R A C).prod ((LinearMap.inr R B C) ∘ₗ (LinearMap.snd R A C))
  have hjAB_inj : Function.Injective jAB := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.mk.inj h).1 (LinearMap.inl_injective (Prod.mk.inj h).2)
  have hjAC_inj : Function.Injective jAC := fun ⟨_, _⟩ ⟨_, _⟩ h ↦
    Prod.ext (Prod.mk.inj h).1 (LinearMap.inr_injective (Prod.mk.inj h).2)
  let K₁ : Submodule R (A × B) := K.comap jAB
  have hK₁_disj : Disjoint K₁ (LinearMap.range (LinearMap.inl R A B)) :=
    Submodule.disjoint_def.mpr fun _ hxK₁ ⟨a, ha⟩ ↦ by
      subst ha; exact hjAB_inj (Submodule.disjoint_def.mp hK _ hxK₁ ⟨a, rfl⟩)
  obtain ⟨B', hB'_compl, hess₁⟩ := hAB K₁ hK₁_disj
  let B'' : Submodule R (A × (B × C)) := B'.map jAB
  let KAB : Submodule R (A × (B × C)) := K ⊓ LinearMap.range jAB
  obtain ⟨Y₀, hY₀_max⟩ := Submodule.exists_maximal_disjoint (KAB.comap K.subtype)
  let Y : Submodule R (A × (B × C)) := Y₀.map K.subtype
  have hYK : Y ≤ K := Submodule.map_subtype_le K Y₀
  have hKAB_Y_disj : Disjoint KAB Y :=
    Submodule.disjoint_def.mpr fun _ hxKAB ⟨y, hyY₀, hy_eq⟩ ↦ by
      subst hy_eq; simp [Submodule.disjoint_def.mp hY₀_max.prop y hxKAB hyY₀]
  have hess_KAB_Y : TauCeti.IsEssential ((KAB ⊔ Y).comap K.subtype) := by
    have heq : (KAB ⊔ Y).comap K.subtype = KAB.comap K.subtype ⊔ Y₀ := by
      ext ⟨x, hxK⟩; simp only [Submodule.mem_comap, Submodule.coe_subtype, Submodule.mem_sup]
      exact ⟨fun ⟨u, huKAB, _, ⟨y, hyY₀, rfl⟩, hux⟩ ↦
          ⟨⟨u, huKAB.1⟩, huKAB, y, hyY₀, Subtype.ext hux⟩,
        fun ⟨⟨u, _⟩, huKAB, y, hyY₀, hux⟩ ↦
          ⟨u, huKAB, y, ⟨y, hyY₀, rfl⟩, congrArg Subtype.val hux⟩⟩
    exact heq ▸ Submodule.isEssential_sup_of_maximal_disjoint hY₀_max
  let K₂ : Submodule R (A × C) := (Y ⊔ B'').comap jAC
  have hK₂_disj : Disjoint K₂ (LinearMap.range (LinearMap.inl R A C)) :=
    Submodule.disjoint_def.mpr fun _ hxK₂ ⟨a, ha⟩ ↦ by
      obtain ⟨y, hyY, _, ⟨⟨a₂, b₂⟩, hb₂, rfl⟩, hyb⟩ := Submodule.mem_sup.mp (ha ▸ hxK₂)
      have hyc : y.2.2 = 0 := by simpa [jAB, jAC] using (Prod.mk.inj (Prod.mk.inj hyb).2).2
      have hy0 : y = 0 := Submodule.disjoint_def.mp hKAB_Y_disj y
        ⟨hYK hyY, ⟨(y.1, y.2.1), Prod.ext rfl (Prod.ext rfl hyc.symm)⟩⟩ hyY
      have hb₂0 : b₂ = 0 := by simpa [hy0, jAB, jAC] using (Prod.mk.inj (Prod.mk.inj hyb).2).1
      have ha₂_eq : a₂ = a := by simpa [hy0, jAB, jAC] using (Prod.mk.inj hyb).1
      have hab₂0 := Submodule.disjoint_def.mp hB'_compl.disjoint (a₂, b₂)
        ⟨a₂, Prod.ext rfl hb₂0.symm⟩ hb₂
      exact ha.symm.trans (Prod.ext (ha₂_eq ▸ (Prod.mk.inj hab₂0).1) rfl)
  obtain ⟨C', hC'_compl, hess₂⟩ := hAC K₂ hK₂_disj
  let C'' : Submodule R (A × (B × C)) := C'.map jAC
  have ⟨hM₃_compl, hBC_disj⟩ := isCompl_sup_map_ejective hB'_compl hC'_compl
  refine ⟨B'' ⊔ C'', hM₃_compl, ?_⟩
  suffices hsub_ess : TauCeti.IsEssential ((K ⊓ (B'' ⊔ C'')).comap (KAB ⊔ Y).subtype) by
    rw [TauCeti.isEssential_comap_subtype_iff]; intro k hkK hk0
    obtain ⟨r₁, hr₁_mem, hr₁0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess_KAB_Y k hkK hk0
    obtain ⟨r₂, hr₂_mem, hr₂0⟩ :=
      TauCeti.isEssential_comap_subtype_iff.mp hsub_ess (r₁ • k) hr₁_mem hr₁0
    exact ⟨r₂ * r₁, by rwa [mul_smul], by rwa [mul_smul]⟩
  rw [TauCeti.isEssential_comap_subtype_iff]; intro z hz hz0
  obtain ⟨_, ⟨huK, ⟨⟨ua, ub⟩, rfl⟩⟩, y, hyY, rfl⟩ := Submodule.mem_sup.mp hz
  by_cases hy0 : y = 0
  · rw [hy0, add_zero] at hz0 ⊢
    obtain ⟨r, ⟨_, hrB'⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess₁ (ua, ub) huK
      fun h0 ↦ hz0 (by rw [h0, map_zero])
    exact ⟨r, ⟨K.smul_mem r huK, Submodule.mem_sup_left ⟨r • (ua, ub), hrB', map_smul _ _ _⟩⟩,
      fun h0 ↦ hr0 (hjAB_inj (by rwa [map_smul, map_zero]))⟩
  · obtain ⟨⟨_, b₁⟩, ⟨_, ha₁'⟩, ⟨a₂, b₂⟩, hb₂, eqB⟩ := Submodule.mem_sup.mp
      (hB'_compl.sup_eq_top ▸ Submodule.mem_top : ((0 : A), y.2.1) ∈ _)
    have hb₂_eq : b₂ = y.2.1 := by simpa [(Prod.mk.inj ha₁').2.symm] using (Prod.mk.inj eqB).2
    let p : A × C := (y.1 - a₂, y.2.2)
    have hp_eq : jAC p = y - jAB (a₂, b₂) := by ext <;> simp [jAC, jAB, p, hb₂_eq]
    have hpK₂ : p ∈ K₂ := by
      change jAC p ∈ Y ⊔ B''; rw [hp_eq]
      exact sub_mem (Submodule.mem_sup_left hyY) (Submodule.mem_sup_right ⟨(a₂, b₂), hb₂, rfl⟩)
    have hp_ne : p ≠ 0 := fun hp0 ↦ hy0 (Submodule.disjoint_def.mp hKAB_Y_disj y
      ⟨hYK hyY, ⟨(a₂, b₂), (sub_eq_zero.mp (by rw [← hp_eq, hp0, map_zero])).symm⟩⟩ hyY)
    obtain ⟨r₁, ⟨_, hr₁C'⟩, hr₁0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess₂ p hpK₂ hp_ne
    have hr₁y_BC : r₁ • y ∈ B'' ⊔ C'' := by
      rw [show r₁ • y = jAB (r₁ • (a₂, b₂)) + jAC (r₁ • p) by
        rw [map_smul, map_smul, hp_eq, smul_sub, add_sub_cancel]]
      exact Submodule.add_mem_sup ⟨r₁ • (a₂, b₂), B'.smul_mem r₁ hb₂, rfl⟩ ⟨r₁ • p, hr₁C', rfl⟩
    have hr₁y_ne : r₁ • y ≠ 0 := fun h0 ↦ by
      have h_eq : jAC (r₁ • p) = -(jAB (r₁ • (a₂, b₂))) := by
        rw [map_smul, map_smul, hp_eq, smul_sub, h0, zero_sub]
      exact hr₁0 (hjAC_inj ((Submodule.disjoint_def.mp hBC_disj _
        (h_eq.symm ▸ neg_mem ⟨r₁ • (a₂, b₂), B'.smul_mem r₁ hb₂, rfl⟩)
        ⟨r₁ • p, hr₁C', rfl⟩).trans (map_zero jAC).symm))
    have hr₁z_ne : r₁ • (jAB (ua, ub) + y) ≠ 0 := fun h0 ↦ by
      rw [smul_add] at h0
      exact hr₁y_ne (Submodule.disjoint_def.mp hKAB_Y_disj _ ⟨K.smul_mem r₁ (hYK hyY),
        ⟨-(r₁ • (ua, ub)), by rw [map_neg, map_smul, ← eq_neg_of_add_eq_zero_right h0]⟩⟩
        (Y.smul_mem r₁ hyY))
    by_cases hr₁u : r₁ • (ua, ub) = 0
    · refine ⟨r₁, ?_, hr₁z_ne⟩
      rw [smul_add, ← map_smul, hr₁u, map_zero, zero_add]; exact ⟨K.smul_mem r₁ (hYK hyY), hr₁y_BC⟩
    · obtain ⟨r₂, ⟨_, hr₂B'⟩, hr₂0⟩ :=
        TauCeti.isEssential_comap_subtype_iff.mp hess₁ (r₁ • (ua, ub)) (K₁.smul_mem r₁ huK) hr₁u
      have hsum_ne : (r₂ * r₁) • (jAB (ua, ub) + y) ≠ 0 := fun hsum0 ↦ by
        rw [mul_smul, smul_add, smul_add, ← jAB.map_smul, ← jAB.map_smul] at hsum0
        have heq_uy : jAB (r₂ • r₁ • (ua, ub)) = -((r₂ * r₁) • y) := by
          rw [mul_smul]; exact eq_neg_of_add_eq_zero_left hsum0
        have hmem_KAB : jAB (r₂ • r₁ • (ua, ub)) ∈ KAB := by
          refine ⟨?_, ⟨_, rfl⟩⟩; rw [← mul_smul, jAB.map_smul]; exact K.smul_mem (r₂ * r₁) huK
        exact hr₂0 (hjAB_inj ((Submodule.disjoint_def.mp hKAB_Y_disj _ hmem_KAB
          (heq_uy.symm ▸ neg_mem (Y.smul_mem (r₂ * r₁) hyY))).trans (map_zero jAB).symm))
      refine ⟨r₂ * r₁, ⟨K.smul_mem (r₂ * r₁) (add_mem huK (hYK hyY)), ?_⟩, hsum_ne⟩
      rw [smul_add, mul_smul, mul_smul, ← jAB.map_smul, ← jAB.map_smul]
      exact add_mem (Submodule.mem_sup_left ⟨_, hr₂B', rfl⟩) ((B'' ⊔ C'').smul_mem r₂ hr₁y_BC)

/-- Internal binary direct-sum closure on the right for `Module.IsRelEjective`. -/
theorem Module.IsRelEjective.of_isCompl_sum_right {B₁ B₂ : Submodule R M} (hB : IsCompl B₁ B₂)
    (h₁ : Module.IsRelEjective R A B₁) (h₂ : Module.IsRelEjective R A B₂) :
    Module.IsRelEjective R A M :=
  ((LinearEquiv.refl R A).isRelEjective_congr (B₁.prodEquivOfIsCompl B₂ hB)).mp (h₁.prod_right h₂)

/-- Finite external direct-sum closure on the right for `Module.IsRelEjective`. -/
theorem Module.IsRelEjective.dfinsupp_right {n : ℕ}
    {N : Fin n → Type*} [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)]
    (h : ∀ i : Fin n, Module.IsRelEjective R A (N i)) :
    Module.IsRelEjective R A (⨁ i : Fin n, N i) := by
  induction n with
  | zero => exact Module.isRelEjective_subsingleton_right
  | succ n ih =>
    exact ((LinearEquiv.refl R A).isRelEjective_congr (dfinsuppFinSuccEquiv (R := R) N).symm).mp
      ((h 0).prod_right (ih fun i ↦ h i.succ))

/-- Finite internal direct-sum closure on the right for `Module.IsRelEjective`. -/
theorem Module.IsRelEjective.isInternal_right {n : ℕ} {S : Fin n → Submodule R M}
    (hS : DirectSum.IsInternal S) (h : ∀ i : Fin n, Module.IsRelEjective R A (S i)) :
    Module.IsRelEjective R A M :=
  ((LinearEquiv.refl R A).isRelEjective_congr
    (LinearEquiv.ofBijective (DirectSum.coeLinearMap S) hS)).mp
    (Module.IsRelEjective.dfinsupp_right h)

end EjectiveModules

section IntWitnesses

/-- Over `ℤ`, the divisible module `ℚ` is `(ZMod n)`-injective for every `n : ℕ`. -/
theorem Module.isRelativelyInjective_int_rat_zmod (n : ℕ) :
    Module.IsRelativelyInjective ℤ ℚ (ZMod n) :=
  have : Module.Injective ℤ ℚ := (Module.Baer.of_isDivisibleBy ℚ).injective
  Module.IsRelativelyInjective.of_injective

/-- Over `ℤ`, `ℚ` is `(ZMod n)`-ojective for every `n : ℕ`. -/
theorem Module.isRelOjective_int_rat_zmod (n : ℕ) : Module.IsRelOjective ℤ ℚ (ZMod n) :=
  (Module.isRelativelyInjective_int_rat_zmod n).isRelOjective

/-- Over `ℤ`, `ℚ` is `(ZMod n)`-ejective for every `n : ℕ`. -/
theorem Module.isRelEjective_int_rat_zmod (n : ℕ) : Module.IsRelEjective ℤ ℚ (ZMod n) :=
  (Module.isRelativelyInjective_int_rat_zmod n).isRelEjective

/-- Concrete negative witness over `ℤ`: `ZMod 2` is **not** `(ZMod 4)`-ejective. -/
theorem Module.not_isRelEjective_int_zmod_two_zmod_four :
    ¬ Module.IsRelEjective ℤ (ZMod 2) (ZMod 4) := by
  intro h; set g₀ : ZMod 2 × ZMod 4 := (1, 2)
  let K : Submodule ℤ (ZMod 2 × ZMod 4) := Submodule.span ℤ {g₀}
  have hK_disj : Disjoint K (LinearMap.range (LinearMap.inl ℤ (ZMod 2) (ZMod 4))) :=
    Submodule.disjoint_def.mpr fun _ hxK ⟨a, ha⟩ ↦ by
      obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hxK
      have hm2 : (m : ZMod 4) * 2 = 0 := by simpa [g₀] using (Prod.mk.inj ha).2.symm
      have h4 : (4 : ℤ) ∣ m * 2 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd (m * 2) 4).mp (by simpa using hm2)
      have hm_even : (m : ZMod 2) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd m 2).mpr (by omega)
      ext <;> simp [g₀, hm_even, hm2]
  obtain ⟨M₃, hM₃_compl, hess⟩ := h K hK_disj
  obtain ⟨r, ⟨_, hrM₃⟩, hr0⟩ := TauCeti.isEssential_comap_subtype_iff.mp hess g₀
    (Submodule.mem_span_singleton_self g₀) (by decide)
  have hr_eq : r • g₀ = g₀ := by
    obtain ⟨k, rfl | rfl⟩ := Int.even_or_odd' r
    · exact absurd (by rw [mul_comm, mul_smul, show (2 : ℤ) • g₀ = 0 by decide, smul_zero]) hr0
    · rw [add_smul, one_smul, mul_comm, mul_smul, show (2 : ℤ) • g₀ = 0 by decide, smul_zero,
        zero_add]
  obtain ⟨_, ⟨a, rfl⟩, v, hvM₃, huv⟩ := Submodule.mem_sup.mp
    (hM₃_compl.sup_eq_top ▸ Submodule.mem_top : ((0 : ZMod 2), (1 : ZMod 4)) ∈ _)
  have hv_eq : v = (-a, 1) := Prod.ext (eq_neg_of_add_eq_zero_right (Prod.mk.inj huv).1)
    (by simpa using (Prod.mk.inj huv).2)
  have h2v_eq : (2 : ℤ) • v = (0, 2) :=
    hv_eq ▸ Prod.ext (by fin_cases a <;> decide) (by decide : (2 : ℤ) • (1 : ZMod 4) = 2)
  have h10_M₃ : ((1 : ZMod 2), (0 : ZMod 4)) ∈ M₃ := by
    have hsub := sub_mem (hr_eq ▸ hrM₃) (h2v_eq ▸ M₃.smul_mem 2 hvM₃)
    rwa [show g₀ - ((0 : ZMod 2), (2 : ZMod 4)) = (1, 0) by decide] at hsub
  exact absurd (congrArg Prod.fst
    (Submodule.disjoint_def.mp hM₃_compl.disjoint _ ⟨1, rfl⟩ h10_M₃)) (by decide)

/-- Separation witness over `ℤ`: `ZMod 2` **is** `(ZMod 4)`-ojective. -/
theorem Module.isRelOjective_int_zmod_two_zmod_four :
    Module.IsRelOjective ℤ (ZMod 2) (ZMod 4) := by
  intro C hC
  let IA : Submodule ℤ (ZMod 4 × ZMod 2) := LinearMap.range (LinearMap.inl ℤ (ZMod 4) (ZMod 2))
  let IB : Submodule ℤ (ZMod 4 × ZMod 2) := LinearMap.range (LinearMap.inr ℤ (ZMod 4) (ZMod 2))
  have hunit_top : ∀ {c : ZMod 4}, IsUnit c → (c, (0 : ZMod 2)) ∈ C ⊔ IB → C ⊔ IB = ⊤ :=
    fun {c} hc hmem ↦ eq_top_iff.mpr fun ⟨u, v⟩ _ ↦ by
      obtain ⟨u₀, hu₀⟩ := hc.exists_right_inv
      have h10 : ((1 : ZMod 4), (0 : ZMod 2)) ∈ C ⊔ IB := by
        have hsm := (C ⊔ IB).smul_mem (u₀.val : ℤ) hmem
        rwa [Prod.smul_mk, smul_zero, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_zmod_val,
          mul_comm, hu₀] at hsm
      have hu : (u, (0 : ZMod 2)) ∈ C ⊔ IB := by
        have hsm := (C ⊔ IB).smul_mem (u.val : ℤ) h10
        rwa [Prod.smul_mk, smul_zero, zsmul_eq_mul, mul_one, Int.cast_natCast,
          ZMod.natCast_zmod_val] at hsm
      simpa using add_mem hu (Submodule.mem_sup_right ⟨v, rfl⟩)
  by_cases htop : C ⊔ IB = ⊤
  · refine ⟨⊥, bot_le, IB, le_rfl, ?_, disjoint_bot_left⟩
    rw [bot_sup_eq]; exact ⟨hC.prop.symm, codisjoint_iff.mpr htop⟩
  · by_cases hex : ∃ a : ZMod 4, (a, (1 : ZMod 2)) ∈ C
    · obtain ⟨a, haC⟩ := hex
      have h01_IB : ((0 : ZMod 4), (1 : ZMod 2)) ∈ IB := ⟨1, rfl⟩
      have ha0_CB : (a, (0 : ZMod 2)) ∈ C ⊔ IB := by
        simpa using sub_mem (Submodule.mem_sup_left haC) (Submodule.mem_sup_right h01_IB)
      have ha2 : a = 2 := by
        fin_cases a
        · exact absurd (congrArg Prod.snd
            (Submodule.disjoint_def.mp hC.prop ((0 : ZMod 4), 1) h01_IB haC)) (by decide)
        · exact (htop (hunit_top isUnit_one ha0_CB)).elim
        · rfl
        · exact (htop (hunit_top (by decide : IsUnit (3 : ZMod 4)) ha0_CB)).elim
      subst ha2; refine ⟨IA, le_rfl, ⊥, bot_le, ?_, disjoint_bot_right⟩; rw [sup_bot_eq]
      refine ⟨Submodule.disjoint_def.mpr fun _ hxC ⟨x, hx⟩ ↦ ?_,
        codisjoint_iff.mpr (eq_top_iff.mpr fun ⟨x, y⟩ _ ↦ ?_)⟩
      · subst hx; have hxC' : (x, (0 : ZMod 2)) ∈ C := hxC
        have hx0 : x = 0 := by
          fin_cases x
          · rfl
          · exact (htop (hunit_top isUnit_one (Submodule.mem_sup_left hxC'))).elim
          · have hsub : ((0 : ZMod 4), (1 : ZMod 2)) ∈ C :=
              (by decide : ((2 : ZMod 4), (1 : ZMod 2)) - (⟨2, by decide⟩, 0) = (0, 1)) ▸
                sub_mem haC hxC'
            exact absurd (congrArg Prod.snd
              (Submodule.disjoint_def.mp hC.prop ((0 : ZMod 4), 1) h01_IB hsub)) (by decide)
          · exact (htop (hunit_top (by decide : IsUnit (3 : ZMod 4))
              (Submodule.mem_sup_left hxC'))).elim
        rw [hx0, map_zero]
      · fin_cases y
        · exact Submodule.mem_sup_right ⟨x, rfl⟩
        · exact Submodule.mem_sup.mpr ⟨(2, 1), haC, (x - 2, 0), ⟨x - 2, rfl⟩,
            Prod.ext (add_sub_cancel 2 x) rfl⟩
    · push Not at hex
      have hC_le_IA : C ≤ IA := fun ⟨a, b⟩ habC ↦ by
        fin_cases b
        · exact ⟨a, rfl⟩
        · exact (hex a habC).elim
      have hIA_disj : Disjoint IB IA := Submodule.disjoint_def.mpr fun _ ⟨b, hb⟩ ⟨a, ha⟩ ↦ by
        have ha0 : a = 0 := (Prod.mk.inj (ha.trans hb.symm)).1; rw [← ha, ha0, map_zero]
      exfalso; apply htop; rw [hC.eq_of_le hIA_disj hC_le_IA, eq_top_iff]; rintro ⟨x, y⟩ _
      exact Submodule.mem_sup.mpr ⟨(x, 0), ⟨x, rfl⟩, (0, y), ⟨y, rfl⟩, by ext <;> simp⟩

/-- Concrete negative witness over `ℤ`: `ZMod 2` is **not** `(ZMod 4)`-injective. -/
theorem Module.not_isRelativelyInjective_int_zmod_two_zmod_four :
    ¬ Module.IsRelativelyInjective ℤ (ZMod 2) (ZMod 4) :=
  fun h ↦ Module.not_isRelEjective_int_zmod_two_zmod_four h.isRelEjective

/-- Concrete negative witness over `ℤ`: `ZMod 2` is **not** `ℤ`-ojective. -/
theorem Module.not_isRelOjective_int_zmod_two_int : ¬ Module.IsRelOjective ℤ (ZMod 2) ℤ := by
  intro h; set g₀ : ℤ × ZMod 2 := (2, 1)
  let C : Submodule ℤ (ℤ × ZMod 2) := Submodule.span ℤ {g₀}
  let IB : Submodule ℤ (ℤ × ZMod 2) := LinearMap.range (LinearMap.inr ℤ ℤ (ZMod 2))
  have hC_disj : Disjoint C IB := Submodule.disjoint_def.mpr fun _ hxC ⟨b, hb⟩ ↦ by
    obtain ⟨m, rfl⟩ := Submodule.mem_span_singleton.mp hxC
    have h1 : 2 * m = 0 := by simpa [g₀, mul_comm] using (Prod.mk.inj hb).1.symm
    simp [show m = 0 by omega]
  have hess : TauCeti.IsEssential (C ⊔ IB) := by
    rw [TauCeti.isEssential_iff_forall_exists_smul]; rintro ⟨n, b⟩ hnb
    by_cases hn : n = 0
    · refine ⟨1, ?_, by simpa using hnb⟩; rw [one_smul, hn]; exact Submodule.mem_sup_right ⟨b, rfl⟩
    · refine ⟨2, ?_, fun h0 ↦ hn (by have := (Prod.mk.inj h0).1; dsimp at this; omega)⟩
      have h2b : (2 : ℤ) • b = 0 := by fin_cases b <;> decide
      have heq : (2 : ℤ) • (n, b) = n • g₀ + (0, -(n : ZMod 2)) := Prod.ext (by simp [g₀, mul_comm])
        (by rw [Prod.smul_mk, h2b]; change (0 : ZMod 2) = n • (1 : ZMod 2) + -(n : ZMod 2)
            rw [zsmul_eq_mul, mul_one, add_neg_cancel])
      exact heq ▸ Submodule.add_mem_sup
        (C.smul_mem n (Submodule.mem_span_singleton_self g₀)) ⟨-(n : ZMod 2), rfl⟩
  obtain ⟨A', _, B', _, hcompl, _⟩ := h C
    (Submodule.isClosedSubmodule_span_two_one_int_prod_zmod_two.maximal_disjoint_of_isEssential_sup
      hC_disj hess)
  exact Submodule.not_exists_isCompl_span_two_one_int_prod_zmod_two ⟨A' ⊔ B', hcompl⟩

end IntWitnesses
