module

public import PaperLib.RingTheory.OreLocalization.NonsingularModule.Singular
public import TauCeti.Algebra.Module.Injective.Envelope.Existence

/-!
# Canonical Injective Hulls, Relative Density, Rational Hulls, and Rationally Complete Modules

This module develops canonical injective hulls, relative and absolute dense (rational) submodules,
homological and direct-sum characterizations of density, envelope-parametric and canonical rational
hulls, rationally complete modules, nonsingular rational-hull collapse, unique extension of module
homomorphisms from dense submodules, canonical endomorphism-ring embeddings into the rational hull,
and concrete arithmetic witnesses over `ℤ`, `ℚ`, and `ZMod p`.

## Main declarations

- `Module.InjectiveHull`, `Module.injectiveHullEmbed`,
  `Module.isInjectiveEnvelope_injectiveHullEmbed`, `Module.injectiveHullEquivOfIsInjectiveEnvelope`:
  canonical injective hull $E(M)$ and comparison equivalences to arbitrary injective envelopes.
- `Submodule.IsRelDense`, `Submodule.IsDenseSubmodule`, `Submodule.dfinsuppSubmodule`:
  $K$-dense submodules $N \le^{\mathrm{den}}_K M$ and dense submodules $N \le^{\mathrm{den}} M$,
  lattice permanence, essentiality, transitivity (`Submodule.isDenseSubmodule_iff_of_le`),
  homological characterizations (`Submodule.isRelDense_iff_forall_subsingleton_quotient_hom`,
  `Submodule.isRelDense_iff_subsingleton_quotient_hom`,
  `Submodule.isRelDense_iff_forall_ker_hom_eq_zero`), and direct-sum characterizations
  (`Submodule.isRelDense_dfinsupp_iff`, `Submodule.isDenseSubmodule_dfinsuppSubmodule_iff`).
- `LinearMap.rationalHullSubmodule`, `Module.rationalHullSubmodule`, `Module.RationalHull`,
  `Module.rationalHullEmbed`, `Module.rationalHullToInjectiveHull`: envelope-parametric and
  canonical rational hulls $\widetilde{E}(M) \le E(M)$ with fixed-point, residual,
  relative-density, and maximal-dense characterizations.
- `Module.IsRationallyComplete`, `Module.Injective.instIsRationallyComplete`,
  `Module.instIsRationallyCompleteRationalHull`,
  `Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range`,
  `Module.isRationallyComplete_iff_bijective_rationalHullEmbed`,
  `LinearMap.rationalHullSubmodule_eq_top_of_isNonsingular`,
  `Module.rationalHullEquivInjectiveHullOfIsNonsingular`: rationally complete modules and collapse
  $\widetilde{E}(M) \simeq E(M)$ for nonsingular modules.
- `Submodule.IsRelDense.existsUnique_extension_rationalHull`,
  `Submodule.IsRelDense.extensionRationalHull`,
  `Submodule.IsRelDense.existsUnique_extension_of_isRationallyComplete`,
  `Module.endToRationalHull`, `Module.endToRationalHull_injective`: unique extension from $K$-dense
  submodules into $\widetilde{E}(K)$ with dense image and injective ring embedding
  $\mathrm{End}_A(M) \hookrightarrow \mathrm{End}_A(\widetilde{E}(M))$.
- `Rat.isDenseSubmodule_range_intCast`, `Rat.instIsRationallyCompleteInt`,
  `Module.not_isRationallyComplete_int_self`, `ZMod.instIsRationallyCompleteInt`,
  `ZMod.not_injective_int`: arithmetic witnesses over $\mathbb{Z}$.

## Formalization notes

None.

## References

* Gangyong Lee, *The rational hull of modules*, arXiv:2309.12621 (2023) (source licensed under
  CC BY 4.0).
-/

public section

namespace PaperLib

universe u v w w'

/-! ### 1. Canonical Injective Hull -/

section CanonicalInjectiveHull

variable (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M] [Small.{v} A]

/-- The **canonical injective hull** $E(M)$ of a left $A$-module $M$ in its own universe. -/
@[expose]
noncomputable def Module.InjectiveHull : Type v :=
  (TauCeti.exists_isInjectiveEnvelope A M).choose

/-- Additive commutative group structure on `Module.InjectiveHull A M`. -/
noncomputable instance Module.instAddCommGroupInjectiveHull :
    AddCommGroup (Module.InjectiveHull A M) :=
  (TauCeti.exists_isInjectiveEnvelope A M).choose_spec.choose

/-- Left $A$-module structure on `Module.InjectiveHull A M`. -/
noncomputable instance Module.instModuleInjectiveHull :
    Module A (Module.InjectiveHull A M) :=
  (TauCeti.exists_isInjectiveEnvelope A M).choose_spec.choose_spec.choose

/-- Canonical essential $A$-linear embedding $\iota_M : M \hookrightarrow E(M)$. -/
@[expose]
noncomputable def Module.injectiveHullEmbed : M →ₗ[A] Module.InjectiveHull A M :=
  (TauCeti.exists_isInjectiveEnvelope A M).choose_spec.choose_spec.choose_spec.choose

/-- `Module.injectiveHullEmbed A M` is an injective envelope of $M$. -/
theorem Module.isInjectiveEnvelope_injectiveHullEmbed :
    TauCeti.IsInjectiveEnvelope (Module.injectiveHullEmbed A M) :=
  (TauCeti.exists_isInjectiveEnvelope A M).choose_spec.choose_spec.choose_spec.choose_spec

/-- `Module.InjectiveHull A M` is an injective left $A$-module. -/
instance Module.instInjectiveInjectiveHull :
    Module.Injective A (Module.InjectiveHull A M) :=
  (Module.isInjectiveEnvelope_injectiveHullEmbed A M).moduleInjective

/-- `Module.injectiveHullEmbed A M` is injective. -/
theorem Module.injectiveHullEmbed_injective :
    Function.Injective (Module.injectiveHullEmbed A M) :=
  (Module.isInjectiveEnvelope_injectiveHullEmbed A M).injective

/-- The image of `Module.injectiveHullEmbed A M` is essential in `Module.InjectiveHull A M`. -/
theorem Module.isEssential_range_injectiveHullEmbed :
    TauCeti.IsEssential (LinearMap.range (Module.injectiveHullEmbed A M)) :=
  (Module.isInjectiveEnvelope_injectiveHullEmbed A M).isEssential_range

variable {A M} in
/-- Canonical $A$-linear equivalence `Module.InjectiveHull A M ≃ₗ[A] E` comparing the canonical
injective hull with any injective envelope `f : M →ₗ[A] E` under $M$. -/
noncomputable def Module.injectiveHullEquivOfIsInjectiveEnvelope {E : Type w}
    [AddCommGroup E] [Module A E] [Small.{w} A] {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) : Module.InjectiveHull A M ≃ₗ[A] E :=
  ((Module.isInjectiveEnvelope_injectiveHullEmbed A M).exists_linearEquiv hf).choose

variable {A M} in
@[simp]
theorem Module.injectiveHullEquivOfIsInjectiveEnvelope_comp_injectiveHullEmbed {E : Type w}
    [AddCommGroup E] [Module A E] [Small.{w} A] {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    (Module.injectiveHullEquivOfIsInjectiveEnvelope hf : Module.InjectiveHull A M →ₗ[A] E) ∘ₗ
      Module.injectiveHullEmbed A M = f :=
  ((Module.isInjectiveEnvelope_injectiveHullEmbed A M).exists_linearEquiv hf).choose_spec

variable {A M} in
@[simp]
theorem Module.injectiveHullEquivOfIsInjectiveEnvelope_apply_injectiveHullEmbed {E : Type w}
    [AddCommGroup E] [Module A E] [Small.{w} A] {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) (m : M) :
    Module.injectiveHullEquivOfIsInjectiveEnvelope hf (Module.injectiveHullEmbed A M m) = f m :=
  LinearMap.congr_fun (Module.injectiveHullEquivOfIsInjectiveEnvelope_comp_injectiveHullEmbed hf) m

variable {A M} in
@[simp]
theorem Module.injectiveHullEquivOfIsInjectiveEnvelope_symm_apply {E : Type w}
    [AddCommGroup E] [Module A E] [Small.{w} A] {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) (m : M) :
    (Module.injectiveHullEquivOfIsInjectiveEnvelope hf).symm (f m) =
      Module.injectiveHullEmbed A M m :=
  (Module.injectiveHullEquivOfIsInjectiveEnvelope hf).symm_apply_eq.mpr
    (Module.injectiveHullEquivOfIsInjectiveEnvelope_apply_injectiveHullEmbed hf m).symm

end CanonicalInjectiveHull

/-! ### 2. Relative Density and Dense Submodules -/

/-- A submodule $N \le M$ is **$K$-dense** (`Submodule.IsRelDense K N`, written
$N \le^{\mathrm{den}}_K M$) if for every $m \in M$ and nonzero $x \in K$ there exists $a \in A$
with $a \cdot m \in N$ and $a \cdot x \ne 0$. -/
@[expose]
def Submodule.IsRelDense (K : Type*) {A M : Type*} [Semiring A] [AddCommMonoid M] [Module A M]
    [AddCommMonoid K] [Module A K] (N : Submodule A M) : Prop :=
  ∀ m : M, ∀ x : K, x ≠ 0 → ∃ a : A, a • m ∈ N ∧ a • x ≠ 0

section RelDenseSemiring

variable {A M M₂ K K₂ : Type*} [Semiring A]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M₂] [Module A M₂]
  [AddCommMonoid K] [Module A K] [AddCommMonoid K₂] [Module A K₂]

variable (K) in
/-- Definitional unfolding of `Submodule.IsRelDense`. -/
theorem Submodule.isRelDense_def (N : Submodule A M) :
    Submodule.IsRelDense K N =
      (∀ m : M, ∀ x : K, x ≠ 0 → ∃ a : A, a • m ∈ N ∧ a • x ≠ 0) := rfl

@[grind =]
theorem Submodule.isRelDense_iff {N : Submodule A M} :
    Submodule.IsRelDense K N ↔
      ∀ m : M, ∀ x : K, x ≠ 0 → ∃ a : A, a • m ∈ N ∧ a • x ≠ 0 := Iff.rfl

/-- A submodule $N \le M$ is **dense** (`Submodule.IsDenseSubmodule N`, written
$N \le^{\mathrm{den}} M$) if it is $M$-dense in $M$. -/
@[expose]
def Submodule.IsDenseSubmodule (N : Submodule A M) : Prop :=
  Submodule.IsRelDense M N

/-- Definitional unfolding of `Submodule.IsDenseSubmodule`. -/
theorem Submodule.isDenseSubmodule_def (N : Submodule A M) :
    Submodule.IsDenseSubmodule N = Submodule.IsRelDense M N := rfl

@[grind =]
theorem Submodule.isDenseSubmodule_iff {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔
      ∀ m : M, ∀ x : M, x ≠ 0 → ∃ a : A, a • m ∈ N ∧ a • x ≠ 0 := Iff.rfl

/-- `Submodule.IsDenseSubmodule N` is equivalent to self-relative density
`Submodule.IsRelDense M N`. -/
theorem Submodule.isDenseSubmodule_iff_isRelDense_self {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔ Submodule.IsRelDense M N := Iff.rfl

variable (K) in
/-- The top submodule `⊤` is $K$-dense in $M$ for every $K$. -/
@[simp]
theorem Submodule.isRelDense_top : Submodule.IsRelDense K (⊤ : Submodule A M) := fun _ _ hx ↦
  ⟨1, Submodule.mem_top, by rwa [one_smul]⟩

/-- The top submodule `⊤` is dense in $M$. -/
@[simp]
theorem Submodule.isDenseSubmodule_top : Submodule.IsDenseSubmodule (⊤ : Submodule A M) :=
  Submodule.isRelDense_top M

variable (K) in
/-- Every submodule of $M$ is $K$-dense when $K$ is a subsingleton. -/
theorem Submodule.isRelDense_of_subsingleton_right [Subsingleton K] (N : Submodule A M) :
    Submodule.IsRelDense K N := fun _ x hx ↦ absurd (Subsingleton.elim x 0) hx

/-- The zero submodule `⊥` is dense in $M$ if and only if $M$ is a subsingleton. -/
@[simp]
theorem Submodule.isDenseSubmodule_bot_iff :
    Submodule.IsDenseSubmodule (⊥ : Submodule A M) ↔ Subsingleton M := by
  refine ⟨fun h ↦ subsingleton_iff_forall_eq 0 |>.mpr fun x ↦ ?_,
    fun _ ↦ Submodule.isRelDense_of_subsingleton_right M ⊥⟩
  by_contra hx
  obtain ⟨a, ha0, hax⟩ := h x x hx
  exact hax ((Submodule.mem_bot A).mp ha0)

/-- Upward monotonicity of `Submodule.IsRelDense`. -/
theorem Submodule.IsRelDense.mono {N N' : Submodule A M} (hN : Submodule.IsRelDense K N)
    (h : N ≤ N') : Submodule.IsRelDense K N' := fun m x hx ↦ by
  obtain ⟨a, ham, hax⟩ := hN m x hx
  exact ⟨a, h ham, hax⟩

/-- Upward monotonicity of `Submodule.IsDenseSubmodule`. -/
theorem Submodule.IsDenseSubmodule.mono {N N' : Submodule A M} (hN : Submodule.IsDenseSubmodule N)
    (h : N ≤ N') : Submodule.IsDenseSubmodule N' :=
  Submodule.IsRelDense.mono hN h

/-- The preimage of a $K$-dense submodule along any $A$-linear map is $K$-dense. -/
theorem Submodule.IsRelDense.comap {N : Submodule A M₂} (hN : Submodule.IsRelDense K N)
    (f : M →ₗ[A] M₂) : Submodule.IsRelDense K (N.comap f) := fun m x hx ↦ by
  obtain ⟨a, hafm, hax⟩ := hN (f m) x hx
  exact ⟨a, Submodule.mem_comap.mpr (by rwa [map_smul]), hax⟩

/-- Contravariant permanence of `Submodule.IsRelDense` along injective linear maps on the right. -/
theorem Submodule.IsRelDense.of_injective_right {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    {g : K₂ →ₗ[A] K} (hg : Function.Injective g) : Submodule.IsRelDense K₂ N := fun m x hx ↦ by
  have hgx : g x ≠ 0 := fun h0 ↦ hx (hg (by rw [h0, map_zero]))
  obtain ⟨a, ham, hagx⟩ := hN m (g x) hgx
  exact ⟨a, ham, fun hax0 ↦ hagx (by rw [← map_smul, hax0, map_zero])⟩

/-- Transport along an $A$-linear equivalence of ambient modules preserves and reflects
`Submodule.IsRelDense`. -/
@[simp]
theorem Submodule.isRelDense_map_equiv_iff {N : Submodule A M} (e : M ≃ₗ[A] M₂) :
    Submodule.IsRelDense K (N.map (e : M →ₗ[A] M₂)) ↔ Submodule.IsRelDense K N := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simpa [Submodule.comap_map_eq_of_injective e.injective] using h.comap (e : M →ₗ[A] M₂)
  · rw [Submodule.map_equiv_eq_comap_symm]
    exact h.comap (e.symm : M₂ →ₗ[A] M)

/-- $A$-linear equivalences in the right target preserve and reflect `Submodule.IsRelDense`. -/
theorem LinearEquiv.isRelDense_right_iff {N : Submodule A M} (e : K ≃ₗ[A] K₂) :
    Submodule.IsRelDense K N ↔ Submodule.IsRelDense K₂ N :=
  ⟨fun h ↦ h.of_injective_right e.symm.injective, fun h ↦ h.of_injective_right e.injective⟩

/-- Transport along an $A$-linear equivalence preserves and reflects
`Submodule.IsDenseSubmodule`. -/
@[simp]
theorem Submodule.isDenseSubmodule_map_equiv_iff {N : Submodule A M} (e : M ≃ₗ[A] M₂) :
    Submodule.IsDenseSubmodule (N.map (e : M →ₗ[A] M₂)) ↔ Submodule.IsDenseSubmodule N := by
  rw [Submodule.isDenseSubmodule_def, Submodule.isDenseSubmodule_def,
    Submodule.isRelDense_map_equiv_iff e, LinearEquiv.isRelDense_right_iff e.symm]

/-- Every dense submodule of $M$ is essential in $M$ (`TauCeti.IsEssential`). -/
theorem Submodule.IsDenseSubmodule.isEssential {N : Submodule A M}
    (hN : Submodule.IsDenseSubmodule N) : TauCeti.IsEssential N :=
  TauCeti.isEssential_iff_forall_exists_smul.mpr fun x hx ↦ hN x x hx

/-- The binary infimum of two $K$-dense submodules is $K$-dense. -/
theorem Submodule.IsRelDense.inf {L N : Submodule A M} (hL : Submodule.IsRelDense K L)
    (hN : Submodule.IsRelDense K N) : Submodule.IsRelDense K (L ⊓ N) := fun m x hx ↦ by
  obtain ⟨a₁, ha₁m, ha₁x⟩ := hL m x hx
  obtain ⟨a₂, ha₂m, ha₂x⟩ := hN (a₁ • m) (a₁ • x) ha₁x
  exact ⟨a₂ * a₁, ⟨by rw [mul_smul]; exact L.smul_mem a₂ ha₁m, by rwa [mul_smul]⟩,
    by rwa [mul_smul]⟩

/-- A binary infimum of submodules is $K$-dense if and only if both factors are $K$-dense. -/
@[simp]
theorem Submodule.isRelDense_inf_iff {L N : Submodule A M} :
    Submodule.IsRelDense K (L ⊓ N) ↔ Submodule.IsRelDense K L ∧ Submodule.IsRelDense K N :=
  ⟨fun h ↦ ⟨h.mono inf_le_left, h.mono inf_le_right⟩, fun h ↦ h.1.inf h.2⟩

/-- The binary infimum of two dense submodules is dense. -/
theorem Submodule.IsDenseSubmodule.inf {L N : Submodule A M} (hL : Submodule.IsDenseSubmodule L)
    (hN : Submodule.IsDenseSubmodule N) : Submodule.IsDenseSubmodule (L ⊓ N) :=
  Submodule.IsRelDense.inf hL hN

/-- A binary infimum of submodules is dense if and only if both factors are dense. -/
@[simp]
theorem Submodule.isDenseSubmodule_inf_iff {L N : Submodule A M} :
    Submodule.IsDenseSubmodule (L ⊓ N) ↔
      Submodule.IsDenseSubmodule L ∧ Submodule.IsDenseSubmodule N :=
  Submodule.isRelDense_inf_iff

/-- Transitivity of dense submodules: for $L \le V \le M$, $L$ is dense in $M$ if and only if $L$
is dense in $V$ and $V$ is dense in $M$. -/
theorem Submodule.isDenseSubmodule_iff_of_le {L V : Submodule A M} (hLV : L ≤ V) :
    Submodule.IsDenseSubmodule L ↔
      Submodule.IsDenseSubmodule (L.comap V.subtype) ∧ Submodule.IsDenseSubmodule V := by
  refine ⟨fun hL ↦ ⟨?_, hL.mono hLV⟩, fun ⟨hLV_den, hV⟩ m x hx ↦ ?_⟩
  · exact (Submodule.IsRelDense.comap hL V.subtype).of_injective_right V.injective_subtype
  · obtain ⟨a₁, ha₁m, ha₁x⟩ := hV m x hx
    obtain ⟨a₂, ha₂xV, ha₂x0⟩ := hV (a₁ • x) (a₁ • x) ha₁x
    have hmV : (a₂ * a₁) • m ∈ V := by rw [mul_smul]; exact V.smul_mem a₂ ha₁m
    have hxV : (a₂ * a₁) • x ∈ V := by rwa [mul_smul]
    have hx0 : (⟨(a₂ * a₁) • x, hxV⟩ : V) ≠ 0 := fun h0 ↦
      ha₂x0 (by rw [← mul_smul]; exact congrArg Subtype.val h0)
    obtain ⟨a₃, ha₃m, ha₃x⟩ := hLV_den ⟨(a₂ * a₁) • m, hmV⟩ ⟨(a₂ * a₁) • x, hxV⟩ hx0
    exact ⟨a₃ * (a₂ * a₁), by rwa [mul_smul],
      fun h0 ↦ ha₃x (Subtype.ext (by simpa [mul_smul] using h0))⟩

end RelDenseSemiring

/-! ### Direct Sums and Homological Characterizations of Relative Density -/

section RelDenseDirectSum

variable {ι : Type*} {A M K : Type*} [Semiring A]
  [AddCommMonoid M] [Module A M] [AddCommMonoid K] [Module A K]

/-- Relative density against `Π₀ i, P i` holds iff it holds against every summand `P i`. -/
theorem Submodule.isRelDense_dfinsupp_iff {P : ι → Type*} [∀ i, AddCommMonoid (P i)]
    [∀ i, Module A (P i)] {N : Submodule A M} :
    Submodule.IsRelDense (Π₀ i, P i) N ↔ ∀ i, Submodule.IsRelDense (P i) N := by
  classical
  refine ⟨fun h i ↦ h.of_injective_right (g := DFinsupp.lsingle i) DFinsupp.single_injective,
    fun h m x hx ↦ ?_⟩
  obtain ⟨i, hxi⟩ := DFinsupp.ne_iff.mp hx
  obtain ⟨a, ham, haxi⟩ := h i m (x i) hxi
  exact ⟨a, ham, fun h0 ↦ haxi (by simpa using DFunLike.congr_fun h0 i)⟩

/-- Coordinatewise direct-sum submodule $\bigoplus_{i \in \iota} N_i$ inside `Π₀ i, M i`. -/
@[expose]
def Submodule.dfinsuppSubmodule {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] (N : ∀ i : ι, Submodule A (M i)) : Submodule A (Π₀ i, M i) where
  carrier := {x | ∀ i, x i ∈ N i}
  zero_mem' i := (N i).zero_mem
  add_mem' hx hy i := (N i).add_mem (hx i) (hy i)
  smul_mem' a _ hx i := (N i).smul_mem a (hx i)

/-- Underlying carrier characterization of `Submodule.dfinsuppSubmodule`. -/
theorem Submodule.dfinsuppSubmodule_def {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] (N : ∀ i : ι, Submodule A (M i)) :
    (Submodule.dfinsuppSubmodule N : Set (Π₀ i, M i)) = {x | ∀ i, x i ∈ N i} := rfl

@[grind =]
theorem Submodule.mem_dfinsuppSubmodule_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] {N : ∀ i : ι, Submodule A (M i)} {x : Π₀ i, M i} :
    x ∈ Submodule.dfinsuppSubmodule N ↔ ∀ i, x i ∈ N i := Iff.rfl

/-- `Submodule.dfinsuppSubmodule N` is $K$-dense in `Π₀ i, M i` iff each `N i` is $K$-dense in
`M i`. -/
theorem Submodule.dfinsuppSubmodule_isRelDense_iff {M : ι → Type*} [∀ i, AddCommMonoid (M i)]
    [∀ i, Module A (M i)] (N : ∀ i : ι, Submodule A (M i)) :
    Submodule.IsRelDense K (Submodule.dfinsuppSubmodule N) ↔
      ∀ i, Submodule.IsRelDense K (N i) := by
  classical
  refine ⟨fun h i ↦ ?_, fun h ↦ ?_⟩
  · have hcomap : (Submodule.dfinsuppSubmodule N).comap (DFinsupp.lsingle i) = N i := by
      ext m
      simp only [Submodule.mem_comap, DFinsupp.lsingle_apply, Submodule.mem_dfinsuppSubmodule_iff]
      refine ⟨fun hm ↦ by simpa using hm i, fun hm j ↦ ?_⟩
      by_cases hij : j = i
      · subst hij; simpa using hm
      · simp [Ne.symm hij]
    exact hcomap ▸ h.comap (DFinsupp.lsingle i)
  · have key : ∀ (s : Finset ι) (m : Π₀ i, M i), (∀ i ∉ s, m i ∈ N i) →
        ∀ x : K, x ≠ 0 → ∃ a : A, a • m ∈ Submodule.dfinsuppSubmodule N ∧ a • x ≠ 0 := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        exact fun m hm x hx ↦
          ⟨1, fun i ↦ by simpa using hm i (Finset.notMem_empty i),
            by rwa [one_smul]⟩
      | insert i₀ s _ ih =>
        intro m hm x hx
        obtain ⟨a₁, ha₁m, ha₁x⟩ := h i₀ (m i₀) x hx
        have hm' : ∀ i ∉ s, (a₁ • m) i ∈ N i := fun i his ↦ by
          by_cases hii₀ : i = i₀
          · subst hii₀; simpa using ha₁m
          · exact (N i).smul_mem a₁
              (hm i fun hmem ↦ his ((Finset.mem_insert.mp hmem).resolve_left hii₀))
        obtain ⟨a₂, ha₂m, ha₂x⟩ := ih (a₁ • m) hm' (a₁ • x) ha₁x
        exact ⟨a₂ * a₁, by rwa [mul_smul], by rwa [mul_smul]⟩
    exact fun m x hx ↦
      key m.support m (fun i hi ↦ by simp [DFinsupp.notMem_support_iff.mp hi]) x hx

/-- `Submodule.dfinsuppSubmodule N` is dense in `Π₀ i, M i` iff `N i` is `(M j)`-dense in `M i`
for all `i, j : ι`. -/
theorem Submodule.isDenseSubmodule_dfinsuppSubmodule_iff {M : ι → Type*}
    [∀ i, AddCommMonoid (M i)] [∀ i, Module A (M i)] (N : ∀ i : ι, Submodule A (M i)) :
    Submodule.IsDenseSubmodule (Submodule.dfinsuppSubmodule N) ↔
      ∀ i j, Submodule.IsRelDense (M j) (N i) := by
  rw [Submodule.isDenseSubmodule_def, Submodule.isRelDense_dfinsupp_iff]
  exact ⟨fun h i j ↦ (Submodule.dfinsuppSubmodule_isRelDense_iff N).mp (h j) i,
    fun h j ↦ (Submodule.dfinsuppSubmodule_isRelDense_iff N).mpr fun i ↦ h i j⟩

end RelDenseDirectSum

section RelDenseHomological

variable {A : Type u} {M : Type v} {K : Type w} {E : Type w'}
  [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K]
  [AddCommGroup E] [Module A E]

private theorem subsingleton_quotient_hom_iff_forall_ker_eq_zero (N : Submodule A M) :
    Subsingleton ((M ⧸ N) →ₗ[A] E) ↔ ∀ φ : M →ₗ[A] E, N ≤ LinearMap.ker φ → φ = 0 := by
  rw [subsingleton_iff_forall_eq 0]
  refine ⟨fun h φ hφ ↦ ?_, fun h ψ ↦ ?_⟩
  · have hlift : N.liftQ φ hφ = 0 := h (N.liftQ φ hφ)
    ext m
    simpa using LinearMap.congr_fun hlift (N.mkQ m)
  · have hcomp : ψ ∘ₗ N.mkQ = 0 := h (ψ ∘ₗ N.mkQ) fun n hn ↦ by
      simp [(Submodule.Quotient.mk_eq_zero N).mpr hn]
    ext m
    simpa using LinearMap.congr_fun hcomp m

/-- Intrinsic subquotient characterization of `Submodule.IsRelDense`: $N \le M$ is $K$-dense if and
only if $\mathrm{Hom}_A(P/N, K) = \{0\}$ for every intermediate submodule $N \le P \le M$. -/
theorem Submodule.isRelDense_iff_forall_subsingleton_quotient_hom {N : Submodule A M} :
    Submodule.IsRelDense K N ↔
      ∀ P : Submodule A M, N ≤ P → Subsingleton ((P ⧸ N.comap P.subtype) →ₗ[A] K) := by
  refine ⟨fun hN P _ ↦ subsingleton_iff_forall_eq 0 |>.mpr fun ψ ↦ ?_, fun H m x hx ↦ ?_⟩
  · ext p
    by_contra hψ
    obtain ⟨a, hap, hax⟩ := hN p.val (ψ ((N.comap P.subtype).mkQ p)) hψ
    have hzero : (N.comap P.subtype).mkQ (a • p) = 0 :=
      (Submodule.Quotient.mk_eq_zero _).mpr hap
    exact hax (by rw [← map_smul, ← map_smul, hzero, map_zero])
  · by_contra! h
    let P : Submodule A M := N ⊔ Submodule.span A {m}
    let N' : Submodule A P := N.comap P.subtype
    let I : Ideal A := N.comap (LinearMap.toSpanSingleton A M m)
    let μ : A →ₗ[A] P ⧸ N' :=
      N'.mkQ ∘ₗ
        ((LinearMap.toSpanSingleton A M m).codRestrict P fun a ↦
          Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨a, rfl⟩))
    let α : (A ⧸ I) →ₗ[A] P ⧸ N' :=
      I.liftQ μ fun a ha ↦ LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N').mpr ha)
    have hα_bij : Function.Bijective α := by
      refine ⟨fun q₁ q₂ hq ↦ ?_, fun q ↦ ?_⟩
      · obtain ⟨a₁, rfl⟩ := I.mkQ_surjective q₁
        obtain ⟨a₂, rfl⟩ := I.mkQ_surjective q₂
        have hsub : α (I.mkQ (a₁ - a₂)) = 0 := by rw [map_sub, map_sub, hq, sub_self]
        exact (Submodule.Quotient.eq I).mpr ((Submodule.Quotient.mk_eq_zero N').mp hsub)
      · obtain ⟨⟨p, hp⟩, rfl⟩ := N'.mkQ_surjective q
        obtain ⟨n, hn, y, hy, rfl⟩ := Submodule.mem_sup.mp hp
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hy
        refine ⟨I.mkQ a, ?_⟩
        change N'.mkQ ⟨a • m, _⟩ = N'.mkQ ⟨n + a • m, hp⟩
        symm
        rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
        change (⟨n + a • m, hp⟩ : P) - ⟨a • m, _⟩ ∈ N'
        simpa [N'] using hn
    let e : (A ⧸ I) ≃ₗ[A] P ⧸ N' := LinearEquiv.ofBijective α hα_bij
    let γ : (A ⧸ I) →ₗ[A] K :=
      I.liftQ (LinearMap.toSpanSingleton A K x) fun a ha ↦
        LinearMap.mem_ker.mpr (by simpa using h a ha)
    let ψ : (P ⧸ N') →ₗ[A] K := γ ∘ₗ (e.symm : (P ⧸ N') →ₗ[A] A ⧸ I)
    have hsub : Subsingleton ((P ⧸ N') →ₗ[A] K) := H P le_sup_left
    have hψ0 : ψ = 0 := Subsingleton.elim ψ 0
    have hmP : m ∈ P := Submodule.mem_sup_right (Submodule.mem_span_singleton_self m)
    have he1 : e (I.mkQ 1) = N'.mkQ ⟨m, hmP⟩ := by
      change N'.mkQ ⟨(1 : A) • m, _⟩ = N'.mkQ ⟨m, hmP⟩
      congr 1; ext; simp
    have hval : ψ (N'.mkQ ⟨m, hmP⟩) = x := by
      rw [← he1]
      simp [ψ, γ]
    exact hx (by rw [← hval, hψ0, LinearMap.zero_apply])

private theorem isRelDense_of_forall_ker_hom_eq_zero_aux {M' : Type*}
    [AddCommGroup M'] [Module A M'] {f : K →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f)
    {N : Submodule A M'} (hN : Submodule.IsRelDense K N) (φ : M' →ₗ[A] E)
    (hφ : N ≤ LinearMap.ker φ) : φ = 0 := by
  ext m
  by_contra hφm
  obtain ⟨r, ⟨k, hk⟩, hr0⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range (φ m) hφm
  have hk0 : k ≠ 0 := fun h0 ↦ hr0 (by rw [← hk, h0, map_zero])
  obtain ⟨a, harm, hak⟩ := hN (r • m) k hk0
  have hfak : f (a • k) ≠ 0 := fun h0 ↦ hak (hf.injective (by rw [h0, map_zero]))
  rw [map_smul, hk, ← map_smul, ← map_smul, LinearMap.mem_ker.mp (hφ harm)] at hfak
  exact hfak rfl

private theorem isRelDense_iff_forall_ker_hom_eq_zero_same_univ {M' : Type w'}
    [AddCommGroup M'] [Module A M'] {f : K →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f)
    {N : Submodule A M'} :
    Submodule.IsRelDense K N ↔ ∀ φ : M' →ₗ[A] E, N ≤ LinearMap.ker φ → φ = 0 := by
  refine ⟨isRelDense_of_forall_ker_hom_eq_zero_aux hf, fun H ↦ ?_⟩
  rw [Submodule.isRelDense_iff_forall_subsingleton_quotient_hom]
  intro P _
  rw [subsingleton_iff_forall_eq 0]
  intro ψ
  let ι : (P ⧸ N.comap P.subtype) →ₗ[A] M' ⧸ N :=
    (N.comap P.subtype).liftQ (N.mkQ ∘ₗ P.subtype) fun p hp ↦
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N).mpr hp)
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    obtain ⟨p₁, rfl⟩ := (N.comap P.subtype).mkQ_surjective q₁
    obtain ⟨p₂, rfl⟩ := (N.comap P.subtype).mkQ_surjective q₂
    exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.eq N).mp hq)
  obtain ⟨θ, hθ⟩ := hf.moduleInjective.out ι hι_inj (f ∘ₗ ψ)
  have hθ0 : θ ∘ₗ N.mkQ = 0 := H (θ ∘ₗ N.mkQ) fun n hn ↦ by
    simp [(Submodule.Quotient.mk_eq_zero N).mpr hn]
  ext p
  apply hf.injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  rw [← LinearMap.comp_apply f ψ, ← hθ ((N.comap P.subtype).mkQ p)]
  exact LinearMap.congr_fun hθ0 p.val

/-- Homological kernel characterization of `Submodule.IsRelDense` via an injective envelope
$f : K \hookrightarrow E$: $N \le M$ is $K$-dense if and only if every $A$-linear map
$\varphi : M \to E$ vanishing on $N$ is zero. -/
theorem Submodule.isRelDense_iff_forall_ker_hom_eq_zero_of_isInjectiveEnvelope [Small.{w'} A]
    {f : K →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) {N : Submodule A M} :
    Submodule.IsRelDense K N ↔ ∀ φ : M →ₗ[A] E, N ≤ LinearMap.ker φ → φ = 0 := by
  refine ⟨isRelDense_of_forall_ker_hom_eq_zero_aux hf, fun H ↦ ?_⟩
  rw [Submodule.isRelDense_iff_forall_subsingleton_quotient_hom]
  intro P _
  rw [subsingleton_iff_forall_eq 0]
  intro ψ
  have hEinj : Module.Injective A E := hf.moduleInjective
  let ι : (P ⧸ N.comap P.subtype) →ₗ[A] M ⧸ N :=
    (N.comap P.subtype).liftQ (N.mkQ ∘ₗ P.subtype) fun p hp ↦
      LinearMap.mem_ker.mpr ((Submodule.Quotient.mk_eq_zero N).mpr hp)
  have hι_inj : Function.Injective ι := fun q₁ q₂ hq ↦ by
    obtain ⟨p₁, rfl⟩ := (N.comap P.subtype).mkQ_surjective q₁
    obtain ⟨p₂, rfl⟩ := (N.comap P.subtype).mkQ_surjective q₂
    exact (Submodule.Quotient.eq _).mpr ((Submodule.Quotient.eq N).mp hq)
  obtain ⟨θ, hθ⟩ :=
    Module.Injective.extension_property A E (P ⧸ N.comap P.subtype) (M ⧸ N) ι hι_inj (f ∘ₗ ψ)
  have hθ0 : θ ∘ₗ N.mkQ = 0 := H (θ ∘ₗ N.mkQ) fun n hn ↦ by
    simp [(Submodule.Quotient.mk_eq_zero N).mpr hn]
  ext p
  apply hf.injective
  simp only [LinearMap.comp_apply, LinearMap.zero_apply, map_zero]
  rw [← LinearMap.comp_apply f ψ, ← LinearMap.congr_fun hθ ((N.comap P.subtype).mkQ p)]
  exact LinearMap.congr_fun hθ0 p.val

/-- Homological quotient characterization of `Submodule.IsRelDense` via an injective envelope
$f : K \hookrightarrow E$. -/
theorem Submodule.isRelDense_iff_subsingleton_quotient_hom_of_isInjectiveEnvelope [Small.{w'} A]
    {f : K →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) {N : Submodule A M} :
    Submodule.IsRelDense K N ↔ Subsingleton ((M ⧸ N) →ₗ[A] E) :=
  (Submodule.isRelDense_iff_forall_ker_hom_eq_zero_of_isInjectiveEnvelope hf).trans
    (subsingleton_quotient_hom_iff_forall_ker_eq_zero N).symm

/-- Homological quotient characterization of `Submodule.IsRelDense` via
`Module.InjectiveHull A K`. -/
theorem Submodule.isRelDense_iff_subsingleton_quotient_hom [Small.{w} A] {N : Submodule A M} :
    Submodule.IsRelDense K N ↔ Subsingleton ((M ⧸ N) →ₗ[A] Module.InjectiveHull A K) :=
  Submodule.isRelDense_iff_subsingleton_quotient_hom_of_isInjectiveEnvelope
    (Module.isInjectiveEnvelope_injectiveHullEmbed A K)

/-- Homological kernel characterization of `Submodule.IsRelDense` via
`Module.InjectiveHull A K`. -/
theorem Submodule.isRelDense_iff_forall_ker_hom_eq_zero [Small.{w} A] {N : Submodule A M} :
    Submodule.IsRelDense K N ↔
      ∀ φ : M →ₗ[A] Module.InjectiveHull A K, N ≤ LinearMap.ker φ → φ = 0 :=
  Submodule.isRelDense_iff_forall_ker_hom_eq_zero_of_isInjectiveEnvelope
    (Module.isInjectiveEnvelope_injectiveHullEmbed A K)

/-- Intrinsic subquotient characterization of `Submodule.IsDenseSubmodule`. -/
theorem Submodule.isDenseSubmodule_iff_forall_subsingleton_quotient_hom {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔
      ∀ P : Submodule A M, N ≤ P → Subsingleton ((P ⧸ N.comap P.subtype) →ₗ[A] M) :=
  Submodule.isRelDense_iff_forall_subsingleton_quotient_hom

/-- Homological quotient characterization of `Submodule.IsDenseSubmodule` via an injective
envelope. -/
theorem Submodule.isDenseSubmodule_iff_subsingleton_quotient_hom_of_isInjectiveEnvelope
    [Small.{w'} A] {f : M →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔ Subsingleton ((M ⧸ N) →ₗ[A] E) :=
  Submodule.isRelDense_iff_subsingleton_quotient_hom_of_isInjectiveEnvelope hf

/-- Homological kernel characterization of `Submodule.IsDenseSubmodule` via an injective
envelope. -/
theorem Submodule.isDenseSubmodule_iff_forall_ker_hom_eq_zero_of_isInjectiveEnvelope
    [Small.{w'} A] {f : M →ₗ[A] E} (hf : TauCeti.IsInjectiveEnvelope f) {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔ ∀ φ : M →ₗ[A] E, N ≤ LinearMap.ker φ → φ = 0 :=
  Submodule.isRelDense_iff_forall_ker_hom_eq_zero_of_isInjectiveEnvelope hf

/-- Homological quotient characterization of `Submodule.IsDenseSubmodule` via
`Module.InjectiveHull A M`. -/
theorem Submodule.isDenseSubmodule_iff_subsingleton_quotient_hom [Small.{v} A]
    {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔ Subsingleton ((M ⧸ N) →ₗ[A] Module.InjectiveHull A M) :=
  Submodule.isRelDense_iff_subsingleton_quotient_hom

/-- Homological kernel characterization of `Submodule.IsDenseSubmodule` via
`Module.InjectiveHull A M`. -/
theorem Submodule.isDenseSubmodule_iff_forall_ker_hom_eq_zero [Small.{v} A]
    {N : Submodule A M} :
    Submodule.IsDenseSubmodule N ↔
      ∀ φ : M →ₗ[A] Module.InjectiveHull A M, N ≤ LinearMap.ker φ → φ = 0 :=
  Submodule.isRelDense_iff_forall_ker_hom_eq_zero

end RelDenseHomological

/-! ### 3. Rational Hull and Rationally Complete Modules -/

section EnvelopeParametricRationalHull

variable {A : Type u} {M : Type v} {E : Type w}
  [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup E] [Module A E]

/-- The **rational hull submodule** $\widetilde{E}_f(M) \le E$ associated to $f : M \to E$,
consisting of all $x \in E$ annihilated by every $\vartheta \in \mathrm{End}_A(E)$ vanishing on
$\mathrm{im}(f)$. -/
@[expose]
def LinearMap.rationalHullSubmodule (f : M →ₗ[A] E) : Submodule A E where
  carrier := {x : E | ∀ ϑ : Module.End A E, LinearMap.range f ≤ LinearMap.ker ϑ → ϑ x = 0}
  zero_mem' ϑ _ := map_zero ϑ
  add_mem' hx hy ϑ hϑ := by rw [map_add, hx ϑ hϑ, hy ϑ hϑ, add_zero]
  smul_mem' a _ hx ϑ hϑ := by rw [map_smul, hx ϑ hϑ, smul_zero]

/-- Underlying carrier characterization of `LinearMap.rationalHullSubmodule`. -/
theorem LinearMap.rationalHullSubmodule_def (f : M →ₗ[A] E) :
    (LinearMap.rationalHullSubmodule f : Set E) =
      {x : E | ∀ ϑ : Module.End A E, LinearMap.range f ≤ LinearMap.ker ϑ → ϑ x = 0} := rfl

@[grind =]
theorem LinearMap.mem_rationalHullSubmodule_iff {f : M →ₗ[A] E} {x : E} :
    x ∈ LinearMap.rationalHullSubmodule f ↔
      ∀ ϑ : Module.End A E, LinearMap.range f ≤ LinearMap.ker ϑ → ϑ x = 0 := Iff.rfl

/-- The range of $f$ is contained in `LinearMap.rationalHullSubmodule f`. -/
theorem LinearMap.range_le_rationalHullSubmodule (f : M →ₗ[A] E) :
    LinearMap.range f ≤ LinearMap.rationalHullSubmodule f :=
  fun _ hm _ hϑ ↦ hϑ hm

@[simp]
theorem LinearMap.apply_mem_rationalHullSubmodule (f : M →ₗ[A] E) (m : M) :
    f m ∈ LinearMap.rationalHullSubmodule f :=
  LinearMap.range_le_rationalHullSubmodule f ⟨m, rfl⟩

/-- Fixed-point characterization of `LinearMap.rationalHullSubmodule` (Lambek). -/
theorem LinearMap.mem_rationalHullSubmodule_iff_forall_comp_eq {f : M →ₗ[A] E} {x : E} :
    x ∈ LinearMap.rationalHullSubmodule f ↔ ∀ ϑ : Module.End A E, ϑ ∘ₗ f = f → ϑ x = x := by
  refine ⟨fun hx ϑ hϑ ↦ ?_, fun H δ hδ ↦ ?_⟩
  · have hker : LinearMap.range f ≤ LinearMap.ker (ϑ - LinearMap.id) := by
      rintro _ ⟨m, rfl⟩
      rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.id_apply,
        ← LinearMap.comp_apply, hϑ, sub_self]
    exact sub_eq_zero.mp (hx (ϑ - LinearMap.id) hker)
  · have hcomp : (LinearMap.id + δ) ∘ₗ f = f := by
      ext m
      simpa using LinearMap.mem_ker.mp (hδ ⟨m, rfl⟩)
    simpa using H (LinearMap.id + δ) hcomp

/-- Idempotence of the rational hull submodule inside $E$. -/
@[simp]
theorem LinearMap.rationalHullSubmodule_subtype_rationalHullSubmodule (f : M →ₗ[A] E) :
    LinearMap.rationalHullSubmodule (LinearMap.rationalHullSubmodule f).subtype =
      LinearMap.rationalHullSubmodule f := by
  apply le_antisymm
  · intro x hx ϑ hϑ
    apply hx ϑ
    intro y hy
    rcases hy with ⟨z, rfl⟩
    exact z.property ϑ hϑ
  · intro x hx
    exact LinearMap.apply_mem_rationalHullSubmodule
      (LinearMap.rationalHullSubmodule f).subtype ⟨x, hx⟩

/-- Maximal dense extension characterization of `LinearMap.rationalHullSubmodule f` for an
injective envelope `f : M →ₗ[A] E`. -/
theorem LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) {V : Submodule A E} (hV : LinearMap.range f ≤ V) :
    Submodule.IsDenseSubmodule ((LinearMap.range f).comap V.subtype) ↔
      V ≤ LinearMap.rationalHullSubmodule f := by
  have hEinj : Module.Injective A E := hf.moduleInjective
  have hVenv : TauCeti.IsInjectiveEnvelope V.subtype :=
    TauCeti.isInjectiveEnvelope_subtype_iff.mpr (hf.isEssential_range.mono hV)
  rw [Submodule.isDenseSubmodule_def, isRelDense_iff_forall_ker_hom_eq_zero_same_univ hVenv]
  refine ⟨fun H x hxV ϑ hϑ ↦ ?_, fun hVle φ hφ ↦ ?_⟩
  · have hzero : ϑ ∘ₗ V.subtype = 0 := H (ϑ ∘ₗ V.subtype) fun v hv ↦ hϑ hv
    exact LinearMap.congr_fun hzero ⟨x, hxV⟩
  · obtain ⟨ϑ, hϑ⟩ := hEinj.out V.subtype V.injective_subtype φ
    have hker : LinearMap.range f ≤ LinearMap.ker ϑ := fun y hy ↦ by
      have hyeq : ϑ y = φ ⟨y, hV hy⟩ := hϑ ⟨y, hV hy⟩
      rw [LinearMap.mem_ker, hyeq]
      exact hφ hy
    ext v
    rw [LinearMap.zero_apply, ← hϑ v]
    exact hVle v.property ϑ hker

/-- Residual characterization of `LinearMap.rationalHullSubmodule f` for an injective envelope
`f : M →ₗ[A] E`. -/
theorem LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) {x : E} :
    x ∈ LinearMap.rationalHullSubmodule f ↔
      ∀ y : E, y ≠ 0 → ∃ a : A, a • x ∈ LinearMap.range f ∧ a • y ≠ 0 := by
  refine ⟨fun hx y hy ↦ ?_, fun H ϑ hϑ ↦ ?_⟩
  · let V : Submodule A E := LinearMap.range f ⊔ Submodule.span A {x}
    have hV : LinearMap.range f ≤ V := le_sup_left
    have hVle : V ≤ LinearMap.rationalHullSubmodule f :=
      sup_le (LinearMap.range_le_rationalHullSubmodule f) fun _ hz ↦ by
        obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hz
        exact (LinearMap.rationalHullSubmodule f).smul_mem a hx
    obtain ⟨b, ⟨m, hm⟩, hby0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range y hy
    have hden := (LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule hf hV).mpr hVle
    have hbxV : b • x ∈ V :=
      Submodule.mem_sup_right (Submodule.mem_span_singleton.mpr ⟨b, rfl⟩)
    have hbyV : b • y ∈ V := hV ⟨m, hm⟩
    have hbyV0 : (⟨b • y, hbyV⟩ : V) ≠ 0 := fun h0 ↦ hby0 (congrArg Subtype.val h0)
    obtain ⟨a, habx, haby⟩ := hden ⟨b • x, hbxV⟩ ⟨b • y, hbyV⟩ hbyV0
    exact ⟨a * b, by rwa [mul_smul],
      fun h0 ↦ haby (Subtype.ext (by simpa [mul_smul] using h0))⟩
  · by_contra hϑx
    obtain ⟨a, hax, haϑx⟩ := H (ϑ x) hϑx
    exact haϑx (by rw [← map_smul, LinearMap.mem_ker.mp (hϑ hax)])

/-- Relative-density characterization of `LinearMap.rationalHullSubmodule f` (Storrer) for an
injective envelope `f : M →ₗ[A] E`. -/
theorem LinearMap.mem_rationalHullSubmodule_iff_isRelDense_comap {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) {x : E} :
    x ∈ LinearMap.rationalHullSubmodule f ↔
      Submodule.IsRelDense M ((LinearMap.range f).comap (LinearMap.toSpanSingleton A E x)) := by
  rw [LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul hf, Submodule.isRelDense_iff]
  refine ⟨fun H r m hm ↦ ?_, fun H y hy ↦ ?_⟩
  · have hx' : r • x ∈ LinearMap.rationalHullSubmodule f :=
      (LinearMap.rationalHullSubmodule f).smul_mem r
        ((LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul hf).mpr H)
    have hfm : f m ≠ 0 := fun h0 ↦ hm (hf.injective (by rw [h0, map_zero]))
    obtain ⟨a, harx, hafm⟩ :=
      (LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul hf).mp hx' (f m) hfm
    exact ⟨a, by simpa [mul_smul] using harx,
      fun ham0 ↦ hafm (by rw [← map_smul, ham0, map_zero])⟩
  · obtain ⟨b, ⟨m, hm⟩, hby0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hf.isEssential_range y hy
    have hm0 : m ≠ 0 := fun h0 ↦ hby0 (by rw [← hm, h0, map_zero])
    obtain ⟨a, habx, ham0⟩ := H b m hm0
    refine ⟨a * b, by simpa [mul_smul] using habx, ?_⟩
    rw [mul_smul, ← hm, ← map_smul]
    exact fun h0 ↦ ham0 (hf.injective (by rw [h0, map_zero]))

/-- For any nonsingular module $M$ and injective envelope `f : M →ₗ[A] E`, the rational hull
submodule coincides with `⊤`. -/
theorem LinearMap.rationalHullSubmodule_eq_top_of_isNonsingular {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) (hM : Module.IsNonsingular A M) :
    LinearMap.rationalHullSubmodule f = ⊤ := by
  have hE : Module.IsNonsingular A E := hf.isNonsingular_iff.mp hM
  rw [eq_top_iff]
  intro x _ ϑ hϑ
  have hess := hf.isEssential_range.comap (LinearMap.toSpanSingleton A E x)
  have hle : (LinearMap.range f).comap (LinearMap.toSpanSingleton A E x) ≤
      Ideal.torsionOf A E (ϑ x) := fun a ha ↦ by
    rw [Ideal.mem_torsionOf_iff, ← map_smul]; exact hϑ ha
  exact Module.isNonsingular_iff_forall_ne_zero.mp hE (ϑ x) (hess.mono hle)

end EnvelopeParametricRationalHull

/-! ### Canonical Rational Hull -/

section CanonicalRationalHull

variable (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M] [Small.{v} A]

/-- The **canonical rational hull submodule** $\widetilde{E}(M) \le E(M)$ inside
`Module.InjectiveHull A M`. -/
@[expose]
noncomputable def Module.rationalHullSubmodule : Submodule A (Module.InjectiveHull A M) :=
  LinearMap.rationalHullSubmodule (Module.injectiveHullEmbed A M)

/-- Definitional unfolding of `Module.rationalHullSubmodule`. -/
theorem Module.rationalHullSubmodule_def :
    Module.rationalHullSubmodule A M =
      LinearMap.rationalHullSubmodule (Module.injectiveHullEmbed A M) := rfl

variable {A M} in
@[grind =]
theorem Module.mem_rationalHullSubmodule_iff {x : Module.InjectiveHull A M} :
    x ∈ Module.rationalHullSubmodule A M ↔
      ∀ ϑ : Module.End A (Module.InjectiveHull A M),
        LinearMap.range (Module.injectiveHullEmbed A M) ≤ LinearMap.ker ϑ → ϑ x = 0 := Iff.rfl

/-- The **rational hull** $\widetilde{E}(M)$ of a left $A$-module $M$. -/
@[expose]
noncomputable def Module.RationalHull : Type v :=
  ↥(Module.rationalHullSubmodule A M)

/-- Additive commutative group structure on `Module.RationalHull A M`. -/
noncomputable instance Module.RationalHull.instAddCommGroup :
    AddCommGroup (Module.RationalHull A M) :=
  (Module.rationalHullSubmodule A M).addCommGroup

/-- Left $A$-module structure on `Module.RationalHull A M`. -/
noncomputable instance Module.RationalHull.instModule :
    Module A (Module.RationalHull A M) :=
  (Module.rationalHullSubmodule A M).module

/-- Canonical $A$-linear ambient inclusion $\widetilde{E}(M) \hookrightarrow E(M)$. -/
@[expose]
noncomputable def Module.rationalHullToInjectiveHull :
    Module.RationalHull A M →ₗ[A] Module.InjectiveHull A M :=
  (Module.rationalHullSubmodule A M).subtype

/-- `Module.rationalHullToInjectiveHull A M` is injective. -/
theorem Module.rationalHullToInjectiveHull_injective :
    Function.Injective (Module.rationalHullToInjectiveHull A M) :=
  Subtype.val_injective

/-- Canonical dense $A$-linear embedding $j_M : M \hookrightarrow \widetilde{E}(M)$. -/
@[expose]
noncomputable def Module.rationalHullEmbed : M →ₗ[A] Module.RationalHull A M :=
  (Module.injectiveHullEmbed A M).codRestrict (Module.rationalHullSubmodule A M)
    (LinearMap.apply_mem_rationalHullSubmodule (Module.injectiveHullEmbed A M))

@[simp]
theorem Module.rationalHullToInjectiveHull_comp_rationalHullEmbed :
    Module.rationalHullToInjectiveHull A M ∘ₗ Module.rationalHullEmbed A M =
      Module.injectiveHullEmbed A M :=
  LinearMap.subtype_comp_codRestrict _ _ _

@[simp]
theorem Module.rationalHullToInjectiveHull_apply_rationalHullEmbed (m : M) :
    Module.rationalHullToInjectiveHull A M (Module.rationalHullEmbed A M m) =
      Module.injectiveHullEmbed A M m := rfl

/-- `Module.rationalHullEmbed A M` is injective. -/
theorem Module.rationalHullEmbed_injective :
    Function.Injective (Module.rationalHullEmbed A M) := fun _ _ h ↦
  Module.injectiveHullEmbed_injective A M (congrArg Subtype.val h)

/-- The image of `Module.rationalHullEmbed A M` is dense in `Module.RationalHull A M`. -/
theorem Module.isDenseSubmodule_range_rationalHullEmbed :
    Submodule.IsDenseSubmodule (LinearMap.range (Module.rationalHullEmbed A M)) := by
  have hrange : LinearMap.range (Module.rationalHullEmbed A M) =
      (LinearMap.range (Module.injectiveHullEmbed A M)).comap
        (Module.rationalHullSubmodule A M).subtype := LinearMap.range_codRestrict _ _ _
  rw [hrange]
  exact (LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)
    (LinearMap.range_le_rationalHullSubmodule (Module.injectiveHullEmbed A M))).mpr le_rfl

/-- The image of `Module.rationalHullEmbed A M` is essential in `Module.RationalHull A M`. -/
theorem Module.isEssential_range_rationalHullEmbed :
    TauCeti.IsEssential (LinearMap.range (Module.rationalHullEmbed A M)) :=
  (Module.isDenseSubmodule_range_rationalHullEmbed A M).isEssential

/-- `Module.rationalHullToInjectiveHull A M` is an injective envelope of
`Module.RationalHull A M`. -/
theorem Module.isInjectiveEnvelope_rationalHullToInjectiveHull :
    TauCeti.IsInjectiveEnvelope (Module.rationalHullToInjectiveHull A M) :=
  TauCeti.isInjectiveEnvelope_subtype_iff.mpr <|
    (Module.isEssential_range_injectiveHullEmbed A M).mono
      (LinearMap.range_le_rationalHullSubmodule (Module.injectiveHullEmbed A M))

variable {A M} in
/-- Fixed-point characterization of `Module.rationalHullSubmodule A M`. -/
theorem Module.mem_rationalHullSubmodule_iff_forall_comp_eq {x : Module.InjectiveHull A M} :
    x ∈ Module.rationalHullSubmodule A M ↔
      ∀ ϑ : Module.End A (Module.InjectiveHull A M),
        ϑ ∘ₗ Module.injectiveHullEmbed A M = Module.injectiveHullEmbed A M → ϑ x = x :=
  LinearMap.mem_rationalHullSubmodule_iff_forall_comp_eq

variable {A M} in
/-- Residual characterization of `Module.rationalHullSubmodule A M`. -/
theorem Module.mem_rationalHullSubmodule_iff_forall_exists_smul {x : Module.InjectiveHull A M} :
    x ∈ Module.rationalHullSubmodule A M ↔
      ∀ y : Module.InjectiveHull A M, y ≠ 0 →
        ∃ a : A, a • x ∈ LinearMap.range (Module.injectiveHullEmbed A M) ∧ a • y ≠ 0 :=
  LinearMap.mem_rationalHullSubmodule_iff_forall_exists_smul
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)

variable {A M} in
/-- Relative-density characterization of `Module.rationalHullSubmodule A M`. -/
theorem Module.mem_rationalHullSubmodule_iff_isRelDense_comap {x : Module.InjectiveHull A M} :
    x ∈ Module.rationalHullSubmodule A M ↔
      Submodule.IsRelDense M ((LinearMap.range (Module.injectiveHullEmbed A M)).comap
        (LinearMap.toSpanSingleton A (Module.InjectiveHull A M) x)) :=
  LinearMap.mem_rationalHullSubmodule_iff_isRelDense_comap
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)

variable {A M} in
/-- Maximal dense extension characterization of `Module.rationalHullSubmodule A M`. -/
theorem Module.isDenseSubmodule_comap_iff_le_rationalHullSubmodule
    {V : Submodule A (Module.InjectiveHull A M)}
    (hV : LinearMap.range (Module.injectiveHullEmbed A M) ≤ V) :
    Submodule.IsDenseSubmodule ((LinearMap.range (Module.injectiveHullEmbed A M)).comap V.subtype) ↔
      V ≤ Module.rationalHullSubmodule A M :=
  LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M) hV

variable {A M} in
/-- When $M$ is nonsingular, `Module.rationalHullSubmodule A M` equals `⊤`. -/
theorem Module.rationalHullSubmodule_eq_top_of_isNonsingular (hM : Module.IsNonsingular A M) :
    Module.rationalHullSubmodule A M = ⊤ :=
  LinearMap.rationalHullSubmodule_eq_top_of_isNonsingular
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M) hM

variable {A M} in
/-- Canonical $A$-linear equivalence $\widetilde{E}(M) \simeq_A E(M)$ when $M$ is nonsingular. -/
@[expose]
noncomputable def Module.rationalHullEquivInjectiveHullOfIsNonsingular
    (hM : Module.IsNonsingular A M) :
    Module.RationalHull A M ≃ₗ[A] Module.InjectiveHull A M :=
  LinearEquiv.ofTop (Module.rationalHullSubmodule A M)
    (Module.rationalHullSubmodule_eq_top_of_isNonsingular hM)

variable {A M} in
@[simp]
theorem Module.rationalHullEquivInjectiveHullOfIsNonsingular_apply
    (hM : Module.IsNonsingular A M) (x : Module.RationalHull A M) :
    Module.rationalHullEquivInjectiveHullOfIsNonsingular hM x =
      Module.rationalHullToInjectiveHull A M x := rfl

variable {A M} in
@[simp]
theorem Module.rationalHullEquivInjectiveHullOfIsNonsingular_apply_rationalHullEmbed
    (hM : Module.IsNonsingular A M) (m : M) :
    Module.rationalHullEquivInjectiveHullOfIsNonsingular hM (Module.rationalHullEmbed A M m) =
      Module.injectiveHullEmbed A M m := rfl

end CanonicalRationalHull

/-! ### Rationally Complete Modules -/

section RationallyComplete

variable (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M]

/-- A left $A$-module $M$ is **rationally complete** (`Module.IsRationallyComplete A M`) if every
injective $A$-linear map $g : M \to F$ (in the universe of $M$) with dense range is surjective. -/
class Module.IsRationallyComplete : Prop where
  /-- Every injective $A$-linear map out of $M$ with dense range is surjective. -/
  surjective_of_isDenseSubmodule_range :
    ∀ {F : Type v} [AddCommGroup F] [Module A F] (g : M →ₗ[A] F),
      Function.Injective g → Submodule.IsDenseSubmodule (LinearMap.range g) → Function.Surjective g

/-- Propositional unfolding of `Module.IsRationallyComplete`. -/
theorem Module.isRationallyComplete_def :
    Module.IsRationallyComplete A M =
      (∀ {F : Type v} [AddCommGroup F] [Module A F] (g : M →ₗ[A] F),
        Function.Injective g → Submodule.IsDenseSubmodule (LinearMap.range g) →
          Function.Surjective g) :=
  propext ⟨fun h ↦ h.surjective_of_isDenseSubmodule_range, fun h ↦ ⟨h⟩⟩

@[grind =]
theorem Module.isRationallyComplete_iff :
    Module.IsRationallyComplete A M ↔
      ∀ {F : Type v} [AddCommGroup F] [Module A F] (g : M →ₗ[A] F),
        Function.Injective g → Submodule.IsDenseSubmodule (LinearMap.range g) →
          Function.Surjective g :=
  ⟨fun h ↦ h.surjective_of_isDenseSubmodule_range, fun h ↦ ⟨h⟩⟩

variable {A M} in
/-- $A$-linear equivalences preserve and reflect `Module.IsRationallyComplete`. -/
theorem LinearEquiv.isRationallyComplete_iff {N : Type v} [AddCommGroup N] [Module A N]
    (e : M ≃ₗ[A] N) : Module.IsRationallyComplete A M ↔ Module.IsRationallyComplete A N := by
  have transfer : ∀ {X Y : Type v} [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y],
      (X ≃ₗ[A] Y) → Module.IsRationallyComplete A X → Module.IsRationallyComplete A Y := by
    intro X Y _ _ _ _ eXY hX
    refine ⟨fun {F} _ _ g hg hden y ↦ ?_⟩
    have hrange : LinearMap.range (g ∘ₗ (eXY : X →ₗ[A] Y)) = LinearMap.range g :=
      LinearMap.range_comp_of_range_eq_top g (LinearEquiv.range eXY)
    obtain ⟨x, hx⟩ := hX.surjective_of_isDenseSubmodule_range (g ∘ₗ (eXY : X →ₗ[A] Y))
      (hg.comp eXY.injective) (hrange ▸ hden) y
    exact ⟨eXY x, hx⟩
  exact ⟨transfer e, transfer e.symm⟩

/-- Every injective left $A$-module is rationally complete. -/
instance Module.Injective.instIsRationallyComplete [hM : Module.Injective A M] :
    Module.IsRationallyComplete A M where
  surjective_of_isDenseSubmodule_range {F} _ _ g hg hden := by
    obtain ⟨r, hr⟩ := hM.out g hg LinearMap.id
    have hcomp : r ∘ₗ g = LinearMap.id := LinearMap.ext hr
    have hrinj : Function.Injective r :=
      hden.isEssential.injective_of_injective_comp (by rw [hcomp]; exact Function.injective_id)
    exact fun y ↦ ⟨r y, hrinj (by simpa using hr (r y))⟩

variable {A M} in
/-- Given any same-universe injective envelope `f : M →ₗ[A] E`, $M$ is rationally complete iff
`LinearMap.rationalHullSubmodule f = LinearMap.range f`. -/
theorem Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range_of_isInjectiveEnvelope
    {E : Type v} [AddCommGroup E] [Module A E] {f : M →ₗ[A] E}
    (hf : TauCeti.IsInjectiveEnvelope f) :
    Module.IsRationallyComplete A M ↔ LinearMap.rationalHullSubmodule f = LinearMap.range f := by
  refine ⟨fun hM ↦ le_antisymm ?_ (LinearMap.range_le_rationalHullSubmodule f),
    fun heq ↦ ⟨fun {F} _ _ g hg hden ↦ ?_⟩⟩
  · let j : M →ₗ[A] LinearMap.rationalHullSubmodule f :=
      f.codRestrict (LinearMap.rationalHullSubmodule f)
        (LinearMap.apply_mem_rationalHullSubmodule f)
    have hji : Function.Injective j := fun _ _ h ↦ hf.injective (congrArg Subtype.val h)
    have hjden : Submodule.IsDenseSubmodule (LinearMap.range j) := by
      rw [LinearMap.range_codRestrict]
      exact (LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule hf
        (LinearMap.range_le_rationalHullSubmodule f)).mpr le_rfl
    intro x hx
    obtain ⟨m, hm⟩ := hM.surjective_of_isDenseSubmodule_range j hji hjden ⟨x, hx⟩
    exact ⟨m, congrArg Subtype.val hm⟩
  · obtain ⟨h, hh⟩ := hf.moduleInjective.out g hg f
    have hcomp : h ∘ₗ g = f := LinearMap.ext hh
    have hhinj : Function.Injective h :=
      hden.isEssential.injective_of_injective_comp (by rw [hcomp]; exact hf.injective)
    let V : Submodule A E := LinearMap.range h
    have hV : LinearMap.range f ≤ V := by rintro _ ⟨m, rfl⟩; exact ⟨g m, hh m⟩
    let e : F ≃ₗ[A] V := LinearEquiv.ofInjective h hhinj
    have hmap : (LinearMap.range g).map (e : F →ₗ[A] V) = (LinearMap.range f).comap V.subtype := by
      ext v
      obtain ⟨y, rfl⟩ : ∃ y : F, e y = v := e.surjective v
      simp only [Submodule.mem_map, LinearEquiv.coe_toLinearMap, EmbeddingLike.apply_eq_iff_eq,
        exists_eq_right, Submodule.mem_comap, Submodule.coe_subtype, LinearMap.mem_range]
      exact ⟨fun ⟨m, hm⟩ ↦ ⟨m, hm ▸ (hh m).symm⟩,
        fun ⟨m, hm⟩ ↦ ⟨m, hhinj (by rw [hh m, hm]; rfl)⟩⟩
    have hVden : Submodule.IsDenseSubmodule ((LinearMap.range f).comap V.subtype) := by
      rw [← hmap, Submodule.isDenseSubmodule_map_equiv_iff e]; exact hden
    have hVle : V ≤ LinearMap.range f :=
      heq ▸ (LinearMap.isDenseSubmodule_comap_iff_le_rationalHullSubmodule hf hV).mp hVden
    intro y
    obtain ⟨m, hm⟩ := hVle ⟨y, rfl⟩
    exact ⟨m, hhinj (by rw [hh m, hm])⟩

/-- The canonical rational hull `Module.RationalHull A M` is always rationally complete. -/
instance Module.instIsRationallyCompleteRationalHull [Small.{v} A] :
    Module.IsRationallyComplete A (Module.RationalHull A M) :=
  (Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range_of_isInjectiveEnvelope
    (Module.isInjectiveEnvelope_rationalHullToInjectiveHull A M)).mpr
    (by
      change LinearMap.rationalHullSubmodule (Module.rationalHullSubmodule A M).subtype =
        LinearMap.range (Module.rationalHullSubmodule A M).subtype
      rw [Module.rationalHullSubmodule_def,
        LinearMap.rationalHullSubmodule_subtype_rationalHullSubmodule, Submodule.range_subtype])

variable {A M} in
/-- $M$ is rationally complete iff `Module.rationalHullSubmodule A M` equals the image of
`Module.injectiveHullEmbed A M`. -/
theorem Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range [Small.{v} A] :
    Module.IsRationallyComplete A M ↔
      Module.rationalHullSubmodule A M = LinearMap.range (Module.injectiveHullEmbed A M) :=
  Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range_of_isInjectiveEnvelope
    (Module.isInjectiveEnvelope_injectiveHullEmbed A M)

variable {A M} in
/-- $M$ is rationally complete iff `Module.rationalHullEmbed A M` is bijective. -/
theorem Module.isRationallyComplete_iff_bijective_rationalHullEmbed [Small.{v} A] :
    Module.IsRationallyComplete A M ↔ Function.Bijective (Module.rationalHullEmbed A M) := by
  rw [Module.isRationallyComplete_iff_rationalHullSubmodule_eq_range, Function.Bijective,
    and_iff_right (Module.rationalHullEmbed_injective A M)]
  refine ⟨fun h ⟨x, hx⟩ ↦ ?_, fun hsurj ↦ le_antisymm (fun x hx ↦ ?_)
    (LinearMap.range_le_rationalHullSubmodule (Module.injectiveHullEmbed A M))⟩
  · obtain ⟨m, hm⟩ := h ▸ hx; exact ⟨m, Subtype.ext hm⟩
  · obtain ⟨m, hm⟩ := hsurj ⟨x, hx⟩; exact ⟨m, congrArg Subtype.val hm⟩

end RationallyComplete

/-! ### Unique Dense Extension and Endomorphism Ring Embedding -/

section UniqueExtensionAndEnd

variable {A : Type u} {M : Type w} {K : Type v}
  [Ring A] [AddCommGroup M] [Module A M] [AddCommGroup K] [Module A K] [Small.{v} A]

/-- Every $A$-linear map $\varphi : N \to K$ from a $K$-dense submodule $N \le^{\mathrm{den}}_K M$
admits a unique $A$-linear extension $\psi : M \to \widetilde{E}(K)$ commuting with
`Module.rationalHullEmbed A K`. -/
theorem Submodule.IsRelDense.existsUnique_extension_rationalHull {N : Submodule A M}
    (hN : Submodule.IsRelDense K N) (φ : N →ₗ[A] K) :
    ∃! ψ : M →ₗ[A] Module.RationalHull A K,
      ψ ∘ₗ N.subtype = Module.rationalHullEmbed A K ∘ₗ φ := by
  obtain ⟨ψ₀, hψ₀⟩ :=
    Module.Injective.extension_property A (Module.InjectiveHull A K) N M
      N.subtype N.injective_subtype (Module.injectiveHullEmbed A K ∘ₗ φ)
  have hmem : ∀ m : M, ψ₀ m ∈ Module.rationalHullSubmodule A K := fun m ϑ hϑ ↦ by
    have hker : N ≤ LinearMap.ker (ϑ ∘ₗ ψ₀) := fun n hn ↦ by
      have hn_eq : ψ₀ n = Module.injectiveHullEmbed A K (φ ⟨n, hn⟩) :=
        LinearMap.congr_fun hψ₀ ⟨n, hn⟩
      rw [LinearMap.mem_ker, LinearMap.comp_apply, hn_eq]
      exact hϑ ⟨φ ⟨n, hn⟩, rfl⟩
    have hzero : ϑ ∘ₗ ψ₀ = 0 :=
      (Submodule.isRelDense_iff_forall_ker_hom_eq_zero.mp hN) (ϑ ∘ₗ ψ₀) hker
    exact LinearMap.congr_fun hzero m
  let ψ : M →ₗ[A] Module.RationalHull A K := ψ₀.codRestrict (Module.rationalHullSubmodule A K) hmem
  refine ⟨ψ, ?_, fun ψ' hψ' ↦ ?_⟩
  · ext n
    exact Subtype.ext (LinearMap.congr_fun hψ₀ n)
  · have hker : N ≤ LinearMap.ker
        (Module.rationalHullToInjectiveHull A K ∘ₗ (ψ' - ψ)) := fun n hn ↦ by
      rw [LinearMap.mem_ker, LinearMap.comp_apply, LinearMap.sub_apply, map_sub, sub_eq_zero]
      have h1 : ψ' n = Module.rationalHullEmbed A K (φ ⟨n, hn⟩) :=
        LinearMap.congr_fun hψ' ⟨n, hn⟩
      have h2 : ψ n = Module.rationalHullEmbed A K (φ ⟨n, hn⟩) :=
        Subtype.ext (LinearMap.congr_fun hψ₀ ⟨n, hn⟩)
      rw [h1, h2]
    have hzero :=
      (Submodule.isRelDense_iff_forall_ker_hom_eq_zero.mp hN)
        (Module.rationalHullToInjectiveHull A K ∘ₗ (ψ' - ψ)) hker
    ext m
    exact Module.rationalHullToInjectiveHull_injective A K <|
      sub_eq_zero.mp (by simpa [map_sub] using LinearMap.congr_fun hzero m)

/-- Canonical $A$-linear extension `M →ₗ[A] Module.RationalHull A K` of $\varphi : N \to K$
from a $K$-dense submodule $N \le^{\mathrm{den}}_K M$. -/
noncomputable def Submodule.IsRelDense.extensionRationalHull {N : Submodule A M}
    (hN : Submodule.IsRelDense K N) (φ : N →ₗ[A] K) : M →ₗ[A] Module.RationalHull A K :=
  (hN.existsUnique_extension_rationalHull φ).choose

@[simp]
theorem Submodule.IsRelDense.extensionRationalHull_comp_subtype {N : Submodule A M}
    (hN : Submodule.IsRelDense K N) (φ : N →ₗ[A] K) :
    hN.extensionRationalHull φ ∘ₗ N.subtype = Module.rationalHullEmbed A K ∘ₗ φ :=
  (hN.existsUnique_extension_rationalHull φ).choose_spec.1

@[simp]
theorem Submodule.IsRelDense.extensionRationalHull_apply_coe {N : Submodule A M}
    (hN : Submodule.IsRelDense K N) (φ : N →ₗ[A] K) (n : N) :
    hN.extensionRationalHull φ n.val = Module.rationalHullEmbed A K (φ n) :=
  LinearMap.congr_fun (hN.extensionRationalHull_comp_subtype φ) n

/-- Uniqueness of `Submodule.IsRelDense.extensionRationalHull`. -/
theorem Submodule.IsRelDense.extensionRationalHull_unique {N : Submodule A M}
    (hN : Submodule.IsRelDense K N) {φ : N →ₗ[A] K} {ψ : M →ₗ[A] Module.RationalHull A K}
    (hψ : ψ ∘ₗ N.subtype = Module.rationalHullEmbed A K ∘ₗ φ) :
    ψ = hN.extensionRationalHull φ :=
  (hN.existsUnique_extension_rationalHull φ).choose_spec.2 ψ hψ

/-- The image of $N$ under `Module.rationalHullEmbed A K ∘ₗ φ` is dense in the range of
`hN.extensionRationalHull φ`. -/
theorem Submodule.IsRelDense.isDenseSubmodule_comap_range_extensionRationalHull
    {N : Submodule A M} (hN : Submodule.IsRelDense K N) (φ : N →ₗ[A] K) :
    Submodule.IsDenseSubmodule (((LinearMap.range φ).map (Module.rationalHullEmbed A K)).comap
      (LinearMap.range (hN.extensionRationalHull φ)).subtype) := by
  rw [Submodule.isDenseSubmodule_iff]
  rintro ⟨_, ⟨m₁, rfl⟩⟩ ⟨w₂, hw₂⟩ hw₂0
  have hw₂_ne : w₂ ≠ 0 := fun h0 ↦ hw₂0 (Subtype.ext h0)
  obtain ⟨b, ⟨k, hk⟩, hbw₂⟩ :=
    TauCeti.isEssential_iff_forall_exists_smul.mp
      (Module.isEssential_range_rationalHullEmbed A K) w₂ hw₂_ne
  have hk0 : k ≠ 0 := fun h0 ↦ hbw₂ (by rw [← hk, h0, map_zero])
  obtain ⟨a, habm₁, hak0⟩ := hN (b • m₁) k hk0
  refine ⟨a * b, ?_, ?_⟩
  · rw [Submodule.mem_comap, Submodule.coe_subtype, Submodule.coe_smul_of_tower,
      mul_smul, ← map_smul, ← map_smul]
    have heval := hN.extensionRationalHull_apply_coe φ ⟨a • (b • m₁), habm₁⟩
    dsimp only at heval
    rw [heval]
    exact Submodule.mem_map_of_mem ⟨⟨a • (b • m₁), habm₁⟩, rfl⟩
  · intro h0
    have hval : (a * b) • w₂ = 0 := congrArg Subtype.val h0
    rw [mul_smul, ← hk, ← map_smul] at hval
    exact hak0 (Module.rationalHullEmbed_injective A K (by rw [hval, map_zero]))

/-- When $K$ is rationally complete, every $A$-linear map $\varphi : N \to K$ from a $K$-dense
submodule $N \le^{\mathrm{den}}_K M$ extends uniquely to $\psi : M \to K$. -/
theorem Submodule.IsRelDense.existsUnique_extension_of_isRationallyComplete
    [Module.IsRationallyComplete A K] {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    (φ : N →ₗ[A] K) :
    ∃! ψ : M →ₗ[A] K, ψ ∘ₗ N.subtype = φ := by
  let e : K ≃ₗ[A] Module.RationalHull A K :=
    LinearEquiv.ofBijective (Module.rationalHullEmbed A K)
      (Module.isRationallyComplete_iff_bijective_rationalHullEmbed.mp inferInstance)
  refine ⟨(e.symm : Module.RationalHull A K →ₗ[A] K) ∘ₗ hN.extensionRationalHull φ, ?_,
    fun ψ hψ ↦ ?_⟩
  · ext n
    change e.symm (hN.extensionRationalHull φ n.val) = φ n
    rw [hN.extensionRationalHull_apply_coe]
    exact e.symm_apply_apply (φ n)
  · have heq : (e : K →ₗ[A] Module.RationalHull A K) ∘ₗ ψ = hN.extensionRationalHull φ := by
      refine hN.extensionRationalHull_unique ?_
      ext n
      simpa [e] using congrArg e (LinearMap.congr_fun hψ n)
    ext m
    simpa using congrArg e.symm (LinearMap.congr_fun heq m)

/-- Canonical $A$-linear extension `M →ₗ[A] K` of $\varphi : N \to K$ when $K$ is rationally
complete. -/
noncomputable def Submodule.IsRelDense.extensionOfIsRationallyComplete
    [Module.IsRationallyComplete A K] {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    (φ : N →ₗ[A] K) : M →ₗ[A] K :=
  (hN.existsUnique_extension_of_isRationallyComplete φ).choose

@[simp]
theorem Submodule.IsRelDense.extensionOfIsRationallyComplete_comp_subtype
    [Module.IsRationallyComplete A K] {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    (φ : N →ₗ[A] K) :
    hN.extensionOfIsRationallyComplete φ ∘ₗ N.subtype = φ :=
  (hN.existsUnique_extension_of_isRationallyComplete φ).choose_spec.1

@[simp]
theorem Submodule.IsRelDense.extensionOfIsRationallyComplete_apply_coe
    [Module.IsRationallyComplete A K] {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    (φ : N →ₗ[A] K) (n : N) :
    hN.extensionOfIsRationallyComplete φ n.val = φ n :=
  LinearMap.congr_fun (hN.extensionOfIsRationallyComplete_comp_subtype φ) n

/-- Uniqueness of `Submodule.IsRelDense.extensionOfIsRationallyComplete`. -/
theorem Submodule.IsRelDense.extensionOfIsRationallyComplete_unique
    [Module.IsRationallyComplete A K] {N : Submodule A M} (hN : Submodule.IsRelDense K N)
    {φ : N →ₗ[A] K} {ψ : M →ₗ[A] K} (hψ : ψ ∘ₗ N.subtype = φ) :
    ψ = hN.extensionOfIsRationallyComplete φ :=
  (hN.existsUnique_extension_of_isRationallyComplete φ).choose_spec.2 ψ hψ

end UniqueExtensionAndEnd

section EndToRationalHull

variable (A : Type u) (M : Type v) [Ring A] [AddCommGroup M] [Module A M] [Small.{v} A]

/-- Underlying linear map extending an endomorphism $\varphi \in \mathrm{End}_A(M)$ to
`Module.RationalHull A M`. -/
noncomputable def Module.endToRationalHullFun (φ : Module.End A M) :
    Module.End A (Module.RationalHull A M) :=
  (Submodule.IsRelDense.of_injective_right (Module.isDenseSubmodule_range_rationalHullEmbed A M)
    (Module.rationalHullEmbed_injective A M)).extensionRationalHull
    (φ ∘ₗ ((LinearEquiv.ofInjective (Module.rationalHullEmbed A M)
      (Module.rationalHullEmbed_injective A M)).symm :
        ↥(LinearMap.range (Module.rationalHullEmbed A M)) →ₗ[A] M))

/-- `Module.endToRationalHullFun A M φ` commutes with `Module.rationalHullEmbed A M`. -/
theorem Module.endToRationalHullFun_comp_rationalHullEmbed (φ : Module.End A M) :
    Module.endToRationalHullFun A M φ ∘ₗ Module.rationalHullEmbed A M =
      Module.rationalHullEmbed A M ∘ₗ φ := by
  let j := Module.rationalHullEmbed A M
  let N : Submodule A (Module.RationalHull A M) := LinearMap.range j
  have hN : Submodule.IsRelDense M N :=
    Submodule.IsRelDense.of_injective_right (Module.isDenseSubmodule_range_rationalHullEmbed A M)
      (Module.rationalHullEmbed_injective A M)
  let e : M ≃ₗ[A] N := LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective A M)
  ext m
  have heval := hN.extensionRationalHull_apply_coe (φ ∘ₗ (e.symm : N →ₗ[A] M)) (e m)
  have hcoe : (e m).val = j m := rfl
  change hN.extensionRationalHull (φ ∘ₗ (e.symm : N →ₗ[A] M)) (j m) = j (φ m)
  rw [← hcoe, heval, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e.symm_apply_apply]

variable {A M} in
/-- Uniqueness of `Module.endToRationalHullFun A M φ` among endomorphisms commuting with
`Module.rationalHullEmbed A M`. -/
theorem Module.endToRationalHullFun_unique {φ : Module.End A M}
    {ψ : Module.End A (Module.RationalHull A M)}
    (hψ : ψ ∘ₗ Module.rationalHullEmbed A M = Module.rationalHullEmbed A M ∘ₗ φ) :
    ψ = Module.endToRationalHullFun A M φ := by
  let j := Module.rationalHullEmbed A M
  let N : Submodule A (Module.RationalHull A M) := LinearMap.range j
  have hN : Submodule.IsRelDense M N :=
    Submodule.IsRelDense.of_injective_right (Module.isDenseSubmodule_range_rationalHullEmbed A M)
      (Module.rationalHullEmbed_injective A M)
  let e : M ≃ₗ[A] N := LinearEquiv.ofInjective j (Module.rationalHullEmbed_injective A M)
  refine hN.extensionRationalHull_unique ?_
  ext x
  obtain ⟨m, rfl⟩ : ∃ m : M, e m = x := e.surjective x
  change ψ (j m) = j (φ (e.symm (e m)))
  rw [e.symm_apply_apply]
  exact LinearMap.congr_fun hψ m

/-- Every endomorphism $\varphi \in \mathrm{End}_A(M)$ extends uniquely to an endomorphism of
`Module.RationalHull A M` commuting with `Module.rationalHullEmbed A M`. -/
theorem Module.existsUnique_end_rationalHull (φ : Module.End A M) :
    ∃! ψ : Module.End A (Module.RationalHull A M),
      ψ ∘ₗ Module.rationalHullEmbed A M = Module.rationalHullEmbed A M ∘ₗ φ :=
  ⟨Module.endToRationalHullFun A M φ, Module.endToRationalHullFun_comp_rationalHullEmbed A M φ,
    fun _ hψ ↦ Module.endToRationalHullFun_unique hψ⟩

/-- Canonical injective ring homomorphism $\mathrm{End}_A(M) \to \mathrm{End}_A(\widetilde{E}(M))$
extending every endomorphism of $M$ uniquely along `Module.rationalHullEmbed A M`. -/
noncomputable def Module.endToRationalHull :
    Module.End A M →+* Module.End A (Module.RationalHull A M) where
  toFun := Module.endToRationalHullFun A M
  map_one' := (Module.endToRationalHullFun_unique (by ext; rfl)).symm
  map_mul' φ₁ φ₂ := (Module.endToRationalHullFun_unique <| by
    have h₁ := Module.endToRationalHullFun_comp_rationalHullEmbed A M φ₁
    have h₂ := Module.endToRationalHullFun_comp_rationalHullEmbed A M φ₂
    ext m
    have hm₂ : Module.endToRationalHullFun A M φ₂ (Module.rationalHullEmbed A M m) =
        Module.rationalHullEmbed A M (φ₂ m) := LinearMap.congr_fun h₂ m
    have hm₁ : Module.endToRationalHullFun A M φ₁ (Module.rationalHullEmbed A M (φ₂ m)) =
        Module.rationalHullEmbed A M (φ₁ (φ₂ m)) := LinearMap.congr_fun h₁ (φ₂ m)
    change Module.endToRationalHullFun A M φ₁
      (Module.endToRationalHullFun A M φ₂ (Module.rationalHullEmbed A M m)) =
      Module.rationalHullEmbed A M (φ₁ (φ₂ m))
    rw [hm₂, hm₁]).symm
  map_zero' := (Module.endToRationalHullFun_unique (by ext; simp)).symm
  map_add' φ₁ φ₂ := (Module.endToRationalHullFun_unique <| by
    have h₁ := Module.endToRationalHullFun_comp_rationalHullEmbed A M φ₁
    have h₂ := Module.endToRationalHullFun_comp_rationalHullEmbed A M φ₂
    ext m
    have hm₁ : Module.endToRationalHullFun A M φ₁ (Module.rationalHullEmbed A M m) =
        Module.rationalHullEmbed A M (φ₁ m) := LinearMap.congr_fun h₁ m
    have hm₂ : Module.endToRationalHullFun A M φ₂ (Module.rationalHullEmbed A M m) =
        Module.rationalHullEmbed A M (φ₂ m) := LinearMap.congr_fun h₂ m
    change Module.endToRationalHullFun A M φ₁ (Module.rationalHullEmbed A M m) +
      Module.endToRationalHullFun A M φ₂ (Module.rationalHullEmbed A M m) =
      Module.rationalHullEmbed A M (φ₁ m + φ₂ m)
    rw [hm₁, hm₂, map_add]).symm

@[simp]
theorem Module.endToRationalHull_comp_rationalHullEmbed (φ : Module.End A M) :
    Module.endToRationalHull A M φ ∘ₗ Module.rationalHullEmbed A M =
      Module.rationalHullEmbed A M ∘ₗ φ :=
  Module.endToRationalHullFun_comp_rationalHullEmbed A M φ

@[simp]
theorem Module.endToRationalHull_apply_rationalHullEmbed (φ : Module.End A M) (m : M) :
    Module.endToRationalHull A M φ (Module.rationalHullEmbed A M m) =
      Module.rationalHullEmbed A M (φ m) :=
  LinearMap.congr_fun (Module.endToRationalHull_comp_rationalHullEmbed A M φ) m

variable {A M} in
/-- Universal uniqueness characterization of `Module.endToRationalHull A M φ`. -/
theorem Module.endToRationalHull_eq_iff {φ : Module.End A M}
    {ψ : Module.End A (Module.RationalHull A M)} :
    Module.endToRationalHull A M φ = ψ ↔
      ψ ∘ₗ Module.rationalHullEmbed A M = Module.rationalHullEmbed A M ∘ₗ φ :=
  ⟨fun h ↦ h ▸ Module.endToRationalHull_comp_rationalHullEmbed A M φ,
    fun h ↦ (Module.endToRationalHullFun_unique h).symm⟩

/-- `Module.endToRationalHull A M` is injective. -/
theorem Module.endToRationalHull_injective :
    Function.Injective (Module.endToRationalHull A M) := fun φ₁ φ₂ h ↦ by
  ext m
  apply Module.rationalHullEmbed_injective A M
  rw [← Module.endToRationalHull_apply_rationalHullEmbed, h,
    Module.endToRationalHull_apply_rationalHullEmbed]

end EndToRationalHull

/-! ### 4. Concrete Arithmetic Witnesses over `ℤ` -/

section ConcreteWitnesses

/-- The canonical embedding `ℤ →ₗ[ℤ] ℚ` has dense range as a `ℤ`-submodule of `ℚ`. -/
theorem Rat.isDenseSubmodule_range_intCast :
    Submodule.IsDenseSubmodule (LinearMap.range (Int.castRingHom ℚ).toIntLinearMap) := by
  rw [Submodule.isDenseSubmodule_iff]
  intro q₁ q₂ hq₂
  have hden0 : (q₁.den : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr q₁.pos.ne'
  refine ⟨(q₁.den : ℤ), ⟨q₁.num, ?_⟩, ?_⟩
  · simp [zsmul_eq_mul, mul_comm, Rat.mul_den_eq_num]
  · rw [zsmul_eq_mul]
    exact mul_ne_zero (Int.cast_ne_zero.mpr hden0) hq₂

/-- `ℚ` is rationally complete as a `ℤ`-module. -/
instance Rat.instIsRationallyCompleteInt : Module.IsRationallyComplete ℤ ℚ where
  surjective_of_isDenseSubmodule_range := by
    intro F hAdd hMod g hg hden y
    obtain rfl : hMod = AddCommGroup.toIntModule F := Subsingleton.elim _ _
    have hg1 : g 1 ≠ 0 := fun h0 ↦ one_ne_zero (hg (by rw [h0, map_zero]))
    obtain ⟨a, ⟨q, hq⟩, ha1⟩ := hden y (g 1) hg1
    have ha0 : a ≠ 0 := fun h0 ↦ ha1 (by rw [h0, zero_zsmul])
    have haq0 : (a : ℚ) ≠ 0 := Int.cast_ne_zero.mpr ha0
    refine ⟨(a : ℚ)⁻¹ * q, ?_⟩
    by_contra hne
    have hdiff : g ((a : ℚ)⁻¹ * q) - y ≠ 0 := sub_ne_zero.mpr hne
    obtain ⟨b, ⟨r, hr⟩, hb0⟩ :=
      TauCeti.isEssential_iff_forall_exists_smul.mp hden.isEssential _ hdiff
    have hasub : a • (g ((a : ℚ)⁻¹ * q) - y) = 0 := by
      rw [zsmul_sub, ← g.map_smul, zsmul_eq_mul, ← mul_assoc, mul_inv_cancel₀ haq0, one_mul, hq,
        sub_self]
    have har : g (a • r) = 0 := by
      rw [g.map_smul, hr, smul_comm, hasub, smul_zero]
    have hr0 : r = 0 := by
      have hmul : (a : ℚ) * r = 0 := by
        simpa [zsmul_eq_mul] using hg (har.trans (map_zero g).symm)
      exact (mul_eq_zero.mp hmul).resolve_left haq0
    rw [hr0, map_zero] at hr
    exact hb0 hr.symm

/-- Named theorem witness that `ℚ` is rationally complete over `ℤ`. -/
theorem Module.isRationallyComplete_int_rat : Module.IsRationallyComplete ℤ ℚ := inferInstance

/-- `ℤ` is not rationally complete as a `ℤ`-module. -/
theorem Module.not_isRationallyComplete_int_self : ¬ Module.IsRationallyComplete ℤ ℤ := fun h ↦ by
  obtain ⟨n, hn⟩ := h.surjective_of_isDenseSubmodule_range
    (Int.castRingHom ℚ).toIntLinearMap Int.cast_injective Rat.isDenseSubmodule_range_intCast (1 / 2)
  have hden := congrArg Rat.den hn
  norm_num at hden

/-- For every prime $p$, the simple torsion group `ZMod p` is rationally complete over `ℤ`. -/
instance ZMod.instIsRationallyCompleteInt (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤ (ZMod p) where
  surjective_of_isDenseSubmodule_range := by
    intro F hAdd hMod g hg hden x
    obtain rfl : hMod = AddCommGroup.toIntModule F := Subsingleton.elim _ _
    have hp : p.Prime := Fact.out
    have hpx : (p : ℤ) • x = 0 := by
      by_contra hpx0
      obtain ⟨m, ⟨z, hz⟩, hmpx⟩ := hden x ((p : ℤ) • x) hpx0
      apply hmpx
      rw [smul_comm, ← hz, ← g.map_smul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, map_zero]
    have hg1 : g 1 ≠ 0 := fun h0 ↦ one_ne_zero (hg (by rw [h0, map_zero]))
    obtain ⟨n, ⟨w, hw⟩, hng1⟩ := hden x (g 1) hg1
    have hndvd : ¬ ((p : ℤ) ∣ n) := by
      rintro ⟨k, rfl⟩
      apply hng1
      rw [← g.map_smul, zsmul_eq_mul, mul_one, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self,
        zero_mul, map_zero]
    have hgcd_dvd : Int.gcd (p : ℤ) n ∣ p :=
      Int.natCast_dvd_natCast.mp (Int.gcd_dvd_left (p : ℤ) n)
    have hgcd_eq : Int.gcd (p : ℤ) n = 1 :=
      (hp.eq_one_or_self_of_dvd _ hgcd_dvd).resolve_right fun hgp ↦
        hndvd (by simpa [hgp] using Int.gcd_dvd_right (p : ℤ) n)
    have hbezout : (p : ℤ) * Int.gcdA (p : ℤ) n + n * Int.gcdB (p : ℤ) n = 1 := by
      simpa [hgcd_eq] using (Int.gcd_eq_gcd_ab (p : ℤ) n).symm
    let u := Int.gcdA (p : ℤ) n
    let v := Int.gcdB (p : ℤ) n
    refine ⟨v • w, ?_⟩
    calc
      g (v • w) = v • g w := g.map_smul v w
      _ = v • (n • x) := by rw [hw]
      _ = u • ((p : ℤ) • x) + v • (n • x) := by rw [hpx, smul_zero, zero_add]
      _ = (u * (p : ℤ) + v * n) • x := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = ((p : ℤ) * u + n * v) • x := by rw [mul_comm u, mul_comm v]
      _ = x := by rw [hbezout, one_zsmul]

/-- Named theorem witness that `ZMod p` is rationally complete over `ℤ` for prime $p$. -/
theorem Module.isRationallyComplete_int_zmod (p : ℕ) [Fact p.Prime] :
    Module.IsRationallyComplete ℤ (ZMod p) := inferInstance

/-- For every prime $p$, `ZMod p` is not injective over `ℤ`, separating
`Module.IsRationallyComplete` from `Module.Injective`. -/
theorem ZMod.not_injective_int (p : ℕ) [Fact p.Prime] :
    ¬ Module.Injective ℤ (ZMod p) := fun hinj ↦ by
  have hp : p.Prime := Fact.out
  let f : ℤ →ₗ[ℤ] ℤ := LinearMap.toSpanSingleton ℤ ℤ (p : ℤ)
  have hf : Function.Injective f := fun a b hab ↦
    mul_right_cancel₀ (Int.natCast_ne_zero.mpr hp.ne_zero) (by simpa [f, zsmul_eq_mul] using hab)
  obtain ⟨h, hh⟩ := hinj.out f hf (Int.castRingHom (ZMod p)).toIntLinearMap
  have h1 : h ((p : ℤ) • (1 : ℤ)) = 1 := by simpa [f] using hh 1
  rw [h.map_smul, zsmul_eq_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul] at h1
  exact zero_ne_one h1

end ConcreteWitnesses

end PaperLib
