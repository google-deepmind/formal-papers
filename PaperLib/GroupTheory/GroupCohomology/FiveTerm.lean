module

public import PaperLib.GroupTheory.GroupCohomology.InnerConjugation

import TauCeti.GroupTheory.Index.Exact
import TauCeti.RepresentationTheory.Homological.GroupCohomology.Functoriality
import TauCeti.RepresentationTheory.Rep.ChangeOfGroup

/-!
# The Algebraic Transgression Morphism and Five-Term Exact Sequence in Group Cohomology

Algebraic transgression and exactness, injectivity/surjectivity criteria, and counting identities
for the inflation–restriction–transgression five-term exact sequence in `groupCohomology`:
`0 ⟶ H¹(G ⧸ N, A^N) ⟶ H¹(G, A) ⟶ H¹(N, A)^{G ⧸ N} ⟶ H²(G ⧸ N, A^N) ⟶ H²(G, A)`.

## Main declarations

* `groupCohomology.IsTransgressionLift`, `groupCohomology.IsTransgressionLift.descendCocycle`,
  `groupCohomology.IsTransgressionLift.coe_mapCocycles₂_descendCocycle`,
  `groupCohomology.exists_isTransgressionLift`.
* `groupCohomology.transgression`, `groupCohomology.transgression_eq_H2π`,
  `groupCohomology.transgression_unique`, `groupCohomology.transgression_naturality`.
* `groupCohomology.fiveTermH1ShortComplex`, `groupCohomology.fiveTermConjInvariantsShortComplex`,
  `groupCohomology.fiveTermH2QuotientShortComplex`.
* `groupCohomology.mono_HInfRes_two_iff_transgression_eq_zero`,
  `groupCohomology.mono_HInfRes_two_of_subsingleton_conjInvariants`,
  `groupCohomology.epi_transgression_iff`, `groupCohomology.transgressionIsoOfIsZero`,
  `groupCohomology.natCard_H1_mul_natCard_H2_quotient`,
  `groupCohomology.finrank_H1_add_finrank_H2_quotient`, `groupCohomology.CyclicFour`.

## References

* Paolo Dolce, Francesco Tropeano, *Relative monodromy of ramified sections on abelian schemes*,
  arXiv:2407.19476 (2024) (source licensed under CC BY 4.0).
-/

public section

open CategoryTheory Limits Rep

universe u

namespace groupCohomology

section TransgressionLift

variable {k G : Type u} [CommRing k] [Group G]

private lemma rho_mul_apply (A : Rep.{u} k G) (g h : G) (a : A) :
    A.ρ (g * h) a = A.ρ g (A.ρ h a) := by rw [map_mul, mul_apply_eq_comp]

/-- An *algebraic transgression lift* of `c : N → A` on a normal subgroup `N : Subgroup G` is a
`1`-cochain `f : G → A` extending `c` on right `N`-cosets and trivializing conjugation of `c`. -/
def IsTransgressionLift (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (c : N → A) (f : G → A) :
    Prop :=
  (∀ (g : G) (x : N), f (g * x) = f g + A.ρ g (c x)) ∧
    ∀ (g : G) (x : N), A.ρ g (c (normalConjHom N g x)) - c x = d₀₁ (Rep.res N.subtype A) (f g) x

/-- Defining characterization of `IsTransgressionLift`. -/
@[simp, grind =]
theorem isTransgressionLift_iff {A : Rep.{u} k G} {N : Subgroup G} [N.Normal]
    {c : N → A} {f : G → A} :
    IsTransgressionLift A N c f ↔ (∀ (g : G) (x : N), f (g * x) = f g + A.ρ g (c x)) ∧
      ∀ (g : G) (x : N),
        A.ρ g (c (normalConjHom N g x)) - c x = d₀₁ (Rep.res N.subtype A) (f g) x := Iff.rfl

namespace IsTransgressionLift

variable {A : Rep.{u} k G} {N : Subgroup G} [N.Normal] {c c₁ c₂ : N → A} {f f₁ f₂ : G → A}

/-- Right `N`-translation law `f (g * x) = f g + A.ρ g (c x)` of a transgression lift. -/
theorem apply_mul (hf : IsTransgressionLift A N c f) (g : G) (x : N) :
    f (g * x) = f g + A.ρ g (c x) := hf.1 g x

/-- Conjugation coboundary law `A.ρ g (c (g⁻¹ * x * g)) - c x = A.ρ x (f g) - f g`. -/
theorem rho_conj_sub (hf : IsTransgressionLift A N c f) (g : G) (x : N) :
    A.ρ g (c (normalConjHom N g x)) - c x = d₀₁ (Rep.res N.subtype A) (f g) x := hf.2 g x

/-- `0 : G → A` is a transgression lift of `0 : N → A`. -/
theorem zero (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    IsTransgressionLift A N (0 : N → A) (0 : G → A) :=
  ⟨fun _ _ ↦ by simp, fun _ _ ↦ by simp⟩

/-- Pointwise sums of transgression lifts are transgression lifts. -/
theorem add (hf₁ : IsTransgressionLift A N c₁ f₁) (hf₂ : IsTransgressionLift A N c₂ f₂) :
    IsTransgressionLift A N (c₁ + c₂) (f₁ + f₂) :=
  ⟨fun g x ↦ by simp only [Pi.add_apply, hf₁.apply_mul, hf₂.apply_mul, map_add]; abel,
   fun g x ↦ by simp only [Pi.add_apply, map_add, ← hf₁.rho_conj_sub, ← hf₂.rho_conj_sub]; abel⟩

/-- Scalar multiples of transgression lifts are transgression lifts. -/
theorem smul (r : k) (hf : IsTransgressionLift A N c f) : IsTransgressionLift A N (r • c) (r • f) :=
  ⟨fun g x ↦ by simp only [Pi.smul_apply, hf.apply_mul, map_smul, smul_add],
   fun g x ↦ by simp only [Pi.smul_apply, map_smul, ← hf.rho_conj_sub, smul_sub]⟩

/-- Pointwise negations of transgression lifts are transgression lifts. -/
theorem neg (hf : IsTransgressionLift A N c f) : IsTransgressionLift A N (-c) (-f) := by
  simpa using hf.smul (-1 : k)

/-- Pointwise differences of transgression lifts are transgression lifts. -/
theorem sub (hf₁ : IsTransgressionLift A N c₁ f₁) (hf₂ : IsTransgressionLift A N c₂ f₂) :
    IsTransgressionLift A N (c₁ - c₂) (f₁ - f₂) := by
  simpa [sub_eq_add_neg] using hf₁.add hf₂.neg

/-- For any `a : A`, `d₀₁ A a` on `G` lifts `d₀₁ (Rep.res N.subtype A) a` on `N`. -/
theorem d₀₁_lift (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] (a : A) :
    IsTransgressionLift A N (d₀₁ (Rep.res N.subtype A) a) (d₀₁ A a) := by
  refine ⟨fun g x ↦ ?_, fun g x ↦ ?_⟩
  · change A.ρ (g * x) a - a = (A.ρ g a - a) + A.ρ g (A.ρ x a - a)
    rw [map_sub, rho_mul_apply]; abel
  · change A.ρ g (A.ρ (normalConjHom N g x : G) a - a) - (A.ρ x a - a) =
      A.ρ x (A.ρ g a - a) - (A.ρ g a - a)
    rw [coe_normalConjHom_apply, map_sub, map_sub, ← rho_mul_apply, ← rho_mul_apply]
    have hmul : g * (g⁻¹ * (x : G) * g) = (x : G) * g := by group
    rw [hmul]; abel

/-- Every `1`-cocycle `c ∈ Z¹(G, A)` lifts its restriction `c ∘ N.subtype`. -/
theorem of_cocycles₁ (c : cocycles₁ A) (N : Subgroup G) [N.Normal] :
    IsTransgressionLift A N (c ∘ N.subtype) c := by
  refine ⟨fun g x ↦ by rw [(mem_cocycles₁_iff c).1 c.property g x, add_comm]; rfl, fun g x ↦ ?_⟩
  simp only [Function.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
    d₀₁_hom_apply, MonoidHom.comp_apply]
  have h1 := (mem_cocycles₁_iff c).1 c.property g (g⁻¹ * (x : G) * g)
  have h2 := (mem_cocycles₁_iff c).1 c.property x g
  have hmul : g * (g⁻¹ * (x : G) * g) = (x : G) * g := by group
  rw [hmul, h2] at h1; linear_combination (norm := abel) -h1

/-- Any `1`-cochain `f : G → A` whose differential `d₁₂ A f` vanishes on `G × N` and `N × G` is a
transgression lift of `f ∘ N.subtype`. -/
theorem of_d₁₂_apply_eq_zero {f : G → A}
    (hR : ∀ (g : G) (x : N), d₁₂ A f (g, x) = 0)
    (hL : ∀ (x : N) (g : G), d₁₂ A f (x, g) = 0) :
    IsTransgressionLift A N (f ∘ N.subtype) f := by
  refine ⟨fun g x ↦ ?_, fun g x ↦ ?_⟩
  · have h : A.ρ g (f x) - f (g * x) + f g = 0 := hR g x
    simp only [Function.comp_apply, Subgroup.coe_subtype]; linear_combination (norm := abel) -h
  · have h1 : A.ρ g (f (normalConjHom N g x)) - f (g * (normalConjHom N g x : G)) + f g = 0 :=
      hR g (normalConjHom N g x)
    have h2 : A.ρ x (f g) - f ((x : G) * g) + f x = 0 := hL x g
    have hmul : g * (g⁻¹ * (x : G) * g) = (x : G) * g := by group
    rw [coe_normalConjHom_apply, hmul] at h1
    simp only [Function.comp_apply, Subgroup.coe_subtype, coe_normalConjHom_apply,
      d₀₁_hom_apply, MonoidHom.comp_apply]
    linear_combination (norm := abel) h1 - h2

/-- The value `f 1` of any transgression lift `f` is `N`-invariant (`f 1 ∈ A^N`). -/
theorem apply_one_mem_invariants (hf : IsTransgressionLift A N c f) :
    f 1 ∈ Representation.invariants (A.ρ.comp N.subtype) :=
  (Representation.mem_invariants _ _).2 fun x ↦ by
    have h := hf.rho_conj_sub 1 x; rw [show normalConjHom N (1 : G) x = x by simp] at h
    rw [map_one, Module.End.one_eq_id, LinearMap.id_apply, sub_self, d₀₁_hom_apply] at h
    exact sub_eq_zero.1 h.symm

/-- Evaluating a transgression lift `f` on `x : N` gives `f 1 + c x`. -/
theorem apply_coe (hf : IsTransgressionLift A N c f) (x : N) : f x = f 1 + c x := by
  simpa using hf.apply_mul 1 x

/-- Any `c : N → A` admitting a transgression lift is a `1`-cocycle on `N`. -/
theorem mem_cocycles₁ (hf : IsTransgressionLift A N c f) :
    c ∈ cocycles₁ (Rep.res N.subtype A) :=
  (mem_cocycles₁_iff _).2 fun x y ↦ by
    have hxy := hf.apply_coe (x * y); rw [Subgroup.coe_mul, hf.apply_mul x y, hf.apply_coe x] at hxy
    change c (x * y) = A.ρ x (c y) + c x; linear_combination (norm := abel) -hxy

/-- Subtracting `f 1` from a transgression lift `f` of `c` yields a transgression lift of `c`. -/
theorem sub_apply_one (hf : IsTransgressionLift A N c f) :
    IsTransgressionLift A N c (fun g ↦ f g - f 1) := by
  refine ⟨fun g x ↦ by dsimp only; rw [hf.apply_mul]; abel, fun g x ↦ ?_⟩
  rw [hf.rho_conj_sub]; change A.ρ x (f g) - f g = A.ρ x (f g - f 1) - (f g - f 1)
  rw [map_sub, show A.ρ x (f 1) = f 1 from hf.apply_one_mem_invariants x]; abel

/-- Normalizing `f` by subtracting `f 1` yields a transgression lift of `c` vanishing at `1`. -/
theorem sub_apply_one_and_eq_zero (hf : IsTransgressionLift A N c f) :
    IsTransgressionLift A N c (fun g ↦ f g - f 1) ∧ (fun g ↦ f g - f 1) 1 = 0 :=
  ⟨hf.sub_apply_one, sub_self (f 1)⟩

private lemma apply_mem_invariants_of_zero {f : G → A} (hf : IsTransgressionLift A N (0 : N → A) f)
    (g : G) : f g ∈ Representation.invariants (A.ρ.comp N.subtype) :=
  (Representation.mem_invariants _ _).2 fun x ↦ by
    have h := hf.rho_conj_sub g x
    simp only [Pi.zero_apply, map_zero, sub_self, d₀₁_hom_apply] at h; exact sub_eq_zero.1 h.symm

/-- Right `N`-coset invariance of `d₁₂ A f` in its second argument. -/
theorem d₁₂_apply_mul_right (hf : IsTransgressionLift A N c f) (g h : G) (x : N) :
    d₁₂ A f (g, h * x) = d₁₂ A f (g, h) := by
  change A.ρ g (f (h * x)) - f (g * (h * x)) + f g = A.ρ g (f h) - f (g * h) + f g
  rw [← mul_assoc, hf.apply_mul, hf.apply_mul, map_add, ← rho_mul_apply]; abel

/-- Right `N`-coset invariance of `d₁₂ A f` in its first argument. -/
theorem d₁₂_apply_mul_left (hf : IsTransgressionLift A N c f) (g h : G) (x : N) :
    d₁₂ A f (g * x, h) = d₁₂ A f (g, h) := by
  have hmul : g * (x : G) * h = g * h * (normalConjHom N h x : G) := by simp [mul_assoc]
  have hconj : A.ρ h (c (normalConjHom N h x)) - c x = A.ρ x (f h) - f h := hf.rho_conj_sub h x
  have hx := congrArg (A.ρ g) hconj; rw [map_sub, map_sub] at hx
  change A.ρ (g * x) (f h) - f (g * x * h) + f (g * x) = A.ρ g (f h) - f (g * h) + f g
  rw [hmul, hf.apply_mul, hf.apply_mul, rho_mul_apply, rho_mul_apply]
  linear_combination (norm := abel) -hx

private lemma d₁₂_apply_coe_left (hf : IsTransgressionLift A N c f) (x : N) (g : G) :
    d₁₂ A f (x, g) = f 1 := by
  have h := hf.d₁₂_apply_mul_left 1 g x; rw [one_mul] at h; rw [h]
  change A.ρ 1 (f g) - f (1 * g) + f 1 = f 1
  rw [map_one, Module.End.one_eq_id, LinearMap.id_apply, one_mul]; abel

/-- Every value `d₁₂ A f (g, h)` of the differential of a transgression lift is `N`-invariant. -/
theorem d₁₂_apply_mem_invariants (hf : IsTransgressionLift A N c f) (g h : G) :
    d₁₂ A f (g, h) ∈ Representation.invariants (A.ρ.comp N.subtype) := by
  rw [Representation.mem_invariants]; intro x
  have h2 := congrFun (d₁₂_comp_d₂₃_apply A f) ((x : G), g, h)
  have hmul : (x : G) * g = g * (normalConjHom N g x : G) := by simp [← mul_assoc]
  change A.ρ x (d₁₂ A f (g, h)) - d₁₂ A f ((x : G) * g, h) + d₁₂ A f ((x : G), g * h) -
      d₁₂ A f ((x : G), g) = 0 at h2
  rw [hmul, hf.d₁₂_apply_mul_left, hf.d₁₂_apply_coe_left, hf.d₁₂_apply_coe_left] at h2
  change A.ρ x (d₁₂ A f (g, h)) = d₁₂ A f (g, h); linear_combination (norm := abel) h2

/-- The `2`-cocycle in `cocycles₂ (A.quotientToInvariants N)` obtained by descending `d₁₂ A f`
from `G × G` to `(G ⧸ N) × (G ⧸ N)` with values in `A^N`. -/
noncomputable def descendCocycle (hf : IsTransgressionLift A N c f) :
    cocycles₂ (A.quotientToInvariants N) :=
  ⟨fun p ↦ Quotient.liftOn₂' p.1 p.2
      (fun g h ↦ ⟨d₁₂ A f (g, h), hf.d₁₂_apply_mem_invariants g h⟩)
      (fun g₁ h₁ g₂ h₂ hg hh ↦ Subtype.ext <| by
        dsimp only
        have hg' : g₂ = g₁ * (⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.1 hg⟩ : N) := by simp
        have hh' : h₂ = h₁ * (⟨h₁⁻¹ * h₂, QuotientGroup.leftRel_apply.1 hh⟩ : N) := by simp
        rw [hg', hh', hf.d₁₂_apply_mul_right, hf.d₁₂_apply_mul_left]),
    by
      rw [mem_cocycles₂_def]; intro q₁ q₂ q₃
      obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
      obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
      obtain ⟨g₃, rfl⟩ := QuotientGroup.mk_surjective q₃
      apply Subtype.ext
      have h2 : A.ρ g₁ (d₁₂ A f (g₂, g₃)) - d₁₂ A f (g₁ * g₂, g₃) + d₁₂ A f (g₁, g₂ * g₃) -
          d₁₂ A f (g₁, g₂) = 0 := congrFun (d₁₂_comp_d₂₃_apply A f) (g₁, g₂, g₃)
      simpa only [Submodule.coe_sub, Submodule.coe_add, ZeroMemClass.coe_zero,
        ← QuotientGroup.mk_mul, Quotient.liftOn₂'_mk'',
        Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
        LinearMap.restrict_apply] using h2⟩

/-- `hf.descendCocycle` evaluates on cosets `(g : G ⧸ N, h : G ⧸ N)` to `d₁₂ A f (g, h)` in `A`. -/
@[simp, grind =]
theorem coe_descendCocycle_apply_mk (hf : IsTransgressionLift A N c f) (g h : G) :
    ((hf.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)) : A.quotientToInvariants N) : A) =
      d₁₂ A f (g, h) := (rfl)

private lemma cocycles₂_quotient_ext {z₁ z₂ : cocycles₂ (A.quotientToInvariants N)}
    (h : ∀ g h : G, (z₁ ((g : G ⧸ N), (h : G ⧸ N)) : A) = (z₂ ((g : G ⧸ N), (h : G ⧸ N)) : A)) :
    z₁ = z₂ := cocycles₂_ext fun q r ↦ by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  obtain ⟨r₀, rfl⟩ := QuotientGroup.mk_surjective r
  exact Subtype.ext (h g r₀)

/-- Additivity of `descendCocycle` with respect to sums of transgression lifts. -/
theorem descendCocycle_add (hf₁ : IsTransgressionLift A N c₁ f₁)
    (hf₂ : IsTransgressionLift A N c₂ f₂) :
    (hf₁.add hf₂).descendCocycle = hf₁.descendCocycle + hf₂.descendCocycle :=
  cocycles₂_quotient_ext fun g h ↦ by
    change ((hf₁.add hf₂).descendCocycle _ : A) =
      (hf₁.descendCocycle _ : A) + (hf₂.descendCocycle _ : A)
    rw [coe_descendCocycle_apply_mk, coe_descendCocycle_apply_mk, coe_descendCocycle_apply_mk,
      map_add, Pi.add_apply]

/-- `k`-linearity of `descendCocycle` with respect to scalar multiplication of lifts. -/
theorem descendCocycle_smul (r : k) (hf : IsTransgressionLift A N c f) :
    (hf.smul r).descendCocycle = r • hf.descendCocycle :=
  cocycles₂_quotient_ext fun g h ↦ by
    change ((hf.smul r).descendCocycle _ : A) = r • (hf.descendCocycle _ : A)
    rw [coe_descendCocycle_apply_mk, coe_descendCocycle_apply_mk, map_smul, Pi.smul_apply]

private lemma descendCocycle_eq_zero (hf : IsTransgressionLift A N c f) (h0 : d₁₂ A f = 0) :
    hf.descendCocycle = 0 :=
  cocycles₂_quotient_ext fun g h ↦ by
    change (hf.descendCocycle _ : A) = 0; rw [coe_descendCocycle_apply_mk, h0, Pi.zero_apply]

/-- Lift-independence of descended `2`-cocycles modulo `coboundaries₂`. -/
theorem descendCocycle_sub_mem_coboundaries₂
    (hf₁ : IsTransgressionLift A N c₁ f₁) (hf₂ : IsTransgressionLift A N c₂ f₂)
    (hc : c₁ - c₂ ∈ coboundaries₁ (Rep.res N.subtype A)) :
    ⇑hf₁.descendCocycle - ⇑hf₂.descendCocycle ∈ coboundaries₂ (A.quotientToInvariants N) := by
  rcases hc with ⟨a, ha⟩
  have hcz : c₁ - c₂ - d₀₁ (Rep.res N.subtype A) a = 0 := by rw [ha, sub_self]
  let e : G → A := f₁ - f₂ - d₀₁ A a
  have he : IsTransgressionLift A N (0 : N → A) e := hcz ▸ (hf₁.sub hf₂).sub (d₀₁_lift A N a)
  have hrel : ∀ g₁ g₂ : G, QuotientGroup.leftRel N g₁ g₂ →
      (⟨e g₁, he.apply_mem_invariants_of_zero g₁⟩ : A.quotientToInvariants N) =
        ⟨e g₂, he.apply_mem_invariants_of_zero g₂⟩ := fun g₁ g₂ hg ↦ Subtype.ext <| by
    dsimp only
    have hg' : g₂ = g₁ * (⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.1 hg⟩ : N) := by simp
    have h0 := he.apply_mul g₁ (⟨g₁⁻¹ * g₂, QuotientGroup.leftRel_apply.1 hg⟩ : N)
    rw [hg', h0]; simp
  refine ⟨fun q ↦ Quotient.liftOn' q (fun g ↦ ⟨e g, he.apply_mem_invariants_of_zero g⟩) hrel,
    funext fun ⟨q, r⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
  apply Subtype.ext
  have hd : d₁₂ A e = d₁₂ A f₁ - d₁₂ A f₂ := by
    simp only [e, map_sub, d₀₁_comp_d₁₂_apply, sub_zero]
  change A.ρ g (e h) - e (g * h) + e g =
    (hf₁.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)) : A) -
      (hf₂.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)) : A)
  rw [coe_descendCocycle_apply_mk, coe_descendCocycle_apply_mk, ← Pi.sub_apply (d₁₂ A f₁), ← hd]
  rfl

/-- Any `1`-cocycle admitting a transgression lift represents a class in `conjInvariants A N 1`. -/
theorem H1π_mem_conjInvariants (hf : IsTransgressionLift A N c f) :
    H1π (Rep.res N.subtype A) ⟨c, hf.mem_cocycles₁⟩ ∈ conjInvariants A N 1 := by
  rw [mem_conjInvariants_iff]; intro g; rw [conjActMap_def]
  refine (H1π_comp_map_apply (normalConjHom N g) (normalConjResHom A N g)
    ⟨c, hf.mem_cocycles₁⟩).trans ((H1π_eq_iff _ _).2 ⟨f g, funext fun x ↦ ?_⟩)
  rw [Pi.sub_apply, TauCeti.groupCohomology.mapCocycles₁_apply, normalConjResHom_hom_apply]
  exact (hf.rho_conj_sub g x).symm

/-- Cohomologous `1`-cocycles on `N` yield equal classes in `H²(G ⧸ N, A^N)`. -/
theorem H2π_descendCocycle_eq
    (hf₁ : IsTransgressionLift A N c₁ f₁) (hf₂ : IsTransgressionLift A N c₂ f₂)
    (hc : c₁ - c₂ ∈ coboundaries₁ (Rep.res N.subtype A)) :
    H2π (A.quotientToInvariants N) hf₁.descendCocycle =
      H2π (A.quotientToInvariants N) hf₂.descendCocycle :=
  (H2π_eq_iff _ _).2 (descendCocycle_sub_mem_coboundaries₂ hf₁ hf₂ hc)

/-- Inflating `hf.descendCocycle` from `G ⧸ N` to `G` recovers the `2`-coboundary `d₁₂ A f`. -/
theorem coe_mapCocycles₂_descendCocycle (hf : IsTransgressionLift A N c f) :
    ⇑(mapCocycles₂ (QuotientGroup.mk' N) (Rep.ofHom <| A.ρ.quotientToInvariants_lift N)
      hf.descendCocycle) = d₁₂ A f :=
  funext fun ⟨g, h⟩ ↦
    (TauCeti.groupCohomology.mapCocycles₂_apply _ _ _ _).trans (hf.coe_descendCocycle_apply_mk g h)

/-- The inflation of `hf.descendCocycle` to `C²(G, A)` belongs to `coboundaries₂ A`. -/
theorem mapCocycles₂_descendCocycle_mem_coboundaries₂ (hf : IsTransgressionLift A N c f) :
    ⇑(mapCocycles₂ (QuotientGroup.mk' N) (Rep.ofHom <| A.ρ.quotientToInvariants_lift N)
      hf.descendCocycle) ∈ coboundaries₂ A :=
  ⟨f, hf.coe_mapCocycles₂_descendCocycle.symm⟩

/-- Degree-`2` inflation `(HInfRes A N 2).f` annihilates `[hf.descendCocycle]`. -/
theorem HInfRes_f_H2π_descendCocycle (hf : IsTransgressionLift A N c f) :
    (HInfRes A N 2).f.hom (H2π (A.quotientToInvariants N) hf.descendCocycle) = 0 := by
  have hmap := H2π_comp_map_apply (QuotientGroup.mk' N)
    (Rep.ofHom <| A.ρ.quotientToInvariants_lift N) hf.descendCocycle
  change (HInfRes A N 2).f.hom (H2π (A.quotientToInvariants N) hf.descendCocycle) = _ at hmap
  exact hmap.trans ((H2π_eq_zero_iff _).2 hf.mapCocycles₂_descendCocycle_mem_coboundaries₂)

/-- Pushing a transgression lift forward along `ψ : A ⟶ B` yields a transgression lift of
`ψ.hom ∘ c`. -/
theorem comp_hom {B : Rep.{u} k G} (ψ : A ⟶ B) (hf : IsTransgressionLift A N c f) :
    IsTransgressionLift B N (ψ.hom ∘ c) (ψ.hom ∘ f) := by
  refine ⟨fun g x ↦ by simp only [Function.comp_apply, hf.apply_mul, map_add, Rep.hom_comm_apply],
    fun g x ↦ ?_⟩
  have h : ψ.hom (A.ρ g (c (normalConjHom N g x)) - c x) = ψ.hom (A.ρ x (f g) - f g) :=
    congrArg ψ.hom (hf.rho_conj_sub g x)
  rwa [map_sub, map_sub, Rep.hom_comm_apply, Rep.hom_comm_apply] at h

end IsTransgressionLift

/-- Unconditional existence of normalized transgression lifts (`f 1 = 0`) for any `1`-cocycle
`c ∈ Z¹(N, Res_N A)` with `[c] ∈ conjInvariants A N 1`. -/
theorem exists_isTransgressionLift {A : Rep.{u} k G} {N : Subgroup G} [N.Normal]
    (c : cocycles₁ (Rep.res N.subtype A))
    (hc : H1π (Rep.res N.subtype A) c ∈ conjInvariants A N 1) :
    ∃ f : G → A, f 1 = 0 ∧ IsTransgressionLift A N c f := by
  have hconj : ∀ g : G, ∃ a : A, ∀ x : N,
      A.ρ g (c (normalConjHom N g x)) - c x = d₀₁ (Rep.res N.subtype A) a x := fun g ↦ by
    have hg := (mem_conjInvariants_iff A N 1 _).1 hc g; rw [conjActMap_def] at hg
    have hπ := (H1π_comp_map_apply (normalConjHom N g) (normalConjResHom A N g) c).symm.trans hg
    rcases (H1π_eq_iff _ _).1 hπ with ⟨a, ha⟩
    refine ⟨a, fun x ↦ ?_⟩
    have hx := congrFun ha x
    rw [Pi.sub_apply, TauCeti.groupCohomology.mapCocycles₁_apply, normalConjResHom_hom_apply] at hx
    exact hx.symm
  choose F hF using hconj
  let s : G ⧸ N → G := Quotient.out
  let off : G → N := fun g ↦ ⟨(s (g : G ⧸ N))⁻¹ * g, QuotientGroup.eq.1 (Quotient.out_eq' _)⟩
  have hmul_off : ∀ g : G, s (g : G ⧸ N) * (off g : G) = g := fun g ↦ by simp [off]
  have hoff_mul : ∀ (g : G) (x : N), off (g * x) = off g * x := fun g x ↦
    Subtype.ext (by simp [off, QuotientGroup.mk_mul_of_mem g x.property, mul_assoc])
  let f₀ : G → A := fun g ↦ F (s (g : G ⧸ N)) + A.ρ (s (g : G ⧸ N)) (c (off g))
  have hf₀ : IsTransgressionLift A N c f₀ := by
    refine ⟨fun g x ↦ ?_, fun g x ↦ ?_⟩
    · simp only [f₀, hoff_mul, QuotientGroup.mk_mul_of_mem g x.property,
        (mem_cocycles₁_iff c).1 c.property (off g) x, map_add]
      change F (s _) + (A.ρ (s _) (A.ρ (off g) (c x)) + A.ρ (s _) (c (off g))) =
        (F (s _) + A.ρ (s _) (c (off g))) + A.ρ g (c x)
      rw [← rho_mul_apply, hmul_off]; abel
    · set t := s (g : G ⧸ N); set y := off g
      have hFt : A.ρ t (c (normalConjHom N t x)) - c x = A.ρ x (F t) - F t := hF t x
      have hinner : (mapCocycles₁ (MulAut.conj y⁻¹).toMonoidHom
          (innerConjResHom (Rep.res N.subtype A) y) c : N → A) (normalConjHom N t x) -
          c (normalConjHom N t x) = A.ρ (normalConjHom N t x : G) (c y) - c y :=
        congrFun (coe_mapCocycles₁_innerConj_sub (Rep.res N.subtype A) y c) (normalConjHom N t x)
      rw [TauCeti.groupCohomology.mapCocycles₁_apply, innerConjResHom_hom_apply] at hinner
      dsimp only [res_obj_ρ, MonoidHom.comp_apply, Subgroup.coe_subtype] at hinner
      have hcy : A.ρ y (c ((MulAut.conj y⁻¹).toMonoidHom (normalConjHom N t x))) =
          c (normalConjHom N t x) + A.ρ (normalConjHom N t x : G) (c y) - c y := by
        linear_combination (norm := abel) hinner
      change A.ρ g (c (normalConjHom N g x)) - c x = A.ρ x (F t + A.ρ t (c y)) - (F t + A.ρ t (c y))
      rw [← hmul_off g, show normalConjHom N (t * (y : G)) x =
        (MulAut.conj y⁻¹).toMonoidHom (normalConjHom N t x) by ext; simp [mul_assoc],
        rho_mul_apply, hcy, map_sub, map_add, map_add, ← rho_mul_apply, ← rho_mul_apply,
        show t * (normalConjHom N t x : G) = (x : G) * t by simp [← mul_assoc]]
      linear_combination (norm := abel) hFt
  exact ⟨fun g ↦ f₀ g - f₀ 1, sub_self _, hf₀.sub_apply_one⟩

end TransgressionLift

section TransgressionMap

variable {k G : Type u} [CommRing k] [Group G]

private noncomputable def h1ConjRepCocycle (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (y : conjInvariants A N 1) : cocycles₁ (Rep.res N.subtype A) :=
  ((ModuleCat.epi_iff_surjective (H1π (Rep.res N.subtype A))).1 inferInstance y.val).choose

private lemma h1ConjRepCocycle_spec (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]
    (y : conjInvariants A N 1) : H1π (Rep.res N.subtype A) (h1ConjRepCocycle A N y) = y.val :=
  ((ModuleCat.epi_iff_surjective (H1π (Rep.res N.subtype A))).1 inferInstance y.val).choose_spec

private lemma isTransgressionLift_chosenTransgressionLift (A : Rep.{u} k G) (N : Subgroup G)
    [N.Normal] (y : conjInvariants A N 1) :
    IsTransgressionLift A N (h1ConjRepCocycle A N y)
      (exists_isTransgressionLift _ (h1ConjRepCocycle_spec A N y ▸ y.property)).choose :=
  (exists_isTransgressionLift _ (h1ConjRepCocycle_spec A N y ▸ y.property)).choose_spec.2

/-- Underlying `k`-linear transgression map `conjInvariants A N 1 →ₗ[k] H²(G ⧸ N, A^N)`. -/
noncomputable def transgressionLinearMap (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    conjInvariants A N 1 →ₗ[k] groupCohomology (A.quotientToInvariants N) 2 where
  toFun y := H2π _ (isTransgressionLift_chosenTransgressionLift A N y).descendCocycle
  map_add' y₁ y₂ := by
    have h1 := isTransgressionLift_chosenTransgressionLift A N y₁
    have h2 := isTransgressionLift_chosenTransgressionLift A N y₂
    have hcob : ⇑(h1ConjRepCocycle A N (y₁ + y₂)) -
        (⇑(h1ConjRepCocycle A N y₁) + ⇑(h1ConjRepCocycle A N y₂)) ∈
        coboundaries₁ (Rep.res N.subtype A) := by
      change ⇑(h1ConjRepCocycle A N (y₁ + y₂)) -
        ⇑(h1ConjRepCocycle A N y₁ + h1ConjRepCocycle A N y₂) ∈ _
      rw [← H1π_eq_iff, map_add, h1ConjRepCocycle_spec, h1ConjRepCocycle_spec,
        h1ConjRepCocycle_spec, Submodule.coe_add]
    rw [(isTransgressionLift_chosenTransgressionLift A N (y₁ + y₂)).H2π_descendCocycle_eq
      (h1.add h2) hcob, h1.descendCocycle_add h2, map_add]
  map_smul' r y := by
    have h := isTransgressionLift_chosenTransgressionLift A N y
    have hcob : ⇑(h1ConjRepCocycle A N (r • y)) - r • ⇑(h1ConjRepCocycle A N y) ∈
        coboundaries₁ (Rep.res N.subtype A) := by
      change ⇑(h1ConjRepCocycle A N (r • y)) - ⇑(r • h1ConjRepCocycle A N y) ∈ _
      rw [← H1π_eq_iff, map_smul, h1ConjRepCocycle_spec, h1ConjRepCocycle_spec, SetLike.val_smul]
    dsimp only [RingHom.id_apply]
    rw [(isTransgressionLift_chosenTransgressionLift A N (r • y)).H2π_descendCocycle_eq
      (h.smul r) hcob, h.descendCocycle_smul r, map_smul]

/-- The `k`-linear transgression morphism `H¹(N, A)^{G ⧸ N} ⟶ H²(G ⧸ N, A^N)` in `ModuleCat k`. -/
noncomputable def transgression (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    ModuleCat.of k (conjInvariants A N 1) ⟶ groupCohomology (A.quotientToInvariants N) 2 :=
  ModuleCat.ofHom (transgressionLinearMap A N)

/-- Defining expression for `transgression`. -/
theorem transgression_def (A : Rep.{u} k G) (N : Subgroup G) [N.Normal] :
    transgression A N = ModuleCat.ofHom (transgressionLinearMap A N) := (rfl)

/-- Universal representative-and-lift formula for `transgression`: for any `c` representing `y.1`
and any lift `f : G → A` of `c`, `(transgression A N).hom y = H2π _ hf.descendCocycle`. -/
theorem transgression_eq_H2π {A : Rep.{u} k G} {N : Subgroup G} [N.Normal]
    (y : conjInvariants A N 1) (c : cocycles₁ (Rep.res N.subtype A))
    (hc : H1π (Rep.res N.subtype A) c = y.val) {f : G → A} (hf : IsTransgressionLift A N c f) :
    (transgression A N).hom y = H2π (A.quotientToInvariants N) hf.descendCocycle :=
  (isTransgressionLift_chosenTransgressionLift A N y).H2π_descendCocycle_eq hf <| by
    rw [← H1π_eq_iff, h1ConjRepCocycle_spec, hc]

/-- Uniqueness of the algebraic transgression morphism: any `ModuleCat k` morphism satisfying the
representative-and-lift formula for descended `2`-cocycles equals `transgression A N`. -/
theorem transgression_unique {A : Rep.{u} k G} {N : Subgroup G} [N.Normal]
    (L : ModuleCat.of k (conjInvariants A N 1) ⟶ groupCohomology (A.quotientToInvariants N) 2)
    (hL : ∀ (y : conjInvariants A N 1) (c : cocycles₁ (Rep.res N.subtype A)) {f : G → A},
      H1π (Rep.res N.subtype A) c = y.val → (hf : IsTransgressionLift A N c f) →
        L y = H2π (A.quotientToInvariants N) hf.descendCocycle) :
    L = transgression A N :=
  ModuleCat.hom_ext <| LinearMap.ext fun y ↦
    (hL y (h1ConjRepCocycle A N y) (h1ConjRepCocycle_spec A N y)
      (isTransgressionLift_chosenTransgressionLift A N y)).trans
      (transgression_eq_H2π y (h1ConjRepCocycle A N y) (h1ConjRepCocycle_spec A N y)
        (isTransgressionLift_chosenTransgressionLift A N y)).symm

private lemma descendCocycle_comp_hom_eq {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] {c : cocycles₁ (Rep.res N.subtype A)} {f : G → A}
    (hf : IsTransgressionLift A N c f) :
    (hf.comp_hom ψ).descendCocycle =
      (mapCocycles₂ (MonoidHom.id (G ⧸ N))
        ((Rep.quotientToInvariantsFunctor k N).map ψ :
          Rep.res (MonoidHom.id (G ⧸ N)) (A.quotientToInvariants N) ⟶
            B.quotientToInvariants N)).hom hf.descendCocycle := by
  let φ : Rep.res (MonoidHom.id (G ⧸ N)) (A.quotientToInvariants N) ⟶ B.quotientToInvariants N :=
    (Rep.quotientToInvariantsFunctor k N).map ψ
  refine IsTransgressionLift.cocycles₂_quotient_ext fun g h ↦ ?_
  have h2app := TauCeti.groupCohomology.mapCocycles₂_apply (MonoidHom.id (G ⧸ N)) φ
    hf.descendCocycle ((g : G ⧸ N), (h : G ⧸ N))
  have hcoe : (φ.hom (hf.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)))).val =
    ψ.hom (hf.descendCocycle ((g : G ⧸ N), (h : G ⧸ N))).val := rfl
  refine Eq.trans ?_ ((congrArg Subtype.val h2app).trans hcoe).symm
  rw [(hf.comp_hom ψ).coe_descendCocycle_apply_mk, hf.coe_descendCocycle_apply_mk]
  change B.ρ g (ψ.hom (f h)) - ψ.hom (f (g * h)) + ψ.hom (f g) =
    ψ.hom (A.ρ g (f h) - f (g * h) + f g)
  rw [map_add, map_sub, Rep.hom_comm_apply]

private lemma transgression_naturality_apply {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G)
    [N.Normal] (y : conjInvariants A N 1) :
    (transgression B N).hom
        (((Rep.invariantsFunctor k (G ⧸ N)).map (quotientCohomologyRepMap ψ N 1)).hom y) =
      (groupCohomology.map (MonoidHom.id (G ⧸ N))
        ((Rep.quotientToInvariantsFunctor k N).map ψ) 2).hom ((transgression A N).hom y) := by
  let c := h1ConjRepCocycle A N y
  have hc : H1π (Rep.res N.subtype A) c = y.val := h1ConjRepCocycle_spec A N y
  have hf := isTransgressionLift_chosenTransgressionLift A N y
  let yB : conjInvariants B N 1 :=
    ((Rep.invariantsFunctor k (G ⧸ N)).map (quotientCohomologyRepMap ψ N 1)).hom y
  let φ₁ : Rep.res (MonoidHom.id N) (Rep.res N.subtype A) ⟶ Rep.res N.subtype B :=
    (Rep.resFunctor N.subtype).map ψ
  let cB : cocycles₁ (Rep.res N.subtype B) := ⟨ψ.hom ∘ c, (hf.comp_hom ψ).mem_cocycles₁⟩
  have hcB : H1π (Rep.res N.subtype B) cB = yB.val := by
    have hyB : yB.val = (groupCohomology.map (MonoidHom.id N) φ₁ 1).hom y.val :=
      quotientCohomologyRepMap_hom_apply ψ N 1 y.val
    rw [hyB, ← hc]
    exact (congrArg (H1π (Rep.res N.subtype B)).hom
      (cocycles₁_ext fun x ↦
        (TauCeti.groupCohomology.mapCocycles₁_apply (MonoidHom.id N) φ₁ c x).symm)).trans
      (H1π_comp_map_apply (MonoidHom.id N) φ₁ c).symm
  let φ₂ : Rep.res (MonoidHom.id (G ⧸ N)) (A.quotientToInvariants N) ⟶
      B.quotientToInvariants N := (Rep.quotientToInvariantsFunctor k N).map ψ
  have hLHS : (transgression B N).hom yB = (H2π _).hom (hf.comp_hom ψ).descendCocycle :=
    transgression_eq_H2π yB cB hcB (hf.comp_hom ψ)
  have hRHS : (transgression A N).hom y = (H2π _).hom hf.descendCocycle :=
    transgression_eq_H2π y c hc hf
  refine hLHS.trans (Eq.trans ?_ (congrArg _ hRHS.symm))
  rw [descendCocycle_comp_hom_eq ψ N hf]
  exact (H2π_comp_map_apply (MonoidHom.id (G ⧸ N)) φ₂ hf.descendCocycle).symm

/-- Naturality of `transgression` with respect to `G`-equivariant morphisms `ψ : A ⟶ B` in
`Rep k G`. -/
@[reassoc]
theorem transgression_naturality {A B : Rep.{u} k G} (ψ : A ⟶ B) (N : Subgroup G) [N.Normal] :
    (Rep.invariantsFunctor k (G ⧸ N)).map (quotientCohomologyRepMap ψ N 1) ≫
        transgression B N =
      transgression A N ≫
        groupCohomology.map (MonoidHom.id (G ⧸ N))
          ((Rep.quotientToInvariantsFunctor k N).map ψ) 2 :=
  ModuleCat.hom_ext <| LinearMap.ext (transgression_naturality_apply ψ N)

end TransgressionMap

section FiveTermExact

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]

/-- Injectivity of degree-`1` inflation `H¹(G ⧸ N, A^N) ⟶ H¹(G, A)` on elements. -/
theorem H1InfRes_f_injective : Function.Injective (H1InfRes A N).f.hom :=
  (ModuleCat.mono_iff_injective (H1InfRes A N).f).1 inferInstance

/-- Inflation `(H1InfRes A N).f` followed by `resToConjInvariants A N 1` is zero. -/
@[reassoc]
theorem H1InfRes_f_comp_resToConjInvariants : (H1InfRes A N).f ≫ resToConjInvariants A N 1 = 0 := by
  rw [← cancel_mono (ModuleCat.ofHom (conjInvariants A N 1).subtype), Category.assoc,
    resToConjInvariants_comp_subtype, Limits.zero_comp]; exact (H1InfRes A N).zero

/-- First short complex `H¹(G ⧸ N, A^N) ⟶ H¹(G, A) ⟶ H¹(N, A)^{G ⧸ N}` of the five-term
sequence. -/
@[expose, simps]
noncomputable def fiveTermH1ShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (H1InfRes A N).f (resToConjInvariants A N 1)
    (H1InfRes_f_comp_resToConjInvariants A N)

/-- Exactness of the five-term sequence at `H¹(G, A)` in `LinearMap.range = LinearMap.ker` form. -/
theorem range_H1InfRes_f_eq_ker_resToConjInvariants :
    LinearMap.range (H1InfRes A N).f.hom = LinearMap.ker (resToConjInvariants A N 1).hom := by
  rw [(H1InfRes_exact A N).moduleCat_range_eq_ker]; ext x
  change (groupCohomology.map N.subtype (𝟙 (Rep.res N.subtype A)) 1).hom x = 0 ↔
    (resToConjInvariants A N 1).hom x = 0
  rw [Subtype.ext_iff, coe_resToConjInvariants_apply, ZeroMemClass.coe_zero]

/-- Categorical exactness of `fiveTermH1ShortComplex` at `H¹(G, A)`. -/
theorem fiveTermH1ShortComplex_exact : (fiveTermH1ShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (range_H1InfRes_f_eq_ker_resToConjInvariants A N)

/-- Restriction `H¹(G, A) ⟶ H¹(N, A)^{G ⧸ N}` followed by `transgression A N` is zero. -/
@[reassoc (attr := simp)]
theorem resToConjInvariants_comp_transgression :
    resToConjInvariants A N 1 ≫ transgression A N = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ ?_
  induction x using H1_induction_on with | @h c => ?_
  let y := (resToConjInvariants A N 1).hom (H1π A c)
  let cN : cocycles₁ (Rep.res N.subtype A) := mapCocycles₁ N.subtype (𝟙 (Rep.res N.subtype A)) c
  have hcN : H1π (Rep.res N.subtype A) cN = y.val := by
    rw [coe_resToConjInvariants_apply]
    exact (H1π_comp_map_apply N.subtype (𝟙 (Rep.res N.subtype A)) c).symm
  have hcN_fun : (cN : N → A) = c ∘ N.subtype :=
    funext (TauCeti.groupCohomology.mapCocycles₁_apply N.subtype (𝟙 (Rep.res N.subtype A)) c)
  have hf : IsTransgressionLift A N cN c := hcN_fun ▸ IsTransgressionLift.of_cocycles₁ c N
  change (transgression A N).hom y = 0
  rw [transgression_eq_H2π y cN hcN hf, hf.descendCocycle_eq_zero (cocycles₁.d₁₂_apply c), map_zero]

/-- Middle short complex `H¹(G, A) ⟶ H¹(N, A)^{G ⧸ N} ⟶ H²(G ⧸ N, A^N)` of the five-term
sequence. -/
@[expose, simps]
noncomputable def fiveTermConjInvariantsShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (resToConjInvariants A N 1) (transgression A N)
    (resToConjInvariants_comp_transgression A N)

/-- Exactness of the five-term sequence at `H¹(N, A)^{G ⧸ N}` (`range = ker`). -/
theorem range_resToConjInvariants_eq_ker_transgression :
    LinearMap.range (resToConjInvariants A N 1).hom = LinearMap.ker (transgression A N).hom := by
  refine le_antisymm ?_ fun y hy ↦ ?_
  · rintro _ ⟨x, rfl⟩; exact congr($(resToConjInvariants_comp_transgression A N).hom x)
  let c := h1ConjRepCocycle A N y
  have hc : H1π (Rep.res N.subtype A) c = y.val := h1ConjRepCocycle_spec A N y
  obtain ⟨f, hf1, hf⟩ := exists_isTransgressionLift c (hc ▸ y.property)
  rw [LinearMap.mem_ker, transgression_eq_H2π y c hc hf, H2π_eq_zero_iff] at hy
  rcases hy with ⟨e, he⟩
  have hde : ∀ g h : G, A.ρ g (e (h : G ⧸ N) : A) - (e ((g * h : G) : G ⧸ N) : A) +
      (e (g : G ⧸ N) : A) = d₁₂ A f (g, h) := fun g h ↦ by
    have hgh : (((A.quotientToInvariants N).ρ (g : G ⧸ N) (e (h : G ⧸ N)) -
        e ((g : G ⧸ N) * (h : G ⧸ N)) + e (g : G ⧸ N) : A.quotientToInvariants N) : A) =
        (hf.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)) : A) :=
      congrArg (fun w ↦ (w ((g : G ⧸ N), (h : G ⧸ N)) : A)) he
    simpa only [Submodule.coe_add, Submodule.coe_sub, ← QuotientGroup.mk_mul,
      Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
      LinearMap.restrict_apply, hf.coe_descendCocycle_apply_mk] using hgh
  have he1 : (e 1 : A) = 0 := by
    have h11 : A.ρ 1 (e 1 : A) - (e ((1 * 1 : G) : G ⧸ N) : A) + (e 1 : A) =
        A.ρ 1 (f 1) - f (1 * 1) + f 1 := hde 1 1
    rwa [map_one, Module.End.one_eq_id, LinearMap.id_apply, LinearMap.id_apply, mul_one,
      QuotientGroup.mk_one, hf1, sub_self, zero_add, sub_self, add_zero] at h11
  let z : G → A := fun g ↦ f g - (e (g : G ⧸ N) : A)
  have hz : z ∈ cocycles₁ A := (mem_cocycles₁_iff _).2 fun g h ↦ by
    have hgh : A.ρ g (e (h : G ⧸ N) : A) - (e ((g * h : G) : G ⧸ N) : A) + (e (g : G ⧸ N) : A) =
        A.ρ g (f h) - f (g * h) + f g := hde g h
    simp only [z, map_sub]; linear_combination (norm := abel) hgh
  refine ⟨H1π A ⟨z, hz⟩, Subtype.ext ?_⟩
  rw [coe_resToConjInvariants_apply, H1π_comp_map_apply N.subtype (𝟙 (Rep.res N.subtype A)) ⟨z, hz⟩,
    ← hc]
  congr 1; refine cocycles₁_ext fun x ↦ ?_
  rw [TauCeti.groupCohomology.mapCocycles₁_apply]; change z x = c x
  have hxmk : ((x : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff (x : G)).2 x.property
  simp only [z, hxmk, he1, sub_zero, hf.apply_coe, hf1, zero_add]

/-- Categorical exactness of `fiveTermConjInvariantsShortComplex` at `H¹(N, A)^{G ⧸ N}`. -/
theorem fiveTermConjInvariantsShortComplex_exact :
    (fiveTermConjInvariantsShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (range_resToConjInvariants_eq_ker_transgression A N)

/-- `transgression A N` followed by degree-`2` inflation `(HInfRes A N 2).f` is zero. -/
@[reassoc]
theorem transgression_comp_HInfRes_f : transgression A N ≫ (HInfRes A N 2).f = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun y ↦ ?_
  change (HInfRes A N 2).f.hom ((transgression A N).hom y) = 0
  rw [transgression_eq_H2π y (h1ConjRepCocycle A N y) (h1ConjRepCocycle_spec A N y)
    (isTransgressionLift_chosenTransgressionLift A N y)]
  exact (isTransgressionLift_chosenTransgressionLift A N y).HInfRes_f_H2π_descendCocycle

/-- Third short complex `H¹(N, A)^{G ⧸ N} ⟶ H²(G ⧸ N, A^N) ⟶ H²(G, A)` of the five-term
sequence. -/
@[expose, simps]
noncomputable def fiveTermH2QuotientShortComplex : ShortComplex (ModuleCat.{u} k) :=
  ShortComplex.mk (transgression A N) (HInfRes A N 2).f (transgression_comp_HInfRes_f A N)

/-- Exactness of the five-term sequence at `H²(G ⧸ N, A^N)` (`range = ker`). -/
theorem range_transgression_eq_ker_HInfRes_two_f :
    LinearMap.range (transgression A N).hom = LinearMap.ker (HInfRes A N 2).f.hom := by
  refine le_antisymm (by rintro _ ⟨y, rfl⟩; exact congr($(transgression_comp_HInfRes_f A N).hom y))
    fun x hx ↦ ?_
  induction x using H2_induction_on with | @h z => ?_
  rw [LinearMap.mem_ker] at hx
  have hmap := H2π_comp_map_apply (QuotientGroup.mk' N)
    (Rep.ofHom <| A.ρ.quotientToInvariants_lift N) z
  change (HInfRes A N 2).f.hom (H2π (A.quotientToInvariants N) z) = _ at hmap
  rw [hmap, H2π_eq_zero_iff] at hx
  rcases hx with ⟨f, hf⟩
  let a : A.quotientToInvariants N := z (1, 1)
  let f₀ : G → A := fun g ↦ f g - (a : A)
  have hd1 : ∀ g h : G, d₁₂ A f₀ (g, h) =
      (z ((g : G ⧸ N), (h : G ⧸ N)) : A) - A.ρ g (a : A) := fun g h ↦ by
    have hgh := congrFun hf (g, h); rw [TauCeti.groupCohomology.mapCocycles₂_apply] at hgh
    change A.ρ g (f h) - f (g * h) + f g = (z ((g : G ⧸ N), (h : G ⧸ N)) : A) at hgh
    change A.ρ g (f h - (a : A)) - (f (g * h) - (a : A)) + (f g - (a : A)) = _
    rw [map_sub]; linear_combination (norm := abel) hgh
  have hmk : ∀ x : N, ((x : G) : G ⧸ N) = 1 :=
      fun x ↦ (QuotientGroup.eq_one_iff (x : G)).2 x.property
  have hlift : IsTransgressionLift A N (f₀ ∘ N.subtype) f₀ :=
    IsTransgressionLift.of_d₁₂_apply_eq_zero
      (fun g x ↦ by
        rw [hd1, hmk, cocycles₂_map_one_snd z (g : G ⧸ N)]
        change ((A.quotientToInvariants N).ρ (g : G ⧸ N) a : A) - A.ρ g (a : A) = 0
        rw [Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
          LinearMap.restrict_apply, sub_self])
      (fun x g ↦ by
        rw [hd1, hmk, cocycles₂_map_one_fst z (g : G ⧸ N)]
        have ha : A.ρ (x : G) (a : A) = (a : A) := a.property x; rw [ha, sub_self])
  let c₀ : cocycles₁ (Rep.res N.subtype A) := ⟨f₀ ∘ N.subtype, hlift.mem_cocycles₁⟩
  refine ⟨⟨H1π (Rep.res N.subtype A) c₀, hlift.H1π_mem_conjInvariants⟩, ?_⟩
  rw [transgression_eq_H2π _ c₀ rfl hlift, H2π_eq_iff]
  refine ⟨fun _ ↦ -a, funext fun ⟨q, r⟩ ↦ ?_⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q; obtain ⟨h, rfl⟩ := QuotientGroup.mk_surjective r
  apply Subtype.ext
  change ((A.quotientToInvariants N).ρ (g : G ⧸ N) (-a) : A) - (-a : A) + (-a : A) =
    (hlift.descendCocycle ((g : G ⧸ N), (h : G ⧸ N)) : A) - (z ((g : G ⧸ N), (h : G ⧸ N)) : A)
  rw [hlift.coe_descendCocycle_apply_mk, hd1, map_neg, Submodule.coe_neg,
    Representation.ofQuotient_coe_apply, Representation.subrepresentation_apply,
    LinearMap.restrict_apply]; abel

/-- Categorical exactness of `fiveTermH2QuotientShortComplex` at `H²(G ⧸ N, A^N)`. -/
theorem fiveTermH2QuotientShortComplex_exact :
    (fiveTermH2QuotientShortComplex A N).Exact :=
  (ShortComplex.moduleCat_exact_iff_range_eq_ker _).2
    (range_transgression_eq_ker_HInfRes_two_f A N)

end FiveTermExact

section Corollaries

variable {k G : Type u} [CommRing k] [Group G] (A : Rep.{u} k G) (N : Subgroup G) [N.Normal]

/-- `transgression A N` is a monomorphism iff `resToConjInvariants A N 1 = 0`. -/
theorem mono_transgression_iff : Mono (transgression A N) ↔ resToConjInvariants A N 1 = 0 := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot,
    ← range_resToConjInvariants_eq_ker_transgression, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- Degree-`2` inflation `(HInfRes A N 2).f` is a monomorphism iff `transgression A N = 0`. -/
theorem mono_HInfRes_two_iff_transgression_eq_zero :
    Mono (HInfRes A N 2).f ↔ transgression A N = 0 := by
  rw [ModuleCat.mono_iff_injective, ← LinearMap.ker_eq_bot,
    ← range_transgression_eq_ker_HInfRes_two_f, LinearMap.range_eq_bot]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- Degree-`2` inflation `(HInfRes A N 2).f` is a monomorphism iff `resToConjInvariants A N 1` is
an epimorphism. -/
theorem mono_HInfRes_two_iff_epi_resToConjInvariants :
    Mono (HInfRes A N 2).f ↔ Epi (resToConjInvariants A N 1) := by
  rw [mono_HInfRes_two_iff_transgression_eq_zero, ModuleCat.epi_iff_surjective,
    ← LinearMap.range_eq_top, range_resToConjInvariants_eq_ker_transgression, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ congrArg ModuleCat.Hom.hom h, fun h ↦ ModuleCat.hom_ext h⟩

/-- `H²(G ⧸ N, A^N) ⟶ H²(G, A)` is a monomorphism when `conjInvariants A N 1` is a subsingleton. -/
theorem mono_HInfRes_two_of_subsingleton_conjInvariants
    [Subsingleton (conjInvariants A N 1)] : Mono (HInfRes A N 2).f := by
  rw [mono_HInfRes_two_iff_transgression_eq_zero]; ext x
  rw [Subsingleton.elim x 0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- `transgression A N` is an epimorphism iff degree-`2` inflation `(HInfRes A N 2).f` is zero. -/
theorem epi_transgression_iff : Epi (transgression A N) ↔ (HInfRes A N 2).f = 0 := by
  rw [ModuleCat.epi_iff_surjective, ← LinearMap.range_eq_top,
    range_transgression_eq_ker_HInfRes_two_f, LinearMap.ker_eq_top]
  exact ⟨fun h ↦ ModuleCat.hom_ext h, fun h ↦ congrArg ModuleCat.Hom.hom h⟩

/-- When `H¹(G, A) = 0` and `H²(G, A) = 0`, `transgression A N` is an isomorphism
`H¹(N, A)^{G ⧸ N} ≅ H²(G ⧸ N, A^N)` in `ModuleCat k`. -/
noncomputable def transgressionIsoOfIsZero
    (h1 : IsZero (groupCohomology A 1)) (h2 : IsZero (groupCohomology A 2)) :
    ModuleCat.of k (conjInvariants A N 1) ≅ groupCohomology (A.quotientToInvariants N) 2 := by
  have : Mono (transgression A N) := (mono_transgression_iff A N).2 (h1.eq_of_src _ _)
  have : Epi (transgression A N) := (epi_transgression_iff A N).2 (h2.eq_of_tgt _ _)
  have : IsIso (transgression A N) := isIso_of_mono_of_epi (transgression A N)
  exact asIso (transgression A N)

/-- Forward underlying morphism of `transgressionIsoOfIsZero`. -/
@[simp]
theorem transgressionIsoOfIsZero_hom
    (h1 : IsZero (groupCohomology A 1)) (h2 : IsZero (groupCohomology A 2)) :
    (transgressionIsoOfIsZero A N h1 h2).hom = transgression A N := (rfl)

/-- Unconditional multiplicative `Nat.card` identity along the five-term exact sequence
(`Nat.card` of an infinite type evaluates to `0`). -/
theorem natCard_H1_mul_natCard_H2_quotient :
    Nat.card (groupCohomology A 1) * Nat.card (groupCohomology (A.quotientToInvariants N) 2) =
      Nat.card (groupCohomology (A.quotientToInvariants N) 1) *
        Nat.card (conjInvariants A N 1) *
        Nat.card (LinearMap.range (HInfRes A N 2).f.hom) := by
  let f₀ := (H1InfRes A N).f.hom.toAddMonoidHom
  let f₁ := (resToConjInvariants A N 1).hom.toAddMonoidHom
  let f₂ := (transgression A N).hom.toAddMonoidHom
  let f₃ := (HInfRes A N 2).f.hom.toAddMonoidHom
  have h := AddMonoidHom.card_mul_card_mul_card_of_exact f₀ f₁ f₂ f₃.rangeRestrict
    (0 : f₃.range →+ Unit) (H1InfRes_f_injective A N)
    (by rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup,
      range_H1InfRes_f_eq_ker_resToConjInvariants])
    (by rw [← LinearMap.range_toAddSubgroup, ← LinearMap.ker_toAddSubgroup,
      range_resToConjInvariants_eq_ker_transgression])
    (by rw [AddMonoidHom.ker_rangeRestrict, ← LinearMap.range_toAddSubgroup,
      ← LinearMap.ker_toAddSubgroup, range_transgression_eq_ker_HInfRes_two_f])
    (by rw [AddMonoidHom.range_eq_top.2 (AddMonoidHom.rangeRestrict_surjective _), eq_comm,
      AddMonoidHom.ker_eq_top_iff]) (fun _ ↦ ⟨0, Subsingleton.elim _ _⟩)
  have hunit : Nat.card Unit = 1 := Nat.card_unique
  have hrange : Nat.card f₃.range = Nat.card (LinearMap.range (HInfRes A N 2).f.hom) := rfl
  rw [hunit, mul_one, hrange] at h; exact h.symm

/-- Multiplicative `Nat.card` identity along the five-term sequence when `Subsingleton H²(G, A)`. -/
theorem natCard_H1_mul_natCard_H2_quotient_of_subsingleton [Subsingleton (groupCohomology A 2)] :
    Nat.card (groupCohomology A 1) * Nat.card (groupCohomology (A.quotientToInvariants N) 2) =
      Nat.card (groupCohomology (A.quotientToInvariants N) 1) *
        Nat.card (conjInvariants A N 1) := by
  have : Unique (LinearMap.range (HInfRes A N 2).f.hom) :=
    ⟨⟨0⟩, fun a ↦ Subtype.ext (@Subsingleton.elim (groupCohomology A 2) inferInstance a.val 0)⟩
  have hsub : Nat.card (LinearMap.range (HInfRes A N 2).f.hom) = 1 := Nat.card_unique
  rw [natCard_H1_mul_natCard_H2_quotient A N, hsub, mul_one]

end Corollaries

section Finrank

variable {K G : Type u} [Field K] [Group G] (A : Rep.{u} K G) (N : Subgroup G) [N.Normal]

/-- Finite-dimensional `Module.finrank` alternating-sum identity along the five-term exact
sequence over a field `K`, guarded by explicit `[Module.Finite K ...]` hypotheses on every term. -/
theorem finrank_H1_add_finrank_H2_quotient
    [Module.Finite K (groupCohomology (A.quotientToInvariants N) 1)]
    [Module.Finite K (groupCohomology A 1)] [Module.Finite K (conjInvariants A N 1)]
    [Module.Finite K (groupCohomology (A.quotientToInvariants N) 2)] :
    Module.finrank K (groupCohomology A 1) +
        Module.finrank K (groupCohomology (A.quotientToInvariants N) 2) =
      Module.finrank K (groupCohomology (A.quotientToInvariants N) 1) +
        Module.finrank K (conjInvariants A N 1) +
        Module.finrank K (LinearMap.range (HInfRes A N 2).f.hom) := by
  let φ₀ : groupCohomology (A.quotientToInvariants N) 1 →ₗ[K] groupCohomology A 1 :=
    (H1InfRes A N).f.hom
  let φ₁ : groupCohomology A 1 →ₗ[K] conjInvariants A N 1 := (resToConjInvariants A N 1).hom
  let φ₂ : conjInvariants A N 1 →ₗ[K] groupCohomology (A.quotientToInvariants N) 2 :=
    (transgression A N).hom
  let φ₃ : groupCohomology (A.quotientToInvariants N) 2 →ₗ[K] groupCohomology A 2 :=
    (HInfRes A N 2).f.hom
  have h0 := φ₀.finrank_range_add_finrank_ker
  have h0k : LinearMap.ker φ₀ = ⊥ := LinearMap.ker_eq_bot.2 (H1InfRes_f_injective A N)
  rw [h0k, finrank_bot, add_zero] at h0
  have h1 := φ₁.finrank_range_add_finrank_ker; have h2 := φ₂.finrank_range_add_finrank_ker
  have h3 := φ₃.finrank_range_add_finrank_ker
  have he1 : LinearMap.ker φ₁ = LinearMap.range φ₀ :=
    (range_H1InfRes_f_eq_ker_resToConjInvariants A N).symm
  have he2 : LinearMap.ker φ₂ = LinearMap.range φ₁ :=
    (range_resToConjInvariants_eq_ker_transgression A N).symm
  have he3 : LinearMap.ker φ₃ = LinearMap.range φ₂ :=
    (range_transgression_eq_ker_HInfRes_two_f A N).symm
  rw [he1, h0] at h1; rw [he2] at h2; rw [he3] at h3
  change Module.finrank K (groupCohomology A 1) +
      Module.finrank K (groupCohomology (A.quotientToInvariants N) 2) =
    Module.finrank K (groupCohomology (A.quotientToInvariants N) 1) +
      Module.finrank K (conjInvariants A N 1) + Module.finrank K (LinearMap.range φ₃)
  omega

end Finrank

section Witnesses

/-- Multiplicative cyclic group `C₄ = Multiplicative (ZMod 4)` of order `4`. -/
abbrev CyclicFour : Type := Multiplicative (ZMod 4)

namespace CyclicFour

/-- `CyclicFour` is a nontrivial group. -/
instance instNontrivial : Nontrivial CyclicFour := ⟨Multiplicative.ofAdd 1, 1, by decide⟩

/-- Surjective group homomorphism `C₄ →* C₂` reducing modulo `2`. -/
def modTwoHom : CyclicFour →* Multiplicative (ZMod 2) where
  toFun g := Multiplicative.ofAdd (g.toAdd.val : ZMod 2)
  map_one' := rfl
  map_mul' x y := by revert x y; decide

/-- Evaluation of `modTwoHom` on `g : CyclicFour`. -/
@[simp, grind =] theorem modTwoHom_apply (g : CyclicFour) :
    modTwoHom g = Multiplicative.ofAdd (g.toAdd.val : ZMod 2) := (rfl)

/-- Unique order-`2` normal subgroup `C₂ ≤ C₄`. -/
abbrev evenSubgroup : Subgroup CyclicFour := modTwoHom.ker

/-- Membership characterization of `evenSubgroup` in `CyclicFour`. Tagged `@[simp high]` so it
fires before `MonoidHom.mem_ker` (`simpNF`). -/
@[simp high, grind =] theorem mem_evenSubgroup_iff (g : CyclicFour) :
    g ∈ evenSubgroup ↔ (g.toAdd.val : ZMod 2) = 0 := by
  simp [MonoidHom.mem_ker, modTwoHom_apply]

/-- Trivial `𝔽₂`-linear representation of `C₄` on `𝔽₂ = ZMod 2`. -/
noncomputable abbrev f2Rep : Rep (ZMod 2) CyclicFour := Rep.trivial (ZMod 2) CyclicFour (ZMod 2)

private def evenChar : Additive evenSubgroup →+ ZMod 2 where
  toFun n := if n.toMul.val.toAdd = 0 then 0 else 1
  map_zero' := rfl
  map_add' x y := by
    rw [show (x + y).toMul = x.toMul * y.toMul from toMul_add x y]
    obtain ⟨gx, hgx⟩ := x.toMul; obtain ⟨gy, hgy⟩ := y.toMul
    change (if (gx * gy).toAdd = 0 then (0 : ZMod 2) else 1) =
      (if gx.toAdd = 0 then 0 else 1) + (if gy.toAdd = 0 then 0 else 1)
    revert gx gy hgx hgy; decide

private noncomputable def evenCocycle : cocycles₁ (Rep.res evenSubgroup.subtype f2Rep) :=
  ⟨fun x ↦ evenChar (Additive.ofMul x), (mem_cocycles₁_iff _).2 fun x y ↦ by
    have hρ : (Rep.res evenSubgroup.subtype f2Rep).ρ x (evenChar (Additive.ofMul y)) =
        evenChar (Additive.ofMul y) := rfl
    rw [hρ, ofMul_mul, map_add, add_comm]⟩

private def liftFun (g : CyclicFour) : ZMod 2 := (g.toAdd.val / 2 : ℕ)

private lemma isTransgressionLift_liftFun :
    IsTransgressionLift f2Rep evenSubgroup evenCocycle liftFun := by
  refine ⟨fun g ⟨gx, hgx⟩ ↦ ?_, fun g x ↦ ?_⟩
  · have hρ : f2Rep.ρ g (evenCocycle ⟨gx, hgx⟩) =
        evenChar (Additive.ofMul (⟨gx, hgx⟩ : evenSubgroup)) := rfl
    rw [hρ]; change liftFun (g * gx) = liftFun g + (if gx.toAdd = 0 then 0 else 1)
    revert g gx hgx; decide
  · rw [show normalConjHom evenSubgroup g x = x by ext; simp [mul_comm]]
    change evenCocycle x - evenCocycle x = liftFun g - liftFun g; rw [sub_self, sub_self]

/-- For `(C₄, C₂, 𝔽₂)` with trivial `𝔽₂`-coefficients, `transgression f2Rep evenSubgroup ≠ 0`. -/
theorem transgression_ne_zero : transgression f2Rep evenSubgroup ≠ 0 := fun hzero ↦ by
  let y : conjInvariants f2Rep evenSubgroup 1 :=
    ⟨H1π _ evenCocycle, isTransgressionLift_liftFun.H1π_mem_conjInvariants⟩
  have hy0 : (transgression f2Rep evenSubgroup).hom y = 0 := by
    rw [hzero, ModuleCat.hom_zero, LinearMap.zero_apply]
  rw [transgression_eq_H2π y evenCocycle rfl isTransgressionLift_liftFun, H2π_eq_zero_iff] at hy0
  rcases hy0 with ⟨b, hb⟩
  let q : CyclicFour ⧸ evenSubgroup := (Multiplicative.ofAdd 1 : CyclicFour)
  have hq2 : q * q = 1 := by
    change ((Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1 : CyclicFour) :
      CyclicFour ⧸ evenSubgroup) = 1; rw [QuotientGroup.eq_one_iff]; decide
  have hb0 : (b 1 : ZMod 2) - (b (1 * 1) : ZMod 2) + (b 1 : ZMod 2) =
      d₁₂ f2Rep liftFun (1, 1) := congrArg (fun w ↦ (w (1, 1) : ZMod 2)) hb
  have hb1 : (b q : ZMod 2) - (b (q * q) : ZMod 2) + (b q : ZMod 2) =
      d₁₂ f2Rep liftFun (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) :=
    congrArg (fun w ↦ (w (q, q) : ZMod 2)) hb
  have hd0 : d₁₂ f2Rep liftFun (1, 1) = (0 : ZMod 2) :=
    (by decide : liftFun 1 - liftFun (1 * 1) + liftFun 1 = 0)
  have hd1 : d₁₂ f2Rep liftFun (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1) = (1 : ZMod 2) :=
    (by decide : liftFun (Multiplicative.ofAdd 1) -
      liftFun (Multiplicative.ofAdd 1 * Multiplicative.ofAdd 1) +
      liftFun (Multiplicative.ofAdd 1) = 1)
  rw [mul_one, sub_self, zero_add, hd0] at hb0
  rw [hq2, hd1, hb0, sub_zero, (by decide : ∀ u : ZMod 2, u + u = 0) (b q)] at hb1
  exact zero_ne_one hb1

/-- For `(C₄, C₂, 𝔽₂)`, `conjInvariants f2Rep evenSubgroup 1` is nontrivial. -/
theorem nontrivial_conjInvariants : Nontrivial (conjInvariants f2Rep evenSubgroup 1) := by
  by_contra h; rw [not_nontrivial_iff_subsingleton] at h
  exact transgression_ne_zero <| ModuleCat.hom_ext <| LinearMap.ext fun y ↦ by
    rw [h.elim y 0, map_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- For `(C₄, C₂, 𝔽₂)`, the restricted restriction map `H¹(C₄, 𝔽₂) ⟶ H¹(C₂, 𝔽₂)^{C₄/C₂}` is `0`. -/
theorem resToConjInvariants_eq_zero : resToConjInvariants f2Rep evenSubgroup 1 = 0 := by
  refine ModuleCat.hom_ext <| LinearMap.ext fun x ↦ Subtype.ext ?_
  induction x using H1_induction_on with | @h c => ?_
  change ((resToConjInvariants f2Rep evenSubgroup 1).hom (H1π f2Rep c)).val = 0
  rw [coe_resToConjInvariants_apply,
    H1π_comp_map_apply evenSubgroup.subtype (𝟙 (Rep.res evenSubgroup.subtype f2Rep)) c]
  have hc0 : mapCocycles₁ evenSubgroup.subtype (𝟙 (Rep.res evenSubgroup.subtype f2Rep)) c = 0 :=
    cocycles₁_ext fun u ↦ by
      change (mapCocycles₁ evenSubgroup.subtype (𝟙 (Rep.res evenSubgroup.subtype f2Rep)) c :
        evenSubgroup → ZMod 2) u = 0
      rw [TauCeti.groupCohomology.mapCocycles₁_apply]; change c (u : CyclicFour) = 0
      let g : CyclicFour := Multiplicative.ofAdd (if u.val.toAdd = 0 then 0 else 1)
      have hg : (u : CyclicFour) = g * g := by
        rcases u with ⟨gu, hgu⟩; dsimp only [g]; revert gu hgu; decide
      rw [hg, cocycles₁_map_mul_of_isTrivial c g g]
      exact (by decide : ∀ v : ZMod 2, v + v = 0) (c g)
  rw [hc0, map_zero]

/-- For `(C₄, C₂, 𝔽₂)`, `transgression f2Rep evenSubgroup` is a monomorphism. -/
theorem mono_transgression : Mono (transgression f2Rep evenSubgroup) :=
  (mono_transgression_iff f2Rep evenSubgroup).2 resToConjInvariants_eq_zero

end CyclicFour

/-- On `DihedralThree = C₃ ⋊ C₂` with normal subgroup `C₃` and trivial `ZMod 3` coefficients,
`H¹(C₃, ZMod 3)` is non-zero while `H¹(C₃, ZMod 3)^{C₂} = ⊥`, so degree-`2` inflation is mono. -/
theorem DihedralThree.not_isZero_H1_and_mono_HInfRes_two :
    ¬ IsZero (groupCohomology
        (Rep.res DihedralThree.normalSubgroup.subtype DihedralThree.trivialRep) 1) ∧
      conjInvariants DihedralThree.trivialRep DihedralThree.normalSubgroup 1 = ⊥ ∧
      Mono (HInfRes DihedralThree.trivialRep DihedralThree.normalSubgroup 2).f :=
  ⟨fun hiz ↦ DihedralThree.h1Gen_ne_zero (congr($(hiz.eq_of_src (𝟙 _) 0).hom DihedralThree.h1Gen)),
    DihedralThree.conjInvariants_eq_bot,
    mono_HInfRes_two_of_subsingleton_conjInvariants
      DihedralThree.trivialRep DihedralThree.normalSubgroup⟩

/-- Non-vacuity witness for `transgression`: for `G = Multiplicative (ZMod 4)`, `N` its order-`2`
subgroup, `k = ZMod 2`, and trivial coefficients `A = ZMod 2`, `transgression A N ≠ 0`. -/
theorem exists_transgression_ne_zero :
    ∃ (k G : Type) (_ : CommRing k) (_ : Nontrivial k) (_ : Group G) (_ : Nontrivial G)
      (N : Subgroup G) (_ : N.Normal) (A : Rep k G), transgression A N ≠ 0 :=
  ⟨ZMod 2, CyclicFour, inferInstance, inferInstance, inferInstance, inferInstance,
    CyclicFour.evenSubgroup, inferInstance, CyclicFour.f2Rep, CyclicFour.transgression_ne_zero⟩

/-- Sharpness witness for `mono_HInfRes_two_of_subsingleton_conjInvariants` on `C₃ ⋊ C₂`. -/
theorem exists_subsingleton_conjInvariants_of_not_isZero_H1 :
    ∃ (G : Type) (_ : Group G) (_ : Nontrivial G) (N : Subgroup G) (_ : N.Normal) (A : Rep ℤ G),
      ¬ IsZero (groupCohomology (Rep.res N.subtype A) 1) ∧
        Subsingleton (conjInvariants A N 1) ∧ Mono (HInfRes A N 2).f :=
  ⟨DihedralThree, inferInstance, inferInstance, DihedralThree.normalSubgroup, inferInstance,
    DihedralThree.trivialRep, DihedralThree.not_isZero_H1_and_mono_HInfRes_two.1, inferInstance,
    DihedralThree.not_isZero_H1_and_mono_HInfRes_two.2.2⟩

end Witnesses

end groupCohomology

end
