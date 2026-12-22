module

public import PaperLib.Algebra.Bialgebra.Subbialgebra.Field
public import Mathlib.RingTheory.HopfAlgebra.MonoidAlgebra
public import TauCeti.Algebra.HopfAlgebra.Subalgebra

import TauCeti.Algebra.HopfAlgebra.Basic

/-!
# Hopf Subbialgebras, Intrinsic Antipodes, and Lattice Closure over a Field

This module develops Hopf subbialgebras over a field `K`: intrinsic antipode existence
(`TauCeti.Subbialgebra.AdmitsAntipode`), ambient antipode invariance
(`TauCeti.Subbialgebra.IsHopfSubbialgebra`) bridged directly to `Subalgebra.IsHopfSubalgebra`,
agreement of induced and ambient antipodes, closure under joins, intersections, and images of
bialgebra morphisms from Hopf algebras, and positive/negative Laurent algebra witnesses inside
`AddMonoidAlgebra ℚ ℤ`.

## Main declarations

- `TauCeti.Subbialgebra.AdmitsAntipode`, `TauCeti.Subbialgebra.IsHopfSubbialgebra`,
  `TauCeti.Subbialgebra.isHopfSubbialgebra_iff_isHopfSubalgebra`,
  `TauCeti.Subbialgebra.admitsAntipode_iff_isHopfSubbialgebra`,
  `TauCeti.Subbialgebra.IsHopfSubbialgebra.hopfAlgebra`, `TauCeti.Subbialgebra.coe_antipode`:
  intrinsic and ambient Hopf subbialgebra predicates and induced Hopf algebra structures.
- `TauCeti.Subbialgebra.IsHopfSubbialgebra.sSup`, `TauCeti.Subbialgebra.IsHopfSubbialgebra.sInf`,
  `BialgHom.isHopfSubbialgebra_rangeBialg`, `BialgHom.isHopfSubbialgebra_iSup_rangeBialg`:
  complete-lattice and morphism-image closure of Hopf subbialgebras.
- `TauCeti.Subbialgebra.evenLaurentSubbialgebra_lt_top`,
  `TauCeti.Subbialgebra.isHopfSubbialgebra_evenLaurentSubbialgebra`,
  `TauCeti.Subbialgebra.not_isHopfSubbialgebra_natLaurentSubbialgebra`: positive and negative
  Laurent algebra witnesses inside `AddMonoidAlgebra ℚ ℤ`.
-/

public section

/-! ### Hopf subbialgebras, intrinsic antipodes, and closure under joins and intersections -/

section HopfSubbialgebras

open WithConv
open scoped TensorProduct

universe u v w

variable {K : Type u} [Field K] {B : Type v} [Ring B]

namespace TauCeti.Subbialgebra

/-- Intrinsic predicate asserting that a bundled subbialgebra `S` of a `K`-bialgebra `B` admits a
two-sided convolution inverse of `LinearMap.id`, making `S` a `K`-Hopf algebra. -/
def AdmitsAntipode [Bialgebra K B] (S : Subbialgebra K B) : Prop :=
  ∃ σ : S →ₗ[K] S, toConv σ * toConv LinearMap.id = 1 ∧ toConv LinearMap.id * toConv σ = 1

/-- Definitional unfolding of `Subbialgebra.AdmitsAntipode`. -/
@[grind =]
theorem admitsAntipode_iff [Bialgebra K B] (S : Subbialgebra K B) :
    S.AdmitsAntipode ↔
      ∃ σ : S →ₗ[K] S, toConv σ * toConv LinearMap.id = 1 ∧ toConv LinearMap.id * toConv σ = 1 :=
  Iff.rfl

/-- Construct a `HopfAlgebra K S` structure from `S.AdmitsAntipode`. -/
@[instance_reducible]
noncomputable def AdmitsAntipode.hopfAlgebra [Bialgebra K B]
    {S : Subbialgebra K B} (hS : S.AdmitsAntipode) : HopfAlgebra K S :=
  HopfAlgebra.ofConvInverse hS.choose hS.choose_spec.1 hS.choose_spec.2

/-- Ambient predicate asserting that a bundled subbialgebra `S` of a `K`-Hopf algebra `B` is
invariant under `HopfAlgebra.antipode K`. -/
def IsHopfSubbialgebra [HopfAlgebraStruct K B] (S : Subbialgebra K B) : Prop :=
  ∀ ⦃x : B⦄, x ∈ S → HopfAlgebra.antipode K x ∈ S

/-- Definitional unfolding of `Subbialgebra.IsHopfSubbialgebra`. -/
@[grind =]
theorem isHopfSubbialgebra_iff [HopfAlgebraStruct K B] (S : Subbialgebra K B) :
    S.IsHopfSubbialgebra ↔ ∀ ⦃x : B⦄, x ∈ S → HopfAlgebra.antipode K x ∈ S :=
  Iff.rfl

/-- Direct equivalence between `TauCeti.Subbialgebra.IsHopfSubbialgebra` and Layer 2's
`Subalgebra.IsHopfSubalgebra` on `S.toSubalgebra`. -/
theorem isHopfSubbialgebra_iff_isHopfSubalgebra [HopfAlgebra K B] (S : Subbialgebra K B) :
    S.IsHopfSubbialgebra ↔ S.toSubalgebra.IsHopfSubalgebra :=
  ⟨fun hS ↦ ⟨(Subalgebra.isSubbialgebra_iff S.toSubalgebra).mp S.isSubbialgebra, hS⟩,
    fun hA ↦ hA.antipode_mem⟩

/-- Restriction `S →ₗ[K] S` of `HopfAlgebra.antipode K` to a Hopf subbialgebra `S`. -/
noncomputable def IsHopfSubbialgebra.antipodeLinearMap [HopfAlgebraStruct K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) : S →ₗ[K] S where
  toFun x := ⟨HopfAlgebra.antipode K (x : B), hS x.property⟩
  map_add' x y := Subtype.ext (map_add (HopfAlgebra.antipode K) (x : B) (y : B))
  map_smul' r x := Subtype.ext (map_smul (HopfAlgebra.antipode K) r (x : B))

/-- Coercing `hS.antipodeLinearMap x` back to `B` equals `HopfAlgebra.antipode K (x : B)`. -/
@[simp, grind =]
theorem IsHopfSubbialgebra.coe_antipodeLinearMap_apply [HopfAlgebraStruct K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) (x : S) :
    (hS.antipodeLinearMap x : B) = HopfAlgebra.antipode K (x : B) := (rfl)

private lemma IsHopfSubbialgebra.antipodeLinearMap_mul_id [HopfAlgebra K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) :
    toConv hS.antipodeLinearMap * toConv LinearMap.id = 1 := by
  have hsub : S.subtypeBialgHom.toLinearMap = S.val.toLinearMap := by
    ext y; exact S.subtypeBialgHom_apply y
  have hcomp : S.val.toLinearMap.comp hS.antipodeLinearMap =
      (HopfAlgebra.antipode K).comp S.val.toLinearMap := by ext x; rfl
  apply WithConv.ext; ext x
  have hL := LinearMap.congr_fun
    (LinearMap.algHom_comp_convMul_distrib S.val (toConv hS.antipodeLinearMap)
      (toConv LinearMap.id)) x
  have hR := LinearMap.congr_fun
    (LinearMap.convMul_comp_coalgHom_distrib
      (toConv (HopfAlgebra.antipode K (A := B))) (toConv LinearMap.id)
      S.subtypeBialgHom.toCoalgHom) x
  change (S.val.toLinearMap.comp (toConv hS.antipodeLinearMap * toConv LinearMap.id).ofConv) x =
    S.val ((1 : WithConv (S →ₗ[K] S)).ofConv x)
  rw [hL, hcomp]
  have hR' : ((toConv ((HopfAlgebra.antipode K).comp S.val.toLinearMap) *
      toConv (S.val.toLinearMap.comp LinearMap.id)).ofConv) x =
      ((toConv (HopfAlgebra.antipode K (A := B)) *
        toConv LinearMap.id).ofConv.comp S.subtypeBialgHom.toLinearMap) x := by
    simpa only [WithConv.ofConv_toConv, hsub, LinearMap.comp_id, LinearMap.id_comp] using hR.symm
  rw [hR', LinearMap.antipode_mul_id]; simp

private lemma IsHopfSubbialgebra.id_mul_antipodeLinearMap [HopfAlgebra K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) :
    toConv LinearMap.id * toConv hS.antipodeLinearMap = 1 := by
  have hsub : S.subtypeBialgHom.toLinearMap = S.val.toLinearMap := by
    ext y; exact S.subtypeBialgHom_apply y
  have hcomp : S.val.toLinearMap.comp hS.antipodeLinearMap =
      (HopfAlgebra.antipode K).comp S.val.toLinearMap := by ext x; rfl
  apply WithConv.ext; ext x
  have hL := LinearMap.congr_fun
    (LinearMap.algHom_comp_convMul_distrib S.val (toConv LinearMap.id)
      (toConv hS.antipodeLinearMap)) x
  have hR := LinearMap.congr_fun
    (LinearMap.convMul_comp_coalgHom_distrib
      (toConv LinearMap.id) (toConv (HopfAlgebra.antipode K (A := B)))
      S.subtypeBialgHom.toCoalgHom) x
  change (S.val.toLinearMap.comp (toConv LinearMap.id * toConv hS.antipodeLinearMap).ofConv) x =
    S.val ((1 : WithConv (S →ₗ[K] S)).ofConv x)
  rw [hL, hcomp]
  have hR' : ((toConv (S.val.toLinearMap.comp LinearMap.id) *
      toConv ((HopfAlgebra.antipode K).comp S.val.toLinearMap)).ofConv) x =
      ((toConv LinearMap.id *
        toConv (HopfAlgebra.antipode K (A := B))).ofConv.comp S.subtypeBialgHom.toLinearMap) x := by
    simpa only [WithConv.ofConv_toConv, hsub, LinearMap.comp_id, LinearMap.id_comp] using hR.symm
  rw [hR', LinearMap.id_mul_antipode]; simp

/-- Induced `HopfAlgebra K S` structure on a Hopf subbialgebra `S` of `B`. -/
@[instance_reducible]
noncomputable def IsHopfSubbialgebra.hopfAlgebra [HopfAlgebra K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) : HopfAlgebra K S :=
  HopfAlgebra.ofConvInverse hS.antipodeLinearMap
    hS.antipodeLinearMap_mul_id hS.id_mul_antipodeLinearMap

/-- For any `HopfAlgebra K S` structure extending `S.instBialgebra` on `S : Subbialgebra K B`, the
antipode on `S` agrees with the ambient antipode of `B` via `BialgHomClass.map_antipode`. -/
theorem coe_antipode [HopfAlgebra K B] (S : Subbialgebra K B)
    [inst : HopfAlgebra K S] (hinst : inst.toBialgebra = S.instBialgebra) (x : S) :
    ((HopfAlgebra.antipode K x : S) : B) = HopfAlgebra.antipode K (x : B) := by
  have hb : ∀ {A₁ : Type v} [Semiring A₁] [hH : HopfAlgebra K A₁] {bA : Bialgebra K A₁}
      (h : hH.toBialgebra = bA)
      (f : @BialgHom K A₁ B _ _ bA.toAlgebra _ _ bA.toCoalgebraStruct _) (a : A₁),
      f (HopfAlgebra.antipode K a) = HopfAlgebra.antipode K (f a) := by
    intro A₁ _ hH bA h f a; subst h
    exact BialgHomClass.map_antipode f a
  simpa only [subtypeBialgHom_apply] using hb hinst S.subtypeBialgHom x

/-- Coercing the antipode of `IsHopfSubbialgebra.hopfAlgebra` back to `B` recovers the ambient
antipode on `B`. -/
@[simp, grind =]
theorem IsHopfSubbialgebra.coe_hopfAlgebra_antipode [HopfAlgebra K B]
    {S : Subbialgebra K B} (hS : S.IsHopfSubbialgebra) (x : S) :
    (let _ : HopfAlgebra K S := hS.hopfAlgebra; (HopfAlgebra.antipode K x : B)) =
      HopfAlgebra.antipode K (x : B) := by
  let _ : HopfAlgebra K S := hS.hopfAlgebra
  exact S.coe_antipode rfl x

/-- Inside a `K`-Hopf algebra `B`, a subbialgebra `S` admits an intrinsic antipode if and only if
`S` is a Hopf subbialgebra of `B`. -/
theorem admitsAntipode_iff_isHopfSubbialgebra [HopfAlgebra K B] (S : Subbialgebra K B) :
    S.AdmitsAntipode ↔ S.IsHopfSubbialgebra := by
  refine ⟨fun hS x hx ↦ ?_, fun hS ↦ ?_⟩
  · let _ : HopfAlgebra K S := hS.hopfAlgebra
    rw [← S.coe_antipode rfl ⟨x, hx⟩]
    exact (HopfAlgebra.antipode K (⟨x, hx⟩ : S)).property
  · exact ⟨hS.antipodeLinearMap, hS.antipodeLinearMap_mul_id, hS.id_mul_antipodeLinearMap⟩

namespace IsHopfSubbialgebra

variable [HopfAlgebra K B]

private def antipodePreimageSubalgebra (T : Subalgebra K B) : Subalgebra K B where
  carrier := {x : B | HopfAlgebra.antipode K x ∈ T}
  mul_mem' {a b} ha hb := by
    change HopfAlgebra.antipode K (a * b) ∈ T
    rw [HopfAlgebra.antipode_mul_antidistrib]; exact T.mul_mem hb ha
  one_mem' := by
    change HopfAlgebra.antipode K (1 : B) ∈ T
    rw [HopfAlgebra.antipode_one]; exact T.one_mem
  add_mem' {a b} ha hb := by
    change HopfAlgebra.antipode K (a + b) ∈ T; rw [map_add]; exact T.add_mem ha hb
  zero_mem' := by
    change HopfAlgebra.antipode K (0 : B) ∈ T; rw [map_zero]; exact T.zero_mem
  algebraMap_mem' r := by
    change HopfAlgebra.antipode K (algebraMap K B r) ∈ T
    rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
      ← Algebra.algebraMap_eq_smul_one]
    exact T.algebraMap_mem r

/-- The bottom subbialgebra `⊥ = K · 1_B` of a `K`-Hopf algebra is a Hopf subbialgebra. -/
theorem bot : (⊥ : Subbialgebra K B).IsHopfSubbialgebra := by
  rintro _ ⟨r, rfl⟩
  change HopfAlgebra.antipode K (algebraMap K B r) ∈ (⊥ : Subalgebra K B)
  rw [Algebra.algebraMap_eq_smul_one, map_smul, HopfAlgebra.antipode_one,
    ← Algebra.algebraMap_eq_smul_one]
  exact ⟨r, rfl⟩

/-- The top subbialgebra `⊤ = B` of a `K`-Hopf algebra is a Hopf subbialgebra. -/
theorem top : (⊤ : Subbialgebra K B).IsHopfSubbialgebra := fun _ _ ↦ trivial

/-- The binary join `S₁ ⊔ S₂` of two Hopf subbialgebras is a Hopf subbialgebra. -/
theorem sup {S₁ S₂ : Subbialgebra K B}
    (h₁ : S₁.IsHopfSubbialgebra) (h₂ : S₂.IsHopfSubbialgebra) :
    (S₁ ⊔ S₂).IsHopfSubbialgebra := by
  change (S₁ ⊔ S₂).toSubalgebra ≤ antipodePreimageSubalgebra (S₁ ⊔ S₂).toSubalgebra
  rw [toSubalgebra_sup, Algebra.sup_def, Algebra.adjoin_le_iff]
  rintro x (hx | hx)
  · exact Algebra.mem_sup_left (h₁ hx)
  · exact Algebra.mem_sup_right (h₂ hx)

/-- The binary intersection `S₁ ⊓ S₂` of two Hopf subbialgebras is a Hopf subbialgebra. -/
theorem inf {S₁ S₂ : Subbialgebra K B}
    (h₁ : S₁.IsHopfSubbialgebra) (h₂ : S₂.IsHopfSubbialgebra) :
    (S₁ ⊓ S₂).IsHopfSubbialgebra := fun _ hx ↦ ⟨h₁ hx.1, h₂ hx.2⟩

/-- Any set-indexed supremum `sSup 𝒜` of Hopf subbialgebras is a Hopf subbialgebra. -/
protected theorem sSup {𝒜 : Set (Subbialgebra K B)}
    (h𝒜 : ∀ S ∈ 𝒜, S.IsHopfSubbialgebra) : (sSup 𝒜).IsHopfSubbialgebra := by
  change (sSup 𝒜).toSubalgebra ≤ antipodePreimageSubalgebra (sSup 𝒜).toSubalgebra
  have hsub : (sSup 𝒜).toSubalgebra = sSup (Subbialgebra.toSubalgebra '' 𝒜) := by
    rw [toSubalgebra_sSup, sSup_image]
  rw [hsub, Algebra.sSup_def, Algebra.adjoin_le_iff]
  rintro x ⟨_, ⟨_, ⟨S, hS, rfl⟩, rfl⟩, hx⟩
  change HopfAlgebra.antipode K x ∈ Algebra.adjoin K (⋃₀ (SetLike.coe '' (toSubalgebra '' 𝒜)))
  rw [← Algebra.sSup_def, ← hsub]
  exact (le_sSup hS : S ≤ sSup 𝒜) (h𝒜 S hS hx)

/-- Any set-indexed infimum `sInf 𝒜` of Hopf subbialgebras is a Hopf subbialgebra. -/
protected theorem sInf {𝒜 : Set (Subbialgebra K B)}
    (h𝒜 : ∀ S ∈ 𝒜, S.IsHopfSubbialgebra) : (sInf 𝒜).IsHopfSubbialgebra := by
  intro x hx
  have hle : Algebra.adjoin K {HopfAlgebra.antipode K x} ≤ (sInf 𝒜).toSubalgebra := by
    rw [toSubalgebra_sInf]
    exact le_iInf₂ fun S hS ↦ Algebra.adjoin_le <| Set.singleton_subset_iff.mpr <|
      h𝒜 S hS ((sInf_le hS : sInf 𝒜 ≤ S) hx)
  exact hle (Algebra.self_mem_adjoin_singleton K _)

/-- Any indexed supremum `⨆ i, S i` of Hopf subbialgebras is a Hopf subbialgebra. -/
theorem iSup {ι : Sort*} {S : ι → Subbialgebra K B}
    (hS : ∀ i, (S i).IsHopfSubbialgebra) : (⨆ i, S i).IsHopfSubbialgebra := by
  rw [_root_.iSup]; exact IsHopfSubbialgebra.sSup (by rintro _ ⟨i, rfl⟩; exact hS i)

/-- Any indexed infimum `⨅ i, S i` of Hopf subbialgebras is a Hopf subbialgebra. -/
theorem iInf {ι : Sort*} {S : ι → Subbialgebra K B}
    (hS : ∀ i, (S i).IsHopfSubbialgebra) : (⨅ i, S i).IsHopfSubbialgebra := by
  rw [_root_.iInf]; exact IsHopfSubbialgebra.sInf (by rintro _ ⟨i, rfl⟩; exact hS i)

end IsHopfSubbialgebra

end TauCeti.Subbialgebra

/-- For any `K`-bialgebra homomorphism `f : H →ₐc[K] B` from a `K`-Hopf algebra `H` into a
`K`-Hopf algebra `B`, `f.rangeBialg` is a Hopf subbialgebra of `B`. -/
theorem BialgHom.isHopfSubbialgebra_rangeBialg [HopfAlgebra K B]
    {H : Type w} [Semiring H] [HopfAlgebra K H] (f : H →ₐc[K] B) :
    f.rangeBialg.IsHopfSubbialgebra := by
  intro y hy
  obtain ⟨h, rfl⟩ := f.mem_rangeBialg.mp hy
  exact f.mem_rangeBialg.mpr ⟨HopfAlgebra.antipode K h, BialgHomClass.map_antipode f h⟩

/-- The subbialgebra generated by the images of any indexed family `f : ∀ i, H i →ₐc[K] B` from
`K`-Hopf algebras `H i` is a Hopf subbialgebra of `B`. -/
theorem BialgHom.isHopfSubbialgebra_iSup_rangeBialg [HopfAlgebra K B]
    {ι : Sort*} {H : ι → Type w} [∀ i, Semiring (H i)] [∀ i, HopfAlgebra K (H i)]
    (f : ∀ i, H i →ₐc[K] B) :
    (⨆ i, (f i).rangeBialg).IsHopfSubbialgebra :=
  TauCeti.Subbialgebra.IsHopfSubbialgebra.iSup fun i ↦ (f i).isHopfSubbialgebra_rangeBialg

namespace TauCeti.Subbialgebra

/-- Doubling additive homomorphism `k ↦ 2 * k` on `ℤ` corresponding to `2ℤ ↪ ℤ`. -/
def doubleIntAddMonoidHom : ℤ →+ ℤ where
  toFun k := 2 * k; map_zero' := mul_zero 2; map_add' := mul_add 2

/-- Evaluating `doubleIntAddMonoidHom` at `k : ℤ` returns `2 * k`. -/
@[simp, grind =]
theorem doubleIntAddMonoidHom_apply (k : ℤ) : doubleIntAddMonoidHom k = 2 * k := (rfl)

/-- Even-power Laurent subbialgebra `ℚ[t², t⁻²]` inside `AddMonoidAlgebra ℚ ℤ`. -/
noncomputable def evenLaurentSubbialgebra : Subbialgebra ℚ (AddMonoidAlgebra ℚ ℤ) :=
  (AddMonoidAlgebra.mapDomainBialgHom ℚ doubleIntAddMonoidHom).rangeBialg

/-- Definitional unfolding of `Subbialgebra.evenLaurentSubbialgebra`. -/
theorem evenLaurentSubbialgebra_def :
    evenLaurentSubbialgebra =
      (AddMonoidAlgebra.mapDomainBialgHom ℚ doubleIntAddMonoidHom).rangeBialg := (rfl)

/-- A Laurent polynomial belongs to `evenLaurentSubbialgebra` if and only if it lies in the
image of the doubling bialgebra endomorphism. -/
@[grind =]
theorem mem_evenLaurentSubbialgebra {p : AddMonoidAlgebra ℚ ℤ} :
    p ∈ evenLaurentSubbialgebra ↔
      ∃ q : AddMonoidAlgebra ℚ ℤ,
        AddMonoidAlgebra.mapDomainBialgHom ℚ doubleIntAddMonoidHom q = p :=
  BialgHom.mem_rangeBialg

/-- Proper-inclusion witness: `evenLaurentSubbialgebra` (`ℚ[t², t⁻²]`) is strictly smaller than
`⊤` (`ℚ[t, t⁻¹]`) inside `AddMonoidAlgebra ℚ ℤ`. -/
theorem evenLaurentSubbialgebra_lt_top : evenLaurentSubbialgebra < ⊤ := by
  rw [lt_top_iff_ne_top]
  intro htop
  have ht : AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) ∈ evenLaurentSubbialgebra := by
    rw [htop]; trivial
  obtain ⟨p, hp⟩ := mem_evenLaurentSubbialgebra.mp ht
  have hval := congrArg (fun q : AddMonoidAlgebra ℚ ℤ ↦ q.coeff (1 : ℤ)) hp
  have hnotmem : (1 : ℤ) ∉ Set.range doubleIntAddMonoidHom := by
    rintro ⟨k, hk⟩; simp only [doubleIntAddMonoidHom_apply] at hk; omega
  have hlhs :
      ((AddMonoidAlgebra.mapDomainBialgHom ℚ doubleIntAddMonoidHom p).coeff (1 : ℤ)) = 0 :=
    Finsupp.mapDomain_of_notMem_range p.coeff _ hnotmem
  rw [hlhs, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hval
  exact zero_ne_one hval

/-- Positive `[Nontrivial]` witness: `evenLaurentSubbialgebra` is a Hopf subbialgebra of
`AddMonoidAlgebra ℚ ℤ`. -/
theorem isHopfSubbialgebra_evenLaurentSubbialgebra :
    evenLaurentSubbialgebra.IsHopfSubbialgebra :=
  BialgHom.isHopfSubbialgebra_rangeBialg _

/-- Positive `[Nontrivial]` witness: `evenLaurentSubbialgebra` admits an intrinsic antipode. -/
theorem admitsAntipode_evenLaurentSubbialgebra :
    evenLaurentSubbialgebra.AdmitsAntipode :=
  (admitsAntipode_iff_isHopfSubbialgebra _).mpr isHopfSubbialgebra_evenLaurentSubbialgebra

/-- Canonical additive monoid inclusion `ℕ →+ ℤ`. -/
def natToIntAddMonoidHom : ℕ →+ ℤ := Int.ofNatHom

/-- Definitional unfolding of `Subbialgebra.natToIntAddMonoidHom`. -/
theorem natToIntAddMonoidHom_def : natToIntAddMonoidHom = Int.ofNatHom := (rfl)

/-- Evaluating `natToIntAddMonoidHom` at `n : ℕ` returns `(n : ℤ)`. -/
@[simp, grind =]
theorem natToIntAddMonoidHom_apply (n : ℕ) : natToIntAddMonoidHom n = (n : ℤ) := (rfl)

/-- Polynomial subbialgebra `ℚ[t] = ℚ[ℕ] ⊆ ℚ[t, t⁻¹]` inside `AddMonoidAlgebra ℚ ℤ`. -/
noncomputable def natLaurentSubbialgebra : Subbialgebra ℚ (AddMonoidAlgebra ℚ ℤ) :=
  (AddMonoidAlgebra.mapDomainBialgHom ℚ natToIntAddMonoidHom).rangeBialg

/-- Definitional unfolding of `Subbialgebra.natLaurentSubbialgebra`. -/
theorem natLaurentSubbialgebra_def :
    natLaurentSubbialgebra =
      (AddMonoidAlgebra.mapDomainBialgHom ℚ natToIntAddMonoidHom).rangeBialg := (rfl)

/-- A Laurent polynomial belongs to `natLaurentSubbialgebra` if and only if it lies in the
image of `AddMonoidAlgebra ℚ ℕ` under `natToIntAddMonoidHom`. -/
@[grind =]
theorem mem_natLaurentSubbialgebra {p : AddMonoidAlgebra ℚ ℤ} :
    p ∈ natLaurentSubbialgebra ↔
      ∃ q : AddMonoidAlgebra ℚ ℕ,
        AddMonoidAlgebra.mapDomainBialgHom ℚ natToIntAddMonoidHom q = p :=
  BialgHom.mem_rangeBialg

/-- Negative `[Nontrivial]` witness: `natLaurentSubbialgebra` (`ℚ[ℕ] ⊆ AddMonoidAlgebra ℚ ℤ`) is
not closed under `HopfAlgebra.antipode ℚ`. -/
theorem not_isHopfSubbialgebra_natLaurentSubbialgebra :
    ¬ natLaurentSubbialgebra.IsHopfSubbialgebra := by
  intro h
  have ht : AddMonoidAlgebra.single (1 : ℤ) (1 : ℚ) ∈ natLaurentSubbialgebra :=
    mem_natLaurentSubbialgebra.mpr ⟨AddMonoidAlgebra.single (1 : ℕ) 1, by simp⟩
  have hinv := h ht
  rw [AddMonoidAlgebra.antipode_single, HopfAlgebra.antipode_one] at hinv
  obtain ⟨p, hp⟩ := mem_natLaurentSubbialgebra.mp hinv
  have hval := congrArg (fun q : AddMonoidAlgebra ℚ ℤ ↦ q.coeff (-1 : ℤ)) hp
  have hnotmem : (-1 : ℤ) ∉ Set.range natToIntAddMonoidHom := by
    rintro ⟨n, hn⟩; simp only [natToIntAddMonoidHom_apply] at hn; omega
  have hlhs : ((AddMonoidAlgebra.mapDomainBialgHom ℚ natToIntAddMonoidHom p).coeff (-1 : ℤ)) = 0 :=
    Finsupp.mapDomain_of_notMem_range p.coeff _ hnotmem
  rw [hlhs, AddMonoidAlgebra.coeff_single, Finsupp.single_eq_same] at hval
  exact zero_ne_one hval

/-- Negative `[Nontrivial]` witness: `natLaurentSubbialgebra` admits no intrinsic antipode. -/
theorem not_admitsAntipode_natLaurentSubbialgebra :
    ¬ natLaurentSubbialgebra.AdmitsAntipode := by
  rw [admitsAntipode_iff_isHopfSubbialgebra]
  exact not_isHopfSubbialgebra_natLaurentSubbialgebra

end TauCeti.Subbialgebra

end HopfSubbialgebras
