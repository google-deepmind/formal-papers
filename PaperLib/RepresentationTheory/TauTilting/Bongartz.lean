module

public import PaperLib.RepresentationTheory.TauTilting.Bijection

import Mathlib.Algebra.Category.ModuleCat.ChangeOfRings
import TauCeti.Algebra.Module.AuslanderReiten.Translate
import TauCeti.Algebra.Module.MinimalProjectivePresentation.Finite

/-!
# Bongartz Completion and the $\tau$-Rigid Pair Interval Theorem

Given a finite-dimensional $k$-algebra $\Lambda$ over an arbitrary field $k$ and a $\tau$-rigid
pair $(U, Q)$ in $\mathrm{mod}\,\Lambda$, this module defines the left Auslander–Reiten orthogonal
class `ModuleCat.leftArOrthogonal` (${}^\bot(\tau U)$) and right projective orthogonal class
`ModuleCat.rightProjOrthogonal` ($Q^\bot$), and establishes Adachi–Iyama–Reiten's interval
characterization (Proposition 2.9 and Theorem 2.10):

1. `ModuleCat.facClass k U` and `ModuleCat.leftArOrthogonal k U ⊓ ModuleCat.rightProjOrthogonal k Q`
   are functorially finite torsion classes in $\mathrm{mod}\,\Lambda$.
2. For a basic $\tau$-rigid pair $(U, Q)$ and a basic $\tau$-tilting pair $(M, P)$, the inclusion
   chain $\mathrm{Fac}\,U \subseteq \mathrm{Fac}\,M \subseteq {}^\bot(\tau U) \cap Q^\bot$ holds
   if and only if $(U, Q)$ is a direct summand pair of $(M, P)$.
3. In particular, for every basic $\tau$-tilting pair $(M, P)$,
   $\mathrm{Fac}\,M = {}^\bot(\tau M) \cap P^\bot$.

## Main declarations

* `ModuleCat.leftArOrthogonal`, `ModuleCat.rightProjOrthogonal`: finite-dimensional left
  Auslander–Reiten orthogonal ${}^\bot(\tau U)$ and right projective orthogonal $Q^\bot$, with
  `_def` and `@[simp, grind =] _iff` lemmas.
* `ModuleCat.isFinDimTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal`:
  ${}^\bot(\tau U) \cap Q^\bot \cap \mathrm{mod}\,\Lambda$ is a torsion class.
* `ModuleCat.isFunctoriallyFiniteTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal`:
  for any $\tau$-rigid pair $(U, Q)$, ${}^\bot(\tau U) \cap Q^\bot \cap \mathrm{mod}\,\Lambda$ is a
  functorially finite torsion class (Bongartz completion).
* `ModuleCat.facClass_le_and_le_orth_iff_isDirectSummandPair`:
  $\mathrm{Fac}\,U \subseteq \mathrm{Fac}\,M \subseteq {}^\bot(\tau U) \cap Q^\bot$ if and only
  if $(U, Q)$ is a direct summand pair of $(M, P)$.
* `ModuleCat.facClass_eq_leftArOrthogonal_inf_rightProjOrthogonal`:
  $\mathrm{Fac}\,M = {}^\bot(\tau M) \cap P^\bot$ for every basic $\tau$-tilting pair $(M, P)$.

## References

* Peigen Cao, *Modules determined by their Newton polytopes*, arXiv:2501.07310 (2025) (source
  licensed under CC BY 4.0).
-/

@[expose] public section

namespace ModuleCat

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian TauCeti PaperLib.ModuleCat
open scoped ModuleCat ZeroObject

universe u

section OrthogonalDefs

variable (k : Type u) [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

/-- The class `⊥(τ U)` of finite-dimensional left `Λ`-modules `X` satisfying
`Hom_Λ(X, arTranslate k k U) = 0`. -/
def leftArOrthogonal [FiniteDimensional k Λ] (U : ModuleCat.{u} Λ)
    [Module.Finite Λ U] : ObjectProperty (ModuleCat.{u} Λ) :=
  fun X ↦ FiniteDimensional k X ∧ Subsingleton (X ⟶ arTranslate k k U)

lemma leftArOrthogonal_def [FiniteDimensional k Λ] (U : ModuleCat.{u} Λ)
    [Module.Finite Λ U] :
    leftArOrthogonal k U =
      fun X : ModuleCat.{u} Λ ↦ FiniteDimensional k X ∧ Subsingleton (X ⟶ arTranslate k k U) :=
  rfl

@[simp, grind =]
lemma leftArOrthogonal_iff [FiniteDimensional k Λ] (U X : ModuleCat.{u} Λ)
    [Module.Finite Λ U] :
    leftArOrthogonal k U X ↔ FiniteDimensional k X ∧ Subsingleton (X ⟶ arTranslate k k U) :=
  Iff.rfl

/-- The class `Q⊥` of finite-dimensional left `Λ`-modules `X` satisfying `Hom_Λ(Q, X) = 0`. -/
def rightProjOrthogonal (Q : ModuleCat.{u} Λ) : ObjectProperty (ModuleCat.{u} Λ) :=
  fun X ↦ FiniteDimensional k X ∧ Subsingleton (Q ⟶ X)

lemma rightProjOrthogonal_def (Q : ModuleCat.{u} Λ) :
    rightProjOrthogonal k Q =
      fun X : ModuleCat.{u} Λ ↦ FiniteDimensional k X ∧ Subsingleton (Q ⟶ X) :=
  rfl

@[simp, grind =]
lemma rightProjOrthogonal_iff (Q X : ModuleCat.{u} Λ) :
    rightProjOrthogonal k Q X ↔ FiniteDimensional k X ∧ Subsingleton (Q ⟶ X) :=
  Iff.rfl

end OrthogonalDefs

section OrthogonalTorsion

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

omit [Algebra k Λ] in
private lemma subsingleton_hom_quotient_of_projective {Q X Y : ModuleCat.{u} Λ}
    (hQ : Projective Q) (p : X ⟶ Y) [Epi p] (hQX : Subsingleton (Q ⟶ X)) :
    Subsingleton (Q ⟶ Y) := by
  refine ⟨fun a b ↦ ?_⟩
  rw [← Projective.factorThru_comp a p, ← Projective.factorThru_comp b p,
    hQX.elim (Projective.factorThru a p) (Projective.factorThru b p)]

omit [Algebra k Λ] in
private lemma subsingleton_hom_ext_left {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact)
    {T : ModuleCat.{u} Λ} (h1 : Subsingleton (S.X₁ ⟶ T)) (h3 : Subsingleton (S.X₃ ⟶ T)) :
    Subsingleton (S.X₂ ⟶ T) := by
  have : Epi S.g := hS.epi_g
  refine ⟨fun a b ↦ ?_⟩
  suffices hz : ∀ φ : S.X₂ ⟶ T, φ = 0 by rw [hz a, hz b]
  intro φ
  obtain ⟨ψ, hψ⟩ := hS.exact.desc' φ (h1.elim (S.f ≫ φ) 0)
  rw [← hψ, h3.elim ψ 0, comp_zero]

omit [Algebra k Λ] in
private lemma subsingleton_hom_ext_right {S : ShortComplex (ModuleCat.{u} Λ)} (hS : S.ShortExact)
    {Q : ModuleCat.{u} Λ} (h1 : Subsingleton (Q ⟶ S.X₁)) (h3 : Subsingleton (Q ⟶ S.X₃)) :
    Subsingleton (Q ⟶ S.X₂) := by
  have : Mono S.f := hS.mono_f
  refine ⟨fun a b ↦ ?_⟩
  suffices hz : ∀ φ : Q ⟶ S.X₂, φ = 0 by rw [hz a, hz b]
  intro φ
  obtain ⟨ψ, hψ⟩ := hS.exact.lift' φ (h3.elim (φ ≫ S.g) 0)
  rw [← hψ, h1.elim ψ 0, zero_comp]

/-- For a finite-dimensional module `U` and a projective module `Q`, `⊥(τ U) ⊓ Q⊥` is a
finite-dimensional torsion class in `mod(Λ)`. -/
theorem isFinDimTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal
    [FiniteDimensional k Λ] (U Q : ModuleCat.{u} Λ) [FiniteDimensional k U]
    (hQ : Projective Q) :
    let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
    IsFinDimTorsionClass k Λ (leftArOrthogonal k U ⊓ rightProjOrthogonal k Q) := by
  dsimp only
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  let W : ObjectProperty (ModuleCat.{u} Λ) := leftArOrthogonal k U ⊓ rightProjOrthogonal k Q
  have hWle : W ≤ finDimProp k Λ := fun X hX ↦ (finDimProp_iff k Λ X).mpr hX.1.1
  have hWiso : W.IsClosedUnderIsomorphisms :=
    { of_iso := fun {X Y} e hX ↦ by
        have : FiniteDimensional k X := hX.1.1
        have hYfin : FiniteDimensional k Y := (e.toLinearEquiv.restrictScalars k).finiteDimensional
        refine ⟨⟨hYfin, ⟨fun a b ↦ ?_⟩⟩, ⟨hYfin, ⟨fun a b ↦ ?_⟩⟩⟩
        · simpa [Category.assoc] using e.inv ≫= hX.1.2.elim (e.hom ≫ a) (e.hom ≫ b)
        · simpa [Category.assoc] using hX.2.2.elim (a ≫ e.inv) (b ≫ e.inv) =≫ e.hom }
  refine (isFinDimTorsionClass_iff_closed W hWle).mpr ⟨?_, ⟨?_⟩, ⟨?_⟩, ?_⟩
  · have : Subsingleton (0 : ModuleCat.{u} Λ) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_zero _)
    exact ⟨0, isZero_zero _, ⟨inferInstance, inferInstance⟩, ⟨inferInstance, inferInstance⟩⟩
  · intro X Y p _ hX
    have : FiniteDimensional k X := hX.1.1
    have hYfin : FiniteDimensional k Y :=
      (finDimProp_iff k Λ Y).mp
        ((finDimProp k Λ).prop_of_epi p ((finDimProp_iff k Λ X).mpr inferInstance))
    refine ⟨⟨hYfin, ⟨fun a b ↦ (cancel_epi p).mp (hX.1.2.elim (p ≫ a) (p ≫ b))⟩⟩,
      ⟨hYfin, subsingleton_hom_quotient_of_projective hQ p hX.2.2⟩⟩
  · intro S hS h1 h3
    have : FiniteDimensional k S.X₁ := h1.1.1
    have : FiniteDimensional k S.X₃ := h3.1.1
    have hX2fin : FiniteDimensional k S.X₂ :=
      (finDimProp_iff k Λ S.X₂).mp
        ((finDimProp k Λ).prop_X₂_of_shortExact hS
          ((finDimProp_iff k Λ S.X₁).mpr inferInstance)
          ((finDimProp_iff k Λ S.X₃).mpr inferInstance))
    refine ⟨⟨hX2fin, subsingleton_hom_ext_left hS h1.1.2 h3.1.2⟩,
      ⟨hX2fin, subsingleton_hom_ext_right hS h1.2.2 h3.2.2⟩⟩
  · refine ObjectProperty.isClosedUnderBinaryProducts_of_prop_biprod W fun X Y hX hY ↦ ?_
    have : FiniteDimensional k X := hX.1.1
    have : FiniteDimensional k Y := hY.1.1
    have hXY : FiniteDimensional k (X ⊞ Y : ModuleCat.{u} Λ) :=
      (finDimProp_iff k Λ (X ⊞ Y)).mp ((finDimProp k Λ).prop_biprod
        ((finDimProp_iff k Λ X).mpr inferInstance) ((finDimProp_iff k Λ Y).mpr inferInstance))
    refine ⟨⟨hXY, ⟨fun a b ↦ ?_⟩⟩, ⟨hXY, ⟨fun a b ↦ ?_⟩⟩⟩
    · apply biprod.hom_ext'
      · exact hX.1.2.elim _ _
      · exact hY.1.2.elim _ _
    · apply biprod.hom_ext
      · exact hX.2.2.elim _ _
      · exact hY.2.2.elim _ _

end OrthogonalTorsion

section BongartzCompletion

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

private lemma exists_dual_ne_zero_bg {V : Type*} [AddCommGroup V] [Module k V] {x : V}
    (hx : x ≠ 0) :
    ∃ φ : Module.Dual k V, φ x ≠ 0 := by
  have hne : x ∉ (⊥ : Submodule k V) := by simpa using hx
  obtain ⟨φ, _, hφ⟩ := LinearMap.exists_extend_of_notMem (0 : (⊥ : Submodule k V) →ₗ[k] k) hne 1
  exact ⟨φ, by rw [hφ]; exact one_ne_zero⟩

/-- Left `Λᵐᵒᵖ`-module structure on `Q →ₗ[Λ] Λ` via post-multiplication by `MulOpposite.unop a`. -/
@[instance_reducible]
private def projHomDualModule (Q : ModuleCat.{u} Λ) : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) where
  smul a α :=
    { toFun := fun q ↦ α q * a.unop
      map_add' := fun x y ↦ by rw [map_add, add_mul]
      map_smul' := fun r x ↦ by simp [map_smul, mul_assoc] }
  one_smul α := LinearMap.ext fun q ↦ mul_one (α q)
  mul_smul a b α := LinearMap.ext fun q ↦ by
    change α q * (b.unop * a.unop) = (α q * b.unop) * a.unop
    rw [mul_assoc]
  smul_zero a := LinearMap.ext fun _ ↦ zero_mul a.unop
  smul_add a α β := LinearMap.ext fun q ↦ add_mul (α q) (β q) a.unop
  add_smul a b α := LinearMap.ext fun q ↦ mul_add (α q) a.unop b.unop
  zero_smul α := LinearMap.ext fun q ↦ mul_zero (α q)

private lemma exists_dual_basis_of_projective
    (Q : ModuleCat.{u} Λ) [FiniteDimensional k Q] (hQ : Projective Q) :
    let : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) := projHomDualModule Q
    ∃ (r : ℕ) (s : Fin r → Q) (α : Fin r → (Q →ₗ[Λ] Λ)),
      (∀ q : Q, ∑ i : Fin r, α i q • s i = q) ∧
      (∀ β : (Q →ₗ[Λ] Λ), β = ∑ i : Fin r, MulOpposite.op (β (s i)) • α i) := by
  dsimp only
  let : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) := projHomDualModule Q
  have : Module.Finite Λ Q := Module.Finite.of_restrictScalars_finite k Λ Q
  obtain ⟨r, s, hs⟩ := Module.Finite.exists_fin (R := Λ) (M := Q)
  let πQ : (⨁ fun _ : Fin r ↦ ModuleCat.of Λ Λ) ⟶ Q :=
    biproduct.desc fun i ↦ ModuleCat.ofHom (LinearMap.toSpanSingleton Λ Q (s i))
  have hπQ_epi : Epi πQ := (ModuleCat.epi_iff_surjective πQ).mpr fun q ↦ by
    have hq : q ∈ Submodule.span Λ (Set.range s) := hs.symm ▸ Submodule.mem_top
    rw [← Finsupp.range_linearCombination] at hq; obtain ⟨c, rfl⟩ := hq
    refine ⟨∑ i : Fin r, (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i).hom (c i), ?_⟩
    simp only [Finsupp.linearCombination_apply]
    change πQ.hom (∑ i : Fin r, (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i).hom (c i)) =
      Finsupp.sum c fun i a ↦ a • s i
    rw [map_sum, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i ≫ πQ).hom (c i) = c i • s i
    rw [biproduct.ι_desc]; exact LinearMap.toSpanSingleton_apply Λ Q (s i) (c i)
  let ιQ : Q ⟶ (⨁ fun _ : Fin r ↦ ModuleCat.of Λ Λ) := Projective.factorThru (𝟙 Q) πQ
  have hret : ιQ ≫ πQ = 𝟙 Q := Projective.factorThru_comp (𝟙 Q) πQ
  let α : Fin r → (Q →ₗ[Λ] Λ) := fun i ↦
    (biproduct.π (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i).hom.comp ιQ.hom
  have hdual_basis : ∀ q : Q, ∑ i : Fin r, α i q • s i = q := fun q ↦ by
    have h1 : (ιQ ≫ πQ).hom q = q := ConcreteCategory.congr_hom hret q
    have htot : (∑ i : Fin r,
        biproduct.π (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i ≫
          biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i) = 𝟙 _ := biproduct.total
    have hι : ιQ.hom q = ∑ i : Fin r,
        (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i).hom (α i q) := by
      have h0 := congrArg (fun f ↦ f.hom (ιQ.hom q)) htot
      rw [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at h0
      exact h0.symm
    conv_rhs => rw [← h1, ModuleCat.hom_comp, LinearMap.comp_apply, hι, map_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    symm
    change (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λ Λ) i ≫ πQ).hom (α i q) = α i q • s i
    rw [biproduct.ι_desc]; exact LinearMap.toSpanSingleton_apply Λ Q (s i) (α i q)
  refine ⟨r, s, α, hdual_basis, fun β ↦ LinearMap.ext fun q ↦ ?_⟩
  rw [LinearMap.sum_apply]
  change β q = ∑ i : Fin r, α i q * β (s i)
  conv_lhs => rw [← hdual_basis q]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

private lemma subsingleton_proj_hom_iff_hom_nakayama
    {Q X : ModuleCat.{u} Λ} [FiniteDimensional k Q]
    (hQ : Projective Q) :
    let : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) := projHomDualModule Q
    Subsingleton (Q ⟶ X) ↔
      Subsingleton (X ⟶ finDimDualLeft k (ModuleCat.of Λᵐᵒᵖ (Q →ₗ[Λ] Λ))) := by
  dsimp only
  let : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) := projHomDualModule Q
  let PQ : ModuleCat.{u} Λᵐᵒᵖ := ModuleCat.of Λᵐᵒᵖ (Q →ₗ[Λ] Λ)
  obtain ⟨r, s, α, hdual_basis, hβ_decomp⟩ := exists_dual_basis_of_projective (k := k) Q hQ
  change Subsingleton (Q ⟶ X) ↔ Subsingleton (X ⟶ finDimDualLeft k PQ)
  rw [(homFinDimDualLeftEquiv k X PQ).subsingleton_congr]
  constructor
  · intro hQX
    refine ⟨fun a b ↦ ?_⟩
    suffices hz : ∀ ψ : PQ ⟶ finDimDual k X, ψ = 0 by rw [hz a, hz b]
    intro ψ
    apply ModuleCat.hom_ext; refine LinearMap.ext fun β ↦ (finDimDualEquiv k X).injective ?_
    refine LinearMap.ext fun x ↦ ?_
    rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
      hβ_decomp β, map_sum]
    have hsum_apply : ∀ (T : Finset (Fin r)) (f : Fin r → finDimDual k X),
        (finDimDualEquiv k X (∑ i ∈ T, f i)) x = ∑ i ∈ T, (finDimDualEquiv k X (f i)) x := by
      intro T f
      induction T using Finset.cons_induction with
      | empty => simp
      | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, map_add, LinearMap.add_apply, ih]
    rw [hsum_apply]
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hsmul_eval : (finDimDualEquiv k X (MulOpposite.op (β (s i)) • ψ.hom (α i))) x =
        (finDimDualEquiv k X (ψ.hom (α i))) (β (s i) • x) := rfl
    rw [map_smul, hsmul_eval]
    have hφ0 : ModuleCat.ofHom (β.smulRight x) = (0 : Q ⟶ X) := hQX.elim _ 0
    have hbx : β (s i) • x = 0 := ConcreteCategory.congr_hom hφ0 (s i)
    rw [hbx, map_zero]
  · intro hPQ
    refine ⟨fun a b ↦ ?_⟩
    suffices hz : ∀ φ : Q ⟶ X, φ = 0 by rw [hz a, hz b]
    intro φ
    apply ModuleCat.hom_ext; refine LinearMap.ext fun q₀ ↦ ?_
    by_contra hq₀
    obtain ⟨ℓ, hℓ⟩ := exists_dual_ne_zero_bg (k := k) hq₀
    let ψ_lm (β : PQ) : X →ₗ[k] k :=
      { toFun := fun x ↦ ℓ (β q₀ • x)
        map_add' := fun x₁ x₂ ↦ by rw [smul_add, map_add]
        map_smul' := fun c x ↦ by
          rw [RingHom.id_apply, ← algebraMap_smul Λ c, smul_smul, ← Algebra.commutes,
            ← smul_smul, algebraMap_smul, map_smul] }
    let ψ : PQ ⟶ finDimDual k X :=
      ModuleCat.ofHom (X := PQ) (Y := finDimDual k X)
        { toFun := fun β ↦ (finDimDualEquiv k X).symm (ψ_lm β)
          map_add' := fun β₁ β₂ ↦ (finDimDualEquiv k X).injective <| LinearMap.ext fun x ↦ by
            change ℓ ((β₁ + β₂) q₀ • x) = ℓ (β₁ q₀ • x) + ℓ (β₂ q₀ • x)
            rw [LinearMap.add_apply, add_smul, map_add]
          map_smul' := fun a β ↦ (finDimDualEquiv k X).injective <| LinearMap.ext fun x ↦ by
            change ℓ ((β q₀ * a.unop) • x) = ℓ (β q₀ • (a.unop • x))
            rw [mul_smul] }
    have hψ0 : ψ = 0 := hPQ.elim ψ 0
    have hzero_all : ∀ (β : PQ) (x : X), ℓ (β q₀ • x) = 0 := fun β x ↦ by
      have h1 : (finDimDualEquiv k X) ((finDimDualEquiv k X).symm (ψ_lm β)) = 0 := by
        change (finDimDualEquiv k X) (ψ.hom β) = 0
        rw [hψ0]; simp
      rw [LinearEquiv.apply_symm_apply] at h1
      exact LinearMap.congr_fun h1 x
    have hsum0 : ℓ (φ.hom q₀) = 0 := by
      conv_lhs => rw [← hdual_basis q₀]
      rw [map_sum, map_sum]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      rw [map_smul]
      exact hzero_all (α i) (φ.hom (s i))
    exact hℓ hsum0

private lemma finDimProp_of_moduleFinite_bg {R : Type u} [Ring R] [Algebra k R]
    [FiniteDimensional k R] (M : ModuleCat.{u} R) [Module.Finite R M] :
    finDimProp k R M := by
  rw [finDimProp_iff]
  exact Module.Finite.trans R (M : Type u)

private lemma finDimDualLeftEquiv_algebraMap_smul_bg
    (M : ModuleCat.{u} Λᵐᵒᵖ) (φ : finDimDualLeft k M) (c : k) (t : M) :
    finDimDualLeftEquiv k M φ (algebraMap k Λᵐᵒᵖ c • t) = c • finDimDualLeftEquiv k M φ t :=
  (finDimDualLeftEquiv k M φ).map_smul c t

private def mkFinDimDualLeft_bg
    (M : ModuleCat.{u} Λᵐᵒᵖ) (f : M → k) (hadd : ∀ x y, f (x + y) = f x + f y)
    (hsmul : ∀ (c : k) (x : M), f (algebraMap k Λᵐᵒᵖ c • x) = c • f x) :
    finDimDualLeft k M :=
  (finDimDualLeftEquiv k M).symm { toFun := f, map_add' := hadd, map_smul' := hsmul }

private lemma finDimDualLeft_ext_bg
    (M : ModuleCat.{u} Λᵐᵒᵖ) {φ₁ φ₂ : finDimDualLeft k M}
    (h : ∀ x : M, finDimDualLeftEquiv k M φ₁ x = finDimDualLeftEquiv k M φ₂ x) :
    φ₁ = φ₂ :=
  (finDimDualLeftEquiv k M).injective (LinearMap.ext h)

private lemma exists_orth_dual_generator [FiniteDimensional k Λ]
    {U Q : ModuleCat.{u} Λ} [FiniteDimensional k U] [FiniteDimensional k Q]
    (hUQ : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
      IsTauRigidModulePair k U Q) :
    ∃ N : ModuleCat.{u} Λᵐᵒᵖ, FiniteDimensional k N ∧
      IsFinDimTorsionClass k Λᵐᵒᵖ (facClass k N) ∧
      ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
        (let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
         (leftArOrthogonal k U ⊓ rightProjOrthogonal k Q) X ↔
           Subsingleton (X ⟶ finDimDualLeft k N)) := by
  classical
  have : IsArtinianRing Λ := IsArtinianRing.of_finite k Λ
  have : IsNoetherianRing Λ := IsNoetherianRing.of_finite k Λ
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  let : Module Λᵐᵒᵖ (Q →ₗ[Λ] Λ) := projHomDualModule Q
  have : Module.FinitePresentation Λ U := Module.finitePresentation_of_finite Λ U
  obtain ⟨pres, hpres⟩ := FiniteProjectivePresentation.exists_isMinimal (M := U)
  let : Module.Finite Λ pres.P₀ := pres.finite₀
  let : Module.Projective Λ pres.P₀ := pres.projective₀
  let : Module.Finite Λ pres.P₁ := pres.finite₁
  let : Module.Projective Λ pres.P₁ := pres.projective₁
  let N₁ : ModuleCat.{u} Λᵐᵒᵖ := ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranspose pres.p)
  let N₂ : ModuleCat.{u} Λᵐᵒᵖ := ModuleCat.of Λᵐᵒᵖ (Q →ₗ[Λ] Λ)
  let N : ModuleCat.{u} Λᵐᵒᵖ := N₁ ⊞ N₂
  have hN1finProp : finDimProp k Λᵐᵒᵖ N₁ :=
    finDimProp_of_moduleFinite_bg (k := k) N₁
  obtain ⟨r, s, α, _, hβ_decomp⟩ := exists_dual_basis_of_projective (k := k) Q hUQ.1
  let toFree : N₂ ⟶ (⨁ fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) :=
    ModuleCat.ofHom
      { toFun := fun β ↦ ∑ i : Fin r,
          (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) i).hom (MulOpposite.op (β (s i)))
        map_add' := fun β₁ β₂ ↦ by simp [map_add, Finset.sum_add_distrib]
        map_smul' := fun a β ↦ by
          simp only [Finset.smul_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← map_smul]; rfl }
  let fromFree : (⨁ fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) ⟶ N₂ :=
    biproduct.desc fun i ↦ ModuleCat.ofHom
      { toFun := fun a ↦ a • α i
        map_add' := fun a₁ a₂ ↦ add_smul a₁ a₂ (α i)
        map_smul' := fun a₁ a₂ ↦ mul_smul a₁ a₂ (α i) }
  have hret : toFree ≫ fromFree = 𝟙 N₂ := by
    apply ModuleCat.hom_ext; refine LinearMap.ext fun β ↦ ?_
    change fromFree.hom (∑ i : Fin r,
      (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) i).hom (MulOpposite.op (β (s i)))) = β
    rw [map_sum]
    conv_rhs => rw [hβ_decomp β]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    change (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) i ≫ fromFree).hom
      (MulOpposite.op (β (s i))) = MulOpposite.op (β (s i)) • α i
    rw [biproduct.ι_desc]; rfl
  have hN2finProp : finDimProp k Λᵐᵒᵖ N₂ := by
    have : Mono toFree :=
      ⟨fun _ _ h ↦ by simpa [Category.assoc, hret] using congrArg (· ≫ fromFree) h⟩
    have hFreeFin : finDimProp k Λᵐᵒᵖ (⨁ fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) :=
      prop_biproduct_finite _ fun _ ↦
        finDimProp_of_moduleFinite_bg (k := k) (ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ)
    exact (finDimProp k Λᵐᵒᵖ).prop_of_mono toFree hFreeFin
  have hNfin : FiniteDimensional k N :=
    (finDimProp_iff k Λᵐᵒᵖ N).mp ((finDimProp k Λᵐᵒᵖ).prop_biprod hN1finProp hN2finProp)
  have hN2proj : Projective N₂ := by
    have hProjFree : Projective (⨁ fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) :=
      ⟨fun {E Z} u e _ ↦
        ⟨biproduct.desc fun i ↦
          Projective.factorThru (biproduct.ι (fun _ : Fin r ↦ ModuleCat.of Λᵐᵒᵖ Λᵐᵒᵖ) i ≫ u) e, by
        apply biproduct.hom_ext'; intro i
        rw [biproduct.ι_desc_assoc, Projective.factorThru_comp]⟩⟩
    exact Retract.projective { i := toFree, r := fromFree, retract := hret }
  obtain ⟨eArU⟩ := nonempty_iso_arTranslate k k U pres hpres
  let eDualN1 : finDimDualLeft k N₁ ≅ arTranslate k k U :=
    let eMat := MatlisDual.equivLinearMap k k (AuslanderReitenTranspose pres.p)
    let eΛ : finDimDualLeft k N₁ ≃ₗ[Λ] AuslanderReitenTranslate k k pres.p :=
      { toFun := fun φ ↦
          eMat.symm
            { toFun := fun t ↦ finDimDualLeftEquiv k N₁ φ t
              map_add' := fun t₁ t₂ ↦ map_add (finDimDualLeftEquiv k N₁ φ) t₁ t₂
              map_smul' := fun c t ↦ by
                have hc : (c • t : AuslanderReitenTranspose pres.p) =
                    (algebraMap k Λᵐᵒᵖ c • t : N₁) := (algebraMap_smul Λᵐᵒᵖ c t).symm
                change finDimDualLeftEquiv k N₁ φ (c • t : AuslanderReitenTranspose pres.p) =
                  c • finDimDualLeftEquiv k N₁ φ t
                rw [hc]
                exact finDimDualLeftEquiv_algebraMap_smul_bg (k := k) N₁ φ c t }
        invFun := fun ψ ↦ mkFinDimDualLeft_bg (k := k) N₁ (fun t ↦ eMat ψ t)
          (fun t₁ t₂ ↦ map_add (eMat ψ) t₁ t₂)
          (fun c t ↦ by
            have hc : (algebraMap k Λᵐᵒᵖ c • t : N₁) =
                (c • t : AuslanderReitenTranspose pres.p) := algebraMap_smul Λᵐᵒᵖ c t
            rw [hc]; exact (eMat ψ).map_smul c t)
        left_inv := fun φ ↦ finDimDualLeft_ext_bg (k := k) N₁ fun t ↦ by
          change (eMat (eMat.symm _)) t = _
          rw [LinearEquiv.apply_symm_apply]; rfl
        right_inv := fun ψ ↦ eMat.injective (LinearMap.ext fun t ↦ by
          dsimp only
          simp only [LinearEquiv.apply_symm_apply, LinearMap.coe_mk, AddHom.coe_mk,
            mkFinDimDualLeft_bg])
        map_add' := fun φ₁ φ₂ ↦ eMat.injective <| LinearMap.ext fun t ↦ by
          simp only [map_add, LinearEquiv.apply_symm_apply, LinearMap.add_apply, LinearMap.coe_mk,
            AddHom.coe_mk]
        map_smul' := fun a φ ↦ eMat.injective <| LinearMap.ext fun t ↦ by
          rw [MatlisDual.smul_apply, LinearEquiv.apply_symm_apply]
          change finDimDualLeftEquiv k N₁ (a • φ) t =
            eMat (eMat.symm _) (MulOpposite.op a • t)
          rw [LinearEquiv.apply_symm_apply, finDimDualLeftEquiv_smul]
          rfl }
    eΛ.toModuleIso ≪≫ eArU.symm
  have hOrth_iff : ∀ X : ModuleCat.{u} Λ, FiniteDimensional k X →
      ((leftArOrthogonal k U ⊓ rightProjOrthogonal k Q) X ↔
        Subsingleton (X ⟶ finDimDualLeft k N)) := by
    intro X hXfin
    have hN_dual_iso : finDimDualLeft k N ≅ finDimDualLeft k N₁ ⊞ finDimDualLeft k N₂ :=
      { hom := biprod.lift (finDimDualLeftMap k biprod.inl) (finDimDualLeftMap k biprod.inr)
        inv := biprod.desc (finDimDualLeftMap k biprod.fst) (finDimDualLeftMap k biprod.snd)
        hom_inv_id := by
          rw [biprod.lift_desc, ← finDimDualLeftMap_comp, ← finDimDualLeftMap_comp]
          apply ModuleCat.hom_ext
          refine LinearMap.ext fun φ ↦ (finDimDualLeftEquiv k N).injective ?_
          refine LinearMap.ext fun z ↦ ?_
          have h1 := congrArg (fun f ↦ f.hom z) (biprod.total (X := N₁) (Y := N₂))
          rw [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_add, LinearMap.add_apply] at h1
          change finDimDualLeftEquiv k N φ ((biprod.fst (X := N₁) (Y := N₂) ≫ biprod.inl).hom z) +
            finDimDualLeftEquiv k N φ ((biprod.snd (X := N₁) (Y := N₂) ≫ biprod.inr).hom z) =
            finDimDualLeftEquiv k N φ z
          rw [← map_add, h1]
        inv_hom_id := by
          have hDual0 : ∀ {A B : ModuleCat.{u} Λᵐᵒᵖ},
              finDimDualLeftMap k (0 : A ⟶ B) = 0 := fun {A B} ↦ by
            apply ModuleCat.hom_ext
            refine LinearMap.ext fun φ ↦ (finDimDualLeftEquiv k A).injective ?_
            refine LinearMap.ext fun x ↦ by simp
          apply biprod.hom_ext'
          · apply biprod.hom_ext
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_fst, ← finDimDualLeftMap_comp,
                biprod.inl_fst, finDimDualLeftMap_id, Category.comp_id, biprod.inl_fst]
            · rw [biprod.inl_desc_assoc, Category.assoc, biprod.lift_snd, ← finDimDualLeftMap_comp,
                biprod.inr_fst, hDual0, Category.comp_id, biprod.inl_snd]
          · apply biprod.hom_ext
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_fst, ← finDimDualLeftMap_comp,
                biprod.inl_snd, hDual0, Category.comp_id, biprod.inr_fst]
            · rw [biprod.inr_desc_assoc, Category.assoc, biprod.lift_snd, ← finDimDualLeftMap_comp,
                biprod.inr_snd, finDimDualLeftMap_id, Category.comp_id, biprod.inr_snd] }
    have h1 : Subsingleton (X ⟶ arTranslate k k U) ↔ Subsingleton (X ⟶ finDimDualLeft k N₁) :=
      ⟨fun h ↦ ⟨fun a b ↦ by
          simpa [Category.assoc] using h.elim (a ≫ eDualN1.hom) (b ≫ eDualN1.hom) =≫ eDualN1.inv⟩,
       fun h ↦ ⟨fun a b ↦ by
          simpa [Category.assoc] using h.elim (a ≫ eDualN1.inv) (b ≫ eDualN1.inv) =≫ eDualN1.hom⟩⟩
    have h2 : Subsingleton (Q ⟶ X) ↔ Subsingleton (X ⟶ finDimDualLeft k N₂) :=
      subsingleton_proj_hom_iff_hom_nakayama (k := k) hUQ.1
    have h3 : Subsingleton (X ⟶ finDimDualLeft k N) ↔
        Subsingleton (X ⟶ finDimDualLeft k N₁) ∧ Subsingleton (X ⟶ finDimDualLeft k N₂) := by
      refine ⟨fun h ↦ ⟨⟨fun a b ↦ ?_⟩, ⟨fun a b ↦ ?_⟩⟩, fun ⟨ha, hb⟩ ↦ ⟨fun a b ↦ ?_⟩⟩
      · have hEq := ((h.elim ((a ≫ biprod.inl) ≫ hN_dual_iso.inv)
          ((b ≫ biprod.inl) ≫ hN_dual_iso.inv)) =≫ hN_dual_iso.hom) =≫ biprod.fst
        simpa [Category.assoc] using hEq
      · have hEq := ((h.elim ((a ≫ biprod.inr) ≫ hN_dual_iso.inv)
          ((b ≫ biprod.inr) ≫ hN_dual_iso.inv)) =≫ hN_dual_iso.hom) =≫ biprod.snd
        simpa [Category.assoc] using hEq
      · suffices hz : ∀ φ : X ⟶ finDimDualLeft k N, φ = 0 by rw [hz a, hz b]
        intro φ
        have h' : φ ≫ hN_dual_iso.hom = 0 := by
          apply biprod.hom_ext
          · simpa using ha.elim (φ ≫ hN_dual_iso.hom ≫ biprod.fst) 0
          · simpa using hb.elim (φ ≫ hN_dual_iso.hom ≫ biprod.snd) 0
        simpa [Category.assoc] using h' =≫ hN_dual_iso.inv
    change (leftArOrthogonal k U X ∧ rightProjOrthogonal k Q X) ↔ _
    simp only [leftArOrthogonal_iff, rightProjOrthogonal_iff]
    constructor
    · rintro ⟨⟨_, hA⟩, ⟨_, hB⟩⟩
      exact h3.mpr ⟨h1.mp hA, h2.mp hB⟩
    · intro h
      obtain ⟨hA, hB⟩ := h3.mp h
      exact ⟨⟨hXfin, h1.mpr hA⟩, ⟨hXfin, h2.mpr hB⟩⟩
  have hU_dualN : Subsingleton (U ⟶ finDimDualLeft k N) :=
    (hOrth_iff U inferInstance).mp
      ⟨⟨inferInstance, hUQ.2.1⟩, ⟨inferInstance, hUQ.2.2⟩⟩
  have hFacN_tc : IsFinDimTorsionClass k Λᵐᵒᵖ (facClass k N) := by
    rw [facClass_def]
    refine isFinDimTorsionClass_fac_of_isExtOneSplit (k := k) N fun Y ⟨hYfac, hYfinProp⟩ ↦ ?_
    have : FiniteDimensional k Y := (finDimProp_iff k Λᵐᵒᵖ Y).mp hYfinProp
    have hUY : Subsingleton (U ⟶ finDimDualLeft k Y) := by
      obtain ⟨d, π, hπ⟩ := hYfac
      have hmono : Mono (finDimDualLeftMap k π) := by
        rw [ModuleCat.mono_iff_injective, injective_iff_map_eq_zero]
        intro ψ hψ
        apply (finDimDualLeftEquiv k Y).injective
        refine LinearMap.ext fun y ↦ ?_
        obtain ⟨z, rfl⟩ := (ModuleCat.epi_iff_surjective π).mp hπ y
        have h1 := LinearMap.congr_fun (congrArg (finDimDualLeftEquiv k _) hψ) z
        simpa using h1
      have hsubSum : Subsingleton (U ⟶ finDimDualLeft k (⨁ fun _ : Fin d ↦ N)) := ⟨fun a b ↦ by
        suffices hz : ∀ φ : U ⟶ finDimDualLeft k (⨁ fun _ : Fin d ↦ N), φ = 0 by rw [hz a, hz b]
        intro φ
        apply ModuleCat.hom_ext
        refine LinearMap.ext fun u ↦ (finDimDualLeftEquiv k _).injective ?_
        refine LinearMap.ext fun z ↦ ?_
        have htot := congrArg (fun f ↦ f.hom z)
          (biproduct.total (f := fun _ : Fin d ↦ N))
        rw [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_sum, LinearMap.sum_apply] at htot
        rw [ModuleCat.hom_zero, LinearMap.zero_apply, map_zero, LinearMap.zero_apply,
          ← htot, map_sum]
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        let φi : U ⟶ finDimDualLeft k N :=
          φ ≫ finDimDualLeftMap k (biproduct.ι (fun _ : Fin d ↦ N) i)
        have hφi0 : φi = 0 := hU_dualN.elim φi 0
        have h1 := LinearMap.congr_fun
          (congrArg (finDimDualLeftEquiv k N) (congrArg (fun f ↦ f.hom u) hφi0))
          ((biproduct.π (fun _ : Fin d ↦ N) i).hom z)
        simpa [φi] using h1⟩
      refine ⟨fun a b ↦ ?_⟩
      exact (cancel_mono (finDimDualLeftMap k π)).mp
        (hsubSum.elim (a ≫ finDimDualLeftMap k π) (b ≫ finDimDualLeftMap k π))
    have hYU_dual : Subsingleton (Y ⟶ finDimDual k U) :=
      ⟨fun a b ↦ (homFinDimDualLeftEquiv k U Y).symm.injective (hUY.elim _ _)⟩
    let eU_pres : U ≃ₗ[Λ] (pres.P₀ ⧸ LinearMap.range pres.p) :=
      (pres.exact.linearEquivOfSurjective pres.surjective).symm
    let e2 := doubleTransposeCokernelEquiv Λ pres.p
    let e2k : AuslanderReitenTranspose (pres.p.lcomp Λᵐᵒᵖ Λ) ≃ₗ[k] U :=
      { toFun := fun z ↦ eU_pres.symm (e2 z)
        invFun := fun u ↦ e2.symm (eU_pres u)
        left_inv := fun z ↦ by simp
        right_inv := fun u ↦ by simp
        map_add' := fun _ _ ↦ by rw [map_add, map_add]
        map_smul' := fun c z ↦ by
          have h1 := e2.map_smulₛₗ (algebraMap k Λᵐᵒᵖᵐᵒᵖ c) z
          have h2 : (RingHomClass.toRingHom (RingEquiv.opOp Λ).symm)
              (algebraMap k Λᵐᵒᵖᵐᵒᵖ c) = algebraMap k Λ c := rfl
          rw [h2] at h1
          change eU_pres.symm (e2 (c • z)) = (algebraMap k Λ c) • eU_pres.symm (e2 z)
          rw [← eU_pres.symm.map_smul, ← h1]
          congr 2; rw [algebraMap_smul] }
    let eDual :
        finDimDual k U ≃ₗ[k] Module.Dual k (AuslanderReitenTranspose (pres.p.lcomp Λᵐᵒᵖ Λ)) :=
      (finDimDualEquiv k U).trans (LinearEquiv.dualMap e2k)
    let eMat2 := MatlisDual.equivLinearMap k k (AuslanderReitenTranspose (pres.p.lcomp Λᵐᵒᵖ Λ))
    let eTr2 : finDimDual k U ≅
        ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (pres.p.lcomp Λᵐᵒᵖ Λ)) :=
      ({ toFun := fun φ ↦ eMat2.symm (eDual φ)
         invFun := fun ψ ↦ eDual.symm (eMat2 ψ)
         left_inv := fun φ ↦ by simp
         right_inv := fun ψ ↦ by simp
         map_add' := fun φ₁ φ₂ ↦ by simp [map_add]
         map_smul' := fun a φ ↦ eMat2.injective <| by
           ext z
           dsimp only [eMat2]
           rw [MatlisDual.smul_apply, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply]
           change finDimDualEquiv k U (a • φ) (eU_pres.symm (e2 z)) =
             finDimDualEquiv k U φ (eU_pres.symm (e2 (MulOpposite.op a • z)))
           rw [finDimDualEquiv_smul]
           congr 1
           have h1 := e2.map_smulₛₗ (MulOpposite.op a) z
           change e2 (MulOpposite.op a • z) = a.unop • e2 z at h1
           rw [h1, ← eU_pres.symm.map_smul] } :
        finDimDual k U ≃ₗ[Λᵐᵒᵖ] AuslanderReitenTranslate k k (pres.p.lcomp Λᵐᵒᵖ Λ)).toModuleIso
    have hYTr2 : Subsingleton
        (Y ⟶ ModuleCat.of Λᵐᵒᵖ (AuslanderReitenTranslate k k (pres.p.lcomp Λᵐᵒᵖ Λ))) :=
      ⟨fun a b ↦ by
        simpa [Category.assoc] using hYU_dual.elim (a ≫ eTr2.inv) (b ≫ eTr2.inv) =≫ eTr2.hom⟩
    have hqdual_surj : Function.Surjective ((pres.p.lcomp Λᵐᵒᵖ Λ).lcomp k Y) := by
      have hdual : Subsingleton (Module.Dual k ((Module.Dual Λ pres.P₀ →ₗ[Λᵐᵒᵖ] Y) ⧸
          LinearMap.range ((pres.p.lcomp Λᵐᵒᵖ Λ).lcomp k Y))) := by
        let f := pres.p.lcomp Λᵐᵒᵖ Λ
        let e1 := LinearMap.auslanderReitenHomCokernelDualEquiv (k := k) (N := Y) (E := k) f
        exact e1.toEquiv.subsingleton_congr.mpr ⟨fun a b ↦ by
          have h := congrArg ModuleCat.Hom.hom (hYTr2.elim (ModuleCat.ofHom a) (ModuleCat.ofHom b))
          exact LinearMap.ext fun y ↦ LinearMap.congr_fun h y⟩
      intro g; by_contra hg
      have hne : (Submodule.Quotient.mk g : (Module.Dual Λ pres.P₀ →ₗ[Λᵐᵒᵖ] Y) ⧸
          LinearMap.range ((pres.p.lcomp Λᵐᵒᵖ Λ).lcomp k Y)) ≠ 0 := by
        rwa [ne_eq, Submodule.Quotient.mk_eq_zero]
      obtain ⟨φ, hφ⟩ := exists_dual_ne_zero_bg (k := k) hne
      exact hφ (by rw [hdual.elim φ 0]; rfl)
    have hN1_split : IsExtOneSplit N₁ Y :=
      let eN1_quot : N₁ ≅ ModuleCat.of Λᵐᵒᵖ
          ((pres.P₁ →ₗ[Λ] Λ) ⧸ LinearMap.range (pres.p.lcomp Λᵐᵒᵖ Λ)) :=
        (AuslanderReitenTranspose.quotientEquiv pres.p
          (LinearMap.range (pres.p.lcomp Λᵐᵒᵖ Λ)) (LinearEquiv.refl Λᵐᵒᵖ _)
          (Submodule.map_id _)).toModuleIso
      isExtOneSplit_of_iso eN1_quot.symm (Iso.refl Y)
        (isExtOneSplit_cokernel_of_surjective_lcomp (k := k) (pres.p.lcomp Λᵐᵒᵖ Λ) Y hqdual_surj
          (facClass_self k Y).1)
    have hN2_split : IsExtOneSplit N₂ Y := fun S hS _ hX3 ↦ by
      have := hS.epi_g
      have : Projective S.X₃ := hX3 ▸ hN2proj
      exact ⟨Projective.factorThru (𝟙 S.X₃) S.g, Projective.factorThru_comp (𝟙 S.X₃) S.g⟩
    let eN : N ≅ biproduct (fun b : Bool ↦ if b then N₁ else N₂) :=
      { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
        inv := biprod.lift (biproduct.π _ true) (biproduct.π _ false)
        hom_inv_id := by apply biprod.hom_ext <;> simp
        inv_hom_id := by apply biproduct.hom_ext; rintro (_ | _) <;> simp }
    exact isExtOneSplit_of_iso eN.symm (Iso.refl Y) (isExtOneSplit_biproduct _ Y fun
      | true => hN1_split
      | false => hN2_split)
  exact ⟨N, hNfin, hFacN_tc, hOrth_iff⟩

/-- **Adachi–Iyama–Reiten Proposition 2.9 / Theorem 2.10 (Part (i))** ( (i)):
for every $\tau$-rigid pair `(U, Q)` in `mod(Λ)`, `⊥(τ U) ⊓ Q⊥` is a functorially finite torsion
class in `mod(Λ)`. -/
theorem isFunctoriallyFiniteTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal
    [FiniteDimensional k Λ] {U Q : ModuleCat.{u} Λ}
    [FiniteDimensional k U] [FiniteDimensional k Q]
    (hUQ : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
      IsTauRigidModulePair k U Q) :
    let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
    IsFunctoriallyFiniteTorsionClass k (leftArOrthogonal k U ⊓ rightProjOrthogonal k Q) := by
  dsimp only
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  let W : ObjectProperty (ModuleCat.{u} Λ) := leftArOrthogonal k U ⊓ rightProjOrthogonal k Q
  have hWclass : IsFinDimTorsionClass k Λ W :=
    isFinDimTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal U Q hUQ.1
  obtain ⟨N, hNfin, hFacN_tc, hW_eq_orth⟩ := exists_orth_dual_generator (k := k) hUQ
  have hPairW : IsFinDimTorsionPair k Λ W (W.rightOrthogonal ⊓ finDimProp k Λ) :=
    (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λ) W).mp hWclass
  have hPairN : IsFinDimTorsionPair k Λᵐᵒᵖ (facClass k N)
      ((facClass k N).rightOrthogonal ⊓ finDimProp k Λᵐᵒᵖ) :=
    (isFinDimTorsionClass_iff_rightOrthogonal (k := k) (Λ := Λᵐᵒᵖ) (facClass k N)).mp hFacN_tc
  have hPairDual := isFinDimTorsionPair_finDimDualProp k hPairW
  have : W.IsClosedUnderIsomorphisms := hPairW.2.2.1
  have : (finDimDualProp k W).IsClosedUnderIsomorphisms := hPairDual.2.2.2.1
  have hF_eq : ((facClass k N).rightOrthogonal ⊓ finDimProp k Λᵐᵒᵖ) = finDimDualProp k W := by
    ext Z; constructor
    · rintro ⟨hZorth, hZfinProp⟩
      have hZfin : FiniteDimensional k Z := (finDimProp_iff k Λᵐᵒᵖ Z).mp hZfinProp
      have hNZ0 : Subsingleton (N ⟶ Z) := ⟨fun a b ↦ by
        rw [hZorth a (facClass_self k N), hZorth b (facClass_self k N)]⟩
      let X : ModuleCat.{u} Λ := finDimDualLeft k Z
      let eZ : Z ≅ finDimDual k X := finDimDualLeftEvalIso k Z
      have hWX : W X := (hW_eq_orth X inferInstance).mpr ⟨fun a b ↦
        (homFinDimDualLeftEquiv k X N).injective (by
          have := hNZ0.elim ((homFinDimDualLeftEquiv k X N a) ≫ eZ.inv)
            ((homFinDimDualLeftEquiv k X N b) ≫ eZ.inv) =≫ eZ.hom
          simpa [Category.assoc] using this)⟩
      exact (finDimDualProp k W).prop_of_iso eZ.symm
        ((finDimDualProp_finDimDual_iff k hPairW.1 X).mpr hWX)
    · intro hDualZ
      have hZfinProp : finDimProp k Λᵐᵒᵖ Z := hPairDual.2.1 Z hDualZ
      have hZfin : FiniteDimensional k Z := (finDimProp_iff k Λᵐᵒᵖ Z).mp hZfinProp
      let X : ModuleCat.{u} Λ := finDimDualLeft k Z
      let eZ : Z ≅ finDimDual k X := finDimDualLeftEvalIso k Z
      have hXN0 := (hW_eq_orth X inferInstance).mp
        ((finDimDualProp_finDimDual_iff k hPairW.1 X).mp
          ((finDimDualProp k W).prop_of_iso eZ hDualZ))
      have hNZ0 : Subsingleton (N ⟶ Z) := ⟨fun a b ↦ by
        have := ((homFinDimDualLeftEquiv k X N).symm.injective (hXN0.elim _ _) :
          a ≫ eZ.hom = b ≫ eZ.hom)
        simpa [Category.assoc] using this =≫ eZ.inv⟩
      refine ⟨fun {Y} φ hYT' ↦ ?_, hZfinProp⟩
      obtain ⟨r, pY, _⟩ := hYT'.1
      rw [← cancel_epi pY, comp_zero]
      exact biproduct.hom_ext' _ _ fun _ ↦ by rw [comp_zero]; exact hNZ0.elim _ 0
  obtain ⟨M'', hM''fin, hDual2⟩ :=
    exists_dual_torsionFree_eq_fac (k := k) hFacN_tc (facClass_def k N)
  rw [hF_eq] at hDual2
  let eOpOp : Λ ≃+* Λᵐᵒᵖᵐᵒᵖ := RingEquiv.opOp Λ
  let E := ModuleCat.restrictScalarsEquivalenceOfRingEquiv.{u, u, u} eOpOp
  let M' : ModuleCat.{u} Λ := E.functor.obj M''
  have hM'fin : FiniteDimensional k M' := by
    let eMk : M' ≃ₗ[k] M'' :=
      { toFun := id, invFun := id, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
        map_add' := fun _ _ ↦ rfl,
        map_smul' := fun c x ↦ by
          change algebraMap k Λ c •
              (show (ModuleCat.restrictScalars eOpOp.toRingHom).obj M'' from x) =
            algebraMap k Λᵐᵒᵖᵐᵒᵖ c • (show M'' from x)
          rw [ModuleCat.restrictScalars.smul_def]; rfl }
    exact eMk.symm.finiteDimensional
  let mkIsoX : ∀ (X : ModuleCat.{u} Λ) [FiniteDimensional k X],
      X ≅ E.functor.obj (finDimDual k (finDimDual k X)) :=
    fun X _ ↦
      let Y : ModuleCat.{u} Λ := E.functor.obj (finDimDual k (finDimDual k X))
      let f : X ⟶ Y :=
        ModuleCat.ofHom (X := X) (Y := Y)
          { toFun := fun x ↦ (finDimDualEquiv k (finDimDual k X)).symm
              ((Module.Dual.eval k X x).comp (finDimDualEquiv k X).toLinearMap)
            map_add' := fun x y ↦ (finDimDualEquiv k _).injective <| by
              ext φ; exact map_add (finDimDualEquiv k X φ) x y
            map_smul' := fun r x ↦ (finDimDualEquiv k _).injective <| by
              ext φ
              change (finDimDualEquiv k X φ) (r • x) =
                (finDimDualEquiv k (finDimDual k X)
                  (eOpOp r • (finDimDualEquiv k (finDimDual k X)).symm
                    ((Module.Dual.eval k X x).comp (finDimDualEquiv k X).toLinearMap))) φ
              rfl }
      have hiso : IsIso f := by
        rw [ConcreteCategory.isIso_iff_bijective]
        have hbij : Function.Bijective (fun x : X ↦
            (LinearEquiv.dualMap (finDimDualEquiv k X)) ((Module.evalEquiv k X) x)) :=
          (LinearEquiv.dualMap (finDimDualEquiv k X)).bijective.comp
            (Module.evalEquiv k X).bijective
        have hcomp : (fun x : X ↦ finDimDualEquiv k (finDimDual k X) (f.hom x)) =
            (fun x : X ↦ (LinearEquiv.dualMap (finDimDualEquiv k X))
              ((Module.evalEquiv k X) x)) := funext fun x ↦ by ext φ; rfl
        rw [← hcomp] at hbij
        exact (Function.Bijective.of_comp_iff'
          (finDimDualEquiv k (finDimDual k X)).bijective f.hom).mp hbij
      asIso f
  let mkBipIso : ∀ (d : ℕ),
      (⨁ fun _ : Fin d ↦ M') ≅ E.functor.obj (⨁ fun _ : Fin d ↦ M'') := fun d ↦
    { hom := biproduct.desc fun i ↦ E.functor.map (biproduct.ι (fun _ : Fin d ↦ M'') i)
      inv := biproduct.lift fun i ↦ E.functor.map (biproduct.π (fun _ : Fin d ↦ M'') i)
      hom_inv_id := by
        apply biproduct.hom_ext'; intro i; apply biproduct.hom_ext; intro j
        rw [Category.assoc, Category.assoc, biproduct.lift_π, biproduct.ι_desc_assoc,
          ← E.functor.map_comp, Category.comp_id]
        by_cases hij : i = j
        · subst hij; rw [biproduct.ι_π_self, E.functor.map_id, biproduct.ι_π_self]
        · rw [biproduct.ι_π_ne _ hij, E.functor.map_zero, biproduct.ι_π_ne _ hij]
      inv_hom_id := by
        rw [biproduct.lift_desc, ← E.functor.map_id,
          ← biproduct.total (f := fun _ : Fin d ↦ M''), E.functor.map_sum]
        refine Finset.sum_congr rfl fun i _ ↦ (E.functor.map_comp _ _).symm }
  refine ⟨hWclass, M', hM'fin, ?_⟩
  ext X; constructor
  · intro hWX
    have hXfin : FiniteDimensional k X := (finDimProp_iff k Λ X).mp (hPairW.1 X hWX)
    have hX2 : finDimDualProp k (finDimDualProp k W) (finDimDual k (finDimDual k X)) :=
      (finDimDualProp_finDimDual_iff k hPairDual.2.1 (finDimDual k X)).mpr
        ((finDimDualProp_finDimDual_iff k hPairW.1 X).mpr hWX)
    rw [hDual2] at hX2
    obtain ⟨⟨d, π'', hπ''⟩, _⟩ := hX2
    let eX := mkIsoX X
    let eBip := mkBipIso d
    have : IsIso eBip.hom := Iso.isIso_hom eBip
    let π' : (⨁ fun _ : Fin d ↦ M') ⟶ X := eBip.hom ≫ E.functor.map π'' ≫ eX.inv
    have hπ'_epi : Epi π' := epi_comp _ _
    exact (facClass_iff k M' X).mpr ⟨⟨d, π', hπ'_epi⟩, (finDimProp_iff k Λ X).mpr hXfin⟩
  · intro hFacX
    have hXfin : FiniteDimensional k X := (finDimProp_iff k Λ X).mp hFacX.2
    obtain ⟨d, π', hπ'⟩ := hFacX.1
    let eX := mkIsoX X
    let eBip := mkBipIso d
    have : IsIso eBip.inv := Iso.isIso_inv eBip
    let π'' : (⨁ fun _ : Fin d ↦ M'') ⟶ finDimDual k (finDimDual k X) :=
      E.functor.preimage (eBip.inv ≫ π' ≫ eX.hom)
    have hπ''_epi : Epi π'' := by
      have hmap : Epi (E.functor.map π'') := by
        rw [E.functor.map_preimage]; exact epi_comp _ _
      exact (ModuleCat.epi_iff_surjective π'').mpr
        ((ModuleCat.epi_iff_surjective (E.functor.map π'')).mp hmap)
    have hX2 : finDimDualProp k (finDimDualProp k W) (finDimDual k (finDimDual k X)) := by
      rw [hDual2]
      exact ⟨⟨d, π'', hπ''_epi⟩, (finDimProp_iff k Λᵐᵒᵖᵐᵒᵖ _).mpr inferInstance⟩
    exact (finDimDualProp_finDimDual_iff k hPairW.1 X).mp
      ((finDimDualProp_finDimDual_iff k hPairDual.2.1 (finDimDual k X)).mp hX2)

end BongartzCompletion

section IntervalTheorem

variable {k : Type u} [Field k] {Λ : Type u} [Ring Λ] [Algebra k Λ] [FiniteDimensional k Λ]

attribute [local instance] ModuleCat.moduleOfAlgebraModule
  ModuleCat.isScalarTower_of_algebra_moduleCat

omit [FiniteDimensional k Λ] in
private lemma finiteDimensional_of_retract_bg {X M : ModuleCat.{u} Λ}
    [FiniteDimensional k M] (r : Retract X M) : FiniteDimensional k X :=
  have : Mono r.i := ⟨fun _ _ h ↦ by simpa [Category.assoc, r.retract] using congrArg (· ≫ r.r) h⟩
  (finDimProp k Λ).prop_of_mono r.i (by rwa [finDimProp_iff])

omit [FiniteDimensional k Λ] in
private lemma numIndecSummands_biprod_succ_bg {M U : ModuleCat.{u} Λ}
    [FiniteDimensional k M] [FiniteDimensional k U]
    (hUind : Indecomposable U) {r : ℕ} {F : Fin r → ModuleCat.{u} Λ}
    (hFind : ∀ i, Indecomposable (F i))
    (hFneq : ∀ i j, i ≠ j → ¬ Nonempty (F i ≅ F j))
    (eM : M ≅ biproduct F)
    (hU_neq : ∀ i : Fin r, ¬ Nonempty (F i ≅ U)) :
    numIndecSummands (M ⊞ U) = numIndecSummands M + 1 := by
  have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦
    finiteDimensional_of_retract_bg (k := k)
      { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
  let G : Fin (r + 1) → ModuleCat.{u} Λ := fun i ↦ if h : i.val < r then F ⟨i.val, h⟩ else U
  have hGcast : ∀ i : Fin r, G i.castSucc = F i := fun i ↦ dite_eq_left i.isLt
  have hGlast : G (Fin.last r) = U := dite_eq_right (Nat.lt_irrefl r)
  have hGfin : ∀ i, FiniteDimensional k (G i) := fun i ↦ by
    by_cases h : i.val < r
    · have hEq : G i = F ⟨i.val, h⟩ := dite_eq_left h
      rw [hEq]; exact hFfin ⟨i.val, h⟩
    · have hEq : G i = U := dite_eq_right h
      rw [hEq]; infer_instance
  have hGind : ∀ i, Indecomposable (G i) := fun i ↦ by
    by_cases h : i.val < r
    · have hEq : G i = F ⟨i.val, h⟩ := dite_eq_left h
      rw [hEq]; exact hFind ⟨i.val, h⟩
    · have hEq : G i = U := dite_eq_right h
      rw [hEq]; exact hUind
  have hGneq : ∀ i j, i ≠ j → ¬ Nonempty (G i ≅ G j) := fun i j hij ⟨eij⟩ ↦ by
    by_cases hi : i.val < r <;> by_cases hj : j.val < r
    · have hGi : G i = F ⟨i.val, hi⟩ := dite_eq_left hi
      have hGj : G j = F ⟨j.val, hj⟩ := dite_eq_left hj
      exact hFneq ⟨i.val, hi⟩ ⟨j.val, hj⟩
        (fun h ↦ hij (Fin.ext (congrArg (Fin.val (n := r)) h)))
        ⟨(eqToIso hGi).symm ≪≫ eij ≪≫ eqToIso hGj⟩
    · have hGi : G i = F ⟨i.val, hi⟩ := dite_eq_left hi
      have hGj : G j = U := dite_eq_right hj
      exact hU_neq ⟨i.val, hi⟩ ⟨(eqToIso hGi).symm ≪≫ eij ≪≫ eqToIso hGj⟩
    · have hGi : G i = U := dite_eq_right hi
      have hGj : G j = F ⟨j.val, hj⟩ := dite_eq_left hj
      exact hU_neq ⟨j.val, hj⟩ ⟨(eqToIso hGj).symm ≪≫ eij.symm ≪≫ eqToIso hGi⟩
    · exact hij (Fin.ext (by omega))
  let invComp : ∀ a : Fin (r + 1), G a ⟶ M ⊞ U := fun a ↦
    if h : a.val < r then
      eqToHom (dite_eq_left h : G a = F ⟨a.val, h⟩) ≫ biproduct.ι F ⟨a.val, h⟩ ≫ eM.inv ≫ biprod.inl
    else
      eqToHom (dite_eq_right h : G a = U) ≫ biprod.inr
  have eMU : M ⊞ U ≅ biproduct G :=
    { hom := biprod.desc
        (eM.hom ≫ biproduct.desc fun i ↦
          eqToHom (hGcast i).symm ≫ biproduct.ι G i.castSucc)
        (eqToHom hGlast.symm ≫ biproduct.ι G (Fin.last r))
      inv := biproduct.desc invComp
      hom_inv_id := by
        apply biprod.hom_ext'
        · rw [biprod.inl_desc_assoc, Category.assoc]
          have hleft : (biproduct.desc fun i : Fin r ↦
              eqToHom (hGcast i).symm ≫ biproduct.ι G i.castSucc) ≫
              biproduct.desc invComp = eM.inv ≫ biprod.inl := by
            apply biproduct.hom_ext'; intro i
            rw [biproduct.ι_desc_assoc, Category.assoc, biproduct.ι_desc]
            have hi : i.castSucc.val < r := i.isLt
            have hinv : invComp i.castSucc =
                eqToHom (dite_eq_left hi : G i.castSucc = F i) ≫ biproduct.ι F i ≫
                  eM.inv ≫ biprod.inl := dite_eq_left hi
            rw [hinv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
          rw [hleft, Iso.hom_inv_id_assoc, Category.comp_id]
        · rw [biprod.inr_desc_assoc, Category.assoc, biproduct.ι_desc]
          have hlast : ¬ (Fin.last r).val < r := Nat.lt_irrefl r
          have hinv : invComp (Fin.last r) =
              eqToHom (dite_eq_right hlast : G (Fin.last r) = U) ≫ biprod.inr :=
            dite_eq_right hlast
          rw [hinv, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp, Category.comp_id]
      inv_hom_id := by
        apply biproduct.hom_ext'; intro a
        rw [Category.comp_id, biproduct.ι_desc_assoc]
        by_cases ha : a.val < r
        · have hinv : invComp a =
              eqToHom (dite_eq_left ha : G a = F ⟨a.val, ha⟩) ≫ biproduct.ι F ⟨a.val, ha⟩ ≫
                eM.inv ≫ biprod.inl := dite_eq_left ha
          rw [hinv, Category.assoc, Category.assoc, Category.assoc, biprod.inl_desc,
            Iso.inv_hom_id_assoc, biproduct.ι_desc, ← Category.assoc, eqToHom_trans,
            eqToHom_refl, Category.id_comp]
          rfl
        · have hinv : invComp a = eqToHom (dite_eq_right ha : G a = U) ≫ biprod.inr :=
            dite_eq_right ha
          have ha_eq : Fin.last r = a := Fin.ext (by change r = a.val; omega)
          rw [hinv, Category.assoc, biprod.inr_desc, ← Category.assoc, eqToHom_trans]
          cases ha_eq
          rw [eqToHom_refl, Category.id_comp] }
  rw [numIndecSummands_of_iso eMU, numIndecSummands_biproduct_eq (k := k) G hGfin hGind hGneq,
    numIndecSummands_of_iso eM, numIndecSummands_biproduct_eq (k := k) F hFfin hFind hFneq]

/-- **Adachi–Iyama–Reiten Theorem 2.10 (Part (ii))** ( (ii)):
for a basic $\tau$-rigid pair `(U, Q)` and a basic $\tau$-tilting pair `(M, P)`,
`facClass k U ≤ facClass k M ≤ ⊥(τ U) ⊓ Q⊥` holds if and only if `(U, Q)` is a direct summand
pair of `(M, P)`. -/
theorem facClass_le_and_le_orth_iff_isDirectSummandPair
    {U Q M P : ModuleCat.{u} Λ}
    [FiniteDimensional k U] [FiniteDimensional k Q]
    [FiniteDimensional k M] [FiniteDimensional k P]
    (hUQ : let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
      let : IsArtinian Λ U := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
      IsBasicTauRigidPair k U Q)
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P) :
    (let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
     facClass k U ≤ facClass k M ∧
       facClass k M ≤ leftArOrthogonal k U ⊓ rightProjOrthogonal k Q) ↔
      IsDirectSummandPair U Q M P := by
  dsimp only
  let : Module.Finite Λ U := Module.Finite.of_restrictScalars_finite k Λ U
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : IsNoetherian Λ U := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ U := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ Q := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ Q := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ M := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsNoetherian Λ P := isNoetherian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  obtain ⟨hUQ_rig, hU_basic, hQ_basic⟩ := (isBasicTauRigidPair_iff k U Q).mp hUQ
  obtain ⟨hMP_tilt, hM_basic, hP_basic⟩ := (isBasicTauTiltingPair_iff k M P).mp hMP
  rw [isDirectSummandPair_iff_additiveClosure (k := k) hU_basic hQ_basic]
  constructor
  · rintro ⟨hUM, hMorth⟩
    have hU_ext : IsExtProjectiveIn (facClass k M) U := by
      refine ⟨hUM U (facClass_self k U), fun Y hY ↦ ?_⟩
      have : FiniteDimensional k Y := (finDimProp_iff k Λ Y).mp hY.2
      exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) U Y).mp
        (hMorth Y hY).1.2 Y (facClass_self k Y)
    have hU_addM : TauCeti.additiveClosure M U := by
      obtain ⟨r, F, hFind, _, ⟨eU⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) U).mp hU_basic
      have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦
        finiteDimensional_of_retract_bg (k := k)
          { i := biproduct.ι F i ≫ eU.inv, r := eU.hom ≫ biproduct.π F i, retract := by simp }
      have hF_add : ∀ i, TauCeti.additiveClosure M (F i) := fun i ↦ by
        let retFi : Retract (F i) U :=
          { i := biproduct.ι F i ≫ eU.inv, r := eU.hom ≫ biproduct.π F i, retract := by simp }
        have : (facClass k M).IsStableUnderRetracts :=
          PaperLib.CategoryTheory.ObjectProperty.isStableUnderRetracts_of_isClosedUnderQuotients _
        have hFi_ext : IsExtProjectiveIn (facClass k M) (F i) := hU_ext.of_retract retFi
        have hFi_tau : let : Module.Finite Λ (F i) :=
            have := hFfin i; Module.Finite.of_restrictScalars_finite k Λ (F i)
            IsTauRigid k (F i) := by
          dsimp only; have := hFfin i; rw [isTauRigid_iff]
          exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (F i) (F i)).mpr
            fun Y hY ↦ hFi_ext.2 Y ((facClass_le_iff k
              (isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP_tilt.1.2.1) (F i)).mpr
                hFi_ext.1 Y hY)
        have hMsplit :=
          (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp hMP_tilt.1.2.1
        have hMFi_orth :
            let : Module.Finite Λ (F i) :=
              have := hFfin i; Module.Finite.of_restrictScalars_finite k Λ (F i)
            Subsingleton (M ⟶ arTranslate k k (F i)) :=
          have := hFfin i
          (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (F i) M).mpr
            fun Y hY ↦ hFi_ext.2 Y hY
        have hFiM_orth : Subsingleton (F i ⟶ arTranslate k k M) :=
          have := hFfin i
          (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M (F i)).mpr
            fun Y hY ↦ hMsplit Y ((facClass_le_iff k
              (isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP_tilt.1.2.1) (F i)).mpr
                hFi_ext.1 Y hY)
        have := hFfin i
        let : FiniteDimensional k (M ⊞ F i : ModuleCat.{u} Λ) :=
          (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
            ((finDimProp_iff k Λ M).mpr inferInstance)
            ((finDimProp_iff k Λ (F i)).mpr inferInstance))
        let : Module.Finite Λ (M ⊞ F i : ModuleCat.{u} Λ) :=
          Module.Finite.of_restrictScalars_finite k Λ (M ⊞ F i : ModuleCat.{u} Λ)
        have hMFi_tau : let : Module.Finite Λ (M ⊞ F i : ModuleCat.{u} Λ) :=
            Module.Finite.of_restrictScalars_finite k Λ (M ⊞ F i : ModuleCat.{u} Λ)
            IsTauRigid k (M ⊞ F i) := by
          dsimp only
          let G2 : Bool → ModuleCat.{u} Λ := fun b ↦ if b then M else F i
          have hG2fin : ∀ b, FiniteDimensional k (G2 b) := by
            rintro (_ | _)
            · exact hFfin i
            · change FiniteDimensional k M; exact inferInstance
          have hG2pair : ∀ b₁ b₂,
              let : Module.Finite Λ (G2 b₁) :=
                have := hG2fin b₁; Module.Finite.of_restrictScalars_finite k Λ (G2 b₁)
              let : Module.Finite Λ (G2 b₂) :=
                have := hG2fin b₂; Module.Finite.of_restrictScalars_finite k Λ (G2 b₂)
              Subsingleton (G2 b₁ ⟶ arTranslate k k (G2 b₂)) := by
            rintro (_ | _) (_ | _) <;>
              [exact hFi_tau; exact hFiM_orth; exact hMFi_orth; exact hMP_tilt.1.2.1]
          have e2 : M ⊞ F i ≅ biproduct G2 :=
            { hom := biproduct.lift fun | true => biprod.fst | false => biprod.snd
              inv := biprod.lift (biproduct.π G2 true) (biproduct.π G2 false)
              hom_inv_id := by
                apply biprod.hom_ext
                · rw [Category.assoc, biprod.lift_fst, biproduct.lift_π, Category.id_comp]
                · rw [Category.assoc, biprod.lift_snd, biproduct.lift_π, Category.id_comp]
              inv_hom_id := by
                apply biproduct.hom_ext; rintro (_ | _) <;> simp [G2] }
          let : FiniteDimensional k (biproduct G2 : ModuleCat.{u} Λ) :=
            (finDimProp_iff k Λ _).mp
              (prop_biproduct_finite G2 fun b ↦ (finDimProp_iff k Λ _).mpr (hG2fin b))
          let : Module.Finite Λ (biproduct G2 : ModuleCat.{u} Λ) :=
            Module.Finite.of_restrictScalars_finite k Λ (biproduct G2 : ModuleCat.{u} Λ)
          refine IsTauRigid.of_iso ?_ e2.symm
          rw [isTauRigid_iff]
          refine (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (biproduct G2)
            (biproduct G2)).mpr fun Y hY ↦ isExtOneSplit_biproduct G2 Y fun b ↦ ?_
          have := hG2fin b
          let : Module.Finite Λ (G2 b) := Module.Finite.of_restrictScalars_finite k Λ (G2 b)
          have hsub : Subsingleton (biproduct G2 ⟶ arTranslate k k (G2 b)) := ⟨fun a c ↦ by
            apply biproduct.hom_ext'; intro b'
            have := hG2fin b'; exact (hG2pair b' b).elim _ _⟩
          exact (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) (G2 b)
            (biproduct G2)).mp hsub Y hY
        have hP_hom : Subsingleton (P ⟶ M ⊞ F i) := ⟨fun a b ↦ by
          suffices hz : ∀ φ : P ⟶ M ⊞ F i, φ = 0 by rw [hz a, hz b]
          intro φ
          have h1 : φ ≫ biprod.fst = 0 := hMP_tilt.1.2.2.elim _ 0
          have h2 : φ ≫ biprod.snd = 0 := by
            obtain ⟨d, p, _⟩ := hFi_ext.1.1
            have : Projective P := hMP_tilt.1.1
            have hSubPM : Subsingleton (P ⟶ biproduct fun _ : Fin d ↦ M) :=
              ⟨fun f g ↦ biproduct.hom_ext _ _ fun _ ↦ hMP_tilt.1.2.2.elim _ _⟩
            rw [← Projective.factorThru_comp (φ ≫ biprod.snd) p,
              hSubPM.elim (Projective.factorThru (φ ≫ biprod.snd) p) 0, zero_comp]
          apply biprod.hom_ext <;> simp [h1, h2]⟩
        have hle : numIndecSummands (M ⊞ F i) + numIndecSummands P ≤
            numIndecSummands (ModuleCat.of Λ Λ) :=
          numIndecSummands_add_le_regular_of_isTauRigidPair ⟨hMP_tilt.1.1, hMFi_tau, hP_hom⟩
        have hnum_eq : numIndecSummands (M ⊞ F i) = numIndecSummands M := by
          have hge : numIndecSummands M ≤ numIndecSummands (M ⊞ F i) :=
            numIndecSummands_le_of_retract (k := k)
              ⟨{ i := biprod.inl, r := biprod.fst, retract := by simp }⟩
          have := hMP_tilt.2
          omega
        by_contra hnot
        obtain ⟨s, G, hGind, hGneq, ⟨eM⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) M).mp
          hM_basic
        have hFi_neq : ∀ j : Fin s, ¬ Nonempty (G j ≅ F i) := fun j ⟨ej⟩ ↦
          hnot ((TauCeti.additiveClosure M).prop_of_iso ej
            ((TauCeti.additiveClosure M).prop_of_retract
              { i := biproduct.ι G j ≫ eM.inv, r := eM.hom ≫ biproduct.π G j, retract := by simp }
              (TauCeti.additiveClosure_self M)))
        have hcard : numIndecSummands (M ⊞ F i) = numIndecSummands M + 1 :=
          numIndecSummands_biprod_succ_bg (k := k) (hFind i) hGind hGneq eM hFi_neq
        omega
      have hU_addB : TauCeti.additiveClosure M (biproduct F) := prop_biproduct_finite F hF_add
      exact (TauCeti.additiveClosure M).prop_of_iso eU.symm hU_addB
    have hQM : Subsingleton (Q ⟶ M) := (hMorth M (facClass_self k M)).2.2
    have hQ_addP : TauCeti.additiveClosure P Q := by
      obtain ⟨r, F, hFind, _, ⟨eQ⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) Q).mp hQ_basic
      have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦
        finiteDimensional_of_retract_bg (k := k)
          { i := biproduct.ι F i ≫ eQ.inv, r := eQ.hom ≫ biproduct.π F i, retract := by simp }
      have hF_add : ∀ i, TauCeti.additiveClosure P (F i) := fun i ↦ by
        let retFi : Retract (F i) Q :=
          { i := biproduct.ι F i ≫ eQ.inv, r := eQ.hom ≫ biproduct.π F i, retract := by simp }
        have : Projective Q := hUQ_rig.1
        have hFiproj : Projective (F i) := Retract.projective retFi
        have hFiM : Subsingleton (F i ⟶ M) := ⟨fun a b ↦ by
          simpa [Category.assoc] using retFi.i ≫= hQM.elim (retFi.r ≫ a) (retFi.r ≫ b)⟩
        have hPFiproj : Projective (P ⊞ F i) := by
          have : Projective P := hMP_tilt.1.1
          refine ⟨fun {E Z} u e _ ↦ ?_⟩
          exact ⟨biprod.desc (Projective.factorThru (biprod.inl ≫ u) e)
              (Projective.factorThru (biprod.inr ≫ u) e), by
            apply biprod.hom_ext' <;> simp [Projective.factorThru_comp]⟩
        have hPFiM : Subsingleton (P ⊞ F i ⟶ M) := ⟨fun a b ↦ by
          apply biprod.hom_ext'
          · exact hMP_tilt.1.2.2.elim _ _
          · exact hFiM.elim _ _⟩
        have := hFfin i
        let : FiniteDimensional k (P ⊞ F i : ModuleCat.{u} Λ) :=
          (finDimProp_iff k Λ _).mp ((finDimProp k Λ).prop_biprod
            ((finDimProp_iff k Λ P).mpr inferInstance)
            ((finDimProp_iff k Λ (F i)).mpr inferInstance))
        let : Module.Finite Λ (P ⊞ F i : ModuleCat.{u} Λ) :=
          Module.Finite.of_restrictScalars_finite k Λ (P ⊞ F i : ModuleCat.{u} Λ)
        have hle : numIndecSummands M + numIndecSummands (P ⊞ F i) ≤
            numIndecSummands (ModuleCat.of Λ Λ) :=
          numIndecSummands_add_le_regular_of_isTauRigidPair ⟨hPFiproj, hMP_tilt.1.2.1, hPFiM⟩
        have hnum_eq : numIndecSummands (P ⊞ F i) = numIndecSummands P := by
          have hge : numIndecSummands P ≤ numIndecSummands (P ⊞ F i) :=
            numIndecSummands_le_of_retract (k := k)
              ⟨{ i := biprod.inl, r := biprod.fst, retract := by simp }⟩
          have := hMP_tilt.2
          omega
        by_contra hnot
        obtain ⟨s, G, hGind, hGneq, ⟨eP⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) P).mp
          hP_basic
        have hFi_neq : ∀ j : Fin s, ¬ Nonempty (G j ≅ F i) := fun j ⟨ej⟩ ↦
          hnot ((TauCeti.additiveClosure P).prop_of_iso ej
            ((TauCeti.additiveClosure P).prop_of_retract
              { i := biproduct.ι G j ≫ eP.inv, r := eP.hom ≫ biproduct.π G j, retract := by simp }
              (TauCeti.additiveClosure_self P)))
        have hcard : numIndecSummands (P ⊞ F i) = numIndecSummands P + 1 :=
          numIndecSummands_biprod_succ_bg (k := k) (hFind i) hGind hGneq eP hFi_neq
        omega
      exact (TauCeti.additiveClosure P).prop_of_iso eQ.symm (prop_biproduct_finite F hF_add)
    exact ⟨hU_addM, hQ_addP⟩
  · rintro ⟨hU_addM, hQ_addP⟩
    refine ⟨facClass_le_of_additiveClosure k hU_addM, fun X hX ↦ ?_⟩
    have hXfin : FiniteDimensional k X := (finDimProp_iff k Λ X).mp hX.2
    obtain ⟨d, π, hπ⟩ := hX.1
    have hMsplit := (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) M M).mp
      hMP_tilt.1.2.1
    obtain ⟨m, ⟨rU⟩⟩ := TauCeti.additiveClosure_iff.mp hU_addM
    have hMtor : IsFinDimTorsionClass k Λ (facClass k M) :=
      isFinDimTorsionClass_fac_of_isTauRigid (k := k) M hMP_tilt.1.2.1
    have hX_arU : Subsingleton (X ⟶ arTranslate k k U) :=
      (subsingleton_hom_arTranslate_iff_isExtOneSplit_fac (k := k) U X).mpr fun Y hY ↦
        isExtOneSplit_of_retract rU.i rU.r rU.retract
          (isExtOneSplit_biproduct (fun _ : Fin m ↦ M) Y fun _ ↦
            hMsplit Y ((facClass_le_iff k hMtor X).mpr hX Y hY))
    have hQM : Subsingleton (Q ⟶ M) := by
      obtain ⟨s, ⟨rQ⟩⟩ := TauCeti.additiveClosure_iff.mp hQ_addP
      refine ⟨fun a b ↦ ?_⟩
      suffices hz : ∀ φ : Q ⟶ M, φ = 0 by rw [hz a, hz b]
      intro φ
      have hz_mid : rQ.r ≫ φ = 0 := by
        apply biproduct.hom_ext'; intro j
        simpa [Category.assoc] using hMP_tilt.1.2.2.elim _ 0
      calc φ = (rQ.i ≫ rQ.r) ≫ φ := by rw [rQ.retract, Category.id_comp]
        _ = rQ.i ≫ (rQ.r ≫ φ) := Category.assoc _ _ _
        _ = 0 := by rw [hz_mid, comp_zero]
    have hQsum : Subsingleton (Q ⟶ (⨁ fun _ : Fin d ↦ M)) := ⟨fun a b ↦ by
      apply biproduct.hom_ext; intro j
      exact hQM.elim _ _⟩
    have hQX : Subsingleton (Q ⟶ X) :=
      subsingleton_hom_quotient_of_projective hUQ_rig.1 π hQsum
    exact ⟨⟨hXfin, hX_arU⟩, ⟨hXfin, hQX⟩⟩

/-- **Maximal Torsion Class of a Basic $\tau$-Tilting Pair**:
for every basic $\tau$-tilting pair `(M, P)` in `mod(Λ)`, `facClass k M = ⊥(τ M) ⊓ P⊥`. -/
theorem facClass_eq_leftArOrthogonal_inf_rightProjOrthogonal
    {M P : ModuleCat.{u} Λ} [FiniteDimensional k M] [FiniteDimensional k P]
    (hMP : let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
      let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
      let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
      IsBasicTauTiltingPair k M P) :
    let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
    facClass k M = leftArOrthogonal k M ⊓ rightProjOrthogonal k P := by
  dsimp only
  let : Module.Finite Λ M := Module.Finite.of_restrictScalars_finite k Λ M
  let : IsArtinian Λ M := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P := isArtinian_of_tower k inferInstance
  obtain ⟨hMP_tilt, hM_basic, hP_basic⟩ := (isBasicTauTiltingPair_iff k M P).mp hMP
  have hMP_rigid : IsBasicTauRigidPair k M P :=
    (isBasicTauRigidPair_iff k M P).mpr ⟨hMP_tilt.1, hM_basic, hP_basic⟩
  have hle1 : facClass k M ≤ leftArOrthogonal k M ⊓ rightProjOrthogonal k P :=
    ((facClass_le_and_le_orth_iff_isDirectSummandPair hMP_rigid hMP).mpr
      ⟨⟨Retract.refl M⟩, ⟨Retract.refl P⟩⟩).2
  have hff : IsFunctoriallyFiniteTorsionClass k (leftArOrthogonal k M ⊓ rightProjOrthogonal k P) :=
    isFunctoriallyFiniteTorsionClass_leftArOrthogonal_inf_rightProjOrthogonal hMP_tilt.1
  obtain ⟨M', P', hM'fin, hP'fin, hMP', hWeq⟩ :=
    exists_basicTauTiltingPair_of_isFunctoriallyFiniteTorsionClass hff
  have : FiniteDimensional k M' := hM'fin
  have : FiniteDimensional k P' := hP'fin
  let : Module.Finite Λ M' := Module.Finite.of_restrictScalars_finite k Λ M'
  let : IsArtinian Λ M' := isArtinian_of_tower k inferInstance
  let : IsArtinian Λ P' := isArtinian_of_tower k inferInstance
  obtain ⟨hMP'_tilt, hM'_basic, -⟩ := (isBasicTauTiltingPair_iff k M' P').mp hMP'
  have hle_chain : facClass k M ≤ facClass k M' ∧
      facClass k M' ≤ leftArOrthogonal k M ⊓ rightProjOrthogonal k P :=
    ⟨hWeq ▸ hle1, hWeq ▸ le_rfl⟩
  have hds := (facClass_le_and_le_orth_iff_isDirectSummandPair hMP_rigid hMP').mp hle_chain
  obtain ⟨⟨rM⟩, ⟨rP⟩⟩ := hds
  have hM_le : numIndecSummands M ≤ numIndecSummands M' :=
    numIndecSummands_le_of_retract (k := k) ⟨rM⟩
  have hP_le : numIndecSummands P ≤ numIndecSummands P' :=
    numIndecSummands_le_of_retract (k := k) ⟨rP⟩
  have hM_eq : numIndecSummands M = numIndecSummands M' := by
    have := hMP_tilt.2; have := hMP'_tilt.2; omega
  have hM'_add : TauCeti.additiveClosure M M' := by
    obtain ⟨r, F, hFind, hFneq, ⟨eM⟩⟩ := (isBasicModule_iff_exists_biproduct (k := k) M).mp hM_basic
    obtain ⟨s, G, hGind, hGneq, ⟨eM'⟩⟩ :=
      (isBasicModule_iff_exists_biproduct (k := k) M').mp hM'_basic
    have hFfin : ∀ i, FiniteDimensional k (F i) := fun i ↦
      finiteDimensional_of_retract_bg (k := k)
        { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
    have hGfin : ∀ j, FiniteDimensional k (G j) := fun j ↦
      finiteDimensional_of_retract_bg (k := k)
        { i := biproduct.ι G j ≫ eM'.inv, r := eM'.hom ≫ biproduct.π G j, retract := by simp }
    have hF_addM' : TauCeti.additiveClosure M' M :=
      (TauCeti.additiveClosure M').prop_of_retract rM (TauCeti.additiveClosure_self M')
    have hFtoG : ∀ i : Fin r, ∃ j : Fin s, Nonempty (F i ≅ G j) := fun i ↦ by
      have hFi_add : TauCeti.additiveClosure M' (F i) :=
        (TauCeti.additiveClosure M').prop_of_retract
          { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
          hF_addM'
      obtain ⟨d, ⟨retFi⟩⟩ := TauCeti.additiveClosure_iff.mp hFi_add
      let Gprod : Fin d × Fin s → ModuleCat.{u} Λ := fun p ↦ G p.2
      let eBip : biproduct (fun _ : Fin d ↦ (biproduct G : ModuleCat.{u} Λ)) ≅ biproduct Gprod :=
        { hom := biproduct.lift fun p : Fin d × Fin s ↦
            biproduct.π (fun _ : Fin d ↦ (biproduct G : ModuleCat.{u} Λ)) p.1 ≫ biproduct.π G p.2
          inv := biproduct.desc (f := Gprod) fun p ↦
            biproduct.ι G p.2 ≫
              biproduct.ι (fun _ : Fin d ↦ (biproduct G : ModuleCat.{u} Λ)) p.1
          hom_inv_id := by
            apply biproduct.hom_ext'; intro a; apply biproduct.hom_ext'; intro l
            rw [← Category.assoc, ← Category.assoc]
            have h1 : biproduct.ι G l ≫
                biproduct.ι (fun _ : Fin d ↦ (biproduct G : ModuleCat.{u} Λ)) a ≫
                (biproduct.lift fun p : Fin d × Fin s ↦
                  biproduct.π (fun _ : Fin d ↦ (biproduct G : ModuleCat.{u} Λ)) p.1 ≫
                    biproduct.π G p.2) = biproduct.ι Gprod (a, l) := by
              apply biproduct.hom_ext; rintro ⟨a', l'⟩
              simp only [Category.assoc, biproduct.lift_π]
              by_cases ha : a = a'
              · subst ha; by_cases hl : l = l'
                · subst hl; simp [Gprod]
                · have hne : (a, l) ≠ (a, l') := fun h ↦ hl (congrArg Prod.snd h)
                  simp [Gprod, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
              · have hne : (a, l) ≠ (a', l') := fun h ↦ ha (congrArg Prod.fst h)
                rw [← Category.assoc (biproduct.ι _ a) (biproduct.π _ a'),
                  biproduct.ι_π_ne _ ha, zero_comp, comp_zero, biproduct.ι_π_ne _ hne]
            rw [Category.assoc (biproduct.ι G l), h1, biproduct.ι_desc, Category.comp_id]
          inv_hom_id := by
            apply biproduct.hom_ext'; rintro ⟨a, l⟩
            apply biproduct.hom_ext; rintro ⟨a', l'⟩
            simp only [Category.assoc, biproduct.ι_desc_assoc, biproduct.lift_π]
            by_cases ha : a = a'
            · subst ha; by_cases hl : l = l'
              · subst hl; simp [Gprod]
              · have hne : (a, l) ≠ (a, l') := fun h ↦ hl (congrArg Prod.snd h)
                simp [Gprod, biproduct.ι_π_ne _ hl, biproduct.ι_π_ne _ hne]
            · have hne : (a, l) ≠ (a', l') := fun h ↦ ha (congrArg Prod.fst h)
              rw [Category.id_comp, ← Category.assoc (biproduct.ι _ a) (biproduct.π _ a'),
                biproduct.ι_π_ne _ ha, biproduct.ι_π_ne _ hne, zero_comp, comp_zero] }
      let eFinG : biproduct Gprod ≅
          biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
            Gprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) :=
        (biproduct.whiskerEquiv (Fintype.equivFin (Fin d × Fin s)).symm fun _ ↦ Iso.refl _).symm
      have hGprod_fin : ∀ m, FiniteDimensional k
          (Gprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) := fun m ↦ hGfin _
      have : FiniteDimensional k
          (biproduct (fun m : Fin (Fintype.card (Fin d × Fin s)) ↦
            Gprod ((Fintype.equivFin (Fin d × Fin s)).symm m)) : ModuleCat.{u} Λ) :=
        (finDimProp_iff k Λ _).mp
          (prop_biproduct_finite _ fun m ↦ (finDimProp_iff k Λ _).mpr (hGprod_fin m))
      have := hFfin i
      obtain ⟨m, ⟨em⟩⟩ := exists_iso_summand_of_retract_biproduct (k := k)
        (fun m ↦ hGind _) (hFind i)
        (retFi.i ≫ biproduct.map (fun _ ↦ eM'.hom) ≫ eBip.hom ≫ eFinG.hom)
        (eFinG.inv ≫ eBip.inv ≫ biproduct.map (fun _ ↦ eM'.inv) ≫ retFi.r)
        (by
          have hid : (biproduct.map fun _ : Fin d ↦ eM'.hom) ≫
              biproduct.map (fun _ ↦ eM'.inv) = 𝟙 _ := by
            apply biproduct.hom_ext'; intro a
            rw [← Category.assoc, biproduct.ι_map, Category.assoc, biproduct.ι_map,
              ← Category.assoc, eM'.hom_inv_id, Category.id_comp, Category.comp_id]
          rw [Category.assoc, Category.assoc, Category.assoc, Iso.hom_inv_id_assoc,
            Iso.hom_inv_id_assoc, ← Category.assoc (biproduct.map _), hid, Category.id_comp,
            retFi.retract])
      exact ⟨((Fintype.equivFin (Fin d × Fin s)).symm m).2, ⟨em⟩⟩
    choose φ hφ using hFtoG
    have hφ_inj : Function.Injective φ := fun i₁ i₂ h ↦ by
      by_contra hne
      exact hFneq i₁ i₂ hne ⟨(hφ i₁).some ≪≫ eqToIso (congrArg G h) ≪≫ (hφ i₂).some.symm⟩
    have hrs : r = s := by
      have hr : numIndecSummands M = r := by
        rw [numIndecSummands_of_iso eM]
        exact numIndecSummands_biproduct_eq (k := k) F hFfin hFind hFneq
      have hs : numIndecSummands M' = s := by
        rw [numIndecSummands_of_iso eM']
        exact numIndecSummands_biproduct_eq (k := k) G hGfin hGind hGneq
      omega
    subst hrs
    have hφ_surj : Function.Surjective φ := Finite.injective_iff_surjective.mp hφ_inj
    have hG_add : ∀ j : Fin r, TauCeti.additiveClosure M (G j) := fun j ↦ by
      obtain ⟨i, rfl⟩ := hφ_surj j
      exact (TauCeti.additiveClosure M).prop_of_iso (hφ i).some
        ((TauCeti.additiveClosure M).prop_of_retract
          { i := biproduct.ι F i ≫ eM.inv, r := eM.hom ≫ biproduct.π F i, retract := by simp }
          (TauCeti.additiveClosure_self M))
    exact (TauCeti.additiveClosure M).prop_of_iso eM'.symm (prop_biproduct_finite G hG_add)
  exact le_antisymm hle1 (hWeq ▸ facClass_le_of_additiveClosure k hM'_add)

end IntervalTheorem

end ModuleCat
